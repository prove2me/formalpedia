-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065364
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:25.239533+00:00
-- url     : https://prove2.me/submissions/e0de2db6-ca29-4da8-b81b-62dff012bec8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065364. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x800fef006ae0801e24b9f4009e080345700b93880823d1dfc001e0800281323d788024cbbb60000e745244008e0818c6b00016880aa08006df289a74802808021f500738c803c0b994c004a672478002e44109c00260800a39002410800a080143b003c8480200f5ce400a81821ac000a08faf33000048801808070c7000228801e08000a70e46fc802609cd60004808025b10015d080e444ff4800940800e9b0022e0801e31911c01b208004e128bbc0822e08007db004de484320802077100780805a08032b7003194807e0800f25165c1080fa08003ad206fac801208057010126a8800e080069da8e39c803c080177b00546480100801d23123e1c800608000fb3830e8802c0801e6d0009a080100805a13000480800e08011fb000d4c800c080215904f9ac800a08000ad08001af0206e900120800067080008305d74500960811e1b00010880a238e2e40002621020000a080015d069bdc808a0800511019a28802c080526d0021a09614,
  0x8d4e800060080080f00fac080103430e0008608079ab0013cc802a5e5ec000d00d57e000323dd1740006661f90036c1434f8007608060230003cc802a080006d080010f437da900302f3088002c08e0a0006a02e49402de083155300013080340804eb3002298806011857800501000013d388f8805a0806265026584809a080038f00fc60804408009850c00c8807602351400260802d890034a08042111824009c080849500457480c0d6b904001c0802f4101136480660801b2303f7e080122879f400320770d80036080657d00824c809434c9ec000c10644c0072080753d0003a8802c08087c70007f081560294a401e409b57400320800283080033b00a6e90018080aa390003288042943bf40034080413500281481e815461c0412080042d1fadd8800e0858a090002d4800a0807415005e98802c08006a318e440800a05cc1c00203dd2f40046,
  0xa96300030039b50006608011c325609c803a0803b11028770802a08023f3057c84800608000b51d4390802c40727800cc327b60037c0987d8001208552d300006c80060746880008081981f001be880b208005a700279c84b2080332f005f60803006950000160861a41000054800c0804a7d001adc8144080007f036f0c800208019a91080b0801c100024108d25880ba08047dd000414803232b8200012080474d001e74800c08006a3005c0c8012080207d064fc0800c6edb080006026f0c004831f8c4006a033318000608131c500144c803608000ad07a0408020bb828000ac1d96e8054c080343700c93080ce08019ab001d2c825e080018d3b22e8808e0805bd502a894801e080010708001b1078de1000c117888000808001150800347011b8900169812940044075e8c002421e41c001e080019112a28080b808bf94d000090808c080565f002d98801608019c700261c8006029f400020,
  0x81177d002394804404543c06b40df61c0144080eab90008ec8058316b5400081e0584000a05fbb0000c080016714bd888134080beb1000e908004082b375000558800c080c04700015080e0b67cb0007c4dcd480044c7d3f0001808116fb0042208006080050300314c8028080036d01287c8066080fe9b0013088012039d14003208131ed00041080640800151a77c18803c0edd5000a406c2f800a63c0d5c00300815e0b001ecc801863501c001e0804f75000510801208007bb02bd04800808009439c3f348022080e93b0003d880080c87f800f008133790007588058080a7801b20c2954037608033670050588050041ee802d408016cf06aaa08044248d08006408008ef5a8bb0801e087bf190000b480a408006cd02228c808807ae2c002a3fb7a8000604b0e4004816edec007a080016f03317880300ec0180018080289704fd38803c,
  0x801471000e98807008013ed244cc880560831bf700008c805208e1379000018804803961801020800cf700f96c806e2796b80030178388003c080016706c250802a08fb1cd00001c80702bebdc000e0804d41002e60802263582c003011f3dc00840a12ec005aa5e280007ea12bcc00ea080263500df50813e1d8224002a100000b6f3ae080600811fed0002a0803e080194900835480940843b310000fc811c01b99403821b8640004a08000fb01ef2c809c08008270031248030080275f0020cc803623f608001618c42c00082c759c00dc0d56cc0354080e3e1006a5c800e2f0d700006080087108476c804c0804453009eac8018080b69b0001d4807e080010f0b5c2080080864a75000070801e19a74c0010083e8a90002ac8042083285b00069080a40800b57012b1880220800c91001254802a080045d021930800808012b325ebc0802a26e814007208334bd0000688046,
  0x692c340480051774003c083590f00005480ba05782800260800e7d006d0c80340313440002080038f01dc20806a08021b50d728c8086080144d000e00801c080017b04ef48802606fb2c002a0800071111c28801608070ed007bcc803e080085d5a4b8080723ce87c004c09678c0014063974008241e78800aa0803ae1000aac80580ad0c40008080112701930c80580800fd14a972482ac814bcc00f608048a100489083c6083603100062480ae080018d0ae8e880560803445006f3480060804c15007490801e080015b00add4803c04bb2c006608005172402b08024080881b00401880b8348a98006c0808df500f5a0801e2df834006e1cf2c8000c2ebd700064081a9c9000e28805608061c90007fc800401c7f4002408005510092dc807402b7cc000a0805c87026df080fe420ecc05c4b8ba0c00cc080640301d55480060806a8d011618800a09c5d7900000c8026,
  0x800425080044f00396d002c082362300014c80180801d2100091c8066254c20003408052ab0011888030444af8003e97373c00ac080103d3b44d4802c09a79c001e080f937001cd0802208001fd0865148008080040900508c802a08003a90137c8801e08009e3006f9480a6c6d3800078066cf00006919b9c001806a4ac0056070a680270019ee801d2080098521452480260b44d1700000880100806989006dc8802c081f7d500142083f00800097080016102f081003608001e7020dd4806a08013f90038408008080044504b710804608004490313d4802a0804ab10096f0805a4693bc00440805f270003dc804008085d300072c805cbe34ec00d26892e800b2080179f000fcc80382029cc00040801c8d00876c800c027ec4001e01f81800ce0f5dd40016080013941a0c080060804c5500507c804208021b3000cf0804e0800409005ebc80d246f7100170080269b00523080ae056cb40058,
  0x80121f000c48800608001e73fe5a4801a37f4d8003c080487900938081cc7858980020a0ea18002a08295d30000bc80120e61100010085b05d000030807235969400060511200020081755d0000a08064489f18004808b695f0000a88084080044501b18080ce0815adf001fcc8138a6662401240454a402a84a2a0c00761a0d90001404479800640801b730f3f0080780929d6d00003080300494d00048592da0000685d0340086080804b0003b881380802ea50061d88198dc0838004e04162c003a08f2c110000188038212798004268662c00120790c0005e080334704f4f480c608002a52eab088020080041b08b1f8801608019150044dc801242c828002a042d1400380802fdb04584484300292ec01920808fc9011d60801808279f5000090805c08e8c800120d8db4000a080005908002c503d801002008301610008c08046,
  0x8003e55e2f248024317cc4000809d9940066080013d32fab0814e2fbe54000608001f302c868801a084bc5b0000648046080097700d81880a408001a31bc2c080a0080298301530080261c18c40028668cf4046acf9230017a01ccdc0096399b30005208076690001ec802408010690b3f34804829ba1c001410250c00360274a0015c080120d3691e88010080006d08000fb0285a900b602155c005a2e2188000a0fec7c00140ccca400d2616e08007608636a300009c800c080119b08d6e4801e6c004800020c80e4005208011a506fa2080240800095140118806e36cff4003a08029e90751f880200444f800f00817b7f0005c88028083b3c500007880620803bf5000874802849d4fc03c2410000011808004a30073508054054a0800149bed00004e080016f00c074803c0804c61012f1480301617dc008425b72400a6,
  0x26b88000540f5d88001832ee2800b80c3eb80032081b1ff0000ec802e08006d3019cc88060bfec6800305a0918003208418cd000074804c57459c025a083f55d0004d8853ec3677400121d19d80008229508000408d3f0003808010c903cf8080220da94c0026080059320f2108028080075102ac6080d20ed06c0044078f4400d608003590dce78801208057d100102c803cbc064c000e08000ef433e5080825a63e40044171644003c40e1dc00162984a0003c08020a10013688062080004919fe2c801006954c000c01e8ac00fe25655002e2cc82f4035e08004c11f12508218080029308007eb0071c1001c0800d4f024378800601b3fc00a8080285100428480061a0820005427ec5800480800fd303b2f88038083f367000118802262274c00384578c4002a0802b3301b4f0800c05c0380022,
  0x800ceb09b6e880381a58e8003a086672700024c81b83ef02c013c0807a9300063c80420801de100d1e8802408046df010950800e08a1ac001c2a551400d808541070001ec805a9dcbd8007280e80c0006080014b21b2988074080003d5dc4c080300801543018f208124304f3800e6062d5c00900c5c5402d606940000a83443f0001204e76400b802be540056052a300012080cf9d0004fc80541f5ecc004653e5d80024085d75d0000308060035c10001203cc240038080485b0092d48262080006d08000a303ab190110080136d06ff68801608136f9000444806e0800e21002570801c083f77f000438800e07ae64002808010a5001d1c813e79deb00012080425300245481e0024324015e08018eb0a591081c663813c006e080128f0b0008809c080107315c25080903a25300082080451300323480a8080066508006f1004495006e080094f001fa08030,
  0x80521b019ed8847cb9a95000b8080031d53f7608008080550700f1908016019d1c001408006fd0600ec8030080163900d55c801208178a3000178803c08000e59b684080060d5c34000402cb74001e03f2d0001403a8c80010080179b002f88801e08003df0e3dcc801408002330480648004080567501113c80ba080003508006d9052e49019a080020b00fc7c820885a1b400860806901000508802a22978c0084081c853000094815c569744033c02264c0006080370300aca0801c2a6cd8004808047990247688030080150b141fa8802408006f700f0308006084bdc90000848074045fec006608001e709d790808e02dedc00180a8265f00000c8036056508003c080009508004430372010006080082300a3ec8114080057700521480aac81ad800dc0803eb900054081160805a2f00ba5c802e081c47700019880320800a6707f93480c00800cf10b5edc803c0de544001c0809b6f0002dc80065a38880018,
  0x8007d30a3e2081b4020ec800ba3d7d54007a08019331be410807608012df11e734800c080eedf004dac802a036e28002c01e620002208874fd00006c8020b58adc005405cb3c0004080015d05793c805001a87c003008095810007e480ae0804a5701fb50803c08008ef166eb88054080a0db000530805e025a7c0078198fe4073804266c0008080111500388c80287049ac001408082f900507480a24b8548001e0805c87006cd4801c0e09f40002080085f5811508004080194504ce4880068b1ab40008080c03b0008b4807008016ed03249c809e0800bc300ab7080467a06dc0066080041b074b08805a0264e4001408001f3161674804e087d2eb000100800a08000b507bc9c801a08c4a9b000038801007fe1800200fa1d8009601fbc400700c219c005608002cf041aa0802805181000b60810f5100023c80583bc004023008001fd00a9248226,
  0x800f7f1712cc80ea158788005e03057c00320802a0100321880480806caf0002a8808208077f3000fb48020b373dc001c08003c7049c8c808c986174006608000830a5788800a08059990028a4802a08000f1080061f0252c1002608106430019ac8082071af0001473ad6801b608011a700cea480821e74b8017a0330fc0038080110b000d7c802408002dd007274814a0831d1b0002a8801c43eba0000e08013df06c36481a40b9916300000481c20b928800dc08008510027c0806208f4db10000148016056af00024080042700a8188048bc0b3800841647f000200805d6700f1708042080e1bb000104807c0803ba70073bc802c717e6c000a0801aa71eaf988050080132d0be1f8800404c620006008006855441a081aa09c534010a080080f8e2e48803431725000020c0334001eb82b50007e0800455014924802808030590033cc8032080020b08002bd007b2100f408014bd003858820c,
  0x800a9310415c802801f3a4001e0e9b680032b0897c00720801ab9003cd0800c080041b0109d880a8080856f0005d8801ea32d7c00281022f400383a297c003c3bb0fc004811ba0c0040076c5c00440801b2f03471486780801e130475c4801e08139c9001bb08082365a54000e82e070001c0801e170008e88032b3eb7400040801c3306cb048030081551100081c800808681c005a2ae248003a0804d2f00126c803c1a766c000c08000972678ac8014080ffa7000424804e1c23e0004c0809d3d0002b88068080546b000a1880042ff610006c080194900142880207df018005208039a104e324806c080dc2700141c810e777a80013201ba8c01440807bef00d79485ca0800241035100800e0c847c00360840c390003288024085374f0000b0801008017090014d0800e0800b6f0117f4803401a34c011c0801e89040bec8006080411502cb78801e,
  0x802e93032d1c8006052c58007e080032902f79481c808295210006f4840808016b50fa10c8150091bcf100001c80280800fb3217bfc803e08006f70214d080340800f1707a2f880120800cc704509c806c0801c2b0fa56c8048080007f1beb44802c5d5bcc0202080046307c080800e0a3f9400420806779000920804808016e11b96d0801606468c004201f9e0002c08089f50003388028080018d08002ef018d690024030450007e3834e400da179b00001608005110363b48038080162500409c8004d6fddc002601e7f000120800a5700e3bc8016080002f080013dd404c1014608038e1001b04804c080009d0558e48008772eec00340855da500008480140802abb06f6d480c60a01b002ec5babf804380802bf300052881040806b59006860801604e90c0002179ef000720525ec001007901400303297fc0062019a78004642804c0030080040fa2273c80060812f4f0015308086,
  0x801b37002eec808408001c10fb76c8018080085f013d7c876208013911181d080322af8bc005408016d3000bbc801c5d924c0020b1da84006641e220000608064c700a7bc803c280000730819480842335e4000c0875d5100002c80400801b7f18168c801e0873000042ca268400902cf994000c028d3400080833d9f0001248052084b700008da878000ca08017d500bc3480025304c800841ac4a0009c1db7080022072a44001408003b901e22485a4423dd4000c087d93900003c8078024edc009002a624001e08001b101a79082060801f67003be4804608002bd0c50e8801e08092d7003abc800c0809e5300045c8086080037708003b3014459005a084c8410002ec801015af8c006c08010e700413480080802dc707592c80360800ac1004a908042071e6c002208c718000602628c000808020e700415480060802cb7006e808022080685900171c802c,
  0x42f8800420800161054de4801220bd80004203fc940042036538009a3f60b4009001be94002a114db00036d9949400080800f47007dfc8030080738500f53c8052045870003207a194000c080b79500025c80cc080003d080013912d2dd003c080949f000f348006080035fab8a688018c94fb800040800e2702598080600803199075b4080fc0815bed00070880140802e370006e08030080032b00b3c080d2080877f003de4800c080316100215c800c7c606c00060d9e20002a24d7a4005a0800bb700ea38817e0801a0515120c83e619ae1000c620378c00664346f8013808001159af378803a0803e7703f4bc802a08010f30996008048080410b026c10804e08092cb003f6c80200825d1100012480784e004c004c0317f40002081bd7b001118807608054a90039e4805a2ef42800440dcc600018152270001208017f30099ac803401a9c4003c,
  0x42320c001e1179e000c008ab2000f408012af03634882ae16bdc40058059244001a08026d500fe18815a55d04c00382434fc000c08cbdc001299e008003414c910001e080015101356c801a029380009008007cf27e360845628f70c000a08027b9038be0803c08065a100fa38807e64b9cc005a100006d5a4cf8800c08011fb0d296080900800029061740802c316378001e024c7c02bc162e4c011a0800011080001343080100202cbe400016066b640032080074f956ef0802e080c77f001e3c800826c66c009619865800183a2788006610a714002e080006b25b84080a87df130001408000e50105f8800a080266f00b49c80b40802b270006b480681541ec000c19b4c4003a080044f15ca50825808000c70ce640838401aa78003008046c9000708802c085826d000080809a0837cf900006c801a0a70480078,
  0x801b3b004e9c804a080170f00672880063561ec001213f658008a080059915e08c803489b7ac001208000bf0131288002080b3810006348028080071f4f6314802a08008ef00bbb080c608007d332b5e480503e6e0c004e08019a30020f8805a07394c00647eb81400840cfc5400500805ed9012634808e08046b10004088036104fc40144025f2c049a0e45c00058080006d080020924321100320802011000c7480065214e000040811291001848800c080028700b400809e0800b1b2887fc80042a29f4002408076c30002f4802a0800097049020803e0847f4015604cc28010c08047dd008b20809208032b30010ac805e080004711550080600801a8908c1c0800e080b2010008a480de6cd558024408001c108001e7031aa1022a1df8dc000c080227302aecc8004068fac00060bd060002a080011b04adb48006063f00005a08006df00a13480a4b6492c000a0800f5908f8b080aa,
  0x9a344008a0807ded00d5f080360aa544002a080017521fe7080a89790800030279de0045e6df304007008054f70003fc803208008bd5666208058080023b080031d00d0b1004267ba44001e0800bf58bf3b0808c1fec3800280aaf58000e08018770fc2b480061bfe6000a644e65c0012334a10001e09a94400060d795800d2080b73500051c80687d7e84007808085a90009d48136081b4e70001f8808c080017507f180804c2fa8e800440815349000860806c1f4bb800041a6b80006016c74000fe0627ac00460823b4900010880546188d000240850e370000d880140827e0002403a8b800d03a5a6802a81153d804420807c8b007374803830059c00581277ac00240801633039084801803b064000608123410009c0802c080085104eab8800a08113ab001d34803c080022d08002dd00c66d012e080bee50006808082,
  0x800db70148ac801e080199922aee8802808007c3241b4880a408c948b000040804cca4a18000e098e4c00042e2834001a08009eb03fb30806c03c7180060080103907f1d8801e14813c000a2dc58801a0322e9802a4080cf7d0010e0802a12dddc003e08f6995000010802e0800fd90024cc802008034bb000f748024080470f00199c8042080026901cb98817a0800419005a0482e215b030001808001850244c0805409d62800040800517018ff080c60769bc004a3cf7900010b3493000481f35c0000c080095908f418801e490a64005047bdfc0018080bfdd000c2c803663bcb000ba07127c000a08031090031c8804818db4800da08000d3024ac4812625674800e4d99e5000840800de50645e8806408011d1090900808a589ddc000c0908f4004815092400080806f83006dfc805a051380001c32b8d800d2,
  0x8ebb340026080020b0db29081021060b402620333a8000c1c5750001245fc24001a0801871000d58803a08003a90048b480665500380042d2e934000208023f30038f08064082b81f000678806e3a2de402e0080636d00668482d6d61e200008082e8fd0000d08010023010000e080014b070f4c80ac1270ec00080805209003094801e080055d64a83080121ba5bc00120818ebf0003b8805203b664001e080004908001fd118c09000ca6f6b00020080467f048830802e076d0400440210bc0006057680002e9bb644006c08074b1000da480e0080844100214c82a60a9240002808002e3055b908036083c35300036c8198080007f01d19c8020066674000a22c800001a20d7e400cc03ae8c00ee080d597003c18827c080118d0136e08014378718005e0355740026080a8e5001130800a08e246300003c80089d95c400fc,
  0x6ec50800141ddd00007c0818c9d0011b880420800a57003c3c80f2c1b3200172080887b005fac804e080000d1960e0806801f21000dc02146800f8080103d0aaa6880060ed61400100841ddf0004a481dc080037300841c80040801e2b002b14802c12038c007008014e7000b04802c08006df057e3c801e0515b0016e1b7024026a0801af30023c08004198198000608073e70007a4803605ae400206080006508000672d116d0180080dca90077bc8162080310302c4d08034388b7800200801afb05f098800a020c34003c1b0d5c005a080017f09a368802a1526940032036f70000a03ab540030186ad400a213fd280042070cec001801c2cc00360296b8001e0800641008d9c803e08002a1bb2ec0800a080210d00989480300fb3f4000c08f375700003c8018080044506de6c801408005d1056d348046084fd57000030807808016e10253e08012,
  0x8014bd00113c800a08000c5080035f08991100960639cc000e0807633000d88803c080352d001ff0801207178c005a0801fd3000fc8803a76c86c000c0800cb9054e3480900800359d23b6480a80d84bc00800800287080047f006af500a20c14980006048f0402ee2f8a90005e02cbec00309d623c005a080f7090003c080141535380022081a55b00048c807401bd640096087cc0d000140803405fce800ec05890003ac0801e6d068b0880d44000002b8a10ac0640800ce5013c6880180800b6f03a5188008076b98005808002bd0135d880188b6db8000808001cfd38988804c08011810156f0801808023f905004080660968e9500000c8018086d63900006c800e080378d000a58802a0e560c005401affc00b8055b840002064d180004080013727ce7080664f6c4402a055cd04006e0802e2500107880481305980018045968001608001cd0577ec805a,
  0x8014210011dc8002080029500819880101287480228081f7cb000468800204d78c0006080184d0b40c8803c217af000cc08139690019d88046080628d0018fc805403c9fc000612a1e8000e04554400be17388000242cc778010201b7a400de080098f1d9988839e05738c002a0948380010080b629000138807a08096a9007b34802a080f56300088080ba068a1400281883f400861d18900010030510001a08030fd001a74801e080007f03cc20802e08007db002ae480aa4d7970002a14f02c00763866700302087a64000c0406040012075710008e05ceec000c02bb3c0030173c04005a88da78006e080035f80622480460800cc7003cc080c008134050000c080120829fff00048c803cb64c3c02120d22000250088cb55000060804208000a70b7e948048080033508005650051b5005608023030dd320801e,
  0x7af74001608000a30d2918813e080052900384c868408014cb17d414824c080e071002cdc801a0321e80040080afbb001c6880561d0e3c00066cf0200030080975100d400807808005a70040f0800a0800d1300a07480660802b130086108036081c23b0001bc801205a720000808001190df43080121f0a3c00100800b9900957c80540801e0b05be0c805c0896b9300008c80280800139080017f094675000808026b3022e64805401e97c001c080078b00963c8062c3fab800cc08013450034108150080311901205082bc033cd80060156f18056008063170229e88028080001714b9c8c01276b60c002a080373f011490804e02ef74000c0806283000fb4800e0cda20001ebadd54002408003970314d4802a20dd88000c08032f900ddf0805e0803ab70047dc8066020238001403b3800016883b2400148cb9e4006a0c322800240830acd0001b08006080109301dfc4800c,
  0x5072400c80431bc001c69362400180800241080028d057bdd0038069b5400182cfd7c0022080d5b5008658802001fd380048080024b04f2e8802a0807f5b00091c80400801a870128dc808c267b74008205a798002c080065502dfd0801c08003c70360d8800c4676a0000808f890009008003290297b0801008117ad0002d081864217c4000e02f128018408005bf319c20804e08005656231e480320803e63000fa08078284830049208000ad0541dc8136080dae7005460802c022228003a0f8784000c024c24006c080571301a3ac804421488c00220802ee7001878801a0e82740012080060700ce00807e05a134002404c8740058080039700e34c807e08000290646b0801884f660000e0809e0b000e8c800c0800bdd24691c802803cffc00901120bc004a0ce458005a0793ac001008051c1001434802a02c88000b6,
  0x142c24000a080004f0ef8f8802a5af894022808013ed13c17c813208031c70220b081b00800fe913b390818c096349900001880980825add000578800c202d50008a08001eb0161848016b852d00050110a50003a08a62400205caaf4007e08eaccb00002080464574f402460827d390009d8806266686c000c317b6c00300886d4700007c80100a03d7d00000c8008034dcc00820800a390aff68801a0801e01052f3480d6080028307d1788020080025902c6d8803c08086b3002680801c080207d000b28805aaf4a3c00060828099000228800c277590000209073c00240c7ba69000004807e0801fe70035a880600803f0d0012e881a20806c5900239480aa080b465003b5081080801a0500c2c0862e0819ce50001d4802408035c30257c4800804300c0006081e1ed00010080121b3b3c004608027af0057f08012080007f1f5c848002502bf80016134c940018bf85cc0054,
  0x807c4901087c813c080055d06813c80980800329021974802a08061e100a2208058080422f0007b0820008002e301dbd0802251a35c027608002330105c082d608005b30106d48060042fcc001408000df021dcc800c08e608f00005c807049452c00f61184880048080134f0332b880320e0ee4002a01b980006a08002a503a23c80020800bc3034658800c08aec71000070801c052278004208000830b553c8002572a100048080042d063dc0804c7a79d8002408014b102f160809208022a3021ebc80fa08003130b074882de1096fc0100080818900d6ec809872362c00703391bc01be08005fb05e60081ec0754480006351f44001e08043c70094a0802e08c3040090080028d025ac4804a08001670e0630800a0867bc7000054800c03525c00ecb868d400b8020064007227340800200803daf03ee18801608111bf0006fc80320397280006bbd05c0048,
  0x207cc00180800fb300293480200fd63c0028080358f0074dc80180810d8100063c807a0b2f4800820b771401ca092530018a0801a4d00d17c81049ba37c00420800d690195d0806a0217bc00240926940284085cc5d000074825608055b70002a0803e01f2bc0058080008b075654801201c4d00030080063d003630800c08003d100a848801e080048122589480504b20bc001e0481c0002201a214000e060560001e08086e900d9f480d6516b8800c0080599f015eb8801a0213f4010e070dc803220800095095dcc815e025c5800d2080556f00442c827605073800300808ebd0001b8804608009554545fc800e60fe30004608000efc9902480561497b8002208000530af9d4c0060480a8007831c068000e7a9cec001c081b121000234800608002d704b46880380805aa30094b88004080000d08001371598410060dc27800032,
  0x8080cb00156c805a08039bb007608806818b468000a080224b0108b4800602ddc800a808005d1176ce8802a08023dd002c7c8012081bb81000210801207c074002a2000003b3e758c02a68a594003c03408c00680c473c016c02e79401ac080da1d00501480189aa93c0024080092515c41c80de084fad100029880c4052dd000243fbb9800e014532800360801e07007004802a08024bb00068880401d16d801ce08001eb0079a480080801e170c260c80360817821001610800a080004f8e21748074080024b013ef4808808016d3064b6c801208006f73fd260830e095ad2700002c81bc0816bcd00245c80a6080018500ba00803c072b8800500818a910000b8806c2ddf3000160800b7b003d5c800608005ad03e148809e0801763075bbc81ce3ceb0002a008025e100a7c08034080357b067f3880440800a1f001cd0800a4115dc00606ab324001462059c0018080340101f544804c,
  0x18ec7c00140b6ce4003a0802273048030804414b5c8005241dda40036083044f0001f880180203e8003c08005bf007f5080360a3e24002a080a3e10001b080080450a00034080bbb1001398802c0800241010120824a08025f9002fdc81f4080208907ecdc807625fa28005c0cb080008a080d745003c94821a08056750007f88152a1ed5400ca0800b5103ed00805408007cd6ab2b880da080cb590001b480060800419025538802a291f94001208006bb002e60802208063c5000324805c080619100605c80360826fd5000088802a080078b018de4801e80cb18008208002817346dc804ec0220800240264c000b008005090ebfa080580802903006ff0814008016b5024a708072158e94004c046ecc00024a9890001c08056f3000318805c6fa040003c08000fb274c28805e0802795000b3480b0083c91900008c803ccd157c039022c864018408018e504ecb48018,
  0x80032b00b040801808005ad0052b0802c01f26801380800d550d1498809609fb95f000014808201ff68008a08d47550000248006080f4030052988006322314002a0fdf38004247e02c003c11ab7c004208a4ee1000018804e080044f00543c801208002390271c8800e145ae4001c0803c53008364807e0b4498031a0465d4004c080028100e3048048080017f0694ec802c232a3c002e08001915a223880a20800d3f0405fc802a0801ec10007e08056080fa9d000154803ad494c000422c486400d23f5358000e27a6c4004608009c77c7250800c051c48000e424684004e0805f99002960803c082f9a10000688066c53fec00a608001a3008f70835c0800097080026b01b96900640f6630002a08104bd0004bc802608097c3007490802a07b39400a2233f0802342d193001ce082666b0006048046025878000e097b41d00001c806c08036cd0214cc8064,
  0x1bc510003c0806863000708801809b80800380805539000de880dc95574001ec080007f0e5f9882ba0800bcb0b354c80540805bfd0003c4802e0813c910002d0804e1759ec000eb7da98001208009052b3e6480582bceb4001a08520070000b08042082fa550000dc800408142750028d4804e080006108000df05e879003c25d250007a080094f002a74800a0805e0d000a3880142736a00040080315d0029a0805c5aa61800ea03d73c00400384cc001a08001df0075e0808211cf04001403453401020bfe10021c046478001007cf98055a0800e21001cf48028033f84005a08001f301f26080365e49dc005a08024df008940801a0c6104000a08004bd646218802c22a6e0007e082ef5b0000ec80160ab978000e083fc790001ac805a0800d811ead1880040abf6000b40803481016638804208643c001806a26c0002080011b28c58080a0,
  0x18af98001a02e93400221c13a000384c4cb002dc08001c108003f501592902b601be94005a66c88800382244580078080013908003df014d99003408001010913b0802008032d1018cd0802275ce7c00540801ea1059afc813e08012df184bd88012080011502d53480500800d4f219b6c802885a49c0036052db801c837eb58001a0b4214006c0800e095c751480480802c870314e480180ee60c008208017cb00e41882a20810dd10000ec82ec08000c1080016f016a1d003e080028d044b30801e080103f00a264802a0ba92000180829123000070800608bdc89000074803628b3c8003408005812f9a90801208027c5006abc80142cd4fc006a0800167057930800e7da5cc000a01b3c0000212c35c002a911678005808000971bfbe8802a083f20300006c801a025eb00060181a3001120805ed900060c808c0836299000374827a08000e302a5408188080637f0265d08010,
  0x800029080043f058741007e09b85c008c0804ac5005974801e0cb110047208000c508002c502499d02003174dc004608004c700e10080200dfe40008401d548001c0801f0102ad80800608007bb004af4801e080115936ddb8803c285e4000480800283080031301fd11000e081753d00248c80a60800c31014208803008005e70131e880481887d800200801c0900e728800c080085f03f380806c02694800240751a0003408000a708001bb207df900142091d00084082feb5000a588322081cafb00014482101777d4001a6e3950002408378e90001a8805404684001180819f2100063081b80800da3007220809643910c0004022b540026080044f0120208018080a8050029308060080010f080015b05f4b1002808000bf08000fb1e3661001e1f13640066080dc7b000108806e0800455003e0c807e08000e30374008004093a4b3000018804e080a98b00189c816a080ec4d001be880de080e48f002444800608026ef06c5c0801608007b500609c801e,
  0x255780030080132d0f09d8801e08023bf000bf4806e058d9000ae0c3f0db000004805e1abde8005a4baee4019a0840a590000d0804808002dd791440802208017f528bdd48042be6518007a035cbc0016020a78001e08006d301478480600800d4f00585c80200800eb900450480ca080254302da0880ce0800481605914808a08001670800469015579000404c8f0007e11805c005c08ac8c001c505e3c008c08000ad09da2483340847c6f0001ec839c2f25fc00c80800dab578344801e0800ad90137208010ae4140003801f5d00054080139f1a7ec88004c7abe00008214b700048080017b0800241011f01001008095e9000ea0800c1afb0800980ea4a8001608006550476f4800e08006d302509080a008008ef007b3080480805441009d8080680801e950011b0805808027e3027000819a0802e6f0074448012080623b0034a8808a05d34c003665cb7800060802beb001d44802e,
  0x81ef6b00104c808ac5f788001608201ad00017481ca0802b6d02dcf8813001b01800140af120001808006b900953080100f4a700038658e20003623fcfc005a0a52000058033a50007a40678c01780f66e4007a4bdcd80192296a34014a10bec0014808002f509ec10803c0803c3504618880020e5714001808e1bf30000448006080016fbc8e88803608018d900118c806a08007bb0021a8801e6a104c006006884400f008044ab000fb481ee080440b001780804e0861a8900019c800a08002cf02e4d080060800ddb0d898480480973ec002005f9bc01064fe018005408002650078c080140800241006b3885860b20ec004e07f8f0006e083a5af0001f4802a08001df2b5640801e080285b005b1c80480814f390000f4800a080041b08005c9004b61001208005e791c9748002088e0e7000088805e292c5c003e7d8c00001208451790001e4818a,
  0x8000bf6a6458804203954c00542d4bfc015603c000004e08002b303a08c8504059814000808040f90013248012080c4330033f8801e09ebb4005406ff34000c0b89f650000048046080d1990004e0802408000c105f118801208006d900ba6c816a080003d06e32080fa50ce2c002c032bac002e07fd280050080009d01b008800c01cd000064040c38005608070630026e480640804d2701c44c805c032104004e631e50002217a924002408141ad000f54803208013eb11bb8080180801d23049310803a25fddc01b81b59cc01d41da26c03600802e9d00722c80b209fba000da3e4e54005a08000c7183ec880640432900024080085d00c6a88060019758005408004a3011c40800808004cd21e3b0804608004fd41cb8c80240800aed0f80c4803c20f9940020080360501c96c80a00801733005e748030080399b0021b4804208000c703f0008062,
  0x80621d0015f08104080004307df6880dc0805f1102a690809c08e6f3f00001880da0803ec500091c80963a853800164233fc00063728a000260b3fd4008e189e58004e080755f00042c8002034058000c0800277115d808052072cb400120800095034c98802a468cfc00260801229003bf8807808002cf02b628801c0746d0002a7b2574005608004eb1dd95081240a5d980048a018980138082077d000d088026044e8402f477dba400a00804e950005f480020801aab012bb0802a080023301a2cc802808017ff02fe4480080800cb3004d6c803c080118d000e24808e0802335097b48801e080010f018234800601dfa0006808085ff0030d080e408027b3000758824c4ea030000c0904e800122a8264005201e0f0001808030850013e0809e0a351c001609990c3000018801208042550172748026080092f013df880340825c4b000ae080080802b7b009fb0801c,
  0x8081bb0098d0800c080007f18dbd88024bec9500078080c6130047a0802a08002f9012da4809eaec490019e085188700023c80ee080025138ac4881ec08035710437a0805003ac40006c080038f14fcf8801c1695300066080098f008d548012080045d38544080360800ad9026ed4808c7923d4002808003df0060e4804e08000c126e53080cc3fb988008c03c22000dc0cd09800a42f4be00100080145917496082ba7f84e400060359e000480610d0000c0804717007f4884420be86c004208083d700f270805610a1340004080062b00d284802c0800ceb00473c80467b76c8008a5090c40026080826100afa880660815b0b001b1c805a080371b0069c880404b62b80018080006b080009d030859000230fa0c000408112e500018c802608009eb0661108052d9625400540f57fc007e08000a708000b303dcf900180b1d98001e0800b5d48d64480320804d590023088154,
  0x800025cce9d0800c365c58003c23448000620801f490fe344808208002e701e07880bc6eaa40001e085cdad0000948868080082300d3a4801e05020800189bce08001208063b30009b4805c055544017208f4643000018804e0801741025adc805c080be0700211c802208ded0000e17f9fc000a080d5230011408026081136500015480040c384c00063ad220000e6bc8c400540800cc705cbb4801e08008a503b020805e082e79500020480060872b800207b37e8003c855ca00034080480b008bf880260809f8f005384804e080110b1a3d50804c04801800740803091007d5080fc35e4d8002e087a01100015c8002080499702276880043bb110008011c6b001840800665005f288194080004f08001390b5f01016e08003cb2ab14c821046b0ec01aa082adb7000710802408dd57900002880160473f40030084b1790000b4800205e3b8001008023d511d1988084,
  0x25a2a0005808002cf0584d080180803419012b4080c20800d2d003334807e080c0190018408022080042da5b88c80840802d9d0076d4802a080443f0148e080260800283013e5c80040367ec0012080139d00ac988050080169300f69880a0d803a8001e0800dd303210c806c11457c004822845c004208011c53ce220801e080009508006a103a04500360800f0d117798803c081a8cf000180806c084a72500007880da080033b00790c80520801ee316b5708062c79dbc01da0801e3d002de880160800e2f01e66c803c8dd554008a080064d004fe083fe01a18c02160800ce30e7818801008004d5a306c8801247add40024080118d00b76c803c08022210ec1fc803256a910000c01d2b800480c1928003c0303b000589c1440003008019b505a7e0807203bb2c006e0801aad017360806a08092b90013148024080019902582480180ac434002002db2c000c0acbdc003c080474b005b34803a,
  0x6cab2800220417240020020c74016c1cb50400c2109b2800062c2d14007c6d721400183884f400800bb79c000a080191b01b210805408043f90216a8805a01f4c4003208002871f4f3080247217f805200800c610033d8804208001bb2c6afc805c0a891c000c87d2f4000a0800241008d6080fc5f4348002408000a730be2080da080363b00b92c8096082ed5700008080420800623155474804e19106000de08006f708a6dc8012176f80000c080133704aa28804208002e309dfe4804e08005d5288a7880c008000ad09a2688118080307900c1988020080152b0efdb880061ac224002208001992f8bd8807e0802ba3003054806001f1c40102080019100a5a880b00801505015ea8801e08000b50192c483d802df4c006a08000e30d5fa88048080001313a35880b608000e5385a2480f01e3c4c000a080006b06edd8801a08bac310000ac8024080056500322c804e,
  0x327ca8002604bacc00160452d000ba01d0c400f008009ad00300c81d60800e71002170815408003c710123880e4b90040003c080004f08001070d7149001a01e914000a0801d3503ea00800e3fef540036084f937000098802e01b0cc00020808acd0011f8800c13b7000010261a20002408aa4d10000188050c3c18801aa0800647068d9480f00801b650082b481ae7c03f8005c3e0fb00060080064d056b70806a080615b00e7e480260dbc10006a08097c30006e48006236910004e0800e4b002eec80740800d8d003f048252178688003c020c9000340f8f8800061c8504000e080048106494081a2caf3a401460b3d1000f03a3f30000a096cc7900000c800c080001d3b496c8018079c2c0092414bf000b802d120026001a96000640807f4300b6e8805c0800e5740cde0800465df1800780ae2880038,
  0x8001c9007e60806008002dd080033d014be100b60805b87002a648114080043f1335dc8018080153d000d6c80123b72480078080337902078880120314a400a07194b402780800107080016701a39d0048080021d080050300f9450012023f00007262e51401f8084e55d0000d48244053b2c001401aecc0114080019100938c80d0080002b20dc9c80080d738400580800fa1007f5c804a0cf520001c08006b9003138800e141e5c006c0801085001594801038aa8c00ae0baf78006c080187f070620802001a26000289b7810001e251cc402c60840e8500003880280800a57137bc880aa0318a400120802a55000dc080280802501011df08002082cfd100083c804608f84c7000060801408008830b05288136c81dbc005c01f2ec0346089a59d0000188044080019908002ab00ed81001e04e46c000a08012af005550805a080762d0008ac806808c848900004480100800377d80144802a03cfd80048,
  0x8000493dc6c4800a08008a5007080802c08c60a3000038802808018f501f1e881500805c6f01e61881a40819c1b0000f081d008000c708000fb7067b1001c08199af0005e8806e0406240012b793c800340800295007fb08188082984f0004a080b474c1f80022033f9c011408020470009fc804e08001af067830812008006bb1df79081220333ec01180802fed00173480629ebe68000408683a7000150801aa76fec002e08044db007320801a0800047080004f06ae15001c054834001408110b1000c14803c43040c00544703b40064080353300269480381f0ccc02c2d3f65002ac17c0880138081bf3d001ab880440802b3f0171a08028080175d0342308002809d8c0036080366d001e2080100800373082c80806e47dd1c005808004c717643c8066089a70f00007880260802ccb0007b480400567b4002608007eb104a50800a04e444000c02b224002a0800f31249cf08036112e9c0042,
  0x125cac008a51933000aa0870efd000034807e1fcb2002fe08004bd0ff1d4803226bf400060080015d02f800802808000c10883b0803208809ef00006480d208008db00b7e8801e12659c007c0807489004ee480060805f99000d988002082a6af000094802408023f30044ec83ba0adac8017253421c0006068118000e0931e40010080073704e12c8056080065301c870800408945b5000048804204bc24006e3fb248005808029e90051a881e608000ad0800199048dd5007208006a1025bd880660833e5100009c80545b035c006803bec400520818a0003c0800eed00391880c20828bd7000bd48048095f24003c9495bc0036a989b000100800493007e90800208004c1003cbc82fe0800107010410818c022e1800bc17ab00001e01e07c003a4d00d0006208002a502d494805208000350800133416839002071519800060800dc700289c802e0801d4b0078c08056,
  0x80384701677c802c6afce40016080a72d00a098804e080062f07e444802a88fea800120800bcb0a491c8030600c84003008000c505403c8020bb31a40054080bb4b002d4480400800f4f026f1c80060319800032080c3b50052cc801008002d70c8154809608007bb005af0801208352510000cc806608031a901de208008080143300475080ae37db7c022e08052130291f8804e11014c043e0b3900002e278e2c00120f0d8000180800ab5321030809c08014991fba98802c0801c2d146ec0804c081a1e30003a8801a08013870083d4801c032afc00144470ec006c080098f021f5c80be080006703cb40800c9fdde80030080002b0c00a8803002c5c8004808049e10332e8806e0802f0901d894804002f0f4003808b5753000064800a01f608022e2d4fbc00fc13068c0002021860002eb0ddd4000c08974a700003c8018169c2c000e3751a0002e,
  0x800a1300308880340800bdd7b5d0080060868f1d00012c80025b7150000a08009fd037224804e080042d0056408002082c8450000f4810203e73801cc080f87b004560819208118bb00015c83e0add8b4000608163c9001630800a9f054c005008005571208cc800a0822b6700007880c82e06a8001e029e6400400800277006e1c80083fc5e4001c0816df30000b48036080037100be688018080028d20afd88096080023b00c00c8002046f78000c08006d3005ed0805a0800ad90720648024437684002e0829e850001f8805408018710018f0807e0c9684003ca034dc01b2080061f002c08824a080448301065c803208a1a00004020c58000c738480002c080f94f001228800a98ab94005614da48001c080015b0d167080c20809fc700050c82400806a690005bc80901e93c402260802cff0b8a4080140800b6f001558806a08146b7000144800608072f500238880120800bfb038a6c8024,
  0x80092b040600806601bbb4002e1ab308000e080021d080049d01bf65000a100003d65a52880b6080dd6f000574800a0374e8001a08001af0800305053085005a08003370058c0800408015670730388060068178002c08027a7001fa080600806803010720801c08083530010c8802410c26000360a649401f85ec07401ca24af9003161e08ac019808005a763cc24800208018b3083b3080400800f0b021d5080141f80f8000a08141f50024fc8012205770009801f480006c060a48001ecdcdec0024080a231000184803cc359fc002e45d83001080bfdc0005a08003b9009324800208361610005c8800c01bd30007e08fe80700004c800608008590571d88342080cd09000254829e080035506b20880d42d7300000c543b1800460801fe1015ef480b015cb0c00e8c79c14014008376570007e480160800067025c8080020ac4bc007608015410302108014,
  0x8549e8008c0a5a40001e08020470009f48088cfcd140090080700f0017f480801010e40018085f1d700005c800608001c15b1d2880dc080012502d1e08162080af13006d8c80ae080166d0d1dc0802a0392c4005a8df018002604c064002a08002c503f908808a2030d40006080035b099a7880420803a31000b5480520800a75017eb08026080756b00116c8118080016f0c0fe48026301f78017406a220001201b7cc00360977f9d000010801e0804b310004b480a00801f0d014acc80ce02afc800be10fd94003c036b1c00021bd780004608016bd01c584800c0800b030019ec80380802f81000fa48034034bfc003e258068001608025e100ab8480540801529002ff4805401da6c046a08004270685a8827608006ad00a2d480f601d7a000480801445106670804008005950120f08042080085902cb8c8014080071308007cd00206d00223cdfe0008c086ab4f0000588024,
  0x5801d4003608001cf00e06880540800dab006a10808e0811767004c748054080060d0f87e4801808003590d2dec80320de428006c08000170c0800807c0849f8d0000d8802ca39eb000040416e80060080cd5b0004c8800c08345b9000690800208000b5020b64806c25871c002a0392e0000c322ec8009012fbf800340800745361500802c05f6c8012c025f70005a0841eeb000454804c08002ab00918c800c13865400420b2a28011008024fb0166488124080043f52860080c00800f4703b280803808bea33000050804e0800d2106f584815a08019ab04bcc0801a0d8964014e080013303837080a408000950325e8827a02f37c003202dc5000100800eb93120f0805a080c9b50002ac805a4bb2f8000c0800d1f090150813e0810d89002064804a0455200042080e43100014c8006094328b000010806c6b3038004208051a3002c5c80cc08073810163ac811e0815b770004e08144,
  0x8014e30ca00c803c080055d6a46fc801c08254f500102c801e2c0538004a080564b006d648406080009d0280f8802408045a3031650800c0800eef1003f880080800e5d00f93880760803c1f01b834804808004e1196a7c800c05c5740032057c50000608017950029b4800c08003a1008da4801208018a700117880640800455006a20838a080183b0098048114080f50b00056480029d5520001c0800527d1c1a880203b8ec8002a0914bc004208000b3324dd08070080003b2e77308002318af4007c080015104262481be15e4f80030b0a008006c08219730008c0803008002590f09a080540800a21033f58800a087684006c0f15cc0008089eafd00002c80460803d030538b080c008000bf02823083360a75ec001e01b1c802fa08001f706603c8012082c6ab00009080f2080296500119c806c040b340012080022d046690800a087b4f10000b4806203b9d8001e0809275002aec808401dbb40018,
  0x8009e3011694804208bf6e10000308018080015d080030101a7010006080720700204c805608013ed000c0880182c90a80472021dbc008c43df6c001c3e4fcc0030081e9250000cc800c0de8dc00bc080092f10d82480241a260c015c9f67f4000a0800eed004aa0800c080fe7b0005888014080010f08002cf0101610010242e800008310a30007c2085180006220d3400aad065c8012c01ccc000d60800871a0fecc8038413fa401260800a1f074168801009c265b000018808c08000a708002690414a100520800a39015a2c801420eaa4007031bf24002a08271090000608006afbcfc018608141b90034f882b49e48e0015c0811a95002cd88034032e8000785241f0004e08000bf02a51c804a01a92000540801a7d0b96c8801e2eee3c004608006792c70f08056080136701fda481261b9a5800b40807f3100337081d808002c5108f608018080042d08004d50083110026,
  0x4b8ec001e0cd1800024a1e448051018a4780028080a0b7000be8800e0807d6300e474800c0800eed4f8e2c801e080a56100cf58803418e7300032080160f0013dc802e08000ef0d28d080900803581000bd080120e9214001406c23c007608009d930e65880540c4bf0003806764000540516e8004608006f70d96a48020081bcad000d6c8054080100f057b548016080a70f007968805a08002d70203dc804408008e9001d5c805e081523b000a808006087a777000024842608000df0b36288026042b9c001e06f620016c0806fd70004c88116080922f0033f481de0920a000a4039b6800120807a1501232c80280806a9300083480180805ffb0014c48032302bf00030af56d0012a08ed640036080009d039630808c08098cf008fd88010191568000e0f55cc000a081846700019881280800679177d4880f0080009708630882100800f4f025c48800a0a29f6f00000c8078,
  0x80164f00f5b08064080276d00a0388056161b9c0004022a040006453288003c72de90005a0679bc0084174c3c00489cc894003ccb4fb400620811f6f00032880a241d22401daca1bd001c80800dcd06ed4081140813a3f0007a8823401a750001e01980400122313d000be080044301b45c804e08e69800900800a8592ce68800e1eab5c002e0800313005ca08018080083f042e708042080153700fd2c8030081c19b0002c48030081171300378c8020a2b98c004cd9836c00242d6a7401323f9dc8003206226400160800773012d38801e0a437cf00000c8012080658d000258819e080014bd1d50480065dae3000b608037f300afe48042080143b00da0080160800049080009703a945000e08096a1000638811843198800f8051a780076081f58f000f3c81c2051018000e02872c009008c554001608004450bf7c08002,
  0x81b37f0012ac80180808a230002148046080008908001cd17047900260d86f4005a045508009608af64016056210404d608016db0a4ea0806c039f0800f00801d9f0d0958801c2d43b0000209412dd000014805e2b8690001e01f22400620800b470017b080a292ae24009a02503800020362cc000a0800b29073e608026024f74005e0802ce901a32880320357bc001c08b2cc00c008000f108001c1101e45012e0800dd5018fe081a2bcadd4005a08016451f5c7880420802c69049704805410626c006c2694cc0020298b4c00d27b050000123f3f2c014e08000a708003cb04284101fa0800959002864802a2229b8000a080010f02634c80261c3e28001c08040f70038a080022ab85400ee080021d03768080b008026c90034a08046037b9c00900ab1740048080289703f35481a60800dc702579881d404f5b000220800175080026b0aa2ed006e,
  0x806253021cf480241d8e04000a20ee00003e9470e4001c088c69900012c809697b8a000720806f4d015ec480743229f400367e3298006a0534e400260e6c9800220751bc0038028d24002207275000140375e8005a08faec0120080005306a52c84143de6c4001c0832c510003248030b1024c0008248b7c005e0800025063b58804408035d5000aa084000e436000360823c590000e4801e726d0800380841033000268801c01d9d0000c0800ac1224b9880320c3588d000004800408003770086ac80180800cbb0c5cac803213bff800104a3fe8007802404800320d7ef4000c08003470296bc803a4d63280036080049d0088ec81ec01a91c00aa081c4930005208004080015d1288c8814c08000a705d2008034447858006c16fbc0003601dcdc0050080759700022c804e080035b0075e88012,
  0x80ff0d0004648040081b5f90002c4800c02879400144ee22400761a84b80018128868010202097c000c01e4bc0008082235b000884810c0edc840098042be4010630fac803d208c33bf00003c80140273bc006c0829b93000d94804c08007cd1c233c80120800cfb003d98802a105dbc0024571c8c004a08089630005088012080ff4900023c805a08003f50f1d90801e080026b0da9148172128250003e0818d6900220c809611f7f800f60413fc0336080047f02e610801c081b2710008e88018080006b08002690909a9004e08010fd073d9480121b190800267322b40052080ae2b009df880660800d850382a4804e02d4b0037808002c54e0e40807e0800f53013cd4802c080c1db00356c800687106000102a9cc0001e0804043006aa4802c080156b030f7c801806f5fc005208037df03946880028a1bf40172069510033c08105cd000bb8800e,
  0x2518cc019e0987c010000108036080937300bdd48028080011509d26c803891153c00280800971001df480300801bd7000aa4805008022e1024404802a080040f01a4e08088080001d080016134cfb1001208006550a99ec8014453794005a1d527000040800239015b888024080667d000600850c081495300057880d6279fb4015208000b508000e3022e690058080a5110006188008a3cc28004018e358000249f98400040800b2900b4fc802a0800b2301dad8807847245800140800e3503f7a0801611f22c0008143c3c003408021f10028bc80120811e99000258805a08002a50564b48048db01bc0030762f3c005403cbdc00680cb80f5000004801e080010100e8c08004081cb730012a8802a083416500006c80680c9e5ab0000048004080877f0106d48030042c840020080075500da4480760800029080010d0ae6010002065e34000608143210001d0802e0306b400ce3e9338005e100df40014,
  0x4e180002a08012c1006954809c0374c400900800ffd002d8481bc03b72400b0083b6650000f4805a080485b019b98801c0b6e500362084b57500016c800408061790004a4804205304000144ba0d8004008007cd0192488168080167511a9d882b401b320004e4da254001c080010d022b3c8012bedbc800140802e3f03c740803c16ca08003408050e30010e08062080033d015b8c80180812ea70002b480e808010af00132c8018081784b0003cc80381ef70c001c0be50c006c08005db0f9c54805c0803ae100421c809c08005271a0474802802eb0c000e029f30003008005c9b02390802808000b3080021d040ce10062039be4009a0839f430000a880063a04dc00d808002b301d64c83e4080b659000ec4827808a6ec1000034800c080050b007984801837c44400220800251017e38802664576c008e0801693095a008030080006d802e608078081aa37000690803e23931400e4,
  0x1bad4003e0439d0006a0800305096ce480de3a5960005c2f1bc8026a051634012a080012503c3c080a4023518009c080094f0238c0805862b1100024080033700466880540800ed56616e0803609567c000816ee14000c17f81c0058080465d0007bc804429c9b400160800a9f04c338800210e034004c0802f83003fe480600800e21355b6c807203439800ae09e88c0116080134f0141e082ce080fee90014ac803e085956d00002880be080083f01674c80b40800869024414801208009eb06eac08090080079f20d72081dc287168000a08004630053f48056081f2770015988036081058f000184800a18340800240840d4700006081e0080285d039720803c09b7d800380c2c180028080176325b408800837157800180218d8001e08064db000d6c82f40800841007a8c807808fd8cb00003480fc046154000c3941ec0048b31f74003a,
  0x16ac88006205b44400d608004eb008f588110080356f000538809a0801d3f00bc7c82be08001611530d88012080033d03288c80980800ce3013ed481060806b2d006918805c4e19d00130080065302ead08048aa7e4000201eba800076055e2400cc0899c8f000024806288617800be080002b0ea96c8002a1e538002403b8d00094080134901c848821208045ad0107bc80c4080178d037434801a080010106b878800a08006fd01c7dc803c080034708007270071350002082090b000088802a0c6a6c0040083e25d00045c805c34781c004608000fb02544080b60803cbf0007ac81d80813f610038c4809c08158e10000b48020088422100004c82920807ba90126d8800e121544003608161230008808022080016f22f41c80c00801efd00228c8018080254f004e9c800c08014b10387fc806e089468000408000bf018b70808a01c08c008008013930095ec803c3059bc00a208005e70086c080962fa7b40334,
  0x81693f0001688008bf7b780004621b7000b41797a800080800119461c4883180802d65001468812c0801327006fb0802a08001bb20cf14802205ac18002408083b10150f0801408008db0244a8801e0808803000f2c80280801ee304ff44801e084861900030080c60802f5100062480120892a790000f0801235f5140096080031d467400807408fd2bf000038801c028da00020059d20001e0800da3213d3c8042080059f0361a080d2080b131003f5c810699cab003720807b9b00036c800e080042d0040f0802208003131a76e4804808005273e8c8c8054ad6bd402c01483fc0030065c5c028e8d7678007844981800220800761050ed4800608193030002b8801408004690120b0802e03951c0020023a4c000a080553d0002a080420e061c003c080005308001670640ed0018231744007442cdfc00100abec4f00000c806208004ff0c42388012080051700d87c800c034f2400b2,
  0x8006410ded4c801008561c7000324828e80b3e0009e0800a31007634800408363af00018c801a229ef800300d72b800400832047000588802a0801a2f004b8480500ac0dc005808049e1008664801e0800d210233588096070e3c00741626bc016c03c8c400069ac530012c665088001e04c97400180803a870366548026080016f01c52080e40800773027a58801804c9580024038ce000ba3c514401c8080007f7b139481ea483258008408021351362008038080a4ad004db082b808000c7080073701402100360807af9002714802208003a11b7e90804801d760004408164ad000aa8805a0c6079b000004800c1edb2c0004080090520841c8048080e3c9002a6c815c0831c510001d481260fbbb0008c08025f900c1a8801003f8280024080006d0336f08026087c99900004c802a2e3df0001208004a30244e4807e0800c835eb95081960800107080013300d795000e080033d005d688340,
  0x5560400341e73bc002008001df011654c09608003970297d0802e080040903ee2c8080080064d006064815008001eb080022302f11d003a0800e95481b0080b40800493004608807808010b1001218804e08000b305c97c800e650dd0005a0800edb0045f4802815d40400620823f15000088803a12503402ac0800b51020a54806c08005b3658fa48044080004322de54801e0816b770008c0803c080477d000c588072046d6c0088080035500a35c82c4080046900410480ce0800acf0424d080dc52dbc8001e080004708002f9046a350024535b2400320808a5f00b1d0807808002411572a080d603ff24003208004ff005b108004080075503f8588086080015d013cc4801c088264b00003c80fe0322180012081021700010c81c0475a040002040360001c83047800080804fcf00abf8801e0811771002204802e0803e630240c080ae1c2cb400500803d1f001274808408a5f7f000064802a18962801c02e105801a6,
  0x80cb290007c0801e281cbc0058080c8d5005b5c80a8080036d045eac806625648800140802fa500b4d080240824a2d0001788022080684d00c2dc80120c7ce000080800c730482308078583e20004255b5d403760801279002850807a08011a502ba2482140800623002e4482de0800dc9068288809607443400d623574000060323dc003c0800101136fec805c0806f170063ec8016080074fa72368802a025c2c001804de8c0020080314b0006f4801c08009c7002c04800c082cb9700012c800211e340001e0800377138ca480a01b3a74000808030d102f24c804e261c08000c055a00005208491630000cc80c6080179f001d1081a609912d300001c85b6340ba80044080005308003a9053331000c08002ef0497d8800a0807e2b000e7c805608004fd695438800acc207c00480806d3f0019d4810eb9d0d800202a245800040526b0006608007cf53f5d4804a0828b8f0001108006,
  0x3cf100036080c3c700064c806408011f50031d4801a022508006608013d900e3bc801c082eb0500096c803803937c00300801c09006c1c801e080050b34d7b8803a0804c0701ae8c80367a8188017c08011a1020d2082b0080475d02394083da411fbc01a808001f708be24805038c54c00580800283161dcc8002036e68003408002f5cfd680801208000fb08001af154165005c37707400400a7b1a700000c800619171800144fe530002e0889fab00003c8062346330000a02468400200641a4001608012b3004d708014080019903b4c88030032708007001b3d8003208015f70050bc803c08029230008bc804c40035c00d408037f1027e84821a0801c3d0366a8867e080028d08004bd01665d00140807187001e648070080020b0800407007a35003e0802a6d0b112880180800c91005ba8801808085e10066c88034081625500075080081436c0003c0800b5700cb08801608716db00006c8038138ddc0036,
  0x5ebf00072081257d0002dc800e08006df0081708054080097103f47880243e00e0000402b308013e08000b303438c8002087c1d50000588048080101f4408a8807c08059170100b0845808001370800185074ae1044a1b161c00540a44bc00060800e87001958800cbd1dc0001c080024b0076c8800c749550000c0cbf58003e080142132b924807c0808f4500135c800e0801a3511c558803a08010f10014dc801208066b9000b70800614c30400f0080010d03d764800e5bdd28004808009e300b7e88048025b2800280802615009af880260826dfb00017c80125bbf88015a0a218d300000c804e2b6f08017a0800bdd22428c80b40800647009aec83ea0801f4902257880320806341002cd480a60809d0100019882ee048144001418dd740006046018001e08012df012194801e0dd2f00012019d14000a0801a51006af8801e0827a8700006c803c580a7c000803b4d40012,
  0x14c6180016080048b009dbc80c6083012b000060805c08036cd06f0b8806c08003730826d080280800d8d035280800e3469cc00280820eb7000d148012080d2a7000e1080320841309000514801c0801edd019e0c83482f229c041c085f50d0000dc813608005ad40092081100800265080076d007101001208004930800985003035001806907c001c0825aa7000324803208ba85f0000708030081e223001090801c080b21f00400880362aac14000618b70000180816439000270800c06bbc80032080037775b80c8102102f50000a0842277000054803eaff24000580803ee700063080f20801c451c6db481a40802441004d8c8054097857f00001c8004ae20ac03da08002cf00f380802e0800f47008cc480600800aab27b49c80140c0d3c004097eb64001208000c1080010d024ee9026c0800595095d4080521b30cc005608006790e8fd0807c09259800380868dc50001b880360812f7100358c802815ede4004208000530405d8803c,
  0x8030ef03ac2c80604fa90400189ca9bc000c544ac4003c08010933f7044814608000ef5bcc7880be0f7a1c001e52f1700020080e2ff0002f081180c690000120801d0900d0d4826c0800a3d012e6c82be3e657800be2ced94003c0817e3300078c8066d9fcc8002c022870004208afc2700007c80120822b110000b8802808002a1008dd88030080024b011238803c0bbda00036080a5530002dc80140e9d3400c4080017f11ced4803e0870d1d0000988042db6254000408015830042248020081a0e10009f4804c4d76b40116795148017408003b90681508064104a7801bc08008a5008d3080b008161e70009b082740cb478007e08053ff002604806e08003fd00635080dc6a3c98004e6f4ee4014c1fcff400d608aae99000018802cb512c0000a04812c00200800d6905ad54802808002a532b86c8038ce8e340036087ce230000408054,
  0xfd364004e082a4cf0001d8802408008211fe8808006c2d37c0004215b2c00b408000c7029c64803c0800a930b96dc802c0801d3f000c0480120831699000050803c028438000a0800371004e8480500800c9d020b34804607393800200806cc70002c880100803e09002bc880380676e8001e08001f70b652480ae223270005a0800f4f1719bc800c032bf4001e083df49000208803a10eb94001808008290ab60c803216c1600006099fec002e08007c3007ab88044080760f007810802e33909c014a080247f0cd80083d44df318000602afac02040800ddb01686480e426158c0192080011b016e68802808000c7080018d1e6d390072074dfc003c16364400bc080004903a6dc806c0802aeb000ba4800401bcb4000843d534006a080159b02a63080240808d5b00361880240668a000180801a930415b0809c0667380032169f7c006608007eb004ca8800a,
  0xd31b640006080042dd1f75880160803a5100dd7c80020806a69001448800a19a8a40030049fd4001e140028003c3e337000a808002f90092a080480890d0010204fd04005408000df08003d101b27d006c080065300da3480b608001e708002a5009221004c08020ff0016388114082ef0300006084e0080013d10a3a08044080306705efd8818408016eb1e7950811008004c711e0908048159c20000c080139f02e6d88076056b2c001e24d4a000300800293005640808a752cac00561d9e0000060801e071ad57480660463b8002a080af4300a8c48042082eebf0005f0801c08004cf1174f8805c02a260000c053428002a08014e3101da4800408690bb00018c805008012c1021d0c80048b661400080800313017584800a023be000121c0e540092022928016c451e00050408016f710a20882c4080857b001d10805c0a406d100000880060c4d84100000480104afcdc0014,
  0x8006d3078190806c0801565002b8880040826eab000330801a5895d400be107ee000565d325401cca4316c002408059b302216480540286d4000e09fec91000010804c04c398003c080287502eec0802608069b5002b64803408004552658b48008c64da4004222545800220800dcd015b04802a0808821000a208018080184d01f110805408002d700f73883e40801a7d0231c08228080015108006490132910054bd95b8003008006a305bf08801a3508ac0064123ad40036033a8000060802069064b3c80320ffa700018080002508001191c23a14012080210d0495ac804803a76c00122f96f8001c09f570007a08002a501659481420f22c8017c01f3a00156080475d0022648012083408b0000b0800a244c74001279b82800a408003f50b1590863a08171850000cc801473513c00100aa28af00000c800e1b0a48003c487840002a04cd9c000c,
  0xc82c400d2080378d0003f88010080121f0d9c9880ae12126c000c1b71dc00267a1448000608025270008ec800608009f70037a0801c1be148001e080933b000b4c803202c9c8007c08001a30234f0818e2c61f400cc08723bf00004c81f20397e800ac0801aad1201208024082d1fd0004388044022930001e08010730025cc80281a38ec00180b61e400740800a1f0016ac802a080058f04d008806408001f308005a700dc5100f008011470ef01080180802f5100e34081dc4b962800048fe680005408074ab00157880541000071c9069080fc0802c230c3d6881f208000fb08001370696e5000215faf00036ad233c0052080092f1a70c0802008002e3008900803c05667800309f3148003608016eb00772c81c6924330021ebb024c028803f544003c0812479000194800608030fb001a60801208e3c7700002c805808014cb0b1684803002dd2c002a0852780014,
  0x800955038900801601c734002a41ec8000080802a25005ab08034080fcb50032888062a0d1f401a2080037103c00080720802ed3010584801a08149270002a88036080483104083480181b784c007e034a90006c860a2801360801c99003a7481d6a6d4a001ce0c41b3500000481c8080061f06098c80ca08011c33ad6a0806203a96c0040058e24004208136db001e7880620bfa5c7000004801004f32c0006080049d0062e8800e080050301dd5c8022080040700a248804208020ed00426c802c03e9fc00060801a05000e20806008135230006e080345e70e80048080c94100040880320805e570083fc845608003e504ad38803aae56f403540800d55574b9c80380800d8701f69480047006a4000e0807eeb00fb08807c16e2d0004e080006d080025703aaad0030080026b0800277013f8d00240358ec00380879bb30001048030bdb6b4006608065fb016df080400800f25001650804201cfd40008,
  0x27ef40024080d085008d6c801e08025e1013e0081080a59f0003e053a7402382b803c013404bd8400e40491b4005208009f52ad230803c0888a47000078803c0813fdb000b40808c6604b800165adca40032082e92b0001788016080384b05072480c8080619d010f3c80be08033ad0010208060715020007a0b744bf000004801e080074500571080340815ee90028688006080c4eb000564804a0459b800400b0688007e01e69c00680800b290e3e94802802a23400ae080dc9f0017108062080238f02eb44828c5687dc005010da140462080637d000f108012079bd400240802db504e4ac802e0801a2303cdf8803825f418002808007eb027678800c080015b00f030805a1ef80400620800f1700d86880d2080155f01958c80a8080beb5001a14806601c048001e080374f001ff480700800f7f343a34800603d4d0000c08028f7002e68803c03eb200050,
  0x800503368f148010080134f034f74801a0800755010f408012082d121000254805a8f35e800420892dc70000f480240801c8b0024a4800a0234d800e60800d4f5dc794803608121750005b0801c01f8a800f802037802b008043370509b881be082e95700066480880a82dc000c96429c00600815e1b00018c804808002bd05f7e48026032ae8005e0f822c005a080015d034d588008813d78008408019db00368080642d13c801dc080035b005600801808018c10051d0803c080061100357880a001b2280014096a29300001081060800139080025700e545002c95489c003412159c004e01a6b8001a0803be300115481da080019900b8a080c008040250008208018ca4ab000760802ec109a5fc8024082ee0d0005f4804a09c2b7100000880fc08008cb9a8ef080422b35f40022080020b0994c8801e081ebcb00039c813218e1d8002a166ac400060809743006528806012a4280012,
  0x8a4b8008e02fc34013a080380b00c98882581f3eb801a414a3e001ba08010e70031ec80a80800bf500681c803e8445e0000a18243c00ae0f7e30000e083a2e9000094800c08006f10042a4801c01abec005c08013c31988548016087c825000060803e08004692a6acc8006069de8001c3d4760001e0800c8900240c800e080199302756880780b1568004c0803d9100090082ca79f14c02100800115130524801208002a50623e880cc0543f000d227e2ec01382e0e9c000e0802dd30350e0831c469ed8002cc5d61000420818739000134800a1e7fc800380800c4138fe78801205b78c0006320008001c1f3fe00020080f2330021a0801210022c00060806511024410800c0801f49084c38801c528060005010001610f8800804202e7ec00d808071510015f4808e01a850001a01ccac009a0801d091679b8801a,
  0xb84a400286888cc00545c6364007e080048b0b091080ba080015d0132fc8320080299b0174d4806008019b5003d7c8036080082100229080127b902c012006502c000c14c7d40016ac08d8000e083437900069480520800bc30f4f38800c4dfc70003c6eb278000604e54c000e080036d026a5080100800071026490803e0889405000104800a08033350027608098080835d0006d08030048ad0003408002bd113bf88014087210d0000408016080055700318c80aa0806409001240827a0804b130062dc87dc08c99c000408020b1005fc480080bafbc00060803dc10003d0800a0839a6f0001748018928d6400129bdc780018081a8c3001ea8800602fd3c00140800f4f2f04a480760d1208002c080f7730004a0803008000bf65b3008034080061fa34178805c028a20001208931e100002c801c02de4c001e08004250064c8800e0802b33006bec802208105f5000af880e0,
  0x801aad000b7c82de0801a351828c08120a30d000340514f8000ce04540c002a08007f704769080a60800a63017ba480921a3de000ae0800445080058100b78d008e0a723800180809793000378802408169e70000f0804e11247c00360800683500958800604fbcc00020549e8001e04a59c0028d7b4dc005c0801f85094f94802a08004eb011980804605532c00a88cfafc02ba06e05004920806109003e6c8028081e60b000384804a080201b059ff88096080c6b90001c4809008047dd00419c800c08026ef00562c8046031a8800440806c2b01cb5080280803b39066de080560901c4001e029348000aaa58cc003c0800c110022d4802403afd4001e0800409087f78802608032f30035e48004045804002011e27c00060564c8009403ebe0002a24381c0050080175d015284807c080177b00162c80ba0800029080006b0a4c410126080e2d90001448338,
  0x1db044001a0366a0000c086269900005880100801b3110c488800e0800aa9003a4c803a08015cd073b188062242b0c004801ebcc000a08017f31c2c30801401a2480094080033d1c54e0800208004091ce97c804e071d80001e06174400360570e8002408035dd0271d080462000003a018bcc0380c373c0042080631d008110800c080110500206880a80801bf7041168804809605800fa0800b5106531c848e080768b005638809a080030198741482400803ed7002e8c8032038e10007e08077ef006bb4806a04cc20005c08005b353fc48803408007db002100803032aae00042086f7c9000024803e059ce000460802fdb002e2c80440801c090abba48034080006d080007f023e75008c081ac1d00044c8030080610f0047fc8006131420001e0801d630513648006024ce800181062f800040800115059b20800e080060d00280c806c08000b31385e48046080031d3024608044b037e8008e,
  0x23014009a08000c10800685018889001a01edac00220800161030e70802408005bf5639e8802a08006fb00c4d4803e08072670032a8807c08011d74486e0805006880000100877f6b000120846408005db00729882580800b5100aec8802808136f90000d880480802ff5050988800e0389bc00580807af500144c80601b09b400021471e80028080111506fa68802a0801e25001524801208005d1156030804e0801297000ccc8002080531d0052308208080ed9500438080d4080044900ab98802494cd90000c52aff8002201bce4000608089450034f8800e0f956c004e01ec500070080003b08005e70b6eb100180849f5d0002a080480762f000120276cc000c08024c501836c8078080234500abcc803e0800f7f0041a880de0ca0b400be298e9000c6080110b2b3c74842c0808c390003fc821c080009508000fb05a30d0050080006d0fd64c80360796e80054084f00d0001a080401124a0004426cfc80022,
  0xa0d45d00000c805008076b70015ec805208007ed01f6c8804a2f5244015a08000c5037620807e15516c0008a4440c00160800d13060b58800808020ab008fa885640800f31112490808807740000300361e0000c22942800388310f8005a0801d690007e48028080047f04e4bc822a055ac0001210bfec001008221e300008480320b4db4300000881000a7dd80018c01938000203488c00041fbe4c0056a1725000040aa628005a080a757000e7c803882b734007c04c3a400184dfa0c002a08082fd000bb8805a080060d6526748048080004f032b14805a34eed00024094ff8001a634c5400040a5f0c0014080033d3ece6480280242c4003ec7251800280800ceb1550b88012080b52d00171c8018028a04003c509034004e080109309f7e0805c03224800700749e801b80804d83002b58807e,
  0x8000470800059070f5100d808002830c3c0080c2080028d0059e480060808b0d00305080720817e870007848084080010f00da4480720801c8b00f1a080040808ca70001c880a81e9df8001228344c0036087225d000198801a0801dc50c813480100808a7700eeec810a07f0d0020a0321140240180002b1687cc83b204447800389976b8008e08000b3178df4801e0399f0005c02a9280058080010d1e4ae880020800ad90046f4801208006174220008012080078b0064b480220805399000d3880240800d0f2643f0803002ca30001816794000a8080071f003390803008006110133b080fc0800f070190c8818808072f5001b3880d240b314037808006070049fc820a0810a330000e08028cf0750003c081ac950003d8803201e9f40006038cf800a608009431800cc8014aa3dbc0022080068320307080061a2fbc003608011c5004de880320800595673b2c800a08006fd01e480807e020f04006c,
  0x88f83300009480100982ec008a08039830008d08048062340000e08047a50007dc80d2080063d1853008040865c80000c2a7b78006c080010f08001c10ed271000609e273100000c801208005b305f5e0803e28b85c002815d4f4007e08002a103ef58800c080028dbf8c8081e28f39a4046608033790528f080a22bb15c0204520524001e067008001a0800de70023bc806008003d759818480a0080c97900012c803c08056b100029480083bbe5c00280801ca500221480b6080096b0037f0806c080023901eec8800c0803631000a0080840e8e880094080055d004dd080080800fa70336408040c7b8400020080064d600500801c08005d1016338805c08000f1017bd08018083d4bf00022080ae0824bc008a09f790008203986402a2080015b2f4b1880d206769401e408008c30030cc81a608dbff7000050809a080085101b8948012080458f01c128801208019cf00459c8050093cc40052,
  0x8009f708d98c810c08021d7000d7481aa233dd80038670ef8001223dd64013ca5acec00fe08010030af810803c08013192f06a88112080240500c8c480b609dc92f000008801e07becc0030060c2c00487f2f140046080004f03fbd08288395dc000240802063088908801e105dd4001a0800449008be88012081769300039480120800fbb4171c080040800af300721880060800101378c3c8050080059500bd74803a08005272494088066081b42b0007bc80f8080155f20adfc82b20467c8014abf038c002408089950006d480240800aab17c3fc804808071630066148048028dec00a0024f2400bc3a9f64014a0811f51002cc88016082474b0002dc80c606b4f0001445c3280084080011512878080285f6610005619a03c007008016c30029c480020800481007420804208012df1e440c80520800067080008309a1890006080de9d0031bc80183aa424002608014330441108036,
  0x408b40004e6a0464007208166990006c0815c08000ad029958806c100590000c099f78001e08006852cebcc801e0800d8b00246080500b9300004803559000540801a2f194ba8803c8cbaf0004c06e718001427b8100004c99108000c08005d502c790803e0824143001124801e080075701e3b8800c05a8e0002e0859a9b0001a4819a080346906ec3080ea0801069011a4c811e0803cf105fa00802a191724001403fb14008e0802fe7000b2880265341f4001c1451040062a262e00024082f5c90005f880220803a31000bdc83720884a430000f082240d6438004008031270011e880380518f8006a0800329669eac809e1ec548000c01e1f0001e08076df0018ac800a08001b19f7800801e0d09140018036ec4002a08003d703534080ae08023bf003594800804db3c000c080074b0deacc800a407bc8003c080463d00aef08056,
  0x1644c000122b9fa4004e08002771afb808026080013908002930674fd00dc081c9c70008f4802a0800a81206868803208000a7080010729401500be086047f000168806e0e603c009408012733b82fc81da0e0730011425351800240862c09000120803202603c003008045490024c480120fbd38000a08095170012fc8032178cc000ae1fe464006a08002330096f0801e0807e7300594c80da08d696900002081d82d6f9000200fa490000a0800f671544ac80440a24cdb00001481bc0800a8b09dfc4828e7cc580001618540c00180ae2c4000e023d580034080c5ef002ee080d25555dc00120804aef00088880027b2f1400040c60e4009e072590003429c9280122082399f00011c85269bcdd80002080020b0419bc8004081ef17000f9c804a08023510bbac880100738180024080144d007d708006093b5ab00003c801e0800727033f18806c080002f10000831269310018,
  0x800c1108278c807649e168004808000df08003a9011839000606cda40018c3d914005409c30c003c080de7d000324804a07c01800847e99a000b40837e130006c88456080170f000ca4806a0b1558008031dfc8008449fed0001c080729b0156788006080035f00eba4801e083ebab00015080420416f40080080de2900654481600802c810afdac80120831dc9000108800e04f8dc006408055f300531c811401ce24021817d8b400400800ae5074a0c80420800eb7161e98805012f7b8006a0803c5303e3dc800cac3b9c000808001a3472cdc80c0310b5c00241f579400340800df300abcc800c1735d4003e08009a9052298807e08174fb0003ac83f601cf4001200d288001728c958c0078081429f0001d4808031f5ec004e0804d6b002890804605ff94003e08009d9b1177880ac080283f04e690806c08005fb4dfaa8802085599800ac,
  0xb3a94001e0800c9102f3388070080184901099880ea27e39401220801993003df0807e080143302c68484d2793d10000e17345c001608157990031c8808a080311900966c803208024df00c73080480800dab07df20801008071950003c0803c8d808800080d8b680042080100319b334820e080083fdb3fa88002080e8370003448058860d6c00204d03d4000a33aa70002003cbb0005808004cd0c4ce080c60803aa500443480c8080b43d00035c8022080022306abc08078080201d00a8f0804a0d85d400222c9268003801dd68000c08034810028f081ae4d556c002a0801a11004440801408003e503bc7880060800a990032fc803c083bb5100016481b003f67401a8080030101c6a480bc0c1d0df000004817454a83403120805a2900082080300800d81001280801004fe60004a080017515734c800a02ab28001e08000650282fc8036080013308002cf00ed91003c08002dd0056e88002,
  0x1b43800f008013690bfd78806ebda29400160a0f50002008037d5000a10803a02682c002a984a980008039d28002a0800617102e2c804802d484000608002e70e427880180905881000038807c08083e900de608020317c20001603e754000208002958a8a10804c08001070c2088800c04938000080806539019eb0801605f634000256ad4000ae080254f000724803c0816403001ed48136080388f006600800ea30d44000c08017a50033dc80120803775001da8806c08000650bf810800c080013d01dc3880420834f1b0000f483ae08013810c816881a21dbd1c0104c4864400d8bc1554014e7ad6c0002ac209ac003e1651d0000a1966a400120bd3a8005c1e7d80000a080011b0770ac804e08000950b4e10800c5ca9d80002037c640096078db800127aae0c00580800ffd0052448068080138b022e648030,
  0xf0608004cca45e00044080017f0144e885b00817035000d0880321c432c005e081ce05000498801a0803feb00589c80e20c40e0001408005e70068d8802a08ba1d9000034801208107f9000280800a0800943025b0c80c808023bf0038cc811a0800c5f1b2d38802415caa000cc0807a9f00590881240800e096e088080381480700016080074f06ba3c80122c6dc0001808003b36922508006080040f006edc80720800df36430e08080046ba0006a080035500de54801836ae5406b608063050003708018080493701840080720805a8501cd7480100805e490009cc8042063948005a3ea59400020c9dc000464fa5140032534d1000a808009e302878080c6080111500148480400298140006051f78003808004a90a082880180a18b80028080099b07981880480650b800bcafe9d0006008045410048508046081002b005184818c04d10c059442639c0096,
  0x2ce5c002a08005c90066188048575b080050808e38018001f7080066080015d8e7024810e0800049092e0081900802e7f002ee0800c0803d3f0017b8801eac75a4003808006df007244806006ceb4007c082068f000c24813208176a7000600800601cfd4002a057660001a080036d0f43b4802a843668001608000e9a8acbc80b008024dd00a4a4805208006bb033a6880a2080e96900015c84e2152ae00030080007108000fbd9fa81002a07a0d400160800167291900802c01bb78002a02614c004607cf38011a080006708000fb557a9d003e1c9ac8000a320e5c006808007cf62b3dc804808002a10acb5c8082080166d144f6080629012f4001e080236b03a2e0800408970cf000018806c080006708000ad486fc10050049160008a082c0ef000134800a0378a80024c8d7b0001e080008908001b102f0c50030080025725680c80380bf00790000048048c76a3c009008039ef01e7f4801e,
  0x804789028ad08044d473080076973cd4000e0310c000581077f0005c1d0488001001ed08003805964800b208001cf0a8ef480d208008ef161040801e01a6f4003c08011a529ee6c8042064f0800e604cf94002e0ce760013410e428000a08592510000e480445a26840018495dc4002e207150006805bc0000581ce150002a08002cf4faf348072080119b07414880240d21b000e008936c70001108250cc9750030008043bd00fbd081ec080003508006df06e899001408008335199108016080098f17b0bc803c057f0c00bc080006d05d0d480300800c6d001a8480100427a4000e08003f5007df880180800049080010f06d019007603294c003208178c90001188084080031d1c4230802a08035c30005ec80121681d8004817e04800060804c15004a2480225434c8004e080138b0040d4803008114dd00029483fe0800aab001de0803a,
  0x2f3ad8000c08005ab29b200802608008a51171848028080eaeb0020dc801a08023270d7810808e0801ce1002724800c0501e400660804c8d00cc3080961cef54000e080080f007088806003c8d8044208407150003cc807419b5cc02ac0455d4016208005e7006ce0805439c0c8001608006550185ac80360807dad0022e0808424ef28001e09bc94006e080108500cbc0801c1b9d08001a27c1ac002808009850078fc80ae08004cf00ec88800e080026500e06c802808014a10017c4800c05e5b4001a4da8f0005a20671400220800bcb013bd8803008079ff0026588048080094f039d38808004d8a8000a080097108e6ec832a0800b51560fa0809c355ed80038036e7800280801051170718802c0803e33003130800ca549e80066231cec003412bcdc011c18dfc403ba02edc801c8b673b8004208000b59da834801208002bd68dfa08028,
  0x803e87006f548066080000d372000801406aa3801ba0497ac0006041208003c08006ad1eee20800e0c46ce9000004801808057ef000b6c802204a4f0002409baa800c0276ca8016202186405d2080013702e2a0808a20c53c003002713c000a0800f4d1614a880140241d0008a080f835004a6c80160800095036c908020419350003a0355d400125aed7800140800cb9064d308046083b31100008480562ccb88008a07c1cc002408098150020a4803408001cf044fac809008a18c001a08001f30307a0800a04e08400200801e8f026744804c0804ecd00087c8072926eb0006056ac9002a80800a3100650082800800b1103c60083ec0809eb3006028801c0fc990001402352800340800d3d011ca08006406344002481fc9c0038080657d010b1c800cc625fc0012545f600048080c29f0003d080460802cb7004e548096,
  0x80201d0f95dc802408005bf0e32a48026080035901e77880be0800577002d6c80500800b29003154801e03cc40001c2f32f8000e2fd9f400040812d55000174803e08217e70004d88030041a58003402346000d405cc78000a08000fb09f00c865a08000a7071c7080ce10acb40040080e97b00552c806806341c000608000a35681188082255d5c0054d91f7c001401b2e40048dbff7c004608029bf0a7cb8803c08004bd14a9f0802c01a878002a080026b79886c802808203150006cc8002d4a2f0006006551000166cf3cc0012034a40001e080141b2cab348036063708005c0800eef001be08018080169f009c1080540a2e52300000884c002854800cc4d63d00006329634007a080010d02855080b410dd58001608000c108001eb01d64d00c84ac8dc00c608004d5021340801e7bbfec006c08010af009c4480040808edb000d74806c,
  0x800de50023f8809c08000b307cd308004080ac1b00547880443ef1e0002808009ef3deb108030080008b08001396775514066080d51f00011480780813019000f8480b005c53c0048080038b1f331c800a0800e870b7390801e02978400120801855026e5080360800f4f082c74802a787fb000d807b2a000140802d710006b881601c1148045e08006070d325c8078081077d00530c802207eb8800c20a3504006608042dd009808817a3d781c003408070790003fc8002164df8001208004c100c3dc802808007db2ef19480020852781000160801e12395c003a567cf0003c04ea9800140803d91000d7080640800e171f1c88800c0800251017fd0803c683ad80032bdc95c0052080033b013050800808f4d2d000020807804ccf0003408000e903b7788008080083300c3988078c18cc800520fc7a4007e0879f5d000078800209567af00002c80de18ff58002e081c79f0001a48030,
  0x465f0000823edc0002a0278440066083eef70001a0801eb6dcc400960802b1303f038842a08000df017c1c804808006c55ee714801459dfbc004608000ad06a8608018080061f007b908012080248505187c80020539d800a0080010f08005ad0125b90014041660028e045c4c00ae08001250352a881006407b800600801ead0011b8803608041b7001ecc8024071bd4001a082dcf500064080640811fdd00151880bc58790000240b1458009434fa10003808005152cea6080420d9154001e2b8a600054482668047404c4b0002844d480001808003711dccd0800608abcd30000248006c5a7c800ae027864003c54a41c002408009d959cb7480301b68c401d60810b89001ff0824092b9d000100800089062e508014204a2800105fcb980032080035913ae84801c0801d09001d7c80383e6194002e09b640002c,
  0x19f7b800380848a330000c882a0083be5b000298815c08044a10004608058080006502853080140810f79000608802e08466250004448122081ee230002188076080485b0025ec8042032ec800241bf1500060080023900b8b080301160d0009208009c7008edc804e0803fbf0003d080060800dfd014f5c80160800313017d188008953db800340805539000d208066081e70700041480560803749017858810e035cec02641bffbc006c083b9770000bc8124080016702538c80720807d59015d80822208000d30ccccc8018086d68d0001d4807e0801337217f508002081cac30012448076080021d69ae60800c256038003895937800966cf60400520801b9d1cf818800c080007f1f6a10800605d7740074094957b00002c809603d070008a083c67d000364802e06b8e000180801b250163b0800209127ab000034803c75b79403160821f4700031880144b7d20025608003131a3bbc800c080008305e1ac8006,
  0x801d1b001604803c08020ed0016b4809008007f7006674811802dc9c0086035270012c0b15433000008803a08004271795bc800808010211567f4800a021540002a3799d402460800593006960845612d524001e0800c6104dda8800c08020770167a080440800f29001318807e5888d4002e08001bb32e8008056139e1c000a080008b08b740800e02abb4001ea508c800460a271dd00000c82700945aef00000c802098c27c005416a2cc00060800be10665a8809608023ad08f7648018032b4c002208004a31db218807e08018fd1f4b5c806201a548001e0cfbb400062685a0000c080136d0359a8806c080142f102050803408000c7080017f0cbc2900200803edb002408800c04d6f000a808010af09b4e080a23aa9b40010080130d00ea9c801e64c44000200800043113800821408000fb0ec598806219e1c400880807c9300048c8048080045d00899480261575080010,
  0x80348100b17480060800bcf0c12508018874340005ad1ba2c003608024c50014e0801e932294001814920c012a0801b230dec608284083e05f000628800608025cd09d60c805a06e57800760894073000024838608000d3077560814e112a9400560800ad9023a28800c08000df0a42c0809607e23c001c04d4cc0008a9fb1c007204727800280300180044080070938aa9080182516200058080c93d003e708044a66aa8001c08004e1090210801808003f50521408002080b201000d6c8004081473d0002ac80480806a0700038480b6054b0803ee257c1c02c00923ca100003480340a1e7400180ebd7c003608009f7051bb880c60806e17001374809e08000c71a4f7081ba093702300003c801808044ab0118448006082aa0005c01fb3800300a4c1800120806241002854804609a8780024080011b03f87080120800101080042500fef5003e080441700cb308096,
  0x6aa10005c080040f3b68e880220802dd302453480360804511008748804a083dbf1000094800608002f90881c880c40802467009960808602cfe40066079658005808010af097e1880a45a74f001000847c8700015080e00800ef94e7ed08274080031d9f9a988072080d82b000d748128cb84b400340814f530002c480302f286c003e01ce50001c451cf8003c080089b025bc0805005e06000be0802ee7015cfc802c3453ac009a080083300211880d82bb528002c089fa7500007080660800647113bcc801e0801f8516e658802801e168004408028d50a2cd08088080065b01eba08056080020900a6cc802a080246b010ca081420dfe24044a0800d0f126c488186072d5c003032283c005a08008db010ba88026037da4001008000f108001370977dd0036080028d075690800e0842d3f0000bc8060080c39d00031c801608b74b1000078804e080224f00f87c800c100006524b5bc80020800955009e50802a,
  0x868def000150801a08007514e3544814e08021c70119a080020800b894d2fb4802208000fb019b48800e0801b4f002b1c80480810e6500034c819608006d94644c0805408055070019688044081a73b0000b0801c0809c6700b838805402f430000e3fb384000ca46a1400b4a8baec000a034f80003e08056ff0013fc81240808a4100039c834412028c004608073e7008778805a080040902d5dc802a0800bb919a6a0809c0807d63004098801e083d3d50000e48032025108002a056eb40012082036b000430804c01dc580008715e68000c0800c11025150800a169b5400322e0bb8005e08001bb1ae41c841408003b905b04480780802c9f00ea6c806e082f0a50007b88052080643900ab9c801e0800277080038b027c490008a96268004e06c944003408000bf387d74807a080031301118080240804b31000668801c082392d000c00801a0b017c00c60802e3700274080c608009e3045a24808a0bec600118,
  0x35a52c001608006f70065e8802c0804db1001160816008022b700df20801e08333df00030c81c23157e000a88b1f10000e022fcc0042020c90002a093e54005e080050b0e4c608396021c0c001405fcec00ac0805a1300063c8044080631d00059c8066108260007c02d9180108366d380014086d5490000d0808408002dd0839188042080018d0420f48084080366b0076b48010393bc400600800833026f6480140b41ac0018080244d0b5724806608032cf0028288096020c74001227e4e800240272c00172080263b00b6ac80360a6890005408000711b13088002081de7900013c80603430dc001e47ee880084169c400006038ee400244a1b3c009c11dd0c0174081c80b0004048016081ed970007e08072080033791316480320806f3d001358805e071a54014a080094d00cc1881f46e282001180b89b001e0,
  0x806ef900624c80060803a2705133080240d9db80014084c0f300004080305725a00010081261900024080540814f8f0019f8806c080003d08000b32ea7c1002c080a88f000f388036080010f48391480340ed864004e0809b27000408800c0800aa9030de0802601ea4c000409657c700000c806e0426b0000a0800a6102beb48008052094008a0801247001828804608191b90016ec80020800167055d488016081297d00341480240807a9b0003b4803c080082300294c804808016e507c77c80c6051de0002c080184907490880de29b7b4005e080254f002310860e4b235c028c01c9bc00260802627000c50802250772c001208000c11673588030080ef9f0001c8800210aa2c005208d1e15000060804408072770002f8801259c474001e08039fb017b4880160804aef02b8cc812e084490b0001d080060fa70c000a926310001a3f87a400be080046302d8a08008917dd0003497c6f80062,
  0x444258000602319c0096c62a60007208001cf00b03481b8089f9af000074800608002870f2f00800c0800a3d0269a88004be6ce0005abd873c00120800de5011778802a2df4d400721eddd000026fd8bc001c0531e40042057ab000240424c800a208002930103a480a2032ac000b408418730001088026080698300a34c80420797a8002408516b500004081ae3a4f64024c08005fb0151a4818808093c015a0802b97056388802008002b304e3e8802801cc680008080134f0f88b88090019eb8005a08005bf08007370049dd015008015050087dc80340ee98c0002080033d0b80288010219cd800b408002bdbb0800802a0e484c00140876e650000ac805a0ce8d001320807663005774807808068d10008bc8016080013d012930800c22a4a800080807fc3006428810c08004c10a6d7080d220c19c00a2080010109ce2886da08051df0003bc801c,
  0x800067c35250802008023c500d250819217034401480d6074029c080fc6d000124802e0800d138b56a8806e0800b290afe34818408d76d500005481340804541000a6480720800bcf0066b8801c0899d0d0000608074080582b001628800a0801f970889d4800c08009770542f480809f19b4000c08004bd00d28c801c080191b00564c80ec0804c2d002a74804084651c010a73e67000760e967c001e04045800202ce92800a658eb340122022718044a054d8400480806b87004b64805202bfb0003001e4b00012080103f0123b4800c02907c000208002f91fde10808e08128cf0000cc806e08090c1010cd8800408009a371da508024d9c2a8004e47bc5c009e08098fb000b90801208001a33b8a2c800c4e9f9400a288be30024c02550800de0800f950079dc802808ab8570000cc807408118e5000e5c8028080157f05a00c80060800ceb026c58809c0800bc3003cf0800c,
  0x80587b0008c8801808021730245a88052080008b22077c80020aeac0000c03f628001e02814400102fb1c4003c3d15bc00b6080017508002650489f90030080283d01326880580806689008f288020080417b00273880820ede04028a0800c8901e500805e1ad9240008040994002432f7ac000608005c900d1e0802811b59000141df9c800dc9c6a500218053980017e082cc4d000444836204f340001008062e90002a0803010b3c0006001b18000061f3fbc0008384b84001008185950001148006300f780038080982f000a2880227e201c0026705748015a08008690a5b34800e0261b8000a080030501167c80060800199727908810a0b1874017a0804c7f00ac40801e08001af124cdc80420800c6d046b80804c0800b6509a488801e2cc4fc002c16ed1c00ca0802b270bb440805a089bf6300003c81260413400018,
  0x30a590002a01ca94004a089c78015408001cd07230080362aedb4003e1962b800b454c430001208085d300d14480a8080445300067c802208009d902d6a882ee080b54b0006b4827c080b43500300c81746f2844005c080076d008f2c80300c21f19000004800605ef48007c0803199002a6080b0038240000cd59f0800660d3d0c002e08002573d8a80807a30b524004e0800c259ad27080223f612c00501c0b3400520800611183b88802c0905f00018689ea0000c02b6b80006080075700706c80a2081328f000238804c15b8e0007401b268002e0800c61022d94800808208510000748018326da4001c230fdc00500849739000064801c0343ec024e08e9aa900001080d60801d71016ee480480ddf3401e80894c7500009484d80802ce9001bfc803e0800e95010948801e080295d003b8c802877c3f400120800397010a288098,
  0x8082250034cc80be08069df003c60809c030138000e081b7bb000d94803c0305bc004e2299d800d0080204d000ca8809e3dc0c403ca248028001a15925c009665ce180004330a20001804f7d0003c0802033005178800608010250805ec8018080c1e100069c802a0330a80060080025700a93880261e944c009c2b7674004208467ab000320802a0800e2700133481a4080023900d0b4803c01f6fc002a0d364800183dccb80118080094902a94881c43db170000a080460900c59480440ca90c000612b8b8002808002a5013a58810a0801de100e984839c3b51bc001c080014b0d58c4801220a3f0003e08301c300050c8058080265906e06480180801499002ebc809608002bd6db1f8807e08015bb161a0c8018169e24001201d0b80044080d4150009b08052080176300fb34800808007eb002d14803a0f7ed800b039a528001c,
  0x800409019144812c1d27140012081b79f00142080280800257090db0800c08009a30018788014083567d000290801c0801b370352988066d150d400606c159c0018080002f0a58f4800608007c3909390806c0800bb71cbbb880325cfd2c0018beabb400a2080038f019a60802ec4c32c005a08002a5a27470812080865004b007785000065a79ec002603bac8001c08002777002608026b28974001e0804c15039538811e0cc03c0288046b84003e083879b000610804e0836c67000094802e504a6800180a7fe80056082bce5000124802a023258001238105c003408007bb071c64803e3c6760007e06fc4c002a080313900d9d0801e089fcbf000064800a08022e11231808026080908b00056c800c0803ba50006f48012080439303a8e8803c9fa280004209048d500001c80ba08098e30060b881a23e4bf4000c080013908d324806208aa2810000388006,
  0x80028302a540801e03a26c001a634430000a0804eaf01a784804e0806b2d00f8a0805a224f04000e08027350008f080160800dc913dc94804208008cb9452a0800201ec8c017e080002508000c1096661019a0469b4001809bd14000c2a3d3400346b34b4003813471c00181984ac01b62901d001a211a6cc016a04efe801420824551000204803036d22400180800bcf006ccc806008004eb1cc104800808002ab1a886480602efae40024080238300c47c805a080016736a0d8811208004072b224c80ba0801f0f07f26081b208010af00b3b4802209a9f8003e086435d00010480042bec3c000ed17db8007808084af002168802a098b34007001c92c00f0083111d000084804401fdec004e081bcef00011080220812a5b001d7c803018a5240062080136730065880240fd7c0002445305800a8083839f0000988168aff0d8025e,
  0x8079f7000ca881e80209c8001e2005040006081f0f10002e080040800f1700202880180805e490058388006080008b4f49648036026a3000420808ef7000a5c807a1ffe2800280802a6b0cd2a8800c08019a900da1080d40800e2f001c1882c41fa9e00330835e80000a070254000c080c2ff009024804a0f74c0001e6ef93c005e0c2a48000215ccdc02c808064210006fc803c08012c1002f64801e08002e7015d8080260804b6d033824805808023a70008c48042080538700e70080260808ddf01315c802e028f980006080af6d0006848032029468001c715a1001140800edb276d38803c080eac70001508038080131900c32080280819db30009f081a4471fd80068098c48004208020c30880e480180be215300000480180804e0b01119480a2085817500007080d6093179b000024814008006d901001c805411e73c005208003b95ee07881080a9698032608011f534507480be,
  0x8035bf00186080180800949019890803208008532dbd94800a08026d5001ea88024083f3af0002d0806c0802aeb0bd9d8802c0803c6500c4c080940804bd900133880500819d270001b88054c1661000ba037384000a08003c702bcc881084cfb180180080235904e438805a050814006e0800b470081b8800c08006d9009d3080c608072c7000284802e04522800540803fe90355808278084b87700041080ca08003fb01698c800c01d88c0042080538301806080c808008f500b3b08160080059f051cf080120306240026080eb310030a080060344fc0024080433700eac4802a970f2800160951fc00501c15f4002e080146f0942f0803639e91c00c208211c1000ca08034080dbb9000528841c080016101a5c08184228a080008cf2e7800420801f9d00caac8030080c1030010ac80460806ff500226880140813bd10002b08100102d5000380800e270067a0807809318cd00001080b802ab400084,
  0x80023301194480240226ac004001e324006c080300d05607c81b608afe0d0000188182080038f0131a4801208001bb080050901e441000acf22ec000809671c0372081080500044880060802a8b04b40c80100805b970275ac802c0812c1f000fac80525428b0002a08003e500786c807408221ef00081480160806b390019c88030098628000208001a30d5034808207b840002a03d704002401afac005a3be3b00230080d117000610820e0832e7f00014480320800ae723453080c40a8138011c89c7500004952cc80060080022d080059500673900b00801a7b04be388048458e7800880667c800962abc940266080018d06b4b08028082a400038081bf3d001ed080600574f000fa0847b87000114806004976400080f1ebc01c60d95c001ac0803a2700101880fc08007090597d080100803d4300075080743567e8004c140370005406a9680024,
  0x80012508002f90564f901d808006fb032208824e08013f31ba364802208004450051d8800e08de9c00100806a7b00cec48006cb3400003c3e41f8004a05393c00060972a9f000028802808003a905af78804801def800b00803f6501b56882ca08059ff0080e4826408003b30058dc8010081b257000fb480080326fc00100800ce500d254801e08002bd00624080320715240046680430004239330c007808000df01818c800c019d9400020fa240001c08000896f77b8801a0c32e99000004802e0bc298003c08003f51fb6008168080156b1512f08176080bf6b00205c836a0219f0005c08001df08002e3053cd9002e0401dc00180800649009c9c801e08006df5bcef0802c24fb68001608011e70059c4800210154800100801fe10d3ed8816a20a54401ea08009890032a0808ad123440018080006104494c80320eac28010e0802807004c6c800c080568900dcf4805408218e300007c8054,
  0x827d4b0003d4800a08007730e8d28802c04f5700040100001d138ed08060081c5d10008d0810424e2b800040801fd3001200801e80ab6400782d252c015e1734b80078081da170001a88022089f0400120800ec3174e4080c204cdb4005454a6cc011408008596ad00c801c07c92c00c601f15800fe08108eb001394802e08002c501e870800c08007c9002a78802aa74954001a080130700d430803a08010031974fc80cc0805d3d00f45c8236087268b00005882e60808ca700210c8008795ab400240802ba303750480062a39380040080102100c3a880324afc3c00584af97c00d2a29150000808002390547408192a0a05c02640800dc761dee480185ac874002814a2dc004809699c00de01aa480048081f067000408803c08007098d000080329a4f44004608006b903ebb0809c08006a304c60880024edef400600803497001f24801e,
  0x8000c70c6300800c0a1538002c080002b53d2f0806601e8d4006469056403b001beec026808000b5080011503026500f20802221040a48806c0a7cb00084083b219000058800a080007f800ab4800c081e1f300008480140d27dc0022080457d015510807208000e90246548048080a7c90008dc80180802011000ef4808c08000c15fbd2c801001c974004a08274f900010080101c7d60000e0802e7f0056e4802a08005d1369bb0800a080bbf7000b7c80c0153d14018e5747c0006c030c3805c4c94ae0001c49d328003e0878c8b00004c802e560e500030080006d03d6508006633e9400a814988c0078080052f0037d48014080468b004e448070080808f0017048006084210001480c16800460d5084003e094a2f900002080420459bc00220800b47005e9880260800ceb069604800c09f71c006608219050001788286080033b00e48480184767840038,
  0x15afc4005a080074f07c9a0802e081586900021c80080800d8b0834f480060802597041d5881fe08154d30000ac803a7d75b801b801dc78009c0530f0000671034400a8080952100034c8016aa4918003c08132cb0003308036c9d82401a00800d1f00598c80301206f4002802706c005a080ddcf007d40809e0800d0f01016c813e25f5e801bc052c90012403ab18001808016b505c4a880420801f0f02f4b48030082de750000e4800608010f30935b880382ca36800400811129003dc8803e08009f509abdc80a20b49b7900000881f608040f9000f0c8206080010d16bb8080b2043ecc000c1fb72c000808f31810000148004080474b0028a4807e029a9000c801aae0006c0808777002b28802812dc080050038fa800181297780030080017f09873881541c2d20015e080d40f002b0c800c0d92f4002879cfbc001a0800fb306bf188004,
  0x80015b00eb8c8084026d3c00320811fff0000f88078058ce8005a08507110001c4806c080de5b0002bc800c01e47c004c8229b4001420bc4c003c0800b23002c84803c081ca1500106c801008c394009e0430b8001e0cbe04003c02d0bc0048080014b080092300b97500069dbbd8002a019c34003c154ea4001e17d6a000649b035800de430f8c006e08001df028940801c438cd801a61fe4ac0220080183b0106d480d4080157f003034828cd0f04400c008001b100f02480260800ae500685080820a241400204cb55c0094080982f00158480080279ac000c303e240076073f50014c080ca8d000538800c0801ce1002540801e0801b5501abf4806411958c002607b770008e022be401aa318300000c080326f0023e8806628e7ec0008050d94000c1f41ec00367bf69800ba,
  0x233ce0003c0800e2101400881023a436c0024080016f00e4ec803408000710376a481d00805d670009ac8082ae99f0004e90003c011401e96c001a080465d002d08801808000df08001b10110c9002e08005d17c5b1c80446d717400160800d2b02d948809008331510001f883c601debc01aaaeb3e80140a2db6800460800dbd7c6c44800e080af33001690805e0537cc004a080274d00b2a080604cc7e0001043e840001401b668006a080240b002ea48030080aaef00072c8002080019108001a30b1621008a0800eef017af48082080a34900b718803c53199000022aca2400280803cb5002184802c08002c5d2e21c820e0839d4500034880020a45dc0598080138b005e14803c0817ab9001c74800e08006d96d0f40808808001fd033e10800681af7400200802f11004e14803403347400560800de710f63080d00927f0002c1bb258003c0800c250021e080c411f568002a,
  0xdf7ac01c2080073713e1808192080016701d04c80a4080fe8f00011c801208025f70014908006a8c944002e0802ddf00748880680801ea1002978802a03c71c007002274c002008004a319d3bc806a080063d48783080540800083163ba8801208001510507fc800c46b8dc007e08001152953b0809808055f302426084ce8677240010047d6c03860a3868006623c5f4002e080149f18e1908038080068301dc008004080079d1f22e8800208006791b9e148028080163d1856dc8030047d5400745330bc000a0801d69031ba880060805683004ac48036080157f007770802626640400ac0804d2f0061748006080715100d7a08008036c50000a034fa4007ac6fc28004e0800281179564800402034c002a24b5b00008193a0000280800af30349b080426a884c000c0811d3b0007bc806c081b27d0012b4800c9bcdb40012048c000090080026500c4208020,
  0x8010912f4358802a397dbc0072080285d014290804e080373f01ffac801608002870c2748801801ea68018c080025f4a83e0812208333bb00052c804029ab7c021621d4d000140828b43000e988060080021d01040881920809ebf005dac80540275a402b80804c99004a9c8034a452b400c808285c5000afc80b208009ad020df0801e0807969006414801e0826423000078808a080f04700207c800e080156701a6d8803a080005308001750caced000c084944d000054806c601ecc00781219d400c6080085300265880c0080009d0e62f8801236eb4400329888a0003601acbc0058081001500099c808014e84c00f60801b4f0020c88022080035b0049bc80180800ffb006bf4803c0801f0d00114c8044792674004e08016bd000dd8813c0800293118c50803013cfb0009c08000a704aa7880021ce9f40156081afa5001258812408004496ccc008194080afb7006038805e08c1fc00080acc9c0184,
  0x100011957df4080304a66e0004e08134d70004f480788d6574036608008690083f883941af46000aa01b104006458bd2c00240801d99004fec800e025d20012ac1aea4001a0801619002ea8800c0810d23000140801e08034c90036c4809a080010104377080360801f5116d754801e080316701e5e8802a08001eb84c8948032080628d006590800c080007102ed98804e08000c7067ffc8058024b7c001e0801505074d90800c080006d0bbff8801e08013d509ba3c801e030fc000360800f170156cc805433fe4c008c4dd6bc0168082b94500013485ec0d73c4000808001e70403dc802e080580d001b00801e08092410002dc8002080bc33001cc080040802ab901f848808c08005d1021560803a104f0400ba080f7690018188038cd9d68001c087ebc3000090802a080692f003bdc8036080071f02cdf0809008036bb000810804e03b844002c0528ec007e080002909e0c0800a044a840062,
  0x800293184ebc814a0822af3000c0880482b8578000c0805567016570807607aed400060685f800363e6544008c033f4c00e4374f2400d20801a51000e38801c0808cdd0016508042096dd0b000024801208025bd01a358803c1e387000980847d53000040801008001c91e2760803e080163901cdec803a080b8390011d0800204a494005a08032e900120881e6080049308006df00307d00280805c7500a11c80420f4968000603e81400368429a00012080015b087edc8006082272d0006308018080015db53080803c080191b01441880420cd65c03ce35fc6802400af43c5000008807208004090063bc800a125c1000121aba9400180800059080037108480500300801b6500561c80d803dc440066977ac00012087a8ed000024805c080004908000c12a38fd00040800ce3077e2c802c0bccec00160800449007ff880120f62c400ea080009502dc60800c09022800381c8478000c,
  0x80b11d001c8081800800b1b041b808390080bd17007da081f208044bf00342c802a08007f700d5488014080637f002800800a0d54440026080059f9d2220803c0800dcd68a988801e08004c100cfa4806a5cf7a8002c0802a6d031fc0802802a2d0001a028e1c004208008f976b62880c008000c508001b101f4d90024081af9b001070807208003d70baa3480280dc044002408000c70800139017a6d003808279d70000bc803a08017f30320d080200802e1f00d33080540802f6f084d5880340806209012840805c093a4801a20800551029f7c826602199800cc04ee2000c0080024b07fb2081a4080059301a2e882aa08955c003c0800259cba23480480801a2f1019ac800e08000970538a0800408034af001788803e301814001c2126340006282498002c0800ac10530808028080030500bcd080300801d350bd330802608016af1fd3cc806a080235103c7508050042f10015a7a720403e02b3094003008000e30705448168,
  0x1f8600008535bd0009c09b8d170000088010080019908001a3021049000c08013f303cae0812c066bb800020cd9fc0018bb58840016080143b0080e88012cc965400722896e00060080003d08000430afb6100020d55d4002803e3dc000e080ad650082d0802208004a3006c24800e1fba1000e423a4880090a044f801180800f6738bb78811c08008e902218081600c4a4004821ee95401b6040270001c08229c10000788008080a9850037a8805e5298840006087b00b0000c0805408000d30800151015d99009e1d590c00184165640076080052701a6408006083b62100006c801e117528001a04721c0006acb098004608002a53ce484801e02cd300050080038b00929080489d5f40003a01f734005a083334f00025880a454a2b0000622d9cc002208036590012008038b60170019008007d333bfd080c2c3f7fc0136,
  0x77c100001eb469e400142183fc003608031d50187f0800c080157d006278801008003133f8bf88014b88ad000dc080020b030408802601ceac000a09aeb6100001880320ad3fc00d608026690011e881c408025cd09a2a081a4162ef801da08696f100004480600d2d24000a163ad000ae08009efbc07248020a1b88c000a09a56000440800aab027ae8801e080156712286c800c10a464005e08009850069d88054080205f006f6080ba050c04009008003d1006fe4800e0800b6f008030802e2f379c0084026b7400021d4ff80232085cc5900024c809c580aac02f06298e4033c037f3c00280800d1f86ba64803c0715d4004a08000c743cd1880040869a9d000030800609d284000808000e9080010d01342d007608005f301c368801208a6d4d000024802a03507000320310c400b808008dd0f33fc801e2243a000248fe4b8003c,
  0x803fe9001adc80b408014990dbb7c800608006a31828988048c8f988001e14213400180801a7d00108c8006080275f005af08018046740006e08b75ff00007c8018080046301ec7c803c660334002a08012c10cff588046080009501890c8008cd4df4007c0a25ee100000c805608016690035f8814e08015050023ac816e0c86d00032080e8330001ac801e33101000643c3828003608354250002f4811a08003f1019c68801e0b2734001a4d92e80040099682f000018802c0801d630090e0800c0802f4b0655b880301a3488000c03da9002c8082753f000cc0835a088ee610000b4800e08016e50664f08054104c68000c0846dc9000230801801b1000054089359500006880542e9c9000242c4cf8000a140304001a066e2000d203494c001002504400a415a4a4001802481400a605eb18006806f5980016080046300cb34804e,
  0x2915ac00c00364d400200800d810012dc800ac22968006c91983000c20449a4007608001753198c08020080024b04e28080041d281800b6021b240030080040700e57c800c6ac444000408009c71bf1a480b40816f2d000bdc801208150a7000c00802a08002597ece4c800e0800125475eb08034083bc4d000618806c3f8eb0016426aa280202080004f083994802a080940100069084aa08053470017948158ba8a4400066bd160004008c04a5000060808608231710005fc8052100002fa63b90808a08254c90002dc8002b28f08004216619c00220805a2f008c108008080116f00310080120800bc302aa6c801608000c707c530800c08f388006801d2e800340a15e0004a09868c00a608007cf7b408083c2843ae4017206d66800507f161800120687f4003c08038ff00085c831e03eea0006a0807b8b00024c80121be598001e,
  0xe1240005014f9200024081cf9f00029880ba080359b003764823e0703f8005a08051a1006e7c802c080c137004144807c08018ad26c01c80aa081196b00017084a87929c000061bf0e4000e4b0bf800121fb31c0046679f68002a081962d0001d4804e08000c51c831880125e78740012199b90013208021b500123c81040d6e2c00960622880004082bb610006f080900804eaf008c70815621a02c001804fcec001a080018d019de08054273868000c08003a90730a08082487bb40044082303b00016c8066043238003a0801f9102a80480860802983000ff881aa08415d900005c80060808cf300639880821b663c004a08044fb000b5080280861b6d00018080240800841066618804e74e2840042152a18019408010b10021b081c083a27000200e6ed000f074eb700076080003b08002f916ef55026c0f5e4c005208000fb3bc0888006,
  0x82f011000120801817a0f000300802d1d037050808a0f1ca4001e14f340005008006a101b2e0804c080010707ff3880ae08005bf0581ac808408003df4870ec8026080cf610028e8800a0800b15021b64801e092fdc1000018800628836c00a808011ab06ddf480ec08026f5000d1c808e074ce8000808003550211e880540800a6f003d0080660261d4008a08008290284e08010080368b00270080f210bf94000a0800ae50254b8801208007f73d26e48006080089f0032b880389422f801e4080ea5f004aa0804a01e61c0340080042d1b579c8212178dd80004080399b00066080380326900030080055d018730801e080846500343c802e21ad8800b424c3f0005a08284c3000864803c2fbf440026ca245800060c42205000004806608005b30134c08034062f28003038e2a800780612d800141ac660001e5abd74003c8b05c4005808070c3008f64801e,
  0x8020c3015294800c0e064c006cbce9ec0008080009d0f99d4803a0801cb7010b60801a32f46400129b531800ee0925a9500003c803295940801a40260c003ca0800fad0021fc808008008f560116c805e0811e1b0040508012a7c9ac000e28ed70003a6f735c00140800e87001e0480602ac8fc003c088f79d00001c8022080038b015948800c0fc900019e304e2401281008f400dc08009eb069a4480060803217005cd0802a08009ef026b14804e83bbc0003e3e822c00580800be100b784800e07fcb800941d3550008c248de80096c3460c01b6080d48100046081440a202fb000008806a0d1de401d008159c10000ec80240802ae302c18c800a08004cd003b88800c07d6d000480800e5774f2e0801a08005fb0800611002d6500360800bc3a6a000807e0800d8b02966c83ea037c900016080195104aea48006050c5800300f4a58003c,
  0x8029ed0007288004080004f035a00803e080071f10f0dc80d201f5a00058080e7610056d081d615ee0c000a077fd0056a01bccc002008039bb0287bc801e08000b303d720803008002ab16564080541c1a5800240cab50007214e5dc003a0800ae7019de880208af5680016078da400300800185060174803e08005fb036770802e6d473c00501adbb4003a080095f11b2c0805408013190059e880380800aa900344880283c51d8006008000a767012880060506f400c804da1c005e0ab840004a0800b65001f3480240800bfb25d704803c080250100652480360802bcd001580806411830800061bc504002c080e1bf0002a480160b6aa80036043374008c0bbf2400720287c00060080a0bd009400828615c44401da080010d06ce40803208007273c962c802e01ba8002ba080013d080025101348d000a0265f8001408c030005e,
  0x902e040274080003d0984e48012080071300d18887160adfcc004005cf4c002c0808cab00fa0480120852667000280800a0a8da4000cb8f7ac003233dd90001008008a52465708002728a940040093b65500000c8038080050b0085ac800a0800dcd079ba880e0080a8a9005878804c0800337005910800c08a608d000018802a01bbc400180800dd500327c800e080653f003268800a08002c56767348012080d09f000780805c03bde8002e04d70c001a0804be9012fc8801808057010004e880d66390e4021e080263500616085a417d138012629d84c0006083578b00018080421d037c000808017d50032e4806a0b3d18000208003050296bc807008000893d1dcc8014aaa7f4003c01dbf4002a53d5c0000408000c711dfa88054b232f00020028e50005aa3f24400641acab4009c350afc01100814321002e3480060801d7102c95080b4,
  0xd369800320802b3f043154805a0803551001b40805e0802273011a84804205a60000680452b0002801eae000ec0872bc5000068807e0800a31004de480a80802a2f0005fc80f66dc1f0005a080b8750028e4801013ae5c004a080008908000970b7569003a080708d015a5c80660800c83183018801e0852ae300009c80240e5ac4000c080121d00e5a48062080013d0c168880940800fa10028e0802c0806a4b00582880527c664406ea5a759000381c232000460805e49016fbc80782f153400720800089ad4000801208175e1000144803808005b308c2dc8006080d2a7001a6080061e5f3c0012080363100059080041d5d88006c0801835005190801808012b9047460807808000c7100bf0801e080249b006b648068087fc2100010c805e0466c8001408004eb124840808a0800b3f004cf480523265c8009e081d20f000104801208003370153c8804208026050f001c8058080101f000eac801208024cd000690800e,
  0x75b17c010ec16ca801d27b9c9c00ea0800755045ea0801e080226700114c805608089d1002788817e58287c04520d96a8006a08171530000e480685128b4002a08001370281e0808208003ad8e0c74804a0815b23000178801808074e1000f88800c0801ca3001b80801e43100c0034080510d003954803c67d85c00140adbcc000c0eb3c4002808016d3000aec801e080689f002748801e080006b093c5480920801aff008368810204024c01cc41592c006e0806db1002140804608000710ee08c80063739c800067d01cc002c99ff74001e08002b3a295a8800408000a70dba8080140803103000c8880843163700046087371b00003c805008012cd3e833480b2b006400056937a1400042d6e9400180b4804008008000ad19254480480800df300230c804808000fb1576dc80100800f5900cf6c806802a934002e079950029c0801f4900080881f0,
  0x9a9d74002802409c00020817f4b002a08800c24a030010c16591802ac096d8004e00375c0007e0800b6f0022a480320804a23003560801051c9c0000e4427ec003608254d70008f8815a0800af149cb9c80384ff414000a08001b7572b80801a080107b206854805a080119b00a7a880220801381029c7c802408050d5012b4c80140800829003f348028086d6c003e080116901bcc88042080164500451c802803a434000c0fede4005c0874ec100002c826208003cb006cf0833201b45400340caca40012c4eb400032080094f00e984800a071ef8005c087d5570000b080240800061080007f0edd5901fe08fee8100004480fa0801b250d12f8811c0f7a2000124cd4ac0004402aec0014c5f68c0006074cc0002208002570638dc8042080ea430010688018817b48000808019b10066888010086fc47000108803e04ee44003a08002833c0228801a,
  0x8174970000f8807808022090803f8804624954c00c61054b00012080730d00030c8078a6217400140883d11000064802a0800af30140208066080cfef002a34804c06aa04000e0800a810100a08054025b2800f608058970002d480060800aa9345f80800c08001330f9a7880705e93f8003808001d32b9378804008000ef015c18805608012af1179d4805215c6a8000204620400120800139080019101666100ba0d4fcc002a183aa800ac08005b3006f00806005c0400516080252702b4948048193134004e7395d8001403a0c0002808001cd0804308008081f20500056080ac08016db008d1880369069fc005a0803bd70003d8802c2865d00036080061f0c4a7480ca080040907e210804a216e440018081c73500007c800a0a4658001a046a4400ae08016090259a8802a44d05c009c08004a90c12148082a192f8005c0809b930004a0801c080095f0097688026,
  0x80b2130008c080120c15940036274d50001e02903c0096080201b0130b881549b9ca0001a20db5c002a080187f006068801c080014b043b60800c193cc8001408003773e49a080280800043044bb08062023a44024a08022ed0195d885f00819a4d000e78802e080145900a26c800e185c20001008000899d7880802a1c92540012080048100b83880505bf1a80016080a87d002f3480d4084af9f0000d480a6083cd01000078801208542f300005480180802501000bac8002080240507a4d0802e04b3fc003c473e5c000c597c9c00440da4bc004e027b60003c080beb7000ce8814e08078830001ec80f0080035f00d794805a08002ab09ceb8803208057e500c4c48012650590003008029c3008dd0801859636000240800ddb00edc880421febd4008801a96401b00a554c03b4080009708001b101da2500624a507801cc0416a0005c0808ab3000de88018,
  0xc4bbe00078080018d74d310808e9524dc004e53548800382e4638005e0abe38900000c80c0089f1c007808271b70003fc801808071c90018e4804205d31800f208090c10013e48058468ffc04d00800b7ba2665c8066080835d009bf88012080f13d001f9480a2038c00005808000530f7bf080561cef7c001806bbdc00340803d7300bc9480060ee2000036080f38f00488480060802033000e888036594fe40068080226300191c80ac08001f308002570570e5002c039614000a080042d9693d8803c20dc9000240340f8004808000ef014268818e08063170015a4800a080098f2207b8800c08004937d0610802008002f92d1f30800411d1c8000608001e708004a301260d006e0801fff0133c0826808003d722dfd0817a2d5b74020a080121d2f4f18800c9c543002220809f8f00249c80cc080048b00f15c800808000df01a7d48054088ca5900001c8022081fb0b000b588032080051500b884802a,
  0xdd8dc004ecd7ad00004080038f037878802408000590800373080521000e0835ed90002cc804e0847161000128800c094f90001c34c518008c328040008a080010d0162c485080817701000e64821c0803001062f7c802a0800fd118add0801208010e72a2514802a0830b8002008003c70ef078800c093232300004081007989c00036629a2400bc44e0fc002417cc2c00060800509006c88802e08002930cd2e4800e08000df0130f08042035bc400120b8f7800060801855001dbc801c03884400080f5b7c0046084845b00034880140a636000167fed2c001e036c78001a0805a3b001a2480181c538c00c002839c017a022be0012c8287a802a60801f7b0053fc8106502e300170051c700028080015102094080189f2af0006808001190223408034080170f001068800e0527d4001c080079f02109c800208060bf017a808090,
  0x421f8002a08014a112af2c803208016450e38d0801602760c004e080571f00a368802a080044300993c8060080030100b00480540a4d1f300000c8012039678007e0800949003924812225aa88001e0803d85064f24831006294c001a19121800240800a57008e70805e09861d900000c800e08192a7001778804226f89400220802513001a1080260a74f4001c0803277000c24802c2f244400d0080006d086a24805a08002e300744080e4080035b0d4538802a08005ad003da4809608091db002d78802a08007b50931ec806c080065b07cc2c800297b178003007b368004002b518002c080298700227080ca080221b0aa49c8098093bfc500002c872408000a31872848044080927100802c800408003fb003c9c802a08009350173a080540808f690003a8800c128d600068048c7000d6080358100174c80c264e3200030032c80007cd9b19800360832a7700024c801a01e448004e,
  0x36fa4003c78f09400b20800089028068805a08011270227ac804e06f108015c36b610007e080b81300789c811408009850a4a9c83b60801df5001540800c0accbaf000008802402516000644acbc8003c0804bad004aa0802c3634480006c40b4c001e08003b900d100809a08003350424a4803ed0c93000540805d67004148800c0800bc31b7510819e3f967401c2090fbe30000108022080375d005e5c8018569a6c0056088d8ad0000b0812408001a5015f18801801fb7800180a5c78000608011a100105c80781c3614000e0800a31c589d0800a22d4fc0018080080501158c80842865b400248f1dbc002a70435800060800971002b14800c0854bab00003c800802d904019208001913dcb1082ac0819c87001718817a0801ca50e1754802803486c004e0812e69000528801e08001250800137024c0d002a0806ee9001e48801e080129700318c800606a560000c,
  0x312e0002a1c4c2c003c081227b0003a4802408000fb187f3480160808b910014a080020801ec100668c803c0db2b4004614b5a80030083d381000078805c08006a1013000801208008c3026ffc80120803745010598804c022b600014080722f0016e8801808009a31fbf68802a09f0c4003a080061778ea00802c081c529000e1880dc08029e907ca70815219e04c00840800175081acc8730067ac40048045aa4004a08067cd021a4080180800593064b50800c08016bd000b7880100801a2f002418800e0d319c001c080005905ecec80480834e1f00006c80360800f4746aad8801a02912c00821c7d300042523d34002a846cd8000813a6c80018a6a9f800600806037001b588046cfd3d4002c08027d100128c807e0806e17001a68800c080de0b00620080880522f00050c9c410010002adb0015206332c001c0801fbb00acbc80200e18b400c0,
  0x8020a100a8c0801e0802dd301fe3c8012080005302b920805a7383fc0042080b573000138806e05e19c007e495110001e0808e1f000424808402a3c400e22b16e8003c090f2b900003081a008628930000708060080010d0800269010811017e080132700b0c481a00d4f8400e20800233041df083b00be510000a0f8c4c005609d7ad30000108040084390000c06b9b800140514f00048028d60001c0b3f880002080009705942c8058080df0100012c8018aa13b4003c0800fef035064800808072cd0018f4805208016af0086b8800e08018491682fc801e03acc0011e08166a30000e480180804a57008a6c800c2dfbf400a20802267007de880b408022210019b080c61eeb8c002c06dce407c60818955000f60801a0800071080024b025f95007008007c902cf94801e3cfc90000808037a90715c0801208005d511752c803408000c1080094f013d1d0026036c28000a023934007a,
  0x659a800460800fd94258d48024b91534000e4223c80010077e08002408085fd00e6408008080154900149080526ef2a4001214b7b8001ea6478400242063c4007e083cb83000198803602c73c00720b3e68000826c52801ae0806c9b0012fc800e26bd90003cd60348004e080aae900016c802e08007ed00d920800c856218002c4436500096080043f1801e4800a03d8f0010232eb24004e1378b0007808000bf6ceee085782e973000a20222d4005a16d88800103a2eb8003c0847aa7000060803c6a33c8001a06509c003a0808cb1000540804208003d10800757006ef5005455a88c0020080350900e39c800a0800061081cc08032095ad4006a080056549b858802a080265900165c803e080121d01053880400800fa7001128803808019fd039e988010080041b03e238801e03933c008a08009a90259c8800c,
  0x1be1c000604f860001208002e3075da480140802e0d0322cc8006080188f0054f880280aced80054080004f08000c52480710008080082925af80803c0461180018081a5970004788078082c80700008880281e259800440801d75023a10801e0827e69000ddc803c9bc61400340800a7f0c186c8024080032b004704807a05bac8006008004cf00b3f8801ecb01f4001604ffb0009e04107402e00803ee10101f480fe027868000c881080001c0802975025a28806608000ad08001752bbc550026150b500052081160300387c805a07b3180086090d6400183e618c00be0937e0004a0c001400d86d6bbc027c01be3c00542c2d5c004601aa30009608174fb002934803608026270193088014d5733000241aab98001e41867c004001d33400440800611002f4480a0067674003008086c3002574825a1c63d000fc,
  0x801b230093388256080020908005d500f56501c4085ed810000c4801c0801f9d05ccc480020ab958008a080bacb000604801e08067130048088034080016104a640802a02b38c000e0801a2f00a010800c088b50d000028801e0800e4b1f4d348048b17c3c000a080062316bac8801e08000e9023b8c80300aeb640054026814001808001fd0097ec800c08026dd00eb8c803205999800cc0bdaf002920e2044000c0818653000d8c822ebf15b803c8080b8550016a88072080c9890089ec80220801ef7016b00801826efb00002080010d080033d03383d004601ca40002c20310800180801d870008c8801c050280006c6ee5a8005c09b69000120811f7d00074c809aa7c38800020809e2d0010e4807e7b3e78003a080007f08000df07572d000e0815ba1003218801e31fdec006c0b908c00d0033c24029acfb0a00360080007108001b722da6101ce080ff65005a3c8014081aec1000ba48058,
  0xb2c2040016039828003c08008693de5a0801e0800cf7012b4c805a08010fd00267080022b123c0078d5bc44007608000a7020850804e5a7fec00360808f830011e88038080026b08006170063e9002e080be250009b4809608024a100579080120801df900090c80120806f7d00223880a80725b800600800823001fc8805a08017e912261c80964bbf28015008098cf000ca882a8080902300566883fc08003592756f0824c062eb80052080040f039e7c805a0802a8903660080200800c610e1ec080240835087000188801008032990488888012029934000807fcc40030068c3c000408105230056dc8032459a78004c08002b3080033b007d41001827e55000300800335242430803c20c9e8000e6d7d8c00400c59c400780b6034000608007d301f3e08030080022d0072c0806002a00000360a951f900000c8038082fd350008548004037cec002a089d42f00004881ac0815e470001108384,
  0x8004eb070364803c0c745c01f20816121001fe8827a040fbc000c217ee4000e0877bb500007080640800eef0b1fd88036080004708001eb12e785008c08044a500f97c800a082124d00027080f0100001f080004f4dcd9142dc022a2800240800137080031300d6b100d20dbccc002031ec5c001c08005170311dc800e08009550360b88028080351701cba8806008097c3002e6880200800de50134a8806008006c500e55880d841c078004e1007ec00100800fe9004c748074408a34001008009070d58f480260a494bb00000880280809af70087d8802020f738003001e428000408019fd0597f0800220abb4006c080150b06822480667fa8b80088082714f00043880080819a3b00015880400803b2d01da788026080c8ef000b5480a0083047900065480aa31a85803cc050350004e08c014023a08170350015e081020800df300d3b48006080a49b0003b08030021310009407bd68004a080065b00997c8018,
  0x806be10005bc801c91b234000c51f87c002608316f10000a08018080015b0439708036080049d2f822c807c068b7400021563880004080232f009a80800e080701f0003f480be080756b00580881a4080121f0021608140087187b000020802a031fb4004e08004551cd8d0800c18132800640800dfd0014d080300db030000805f1e0002a0af7b40088741744003e02e400003603425c016e08007090fcf0880e4a8a510001e23e3cc002408006df0c046c804653286000b4080051100fb2880a8160c98007a07b4cc001e08007130022e8820490551001ae0b11d4000e0e89a800040800eb706189080060b9a0c003024ea0c000208004d512a600805808c1f0002ab6159400e69336d0009c1981d8001608016af03756c800c20fc640060084051300003c802a0838827000060807a080046901da64809c,
  0x80251903eb0884e60837c4300045c80d40f2774001c76f71c000608000c1022770806808001bb00af608072,
]

theorem S0 : RSFrame.seg 52065364000000 52065364998040 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010114500114454554145514545554004515514115514555555515144545541514515145514555555455555555545515555515555555555555555554555555555545555555555555555555555555555555555555555555555555555545555555515555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555555555555555555555555555555555554555554555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065363991808 0x0 D0 7651 = true := by decide +kernel

theorem F : RSFrame.finOK 52065364000000 52065365000000 52065364998040 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010114500114454554145514545554004515514115514555555515144545541514515145514555555455555555545515555515555555555555555554555555555545555555555555555555555555555555555555555555555555555545555555515555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555555555555555555555555555555555554555554555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065364 * 1000000 ≤ n → n < 52065365 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065364000000 52065363991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065364 <= b) (hhi : b < 52065365) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065364 52065365 RSData.cov b hb hlo hhi
