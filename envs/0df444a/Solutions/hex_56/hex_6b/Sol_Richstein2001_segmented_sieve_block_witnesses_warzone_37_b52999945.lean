-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999945
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:50.076333+00:00
-- url     : https://prove2.me/submissions/b485b24d-ce50-4f76-b492-d91be6edfae4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999945. Every even n in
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
  0x20b01400143d4d1403400801a2f17cc94800c080049315a65c804408161f90002e4805401c97c01da04eb9800240453a00018025b5000040dad48000c080062b17c3d080a8658a4000020809c2300aaec804c0800a1f001824807a080016108001f301c6f100160801cf303687c801824ae0c00c0092004005c08004a904285481d80d9ca400f8247a9c06ba08005174fab18807e080900700058c80120a3cbe5000008800408000290735608042080c575000144802c08124b5002254801c0803dcf000bf4801e1c46700030080109d2027d080140b60a2b000008801008003e58bf008801a8e07740076080d42f000138803218c17c00220818293000120800608006112bb5dc8006080016f1c92a8809613cfec001e080050b007b608036080136d1e894c800c0801ab900099c80806ad17c00060824785000670801804a6e00028020010000e08e164300004c80120806157007df0962c,
  0x1d5fa401700801993001f04800c080a5a3009a8480786795d400880acda9d00000c80420814327001e1880a4080017f31d9f0800405a108001282a33400540877dfb00002480785b644c0026080020b29968080a808001cf1d9c5080164f71b4006208287a700014081300af0e0033c6d3ed8011a080052f011424800608004c100aed8800e032f0c0012108ba80030080152b0653388052080a129000d2c80bc08061f101393481601345ec01b80ae23c0024027a04001e065f38000c0819ecb0000a0802a08004630154848012a90f88003602179c003a0800269c98a7880aa0801f9900c77c801c0802b4f01f6bc8026573a70004c9447a800620c223c006a080004f1a1b40801a066a5400600270c4003a024a98006e04c6c400ca080148d017a4882d80812c6b000418806a87cd5c00320800167009f80801c080215f003c48807e,
  0x8072550003248012080045d00bc5880060800167045a2c805008036c002a08005ad00ce6880940800d8b0a0bc080060800cf7005d248042080025192be90805c080d289000308802e48693c00181d661c003c070a0400240800853002f7c8110080d2610003ac8168081bf730001cc83700800233080028100ae9d0002234c3800460849a210002dc800c080397d02ad44800e16a2a800880800e5700853880180801c9901804881460898f5700001c81d208000893ca758c014080521f000a00801203d994002808000c102325c8024080018d00a9bc800e08006174a9f68800c08001cd20341080402e5d5000b408ddfb7000048804e0abc24008a08000ef0c00a881b227e3e400fa08001753082e0801a0800f470011bc801c0cb5a4003208002099b0f9081180801885001b60801a0653540180080048b073cc4816808142b10032848034034404001218a230002a080011901110c804e08007130a58a0809808000c1080010d061fd1008e,
  0x80020b04530c80360806ddb001d7080a20801f9100288c800c18000135f334c80560a1fe0b00000880160800bf501101c809e46c220004c0dc18800b008005cb0096c881740e5c00008a078bcc00340800713010b0c800c080a97f00417c803c08001b103bdcc80ba080010d02148080c6086cd3300009c811c0cb92400700fcdd400a848c414010e08002094f8e10801429405801540803c110049e0807a0833f3700091c802e085478d0002d080120800c83056904802a0800283d75848804410bb3000526cc6cc000e026230002e08005e7038e8c802a0800617013860803002b9800030027a2000204bcda00016152c34000881e7140072064ac0005a0801c4b00089c80a80820bc10001ac82767eb23001ec437ca803780ad4c690000088084080035936a3008004048678004857edd800486ab6a800066fb37c00200806e7b0050148040,
  0x8141ad000714800208ffe000ba384e74002a543d18006c1a51800216080248500063481ae0992c0d0000188062083b4550004048016487cf80062186494001c34e1bc003003a74c0002080e84f001928811a5f193401d2081d575001530801408c4c800060800c91002b04802855074c01dc0804d6b011b348144081fdad00022480240803e0f00e7f4803c0801f6709ddb48058db3d4400a21f6a58000208009496c8ac4801008008ef0283a4800c0846fb100012c803208002cf4cb4b8803c1965400004035a18000607d7e4006608001511580a08150080465d00054080980805f3b0003708012052ad400ac0aa6f40018296f34004e0816c63000408809c08014d500ba30804808000170a758080e0080006d023fc080d8308950003c088aa31000028813008004930ee99880f60800329015a2c817019da8c0072080044384d49881ce08001e708001f301eb750118,
  0x25d9c003a082f615000078802a0800443009414806208004a3117b0080040807baf0180a8800e424b44000a080156b001fc8804235e2fc000e08086090100a88064080010d07e7e08018085337b0000308032080586d00353c800a08001d30af6c88132785a2400241c1cdc00540802773008cf4829a0800071038850823409bad800c071f59803a20804d4100102c802a08089db0008d080c8080146b00a4e08006d03b7400180563bc001e03bc98000c08005515c2cd080220800119080028700d92d0014080091d0c76e48010d0c4dc002cbd119c007208000e90316488088080af7f0006a8800e0a0de4001220bc2800180803ebd0252f8801e080092b524444802e046d700032080782b005d3480460f7440002077ac80002e0803b53022d04803e080003d04a038801208001c102c6ec8042032200003a0800be1330264800c0809b9500393c802c0801a2f000d3c802e1b57c0004e,
  0x8696c006c08297df00071c80223aa640010eda8f7400149e98cc043808002e3024f4c8490080009708001911ef3cd000608011e73f53a080540805683001758802008003e509c4e8807808006d300e34880280801069002f28805408004eb07b3f0801408008ad001d4880a2663794000c5d6fdc001e08073ab004ff080162b9704002608025cf002c78802808014e3009e288062080008301ecbc800c86e39c001c06561c0012080074b020070802a1f6d640018080031300e6f4805408008f505d9b4802408036310053c48068cdb22400100801bef17447480960801945006b40801401c3780028080a1ab000498800e080375d001394804808019a90132a4801c080254300b5d480720870711000180870a080ce7b00013480d80807a05013894800c04d1bc008a963c5000040803979000d3880547ae3e0006602961c003e063778004218460c007c7ecd5c00bc36b35c000c,
  0xe5a3c00888ba3f400cc0663e400020800ed50d9f40804c080016121793880540325800080073b80003008021f10e4f20802208003cb18d7f48092080021d2e4618801615765c0002082487d00018880420d9e2c003c06b7ec0072a157d800120800c2f8db9b480123d63a000d6080010100f5c48038080085f00373c800a0802b550267f080d44a711801861c3a24002e0800409125d608462080028d1b5c4c80f013536c0026080008b891fb0800408112a9000e58800808005db0098a8807808001f714520880040832dfb00006080182e44f0003618f7ec0014cf2cd4001c0801d39005e74804a03d0f0008808004a9007080805414b7b8004208006d315cda4801417a8cc001e2b47b0005a09542910000148034088d2f900006c80200800419026dec804e080ee7b000188803a080044500a014801e08002f9abb8c8805a0801a1714b7ac8032080089b005b90802a,
  0x6b388c000cb5ca4c0062184988000a08108110009b480f2033530001e8d1894007e0800f43015fb8801c46812000860a1d14027c0803605000b24854a080828500649880980d9f480006080fed7000514803408024f5000e04801e080109d201f78802608000534bad8480160800a630bddb0808a15fb1c000c0dd574006e080847700c8f88030026ea8000a069834002a40776000440862b9d000028801c0802f75010260801401e5080024405d7000068e88fc001c0c8e140078127aac00fc080061f0d16dc800c08000b30740ac802401f0d400601d67b4001e080018da72bd88042080224f04950c804a080062f0508f0801c07d838003008043cf00151880200413a8008e0edd5c001a080163d00a988804629b38c009808003f5127a2c80ca0806901002ec8813e01aed404da080078b65e9688074080028153e940802a,
  0x23d8ac00e4378bac000608d3a5d00006080061c0b54000808020fb016294801069311400320800c6d05e04080f601c4b4001c080045596672c809e080051b0114e080462ea0f4001e0857e65000078803008011390015788068090a58006a080f043002424808408014d5144a74807a3f9958001c08002b304aa60802a0804f6d0016a4814c0da684005a0802f410028c0814e08001e70445a4800608ac91f000018801a080114703c94c8030081048d00136480ba0801db705ddf08028077640003808006850d543080280800191026e80800e2ef0e4002e243c18001e081248b00012c800c0241d4007e05251802040801df502043082e46643b8007e0c745c00be08304ab0000f080f8080017508005d100b98100348366e80050080ea5f005f7880be0800043080006109180d000e08002c5319ae0804c080637102695880a2048c84009208006d9002de080341f53d80012080de5b00069c8018,
  0x80118d00201480109b0fdc007220000079da700803c08098f50013688024080002f080008b816b41004e3389c4002a802f50005c798b38004c0801a89006c00816a0801369017444821a080021d012f78820c08250630002e080420e32ac0010030fe40030043c440008080654d003ee480aeab5510003c0b171c5000008803a067794001e0810e7f000f18809808011ab037738807808009230036588040080007102f898802a080134500396c804a0811f330010c080cc2a0368022208013910d86a481aa08010f1001db08046036e34001e078438003608008a500b064805a080ada5000c48803c080003b080005906b8b1007e080002f06bf94803c080035f00855c80b60801979019f70800c08009431d9ff8804008037df002988802408a6295000030800608006fb3b3f1c807808000a701827c807a0801c33002680827c081cd4100051880220806b2300036c800c0814b5b000ef4800691a0a0000c1de5d8001e08050ed01c974800c,
  0x80018d0c0c1080045770080012080659300831c80080838b0f0000dc807208001af017d10800608019b100553c803408034ff06b43c801e08080cb000a2080060284dc001e08d71a100004880060803c65035bd4805a06df980054080013d02f91080240801a2d000d38803805c648000a080bb610077c480620801247015620800c08343c10000c880660800ed5001cdc803a08000e3028c0880d201cfd401da08012cd1c4550801808002d7066840801a0809f3b001934804c6fe94c003c09e994003203612803001d35e803e40800d3d4691b0801008001f301cc50803c11e9c800203112e800460b24f40050094114000c0628b400420804e4f011e90809a08025970c765c8006186a500036080742d00036c80140b042c0004080038f00449480181d6e8c00c808080c900047c800c080b6e100169c8076024e70001408000e30800407059d3940a21bc3d400be47f1180212,
  0x4949b800300327180048027c1800140800581606440800a08bf74005a05e4e80012b8fa7c000608006c54671a8803608060230015fc800601b33000060800f1700783c80081811440028ca3a3400680960d4000a21b2800096d56d8c001a4b2a2000520532140048080077900564c80aa0248c800a80c9a18003401c320003c08174eb00097880b00852a110001488064080179f0b244080600800fb5412980814a084a3bf00008481fa08002a11c1fd882460801fe7002c14808401b91400301a4e0c002e08090070016988060080013d051408800e080368f003d94802e080014b04125080323026bc003a629d480048080065b038448808a24150c001e2359f8009c0815787000d80807a0802f6f01007c81da08006df0055b8803655aeb40022080be15003eb880240d5f60002aa95dbc002044902c07ce,
  0x80062f008f4c808c0d82bc00e8080c773001374800208018df0d2e48803408136b10008d08018184c20003e1cfc3c001e1769480018061dd800fa0800fbb0d26e4809e1c21880028080325d0006d8802a0816057000a5c80325be94000120801a2d004c3c803a08008830025088086080899b0002a4815a01c9f8024608012d10023c48050135d0c02762bcd50006a129da400b60805855009f10807006c7b0016808024af004c20805a083332b00054c80420d6158000c08000ad08001b701833100020802ba909495480b23c29b8003c541410000e08000970789648090080952100098c803433b094006e023f5000300a9450007e08025810044a4817a08026c9018e6084f20a3184003c08029d50025ac803408000ef4b8fac811a041418005008000f1080039704d54900d20bff3c0012080001d160300802a0800a63005d4c80700800ad97c2924804224c1380078,
  0x455e1400262205e8006c0800f2504c720809a0cea3c018208000bf01ffb8805a08014b704dc748094071064001408002f9014ccc801005766c0006080020909ed1880140817d97001130803404a56800b608035090004f4837803f4dc000a08015bb0be99880a80806f11001068810e0a4b14000208061e10109888052080038f2ad73480548a7ac40036aae17000aa0801279000dc480c407908c000c080d2e90003fc806208003e5064e088034080008308009a901db510012026d6c002401c89c00060800b03843bb8806201eea400243e3b0c003a0801ec101111880080593f80040084261f0001f8802c0800b8d5e95b08054080453100123882b80800d8b0074c8829a08660c01da15dd500010db531000380800265688d00803c08012b500453880a0032d48003608072e300078c8012065628001e0c780c006c312504004e397cc800d2,
  0x80d5c1001188802005369800d2080013308007c30121f50058289a7c000869cb5c00d60237d800560801433032a6480342eadfc003e082883b00006880b2080510d001df4801a080631d003bf080360822cff0007048016080015108003f500c2b9001808002e31995788050088d680022c446ac002a08047c30007b080080816127001a00803a08000e90177b4811602642000163d692c005a89058000d20733d4014431e8dc025e080062f00ab1883f0020598010868a558003c8d6510007e08040b10026dc801446ccf4006451c6b4000e082388b000268805a4d3f5c006008017770035248024123f9400100c52ec003e01acb0000c0c446800302d51f8007e08008bf0032fc805a0807a6500111881241739a00020080041b0039a0804805885000a80806c5b0014c0801c1018c8000e01c96401140801b5901bf448040,
  0x13369800140805fa100cb20809a080014b08002b302391d00060801b6b015ea08032081c98d0005b4802a0869d8004c03ea90035c08099f1006968805208005150061bc803208005951b6e30801c0820d11000b588018080139d0015488024080096b5fa8a0803608566810001ec800208156f1000310803c0808119001918802809ffd1b000018801208029470023ac80d21a5f20003811a830007c047628008008647c50000c88456081b4730006f48034423d5c002471961c00200802f0507ebe48018082001d00016c80300809d6100025c824c08c30a700001481da08004cd09e380803a0800bcb002ab4805a038418008a61a9f4001e0802d3b000f78803608001851d4654801e23742000089685f000160814e0900024c80389ea034000a094b60005c090ec8002a03fcf4004e080ee0f004388801c08002ef08004e100f3c1002a081d34100183c801e3f8730006608002bd9f17ac810a08067e50028f084e4,
  0x2002a40044080d12f000f7c808208006853bd8d080200809fa3000ef0801e683d5c0024081b2a700008c803608001f708004eb00782100300801a0500e78080a0080084101974080260979101000014814a080013308001c901b9e1001808023dd00f8308012080036d0176d4804c0808bd90001d480604ca55c00080800259006014801608060bb00094885ae08694cf00005c800c01d52400cc97b0f4000a08005770093d8800e08000470432bc8066072a1000a008000d31f5630801e080393d001eb4805c082443300018480460802b3300f7b0814009b830022808010e7030a608004080001f971d18800e1f58e4002808e5c6100006c8026a08f20005a080025708002ef0169f500a80802b3d046dcc805e0800d87007560806e04db7c000a084b71b000030801e080004f0f0f8480120800dff0b6490808c080169f000c58802808004cf0b57e8804808017ff062aa880a2089d240038080088365011c853408011c3003ab48010056eec000c08008331f8dbc801e,
  0x805a7f00579c801a9f49a8000c080033500d31080160282fc0026069d58003408853000540399a8048c0801c8b00a650822e0863c3d00003c800e0806caf0060288090080076d002258801e0213ec0042025b5800be08086c500368480080814059001a24803a0801b3113db98800808023590009e880060369a400be080005908004d50304210008080193102fa70808e08002591c75d4811408008290225248008bad9b400100933d5700000c804e0243c00008058bb0000a0b79e40008080b05100128c801e08026c30007f08040080072700d5f0800256a664006426a36c00140803cbf006cf4800699c5f0003c9becb8003c041d20004e0800d0117ddf4804208132f10001c080b8087820f000030839882e16002c808011392e65308156048ccc00440801afb0637f4802203247800cc0803ec500fc0080de1f881c002c8f3e0c001803a06c0010,
  0x356400008037c300054449b1800544afb60003c080e2af0030f88016080032900d674809608001a34ce2d0800c28666800a22f82cc00128da110004808000e507db808038080096b604a5083cc031d680070080151f0531a8801e2ecf14003608006cd02adb0800208007c335e7748046080017500db6080486bfd30003008118810039308014080246b0dbf888016080258d0e90f4807e89f2e0002a08db0d900003c80c2087f7b100015882c4434d40003a080085349aafc8012254118001e08135d700042c802a08706730000788018080058f00d0688012080220900393c805008858c01b00816d710017bc8010080006108004a307fc75001202b800000e0805b4b0276ec801c08070bb0003fc809edd2130004c0800c5f007cf8804e04ff8c003e768d40003a0800f6b2fa7bc83540800e2f00222c804208018a70695a0801239be2c001a0802f4d001a0880421c20140004,
  0x801567019a4080140bea98007e227ccc009016dddc002e0b046000022d3aac00369b85b000300800d21003310812a08000b5020b5c862a0fdcf8009008133810001f88020025e3800420800ed14c6814800cb9e8f400b41fce4c0064c8f25c001a0808837012808804c080344504deb0804ab05e5c0016080004f080029304cb3100842f2ae8001a08001f38014b4802a080016700c3a0801e0808d790010cc80046776c400e6081c591000b30800408004a30039d8808696a46c000c0cdb8c007208001a3025f40800607198400180801aa704f0cc801e0804a7d003788803435e260006e080afd500229c8342080032b00998084ce01f24400726d810000400800f5b001f80802a080035f19c98c80264c4c600046080cf9b00027c80060806b5f012a38808608000b502a1c4801008001df05f9dc801e08003fd0229e0805a17b3740024084238900024c8012,
  0x83178f00006080380923809000010802810b42001a6080028d0439cc816608017950013c882300afa30d00000880240800985001a20801c06bf280026578834003c029dc4005e080107316a4a8830c23ddb000e604cdd40004041c040024080011b00cbc48026080101f001bb8800a0801d9504b8c4801408072f50007f4801c1c839c0044085936500011c80f408c784005608014d50d352880420801ef70346cc80c62d4298006c080078b0086b0801e080075505e2a4801c02ca5405de181dc000461b4be4005409b9f4005a0db228001408054eb00b4d0801208075bb01190c800608005b3012b00809a19a724005a0310980042096cb4001a08040eb0140e0803a08003df0236ac802608003479cdf6080a212931c005208023bf0258d8804408001ebd8d210800a082949700009c805042e72c008225fd880078080006142a84881740802ff50004e08030,
  0x805c05001488836e402d1c00460827e69000150807a0378bc0096cb251000760800c6d21fec4800c080bbc9009ec480f608003d108005150085210036080475d005b74804a092dacb000020800c22b9880076080055d102834805c32344400840e164c00122f2c18008a02c30c01009760d400ba08596d50000f081e20800745032d2c802808022ed0aa784812c080009d02cae48146280b380028080227501a4d880c20800e5900387480600812f2b00311c801e08011c500dd08800a78cf3c003808093ef0059e4809a0d61d0000608002f91c71fc805a08004bd01f9b08026b0ff6c02c20a092001749b21e8000e08010210021c4803008005651cb094804e0801f4900bea080120951a4000a6b0ce800dea9f68c0014651bd4013608009a3015b5880c204804c004e0801475041d0880d0651378001e03eae40026a293d0002e0dc7dc008a,
  0x80417b006c888028036ac802760d08b4001a085e859000058801608003a105c5448120040c8c011c0800a93ac56c4806a1ed710002c0801b470f9e18801e08001855733ec802a1b612800600ad9080126dd8274006c8a6104003a0e7db000c20802195073c84810e08006f7002d10821a0802531004df4803e08005c91782e0800496b7180002c2c414000a1000013de1980c06e01a4dc00169b9958000c03d1a00006080011b063204801e0d6e48005a0419c400cc0800727006ccc83f80801b411d6c4480d2041528000a0800e870273e48012080001f080014b11ca0100780802d6101737080aa0d3e5c008e08000df2ab1608096475fa4000e98d9c8006c0807cd5006880801e08001eb0077b480fc0800c31002e6c810808044590226c481060802d4300249081380802af1011ac0803c082661b0000a8800208007ed00f1dc80dc21882c004e08d5c65000030800c,
  0x80d597005a14800408000e502202c801e08005fb8b3560803c36973800440800ae70111e080280802beb00411080ec080312d003c58808408001a301a090802a83aa4c00e40818d3100076c806608129fb0000f8803a07344c01520806079003950837e20aa24003a180000508001079b3401006c05d678003c080857b005a90800c0800bcb00e71880140a5eb0001e0ab98c00340f4fd4024e0801fe10026b0804e080092501705c803a08001d3173460801808000a303dfb081340828e8003c0800d1300cfd08004080332500da588030080138701a5c880b60736fc000a080644f0012d8805a0818f9d0011dc805a01d1c00032114b8400241ab88c001c0800af307884c80ce08a409f000040836608004bd062794807c08008ad0045548072042588000c0835141000480800e1c646c0010080173300ec4c8006080006105bd8880aa21dd7400162c9bc80030080307101579880126e5f44000e,
  0x801e890554748066035b2800f0877778000a0800281014d24800c08e6edb00005480740803703000ba4800c01b31c0052142578008008400c1000058807e160dbc00163fcb40001e1fa69400120db1e00038522c70005e672f8400741c5c2c01b408007c30358a48002039920000a0800425005c64800c080093502991c802c0802d6500c77c8064061bb401220801b6b0fdf1080180802e25053260812c052a48007e21665c000c58c9c400340802cb30009cc80240839df3000684805a0806d93017fd0803c080035f020b0880140800a39006af0801810c100001e022e4c02800367d400140802e7f0220e4812408039bb0573e4809c080079d079a0480c00803f0d000774809613b810020008017e9021370827c08044a102712880940800fbb090d508038080147103d0a0800610915400040803cdd005afc8042192558002c0800e090572508006,
  0xc4f2c001ec3a7d00014723e180016081451b0016d480206f109c001016bbc4000208000bf022c2880660801c270014248004d50d44002c080071f002e3c80340783b4004e08031db023ec88038080327708309881061544c400500a279c0084080058f08006ad005e05062a0800095080018d02927101441286c80058371d18003803e278000408003b94f026080740802669000ab880481c1678001c031e30003cd73448000c08000e3030de0800e62b334001c39485400240800c0b001f8c801e080003d10c9c880060807207012fcc804e9620a0002a080032b0102e480540800511bcbf5c8114b8b54c002c750fec00040802f5700195c803808001e704147c80420800bf581192880727df254005a41f3f000fc0800af1135628800c1ba48000640288d8027c1c4040011019df20005208006d9003ce4838408008e997bdd48008,
  0x80090703096c800c1f3e6c009e0806ae100057880120cb84c0016445ea8004e04de440068022a5c001009d1c4000e22ae3000060800e2f03ad44800a0802afb008790802079a6300070a5d7d001dc7aed48031008003d700ebf880061c0344001e0804a39009990802009dc10016c0a13e802d80836bb1000128800a0800047080010f2f256d000c0d8cb400fe080051700bec080a6080033d0172d480c208001b719d5f080040802d4d00685880067f5c3c00061ad63000320801c13002aa4807e08000fb014d70803c0805dc7006dd8806408099af00d110806608009258fe9148098080004f07e47c802208087a101341080ae08015cd004af4800c6c4f1400320802605000ad880248033b000580800ab512a8608050c12e00031208039910604fc83a00864189000024816408176b3000a5480340800eb1001dc480b604400000a8026a7000701327b00012,
  0x6436d80676080bb2d0043d48062b6b4d8006a08029a703d0ec800c0e37240050208a3c00a2080059303723881320802bf90035bc801042672c004a063a700034080014b0ce1a88014097ae0000413b9a8000e080160700d4fc801808002b3007b648094080011b03951c8012080023302088080481eda70003010000475b3ad080900807fcf00ccf0809e08004cd039d6480340800329021bdc80ec08003a9005f44818a0825ec5000120821c080aee900055880f60808d0d0030b4807e0801df90062408018080080f007a1080900801db70025b0805608006f1020d7c803607ba88001c79f4a000f0024cc000de10f14c016a8add900090859790000608013c3095ce480242c7c34002a312148001608494570000fc8054080028dd0cb3c80ba13f4a00038a06bd0001e73dd7c0084080103f00515c801018990c00ce305a10039608060f500263c8094,
  0x40fc4001bc14d00802760800805002b2481182edeec000808020ef01bf7c8010aaf694004a080051703a898800a095febf00000c80060800aed0264d880140426a000040800059080089f0290e90006d82eec002442caec006c33399c003e07ead0003680c4dc005e080023307c1b88014c6a7200052ce48c4008c8eceec00120803cdd0217c0809603878c005a0816b1d000ca0801c16ad7800b60210040226080cdbb0024f0817c080139f065f7880525fe50c00ea02d900014a080017504ba7481a60800e751ddda0813802cd70001608000d3080015d01baa5001a080038bc039b0803a080006506c7748042080273501d988804a21bb7c002208000b323808080320c3b1400ba081135100185880180800905036a58800c08a6043000020808202b91400181dadec000c08000bf01cdf48026080ada100144880280800ae5065b38803608024cb0068dc8062,
  0xb78324000c082058b0000948006822578001e0338b4000606adf0005a080110500145c80060dd270003c0810651002d2880163ba3fc005a09d428014a080035f3b07248002080080f1d3d80809c080425b0009388064080012533a68080cc0e0b9800e61135e4009a06b3e8008608001fd0d91a4802a0846517000038801c080006b168db08002021f2c007e080031d00f190803c319e58003c08014211356a080460800cc728529480c8020c7402740917c4014406d53c01c4080305b0066f481728cfd78018cbf5d100062080f6ad0002148004084c02d00009c800c034e24001a0848be100011880480a7408002a049a9c003c5b9b940030092d255000034809424c4bc005c53eed400ca22da78001808001eb0314b8803c08004eb03096080060a8dbb100000c816408028310010cc81600800e870051e48188080d85500028c807e,
  0x3fd9f80002d9ac24000c3c9c5c0016034980000e41a484004206dde0008a080035b007b4c801c08003c700bacc806807481c0072080103f001060805a080230903c91483f612f2c002080560700012090b64001e0800679002850800e0d78e400d2080118d00713080221c21d4001451932c00420800e4b038c6080040800b9900cc788048046ed8002c0811ea3002a70809608004c70082cc8006a42748002a81b3cc00583c0ec4002609bc1800160803eff007a1c80960807a11004bf080a4080094f6df3d88010080ad05000708802a080ea8500027c81f205109000087eb9200004100001f4d4048801e1517ac00fc08004eb01518c80ba08014710d359082ca2123640216080003b08000959b007101680800709843ea0803808049e500031080062e03c40052a17b400062d38a24005407d9a4009608182ed001f488006,
  0x11d670000a080038f08be6c843410d39c00061b0b68002808001a30159d880740642d00022080011900f5f480620805d3d000c98801c0802903000e10800808082450017e080160800bf51ac91c80140800f250037dc800a0c2358000c080006b080018d0245a100aa08005cf0246dc801c080007f94acdc803e0800aab33fbc880241a9390002a08029d50358f4807008008710106d480b4179604001208204bf0002d08138056520006e080148d24c2fc80a00808fb3001efc814c0800d3f159a6c803008072950006648070080834d0005f4803c104f0404ec0f7ee4024023f49c01020801c8b09a2a88002080022d00da5c804e0a18280066a3636c001e0854433000050802a0512b40010080a03f0010148066d411b0002a0802ff5003a4480140849537000044800639e9f8002a2608f4005819773c001a12973000100dbc90003208047cb02e2d48036080221b026240807c,
  0x8006cd47ec2c8030080c9530001bc801208000ef0800223140d490032081451f0000dc800a080164f1d7f908012080152b05763c8002627cf8002808002391114f880e0082856d0004a8806a093a1b500003c8002110920002e08f3dc00a2080001f08001cf8f304100680812efb000470819e040154039c074e4c0076080044313155080481f1400003202dc14001c9d97ac00621563e000040800d0300c52880300806b9f000e88806c1466a000060804133009d14800618e86800840814f950000c0807a08023ad045d24800406504c018608005fb008a7880380800f951ad9c88148022578003222d494000a0808ac10006c0802406a8a8006e082c87300023c803c05a9940036081a50f00008880a625b0cc004a08011a1012bf8801605145c003c0c2e74001a13c40000167aa4ec001415f6f4002a08001150499b8803a01d64c00c0183204049a,
  0x2528400128e46d0004a08018b31fd1ec80460800a21ca533080421033bc001408597b500010481f608079910005e8800c0d62600008080d721000d10801208e3a77000014808405bc3c0024080634f00124c8010139704000e0801e07000b208040080949f003ea080660813b110002dc808c08c272b00005c80ba0826d8900011880d2080128f03198480f497620c00360806ae700039080de345d14015208199f30010d0800608019db0015d4801e2370b80006080031d005a64801c08001913363fc80361f432801860809ab70029ac800208090230015e880f0080629f00105880100804e1d0154c880360801093001704802c4d1f7c00280c26040050173b7c00100c3984006c44fe74004ed5d0e000440803b2d022f48820e0800cf700543c80fe365f800028080962f00d71083c00959ba1000030804a0e0b54001e0800c411dd1a080120a7e54008a155cf8011e,
  0x2dea000006080003d2365a4808010dcbc0004cd5a2c004e026d900036080e32700612c8012081124f0006c080d80801b3b0060308444080205f07b318812c080016733c39083a4069d88001208cd8970000648012083783100016080240e9258005405b150001e080036d01df44801608013d500bbf8806c0800577047370802a080076d0130748018055cd4003c0815c1300225c801207263000260800cfb056504801c3761dc003608af7ff00006080061afeec00020804115007490803a08014a101bdec80ae0806023001380802608002d7025d8c823a0800d2d1c28c081de08003f10e820c807408004eb0defdc80ae0801835002b40800a080fb4d000fcc80960807b550004808054080120d311c88801208000c501cc1480260748b80034160800007808011270595b0806203772c00180ae014008808000fb00f59480fe080010100df908010080024b0c4e30806008000530eb830804460c5d805aa,
  0x835a1d000078800c0f789000200800fad01bdd0802e08001997bf0fc802c0977d0300002c803c08001070aa504802208008ef1eaa40809c1923a800bc2055b0002a356224004602aab000060e649c00d20801549000f00806608888ef000024806e0803f6503b7f8800608008db0368cc80044fcf5c00260804b07008f98806426895001344bff08018c083d84f0001d081982ca0800570082ddaf000160801810b970003c09ca993000008804265b5ac0040080199900a7ac802a080202d0f1fe08048033570008a08012c10838ec80500816ec1000334801606fb10001e09bcc1100000c800c08020a100348c80180802947001404801e08007130078908018046d40003e082af250003a4804e080052f003c08801608032d1009b0480120857dd90002b880660807f79000c24801408002ab7608d480280800d69432e648006a9d508003e0815043000d64803c0803f5903f5a480c002e364000a,
  0x80e8a9000584807608006b900307880420260f4000208032f9005e1080540800c31184fa8810804e0b8000c08000e342c3e0800abcc0dc005ca8d36c002e080060d675a6880422683d4006896cbbc002a08000950542908004080e639007068801e639864004e08009d9c9b1308042080690b000cfc80020800fa7065f188040081d9800600b461800a802e848003c0800293b5182080de080062f00666c85f00800f955b2dcc804601cae801b008b512f0000188024082187b000b70801a0800de501726c801e08185f90016a080540ed538000c067660000a086638b00012c806614fb80006ca015680014807c800004236d18007206e73c006803524c000608001a5015778804216297c001e08082d50158f8802e08152330003848048080ff9d0021548024081be150000fc801a080015b04d0b0800608b82cb000014805a080028d01a3b08054081dae90011788010,
  0x8002e307ad3080065dec3400021b0d0000ee18e8d4003e080009501f018807c26f8b0018e0444ec013207b3d00126080033d00548c83be03298800a20800dbd001d348092080033b178c00805206d8e4000e2d77c00022cab63c00200575440058081b2170002dc801803561c001e22cda0007a080006708000df04556d0006080329f046be0800a08040210071348030080395b00420c83da307c48001e08452c005e652380000e08085a3002ad480420813f0d00026081e408003f50a80a8811608001a500913c803c0800dfd1dcaa4805edb46080032080005308000f104b0c5003624591800460801505002a24802c082548d000184802802d72c013e0286680018080022300c1c8809608007cf001e24806c080b2f900417c80620801a69128540801209e98c0078080243d0009f48034080048b03339c83a40800da304203483340945b4007e08e120b000018801a,
  0x403800342180001139582c802c08153910005fc803c04fcc40018042ac4006a0800a2111e1b88014080018d080036d01e801004808002b3143e3080901313f000f6080219500d6c4802208005950038a0800608001b1014c1c806c08004a9018d7480680be2eeb00000481c0488eec000c05e944003c0800de702b164802a08001c90222a880680837b6700009881143e1fd00036080254b0007fc8034080b48b001c5c847c08029e9019ccc80060801cc902dce8801c0800ceb166b00804839fff000060a6914009e08011a700305880100f9648000e08125ad0032e480de080001d1597d081600802b99002130802a084318f0000cc8018c1ffec005a080732b015fa8802407c2f0000e0822b110001b4800c080e1b5002e048030080377f006c74813c65e40400a808000c7198684800801d6b4002a7ecdd000340208680030080007102c2388006546b34002a080079f12595880f207b07c000a,
  0x80045d071c28805c0693e0000c080a5770003288040080021d01b0d880d408047fb0017208102080bb910002ec802ac56cc8001c08000532fe71080200801e13075df080283186c00080080059f00fec080344de06800445473300016085d5950000b484dc0804f2500739480189afabc0006062d10003a763074003c54033c005aa9a1300008797c00006c06d988000c0801b2f0082f0807628f524002a080a12900645080660803c650008dc801e098b7f5000018802a0800653003c9c801a08067310008c080d60806b590131c4800e0806415000358808e1a769c00cc080299b02486481d408000a709edb480b408017cb05bfd4800808003b3003c1480360804bf1000ad8803009fc38004608005d10047ac8020a7cfb40220a2b8440014cda1c400ac080002508000531e47f50048084e15500026480b4080394100db8480440802fab00aeec8012af740800c40800e3500b6a08150,
  0x80570500038c800c07476400720e02f000180801d89004360804c08008690ae048800c024bd0001e0800d8d013704804a0802afb0468a080241625d80034080047f065cd080260801aab009484802208052190098a0802c808b8800dc08043c7000e70800203eef40018215f44000608000e5012110805e081393f0015fc807402743400a8089dfc700005c802808046270038dc801a30f93800060acd3c00d61681200092080574d0008848078076084000a082487b00007880de09dd4c0014118cc400880800e9b00144c808401d5ec00f2080031d031eb88058080028708003130074b900a20800065080016102bddd001e098fa85000018807427c5c00024080052f0a6c88800404563000140800257010918802e08004cf02730c85a0058e24002408008f5004b3c804a080110b002e70801e08025970045f4801e55bbd80036085b7c90000348036add100007808044fb0214f0801c,
  0x3251900084081a1b9000128808e0441540036236d00001808000e50113108092080094d001dbc805ad2cc08002287dbcc005c154cf400d208008cb0487a880760a102c900000c831ea2dd70006e028fb400520800fa1213c908020081411f0002f0806a080021d68ed7c82f6058c7000060802ae3002d44807e07f50800480f6818004c08098810001808006bdc86400140c1ed5100000480787c1bc4006a080774b0029b880683096b80018226be8000602305c003c051ba40010080ea35000744805c08017e100a8a4802808001b11035e4800c08002bd1b8784802c9c9c8c004211f6c80046080017b08002e700cc6d003008002f508005cf0052d5012e080438d016ea080b4080195b047f38801c080051103d80082a008000bf080030107af41054c080295d000708801208009557e9e7c8002080006706b800803c08002ef0aebc880280800fb304b348803e080109d027cd4801e08002410b5880805a,
  0x80007104961480960854af90001c8810a0803d1b01075481aa08017b3002650815c0595b8009c01bdc001da0840c6100037c813e089c3d7000050818608053b9000adc803001acbc00700422ac000e08002a5015958800a08005db049d34806063720c003208006f11f117080160268ec000c080f4630002348008023eb4000a0801253022698807a0fc5ec004623b3f8009c083639b0002d080086968c0005e08015c5006984802a080018502865080720963edf00000c800c5b9884002a0bfee001faa6a71c019c08036e300218482e808005d1003bf48054080732100179480780d227c023c650b6c009abfe02000080a611f7000010800c08000fb0255c8801209d2fa500001c803052240c000a08002f900bd60802c100015103a43880067aa1fc0058080a3c7000594802a08002f50dd4788080086c28300008880b44004500018080018d00b0608084080137b0042088024,
  0x413428002e0801459396d448006080002b06513080f883a0a000a0ad92e000540805c6f013578801408003fb1dc7d0812c033688003a94ac64004808000ef080037101bf3d0062357730000a080be9300012c80a8c9a95c002a080052902884880480824a3d0000d8801e080005908005930646d50164081e4d900016480241c9bdc009008003ad01ff9c81ae080211304bf608138083602b0000f080024b3cec001208000c54418a8801e08058a300067c8004087fac300009c803606d398003c08003d7033d20850609ffd4006408049550111cc802c080659300065c804c04f50c00600b7624002054055c0052080141b009bb8801277145c00202b1b4c00360b2a8a10000088064287fa00068081d4b90000b080060862df50001ac800a08000a33898b0805607bf04001008156f5001fa4800206e72000061af8b4003c91b514003c0804eb50016c480fc08ce4dd0000148034,
  0x2bd7000ba08000fb08001b71fb41500080800aab17876c808a08083cb00165880b2032c7c001a083800006a081681100012c800205bd68000a9b32bc000808005bf0c8b7c809408080e70077ac804808003d10bdf9c807808001eb080023b0177b5002608026050400f080480800f433ac780802ac62abc001e08551a7000070800a037aac005c40ba84001808004c728deb4802208006cd002310809e08024af06b56c801208162d90004d0802a08034ff00c454823e080422304f68083140818c97000158801e4ebf2c000a0803f7d002b688042728e8c02000eaca40124a3fcec00320641c8001215dc04001206e3f0006009ae1001c808029830391c0803a0831f2b000054802a08070ab0044e8806628ad9c001e0800a930b36d0802a08144250033248036170b50004808009ef003660800c08005cb13327880a20800b930c6e4c80720800209910fe0808c08eaa2d000038811a0a8d7c022e,
  0x8c898006c62c220002017be20001c2f3e68002a01cb9c00a21eedf0001420166800587c60c8006e08004690195dc8018080416b009194800a3db1c8003c08001b100e4608096926844002c64a0cc000663f0d00120080010708002cf022d5101ea080021d0076bc81c407278400be08032a7000c188054066930005c085b63d000028808e0804bf100390c801a080028304bab88016be2c2403f0126d5c000c080045d009024804a4c5410009c100007f0c10e88018538a08003a0b02ec005a080159100d08080120806ff700ab548008080004f03373c802a0800d1f015f68803a0d287c0018dc8dbc00260b2228003c09d850001e0801a4d000adc803a0800047080007f13ffe1007a1ae4ec0046138c60002a20fc640056052060007e080099b0044bc807608002e300feb8800208004e100ca2485e003ccb401c2,
  0x68f34003264d0900048080565f00958080042f5368001a0808be10002cc805e0892cdd0000a88324098340008a0cd17c000208004271596288060082e001000178801e080619100115c80240802cef00c994800a5132700018342d20003c09d492f00001880388bf7d80042081ee1b0003ac808a4d43e0015608007092e09dc82100811abb0001fc80960f1f48002875f948001e0801633002f34800209817b30000288054080044f08004fd00353100280800293048720813e080156516247480b624dc8800460800e5d1039ec80380545ec019e0809355001a80807c08000b5080064701d8c9006808013eb001dc8801008005510071b8802c01f640004208021d700218c80160806a8d00087080800800de5003290802a08044f900058c80400805395000ad48056080048b00dbb080821bbfac00120746b8007ed4b65c063e08353710000b080480813dbf000620812abe3524001a080114700b1b88070,
  0x8028d500747c800c0801613002b74807e080017b03c228801a0800e4b0029bc805e0800161024408800646b4d4003c7630ec0042080af7500195081381987800002083baaf00030480a0080cd9f0071f4805008000fb0b0bf481a8080d50b0052748002129e180216bbe1c400d830ee5400221112e800924709b4015609eed801840800119080024b0e30d100140256e80012080586d0040f480160802db3007a5880900bddc800360801f7b083d3c800e0800ae5032b10800c080f689000278804c0800527122280800c0800bcf001458808a09e82c005c081790500025482aa0804d6b001128805010af3801481b8b08026003a8b8000a080b1b9004704800e6185680046021234010408006171ae694807c08046c900b10c804a024fe8017e08001f372543c800850e2c40048081a5af000eb4802403ae94001c230c64008c3d5dfc00160809815010248811a,
  0x80700f00b4608018081058f0001b0805408020c30717a881a60803ba7000d2480b2a11768025a06dce4005e08011e7000d68802c0803eb900079080120800f3104ac2c80780802b1300a58c80ea080009d117d48800a0801f91004f44800e074618003608038210442948006080018508003010352c1004608057770018cc81380803847013c2c804a4546f000280800049144a20802c08015910dda28809a081ec590000fc806e08055f30020c8803c08408fb00058082b00803ae50401a080140800c310ed418805a08fe5e1000014803a118170003e1790e40004080e129002cf480540b6de40002025b20001e09f4ac0022080803f014520803c0800259045d988036042e7c010e0802b5501dd60803209ab04020a096de80046162114001422494402100ca2f400726facf00198080125f000dc08174039ae800120800e2106b8b4800a080095f02b7a0802a40a064002a09c8e8007e,
  0x382be0000601b614001c085ff750000cc80622a4c4800820203dc00f80805437008bfc800c03118c00960e1fa00318110270000c64a3080006080064719f3ac81720ba1f803c20803fd30288048078dbc62c000c0819ab700022c80c434db2c000c0802e5701667480080802c0f076f34802803f174008a400878001e08045c701a0ac802a037c080036080b6db00024c80063ec4c0000c08018e51a08688056080187100103480960800c0b0013f083220800047aa312480360801a23047160806840a27000162286fc00020cd720004c08001a501fea8802c0800f470561b080103f3390000208014cb0145b4801c44fb2c00546d97f4007a08e1e7b000038802e08005bf00684c8032080606500a348811810000fb1a4708804408014e303eec080be30eebc01a608013df007be88004197e5000ba0804855007b0c808c080052f06d22c8022,
  0x80079f01adcc851e03b198000a08194c300066c80180806d9300084c8012080c1010002d0800c0800043080006121f2b9006e3b387c00160207300032bc5bd40076080031347da20802608010910090748004059c9400081077a4000608000ad1007b080280800119080041b020161001808156070003f0802a0861e23000054805625b890005e281fc4001a08039ef00ba4080040477d8007408024410009b0801c080033baefb88804808063eb0096788014080040f0137e080f0080015d1ed480810c08034570005b8800c068970003016da30003c0801ad7162e28806802aae805ce080385700ab84823c1b7f9c004e10a0f800220801ec1000ef4801a0803263023a808028657d50007e086c87100006c8006192828001801c428005a5c08a400060812fe5002328805c08012d1003380802e08bef2100009c809c08038530028d480121157280002083f2a1000584806c053adc0006,
  0x804531016bfc802608022e500c118809a9078cc005a08005d572819084080807ed3001500801208053230253ec843e083e04500042080e6080049d28eb7480523f6c9000980802ec3032a40804608020e300786c802a0801dd70031e0800e085814100032c806008004a99c3f94804e080aa4d000bc880060baaac00600820cb70006448006036b500034081be8002a080088304488c8044089950500002c8016080841101566080269e6054006008001af011c84809c04f514003c08082090008ec8036089e1410000e8806008004b10f4468801e08142c90001c48028080015d19dde4803808042910062fc80c00802a5f0074bc802e080032902f160804208063c10043a48012080002b0e383880020800f95001f348090d70eb400360aabe8000a08000bf08002dd01d24501f49449d402d0082badb0001fc80286b24f4000c080004907f6bc80060800283296d788018084ee3b0001f8804ab3bc84002a08000a702da00815c080de77000608800a,
  0x80812f0014e88062080013703979c800c0801ab10013e4801c0800925001a0480120807207000bd0806008038ff00a59080d2080134300d9d4806808001e707b554801e080024b805b20800c89cd08001e11579c002a0801b2f017dc880b40394d000e8080051704cec08158549ef0052e08170630000bc804009b11c500000c803c0834e9b000054801e081d2ed000600800c9f9d6800120804e1d00e7e480140ce63c0004082cf590000548044861d0c018608059f3006e00805a080085d0088548016083460300012080384ee810000a08006414b54b4800c080094d02ce5c80485afaec0020080134900a534804c53997c00180a65f1900000c80b0080385f01f964800a08002333298f88066080187f00320480080800f7f0645148052080118101750880300868c530000788068080553901022880180805e490003688046acf5fc0042080b4c1006fa8813e080075700a0d4800610a100008408000c514a528802c08000f10c5920802e,
  0x8004cf01f8e08028034470003c0800101058068804a11c9a405280c72bb900000481c81ef3440046250278001801a5f8004a0e040400a2345d90016206383c0046080009d080023907ae810078041f1000182dd260000c04450800382ce7c800540b777000106d56f00030088484d000090802c08c3d5100003880584523880018080184d005b38802c08129dd0003a08016086082700003c803c080003508005090e9afd006e08195ef0000a08040a86d20006e69e3fc036a3fab9000020807c9300033480160803551000e4081e0080025f05fe8082d006f4e00066109b9c0044082e20d0001ac800c316d9c0028080d321008a24806208005b301e22080280412500014708278008a08001070590ec803c0801795005dac80120800b9b02c00880060800a810dfcc480180907ac0004058ddc00380808fef0039d4801808206590001e48046,
  0x596e001f8daef90009602043400340802d4300612c801a0800bdd01bc38817a08cfd400d808de88f00004c82380800e9b00953480140828e11000464802408006a1680a44800a080006d08003f505409100060808af100096c8006080089b0061f8806c504720006008000c708002ef048ba1003c082e8770003188032080503f02d4f4802e5e3878002a080232f01023c80624a0650003a07b5dc000c08001f7028e9c80261ca43800be089fdc0002080aa810031888018080064708008e100311900be082e54700048c80d20856c2100013880c60670ec03b608004a3097f1081d2085524006608002d73276c0801e08002dd3b58e480a2081466900054080140800d3f3fb518808405a9d00030324e30004e0803a1f0024f480de080660100155880f666c55400160800277080ac0800c45bc28007408002e30d1e408048345df0001c080065b47a348807408054df00a49080061e6e14000c080337f00f8548066,
  0xf387001940818df1000cb8801608000a307db74803c0e5af4004208000df93b16080440801feb00b078801e0e75d4002e1000209024600801a080013714756c800c0818a40082232e30002608005db02f6fc809408c46c01da1113a80192ab89f4001a14c21000483b99600136159264001a080014b01ff0080360c25f4006008019ab012e8c804c0800d7900225c80380a3d54000a08004eb5ce608800e01d4f400360800377c59ff080180800c7700ca00852008000d3028bc08060020d0001800800013201000801a0fef7400480bcc91900000480fc0808b0d002be4804050b314000e040fb8002a08003d14ed47480220801237010110805a0421a400b40800035072f3c802405a264001e0800925013350800e0803b1b00133c80a2034a30000401e828000e080e00500083c80240800fd301ef04807e1aaba80124080082300216081a0,
  0x618dc0052085ab80062082562d00008c80760804541001d58800e080188f00bc5480300800bcb003afc803c0968d400960fa1180028080f773000708802008000a301c5088034651f0000a4a818680036081c54f00064c800a0803d2d0004988002080013914f66c804e080b65f0004a8803a0d4ea4002c08010b11350bc80600804a0301c62482200800083080154810e080154900a95080a40a12fdd00000880f6080007f08001cf04d105005e08acc0000c08000c108001510a507900480cf6a80026045074003c0ca094000434c8b4000e08f6ae70000108028080022d00b460802c0801ebb0009c88094080002907f9e0804a0f0a0c00100800871004ca480860804db3001520819808018f5006430808808aa9cb000060825a08036af000794804e080026b0fa3d08054080585b02b7988064080bc230059a080305de1c0008c0805e69000398801c081dee50002108048080546b000d20800c0800dc9008028803808008290039c88334,
  0x8000c703fdf480820e7978027e0801b7f16e38c81c2081cb43000088806a0631ec000624a608001e0800dbd00a62c80b408b2e1100003c80121959c000200ae88000340804679010ff8802a08076db0005ac8042080063d007bc0807802af3000e03d02b0025e0b7944000c0807e3500547c8006264c70009a0860daf000084805ca179340004080576100c63c802042f2d400220425e8000617684400022c5ec800160800ffd05964c803c04fbfc00360257b8002a01e5640018087e72700006c8072232fb000de084c69d00012c8086039428003004f04800120801fe708dd24803a08006d30077d08018080003b080006120424100c6080023901854c806e080279500e498801c0815b290007e0803e08022870020e480b208003fd1b7a4081e608037d5002f04807e08007eb00769885521e11ac00560eb3d8005a0801c810e0a5c801008015d70f2f648074,
  0x808329002cd8810c1f110000c8080242903a1908006267e8c001c09e604000c175a64004e08004454fc2d8801408006850032b0801e0800a5700464c8006081842b0008d88024c1954000d008021b300f66080482067300294080006103826880c2acc06c00522aef4000200801517001c008046a2c0fc00300800443055e248008080067933983c80360800ffb0035c880484468e8014e0800059080013376a16d03a808002090080948008081453900272c805a047cf80030daba38005408003c703f55080100800119034350809608034bb049ee4801812ccb400261548f8003c03c35000660ce1c400540800e8f0012ec802e08029a7002640801a080f35b000dfc80642077a4008408030710806dc8104080507700d01c815a2c2c8001bc0801369245d7880200800d1f445e688006a4a22c005a1dbd480054080015108001b70106a1001e04bf7c0010d2030c008c,
  0x80b6b10003088016080159b02826c80020800aa900ce4880d20800841a84574802e09fc48000e0800d7921e93c803a08000590360d88030313db800a24743840084abefc400800cda8c0550080e33b0041dc831e0801871001830807e080035f0873cc8012b14050001a01eb84002a0800fef0020f88084050f60005a03533c000a08000b508001252c2309002a08652c00360822507000678800e81fba4001089a96c000608027a70d1a30800808008dd473840808432e16800280800713069588801e080420500068480380e90fc004ea6e9a0005a080277f05681c8016080002f06edc08020049d80002a07495400600800859021304803a728e38007a08194e9001dec803621d288003c01e7600132d4cca406342ba97c0032080c013006e30804808000a3311960810c0800a81bfbe48800c100001d655590803e0800503003a648042088b1d1000110800c,
  0x807a9b00c3b4801254ceb8000e157d3c003408004e103006c8056049f4800040801a8914aba0814406832800501f00e800480801c8d0737a882822b261c002e080377f011628802a0802975000744800c2650740038089548b0000a480460823bd50001208090080009d080022d0aecc100120f477c027023ed7c00ec03d39c00960810c67001dd8803608880d500007c812027316c007811214400642e671c007e080492b000738800e2340dc000a04edc8000629c814001e08008519fa32080360800b11002214806208028db0009108034080016f072468803c56b2f00254080039701eec881c208031030008ec811a080df09000230819207d2cc010608003470afec08030080122900b82080080800d03536ab0800a080c1e1003ad4809007a7b40038a0b7fc0022080e2fd000198802c0800f3107c0f08004080103f0020888002316264001c0296c4001a,
  0x8017b3028f38804471ffe0006c029ab800040808d290039c080440209c800940800fd100b4f0852a1a7d340082080033501f1e880481bc70800323c2efc00060970243000028803a94ffa400360804aed0033a883de0800b5d1ca7e4800207df38001e5f8684000a165348001854d4580024025230000e1f6354000608007c300c0c8804608003b30046ec801e083308f000120802c920668003408008e900456080ccd27b78000e08021b3000a1c800608004cd008360801e52c234009c081dd3700008c801808007bb11296c805a01eb38000410758000f2080513502b87c8058080006d08001370243cd0296080238f025e40800a20727c018022bc5400440802a8307e05c8042080060d00cbe0804c0629b8000e02a70400ae2feab000dedb0b540216021328005416c40000b4080055d005d58800a07299c00e4,
  0xd898880044080485b02d4d080600800f0b010430802a0801993001aa480709ccedc0024080032905394c8006031908002c08100330008f0807e13d8fc02d634f7d80534da65c00084063368006c0800acf036da080300800101023780800a0842c310003848018080144d1a0634803631eab000480800f2505c940801e080001108000a761128d004a02b550001e0805f630002fc8022084b52f000030801a0d78cc000a121d28006e081779500031c805e080009d031770800c080dc9300160880081c9ce8002e0800481006b64806c13e09c001a1a87800022080034708f96480320ae5a85000008801c2347e000ea1b978c01ee08029d505521082400803191001fd08220084ff000381cc040008a072e74000a4cff98000808004810930f88004080103d02b0808042080021d0800371009985005c0800f5b00b06c801c0802a97060b1c803e0abd70000a495954002a,
  0x3a93d8004208050c900040c801c085950f00024c80600248dc012803e414032e087fea1000030811408052270027a8804408059b30006a0801008011f522b900800208014b70031c4801e08035810035c0801207ec04002268e6f8006e0807415018b44803a1a79a8000807cd98003694fcfc000c08001df00ad8c80040813e31000534811008185170000dc80120602a80016081306900012c800e080064d05eb2080820800e09110e5c800e0802e1900134080520956dc00486b3214006c088548d00003c80bc0800d69057824802a080005308045880361dd7f4000a086513d00004880a408006230485e081000a272002420800059064d2c82100330f402da0800f592db47880080804a4100a588805a0800c73001dfc80240851ad300003480580443c401020803df300afc88078080099b022d58800e3144ac0004083c17500005480060888e830000d880440269e00030080018d0127008004,
  0x3c19800080d11c8000a94aa0c0050080067942adec801c37b7bc0024080650b01b9fc808c0266cc001257bb1801ec05d9a0002e024c0c00620800e090c110080100813ba900012080c60c25a40020083241700028c806a080e4d30003c080842f1a0801dc4fb080011408e5a1d000038802e101f940032045f38006408040f900069081a603a41401681f1eb4002e5470c8000c08000df19f140805a0804045032c94803c08045e300c0e48030080107300a05c802408093190006fc80320813b79000178802808b8711000018808a0800251434b8c800208004810170e0805e0800dd511f04c80fc24e49c007829d27c030e368ba00006040fdc00540c058f5000004802e080c2d5002b50801801a460004208a538f00006c800c0810d1b004a4c8008938b6c00be0a23d8003c4da000002408000e5127a588056813bd4008a,
  0xb29bec001608002e709112880360c0aa4001a08006a10426c880120800209025afc809c70fdfc002a2e5ec8000408079b7000300805a3171fc000843069400060801db7012850802a9457dc00301f5b840006490490002408010c901529880340802d4300984080e608030df030ae484e4b88a8c0056080025119e88080220801ddb00a494800608001c900843080801b8890022808008f50ff82081200800bb9ad5b208084080044f01f9288022080244d003f6c803264b1900004080293f0076688038080079d0328d8801c0802abb0a1ac0800206754c004c080144501836c802a1a8d10000808003a100d340807c76c3c80006080017fd08e64801227e1a800920805b2b000d6c801e08001eb52cfb8815c27ee000064673fc802720ba4af7000004808808000b31d541c811608006d3094c5881cc0800407088f8082640803f0b0016c880b038ba08000a08094b500bf048066,
  0x800ed110edd4806602c568003e08009ad03922c8130080221b0007a480780800f53001aac8086083a53100004081b008063eb0004a08010047f40004808025bd06999080200804639004870814808003c70aeea0802439b1180038080037343aca882683800003100000b7352a9000e08025f9002a5c8004080cd51000ccc80480800425023a3c807210bcc0006208006850178dc80060812337002e108066081af8d00008c80040cac14023012844c0240080c029000c1c80520420d8009619815c008c7795f40064082a31d000234810a0801349034928800408002f50245d0800c120558000e1388ec005e080026b223500804808001070684f081c80810d110001e08020080349d004de080a82b2050004608014cb003cb4815c0803551045744800e08cc50001c080003d080007f1eca09003204b8fc00767b5da800fe082f6150009f48046037f20009208222a70003c482e61275f000a808001910d00e0800e,
  0x804a4500d2d88018025ea8006609962400200a2964028c08077ef00e604801e080017f02ec388072080017b05cd84808408007cd0ee50c800208004bd004d78802a089a4b900002c80040246b4003c0805afd00a8e480980800db7012c14800a08000431474e08050408440005a080033d65b7ec80b408276ad00008c80283e68a4000208049970147b080120800aa901381c801603eb8000120802cb3003084801e080064703d0e081260801fe70162cc80260800d130011488028080552b00c0d880a2c1731c0044040ab4001c4e771c01d0080955d002c4481e4083226d00024c828408f8b5700001c82a46a8bac00060805455001050800e18223c0006080557900186880b410000491092e080100808fab000b40802a080115f001e0c80964200c00044080143b02ad2880ae66deac0058045cb40008080004f0706ac80660a4d1c9000010801c080137b3902888030110ce8000e0fdb44001c,
  0x800c07108e60804209776c0148bfd5f40050233e64004ed07ff00018080015b0c4c60807698b344016a154d600030151a000034027f4800060800c5f0806c48018083af0d000054809608002ef01fad0803008cfacd0000308074080b2490006288118cde6d8046a026a74001602b0980026080c7630005bc80660802f75001ae0812a08008ef32e0448180080629500071480ba0800b1175733880384ba6a8003ac064a400209cd7d4004208008271977b080120fc4ac000a08007e10220c88006022674009612edc00014080458f000e0880067cb42400cc0814f40006080006b047a6880480869fdd000038800c673b4000460800359007f5c801e080022315c198800e080603700e0fc805208314b300007880720e0c9405120801d9f001e70801008d8d0002008001f70075d0800c080011505e288811408007f7002e30804807eb800004,
  0x8045e3003ee0800c0299c80016080280301cd4c8014083972d00007c801c06e94c004a082140f000f888054062540000c08471290000c8819e0286fc00760800329165d8082c40800665023a788018080006d0800469056269001808007cd002598802c08027af005cc0801008009850236a080480808ba9000c308026080017506228481ea53eef003d8089c40003801d890003601a1f4007e6222b8000c89c51000280802f41000780802001a0c000420805b870058c4801ea5478000100802e2d00c66080380730f00018080061701cf408076a6b9b4002608002090088b88054bca5e001da080063d011374808408052c9000c448018297a3c0076084af570000d8805a091a5330000248044080419300058c8058021144000c6e913c00786c18e4003c0ce4b40002080b8930029f88028080285d004278801e0802ec1000dbc81d408bea9900003c805a08002934ad5d08008,
  0x8000d312e094802608025b1018a3080460d6494036808006ad8b5d1c823808073ab00ab24803e0800a6f01b3288028087645f000078800c044be0003008002f908005150119410008166d500072080170900fc5c802e7a3790005a06de2400240d92cc005011ab44008896030c000208004cd02744080f079d0e0028608025ab00a94480e608001a300dca8801e01fc9400ac068d6c0008080417b003bcc8018031c1c0016080081502f89880380800c11008f48803407545000307ef450002c7bb0c8001006295800440801625014f308096080cf4d001bac80e22323200038080040f00979080d0084aa6b0003f0845c0626b8001818e5c8001a0800059080015d11ca5d002408057ef001234802a08091450001a8804e0805617002abc828c05a75c016a191e9000122995fc006401d2d400d469883c00460800a8b252090805a022764000e,
  0x37380003c080bedb00079880320801efd001bec80466222d80002020dbc00280416ac002cd23e8c0004080040900e97c8032081018900080080a208134d7000a24800638da1000180800287080045500ae8100400800025080006588aa0100140200c800040800047929f10807401f528005408100610001c0800ab20ac4000608009491f3b60803c08075b50018a880d8080389900eb0880ec192b20001c12943800ce080895100fc14816209a7d801bc1d563004ce26f744001008000c708000f12c8d1d406808012370a7c1480164d5338006008003050bf65880860f8104001014df840018080015d080032b04551d007e08016752565c080840800acf0015488042080083302b29c800c12d4dc006c08001a308004ff00a135003e08009850d428880165cdbdc004417ffd4004608004b1020c88805c08021a105fed0819608318b50000cc800208000e308003a9039261003c053a98003408000830599408012,
  0x8001d30184ac800a0802881002aa8802a08002f91d90dc8002080008901ccc0c040080229100084080a23b903400960805297003b10800e36682400280244ec00800812ab7000284804207a860000a0800e9518651c811c08005db039994811a04406005e0080f697000420818814cb700018080004306b3e0806c0800e1d03f44880480801d87008128802e080848b011cc480022d72c8000a08009d9259f74802a08001cd07b4b0800e7bb294001808068d701294c80160d9548000608005c9008f34804e08018f5018390800609a62c004258db80000c08001012df9a8802a080036d0191348044dcc0ac00609a04ec00c4080048b33de3c802c2233c400dc34806c00243fdfec00320fb2a80004080014b00cd8080500800f25048ca08096081666900049480e208004eb0038d080300935c3500003085060d0a440078082869700011c80cc08004fd17731c80160802ce308565080a8,
  0x8549470000c0800c080061f014028804823eba8005cdb54e001d40810a750004588078080bb3d0037a88010080003d08000c504c699000c0c657000480811aa1000a80803c08050830004c8803008001d32eadd8804e08003770255cc80060801a2d13230080722e7454003c59d36c0018092d54002008019b5000b248060083282700060481d40803ffd0082fc806a0952c8000e43019c0034057ef4005a0210c0006e080045d00977cc12c024c5c0016080028764ce6080421270d4001e08004b108004d500a4a100840822f870000788018aabc380012080325d02364c800802056c001c0800119080052f00ec1d00382da55c045070348c026e080002b060db0800272b444006a023238000e080076d010cc4804c0823add00014480420a6b00003675426c00d8080e45500351c8032080184d00148080fa08520f100032480320304b800180800b9313641880603bb2380006,
  0x7fb2f0004e09145c00040d89540006046c20001a10847c001808030bf01ff1c805a0802f57000aa88174080001f106c60824408000c106808882120205940346085a4fd000138801a080062f5dd0e48064cc6bdc005452a49c002a0801597000ff08020080f17b0001f0803c945748004804a5e8001c08026c9047790809c081c0490000a8803c06df80002c0801ec700e918801c08140090002d0803c656aa8005c080226300ed4080d010000a7368ee0803c05d8b80050074e780036080022302f61480301172240094080862100155480128d32100002140bcc00300c74e4007008000fb2e93d481ac081381f0000bc846e037058015c09a240001c0800dd300ee088032080902500455c800c587a640034156aec006cac96bc00480802af100fccc800801d09c002208246b50000d880080a70f19000008801c0800607058f208030,
  0x8008db03c60c800e0800557567f50801008024bb0536708054080049d70c8d880320800a8b03ff7c80180800a992ad9b481360210d8053c08001f73d66f0811a080020b08004a300f7ad001008fe0c300003c806c7d3d6c006678d81800500800b11004da8800a4f21bc00d409b36c002425a1f40004080062f005cf4803802432c00103dd7240024136a64003008004c7136efc805a933600000e0733240028534834000c08001f308006a300a9a5000e082e253000b60803626fa1400840815e9900028c835808008e101a964815823c87c022c0805dfd01be7c82a84ef944006c08000a7080012543528d000c08209ff000b5480046043ec005008029a702d224801008000e595accc803014eee4001a0800035047fd8800610048c003c08058f900f014806c083574300007480400267240048080056503d1f4804a08040f9050f488004080575f010530801e0809e33002cac804e0804d05000e888014,
  0x3a8d240354059404003009bcf6b000014804608020ab0033908026c301fc004c087797700006c80421cfae800360806253000fcc802c84f6ec000a08003fd079470801402ab08002e3bdda4001208000b5080017f0160c9009c0800241049dd080064f659c0018030dec001e06dde80002b21c2c00727cd93000544e8438002aa74554004e1190d80066573c1c000a0804327002aa880ea08000a702daa481ee7d1d280220080007f08003770935b9000c08122b30010b080300807d59000570802619850c0058c17ed40018b4aaf4000208001cf3b9ce080b20800b510b36ac8062080015b1715d883160804e8500b784803608002512cf16080307527000038147d70000c2480d80040080f8ef003768803c368e8000261bab4400100801bf70a4bd4803c69a7dc000e0801ac9005a80801011f2e000b408012af0072488006,
  0x1c562400020804cf10108b8803c7725d0002808000975ffca080122c8fbc003035619c0014ac2134002822e5dc000e080035f005828801e02087c006c080002908001bb1695a5001c081193f0003b480740818f6b0006bc81140dbefc001e08072e3011170805808002230c5700808c14e5080028203838007e02b68c038002137c047208006bb9db0a880b0194cf800360af90c00284e597c00060800419029a30800e2dba1c00b4d21b04004818383c00161b5430003e2e7044000a082b5910000c0800e09f0f4004808005c9260e94802808759d900003c80320800641960be08040080083f03ae608036080065b00aca4802abaa860004808001df00a950803008003d10a8570801808003976e88008032080864d00111480220800e1d2b55288060062508001808089b9000648802a08105050010a48050045fc4008a082ebd70004a0858e,
  0x8485b8010697be7c017c32431c005863af8c0024198e34004a0887c80054080169701a780803a08191dd00111c830e0ef3b000060806cb300022482f87f88dc001408005fb098654805408019510029bc807808080e10010248006028628002408022b70155608004080016f00b9b880420fc75c004a11f540001e0800fa700115c802814d99c004808016e1017ebc804e092982900001880860806e930097dc80067fbfb00016103e8400a8043704003227d33000820258e4004808019a305fd8480180583ec00140808e910014a4802404039400640800119706fd480080430240016080080f019b1880020875ec90000448066080005902a44880760871227000144806008008590267e481320800f53002c5883e408007092246108080083111b0003b084aa08181030020fc800a0819945000858803203fa6c001239ddc000040800425018e288006,
  0x1000017080008b83b74d015226415800427f138400a00800283398a0c808c082342b00091c801c08041930026dc80445483b400f426ccf4025e045ee80138080683f005568801a080cf370001b48024029c14001c3380f400500bbd2c0006048608000608076330005ec803a080183b20da38805021a378029e080438d01a10c82d6080b7cb000360800c080008925e978800808035990029f8804008001b701c4b88062323b9c0004083dda50001148008081de4b0001e4801608012df02aed0800e08b3cd700004c8052080025900f870804e08017b300615c808c08e39c00f60800851002e3080400804a7d02dc90800208055670178cc82fa01a55800460800265006834809e3809f000047c6c6800420801f5100ec04807a01d5d0002408004a301a438800c080687100073080be0816d3f000ce480ae08004c12a6ca880b008025e10050788016080047f00824480420b1588002a0801633002cc4809e,
  0x8009f5004c68800808028bd0121e880f45b99500060122790070e0acb240030251d6c00660801df5005448802408000a7037140801e04482c000808001c106a19c805a08003b97bcd40807e08008f53b4a5480123b9f60003c08015490052e8803a0804a390007bc800e0827d4b00006880109223680008080024b0213f880a003bbf8000e36f08c002415fac4002405760400460800cb94f4a9080123dcb84003e30c1d00078080127129f32083be0506dc00b60800449004468803c698680006023fb4000dc01e258003e0801a2f000e84825e07813000fc0803f0d0098a8808e08006f10072e4801e08017091e4f80802a08011270e783480500811a4f00319480104560b4001408005cb0581248076111a3800180805639027a6880120803079000744801208001bb080048b0177610014080a27d0060f8817e080eab300515480a20a6818009c0806db10042c08192,
  0x80097100263480440a72f4028003bcac00245ba0ac00380800c0b0162ec801808020510016548012080060d52c928801c10b030001408162d10005c880120bd2a4b000004801008004d500849c803c0808c47009054803608002b30061208018080094d0051f080060bbeb400180800cf123b76480625257100528479aa00052588a8c00204d7c340042026138001c10000178cb98080a40825c2d00008880ba0803f5f037b148088080025f02e74c80080810b9b0028e480061e20180022165e34001a609860009cb4c8d8003a08021b51029b48084042474002408011d102cf4c803608045e300496880ea080d235000bac806608001cf7168f88002a6576c001608052c3010788804a2d7694003608005cf008b58800a0800eef00267c802417652c002427069c006ed61858008208037a3035b5c80180807115000d8c8086080fd990019e880940800ac101c200803c,
  0x8016ed0065c08034222dc8005001b6f80006b4d174000c080a1c0006080023300b30880181eb2880064080296900057080480800593060f0080180e57d0003c01d5f8006605a74400ae5bb6f0000e08043af020cbc802e080db11007b18808c0801da700422080280801ef700207080b4081f769000a9884f40801fb501430080b201aacc028e04758000c627f66c0014080439300c94c800a082504f0000d88014217d30000c041408001008010b1001c98801408002a50075d080b209975c0014249e2c00280804f6300e9dc801a0801727004be08010c08a00003095b0e0000e33242c0016054528006e6da1ec0012aad8980042080014b0aafec80ba0801f7507fae0809008122ab00304080040ebcc800440327d0005a4ab9c401da0800089023e48828608004bd0655a480b60833025000170814a080f0a3000c4c81c0,
  0xba6c90004e0807aa5001f8c801208010c1339870801408295010002a8800a023ab4003e08c95cb000068800a080015d0252e480146591c4000608003f14cb5b08010080022d00bbb0801a08070630174bc80161e2910006e0837d4500011c8010086f2210000e48020084f2670002448022080022325a9d0804214724c003637c5c00074080061f141388800a08016c303357c81f408d16c03880552b402060801231056840806c0cd34800120802f050014e480420245c00018ab50f00052083004003608001bb3dfb00801e25b24c000801a344003a0747c0000c036168017008003550eda5880b4080034700b36080660800f2513e6ac801008001a50170dc801802b62c00660805c77004458803c08007bb01b7808014080008b08000ad09eb49007c0801391019c20843a01d9fc046008072110058d4800c097febb00000c802406bf6400480803cdd0167c4803608000e3080015d0b9b510008,
  0x800337046ec4801208030a907bc1080700881b350000f080180a24200042085f4cb00003c814a06ee38005408021e903a9e0815e04ec740096080016f00b7f88256777abc004e0801d95016e90804808010210562e080a203e5d40026026b7000240a8bc65000008801e080327b0012bc804604488000242b05d8026c080060d20dda0805a0803469002b9c81d251e3e80044081fc1f000080800c080013d226ac8800a0389640026143ee8002809c258003e080232901633c81b608080030004308054080d117000ae880300801c1900cd28805e0803eb90037bc805a080160f0036a8806e080df130003f48010080079f11ad14801e08000290da5208014036ad80040022758002614b0fc003408524ad000084803c21aac40024080042d029004809008000d3b4818481ca09587001c008014d501ce308110550330045c080773500024880460800e35006a8c80141ca954006a,
  0x84018f0000bc81e008001a3157394806a06b370016a080378d002a94807c087cb400260804ad5010d98802e080050b004944810a0804aed0004588022028fa4002a08002ef017bb080023ae40c000c08668bd00005c801e0829f71000148806a08000e503de3c80084968dc00823ac2f0005008025ab0f07f080dc02b608012e08002ab019a1481420904a31000018807408068e100aa308010080044510533081160be7840264c94e2c00f60801a21195d70804608005a74d259c809608000b506583880840800029093db0805a08005e7080067f0031d5001a0805419007bc881540804465002ca08006020c640006080f25f000258805a08004a316ad3c800e06a1c800360800f43014bc48016047220012c2c7a680026042d54002208044bf00b4d88026153c7c0058080091d0030cc80860800d03001190806a1fe3e4015e0801a03005920806a08005db04aea4818e1023b0001608007130f333c8038,
  0x2c0a800f6080002b08002e711672d013208011ef0ae4b8813608002f515ab9c818e038f20007607443c00480800dfd00b76c801a6b1d10004806fd60003a736854002a06a518004408016f70b78f0841208198710000b480269742a000280800cb301029080140802ab90042e8800a0801025002c94807e052ab800120801ac900e0dc8012080268300bc70803e03a12c00100801e0100cec480680802065000e3c80880816f1b000d2c81a008009f5007acc827a031da000de144c540048080191527318c80441bcbb400720801b5900b0a8802408050470038e08018080046318c8f080820807c69017cf4803c0f4aac001a0800419a0d48081240801a2d0ad208826a08000b501b24c8002080289f001de0800ac1a22c00480800c9500330c80260800557003dd0808a081b1c30013c4806c03b7940060b4e0bc0046034c08000e08052c7003f4480340802eeb00b9648126080015d00ab488152,
  0xa3aea4006208020270f53a8804208041210013dc801654f0d800d2080025f0060cc80c60801a1711f808822a08039950585dc800603f1a800421eca0c0012080020900c970801c416298006e08001eb00d804809008014a1001544854a01f7580066080003d080025704142500320802b4f011d2880400655c8001208018ad00572480a808001f30a98e48008080128f379e4c80360800407068798803402f640009c0800283080031d029a190002860d14001e51f6880052081801300060c80c608352f900004880aa0994ac002428757c000c23f834005a2c8850007c080258100109880320800101041164807e303e78006601a33c001c60615c0080080534700b7148054503dc400ac1d6c7c02180a0c6c01300836c4005a35d4b00044050a080024077b4000520800d3f0023648036180000db716b08018080067900330080328069bc0072,
  0x8067df000c288036042cf4000a047ef800122a420c004a0d7710002208030cb00b844801408002dd0800493007f0d00b859ef8c00260800101080018d01d2190076c525b4001a25277800b20250740864cec64c0198080050302d33c80180abffc002a08005d5059dd8800615d3bc000c323a24000208001a3341080801202e5c400425f6258001808003fd0071c880487ebcf8004e0c5e771000004803a0801843001068802c0da330001c0800d1300370880260804fb7011bac802807ff44001e082892d0001e0809006f4800074084bddb0002a8803c080043f0b8f60802a080293f0bcc6c801008010212b4a0c80d4080f7eb00071c80d608066970004c880f870ef88011e0801475001aac84b0100001d8b0d34800e095ecb1000010801e12e46400308814a40046080428500bfb8806c08232e7000db0800c044fe8002c1e6bc000780842efb000070800a,
  0x81f5cd0000e880100ccee8006c7acd60001a08111bf0001dc800a274c3801b2080e36300046480d8019f94002808002dd0276fc80500342d4005e046f9800380800d0f02310882a60800de5045ebc80280591fc00620800313c6ef0880e4038fc000700800223078960801eda523c001201da00000c0800c11001608800c08000c7035c108060087779100015080c051f81001560800cf700e7e480c879757c006c0abbbc007c064b6c001a039df0009a080006d04fa348032022cd800180800f2901d42881900801b4f13678882700800c8976d8c880020afd9c00220960c0000e080986b00129480280802bbd0016148074042a4c00fa09fe58010e080014b00af2c8216080082700909080bc08011e7001dd8806c59eba000660806a8d00e68c803408003591bc1ec800808042070033f480040800f07002cac800e0800083117868806a08036d1021864800e,
  0x803edb001310801608042050053dc80260803703000de8804033ac08002c0800305026b0080181d0930035e038afc00e608004a9005288802801fff800300547c8000cd9ea80009637914c01d003ba8c008419c4a4001c1b55a4004809a8e400da059390003c021298002234b9cc0006038b680002279f3400720801549006080803608004c70053bc800a6ea90000020c85640016080a6df0001b0806632b3a4013e168a3803e6080195100b73480180208c4001888364c0022080f0d900037880141d17f00010082a665000210801a080392501cc5480cc08059e90217c480040800265080056500942d00ce07bd6000f6457d8c01325dccd002640800509a11928802e0496140032080cb290016b8801026b75800180b4288002a37d7b400180b1a5c0012afef90005c,
  0x802ee70026a0801408013bb001d78801008003b91015f8803c08010a33c45608026080229d0046c4802e413ad8000661edec000e080023b0692b0801e08048010003c480040805ca700081c801a080092503d20880040800167080050b00e9d100546d978800380816a950002c880161f485c000808035a100336480dc080bb6900393c802a0835eeb0000f0800808006ad0098208064080e8a5000198802c0801625002840800608495d30001b48034456e4c005044429c01ec590ee40028080585b007eb480d4080008b02324c81c2080349d009a188018030568007c080259701cb90832006037001980801c4b14adc08058080016101e8d08002080023bc2ab3c800404b00c004e08020e3059ec880060c59ac001e02406000900802a6b004200801a08005ab015d3c80640e2164001808004090d43f480120845a670002d080127fa96400b40801039501e94806e6bd1e80088081b5e7001968804a080059300b4c4802a,
  0x80e56d006aa4802a0257d0002a08002690629f4805008064a30002fc802e795ae000c60951fc010a13b940004608089cf000d2c801244e4d0000c080033702cec880262f4bec00063fbd2000064aede40040080d8d7001884803609e017f000018800c080017506f99080180800287007920801a08005990800649004c85001e09212d900001085320d101c000e0989f0002808004c71e4c2080480807991000a50822408147b300114881806d356800a80801387080cc8803c0800b57001900803a081b10f0002048054080078b00980480140813c6900019c8042126658005251a11c00080800f6700247480400800f47003384800201a60000461cf1dc000e08018f5003d8880100801021064518800602e914001e080059f324e7080a20a3cd40006040b60004809f8d0003c080472f009fd8800e15df6400f6084fb43000050823802eb6007dc08044d700bf188004,
  0x2c9d6c002008029830028dc80f40420fc01221765e800d2035324003c539374019e49bc700048201020002808031910004b080ea0a0bc3900000c803008003471a12ac80120800755001e78808a0800e1d046d0480360216a8008a02e7ac00780800e9500e6dc809608000d303c7f883860c5c73d000004802408001a500a81c808884f2dc001208024c5002a00806008007b5023ac080201699000016066fcc005a6230a000508bcd80002ea1f1fc002c0836a55000044811a080b1bf0086a881aa0337fc00764dfbf8000229da2400460a1478004a0464d4001c0694bc00fc0abe1c000608016150047b880480802303136188800c16af10001e0a0af7900000c8024080041b8a681c800c08003fb00582c802009d3840046036ac8004a3c65b402220271d004c808003cb02398080fc08001f3a689e88082,
  0x800aa90b50448036080128f000e40802a3f906c003c0805deb000834800208005cf00373080100803b1102133080140af168b000008800447d9600006080cff10019748038080a9310016548028080043f0035c480b4084c8070003e4809e080194508e9d08166285b04006291de60004c08007512af5e8810e2167140042080008b08001f70cd8490110080a05b000bd88046080d4b1007614803008050ef000654802c08035ef0015bc805a08004fd00ba70807c080012507cc38809c0801f9d090a20800e0856cf500010c805a098e76d000010806402329800140804e1903682081c60810cff0008f4809208014cb02d2f0802208954a9000084805c30353c000a0802051004320805a08021dd004104804e0801c4f01cd7080440800bf50039088064080044300e10080540d4208001808008e102daf88392081a1650000d4812004004c002808008dd4e0444800cba8fac005608001b10d5cb0801608001a5245bbc809e6e2a780004021cc00006,
  0x254c0001e150bd4001c080a0fd00099c804e08b5300066290f7c00b40806cb300db2480cc080045d04bc0c806e1b4bb8003055a1380010080008b4473a8802c08000a7080044307dcf100700803daf010530802608012df0010ac80660802239005e488010080023b0798d88018080044500ed78806208004550079fc806a730950005a08011c300672c808c03a01c0144080586f007e1c82e60802dc7010a7080180801d530ce700803204fff4005a080fe95000278802e08004bd006024824e981b5001f208240d70000f480580800035126ccc80020aafd8001c08003d10823208054080008b19d6288054081224d0005d080020806c5f001edc8030080602f004a54800408023ef09aa64808a08003e500429080120989e5f00000c80020802aeb03b1c8801808002f503b608805808001af02d64880960f276c001a021e38003c03ebd0001617d50400c80801c8d00529480ea02dca00298083aba70006308042,
  0x9737eb000020801c029658000e0f0c64005e5cfd9000600802fdb0016b08018243ae0002a089c4c00260800071080042505fe410046080183b00e79c802008003f524f43c805e080012507c398c0420fdee4000e05e508004619f1ac00301bcc9c00240807f7900219c80720800713c81d808042046e6c01b20808891000698802e03a4dc00c00800cbb0069b48012c0697800b6042e3c000c085160b00007c808e08032d10005e8806c0800c6d0355e0806c08035dd00a48883425f6a9c018e038c180006080af4f002bc4800402369401160800dd5020558802a080f77900047c80300804c4b00125c80520800d8d0018308024123ac80014080095f01f8208168080176305b690807008043f9014190803e0801aa70012f480ac01afac001406691c0010144984001815414c01a008037f300053c834cdd7864004202abe8015e080036d0ca8648066,
  0x8a3baf0000c080140291b8000608075fb0034e480460800035159f00c02008011a700e8c0800c081e76d0019b880d2080d1d5000224809a5942100078080358103696080180803d1f032e50800286c5fc0040080077900e3048056296980007e1800013c96044805e29485805b408010f302e520801008040b704efc0801e08011d70327e4800208002092fae00820e2ad64400de080033d3324a880320803d7900832c80840a8d840016080019100a290806e0b9344016c9ca5b4001a1e52b800240801ce1000e608034080061103d5a8800c081b74b0007208026b0a6140034030204001208003050122b8806237df84003c0800713003fd480360d3de0004269f44c002a0a2e98047a0801f9d00082482be22d4b80004080dfb50060308032080006108803480100804451043404800c081daa30018b4803c2134bc005a08100490001c88062080aa57000c1c80d60802359003be880bc,
  0x2f5c0002e0801d7b0556748072397800002609167c003c08041f90037b4808204288800261ab71400540809a1b00232c80a0080031300b9948066080214f008808803c0ee2c000ce072b1400122e2d00009010002e700baa086d8080201d01bd10804607776c000608202c3000258804e0497340006aff530000602b854002c04f3cc00283d2dec00320ad305b0000088030086536b00009880240ed9b00054080158f067988803a0800c5f030da4800c080616f002484801a0804b850005f8800a0821085000edc800c08002772bea44c0780913e9300003c80fc40959c01be173ee8001072e6e800421097940152080438b017f508060080243d0ebc90805e05c5ec02b40802513003a0c808a08008f900209880520806983000a8c812c080b4670005dc800830691c002e507b100018080422f0025208048080127d02b110808c01aba8007c,
  0x818a430001c880240800223b4a41080843125580008080036d0516f88096087b337000104800a08000650e2d88800208026ef006c2c802e080085d08bc0880d21650b401145b9a1c05a0ce835c0036b811000002080004f02d2bc80280800f47002db480140c0db4000a08008cb41fcd0809e04db64000c0802a25000dac80049767f400bc08f83d5000044806608036e30060b080040857f5f0002e8811008004ff00f898804e08092d500039480160800083080014b094f21000e080127d0357c48082080045510a4c080320881caf0000d480240800641003584805a0817dc10000a0801c0803e11032e98800e02863400120d7ac8001c0d7d30001e08003351175dc80aa080021d02c6e08024080266900239882ca10e28403f439d884002a080035f04ffc880aa73877c0010025b54000e082090f000fb8806a0de144000c08029d50227f48078112d1c0044255d0400d808086d70004ac8012,
  0x800bc30311c08006360d7c003c080abfd005dec809c082556d000fac80b80817a01001d348230744454045c080024b015b3c802e1f3920006e56462c00220bcb80024e0829fab000094802801b9b400080805ed9003a9c802e4d6268001e08021d7000b4c800e08015bb1f3310802801b780001e02cb44002408145210004bc8006080101f100cb080aa080002f08000df78d88d005808004c703a7048032020858001c2467b0002608da940070070b0c00545d1df400500800bb7001534802e04b78000a8082f92d000150812208683770001ac83d008002c50114e48036192660003e08015f700404c803c080028702b3cc80c608150e900016080ba07762400f60804e9500f500808a080836900fc2c8084091ec40094086ec7d000144800c1536b400da3d657000d28b4c9c00100828ec700009c8012081412f0002e8802449be400002080014b12181c8022,
  0x80417b00449c80fc0811de50007cc8088058df4000c08032ad001a94800c0800a31001d7c80060800209037cf8801808004093e43a8802c0800551123160802802c0d0001e0800e1700ccb48060086f6890000fc801e1d6628006218f974001008602db0001d480482cba6400321bdb40002225859400547a76fc000cda4bac00500800b15024784800a2acee8003c0805dc7002df083560807e73000d3c821a08001bb287010835a08000b5018f248012080341b0053588002528244000c08a4bc700001c8034081714f0013d48092058b100072080427d00c3a4809a0813c0f000828800c080263f050a008002080016100e954800c0807ba100020c80285613e400123ef070003208000f108005fb014cb500100805e1b012504805a2b132800b008001bb3e53d8800610f6940030031fac000c08839e90000dc810c08034690086ac80981a0fcc003a0802047133428801a7498b40012,
  0x268bb400aa080bfad0018f8802a0eeea4003a08000c50159908008080011b07a62080707cb6c00032d72c3c00128cb978000408001b10331b0807208edf400a408123bf00013c8016080088343a56880964c1fdc00a408722c30000ac817e080b03f0092b8814408004fd01b720830054b160006e08016d9000b0c801215cf20006c080094f008068805a2f3a94004608018b91ed2d8807808a2e80150080067f940f08801e08256e1000cfc801207a8f800440809ef9000cd0800c06da48009c03338000100fd920001a04fb140078117d6c002a377c98002408001fd4aa2208016bee54c000208088a5001550802a0cba74001008024bb023d84804426d26c000402085c009e08199370001908594080c455000688804208273af00070c8058080085d043c5c8042081c5c7000210805a08134510005f48002080003d0788488084162b9000d2,
  0x948f3f000024801a08070190029c080060c3af1d000004803a08018770435c08020322780001808607eb0000d081442445b80196668cf402040800125027954801e94a5f8003c0cf060000808002a110baf0802a4c26140036080472f03f8b08006080bc450002ec801007f5e40014080004907419481622cd1a800880d045801a603fba4016e0800f4303934080600800f670a49008006082bc750000648048080311900d27c80280d2bdc003208011690067f080640802c8100ece880420c2544008c098ee40018080422f001214803c0cabbeb00000482ecc3fdd4002c11d55c00220209d000242c2c08004208078dd001554804a080151f1441d0802408017330023c8803a08028f7010584805a06e8e000cc080843b0001f8800608019ed00252c80740805003000694809608024dd0023688148080155f0033a880081d1938012a081162900035481fa271c40003a,
  0x846b0700030c828201b43801f208042910010a480500800dcd2d2e048004a9443c000e081b991001f60805a0801d89001dcc80460810ec5001e60810e089841100006c804208000e50d92c0800e0803b2d012d6c802a08011d73e03508036080071f02f09c80580800aab003bac801a08032d102d880807c08000c508001751e46f9003808010030010d8805a03a8c400460aa508001a0800f0d059e7c8040080112705e04480f008005db90a8848020081209b0015a4801e027f3804bc080094900a25080d053b650003e080362305975c807608005ab0af938828408008690093408058a27530005a08240400380482a400060800a6303b3608010080010d077c40802c10000c5538538800a0858009000174803684c9a8000203424c000c080dda1000b7480240801f390023bc801008011c30022d480381291840004b8c344004e0390f0003e0802c87000784802e0800427ae12a880fc08003f501b90083c601be940180,
  0x7dda8004e0a4ed400800801a3f0b0c8c80420800a9f014dc880302ea7c8009c08028bb01cc60801608000ad024504800c1cec5400060dae50002a03177c002a5093b8004406946000180800a1300337080100802a9d042450800208009fd00200c8046032340003008016e1004ce082d82d7b50019c0803f7d01e528803e080e4310040fc8042c7992800280803367020628800e0823bab00068c80160560a00024026598008c02878000aedafb34020e08000a3017fe88048080028da13f58800c0800c31001ce0802608003a90dfec480705d7bfc00c83a3ec4003c09d00c003a0467e8001294094400121f4a30001e3a2684002a0805e07009ba08050082bb55000140804052e240003c198d9800e6838534007e0800265059d8081ea0d36bc002c221b64004008005e7014d2480142a5efc0070,
  0x803d3f0329dc80060d2a9800240827d00050a095b000220271d400620800a67a0b90880a20804fbb01cb4480363bd5780054c6c6b0004c080006503361880ae08185e9000fcc819a080004308000a708c039014208002572f3fac8096100a5804e60ffccc006e0952915000010802a0802f830032148036810eb0006c087e0b5000178803408003350062d08014056588001e088638700001c801c6dbf0c0020bc281c003a08004cf042a8080082c2270003008037d5005cb08046080778100033c802401bdec005a1c63c80042080c893003c3c80962ca768002c08001df028e8080280dadf00080043910000a5ff97c0012025f0800686f1168012c08001c1080029505fb7100940800ed102428881b8195d1802b0081c62100034883ae01a76c0026080050309bb908046358194001e29ba5800081c3a08001e0272440022,
  0x6411c0003c08043ed001bd880300619f800620312a4001c03f4d400745122e4023808029c3003834831e08000e90ed6488002080107b002984802e08040a900547880fc0804357000f00802a086a84013808b1e99000084803c08091c9000234800832efe4008a0804e17026660801807d110002201a01c0002154f2800181055480036a2ec14005208028c1000708808408f51bb00006080de08029830de69c8008080036d009f1c80240801645028d9c80064a2ac0002e08004a30049d4800c083b84b0000e48008081e67d0004c48004080a0f10001bc80560f4fd800c60f0eb40462080b5d50005c881ec0d676001f010578000861005dc0046781488001408006b9006440804608002e72621ac807a44074000d8082fa110001908004080127d001a88801e0858643000084801808000590d932c801a41c3480010021d6800020747f40010,
  0x8002930ea270804e0b345400480474e4000608003c70098588020034f48001c080032b01fe00802601ad64002205d5d00012081ae6700012c804e0801069020070800608005c92676e480600800c2f07119c811c0d73bc0036094040045008055790230e0802a0800d8d0012ec803a080113901a95880120801bd700828c803c08012790f0e4c805a08c6221000078802a0802b6d000dec801a651e000046044064005008024bb00280c805e7846f800080b2e580004080001f0800065114001002408000f1013308809007a868001a080015d06025c800a09579000c82941400030087ab0f00002080360800577cc4cc4808e080c18b0004f8801808017271d9838802a0802429047f04801803234c0012991e00000c1077180042080a74d003f0c802a0512d0003008000290cdf50803c0803e2902500880140800815002cb0801c024bb80084080039709975080f003b5b00018,
  0x800eed001bb480740800ab50583e48022977cd0005c080009d08005950293d9001c0801f990b8a408014bb5598000a0b9c04005c05549c0096080038fbb9ea0807c4560180038082743d0001188046020ea40156080002508001f30dbf01021c0804db100199880600805c2900a188801408009d9004be0800604e0c40042080006b0800649054971000c98f908006a081524700192c80d4211114030c08fc6df00001481d8043b6c000809cb6c00460802e1f008688801e0800bfb04ddb4800208005cb002758813c080f94f000120802003bf60002a0bad17d000004807e080023307d2f0802e0800b65007f14800604a9e800cc2d9450001a099ee400a20800bb701bf3882b008000b30af578804408011a12f06f0803664efa40078afe42400fa08006ad008220801e0a5ffc003008032d1000474809e0289e80036081a0ad000574819808013eb009cf482e6080083300222080f20800f59646e348046,
  0x80019103d268804e08be5d3000014830a03d2d800501f5e18004267376c00120816a090001c08012505a1400228b267800ea08011a516ad0c80f2080092302e22080540800c6d01d3488046ab546c0026988ba0000a080249b005a84802a02fd18000808068c50131688048041dc8002208841c008c0cb6c8f000004804c080191b255aec809e0216680034084f80b000180808014498001fe0dc9e4005208036bb0455a080500673c000580801433014c708060080a349000e70805608003d10165f480120800329071800807e072a9400ac041fdc002a100001394ce7880240230d000c2082640500061c805808a1d0d00003c8032080045d1a6f08803602cec4006a0800c25009498802605796403b203a0f8000604106401a6080067900ff70800a0ffabc01be0803191011ce08090080497301d98081360800a990687b48024080a2230092dc8078,
  0x80011b01b7b0807a08004070045348042621478015a0c6dbc00081247a4001608019972119c880360c2e140098cbcb54001e0800f4d2d181080180805c3901f5a0800654246400340fb67c006e0801a2f00463080a008002d7196c50823001f490000a1ddb0400c685f2f0000208379d50003748006c27740002a0823bcf00049c80c008057a100e74c808808008ef001a1c8060080004f0313d480260ea59001181b88e0001208014e3002f9480480e420400b424b91c031e0ae85800801cbc98001611bc140020080011b00f74c800c08003710bd3ec80120789a0002808147bf00015080201b5270005444b31800600344a804d8080046319ee88800808003fb0860a8804c08003590049b08048080022d01b6c0800205876c0046080002b080004f78a1d100600800e1d011730800c0813e9b000168805a398dfc004408001070bc21c8072,
  0x81958500073080e40922219000038801e1799b40088080195b034b548008313c34008208017e900fbe8803c08000ad01d4908060091b30000208000590aa974800a33d128005a080049d08316c8036025c68004282b414008408007eb002304801a12ed8800726adc3c000a080010d08904080320800b5100860c80660805c1d0008f0805e02b914003c080079d00d2e480320523a8004207388c00120801f75001eb080702912d0000608096fd00aa648020080649f01368480d208003772ba78081d803eaf00006080005909b0dc80480801c13003954803008affc005c0802beb003dc4831c082112d000084810838369400660f8e68003607674c0054080017b08001f307347d005c02320c001c08010c100411c8012080002908000a7102661004409d8499000008805a0802441000844801e04299800a051b2c800360800239021edc80da42da3800840800557009d008058,
  0x8b543400120800e4b256b80802201a0c4006c0803865006144804a0914f000a0080003d080016f0ebc51002408006cd00e44880440816a510007408010080f7090055e0803808002d70403d0804022e63000600fd2f00084080011b080040702de29006c080027741cdf081d0080ac270023b081fc0644b80344724f3000280801d95004c20800e0675a4000a081cec70006f0803c0a3c68005a0fe1e4000604e49800060887bb10000e48036080046361a040805608002f5066ebc8054084cd0300022c800a30c28800fc040ce0002a8abb4400420803d850293e8804a08010b100a4d4804205233000185d754000120808923000a3c801208961e100003880600826fc30009088030080f180010a324980086b154dc001e0e5490001e4b290c003402dc0c000608007bb1b9cc0800c5109a80042080005920712c803e683cd800180800b9900974886b4,
  0x20de0001c02e788001e0803ad506b2bc807403a7740088545f1c000e573a480034411810004e08058970007a4805008016f710d044801e106ce8000c0e4b6000489271f0008808042730005408212080091d5cac2c838e18cf000246080357b013e8480620801c270be670804c0800ab576c0f880a80210780024080118300798080060804067000d2c801ababbc0001e02623c00301d231c00845ab64400165106f0000608005ab013f5c8006509a48001a2cc2ac00700800a39001e84803808012df01fd5c800646334800040e97c0002c084364b00009880c603488c00820688f8027e2d4dd4011a080019900cc88800a0801885014f64815eb3c42802fa8e96fc002408042230062748022050658001a081a30500040c80062e9828000a08012b5023a84801211a720005a082277d00018c8044,
  0x800f0d013df880a001c72800de042a440020080085900a544801e080064901e10080582d7c5000bc081cbfd000b1880f0080116314f70880520878eb900009c801e0800b1b98a5b880381109380084c2ea2001fe080004f1b7d448072080037106db40825c081f7b7000f488074031b2000ba54f13c00045035bc0018080010d01e234805a081717700024080540800053080067903b7d9002a080004f0415d480786373a4008001f594002a080ea1900298080be081ebf500149480ba08001990208508018214fe0004a08564830002a48024080ca6900692c836a080499700f15080141cef680018080bb430007e880480897169000038802e08365b300021c8050612a9c000408019b50016d4804e08000710dc7b880b64d286400fa0a753802ea0803bd1014bf4803402676c007408016af0f547c8004080028d01454480240d1dfc006608111290022388002080ba7f0003ec81841bdf14000e,
  0x37aa94018a08006cd418c8080367e303c0012025cb000540800827043ea880aa1ee3240058c0f21c00480802e57000c3c81f25ee99000f2a6531401f20803821009f68804e08037f7000bcc807008ab4e700008482d8156fbc000c12473c00160534180030120cd80006095865d00000c8002c8c9180016082894b00057c801448820c006a029a0000020cb674005a08017ff00138880280cdde800080805b49000418819c080006b08005ad041191000ed6b3ec029e0800b57009a08814a089a765000024820c08053ff00031480365e2dc0004c08000ef0204d880360beefc001e0800053c3c000806008000bf08003ad01e6c10308cd90d0000a2cc3f400080801459007ccc804808011ab00106c80b2080b345000cd8803cd00e60007e0803ca7005e8c807a6dae7000161539cc004e080008b057fa880980817c6b0012c880a0027af80080,
  0x80041b004a2c803a0800779071070803c074dd8001e0250bc0002019fd8003c08012b90013a0804c06c8e80002098e7c00ae05882800a00817ba3001a88824808006d30031b8805288b8640048198d5c00b6080dc61006c58817802c9e800088b09880022080f3730001ec80560a0058001608000a7125fac807a17fc08012a08008713b4ffc809e1dff480036080083f2b2394802a02673800180811b6f00087880a60b3ae4001203f0a8006c187860006608021af0199d48030087cecb0000b480680808621006f5c8006080132d02a0588220020688042212016c00820800065b269b080e608004636c37dc80283a2ef4001a080092f18d84080487dcf30001e0804e2b01e80c8022080334104bf3080e40809b95000af8803c0801a51000ed0807e02fafc001a08014331165408060152c000004080a0b500346880141262f0001e,
  0xba1140003c080008b08001a308434900a8081c4890003d881d428b630000e0edaac001c0800bcf008ab4802a557b38001408004fd014a808196083fe0500003c802c25abf4004e0490a0004608011ab08607c83cc05657400260800599423610801e080022300b2e480945b2bc401220ca6e8003056b2b8002208001b702703c800801ac8400709b4b7c000208004d5002ed08004031338000c080326f039f30800e081181b001de4804203a25000820800af3008f34801808004bd1555ec8032059f6800886cd8d8004a50d9f4000a026220004a08011d1002944806608000891d254080720808d0d001f6c80283f1ecc01220800eed08ae18827608066d10002b482d45d34bc0284080065300d784802e115290001abfdaac000a0808eab001458801a080962f003d04802825deec00b609ad1800acd4eec0003608100f10016148068,
  0x8000531f7040803808009050367f08150094570015402e9c800180401b80006080094d2d0e4c804408014cb0010dc8006082d01f0000b8803a082e4fb00027c80240800a1304e6fc800c024fcc001414d82c006608099fb0005b0801e6eee44002817d624001e47da68008a12807c000e08d296d0000388082083c7c001e0803bd1006fa880b008007ed00fed885162b031c03c60800265032ea0800a08099cb0007a4802a08001192a59b8800234fc3c00a644b7580024080006b1268a08008cb2270005a08030d70008e4800c081422700130c8040080b98d000d8c805a232950001a08d7a8f00001c8010080092519c29c802c0800bb903d85c804c080008b080045d02cb8d000208015b50d2728807008005ad00931880064da864000817e8c400640d167c010a035c900018711a40006608bc51f00008c803a019f800048081861f001d10800c39f798000c,
  0x95988033c7972b0009c0ded6800200edc88004608100e10006cc80fe0803d7500185081480f74a0004e0661d4004e21d728001804dec80008d7039800280800ed1030d68800e08007571fcfcc803608004070a8770802a2822240220080010108003c701cadd0086080da05001d90805a083c90d0003c4802e080649f019ce080740c9c9800908df7a800780804bb30406a8809637105c01da888a28015415a9e00104080135d0905f880666e1cac001c0516fc000608b8e4f000018804a56caa4000408006a300d59c80140800649011c84800a080183529e6b0803c167988004e515f040012080149f0bee78800ec9f394001cbcacb4003e0d0fa8005a08030a9002dec801608009851ac3588006080033b09a70481ee08024cb001520833002620000e403bc9801fe0a000c00340e2dc40054080107303ce648036,
  0x80006b38f34c801235a7680066087f09300003c802acf9c18009208014330a67e48016062ef8000202e78c016057465c02ba033ac0017e08004450886ec80ba0802cb3031830803c64a208001e08006fd003da48008080af5700203c803408002a501136480200811f2d00467c807808c098300001c80103512c40054222aec0186536fa001d408008f90032288026021c94006008005ad016084801e08283090004f0801e080017f02194c8036080871700353880160800115080016704025500628c9d380070080004f171ee8803c08002330396c0800e08000d304831c8004410ae4002c08278810000f4804e081f15900011880ca08002770078248012056c70011a0802d8901bb64807408375fd000304809c080062319c09c801c080ef270003e480260800a6f024d88806c0c69400264279a48004001f4b8007201ccbc001808006bb301044800208006d327e42080042850a800d8,
  0xbcad0002e08028db0225b4803c08012b3010b24801e0802fed000900807208292c00123b1078004e4553ac00386463dc00400801c191c75bc805408003df630dec825a028750012606a114003c080326f000874801608006d90050a0803e24394400f60802bcd01bd8880be7523dc0006066870005659a4fc00040643ec0014528ed4002e57c3a80036080092b00462c803608000f108002f9073f21003608020ff0016a480de0802e6f0073f884100801a930012f8805410002230256d0800401a628000c0801253010cb0800e0802af102cd4c804c0805f330012cc8030d7be24006c0801b83065874808c27f934001608000a708001df040aa1003e08c40f300007c80ae080587300585880fc059fb001c0081dbfd0014108018039ea00026092d740192080f281004c7080060800eed004dd4802e08001c10b8e788026786f1c0010080f23300303c80380811cb900047c8010,
  0x812ca10035948038083a5cd0003ac801608da201000018804208005090071c4800205e6f0006494b588005c04e650009c373bf8028070120802ae28f4e4002e080b3a50007808012080b2f9004374801a0802d1f0015c8805a080125f003e9c833a08007b5002d0080202d1c4000520800251010e54801e04566000561b8c44000a08d720003c08010a503892880200800f6b09bc78805a1b404c00641a0f1c0056073cc0002a2e91a40082b10af8000c081e41b0001b080500456d0002a080f7bd001b0480b8080b50100060c807e08553150001b081860803103000e1c8030080033703c534812203d1c0022c074d480056080b9d10024dc81c65ebf30002a4322f40014b28f7c004e08011450063e880160c73bc001202e3c80014080032b0381a0809008011c31b0e80809c0801867037aa881e60805a850269b48144074f840072,
  0x80051700338080400800043080006b0e9d01015e080154104cdfc801608dd3db00001880741838f001da194f440046100002b599010805a095ce69000024809e08013d9002500805a080178d02fe0c811a0a01a8000a0829dd90000fc80360841db5000048800208000350bcd7c800a08066290007808054080007f024198805a1272240036080009501c96880e6132d54000c2b244c000a08150f7001a4080b4080fc6d001608801e09b58c006e08199e5001cc080b44d4388005e530c4c041a08000c5677c88803008082810123d880a8080a5e900025880a241ebe400d8080a0b70002c4801408009c700803c80240802c57001ed480540a51fc002201f39800929e9644000608022a30022a8803c01b2c00018080b3cb006ad080960bdd74100000480d895f74c00060808cdd007be8801e07853c001e035750002a0fa534002882821c0024080247f012e7c808c08008bd001a74804c,
  0xeb8f8020e0800fad007e9c801e027660000c081498003c2366d00020080055d766810801e7c1a04000c1a5c6400760801051001830803c0805341004a288006080438b0012e4801a08025b105b3a8803a08037f700131480c0d877ac00240b9ab4002a0844ec7000228801208008830032dc80121f58400038531f50004c0304f8043a08117ef0037048088199cd4003e35ba380004080051b00855080300a3e90003c1f69c8007408077050037d080363e1e9c004811a16c002401bb8400285e0704005c08004e1080085100444500708271cc008655565801aa080051503f9c482f80a5254d00000c805a08003d7059340800e088801f00013c80280803ffd04b72c80720818af9001230800208a02bf0000a4803a0f9978003c080501b001380805006dd2000822517fc0012080c197003138808c0825ebf00046080a008003cb01b8a08170,
  0x126b6c002a754c90004c143868001e080013d3e655c802a08006cd183ee88024038be0001a2bcffc008208377a10000a880060801efd000a8c810408004d51c43b481560a36b79000008811ea04004010e6bb050007a6f5e6400580a4e8c01da083e4910000a880bc0803c170080c0802a0800133385484804606696000a8024db001862193b4000e08000e308006550135e9004625bbdc002608038ff00f650802e1d82e400c0080014bcbf82c80e00534f4004208777170001908012080254f007e1c8006080555100c14080300806aa3000d60803c0804091000548805203a82400120800185080029300d6e101e24f11640402c42728006408042c5000a5080260b2d9c002a774890000c0fcb0800160804dc90146948096080003b103e00805a02c18400120dc0f8005a08003ad0070ec80c6080021d17de28800239f8cc00120454c00084,
  0x13d434000a0c77a00008080a301002e10800aa572b4002608012df006e50801c08037f30005b8802a10827c009608016a90254b8803e17ea5c00820805441001a28802a2c3694001805495400200801697000d84801e0801843031a38801e15ed34009a0f40f801ca041704006a04e7e000204fc2200154277428025a32113c01a41a194401f6030c3000121ca01c002408067bd00bdfc803c1127ac0032028cd8007005caa80008604da8000a23a1bc012e080106933cc28801e4979ec00121714880028180000308001cdbc0dd90084177c30004a021b4400220801ae3000c4880f0080a673000198808c9e1fa000224efec4000608521bd000210803c080013d02b4288060087eb800964e873c005601cac0004e26c9b4034e538ca801980803fd30069b8805a,
  0x82c4310005d0801a2fa9a400280801ee3007134801e08000f10275108098080aea7003640800a02255400260c85a0001c080083f3293b880420801fff0316bc802c080254b03701c8006080069d0165408088084dccf0000f080189e7a8000180eabd000ba0808a4f00066c80425a25f8009ecadabc00d65e8ff00182080cd5b00186481300832e73000144835a01a0b8002a08135590000fc803c080730300050480020803db5006e68801255c90c00120807dd5002bc080b80801181000ed08072ce96ac009608001510174c0802a076a3400020da3f800481e155800d0288df8009e08035810011e481c608053630105f0802c080011b043d38801e0cd54400164902f0003e02f1a4003c0800c0b01033c8138241b7c00c4080337304d2ec800233fdc000120800a970064dc803c1000017bf02fc805a01e9b00174080da0f00015883b808001671040588032,
  0x582c28001e033e9c00100800d8b001e3c800e0911c00060080949f00e600800c01ce38000ab8eb1c004208007cf0077d0800e0800f31001e7c8016190068009006c3a8003e085f9d700010481440824e750001fc82c40852f5700022c8420080303703d6fc807c08001a50a4e1480320800ae725d840802a0800da3001f248022080096b0e98c88054080008b08002ab09af81003006f3600012080392f009fb4801808004e12c74ec80020800509166748804c12a110000808023bf0008e080b808001b108004eb00c571003023e830005a2260140018080001d08000292d4ced005a08138c70008b880260bf8b91000004800c02b27c001c08ca465000054806008004630446ac802a08064210136c8802a081101d00015c809c0800af35f7cfc803c0801b31001764800605e638005608002c519e9ac808208016930f55c88212080326b06304c81d408008cb02db14801808001c1034f64803a2aded8000c08008f5079d40800c0f86e8003c,
  0x152b4c009608001a502be80805e080136d1930ec800e06ec780054080022d17e700804e0801dc5000e9c801801d7940010080124105bb6c806e08001371bbf48807008003c7003c18801a0cbd740052080044907f080843a027b6c0238080b4bf000d5c80321836980048107ee800284131a800aa02219c0046080060d0077e8800c0801871093720800620ecd400900800bdd01cefc800e04458800100800751031608800808161450000f8804e08006530040c4805205ec080026080220300baf4802a08784730000b8810ed1cd44009416146c002a080032b0268b080080809275001ae0801e06845c00340801e0100d5248300080002f1e3e1c80f0080121d2af0e4823a113b68026a080064701689c801a0800f4f188ce080060984a4001e080017504e098807808019a3012868803c080e243005870802a080bd9b006ea4802428ae0c002a0800047080015d08ee4100f40851b330000d88050,
  0x634e5c000a08002e7009210803008031ff0154508018082b6af000060806e1eddfc007e080089f0140c8801c08030ef00e730800208007090431fc80220800b9956c9e8800808007db002ee88064080571f0003f080260800335c1bbb4807808000bf151184804e0801945022e8880a6080425b002b8c805a03fbe8009e0bb921f000004823808214ff00120c80621969d800fa3f768c00d4080026500bedc80ee080134f1049d08336080135d1929cc800249b8c00024080feb3000238803c0838ac1000080803c08035e70424b880340800223150ae0806808006fd02f950805e08000d308003b302f755000eb8b2c80082037b9c004803ce040030150d2c00d80812a0f00018c80240eabac04f208a423d00007880200ac945b000008803c08025f9006fb08024080199300a97880464aada4005005cd340006023a70003c027008001808011d70ca65880a608006bb004d7c80ea0809a9d0011b8801408002a5005800802a,
  0x1de35000140d1b8800120803bcb0008a4802e08053ef001bd880240870529000120801a01fb940030081012f003e0c80040c315c009e033928001c08008530c34508090080a4ff00b3d08026085196d0002e486a85b43bc002e05b518002011157800760818f95000c6c806608138a7003600802008020ef0016c0803c0806d2b001a48802808cac7b00001880800393f800e8080102b1778b8801a06796c001e3e5198000c08016f9075f208070655bc00054080002f0952f8801e0f4044003208038c9009b68802ec859bc0042685038004a0803ee100931480100a5ec4003c0805323009b648048080016757b844804e08000fb5247c080e65337d4002a08000f1576fa0804208006ad055324805208005150b452880de08061130024b4805c0800011132cec8574080009d09e03482600815cb90001648046080088302d9f0800e9007e4000a080576d001f2080080810e1f0004108066,
  0x41220000c0806dcf001ab880da50b1ec00160807d3b0016f880020d56dc002e08018c10e02c881220802c09027994816e3b0e18005a03086c003a08065f3000840803204eeb4002808006fb0139ec801a0822e830007488024157d30004c082be43000258812e0807e610005bc80420801b4f0d506881683f51b801d8086e9800f008017a5199f3880141873100058c836a000fc08004bd00601881440802e33037fe0804409719800120804f6300166c80220583500038393a0000041696680018080351d04eee8804249d67c001a0806c9b000230806c6c71a801060802209030f0c821e0803b110541d08240a4ae30002a784574001e08012af3fd7208004276138001e0801c990065dc8038080e07b000f8c80120805a5b0070d880e80804a1d02ec9880e61ec9a4004601f4a000f809a9a9d000010809008064db000430815a0807e050028a48006,
  0xbad58002408007c9017890803c080010f08001153fefa9001e080536300dbc4805e081215d00054080300802ab90011a080840826f0f00040881260800b2302418c806e5db050001601eec4003e081da070017088024080a72d000340802202dc24006208041e7001478837c08113ad002040808a2c9bec0014080705700026c813013dd84014a08001d300ae90800e08146870001dc802e1e829800440800b93005e30801e01cfc4001c080cc4d000924801e08011c30014a080a282686c006e4edac0001e08016151aec7c806604c7c800601643d8017a01fe5c018c6a71a400dc088e3330000e48054081809b00015c80d40825d6f000104800a627690000c08006a1d79658801e09729c0026c4fdb00040aba8f000360800ce500204c807208001eb246660808c0800b7b035b1881e6083eeab00032c816c08000b3080010f06a405011a01a49000c61bd83c003e080010f7327b88004,
  0x8010f3006f9081260800bf50029ac808c080155f31613c800608004ff00514080b22832240074080085912ea6485da087995d0000c08050100004705b8208082274c2c0008080277f025e7c80c6785800001835c950001c032988001e08007510800829002c4d00c008066e300c7bc802a0800d01007ed8800e4dc9bc002241f628000c6903f0004408c394f000068801c0803703004a10802c0819be9000f88802806a0f8019e1044cc00200cce5c002a080017508005510112b9006608057230042d48036080010f0144e0800419513800982b6928005808170bf002388800c13e7e000380800755017750800a02f8140116af1390011e3ac0bc00d208000e504dbb081d098d4d000d80802b27001b408082080f08f00381c8056080277304ca90803402c29800800800425009178803604085c003a080033b00c2e880c80800aab0021c88192080489700eb7c803a0413a000d4,
  0x81d55d000f18806c08010af05f5508068aa3b00002408145390002f880700805d0b0012a8803e01f48401140800445005e4c8274080872f000324804a0800a81190fb88048871258000a08012bf00d044802408001c9041b2c81700801d870015348048080384b00e02480047709c400080792ec002442e14c002208011d70345d8804e080090500533480080321ec00640800b89043884825a2eb71002ac026d38001c1c65000012080f7790008ac8066080167529c9108006082074000e08003b92e7248800c0800a6f018610804005ca90018845e0c00228080552b00139080160979a400542206ec00140801a0500184480060806845001048803a0844aa10001bc806c0bcfac001e080544903246080780800095105db0c04860a560002408a805f000018803c08005570164a0800e0b5ad40042080653f001a8080466b89d4007803aa1c000608092410009788024,
  0xa1000000a0080650b0006c0800e217d6c0028080b6db000b648024de1ac4003e08000bf0d471081f6080746b0005f480ce7d97580046081164100183c800608022750014d0805633fb440028080013306dbb480e60b3a3800ae08001f72bdfbc802e08001071b963083980800611009ec0825c064c3800140802add00502080061392dc00120801d1b0051108034080220f075dc880440808a5f0001c0800a094efc0054080446f001074800608a1561000018800c080645d002760803e083974006a0800a971e9cf0803cd0ee8800060892c050000248038081271300085c82160add500154080010f00d5a88072080386f071d3c8006080249b004ae8800802e6d80048080ff2f005f0880768fe3d4009231c2f803ba4e100c027408021410018248048add6cc0006560f1000020fdebc00280dcd3400b40825a0f0000b48054046bfc00084a1ed4000a,
  0x36fb000042a3798003c66fff000960802fab00b604805035e72c0556080071f0039a880302deb0800420805a6700b334802c0800935025e44804c08004ff003edc8024080013d0c7a4c80021c0ec8000c08010c9013cc0801c08001eb01cd58800c08009890239d080d8080095f14dfc0803608055f300060c806e7df1c8007e08026810bc6ec8064082bd87000294802a0803bad0013208272080199900179c800608006830e8870803004af9000580801da5112ce0801260ae9c005a080808f000468800e3a7c9c007e0801583258b308006080279d070b8c80400806faf0067bc807e0800aab01156885d2080486d002b3c802e080159b025d28804a18b1140004031a6400840801cc9005ba480261a2b08002e340704000eb69480000c9e37e800525bfa1c000801e154005408012c1000f4480221845a80060a25118013a030d3c00880806c9700051c80c2,
  0x8011690167e8808608050b7011284801e1168d00264080166f0864288144761140048008013870125c080820933b4003008001610155ac800c100006d085e6c8032227ae000280800c250564f08044022af8000a08002a1080052900fa45001841fd3c005a08012c10067508030080359901bb7080320802f51037dfc8072080a4b900383880300729f8003408007792ef020801e08002b305bca480060800685d82c2880264dbf94003c080028300608c80041cb8f40012080004903874880480352080026080010d700f1c8012680a2800160845b9f0004ec8048a8e78402c4a1492400d408000e30800191015ecd4204080bed900095c81e05aa5c4001e080195b0017c88042388ae4000608031190009388016080153d041694800601ef3000189b6880004208113510002c480729a09c8016e15e4b400b40805245005db4805a080060d0074a0806002a3600008080ff9d0004908030,
  0x8002ef029898805c08095e300b99080582b428002c6080013308003a900bdad004808000c10c7d5c801c08002b327d914800c01baec002c080043f0063dc80040802c35000624801a54bd8000240800047080008b044fc9018402a2d000d205559c02faadaa68005612e1d4000c067c0c002a034280003608211c70002d4800a08001b100ae008014080074b5a5d58803627c6dc001c4385640048080023b01b1a4804808094c3000f6c81083627cc008640811801843c8bb00464d55f0800240d3ea0001e01f6e4005210001df35d0008006080457f00bc4c8014080607900703c80060804c0102adc080a6080002f19583480c808003df012c14806c0803e5701898c801807f09c00122092e8007801bff8005e0ee59c000e02f050005a0803841004144802816c62c0024080032b05fa248008080068300b9cc803c08e3ac0034080260f08c30480ae,
  0x80020995763c80080805bf3000494810c01babc0002035fd800760804eb30009248012d9af28009c062220035a080247f08c2ec80500f0214008a080018d013fd8806676939c004c08046250078fc800e421d1800586e32c8004808030bf05b3f8802008132cb00083880040df7d00168092e20038408005a7272b6880380807d1b00021880761f128c001e08000d3376980800201b7ac00120649e80046659a0c0038044e3c00400800e6b57a8cc801a272458002a080015d00bdec8016187f0800ce0815fe90027dc803c083a94b0005bc804211cb70003a0803541009d8c80020811501000128800408089b30037b080140801f970011c8800c253af0002a07bbcc001e08044530121c08042058f6c0024081e58d00098c8012045f7000ee09b7e401022862300086082d3230001fc804209554bf0000208070080026b914100800c,
  0x80074b7b4908819a344b240046032088005a080160f0d170c8272087a85100017080ca27d4f40012534c48024e0850b7300004482440819cc900051c803809e404003cb1f8ec0010d80dec004846974c001a0806b0f0013b88082080055700aaac8092080019900e660805a045764002408000bf035d04802803959400120800f0d34f4d0801808544000060470dc00740800a130103948018080a76b00a72c815008a069700002c835804a6dc0036080071fd5a320804a5c6a1c0034022e0c056609e61b10000088070697f68005408179bf0007b08020154a50001e080062385000c805203fd50002691292c00120b170000100800cb9033a2080268c5304000a08000650955808020080074f003640800a08000d320364c800608018fd00672080728985e40026704d70001c080404500868880124aa594003e05e7180022,
  0x8002ab01dbec805a08003f1080059f0041e90092083332b0000748108037a6c0010080139f0449f480080801c8b08638480d26931a000c0081b45100026080be08252cb00063c81e83bf41c002a14600000400819ecd002280802008000e901f7c083240a1044b000008804e01f5bc002e2178000002ce0a04000a08011630032288008080071300a7d8819c080267b1031a08002400354001221c57800c008006d97e3c98800c6e51600046080078b09c5c4801e3bfe380030538ea8007841866800e402490000cc0823cf90001088224080001314f9e0837c0800b1107fe7880ae0217ec007408024a1111d1c805807323c005c0803f650086b4801c0800233033cb480f808064c90002bc8048027f2c0012033d6000d65f499c001401a954002e057d50000e273d340006080080f2410a880302281b800180c50d800dc0803fe9009f00803c,
  0x806607001ecc80062109a8006c08024dd000c008014814e68007203fb44007e0800fa1308938816201ed94010c08001f700a4c4800e0806fe9013f00807e083017f000064800a0801ca5043cb0800c5d7cc80026075a94001c0434c4005a0800049080017b0458a1007a08170e70021348022476388007e080c6550007448026c89020001e0295c40034080438d0010a480540800f6b00138c801205205000c60477fc004e0800c911cdd1883ba081980b00063c84200801337000f9c803240aef00006080144d002bb4806a20fdf000200802011002590801602c0f400320802ce300854080a8060f50002a08008530031f480285aa044002405f064001e525a08002608001c10361f4802a067a48005a13a90c000466702c000608106c90001e080143840c80036020a140094080bc83009b4c800608054f7005d18800e0813f49000ae48010,
  0x7cbbb801f8080259700484880e4080041b709620833c01beb800c680ce8c00cc451a3400b6147f28009c0799a00012080790100031c801601ec300012080198100a2b480c005814c00120ec3e801d00a5658000c64db300018052a2000040803857000be880260b575c000c08044ad000a1c803a08005ab0120c0805008000df08001d3053de10078bab5d003d6080127300147c805c08008f500a88c80d63ac1a0016e16ceb4020618e108001c0801181002d00801808001850303f0803802206000180801cf9180d10803a08005117dac54805008002b30d045c8012080058f00bf68803608005b302159c809a0d9f38018c7a3ac0007e08001b100d23c807ab201f0001008007eb045cf0802a0803299000ec4801e1b3d20003254d51c01260801d350887f08240c2317000fa08090fd0005648002080017b08001bb0140a900480801231173c788082,
  0x804be50063d8801e263a54008c080730300071c8018081f78700031c800681f808003c20bf70000a07edec00360800277033ed0800e0fd1d4008e08177df000258805008010c9056b58805a7797dc000a08016151e6db0800c080092b00b4a8801a201c94001e080453100207880ac62895000a40b310800f008681a7000038826808a048006808019fd011f48843e0bb33c00de12d51000240839ba10000688046940d1c001aa6e728004009cac8004a2f4e8400160800f170535c8804a080044300d0cc802208003fb4d30d0806e080dcb5001ec4805a091f40002e08000b512a344800c2824a4001e042090001e17b344005403d704002416a5bc004e085bb4f000048802a01e384006208005090094108072080090708880480765f5aa000c80d8a900058035be0000e080aaab0006dc8028080044f044e8c804e,
  0x8007f70d629c8098080db23000d0c80300e7ee4001850dae4004208088eb00111880ae08000b3017f2c806a080016102bab880027085b4008208003df843000808a023d3c008408000710862a4800c05abdc000c7a870400da080235300340080a008041bf010ec080120210840078080034703c99c806c23bc1400b691d13801420800977db82bc80b0324bcc00de03cd4802160807895000b24824c1c39fc00be0819df9002208806008011150207a8801e08007370078848128036d4c009648925000544031380016080071f0034448018039a5c00260801b410313c080060386d4002e3000003b91788c10e0a322400a80ae1bc003815222400541454b4001608006b92bec4880a4080594502b96081cc17c3b8030608005b3ac7d3c825e08a900001435ec580028036d38002a080c7bb00029480140ff104000a,
  0x80067f4651f480825d2af0000c229e48000c84d0e0001808001915be6f0805408015490016388014041c20004e080226300887c8016020f8800200808ba30053a8801e92fb9c0004080a6cf00081c800c2d1fa400b4080158f1426d480e003a684001c05c304001e0800a67008b208044809cd8008a1dc494017408020b10009c481600d5d74006c01cd7c002a2cc790009806238001da0428bc011e0803e0f001890828a06659c000a06d1b8002448c06000021b90dc001c0800e1d669b1c801208025f7084cc08108080030100b43080d80800469010800801e0800c2500ce4c802a0e907000020800dd312de1c8006088cffb000020800608097d30022cc803022ca8c009653ef280070036978002606ecfc00a0082ed3b0006b480240800a85005a0c819e0800f6b0ee158818801dd6800ea0800dc90107b482bc,
  0x7d4d8004a0804db302009c8010080103f012d2c804403c13c009a08009fd030ac8808403ddd000808be97001a208002591c91ac81b208018710015c8807e08005cb009524800a383f88002607f46c00be080006543fd7080200804ac5001c7080303263f000840db6c8010e0800b8d0153ec821c080862f005c4480720804c67005d50809ab0c5a400064b97b00030435e7000420d05e4003e4574f0005a080818900cf1c803408e214b000054803c08018550175a4801ab79a180016080057701de5c8018024a8c008a055518001e08005fb00fe34810e0c252000ce0800f6b46dc5480ac0858b4f00003c80f2080033500e428812a080009502c4fc8030080195b18723c802c08180130000bc80ac08001fd02f784802408000b5023d0c8228176ae4000809ea5c00122bdca800187d4368005802adc80062098392300001c81f80807ef1002dd48198,
  0x817ad300295085ca318d94005e09c8a0000c09148800325e031c006408006f70c3b7c8012047028007a08045610018ec802808877c700003c80140801b911b704c80180561a40012080030508003ad00a4190016080ba17000f0c805a08389a1000048804a0805a2f0007c4803402970c0012276dc800720800709003294809802a16c008a08011810035f0813c080004908000a7a00a89003201d944018a0575a0002a21e61c002408045c703d914800204af800064080031d0126a8809603e7b401380805e0d00bab481b2080017b00c358800c080f7b100122080280cd410000808247f3000ac080160813b25000654803206c89000f4081ad19000468809c08079730176108036080f7cf0007748032038e40022004848000680802cb3072e908084080102501c088809a070f8c019208003551693b081c4080f69b0006e880167481ac006c0803e57001a348030080020b12960c801e,
  0x801c1902648080220275f400320eceb80022080a5dd00033c80b4022d4c0014155a4c008204440000ce0802513000e8480be0800f592f9b98801808005c9009e28802072e6d8000a02187c006608001614f0938804451a6d000160800d1f01734c80300801ba7000f3c80860bcb4800180800ac1004d78800608006070266e4802408000f14bdbec805a08008f517534080543148880010137ec8001e01b684001e08001a573b900808a315cfc024608003e504182080f028758000fe080035f0de41c836a080585d02439080143cb0980064055a4000ae0819acf001f448012037140001404eb3800480e5aa8003a78657c00260642680004082ab8d0009c0803201f4d4001208099910001b880345f7ff000a8024180000e1055840006030f9800400800097785ce8801a08008db0396ac807808008dd330d4c8282,
  0x1c4c380058344bc8000c0800b1b015bd080022fb6f4000c0800971032a5c803a1000017b79fc080800599c0000c1eca1800342aaec0009e03d19c020401f15400100800a9fd90614817620e7f0034cc5524800c608000e3052314806e08003ad0054b0801ec3bd74007c0822c8500006c80567e4870002a046aa4001c0800a8138bd64800e080214f001e08802408000c7012f208030084822300004080060c0e44002e0800029059358815e0800e3b76ef44805208014750466f8805c0875c000220800de500165c800ca5c42c001804ef3c00380244dc02500802149000bac80380802737001b348054081842b00271c80240800f4d0023e4858608005a71d83f8803e080067f0077b4804c0800095080015d314afd00440800a8b055ef48018081780700038c806a05fbf8000c0801a93045600807208003b901e42c8024080b3e1007ddc800212eb90000c0a28a8009c,
  0x83966c0004080e1c1000bc480b008018eb003ed4805e10414804d008a983d00003880423878cc003a651240016208002b30c4f5c816e081511900042081be096be40024080044f01f144805808030b90238a4801a08004079eac388010160f08003e3ae93400062aeed0009a04122c000c01bdd4000e0801327186998801e0819559000124808e08001190813308072ce43e40026084d4970003a0800c197668000608000e9841da480343f47640032073c9000123f073c0004080038b1266e4808050941c01a208000bf080015b1a0b810206080102101257480480806d7f0071fc80400806e1700ab248392080625f007c40802a02c434010208000610800139090659000608003a900cf3480780800355120a5480760d530000060a46a2700000c80020801b9d00c530800497390800321411f40046081019f000468805a089c46d0000e48024093b45500003c801e08009a90021c08014,
  0x800c9d454a988018060b1800be08000c744295c801404975c002804dc04004409aab4007829b2f4008808003f500d56c801808010f12351c480260efdd00028080dee30001e0804e080041b4fe86482120800e715c15e0809acc228c002602f9e00048080044f0076908010085954f000030804204ac1c003217814800280b9fb80018080002b05e4b8801a1ad6ac003aba4da0001208022a3013164804870175400064ba1a00072080049300d98c808c33d7740370080ebab002574809229ce6002b808069c5011bf082ac082f480046083f1f70001bc800c080007103aaac800ed3022800242797f000160800337020b448080080468b018c7c801c0802c93011154800c036984003608001a501b6d8800e0801475000fbc800a0819f6d000be880240800371030a508012080a94300051c80147c3e1c0064080c133008dfc8078168dec0038,
  0x805d190022d8808e1e18e40044dd5cfc00be080013721040880081f16f8000a0605dc0018086de1700002480120800b6512b010803676e35400b408051a100c98480080800edb0b938c8034341fdc00741b2f9c00301fca5400c003ed8c024608026cb00085081600816d5900105081c8080102b022ec080200800b6f00b600805808030fd05b3b0815208001070586dc81ae5ebed0003815236000580c9a500024a77eb800020800a218269dc801c080080506d6bc80021df7b8001c08012cd3011d0803608ae7df00002480740801b2500172c802e080033d00f0c0808008002592fa140804e0800301293114807c0809b7700e3dc807e0685b000680800d8700632082e00a2c6000180218d000900800be900d470825ac6d1bc01a20800d1f3d9968802043a3c80016aed68c000208013ed0096f8801c080019102e65080200822b00042080011b0f125c814a,
  0x804b2500bee481fe080036d20c6f8801c080069d0025b0824c080c3d30007f882f0041d28013c08006d3029460808608001070780f4803c02476c00480800c61001d5c80060815adf000dc0803c,
]

theorem S0 : RSFrame.seg 52999945000000 52999945997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510101055414114551404554410554510501551444155140410414410104440514550014510101414514400111550105415414154440410410414145151400515004154510504454450555151455515044455500555154454414411451150455155511515454014554510455054414515410514541051450511505051454454051505514445551550415154454514551150554451150511515555411554451144515014511511510554451455511544515454555415555414454555410555555554115541555554514445545504554555551551555515455551550554550514415551451455454551550515515555515554554551555511554515555555555555515455555554514515555555555555554555554555555555555554555555555555555551554555515515515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999944991808 0x0 D0 7704 = true := by decide +kernel

theorem F : RSFrame.finOK 52999945000000 52999946000000 52999945997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510101055414114551404554410554510501551444155140410414410104440514550014510101414514400111550105415414154440410410414145151400515004154510504454450555151455515044455500555154454414411451150455155511515454014554510455054414515410514541051450511505051454454051505514445551550415154454514551150554451150511515555411554451144515014511511510554451455511544515454555415555414454555410555555554115541555554514445545504554555551551555515455551550554550514415551451455454551550515515555515554554551555511554515555555555555515455555554514515555555555555554555554555555555555554555555555555555551554555515515515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999945 * 1000000 ≤ n → n < 52999946 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999945000000 52999944991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999945 <= b) (hhi : b < 52999946) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999945 52999946 RSData.cov b hb hlo hhi
