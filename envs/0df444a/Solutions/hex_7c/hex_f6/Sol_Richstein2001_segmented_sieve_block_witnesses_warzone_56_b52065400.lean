-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065400
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:29.762407+00:00
-- url     : https://prove2.me/submissions/a1242786-3f6f-4e0c-8d27-81e0b0cffa8e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065400. Every even n in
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
  0x987ae8006403fba0008c0802aeb001cd88030082504f0000c88004080538f032e2080860807603009494804608028490005b8805401d3a0003c0800233bfc41880060802737003d748006080046901755080da11395c002a1899e8001c1a2a10004ec6f1ec085e080065501366881100ad36bb000008800a0e886c001a080134314f5f0801c353c58000c0a80c0000cbe4658000808db40f000028803035e7f8001e364d0c0024080082304b7f4802e08059e900e808800e3d8ebc001e08002a5017080800401efa80072080181d066dbc802608001991020e8807c08005030800595007b31001a0e20cc003c0b926c000c08006c50021bc803c02aacc000c01e124000608004cd045a10801c0806a370049388138083a0df000078802608011a50f9cc4807808003f108008c3003a4d000c04a0ec00400801b31000fcc80600801f01000bf4800209dfbb7000010803cca70181620,
  0x80db1700030c804e0800377007158806e08180af0000d48040080371b00054c8080080993d004ccc80647159bc002a2fc0a00002080219500194c803cc8d85c005e0803821000cd8832a0800ac10115ec83081be92c005802c94c00080822f99000eec8070080045507c29c80aa0800f7f3ee850804e080238f050d5c80960808a41006b08802207c7ac000e080d67b0007e8800a165084000c08007270055148048167d54003e0801acf001190813008000c102b650800607845c004e086aab10001f8801408069170010c080c07276c00036c4300400964e4ca802680906f57000018804e0a1fce500000c8014080a65100946480a07c95240012080030501f590800e0800f5300947c804e08021fb0085a881b008006cd01cda8824c08006f7005300800c01e7d80058645648001408062270010d0802a080025f08003fb00cebd004008214c9000ad48002080096b186a28801c080006108001df132301000e0897d4001e,
  0x3eaa680006080735b00198c8012080134f3babb8805639b1dc001e080183b002110800a66c66c001a08017090467a8803008005bf98120880340a0320000ec68e7c001221cfe000966aae94004e1f461800120800a61001bac80100804109025854800e73b9e800180b30a0300000880941586a00078532230003c01984800d2100009507d76c80b403f69c009e0800c4100b5d081420874b7500003c806c0807255001a64806e08033ad006548802e0801bef06918c81c808025bd01f3748002414ae80006080c2050004fc802a0800eed19fa78810e2a056c026a068de801080c77f8019008544370001988006080058100474c806808ac5310000348052082a4c10000a8801acddf84002a0800529008380801008023030103e0801a54d18c001c271314002063529c00d22aa390013c3776e8004a08220f70007548012054fe00076,
  0x6504000480800a6f04d7f0801e0bf46c00060afdb8002a61e5f400e00802e0700066480040800c5f014124803801c54400040810181002514808c0965b3500001c80420865a8f0001d880ae96dcf40052144a3800e00817821002798807c46c20003e00804291000dc08144080292305b228821c085a3e500008080f624d394004608038ff002aa8801e882ad4003208000a7037028804e08001b10ecabc80540482bc00160866c410000d8801e080018d02f25c8018080064d024f0c80061afe80001e08005930038648036080007108002870eaca9002c495580002403a5380004080f18d003ff0806e0836aaf000134804608000c508001010c2b39008008007db001d388016c6e67c03300361ec00189d785c064a08013f914e658803a02f364002c083f145000134800a347ce8000633417c000e09c81e5000010801806d9400066163dd40052161a300084,
  0x8003f5016d50801c08024d70b665880181d5b4800560936aef000034802a08118b500089880a20841be1000124802a080cdbb0001d0802808069890004e08044080ff8f000f9880120817d470000dc800a03cd20000c0803091046d5880963e3cac008c383554001c08016f9001eb480500804b4300125c81020807b4f0001e880c4044460008a023cdc013e135510003e0800ffd0be9ac80a20800d8506acd08162aaba84018a0801c8100f318800608003a900d19481ce1059f00018080021d05fa60800e08003710800463004ce50042080061749b0408006080b8cd001dec800a080097101e960802c080050300a6e880ba1ca78c004e3f25a8001608011633830c48036080b477000f6080600800ac103fde080621a76dc00fa04252803382a0c68008a16bdf4004e08003cb004a0880160801139005ab4801e0fbd6001ca0803979009d3c81f8272044008e0800115051d80804a4a59cc0016,
  0x4702c8003608002b3006d14805a12f28800b4080005908001153e082100ce0800eed011e4c801c08156050000e480080801db30083548022c19ae8002c08003a911a2208010ab26400042080065300e934801e080018d055500806803475000d01e585001fa08074ab0059bc81da2fc878010c0802875019230808c0800e1d3121a88370480468004408003559544f080360d40ec004c0aa953300000c804229467800f8080b3270004a8802e080057700e18480388474bc000408003130800665007e250036080021d05b99880622fa7c4003a026ee0003c100004f0c8f8880140e0bc00028080b45b00015080061f6dac0030273da4001208003a10315608026bdff04006408011d701245c801a080703301e478836a08018130148ec8014420074002e0800191282240801a7078e400124762b800c408080650044a0808a080142100f5c4810a44c0d802aa37e9fc019a,
  0x80013d017450800a68ecbc00060801f0f02c970802a9d9adc004408005110210d4800c2fb4a40052080019908005f3010ed9004a120acc003c08012af0360f4804252530800b808017cb017208802a0800607004ac48170cea92c02a40804be501da6c81e008021e9056ba4811c0b563c00100922e7f0000248018271df400209ecc6c0030080013908002c500db0500727a0cf0002e0800dfd0011ac80381b5914001002001c007a08015f7000c70801e28174400160896b21000018806e08277370006c4819e0801e0703db10804617619c000e08005e700a498806408118fd0001808012087474002a04dec8005a080326f05dd74806c080008b080009d57d3d5001e08019cf001a4080d405d4e804980806439021c388222368dbc00641c09d400380807d3b00080c8022095f8f5000018805a080330702052c809c08ed11500003c80aa0804a89001798800c03919000243a3b680010,
  0x11b7fc00160800e750736e080443085d800780c7c78010608008271e0654806810217c003005267c00060800713008fe080180801a2f0021b080c4785a48020c0807fed00fd10810208041ab000d848214032214002006ca04002e08c1a230000788050080838f000d48804816d7e8006a32d6fc002001f0f401061a5a88001e08007cd60aa34807e137100000e080121d0475c4801c0802b4f03a58480140803c29007abc804e080058f241678801e08004250079ac809a080236b0123a880240800a8103c8108048080af6d003de0803608008e900234c86bca5f8ec0028080024b02313c8054ba0114008064498400521b47a0003e09a4bc0012080152500c880803c01e6080012080042700a49c808e0800059080015b028459004e0830e830005dc80f0080917b008afc8032236978002a080931100491c800a031f80002008009770f4540804e873c5c002a,
  0x29a5b0002e1155b400125ee270001a2bec44007e0300a002ca16496c03ac1bea3c000e08024f50052e8802e080359b00075c800c826f2c0036300438001808413b9000108802408000970f81c08008080155f014950801c0800517009df88102030a1401d00800883002104807601aec8002c042bf000288412c000549a6d8800140801ec1000fd0802a08017bf001edc800a08000e902e8d8801e0809ff5001dc4808a08008ef464c58801a2f783c003009aa44008a08000f10216b080362a476c00dc0b7f6c00500825e530000ec800403d3d4060608069b30005288032080135d0db9348046080006b045b28806e0c92d4004ec8def00024046da80022080a913001b9c802c087904000c081ef8300037c80300efb6c004e08001eb080033b007aa90154272e5000720917f4001808243af0000fc807204fcf80056,
  0x8047ed00ddc8800686c084004c01e6b40026080014b010f78800a08010c90027e4807a08016b5000c2080ae08000b303086c82520810e8b0001a0801e080069d0060ac800ca096f4000a01b318007283136c000c08020ab000ec4807218a698008608111730029b480160811ce30010e0802c08176d7000748802204827c001a08006bb003c70802e096a1400840800e8702c6f480300803ab7000a14806608000b50d35c0800c08266a50000a88018349f98002c46c420000c3714b800725405d400e80807f43003b4c80f20800061027a9080942e042801a4080010108002e304290104260800c3100123c80421322d0002a6ad754007808084610023dc800c0801cf30ed69c80143909bc003c0802fd100d6b48052080832d0047d080b00802f4d029d108034464b98001e01a49c000816718c00300bcce4005a64fb2800ae082b9a500084480a80800581005bcc81b6,
  0x21c8c0018068d6400123ed74800120800dfd02199480ae080004908002770f1f59007808006f701e33881d208f856900003c807208019151b1530803894598000840800191080025903db9901b6095496700001480c608009ef00338080340804c070272b880140be55000160801ecb026fc480121f80600002b31764001c0804c0f002e2c80de0913639000018806c166e3000e408023090007c881740800aa963a5608152080008901b25482501c4e2c00440802f57002234802e2c86c8003c0802e6f096180805008036230036e08006090cf400160803e41009e8880b004b5f8004608064150006e4808c0b918c01ec03bd1c001808004451b1b5c803a0801dd701a4a8806c080f68900537080540812235001548806c1c93b0000667afc4001a080022d213a10804e0800fbb003364805a08660a700004080880802a25000ab085480816a6b000460801c04b588001a08001d310c8ac80466fea180008,
  0x81e4130001ec803c487284003e3d2368000408075910058b080262687b400660ae668b000008805a0aaf4401e40715a400240800e7d00579c8030080a3e7004fd4800c2845d400442ba15c00120800295007fd0804008002570f09908012968d9c00840859daf0001d4806228c1000366080085300434c82620805a1f000450800c7ae0c80008080494500c5788010b2d9e80018080394d0120d8809c08005b318b7c0801e2371a4006808957df0000bc80ac0801d2300ad7c8038080023b00bd74804e0800c7794f2d08028080da15000c00801e04b984000274c5c000ae50bc1c00be08025bd006138809607ad6c004eb3bb600006080056587e2ec80560805d13010538803a0e3bec00500803749003104801c080090700927c8174080064702f0c4827c09e394007808004436c398480060800c6103b1c080260836bab00007c80b40800493cf40ac802469bc6c0084,
  0x277b0008cb20e6800480801df9000898807c08005e700279080365a4f8c001a08000a308002a50bd4d1000a0803d3f019fa48014080456102c29c802e17d1f8006c0597c0004208009ad005e14801e080027701ce0080ce08025310137a4802a0801307000dd080d802d3e0009008003a90097c081a2092f07300003c8032d30c48007801a8d8053208002510112ec8044080037118bd4c801e020d800022584a24001207c6c800180c23b80092080100f420eb4808a0b75b00064026e68000608497a10000e4800896d18400a6378780002a0800b5d00263480120b38c800320800bb908f5b4801815c9a40064080008908e05c80f6084e72b0000c080c81be99002a0080002509eb1080400800d4f05cd308024081b21100025880020813865003f8c81ccabf8f403c8080038b41c6d4801c0800295247a1c8002080a0b700104080b80643b000600801105003ed08012,
  0x802abb003738803808043e10016a8803a0808405004d7c80360bc8f8001e0916d4004e081c43b0002d080080800869031f4080060c03b97000004805a0b8a8000221781dc00480f58d40108233dfc025209e98802b81250b800800231f8004c0800eef059c7080180696c00240592440011a08004cd0033cc80e608008db3884c080300231a0001e0800c5f00284c800a08073ab00a3b0803808002f900a7e0802405dbd80018080109d00b1b8800401b720003e0801ad50056cc800a080016f028d70800e0802881001424803c41d7cc000419f0bc00420800b7b14f070806c080015b0d2a988038b587d80132cd1fe402ca0801ec5000c10805e01a2bc030e0808a350040a8802808211c7000198801a080049300c79c82582ffbfc017ebee348000c080001d0d55d0802c080006b080007107a5d900240f95300004084d1350000a880064c26b40036,
  0x1c9c4000a08001010232e0805c046dd8005402b640002813b030006008005db029d3080ba08001a503456c806c035de405d60800e6b0024d8805a08001bb01c89c801408ca04500007c80060805c75001990802a081bc35000154800a08189ef00025880140813a590001408018024f10008808250000aa0800259102dcc801c102dbc007e0b3c88006e01b04c0022080230b006c18802a24f144001e0803c4f004c688098080082900ad6880240800e3520d3508054080013d08001670250d900160807a690006848062080110500ee888114080ba61001d5082ac0807703000e48805a08090370010ac84860470680022080ea8900051c80320820a95000070801c08000a7cd00f88042080a5e300081c801808001f7406c5c80142d4ef4003c8f5f6c003408beb40090100002914513481140817edb00066c803c0811213004cec802c0fc14c00460803a1f0106c8801e08008c3018cfc802a07cd580018,
  0x1269dc0060084f74004208023dd02723080be08001eb0091d48044080011501eb24801e25bcb0003014fd70001e1a7afc004835a0dc007008018d118d80c801408000ad02197480400866bab000054802a080008b2edf8880201aa728009408005d12727c0812e01a12c007e0800ffd00428880ba088fdc01c8080138100c9a480f408069a300069c8326082bd3f000730802a152cec004c0aed14001408001252ecc7c805208003370d3068806c08001f700dfe0808408033cb02bcc8801204811400140817d2300115c802e08003474f77f080a808001f31a06a0801a13b754007008023d5083f7c808a070758001a271b9400780801d95021d24810c0800607290c1c82ea08001752702488084080050b05ef608016a6a01c00200807163002194804608ae1010000a8802c33a87000281731c00066081e9770016bc800825c4bc01da080059f005a1081d808021950361808026,
  0x80801d002f5482c20807d1d001158804a14d0940082080043f017010838a0800089080009701ee4d00c23c8e2800180e0638023a08006410027a4805a01f30000060ccab4001eb83e0800240800f29002990801c6e62c80006143eec00ce08005290524908004082aacf000648803008003f51e9e288006079494000208037d5003d18800a66e6940044080020b01586c8018088a01900004480423b7958000a0802419008cf480d47e2ee4010607770000600800043080010dcc8c41002008021850cee0086d00801e3d0928e080cc088c0470000d8802a394464004405659c00660804d410008208054080100f002668805e81e2d4002a080008308002e3108fd9000810e8f800180811a250001488066066ca40012027ef8005203e2a40012223a10000c0dafb800120800a6f007794803e08c3a80004228a50002008000c1051c7080ca1ef1740014,
  0xdfbd40052080028306540080360800a7b003234800e080066509858880460804261000d74800c12627c006e025148003c12638000900a77e000a808003d1037d90801008086d7000510804a0c867250000048034080496d003d74804408020c004608000c10800265054a210042080065300d64480664825b00036ab752400ec0c4d7401720800125197aa883f60822627000b6482cc0800ec3002044800a08002f5080040f007ad10008080224b0061c0800618609400a03e09c40024081c14d00038480120801c4f10ed38800e13bb4400520813069001f98807408217130000a080180808cab00895080300801f0100b5f0800608002770a91ec801608950800081bf5380136080275f0010bc8074246e24002208011ef3b0cd0801801b54000420f62dc002c0316cc001608002574a9388802c0805aa100b6e080460807d750040a4809806098c008a0801949002330800604f094003c,
  0x805bd500b0c4803608011270023708002080170903949c802e08020290179d0803008017ff1127d0803e0821d150003ac803a08002cf118200802069e9c000a80805107001430808404e9f800040800455004620811c0800e1d01082881ba08003c700b1e481d608025f9028e88802a07d29c0010080160f06717c801408057d300946480400800419b9eb84834a1c0d9802da08260f5000eac800807280c0010080124700ad94803808001d303d5dc801208031a904b1a080600800ceb014720800c0818a8000a08021b307cd1c800808007c306f95c806a05e4d000a8082ad9f0002408012080541900c2c480020809a25001d0880164e947400320801ddb05a5d8807e351e5c0034450a2c00aa1aca100048070cc0002254f24c0174144e3400900ef70c0482080a70f00269081e6c9e684001008000832a3d5c807a2151d00024164288002203138c00064ae00800aa,
  0x801d7500094c80f0977e6c000a0806ac9000438800e08091f9001a3c801c0423fc00780801aab06fd2c8008c001ac007008003a92baae48050080d50b000374845c4fae9c006a7f11a8001e08f874000e07a54000de080023907ca748048499534001c01e38400480aa1e5f00000c800608184270006608072083db5f00045c80740802c2f0091f480d60800469003348801a6dca5c000c09e0377000014808e08036bb0048c0805c2a61180172070d7c001a08000fb4628f0800a08001510350ac8068083c1cf00004c806a083607f000528800219903c00280611c400120864c00008080025f011cf080a008041bd0008108036549c8400b4086c44b000084803222ec58012a08233710003fc802063b83c0118081abe500207c80420801421001ad081ee085c29300016c804c0800c0b0568d480423ac9f803d408005179967f0803a080028101592480327359f8002e,
  0x8002cf0800347007c2900ae08190930004fc806c27921400fc5a1f1c008208018df047c588030080103d19b4c8800c08005277b9090802a0bb80c006c08010fd0028d4807802facc00086290bc009457195c00068a843002c00285b000881995c001be0801a69015554801c08009590027e480d2080028d08005bf009439003808259d30004e882343e09b0003c08012df019aa8800a02375400c00801ead04239c803e0802dd300c30880240840f27000040809008006a300dd60805208084470004148072d215a800740254b0003aac69d40006080e6090009f080560818ded000134806001ae3c012a080015b020cd081620800ed101bcfc81b808c217100002c81fe081bc710019408106080289f03b3f4804208019b50393f080082c3a200040080025f080067f006a2100120e0a240266080230b0b1d1080280800329018ae0806e080040903ce8c800a6a899000380802d9d000a00812a0804f4900d7ac8020,
  0x800679046770804801f0e001940801b910013788144080121f00bcb0811203b70c00a208021c10780a88030832578004e1de6ec000c03189c004e0800e4b04639880320391340030093d5400d60800fd9002808844005a1b8006c0344b0006a23ced4002c074e04000c080946900b73480360800dc949cc608028080219701a67081142e795800b60800c110e655480f60823845000070803c6c1b58004c080046905f40080324f25ec0040080004f08003a906b06500200800de7009c2c804e08006d90ab5c0803408013873f6df88014087805b00005080280801b730879608084080025701ffc88066080671f0012e480ba0800e95066a08806606ee2c002a1981080018160f380050c64798002820581803ec080024b080037100c401006c080004716cbc8808e08097330060848008b9350c001802e1fc007c08023ad0cccfc80d8080026b0d5fcc8102a25ca00164,
  0x80004f080025704b925003608008db00274880144f6400001c60c2b800300801da50117d88002080035940c19c8058080365900bd24853c33f46401ea080092b011e68810888fe4800300a3d88009808e0ce70000388004079440003e1b4aa40012019de00028080215b0034b0801e08343bd0000fc80500800fa10b09d480225b51b0003c040968006e08003cb07625c80c0099cd4006c09f5fc006c02040400160800065031e00803808164030011f08010739e90002c0b073df00000883de07b22c01c2040408019e0800acf00d09c80a809d33ad000014805a04bd48001c080017b08f820804808003a1007e90806e0801021001144800a080161914e1a0800c4993680024080c109000180802a08001eb04e78c804807ded4003009c05400083bfbfc0004080139104e36c8012089d0000300800449035e208006080009508005fb03182500240806983003bc4804e,
  0x803aa90027d8848c01fc5000d8080119b07fda082ac519f480054080004308d8a08002109d84007207148800302afde8003c0800aa9018ca0808208015830015b4801408006bb00b18c80240c4f885000004800608128d5002020804608008ad08c31c801a08002950407e0802a8463c40012126038002aba50240012085821d000050804808005178bf460802403689800180801fe1001678802e0806647015f6c80740812983000dc480407bda4c00060898711000018801a087b08300017c803c0e78240004d172f400140800e2f00239c803a020f2800780aab0803e6080f3730018c486302ce294000a6e3388000eafe6740046080003b053eb0800e07bf4c001e0a1a08002401aa10000aa33bfc003804ec4c005e14df90002a085ffc500003c804a09875800040800175056b208020080ae8b0015e0802808000592384d0801e,
  0x80092b5f1204826408007570124448012080166d000a8080480801edd11085080020801d9900d6ac800608068110075e0801e07769c0006080008b0bec7880ae0a2614001e0801d71008900800c08064430023c880180892b970000b880a801db88008242e1fc004217cd60003208002bd0230fc807c0800c0b0313ec801410dfd4000a181ab8000c4b9db0002c0802e2502fd6880180a32080016080238300d56c80b04428340318086b8d9000094840808005cb077734824082489400160804bdd00fb10805608017410011d48010080047f649bfc8012080152b00324080a2044a3c0030080031d07665c802408c16c00420591300014080840500c8f8802e038e14001426607400220800ce390ada0800e081af8d00018480160f47b8000c0804b13008b808012080006b08000d30ddcad003c059664002a08087c70007b08080080001f0aefb080840801639001cb8806018e2e80070,
  0x214c402f40800e570024a4807608000fb0f3558807e08003550491dc802408024f7003624805008072cb01034c811808001155af3fc80f802882c000a05d36000185d6f9000140802f290009b880100809ba10001c880200801591005528800408580910002a080420800a1f01908c803027bf3400380e3b54000a0800f170014b8807270caac001a08042190473e0810231de0c002a25e75800d808004a9003958855221f29c010e08dbc19000068800c0801421007400805e0a7c04002a021ed000200804969000c50806c0824439000c5880160cb67c0024080025115429c803608001c150d348812c0801df5016860801a08002413295fc80040752dc00142254c400820800107023cb880441000067244a508004080be5d00037880a4080035f255220802203b46c0006080051702c670802c08097a50047f880ac70f86000d801ae50017c08013f301b4188388080395b004758819e,
  0xa124580018080293f010098800e080b311002f5c80361aacb00070b7951000aa01bfac010c0806c8f00042c804263bb20002a081412f00012c800e11d170001202e514001c561fe40020081b2a5000094801c08012470044ac80142e64a400225c6df0000e0801d8900e74480460805bf101f4e880b40422a0008c719d08024a08009a90017f4851808001df042d0c804875074c007805323c00480814c5f00112c800c07b54400e40fe774000c55261c002e0800133015720804e081451b00383480748652ac0010080ff0d000294803606e1f0004216911c003e0803145002750800a0a8d740048083e4d900008480740807fcf00b75c801608189010005e88014027ef0001c080004f08001bb071e0900b408436130000f08030376290004a0800eb70270dc802e57c48000680803f5f012170816e1eee4c005ac77620038a,
  0x749ee0003c0285d8001e08035c3000d2c802a024918000605b734001808001611566b4814015416c000447418c008c51e32c002808005e700488480840a97040186049db803ec100000bb8f40080040802c87004ae883de08014b70322ec803e01fcc0000a0c79d400080800ad900bcb4801e08002cf129320800c087309300002880469cb904000808001af02a9dc8022082459b000198801e047844001a0aee83b000008803c10000c702b180805a087bcc700010c806602800000304a46e000041aed88005a3708e4002013523c005e087bb6b000108805601c9f40042028a78008e080064900b88c802ac41bf8003608000df080017b2ee1ed00324ade7800461ff50c014c0800313503c1480340800599006d8c80740800c61012ea4822802614c0334861d5c00c80800e9500b05480fa08001512bdec880663ec724008a,
  0x80928d007d10800608030c7015a5c800e080030501e718803010003c704e59880220a086c009c080125f002ae48104080281f0009ec80dc632b44001208ea7250000188036080217300071480560801091002870807c025578000c0a710000a814b5f00096061d34001408025b103970c80600cc134008e0801583001680804408014e300392880dc5013c0033831a2d001ae10000b501f14c802608029e30050c880340815ce50000c08048080007f02b650803c08046a9014c28800e9599b400060800833001c90801e088306f0000748072149bd0003408000ad28cf0880200800fbb1cc19880761381d4010408026cb00b1bc82a6d4d478001608007e100ede481d05ac2e4004208030bf001748802a19b35c000c4bcd7c001c10215c00b024af84002a6fe1e0000a17cba4001208025ab007ba8800c08001f302de10809608000e3080017b012355006e24a6a80034,
  0x8308210005c0807802587000ee0dddb401b80c4abb100000480120801a17064be0802a080033b071504800c0802239075704804003662400fe01f2880412987744004a08016d900374080540226d80012080008901ff54800409412a500000c80b40ef724004e4cc1e8000645cc3c000208115b10014788016031c44006602b860003208016e501a30c800608001fd02ec70801e080406100b23480220801a4d016d70803804ab00006490c9780374083683b0000708162082637b000074800a0813d8003661cb6c000807259c00d02d1314003608b3b0006008056150003f08014080f0350000f8802a080071307167481060800515279a3880120801e01005244808a40e5d000d408f4080090080169700423881540809fa3002a008042080276b04563c800e0f92600006080139300170c80d20800ef91b28d082100806fe9004fd0800481a278003c,
  0x80019100a21480f603dd200124083ff53000258802009fd7f5000008813c0a48e0002c049d980016151194004e08023510009c08002080078d0028348012080ade7004978801c0804b650014a0806623facc00060801b91012d0880540800427003ba080b008003cb005b008006d7365c00286612fc0024080006d0a3ee48066080534500f27080b60cacf4001e080a65d000178820e080623b00065482340802a89093cb4801e0800e3b003d98803008006fb00691883ea0f8d9c00560800347005f7880180819f33000388801c0800025a612e080020a3ff400180802ce30009f4806402afcc00508800340040064e8400060ec1d8001a0c4fb4002408048470037dc80784d74fc00a833b824003c025d440018a3ecbc006a77a180006008000df080017f01b9c100320814ad3000784803608181db000290804208192a7001d2c802e019b900032646edc0036,
  0x7737d800720800a6337ba14800608000a701b19880140802443088180800c08043c70029c88052080037302b7ac809c34fe5400aa199358001ca83600002ab25ad4003209f038010c0842ec90003308006290214000e68007800060800d817585248018462614018c081ca69000acc8010095d6c00145b4c6c00a2aa4e7800106d7bc800ea080031d011ed480f808024d9000b2c80dc06a2fc0264049164002413c1ac03da080b6a5000e78800487a740002a080044901bb34804e080011501c5f0805c08008a5033b08802211f13c009e14df68001e08013ff1bebb4802e080007112d80080500800d3d012620800c080100f2572b880c6080263f0038d480820835017000228800649bf6c00440809f9100b0fc800aacb9900012080004f080014b1be2d500082b426400fa23bf3800240800fad046da080900800a610367808002080178d0009748318,
  0xc313c4001c081023d0008f4805c06c41c0058080064d052aac806e0803a03005c6081da080cbc3006e6c821001d2f4000a5af8e800a4081b03b0001f0824c0802f0b0026c880a8372d780144722e40002268088c0074080319f01d75c802208074e1000c90800e1ed114001ecd51a800d2085e7a10000948016080024b00aa8881040808cc5000860800a0bd324003ccb1d5c00180269f4000c0800125017afc80122e2f78003608050fb02b29c800c6cf39c004a08070f901ddb0801608000f10800371033cfd00300800d6900afbc800c02f634002ad73fb800960802ba3034e6c8048080015d08002a102634d000609795000300800a67026b5080840dd568000e08001f709692c853a080aa83005f0881b608179b900161c805e253ef000321c056400400abffc002a08023bf01e8e8803c0800241ba5400803208010af0d0dcc803a08000c703ca98802a0804f1900396c801e,
  0x826bc70003dc80180d5a0400240867163000134804c0800119080067f01557d00680b8fed5000004813608019ab03475881980aa1d802226d28ac00184f53840044081789100017c8040080ace70063e48006080016f326f408008080097701f730800c08b8f800d2080074b0026fc81da0c1b400010080bce10001e080a8080018dd9c3b080aa0800f4f00b60c8142080426101510881a611e574006a0800815012be88020081d0770000c880360801d8715955c801e080044301ceb080722991bc00040253a40066080c1db0007388068059558002aa88cd4007ca49694028e0802da1007380835608002091112bc801c08100150032dc801e2477a0002a0a1394009c0833041000204801a08002930108a08004080179f040fc8802a338b140026128ee8000a1cfca400a2280e6000303ac2c0000c080049d0057a8802c080061708006830042b1002e035f34007a081ea390009808012,
  0x80a3a9005eb08036714dd40024a9f59c00500800de50db2a4803c49d19402e84428f4016608024f70033a880b6081042100020c82b27fa93800060804e170222f481cc032c1c001208003d11ac3d0802408024d906c948800e2e9c4c000402b71c005009d6e400e20806fd30017a0805001e380004c0803d750005888024b987a000200800713324820801008250870000c080180800679002970804408001fd080032903dec900160801b83008154802408097eb00048c805a08003fb00b16080321c56d4006a115d8801be081a07d00035c84b4080287500af5c824004b474000804f74400344589f4003e47113000580800a972d3a20800855e610002808001f75ec74080480c05d0001e08000b57b80048002053330000a08000bf076794800202a62800125d7ed40034081c60f00009c806c0801a210049ec80020800dc7002c3080042c40780092,
  0x804453004fb080900803be302ff10815203437c04300803871006eac81d454d17c003c020b2c001e17d6900006183e640020080018d08521480660802b8d03bbe8800c0800a676b4160802808007b50943b0801803daa0005a08004eb002cdc80024d7b7800220802d4900180c8024080187f00378c80440e8484002421f43c00300800065496c94802e080101f07b030806611b7640018180000b1bcedcc08cd0f8d401140803001002684820a08001fd378940814a080980b005fec85440800ef90aff8c8044087b75b00002c800a081d93300019880ae0be1340006028f200020084233b00046080544caae8002834e4980044080025f0471a080240800d795966d8802208103cd00018c80122b7370000e08273b900032c800a080f6970001808012080183b033b34801e08007cd38f760809808005cf190f108028296820008a05223c0002052888002208a36eb00009c802a,
  0x8079d900b2f4800c08005950148ac80040802f7d0215048024080cec9000f3c8102080312d0004c8802c995360010008002ab00bee0819e08120790000cc805c28a534004e08003730a2e50819208aacc050a05b61800065da19c00160849a6500006080500548c000340800a8b002ef8804e080049d450e048002279ba800283070f800440800e570bcfe0800a08013f3014a54809c0800125014484800c080281b01db8c80780803cb505de948008080bee70001dc804608000f10711f080201ca890000a02259c000c6c6474003c0817f21000ffc80a808004cd02a51c80120802d070008b88024081430b000bd08030086adb700003080380801591001100800c08081800480291b80012034b5c0022100232f0126f08024080142f366ac8803c0800029080019118a291000e080029308ea54813212a57000e405c908001625ecfc00260800df303ffb08046073a040018a88bec0012,
  0x80038f008960800a6e0574006802311c002a080008b08000c10a7d0900180800257080038b01ab19001608259cd000384806c081146100018c80de080022331765883cc30ed600170cd3ac00360080a793000400806c0800e6b00bfc8802a01a50c00180805345001c9480400800a3d53a6cc800c02ad2c001a080092b0a863880482621c8000c049810003a0802b550078cc8014c3a22c002e02f0b80066056ff40030083f50b0001d480cc0803929000cfc804202a930000c080b663006018805a049a340014080078b00c88c805e08007f703114080960bd864000e08000a30229b880724ada0402ec0fa71c0080ae0004033a103158011c02773000520800095037e248012080024b08f5388042aaf454005a080cb990001b0804e08ca9c0002080346d012eb0801c08008a501819880081179e8009618883c0018429a0c001004a4fc0044,
  0x5c8f9c00400802fb300075c801e60294000420803ed701464c8074a5a22c007e080299b00192880227dfebc0012088c15b00009081280811ecd001660832e08003b900e4b4809c1616dc002a31fc6800360e9c4c001408004430ea43c80040803ea1049adc8092081ef8b00036880240800313741ad0801c0800aed015b8880ae08029d5000b94815c0800641063c54800208004eb003ce0801208265d500035c801c080668b01b30c80420800ae534e4808054083d3a900013880183b0d7800560806da50040dc802a166f48019c08003fb008c10809608000c10d72748314034cc40328080701f0014f48042b8e5b8000e080011900d364805a0336c8005408005bf004930806002c2d000100d0ad000146938c80010140a78003e2fc26c0024080891b000964801e08025b100b63880b43cca4000100bfca0002c08017ff001cb8802e742014004a08361ed000238803c,
  0x8003fd133bfc8048080060d028ca4807e12e730002a0800bcf852a8c8018045ffc001205e75800441884e0004623b91400307df3c4002490594c008a5750b800240907c630000308014071cf8002a0801ddb004934804e71627800700800329051e28806c08052c3000a808018057ed0001e093f84001e08506510000a8801a080169f00145c8082ada1e0005008013bb002e00808268d36c02be0808e1f0007808026aff97c005208002330069f0823c8f678803040e11b0001ac07dbc001608066410014108038080582701fac0807e0226e400420800665b1274080c605266c000a080146b1297e0802c0bebc8002e0f9cb400060801e950d062080080bb1b000645f2e7800264bdffc001609461730000308114080526100ad88804a14548c00f019948c01cc08023ef10f8e480a8a6d3940008,
  0x81241b0006e4800633385800200800755029b88801222a16400c6080803f0006f880160878ac0026231b00000655dec40022084f271000030803e470dc4004e0803121004838801808006c51974c880128648cc007008043eb000c84802411c43c000208007db064f78800c01c400004e08002698eba0c803c33c4e400300c6bd4002a08010a52faaa880a21af62c0088234c240014082905700005c800408016b501335c805636e9d8000c08001854ce5f081201365d00018080017b03478080300800a990357a080a8561fb00016080007f0a1cac802008005650c5c14800a632550005a02625c00aabeeaa800c00a0944d000008801e0816a8100074c803c1854bc030021f2d404441aba2c004608001010800161052b0100140816025000748806a08118ed0004ec800c0800a3110860c801e08001f7268cb08048057a20003834fb70000a,
  0xa9677c007e4615c8000e05db44001088d9dc00680ab424006a01c15800140251e0004c7074480008080050b006cf880460804c99004674809002357400740809af30012bc802808032f302115c8024080586f0108e48036080033768bce080180800409080010803c0203e8001e0802ee7000a448024076bb400380cba00d00000480be08015d7009648806208004190228ac801014ea9402e408af44033008021590073cc83fa1de488003c3124b0008cb6a2c800840815d9d00283080060800f4f0500b48004097c54f000024800801dda4003a318cd8000808419d5000478807008002930800511008fe90012a2c6e4000208004d50044c08012080392f03b24c8028080377f0572648032082625d0008a880460800b23024174801e68dde0004804cd10007208004cd00fa44802c13050400282d8ba40132080399b010aa0870808ad94d000090810e,
  0x689c000a202285c002a0804e3701e2d880ba08004439df10c8034083af810001d4800c080013d3270cc8078080082700489c80da5b10f0015c2009180030596a68002e08864af0001448024476cc4002a100001791ba80807e080001f0810e480c85560dc044e080005906c138815c376da0005608046e500406c800405e0d400182ddfec0030080002b0b886c805a080571f0025f8803e08065ff01c5ec80160800097054900802c0803dc902ff98807c1b8310004e10000290bc73c80509549bc000c080cdf70084ac800a1d6c280012080241700227480120c8400000e69e33c002a08336430000b080421f8efc001e1698b000c6084cd7b00029c80f403d05c011064e6bc010035b3bc001426cfb400a20800f590ceff085e805f20000ae1e1b4c00103ec004001a0804fb70010908004849a38001e08018ad00117c8054,
  0x1a8f80024080026b10524080ce0da5c400105b7fac007a08000e354f4308030019e10000c08003050800329022139001e0800a630020d480960898dc50000708048d5d8a0000418a96800180807a6900067880c80801051007a18800604415c02ac0813b79001bc481ba080010f025b00802608075f5004ab4801008000c108006d3020125002430b55c0050082cf35000274802e080ee490002d08002082c5fd0000a48012a25af8001c4c36b0001e1ebde4000203f9d00078080008916cc40808408007edd53458814a03a31c01d20800035184c80829a080023357f3248012091abe9000018800808309410004d88040055908005035caf8005e02378400180800b1100929480260321400012088f8f300009480820802291080058805c08002935475e0801c21cf1802cc0803e6505abf0806008019a9090f1080280f780000201fa0c000b408002b3382ad8809414343001b8,
  0x594218007c10000f10b7ae0800603489c00b40801ddb000984803e0800e6b2749d080400801e07000930801a0a82b40052096debd000018803005e99800c2080489b01d20c801e03f7b8000408292c3000090803e08062410012ac801696c5b800320800d03001ef4800c0809d2700610c80280800d8d006084800e081dd610003e0804c0804f090141a880c6020cdc00020fa85800760802da10011dc8222080658016e08001e700839480140803215007b1c85921291200014157f48005408045c700319080120eff2c00060db0a000909fec80003a0801d990aa154801e46d43000020802da900194c801e5dcbb0000a16bf3c0006080144500b79080ce0813e9b0000bc8024080006d14baa48034029eec0012080003b08003df057301000e4896a4001c09819c001408004074369cc80100a2038d00000c8002249be0000c0d63e80096028f7c000a,
  0x16f8ac0052712050008009c3b9d00001080600800025146c908054100003d041f08802e08002a5078f84802c038d5c004208001a5036e508036099453900001c80187c516c004e0e7b08003a340974007808025e10269dc801e08008e12008f8802a0800133076494802608044a10018588150080016731e1a8806a0800d2d1842b480a201e84000020e36b4008a08047cb01fd78834e044f3c00f609d72000100801c8104a1008080400000208000a39429a1400a084c73f0002f4803c08012732b5eac80020800f254a7950805401e03800400800251007578800c068010004e0800a671632b4802a03a5c0006c0803b89005ec880720800191080042d00b3f5000272548000060806d7f00940c81182e47e400300800f43017a2480983d5824039c053ce4008207f7580006197ea400480843ba3000054804804098c0008b7ab64001008001cf42afd480860fbc30027c,
  0x8055d9000a68802417eb600012080156504a424801ad006480046056cc4004808006a32f2fec809835bc64015c080092f0753dc865805e83c001e080009d597ee880b00287a800580215b80018080007f03c7c880500537b800240aaf90004c080039718ad88801e080028302a2ac80360403500036080fa250015fc8006080023903ad888014510a70001092b290003c0800269011e0880560800c0b003124810607df40001aab8134005a0ce938003608036ad033d0c802a0803a63027898801808039ef001bc8800a06755401e68a2778020606c97c003c6faed403940800e6b001adc807802c424000e0800f29001610807e7862e4004608000e3674178809c56dd5000080801b6b002900802421daa80034081ca710004b0802cb9574800283691f800248f75a000300800313014700802a081dbbb000d5c80bc,
  0x80077903194080348563f8004a0803dab01670c81183d5ce4002c080065b0bf30c803608f414500001081360800f0b06f09c80c0080098502d26486d2080260502ae40803c3397f8001203bc4c003e2f83e8001e080010108001af08e4a500ae0801aa700205080046b2ab8005c0543d000180800e4b008260800a2473ec0062080701f008558805a02477c002435369c0040080009508002870afecd008094e0bc005a08f9a800228df0b400060800e710062e8803c08000356e5b9080202c3cf000340845e9f0000a881aa081767d00272480320ac67007f0080c89500105080089a330000581666500002a383ec0018073e14003a02605800060800fef0015e4801ad69438001e0d57c4003c02b10c000a0802543000de0801a084cf910003ac808408bc4c00960801d1b0bb5b8800c0972a000180bf290004814db60001c,
  0x859440003c243498020a0801733019fd4848008002330a1214800e08789f50000388028937b48005c080004308002e7110f3102565a5184006601f338004a0800a6702aca4807e081abcd001ce880481bd418000608003c7006ebc800637c7e000186f1690002203873c00b008023f9000bbc80160db060000c0595c800069a887c005c08001072bfd548012039e60009608225c0024081c8af00025c806c5b4c1400520242d0001e031cd4008c71fa7c004008003d733fd2c8014080585500e404804208008ad03a490807c13dad8002c07e520048004066004180805579002610803c080ed950004688008080665b01d8a8801618501c006c53a96c00200b299c001c080005305175c803c0809cbb00119480120800355016e30803e0800eb713e05c80040803ee700051c8006080015b0c6fc0800808021dd1113b0804206a1840036,
  0x80096b00279c80140800c9d01f414800a080103f0152e88026b34c1c000c2d3584001e0800c2f01d3a880900605d800300800bb70569a880c6080341901cf3480120dacf8000a08008230513b4803c8abab4006e08002c501f690801808002b3240740806608001990bc4d4804641dc1801141fcd40002c0a2d88002208282430006b4806e0470c8000a5a6ce400380802b130057d480360802a9d06a3b880ca084599700003c819891fac4053608003130087f880060801a1700232c80180802d71002794807e493d9000281ddde00020080085d005320808219475400c008002510108cc803e08ab4e5000020803cbef9e8000a11f4fc001a0802a97089120801808029e308ec308004638a48003ec81e3c001c08108eb0004d480cc0662dc005a0800d55004bd88008080017f0283e8801808003d108baf8803a047dfc008a08003f50b6ee0809808005d5018cb08058,
  0x8000a73943e080240807e430015188020080079d0055d8800aa50b640008080002f1f33e48034084dca500009c8096762c60003ccb23c8006e08001eb01fdcc801e0886f0011808e0e001e81170b000460808af1006414803c0c5184000c0812e050007148008080059507b0d4803008005110030ec8040b79054003008000e505b02c83ea8352300038080076d8470a080ba08009eb00a34c817a080161500711880288d0768005c0676d0001203bd340006084b1ff000040809667f9040124080ddfb00533480260c1580005e0802795002e1480423a9a40007208009250038c48012d41138004485fa500004b81a18001208038a70041dc8012089a60006e0807f430042c480b4022354002a09ba28002208030b903e7b480329e31e0018402c208057804a42800c41a9e2000928e0a8c001c0804c9300051c8030,
  0x801da5003fa880180800097080027701c2a90024080175d22dbe0801e123bf40026081e3d70002788132081a9ab00124485b0137e74000608802c7000078808c0802c2f00a2d0800c081c5ad0007e8806a0800f170f678c800e08043a5001ac8804c0830035000090801e08024bb0068f48050080062f8fbd548018223bbc000678b878001643dc1c000c5af1d400328cb7f0001002d93000ea8e857c000c080156721cbac808a1061d00024564dc800a208000b502da14801e019848002602448400ba0d6f7800724043b4007208063670119608228080074500a8d080a8080009d24c10081320295b403240802e1f0004e4800a083abd70000c080069136a4001877cb8c003e4f19f8006a066d8c008436ab6c00a8050d84002608015cd0274f08078081f9db000860822c0ac998000608000710ffbf48048080011b0c3aa4803e0312500028,
  0xb6839400820805a7f027b70800c0c0be8007a08006a1069b7480522039400074080007115e34881980a1536f00000882eec44434002290ff18008c29e4f0000c08bcbc700003880101cbdf8001e0801f75039c9c80180800c5b47c0c480301a3bd400420800c6103ac98800c03b790005a08060bb0004748020251e3c0088097c20900000c80fc033d7400860801f1b06392880e445ef00001e08012b900f274800c039064001c0804307002de481100827dff000d7c847e08009e300181880300706f8000608116f30004bc805a080032b044448800e5bcfe40034254bec000e080009508003df01b8f900841a47d0000a08001cd080028d06dd1d001e08061f1008ac0806612095400260800059080009d108cb900360346cc001c08017f30a62cc807e08062ff0011b8802cd598b00078026cc0007e08018b303f0448004080013902841cc0560808a6d002ef08066028b7c02b6,
  0x81eee30000c480368aa798000c39ca60001c0854bab000048808c9beb70003408032c9079f68818008016e104ef1881c80801a2f0019c88008a39ee8001e9de8a40046080128f01b84080380808eab004270800a3053340014095bcc0036084e10300009880f608004cf05c05c80241ede9400a00a3a3401ee08008e90def2882348e7d1000540e243801aa0867dc007e03f148002208027d1039ccc807208001cd080058100d411000616ef0c001e080b8b7000e58808c0801a23006df08024491f48007c0634b000144ebca80010337428007810fd2800361c347c0048080102511f79c81b203bfc8013c03d86000900800fb5046980826a01c31400060b30a0000608010030053f4801a08001bb02cba0800a0932c4001e0802ee705d1b0807a081016b00115c8012080036d1696a8808440acb004268e94740018,
  0x8003df09af4c800a199ce000c20823e2700028c8010142bfc000e0800d790024a08060080026b0bbc60801e0800a7b00a2bc805203dc800026082ed2700008c801207b7d000422d78ac007608006170a332083fc0651d80062080a11b0001f48036027058004e0801a05002c5c80243ebed400400e913c00080807c8b0100cc80a010101c000208018d7000c40805aa34144006605c9c0001c0213a800da158204005e08003b302c2c8806e08010a31668748012113a880034080004f04a250803201f4cc00420fa5c8003608005a701aa74c05e4460a000b00859315000040806c0800f070861b881780b020800200800d2b0bd17880280ed468007a16f54c004c080052900fc9c800e0802ccf000bc0802e09759c061e0be1580060080028701fe7880020830bc50002cc8016080015d021d08805608000a7080020903442d002a089408002a,
  0x68e178013208009d906069483b808019b10009e481ac0a28ff7000014803008133730009a4800a0809ac7007d58803c112c50002c0803cd10011d8808410c4b0002e08007ed0079a4802c0ab05c0028083266f00008480122e61580050083f7ab0000888016080151100267c809e89edc0012a163adc003e086050005817afc0002a0800d1f004e6c804433b4f4019c0505bc0002c78a18000604829c000408010b10028448024080013d03fcb4801e043e9000f00800e1701df1081a6101cbc001c08707e900003c80181fd1fc001e080c4f1005940801e039834001e0818ed7000ee883fc08006d3b30070802623d064002a080363b0268d0804632c34c00140808119002f3c80106116c40008081460f002c84803408137b90013ec800ec0d85800cc3c8b30015a08002f50992c481a008324df0004c481126c8088006008004439a4b388032,
  0x8002a51302b481740adbec00b6a0405000280801c731ac760816a0801c090490048154080c83f000fcc801419d97400900809aeb00d13c808e0800b5137de8080322f7e5c00120800977003c98827c080024b247100805808022670098108032080058f010d84801ea6d41000822c943c00080b0dec017a076dc800be0801ae314d42c801e0814e5d0003f080180780c0003e2aab1c005403e1640004082d96d00023480660976c8000608025f701854c8018080e7550001448038080494004608001676c8e50847c080503f000e18806a0d011c00a808020c500447c807a0800dff009f808196080111501e294800c02948400140804a0f023554806a08001fd026640801a020d7c00060800f0d473600804e058d24005a88e490000c51d178009a3139ec007e080179f002238800275134c008453683c00c408007cd002ea48152024fd00024,
  0xa3068005c080022d4796e08054061c48003c99d78001c0080df87000300801e0803419003324800808038e303e1ac8052019ef0000c118098005608029ed00277480f4081c57900009c837a0801afb144430801032e29000140802263001568805e15f33c007208001c102dc4880960812fcd0015fc81628fd13800300800043080015b09af390068215b28000408000e5080028701a821007a077c54005e117bd0002c08010f331884880060801b2305e5bc800608002c501d9c0805404bff800720f4954001e0594f8006a944e8c016e0ecb08002a1ace2c00b6338f7800240800d690786408190080172302832080d2080066520ebe4833608085fd0001b080a20270cc0026080394d0007008010081c217000360800202b4bc000c080091d01982c801e0800a9301464880240802ba3086d4080280800b2d008df0808c03327800780804bf1001fd8806a108b340108,
  0x8007f7623ae8801645f87c002c080375d007f6480dc7dce5c005c08683770000dc806c08001b710ed3c807808004935d8f0c80060800773004f90829e0805261000324827c08016750069b484f40802c9301790c806409efc9b00000c801808001cf053a9c805c0800b3f00146c80120baec0000a0800f171330d4805007ce4c0042085a4e5000098800c080015b2bd3b0801c084c48001a0929e400221aeec00068080120d02c5f080a00853dc1000090800854182000040466c800380807507000c08804608007f746d28c80f8080673f016ed480d804563400460800f0b000f90827207b8cc0148213b7c0086080263b0016f080123b540c00046caa9400c8080d94f0010ac804023870400a203633000b4037668007852f008001808007db020ef88044080281f02e2a080b40802fb30051e8812a08097d90004ec8242088d389000020802426bce800040806209000450803c,
  0x80017f00eb14832a08002e712f5e8804e7ba59c00685715440024080b69f00272c802e0657a8001a9309f4000a08001af3ee590804a02c3540036080597b00e8f0803c3123e80052080098f005d84806609515ef0000188044c89ec00016080dd3500017480627b83b000ae8284cc006a78ee2004220a47d401140808fab00112c80ea1aede0002a082c5d5000064803a0803d6f048d68802c08000f10127c0800a0801091000d8c807e08002dd00969080680800f250c1d60808e0faeb4002602d058002a0807e7d00047c80120812973000e80804c0632e8007e08028bb0cd74c804e080296900e6108042023e8c000c08f992b00003c806e08fcc8053416bcb0024a08058ab014c4c805c17a764000a0801529006f9080140f1b08007008018c1031848800625827c002a080b76d0043f8802c2dc2f0001c0800d0f167bf8802a0d99bc0026,
  0x205e54002a3341a00030080013306e64080180800a61b9a8d0803041247003e60989fcb00001480ee0816f2d0003d8801808011a1001008800c923f40005a0a499d900000c803608035dd00bfa0801e0832be7000864809808007d34e9c74808403407c00be0802287010530820a0806b270182648050080023323078c801c083d54300005480f80802eeb0109648018085f33500020c802e9459a8002a080026501d3c480200828bc002e080069d0a4cb8800e23e61c00307b4f4c001c7a5b84006208001cd1b5a2080be1948d4021e96c9b80022081b6550005c4806208006a10035e080dc0802429089d18804434b020001267f5a40016225c9001740801c4b001578814008077e9000da880940808945001e0080120800b3f3327548002086a901000028803004ec680010080ac0900850880082a815800dc1f599001f4041d58003a0c0abc00d20801d950020d0805a,
  0x189d2c000c08007f7001f7480a80800aed00a35c80868ad4d804600800b1501d9b880080804b49001c888006080f3af00019c80160803f8b0088e0802a04f104003e08000290e905080fa08000e301233c807451bd14000a10000357e3ba0801408004a30d013880483807b8011a07cf34024c05f534008808ff4c00186d676400308114c4004e455ee0000cd2c738001e09ca2c000805b18400be24d50000420872ca300009c80868863d000a2039fbc03720802f45006b3881c808007450041a880cc1e40a0000a0801df50600e481140800c83329004801a359c5001bc681a18000603d54c001c9314dc001a11ce400016080d7b30031ec80bc08f8e6f00004480460391500006a2879c003810502c00483e930c008e08012b508ec68800608181db002544807808001b70dc26c801e0812e770000f0801e,
  0x219c400780802cad002a648018083d99f00019c801c08000bf39c9fc80aa14f0500094100038004808002390072d8824e081564d00097481ce04af0000ee080303b01755c800c0803d2d02784c805612be60001608005ab08703c80200f87ac002a846a6000040800133018e88802a01f2fc00c62f4918001408005150111d08004bcadc8001a081ad4f000134805a51896000343014e8009668be24003e094173d00001082c4127ac800520880f27000084801e7048f8003e0800fbb16b4c480940803091000da4809e0801d41053c7880dc20f2b0000c876f48008008007732836d8809adbed8400d20800347014e208252080118d12411c802a04be8800084c80f80082080089f0021e48038080167500228480cc85736c001608008cb0203a08014186578005817ea28002c463510004208005290095a48052027b280096,
  0x2789403f0ab4d64000207666000760e294400320808641001ff08006080015d08005d5014b35006a141f90002c0f9928005e0800df3010d94803c0802ee701b3e4809008093dd001b0c800c313e0c00da0800fa101fa48807606fc840032081cc330007588174706b400052080890900c71480c608071c900027080b60806c730002a481a2188d6000060800eb90591fc805c05a76c002803b6dc00080801da7000f4c8130080019108003a90240250014648f6404bc0847be500007c800608be70005201e714002a1fe828000e04cbc40034080010d06cd2c800c0803c01002c048042049c98001e081e5150014c4802c07092400520805dc10073208026c08894006408220e50014ac80d208002a119c7e880380800139012b7880880799080012088748b0000548042080044901a28080909f9f60002a0ba45c02ea918e08002208024cb060e94802c,
  0x8000250d6b24809c0759fc04d403d98c007a08000a308003a9043b11001608011a1002964800817a52c0010080017f037fa4805012670c000a08009f5068e80802408000e3011628805a0800043437f9480320811c770001a08118192bd00038100009d03fe808034080135d008dd8801e087f3c90000248044080109d01b2748274080631d000a2c800e1100b0008a02ec0c0076024390001a080c37f000194805e08009434d202083081a4fb0006c0947d8018c0422e001300802635002a0080120801855000e4c802608047710004d080600546d00010080306700069080305f013000180800e8f1145a0801e080139f0de264805a080095500495080240814e1300013880c2080d1b1001c64800c02260c00040bc6dc008c0801bef129c5c8018c6412c0088081ecaf0003b4826c09a7b7500001c800c08027c10d3004800c113b3c003c1346e40226102060001e080002b08001bb1ff8850030,
  0x80009506a554819a08027af00235081d804c74000200800445003680801e08471b5000074804008069a30173c4803601bf480080028ac800d039f048002408378d10000908008046ee00132cacd74005a0ec78801969702cc003030bdfc003c0800a6f04281c802a2f6df0005024daf0001e01e5e4003a0460e00042080080f0e52b4814abc2e48015601a2d401b2038438019e14719c005e0800679015a80801e071ed400da0800a85001db0809a1ff4f4002c080023b02299480240804681005c0c800a02be780036080071f01dc1c807a08003971bbf4880180486f80058b3db8800da36649c00940800595014f4c800e94d29000460800be102a8f4803e080112704c328801c35e410001a60d474000a171b58002008003c701efc8805e1389b4001408003e5009554801e01cbf80112,
  0x8004a90035cc802808009070034d48072080002f080009783c6410050094a925000020801008009770e1c00816202d534005c0a3f34001238d4600048080b6e30005f0804648e8740044080472f00b44c80604e452c007c080006b080059304961540aa0800043a2b510820a0800f5300a564830008021af051e5c803c7e4fc400ca08002ef1bf3f080140803209065798809a23117400420802b4b006270800c28c03800021d4f7400b20305d0001e0801a11007c14800813bf6400520456c0000c026b08007209c3d8700000c800c08049690011948020080e9d700012480582b2384002601e3b00060041810004c080118d397e48803c080ab4d000d20801401b508002a08116e700098c826e080539f0003d88152080539500032c8006080050301b42880221668b400240efb2c006607bfc0003008000490ec760801a069364005408005095af3a48052965820001e,
  0x80006d0473888008081b1cd000418803c080078b001dc0801e0802c57014a448024085455700007c8004a3da84001a080135d006a008078080033b056a5080b20976ec006c0800257080035b00d41d004a08eb1d700004080180800fd1110ab080240e9af80036034b7c00cc08004eb002f5484de0815f23002b388024080064d008c40805023bca0007c17938800600800935054f48802436f4200050080029300cf80802808029ab00069081e2064dec0138081d9f50002b4801c0806c97010bfc802a080b08d005490800e326f8400900ec764002a080032b96a0608004c017b80060091a853000018800e05b4a4003c1da3c4002a666a7000820254f40440080219704228c80400800c8300c3e480660800de50136e0802c080d6c30048b88034080006508002cf07b66100120814dcb00018c8042593d480024080094d7ed830814c583fa8003008001515a94e88012080307d000ff4802e08002090077288122,
  0xb8db40082080217311cbb080a808000ad0596a0802c02b07800180214e8002808169cf0013c88090080061702755880aa080637f022a2c837c4dde7c001e2b57e0000e089184f00001c8006471fc8004e33711400960e66f0001203163c0022080b8d50001988024128f40002a0fb13c00de65d9300068619e200040a48f20009c08001af08002ab0289090084080abc50001e080900802303028f8082d808b0d0001c1f42080020125ee8000a080ed790022bc801e429dc8001a3ea06400840c727c00641aa39c021c08041cb02ba3480aa54a44802fa083413b0000a48034080075100d914801808084410004148006083a6000140c9188002208045f500062480020800f671fb8f0800c021c98002a08107630049dc803c08002e307433c834608000c11b2a00811a06bfdc001408003c704c85c8010895ecc001e,
  0x1991c800040801d210102308014080011515f4d8801c4d397000060c0d2c001e0803457000768809008059b300f6d8802662221c001676f0b0003c3791b80042170b5c002c0fd3ac001c0802a2f00d0d4803608000c508000d3349459002621968c00160e8320006c9505c80164d8fd0005406cba80004e0803a87066ea480040800c8900312c80a80801d71161d3c8030080040900846c80120871ab30000a88002081de5500033480580801ec1003144802a04fb0000b609721c001c080d93900030c80141258cc000c0801d8900a534802e1b75c0002a7c2e6400f2342e18003408080210031e0811c358378004212ac0400b2038a0000060f654c00180926c40008067ad4000c1db844001c39e52c004e08001998bd958800e6bb8bc003078355c023850106c0132b8f1880062,
  0x805e7300325c800a08016cf00f4e0806202c0740012082e20d0000f8800608005270b0ce480120d0568001214ed44000a04b870003204a45c00180800d7900391480060831a3b0005508004080215b00bd7880540806cc7001440802401e64800120f34a4028a0800c9d062a40822c0ebb4800063f090c0014080096b0084f480060803d43002198804e08e26ab00002c801810c3c4003408023a700336c807e085d1bd00007880c80825a47000118849e0359240006367b20001004f680004a07d3cc00220802bcd0019388048080fabd000138801208038d7003a44804231d070002a021804003e1268e000340879dd70000a8801e0811ce9002c1c8024237c9c0068080070901535c802810202400e405a33c005c23e2dc0198080015187298c804c0337a4002454f3cc001a026e30002801c9800012080008908001330e0c950002,
  0x67bf28002e027a2c002c0bb754004209b03000300801ecb01b3d0803408020b90044b8803c08006793be7d080080802309065c6080a004e1e000620806c5f000514800a080097102f8c88062097cdc0018080c46f000fd4801e0808215000b98802a080010f031ec4800a0801517035190809c08008530217c8802c0bf92000a6080045503906c82ca080006d08000b503c901001a671fec04e60801105022f00801008001b701b4e080b608245390001248028027e7c007e080062304a92880a42e1e60001c08002e350d6d88018080191b018b58802c0803acd03fe208054080491f00d748806a01b8f4000c02c4fc000e1afab00030842e9000060800565191b3c80180803eb9007f54808a086ecd70001408004047a78001e0801e4f006abc800e01d02000ac0820f89000258819e1260fc01b80812a870011fc82100656a403d60817e390002708108025980000c0804dcf013128807a,
  0x27c20028208081bb0002e4811208001bb08006d90124c902900805999003db8801608003f107629c801a123148001e080686b00b87c8010080122b0b838c8012080074bb82b88803801f328002208022e106c6b4801439e8f4001c08001eb00a7948036036198001e068f34002408008cb16d94c8020080fc9500040c801e0800133033f9880b408c5da900007080061135c40018080f5cf004244801e08000a301f35880a6080036d80031c804a25199804ba3063fc008c05b8ac03dc080154120736c803608006ad0966a88038080025142aa1880340800a8550db70807a031184002201b108001a01ec14000a080019108005cf00a3510062080010fc8c91480580800295080085d00713500301e26f4001408012371943d4806a50dba0000e19754c0016080016132b158800e23ca04003001bc040052083a1c300010881d610f27c0118035b44033c08066f500078c8198074d9c0026,
  0x80006d0ab2a0802c080254b000e48806007356800d6083693b0002f4803e08021e9003820804c08000b52e1b98803c080175d07f710806c0801639000b88800c08550510001e080e6080224f025abc80340894871000114801a0800fbb012ba88018080055d9d0b28800c0627100028080010f01aca0802408002e70d84c880da0215cc05e00800043062784804808000ef080035f084ad5001402248c00100ccaec003008219bb000b4c802c08008bf22a714804602e788001a08031f7000704802a0804a87001900833c0804963000a4880d20e32dc0034086083900021c801803b7fc000602bd400030240f60000c08635a7000168802008007eb01d9d880308108f8005807ff68000e080095f0f7f648070080166d01bb048038080f2bd0057bc80b408397b700008c80a008098f9000a14832415a4c4003202e678000601aaa4001c3ae1a40006033858003802dfc8003a0804e950028d48032,
  0x63b14006c11a7cc001e080023301523880480800fa716dde8803410000a7086310803c081a9bf0001388038566458002a178b9400120897df30000b0807e086bad30000ec8046081c139000138804e080281b036804804e0800595008610800208049370059cc80760800edb00708080140800db7001a1880220252fc0008080033d01ea24804608068d7000f4882be0800337474fe4804404921c000c080624b00065c801208004fd07305880420800b7b025ff480040801b23006fe4801a72ac58001006877801d00800ed501c828804808334c10005c880180800185796ad880760a96e9900000c8006080004972780080980802629005ff0801c080a2910020e8807e08deac01d00545bc001e028cc000060c09e7900000480280873f3d000024806c01e93c0074080091d102694837001c98c001e14821800ce07b57402c2081dcc500007880a4080098500cd60801274ec7c001608077410023708018,
  0x27d2c000c080036d0a7184809e080016f030c80804c080133713f4888030157b7800321a5c3c002e0e296800e6080201d0023bc803406651c00082b6a2c00be08093b50007388048080099b2ee3488020037a48000a01b78c00242719bc003222c2b8001e43d75c0022080002f4a2a58810a05914c011a08000fb0292708160244ad0008c0800755001f2880babf429c04bc08008414e2ce4801e14825000040800e595144b8804a29950c002e0800043052128804208ca3c00300800371c268a4802a87bb80000c08394750000a880127adf3c0018080008989fba480125f75100038084c9a30000808018b103d000300820b4b00037080402f079000d808029230873c080a2080700f00bea4815e43c0400010179fa0002024c7a000280802abb007170806208168f1000a6c813c080266f009e6481aa0d278003f2,
  0x8009ef1a269080180341000070080030100aaa080144fa948039608069490007c48046080016103f540803c080187f0ba3188018191808003808019db003758807c062d3000247796e800600801567009fa8801810564800480801ecb01abf8801e166c1400440814aad000194800a0b19f000480f2d00004408038c901bfb8800c0800acf04bfa080485750f0005a0b9084001c2efa0401b8ccc0a401904c746c014c01ec4c0354085385b000094801c35bfa40014083b159000194804eda6128008a080118d00b90c80720800dcd087a60803a08008a5aa80d480020819f85001438800a08001df244e0c806202bf70003a088de750000548002bfdcb8008202754c007808023e300a5b48012caeb40005ca179f8001608053db03093c808c04309c00fa0800c256c411081e80800065080007f0db38101d8081c4bd0000908024080007f02db88805a,
  0x8005d500322c801c08005b30ea12c808c328144002808001b10f7854803208002bd2c178880dc01f560004402b4a8003a033e7c001e08001bb0c1f0880023b8e7c00700a41b5f00000c803008067c100378c813a082146f000110804640713c004a0f4d90002e0806139027a5c805008008330135148012086389b000250802a081157f0006bc833c1634d4013208004cf02b100826e0398dc0026080069d00252881180804859001e18807822f4b80018080224b00d9688020a2c0b8001c08000b3250290802404e76800140936ccd0000208082141894000208006fdc8cdc880f40801609006990801a084364b0000dc802808021dd0dd2d4800c080c38300939c800c080210d04427480b0080064d019eec805429ff6c005e081352b0015a880540225f0004209a56c000eaf3fd0003c08976cd000038805a08011e7021c448084082231500012482ee0800335005060824a05d4bc000e,
  0x80184d004fbc80ec034c5400cc297fdc0162080006108001f7053cf900e408036d10008c081da0802291080954844a01b478004608008ef03545480c008045af007dac802c0805b49025cfc80047512e4003c08097510021b48026080035f080055100d5e9000a08047bf0241bc80360804219001ae88062cdd26c002e0831f270002e8800c3baab000620800fa723d2e48016050fa0005404c4880018080046900652880240535800012246414007e030d20001e600e94004a08002ab0218308088080b0b1000480807a0803923001e6480405cf1240038081451b000e7480163a5bd0000c08053b90021d8802656929c002e080026b1805d080380800359022dc0809c08047ed001c48816c067ad0020c0802467000698823201ce6c02e403fe6c003a030ca800240800fd107fd1080300869c610000308020080080f0024d0801008005fb1fc890803e1b715400ac080e8370000fc8140,
  0x801741032534805e0802ccb03d44080020802803000b4480100801a9302423480b40587dc0044021d2400049ca38c001e081d7ad000ee88006551fdc001e08009d90272a0805a083a25b00006c814408084a901410c81fe0800ce300247880020805b2b000524800683c4f8001c161fa0001408072d7000ad8801e0becc40108a82534017e0815c79002010804a080302902ad9c80c00800c770401b4810e0800e95001b8081c60809e8f0077ac800e028648007c020e2000ba069e1c000201de4800be02c394031851842400505fb2940048064054000a081fd77000198807402deb0003608005d100a934802ed3876800b47e342000f8080556701c8b0802e8628fc00126554d000440800b4700cc38808a081495f00070c809c081d61d00025c801e0aeda00022080ba2900183c801e08021950470a080181de0b0007407b4780046,
  0x801367007800803c0800035080004f054769009602c5ec0032088435b00002880340871ce90001b080c00800239011a90802c08008a500daf880480ee688002a1bbf3c001008024df013014803608032770007c8801e05c154004e080683900285080bc07fad8000c0801d09001d6080581f84b0006670d7e403aa10b7f000a0049290006e0802f4b0012ec8046080002908000df08aac9001413e7c0019c6f5478004a2c6764028604666800b40800515005a00800e0800e9b2de80c8040080023900defc8002080063d0226a08004080094d022ab8803c080018504dd60801a0803f7900e45c801e0223d0001808044bd0004c0809c08010c90051b8802808006a1007b4880b60802573013fdc800a12f19800aa08002ef1022fc82bc01f5b401e20807f430022e8803c080035f0769908018080003b08000d3049a01007c08001370800295030dc9007e08221d10011ac803e08010a505005082b60800f1725d994817c0804ce700097c8018,
  0x8006fd0058dc809a6ae85800140615b0006487f85800480811ea30020e8801a08017f3002bac800a080009708003b901ec3100f20802bf3000be480ee0800883449df08096080003d0404ac806e0800bfb03ac2882b20805aa10011bc80ac043c14004e08005b3b99f10800208004c1030cc480b208049d3004e4880120814a130017dc80a408078a1000c4c80d82836cc00dc1699d4001806245400aa20ac50015034c03000e803b6a0006e08000b301f07c80760800445008f5880323af7cc00ea08003cb09982080760d2fb4004e0bb7b800421ef41400ba08027530d962080140815eb7000c5881da0803001003a04818408073c900786c8026020990001e080043f02d24480e8080122b0b7c9c819a0806dc100e2f08006229fcc000a0801085002d30805a080268f095d548038125614043608004810372c080621532cc004608012b3002a308008080055101e56080523b86d4001e,
  0x10a770002208035090031448012080a805000858805c08185f90000d0800604d86400ea080131912131080069fe7140220083c0e50002dc80300804c15001524806008000c16e2e9c800c080093506f9b48044085675f00023c801608003a1820de88026084d8990001dc805e0801279019a70801203e3dc00f255a2b8022c080010f04c0b0803819edc0002ec9bae4000c080240500075c8044080169f06e92480580801ebb00e79c805605aab800300803b8901578880282cdf48004e7080b40062026378023e08066cd00618c803e080022d01d4a080e2080098f195b0482f6635bd0006033aed0009408004fd011fb8800815be18001c08005d1003f00800e08003c703fc5c80c60803c6b0411688066080204700181c804c08095750005f4805aafa940001e118e6c000608005990a60088024030750008a73ebc4017402a684001408003df0190b4802aa80e980006,
  0x1614b8000c48af4000c40a0398005c0800a61bea180802a0a423c000608059b30024e0805208021d700132c80060800a9905e0508020b66930000a073cbc008007dd940186080c691000a90803408000df14af7880540d290000720801f4900bf4c80060c1f5000366cc6b40042081627d0002a080e44fdb0801e2080a5430001e48030081e4d900029c8048080020b0a17a482d44c4904007406283c004cc7e5ac000287daf8002e01f2b4001e0813bc1000a2080d4080011b0251988004a9599000e608cdaf300005c800a0800313047370802c0800af3c2dd48800c080274d00b4a0804813c570002e08000711c9764817405a5dc040459f80c000c08001eb08003a900edbd004802a05c0046a9fc5000060800d0100225c80140b85d4001618aa10011c080006708000e91a289900b245210c02009124240028092973f00000c801a,
  0x8005f3007f6080100806713000fc0808a0a1c15b00000c80d8039654024e08000ef08001250769a1002a08b1b7d0000148066813dc00064a35be80020166288003c080b40d0010c080040377b8003e080555b02e93c8040080068500351c801e080008b38ef808006080348b00585c80781992cc008404da3c0290931fe4000c080055100373c80540852f40064080019901860c8182080422300b77082b62559b4002c080149f09f3f4800c01e5b4000c080e6570002ec8070080033b0280a4802404e0fc005a0800059080010d03fc0100020b4ea4007832445400280803d1f000b94802601ecd000180800287044ec0807c850d5800360806a4b0012248012080197915e3e880c80800259cfd3e8801c080060d0084f0807808003fd07b600800c0800b6faa1e28806608000e903ca5c80aa5611180034030ba001a4251c88005008004439cb7c880220807cdb000d2c83f808011630028e481b6,
  0x82367d00037880ec351a3000ba080594d0002bc800a0e39b8006608000ef080092b011c7d00389a93fc007c0828bcd000d1480120800a210a9fb0801e08006550080348096081d08005408012b904b240803008002951e5b208264084f757000198800e03e1c400100800cf1002dfc806209c21510000088034399f3000ec0800071083e28803c0aea6000160507b4028a03ad2001a4383348010c04bb40000802063000f4037038004210b90c001802604c006234c3300076713d0c001a08145e700031080100801625000c308012080032b0153cc801428966c0136080004308001f70963d900f208073bd01c4e4823a08001eb01ea00808e02bd4c0066080129702c68880862f7d2400060800745006100805e08009ef00b28c80603d344c039816e2ec005e08079d900022880661a3cf400080fab14007208001a5080028300ee1901ae09c7a400ce,
  0x80013d08001fd0cce3502d80c1594033020596c01de08fc95500001881aa2a66e4000c21573c001806abfc000e0a043a300001080160800ceb03de3c803c080064d0044ac800e512f90000a080052f005fc4808c08036e3002d1c8024080011500dc64803a1f8af8001a080872b000efc80280824839000174804abdca70002e7a86ec0092080013d0999d0801208000bf0434e480e8080119b04cfa4820c04e10c0054081ca5100023c804008c3dc00420801b3b0014b88006083de40024039e7c002a078b10006208350a500010480b4080f035006784803a05be900050778b10001e080103f002c2c805a059980000408000890a4c28814c08005990137208210027f4000588d49b00026805ab4017408000291084fc804601b7b001ee032954003074756c010e665a88002e080e32900060c809608000a33a7bb0801a08004c100c23c809a,
  0x8003f101d14c81180789fc00020802ce1000740803060aa60004c043818010a080a07500019480300802ba9000554801608020ff07cd8880b00800071484d3880de080107907157c83f00368bc023a08012cd0d937880b808000ef0ba40880180814e87000138803808017f3005c48806a7ba2b4000c0278dc00440226b40018080076100272c801c0804681005004800808006fb02cd94804608000650a4d308084080139f1c57988024c6d1a000605eabe00024085e423000168800e080055d0275b4803a0805e9f011748800208003df00514480580826bc1000264800611a1f80084080044501ba80804a0805c890004dc805e080040900dbf0800e08e13f500004c80160cdd28009208069290028dc800c595acc000a0802a010202c8804808002e30a03c8809c736ef0000c080565d000978801e7dcd240020a38db4006401f52400360fd0c8001e0fb8a400d2576918002a,
  0x803f41000540804802e770009601dc7c008c1241840346080031d004da0800e149fb4003ca5aea4000c08000b31f16ec809c4fbc1c001c080078b4a7c54800e08074ab0006c88052b78f4c0014080156b005d948040080127300126c802c08021590035ec8030080bbcf00076c800a0800a7569087080020805701022d2480d0080b7cb0027248012098658000c0800bf508f4308018080d709000a8080360514740024088f7400061179c000680a1e10005e0c0f5403860a1518005408000bf08001672d8681003624251c011e09bed4f00001884d40800dbd0c3a50800c080035900c108800608487c0032080092393f7488040080263b00292880086e95880036080ab110002248022044838002a080002f31cf2c801808003b9a3482c801a0800233014ff08048052be00006082bed300014c800689be3800120833d4000a5c1810006208013eb0035d4800c,
  0x80092f00213480303f00ec00249497b4005a080222b05cf1880d618fad40020080233303776c80a2080b2b70009c8803a0806901006414800c0805d3d00450c8012080033b00a488800214998c00422432b0000a0802d070086ac80243271ec00141919540010080122b47c91c8068080771b00038c801c08179290000cc80b060d01c000608018eb0034e880180801aad179e78803c08016e5004f70816008007c900c7b0812008005773cdcb081380a51e001da0815695000ffc802c10650400160801f750038b880140800dd500a3c0800c055108049808015b5058dd880042720100008080025f08002770125210012080560f0054f4804c080035f11957480a8807dec00260349b8001608004c1085b0c803e01c360000608020c3002fe4802208006fd1a691080240803feb02212880080803d1f002cc880360d54fc007008012cd00e3348008111974001c0800869004e84824255d7e00370,
  0x80062b2da9bc80aa08031670031908016097a64000841944c0028043854001e08001af060588805037c5b800b229be540036084d08002608125a1000214803022987c0018bcffbc00880a503c01200933597000024800624b8e00012080050913605c805c0800607b35e4c8030083406900073481660803a4b003c7882c40800be1003510803808038cf058b208028081b6710002108056080076d022fc4805e08265eb0000a8806208018f517507c83d60808b0d004488802408003a94a5a10805c0800a75033968800c09556f500002080280b5890002c08006fd002308800c08007c3003020803c01a4c8000a0556a400305ea874002426baf4001e068a9000080800d0100f9e0803073618000180800eb9004db08024037d4800301cbff800160800df300f1a483020807e9d002198821a080035b50394c8356080bf8900014880282b21f8000608003b95e961480d4,
  0x63fffc00720800a81005688807e080010702a8f482aebc8b70002808004bd3f56a080bc09f398007808009493f0e38802a031b44002e08143270036d88186277a7c02069b58d000280239a00054456558003e0803c850092ec801c0b9f04000c0802dc5000d14802608019a3101320802e02130c01081baac40066080a8c7000678801408001b704eb80801c08352130003d880380425c80036080af5700037480e413fc040070023364010a08019a902c530816e081541f00045480f00732ec02081341e40006050028000c0849a71000240805008053b9027160802a0800529a22b4c8324083698500007480041886dc010422b16c0078080071fb613148028080a82b00a61480120800061161d908050080065b0075d080b4116908001c08069b500333080d208000f1c448bc800ebc6ad0002e0800337004794803e095c49700002881620235940328,
  0x28da2c008e08003e50122a080c608097330042e480f208049e500451080d2082931b00076c809008000c5080042d02280501ea644a78002c3e8600005e053c1c008c0800a6301522480a808788350000dc803a08001c900d698801808050a100bd788042080015b0d0dac803c3f873c004205062800ce080191b00139c81983891bc01f804375c003a082282f000078800c0811a3b002c7080380625000024080143b00104880100806073027fd8801408011590032f083e81c21e0000c0925c8003808023510d2fe880041f869000480803263002e80803c080ba7d001bd8806c81cff0000c59d3a800aa613994002e080003b0542b88168085b8d100007880725335bc001a0801619001b80809408032b3004368800e081c217000314801e08026f50b0f00802a0801039071d4c8094085c73b0000e481aa08011150364b0802c612ff800c64ff9ac007204b3b80006080142f000f148058,
  0x815391000150805009329e900001080ca080006d34d6ac8042a9ada8000c45720000320298b4000608120a90047308010087c6a3000030801a08001f308005650196cd003c08009adb1d6cc80360824055000628802208082df00095482903d8df4005e10366800660b052c000243a1b8002a0acdcc00064762d8001e42cb9c007c08f422b000024806841cc5c000c08015650048bc8034061df40302080033d080044f009f8100300802c23000e60806cb08418001002b06800c849c688008808006cd0599e8803c087dd290000f081ca7fc9f4005e08000d333f9c080843690a80018080028d0059b880240800d2b01344080240800dff001d8880ae08024f501874480da4c8bd8011a0f72d400c4081c6c7000474804e0801999037470800601e86400381a54b40036021c88003a08403ab000504802408016d904226480a40385ac010208005e731ef208012,
  0x800409cd9b908018084fccf00006080240801dd7002c588018080085397261880060802fcf001e0c80600e4cb4004e0801bd719ae80801a08015c1001a1480b40df954005e0819c2d000588801e02474400f2892b2801080806ffd00558880580382c8002427a200009c08000bf08002b3052909001e080058f54e7cc80440800593003694808a085cee100005083160803c8905292c83382c5ef4001208000df080010702a471002856f8e00014080aa39000958801608010b1009234801808003f506de6c8006080005908000fb2cee91000808353e30001c0808e080044502d93c80180f27cc000c8518440068073d44003aa10148002a08006790412a480060800097023c5880620809ba7000374805408011690025dc81c82895ac006a0248e801344f46000198080083f01aef080900f9b300018080010f5e98808004080609d000fd880064131cc0038035b34019002a93c034e080018d7380c08138,
  0x1ddbc0126024f380216031fb4004c0a1ebc00300803c11002a2480068f6868000c0800fa1023460804408014330077f880703c1608000c08016750016208006080296f0ca8cc803c2a4df400060801f01002430809c080015b03ce888030080010705e638800c08053db01b8a080d20800d8d001b6c80621d6638000c5799a000d00800a2102e9808042080f42100054c80082f2714002803ec7c0012025e18000c01b420004208018370673748068064aa4000a28e55800244a9b50001e0804fbb017b14800c243984007207a62800329c79ac006a080037738e8c08072024294012808193db00026c807803d75c04680a6dcc03a6073e0000080828751000190800a080151111b23c8014092d4c004e080125309a79880060802ff5006524801e0800859d894d0805a0867fab00013c80041b9c9c0018081864002a,
  0x800115080042503a181001c081604b000e8880120807c67000e94804208040b703b46080320800833cb8b8c800603223000281753e0006c022518023669fbbc00d60d6ef0014a080283f0010bc8258084f8af0002048060080042513a3ac800ecd04f00006080025f016ab480c4284d6c01220800281007fa8811202f73c00ba08001bb0225608066080300103ef048062145870000c08349210000588048028d68003c08014750097f0801806e08000641d92380020082244b000208800c35c7a0000ad6a8140042080e521003be8801808001a30188888098237998005408fb7a10000408028082a7f700033080320c4e4c001e08000a308000df454671000c080205101b788802a08344c500004c801e080547100221881c8080b729009e38819e01f88c028854757c002221de180018082f87f00046880200cd6180004086d1ab000150806c494fe80020084feb30001888042,
  0x80091d0383d8804608003e577e854800c072dec0084044874004e090c2e500003080140829d77000068800c035590007c48a488003642bb44002629cde0000a16883400120800359005478800e0800337004bd4807e08015bb0ded9080781068e0020808004a3004890819408013f90027288034086987b000180806208000a70a7dd4802a817cd800120800377082f84805a080580f000350805a0811c1d000554801008006a137a2ec813208000e90375a880601c4238032c080686b009440800a08032d103e64c8006be4160007e9ec754003808006b90a639c80521524f0005acea6fc0002080399502de1880061aa5cc001808023bf0037f480ba080157d0545d880587c609801be080dc93001424807608000a302ca908078080009708000ad04836100480800083038d908230080820700229080422da0dc00a008000a3018f24802016f82c000a01b8b8001a7e2c840072,
  0xb8964004e08013690251c0801803c13000060802b3d001234800c080f9770001248048080006708001390a6c0500060804903000550801e0805cdd0085fc8030030424003408000d3080020b01cee50032081411f0000c880160804fdb00591c802408016e502f76c80b411c7b400ea049ff802c405aa50059a080300d0006fc803c08011d7009714804a085f7fb000070800a02e9a40020080035f01a144805208004632934a880061da5f4001a08001df02a72880129a2f7400160800139080023b0d9d5900422272d4000208014e716e9e0801e61332400525af600002c0800175080033d03ee7900420275140010080056501df4c800e0aea48001285a044003c080101f0039d4802e0800c9d00ae30831208011ef013dac806e0299b0000a94e7d4000650b1d00002080009d05968480660800d0f01a000807801aab0001208031730016c4803c080062f004c4c813e080251901fb5884420824cd7000ec4806e,
  0x204a4000a019a28004808b6c93000018804205598c000c22cdc40134085f9c300004c80700c9aa400300a36bbb00000c8048080134500cfe4800c080c99d00036c801208003b3027ee8804a0800fbb01f79c80902f161c06a808008272f4bfc80100802921029f3480140835dad00037c8046080578900b25080241ec07800060801999001eb4800c078d2c000c27ddac000e16187000040805f7b0084d880240840319000060801a08026ad00155c80120803a5100d5b8801c08005514bda7080200800ffd00bbf0808a406064011208102fd0001c8810e2e8744002c081680d0002fc80e80d1f4c000208005951ccc9080a80800083080016102e18101360211ec046401aa6400d07c93440020188af40004080010f053e2c8018081396f0003b480061403880054021d80002a08003291c917c80440d8bd4004c080016f040dac80385d653c00180800e3500e1ec8108,
  0x3543000152088caa1000094823e6c91e0008c04c91801d40800ef90047e08012080075101177c802e07ea200008cc00d000102ca4b0007205ca3c000c064be400a808098c30002dc80081c0804002250a33000a808001b708001df00a38100240598380066158d6c002608004fd00ad608018032b3000600813ed3000290804002ebf00012055e24017608006fd01222084c8080a1c3004cf0804c5b6ea80012080033d008a2480120800373008070807808000431da9c08030080269b011d608002084b509000064800c020b04005a081f73f0002f080061281040270052cb40030091a34f000014800c089550300001c8064080491f003e6480960803325000468801a73a234005a0801dd700af90801e095318d000034800a080061f1d3e80802a0800047041514801806aac4003c76db5c00120847f4b0000608024081b347000f48803c22e4200002,
  0x92842b000010801208345f700009480301cd28400ca080011b01d11880f8080013d5dd83880300800d69001468800408000df2bdee080300800a8b7173c080360234b4000e108908000a080083f00354c803c08621cb0000548018054b4c00c002322c0032054508004208212a100062c800a16a580004403d678000c080aa6b002da08034b756e803da5eef940084604c6c0148080020941936482ea08069d301c8388004080cfcd0074108020080691700acd080220801ddb00a59c800e0800c6103473080160800fd903d6bc8018080326b01869c80ea56c280004a0802fdb0055fc8024080386f03607c8106080280d01b468801e4210440012080e2fd000b88805c08009352e0180800c03b438004c08010a529b4d0805407efd800080801997004df882ee0800d87001b9480281ff4dc00545b6fd400aa08043af001b10800a8202cc00120801ead00a1e8804408024cb028eb08118,
  0x8003355fefd880348b19700012044d5400360ff8a000240800581005a78801e10a0f40048046674008c04250c005806c69c001408045bb000f64805e08000a305832080ce2708e403460801a21003a688194177650001608f23b300002480063d8858010e0867e3100003c80021582a8000a45f0cc00de03c2e80044022a2000060802b690007ac8016032d48001e080017b080018501692d002c5c7d9c0072083064f000110802e2fec2c004208020c304317081c4b11df8015028a55800067edf640046081e2050006f08072538a3400420800161013068800e031cfc002a0210e8017408005f307583080300800067069eb080ac0887c230000a8800208001370b7ff4801c08019a30041ac800c16dcc40018080363b017c1c805412bcc4005a0802159088ff8804e0802659024dec803c13cf2c03f00e47a401fa,
  0x8a636900005c8166080003d08001b70754e103cc38794802e467bf40002a0ae0640046049c20001408023d50009b88024082a34d00019080360804bdf017be4800abe37d0004e0cc9e4000808023c9005fb480040800481026e14801a181bb8001e08008a502123c80300419440064087b5e700002480247db1ac0012080090701ae98803c080029300c24080c0080ba7f001440801e0c983400620800aab2ee2c080a0080254b000900805c0801f7b000c688022038394002c0800f6b019f0c804e415370006611770c014a5e6c70048a09effef00000c82a80804b1f0017ec801808331730000a4804859a31c002a0800dab013b08801e3628fc000a14e368004208016970015e4801e0466c8002c174f70000c10000479c453880060522ec00d217cac8006c0801f9100e27080240810a6f0001a880dc027b700062041c8c000601de600084,
  0x800e2f0049ac82342990540064274824013221289800021bf0d400167334e8001401d5d0000a09d01400ba0800b2d003a98800c49fcb0006608149db002b2c80380803373005474802a08001610800167084c41002a080214f000e6c8022080165500154881560a56cc000e08003b9080043f00c4a100244b72380072080b07b004354801208082df00ceb082f808004e1013e60836e0802f810006a4806605d9980006068dac00ca080018500d18880b608123bf0009948034080565f0010bc804a1fe9500096028144000a08005db01b8708024080b201004de88050080035f0091e880043e58c000020483dc000408057610005348012080051b002b50810a3bd6bc001008000950190bc807808005770215c4801808001f30214748032080279d05fd38805e172674000208003fd0090b88082081d41700177c807e2a4518001208000b3080013d03a6bd00b00801393001c1c800a08018df1d508081ca,
  0x19c3e000140801ee317c00880760800eb71ba47c81bc5ef47c01e81c0bac003008059ed0256348078080042702220480ac933c5401987157dc000808023590021dc807808065fb00290c812c0af184016c082c72b00006c80e4080328d00acbc800205215000103b4b7000b00808fb3002450804604cecc001e080013700fb2880da08006fd02cd5c81000815ed100024c807237fe9000380800191080022305db21000c080071391f5c88036080ff2f001ce48006080001d080028d0a95b1000c250988006401f530001a7e25cc003c0805411002b64838a640ed0002e0800b89068c7c802605d51801180817249002bc8805c0801c3d0028a0802208082cf0003b480180800d1f45885c80480802a65096a1480020801c4b005db8809c180ca001060204cc003022d9dc005a0801a4d00f240804a15ef9c008a081890d000578808e2ab3dc00620807d8d000c588232b09c7c00bc,
  0x807ca300cc4c805e0356b8036608011a1002d54813e08000670fc7e08038182d50000a08214ff00009c804808004bd008c64802c0396dc007c080023969389480060800aab001c508014162728007e6f1e2c00660a4f00002e01ce9c00cc1c71240128081494b00127c807c0cb49c022e023b68002a0800fd30543fc8032080032b007190801e395cd40060d1fc740010058d6400260804eb5000338801e0356b400300804dfb0258dc801e080024ba43d50807c082b7b700040880bc0802263005200813ed521f4037e523408010006b418010208167d70000cc8006b0dc78000608028490016448026530f60008e0cbe44000c08003130180e4801a14754800480e59e8003c411e50018403e4d801c208109790006fc809c080037301ddfc80140c838c00040832c5f00063c800e0806f4d000ee0808a080018d0819ac8016,
  0x812733002918801c08000c73bdcf080140802d8002202a5c4002020b3ac00120832cb1000520805a0800cb3015c74807e080028308003f1006291009008008bd0021b080ba03c20c002a4b1dd8015606b72c023a081cc4f0004e8813c1e8fd0000caa2b48000808bc04b000068805a08003cb0081bc8016080020900b1a8804e06179400140801327000e14805e08013f3001ea8800808000ef4715f8802a08018eb0c9a848084098cfc0012080024101739881845180100248080029500590080c408009eb0017e8800206a5c401540801b4706f084802408061c7001854800208051d3007a808070080fb170002a0801208023ef00a35c800801aecc02bc08058b5000abc823601be480028080066502593880125d9534001a080122307892080280801543019a108020080064708953080d2080013904b79480160801b4f000a80803e080008b0ebd6c800a08055a90003308024080e42b0006188072080014b01152c80b0,
  0x1202780040082e1db0000d8804a5a9b5c003c03863c00063fd8d00036085992900007c806a03f27000300330f000b60801fa50037c4808808000612ac72c801210fb90000e114de400a201def0001c0800b11003f788056080e81b0051ec802a0fa898000a36cd74007209a500014408004a30412c880ba0801a21069c5480440288c4027647f570015c3c98a800dc01a5e000e6080138100323c80160800727006d6880140800a31042b008046c5aa5c001a0835e550001c0807c07aa78003e08748400e20800d1300331881a408002ef8c8d40803e08001c100b08480160821cd3000108801420c090006408025e10005e8800e08009f50042d48064080088313c8cc8146080047f0066e880be08012c1029a6c81fe0800685910ec0818602e4f402a60986ac900001880120804aed01881c80021bd9c00010120060000e12efb4004e,
  0x7fe14007c0804e85000414802008088d3000ac4808a082c61d000070801208008bd0300d480641772940078080fbf30001a4801808000b308002390de44500080c15a4001e080738100a478804c4fa0a0002c08e714f0000388148084c6c70001688212085a8403340803e3301523481085b653c00081eee3c003012406c00a0080e3390074f48066064b60009648048c007a0a6a00000408032d1000fd880780e6dd8008c080139f00b870802a0803ec5008f5c8048023ee4000608016c31ae90080240801ebb00b9a8803a0800025136a1c80b643944800301dd9c8000a01f41c00260449a800b4080125f0180b08016021024003e152bb800d6083fb0f0002f4855e080020b08baa08032030b3c007e52b4c000484392700012036dfc008808003131d787c801e0bea40003605ea9400380802ed3001fe480540683fc002a,
  0x32b20c023ab522a000020801d4100d904805279dec8003808151a90001188018091148001204da640006080510d0050d8806002c2a80040080025100b4a8801a0cacb3d000004803a0801a23185040803c03fa08012809d29f900000882aa08000fb784254804a0804327019390824409290fb00001880c6080038b00c414817008029650008d480660800d0f0c8ab080160800fa702375480fe0849f9f00012880dc0a62f0000c08004cd0146b880200800c5f00edc8806c082ecc9000140800a0800067092a54805c93866c00dc08025cf006f6c80080808a19004dbc805218f3d80038189ad8003408002ab021570802c0801aa704ae88801e0809f61002b6480880e4bc4000c0a79ac00380db98c00b8080009d988fa4819a638a2000ac4a0d480090b85e58032608018070673b4800a0801cc901a4a88180b66058002408001079435c0808a09bc3400b00849a3b0001848078,
  0x42df800200bf2e80030080013d0840c880ac0800c73002ee0804a0800eed0013dc80dc080247d03714c82c6075478006c2fdfd0006408191800620800a6fd305f480360800c7708dd58801c080044901a4c08006080119b03057c807e080020b00ae48800671244c007a02229801e0116608007e16c96c01000800269048dd480180802a830066fc808601a74000e2506c4c00f204ca680102080541900848c824a0800095080014b054a81412822f5b0001808016e5003b00802808109d50001b08012080036d01fcec805a4974a8000808003b302feb8808e029d6c00fc080534101e0248170591a2400762f221800e08cb0d800360f3d9400220805d670011e8803208240a100092c80460800aed0290888104080a71500368080d0117060019a4d39ec0016080085f290e80803ca50978005031d078007602e98c00660e95b0004e,
  0x604fa400a8080118304da9c822807fd1c0176946460007840b59000180800c2f007880801608013bb0012b48030083007700009c801264c350003c08004c15d7a28804808264a900028880120d86e4000c08000df0101648030080102b01011c801e250350000c0292c8007e0b351400fe0800c610011e0808e043494000e84f4d800182b68c8002e08004273c25ec80500693bc009a0802717018168801408002dd54b620802a0801445199e1c81ea080002b0800185197cb901200804d2f02c1a884a60800b8d002dec80164773c000240802da900bce8800220caa4002a023b60004c0801f0d0fd90880140803983000e6080127a9b4c00100806ebd0002ac800e021f80000a01acdc0038342cc400220809e470001c8807808005ab7bea78801e0c14f4007408009ad1da20c803608030a900116880f021483800d603a524003e665ef0034c,
  0x200d00002085ef6100009480120804c01000a28800a19008c00ae08a3d800180800059bd0dc880489f7338000e0d418c0042080083fc9a108802808000b50145c880aaa47d4c001608086e9006918815c080006508000c50928b1009635c67c000ed48d6800120820767000d1c806c080188503d7d4805e080259f009cf080060be71c00b4080005308000df0491c500ae08000c1029a0080380802be7043d50800a1aebcc002c2a283c001e30075800a81cbde8017a09b425b00001482b204b14000b809193db000030803007db500002084202b00037c80400b12040050cda83c00ba08002950ea598800a3d7ab40086cd3178001681d29c002a024e880048080621d019cc8802c0800aab0a031080280ad40000aa08011fb0012a48174092924500001481ec08d0c1b00002c8046022fe0000208015bb26dd8480e402071c000a080006108001612a8881002a,
  0x2cc180012273f64000a7ec600004a082c39500025480604065a40024080d8cd000b9c802e18c79800369575ac011c4af504011408058ab01d7bc808a087a40500005880120802a5f00265c80040840e670004a480120802a65020268805607c80400100ec3ac001a52e158043c080619d006c60809c0800755b0fbf883861751bc003a0801393012a9880020801349009b4480100804e1d005e8c801a09fb44b000010803a08039a1064bb48056080783500071080040800053043218816808152950013f880661160dc00504fd89400063f3c20005412fb4800060aed6c0018080730300970c8028b4a07400723be7e8008c0808f9f004750809c0803e3300c98881186a01b800425edd3c008c080035f0e248c80360c2540025663a7c4010e0466f80014080b79100269080969b638c018688d4b8033408003fb003ab08030,
  0x473ec019e0806139000e98802e3d15bc002a0b60b8003c4c35c0000808009e30624d0802808006b905e1a080080814e49000ef080280840711000180805c0803d2d006748805808005094b0a08801e43548c00360811557003450807408018e5009278805208001cd255c9c80481135a400062b0a28006e080410903accc8004086c5e7000054804408200b10000dc8004098e8c002c08015c13307e4800c08003a11426fc80fc4fe16c037c082fe0f0002dc80aa08010690a12a08004080094d3fa24880780967ccf00001880380800af15d50c880060802d1f000b54802808003fd0039e4807804f2540054081cf4b000bdc8092085102b0000a0803408090e9008f58822e0800101080015d1221cd02c60806b11000d7080580800d3d0020a0800e0198ec002aae955000060898c7d000104806c5f6cb4008408c711d000064805e08001fd052518803608021e507c5fc80680bf2a4f0000048064029934000608007277c05a88020,
  0x8ab0530000a0800c2751580034113e20001813f5f000060822ab700096c804e390b28000c080006b024750801a02f51c0018aede4c0006080006108408080221f6be40008080cabb0059a4803403efac000606e988000c08000d30319e0802a2eaf1c0104062aa403ca0800edb0d4f108018196080000c2a85c8002a062bbc016408002831e5054800a08385cd0002288480080fad9001158811608024fb06080c80360574a00046080079f02786480140800a7f0b4284802a6c1978001e0800f0d14c8cc801204b368003c09eec0003408051490005b880305e3d58001203fc3c00680800329185d4c802808002bd2cd87c804e08006ad1908a8802a204564001a080012502017080403b9a9000900c86700014080157f1b8f1880a602016c002604615001b407af8802a21656ec021c17db3c01d4,
  0xd1f84003c8179cc002e080bd4f00286884e808003350c80c8804008010c10022988006080260b0006cc80c2af1848001804475800060800f6b001fc4802e2639a0005c08005d52ddac8808809258bb000048804a080011bd042f4801e0830955000518802408001b700bc8080162f4b1c002608050e30036e8800408000e9011a0080da080047f13405c8040080007f08000950856d500361043a0000608040eb00999c809c08000fb048fe4806e080010d024f408214080024b038d7880f2080630d0004b482680ded14003c08003f100c4a48062080059302c6d880240800d4f8309e0801e7a2b7400827def2000242920980084080186700d7d0804408004070c21c8800a12b484004e080017b0e01a8800e080953500f5d48084080305b0019cc809c0801a7b00238c801806452c00f408001a503fd8c801e04450802f00801da5001b588144080f30b00200080640e33e800ae08079070064748018081e1c0026,
  0x800277006764849811bbc40108607e74001001f6bc006e080136d0b1760802802fc10004e08498610002c4802a0745e000180804fa9000390800e080cee300065c80281028ac00b6080094302aff8822e080566b0002fc801e08007db1015c0802e080b30900240c807e0804205001ba880440aca20000c2d1ce80058070f980024080403100183080780800bc30388208042056acc01da0f493800540cc1800042095661f000024802408000950c1aac80502a09f4034004dacc00620800f3116d2308016082723f00063c800208041bf000ce0806008001bb01ee6080a808002a501339080b850c2e001520800ef927bf8c80540af7d40054081e425000e3c802a0800fb30022d880520800cc7076434808c082f40500007c8052080025f2911c880f8080610f020ae880240395c0002242126c007e402c00001ed90a3400660837b110002588008061bb8001e,
  0x8004c1003904864e080080f00ad08800a080e9030011dc80560545c80004081e6fd0006c0800c080043f0ba01880180800061080031d024829002408002f900b6d080181f4b8000182d2e50002a08000b5052ecc8014080c83f0001cc805e02bfc800780800517222df8801208016ed005cf4801e085266d000108801e60861c0062080062b687ba880187b6e68010c0b8c800012080035f5d294c8002080072700d0a8802a08000df0be9fc8022081d8010000c080063eba7c00740800f4300b55480960abc20001232d074002818f534015e0413b0026e8d64a400ea968940010a0801aff01d95c8076aca4c000e68d98b401123877b0010271a8f400d4139514000608010fd1ee428800408007c9003f308008080095901f400801e087c87d0001548022460680001e04665c00500802b3f02188c803a07b150014008013190250f0801c0800869669978800e,
  0xacc14002604c9b8005203297c0054080040701245c804a0805a2f002458806c4cbdf00090083bb1b000250801c1a86080050080016118ee7880600867e800100802851008148804a0804c1b0005d480060807beb00eca8803c0800a990093e08010080385700438080480800577073350807814b800003c01c128006c1234500104084ddc50000c880340800fad0195c080080430d000180819e0d00040080d00802ac50028e0803e08009eb004cc484600804a4500036c80e4080b82d0014ac808c08006470077fc80461ac298003c028ec00014080576d02f2a880880896be7000018803208005f335639c802a5ea6f000540842f1700003880640635a0002c0862e4f00009880bec6f5f40036080055d0a39e0800808004ff03025080f43e7ca80006080d67b00012c800208071ad00af1880460803c350043d4806002d00c0072538b18003002d078004e0d8ad40164,
  0x20a9c001a080010f11e7388024081c4fb00179080120fc53c005208043cf04b19880360800685106524800608020110033f08026073eac008416cfe400042b6dc40096205ed8004a08011fb3d15b480c41ff61400a208004a91431d88108146268010a08005c9a85854814221ef400044080487902b688800c0800bfb00d5a080108a7800000e0803c29065704801007b7ec005c08bc54000a080021d07e3d8811608002dd04034c811e08001b71b6270805a0372b40294080fa070007a480c60a02d8002608000c7080020b016db500120859c2300015880ba0840a5900029c80ea0d8f70000a0803653009f3c803c0691bc004a029d50007803c8e00024081d43d00041881720ba4740072082e75900081081ac10c2c80018080010d4506f880100800bcb0e82d8804a0808bdb005fbc819608007ed01141881a60803cdf0012dc82c80836211000084801e0800f4d00c330801e,
  0x818929001b20803008003d1071480801608018d704965c800c081208300081c8126080041b005df0803e07678c0078aa693c01c608004d5005ce880aa01c88c006098f134002808000710632048036080035b0190f880c22086ac001e08039250079d88090087d35100008880480818775000568800492367000540800c61053508801225685400b608004ff06410882dc080006d0c6040824c0800fd9003da8806c080015d180970803a02a654000c0c669c000c74ad44001a39be4800040812f8f0001508014083079900095880600634b8006a080253d002a84801ec3e748009c08000b508000c114dfc1001e08015c5270204804e0832e19000048806e0804e8500c7f4800a853998000c03642000d25e941c003208005090061a881b606ac7c002e08009e30132f08024083a4f5000348804408044d701d2c08004725ec800603a60c801ce0802717065004819408181db0001b48094,
  0x802f110009c4814a08003470679a8825801bff800ee019c14004803000c009e080b381009770801e08040310543ac8042080038bbfbab08006080016108004eb00bd750022082001d0002408006080011500f30c80440811e930013648016080010116d2808012081ef0d00039c802a0806a2b00a0c8805a0804831001c5c80200944d4001608008e932362881c208017a511d6248212416e4000766361ec0026094ef8002a3938bc001203101000460801afb0026ac8066080062300b5c8806004a0e802ae08066b9004d3c81d2080349102d43880780c4068005a088523100003c80aa03bd80001e0817f09001054801c1b96cc001a0800503910858801e08003050075148042087a78000c08006a10031008082080205f0e03c480080433dc0016080042500e940802602482400ac080033d00611480da080079f0342888228032638008808001b1051d98804826cd4800c0121f08008c,
  0x81089d00070c80a0080909d00081c800c06255c00d2080010f0beb9080140807e2b004d08802a0800c6d529a5c80300aac440022080023b091dd0801a08028d9000d0c80280b9b2c00b401a07c004e141a08000e34d2fc000c0802cdb004bd4801e37148800cc08025bd0048a0813856c390018608080e70049fc809034ec1c007852bdac0058084ff2700033c82a00802051000c0c8324076a4c0020b0da240012080156b0083f8802266a01400240a30c6b00000c800608000530ee920803208046d500052c807e08083e900eb008018059e1000580804c790380a0801a2a975400162ec5c0003c055848001823293800b001f888014238391c0240080010f08001990a70dd001827e7cc00020845d1b000080804e247f9c0030080d24700233c803608015c5003928809408005031269908020080564b014890804c3f4d280026080ebdf004b448048,
  0x29c47400100bfeec005612ce3800a20800b2901e98c806407620c000208008230028e8807c080043f08008270037e1002c0807f630143f8807641733c000e08004e101c780805a0c6f619000004804009949fb000024800e08036110024d0802e080e3c9006aec803e027bc80064b97d50046a08059170003d4801e08007bb0327808334082bc09000618806811598800106a4c58002a080d40500015c800c039a14000808005e706de74802e9aee700042183f3c009e080b735000cb080460800ce30034d4801a08005bf05fd10809009e980900001080103a14f000420801e0b003f5480440cdb9400100800d8501731c804808022630007bc805cbc10dc0030bdef84005408084470028c4807819b50c00780a5f7c023e14ec9802e80810b9500031882220802795066a8c804a429cb0005a0801e17137ad4806a14ab880084080005308002d709d081006631c05c0074,
  0x80028d0a518c80144d9404002e0804b3b00031880240800139bd2f40805008007450046a0804008006bb00b760809296fc4400462a2d30001e0cde9c000c01ec3c003c080131900c87c807e0427c80018065f88001e080247900711c80a21eff1800500625b8002e0804e5f00f0b480540971bad00000c8014080064100356c80580807af90194f4802608007cd008a70809a0e5554002c0d423c005a0800751091cf08040228f900044b4fed8001e080e22d0003d4806608019b10013a080421c2c4c007c1ca9c400061854d8007e083cedb00060c81aa08147dd0013388014080110b0056e0885e080691701ad34800a080015b03dad0806629c4fc002c01eaf40088080009512e82c8026080016f080055701129100060802e3700076480180800d0f69c91c8010080886700078c801e541ab8001a09498af00001c806008a73c004008062fb0005f4804201e0000026,
  0x25bdd000100800509037e90801a019e94005a080012508005a70191990064a4ce200128082edd1000050803cd176f80022055194001208008dd072690802047b0f0000a0802e7f0008f481207c8f8401a0080529d02807c807808c62400180800a75001cc48066080076d090a3080c62011e400780961c401842f77a4002aa9dc58003c081328f00126080023ae52c00420335180004046890001e080139d00876c811408001910125ac82f60801e2f116a80818a08000973c3834801e08002390800257064ef10042082f38f000084801808018eb000f5480080800059049714800a1d4048003608000c5080021d01c3d5003c0b18f400b4080008902a0b4801e08005cf149cd0800808159e30002c0801008082bd0070e0807a080558500062c80c0089d2c500002c80a808016eb007b5c81804681b400240802ff9097004808a08003a100e180816808151ed000cb080520873f3900003c828a0800be900da988076,
  0x1a62a0004608001f30106a4803c0519fc001a08000e91f16a880f4080094d0041408042022cec00380af2c4007608b705b000060800610551c000ec8e348004e8f375c00041782e4001e3855780038026728001636021c00600800d0361ed8c803e080099b058c0080822c04fc030c080b5af002d3c83840923aed00003c81e21222b800100800b1b0377e8805408003ad19cdd0806619f674006e042d58000ad5f6b400bc3668440006678c10001808021590191608034084b4670003a88026080033d98db14803007b64c00d2080279b047f6880180420c800180800e2f51d6e88042080c9af003d3c80760802c35009be882cc0800853006740802208021f5004824806e08005db0dc5e0800c02c048000408001c10283808036068cac00d4027f5c0004080e027000a4481fe08cb0802be08024170cddac802a08007cd8edef88014,
  0x8021e9001e0481200800e6b01870480ee0800101080067900fdf900482b234800080800a8b135ef8803403fb10014c081fd6b000548804e0818721000104801c638ff400020579400070a8f720003808059e300083080060805035000cf480dc2798c4003c0821b7500006c80240801183002db480d2b8765800c608012b3000d748020081127f0017fc8210080052f5ef24c80840802513080bc4810e166c2802020c9eac007802a984010e3ced78003008003f5005ad88008086d3630001b8801e080156b002224800c082ce6d0004348034082e729000594802611db30010e0e775400a6bc20f8007808039bf0006a8802abe709400200830937000124804227d64000060803dcf03ab8c802e08000df015978801e22815c00a81cb324017415255c03740801f51003bd482340849d5100007c816e08001b1080022d042969000608023d50cb96c800c4f2a940042080181300dd508018,
  0x8058c700a21080dc0804a0300163880080807c810012f880120804c150274fc805a08001eb08002bd00cad100160488ac00020803be3000520801208001c90800373040e1d00c4080035f00794480480fcabc021e0800829d5d588802a0800d030017bc80fa203e200014039c28015a1c5534020a080161309fcf080600854aa9000030809c0802f2900e988806020fd78000208207ef00007c804e1d2fb8002208003f103789c81260ed3a800c0dae87800541a6220006c0a7fb8003e080222b0038e480461542c0000e08002810723dc802a08053870018b08048080007f262ac0800a82d2bc0038080019908002930643c500e201c2180140080da59006bd8800a0807f430002dc808c080e80f0001fc800602314000367db9ac007e0800277009808800c0259c0022e06f20c00540805e21013abc80ee0800fe9000f60825a080015b18677c80040802b3303c7a4803c55a82c000608e23670000608026,
  0x66c10005a2a2dbc0046080078d00af5080a408018f501320880421c091c012c080314500904c80b21e07c8002a0800cb500567c8048080f01f0000fc803e05e65801d4080233500980082a6224b9c0108080157f016124801008008e10312548002080002508005d50ff8810016040a940056084e4af0001b880782b1ee800760bc2a400c808001a5d4a9c480522b8108002608009a30aa38c802e08401f9000390802408005930027d8808ab915c40084080c4bb0024cc80180890faf00011480060801df906f9f0800c12c4f80024080474d01629080420a2dbc00ba17a13800da7feebc00c40b4114002408042cb02072482064ef028001e5498240142066be8014c0800f2500b57080e208028bd0024fc803208001cf00b73880405483e8006c0800043080057708b291003e687fc401b40800fb501d3dc8084024b94010409397c002208042890341288014,
  0x36ef9c00cc0248cc003c0800f5901a22482140800cb9014724802608d390d000058804608011f511abf480020faa180040080049360595880540813b25000210836208025ab0008bc80104a315400260802345082940803a084d9e30000b481440801c2d02d84c80e609bfd45000008802205469c005a08217d900030080020a19dcf000014802a0f6db801181c5f18007e08016190064a4808c41f83c00480a3354001e08000590dcc58803c4dfc60000c080095941e0b880facc731401ce5335f800740832137000050803601aa34002408cf07700001480220c4db800440801efd0087b080640800c410105a88336080052901aa3c80e41826ac0030065b44002c091e0400600b901400be02ac6000cc08006f70075d8800e03340c003c02f4940054036854003c080022302354c80be08006412d01c880300e26080008295e58000c,
  0x8ea8802720806bdb00eccc84420802ecd00a05080b6080800f00485c80c43f55ec003606927000080800f7f0028a0803475346800440805f11000eb08036b5c60c004c08000ad1864ec803ca3c794004e0801723003918800e38c48c000601f8d0000c0805c4b00ae8880180800685009bf8809a05e1c400060800281007b7880500800359049588806c8486f00058080046301a7c08020087911500008080940800b5d043788800c08026c3003cc0801408026d50006e880d208060370004cc81f620b698042c0830700020031f30000a0802363013884801408108730031848082267c900150080002b19113080b408010c91977d88036022a940056080aa590002308084080099b0bbf1880120ba874005829676c001a01a480004e0871fc002e0808d5f00568880f008000c503fca8812e0800409006c34802808000f106bb5c815208016e121a988807e093c7c0018,
  0x430ed00048cf36e0006c0822d6b000158800a0896a3300006c800e0970a8006011aea8000c080017500b90080360327f400a80355e4003408016e10064448042080d1bd0018d8801808002650e57288338080295d0096b88010080016102425884e20807d8d00770c801208004070c1b708076113dfc00120831465000060803e0800a930062848004063b7c009c0800a9f02349c80300800089032c4c8002030e8000f40807a0f0052c8808a01e2c40032024920001c08003a10045d8801802719800140812ec90003b0806408794e70000a88074145460001c0265c80056098174001c1ebfdc001208027950781e0800808015c50f64d08010080ceb7000ab08044081c44700024880e2c466bc00200803109001bbc801c0860569000114803c2441ac00200590ec0016099828000c08a1303000030800e08001011d975c811a025b2000b808000ef024ff0803c,
  0x2e83fc010a0815c7d000118800a08bb98500003c805a080031d058020806205d7ac00700800d3f005514823408005fb028ecc8044080008904ad4c8084a60c0400183de29c000a081b973001800802a0881f1900003c82a808006176c46348066a119d000dc038808015ec9e9fc0010081757300020480481ba74c01ee0804445019ab0809a08014a1000e0480027fcdf8003c080119b011da0801c080597500dd88800ea3beb400120808411001fb8800c543a90002804e60000800800c3100190080a808004bd0148108124080035b733278801408030ef022240808a0811d77000284804c23505c0038080e8db0017d480340ebe8402ea081023d000bf8800c0800049944ad0802247febc005a080243d0193088018080016702fa4884ac05ff9000283e5e00003c082f87b0008588006080001d11b584806e0800481023320803a080ed3d00080481082576f4003010548c0026,
  0x8019c700a57c80c60800de70097b8808e08009ef0091d4806e08016db025be0801e0438ec0042080028701c460826823ecb00030080035b19d130801453bce800a20800abd16f244805e8161c8000c080042d042db0831a0f540402380de36c00d808001a52dbf6480200801ac90b345c802805cc4c000e438a10000408012fd12e028801e08005bf01e3b480144c449400060801697007318801801ac38009c026e9000422cdc4c0046572c4000a808134b7001cb0800e0800ae7001d84805808000a703d02c800e080aa3500b408825608001d3016c2c805c02c41c00b22856c0015e08166af0002148172080080f003d208008167fb00046080170f03dd4c82ba08116290002f0816c0800a670037f8801208019810c231c801e0817e4f0008e88008462298001008008bf004cc8802c0eb31000360814cc900151c80120886b2500014080cc2314a80004025c200132,
  0x59ca84001e01c2480014081f9e5000160802a038dc4001e06c6b000521022ac005c092122b000044804201a5900004030f7800060800b65001e3c80480216840012082ebd100016880020cb434003008016bd2ab944803a08004630203d08036bd35dc00080802849000dfc80544acbc4005a0808c470060288022080248508058c803608001fd02a6a88024080004710d28080b043eda001121120d401b201e8d8001211fd640082081d8eb000ff0819e6f12fc006c081f4bd000cfc811a03ece8001a080377f00125c800a019aa00008080035f952a50804802fe40000c08025930034b8802e0807baf000c9c800c08008a503d19480c608074b100fa6880320ad98401440d8b14000a576bb802001895d8013608040c00900800083076cbc80503db9c4002ad9abe8005821bf280020025418002a,
  0xd1920004e080010103319c80403f5e8c000608032b700b0e880062bc41c00147698bc00dc34206c01ee081f65b0002508006050c3c004e0800b15002a88802e0815aa50023c4802a080085f0065b88192080022300690c845c27093c008408017ff00288c80080e9f9c006a30f270009e0803e0f00fa6c806a0820333000300802008008ad1bf1c0801e080114709877480481c7644000a4ea0e0006208045a30036ec80040802239032904805016ab7c001e6810f80010080022d7381388020080128f00afe880460a2b94006208000ef034468805a080089f28da3480b40801c3d02a47c80300884c2f0000d4800cb11f840016080034702e3c880200804997000338801e28318c008807a544017608000970842f081c205753c00ae48dfd003de08107ef001244817248849000600a1550003609d2840018080008b08003050ea7ed006204b9100076,
  0xe6cd000500800ec357d550802a0a6c6c0034080bf71005784800804e10400166e10d8013261c4ac00e6080025f013178805e0e438400080525c4002409e53c000c03c85c005a081059d000b1880ca08001cf08001eb037d4d00200802a550d3ef480ee0800a7b1c2cd88050080fa43004418802e170dfc00b60c0e90001e0800b1b0328fc8052080018d02997080e403f40801d40807e730038a085180a06100006091f9c00180af984001c05814c001e08000ad08001cf06108100440806e770006c8805a8cd7f400f608001af248e588004080003b08001850e71b1001808009a90017a0805003128000301311e0001c080099b06dde8805c0eba5000f408c142f000018816e6b66c400080803c3500905c800608856cd0000b0804c0543a8002601d6d4005a1c10a8003c0325c0000408018df00fe5880b6080022300721c81c8656bfc010e,
  0x803b21005a7080c4d2c378005033a748005a02f594002808004c1003f8481b67c72f8005408001a509147080561def7c01d80237e4002a08029f30009c080143adeb8006c4a45c0006637720c0078782a8c003a08008c364ec908192080115f0fb46c8038328d4400185f7e5c000a12b388008a0800e2101395c80144eafac01e40803c530017f4805008fdadb00002c80541263c40046080a213000420802aa9b4ec0104081189d0001548202192480008ab1b75402900801cb5001fc4804c085c2c004408073bd0004b480300cf63400580868ec00327c8c6800064c5aac00301ad85400b2080409100d728803c2a4b3000121f9af400360801a7b000de0805c1e9aa80012080107b089d5c804e024dd8001602313c005626ec9000ae087b9c051604bab8004c,
  0x82a7430004dc809010e7640022080010d179a60802008252130007a0809446378800840807dad00033080085bb0a00762080139f021d3480ee080089f1a694080481075b0003e080c4910002cc801817b08400340800241047f7c8014b2f6c4003a08011d1006c0080540823a89000a38809c08039bb071760800c3bd0a8006e0801e0700df34807c0f0204005a0800013286980803c080c895007458801e046c74002408050d50012fc802a080023b3f2f1080082000007ce392080460eb1f4006e19fc58003008117710000e8812612134c001008001c90503048032080042d005128800404668000420842b6500005481102e5d2400de3c5ce001f6080392301cdc480121f44900012080026904d274806cbbb50400320808cad009530818a08013570ae96c81e8085c65f0002bc80de080a5cb003b30812a08006f108c334804439793c000a366ba000180800e092755508020,
  0x8000f1080031304c33900142c1d70001213b07c00fa080055d2dcfd8801e116d24000e021140006403d1e8001ab1287c0096080b91d0002c8807219211c00ee080c767000348804a080760f0130fc804ed9e5f800ca080043f501744803608002a1006d6880cc08000e508005d1016ef101caa115e4017ed78f800024080ee210004c8800e08085f9008054801c6d833c003e080b98d001348804c1105b0000c080023b00a0c880e00800463b75888802e081bc9b00056481f208007e1010e1881b809d25801f608007c314dd2c800808070cf00db1c801e1c9d30001601cb240066081ec4f000cd8806208000952b909480180811f4b002cb48040aa23a4009206ad8000b2192a7400080802e7f00d73c80b81f0b9c003608002f900669080c00287d000180800455012180808c0803235000958804e08016d300370c800a08008bd0b66288044080006d08001cf16ee51002a110914000c,
  0x86859f000100816e08637e70000dc8018105f5c00183c1e1c002208032cb03738080f008000fb06d3e080420895525000054801808006fd1efe1c8032080037100bd6880460800fd30027e4800c0800acf083dcc800808d1c4026408047510075c4803630c260001601db14000c036b4c003008012b900cc9c80081563ec00043312cc003008000a3080018d022b3d004a051710002e28788c0098049c6c00d808001b108001cd01a1d5001608001cf0111488072080014b09dee480064c2228021c080002508000470e1961003e0800f3142bf84802408008330b80b480100824feb0005f4803c062b140030080068500471c809c080c4cf0017f480660800287030de082ca10c4f4004203ef580062080462700c6f480060808fb9004e08800a0803a870212f480aa08011c50057b08370dac1f000560808333009524800c1b2e4c001e0804b13028f308060081490006008002930bcb30800a080c34900948c8042,
  0x208c000600b7980009408021f10012d8801a2c945c02eec6098800060800f0d082c1c800a0eb758004e03fb9400185fbddc004e42aa400012081645d0000fc80660800edb0015908096b86f8c00ea080a4c3000ab080ba2d1c5c000277e2b800460768fc0050afc264004e0d9210005e039144001ea558f800060803ae501babc803e080a4cb00b0f0800c080321701b7e880643800003657bf0c17a06870c027e6fd9c0011a0802363010f6482ec08002f96cf4bc8026080c145002e2880066ddb64001241f458003a080016f02d74480f004016400022c6da0008e082808b0001bc804e13f2a800320349e400d2282460002831eab00006080020b0f144c80200824643000a64800a31d670002c3d4d28003603be2400060801541001a2080fa0800b9b009a8c82ac2d180c02ea,
  0x71e00800bc08079c900256080527452fc0080b7034c032e7a0a6000bc0801d390081388040c22e1800b00802acd01e938800c1714d000345b2fd800da024ebc03cc080f6070014548006037af0004e5f535400160800989002418802a0801d21003eac80260a1018000a055cbc005c08009fd957b5c804c08005090800581006535006038df0c00068383f800146c6650000a2a240c001e5ddfe00002080122900e74c808804e4a4000e080017ba7c4d080460dc59c00b407f8e401f208000c11acef8811612f244022602ef20004a04756c000a087744100013880260802e25002d148058488e44003e19ba40001e08018b313faec800a08011ab000e10801208000c1506454803c081c0910001bc8006080007f099f1880062ca3e4004ed0482000420800a490110f48090a34934001408014b1001354838a,
  0x80028301e488806c0802b330009e0801608005d1019d3480787daa140030085604d0000848056080c4bb000638801c0806d7b0006c0803c0cb1a8002a01d76c00620279b000660e5c6c009014c62c00520800cb5437e20807208001d3015a74801808c55c00060800017580e00804e08007c900b76c80f2313180021cb51e5800f423bf20012208001df29e304807c260664000c01c56c001e080ace10007508006080247d018c548048076ca4004e080006d08d4c88018db2a48001208005f301770c80f8080222b0006a480ac20c87401f408067bd003b84808e0800107025bd88032080277701abf4807e020968000c080191b005180806a080efc50002dc81fa0805c750052e88060080074b002c38802807a9b8005492e80000c80801fa502f9b0805808001cf0c714080c008e140003008039af03d3e080bc7656880004d4df60001808041150014d0800c,
  0x8003df24eb9c8010080002508001912dc8f5401a037e8800d60674ac01320800419264918805001c2c8011251239402d608071e100d09882e8122b38004404be00000c08026f5043168803c18cfd00078986f80001c08d44550000188032082f1410001e480663cc458005a7a8fcc006c0802cad077974803c0805ca7000bd4802a019fc000603dcc00003408013c32302988042851a0c003c080296900600c8020080875b00071c81180800407014334807a095f68007e04f37c01ce0285a000667510dc001e080307d00293880160800455af8f3c803008030e5020afc801e08008f9069450806c080011908002590237a900360802e0d01ae44801408000970b17e4803a08019c7006ed083bc0892af70000688270080d77b007e58800a7c2f0c00fc08696710000548012080b6a5002ad8802a10e7ec0006080348b06286880680800b93003b98801c080018d08003b3018901000c0800aa940b3188038,
  0x8fd72c0038080285d0c416c801e080044f0f50c88012262364005408361250000f4806608018eb00c820803c080d3fd000f8880061b22cc009008d41c001208001d308002810168b9001008017b90024d8801a06b19400128961a0002a084319b000044805e0825ec50003f0802c08a428002408010b11b25f08024080024b00fc68813608002f9080032b01cddd008a08272e1000b58801408000f10800233062901000608001c9080029300d72d00244c6ad4001e08004ff34321080060676c400be0800f290bfa18806e4bd44400900800e716e00e484b6082d643000280828205abbc004604a130002a080074f0029ac80420836473000708804e0802821012e4c80180806d61000984803e080030508003d101ba910028b0aa800006030714001208128e3000150800c69b838006808096a90080088094315fc0001208006230129e480181808f400440807be9000ed4801e797dc8000c8d2ff000400ad6700032,
  0x80016f0817448032080006502312080160801327036b64802665b978009a035664006c080689900cabc803ed6462001a4080a321005a08824008006c5018db882ee0800a9302825c811a08033ad012f98808e29880c004e569af000320801615023d5c800a8c4b28001e0800a810ef48480481d6cdc005c0803481039b3c807c01de8c00c2080166f000a88804870284800040803631000480800e028bec001605e8d8001e08006b902e8fc8038080b6b3000ba48040ca76ac003604aca000420806c730002f4803070d73c0008c2a59c002208021dd00a00880241cc320001408bda802988a85f8025e0800c9d01bf6c839008046c7002844803013419c0068082d0790004fc80043a242c005a080017b026400803808001b104a99080640821d8d0000a8801e086605900009c803208016af028958803c5a2bd000060801c1300535c80120801e07029a80802e,
  0x80004908000b30cd611008a291e0c049c08001610293f4802409932a1000024810e080004308000a70e4601014408022ed08fc5880320800a970699dc803a0800e1d0367e0800208189050000c480480825349000704812a08011a700c2b8811410eab00024080070903ddb8800e2ab104007e0d9f70003a1652940008080808d00062c801608004e1026b80806e08013d90f352c80488cf08400040800ed5022f8c802a089c517000078801408001f702f7b0801e01d894003a080094f001ce0803c083537d0002b8802abfa48c00b61e126803640802a73000960817632c5cc023a148a80005a0bcf23b000004824c0801d1b0008b48046080038f00544880120801021084e04800839188c00d6080020900c6a88006358854001426837c000a0802afb006d80800ec5fa7c001c08000b54284fc802a01cb18001e8997e4002a147438005a0282fc0030081a11d000264806e080055d006b78806a,
  0x802c5702676480760800e7500a1e88014080085d00f3508016080013d019e9c80440861e1f00002c804226a998001c200be0013208089fb000864802c0a0e1402260801c0900b2c881a00809d9f0002188106080032b2356a4802636c8000064081c62d0001f880140800655002bd081c6080076d0118bc806201dec000464f46c4002c080019905750c80720e0978002808195a10000a8806e75397c0084083260f0001f480220800b89003180801208b794000608004690bebf0807a0809a0f00114480a20232b80394080010131905081ec15a6f801940275f0001c0800f4f0722e880500b77b8001e532c24000c0665b400280c542400420801145312f908170080078d003e50813c03bf58006e5bd0a4000408002dd080043f00a6750020081224700193c800a2bc3200036082a02500015c8032082ed9f000130800408013690676f88090a7c238005008010a50086c8800c,
  0x8013451dd3a0800a08000ad290f7c800208003fd00c1588034080030500822080380804efb0007d080041da4080026083f5cb00022c80245b42b40088080010101e63c80a408014e301d96c849808059ff000f44817a08001f30dd8188058080b6ed003318801e285ec4006801bd1c00be08e91f500006081a44a524800ae08005db06315c801e25d9400048080015d25a850802a03ba8400262cfc90001895cc60005e2433b4000e08000bf11ec58802a0b4754000409150c001a18f278001802f908002217870400120800da34bc4e080320807ed300170c803a08003d100826881b20810b830002248196b1fa380306046be403d4109a5400243db4e400280893f400480801d3f02e8248014081ed3f00080c803a0d0f80005ab1d92c002498495400080800b1565c65c8042835bb0000408050ed005e988014080024b0068c0804e,
  0x80276b03f41c8030d84c3c0016080618b008430810e080064702295c80720800841005250806e0801bbf001d3c8036080015d100e88807c171690003c49e4c8006042ea18003e08022db00193c812c080668900080c83e20801feb0054c082cc0825e4300011880a80879c030000388084080033b007030800c0800dfd664288800a080b80f00266480480801db701edbc800e39dcb800160807b37000a8c80840802d9d0077dc807808015c100bf648032073630007608640b100003c80121800007b4e3a0802c1c5988000a07845c000808032d100b66c809002824c001e08003b302cd388024080b91b000dc0801608016a9001944801208001a55fedd0802a08003b90132fc8576035d9000fc080746b0003d882d60804bd9018cb480fe0f90d0001601c68c000e7048a800103e7d3800060828fdb00030c80720c772800060801a3f018d4480862d90e000060800b2d063b8c802a08009f50246408030,
  0x2218c01ec0800eed002a74804c033ef404ac441c1c003a08004450041e880060800a850622a4800c049aac003c08040db04ecb4802a08af0d3000018803808002e71af468808208002090ca2b4804a2354000010086e3d5000060803612c024003008007c900495c80c00801529000c848066025c980038080063d03d1f8805a98d26c001c08043f1027804810477b004000408652c0024c6239400245da1ac0038,
]

theorem S0 : RSFrame.seg 52065400000000 52065400997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100110514114151554104511454515514511514104045541511445010414504504515004411104514414450504510114455514154050411511514510010501541054114550415014510515515511155414454145114450414055014400514554100511504454454455100501114410455514114510010411541515400554001155514115054050114111551014515514110415450505514414414000515540501515515155455554555451455555555515555155451555555455454455555555555555555555555555555555515555555551551555555555555555551555555555555555555555555555555551555455555555555555555555555555555551555511551555555555555555555555555555555515555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065399991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52065400000000 52065401000000 52065400997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410100110514114151554104511454515514511514104045541511445010414504504515004411104514414450504510114455514154050411511514510010501541054114550415014510515515511155414454145114450414055014400514554100511504454454455100501114410455514114510010411541515400554001155514115054050114111551014515514110415450505514414414000515540501515515155455554555451455555555515555155451555555455454455555555555555555555555555555555515555555551551555555555555555551555555555555555555555555555555551555455555555555555555555555555555551555511551555555555555555555555555555555515555551555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065400 * 1000000 ≤ n → n < 52065401 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065400000000 52065399991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065400 <= b) (hhi : b < 52065401) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065400 52065401 RSData.cov b hb hlo hhi
