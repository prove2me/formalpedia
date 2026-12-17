-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065365
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:30.813219+00:00
-- url     : https://prove2.me/submissions/cb0f12e0-9657-4916-8654-4ebac38f814e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065365. Every even n in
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
  0x3362d404c008499070004748032ad3bd0003066da3000180803d3702c5c08016080406d0266dc80cc1b40ec000203f778001e09fa9c00521103b8000c0f180000140804d2f02d9b8804e01f2dc01fe360a4001cc1f9bd8001ea5d26c000c08011a501ed44808ad5d8c0000c08000b50800137023a49000e316db400e208049630013f880325f8abc00180d99e4004cbff90400c6062850025a08002ef33aad481780801e0b000b04805c0800f43597094802408019b50049648010117cfc004e0801cb505b710803008016cf108150800c08001618dcf188006081cdad0003e480200806e2900256c8022080251903eb088026080803f0002ec80100851071000054802c042c040016080019902c988800e080154910b794803c080107300c3ac80040802d43002fc4801a1b5f1800403501a8002a01a97c000e02d30800dc080d469000e409624,
  0x89e3b0006207ed0402520802afb002218819069d15800300804c730007f8819408001eb08002590302810280080037103fa80802c03a898003c1469b0002a4020f400227f2eb80036080612d012aa4803e08e1c79000050801ccf21d801c8080009d0800125035b690042020454002a0811461000390804e15660c00020800133027850806008006d9003410802804f7a0002c01aa5802580800e8f004ec88124b811f0006202f074007e03e6500046a1f40c001e08024cd060c78800e0e0d4c0006080260f0238a080640800e570560e882a8082a5e7000818800c082370001c12aa58007808002e7048ca88014291ca002c2080018511109c806e080630d000400801c04144800260803217003674807064e2dc001208f778003608018d70423848038080019100a384802a70c0b8001295a614002808042c500cb34819209e790003e,
  0x80061f16f3a0800a0809fc100d23c806816be2c005e0800ef907db80800c08007271352b8801808006a3007158801208005c906503480080800a9903c3d480780ee804002808000bf080010104a04d000e08074e7017008806c20e61000b20801a7d0bc7b48018080107300264c804e377a60005c081631b000188801c080097705511080b407cde8027e08b93b300001483284571c4004a318868000c03497000b2080207701e2ac801ed0ef9000380802a650019c080ba080cf55002b3c836a080001d0f0a08807406ad30000a0816f370002648024119ff4003626fe6800c20800b99037ea4800408100610002ac804e1147200050080090723ac80802208003a94a0bec80180800cf1003dbc800608000b508001610891010008080207d000bf080600801a23019330802a08013f90339dc808208001eb01a0b880441ffcd000543148880046080011903a4c4800616fb90005608005a701825c80361faeb80034,
  0x8c993400442382bc00240c2c58d0000048078080052f00ff5c801c080035f0af02c805608006a3007310800c39faa800287ec22800080ea48800a60805d31003fb480240821b45000bf4803c066a44004402a82401aa080006508001d30accf1010808053f50060a0809a02622c001208000bf0800355019939008c1ea87002700801541039730824a01f3ec009e08010fd0013c0800c08087850007a88028118668003208091bd00b6bc80c03bc0d400280800c5f0173c480ba08e7287000030807a121204001e1d4e800040a071000024146928002a2f6d240006306ac800900800209006d988026257a4c002a04da68003a0809b7700210c8014083bbbd00026c803a9a258800200801da7002ff8802225f50c001208002950058e080b044438001f6035304018e034258040826c7f800e4161120007c080017511e2d88044,
  0x81acef000e20803c02a77801e0085ee5b00018881e628bd7c00240df3e4007646681800500d0da8006a0800577003f54805a080002508003a906330100060867eb500006c801a0808c53001540804001adc0008a0764dc0056082ee5b00008080340423d8005018210800b808f773b00004882340800b03006a20811a4acc34014002cdbc0012d7ca980016080149f226f14804a20b8f80010080007f056ec8804e1333a400020802875000a2880820809ba100030c800c4e756c007ac6024801d271a0fc00de080794b00ad588002c2cb0c00880d97c4000e080bc5d00026880a80801763000a4880c041e2f800d8080386f004c18803c080c3ef005410819e0813685002194807c08010b10025d4812c0808b5d0009cc81bc0802cdb00b37c8002322fb800360451e40010100000dd0a58c809e0800eb7005c60800a0843d1d0000e48008029af40064,
  0x801e3d02eb3c802c2121bc00461c4538009c0800bfb911370806008039a7003ed08080080094f028990825e0800a3d2735b4826201ef30002c0801c4f007408849e080078d1432648028145a6400200800a8b2b2ea480063c92000022d37e8c001203cf78001e040c2c000e0662c0007c246c48002408b8000026080413f001ffc801c226e24006c080a033006a5c807e0800445130ab8801a9c688c002a0800eb90175a0807608001d3027c548180202be40006085d6c70000788014080325905870080c0083b6e7000680800a08001e705bc8c800208008e9002438802201c26c0038033a24006a08005091d6be0802c08015490189b880040a5d80005c0800c07011d28803a17667c0024040c8c006e08004c10ded908012c19c84006601e74000f408038dd00805880cc0305400008d029b0005408007c30c8d38804201e53c0192,
  0xbd0b2900000486460805215001d10815c08016f70033d8802c0808c0b000260802a02d13c00288e833c003008004a3288c248032086e12b000038802a080035508004270081650012080f46300170080280800b1b0069908032081437d0027f48012080017501ed48808408133bb0001608030080bff30006408012081651f00065c800a08009e320248881101d9f98000a080116336188480024ffcf00024082059f000ec8804008004cf0032b880062c74d4000e0825d11000d60802a0eb9cc004608014bd172080806c08218e300097880923d102c0072080ca09000ee0820a76021c05b838446c008e0be500000c0265f800020801ae309aad4801c0807d7500063c800208372bf00029880400b22480092135a84001864d98400281f7c7c0050155ec4000c3e04f4005e08003fd04ed50801208008270103a4800808072250002e4802a0800a57004b8880760805b1f000744800e06758000fa,
  0x800329009c84800208001c10800241041769008841a258005c08cef0000c0801edd004318806a1d67e40002094dc0000a08009a300f7ec808066628c0126c0f0a000540804c33000d7880a2022a9c00040800823059ff48018080e8e10033fc80064052100030080011502d8d0802408001eb0074888036080490d001c2c808c080a5f700084480780802e19003cf48024080703301c42484b60806fe3001b208216080314b008b0c800421a13400260880cdd0000a0800c0437f800b45634a000100814e2d0005408014d5219800822792c4000606b1d80024dbeac0003e06cbb4001608009ef0770e8801208087f70002f4800c081270100081c80d2081a20d0005b8804e03a80c0024080051b0cdf5c804296d4100042080010d080035f030d2d003208000ef0177288012085d4db0000ac80f4080033726a81c80d408fb17f000044806a5816a00084080224f0014b880e4080163901d010804a,
  0x269fc00120f09b0000413f8d800140800755041200802804de50000e080a4b900038c8052080008308001012656b1000caee9e80048080e471000e2880ce05fdd4007c02afb4004e080044300793880060801aff00ad4c80380805705002ca48712080102503c2b880740800fbb0e029080544976380006080099b06322c802a0f023800588d5ce8004808068d7002598806626b02c009608000bf01341080440f3c88002a0592240004308a9c000c05c90400087b72d4003cbcce3c002e080031d031d1080f0171ed0009209435400be080f48b001ef0800e0803a31001ed4802233b61000d208007c900237c802c08019330191148082087fa77000090801e080006108002bd05487d002410b7bc007208f945b0000488050046ad80012080094fa118148604080014b08d75c80b41aaaa40054b12874008c08018b90071a48006081500d0002a88016,
  0xbf1200016080636d001194802a08000e5843060802608008510434cc801804852c004008038410008c4803e080017f0c8348805e2a3a4400120800a49002c2880126e391c008a4c45b00068a0058000e2081aebd00141c81fe080e13100714083900b892001ec0830521000108802a1d8eb4004a088768f000020802808000d3274e9080920d0ef4002408006df92dac480488a6bbc002408eb53d00001c801e0f56f00024080d9450002c880460805d0b002c7c80080806b27010d5c80160800e6b009f0080305759a0001a193784000a040b48003e03c2e40094080a9bb000b3480e00d23a4047a080576d00260080345b5f18001202dd7400540801a510e27dc808c0cadcc00e20801253002af081104c0c7001080b2e4000b80800833367290802a0818edb000a8c80080ac2dc00280802c6900264c804a08444130000388034037da00026,
  0x2694000320807e2f00308c8100080468b00492c809084b1b400800ec23400120800ce32164b881fe23820401080821a8d00032c8358080694f00023480aa039ef8019008002a108002dd02a589003c08004eb009390800c29b878008402e0b0001408010f3003418800c080fca70002b0800408248b90000a8801a0bcb50f00000480100821ea50001a4804803473400120800065153d80805a080043f01a43c8062214dd8005403b2a0004c1634e8001801a4a8001e2ab1cc0056080064d0035908106100000b8f12f4803e0800745005d5881f2080b9d1005b54851608210c700042880fc03146000100804789003c00800c2d9378001e6deb7c0062050c080052080011906573c801a0801fe7003c70801608000bf3ba6b4804e08005f309be68801e0805f350009cc801e01d310000c0801a170a2288804801a628001a0803835008eac810808039bb000674803a0c0b700008,
  0x81925f00024480460800d2101a92880485184d8000c080004908000e3763b0100124282bc0014080135d03b22482ce080007f048828800818d5e800520800a67016e54803c082cecd00012c801401fedc005840182c00e01256d4001208005a7022ab0802205804400140804c07000544800a0816f9f000150804a068e04001061cbfc00240800067d65d44803c75ce340084080475100096c803c90071400f20807fed0006e88244080a5df001a7082ae0800c95002774809003155c001c0802a1d00318c800217be28000a085b9090002048074d81a4400280800d55002274827651fae001800a8c60005a69f894001a0805053000c58801608028f70019bc80387eddcc0042080007f028dd8800a08469670000cc80620d9880002e086064100005480020801a6b00c620803622daec00040800f470086ac801e080058f0dfbf0800e080f02f0021f48006080999b0095a88004,
  0x801271011c588074080136d00167080e808003df007f8081b80630100030a23830005201ac34001804289400ae0800c73063480801e232524001465893c003cbaaf4c00367cb3880012253f6400460809ce90017e880cc080b10700033081d4080760f000228807a31c514026808002cf00ec0480e608000b503801880a80a9e25900000880d208000950185cc819252efe0002203e8bc0012080187d01ea98802adb353400060800e172fbdb880260807e6b0050248022080e5450035b8808c0801dd70a4f90804c0802fa5007668805042014800de03ec740052080010108001b104456900120806193018024818e0c2f68002a08004496fa5f4803a7c2b70001a02021c0046080020914f8b080ec080a05b00390883360332ec02b80823ced00027480b80b931c001a0a50a650000088028080052f01f4b8803e0800edb009524801608002a14f72808012753c6c0014,
  0x8daac10000248060080187f024c548018080040700e30480321cfe500022080b6870012e4800208007cd463b28804c0810051000c30807808000591cf980803008018130013208014089c913000058804608f52c002408001610faefc801408341db00022c8004025e0c00c014dad40264080644f00069c827c371ed4001e03ea1800560801c4b05fe1c808a080970d000968800c08011d13b7aa0801e04456c0088080024b01287c8012584a900020080017f05e3d0801608010bb03da94833e6d97d8004808001b1008758804238d13c000c201c3400060c5ed0008408071d10183f8807201997c005a0801d410daa108010089e09f0000f08008452fc0004c0aa4a80036084ce670000cc800643cd7000780800ad929cdc0801e0880b39000024800608003a1090588808a08018490842948068a088d4047295c130007a156c04006629f1b0000608251a100053c8016,
  0x57c14008816227c001439bc8c000c0896d9700007481ae6434e8018e0800713003d7c8154585ffc03541e3a2c00026ef3680004080074b26f82080904b31800024080663100bc88801a562ce40060080005904b80c800a08001fd117e70803e471c0400887c820400060800295080033b005ad90018129d08002c080124705a83080660808231006974801808000df100724802a080337900424080901344e0005a0808ce9000bbc8024bb4a7c0022131ca000605bda60000808074ab004c1080dea5625c00180814bd300290c834208004630139a0822801bdf002e801f10000b83715500072080546b010b24805c531bd4003a080017b07ab808044039f08000c080132d009be0804808058bd027cb08004b4c588003c080189d1c1d908036080c905001d94800803f85400280806f3d002ea48014081192f0010cc800a080065b0722b88012,
  0x800f53032a38802a08d588d0000148036d77838000608123cb00247c8030ac4bb4017e038d60017405a19801680567d80060050bf8050408000470865e08050080a759001a80801e2883d40006164b78000c08008e100c760800a08000e9080038f0358a5404a08013c3330f98801e0293140018080210d0370cc80180809299000b24804c067e3c00020810f03000140801e08002a5032fb4800c080013701e98c808a2a65980034080050b006e7080382bbe000006990004004e77b6e8000c3314c000244bb2e80018084b8290000388004084c1c50000c0805c11e6580012080510b00043480420813d2d000c20803c23e8e8001008007c30026e8809808322d90000f880240800757003dd0801e1937d400060414c8006a140e7400024cbd1000421999940070080017b54e19c810e080153d02a3f0800213ba8400c60801253080a2080ae,
  0x620d00036826134016208001e700c660806c083801700034880bc4479d000ac08050c901c548800e0802627000a848004080ece900024c8020acbafc007608008e100a12881b80202e800cc06c5e0040e028d5c00a0cdf35c000e082a48004608119390002ac8044080a9b1007a3c80700895ab900006c803608000c7080014b026059002c46f850004e08000fb00e894801208009a31287d0800ab6fc64001808006070030248200145bd400280800d015d918c801a080079d313a088046080492b0003fc80080800a6100808c801623b86000b4080083f00f9d88032080adf300b05480e80993ba7000024841c080be210041bc8256080e14300066081ca043f9400309427ac0052080015b00f7f880260800c4100120480160800b6503d1d0800205867c002408013af0104748046080002f055c98800608017c9014c04805401df7c004808004bd0417e4808a0322e0006e98512c001e,
  0x8e02b7000060800856a6d0008a0800c73001afc802e020fa000ea16a1e4001e080040907f6b081c8084646b000480807408ac1a1000028802a080049d4f984c8012080059f02aee0807632223c022207f7d0009621e304005408005a75b73dc802c0800d0f0f2b4c80249bc5f40072080089b929ff8803a08001a50800371013f7500180ff39c00123012f0001a08002ab04012c807e2927e00010026e800062080cd630043ac80b40802cef07166c811a080044966ac60806c0fe5a801c855a31800fa744e9400920af1e00064646428007808000950800119288049001408009f718574080160ea44400a20800b11040110810a0800d2100132483a01333bc000c59937c007a09f664f00001080240677d80004080062b2ba3a0802a0800871002c1c80bc0807e550062148010080ae05007fd48018167e4400200801f0f000ea480061844a8000abc819400ea,
  0x8001994f1814843a03d63002280807e790083608070080ade7000c00817608004271b8d6480662bb35800402786b8001e083b4550001bc807809de9c002c1765fc00060cd328001808028bb0228c88034a752600012b781540018080026508006d900ab0d0014080069d01cd0c80c008dbed100002c806a0800101080026b023551000c0804f3f000d08803e08000d310b9ac805e0802cb3010f80804208095890002ac80800804f91003acc81a208de28004e08030d700a32c804806f48c01a44db58401340836bd10007dc8154080004f1ab704831825812c000e080195b00a628803c08006850c335080281ff260008c13dab800280801ecb13ab98803c080709100054080363defcc00680800acf005e84804e0867ae7000028801e080035fa808a480b208d5bb30000188038375ef8001c0801a7b001e608020121ca0000453de58000c080161b0657c0802608002a108002b3013965000c080247902303c835e,
  0xaaca6c01940720bc00820355c800260801e0708a0c4803a01b288000c08002abb0ca00803e08001a31921cc8042080001f08002410df7010036b3ac8c0078400e04011e080134903685881200f0fd800067ca10c000805977400280b772c00f222f41800280802c690b1e8880261ba12c008202743800780890e80314b288600048080082908cd508048893b0000300bb5a0022e075fbc00f00b27140004080071318678c802656ef9000640dafb800440404c0004602f4cc001208052e50141f080720831b8500009c803ed9e1f0011e01e30c00720800455012a508054082b0210003a8805601d26c00f40804d8d00042c80140801ae301792c800a080156704d658808c07d9000006082eb6b0009a4802e08000fb42c318801802737800320a9ef4004601d9280018080738500079880d2,
  0x1d971800181cbc48005a0a200c00507a9e1c0052064f500126167604019a08009ad274630802e080724300fec4801416ee8c00b804d4240006080078d0192308014080017500db88800408000f1080014b026b81001412b368005463e1d0001808003b953a08082882b83b003ae21d5dc008403ca240082201bb800180800c830014b880180800949004338800c0800251159f30800602835c002a08009f7066bd0801202718c0032c90ec800d22d346c007208001eb08007eb00bd21005801f0b0006e0802605093104809cb0cce400222caa08004e02dec40078a3776c0096080201100ae60802a9a62b40012a3f908001e0801025003a5c8036d50e40000e0806fbb001a5c8034080036d0047f480120800e8f11a3a8802c08000bf07cac080947e196802f6080577702dbe4817211782800540800e09051d20804e,
  0x80569b0221b8804208004b102c69482460699d800f008055e70007f880f80815c730004788036080023308002510563cd00421354b80006080021d01a69c80581ec3e4005021d424000cb314cc00120804505002290800608033b9002024806608002bd52ea18803c0b5900003a0f26040374200af40120050884009408473c3000084803208072cd000ab8802a080349100e86c8004085af110000e4801e080013d02a3c08030080157d1a4660809c08002cf81e8c8802a20a06c0012080b6b1000f3080240801ca5008c58802c42ce5000820800b570054b4805a9a3938008c087d93900004080340801241003b888008080316d00398880280300a8002c076d600034044988003002a7c8001a0800af10b740480280800101080038b0106ed002a080026917070080660dd8d4012e080005904572880720cbca3300000481f808001751c333481fc08195a300021c80ea080f54700055880e60cdffc000a,
  0x4456f80042305d54003e8c409800600806f1f006bd880ea08bd12700005c8058080063d0ec25c80180800bf50029c48026351a18000a080122900264c800c0802a0101862480c801ba040036baede00028080050302ae70814602d96400e20800ceb09eac0803008c6a002dc081a863000bb8800e0804d8300872c8060080183b00b0a480720dbf28007c08003a9a68f3080c0084cb730000f0803008001010800617013b3100aa0819697000304809c080085306d7b482ac08009c701cf4c802a0800511b349588036080327b00bbc4807227a198000c01d51000d00800a13002610800c3260b80002ae787c00460800aed013cf8806e0800f25061e8c8046d3e540006608110f500095480080800e6b0069d4803002e75c002808006cd0e0de480300822f8700008480320806409004750846c08045bb03b8f8812c080023900bf4080680800949049bd08004062118000e08043eb004b9480060db0400004,
  0x8008dd11056c800a0275880026080283d0043f4800c0a0a9dd00001480180800d81097b64801c08035e7001584801a08001af0bec88808e04545c00440de07c001e0a96d8000608cc88d000044801e0806601006eb0807289f6b4000cc1dd74007608048a101543882905361b8012002291800de080fcb50005e4842c045a3400340800259084ad4807808007eb07aeec802408005093b5704819a0829e3f00050080483049f0001c0804325000e88800c08001070743a08008080ae67006c70802206d8b4000e0be070003c080069d005b888034080ff710000f081269f744c0012080016765d8a0803c1b7f68004204017c005a08006791b1fb0805608390110000c4801008009772508b4820a5c6e50001a08050c90003f4817416473400f408008e10366e4828e080028d08004c70170d10038083dbe30001c081de08006650c8cdc8008488bcc003a058b00001e0350dc007e,
  0x171d0402d408078bf0011dc802a7c37100012080d943002754808c08002c50050a48022216d500014080127d171578800a6b5f5c000c2a1e9c009e206c80003a080009501e56480e6081acb7000140802205daa40042080e431004128803006c1080060056598004404cc1001b00bf410029408002f9705518802e4aa54c003e067ff0005a083b45b0001e4803c0802a8b000d9c800a51e3d00096080040906641480660317280032035ca4009c08af34008a4a1e6800ea171554001cc2a63c001202a9a8000603ccb40036126d20000c173478002003fb6800fa02427c06060801c2d00457880380800af3516f088016084816700009c804e0dc2300068172e800166cc6fe4007a0800977005cc0809c0f33b8000a084fe0b00003c808a0800ed1068b20804a08001f701e4dc8030,
  0x18b608005e080028d96e154800e080032b005f20802e039f9c002a08001bbcf0030802608004d50c3cec800a50ac9000862ce99c001208000e51446a0801c5f1138003608011a502ab64800208001b700e378803a21651c00ce35a57803b80800925234b28805427291000c80802c590016008004081b1810003a88002080107b41a53c8030080082100c86c804c0671f401fa2097e8016608070a5000c3c8156080019900fa50800e0a2b8c00ae081cf800100865a070001088060080810d01498880440802b6f0025f08024038758003a080ed3d002c7c80da5c4f4000460576fc002a08014cb004da080ec08006fd11beb883180800eb7161d68805808409270000488024080100f000ea08038080047f0800517003431002208001f7c26754802408383d50000b4805a0800db7008430800c08037c9000f18802a2a62c40050089bf4001802b1540088080019905bbcc80b008042dd005bcc81bc,
  0x412b0014a0ede4c001402b0c4002834188c002410628400682879b4004208011c5007d98803014dd88008a14012c01120840a4b000270838a231fcc003c0805d1900bbbc802006017c00420800083080018d01f12100723012ec011e083cc3d0000c080d4080065506e07881722559cc006813729c0024107f5c001c0806b27000c5480020801b050464608064042b58000e0b3d4c003a07dce800262f6584002a1d9fd8013608005ad10920c825408094e700061c8024b39aa400d244ff38001e0889ef300005c801c048234005a0228c0003e107ca4004c0440ac001807485c047411b794002c019ff40010188ed4003213f988004c080008b08000f104cc21000e08017cb187de480600802b3f00e5248018145bbc005a0800185043160801c144ac80026080e76b0063c48072,
  0x80792500051c801a02afe800700801273004c688026092180500001c800a030be800480800fd11116d880660803d33029c94800208004a913d078804c08004fd018f6080120674c40006080083f005c708060080ecd70000f0804e02b95c002c0801727073eac8028080068502868c803c0804f85007f8c81700621c4011817c2bc0354080013923b40481a60800bdd0017b080fa0c1464001a080134501fb5881ae327d8c0002c605c8000c080186705f170804001d2b000680833dd500088080603361400004023f88004808000fb08001c1012349000808093190009988034080027700963080360800295007ac4800e0826d25000448803030180800a00801163016a5882ba08000830200a4800c0f2b84046026136c000c0804031000cfc805060f794003c080244302ed44802a2e0af800d6080139300510c80ae080365900c870800c0842c190000d8801a085e440028ae80940012,
  0x44bec000c0040a40005a0800f530110c480320929a8014808009230026e8801807702800b001b5a802f808002a50072d880361cdf34000e4afcb0006a6a1d5400360801c2b00ae308006080024b29c87480140808ddf0002b4825e0a3520021001c7c000700fb5e0003c32d4f8004a023d640046080b7a90009a8801408000c501d3e0801201c9040118086ec6900006c8032082fd8002e08001af0155ac802a08311b30005288054735810005a08005f300f9cc801e0803ff10020a0804405231802a697d344005885fb84003c1aebfc003808077c50008e480f6a1f338045008035e70155388012080b0bf0005fc801608001af02a348801208007cd0bd9b48096080d15d000f1880140864423000220800a08090c5002034802408010f3446f34802a0808eaf00f0f080140802cef00507880c6080146b006a8480400db8f4004408082090004248034,
  0x1e908000a08001a507a8bc801403716c00240805b4b004004802873b8dc0078933204002c1be5dc000a08075770008288054080007f1241a080482bcad000240800a8b00160880180803c6501135880440800709a2dd50801012bbb0001808000a7b1c00080480801241004ad0805617bf4c0120085e9c9000184807e08047e101964880e4080033d03074080109b48a0015e084302700020c80a2080174104d4e080820d2b7c000c522aa4004e08000c70188588018cf3ee8003608007570f3a7480e008006cd82eb74821a08007db291fa881e808034190566188118827268000c08000110800265142bc10062051bd400820737b80036082312300009c801408013c31d354c803a08008e1002490801233384c0048080304003e05fd4000a8039710033c65e88800a20a4aec000a085ea390001e0800c080269b0a5fd8803e0cb8aaf000004802485708c0082,
  0x8007d300ade8802008022e10009c8800a4498ec007408e931100004c801608000293de3c080022590940010080082338b59c80500225f4008e767be000ea02c4cc039250f03802a40a506001d40800107cf63d88008381aa800a0521d18001e080364d012da480320815cb90003988030089319900009880460808c470001bc800c0824c3d000bf48050080013300c4048012080a397000740800a0f04d4000e0710f0001c080018506c9a88068022ce8003c080501b00fcb080d008001b701ccb080021138c4001c0800e8f3fe34c8002092e801000010805e080096b03bbd4801e1cdad800ce037114006a0801fbb005b68801438de20004e06fc74006a08000838d4b30801408000ef016c188024706ac00546271ab40276080009508000d3034f5900b2080309109d2e4800c09359400440800c6105e6c48052080011b080026b0c13e100c008001992782e0806c08003f10050288008,
  0x80130703fd80801e3c2b7400060800623296a488014092b83700001080408050b0001e0805c29001164801201e4b000a209d6ec000816afbc009a081c48007e080288100693c880408013d900231c8026080118d06fdd880302759d800420196dc002220c670000e054a54008a0c350000ea08111b300019c802e01ce30009e08040db00884c8016248448003e01bcf4000c0800af11be344804c2463b40048080016103b82c801208064ab000708802ac10374002a059d60001e0800cc751993c80080e173400a061e59400147b4f84012c08125210010fc8012083796d000050826404772802260a14e4023c04a8c400960803bd1001a08801c6959400026898244003a080ed1f001b00800c23e3f8004e2e7cf400500802f6f0037e4808203c648002a0807e2f008a84805a150720003c,
  0x2202280052081b01100012c8078493e3c00a408005b30067cc804c791184004a2144b000220813363001b54827808035650025e4807c88f14c007e080008907f96880f0080035b08004270061f9019208520a90000fc80261bf3280030080f47f002b788024081257d0004f0802e080254b00da34802a0808207000a80805037cbe0000605f11c000a0801ecb009fc0811a268fa40066085908f0000c0801a080052900824c807208027ef009008824a0d2dec0020080083f0063ec8018080421f001e74800a08025e1057e10800808000df04bf80822e99dd2404bc0803af3000f4480e40803215010f5480360800853005c18805885b2e8000c08045a300f0908018b10180001a080050901367c8012749c980028080d55f0050e8800c1a5bc00042050f64001823c82c0018094172700000c8054908b14000808247a900017c800a08138730002d080023296740010081cec7000e7c8036,
  0x8066070033788402614cc40002085560100005080662378cc0012080131905b220800a080259d079734806c41555401380d0494002008020e7001a0c804201e2c0007008038cf031ce0802cb2bb6800760800427014cac80f008041ab000bdc826c0803e570019cc800c4f30fc003c0800f0b4e6cec8088080001d0d69d4802001e5240084080051701b60480400e2c7401501af0ac0008021e24001c08001f7024c84802c080287501031c801e080436900a180801847f0b000541f6a18000603c784010608001fd052710800e0800eef01c0c48088081199b0024cc807a0748d003e8046920004e08021af0242ac800e0800ed5002758800a0800c89004f5c80180812671000f8480020803ae10150e080340563e8001409eff000d04fa5b000200801e4d00551080240ace20b00000880a00804b85000828816408010a3033be080e408074b9000508801c08008518cbc208044,
  0x803d9704eff0852e717264002002ae54000478ef6400140409cc0012080003b7b8bc0800608d68e5000034802208000a308000e902cc110002038b0c002e08017092b101080500800829011e908090080bd170099d0803a08002570e870480b615afd0022c080124700ab18812e0809cf10002a4803477bc2c00060ed1980044087026d000040805a09cfbc00822d0cd800420802ed30622ec80423ff4800072080008302283c818e080007108e78081f202975c0046080015d015bd08072104f4c00423f5688000e0803577000f048046043b00008008000b3149e00800a17126400420a0218006e0802bcd05cdec802a08006a108008dd002c390304080008303fe108012080006b080028302727d01d410f0bc001a083a9bb00007080420800bc309a72c801e0b7a70003a08001d305280c8038256c7c000a0800d2d0033488050ab3de800dc024ba0004203aaac00a2,
  0x802f0902ff6480240809c110042cc8066080063d057240803c0864780042159bac009c080029501158c8132077da8019a08004c1037a3c80120803aeb017ff08090080320905201080100800805026c7080369ca67400e4080037300774c80f008000291f845c800e5124e00028b1b550000872b480003c25ea8801320944bad00001c84ec024e840006163540000a0802beb001ac4801e08004c121d47080320800fd92984cc80043aacc4000e080006b09ac288028080746b0055f8801e09722e300002482f6c74a7000e8080125f0068a08056082591f000524809c08005ab0084f4800408020b100117c801a0804681000e8080100804d95001c20800c0801253001b18804808004ff52bfa8802408016e507413080120aa22c000608002e3234e40803c080b713000f18801a08005cf39fcc480361ee7e8002e08001c90228e480c60801867001bc080203eb70000540804a570170a8805e3ca56c0036,
  0x25588c0028076e6c002c02072c0060088d503000104803013fe7c0016a880b8000c052f20001e0802d65015fe4807aa3457000180805f110083c0800a0800a3d1ecb04800e2e2550003c080944f00fef880160800161080059900bd85015e44f450008842b3a000d4080fa21000568801008941bd000048801a0805bd5000874805e080585d004818802c08007131fa1b0800c082fdd30000e8803a1000011080003d1f1c95005a222ed000066bcc34008608000a708000ef40f11900460800d69524f9480d2081580f00118880301a6508032c099ad0035808023350224a0801e0804dc90064ec80204eb2cc0012080385f013900802208259df0002ac80420822d8002a08004430320dc803ed4d9e801e60801bef000d3c80840800463372f448030080460904df2c80a62f3178001e41cc1c002c08000530ac37c806608000b52764d880360800a7500a5ac802e0308400014504cb80022,
  0x9a10800062cc3a4005401e3440084a79d34006401cd4c004e60d698002a08006ad08006df003f25006c08003e504f914800810e1540342172658065a09e56f500001480121a36b00016081b6d1001c5c8048081f25b00009c8020aa0b64003a08005c9012420803c0807de9006d08800c08099f100165080064271c4003c220f740054082fb9700009c800801a5240030080026901a0cc803a0801f7b09c600804801c4d0002a080dd6f00101480120c15480018080268303e388803008092cb0014e880260292340034a9218c001a0800611043e808004080b8d50001f880484bd1580036d28d6c0002082e8cb0005c8805206f02400260801edd000de880e408010e703af4080a008028670adb80802a08008270047f48012080020b080036d0186d900560807ba10086e48108461f7406d20eefb8002e080ab1900cc24801e080022d034710803002c5500002,
  0x8052e50039fc80e608080bd003500804614ed040080152354006408007dba201d4809e0801e2b0e5c3081b008006074dd73080be080743f005fdc80300803f7d018f3c827208005950199f0801020e950006609e7b7d00000c8044080175d01115c801e08029830344e0802a080042d03d8ac8084086d35b00002c8004080244300309c802a0c52380198414888001e0327fc001430395c00160800a7f018498801408096e5000a0080540aa6a4f00000881f0080010fd20528c0540b07900032b4f674005a704d98002408000890244f08058100001f8817c082540801ae30048e8810009166802f60801d09002cd4807c080119b2b953c803e081215d000a588004080c01100039080906d6cb000380813cc90033a0801e080020b008b5480540c577c001208007f7002008800c0c3e00000a089900d0000fc8044416734007c09ee740114080006d080026502f2750012a79820001e75a3bc000e,
  0x330d000dc029e3800e4080d20d00555081b808011ef02ddc080f40800095582d388008085c05f0000f8807008016eb00a338804a081c14b000f04800408112eb002d9c80d401a90c00120843cbb00040081f2b0999c000a08087f70035e880680822ab700009880780802b550b1ab880300c2c3800280a405800d40a3dfc7000010813eb7047c004609a7871000018808a08000d308003350ac0bd000e3269d800b801d4d80038631a98011208007cf002c7c800c08003770496ec806c08005110800599003e05002c0803cdf004e4c800c08001251b54d4803a34b12000f6125d3c000e08028db03f3f880ca0e1b64004a11935000880cc4e0022a082f54002e0815eb30003f0812c7915c803500804fb7000508801008022db0109088128036068004c0ee6b00014080227f0284d88018080399500729880040800871055890800c08045530003488002080f265003ddc811455231c0040,
  0x8066b5000be882d608003376ed8f4803e08008bdb3f4b0802e073ee4002c087f9f100005c804804ad2c01020807d1d00d08880960801f9703feec800603439000100827f4d000bd08030080538702d45080300800265080035b021b1100084c2fe000a2080f5c0072080174100560880360802bbd00f82c804c08294110001148050080b0ed006a84803c70c37c007e08007518ed6e0837c100007108533880f80904480048080023928fb08801008000fb23950880cc080045d08008210044d1005a03d3a4000c0804ffd00338480140803dab0008cc802408001df18a54c80120804a4103e3b0800a08006f197a0dc8056080774b0048108112081125d001c4480d8065c040294174144007e080008b0800115028a29003e080184900185c802408003f500befc804004100400060fdf3800180865a830000a8806e080504002a080619d021218812c09513d9000010809c0d9198003c0dd860002a0cb9b4003c08e282f00001c80d2,
  0x8003f5004908800e01d9a40010080310900141c804a02f31800280802acd09ccd88006080293f00186c802008e6ae900001480d2509ee8023a08016bd0433dc800c05c434007008005d504593c801e3d530000440800683005638803a093874500003c80260810d3500053880640828bc1000090800cd2a48800aa08006f13481f48022080017f02d6c0802408052eb000438804e0800ed104d34c80241daaa400b406285c00140e245c002e0802c2f060978806608014d500392480300800a57004ac480e00813ecb0004cc816e0bf0e000de08003d10177a4802e05aaf800180801e7100745880321eb1ec001008002dd080036d0053f500ae08021af002c58824602016c000608006112d9ba0800c092d4800140802a13004be080460fd5cc002010efec004208003f5181550808a080009d0170448004055ecc005a0800af11212c0806c088050300007880ae080115f02fb74810e7e0f30003c,
  0x5b344029426796c008a0804a7d0103b08080081a479000d1080b826b140000808029ed003f70803008070c7001a30800a080052f06b22c8074aeeecc003008162a30008748048080b7ef00190c801008003b308005fb0052bd001e080040904b258803608019cf09f05481460802a5f03c7d080dc4ffd58023c11cc20000608003cb00478c802206fc90001263c1bc000228ea18001c080006d08000d319857100500807e6b00023081ec03a058045c080085d00d30080100801da5015d2080300bbc80000c08000bf08001190accf9000e037fc4000a08001cf080038b008299000e0805ced00365c801c189084020608d527b000038802a4a185c0004080152b00462c804208022e1005f28803c080005308001e702e681003008058bd000de0800e4f7954000a080c9b5007c508038901a80002a1aea3c0004080107301f6d4801e028008021c3dfe30019a080637d00b0148234080c293001da481a80f7d7c0006,
  0x817d47002a548014081805500082c80300800f7f0dfa0c804e01bda80040037158003874a9b800725d542c0046080092b00e148804404c270000a0805789002b5c80620800b99163df8803c0a66a00006093d7ef00003480a008006f1019fec80fe05cca8008808011fb003b5882d80d2e08051a05cf640048029e1400360800f6b05a318801e0800b8901afc4804e676d70001408007e1018478803c023a70002e080169f0760bc802a027d80003269602c000c241c64001c3d9014002c080410b01828c801e03f7580042080b9a1000dfc80667579a800f6080ffa90001dc8082100001308000957ec799000601fd340014080d891000124801e08005bf597bc8815c0833ae100017080c008000b308001191faf31007c6746b8002a0806d39000654802a30f81000120328d40066080040f0158408192193f14000e0800049071180805a08087a90021a48130,
  0x8002e7401b148092085a12b000050802a080030544a36480280806c550019a4801208000950f9fd8801432b220004e08b6aaf00001c805e092b107000018803008000c50306d8806608002870063848044080238300107c809409d24e700000c804aa7bc8800820619ec0218081399f001dcc802a080074f5a90b080b8080045dd2552082d608367eb00030c802a03eca0001e084b6bb00008480f60801ca3013f6881a408070ab00081080901d2a70002406aa28001a7e6a04003cc74e0c00420202d800340800fb300105080060836a69000084800e100002564b038801c0b3010006e08000fb0303f4804e0800fa707ec588078026798004c0869d2d00009080a41a85e8000608182ed0006dc809c025e7c04365e999801c408e1fb300005080304edc3000160800e9b0134ac8062080250101654080a633a80c0062d48c70006a6ff0b4003e0c8aa0000a10e0b40048,
  0x24c4a400020800611a4918880961019cc002a0803821000ea8800a080dd9b0009fc805a0801583020a00802a4a3f3401c80800e5702367c80780801b9d01979482ba08009f5007538802808004eb0055f883866840d4000c046874000a1789b0002a08002e351720c805a083b7170000d880189145c8002a08051d3002724800c058dc400260800359035fc08040048b40002401cbd8010408012df0291d080be01bfe4011608000b301a168805a0d74bc0042083a51d0000708004085ae8f000108801e10b054000c080101f007ecc800c8119a400da080024b92222880401ab7b8001808733630000a8801804c6380020085986d000038801e2d6b14003a054978019814b428008a081a49700023480500806253002584823e080024100ab48804808006b900c25880440800905020c2081960800a85230f34814601a038025808f7b8006008001eb0497c88022,
  0x8016ed000b84802e0801025001d70802c0800e57019e28800c82e1a000044f5408001a080038b00913c821a08001159df6b0800e08161470018bc82aa080990d002b8083500868c3f0000e081ae0627cc003c21ed2400485e3aac0012867e58003e0800e5d00235c801209cf38003a61c8e4006c080314b000f6c80020809f430004d880040800649027960801a080042d005e2480725a0e7800606b31b8003008098cf000958801608005db00416480440c3314001608002650800527010c9900b603ad6c0082080052f0e4558808c080006d0e0fc0821a080759d0012fc800e33a2d0006c080aaab002158805218d4c4005075b3840018095a04000c08043ed02b8f4803450496c013e077ad8019208004cd147174830208000c708002a501e10100065320e40006520dd8001e06d2c4000a085fc800360800907007c5c808c23a9a4002a08000890cae40803a,
  0x800821025c20805a08004e109609c80247b65040120a026cc01340802f5702542c870c08029a708913c802c244504001e9adcf000fa0567cc000e0809f37002cc0802a047d7c0046080281b0227a08024064de800663a47540020080034708008db00437d00129beca8000a080015b00ce64801e08110810011288026080348b0088cc800408017bf005e8c80320800ad9005fe080042bbd98001408022a30512b08060080035f3ac97080e208028bd00db9c813a080085110eb4881f088a0b8006208020ab001444808808179f500024c80260810e8f000148804e04c0f40052093ee805de080227f0006d480220d8bb8002a08097a5000d5c800208035770062e0804808e2b83000010800407c368000c02d2d0001808004ff04494080440301e8003a080066503ea6c80620ba280005e72426c0030080076d15813c802012ca0c00942175b40050cab2140198,
  0x2583bc011808016cf00743480f8050ffc02280806b9f0024748018476644048c82de4c00063a5c100040080647500dd10806e080160700c0c48012d66e100076080082700672c80b603fcc800520800f4304c17c8006039bb8001e0803a03004fa4800c021cb40078080032b009dbc801e08002dd0142f880a808007cf03d0f8801a08006df0126448018081fbeb0004fc804c080690b0007a48128080083300c4548034080090506c9b48012080002f1339e0800e080046300365c801c080259f002eec809e080062315e7d0800a02a59404a608205bd000af083fc416c4800907a667800460413f4001e0806b9500c690800608137a10003fc802a080179b032c10800208c4d3b00004c801e4bd6f000120806d31001d5c8024081715f0002a48036080421f0003888016088db390000cc802cb305cc002e0be158005404df70001e0800071080030506441d0020080085d006284800a08007db2d3c008030,
  0x80bb970025bc80300899fad00006c8174080003508001fd24a6bd00a808002bd048894800e228fc800061266a4002408012df12f9ac803608011810017c8800c08007090290e08018080136d00a030801c080043f006ca8800c080038f080055d00ada1001a080142100105481180812c1d00012c80f808001af0fb4ac80406a7a2404800815a0d000234827c0800b298322b4808075b3ec000a102900002c1b8338003a0672b400aa152660009608045bb0044fc801c08007790074648074080023900916c80061c8ce8004e05ff5c00540801f910063d4800608046e50022e880400800443088728808c45fee0003c0804dd7005f18802a8c050c0058080031301ca6480440800751031d6c801e080010d01b9e0803001cd000006035a74002208000df162b10803e0802ec30020bc8004080067f00aee4806ed94230003a34602c0042080095f002d1880500803091005158803408017e9008f70804a036d2400b4,
  0x28ef80058080319f0097c88074080384701e3a08022080110b1d56a4804808001a502112c801e08029210603f08012085934100009c8062080cdc1004358807029890800240803469000c0080d413eb38001cc84de00018082481d000090805c08007cd003148807e080b01b000b2c80c00801ea1042d048558081070b003df4819e080585d006bb0803a046c2c00480439d40036080038b03d3e080060800de50012cc8060080404500c1d48018080025100f7a4801e0800d8103c4088044d3bca0001022bd80002c0801f9916a3488028029778005aca57a4006c0813b8b00038480787a187c00fe0dc4e0008aa8002c0034081685b000624801a4790f000300800829256490800408005bf007ab8802008018d7000c9882da1e7104031a08010790059e0813cb46d98017c0800a6f9f9cb0801008001c93c5190801e70fe540050080035b331c24800408000710262bc8024183fe4003c,
  0x825dcf000fd880260805afd0056d48024082146f0003948024080100300133c80a0430254003c080002907b99c800e0802ccb00a288800a0abc01300000c801e272e38000208097b1007c24801e080179b0b7b38803a0800bcb00158481d60aa60802e80801fd300b0f881c21943ec000a3493800084080164500997880540801e25018270803e0802f83002f44800a3b48400032081ffa50003d4800407c4940032080015b57a190809c0beca80004080010700ff9080389354400072080010d00edf4801c2144c4000ccf666c00304c6254004e080061f0026708018b26da000060804f870012fc803053baf40072080148d025a7081320806157000264813a0a8d28005211ef4400aa03484001cc080052f07fcf88056097f747000014822e0451600064080d979000138804852e6a8003c0802027038e5081e2082f0750002fc800a0805261000af880023dd974001e,
  0x1eddc40014080e8ed0000f48052080004903e580802c02c9a8006c139210000c08a6f9d0000b881de020a24000c080023983c364800884422c006a0825367000480802008000c1be2bc08028080001f21ea30802c097918002e08598790000b4803e205dc0004c1979880048080021d009768839c08018c70058e080b40800b3f0627488044081fcd30000b0801e2b2f7c000a080d5df0017a080021db15c00400535a4016e080044901074080d80820381000870824e09743c00ea0838bf70001a0806408019490019688042080003b080008b0a97f50050051fa400120819993001ff0801e4ac0840004084096900048c801401d42c000608040910095c88006082ef87000944805814cc7c00ce080fe4d000340805408008055a61e882f8080c773001ae88014080775d00020080280802e25002bb0808a081407500074481e8080085d00cc3480de054f100190080399100519080187a3c40003c,
  0x1ed5e00034089e1a30000188024080385f03d3b08032083b2550002bc80580801a23001bb4805a08001c1762af88006080013705595c80d2080023b00dde883807b55e8014408080150160f0801e144f6400120800ce300b9b08058499260006c08025cf002da880182b80d8002008004250141988064080eab9001cb0803008001a500e0d0801e0800d811a8914800c08932f3000024808a08003017e49c8804e07e41400cc080025f0a830c80306ac29c006c1a5eb400b408000df0989f4802a082f67700006080480805bb10102f080120bd9e401ac0800161040f4c80400801bc50029dc80080800295005fbc8060388774004250d40000220800167062d9c800c0803b5f0045248050080030102ff44c02808002590f290480720d6ad000f808006f70027a08064080478701f0f8802a02cb44028a080221b0e1e9083a8087c0750000a0807008000bf03078081fa3572cc005a070b88004008209b70001088006,
  0x80160929cf44803a0828171000570803e08091670004dc80103760a4004a6d9d0000181ff850001854dd200030080a53b00064080180800f95007a50807c0800be91db12881740800a8b37785080180800151012600800e081a23d0017148048080086901ca0c81bc1db34c0004080257300203483ce08024dd00a1088058994f08000e08022630015c4802e70b390000e080ca9d005674801c4383b40050080562301632480a60800c6d0086d0821826c0e000cc080121f03a478804201bed4002808001c10dc05c803004acdc003002ced400620378d0009a080074b00dfec800809d1a85000014803c025c4c00d2080023b00acd08034080c15b004188805c08005f303f73080280800f591e0660805653e90400ca0800cb500a3e081d604a11c0132088e700052b1a134001808124c002c082732900007c8028069b94004a08002f90a448080dc080ea6d003a088014,
  0x8058bd008e5880962f0b34001210eff8005261542c00c855a2e4017a08003cb0b453080a6084161500008480c6183f180024084a90300003080200800b9300bf908040080ae5900b370802c3bc81800040b20b0004ec3a2e4000e08011d1001f78801008d8c2900007880aa4be81c0076080f0770001c8800e080059500589c8028080038f96a11c826003136c01620801d4b000ab8805e56997c002009df1c001ccd9adc00209a5b14006408016330023dc800e0827b7b0000b0809a25e894006031539c00062000005d7c190800208002e312acfc805258a1a80126084b54700006c80920832957000328804e0806cb3000554800a02443801566cfcfc0240109794000e080134f00d8208036080037702f4ac807808008e11a332482b2093c64b0000208372061e2c0064080178d0070bc803c5eb294000c2793840006080131900d2d8801a,
  0xe2f5c007e0800059784b3080120803e11037e84809c0a404db00000c803803e464001c7141bc01100bfe9c040e087a777000070802a90db4400b2833ce800141922300012080072737b1e4800a08010f1001518801e08bfec00a20814699000a38800c080368f04dca0801839123000060834cc003015afd400f00800bf5547fec830c0273240008556c84001808860c003c184cc400129ac2b0008e08156050004bc8054094ddb7000024823090ec840016080078d001fe0806808045af000df08024d530b800be22068c00c243efc8003a0803a670005f480e60947980058081fba100034880120802beb0870548050080fd7b001ebc802e0298f8001e0804783002fac801a01fc48002ab902f4047a0670000034041988001e08001b7080033701188d002a385e4800420809af30004a4802ab707500014,
  0x4f288005e0831cd50000548006db16800020070e4000300ad1e0002a063a4c001c080015b080028709d7dd002a67a700008608002a50305448030293c44002a11fb4000049c9fd8003656a69c00020808b090067d8804e082d08f000524802e082d6a300009080780803c89000ba080780814a2b0006f0802a08001390102fc806c0b9a9c001a080814300085080ba7b1c54004608055ed00861080480e7600002a0d1a3c0042092bf801980808da700067881e60803d910012b4808002a8ec002408006531cd03c800402c46c00260807d77007c10811225db4403080804c55008e1c80161ed590003018beb0007a086ebb100003480948ab0c4000e469e280012080071f02b4ec80285ec56c000808000ad02db5480ac0801d4100429c8006026eb000380220c001500814a950024e082c4080059503ae2880421e5e040004,
  0x3e3008002a09a35a900001480780373ac000408002f50cb40c801401e74c00180800611432a348016097c9800540801f01059460802c0ad008002a032a8c005208002f900597080784d06a0001e0800d0f006c5480260802ba304625880180800d79003d4880580c88f8002a08008295c685c800e080228504e488840201ce74003003f2a4010208045ad000aa080400800bcf035b20803022f8c0001e1a3a0c00780819e0d00135c8012080033502c3d0800c080585b015f4884020801b7f000a44805c081485b00143c800a0800d3f4a8788802a05b974003008d30a300003c8066800bc800120800061030da4805c0800223080056500974d000a0804db300199880480800a6f042c78801808007793ed798803e1168f400a0a09614000e081400000612bac4003c080070903cf6480460800f47006db0822823e7a0002008008db0049a0804e08026650008cc8066080076115168883d8,
  0x800cfb0031e0807e52c35c002c15e7d4002e080069d006f30800c08003fb0061f8802c08081a700058080820801f0d12a974805a08000650f55f8808c151310045a9b736c0042087498006801f028004c08031b10009f080aa080035f0071bc80401ccca400981e724c004608013ff0025808032080029302e43c8036043e70004c1e2e680144050a90002c080058f014c4880640a2a50002c347a5800160251f4015008000831ad90c800c241efc0030060edc002a0804ffd01b180801a07c1ec007208000df01d1f8801c3f9f3001a408028ed051888821608055f300705c800e03902001120801c99007cbc802001f36400e20800dd50022388008080279d009b6880240814f21002c20804e16387c006408002090800727009295001a0372380018080ad05002858806c0800859074680805a080039742b8b48072080071f697b28804608002bd007fa482a2,
  0x83bd2500036081ca08006479db824804e080183503c050802808008ef0800935001c21000e08113270001c480be080018501a8c8800e098504003408001bb036894827ea996180478331938008a08009f7008a0c800c08052730004bc8020080f58d000aac8042080077300bab8803608029bf012fbc8028080029501d07c803257bb180028081fa2d00031880500807a9b0009688006080366d049f0c800a08482800180800469058de88054071be000201fca20000431c398000604734c002a0226f8001a0244fc004078a55401ac0800821007b5c801c3d4784001a080d0c1003d0080400800e71051780800e080615b0011fc808e01c2480266087efa700002c81bc080013301cb4480b4371224003a0730c80014450100005811ff7000320800e9b0020a481b0081c4dd0009c4807008049df000414800c53637c0014278a7c0040439d940020050a8c0106,
  0x80016f3a9a808090080119b080960804006dc20000c04e6d8000c080a6730003908006563f040018056bd4002a3d64a00008081a77100089080345599f8004a222a6c0088257724009c080067f1ce15c806e01b17000164aa474003836315400ac080013d080026b00b61d00486526440038264be401540803c170020c4802008003290eb384800a080011b011d008036304d7c00fe0ef608003c19ab600054bee988006608000b5a634bc81b60802027001240854691022c010e0800679011608801008003b3006558800c0800283033ae0801808004fd00dd70800e08063c100adec8016085e5a70000788078037488003008dfd8002c4a3240000a06d9ec000c407274001208727e70000308030081b6d3001ef08032080010108001190409ad0016080013915330080ba096d5f700000c8072081d28500013880569417d4002a6e93a80004,
  0x804627037578801209807c000c11475c006e080002b8fc000804031ed80001201f26c00a805dd2c000c04622400080804aed00053c80780801ddb006bbc8070080025f0108cc802a08037d500054080540800083047bc880a40755f000160388d400301aa6fc0062a07a80001c085e7d7000048813a08005cb048df48060088aeef00013480100800107029d54804e08014b70099d883d481343001e6019d74023a03c47000340800e591f5978803c8ee810000c39f6780030085f32300025880360800a611d2944803218e1f8006a5dc47400964960380026ab0f64001e5a3dc0002e080017b04605c803808017e100f4c4800a080794b000d208002084c72700029c801e080103d0bcfe0806407f908004e080afc006c08000830a05e48074080283d043d5481720971f71000018803c08023f304ad6080120827ef50005948140104a0404fe,
  0x2a2d90006008002f50089d08020080564d0024b080880817fa50002a0803c035928022a03404c04300804d5102cd54801a0800f5b0b15808036187b5c001e0822c370000e880280809bf90001c8802c0800b6f0f9f70801605d1ec016a08f0f00064038628005c08056d500fef08004083df510000d8803808189d7000d28801e0804d9b0009448004032b8c00360800ae5114bb88084080085d4fb480801408006f73c09b8801e0800ab5026d5c801c0800a7b3d1f4c807aa98230005a080099b0082cc804606705000d20802b33027e04818208123dd001748802a042e84005a080015b014b008058151cb000121070f4003e5da390001801e98000c6081752b00013483a20808cdd00029082a601d894003a0802777003330808c0271d8002a0801e1710cd2c803a0802db3008010804208009a3095874800e22937000460801ba7037f2c80140801cf3003e9c80420800cf10015388010,
  0xa419c00c80802f75000bbc81ce0809463000970802e080013d13059c805c0808df50041848084395854008212585001dc02ec48003c080064d1b30a080f43be2480024114090001e7ba1c4003c080018d1ea80c806220288801ce08d2ac9000014807c080013902b11c804208000ef11b02080900800071db7d408086044284002808018670036e4802a0800097201cf080086bb90000700360600008289ed000100801c4f002370805a080098f0082a4806008004b10cddac800804fb7c000408029c30c6a44806608021f5017a18802408044650006908072ab3624003608000591f80008006a2d41c007808367010000fc802c08020ff002dc4802822c074001a3d0af80004068ee000180221d0010a03cf1c008212fee802000800f29111278804008003d7b438288038080657d0059d8801e08007e1065a7c804e066e50000a0800cf1001c748006,
  0x6faa4002c0807dcb000814803a087c043000030800218e61400600813705000e248016a341600012080011b265674802a080dbeb003828804e0804541037dac804805675400780a9d6400d80518ac0020080014b02518480660782f0001608000a708000b51ef9cd004a0980a2b0000108006103424003c080161501d944800608095b90101808036073ccc0072080076d0173b0800a080032b0208a4819408001cf10f4fc81188906dc01b004cf14015c08008bd0060b480f00803eef0017c482ea0801d23001258801841ab48004e0804d6b013aec801c0800c8393987c8032086e5a9000070801e0802a8b0056ec8090431d14002a7d8220002408002cf0800419019e89001c0800ddb0922e080480c0d500002080260f009c8c804e08f8b6d0000508082080266f0949bc806e08007cf063650805816a8e0008c0801b83027a18808412548000960801c45003d0480b2165a500032a70f2c00b8,
  0x80118100333880100800e09005d488050873818001c080170f001650803c080010f0924188032039adc0010081066d00024c806c49a7840012a319e8002c0800dbd0142a0803a081161700350480441b4234010c080021d080035500c05500420803f37057138803c08059db01e15081a4083891d00055880a8080489700841880f808008c302334880480de578001e080914500917c82bc8544fc03080800f07007964807208002a13be4b08010076dd0002a12dfa4001e0800061080013d24efa1000c0800971002e98805a08012bf0204b4803e8f3c180022080130d2f9fc480060801e25017508801e080112700512480240800a5709dfbc804a21707000040800fef07bd3880382bffa8001e08533cb00005c802445ceb400c6080b5870003c880a2a012340126037bf800ae02a05c0100080363101dafc829010c69c034c01e57c00360803c53016ea880360237540096080a3870048008012,
  0x113a68004c04e2a00012342fe4001e0804fdb00240080fe061384005208003a93e982080560dbbb4028814f8c402500800eed0015548066080085d02d0d8801a1a39cc0502047400001e295a7c002002ef1c000a0dd0d0002a08001390800223017365000e0802c81001d008022097f94100000c802a0800985a45ab88018080003d080006b176d7900380ee0a8003c080727f01183080960800a3100938c803602939800281834980020086dc55000118801e080029509716c802a08087a100021880344c76700038080df55001040800c0802ab90016d8801e06d064001e08008590219b082280805689001ba0801c15985807bc0803f0b005d90800ca68af8002c08059bd0002c0800608144770003ec80286c3e04002c1121e400100e5974000801d5fc0070080049d00b034801208de1eb0000488008081bfe3000938801e033b6c0066067dc0000c,
  0x3ff1e0030c45d4580174080011512642080260803d030417f48024ac3aec0036080010101f160804c08009890875b8805a067ddc00324a82d000420805e39000dac80180802033006df4801e0a7600002e080655f00b7fc800c080066503108c80bc08006f7060a7c803c080169f000a3c801e243a6001380800a8b002f9082b0056a9002e4080214900dc288016060f240008080e58b00010480d0084165700009c802003445400a008017b30250bc8012027d980060991938004a08001a308001bb04f95500426ca8b0005408000e5052dd8801808078850005f8801e15b02c000c45c77c003a0517b00008080007f0d96c080162e1e4400b6080016f042f3880e4019ca00244b1fbb801347d591000047aa108000e0803f41002e0c80040800e6b348e34801a039e50002a0fa47400520800d13003918803808085a50013e880ac0801d5d001770802c,
  0x3888d000042706a8007408009a9001ea0800408000df08003970112090158030028004605aef4002a080520900958880080acb73b000008808206c99c001e0523f8000eb1154c001e081259f003fe0808a080836f000ab48028080014b08e224800802f5f4002a0800883089d2880a00ffd9801041dcdb000a8696380005e0800de700207c848e08011a502034881f63db6fc016a76f5b8001e082202d00022c801608002ef1bf480806808581c50000d0801e058c840048081742900044c802805c094004e221718001e08002772603dc8002080f0a90003e8804608011f505ab7c800808358b100022480400800e1d257334800c27d88400540802b270080c4800c0800f6b3f492c800e87dfa80006093e40f000014809a0e44980092080145901f1bc80de01b568033406066001920802dc5002afc802c2b6954003c03870400164551000030,
  0x801517028898803638734c003a08004c700b1d8808008027ef00881881368b90d400a47cbbec005a0804973008c3080040800a1f7fc908803819ad88009c0800e5d095ce0800c040328002e035574001408010b10019cc80040800de500ebbc8008077024001603d980000c09a2355000018801e8532b4053003e3ec00fc898d14004602416800140800409051e608046080f65300072c808a3d7b80003006c2a000540817c630000d88092d40abc003a2d0660003c02920800140802e6f0012408054080365900f0b88058164a1801b81618b8005a03118c004e1aa5d80028410598000c803040000c08008a5064f088006195c3c00507ec88c000a080092b038ef8803c08010af06447080241f6338007202c5d4002c02084c00467ed4a0006c083a71b00016880c00803925000588847c,
  0x80199300338882a617c09c00dcdaf544029608069c5000c6880180812e230006c88010080601102821880120894a15000024800824f464005e08067270031f88038083bccb000398802226ed3400262b66d8001208010211131a4806408022e500099c804e01be70000c080709100ecb88096080050b0d929c803c08017f31507d4802c08334db0000748040a0b87c004222ca8800e40ae81001b69e271c00e005914c023a51e2f0028808003c70054a0811a080161308005480a6080010f1816e080080804ed7000710800a080411500b8bc808426ed6400200496ac0046080083f007c68801e91ec2400061c716000060396b4000e15efd800f01ef14800ae01c1d400167fd0100030082604500021080960665040042080cc61006f00803e080051512c7e4807808062d70009ec81a808004b10064bc82a60807d630008b882a809285800a8,
  0x80eac7000648800808001b137f98880668bf5d4004c080032b00bd6c8042080062f0129c080420282e401d6bae87001120d1c640348082ffab00005480c808094c30001e480300800b895e837c8096662b40001c0800a85007d28800e4c3ff400580804f670007d4801203adb8006808007b51cd28880ee081f8590000cc80084bfbcc00b2080224f00b4488020028438005a882034012a08037a30010b080e009643001726fb9c400020dcf88001099c438003c080735b00807080540c2988001408007cf382d60804e0451240096080076102b16881560cdbec029e0806b5f001c50812c6c37f800f0628b78004208031a900a26c805a080001f0800119102c014008db9190007208009a90194b4808a1b7c1800221e6c6c001414c9ec0006290180004608007b501179c804874c7fc001208000a301d4c0802008009d9210800800c,
  0x80fb0f0037848096080147110e830849c0801bef00100880420853b310001a4803e08024d7006b4880120806811001964805e5ae7d8003803c1b8000a080064102aabc8008080b62f0026bc80460800443007728801802b3f8003c08007b5038fd080bc0800a1f11dc08800c13a120000608441f500041c80ea081106b0002008058051270013808016d900102080c60801237000e4c801408019970c7ccc80f40800b6f01cb3c807e08009ef0c5058800e0253f4013e43d9f0018c44d14802b205f6fc00220b7690008401b618009c0803aeb01c4d0800c027f7800ba080049d00c5048002027e20000c28c16800de08e7d6900001c80880805701002e2c81d4180b1c000c1627a4004808013ed04e5948044080040903b18c803008002dd120a1c80360b81480094080004f11805080de0dd84400a809351c00c808006490162ec80663492c8000c08542230002b0801c,
  0x772bc00060800509142cc88032166bac0070179db4005408000df1d364c80440808a3500e87c80520324c0002408039410008e8801802d3d800361f35b4000603fe100006019a640026080650b009398800408011c502e5308008322120001609cf0e500000c803c08004430287f480320803c3500069880e2080004908002930860650084054024004408008276294948004047124007e08645cb0001808084044e0800e6034d8c011a0800515003cb8859408032d100541080965a332c003403c96c000208001cf11007880580800edb0d0848801e0809feb000354806008011d102b62c800c080013300d1c4800c17a6e400060802363000c90800c08007ed008b388008080363505cb78802aaf864c00127db21000101694100050080202914e39081980801ff30cf74081b60b974400586a7db400fc0e0844004808004490325a480d2c29658003e,
  0x2373c401660820e330010e082b40801b3101d2a880584322b8005c0800fe906c370800a080a309000894800cc23c1c003608021f1019a8880180800239011088801a10d98c013c08000c705052c817c03f96400a89bc59c01ba08214ff0007e080560e1ba40018080a649000f94802e01c9f80008080118300206880400adc58008a03ff8400aa7ae45001480800aa905b7a0803c0803d75057d0880c8331bc800d86372f801fe0800b9300e83c801c0699fc002ac91aa000120804561008d24801a082425f000a88802408001a503ab40802e0c83ac0008080343700e924802e084ce2f0000a88006400d940012080065300496880380802969011db88012080224f00139480301b56fc0666080bd4f000ae88006080055105ef84801c0804ea102ce8c802a08018d902c310803c0800377021888802c080011b08003d100efe10016080017b080040f01020d00020800e95016730802ea253940018,
  0x806f0d004a80802215452400080847f990001cc801601da00002a0804df9014a9c801410b73c009a0a24500006080006d08000bf271e55004a5d7f7000221b486c001a1696e8000408009230b535080a808001df029d608030577680006e06cc94005e080ac3900295881282a266803de08003f104e1848100081258d00066c80240800f470030fc804a295f0000100849a510001e0806e33d9340072083029f000a6081da25d1c401780a2138700000c80360801d710489f080960800503033b64800c080040900657c802a0def48000808679510001b88036097dbc000608037070046f0801c080042700bcb8804208005950047ac809cdb180c00aa112c18001c0804db100039080660800e5d047964806e17e4180166169df401a6abd8d000fc0801b41005c188060080011902bfa8801008010c91b8f5880060802a55014c9480502d0eec00940800b990023f4802c,
  0x800b4701a54c804e558bd8000a080154900468c804801be4c01680ac55e900000c8056080b215003608802e080b599001b84802611c8a00030080040901a1808190080045d00f960811a59067c0026080116f00122082821faaac002a0802069019498801c081ad71000510803024ccf000320800ffd00314c80341dada40066080366b001128822a0d03b400ca152bb002520802d1d0566c4809e08544370002f0806c033ec8000c080010dbea4e080063b320c002808005930030cc801e08000b5080059f015949005008088430015088018080013708004450357590048027638001008009a92f8c08804e036edc0078080083301bcb480060800db700207080420b9334008408002f536c2f4830e1fa2b802940801d5d030aa081f208054fd0002d48024080de6d00013480280808bc00603985d40030596a6c00503237bc002e08b57a5000018807e03d344003608038410167a08050,
  0x3ca6f800080f49b8003008cd12d0000288034080062f0825308042088801f000084801e0961e8100003080380804e9500eaa0800a82f8cc00ce64253000820800e9b02bc8c821208008e12a3ed8802a47a884000c4337ec000486f34c00483102cc004e08a60150000188006a92a74001a0800301019c588004166e6000300800029112d4080840d62d8003c1767c0007e0831ff700021c8138a69404003008013670015cc802c5b27f4003608070f9000430801e33434c00101cfcec004424af4c0028080027704e0e480440805b1f0227cc80660803c0d01437884ea3b2824006208128d50001108024083ff80024084e73d000280803408745a30000a880140800175a0ab30805203d1040030080468b025d1c8048081f11100014480aa08000e908000f101ef09024a08002f91e9c54800808b075f00005c802a08051f702c0b080340805cbf0002b8800808111fd000848802a,
  0x8000a7080016f0843a5002e037ed800500faac8009659b5dc04e002fd34002839639c003e0803b530093d0807208008e915257c80b408015410019948012080c7a5001120802e080041b00fe648042082f16d0000c0804e080021d080052700df75005a01c050003008005b308007e1003931001e13b834002ab2170000bc0883f15000028831e080023b00658c802e25c170001e0808423000dbc8038080017fa1a194800c080754d003d3c8030080534100085c801c24ee2c000c9315fc00b4080cdd30016448012093ae9900003080b6080161b01311481cc080004934d06480125d5988000e16b634001095774400c80bda54900000480400801ebb000b34805c08021dd001fc48058081c5850001ec80663092e8006c08a0d3f000090801208125d700021c804e080035b080066500501102e4080153d00cfb8837e080109349538c80240801105002ee48010081260d00138c80420800115476d00804408068d100248880100800a630027488078,
  0x80045d008514804a080122b025460800a0443dc007e081a94d00021080060800a4900a2e480680801c4b00443c82a4080002f080007f47ecbd4156266d0000120800a6f00945c80140812deb0000dc801202563000060807d630008548030080254f0a6744805a080526d01dc50853a08001df00968c800cb5abdc002e088c977000138800c0802b6f00b4f0806c08292550000a8802a0801a690663b48020084d813000044800a08004ff307710802608029bf001b448030a28804002808000e532ca9c8006033288001808013f3001d288020d644080168080009d080010f0a1e2900cc078dd001129e2b6c01ce4d4bd0000240ce7c001c0d7f6400b47a781c000203a8c8002863f64800d408003e500bb108028083c78b000060806208356e90006dc80a00442440182081c6a30001e88280080291103a338804852cc68001201d3dc000e0b4298000a086ad950000cc8096080101f2b19588002,
  0x449a0000e435ca4001c080004708001070f84e5002a0800679221c8880420803f0b0018b4800c080ef4d000834801e04e66000442478e8002a0ec374000a0825f0003e080746b00584c800c15349c001c080049312adc4804804c38c000e080018500dd488018b141c8004804ebc8000608002cf20d53c80360802ff902c0c0806c0803871002c68802a3ac31c001caf200c006e080107905f380802e2f5c2c01ec08001bb080025907e2350168081d93f000b7c826a02524800860800aa9738b848048081646b000e1480460800727002b80800e4224ec000686cbe800100800751169c98803c08006fb0279c0c0200800ab5077a808034080a53b0011e8802c080782b0004c08048100002b2f5d5080b41ab19800300813ddb0008c8800c1f9690001e0800527004eac806c0800be10da27c80d6080d1b100207083f008000a3034530814c0800083080009d0f95c9000a48ee2c002008008c3981cac8028,
  0x1142180064080788b001aa0800c080000708001e7215ef90048cc69a800420842d210003b4808608002b304ee7881008078b8001444a440001e381964001008263ad00006c8008a75d24002a080018d08005f301960100100800a390018608012080065301cb548344128fec01a4080148d001a9c83b208012310055c880260800493006c1c802e080131902406080120d43c40012af8d680050080014b025aa880540a3b5001180800fad0080a080120b2a64003052029c0078080215f00099c803e1d13b0000645487400342abb7400320801bc505ba68801c0847bab000060800c0801d690008e8801e080cf19000bf4800c02aa14001a1841800036034b2c00a6030ca80002058c3c006658d278002a0a686401300a676407d00801ff300241c802816338c000e089a8310000b8801e08052ab0043ac80c655f870003a08015830010ec810e,
  0x801d3f0deca882220b943c013208000b508000bf90fc91006c3358c8001a086b77700007c807c184134006e01ce70025008008dd01a6d08048be85a000200806a9100782080240476a8001eb355ec004e0802fcf01dc00803608004eb090d04804e019708000c237fa00030080024b0165808130199e60005a02a57c00603b33dc00080dde0c002801f764007a08007cfbf64688048080064900d1c8804203c3bc0018029ef4024608001012e8878808a08c0a8100004480e4080ecad0018c480524379280102080001d20682c80b6122be8004e027c04003a08004b1076608800c0801b6b0020d08054080011b0bd9d88036078b3400360803dc1001050806208001391f831c84620d5fb800068622a40010143b14005ab601d8001208001c101e42c801e01b138005a01f68c001e080068303da2880de0809fe50076ec804a,
  0x807e43001ee080340805705027fd8801808000899432d880560df5ac001c080017b6f716480020db920000a08014750013ec804e08007f7019a70805a097c11f00000c800601dfd000120ffc9c0074b28df400220805ae5000420801208120b3000564805a06a338003008000f1034f6880560801db7032b6c81180423b40074080011900cf1c8118080dbc70014dc8302080107b000d7080b20801c4f01493482c00813c79000704800a0f4c08001208006550022ec804a082179f0001c080a0c4fc80002608c0ae500005c800a9b51a0000c0800b472a7848801208000b508000d301a455003c08054c5006384809c0829105000264803c080049d0189b4803e080f70f003ac080520683dc0002701168006c037f400048080023b3929f0804c04b9d800a20807e4100063c809604f0c800bc080078b7daeb080d008003d70d16d0802a08021fb04bc6c807a0803d97005f0881840804bbf00564080780801723025530815c,
  0x80006702b980802a0800d2b00333c80060868dfb00006080180800c8315c030800c14581800363c563400325472b800240807b77006d4080548d81e8002808f4d8006e1d452c001e0a0a5590000108064070758008c244a3002ee1e585404bc55731400040804bdd024594801803abcc001a1f69700006081451b001c0c8012106720002e40a5140018029db400ba0d3020002c08028ed0106e88022064ca4001a079e10001008008bf024a50808abdccb4001e087ea0001e080cf4d000594802a080006bb5c170805008041330042d0807801eb80001c08056150034c880240801e3d036300800c0803235029748803008001cf030e2880545f3820000808004cf0f073080d6082122f0000fc804a315d100022038424008c0801237001bec80f6080e2190030b883ba084e1bb00007482dc19d404018060181c001e,
  0x8236870001208042080002f0e946c804810c614001a080007108002f502f2e9000c2c0740007c32e81800e40b9b80007e027c3c00c204d60000a6080802300309c82360801c4f03164880f608183b9000424809008013ff00223c8144d71124022c08511f10000cc80240800c075d80f480c208dfe6100001080cc1668e8000404bcf000081fee600004c80688001208004ff00b2ec806007a7cc001e081e2650007c8804208bd7c0038093d3c002a030190005a0a3c24010613fe3002d6080166f001be481403240ec004e0802b2700cec880220864b4002a7d9bb000385daa20012c08005c9012818836a049cd400ce06c2c8001c0800bfb0e44e08018080608500a590809c0805a5b001c68801a0801b7300088c801c280734001a08f526d000038800c080221b04e5c0807217489c000a080410904999880188642e8000c,
  0x1e2094029601f768000a082dcef00024c800c01ccd40008080b9b70004ac800cc9eaac0010080280301a3c48012a610a00054180000d080006b1552690026080033504eb2480a0bb2f9c00e00828e430006d4806a027a3804866ebca40024517824002c0858fab0000ac80460c5e20001e41ba94001a081596b0013f080720ec87c0006080930b002d40802801dc10005609f70400de0b09a800d0080028704e5e8801e0805975000654807a7980b802100222b8000a08031990158c4800c080a897000bc4803e84b0f0018a02ccdc00b60800fad0091f082e808000c501696081d4080041b00371880880eaa98005408007e103dec0804e160cec0014083937900017c81120218e8000608001a365ba94800806290c00880800c61001d0480240e3bd40110084140d0000d4801208001c90334a0800a0801319000d5c8032042ec80004,
  0x65ba0800a00800a97a98a08803c26cdc000320800af3a743c4816c080035f058c7480560737f8013808e5d7500005881e60946e63000034802415b8340024080652100788c800a080003b1cfae880a80806f110005e88038043d3800120800d3f00124c80be36edd8017c7fdce002f80800dc7002d90802a1a1564005411a98400a20800fa10040b0810e04d904000809d04c002408080f5000b9c801c0800779008454804208089ff000540804a0801583004144804c080038b0776f4813a08007bb053720826201cdc400020800b3f00d9e88072080035b430f64803407f56c000e064810003a080220300081c801a0a20880004027b4000440884b410000c8832a05a60402be0803d2100d05880ca0814507001f74800608030950168788026a00114000408026ef02510480200800d810123ec800a1501e000123d4754002a64c72800920b9cbc0190,
  0x82f1d10003bc80f608003f5080078d004641003c0825bdd0002d8806014d4a8001e0869b0b00008c80040823efd00009c801a9fc950000415724800620802ba30013f4813c2edc94001408002e700cf5c8016080aae9001068801808003f100d9c88038997c58007008e8a80462080006103570c821808029e905d944801c098d67b00000c80020601a80054026d20001808000c71168d0800c0800bdd6d4ae880227972bc0080080048b184b04808a080011b604a0080280800b4707521080a20b96ac02a81dcb4c00940802027000e4c800c08a1e0d0000248026637c7000041151b8000608522d700003c80720307f800e604e1ac001208004eb005828801010a08800240801ca504d640801e0804b3b002cac80920801f510f1ae0803001af800190080025f01296081b00808eab001e00800202ecf400345142240042080605f0002d0800e080ef9300029c80540800f292f1e2c802a,
  0x80013307020080320807e470016dc802e08016af0543c0807206a1ac003e043ea000300804f63005f8080700801c2d0276608024080009d04f998803008007370136f88006954b1c0056080739f006f4081ce03955c00840807879002eac81ea4e0dc80030080bc3b00178880380fe46800780b5453300000881ce0802b3300484480ca74f238021e05de540004109e3c006649a2c8001e08003fd08004a3007ecd00080800bfb13af8480063621b00090080178d02b5b08016080006d491a9c802c081fbe50001e4801c0800503014d54800c02efbc004a373e9800240800d1307f06080222129340096080062f008490807a13abdc0352086ad8011c26a0a00058080156705637080200807381000530800a0c8cac014010afbc009c0709f4002a08006d30027d0802a080042d013e6480220d14a800d8080143300cb28803009265f50000188150080014b57a668806e,
  0x802ecd000d90801202346400063001a000421459cc001203fb18000a0852dad00020480441ae564001e0802b7b004060804e08005031497c48072111da000122b1d1c005a0802e0701d6c8801e04a9d4005a5d090800840801e49004310833a08066470082bc810809dfd4f00000c807808000e5016f74813e2f1de00062080f74300182c80ac08003cbd8fedc81f2082abe7000060802c08016d90046a880a8080113928c7d8803c08000714d8f0080300800581071560800488e4680066936e34000808106c90001ac803c0801c4500ed2c801602e2d800540863af7000030803808000436b0c0080401951800078080085f004e3080323a010c00b408003970087ac8024bcec04018a077ce802c608000fb1a1764848a19b018001808003ada1716880780804681000888801a15244400580759b4006ebdf5a80048080049d016508807808205450002088034,
  0x80010f072fc080f808005090040108112084c8401207488cc003e09f9de10000108022080a9390001bc80783335dc000e080756b0002e0835e081187f0006e480a40801a4d004c64805401b6a402a008016250033dc803c08001852bc984801001b51c0036b2ff50006848e020002e0803edb0009cc800e88a7f80016b0cebc00180800c7300bc048042080baf100160880dad780b4001e0f08f8000a0807e9b00026480322d056000c00805cbf000820803455fbd80192080c9d90002dc801e08224210000a88030427b48007a08095ad00c14c804e08123190006f8814808005ad007878821608001150f57cc807e080006b0c07b08264080045d022938805090a838006408007f7824a00803c080121d0012188060080266f09cb888050686db80078081244b0000e8800a08000b31caf1c80206f375400528c61c00020080032b08006c5004a01003c0800f6b00293880040801ea1001f808038,
  0x8016072c901c801e2eedb00074080675b00732880b808016f7005a4880380803cd10096c880e415e0c004f0045ae0006e10cb140034083c1750000fc81142e78a4000e3fe7b800100803299000f78804460a87000060801d9f00137c802e08e1e090000788036339ccc000608314e10002d0805408237ef00010880180fc4380024081f73f0003f0800e0802011000bb4801e3b77b80066080319101840c814808013af004f8c80e6022ed000fc08004d500381880b2056cf4000206b8f0009644a64c005208084830004808056080075748fac480ca0459c003205f0f00001208112a9003b0c80060503f000600b86f0001e2ce82c003614ac38001807e80800d20805f33002324800408003e5006d44802a0801efd0c1e1880ba54e124000858be140108543d6c001208000250800101b83a81005e259524003c0d037400c6,
  0x801c81000de080920a10a40118c3a44c00120800455062358843408001b700e000803a4c644c01220474380024080364f00610080220c0ce400386e5b6402ac02c1d4004c0806d39014574803c080026bbc7aa48084080244100459c80360bf010000e08002b31361fc802208000f109483080481bdf80000808003e5053a10802e08017c9064f4480381e9dc4006407302c000e08036ad003740809c08024cd001178806c0802b4f029690810c0801acf0291a8822a056ca40040080014b1e0d2c85280801b7300302480b608011c5002288801e0800d81028dfc801208010f1005c9880960805003008294801608076df00ad70805c0800f0b1e12088048277738006408011392d93c0801a0800e0900193c800408005d10256a4802408044450004ec804a360fb8000acde1bc000e345c58007c080032900810080087bab10008a420ac4000a0800a6100256881280868dd10000888136,
  0x801db7000f4880720863ce90000fc803e080157f172618806c0371f000480833ebf00014080300b926000105d8ac0007e08000b504d79c800e54ccc800d0080030534e0a8805a08002a101248c833e0803ffd02cc088016080753b00194481760c62c000701289a00104080132d004ad8801c080a28b0004e0834208011c503a164803204460800a20801087001a248006083224f00089880301f5d580004080010108001fd12c601001206929400142e5ff40012080005308000a7144cb1000a0800e1d009684800299ad180052022cec00240800b51007cd4810e080153d020250802a080003513b03c80080dca2c0042ad0678005e079f74019e080008903579080803b4610003001f99001c6152094028a0801b7f0015b0800a08002c5012234803e72350000400830d6900018080ce0805a130027d480240951c45000014803093601c001e38d400000a08004c18ef41c8006,
  0x2d1d8007008180a300016880360836d5b0000fc8014071d4c00289f470400141fab4c0046100003d08000430abf610006a4b4c40002081c100078411b20002e080043f0236dc80020800125131140803a2f99f400360800b8d01812080a2080026901adcc809e0562a003ea082e73f000844819e080015113f37080dc08002f919a1d88054a1697000c6080065b1d4d2c813408030ef07910c8048027efc002208103db00013880265a820c002e0ee08000922a5f2c003a0802615007a28805002a18800660806c31002444803a080028d0800313018619000808000f1012cc8805e06fc6c00120807c07010098806e0805b7900031c80469bf1f0030014523000180800aab079080801812fb70038061e0700226080ac61000324809208004bd0209e0804808068570004d0804209726d900002c800a2b765800380804eb3024c28801808ae7800341828b00054,
  0x291d80188026c0801d4080110b0057a08160080055700a86080b008002cf408440809a0800f9500b754800e830c3000042062380074080028119628081a401d9a8019e0f51dc000c15c34c0004080778100513c810827c36c0012081b15b0017e8800c037770000c405348000e094274500001c8036d438100046180000d136b3c8012080024b01cd408096080ace10007448014092d64f000014802814b6bc000e0800115080011b0fb98100b8081801100141081040802c39000b7880b4380320036c0d3ef80040db91980048080017b0116e8802a1b3cfc005a17c970000c13a5680030082e41b0006788006080c2e3001c7480ce1177f000f4bf02080084080061701c3e0823008002e7030340807089baa0001402f9d80058080395b000438800c08004cd017fd0801a074ecc0010089866900006c801a080115f0020a8807c0800971003090802c,
  0x80243d00092480020803ff1002fc8801eceb38400820964f801160833a7300017c8070669444002a0800065072348801a01f9dc002a081a6b90021b080ca08cb29d00002480120800d212fe48880201142f8003cb6344002e209116a300001c823a13cc78006a1d6c34025a077d8000302691e0004c0fdc68005008002e700c068803a7ece6400aa1136200046089a54000c080079d0422dc80d20800d03019248801858a4d80006080003d24033c801208037a303faf880a208045110208bc80380806b570047a4800a08001d3165f30806608001a502172c803c0800f2908f58c800c0871b9d0000e48032417e3000220a0c7400420801609091158814a087965700018c80600800c73008034811007912c002a0805395007ca0802e08001e702af6c816a080172300283080126f8a74008a08017e91c4168802827eb980006086ae4008a525d380078,
  0x8897d100009c8078cd083c0006086650f000078804e0eddbc00360800469215fd0804e080279b07a454853a331140002008008cb1e3e80800a080003b08000470f882d00320800199080024103bd0900ae08000e508001bb07d5cd000ac09138001808f8c8006011437800c8231ed800580801979000f4881aa08003b9075b04803c106d94000e03b480001c0800035087f7880a808036b9000738803e080099bd7756c804e08003c7080050b003fe100d62e48a40008080003530bc2c804e08779f90000588036081f93d0003bc8060080014b60289480180800ce32d4dfc804c08005d50819b48050080033d05b0fc801852a1a401a4080049300577480ee080a1a5003de0802c08001c1012b68803c0806fd30175d080a60570e4031a0800dcd41303080ee264cfc016e08b758000c0800d79326b80802c1e1318001c07b330001e0800e3b0aded4802008f067f000044800ab29ce00018af2cf000020800e7d0c38d48028,
  0x80029308b06c8016080118d16ff80806608007b5023ebc809808009ad004d8c8096080de3d00072880240205d00078080051532d8e080be0d94f4000e0801d8900dbe88024090ec000300bfc6000040802b6f0011e88020080090711a5d88006124864003c480a94005808002950080f481560a9038006c08058ab0204608048080025902f490805008b510000a080391d001fa480140803ba5005474801208001cf08002bd04093100540806d730155a8802e08110c900017480020804255000fc880360800c6d002aac808208024cb1021c882600801fbb009ff8861005b548002c08004d57c742080ae0803f65003164802808041e700045c80500944e65000034804e08000ef020e1880720818d150002548040080045500540c801e2523780014080009701a0b0801808c54000340201a8001817b488003808000fb0143d8801208045490015ec80ba08077cf00c320802808009ad01a97080209bec9000400b78d0001e,
  0x86d78d00002c80760960d8d00003080da083b7a70005148012089da510000f8801e080166d000ea480720803fdd00b9688030097fb800a0082737d000078802a080b9a10009cc803203d060008e1e0c3c000608001010d126880300806191003438800e0839ba1000044801c08000830e5524800e0260380010080619d0151f8806e15cd540040296d8400260800d1f005660801e01bc7c02aa084c10f000150838422a118018612d56c01620800c7301dd48800e08069df000b748006024f50005a080115f0085948018a76b9400307b1b64000a41c9b8004a7db99c00220807f31005760800c086496100007880848a0b400050080079f2631a0802e02d5f400660443b800084c91f8003c4720100016026afc00021c0540002a059b1c00421465b800ae08002951a851c811208006830085f88050081825100030884c00695b8000e,
  0x9a02a4000c0876ec0012034490001c01ae08000608021e900086480080802e6f003e54801c08001750833c4801808006df0bdd8c803c08000fb459abc80b008011630a576c841e0802a6b001020816e080d979000474803e0800851002e78800c07d290000608002bd005ce4800a08006ad01239080c60211440014029bfc00541a484400d80875c6d00004c809a05f2b002f613711c002a1e5a70001e17f30c000c08009770906c48012025a98000a2e2eac002a0803c0101f1708026080855d011cbc802e080abf100088880c002b27801020800ed500603c807842501c000e08012c1044ee880460e099400420800edb2a4668816a1624ac02d40352d4000e08019450049f080182d1ca0009c03c1a800220800eb10052ec801a08046810144d08046080065501266c80240801ba7000b4c826c08008cb521654805e080020901120880020ef59c0054,
  0x80d70900026c80300837c5b00010c80be2f0310001e08009710c848480180f3324000c0801537008244800e0d835000a604319400320800abd010dc08012087386700002c80580470f40012080569b007e48805a08009a340280482fc154994000a2ee37800140833895000160801214b39c00402c27f4000e080a7b900112080a047286000060446dc01520cd27001f21236bc008a08018c70137088154080110b15c0f0801a080e1cb001e2c802208000e9017e38802408233d5000630808c08142db0002c8802e6f77dc011c33fdfc006008016af000a3c801e08001150800251063a89001608002a50073d4800c09366c0186080044909796880561449d400282135f4003008001d3209e44819e0d7c40005c09d66ed00000880401cb82803bc0802303001b7081de3200340014080e545002534801e080ae4f0053b080a649cac4004808008e10140dc8014,
  0x8074a7005c34801e08140f30000d880360f1f8c000c08005e70b891480720801169132e10800c0800727014e38800826c76800700800827006a68808404e1200048080049d021e1080060801733201f0c804e0802e85024228809c080003508005650d8f31003208241570001648088af2bac000c08005db11688c803209e3c0002e0830d1900015c825a088643d000050800c034838000c0800337080051b00458100280802dc7049350802408006df00b388803e9748e40066081fdf90010a080040800269007fc8808408006f15aef10807a9a2a94003c0800161080019100c73d00120800011138d00801c2bcd5801da0810c87002a9c81b6086efed000078827008006cdacd0e8805a08047870314c4801a08056b101a860802208021c70b39c4805a0802531057768800e62f1a40036a22d20009c0826f330000688054080067f0102808006080023908002f5011a7d009c02ca5c00060801ad50009b082fa08df3b50000348052ae9fa8001808e398003e,
  0x800ad911bfb080b408006ad006af8808a08002cf1222bc809e0bca280060041b88002e03843c00aa0909e05000028837e0820539000f04802208039af010f388014083285b000520807003de0000b40bf56800a8080038f1505e88002c3eb640052080572302bce0800608031f70004d480ae023748002a080010d048a5c80aa08001191dedf080420803f3d02af4480dc08001df080021d01cee500d2080044923163080620801f01000f2c8066388f600198040e50005a059f5c0064080881f0002c48042080178d00def08036053f04011c0f64c402e21d3eb8018608019510139fc81380824e7500022c8028083d54100005480020be6a8001201d0440024080009508000e505432d00fc0800065daf96c800a932c40002008000c7168800804608004433402fc806c08004a90074f4802008002e725156c800a01f458002408003b384f600800e08001c1204fdc803408014990dae14803c08061930013d48018,
  0x8059ed000474800e0cf268006c080043f0080b08198080015b010ae0849604c4ac010a080002f86d3a080480a2650005817b560000c086d6bb000108806c0801c990df4d0801e0d0764002a08003f16adb2080300c3b40000c080650b023b38801e14cab4003808004191e91cc8006035a1000cc085438003c029320003427e0e8009608039a100297c80a408001670f8b548010080267b0d5cb48012100001d0800025079ec1000e080142f001bf48030080adf900161c806427f45c00e009489403fc0c5aec040e082738003a02bfd4001408001cd01edac804e07d35000340808cab0007f88020085468b0002d88064080f02f005700806c0800acf06bc8880140ad2000028380a90002a29b6440026082f8d300019080760997d5b00002480420800c9d4c476080120825c2b00042c808404065c0030be197c00240e94cc000e08045f703031080a0,
  0x8007db229080804a08a8fc00107a21ac0054080a9a300c45c802408543400200800c5b00484480c00362b4001201dc68003008c249500009880040dbe10001208005294a478c8032080094f00237880520800313006684808c080119b001ba4800c080266900086c81360800755772d5880080810519002e88803c080028108003970277c140062bc6fc000a0590a00078087411d00009080380807b710007c080040590b8007407e3d00054080033b00a748809a81f654003008001e7083acc8630ce51ac005414f1b400200f9ca40018081952b00041c804c080092f1db4c4803e084c4bd0000588010141cd8005608014211c43ec801e08015c5000b008012b20754005a0808231004b588064080002f1484a080062a797400420800b934a1930806c080015b0a1f28800608054370192fc81d008230f9000b8480c40800a2100f48c801438206c000c07420c005805cebc0048,
  0x80099b00182c80d8080055d1d824c81fc0802e3f01a93480065aaba8004e080c499006abc80240800e2700c4bc8038082757100005c800a0800089431df0801e07f434001a7a5d00001883d2b0006c080b40d00ae6880c468a87001e6367e2403660283f8003208e4df700002c801ecabd48001ec57a940010080509f005d0c802c12f35c0042080002f09a600c01e66c2a400960d3928001c0800167d2bfa0804a5732cc00d0080d97300201c801e08162a9000c30814a08011050124bc800c080263f000fcc81687c4bbc001a080276b0a6c408052080028d017a84804e0800ab5a7af00800e0800a85002344801e5bacf8001008013f902a348802c080060d04ff90802a0801fbb007bbc801e0811ca5002720803608083b90016f4800c0800755002b34800cd15724000601cf5800100800a7f354e88814a080002509e96480444d017400e808097930001d487b21218280004,
  0x888a7b00007880540800067132ab08086269854003c30a144001e778750000a04262400920807d3f0042e881f8ae9a78011e2dd31400060800047080004f491101007a067d84003012cdac0036080024b07cb4080361b3934007e34fe2802ee08032cf001f24800408001a308003b3025c15002a08001c901b120808c0800c610cbea8801c0a5750003c27f528000c08012710cfe40801215a7c4010e026280001408045a30030888028080575f00c438800216e964001eb9eda8001608277e10000cc8030a54bb400503e9fa4001e0800e75003f2080904334c0000a1daf3c0012ce608800f8081990d000d4880826cf5ac009608077ef00d908829408029ed0297c0807a261214005acc3ef8000c0830911000100804208083b1003a84803c7edde40016080100f000f4880240800445050df080b6080004f4d70ec80040802add01c4f480c8,
  0x2d48000ea080694f0175ec80d408008db02e5dc820e081e58d00016880da0218b4005248a8f000480803f3d015000805a02a654000c094c2df00000c80a409cc14002a1c4558001e082fbfd0002e48012082cdd30001a8805264709400360803cf700526880c814292800287e991800420800b65032c1c80261803b8009c080146b00e14080b808002691f6c5082c6080112d0662848078080455300e5dc804ca3bdd400380803e7700dc3c809a08e8fff000048801208004c700732c8074080109301f13c80fcc844ac003a4213e0001401eb3800ac0526200050124a80004002280000ae0810b7d0001d480984f504c009a08012fd065ac08224080425b0004e880107b4e4800480807b5f0007f88044080009539c1c0807e1e3e8c0042460b40000a0802b27002d3c802a1e6ac80012092ec8f00003c80aa0802c5900cee080be080026900873c8186,
  0x800dd50029e8801e45bbd400240802773001af4800c02906400260800ab5023410800a21357c0020084c0ed00005c8012405c68002201baec00b0b8cd7400181a904400180831a350004ac807c720f84009e080006126ce60834808060cd000d70819e0800e1d11129c806a08004bd00ff00800c080010d271608802a080017b00ea3c800e080189d0c27888018591da800100805f5700274880480800fef035d1881ca0800b5d003f1c82f408009fd002ac4801051f0cc001208021e90aa6e8800608003730146648012080065300abd8807405ecc000280801fe7022e30801a1636e4002e080132d0e4a2080300828fb7000180802428cb78002418f15000020800c0700d904801008030bf001fbc80060399c000900800f4d030120809601ad0c003c082c509000054805604d27002ee39931c00761ec678012224ebb400240807b170004fc802e0803d1f020d608090,
  0x800a6f0c94808074080188f017438810032b6980044080637d00fd30801008001fd207030804a93048400521373e8004a08005bf019ccc800a1c12b00048080163912138080260802047006db480220800b230082b0803c0801d1b1c4748801e08054d102f31c81b8080183504ca4480dc0d9fa40012085506d0002d080260800b990074b4824008457490000ec839c08003ad08003b3009e8d00100809d550039fc816409329c00b8080037166987c800e08005290121588028033828002a0aa94c00020831b8f00013080168c2e3c00180803a5b032a0c804a5f08a0001c44db58000e315514002828cca400d22861b8004e0240b40038080170f007e4c800c130ccc00180874e6700014c805843725c02ea0804831005cc0849eba872c000a29559000f208088910015ac80ba023588016c4a8d4000064c1d24001e0a86780024080015b00ec70803c,
  0x8003fd08004b100a055050801fcd40018080691700fccc80083aeff40012080243d0019a0809aac7e8c007e2ac6f000487586a0005c08067bd011f38806c09b35001200818f05000190828ea9dc8c000608088f3004178800c08022a300be9080280800cc7004080800c2575c80054027b4000480801d5300393080663d56fc0006089b9b9000018800678939c00320a027bf000008801008000e3080010d082a290062275adc002a0801a171be63080de084e91d00019480280811d4d00033c80140801df516e944801c5844cc00860944380082080042db12db4801208b21450000308060080122901f29080720acb6c000cbb1e2c00ce085958008e374a54003e0e50a0008808001a5009510824c074a4800500f58b803d608006df0ff3848096184200003e15e164002a08214cd000470803c043ac800060801003001f54800c144034000a,
  0x82be590003ac80de08025b10108f8800c08011fb0029608046900ffc00260a97f23000008804e6cdd24001608009e304c2008060080006708003fb032941000cc88ae803b425adc001bc114948007e77aedc01260dd10001b0021f6000508d670000100802c7705fbe0800e08686a1000034802e080a3090007f8802c080069d00a150804e49a5b400c608000e94637c8804608147790032dc80360811953000b70800e18d244005a0807e35000260800c080194503234880662b1404002a08007eb0020d880ba03172c0018274bd40046080008373a8c88162080013904e4d480480388ec022a080149f001390807e34c40c005e080af75004188808a01cb0c00b416437c0002a8ad78008a03319c003a080025f096870803ebde06c000c080622100bd94800a088de800060822409000474804a1a73280046082051f0003b4809e39c8c00096,
  0x12ff0000fe0d43a40016080b01500016880080908d80006080207700a094801c080d0150003548006080019900d9c88002158c54001c08e3851000054802a0e0f88012c25c0b00008082f81f0003808018219bf00142098bec07ac09187c002208028bd03a1d080300800329008bb0802c7f2e18000a0db384007e08021a10008e88012047634000c07a184009e55bb500028a9b120003808012d10021b0801216cc4c003a08000ef0800175037ed9003e08674c5000044803c080031d04f33c801208000610ed080800a52f47c00440809f8f00055c805408b3b7900001c803a0800649003228808c0bbc10003608047e10005cc80580fa46400de243dc801d01680b802220b500c003008030950268e4800a080003508000c79e148100140284f800460545dc005a080f9e9000798804e080470f048abc80020800115159aa880120800fa700382c80f0,
  0x3a26080246080095f013bdc80e8093ca6b00002480480931333000024801208203570000d88012082af770004ec809e3be25800600aaf8c5000008805e0a9b3f100000c800c08025cf006b94801808001eb0e82cc8042080100f0210c080c60801c4b01ebc48158080230901979c800c081e5bd00101c8078026654009401c4c4016402d04c002867257c00ea08003e5a29258810208000b50173f48084080959b00090c80505ffd1c00a833f4dc000a0801867010248808008006f7004258801e080421900046480060922e690000108046080023900bf948092d157e00028080107307a2b082b20862ad100003c830676d3a0002c0800607061748804802f3c8001822fe3800060800355007814807c01b75c015c08017330020ac827e1eb270000c18a8c800100801543054798807e080110b00240c8062080099b10ec3880060d5d6c001e080013d08001af059ef1002a080017503c53c805208a9039000048800c,
  0x5b348001c08032ed000690800e0ec33c0046080050901e3a8800e023e1c00ba229b68001008ae46900007880e408111730001b082763925a4010a0802fd102461080f60877ec1000064810608037df01c6c8803e0801a511ea23480c40800a8b9db3cc806c080ff65005f1c801a0971d80114059560006640f6cc002a48a540000603dc0c005e02044800b40805071001e30800e2c2484007c080018d01425c81740bcfdc006c0801f9d00203481280804c9900e954801802156c000a02d888001e0803631019764805a558d380006b10dec001e0f83d000f608009051006d4800e061dd8040c08300a300075081d6295fc4009c0de6d4000a08008f91d85a88020080732b001348802e08019c700348c800c03f1ec00181b183c000608132af0017e880082662780064080092500e4f0803208027530006348042080051b0051588018,
  0x803e2300682c80840809f8900790c801008003fd0ffd5c803e08001cf0404d8804c07c8c0001a080630d001dcc80cc50f164069a925d4002ea08051c10018f480540631540040080015b028efc80080810525004eac80180822cdf00025c800a08001f3080025f01e9f10008088c4a7000020804e0800b1b0967e4800a08008bf037d7080120800b290038c4802a08002694f25b8802008504110000888016080030509dadc8006165e40002a085fba5000084801a080755f00650880c0080011b029798809aa857cc001e08010c10098e8809030c0d80042b8bef4001e08008e9132558804205add40014b2cc1c00220847a25000468826c2f2be0065e080a5a30017dc8018080125304e684802001e35c002808011ef00729c805a08000e508000e90359d1006c08121b1000a6880140807a1b0174708022080d1e300096c806c0304bc000c080d4a5006f9c8006944730002c099418002a090fdc0024bd77fc002a,
  0x3d39400163e1f60007e08000a701613482a2c986e00046d97d3c0014080064d42ef0c80420ce108005e08003f50d96ec801e04cdd000564cac5c0040ae2c64005449f014001408001010f95a480420721700022083a6e5000114800e0b2c3000100801fb5012630805008004eb004850804808023510048808040080009708002d70ee80100cc406e48005c08005d509641080480faa6000340809ef50001c880740365b00058324a2000922a1274004c08004ff290acc81b20800503634a00807c033a98000e735b440066a1aee0024a91fa64014c157d3c0460206de4001e01c7b800320d958c007061a7cc00182b5234000c080032907b3cc802a08007db1454e88038080177b001e58800c0802363047bd0801e08001cd06502c8018080320900158c803608050c90011d8800c04fe20001c08399af0006d88176,
  0x2a168004836154800620804fcf00092c801e0824a51000b7880460800623237d2c80207f8824000608001751aa400804608000a307487480cc0827ba700009c82a2081be9900008880be0e47bc00f60800359029430806c6d24080168064a88003e091d8c001e77a410007c080023301f00883e00800665009f88803c08019490b5d60801e08f00c000c083b365000364803a15f6a8000e165ca400400800d130f7f8c809c18adf400800e23fc01cc080109100a4f480200518a400280806079000ad48092d21ec800cca2db2000d808003b3005ff0800a0f7b84000c01fc44006c08a2f7300003c803e08002590233908052080006d0803c480360800059973da08060080510d000c6080122d87fc002a0801e4f000b28802c055db000043443e800200826437001048803c0803c11002c30806440fae802c60801ec7006bfc81480802e9300dd648230,
  0x2adb400720802443001228801e022b3400640823c8300033c809c7016c400545f08ec001a084588d000280801e080042501564480120292a0004c2d6918006208058ff019dec80100a9e6c001e08032f90055988006080007f08652c804a9283b800d20ddbc4000c080008b08005ad03370d0004081174f001e9c80560935e2700002880581c2eb80020321ec8000408000350580e0801a0812839000104800491c614005003a754007802b4cc00f408004d5340d4c80500800fb51ea60c80842000005c6c0dc821c60258404e008024cb02fb1c8048b5735400401981d4008c0800c7725007c800a5270d00012097ceaf00000c80c014b6ec007e0800d81677eb08036080029302b8b480260804159020248801e78626c000abafee800129a36d400260800f7f0012f880b8080005306aae880660818de700224480300ad94c00121078680048,
  0x4b604c00060801cb7000aa8809a08002dd304914817c100033d004a5480f40803c6b008fc480a808000350800119084ef5001408b525500001480520811cb9000e288020100001d455af880220802ea300bf34803836fa94002e3c35e800960930e4000e76e0a0003c081c001000a8880b408002dd009bc0801e08aaba300002c8010080048b08006490079a50068372ed4000608001df043af8803c0c76f000a80822f09000440806a08026ad05540480c6db5460008a02b944002a08001250190f88134080c655000af08208050a0000f00804eb50005a083c80802b9900905080240807e67000658801215f59c00100800de700c12c803e0804d65008cc8800ca58050000a0e5a94006608000ad03b1908030080016f080021d021f91006c0811f390021488008080b4dd0001488066027b8c004e025fa000640ade9800b008010933da9a880d008001df4bfee880980802665004d788468087fcc70000b8803ad7feec0014,
  0x800a210017288062080035500c04482bc08009fd03cf3c802a0824ec900064880140cce600016081276d0002c4806e08020e3002528809c019be004b01dccc0001813a750007c05cb38000208000e308004930130c500ca0800d8d03c180801e06afbc000c02e0740096080016f08001eb016501000601b0e4008a0887eff000060803601c6d4001e07cff800140802a65001b108010080030502c9d0802c0800dc9007b288064082659900099080420800d4f00978c802c080d4e3000284803408001c9020f7c8006080035f5c6e8080808bc780001808004550039508106080646700062480d8601cec0026036a78007c08005d5008190806c0800745001e78851e08956b700008c820208046130441a88012028df4003e28b2c8001808288c1000448800c080215903bbf0807c031b1800061fdf4c001e080161b03ae3080e6080127300bc5c801612cbe8002408087170003f08050080098501aa10801e,
  0x1810800014079ad8000a4cc194003c2f9754001e083d05b00033080080801e13076480810c08004a374faa8803e27eee40028131eec002c169844000a057cf00062080177b00344c8046596160006cc6f228003246bc5c00361393a8000a04c104005a0311100012080110500879c8042082c569000948807e0802ab9071b44800e0620b00024028c1800420e27fc000a08001f72df4b0804e048dd4000e6043b8057401d4f0010e0800445010f5c802a0800af100ec408014048c880084080a7b100503081321731ec012c08585ad000274808e0800c5f18f1c88048080183b0bb0c8803202810c00a8db298c006608004cd03ff58801c0800b6501b03080140a2c880018080045d03eb588028143d78001e080326f00123c804e08002cf08004630081f100061012a4004203eca0009015e9400054,
  0xc0520001202c9cc002a08151130001a88018081abff000cb885aa0802f7d0037d4802c08001b108004fd0112cd01c85f9864003c08001c90732f4804c39369c003208132cd0002388022080033d135edc802c5c6524000a08006c50025688030addb5800780800209012408801408092c3000fa08004080059f0043688008cf6788000c1a65f0004e477cac00340e0f0400420f868800080800377007958804c080112d005d00801e2f1f3c000ebf8688005408001f3649c00801e782efc007606fd380054083d35500027080300802e790714f080060800199080022d0106ed0018081b9eb00009c80b00abbd4009a32f100001408042290582f8800a0807357015894804408302c004608009eb62697080c808001a3036ce080c0084fe0b0000e0801e49c71400660800b23003e688012080082300e2e4807008009890034a484a60807f79000328800a0804d9b03467483140738940046,
  0x8000df14752c800a04f3c8000c059e800006113604003208001010800199048df100ea0851001000034800a986508008c08216910001108256141f8400320801369001000815608158ad000494800a0802b3d0015c08006083de3500003c800e0800f25008338806c057d40001008005ab00bca081a008004cd00fca0819e03643c000c0c5d14007c383acc009008d82ef000024805a08001bb1608c0815e06d28c00fc3ec2cc003a080023b39acf880181e5a18006c0803853001950802a49209c00500805f95000e2c831e221960002827dcb000181f67a00006636f3c003c0809397000294805a2965f8004a080152b032df4800aaf53000014027bf800060800a8b006e3c80762779e0000c0800065080051702adc9002a0828ed10000fc8020080834002211d7b000c00800167073050812616dff400e46345240002028b28003c,
  0x8027b302372480420811aa1001f20806206cacc008445053c000a01b900001211127c005646381000060849df3000394807608011ab0044b8804866a8a8005a16b18c00da08002b338f8c0817a063fec062e080051121bfd080060589ec001a08004492a5f508054081b5e10006f8801008001076340f8801e080075700d83c80140805a670014bc80285a2a0c0026084bb7100003880480800cbb0325d8806408002651f5570802c0801e1700bac88004159090009e0800b57001e148076206d780092080771b000c8c801c08010790993b480840804f870023f4804e0801d2100fc48801e0801e13000f6c800c01f9bc001e080112701351880d8042888012e08011c300bfbc818c04e40c015a034aa0009208112eb00097483ae08d7600198080042502959080160808ba900023480240550bc002c077b34001c0801d9f022434800c0800265038a9c8006d970e8000e,
  0x80018d067b60806208aca510000a48018080149f02c02c80240f7034001608010bb0039a88062197b5400520800dd3008f70800808015c1004180803c27abe8003c061bb001241ca1d801b2038e04006008013430e8bac806601cdf8006aadf63400b608076b70016a88052ccd464006603d7b801dc08003015b405083d6bc5f2c00380fbddc000a080401b0009c0803601989c00060817dfd00046880181c231800380bbbb800060803fd3004b1c807e080c29f001ae0800c08013ed00cfb88052080012508004cd01d8d5001280c340005002ede000340221e800060800ffd00936c8066080002f080004308bda1001a43c78c005208048590004388026080a31f000d6c81ce08002ddbcaca080fa0801cc900585c82520804c0d016548805697393404323022d800767945d400741153cc0006047698001ca77ae000080800d130063b08076,
  0x10e7a00172b3e11c00aa542b18006608068990010b480d2b11df802a6023b8400480753f400a0080a7d10007ec802408000e5d764b4800808086a5001f6c80d23d14a0000ab9c5ec00320801e9514ba7880be18b6ac004208032cf018138800e3bc92c00040624fc001e0a0038010a1000ab501f9fc81ea084d20006e6fb7dc003602828800e808003fd19b6188096317d6c00085a4c4c0006080153d11ed8080887b4fb0001e08795400863a0bc80028083917b000048812c047e8000f003f360002c0800f5b01c8c8804203853c0016cd633800020806c83000254802407d8cc0130080066509f59482960800f95019fc080240800509003368809a360c0c004412503c01ea64519801b008c56800b008037ab04af38800a08031030004ec801808007ed63b84480121f07400030,
  0x8032b700e2b08002080a85f0006a4800a080085d16e798801e08017410398dc803c080029301287c80320809947006d608082080306705c1fc82460f6330001e08000290bdb7c8074083139d000074805402837c00100bbdc4000e01f1c800160cb6040038080743f00d28c8012128e88005a080e2bb003ff480100805803005fac80c6076d2801aa1698cc02e40804b0d000cac80c00ad41c006408015c1309d1480c28bcf0000ae03a39c007c0800eef012894823c2230ac002ecf20880032080009516fbd4801c24000c000608156a900051080421e783c002078435400281ecfb4001e019fe00020c29fe001d208001e72e647c80981b2624001c0800067080080f02a3b501c208000253810308030daf970000e08398030000748006307be8004c080335b00075081fe793ecc004e0c9bb8000c080224b00fcc0810a0e89f40066,
  0xc0c7e0003602ca5400180cfdbc002a11a7b000180813d0b0001808108c82a10009208001b1016334805808002bd626f0480c60819e8b000e1080205f2c3001785e26600290080092300464082740473e8006c2800003aaff0080201d74c0001e0800fd300245c801c08004e100729c803208002cf005348800a0809efb001d4c80ea123000003617340c003e08008ad10146880300281f80004d454d0006208002dd0184ac80fa080001f161c28805408100a3000e7080180800dd50f4c20805609fb9c001e32105801d40800745003f508096019abc00d00800241568ca481a608097d3007528845c080006508000ef06b9c100de02bfac000a082258b0000f0804e0d5abc0006057708001a08001852886ec80222b9fb000180803cdf03ea608060da2da0002408058a3013a888012d9ffec00360803833000888803e0a682c0028097efc0036,
  0x4ef78010a0801c33008464802a08004a305d4d0800a622bcc004e08019b50066c0805a0374dc0020660cec00963cbc20001608005db134e14807e025218002c097bcff00002080480801237001030804208000b502f5e4803424d854003c41994c008c08662270001c48030080064960421c804001a72400540811813000ef480ba0801f010011b880e60802dd3011984815a93bfe8002c22f84001260806c3500d8bc80f6083d99900032881fe01cb04004e175e100082080443f01b7a4806e0800dc700cc50815c08006f1005a28810808129e300044880060805fe7001004805eb3ee0000360805e57006684800616ffc8001e03939c0018080028300b37c801e081042900012080cc080080f51aa888006080181d0088ec80240804c0700678c800801b964005208001338573408018326cd0004851d3800054620118004402ed50004e146fa4000a,
  0x5e4a1c02f887a1ac0078361194000c0800095390d1480022bb4900028c57ea0003c080027728da7880c808003c70088e882080804fff003948818c2e173000020af2940052080032ba412b88056080544900a89480c0363b84007c0e5dac0008082ce0f0000948096080131901c288801c082f07d0000f08020080349100cc7080280801d9f06b0a0800c0800301026e98802c0803b9b000a908048100001d1325e080ae08276830000748028080008903423c80180810da70003cc8086080020b9173d8815404b810033c02e15800da089dc4005a082b8370000b080ca08f942700003c8188080006b05bd5c808265e728000c0800c83031230801440d978007e08585ef0002e48052474198000864d818007c0800a7fb32320803008000e3992400815e260aec002a080b1b90008b0808257a014001a01f1f8006c08131b30000e08046080006508001eb0bf125026cbc72a404d2,
  0x39c9e4000e08005150105708016098a45100002480122674e00012080046909531c801e0800e9508e800803c6158280054080006b04f9e0803803d3100012317b24003c08000c765506c8018100004f0cc904804608038210355f880023bfbcc001e223228009c0819f250000a08058080038b0be590801a0c502401da08869650000e88168080080f06f5f8829a080a759003614808ab76710007687369c00c8080b98d0027ec813808001d304bea48102077b00000a08088cf009ccc803c08003d100639c802a92ef20000624ba9c0018acebdc003e0815263002368806a0803055003ad4800e51bdb8004008010c103b4a8800e0800b1b1dbf9c801608002a1049170801208006bb03131480060800ec30c22808024080d69d000138808a588a5c00b608002cf080033502df69002e08f62bd00003c808408713ab000024802a07950000240a5708000c01b36000a289ff640158,
  0x8017bf00fae8802a08008db00b504800a080004f0800161051ae1006c01e198003c1439700038a4e360001eb0f7440004080258d001b9c80240811e9100015c80545afd2c0086076a6000c008034010025a080040992f83000018803607eef4003c0e7eac003ece2b2800be080680300359480ae080694f00162080fc08917fb0000788014082640004e29de3c007e5d1528018a0800161204dbc816e08135b3000108810e080094d143ae4801a080205f0acb98808a08006c506b1dc83060817eaf000218806c0807d75000d70803608001af008b04802e0800445038dd8800e04ddec00460800683c267008024080b2d30008e8801e0810ec10001a480020417b8008201a8bc00c00803d7301fa948026a3679800100801d39122ec880545278e0006c100007106b238801e0800a6734245c8032750878003c08002b3080031303025100640800059085bd8854030000035c8e08810e82d5ec0360,
  0x8016db004ebc80780335ec004c0800a9901b7ec82fc080663b005aa4827a080085900fc48802401c170002cbeb71800364ac884003a080150b00403880120479c4003208008c3014ab0805e0800be9010d64801e0903bd300001880a255050c009e8502680136080034700537c816a0813373000ce880460801d4b0dcb9c802608007e1002b008066080bae30045ac8046079b180026955534001c086859f00003c8014a0873c00ac4f5b7c00ba6fa5f002540800b6516f118832808002f90a27688006080018d08001f308a23500060800e3b0098a0801e0800f4d055b3c80060805293015c48804a0800e8f0dbe7480061321a8001e0800f310c5f44800a0c92e80012097a9eb00002480320806b110013a080d208079ab00e794801608094e100375084b208017c9028624805a08054e901568880100805135004cf8800e01d41400460805e73000630803c329dd800626650bc04b424917400c2,
  0x800eb1004e2080fa080079f076494802a01ad7801a6080013303d31c803608a8c1f000020804003342000560802c0f043a0c801812d15c0030233aac001c080384b017a9c80f2080031d00db388040096288000e0800ceb0351bc8046a119600038080e16d003e9080b22bb054003e01d1d0006405b99802b8280000536c8b8815e08000b30bdde4809a48628800ba080096b0ccd4480c0080015b01c47c803e08017630170d8804204a2cc001e097c48001804d1880006086ad53000104801608000a3080013d08ea71000208003fb00942480180800a130345d4802e080017b0a2f00813e02f934018c8d8364019a08007d3105848807c0c2040001468ab68002e080279d09eff480180800557016fec8032080139d07bad880d2082e3ff00005c830c080050943c334803a08006df0108d880b4080ac61000690802a05241c001a055718001e080ba5500016c803c06d8dc0024,
  0x8045f70016a8809a08170d500011480120803b2d001380803008001cf1af5e0808008005510094a08022080035538f10c8260080f79d00058c827035386c0046292410034408001fd04364880cc0807e7900031080100800d2b0abbd08072081dc1b0003b4800608126d7000780802c1be3f8002804b0d800060802db300a2e48002d341e800340a7820003c0a6c3800180808617012018803606bb440002080028d04f8e8803611f504016e6de50000580e7330000609220d1000024802008022e100c10c802808056b10012fc804802205c001a08005db0940f080540800d8b074de880a66bc5d4011007367c00340a1034000c0800905068afc80064470f000e0082d4d50000d08010b6a2100008080316d012d608070080014b05d480801e0803d9d000ec4802c12d304001821c124017e0800455173f40839c094e4d1000018801a08032c900094c801cd8ec34003e,
  0x1f4748005a08003971f6074804208000dfb9eef080ae194ebc00ec1a0aac028e0803d73037540831c080e8370017b8803c080084105565080060fe7e4000838610400700813f190000fc803808c3d40028080059f00eb1480a2d5a710023c080060d00b258803008cb5030000888042083421300007c804c01fc74008a1569780056072cd400042a4704002a090c00001e0872ceb0000cc8054080254300069c80180801d7d01376480ce0802c170043108084080b9cb000a28803c08d4f8300005080820800133080015b0266c500129c5418005408001a501ce0080fc0805077000c7882c667269401900801c550019bc802c317d4401d86292ec00980813b490009bc80fa08004a9007110801e0800a1303912c802008066cd0038b480360802e9d002518801802f4980058080477d0080e8801208001a50089dc801808000b308002b304953d0008b40974003c08059f500060480480845c910004548012,
  0x9b540004203d44403660850b490002f0804e0801e4d11faa48006080159b013a788016080c2530003fc801e08007cd005be080800291e0003408002f52dee9880623d111c005a4f7200000a080456100059480480805491001a7c81764496f003160822f0300018c80ae08003a10045488018080e98f0028388012080240b089544806c08625c001a4bac28001808000250cde2880a01ff6980020080055d00fc5880040800199008c70801282b69c001a0800955730228805208016a924f57c8162080a9002303b95300022dbaf5c00aa080121f0723e880360c58ea5000004802e0521d0004a08003014bb01480d00819769001e3c80860456b00018299c20000a08008c300390c80360800443008b20800c0800515002ef8803208256010000bc81aa0806b41003d90801c080ecd7001a28800e080478900091c801c02f01c001e08000c70b7f48802608a26410000bc80965515f00004,
  0x144c140042080017b0694d8803010000b5110f38800404782000661b170400a808062db001c44802608004450bb46880c0164278001e4250bc0186098fb77000010820408005f303968880f033f728007808017c906194880660800d8b00c454800c0800fd1006c4c801208024290a8250809a0800065080067f037d4d000e9e95c0006408008bd2a4fc88054074fd0002603e83c005225da6000481397100006080fe69003534808c1fba1c004603b2e0003008002a1dc2cc0803c2cd168000c0801021003b10830208000a308002ab05d8cd005e080927100f150809e0a23940058046794003008003470204fc8324825a2c02820780d8001808809800140800ce503fd00801e080b3450028fc800c08018710e3c9c804802e604002a3f87f8000a1c827c002c0801c8d0011ec80b4138ab4002e08014b7000d0880060f657c000e0849eaf0001d08018,
  0xb4e64001a0bc4e8001208a95ad000044801ecc60e8004e0250e400220915a800180801ad700088880140800f2965aa60806004a4e000a64b1af4003c252bdc0008080028d7ed804804208002dd24071880b2080132d0592d4827e0809d6100057881a2092b4bf000024802a08000430928b0802c1377c800dc1b360000120629f4002644fed000a2084d04000a0806b9f015dc8801a0800281057c34804808001370888c4808a0816b1d001c608006080105100376c8018093e04f00001c802e08000ef02dee880681671980018080042d0df67881c0081ec7300016881b609c44400ea08002b301603880740800b2d002d2080ca08006ad0038f480c2080014b0800175013eb900e208010a3003e1c803c0800355009dbc800808005cb009824800c064b2c00a8080010f021fbc803c0803d0d00054481600801979017994802608015bb006430809608000c120413c813602746800020800ae71a4c948054,
  0x8004a902c99c801e659ee800040801df501b9c0809001faa0009201fc2402c80807e410020948008019e7c003c54d0f4004208001b700d5e08028048090000601cd7c001808038b700afbc800e178958004c084a20001808042c5003330800c0800337015798800c2a62400014080a9870056388094080092b08a93080540800ab50c3d388056bb0904012a080826f00097882b20800049080008b19e5350150080c179007d7c80b40aa9f1100000c80321023c8008a0be36c00468eeb88001208000fb178d4c800208044a1001370801e0805e9f008e3c80061915e8007e0839f9b0001ac801e0849d000100801c8d02cb50803c08018e50052f880082dc488002e14c0640134260b0400600f29d400de101c380190080003d0522d8812e08000e308006df01107502da08002570089b8801208021d705dad480080812f1700016c801002a96c00ea07f41001c2,
  0x8037f700dc30801c0779e8002c0800c6d00e680804e0808015000f348088081070f002c7c80560802615003f88812a03b10c0174080681701a67c800601a9a0000e080024b0800269009b5d004e1aa05800300a9948001e1357540040080991f0001bc8008077774000c0c6a6400183e366c00645e0014005606a94000360483340060080042700c8ec804c080089b3c693c800e08003b30051a081720a83e405a8081208300169c8024c5817400220800067080038f0626a1000608003b3029754807a030020004e8659f4001e48e76800900800aa9328b98801c080dc99000ff0800808004cf7b7b20803405bc98002007b0f8006408004a3009f308002080024100b3cc80101c01c40020080c0110002a480acbae0f40012375ab0006c03865800a4410cf0013c080035b028578803e08028bb001ea48118784134024e0806ef3000df08156,
  0x80019104991c835a08004b103c130804c1a4a38001807bd08001a0821817000bec803a07d7c000b420a0180012084077b00003c80140801c3308d2fc82341b9fdc00e4404b0c000a080031d04c2a8803c1cf8300008065cc0003008b5d170000208052080771b001fa480120803335002208806013612800380251480076080cf790017c485f6080052f32eeb080be08016b5000e04801e080063d0fad2880360807cd5000fe48006221ee000145eefb8004247944c001e0803f65012868800a08002e305175c800806698c000a8ae640001802e8900008080015b00cd00803a0800827006ccc808608001610d1c80801008a009d000060807808043e70007b080421dc49c003c096da4013a023b0000b808a9b8300009082120802abb000a6c8034080020b01d5a480380802653018ca485d458ce3c0042154ae8000c04cb30000e367fc40012,
  0x1ec78c003209cbc5b0000108024290ab80030092dc800f40605a000e6080f20900167c80340800ac1006cb4814a0800e3502dfa8801a080397d0015f4802a09197000061dde6c004808001df080045500995d00300800aa903e5ac80161a8e480078a58958007a08006f1003844803c094554d00001c801008005290d818c800211195800480ca358008a08039cd03fdcc810814fca400400801241044d3c80060806d3f003f78801828df28002a082b26b00021c816208002bd109c2080a4170ed803cc08009d9003e80811a06f7c401780803229061c5c8036b27e50001e08007bb15765c801e15ffa800260817a8f000c4480be080051106aef080261874fc002e08f4d390000488032029bb40010651b3400440670e400220800d3f008328806608011c50012b4801a08019ab084a588004083fafd000270804e083abdf0001d48056080178d000bf88214081313b0003c0806e,
  0x800685475ee0800a04d9ac0002713f180064080098f001a40807207d22c00122729e800200801c8d001b38800408001f30238508054080351d001ae8803c08015832071b080560802f1102deb4805a357e500006037f9c004208000ad022ba080c00800503003b2080ac080042d1ddf4886b60837a350000bc80fc08a6dc5000034805801fee400060824dcd000408800602a21c000848968c0030080022302132c802a284278001e060224004c080c07d001d1c80420800eb1002c40802ca19ab8007c080017b04a6d080240806f850055388038165598001008001c92599c8804410c630005424c4d8000a55919400bc02e1e40028080368f002364808008003b3006e6c800c0811069000244800a08013672743e0806e08001993127fc839033235c0154086f01700009c802608017bf00587080940fd998003c080041913d730803e0800e871251ec803c7b18940004,
  0x8b04e30000c0809c2235d80006080074501802481160800e57006e30800a08001df00d464800e08005d10058a0802a0800301081104801c0802d9d00126c803e1d38880024080768500479080362cfc8400c60809f6d004d18800a080097700cb7c800202b1c0001c0801499003798800c08005ad0af8308018082d0e90000c082fa6f49ec01b80800b23021d5480cc080103905d16481080303ac02460962a80022919e3c004413c6340042800078000420dbd00006b78cf4002406fbf4001e08016f71c554080448e8a58004c08065fb001f2080360807877007adc805a10b0000006080d9a90008648048102ad4002608000430c19b880ae0839a8700023c87360800abd210c90800208001c9008f84803008034c9001f6c8004b1453c0048af7c34008a083f62b0000c0802a080830b00687c80500b584400723238280010080294705cc5881467b1934004e,
  0x80efdb000708801202301c00064e5ec80068027c080082080029502cc64801a0800ef9077f50802e08a7a4f00003c8014080333500251c800a0800035080051704c33900860814ce700119c80281c54d40032080166d011668800a710454001208011f5002e20803008016db022b00802c08001b12a623880a60842ead0003fc802c1eb3cc006c0a0eac0016073e00004e086a0c003c01b4d4021e17ff9000fa3cf2f4022a080094901c83880220804d5902505c800208009f70d65e0802e07a4cc0026060e380052b267f4024e0802ed3048c38801601e1740038086929b0000948022ac53480032080119b058204804601f1e8003e082c39500029c801e0de470004c03b71802880801dd70007c8805c08002873b8f3080c00802501043bb081b409b587900001881c45691e0000a08133cd00012c80020d2d280042080109102a3d4805a3226100028,
  0x80085f2003e88014080010d0e3000804008000ef080041904f681002a61b5f400120800dd5002298801a08108c1003acc801601f248002c08037d5024eb080642d3108001a080063dc3d084808e08088a50001f8802a500a6c002c08027c102bf24800a2e81f8003201aec402620813fbd0003f081500804a23004d70833808001b10467c080d836b3b0005e024ef4001809952330000248002028060002208032d10004a48024c16fd402844dd8240054081cbf70000ac800615a7a800160800445079554802a0809073001f98801e3d5bac003e09a788d00002080300656c000761b257400021c19f0006608002e700589c8058080018d531bf4803808002ab163144800a08000d3baefd0801e8db34c00602ec80c0012294450001408633d10001a884f208042430005ec82dc08015410037b48190080648d0010a4807808000bf036ccc800e0e9e40001808013d50669108034,
  0x8004fd01fc5c801403792400fa0a26c0003e080081500aa4480161c693800600811bd50001688030084fd0b00037881f8a1ab88033c22d2b0049e08035e7004974800808018ad0c1bc480040800f1712756c805601f630002a2ede6c004849576c00420801f4b0b7728800a54cc0c00789136ec00264fd018003c0800a61b20820803c282068000a9d9fd40042213870004e080753b000a5c8032080163d16349080066cf40400367b05c8009c08001e7035ea080421b2d7400360e4970005a0809037005a94801802d88c001e09f16bd000010801608013d502199c804a080092f03f850801e08069e30128e4813208000c78ae090801c31ca5800380db9580082037f44069e0801dc5000db882440801a0304d34080660809b7700231c805608021fb005258804608023d5030da4803c08011a10a47548008082e1a100013480426fb7500004,
  0x80b82b001580809a09e52c01a0a7b9fc00cc080d88f0047e48606173b5800a8052fe80010082f8930000a8812c191820002432e5d800120801d0900d92c80060801b910f9528809001a5f8000201b634000c2d6304002e08008cb7ac7f080060802ec300ad4c803c089c28f000054800e100003b08000430ee851000a4f7db4007208008590044888008d85ab80016a3d1540050091432b0000348012698f48003408003a1028290804e080076d00fbf4804427a9540072169538007604e264061acdcee803a2080157f002924806a745e3000381c262000100e13c000120b85b400140804eb300043c800c4bd9e4007c2b8fe400120800709a3f44080560803be3003ba480061dda48001805f318000a08096cb005c7c80484fb30c000c3bf99400203dd9bc00760802867000b708048080015d00d9e08042,
  0x80029301aba8802a928db4000c08036e30502cc824408035c3006b6481c208007510472508018080069d007680800e22d4c4003a080003d080033b0555f1005c0800a6f004228806608109db0018ac80100800481007a9480024a38a8002e08896b700002480fc06aeb40014b5f16c004686c7c000020844ba50001b4803408001af9ed78c8006b73d3800086e664800363126a400de080006b0800209031b7100be045f5407c28ee630002a08004d5019b3c804e08001af08001f3009f6100080800fb3003c70802a3d9ab4004e08009a33f2fe080060801bd7000f74807c08078ad001b2480240809acf000d1480720815ad500297080860df72c002e0800503075f4880380e8948002e083c24d0004ec801e080166d00c300807a080100f0013fc804e080055d009830802a81445400300800ffd00f7948012080014b24221880b80808c5d00028880262fed24000a08013ed000d98804a08001d3278eb4805423461c0006,
  0xcb42c001c3a77cc00121ba4b800900809409000738801408016bd007dc0808837e510003c06a608004e18389400060805d6700045080060800e8f009aec803c0804e8b00146480901d41440026171c2001600808261000f6081280801b0508bc9081c0d21ad001f80801a2f001320806e31b6bc00103b4fb4007e0802b31010548804a1aa01c0022080020b21e910801e08002c508cebc80aa1d93c001426d6554023a01f1b8001a080010f50297c806c0e1f7400643f489c001408d912300004c80360803a03000560801608004a304cfbc80d802bd04000e1382680024080001f65e96080181818100024,
]

theorem S0 : RSFrame.seg 52065365000000 52065365998070 0x410400041151541115050555500451414450455451155545051450510455415454545550554515451455551451551415555551455115450551411555555455551551551555455551451555555451555551551450455445551451415455455551555555455555555555555455551551555554555555451455551555555555551555551555551555455455555551555555555455551455455455555451455555455541555555555555455555555555451555555555555551455555555455555551551555555555551455455555555555555555555555551555555455455555555551555551555455555555551555555555455551555551555555455455555555555555551555555555455451551555155555551555555555555555555555555555555551551455455555555555555455555555555551555555555555555555551555555555455555555555555455555455555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555551555555555555551555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065364991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52065365000000 52065366000000 52065365998070 0x410400041151541115050555500451414450455451155545051450510455415454545550554515451455551451551415555551455115450551411555555455551551551555455551451555555451555551551450455445551451415455455551555555455555555555555455551551555554555555451455551555555555551555551555551555455455555551555555555455551455455455555451455555455541555555555555455555555555451555555555555551455555555455555551551555555555551455455555555555555555555555551555555455455555555551555551555455555555551555555555455551555551555555455455555555555555551555555555455451551555155555551555555555555555555555555555555551551455455555555555555455555555555551555555555555555555551555555555455555555555555455555455555555555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555551555555555555551555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065365 * 1000000 ≤ n → n < 52065366 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065365000000 52065364991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065365 <= b) (hhi : b < 52065366) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065365 52065366 RSData.cov b hb hlo hhi
