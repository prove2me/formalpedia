-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999598
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:47.622909+00:00
-- url     : https://prove2.me/submissions/4b8b46ad-c553-431e-a0f0-aeb33548725e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999598. Every even n in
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
  0x4cc26000420800c91093bdc800e08015b501ffc08082081a0830000e480240806785005c4c800e40c9580114060970011e147204010a080032b1b1de080161933140060080050304436480c008010e7057e0480360942bbf000018826c08009711a61508240d28ed0019232a79c004c0421d40014080363b004abc80361e50e0002e8b67dc000e08062fb001f4880580813c97000f788050085bf7b00011881b00807a5900308880e408faea7000050800a0801fe10022ec80120825c67000198801a08000c5014dec80065946880076080155f010c748002080d99f000118807609e4fc003c082bb5500006c802a764c10000e03ba1c00100354e40032028370007608031c300048c800c035bec002c080032900aad480940aca37d00000c8006080035b00936080060804bad0033fc8036080092b2bf9c8802c0804297029e70803a08001fd027c54802a6049c800240800047297cc09624,
  0x8b61000e813a6a0004a16604c0046080002591ba80801a6b0d64001c08042cb006dbc803e080118301b6e8801e028e4c0034080070901e534802409ccf7900000c801e0800b23060cf082280800cb51906e0845e081d6bf0002d480e808003b3b6cde4801e08003f10800623008a49000c0805053005f408008084d22d00041080360273040012080143300e02080121ee3e40072a9bd18000408009f500a350801a01a09c000605569000120feee4004603c420008408021f105b6f8816a080a98b00190c807009e61c0144a8e37c00ec080059f1aea848012040a2000600a86e00016080201111a33c81580418b4043e08099ad0097b880b861bcd80030080096b0061388060026208001a08176270000f48018037bdc009a0839c6d000420801e08007511238f480260b862800c008005d10333c8801c08001990736e080441010380022080013903a3ec805a,
  0x2d70580048080289f0044d8801c08007570030c0803c082d8b700016880020801bf7000e14803a4ae89000080e1a4000060803b0300b18c80181d358400480bfdc40040086a93300006c81c81a17ec00a4080095f00596c83280801aff027b0480c608001b1cd974080960801a23000ce48008daeb44004009ba09300000c80080813aed000c4480125d2ab0000a0800cf100b13c803208000df0800239027ef900060807115001d54803608004554041e0808408211930000c882aa0812d610009b4815c1a9ab40044080391d0030bc80de0800ad9003598800408004a314df00806c08000b503697880423d964400548062bc0008381f1c004614ffa002780801ec7021830809623be2c001c081195f0003fc80442d1c940066080013700dc78801c52818000b008108d90030e0800493c378006e380e54005aae1b5800ca047ff4001289f55000b40868ad70000a8817c,
  0x8003372aa0bc812008001fd017e2c80c20803c430283d881cc08000470800565036a21003e31d9bc00ae3666e8014a0800373006fd48006080e25b003a28801cc9ebb00038085ae2d000080800ccbb62801980803d6f0006e88174115fd0009a080022301fe5480e6080373f002870801008234710006908090080009d024e7080243dc9f8001e160a1c00660800137080021d043141004e0c0bac000e0802173002c78804004d0e800180805455019818806001c9680090093588000201f3cc009a0803ec500e7c083c00800f310c9240804a08028d503197c802803467400b6080061f309470802e0888bf500003c806208006f70047308006080adf5001384808208034a5000cc080084175f000e408037d5000e38803a54057c026695a3b8003c6a1b30005201b05400420313f8001e0803ec3003ffc80304f2924001802931c008007d654002808001070247d48032,
  0x8027af020cf4806e01c99000540a3eb8002201d7fc008c080ea19000d6c80061faec000160800be108ceec801408103e1001054800a08003a1019cf880b6080680300061c80480831735000134800408131dd001adc802408010f32f4f9c80ba08092c30029b883c008025cd0007f8843a080399b0265b480ee0801345207df88014081fd770000a080360800125080019104ef95002208001b10161d08050817f30000408171df0002b880420800151080077301041d000e4d0c18003c079790001005eef0001a08213cb0000d4800604c0900016096c84f00000c80060801c1317929880540802aeb0533d080561392040028080035b3aca94801808071c9004c8c803808071db00329c8078cc3ff4000c0383740018080358101811c8004080c5d7003294807a081faab00046080d0022e00005c03a3b8005e07656c003ccc13ec000808001c900aabc8010053b2c00de08001d300c8288044a9ee200052,
  0x811ce3001d888018080cc2300040880060801025007fbc805c081330f0005e480a206ac900006080305b0076fc807024d64400120800aed03cb40802c1524e800c605ffcc0030080050904496c80580800d0307e1a4805a0807f870001c8812c080b69f0057c08128080051b0e7f5080d80801afb009740828e0c35c49000004828e22f6180004080155f012780802008a6db7000040822e0812ed70010c4801608007d3026a188006d9cefc000c081d827000174801aba956000486720500034065e08000c08fc7000080800d4f054640808e10257c00240801591006dec801e080abc50001e0804e0800b2d3c8c34802c08008691fe074803c145b34001640069800cc0803e2f001290802a0806fa3000dd48404080dfc30002d4831808006f70130c4805e080181d001ed8801e08006a1017f4c8024087eefb00003c80300807393002b2c800e191a2800c4080032babace0804a01c3dc0046190980002a,
  0x8012cd0c95f4808408060370105e4800c0800c77905db4803caecad40060083f2f90000b4802c08092410002a4807808003a1129ac48010032c1c0018080016f043eb4803cc82704001a080014b045b78800404bcf00024080020908002650205f9004e089124002c08155dd00056c82bc08014b7059acc80c8080fe1d00366481360800185156cc080a208007bb071e8c80a40800115028fcc80520213900062afcf7c007008000670e946c8126080034703a92083142db498001608006fd03adc480060800d01003fc0800c765e28001a08116b900197c80060801999007d1880c408007e135232080140c00f8003c080057701d74080b85d5910002408002cf0438788032032834004608018ad003408812208017bf0faf6483341c7d0c00b6080016f01160080104eac20002403cc7800060801421011b5c804408007d307534c800a080d96f00027080c8082d7c70004a08078049f900024081a3f5000aa88010,
  0x80041b005d548024c7c4dc004a10bd8800fa080a3b700422482600801f4b0095b48196080042d00aab880a284365400322eb1c00018082920100025080125ef5d4003ca457ec002e04f1e80074083e3ef0002f080b89924c0007a080472300e3bc80827cb168020a08005e7005a0c80747dad6c002e0800125095250805608007cf0260fc804608000ad12e058804e080027700843c801a3c7dd800a09680280014977c8001020862dc002e08006ad16a9a081ce16f92c000e080569b000b0880360800f250088b480520800fbb10e9d8800207a7a400060618f80088080093501483880a81bec2800981c8da802d601e104007204f1f801860b4f34000a080b15b004ab8800608218dd00021c8002140b58000a5dca44006208026650de9e0805408046270012f8807e083162500006482dc0801ac908632c800c02ed5c004c,
  0x8059e30003c4809003484c0066082c999000118820203765c00ce0810d23002e18805a0803e0f02470c821a081a43d0002708176080019101123480960808bd90112e880c60807e430158ec8004080042d08ea0480260800bb7001b68801c082500019808054e90003f081080801b370051c08014080035f1b9f088052080486d02e13480608aff84000e0803e330023a880120813b1f002ccc80284a495400d2066000000201ba0400c60e6e3000e408047ed00f4888198080283f000c8882e6080519700c15c81163d4180000618562c00120802a550670d0802408007c9048d48800c0827fcd000190802225f3d400360807f310015c080367d38d4002a080010d03bb80801e080280d025674807e08022bd0142f8807853d79800d206d254005a080094304dd00823444bbd800e408017bf01017080480812a990000c0802c083f94100042880820829af5000c9c803e0805a01005bb8801e85b7cc0004,
  0x8e2894001ea36f38001208001c100dcbc805a080022db35320803c0445f8000e6a015c002a080043f0800565005d6900a808001eb023188802a0800ae700c7648028080064700635480860844023000158807c0d4c4000a8082101d000a50801808395a5000540804208001cf05ebb4800218f4d80046020f640012617bc8008a080d28b006b4c80e604aa6800180833480070081949f000768802408000530800125127051075608002a104a64c801a08002ef2950f0801208116ab00293c803003f82c006c08009fda2a664806608008a5001bf8800c684790004c09b08dd0000188138080013d4a4d6880260834be5000074800408028750082ec804808005770c69b480120355e0009809a94d1000010801e12752c004c0801c81003f848048081e87d00039c801408222c100022c801c0802eb10023dc80c008009e3051b3480020800f4f1643088006080366b0011bc803a13cb7800740803f7d00ae40808a080114500c64c8084,
  0xe2610002e05d594001e0e3fe8002a08000890800115047d9d00200859e9f00003480240ccfb9100000480340800c0b50f2bc803e08011c50300f880580371b8006610905c001a0823417000148809016ea4800ee0802027001374807a0801b4100657882ec78276001b804097003ba3b29ac002208002bd08593880420816c430021cc809e27362800280823de9000378801e080127d04adcc803e0942a0b00001080220802327008e8c8032080305508235880640800277529500800299c49c000408359cf00042c8008080010f392bfc80160800e3503cfa880180803d9d0003d8807808031090280f8800e4655740006a4a6d000400802ab900cc90807a08026830047bc808808000b54b96b481d60fab40009629a1e40252504b30039c6ca9180016081d633000384800808002650102748028080246b0011f480021a61e8001c0802f11003870804a25f96c00161e7230007e,
  0x80018d080061101449900fc080043f21b92081c00808ad1003ba0849407f148001c080c92f00054080200805c870002808034080092f001c38803ebb000c00760806917000b10804e10566c009608000a708001072134c9002c140770001c0801c3d00271880080801ca300813880121829740034024fcc002a0849ba70001988198128568001802407800080802cef002498800a18d6bc006e1c3f5800b4100013d018520801608007b500393c802c0801459021f4c8040080029300df74803e089b5510000208090296900002a08165b5000ab4803a31357801400b882801925c1d0401c04a44a4010a272b0000a608001af08004ff00b785005a084300018e08289af000d9c800405487c00261e18b0000a1f629c003c0860c4001e08005d51081c8802ab5565400320c1870003a044304005a01f6f8000c0848100032080563300c0ac801e,
  0xb965580046080090704272c84a4080049d276c6c804a1471600010048e40006e9df8dc004608002f500d548802a080094900f90c833609f275d000018815e3f34940022129c18003806cc8800400804b59016a288014343700002a0804799001144801612ac800002474224002208002090a4e38801e0804b0b018e1c806e01b1a0002a029d740084080d12d00076480120800b7b158ce08036080d45f0002cc81de5a51a800d80800dc7004c08816a0805fbd00184c82620b2890027e0805e8b01bf64800608c43a5000088803a08e4f13000054803008012b3409764805a03eee000200809725009860802808000890800607044a9100500a0c96f000010803408004c10069d8801408077e100eda08078033a1000360801afb0063f4801898fbcc010208662ff00005080401bb0d0000608053e9002a6c803608008cb001968800e0800335048154804c080085106bf7c8018090b101000024806e,
  0x8115b10002708024039af8005405be600008081b66d000250803002a2b0002205682c00b0531fc400a008004fd12dd4c806c0802db5001c148056080349d028c18800a37cb6c006c080327700057c800c08204370002c4803808001330187f482be62249800a8080001f080015bcb76b901200be228001008004a300301880442bc2a00288069d70024629cec4004e094ee530000288052084a323000144802a72dd100014083da8f00009880120805471001f64801c083f7c002a08030fb0033d88030083b04b00016880148c02d00048080028d1cb44080101330e000a25c565c002a08010fd150f7880120800067090aec811001de6400160801639000c7880120ab637300000c801e081e2d10006d88060080036d019f98802a861fb4000808005db02ad8480b8080020900b76c800608113dd001098800c989b80003213eafc001c0800e17155f4c8006080501b003f788008,
  0x1e5b2c0012082e5fd000108811c08005d1106b10815408008a50060d882220ffcfc00560a5a85b000008805e0800acf009c9c802406dfd4001458929400960803aa5001be0804c34a5f8000e084c3cd0000a480460815247000c60810aac7b64026a3ded5801c80817701000188801008015bb0fe6288044081aa370001c0802ebf7eac00080800a49001d3c808e152418009601fecc006249b338002e15e55c0018901b9c00300809fc1001d4c806e08000b3242980805274cb8c003ec89de0005e9218ac000206f22000580974d00066080028314373c807a080dac3001b50802808052a5000660807e0c84e4023606c2d800b2431b8c068603e7b8002e09102c00381c7594000408016e5002f4c80600a4552100000c800e093b08000c02a1c0001e080062383b4cc8066080048100b738802e08001190bb3bc8006,
  0x80f7bb00011c80de680858001c08002ef046680807e08004ff01599c80420803be1000f0081040800517007dc8803c1cfe8000466eee8403e003595c0136080030118ac38809808000e908006f101d2a90072081880b000b8c800a08013370070e080200803eb900a8208070093d8000020801b250012dc804001a10c008408000e9017cdc800801dddc0046080095f004cc8806eb18b4c0064080013d012ce4801e080a765000f4880201ae9d800ac4aeaa0009e08001f361b1248076c8b39802840803fcd000e3080c4080465d019ab8808c0802e2d0511f08040042330009e2adab4005a0801d2302a3a080b808000a3080033b06ec71006e2b4fec002e082f4cd000348806c0232e0005c0803e090070588262024b94000c080040f0bf7e4803c080112d02784c801404772c00840804b3b00235c802e0802a4f0067988020385b68002408000a3051d008060080944f007cc0802e080025100693c803c,
  0x2ad1e8037804c45800d41b721000c401eca8002c3cccd0005818e880003008005d100bd6080900800773060f0080440597380016083ff8b00048c8056080013705d3e0800408000a3161b688032080032b052244804c21f00c005c0819903001c7c81ba08784ff0000308096080078b00e154804a0828309000110810e080159b0130dc80060801d9f000cc8801214108c004e08017f30088b8809602bf84010608002c5019650813203585c01aa46a4180026032abc035208006a3004ed880388bef68000c080013d4290a0801810ceb0004e488084000a080018d159d808038080037302de90800c17d56800160a1756500000c802027497c003c080fbe90015c48012130270004e0a003c0076080071f456af8803808b52800280803ba50021188054124e00016a056fcc003c0babbc0054057424006a0d10880062,
  0x1b9264058807fe9c00660800b5d0067208020b87320002a031fcc0094073e3c00480abef400081a0a5c023208005bf98fd60803c0818ceb0011888024080023302efe08026be6184004003783c00260818905000898801208989e90000c4807002817c003e08003371b5ae8801c022290002608020c300593c801e080e6bd0074a880548dcce0000a08b28710000548014080010727682c800c0801da5000acc80720800301075958803c0ecad00598a56540003e5b42b400060800fbb000f0880f4080028d0a9c5080421410240036bc646000140801aad061fe88028035bc80012080002b0c2cf4803204a1a000e4a49078009608064c101f88c8226137be000840801e17006888803206ecbc000a1800005080009db78e21001808145150007b0804208000535abff4805c0803d1f0064f480840502fc0006038860002a02158c0052,
  0x8024bb09ba3c801e0801ad7005280808c0800f4d1fc2c880823cf8340104080023b015be484f80350bc001c038ff4000208029f300b410800c026a38002e8e7b14001808004cf7769dc801a0801d7d0a769880820ce07c00260810a71004be8842001a78800220800cb9018b04802c0af40c002808012b904755c804e0800305076d408018080079f00cc90802c0805c0b005df8802201eabc001208131ed000690806c08073ab0010c8800241a80c01fc08024190dc47c83f8039b4400300800d1306aec4802e029d90000e5cdd1c00120804451007a308022037a1c00500805e5700253c803a080001f2d98b880500800a1f5678f880340bd5d000a808057e500c420800808024dd025990801e776974002810665c00688c293400880802e7f003c3c80320800209057d008012080fb3f00055c80462630d00054080013707b9488042c9ee5c00240cb52c0030,
  0x2321e8001e0801f0d00e5ec81225b5338003c0824fcb0000a080727dd9ac0220be0134001e0800511007b00854c0805ebb0253f880260d691c001e6293e000060762f4002a080058111a08080ae5d6cdc004608000e30be6c8807e08025cf0231cc8036080cbc30053d080060800bc3097c5c801803090c00720801bd9000bd0805a080d7a700033c80360845bad000090800808699110000a0801216622c008e021de0006801aed000e408006bb2b8598819808002570dd2e880180804b0700f7488010080162500a0c8802a394c2c008c533d340258080061f00697c83a206da780172083269900066c800608010c9008058800c0b6ee000187e21900038085985b00028080308f04e00004020dd80114080ad5d0025b0805434b4c8003213f19c000a08007f741de1080240800ae54957f8801a080051515982c803a080166f006ba0800c4194780006,
  0xd98240036076590001e0e8f14002a0800329034f80802a81066c05e2089c58001a0b13ec0006235708000a080001d09bf6480261bc0280082080040f0469bc801417e18c002e08037a30141c080680807d77000a90807008323f90002d080d208029e3003ad480621691c8006408354af0004e0801407d7c8006608001990bef6480040803a1f004f8c808c2a01f40046084d87b0000c080083889f0001e34b88c007001dcc4006c08006650431dc83f2080867d004e5883fc048520008803abf000060800d132005a4801a0aad70000a0310ec000e07a5a00042082e1510009ec80340db12c00925613b0011e08041b7016254804e080009701b168800c08004cd00e3a0801a08000b3017d2c8048349dcc003c080457d001484800a0802ccf07239080aa5f6cb4006a8f5758001a080292100100c801e08001c10087088010,
  0x8001330268ec807208019b5046cb08030082bd290002d0843a080800b00485c8084080319f0010ac803a080a243003780800c02623800380800eef02ad2880160801a3500fedc8038080894d0016548024b8304c00360800cbb00ee8880240802e7f0728e0800403682800061a991c00f6033ae00002080fd6f0008bc800a05416800440810b5b0010408066088643d00001c81a4080975d00556c80520800313036f7882cc08001b188487083523636fc001808011d1001b5480140b9fa40012080031d07c9f0800c0800c6143b7b8800a062bbc00420814dcd0023a08032afd6ec006c10bafc002278e1600060080045d0793e0805a0711cc007a08025bd07406881c05f49a800360800c892868cc802608000350c5a80803008021a1000c2080660816b4100051480180801345001b8c802e08001af0800371019759006278571400660800623034738801806deb80024048bc0001c0556f80006,
  0x800b110068e081ec08004b100ba88801e959dc4001c0801e2508db7c80060800dd500fee8800c01cc5000200800e2f151ab0800671f4c4001608001c9172938801e0800a7f0048e480c80809fb3003034805e080366d038430800e0845fc001001eb640072080edd9001fb0800c0245b800a4080900d0010308030179930005808dae00050080226300370080f40853095000048809c08001f700f9608108080061f026df0806e6958c4005a0806791001b40815c08471610000388028048048004e02286c017a08000899aa4d88032080101f4ad5cc808208284d70000c0824e703a0c02220513e000dc08a90bd000018800e080baa30064ac80248d974c001e08001bb0556a880240a60400070080023b08003f100b3a100b008045f7000380803408006d3019668805a08766c30000b480024284e0000c6bb3a8007e0801b6509766c80460801b2f0111c080360c837c001208044bf029b50843e,
  0x83048d0001cc82f22c6b5002c6a18b0400b8081eeb10001d4804808072e300021c800802c5ac00160800139250008800e0686e40076180001d36ac208104080175d00b3f8802a98509c003c0802b8d00172c80cc0345f40106080290500313880720c804c001e0800883013fc880620800f3108453c801c033e6400a2282b5800bc5cd5f00054080010f080011500db0900420715fc00580817ff900048c8068080122b010d6c82103d7a34029208c4e53000060801a077edc014a0410d800763203dc000608fa60000208003d761871c802208b0d3500004880185da6c8002c168c7000240800a570026f8803497c020008c080004708153880360a9ad40094080298700a40480480800f1700453c81462c7ba80270080b93b002c1880360800cf1021c4480540c0a640016cfd6380042080160f002c4c801420b4e401e01752640156,
  0x800449009af8802c3bfb60002e44771400aa3af4f0003008005290050308012080473900035c800c3a634c008e08001bb02e9f8802405451000540800f310738d88092082d3cb00053c800a062430002a151b6c001e0800065080010115f6c1401e080585b008fc480080810b5500067c801811a64400408f529c00144ffb7c01622daf88004e08000ad08000b5ddb01d0046080931100087080da0801c33002d1c802e0802467000ae0833e0692b4036c080003d080011964b43d00280801df50b025c802a080041b00c138800208005d1004a0c812a08000ad016c50803009f330006c08009d902dc48802a0790a400e6080029545620880040506d00054080103d1acc58801e0c8a54000e08066c5004490803a0800c1100783c804e080353b004c20801a2084d4005a0801273014c988018994568004808002bd2c9228801c080385f021600806601be04013a0d3b4000f0150b600006,
  0x800fd3066334805a08062db0004c0801e0303dc0006080232f000bd880cc0565a000ac234c1800f033c5e801f8080ecb9001bd885d201cb640004075384001a080008903b3688006080a6d500341c80280c38340078080019901c3a4801e080131900483080680808dc5000200801c1c71a80008083fe6b000118801208034e100154c805208002f948c510806e080892300094c80700c23ac00620809f2f000f50803c0f5f78001c08006a305bec080684590d0006a2df0e4002a0342d8008412b0400038080b201005ad0808e293fc40072278370000626a0fc000808003cb005df480043000003804144c00802ce84007c08047b101cbe4807408004eb033d9c800c080312100188c800c08c0cc01440804111001afc830408068c501a25c841c03b13400160804541050bf8807808039b304f3c880360801421046c8c800c0807aa5002274800c02f31c002a,
  0x8242350000f880707336080006025f4400624e8948002a0806cfd00bdec8004080b105000324803c080036d03dcbc804e1b14e80096088f27900005480120d243800020800d8b0cdcdc8016080009708000c706d639005a042354001ab702500076150d2c001e080020b8c3f28802a080010f04a7cc801e027948000c17448000b4c8dbe800385e50c8001608043370053348036783c3000260807ced00074c80120803f37022a6080be140ba4008c930f1c00840800af1002b3c80e8c256ec001e0e5068007440e2f003de080dd5f000d84839a080009d02ffa0803004ac400036403e9c005408001cd080052f00a855001a0800a850848a8804c080003b0781e0801e16586400260800059069148803608049d303abdc801e01e8f00028080031d080047f0118e100ba0804135000d44801808068d70016a4802a082ca050000a88080c59488002e080015100aecc808c,
  0x59a22000d60810795004e548072c446100006080a3a5009cb4800208003d70ff28080160810f070000fc80482ee23400122380e0002408002770cf94880ba03ff3c0026080611301b2a8804608030d70099e4801e0455d001ce081037f001aac80120844bd500021080620801525005adc800408001cf014184809609f77d100001880140c911000060804a3900042480187ce004005808008510035c4814008018d70018a483dc098cc401220456c80174036160007e081d429000fa48070bdbdfc002c3a42dc002414f03c00220551a0004e08001b7251394802a0800c9d003e70803c124278001408820bd0001708150af717000d20a454c001808481210002fc800a065d1800240803d8501c980802a01c26c003e092c9c5000010809a080280d03c714800cc55bfc00180802dc504fbe4806004842c006802947c002ec332280638,
  0x80dd7d0005b080640804d2f00850880321914c401020800dff003c80806008000e90d60c0807008004cf6c06608036080982f000b34803c2e284c001a08002a52eea78801c025a70000e08951cb00001c803a08004ff002d00800c10d83800068782ec00a40bd1cc00660801a03002a68808808014e7185bc88660080bacb003eb880f80803b5900048880ac02ec50000608007c327d26c802a0801d41001950800801ab4000040800f0b07a838807e028fec008408017e90034bc805a08000e3966180805a02c84400440857b7b00010c80360801c4b006fc8801c276d200062b6e78c0010080ab0b0002c480260813823002b308070080055d007b30800e3c2dc4000609eba8000608016e10e30448034080089f00456c816a08003a1005fe0827c080f8cb00098883240800295050f6080101278c000cc0c8f58000807eb1800300800cb300fde8807c080007f0942c0802404de68002c,
  0xa19e801e65d36fc00e6080b387003880802408032350022888018080038b0083a8803c25abf0000a08569b700011480260800bb900175080283d9b60009206c9040192085e3c700002881da0325240088231fcc00840800283080060d00b9ad000208003370e11488082080af270005c480260800c6d00aec8805a5b8ea4002802559c00420800fbb002b5080d4081045d0002a880dc081f7d50002d080120802f4b00072c802a0824ab1000078808068802801ea2047bc00fe020e4800240800f5b048a008028492090000610544400bc494eb4003008082c700134c801c8a36cc006005f61c0026080472f000f6886b4252220004c080016100dde8800801bba8000605893c0010135b940036082b3070000608024148518000e0dc90c005e081aec9000540803e08003cb007844802817d4ec002408511bd00012c804e0800e950778b080b0,
  0x804121044610801809e280009007e8a00042061644000e0800083067240803c0a37f80006267134004e2484a0010202103401ce08066b9004a0080480802ddf000bb0800603c44c01363adb0800120800c91036b4c809c0802c0f008b14809208008dd11d48880d208075a10135c4806408049450175d4803c0800a6106cf84805a55f32000860597bc003c0591ec00049baccc004208000710392d0805a08018f5004644815e0804609001ca0807816c07001fe2b63f4004e630aa8002e08001d3007af4800680841000ae0800115080017b04a455004a0800a99002480800a03f7ec001e040710007a1dd43c00c60801877193010801c080121d0027d88212313bd400fa080005908000c519212100200eb220002e655854000e285718000a9bf634000c127ddc005a080d4dd00220880240800017b1cd80809626d93c031e,
  0x8dc4802c6080114707222c8118081fa3500021c80860800853006f108012080006d3493ac82880835ff300008c811808002ef14975480660803c5b000660800808040a3040e70803a2746bc001a08bd6800a835c968001008008ef04d26880500800e8f01b8f8800a02fc9400840801edd000b0480025958b800ca0807a7d00333c80e608003970268888046082df401d0080150b0a39ac818a08003f1070ba8809c03e0a000020801127000e24801c06671401aa08001af03d23080e00e2510003608002d746894c804c7102bc007e0800ae701be70806008001251a397080260827dbb00014c802416c774000a9ed34800123ed1ec004208181b1000540801e08001010322d4818608170350000a880567ee9cc007e1d3350001e0b64a400940fed84000e08010b136cd7082502b3d7001700803fdd00043080520800827085eb480140386cc002e0801e8f035ef8803c,
  0x34ea3c024a08002b3080035500de19000c1618e000260823c830004dc82080803bad02430c802a19aeb0001408006d3002a08801e080062f511594802808069b5004fec800eb2f96000420824877000c94806404a1b401220372d0012409163801c40800d81110200805808045ef03e1f080440882e8002a08013eb00202c800c080575f02f294802e080001d0800053c73801005a56ee24009e0800517443510800408060230014e88008399e78003a080d7450014ac805a11385001c413a768001e04dd8c026a08000e34f38f8810041a0180224054670000c36c868004c08003b32072408084080127d454d88801e08066610039b480422206680020be44e800cc0817879000160802e17a3cc000c084552d0000548066080016f08003370509a1006c030c480026035b9c009a080011b19303880123e9a9c008a08003771632308008069ac000240800191080023900afa90010,
  0x8005e7002c70807408149e10001288024cc524000160803b11000684804e080161b0263b880120a9e6c002a0806c0500078080502add200052080264b035ed4812211dd2800120800fef1bc40c8022450570003c0801e130018a88050080011b6bef5880420baacc00ee080003508000bf13af2900ae05688c0098081a02f0004fc8010070b84000c08056d500a25483c8080678501212480180800d4f04942c80540800095037414802a0805c09001928801c63f720007e086dddb000054817c0801b55088714800a08a22930000d880e00800ab55ccb88807e50618c001c0800b298a1cec80200afff4006008094e1010fcc80760806c8300be08815628143c002c0268fc011802e5e40092080164f062de0803c0d982800a0960e88002a277ac400960805111003e8880c808af8800d0cdf668000e0809d9f003af480580801e0700bb2c80020800f0b012ba880f408007ed030000813a,
  0x8003fd11f79c80488100fc0020bde48c002e08002bd9d242080680800ceb005590800605125c003a0800a931cb750803c952ed800a24b9eac000c0803c97001a4c80301f971c014470779c045212ecb0026e0801f0d01ee64800608023530056588020080628d02442880581a91d8002a09ef340026080bb6d001b68807c08554e1000240803248a9c4004e0827df9000140801605520c001e0866b8000c0803037000540801a76c5dc00361c1120001c046218004805bb18002c080d8ad000380803602e97c00ba08000e3030c208036032404000c083408b0007048012083c2ff000328801203d0040018aeccdc00cc08250d9000b148682c8a37802ae08008711dec3c8090034c7c001e1751f0001e07e62c003624ab28001008003711307e8802608001b708001bb01f49d001e0858c0d00010080580800b990ba0908030,
  0x803c53004ea8814013cf78001008006173bfe688018080006d066d38800c0806ac1000c90809e9fe4c4001c08011ab01cfd4800e089ea0000a08a474008a08f956b000018802a0c0edc0038327e540030080011b03f17c8040080044508006df0072fd0012202bf000305eb8d0000e08851d700004c805297b51000560ebc94000c27eaec00fa03e7a800120fd76400140800f430129bc80f40491f4006208006fb2b096080a8089690d00005084e60817d190000ac80060800805011d28801e08258a300010480b2853d5800360c9294001e08edd00060080189d009ed08042080091d003a4480682b5e74016e0800ed10266808042083a4c500008c8022085aa330000d8804e1664ac000608995ef000030800608003299d7604806e02ab080076208c8c00f82b4774000c08351c000a08fe2fd00006080301ce6c00044093bc80016,
  0x17680c0010080b5a300537c803e08031210023508030081f9210001d08064080599901582880d20800355078c9c80780801af3000f2480320822e5b000970810e07b35c011a22de4000720800df3048e0c81180eb14c0128080031d007e2c8226181d7000444307c8006a42c474000e0805411003b988052029b44001208002090203d0805615126400a60fe178014c0801b2302fa4080fc03fb6800a00b5848001218aa040092024ac000f408001512d3be881b808002cf00bf7880100800b1b0197e8800ecb6834004c2d0864001e084c165000048803e080012501c69c8120082a5770000ac830608000c108001bb01e11100160664440080c54674001c185b14009066dd64004a622e280028608298017c08000b508000ef1601b101860801b730054dc802237bba0003214f0e4001c32e4ac00300805b1f00051c80602b784400c6,
  0x80111550b4248028430fd400360894f000060801a8702274c8042080416503402080120801ad7112fa480980cee9c008204987801aa080cb0500182482ba06b740000608006d302279c80a60800cbb006c48800e080020900d414809c064c1c00b2080f2db0002708128126460006408082610037088018457308000cca08f0007a0803fe902d9448016080021d0cea30801808003d700f900802c26c188009c0f8090000c01a248002a0800e710027dc803a0807a1b0013b0801408005ab01920880520800b3f00252c802a08005db012870837a3eaa7c020808001c12f829c801a0800373b87ba880d29a2f0401120801b3b0776708090080b345002e50802008094690115d08004081d9b70004f8800801fe88002408032f905495080160800455121ac4805a05feb00078100000d5dfa2080b4080336b04c60880140a1630001808003df016420801208003f553211481841def5c00d4,
  0xcd3f0006a04f524005a080a279002b98805c09d1ee100001080340807a59005bf880540800bc3003120805008000a308001b10dd481011e080015d01ce3c802c0809085004834801608004eb08b740803e10718c00120828ccf000e6080fc08008f50029a882284d51d801b4042f90016a073054008e08049df00828080360802fab000c84802008021490c10fc8016080008906b2c8805a0800409cc2a84803803c8a40112152760010213194c00122ba71800560800233007334801c0800de70f7554827c04476c000c080e053001464802c0801069003f7c8018090520300001c802a080a49b000578803405df00002608020630ad96c812c0800dab00bb6c80c6080040900cc508150300d300102a164d4008a080d8f5003688800a048e7c006c07ce6c00682335940154b8bccc0104022c9c00d00800815002454805a262578001813147800a493b920005a,
  0x2c2f8004e4398e4003008018d1000e4c80029735f8000a9b9c94000c0800035d6e1d4801809876f700000c80563b7bf0006ad37bec002a080023908008830070690020080aed10014d8806a107b74003e0810bf5000d88806c080004f1500408016080036d075fb4802a0800c25002f4080ce08000ef017e1c80040c615c007e0800f29005be082f00f73c0003c0746380034778aa0007e07623c00120a9a40001e0e954400ec06224c00f008008ef001dbc82220800241080028102b7c902882e6b3800220801655000f9c804408015910067ac801c1398fc002a080015d2c8260801208000ad0800595018c0d000c08a6ab100003c802c1a876c000a158ec8001e19128c00b4075264006c08004550065ac806608000a308000b3030991001407ac1800040800b5d0b0e80802408293bd0005e880ae75de6c00ea0800557002d1880c61785cc005009d5440036,
  0x26b140012080017f08002cf00a0f90008874768003a0599dc007201a850003e0802fc300a054804e0a91d800280365b8009805db1800824df2bc001e08008ad181ae88018a03248002c080d537000c50801c0812e87000618803097f90800180806b270005b8806e8d1bf4004cb7cc84003c081190b0000fc800c0803f3b01c76480540eaaa4024e100007f59c6c0800409468f7000018800c080ea5f003de0802a093c69700000c802a0810b610001c880420800a9f0c579c80d436dcf401d2cdfb48002c080f2930001f0801c0e9e08003e062a440060088e08d00007c8072084116b00029880820800a31001d04809808004c703101c801008145c900288c84e208003710123e08018d3237000a6080335f020814800e0801faf02bca880040483c00048033bd000867d0d140028080869900042c80d8d900bc00a20800095096ea0803c285e580048,
  0x3903c00442330540012058ef8046e1354e4003008163db0000a480340804ccd002604801e18a398009c080221b032550801811ebc00042080025900a35c80022108a800661b9d0c003a0555480042052644001e0800409080059900472900a4080130d005ef0801208018c7014cbc80d00818c9700027c80aa0ac7ebf000008805e45e25c0014054e3c002e08006491a02088020080352d04fe98804627f54c00d208007cf052a58800c080c1490001b0801e080163d017d9c80d20800be1035910803808012fd00d04081060246e4005a08001f70f4b00816808002410121b0804a0802ff90898e4819e080026585892080480800089b42030801c080db2500640880680dc9a8010c080035f00a23080e60834b13000104854637fc58000c032bc0002411ef880016080011b010374804e080124706ef70803c023ad80018080025700dc38803c08022750143d080260802969031f9c8004,
  0x800dab06eb4480323da698002a08002932a9eb480ee0804729005c88806e100004342f58c8022024048003005ae8800126965640018238a04002a6369f0001e01ade4001e0801d89008928802c08000112f3380803c0827b8f000e68804c083701b000330803008005b300a770805608f63c005a09b21000400800dd50048f080840810d8100148882d6380d24050a12ef5800140804c3300064080360283f400240a12c51000014813e080079d005510802201e72c000c0757140032876a70001c3b1768006064c908003208389d500014c801802039c000a5d7e30000208074e70034f48018104fd4002e080007f027a20808a1c0194001a08023bf002258800c08009eb0ad84080300802a6b007ba0801e0327a400340800a3d00236480362dcc90008001e2b00078c2b8e000161381ec006e05ba080352,
  0x9adc4000e080586d0003b080a2cf1fac008eb4df50001208000c102063480720801bbf00cb88807804e97806326d04840052080398300abf080260c259c000a082521d0011d080e40800071080028306a8a9003c0909f0000e05e23400123971f000300802a0107a2f0805a08025cd0041e4801001a8a400301cdd3c0020080029504988c807611a7500098325220001e080bacb002c8c807e185e4800ee0f105c002408029d506105c8036135888002c138ec0001e033244001e081165d000908804c08000fb080011b00ea91004a0802e6f042cec808a0804c1b00cd2880160761dc001a08022a301f228805e080032b417f8480483f33b40018bfc25c002c08329570000c480d01d577c00b6771aa8001603963c035005532402a61152b00192a32bd400a60800a3103eac08020bb3280000c035e28002e,
  0xec3040048080006505856c804e08008ad014790842008003ad007d70819a0804e9b0278fc802a080026505214880ae08024f500191c8040021024001a4bccf8000a080283100a7048038080020900e52480520814500098083b59300016080c40d18f8002c0800607351280817206996c00260800f59005390801e08000a702f714806a080f0770014408090080017f0095a0800c080148d005ef8809ead9e34001201f388000a080102103294c80aa1aaa4000340837f930000a88152080016154f8bc85e642a3380026080774b002e94805a080021d00b468801e0e15bc0022080107300ea18803008084e3002c8880202b0d080076080169f0bd54c800e081d7a10005c080061f5554001e85f1d800d00803469043608803208009598813cc806a0800d2b03396080bc0388b800700342a8001a02bf34005ebafeb800381bc8f800280800755426468801408013df00a0f08022,
  0x8f3c8b00001080421e21ac0036080064103152080220800745700adc80ea0842ff70001f8809c2cc49002cc024c5800760802ec3008de4815226040800f408001bb080030100dbc1005a418e240030080006d0fb76c809e0800137040010801c081215d0005b8808c63d8e0000608002ab00abbc800608021c7004df880280800c6d0d225880488119f8008c080089f1325f080420800f31003f1c8028086c1cd00017480b00814c650001b4800453186400a40800a3d00aa9c80b20800d4f474ac881440e3d6000680d0c10023408004c102cdb880a8080009708005770200f90030cd49180034080006708000fb0973b1000c1894c8006e1ca64400c414bb8402e4536fb4000408494a1000054802a080406d03f3f080141ef4480006080074b0024f48016056c10000810d9c0002a0886f2d00001c80280e0094002a3c889800061f6cec0014062714003ca8df040070,
  0x7a2c40000a5f076c004e65e350006608000170cd71c803608003290800463006bb90012080035500ef7c80a208001d308002ab06c091000608008690fede4801408000ef034c4c80165f775000a25a4584005a1292e8003c39612000120bb3740002bc0468002880200800260d3b34013c108f6c000c03906c000e080025f016e70809c0809995002288807c06ed0000500800a6105bc60803cd29a48006c1036700396081735f00017c81920800bdd11434081680807895001990812ccfe0f8002a09ee7c0088080033506af2c8012080d5df0002708048080003b08003e51a2981002a9de7ec003c080214f00159c801e045618005a0800f47009fe48098080634100784c80042b8ec4001808ed0400269802100022066f24000608111fb00294080a80801df5000ed08006083c8050001448042646860001e12a7dc00360816127000df88014,
  0x800ed5010df0800a0801b4112ec34800e041260002e021dbc0044080c9af000224800c0c7ae40010081ff8d0000b4800c080c8950002c48006080005912b520804a76bcec001c0801f4b0016bc80b41ff6bc00e60801d8901aae08456080019901f57c80640802b97039fe4801277f778004271c3c4001a0800359035750803a0802d8901d73c801a1024d801d408003971fd980802808031990707d0803e082d22f00023c80300832e310000f4808a0801f7b0008c0810c08000d321dd58800c1d2590000e27bbfc0004081ef290004a48036080032b17ad808012080fac001208013870539e8801e30efac001e0dadc0002a55e54c00202c76ac0016080099b048f0080542fe2780014487f700016020274005a0805803000a5080b408001b112d158800c232a70000c1de7e8008008013ff35339884a20806209005b4481f40805e9f0002a4802a159758003c,
  0x80007f14fa10802e08192010002ac8074218374004e08469a9000070808802c520000e084caa500019c80180235e400ac08046d3012bac80260eb490001cb87bf8008406483000022772ec0006080038b029ae0809a033eac0054080f689003a748066080060d467d7882a222259c02d009719c024a052bc00050a029e000300804e3d0005c0804008001cd23ebc08030b98020004801cd70005008000c508002650c87710046080543702213480f008173f300015c800604153800485a56b80002080458f0335bc8082084ce4d000360803e080429100059c8010d76d24000c3a3b3c00269f0920005a1788c40070b9fe2c00aa080016103134881a208002b3045bdc817a0fb7000110082f9ed0000a080ee0800a9341145c8098080062f003a0c810808002d718e8ac83a8080eb07002fe4800429dc84001e08001c90378f080420801337003624800e,
  0x80667d0015fc8042080801d000e4081b86366d0002e234804003c081ee1d00017480720802ce10042a8800e0804ac50003f4802a08042dd01bb08807608249430002dc802408003cb07a22c804a619160028004fc2000d2080a0c9000c3c803c0405e4005c0809e8f000404801e0800175019e70804c080160f02f5088018269298000e081110b000214805e2007f000ba5079fc00020802e19001a68804e0874a5f000034815a0801cc9000d0880ce081e3b500076c800a2dd36800e69503bc00cc080077300cf748036080749b00323880c446c56001826b19bc004608020270e8e90806e7b42ec039c0800d8102f6b48040080689f000dec8020080060700b0a4801c08012970350dc801484634c0024080654b00b7a4800402442c0060077a0c00364052a00018080330702727080200801f1b10ddb080461401b4001a4e4f300094080a28b00097882ac08003d741bbf080b0,
  0x821e590003d080d00800c5b01d790800204b124005a069158007e17b9f4007e1534600028080149902487080c60803aa9015dbc801408006830059fc831201a7c8004c071220000608a96c001202457000560f7dfc009a305c70005c02e4c8006621793402fa08003e500dfa880b221c59400560212a8001e02227400160800209192c60807a2080c400b20812667000168803c196b3000300801f970eca30802c08013c300c458800642533c000608011c301118080c40803cf1012b88800c0800cb502c220824ecdaa4c001008008230056ac80b00335ec004e0879f03000098812a08997c001208000b308002a1032f11003e162754001c080069d01d54480420803d330131888008396f28007e082a7430000ac81ce0cd0f0004e69fd1c0372ab2ed0004608000590800463037c4500680889dbb00005c800acc3060004e,
  0x6f8bc002402aefc002a4ab78000541cf4c800108b4a48000808004bd004dc8800601c09c00049d046400423d3050004e0800c400ba08013672a2a00802c025e8800461a867401740223d40222049e30006c080038f004ae8801aa21814004607e048002608155f300151c801202b4a8005a0981c31000014805a0800107080013d114681012402bd88006e29a994017a05eee8010847f558004e0800bc333a7ec806a0cc828001e01f50c01d0085ca2900004c801c3da694004808081b30006b480020801f9900ecc080540809cd7000218826e058854004e0800233009c6080500804c0d042e8080ac0241f800c2080e3830003f48118082f43d00023480080fac0c0064337d1c0048082cad7000114828e085f8b7000030801e01ca64002a080014b1753e0803c06ea78003230ea1c002a,
  0x834dcb0001a8814a08003df0c6adc8006bb13c80046080004f08001010eab1d000c02c0c400505da7b4001c2f67fc001408054130010248070080037702100c8086083541f00035880240999d00046035b7400da252c100018499b8000640877c80002080078d179aa4800685b8f80016080e311002664802a080007108000c714c83900300802501000d3885e8085de4500004881640b2390005808198650001808212080073745cb2c8004055b6c005a080567100a1a08014080c1450001d8808203a644000819ee8400183e897c000408038470099e4800208001f71a26888016070704001208020e70009d880440800eed0063d0810808009e3019840801203d7d400469c1710002008000590fecf080a20bf7a7100000480a008005b3009924814ace2428006808092210001d884d208019ed001d048384081933f000b9480020803d3f00ae288024080292300b81080040800c910080888026,
  0x8003a100d65c80ce080c9df009a78805208004c107b3548018029a6c0012081ba250001b08078ae4380002a082fb1f00006c80e008020a10d3c7c80160e4fc0044c082f8a9000118803a083e5130003cc801e37bbe8005602aed4004208003290b8538806c080152b015470800408086ef000f4880623645ac000408011f5221dcc8018362cc40018608e2c009808ac69900002c801c0a3014001e0801c090014b88138080006b0ac60880120800b99005394804e22a538001809af53f000018809c08000a717778080d249f2b400ae06d08000920803ee105c7c480340800e9514f7fc80068b74180006083c0b500006c800e06014000526d275c000c08001391b4e0c80441681f4000c08ab2c008212b16000ba0805ca7000534803605d180002408005090c8c288018334788004e0800f47005a3c8084080093500e67c84521cb640015a08063430013148152,
  0x11f1280006058b1c003008216af0000ec800a080026b006468800c0b04c0001a08002a1053aac80400800a810018b480ce0800dab00c71080042576b80030080201100541880060691d400980800e7d07907c80122364b80034256d400110095030d0000208226080006b0b637c821e3a355800461838f4005a0802597009408805a184f74001e08013af00d7b881221eb32c0096080894d0053188006d80194003a55ae68003c15ff00001401a858000a080085d03846c800208001bb026d40805208003e500540c810a48ad4800240fbec000401206c0000c080094f020aa8813a083c64900057480b8096b2dd00000c826c08000a7080037109d78501a403696400840802da900058c801e08005150210208030d1c98000660800b23020fbc807608001a506db488024260580001a0805dd3008b9c805808685c0050080206316172c80221d69b8005a,
  0x80090703afbc804e08000c50800133018511000c08008a5048ca88152080148d039d6480640805cd700083480b60e914000100800dd500cae0806008004d50070e080a4280828001008027b3002b68802c080094f0493a080180800337006670803a074f7c00449084d40016089fa69000078807a080089f100b5c800a0800ad90a5cc0805c09c9e800b4b4c560008a080285d0005cc80dc311bbc05120803b9f001a908040082d2a700015080180806b11000480807e0b2ac4010a080264b01dbf0801208021e9006d7c804c03d7f4008c08005cf78ae94807601fb9000da1d1d840090080bfd500145480223a741800320804c010007848022072db0006c080024b068ad880da080645d00cd1c80040800a49018b7c807e0800a390151e08002020774001c3690b4001e7bff78002008378830002f8813e1b3394047e654750003602d774001a08097cd000a708028085a4001f4,
  0x85f1f800780800fad0bea08837c09460e700003080240804771027858800c109d10001e08004b12a7494800c08001330194f4801836eacc000237e7b800480d89b8003c02662000f60802ba30096d48046d2073803800801475004a988144156be000480800de5008cf0804808016b50b3c00804c73c998000c0804789018e708014064438000a08000ad1b4f2c804e080055d39b9e8801a0a9904003a0588f000b008003adb76b90802816566000200f9920007c080290300088880120801d9f13c50c804e080009d080013d0206e9005408001f7080024100be8100300322e00042080092301df6480fc14beb400180801acf00240c8012495c900006083ed0100051c80a202df00001e034a94000e2d2c7800280801d69003a6880ea082aa15000cfc803c0bb614000e98095002f88580000332130d44009608045af00aff0802808024cd006360802a,
  0x8d4137000084801e152fd000740542180076080036d004ddc803c0803235035e14807e0800b65837ca8803008032150006d880067283c4001a0804adb001678808806cc78009007fba8012208005c9011bc4801208176a70002508082062acc000608031b1000840802c08098cf00be18804208890c00be0d8f780344080204d0772a080220805cbf000cb4800c04590c000e08649b1000128803a0807cc01680800b510060e481280807901000d6c8072080d259004990803c08043270185a88120080067f0d51d881c609ef64003c167c4c001a0800eef00cd00804008009d9079f8080a408011ef005458802e080c49900036c80084bdcf4002808043f10218c480020a1738007c08000df027a80802a01fa0400020800823016fb88102a2d21c00d6b7ceb801b80aa447b00000880d2180000db1032c80880802fa500657c801e226a2800a405d01000400a0ad0002c,
  0x8000e508001cf1047cd000208000c71e2120804608013ed34434c800e0857f05000038800422305000180801867218d0080440471f800f4080094f066b10807e08691610000b48008049e1400060abcc8009c0806d61000640805a2e502c00a208004b10257a8802e03684c00483a965c00bc40f75c000c0911540064080016f00c7748086083745d00008880d60800b579c8c4c817c2c986c00180803bff00354485e8080240500705480060801349002828801621d974001a08002bd0800371019fa9001e05eabc001017d084001e7db170009c08006d921df688084080033b5c3490802a08086d70040448032080bb27000218804e224e0c00060db6b0002e080585d008e2c803001f3440026080033d398398801c0802335008130800c080004908000a76b4109005a0804ecd00567c80c8043c4c01e4081b6190000fc81802d7dc40018080279b00105c8024038ba4001e1661280006,
  0x162ce400380800059080009709301d000402997c00320800dcd0075a0804c080112d05e038808c0801f4b0007d080400802fb300903081401426f000c408fef800320824b8d00035c817a080af2b0023b081ae0800d8701f8fc8122080030500991084080301600034080283f023718801a08000ef017c84800a08024670034b0803c08031c300088880360697740006080008908001c908b801003e080008308001010304950048080107b02b89480281159bc0024026b5c00320848f5900005880b8467118012802516800160811bc3000e4c809008083210015fc805608007273302c0800a3d944c000e0800a21823fd0804ecd5c7c005808075d10013ec801e08029110029b880a205061c022831d5ec05a00891c430000248030080380b0007a480205a892400a6080919d0092b880140800bb70028a080180b44d0001c5375e80008c7b0c8006c08013d90388308048bcdf4000ae04e53c0040,
  0x5e8d3c000c527534000c081888d0023bc8082080035b00b670804245045c005c8d8c5c001e083844f0004e8805a08021e500802480ac08036530128348044031604023269102004e008002690b6be08050080016f0fd180800c080549d013a18800612a174002814bdc400500e12e4004e18adb0001601fe3c005a0800e0912cff0801208098090001ec808408001910160448044049abc001e080016121560080100801c8d00a92080065f7d14000208048b900349080120805f5d00321480400804f250056ac804208010b101231880c20647840010080fa1300012c81fe10000e50204188080080c15b0003b880541ba420053808001f314d2d08036166d4c004463487c001808012b9000f1c800608021fb040240806408006230028c880660800455008d3c80120828015000348800c368d900020080009d116d70805e105c54002049c3fc00181e560c0064,
  0xc47c4400460800c1100262880060807dbd004d04801e22035000080e0780002a0802e9703412480120802507000d7880163761c4000608020c3029e5081d608028bb024b6c80540801aad0027f4808a1695080034126c00000e08025cf001654806408001c9031dac8068425984007808007b55bc4fc808208bb18000808163f10002f8800c5e0090003c25a6c8000a08064210242f4803034065c00180801c99010d94803008016090069cc8192080085100a950865a57acec006e0800329c52600801208eec400282e3af400320800af3004b38802e080319f0010bc809608003d106e220801e3a31f400aa080139d021470811e0800101c211a480080800c830029748022080069d085c80802001f34000300800fb300632080660800a7b0ca0dc80c4062fac00125856a8002c080cfb3001c10801c080080501beb8800c0807a7d002c408020080002f098780803604589c0048,
  0x806dcf000348803e04b6ac0046035d30002611d26c002808001e700fe4c802c080abf1002b3c807208000a780f2a8801643434c001e0800aab3efc1080ae0803cc700048c8326080098f1b7c18835408013453f74c0802808004b16108908020114bf000060806ebf0091dc8040047c1c00682c8574000406483c003c08048ef01149c803c020394000c080179b095f348050084b9110000f4801e084f375000268802e0801d87173c348018080095f36f3b480f008598c30000e48012081ea9d00013880200853dc100017882262e8e7c00140a1764001208000f115f1008058080631d000690802a08024df08c16c8042951fd800540801f0f0098108050080bf0001c4041d80102080fa51000684801e0803841009cd880fe1adaf4002808003d101b8ac805a816a08023c0807721003bc0825229f854012c0888f0100003480520800065080025110de21003608006fb305a24801e0800241131b08804a,
  0x8004a9dab4b8810a0800f4f007f0c805e0800067119b98800e0800b1b07624c80700807d1b0003cc804e049aa0001a09370c005219e858002608122d5000304802e0800607002520805408003710a357880d8c09af8001e0802ba30008c4815208000530834e8820408009d90bed60833aa05984010a6238d800300bd868007210429c0064080a2130002f4806e16ab90002415ec68002e080753d00123c8012420ee8001403a2400030080013d01cca0801c080089f002688800c080b31100b8b0801e1f2444012c0800049765d2c80a40801db700220480b208008dd01fe308278c6bc200010080044322c2c080620800251044374802a23a0c8018401b72001d00cbc80001607929c0042080060d6ae870802c080434f004f4880300a3a1802fa19069c001008007b50fd3a4802a092035b0000308014502798001e08c3b40016084e91f0000608024,
  0x80094d003d1480120805afd000e70803c08037490014888038087bbd50000b880240800b2d84ad2080044c6218002c037540001c08004b11169588096080385f004344800c0ab4ec900000c80141744fc01200c82940016486510000c081abe50009a8812c0801a210089408038082e3490009b080f0bc51b0008e08007c900414c80209a524400100800089020634805a1000013080002912ad4100e003e000001008002ab0754e0801e02efa4001e0214080032080013708003470139ad00040828e11000abc804e10ec6000fc08000b502f17881146ff5400020080154307ba0080240802b270068788078080021d006a58806007c3180010085ee5b00016884f8080332b00a69881ac0740e0000c080016f08002ab010989004e085e74b000064802a0800ae51a0858800a043c2c00140939dab00002c802e08038c9001b0080e0557240008827e550002c080003d15a448804c3d104000382191300004,
  0xbc89000222902a4000808002e7093efc807608058df02de1080180a1ac0006c080135d0570d882ba08776c500006481e0080006b0a6c3480fc3f5a74003a9230880002859084001008192290005c4803e15add800040356a0015008003970cfa80805c09c529f000008800ac0417c001401bf64002404d5fc0028080266f0020f4802c081df400a208002f508004a900504900d0052a88020a082bb6b000084801a080014b074590800c08103f9001f2880100800b6f002fe8800c08001af080026b0686a1004a0803c1f0007f480100818707000384805c080249b0f42648028080b31d00b8d4804e080059f003318805c07541000300801039001130838e0804ac300567c8054097731900000c800608032ad0410a080140800dc90145788048028d1800305c02d800906603e800aeb522ec049208007ed03c32880fc080127d015770800c10c3780010080032909fd68802a8730fc0018,
  0x1b93c0042071b68017c080079f11ab5080220802807000d148068080568f00dc8481f6080044f18cb7082ae26d98c0246080a2d10007d8801029bfc8003c0801237000ed08002080e77f002864802a0f2df80012b658dc003c27379c001cd73a54002a027e70005440fdb8001403f50000763b2794002a080226305a0c0802608036ad00587c80c408346eb000054802008028490a00b4801604c980010a7eb6a400720fe4f800e25494ec0330080017500a674806208003358523a0805a9de01c0232bf72b8024c0242d000142508e800c404ee400020080cce9000a008012080023304285480180800fbb3b3f8c801c3ad8ec000808028df008114805e180000d080003b3b230900023eb11400e208028ed0405608026080009708002ab0f181d400c0801da7007b3480360bc470006408082f100040881aa08031f7000924806217baf000c0,
  0x8000bf080024b10b761049ec85eac013208006a300b38080400800bfb105f0080121210ec00180800b9306558c8018080062b8a37bc802008057d1000424800408f27b3000054807e0800581021048802a080015d080035904ca3502ea080bd1d0007f0808e080003508001996d3ecd004a3dce2000046e7678005608061ff00037c80280850beb000054803c40c9ec00320708800012080a00d00804480240804be30004948010080f8f900093c808009c86ef00001c80d0080792501377c8002082ef33000070801208082f90002e4802832024400a21517e8005c080078b003920803617689c016c02787c01d6080021d00adf082ce9026940144038ebc002408022e5004074802a04bf9001fa080275f003f7480488b9e1c00040801e0b00125480a40809d5b006e5c8054080189b11c92c808408001df0771d4801c080015b08002a103471d002608068870005c8800a08005ab4f8ef48008b73e0c006a77769000500352d00022,
  0x80017b01e82880080f7648003c8bc400003008003131cee20800a0800c8900221482660f0ec0031608012af0022a4802a080060d0068408018083befd000090800e6c6544002499aef4008208001b703c3d880360806221000e348038080952d00a0cc800c02a9f40004080571300609c802c22df2c003c08017f505fb4c8066080177b011e90807602fc040036957df80044a681f000ac0912621000018805c083aa2d0000e081cc6a297802a840d728002e0c9054003e13bce000820802c7702cc348024225f5400200808837010e8c807209581310000108024080021d08002b305282900cac00924000808000f1dbd5448066359a8801fe027e74001608b6a0700009080602339d000080f544000dc080457f00220880180800565c78e58804e08010a3000f3c808404308c0104080015b085d84803009e674000410146c004a080b573000e908048,
  0x806ac1012c40801c08004250291a880841dbe00002a080024101ef848078080046901d304801a02f468026abe002400f608004cd006688805a08001bb024f1480d8027c2c02160800dbd05240880b808001eb0800251042fa9002a082ee710001a4804808165b900243c800c08000a7080010d0495b5001201b0180008080a0bd001c48801c081ff1b0011a0805a0803b5f00042c809c5b3974002402b5fc002a080092500fb58802a0817113000d74800e08015cd00a448807072e868001e0740040048a570a4004208007573326288002081a5c30004c4801848bc24033a1a8a100158080042522f8a080420eceb40028083d3670001a4801eb25cf0005c0806a8d000218801089fb08000208082450003d4809a0802a6b0c87c0805a022cec0008080330700067480acd642bc00c2081b57d0009208174c74b880112080148d009b7c806861fa5c000a3fc030002008008f59528b08034,
  0x800f310015e0812a08018ad0081e4814c080024b0736cc8096080285b008908806c0fbc30010656ab1c000e0464f8001e0802e85000d24800a0823a0d000dc88030080189d003e8880e6622b740016026b20001a08032b7000d348022d57cc800140802d71000f4080120824f7f00028c80ee080002f069b40801808d0cb5000030801e03f1bc0026080296900081881962a08340390336bac02c408faddd000024802408007f7004944801e36ff90002608036d100168480160801a030053888014075f700012028f1c004208003553d10d8801e12d36c0088aeea3c011606ffb0000c0805e7500a478809002874800040800dfd1435b0804e67b204000e0861a41000068804008136f9001008800e08ac645000034803c6b11fc000a08026150191d080260ef18c008a412190000c0801a6b004178804808a409f0000388070080008b080015d06f709026608008cb001f6c80ae,
  0x2e4cc004c02178c0014078a640052080015b468c308014ccaa1800244000002784e04c07206062c0010b170a4003808196bb0003648006080166d000c8080300800821004b2080de0818587001c3480d609a18800380800269027b78800c54c9d000300832575000190801e02704c0004080af7500122480a8080166904268480bc0804bdd00b46482bc0800107080031d077845000c08000bf012b94808a1f4460000e080da7b0013dc800605322803907d4698036cadf60000900800fe9014b608006083134b0000bc8010086265d00008480060820513000438803608084f1002dfc800e08004c7017560802808006fdcf80d08018080045d006c6080080329b0003456ef68002a08000970376ec801e84efe800243ca41000200862a0100007080ba0802e7900074c801608009ad008f70800208008f50023fc809c044864004601be28002a080040f0d749c826a08006ad08cb8082f0,
  0x80122905535c8048080b45b0001d480500801b5500bddc80161d4588001408018ad037c008024080730d0003e8802208018130049ec804a182f20006a04cfd4004a080151f008ed8801074248800905eb948008623708c0118080015101766482ea08087dd000e7881c2060a34000608057ef0136a8802408004630165d0803c0814225002d28801e08013f9047fcc800407a2bc001e0800f4d001d2880360946ebd00000c802c0bee21900000482080804bad00042c80ec08612cd0000448028080109100141c8054080b0cf003f9c800c080112d1e5a548006723210004a080011b0108dc807e0802f75089300801e0842efb000064801208064930026e080280800a21007770804806edc0006e080001f08000c54382e5006c2db4ac0082704da801ce08000e50b9e74816808003f10ecf0480321d0fd8000a7a871c001e0b2bd8006e08005cf66ef2c82c80d94c40038080b0510002a48066083aa510001408036,
  0x809f8f004b508072080ecad00605c800a0d0ff800260801bc50013dc800a080274d005148805c080aa4d001ee0801008016e10e04c0804a079a5c00420601a8008e08038c50066b48152080080518995880c00808771001c188760416298001e0802bcd0086c4805a0804aef0014288018021978004408bf8c7000080802a6f03f40028026c1c000e35bac0001010000355941e0801a0a319c001e08047bf02c0b08030083abbb000710801807a56000880809665007b9080481000011942000803008272a7000f6080143d8818000a081dbbd0003cc8050080361100177480280800b9305199c801e08013af098178804869e088002a1ebf4c004e080049d005b68802a080052f1cb48c804e0820659001338817a08006cd0432fc819408002f5074aac807622074000d40c144800240800e9b00abb08042022454031093f2dc00c008242350006cc81c40809b770004e4800c080028703423480c4,
  0x8006a10c188080fc022688009a08001b7a97ae48032090211b000010810608016d3000f3c826c08001c900b20c8252064328006c04e91001000425700042c7182c0038080087100d0fc8082080052f0066a88012080b52d006c6c801802bd6400020221c0000647d9d4010c2a26c400140811435000f74801605b248000c0f8310004e080051715c71480500303a4001e05bb58004008133d30010c8800611d3fc007808009fd457cd48014080018d055604806416f4f4000e082204b0000b080100803635002490802608018df00281c801e0801c3d029e488108080044f0155f88012a2952c00460be938012008011830061c8802c080052915565084840800a8b0951d880a201e8ac00cc08001b101116c8068080246702933c808e80dea0003cb00ec8001808051470006d88060083ca1f00016880500801a4d03e008808209bd0c000e1f26280024,
  0x800f250063b0802a28a6e400125b77c800040800191080042500d5f100380800043080011506b301002206a1f4003601a190002a054114002a080e915004278804211b11c025a080011b23a410843808000d3060e00803676d5e4000a080001708001fd1b0d8100327b8594005e08000b508e3e0800c0db0d800440801591001c40802a4b26fc0004080004f08001e702fcdd007e08003a9007ff881ca02b87401441e44bc00460801ec5006240800604067400181ffefc001a03cdf000220d4934001a59be98003408000e506ba30802a0806983000b648030080080f018ccc80de0800047080018d06c00102720804603018304826e08002d7097a40803e080c27b003824801c0800d210321cc802a2f6da8003e08012c100727c80940841bc900048c80480804a3901be648014279254000a1866d8008c1963f00028080854f0029a080780801e0100a0b0801a02254c001e080161904100080c0,
  0x80bd6700021480fa0800025080002f42708100662544fc01e8080118d0928e480304ae17400b20804553000660802a1986240018082975f00009c8008080f35b00205c801c311ab4005c126364008808015c1000fe4802008005f300db4c805ed5f9f0003c08004fd06ec8883620800b0303a034814a08062210035c0805a08006a157c13c813608085510113a0806c262e48005073fbe8000602161c009a080176300265880860801a6b00227c80ee22ce0000b602cec4004208013ed001a5080160801e07000a8c800e085ca070000f88058cf8568016a2de33c0022080012508001d30450010054042048003808a96e5000088804004615803d4080071f9b5ac0800c0802bf904ab48804208007551ea7e480181f6e14007c029484012cc4b2f40066080040f0045d8806c047d00003e3e80b400120333a0006a0802a5f01a664800e1cbcb00016080040706165c80aa,
  0x8012d100110080100c2460001808024290010b080080800277080031d00a961005e08017d50104048024080037705b5cc8014093287d000014800408001af055c2c800608001b70da8e080080a2bdf1000010801e01fdfc00ac08002bd123414811a085024f000048800808486470000c8802a094dc2500002c8012190f00018406151801745403300020080b6830001f08030080875b00113080585190c000f20801db7000e9c803a0853d8900004881620807f19015f0c8282080a9eb002ca0806275da54002823d8c4002a88c968001a091f885000014803406789c00260801d6300b450801e080930b00247c80c6082a0b50001288078080a8c7006d28804608002dd04c59c80020809f89000ed880120802345000ddc806008016f7171d0484243194dc00140818ed50000ec80061a0428002a3fee3c001e01e808004c080735b00ee80800c6369d8000207630c001c02abac0050102494000c,
  0x80833f00044c80a8082644d000d4c8010052764001e0800dab09124880720800067080006d4bc8ad001808008690583448026080227f00b3388048080028304575880fa0800dcd028d9480660802cb300073880c20807af50126d4800608006d30035c8807e08d215b00001480300801de10019f4833408164f5000114827202a5b0001c080052901c6c8802a08004a9a1ff64800608343f900007880b6029044002a0ff9c8001c080015b00edc0800c08001330295f8801a09e854002a1a5c6002041779b800fc080038f00cda080c03b4760001c034d28000e0800a49051d6c80720801a9306b6688016084fc070002948026097e651000010800a080003b2ccbd4806e081f039000100804c968178001201c704000801c214003096ac040082021f90024e08096d300441480a265aef000b21c40f4000c080013902187c80c0bf091c00200804b13009f5c801c433fbc0276080008308000bf58eab100c8,
  0x80c25d000474801e08fb38000c08009556ff6008008c7e9d0001809334000040800dd3360408800604902c001a080077300f1b8809608d51db00001481620809521001df8801002bcc8004e08016e1024d44806601a400003c047dd8004408043bd00970080180800be1440a50801c51b41800540404d0001208e8840050080016101099c801c0834ee30007bc812c0803b9f005dfc820c08422f90001fc812c4f2a240088035ebc0012084262f000048801813fff8001274016c003c03de3c00301f7eec007808120b300045c805a0fb11800d40808bf7001180801c08000ad080015b04eb59008408008bd075e40805a0800c0700198c801e033450001808013d51e4da0809c08016070057a8802001f3480024282f20001008000a30474c08056119cfc018a080b53f0001808062140b840010080a6d5002d24804808001a5187824800c0cee5c0008,
  0x8040450006b480b4080223100348c804207f848002c01d95000f61e0a0400a233608000d006e520000c024b5800440802d3b0167c0809ca72a4801500800071702c68808a0259b4034c08165130029dc800208027c10058b880282553d8002408134b70001e0802a19ae1400120807fb500a758802c259070001e02129c004c08013c300a1f4813e12e1000318080129702625080260219d400060812271000bf8802e0801b370344048168080024b03a67480a404d9b4000402d3b400200814def000ba48012080177b027f9880104233d8000806b9480024cb4c20001004b90000328aa1d400420240b80040381ca800182c24b800200815221000118801833180800c60804c4b000c34857008005150053bc827c0818739001d9c803c9f6974000c080214100b854801608011e7071628803608026ef00c564800c,
  0x44478000c239970002a080008908001151358c5000208000830ee948805a08034f1000824800608a5c7900002880c6081e5590006c4800c0c739400460ee368019e025014013471e99c012c056014004e35a250021a0802089095f64817c080118300c334801008014e31dcc9481441fcefc002402fd9c00720893a1b00009080981000025080006d3677c100120805c3900c764808e080010f058200800c11d198002a08561c7000054800e09b3080022080003b080032b062a3d005c080062301fabc8012080260500756880300846d590002f88078295bf8004e02d02c00ae08116dd0008b0801008028c10422d080242c19780362081411f0008d480480e6a3401c008d66c0020081dc890004f480060801b83095eb880540800c0b004b20802a1edacc001808035d50027f483ca0800133060d08801808000c5080010f0b3119002008003fd16cbe880100815c190008e88012040ee40024080034709cf84806c,
  0x80048b00d4ac809c080001317547c803208033cb0246708024081f93d0007a8800c0802a6b04a1b0818c95f158002ababd64001c080a351009324801e08001cf08002330604b1012e0eab3c04b42861040006080059319b5408026c81514000a56712000a204bec4005008004cd21b52481bc0802dd307d59480100f837c004e080007f030be8806e70dda400cc5c5d0c001608081b300613880080831c87000268801c080004f185a60803091a40000660805b49000a8c8012080cfa90042f0810808037df025500803e080394101058c80b40800f95000fc4805e080132d0197a080142cb65800d808000ef1b8308802222731c00b60803a5b000de8829e27b6f40018247c7400540803cb504ac34803e0b9cf8008e900c84034a080d837002d98800a06f96c0072080321d011fa0801808001b10c90f081500816ba9000150800608000594d895c80063c9ee8009808056230092d88010,
  0x8002c5011ad880560899c0d000104800a08022390048a880122b527c004201e3f0003c02b518002c08007ed004040800c0800f470f4f8880363a3f6c00189df8d4002e080003b18a530803004ca7000ec09780800a0080718300274881580a95b6500000881600800829049248804e081cb400ec080ed41006b24809c080193300997481500802eb1008da4801c01a6f4006647d2b8001408006834db3908004089f9310000a880a4080762d000880838a40c4fc0018019e14002e085e60004401bcc8000a1be994001e71a8e800422123dc000611dc7800540805d3d007bf0807a08145450002bc806401ca3403fc08003c705c634808c080015101e62c8034080065b0062948020a4dd84005a9ea668005409f7000040080fceb001f8081640809199001d68811208011c30c3d44806008e614002a08039bb002580802008032b7000bc0806a,
  0x38868001e1a8f14005601bd3000a208002330ce14480d6123b40049808000350800175c25651000c08007cd063e88801ea483d40030085b10f0000b4804408000df03038c809a080013708003130413a100080801543024b30800c08173d70008a8803008008710a4948800c080044f006200801292aff40036043930001053e53000300338700024080f4a30031f88054080f11b00240080360622ec03bc0824e3300007c80cc0810051000e8c80462508d8003ec2128c027c0867b7300015480ac01b114003c0801eef000774801405b03c00120805567000b18806408003a900d3e0802608007f717be4c80280801ead08f7248066048fa8000e08046c900c7e4801002a1d4006c08fa7f500005481760a8008021a080006d0951b4828408003a9003de480823c5dd8013e49737c01dc080023b009f2c800abb70d0000c08023830053e8801408001d36d14b0801e08bcca7000014805e,
  0x80e6ab000390801a433294003c0801f0101070c801e0801337005ca8800c080059f110cf08012080374501322c801c05bd94002a08003011e5fa08002078fac003004c5a400400802ae3003c9c800ea6a9200024080035f02f048801208000c1479a3480300829e3f0006f4805408a7c03000094821a080a1c5003b58821e0800e8709f28481482ed2ec00c0080008308001330b0a2501260364e00276080128f00530480020801b910de8f08054b7aad800100804261001518805001eb18001208010c113b8e48006214d4800060cbc1400122e06780052080184d00c4a481020354c00002080033d00c31480122bbc9800720a9d2c003a0495c0007a03011c0066247b80006c3143080166080004308003291d750502240c21040036080b6b10004a8803c7ab4f0000c0800fb5123b48801c08087bb0083a0803e0800c83002a2c807e0800be11a73b8808e08004ff003f9c805a,
  0x8034a5000710803608012c00de05eda8001e266704000c05addc000aa76940000886cef0002201c074000e080006508001911af71101080a5f40006a08069170006848084080088309162c801408008cb30b95c8096c319f001ec0801ead026c988240048358043813361800280805a13002268806e1801e4000a10000f1021d9880060801b47000d448012074e3800120800527006234802a080b2c7004da0803c045d98000c22d550000e5c88a40004080044f07908c802a081f6b5000198810a0809ca300f4c480047d48dc005002192c002e30f0c000140647a8000408005b300e490801e0869b410000e48008ad801c0078080134f00cbbc806a08064f7000a80803e08001eb00e9d4800412a38c004a051638004c164b50027c0802c9f00bec883aa991c94014204ce0000660805e2b00048c806c079cd40126,
  0x80045d18a1a08174093048015e039e8c0010080020b3a18ec801a0800ac101cbb8801e081d951000a9c800a08005c90955f8804a4508b40018080c1cd00257c8030223a4400401855bc007e080618701a298803e075ba4007808003730192f480c401e8c40014080823f0017e4801e08ab2001185f1b7001b808008bfceed808054080016105fd58803486c9d000ba021e1c015231f0b801560801b83005ce481da0800e270023d880c60261f4004e080025f127eb080166362340026b467e80004054d5000124ee2bc00840a1545500000c808a08000470800049116551001a0850635000034800c0803c8502a74c800aa5843000320802ff900c10c81060807ef10002408254083c26300036881cc0800ce5581400807e08003592fc12480240867d4b00003c8020086ddc001c080125f103efc80500805315000f64802208001330872a0804e29ea34001208010694408e08068,
  0x801a0322f41c806203fca000663c49c4008208005d1005f7081a408886c7000138804808074e70017888008029638004e08c3d401600d215c01ce0a49d0007eb04a8c000c0800d3d72420c8014c34c3c003c427fdc002a273e08009c0914b0007008002b32680b0823c0802c8700b528813e11b85c0102093d78003c031ba0001e12ddec00360b33d8004e08032b300ad54802e0803071026b808014024b38002e0800305006ce480240806695000294803260a8b0003a0800e350cd58480180b42dc001204792800840a9080004e02259c000208013f30042a080c008719b900002081500800f290015408064080004908001390778f90020054688000a0803f91000984805a08002930058b08060082112700009080d83b778000cc163818009808013c30010b880640f98d0004e0801f9700615c807e0308e8027c,
  0x8001fd977058805a7cc9a4003240a530004008019a9003090806e080007102e5348540080279b0040ac80d208018fd000bb0805806720000e03da140004603c4d4008c15ccc40058080188f131e14802a3c71880006020c4c0048080076d011004809873d36c00040956b8f000024800c19314c00020803983000a58802a5708fc000a0e97c0015c0801e01000798802a041b5c00180307ec00329f9320009c0a10c80012080038f0172c4806604ab58005a03fe24003c0809e0b0083bc80760816ceb0011a0802a13b45c0012026b08000c0801a7b1217d080ea080191b001e6c81dc354cd401b40282e400081fef5c0036572a20000c02cac8007853e1d8004e2cb2ac0076186c300018197d600030080015d080023308b1410008080349d0048d0801637cee40096083b00f000048805a,
  0x1c7d9c00840b3eec000608002e706a5908018318d2000140355880012a11004003a051ae0002c08004e10402f880220ebcd4000609746310000188018916db800200dd7e8001608004b1011cdc805c04895c00400a488c000c08000ad01be7c818608000e90a9b0081741b4cf800f00805411000b5880b007e2d80478037e180006033654009808010f153ac8c800cd3486c002403f34400be468d50002c08006a31bf958806c080962f000820803c0801357003bd880040800c83003960800608014cb009c548032080076d006770805a1bf01c003a02a88800022dcf44001c08031730153e480327dfd580040080094f02a8b8800889b1d80030056408003608042c500a594806aa96d28001e3bcc94014005d2d400100d39bc00540800fb3006f24801a25330000460d5ce40096,
  0x800463029964802c08132f10013cc800601b800010808032c90015508178186f000096080daf500030c80da080d73f0003e0806001a5a000220201cc0020080496300385486f6035990001c0b9e3800480eaaf8003003bbc800440805491008140804808270430009b0801e2b14d4003a080629b000600801e08053f300359480069b1c1800180800053088728805a1e1f14007e0552d8005a080503f00a0a4808ad3c470002008013bb005170802e08022db0e26bc804e08069f7022818800c08000c7012840807a0806e1500020c80a808008f94b8714800413056c002601b1d800600805053009368803c06c950000a0806ff7002994803e3aaf2000e811cc700020080742d002a7088a0069c100012199b64001c080c065001164802015a52c0018083399500016c800a01bc30003208667cf00002c8018080091d93ca04805208008ad005028802a,
  0x81a0c50001dc802e4aa1c800a80803d73000798821c080025f3c5760800e08010a50023d4802490e6e400047f85f400aa0cb720001c16f1e800a204c35c0038022e1400dc242e2c02c608004a30080b08190255330002a08b2a2100003c800e346d60000601ec44000cd9c874004608319000f8776b40001608097c30008dc80600bc34c001a575920001e08011d100237480281fc80c008c3bda54000a08007cd00928880420800fa7026124802c18a724002402da3c003c5dc94c0018084c38500031c8040081b97900171c81080310d401be2775d0031c081cac30001f882a6080035901b444803e08009490039708024091118004609f90c000e0800c410e5120808a0802c57011bc4801608001150124e0801a038c84002208002690f5178800e080a97f00185c800a0567d80014081add70001308016,
  0x3fc00003608077cf01914c801202a510001eb9f484000c4e95dc0032ce2918043c08005cb2b86c0834e085f06300015c8038724d2c003c08010c1010d9c8064a3baec001802ebfc001a080051b0828708012024634000a4caf8800683b79f800647188c0005a0801aa7007ee480aaa8b5a800a0186a0800440804db1002d50801610fd9400060818b53000678800c0800b2d009060804a08037f306770c804233f518007607b24c005c082d61100008c806c09c8b400a20819f330002a880940814da3000ba086c8259b70004e21e58400580800fe90a63ec803249bce0001608057a90261e4803e0800a130edcc880062000005c2020480220809bf90001c880500751a8000408009eb002c40801808016b5007890803c0802141000b8880480821103000ee8805608002dd1e9a9c8018080340100421c801009d8b4002c1e40e40078,
  0x800dc7001e2480026dad08003605423c001c285c3c006c080729500056480206c7304000a0805d310285a8800604992c001a08116f3002398800416a82000144b6c38003c021dc000100801a2f12a560802608100c10016348012435ad0001609a56ed00000c80da0866f000702ebf900138080007f03be8080ae08010bb04b51c82304e89d40048059e84007c0802507006aec806e0800cf1003fe080f408c9a8d00001880c208132cb000124830a065d600062080010d08001a509c9f500100800a3100231c803c032cf4000811d934006608017c907bc6880ee0280bc000205978800fa080003d080009534f255405608012b301a3d880a0080677900421880d40802f0b00f4c0800658feac002232d9f00134080061f2138d88022080e25b00096c80260323a8001c0800683005640800e0b6014003c04e5bc008a080134302525880e40806f2f0070d08028,
  0x800d2d02319080781dc7c0004a026f6c004608008bd018de0816e08005a700d9bc80c6080410901bd9880180802807017148807a080143b0039648082d97bb0005a01fca4001a918ef800221899fc0032081012f0038008018080073700be708078195c2000ea7866a4016808041650096c48318bdad14001c080e6950003b4801e080556f01ef18806e080585b00776c811414c3bc017e080017503ed7880681bf9c800400801a0301fed880a201ec6c00120804d510016e0802408004a908005ad00655900aa1ae724002e02b36800660801499025d1c80121b5148003c080037102aa8080685675500006080b6a5005f3c80160801af30040c8809e06dde400180800449005c84801c08628cd000084827e04d738032ebf1e1c004a039f380006ca0d6c00064aa5b0004605337c012e0800251009e38820808002cf08003d7014779012203dec4004c,
  0x8014b10336c0801e08004eb01b80480d80800f53083b448086033c680082080010708003ad015d5d004e08011e7025248815e9b110402e608007e10148e0806e080175d04b3ec808202664001f85e1d9000ec0800a990014f880060800f0700b48c80ae0800c954f9130802e080146b1527b480020800b6f0647b08012080d1b10081ec802808002873c747c8008080142f00394c803c0282740016506a180054403020006c07d958000808cc0800640801a2301cc50800e0800313025564802e08001a32161c880ae094e00700000c805608000a70a9ab08070ade6b0008088ef500078080221b0164e0805406b848000a080201b05e974804208027950e89e080320821c530001f480900f2884035a0826c530003f8828604efe4000e0804c8d001c408034705d08001a0c8bcc001e0809c11000848800404e12000080801d2100475080a008aa88b000090800657e8bc0006080061f06f4f88024,
  0x8000436121e0812e04b514006c08285f70003dc802e0802b4f01aa3080f841ebe0031c0800a63027288803808012c1062668801c080cbff0006c080302909a0004e0c17040036080eb5b00148880600800047080015d03e4d9003808204fb000d5881a211d264004e51565800140803b9b00faa0802a0a30c40016086c7bb0000608090080006b1264808054080582b000d688008cffc3800faabccb4005086581c016cc793d401d02181140186081b9c500083080240960b80024080006b5eef20800a326d9c001e080012515a770805a2fd7bc01400cbbc4008a08000bf015038809a6747540014459a3c000a080341b02542880d40803a7900187082920800a8b34761c802608004a344390080480914900046080044310035c804408003d7009434804801f84400282004e4001e08016130420c0802606863c0012062330004002c7300048,
  0xa04934005c081292f0002cc80609530a401963df26004c45dbe2800b8080028103a1e8807a080c145000154803c080004f105b6c802a08039b30353988064086becd000060800c0843ebf0001f8805003705800180802ccf0023f8815608016130157ac806408001eb02b2b480024a2dc00058080037704eb10801427d198000c080096b003590805a080bbf700335c8082b9d9d8003008029830055c880120801b6b009ad4807e080045500a908801a0f7e7c005208001fd08006070077410218082d4cf000110831c288948038a0800f4f00369c805a8399100048080006d023400804208008cb00ae3c8042106b7800320811ac001c08002cf195f54803e01fa60009001ef400018080511101e4f080e48a95f8000a08049e7002db48068078844003c2d3bcc003c0802ec3000d4c803a081f6ab000180800202ccbc00ba08001cd00c2d88084080067f187600804e0805d790008d481a2,
  0x8006d304ea94809c59696c014e0803599084d98802008315890002a88048180001d3bcca88078080048106b79880700808b0700391880ec080b9030080c080ca112b6c00080801813066bfc802a06a8e800d018445800f86e59a800220998c8300000c802a0804c0d000ba0805401d6e800680f603800300801fff000b6882440a974001760ef9bc003a02bce0006608291401040803c6b04a89c80b4080c98900195480dc08008dd2dd6a48116080030108024080de0800dff00452c80f6080254b0e5ee8801625ba8c000608010730289e0804a081d2fd001474803c036824003002e4b4000a9eb560004e08ad7c700005480360800c07002598806e082c3c9000584804c081b99100105c81c20800c7703fba0803e0800b6f08d0a480a2080052905b4e080340810c1f00199880060ef2a400140802903000b2c801c082379b0005348060080083f002b148006080003b08c280800c0945a80012,
  0x8ac48001a0d8cd40036987778000408037d5021ae0800c08000291c0188800c08000b3080017b052fb10006080077906d6bc8096080035f42937881b2d4a67401d4081548b001fcc81086c4b440030429464002a08000950c6698801c02db700014080007f14b358804e030cdc006408cb2c01da04a31000720801c090137c4811c0591040010050f3400180800101026f1c801e082208500013880480807673007cf8810408007eb001cd081fc0800f5300103880420800989014ed4802a0801871026ca080140477e800a0b883780090080013d072258825203975c0084080083380d5f4801e41a6900044aff9a8000c08003050055f080ee08051b900690c80200503840012080a6e7000670804801cc00001c5c66b803980802113141d48803c086da0000608b62f700007c801c080017f01251c80022c595800182104d800ac080b8550020d08062,
  0x33af0002e10f7dc008ac31da000d803135000fc0805b25004e48825a086b78b0000d48024080fc790058f4802808010f302d8dc8032099f38005e0806f9b00717c800c08044db01e0e48006080005332ea88804e080093500f80480d465c854018608000c702ac3880180de27800ae080b45b00bb64819208082b5000a7880d00814917001458800c030750004808002b308004090167a100260801aff0f0ab4804862e8c4000c080269f000ea48004086933b0000548048080bde300012c80900800b8d062a248104080016f0694b4824c085bfc100013480ca080006d080085102d18100240809b45005f28802c193ae000ee68c9f4007e08014330f9f78802c02f4b000a8080005908006b9028d2100b87c9950004402ec88000a0803e6300900c8056bbd1f8001603afd4005a0a2cd8000208163f900023c800a08132050028b081a008002ab0cdd50827c080022d08005d1014a6900400805bd50002e880ba0801ca5000a2c801e,
  0x8017b9001014806208003a1667df882f2214a4c003c08f24400600801ef7001f2c8002082159f000c988058073fc8000c05ff4000781426b0000608007c383dd5c807202b320004e8241b4003e13e328007e46117c0112154248000205c78c0028207324001a8399600030080061f00b9c080780800a938daff080647a3e9800d2254f64014c59653c025008010bb0387548074aa749c028e0809ab70002d880a808007570042b8810e0801afb09982c801e0800047080011b4961010004281f5800684bef18002a08008a584dc9480341a3454001a0a2e1eb00000880a208002c5080072700689d00520811449003a50801e080316d06f54c8056080e16d0012b88028080001f08001f30793c9001e84677400603a43ac00ae080077324dbc0806608060ad000834801208057e5000ed08060080049d014df08008031c000034d4bc680024080305b034e908080,
  0x9fc6d8045c080002b080042718cc01048c039c7800021446c40006080086900e3f8801c08043a9019ce080065d50dc007e08023c5001608800c0821745000d808008d5e21000180800209008bc080cc080f209000818801e0800071029c148004080035b1daa2c8012080205f007bc0800e0803d9d0007b4806408018fd011d6c8044078ea4002a080095f00568080100824e710001e0800215ffd400a808096a70002bc80126b072803ea08002e7018de481a408004c101480c814a142a0800dc0800e271bbe80801208007cf010e54800c3ef454005c080832900038c80ba0630c8003408ceb0013a08070ff010eac81020806f110007b88034080009508a7b080320804ccd01ac6c8004080f6530018e4807208162b3002b80800c01d3280006029d9c001804bcfc0006085f20005a48482400440800b7b1f52ec80280811a1f0000fc800c26910c000c10b8040006029b380036,
  0x800c073967808008080d82b0014b08028340aa00002080069d03ad2480100816a75000564807808001f700bff48612080c3ef0032888030080232f0cccd88030602958003e33d7d4006c055c1c001c080110b004734801e027c60002008017230060e080160840e9100005480d84ffd04000e08008050439888154080245f00678080a80242700020034250005a0804b65005eac8030085865500026c80a8085853d00005c805a08093c700260880181be438000a01a2ec002a080109d0023408032084bf61000034804c08030d1003c3c855405953c0024080018d01fa2c8054085d24004c08003d10107ac807a13daa0001601b384001296d050000649f68c00021b0440002a0855e5500007c8016080ba65005340809004dd600038080576d0084b080240801039014b18803a08046130017048002080862f0050f080763511a400680800c6d049754808e08006f10647288030,
  0x2eb8400720800c9179d340800208096a90062fc80de08535d5000100804c0800655c04a288494080001f08000490ae74100124750ac00162f67f000320802ba50b5144808402360c004e039c88000c01cdf0001604c1dc009e7173880010096a980018080038b006d9880660810d110005348006080048b71e440810e02bc8c02c001fbec0040080492b0011dc80ba0838a430002708062072b84001208132f70001b8803c08005110039d080040c89b8002ca38af0005208008f9710afc812608000c508004ff01ce01000e0826c0b000e8c805408005271e22548256080011517769080e0080017515f7d0810c0800f291ce10880240802231001e9080322aeefc0010080035b4845b4800e0277f0001e086aa4b0000a4802207ac7000420800c1100132c803e100003d2e2d9080a801c90000d2343eac0052100003b75b868820c108020010e08012b91a50fc805a080102100f2508028,
  0x974d800780801cf300e438803008016070465f880760803835019b54804e872fa000c8080280d061a5080220298d40008080075100373c83cc0821277000c7482bc0801543001bcc8042080158f17ad988002515a04000a0803a2b0089d0804408016190ae2f88006038d94007608003b303e010803006b2b0003606cabc0026360a1801960dc674011005a1f4000a3c66a80008088936500005880ca05dad40066081ca53000288801a08077b900147480360801591058b68803c08012c1000fb0800c08023830077a88010127cf8003608006a30030e480362b830000fc04cd8801523127b402da084da37000030802a84948c00540801a3f0d56b4819a0d80800112aa5434004808a05b300003c802002947c004259cbb80090d425f8007608001c9007cec80021f26f800482aad98015c080013708001eb00ff1100660804c790031dc80a0,
  0x50230004008a9093000030808c4b66e8002e0804c55009f9c810e0807807002760808c080269b012cc8802a560344000608080a50026788022080361100087c8020080433304da048010878a8400da0a963000220a809c001405f65c00e80898a4006c081da0d0000fc8002123ff8007c0801f67055a40800e1fe7cc004608000e3080040704a5c901c4084559b00013080c40800a810788e880020800e2f3cf63480e408f0ab50000148580080652f001884800c05841c00500800b2300b9b4805809fb34001808001cf0c672c800c080031d006384802c08095b9000d94806a0803f37003060801a0264bc002a153d28008826cef800b409b6a00002080160901f57c80360800313006610804c4ef8b800a8080835300163880de15f1bc002c087720700002c80100807a2d00030c802a08000c1013f808104080fc65002338800c025360002801a3d0005699b5c40036,
  0x8000ef11c4b8807e08000670651948238080035567e1bc801a4e44a80004080d5370039c081a40801a2304117881680800fb30027a88054d79b80000803df9000460800e6b005ab4805a080a129006810801e08026270aa0dc80c20809a55000670802e08049d301a25c8044dd994400d8776f6c004e0828400006992e84000601c528006a080029304d2ec801404a894004046c5cc00240800b110c6444810e081e22f00007880c8248c18012c7c13200028082ad330000f08062080025918f89c8064080017b01440c837a080009d08000f1026ff100043bec38003c080448f048ed080304d0670009e24b2dc001026a5c4000e080380b0412e8801e08017bf007604802a16fd7800301b5948000608007cf08182482ce822420001a029174000408004490036fc807e11eb780014746ec0001808000a3080011502dc1100062782dc0004081cb25000c3c8026,
  0x1cb02c00fc084a28500006480e490e56c0096080916700e08080967b4a5c0024081317100301c802408000e923215c80040831cc0006049c500012085a227000054803c080c8d500018c802408d0ea90000248012025908001e081573d00050480060da9a000f202975c00b4081180d0029cc801e087ce1f0001188028080af43002508800808042e3000cc8802802e6c8000c080f6370000f0802a08005bf05450480a2ae901800900802eb10040f8800e080f24049e393e00000a08002e7029244808c080c07f000b8c81d20874d110000f08008080043f03da2080f0b33d40007c08009d9246f488020087e2d500008880d2049c4c0028080bc3300af5c80240800d0f04158c801e0539d0001408000d3278d28802a080024101aecc81de0800dc9027b28805c03bc60002e7129440018080a8fd0027b48026080127d0040d8801c08053470205b0800e08023a70057ac803a04fb00020c,
  0x708f2402040818e4500012c807208006490030008008061510006410000170af1e8802a0871dc500006c801a080080f10a0e0800c08000ef1ab5b8809c08033a1042a30805e08008cb398ae4803c07ae740092106d98002408013d5003e9080540801147015ea8813608001614b0b1c847a7fd298002c0803299002470800408a73800200801a7b2220e8802408001b100c1c0802808003fb00f0f0800e10000b562f03c8036029d9800362666fc001e08002cf05ca40810208008db0284ec81bc04a134001008004d501c41c800c083dbef0001ec800c39f2dc00aa081a593000e2080120800b2d002a4c802a08021c7016e88804c080002f0555f080660acdac007e09c6d80020080049d4b1ce8801c0800ac100efd08032080052900315480462f57a0003e0807663002864801210000531bdfc08084080059f017ea881620810ca900255483ca080e7df000420806c080a7b90024a8802a086f340018039f24008c,
  0x80a7c900023481920800d01007ab8803012e718003208002930152bc801e05b448007022fd8800360803fcd0051b4811c080060d009fa480be0f076801ec0801b650015008012025be4003e080022300dc608006024b4400c60880de30000f8802446c48000120800e952900b483ea9bd02800040800e7d25db80800c08002e70066a880541a4cc000600a050000e08b004000220308c40002085408009608834c003a143088000e11e7bc008a08021f50953a88034955d40005a907bfc00740800b9b00df9c803c089bdc002e0800493006cf08096080410901905c809c7a1ffc0140b8f8bc012c3290ec011208000ad063b7082de08080bd0001c4801608018350756488026050fd400400237fc000608008291c68f0808c080033d0cc2a8802404cc10003c080024bc842f8808ab2a35c001c5cfb5c0090,
  0x8000d323c2ec802033b7ac01680ba9bc0030080007f14010480ca0801d69001c688024080002b080002f0774910054128d180002080169f2379bc801012762c000808013af000cec80401289940060080c731003594821e1fa158023408003d708005fb003dd10028080242900126083980800647a20c7080b8334440000ed5a63c00b4080127100ef54801608018ad00b01080300800d3f0230108024080189b0a08d880a2080098f30f71480200800617007cfc804e0800f251ef488805ab8ce14006608061090129288052318c3c0006080f95f003318801208001df080062b007fa5000c0cbafc00142c5484001612bf58000c1b999000080542600052022e6c0026045fd0001008001190800565018db1007e0dbd2c006828eadc004c0a99a400620800c836522b881560e6fa400280800269080037301a94d00120d0c3800300824c79000bb880140801e6d057580809a080156b00462c80a8,
  0x6988f4003408012af016ca4803c02eee4006e366d2800060f73e400dc08003fd09852c80680815d2b0000a4800c08199d5000ca4806c0d845400820800e5d116c40807a0626d40030080ae230016c480a00d5c6c0002080011b080037301e659004c080148d02cf10800c0800d2b5ed7788008087735f0000c8804001a238000e0a2bb4000408610ff00006c80320415600120605720000c634898000a089cdf3000024801e081affb0004988062080017500e1dc805aa7e040005a080135727b08c850e0801edd000cf081b236aabc001e080075555d5f0c00c0800b11086ee8803444af9000960800c5b02390480a26f4260009c0829c9f0000788008080073700a7c8800a9edd44000606913800360800059080008b05a4bd00140807d9f0011a4804c080137b00273c804a12f3e800880ebf98004e6520ec00420804903000fd8803608007cd005ae4801e03c7e00012,
  0x8002093a281080387170e000062d404c001e080008b02a0f8800cafde000064b0fd4800aa080281300cd8482b20800107080026901028100526c3474052208067c10005e880063034ec0044081fd6b00007c801c086381500003c80500cec0c0036941e400024081195f001018804e08006fb1a16c480480802d07025ae48034051d2c003c097983900000c80500800445007874804c08012bf00bcf4800e08096d30001e8806c080fb93002bc0800a080d03300030c801e087b5c30000f0806608152bf00069c8056083fc0700008880407711c800300802329001ab88036157ecc003c107e74009e1000017da40b880421ccb74002808008216e22e48054080d91b006bac80b63a2bb001500833ba1000050803a50e824000e080563300772080280807cd50005d0808a08016af00279c807209dbd801760800db7002b6c82bc080099b0064bc800c302c1c042c0fab24000229af40001e,
  0x929188002a080033b19024480d60828a8004e7e63cc010a0801da7001868805a03b1ec0114026a4c00580f512402e2080028100a0c880ea6f4f7400387ff18400960803a130003e8810241c53c0036584a28011e08066d10033b482188eb61c0018a5295c00040800b65082df4806e042c0800100804ab100cbb8803c139e00001ea51bb4004808137b90008348026080377f000c288024186d6000060c5b8400400270fc000609ea480020389c68005acf61e400ac09e519700000c853c07494401842d4134001201eca8000801da08004c7b13500060081b11f000c30806c08018c7000f18805a5af1ec01764d4178001615aefc003208bc580024080118d09952080300801ec5000d0080400800b2d007c808048080017f4becd08068080299b018b20800a08042b500150c801e,
  0xa7761c0070283b9c002c04a00c0018080001323af1c80ae0818bcb0011e0801604fa1c0074034594001608146b9000120801e4b0f5400123cf0000026090403500001c800408aa54900002480080832b1b0000648072084f72d000038803007a6a8002a08019a900b44c800a08001d3a8ad10809e04508c004c1f800c000c08006fd11df3c80120379e00042081023b002064822a08005290d5cb8812451d7400044080020908eb88805e080092b1cec3c8030401514040e08033f1000900801808fa30006008030d1017eb0801a5e0f0c00100800239084ef4826a0800043044f288006080a2f7000aec800808006c50feeb4800a1586b8009e0800d1f0533a48012080085100df8880360910ac002808323150000548014306eb401744d683c002236241800500807b9b003bc880822bbcfc00c226bca000780c02f00046085abd50002048056,
  0x80015b493b6c803c0802cdb033edc805a5c6fe800120a6224016a080044307b3408066080065512c944801e0bf948000634cd7400047fa1b4002a080038b00e310803c0800d852764c88024080017f0c783080325cdd0c002a07c6b80034a747b000500837f8d000490804c05ec68006e0804813005b7c80660eb9d0008a0808ecf00044c825202bd9801360803001005cc48072081f3eb001308803e08335b700015482e20253580162043e5c000625a7c8009a0c8bd40006080031d080063d005ad900aa080163301618c802a08094090007d0803408bcbdb00001880380446980016080002f100008b04da6d002a64b348005a01dea400240800c61004d4c801e08013d5004800800e08190fd001ed4801210e8c0001608003290129b48066295f3801869de59400ec08017cb01690480be54e598006c0804b3b0003f081ee0dc63c02ec6dfca400bc,
  0x72a5800040844b130001b080240806f1f000dc88006191e740042080002908003130ec83900200b1d9e1000008806c0807d630002808040080009726ee00809c9e5728000c08baa69000030807808024790471c0800c082b0c70008b880360812c710000fc803c08001f302fe14800c17415c000c08008c316d19c801e080d217002e3880240806e290019b080200804d270278308090024830002237cdf40156026ac0010e08000890800107058d05022e67dda800720800e4b00c00c8032089600000c081a64d00104881b401d880000c080010d0288a88044023320001c08006bb00d068800207dce4018608255eb00101881ce5f5de4017a1637f8000a1418c4002a0806305006de08050080013d08001a300e50100dc0811a4f001638800c0801c731d35b0805a0801003003e648042080addb0019c8803208009d903ce9c806c17857400100d853402f6034d30013e01b5e4000408004cd4720448024,
  0x326330002a08018d1016b5c801207164800460809c6500026480184e789c00062e5870000e0801c33062a4c803c08004cd0231d48012442ca8001c084dfdd000060800e0800a9914ab6c804c706434006009dbfc700000c807e08007e1073f50801e080008302529c804e08b5b3d000018807a081e5c00be0800295080059f00bdd90248026b18006a08003b9261ccc84940800f0d00655c803001ac5c0034080836f013a94801a3960e0001608002ab04176c8036080040f005d78803c08148d3000630804a0c839a300000481360800907002550800608004a30b9c04800601c0980012080009708000ad0d58c540020802ddf0038908012080f0bb0008cc800a1484880020082c8750003e8800c0c1d800016080475d009fb4802408ee51300003c8012034b18007206984c000808020fb011fbc800a08008050171608062080c8ed000d4c80408e6b5400420826bc700010880060802cb700117c80300800a75061c5c801a,
  0x80045d015a4480d2904560000c080002f12f4f88020460838001c08001511176f0807208006c596066c806e09b330001e1276940022051e70009c080766901ab38805a08008db020b4480060825949000078806e08063f5003944800a08001a5088ab88062114254006670e338011808059f50061f880c8080b839004fd883cc0801fb501e440843e081559300151c805e18c918001208015970c876c807a080e58b0035508078b56700002a080027703d754801c71418c000801f5a4003608000b50277a8800408006df003db080060801bd1001efc800e0800e590037b8800c080174103a9d0800aa9c5cc006645e1f0004e0803509035fac8012080010d03ebb0801808538af000120803c081f78002408002c500c420802ab8c37400620800e170022188048080033b00a7f88064080003d080009d110c11016863f7e004100804dcf00dac08304080061f01519880380da528002eb8467c000e,
  0x1708c000540804aef016fd880060794ec000a10000257dcec8803804497800183f66f8000a08002e3080044300600d000e2577c800a008000c707c4588102081df4d00038480080801e8f0038bc80462487a800026ea7940018080259f059644801e0802cdb049e988058a26528004e40b4740026941cc002aa08bf3b300003c82ee6fc75000200801cf30177d0802a084085b0005cc81360800191026730800e0b35b40108052c6c0006080059f00a0b8802a080ca93004eac8162080951700c7c0800408001f300c438800208003a9005ce4800a0a24e00032080088301255c8078054de400120806113004f2880220ce8a4002a07ef3000267a225c00880801d7b003fcc80180800aa900516c8006082411f0007c8809808003c7007418803c08062db001270817a08060f5010aec8150080092300e8cc829232ffb802ea08021b50028fc80241c0184006c08001b7050ffc8010,
  0x2af3cc001e08010bb002880802a09e1cc005008b3040028080045d00366c8006080056503b01080a80334e000200806ae100d2a080ca078ccc001208030c7002238804e23d0540014087aac006a76b8700072081f7c9000e648038080009508003350b320d00103504e40020043d84001047568c050607ccd00148029be000e60800829018f7c81902754cc0078080655300291c802a1302f0001e7f287c00140800a81009df4806007edc4008408004eb0060bc804eb3fb7800b80801387007f38806208ef4e5000034801c08004d512a944801e03cb4000360809cfd00618c8014080546d02212c808a080ede50007e880280817ad30000a8805a05f1e4003e08022db006178804c080010f08001f307788104c41d65780054081e029000590800a5a339c006008005770125ac800c10059c000208016bd003aa081fe082338300007c823808024f50968c4801a,
  0x34f74000c0e8e6c004208009c7206d9080b408025310007f8824ebd2fcc03ca0800065058188814408040eb005f7080c808013270278e0801e098464003a08005810105308006019e3c0020080759d00c5e48016049f68001a080002f06968c802e0800025080038f0792790030080398b026478802408000fb03468080740801d95060878800a080151133dc5c8026088f0710000f8804208bd127000044808e08017231fa568806208011d733558480640800ac101f86c80200a175c0016080136d00666080b60809c4900016c80ea04f52001e040a86003600804ce1007e20829a0421f400101413e400186f8c4c002408e345f000024800601a83800721850ac003045d4dc002608014d5002968802208007eb0fec6480320a6d90007608189d70006248098080063d0242a48010080428302630480b4080963500038480020f3d28001008000f16cdf9880981ee588002808005d5038ec88066,
  0x57be00016080163900120c803e02cb4800880814e8b000108848e82fe5c005a34698801cc43c5c00062080a511000164804c2405ac00ec080080fbde1348006c24980000a02f9f40126080077908a060800812d1b0004e2afbfc000c0bd6277000004801c08008e9006fcc803c08095e300f1a4804e42a7d0000c0885565000078812608006850a5d44801e08005037401f0801a08007730044fc806408001f345b514813a08004cf256d008190123de00056080051b0261ec8124034b9c03080802755018a3c80b4084a90500019c801e080ba070003288174080564b020ad080a8080aed1000700800408015c10023b8802a0a1ed4004471b9b40046086b9650001b080241495c8002008002dd00eb288048020ac800100800bc30020b88036492594005c18da84005a09158000042de5c8006008090c5000228801e080044f00852c8050034e940058,
  0x8071210050d8808423f0f0009a08005cb2f7edc80120803eb90004c88024080531d0052b080381118c000ba04ae8400483b104c001208000a3023fc880407416d802fc080b5d50006a0801008005d5004980802c05298800820802875077a0c8038b3fa7c005a391d0000d80800fd10124d081261e7b7c003a5d807000087c588000640de648000c08021c10335a080300800a99003840806c08109c90023b88098080195b19ebc88046080d50d002f9483f0044064001a0a1c553000008804c065400002a39558c014c080177700151c800a035100008608001190a153c80520800d0f068d30805408010390d0d88804e0e1eac00080f853400764ac07000180219600012081063900201c808608197770005308036079ccc007c0809fb300381c80f2136448004608074b9000a7480b00f779c0028080034712bcf480200bc8e40006,
  0x8012b508071c836a080ec5d000480803c0bb75800560285f4012082f8a4000c03406400304774ac001c4f437c0020080020b02eb4c802e0800805005490805403ded8000808c9377000028800c0800751440300800c023d5800580813f6900103880562c9b9400902435cc00580802d49038b44801e55b18000500802e1f0024e080e40801391051e9882a40801bd9002cd08062133a9c0046080013302c28080604be7c001b008000c11a496084dc080e28000603ea440040080013302fc348030080214f0022bc800608016eb017fd080060800c5f1b10ec80260801933006e08801e2b8e0c001c081b817000384801208018e51272c0808c08004a3407288802a080a427003d54805404d26c00040800da303a7048042080064d058da080180802c0f001050803c085d82f000138803e698f0c001c08019db0457bc805a08e88c100003083121871640018023bbc0032,
  0x800a490629a480420803e3300c5a88004b78430003808049e7002440805208004437ced5c8138032b5c002408011450033cc806e09305800540804ecd02572080224c0ecc017608050470006d0802801d9a0035018de4000460800653b3c70c802601ee980046024f9c0002087f28006c0823e57000080803c0842b8300012880040ab300001a0556ac01bc080186700d21c827408058f9002e2c8062080b81900441880521b56ac00140805f650070948058020a54000e0832300076080009508000b51abced002a0812d91001890807e0b451c00020884f000520808cdd0002ac80320800dab0d0a688024080018d0800455024881001869bed0001008002d718db90800619f404001a080fff10034d0800a08020a102b0d48012082467f0011e881080802e010577c883cc08000a79a7730803c948be800384672880018080107b016448802408007790424f080344d0538007a,
  0x806ff50008e0802e0c8acc00300800b6f08b5e4806c08008050376a4802a093a98005c722f00002e0801c3300281480302e842c0020084abf7000104801208005b3008720804c0425580072034e6c0018080690d01e4a48006080f2ef000978802a08045f7004f7480a8080db73003d14823c55bd240144080e02700275c822e02add801c81beb880010080025f0176b8804243a10c005a08006bb04b3c080c20800dc958f15c80060801d3f002cb0802a046114001c11b7dc00320802ff50008c08046225eac0084236064000c0807eeb000714801807ead4000cd9eb94001e080010d04a3d08044dac60800465f5f2c00069da31000a40803469000ea8807ca5bd900078080014b072e40800817e670000412085800360a7b55b00000c803619995000480800065071f40801ebab004025208c760006660a644002c,
  0xf3c4c0022080161b1c8e40801e02bf140020081345d00242c806407ef54008a197868001a0816b1d00104c80280802eb706c36c859a0803457050c1083c0330c30003607d46c0006080051102a79880208ed258000c080008902d760802a081aaad00157480100847e4300012c800e08002a5012d308078080452b0058608018080263500dbd0801608228b900030c80020800b11001a808006080b6b1000394805a60f1c000363931c4002a0802ee7017b00809c0813e770002a8800a08001cd065694803e08819350000588024088e7c5000070805e08002ef423444803056c64c00320801de10389f080e808016e50038a0806c08002b3013e488098080092f003308812008010e7004b28815659678c01ce18b630004046f290002019de3001f20802e3300298481f80bdf940094080050b0113dc80082d890c00221947000032080af130032cc80160804a870156908006080c0ef0023648062,
  0x806aa3020ff4810e07932001d60902cc700004481fc080700f001374813e0237c0000e0e0474007e0800b3f0731788010080037700da88801827e8c80074080295d0007708054657a8800100806cb3009d68802c093b90004609488a300000c809c080010d00ec4c80080805a6700349c803404d46c004e0825573000af88006080275f00147c805c045844003009b1ac006a0801f4b105000802c0819a0b0002788054195100006a08028c10245c4814089390c06b423e3240004528ffc00480805a9d006234801e080001710000d3219b71000eb0ca2c002e080018d08005a700e7190014c6b51000d60801b050910d48132080042d0eed4080140527d8008e0c55a40008083ef9b00008c8004032a6c000e1f47680016051c840036cc0db0007808025430456c080240806b590005288002084e2400120800295080038f00f55100361d1d54004009c1d6b00000c80b0,
  0x2e615800261c4f6c00120802e5b00dbf88010134da80014a4b84000301f2920003a023ab4004a280dc8005e080685d001c148020138b84009ad371180134044140016008003c709a080802c080139f005f18800c257290000a0800fe90311dc80680816e2b00241c803cb040ac000608005b301ecf880d00bf2c8020408009eb2757008060080015d01a7c083d808015250023708012588dbc00bc35deb4000a104820002606f034002a080060d0c92c0807008028130060608026080022305cbfc803c4983c4003608000e31d3ef0800a080991f0032ac806c080095904ad9c8032080010f176c60801e52c1fc006a096810003c050ad80014041270000608022ed00892c8072080025f24244080040800509004c08800808002ab03860880780a6a6800ac080017f080023900dda1007e080014b023b148002081052f00032080b4080b9990002a8817e,
  0x80289f006ee880d404a27003dc15bec8003808013491900b8800408002094c9e00802a0b1a8c001a0800a570066f88028145578002c08011150014b0802e080ae6b0003fc806e46dbd8001808035c3003178807810c6a8001e02737400220801db305b998805a0de7a4001e1187b80066a8512401f436efd4037e08017a5065a58813e0803127040b0480fc081fd99001634809a08362150003f080fe01ed2400a208000f108e81080100800755003570804808013073db540800c024648001a0800a7f00341c801c1b58ec00242a3e64000808170db000f0480163f1188004208076b700038480324680700016080144d004d7c80082a6e4400400800dcd5c21c48078080166f0021cc81a008008db00b39c804005784c00f60803ae5002058804a08376370001fc813003b0dc014a01ec90002a0801b83048f6c81c42fd694004608cde430000188348,
  0x804d41000b44815405ca8400e60808ec7000430809602fb6c014e081306d0011e8801e02a3fc0008048274000a47d58800960d839c0026027b90002402f4980012080009708000a30548a5000629708801301ceca8005635c8b40088548d6c00180808b0700834c802a080f5db000528800e045d6400ba25a2d8005a26cb04000a08030d70030c080ea080101f01b624801a080063d057b98870008d31b300001880b008413290002c8801e0800b47007f548024081a7f500055c800408007db871b24803e084e1c1000050800a0800d8b004164801282990800325a0124004036cabc0002c10ff00012080043f003cbc80240bc4ac000c029464003c0357dc0082080280d0b7ed080080801c4f00f3e08214062fe8008a0805c4d002ab480180800cf10091ec806208004ff0047908084171c3800fc082338f001190806003ad9000ac,
  0x8023ef00086080240803103004408805a079654003c1e53e40072080335b00ea6884420278640086080127106b818815037dfa800880ae0780030b762e800d2362b7400260806b89000d48803c0800ac1026fc080848de818003c12bfc0000a080747b0131ac80123af72800de0f6c54010208015910053e880b60801b23000fbc80b208239a50000788086080037300f56c838e080055700d71080740821137000c08801803e6a800040800199080033700b3d1007aaf15040078080023904a4ac802a19e778005a0801c7300221c808802ecec00ec08001f30172c4804c04e444003e08021a10bd488803c0a4da8700001080243a07f8000a080003d08000fb1d2855009c08632a1000024803c0ac7ac00ea0800481005130827c67a4780006080c34700021c805a080183702d70880320801b6b04e37c8082021390000ed01a44016c0db7440020080df1f0005b4806c,
  0x801391001450804e08008412d52b48046592de8023c0800b3f0016308028080269f004ec0800eb3552c0054085721700016c8010080860f00402c810e0800dd50537c0803008000e308001990595e10002b5aa94003604dbf000460800bcb215a5480020801e4d005320807008003f100738081860701f400dea66578004a080e72f000214809a0805d470003f083800800cb911e510801808000e50c3c40c01e0c9274000cabb894004c8a1524000c08002870c5f64801e0f978000120800b11003084800e080380b011a408018090d8cf00001080e21d51c4027e3a5490000c6965c803944a0790000808001255e7600801007f560004e080cd49004eb4804e080065300a0c880680803d0d01a9d8804c0800239006cc0800808f0b000a00800bb913545080fc080002b2ceae8803c66dc8000cc080ef2f0008588050080c18b006218801c080205f017910800c0804513030288801a080563301615c8012,
  0x100003b4940b480a2080028300eab881aa1a9b7c0034032814002408007131ea6ec801e8ee5e8003804e17800220b95a400d201fb9000060808105008f948030186f54001e08080cb0002b8808413938001283edf500384278dc800a8080c77f0004e8800411fcd0003c08022b70383288066da330400d208265cd0000a8801408177610004408036121864000a080004f05b8c0804202235c0006080009704ab508026021664001008001755c070c8026080138b006448803a08001c903bd6c8036080012500ca688026074564004608250b50000c08084d7b1e8002408013d5087690820a084f40900008480aa2c41e80580c5cbc80008080366d0829b8800c0801a17012f20803a08001b1028224803c08014bd1c48ec805c0806fe900134c80040801da500287480500831d4b0001e480463e9d18003c0893abb000090804e0a8569700000c8038080253d00115c802a,
  0x22c6800120800c0b33a434801a080074b0659b080220ae24c003208064c1000788808e0807e29001eb480de0883f2d000030809c226ff8002a0302640008313c7c000602282800120856fff00007c80841da52c002808024c500e364801e080997d008370805008008a500cd9082ee03ee1c02a408009f5022b3c801e022470006e09350ef0000148048973e4401b070c43c002208003fb0b1660808608022f7000a1c803a0805eb7004560812008012b502aea0804208137fb0000e4807e0814200012a6245c000608003d703acb0805a073d7c000e1c7ba0009a08006f70114e48014080a55b000bd4804ed0c16800360589f4003c5930a4012a0a863000c0154110003c0801079001a58824e0807a270010fc80600800089089864802a01de18001c08e710001e772914012e0216b801ae1ca16c001aa9994800ae,
  0xc0ed58000408356390001508050c6b5f0006c51f838005e08008bf003fcc804a077d9800160803cdf0056f4804a0868359000058803608000a7080016f06f0750004080026902388c800608178f10006488060080386f00358880140877f2300002080240800c9501b328839c5edf2001ea6a071c03c80803c89004324802e280860000e08016b50019cc8066223d080082083e0e30001148006080aae9001158800808807770000588010051c18000691bc0c002608004fd6ca760c022080106958fa6480300803a6300a6a4800c081cfbd00008480081bef2c000a0804243034800808c080017b561c88808223e07400141bfae400188d8b0c007e08004430e33f082a6084662500043c83940809aeb00951c800e2f380000060811cc00881bdf8c01040800f0b00cbfc821aaa0c88000c5811f0006e450d6c000a1a36a00012080062f072f84800e080048b142f60801c,
  0x679d400020eaef0004013e2d0002a7b087c005a1376580036032124001e080cac9001aa080140804c210015e880120801ee301e3c480ca0800233178bc080cc17a0a8001846c188042c41fbe0008a0a0c5c005a2c74f803120800b6f01a034803804405c0052080546b01a3a080081c9030003c1447b8009a08024190027fc800e08001c106fae8801808013d50988d88010b2666800ae081f58900084c801279d53800fe081e9df0004e4800675bed0000c081028f001b28801c74b9e00086a667fc00120805cbf000d9080100800cf7001a708002080c21100044c80c008080c9002894801e0db7f0004e4d6fd40054082102900019c80040800529a90b6c801a14e810009008001bb00b69081180800ad90081c080d408012af048698822808011ab009b9883a0080006d061008802a4e666c0080362eb400463c6e280008,
  0x80017b08002e700b5b1000608043c703b6dc803e02813803b40804e5f0024408022b353d400723aa1180006386ff4009605fe20003844a250000a080008bbf7ffc807808000d301f0a480501a48fc007c08012af05eaf48132080156706ab30809e08036e901cc1c8004080085f2d2fac802a0b59f80042080279d02d21c806601cf68006e08001390147f4808e0806ffd009db0806c14fbf8001a0817eb5000e8c802208001b70800409024241000830ccd000280801fb5015ea08014076688001e08c0f6b000014801819510c00248032ac00dc080300d0007bc801408011d7024f7c80d010a27400240805c39000ffc807208939650000488036070f2c00e6091911300002083ca08560cb00005484160806e9f0067608006080021d0cf3a480180d070c00601905340030080b7a90069ac801c02ff1c001811cc940014080184d1cd8b4804608016bd002598806c03c750001e,
  0x8011ab0e592080320800059080008305c51d002208004270ca998808cb13760004c0865a4d00007880680defb8007602384400140800371007534804e0800e7d0d9fa8803a08060bf00d4dc800c0803497014ba4804e0803b8900996087463a2f8c0016b9ad68002a0284ac0044023f9c002403aa1400180c9d84002e23cfb8000c526020009008004637222808038080010d05f0f081420dd51400b0019ea4000408020b1032fc4805c0802acd00a9cc80302698ac00763328e0000e0801357002164805a3273d0001c0800ae71f72f880020808d370005e48060322f94006627dca8006c1d2db00094080024b018cd880fe7f83c40330080068500998c816c606144000208000f119abd0803a02994c000808003290f341c802a6242480010279f780020081700b002b488004152c70009682398c00420ced600018,
  0x1d9ec00280800e7d006b7c800670e510000c080076101cf98800cd6d70000064fb54c00d808004190f8db4803c08003a10056dc800e0804f2500313080360800359006db4801c08000fb0c0e04809e8dfc5000184d2ca00028861ab000ec796dd8003403615002d826eae002f45f72f802c2080b3810038f4802aa317600006778e24003208012df0555d0804008000bf080018d168631003e082ffe700011c809c08000e5bc573c8028080ca7500657c80083539cc00820cb92800420a6da9100000c80300800f4f10355480207be2ac002e09e2c8001808001195eef188008080973900591880340212d00018080017b70734080600808245001f8081520811f050000d48024080a2f7000c2c827a1c0620028a01cb2c01660801d8900ec4080b6081a05f0016dc800a0800a67061a40803808000bf080010f0533b1001076ca1000ec080549d000cf880840804a7d003f108058,
  0x800fb3004ec88004080064d538350800c08001850ed828803201ccb4003465396400b40801c99165054808a060f9002a00d3bf002cc080006708001071c94f9029edcd9dc012e1cbce00022080971500870c803808030d1002134802a081c583001348802a084695500004c800403f864001a0a12d8005a2d2d94006cad7c34004212fba8002e281e2c004e104100000805bf90003a080b1d3001a648038085230d00028c800a01a088008c12b720001c082324b000a0880123612e40018064cec00560b99d8002a080119b00c82c802809735ed000024800c0800607016c8c800608163330005a080ae654bdc003810d0ec00d208004c1003bb0830a8afcfc000c01dfc4000c0801ddb0020c480620820f05000208840801d7c802620803a15005544807a0800c6d0021e0801008006a102c88080260808f4b00e2848006665b28004e,
  0x8854500008080147500a1608034080003b07a058806c0885bf70000608078080315d00e2b08084080e6530018d8802a08030d7010f1482f0081061f000b1483fa064b0000f2080163d123f8c802e0800043041640800808001b110bf7080340800ceb0e85a8804408ec97b00004080160805c890070448012185190003c080319f03b8388006080736100126c803002c43c0024080161312bebc805c0801d95000c94801c080229f00e6ac800208008c3009dd08016080145937a2d480b0031ea40028dd78ac003208000f1080017501d0f1001e0d336400223ad610021287f3bc01c8022c3403babf994801ec08000950800239029891002203fb1c005a08137e7001a28803cd7fb200002080061111185480160ef910005a080065b078eac806208010730571488030ddc828003c081177d000ee0800a0800c7701c17c8072248508000c0804c2d0359708018080078d0a9620801808004d501c59080448147c80018,
  0x801c4b0007f8800c09fa50014c0803497000b088022080cb65000edc81100800f5301bb0c84120564900056081c80b0000f48004081402100051c8042495a3800900804333000798800c08107c3001260808c0bd508002e07cefc00020802afb01efb8801c082028100177080180d4c40001a01c8a400280800a81003da48044b164f400cc068ffc01e6080034700f9d0805e180000b8c8884802008005650085548072080017f011750809c0213e802d6084878b000104831e08203b3000fd0800a0800a6100705c801410bee4000a080062f00c780808c080009d1206f880040800515123a2080320906d40006080c145002d70804008de57700003080080f04600040080004708002932e07a10038080052f0243b0802808007730088e0801e0800cf1001554800c080c2210048fc8012621498000c081da6d000930803818a22000466cc84c00b401ec2400cc0d254c0006035f88000c,
  0x8009555da788801408b4151000020801605d114018c110814003c051edc0048a1a534001e03ddb8002608002ab00de948036040de000303a68400024080134f00290880040803ea1001a70801a0817e4009a0800239010db88242109c9400dc080283f0e31fc800c6130a4003e0573e80030078bf80012080ba550003d480340801acf000d148026080042703f200804e04eddc000a0801e0b045030808633b144004213bc4001bc082140f0004e883ae061aa4001e08003fb0bb4508004d28208002408001014b65a08012216fb4009617fd30000271cc84003a08179bf00139880260800d2b1633ac80043433bc000608001cf00ecb88032080011b13a1648064082b837000ce4806608056750009c08008a85ed0001c0979680042cc3924006008041b70078b480cc0801d7501734c80120811227000198817c080bc45001600801c,
  0xa74f280090080e2f3002728804c891ea0006c0802dc50005888002080183500469480460800595013458808cd3cb200060041d2000160810f190002ac835c08011ef2a833c80124c2cc8000c061dc00010080fa0000c08003b300fbb8801408073ab00bae082440261d800fe034dec003a07426800ce09cf8c00a6214e00007408001af07bc28805e080038b08004ff0045e50012d9bee800480478f80266080545f000934801008005a79b187c8008080a46300311c804208006dfc6fc388144080ba000280247b0002008004cf004750805e66389400140f2a74009608147dd00110080642225e8002a3eb8cc0036080bde3001b78809208019b5008f8480ee0351a8005a080065b2d2e44814603ae28009c08011fb3ac00083100801d95002fa080a408053150376788322afe90c000208097370103f0802a8c4d0c001c080017f0293f4801e,
  0x8020690b33ec8096080004f1b61408030080017b01496081b0442e800282126c4400a608000fb029c70801e02dec400480816c450000fc805010a34400340209340024081397b0001a4801808002ef0aca3480082eed9c000a08001c9015fc08048080155f0321308042080068304697480f203a6280046080074f065b148296189c10008a09a744007808aa489000034802e01cd1000180800b93001980800c08016cf000e288012022b840074a28864001008001f7007af4806803bf0c00a224c9f801b6039b9c001608011451e1d108026094f30500001c806413c04400a41dc3fc00160809af700931880500d8958000a08003d1a56f0c81020803ebd0004508056080023b0069d480ca080260501b5d083380356200040084ce2f000060800c0801813001158800c08027a7055e3080300803ed7018ab0804408000c1080037702bad9007c02cd90004201d8ec001a,
  0x8bbf240038041f5c00a00ed3e4007a0800abdb4893081360454d4011a08015bb0116d0800c08003719810d88060082bd0f000258800c111540000202062400280800b2d0071dc80a4080114500a55c82f802d96c01bc080176300480c80ba10002dd0183d880480ca3c800268b1764001e2fd290001e080067f06b5548024080014b018eb4805a0801e71000778803c080055101010082b802c8d00090b70830006c0803055000ef8801208009eb08148480040800dd30e1684801213258800500803e4102108880460965ac003208a9c80010080426105215880360c7044007a080008b8d71788004030150000204ff4c00465d1ce0000c080543702b968812c18d4d000380800b9901c04082ee09f2b400284cd3f4004a080d9ff002000805208001331e843c804208004a9092a188012080aabf0027fc800e0811cdb0008c8804c12ba00004a,
  0x8005cb0034bc82a61cee88002c05dc40001c43852800141104e0000c08dde800121c97ec001e085f8510001b880120a67b4005a9d54d0001e0803e1d0068e480461748b8001a0824f650000f48072080188f002d10807c076608001a28b5d4001e03b04800068415140028080c72d0003cc800e0800b29004270800c08021e50042b880a808002653305c880229e552400506c88fc001e0801d351a81a880420806a2b00277c800a4462b0007e23e4dc01d608001f339f33880240800c0b27de4085e008000b308002cf04b481000e08001251155ec805208002650c8640802608088f300050c801e209288009a080848b009d2c800608f8080068093358004c088db1d0000308018030ba00014068c98008208015c1000a5c80622d6b3000700362d000120806607022254800e08001cf00bc90807208018ad002d348052080443f000348802a,
  0x809e1700085c806408032b7008ebc8224080102b0434ec800c080555b00ff6480ae08000830205a0809002f6000276080cd3d0004fc80664b1b0800280b77c8003c080006102b9808086080e557002104801e1fd4580010450588001e080016f02a774806c0a317c009c08cb3e300005480920802ee70004d880940801e3d0bda8080b4080029505e818803e1f255c009a08000e508001510187090014096bc0003c080008901fd78804c08007d3002670809606893400c6d5e86801d60dd4d4013c06b34c0162080452b00099081a6083891d00044c80360800ce501a76880e20802e5705a7bc800206a490000660916c000408028df033bf4803e051e800058080669b014a30801a14a0ac001e0318200028340290001a08001a5170efc8028080006d04281c801242013800080800a61079c4880220805abb00150c80680800fd900136481d802655c0174103b0c04a4,
  0x8384c00521c51f8001402bb80002a06a9fc0042080106900f4d8802a08003a1007fc4834008000ad041c6480dab3a4a0000c080288100d1988004100000d421e008048b51df0009807a9c0000c0803ae10051f8803c08013ff17f7b0802808051a70007e08014080078d197c1880220455ac005a4b984003240cbbc80048080a7c9003f7880440950e0005a08029a70cf6a4800c08012530033bc80540aa434003654a700000c0b20543000008800a08008c3005a2480540801855003bf48068080036d00d744806008054df0003a480108ded54005439828c010e080422f00937881fa080041b04d5ac834608019ab0fbaa8800c082b3c30002a08026855e3c000a08002390168c0802002b280000a07aebc001a034e6800300481280004080076d0c4a10803e87c41c002408029ed004c04801802c3740024205774000a080025f072d80806e,
  0x6bb290001408003cb18f328801e05a98c003a083b08000c428ee0003c08008f50049088026a8f82c002a06027802d008ad76700005880c45311e00054523f980032080085d003af4808808016eb007fd482305f7e2401c6026a18002a09652e100000c806e0801387041338802e0800065024fcc8014462544003c114e3c001e027790003403b5f8000c2ab31000560803ebd00a4ec801c08032d1015f84800208015bb05bce8807208007f702432c8042118fa0001e080a2890096648058035d9c006e08016c300a97880481d11b80076082b06d00090c802c2188b40010084939d0002f4806012a0ec003c70893c003c080815900057c83da0801169008980811a3c46f400d02e1cc4004e3d6e300078080055144efe0802c0824fbb00035880660807ca3000d9c80049b2dac002a0800065027f60809e1d746c000c,
  0x8e4c2f0000648012080757700122880e2080059500a41c81440cd37400540804c0d0038dc8026a1e348001e0801a210056cc8048035ccc01a2040a88021e067c5400300800133080018501e26d00705c25cc0024c0c96c000613c6c8004e0a52ed700000c803c09519c0042090390001e0801e01074184800e297ba8007e3f1b04002808009d900813c8020080359b031894803601e3e000044ba9f8000235c35c00a2019e5000600812b000f408003a100a6c880260805e130002bc801c08065c50064bc823a1b7770016e92165400140801343000bfc800608084ef000aa080461bbb74000e0824f801c6529fd4002c1b6ac4007e0b60ebd000008801608078530016bc8032052cd80370b2513800bc0918b6b000010802e08002c5080030500decd00060813747000528800e08001372160f480540801eef00169c80540800dd3083bac8046,
  0x1c4df000180800dc900a4408036080013900ec64807e0804f25000ee880320864bc00a608025cf05719880723c423c001e0a4c2800146f71200022080083301be348002080020b17e558803608075eb0004048004080275500aaac802a08038dd000c30801e080017b00c51c802c053eb400a8080095fa3491481f0082369300017480b401b93c0032080152b000d4080c0082b40007c08000f102ce0880c8080158f0041f8827414df300224080138b31841880049d2300001a08021c1000e7480c61931c000280809c9700021080b00800d2d18b03080400800e5d027390802a2db1e4002008b0ef100004c802408014e337835c806a08d7b7b0000608014082e0670000f8800602777c001608007ed02e50080084f8c10001608023ef0025d4803008003b9cebf44810208009ad00e8e080680827d4b00047083f408001c945c678801a23fc6c003c7d5564000407b75c0042080095f0033908032,
  0x844e6d000448804608b39450000248014094c9c001c03314400120801f9d004788804202a4140074022484004817024c0034080038b011b8c809c080e97b004d1c8012080a3e70004088024160fe000380800f0b001f90801c083eb2d0000d8805429643003bc3cdc5800661c483c0040081170500246c829c08797c3000034824008064db000494801008000950bc3348042,
]

theorem S0 : RSFrame.seg 52999598000000 52999598997632 0x410400000110500115041114510441455455054551515555051451551455551455555141555414451555550155554415510515554555415555550555555554554551555554515555555555555555554541555551455555551455555555555551555555555555551455555455555555555455555555555555455555555555555555455555451555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555555455551555555555555555555555555555551555555555555555551555454555555551555555555555555555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555551455555555555555555455555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999597991808 0x0 D0 7666 = true := by decide +kernel

theorem F : RSFrame.finOK 52999598000000 52999599000000 52999598997632 0x410400000110500115041114510441455455054551515555051451551455551455555141555414451555550155554415510515554555415555550555555554554551555554515555555555555555554541555551455555551455555555555551555555555555551455555455555555555455555555555555455555555555555555455555451555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555555455551555555555555555555555555555551555555555555555551555454555555551555555555555555555555555555555555555555555555555455455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555551455555555555555555455555555555555555455555555555455555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999598 * 1000000 ≤ n → n < 52999599 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999598000000 52999597991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999598 <= b) (hhi : b < 52999599) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999598 52999599 RSData.cov b hb hlo hhi
