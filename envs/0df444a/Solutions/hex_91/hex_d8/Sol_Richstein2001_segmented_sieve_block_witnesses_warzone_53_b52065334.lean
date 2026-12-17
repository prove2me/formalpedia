-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065334
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:00.288737+00:00
-- url     : https://prove2.me/submissions/409c3cf7-9fcb-4790-83f1-94433f32ea2e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065334. Every even n in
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
  0x92022800240803635000ef0803c080be7f0027c8816c10f440000208009a300526c801e0800493042e00800c08559ff0000b8800a08000ef0b2d94805a081a0cb000120800c0c94f800420822319000b7c800c05921400481c14e4007e0d61a0013831f17000de1c199400f6080036d20f508802c0804ce10125b083c00800e4b00101081a80801855036d20802008002a50208a0801e563074001208992e9000100808408000890800251086219001202b51400720800c73141610800a0f98f400429c2e38007a0859b6d00015480761bfd08002c0844a00010080065501c800805c1122b8001e08361db000104802a4b965800120563240036323a58009c08000952b38108016b22a44002a38a6f00072080157f01d55c8024080116f03cdec80240800751b889cc806602c9d000980803217003d008058080652f001c5080380800115162ee080849054e815f0,
  0x80161b082530801e0d9284007e0800c6d005208800c6989a000029ef97400220800e3b00d1288078c25c38008c27c190021603110c00ee08171b9002238801808015290dc188802444f61000a208301090006e4801e0801993002e50803ca66ed801c40a69e9d000010800601ac840016088b18002088f498036ac729fc000608ef1a100001880380800ac100dd6880c60cf61c0088028d7c0006181e6000200cc760000c1342e800c608066970088dc800a02095800c608001c1019e9c813a08199e5000178812a065c7c015e08556df00003880120804223022f2481080296d4007c1f2cfc001e1026f0004a76efd4007808000ad052294842c0800089166174800a0800029080004f396c01006204417c00040800757046e0c800c020e1400128b61e80066080514701d0ac8038080201b013a9c8168080017f0207ec808a,
  0x6ee7400083fc22c00480810bbb0000dc8076080079f04b030802c31a4880024149f500018102a00001e0802e9706068c8010226e6c003c0813bb3002154807a3ec6780090080013908002f900c02900fa0a5f51d00000c80fe0801f9d07058880ae15c7f4011a0813c4300014886662c3c1400300a24765000014803a080041b027138802a0801ef700c51c802a080204704701080066a9554001a082dbed0001708004cae438000c0803167001770801e0bf07c00140801f9705560480220800f7f0018788056080038f67a05c8058080025706f8dc802c0807aa10134a480ac02265c001208001d30c3af8800c605700008c02e318003a2221a40030080279b00c15c80c0080040f0046ec802408cb5c00500800a1300485c80160800047778f80800e08c4c1900001c802204b720001a02800400761f890000080804ce70019f0801608005a7041acc80127caa600018,
  0xa536e100000c824604bac8000e080357d0007548076055080001ad20c340052254ce800c801c4a800460800e8f03e10c80a20801a93000b28800c0807d770025b0803808000c7751fc0808208026051082f4819a08067cd0077d8814a08000ad0fc364816230fcb00018afd900001e08020ed000be48078080b70d0005e4809cdbf004003a8bdb08000c08009d9846ff082600800107012fb0804c080174105fe6880500801f1b0d87d88036330c9400c4077bd4005a080205f0017d0803c28a8c800180806e750019388024033a80003628b4a4000c2fd894002c08000a70163ac800408140090009cc820408004690054b483cc0580d4004a080010108003f101836900069b5d0c001808004cf1161d4803c13c334002e030408005c0800481012620802a08005c91e239c80ae0e6830004008024f50bca90800608013eb05817c80182f54940032085319d000310803a,
  0x815745002640800e0f880c0036080038f7d77e880423e2ff4004006cd5c000c09a2e4000608000a308001b7053251007810006a100852080c20827c4900022c800408011a700897c82400709ec010e0897b73000018808cbacc20002404fe9800540800c6100245080460802b8d00285c82c626fe4801b608039bb00047c81ea0862b430001f88056080011b054d9c800c0802089071fd4803a01ff200020080010705afa0801c08005db0035b8800608000670246848008081f2c10002cc8030080fde50056cc803a0800305006ee8800c088860002a08102ad0000e4808008015c503dc34803c2dbfa4015c080150b27ae7481ecb3932c002228bb40001808207410005108098679b20004808025cf0010d0803001b710002201fca400240803daf00648c803e0807edf000638806017c6380108019718000a08013c30254ac80ba03cf30002c49193800c4080005908000c7033f31010e,
  0x6fdc800aa08004690486648010080ad650005dc84c20800fad0193b0803805a26001840801afb054b5882580800a7f0173588008369a48003408011d10904b0806002ecb00024080042702227880120a8cfc00080801675000adc8054081a7d70001c4804e4effb0008e0802903049314801a08036ad01bda0804e0798bc005a026ab00006c50b04004608003d794d328801e08008271dd0248008204064037003eed4001a0803ea10037e8802e17c7b400bc968744013204b56000f0aa50c0027008009ef003aa0805a0c41d400160800c77005e80800601cd7c001408015050f7864810c08552f5000054800c03c12c00de04002000024fb67400a613ecf0001e080af6d0003fc80081ef58400160800053080049d0d7f2900300958b390000188042080118d0063cc803c08000ad55d76c80060801537024090815e308c8400586183240042,
  0x80373f07056c81d608001070af20880d02c5848008c08bff000545c93680046080463d004adc80b6080097704f39080400862b19000030801e0853fe700018c802a080008b097680803e082ebe3000094801e0700e800880800bdd013b4880501aaf9800280974c17000018804201d1fc0026077fa8006a6916ec007e08000e50800133056f2901bc16da9000d2080393d02ada4800e02861000a8028d2000122a0c14001e08008410061408072063be4022c08002dd3a49c480e00b80b43000004802a1fb73000a008111e5000210807e0802911023244800e0a06d11000008803a06e2ec01f40f6b3c004608000e5033ed080380800e710430c080540605f8008e024a74000e080529701886080181d4710007e7109b400703974ac00440800355bf9e7c800a778c9800240800f291b9150802c093748003c5f2820002a0811d650001548022,
  0xc3a0800d8080024102f8c88044115310003c0801bd7000838807808008e900669882640812ca3001b8082980804bdf007e308036402ce400365bfb48001408472f10000b0802408045c700035880040dd100012008011274e00c080302c81a0001a082ca49000214803c085077700023c80180a1594040839a97c003a0814c63000300800c08002b30052f8802c0801d1b00d5b0802205f73c001a252578000a0800e710c735c801e08001fd11635880060816b3b0002948014093f1c50000148058061e9c00de38899801b21367ec00580848a0f0002dc81f440ab54008408128d50004cc80ee62a0a8002608014cb027e8480040805aef0061ec801808406e500017480423fedc0004e08100f1000f248008080417b05909c801c7f11fc003e080041b0800449013e21010608010f31ec7bc800c080dea1000c24801801de7400140801e3d029a14802e06f678005403c4200066,
  0x8f78d400040800c83008ff48032086a4c5000130804c01d808002c1cb4a0005ec9c1d4000c080132d23490c8044080319f05ddb4800458f38c005008002e30da56c801e0856ae900016082ee13bf1c03ae32267800b2087a4400923217a000b865e8900060097cb000201661b0001c08000f101873880cc08044f90008a0803807d950002e0800139085524800608002e7080037301b0a9008408014a134e30080d20803d75007344801a08017e9000ec8800604693c000a08034970006488024145140000e0259640042080094d00fe6080040800c910b7c488018080259f000a98800c080050b011a30808a1af064000208034910395a8816c0ffc60007e080335b001554817cb30d940058081773500009c80742252140004080011b3a79648002178b5800540811953000fe0806a08013450582b4803e08e8b53000010800a6324e40020080181d0cd454800a,
  0x112d94001808015f7041cc4801408012cd006674805802b02c00026cbea0004208a7cff00008c803022145c007c0800a7503437482d20801c550165a082b0019ec0004893b010004ed0eb04003c08003059ca86c808c081daeb001394818608000c108001af0251a90012040dbc000c21d664002a08f21af000038800a080050b00467480180806ceb0007a480060831ffd000138801a01ab94001863aa0c0040071a24002a28a82000260805c750024d4801615dc6800304282c8005408051df000360833608013bb003b1c804a04dea0000a0803821074b2c805084460c000a1c31e800200800115c5bc7885c8026e08000c27fcf0001e08095270015e480662852e800261da334002e08940000c235a57400483c3454003c08000e908008cb013175006c08007db01783c801608007611c9bf080860800833002d0480be2b42f800b6,
  0x36458008801b468000c0801231027e4080f2030244002836582c0176216320007e080016700c8e4809608007270052d8834e080501b03c60481f6023c10001408001bb331fb8800a812fdc00020800b0307abf08010080016108003fd011df10012083df07000114800e84bd50001c0c8a78003c080495501392080300984c0005419bd0800260800191118a8c80280800cb9013a4c805c0b958400340a1bec0036080008b08002ef036091006829c06000c4080d493000198800e025cfc02aa080307100145880420803e57001cd48014080dfc70001548066082533d00011082a60806d4f0034e481fe0800653c783c882821367240024080015d00fa4c802e0803bf5002f4080181bafb000201770500064109668000c080de590001508012080042500de6c8030080107b00a224804a080ddfb0001888028244c9800300e46d80198080a0610060d8800c224520005a,
  0x26141c00100801feb00519c8044081235b000c14806c0378d40598052cbc00420813adb000198800c02ae40009821ca30006408863c90000d8803809474800423f8b3c00b27a9250005077f1b00012080904100d2dc8082080013703fc788066095630d000024800236ae380004043a10002c08008dd001ef880be08018d910cd348030200000531590c803008001eb080021d03fd8d0002080003d080012504242900160803d79025f5c80060802a1301218080140baa4800520b9eec00b60ad161500000881f20802e39063d94805e08003e50068588060080019900ff788002049f1c002e08012cd045e8880a408004a9a2d6c0821008008c305762081b63c3cac01da6f1100025e0801d21010b5c80181da9dc003a0800071292b60801e080025f4f1ab4800e1341080004321b40001808021fb003270801e2d2a9c003208001df0feb70804c0802a970056e8801e08020270037ec801a,
  0x31634046cd385c4002008013af003b2c80060805f270006108018080002908001150e97e100b208003b30094d4802a08246f7000108801a9ed28c000408021a100135c800c080011b1c2a4480321a08f0004e080236300f5fc802e080150b002ad8805427d4100044091dd3f00002880d0089207d0000a8800c0801a69001590803c0d1ad801161761c4010e129fb000a608001df02cdfc80320800ab5007e2080060800445026e948048080107b007cfc810648fd680044283990011808b50004d0336e6000640800bb710453880260801993000ae48006080016f080023901684100167e138c001408161210011bc80940801b6b005cc480c0080bd8f001194801808074b9002fc48042080010f08001f3011c11003003c8d0001a039eb400780839bbf00014c80f4080c4c9001f8c804a081b7d90000d0802a08098b9002c8c80240809b6300ce2c802a08702070000e0833c08005db1993a880160834dcb0001748024080281b00276c8014,
  0x801d4b03df6482880800b1512e66c814808000591c44548026b59d00002a88ef6400167b8880002608213830005b480760800511080061100739900147bf82000f40803b2d003f78809604599c000c2f6c1c000e0e4848000a08029a70108cc801a0574d000040801a11197da88036644ebc006e080069d0554c0808a081151900010480580800c9d8af6fc803e1dd800005e01e3e401322b872000140811ca7000488868808043690118f880026e9764001203c8800024080033d054788812c087b75d00002080520800a4901aa54800208003b900ba3880420288ec000a081972f000f60800e3244e4000a080576d0174f080fc12f85800140800089329b108006223ae400dcacbbc4000e048d1000b808017f3019200801e08023a707241480020800b11005140804e080010f5e6a7480880800ffb0013bc800e1ae628003c080398b037580809a1af18400ec,
  0x1a870800700802e390004c8800e078a0c00c408004fd014b448024a7dd5c037851c30c01c457ad8c00160801aad0010c880020859cfb0000ac801e08427e1000038801809c451f000008802a2e50a400be0801e2f003228800eb8e554001073aab400507471c4000ac1f278043a121f7c001608e8199000018802c10b250001e01a764003c0802cb7000f448040080146f008ff480445e54840016045408003e092e6bf00002c8058080055d2a1d34803c08188a700219c80ec08000df05713c814e0802f050a8690817c08049e500e3988010640968000601b0b4003009c15f900000c805681c560004c051228010e08026c900063c804a08019ab01a6c8800636087400186c28b4006608001253de050801804b3e0008243f86c008608088d3005dd08022d2cb04003c08007610073d4802a080094d0aee40816e080009706410482fc,
  0x2c2b3c00de0800959009fd8816258acac02d603d7e8013a081958500211480960806cf500512880d60836d3900006c8036080346d0428d08008080480b003520804e080f8ef0003148018080099b0039a48048baad5c00180e128c0220c27fb4002a0e70c0007403707800700a9d88000cb3fd6000080bb93000ac4934b800743d5c7001ec08012b3000e788250853038000e3bc51c006a080007faf6008804240b3fc0048246804000611b668003614243400a8575c4c01f4080e8bd000334803a0800aab00f810800e09af6c0048309d1c00642c996400aa08006a3014ff881622248b4001e08010a50b5a98801005488800121310f4020408e9d40192173b08004a080abaf00022480602679c40018bbd644001c0e4e6400620e00d8000420bef00044,
  0x45c5c0024080016114d2d480183f7624022208000df08001f30a2251005ab8495402160800773002b10807254a2740016261d200054080017500b8688018080747b001a2880666c37ec0072088764d0000d8800e081fb650001ac81f2080015b01ffb882160801dc50059b4816c08199cf0001148024030924004220000059da3b880320805c51002774801e059498014408001af08006410156210010080e447006180800c0804c4b0005e880300808cdd004998803028ada8002a08003f100d584801e02c178001209b60df00000c801e08032750016c8805c080cd15004600802808010a3018ab082f609b404010608003df00cbe8804e01c554001a08007e1014048801208b53400420862783000040805208000a32102dc8020080718700262480c6080161b1df65081b04f26b00076080073700371480b66e33d8000a080901700234c802a0877b000060800c2f03b8448014032794003a08030cb0012d8805a,
  0xcd574000a5a91f8002a13d12400142758f4002208223f900085880b404cb00003e08009352afbfc80a8080044f16f11480280800313080072700564d00180d2dec001446e274015a0801843000d38827c080746b003ea0809c084bcbb000168820c0806fe30002f080d0080050b004a70807e067c2c002009419c00040813cdf000624801a082ebeb0003e8800c02ff600006312f4c007e0802441002fd8801c0800f950f56a080120801b050041dc808c44cbcc001e0303b800044b1320008a60f114001e0802a01014f70805001aab0005201cbe401b80800af101a44c803a08238fd000978803e0efdf4007e65f9500034254868014acd6a4c034e0819fb100055881da1413e4012008dbd5b00003c8032080bb9d00014080280708f0002608034af008474803c080f403000cc480523fce88005408001d303bd6080381dc9500012,
  0x802f83001410801a01d26401361bb730014a1d3ab4029a08002ab0465788354083c385000120800616871400b49e07cc00500892f400720821d800300803aa5006248801608003cb00bc048002066958001e246a4c004c080067900ba54808c080160703cc1c80b8080005305856c800e087c93f000020801e08003a9051fbc8052034bc00068254a7000060800bf57ff27480ac081265300039c801409157c0042a35d6000a235df2c01bc0801b2f1c39fc84f244e9400046c8c274002008003e5016dfc803408004cf01623c817043255c00a27d2868001207c454000a040cb000a206369c00065672a00012082c74004232299800420503ac00545ea91c0026c6bbc0000a0800a7f6a1b4480061b94e0005c080063d067c288036a1e71400ba080df85002cd880220800853006a148044,
  0x7b4f8001408007e100320080180804c070012d0802e01af04003e01ece803fa08006070042cc80360734280042080109312e97c801e08042d3000bb8802a27d11c00500ff5d400300800f070d59bc805e0ebe180062080683b0003648136618d68006208c974007208020650351508240086b75f00005080285d336000364fe5f4001808001e73be62c804a046a90000c066248004208015cd018b8c80340806fe900087c803e0804e950020b081660ec2140104082ea150006ac809c081522d0004e4818603516800d601a27400063ce460007e0801b4f00ea54801e53dd6800f64e8f7c00080801ee302dee480181865e4003408001d308002a500d71d0006080022d06e7a8800c067b3001100802ac5000ad080360d0dbc0042082ae8d0003a0800a20c07c0012080071300fa98800808187370015b8800c6b0540001c525558006c,
  0x809739000dec80f208004d5024d8882921a424c001a0810ed9000c20808a0801367002ce480240813c9300223480160800be10019c8800e0801c7300b95480040811aa1003b0480242e52040032237158003a0804d1b02121c8078074184002a080021d2262f081940818467001d7880de080067f0082dc803a0813cbb00172880c20c34cb300000481ae080024105035882720806aa300b474816cba85a400ba021fd8003618e5ec00020804b5901749880282d58c8004208003730d9b0c801e080006545ae48806e02c54c0058080121f05c934802a08031450621d88026234f1400426e1bd8005a08302fb0000a48024080127900bf54814a3fa0480040947478060c4c101000667a2eb40042080013701428080322b07b4000a08000fb6e4a3880020802f8100a144800c080011901040c806a0816565002148803209ef5ad000014800408122ad00015c8008080106900113c8006028a300034,
  0x801da71858f0800a08f274003c0800029080002b08efd5005027d3f40060080136d338aac800608a94ff000028803408b4773000090803c0800e5d00a4e88038080166d29b348803408003d7042ae08044080c29f000428801008266170000d8806c2e8d20004810df7000180305a00048081ddfb0017708002081636100016c8082080021d1ab3f881ac036a1005bc08c418004a0800d85007a9c80287703c4006628f5d800b014cff8001c0800b290bf9d08018080025f035a00803209248d300001c802803eeec00087f09cc002a314b1800126ec60c00120539e0004640b6b4006801981c00dc0803640012080096b0018d8803c080300d0658b0803208c33eb00001480300296a400180801ead02ebd4806c08350b700006481ae4fae9800fc08001b102c07080ec08003ad11a8388180069e9800e80800eb1325f38808604f924002208030d7011a18807e,
  0x8000830def00801a081f8cd0007e4800a8b657800120800a8b007df480a4080227f005c14801202f00800041835a000060800ffd00300c81860800233021a98820c1d9db0014408002830063c88160080089b028cf88068080074f1ee798813220bb4c001c08023090009b4807a080076d0088b8808e086e65f00017480385d6dc4005e55b600007808bb2170000308032092c9c002e08229550000908048b82cc0002a08189550022d4820002ed540036085838d000100803c0b499800dc08000e90a2270803c8898d800b0082e15f00014880066cba74001c24b574001e080047f0396d88006bcc7cc002c4476c4002e08020e3012978809c08003fb3667808014080078b0052a880ac0800cf119ad0080aa0ff5740462084aba300021882440d2f60000e06c67c00066927b800240800313401230816808018670109a0802808017330192308030060f300050,
  0x800119080045503bad90018080059905c77881580801d3902df08809a02d534003209e5df5000010803a080010d08002dd083f7d0162080026502b2a881440aa6d000cc080074b0338e8803e0807885018cd480a00b6334026a082473d000f1881b0072d980044080009754bc008030215de000180800d8b00251080240800151080016f0376b900520801517104f948008049bec00ae08a0a3f0000988046023b5c000e080016700cbf0804c080036d08005bf005f5901223014ec0268039e7c00200e3aa40030080085100c83c80040811c770001d480680800c5f20bab4802e080dbc700021080260b5bec001c08041ab056874803234f7d8004683958c00120800b23488ec8807a0811ba5000794814e0800527080057700850900c208016eb0c52ac816203f880001202231c003c98b55c00480b734c003a0faaa00044900b48002a0801849001ff480dea31ac800fa0fadc40024080425b000a5c8006,
  0x800151011e7c802a03943000347b4cf8006e40e104009c052e2c003c3fbb64001608003f53ba57080c608023ad00f7bc82a21a4a60036c0813bbf00020881ce6e591c0088080ef6b001a348024080010700f5c48056080074501d3f880fa0806b0f005a3c808c080013313e1c48052d11be800300a9218001e0905c4001820f4fc00420800737003408800e080241702acac802808004c102553c801408030c70173bc80280800a63008244806208005d10277c0804c080009d08001bb0592c900cc0802273086490801a78228400160510900044082114900017880420e79f40012100003b7c5700824608031d5001aec84aa08010c9002960819e0801f010290e4800608001eb168f58800a090b847000024804a08309bf0001d0802801faa0001a0812bd1000464802a0802a0100fc08803c08001f74263a0803a2a9084000c083ee4b00012c803c86112c002a080152b0086288012080113902565c810e,
  0x8038e3000c48801e080fbb700072c80500800f6b07d98c81f6081e5bd0001e081446125e8028e08009eb3cedcc81e0061f74016a045f88001223ef94004008001cd45a17c80380851aab0000f4804205edf00006a6933400720822d1b0000e0801c02bed800a8080044f8584c8806e080139d0547cc803002cc44005408006cd00304c801608005170d60c8800808e2b80078290e480048085b585000098800405751000ae08000df486564821c080035f008ba4851008000291d268c804201ada800860cf8d400186d12ac0012080735b0078c880c00db5680028081451f002a1880a808015f7003318803086abb8005c08014331e3160802203d3a40006080039708003ad00af51006208009892f8b4480540809f050008cc8034350904000e020960000c17e738000c080025f0800649006b51001e5970c4007829591c00160d00f8000e30a34c000c,
  0x80018500a5dc8036088b1000e21000053a3b18c80262fc4a000100800b11007e00800ec737b4005a0c3e30002808021590029a0800608009a3007f5c80560858eef0002a8803c685ab0000a08016eb1a99c4808008e3c400540800d8b00af1c806601cec8002408027ef002260800408004630065e8800e7ee4a4005e0814ed5000c00811008003d7004120801c097643b00001880140ce38000122000005bb3f3c800a0fbfb80014c4a36000480800ed100bfb081200802bf3034fd08426080398b003404824c0926fd7000014801c0800c4100149480380810d63004d848094081663f001d04800c026ab400b008016250430e480120800095080010128f6010082080073700f3e480a20802737000e8880140801093006c70807c04f758003802163800489d9aa8008e099dcb100000c800608098dd002670804a646fac001c08043a901436480240806943004d04804208002777d0298800e6a85fc000a,
  0x800347080049d00636d001a08003cb09b0f0802206d6bc000608005fb0050a0804808001cd022950807e0801fff0a203c800c289c2c000208149ef000b48800c1ab2e0001008017f50021c080861c471c010002a06c00960490980230358f18044a0800bb90b51fc800408003d18232e480c8080232f00677c800a0232380002080023b03c5cc801808011d7007e1c80460bcf58000e08001f31426e4800a08588190002288024080fd190019b08078081a62f001740801e055944001e085de4500010880360800ed55f2b9c8060081aba90002ac803267af78015a080063d0fbe2c801802a0b4000236cc70002a2fcb04002a08042190016888030142ac80028080038f08004bd00dd59003e080d20d001bec8010080020b05489481162cbfd0013008184f30003908114034428004a0807dbd002fa4865201c4d0003c31a6280014060d1000160fa92c002a0ed9f0001a,
  0x8001c901476c81a40800a614beb148306087be450000d8800e4e10cc00ba4c08e800180800acf003028802a080011909ff4c800c07aa14000c077654004066474c00500803bd700136c81300f944400d80800e1d01f47c80329d460001260a5d640010023de4016e08023dd01102880a408073e70105b0802208005cf00456c801e73fdd000200801faf0a2bf080780814009002540803008006fd081fa080882fc4f00018080005319da60802008020270039a0801c0dc518003803e1b800600800a133770688088080007f0ddb088012080227f02118c803e08064f1001568805808005771561c883020800bc3003704838a1db10001120800d8d00153c803e55e1a000660801583032324801008007d3001c44802408010250213b4801201de6800421540740002075f8000de08005f300520c800a0956d0009808005cb019480801c4aaac8010408824d1000040808e,
  0x802c81086b0c800681b078005a25ad1400be08007d30062e88090080085d003bb8806208012b90732dc800a080095500b8208030080001d4b6900808c01b7d8002a0e161400e808267400ae0800dd5094a58806e08015cd026c4481ae08006d3002f1080d80813a6b000180801a0801b9d01214c80fc0802cef000bec800c080b31d00191c802e080103f1838a0807a0c4394007808a3e4300005c831608000a7043b3081c4083e05f0000b8801201d7940058b281bc00264305b8001608004251348a4801e27204000660800b29004ecc80440802add00d19c805e08083ff001e3080260bb3b4f0000048076246738005c080189d0070c08088080116f000d5080e6081edbd00162480ac21a32c00983418340082023cb8008c081531d000d40801c080004708af488014771be0004624f3240032080044f4fb050814e0800c610053dc80500504ac001008001bbcfd71c803014595c0084,
  0x1e304000a0800199080061100a369007e080001f08001a55e7335003c092770f00000c801e08005fb5c038880600800dcd009a08801408004ff018a408018547a50002408001f339c5788046080281b00bd54803808003a908de148096a573a0004e027bfc00220800409080078b0048c1007801c5f0000601b66c007a0b6d50028c147c180110086804d000058800a1cee4c003c1ab6ec0012080006d02afd8803008014d50d3338806c080065500453080d8269a00045214d124000a080a44d007ff880020800c41920254803a818df00018081f0370002a0800608090e9001a04806c53ef14002c0800f5300417480240c31107000004801e0800d210023e0805208016af20b1c48012094ab8003827baf80088080010d02d078802c0840ded0001c0801808f6300024211cd80018037468037c08003291bed608014080150530ab88801c0800095064a40800c0800e2f07c12880122e7ff40038,
  0x6edb4026a080803f0028508008080025f01ee20806a050dcc00b401c56c000602c358004408015410011b080ba08009430021048024ca6a0c0028096b7c0002083816b0001c0801205a2e400723032a800f40801cf316f2908354080062b06fd3880180806c050012d88026c294340048084b80b000044801e080106904c06080300800fb5001300800609058c0018080081500388c817e019908020408018b921714082460b2bb4004e080b91d008778805008000c7364c78801cd0e9c0006608001916820a480800805d310012c4802e0802f290445c880383388a80030042aa80024080335f007280801c08002411a2f3880382923280006019a2c00585a7f2c00140497d400d0b52bc4001e0800e71127c0880bc081c14b001a2080b408000e3305948805208058b500189c804a1cfd0004deba6954002c0802cb3000d64804e03425002b2,
  0x39f47c00040410ac004408003f554fb74801208008a50044c0801c04f428002a26712c002a08009f70089a0802a08631e500018c80b4100009d1949f480740800dff0022c4804e0806f9b0009a080520844d9100003c8036a7c0d0002c08419ed0003688016081311500021c805c09424400825721900098080060d002ba080a674aedc00fc0818b350000fc801208001af0f0bb883ba080017f00a9bc83c608000e91437788062537914000c25001c009a1c97b800080be7380006c0838c00780c24f8b00000480665f9e70003605c7f400308a521c003c01e88c0064080199301b45c805a080a5fb000630802a1df064001a08023530b993880480804a6b001af88060282088001608330850006cc8018080082104aa3c809e08003b3062920804605f6dc00140269fc00342e10c40006100005911f418800203710c00d2080161902dc108226,
  0x80003b08000b5a40b5100180801b3103672080320311a400460801807000930801259bb9c008a080015105af7880902790a800421f14cc00441b49ac001e5a80f000040800617006138803095e728003208015f70035fc808a2efa5002aa0328d4030208000538b37d884420840ab900003c802a08023ad0006c08044080049300d228801628443c000208021130021f8801808050930124d880040800c0b00d3b0802a08001cd080037702979d0026161fb0000c080134f016a788046080019907ad24801208068bd00355880021b2b04002e078e88003281ead4002a0996b9500001080a2bbde9400ae0805e5702aeb0806a080002f080065305c03500bc0802a6502100480460804e17024a98805608003b90045dc80661bd960030c08255ef00066885940c3a60000a0ab654000207a968000a080fc6d0001a480ae079ae800082513c8004626b854004215bcb80002,
  0x895b40001c080202900382880120800b5104194c8030080ab19000e7c800617edb80036080044911a21c80900d0824004e0802b27004830808cb14928003408190bb00045083480800443423540818228ad7400c401a664005a080096b2aca80802613090400120969b0004001dfd001bc09907800060755c400e42a6bac003813a5ac001806cf44004e092e78001e7bf8540096080001d08001a53341e10046d4ca2400a2081e089000570801208030fb001af4801e0800409028f50803008061cd01cbf08050080094d00341080880802905000660800e027c94007e0812689003f88801808009f7bf1e78800c019f00004e0800a9f0850e48036050df800340d7bb0010a03ec7403180801bd91ee88482941417f40010080122b031fbc81d00f185c008a0800949027fb0803a080011b08005c901d0950006069810000e0803bb70034f48052,
  0x1bcfc0000e082945900019480420ae4a000100801b91033a808008048310007608026ef0129e480120bd960005401f818003c08024d90009c0804808efc530000308078042b4000141f9d380040081523b00220880c0038bf800200804a7d0003888052153c24006208049d3000ad0808a08c72410000148078081567f0011e4801c0801ab906e9ac8048088a86900003c803008006fd001fec82d60801619004db880ba54da94004a3cbb10017a01e96401960802cdb002190803e02b69c00d604807800781135680054080011b6ce97080c296deac001e028390003a080bdbb007ecc801e080009d019140801415236800041d991000620800175186ed4802a08a1623000038812602378c00d208006a1004168810e0801e010107a480de082d5e700037080960ad3cc00a212974000164f6af4005417a4ec002a066558002c,
  0x801e170ece808132080384702d1bc80540a5c0c001a080010d056b4080ba08007c309de0480120812d910014988036081d95300030480e40c9284005e0ab618059007d7b801cc524a0000320804e190004ac800c2c95fc000a080087157aad0801e0803d6f003ffc801e1a0748000e62c69c001ec5d5200010080163d0043808008089f28900007080060801b7f00766c803c0f02fc006c08014cb0490f481240802d3b00150c801a0808df50002f88070080153d0bb9c880440802b6d014a50800ada387400480884a7f000084801a0802f6f009bd880040800dd31dbb30800c08005fb00e2388072065b2c0018c69204000238e2e0003c027cf80010b1118800bc0800f17037d908024080181d000d788042819c8c026a08004693805f08600080421f0069b080ba5b88bc001e080dd5f001040800a01a25c000c79fcec003807b3bc002e20e5480144,
  0x80076d00d530803c0427080068065be800f608142b5001dbc802e06e10005961be8cc0006564578000c5a1750000c4171d8001011d168009e9bc62c00280838de9000114801a0800a67019108801c07368000489faad000080801567216020803c01d7f800a2029bac01d40805413000e6c80580803a27004e0c8030080821f00ea84800c02961c002a080ba0d001800803c080003b080041b07de09007e08126590041f4800e08010a32bb35080b2100004f08000a7030e1d0026080009502344080400d83c0005a0800c951211f48026630c4001ae33822c000c3adf34006c080541900038480b60801349105a488016aa6b2c0054080202d000ad48050080031d08003a101f78d00a00541d4005c71af340004080512502022c809e2235680096080155f09168480dc08039ef0004148012705b7000140220d80004080064d543360801208014bd0027b4807e,
  0x800e5d2624948066084a380008072878002e5ecd04013222c96804f408038b70089c0828813c8100058086b800060080210d02d0c0803253bab4003a081a5df0007c8805c0bd0d000760800fe92be57c80060db048003e02c524003a08002cf014e688002080103d0126c4801826953c004007d964001844391c00740409c4000a30b56800540819675000fc08038081afe700173080fc085b375000118801c080040908004e100d9e100020804d410010548082080864d000438804e350acc001a0824b47000088820808000df0fd068804a0e86240018067454001055872c0096094d52900001880780802bbd046e48801a2b8cf4000a08053f50003f0804408058b502bac8801c3dc4d0005a080004931f704c1a4043224019208003b30052b08132080005307557c8068093d0390000348016080002f0a6bf0801a081460f0000dc801808027b90ee1e4805e,
  0x800dd3007adc80c201e35000e208061b50002c480c0080001f1ece7c80ae0800347523170801403bab8001e0824feb0009148010085305100030c8012650448006e01d21c0006080061f03338080c4080026b08df18802a08192470007d4803e080ffa9002938801804c648002e4bab9c00620873f4f000088800c08004cd05bfc080dc2fea2802ea080227f10f8ec801e08004bd00ac5884600803c85068bc8803209770c00580800301007d0480ae08006cd339c78800c0806b75004b3080240d37e80014148fc000462d506400260802dd30707a880188a96b800ac08136330002a080180d8390000607368c000e01a548004606efc4001808001d3278c9480060803f3b010d4080020800b0303a5ac801805389400a80839563000664806a020fe800b00801b371f7848804c02a5d0001803294000060896fc700003c8002058f3000dc928338005a,
  0x1ae864001ccc3bf4001a08006d308ed208088080005308000950bfb51001219898400623bbac8008a06a78c001812319c000604d1b80108080835d003a1880529e12ac0042080059f00cc60802c0801849001f88807e080187f01ce44803a08002bd00f0d88068634f78000a097ce7b00000c80da163dc0003008028f70017e080480d1330001e08000132d9a9c80540849385000254804208006a3007918806c1d3db0000c080095500f0c880120806dcd00220480280806a4b00d074808c0801f1b000ed480ac080343704a844804e0800517002dd8806809fc9800c40822f91000ba080ea08005770473648198028b54047403e5440008080b8c70053e4802ed56708000808086d10002788012080146b001694802a7ab940003a089ae9b00003c8030080010700e2ec800e45f11000781ff2e0000608b19c001e080020b07b1e8802408011fb0046d0807e0804b0d0016e480d0,
  0x1ac5480036080045d125ef480547d4644000a081d93f00018080240804859001c08801a080033d03f28c804057822c0012080109d129d2080440804efb000578830c08003f502ecc0864e02cc84001010a00400086dda4c0040080049d03f4a4801a272ec0000a08099f100462c80aa0b49080034031fb0000e08097eb00833c801c0c4c4400b608000bf0369d0800a080ad3f0039b480148c0ef4002e08000e90a87c88008084bb21000068802a08000a70b11ac802208246550006f080120800d8d19cf14800c16aeec006e08003710d3918801808069e3000f68801003850800360801c1900321c8006080580f015330800605b3ec0012080138103d32080180800e2102d8d08020089fd1300007080ee76a6340002424e50004208001cd124f1c801625902001ce07a61c0306705fd803425bd004000c3b250c00860baf70001e0820eb700079c8024,
  0x8074b100e6cc80604d74cc004007a12400023a50980018086bfff000128800ac4c0ec005a0819d9b0002408080b686c0000a0407ac003008001eb018984802a072018000c08000bf04cf20804a08135310000f480a008082df00dc748006066d8000ea080009711cc34801e01ba50000c0e0bc8002a14f124003e08001191bcb08802208016b501d88c804805553c0170080100f48793c804007767c0066020ef800f008035e7016bd8826a46b3fc001a08050030008608024080045500a47880be1a3514000608004ff01e2d0801419b7e8001808001fd162c88804e08c287f000034801601b27001bc08890e10000d883261632c400542b8764001e088201500008880520800125224034800808011810019248022083f887000090800264a6fc0006080277f0505008064ac88e8001408086090075d080220215f4008008f4640012,
  0x80edd70052248006d62088005a08267ef0001b480ca0800a215173e0805a080037700729c81a40801bd1074874819e0aebb80030084a8c700004880924263f4005e080092f01c848801ad18b94001808005ad06ad44800c082c3bf000b24800608012231036a08004100004f0484f8803801a9780036080011b024224810008218b1000294802a08217f9000798801a0c8e6c001eaac708001e092995500004480540cc423900000480340802ee7003d5c83a20ebbd802ba0800e5907f69c80a808581410000648028080c27b0003fc800e2a2188005e0803347000b4c802002464401a486971400700800d4f2d7c5c80961aaf48001e080a12f0019ec80020804b13000338802408301250000a080463550d40002022ed0001007c7100020080004f0522108064a791a8000c0800b2900363080500800371005c508084021a78002208003f100be5c8024080102b01182c82360815f43000370853a,
  0x80335b06f030800e080214102a7b4802208239d70006308020080011b03fd10802408002a5005ac880344a4d200012080079f2054f480909370d400147f4ac4001ebe4168002e24cd2c00a8080747b0132e4805c080401b03be34805a02dbe00054d243e8000a0efd24008a01d190007808006854976a080c008000895f0b20803801b3500136043e5400f0080169f000c6c804e235098006808001c908003cb01973902e60d58dc021668bec003ce43da2c00060800067080033d09c9e900180801cb5004648801657f92400860800a7f00193080401c65900020080a6bb0002f0801c09dd8800080800bfb3d3ad8808408873a9000020803a02a60c0044080009d122f6c801029f454009c0801c9906426c80860813f0d00134080182709100006080420700a9ac801c05421c021e08005f39ef69080ba08044d701502c80d6080015d08003f100acb101b6080090507728c80c8,
  0x8003d70ee0f8806c01b3f00032080023b00b734800c0801a2f00482c804808072fd0002848072166ae0003c0803a6d00de8880043aab20005a03f93c00d210ce4800020da6b400365fb46800240801127004df0801c33cf1800140803b7b013e50801e042ba4005202dbd0018c080009701777885be0809929000fb4810408003d1003a8480340800acf003edc801eb1f2d000e4100c98003208052ab02114c800408022850217d4800e0809025000700801e080127d00121c801e5fe19800180224d800061895e40006c1c0c0002e541794006604ffc8001a0804e5f00a54c80ae080eea30003388082080025900771c8020118e34000a08003a90bceb08012080051b00321c8006080003d080043f0a9201002c0800ec341e9a880840805df101b6a082ca08002dd301d2c80d2650e4800a0049848003c1b93f001d01a5a3003dcb812f80054,
  0x80013900cb70800240e71c007e080371b0053b080be01cd94012688cde800f0081d5ff0004c8800808273f10008488022520bb4006e0819c930003688012020a7c003a080125f05af0080080800fb50998b080160ffc6c01342d1e5c02be6b80a00334149268003c0294000068b3c390003c0843d830003b8800601bddc006c0695840004080143b19bb4c80320589b80046026004005a036108007808039fb00088880ce01affc003c0800305005b1c8048024a04002a08af40000c061c48004c8adef000180801a5101a7608050080020914ef408082080024b05c21480ba084558004408003d106b2c0800c0800a3150c28880fa1734b40044075dac00820a91e801ce082f9e300012c8050080e471001c0c807608031ff004500849e068d6c002a08023dd0008d0813408003ad03761880180800989db17c88058,
  0x801fe7035fac80020800a1304b5f8803c0863e0003a1a6b5c0008080871d00af1c8054080075725c85c801c0803feb0015548044080083301f76c82580975440082048d80016a0800653003fac800c04c8d4002408620630000bc800a080403f004e18800c0803929012a208002086b993000214800c080f0470006648030a854ec001e08250730003c8801608002e71194e4800e08008830089608036408e5c003004342c0094081fd5f00018c84520800be10216f8819608000e3080011503ad7d000c082d2e10000e48030080059f0051cc80480800d010f8f048030080298700d50c803c080045d0a599c80021a16f80048095408000a0816c2d0000fc80c6086a9ab00004881f408152a5000220803c08037a3004438804213e6d40036736b28006608000a7034dcc809a08008bf2b0f0882180800a7b0050a88024080018508ea8080300800de53cc4608088080019907dc108036029cf4000203e12000de28a734003a,
  0x86457f0000e0801c080151704f338800218985c00042aa7f4001a0c6a28001813da38001e16a4ac00c40a568400da5d38000010082e5010004e0802c080607900597881240f4440000e2218cc007e08055ed00051882ca0a1b2401da0800059080015d028ee10174080004704d13880420568240070808bfc001203bd30000c1efe5800421779fc00020703f00028290b80002a08218b70009e4801e0807c37002b50800608055b70015b48054080187f000bac80b001e46c002e08044ad006d8080721f257c02702111f4009e080028d24ec80801c081019f0013c880240800d0f03e10080bcbbec5800428b916c005a09df81b00001080280d38000018082b19300015080020760f4003a5452f8009c07cb600162058cbc02d808003d71a43ac800a081f73300043880180800af100289880900800e211321c88156,
  0x80499702141c802208009ad013440800810331000ac35e15800ae0800c950e27f480a45d439c001209ba5000340800481b5dfe8802a02bf440006502d28000c01bab0003208000c70adb64801e777d3000a6080374f063e9480060800a81bfe908809c0807d3b01860080200806209004dc08034080057707a3b8807e08219f10004748008a45214002e0804465000810800808029a10210e0812401f188003c89e3e0003008005a7217ec0801e9aa544000c09938ad00000c801a08000973b8648805e080049311febc8006665fd0003e080ed2f001ad4800a06d6e0007a0c95e9f000004803a0f7c9800440d859002506bfd30001408034f100690880160806ff50004448126080021d00945084f806edc000200807dcb015980803a07f1ac001803cc3c003c033f3c002c1a5c9c002e08007c3d68e70805a112a1c00265d0bf00048,
  0x22e27c0002080085905f3d8803c53ec40001e08010c101f33c8040215e5c00420803c01053880804408033d301a3c8803c049780004608000df0b88fc80421aacf0001a0988840006080110b001db0803608008cb005c0c806008012370d7294800414f81400b40800eef0638dc80120803847009cf081b80802f450aba0080b40800a3d0257a88232080303b0153b4809206f95004b00800251080027703aed100c608011ef000fbc802e08046c70162a8806c1cf77000561ec4b4002250520000020803ea10045dc80043d263c001a067cc0002e080075701c14c8068080cf070029448022119550003608008dd3b6e2c811405504400fc8cfeec003c0800b1b0111fc800e0988d0002217ca0c001a0800bf5004b98808a080ed6500013c808803252c009024eb14023c316e5c00ea0800b9303203880be0801d3f017a6c808c071fbc00f608002a51e8d588312,
  0xa091a00072081e4250014ac801838ca54001e08000e306a35080aa08030590438f4801005fa5400fe08040a301d0e08022080b477006f9c803cb0345400560b52e8f000008804203908c004e05e4f8000a01e984024e0cbd9800a8c80ac801ec08023f300f100802401a908008e08011632cffc480cc082f53700008480060805fe30074b880180801aff0019388024080005904308080660c05dc01ac08010b104a2048120080083f0921d480820815265000558800e0803cdd0008bc80160819d29000510804e51597c00080832e09000064803006fcec0064dae26c0014081254b001ea480100805e2700207c800e08044ab001228800613420c00040803dc1000d8c807e080e43b001728804eccb81400a206469800e40803ec30004e082c4c812e80068166a3800c402c10003ae54d6bc003c0800b110ace848026081426100032080400808ad10002a08012,
  0x80ef45000a948090044c0c000a0b30a0006e01ab54003408019ab000fb4805c0800ddb1efa1c8048080950900451c80960e70e8015a0884db700012c809808005d50183748420082966f000af480041ce99c002408002574071cc800203f610001c03a4280002106d3c00347c118400144dd6dc02c8026c4c00424c6ad000180800043080062b04422100329f020c0022540798002c080151f0042a0804c083ffbf0001988048120a98008a08005fb036f54819e12b3b8000c30fdb0005049829000ae0506fc002a02120000227e795c002c0e196400401e2e5c0096080009d0b92c88006080696b000d2c80180895b9300006c80080800acf0ce504808a0800653a81438803468aab0018e080016704118c8174080179b00ff6480480457ac003a0822b8f00016883aa080675b00302c80de0805deb00165880780809f7d003fe88064,
  0x16bfac001c0800e2f06867c807e23b0f80030080035f0583c882e408005650047b0821c16b80802fa07e73c00282aa1f400180251c4002402db9400140810f7500037480100800241217c44801e0eca18000c036a2000480802cb7008af08012081150700018c800808004cf0178cc803a084c061000108801808000bf6e82a8800c347460001e0800ad90570b480120825f1500030080322b969c00421cc49800400807361000738803c08000530406208008080169f1ba0d080705ce890012c02a97801041ab550026e0814e75000804801a08000b3572240802a36d324004608025ab0026a0803829bff000e854c720012265fedc000a08008e900e358804e019c1400d2080eab9000108808408001df014a008126c49cec00c8061e1c002208000e904c920801a4faa7c0010110454009e021d70002808000430f18008056,
  0x80135d134d2881ae0f5cac00240800bdd3283d48024080017b1262f4806e067ed0003a080927500024c800208055e7005b188018060b4800c6080d14100032c80ee0a82a00026080e1010009a48054080286100133480300ba3c4003a080c72d0004c880360801885008d9c8044080017f0e0bb48028082794008a08019450097808020cca2400028080002b08000351b5fd1402005d01000a85b6b200040c682e0005a09aaf4019a0803b5300b2d8810208db787000044835a080079d009ec0821408945fd0000188042080b26900714c800c080223900bd24802008006fb3f30ac80120805a0100ffc8807608002dd138a14801808004271b627c80d2ce1c48004253634c001a08002b31dffe0800a080076d00bcdc806808e1aa300002c81080800f5b00798480480800ef9006bb4800a08001cf2d4698803c083959b000330803c08071c900097880120800aed00152480300558840020080215b0008e481b008001fd27dd2c8114,
  0x3c5984001c080085f00279c801e0800853027c9080180800b5707c68080249b6478000e0806179000bfc8036080cb9900013080e2080008b06681c80080802b3d00594480b4019c2400ca081075d000de0818c08bc6800d22518a404b062e83c000c03132c0014860f84000c08021a103b014804008007eb11b59c809808001bb01061c801608ca30001a9bd8140036051050001209addff000014803a0801105003828804a0898623000044804608155f50003d880422561ac0066081da610007f8802008010b10064d88060080106936f33880827597bc002a085220d0000f0808c068fd8002a08018070051d480121aa400005808010250ab93080680800b11003580804838b8b0001e9f1eac00900826a950000d48046080b6470001c880a2d09ecc00c64471c8000603a11c001402d56c003a08006d90034b0803808001af02f5608258052cf003fc,
  0x5c47e4006405f3c400260b0ea0018a0810903000bdc801a08013ed004fd8866a0801387006c24801a0800c5b001d90800409dc57b00001880320df6b4001208000650fde8080400804f6d01a7008012080006708520c801a080016f0609e880181382a8017a080013d00fd0c804e8133f800880892b750000a880060e10b40014080082300251c80284168740030080040f17949c80c20a1f5000421d4ab40046195ae000a408013d900134880b208000fb092acc8018080018504bd44800608002090071e880141af63000e80828a0900048081860816375000324824605e848025e08000490e80bc808a01b408008c08136ab000100803c02a5c80048080327b03dbf8803008015cd002ee880780ad488004808000fb01529880360f06c40042047d880012080309100b5b4808808021970b62bc803c0a605bd00000c802c11267c007091968c0086080443b0437f8808a,
  0x8000e9422dfc83f017f184014a08002a511dae08260c09c2000187be470007c0802069004578804811f7d800080805aef0008088022038b8c001a0468e00018acd11000160803659000c24801448391c0042080485501295880180196d80040080204d0815b880a2080348b00675c800e080052901c1f8801e080bd4f000614806008002a1043d8c800a08003730176888086080040962e8f480b801fb3c016403d7b40792080127300ed50806c077b28000cb0cba0003a080015d0277a4801408000bf08000df40a70500040a1eec000e730ee0000408005d11b1a888042080247d000aa4801e082bbaf0000d88072080052f304b6c80260804e95003ea8802a1d156c0034188c34009e04433000309c5810006c0800f2517d098800ccac4200082080107b1283c480300a1971b00000c8018080103f001f5c80120800871025e188030656118002402c1c00026,
  0x800905160398801407d300007c0805683000b28807a12569c008e080c7bd005838801e078c54002030cafc001c0800ffb064404800c23d90c001e080035f0120f080240808f99005118800c5f61f00056083cbcb00010c8006081b3310002c8804c08003d74c7340804e08002590800517007ac5001801f07400baa29300007a08071cb00071c80360813fdb00026080c408036f706925880122c8e0c07aa08007f7020ee0803e07586c0012be9600001e061f1c001e0800f170c40b880180a3a38001208001c108003a10222ed4030080522700242c801c023c04004208029210006a8805a08007c3052284800608021730156a8800c06a140001a080a2790005248046080e177004980801a08018770a294c80c60f2ec0004c4b55f8005405d180001445ae380016080247f079c8c800e0800373007ab0800643258c004e080293f001c1881cc080006108000df0369f1000c0aa74800d2,
  0x19d94003c080062b010e84802c3a100c00f6080d4ab00383080d2080a5a30015ec809c582e7401600800cfb069b34801a08010851dc620807010000078b38008030716520003e0800685295aa4801e3fd388003c08013070423b080b80800bf504b900804e08001e706c81c8210080305902349c801208001c908002650532e103f2082ed2f00013c801608601000180802da9024ba0808c131798003c072a90000a0805d4f019d7c80ae0800a392d2be0802a03b394000208000830217b880101e05e8000eda54a4000c5a908c00060804ded000a78803c08000ad0380908048303920003c0804291000388802402a5200088080007f05a9f0813a08014330ccafc8672082b495000b08809008003b34e6fb8803a2392a4006eb7ef080004391c800062080285d080fec802a27d138004c0806c65000870801208005ad00a464801e080045d003b70801808004490033c080060a5dec0006,
  0x80206500207085840802e190357c88162c57cbc002803c4bc00304d4534005661dc3800ac0800565002c1080080800ce313e22080520808c39000294801e08021c701dc408032080346900067c805a04fc1800160228fc003c080085100633c8056879b9800061ef39400ee08014d50133b08008676e20008e0bc94c00e4b7a23c04ec08000350acd6480120a368000ea39b79c01f208005ad0e7b5880300805c1d015ee8802c0809ba70003d08048080075785508080288e6cb0001408028f709d048800a080042700525c801e0803d97005598803c0818f55002340806e08023f30d76d48030020074001e1de898003a08047bf00290480c608007790024a88002080008b09e2dc801808012d1262c5480280703a400680801f0f07ce4c806a13c6e0006e08122b30002fc8118080095f09983480620814779001f70805a0808eab000d64810c080006703708c8054d607c40078,
  0x3c64400821d572800b00858e25000038801c08000fb0dfb30801e16cbfc00620beeb0004e131b6c000a028b60001a081ce7f000b3c8022080025100a8188018081418300076880420800685018744801e0821745001128802a3483fc00260802ecd0385e880840800623426530800c08059d100482880480810049001468808201d91c018e0800b1b08e1a884ce5892dc024084c8ec003408025cf005eec80bc11fdec00220800125b25df880a808003b358b1c8805a04ffec00200261ac00460801639183ac8800c12d020006c080047f05ede8801a080907300039480282bcfec0018029d3c00440ba874001e070df000a008000970cb9d080120830a4f000234808c024974002801be940072db7ce0004e0803fd300b07c805a08000b301f77080088d3ac0000a0801697001dac805cac897400ca0801675001aa080bc0e1fc8001c,
  0x80045d053160803218c78400520217f80024080100354369080680800c070020c0801c1e4e4801bc247410003208041e700541c8090080962f00236c8046219f0001a60800e6b04fdbc804e08000c71935c88046080011901ae2c815e08300e500007080a00800dfd015c90803e09e23c002a0800c9500d9c08120080c88f000c808070080046332e0e080329d3b340082286188005a08015831181ac802a080332b0012f0815e0c0b4401c008007b510661480320eb450005a7b91cc021c080696500095c80c408340c000c080050b0dbb6480780862d710000b4801808025ab026a6c800e07ae88000c085509300005080a20802627045b5c822208001cf60f098814a45a9dc002208012470637b08020d59190000a08006bb004224805a475cc80014061f60003a08002590b607c802a04501802f408007bb065310805a73dafc01b208059f30012588028026bf8000e,
  0x33324006208043a90005208060080055105e72080c408167802ba0801f390017548054a5576400066da410001e080051b005d44802208000c108b2f08008080014b282620802a08013430807bc80ca087374d0000488056ca286c003caed79c004008048cd015ef48060280000531374c80a808011c304b75c803c0800ceb0b174481500c71c402b840cb6c004eae2be0001a2ddcf4001e0800d850038b0801e11049401cc080031303d074822a080048b06e22881a4a97480002a028fdc002a40d9c8001e57f40c001208000c503db58801e0208dc000a1ff3380036080521500804c80b47444bc002408012292739cc805051c7b400127bffb800f6095ea9700001c801c02928c003c08007510159e4800808008bd119644801e047ea000d0263940005c0ef3a8014a08000250e3774805e16ca2802400819d21001428812c,
  0x809c67000480801e04200c003021daac003208ab8001865a0d24000a4168e000560800dcd004ef48028249b94025824f33c0006026cb800cc5669d0002008007090c5990800c08001fd09923880a8188738001e080246b000e74806c0802e07001b348006075298002817314800cc056160031a9241e401480dec2400660800c410032d080422ab10c006608000fb08001e704d581002c4d8b38000604310c00540805ebb0073c4805813d1cc00020248c000280e7e70007e0810e8f0001a480669c57180014080dc490038808160080051161eb408104949ce801481ad31800020800bf500baec801208001a3499400807e08064c900c284801e0800647002fc8802e3f1df4005608005810800c083d23ac054002a020eb8004004480800543d6b60000c080232f00f5288078168f78005a,
  0x43e6c00c2180af0000c0805597028df88040c7435801b23e495c02e043b12c00484d522400900800607008ff483f20800bcf0af06080cc451c480010482598001a08192e50002bc801e09471ff000028800c0813b0b0000e0800c4fd4e8000408000b308001150183c1007e0800b990022448060080138b0015548054082d65b00005480060800fad0098d0800c087df8003208096e5001afc801c15408c00140cb804005e08011c50201d880380800683027da8801e06d7cc001e08005e700ac30800a0800049080004f0422350084080a715000edc806e14d068031810d19800e208030bf0071348012080b3cb0006c0801e096264009008011590132848014080075700d27c801033b6c400b60806b59000b9080280800745085f20806ecc73c40304080384b02b68c80b408108a70000fc80422df330003e0f97cc001e04ad080124080205f036f30801a039784002e,
  0x821d330010fc80de080017f08009f50094c1007208005bf02477c8198080049d212524808a049778008a0398d4002e0808ce900a03880782ab7d8003608000df09acd4804801bbac004e70cf20000e02934400128a84a0001608009d90b729480a806f32400c609dc0800380b9f98021c080333500697081a8084e23f000060800c100004f0390a88048080118300f738806c08008bd016260802a080570b00063c801208ce5e7000078801408007b54b9c40800a01ba44039863219400e806e664009c09300c008c2d9dcc00606b6dac003aa42788005608189f5000fa4803c77b93c00a00807a570004a4807ebe738800fe6ae16400363f0920019808002dd012c5080ca1c407c000c083715d000084800e0805903000328804603a17c001a081d98d0002688018080353300125880040839c890001508030477cf0004aa680640004,
  0x80274d026d7c81ce0802851001f0080fa0800191080022302a29500b608027c50011e0804608052e50002ac8042080042d1533308134083521300018880104eeec80072080051101029c805408196bb00093c81220c80180034b72b50006c0804f07000918802022cd480018282a2800cc073f700028080003b080049310296100980803daf003b50813608002f902b37481aa08023ad001d10805a2bf23c002c0815fc5001e7c800601a608001808573800c6080465d00e0e4813606f69001ec083848b0005b880ba0803419006b1c8068080049300310c80120f74b0000a08012b30221c4805c08cf2ad00004c801c080020910ce84802008008c3741c1480600cb9e4002a081c5df001b88800670289c001001982401ee080011501f57082dc08001d308008e9008ae900522b9ca400080800ad90029cc805a7aec70002208064ab00027c8018083f77f000054801a0801a5101b92880d608005db200a3c8018080038b14253c8218,
  0x5b46e8001a6c1ce40058303a44004e080001f085818803c445f2000fc05cec8007a596a1c0202277350002aa1d63c0002082301b0000f8803a080122b00155480120800f252aa20080aa08018b901038481d8080006b8e88ac801809c505900000c84d40801dc5000d5c800e031aa800540800161035ce0800408fe82500001880300856065000078801e0800259022254803e13ef40000c080059930dd788028081edbd000108807808009f5003b5880080813faf0011d880c6110f440004080150512dac480140800191023df4804e08000650230808048094e40b0000108186080467b00d4a480580bce5c001a080094f006d0080702dd3e000fc46d928000c3d17300068a31a40002a0800db707e1e4803a01e198001a08006d303cd3c800403be140014080035b0f39c480527799d0013e08000c50227c4817607f978000c0802d070021b0810008100f10040b080aa,
  0xedc380016086cb5f00006c80020432c8004e3bd98c005ab05708001c01e6900044101d380046080028d01e954800602b4700050060df000c60801675005a74804809b47c005408080c900126480420801c4b01f4d8804024c61800061e97ec0038315934007c08053ef0351b480681281f4007c63f23400504fbd0401ce076df003840c4e3800583a198801e8080017b75fc38804602ac9c008608008bd064790802408ca091000028801c0441f0001e080aec500018c800e080089b0387888016039c5400a80810d630017f4802a080023b08d8b880420222cc0068080008308000c502509d00540b1b3c001010b3e400262e4da0000a0800a63273e4c801e7ede30006e81c6ec00a00800e1d39f2f480420811461001e90803c814c08004850f6b8000c080543b0012f0801e080164500156c807e,
  0x28a1000222088dd6900002480a82c13b4001a0800df3026c48801601dc040062c4f35800480803565035458803623744c0042040268002a12b2e40006080664d01604880040800a8b0061e0802aab6504001e08006fd11ae7080ce03cab402dc5185dc01740803b23015f64809008017ff0dd4bc801e08001cf00af48804c08175490004e080680801615000f70828608000c5080033d06cef500361f1b380054c94350001a0814e5d0000c4803c0802135000cdc8016080100311ef68802cafc780002e08001bb00b1e4802a0bd0300128095f8000520802bcd014e748032080004908000836b4389007c0815b7700318080e40801051001848808c08033ad00b8a08088417f90030608001370106d4804431395400ae01d360001e080393d000acc80a0080a351003744801a514ff0002a0807dad00551c809608005950028d080dc35bc98022e08001190350348036080254b0012f08074,
  0x1055a002dc080007f08002c506c37900aa080033507021c80d008087c70098c480840815b47001c4480a408004554253d480be08039dd024f4880ba02778c005614cdc8000cc5f4d0004e145654000c08020b10007b480100800a490034148036023a300062080218503ee0481560800a1388b28080dc20c058010409293fd000040801209df94003a080754d0013c8803c0800a635f51d0803808003f547f0c0806c0803071005c68801232963c038ecd363800660359c4003209c4180084087e3530000b080580810c8100084081ec0801231013f6880140211c000240879f9700002880820616d4000208000951c6e10806c080d37b000118801c0335a000063f5c1c000e0808ddf001708802808001f73e245880ce0f58dc00d60f972000b408d12df000018801e080007f40e2c48092030248029208011a100228c81ac0800377017494800a087f78008c08001f70e58d08058,
  0xcf6ea0004e080008301f554803c49d964005a080030102e3388170082c85100015880ae3d172c01ec01ee0c001008003f106b3648066096948004e019f1400540e2a1c00a8080430f00063c800603133800b608052c700044c80be4c923000300463b000780295800054031c080006b887bc0018080db1d00537c8008080051500341c800a0453a8000c0800b47023ca0809c0801aab004d888074026a4001180800e1d4aee90809c0807507000528803009c9a8002c19b460004206c3740048080060700788c80f008005bf0165448058080024b00a0a4801e1000035043a4080060863ded0000848018ce3e44001e903ca800780e9748004208000671a4894802607259800a6080232f01a064805a1a8518006808196550003c8820e0aa214001a2fc2e800600385b800280800241016c3880440fc37000b8,
  0x8000e5012da0806c2f216800c608001c104b80c800c194d8c008a080130d021070814a08011a12a263c800a0817281000348804a084931f0000bc81803352cc0064132bdc001e080018d010fb0801e0800ffb03e6c48024245b2c004205a52800200800cf10f47388030080015d080039702901901ba080002b0bb1dc850a0800107063c6080120c3294000c080115f2b65fc80020803a6d0010608054080055d0b59888010083c67d0001088026308e9400a8040a2401ea702a38011a0807271001e0c803808370f30001e48018080214f0016048010080003b080006d0ad8ed0098080050911551c8040118b6c00080800257080025f06a19d001c080e95f0049d4800e08004a903a0608006640eec0252080064904d4708078d6b040007614133c003e0802479037a08806c08006b904fa00808a0800241080037101bc4d00840d396c00b4158fe400b403fb440042080ec4d00083080160801fa5077484806c0d65e40036,
  0x8008c30135f082300816fa9000170801608082250035ac80f206d000007e08852cb00004c80e267fa4000380264d0002808005e7002580800c05f328001a0801ac9001a848040080e35100081c802a1120e0008c0b889800060a25fd10000148072080113938f0d880a0433f98004e040d3400f2080993b0002788676b337fc00e6080044f08005a7006e61000c08000e93bd698803a3398f4000c1111ec003c080bb090001a4803c9ce7e400080809829003d8480701fdc7c0002083e8310002688042420e4400540810e1d000ddc802ed6677000021000029309094c02806c624000e083a50b0000e0806002d46000307c0fc0006a080074b003d4481320805243000bb880023e493400280cae6c00080803a4b002f44800a08023450496b080269855dc004c0a86cc0090a3a13c0192081f8ef00007881b6083a4510000cc80200800bcf003f3480ae,
  0x5abb80098080025f08004ff00ce0901c037c6980008080082701dcc8803601dd6400109fef640024080dab30014f480740802507000d848046080004908001390385e101200680a0014008011f5014de080dc6dd628002a08032170833c480140800e8701d074807861423400780801615000a3c804e0576b00072076c0c008e01977000421000017d4225481a6080359b000f2083363b9c6c002802064c0038028834003c080d9910003d4800a26a9a8000210fcf400ac19311c001e080684d01f0b080b481598800a40801a93011660802208000a70168fc802642329000d201f8c401363be5c0003608001bb08002c500d98d005408000250d8c9c801a0f71d800540802221028430805a73301c00d834c5dc006403d1ac001a022f10002201adb400420807a1100e08880de05b62c038408005fb01dc1c8044a2e2340076,
  0x8013ed0013a4802c14089c00220811a230020a080380ae850002408012b5003e988064080009708000c7078ea1001a0801f4b0036c480ac08005b313cb0c82ee6d8c18001208008c313b8348620450cdc004c0886b8500011480080800137221fe4808402d5d4001208002a100908080702ef56000186db510004a8344cc003a080fd99000528803008006fb012af8802c528610000a100024b01e39c800808032f90139ac806608001390c95c0800603f17c000a08063c1000ea0809c1e5e68007801d8680120080b309006e588044b07250001e0800c1101561c806c080b1a90002b48144081cbaf001984809486b08c000c08062ff000c0c80420800e8f002f1081d6069364016e0804a8103e308806a0800b1b0e0e5c81b208006f7105650809c08006b9283598802867d8380030117258001808000c119ff988350080e4550010188004ba05d0000e0804c0f0003ec806a0802cef0082e0809c,
  0x84d5a000820809bf9000c6c828808001251065fc80ae0822ac3001170810a1f2c3405220801f510a54e8802a080019903cea4801808016db1c85bc807e1863b800420810817001e8c801c8d6804005408c3dc002005095c00240801e0700ea748016080011505e680801a0922cb900002c80040800665003a1480120800137096d208048982ad0000c0e6e980038090ae0d00002880c09b18a800e208808c3000024802408075bb0004a480060801f8509669080c8080007f097220806608002b301ed1c846805701c01680801229001cfc80b80800101106adc816897d88c00140802da100c7cc8010080002b08001df1f4515006205375800220801d390b21dc800208004cf102820802e080254f000bf480184a4fb4004a07c6c000280278700056080b2ff00059c803608059ff01c5f880ac08000250d5c0080080803cf10004d080060805b870004ac80fa0800aed0062d0804299f4bc000e1cea10000a,
  0x800557005f008022080771d001674800605e8300008080023301a6e0804808015290054b080540800b51001898802808000471522f8808608043e1004214802204a988004204cd7c002c035e04000c08005f30028cc801c0744cc0020080018500ab44800a08018ad10e55881d40813fed000ea08050080153700a600803a080032905283c80860804de101448080120801741000d54801208005d50115588034080380b03687080742f8d78000a08045a301b384810e024ee8008c080094d0018a080ba25bd84056e08000c501a2b0802c0800b2d03ae3880162d594c012e0801069002a5080a01b28b0014c514ce80094080194502e2f080200800737002110800a79478400560801da710cd90801208009c71e7294802841e8fc0002080028d034a08804e080079f117adc802205d1c8002664909c000a08028bb0d0cc8805a080380500201c80f008120b3000384810e08078a10034088012082ab5f000ccc8002,
  0x80010d036948806c124920005a21d7c4002a080139d0045d88008114d48059a1924fc0102083096d00005080167c533c003c09174c0024047754000608019c7065418803608025ab01992c803608299e9000180802a0801d9f002dfc8008436e4c004c216e1c00380864921000044809008083a700d204830c08024850de66480060801b9100403080100808c5d0011d080268a8ac400040508ec0012088f6ff0000788018030888006c08021970007508008088da870000a081368748e40068080064d2c9d8c801008164f500012c800c0cdd94001e080299b008eb0803c0804e8b00082880a832e3f8000e340534000608006d363268080ea080114539fa24804c08001a308cb2c808a1a460002000f6e000012ba7b04060466ed6c003e049868005203b01c003e082baf300008880040336f0001801ec00003e39a43c0042,
  0x80230907d370800c080026b007ed8801e0800aa90072b4804283cbc800140814d31000130802a98a9a4005e08057d100036080380e6f50002a08013bb187984802e080004f050700805a84d77c00480801acf0c042c80fc07e4ec00020822e91000340806c084e14b0000f882a628a3fc001e9557e0000a080079f01485c800c02b164001408003f100829c80820800089190218810e8da17c00420803d210005b88048092ec801e225465c01180f798c03860800e5951932880120800599003544801c05814c002c08081a70043f4800408043250052ec805a080a4e10010c8800c08007cda15b30801208000590e0fdc80420800151051f48803808002bdce907880163b56bc0042080040f00a21880720800c313aa544802608253db0002f88052023d6c00300803f8b0203dc800e133948005e08004cd10fe54801a08060e9018328819807c1a80078080634300c6c8804e1eb20c000a,
  0x30400c00b20282a8002a080018d01830c819a0c5ea0000a5978ac005c01ba4c004e08000e9243c988118085cf9300019880740af160000a08024f5032ff4801e0801ff3009ed0803c0883980018080beb50005e8806208017e908a64c804608000490651a8802014b738006c08001bb014c80800c046238055c08006d333fb10802c080060d8230888046080102104f974801408015cd000c748006080268f003358802808732d9000048803c0800a75003db080187334a0000e09b024006419a12400c6080654d003b10826c080004708004c10ac28900300800925003ed880ea3b9284010205eba0005205322c00788ea394001e080cd150007b08066080594500060c800e083d50d00041880060851d40010080586f003e9480300804ce7005bec80c8082cce300016c800403830401e20800139148b80804608281d50009cc822a084331b0003a0837e5609e40016aaefc80024,
  0x8016db11fba8808208598790002c4805008000ad066c7c801e02f8e80070080020988e67880240803b7b0011d08126080069d01cadc801401fe94004250c558001c08591350002a0805601cbdc00188df2e4027c0800f5b0039ac815a080d1ff006c488408769fc80002081a0ad000b8480600803121000c1c80480856cbd0002d4805a0800dab019900801c080024102c268809602c31c003008001b169273c803c08096a700147c8066080052f00d54880489e56f8003c3fc75000de0800115017364801e0819c550012a8803808000e3040ee88012022774000408001df0086dc801e08561b300006080b61f99fc0096080025701724880f608003350678048012309608009c0802a8302a340807808296a7000430863c572fd8001c08005c90217e080240684d8002c080001d16720080360d0e64001017c2d4002cb8fd3c0016029a3000240817e33001f6880fc08037610014708032,
  0x191298007a08033a300d9fc80066631e8000a08285d300006c8042084a23f00003080b40e8638009008002391326d881080677e8061806dd88008408001b1054660802c080812f007da8805a6678ac001811695c00060838ec700015880240233f000041402380032080efc00040800b7b0084fc800c0800dff05d2ac80440e704400120801c330011f880520800fd9014b14809256ec1001da081bda90006dc801c068c04002c0805c6f000c7c80961206a00082080253104b9e4806e05e5400064080259d000be8800e02e0240028080031318a80c809c0fdecc001a08044ab0154a0809a08b6105000024801408006d932f83c84b408022a304431c803c068d0c002c05c97400a8080044508005b3008e950028080068307cca48018135fcc00240802203103ca4800e1873280018081d08100122881780800e7d72f1688152038c24000a08007cf1c56008014,
  0x80b3f90002a880220343ec001a041e600096080092b0035d4806c080453100c254843223e98800de080cdf100016c800a0bf148005a0804847029b5c8062134bf000461933bc0044250ea4003435528400a23856500014386908003007de18001681d70400060f8610000c080152522dda88030080010f08006d300f169000c053e200026081895500132480469f2748002a0801d950069fc801a0801e0703fd00807082a0a000360820b5b00096c825402191c00183adcec0754037e24000c06c90c0002022708000a0361d4003808098b9008f84803c080076d27487c805e08000ad080016718c4210024c650e8000e080a7e300016480180823fbf000c5c8054080eb810015c48048d492cc0028080064703561c80448c8d2400102ab61c00022b6fd8000c08129e5000380808208021dd02721c800201ff780178,
  0x8000e31d5c7081480800b3f22c080801407d58800641812f0000608000e32f132482a01412ac01b6097a2800681119b800a20801615008c5480060800b57022da8800a53532c010801e15c00ec08baaf1000014805a080011b02e298808a3c36f4001e0c03f8004230ee64005a602c800022080749b0067a4801e080011508001511848010068080163d24b0908096084e1550003c480465dc2e80138800e38004e01f854030c08001cd035eec81aa0806a3d0003008020081e7eb000640802208000892e8d8c804e051f600020060f20011403824800ca092838f00000c81321ae680003e049a5c005408000470e78cc80cc080157f02c404801608013690dbdf8802608001c100de5c800c0801147002cec803002e9240010080064904011c804208675590000f08050080062b6d5790802a216cc400ca0bf628006808b2ed9000098827a1ede3c0026,
  0x4b73a003ca080049d06659480447f960c002a0f48d0000c075668000c0807bc7005f80812604537c003c1214e4003454f2f40020082d98b00022c801604c728000e0800b5100f3f4801805cb1c001608008f557051080600800dab04b870804863bd600060080036d00d26082a20800277043edc815008002f51755148022080092f1980a8801ad80404004cb8d07c006808006d918080c802a080003b040e98800403aec000180646b0007220ef8c002a02b428007202775c00780800b1b0014ac801a40e9b0001c080006505401881020800d557d8494820c086cf9b0001ac81b6080024b06f350800608023f911cec48040073e3c000c3c435c0014083fdf300005c8072082a0250001a0800c08001850bb738805e080276b05ad44809e08042530044f0805208002870fce3480722e93f800140894c5100002080a20800d6977419c805e132f6000c8,
  0x8009c7cb86f8801405eab0007808001c108004490087a100c6082664b00043c815a08001eb01fda082d613d364001223769000920e79340006080032b3fd72080040833ba10000488054080009508003ad0223b10042080d34b000204840a0b60c8002408016bd0012508024031fd8003a080019104bdbc800c095ed4003e080d12d002380806cb89318002202391c012208004e10031a0808808000b50b2e308138080079d1e8e208152080025f036d9481f20801763001258804c4114800014901ef8002e0a323c001208002650103f880720801279005de48008080648d01e62c800408063b3002a3c800e0801f85002d40804223c534016e4da26001360800a7b166ee481560808963007638807e61f4dc00483fe544000802116c000c052814005a619720005428d7b80012081f769000134801c08030e5002904801e080076d0479a0806608ead91000024805a080d7fb0003608080,
  0x800fd100244c802a0ea06800d60fe7fc000e080139100d7e0802a080991f00f8ec8030080169703b584811802e32c00b62e387001b40800a93019c08818e0800a7b25a1c48078055c3c0124020bd4022408647ab0000348034200000508000492e5f3d008c5f89e400341c9a7c0020080049387301c801c04f044001e080137b00171080d408007db004d98806a081224d0013ec80305f61cc002c080d2e3001294804e03322000760800cb9006aec801408001cd0951d480720800d2b006fc8805206a65c003203a5e00006081849f00085c80ae4147a80366420184042c08011f5329d14801e698668001c11a8a0002c0802777000ab8804c080413301437080360802659000a44801e08024d909f378800603c3fc003608025bd00aa70800655eaec00320800e7119d7a0800a080026b40ead48018b9fa24000808001eb0988f480fc08006bb080079d0036bd0010080aceb000294801e,
  0x35cebc01262c007000143c17180028080170900a2d880420831cc10000cc8020099b9c0084080015b080032b04462d003c019a74004c085ee4100009c802a04a8f8067a0e7e6c00247f9e94003a0c4c08003e01ae4c000610c39000ac0806efb000df880da0817d71001cac8058034854002a0800e3b001a40802c08020770058a88010075558007208001b70adab4801a0802fb3054fb0800a08003f501b2c480480bafb4000803ea44013008003b301c6bc81040fd394000603c6680018078dd8007e08017d500157c81263240d000c40bdc18002c08000ad093d30816e08004c7b35f2482980a2823500000c80d80801b7301b7ec808a08001e7044ee080360293dc001e08007b5003ac8801e3ae924005a02b2180084080033d3468c0805608d9cc700001480f41fbf9c001408072cb014ca480360885c9f000038809a081d5670000fc8014,
  0x8014a100227480020690f8000c0e19d0008808205b50001e08122080296501f39c8078d66604012c08e6db3000014822e0801e4d000c3880061e5bb4001856b54c005e289140000c21f2b801021b84fc002a08015bb000f308008080af8b000c40803a2782ec012001e324008c080038b0436f480ea03a2e000dc080020b00b89880120800c770103ec800e3b82f801960c588c0012080076d277ea8802408f0d00026080281300365c802e080602f00b3e880360800925114ccc83c0128064002a137cb8002417ade0000e22b134001e10c5b800421f023401626bd9400042080467f000424800c0800c9101b67c804c93087c0084080021d08003010150cd00b4080013d0a088480fe082438f000520801e0bcf7400360868bcf00006880223df524001e2d7518002a0801ad5021e0480380808041000334800a08019b502ce208012,
  0x80008b1f9b5480800801a6b000bb4818a0890ef3000030805002cdb000300a6270000a0803c89000b7c80bc08015490362d4817e08001610800251012e59007a08009590942bc80a04f080c026c07c78c002808005770075cc8026369ca00004787db8002c6058c00036315a3c011e68f148001a082a4ed0000bc805a08069c50057b080ba8c954c002a0802d4d00122880280e2968007e7e9504001e08005b3a2156080180fdd700084c029580054027c0002720b8bc401ea4426f80024080064103cf00802607679c001030fb340030080eae5001974800809856bf00001480780800a3d07a60c805208044a50068d0807808016d900f1208048080775f000330805426e098008462886000140803c11002a588048163ef80148080022d00aed881ec080042504dc40809e06c64c001608010690b04a880b608183b900203c80040800649002fc4800c,
  0x808a23005c58830e35cd1c039008027ef008f8c803a080013d03f9d8800609978b500000c800e080368b00301080121422c4007008003f1064d4c8050080a6df00068c80121000067088298801608211930001d4806009d23fd00000c801e0330c0003608001511c0be4804201e3f000140a20685000008800ccb1d3000460804f190004748072b251e000b403ac98000e080374f00263c8160080d51300486c82480ff694003a080d8110014e880441fc750001e6954ec00d6019c9800780b959802721a5d24019202a370006a0811f6300024c816a0800329068768801c0777300038cfc9a0001008001f79a3800808a080107346e2ac800e092f815000010800c08185950000e88004080033d4870508014080009d053cf8805208003cb0062ac8078080051508154c802a0509a000300807f13000b4080020802b970008bc806a493878002a12f35400c60846dc30003788192,
  0x1db96000300801dc5007100800a080006d08003cb074185000e084381300007080420800c4100169c80c002fe5400289a0e0c000e02dca0004008371f3000060801a06e4a4001c080143b301854802a658da0002c0c8858003c0972b000fa091d4c00ae0801de101bf00816a0800dc90bf6cc80be5ebe7000d8080015d0a0500800e029e4c01867eda98005e07d8a4053605b43000780cf5c0001e0803c0d0048d4800639dec8000c0a2da00012080022d0173d480160804f2d000690809065f5500006ac1304002c0802cef004f7c80360840bbf0004a0803408002231b8f28805404167000120800aab18456c80b008099290027dc80882d6a74003049fbfc00260804a8f01063081b014d590003a087b42d0000b480321c17b8001c080624b00042080aa08056f3009f648022d947d800803327c80034080bdcd0008a0806c,
  0x80026905fbb080140802e5b00186880245b56a0007c080043f031698803c0800425075b10803c0837d81000198823c080004708000fb067841011210310404c40825097000e8c801c08248f50002f48030059e5c006606a2f000383d6cc000883e97f000684fd2a0006a021ce40006080004f080013d2fd00100020ae9c4001c57687c000201bf4000f0080006d24f6a0806a0fa29c00140411d4001e03560800040662a00008082db230005f0800a080006510bef4803c08077f30003fc801e09cb580138080a82900451880ce85585c000608032b3085e50802408004e11649c88012080071f04771c801802d7b4005a080d1d500052080460892140030080099b00756c841c08010251008ac829208032f30047b8800e080064d002654804c080873500b4b4800e08002dd00df28807e0800a4900a7bc80460800f5946bcc0803c0e251800c00804fbb00058880fc03b3700038,
  0x25c1400141bb12c00fa080103900f9f08200093e17f00001080b8144300000c082fc93000438801e1eb0f400440800de500c04c8048832994003a06eee000480802e7f05c2b0801803f7e0005a36189c027270ff58024c080384b00661081360800ce302424c808408263330000b48054080215b0094bc802608002f913502880160804207036d14800e1860800036a4ff5c000c080279500109c80720ec0f8001606302400360800151080033500af81002408004190052f880120817d400320800ce50ff47080be080051b036a5c803608045c700e05880e40800cf7002d00828802ac900056085aa6f00019c810e03c7e803ac080023b8f3cd080bc0d049800ee08028f700074480120800a99005dd880060801ae3016dc480240804bbb035d54808c080045d00a384802a219cf80010080059507fea88002082f03b00044c801c08042190015b4806e08005bf3b9ba08024287ca80004,
  0x80150b02487c805608402e30000508028080003d067980800808b250008e17370c007808c3fad00003c80300800a7b3c8c1c8014086237b000034807208001150800119336b3900580800b2328fcf8802acf49ec004e08000530a95d880cc0876dd50000c0813409f6e800768361fc0068080065b0082f480406f5fac00140b636c001608001f7c4add880481d42e8005c0800161024f808208080160f04c050805605e48400b23583e0016e4edbcc002c08205af0001b4812408000bf080028306c355014409c6b0700000c80240802f0b00218481a65d579800d0121038000e02831c002467645c003c0803e2900292c80161f1fa00002132c8c000a0801cb7001b1880387271a800160800cc7262f7480a208c62800ec080426100d9d080d214954c0334080094911cfc4803e5adb680100040ba80032084868f00021480540800b2300ad2480ba1796c8005e,
  0x8005150d962084fa08561f10001348010081370b0007448026023180003c08002e300720880b4080007f08002590a35a10006363074006a08007bb05d840804a03c214003a0801697025668807e187cbc000e04e6a0001208000ad016e2c805808089110016a4828a0801ddb001498807c77544001220841fbf0001348034080008b042e4c80502bd6ec000a0843b19000120801a08016f914710c803a08c944900001880420806fa3007c8c804a0809e230020e0801e080089f034324801008011593e3bd4807408037f300044c803a8dc258014429e86000d80473d001760b02f406be107aa8002053400800040800c9154540080144517d8001203e50c0046287fe800380800a9f03c3f88006082ccd700070c8028272bd4000e0808f4b0001c0800c24dda8002801f518002c08015d70fad8080063db4cc003006cc040024027404002208000970b67188006,
  0x890c07000084803604b738002a08011ab00780c802c07eebc005208022e500223880d408003a91232e0805a20e54400701af6f401b8081b3890000ec81f009b064000c1b40ec002a450e100044295238003a6e59ec009e1ddb6800400349c8008408009f711ead0807e08033fd081d4480f0b95e24006804e3bc005808009f5b8cdf4806e083dc2b0002d8800c080023b01b5c0809401aa78003c0801e1304ab208008080686901e55080361ef5ec00541c8f940154090d2c014ca72c7c01da27ca8800180800959003478802a080236b00634c80460371b800480825987000678800c0802ee704c83080380623e0009008001b702a8c082f40dd24800701120680042a3b8ac000e4ea1a8003a08155fb000f3c80361b1428001218f44400120800883003930800c0fd608006c02634000f0,
  0x3c33c0024377ed4005608001df00bb88805808006fd3427c881c8d1bf0800f20ff62c01ba03ac2000f008060df00c78082180804801045df08040080070905d8d08008c2bb40000c460b380024a79de0000608385b10003ec809408042b5026334803e08005f30373d080dc081b6230000a880065816dc003c0820b910000b4804808000b309498c80a808fa34b00003c80302eeaec0014084abdb00007c80101dc1840062080375d00a5b8801014686801b2bfa47c015c0814f5d000a3c81447f18fc028e0a4bd1f000008836c080024b190c90800a0a03a4001e0800d0102e320802c0cb61800280553f800184044480038550318001008000b30800139041179001201ab14005a12f420003e55a14c004604fcc8001208001b1050a0c80069ad748002a080de41000654808a9af2c0000208005bf0295f480163f6b700006,
  0x805abb003198805408010871f7f40801a080033d007054802a08003350800337012ef90064080004905a0f0804e08002dd6aa94c8014c79a8c001008005a719658480420800ed500b4788152917734000a080089f00e61080660805d6d00d1c480320801fff0073a082ce0da0f4053c09557c00101daec4001a080521b0003e8802a2f2e04002e3d87f8002c0a2d100010132030002a4645ec000808083dd001bd480040800199080026b025b550008080959b00035c801e0803a6d0009388070080191502aa68802436e6d000602e3ef00026b199c402260bdd68005c08004270b24e08102023aec00dec5462001bc0b7f68006a216f6c0182080159b0032508022080016f01b1a4801290ae7800b6035c4400900809eb3009f5c800408000e303e1b4800c3576b4007409cfbad00001480d67341480026b0425c008408006d31133248064080040f0cca5c8030,
  0x800b51004a10801e08ccf1d00003c800e08072ef000638801808001df015ea880280ac428003808013570075988090069308000408251c30001208006062514000223acd000467597d4000e08003d1009098801eb88eb4000a08041f3033be88032033764004632e608002602468c000c0304f40028081207900177c8038088b20d0000dc805408e8a40046136470008c0800871002078805a02e66400a00804a2300e85c80b008254d70001cc83a2080016f071020858e01dbc400940803ad500297c800c910c8c0002080107300cb80809a05e2240006080340f00234080180801393000bd080066c3bf40038019b7c001c0804937000e34804a08000ad021238802408001eb078080805408003290691e880280bc508002a46992c003c2345dc0006501f9000080800a7b0feea080340804c1b022218808a0800061080017511370d4014030d1c000a,
  0x34dc64012802c00c03060800469003d7080340a42f800300804ffd0084d88014081a44f001d808010080016116e5a08056498b2c00044592ac00540800a3102ea4c8008aaadac00348d9aa400322581a8015a4ca6dc00720800823079b90804e645e4c0048080042700d55480020804955008420802e0483b40008598934004802bb7400ea080155f0010f08184080051702440880c00800aed00346885ba081b635000ab4803c350c14000a08001510e9688804e08051a3002bbc803808007eb00b444801c0198b400500803c4f01809480280883140014c3f344004c08008590181a4807208001cf482eb0807e05ecec0006080e369000588800e1333840034080034705ba04800e0800c5f02d748801008000290fb0b880320802d4d034c4c800c45fd2400a20cea28004c08005e7003ed082300ad2f001ae0800653010284854e0a1cd80034,
  0x8001334cb274803a081548d000af8806e0802f0b0070c48042080ac270011d880100801a3f0062e8800806dbb80046080430f00e6c480180e853c001e02dfc0000601bbc400d4080006d080015d19f58d002817433c001405e40c00b808012bf0246b480140edd2400dc080007f01cb6c806e0816c0f001238806a1d4264022a080004908000c7649f4104f6080413300042c804e08009f77e4368804209459b700000c802a0800e7d57d6e080127035fc002034759c000c080061700842c80120800f67065cc080ac080521f000df8801a080017500fa7c801e01f2b800468efa6400e60800df30039a080d80800c7701a3308088080004f08000831dfe210014081292f00048880186a7de80004183c00003614fde4006c80bb3c00120802beb006258805ac96444001408076db003ab4816e0809b1d00d5a0818a08ff6a30000248086080307d002140800a0801e8900b6ac801e0807f39007890807e2264040054,
  0x5ae240034080178d047304806c553b24002008004a900dec4802e2fcdc00014704708000c080184d07d500802208000bf08001192ffb45001e080235900468080d808003290069f0801e06bcc40096080010d01f9c8801209d57c500000c800e08d028000a495d5c002408036ad00ee448024080076100383480360806e3b000468802401ab50001e0800dc90312b4801e080b6ed0005e8803008000e90af1e8802a080040700849c80383070dc00460263b8008c08097d90003708004080384b023e088056080136d00706c80fa15a518004a02864c003608006fd97cb988010080036d01a9e880c621a89c00440d79240096087c0bb000028805e420d2c006c0804601021abc809e28b9c80028529158081008027350007c88042169af40020080bff3007a14803aafc17000200801a510054d0801e15bbb4000a080015d03bb80800c08021e90008b88024035ca00032,
  0x800ceb02d38480181c2c54005608023bf00aca8803011ed08008808002f94155d8806808061910028188022080259f001ecc805a036cf000c00ea5d0000e080387d000bb4802a08280f90008c0802808000c53a80908032025ea4000a10f9c8000e0800a61107a2c8040080141b00282c80420800b03069ee8803003b778021c0800305076440807e080240b00d434875e08078d9017668800a080034730a7c4803805cb84001e0800a810101088012080a70f001d54801608008290af938800c08595e5000120803003a98000f287a31c002e08002590f2ac0800608062530003cc800e10769800640800a3100ad1080a408035b7002098801210aaa400220802f4b003120805a08002ab01aa9c80ba71d3d800680808cdd0001d88040025d88000e02e7b400e4ae750402708f5a6c06120803cdf0004c0812c08001a30800223056dc9004609da64000e30fc40000a4d004c0008,
  0x2095b0000c25a7d8005408011c50c4830804208008050463d48026080c277003a4080040800059080008b0de6d9006608003b30170f4801e0821a4b0012908078080137b35cac080560846fe700035c80340afd9401fa05fa980060080026510ed1880e20806b05014d0c84fe019bd8000608002ef7771d480da06c358000c0803d3300742080580808bdb00435080ba02ba64003e08003d7046dc0803c02efb800581eb238002c080013305c840808a36e0fc00466db1e0001e7550940048080002f0e2f5c8062080006508002e7198a710058080022300dce0807a0c0cec0090080052f00f02c8018080135705f68c801008009ad01d70c8074d1ed2c0054271e940060088f04022817e4d4041a0800a7bc9806882ee0800ab5016604801c080078d02d6548036263bc8002642c0bc004608006fb0038d0804808001fd1eb34080180814fe70002108002080ba7f0091dc8058a960d4000c,
  0x8006d9b964fc80f00c44c4007e26ffa0001e080033b0c2214801a275830004e080010f080063d0120ed000608013670028d880640800de506d680804e21315c0278080d5310048f482e8080ce7b002b648034080074500f8ac812e0800191022a208102081857d00139c80222250a800448fc770003c080006d0ab328801c01b4e000660802ea500f2dc80020b915000f4080010f01f0388006080176305f28c801438ee34020408000a3080010f26b81d0018080103d000fbc8010d07c1c00540805f0900885c8012080013d13a070800c0800c0b006708801a0800a6f02f1ac805808001b700c57c801808163d900026480f21accc004fe13eff4011405e8140040044694001208002ab034b4880480818f730003d8800888ac48003a0808aa3000c84804808000134a3b5cc05008001eb04a72c800a023820003e080735b0006d4802e0bf3b80020080013703f278800408005fb72f18080120e7e1c0006,
  0x808d0d002a78805a0871549000144800808360e50000bc800a06f840003204f85c002e08099ad007c808048080adcb00591080200264700058080006d2760008036081458b00026481fa080d1e300046080120293cc00220645a800780800259006f78804e01d7cc002a08037f7000be8806e0934ac002e080e5570056a0801e082071700009c801e08009230021a8802c1e5f90001c08003c703e32880120d66a4008c0800b470a366c8004081d857001b3c811a02e9e00024113e380050025918000c6327e00034a67988001210cc740002080138100991080124a67dc05080c0d1400a4283b2c0040080004708002bd05834501ce174378000e080011901cb44801008005110d4cc4808c0891a6b000104800c4da8fc000c022f84001c080073700e96480320827b210002c8802402f39000040805623000f48806e5d2efc004e080738d00d610812a,
  0x80006d2741ec800c0c41b0300000480e20acec001da08027a704866c806e080011505c8d08064082f38001a44a86c016008a3d3500003c800e0a0dffb000008802e08070a50013ec8066080006536c5d080f60800c5b00207c811007d53c000c080346906ed04803008e06c0018b214c40036205ff00096081c5830011d481bc0b3c9c01d2707658004803c70800e40d641001d60803be300fbe480220835759000180802008007e10322c0804e3b161c000c08027550005bc8004080224b0008f4803c0802f290013a48006d47300008a24a8b4000c08005ad0a7d9c803c049ca4000e0800cfb00fc40806008174d100038081de3bd3fc00660807f15005fe880ce06827c019e1f2aa0003a0804bcb00d56c828a0b3ba9d000008804808085eb000ef880548530a000040800449028248818c0800125029ac0806608002a1080064900558d00360800a930188b88072080d631001e548006,
  0xad75800180825d7b000d88802a07727c0048030bcc011e0800101059a78820c0800709002860808808000a3025410805c086858004e080028700716c800608631430000b0805a1c8b8c000404f94400aa08006b91dc02080708451c0001e0915b400b6050c3800780310a801b6080057731ae3482aa1f16580066082ebf10000e480301560b40012080094f04e22880304499580324119790002408096cb00019880ec694cf0001808013af0033a080340a8408001e10181400860801c2d00187080a6080006d04da6cc0ea036e1000382cb0a0000c0d9df80006b6eae4001e02360000060800493003ab4808a5e50e00058080014b0b33d0802639ae44002a1aea5000ac1738f80026082f5130004c4828008003470043bc823a081fb31000168802643d55400060801163036ee080061d04ac003c,
  0x2ad0c00100fe6dc010808148a3001d64801e080c1790017888006a0cb0c003608007550045c08012080003b080040904cb8500d2080021d02ac78802a0803ebd03653480142ecff4000a34d9b8007208002a50065ac802a44b0b00054080047f0284588042d1397c000208017cb007600808a1fb314003011fbdc00160800445005be0801808031a9013b3080725f493c000c284b14001208004d5008f108006080090515bafc80ea08000ad01f89080361e773400122d32a0008c28953800d208043a900062c801609c94802c4081036d00465080500811c3b0005f0800a080011b37260c8020080023905a46c801e02470000060805f57014b1c802214043000e4b29d2800b483b08000a27495740132596ad80336172c4400c05849c4007e032fd0002a0800cf10034bc800878fafc00102c67cc00083ac264002a,
  0x970e40078192af4000a0852681000048800e080944500aa44801093d47c005a08014b70060d8802c081643f000170802808004690145e0804808009eb052e90801808000bf0332a0802c08a1b090000e8800c919e70004e0800bcf03716c814a04c60003a805e670026a08167d70001fc80880583ec007a081aa070000c8801e0c26b400040800f5300107480740800e752772d4802211e6c8004417dee0004202b2bc000c7975840064c30834005a080fc43000ca880080801a3f052168800c08004b100cee080780800fd90028f0807c08001cd15fe88806c13716000120804ec1000dd480480a96e5500000c801e569970000c0837399000048801220604c002a0800c8302ffa08080068860009455f488000c01d4600012080041b00c684805408005ab02c3c480060801a11000d9880840801b3b001ec0809c0dcf38016a082585900015484c20800a1f13c6108006,
  0xe74740074211ba400c603dc300064bbb1f8001e080432700ceac800c029e5c0006080445900ecb8807a0801997021a6c802409d144027c080d5c70001e4800a053f40009e0803db5009d24826a084589300005081080800133080049d02ca21009008303c5000080802a0800449005a6481f801f1d4006009b697d00001480160800115cdf530800c0820275000108808c08faaad00002080a803deb00096d94da40016182bc8001e01ff44003608000fb0686d080180806ff1000ea08014080020b1063a8800a0a2429900000c801208022e10012c0800c1894c8006c08001990c43b0802a093d5c002a080082901fb188012bd1c8c007e0806bbd01606883ec0aa830003a0802d1d0092f4802a0e00b800e408009fd01572080660802e3f00618c815e0818b4d000098800a0804a410149dc801208015050d926080ae0800d8100f3e480780800ac1020a248036080058001e08103c300150c8038,
  0x76e28c0154bd3b94000202c96000be080263b00b97c800885d864000a08007c3260c4080384a5f70000c0c2e480048044648001008003fb00dc98821e4811ec00304078ac00181e502400ba042848003496d7a0003c08008532e51f880cc08005d102091080600802501002fd0801e0806917002f9480a408004bd00bbfc81268ae5c0001808000b3080025701553101d4086c14f0001b8806608036b900103c800a15cf78006003c4f800669495e4001824fb04003c01f65c002c080aa3500046c80b4080285b0342dc80e20802cff008370814601b97c00a8081cc81000cd48022080c2a7001470803e23b60400e20800d030087f081b81f0400015608007370042dc8094080351701aa54804e0804789008b508096080144d37940480481356b4006e795ce800a2367274004c08244f700087c800c245b44001e045fd80012,
  0x56880005003f320002e0805d950002dc80064fe378009c081bf13001a40812234fcc401fc08005111f4934801e08001190625f8801ea0bb04000eacd0b0001c0800d8b025d2880080804bbf016108801008000c702182880265635fc001045669c004808006ad01881c802c0bc21c100000480367a8ce8003408002dd011ee0800e11f9ec00a00a71db300000c80322d0160004e0e0804007038cde400aa2a81b0005837272000780801655007d70800c0803ad500eef8800e080059f003e248004080173300939c810e157e4800b6083d223000094801001babc01a401f6bc000208202ff0003808096158a7c0010080011b080036d05bb3d004a66ed20001608003fd0711548050080018d080022d016d0d0154080035b186e94806c08006f1059d0c802a080094f001800804a0835ff3000044803c04903c007e08192290017d88022a574940060b0964c04f4,
  0x2eaf803e408004fd1cfa80830603821c001c08005091954ec80480cabcc003e218890002e08043e70049d4803007e5ac003e0804423000cf8801c04df4000061bb58c003608a8ec3000048807a080102b03d57c8022080007108001f7074251001a080526d02a8b480160801a3f00d2308024051228005c0dd8100030080183500167080ae2c5bac01900803419000b1c82900800eef00679c80480800ac1001d9c8040080c0b300165c80720801c09004440802a0ca83c006208002e70e96488046080005307bd8c81f8080039701f704806e05227000840f93e801c8080033b05700880120214cc001e04fac8007c0843565000060803c5e8588000c68a93000241fb468000e08065a5011e84801208058a901fe98801e0803fe901870c80c408042850018fc81760800851033728842c78adc000700800a9f4123e080300800cb901b300803c080017b113028803c0806a4b0026708048,
  0x412c0001c08004a9055d58801204ac04001403113c00300801ab1002ccc802e01a1000090080006508002410f4aa1002006eaa0001c07c09800140800a75026440807c0801bc512841880a808003a10044e88062080a6e70020ec824a0800fe93ee3e0804a01979c000c08001610203b4800c080163326a22480f009ac53300001c85da08037010009d8800c080ee09000210804808013570b2560806e080275f02b3fc80587a4954001214ded000500800a630028f08004080ece7000138801a020b0c003a08001f3007ce0808609d04bf00001c808808019330e852480500a045400040800067080025910c3ed001e080a2070004e0802a28acf400560ed9e000180802e5b00c0b0801003d950007808001eb0117608014080015102bfe8802209cef4006c08234400260648700034080f5c90001c8801a229d1400283f632400d40801d89012d7c802804d1fc02a80869d0d0001cc802a,
  0x1b6cfc00361a80e000080801051156e90806601c2ac004208058d300cc80801e080746b01bd7c800416773c005c7878ac001c019f5c0066080002f08000534dec8100860800c95014dc4833a0800071054c00819e0836cd900032481080800481026bbc80620800445d4ef9080703a5ab0008004759001661ef5940108087c8cd0000e4810a8e7da00018a59df0002e0877f0f00006c80504872dc00360800c250b3ca8801c0804511008f708002020a4c00120db3080004080002b08000f12286610014510c58000681914c0070081a9ed0019bc800c7c24ec00900800a9f005e2c806608000df0124f8800208256ab00010c80461e7458006e0dc59400d20507b8031808148d300017880286441d800140ecdd004c006621001566afecc006c08000950bd45c80081068a4000a0806475000288803e829b1400040814cd10001748032,
  0x7ab830001208034f107bf8480660800b57001b60801a084d1a30003ec8046080012503dce0800c329718001208073f30002c4805a0b5f500090082fb550001508056019c7c002e03b9b8044a0800f59001b248288080089f0076d48108947c4c00e40c5f7c00020802d890099f8801213ebfc00d2046840007608fa81900003c80020800c07002390800a0802063024474801208000b50324d8800e5c8f24004c0801565007bfc8020317c24000c2c9f2c005a0f19a8009a08019fd001ca48036182cb8001a0811e91001bac80660fabb8001816a518011e72f18c04a6100001f5767008040233b80004a08485b1000034801016bd8c00360b5da00050080002b0595c0800407cc0800800499a80120081e029000268810808002d7111e7880a003e80800f6080dc7b00062480246de0b4000e089255700009880360800d01014bdc8010,
  0x20820000606aa04011a946fe001c84bb49000d40864f6f0001188046080002b080006506b275019a08000b303fbd8803408001a508001eb0c2e81009808009e30065308238080336b005d60822e01c41c00800803cf70028f480180af10c00520800805016e30802c080051701c748801809dfb8000c4b0710000608b39400723a2920004e03f9ec00520a506000123c5db4004208023510065588038080010f041af880220ad484003608009a30cc4c880840802cdb000cf0819a0b7a08d00000481840dd88c0044080214f000f64805e080201b0057f082600800107386650831e0834c2b0000dc8012043450002e0801945059c3480260814ce700150880340805aa1027720804a081b7750000d4800a080268100d1b8804a1a66ec007e080120d068e28802e080689901077c800e02e4b000c0081d4130014508016088974000629d738001e0801b05000dec802c08001510d4e0c800a,
  0x80207d00425481da08374f90000d8828a4ccdfc0054080085300333480ca0ca0f801e8080c1c3001df8800a049e0c006801b494000c0bb1b4000a3094f8000661560c00260800dc70f2320802208001bb08001fd03c955001a09f026d0000088054056e40004208323c000c08183a900058c8058080013901cefc80a4080cc2b00019c806a17704800180800fbb03007880f005a28800d4087152d0001a0819827e71003780800059d3798081b008168130003a08034080d891000fa8801206e2140048161334011c02b76c000c08002ef008c8c80040802abb0657b4800e01a750006a1fa154001e08011a5094f80801808003a900f270800208008cb015374822608020ff0339008062080161918f37c80600800af100a0e4801c080550d0002f480420645c0004a08010790bb25c800a0802bbd009f18805ac0ffb400080801271002c74806608005d10644f88012080bd350003ac8022,
  0x4b7e40052081d6bf000408800c080017f107910804209ce64005c0edfa4000a0802ddf000a80808408b758001208018490074348114ae0b7c000e098dd000420801b3700df4c806403fa44001808002596744b4800c1df1e4001a5b13c8001606303c017c0807c49002c8c813c080089b00fbac80540801da702e92c84c40d274c00160800137996b708012185dfc0006798960000608069470011c4801a2814a0001e0804c0d0015f48028080127900102c800236f410001c08000df048be8808a7f12740038239bfc011408001fd0194ec8180080434f00511c807c19b7ec005636db28001c0c01b0001a0802a25061a3c804c9a37340018080429d0010ec808c5ed93c004008019ed00e10c804402858c001c0bbe24000c0800133712014800e047de80036080030102dd94807009f72c015e08002ab04c9008172,
  0x98a14500001c803c08028d900bccc80100853a9700003c8044080983b00f5a4802a0800ab500ae10808a0e64dc00e80800355c168e483680800e6b016ebc8070080467b0008dc809e081032b000260815c0865fd7000028814e01aae4004208182c90006188080082fc710000e8802408039910004c0804c028a2800120e1edc002c080c9d900180480100800f6b00e5a480140aac3c00221f9560007a0800c5b09a8a4807e080008908000a3089ad1018a0af89c0072085e74b00004880242332b0003202db5c001808ef8e500005c80880299f400e4080022301590c80f8080082100346c8460080100f0116ac800c0358d40006313b300024022ba80086605d2c0028081859500057c804a02cf680066080122b10f4ec801e08301fd00011082940ac4080072c8bec4002a6a1ad0008e08004450103a480060653b80084080021d080040700f5a100201f98e0008299f7d40008,
  0x801693182200808a0685c4003c08009a900d80480ae0812ec5000a18800611e5f400b8825024002c1509c4003c0801223006e2c80060d58c00028076ef000f008020470016b0808608008e100d10c80d208086001a81a73f0000608008839184a4800e686a08000c08024af0044b080182922e00042080269b002624821a08001df04c5a882b4080070907e2008010081ec0b0005a0808484f618004e9b6cac001808001cf218c64833c0800cb50039cc800817a82c00bebf3088008a08008ad003a2c8024d1c79c00147d98fc0006026b880046085cb370000b4800e01f1500004080013700b718801a024e6c009c0800fa101fd24805a9a4f48008201b7ec00fe08000e9080017f025ad9001008007610adb38802008146e9001468802a080040901fafc800a0801051045660800619d28c0008082746f0009f48004090b42d0000248120080b8b7000384802c,
  0x8007551425608002032cbc000c272674003a186870004a0414640082037bd8001208003c7049ecc8044081bb4003653a0a000880801d09003750804a28eee400580815e450000cc8300080006d0800125059f4d0036080059f00372080181822b000320837b230001e4802a081853b000758805e080023301de1485ae0800c314db0a0802a6061340066d3f58000461000017bbb6b48008080129705c42c8048080ba7d0002fc801203ba10000c100002934cbe8801c0389a0002c080023b007228800a68076c00140208ac006a08002d7009c1881e07b6ee801dab2fbb4006c08006fd0d1a0c80060800f4f00f36080361e1224003e08001cf264bd880a6080141b010374828a080031d08005c90051b9002a0b4b0c00422fb100002a080024b2ba5848018b5b7ac0004055cec003e08259c90003e8800c92aee0006c3590f8005208005cf0027e48032,
  0x804b85000540806e82bea4001c0800e3b004af4802406f3e400900876f2b0000248012080003b0800059c41b2100961317e4002009556b300001c80ba1759c0002a0804633012d0480185befa40018169834000a080189b001638806e08459bf000044801008001370a7754819eacb24000c0080221b0012c082c40808ed3010ae88342080c1730017dc801a16040000a2312acc00460800029080051105f37100a2080131901fecc804e0d15b000120801f7501cfec800e0334d00030076610003608005c9008ef48006d0b9e8000a020f1c00261296f800480800065034fa8809a0801e4f0629f4800e080038f012a288018146618003c08042b500a250816e0800251008ecc801005be0c065a0832ef70005a0804408060850006888006080040f034514801008014e30b070c802a10e4680060080051b04a988812c0800503006d8080320807a1b017984806608000df01301080220801fd30176f48036,
  0x8068ed014ec8806c0804289022410803c01d7780062080507100062c805e0b59680036080e8db000174800e080015100be30803a08002a1078f3c804a5bd3d8003a06189c01ac082153500017c804e0803ae1002e60802e023ff4004208000130d8900803e02366c00fa080013308001af02c19100e605ad9c001e080051b003338809c080016f052390809008016cf00da308166275ed400ae08005090064f880868f979400cc08086cf009724800c23cdac006428bd2c008c0415cc000a09f208f000018805009cf1bd000008802e0801021219e04800c08031c30069548002149140000a32892c00362b62c0002c08001a5025d1880580800529028de8806637a10c02f049b96400ba0800e87001f1882b2080922100475480a021c65400a80800eb700113480206c670400180bbd9bf000004804e08044830009f8802a0ce30c000408427cd00024c806608001cd0181508018,
  0x80063d1ab51c801e080016f08002330281e1008a082dccd00034480b801d1540012081357f000168803c0803419000f00802a08005990265a4809e090970001808053810064c0802e262e9c00120800b3f1b4bc080605df600006e053774004c08010871901f481ca08001df023f9880ba51e6d4005e07ada8002c1b8510005a085ec550000bc803c05c78c001608008710527e885180800f2501467880220579fc004484a01c00189059ec006a08019ed0024188062080071f002fcc80040800259014394800c021c0c00420801aad0379b0803208032350008848112089ffb90000a8801a081f85f00058c801e080f755000578804608031f7025044803025b72c006e0862851000170803601f574011a07615000a608016b5128c348048aabcec00c69ad32800540806dcf006840800e1152ac009a080746b00183082ba6eb8ec008a128d58019e4db8440142,
  0x800c7700213480400969e4017608111eb001738820e0800bf5013a0481ca080142f002de8801613bd4400180282cc003c0d40ac012e0c12280058083c9e500028881881c2e3801e00802af10590d880360802063005c3c801008cfc4100003c800c451fd400060805b010184c880560fedec00120317c8002e44eb6c007807f9ec000c01d664003e576118005248ea6c01ca08100a3002a4081560889dbf00007c829e08004ff005fb88032639b6c00240e44e4001c080328d001224801807be340062063880000401ed08000ea591cc005e080010f14a420803cb8bdc8003808006c50023188040025d88000244961400221b27f000d8080160910efc080e4080e63f00010882e40801241024730801c0510180002080098933c154806c2ec2dc000408012b3002a3c81520a084f900001082fe08020ff0676bc814c,
  0x80518f000738802008001910c9ec8802801bbe8003c080283d014a00800e08000c5029a74806a08000a71167f080120ad634000208046cf001b08805208000c7080018502229d000c0ad1cc000e08001390c0eb0800408000b5048d08806008001a399c888814012cec80078455f680072176764004c01dff40014080112700155c800a0869c6d000060800c08aa4b3000078800e08000833301dc806a175458002c080050b6121c08082083f95900009c80060800b57011670802c08a130300005880544ef2900064082355b000888846a081f9ed0000ec80e208013c3006930804408001df080026b057399008808001910189a88054080213505d7b08030ace090001e1255d4003e5c54c80012041ec4017e080055708e5d8810a0890a4500001c8124080085900ff3c8062080774b000308800c08001e708aca080040802eb70888a88050a91408004c300000359966080026a0c04003a22b438000e0a892c0114,
  0x82f3e90005ac815008006a315de0c804e080006b03240080140853d80072080016f016b4480069083f8002a5b6bd4004614dc7800020822045000fbc800608020b9001fe880060800e5d0021c48018bf060c000408029a70235bc8026080664700dfe8800a01d5740020358b7c001208fef7b00005080b816c080005608045130003d4808443ed0c074e050250013e0805f5d00eb14801e0805fbd0128b8804e0363fc002067dd74005e08000439f5820c01408062d50008088078086232d0000888060616b38000ad7463c00120801b83001290801a091c3c000a01b8b8004408004630e900080dc080017583d88880141807600048080098f0083b08006081079500017c80707b4f74000808001852417748090080927d0078bc80a60801337000e8881e80806d3f0002d880360818a750000bc81860b23600424069a9801acaacbc0000402eea80018,
  0x4a858004e08003770c03ec805abcd728001004a478003c704580007e321c84000c374724014a0817f80062081157f000154801c0800c9d0c1e0c802008124910002bc801e023e6000586e3fd0003205773c026408006fd93c13c819861f8bc0606a7bfe8008a1d660c0022074af0005008010fd005470804c1962780006670e84001208001a5438318802a08287e1000114802c0a4b6c002408001b1080033500e6d5001e8333180010053598000c8e36200006080062f00ebbc801808030c7001f74801e3b3988000c03303000080800c2f4cc180800a0811fab000a44802406105c0002081c8bb0000a0807c0ee968001e03623400260750a000160800fef05b80c8006080230b008958802a50d0cc00b00196e400fa0811cdb001bc0866027ba000108b606d00032173bdc0028,
  0x8013d504c324809a03a0b000180801ce10ba7e080060d2eac005608001df013718800a0801391058b9c801e08002ef0173b8800c080032b080049d00de0100120801e2b007224800e05f9c00004085284f000108805c0801421324b00808e90a6d4002012940c00100e775c0048049a4c001e0d2af803ea12939c00c6080139f02638880320801c8100301c80e8080205f007efc83ec0800e95002104806408132cd00228c805608a1c59000038803c0259600006080064100489480160802a550ae888801a12e14400c00531c400160416e8000c080199900d1d080440800e7d00a7988042060d34000601b06800c4081423d00159080085aa48001362618dc000e08018ad0060e88006065b24024a28c18801b8d55c38002e080025101d39480ea568c08005462a81000200800a3960f130800abac264000e0807105006ce0807208039fb005734802a,
  0x80720700065884a204a1b400a8169f5c0002080462701cca0802808000c7257b50800e08039bf00a40c80a8132b24006c4fa9d4007c81e04c0054080c73900219c806004212c002c081625500014c800ab9f1c000600800115012f00800608069a30131dc840a0e7ca0001208017d5023fd4800a0a37e8002a2604b400080818e0300052c803a0801159021930804808002870969c080440800199024b08802a080a279000d6c8024317f2400460684f00038818020003008043a50149c0825e032dec02a408008e10ff984807e080008904e0c0803207545400a80801915011464800408014453a34048024080b28b00c204801e08000c508008ad015a81000203f494003a08114bb0019f88006080396b00e25c800e0800257006320800408378230000a8807a1300f4001c084e8230002ac8230a2ad4402a002d92c02b20800067094bc8815c099eb2f00001081500fdeb00066,
  0x4daf0004802364000200803f9105c000800a0807d9f001aac80d2423828000c0ab870001e2850fc00a41253ec00160800c8301ab8080260902e8100004c800c03140c002a080157d06aa78803c08008830673d080240824b6900027880720803b7100c95c800ca0cb8c011e08002e300af5080aa085a6f5000154804008006b987b634807488c9e4016c044e1400ce08001f71af360849656592c003c03501c002c6890b400283e514c00aa0821dbb000100800c28926801084cd248002841cec8006208b3089000044803a080044981a290800201d87c002e01ed5000546ad20800ce0800e9b0063bc800c05d8cc002a471d40006c08004d5065108800a04284c00982b006c00464580b80014083e1c7000610804608091bd003b7c801e080011badadc8800c04ac1000323db43400600804819017a3481da,
  0x357d800080802c8704a128804677a72c004e080003b0b0790801e0804f85000624802009414e70000148016080153d00bf28805a182a9c0002084e5ef0000b0802408088ed004858802866e0b800dabf4314003608025070038d8817e08024a10045e4803808001e708003df01d165000a080683901c9f8802609ef6c00220800dc7639a0880380528580010080f0a900202881fa02a83c008e949c080230b96758024003daf800660802dc5042eb4801c08001a3198f6c805a08390950000908024308ef8000e06bca4000608018430ca240803a08055ed00162c80aa0804d33002188800648302c004608000fb01dbe080060804919000b94805008022bd00b8848004087a291000024815e100c1000400800419163d10804e08073ab008c64842608007c9321198809c3ca470010e1117d4001403225400360f0ca000600615e0001e083c8f30005cc813004532400ba,
  0x3ac794008c080105100733c804e080215f00647080e808000132bb4208018080009d080013d20e111000e08017a516e23c800c080e8330008d4801208172070005d88036080004f08003e50e514500840469cc000608015250f25a88030081ad3b0000f8800a08022e1000e1c812c08002e71ce8c480f201ce58000a081d395000dd484762d31e8037208007f7003d948058080064709f30c80060800fa1104358802408054350006c080080d5650001e25e7dc009c0997ac0144059cec000a0854c190002a0801e0800d0f007494801e08010bb0088c8801a83d3ec00660811f2d000d4880180802f0b03a6a8800a080041b2ba1cc801e081a22d0000a88012081a4b300009c80628f9e40002208001e702a21c8018080dfab001f148006668340005a3d8fe400421d0808001485b6a0000404c488002608057a100307c80a27c8638049608469db00009c829001a08401ea70165800060800095166854802a,
  0x46a940008c0802051003d8880940800a2119cf8080686a3570002208001d300c0548302080010708ba0880180b346f70000088024104d5000480802a730006e0823e080009703153c8254081b451000ba480640803ae5002814800208001a5080032b00d971001c080002b080fe8805408030fb0018f0803c3c715800505ea87800ae080ba250062bc8028080663b002394800607434000183d2f9000780263a001b00802605003fc0803c0531d800020800ceb61dffc8060023374006605e0d80046089fd2500003c800e23b6100024081a3cb00011880041d0ac000322adacc007e636e60029e0800107080010f01c1c501680804d6b03546c839c0800209073fd48090088c58b000024803e0352000004080afd5000df88024024810000201bd5400e2116b68002c367f100012080025701e2bcc0a20670880052080070954983480aa096fa65000010805e08001df009e7c8048,
  0x805cc90034bc811604e5000126080289f033514822c08007bb00ed0c81c408005bf042e3c80220299d0005408061790003d880425b7cf400420c17a0003e080650b00fcdc804808001cf015254802208002a50a2510803e3df1e4002a0800b1b0168408006080410b00329c800a080bf930011a0800603d014003c05bcbc00900e193c00360d7d9000024543b4001803913c00c0080683f00100481420803ed701825880d80bcec8007e07d8bc004208001eb0a6ba880fc302850014c0f7f28005a276ff4001e850358000a071f64005a0e14e00074079d38012008023b100d118801802b0d800640f5ac004400801835030d408064096bb8000e03274c005e0800d2d08e860805c0806d4f0099e8801e7f19440016080002508001250703810122080082701568c803a08070c70108d8800c088eac90000908012080a87d00a26c8066,
  0xb5e5000d208007e1170354804e07d350001806fc40002e0a0d7c000208002a100da2080400800dd5149be0807e088927b00003c80aa4695b0014e94218c001e219bb8000ecb5ccc001e0237e00070303180008008039a1053380800a081bb8100036c80680801039071adc806408043af000354800c08090850004bc8014080d247000164802208867af0000308096334d94004a02aa700160080021d03c4508078082883b0001208108080069d0073b084806cb790002608014d5001064801e024e98002a081d8f900024480160801f990e33b880ce1a47040042033d78006a124cec00860808bfd00a598803008956e30000b8803c1e30b0001e020b3c001c06354c004a22c228007c0800e17025d10801a0b3954006419ac0400c806ace402680bc7b400020800989003710802a0805bc90004e480463816900042,
  0x80009508001df02a859004e0800a1301c32c80300800af300749480aec100b0001a8c6a44001008001f7012a8c802c0255f4004608001b72b0488802007f288019c08000b305f5808192b744c40164ad3554002801c50c00200898b6300001c8100329274002c47ae240052080e749002e388024593940001e07982400540df98c003c0823b0f00018c80cc08007c9002e7480020800ceb1903e8806c081f741000170805a0664340034081762f00012c805a033ea001ce080039708a66c80b408004b109de0c806c8fe29c004417fbe4000608006652e5ad080425145640052080040f006e58800201a9fc00300c4c38f00000480c00801d690016dc8006b0d0380040024f48006e01c8d400f4080303b00051c810a02374003be52d8bc008034ca9c005a08008271a6b70805a226c6c0022252978003c0680a00038,
  0x8ac9150000cc8036080375d0050d0818eb6d7e4013e081066d000f9880f608012b510c33c8316080001d0b3700800603e97c0026082779300026880180801af30b76e8802a692e1c006a08000a72a21f08072034d1c00420cbfe8000e0800d85017bb4801007d15402100810b890002f4804862ec7400aa081500b002918805a92f2ac001c3491f400240804fb700089481ca31c6a0011e0800fb31a0e5c80140c88c40358080007f041a54800e08051f5005390802804bde00006080e0530067bc80600800e0900dc8c80180a92e4000e04bf880054080112d092960801c08002090082c8805c08045e302ccb080a20800805010f2480ea0809e170005a88046080063d035acc805608f660b000020801008002dd050640802c0802795039fe8819603168c00b60991f4d00001081b0b86090007e08004a90af94c8142080166f0067b08038080035f06820083240ae818004e0364fc00ca,
  0x80277f0057f4801808092d700d9ac804008003cb009d2c808c0804f750004b4803a04c2c0001e084ae3300003c805a01cc50005a088b82900003c8054080685900033c81620801a6b07b870800c08001af035fe8802608010730016dc8088034a34009e716f8002f403ee780216080b4bf00070c8028080035900d83c803e4fc2a0001c7baf08002a0536ac008a6ab000000c7289580012063fcc0020099cec0022080815f000240805028d32000703afd40007207143c011c0fae14021c0802f7d07034c800488c26c00b408019790c54e480260800095052f3081120eb9a4000802ac2c001c080033d1a895c8030081034f00069c800c08b0a1100003c801e089a5a30000f080b628100c03b27a8740001e0c6f24001e08003cb137bc8800c08008ef20d69080500807c69000410800406f318000603e184000e08015c50294e08022,
  0x370ae402da08016d9001698810404edf0001208005c9019dfc803c08012bf009e8480280ad3f4000e0802f11009928802ed2111c00084c29f400640aa6dc00388f8dbc0012080042d004a80805808002d7b74e90806cd34d18005c0803c4f002bc080340800a8b0079c8803207c93c0454081a82b000b04800e081ab330013f0801c046c3800fc6d6980009e05df7401980801df901ce9480cca526e401f00365c4004e08007272b800080608d2c40007808014a1000f908006080206500549c8026080759700f5388010080026b0f33788026068dc4001008090c50036cc80500800ceb001b34809a0837a8003e01e2a4007c08002e35a55ec81a60802903007fa884c2020df4000c080755f001e14803608014991ec6b0801e0800dbd02347c80a60835405000258803208010fd015a7c800c0802340192b02be8007c0801ca3038d30800608139150018848014,
  0x800d2b3acb188020080f96d000128817405afe0015c08004ff07e6b880a8080033b253d488456080422f01f9dc80120eb688009c08000a7080064d033191002208000d301d3f4800c083f18b0000b4801e080a58b00c738805a0801d3f015b9480182204c400540405fc0006080024bb3d1e0801a08000e301a824801629cdc0000c09ec511000018809e08002cf0f1fc480460805b790103e0803e0800241007b64825e08059d1001018810627b97c01463622d000f010ea900040082470000c087fa8001e0805539000f54816208004d503c76881740a14f0008608001af04cec480220800c0700cea080ae080289700171c80020845c4d00010080c683a794002808072430137ac802a0800a9f00f5d08072080075117b20c80740d480c00060800c8300af78814a080023b0204f480843daa9403a005463c005008e42c00220800139020958806c08015370040e08032ce8e4c006c080038f01f07c800c,
  0xd48f2c002405295c003c0a6dcdd00000c80a2080357b0043088036080266f050d6c8068526e1400160800d8b13812080660803b9f027d8c800c080cb03000bac803208314e9000698804c08000ef017e80801e17451c003c080497300038480500820e1500094c8004080a76b0034148062125ea00064080005308000a3a3582900420f6c24002c0830b400e202377800420e4864019a0818e710019408432518e9c01860d0a90002222665c0024080044f2d5ea4800c0801885002d3c8002080e84f0006c8801008002390140b88048080009d08000df01f6f9006e0805d0b002b84822608001cf080038f033091002a730d1c000c080062b004464801e0800db70041888014080038b03a180800608a28c00340803cdd020dfc801a080287500cf3880789a0a18002826a5b8014a0800bf503cc2480060800949001db8801808995530000a880063d602c00446d18f400b42a0f7400d001ea8c00d2,
  0x8003d10c8c4c8008080077901cc24801e6175b8000a080006508001f70cc805006033f474001e060f78003208016150165a4800a0800517043c8080b00811c03003d60802e131ab4001808782470001148030080470f0003b4806237fe1001c0080074f113010841c04a218002a080fa9d000314801e167918003c73543000640800dfd01d7a8801e08010c102deac807a08016e500ada8806a0800a751f6044805a08010870103b0805a0800bcf00549c8020080366d0032bc802a08006a108b40880c408002393ea12080500260c000040466f80006a37d0c0048098b8c003e5100200088044f7000ea023c04007203a9c80074b930500072080051b0057a480f45ec31400084c24e4001608001a50ba408802a080004f07b99c801a08025ab002120804808002770300b080c0c140b00126052d44049e9710a800f00808329011968805401bf40003a,
  0x8193e7000294807208002f500754881a402f8e0006e08071ef0023e480d6922cf800680ed3380024080050b007f008006c6e48c004c15db3c00305fe41c0084083b48300012c80f2080e6810001d080d00805ca700c9908078080b53f000780801463a268001809d598003a07179c00800805cbf00364c821c10a82402880b834c01e608081050004a0801008008c32bae8080140809f7700c4b8805808331c300004880020805e490010cc809408024d90098f480061cfa1000600800c6d3b2950820602c24c01a80801fff01a994801e026dd800020851f67000254801c56826c002402231400140801f910c9a6c80340815659001f2c80440800fd1044e7c834e08f282b00002081140ba478023a129a94000a0804643006810800c093c48000c10da00002408014450eafd880a8039978007408254690003808244080015100de188006024e6400cc,
  0x8000b30800493025ddd000e2077580028b3d1c80054130b60002408116ad000978808008013bb001b38802e0800d1f00fb4c803805024c005a080208908778880d608000b50800851017c1d008608026c30309e0800a08a90bd0000248066080042dcd1940800e03059c0010c2e95c00427a2b000090080c005000360802c08001c9031ca88054c36b6000c602d85c004007c4c40026080580d001268801c08065ad00339082f6083eb21000374826e08005d10071e88036080975b00057c801846172400661c7fa000e003fd6000ee029b7401280800a61001bd48048080016104fc5480b49a2e14006c0806a2b0013cc800408038d7000e048006121b3000480804c010030c0801202b2fc0038080ecb900259c803a130548000601b1bc0002049e08000c080097700e1b080a0080010d080042500e2b1001208323230000b480e014659401900809e6f0066b48108080ba5f0004bc8138,
  0xe49d800967d2a640048080ec7b001fa48032080269b07bf98826e0800fa7194a6c81be1e7bb0009c0806f8f0043b8806a081a59300030c814c08001bb01e4cc8016080066500e1c081e008023f9000d80821208058970165dc8054039ba400480800647d1149c802808233b300030c803c08000f1141c0c800c0431040008080020b029be4805828a004003c07a16c005c0804963038a2c802a0802c23001c00804269d15400ba0873f250000388076607e0c00440834b130003ac801808001257a7cd4818a0800347016410800e0c12ac000a024f60008403ab4800440e7fb001c823c000006621b1dc00180882819000094804e424cd8004e0809ebd00058c8064080026b00c9cc801808050ed00f024800608005ab0fb83880480800c4100139880de0d482c010a01b5080280080004f703c08833c08082cf001e308020086151100005080163dac0400082d303400a0,
  0x20fd0000e0814a4f001534804e14e2f800a808006d903d478806c080060d3caf70802e08001a502f31c80428821b0002a08018eb0071f480b00b79dc000a08009a9002b6887220800e17091ccc80d00df35c01140800283007a7c810e08015bb00120080200807f330008c0802830f1b000080675e0002a03965c0012033a78001608002a10bd5c4806e2cf560000c906d5800283be3380030228198005401dcd0001e080050b05a72c80084ef694002a08342350005b080100800551043e90807208005ab047a3c835c473c3c02680801ecb0d10c480c8080023301309c81b6bfe49801bc0800463003950801008020110ba0308032046784002e08174eb0001508080080151f0079f0803a3ef27400021d3cc800060b256400100807f4b0006e4803808001f708002770557bd00220327780012086aa050000248096097810f000018803808475250003588028,
  0x8004d5002ebc800e4d386000f0174380053e080082901172480544072140018080254300153c80360804c0f01adc080921e16c4005408029bf027f4480661ba928001c080038f08003a10091b100060aab2ed00000c803c080151f000dbc800e910f10004629ddec009698a9d8004408539000400801127003d5080560f413c001c080472302412c800c06507c00360800515024318803c080030196b250817c080044f008de8801e02341c000a0801faf13f788801e0483e40038080026908003fd00968d000a0805675000708805a080124100af1480147f5bfc00cc0804307001d8c851c21bc3c00b228bb5800846510f00008023c80000405e2a800302666b8009c5b99e0005408c12bb00004880a8080f8ef000258805a0d64ac00c813432c002208002bd00c660801208062d70130a4804208012970b80f880680f44c800060faa240016,
  0x80023b1089308302080015b00b9448034593f04019a051c1000400800fad025770803c08000536964988048080102500d45880a40822069000b6080180806949005cb080341c93c800b408001e7080028100d7a10050080640300c080801c0802c41035da8800222658c003a0809e8f000210803e0800c617a8f3c8072080004308000e523def1009c0803ff1000578801c080006d08000c1392d010042,
]

theorem S0 : RSFrame.seg 52065334000000 52065334997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000054150455414045554104505114515114051551410510544115504501045514551405114101154110500115114444111054110404514154041101515555554515155554514555540554551555554514515515154514555154515154155554555114554115545115555555555515555555155554514555555555545555555555555515555555555554555555555515555515555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065333991808 0x0 D0 7517 = true := by decide +kernel

theorem F : RSFrame.finOK 52065334000000 52065335000000 52065334997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000054150455414045554104505114515114051551410510544115504501045514551405114101154110500115114444111054110404514154041101515555554515155554514555540554551555554514515515154514555154515154155554555114554115545115555555555515555555155554514555555555545555555555555515555555555554555555555515555515555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065334 * 1000000 ≤ n → n < 52065335 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065334000000 52065333991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065334 <= b) (hhi : b < 52065335) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065334 52065335 RSData.cov b hb hlo hhi
