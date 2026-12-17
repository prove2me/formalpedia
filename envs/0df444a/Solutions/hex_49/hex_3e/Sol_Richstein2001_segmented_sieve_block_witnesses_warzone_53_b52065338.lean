-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065338
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:21.321812+00:00
-- url     : https://prove2.me/submissions/4bcce1d7-503d-4828-9fe1-08c2ca0ba5de

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065338. Every even n in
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
  0x839749000524801808069c500cfac800a2c48e800060848f4100015c806e06052000c0080016f029fe0801c136e4800ae080033b3ad6f480660800dab05ea4080322e6e64005808ad5150000548096080360501b000807e1204ec00780a0cafd00000c807203045000b68207b400220808eaf003a80800608913e5000114802c0e881c012c85bd7c008e08000a77ff4b8815e08df2c0036029a80033c08000970204e88366080a6b5000dc4800a081737500208880668ef3bc00327b08f8005a207a54000a5c3bb000240800b033b09e8800e0802e25004a6c804008f88c001a1c6a78001c0803571037560801207641c002c0801f990030dc804e0e4a5800702adc68000608019cf0ef934800c0802a89000bac8012080eb390010e0805008007e1d67900803a080be8d000edc802a08011f50017e8801808020a1003fa8800e3dfa44001e2a16d0155c,
  0xad958001208214d3000144802008002e718bc6c805e08000a70800595015379003c08010390116d0800808071c3002ec08006085792900022c80ac08334430001a48018080031d11c634807408007451b614c800c0b582c01d4072bb4025c393c5401ac093bb6500001c800c1dbedc00060800233060e50801c086b9ff00004880360815ccd0005c48008038dc4002a080035908008a50048890166080b1e5002454806e080001d1baee0801637d10c014c0805035002734802e03c780002034b2c000701141e000440b04680048080040708007eb004409002227aa04003c08b7dc005c0802ce3002b0c80a20dc390002e0802419007434801a3da200006408c0e8013e0800649005bec838c0208dc000a0801087043170803608000ad1b7d7c8018081773b00140480020800d1f8898708012080dcd500211c800a0801537024fd8802a0345e4004a02cb70005e080158f004c5c81b22031500132,
  0x80035b01201880060e577c00121a5f98009c4347900068199de0001e0eac74001813b554004e080e869000488801608050fb004df480300800053083a54802a7c3098007a08b382700004480220800283011880806008051890027c08032082060b0000ac8742080295d0022c8802a080c09b000ad4804a0310f0000a169c74000c08013270bd81c8020080250700c88481900806c91000ef480660800043080073704e61900500800815003508800408004ff010290803e163b04000a0806a4b0018608026080440b001bec806001cdfc001847cd8c00043a56e400660800185036b70801a08002650cca9c802a080155f001628805a6e58a4006a059dc0008c2f4f38056ec2949c01b201b908002a1a14c4009a4483e000600806df7015d20801e0a743c00180805ea50002c4800c0800b9300d94480020f8df80006020e3c00460800115010f80800c,
  0x8009c7302370805008011630540b08046080006502a1d4801408006d3096104803a08000c70139088006591c84001808007550309b4800e80837000a808002cf1f5040826208008bf84b82c8086080023901e97083a603e3340066080023b0138a8800c080006d02574080260801273010e148040080c9cb00072c80180824a7300011482fc0801c8d02c31480060ac34000180805723000290801608009a36b381480260809cbf00585880160809c67003f6c8014031cc4007e0801e7104f948800a0801543004d94805a08018a7026700804e024024000608003770e3118802c15500000180805cdd001750801c0810f1b0007f880200800a13b1b3d880161cf7f4004a5bbd880072d83a3400662504d801540800c5f00444081320800df3101724804404e0c4012c080486b007784803cbed79400cc08c13401a20d8a680054080129700c900800608007bb6f4f8c80a4ad268401a402482c0046,
  0x80018d01ffec80060199500018082393b000120802a081806b0001ec80bc08138c03c00801bef009e3c82dc0802acd00cf5c803c20e72c0012080011b078e80803a08034f101908c802a37e55800300804f250027d8802a08063e9006d5c800608004a301429880ea1523ac0066028098004a37994c00280800de7136aac801a0801edd003dc0804c08002e30721c8806e76d1bc006c0803df3006e4480ca08000711b44a0801e55a94c006c650fac007207b73800ce080359b000a34800c06241c00460802ff5017d1880262923c402a44700ac026a08001f708005d500c3c1003e03662c0030082fd970000ac806a3cfe70007819eae0001a354a7c0022bafbe8002cc327d000c62dec540034881f640008161674003490a17c00261002d1f00110880668ee91c006c08cefab000014804e03695801aa08030cb0015dc806a,
  0x9c4558001e1abf54023a087c68008e080044f085ee4829c3230740022042cf0002608000e5080070901930d005a08014cb000eb08028080107b001fe080720804a4500a73480380814a4f00015480040a4e11100000c801408006fb028544803a0800fe9031a28815e080016110ebe480167faac0001a08096cb003c64801e021890019808024f702bb208006080137b001db480040801f8502ccdc803e08003f508006a1005231016c08011ab0089e8812008017230378d8806c08001fd011b2080547085e800da08000c54ea48c809c385d6c000a6000d8003c08034bb00cc00801808005f303de90807e08115eb00018c806e129c0800f00801a87000cc8817e08f46c0104080538300571c804e60d1a8016ece873c00220803c1f000a08816e94f7ac000e080e6d5002e60800c406348001e4fc70c00120a81795000008802a69a6f4003402d62401560809b9500018080060801d53039684800c,
  0x80085f01ad4c801e080199307cc4080d008018710229e080180800cf7143970802a080cdc1002a0c806c1ebcf4020a082d031000090811c3861c80232080017f00af14800205af1000c454eaa8002a42ec94001408088ed000974804011676c00600800ad9002b5c806c0815e4500015c8066095ad8019a08027c5000dfc802a3ce360001608dcc61000054800e0800119020a28801808026c9003e1880120803b1100143c805439077c003a5ae47801ce08004bd0037d481a008028c100d69c80120815ffb0013b880f60ca13ad00000480ba152db8001c0c76b0023a080080f01f9ec80420803037041dd8805a0841d0b00018c80300801bd1002e14806e080ac9d0006e8804e08009ad01e26c805a024c98008e08001cf04baec803808c450b00007c80f00800281080040900d40d00340ee5fc00020802309008ec080641395d800245c15d0001ea555a4000208001eb3e6890803408039bf056aa88128,
  0x356e8002601e244001608011fb0764a0801a0810d9300013c801e045430000c080109151bfa88030080665b01b0c880180bb3580082081c6c001a843f700096539b6c011803a86c001e08019330059e880f202704c003a0802bf9003ae080920805a3b0043dc802808049d302222480725ae5c801580840229000058808ac52394003608c04800ea080035b01ea3484c020a27c003008003df4597a4809ea55b18001601a64c004408011a5000e74804e0ae52ad000008802423d5f000100800c1104f47080120801e8904350c800e0c56b0001c0802717002f58803c0800107659640801e080089b85643480480807897008d6c80e406561c01346aaa94001e0818c4900015880a204720c002a0bc5f000340800293186b5880500a234bf000008806a3904a4000216a8700024065498000a49b8dc00420800f6b016dd0801a,
  0x4450a8002e1019dc007a08009fd00d4f8800408012cd0c09608014553288004e080ab89000c74808e1989c0009094d1600036080374f04719c8012080015b3419d0836e08003a901146483540fb9b4014a024f68002201d00400080e7c7400240674540018063c34003008007c302560c803a385728000c0801e3d0a80c080660803bff000ef48006873d08007e08001752905bc80e4096172500000c807a05db300090080044f1e3d1080040ce8080030080b8cd0064c8802004844800341b3a80001e08120b300039c806008003290403448066957258016a08083330005cc80220801127023d60806695982c0012080e9d70001508084080020b204798803601f5fc00aa08001e700e018806a0770c404ce03130800200800611010bb8801cba72000050a326e0001c0259380024080d1d5002a60808608a573100001c805e,
  0xb2323000a21c8cfc004a0800a930133b8830c08006cd03aa008274031098001238b65c000c0807d7501770c8026084481f00019080220800223d7db04802608000ef08000fb1ee80100060894bc004810b9a4003c08034bb0100f4802ad73de80082038d3c022e080b03f007f088012b1311400504757cc006ab5f3200008081495d000cb081140a10b57000008801008007450898088074086fbd70000a08130028200009e0800c77012b84806a034e30000226168c001e080002f08000c5babb71000a0802a9703cec4800208020ab0055a88078080016701b60881f6366d7401940820123000cac801e0804dd7004d488018128a380058080028daf57f88036985d1c03922567380022080f2930019d48032021c4000760247d40014080cc1d0058fc802a1457680030041438004608157030006cc801808000950c0d2c80380801b59003a0c8028081a5790005648002,
  0x80159104d898803c0803995007bf080240e8338001206d5e40002094f69900002080d206ce9c003a0800281205b7880140802f7d006320800a0800dab00126c801a024c280010081a62f00013880380800fd301de4880ac03a77001a00817a010000b0819208034c901192c801e0e2f90002258f344000e0811b55000290800a57f84c000c023e74007a40b350002a04b10c00640200c4002c080ca75003634804c2f784c00e408003fd535074803e08004fd01fe40821a0801c27179a24802a1e9108002c0da4200208080017b064170803233d2c400ba3212f800d8080de610001b880284ddf78001808003590081488114083ed0d0005a080a4080009701da68804208000e5033af480b8080179f00845480aa10df900060665cb00034080050b00d008801e0801c4f000b34800808040f70081748066080011b9fb770806c09b398004001fcc80144,
  0x84a0fc007e71baf0004008012d10341d0809c081779d0001088006844b9c0024080094d03eea48032063ce00090043240006c0802135010cd880420812fe90003ec800601bc28037008079b7000498821023a0d8004ec92afc001e25da00000808011a51e1d308010020a90002608002ab080055d0066dd001c083feff00003c803e08008bf39bf30806c034fa80030140d2803cc08000e918ec00801203eaec000a0803b11001698806008c990b000018805a080036d106554800e08004630375088016082083f0003fc804e319710000208002593618d480342a6edc006e08659590000388058080068500cbe8801408064030038908054081cb1900116880220959640032080017f3922008078080813b0004f0807c081d1fb00031880560c525670000048084080003d0ab43c807608027530c1b48817615e41c0084080243d010394806008035ef00193c80d60c72d801f408013ff01fcf082d4,
  0x6979f0021c11d8d801d208000590800065a2048d00b62af69800dc0a16d000200800251015eb081b005ff30000a0517bc003201f0d8000603ab4c00180955dc0060080033511abd4800a0801639084af88096080121d4953cc8050093814001c05c7e40020024a54004007b75c00a428073c00067eb1d0001c08001e748c37880120806fd7000bf4801401d524010870ab9c005808a57c00260844afb000460823a5f1d2400901e86140058080011b01b2048026096410001c08001614d96b8801a029f9c00400e6f7c004a29983000101292d0002408001fd343428809e08011e703b5fc8256100001d6b2ec0803c080063d01bcd8802a080a6f100054c8002ae60b0000608002f988fe64803408008c33e6574808403867c00b44536b4003608046001e002f9a0000c0218b8003e,
  0xa7be2700000c81629292b00032080032b004dcc80160800bdd0a9080807208019b100654c81b8395fcc01ba08036bb000528802a2dba6c001a0d3af00006080041b2160dc805802784c006208000a3179350811a0803b5300947c802e0808fb9005b208038080275f0209b0803608031c300397c805208018d1031ce0808008db1c1000020802a0802027008e1c80ae0801b2f0009d080e20801d89020544818e0800e1704a3b080640800a932919d88024080006708001015acf010060780b4000680803bff0374f081e40802185008088807408001c1037840807c25b768003859fbe8001c25de20003c19a838009c08005cf003210800c08144250030488078036d08002a08014e7022bcc800c0800af3002e5c806808024bb07ed1c803c1a32840096080019908002c505c93900b408419030000e0800c0800f17167998808e08162d10005948002080009718a7f8801801cec800240a369000d00874971000030811414f388011c,
  0x42e680012080025705dc1480040e886c000e080100f08f5f0809c0803631000598806a08032ad01d39480980800af302c2dc80f01bd61c0292080006d0647d0808454496800140801c33005620808e080014b39c0fc8096a9a3880158080041b0d523882e0062bc80038936fe800220819469000144801a08000710cd3c08036081e031000b44804c0ca65c00440800509013d5c800a080009577046080600ee1a0006e08012b3001034802e080023b08003e501baf9005a080ffc7000bf4807a0800125023680803a22e96c008402c1fc007e080585d00064880ce0804d6500b63c8132080052f052288827008004e100585880e40c5c2000241a13f8002a618dac001808003e50054bc800a08001c916c680802403de780018089680f00001880260266b4001c179c4c006601ff980030080003b080032b13eb890162081567f0002c4804408002870065d482ce3d5090003008003d105caf0801e,
  0x8271cf00010481720800065044d90800207019c00a0081108100320481dc080880300063480340801db700120c8018080013d00e79c80323de068001c0803daf000720801e0800a8b004ee4806c08001cd0c1aac8032095bf4b000028810e08005ab18680c802208003cb723f48813408021dd1089a083c60c2624002e0829cf3000948807809d9980006031434004a0804de100902880105f4498006609b91cd00000c803e0803c11010a80805408047cb041d58809c2bf720021a0800655002754803201f52800340825d81000120801e4d9b740032080f2f9005c00800602abfc00c60800139152488809a087133f000054802608003f52d3cc8802238706c00725f724000020823b3f000424800a0d81080012084ce400ae0883873000048806267b4840022080026b006de080421183d400d21ada3801c2132aa4002a0801d350193e0809c2e1d180002080040f006b6c8066,
  0x80074f0bd7508002042d9c004e080076109cc508010085939b0001508050084bda90000d0800a080063d04830c8012080038b71bf68807e08018fd00d614801408131e3000c2c801e080441700b5d880100289f800a808001d3bc1738806601b5c4005a0801acf056b68801e055b240026080130d3523a0803a01ee4c00c202f66800640800827a2b6a08096080025f3b8b6c801407195c001008030230309e480620807e730096f88006080cdfd000a1c801e080009d08000e501af61003c0806b750005f881b408000250927c0800e05aed4000a08007554206908012085706500006c808aa13088002608000f108003b9054f35007c1486a4007454d3f400600fb8ac0004080553d014de480d27effc0002c9b93d800c00338f801120d1bd402ca08038c90102f080660816cdf0008dc808a08016d901407080020366bc00ba080411500edf8807208dd7c004221de50000a080184d16f2248014,
  0x26f040030081a64b000144803008201e9000f3c8078080016f0d8edc807208084230014b880180815d250005588018158c580056080b9390007c4803434abd4000e8fe208001e57197c0024510b4400900803775004414800a080860900a3b0812008007d30c90f080bc085bd110001b8808208f750100003c801e08289f9000078801e117024002602fdd000064ab2f4022c05bd4c03547dc13c00741bb9740070080008308000a70d0aad006e080085f3ca3c0805a082db350000648018080a3090067cc804c08721c0018101de4001a080004754826080040a2798000607d94c001e0808cad0002d08002100184000c05535400360804c9900faa880701986d800ae080524b00204c80380800b510e9854801c08001eb0417fc81044a302c01c6409e90002608021c7000884800408117710005ac808a0800a21832128806e080040f0b47848684080003508000651e21ad003a,
  0x84743d0002848060083471b00067c8064080dbf70001a4832c08010730077fc80b20800949001fe080320858c03000244802a22907800fc35d9b0004c08001c1021f48801e2e584c000208009fd06b10880340800ac1a6a9d0804a08001f309b9b4800627ba7000241c86f800760803fd30108b4815e080a27900022080a2080112d0317548028080224f000a8c8066081c8710000c0815c080004305f5c880bc0800ffb01fdf080220e610c0084266a84000e08008a50049d880a67cb62401e60866dc10000f080623103c400460edcc0002c08bc4e5000038803c0816493001910804c084f2df000048802c08004192e84008016c4ba1400140804c6700034480f601edc00016080007f0bbfec80060801d0902eea88020080f805000fc880220ab3fc0072238c20007a4f4c8c02dc075c1c01aa01cfa003c01658e0000a14136c001a0fc4d8002e01dc040018,
  0x81cf4b00018c80180800493015abc856c02e1bc010c0802065002574806608000e90106f88008100004f3507688028080947b0001c880320800ac1459cbc80220800481039e1080445b94380004080006108000bf067321001a04f574001608013c3014880807a0d349c000401f1f4004203e100004408b620f000038800a0b80d4001408033a10013e4803430dd9400140811ef3001574806c0198bc03be08044bf00c5588020130b08003408064db0039f08012082d8d500018c80420800139080015d00cb29003e0a9de400780e61f400520814369000108802a080109d00c41480aa081e7610000d080120800f5b002b548058065d24009026f7cc000e08002830757c0806a080032901fb5480360801669005d0080d8237270022e0802ec300135c80060bc6b80038080002905f368803c7cf0000024080700f013768803008004e1005ea8800a080319f004644805a043290002a09d5e4002c,
  0x3d1178004408000ef08001070a94c1009a080028701e63c802408006d9047f7c802c0800a1f145934807207c558008208125b9000b3480320284e0004808008dd005690800c0804aed00210880820438e400140800199021e748024149a8c002a01e9b0003628d57c002408026650737bc802a375f5800a814340800180b3f1090000088046120c9c0536033f700016ad514c0032047c20010c080020b1505e8813a0348d4001c080574700936c805a034c3800780835465000258802a08002cf06f8dc8030082dac006e08062fb00f488801e087b5400400816fc900108c80080801271028144805208002650298f880566e12d4002808043c700b3c480200801091003b54800c67e3bc00220800ae74702e08050081f9090000808060080217d0086c08010abd1a0000808002230220d080340800ad9014d488014080025958c0008064080024b2bb1c8803c0f5640022e,
  0x8001b1023194803c0801c3301f81c801808000a702800c801208001fd045dd080720855b4d0000ac810e0800469c9233080d80800fd900154080280cd9b0001408002bd041bb880043c1ec0002408021c10f8c2880bc051f8000040231d80012abc2640012080cd93001a10800c08043330047b8804408075f501b6d0801008000e3082a1080d2080009708002cf02ef4501e808085a50001dc803c0800481015fec809408002ef175ee4800c0f4c14007e2f1ac80284084a400154080bce1003a688050080075105913880dc0802615040440801234dba4009e08000c16129a080b4080008b08001011c2b39000cbd3260007803d13000280f2b20006609daac00306286bc00320802303002350803608023dd02656480220800251007020804808295990000f0801e080000b7ff314801e080013d0e7d3880a203674401d60800d87036c588166080492b04052480f008000294f6c4481bc16bc84011408034450007bc802a,
  0x800a9f01932080080806cb3003c7080660580ac001e08004d50ae7b88022080025100b67c80cc0800c89089cf480c2082315f000fe8800a0800c6153d4a480d204ee7000140801a031e627882940916a0034812a9f00028080050309a140804e080107906f84c809e086ea6b000088801608003d117ddec802c085494900029c809008017ff0022dc811a45c310003a1bff3c004808003fd0047048012080084107f6c88014c53840004c080976f00085880420800cbb03537c80360812e770013f8802408001b702a030800802e8a0000634d954002e08328b50007f880a40668b00006080069d00312480223919e00042080e9b90025bc804802f9dc000808023b10028b480407df6ac004208000bf2e1aa8802a0800e274f76c4807e08002f904fb18808c02801000baaf3bac00be1d0b2000c608c36403660363780288080044f01dad880320801ef70557bc8012529030005a,
  0x80069d042200800691cedc00065b18d8005e5f750400242e66ec01500809287000d5c82b40824cef000af4811e2d8760000c08007370363a880800521a80034080002508002c514c3a1004a03d88c0036081a25d0003e0807e02b604001208383f9000100808a06020c0262080009501ba08803c0de030002a0af64400668f9250001a082452d0008fc80ae0332000012080041905a2fc80460802c7701e450800208001910090bc806405ea7c003226de60003008014b700e6c0800c3893180058085997700019880a8080065b00b298800808010fd42c7888100080060d00487885121531fc01b0855f1400040801c2b06f54c805402304c0060080037767590c802a08000c10168f0806c09b358003c080018d1a010080021ffacc003408046270023ac801e0804b5902962880fc37716000060801a350189fc8014080b663000d84803c044714000a,
  0x3ca28001806f4b80042080058f0ab98c80580802c3500620480322a782000360848b6900019c80c405a90c01881294f4000ab76948002c080016f092cf08054080023b00eab881320865ac00d605ae58001e0800b51001f8c800e08000ad080021d1c3f6100060b7f44002a081681d00050082ca7777e4002e0800035b04a5080a4023408007e01acd4003a0808baf0001988054080ba7d000b1080080801c8d02012080d002a60000560800ceb01528c804205f0f0001c08002e30065588072080aa59002cac801e4e48480032067a74001e08016ed04b3388336093df1500002c80760dc38000a80b2890001e0c696c01ac094d05b00001c80b808020ef003b7c80440290cc0054080018501222c801208159970024e8803408005090114f08030080015d08001a300dd11007a0801f4b00dbd482d40b7edc00ba08086a7006f00804208213cb0000b480363c79b00008,
  0x5db980042040f04019e18a2c80046085510500024c8074088353f00004c802203f090019a8e39f4004809f13c01de0808b130052508018080045500516080480cf270001e0812c13001ca4801801cc5c00483328a40072080b015000ab08062a2530c015008009351b75448150081b64f001b5c80066a766000d217ed3c000407086c00420800277d3d5b0807208006fd35e3bc801e0bceb000501dadf000b204757400323a8f28001004d358002a088ddb70000b48008c055fc0022080013d0abf60803c081b3fb0003d8802022abd8002e1da09c001e08005bf06c570807a07fcf400709e094c000e08e439b00002084d882ac100054554a48000811325801180801b3b019398811a08018770063848074088505d000044802a0800e21002378801608022a3000e1c800c063594003803e74c001e,
  0x80a0f100501080aaa06d2c0028080008b08000c12f0b2d031404a8e40048c48094000ad8d08000240799980018063708002001ba48007618adac002402f13c01040b24b400220801f4b0038588026868954004604da30001219362c0006080005908003350df2c100382099f000660801f9104274c807e04aba8001606f0cc00e408000f108001fd0367ed010a0800e0940b80080220800a93500b4480ea11a1f8044a43c1dc002a08008594bbd00800c08029210474d880807de6a8004c3391b0006808af4630000808006201f44003c1952d40018d88f8c0016080016765c6a0804a080020b033ba480661ab94000360801d23003974800a08008f905cac0801a81563c032e08013d9036570804e0803b11005ea480200804fa900037480221bc75000242adf98000808053950061e8802408404690000b080600801795004c108054,
  0x800a4904ff80801805391003d20aff1400d40800095021efc812009a6f2d000014800a0801ead02ba7080080409a00016080026b01278c800c081ef1f0003cc803806fd94000a1ce22801a408000f10a8030805a080770500096c80380802f45000c34801808058ff0008a4802ab85e9800826005f400620ced2000847f3028001208052e5002d2c801012b91c004480b864008a0fd0e8014e0802221005a8480e0a690c403d02f99c4008a08002e300739880140800ae7003d008012080016f03a46c801815c904001c157adc0032578c5000281515c000240800b5d04ab9880ea0b79cc004e080013d35d1f8800c0511b00020081d6bf0001d0803c083f06d00047880ea03b66c01860801df501304880e208117ef000c0c80083385840010080434f00113480240800bc32a28a4805454a97400e6080314b0078e8824408008ef13cda08018,
  0xed8440024621694000a080260b003240801e08117f7000e34800e9ceb48000c15e9b00018a9a9e0004c08155f3000438803e08f954b00004c80940370140062080020b0648e0805e02e29c00960331c8001208000bf3f25148014080136904153c8022b594e80008032cd801b008017f501419880dc080015114040080540429180060bfe03800b41c00b0020c0800f5913ef288262073e0c003e080017fca93d880cc09c440001050f8200020080358f02c120800c0841c4b000268803008786c100006880120647e40004d8645c006c080006705d45c800208171b9000760802e080303b000d5c8002080acaf000400806c07c358005208e16400c8126be4003c0803161002f2c80280bbbcc000c08017270dadfc8018080123106954c80868405c8002408006fbbd0f5080284b42c0002c08012b500956880fc08001f70cded080b8,
  0x842c7700014880040263a000c603d73400080801f97026c5480960f7e5800040801c2b0032d08078080623b008ee0800608024790257ac801e08001b708002f5025bd9003e11047c004e080269b002740804808000b308000df2e56d10046080004308001b105ed95002c952e3403340a6c2ed00000c812c019b84008070717c03e42ee9f400700806887005eec801408004cf00669480528347c80002369ac4004044b6bc00a2034170005008009eb05b270800a0cdf14004e384600007a07c22c003c990aac0018080568900676c800a0802a2f0062108018a13b200038080015b1a33908094080069d18f978802608001bb0136b480403736a4008c080024b009b6c80a808244bb0007548084037d9c00580801b25008934804e080006b080022305910100a20803d21007344810e080036d0040e080ba080062f004314810805343c063e080194501f5e08084024e38001c0800d4f0225608062,
  0x1e56400aa0802225016f30808208866e700003c808c6dfb8c02bc0800dc95b458c8032096ceb300002880ae080a745000394807e08005ad00a460807221cfc4009a289ed8002c080271901ce7080ee080015101674c817c0800eb909932c811a0874d1d000058800622385c0040c51324002408032b70056ac800c080208902c04c808608004cf165dd080305622b0000a01f62c003222be98004c02be00005a08012410087fc81d0083dbc500013481a4080f22700190c80ee1db2a8003c144150001e080204d001c5c805014819c0012080198100989080400804b3b00261080420802e1908760c802408004d575cf6c800e96b3f8000a6d78d400f0080283f0047ac81b00802849001554828a0801eef001040801c08072d7000be8804208004490c94bc8062091b5770000408078101d1000e20800a3d031f8c81b210d818000c080357b023210800408000f11c06c880480e7a680008,
  0x546b404583921ac016002de1c01f8c70a0400de206ef8020029df2800120800119080026500cddd000a08001c10099c08020623a80000cbfc8e8001e0807633010b4c801c02ca6c0032091d5bd000010804e2a85640022080cc41002190801208003cb00708c801a0802eeb003938803c080098f01dfe0802e0800a933936e480ae0800a99003cd8814607c334004008003fb00494480f2b0e8e80036080151f293b6c800405cc34007804d61c00020543d0007808002cf3a3ae080c015aa6000282221500188080028da3d800807c08348d10001988006029ea4001e29ed40006208017cb000aac815408d881700006c80020800b93068750804c174288015846c4c8011e080220300990c8026d49c80004808070ff000550805e080971500c12c80120915cff0000308012021084003202ed380022080121f0734ac804445b594001c,
  0x27e6000244a22e80018058568003c2a4f100076082b3cd000a7480380806b9f0037cc80240801d89000994807608004eb016fe08078192690003e03f1e40010271e9c003008011e70808d48056089128002224c144006836c67c00a8080914500170c801c08004cd259ddc80680800eb105e21c80e40b29e4002a01a3c0002aa761a4006ccde82401321d665001aa08044a104fbac84f0080101f002d24801e3f74400048080025f00a410804a08119ad002ce48094125ea400120f1590004e08375d9000204803208005cf22f7f0801601ec6c000e0818d15000158804e028754002a080a3e1000dd880280801777012288800608c001100003c80b6019930000a0800a133c561c800c03ec94001429c27c003c0807825009afc803008013f90017cc8070681bac004216b0c0001e235adc002608004b100cdd88052,
  0x80041b04aaac80b208028bd02b9b080480800047d39980c04a080c81100236c802408034e1039ff4800608010c101790880160800da3003a8c800c08008bf0025d4800e3dfad800040804ed10003f0801e080020b00c99c80260893971000028801608037f1007e6c80060801c8d001ad0802008074150048d0808e3bf7e4008a0800061261600800c6a5b280048d87c6800620224a4000a03df80004408003370bf518819e0886f9b00007c8046080009d03b2b081320800f6b003bc4802a077aa802ee080013908002a505af55005608040f90026b080820800dc700d2cc8138028884002602b63000160800ad90f729c802c0b6c3c00b8465e640042c8239801c2080017f0156fc8008080022d00e464800c08010f106d6cc8006117b00003c08006cd5dc488802808b4e80032080028d2690448180081de81000094819646bb5803ba66c60c00600800f2938924480020801db706ca30802e26b3a4001a,
  0xb1f58002812bbc80018b0dd9800320802f41005684801c08004c100ca7480660531c0000e080044f004d8480960801b6b000ab8806008002f900a2b880220fe67c00b40312e400b40503f4011c0809df1008d1c804208002f500590880b426ce000390b289a00022080315d02568c804e08b2000002080244300316c816608024cd002af08024080082100f288800c224bb00018080b1b3001f20802c0865a67000038802208002ef02931c80083985b4000c0ae944001608008593e343080240702d8004808297bf00019880ba080016108002ab03e22d001a3947f00010080017f033810805ac594b4005403996c001e0962880036366a44003e08002390149b08016037b24004e08016e100fac880b40801a1701cf20820c20e94800b206d6bc0026082d63d0001b8801608fa240152026f48031e080085141329480a008130c1003b9480ec,
  0x31e3c00b00800a99286bdc80420801ad500aa48804c08000890bc700803c08000fb39c948800e4a2084003608184eb001a00803408002516079f8803e21a2a4002808082b10006fc80b40672fc00d4080034708f104820e0801a8707602080e4080102b001728840a03a7ec0046081ac950000a88198080dfb5000bb880180800061080009504ffc9002408aed00018acc0e00044138a28000a1546ec002a08016091ffb908024080703300160880320807243000a3c8022042d80001e08004a3029ab48008080b1d3003464800602c068000402796000620814b850002e480780800425003c6480180800e21004edc801e081e2ef000100809c0801c13004bc8800c08008277de73084800800f530daa10834808019a30032608054081a9ab000ae8805e080b2810015848042080029308ad38800c080051b8c1ae0803c244fc8000e48bbac00963d5620000abbd99400360800fbb084ea0804204d55c001a,
  0x5e53d8012802ba0800420803a270040948126064738043e08009c7003e1482b808007ed071fd480540801e17014954801c08076b500a3bc80260800977bd78b0801c08233b7000408805a0a8ce4100000c800e0f9338006608029e3008c9c802e3bc5e0002003d16000280800683080085f0031510012080048b010cd4800c084f0070000fc8012080017b44b8308018081b51500054080123a9eb400261e27b000d0085385b00009080060f6e1c00240a7544000c080127d012414801e080092f4e28c880320800dbd0168f480960c035800600803c65006bd880a606d8b4003608051e302a90080542df7c8017c052ba0024c0800b034e88d8808208011a5001cd4808a080009708000e91bff91000e080063d008a94843802032c00a6077118003c0800a85054720800608006df16efb480141b03d40004024b4c0014160f84000c2baa5c000a08000670456f08014068fd80016,
  0x800f1752cf38801802f1a80044136a80002a79d374001c03e694009807b934005808019db018edc8074ab9f5c00d6082c7df000a8080e64f230401d4080026b01e79480040801915007c14801a160df000ac0802d430358c8800c0223200032022b4400247bd504012008174fb00019c809a080013d046ec080440800fbb03bee881e41325d0023a08022e50b91fc808a5853d800f6901fbc00180809f05008514800c3c01d400184815b400c80a633c003c080019115298c80342800003cf0864c03c0ed51c003e056aa0002420cc78000a0832ec1000054811a080059f361b90801e01d2a4002c04297400360d9810000c0df8b8003c0804c6700a280803008005d100bba0802a080b3e1001e8c80306fb7d4004008000e30156cc80066620a0001418bb78005a02111c002a08edc0d0000508034,
  0x9aa60004e0800e9b22fef480240213d40028031c74001a08008c32f5c88800c17522000640805b25000b8880120800c2553163c8066084e7750001c8800208011e70110cc808a08df3b500001080424314ec00180dd35c0064025104000609a47cf00001880cc756bd0015205f834032a1cbbc801200805d0b0040b88370072ac8002c08002e7214b408030080795d005d2080160a881c00120801df900fe10803c08054d10082c880180800d3d275e688042080062f13f86c80020809815002060804201c87400165138d0005c080b17900027880100800db700ee38802c0800f5b0a8c8080521bb664001808002cf019194800608d0b55000060804e08090730005c480740a385c003408009ef002364835c08000ef1d4c8c801e3648400016080b7f500b3dc801e0801c33001c38801e08023d503252c805016d534001c089030100003c805a080875b009150805c08d372300008880d0,
  0xa95b0001c081b1cd000108802c0800455095e00803a08000a7183e7c80800800ce3001a8480342ba12400360800139082f0880380800239a7a50880660394ac0088334a1c003c0b8b6c00c002cc04003e0802921001058805804a8f80008080263500081880360c1a6c0070da3034001217ce08043e29163c003216b30802624f3d34001e5acd0800d40800059047540813811b130000c99d5880006069c1c006c2a1dbc004208524650000d0801808001250132a0806a0800709215b2c8018080a2d7000954802008bea11000014805270f638001a62a104001008198cb001104801e0236e80078080305b003fa8806002b638006e03bca4016c0291fc00f608004932262a883d2080013964149c81b008001150e2b6c800e10000df07d54880100800097080019903577900c20b591c0018080386f00063480720800b3f0059808030,
  0x1e63c005cc7b2e4000a8c4a38001203aca4007e01d8c8005608ee15f000064805a0f33b8000c09359f5000020801610ec5400620803a1f009310808e08114dd000144810e0800ed100136880420804e8b002b5c803c08001f30fbc3480020f03680016080009508002dd0bd17500620247b8000c08002330459508004080025919f5d8807a2e497400220802d65058d10801808009f701aa00800e02ef6c0046069288000c0800b1119ddc0800e085ef4500007c802e0800281010c68807e09879c00200800c9101a4ac81020d5098003408002410073208024080c989000f1880487cdc880066080061117040c808a049f980002c47c9c0058444954002a044b2000660800dc73dbccc8194348df403883fb25c0116080037104a8d0814408001cd00bb88801c0800e8f212b50800807922000f00800dbd002f80800a081541f00111c805c02ed140012,
  0x2a0a00004e1473d4004c080027718cb34800e0800aa9006fb0809c082abdb00014880280800329a642c88018524aa800aa18be3c008a080316d0005f08084080074b027c988208022f68010208008f951edfc81560801231003ee8803008028130025f8802603bce40034080038f01d934802c0c2854016e717280009a0d9b54016402b5d400820802d4d005280801e0802cb703b4848180047ed4000807c874002a08008e100652080222d852c006617ddb000020849ff100009480a218be7800b2080753d000b94803e82fe080010137ec8006e1be7ac00401000af10121a4809208025cd000d48808401c60000760810dd100012c802002e034005a08047390004a080fa57f75c01ac080336701c96c807608004a9a201c8839808018850034b8820401f3f0002e2f808c00180270e4002c08000c1080012558a30d004c49a76c0018,
  0x805e0d002c9c805808a2ed7000024800e084f969000040801e08db01d000074804867fe3400581868c400380803d7500e02c814208001bb017f7080f8080aa5d00356081000800083080059f0226e106a40814129000b78804e0801efd01ab648006911e10000a080013305a26480066d5db0004ac9ceb400040802d3b00bc7c802a08007790cd860804e1bafd4001e080001720d5b880200800e9b05f4c88012084144d00013c80120802ab908f480803a0800e17003e4c800c08000df08003a90363e500123bd2d0008c31a188002208003e500438c801e080587b005bf8800808013c30f01b88034085e5ef0000c080080800b65540bf0804e36ae04002a360ec0023808031670297308216080013d025ac48012080006d43350080ea984ad4001404c00c006a080059305aa5081b6375e94021e08001e7131e8880520806e75000354801408004e1004a2c805a185828001e086263b00004c8048080021d08002ab007e8d001cdadda40002,
  0x410e8000c08003cb01d7c0803c080008b246a9880ba0801f9d08e74c82286cb1e400600800191036294800230c140004e3563cc00909b93ec0034080065b015294808644cef000521b437403000601ec007e3d84b0001834824000380805f470023b0803a0c7dac00d40802add0d0f7c802e08023ad00cdc8802a08001c10305f480920804955029aa0800608009592f65948090ba7154000a0802159003360800206386c004808bc0f300004c803c0801db300703c80420882f8d0000b0802408003c70083088006080062f0d4594809012412c04b00d82a401a2080037303a968800208068d700046c80462895a800140fe0c0004c0292980030079578009c080569b003810800608021e90724d4803040df7c000608003fdda5b48804401c310000a27be4400260807bef000550807008000b567893080508172b000100801f970253b08002,
  0x80227506d040803a080049300e75480021cf7480186174164006c6aa1bc01ec061ff4019608001bb009de08048227a900194022c28021c0805fa101a110800a118d7c001e08359cf000060801e038c040006080033700ac08804e03f5dc001a080325908fc0880100806817000438808a06b58c002c0809d9f00908c801c080002f0800125076495000c08016d9014f4c809c080042500f36c805a07a340002a081f69d00012c8020080ef1b0016048028085c6e1000054803c4fb9cc008008132af003e448094693d5c00200d0d2c001e9c16c002a64886d400de080554f002738803a0802209006f6c801e08001253f37c8803c1218f0003893ff20000a08b1f79000054807408003ad1195f4804008200b1000174802408002a500cabc8036080031d1fa670807e72af7400e008040eb03d894805a22bb800004409f68001808027c1003738801e0622a4005a,
  0xb8eb8000aa79ae400180bfa3c002a080006b08001852b54810026144adc017208103a3000330803613c56c01460802a0103d14880842ea9500288080a699009ac080421d607400040800ddb002934802407673400620801eef006038803c0fd81000f00801aff0022308048080038f006340806008002390d520080ac0805d3d0007988006170364000c0dca6400660800e710c17888012518a2400321deb10009a081902500026480360801727008310828a090dac03c4080630d01d0f4802008a68fd000044801c080814001a070138007c08003fd004d7080e416d5c80048021858004e376a7c00120801327000fa8801a024724006c8e421c001608001f3027f0080180807243011c70802c080328d003e18803008e9ab3000028801cb844600054028c68012801a2b8003c0800c411e3910800c3cf028000408097490004508008,
  0x1b654000c08003b9009f2480540800fd9416a8480260fec2000421d718400228049d8001402a410002acd631c00a608005e701365080720874f33000024801a07bc280028080094d009a388014080f821000140801208550390000ec8078080020b007c548054029eac000c080316704b55c8036080004f0c4a80803608014330016b4811a08018d102672080460801b73000984802c3f39ec004601ab5000380801d9909b8008024080008304e0988184080033b1b6450801408001cf080035f0087f900220800617062b8c809608cf88002a080078b0051b480c8080009d071dac80a8ad5a14003415bf4c006c08050ef02eaac81e004cd7c006e0808759000238801e1056d4001e0804f190010d08012080013700c36480540800acf002aac807608010b1000e2882cc082874d000c40800a9cc3b4005007c8f40004082596100009c80063be0f8001e4e8d6c0006084e59b000090808c,
  0x8323000c408001af0126d8802008ceb81000038800a081fde30001d48002443ff0002401b5a8001202e42c00542b3774004c080642100041480ba08003a1009f9080cc0242280090080444b020a7881be0801cb5039e7486226f6228000e083670300004480300800bb7007b5c803c577e5c00180808a5b00718c803002518c001c03602400120803659011748800e49b4540012094b8670000288040023cb8005608004bdb2adf4801608000e30a9a40804208000c702979c803c03cedc0018080085f0064748006089142d00004880240808777000240803831051000540807d3b000a8880120810e8f000364803009c230d00001480b208013870117c0800c080007115b9b88044080283f046720804008024050016e0803001b6c0005a08008bf0e78c4809808004c7790bd48186080f6cb000850822603c9cc00fc081e71b0003b483c816c34c002a080004705918880400800301069498801e,
  0x8014750044888008080264b006728800c081e097000170802e080004f080006503186d005a08000c50686a080680a14a690000108010080013d04be1080fe080e125002a74800a449fa000e40fd758009e08007db03e92c80b2b4c3d800aa3101840216080d531000538843e08000fb068414800609b00d7000010801808000e31b20808004080049301ccf8814a072d2c003c08000712d4134802a01c24800326ecdc4000408012b502421c800e080e2430015b0802e01b39c001a080074f08ae00808801df10003001b630005a08001395633dc80200500b40034080429100302480780a06bc00060804969003078805a21fdd400d4080dfd50011bc80c0c0d6b4002803036c00fc084d83300024c81140eadbc01ce04059000c60907e6f00003c82d828be84002e08c53dd000018801e0804de10017c480080225bc0012080047f03c0c8803608048010005cc801239de080084,
  0x2df6d8000c08000e5073aa08018080051704fad080e008051f700eef0803c12195802bc08037010207c0809c1ee3b8005003c80800041c90e000020801d090081c48018080055710dabc8064037af4000e0827b3300008880882b7928001ac3e8e400460a47180008081b2570001e8807204cad4021a08006a108c550803e9ae1840016082b7650001388006064e9c002c0801d9f0026b4800608aa12f000028805a2a36f40096088705b000118805e08001fd02c724812801ef8c014e08000478bb9f08006080059300288c80a80386c400380bc454f00000480040779c4000c18962400020802683100dc08060082ef3d000400804c080b92f0002e882180800ac100b8d88250081357d00190880aa27847400423c274000160803dcf012714806c08001e72f7dec8042080085d107298804a06ee0c00163796c8005008001eb36bcf8802a94124c0016,
  0x8003d149eef480ae1cb648013a1cb80c00d808015bb05b9fc830a080285b0a97d0807e10cf44000608f9cfb000018800e08013930264ac806608008ef003f20802208118db00032480300f53c4001e0802acd0018c08042080217d00fd2c801808000bf08004690345fd0006080004f172e00803808004e100791080dc0801931000f188044080007f056d70800608017d50c107c8060080b1a90002a4809a08066730012f0808c080588d002d0881d20804bd90004bc804e0814e61001ed8810a74cb84000c02fc7401c20890f80426082b5c100094480662162b000040ce62800149d0700004086ef8000200803ee70034c080240804bf1003ef8800a0800139b6d21c800c0f342c00240800c41004d4c80060d1c2800680dad58001608009eb003354802a0800cb30824b88012080496d0066e4803605ac480050997e0800940500d0036208031f706f274817e0807d530185108030028d10003c,
  0x8075a7005874804e8101500078080001f08000b312fc01004e25548c02fc0807ebb00032c810c080068501e65480980816f6900112c80463578b8000c082e5bf000180801a02211400763572a000322bef0400180954d41000034801c3972cc0032028e10003c2934e8004e08058c100519480249cfb9c00422f0ad0026a08000c506ba4c81720a975800020801e1300ac9480ac08073810005c4803814b40c018670bec002dc080bbf70013d880460823d40036080026b08003550304b1001288596c004e0800e75358d10806c0da23800ce23845400300e2d5c001208060df023e88800c118540004608017cb25482c800c114e1c00720cb5080002080025f0086ec800a0801aab061620801e0800137025044800e025b880076787a4c00a85b47e40234c8f43c00cc080a18d0038ac80e6155440007201bd54001c,
  0x297c4020e08283b500007880184f7598004a080686900203c8042080011b04f6c0802208001071894ec800c0743c401223223a000d008001c10d590081b27ad1fc00520802263009be8810a0808c2700bdec803a080050b0088508018080850d0005408020025c0000540803d7b03cd288036085201500029c80c408004c7644cdc80aa05fe90006a0800ddb001a648032028478004c0800977122dc0800c0800d85001a28807a02a0dc004c08214cf0000b4803e275aa0022e134d7c02ca0461b000f0080474b006f10801e08179ed00014c80040800445007a0480720800a6f01b7f8800c0205b000180418e0002a080138b1b19bc80200e444c001e4551b0000c0841fcf00009880a833099800580801391002418801210a454002408008e909b72480300621cc009608001070800191157e01011408000e30184c88054244170006208192bb001f7c80663d6220000a,
  0x7aa34001008001af00c68480120801d69001c50805a080120d141984805408011a5000e64810a30416000820801a17000f6c80de0801bbf01176081e8434ab001960800727005acc8038079dec00a0033d7400029f39d0000c0804c2100b308807e0800511007b3480b8868a34005008099c7008a94800608001eb2a94008004080017502cb088054080ab4d0001b080c80800fa10c1b4081b008838190000a0815607b1e40052080e7c5000810801808004fd6025e08036080139f000c3c80140dc95400640db3b400ce0807efb000a48803608003a100b4d480460855c9700009080b40767580050086740b0000f8811e5be09c019a0802a5f000bd8800c7017a0001e080ddcf000ab4803a4af670000c0801cb7142e18802002e508006c08029d500b18080a250e69400b20800f5301777880e40803571000d50800608004ff01032c807e080a907000168801803ceb800380fdef80162,
  0x13828001300bdc6004e2bce72c01b408022e50012e48036080011b02b5a8800608000fbc92904800e08035a10050e080160800d3d0010bc80a4cf684400100800e750044c4805a08016ed009318801e55497c003608003050083708098933dc0002808000714a1c308084080199711059880080859ea5000118801e0803d190005b48012080013d058f788018080933b001a3880a8080b2fd003cc8800c138c20001202c5c40040806fdc0072080ace7000dc8815008004e10c39a881a056240804740800815b6cdd082a03f73300016080032b15e004804a08a5371000070802801fec0000208018a700de948004080beb50017dc80300801087006a74804208dcdc3000030800e08004e1069d7c802808020e301092c803e02066800302756f80058080002b066fa8800c137ac000140804409000d88804c825180007a08035d5000884824633f100013c09a968000608012d14133948014,
  0x8003c707cc0880360801cf9002784800e0800e75001de0800c0800c25005198801219b794004208928b70000e080a00800a616f2220828e179f340042080006d08000c70b4901001a080060d01d5b480883469bc001808144e9000bc480240edd8c00020801981006dc08012d1c66c000c080157d004814801015fd1400200a5a64000a0800b9b09b19080aa080258d02ee8c8018089df2d00001c82da093168022e73319400129ee0080032080178d000cbc80a20f0b30001c04882800982f62b8004ebb3eec00c6658460004808020fb01405080be111f0c002008004eb00365c803a03dfe000320803631000bcc8078080058122db0c810603bb80000208037f700790c807c01cefc000c04a7cc0068678a34001008000e501692c805003c9ec005e08b0e0001e1150a4007471d914001608001afb7bfd080c803f4400060,
  0x80010f1185cc801e0800a85320c4080560fb89c002a0807897009d40804c08006fb0726a880420806e1500243c804208003fd01b8a0802c0800a4905bef8803a080074b00cb7c8026080041970f198819008175730007f880180800239080037300889900bc0800e5900df40801c08011ef001338808a05004c00920bf470008a7d65e402f417110c01dac499a0002e080002b080025f1ad445001881bbec00240fdc5c00cc085f53f000054804809b6feb00000c8054198bac00200b3d94001211d6f8006408048b90006f080141ebff801440385a0019c08002ab8f2b78801a080011b08002f900fadd001635e60800380a6628002203feac002674f15800403c74580030b1c6a8000808001fd007dc8802801f518003208030790063ec8016080056500bda880ba12473400180800de51632cc803c11b4dc000808005bf0063c481f608265eb00006083c00247e000fc,
  0x81b6eb000c848050142de4002e07ae38000664f83c000e0881ae1000080800602f114000408005150065dc800c197724008602f618003601977400720801b0504a188801002ab2800500800aa98fb9a880d801a4b800465c90c402ae08182510000a080b40804eaf000578823205e7c400020fec50004c08006bb00f8e880080cc968001608003d76c50ac804ebdf660023008001070e4100807808000e9049db0804611f16c000c02135400200a3d74008a08249070007a88028100004904e4f8801402d6e00034038b9800206cbeb800100802ea3000d98807a14c1dc00348b2bdc0024080032b00f4ec8012080f70900153080900820437000150802669ad8401c6080770500157880ba08001cf06d77c8102083276b00006082000800c4103d5e0803604840c003045755c003408001190b52cc803208075e50056d88046,
  0x8000d31bd550803c0803f7d03b128800c08009eb3cf3e0806cd020c8001c08480d900033080020cb174001e0868725000230800c081ca7d001498805ac613340016080886100109880740801247277db0802a02e58c00dc080015b032afc82d0d27cd40008081c8bb00044c8054080038f1343e4802807c89c00bc08459d30000d480120800a6700d520804631b56400cc080b49d00b03481a018e3cc001e080004308000470c0941006497f3380002081dae3000374807e02e0580054d229f0010e3406dc00a80801af3075a6c8030080cd250001e4804cb99c4c000614f460008c084abab0002a88016129204004808086e90087cc80240800883005a3c801208006fd0afce0810a078b14006a06cc78015e08008330047cc810c08000a3073854802a080f04f00627082dc0800ce3002c58801e08000c508004bd0392ad006e0590c0008427893800cc08094970008e0804c0a9fc801f2,
  0x3046c003a33c1080002080564b001054801cc0b754000e37b080000c084d7eb000038801c080004f89eb90801a0800eb9082354805a0600e800360802abb00a81480f008001a300eb04813e080025f240680808208d870d00003c81220a8a48058608036530014048006222ea00062c0242c0006080044f02f2d080060818aa30016e4805208b81bd000060802a080085f03ecdc811608011c5004de0804c08098870038e88038080091d0020d8803c080564d0020e080040807b2b00cac8801e080170900162c8096080245f003450800c08040a30361c8800208011ab000ca4803c08055a90004ac800c26ef04001810bb9c0070073e9c00260807c6900fd78811e08e80c00780800ed52f318484f2081500b0002588030055f08019e0802969014b7480129e97d8000823204800240c1100001c080067f8281f8805c0852d7b000110805a02e49c00c402376c0014080108505bb94801e,
  0x539e4000a1d60a000301c8000001a08064db00416c800a0800a61014f58801e30f6fc0042029ec80008387518000c3b71d000f001c9d000760800bb973ee7c842e080a0330009e881c8080ca75000e98801c08033a3010560803c080877f000be8806e05c27c00c03e7b0c005e76f3b00060080008304473080060803659000474805a0800869a6ee10808c021fe800400e515800063944dc003c080017b019a648044c8833c003608042230109c0800c080445903e9a880a6080069d020364804a081a0230000888010080089b5aead88026080041b077054800c280dfc002203810000060800161424cbc8020080038f192464800c040b7c01c0050afc076403625c00129801b0003a0800c890048e48044194b340010c5c4e4000e08024cb0d94c8800c1d4160002248e58c0042129eb800b40800a1f0f06908032,
  0x805ca70041708068080089b156380802e2cc094003c08007550e58548012080026901b258803c080014b010a70801208003fd18c8c48036080139306fd80803c0801cf304f4b8803608027b30005c480b408001b7080031d01bc3d0020080eb31000c1c803603d538002201c56c006808005f30034c4803a080011508004e1012c01005a08d716100003c809001c914000e084e99b00007080f43bd528002a0801085003dd48062040850003449f9c800cc0801fd3073a10806608125030032dc8048083a3910000cc800808008ef06e01480220812f5b000120801a21280c0052080472303d818807e01a2ec001e0800e5951aad0802a080021d0ddcac8048083ebab00018c80ec0c7bd4015a0802b4f00f2a0882a080415900119c8006080010f8a188080362485e4004c0f71ac00082385bc0006080af570002608012080a937000754801c360eac00020800745009200800c080033504386880100800b5d076908804e06d6d4005c,
  0x8fe077000040802408000712b2388800408002ef0595508002082da8100015480be4a3490002a71d744003008017cb0ba414802007639400122800005b8f55880480ab638000c485d70005401a0a80022025d04003c0810dff000dec80a80f891c016a081d27b0018f88366080b8f700095c83c00800305196364808e080007f028a408024038b08001e0804a7d030f0c800c0803fbf02e134801408002dd004e64802a251f18003a0801bc500516c8038081881b0001fc800c081c687000ab4800c15e984004c08005ad00890480140800a990842a48022080003d0f2d90800208004a30ed664800602378000220800fbb0444cc800697b9900084080a3a90012a880602f3a18002a080316d0056f480f030816c004e4f98d8030225982c036c02866c004208022750174f880480befa80028080045d019638804261f26c00020815bbd000190803c080d3b10002f88004,
  0x24ea3c0012109860003e9190c4000408002099465e4803003015c005a03427800a80345a800a208047fb00048c8576375258003208001f7c992e480a20804285001be080ba3fb0b4007208003fb0432e88016080357700b2ec804a404828003c0df37000409b99100014643e680058084896500007880180802abb00094880e4083621500030080200f404000120800bcf00397c801c08011271b5a6c80020e2f60007e103f6400660801d4115123880120802c5900990480420802fdb00b9b08004614808002a21d1940090084d71900006c8008080051b03b684808a080463d01cbb08054a4a2a8000416db200020126ce0001808032750004d080120848d85000044808e0d6e9002fc0803565021898837608004930af77c81044e27c4001208045af000760800a16140c004e08000e5080030101b99100140800be17a9f6880642b94400080,
  0x23b3d8018a183c8406120823a2b000540800e038674003c02c9cc0060080146f001b4c8082080dc930023b880ae18f3fc001208020a10643988002080a12f004cdc802821975c00385b9a0c00100800161080028704544500140801ce1004eec803c093bf3100001c80422162e0012c080ca37000ed88048080e91700012880160811a1f0003cc801a080267b023a2880040be8f0005008314510004f080587adcc000440ad9a80072052a3c003008024410014bc80962f12d804800800b6f0092a881cc08aec01000030802c0805bb10040e880840846d230000508004a87e48002401e78000120857ee9000054802a08000350b1cd8800208015c100694c801622bdc8004a03c9640090063d04001608178210002e8804e0800e2f638574803c343fbc001e1b17580030081bc130008e880780789d8005408072cb01bab0803803d54000ae080d77b0036648010,
  0x82f97500034c8046080006d080040f040d290012ccd74c0044138e5c000c06bf6c001c08041f302c034801e08004cf08f5b08078080017f06c5a0803e081b875000104801c0800aed0048b48002080121f01aba8801e098446f0000148040630684001e22ca100024307a280032085d1cd0002bc84b003befc026a08010b10014b08016080084115633c800c080892d0008f48078080050913d04c803c0800df300152480200800c5b002854806a08005fb3bb410800c0c68280012080009d0c275480180a5356b00000c803c0281dc003616308000562004d401687c271c00360801025210c38802e080d4330010bc80140861040004080d3690002c48024beca340006080007f2e18c880183c86e800240800017080015153fac1001201df1c004217bae8001205b59c001e1307e8002a03db3c00380801dc508d644801c36e61c007a0800c8300a11880dc08032990762f0808c,
  0x8002590800527007825000608a020b0000d880c60898a11000024803e058e1000ee08001e7080071300a135003e080042700c928803c083c68f0001c080900cf5e003c008011a7019420833408011151b085880360889d4000608058ab01794080180801387001050805cad4818000a020ba4004a109cf00106080496903a14c800208011450ff160806603fc4c001e080166d001fa8803a08f2993000024802408003131675bc80e0080477d003c7c801c5b755c001208093950006c08038094f173000010801e4ff9e4000a419b8000080806bdb000fd08030321130007808006791ae0a0801c4ebd18001e1f3e6c000c37e6b400a4080ba5500a26480d01610f402c60aca60020804b330004801ea80006c080e5750001f8801417fc8000b20820c7d000654800c080f277003384806208062a50008c0807003dda000601ba86000aa085791900013481aa06d5980012,
  0x802405068fa480160802f7508d18080800c7280005e080095500fe64809e01e1b802b00800a7f47bcc88182035d140046156348002c08343490001c0800c3e4518001e01cf340028080062b01127480080800f07018cd48070080013330f0fc80a2063ca8001e1bda94002408085fd0011f4802408001a315af448072234c4803380802cb702a66880160809ded0017c4805a0566e800322ae5ac004e080006b13d3f8802e08029ab00546c810a298048003c0800779003b808006080295d043684800a0800551a12f20802c080799300095880605e48b8015461eae0023a0803fad017dcc80e01652a4001803f8d400ac0800c770c060c80360faf9800ae6064bc029a062508007201cddc002c080024b0347bc801608002cf079380801a040ed40004082e41700078c802c1af594001e03f790000c05e3a8001208630b90000ac8028,
  0x800503006680817e080fb8f00237c810a6429d0000a080132706531c8020082589500006480640809127005eec802c53c09c00283308dc00860810e7700022080161bf06c00d2025cb0007a0c9979f00000480e4080130d00c6d481809e365c0108d2ccf4004608029830007c880740808c81000310802e08081b300d32c801808017230465cc809043e02400920d06c0004008143cb000e40805412afc800c6b62efc009e2055b0005ed6fe3c035c08019cf027aac802e08088fd000300802a040d94000e406630009a080534501e62480240800a670117fc808c224f9c0040080194900324c8002080611b000a288018512888007c082455d000150805407c5180074080032b08004a90083c1031206ca5400060801e070115308022080078d146d3c8032081c96d000688806a65ff04004e0808a0b000498800208001070136b480584a19fc0084036e340008,
  0x803c970273fc800208001c102a5d8802e0f99840030024ad400b4c131f400480800e95001cd4801e080103f2ba598800e08043eb00ebf4809412111c007e08b02fd000018800c080630d012570801208f154003e08006fb12ab10802808000c708003b902922100ae65daa400b00d9954035426f51c004601d4f0001204680c000852bfdc00b808004fd013eb480f008003cb2e15ec80060f5520006614454c002c080834d00025c81960807597001d1080900f1e300062080021d31769c800a022578002608003f512e06c80280eeaac0048a9c68c00d805450400d4080102536f1b480163026580074158bc0001808037f7000d9080a09dc7d0009208005a7007a0c803c081a8f7000164806a0c0de000f6441dbc003e04b568001e080072700655c8030479014000c080003b080074b03fb3d007ea51dc8006a0800b6f3fa97481fa,
  0x42ad0c00120802e5700213880580806f9b000d98803c0805ed90113a080ae0548c400182530bc00180811abf0000e4802a669150001a082465f0000dc805a08004d511c1c8801825c2f8005408001af008fb080f6023324003c0803c8900094481ae0f039002ea100001d4776ec801623eb900044142418001c5d4230003c080229d0a8018818c080753d00030081aa080038b0aa49c80181a3e2c004e080065500cea0801a862384004805602c005e080071f10f26080c208027af0087f480180800a5720ede4808866dd4c00182abb8c0002127af8001e081f60900013c80222bc4b8002c6291b0005a3d136c000c087198d00002c80360800577358138802808001cf00b08882360fc89c0210080154304060c82820800511003ec881da0801bbf1dadfc806608005cb00e0d8801e08016b500850c800c0b801c00347a2464001a0363080016,
  0x800977006964801608002e7767f10800c021fd8000e088960500002c80be231060003608005271c2ad480240c61d4005c08ce4c002a021ce000162075040060523dac00124f02f00060044e50014008004b1002f9081e408166a50000d8824817a26800100800c9d6a12c8803602b35c001a0a58cf7000008801e0800dcd0053e4800a3b0988003e0ae22c005208013930011b8805008f61801aa0bd23c027a0803cbf059fa080122d3da4001469d96c000408020ab07068c80149c11cc003001edcc004c0801421000c0c80c00313440026080045d0729e08064080b1f5001e18812608015d700ac5c806c1f1d3c01a6080ac6300194880120deddc005a08009711036f0802a08030df00a3c480480856c330001348028080d7a10003e480a808134c30031bc830028422c0002082deef000098802822879802ea031444009c,
  0x876300042069a8c00140807295000d34803a12f6f00006953e74007409118ad00001480160801697065490800c0800e750146e880120802a9701ba7480960800067333f788012085a5530000b4802a14b0b0004e0805149006aa48054080c2530015fc800e077230005208000c5080022d06cd2d003c0800a1f4b8cdc802a08095e900b8e0804408000713f8d8880580c9a380024085910100012080ae08035b704113c808414ac6c008cac7ac400187fa0fc0012080013d013db0800a1a8aac000608000e90135f08006080bed900188480720801a7d05214080200802795005f00804e6beb7400a212a2a0038408002330800463006dd9003408001f700fbd0841c0801cb703a108803c02e1000010124620002612700c001e075088001e5230e4000a0802ba900091880960801237047bd4801e08007d3008b20800c08001339b7be8800c08109c9000570809e08c08c003a08102590009c08002,
  0x800ed100381c802a050a30003c01da18001e0809f8f002a3c808a080085d0716e88030089111b00007880840dbde000080800959002350807008000bf12a23080081050e00040080028d04a820800603f69c001e080010116b5e8806208005f30031e481e0037e1c05502b1c4c0006080006d07baf8800608026d5001cd48090080098500df74801a0800175016aa8802808165b300025880140800a7b015130801e0800ae74837e4806c0d661c001e08009fdda9200802a0a3ffc009a1aaa38002418939000180801c271e6c0080180801a211d0af0812e0382fc00405d4e24001e1bbf580006080307100594c80020804f0900233880121014f400222aeac0000608001c100d854803c080599f000b0480320801aab0282088048080138b02afc880fcda963002b2080a2f700a79c84b00802969001574801c080077300fc24801e0f0c18003e0557a4002408011c5165cec8022,
  0x82bcfd0000a880900801087012b588014080121f04f690801008655e1000030801e080230b091df48018080080513c8cc808c0800eb901934c824008006f100c61c801e08046d500395080287183e000240800b65062c5880b0080059354aad88018080a3870001e88058081caa50001f88042080350907e684806608000b3018d08811a08ddb51000024804e861708011c37954000880fba9000840220c8002408089fb000a20803e1223fc0078080dd8900100480b22f691000142ca36800700804087016a588036081a91500015c803008a7f6900006c802a08005fb00307880181b07c8000208005cf02a9f481806b9dd4052e081800d0002a88054080b9030003d0804e08007c300478c802a0800a81007b4080180805afb005030800a080002f08002ef06909d00185a414c005a6d42f8000208001395c4bd480f40801ad500114c801e080138103e6d0801e0800be101ed148032053e7000340800a99559c68806813a738003a,
  0x1dd780080080642b00fa7880e4345370004208002f9021ae4806c019b14001c086033700012c8014080206900134c80120809841000e90800c080b40b0003e880b28cd0cc03d420d21400280816df30001bc800e03b54000100811167004c20802c0a0ef80024080061f12d4808018090e64300001080160d84bc00f010f3a4006c080345701d5bc803e084d38d0000d08078038500002827717001dc04a5d8002a01bf2c007608013491a00b8802a080023906c5f4807a053450003a2d77940038082e6630005cc800c31987c0012553df00028080004f080056507770100180805e57000510803e08018df0363dc80420872175000050809a08009a30187bc802405553c0014080cdc10002e480820800151012e5881e80802c77000ab882be0802a2f00058c80400800f67001e0c80a408002a101da44800ca920f4001c08017cb16806c802c7c15f4000608000a708000e3020ae10064,
  0x6505a00042080014b0703cc80909a32f4016e37f5e000600800151080015b01a1a10004094a8800361000095190cec80060810bbf0026a08096080058f00afd4811c08032a7031b4c81541adc840020608b6c004608002e7127a5880060802fab00576c8018083eb2d000354805a0a087800302a5a1800301024f80018b89a580008a6b818009c0802afb0041208036088b22f0000c4804204b8f000a01d6b500038704140000a0801bc504200c819e088886d00003083923f790c003c08043e1006b848006080127909d1c880040800265050340812c08007d35fa7988198080102501678880a208315eb00015c8062080033d0abe508012ac1e5400e81b29340062080510d00069880720800f4f0033ac8030121394000a19fe60001408008dbc6b858801c0501c00038063fd0001202251400c40816e830000cc81921fe780006c14acd80018,
  0x809b1d000460802ab69b3400280711cc001408044590126a480300800469d40c24819008002770bee24815c02241c000e22018002c802e050023008098c9003170800a09a644004a088d985000038800c860510000c1cc958006a0800bcf00d2cc80aa0784d0000a037d1c00360800377392bb0805608715b70001b4801608007eb04d418800e04d5fc0022083187f0001c8801890ab48000615141c00aac2c12800b40800d85060ee0804c157008004a1b34e4002a08007c91a3ba08018042fd000f615e0b4006c5edf0c00460801e2507d2e08276083b61b000054800208000a308001070244f1002a01fd14001e0ade6000a8525cb00342a5956c00300959b40052080035900fd3880620876fff00005c801c621894000869a43c00180806d310033dc80280802f2900156c801e054cc0001208006110031ec803e,
  0x805da300034880e401cd700048080014b08002c50187e10032083d82500008c80ca0861d8003c0953a9d00003081ce643e0c002445810c00140810c79000c448064080756b000654808c1ef94c00660cb6780052080004932a14482f4081f523000ec481761dcb400012096de2500001c80c688e050001c080059300652880360900c0f000054801a084057100032880a608017f5042864802408001eb358a048026107558005a0800d01002c4480c008075d1002e0480820800b51145e60803209b47400760800089080010d01dbb102c03e21b0000ab6e53c00f2ac368800b20800b990017dc80841187f401f808001b103092480024a0768008a08034ff0340fc80c4080033d102234807e050fa000480f5070002a0801bd7035ea4800e08006830033a080c0022e20000a08001610d3b6c80500814b19001edc803a0b3ec800560812acd0002ec80240805d6d0003d480480800c5b49f8c4808a,
  0x82d8d50000a0803a096b4c006819233404180396fc0012261738001a080115f01b214807e08d7671000028801c08782c3000120803808003fd1f2cd0802e08000b508005a702ad1500aa0801d630053c0803404d658001a0800be906e65c80700800f9502097c801e080016108001fd028cf9015208203d10000f4805e08aea61000018801a0ebde40078082fa050005bc802a080009d11c470c01c1169b8001808001910562c8806c08030a9068d3080f208001bb363484804c0800df300569480180805fd500c12c8098080119b11cfbc83d8035f9c00840800d21052094819e08004bd003ce080c60800829013d5480580801a89044dcc804e0820fbd00097880e00800f072c1328804e08026c30593bc808e0800871022350800602744400600817693000cfc801808018fd0016a48014082cef9000bbc800a2e22b8000c080028d0c198080620800ae7c08674805e0dec0000240808acb002f888002080078b07f4cc800a64032000660a66d2500000c804e,
  0x800b89005054804c0802f090004bc801e080003504440080560800fd90aa3d4800a080121f00b04080320253dc0138080016700a45c8294082825b000784811e080338300f018807e180000b5857a480300800347100cec802a0809949000198800e636f440078441cc4004808102370021ac80c0080860f00c1e480160803b1b002190805a08000d310b804804e08001fd080055d0177c10030080006d146220802a034644008007f0e400a0080018d1dc25c80082b052c00b8338ebc0044261c04010c080006b08000b305dcfd001a0802b4b00ca8881860804a810028fc801c0b96c400f60807381002388814c01c39000be100002fb81a3c82480354dc00420218e00030d48ac0008206a65c005c0801c450049ac80340934d9d00000c8008080022d080060d0082b500181e513400be080062f081960801e0257dc0006080018504c60880c608000b508003f503ef05007415adb400640801a21004d3480126eea2801ac,
  0x80032b0501f0800e080038f08e8f480060804bd9000fb880b408042cb0170608058563a3000060804e35009444806805ad3c0550080040923e4c482b4026794000a1f807800300819cdb000468802408006b909d230803e10219c001e08005652830e8800c0b6f000048080008b080017515c011001205589400d0081a6b300012c80620803ee701ef98803c08091c9003a10802a08090410001f4802808006cd358e3c8080025e8c002a3eb3b8001608001514cb3fc8060039edc001e6e5110003608000c11202c480480808617009dd4804a0804e5f03a640805e0800089080048102283d0062080001d6acfc0803a0810d2300015c80b60800aed00f32080fa080013d2fac9c80bc0219f4019c0800cf700ff3c82241e0f4c00360800a99001598805208080ad007884801208071ad01a94080440813c5d0001b8801c8a9d80000e0802627008c44802e9dd568001e080448f00090c803e156a3000ee1700f40050,
  0x802405008c708042080044f3825548006080015b0800161027d81004808001df0bd5d0803e080f91d0047248046080031d3951a8800802a4780048033188009a0800c8300134482120801c4f004c10839a080974900c8dc80261a64d000100800abd00777080260801ea10008e4801604c3c80060080928d001e788054083a85f000630815c0804f6d01cff880202739e800300800ffd049978801e080baf10029bc802e942180006e2fb40c007005d9e4001408373b70001cc803c13abdc00ac0804409033f2480260b2e8000180805e8b01bf7080280801085009900824008014b1001680810408123dd0026488220180d380008082aa8006cbb1ed00130080002f080006b07749100da03f454003008ed1400cca02304001203e5a000647c6c9800120804f490305ac808a080260f01f560804a58612400a80817d49000b54801c080279d0006b480840258b4010225bf780024,
  0x800841008790801e0809c7f000954802a080113900d5c0814c029eb80192081b4d90000a48180082b1cf00013c816813168c000a30f420006808284db0004f08034024d68006042dc68001208005f30dcd94803c0800a9f548e8c805608005db025160804c08007c9002b9880a21a181c003005df8400205b138400460800199d1ccb8806008001a31526b880061eb7540078080083f66a4948012080230b00355880c0080060d010878803808006df0039f8816008008cb01a118803201b8d400f01b9ee40058508df4001e0800a6f140a7880080841b210004e880fc08000a312f2f0801c080e53f0006d880242dd290007e1d4f8400f20800407017830819697eb4c02c608045110031b880de08018fd0087dc800a0800347086bc8808a0801319179fc4804a080125f078400801c71df18003280b3e4008240a6a0000c9a63c8004808002f5674268801808000fb0ee158803c,
  0x83f23300008880ae6fd3dc000c08068990004b4801808d425700002c8016080003508000c104f9990044081003300074080600800e750018808102080727f002d4482880d424c00040800b8901bdec802c08007cd04109c80880800e1702a3fc806e08002dd0061a08010080071f002d008030080046905952080020800cc70a6e148034081e9cb000b9480ba080137b009b4080cc080014b013ba88074303bc0005a01d3d402700dcb4c01240e68ec0050102bcc0004049ddc00022ca3f800765b2f540066080020b7e54008026080146b042c148018294f04008a0800683039170803008169990001d0809a5e53fc01c20804db1001368802a080346900cb64800e082d48b0000f8807e08022210097c4803c080a69300064c80040802d71007c14804208213fd0012a8801aa720c4001c7edecc00500800805008c6c805e6169e0022e99c5dc008c2662f4001e139d9000960809a9100161c803a,
  0x8107690017ec802224b8680008be25f8000a080048100c1d48014080015b02867c80540801d6902de8480541c00dc002420435c004e1d2ef8001c0800dbd00276080300800623007d4080660800cbb0b0c34808c080d66100051482d40803161000f8480bc080b11f000ebc8064080346d00680480020287900024080028302091880dc08001af3fdef081ca121a0c003c21a7d4002202b9e0001a080e6e9001b1480342fad14006e801038005e0800fef016554817a080153701a358800c08005d56df9e0801403b618004202d5b4005803f2940054b11eb4000c08003e500561c8012853e60003e080100314edec805a34b7300030163b10008808219bb000300826429a018017489f250005008010af459370800c08003cb009e78803002c7c8006407dfd000140801c3303dad880604750e80010080cd3f0005b880380800a8b02e2988030,
  0x972940010080031d00dd1c809c04d6ac003e4a3000004e08023f9040f9c80660802ba9000a58800a0800e590d1f04849805853c007a01fd60004e08075e5001d3c8078595fe400600803067004e14808208001fd012f30801409f2480096043d2c006c08003d108833c808a08085e10019f080e8c03c00004208011694caebc800e08059d1003aa0808219e87c004408005ab00bbe4809a24d6e0001e2ba964001e080694301d50880060804ed700099c801e08000671e8160803008000e901098080ce1f40440072080041b00d30085c8080004f06b8b080360803a1300089480304a1474002605bb980006085d69d0000d48004080321d006f9c801e0819de10000d8803e5eafec000a0a3098000c69dda0001e08000bf04d0c4807a08004cd01e79080060800a5700256c80120800595047600806a049314009c08003f5012ad480ea1018e0008a08004d5365c4c8038,
  0x9d3d4005c080067f10fc6c8018030734000a02ea100020080062300a370805a02a83c00040803eb900093c8036080e525000138802a080c91f0015cc801e085908001808006070554e8808a1b35c4006c08011c50417e480200800b99002a8c803a0e9c28025a8221dc001e019c4803127e84f401181b0a8c006e5811f8012c691a50000434eaf80066080262707d6c4801e080061714472080900801ab913e240802408000f1858fa880247dd1b0000e4bb204001c080044f0d45d4807e08e5a4b00006080205ecea0003408009f5162ca8807408000df05275080e20805e4900123c801a0809f8f00c8c880d201a28400963bd328039a032754012008003ad016fbc803e03f308001008002650177d8802c08003cb04202080280810c330010508006032964000ed51528000608069c1000c4c81069ec3700036081645d002d248068,
  0x674f4c025e08028610307c88030328d2800500867de10000f8801e02d314005a08019b10008c88042080169f017d3480600b831c0004080019102d7a4801a0887e9300002880340802fab01d280801a0803481002ccc8018081c8c100029c803002d794001e080083f08458080362df92c001e0801b3b009098803008003f1080074f003e3900128111540012080035f3e4530800a081d98d0019a4800e07190000b215129c00184e2904002c0801421006c048018080006502df1c802ab22e300088215e8000680503b0001e08022a30322f48054080709100034480360805c29005b6080100c0fc0003e04a2cc001c0806053004c4483fe0805ea5003c50801825c460007808010a5002fb0801e080454100effc801808005d18990d480161000035adfe08802a05e92c006e084618d00006883941ed6800018080014b306e1080980801169216ee08010080076148d500800e1f9f1c001c,
  0x80d597003e40800e6f691400780800d6900e234808ea396980020080f8e7000158800a06a5fc0002080044300f040803c080b4e50083c8829808004eb0971b8801408933000340800d550137b88050083d10b0001b8833c32f390005a08001b11273f480180857bf900016c80343e13e4009c749a3c00c6080014b0a242080024dc07400540ae64c000a084d923000120801e7f69ec0030080026928a70c80446f886c00180afb44000a080018567c72880540fae300042084058900009c805008000a70800511038e4d006a03685800f2080051b00426483700801163001ecc833c2fda8c002a0804c790333a8800608001850800287082ac5001403851c007808006df015334800a080068300747080020807655014e9c80183fa88c0036b4d5b0004c761058001a08006d301363c803c03a264001c1741ec002acdeba000080804eb500149080a614f2740078,
  0x800f25044db4803883c32c0036080007f21c260804c1f1f58008628ccfc00b208000df0917e881b804d1280282122e3c024a080a2af005910804e081482b0005348020081216d0011e48070080003b08001f304bc0d000615ecb8004243436400380828ac004e0a71fe700000881ba080012505d35480200801a23000c7c806c03e1ac00820ff7f8000808008ad008948802a0800c5b0092a4800c08093e500041c8088080ddcf0009fc81500807e730006fc8108080055101dab480780800c2f0c942c800211bc280072081066d00145c80120802875000e3080303f3770002a1b9d0c001e6e8600000c0803761001c7880220caefc004805e4ac00fc0803c710126b484ec0803ab70020dc8014c71d2c0048080325d004d8c800a08071590058f8801e082b201000534805608068090043d0804808061f100e500800a08001f71bef1c8030080052f18eb74808017f2540066854bc00040,
  0x9343f8002c0800049068210802834b5400092083a83700022c80360a9810041e0806fcd000abc82220800029061d70805a0801591320f4c804a0802fed014bd8800c02c4d0000641215c00a2085817b000080802406ec98001608077e900da3480440800af300fa9c807c085dc8f00018c80140822f07000aac808208341510007208012050ab4004a080be5b001f48800ada5fec00500a9ea4001808005e7107744806a597c30007208003fb095bd4800e025430000c0801867004a08809a085f44002a080035508003770066310008083dea700004080104eac2000a40811333000b4880720800089080010f34e68d0094071fac030004c0d401e6081119700240082720be1cc00049a46f4001208280930000908032080ed6b000a04804e08001f700bd1080580800dff75a8c0800e08017cb01e5fc803c080121d0ce69c801206452800580905580090080007108000b304492900380adc3800a6,
  0x1117b000241fbd08000e080013d0d6f848064080b827009a5c80481d6364002c1081ac000a0802e9701102882b80d03f801d40801d4b0686108354080011b0e05c880b008007b5006fb8801208022db0070c48084d6fc54005a080ffa7004d088040487db8003208f9a4001c6da4cc002608003a105c8008004080035fa8574880d80800a6102a918800e58de6c00060801f7504dc6080360bc65400100807f33000474802c107b94009a0871d550000a8802a3481a400482e125c007a32f9f001c8472ca003640c7ba8000601fc74002c08011d100c80c82324a9d90017c08048ef0111e8801c0fca2000240803833013008801a60020c00340801669008e8c804e080006b0fa3208018084db000120800959b1de3c80980835bf70004fc801004608c002c08122c90000ec8018082c8ed00085480226dd37000380801c3d000e80804c,
  0x5f55401da0ae9b80046080010101ddb4802a115de80056080079f03e22481da71e3580012082bde70000f480ac1714a4007808004b101742480300c4b2400840458f4003203cda000ea082b8c000a08045bb0156d8800c08007730090608030080dc000180806607015390803c081c045001bd88042080582d001f74801e0800e5705dbb8800608004a309ea3c802c0417a4002e0832d1300085880dada9eb4002e3a8198008c08002dd08004bd012ad1002e080bc83003ccc84400807861000b4482a00804325003bd4800ab4fe4000123f5d8400144ee96c0028053c34002408001cd0eac24802001a20c0070873bf40008083734b00058c803c080ac4f00071c8064080098f0f65f480de0802417052ef0804408140fb000208805a080221b101b34804e0fca18004c0801da718504080960853c9f000054800608002dd009678803e0a078400ac080025910ff5c8012,
  0x347d800b80800e1d008568808008010a3001b68801608056ff017ba4801e09eaf0001a080571300143c802a77a0c801aa057ca400ae08006fd0714b8801c08004190d188080120e46b400a2b5c09800780800de50022388072080746b0004148008080183501dddc80ba0800be90029c0804c087947b000048804208009ad39132c805016ca74005201bba000d210ba5c017cc8432c01c0080ddcb000a1480a41d80dc01c003f54c000c0975d2d00002480260800bf512f038803c080cdf70003e0801041ec800014080169f001f788018341c08001c0801093167b5080b6a0aa5c00ee080b69f00034880d40807d8d00130080460fe0ac000202c870004008019a905df9080021254bc003c08002ab0074cc8040080521f0047948074c1a35400d008003fd009a8c801408306c002201d400023c067298008803946800a805b218006e,
  0x25b7a00012aa608c00104667dc004e046e00009c09f832300001880320800449007e34812661d8b8003a4f059c01580c5ae4f000004802808005f303984c80140800337476c3c815a08095b90034f881020275dc02a80a316c0028083f44f00045c807e0808041002dd880380d2208002a5e0424004e080106909ad0880520825cd900027c80300d2e4c002c030974002808005510800a21002a85007408010fd1949fc8040080094d2879dc813a0ce8c0002403c8d8000a08000899d305c809008001519b142c80183b28e4006c023ba401e833614c00543ab2140034080118100318c801e11e7a0001a82193c0054082a3c7000214824a08006b90fda708054546378000608b50370000b4801852a67c0060080378d001d4c801208017a5161538807a86144c02ac153b8400760806c6700369080ec080009708000ef04ccb9002208693b50000248026,
  0x68e458000c0eb8f000145dacd800820800bcb01812c80323de5600046064e0c00202ed11c001ca3c4640134080684d00af648334199ac400364fd2e0005a04fb24005008002ef0073fc80460800115019e008038084c20d00005082be0c88f40034081012f000f548006ad17e00054562248001a08077cf0082b4801829ef24007e08017bf00098880c00818809000628803c0afca0002a07ea4c001c0807685008a6c80120801a7b027c908026a9ec7c002208002a5080040f006a21000c0800e2700dfc8806008bfdaf00007880d28c00dc004a2cf9f001b6c09ee4000a0801afb0477f0800c08035ef0150a8805a087f54003808019a900170c804608008e1280fc881bc0875f19000030838c0813eef0002d880d001b0a8003c08257db0010e080b4089328002a08489b500005480260800bcb024ab8801244305c001e04a708000c,
  0x800515007ef4801c0800d1f001f5c802c08055c900d09480064289a800a0a65558002a190e9c00360807beb000288826008013df09bbd8808e08013bb00324c804e080009708001f31595710012080063d1e9dbc80203b8cf40016032b2000261af4f4003c08033b9005d4c804608028ed0028b080604bfd50043a0803ec301e1f4801e080bf6b0042e0807c08174ef000648806e080050900426480968b0360002e08021dd0128f4803c080637f001644801808004e16d782c802c2e2e9c006a0807897000210800eb8661c005a02d620017430243801bc0802add026080801219b164001c080038b144ccc801808001331c4e1480120803275002af08012080006508004070d3be50012024e88006008009eb0cc018805408003cb0d1ee080a40b5d7800ca05451c022a08009250295708036084b78b0001b48064089ad2d00006c80b0080227f04e13c8022080001d115368803008002e74c1c88800208083b100d2ac8076,
  0x41bde000340800abd064848803c08000430492008012186c9c00c806fecc00280e352c02a80d9f2402f204171800060803bc3057dec802c0801bd1018aac8048080495500223c806c080422f00102480244abd6c00ea080055d044da0801e026014000c348e8c001c08000a301620c802a080001f10bc0080380802231011170809a1ff47c00260806c590066b0801608388270001d4802606f6980028206a780006267f84000e3e6120004e080074b03055c802208046d500bdc0801e080028322d43c80241000a400b67d1dd00042080ada5000a4c82700de8d400d008005e7062994801e08000c106c1b0803610acf400180800b5d02052c801a08019c70079c08064080010f0fed78805a0802eeb0190bc808a10b93004a4056bf8004403c02000cc1f5028002a2e44340012083580700017080660800e5d002b6c801e09ac280042,
  0x800593475f00803a08011050aef6c801e08000351f8690806c08058a300f5288162080259f001944801a6ff68000360801eef0c2a5c802404d864001804640c0010061404002c080550d000844801e08141670005188006109fb4001649bd50004408014b10061a8802a08013af00320c8030080052756eba4803c0802659003ee4803a12f078002ca66010000a08001bb01f70481100826c930002d4824c37bed400a00805cc90014348030080982f002cc4801e0807d1d0090d880441633000150031120019e16cd5c00546afda4017e080021d08004a300d6810254062db800300aca6610000088016080d4e7002d3c802a01b6d80006080909d004cec804208027770084d8800608001f396a17c80c00800397003eac807e080b6ed0031e0802c080a87d0005a88052105d2c00c80800d3d00b084808a342ac00106548934009c080180700468c80e64a7a90006c080050b00f598803c,
  0x8007ed23d69080ba080468100099c800c08000f1097f148042084a7010001208042080138708319c80320800b3f0471b880060a3d540030080490300054480a0c7eccc002a35da6800960800551d83c54803c080952d0085d480a20802f51007dd0803c501ee8004e084a4830000b480680800977006a6480780803d3f000d64800408004b1010434806808bd7b500003480a610000b3cdc4588660033b58000208011ef00ae048058386bd4002608017f300d4688036021f14003c2c95c40012080063d2246b0805a0bc41c003a08005d1080078d002d49000eb098f4004674d00000560fccf400cc08007ed05a02c80240b6b24001e08001fd0800427017d090016081e8350001a480de82b7b000020809faf000a9c805401ca2c006408002f502922c802a191748002c082094b001390801e0801ba700103c80420ee7500046080079f06a11c82a2aba1e001900805f3b00048081280afaf00018,
  0x3f018003c0800581004e60800608058ff0065ac803608009a30091f8803c080004367a1908170115b7002be04c364007e0a09580060080040788fa3880a80779c800a80ac5f8005e1cd9c40036363e7000543539e8000208007270024dc80109a626c001e080045d009498802a085ab75000174804208000ad20d15080180507c0003008002bda86f60811613439c00281260e400660808f8d000e888078086ce87000078802c0804945000a30800454f168003c080038f1726b08042080335b0064d4802c026c6c0096044518004808131b300084881900f9858002c086852d000040801e08009ef002cbc804601af28019408320570000b080a20f12d4000a0803ffd0020588036b8ae8c00362da9e00072080c6a9001fd4806c3f0bc401ca080142f195fd08168080118d4667808004230838003e29909c00120802ce90469a88034,
  0x800a3d0029b0800a02fab4000208006bb0073288016035664002a080585d0002888012080368f004e9c80660801cb502aa38815e080a47500bfec800a0801093000fa88056d924840046025080002c08021850cbb7880280a2048002408000df08001af0267f1000c080f3d700370880020805b1f0156a4802e037c08002c28bec000540805d4f000368813008027c500e5088336080004908000538c02a50344080007108000b5040665001214e520005408049e5019918801c53d5400002080194900c20c802a08028610007d880300810327001d68801c40fdd0000e027b6c006a66f120003e0ef104000c02a6f4001208028d906d298800a088c2c000c080008909267c80ea0800cfb7944488074033140003c081bf3700045880102cc928000e22691c000608002a100fc8080520800bb7005724801e0893451000060805a0801ec510380c803e0809c490017908162080063d00a5ec802208009fd06e9288168,
  0x7c044001e080075700c7508002082266d00094c801c081397b0012b48054686f4c0048796b3c001e157ce0003201c634006a1f9fc8005c02e2100142080c953000ad480360800335005c40804a3a4d440046080008b0800107069f610056080e3c500014c80640295bc003e06e5f0001208723bb0000a481ba073fc8008405f9d0009801f1e001841ddac8002608005a7005744809608002ef02c7e081f80801ad519255082340e1188002a0826c8f0008fc803c77fd4400120873b0b000038809a2c952c003c08001fd08002e3007a35006c0801afb1e792c801e08005ab003318801e08062d7000564803e08109db001ba08024055ee80034038310002a0800095080025f04a61d00120802593003c7880c60801a9305e0d4814c08091f300878c82eed39e380192080201d051fd4801608006110800617002bf900600800a8b83e84880fc089db13000090802a0808f710060b4806808070a500727c801e,
  0x80303b0345c8800419bd8000480800107072ab0800c1db278008a04eda4002c3b111c005e253bf0001a0517b4001804f634000408001f7027b04803008034e1027c54800c190a94000208000959593c8800454d2c000c08b7f4000fe08045a3008e648198086befd00005c80e8080038b0093fc808c08007d3066ff4809a0800407010488803e08056e700053c805ea6d94001040726880096023dbc01a40800841003b14812c0803307020a5c809c02f684003c080262900a604801c08003fd0fbd84803e08010c900c6988022086764900002480387a0a44000a2b3a40000c08a8f0b00001880060821c61000bc4800c08040f904392c808444223c00263c0af001080800cbb012fa0811408985330000288046080010d6835bc80540f94a4001830ab0c00180801bd900b46c80960802209006528808c3c62e001c0617e20008408012af04c4888006,
  0x800259010828814e08001150151ec8104d0bb5402160803c110080d882a008b0e2100003880220c5004003e5d3478002208001eb01941c806c08009351f73dc802015035c000a0805a29000dc88006bd20f400360800dcd00282080360ec31c007e0b341800240285f0004e071274002a0802afb000b40805a09612c00bc05ad6c00640de71400387b095c004c080491f00515481ac08003cb5908cc806a8d4ab800bc080083f00d4e0804608001c1679a6480141cef14002e0801a03076dd0802006f1d0000a0801f49011bd480140800a991020d4806c083180500030481000b77ec022a2dd2e8039018ab28003c02a8f000122aab7400180887e0f00002c800a052a8800c60800097030e1c80c018561c0038080013308001610e636d000a02c0b8005008028db003008801608004250177b480500282bc006c080056539761c8006,
  0x807efb000eac801e0a6008007808016db0ead388014bd5ed0000608045c700089c801005ed1c00120800d8d0737a080061f71b40042a11990000c8ba3b800240828ed1000990801e08417110002048006509838001a0801c3301ab9481b60800bf5296408805e081c4630011dc81b80801f1b022e048010d31e140006dc1730004a0800b110014e480e208004cd837af8803c980160003c0ea438003008a9be5000018800206c82400425bf180003412fa680104081e31d000110830a207d44006608003e5844470808c040fa800520d93d4001a3a19c0002808000c101e4b0801208011d70409ec80de0800bcb01db5080140a68380054080a2a9007840800a100092b0066b48026047a20002a15baa400400800821032274803e0803509028cd0800408000610ed1c88012ac365c0078502524008008000b50800557033eb50072061e70003c,
  0x357f18002403add0008a02607c000811f3b40094080098f0045b480ba24e97000b408160970011b881400800d55007748823e08199f30000e4801e081875d000150802a08039fb01d04c80500801a0319b43c80340800a850201b48008c13cac001c17fb8c0050a185440018136a5c026e080094d0a37408258b4ac5000301315b0003208053ef00097c80300692e40064320244001408024f7006d9c803c19d0fc001802b5bc00220800059080046905a751003c0eba88000c08b380000e10349c0006080008b0b54c8806cade28000a0343740000c01a568000e0be6ac007208005150456f8805403a780001e08004c702c9e483780800a1f002864817a08316790003a0832a080037112c574804008026ef000f0c80480802f4500cbc4801a0800d4f0052588064080062b2ec200801e3834fc009816379c002e1ee688005a,
  0x80040f0c9c9080560e71e4009a080150b19ca1080364ae7340006080dfab002388807808008db1bd338805639efa4022002d9b400ba4a125803aa080554f000674809a08010f1362be080300810f5b0003c080120802033001704800608024cd052b90806c1c30080098080003d090658801213979c005a6e01b0008a080063d00358480ae08002e7015ac0803c08008e100455880c4080070903ffc080503ae3a00076023f9400c00804c790039e4811c2f752c00240801e4f07411c80180808ce300cb6c802e08001bb048be880a8040c9800cc08024bb02304081be0855f390002d481f8db64dc008808003df03b9f4803c042a740090086395b0000e480ec08008f915adfc801e08001f72414f8802a080274d001ff4801c050cac009807f5bc013e080006b043de0800a0f9c6c007a080283f006ba8804e019814000408239d700050480300a7634002608e000f0000588028,
  0x59c184000e0c7ee000160f8304003ea1b358008a081c11700134c803404755c001a0800f4300d6e8802e080002b0800043058345000608000f1372120812008006fbb947208140b17d2001501e298001de0803dab0206c480ec088124d00012481ea01b3d8000204e9440034378fb4009609a0800024080a213002fe880a4021f5000100646b0005609b9cdf00001c806008ee3cf000014801e143ae800180a8c3800720802947000b6c80160800119080016f0da5990020080535d0046b8801008257a5000ee8804804bac8001408006d95a8ed0800a0903e40078063204000e023650006408005b3006258801e08002f50800455019dc5077022c3f4009c080247f004d5c801e24011800781053e80012146a8c00244eb03c00161b9db0002c0800fa33863d8800430687000ae220fd4001e08005bf00fd38806e0805077000fec8016,
  0x5bbe4016208004492b6098800e080d37b0008cc8024081f3bb00016c807c080156b1906ec80060800337155dc080a4b62bf8000405aed0002408006cd036e28805c0800a75018830802808001374c78e0805c33cf68000608004e10687bc8078081af8f00027480a001a3f400a408034130194cc80a602cb380038080102111ce78803063d498001c080089f01c89080f8080030504a360804c18e658005a0805d4f00032480140801b23000df48094081d473000b34805a08012c100d470810a0800ce50065b4802a08361070001b8801e31e0ac00780802f6f006bbc801c02ec74068c0815b0b00014c801812968c00a008023d500180c803610000294c3890800808000ad15518080360800a390433cc801808018d903907c807c08035ef00090c80320802cef00fb9880340801d3f0a3920802c0802d61000638800a0800f17005a9c80240815da90010ec801808002b301a81480cc03ff540048080023b02d89480aa069c400082,
  0x816ab900116c804e028580000c0b36c8000a080002f4a6c1c800c0898647000024803e08000bf015640802e42d68c002608263330002188046080202d00084c8054a3b48c006c1951a40002022a18004c0466b0000e149c0c002a080006527b800804e08073bd0009bc802a08252cb00085081a4080daf5000ab88198085bf990000588024056a50001014d6f00488273e20002e049ee40026080078b0568b880720878bfb00003480120fce9000820801253000dd4802ab676a800600800265006a08800c221dc000a208002419a43348006080033b080035f020971000208008f500e0748064156e0400680acb4c0022bbcd1001920bc28c00d2080002f10c728808c08000c103cd7080180800ab5112a00800408011ef018288801a08002650ce7dc809c08000890de22480181b214c006c0800de7037f24810e080139f0fc2a880244e1ee00228080a0010001908172,
  0x1b1b0007e5edcac000605a138009e03662c000c0800b231fd48c805a0d198000241b4798000c08112b7000d6081f63f5f64034408003971f41f481b6080002b06fec0808e4b5d0c00c808011630b944c80d6080220f00c888804408004d513b8e08010080344506a5c080142ce0a800288153e8002c0802a8b000e5080060803c65001fb480520800359046140810e08000ef36fc54800e071578000408002cf014e80800e08011471e2a4c802e87b7d8003c080228500edf080320801ae30d3184807806193c000408009430c66cc821c07466400140e85ec055c714234002c0cc05c0072081eb0f0000e08012080a39f0004c4800c514bd40012082dc1100028080043e8c3800320300ec006a0800755021fc08012080ee8100011480980390bc0018087c23d00016480e20800cb5001c988002080026b029804801e0290d800487bc8f80006,
  0x82d78d000118801c07c080003e053c8c02dc2827ac016e01aab0034e08017e10e2994804e084883f0000688024080083f064510809006713000a808004253eeb80801c0801fa500d5a8800608002ab081d748072c13db80018036eb800120801e0b07c77c800c0861d3f0001ec804401ae640034080018d05c4fc80420e5368003c080008902e200801e07e1740024080376100456c8044128954000a3043e000aa400ea400ee08f07002c001c010004e1e3d3c00421f435000100808b5d008b50802c0328b800040803b390004508060094093f0000308074082f3d50003c880180800907a293e8807c2ca54003fc0ccfa800660802c87019554801a08004ff0d5c28800417334000060a413c000e0c25e8006c08007cf00ed40800608001fd080040700dcc5007c08001c9823914802001bf040012852bd800160800281049b54804e,
  0x416c0007e086a2850000f4806404bf240006103bf0000208084a900052c80840802da907bb54801003b2a4002a080044f1602908044080048b007be8805aaf265c00a00819991000c6c80e632fc0800485eb3b8003007113800700801471001e48809c08052ff0101a0800e0804aed00160c800c08085d50004cc8096080202d009040804208d818700006480180800e0905b3f4801c080c86b00591c801e0820ad30015a8803c0812e2f001020802608001df20a5e4802808098c300990c8014195a6400180800abd003694832e0545d001ce34577402be98c5c8013e01da24004a0a74c80010080cac9000bb88030457ea8001a01de3c001201c3f0003408000c11166e8802c25ed30001033f0f0006e668cb400060861c800a2080924700526480120800151087be0804e090819d00002c800a3e943000380809da9000b00800a0802069000f9c801a,
  0x38a49400120348c80054080363b01a7a0800a064a94044aaffe48008c0278e0015601a654002208028310005d0802a081ebbf00021c803206bff800300800b231bb428802e08000ef025df48086080958f0004d0802a9f199c019c08004cf0254c4816a032e9000400801f9d0016b08020238cf00040b6e65000a80803fad00318080061d925c002c0215140046022e30001e186ef400145ae89c002408005d500de4c800a0801597188190816202901c02460801727001f808248c4b190004c080096b0093d8801808003a1c1f03880140800a9f33aa008036086cd5d00009480661fae48004608020ed0a63d48026080e40b002ab080120801db700080c80168c9ca0006208015c5005fb48064081e2bf000a8c80a40208cc004e0a19ca900001081544168f803140800c31001ea0808e01bec400600199d400660805e850214f880bc,
  0x84358003a0800a9300e5ec80d20800ce3009ba080121022f4008c080830b00034c8016080095f00ac08801408007c9002cb080c07ef55000304e2c30000c0f119800be08187c00060802543023df080503f059000cc112118007003dbd80006080014b2c6a3c8002080163905d338803c03a490006cb463380028357e880020ce26b8001e080151f01da8c80ee08129610004b08048055c200024080006708000e907d77900060f3054002608005a7b12300803a08009a900378c80a20800cf102bff8817c0800371006eb0805a080004f574c9480240804c3300047c809a080e0530022208002af5a1c000a0800bcf232a28807201b8ac0036080085d004fc8806e274d44013605ba70018ec3d174001807cbc40046080808001eb614d4003c63cb4c0024080052f6df0ec801ebd61e00036080045d035b5c80140803cf70053ec8030,
  0x803541001fc8805a080b32d00072c80086bceac00300800449009be480726e3270002a0844d9100021480a6064b9000320804e530314d480760801ecb06210080ec0800223006f08812c16709000240800dd30011f8860c080248500559080cc08585bf0000688010082bced0000a8804863841800367aeecc001234a718000608081890001bc8066080017f01f2c0800c080030502d5e880441ec620005e08000890543548008080abfd00890c802a080038f02a700807208019ed0008ec800408020650d004480e406507c00021149680028080187123fbf8801e08011c30122ac80bc07b82c003a81471000241af1d8001a04c2ac007603fcd801881c85680202080215b01df6480600db7a4002003ab140046080dd8006c100001311da508078080771d001e00807a0800acf02923c8064080010108001af191f35004e0805045001608803270c0c400048dac440062,
  0x5231c001608003b9080040701443100381c1ce000228def4c003208016e1008ca880100b11980044080003b07a6b080460807e7d001fd480720716a000500801b9d11b6c0804c08004b1005cb88054050880001e08068c500077481a4bfce5c0282294eb802c68e42b4001283d0e802f4375860000c0802d0700cf58800c11afb000886b66a0000e080015b08001a501580d0012080092f0064a08034068928004808013af000ee8806008019790034f8802a3f94bc00060f8538001803fa38001e08037df0043ec801a0809ebf0001d880160801c3d01827c8036080445900a1d080ce080227300457484263f71d8016608013bb005ab4801802555400901bc84c001a08000df18587880063814cc005808236f30000fc809028d9dc005c96b9e400121fc06000b208004070e1bf4802c082243300086c800a080201b013a70801ec0cbc4004e,
  0x80a10500145882300827df90001888048034e6800162514b401225ddaf80076080158f02cfc480620bb70800b49a846000168056ec001e080150b06dd58805408000e30349b080926698ec00760800a7b001d40803808056d5000bb080280857ad900018080c6054384004202529000ba189b1c001a210818006612b9a4004e0809037000460805408001bb023dc884aa08125d1001a0c800a327c30010e08042dd0003e480141ef9bc0006080046303ad0080240801ab9001108805808000e308001c104eb5900540800649b383e0803c0297d8000808008213cd318802809b02800a208131e300020480060803cdf0433088024032a3000865602f4009c0800c8300293c80960b9d80005408011fb173e588024080dca90002b0804c24a7e800722d8d6c001408036bb001364807e0801145121d308046080025f02b3a4806e080031d007238804608019b501f6448020,
  0x2fc5780010bb97580026039a4c003c0805d130003dc800c0c7f8400300a086400100b3124005c080007f08001bb2f25ed004008000e308002090e46fd0018080017f016764805401d2bc00c618cea0001208004090039848036080016717b3b0806e080028d054334806ab647e0007e110b74029a02b110000208008a500aa5480e20810d930025c880680800fad324a7882e022bf48000c092f400002ad376400105f3ed400381c2f2c004e11911000e420ec4800360beb1d50000048150080230900157c80960804ce7004010801e080243d0b67c48028033b94000e0802a4f063158804c080031300cd5080260800755011f54802208000e5a4f640808c08ba8ef00009880c41e4c200078034950014c0806845006608802a0889d11000034802a0800dc900f2b08010104cd0000c08029bf007ae8801202c9ac005a1abda0004e03e8740276,
  0x141eb000600800e3b00509080f008000e90142708006080035b00c26c8030081bb95000afc80e80306fc024c08002091166ac804208009ad08fe38800c20ea40001e11d654006221f94000340819b2f0017e88014052990000c08000b3055ec881660808edb0029f4801808e5973000024801808000c708000d30a230d006e2a73f000480805a17000280809008c2af5000020811e3bb794000eb2f3a8002208000710218348014080059503d2448250080dd9b0004ec80f8079484008408005cb02e78481b6082ec8b0007d8803608071e1000b3c81200803ebf01d8e480764c26000098080017b00dbb0801c0950b800b4102a50001ad2a3b400040801619013e24803608022bd012e888006080205f00b3dc802a081d587000bb880bc065c30007e0292e4011e08005cf856218804877f238001208003550383c480720800059080021d105c61015808057d30064d0836c0c4738004c08000ef0891c08044,
  0x10f108005202a29400660800f6b0098e8803c0800be900d9b0806e8f383c00d6080020b05d2e88192a1070c000e5c58580018080033506bcc88082080555b0020f4800e942d88006608231b50001c480065d50c000be0eb6a400082f49bc00701cffd40050317c840138209314037807ecac0076080068500ae48802a080856f00774c8072080051b003330803808092990008c0802808013ed0c8190802008068d7007d30806a100001f08000430f96cd00020806305000b1880220205140032080a283009c50805a08018670017ec83c00801aad002b04801008001c1025d6480480802eeb000e34807a0801d71005b7880100801fff0699d8801811b7b80024080004708001013c83410018023850004208001eb0800377018d45001208006d9603af8801802356800021ef1fc00540800af10156f4801e04cc1000ca080aabf000924809e02ba80010008004eb005e8080900801e89005d608248,
  0x144d3401f608003710800449004a89000210d0cc000c13756c003a0c8688004e0803835008304802608005fb0031c0801608064c000208016750d9970801202b8040066080092b003260802e53df0c00200ff7e40054080d4a50004b4800414a54c002c1f51ac003c7a6a7c0082080032b00f180810e080296f010b248398080033502921c80340827661000114800e178b5000720f890c003a08004e196ecb8803008006a3003ee8805008056230098c880dc4b58e00002312a54000c0504a400660b1e6c700000882400563d8001808003df0047f8802e0639840036ac3bc000ec5083b80082080074b00f83480080365cc0040074c7c003c080f1210036e4801208007c90237a8803e080079d44e54c806c0452a4008208027730032a0805c13ead803940800059033c0080842c38c801b2081f59d000d9c80649a8b04001a,
  0x81151900013080420802e2d003ecc8012dbf9380028210738006202b00c000a0800d3d00ec408030304560007408702310001d880180811c230026f88028096af9b00001880c0100000b0800071399d39006c08001af01242080fe5cde6c01ea51d170008c08004d50b66d880161432d4004e01e45002824cd15400900800db7006e0480ba0ce3e800cc08006f11ff8c0812c0805bd50095e8801a0800d55004cfc806c080085f025a8c80060800b9302bb50807e1bd0840036087058007008000c502aa088002552974001c0e4cb400081a7314001e08001d301cd00800a3185dc006e01f75000102eb27000620be184001c57033c001408005d51bc8e480300800f95071464801e0800c0700a85080600272b0022297ab6c00b8080460100a2848014045e2c006c19efd4004c5edb440282080010d01932080485fa1500236,
  0x82a1550000dc801c061344002008004d5036b3c80487fdc0c00121d7b80001c1a4048001e66e6f4004808010b102bee480c00e655c02a00805d47010ca4802668a9100010d7dc30002a0b91540090028584000608009ef004650807a08101c90003a4805208001613491288038833c680084ac144000484199b001782e20c0015e080501d000334806c082758f0007848024083bea90000c48042080033b4827e0806408012b31fd088804408035990009d0806a08222d70002ac802408003d7cbe8b4803208038e30086b0802205c5a400e66439000096080739f003154824408011d10060e4801208091f90037f8802a08022e50029dc80080acb140088080258d005c3480d2133dd0000e69aabc01cc080f91d00035480440883c401d8080f79d0010ec80260c5fa8002a0811bc70002a48058970eb4001808001eb1864bc803608415310001f88014,
  0x803c8905971883ea2e17fc001208006a34f68c0809e081e83f0000a4803c3bf8ac0016080049d19866080540802629017658801a380c84001602a8b80012080006104950c80022276900012080022300fdac8004082367d000fe4802665183800880921d800de0812f8f0004ec82f004597401186b49cc00480a785c004a023068009a09729f700002480440800dbd01b1ac804608003771718d080480b5aa000321989dc00120800649002f088054033fb0001e4a8304000a044a60003608001fd0800223009295001408005a70184dc8010019af400140800e270144dc8054080a4c50025b4801e08072d7001d20800c5c8f2801ae4b15cc01760888d6900004081a20800eef00cb1c8258030b6401ec08005f36d5e94805052bf4c00220816c0f002730800256660c00308b18b4001817a95c0094080003b3bccac8002080299b00a9f08012,
  0x16a91800b80803cb500a698802419e330007a03c044006008aae4020405d0dc00300800e2100674c800a080063d056760807e5429ac00060800241014e688006080309104842c803013f0d400aa060f880034080025f00af50800894262000be08002d7006ccc841a033e7000180800d8b5b3d408012080010fd72314808608011c3010430801008014210248108014082b751000208804e081f74100016c802a0800ce3244d98800a082413900030c80207b83fc0058080335b002094827010debc020c0803e4008408001f314e484802a080017501be808058202bf0002008001df044690802a0b7d64008817730c001205a648004830bbc80014062750031e04cc1c005208002652b15b0806221e8ac00ae0da050000a10ef9c001a0bdaa8000a281ae40018080098f0304a480080fe90c00b20389d0000c,
  0x8004a9015294800c0209f4000808037750031648016a58c280002b17d540100068a54003808780bb00014c8108083311b00064c809608005810057c8800c0800fb30488f080ca0c099c00080803347028b7c80760800985ce21a08002bcc834000a08000b54ab66880f20803847008344801e08036370083488052080051b0037a48042080001708000656f9001000c0e7a08001e080024b1700dc813809327c01e608000493f7230837e12d2b4000803ea8c002a0801e0100e630803015677000be080a3e1000714800c0806c1900035480080811db5001214803017db6c003008000a306f2bc805408128e30001948214030c24007e0800f2905118080143380d8000a254a54000284c2c0007e0306440096080a4d5000e78804611f04c0032082a4790003f880361e5554006408023d50243b482ba1c6880012608006fbb5204c80d2095aa21000010800a087e73d000144801a,
  0x8091270091a080d20804e2b0002e480783636ac02880800949411b5484f2031138003c03f220003a029a0c001a098ed80018080125f0385a88076080359b0016bc804e08026c90add00802a07df6400080802d07010904800a17f6b8003808042430045b8801c08016cf05c520803c1912c8001208041cb03cbf4805408f66dd00002480240842b830000b48008782e0c002226dc0000120800fb5099a5c80360788100018082d40001ebc01cc002a02b2f0005a2a69e4000c080527300cf848012080015d08002f5023641000e081a479001e5c80a008001b744d8f480d20390c00030080071389f8e0805a0800af10055d4813808c41a50000548006080024b08003590202b1004e0802795000a2c800e0800241036cf8804208029230021a480040800eed00207c802a09aff80126080430f03cc3c800ec297100354080d069004ce8819e08112370004ac804008022f7000984805ad723680006,
  0x80b4170003c4802207f548002a0a61940008aba19c005a0205600060045f2000460800241078cfc808c0801bef02aefc802e08042970153608002080062f552434800a01fdb8000208000ef0e2a5c805a09e4c7f00001080040800199ce36b8801a3376f40006080009508001390a19c9000a08002d74627ec802c01acbc00421409d800280805b250026e880480479b80006080029500afbc800c080006b053d54802009908c005208001c904ec30807e13016408a0080314b002ba4802a08008f5009060802a08000e503a62c8002067ca8001008338e9000438800808007e144d7888004081d64d0003908096080050b0941ac801a0804f7b000710800430097800300801f510008e88084080011b063540800602384400020801fe701f27080120294c400183207640006622330000c080023b392a88802a0801a69002ad48046955818008008000b308000b5014439001e29d9d4001e,
  0x801b4701db68819408112390002008066080100f00223480400dd184004a21ef2001180800517456450803ebe14f401a808025930008dc803e3f45f80012084f13f0000948006080087100c398800a547d340062080336700b9e0800c0808639001078801008248cf00025880a808001a50ae7c8801a053384000a062cd000b46a0bd80006b0fcac0008027e8c0084080b4c7003034807046c49403900b17bc01fa080004f08002ab1630f1005e1f50e4004ab20900010e06488c00342bbd440026a8cc1000220801433008a3c8012080006d08000b31d0da90026080127100f0ac8046080010117ebf0801e2d417c000e1b6e68000c080a493001480803c619be8001827b738007e09a64c015a62284800aa080e5930003d48018080074f268dd4804e0890113000128801008007c942ddb8804a0805deb0052f480c4037e8400241b285c06a4,
  0x8180170006b48024cce904006808028610008b480a6080039700aa40801a0801b05002c9c806402a9cc00b608005fb394738801601ba2c00320804ad5000c2880180bcf18005208011c51755848252080006d0567f080f62b3374007208000a33ac98080182929b000904279b0001a080521b0223dc80480800d1326596c806602e060047208012b9092ff480140800b1b12d41480340800c9d002784800208004c702c4888022080774b000d14804a08114f5000f108070024b10003002cf700002027e2400420800503002f08801c0800df30153f08014020548001808073e7002308800c0848e9b0000e080180800463080067f00367100848598c8015c0800edb199a3081960800191156024800608005db453198805a0808bd9000ce4810e08023dd0d58b8801209c476100000c80240a3ac4001a0801855041de8804e0949540060024c7c007c08010930015b4815e080c0d70079e881ce08008db008ee4803a,
  0xa64a14005ab38eb8008e0800035080055704a3350002d13578002805a0d80060083866b000078801808004091654c8802c0c0fe00028080101f1f06b08048056f40000c21cc1800440805a0d000fa0800408003f15fb908807408a8bff000050807819fb400066083fa8b00048482e208001a512ad90804814dfa0000a767214001418994c0028028f440012030390001403ced8006c08005a758bf50804682ee0400180800e570075b4800c03ca440074ad91d4000a080004338a72080c6081bc91000cb4800c0800199197cc4808424f1a40134080470f00196482aa0801231002ad8801a02daf4000a081799b000db080020804b1f035804803c0803c6b05fe9c80fa08000072a8a00800e08019fd004d5480640802fc30192cc806caf7f7c006608019a90d7478804e0800b2900312c83980800dd5002b0480660802d610014e0803a08000b508000fb057ce500020b3a280022,
  0x59fbbc007a08b420001e3aca8c0034282da40020415d9c000a200c5800080814dc70001488052032cf400080e417c006a0800b890066908072064374003e0804969000430801c73186800380aaa9800280801bf70c3d68803e0e5e3400400800269010884802408007dbc2c07c80440800eb92ec61c80045b7fc4004e0f29b8006c080663b0008108480080007f08001eb07d191000c223db8001e08006d991830c80201f972c001003825c004a01df98006c08041ab029ab082140802f41001908809e08001c9112cac803002759c003608012b9083320807e18de2c00360d3d9800940e8ef00008466900002a080042d031bec8046095760003e080184d000bfc8030080036d007a5c801c0800685003bc4801e0800f7f086f10800e080006108002ef0327f5005e0807883004518801815d6f8000601f80c00324928080066,
  0x87ae01000024800e097378002408025e100de70804c08008db20c7188020080033503b73880120940ac00360805f0901e308804608feec001a0a6d3800be08004eb0070bc801e08000e30a3110801408006ad00255880280801d800cc080009d3c47a0812008007d3082fe0802a0807d750006b480263dc18000b2080266906e7e4808c080b4e500260c801c080ad65000504803e08643b7000190800c08010bb01c738856a08021f504f15c808e083478011c080038f0ef990807e08002bd1971ac800c0803a1300746c804e80e12000400802fd1000a2080ce08004a3006284800c01bcd4002808060d90012e48008088ebf50000dc802808013f300102c807208044ab00517880365e5534000c0800089080070902fdb5000208006472df1708010085c933000090805a17d15c0002080002f08000350f46290034ad03d0007808e320006209fa240028087ea6900003c84b0d5276c020604a3e0020a0801565063704801c,
  0x81605b0001ec8086080ad5d0012c8802a0813c1b0004ac800a083951d000120806e0809095000bd4800a08006ad3f4050800608007f7031e0c80c2080018508001f700c6e1005408022db008ab8800c08004bd08005ab007b2100722e03e402ac51130c02f2080004f665ac0800262a0ec00a80801e2f1674c48052085a9530000a8803c08027550012f0800808008dd0031c0814a084de79000074800a08002c5046b7880120ca8b4004401a314001608019b10021c08044080c28f0004e8815033c248004c0806ae1000780804e0806b2700096c803c08017b900ce64806608000e90b946080500800fb501ea008012080146b124dec801e3ec660000c027308000c02e9d00034080048b070758803c080035900ff90800808027c500088082082360d00012bfcd5400540802fed00159c803c0800209069eac801a08005bf01ac9880ae0bc41fb000004801008009770074048428106d54021c098d04002e0807b550019c8801208018d71cf6a48060,
  0x800f7f021bac828a080045dc6eb90803408000a7104a7880de0800eb706f1d480020801db70068c880b804225800180803b5300709880840803b23052020800808000a308001fd037ed1001e082c009000c5c81720805eaf000270803ed072b4010c08008bd013b54800c08016f9005de4805608002cf45d328812a22926c000c0ea63c002007c59400340807a93002784800e08001cf080059900fe49000c0801d410c58f0801c080de5900256880560802b2707ea94803608003d700bb40804c080011b0171488018081c70300010880ba208d1c008c56a6dc00cc024fd4007e0807dd5001538805408841e1000070816802746000c4080428301efa880720800bcf0b03dc805a08002ef02a3c081560925d1f00003c817a0803d3f0062a0813a0841c7500004c8070411024000826eebc0030022cf400a86e09e4000a18ad8800720b897400020800dbd05467080c608a1c5900005c8028080321d001a4c80ba080033708007e10075c10096,
  0x18e40c00b40d7c64002c08008dd0511b48006316010001c04204800121bed9c002a08054c50013208074080921500b828801608003cbd12c5c804808036f7004fa4802435955c002a0801949010860803e0802543000724801608000e5018708804e080aeb90014f4803e08005f3009d608064640d2800546d74300054080246700b2f8806209f8e4008a1e3370066c0800cf1043258801c0837e7d0001e08036080093500900c80180801a03001c2c803c146c0400606e9fac00060800b650f9d808080144c80002887a830007e8c2fa4001e0800b930036a88006080fac0066045ea00002080143301e8a4801c0809d15000234801eab082800320e0fa4004205f5c000dc18fc48008604b454001e086dd5700004080120801feb0006f48036045050005a0dedc40018316814004c0800449005a0c80aa327e60014e,
  0xc20d80078428e48001e08129e3000a64800a1f92a8001e081da7d001b6c803001b39c00180ffe04000c12d7f4009e0804cfd0160e880de080c4cf009a548006080161b0a3700801208016190a0354813c08034af0462cc80ce098a58003008005ab002f688174080006d04718081247ef55800da01fe6401fc0997c9f000024811c0815719000a9c8010082d7bb000084801a080018d1a9b00803ad9e38400200800fef00313c80600804783000c4480b40800de7072a9c801208044f9003e008016080017508002ab04d6ad003c08051f70179948048080075700555c80126eb6f80084b0e9e0007e080051b005fac8108080127300c7d4803c080799300711c810a08024dd031648823a0800067080014b05a87500220800089080019116a6110032036e2c023a0806fcd00021881c2080015b01a3a480de084081d000088804e080dc75007174801003864c00422f76a8002c01e6a000be0b1b7c000c0808ca70034bc8018,
  0x8001f330c174801e08b4101000030803219640c00e408053e9001d44801c0eba6400020848ebf0003088016c99dbc003008218ed000a5c80240d6b24000c080040f121c2c800cbb217400120800bb70dff20808405faa80062248bdc00360804b25000458809c08029e9001310825808001df08003c700d341043c56db5800080803b7b0006e88048a437080028078e5800148735f00010080055d014cd080780846c690001e08026080042d0542fc80520eb05000980800599011d80803c12ad7800340800a8b0074a0805632ecf40064080033d08004fd01020d007abffc08001e08019ab00300480460235b0000201a4d40010031fec00484673c40032080044f00f68880de2875fc0004080010103221482be5c767800e00805297005a6882fe119e14001208178df0003d8801a575a2c0046154818008a17aa2c009208023ef035140800c,
  0x828e2f0005b4812008002e309e3b484f29c96b000220801f0d01242c8092080a3ff000aa8802808004c102a6a88008080204d000ef8808202accc000208030230156e0800408000e36c3d9880782acac800180801025000ee8802005ae08005a03952400540ebc64002e081e26300090080120461340006080273700303080680800469031400801c0806f8f0002588014080121d024c208022080158f000f84800643a4900020080d0ff0001d0819c080952700e598808a021edc008408002c508002e3025efd03ba0801085099fa8800e08028df000cac812c057514003c01ec1400460800e3b0129f08084085d475000138803008025cf09415880064092240188158f24001e0ea830003001c510003c08a790300008880243bd9d0005a0802fab008bdc807209ddf9d000008804602e404001824f6240038022dec000c0800bcb00535c80ae0ff7b8001e080fd3100019c8028,
  0x81adc7001458806008027c50118088014080058100cb80804c080064100c7f8817a01c074033e08003050365f880281bc10801340b7d40001c0895b7b00004880320489440006047e88001cb60ca0000c081cc7b0010c880500800c0705c278807c064890000e0b461c000c080368b00058480720800301378f388024b248d00058062d60017a6fd86c0098293da4008802a93c006608000df0f3a20815204d5c401ea4388280278080175d061828821c0830f230002808016450474002008214cf0000ac801e0801f4b0032a8801e08005d50044cc801cccea5400061c1898000c08000ad080035f034bc10048715d1000a8080013308002e30835e10044020498009ccb71a000a803f650000a080020b08002e7012235001e080ace7004500804808019c703099080121d5c14004208046010013f8806e388264001612714000900831a390000608146,
  0x804b3b004a58803885d768007c0800b93003b4080a40806191000328806c0806377005d20800c080059fad1868804c4a283001a003109002160800d4f0016b480de080038b0c7088804808194e3000fb880167c14b400cc08006f713578c823013a2b4006a06b4c000ae0814ad30008f4802a080002507f7108018080467f010320801a080042701eeec80182d4b74003c08e5edf00001c803a0dfad0004208009a3005d2480c21294a80016080422f007adc8030026ff4005a08005ab00be6880200800a6f007cb8800a09aeb4006e080a4ef001148800aa4271c009608001150b7108806c100002914d180828201d78400e00f8e3c01062e059000d40803139001468800c01da7000f608034c904450c816008005d50fb30481ac0800e0900166c800c0800a8504016c8048193574002208004c7049b008014080460900e6088066080011b131e2480042aad4c00243050ac002a,
  0x8009a901a9c8802a16415c032a056bf000120b13dc005208035810026288006080d085000774801e01fbc0006608e1ac0002081ac0b000c10801e04f0840076034f0800080800a1365591881000812e41001698800e23447c013c080159b3077f4815c0bb91401fa08011a50131088078924ec80040643068000c0810f0006c0c8ef800140806f0d004cd0803c2adbe8002e080017505202c802a19c69800e609f410d000014816608322790003f080f20800c83014d5c8016080130d001f2080140803df30012388028021a08001208235f30000b4800c01c29c0032080432500054880120825cb700049c8070080398b00168c800c080085f0bbfec802608ac3f1000020803c267f580064080ec5d005e2081ca01c19c00520e3a4800d208027af011b14806c0800029080003b15b635003608004fd04674080360809c9d00bf1c80740814c590000bc80180802f75010dcc800a,
  0x96846c000c080644f0079bc8084080139100104480380805e9f00e7a480de0bd0d000280801d23001da0802604abb4011808006550adb7480481564140026081762d000b68804e71d72400360e6540052e080040f00a05480d6046e4800020979fc00462069280036081caff0001d4800c08002c5009bdc803c0b8b3c004e0800ad900a1d0815e086ad400f408026cb00beec80aaa47f88000c080015b219a00809602d5440028080108500261c801e0802cb3003288801242fa5c000c5faabc00180802e57020b2c800e080245f0069408010080044f06c1e0801852b81000060824ea100006c802408be12d0000248024b3d684003211f8f00040b72c1001ee73a36c01c6080155f004608811608000590334dc8154081807300012c803001b5c400561670c8001001dbc8002c08109e7000590800a69437400605133e40032,
  0x67b5a800c06fe3080046080f0d300086480b0025d3c001c080614b00720c8122480d1000640812a9900208880420b5d7c00ba0803c85005910802a0b4b64001a01f7780034080057722bf00803e0800517006f4c8096ab023800ac0802a7307ec0084fa29911c000a0701880048080029300b56880200597980084080587b00b1e0801e023bb4004208016bd000aa0803018ef000066080cdf7001fcc805a966b80016c080052701cd88801202553c001a1d17900042080636d0019c48022135e28002429b8c0008c9b1f28002290dcbc00180801a7d000b64808005512c005405d43400c4080035f0487ec80d4080184d08116c80584d5a9403b003961c014e0802a5500057080d80804ce70037808086aa5694005a080060d00614080340800c771d9598802a080e5250002648044083fe59000154806c641d440034,
  0x2273400b608195170002e082c408000ef165a48804c7d5bc00006080597500603c802408067ab0004748030d59b940104949b44004208000970800101498201000408000ad0656288014093272b000010801008690ef000150802c6253e8007c080023b0508e08038080d6870060b08004080169f0f5c288026086423b00008c805808010910097bc801a023858001c213480009e08e1c370000148036080085f8eaac880420a760c00c6271f88008e095f4c01f40a08ac00180810345000374800612ee18001cd36890001e080027700abb4805c01ec9400840860a4900007480e88ed31c0164080a2d10028dc806c080b86700032c8022080df55000120808a64eeac012e84c2f0008208024c500087c807e671df0002408220210012a88074080082905e100801ebefd8401424d7b4002d80806d7f00037080361cedac003c0863f61000044806a08003290061f88020,
  0x5e35d400880a593c006c047d54001e5c39e80044d01740001e08121b1000c9481300498e403783c19bc01fa147c4000fc01d4e80076c8b2e400185d983400c00800925674ab480420a5348003c080052f37f9b0800e081908500076480780800c31001aec8004095c4c000e08003ad684680805a15a63400a6541680001a09919400423b8fa80030b9dce8004c1e28b000380800293016ee0809408067cd003ac8803e0a13e3300001480fc0891b5f000034810c0274d401980801aa704f2e4830208004ff0045c8804274b63c00a0945f54000e964198000c0802501001180802241cdfc0024080721100155480200c5eeb500000483ea0800fa108f8a080228cd1a40006913a1000242b73e8002a0800ab50038348008080059f5c605c80a20818941001a6080a6082263f000114812802216c001c,
  0x85d379000090802008051df034130803c08610e500008880302214e8000c080c57700772080040801e6d014778805001bbc800161da89405c608025f706c940809a0803ffd001dac8002080377f004ef880100801537004d588098080ac57000188800c0806a670002e08006099cc1b000014800c0801a51007dcc801601c1d0001404c22800101f0428002a8993dc000208040bd001390801c0542880012080ca37000294802c080159119673c8010080029300747c80660804f850019b0802a77787c018e0b9860001c4298e800e02f60d800dc08030df04f5908420081a4fd0000f0803208003f5282b84800c01fbec000a01abe0007408336d30000b8802404c87000ae08011450a09cc80e2080d289001a10801408069010024e880040eece0001a081d36b001394801c0221ac00020a6137700001080b40800097275158803608008bd142064800439947400440800cfb0503848030,
  0x800bc301d55c806608058a9008448811c0807af900380080040805c890011e8805c08016ed002a408004966bb80056080434f00159481fe0363100006080107301ccdc8064080048b0aa7e4800208001373dbb18800ca0cbe0009a095c715000024800c95dbac0422080005308005ad06a85100ac08016eb0044e880300801f750356e88024080444b00fab0802678f3a40064267e6400080822c3700053c81ce0803d91003190800a01bccc0062080136901457880280808bfd002418801e080006108001150625d5002a10f578001e02775c004208008c3037bd880de0cc3e4002c09c6d400b208004e155656080e408000670800089052a59000299fb6c00960a0f78f00000880d80817a1f000128805e44535c005608000891272b0842679afa40064019c44004e0d72e001a601c8040022082b3570001b0801a0fa0b40052303df80030037de8000e040684001c080729500033c805a,
  0x803d21004ca4800e047800001008167690001e080a40800f7f00455880420991477000014800a08006fb005a008044bd3dd80052080085d6acc14808a080119b000fc0803c0966cb5000018801a041b4c006a523140002c0809caf0007b880ba69eaec013604bbb80122080044508007cd00517d00ae044e18012008003350085a883ca0a490d100000c8038061d5c000a080004f08000d3031f51001810f920005a01f404001208022e500f5288026080eacb00091c801806e464002e11d1b000020800407004d6c803a0800371007e78807e0a7d40f00000c803208c8a2b000038801c2a7b60007e0239f400960802ea3007ba8809208003ad00a13c81de31d5c801ce0800fb316b2f4800e08010fd00e9e080780bf390002a0800ed10119cc80280318e4001408060d900643c8034113964000208014e70ab3688012070e5c00100800e5d19fb9c8036b313d80096080021d08004ff015595012c,
  0x9b7ed4011e0269d0002c2b35f80006080b37d00b7ac800a08002b33fa188800202557400461880880042080421f00044480020805381019dc0803a2dcad4001e080025900d950807808008bd00b52080542125f8001408012b9000e30802a083b07700004c807808259bb000bb480e260187800480805135001e48802a639aa40078089187d00009c801e46f99800ba5558ac007208040db0220e0804e080009d068094802a080047f0d2930808a04b084002a0806ca900e3288038261bc800a21c070c00c40a0b70b00000c832c080062f01967c800a0800f0705a5a0805008061e102134080048875080062080013d1854a480640d42a4002a08396310000488024080033d0df110804a0e5b44000a1fff980024080069d0d3860801208096400aa56f7f8028606cd5c01865c01f0004a193324002e249f6000325c04dc0010,
  0x2c280006c221d180056086541100004c800a080413f002028801e399dbc0048080025747d36c802a03f258008c97edf000343b1dc800aa0a10b4001c1cdb74002405af9c000ec991d80096089f25d000044802802478c0014617c24003a08092c50003c0809e08002599c6d548100080403f007d7c86a2080bf0b001440801e0800c73155dfc80060805803000678808c08019b10054a0801e028cb4000c0ee26400b2133bd80050175a680004080002b08001cf14580100020c54c400460962b2100003080380c5300002808000c508000e30375f10080080019900ddf08016583e3c00080800269080038b00df95007e080326300e4f8809608000c72493ec8006080b91d00014080120522d4005a08005bf26f15880180eba08008208009c7176ea480aa0896fb5000020801c0800abd06c8b880020803551003d3c80589f29640062080a39f0025f081fe115d5c04d4,
  0x80001f85708c80040ed72c00140587bc000a0d48980050467cc8006a04e354047617f948001c0e11e0002c1022f8002ed8129c0086080c6650031a080780806f79005c90801003b790003c0497280036083d6870001bc80720803983003fd880020931231000014801c0ac207b00000c805c080653900445c803608001b108003d700fe1900d0081f907000228803c080349102c37081fa082135b00070c80c0081efcb000d34803633949000040862e610000a8800e080026b980a4c801c08003f1015d74805a59cd60000e080362300280c80b20800e71000f60825408012712e710881c80804df900bb2880c63f231400824f8348006608004070674c4801203e1a8000c0802f6f003f30803801df60001842db10000409c5887000018807e077c1c00260cd660017408001bb03e8a881c808052eb006158800c059690002808021e91272008006035d3c00ba,
  0x23b680198080089b00b1d8838008011f5037238801c0800b57384de0802a08002dd10d88c80566841600018080023b0eff308064080050301327882940801b9d003900806c080e14f000198800c083ac81000510802c0bb6a8000c080002f0604a08046080b2c30007bc8008bf2474000c08085a5003cdc8048021e54000c24bbb40024080c56b005834800a88c72800541659c0000609302dd00003c806e20a8c805820800281008f84800a080d1c30030c0825a0397ac004608006cd0f360080780800481d24b908032b975a400d01714d40044080001d2e8cbc805a0802e03058af080421d82d4001e091810001c1cb5b8008460edf00018087ee210001208024168678006c100001355338080060803daf001ca4801a08014a123a2c080a0080a3a5000300806e08007570030148042080a651000460801c25e408001e08083d7003834802072518c002803f9e40050,
  0x802f2704cf50801804e5a0001808003c706a2f0805a08007610800a21001e9d004e08002bd08b920800e080259300c0c480240804eaf0008d4801201e42800460800bfb01b714800e0808fad000250802a044a7c00be1a21a00060033360002008018b90dd660804208096cb00261480520800185240e2880181457e8003003a7e8000c10000250dd9108150080020b82f7d0806c06c9d80002080011b00c92c8048080035521161c80c0046f7c02b20802a1d006820800a0985ec00a8097b9c003808018d700539c8222080047f05280880a808004430ca0b880e40800fbb000f50807093f5700012080042d004a4c803036e3940002080096b61d25880220273cc003239d52000d0080045507d1008042080eac5000abc80360806ff500033080300800139010590805cd16f08001ea75514005a0807b350083c880241ee8c0002e06b7840012080074f2861408084080041b01dd7880d8,
  0x80169300d460801e480334000608046270133488034086e55d0000f0805a080079f003e1c801e022740002a08033d30095f480440800a1f0316648078080549d0076fc802208b6b00014168b7800be0823c6f000114819e080102b0154b080c8019e40030c0828aa7000098818c08357000a00803c43002070801acc66a400b40828d4005a08003b92d8200809a08039e50007a4800601b6c000200558800030269da00034b7db180066080016f080036d03ce6500448fca2c007608118270014288008191cf800a008009eb0471d8805a08001f32da49480186b652c0030080bb6d001eb4804e57fd08005c0800dd500d1b0804635a78c00124e43200002082ea2d00062c801e0800013080010f26e121003008046c900094083cc08016c304b7a8800408002e706972083141905e80106080094f03ede4801a10000952616c88082c8de94005008009a90f26fc800a080015d080025701c9810018,
  0x80e01d0001448122080009508000c11fe201005a080108518ff0480220df308000215197c003a0806439013d70802a57e25c006c06a07400b60801b4f04c838800c0803f8b0027e080100803071045b40801a0800d1300fcac806c4205b40046080041908007cf00517900f803e0a800c0080018504499880fa08613bb00006c80480800b572b4fdc82ba3d95400106c2ae64004e0801c09007d588048082bfd3000378808a05685c001419696c00240529240064080137b00ffcc82300385ac001008016db00c35480680842047000044801e0801459025510802408016eb11232880600801b2300660880160801697063f0c80240800b93012f5480180800655004fd4803c903f9c0026c76640001e08439b500006480523362a0003c0ee5a802100803be300142881ee06c1ac028008007b516fe848050028a440076088f153000060806c08058b50037c8808008002870cdd788016c08b2c003e,
  0x800a670a4850812c080115f0011e880560800c95040b8c812650764000960cc944001208652010000b0803403475800ba29f43c002a32a54000240800ed1028248803c19f080009801c9300108080203314a2c0807e0802eb700454c80169b84e800600346c8007a0808ebd007364819208003b30046c081e06ffc8000640e7ee8003805825801000800089020808819408002230d4ba0808408319af0003e8800a08004a900ec04807a080121d00a150806a0800313948ccc803c05a2c400184be67c002a08005e7024b4080060804d0500030c8044080065563e894803408000ef080013d01728d002a08030c7002f7080300be5f000180825a750004e08036080076d37a8a48020427c640030d21d5c00182bb244001e3986480034080017f03a68082d09caf20006e08010c90032e481660808447014ad8805674d364011807d91c004a0811b31002d988142,
  0x23a3c004a080922f00d478810008011fb1a3f888008080307d004fa88010081052f0038588012034df40008084d7530001f4800a08000b30800125353e51001e4102bc008a08001c907a8e081940804dc9000e788046a8ed9c0030080abf100972c80aa086aa5300002880d20800c312899fc806c08004c100435481860800e6b01141082be08020a100080c819819860400420836c2b0001c0801c2bd538002a0800043042ffc801211d270001e080830b00ee2c800c1253c4002407f314005405be8400e0082138300046c804006a764012022aa24001e0802b3d03cc3080020800241081c1c80a60806fb500a44080488a97b00044080a72d00c988808e0804e40068080007102ea6c802e080003b26e9e0802a01f65c011002624c03b204bac8001e046adc0050080195b22315c80300701bc000c080179f0145b48018080122b00469c80128431a0008e738dd4005a,
  0x80a931002e8080086ff2b0001c080a691001e7880325bfc0c00480808ca7000674801c080045d0ee674802a0f5a4801402214c8001061b8e80014b84230000a080015b015bdc801808000e302a90c802a0800ce3057d38802c4f3700042a08f738b000024821c080016701032c8006080524b00d36880441e6560001e07bfa4000ab380b000380802135081160801e080f1fd0001dc805a70dfb00058080080f0abd808026080017f08002e700e9d5005e326c58003808002830ab338811a5099bc006008011830027f48028060fb4002a08019cf074e50800c08297830002e880320800a6f78ef14802a086c20004608060370004bc804208008bd001b3080a220a36c005c0800985122e1c8030708bec04620579d0009ab6b7f4000e09aae6b000020804c025638009808021950012e88040083ec3500028882ae0800e3b11e57c801e08098f90049c0804608b917900003c803c,
  0x6a93806aa080034702251c801830709c00123bf330000a337e6c00260801bc502c63080340804f6d003b88802608064db000e3c8054085b74b00022c802e0800fa700cf4880920804efb000c7c8046080043f2e216880140807a57000200801008002810140a08026040544002a684d40003a062a24002a080325903fe5880a20800071080007f2e446d0044ce9f8c02ce0cadd0000e080166d0036948058080326f00317480ae0810d63004608804e08030d100df8c800c0800b8d12b42480629e965000660257d40082132d20013a08043e70120bc80e808224f500030c80bc0d3604016c38f40c015c02d03c0014082c58700044c801208000471748d8809c19f8100028,
]

theorem S0 : RSFrame.seg 52065338000000 52065338997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400104510104154154555541145555145555555515544555555545555555555145511555555155555555545554555555155155555515155555555555555555545555555555555555555545155555555555545555555555555555555555145555515555555555555555555555555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065337991808 0x0 D0 7976 = true := by decide +kernel

theorem F : RSFrame.finOK 52065338000000 52065339000000 52065338997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400104510104154154555541145555145555555515544555555545555555555145511555555155555555545554555555155155555515155555555555555555545555555555555555555545155555555555545555555555555555555555145555515555555555555555555555555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065338 * 1000000 ≤ n → n < 52065339 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065338000000 52065337991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065338 <= b) (hhi : b < 52065339) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065338 52065339 RSData.cov b hb hlo hhi
