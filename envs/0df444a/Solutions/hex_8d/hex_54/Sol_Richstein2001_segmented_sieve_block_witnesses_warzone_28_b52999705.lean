-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999705
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:51.647912+00:00
-- url     : https://prove2.me/submissions/764b2e88-f93d-4415-961f-d31b7d6a36da

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999705. Every even n in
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
  0x32a4800f6247b3c002a023988008403024000260805aa902ab0c80ca084b619000060805a102a8c000c0800bc38128a480141615f4005408001510683b4806008000f102e8f480420800b23002800803c08004d514043880122021d40046084f2410002e8800e023d2c001e0800b8d005a80808816f9b000200801bd900a730826e08001d3717dec801408006d903670c843685ee40004417c1f8009a04da240080a3c47400180c0dcc00106f1b0c00020a6f70002459fab8002a080323501bbfc800cc09fc400060589900054040cd8001239b9e4003c09aed4004808a464002e3faec000560398a40046087ead3000048806c95b3b00002080ecbf00018480365b5940004c0806839002e388060087a449000078802a08327e5000534800c01ed1400380800281035e94802a0959181620,
  0x1fd29c008808a610b000024804e0808dc5009300803002b3e000a4080035f121298801c083722f00066080620b5e1400be020760008008006fd008ba0801e146f840004cb7b1c001a080179f0cfd18800a080148d0265a48092381bb0031e087e5e900013c8576080179501029880780800f4301623880660816853000134800a08003d742721880240803e2f030f3080480800cb3009420802a080e7e90019bc8024019e6c002006f34c00760e5ed800140800175080027701cfd1002e09806430000248006080002f080035b07e019001e080137b00c9cc80140fab04004008006a301563c801889cd54001e08d3a80032073bc400964dca68019602d8f4002664dc3000640bddc80110132ea8004e13b524002e08006fb0b39d08048080023b805d4080de06daf4006210000ad1302408018518ed004a2abb3dc0054bb9ecc0038088131d0001048016,
  0x8440cc0018031364005ad4abb004c8088e75f00002080700800ac123b680851804c7b0005a08032a70009a4802208bc0bf000048800222b1cc00520911100032077f8400162d35a0001808000491289d0801808001a31cca40801208b416900003c804e037e00000608029c3009ad4801469458c00280801a11102024801a08001c1015a1880520800e350055d480120d5480003e08000fb080015b225375008808501bf0000e480421d3790006e13eacc009a1949a0002408000fb0e2458800608001b108001cf00ea2500320467f8000c0703d00046080074b8aad948200db89fc033a06c570001207977c002078e36c0054080079f32c1ec826873e27c027003390c0024193a3400200837a9500074c800a08016f7002a1880140715100030080025900f410801e4c007c00520800a7501a4908026a6750c00220800853091a40804a,
  0x2c6d9000240800709083aa880b076ad680046087bdd300003c80180804c7300267c802608099af0011608102080060d049f3480960801d630078508004219b88005a29f45400188980d40024080006b05088c800e08000d3013be0800a064dc4002a08007f7019758801e1b0ef400360803c0d0073b080061a8ac4002601a848002ea8ad3400360800c410610b080fe08128050001248592080184902abd0802a080029305d354800c0800a3105ae64803c3c81b400080ab3740046080022d011850806801a9c00054080058f019498802a08018e5002cec801607c7e8000808016db021638807c4e14d0003c04264800e402bf5000060807ead001fec805421f48c00240272ac0024027ec40006090d80003e04f8a4004601d65800201aebc800280800161343ba88014080038b33e9c0804208035d50010cc800c0c404c00a8,
  0x47040001e08019b50547a48020082ad8b0005e48064255a14001a17a7d8000a0812e1b0026f480360a7d180032b10794000c0b9d74001852a08c000c0eef84001808024af025b7c801c0fe94c00061962f0001a081593b0001fc80240807dbf0009c480280289ec01b031f94403780521340252785b50009e035474001e036d880016ddb164001a0817a35002a088018080d53700030880b408004093507208054028f4800fa457fd4002c080b21f002a34806401cddc00440801edd006a54803008130eb0005bc803c296d1c00180800a7b041644801c02ef2c00200801da50052cc802e0802f8300e940801a1bc134000a09e24470000188012088d2fb00009c8008092a55300001480166e9ce8005c03b3e000b8080283100fd50811003359001bc080051508763884860801915000b2480ba0805957000c988064,
  0x5bb90000e01cba4003a2e08600048080006d0ecfd080840802683000d08801a0832a3100017c800a4f9200004a3b9ec4001069576c00180805245016344816208015bb01c9388326093ff7f00001c82341df3240016cae888001e0800295971c4c801e1e6900000c06f46800500805efd002c48800a08003a100978c8006080030100cf48801e080101f001d348006080132d0f0660805008007d302ccc0800a6719c4001e08136490026108012080038f01041c80ce08252cb000070802e08254350007ec80927db2700174080a5d9001528800a08004c79a1ebc802610baa8000408096a7001260801e080088305b80c80d2080425502ce808122080314b01b37c807665ca30000808002d700c440802808069f7001950806c08000ef0110888066080007126c51480cca4d9b4060e603388002ed9ef54000806684400600800ce501edcc8006083c6a70000a0812a0804e670016748066,
  0x80078d0197b48024080ae130006a480720abd18006408000830f6c008006081bb1d0000b4804a080ff71003e60802408029e30291f880640800581018ab0802a0820f6b000a44814031572401a2080681100f078800eaa6204000a109248000e03373c001e06ca3000360fee1c003008005db002d14801e7ab5e80040080568d0289088044046a6000120828e7100035c801c0800c61001c44800c1f1d3c007a094438003008026050025588078718a1800cc2f7e5000d80800fb512dea0817a08302710008548016b27280001808004ff006510801e081cc8b00020480c238db30007e0800aab8b40ec824c0800805004c3c80060801a930404b0802a08b53390000148040080067f00ed3c807e1000007080005965f9a100ea080539900ef7c804e083785b000270803e080363100e42c801008011d7004c2c80fc054dec0006080201100aa70803e06e5b402520800443003f50802e08020630460148012,
  0x2b1fe801d608013f300bb24818c088279f00005c82fa0242c000c608503bd00003480060829f690000b8801008027a70b506880180801db31236488042080094d4cded4804462228c002e089130001401dc48008208001df04dc34800608007eb02b9f8801208000e32439e4c01a0800f4f01a020804211de9c0118080037700c68480a8080040f00414c800c0801837012bc4808a08a440b000090803e0802831011ddc800a053520039208043cf01054480b40e16dc00120806c910015d08268080010f073ce0805c028d4800c61267c4002214c628003002d3480020b70d88000a080035b27f3cc808a0804e95001770804a08001150be82c810803c0bc000c464894005a0800139186aa080340844deb000048801408004bd4c27d0804608040a900180c800208a1ec900004080d60803c4f000f9c809008185b1001e848204081f9b5000abc834e528ab0001a080427d00134c80400800fa1045ec48014,
  0x13879401240800a490040748002033970002408032cf01fd4884620805395018d94808e2be9480074683d20009a0800df300984c801a08008ef003dd8806408005ab007c50800c08018350b2f988030080c019000408803809e4c8004e0800b3f002d34806c080f2db000dac8022085650002609300d5000044808208000711093808336080013d08001bb09c09d004e36d4580012080467b0004ec8002080a0db00017080100800ae5041130805408010390e9f88801e02ac0c030208053ab025ec88078080094f01304880ca8f601c00cc082f30300078c80900800b99001a1c80300376a400cc0800a99327e4c8014522e540022315558000203131c001e2cc068005a082188f0005b480220550b00018019ec0001e0800593006f84801a0af3f0003c08008e1081698800a20d2f4001aacfa30001205695c006416afc400ce0576080042080095901552c8106,
  0x800dff0b64d880d208019a30956f4801e0801537002da88024807ed00006a1d81c003c051b1c00a24ddeb80012058494003e080119b3b86188016080402500449480062f2fb00018322c8000260803ad50007f4803a0800b7b015540802004d180000a0800d790110ac80120806c2b018df8800c08008f5004c508050083750001e08000ad08000e907453d00480802fdd009aac806a082122f001590803e08006790202dc802e0800097080014b06562900a4075cd0010c25d11800fe0801ebb003964803c4f862c032e081807300013884fa02dfec001204d7b000047734d800240801ee300348080200895387000040801605081400120804a870046b0800c08001b701cab8800e05abbc004c062d9c001208011d115de00800202293c001008009556e9b8c809608000711111b0805c1027a8000a08193a5000ccc801a3663d000042b76580044af27600012,
  0x800971066fc0812008001af03a200803c0800da34ef138802001d818000c08002ab04a63080180825d81000d00802e08016f9007d1c8008085afb50000ec8064080271900375c801e13557000920d0a240004681f8400200800641006794806402145c000e6f10c0006013898000960800bcb031c9c8396032c48009608000f107675c8012285898007608001d3120654803208024f50033588018080028302063882a4027e1000e008e6f29000010808e3cad04001a416900005250ff9400420801c55008898800e03c2b4008203d218001a0801aab00219481300230ac0012080003b362400801e0801e4d00c1d4802c08024cd001e04800608017ff0fa1e0805e080403101f6a4800608072170028c880120800101082cec807427dc5400d8c2584404fe0f72a0006a0800e4b06200480a4081411f0001b48196080c1810008b88026020fcc004e080083f8770d0801c,
  0x8032cb05473081a84a1ae0008c081d84300096880340800c91756360809c01d088007208003b923430c80680eaa94000491fbb400840805ebb00222c801a080134504669080185562400094080039700835880020cae8c0006080092f08211880522231c400320800be9020c80819808069e300041081a43ca34801daca8034016e097321f00002880220849b3500015c802c58678c012408000ef00f29480680809ac7008024800a0800d1f029c10801801c080003e03cf640016029d48005a080c3e30002dc80120800005080002b300001400c08030cb02278880c60805ed90038f48020082dd49000124817e067da0008c493d48005408000df495c208004079d28001e063ce400d84ec2c4000e08121e10001f0880e033f0c001a029900000c081962d0000b880580740b8002a080152b000f9c80320413800024051f98000608007278b92948076,
  0x807673000594806008005ab0ae81c8020080051500e804802835a11400500805999000fbc80160800eb903f060807eaa4dbc00a4080073700c0d480c6117b9000c0052d9000cc0b46e8005208003a1026afc803e080003d0869c8803a5787e40020678c44002e0980280018036528000239f2b4000a2133c00030bc38e0008a6cd20c00480803ebf022f2c80c80801c9900715482080801a69004224823c1f0d84001c08001f701473c810e0807393001b9080060815c65002fdc835408012310298ec8036080089b020f7080560800c9d093ae4801c080015b52be3480140ffacc00420804945003b2080dc08006f11774f88074080238f007d00800408018df0109688032024aac004c6ce6ac003e08001fddadc80802a0843061000194804208012af000d488004080b915000f60806e08075b90009f4801e08069bb00f868803c258c7000420800035048cec802a01eb080024,
  0x81fd410000fc803c0800e21006ffc801edcbeb800300800925026d1880540800a7f007050801e080076d03b0048036087ad9d000048808487f9600002080d23500221c80a008005570d8c2480620800bcb01259880640800fbb106e90800e4c45f40030080286108628480c4030dd40006130e00004e08052e50072fc801212ffc000021313bc002e08003474a652080a20801e7107641c80848b80540038310e440034080127901629c804e080038f00bee0808634990c0058081032700021c80840802cff000aec803202a2f8019c08003d13be140802c036478001e081a6090005cc800a080023b0436c8800e136984000a0801ea10013688006283014003801e3bc00cc080033d0cbabc83a849f7ec02b84626d40022080963100045080241b2268001201c9ec0006097a7cf000018803c0800443b58660808a0662f400060800047080007f132fc100360940197000024800c,
  0x496d801c6062a5400f0081818100273c800808003f502be04801e08006b96a913082b00805281005eb084640a26680018082f363000068800c088720005e095634001408018eb00d7e4801e080043f04e68080061b5594000a0800a6105ad2080120d4de40002adaef8004008050b7007f988006080016701854c8078c93e34005c080207700119c802e788e68002a091e82500003c8072aae1d00012080fd190022d481aab54748003c08cb80000c08100b5001338800208025270512bc804e08051890005788054af976003a608025f9000dbc802008130270002bc8076086c81b000108801410cb80003604d7a4005a6dd6600078080041b04e230805857e040006e0801b250da6248030080396b0021c480460a7028003608002d70229ec806201bf08034808005db8b634880e4080a1110007f0807c293f28001e0865ed300015c80420c9a380036,
  0x82a91f000abc807208026c3000fd8801a01c79c00401cdfc4007437848400f408017d5053844814c7cc6b400ba220d0800280800065080025903bf8900260800373080037700613d009008019ab00581c80a6081c38d00009081581ccee0001208002b31dd74c81d40857e400a0021abc019e20e4e8003c080037700e5e0809204093c001017d0b400180807baf00024c802a1ff42800bc09128470000208088080130d0dea5080180800acf00f360801a08fb34002e080d211007cb080eab4c7a400b0028a1400b20800011080010fb9dac900ea91458c004e081188d000618802608005e707c294808208005938d8568805a0802a5f00633c80fe0811e8000c087db250000b080401b53d00038080065b2dcf4080a8c36970002a7171e4000601f6300082081a55b000b7c8030a665b4000c03ef1c0014ad983c003a08022b700082880140857f1f0001708084,
  0x5a2fe8001808014bd00157880420800b8d1a0ba480620801d7d01273080581e3480008a02a7d400420829a290001f8802c0b13d0000a366c2400a2081b5c500070880cc08000136902a08150080004f0fff0081cabeecd400700840ceb000564802618e440003406e98800442591900018070660000a0331d4007e080b71d000c9080600800959002f708026080065b0845d4800ca7ad0c003c080274d04454c803a0801da500360082a6080112d00549c817c080062b248efc810c02f06400680802501002f0c806a08000ad080045d02ca0100421835340068080b4650007b4803608080d70016c0803c08385730001a88024100007f67468080c40800a6704d5c88014c1ab9002da1d72f400300800c0b0e2e2480b60800277008b30804c08040a30064c8805c04b1000142080089f08eadc8140080199700157481c0085b2cd0000cc808c0800fb301d50c800a08044fb000390802a0800167080029502af3d0018,
  0x80890b000900800208096a700017c8004080019102b11c804208000710278d0808408000e5432dc880ba08018c70015b48018087d68f000024806e083e61d000388803408004090a6c8080180800aab5cee308018840ea0009208014e700241480100804bcb000edc805a08096a1009e88803c080236b09fff08042087318f00003c803608080f5002340800608044bf00092480080802f7504042480be023b38008c0802867018bb080a201cebc00820802bcd05fb688176080127d01558486f0080ca55000424805a0885b80018080020900a86880040800397751710803c082914d000d08800c7b4f8000020a1cbc00660e5370002e0800cb36a0eb4802a024c000012b1dbcc002a08005ab03e2c8801acdf27c007c07529400201d1644001c080169704c974800208036230405a080043d7718009c4ef42000060804ce1001734809801caec01903f07ec01700812b870017848004080c2d5005724805a,
  0xc873e8001e080148d35c69c807c08000fb026544801e2121480168bdd4280182080cf19008fe481f608006a112a36881220802351006f0480220800059095fa0800e74c7bc0036029f38007820013800100801f01199758807e080b65f00453c807e0801bd1025530808c022628001208116410003c480240ad5c40040057f9c012208014cb0bc4c88240080097798a5d880062cb1cc006455dcdc00300800bfb02748c80780803a7900069c8060096c1f900000c8006080155f35fa4880023fae4c00160872abb00004880b00205a80018032858064e578cec000a6af1e8000c059d300012080646700bae4801e08003ad0491d08018080014b08001eb062b81001242471c0020080a4ad006f148016039c300042080016107fddc8014080e4550021d480220800061319800805a08004fd19245c801e053f10001208020fb006ce480b608022e5002480801208008bd02585c802e,
  0x80026900bf0482c62d5c08003a0800abd39dbe4800e2324f8003c0801afb01a5a080460863dbd00002480380805b2b0038748022080035b01986080140c7d48000a0806cc700087c8032080152b3125c0807806a030001c69d548010e0800241489d74812e0810d21000920800c2e5f280010080009708001851132f90008c446f8004208002f90076c4802408b664004e080187f0010f0805e88c3ec00c008065ad0003e4816208008c30091b080900319b00002091326300004c804c080061700a4c480020800ddb0e8f1080640802203007ed880560719fc02f40800b0305e8a480a808006d31a6f54800608009f5136fa88082080002f08850c813a0832cc300010080580829ec10002d0802c04ec98013c08000a72afa80811073a4200198080e39f00023080ac1437a8006008002d737cf988002080017b35b6b4807608004073cf1f8801e3fc23400060800871004320806e0801b47006604800a087cf0002c,
  0x808803000a4c8028149dcc007e2064a8003208000c75c6764808e080d42f0001c880b0080430f001588800c11aad0000c080043f03c65880163c615c000608000171cf20080320800b93010cfc801208c0a801b40bbb9000420808d0d00c864800c03c57c0048080cb990045cc8008080044f02a37480a608002a100e6b8803e0803001010054804825a0cc007e0814ccf001d8080700806ebd0005a080aa552ea40126049f00007e0dbe0c01c66d081802302bcaa80004080affd000270803208340ed0000ec8084080004708000e303ec75001608011a5015d68802408008cb04deb080200294500040080097183ceb0805008027170647f08126932e2400040800ce3007c2c80da197f0801d808000ef00f7688044080189b000d7080120800c0b0019048016080043f1575c08008080032900a1508028080415900be20800c083c437000348800c080025100bc108006092bf8700000c8042080b6a50002a084b6,
  0x802a9d0a0f8c80200d097c001c503b74019401c2bc0082052f380014034e10001e042c7400404336440018d66c74004e4ce07800d416b6a0014802eef001ca080c1cd0018d480d2080179b006698800a080592100672c8084080101f00f29480da0801feb00356880c008024d7001a68800cb51470007003a3b0004e080001f272634802420ff3400600aea2c00060800ef901f0e08020080074f72b2608060180020002a08004a32dc904801617f5e00012080016701827c802c0804c3303ccec801e08000b5062498800a08005ab235a3480a806765c002a0800a99001530802c028dc8002808000ad04d4788086137bc4028c28f9a4010208070cf0074a0800608019451dcfac86147512f4001e99f970001c0f271800060269ac00500805f990002ec8010089bce100006c80440807019008d5c802e080024b053478801a,
  0x8000a3415cbc800c0fac5c004e08004e13273f0800c080067975b4188014033c50007e080014b00aedc8010023f1c003808000b51bea2c80f0080033d01976c801c080006d1933ec80600816f7f0001bc817c5629fc006066d564011a080029303f1c082bc1f444800560bcf773000004807c080004f08000e323778d027684598800200225e8002808c2d5b000018809c0800083058c50801e08f099500003c80120804223000db080060844d9b00033c80501498ac00062fd898002808001cd13e408802608089b300568c801008051d30106d480186f87b4008608009d9069ce0801008009a30048c0801a080065522c0c480be3a63b0004a12bb24007208df3801560920e4006408029a709708c80380513c4038408067df00aa8c804e15bc50009001f5d003f41da0a8004e05100c001e080232f029eb0800690be5c000e0b20b800345c71200042,
  0x801337016b0c80540805f77022fbc80540800dbd004d7c80020800aa90481e8805a10cdcc00900c91b09000004802408007ed14639c804e2d4ed0004008002ef2b8690804e080028d5247fc804a080008308002a102dac100226f99e4003c0977dc008c08d7e0300001c80060800233080026901fbe1000408010b1013368801823fc2800120bf16c004e7017480024080056514e6208006080032b17ecec80aa0c3140000a0804333000384801e7a0df000720800a3d70cb8480ec0815a4b001cac80fa08007f70254408026080010d04201c801e6c3f080010083221b0005b880120416dc008a080083f14622081d03a47400448080332b07b39080720806e3300309c80aa2ade0800048148f000e65dac5400842533ac006c2cbe640016166908001474aa900040030c3000301bf870004e0807c4900021c802a90f4e000320403240012080127121b0d8800a,
  0x800ed501ebf8800a08000a302652c804e08008db0029e8807a080006502512480360816a5f0003f8800611b634004608002650e9820803059094000080d8310002a080357b00729480420801bc50181a8805a0806845001a6c808808012b30068f481b208001010206f08246074aa402b0080716300267c800e08072e300024880a2080838f006b3c8006087086b000028807003d968001203c0b4023c0800a1f0696ac800c0a339c006a082475d0002d080a402a3e8005803a7b8000c04c5600008064970002e2715cc000c08009e30cd62c801e080003d096d208018080bd950017d0803828b4000058080050900bdf0810889dfc0007e0801c81009a8c800608018d7007ba8806247d3ac000cb61fec001c080026b03b4cc80321420c000240800abd0027c88066080457f008354804808007f7003b84802a05e438001c7eec70041042ad5003ea245ecc0010,
  0x80ada10001e8802e394b84006c1793940008171cf400480802417053b0c811404b00400b406dedc000402ee9c0078080de9700081c84a40801a6900998481ec0238ec00200805d5b0053ec805818c834004e080008b0654f08096083323f0000b4800e052778001013f12800f203556c000c08b0f4d00001c804608000b5080010d5138a100367b3bdc001e55dbc8000c08035d50005a0800208002cf06128c80300803c5b02501c801875179c014421139c004608001377914488086080a0df00025c801242e5280048082e349000098805a055004001275a120002a0801993054bec800a09082bf000018800608054370036848018c2f94c00443efa94005804c83c04ce08000f117d4088330080f7730038588036080056505352c800c080038f13d544803208033b9000be0802a1f9bd4004e080032b0800449014a51000a081dacb0000b4803208007610081388018,
  0x81a9150000a4803a7f5dc8001808098150031f8801e1e9d14000e0820b4f0004a080547cc138004806adf8005408011150018808018228550004208ffec0036656660004c043ed801fa226d7400900800025d2ce3c800a08019c70008a0803208ed2b100002c80467632900006080166d0795fc8068041624006403458400240800ce300b6c4800608011a71a2188803c221dc0000e080543500ad148024080055d1886fc801c094ac8900000c807e05161800303b7d0800143176e0009c08102f50012c880f601fc3c034c0a3f2c0158080093500a31c83780e06b4010801d084002e32755800360801a170025ec80180800295052eb480240800d3d00390c804e935b380048287e98001208d70f30000248014659314002408013810043248042080cd81000df0801202575c0058496254005a08010910029b88008,
  0x8005cb21411c809c08001910c672c801a096f08024a08316c00de08278770000a8838c081c6d50014f081fc0800239080047f00898900c802f94800881e532800329a139c00be060a0800360dc284000e080bc030001d0804e080353300044c801c4c1afc000e0806fcd000ce0801610b0cc0006366bb8003e0917cbb00002c8058b6790c00b40800ae55716ec8054080b755002ff4800808005d1008024802401d2fc008807e21c006e0802159010aa884c008002ab165288801408004a322f9c0823208002579a728c808a0800b57007e1880020800e8700be5480b2080772d002b2080200810e8f0002608030032b40004008024b5058140808c2a73e80012081949f00010c802aa42a3000120839e930001dc807008292090000fc805417301c000e57d0b800520234e40072030120000ed2c5a4000c080ad3f00407c806a08003290053e8803c080028d6b8e608002,
  0x81965500169881920802ddf01f50c80c23466c000d6661a9400200801ac9000ca480226780f0000208008ef00c79c800c080b6e1008af4801e01c1f80096083ca250002cc802a0f2f9800040e83b00020070c10000c1fddb800520801e71000d74801e087498002408008831e78f0804e05822400320804973027df08010083a1ff0001508198142aa000260cacc403cc080bd41000a9482b807b61c0034080b80f001a7c80c60800b8904b108803e70a83c003a08a1989000018801a08241e10001fc80280801d390119ac804a0802e79007db0800a0805e49011994802a0cd398000c5aff90000c4f051800c61976dc001e99d9b0006e02677400fc080033717b58c8010034c7400a410211c002208000e5078f90802a532d34001e02bf20008c100001d63b488800c9c56b0000a0803941004dc4802a0394c80012,
  0x62700001808016b5000d5080680800e7500ec0080180826b7f0001d0802e0800d7903ab84800e0803fad009f6880340516f00072080017530f024802c090234700002c8070080004f0800241063e65001a0800065080017f5988a10034081df770003a8801208007b53c288c80aa5fd34000467b1704006c78735c002c080028d054a6480101cedec0024080fae70000e48032080038b010c18804c08022ed0009608026d5ace4000608152b7000bd88024b0630004c80802eb1003af080ee080995300291c80bc08026ad0bf0cc80fa0800eb1665e68800872b88800161b966c001e080008904cd10803201f8c4002a080b6b1000508804218b50400420800577337450800432f088001e082b90700009c802c08ed9c00ac08790c00422ddf98011a08004c701074c83e6080079d0478d88036080380b008ccc804c0802bfd094a3480da1f444000c0080016f0800175080841001c080014b014f58801e080035b077ea48072,
  0x24bfc002e1180e0001a0800a93025d3c808423dd24009609200d3000038817210fd040008188b0c0028a3afac002a055560008a0800923003714804a08032f9001df8801008a0b0b000078800808007cf0034788352082af9500006c80900800f4d004c14807408007cd0089b480700822bef0001a4802a080042d0187c880980801c33008428800608008415c1a3481680800acf00b3ec80040ec15401f408001e72e9bd480060800fd300da20801808055270029f0801082ee700030082b3eb000090802a0dbf9c011a0b5b48001ac7551400043b8a64006e811cf0001c0224e800ae0809bcf00801c8014080624b01e034804671935800380f00c800660a46cc0046031e00008a02628c000801c5440036080013900cd1080b41374f8002e24fa5c0842022148000608006b9283cac800c608024001834045c006a,
  0x35c4c02e40803feb005a2c80f05550ac000606a0000022ca8b1c001808001f701070480c8bbbe9c00241139a40004081d873000e1c80061972e000cc08008f50085388042080c0d30083c4800e3443c8001208001a504789c80340801f9d003294804e7e4140007208004551a9d5480265f5090001621737402e80803ba700c66c811c03f6d40096177a1004f80827dab0002c0800a0486b40032054658000a080c30700132c80387f51ac0076035b98000201c8f4000a12c3c00026080015d0267a480ac080098502ccf4806e046dc0001626739c00d208008bf07c7708008081342d000460801808043a50008308094080028301960880b002da5801d20595440024081121300030c8102a90ff8001e08007bb00225c8002080108701c31880040876d17000030807208002330ace8480860803095001e8082a408037f3053f88815e,
  0x800e9505194880d2080015b0a362c8054080089f05ad4480d208000ef00ee3880e6065264016802d8e401f872227c001608004070423c08086110ec4000608001eb00bed88024082b9d30000a0800a080465d01e0b4801808020c503fe4c813404163c03120800649008090808208011d7006c3c806008006070fb724801445014c00040800e7d009d8c8018081a0b900009c8012082cbcf000bb880082af8d80006185f440030507674001008011ef080c04802401a4e400b403680400c608003ad01f2f080121e58d4002a08000e3080022d0141a9000c08001f30a0f2080308b6f80006e237ed400700801381078354818609266ef000018806e0800859002c14805ada46f8002e31b3fc0192082847b000a38800804f178001e0806887006f2c81ec08035990053bc811e050e98001405b12000400ed360003c08012730040f880061d4c5400900801645009b4c8024,
  0x108d08005a0800d0f044c64804a08071630009d0806408011830105a8802c3df2b0004008008ef0026108006080111500141c802a080025100d4d0806c08044090003d8805c1acd40004028e0c0001a080060d033374803c08002770f78148016080009d058b7880120824de50000b4802627c938001e080c5db00248c805e0800a81022080813452550800760d4dfc01be0800c0722b2f084d291acc401b008022e10354e48008196ed400060801f850008f08040080e2d3000450805c08003f10e6ac8809a081dd2300053480147a8d8c000a341cb800144ee5c0002e24d1dc001e080ef8005c080020b0b95308012080045d14161c808208007512496188044080050b286fc0802809396bb0000308042204a5c0044080e5a300079c802e080207703b058804a0801f4900457c800c0802ba304b3148036080004f0422508054080e68d0010d880120800c5b039b5c801863769c000a251fa0003c,
  0x12f24c003808002870073c480180819501000db4806c13ec8c0022080163d0bb3688014248660002e080019108001d3045d45002a080006b0c9e10801272d74c00bc0803af30068b4809c08076f1000824803a0800407005358806c0800335a0929080120800dfd00338480420800b47002898805a0cb664001a550a00000a01bc2400122a2bf80048027c18002608077cf01580c80a6080011903ca208510080660100078082a209929c00183cdc6c000a08242bd0006788038dc4b58002408004ff05f3c0801608054d100e01c801a62f1e0000408005273d6ea880f008001cf013d28801a08004699e248c800c0850ac100008c800a10000431dff888002053f8c007008005cf10800c8086973708000688474c0348080030514a8e4804c0801b7301da9c80543b2b54001a11028800040800c5b1f4130800e073b94005e0801eef02e668833e3ec7340244dc3a4c004e,
  0x2d52c003402c664002aca0f98003c080004708002dd1a0d01004e08008ef62523c8102080161300f2a081d60802f45003914800609ee6ed000008805a4efa9c00220801459005070801a0c6434018a437f580074814180008208a312d000024856c080f911001eac8010080037300ed3c803e0825eb5000a28801208006410057ac802a08002a5014f5080b8033d200006771fb4000c09914c500002480120a1a1800089c357800280f736800721225440282049230001209ab84001a08089270079d8805e5fd12c00120a3728003603120c00320805e690007e8805a07953400220802ea5004f50801e0801181001f74804a06b2400078b4227006040800d8d0079388084080164f07c8c080500907a0d000020800408b2033000048800e072314007e0800c0b06250080043997f80014080042500b6b08024022e08001807cd78000a,
  0x8544af00006c800e08000ad66c3e081fe080448f0238c481b00820f690000f480a819de34000a08001e7009120802675c934000a08025f7013ec080da06391c004c0a5d7400f0038de40050080275f0022348240080033b0266ec80ae01e598009a08001f30229ec8048080045d017c64800c191574001e0801139001980809608001f70800377008d3d000c08724b7000054802c0810a7500010c80163a3ba800180bf11801080800d1300ae1880924d2324000a08000a312d74080600800161023280804eadcfc40084080187d13fbb4825a06db980048080229d0e5e8880e408318410005308142051204002c080862f00020c80be0fcd98008c6a6d60016812b35000720802813073db480a20815d1b000718802e080333500099c80fc51c57c00420800ef902b47080480800a3113b00080260e8e8c013c04413c020604a4d0004c0d73b800022f18cc0030,
  0x8031a9000d70827003805001a40808ddf000238800408001253c93c08042080675b01a31c807ed72bc00036413a6c01440c17c4034a080142f07b638804824f3c8000a0821e59000edc8020973f54000409570a900000c803cc66f8400500802dd30560fc800c0800e5902fb848064039e7c0026412dd80010080061f0f38e88018c80538002c08ad60002422b21800e8021f48000808034ff018c58803c0806295001b4080360a80c4001c08010510eed04802a02215801dc0b7c70009a08000bf080032b01d19d0276027210027608067310094a481380802f51000f248006080170f029dd8801408038ff003f2080944bdd28002c197b6000840825129000f38807808050770205188024133c6000360b8fb4000a0fc7e000ec9e5fe8004008001f301a5c880620801475004a54802a080bf39000610803608017b900306480168aa908004e,
  0x80016f035d68806603e11400462f0400007a8f99d400be0802c690107d081b2403cdc04f0080052f345174809208034af0346a8802201e324008a756ed0000c080886700df6880620f21d4004e04eec8002e0803341005a24801424e78c007c08000df051654800608001390fb85080ba78c42c005c215bdc00a2089a2000241579a800587bd788000e3eb9c4006a080ae6700265880181097e8010a03b7ac00f4082952100096c80960800b65487da081a601e6ac029a080393d000aa08028080098f0024908048081556b000240804e0800047108bdc8068080055105b6dc80cc0444f401622eaf08001208164f5001324805a49eee00046080017b0b7d2c80187dcf4c004e080031d01b7f880060800de5003dbc80660258f000201da190002e0804f810002f480020531b0004008009850043508096145734001a,
  0x802b8d0014c8800408fb2000080817275000170806aa9607402ac0804325000414821e14d24802161956bc000a61cb18000c08000e9472e30802a085adc0062080c64f001e28801e8dbcec00e43a0ec4007c08040610006e4807a7ad4180004080009d1bcf008006081794b0010d4802408002bd05c634802607c66000189f39b000302260f00052080055701137c802408079b1009804804208019930325e08068080076d3851f08004203f580032080068302a80c810208003710fef60811209366c012c08033eb0011c480ba08d81004a4080b6590008b881c408dc20008e094fcb9000024800203f2c0000a080079d443ab4806eb04970001c0800779dd28a88014082990002e29310c0006078a68006e080099b006094805a041b4800360807ba1017ddc800c0880d850001548066080074f0d2bd8802841e098001a0805bf3004b1c8066,
  0x5c9a4003c130114008208000e50612d881620eb2b4011408113ab000b0485cc08117a9000314804c08351eb00021c802a08033fd00373880b001b8680040080227f09ec58801e0804fb7023cdc80024c5cf8000606188c001c40488c00749514fc001e080d06f0034c080244e7ca8001e08007bb00e95c803a080035b0ecb388090080157d001b18800608d9cc004a080210d0057b88058890058005c08da473000020819c080300d0331c882a208030b907072c829808a2a79000024803825015400ae22a158000a0800a75190e84803808025cf0040dc80045b3b8400260680b000481416400246080599f021524801c08040df003dd4801208018fd00fca8802c0804b4900058080100800295172e6080d2067f5c00b40825d93000474800803d754002e08005292b9a288042054204002a080079f00513080140813ba9001e5880a80800f6700147880dc0c62a0017c,
  0x801675005de880220aa483b00000c80060800335043698809e0b29ac002e02f1f005b8080dd0f00042080960800b89015594801a08002956ad200802408038dd0400888084096e6610000108060028430001889bb40000c0801a030027b88010024d38000806e278000608075770044ec804275e6f8004605e7f4000c08043b50012b4801a6174d0005aaac2dc00240809517007084801201a5f0000a80607c00da08542170000c880700815af30005888174080175d0c16e0822e6ecfdc00200260cc01ae06af38005672275c001806f46c00120800829028c18806008007790119c88108188b8802620674f40056041138001608009fd43bf0c800e080051582b6a0801c080d69d0005e8800c08005f3006ab080360800871315414803e089d309000028808e0800115080033704ca6500260800d1f00a64080d008011e7039660803837ec100006080139f0071d48078,
  0x228b4005a08003590d173080180800b57002340804209a7dc00360f879000622790ac008a080250101a938806a03509402c437fcd400e410c944001801c524058a080467f012970800c8acb48004e0b8d740006027710000c01d0d800040ec07000540f87a8000208001bb05ce7c800a0402900078080d73f000f00801412d01800b208009890058148014019e8c00060800ffb14504080c60802db303b6fc801208007c98f9cb08036080013d01bc648010080686b0092f4804807730401a40936ccd00000c846a075b38000a3c1e9c002008074b7002a8c8010080024b019794802a0800ec33b80b080021134ac00281f7a3c00180801d2105e89c806e0690d000660801e2b094ebc807208002b3132280804e327854001208002771309c0803618313c00121aad70003a081ac1d00102c812003a08c01e2,
  0xceb5ac00180802419076844801208000ad08000c50992f1000a0807e41002ae4805c081855f000ed480a008079f30002ac8006043d8800320feadc006408032c9052ca4801a0803daf007b5880065804bc0084082093f0001c480580800f0d035a0c806e08004a9007558808208002b300b8ec80080801a050036ac80100800de703cd2c801e080b4430001f8800e0246dc004816f95400180819a0b0001ac801c41ecbc004e0ab798003e0801e0b02ba44804e0dfde00172080be8d003714827e080067f003d008114080234502b88881e60809c7f0077ec80cc0825e410001c4811408005770609dc80de1f60f0001208bfa89000014806c0800af3212f0c800608008c3475fe88024080160f006040801c248d78006626bb3c00a208050470049088012080042d006d74806c0bb344002a0800755036678803c02fdf000080800595067360805e0358440008080077902e504801208058c70043f0800a46dd0c003c,
  0x9c9998001c0807a9b00dc50800e0ad8fc0018084bae50000c48082080eccf0018c081e678444c033e097268001c080079d005040802a0800d010322d4802c0800827012ae480240800fa307613c805808075a1008e8c801a084630300036880040f08a0003229b93c002a2adf58001c080038f03c9f080126af55400140434540030be4af400100b9c04003209050d90000408012080b25b001564805208002b3005358804a9e77dc002a080232f0a0af0800a08003050256d4805407c8b4002c08049ab00692c8078537ea4001e0934c93000010801e125bf4006006302c003a08007c301db20803803ff50042408006a10097f8802029a9280436080002b080013d14f7cd003808001eb6714948010080f97100021c802a1d0208001a08007734d683c80182670a400304e884c00126cbd70000c08003b30cb638801e021d7c004608001c18a65108026,
  0x83189b0000e8803408002693ec5b0804e08078950001ec8006117048001414b2a0004214201c00a008026cb002634809002dbdc010acab81803f008039830050d880660800bf500350c80700808f9f0075cc801e0de660002a309d440018b97a1400f646b3f0001a0a8dcc005a1093e800d60801e3d00078c802c0807087013c9481620813283003c80819008001df080031d00d4a10012080074f02252480c2025df800041075b0005c08001a508001c105bf19002a036a0400602626fc007c0d143c00840847a5b00006c80540800b6f059c4c857208002a1019238803a080017b1c11b4803c0800c110c2a9c800c0800191146f4c800203d1b000401b71100032080268f001834806ab2dd18000e0cff5c001e080010f0613c0800c32435800ae054b7402680804729048d8c82100802aeb000ccc80140806ef30006dc802208012790086708006b37aec000e,
  0x1a6f4042c080018d011184804e02cb20019e08015910ee17c828208002bd2b5ea08018030a50004a055fcc008a080254f0667d88018cd676800122180bc004208fd1000360800fd90fe924800ad446f00008080134f2b5b6080ea08268cd0002b480b2100004f1a365880240803cb50007e08002021034000c08008713d892c80520803497032ca0801e19b68400266865b8003a0800eb1006144800208054350077e0804808255190000d0806401e0180062121e8c01c8cc3e14017e08000fb03a9f88002080e0530005d4804c080a4c5000b4c83b0080307103fd4c82100a178fd000014801e080008303926080460832ee10001a4800e0800b6f00669880dc0f6b400012152d9c001e0801da718d4a080203e0ba0003c0709e800be371ba400e6080023b0592a0808808028ed009330803008007b553c310801e0800d0f003d5c81a01072e4007808067370013f48036,
  0x80169f03e5bc8030080e8190063cc802a08070bb004218800205782c00280800fbb00d9148002920870002e080184d0503348018080ddc500017480544c1394001a080f25f000c28809408006d90035a080082307d0000a0ee1c4000807516c0088080134928e5348024100000bb2695c80360800a1f00e9588006069f3c019808086a50078e480a408a17490000ec833c08002650220c48252133a68000a23673c00120800f0d10ff5080d435cbe8002e023424000c080b3e300024c8042080a5df001cb0808c08007d3763ee8808208002cf0d0bfc801a94396000be080022d03c9e480ba08119750000f0800e080010f080037304144500220864577000090807889c520001408146a10007e8801e081d93f001b648034503e4400620800e3b00937080100800617022f50804a10cf1c00040898b4b00006c8092c0b690007c08000256922c8801e0800ddb18bcf4801e08002a1010c8080420800bfb39540c8054,
  0x800107019cc08036080a3790007b480280800355080049d0095f50048080137b12f96c800c2000007825fe4c03065ca84000c080030502724c807e08008f5008268803609f4ec00028dcc58001006cc78000c7869c0001e08000a702418c80de242a18019401d6e003365c1bec001c6c24fc00020800a13c489988046080001d444f6c8036253f80007208030d702ee6c800e0819f5b00038080c063580000582f5110001e081054900011480a8080061108e47c803c081b76100021c80260800b5d021d00800a1f8e6401e20805917003ef880ea0809feb008164801c0d316400ba4b1f3800022ba58400284f84a4000e080a057000778807607305c005a0373680032081b005000544808e04d598011cdc28200072080be27009a84803a08000b5016f0881100f3e98015005348801ecbe195000b20802be700126c802a0800223007f08801e,
  0x8000950800223025099002017b918007e04dc9c00761c28a0012806b6500288080c0f100124084080806631000e9080280805a0d0053a0801208074b100044480121887d80078080051701d9e8801208001f70401948050082e3b100014c80a611d7980042080550d00030c801808030df000714802656fe88002408006a100b710816c0800bc302a8588042252354000208000d303df9080700849783000090804e0be17c00200a2034003a080003d447b408050080eac700046080582cfeb0002c3c393800460800067080007f02c37d007a0806f7d01e778802e1ba29c000e02bfa0001c083baaf0006488014161b4000160996ae7000024805408000b5021ccc80c217f0c80076c2775c001e083c4310003c080120805c0f00ddac800c080007105256c805a2ece3000f20922bff00003481ce2887900030067e70021c01fb8800e4080240b000af0800c02387803cc,
  0x13b598001c036c60005c065cd8004c0801471001590800cc6f6a80026ced68c0004080159b000edc800808006d9012a9c800a2c61c0000c021858000605364c003e08004a9120320804e0805527030a0c8016094fb1f0000188006961d64001e313fb0007e1fe27c00120fd0b00024096b880006081228900105c806c0828bc100023480060800da3046278801e01f9ec0078086341f00024c80421a9cb80072080937300186c80060800fe900ded880800851875000178800a01cb54009c086d9c00380916dc03940800be10087b4836e3f39e80022080e4530011348008039724001c0b367c002a2de26800440822b2b0000b080f61682d40082080045d0286808038080009d08007bb0237d1000402a228001a083934d00044c8036049ac80046080229d0d284c800e08799b7000040802e081babd000aec80366b2ae80018,
  0x6c950005ed8b6dc00ba08005a71de1408038142070001008004d509b55080020806901001034801e10cc7000460a50bdd00000c80440800dd3001bbc802a080010f019c48801c507f300008081351d000ec081ce59630c00b8082f21b00005482ac01f104055450f6d400520811c3f001fb08008080033b00a5808046080006503387c805acd3740001a0804a41035a7c800409e634300000c801a08023a70089b08052081056b0001a4803634794000320800b5d099344801c3fe8bc0008080220f002e7c801c1fc3ec002c097b6400660806343001d9880dc0800133057600800e080351d00061c8028082fb190000548014081c46f0001e48006396da0002408003cb03bee880180800047080004f6bf5d9037e0800755001f9c861e08001e7014fb0801e029a3400060c9ec8002814d048000e05570c004608082090005d0805a0806c7d00267c80141ff60c00040345fc001a,
  0x1886b80050304e5800280803c6b0005e8800c20e2c0002c082a3fd00065880760ff2040008083dafb000604803608005cb458b00800402bba8000e087b09b000034805208000671fc788800e0807bd300021480c0080121f021b24801c8a2de4002089911c001cbe380c000e08000b5080025902b0310034053418007408004b10057808030080a1350005e080360805c39016de4802405a7fc009a080014b0ca6c880140827101000110802833aec00002618c7c007808013af000f5c80540a1c44002408039bf00167c8432085352d000128800a085e98700009c8516051108000e080102107c34c8022080149919c1b8802474dcf0001e2860ec000e08021f506e04880101b4ea8001a080003d11920c802238c820006e0800dc96860bc804e08a866b000088801016ef78000608012412917a4800608001bb495570801408000970d937880224275cc001887f9840032,
  0x80039704ea988054080080500f090802c0484e8004808000e90aba18803c08000c708002090ad751007882e6a0003008001f7423400800a3f67bc0068080595d0101fc81360805c290011108198080017f039a8084a46f1a880264100d10002008004bd011950804208283e50005bc80180964e0300002c8060da3c9c00400812ac1002f04801a080006109f54880160378fc0050080ec0b003a84800c2b9534001208fc00000c638c98002a0a808c00060804273003688801c2c80b0008c081aff500216880040810a6f00021080560806f6100d76c803c5170e40066080026bce374080660804087008fbc803008030fd00c364803a0802b3f05fe20808402cbc8003208072710094ac8028080048100af14806c05c34c002c08db74000c08273ef000664804c080094d08514c8072080587b01152080680daef000f60801a51159a8482740803df3001dac800808055e7000e74863a0da1780018,
  0xacad0000e08001cd080052900c995007602a618000608bff9900009c800c08000953a8f54805c08002a108004430058c5004e080a0fd0004108172080134f0c123c805067e65c00eadb7c8800f4080031d009e10808c08020e7003238805e0809faf006b0482ae0850a47000080818c080a26b001c78802e0803a5b035304806c1321a40048080e447000f3c802c0800b930ea7348054bda9f4000a0800989006870801847b7a0001202531400a2021ca8001e3fd9ec00f68e87b0006822b70000b4080472f0235a8803c0801e01122c608070080003b0e4b4080260583ac00a208001bb57eff084605e3dd000560806f2f00a2bc800c080f223000a04811e08011d7015c30800639a1c400120808fab00324080a201e204000608095170044708104081a5c30001188018024818005408006f10118908034091fc8006e2c6dd400360486e0001e3ecedc004008045a300075c8066,
  0xc57c9c029a357ff0000208011a511d724800c080105100890c80040606fc0042bc58a8000e08011c300293c80d8080222b0807bc804c081320500065480369b9bf8002402a030002608004fd1ddebc802e04cc68001a88c17401c20721f0021602c1c403d208000c108d700802808000a309483080320802d61000f94801c55116c003065525401440800eed0932ac803808009f551d7ec80100804f1900e5bc803c08004d5007b2480143fb764009a080110b30ed188024a10580001402a898004008076b500a998801402f2900010200550003008009e300669080082f9ea000960a4eac00283fc3fc0068444c7c06b2039150001805a240005a19320c002a080032b03d008802c1246a0002a3fe24c00fc08001b73104ec80dc7f8d140048080020b018a8c80620805bf1003e688060080008908000e30c59c900ac,
  0x80009d080032b0e7c09002e080011908001b102496d005008010791537ac808208322f70002e8813e0806b95010e0c800608a0c8d000030806081bf10002c024488000c094de0000a080084100b96480840a11cc00080814e9d001784801e08001b1064898801c170c40002a028d34004a0805c0f00299880f4ba6e100524080d7fb0002388252081afa50005d480600806871002be48042080183b0010408022087592900015c805608005bf005690804e19e2ec0052044f70006e0a41640004154b24009608007d3422100802c08011f502e8e880400809da500337880080804f09008228800a04bb7c000208000b32a9800804808309a900007080580801421001d40801e08011a74a5d4c801208415510001e080202a9e600034aa4b88004a6970c400c40852991000054804208004630036d8804808032a70567788032087fa402e00bd05402669ef7f800280800209080026501a6b900960c459c00fc,
  0x80112d001fa4800e0800b7b07199080820800a310160d4807e0806c65013830803e0801b9d00456480d26674b00010035c10007e080d32100045c8032c8f7b0001e133174001e087145b0000688010080023307dc5880302723b8007a06f3ec004608024fb040038802a05534400142991d4024601f5b0058c0276d8001a08002a50095ec800a04ab50000e09ce84001c05016c001a03f1e800366ba5d4002a0801b80088080028d035c28802c08061f10003808022080094daf36bc80cc0800047224eec806c08016930035ac809e03a99000dc0806e290002e8801818388800382a20780034080247f044430807a081458d0029248124d4915400f806b2f404f63ea25800aa0801f9d004ad4800c080315d000644806412a62c006e038bd8003c080023b080025904cb710018085ae410001008040094380005a01aebc001a,
  0x8008ad00e4ec80a009b317b00000c800608002930be980811c08027ef013d3880c4080629f011c40801e080293f0301a4808602a1b800ac077e20003214272401440800fa7008b0c81180802e030a9c5c80740804739002f448058078d140032b0ee28001e084b6bb00034c80b80809b9f0009cc8062736ec8002808393350001688002080232700fcac8028037ac4007808b03e3000024833c0aef2402d009d1ac00ea024ca8002c08005c908007cd0040410010137be000180800107039ab0804a080cb530009d4806a0847f7d00040880360801ecb00159c800201c1a80004080153d0039f0802024b170002a0f1bdc0094ba89ac004a9925c0001e080373f0016f4805a1b6a30003c126928001e0a195c002464526c00485fa8bc0250081d827000c3c823023929400a80c5a775000004804c086a03d0000cc83f6118ef0000808009ad9624e0800a,
  0x8015cd0bd31880d40266b00298080085f002b8080746a5338005ea7d3cc008a08003710294a8804208015b50058ec801808003cb29c58c81381b2604016208077c500c720800e08052130003ec809c2a49340006081fe1300128080c40dedc8005c08004431b7e40802a06929c001219e00800c608059db02f7ec80220800e5d003888805009358ab00003880463cfc84008a04e468034e0813ceb00057c802c08c50c000c162bbc001c17fd9c00429276300068080b993005360800601af3c002a08004d5800d4080360813bc100122c8076080436900064881320804e1d000444822201ddc0027c080011911cad8800e246794000a0e6058001add5bbc0048080d4c5000394802e0816237000108801a01b754007e1939a8001c0800335013d108032344fb4001e08a42f30000708006518684007e0809991005f78801203e584003c,
  0x800d3d1b61388050054f380126080ba2b00085480120e95b8001208003e50800449007d3d005a0800025258a00802808016f901a4f080021359640058080e1cb000a148030b34ef400b0027cec00223d255800b43cb2b00108030d80009c1d0028042808009430048688160080e6bd006c188018369948001a0560d4002e08000a37378c880020800869cfed648042a13110000c2101d8003a04da5400025c9c20005e08003050334d4805a0800a3d04d4f080260801849001a3c808e152bf800aa0a7bc4004203cb90000c0814077000bf880a834f8280046080082306507c803e080007f5a95c08096080016708001e7009f2d012c08055d9013594808808002810800301020cad003e08059ff025f3080160801b7301023c801256e32000a808229a300009080782050e0000208051a300f58c803618c5b000d20801fb5080014807e0803fad0011308004080051155aaa88018,
  0x8726a70001308024616598005e08007c900a7048056087c2e300014080160d0e24007a080061f2a3c20804cb7c168003208046810066bc804e5f8808002a0812907001acc80ca0623a00042080030500a68c837a0208e8028609af5c003008000653f6b7c8032080043f0141388064372bd0005a0804a81006d8c80122b47d8002004a018006c0af0a0004e72a12400a08b512c01c408012230031c4800c04dffc002401a47c001826533c00160803f3b00df80800e0c329c001608001393e6fe8805009120800521348bc007806cccc0042080127108028080242c5fc80030080fd0f000108804239b94c038608019db00467883fc080da1d0045b0807c051a9800a80800751023508800208004eb00721c803608013d9021ba8803c08fce000464623e400b46084e4000e0802a6b0250108064080563f0015788030,
  0x905c1d000020800a9352d4003208009e32798a880a8878d68000c080224b01a0c0800c04bab8000a0802e8502238c80320b0030007606539401b0083953900014484ac08021950024f481900805761019adc8002043ac8000a216684001a546d600010081cd1b00018080324fe404006c0809deb00124c80a0080011908001d30a293d000801ea3c00040800d3f0185f480740329ec009601db78001c080b015000420801424a7f8000a04bffc000c083d9c004808067370068f4800208000d3096b48804c08001a508004a9027ba100144dc3a8003008091030001e8803602abbc002808047cb02bddc803c080007f08001b1037d4d00f6080bcab00031880fc08007bb082c80816a02dcc401960801d4b004680852404bea80018c9945800340805d310032a08018686b50000808066e30017e080280800137080033d021c9100061e555c00060827b45000a08807208000c50acdf48092,
  0x124140001ac726dc00700800c31002f94805a08000e920e4288008080bd6b003058803c1b0bb00060082d1fd0000d08024080440b019348803a08105d9000414800206fb3000180801517175dc0802e100000b08000653b013d00140846d5d0003ac808a01f228001810112800340800a81018b70800808013270079008094ad1c18000804074800240800a932ba780801e08013ff00154480640801a691f1f0480082f815c00943292a400080800053038c24803c92ea2c002a0801231015838802a0543f401f608009431e229882a8080148d0bd8c8839c84e96000d2083d2290002a48064080c5750007d4802008056b1034094804608001338c6dd88066333a8c001a08384d300071880100802dd30042d8801208006530041348012190500000e51185c000a0ad19000a808120370031808008039ad0001808002870430c0805e0814e73000144818c02244c0014080431f0219148012,
  0x8027af0352d88094080043f1a5b9080b60801633006db4800608168c50011a88018080b1650001a88108080610f014a88809a08006a101d2448116080cb35002a58807c08058ff00d260809e0802531001d6c80060a121d300000880240857f83000070809a0803b2d012d8c8066b3ce50001e080050b089544804408065a100049480c008608e300008c80f4313d7c035c0405340024028b2c00341b83940066081f00d00033080240ceec80026733c9c001802276c00303c0794007608000891c332081da0804d0f01079481ac990e44004e083a5ef00021880520800685257e5c8080042d0c006a08000a7370e008008273d10001c0271c80068080040f0d8958803a299214006e1c57e8001c08046d50079e080c808003d70cd2d080280800779009d8080e00800061080015d03af4101d214373c01920802fe70055f880b608000fb080026b02bcc50060080033500bc84816c08033c1005b7481da080006b037bc08180,
  0x6c54140190a2cabc00f6080013308009eb00bc71004a0c82c4004c1ed9bc000e0805d17017c38802891acb8000676c88400bc8a3de4000c0803fdd01c08480e408010850072148042081bfe5000490803a080033d25ce5480080800251006824804e0df270046008bb30002c1c2f38009420c01000547cd83800b008013df099d18802abf7164000a228900006e94e1e4004e0c14a80004080a111000d8080c602a5ac002a08012b9169aa080240800607016b4880f208007ed00b92482880640b400fa02f8500036080855d0052148062021740000a05dd14003804ed9400cc0b0a5c002a08227e3000070805e0bceec0038081ad05001bc4806c0905bc01f020dd8c034808052930011dc8048083ba8f0004ec804808193e7001d1c80320b5d78003408001bb1fe570804a0807b37001564801e080977f002ea08024,
  0x2f0f70010e08dd14002a0802ab90a866080d208001510d4544801408003550147448004080090500b22c800e08d1c8300007080480800f4f12e9e0809008046c70029808024080049d080050900a2f900288593c8009e080428500ba1c80a20808c47000a28804e080003b080016f1124ed00100811bf10004a4803c08001a5044b2c801e080061f0167b8804a0806b9300040480960805aa900d01880240ae4d0015a0800265049d7c80323ba4480022d3c464024848f5d4008408005278e7024806c0803ad500763c802a04321001c03c1530000c0800515020f58800208000bf08002d70435ad000c0800bcf00173c8094080157d00717c81020800061080009504a791024608001f308003fd00d5b50092038b4000824ff6ec0002a6821800300811e570049188070a408080068080155f025a78801c080107b0dad30803c08000e3076e48807408117d1000250804808095e900a00080ac185928001a080795d0006ac80040800e270126cc80fc0800755002604808c,
  0x80f69b00194c8028080e18300042c81740d57d402a80800655051e2c801083c19c000e080058f00c128801c22476000381f91f0000c0812ae70001b8805a08011d100788c805a08040a30070d080540802a6d009b0880b80803e8106274880020800abd079fcc803a08002f9007020800c4068480030763668008c0800841081d7080ba814b940018130684037653148000d808006530249f080320fdafc00460583e0028a0835040016d494600008080028308002ab0117b10106080137b00377480d4083359300007480c60837d450001f0808408073c1000908801c08014d502ecb0803c0804997027e8880480801777000d688018072708000605c2bc002c1c102c00180815a910000d4800a0809bcf00f7b08008080154100a9608034080161301aa78803209a96c002e027408003655ab7401700803023016e0480cc084d95100010c818a2e350003ea097af4004e,
  0x2a00c0006080177b1854c0801208001a508006d900bb1500320806a3d00285880640807e9d0047d080fc080065b00601881620815d850000e4814a022020012c0800175021648809c0800805064b90802c059b4800b40806fe3001e70801808003f106016080228d14ac007808bfb9300005480443198f4000c0801c27160d54800a0958acd000018802608015c50013c4806608084830014e0812c01e2d802da0801a3f0009848096080871d0031f8800808287ff0004d8804e080792b014284807ca07b4400481d8f5c001a0800c31a1180080187a9cb000180803d19020f20800c035638002a386c2c017a080067f0580c081022d3554002e080015d00b460808008000a31bb32080767ab584000879d32c0046080413f0352f8800c08022030021c0806604704c00440835a710001f4800cbc6f54003408004b10036fc800e01b83000ca080020b33c3cc805c047b240034086b29d00006c8440,
  0x800a3d503ca0803e1ccffc000ab3c7f0004e08006fd00cabc803e9b0608001e49cde4004c5a242400ce12b0c8027c267cd0003a080cd490080f481a69a97f00016152ed400140acba4001c12438c0002020200000a0800373015f6c803829b85c00acb72c94022a0800139036410803008031c305bcd08166080042700524480660297a8001e080279b0a8384802a0808e150009a88044080059f003040802e897e0400180800a994f9b548152090fb001f20807c190054dc8372080471700656880041bda40000e080bd5f0001fc800408007c91a696480120804b850066a8802c08000351daee08004081f1090017b8803c182160003c08011d1017cb8807acd15cc00524538d000080800ef939f080803005996000420805d5501364c80a87e8a5c02bc71a7d400020800683003710801c08073610004688048059b08001e,
  0x802063012d40801e080224f00d96c802839de9c00ea19aca0022e1b3b4c0008081520b00062c805a08000951d18c0804e02e0e400d2080014b03b18080ae0e5814015a08002cf05b230800214c954009a080146f225a0882e4468490001001ea500020059d50006c0801b590a7828801c080008b08000ef2e53010060080028d7ead40805008050ed001ba0801027b2800008032db00004dd1048001208003cb0136148020080bd610003dc801c081381f00201c805487ffcc0014080061168df3480880ec16c00f8062894049c4abb9c007808005bf00660c800e0804561006cb8807075274800140854ff5000110800a69ea3c001e16ae20000606e76c001215111000b40459d801f80813139000198801a08010b11d53ac800608168110000e880120801b41002054801c0801d21083e8c8116080421f00d9f080d8080463300266080b8080072700e7f08048,
  0x800529003ba0806ece5a8400fa08000290ccff08090080560f01eb10807e055cec001a0fd4c0000a08001af230c0480f00803841024c5482c608938bd000040819833f9700016178854006e216d18005408037ab002ba08192a67ee400de01c8800100080006b2ad98080200823cab001040803408018d700fc4880120800463006e64805408009351ed43480b008000950c6124800c080028131492480a8080063d643f0c807059238c00325c54000058080017b1d385080a23e8aac002608007cf045740800a080127314dad4802a0803ae1000eb880509a9a18001608125e70000fc806c0805a110043a4811428a9ac01a00800c3100149c826a08038e300120880101974a8003e0a9204011836c84c0032080044f075f588018bc4ed80082080a7ed004e9c8024080004f085d04802a0800161033b8881640804879003c7080a08a4470001e03840c000c08001f7024d74806e,
  0x8002ef01142080c408595e500010880b008001cf07a5a88066043b7c038a0bb7c8000a42bf34000e0af5f55000008806408000c708001e719f4a10048080061100ae308024081cb07001068806608017d50029c480b61957700108088c40001001c1a00018080001d0b367080182a0cc0003c0802b4f05a1c88030080045d84bc28803c08013910f6bd08002080c6dd0001b4812a080032b00787880aa028fdc00f014c13400ea0228b001d209423c04d0080a05b000164800a0804ce1002718803c080327b003b40803008030370005a0801e0800515005064800eb35e080058038418000808003a10bb0a880128e4494000c08001a3080025703442d001c070284007208092e7000c90817a743394017a08000610800071c69a39004808003015e1c58805c080568f013fc08024080210d00a2b8802808f9157000018802c0838fcb0002b0803c5ffe48007e078f04001608000fb3fa110802c08043e70021b8807c,
  0x4110c00320302600022080e611001cec80600804bf1000c3c80860809299006650802a080baf10001b48006080079f0037f0800a0801d69000f3c808408009a981cb4c80444b0b5400ca8d0a98004808024410f6c78817c04cb5000180814bd3001940805e080368b00095480240ab4dfd00000c8032810b680018080161b240e4880880599280038022dc801e44038600474080006502380882640800061036150802076e410000c08068110012c880101e7b48001208007095c9cf480a410a4bc000c080094d008e2480360801a210ba6c8802a03b5c40012069f7000060a42ac001008009f7021534802c02a494002808000df9bc7fc8062080010d01859880843339100022080e2cd0009cc8006087ba85000120801a081772b0001548054791654000a042030003808001fd022d80802ade1064000c020fcc00c4047cac022a107a0800cc,
  0x8070cf00091880ae04220400b40a0164900000c802c0800a7f001bc4803a080017b076ea88008cbd8c8001859fea800ee020904004e023f4000180806647000930802608001df0b92e48030caf55c00d2080076d1bdc4080180800a8b001ed0851008066070113908034025c38001808095b9000fd88008397838000a0af8e400082d57940004061cd4001803510c00180800949003504801208001191c6d5880c002d5880008131398005a080742d0021d4805a0803bd1003f208064045ee800680bb65800b2084fd6300009c82ae0814f53000e18818c039470002ec5e914000e0805897005dc8800474c190009692ae9400140806f4d0002b4800a0802507087828801a0c7b5c001008000ef08001390161350030080c48700327c80fc080681701cdf48500080343700f3ac80120d1c4800100349c8002c080078d009280800c081b407001ce880b2,
  0x80007108003fb034c51002404fe4800320a576c00640c6e1c00f008e84c900003c80e003e77c00ee0801ec7001920801401b0c800122656c400040a308c01167ed220008a0812a3700143c80dc28ce54009e0593c801ea082c31b0000fc805a173250003c1035a8009c080599f000360800e3d7a1c005408012b900193481000800dc902f1cc8392bf66680052080161b025adc8024080044500902480020f9478001c080010f101fd0803e0ae6ac002a035e400028080319f003b7080a4476068004c03a41000421f674c0026077bc0001e0800a3106a7bc803632e3e80120370bb8022ebc617c0178031974000e080428300dcd080662526dc001c706fec00320800455506e48807205485c013608015b5005ce8806e0a4b340238080072710ef3c802c11a44c002219bc300024,
  0x803ffd000768801a02dca4004008040210056ac80148752840022080060d002778800c085230006eda3854010015750c04e20800a97016a30801c0800af1016cf8802027b8e8001c08007bb0197a08084080052f00d9f8801808008bf044448802408015170247208062080624b004b3480240801843010dd480ae08009eb00c5d880400808ab50050b8800c0800ddb0038a081b6080144d026e8c80440803b7100132480480800d2b004534801e1744a0001c084db5b000168805a40868400800802773001b7c805a0808461000d40800a0801c2b0029ac802003d7840084796f64009c1e70ac01380801a93011bac819208011a527ea2880a60812e9f000d2c804208000dfc594d88036616bb4001a924278007c080015100f57080ce02d55402a4083c3400800802ea300920c80a212f18801f201f09400060801f0f0008a88040230b080018080064726c1d8800617a2940006,
  0x1a174001e02b45000ccc84ae8002202c9c400080467e4005a08585fb000050803408040a30301c88026080120d0786048078068eac000a08000c108001b1118c0900b40823cb90000f0804805d3000014238a38000607f09c0022415b78003808056d50130e880520d983c0026080645d000358810808014990014d8813e081239d00026c8016918c90002006677000dc080006b08000c5321e59001809273210000188092080a82900253c825815388c03d80814db5002f1480280805527032ed480420804a57000db0809c08000830a930880180800d85005b9880180565f800180800b47019ae880020800239006a94806c077b7c000a0801139024348803808099d70002c8806408000c52112008036080015102889c809c086b84500006c82660800137031e508076044bec00180c7194002408018ad044c64803e082204b000650805208003a103468c80180808cc5006bc480241898640036,
  0x80011b08003fb00dd350050493ad4001608028750018f08026080394d000fbc804eb1c128004008003f5005958800e237ba400ae08003ad06da90803a0c6084006211781800060e01bc00362c5e400010080017f69a1a080140803a79038be8802408005030079908004080edbb0002b8800e0b958400d61c91a0004408f4fa900002880b808011f5276e58813e080133700a3ec83844357bc02dc803dcc006804cf1c00400805cbf0017948026382570000c1c47b8004208001cd008f2c8084080429702f6d48028bc6934001e08011a107fda08020080a87d002ce0803a0800be100990c806601b5a000080803f650023508034089f51d000018802008003a9566638801808a30010000888096c832e40018080090700bcb4804e0cd28003ae73da2c021a403530012008088eb001ad080320864da5000194802408007453fd0fc801008009c70060cc801e0800071080042d044a49000e,
  0x8522a70000388064080001112a080802a08001a506b9f4800206db88003a0802d9d0033cc804e08001f7529cf880669a347c0032b781f8001e080e6ad00071c801c648dbc00060800b291b1d58804a08f51c01300e1c0c003e08003351df1f8805ad2aef4039c080215b00284c80c01915f40096080035b013a608102371ffc005e0804ec1000a20806608002c51547c4806c0800c110aa4848002b9e70800821979340006080031d006b58806c09efd0000e0bd80c00160800dbd3cefb880620801d89000e548114c10d74005e097920001a3e70bc002808e17c000c08020c50ad64c802a0800119078570802a082029300101480300875fd9000024813e55e600037a03389c00160802921006de080440803b9f014ac8800c035b40001c0810da500034881340800061545a2081180800cc72dc9f0800608002a54b8a3c80241d09ac002a5206080096,
  0x2ab76001c81b64b00108080047f71064082e4088ee230000888070086c9bf0001688068662cc80012080143303182c800a0823867000270801a08001254a632c80040808939014d2480080801dd70111d48004080266500117c8036080028106e2b0804210d244005404f17c002007a42c0046080161b0451c882c004de88004607bc5400620800da30020c8822c09b49002a002cb5000181f9ec0003008009f7226f2080483fd71000140800755015598807e0c155c00180222bc004c0803e4101782c801208005ad00c840806e01c05400180320ec0034164e74004a081fefb000788800608001cf24f32c80eec47130029a082932100045c8326318cd0002208021dd000c0c802c0806f9b000254805a259f0000c6044a3400de08004494be908820408000ad023570800c194c18000a0801f97040ca4800208141c5000980801010006ad008b20808c,
  0x81b4d50012e480385db4d4002a0ad34800120800071080013903df05004e8bd1b80042085985500016c805a43c8a00042080146f1ece5480b2082c6b7000228802a0802519004434803e0800ae70036b88052080206906fa14853a08023630c48308030080246b002a308032080193302761480187de7840036080008b81e170800a01debc001a4a9c08003002c16800100402a8000e0c8e729000004804e07c01000360b4cc40040080aa8d000174805c08011630a033480180d39c400580550bc0060080507700813c80ec02a0dc042c02497c0064080427d00219c8066080007108000c5024199000808027b3011de8806408001cf08733080080805c000700818a000120591b40068080062b002d04804c15c4bc004405d1dc01800801855018eb48132418eb8001e01d24c003428a15400120828379000ea08096080092b005d54800208054d100b5908148,
  0x8052ff007b7880ae050e4400ae0856845000030814c0815a0d000b4884000803daf00b86880920800af117acac814e09c39f900001880a2080019902a60c800e080070926985880788b961800ee9e0ba400080802159003854809008008e10d40548006080122301ed70800401ee2800380a0d98001e0803445015464800475e244004a0561e000104ac7000006546b7c006e0803ab7005ed8800c10000110800125203601018608005ab1beabc801202b7f0004004e7b000240803c170081d8812008032d10021a883ba2f9ae400620842599000230801e0804c15043634800c0804c0100cca48088584c1c0050ba1da400341f467c007a08004810b2a5081020802a2f000ab4829e080f35b001b30814a7fe4140002258cc800060380b400060802aeb0020c0800a08016db000f0c805a1e8e680030bb17a8008408002a5009bd080f082a07000e408685af0000d88066,
  0x8002f501508c807208093110061e8801e0808ac001c0800c89030444800c08035bd001fec809c0800223046464800ed0bbf800a8087e38001c1b6f90000e0a39b4000c361e1400045c220c0020024c5c003036f304000a08000e91697a08020080060d002da08064080063d10cea880de085149700009c80240800c5b001b84803e6b0738000c08014b702a380803008125cb0006e08078080169702cfb080ca0801ec508856c816a2a2cc8019008016b5002bc88404080032903c6a0810601c914009c3d6bfc003208031db0004d88030b3c918000c08002b312cc80803608199a5000fac800421db0c001a01b3f80054068cf0001e257464009a343d4000120ac9a4004e080006d08000e30d4a01005624cea400040258e4001a08001af00cfb8800a08058bd0012b480a84191e400140800be9016114802e021c90001e30234c0006,
  0x8003fd0080f480380800095037e5c80f008023dd004a3c801601a83800180800eb155a688803608024bb04d8bc8038080010f079f9c80360d4f6000282b5e7000848f6da801e20a375c0198084425b0002bc8082080109d0d3ef0806c13b4980014080092b0608f0803c7d2f48004208012bf0016fc80040807c69001134807a080acab002a588070039d68059c08004bd43c040801008027e3015120801808a3cf30000308002080050b63586c806cc3d6ac002203cbd000200802f4100059080420701fc00160800095027ea0c04e07c59c001808005ad03518480fe080a5d3003968800a083a7810000e480320801951101aa080040800d3f099fd8809e1edcb4016c73f2840096084be2f0003a8804a2865bc000608062950054f88030981e7800165f9904009208000670c78f8801c0801b5502ea70848c0800aab0053588110044be8013003a51800180803b890080888056,
  0x2fbc74000608002dd097ab8800e0b8f5f70000048006044a7000480d3ba0001c0817a7d000708803211632c0004080049d01c77c801a08006d30474c880220a4a7d500000c8062080cd49004f0085f208006855dce04800e08042c5001100800c11fdc8000a0800b1b02dfb4800817093c022222478000c413a088005c06bcc000100800fd900a560801e0c6a2c001e0815cd7001d58805404d100016808003132c7f308002362134005410000ad105f148010bb79f4004e080003b08001991974d90002080018d00efa4802808140770007a48044aea37c00c00366d4023aaf4228051408002ef00c630804aa97a1400222beac800123a6704000c028ecc002018aebc00541733840016c3d368003c080075100f2d08018463b0000721576a4003209e8580060080392f000548806a0839e750000b4800208008210117208046,
  0x9bb2d300001c800603fd780028033618007e7184dc000c0804b8500186c80aa04b560000a0f6ef400620811c23000118802808014b72cd558804408007c9026230802e0809ea10062c4817a080325908e920804832e71000c60df614030e0def6801c00800de76004f8801a0ede5c002208009a30050d0801a04852c00240802b4b0012c48036021a8800dc080004f04905080180801ea10199e08012080057716982480080959b6b00001c80b47bf20c016e20817800d208003e50f59bc807c02baf4002a0800a8b01d178801e08003fb00d05c802c88960c00ea0800d3f825b50805a08004690032bc805220bcc8002a0deb9400f8080269f0134d480d67e076803001c39f8005002afb80048080acf9000598807608030ef00051c81b0d2a2fc0096184da0001e0800e27013f44801409251c002408000ef0800107020a45004608027b90ce8388162,
  0x800fd90011f8803608082bd00103c80820800b4701009880140afc10006c080100f099cf8801051b808001808000710800295031189002602b5340012080a98b000268805a08005ab30eb0480221ff7400002280fc400041e13bc001a089699100008080b2059d3c005a07c0f8002a080048b09632485ee0808411009918816e08295b7000c9c8194081fc7b000314802a0883a9d000020803c0800c73001e6880280801607001b488086080748d0010b4802a081c38d001a6880c00800af31cdd5880103bc7d800023f1cf4002a080036d017b40c0344ab2180036282534001808001150f3ec4803e08023bf0050c0802e1a3a24003c08112f90029f4802602fd20005a0c68bc0010080545f00b574810201ba9804d6029cfc012ab3b21800f2119c5c005e08045f500c0d8802c0801d3f000fd080360c0829b000004800a0802a550162908030189b10000c080041908f3e8801a,
  0x80060706e0f0802a080446504cdb480a807f1d4001c01ff8c00021612f000dc23ec68008a01fdf4024e0801df904f688802e08048590069cc801209ee6800200800c5f0ce0a880420800397013ccc807818919c000a08087f70003c0803259598400940800c77209814800c33534c006808009430089a4820808017ff08219483963027f000080d7c800028064410000c501768005cb8fea000960807f3d001544803c3afe8c000a08581a50001c8804a08003f5080043f00787d004004587c0026128e28001c08172390001508042035ae400320b9d2801a24526c400200801e4f0448ac801805d59c002e08031c7081ac881ca34f61c006a0802eb106f6f080b60c4edc02d00927cff00001480d20800bf506a900817e86295c002a01abb000a8080293f0147608030080001d080044f0f000100540a81c8000604ba8c0032,
  0x43275c00080802e5b020bac802208041150243f0809c080addb00025880180803145017c88801808d0ffd00001880060805f950011ac802408033f103177c809e0802fdd00063882ca0230cc00a815f34c0016080061f005e6880245bc3500042080007f02427c8006080926b00c8a0800c0802db500e1a8801409c6e000ca89757c003608064930002a0800e04fe44001094c05c000208001a308007ed00a4610120080220300602080040802d43049ed88060080006708002bd04aef90014080b69b001b50808402a14800045cbfe0008a5c2bcc019a080092501b928849003fe58003c08007732259c08026270794005e080151f0e24e881020800a93915744800c08054c5018edc80a2080085100427880060800373004b3c80660800199661680803008008bf04d760808a01afdc00020801ae30652e880301b6a78002401c420008205d7d4001208010030011b880e627c77c0024061f04002a,
  0x80d81100072c803015ef6400020803d0d0047f080480484c0000603cd0c009a100009d10fc808012044f4c0008082514000a0800e7d2a48d8803ca422c000080801bc512cad08054080022d466ca8805a2aef4400f6174ef800b4bf1e00007e12a3ac010c0f683401e2360338007608125d70016ec80020b6e38f000008805808005cf7b814880f80a1e2800307ac888003608041ef05a41c80b40898fc500001c83f008001cd007d3c800c080195100452c80701ff50c00860888f9d000080803608009fd896bac80160800dab004458801e819f9c00060800cf1504f60803c020d78002a0804771000d8c800208004a903e8d080040804d6b00418880240800e0912c18080807c148000a60801dd70e3de480fe08081b300149883cc08182c5002320801001c98000321c429c002801f734003044699400064261e0002c1edc580022,
  0x80031302f4e8812408000f1080011b04a6a1002602de8400d8a2ed94001c3c6da401c208eb1801700c66380018062dc80028bed988001245e01c005c08030bf001dbc80042e146c001a3bcfb0003c08024cb05a2c8802e080175d15903c80ae08005d507b240800608001a506615c8078080f56b0041dc805c3cce8c0012021778003a058644004a0800c31002f208066095b040004080026500d43480920d63e80004029ee0003809e150002408000fb15aec880280f5b680054080116f0224d0803c08002e70155588056080067f0316dc80280800e35008cdc828e160320004a04dbcc023e0801b7f003f908512080060d030f5c800c0589dc001eafea28000cc4d6800042089d64007c08041bd000bdc800611e9c80014080008b01d510802a0464bc001e083f397000040802a027b9c000a1d9da80012,
  0x11dc5400540802221000a44805a7d2cc8000608156a7001e9c809608004d5ceca60806063efa0010439da6800060808923005654805235ecf8009e082ce4012c0804e67000884817208000c5069e1080320833f650000dc80160800c61001ce0802a1a703c0072706e48000c080009d03f930801209e559300000c8122049288000a080d44b002e748032123df000102800003c4a0d0809e05d01c04ae08131530007f880080802b6d006788800406456000020c293c0018080592100df0480ea08343bd000088815a0808551000204801401da140318080262900984480160865e0008a14f514002c080059f6e669c801c08077f900078c801e0800053083d008024334f68002c080107b07aae080e8380eb00018080075183c7608002080266f06197c8036080061124b0508058080023388bb4080780fb190003e0a41a400180801af31af81c808e080cedd0018d88350,
  0x8019c70030cc806e15ec6000f6080125f0039448046080060743a418822a1f6fdc00dc0860cfd00024c80120804f07000378809602a83400aaddea38009c08002a128340080240801087008f68803c08abb4500004080120707e4008208012b50b0f28804e01e47400c60800b11022c50809203f69401b408000df08000e30115450062080335f04bda080d80804f090007f0812014a490002a080032b156e5c804608181030003f080300eba1000120807de900030c803e09ab7001a20806a7b004d1c81ce08068bd000bd081980a62c000fe08001cf00e05c8022080146b02d180804a051b2400661ec9a000220800337028e3c801e0800c6d01212080020800f4301ba6c801c080011501413c803e0802593000c5880120ab094001043374c0090121a04001a01ae1000d8080230b00dca0828e08008db0068a4806008000830c623c806c16418c004c5ee81c00321e4070005e,
  0x80327501dcf080183a4f6000a608004070f015c80142b5c7c002808001f3174dbc801e0d2a20000608001bb0288fc808c0801c990158ec802801b4a40012080741b0001f880601400e8001a080413500f0dc804e150b68000c05c8a00012047264006006f9d4002806a26c001a0800ce5235ac8805a08000b3080051b01e1550016cc0cd803140214d001081be1a00288046610014a0802195001e4c80281eef040002255db8002e080229f003f84801408002c5008aac802a080341b007a50806c025738002203b364007208002574b6c30800c40a628004eb8368c007e08041cb007020802408020ff0116e8800c080a0b7000240804808000d3080085d016e310012025cd40024080009d080016704aa55009c080410901ab8c800608008270e808080140803ca7051dd880784e81080022a1460c0152080045d01538080ca0adbd401460204e00112,
  0x8013d50e1d5080800520300018080007f08006fd035801005810ecf0001204e4440026027da0007e08001d39fe47c80103838440210082cb6f00005480060800151014148804a026884000a0802aeb0544b0800c0801c450b2db8801808015b5020478803c028e9001260b9f34032608001f300df2880ae2ab90c004c03cdec0086080d2b30034d8800c9c2980009a080bcd5000234804a14bd7800700800aed06b058804a080348b016694803c0800bcb01046c8028080546b0008f480120815d450017b880f60444840038370754004e080368b003260804e08007c3080094f001d75001208045f7001d20801e0800af308b19c801019d70c002608045af000d2880dc08043bd03dd40802a17a14400780242dc006cc1c46401d6080a5a7001fa881d487ded0002a14c5c4034608004bd027c9082f608064490003c4802408028db024d3c803a084a6ef00004880243411000038,
  0x39684024608007c9ad72108008047ae0002a0802240006081b1010012808036083118d0003a4800a31b300002a12e994001a08047a5004f88805e0801d870353dc802408002511a5554800e080010107d54880220801d4b03dc4480420800d790363f0803808083d70143208048109490002a1f9b1c005e026b800096a4c01c00d408001d30601e486842127d401e6080159104bc28800405cf10000e08c98400a0080c133000edc80967197780032b890f4006608791a700003880121abb1c00285a363c000c34cc74001209103950000488048025f38004e0801af3005454803808007c9056b34803408019150240cc802a0802add001fb080e60813f4900137c800a0800af3001dd0800609480c00420800f67079920801e9511740032080c4c9003b00803010bca0002e03e34c011c0800301021cc4821c0803fdd003a1c805a080dcd30045a082f8,
  0x8277ed000a84805a080064907c5a080ba5f177c000a4de398003e08001a50149ec800a08035e704003880b49c64e001f4082330b000fc882c8601158002a080ffa700017480269dadb8000c071f90002408005db003868803cc1967000340804f3f000fd88006080007f08000ad462d75002408007c35441ac80680800c5f0017e4801e08003cb0800955003b49001808010b1004c48804608000c7014ebc8006082ecbd000060807a08051710094848022080052700baa8808a0525cc0512028eb001c00fd050001a0800c5b0026bc805e0b0ac000241275a8001802d04800020a90240012025660000418d068004e08003474552a4800e4edb200030593180000c08017a500aa0880240a74e0009a0273cc00b4080232f0096848062080a8550025408006080085326dc7480ac0802069003264801202df48004a08001a50133ac814805a38401ac16a7640520,
  0x80260f07eb4c805408001df01b81c807e1c1328002619c0ac00585aed6c004a08001f7038f48819602eb6c01ac05c7dc02860801acf003978803c7e816000320802da100077c8060dc52bc00784e5d2c0016189d20007e033b04000c087597300003c824608012d10435c0803282538c001e08a6ff100002080421bcc74001e0d7f20000c2627f8007008000c14b181880b08f60f8007e080328d01467481a826f2bc01400800af16ce3e4808208001f7007c988188084eeb10002088036080022376a90c8100509a9c005a0800511670098805c0803fd30016708042080d2650070fc801804133c002e08000711038c0800c370578002c023bd0008208016c305064c80240416f4000c080c005002e1480262e18a000282d3b10000c673ff8006e0fda2401c0080025703b934815208000a30174c880160801999001d4c805c,
  0x8079ff000424801211b448003408000e9011df0808605d6f40396080041902db988012062c8c001c02b11c00200e62e40022028f080006089e3f500003c804e080016f147090811c0801bef00510880b40472d0031e080051701fd24805463b05c000a361878003c08001752888a08014080111501de7880220800481069a44802a08018eb00c120803204c1bc0052334f38005a10fa94009208088fd006dc0800c080011508004cd020559009a08003fb06053480d80818f2f0003fc8066080005908000e38abfe940060802b3300a5e4802a1f9c08001805bcf80036082c19500014480ba0800305005b388194084ed870001608126c35d2c02a601f4c8029208030bf00125480ce0813680004080098901440080aa0800e6b018e9c805408010f1003c5c802808024050009cc80560ae928003c08181d500035080042257c8008408003d7063480804e081d77100024c807a08000ef5be2b0800a,
  0x8016e1005c7480580800a31028044802a0218700018081c27f0001808020080029345d1c0803408008a501258880300801ea10641b88048080286700abd8814c024f7001500800ce3078f508094095219100001885e23c8fc40018240f2400500835b69000094801861e01c007e035b280018271f48002408050830054d080349e9c88003e085bfd9000044800c159cac000a08046810006c080068562cc003c0802ac50112748008080044f2bf52c80042fa0cc000208100c3000220804603f3b400500c428c01b4052bfc01220b02e8001608018ad00e19c80a252ad18005608422db00008c805a080015bb7f3b8803023ab3801601777f8001e10000119d31f48054080504700e5bc814a12492000080807d1d000a90807817b1e000760819e8b000294800e080854f00a7d880a610ff2c011c0802e57002f54812620a9f8005e0c6f9c0008,
  0x802d49001a1c801e080004908004d5034981000808ab2bd00005080661f8a84001e0821d8d0003888010088d9c10000a8800c1c48500134087a4dd00008880280802bfd0088c8809608013af0b8fbc80364a47e00038c6a090000a080611b01bf3c81e205156801e008d658003c12d9a0004611808c002019d6d4005a0800c7702f0e0801c08036e9079ab8801808001f3080045d0094c90014838a30004c080336b000618803008126ef0027a880240850a0700009080426b7aec004a31c55800880f5e3800140819b67000140800a08004cd0ae3e4802a7dc4d8000c5f8bc0008c05bf880010083a11b000078807810cbd801a40c1a70026006b51002d611a3c4009008002d70637ac800a2b5690001a86ef54002e08016f70625208002080233500796c80429d2a78000a7314fc007e2229a80050080416b00362880400484f8001a,
  0x800233009f40802a080010708bb14803c080015100f42480e808001f32c6e2c839608008dd13db9880180800779003a088044035440000a99099c002409fe04000e0800b3f53d698807e0307c4052208014bd029788804e07a13400340802fcf00183c800873990c00180c3aecf00000480221090800042080071f002394801a9a1a28003008245890007888040056a7800120803b9f06bc4c802c080f827000b5c80400800529008ab480063f3ba00170080737f008f0080d808018ad0063d080840802aeb05bc48800a080020980037c8002081dff30006d0801c08003b301eac8800c08000f1080060700fea1006608037ab00123c82d6362ec800480800b8d2b4538867e08416e30002f4801e080064d0b226080086bb9f00006080061102613480242babcc00100805903021084802004f87400100800509007f8c802c0800b2d00173c801208011ab000dc0808e08104e700048c801e08006ad0dd1d880380855dad000038805e,
  0x205ec0009c0896f3d000108802c08000f1016bb0802e0800e750027e4801408023ef04622c8048082403d0001cc801664ad30003e080540d008594801e04a3c800040802e570045f0800e066f8c002a080051110d0c0804e08019db001354800a0801073007770802008185f50019908042080569b03370c80dc084549f0000b481c43d711c018660e900000c01ec8800220767f40104080fabb00029c817e0800049369a20800208008c303ad74803c388d8c001608001a501a9e88308087d59700002880a8080038b016b38800a08003fb01119c801e7212d80032086c39100002c80480800b9313d7ec800a0805df10012c080020803341000d4c801c0802f2903a05c806608042850004c88098d5e3f801a20800295080047f00942d03500801139061d3c80040804dfb007a7c80140802513007c548060080207d0079f480760800a210078a880540800ffd00cae080300800053db9fc08008047ed000067941bc002818b484004a,
  0x804a5d025470801e3e41d4001408092d50033ac809a052fc8001ec61014003e08006472cc54080120800bb900802c800c668cbc000c080060701d5cc80babb44b8001e08110930000ec801e02fc80003c3884f8003c0f92f00004024318021e0dd5e4002208004fd0fb3588038080038f0aca78820e027e34000208004075d2458801608002cf1ba1f48078292a1c000e080011901b5c0813007e7e000aa08003b3006014801e25583000060e91a4005a0801de1001c908048080004708000890fe601008e08003b99bdce4807e0bf898003e092e64003008023f9001a0c8018080078d01d86480ac0de66c03262ceb38000460ec10001802f700001e08439b500005480660800dc7002e68800208066eb00046c80420801039004df080de5b8164000a08007c90b41e0803e080700f00722c804e0800469706c7881c008032c901e8b8827c081f4c900045080a8,
  0x922d000c41000101010428800207b1e40166367f6801440805d4f000bd0802c01fdf8002a0800bfb44c3fc80360815a4b001228802e0803e2f0106bc8044080179b000cdc801e09f54bb000008803608094a500121c803c0c8319100000480580804229008d54807a08090b90009d08114080294706e9488040080493d0005b8800208d66400284d49cc00720801567227970800604767c007808092a100213c83808f6d44003a0800df34074c0806e1c41dc008208003a9114a20803608004cf0034d485a608013d5001c68800208ec3ef000014800a080038f4870b0802c080061f0c1ce8801c08000e51e7c80800209de34002e6244e00002086370f000034802e0800049054cc0808c021308000c081421f00023080125ff2cc0022082afb500076880200800bf51ef128803c0949b7900001081960800347016cec82be08001372e32d8802408004cd27be80827c4333680008080637d002b18801e60b3240016,
  0x8046d300100881987a16d800d4080019910e130808402bc58000a04224c0078081164100060c804216dbe000660a4e29100000c81745ff82c001a082dc9b000208801c06738000420a1ae9d00000c803c7aa5c400321657a000420803bb70025e480ae1789c000100a4e2000d424f3e800340bbf5000c667a67c0038080341b00cca48042058c10007e08001b70896d4824c080075701ef448034080b6830015cc801208002e77a5f5082180802fcf08554080760722c4004201f8900270080cd930002708050080022d015fb0819604d064000c08069a3002454800c08024d7000804801a028cc000360a5ddc00580800d85008fac802c1970fc000608001c90995c0803c0800c5b00c5f8803c08008ada6e9b080281bf30000781d0d30003c080d8290009d8801e0fc2c40086d254d00184080201d0009a880f87af3780054,
  0x9c998d00001480280868d2300003c841a073500006cc06c180014080c0d3003400800a0805125033a5c807a0802a6d0009888052cf906c00626d21d000220800e2f00333c801e0801fd30066f0800e0812f8f0005e4807c0a17cc0060081444100285c801465ff74002e080012508001670147d90050311eb8002408000353470b0805e080a5a30001bc800808043ed0064ac804e0e9a9800826f4bcc0200392b5401c208155dd0006a0801608011a1056d84801a038180001c4a158802f408002e3155a608050096d40004608001cf00839481bc0853cb30002ac805c08002a503c8fc800a3765900018080011940adc0804208000970e35bc813408009e300674c8042080004f0a16f080363a649c00360804a39001348802804a89800e4080560b000d20806608003fba4f1e481f4080055793bb94808a08029ab01fc4880369e493400820907f800380801da711af0880840802ae30006508154,
  0x816127000570800208472d300006483400801ac9005f1c803c0800511a178dc804201bb1000681b1460003a07bd2c01c21a1dc800c0080503f000a08800825c858014a22e91c00220806dcd00048082060814cc900014c803c0838dc50005cc80480804e79002bc4801012636c0014081efe50000dc80306587e4000a077e5000060837243000114806c028bfc003e031d50005a62b514009a080050b02a2e8802c08000e3556d50800c083e9ed0003688274080057700bf70841c04d618005416f8b00022084f2df000084800896880400363f5bd0000a1120a40036080bde30005d080b622342c00760dce480014495fd000281238a0000c0800107181fc880081a2cb80016080003d21a05c801204e10800420806e4500aee480560844d0b0000c8805803b478008c0807603001e70811402309800544a0aa003ae,
  0x800ec3530f18800abd7c44019208001b7080028700d2f10098d0a1a0001274831c001208c99bf00006880641242f000540800eef00883880780803d3f028128800636f6e4001a080ddf50003888022081548b00033c804808010f100648c8080194224000a0383d0002a08029f3069564804e03b16000d206b0f4003801f99c030070fcdc043e0833f830006108006080025908002b300bccd001c080316d095634811a08003b3119d7880240805ea500cf3080a808016ed02c2808048080004f0800175505d7100681088e00004032bf8001806c37800780800c830068588080080022d0417f8801e081b1c3000104805e08001a308004eb00bd01001217ccdc00080801d6300116c801c3dee7c000601fae80018080075100ac98801807bc4800060800943043254800222ed18000a0828aab0004ec80626358c00084080055d003188805e02b71c004220d438008008003fd25ce288064,
  0x8001f727452481e2b56550001801d4e0002e080106901adb4801208010b1049da08008080f047006b30801e0800971005adc8016080008b33aa58840408028ed06dba08058080006108001bb07f8310018080a511000600805c080119b13cc28802408002c53c4100800a0801b7f0ca1ac8030c0db3c010416d51c007c1e348c00a8080751f000294802a0802b4b000df8800208000a36fbeb480180801169212e34825008000474376dc81e2080575f00e350804e7cc324000a08033ad049b6080e6885acc02ac08015970214c480124d9708004e0fec2c00e4158374002808002d703f63c80b422d07c0006aa277000140828d95000148800a0e36dc000e0b67f4b00000880ba0806a7b00fd1c800a01c530003c02f5c8001e0252cc00120809e3b0003d880240800a1f41f07080020800e4b015dc4801c08103e500069c801a08007db00b6c0805e0866ce50001bc80924057a0007e4c1314004e,
  0x26d95400e6080041b02ef00801e098102500001c8028035cc4002a080364f000ba0800608000bf012a5c80680256b4009604400802ce13893c03aa08026dd001dd881bc0800713b7bad0800609956fb000014800c080241700092c803412723c0060d3f734004e0800aa90213d88126080035f037ca4805a0800815219888800c0800e210c00f0803808019330141408004089910f0000188008080bbed002e28800c2595d000120877e7900005c8066080230301e9a0802408000490955d8800a7fa544001208008e1584be0802c080021d0bb088805209291c029408003350066fc832a08001fd6aee288144086d6000a4026e18001e080215b00200c80f08bca0c00247078f400068c297800180804c2d02576880ba043f5400120802681003b20805808001df177c30805008007370e20908052035db400266708e0003c08706730000c880480805617000d888058080158f0083b8802a,
  0x9675c008a08023a7000d98805c66e480000603427c00180b5fac00d20800b5d025060803c080007f06a4f8804e44d20c001e08001a30bfd108048032e4000ee0800337004524837a06eb90005809e7c0002c7e4388002a2946c400580a9624500000c803e04fa98003c0804ded00fa1080ee080143300294c801a080085d0023e081a4995bb800060c1544500000480061ce5800070080010f013f208012080042d08005c9004e8500b603b4d00016080e7e90001bc805426ce8c003c0e1864000c96506400fe0455f000300805461002470848a081ce8b00009c82ea0806be1000848809a14d6b400720800337135690800c0800a130064c88014080024b0d47108028080015d00ec40803c08000670235c8806e01ce4400580800be117ed4c8020045754004e1e8ea0001614a1a4000c0d491c00b60a16afd00001080460800c953177cc806c,
  0x8106bd00234c809c3460d40162120888001a01d77c000a0800035080033d16d281002c08045a30008188006034cc4003429b4ac00f2080a7150044f080583b7de000740350f800460801d5d06e1b480e6080280d0006a0802408002bd018d78801c1ca3a0009836af7000be080c0402ee8c6e08018e09a26400785985ac006408003cb00d314801e0809043000408801a2988d400721c7a70002432b41800160800c89026214806c08001b106287481c408130d900116c80ea08015170177e8802e04511400320814bb700057880340800ffb41c5e080560af84400820800301004f50806e08038990702bc80541889bc000a0800883083d4880325dcebc000c080132704ab0c81e40b178c014408037a3013a1c80a802b1c4004e080e2c1000660805c0800f67048418803403bac000f63f74dc00480802ecd0107ac80960c4ba80066,
  0x8009a906ed24802a080148d00223880360d4334001a0800f59002b48803408134ef0007b0809c0804eaf0004988038095cd8003a76f73402100806ef300f6cc8002080025722889080c40804ccd002178808c0c4930032401e99801cc080076d2da71080bc3416380078080f2090002f8804e29e42c000c0825def000154800402dcb4008c226c3c00100312cc001808004e16a1e8c80b4059814002408004d5192fe480140836f550001cc800a08000a306ac9880904c1c28001e080075101311c806e0801537037a60803c080033d01cb98804678c83400540800ffd04fa1c810e1a6ad800c00800515018d0880b4080001f382e3082a80c9fe0031606bcc4000208000fb22f19080280801021002a60802a080316700a7dc801a065ba80004297e1000a8080e1cb000a80802a08000e30e6a6c804a0bca28001e0804fcf0009d48024062984001e020e28000a,
  0x81e0c5000078801e08003050a2d14804e080025f080046901221100483519c000180832f9f0005d0801aa31a4c001c080085d014c348038180b7403b4080031301c51c80060800f5b12fec08004080b2d300c138802a205f5c0078080028d005d3c805a3f1440014029e9400046080142f0540fc805419218c000c0562d400480801b0500381c800214e720003605c474002e08023bf0011e8806ec629bc01662495d00024046f98003e01aeb4005406a4fc00043da28c005008012470068cc806ac7ba98001808000955e18f88018080d1170003a8805a09cdbc0012080001f08002f9213bd10026c3e60c005208000ad021a2082de08043e100ea3480d0080028704dcf4820608107950030e880ccb6dee0016e278d64003a084cf3f00039080500801e25000fd0802a0809aff00670c8004080005308004eb02ef75007e08749ed00007880da082d4af00009480ccbcac7c0010,
  0xec84c001e94d068000c08013eb1f826080760800e59001644800e0800463053378801e0328940058080a4ef0001bc803808026150136fc800402e53c00741b36bc004608000e30800851013c81002c08d4893000068800c0232700028080189d086ac0801a0815c2300238c864e06d390020434e51800a80802bf902fc6880780800f31007f28801002fec8006008000b310f9c880260800fa1001844800608129d90000d080040806c9b0053b880360800ad989559c8006080630d00705080600879709000090801e0811c5d002334803c64e39c0096087f5370000308018376620000c082619b00034880120a545b500000c8006245058000e0800eed3c3d2480726da06800160809f8900053480120800ae70f30d88026055294007c080501b00165c807e192738003e0a352c01e00800b3f00b264831e1f1cb0001e080152902ec34800a0800c61512e8080a80861d270001b08054080074b270af88030,
  0x40170001ec0459c0020080654d00294480106ba51c0002062f5000dc1e733801f4080a0ab00193084d80800095080083f0239a1001a119f5c0022080035508005f3007d8900080801541005488802a0800acf002aa4801c0816d53000924805405cd9c0030080080f270fe4802408011ef07f434803208014cb33e10880220800b4702d06c802026cd44000ac89dc000147362b80010081354d00133880840d5c300044dbe5e8002a0801051003844803a080008308004bd058f2100aa051734002a08042c5009aa8801208011a707f77480161356480038388af8016008059b10024188474080017f036ab08062084a53700007c80240b7d6c006008004431be5048030081dd250000a4804009636c001254aec0002602b8ac003c083f3c100022c80720802e01000dd88028029d18001a7e98cc009a08040250007e0801203429c008c0825c6d000b2c8070080c39d001adc8008,
  0x239328000e171c6400160800281080038f00c69100140804f07002df8800a204f3c008a0800599009f008024b50c38011002be08005416b5b00018080017b0798408054080025f136fe881ae75771c028882cb840002080477100141880340809af300024080140887f8000632bc840022080009d032568801a082d6f70002bc800432574c004e08001eb016ef08222082bb9100048c8162c92e98006001c038025808000a3017b68c02ca5cf20002a0a9784001e089890003c08038ff0109e880060803bf503032c8046080006508000c507a58100089274100024080887b0003b880c605a4e4001c0801b830eca54802c29d7ac00a004e8dc00740800e3b00529481980802f410049048138080350900058c8028080082300aadc806208035710331908010060ab000080801e07060b0080d2080050b0048f48066bf12f000b8082b73b00006080ba080624100d89c804e,
  0xd3a5640064082162300006c802a8e9080004e08002f50095f480384515d400424c2dd00238534480004e08d9c5700003c811a08f7900474080011b09d6f880145e28200030080892d0067c080360801139033b548054080cb03000614800a405bb8004808003fb0802c8804408002cf7c9100800401bac80012080499701e21c8102027db0012c08008690168188002a5404c002a080003508000e5078c210006176eb4003608063670065d8802e11982c023c080018d0800269042e8d0216b5671800426d90fc00160586f8006e0c25483000004801204a588000a08004cf09ca2c81264d5d58005008d1471000088805a0d92440022080089b17d300803e08001f308001f7034d8d0054154d6c00cc084aacb0000f481d8080a577001fa4808a08001bb03ee80802a18630c001e034cb001400801c2b046190805ebd843c0108350eec005c382264012a,
  0x80020b010f948072082714f000160803608000f101c01c8052442fb0001a080707500067c806c670f240036931eb8007808088370097e8801695eaf4001a080bdd10004d880280804f91004c688066031644000c04e954004e140628000608002ef1968b4803202f098000c179e90001606528c003208044bd005920803008070c30042408028080010761d550801e08064270255e4806208001df08002a501a6f101da1c01e400701e14040126d733d004e836e6c000ba08047ed00319c80941356540056027d28002e08074e700279c802a08a768001e080041b003654800808026d501c69c805209e12290000188014037670003a08204e90000b48044080179516a53c800a08ac0c9000060801e080136701b9fc807eb2cf6800b4080007108000e909cf01002c1da278002a05619400282798f40030087a58b00008480c20800133080036d0137210120080239505186080a2,
  0x3020d8007e175e6400100803b590061a48030080430f0230ac802a0800c5b0085f880da08073850002d480100805a13000c24800e080022d25b298803c6b8ca00030297d400018089c01f0000d081d408002bd01157882d6080509f00137c800610ba7005680808d0d0007e0800c0829861000bb8801e0c948c00142bf64c002a0447d000a608128cf0028a480425e4640001229229c000802e1e400160801d7b0119a0803c3885480024339ea00048337110003e88b7dc0046080017b1919b880620946017000014802808006a12d5ba4803c0800133205b8480020809bc5000da8806408002f904fe30803008119e10044708050080082302341080940800373064098801403b4e0004608087f7000c84800c080003b08005ab0a6eb5005c080108709f67480ee03040800b4092f4000261f4bc40036aadc68004808001cf00cc28819008ab4e70000a88416080033b0078148234,
  0x1bf9c004208116510011d080a808006a1008b80805c4fdb480276080028d042d2480660802c230073d0821c08033d304c3a8811a0800133080014b02ece5006c039194000a080026902c5988024080094f15abf0804a0804283039e5c800a0801c45005748809808003477bf758802840d6b8005407d5e00054080da0b002da8806c1efd20008c08492e50002f8802a0800233032524800c4f5364000a08098b10001f88006034e5400361a1930000608006490e4e1c8096080050312ec8880c208004e100b78c801008000a70c8eecc02aa6bde0002a02eca40038080016f1314c480220bfd7800600f3408006609d7ac000c08007e100a2fc80360f649800a21411bc004e080421f0034c8815e08039b3001094831201d6f80256033ad40066080203301f170804a23933c000a080012508004a9031969006611c844014a080015d0939188072049d94001a0613f0000c,
  0x14251c003608089ff00030882860f75e40398080028394d55481ae08010bb198570811c323ac801a24c62e4003c0a72e1500000c800c080016106f4bc801e0976efd0000188008ba617800100800be956f2f8800c07f80000620a930c0054336f3400300809841001dec8004089d9cf0000848032080008b08001eb01acf9001e080ea7d004e6480122b87d8013c30c33000020836f4100017c83c408000fb058d1c8030080007f080045d02b5250044080280d01bfbc808445001c00784525b401ec0801f0d003b148292080089b02d9a8803c080009701af7080140800425080059300bed9001e080309100052c801c080049d1a0d9c806c08006c5014b14809008004c100444c801a0af5ef500000880460837f5d000624806e080058f007460800608001073d652c802e7f6db800900800a3912dc0880a4301310004c0806791000c1880720ce81400d20d7c1001f4087444900003880ac08002830d01108086b4e0540028,
  0x80078b0077bc80fc0801d69000a0c8120080760f00997c832a0800c41013ca0802403dc7800400808c6f00bf8880200805b2500ed288082821c4c004a02d700006408244bd0002e8801aad0324000a334110005408002f52a685880183d750800120800da3194ed4801403990400160809deb00a560818c141df80084db858000180800e2f013350805a080020901adcc8014080041b0e857c800a02c760005008047cb001940825e0801c1900373c80700801d4b039da4828a0800565020a70800a0808e790027e480480643140044023af4001c0ea36c000e080096b1e421080cc0823fc90000e8840c0802ecd002a60801e8b749c000e084726f0001d88036084e14000a0801c27003828805c080166d0057108006064fdc002208005772c8500802c2ac74800461b756c00560804ea1000a90802e08016190648fc80120e6d90003c080aa5d003288801a0f104c00d8,
  0x190650003808013691d236083f4080041900ae48813267ddb40020080100305ee5c8054080076d004534800a09dadaf000018801e02a714002c08009f5298d2c8124080017b080039701bf6d016a0800d0108bfe880160801b6502d45c807e0802ce3002d0081ce170b2c00960802185014958806e080acab001fac8042039fb8006008004b100f958802e25c2cc00020ab741300000880a0218e9800082e97a8003004e6680006080089f286a74804208005dbc604a88030a42ee800169c7d0400145eec8c003a1d08500050318bf00064080042d0067c880e008001e703b46880c013abd801aa08009070060f483846d6d0c003a8888e800660801d390039e480267075c000400800137128340803008144250010e0801201b264006eb27ba000960801ef70024148016029478006c08002b31463d0800ccbe7880054080014b080035b00e4f1005a0ee62c0008,
  0x801c0900693482b8080f79d00049c80224db74000cc063408002a080015b4e438c804a080016f0f2740803a41f574003808001854104dc800617a6500018072760002a0815557001cfc803c080281f000ab4803472006c0006080169327fa208078087fd9500015080362c27c4000208013d909a000805808027c505f4308024c1b798002408500090000c0803c8c0d78007e08001a508001df0f6505005a0efad800c21317dc0004b4ae8400e0080169f00f28481c80806c55021914855e0827397000700800a01af640008029324001c08043cf009abc803e081563d000d488016020304006c0800101738ad48044902344001008004e10347ac80060b3f10001808002f5336fc080326200e4004208b121b000028807c0611a00024080ed79000168802008005573bde7880580801a23000ac880140800c110f9100801c36c948001e02df5400661a78400018,
  0x80510d005d0c800c080d7b10006fc806c08015c108d7d480260824d7b0000b08048080043f009ec080283d95f000180edcc0001208000df08000ef02e1dd00120976f8001408017bf0009b0807608008a5002004801402dc5c003421348c01020802fdd000510834209f4bc051608001750319e0803208d99f100001c80040fa38c000c07083c00440302fc00180803c89000b9c802408d256b00002c80347900a400ea080159b0d09208008080ce0b0087b0808a02dd34001208010f106666880360cdcadf000004804802d644000608007ed0547908072028b1c005e0803143007650805613832c003a3a3a100020080032b1f57f0804208275ef0002bc800a08001a3014988802ca6fd2000280800c833487b080d808005e700b9a080e002bf6001200267e0001608028db001764806c08006830dd034807a08006fb002ee88042080483d00cecc806c056ad4006a080329f074aa88302,
  0x4df464002408009ad00293c802a0800251008570802a01f624000c1af9ec0022080040f043a40800208001330224d48018083fbc30003748024081cc4f0000dc80160801ab9007cc8804808001a311b6f8801408090c1000fe0803a0824c2b000ccc84b008005d10049ec802a27f1f8000ed787cc00181812ec00280806f3d00bd0c80b60a0d709000010806c08001330243e8803c02c860004608154d900011480ce0807c37002098809009d388b0000088106155d84007209129e100004880380801e4d022748801e083150d00037c8006080a8c700677080540a948810000088006081dc5f0001548028080b8f700120c8018098236900000c8008081d197001a6c80fa62cad800c804fb58011e373b6c03ce0872d8b00013080c009fad0009a9ff21c002c08492850000ac80c6525238015ca9f580004c08001c908002cf020e99002408042c50295e0804808030cb0036f080bc0802a65057f5880360c25e40010,
  0x1ff380026085f8db00017c804011c78400060805171000f008018080122900fed080260806fa300142c800c333b44000433225c001a087c789000170804e4cfccc007002850c0018021e04003e0800fa3006f688136080001f0800071343cbd066239d9e8024c08087350002c0808208006bb00d2fc802a08001f30105d8804a08af3f3000044800a08000b308004490174c1004a0803067006f34802a09cdb3d00000880100233e800121feeac0006020358004e11a63c00020815f85000218801c080189b000ed0802402e18800207c72480030080009d3d3828801808040870009f88052080015b00dbfc801e3303a800084fa4c8004c082169d000ab0803e083a2790001cc80640802f83009f9c80620a3a0bf000008858c0802a1302faf0811a0722040302501ab8005a263464000420403c003c0802239004a7c80680800301080043f0094cd000646094800460801b2f008f7c8008,
  0x8cdfd9000084809c08010853d39148092c774b8007e080a6930073b4804e01e98000360800df31361bc8012080003b27e57080b402609802087c5df800c0b9cc280534080154319d8b0800e080022d88076c802a08002ab0242208036024bd40022080006508004ff02f371001a619f6c000408147910026c480aa081c4dd0001608070080215f004b008018021990001a080025f00c224801c0801843000e1c800e08000fb110078800a70872c00c8080d1d500430c80d2080009501ab00800c819038003008768d3000088800625483c001e0867b6b0000408078080137b195710802850d300000e01f4e40042029ba0000c2eb4b80136071b74027601aa900014babd28000c08004cf2f72f0806a0800409032c64805c5c94140066d9e4a800ba0a8de404800808eb1000cbc800c081005d0004cc8028080aefd00246c800c08008c3135f5480aa3e8510001c,
  0x854100036080099b0034ec80c805630c00fc08004a3006374801840bd3c00120800ae50048c880460800f5b015f3c8084097aaab00002480bc080b69f0027dc80303b324c00041b2bec003037238400204b95e4001c0a65840038083238700018480240946b400060808a490004d8801803ada8006c08001010800125013c710060080b3270004d0802a081f3cf00094c802803a944001e080124724c930809008000830800757032791015218f1ac00ba0403880088044aa804c805671800c2081422500109c8016334ba8003813a67800182ce558004608000df6cdb54803c0801d3500096c803808132eb000dfc807002fe14000217cb10001c08003050c18488024092eb0003e0cccf4001c08029d503e9648050b04fec0028080963500357c800c0800b0300704480140800a6724eb7c802acf8908009c16dfe0006a081139500024c806c,
  0x8045d9000b108092024e5c000420dd2c0020080030509b6cc8046080032b0268688014080f5db002350801c080135d00ad288014080151f028c7080a2081ee3500017c801c0800b931ba344806008000ef0487a480a80971ac00b05b726c005289db40003224e30c0034080096b007c44802a0871200060131be0002c02cbe802fe02b50c03c209def800160233c4004e0800d81136bc0802691b70c001c080016f0448748050400054000a08015490307f8803c0804f8100aad080c206ec8c001c080024160921c80260803121001a7880dc082715100063080020806c3501dd4480540813e0d00011c801e0c060800720827d2d0008e480a60801bf71e3348803008125090009188078cd29a8009e02902c00280801f39085f5c8032ca1728003c025300001814fd50002e0851c530001a4813808016b5001f7486601bfdbc000e07d228004c,
  0x8000f10195908012080150b0ee7dc802608000fb012d0080100800c0b002be08024080074505c328800247470400103eb824002a9f9a20001e08015830050dc806c14c60400720801609222dc8807acc9014004c08009250139d4821e0800d13435520830a703e24002605f200002e03917400680800ab59fdf0c804841dee400280802291006504802a080028d02e26080600800fe9014520802c0ad7abd000008806408003291206c0813e5eaf4c0032080025f150c208108081ec3d0002b0802808001070910808006080049345126c80320802e57007850807c066048000e084ec2f00004c800c0414ec002203e4600062080470f002e84802a0807277000ba8803a08019ed00e4248002080c8ed000470803c0800373011bd8804c080161b2f5800804a08007eb002a74845c02239402f808086f500056480c2bbc7c0005a1eb8f400220806713001b78800c0800043caa4908018080041b00ae008018,
  0x80b7c1001ac8804223b75c00286e7774001211c8200006084b52700020480300800f950026dc824608010b103e5c8802c0813b2f0000d0804808000250ae740803408011e700109880c6081ef170000b480321aa47800120cc3ac0048080230b1172cc803a080001308001d310cbc100200800b5d002a80802a18704c0006080013d080015b0171e10126080ae8b00217485c80863b1b000024800808000c5080020b0320150004060ce4002c12d27c00401bcabc000c0803ae500156c800e09039490000208004190548003c27a3e00020080430700166080040890ab10000a880028ca334015c3ed81400a0080028308002e3029ab50024280000308000717fc5cd0018080a247000cfc8068080157d02d674804e08002cf008ea8803a08006412bc23c80026e320000663e2e7c026a12eda002440802a730036d8828a8ab3440126142f28000a080326b0010bc80740812619002224805e3798c0005a23d39c004e,
  0x35df4c004608005d50108c0801a028cac00a60800059452040800208039a101d134806ab1bf28004808023f904ce788014040e70010e04a6b4000a048a8000a2868d94009e742700001e08004b1373dcc80a008000e308000e52675dd006e1f6d780016060a5c00308300f4003c08002e3008b74809014fc7c00620800f291975c0800a59184c0056087d0000d20260bc021608006530038b0820e74e02c00b4025efc0038086534004c01f98c0036906b28007e080018d0800251029875000e080df670009a0805808002efbe4e508008082d200052023c64002408013ed32568c80d4087a6400ea080146b02f338801e0c3959d000004801808174230020ec804608002bd329d008230364d200448043fb000560bc8f400340801837052074804408018671c94a480220800e75010890802408000fb080015d0c514900620800a63b745d48006,
  0xa4aa0003a9087fc000808f8533000064800a080a5d3000438805c0723700028082cd3b0000c080aabeabfc000a1a4828003808008ef003128828e0800b1b00279480a208057050113688538120e5800200adf38003a0800bb900254480720d9e00003808003050800623006b31001202d4fc00060495e0003c059668003c081485b0001f08028076da000183769b0003c35ef98000208ce7950000148022080015132247080247b1128000c0800dcd00639080d204f6bc00fc01fc74000807cf6c001208007b5002300805408017ff27d9d8804208eef4007803b98400b2080014b0c6d80805608000830800493030be5003c0800cb3002e348006024b30003a066f8400201f804c0030081b25300030480400800a8500b1b480ec080021d00d8bc81900801541016af4848e082252b0003b8800408086c30019e080840800c31593e688008080303b001598801e,
  0x8012b918392c8030113d74001e080096b0105e880a6080a12900642c80ce08005ad002bc085160800c2f0051ec80125854d000ea080100f116614811813956c007e080a6990013b0800cd99e18002027c7a8002e0800067080006d1700ad002ab311f80038025a7800aec29e2400ca7e247800181ad798000c08005a7002940806802bf900024080262907e838805408003290124008010892560001e087bc9500003c80662b060800260da584000404944c00240802e3f0a4fc4802c086ea1700019480a64addc800140800cb574e87080ee08007e120262c8636c40ff8020c08042f100239080340801e71025068800e0c56cc006a08023e3000e2880320801069028d74804e080550d000bc8801208068ef000ab480045c1b7c001a0cb8b8003008686a10001e8800419359000c00800923a64430803008015170703b0807808388a50003608014080089b0037b8800c,
  0x99da4000080802e01007010801601cd7c0002740d80006a08145df000e1c8054080263500ab9c807a0e7d3001800a5092b000010807208002dd065d44822e0f6d1002e20ce21a3000004801e0805c770027d0802a368fbc005e080080f014f40802408000171cb3a880363e5fd4001208010f31fe978801208001d3085494808608002ef080038f009d29003a022b6c000c0801d4b00159c813e080751f001b908048080006508001610f47a1005008004bd088e80804008029470cf00080b009116000120800e3b00803c808e08056b10011a080b00804283008c0080a0080052f005dc0833e08020b902275480cc080db6b003acc821a080271700a698800608003b90293f481920801a51082ed880122a390c002a79ae5000081ccc4000660801aa706cdcc80342cdce4002608004450f17c08040080993d0005408006080283f002ea4801201d43000240805cf9003e888080080180700c80880a2080052f52486c8046032fb8001a,
  0x8000e3142e48800c08071c3006ea080306f1980001e080013301a334801a70151000f008047890113908108024e60039c08193090007d8810008029f3001488801802db5800ba0801931001494808c080728f009fd4800a086154d0000d8806008005575278388108080059f13b8b88090080121f03c2288008073f28001e310b8c004e08008e100a1c080e808098f50006908168024ae0002034a06001ce081e8ff00158c80180dc61c00040843d2100005480c608001af059100802a08016f7000e04806005adec00a41206640048107adc007e01e20801a408001fd04b910808e0801ff30edf3c809209f8f2b000010805a09df3c001e080023b06a420805a080028108002ef012ca5002831ab44006e0800cb32456c0803c0804a410072f8803402f3a00044080037100fd888028080008901f1e8800c08023270cc33081f808000c108001370c090103600800b030017408090040da00020080404500d8208010,
  0x8ca1400520c13980012080103f0968ac800c08009ef32fe14804208022e1078fa88006080031d097b54802c08001fd00b5b480240802f05008ef4803660e47000645d4308003808025ab00e738809a0800a6100ebec804208009c7629c408014221d580024069eb00016080017b00d1dc805a0802f830020708006080ac7f00057c80740809c2b006a948012022dd8003c08016f90f18e0803a08001b702754c804e08373a90004508006081d61d0002c4800e08002570097d88282083555500008c8546083f1800cc0800fad00ab808018080b1d3000df080ca08000e966c4d4800c152ba4002065dc74000a080772d01a55080361bc39c002409c474000608117710000f0802001fc90004e08020e7006acc8004084fe7900024c80261db42000300800ac111da00800a0c33fc000c080378d03c08480120803b8106bdf080c636fb1c000c0800a39006414800c0800293035f04803008001fd01c5fc804e,
  0x440868008608003cb003d248054078b74002a08000bf3a8ef0800a14a564003208069650002f8802a08074b100f044800ca2bc740078342b2400a0080020b02baf4810a0800277080045d005b1900820802cad0037148086080015b0e5f2880180a56a9b0000088016089652900003c800c0803ec5003864801a084b30000a1faf640018142e9c0096080522700fa2080f65c07cc020a0800043080004906d1a10002081a61d000b8c800c081b4a300028480dc1a1bdc056c282e84009c080082700a57c800c3cfa3c001608001eb09ead8801a31249400be080067f42e088807228c7f4003c12c77400140803983001dd4801c02b7dc002608002831ad400808807e1b000080809caf000260807608008bf0fbd9c802c0800329080037701a1d50024aefed40016080249b0cd4e8801a0be707d00000480840e6ce4005a08011d7002d2880a2080159700d924817e08010fd35e848824e21f3940498,
  0x16c49401c4080107b026b9c803448e01c0012080001f080008b4bd099005a0c1a340008d8b5f4005e08012af05b878804e081f9c0194080cf6d0021c48132080034700d6608180030320002208001cf080078d00daf500060803215001ad08014080169f003668800a0803eef000894800896d064006ca614040034436344005a111810003c26d52800daa3708c0396088a39d000128808407ab70010201a9e40072080143b00141880160254ac0008080164f2add8c80829b27e800961bb3dc00200800dff1fd9b4810c1cdbd4005a080010d080018d056d310006230394003c0801a7b06f21c800e080035f015d90802e08042f1027bf4801a0800805002ce080c404693800780800dab7828c880206075280076368cc40014080653f0016e480280804d1b033144803e08604130000b8835e08aabc01fe08002d700e73080a408080c900317880d608003050c978c8012,
  0x57f44001899e87c0028638d5401d408009a31f977c81ca0806187000460800c1d6f38001c039b70003002e530001a21ad240058080166d05c4848006058e00000e08000432735b4803a08003a920fdf080d404686801960bdc9c02e408119e10004b48006048358001225ee84001c56e80c001e080025101a310801404242800645c5bc0005a0800be902010c82700304a400320805f35000ab8800a08000f10e6ebc8086316e2800060f5764000608004a90052308048080b9ef00058080161bba9c010208018770141f080420800a1373dc34803801c6e4005808034f10038ac8024080bc4100122480c21132a00106027bac003809a86f7000014801608006233901088084080012504f110801a17283400540ca645f00000481c829b10c011a080a1a5000d90800a04be7c003c080425b006f3c80f861bd7c001c,
  0x1a60bc003a663a38000c08157030001e0804ec33d74000608036e300d218806008000a302a0a880140803865014b9080940829e6d0000a8803cc0651001801cfb30027c0801da700df6882300801ca30058d88034080015d012b108084080085165f5f880305171880020080022300726880120814e61000ab4800a0801c2d146130802c080079d6ca2e88004080098900b1f0807a0800fd9000eec80360802f29000cb080a008002a10c5bb0828408041f30032a8800c08046cf0027b0802a2a08740024054ecc0070080046902e20c805c080024b02c44c805808002ab006edc800e05f650011e08268cd0000b483aa092260016e085fb0300019c809a08005e7161490800c0802f4501a658800c0807577001ce0801e08ca1c300002480021e7e20006a55d6c40090080009d0c1e0c80360806fb5002f4080140b0d5ad000008800a28e4740020290a7c00400800b7b03c3b4802608094e1000d7880460807ed30004148008,
  0x941f07000024804406e09c00b254b5500446087396100002c820808001f30bb80c80120801727095a30802608040db01ba6c80f408dd9ad000024819402bde400b80301d4004202352000506845800004085433d000048800c153c6000063ef4540012713370003e1929f4003c080063d0342748012080049d0370d8804c0814aa9000d8080b008001612e14e08012050074005e084f63d0002408006080052700789c800e19e51800521e5afc0026064cb800062b171c004067812c01b80805cf9000afc86060431e0008a080023b00db2c8066938540005a080020b02d5d4802e080819b009330803217085400820800e8f0cdb18804408000e31706c080664fb94c00160801e2b00f88880064f485c0002067318001c080130702460080361831ec00260280780078081723d000a28802206bebc001a08067510006e0805a,
  0x800dc733b7cc8132082e48f00007880cc08d840001e38273400301bb9c4001a0839d450003b080d81d42c0001e0800257635954803008032150006448100080011b01cfa4805006720400061ecea800289a7a48000e080090508b9c4801e08e929f000010804201b08c004c0801ab100b694804e08367f30006d8806e08087dd0006dc80c424681c03f2a4abb0042a080015d00c9cc803008004fd0aaf1c80200800fa102885c80dc0881cb500003c8018035a3c004208001b11b11108020984c100012080038f944fbc80300847989000034801e08004c10106108036082fd830000ec80305032b4009a231b10001401b118000408018c1223a4080062e66a4001a02da000018080bb4f0012d0801008a07690000f0801808070a5015780806e0805789015884803a080078b1dd750801408002410315c8807008014b7000d08808a0802f5700fd8c808c2838dc003a0810823001ab88036,
  0x80060701e0c4801662bbd8001e0841dad0000548006080005308003b9034ad100140800eef33074880045b37a0002402acd800d4097a500052080123700183c8006080099b0da7008078080003d04f830812e0c22b3700000481ae0801e4d0f7b18843a087290500007c80220800f0d14dc608042239b4400180890c400380800d010168f480240209a400340657cc00500801fe7004334802401c30c007808005d513c60c804008002831340dc801a0505400096989f240060125a440198100008b21cbd480060805e1b00c5488022093b65500000c8056047c180052081d47100021c8036021468001202874c004e0804b590037c8801889641800540800edb5b7b80802c083a169000308840e17eea40382169a8801080800de5048f78801408016070099508046080023b00ed84800608011c3016038802408022bd006ab08006080a72d007ecc802008281f50001248024532fac0010,
  0xbf0950003a081afed00105c800c0f10a4005c01a7dc00120800751963548810c080205100117080240800eb7010d28802408002f55346c080500800d03525760803610378c029e2535d8012c0812e2700312080920e351c00465c6f700020080013308db90801e080036d1dbeac805841b98c006804551401540931c9b00000c8120082be190000e48152096fc8003c0ba3b0001e0fe1dc000c07c1bc001c0ab48c002a2324d000480ada0000860c262400040800cb910cbb4801208003130092b8806641f07c009e080008308002a505fb41044a080023901828c80b409975400220806caf006480805c483dd8001004ae9800a20809287003d5c8006a773d8006808020e7085028801608010910067a48032566d08007c0800067080006d0330010104055ef8002e08000b308003cb015c3d003295a928006a2156c400c20801541015e20804e,
  0x80081502ee1880d4080063d052f7080e2080139f005dfc801e08000f10800107020df100320b20ac003c100003509e2dc8078910f3c001e27d738012c1810f000dc0c9108029c194c8000a006b6400032080585d00566c8052038928019210000673851dc814a06ee800050080710500d7e0801253a82c002a080ab4d0008f88042034dbc004008019330cca4480780800265013c4480060487f8001e2262b400d204a1a801b262e244001c7c374c00680ab32c00720802c0f0029c8800602203c00780afa2c01aa0800455004df880f4c6270001d00a8ee00010813fc0000e080031d00c694804047301c004208064150043e08036080030500633c818201b730000608001c1136a7480760bd2580032080191b003cc480dc03b154017a080220303fc7880300800067080024107b0a900b0080007f02d44881080810e80084,
  0x3813c00140807759002564803ca26bd400dc08001a500a16480860729280024087ce4700008082b8031690010808049df00040082f41a95a8012c06314000541a65280054041710000a080149f06780c80063cfe7000060803d190005ac80301ee694007a0800b893e3110800407c39800540ed0c0009c0800c2501cb788006164a8400a808000590cc294800c08027ef036cb4801e0a6c68007808013ff3bd498807e081d6ed0000b4803007e9e4001e1d5770000e080023bb03bfc803008032ad001b94803008168c50004ac80640b0244028402936c015a08009051c7bb082c008008692a6970801c4296180012080300108a9b4803608004810037388048043fc8002c0808e73000440807e080cb9f000cec802208000a34dbb008048080280704b0f08066080165500e0f480080800dd300c0bc801602b3c80012038f04005a0800b9b001b30800c,
  0x773ef8032a6b369402b4065d4c02bc0802417004c2c800206191000f00801223170f30802a08e815300001c80460803fdd00a6b0802c0845ecb0002c88024032f900004080023b009f7880023820fc00040802a6d05271c8014cc151c0030c6bb84001c08011ef0024cc803e483220006c09e04800ac0801421096cf08006080d62d000894801e01bb2800840800445075c6080b60801a3f0241fc803a413e8000b6039cf4001c0895440008ccd1440100ae24fc07a408021c1005fdc800803e414000a11a7e0006608005d508d324800e635968004c080015d018f60801408003fb005078809014864800640ba3300014080030124fb68809057b3d800ae08006b90d318c803cdd867c00100816a890000e4800c38c5d4000e08001510399a08024247318001e71dd9c000a0800257023b68802a08000c508001190139ed0024,
  0x4c2f94039a083f4ed0003008018025ef0005664ca5400189ad9d4006a01fb60006c08001bb00d2a8800665abac000e1ccba00088080004905e3b0805447f9e80062080085359284c80120805b49006f8080520802ccf00495c800e08e9c00022122b74007e0805dfd003a80804a080402500197c8108080287500148481f60801253001a1080560cb174002826bf7400a2080121d0016b0824c08001071fdf88830e31979c0012081cfd3000488801c08019ab000de08038080637d02191080065356c400840803653003ae48048be7f3c00300a2604001608006a30051008012087ad400060800c6d002790803c080022d007b18807a16f6fc006608064c1006178806008009891a2ec8804612aa1c0002080003d1eac588084139b40009c084bc6b000038801008087c50001c880185088a80036080170f00432c801e0800b9301d8508020080143b001c908004,
  0x66ba800060898a2f00007c804c0800e71005e14808601c82801060e202c00bc0801bd91c95c48022080003d07c020804808001af038c1080380519a004fe080011b63597480e80803d3f05de1c806e34a69800046f1950001a08008c32c6ec480160c975000b0083673d0000d080220806c7d002784803e0802a8b0536508094080d159006b88802a01a2a4005a08001cd080026900e581001a080503f00706c800c080018501c4ec808e027e28004480a850000a080020b027e7c814a080a691000a3884bc08001010789f080320afc6400241e5a8c00040800ef90094ec800808b0ac002449185400042fa0fc00060801ecb0108f0801a080021d0157c48046080022d055110815c080fc9700595881d62f0e6c0024c4388c003408777e900003c800802e904000607b0e0001208003ad010f9480600800f25001184802e080416b0013e08060080019907f260800e08000a3080015b1ac0150288,
  0x38988001e080079d003b34800206dfd800360800a970b4d9c809a08169e10002b880380800b6f072ff880580817a13002598805601c5c40006cf9fb000460a061400683ae7cc002407eb14007208024290017c880b808001af70a83881b80800397144e18807808fb4800100801fbb0253f8801e06027c005a9a5078000617e4c400aa26927800400800745005ec8803208016150017e48040080082901857c800208010fd06ae80802e0800841010d4c80120800359231600807405c4c8006c11fa40009c258e18020808038ff01255883fe0802c2300178480181c48fc0040080752500035480028a0f98004004b9780050320428001c08002e344d750800208080a5000724805a0800c6d00c4588018080349100edc8802808002d7021618800c08000ad07dfa0804802f610011a04c8e400420ac2d801ec081ed730001808008085cb13000050800c,
  0x8008e1024324800e080003d080013d149e0100107510200036085f407000054802608002dd54467880ee3441e4002c04832c0078080016f0800175025dcd00042357f401c2157f38002c07aaa0003008000430501408090080312101d6608078b23c100036323f54000c08071ef000c94807209ff68021c0217900180081e313001a5080160805bf3000744802c0800d79008eac806a0809f7d008778805a08059b3000474809808040bd00e1ec81020801723068a10803608004bd4afb6c806004165400820801655020b20801e04b384007208011c304ba808012080007f02ea4c806c4fd9f4019e080580f00391880366407ac001a0801357000d7880128cc3e4007e0fc8180042080019906181c805a06d0f0003a32eecc0024871ac400540800c6d00fa2c80d40801807017dd4805e228f4801ec0800d3d03039082e8080118d0d66e0814602c7040030080f0bb00028c8046,
  0x811e6f0036cc8066080023b975f1880080db8d8000405031000320800b1106c20c800608000e908002090235c10046051ec4000c,
]

theorem S0 : RSFrame.seg 52999705000000 52999705997326 0x410400000110500114000114110514514414454554545504545545151555515555554555555554155555555545555555555555555555555555555555155555554505545555555555555555555514555555555555555555555555555555555555554555555555555555555551555555555554555555555555555555555555555555555555555555555555555515555555555515515555555555554555555555555555555555555555555555555555555555555545555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999704991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52999705000000 52999706000000 52999705997326 0x410400000110500114000114110514514414454554545504545545151555515555554555555554155555555545555555555555555555555555555555155555554505545555555555555555555514555555555555555555555555555555555555554555555555555555555551555555555554555555555555555555555555555555555555555555555555555515555555555515515555555555554555555555555555555555555555555555555555555555555545555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999705 * 1000000 ≤ n → n < 52999706 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999705000000 52999704991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999705 <= b) (hhi : b < 52999706) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999705 52999706 RSData.cov b hb hlo hhi
