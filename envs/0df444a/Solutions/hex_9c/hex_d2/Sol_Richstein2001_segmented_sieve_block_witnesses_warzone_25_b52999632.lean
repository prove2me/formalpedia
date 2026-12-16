-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999632
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:47.852584+00:00
-- url     : https://prove2.me/submissions/2305f1cf-8621-4750-ba19-a341b1cf3ac4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999632. Every even n in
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
  0x22d6ac002a08010fd0019f8802a082178100018c801a0800107423a1080a083be90002a08054a90002dc82100802e3f005c1c820c0c211c001c094a7c0008080187d017e1c80768eda9000241937e8019a081c04500025c8022080016f00c81080020ad4bc0016080026900b34080022f129c001c080055700a314805003b93c006c080ca73000b2c800a22003800260a6f3400a61a7060031a08045d9000fac80a6173e20026603caac013601c3c802783b8c88000c3a4360000a0804d8301d244803e0800f47025510802e01b3b40030080166d001a1c801a0b52e000100803a8702c1008008086f1b5000130801008034f10104708014080edd90002c8804228607c00761a81e800605f977800320800823807e5480400ca284000e05b16800160800a6706db248042100001715e208801e0804a3900cbac800e08004cd143170963c,
  0x3fe20c000601aec0000c024d880058124ae8001808026dd00cac8800602c004003e082f0f50001408072226ea4000a08030d706a90880380805d47000938802a0c8bcb30000048046080141b044ec88006080044900c9e4800c080006d1b96e48068223fdc00dc0846ceb00018c80c803ff1c016c846f3c01263bd3180120cf2ad8006608001d31b7c148006ab40800174080051106a338809608000b301f4648234080724300644480780802513016d1c804a09578000cc3a53e80030080690d00048880180800377031d388010d537980014080024100889080c00814545000290801e2899dc00f605567802d60e4cec00d60800821008f10800e62140400de0808e7300060880280911c9700001880cc0fb550000e062d1c006a02112000360dca94005c1c0ce401120831ddb000288819a080664d008594801e083e917000598808e,
  0x1ec6fc01200800b2901bfcc8144080187100a0a4804e08027c50aa550804a062d94000408024410222fc804a080001f206f00809409922800680816763000bf8802860d81802120802b27029e2480300a2c5c004208290650001108024324418002eb816f4004a080102514235880609a1b1800940802a4f00bf10821e0fa58c0346041e080122022c9c001e080050351a768800a09e1d1700000c800c0807fed000dd480182c6afc00141e637c00cc08e296f00004c80340d139400081ae7b4000402355c00623c1798008408027950102a080a80800bcf1247b0800a199fec008008092cb0022648016080003d03cc3080361e07ec002408008290d11b480bc0cb2cc00e80d965c0014047dc4002202a3d800080807133001718803c083f60001c080023912acc8813413d14005c26e007c006208089c30024b88156,
  0x35c23c00880800107038ab48038080d6870012ac801e0800e5d007a8080460800d3f03986480980802221000af4802e109188013832a52800cc0800e572362e083fc041a4800444457200070080187f02f70080ea0945cc0054bc103c003e080e83d0038f8802e080899500fc6c802c07dbdc00363b66a80072081bc85000c8c801c0800347064f8c8062086608002401c3c000d802fcb000280801105026ac0802017af8000300514a00030080064900464080e808038d5025710810403e4b801d82a8d7800ba367ac4011001a89c02ca0804d5100133081080800d0100650080347c5858001808003010125b880620c6b5c3000004801c9498b40026c9ce600028080e0f3000cf0800625ad6c0044080036d0800397009195001c080094f088af4800208025cf00220080e8094710006808009233e30e08130047d0001046072b800b2,
  0x83fe0001611217c000c12c444000e08000c110a6c080825a564c00200bf2fc0058084afb10000fc8042022248008c0367d0009a077f1c00540800a1f05063480ba01c0e0004201ed8c0006395670001e081758100099c806e7a2498004008016d3001b1880180800a571039f8804a0335fc00480802e970007b4805a35db90000a083e61d0000548012a636380050082332d000ff8802a0802b3d04da64802898dd1400060800d8b07eb58803e01dc3c01540800265080035f013bfd069208810ef00002080246ac68800180575c800120f0d6c001608008db001a2881082d4668001a0811b31000f34800a08006530252c080960804531001b2480180e2d04000e029678000c07bd70003a0800b57002ff4809e08000171450008012080081547efe4808208000fb080015b013909006e084f3790002548046080137b07ba50805408032c90580688146,
  0x1febf8000408010e70403e0802a0800329039c9c807a080221b03dd188142080061f00999c80561c130801360d401c00b4488d8400260841dad000238808224222c002c08020890a8e3c804803443c00103930b4000e226e2000942cf0b80116080bd17002c9c82083db594031e0803fd300ad4080481d7f900002a7f5dc008a0c33e8000c08007c90062008088081590700183080500801ebb0013f0800a080b2c000e0810d0f001120807e0873e7100004480600800ec31068c4803c080121d00ec9c80460808ef7005a60800608183b3001644804e0852825000048800208009070717dc809ac2958000f84561d001ae09c06c005608014b1011138804829a5680072229eac05580274cc012c080739f008e7c801608000adca3ce0806802a29000340800cfb238bd8800c080009509b1f080660803635036594805a080091d0b66108018080b5af006de08020,
  0x803ba7016d60804c1c7778006805c978003408201fd000690803608001df04710c80742e930c00c011076400d004bf3c017c5f8dcc024416137c03ce2375c000821929e4001e0805149000300801e080640300b5ec801218ada0001e0843beb00041480800800b2d0292fc8018648c4c00221bb7300018329640004e32c814003c080006114aec4800265570800a208003a10a3a3c8012ba08c00012af71340048506e1c00c00800cb527a58c804024e7fc004a052fe800120803ad5015c5c80e40800bf5001574812c0808bff0040b4816c47cff4007a08000d30280a881a2d6ec24006208026050a6d6081120800fb50b2b0c836c0803b7b0040ec803c088df910000b480323d0d38000c0800a7f00c5908016084f29b0001ec8096080055d030eb880a4dd6b100010080022300aa7080140f4eb8005808000e501de688098,
  0xdb82c0042080697101d948807c06e3a001b808005b30882d082100d7ab0001c08066eb021a988008054f98002208056330005ac80a2921b4000360fa434005402a2040080080ffd9002cec823a08d850500002880480fb78800e8913c38008a50ba940008025b5c01f80c6e72500000480100298ec000e0802ce1006e38801c082644d000750804e668eec005a180000b9cbd008014080064166f8c880400800481026208806e0800fd32f9804808a6d39d800461b5f04000c0800bdd010c148042080001f080005915aa4100f20816d7b0000c482a008253d500108482ac0806b390022cc8010ab9324004408033a300089c806a07d6e8005408000130e4720800602e83c000c08271010000b480500800c8900125c803409e86bd00000c809c0807ded01164c802a05de5800180803605000b2880ae1980e4000c0242ac00fe080162500648880180813643002a28803c,
  0xdf9380014672250002408009eb0378c8802e080303b0023f4802cae20e40006080058111db78801e0801b2f00b3448018080017501022c80d6080101f02ed70801408b1d8000a0801a23000f9c811616c26801a40800f4f01d42080f008000b544200080de08002c510fd8485520801421042ca080be404e2c0012080baf1000600800c08026cb0147788056044cb40040116d6c005008005e70097248054080783d00195480700afe9c001208000532296508018081e400024080385306e4a8800c08013c3008ca080661471bc000c7218b4001e08000c5389c40804a081165d003f74814e0366900026080062b027344802a042790001c081230b0003488044bd5f3000fc086e48002a0803275000c6480164361e8007812172800f01199e8001a080076d07d21c8004080d99100015c80360a7dc001220800aab017ce481360800047080009db35b3100fc080097701cea880fe,
  0x8004ff131c9480a2083c2630000a8858a08002dd00786480c0080061f011d94800c080077901367c801cbe214400241fe8c4001a024a48002810001a30209e88008080903700389880340800db7003060800646c0bc002a96c9c00012080017f08001df017ebd001205a2e8008c08003130670a080248c3d08009009d1f8000605971400dc0800b6507190480300800a9f6ba0b4803c080010d0fdfec80380800ae500169c80520800971c159a88012080030500ee44801a1609300004026e3800960808a3500bfc4813808001b10ba48c82c011519c0256080004304d160802a0836dd90000cc814a08391d50005e8807203945c006e02f048003c08003f1039280807201c904000608010a5184990803c4fabb800420818181001ec4803a9992a00030080018d0111c080500800e8f108a60804e02aa8400180c58a3d000004801208043a90077b0804e0453d40022080143b017550803c,
  0x4b840400ba08f39001fc08025190057488054039570001e0804d65002f348096979d58001416b0a000640800b29003e88804204b24c003c34cadc000c08000c701a9dc80020800aab004000802a038fe400ae01ded00010080041b034950804a748b040046044a300068086d99f000040801c08033a100a668800808003290238d8802208004eb43814480960800e5700d66884262a1a64006801d47c00720808ac70006e8801675bcf4004a2cf7f8005a7ca3ec01da0813d2d0000e081ec100006d113ae880c6151aa400520802e9d0027a880321aed7400040800059080032b042a15002a0a0fc80050b93cc8003a080022d2650bc80060bc5380068080079d790688801e0806c9b01970c806608018850ba0e0801c0858a8001808003971e97c8806e02329c00120584080028704a18009e326b0c019e080065500c29080b2,
  0x1f0994001208002410082008034081d5750014b88006080040901104c800608000890fa980800e08049e700098c80785cee4c001e080686b01b93880040800269013d10803214957c000ca4f65401021721f00016080102100711c81b20800949077e6080f4080047f00d578817404437000080bf440000a03fc24005606d18000182132f0005a0fbda40042033178004608008bd0ac1f482ac01b90c01c8080042d006b6480420800d0109102080380827343000b9080288afde000120801349014a84800e0de5e0000c080144d001e08806c60c5f00010080059f035670801adbbc7400760811b67002c7080020c8b0350000048054080c06500a7b4800497db5c004808000a701fa1c801a0c79e800d6080083f0779f480ec080473900256c801e100010d126d58835a0435a4001e0344780162080f2f9002384801208000b30800233177fa1002a4f5afc0084,
  0x802e6f001e94804608032630091f8801e08d4d9d000054802c020c84000c0803457009434801c086257300024c80840801a890014dc802605e820000c080468d024298806685f34c003a080010d00f9d88018080033d1e3678801e13b5f4017601e290008809b3a0015e080018d03925480dc59016c00ba0404e8013a08a64db00005c80ee0802f0b004098820003747800880801a93000bb880180819189000f48801e0800edb15e46c8008085647900002c80a806b1d400e808010f300bcdc804414524400b20800b47330750800204af24003a2941c8000c080020b03930080480222f0003202d18400161a0160000e0804511052a8c810814b97c00d80800b2300d9dc82f8080bedb000f6c83c6bd979801403b69f800220800fd119d63480560814f810000f880600800db7013da8800a96a9740048076e0c0024089682900009c802a14d9a8007a,
  0x1d8be000061a75a4001e231c6800240809e5f001930800a02b1ac009c3117e400a808001b7008664801a022c00010c06f6d8004801f1880086080021d0f5ad480a0399da400363785a0001a92fbcc0066081b8330019a080040800da301f1e880060800ac17db98c80021c7f38008ea19e8c00620800e59453a2881d80806341000858805408001cf047910800e082afb300013c806c0809b59000b2c804608001af044610814412e928010809ecff5000018808c2e1ea000b40fba38003c0800223080040901f641004608000bf0354cc8006bdbf88042c5573d0005a2bb7740002ac1888005a08007b526d9a4807e83d35800846383e0006408032590246488008080017b0800359013ad9001e4eea1c00540964b8700001c8088080052900a2e4802a08035090069c084ac081bb090000f8802402dd60000a0800419218e5c80080800095080010d20c805000c,
  0xcbf27000040bb12800ba0801da700a1dc8056bd3008002808148d3000f788044039fb00010080009554bd908056081ca8d0006f480360803805000448805e080015100efdc80ce0b330000180805633006070800a9e99ac0020081048d001694800c0800623009494802a080aefd000650804c080036d1416a8807208687f7000204810a01d38001ec0806c5501d4c8817e0c2fac001a06ffb800cc08006bb00cd60800408054b3010f08804a0805ced0005a480063464c8001608000351ec42c80841a3f1c00780801bf713a6ac8042080230900d0b080fc08019510109c8802012aaa800100800cb344f98880c001d358004408002e700d970803c1a1bf80088a095780042088636500003c80320804c010035c08046080042700f8ac804e780a98011a141dec01880800515004504819802614c0354081638b00112c801e05da40006a0804283001a648002080065b1769488084,
  0x801279032d6c809007b0cc0042080047fd6a32880c84f7c0801da080351700cafc80460800bb909dfc88012358be40020080015b019774830cbdbc14046827a7a40046028320000c0800083053b08801211ff94000e080007f177ce8801005f6b8000c07be70002067451001326882ec009a0fa8780030073f98001411b2b0001604fdac001e089b183000018801e08001c902b01480380c2a74001c080015b022ecc8006080003b080014b0608590042080529302097c802a0800d2b0bf6408096080042d11e0bc801a8d0b6000042346a8002a080169700fda4802cbe55fc002e1cc11000140801f85005428807608022db00bae480a20407e8003208001cd00efbc80040800737820fa4806608005c903cb40801e04acf4002a080561702bf5080e4083155300007884d00b53d2500000881ea080422300192c800610c00800540835f0b0006c08098,
  0xd5299c01f60239a0038008069c5000ee0824a02ebfc007e12a4d00002506924001c0811fab0001a480626e0950000a080082700d194800e5474e0001e080025900a9048024d7098c005208001910313f88032033f2c00583630fc000e080b17f001a988060080012508fa68800a5190fc002c0d2a24001608003a10832508036080bce100051c800608001670104b8815203da4400d802596c000c0a2a6c004808038c900052c802808397e50000cc806c0803ae10071ac80c6080023b0c9828814c0ec59003b403084802460802777002044814e059b2000aa080108701ae9c80040b24c40006233a78007ebea2bc0018081131d00165c801a08000650800337086b7900360800dfd4d102c803c5badac00b408017bf019a9c801e080170f0055708018080238f10b6a0804008075a1007c208006042a44004253f73000120467340060,
  0x801d1b02aec4832a080013300edd8801a08034a50004f480820800059080011b2835f1000e893c3c000c098b72f000014800408001bb7c30a4803803eabc000c0801ca502eb5c8064064c5c0042080359b00948080e0083eef7000040802e1047b403922b24c0002a0855a09000124802e080009d080010f01f591005008000e30179308004461f880006080d9eb0004748072081205f00055880920800d554c78f4803c02ce0c00960700d004b00800a131f3330801c1e9b58001808007510c0b8880020800449024794804663fbe8002408048590028508014080129700eee880160e7ce4001408006d902869c80280800e8f18b37c80240801c8d00096c800631347000120a18c2900000c8012080020b2e4c588068080089f04b218805e07f3a400145a17a400ca08014e319c260802608140f3001ffc8034080398b00369c804e0800d0302a270801e08053f300578480244791b400920549e800a801e6c80066,
  0x8003fb08004a300a4810064922d88003808007f7003568802401c300001008000e30587a080b6032ccc0160080008901ca64804a050da0007c0801e89003078809c0a4eb000480800469004920806808149a700179080d8ce1b20002a0803a6700059c81ba08030df002478808c022400015c1f0d48012c01dd1000245a9c38009c1155b0015c057ed8000abb80cc00060806ff7012e28804808000df521ef880aa080035f01b1fc810e1f9438004008009e30b1a38807e08001f301da24808a13f69800360800029080038b1d541d00960803d75000450806608037ab000414805608004d501a88880042e9a1000ec08149a500011880dc080008301f0e0836e13df0c005a281990005a08013ff0035748046109d10004808000250a8c00802a080662900296480320805f95002728801c08345bf000690802a080137b005b8c80660801885099b7080241fc27800685de6f8005e,
  0x800c4100692880b20800ce50784a4800608007ed010818810e06dfa40158bf9b9401c62677e0008a08006c501faf480b60800053080046305702100100807895009b40803c0808e01002ec88032080329f00406c804608538ab0001f8842615093c0008c4b43c005a86a0e800280802c090858d8802403e07000804958b0002e0800517015abc803802c41c0030080da090024c4801008005f30071c4800c06543c002c080023b49f3e4804c0802acd03b4fc8026471470002e04ec6c004a8b19e000600803865000da080120800a2100304c803c56717c0042866e40001ea84ad4001e0800dfd0070d880165c754c006e080015b21d04082da0dbbdc02ba081aa910000e8800c14f780009408111790012788108080148d0fa30882400800287011088800c0802eb10339f0800e2fd644001008008db002634800864ff4c000c01d894004e022f700018,
  0x2cb8000260804cfd0021ac825802d80c001e0800f17032f788004082fe3f000840803c0801271001308806814637800fc0804369002800801c1998480054aa2c2000204764a001c006cba0005c0849f8700005880287bb658001808004e1024f788048080003b08000ad0a30990012080024b326fc4831806507c00b4cc987c000208518570000b881a405ae90021a080013d06596481528e6cb8002a080093509f4ac801c21855c002020acec00c608007c900a3608006bd63ec008a08005154a9e40801cc95bf8003c1b61b0000c0800f67007f38801e250fd4001a08021d7009d78807e2c080c001c087f303000024802603bf38005a03497c00280803d37012e9480500c937400660808b5d0001a8815c080040f1806a080780806f4d01b8f08126080064701ed1c80060cf9680004aac7900012b10b7c005a024e880008,
  0x12dbdc006c02a214005a0802d3b0151f081cc08023630006d8802473d850000e0814765000a24804c08964990000cc81080800985006a7480e40800e590041dc806e4cd3080018087b46100003880364a1d540022beb55800fc07de50003608002dd64ca04804208045bb0009c08024080005908002ab0394690008080d48900042880460800269021294807431447c004c07899c000e42ab400022080ca69007074816208001bb00850880b6d7b03402bc095364001808121f70039b4802a0800e270687908044076cb8002e0845ea1000264801402d19c006c081336900078480f607700002c20d416c00540800c89066384800c080059506aa0480140804fff001b4480780df444002a080143301a99080a80c8500004e08008dd9ea78482040800ed5005d64801c0eeac40008cd1edc007208e2e71000010801c08013ed00a9c880060aee4c002a0826a010007f8800c,
  0x8121210001a8822c08001150113a08036386cdc00120ed9f0004202379c002c0800665004184825608263b900007882a219fc240054080a3e7000b5c80460801949001350801e0813ea1003234801a08001a5010160801c080a37b000798808408001f303b760801408002332e46a880a801bec8019808f45801540800313054ab080aa0801997008e1c801813034c0012080be07001f888016036ffc0068080fa3f0005548016080384b0052808032090ca400ca08016a9004488801e36837c000c08695f3000234802408001910321cc800e080aaab0006508030019f900070123a500012080193100399c817002899c03345e194c0048080f6790008c4804408050e3010d9c80d60815a55000120805a0837b0700077480300591e400ce080597b0143b0802211fd0c002a0671e8004e1e4cec0012454818002c080366d012b0080601f93c00036080edd7003464803c,
  0x4a3fc0010040efc00620801aa7000880800a083af9f00005480b608001f367a200821408aff7b0000a88006080835d0010ec8006a1d540002c080184d00d858803496c30000801ad8000052dbe21401045388ec012608d714100005880760815e59000c0c8014032d1402560823cab000d9881e8080417b0034d880040802bf308efb0801208008bf001cd48002086d98b000158802a19426c001208001197963d080120800d8d06d574802208040f7003f18801803880801860800a6f00d254806e080183517be1083300801181008c90803a2a3a44005a46b46800660801079006c9c800607d550002a080052f00e30481340802c8703ee04800408017631504d4801e080135d00f33080560b020c003608010690029d88064080007f08000e93069f1013435db98007008000a7044c88801a0807a9b00913c801c080144500cc54802a1a2ea80014088220002208002e31dbfbc801e0800065080017f04c9210014,
  0x8007db02825c80c60801d3500477884e001df3800960c72a400040800b5100a9bc802c080016108001e7047b7d000408022910094bc801e217d88000c10ba50004296b43c004e05f3d0000223d9bc005e0800089050bb080062c013c001e1d19d800a803205800188b8b88002028a9680082061374014608025f90167d881de08003a132721c8002080044900c238800a080719500396c801e082aaa9000168808a0446f4001a0804b43000d408012080136d02d364808240e6780014158cf0005a4ab24c020801bc0c0212282cc800160824a5b000264807e4fdee000080801fff000e90800402a16800a20e66ac00323b5760005a080399100e374802408002510e9aac816008000ad2235fc8296110f78000a031b0c001408442b50002b480280816c630002048006080018d00e6a080120b95ec02ae5d7360001e,
  0x802653000b208066037ec400306f87340010028b3c0134c4c12c013608127fd003780805007f16000422ece0402be080b4e30087a0801e0802d710037dc80120800925005f80804c08023bf029988802408005ab5780a0803608004d5027774804ec55cc80044082957b0003708082080016101af7c803601fe60006e08026d500a24c831201f22000546dd3f80046080006d5ca90c8056080020b01e14080f008632a10000a08120130d20000408002f500d93880420801271004d34802408004a334008c803601e720003c086e10d00010880140773c000160275c400180808d3700582c807208001c9274c80800616547400a80845f400020bd3e0003a08008e906ff3c8056080575f00e30080401ced800062080352d008f0c803a08000b32e6f68802c0806647001490804608396e900005480620802e25072920803a10e48c0320025f3400161f98c000fe,
  0x57d7800360815871000d4c844a0a04d67000008838291fc44003c0801583003f0c801808006fd116f04803608000b501b87080d4199e98001602b404005001e52c00240800239080029501e2a5006404f374002408002bd054b7c80c2bd12a00048080782b0050f0801e08400cd0004248064668c9400140800e8f07a864804809d6e400ee49a7780062080501d0005d48082080041b1424708018314dc0002416ccf8002a0935ae500003c8012080013901cc80804a30c65c0060084b13700005c802a01fa18003c0800ad9878b6086a60800a130057fc81640ab74c004096768c00064b5940002c0810b5f000f388042086b4af0000c4802a09b2d00064baa158002c0269f0000a0800cf70014ac800e08002d7005cc080220807f4b0001ec808408004cf01b96c807e0801181000f788138080031d01a178800c11a450001408006b9007598804208ef3c30000148012,
  0x8700b100004080284131300038080774b008d8080600803d6f004fc0806c17ee38004e080d103000ba480300802669003374810008067270050c4858a0835b4f000068801c802e60003c080026b23ad988008a73e7800400800cb9180fa8802a45ef4c00bc0800cf165fc44800c87610c029e0801c130d846880600800565056388800c0804513001da08002080094d93c55c80540bdea4003c080393d056714800a344d48000e026d1c0012c05d28000a0800b930e20a4804831659c001a0689300028080030102460081aa084878b00018c80860805a1100116084f608010210ce64c8038115d7400060800e2f007648801e08037ab02b3cc8052091cee5000018802008033a1031e58801008011fb38b3c8801808001df035b08801e0800a3d0032ac8026acd6c000a608036af01034480866a2cb8001e0b3ef4002ed97eb0007a12265400220802da9018a08803088b10800f8,
  0x803c01004178801693fd74001e080111517cca080b401efa8009e335c5c003a280788000e08053e900325480c0022bbc00580dc2fc02e40f9bec01180a203c008a08003b373e510806e08039fb01d45c803a080009d6065a081622dfbdc0044054a240012265cd000060c8e84001c07d3640012031f380008080eea3000e688048080ff49000cf8800c0800c0b082d90804607599c00327b69e00024080014b00fec880ac080023901cd40808c3120b8003a051f0c002a080017b010c208072cb2c5c009e08000bf64d3c080dc0803275015af8810208021b500aadc834a2979b000c40800df32ca9d882720807e0100601c804c09c84c0036151500000ea87d7400660803d750009888046080038f16e3248026080bef3000c40805e5a51e4002a08004a91cfef0808608003130ffb74802208000df080051701182100380800ed11bd6108018,
  0x112ca8000aaeeeec00321d549000b208000c513527c80fe838870007c080010d041568800c0866a570001e0800c080004308494880a808009ad002f58801e022a4c000805596c003c021194031206c3b0021a0801f91000c9c80140aaa44000a59e6e0001a4abfcc007c080586d00485480120835d370000f080148d92a800820800139080021d01728d00264456e8009a3a731c006008051f70005c480f208004a9003d408096080009d5010f480ac202cec003898c3cc0006080d2e3001240801806779001cc09c3a8005a087984000c0a3a34054e08000bf062710802a25a864005e08000c763378080a40800167010e588004742e90001e08033fd005fac803205b4300012080031d0800617008085000c0ccdb4007608021c705386880980800293006b3880107004e800a20814a3500074480120804787001ad080560801253003134807e,
  0x8863110000b0801c08c52bd000018803c0330c0004208003012f508c80021ade98006602a43400521df3b800600811563000348804a4a0744006acc1320000e0561dc00b4352f9c002e614f40006e080038f2edbdc816001f9a400ce08088cf009898834019d2c8042c08002ab009210800e080bef9002f8c802e0c7c0800480800c0b015a688054081e731000300801aa6633c0054c8c4dc004018fc0c002c0809c7f003dfc802408000e3101b1c800a0801ecb0133b080061d8efc0018861414000208026c9006b30800c892f58000c0800df3003c808154080c09b0005e8807e1c659c0080069e2c00280801afb12b79c801e06669000d201f44c00500c00140090080095900770c80f60de200003c08eceb5000038809cd4f15000280800edb03f000803002eb60002a08009e38b701c83f00800745006b048032,
  0x80fd2b000f4c803c02abec00100800c910129b48036080009505c880801a15aa5c0028094ac1900000c806c08047e1045744853c40bd9c01ea01dd7801040800883811d308058080110b163320802a16acdc000c080010108002b301673500120803fdd016dd0800c08004cf005748804a080016f08002e700f7ad0010391d1c00180810e7f0000e480360800e2f006d98808c3d733000420229dc0006080002b080006d11d98100180800ed5016bb0801e066c04003c08078bf008974802a0ec018005a09c05df000014803a289b6000320802441026bf480dc0898b790000848066080061700a48880b6049e64000c080968f0001fc81d4086887500019480c60807a59004d80853e0805b0f0088148048d1f964005a080065b07bcc0801e0818df10021e480906600cc00020800cbb26d4a08072080952700040c806408007cd1ad48c802c021f0400720800a7f004bf8801c080024b16ecc0802a24cb94002a0800049080009704fff90014,
  0x8021490026b8833c0864a810000608050948200001e0e747c000a02109000200806b3900a4f0800a08a4b9f0000e480900800ae7b6fc1c80020800a3d0652e8808240a9ac003e08182b1002528801c34ff8000120877e8d00002480fe4b0220006403cb880038080108500428880280802e0d000a68801a080cd31000d2480728047c000720be1b4b000004800c08003c701439c801e024c88001c077a3003540800727026538827217d004001203e920000c019e380012080531d012d348006102f080040080010102df48803e19a5b400400800883063564801a054e980054080048b03ce00801807df90007008000292094f08242022f64000a0835cad0005e8804808001d3045b2880b608af2dd00003481780800e210d4eec80f2352a78000c0803e090037d080240801d7b000d1880220ee824000208389930001a0802408c93800700995731000018801a,
  0x1590ac007609c360027e78b29c009aa8033000ce34a27c0108da38b400460aa418007a03e62400100800b8d001464802c080263500200c80360800e6b49fbe080040832c80032047f8c001c08013270028148002029cf8005208010bb052cbc804208008bf088770806e081ee1d0001cc8076080058f0051d880e60806c770090948106023370040a083a7ed0000d480940d3e9c00fc0a4c94008a0806c830002e882ba080704f012494800c08210b30000ec800687581000160814dc7000b0480120249c00054080bcb70004f8802004c49800420800125080052700e5c5000c08001390394e480120802a010ae4e880940800da301e27080380802135007f008030cc48a0003a0803ebf0003fc803201ed48003c083c94d00005080524743cc0012080065541aca880540890a000144ca64800120800a490c23ec802aa6a9c0005e0822ae10005ac84b6,
  0x824dc30009fc81b8080affd00b08c8366281e30026808000a7098a60809208038d5046fcc8022080425b001cf8800608068450003e4800e484eb0005a0808ce3012754800c047cfc0046080244d02a0a88030084e0170002b8802a02c484005a08011a70e2b30800234ad2c00a808032e900652c808265c6880002c46cac002e01b0d8003e28e40c003c04ea34030a03f3f0024862edc002c2080621700b99480ec2ec094001e04f598006008089570007a8802a0fe58400421a84f00070048f30009008000d3993d5080360227640038b9403400301585f400281c6bcc00480809a8b0004a4804204cb30001e092f76f00003c800e080017509fd2880100800097035b38801e3fb484011603eef00070081580f0000f0808a080188f06fe4c804208002cf00cdf881dc0877dd90000a08070081177f000c0081d4310a8801a6,
  0x82b2f7000568821c0248f00226125ff400d2080cb0500174081760a9c1c02d008050ed00493c80420806e150023b0800c073988000a08060f5009024803c080a8970001a4802a083a3190000a8801e89946c000c6510540014360e24002e0800509004560806c081efdf00013880ae970a340002203018004208099ad00017c8022281be00050080c41f0004c0804008000f10114c0801a06e174035801cb240012045198003c021240001808008e11bb790801208002bd010b6c80440819729000dc481f6080a3e700331880cc1cf56000780850eff000030802c0822b8009a08038570399b48014083c540060082b169000094808e08001a300c8a080ae08000d30361bc8008080078b08860c802408012bf05122c80106329ac001a08002d703bd08800c080008308000e9021f41003c0a8f2800b40762e000423e0f14005408059b1013afc804608019b1014478801e,
  0x8009230033b48024278eec000220b5e80004080026913c44080780801b05001650801e081237f002e74802c080032923a374805e0295800006062d6c008c0818cdf001f0c8054147cbc00244b401c003408113db0040ec80306d3b54014a08024dd0475b0810e080038b0a1f34800c3d4ab4000e080481903a3c080e40850d91000068801008007e10bc17880560804cf300031c80061d2d60004801a0f0006c15b91801fe01e9ec03180d348401c808005a700ceec80060809b35002cf0803a098879b000024801a358868002e080015d0482ac806c3800003d3d91480122411700012078e9400a20800a9309fdf8803c100002b997050808c0801e07032168802a0800b7b02e124801e08001fd00954880be080094302193c80147ca5f4003008253f7000064802a5a71900010039e100078292800003608003470066fc800c080a55b004824801e92c7c0002c,
  0x2f13c0054044f0400300801d9513e354808a08af78003601f26c009e086c9000ee0a5b59b00000c812210000c503193084de2b1dcc02d6362a18003c01b210002c18042800720801eef05e5d4805202fa30000c2fd888001e0800655009504801e0817ed90006c08008080003d094570801806ec0000120a1bb4001e080c4f70011e0803a08005d5118d34801e08002d7ad7ff08062028e7c00360800c7304154080c60801c7300dd2c8016080312d009f7880141c6ee00024175e98008e111354002a0f547800f22a9a3c00b408000c5080017b0122a5007e08021f110ca2087b4080635f0004688042048b64008c0332ec000c70448c0018086599900007c802e080246b0acc388008080158f0111b880b401cb4000160800a210e883c80300801dd70680ac800c50553c00300800a8b454dac80142ff2b400160801d7d059268802a,
  0x800101080023b086ed50008156f5c0004745764000c08030850073d48014080a2950033ac80940801b2f0080f4810e162138035008009853ead788108080159b1f85988118ce65c802d8192a28002e3c76a4000e0a495000340b869800500801bf700947880b40804c15001ba0801008000bf193200805408030590008b8803043bd38000c85d760003c089596f0000a8804a0805c0f001c04802a080013901ec80801c080014b278748805a0743f4001408020c5002c8c802a03e288001c08008f507bea080aa0d1a9400100808293001bb4817a071808024608004ff02fb8c835604a0c0001e080186700e00c80660800409588ba8815c080006b080009d02438100427679cc003c6bbf3c006c02c93c000a02bf6800a80800443132c488014080024b0fa46080b208009071946c48066080011502de10800808101f90001a08018084df05000170803c08061f1000568803a08005db0472d480a8,
  0xf8384001808000890d4344802e08002651e628880a40805c4d01a980820a07894400a0747a44000e0801d21011f5080e80802b6d001a4082fa7f3d1c020a080150b182628822208006830030fc80262de818001815f0c8000c2cce600022081572d00108c8020040934003a08013ed010f388020512548005827d158003e1335bc000c0447f4004c081fe590004bc803602e6e000424687d400ce08285d300094080760801241062b148080081b5c50002bc81e02f13a400a01e9b64001408000c5080044902239500120b66a6f000008802808002e70b311880320d2dc4004c75cce401aa08001bb09ee0880322fe5a4001e17f8b8003c08219003400806f650005d081c8080008b080061f01f141003208492df0000bc801802c744001e0800dfd096770809408001a30190c8803c080001d080002507aa310080114230001e1c648c002808001b100e64c8048,
  0x9af524005408053ab00348c802408d57c002a024fa80008080d2650004d8803a311e1400c013d97c01d423a86406b0a59574004e0839e7b00038080460cf8f4000ead0218008203029400620800b47001e50801e0800f6700148c8016026d780002252b540042080048b0114e0802a6f7c54008e5810d00012080419300e7b4801e055b3000426fd0140078080a30100087c802c0803bf503b95480520801ad5002d608032082ef7900007c8022130a28003e565f540066070f900034080024b024138800808005ab63c4488010083fdd900058880de0800af10146f483b46ba00c028211a03000320803e65032294809079d21c0028085519300024c801808004cd04224c800e359a100006dab00400640420fc0050080a4ad00016c80700ac92c00660807f6300d59080800806901000cd0801208003350220b4803c,
  0x6c4ec0038094234001c0801021006a14807401dc14004608001af049050835459bfc80152654ebc015408029c30018e4800e2608a00058027c90000e17626c007208000c7015890804008006853a3350801e0800bb7acea1480e6080051b0079e8819608005992ff33480ae027720004221e5740024038d3c008a084af570000c08014064408000c08003fd020680803c080955d00032880460816e710000e48008080f74f003b2c801254a9e803cc080374f00047083ae0800463009274801c0dd574001a08048ef001958802a2ce0ac009a08005d1053be080063400bc00300df17c002c049e8c002a08064150117e880100805a11000348802a034b9c006e63f328001608005651e31448042169ab8008a03648c00d40fc5e4001e030a70009608269bf000a6480120800025083c008024173d28006a16d85c003c,
  0x802bbd00851c803408001f306861c8042030570018e0805c89003884821608001f37e9bf8808a080085d0419248126080009702b6b881440803bad00508081569eec24003405facc00f2023c48004c2364f00012080043f1dae7c80180800805003204802416a574003608063c50015488026080026900d91c8046080003d0b8fb0c05a3cb9dc00301bac1401260800025adda50808a1b510c0008080c211000184801608051250005a0806884fc5000100800d79084f30801808003133228c0804e5b4f04000601c1e800180801051009ca8800606339c00a22898a8011608029830125bc80be08008bd00b19080e0528bf0002808003b900c72080d40800eb1002e58805a1369b40006080098937aac880ac0801e8f0013e0804e080010733d074828208000973d800080020802fdd0042d4800a089ded90000188014066ac0001e03836c0024080003d1942f4803a0a6668001e,
  0x81fca30000f0805a080079f9e7b7c80500800bcf128a2c801203de680016080020908d75c804a08220ed00081880540800f6b0449b0800c08100c30006b8805208005090f0b94807a0813fed0007a082884f9c700198c9a5e00012bb5dc400047ea254003cbe446c003e080254f001a80801e0805c0900069480280e601c0012041070003e0800b99010dcc803a03c8a000380947300054080ab4d000508804c08000830ced30802a0857d3300003c8336080006d08000f102d3f101f20844df500003c80020702f800240808c390007c0806a03bb2c0324c3f96c0156154cf8000e0806dc300052c800402436c00aa12a300000c28d9f8000c08473690000708012455ca40030d84a6c004210f258002e0802e9d0007bc806c08e6815000024802080c79400b208001d331b15080d2226764003e0800aa90337708090081387d0000d0803a080668b006abc8050,
  0x14356800180eee780048026958003608001eb2a96cc806e08e611f00007080120800269019ed4800608001190e6d4082ca080335f0047fc852808000d3080020901774500829db618002a080048b3bf004801a080016f8719f0805208149a70002f480302b8fcc0054608a5400060801d21002d78806613dfdc00120816741001338803094a718001e14b9740050028b5c00341c005c0032080101f27646080228d2e5c004e541a40001a080bde30042dc8016080001308002591a05e10068080d67b00065081b6080d93300137c8024080634300061c8004080398305829c803e05c9d800280819dff0001c8804e080122b05d30c800608001c100b46080180811be1000e70800608511ff0002ac8078080092b005ed48042090a5000420d5f84001808023e30dd934801a10970800520ac776300000c804e02c44800a4080357b00664080183e665000a008093a700bd90841a0486cc0156,
  0x800aab099f28800608805d500004c807e0271f0009a0800c2510c65c8152075dd8015a0800b510026c480320af6c00040080021d080033700da410008080050b02cbf0803008024790017f0800c080a58500066880c0036f6800286076f801b80dfd38012a111ad400e6127708024629239c000a08005ad024408801e05bbfc005a050088000c085c72f000030801aa7ef7c005a368c3800b40800e3502b520804e10092400163e1d680036104fac00060800cb90a7b20802a0800e7d00206480140802bfd000e5c80640806db10033e480320800581178e68805a0808f69000664824c08006a12504a480f408149ef00014483c801a884009c6e884c001008000c1016fec807e080071f060ea0800808002f5020090809a08003b3018dec80124212d8000c958aa0001a428fd400100800259052a34803857835c001e147da0000a08055ed01a00480ea,
  0x1bd320004e08c214003e08057d3000d48801c10e930003c0800199080026909f7c90002080860900c5bc80fc080159103191c810208000ef03419880541dac1000180808329000380807208118c900169c805207a83800800b4d9b9000008815c0803fe90008c08046080145900396c803008035dd0010ec801ac0dee000603331a00406083784006c0810f570004d48006081b529000270803c08000c5044928801a080051700652c806405c8140098093c9401246ea6e4006e0368c800e208000bf080035505f2bd00120d9ec000720800dc9002a24801a9940d8003603ebf400120800493004b288034080014b080017b036631007408225490000b88024081447700058080b8116fd0028a0802acd006a84804208052b10005988028406ae8007e08023c900a8fc811a887ce80264033510021c0801c55082c9880320816727000364802202c3100020081a5df0005f0801208261c005a,
  0x8003e539dff0808a0805aa9000fec803c01fe940036026bb8002e080005903570c807a0800049080017f037d9903040809ded00630081f408005d108007b500437900b40502f0003408001af0114a8803049b258005c09016f9000010800693e7d4004031c53c00140350b400a608009d90c0990804ab0d0140006025b70000c0dc2280034080ca5b005fd08036080079f0051848066a45a8800200800fa1364148806c080188f01b94080280801f9d013470800c080772d0112c881400803c1f031d18801605a18c005a0800097038d48800e080009d07abe480160809c67000e1080b61406e400160804dcf01d2c8806201f7bc00b40557d4016008008150026c483a2080bf8d000af880ae08011a7081534804805193c001e0800095060cc0808c100001d0800071366029008ab3869400640800e9b00174c804a1f5ff80010080c7070004f8801acb55440006372698002a33cbd400b2,
  0x916ddd0000208010358bc000600cdc8000360f2d24005a08000fb034320802c1eab0800cc080005908003010445d103c6081942f0020fc81f6081b6770007088090080747b0005e8805408002872f7db0801a0805aa1000ca480640802479000a2c805408602c9000054803e0801d5d08903080580362a000500800edb1898c080ca081154f000474801209f5053000018805608788c0046086070f000090802668983400e4095fec00640e60640044085292500004c8042081e6610002d8804c083264b0002d0842e08014a100800c807c080908b0022d480180a7477b00000c800c3eba340026080268301cb98802a9e61dc000a039300002c028ec8003a08030fb004bcc8062568d300058057cc0019218fccc0026c3be30022c09075cd0000188108081c3730009a8800601b7d40008086a18100005c801e19ff10002e099dec900000c80ce083cb6b000098800a04866c001a,
  0x1ddd4400500803437001b5c803c35dba400cc0800dc724b98c80280801d8701137c80f008008691b159c801e10000537975e081140801da700adb8802c08010731028208084268838001240701401d208000890ec7f0801a080016f01b47c805a06542800305a64480054080008308001eb210b21001208019c708276c80463cef10000c0800bc300ee088048080016704c3f88134120260001c080006708005d103a7290026080031301c5ec8016080ff71000a5080f808101a5000c40845608202fd0001b48060567514001c084957d0000cc802a08f0b0f000048800808033fd023eb8804e0803ba7006e14803a1f16880084080009d0800239133da100de08000e502069480200804f0701e0ec80d0070b3c00600bb3d40074080e80100223c8030081a4fd000664806a0800f3132c658c01a0801615001d2c8010083befd0001a4801e019fc8007a02369c00a2030da0012005f8a0003a01d574001e08001eb143f708008,
  0x18320000a6080fb3f0001a480020bbb5000340801a7b025ba880aa128584004608006fb002bf8802c1749b0004608005150c0f24878c01c494011a8de3b8001a3e5a5c003c081ac69000e2c801608000d32ee96080489adc7000123e259c003c08015f70a5bf480020bc33000be0800eb91e8a9c800808002bd03cab480280e42dc0044b6758c000606c1c0002408009236d0498801e080535d000b2c80700800773001fbc80320a7168000a080019901d6f480020878f0b00002080ee16ca7c0038084d2e50000348040a6857c00140c4caa100000480164b96c0001405781800d80803acd00f2a880ae0805c1d00d97c802415403c00a808002a101ef2c8084664d74047e05799000d21a7f84004408c73401e4454cd4001403aea40012080774100721080120c7c6230000048010873f24006860c2240010,
  0xabf340004080191500c53480380800c4100587c800a02c1a800023315bc001e0697a800c07e7898000a0801b6500d5e480b6080061f025e88801c08f80ad000060802a0960e2b000024805a08014cb004f9880680f72f802be080082103479c848a0824e9500019880d809cc115000018800c080106919f050801408019b1038c4880280800e5700e8f8801e080033510fe3c8054074b8c000801bc8c00240800d210436cc801660a7700008b58e00000c30eff800be0800dfd4dfea480720801acf0281288036025a34002c0801147192fc48010081758d001e6c80249299640008d6968400602e09c4002e0927f0005008340b50006b080909144b0000a08009f70c098480540801bbf10617c806c16bc3c0002111ff800ac080b41300018080080800c5f0c6c10803a08005cb007b0c800e08007ed0160a0800a04a1cc000ed49a7000be1148dc001a,
  0x4a3554002808006d302b164800e0800dcd003ad8801e085828500002c804844dd24018a080015b05230880300800841022ea8824c080015d8eb0c083000804c55006b40806633363c002c1bead4003608b76f70000708042080038f0800869004e65002408d694000c08056c0118174d4401a008002650266d480de6991a000120bd36400042c091c006008008db00243c80185514fc001e0800da321067880960802dc503c00c80380630a4001601f680005c08001c90273b880ba0458a400485e838c00762ebe28000e0800191ba544480300808f9f009fc4803608e757b000070807c0800139080020904405900b64aa704014412e12c03e8080955f00c6e481aa0823fd10005a0800ed86304009c08004932fe34c80525c1b28008c08041ab00a45080e20a8d740002080833500179880640800ac101b6c0801e0815d2b0006cc813408009e30195a480040248dc0038,
  0x42c14400f83d9f640046020ee0002008005ab023c60802e080415901a7cc82841bc16c000604e53000d803bf8000f608008f900224c81d40fd5dc029a0800aed3458a8803c027a400024836a08000a080028305553c80a20c8a60006c080007f3c90d880180809133000228800608001750dd43c804802b20c00481304dc00120d3de8010a41957c006a080da9f0002a080a4081a3b1000b788016080433900b07c81040762dc0012080392301f4c0814401cd3802a608003b300be3c805a039b4800f00800d79001a68801e09f4c5f0000148028314e44004854855c00ba1b7b48011a080a9070069b480c208048b900083080222acad401440859f6b00006c80480800dc9001974804e3fc97800440800c0707d410807208037f1002b6c80900860cc000a080003d080037318c16901440800cf1101730806c08000ef04ed6880022477ec0048,
  0x800035080008b04ef4900963e3ba4007808092f300585c8014080c03b000dfc80120801ba701bac0804209adec0058080019100b81480200912f40006080083f0571c0801e3cc45400660805215006578801e129964001e0a984000120995fc000a0824ff1000078804a080326f00539c80060832c890000c8803c0805047000730803c08001af17ab38808e08094630005f480b00805fe700b94482280295f402281fd31405bc01ff2c00480800a851d526c801e08099f10010f8801208151150003fc801e080097119a3e8802c0b8ae0000a080421f02499c8026080417b03b900800c045068001c0800a63001ad080300c7fb00014b00888006408006f70535208008028b1000462ebb7c00145f980400240b9055f00000480100800b1168edf4800c0806ddb00c78c80063f0450000c0dea080044080002f71aef080d60802d710062f480a208000e3215280800e080048101f78c8004,
  0x624a34017e080040f1619a080240800065080052903c8e9001e080087108befc800e08000f1080017f144e01002208004a30765548014080652f006b2c805e0800bb70e434880a808007c96d819880200800edb0067a880ba08108cd0017bc819c12f87c050c0837b550000ec801208024df004a608142083e6810000548038080fd3100016c800402190c005008083b1000efc80062207080016210cb400b601c460001208001cf235834803a080018d0133988006021e7c0090080a075005fac80386faf6c00b80f249c00c00800acf3b568c800c078264005c13f96c000a0669a800800a5f98000c0800b7b029000809609ab5c004605f9280108032ce805109a0488008c0800595008b0080ae0810e8b001ffc80220800dd309396080260800713013664800c0800c110642a4809408001fd0e3db4800e3c6e98001803e70800360b78140010080263f0b727c80020817f5f000b188028,
  0x6ec37c008a8d2f580044080052f01c07080e418662800242c42800028193cb006c2080100300113c801c08002330800287012ccd001a23eac0002a08021850174bc809a08026ad0012a880e408051d302b470805a08001c114f4fc800808017a525f09480040800cf7003f9c806208019a900b060804e0800e2102293480708f6d3c001408023bf0285ec803a08037450004388012090b9bf00002480a408023950026e48012da61c8002a15987400100801c2b0029dc8042080001d08000651db74100380800557005e108012081614700023c807804fb1c00720805e1300582880a87efd88002808001c902b098815c08002e3006c0084d056a22000120831a2f0007fc802a080e3e10007a88070056028004812b838010808003c7007ab880020803c43000eec8072080098900fe8080d8074270003003c1700036200000727eddc80060553a8004c0800869025860800808003d7b20db0801603282c0044,
  0x269248009c0803d97001ed080225c0acc00e6137f6004f2089be25000044814a080800f000548816c0800cb913c6b0809205a9dc00060804e0b019420806407b678000807aea8003c50239000582c19600018025bf000544c7478003c1488f00020028ff00030080195b1ec2508040746910002a080010708002ab02390500146ff994001e080045d0492e88028549738009c027ab000a808004491498208018080026908005f300b91100660808329001b9c80ae13e1f80624080004f072d80800e05ea1400363774e8005208000b508000c5041b2d0030880974001a08092d500d3c0800a0800cfb04836c808c4de744004ea7c0f80078083c671000098808e41e0a400c20806fd700d5f88010703218000e37a27c0010081087d005574801a21c3e8001807a578001e08013d500370c801e4df110003a02a12c0048,
  0x99c0bb00001c80a68355480054080283f0d6b3080a2083d4090005c480540a1437f00000c80a40802f81000734803a7b7de80018027558003c08016d300eca0802c08006a300d2588006080954b0015bc803a08019ed000b288002080096b06a6f480040806fbf0187ec8092876c38009405ce50007a080c037007b1c8294069d1c04500808d290043f48028ae2bec00921b1b40000402d9a80002080037104969c809439861c000629178000300800b8d01f26080140a4848001608000bf018a5c809c0814c39000384804e081a173000b28806802b6280016087ab19000054801208005a7002fb881320984dc900000c800c26f8a4000208013930aa2d880d03c4e480084080022d07af108024080013901606880068bd91c000605edd000e618487c000c08247d300019c80520ab9180114ae4f20001217aec4000c0857e7500003c80122bb840002c,
  0x8011592a5d248006037848002008004b1023968802e40685400602a341400321499a80064080006b08001cf0c99c1000608025e1000744805c25df8400240824643000a1c8006040988003c08004191c3970801c080d9910013f880c803b2480058830ce802424a632c003608083ed002218802a080739f00050c80100803bf5000b7c80b60800815001bc8810e01dfbc02ec080021d0b02d481ca0b8d6000460808b0d00c3fc81880befdc001c25e96c001a252d4800a606a98c001808034a50046ec800e08180ef0004c0801633d68c000c09e724003808000c10327a480460802185016e008050a378a0004c0801f970819a880120800a310077f4807e08001071595b88092a5803c00ba208cd00018082e6250001608042118bf406ea08009e30df228800c08001eb0076f0803a080050308c49c807208001010a3a28804e0800c83036684804208b4c4d000048804a,
  0x8004d5973668803014e218001401b17000160b4c3c00487de7ac000623197800320803fd3004c7c80667e94280024647e70001608008db0120fc803608004c100ed18802c085936300020080160ab75c003230683001720800949114b94842608064f90002408378080ee210000f0807a08021730042dc802a0802fab0372e88006080933d002bfc800c0802a9d03cc34801608004070293b880860ca234006608003df015d60805e0800e8700158480740240a4000a90c888005408003d1a9fc80800e14b8a4002803c9b4005c0800be176b1dc80303249a400a00800d2d0f33fc8036080008b0cc2d080de080637100b8d480cc08010af0016ec801a111c8801300800257009e28802c08019db001670801608231bf0001d48018088388b00015c803e0c2d58005208022670020dc80ce0800b29020f1883cc08008cb501860801c08009850a3e488078badcf800b4080881b003f90807e,
  0x6bfb8004e056f1c001e0c46b0005c01f418000a0800139080031d03494500180803481069e64802c868fc4002a08242e7000428816c0802add010fb082a008000c508000df8218b101b008003df02a510803008001e700843082820ab15c004e080044923a690802c08024050513b880120bb4b4000a950dc00014083b7f5000368801608000e35f379c802c0800823028a74800a080062b022680808c0812c950009f8805a0804ccd00b2cc80240800bfb09f55480180800b57001754802a08051070312b8803c046730003c05e67800b4080074b04f97080540240e8002808004b10036a8801e08a965b000024808c23f9bc001008094c30001a4803e0ed47800dcb902b0007a0830fdf0000f4832e189ea00014080a837002fd8800403693000080800175035020802a64e52c000a080152b1e5aa880020c5364700000480720c4c3000c00801e2f000f50824c13163802046a7e90001c,
  0x80234500229481fc90e634005608003ad01f76880ba08573ef00014c811808419e30000e4801a08026ad04d4e0801c09dab8007a080a4b900411480180800425080045d012f05002e05b428006c7c5690019a080094dbb7f5480fa080282106ff4880480803923025878805a084568500021c8018080108500bfc480262fbb08007e080158f00146c80e2080101f07f1b8819a0800527071384800a080096b0310e080a408011a1004c7881d8036a380030080496d0187088074322e20006a04f86c000e080026b038830800673ff3c00340302ac00aa0812521000b9884a4dcd660000408004bd080063d0084d9002c080047fdbf20080060844711000074802e080006b0d64e8801e0580d4004887633c004e0818b57001d10801403bb78001c328050001e080083f00435c80200804c57004de48018079924000409b5cd500000c817408008f53141248014080029500aba4800a080d355002148800c08071fb00b820800c,
  0x802443004b00803271ee04008406c7240042080088303d010801016b810002415be6801d60537dc006c27b02c001e0882ef7000098800410c0e000240804dc900f4c8802c0800cb5018bc08042211324006a0810efb0007c8801808022bd000d0880183ba318000c047d90007207c0a40002aeb25801926fbcb400121165c0002808000610b13f0847c08008ad0030f8803c0800eb107c580802a080057708d3c48054080a12f00022c807808042b50031b480f44eae24007ed50030003c31cf38002408004ff007cb0806608096e5005a6c81fe11d9a8005605e594005a0849ae1000218803405b0e000540829d350000a88018628c68005a08001a57267d4805c0800dc70321f480040806b8701a79c8014037f9c00301f7bcc000c1ff3ac008201ad3001340800a93034598829e0c6a74004408b9c810000148054,
  0x874bcd00005486cc0800a7f0217ec81140f150c0014080028302159c80220831d8d0000c0800e13a5dc0010082ce970000fc800608de7df00001880266b932c00940802ba5037a64812009b3c400064933f800080bca58004e080036d5bad4c80520801525037f98803801f5e8003c081ddfb00070080c00806305000280801e082b31b0001cc8022600300014002608006f408026ef001f088060080011b080013304666900200eba18000c021880000628576c002a019f60001c171d080030080327b00a788801811a0d80012080149f002cc4802c080039700455c804008185cb000324805608004c70d2d9081846ebe48003c08010af0201308014080b4170001a88012080275f0006f480220a20600026081fd0300041c80160809f3b003a08803208002ef0ef3cc804c0800a9905a5dc809808000f108002a104a745012409ea44d00000c80500807dcb00061c804e2dab98048408009eb0065108138,
  0xbdba7000222394b4003617be600012080e9170061bc806c0803b450005c4800c052f44006e080017f1cf1b080228cb62c002c081a1f1000094802e1cb918002c081d6000480800c8301a1d0800c080e1350046d8801c08004a30aed80802a8fe14c00020803d7900137880100808c390006188008075538000a037dc4000c08001857ec2dc80625fa9580024083fb5700044086188576b0006a0801231225984806e1104e000580801855001110805a29490c00384e546400460a548000420842d370000b480c00801efd07c97480da08003350829d88082c6dc5c0014028fdc002a2149e8009c023b30000c08044bf00c328804e08052970030ec80040800dc7091374801e080335f049fc880240d9a700038080696b0002e080220800bfb125754800c08011ef11d5dc801e08002390324d8803208000e9193a848004080040700839480501b2c4401a8,
  0x8036530013bc806001c80c009e27d6900048083832d0002e080d602f8bc000e3a7fa800121c74740034080026500bbec8026080001d1c3400804815aab000700807c670059d0810802478000ba08079ff001a34801a0805c7d022678800c0894201000040800a080179f0078548014021bcc001625e438009c19956000c608237e50005f481d6080d0ab0087888004d453e001400801d750d8e2082080f92100048080033d018840809c0800a310047b880080801093019f4881ec05c260018020bae0003c0ca808006a0841a8900003c8026859958005a0471a40024020bcc000a01a98800060801c55026124802a080ea110060d8800c08008a52b068080062200ec00a846f22400241a0544005024cf64047ea244400164080189d12a8b88052080050300ee44801ad153a003300e384000760802e07004e548002,
  0x8031a902f07c8060080089b003a8c8012b1f0900006080017b064be48032586a00000408004cf2bc7288014b20f10001262c104001c0801f7500956480180800509004ecc80aa0813ef1000470805223f8a4001e081f4d5000390805a02346c005a08393df000198801a0888ee900008c800c08002c501033480820805cd700097881980801d9f003b88812e0801391013bf480e208389150000a880d802cc88024216cffc005a3e6060004224c00403762081d00050084e3000101239f000300b47b00032080042d00679480280804b49000aa4804808000efa060a480300608ac000e0807fc3000950802e08001c100af74800208007272d5f50801e0693d400120ec29000060529ac000a922ad002c40826aa300049883d402584000de049d4400060845ead0001b88046175c8c00a4080079f0046c4801cdafbd4003e05bdf00022,
  0x8020fb092d888034088019d000030801280468400446d2c2c000a2a1b900128044ae00024032c0800160800a970b2bcc80301c113c004a0801ad7000ab881da0803565033c7c82861e5fe8000e052b1c000c08002f90cf9f4805408394fd0002a4804018507c00ba08002a503cd08813408005cf0038c081f29541c400f41d51ac00060800283934c98804812778800786071e800620805675000424807608008414d6bc8803e08017d5081ed4800a067548000885e3b80004083b13b000210801e08027b303939c806608005bf0337f880aa083565f0007b4801c080094d00761480205417fc00360843a3b000070809c137cd800106e9268002a0e399401e80815e3b00015485584b3ac400ae53f878001002b398006608000c108003b9085df50020127a24002a0800b6503c328c1fe06cca4004008000f10800199095c4d000e083c421000310802e,
  0x13e95c0046080024103876080024890a4023e080127d023a60802c69f958000c1532900016026334000c0942b23000024809c0801ca300d584803c2eded4008608014bd1d78f08022060e4c0050119e94040235b23803586b9478004e2ea79c001a208c78003c08008f5981e50800608006a301e334805e0a16b8007e08656c30000b4800808129af00023c80040806c2b00116480420945e77000030802053f890000c1402b80010080976f0008888072080114500423c802a0807dd5006b4080360802db3000d7480420800e7d001cb0807286e104002c4b073c006008002d70284b48016080032905b338808c080062f34b110836404342801be08004930091c4803001bf7c025608002b320904082524dbb6c000e61d20000242e22a800220d5b7c001e0801c0900a4b88066bd4aac00260741a0004608006f701b21c803e,
  0x907bc0018024e94006e080062b2f9b1080c4082ec3f0002b880b0656be800640800cbb015540802616e1640022267750002a052fa402660800d1f039f10806001fbb000e20800119a2fabc80b6080042701e22081600803bd10008a0844c080279b0df2b8805a4f0f340010080031d0bac0c800808df4b100007480103a0f14005a08000b501b630801a16583c007008076db0012e4800cad342400e42ac8dc002008006fd18e82480041fc3ec009811dd0c00520801843008280803e087724006002662404a402e40c000c01d704003c0805683014564803a08008a500e9b8804808031ed0847388002082d2c006c08155d50000dc80ac93b1e40104318f64007008005a7002ba48036048420003e0801efd00c9f480180801475024a94801c02fc34001e0618c0004e071a0c000808239c00a60800259009a08800e,
  0x46a0800a237bab4002e345a0800302182f80072080961f00fe7c802607a4b802f20863dc00c808002dd00bbf480281a00ac00422148f000ea0763bc00260e4230011408007d3008248809c0800fbb0012d08022080006d0218ac81ee08001bb43b0508064251e380260080c173000208801608685a5000174802a08093950009a88014080011b4f73e0803a080008305253c806608004c7139920800e08000a3080028715a1a5000a080cbff0001b0807401cad8004c1a42d0005c080340f006968801608681f70000248054096a46b00000c802c080a76500098c8096049220003a08020ed01f0a4820c16b0f4038208105e90006f0809c0801cb5020c5880020491ec017a08001510800623011e61011a3d525c0064080016f08c58c806608f1d27000018803c080025908008050080a1003e08005d1134e7c803008121250026ec80060a351b10000088018080290308cb2880880800e1d3fd578800609e1d3500000c8078,
  0x801d1b1c17cc800208109030001a8806a08006110a8c84800e08024df002428803456aa20001201b84c000c080028d08003f501deed001808003f14efa1480902312c4001e080120d034d5880260800265006824805208014e7004788802a080003b05ae94c08a08212290000c08008067250002808000ef0a37a0808a0bd87c001e080263510e5708084026868001408302990006e080588b10d0010a080044301567c83a812212c019e080262707e6508024080080500318880280800e59140118800c08037f700a1a0802a1eb454003c08cc6400080800935001da480d208018d90df2e0802e0801a8710410c8006421e7800120835a710000fc803024efdc009004d154001e053478001e0800c9525fca4808008000fb0113a480100283ec005a400d28001e0800ed500108c8020326aa4000c3fa7e4003a0801af3003c008078080028100a05080200aafb0001c60d5d80098,
  0x16afbc01300800abd009ad4804a25b5f0003602135c000c28583c000a01da4800f68c9f4c002a04ea68021c0801d530d37a0801a055f540534080153d0850fc806405067c00620810751000308803c0801b4100db4080160800e35144bdc80960435a8000808386150007488042380d04002e06565800e60802e3f000794801201fd08001ecde0140016831c6000022cd7fc004c080267b0598a4800608092a100193880860800cfb12cd048040098ec3b00000c806208025cd003ea88058081b4730003a8800c0804faf005be080120891b4001a080c92f000728809011099800340859800044bd84c8003c044c8001a4027d88028208bb80d000014824cca2adc000a0ef4d800b00490b8002e08002a50282e480801080dc019e08016c315bf9080a00801d710abff0801e0d43c40060acc8cc000c,
  0x8053e900f918804203de9c003c080038f00f2f4801835097c003c08057af00216c807a061c1000460800da30aa1cc80140809fb30085ac807c080403f008ba4807853c364008003ea34021402a984024c080295d01cbb48098039374004c02e284001408014e316a1348048080040f00f57480600806745012f74814208030b905f73080e0103fd0003008114f500017081c0080061714181080620801d211931cc8096080110b0657a0803c5a72f8002808000a3023a48803c0dbd2000363163440012080088319e6f08032080002b2222848022080076d00bfe8804201ded40044c0a51400642488a400e00811e2b00109480122b421002f8080024bba978083560872b7700003480400314c4005ab8566000200802b2701c2a0811a037b1c0010274ecc0006080042500d500800e08284c3000434802e74faa8000e08050ed0070c4804c04fb0c0038,
  0x805a3b0005c0801c477f4800027c495c000c0800a61002714801e0805d17001e10803c0880880028080006108001992e2bb9003c04473000a856fca000840800a7b00c9d8800e17629c001008020a102c3f480322120f80040080733d000b2884502e5408000801dd58003c08001158194d08048087e0c5000040808208017f5005f348038080065b203bc4800a58e2e8009c44be0000d2080de4d003c0c80e43af98c005a18b9a0007408000670317a8804808000c704edb8802a080f2bd0001fc800c99d8bc003036b404003c17038c0012080391d03f700804808003fb2f3750808203699c002001bc94009a1164180032091fe4006008001390b545c801e83435800ae080a0610002ec805402ec4c009602b2b8000c080de8300067080f00a6fee100001081daa9138c0034080098f2a5e2c80500acabc01560f74080010,
  0x800fb501f5908008080003b0e17a0802a08002e704d1348058080259d00131480420801ca301c6c88036080257300ad648006080006108000bf9f9961001495d5c8000604540c0094080078d005dcc81ce36562800f2081b7bd0009bc825608011a7001f6880a2080059508005e700537d000204aff000240800359007b9880526fe52c006208004810b1da080762078c4001a08015c107e340800ac6261c001408079af01300c8030080568d00359c8012054380000408002d7b48a18806e0801d7d00b704803c0a65ac006c26ecac000a08005ab00e6e88084081a7f5000450805008057e50005b0801201ab64002a081048d0045f880940800b2300b1f0801e1c7f34003008008ad004c2c8032080229100cfd0806401f338000205defc015c08072110030d4812053cdc401d80800119080026b01557d00260808ac700199080420851913000044802808007130028d48006080004f04f4708048a17240016e6f50c40392,
  0x40704000e22f9b80004080346d0009c0802cda5088008a0d370c00180bb5775000004804e03ac88001208da0400900801df9004f84810008003a119c47c8018080bae300492c80fe0858a23000058812408001c902d870803603dd04000801c75c00ac0800de51a21ac80260805d6d0142f0802808004ff040fe0816408020c500c4888054035d5002325f679c02aeb98250004816e3e000060ccede100000480187bb1040088080023b04afdc801e080020b7d09e8801e080011b03558c802c01a7ec001632743800080807a23000f688046080024108002dd011ab5006e08000e308004cd0315e1003009628000120608440046821610007e0fb5d4009e0865ed50000f8813e080016f080025700b0a5003008037f70206e48024080009d080023902324d002e02afa8003002881800cea8ef8400c408003b924570c800e628fa8002e039a440078056004001e,
  0x8009f7001670800a0800557a5753c800e080081500ecc0803c08219a1000c98805245645c001a0800e7d0d4e90801608036af0006b48012603060002008754490000e08012a7af94006408001eb3ad07c803c08013c300297c8162080006b53a378802c080008b01a960805e0801e8f0007a481d6072778006609154400182a51dc0024022bf400220802197002310806033105000440857c3700021880420805a0d000454816008092570001a483365e14a800f846c14800d608031990019748024080009701b77480bc080163300dde480480809581001dec8082080062301f248800c0802ff501e99080d4080a9d90048c88028028a58002cb25e2000820309cc000e08003c7008d80805204a3ac006001db8c00500982c40012197ea801420800377004e0c82ba17de20000c03720800c608002bd09ae8c802a080112d003598819c08080cb000450822248a1940084,
  0x80e1bb0002088094c834000348147ff0012ea7b73c0016ab3738002003aaf800960802e0d04279480220800101080047f02f029001ed20984000c0ad91c000813d99c00428fbdf0002811b800002601d4dc00580800c7301faf480c20801bbf000b8081005aca800002080dc0d0003dc8186080468b00673081540802b9900454880620804a8700abf4837e031928006a08022210008ac801e2314c80062663ff4000401a724000c080e1c10019a4809e214258013e0422d4001e0802d7100262080a808f48d3000010802a08008a50a1cfc806408000a308000df0ab6e5005a0800011080015b3fcf01002a0800a85976644805a038e98005c08000bf0239c0801c0275b8000c08013af00e0d080061c1b14001e108df801580800dcd00618882200fd7e8003e31e0d4007208002c5005a6880460803b1100432c8032080127102e8f880226fcedc055a,
  0x76d65000280800d7970cf80802a1fc7040030080143b04c6d4814c35239c002408001cd01aaa4803672238000060a5cbc00122210b0002a0800b4705cbac80d20800067080010d02fa590064080006b080028d08f9d10080067970000a08366a30005948092273308003c08030a908cc20804e020a5c0060080100f00c2bc810e0341f801120803aeb01731c83c20805aa3002a40801c080010d08002dd0346f900061955040036080563f01c77080ce0800eef00b72c80d8080e3570001c481660278b8002608472af0000648076080008b08000d303414100240866e8009207736c0022080413502895080b4661d2800aa17e4bc003a0539a00008080074f0a3610800a69ce7c0062080049d00ad1880180801607005ab88114080013d1713a0814a07e5ec02021f8b880104089600000a35af6c00120ae1c8003608000e9080018d13cd650006714990000c083876d0003188008,
  0x64e2400200800683002dd4805a01fee8001c08009f78044e0802602425400347b3cfc00b6082ca050002c08012049304001e08005f302a9e08046dbb2bc00020a86700012080ef4d0001f48082081fd8f00034885160803c2906c38482640800529007b9c80680800e8f12d6248040406b0c005608018490065f8802a3d3aec00de86e448001603d5b400140809043001fc48024080062b0064b4802808002e7010fa4801e72df80001487cf580012081075300186480180804a8100992c804e0800c89004ee88054083e4000720e3414002e08000c50ab7808012b4fe34001a5ecf8806e2081275b000ce480300804a5700942c801a08068590080308012086944500022c803064dc14002a0949e8001208027c100a154801208ad70001608057a90015cc80023acd8000102ae76000b621fee40108080321700086c8082080049d0235e08008,
  0x80e33b006e6080540808cf3000cb880762c5524003c0801e0107605c803c7f40040098046664002ea7e110012c080d43b000df8800c0800f7f03a020800802ab90000608b9240022080064902d54080c867eb900022080328d01797c832c021f6401c608fa0ab00004881140800883af062081b20800a850096d480720261f80016081739b0018548012073c98000c3739b0004408200270000e8806a08041cb00048c803e080089f0fe67880124c1b4c004803e92c0072a366c0004611f8d4002c080b6290005bc80545ace2400ac2a057c006c035a6c0006081466b0000d8801a46f1bc0006042dd801241090b0056a13b2f4013a0a9788f000008804c109a70000e0803ee1001b64804e081961b0008488034566b50008a1bbafc001e0be320001801cad000e408000e90357d8804408044db0208a0800a,
  0x8015cd0a6314800208050d5001270801808006530190c08058080018d080028307b7b1000608034af0760ec800e0820e790006e8806c082739700037081bc082bfc100074884ae8336c4004e0802bfd0005a080020826beb00010c806a080219500fa08803e08004c108d8ec800413bd8c0006617f88000e031304006c205ed40304080025100f1d4801e080058f336900801e03684c002656f668003408024fb00963080240804459000708802a0800a67004be48026588568006c0800b47074bf08048080022d0123408016c59dcc00840800fa10028a4810a0801d7d00971880662d9d04008208107db000df8805c08002a114a4908018198640001608066b90032648078085c3890000b48138080017504773c81f2085b9d90002d0805008001cf080030104a651022e02153c001e035038000a080008961a52c80540529d4007a086154d000128815008035c3002198807808041ab00039880700800b11261ac88042337cbc00aa,
  0x806ebd003020801c08009fd057528800e08011ef07f784802e08011c306783080420516fc0006080144d0045608014080207d0837e8804e0c0ac7b0000048024080092b00667c837e08004c1004bf880160802c570007bc828415a79c006c08021dd0041fc803a0801525001248801e3e385c004e080006106e4008014080043f01f2388016081c1b30001a48036086aca50000c0815008008dd0178e0802a080024b009a5c80a291bcd801460802c690ac10c801e080cdd9002e408030081e4eb000160805252dab40018044964008c41c08c00400800c0b009ec48024080092300bdfc8038083bd5b00008c81605ef26c007808020b1002bec8092083e5ff000328802808007d3004398800e080e7910071a480b220d43802d208009fd7b917c82e61c9f9800506045e8006c0800517056d7080420800e2f002b7c801606c4800014080097111d028800a08006410a2b34807a081394f00043080280c75000002080041900e5dc8004,
  0x3dd1b4008402a66c0080080789700422c801e08086cf00075880580805d7901e8288038080cd81009158804c080f7f1001d10804e080014b57c21c8510080115f3b6b8c82f40801d4102b5fc803e0802069000fd080060801b5500089c80160800cb500dcc88026c6f334000a08012230052c8800608004ff45654c80260804307002140800c228db8005a082d56f000b7480060801d230009388018d44cf80054080060d002ef080240806b8900305881a4062a80008232dd8c00560a0c30009008002c532d2908018080b6a5006980802201f29c009e0806ac100190080160800f47091efc805a0827e9900006080560f54ac01240c6cb400aa03b7b800fc5b09600238080de77001b3081345162c800280800b9b0bb158802008000530369e880700800fb311539880141e80b0002e080069d004f5c802a080068541c940801802ebf0000e084e5f9000074804604480802de41518c00c6,
  0x85518042c656010022e08050ed0314348020037ebc0048080035931361c800602fff80046089b6050000b4805a080091d8b855880181445b8004a021af4000c0802ccf00724c801c030024007a04bcd00030082ee0d0000b080180809da90093a0802a08157490014cc802e080069d01f3b080261b9c44000608072d9003fb8804208000e90cc04c80b81d1e94006208008db4cdb608058035430001203a2cc01220a97541000008809064095800240363e0004208106c90037ac864010bc0c00600800c890ce3c4803654bbb0001808001df3c678080187024b000382391200052a59894004408bf59300009480520806cb301aa90804a0889a610000d4818422ee640002082cfd7000790802e0800107080025703267d007a092e209000020800a16d25c003c080040709af8c806c0801ec500d9bc801408143cb002314800c02d4e4004e02bde0000a,
  0x8c5bfd00007880da082d2e70001c48180b3d334001003de24001e0801d8913af58801e0540b400600827e9b00039c803c0800cfb1798d48006080042504738880480b14c80012080025f096ce4800e18c458006c080061100e660801008001750c6d8080680803a6701cf308016639a4400680f096400d2047530012c084cb790000588276d003b402700801499007f04807004f7ac008adbc168003808000951df978809a01e72c001e055188003e080ebdf000db480580801f85005c7c808002e054007809d256700001480160a5ab00024081110b000738801e080283f0129fc800c080071f0032dc803c01d93400c29f83a8003608025f9078a94804c08002ef01ce3c80121117b0003c080008b080055d04eca900020801af300c20c802e0800095041a78800e08010f305afa48006080002908001cd1c88b1008e0800af102634c80600809a9100b01c8098be26d4016c0802ee70125c480d2,
  0x80440901896c806008004b106ca44806208005cb002cc0811e080129730c1148018049d9400fc08008535ec49480740800313042874801e6121280028080164516fa58802a0804f2d006d5c801a0987703000020801818e5d0002a080391d001e448120080ba2500325c808808008ef03ede480020801a2f002ff88018080006d08004190228c900220b0f1c00362b948801920800425015ad48308377d8c029e08070bb000438800eaeb31400b4080089f050ccc800408034bb00801c807e0800c730077d0819e08006551475dc802008095b10087dc804e65e228001608083b900099c80121ff7280020080510d012ef88036093b24004c080136701b7ec80ea025d10000e7b6b0c00227e74700030080c289007ad0805408002332ce008808a261abc007a0518c000900828d1d0003e0806a08022bd009c0c8050d01ce404420ef7a80068080e329000e1880361a73c4004e0b063002bc,
  0x81790f0014d480646a158c003e19109000220c2bd40044112084005227a860006e64046c01300b5bcc010a080159b005990802203677400fc0809ce3003d2c80780800b5d265fd4825a36abb0000a647ba400021fe59800d012f558004e04a31c01ec01e4bc0092bd3320002a071f5c0052081bc130000d88048080064d2c48e8802c236a800016dbc93c000c019f5c003e080ace10002c08030a23ca000840e8ad800181c2158027c0800ae5002cf0807808003731186c08076027dd40006081cc5b0000d8803803b378000a12240c004e2717280050399238006a0808f65003144806e6adcc8016c036f000078242c100458080c0050007a08018664850000c0e468800401bc4c8001e6a5abc007e0809c2b000960802028c520002e,
  0x8012af007ca480200800ed500760480105ca60c000c080007f08000ad1a9ae50048025c44006e080075100e3488010a52418002a10c92c000c080dbcb003e0480302c5e3c003e0a0100003653babc008203b25000180801e89086fa080020416e4006008013571af4dc811208022870009788024080048b02805080c210cf1c008208abcf50000a8803c1bc270006208239c500041c82760800665060980842a44fed400961a1000001a080464302195c811408001f33208fc80040ab6cc001208001b7008718808a08013ff06a734800808009f7007f548048080014b01354c801e0800859003598805a0800a93001f048052081d587000ab080920b88ec009a08015370dd05880260801349001d24800a08003a1013b7880c0080109113a118819806c138002c0806c9700263081da0806f2f00032c808875651c00380800ffb01ddbc80ac08000fb0800175018ffd009e08001a50385b88048083743f0000b88042,
  0x8097b700073080280804e3d0010e08020476420007008003fd0b52008036095c86f0000248060080062b22adfc801808022ed0365f480385e1fbc004c08001f30076d4803c1d211c00502d48bc02da08003290dde508018080089f0d1160803208031d502d29c800a066fd8006e29f0e4003009b2c4003069e02400840619b400281064640044088f1190000dc80f00803af302a01c80ae119a7000c40806a4b02113883780801b9d1058288038022ca8007c080020b0090908050081ddbb0006b080040800335142cc880300334c8002c0e131000360806511000b8c800c149984009a08086170001f8801248771c001445b0740012041f7800b4080080500c760803a0801af3000984806064077c01282bf624023a72a8580474084108d00014080fc08027350008d88034080065bc03f608006080017f266de4802a05f70000500413e0000a,
  0x8048ef048cec800a08005930b0c70808a48b01c032c5a565401f80a1f3c00be89227800060d8cfc00020803a030210b880665983c400060809017004330801c080bbf7001a2880680f7e58006a81f6fc002a0804c3300168080320c56d400b806870c00a827c54c00500800337040ffc80462ba670030cc87d9800b04bac88001808022910587a88010699a080050a98218001e06851c000a197988010e01b87c0072252048000c08038c905e3208038086adbd000190800a194e5c00a8cb8cec01564bae6001ca08003011749ec804825cdbc00127dce8800060800f5b007dfc80060800bc3044980806c080058111c6a880180800b15155bb8806c080eb070051e0803602392c009c08002d7036d9481625a594802c48614d000100808f53000d508086080037705b594807007032c001a,
  0x9f116700000c81e8082a0b9000134826808022750c4efc80f0bf26a400ec05aecc022c080d9a9000dd48122081f3b100075880f401a0d00012024a44003c05e6a400740800377004a6c801804639400245a4c84001ea7a8180024080d0cd0002f0807e10fc0c0034083a2fb0000cc80303654fc003608012cd0a0f80808cc0716804e6db758c004c08c7e95000024801e1947780080058be800060a6b34002e79b5a00018056bb0000c08007450dc48880d24e7b54005a082332d0003c08014baccc8000a0800b9b1eb16c800ecebd18001e0800c73003f1c809a0801b831d27888048080159b13fd58806c080011501ff5081047949180016080006d08000ad75042d002608000e5151eb0800a08018850086ac802008246290001cc801203ff88001809162800ba080161300b49480520800199080060d013a110012557154005403e6040080,
  0x8565910001b0801808104ad000e408056560dd400180801fb500f89c800a5a0bd000200e0f5000060800139446ca48016080018d02e788806e04e104001208032e901934880a2dcae34005a12fe20017e6c77dc000e08788a5000148800408004090066c0801e080015b0106ec8030080033b013d1c800ed44908015a08000431697348012080006702a6f0801439e5e800060712ac00940e85cc0050038624013e023398008a478f1c02d072e0b403c0080c27d000e548028294e94005a789f00003608015410d43f4800c08374f300005480060800017146c70803c0800c73455268807214c244005608043270346e88096081068b00035c803c0833bb30003d4800a01ac70002a01b92400ba080017f078228800c0800dcd3767708032084861f0000dc8004080004f03f33c800e08001e7132e98801808010252d855880761c1e5c005c148e2c0034,
  0x800d0300719c8006422f2000160800b11003aec8002036cb0002e0804a6b01b15c8066941b38000808001eb080db8809a080002f08031c8006080566b00e088800c080110b0f65a0806008044fb000720800c080089f4cc368806c335070001408009f50108588004080004305a180801a08024cb00619c800a080022302e398811079a4c8005e08136db00096c80e4080269f000aec8050081e60b000574815a080235103fcc080decf39240176081f2d700035883160f36cc000608001190c792080680851900046364a7c0074082be5f0002bc803a080812f000678805c619090004eb03f14000a0800185280d40806008000fb080030101c081002c0895e6900003880de0805ad30006a48058080e53f0020c48038080266f01a8848010025ecc00aa2d66080172080018d3edb0480ae0803517007c68800811628800060878f6500004c80a20800c83089f088022080177b0257dc80d808000350ad37c829408016cf0017348396,
  0x68a9e4007a08001c90800241039f81000c4e7dc8001e08041150045ac806050bdd4000c0bb7ec001c9cfa44008602501000287343400002127a2c00400e0c4c00c2dc96b8007e0819d8f000314800a092fb41000018804238172c0018081e29b00162c800e0d8d58001608722d700009c804a080317307ef38800608001b100aebc82c4227ac401c208002ab02810080a673a544028e0800c07001638801a08149a700030480345afbf400a866ab240054080179b00357c800c1521fc008608017cb008d20800a109af4019e0806a9101d6d080120304bc005a048828003208015d700c224800a08006d3005640805c0800a1f06c4e88006095c44002202506800080651f800120d2b0c00640a8433b00000c80980805d3100071c801e0801ee303d090831e080018d013bbc80360802a650173a880fc0800c91004750828e09f64402f4,
  0x8a9724010c23088c00140825fe50005ec80700816f9f0023dc8054dbb0ac003008004190edf0c803203ed8800420807aa100494c81d20732600234080043f0677b8802a0800d8d3e5314857608121eb0019088002080008308000b303733500049414cc001a082576300098880122034d4004208215ad000130803c080109300db08804c080052f054600800c2bb438005a0800c250084248024080531d00630c801808692e700006c80140ea5bc004e081caf90002a8803008011a5000e7880601f11b8001c03f120001e08022db0120e4800808052c9000794814a79d9c0002a080b3ed001ef4801008002830130a48032081673f000238802a0800aed00b02c8066080880300153880a0080544101603886cc08006118337f081c208a55fb00006c801a1335e80006084f409000094805e08000bf08002e301f9b1008461a5f800140800d0f409ac080160800a390019d4806c62334c005008008f500481c8058080268f022a34803c,
  0x800eef441e048038033c74000a1ec930007e08003d702d80481320b26b000509544d000a8083660006608008bf0e0bb480280806f7d01719c804802aec4003cda8bcc01e83efcec01e40acbb401220dae60010008003b9080047f00cc610008080395b005bd080880803f0b027b408036558864003c0800e2101329c80360bb1d000740808b5700167880f60800551006ba480100800851010b6c801e0803f910344408134aefed8000c0800b7b0517c08004081152500022880420800829386db4802c082920f00027480c606ecf005940805003001478801608005cf08061c80240ad3dc009808024b50156bc803460e1fc000c09ae3c0038080410b000c1c80760806fbb002988800e08033c100281c803a081ee2300007880209e0cf8000a7f7364000c082240900015c80380802ecd00be3c800a02c80800302432580018080102b0849d8804806f3a8001a,
  0x8002f90bd8c4809c15aa640002080052708005d1002c61003408013f9055cc88012080031d11b23c801408003ad1e7c24817e08003f50f3f9083c801fae0008a08004550289dc800a03967800380852cb1000058803608007610aa75c80782e367c001e18bef000160870b4000e0808891000d58802e0800083b0b134805408020b1020c1c808008029e9004054800608028bd002ee880460801d690609fc8014661aec0160080150500173481ca0804bbb0277f08034116958003cdaa7500018080005335f2808014083ba850003288060806c6800160802da100324c804e04e930000c0249180020191558002e080a0c00320805567000848801c1ad180003e1c8e8c00160800e6b024af881b81582a8020a22526c00ee08017a5020b08801a102044004608003139967c8820c08001a30132a0804c04be58000608016072cab94807408014cb00dcdc8012080ac27003730805e,
  0xbce5b8001cddb8f000021b2b7c001c62127c00304e20c400240916bc0006080e3390005a0801808034bb0009f08060080413300069080180802c77036000801e08002a1080033b0054b5002c080215f07a26c807c08005d5058f8c8060027c6c001e08002391cf7b880320817959000544802e03565800120800209019b24806608012b9351138809608080230015fc8060080254301dcf483146850840408021bec0124080105111d7ec809608003fb005f708062030b9c00160819783000fc0801408051f7003b98807e08845ab0000f48004d86dbc00240962f5500000c801e0801a930e1510808608003370046c4802e080020943f8a8800203e65c007c01f3a4001e08120b3002bb08014092b280078060308001c080085f002520800608000fb082d6480860807243000448800c08f2900018080062b08f2c0c01e0bee0400280755dc00480e9c6400120803b3904e9008432,
  0x7a294001e042368001208d2a400420801a3500e3f0803408004d5be84f88096160fbc0054080292105856c800622990800c808000b390a67881de08007e1062b148216084630001a1e93d400be082641300006080cca2a24800140360e000608516e0001e0818f370008ec80a6082b60d0002b8804e06591c0060082344300041480202ad6cc001c14f2ec00420800025066840802c080325d005ab880b45800002cffea8c0a62ba454001a0800fb5208280802a084c7a100022c806609b3e0000a1674cc00060809665000b40805c0800ffb003488801602ffdc0018019fec0074082541500011c8054bcbb4c003c02549c015008088850001b4813e082303b00012882a6083577900006483428cc9a80252420c1c0066941b78001602e1c400086fb24c003a0801b4f004de8801a08001eb022d24803a08004ff0080108014,
  0x83575b00083c804e080044544db508060b33e100040080819b00b5b080da17d11c006601d2f0000c0806f1f000728815c0805c29000ee081020806a750005148012127e58007008025010305e880660800aa9001a948050080111500454480704dc0f401dc02402c028008008db002ea48030084036f000084801a08041e70563808030080c101008c60800c01f678005e082353d0007ec80d20846d9900004880141d4f8001e01556c0004c08056f300c49880061c992c00300821c0b00006c8018080082901b3e4803208012530013788048bb4258003c0887053000020834c080107b00be3880ea208d1c001a080bd6b003680800a080005908000c7058d1d0066032460001808005d54d96108014c03ae8000a0800959002c0480aa139c600036080092b01828481540d55c4005c080219500094c801e080a897001e2880fa7adfb4025a082ee35000070808e04af94001a18a0600036,
  0x80123103d6c8803c08064390009f0801a0dc4bc001e7c7a8000520801b2505e95c81c205caa801b80837f61000208802a08211e10009ac80100804855001a9481f40885be9000044802a08023330c659883041235700020080009d08000c712f8510004036af80054057cc00020352c00004025bd80002c0818041000b78802417fda0002808dc679000030801e0801bbf0040a4800c080019105d4bc800808b5ac00065952a000f608005ab08006b9003f5d00700802ae300171c804207b870001a83806c00120aa234700000880340800841003db080b40367f8000808030a305ea48808808089f5002c5883e4a497c0006c06d63801e6080127901068c80243d3f440044606c2c00240802063025cfc805a080c6a90028d082020a9cf0900000c80b40805471000b9480260809a9d0020a8800417ea10005a08044bf044e7480620881a2d000088802e08249e90011f4802008006850661348018,
  0x203e140044080019901d3e4805208001fd027e88801a911a4c00220802ba905229080a20800d215345c480141a22d4007208034e100ec0081d208021b3003a44808c08340930000a481c8056234001608e962f000018800c2c04f0009e08005fb0b170c813208012fd030730839408375d9000048804e9bd2340030084cacb0000b480680802b27031c848012080b25b00321880300806f79003778800a60e85c00082c594c00185719cc00a20805671000c40807649112400420830be90001b081b0100002b5a3570c23c08080a5000538804e08001af238e9480340439440002363e30002808006f1142c20801e08000597c0824806e0804e3d0025b882bc08253b5000ab080b02e62b00016080076d2d9804805015411400600803f790007dc80720800071080033b053e4100dc0800e4b0012788008900b7800160800ce30012248074137494004808006cd86f90c81ae06b418002ca55de0001c,
  0x83b46d000140805408087dd00a858840c03a200006e0c13cc00300805a7700089c800c02f33c0028083719300038480202c60fc008a0a9538016c01bf90006c0806079002898801e080bce10027548044080fa43002ddc804e08022630d7db880360802239044bf4804e08002095bb17080221df64c002405d804000808300df0001b48016050b68003624c84c005408001d305c07c81560c84d80020082578f00024880060801727002b248078080063d05bf4c80ac08572d700003c808007dd7400280802bf9004d4c804a080335f0011f0805a36afcc0060043bf4008823dfe4001422909400ba053ed006240859651000038801c080017b7fbcf08012080b07d0044c4800608002830820e0803208145f30007f480280802c930092348018080038f04d394803c2c67fc00e06fe9fc0088d0017c006668e098003208009593c5d34806408316c0084,
  0x4be18c002a083456d0000708046346ca4005003edf4002e020ef8006028d6e8015e08018fd00901c85a608008f9016c60807c081dc510008888054080156704f140811ca8a2e8005204c40400080835d890000bc80820d01d0003e46d11c0012080375d0013f08010954db0000c0805b01007b488072081570300048c800673fcf80026160664002808003b9140c7c80900800fef08457c801e01c050002a080696b0143c48050080019955c6e480b80807e2f001d1c819a1872f800c00800e210d31f880ee66c0fc030c08003df0070a480a208000e9012fc080260804393033ee4800a08004930283e0802c0865f2f0001888060259aa8007208000f101015c801e0b2cee1000008804e080244d001bbc801c08015b507566c802a08014b1000f00810e080015100a8fc80203bdd7c00160800a930a423880240803c5b001590801481fbc800484dd8c80028080058101c0088134,
  0xa32340004411b7c001808042f1006204804408020fb092824802a080215b0037b8827c02faa0000a03066c001a080052906cf088010080427d023208807808007130344b8803002d6d8001a080217305075c805e02c5680054080013d07fb90803c0800971019b488008080061114e67880164cf9a400200801e8900281c800a0804a03010218804e080018d11f94c801a0803383000db8801074afd800500ab098001e053a140064080139136c1d4805a08001913a230080060825fc90000b4803008013df00f6e480b00814c8100037c807e03a22800a008be58900007885a20298fc00240841ff900013c802e70875000360800ed51eb244814405883c00b0080048118ac1c8064122a24001a08004d5026cc0803008001152d4520800a080468b005484802408000c5472b3c800632d79800728aa44c001e080392f016488801a080265300b9d4801c081205b0011648044081e44b00017c80f0,
  0x189e74001027306c003c08044db03c12c8044083264d0005d48028080030100771c801408051a10013b48016c10e300026080387d0004cc807204ad200012080f7a500292c80160800ec30027f08012080144d02d384802c02000c005e0803095000a98805a0ebf4400020801613000fa0803c0800251064d98807602b7940002043af8009408004d5024e10811a04c2fc002014bdfc02141f4f3402ac06843c00362001f000a80801d23000d2082de0801fbb012e0c80240801147282bfc805801ec0c0084986a0c0020081410d002894802a17855000062ab2dc005a080135d01da1080588bde20002c40e8c8003a0b3b8c006c08009250081e4807208003290cfd68803e0720dc000a087932b0001388062027914000a0e55f00008080493d0181a080128e3e1c010607d91000020802ea30004e4840e08051d3000f508252,
  0x61f968005007cda800520a7af8500000c813e0802969000708800c05dbd0000608003d7102a2c800205f5a0004e3a63fc000c0800c8302c2cc80c0080d82f0004b4800c1537fc004e8d6e480042080b4b500847c80520804f870013b0801208012b3001c4480fc03cf3c00ea41cca002e408000a303b93880040800eef036db0806e08002b301846481860809b350001e884c6080412104c82480487f6ca40002121dc80004080038faec3c08014080082302e4f88016080e449000e4c801e08000a70800313098851000208039290018d4801033d88400420380e800ae080092b023394802c08004816213ac806a08006b90bd00080360800469780e04801442fa4c00424ec8f8000c08ec1000be10476c00e608070790004d8801e2b35a4003608000e507e520809c08003773ac2588390111a1804069b4c3c001208000e32442a880960815e45000fb4801e080164f0c34b0800e,
  0x8204e9000d8c800605cca0003207735c007e226a0000a003534000a40802ddf00341880c40802ce300d110801408029ab00089880400890ae1000048844a08002dd109ee483860b12e71000008802e08001a3038b44803c0800529042aa4800c02bcd40002288a8800407cc09800c8125e880096a8af4c005a0beda80022a213ec0006080f485002208802001b05800120ce69af000004802a052e400018557270004008000c101e450803e08001cd011224809408006833e025c80689869ec00a60804ee902121080060800b23056094801808005bf002754803884580400c408cc01300003c807808018ad005d8480020803b81003238801c1529d0000826ad6000540804789032e488046080091db43684800809c637f00001480487a674c008a5172c800d008031b10675d8815e4a7724044409c9dc00120938ae100001080160800b51001554801e,
  0x2616c0056037fe8001e025b44000a024588000e083264b00093480b45b970c01fe08002cf00c57883425e4a4c00281c44e4000c490a7c0078080c6a1000fcc8092080bf5f002eb88004080025f08004eb0091b1000e080062f01937c8022021ab000080ce720001c08001f300f4c88014080024b99e840800c08004cf01db78806c08532cf000070803623a764002e0800455045348802a08bb67300003c815e080b45b00be28805808034630077b8802047d6c80136371b4400680800ae70016ac801e0800dcd077170839c0806dcd003ba882fa022f4c0040646b5400786245ac001e0800af3009468803208960e90000f4804e0800503014428801002b7e8007834bd08004208a93c0026080035902cbe880a00800bcb0026888006089236300009c80e609f4400034b858580018076f08006009166800441782a0009c3a5878005e,
  0x8009770641ac800e080142101ea5880360ef38c01d808033d3004f5c80380804ab1015694806604ea3004da08009050028fc802486e7b4003a08ab2bd000060805008d199f000040805226046c0012080189b00130880480804e4f002148810e08005a71e0c6c805031d8dc000408015f71ab49480742382140048172b44004c04ca64002a0b5a400032080f02f001bbc807079eccc00d20800943b67258805c08001af0c376082920289a4007e36930000060801181001074850a4e73e000427d562c001e01d2e0002c080794b0002d88012295cdc0042083b5df0000e080480801edd018a10800c0802d490006c880b404cd30002806eac0007e0805f11001d1c807a0805a11000370800463f07800140800b990d2c208012080847700e8c4801c080977f005b2c80120808771000420805c08000f1033838802802d7080120089568036c055e000036,
  0x811c3b003444801e080a175001680800e0c7504900000480820833145000120801e0802a9d008544801a0801d4b09c130805408011270dca48802408054a900140080300800977004160811a201dcc001e080028300e1508004d7d58800180801945005748800c0800757020b208014050d9800d002116800420800a9783271c807e0802fdd00bec880327620dc009a0801d63000c008008059b7000a808011d703e1208082080029301386c803e0800685cba260801e08056ad005714808e4490b80012093f7c300000c800608a528007a0806e15003df481660800047ddddc882f008054df0002f8802203f7d4001a1b8c80000408298030000d88042080059f01881c813a04898000c4dc7d7800da0823e4300028482fe08150f10003d880080800ad907fa9880280800ceb2473f88008080f20f0002a8802a081a02f001994808821d32c000c0800125045114804e0844ced0000c08048367950002c081b10f0002c8800a,
  0x85f55d00014883f63845ec0024429184001e080047f003d788070080010f01ef78800e6a4dec00060800851a88fe080180a537b3000010803a08015910016d4807808018070dd484801e080ed2f00015080480800641008c4080ba08a75390000b480b423f76c002601e2c8011e08002dd00f954806c5489c4000c08000b5026c7c80a40810d401c60804205015378810a14b2bc00520ca9e0003001e600005c080008b1aa38880223ff5f4006e047a98001e08001fd0564ac813c09ed5400d408005db020b04808808030fd03c69c801a23a06800a8080149f036818803a99861c003c0800c31026e44800e3af1f000600854fb3000230801e08017952ad1a4803a08075eb00264080d20805fc500027c86140809b510066d48018080132d0149bc807e0800a750025e8800a0800fef1bd704805a21a500005611626400b435cce4001c072a5c00c01b65ac003c,
  0x5410f000280d2000005408818dd0000a880060813895000ce4805a0816d39000e888030030cd8001808118fd00049880380eee380090c9c8c80052081b9730000e48024a1b404005a52a6e8012e08281870000bc8340080098f00282c802454f6b403aa08003d100542080180813d8d0035508042080337f0004dc802a0c7fd8009401c950004a040f640006343d900052185d6c005c0899a7b00002c80a00801eef01f86c801486a904000608005f300dcc08034080430f00ecb8800e78dce4004008095390012cc80361324b000080880551000140806408001b1239e9880021cf6fc00703cc0b400080d0ccc004625e85800141109b0002a04ce2c006a080013d02cad880028b4254002842792c0024042c54001a304ef800822972c4006208008f9b56f1080305883100172080016f050eec80da,
  0x8005d100e60480564c0928045608005bf2aaa6c80a8081c393000d648046080118100210080540801d350037f88006327aec006e6d5490003c16095800643d8ed0003c080e447000e2880180816abf0003a8804e15c4bc00b6080015b0a5580806c0800aab005ed8802234500c0024080013301e654805c0800bcf08c44480100802b4b0057248018082241d00123c813803669c0036080005308000a3074c59003810dde800c61068f4001e21ee00000a0801f3904bb1c806c08004070cbd54808c0cbdf4000a6f3ee8062408021f50233a080023318d4001225c988000c0802069002e60805801acd0000c10276800600699d8001e0800815002bd48062c33b080024080d43b0062f080223b894400c80411c4000611363000060803db5003c6481020b7fe0009c08001990266c8800408b6039000060806008000d302cca0810a14c9a4001e,
  0x3532c0064080032907047c800c22d46c015c299a3c003001cac4007e08001bb012fa881b208000a709c40c800402ec44002008086cf0009dc8004080004f08000ad032635402a0800071076f208048754290000208013af32863481da0815a210009c88070080127302c8f880200293c8005a01a5240060058724000a080170f0f6870800e0fe87c01180794c4000608153c50004f88024116910001a08018370083a4829408006fb26508482f8080177b03447c80660803fe9002e98804416963000a22008240030080766f00490c803a0afd580006080707500123c8096029ee0012008001e700b6a080e47ccd8800540816b0d002b5080420b9c94000e080008916e3d0801208001990800503017e7d0010051dbc002c22d4ac002401bafc000c39e73400a80801c810a8cac80460800fd902fb68802c08000b508cde0813605367c029c7ddf5c0004,
  0x8003470ae57080ba01a34c0030080016774625c8002093b98001208027730c42a480d20800edb001790802a080e4010006a4819c08008f900374480141e0a340058080004308000bf279bc5003615b340002c338798000a08000fb0740ac8032080c893001330803c0269180202080686b00129c80020804e790011b0803a080038f265d1c80e608012411baa5084260c36837000004814408069a3000e5c80242146e4001c0806e2900270c805a08197bf000a988012088f55d00012c8030022eb4002408075f50011dc8012080028100bef8800602807400244025ac00564dc9980144080022d0532d0804c08005510091c8801208002e70064bc800208004c72f6e30804e2af11c004c955e9c006e40792000040720480042080011b01655480ec93fdb402c4080a9d90004ac821c0800a3901fabc808203139800320806ae10006ec803608b0b930000988082080013d02dcb48012358a400032,
  0x10000130e1c8081200803079074fc0812c080374f000548838e03d47c001e0805a7f0052b080020800f0701f75c800c08122b30006ac805808039fb00e13c833846d614023e05137800020802b550016e4800a0800b991188c0800c08010251daf788084081a3b1000120802418b6b80014237fd0000ccc4e88007e0800a1300a4a4801608005a77fef90802608211a50004f48034080259302781c80a20801837007c988020150f880004080c2530001b0800e3dbd9400700800a57940f14808a80f220006e08004c71b0fec812c0842b40174080bdc005e080bde3004488800244f2dc00460800f6b1c306880481fd74800204ede9801480805a170142c8824e080cb9f0043cc812008f41fb00001481ae0637e0006c36c918000e7b53e4004c041a9c007808001b1008dfc800610b588003608b2e29000024800c080017505b914802a69a2c0000ca5b238003c,
  0x15605c002e080147100cfa880b60561a4012c0808dc50005a4809608009a9a338e8806a13eeac000c080b31100297c802a0806c19012078809218b584008808004ff0290948252150f00020c0800e2f015a2882a608001670420f4802a2c8bc8000c08002a5192610801833f100002208000c102c8d4801a080be0900072880880800dfd028d58807e0806c2b00459c806201f49800780801fe7000838800a08010a5001d048032080127307b7d0815a0804d650003248006080244d0c5670800c449028003e080bd590004fc8010086c53f0000b483240a96bc003c0802ea5000ad481f8080083f0226448252077ef801a0d6cc18000408001af578f40803c080431f0004f880329514ac0030906f6400488f6bac0006080fe95000128803408002b33a3e008044080017f010828800c089c2030000a08016672aec00242a260400020800bc30267c8800c36dcf0008e080904001a,
  0x80043f15358882660beae83000004808a08007cf022a68803a08040eb000654800806b9b4000c0800ae700436c8094080c49900054c801a2cb0c0003675de4400060bb22800cc0209f00046080d8f500357c80143626fc000c566fbc00180802f27001a24805e08a22b30000188048080363b0006188012080010f01e96c8032080038b005c20809c0806155001a488006100002f05d6c480220999625000018803c0b15a000060800d87136bcc805a0497a0001e08708bf0001a482100800aed843c8482de0800fa1015c88801608000a302dda4801408062a50002cc84cc03330c003c08018d90a443c801a28add000520800097057594800223a9f8004667268400380803c6b04a1f4802209c1980020106e380004080078dd017c0802a08011a5068e5c806e08001c101d6f080ae0813e8b0002b4808a0da12000120251d4000a710868007a0807beb000e44803a08000ad1a7480800e,
  0x80031d0259fc807e2efc700144b45768009c082b8370009108012083d6e70000ac805408087710048d4806a0c4a10001e36e334007e080079d76555880720802e850067a4800608073210004f88018071058000e5292bc00761f41900048080059f2d20a080c8080980b00047081181751a0002a0e265c00240801087116ebc803c0843aa50003fc817408054110002ac805c1a284c0210082c72b000b4482822e9df8008a080328d00079c806a085231b000060801e0812c1f0045cc803e0800f294e9698800408004d52f9460806eb8e22c00e40801c1301687480be08004bd4cd0408056080197914095c80220d635000bc0c6ae8001c081231f000360808408070630018d8800c4aeb00000cd6beb8001a0800455b20e1c801208007eb1476b0800a971a0c007e080894d00d68080143d3d38001c080083f05df608084080287500076881020800977002784831208054610045f081ec,
  0x34131c0026cf95c0001202f04400280801327005a3c80a41b8c84012a09a4d00210080019100af50803c080002b0ad4a88018080428304d1d880083eacc8000608121d500010c809008009eb3c0ebc802a080041b005518806008005f30085e880400800e7536acf8807eb46a2c004493af84004208000c101d2d0801e08004fd00a1b480120813f610001d0802e03732c002005e18c00b209d83000b00717700454425a78018c1a283000660800053d05da4801e08068030071e880f21e43c4000c080e73d00077c8006080006b58840080040801cc908bfc8802608002f900928c8006658b20002a0dda0400b808006072bdf3481080ac6b7500000c801a5e658800360800fd9311464802e68d090001a083338900008c801e0800af30046a0807806bad00016080456100480c808a080092f002fd0808a0800af10030e480aa080204d000e788456080636d0039f480d8,
  0x8000d3035874803e1ad500006a02763c0246026be0032a0800bb701542c8062212c08000c0dded0001208182a500107c8018060adc0018154e44004638466000020804b0b00071c808e043d4002c6080177b001274800602e498006a0e2d7c0014080585b00606480a07a3acc00720803a7904315880320465d4003c0801147041be4802e080003d221430807e0800883005064800208003f100fdd0809408003b30605b8802a4f9e0c003804f78c00d20801a8703f140803c0802af1005f98802a0800b8d0b0f2c80180805135001a1480d60802849025338854c634380025e2b8a2c00a2ac2780002608b0c4002a08039ef0030e080240801e8f03c638805208001f300792c80120805bb1000330806ec6179c00180800c5f001d8480480d11c400360a963a10000088004080029300f6c0800605bb9c00500818125000734803608030950008f8808e,
  0x8025f90043e080562491c40006b91ae800060856aa700026c801226c408001863a888013e080d4c50008d4817e0800d0f0053d08320114d9000063c47fc0016144c18002c08004270149008028d52970005a0ca53c001a057418000c080065300bad080460800b9308a33c80260800eb110f5b8803a0807e730001d4802a08016db03f570820015bef001c815b980002208000590507fc80121fb37800147aa170003a0806d4f004c44802a08280c700007880481676e8001207f83c001e0807c6700142880481bb41800260323d4001608009070128108062087ffff000154818602de60003a7075bc00420c808800721cd85c02d67900f8001e01a33400120550f8003207819c00109915b4008c12cc74007808018d902a5a48054082a0f700029c8030026aac000408006fb0049ec8030,
  0x81f7e9000204804a0806779001840800a08006d30173ac800c08e62c00540828013000444800c080005908002dd035a8500c20800b510015d083fa03051c007a1a57f800cc09df99f00001080069c17e4004e0b972800780800f951a2a1880640806b270008d0805a0824a250000e4803208045af0092f880d208059030009ac8016081a57f0011b8804208001e7007b848032315ce0006408193e700043880a401b5b000fa08001eb021e64807208068ed01342880420805d470075b48032080af2b000650802408001c9080020b00917900641e6cc0003608008330304148006ba10f80012080fa7b0012cc807e09a69800420800b6f00201c802619cd48000c080136712b240815408017f51a3268826a080b131003414804a080016700b690816603daf4022e08051f7000b5882b20800a39001c2c801802f34c001e08a5fd900001880380800cc70043488034a0d5200014080dda10043a8800c6927e0009408002f9006b58800c,
  0x8064090089f480d2081363f0004f88008080327b04b26880240f2f00002408008dd800018803601eefc005a04ec88001e028ffc000612eb30001e080036d01521480720fb1b0011208bb6c00120811dad000348801e0807ba1001cd4806208001b115f95880340801a2d006180800208005bf009eb4800a03817800120ba1bc001e08001fd00bbf880260b56fc002a08633430001b88078062e5800040840ba90001b0807408000611f1ff8800c5117f001000f33300588080b327002e20807e082141f000bf4803208046b1009b0080129f85fc014208011e7043d28810e080070901011c806e081663f0000a080482fbc3000120818c2300062c801e11cdd0003023fbf000160664a4000c0802cb7039bc480080fe2540030aa8e34003c08023dd0486648048061684003606e2e8007c0470700068080715d001060806c081e05b000118803a,
  0x290b4000660daccc00221aac90009c08051a700031881e608001d369af8c820608060bf015460816c081ab09002178842c03fed0000ca8fe280096072da4007e08081af0002708002188c240018080016701369480101ed7dc004a06258800184f83e8004601fe9c002ca1f864000a0801459158be08002059a2c00128ec238001c1b3b400026080102108e1e4851a0814add0000c0803860923000b20a77f6100000c800c0800137317694809e080116902d4b8800c05b1800040b3c10000b00806265000460800c08120d700041880a8080154308a188801c08000dfbc100080240807a11001398809e0801d3500211480120801e6d003c28808a080758b015d7c8064083232300024c80024b723800368a4984000a08035bf0448088006035e4400e403b994009012b9c401b808009f70022348058080121d0069b4810871e1f404ec,
  0x80020b1793a4805e054e5800868fd85400940800c0b001c5c802c0bb294008802ed4c000e090d38d0000108040971eb0000206a6e4002a02b798003408631670000908104b5305800a0080d01f0005b880380801e4d037028801c08000590bfd00807208053150161048092dc334801e032f4b802f4080029508002dd047e31015410a1d8009202cf740034067fbc000657e790003c1386d8007839db48001e1d489400140800eb90030f480100801279009fe4801a080006b041230802aafa8dc034e0c4600002a0876441000154800a02bf98005a08010f13c1f2c801e0802eb1028cf880120800fef00f024800e080371b018f9880100800c2500d3c8800ea10264006a0800b6f028a588036ac4fc4002408019ab0050f4807e12b118001808047a50092888054136830001e04cfd400144336240042225b080054,
  0x873d400780800e95010784802811fa6c003208002b3006ab8802a0804c55002254800608ac98002e01fb9c000608000ad08ccd0804e080010702316c80500652cc003408002232893bc807821f26400187e31d4001807727400380ab05c008208047b1007998802c186830006008004a90053508040987a5001222d808c00f403603c00ba0800aa9010bf080ea0855cb500008480329d7d98004221d79c002e08306310000a8803c0ff06000e00cb860007008004c1569640809615f9b4003e35a898012408013d9001bf083b609224c002408072a300251c80ae080cfb30002c080ba080014b02a0bc805271ef98002432dba0001e023364000208021a100afa0803c080008b08000f11aa929007008091850098888014080086905dc20800601d7ec00a60800f0d11b8d88036022e2401260803067009c3080a803cb40000e,
  0x12bd0000080824ae70000b0801c1b29e8002a775e5400c60d621800140800059043fd0800c0802d6502c048803a050c1c00027d6de0007e0800859aba9e480601c009400d21d564000be08091bb000d14806e080a279003788801c023df0001402c9a800640746400060081b9dd001c80814c491a3800ae0801da70073e48150120b240354079a5c012c6baee4002e053fd0000c080007111fc88804808f1d3b0000188024080166f0c702080e00805a6702ea608010080028d0057c0801e0ae1d40042080008308000a328710100aa08414fd000044802805b7c4000e08000e50800445013941004c32c568001a080808d008c148046080064d073488803e0801a4d00d49c80120c465800040800035051fc0801802cdf0000208000490e806c8106080116f001b0080120800493005c1c803c080097715dbb4831808016d900453c80e408052b100551480a4081c28300032c84d4,
  0x33764007e038bf0010208005d503d804803a080008308000c11308a900c602094c00320802f27047528814408000a308006df02fc81007e080029301ea0c802203bdc0000236988c0018095ecc0004cfa014000c02c7fc00ec34ab8400405743a4001208006a3003090804408136c7000758807c08016550012f0801e080010f047de4803808fb90b00001483100801345005a8483b613ca38007e7a1764001e7a198000301dbc60007c082ba77000b588048581598006c080010732784080125dca14008a02635800660802c7700146480080801855003544800a080103f02f4d880480800e8705dc78804a32b22c00a808002a10a0edc811a426af00018381a40000a0808ebd0002ac8150384b4c00860800a611fe80080fc080008304ac6880b2093984001808008530065dc810e08001af00cc188168080085100ae4883a4025dc0006408001f70423a8803c,
  0x809da5000700805a7083ec0024080402500e98480520861c57000060805c036838004e084cbf700016c805a080018d19f0b8803c0808425006620801c080023309616880200808a85005518804c0800dbd1c3650802a46da84003c0d11b40014082bcfd00035c803a72a87800c20c530970000048192080010d080011500fbc1027a2a8bd400180cb934001a081d87300009880160376a400aea52ca000066f212400da10000650e4e60804208003e5080050900ac35004e080003d0ee0008030080042702ed60800a1c63440080080021d139eac81300801a692307fc801a16d9c8016c080096b0944a0804808006ad1aee90803808003df0185608072083388100037480180278a40040023a0c027e080006b04f6f0801c08039ef035da883ba080052f28ba4481e8080006d076e94800a0800049080031d08ca01001e0801c550a332c8014080e92d0008fc801caddc9c000e90b308000c0801db70021d0801808001eb00c100814a,
  0x80105102c1a88024036240000206eabc004e4ded600064076098003c0801db3082e6080080800cf7002db0808e080094fa9a40c80300b3bbc002aaae380000c449f88003c08061e1000b10805c08035ef001bc88030024e4800067f04d400ba06e8a8012a080011501329c800c08018eb1b27e4817608345b300070081960802f0b00101481020420f00060080283f0007b081e2080188f04b6a481b608044f9000620803c0802e07030718806a0642cc004408001c909bd74802e02a93000c008015250dc7d0808608715df0001c48078860af40012080010108001c1050111008e08015411abfd4808a08c10af000060809c080078b6f403880423586d402cc53a0340054044774001008001c908002cf00ba5500141cad2c00549a0964002e08000e909eef8805008069f700da9881ba61e8ac000c040b2400f00806ca10003248276080091d3769e08044082ea47000068800c,
  0x8000e3079860804e080dbf70081fc8036123d68001a081dabb000404800408003a900cec4802419a964006064854c005a7d4ea0001e3b1b4c003808113ef00044c802a080012552f5a08042081e19900083c801e0807f4b0039e0819e0801499000bfc806004dcb4030c085f9c0022187c08000608006850e63f4801eaab8c0000c08008f501c72880cc080462700207083380802ba300caa0816208001b700df3c800a23c62800960326c4003008000110d26cc806808004fd6883048036022a80002a0810e0700044c800a080080500ebc8801e05049c007a0af0e80066080264b03b7ac801c0237fc003c1fa0dc001e05ef50003e080006d080edc80281a04540062085c3d100022081608f6b2000e612fb0c0240080106900187481e00461cc009a5696a0004e08000b50767c4822405d944004e0802c170400a0800a77f70c0042,
  0x8003d7003f6c801807896c005c1c0c3400461e64980030080026b2b3ae880d4080015b1ba8808046020d5400306269040138141d2c0270aff9bc039e08058d30005a88028080041b0042a8806808474c50004a8805a03fb8c00d208079910002908004041f580020121fb80010080021d04387880140802b3301bd0080527524b4008c080017f010dbc806c08e64a9000064801e080082706d3d080ca60fa7400240801c190069fc803e08007cf013268805a56460400a2190120000cc56168000a0800cb5001ddc8054c8c91c009c0800c110042e48224080475d01d87c848608000290ca580801e080b20100bdec800abedf7000cc021a08006c16c5c00020080039700b0808058080060703b910801e01adb4001a13a1e00004080405d0005e8801e08001cf0188f48038123a1c004006b7cc00420800097040488807808012c1009648800c,
  0x1aefbc005c080108500134c802256d798002c08001f30122e0800c08090e9002be88022041484004e0801945005778801a081048d001514808208130450005708042d3c92c0024080cae5000ce4800e34469800040cf0c000060800b11028fd48042090e70002a080da5d0028bc8012033b5800301498c8001a2f474c0022080021d07db20802a7f97ac0036080015d520aa0808a2f2c44006e446710014808059e30005a0800c0800b1b3ded08807a74825c02ee352b98000a08002e7025c14835c092cad900002c80364f7f8000220800cb3017d0c803e0802c0900bd4080040800125013248801808077c50136f880b602b98400ea0808acd005c788028080540d0006a8803e08eea4006608007eb003c10806c3bc9c8000a33093c00080803b7b000d94807008000b508000e376ee05001223ed70002a0cf9cc00183793140006080377f0032a08012,
  0x26d0c00aadb9e60011a4d701400d002b644012e330b500010080114508a3908020348110001c080025902e518802c34a8c000a617d14400480800af1002c1c804e080b1bf0093a880020835da3000724812a0800191080035b01d971013e0800cb9006aec81fa01dc800006080018508001a5044cb500ea75bda00004080113900f468805a0ec7cc003c4ea794000c08010c900102c80140885a29000064806c6e1e5c006619eda80136032ab4001e7f67a0002a0800eed0fd89c807a27cb48001c080d013004620802a080715f0009e480d20808c1700058880b001fbf800400805f9500865880920800557ba88e48040080099b1382ac8056081df270007a88030080d06f0022b880545538b00006290654001028c5fc001a2cdcb00072080634300334c80461ab0e0006e08008dd2d4bf4806008016d9014a14821c6fcd0402a005a16c040c,
  0x810e47000100829a080267b0ecd14800608003e500424080160806023000a2c806001aebc000e080065b0355b880d01752780158039ba8022204048400a013e80400c078f24c00060800dcd013788802425e1b00006080001711ac9c8072027360005408107ef0015a8800277a61401060a32180060080069d007e4880060be95c004411f3d4000c08000d302b25c80d20800cb92e073880280800aed0046f88026080726700030482c20835e0f0003a88038080014b09863880763605040362080041b075a28802e03a71c0012b0de5800080804c7f000898806c080094d03361080de083f6950000dc8094080009d02fdcc80b008026810039dc81c23f99f8001c905d900008278c6000a0080001d080024b1ab26100980800ffb5b1e30803a0806aa3001a7c80960800233016530802c1085f800040561f0021e04fcf4005a080098f191cc08016080062f009a8c80f0,
  0x800679012f44806aa89a8000320804f8700196480ac08f9ac00ba02e41000500803a51000b3080be080040f010e548180080204d0032f4801e08004b1031d8880c008011272aa0c8815c15d8c003b6083809900007c801c7a367c00b6afcb100006463e7c0018081173700025480101a4594001408017630025fc804c0800f17040a7c80380800509080055d00346d00b409c37400962c533000280369c0000801aa10018c31a2d80010082f1d3000078803e080214f004dec81381345cc00640809f6d0024248036019f68001808015cd003ee8800805778800eec2f09403ec0800c1122825481aed6b768001e0801b6b00975c80140efd4c003a134610003002db700048080001f14d0c0802a0806c2900d2fc80a80d8dec000e88f000006c632de80042080114500473c801608200830003488020458ac80024084245b0001308078,
  0x1f104006008003ad2db97c80502593dc009613cb8800ea1a0ec400060801b4700474880a69e03ac00fe080170900c9a0812c232978037e340e6400600799ac00dc022c8c002a08002ef01914080024e04ac001c08038e10013748066080906d000af8809823f378001cbb13d0004202f76c00724ec94800da01f504004608005b301dcb8800c08030a300513080080802195017200804e07d91400348c3214002a0805eb700c5e880420802ce9009abc811c08003ad0285ac803408006fb0173ac8024154e24007a03d5980052080016f0800611009dd500e41003a4041c08128a50021bc8036080206300fe988046235d7c0014082db4b00019c8024085231f00005c80c608080e700139080762c00c40066080033d0148688074081279f000110812c080431f0036588048cbac28000c09ff0eb00001080103c7110009c66d4b80032,
  0x8c02340112048ae000e002506002a4080240b008b98800e081a305000164800a08030bf073b48800c8f3a30003808004090078a0819029838000a209047e50000548122080019108001d30d110900340801a210012308032080e53700369480360819c1f000440804008010af0018c0802408000ef018fa880540802c77032c70806208025d9000c94803008096a900f344802408003371641ac800a087ed4b00003080780802e0303a260818e0803e1d00e49482d00806f2f00028c8210080021d01ccdc820808018f5037e24806c081fdad00008480060306f000540800397003f188032084434001001ad54000e96e1b80004acc8c000020d2afc0042080062f0a1ab881ce4c4f2400303a3504000a08d2e80012080a11100399c80500882a6f00003480160832621000078803c029040002a080101f0055a48044080041b017c3c8016087f915000048802408002e700a1708060088e46f0000308024080108702a558802a,
  0x8136bd0024f88022355d1c006612be98002a080510700bf3480bc04d4f400160800d2d441f90808c08021fb0050f881d208009ef4b707481f8d1ea04003e080142f000c98804e08005cf0f33ac80ee080016f71bdd080e41ec7f8026468cb80009008029830d63208024119658002c11eac00018080033b0d00d0802a0d0b4c0048082ec6f0009ac801208816610000c8803408896d500006080020800eef00104c80c667d03002bc39697800c608008bd03cb7c80b60802e790239208042344d5c004c0382a400ce0803ca7000488804e2536fc00040bff940002080092f0059c080d208003df03451480183b17840016373d40000c0800fb50024788042608dfc003e08002b3015388809008172670001d881fe0bc5d1900000480180a67bc001e067f600010100000b080004fc5700100b425c87800068d4cbc003c080037701910480c009a0a1f00000c8188,
  0x8001c903ad6480068f12d0001abdd01c001e080137b00d340800403f0d8005008033f100ed288004080bcab00399080062e365c00b0080017f248c5480780d67cc007c080014b66f63c816808334210003e4801408271750000ac80420580c000540f8de8001244e33402221568b001360982bbb00000c81260801bd9001938800655a814008418a3440014553ad4004885f52c0012238a980072080049300ec3c8018081370b000214817803525c0044080050b00bb7c81020810f69003fe8803c080a2bb001400828c173508003e08024d90f5d94805e0800241067050800c080008b080013d0d4419001e080026b03eae48020081692b00031c82f431ad14023408019fd006b2c806608005290062008022080030113e84c80360808465015990805a080045d108054802a02bcf8002c8caad000042903b80020344db8002e080370700099c802059d8cc002a,
  0x8013690b9a9c8032095258d00001080460423cc0462080064d09ba008258029a90000808025cf01bd4080040ad6580122084b8c001208011a712d630801e08017e9082ba4800c084c18100034c806c081736f000794805202d300004208005db00507c8038770e6c0054080115f0341ec805a04c8d0002a0800e590a5eec80048f9a84002c0800419570c1c8036080011b080031d041ad1001e081ef3d0014848034082ef55000444804408011ab06ab34801208004e10602c0804608004fd0102fc812e09b9c80010d050a800661ae53c002a0f3ee8010a080085d003cbc81620fb0c001ae31e06c00260826b8003675ea1c018a8358a8009011aca800320801d4102998480ba032ea0002a05765c014e03597000060800e5d000fb48018082303b0000fc801e08063e90004f88042b163cc007808002ef08aa5c80d208373c10001e081c405bd18002e,
  0x324e8015008257b10000e8801876e4a8002a23a0ac005a0800edb06c53080f40800151052c68811a0800ceb09810c80aa08020fb07b5c08036080148d03511480581caa3c001e1cea98003e080d55f00012480a80805e49000304801c0809ce9000654802a0808bd5004b908030275d3000080800eb9007f60801e0800c070527d4800a0801b6b00bc108090080015d0370b0804208002ef013e24802008000f108001a3024e154034024ad4005a0830f23000090822e03dd4c0374bc5c04004208040a303ffe8803a0243cc000e7238f8006408089cf0083d080420804d830003cc80021580d8002a8626c4001e108d8800240809ac3000950802401ac080018102d28007c0802b4f028ce0803246b6f4004c08005032554ec803c0cfffc001e080badd000570806e10a95400520d9cb0009808007573b93008010514860004208000bf01c104804e08015d70539408006,
  0x40d9c000a0800b29009528804a0826c0b000094808a088b6010000a0804008008a5002d60808c0475480010080002f1722a880480802615015948804208a5f43000024804a067000000a505044000c1a1a8c002408004eb011634800c080058f015e4c801e3e821800600803841026b08807a080074500427c802a615d30006408018d70aa958801e080169300372c80420800d4f0059b8801408082fd0069808022080835d0026f48080080091d00b98c802808005d508dd74803008006ad00b154802a0803e1d0181c880980800083026758837c080ebb7004cb081760801b83015adc8034080cf790026ac80f807058c002aaadb38005a0a2364009412a314002a089aa800440806d0f0212c080486d3fd0002a0268640052108a680006080fa130010a4800e080103d00ba10800a0800a67002bbc800e08001070defe0804c08109790000d880360203f4001e8b2660024e5881c4037e,
  0x8ce0640016080107b014b68800e0251cc001e080016f0112a08040080260f000660801e17c61c000634dd18000633f57c00a40618f400600803b2101417c80a208001f3252640806408012bf00d1588060080010d0842b88188080153d009b78857a0265ec0030279534000c0800175086e2c80020801159003c08800608021dd0e3e54802829438400a811f33403180811e6f001464803e8762e0004c08000b5024fd88002336224002a0828b0003a08011e70143ac8008029024000616f360001c080049d05d678802028bb38004e080095f0116e4804e08018fd0034d08072080015b00d02480121c4ae800160b8bfc006e0800a99008720804201e49c000a08344dd0001688044034b80002201f44c001a028318009a1872b40014080012501783c801228000054d3d088090080562f0015e8828e0a27840156daa02004c2,
  0x80060700d42c800a08017630094f8800c080002f051bd080720896b6f000054801208031a90020b88026080bc77008fd480180800f4f00cc5c8006579f40001608005ab0076bc8024084c3c0002619298002808000ef08001190357790374080051530e6b0834c6b2a2800c01ba0f8004a1bc52c000408003c706dc748060ce1a5c015ea46b600012080035b0beabc8058080315d084a44804e08002cf071c70803e02e7d400280341ac000c08007c9026e8c803208009a31f1218801e8f0504002e0800871297c90802c0800ddb002c0880300809917000988801203c92c0036080621d000dd8806a08001c9080042d011f05000c08012c1000ce4800e080074527b2c080180807f39004bb081ce080004903370c82da08000e5033540812e08000e30218d4821405577c029407bc6c0006224ef8001805e7580006083cc37000654801208049df0043c8800e0ba4f40006dbb90000100800eed0211e080fe,
  0x804fdb00037c8028080d93900243c801e1d6970001a080011b0812cc801201c65800602201a80010b074f800120a96d4002a02b020002c0829c0f0006e8804c01b9900084080030102a948801408010a5040a00803a0fb2d40068080009d02b33c803a0392b80020034a38015a083f9d900003c800c0823fc900017480420329280068048bc800241ae3a0013808008a501171080a20804087000d7c802e0807121000330801808002e70272a0804808005573abd50801e0801d8904aafc80549ace24004a0c25a80034080044901cbf08024705918001808004ff05ce9880781b8f5800b4037da0033c08001750f32e880e60803e770011ec81000800a3900195c801405ca140048080164500196480360800ae70a146880ba292a5c00180802ccf00073c83422aff70000408a5fa30000a880ce0803635003ac480100800abd07449c802c080071f08fcec803c,
  0x206cb400ae097a78026a01a074015c080a5c100062c807c0e412c002c89080400280804c01011a3c8020b7b09c00040b364c021c01c38c00e602cb700018083d579000160805208013570040ec8026269ab00064080005308000bf051eb9002c081c9870000b0801c08037f7000618801e319b24003c08006bb00855c80180801183002d0c80625b0790034608007ebcb6664829c0806779009c1482042256f4005408008210de94480220813801003768809849c8c800420801a0300193c8072380b6000124e59ec00641b026400060814ea50014b8803608008e9002dcc803208001df0205288046080026900fa2c809c0800685054b04802a080091d05e380805c01d06800100802027066528800c0abdb0003001a49000200803d1900041080040359b8009684da34005a0800c7700c0d88074080059f272ae080840890bd50000b882d01c8598058e,
  0x536c0008208024c5000abc80240802b6d0021b480180802905025cbc80960baa08001e080472f0026dc800608006cd034b308048080650b0021c0800c2f2758003008003550056b88066080023900e36480500f8f74004c08150df000174801a080125f0098b0806c05bfd8001c0826767000780800e0fb54c002e0803ea102311880500800337325ca8803008017cb003d88804610c29c000209fda800344cf35000920806917001c94804c09d7cd700000c808601c89804421480bc01b8087609900014c822241eb700012050af4001c0874ed90001a4802a0532e00026025454001e08000f1022ad880640800295080036d00cb71002a0800f7f01023c80c8092ad4003a080020904ed68807808003d18ee018806e080008903677c801c08086990095ac8002048df0003419b40800080800443a8cb18801c0f330000840802405006e28801208000950c486c8042051e700056,
  0x5361c007a050f60003608008e10267ac8052103650019e022af402fc01dbe401240822d77000384800c5b2c9c006238de4800b2080300d008fdc80320800371017530800a080cf7d000354802a08028ed00e62880200800821005d68803c0800e5d001a30800c080298700218880180800f6b01df988082080bcff000264803608055670101e8809e08063e900c83c80524fb918003243f13c004c080089b1a634c80a40801a7b019e8c865a080138706db4080d8080061f003c70802256325c002a160008000c081d9e1000ae08050,
]

theorem S0 : RSFrame.seg 52999632000000 52999632997582 0x410400000110500114000114100000514510014454144145000045155005155115555104545555104544555545444415551510555505145151555544544501455144105054154115514155541510114545545455515545105511554155155554545514515555555514514154151504155154514554145545515414141454555554515555411554114155544114514554105455514505115415555554550555515551544515554555555104544514541554544545505555415555545544555155114555154114554555545550115515115551545555140515455554555155554515515155555554555455455555555555555451555515555555155555555555544555555515415555555555515555555554555555555555555555554555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999631991808 0x0 D0 7527 = true := by decide +kernel

theorem F : RSFrame.finOK 52999632000000 52999633000000 52999632997582 0x410400000110500114000114100000514510014454144145000045155005155115555104545555104544555545444415551510555505145151555544544501455144105054154115514155541510114545545455515545105511554155155554545514515555555514514154151504155154514554145545515414141454555554515555411554114155544114514554105455514505115415555554550555515551544515554555555104544514541554544545505555415555545544555155114555154114554555545550115515115551545555140515455554555155554515515155555554555455455555555555555451555515555555155555555555544555555515415555555555515555555554555555555555555555554555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999632 * 1000000 ≤ n → n < 52999633 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999632000000 52999631991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999632 <= b) (hhi : b < 52999633) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999632 52999633 RSData.cov b hb hlo hhi
