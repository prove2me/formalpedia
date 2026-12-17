-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065408
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:15.302662+00:00
-- url     : https://prove2.me/submissions/15fe2ee4-ce80-47c7-9260-5ed48c9c43a0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065408. Every even n in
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
  0x50e620003e3a3abc001208b0005000040800a08008cb01eedc802a0800a6f024fd880540835117000090801e086fdc30001ec800e107338000a08012b90259748006080103f126af8801a0c09abf0000048064498264006e429da00018080033723c1d0800c79d998006611ef9c006402292c000608001c95351b8864a020d2c0216135f2801740803173000650800408005810c00188048080082703397880080598780006cae53c004c080193100cc9c801e080001d08001850b4e8900368bc68c00060800b571a1d50801e08000e3014ab4804e080130d003258803ed337a400287f00bc00020a8ecdf00000880100839b8d0000a8802c4154f0000a08017090cfcb4802008002bd0090ac804219acf800160816840084337d9400300803c110006fc80d20338a0004e08004b100bc34800808004e1006614802a088617f0000a0800a0800815009aec801e22d490162c,
  0x800329004f808084be4808027005f508004a080be6f000844805e04f458001289f01c000e0806fe30015f880040802351013500803814f390000a04155c000e71fce00048080028300cad080dc127848007202c34c01820801d7d00677080cc080048b080076d003a1900ae08000c5080028705182d02da08211090002b8806e080052903d8f48310080105100b1b4803c089022f00005480600804a0300053480320812f49003fb0800408047050008b880120802335012264802c082b61b00083c8054423ae4001e9f07880016080172300b34c80d2230898002c08572a70000e0801207cfe4001c08898c000201c300000a027a8c004e0800d8d041190805a0805219002724804a0354c8006c082e3c10004308048275c60011e08063e90209f4825a0852ce50000b080ca080065500ff5480da08004ff035b18859e0778bc000808016930a9a5c802eabc240002c10d2580004,
  0x800e9b0017e8800c08001eb1810b08012080024b010824818e11a790014e080034722c80c80c00831b4008a17748001e8080286704f150834217c9fc0028080015b08008ad00a375003608295ff0001508020525670003408206350001f8803e081c8050015bc8046aa8ec000421831d400de0535800012304a940072228c18004e08006d30fec4c8002083eeab000058806c0800043080004f429b01005808010a54139d08098080244d00142080300800d0f094ac080660c70dc00580806d610160bc8012080089f2522a0800e08005f33c20b480247d985400e808067df00c60c800c08010af217554801e08004c7046d88801208084af003b4c802a082268b000120801208003d10d17cc802a0839e8028a0800a7b03443c8028080113902021480420800047115ec082d608030e500a47c815208004d50297b08012081c6f7000c1c80940800f47000edc801ac1edd0004e043214001e08004c1ae1a4880300802665000de8801c,
  0xbca1000d27de03c000c0804963003e0c8004080119b015ec480020974dcf000028800a1f3f74005a0801b23088c2080300800cb330b1c0809602b95c005408004a9004d048006080f755000120830624600c00380804165003ac48024080189d01e3f4800408a8bf9000054804208002a118ec70807208016e50010ec80a20803f5f047388801408007d3956b4080b80800e6b00165080381ee1a00004080346d010d28800808cccb5000088808e073314001a082ed570008988072a343cc00a801d01400128b70e007320805f1101d05c80240825abf0002ec802a032aa000280803ae1001b30805c03c2380198080044500c5f8800a1bea540018080008308a5948018080051b003bac802a0800acf00e2e08008329ff000780800ab504bfe08016080898100021c80360bc358001e1229ac006e3f6df0001009141000a2086258100009c80200804f7b00fe0c80b20972a80030,
  0x203b4005e0800bb700b2b0802c082528b0009588024083421d0001f080180807e6100446080280d5090000e080041b04f744806483fcdc002a080258103ee9880361afb5c0042080af4f0001c88170080abd30003b884d46d9fa0005e08043b5002a5482640829a8900006c80140bb747f000004800a080059f047520803c0d9758002c3e51f000340800bcb0ca0088098305a8800c4080008308002590209d100366f7ac4001e01f1e8000208062db00047c8042080016f080082100c80100120803bff001864800c2ad38400160314580044080080f39c65080340bf41800ba1a4b9400e60809f530026a8800461da60000cb220a8002c04a75000840802e190005c8809008158e1000d1880c603c00401240197c4003208001bb02ab5080fa01bf240108da34540072034ea8047c2df37000120caa140016080021d0090608026d84dbc0072,
  0x80160f0c2e60809c926eb8009a4573a400a808001b708002bd009b7d000c08907f70000248050b1f6bc00460dc56001a00800e35000fa0803a08001f305316c800e091a343000010803c2316680034084fe1900003080600801169028f5084581b6c400078080074f0d1750804c3baa0800500653a800281781880032156944005208005fb007440807a3ce99c02a00800fe952a1ec802204e438000c7008f0001208051e300306c803c0800c890bfd3c8020290b1c006cc566bc00640802047000c848006080088300586880307927f800480800fd1003018801208005e71c97648060080b73500063c805a080317f000ba0803c051138000208004812c65dc809a08012b900279080b4646c680054c6cde0003256cc0c004008802a90000e4805a0981b5b00001880ec057650004814f6e0005213bd1400120800287080038f008b3900de0801d75001c2c80f8,
  0x800035080007f1dc1ad0004a1001c0038081be290001dc801008007d31cc2e480121fe4c800200cee2800fc097060002a0819dff0006c48024080119b04f27c801808012412ac3ac807208005f30028908034029ce8004a03c55400360800a9f1c2aa880360634cc003c02fec40132152d8000220800e7d018a8c807473b3ac002e0214380014082fa9d0002f0813016329000180960c000660801f850018cc80e008000ef080030509bd75005401e34c000a0963643000018808a0800e8f001cd4801205b8c0002c080741b000e6880120800de7291b0c80b402ea2c028e029e4000720805ebb0014fc823e4114200066081ca71000f84804a08138c7000400806608006cd00445c804620497800a80800ad90266e882b40800eed09be1080540a252b70000088004080087107eb4080143f97a800400801bef018048801208000ad1231bc800ecbd4d80028a8b4a80014,
  0x83d93100044c808a080017b080095500b859026205e74c00566a6b2800a00802077024648812c08033c1001980803209328c005a514dc8004e28844c001c3edf3c000e098cc8004297c91c0012080136d013430800a08003fd00e55c807203808800480bc92800063a8cfc0062080d4e7002ab8802e08031090748bc809208654a900020882527035ac0178080af75007d6481260814b87000558802408001010348f081d632044c002208015c5004b60802c080319900d32880608b8c08005a0805aa300d274809c777eb400660803a1502255080824b4adc004408013d90768a48028561594002a08d7e0001a097e34002e08000970d61d0813208000c1013f74808a080006508001af040ae9061e0230040044084bdc700004c808e08000351acb6880786f9a9800064bf0b4002008193bd0007ac807e08006a3966d40800408008590a23a880c808020ef15adf8802a,
  0x80159b15d8208252080892300280c800a0801af3001db880424e3da4000c0b9c94008c080073703553480160241c80008028c58006464df70000e0801d53031ad4801e076d38002e08001c900fb7c801808000c5042c9c80d227eec8007e08216f700012c80c84b0514002808014332fcf4c8176080259f0062e085a4135258003c0830383000420800e03c3dc004c5e7fc4003e08005d500c0d080ae0d6db4002208954530000308066080010708001a516632d0050080293f02c4d4804e2fde7800160346d4005a08006a18906e8801208002d7aeb12480063d4958006033f6a8006207cda4000c080011b02411c801808093c700149c80404867bc0014108464007c0862603000234807e01c7d0001e081013b00015c802a08348710003c0805c31a8d8002a03a34c004c05dcb4008c08004eb003aac81ea0806caf0004b08186080005308001cd0460150104,
  0x858ad400182ef58400140805213007fc480360801505046d188274ab315003f2080025104621c803404218c00800800641b1821c80e80830b05000114810e0800971016d88803e0815f2b000274804e614d80004c0800c5b1e4f98800e953aac00283369b40008032b7c000c080244300dd6c802e080091d035718805a081f7ab00008480605d9dd40026080018500c358803c154f40005a0d45b400120581d8000c15191000160eaf0c003617521800360797040056039860006460eb380060d82bf8000e082097b000e0c806078bbc4005e0800e171bb400806808006c500533080fc09159802f2083e9870002dc8020080a72d004eac8148cd985402a20e6e40000c080095f141688801001d5380018025638005603820c003008000a709557c8016184b60000e027d8400040c7c5c006e,
  0x2cfb9400040808f4b0086dc80b622d6e00072acd704002e08008dd13c560801a0411a4000c08071fb0053cc803442d5b400065fa960000e06cea400100808699003d2c8030688734002a793bf0005a0853a190000b4801402a5e4003a08004450040e0806008003e53796e08006080109100a80c8008055f94000423ab6400660806a93000330812c021fa8000608087f7007b84803209103bf000028800a2aad640282088e63d00003082400802e79000b10818c0ef95800240800bc3268b308336080e1e50000fc801408001e7011adc806a0a3c68001a1b913c000614d688009a0c7d4c0042080125312d770804890bf4000021d4be400602de164004e08060230060a080060816a5f0004fc807e03e55800b208004270589a4801a08002bd00c34080180802fd100061080660802f2900c364806664406800c608023450961cc80b8,
  0x247ec010433e5fc00102494d4003093c9b400aa080068300cdd8800ccadd4000ba2f5e2c005808009890dead480e6934790000408ec0e3000018801208007bb09cb9481260800251080037302f179000e7334240028080027725e27c800203aa980078079798044e182a3c02d0080fb7500273c800c0ef58c007413469c00347089b40092094276b000010800a0802e5b002a84800276874800960801e130055dc801ed840f00052080064d10b08480381aaadc002a020e1800180976b8000a1b71040008081f04b0011d4801c080c7f900396c800e08c2a00010990c00002008dc5a300004080ac0801ab9005bc880780b2968001408001f7b9b21080120800dc7004a448012081343500354880401950d8003c110d3000606db0f001b83e0260053a0800fa1006adc82ca08000bf022af880281a4ee8001a,
  0x8004ff2d2090813c12ea18050c1023e00108083710000a08128a100015c8012080044500e3b8800202ccd400182ef2a4008e08010c900589880720810e770022a480740800b3f0014b48016030f90003c0e335800801e04d8023e082ed3b000084801208002a108003370352f900320802e3301960c80462b8a3800085ebb180054a7b9f0002402f37800520804a450010ec80440821ac70001f4800c080286701719480ca8130900006080c64004e127278000c080160900af5081d6080546100062c80be081b419000528803e1de844004608002770e0d008006a9440c000c08018c70062ac807a0801c190014a88094080026903c3c082d208007791685ec826a08144ad0001b8805814d288006e0369a4002a08041150043a8800c180250001c080468d03b8f8800808048190022e880040a800000845c3b080096080028113530c80240e94e400a8,
  0x8004cd040c688026080026b03ed5c801608368510003c08050080031310d420801201c02400062819b00042092a2c004608007cd01d6a0807208019cf008acc80ce2e6c6000be04f95c05ee02a438001e08002ab41eb6c801408018a70024bc801838473400420808803003d708078146c0000480ef8300030080078b06ba108024028ef8004e0fa304000a2e6c680066080033702e14c800e08000bf01427080d804e680000a08006232d0b9480a4083d62d00004c80a20805419002da080120808b2100149c8084c9fbe4007209521000220801de1044fc480182a846c005c08198af0000c4802e08001eb023c588036086cf55000024800e080098f12dac080100297600032080199301c2a481a20802ccb036f188008080012503ebe880160244bc000c68214c00060834cc700007880364385f4000e085a133000070803608367f30000748016080018d013d288044,
  0x80dbaf000f2c80220800cb5001a8880120801319021d2c808a0809a4b000bd080b410de08000c1824f000300800397007650801a02d1c4000a629ce8003c833c100012079ddc0084080ac4f000c3c81b808028750053bc81da08088a500d040824a18e8bc00308b34c4005a08c4fa5000048801e3d49dc00a2087e4f700010880443854300010080467b02c8508078019980016e083a6fd000174801a4c7c50004808b1d3d0000208066067a14000a690300008019420000100800167290a6080500c23c0000c08002693d8b7882140800e4b0015008320080aec5000440806608022e500aa44816c659b8c004a08006df0021c8802e0800a631b35c480145bceac002a0509b000be129abc000c47af3c0044020c9c000a2050800018080115f013b9080180817d110004e08038056d50006a03843c006208098510038788070,
  0x8000ad08003a1015db900400828fb500031880180c94380042070554002a1bc15000501e43d0024c046af80028663b88005408000fb09cc00813208005fb00276c800c08044830484a48054080088301fd94800e080bcb9008a40802209519c01740818f350002f480aa553e4000400393c0000e080015b1cbdb4805808005d100954c8012080095506bbb0802a01e1a40050231554003008016191d933c81ea08008c31e0678802a08051f700056480c05f313c00480801445000c9c8008080155f0015dc8046080020900f1f88008088bc2d00002880ac080864d0036c08002083412700018480820800599076ab8805069f9b8003a26d1ec006e75792804204a3f3800220a2747900000c804203ce40000c760bd8001e057bac003e0800a39026b9080de01de0402e25df190010208481450000dc8004080694f00090c8086080029509fae8805a03e7a4003c,
  0x1553d400120333d0001007965000360800251007fd4800c08002090605dc80b4080569b006bac8146080096b487df8839c0846ae700004080d0080dac90002a080ce087fddd0000f4811208000c707812080480800a630d35f08006bfb65c003c08002390168b4803207b778000a02f2ec001408011f5006eb48040091d1c006008010bb0b08ec8086684aa0004c0856f6500016880440805cd1001c40806472b9b800860809f370033d4802e054630000c9c13c800200a520730000088028083d8c500004880240801a231414208006170f7c004206b67000442ed3d80138080049db500b882643d6d9004740bfac80024157f60002e12e04c001802d90c00a40809241002fb48042600bc8002e9a676400240830f410001a4801802c37c005a080486d013440801e08102790006fc803008040f900375c806c0805b25001dc480440800e8f004bec8006,
  0x4b17c0250a1526c01341cea94000a080007f0c29e880020ccec1d00000480160800a1f00c1f8805a56df3c00da05450000820802c570008dc8002085b01b0001a8804008042b503688880380800a6f00b4388030088c5800347a22c000086691f0001c08037d5008fe8802a0d3b54001204f38000480bd57000840800593043848808c0800f4303817081300a257001b8024100005208005db44b59c820c0cd1fc005a0800233013a508058243360006e086e2ed00007c81c07e129c01689dbcb4003602ba880012a50e1c00f2080db55000f408018340db0002a0a0375900001480340808e690035c480660379c8001a0800337015fa4800408009ad2f48048044683b54004e07cbc80004080022d080026903b3a1005a080302900afd4805a08002f96e0328807404f8d000fa0801393000b7c8020759ea400d8080004317cbc4809c,
  0x78f7400c0090b1010000148070080045d1b311480480803853000ad4800e01b1580084080b1f10061d08078080004308005bf050f01001c08013c309a188803c920250003208161270000a4800c1f04b400960801591144e48802a02662c0060080ae71001dbc800a80bf800048080327700e010800c080c85300202880308d7f98000c080125f0098a080f608006112fa114802084207401420816c45002250820608062e9010784804e02f2b8009a0800377008874812c09b9f4039027309c001ea49be000440800829003c88801c080138b2927a08086080157f00122c807c476ff4004a1307c8000a080028d00570c80200815bed000284804208005b3190690803c0801471032848800a154a6400120318c0000e0809da5000b0c804c080819d00081c800c080003b066b348078459da4008c2442bc03f008052db00412c80480803be30010f4800c2022bc002a01cfd0016e,
  0x19692c0006080007108000c72895d900122bcb240018055374000208001b70099508028080013762712080e4080814300172880060905eab00002480a2122208017603afdc00362794100064092fa8700001880202a85780700ae1278000c0800295077df080140803e1d047af880042d5a600002273d64000a08001fda449a8800c11fd3000300804d8d0098d080080a6e400034080006508000a779dda900f808000b308003a10519f900be081a101000354802002eb94000c430d2c003c13aedc0024245e6c017201bed0010e02fd54003608005f3007a88801a58967c009c0800511002c3c815c08640d5000044810602ae58004e48450c00ba08002e305af4880560800e096b9224801e2825c0002886c190001a70888400840802c0f036b4480b4080035917dfc4800a08004bd020bc880140cc67000280818ceb00054080380ed4300366,
  0x433868003ac8a0b40012021600001a02d28c009a0ba828006e34dd1c003c0caf7d90000048078032c5406108f181c002008010c100523c80520800059c9baf08068080044901cb808004080103900e23880260801931115abc80042d942c0012080009521cc008002d2ff34003cd1c3d4012c0d46b4011808002e70417fc8044327c2c0042d4dad0002802c82000b00677c00022080103f0bfb8c80423bc9b80096080034709150c80380907a77000014804e14e64000280315f0001808006c50282c08092080cd9300028c80720800815008ba884fe08011a105aeec81743a81fc000a08000254f1940802008001c1229780801c2ceab8003002cda800da9135f4000a2ce1a0000201a7340034080111502dc3c8048081b60b0010bc8036080017b387528801a08002330273dc80a002a6b4003c0f9da4003c,
  0x93b69000940801cc9001308801a4aee64004610ada800ae0460740044059d94010e080187722b84882700801a4d022f5880fa080098f3453cc801e08461170000a8800608014e7007f44803208001f3bf3b28846087d9f800142fe040009a0c029400243cdd04000e1292f80022080010d063234800c1d1294003e02b190001e0a6f4c00f0080089b052a748046080008b129bb8800c08000f1095a9080360801499003594803e317798003408397490000c0801e0801d71008cc4835a080033509f330803e72767c0012080416b000af080220b8314005a081c08b000a688044080072700c79080241c8fe80070bb5dc80258080177b0029b8800e08052b101429c803c119794007e0810c6900188880400802c8106d63880140829af500092080420806781000f64807ccabc84001a08019c709c3b080221d61e40092086faa50000288040080799300127880f8,
  0x98f8080044081b13300055080d2085d540192080065b0bc078817a1edffc0048311f84006acbbe900032081c4150006bc802208d14c1000048800208022f70011a481960802a73006a688048022698003e0788ec03e28de658004201fe0c00440826c400101a1da400360800f531c26f0801e78e99400080803e2900076c801e034f580040080033d08005090051d9004208006551ce51c8072080529d002400803802fcb000940826f8009c08002f500f810813eb6061c01aa261c60002408045ef0317588006a352dc0044080035b9f7ffc8066080247d0f8cc881200f60f80142036b64008002810c015a080215b004d4080b008000ad1d74a0809608016a926e3dc801c08040eb00285c801e0800bf55d0240806604bb04000808064f100e1a4802808075a100033c8056044198003c0300d0003a02ecec0038036e14007e,
  0x2800005b5866080900800b9b1851c0808c0800f250044a880d87ef7e8005a1d6dd401f6080329f051a98817c957560000a432c24002a0815203001b78802c9a0ee000e2080723b000c54837408028210b356c8016baf5b800b40823ffb0005a0800205914c00120800b89044818800a024c0c000c061854002026219c005408002b31e32848028080001f178f8c81c2020bb0010a0453a401b4027dbc0066080e2190032b88060083e46500028880320c181c003c027f44002e157ad0004443281800780801e2f002c088024087c43b0000d0800608182b1002074801208009a3a175e0801c080065308c89880da0800d8500337480d8102b44014a43f7f001ea080375d02643c8042058908006e028d0c009408007c3503ae4803c084155d0001d4800c04f4340018080125f0105fc8006086f0cb000078808608001990c3c74809aa81e780018,
  0x8173d700013080280202e0000e2cc74c00460807b770045188018080b579001c0880600801c45000a6880320800af10d4da480f407494c003e080cf6d000ac08096080634300046c8060954b24000c08262a90000ac806ad44d9801a608003370fe1dc80643795240020d1a14c003a507c600020080166908ae20811e924dbc000e080c93700119880120803e0504595c8040084f83b0000fc80380800a9f3f74ec80fc05f3b4004c30aecc002a13e930009e080025f0172c48034250314016807e50402ba08009ef0424b88124d34be0003e080285d01f0948006085d780018494ee8000c080061f008a10800a076c2c0036ca857003c00804dfb0111f0806808001999f67c0800c3943480022080089b00216c80245111c4009e08224810009a080a008000f100f8a0801a080030123854c802208043e102afd880c819125800121d6c44000a,
  0x14b7d0001408008db20ee8882560805a17006b1c827e0804d3302cfe0802a03102402560800101080029307f1a1001a08001f300af84800a081e51700088880380804c550367b88084c37ea000ee03c6cc00c20800a1f01f3c0800a0fa6bc001a0805cc300f6b88046080153700164480aacfc3f8000a08043a902655c80180809c9d0013d4805a080073711bda08068d4d1f0000a151be4002a080004f080026b09eef9006c08008ad00549080140b0cac10000088124029d6003aa08002830bf7ec80281dc094004a8a23f800340821941000600803601ac04003803b414016c08020ef0007a481e6679380000e080219501cf3c8004082831300048c80120803cb500ade880680818c7100015880069f991c003a0808aa30001f8800c0266100014095038000c080003504ef5080240819637000248806a072dec0186083bf1100028880a8611d7802cc208b8000dea8da5400ea,
  0xa8e10000e0803b590625dc800a080018d02592080b603b4d4000a080fa130023a0802a0801e070fc66c81aa0806c9b020838824608006495f9664820a08009a90427c881ca0a337c005808030a30014ac8048080018db0c19c8026ba5848006a08000250667d48036080144d00cd0880143c9a900172080122b2b91c480aa029d68000cd5520000160800647af5714808c080fd19001094802a0800e7100a8c88096080042d011dac80364abe7000642540e800140803a2701a2a0801008001a33f2f40817c14c428014e08011d1028224801808016ed0a442480260472700034080008b080019114da69024208010a301573481da6a159000e2080095f021b4c800c08003cb19428c80c014304c006c08005f34150a481ce0800c31008040800e0d9ed400720804513000d40802a08005cb00a504806008006b901480c801c08113ab000abc801408af93f0000bc803408019cf003b4c80720800199059e80801a06e794008e,
  0x80050b007e18804e08089270079d480140372ac001816e48400a208003f10bf060801808002413484f08088080045d137b2081f2199854000201c388000a114ad4006208016eb00902080061fc0c400cc04742c007e0800727032a808022a9026c000c1d5c440042080100f0014a080b60800829026dec833a33ccc00014378a78001808000f1012398801203855401020857287000040806a09a1bab00000c806e0355f00100080017b4bc2108018144ea000264de6dc00d008001b105123480ea08025010092a08168b686b0005650f74400340816fc900024c8092457528000408dedc700003080380803b5f0012e080240800259cc9448806008015bb00f48880184c3ef800a6034b8400a80e75ac02540bf8bc700000480e27e4aa000180808a4900b5b080260ccf94000c0c1060500000480901162cc000cb9189c0022,
  0x803623007bfc804e080189d20bc8081380456f00392080356500059c801808014d5001b64800a0802ba300076880200801efd0020f8803603f914000a0f7e78008c0a2216d000010801012381000660858e61000084804203ea600014080bc8f0079888036055f24002808002691ef09c80bccc4714005a0800a7f5c17f0806608110f500014c8046ba9b580186080160f0ea57c800210002800240371e0008296a62c00620801fe100096880a0d3261804281df938019c094a445000030802c080207700d8c88004076fb000300cc6f000d4080008905001880580800c7300133880800802ea5014788815081d0d8005e08016e1002afc806e024140009c0800061080014b034e59006477dfc0008a080070907a2a4801408017f30124b48016080349d088b488074022b500022080707900051c804201f8d8003608a76b300002480e00801163001f2480b80802f7500672c835a,
  0x117b840036080285b003b68800408004bd1bd8908038080feb3000ca08046525c0c001a15e2a0004c0801b4713963880080831cb10006c8800606295c0022080064101c6f8803c08011450063f0807808000ad080067f029dc10006080353b000cfc80b008000e54af81c800a080005925224080987f8a900042080444b000f348234bce0ac03160801445003168805c080060d0fc7c0800a0800101660a5c803c1ad8640006080244301d088801e76ce9c00c603162002b40800a3909a3a880a8150058004c0947c6b000030801e09e8bc0006080028d9012a88032080006d02dc44800a080002b080003505ea11000e2d23d400540800871042b0c80be7090b0005c080002f158ee8801c0801acf1db560800208069890024a4805e0f28e0001e3d2f240006085819300007880260c106c002a080033b014078810e0801fa500161c82380800dbd04adcc80f02627f40056120be0001887b5f000ca,
  0x9096000d24e10440110080010d01a59c806a01d3580050bf7a480040080d4830024a8800e0800fa700b18c801608000f103c9608026072a54034e08256310000b8829e080286101d25c80600a4d6c0044095dae900001c8054292754002808071c300108c803c080040f15186c8008060a7c001c16343400420800371026bf8810e0800fe9002f7c80d80803a4b000e4c80c80802c7701c1248030058e74003613feb000420801c4b003acc801805681c013c0230ac002408003fd58496480260e0f50008808000fb08001c9014101002c0ac73d9000008802a08099f100d4d4801202dfb000160865f710000cc8090092d0c00665ef99801260841ec02e403f0a400ee08001f7176388802604577c0090252af40054095fd4000a28f2000038a7ce10001008002dd2c529080122f2b240096086b2000ae0800c5b012fb48200,
  0x80177b00522080729802a400660800fa100105080da072f64004808010f30a2c1c800a0447180024cacfb0001e08020330221dc8032085ea6300023080129447ac0024be514c005808002e3062b1481a0a6709c00460805c7700187882b4080065b529d6080ae0800241080033b00a0250012031d20002a10117c0046080002908f6408096080027700d2e4804a08003d702b88082a008005d102044081bc11e0a80010080134f001608806e5044fc003a50dcd8003c086b591000060803608003291df0ac801208001df0881d0802608ae08f00001c8072089086500002080100802f27007200801e77a3cc003e08b858f00002880580368e800b4080064902db10803c0a3d8801742a201000020ed334002ed42230007e080006d080044f02118d0006910848000e279ca4006a080089f0235c8805042efc800f00395f80066080a10b0001fc800a08005a7076968803c,
  0x80115f3ece28800a049bb4000208000352cd800801e0802fb30878d4803a554df000aa3dc18c004008135b300246c80620ba478005a0802cb3006fa480160809cf10085388042080366b0106ec805608003a1073b98800408001e708006c5007fe1000e409784003a0800293080069d009331005a087309900003c86ba0803ffd00100880060d923c004a54f33800ba603df4001e609d88008408000c10823708156ae3a64002402750c006a083aff30001c880c65cc55c00125648e8004e073c2c001a286b28005404ce20000407dcb8003010000111f34e8800c253920008c01eb08004e9554840030082abdd0003ec80280809103000b34800c0dcf8c002c11e42c01140803139031114812a0827f95000b10807a081822100224c813825e07400125f0398054a0802969001a4c809c3a839c00320ff7a8000c7e32000010,
  0x27d38004a01ed7c000a08006a3db7ad081dc0800dc7001688800a0813c69000114807a2b45d000300802a8b007b1080040803dc1013a28807808021e90014b8803e0805bc9007c6c8012197d38008208057ef000cfc802a0838ec700006080b008191ff000140802208229c10000e4816e080160f028aa082e8080095928edb080600812d250000f081d608c76db000064800a08002a1dafd9080080800293136e40809c0435e8007e080013d020ef4816008002ab04e86482060803d75006040806c08074dd0078588010b2cf0800081443880028085822900004880140800c2f363640800a02ac5400240805df100098480de0800083062868800208000a7080052904b45500482b8c04007e080138b0137188034209d3000560276c4007c0823b8d00027c800601a700029015c22001cc67fb78009c0800ae500af5082d828fd6000180d6af0005a0814be7002be4804608046b1007a7080b61754840036,
  0x80a309003074803c084ee1d0000348072307ee000240800985010aa8801e01bb44001204dcc8002e0801d71008cf4803c11b5b400de080ef7100151880c608090410047dc8042153af800ea0e3f4c0308022774000608007db057d28800c0a56bb9000010801208002b30f9844800405dfb4010e08005273e2968804a059e5400108bfeb4003808009d900349480360802197008f38804c081b52f0001e0800289048c002e90b88003a4080018d00d4f8802a046774003a081fb7f0000f0808c08042f101754880fa08001f32a26dc80120805d650266408006080004708005f3037d4d000e023ae800ac11c4c0009002b260005008000b512b00080781c78100054104fa8000621caac007e0804f81000320801208ec87b00001c80524b8a4800207e3bf8021463f450008601de94004002838c006008007c90d889481280eec0c005e,
  0x2b71c00300800f4d008f34803e026080000608005773bbc3c8004080016f0ed564804207ea980018085ee67000198800c01ea20000e08001bb192d9c800c08058b5000974801c080107b002d0c800c080003b374664803008111d3000ef4800e0803455000920808814d51002700801c7300513082720812e870028c48036081be350001a0801008001850cdec0802a080042d35936480440813df900376c801e04752802280807fc9007af8822e08001b7010d84806a08034a5048c7880548b8c000018065cd0006014fa300006d84c74006ecde908002e08000a7080013912ea6d002a074b98008c080f29300076080520a89b40030080392f0145bc8026080204d0025d080ae0801cb50ae99480063648b80028080075103d8d88054116a30005020bc100010080006d3fdb308018c24cc0009e0810ff7000d048226080024b0235688122d12d3c008e08031670012a8805401ac10001a,
  0x167a1000cc080775d0031b8803008018c10012b8807e04cc3c00ae0b302000940a3368000e080398b01423c803608092d7000c10802e0801ead00573c80120697b00078080004908000a76dcd41014c08100c1001688805a080166f2bd6d4804c08002570800359011ae500540802267063564800608005510800607005a790008082c4710009b8800c08055fd015680803a37a9ac00b0080877f001f6c802208001c12e2b2880c80800e2f001c2884c008023c90098e8804233a0a4003c080016702952c801808079cf0084b48062023fd8002e08021d70029ac805a0802b13000f48800c03da400036065f340044146e6c0060083a3190000bc801602e4a00008082dc47000850800403fcd8006e089a6c900004c801c22de2c0008be11d400040808da70079bc802608001a53e431083963fcff4005408015c10038d480d2067f5801f208f7e4300001481f608077a7001f98802a5878a4004e080078bb210e8801e,
  0x8064db004b2880580800b570278b88066342f9c002c080e73d000854803c0808fd5003d4c80040804dc9009ef4802a06da10000208008f5968a7481000800b0303c36c801e081d3cf000570815002b53001be7732c4001e07bc2802e2747d3400d6027618012e29fbc4009408002dd00851481640aac3c00046efcf4004e08002a501e528803c08001c103e58080261d9e7c0004080056504aab4802047104c004007e804000608012bf01d8e0802c080008908001c90fe429001801b6380100195fa80024096b1000d8032be001a40812721002c88804a080188f022bec85a6080006b10f748802a11e334000c080050b006eec801e3802300082080738d00c39c8006080003d08000471a6d0100aa080194500de1c8052024b28003808000e308001a3098799001e2161c4001e0e41a00046080a5a7008e14801808037df003c548066081c6ed0000a880184fb6a8005c,
  0x52c5f000a20806109000a8c815808024fb000ee48036132430000a899e44000e081205f0005808030080096b1e2620801c8a814801149afa4000260810993003724805808006fb0a7a6c808408409ab00011480620800b030030e881f20800eb913f06c801e23a278005e080060da23a4480200e8e1c00103ca17c0048223e6c006e08007b5b20d308034080028103d668802c33a570000c080fe69001928803a0b5d04011a04fa1001ca08004931cca74809c084987d0000ec813e080066507a5b88070154c9800ae08b0bc300009c808408005d5428d6c80c8080035f3a36e48004080575f0007a4802c0800463080052900c68d0016080051b878b3881e835f788007e086ee400240800923010acc81da080017b0662e08076080096b08009a900180d01acab98fc00220400f80026394654000c05a3c400f408008a50021548042080566b0009a880060281f40012080013901d8388020,
  0x81cdad000138825205cf3401e008002331d012480421b8070003201a5240028042294002c0808cb10083d480060b1f28000acd3b5400b00801fb50010f480220821ca3000de0800e0803a4b005e94800608259bb000cc88046080038f02b80c80440420c400843daf84004e080018d08001c10304c100300800655014aa08004080201b113da880260821cfd0001b4802e2363d0000e03a234004e0813b8900011880ee08001150c471c811c02b594024a02ea10012e080030102c70483a6a31868013e0800f2532970c80080800a57184fac8018080033b0c5d748018080082902914c8016080012569d4d0805a02916c000e0800cbb005e40801008007bb053160803e09ed4c00462f281800260800313041f14801c0801979003324802066ce84001208457b100007080100718b000240804c67000528800201a62c00faa0be10001e0801b830117b4802008004cd4d03cc83e2,
  0x2dad400d208000ef01951880b42a72c00002080010d018ae4804604e690006e5c1d1c00280825dbd00006c80120375600042080028d02f9648020081780300116c803c080c9af00058c80640807295000294801208003a90df1b8813808000a708001cf036769013805452800300851569000078800e08008a5003e0c8012170488000608399f100052c801e0800119013b7080480801a110012208082080069d26415c816a0b127805b208018430146cc810208038d5001820802e053f7c0072083519b000120809608013d5022794803608002f5080044f0142690008134d68000408002bd080040700bd91007434e388003a02a38401440800745d0b35480061140c0002c038048000c08000e504a6308018081a6bf00022080040808b91000468802a28c824005a019b300008083a73f000200806a1cc5e4006e28aa100040080321501aaf0804208005d17f3b84836c26a93c00ae08b5780060,
  0x6d6cb000c254c6dc00160673e0003c08010a50080e880180319f800c2045e74005e0287b800660810c69000aa48024183f6c005c140ddc00a20800043037cb8801e0ba1dc000a01d05800d8080010f03dc988030094eca5000018805a31320c013208001750828308012081e29b0018b480ce0b7c70000a1dd744047413f3a4020a0804c7f01356080780acad0004a8bbbb4000a2782c8001408003a10ea9e08006080061700292c8064080013d00ea9c80680806c7d00419c804e080021d080037701e921007008001150800185018f0100360805f090212f480243d6fd4001a079b08000a08007cd0150548014042fa400ca080398b00931880440f94c00012081e3b900016c81aa743158005e2290bc003208019490ca1a8805a943b64001881cbfc00781a2d74005a080352d0004a0842c08016f713e2c8817408049030041e0800a,
  0x800e3b36de7c80364d0a980004040d10000c0806a750003488072080952d00fdec80e43d4cdc00a8048d8c003cd844c4003001b2dc01460804a6b019378816c0800a7b03dbc080420b4ef400080801093021d9480340801ab9210d8c80060432d800200af09c9000008800c150620007c08031c30008588054707ac0011a08000a72b56e48272bd0c6801ae08001eb1a6ae480360a7a6001400803d1f001ee080460488f4001808625c100011480860f26f8001210acfc0012080002b08003d10e39510006080038f02578480300800e5700263c80760801d8700142880a20801ad500ed0c806e03f9c8008801aad800182dda28007408190c100011080cc08002e70886e880760562d400e0052eec02040801b2f01186484a403f25c00420805083032cc8801c06b8e000020800bdd005764800408047fb012fcc80360814f15001f088008082d9d90004888004,
  0x8d53f50000748216080211300adb080a6974e1400300800d6900548480560809007009e08800a097b3c000e080c10100072880880229680084080008b08000b501b3f1041c080c613000e08800c080023900a6608018037c10000405f688005008d4fa1000038803c0811e93002db080520c03e4007e036ab0004e0643a4003c0800db72689bc809002889c002a0800bfb001b48803609ba0c0002080f9fd000398807c0800035080015d3387c100120800223080035b0094ed0050080833f00737c800a297bb80008387ef8007808076f1001fb88154080123126fac0812003b58001800801d41001380813e080004908000611003ed009e025448016e08238c3000a24837ebaa430001808212330001c0801e030bfc0028080029308003010374f500560800503005be8806a2cee3c001e08002230568f8803608049b5024d44804a02a038002808b73d900001880060805617013dac803e08030b90240e080c608029f3000af48048,
  0x801f5101d680801e0806e7b00e2b48028083391100032480c60801127003df8803e76d6b40046069120001e080ff9d000a5c801a080652100041080b82a61800024080009508000a3019939000c1235a00008080093501dfb0803008112370007f080480b2ca00030080a7bf001640802eadf1e4006c047574001a0803cf70039b8803c18e4a0000a080359b000cfc803e58b5b0004608000c102699480a215a08000d40825295000088809c0800449044a20800a083ba4f00003c801e086c70d0000f0804408007270028a88112026d0c00de080042d016c68838c0886933000070808a3efe5400821a78b8001e7411d4008c0803db5030494807641dd38005a0800d8500e1fc805608dfe8007e08096d100cb848076a2255000242e171800140800b151358c0801288108c007008042c500078c805a080ab9d000b58806c3d23f000124ff86c00369e09a00032,
  0x892bf000f29f7e7c00d002f2ec027e2303300022151dc4002a080122907fc98802c0804bf701bec0805e08064db0002f48050080011502556480240d1be4009c0b1784004208aa1fb0000a0801602afcc000608008ad00a6f880a20800f071778ac804e0827cbb000408801a0829ebb00011c80d2080d12f000950806c0803b7b00371880ee08001150362f4801e73de8002f0245ce00396d100240210225ee40028080ee8100014480240802db3020124803008005770059348012413958004ebfad44001e9941a0003c08600910000d8802a08e74c0050080060d004c7c804804de1c000a0efaf00020080954b001730803c08005a7023288806a080186701d8bc802008027550029b4802e09452d9000018802a019e24007a08029e3001520802a0800aa9002174804634f200006208074e70194e480960800f250787f082c8385980000e0b888e300000484f2,
  0x314dc0060363d8c0002b60a28008201ebc4000802849c007ca3dcf400360425d00068080151f000b00805a0eb73c00e40fe86c000a0806fb5005910800209d154001e0800e7117e6f0802e0800aa9227c7c802a08010fd0d4580803608006df00b664801e08007cd04ba988012244a04008405a96c00120800089041718801a01f45400340818cdf0008348096080001f0927c0803c0800d810044e88014080025700e92080a002ca6000d2080067f00452481ee0808bdb0003a0803c03ff6800f4160200001e09fb1c0398080024100ab9480960d01080054080103d003ec080d0086e2000da08000e30240d4809a0696a80014080008b01ca908048080221b000880802e080a6cd000f3c8014080f3fb0001cc800408323d700006c800608005030030488066a68da40048080011b0146ac80507f17ac009a346128001a0802231028754842a,
  0x800ad90038fc8096080083f00f010804c08fd645000048802408009f516eb7081ee08001c91213fc81bc3efaf400160344d0006e0a99cc00040801231014cac80688c40f4000c1061a400640801df500129c80060800d3d066d50804e34ca1c007435ac34005e39eaf0004a073e7c0256092a90000c0c17b8002a08011d70054b48050080405d01df8c8028083e9e300014480060803599000528803e08038e10718ac800c08003b900c6bc8082affdd0002c085f0ed0001e8846ccebda0005a3d881c00020562a8004608001af07b63c803c08011f5001c74823c20ce940018080a44d000dcc8042080087102beb8800a993564001e0808e0100046880240800d3f015360800219b454006c2b0fac024c0801837000f94825e080015b057cd0800a01c83c0012080083303e778802a29a084009e080028d006f088070080021d0152888006340cec0018,
  0x85ee0d000060804e080064125236c800e086c0cd000188801c39a1d00026ab9104005e212da800123574d400a295a3000080080018500e8008028081725b0023d0808a79e8ac006e0800eb100c94080360ef684004c080a5970024548108075e9400180800fad00144c80240801d71000d44819e08006c5009cd881b0080319f004998821c289920010e0805c470044ac800e0800dff031d78801c080011b00fdb080480800119080017509c96100143a6688003653842400b408a60df0000c480420800313004d60800637c2c4004e0c10d800cc0803e1d040c60800a08004930038c480de080085d004cb0813a023aec02140800119080078b013e0d0002080038f1d0e10802416a6d80046080efc500063c809804b3d400ae0811e5d0002f081ae0816b41000594805ad611c001a05edf8000be0812e230008ac81220800f17256fc0801c08014750086b8803e080783500062c801601e6600032,
  0x201d44027e08002c528fc58800c43457000f69da8c40070080969d00bf0480120800199031680803e08007d338f144806608001eb034538800c0803ec50021e0803a08000e56a69d4803e8697b0001008006f1042090802608001d300a8dc80880800eb700200480b001e85c013608001c1084288842c0806b0f00231080200800a8b122ff0806401c098003c08000970800119150091000e0801039001bd4800a30dda0003619f9d40038082a7c30005bc80041de77c002c08007c3045364814a05b390003008000490aef1080be0325140138080034700a9a4801208075a10018608036080079d343c5c801a02300000125c8c3c000c081d923000884800c0830f130001dc801c163b54006e080040f052e68800c33e68000883fd2f000320800ae50fdacc803cc3fa54007c0818613001104827e0801c8d02b66083de33f2d4008a0a00700072d474f4000c08a434100002c803a,
  0x1a784009e08018d900f4f08060063c70000433e68800240800833229c80802c080535d001f48802e080073700327c8092080040907f8c880a29cc58c00d248214000ca080a69100528c80420705a800440eaca000cc329eb800281e01c800480800eed25a478802c08004cf021550802208017d500237c801203c5280054080169f0435c0800802d590001c080e4490069788068a2edc8004c026d90008691eddc036a080093500201081b00800049080025706b0d1000c081ca03000918800c0800a670132608008080080500259080643157f8007408022850e1c20807208020c3002464801c02aa4403d4080103d00535c803a08181a9000f18802c080092b0056f0801208056f303343c804e04f1b00036606764001e0860cef00003880060805aa301259c803408007db0800853002ae500200b7e235000004800a74aa20003c0bc808000687ce9400b0050ccc001c,
  0x448f800200e2fe800b408001b708003b9026631003a020a0c00140806faf00068c811402462c00c40808c8f0053c480c86a90f4002e73453800800800fef01874880fa080878f0079d4805c03113c000a080264b003138805a0d3af4008c046654000408079b1002d24800e06887800a205911400ee0800b5d0123a881bc08000a3d3ad308272080009708001b131e68d008e0804fbb001b30817c080ddbf002cd8803c111d4000960f6f2c000a0800043080007f549c01001208009ef008c1c80060801ae3088dd080140ac31800b40b71c00072dc29c4008e0800175032dc0801e7f17b4000c10e8f40002716288000a050a24009007d4fc017c0800a67003f0482620c769803d4080015115e270801008001cd04b390801808000ef080023b0aa701000273d714004e064f60000408013eb039b288006080be15000264807a08003370800883005bb90040080071f0579d88006,
  0x856fff0002e88018080146b003528800c2538900044083904d00005880241c8940001602d12c001e080046304ef48800e08006ad028bc4815a4cc098020c080bbed001cf0808a0958fe100001c80f034b604004e2f512000ca0806a69000774802a080b477000d68806c086b4d700006080380db950001659ffc4004e080004703f9d88054af134002c607f2ac01aa081ec7f0003a08004323d4801209a4ef8005a297cb4000e0805f3b000a588030134438013c080009d031e30804208355030005ac8054080e84f000354801a021fd00058021c60014abdaadc00fc24b784001a06df600072084545d000094801e0800ce3118700805a080008b08003d705aa0d000a0802cef004338806013b348000280d944007009051c0062080394101c5d08024cbfa58009a76c28401ec0991d4027e81ae80013c080d91b0019988018,
  0x80191b001880800c0801b83000b1880ca0c5ff4001a0de9200064447558000e080585d003454804208025b1000b98801e3e8f0c008e080a76f001fe080500801faf1237c0800c080ca8d0001e8803030801801de056d6c019a1fd078002e08002597dff04808c03a4a40088080e837003f0c8008080e5250001e4807c080250701c2cc800c0800761603aa48006080041b19d688801207b27c000201bd00002808001eb080026b010b31006609248400500cb95400fc0800fad1699c481260809f37003d00829802a51000aa080946900121484a208037c900049881a60d9e04000c08015b530d184800a476ac00008080306706be90801625095c000605ab58002a02196c00b40801c09004074801e327a80001e20b6ec0014081627d00260c8036021af0003c0800f433b72a8804203ada40084081fdb300013c806c084c7150001f481fe08006110097b881c0,
  0x6c95c001008065e30028bc8062ad1b98001208003fb150cac801830cc5c0040100004743f97480369ed5880044080332f00091080ae41b81400780802c39000c14803c026d5c004c01c1c4003c080033517889c805403aa04004a08001cd08003cb00c32100460800a812a4e6c80202b2014000ac8280002ca080038b080041b0054fd03a2080006d02db8880a8090a8c10000188084071b500030a99350001408c7093000068802408002e70928008010080028d36a26080cc23f29800720803623001b2480328f3f000006781c6c00827d14b0001409ed58001e02f17c003408017a51f55f4805c55ee2c00481be114004608412550000908026204c7c006608002570800821008949013224a70c00469a3f08000e7cbd4c00a02c0dcc000e0d8bf000b808002dd9685e083e00812d610004a0802e0204cc002c089e9f50000448036,
  0x8064f7000530841a059b34011a256048027008009f7007898818c80ed5000e808008534d6b20800616a37c001803d344004e08004930e7f188012080227f00980480420735600006067c1400442011f40052052968004408000a7080015b0175a10006099eec001c868b6c0050096b2c500002c802ed81e60000c08750e50000788030080db6b006b8880d21e0a5c00e608006490bd5a881b08a7bb800fa84f8dc021205474000f4080033b2ce75881340800557ab2870802808856000200426a0003603dce402140800b6f1bc7a4800815fab40018082bf4b000a6c805208042f1003738803203e53c002208017e90009c0805a08006b9ba405c806881ff1c00a60800407006cf080181afac000380802d43001610804c21a8a8001801e5e803f80803dab000778808a0bc0bc019c0fb54401500802e5b0142bc8008,
  0x8005ab022380806608002e7a98c3c80380800bcf00622480060e25e8009408010f301b75080300269d0000e36548c0064080049d00350480080802e3f00268c802e5ed22000020b2bc4003067455400060802e97017ab0801c08038c500a1588002080011522214c805e080000b17182880189b04780074080036d009e60800c0800dd300c968815608003fb05d79c82040e846c04da0800407003f20801c0823383000198807208013bb012e34818808004ff002cbc801c0800d3f0073d48006a12b300014082e5650000e8801602be6c00120276d80018021528001408005c90057a080100800377024c008018084b10001407db78004208c496700007c80460808425001c08801e08171130000fc800e080096b001dc0803a08003d108006df0057e50008080059500ff5c8016081e20f0000f0808a0801733001044800ec1cae000600800515003aa080460800335004e6c800c0802add03e88c8036770cd000e0,
  0x4f618004c5c5da0030e12536c0076350b380098338608011e622d1c0218b0de14006410803c00c808000d308001076a70e5002808049e7001bcc809c021714003e0800ef9014420806401ab38001a08003b9c9a114807e13fd98000601a5cc003a0800f43001488802405a120013a0804c21002654800604f720005a081dce100103c805e0bd3f0005a0bf58c0098080d4e70072c48444080166f00343482760997b80046081574500273c801a0801c2d0021c880dcdb73e0003cbba4a80020081bceb000ed880280800a7b77f448806808023d5012ed88010a2361800722b766400180800257026a3c80140759c40070080933d00029480660800e3b001c80807e0800c31045744802a08003550728d0804e0800bc3001e84800c0f792c000ed7cb60002408000c702d1b880b40806a0701775081ea082b6e500030c85540800dbd0021c4815a,
  0x5f65040022080766f0058388006080653f005ab4800c080049d04bf0c807a08047830368f0800408a8bcf0000a880062e530c0012378198000808008db003ef8802208709c0042071e8000300802861037920801e08009250165fc80b408026150021b48146080ff8b0012108064080035500f4688056082badd000064801213b548000408210350003f0801e0a467c002440b3540006080230b00c3c080500805c89016a2080367e94f4001608008bd10ed9881740800ffb00996086925d394c004c332a84003e040f58005a01993c007e26f3f800102e1a78004a4deae40018042f44002801eaec00060801a6b00c7088048315768002044d088013e08b3c15000014802810962c001e0800abd005820801e4dd21c002c0496dc004e059e90001608001c9013a64800e0803ebd00f83880360d3804008a5a92680018,
  0x4d25f00150772410009c08006fb09e9e880560801f750292fc80728952080024963b60003a0821f0d00087c800e08002a1343c9080c6346cdc00667f9b3800c0080202d0fc6c880b2284274002638e3e8002808000c701a1a880141889900022080289701439480720801147320dd880020818d9d000334806c08025d9018e8c8034080008b735c6c80720803c6b04440080740ea4e8002a20cabc036c025a0c03ae08029e9002cb080c0080150505be10802a01ea24008a0a2fe8002a08082bd002b9c8004030f3c00c00801ca50013ec802a0800b8d9b6f588012024cfc002a1000011080017b242d0100740800b031bb39880283552d801140801b5505a7e0801208000c790dd34801e8ad8c00078080184d045c30800c083baf70004c88018078108001803a038007a0802597028204801e08000b5080018d09dbb9012a822144005c083537d000814805a08319cd000088807e,
  0x865d410001288046080109d2d0f8480121fc548003c08000250783c0814cbd2528002e039234005008008415d313c803408081af0021848020080146b01414480161a5848001408001c15123f0800a08006f700359480380806377004d4480ac08003291286c4808a0809c2f0003c080ea080413f00ab9c864e0cba9000360800107071eec80380807877001ae48060080259d011e3c805aa71f8000400802d1f007e008038173f5000060800305013f2480120805047008920804c08000c701ffc8803208005c9002644804e21936800de0800925001e5c803a0804dfb003e888080080968f004858803c0800e9b0ef560809423446800063fd29c000608000b508000d31a8ce1008008007550561e0807e081641b0000a4805401fafc00460806d39000270800c06d1280018080a0db0065e8802c0800b1b00341080a6081f42100018c801a0f4ab000b23e5434001403629c00ca61017003ea08029c30071048186,
  0x62d0c00060800e5d2bc6e0800e42d49c00060800e0900309880303182f8001608001b7647db4802c51e7c4001008021b302081480020800b6f0017b0800c01e958002218c594002a02ea4000081a3cf0004825c6a00072085779d0000ec8030086810d00003480581f8ccc003c08001070151bc8008080107b10e52480360b8e8800060800d2d01f86480ea1c7918000c0a054000243575c8003408006d903bf7080020997840036080073700d2e08018229490001611f394002c048c4400cc080e03500021480120802ed301847081680800bdd3ea26083ba08117ef00013c8306080486d006a608006087617d0000a4801008022e1009bdc802a585ba00002080260b00106c801c0ae44400480835cfb00009c8006052c38000208019db01bd9c804608001af00ae4880140800137020bd0800a0805f330017f480120853263000078806c080003d048840802c,
  0x3078402dc080017500cc14807805db84001c08000a30423b48012147828001805b878004e080220302993480300804b7700e04c801808108f500048c805408007bb0253d4804a08014a1018700800a0290340006080050314ee60800e8220ec00120300200034191088008072d6e800e408029a7010330803608000bf6ff7dc882208000e3076b40804608000b5018e1c804e874b4800962e128c0074533ca4000a0800511a63ef0801808008230077408080061e40001206f1f40018b55854003a080051b0033188012080528100aefc800c08004bd00738c806c4075bc000e080014b1c72d8800a03a83c0042083d28500045080200bf590001e080392300044c80120c42b0003408000fb00f9d881c2080119b29a3248012080008901fb00803208001af080062f012e2d00460afe9000200be690003a0dc02c0018080246b032ebc86f0080214900075c8150,
  0xc7500000c0443b80054080155f06a7408006080326300cfe48026080a8a90008c8802a08000c7015ff480402c24f400065a4e48004e23691c001a0800d8b0026d880046ed0f0000c08012bf00a0c880d2080283f0adcdc800e489628006c080063d00548080580b40f0000e080545f000f3481b647433802bc0648f0037a3e138c0120080edf5002bac801c33222c006008005fb033444802403c6cc00120591a800a2081dc410000b48048354cb4002a58d970001222b2f400380803d8500eb9c800a08006b9003fd880784431d800320336d400100801e1300a6d480900800ffd02e44c80540800d850518048012080295d0017e8800203766c004e0804d410110f8803c9af970005a0f8aac004e0cbae0008491f348021608001df0800611011fa500f408025f700132c82f00e5024002204896000540802bfd013ab8800e,
  0x5854c004c0745bc00062b270800323233cc001e08004c15c4658807633b5ec002413f38c007e080033d26f4a8807aa3016c02640802327006974825e08030bf0156d082200b6d900030080037101cd70803c08001b708003d10298990092069224007c080148d002e44800c080135d00213c802c08b7240004169b8401c208099170028e0805c3de05800280ba6d8000e61bdc4008403dcac005e0370080018082daf9000138801802f5c8003e0c4b2c003c0800aab001654804208003f501a720801c0805077035148800608006bb09ce94800803d30c00700802ba500336c803c0802fdd0021e480801ca92c030c08033470041bc812c08042530004cc838a0a76b001da0800a994a639c80280802a2500258c80320800c5b003e68801c10ae50001808009f7006de080180804483000cf08032084acab0000bc800a08003e5004c988024080ffc70002708018,
  0x1f38000a8085425f0000f081948e00b8001008001e700ca08801408030290382c0807601ca1c002a08081df007f80817a2ee63c03380a78ac012a063ee801ca08250d900055c800c034ef4002a073ef80058080092500412880c2061b4c000608015c5046e888018080028703191880043007b000ae08001b10800209011b8d007e0977709000018804a08040bd005fd480100557ac00060803109000ee8803c080061100c240801a0800a3900ad84809a0daa180074044a7000900806b2d003a90848608165ef0006dc806a0650100306c9bb4400920e5f40003419fa2800180807bfd00208880362cc58c00320803a1f005158809c60e3e0008a080018508002d701040d009408013eb3b0754800c0801f4900822c80020800737432938800608000a7080033501f48d0016080074b00a4d0802408003f500a008805081fe08001052eaf80018080160f0ecc888006022e6c0068,
  0x800f470017ac800e7f93f0004008001b7707670801ea54bfc0048080654d00dc8c809e95624800823760bc024679f6f80018080096b2afdf880380829f710007a8800a0804b1f01b774805408007550287c4801408002a11dd12480ba0b22a0014208b85a300006c80840800a570d9d9481c808086b7007d64800801e3c40046080dc51002178802c2a3c1000120800ceb0042a48012080078b61bc888010080011909a69880060912e4006202c5e800fc6036a000180800013080020b0fa8d100540802ce900ae58814e080141b04530c811608001b7028a00802208000df08c1fc8036080002508000474cc411005a0800ae50f24e48218066cbc02b6080136903510080aa056d1c0070080017f099ad4800808003010da12c8034080026902a42c801833954c019e0800dff0055f880420d55940008024794004e080026516f468801608019150195cc80440a2af7700001480180812a5b001da4803c0808a5f00058480ee,
  0x865a4d00004c801208010a50301d88046080024b1dfe5c8026081a4a70002e08060b1cca00004080b57300013880480cb868006c08059b302f790807e0812ec50000e48024080025100650480f00800859003264809008035510214ec810e080de3b007bf0801224fe4c00780ad94c04ee080039758ff60803c01bab8001e0867d3f00022c80a00813e9b000204806c08047a5000f6c8084080312700bebc803208009c72ba6688054609400007e5dc58400060800d2b00255880660848bc002e0800151080046300fd51000c100006505ee48806877d6f800060d811c003c08000b50326a480902d6a2400f64080f800120801b3b03cc4c8154cfb754003608002e740ef60803008025cf003840821e0800d0f008dec806c3bedcc014e0821e0b00093080c2123214011828760400b05fd6940006080510d007a30801e1fbf1c00541900f4001c0cc12c00d25299b00012,
  0x821c0b000220800408016bd042528801225ed7400300800067028f5c80024a4e3000460821c9500012c808c081b353000f1480be08001f300e970803cd6a628002a080e2570030b480064a8a88000c11f1c00066080017500e4e481343653e400a00786cc000e08057a9003290800a0800a390b817c804e3f1f80006209cd9c009a07edc8001e08097870001ec80601197840026080f74f0011c08006114124003c08002593c1f6c80a608002f912e2b080cc080002511db888086081428b001174802809bcdc00de08119e1002940802ccddca8001c0805bd500297080260a50dc003c08a584005201dfe805160878ac900009c81ca3cd02801380803e0501a038801263e0bc000c189bbc00282b7f4c001e08002390066f0802c01e2680004080095500a1d080566ce5cc001e08002a5a7ad8880520803f37000c6c803e16d5180186,
  0x8009d9090bac80720d74a800bc03db800418080b9f900051082a8083e8c70004008036138e3c003a080341903ab608012081276d000144802a080004908001c903739900a26d175400121c6740000c0804bf1001098805a0f249c00329a7ed0001201a0cc000a780bb80014080396b002e9080c008080cb012d70807e080072703592c8006429838006008003470a03488030080bf710095f88100080091d001ed880c205185400c40800d2100438c816224a3f8032c02dfa0002811d0f000180265e0027e0bb1ba100000480840800a6302720c804c0709a40012080033b0a0920803801e4f0003608004e108461480ae690178006a080122b001a34800c0e310c007a068018000608cfeb7000074812604a95000460801c730b7ec48050080108500affc80120800047080023b034121002a01c49c001c043bfc0096080006b08006bb046c09002016521805c4,
  0x24aec001e08004251d0cd0803e62e814003620e1c800060800af104fb14801e0aa3c00052080066501a2a480240209dc00020c5b70003008002e3116050803627ffd4017404072401021fd4b8006a08280990000e4803e67f9580012145f7c00220813c9700156080d80800cf7005bb0803608086d100687c80d420e3840612407df8001008002e31002a8805a9e22fc000e0294f80010804768001202262c007e08011a70e05f8800208001677d48e480160802e370011b880b408004eb00507080a214c0f400362f6d0000320800133012704807e07ee200058d7f2b00008131aa0005e080026b063c0c803c0802c8705c25c805412201c0018083a2fb0000cc801408297c001008010c1033d2c800c080075505490c80660817803001008806e080e61d0050d4802e08002650ad1f080ec08001250800313026dc9004e0709ac0010,
  0x800dd571cd1880060800a9700696c803808006f78ea6cc804008011050316ec80b608004eb1e122082e2019e2c000a0806e170011288002080026b11bcb480040800107017ae4806c0812c2500024c80420800b472164e0804a080c28f00835c801c0d2ec4001e072fd80044d36ff000fc08139eb00011884f8068968001001a4a8000ed3da5c003a08001bb080027700bce900180994c8001a080362300bfa4801608001b1693b5880026bcadc004e079958001c086f10003c0800557064fc8804e1067940014080149f01939c801e3340580082080235900a3a480840919c4b00003c81c46144c400d00804a03007ecc802a080574d000c90800c052de800560801feb0580ac80e808016e100ab24803c0804dcf0025a48372db6060025e081aa4d00021c800e029b78000401b24000a2080909b000bf4802c083f6490000948006023a280048080028d06fe08801e3d60040010,
  0x21b4000060801127091d34801e03b178002a02e23c0008080642b00e63c801c0801f1b04353c801e08078d3001aa0805c0b547802920800359007e6c80ea7cca10038608035dd001264820e0c91f8008a080026b03cabc8014080dd6900140c802408007550248fc803008586db00003480120801d23185ec0802a08011e70eb7a4802808020fb0027548014062b8400066a329800100800e95043c08803c080249b000cf0808a0800ec36890c4804808008bf001e54801a080024b083ba880040800ce30e8ef0801e6a42a400120800fd1014c708006080434f0005f4802008029a700314c80b4436afc01ce080010708002930d9f41019c08030710a4478801e080024b0b90f4804e080023902acf08396080d96f00396c808a080010f080022d02f9710162080cca3003d74806602e9200114080224f000f7880203d511800060809e8f000aac804608817fd000120801a82801c00060826e730000a08018081278b000c50801202765c0082,
  0x4e5cc002408006df1a1a0c805406b54c000401ba5c0024033c9c004808009f51858bc800e0804c4b000a48802e14a2940032073d980136080135d0184d4800c0c75fc00626e9ba0004e8ae67400180756c400424c50b00010080065300849080ea5cc1e40066080001762f9d080620e2204000404f674000208055b10003408036088e4400160825ebf000708807208030d7000e1c807406296c08160f9b5000340800a31232908800608013ff03270c800208003290399b8806c9e3b6000247e6c68001e080ebfd000844801208019b5002bb8801c6e820000b4058cc8000e0802e01004edc80040809c230026c48042080024100e070800e019b5c000c3ae38c001c08002bd5ba4e480200801e8f02362c80340800ab512e7fc8002080229d008a0880c6081ea430001fc801291e088005408019fd000f808042080132d004dbc805e,
  0x4633800b40801e2501164080140419780006499904001e3dc570001208057890003bc802a0805455002c3880340e08500020081b3d9001930805a06b924007e080035929ae008018081b97d000110806008026ef013510813008011ef403ef080380d91c001a8080119b0183f080b00a2e9000580805db900192080246f4908004a0808acb000f3480520809cbf001c20821208395e300010481c01f8d8c00c808050ed00104c801e087770002e080016f0de18c80f6080153d1ce73880801f8098008808010c143a3b881020802849001cbc8006a78068004a08cfd5d00001c80100802bbd09b964801e06b1d8002c08045bb01c4c0800c02dbd8001008000530800125713bf9008a080006b0f0d44800229ba30002a08000710a60ac803008000e904ff4c802a198e7804f88f273801480793080204080028d03f7e0801a0801357024434807c08005930155ac801e0803b5f0063488032,
  0xa1f4c000e714140001e0803c11010154802e0f01980024139f20004e080959b0001bc80360801df900bfe880500f3da807685c0888017401bf8000e4080af6d004898802a08083290057bc8028080010f0f17ac8002025db0001c080136905c418805c080857b0009e08016083cb51000144800608010bb04a8f8800e01ac2c002208003d100c138802a725c7c000c423fcc00020a9ac8003c6e5060003c0e48a8004609adc400d20a80d80012080040701973480480800191015a748042080788b000b4081700805a17000760806a0800515017f4c808006d714001c08002572d4f74804e0800c73013938806e283e8c00460805e4902667080180800295007b608474144a68025a0801f75005b84805e081c9d9000e28801e080fc95002acc802a0800821008778803e0829aad00029c802a175528001c08174ef0001b0801408003353179188012080006704cc84805e,
  0x5fa4b000028b17d4001c08000a3032424803c0806553005154805a088ac77000078800c08087c70079b080083598a00076080099b064b84834215f93001ac035548004608016f904025480620802c810009b880e2080042764e84c8194088b68b0000a480bebe16a0021201c1bc0022080010700e988c03c339e40000608000e58312048006031518006201c52c00160802c0900097880080e65b8002a44f114006008024f7056be4801e0b259800480807c81008558802808001f77ea4b882b21532ac001a080020900722080de0807a2d00ce2c804608019a305101880200609b8001608000c736d37480327fff4801e008002a108006d300932903d0027d08002008181db000308800610e9a400364cd050000c08013eb31785880c602c62c0010094a52100000c802c19886c00a0080ca370027cc802a083612500018080120800199024e4c80b6034db0000a,
  0x815c8f00086c801216f5f8006c0800049485ed0801e08676270001fc8010080085d0e15ac84be080006d080075503348900340800b65018150801205eee40050020444004c080024b250c44813e06cb5800620800b51002c24810c08031d500063c831208001b7080023304ddd90032084595f00004c800641372800483f249800b40800e87015fb0803a0ceff4003608006c5002f10805008013c30058108030080008908000b3028c71000a080074f00338480202ce75c000a0800b2d1c5c1880140807591000260801808155dd000430800a08000d30fdc748054be98b4000265d710001008059f5000c3080320813e8b002404812c08002ef080050b010bbd02b2091ff000e408176ad0000f882dc080009d0eabf081ec01d1980016019b9c004e09280ff000030805c023068001008016f709373880360fe2ec001e2edd9000301410f00006d7b0d4006608003cb062958800208008cb05a4e4804808299270002cc806a,
  0x35eb800100800bb926e0688024080006b080008906fcf1001aa671ec004608011a7002fd0800e0808b2100b22481000804fa50042cc80b446b1bc0020028d7400a808007eb04f81c82162fc350001c080b1110014e8802a094320d00000c809208218ab00050080820801ad701728c800802d05c00160800dd532a3c0808607630c004030e9c4003c8d510c002c08048cd0004f4801c0803f5f044124801e2717d0001e0802c5901773c8242080094d003d1080220800611027924802408006fd01e7a480fc1d8224004e0800251173af080065da824000e11a7a800360800b2d1df41c81d808031b10006e48018085bfeb00009c801e162720011a08000653d66d481a60803d7900106080420800a5700536c802801a01c00184771a400140800cbb0045448102080040f015e50807c08bbb1f000018809c08001f300bb808014080074f189db880340abb700008080689f000460801e0323fc000c,
  0x859189000028805208012af374d548044080655f004c04801c08051110002f48050097594003408190c01d408079f3004404804a080944f0003b082560813b8f000294826c0cd4240048080057700f57480060800fad01f3f0804689985c002c110c5c001e080036d01f33080a808004b1006d60801e080f8e700017c800424bc34004e13a0400062080bd8b00698c804622c95002761da72c00120719a00006080014b0862d4805602ec4800760be46400b4020a24001a15eb60010001b8a0017c03a7c800b25d6a2c002c08007733d4734801002d8dc010a0809881006a58804619805401ee0808fef000c7080be48cbf400020810c5b0016d0801224211c005e7e831000121230cc005c0813b1f0000f4809c01b2d4001801cc0c00160800edb0a3500848e1db67c002823067c000206d910003c,
  0x9646280040080014b086c5880420800125021ffc808a044550001408038710003f88022080107300252c807e2b9db8011a080006d6a4d0c82fa08003370b01c0837208373c003208002e7029708807e05558c005408157d30025f4801c8215bc00600800e0909e4b480b00800fe900e744800608dff45000050800c137d58001602ecec0096080002b9efa00801847a6f0002ccb5798000c0800c4102e8e0805a04dadc006008002bd0087148058080028104809c80c0082fc6b0001a4803c2e287c000212e840002a1ccebc00b2080010d080083f00fcd900021145fc00420800e5900230080a808000b5053a5081d815ae000170cb31e00066080103957f904801e802bb80018080038f00dbc8801e080268301622c806c0415840010126ef4007a080020900b54080042604180050083ae801c006a72801824809ac00dc0869cf700018c8002,
  0x152068000c08006df065cf08072080253d09896c80480801cb7000fdc80a8086c35b0001dc8006080002917d140807e0812175003c1480540642f4010003a674004e08003ad0bd780807a4856d400546857e4001c027f8400260808461002120803c090da802500800dc7216708806e08023b10a1b34800a0f5c8800aa0272d4002e139068006008000b5080042701b88903ce4f318c001017304c015c0954e4d000024803038f5a40008870664002208002dd008040800207adac002422b104001e264058000c080f067000160809408009a900a9388032080005915b06c810808000e501b93482d00815a550017cc81140802bbd01007c800a0879a7d0001688014080022d638080802808023630aa37080301cd250006e0a6a14001608033c105386880200931d8000c08543b3000310801e0fdb2c001c08000b3046f4480240a446c00060a12f801a0,
  0x1c53500028670e600156080040700caa4801808019ab0962c480560815b690002688292080071f022adc80d808052db0212ac806e080748d00c938800608b483300002c80ae085fd1d0000808072086c6c004608002696ad0d080560e6c54002801ce840014080631d006cf480e208015050012a883c6be03d400a202e96800087127f8005a9e302c000408000e90bab4c800601e780008008001752a5c808006cc4934003c081f58f0009bc809a08059210255d88014080076d0333a080180838f00012132d9c00280801b4f001af480c2d8dd780024081093d00073080ca09eb5e100000c81ce0800071028800806c84ab7801a4086fa000080a46f0004e12671c002a08007ed53ff20800c57987803e80801fb5000df8802a08001390a5f248042080040700aaa0802c0381b8000a0802831000f2480060810339000438806c31f8f0013228b03c0062,
  0x1b2340038ae95840016080008b98c730802a30bf94001e0800dab0b154080120801dd7005ea4802408030710012b4807a25bf200082080080f04c98c800c0804091000b3480a20802849005d0080420801a170ca0bc80c60d7a30000c0816e050001688048100010f0adb0880842a7440004e080d53500017480060803fad000678800e080036d0e546c802e7079a0005608061e1006844803a080411501ad00809208190d300090480420801021009c2880069b010400b463cf7c00ae080035f00c028807c08002c5080042701bcf101fa087a93f0000f48186080074b009d1080ba1de5d400b40800029165044820a080eb85000da0802e08019a90bc34c802a080030500a050800806afa0001666f0e4001208001b70299d0802c21032800701fe6780056031cf40076082dfe50000c08240081ab4300054080e4abdd88008c080078d00c0e0801003d740003e46a7bc0004130a1c0026,
  0x2af66c0002b0c3e0001809ccfd9000010804c0808fad005118805c03aa60004e075ecc02701ee06c00dc0813c0f000f9c80a808020e302cab4800808000e30a9ccc803a08005c900f108805c804260005408056b101ad68801e0801ecb00319482b013c29c005008034e100812c801e080132700130080280800139080020b01f411004408775800d60800eb702613c800e080136701bb60801e0812f130004cc800a0331b0003c080006b080011b45dea901740801357008bb082943c133800020829b310000a4800a0804aef00105080449b552800e4080060002a080280d00457482e608001c93f3f00809231ebe40090257a1c0010181b9c000e01b280006a0800c2f09cd5c80322d6358004832d778000c019a60001c080064d01c18880200802eb1000518803a081fd6900012c80120804f2d00a53080f008008e907ce9080c8080428900dea084440cd07800c608066d1000f948010,
  0x839f6100023c80880801e4f000f0c800c08017cb00201c807221367804ac08000e36fec8080040804e9500064880500800293c2c5d880100806727005898808c08000c1482ba08070376ec000140b511800280800ab504e2e880064a1c54004a0800e21006938800ac4f79400020800761094c1080220382a400d408fc511000014803c0817c8f0009c4804805c2e4001e080541103616081180802903021e10807a0800a7f037ad480300814ad900038c800a08004499d13e8803e08082b5001c248006081ffa500154080726c1c3400b402f73400be0801079015f788060080eac50008e8814007e42801b0be3d38001002d918002c08de2000d0080128f015540831408080f5008b48800c5f8480001603123c00062a85f8005601dfb40028042c6c02180801f39005dd480a07727ac017a13d68800ec080bc83002ef080b23cedb400140806d250061dc8010,
  0x800b47018d1c800c08121e10000f480160858c3d0001988014b514700018044f60000c0800a9f002008803a08003e50308ac8192082646d0000f08018074e80003c6933a80014043ae000820ef88c006895eef4004c12a6d400601af874002ccc8894000608179ed001310805a0800107077a4c800caf5b8c000c6802840076080163d00588083a2080055d00327c82640953ba1000024805008010af2a9c04807c0c2ae4000627fb10001a0aa4ec00480d0094004e0804d29023230801814e3c000780e1fd001e639038c00fc02c6d400120800b9300a7a8805e08000a3017ba48006080679101086080140800c4100fde88004055cb0002c08046130012088016a9d4540002096838000a1a5074007a22efe00006080017508002a501d09d00220b5f50002408015910034f8817c19a05002da0800c0b12e3dc805c,
  0x3c55800480800bb70347b8809c080184300249080080800de500e5c0802e080018d069684803208004258cde008024080187f00c788802894ba3800cc080a597001a108018b762a000200803d21027ce0800a080009501b4a4806c080006708002a50857f5001e080246b011a788014080159700ae5081a80b1840003c066c18002608094b50033f4805ebcba4000f05449e00056604b7c01de0800259016038822a0805e39012c2c816008006f1198234806e080015dbdb0a88030616538001c02e77000260800301069d7c802a08646c900005081da2e7ac40090080f60b00013480b8080025700a4348012084f90300007880260802fab00a53480344bdc8c00720c7e900012967c8c0098080335b002adc80461ca310001207c71c01a0035ecc005e080332f005a308098080094d2345e0815a080195b1d08bc8030080045503c0fc81ee081f2f5000f7081b00800be1008ab081a208092c300042c8008,
  0x8020e70011d480220637f8006206ba44001c12489c0020080d2590037b480340806f17000e7c80260367180472092b47900000c80420801b4f172a70805408032cb06730880240816da70000c0800e08004cd004234804c0800d8506dd34807869996c006c1001c4003e116a68000408020ff0de54080c8816c700022778e0c001406e68c00a209d18000601958c0030a081d19700009c8068037774001608005950167d0803808002dd00b2c0803a0807381002d6c802408003b900d794801e0272880194080247f00436080360806b41002e6c81aa08006df069d60813c0808eaf0006a8803608112c000208005575fe8f880760a49c4001e0809d270006f0800c2b3e7800cc080224f0008a080440828e11000368820a76acfc009a0736b00014080021d006ae8819e37a084010c08008cb04331480080801a230026cc800a034590007899d4400054,
  0x812a8500096c800c0806ff700105c80180805bd5023bec801e1c587001320803e0f00039c80c605490002ea0c601c002e01e090002408000fb0129a8805408004ff0977a080560804a5d0016e480160717d8000255744400b4080833300cd4c8006080184d005ff080305a90d00022080016f02250c801ab31278002e080040f1434cc803c0219b40152061cc0006a09b831700000c81a408380830000e482001f4c44000c08421cf000074813608000c7abed608282082be19000084800e90e38000222b61c4005008000c1074aec80120800bdd009cb8803608001010646ac805804452c00a80809e5f005c1c805c027fbc01d8314b14004e052938008c08033eb00eb30800cb8a548003608001a50301048226080037708005510049e10266080283f00447480460800c3100370880080802fb3080188804e080125f0113a4805208001b1080031d01fe7900e0086f68000408000350a78b08032,
  0x807a05016b6c8038039184003a08002a504626080361edb6c0008136064001e2fc76800040bf0a0001a080398b06f25c80043e69dc00360810ba90005b88002080e90b0001f4806c2fb5dc000c0800e7d00215c8130027f5400a40f5fe4000409aba6500000c8042085a7b1000030805c2800005490af8812409472b30000308116080048b003fd4801c082242d00075c80066935a00062021824009c0fcf7c00780803ec300372484a808005ab0a044c805a08038a700e3d080442ff978000c08013ff001090800c08002410923188096a5352400160800e0900342080140866f19000068800408001911480b0801e177774004208d975d0000308036140034004808117a900128480120800649002f1080b408000e908002f503a489004a0bfa20b000004835208003c70173708080080115f00bbd080c00802b4b095ef080120811b4000c080357b01906c8012080aa4d000410805e02ebcc0030,
  0x121c18000c08002650800833008f81005a0b9cfeb000004800a47fd180186145a4c0062752e480036098b04003a2a088800260577c400a80817a8b0006dc841242ef2800120e12ac00a20cc4200050dac3c0001808f290005a080130d00184480cc08153a70000ac817408166af000dac803a080143b04ad4880424fa034006204c76000d086808000120f7974000c060aa4002c9d6454003a1f92d8002008008a51f2d7880d2083ef0500004c8108081955900013c802802c79c005c08093b3000b5480220809f73005fb88062136dbc002824a41c0026100c4800400800d3d3bcb388042054ccc01d4aca15402fa0801c2700412882c01177a8001e02ff9c001c99a26c004e0bae28003c08035bd00285080c80800829008b60803006ae40000c08008830c70d880f4181d40001e,
  0x7ba90007c13e018007408000830995b086900803833004b10802408003f1022708803c26da3000880800283021a208026080a58b006124805e080021d006df8804e08006d3016ddc804a07dff8001c0b2fb0000c3b39880072150084003e0800133011be8800a08b7a870000b480120258c00090080102b0066608096085e8830001148020081689d00016c809a0800139118380800e08e2a1100001c80123406c0001608028d50e31b48014084cf8500025c801c7c05240054090dec002408002ab01037480201476dc0082080015b33bb8081f20800c0700396c80f20b34b80148c3ddb8034808040a900b29880180804177000d688074168280000415c198000e0800185080031d00adcd00280cb0dc005c0800cf15fbf5480b4080084100312480540898c710000a4805e080037100b32881da08002ef0811748002080014b08001f30125910012086884000c08022db001664807c8764d40002,
  0x67df4000e08016bd131590801c52cae800600801499367ae8803e0800b9b002b848016080b4c1001fb080081559000046080030506642c802663989803e4145520002405552800a00803d43002508803205422c005a02d140005218d35c00260813ab70001908022081e38b0001148006080003b541c8080140826cef0002f88012080101f06869c802a08372610000a08036082e59d0003dc8064369f9c00b00c4054001c080069d3ac38c8018083ed7f00008480f802ba0c0270100001d08000b310ba25018c0e4df4000a0800649005f28802a0802e3f0a88348060037ee4001e05b6c8000608064db000ef480965b33e0003805b13000289a93e0000208003291d8c94813208753a7000038804c0802479001da080120805a11000324804208003a100931880660802d6501773c806c0d8984002408003fb168cb480f808bd68f00005c8070077ea40080082f65d00077c8006,
  0x8010930f9a44808a08008efa72128800204c67c0034062694000e02c870001608000df0baa2c80260800ce3093d58801e40472c0010145c2c001e034b6000149224d800761fb39c001e0c759000420399fc006e0800869915c70826408026f500755882c40809fc10001a080d8080890b001250804c08001eb01e7f8805401fc50001214609400140856ae900022480160815e21000a68806802ca2800a007d808000c220dd0000c11ae28005a11febc008cd5a7d400761ed20001e284afcc004e0975e0003008009ef07cb40803641b63c0028060bc4006c080042702ff948020080014b7326dc8012886918007808c277d00002880b808000df0800359014cb9011405d0c00068147fb00010080010f08003fb00d2f10036080055d819b3480620801e2f004220844e16ad9c009008013df000b9480020804b0d000320800a,
  0x80c02f003ff4800c048b3c001008005cb04662c808a080025f2da890801eaa0bbc0006051258000e06aea4000cc84524000c055634001c0801d090ac92c808c03f32c0522c37fe80148287f280042080023ba6a334805608033a100062880049b5da00014080058108008cb003129002405405000120800dfd000fc4800608004550efcc0802e08132af0000e4801208023b102c1c0808453548800080800d3d003d8880a009539cb00001880961901940120051e64012c0801d3f000c6c800e02196800240803e290026c080dc08000ef0440e8800e0ec2c400c40801069011184804408017a5000bec80f41b5e4401380817d47000ffc80787aec7400781c34f402d60800df300d638808c07d5a0004e058eec000608065e300108880125cb094001e1e46a8004e88e94c006603b95001980802033081c40803c0800e9b1abfa8835e,
  0x7b5c7400660804f7b0054e0810208000a3a3f5c48138382574001008004090f7134800c08002650464dc802008032cf02b7848010080032924471c80500800af1b7a3f48022083565d000090801808013ff02bf80802c077c98001011cc28003e181e4c008402278404ec229c04016833f344001008ad140018080aeb9000174806208009a901b328800a080228503fe94804e0800185080023900b719002a67292400a80565bc0002a8737002e80800a2100b560801c4e61f8005602590c004c080277700ea84800e09da98005208005b3021e1c8012080003b075240801a080040f19e5848004080406701c64480420801021331c808006080004f080006b1c17cd0084081843f000534808405556c000e058e68000a01f9ec00480b564400663e85d800383345580006208f34003a080d58b00553880a225e3540008baa8bc02ce257f88012e,
  0x3e19c00a4080051700448c80c02a3d0400249703c400582db15402a20800c410b0188804e21997c03ca0800679c2f088804a128e84001008005d1003264803c08279400120b24b80060080090500a3c88032277204001c080095901b354800808001370dd73480040419dc0078080442900045c801ea55388001a1efd0c005808000e502eadc80320802bfd0b4040800434d748003055def8020004ad38010008040870003d88092034cac005809cbdc0102080004f13380080080809f8f00bd70800408005cb29d8e8803816d548007808009d9004238801008004e10187c8824c32259001ec08034c90008b8819e0803b7b0018e4800e08046df000a608078209650000c08012b500cf88803c03bd20004c5b4118009808002e7010bc8801229e06400540bf97400a608002ef0c42c08080080008b4d39c08052b4db9c0098,
  0x8005e760c43c80220805b01006e5880500803a2b0008c880160800e1709690c80b00802fcf0330a4803408000bf12cb4c802602816803641515c0022a689a9400520804c57000a38800e22128400100801fa5002034804245472802be0b363401a00802cad083a9480780c51a4000a0806593002b08802406d68000240800623059088800808021e50008a880404b5ce8003201c0c400120800d2b26a0208036909f4c0090080614b00038c80ea10424000a208370db0002d48006074bd0009a085bde300009c806c03c8dc01f20800425016080837808040eb0016b0804811a300004a07e2cc00b80800161080017b0b2c2d005a080028733aa5880540833e4d0000608084068d1800566f9d34001c08011f50030548060080062f1e9abc80080800133080015d1db815002a01c6d000b401f4f8002e08000478d0fcc80140800e8f0014b480180267d4001808013af00743c81cc,
  0x801349003fb8801e0800f4300ea7c8004054f0c002a0a077001b62f44ec00d40803b2d000bd4805408658cd00005c8028080b9a70027b481b05f5b540002111c4000580804cf1001d108036080015d07bf6c801aa5dd90001808004eb0043c08058080091d0ad2b0819810000e31b4fe0800203fd94000626315000c408018130b32f8800e318b6c003c02d1c40006083ad990006f8803c0b8b100018080025f009d0080340803995032f28811603d09c00a608002399a4e20801a080021d0c7e348072080db67007c48806a080134f01656c81f405880401a8783c240012859de80020650708001e03515c00280e8d34001a08025810568d880cc02bc4000c4cdb018000c0801c4b0b28608030080013305f6408008080348b001d3080a229f50400720a7bd801de0801c3d00f5ac8026082b32500050081da4b9f14004c078f3c0044,
  0x81c7c900008c80a008024cb0272f480362246d0008c0840bc500005880540a3c64700001080b80820237000120801a447ff4004808008830638bc8054080de4d0009a4819e03d20800ae080214f001eac8418289d1c004408036e300079c804055b294002a9c7770007208020b9000f0c802c0801cc90691348034081c62d000f8480d80fbe8c00da019ee80004514b00008408000350a70b8806e0800f470023cc816e0800101016940801602e884012c3c192c007a87eed8002840e108000e136cf4004230e768003c080a18700206080dc08002c50ae4c882a80846a8900009881f2086e05900016480303c6ff400640805213000d5c802a08c4f69000018802a08020e30a9bfc80620802add028720802a1ed7a40022161ce800240b61000060026340028a08fc4e10000148184080010100fb348020080062f0023b4800a0800f5b276c30800808021b5007c40803c,
  0x80632f001dc4800808f483700005c800c080da710012d480044aad8c007e080041b0089d0803608077d50035dc80080843b3d000074802808059bd0004bc8096080015b094848808a2b659c0048250b24007a08003b308003f1009be1011401a6a802dc0801ff3002c0082e00822bbf0000c0800c5847d800020809ef50071ec8076080107b00e358803025ad1800f20807edf00436c80be080008908002a10e71f90030047c5800140801ad70061108006042fec002208001bb05aae08068080024b15cc10813608031b10005ac801a08017c90797b0809ad2887400323722a80142082abe700006c80f00800fd3168a5c8056082043700011880760edcb4001404d48c003c101c1400408f1b4c005c8b49b40042368440021a0808e73007434806ebe8d3001f603276c023c080007104ba048010080199712dee4801e02577000060800061080013716ee1d400604891800129d8e04005c,
  0x4b406c00120819769001810803c08006070052a8803408002410074d0800232af94000a0855d8001217bf5c0026080402100449880040807f3d007200803204084c0012083f48b000038803c0801279001100804e9c53ec003c029a7c000c1ef4fc00420412f0000a654ad4001a0801fff0649a8801806854800040802af100183080146b243800583906480002080035500500c801c2b52dc00f2080d6610001288006084e2d500003485dc080f9fd000a9c81c2080018d00fcb0801008016b505403080060800dff0187a480c00bbee40006049248000c023640002618eac40066a6b9b800b20983e1700000c812e0a18880084060460005808428450000f080120804b1f005ed4800239c178000a08004450e1ec4803e284408000a08024f501929c802a08028d501ba508006080026b00cc2480180803cf100180c804e8d57d8004e,
  0x80134f1a5308823c0805db9000c70809c08414590001188012080017b024e24837208ec90b000050800a080cfa90004ec80300800305194dcc8042080673f002c58800814d158003408005c90051c080900802b4b031aa0806808001390a16f08046080258d001ee4800c08001a50110ac801e1f4e500038080840500028081d80800d8d7f7a90820a0862b2b000024801a0803bff02c5d8807c0805deb0116d080447258d800f009635800c6080044f00f24480580806b590004bc8038083bb0100019c80a83e068c008808000b3102bf4801826bc1400c0080485b0020ac80140808d850007248024092734000a9209280096019dac008c246b5c002818feac0096537618006208001b106563c8060bf3d2c0046b7cb88001a07bd04064c5bcb0c001a0800fa1004b38812608057ef004e04803a32c23800ea080006b023364802c5cdfc4009608213cb00040080060807a11000f4c8030,
  0x80480b012538800608005a70e650c8058020e440020398dc4004c08018ad001eb4837a0800f0d258fa08142b5331405a80800989006e14812a092e933000018800c080582b000d20800e080783500032c80229f99c0000c0802c81055758800208000b30ff1dc80060cd0880004051390001a0800fa70187e4800a080226300cb88801e08001b116d55c8006071400001408027d10365a88018080179f0215c880040800dd5007aa08074b24e5800182a4678007808002f9016fe8810208010a300e4d480120802ccb002ed0802a654f8c000404a5a4005408008e100ac8c800c34ee6400b6675e3800121c3a2c0184093301500000c83060877d4d0000308006083bf1d0000cc814a080034708007610064b100420801c4f149fac803208009ad003d488058080588d000c7880de447c5400e6248d700024075788000c080049335e930801e08200c300010c80c6080040700a2f8801e19b7840052,
  0x8fdedc0002117a70003c0804601004fe8802485c790018a0805d4700069c802a39838800800a1c78000a08000bf076974807e78a8d800500831f27000338802404543000ae9f18ec03f6030c5801a40abd0000060771d40022132870007e08175db0004a4802a03d4a00054034398000e08044ab00122c8070022d94001e0800bfb05d48080bc080e84b000f68800a05e5b4001a080022d0280c0811216716c000c0dce9c002c08011fb02a34c80240e644c003c080293f03ba74801806470c00580801ad50292448008077f9c03b820622c01ce080048b00c9f08080150850004c080011b080040900f289039808042730004a8801008009ef04cdb88060080221b020508802c0739300018084b0c50001c08066089b8030000dc800a049020007208017b303b4cc8008080759100244480100226bc00021345e80030,
  0x382e4400fc43f93c006c8cd1c400a20825c7b00072880762d3444000e65245000be08019ab03279c800608002f57da9d8802a38772c005c019bc40006b592d0009a9f01a4002401cd7c0036265ba80204081885f001a4080480810c81000450807a03a43c003c0c815c003a080c659000ed083c20fcf34002805c8440006088f03f0000f080780258000014080098500c4b880de4243940034080064908d69c80563dcf4800640800c070297c08012080006b0b955c804a08051f50009c8802e08014cb062a9c801a080d021001138815c080009d08000a30df641016e080d279000b5c806601fc48014219230c02b808005150429cc818c080103d1d217c805408005270bced480600801f510045e480140d969c0006220510002807332000022e9f940064089a42300005481560804e670004088006044bec00440a5cec0070,
  0x81177f0000e4803004caf400d4bb3cf40006084d5cf0000988126bab4ac00105a1c2c0020080008b08000a70977fd001c5c7d8c00a444a724008e08000c1080029310a281022408002090135088192080202900d8ac80280a7574004e01c5a8001208003352ab4e4804e08025f7015b8880c02fdf78000c0804cf3000450803e98224c00066625880022a0a1e40012d181a000420251dc004808006cd00459c801401a5cc00185a089c01208b26ac03b40801445051b6c80660805da90031008070055260002608075d100772c803413a7fc000608004fd0f14a0803c080002910000490bdd0900080b462800a00836e0300004880380f81580010ad8ba800842d0c0000621ac23c001c067a4c007e0800727008058804e08385750000cc803008000f10139d480081d6cec007c080241702d1bc80de08001a301741880a40fd100020a,
  0xc5148000c0800d553e6a00805608001bb03d79c803603f38800d808009230059a8820437ce70014e6254c4000c080019913b0b48066114e7000120c2934004a0610d80058084815b0000a881a008025cf001af88196916a3400bc02f69c002808039a1055b3c800609e8f8006605d8f4008c0816cf3000104801201c0000010080010108004e101902100561d21440084080c4a5006d5480c608002c5043120801e080153700c22480040806539000f24805408006239e8d348240080c22f00780c80d20d44f000505efed000780840a350004008018151930005408002511c58388028019c380060984558005c04c7200058464bb0003ccc691801140277500060551e50000208f4d401aa0261e80022081082f0005ac81fa0800043ad2cc0807208013070018ac802e0800209009a80805004f16000d22cfb7c0130,
  0x87e03700003880f00806d270017c880900de0c800040d8c9000480800bc3002c40807805aab0009208118e5000104801c08021dd00306c80e008d77c001e097da800a80875faf000118835a08006c500310c82c208024d909d65080240bbff8000e08065a101477c801003cbf40036084160f0001808024080c81d001338803e0802b99008d14806407860c00a2080036d025fb0801e886a3400800555340084087dfd100002c809408060f500c4bc80ce3a8a580034065040003c35d1f80044080051b00ae4080241fadf800a00829c800b00802af1002468826e0816c39001bcc801e080032964824080620b831c00660802047017f90800c08019a900180880e40912e9b000010815c794cf8004608003fd1687bc804e1d07f000b008012cd001b508040028ef0001808005511391a0803c01f368001446a6c00016080017f02f25c803c0a2d5c0042,
  0x80052f004e9080080a4a20002e032d9c007a0814be7001bd08076b7c804007208023a7066180804221cfcc033808001a5009514800a2a2598002a0800dfd18960c806c0219b400a20a07e800260a46fc0066025370002889d8a00054081dda7001098836c16c3e000080801105001730801e0716e400480801127004c4c800a1ab230001801bc00007a08004ff004754806c07631c00900813a1700025c803019c90400760800d8b001de88006082fdc7000a44805008115cf00079c805a08c3a8003608108df002254803c08064c900032c804c324f6c003608001b183e38080028d89fc005e0819f270009c080320795dc010008002bd722bbc82e86bbf140050080017f82379cc08a0805921000328802408423af0001308018067f600030080438b00370081300801b83001b60822a08013d900c5d4801608008c31627e0806c080402500bc588038,
  0x2043c001a083214900009880d614ddbc010403ffdc01068ba08801760808d0d000544802204ac28001408000c701ac60806408004933d96f8803c08025e10073e081fe023b8c01c46255d4000a07d6b8000c0800e59008c7080480809b590013e080b40cf018006c06fd2000024d6b7c000408002bd010b9c804a083fd03000080801208019c70f6f04804603ae3000260818ed700014c804208005a700e500800406b9880068089b6cb00005884bc0802ecd00503080180802fb3002480801608010c904fca480789fe37c00c6098a5cb000018800c0c86400036085d3f700006c808a080003d08000b32972410170351a6000fa0800a21018a748086080002f0566e0803c08004eb003ad8801202d2ec00c60800067277d388034086b6a50002108008081dc5f000140803c08115b10001188028080597b007b488072175a1c003805026c00a00802acd000d5c80c808015831ef6048112,
  0xb933400de0809e81006318833c01b4e002700800049080015b0415810050080102b267e20805807e57000bc0807577000b18805403b7d0009008002ab0f7cd0802480858800040284a0002c0a46a800060cdccc00100802af100063c804a472838000601b95c0144498f4400f601af780022080004f08000c108d385001e1744c8000c08148ff0002d080c60d745400b40803e3300a89c805609e05000227346f400d2080025f03ad88804a06fac403a208008ad0172d082ce08013bb001194800809562c000401fd640030080004704d814800805b8140024080026907beec807608a7d4d00001880020805a3b0054ac8024082913700008c800c0370540006095918004008006417aa168803e0800679002c5c800a080035b0068588054080150506ab9080480805567000f00803c37f84800300801eef0020b8801a03982401b608041f9001618802e,
  0x8015bb001d3c805a080503f00986880720e7224004c08053ab01b924800e080326f02bc90805a22d86c004608298f7000390806e1990e4000a080375d00f7e080180801e17162270800808016eb0777e08012080013da6736c807e08003ad00464080a0080001329c400802c08001f700a55880160803f7d014244807808003b303b2a480120802e370019388054167940002a08095270006b480140289e4008808000359948b4804a07dfe00376080982f0001a4828410000139e8904808209117db00001883200800cf108fb28802408008e101ee60803602107c004e0d9318003c089d24d000020800a0800515003984804e3c2a30003008032770027f080200800b930b87908004080087100256880540800eb10292e080200817263001ae0805a0834d350001548016080024118d38080a8080090792f13080080800059216fe080b808001610139b0800608318c50005c481082790240038080838f015ecc80dc080008b08000b5027edd005a08009eb15e3588192,
  0x8023b10188b4809a082b373000be8802c1a5ed000101041f0005608008ef1e766480180800edb149cec803c5c00fc000c08051a70305d4805408005150aa2ac80460321f0006e0c5a1400400803a5b0125dc803290f3700054020cc8002808030cb0204a880c6080000d1634c480440800175022e74806427e97c006805897c021a080025f08af488374080017b0bd310818a0816a0b0002ac81fa9840e80006161e1c001208015f72173d8802a0824b0f00008c801c02fa3c007211c208002a2c69ac004a0bd640000408373c10003d880246ef4f000540800905007158803e08006b923b78c807e1d5b50003467dc58001208002e702f88c8030080d1d7000c3c80180805e57000b3480080802e9300134c801202cc8000883fe6d0000808032ad0009a0802e08024850165b4805408a171300006c80480802d4d006f8486f204b42800286ae048003e,
  0x800251006130802a08018b308021c81f2080034700d9a8803a2d12240002080006708002770cd1e1004008000ef021c60801e080a1e3000594801e065f88006e0800a7b00346482880c5883d0000048042083649f000188802e04ce84002c0803e870067f48042080166f001300807c08015bb01ac88803e2dde1c00160800233022f20802a08a0e110000548006860100006c08378470003788054080325903e880800c080d98b0001f88114080e97b0003c080ae080088300957c80427270e000a208001f702bbb4802606a8b00034374c58000608071210002648048081a07d0006548062080020b080059500e4f900707935d8010895a2580030060a08001208006b939d9ec80480801d3503a35c806e0810c8d00440880120774d400c61c1e88003c08020ef013f00843c083639b00046882e2080049303195c802c0f0eb40036080014b017e00802e0805989015bac8050095dc6700002c802408012fd00107c804608006f7002490804a,
  0x1cd21c005807353c003e080014b0173d88010080247f031c38803e0820357000244800c08154b5001984802a09a4f00126080002b0a42c482640880bf9000154800406c60c00442f06cc00700800a39580164803808044db00204480480800eb719edfc801e82f030001c08006d382b1f8807a2d41fc001203a700007c756858003638e9bc008413c644015c4811f401b20803d21014098800c02dee0001c037d8800320804859011e2480580800a6312cf3c808a100006154900082000e740000280800257017070828a087117f00017c81ae401dc00020041b000024bd00980070061ff80048082a1550000d880320f1cb4004208008cb01a92080060a6f340028080652f00207c800608002b3174fa8802a045474006e0b9b88000c02c7b0003a09f78b700000c80420800191080035900d939009c082662300048080a402c6380174,
  0x521e8006802b08802ec080260b01d220812e70fc0400a008001af14ebcc80262c15d80024080031d4dc1d080360396ec000c042094003cb544dc000403ad1c005a0800175080026900d399003c08005db827dc0803e0704a400224ef900011c09fd37d0000088114026ba000721f90f402e606b0d0000c17e908000248451c00602af224001603382800d22d3a14003212a8a0010008043f9007ce083a871e0b0001a0800de515bc74801e2c812000341654f80044064e10002acea604004e6cc640001e0825fc900006480300818b990006ec80480801915000fdc8022190710001201f8840042080251901dce880422850540080080363101388c81061aaee8010a0801307003dcc803a08053e90095d0802a0800f2965de34806c355f44002c08073c100047c811e081234d003f308086,
  0x21642c006e0b1010001c0e9718001208003ad080077900468d001208006cd37e0908056082ba690003048012080015d026540801c0fb1a800aa01a0cc001e08003a90070a880ac08000c708001190151e10002504d540078089e6c01809eba6c00463dabe0004a0ccfb07000004801c07713c003c08025f902ccf4806e0800d4f0296808004080026b1f5fa8804203708c0080080076104ace485fa554f00003632f32c0010522abc000e5d47c8003a08016b500387c8026082c8c70001a8806a942dec00120817b850002a0800c097bcdf000018801e0803497000ad480606d304400020800a81930658801e0800abd001bd4808e0265b0002608008cb015bb4804214d86000180800ac1003fd0802e92f214002a080015108003b30340810002080de61000f2c803001d95c002a080103f00d05881480809b8d005a7880ea080109300123c82b8080127d004704808a0800029080002b1d75a1000c,
  0x37b580102080d34b00012480480806e3b011f8c81e63441f8001c08006493814808006089e0a5000024800e0806295000c9880180813dc900023880600ac8580004080004f173460803008005cf004b0080960800d1f004524801808009a902b37480120804b1f003a80800c03c948001233ae0c004e6d495800200800d03001b6883ee03c504023a0801613000fd8805a0aa1b401d004d554002891526400740800cfb07d5cc808208009e3db6d3881925f625c00361482d80018413b98000c100028d009330800e3af2740058336114001a041fb0000608231a30010648024adff84000408070870048fc801a081e93b0000a0800a083c59900038480620368d800ac0803d91054330805049e85000728b71ec002808051890054cc83e408034f1056a548026086f0800f621842c01446bb1cc016801df8402200818ffd000a2c800c,
  0x27305800be08002e72ccc3485660bdd4001ae080358f00572480240801e6d000cfc80426b2de8001a550eec001244af400006082774b00041c802208139eb000570807408003cb01f8c88030081a3b10000f8803c08072070009d080de05d9ac008a3165e000160801b4f012eac8012086de7100003080200d78d0002e0800d0300198c8014080594d00805c80580800a211bc0e480de08013c30367e082a2080057706a19c8042302528030a7b3f3c010a8018f0005e08c87af0000548002081763b000d70802a08035bd011c54800a0801625001b18800c081ead3000090803c08069c500a8a88012b492c4002a2c58c001b263226c001608272750002d0800c0801c8100c3d8809608010af1cf8b4802a080043f005aa880d8080009708000df023209000813a57800060f3b3c00220623e800d208113950002dc800c080189b005b2c800e03fd1000e4081755d000148836cb900b0027c,
  0x1ec6c005c080831b01072c80061abd6000d808004bd195b508028085510f00006080500709c000060811fab0000dc805e0802ac5028128800e0800bc3006794808408030bf000adc8004085c18300009c80080eb2ec006a080020b2d4338811c0801d1b003490800a080823f00027c801a1aaf380066080085331f6dc817a559c5800345cf940001820799000440802b6f010a4881502c8b8804e601b76c008208004c1bf5a28800203077c00360800cf70476c8800a3d7ab40006080755f000b88804408007bb015100800a081b5f900036c80240801273006e4c800c080017509c39c8068034664004e01f52001840804e850016f8803001e468006004aec8005428d1f0001a0801da70026ec805e677a60000208022910010f4808a0acbf800ba080f77900019c8018080113900a21480060198380094080524501e8d080621e31c400280801fe7000e4c80aa,
  0x8001d308b254801e8fdd38006c080175d094830800e2d3364006a043140009002a1e0005a046c2c009808006fb0b456c8102080096b148dd880120800e3523620c800a080083f168780804e046c5c005044f3e400721ec5e000ee080026904248c82780801d9900502c81fc08210b900021c81e20272c8002e0348540006855c9000501ac290000a080993d001cbc80143dbf2c00100455c400cc080002f080008345eae500181f98b40056076400000403aab800020837379000244800a08002b32074208018051a5000380800fd300424080340800eb7003b28802008001df0191788078029c38007c0800223080023904cd7101580843e6b000200806c0800265059c6880300802eb7001028802e080da23004b8480720809c35001a5880020803d9d000e7480820801a111fd880813e080082900be74820a4db89003060803c89000444801e080184310a41880269bf15c001c,
  0x30dc4004e197b7000340802b4b0015a880060841fbd00009c8054080166d002dfc800c080064d002c1c8036214470005408002d7055638809608002230069cc804e0a050000c80860efb0000508040294090004e0816b3b0002ac8198027e34002c0802e190016cc80960804cf100c92080a62b4ea4007872d47c0264080b8af00039c8134080075700422c805e0801b55005e9880727413e4004a080092f036a00800c0821ecf000b98800608002b3148ffc80a20803c5b02fac880fc0800cc702186080220840f0300018c801a04fbe8002808017d5001398805001d708033c08e4c000280966d2300003080060800517031f8c8098080098f22a4d480460800035080023b51e899002a08004cd241c2c814c0818b590004f482700807d390014a48060086649100004480460800af3001890805a08002c50e0634800e16564000dc01c848000c0801da51943d0800808092710011e0801608005cb52353c8036081f1ff0002888042,
  0x806dc3000db080180800119010140800c081693f00025881f203b874055208000592335208020080044f009220800a479a9c00200610cc00122aa7f8000608116410004e48042080062f2f1608804c08000e364dac08002066cac00422da1a8004c4895a0001a080247900094c805208034570200b88008080f7a5003688800c080871d003da08030080095911864080120800fbb05a7cc803cc6c6dc004005031c001a08000df08001250128b1001822b440004c0800cfb01f668800e0801b73000b8c805220fad8000608000b58c463c800c08065530002f48038093d8e700001c80060804ed7028658805a080017500e5fc801e0803ebf0003b880c40289b001102403d00228480f2001860803ed7000d64834208000ad080013d089ed1005a0344e40016869250005408007731a8ae88060b17218008a45255c000c0800f4f0d46ac800e0822ae9000d40802806c9f0002c081023d0004e88036,
  0x3b5700001e08024fb00356c800a0800301835890809c6ca4580008080bf890005688046080263f06036c803607ee1000ba028df400a470b934000a74fee0006c28b5b80054080015b08001f3036661002c13011800280806689002118814a41bb24014a04ec9000ae085434007408006d9a08254800451f6fc00142a9e6c00460b23b000c00800c6113bf30803204ca6c003011c354003415924c022e0803299005358840e082771900021c800e120470001e2add9c001c08008cb0752f4804808000612a92dc801a060f68003016b0f8001e0676e400060b875000782798c0002408031a905ceb88076141bac009c08020e701c5cc815c080074b00225c801a021b98006408023e300daa0801a01e55c003008017231d645c8024085b8350001e480420cf740000a080014b064efc800e080109d0045d08010,
  0x100a4000aa08000df04a5c480180804bdf000b74809608003e50386b0802e01f4dc001e0800527019488800c080024b0985e080480847b8700009080260c0b9c00820811e1b000600800601a7cc002a080074b170ca0803c08004cd02e8d8801e0716c4000208000bf0bb0d8807e0800a5700af7c807878fa340006b10310002208022f7125fc48092080793900d64880e2080007f080017b023dfd004e08047fb0212b880140819871000100804c1379e8068a08024c500117c802a08010f100c300815832bc90000608006fb01d9848040084b4df0001ec80123cc96000500800c25035f008010080010d00f420800c0800577080065b002c890020044e28000c59f590001e080051187ae6480c608000a74bab58800ab2c734006c080014b03a32c805005143c00360f60d00088080069d2f1de080b60500e40028080388f01521c815208006f10fc1c082d006982000907df3800252080c70d000434816e,
  0x800233010178800601e0c4001802b96400a2080220900270880060804f81003994801e08021b305bae080542ad6e8000608013bb00904c802a0802c390028b8803c0800a61018020804208001150434e48018d7b3cc0052080010d08cbf880080f8c38002e035064005009a0840016080014b032eb080661daf540078cfe3f4004e0823ec3000078800208011a116177480421abbb0020a09ec3c02081742c403aa08292e100032880c4d4727000c201a5dc00a008052c901e2dc80740800b230020d4803c04f5f4001c1660140030080635f00030c8036080160f1afc28803207a0a40036081fac9000b488018080d04b000958801608000b504bdbc801ea6cc200008184fd000100f38700060080346d015ff0804e08004c12590448062021a7000ca41595c015e080089f79f64080d2080026904d99c83de092d73b000020804c2c77380084,
  0x20a9740048080be5d00238c805a46a3480022081589f000114800804b47c0006080944b000298808e0800c5b318bac80120618a800d827e47800682b14c8037024ee9802340800133080031d016fe100840ac188000608029f300558c802008024f70015748030080071f03c244805208470ab000108801420d520001c2141e800fc080052908005bf00363100aa0808441000e148060081a57900013c822c08005b3017e14801208002770208e0801208001192ac5c48008080226701306480360a1600002a080015b00eabc8022159288000605d9cc0054b8fb84001e394ea8000c080005308004c104ae21003e01ab64002a0801b470a5c70803c08001b1405328805e080468d000714803208004cd008b2880220808dad0005c4807aaa09c001000800233740f40821c02f05803f00800ed50ad71881f80800edb01a6288012080025101674c802a0800c730473408044092018b0000288022080aa5d000da48026,
  0x8398270000488026080aa8d0009ac80060583f000460807c730018b4802c01da1c001608000b308001c1046e0100300512a000080800c95020f3080280800c11021fc080c6084637b000054800208008ef0aded0803c08024af00066880280801d3f008598808401bae0024e080188f03a77481c80800e4b02981c814a05f36002ca35027c000acd9578000808015bb1386e8801e0801b6b00f5148022605448005408010c1034a4080020d0bc4005808017f50b562c802a088d8800e00805117002998805e080044332345480360804c8d017c70818208009ef718a8c8016a451a0002a082a4eb000054800c0800bb700324c80060802fed07d5c8806e0801ce10112248096026a2000b80802831001e30811c1d7de8016e0806ee9003b4481a40800d0300220c80400801c130015fc800208003b903a4308096483f6400f4081900900252c80ae080076d17862080180813aad000b10807808008bd723fc0801208021c704806c8008,
  0x360a80020038ab8007ca1fe200060080072700366080141489580048080015108001a301e129004e088deb70000dc809409ee74004208005cf0ec0a081e608001c9080070900b7850072080247d00f57080140809ac3005998802e08001f304520480088106d402202f0dfc02a80801dd700dacc82221b3ce8002408003711012c0801c4befe8005a08009d90c6cfc801208007b555a55081400626b00022080005305307c805a1c14780072941334001a0407600004080c92f007428800e0e7604000625907000240800fa70180c880222bc644001a080307d00187080a627207c01380803b45008d9c8236dc2b68018a0801b55072d2c80740a7b54011e0816dc500045080ba08000251d3e2c81ee119f00005a0802d430043248022080037700acc880c8026f180006080d37b005f9c800608003b35bee6080220804f07004ee4801404b7fc0004080014b080015d0121a50042,
  0x156ba0005408000ad0b6e388006271d04003205091800340801393004ce0801e08009f7db8c4c80126fdbc0003c0802b27047328800c08004490040b0806e10679c0036543c98021a3322ec047603e3f8009a08003a1004dc481aa223d40000802da300028080009d0b39a0800c0800a8123a768800e03068c002a030fe80046080019903d4dc8084195204006e0800265015118800c2e07f0003c74cf780018080a03f000d78806408001eb1db9e08014025e3800e808002ef01867880020c6fbc003a080006d029e50806227052c00c4090c2c70000248036080b6ed0004c8800e822ab400dc0801b31042f6c8056080267b002108854a08001c1238a4c800208044ad04166080e4080009d08000c5020d69000c0801c99009bc080a00800ab5295200806e4322ec00541ce4fc002a0801edd0953f880ca087cf2b0000e480121c2c30005a0800af3108bdc8012,
  0x1ff860001e14760c0020089a64002a08019310ca8b0801238b21c00300802ff5006d9c803008321fb00004c806a080079f128358801406b0900028bc4a20001a080477100060480040800d8b06ab0c802c11bc34004008000df53cc7c80f00800b473abb1c80963bfb80027e080041b1971ac806612c0f8004c0808851010aa080f208027d10018c481ce080f02b0023208166080008901bfe4809e09e798006a4e9084003208004fd02cb6080280a3350001a01f75c000c0800053080040f04601d0010081267d000a7480020800407026de0801ca919e800140801da5097c408042086784100002c808a0440c8007604b99c000202c3680066b48254002e08530e90000f081560803d2d0135e48456080080500b14881a050eaa80024080013708581080d6082e10f0003e4808601b2c8003005642801201f9798009c0c90a00028a768b00018,
  0x800d8b0b2f708066080669500103480c6175a480012093ebc00340800329783ffc801232c80800020470a4001c080046900b4fc8006b8c4400030080005911f820806214689c0016080164f002a9082289718200428d3ea900016064d34003e08005cb003d28801c0800049306e7080140801537001e28800c08003a1008ff080c608001c9a914ec800a192b70006608017b904df4c80260805a3b012ae8803606cb0c00a00800239009c9c80960ab120002c08019a9012b08805a08000a7029434800c0439540070066e64001e08009e35d92a080380800959010cf080a608119ad00023480420800065080006d0961e1000e02b8d400060803925075148803c080001d084080802a0803d1b01ecc48334c6bab4001e058428064208005170267cc804e0d20d8005a080548f0003e4801411bfdc0030219d6400180800f071511cc802408001250334dc80040801ecb137cdc8006,
  0x22e51000446142e8071a17959c000608000e50138e880587405f800120804dd70004ec801205ed10005a08003f5022f44800e080b01b004c008012048c4c00720cbfc800600800b9b0014c880b402e3100004080016101ae388026432b44001e080018500bb408052080004903ebec80547e3a8c02460801565050c58803c0cd9b000080684e0005a0484ac0040080b7f50004bc8354196014005004c454002208024dd0716a0805008002b300d58080040800e2f02fc58803220884c0012080486b001270809417b6080072343914001a08023f902fe30808408033410006b880a24a8aa402da080074500399081a60830b870001348042080792b00fe60807618477c0002bfe2d000460800c771c1c7c800e085899100006880404e3a98002008029a1034a08803c1ef5f000167cc2b400800801f7508005c80660802c6900a79882c4,
  0x804969000e10803c08206d1000078801e080021d080023305e86d000808014b1005e8480280802597000f84802c9b113c004608000e3023478806c08000113a4580813808002955f87708006080074f00282c807408026cb00113c80241186f4002201ef9000260809497000734800608014210379b88018080264b0013e8800a080395b0438548012080c49900483080544ae5a80036087e340002046118000c7698e001380800bb9001df081660569940026080249b0164688120080085300f068800a08357bf0001bc805c08001250238ac85265b14c00108135b7000320895dd900002c801e080a1fb0083b0800ab45f4c007409983c0042892af000a808294000060ff39400343592ec003c080015108001f301368d000c3d8a44000c031bcc00060800d1f001338800c5c6d00008008001d3080025f010401000c0b5343d000008808a08034af0513ec805a3a80e000d608004270103d481f2,
  0x57e448009c086970006201efbc005206079801740804ed7011880811603355400700882f570000248014080b3cb004fac803c79e374001608025b100cc18800e0f992c002a080191b019c58802ac8f7ec00c601a8d8002808008ef065ec881342576e000c0080008b08002a1025121009a12fb1c003809fd1c008406e2fc02be1bcf58003008065ff000478801008002b30053b88078a5a9080054088e60008c084b0fb0001a8801605868c001222d988015e0800b8d013174818602a6d0000a0814def0000cc8002084e59b000188807c08000c708000e301a0a1001a40c46c003a0c1008002a1a277c00243c783c000e849740000408020270014b8802006c368003407677000060a2dd4001a080022d0097d0804608002e70402b4801a0800737013330879e2a67640028080009d027114801e1623a8003c,
  0x811e5d000120810e0802cff02406c804e0243d800a808043270005b880a408001cd31e850806c125728004eaba0ac00cc08004eb00edd4804c140274000208000e305b6a88052029a8400440bf66c03420800dc7003b0880cc6b93e0000a080025f010434804a08004bd0060f88078321548004c080128f0102f080480376e0005008000bf08006650244010052080007f128afc809c03420c002408e3dc1000024805408002a51bddf480484bbbbc000e03ee580120098ca803186ddf18005808023c9034188803047c1d8001e080043f00f03c8020080103f1f276c80580800d5500ffb48014080872f00f9c48058080dae7000a5c802c0802eeb000a84807802a61c00640800607016b3c806201fdb000b82e59c0001e1087bc000621ef5800541228b000540800be900496883740801bd100994080580800269007e90808008024b5001f70805e0222fc0066,
  0x3647f0004e03fa24004c516a5c00089cadfc00a60800653102ae080ae080909b000dbc83120803401006060820a080039781e8a481860801c8d03ffc081bcb44158000816ea880028082a31d0001c880020803e0f0105d481262430f80010020568004e08016db07cd4c80140800bc30a8734800a080036d45c420802a0801039060bdc802608000fb08001c100e501007e0801a0502875c8036315b6800120802fc3050384800a08087a10001e0800e29b9dc0006059a3800a804119800600803e65000508803a083372b0008648026094f7590000288288cc605805f408005c90088f0802e0800b894d73fc8056d8cc88000606368c0048080035f3a1aac807684b520004e567d8c000645577800300800dcd00d7b88012019cbc003c08000ad0b3934806e08005cf01946080640801cb70063d8800e0801aff0ef21c802408028bd00071c800c05262400526fbe38006c,
  0x3a7d00152080260f0e31d4802a080574d0005d8800a0813edd00222c803e08005930b6cc880220cc4ec0042080005908000e584cfc100120b220c0008080006b025c248036521960001c0802c0f002cb88044023d20001c08007e102e0f8802c080fe4b00025080106e553000420800a5700510c803601e540001e08009d909a3d4803808043bd011f5480722161900010058950000803038000480800bdd5e0c10803a322adc002a58cba8003c807ab000240800049072a38814008001d302e0b885f408001a323e90082882a9a700028080ff8b00072080320804aed03a30c805803c6cc00025d312800160f50ac003c07c7c40072080055100630080020816a590002bc802845cedc001208018e51dc328800c08006fd0b75708030080143b0051f0800e0804adb0076b480160f0a3800140800ffb098b60804c080026b1f1058803c080057700fc308044080db730034b8800c,
  0x10000171f68b48192080010103edc08012082f4430004ec80360802755001710801a3842e4004e091a21100002080060c9a521000004801831e904005e0d4718002a08067e502201480387c801c001e5c48d800180818c3500161880060804ffd0009c4806c5f1704005e35b488003e08068bd0009d4805ec950a0000e44f53c009c0804fd900063483de080123140441083b808001a3015360808411eae8005008021e900f688800a03c0e4002a084b4190000308030104d3000081a46e0003408004cd024fd880088cc1980018080201b00a7188046080035f07b95480141841e40042080690100d700807008020c302ee60801a094f5400060800241118b20801018e340000c0800f4d002c5880620804429000514808a8e6db0004c0a0728001801e888000208000a701787c803a784f50005c08058b5000e3880c0079ca804980806449004598834c,
  0x80238300f9ec800409192c007e0816ff90002d0802613e88c001e08035650605c88064080009d0d0bc080aa236fb4000a08acf6900001880420800dff041bbc801a0812f79001ae0801c08111e50000d8803c080ae8f000150805447c2680060084579d000138815e0800a49304fc480400803f91003c24807a06bac80028080241900d93881c2026094044003a3dc02920800035080006d06c66100020814ce7000b0c803a5ccad800800c8dc80036080424302429c815408a3a9b00009c802a080337300090080362118cc002a6893400008084c2ef0001f0801608025ab0011948020080cec900041c80120801ab90015e0801c0808143014778801a790a5c003c11584400420861e070000288046080068500a794808008051a102afa480060f84e0003c02e808005e03aefc00b06449ec014e01c5f0049e0572c40032051d100004080032b005a1880ba080006d0711248078,
  0x80189d0049fc803603ec9000a611439c0012ab1020003808004a3050b3080360b7bdbb0000048010178cec00180381b4002c0815c1f000814803408001614b8c0480bccabf64000a09049e3000048809804c85800ee08007450ad5a483c6080022316f4108042080018d08003c703c09d00080818dcf000094801e691e80006024c2c0005a46061c00781b8a44001e0800b4700f620801608000ef8137ec801e0805aa3000bb8805008001af8b21a8805a5e92dc003a0873fdf000030802008036d100343080540800e8f00ab8880b87513f800560357340036080f377000ec0800c0800a6101169880640812c250005a080780800ae7025350805001bdf00064080083f005c5880e0278168026a0807ef1000224802404d1dc06060399e0000c5fcee80088843c780048020238000c080428300129080120800049035d5480181438ec003c01d43c0038,
  0x2bcb28010e0caa740072080065325f0d8802850cce80032229a44002809b88c00380803b2300a64c80641c87a40128451f3c00480821eb900038c801639f4b0000e485e84007802287c002208008db0126c0801208004b15e4dcc806808644c005a08017e10a538884ea0d8594021e080119b0013a8800608002e3080062f0051a5002849e68400020800ac1024278801c0800dd5104af080720567b400180805f35001764803e08245d50000a080460a6f2c0098c9902c008a080b903000910819e080179f002d74805e120258000c080021d689700801408074dd002be8800a080010100fd5c80620800371007a00806a08001e701218c803c1a91b4004a04e7600034bb8e880084089f3e500003084ca08008270039dc80ac0801345048e04808a074f70005034a810007208018431fa23c801e080dded000110800a08001a30096e48246abd5f0010a,
  0x20f98003602c19400100829dcb00042c8012080244d000fd88030506bf8005a0800287049c14807208267c5000390804e0817b310016a4808a0230a0012e7cce34013e0f98f801080800a3901e09882d603929c02f208000b308003fb05fec900240c04e0002c08134d70007b88082050b44008608027530009e8801008002810059b8802401c4d0000e034384003a0809095000480806202e16c006c081b6e90001c4802e08008bf004338802c0800b11068210802a08001af04022c800a08047dd0037c8801e24273c001835a2ac0006081636d0000f0800c3849a8002a080110b29aeac808a08006cd014430825808024d900a1a081b64de824010e080f605000ca88008070f1800700820dbb0003488014141680014a0800101ad956c803c376d74000c09cb0c0010080af6d00aecc8024080163d000c3c800e02757800b4080ce93003cb0814401d0a80048,
  0x80aa71005094800e08388130000b8800c4233d0004e080812f00083c80180800bcf001a8c80129fdb2000220806f8f0166bc804401af0c00340826fc30006848422042cf8007e08912230000ac80168a1b0000540801a350027488012080220f0a96ec8020086b2c30000ec802208000953ad850800608a69cf00008480180beddc0060d5f93c00080b3aa400340801381004c4480a41699ac009a08002a501f140801a08011150069d480400804eb50009b480f8080092341adac803a60b868001a0e231c000608020ff0079b8805a080900700b93c82e608009850035b881e8080099b00660882c40802197003470816808001c1025f4080421629bc004c5efca400720d884000140800fb500465880220b1f540024087135f0000cc80146d4704000a827190004e080667d0003e480c008028ed00152480600c2844000e08012df060b38803c08132ad0002e0807c02b5180038,
  0x585d8002401f800005a08006fb18a44c803c1a01b400ba083b4ef0002a080540800e8f052668804a0806f2f009fa4801e0803c7101d2d8813293575c0034080023b07a1fc807ab1ce08001e3b22f4001e08083690004d080300800cbb0028f0801608007c304517481fe576c4801aca4afb0013008048550198f081fa0807b1900da0c81e40800b9b25871480060802dd3022d5880020c5fd40006a648b80004080006d07bb7080e64efacc00280801625010cbc805018bf5c003a746b20002c0800047038b28805a315dc4007601cde800741e08800064080a43b000768814008023ef01fd9880c47f647000cc080258101f00881440801df907f6b080f6080103900c2ac84f208001b702484080382d5f50001608001e70231848006443e38003c080010d437fa0801a08201d70000c48054080013d2fb01c8006080017b01040880240800833001c7080d2070d3c0004,
  0x781310001208003553fee1c80520331f8003c08008f5004dd080320800bcb864b9c801e53bd30001608000892923148024080055707365c80060a7310001208031c3004fd4809e08008bd046af08072080062338797480c411c4fc011656270800ae26dafc0028080de190003cc80d402d68c01840805c2f000b94809c080016701e81c82f022cd24000408007cd01d8ec8024080004304007480c810f16c01180818d45001dc4800c087975d00005480300806c730044348012a7aa68005c033e00001e080796700024480ca0800e9b1fdbb0802a08224e900009c804a99b9f800b4048e6000060986ec01849b2adc004e105f90003210c2140030080048124e39c809c0bad3403240803ab700ab9483fc086634d00005c800c080009506ae14800a0893a8b000078801e08005e79b13248002035d38001e033dac002808000c740731c801208007e103fb888048,
  0x8079d9005694802a761100006e08003d101d7f4800a56dc90000203601c003a08000437692d8804816daa8010402f500005a08009850f520c803a08009230087788018081bb800380814b0f000118803a0801ef700a77c803c080066559060480320ac2b800c00805ba30003e88216080088301254480d8080cee700213483b847295c00065cf070004a3db914008208001a344f268823c0801499368500800a0804645000864802c0802d1d00548c804c1cf82400bc7e9b14001c080016113241480142d175c000a1540500036081b64700075c80088c1cdc001c0db36c002021e0d4002e080004711c7c080ce0800581bf3b0480c60801fe1010708830aa2b55c00120804a8f0266a0800e1d5dcc0118080130d0124ec803802018c00e818cc84007859edf4020c080041901ffe48258080009d1b8a7c802805ad44005408000b508000c107d52d007a,
  0x9882c001a0800dab3df1688420081eea7000328807608131ed00018c8030516b34005a0824bfb00025880840307200008b54d70001802d5e0000408492b30000d8802c0800a630369808006080c64f0002cc8018abfefc001008048e50067a480480801aab048a44805c080a94300b20480305d19ac0064019a64005a03ed000072081763b000594801e0801655018ea08018437850002a083046d000654803008000b5025ee480ce5cf720001209a25c001c08005b317af84805008000a3ac51ac80480800bfb01f8dc8058081e7e100021c800e0914c800360807eb900520c8016080d7d1000e10805404e0a80030917cb800328be4ac00100804e790012b480ce080947b002858819e03202403b2081f4ef000a68828a01d924002208001f7080021d096ed1002a09b76c003208033730113788046139a34005a21c16800a8080038f0110e8800606e7540054,
  0x3e2a9c001c080033702784c801a08009590023b08004080ca9f003498803c080018d048810805008000e901cdb080340805afb010518800c0832c8300033080f2025eec002e1468b0008436a338008416c020004a0821b4b00142c8066080013908005ad02350102a608011630efcb480040801c270013a4800863c5cc000a01e61800480df608007e080e46d004a04800604389000da081314d00028c83f0951eec004ea7d040001608000c55ac0e4804808055a9008274801e03979800241c8d80002a0801231003c3c804808027af000d7480062b8c300036087fc450000248048082793d000d14801405140c00100803c29005d848018c9d31400c801a8b4000a0803c01041f888030029a78003c05c2e0004e080262709810c802c0801b650406e4801e08024790498d0801e0494cc002410677400280e757c005a03577800bc0809ba7000250836a,
  0x80036d02706880d8058dc802589e4fc8014e067f44000274bf7800124fed6402fa080d0a3001690801008007db0020d08012023544001a080824f009f98801055e588003203e314006408001c90be9ec801e0800dff01653080660800209640044806c05f49c00e402535c001a78ac10004c0800925706db880480800281a468c8809e053674000a38f748008a080b07b0009fc801402c39c00780e9f3c0006053e60000456c50800ae30bd84008408001a30699cc80323e51b000049d62d801740808e1f0097e0806208153c50019c480a03ef43c002a0814a2b0008e8801e085a1f700003c8098083064f00090481200304e4030c080151f29b95483ae0802ce9000b78800a0800407300b7c8008080010d0155cc803008088850005848022080069d04c920801a3a9f5400160808c8f000f008032080059500805c808e08002bd0fb5808062,
  0x259cec017c067244007e349b4001440878b870000e883a806da180078a2f9e800908ac1a802020801e25000a5c8066080025f038e08805003c74800780832da30005f8804e026b64001c080166902817c805408007e1154e6c801e080179f0027c0800809c51bd000010800a08000a30481bc80326fcb48005808048cd001ba88008079148006a08061b500d9ec80420802ea501cf2080f01287c0001e0804c570006cc801230a1a0007a080014b01f66c843c450a14013208003b908005030044710138080048b33b0a0800c6adc88000608065f300855c803e0800ffd1e5980809408044c9001e78802c08012b90049008024080080534c2b880820807211001734819e080035f134448802c01aa20002a0a1054001e0801ad700361080481e8f00000c8a8968004008061930002b880020800e7100222480de18168800300808411010888801c08002d700d590807204e9840032,
  0x80432700036c802053856407060800923044d6080084a8df000180a9d60001008047510003c0801208002950e8c5c805c04b6a40072100002543f7008064933a680014080075106ad908006090c5fd0000148004081c675000abc8026080846500391080700212d0002c0811b0d0003b880720811629002414804e08003fb027e98801825b628001808007091364c8802e0801df904335c800e0803e11000e2080a6082948900060c802403ee2c0032080008b080009518396900126c5434002e0802405009cd880388b193800580800455008268816ac8ecf4002808001e7011f1c80680b8dc19000004801808079cd014abc80460800b11013068809c2476e0000e08008e10f50e480102ce4040018,
]

theorem S0 : RSFrame.seg 52065408000000 52065408998842 0x410400004114500115105115140001555410014554104144101041150004011104144100545044005044550000445504014114044101100051410500104505011144100115015110550145504510145504101455005004100440041014004400504554005055100004515000144140105011415154104541150414100114501500104115410005154100144150401055104004140044051404054114040140504100504545015015054140540141404014404104544011055500104105415040014544114105041150040110114115110141545500104554005015100144540101544001015554100504555554555544555555555555505555514555555555555555155545105555555545555145155554555555555555555555555555555555155555555555555555555555555545555555555555555155555555545555555555555155555555555551555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065407991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52065408000000 52065409000000 52065408998842 0x410400004114500115105115140001555410014554104144101041150004011104144100545044005044550000445504014114044101100051410500104505011144100115015110550145504510145504101455005004100440041014004400504554005055100004515000144140105011415154104541150414100114501500104115410005154100144150401055104004140044051404054114040140504100504545015015054140540141404014404104544011055500104105415040014544114105041150040110114115110141545500104554005015100144540101544001015554100504555554555544555555555555505555514555555555555555155545105555555545555145155554555555555555555555555555555555155555555555555555555555555545555555555555555155555555545555555555555155555555555551555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065408 * 1000000 ≤ n → n < 52065409 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065408000000 52065407991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065408 <= b) (hhi : b < 52065409) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065408 52065409 RSData.cov b hb hlo hhi
