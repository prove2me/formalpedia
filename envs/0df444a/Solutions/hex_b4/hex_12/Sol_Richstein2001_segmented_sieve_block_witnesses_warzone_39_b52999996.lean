-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999996
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:20.573486+00:00
-- url     : https://prove2.me/submissions/7353d356-1c15-4c45-a6d9-1f8f025d81e8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999996. Every even n in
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
  0x8110bd0029c482240425e401d80ab169f00000c83aa0800071026c2080420801d391b3d7c80540810f3f004904802e08009251c747880a208001910474b480024a97700058080043f2aa9e080480602d00044080daf5000c5880d6080a56d00312c80a808000c1080018d0aebad0012cf6408001277691c0002a21340001e092fccb000014802a0800abd06c370802a08049e70003448006080007f0334f080b808087a1012420800e6c23a400d608005cb55f3c883301ab278030829a90801aa03c2bc00402f62bc01dc0835cfb000064801e0a0820004604536c00ea16e78000140840561000218801c43a220000802a53000180358600006080160700303480120800e9b2c02d0803c02e2c8002849b078000e11da24000c396af40028024da4006c08005d100629480240811a73004824802a4a88f0002c767d08001c9d47601634,
  0x2ab3ec000a08023c9003b28800608012b51ef5ac802407a3dc003e096808000a0a63d400ba08164f500012080d20415a4002086b0dc002a081001b0013288028083b76100004880bc16f760000a0825fcf0000b48012080059908007cd002a79004808086a70025f8808605561c002401c214009a30dd7000c8080366b003c8080d008012cd001b608104080f5c900059880b2076b24000e0807e55000688804654c98400a4080959b00791c838a080103f015010823e02a564003208000e3022cd080180822a0000a08013bb063cb4805c04b7dc001c08049e500156c801208002a1007698804a0800233009a54802815717c00326c85f0004c080022d0b182880c20809d3100203c807e01f4c8000a08000d3058d0480542c9b44004e0806601001f80814c087ca990000e8800608335e300067c800a080e657001338804e24ea9c0006080011508001910130e10036080095501032c8024,
  0x804903000688822e29c32c00a208011a500107880104f372800e61b512c001001c1dc0054080a3a900078c80060800a99069d68803c334da0000878e5d0000c0800815088e38803a08108b300372c800608004259aa7d880720824f4003c0800397037c74807a0a0434d000008809a0803d9d00f36c80f274257000b813c3e0004e0812f8f00033c80d408ed97900001c8088071fac04d608fbfd700002080fc080da2300093880780801c4f07faf88016080080f031e9c8030024edc002c41fcb40028080287501e5c480620801795273e80807008073c9013c2080180717900038080634f014c00809604705c012008046c7046f4c804e08d926d0000288084080094f0024b080100800071080008308b1710048164040005408026ef004cc880141cced0001c08020b900154881140803f3701b1b0801a0801ab1019a448178080028102bb2480660801ecb024c60860e78d81c000c080c17b0008448090,
  0x8018710016bc804e08000b502adb0800c0802231064de8801408d2dff000050804e58b014004002940c04880803745003cbc80480dd9740018080538f001f9c800608156f5000278804c080017b0583e080541791d80006080472903d4dc8030080351d00f9cc803c08010af01bdec802aa2030000120800167080055700d7f5000c053cdc002a2e983000740c278800240801697018d4080605b0b8001020801f3900154c81ce0800503024fe08136258ce4004e0800035080072706f70900480307c8000e49317400420800ce300ea8880e41395a0008e037bcc012608104ed001b4880c60534b40006240d20000e02543c006a08000290c10b080180800bb75bbcc0800c08000bf02f9e8804a080fe570004f480060802ce1000bf880420f7954002a080040f8143708006080048b04cbd4823e080254b00fbe880d40800c7306eb0080ba0800f5300817482b6080001d388aa0809e083d23700041c8096,
  0x6ac6c001629cf70000c0800049132dc8801a0815ac3000b3c802208002a10064808020022dc0004c0801021044e0880023fa42c002a08009073dc73080303a73900024081cc97000658805415a100002a424fc400a808007cf002bdc80281d03ac01be0800119032db08084080ce9900723880360801343000e8c807c0800c076f395480240801b59000e34801801a3f400024f4cc8001608011c304ece480120a8b88008a0898b5100005481fa0993ca900001084600c4e3000323a6684003a5a33a8004e0816da7000924804a0800611022e88802e0356c400480f2a24001a08006070046a8807e06f3a400060e97a00018080dccf00043080283766e0003008004b1080059900a081000808011ab000f508018080794b01a9c0801e0ad894007e61e3880046080010102727c800808002b3014ef4827a08003b306a728824e10957c011e5e15e0002a,
  0x802c69001e848044080103d03f23c80040800a390269c4802c0d540c007e5509a0003608004bd04de24809008002a11c6964803408036e903c57c8036080020b08003b30135c10072081a131000dbc807a919ec8001008005b3002aa8802a02b89c001208374930004b0803208130d9001004801e0810223000230802808001f708002650088e1001ed2d05c00ea0800d3d02985083d415b49803240800b110031a081c80802867000650804e12733c002808009eb002b7480aa50db300096081f3cf000134801c08009555f51048014491eac001c08024c503978c803608017e90034e08008082ebd70007d080360807e41011b7c802e270768000e080122b00bf1480040800fef002934807e08003a1024dc88006526b9c00300800c0b07d6dc8038379acc0012120328011e081143d0014f48138080029312aa3480e4939c54004acdd6e00034ae8dd80248080049d00380880fa0808d4100024c832c08047e10017848030,
  0x898380062039db4000a5f4600005408002654e0af8804a03b86400e80832cf90008ac82ee0800c6d010ba8817ca70da000ac080067902efc881100802e800d801d218007c03f000001208000a304416c809201e9b800100806f4d003ac8808a05a09c00bc080743f0004c480480bbd4f70000048006095c9250000108006080c9cb00253480360842b050003b8801856ab380024080052f1b5180800608062d50004548006080164f04788880a2020b6c001002dd740036aacc280042da478c000c86633400546014c4001408001f30360348006080501d007120804808b25000c408389a1000048805008012bf01994880d608016a9026e5c808a0800dd500eda8833e08002cf08004090062d5039a0803ed700157880b6080d43300569c803a3ebd8800084049a800181cddf8006c03b500001635f07c003c75102c0054080d4050002048018,
  0x8015370429c080680a577fb000010801c067188008a08004d5053c1c803eb342c8001e02b0340036080015d00e50081a80801b550de8d080fc0809b1700868880180810cd5000cd88026b816e4007e08df8910000408070852d20054808004d50362b080d211a824004c04a304000c08262bb0002948014081a10100062c801c057024000201b508002a169534002e08002c506a63880020808dd9009a9c806c0816ba90009bc80f4090414003e0804261032948803c080102100193080540ad91d5000008802a01adc40120b17e6400cc0804f6701d1f4803408034af004dc4805402aec4001a0813265003398801c256860006e0823a1d0002cc80101dbdc4001e0808981000b288194112f00002a08548f900002c8186080819b0030a08058080421f024570802a788f1c0122472678008808000e9199998803e080036d027bfc80be0b7db0001a20c35c0022,
  0x483e4c007a01be48001208001372a88ac8036080321700ba98802e0800295080044f00a7954482032e48000624c944017405356c000a080042502286080607e9420002a39ce340036084ff3100006080083bd9500012080061101f34c8012cf1858000c080010f08002ab06d51100180762800082080187f0658d481260b9490002c653d68016e114e0c00de1322c0002a08061c70002a4801001cc44002a08b8a8006c0801da7002a60801801d430001208005db6ad7cc800208025b106e0a881e60800af300919480dc845f6400a20800bcb08e080837aa0d32c014a080871f001c4880120c7fca1000004802221fbd000320df01c003c64c46c002e1e6d98002a03f0840036080970d003168810808038dd000f1880b60aec2c0064030a5c000e08019cf0013b8802e080c2bd0048e4803008003df045294800e0800335010ee08010,
  0x8005adca2300801217b82400060802f29018390800c08000ef3e5b4880300aa44801260800b5700fe34803e08890630000d080e208a534006e01e41000e412c8a8004604643400188b55dc001e1b3ab0002ad28acc0042080097101e9d8808404a610008a080933b00954c80e6080026500ccb082c427ccb80036082f917000494802abe21880022dcb1d4009c15909c000608111b3000960800c0801931000e2880243c414000380258100454080010d080025100e0b900fc0815d49002010803808007db016e40802a080b2b700124c802e052a70004a33f2cc0034080000d3b38ec808c0802a2f000ddc809a085b8e90001988126c46284009c080062b300fcc80ae08031a900244880320806b05003a9c8006908b28005408001cf08002a101483100843e0848003c25f55000041a13480018080006d0ca2a88098080052f01de288006094821d0000148028,
  0x8002e70800397024b0900a00800c25001c988062080ca5b00046c80b402db5c01da080012501c268847e01f4c4020606c7a0005e08700f10000248086081a17d0004788034080062329c070802a6d10c400980f0c4c002808000350dcc8c80240800607cf87e4800c0800da3002dfc80426fb2c800180802e39076c688008323db8003a0802e1f065f34809002889c00481a04e4005608000c1048f08801857ccf8016e08121a5003584800c0803c5b0038bc801e04b4b8002804513800303161b8006e080065b008944828204491803a8107f78006603ec9c005808039830327fc803e08014b1039170804608009f50bfe8c804a038e7000580a5720002a080cf070001148030080ba070019bc804e080032900af50804896d1400012080080f00dc8c805c01a15c01900a838c500000c801e0ac398000208318410003048004080074b10d9048024080c905001404805a,
  0x8002690076748030046014001804ccbc0026080055792a290801c0800115080028d0522d9001e0291e4000e080015b01d7a0800408287a7000858800201d2cc002a186d4000303b9a20001608029bf00f8c4802a08043f100792080c808192b30005908010081982b0000f08002081098b000284805a1280c80094055b90029c080108502a53880e8080061760e118840809502801e8a0e2680016574164002a03217800260245d4001e08003130053e0804208001196de97c801e0998643000020801808000e9369b50801e8a1dfc002a0351a0006446dc88002408277cd0000f08018080026900a0e080120800287008e2c80ba0801b5909d0c88146617c0c00540d7354000a0800f4d104340803602ce8c009204409000340812c6b000348803e0e7f140070dd1b7c0018080d6430003e48024080025708004c100f0fd000e1cf628004008005290072788008,
  0x8143230036c080248af5b800aab1d72403426d59a0037008003df0eba40823c08002e308008710068d9000408f1c0004e08002a50596f4801e405a080042080b0cb003e4c804808001194c278c800c080c34f000204801e08000e5710a0080260813f070000dc801837499c00eac34bd0001808b287300008080120815203000104800428ad3c001808004e102039480422e3f200030080f971000240807a153154001e0800fb315e950801c0808be10121f8814659aa7c00600808951000464800a1ae4b80012083db1300006c8032729170001608003d71bd6748060b8662c005a080110b0069f080140801d87011738800c08016c300e3f0805a05395c002e08007c3034200804a099adc056a0800e6b0036e8835408011ef09eb10805408001b7248ff8801c032310007e0808ecf00adc4802a08005ab031740800c0824cd70001988066080be6f0032348042438d98001209c2040054,
  0x80a07900521c8022bd9d3800620801ab900244c801e08006a1087808801c11bd4000204f8b8000c010760000dc02e0c800ba0802911001f2c80540800c7721c3248038080eaad000c94801208003f10bd7d880461cc824000221a4f80066081565b00178c801c0b25840068080006d12d22c800a080755f00f66080540807159004548800e10126c004808020e7000e54810803eedc029408000b3d7a3a4847a081f4cb0003a0805a3b041c001e081aaf1000530807c08025e10016c8801e080047f0033b480180800577230544802008014450d7464800a4731a800421ed32c0002080013d0116b080305e6910003c0800d8d06d49880a00804e05002e6880722a38f4003804216c001e74fab8003c085684300005080043199c8003001d0280030c70308000c16f290002a03417c00060805beb0004b0803c08007ed010e78805a52173c0012,
  0x640a800422c2c6c0072080ef6300095080162f75c4005408007cf1f33ec80303b92d40006378b70001e080096b046fec80a208052c90022b0801408074b1000398812a080095900507c821c080154107fdc4809299d9d800123a50dc0120881b0c0034080817f0044dc808c04738c001c1000067c1b8948032080003b0be2f8840e08015cd04f84c801608024d900cb70805a0808cc500c3b4800c08011d1009c3c80320814ffb0001a08058080091d12ea30802014c1100082241dc40024031c74001804aff401400f5234002e080018d0316f88050080ddc50015c8807e080b33f0003ec800608b5b00202080253d003d5c82340c2ab4000e520d18001e0806faf00025c800a1cb798004408127a9000af0800a10782c000808006fb09118480242673f4004c02798406060800925008a00803e080076d0151648010100004930ee2c800e080018d08004070151190006,
  0x820429000294803e0832fcb0006808174081c19b000868812a0804453001344805c080478700079c80240802f7504a254809408002f524ea0c83f2080014b470c68802e08002b301473c801a814318011a0625b4000a0800515016ce08066082a04002c080166f020fcc800c081489900058c802a0801855016550800a1e78840012080431f001e78804e0800653077eec80020eaad8000408011a12ae7f0806cc957d800663909fc00082e612401240801d4b0031d4804e0806db700ca9880486ce8f8001208006491779b4800803302c000c086a8af00011c803c03f59c004e085cfa5000118803608006d900a4cc807e080016101f40080a8c4043000460800c9d001b8480aa8263f0007e057d94005803066c006e1bacb8018608000e5080013901bf0501e60e339002140808357001ba88072080cf8900168c801208013f3027fc0801e3bec7400260801727005438801e2ff9cc0012,
  0x25c1c01360800c25010f80846808005e719d070836608004bd2801f48012095940001a91f60c0022091eed9000048802c0814801001070800c08002b3025bc8800608009eb009efc80125f13f8000cbb6f7000541d0458000a34d994000e0806d99000f88806408003a9003e108074514ec8002e080ce1500477c802a118248000608017b300c18c80320a2ff8100000880240800f7f001ba0807e56f2ac000a0801421006f9080680803ebd00074081d4d04ee8032208072f5000b1c801a0801597001ea084a88c5a70000261c6e400360801475000ce080c4255b280024080009d169d1080120322ec00180416ac00120244c8000c3db180009213b5e400640277bc001a03cee00006080040f0098bc80160800bfb04b3a88060080293f0089b8804a080051b2fafc48066080138707b8f880180c6a88000a3b2a64017626352800ee,
  0x8017cb0023f88124080097703e10080320800ae7014cec803a01bb58000c080044302fc7080060800fbb00201c801208052c300fea0803e0802363004204805a080247f00221080cc08164170005a8805e080146f0013a4800c080010d080081500dd7d002c08006a300333480460a152000a40803847013f788016076b9c008c08061ff00599c81bc53a08c001008009e300e484800c3afc5c00240811d0d00054c802a08064850063d880184c58b800363fbe14025a08cfc800ae08247670000bc8144531b5c015003667c0298080013d04463480140b7f7c006a0815faf0009488032ce3ee4002e33a7e800124ba19401140c26ac0056bb9310003408001fd08a828802a08002f500e214801408101bd00534480300800347013bbc803a083748002608287c500052c80342d1d4c0008815f84001e03a1c8002808000c508002a502ee19003e1673e4002808ca09100003c8188,
  0x5ac44001d8bc39d000ba535bfc001e083978500066084640800223080024100f219002a0e10ec003088e8b4006a080074b005f10803c082c2d50000a8800c0803ae102a300803c0805e49000e888078083dce700016880a45e8b90002e085632d00003c80720868405000090809c08003f10086888014080077300b81080c008023bf001a30803c080b8b7009a7880120801ef70143d4803c363ecc002808094630071ac813808001df1d9fdc804830c15c00680836677000394809c22d7ac00060800751007aa881060803f4100579c846a06d13800240800da30089b0803408001990adb38801408001751fd6008004080040f046278802408003131455f0804487105800040cb6a0008a5413d4000e0801c7301957080460800ed500150c800808001190ac844804608007d300b4a8801a10fd3c000a095b80007a099925300001480120f9b3803c00800397125e78818c082ba8f0001f0819601a4b4012e,
  0x29b0c00c620e5e0007008041ab001f80802a080de1900039c80300315540012080007f01df88800e02ebdc004210000133cfa2880780875dc7000118801c0335a0001e0811b55001aac801e52f72801ec08007c30b71b080080800101025d80800a186da400569f4e4003be03fa14008c22fc24003052d12c000408023a70014ac800e1554380028080206504fae8801e073cec002c0a3e2c0016080035b04d178804e0a5b55900000c8042082b6f300049880420825a630001d48074082414b00008c843c080d2b3000f848044087faa700014c8084080292100902c80580801433040ddc804808009c70023f4800872749c00588999dc005415fef4001202e1e80002047b7c00042af4bc00240800a9700c27c800e9222f8003696facc003496993c010a59e160003008005ab0ee8808070020ee0001408091f3005348821c,
  0xa1ac0300001080400801613068c10806808002dd0645e08016043a7c008a080628d00c5a080080801505043b708028100003b080004312e58100620804ee9000404803608007790c3290802ab1719c0198080029300f28c809c0da5cc00840dc064000c53671c006a72ebe0000e0802c81003d0c810637996801a003e73803e8080266f0007088008062a28006606b15c001e0807ce5014d70805e0a20b4004a0804801000400800a533994002a15ef2800a208cd67500006c804208ec1c700003080020404fc007608002e3029be0807442f6c800a0077fe8008a0840165000354802456d75c0002080058f00b01880760800779144dec80ec081a4a70008bc801e0836847000388805e0807057000264808c0825a9b000934805440a47401e603a690004c5d421801d4080136710d7f0825a14373400040801349000c248050176dd400c008084ef0081c48084,
  0x80b4b500033c80300806ff100030c801e08002f57aacd8802a0802ac50138b4807405e05400100800c0777252480420d4328000c0802afb004980800c45826800140801fa50007c0801c038358008408029750add0080ae03c81c02eaa01570013213c96400160805cc3003e408128b4581001320800655002e94819e080022d024250800a821b5c00020800e3b183508803a0af89c00060346f8002402463000440800bcb04b428811a273a1c0046080017b169428801802b21800383d41b800340800b895659e0805c0e006800280813381000318801a85802c0012058dc00078080060d006890804208052a502a52c801c08c10c035a08002b3064e60817008001cf0800641007b8102141bdde801980e1fa80054940c800042080028300d3ec804a520898000608007eb00e41c801e0804ea100a3a0802a0800bcf111f348076082b3030001208038,
  0x10323400660821bd50003c8829808008330d73b881a4947c1000020800301018a4c803c0398b4000c0804ce1000404802805930400660800c915be60083747241f80106ce90dc000e09016ad000010801e080055d00707c80240a792c003a08071510076c8800624c75c002408019a91ca3f4805008054e9000e9c805808002953c870c804893c63c0002103640003494438800ea4f50fc00a2080048b15edc080aa0613b4002a08025cf0218d8807e08148a3001f6c80840a0fe01000014802a10000119758c080160282fc00180801aad002154809c5de5a4006e02a410003c6c2f6801fe0855f310000ac81e017cf84030c08e8ec004e0801e010fe1b880161e1ca4004208034f1009b288032074324000c057c04002e0803871001da080360809053000c0c800c08001f30aae14802c36c674003408031ff057774807a04f228000a,
  0x1037f8001c05d93000fe0486dc03820801cc905ba1081b621a50c000e6246b8004008004431001888060966af8002608016db08c7f480966c32f000480338e000229ccaa4008c76f2ec008e70cf3800209edef8006c047950002807bfc00026080273500103c800aa3f260007a2498d4002203058800560800ad9001f7c806c0803901000acc8040080042501029c8024080151f0a6b3c808413fe8400a408008bd067c1c8288080c9bf000db4811407a254010002d2ac00a41c62ac00b40800edb00ef148010a31b5c00147ea24c026808c25d900003c823046ba0400120e0c98001021e4a80036080dd89000b94800c13976400120b9340001e08020630009e4811c04b14c00160804e19030c60804201f7ac000e023a80002e0800455b20e6c805056d7040048,
  0x44bca000109915000044080035908004eb005639002a088899700003482b80800a6707a29c8342605510006c080050923d3e8801c04fce000022287b4001c0a1784001433962c009aba3cd800060810999002b5c806c080201d009c6c800e08002650abf088010082ef430000a8800e080a39f003a4c802e76dcd000240800107010188804e5dfccc005a080284906e8c8807e0801607002b74800c080022d00981c80020815ad9000340800c027008001208073bd000bec806008b235b00004c80167ac9e8020008007c92468488124080571f005d9080921dd8b4003008031b10493fc80f408013df0121d4808c5fddfc004e01f8b0002a194e040016093654d0000308030b668b0001e096cfc0030080050900666c800e080388f002f4880ae58e824008205323800725452bc00c608152a5003318805007122800480e9758001c081d4b9000960805c,
  0x87967500010080ba0801a030215fc805e0360300144060ca8028a0806f61006ca4801633e988000c02079000080b0fe0006c6970180070cf217801ce084ac570001ec801407603c002801cadc0002164830003c223fe8002e0836d330000b4811005bdcc007e08169a5002fe0816c01ec48000803eb48002a059464001608017e10033d8809208000430a38f480e80800ad900708c815cae38dc017a2ba328004810c098001408004b1004060803404795800502dbf08003c0d7b60000c08000f1219f98804c080239500e790804431f02802d436cc000210080cad9001fe0805a9c2214004a08129470002188022098948700000c8014467d340006082cc57000160803c02dec8000a0810567000774808076c324001e0800943003c98800c08027af00094080060800805001cac80162131680074,
  0x1a2c3804440806a67001bc080fe08b4763000034802208007b5002e80805c08ac865000058805408002a10d9be080280907483000030800e067aa400340819aef00075c805401d1e4000e83ddd8001c0827265000c308198023ee0035408020ab019cf8800e08558f5000034801e080b1b90074608004080028d232218801e55b2dc002013a90c00480303ec001e08009a9568630800a07161c0128080121d4167ec8064035c040048080007f027ccc803c08000bf3e3d84800e4434800078c134b000c4542568033c085215f0000308002501ff400340805213003b6480f05a94bc0008081003300017c801208cd7db000070804c0a00f800065781cc000e88dad0006a087182d00012c81103ac574005808014450259a480500de404003c080010d11105c803a3f3f6000142394b800224429a40032081dfe10009708150080042508549080d8,
  0x8015c5045790800408095810019988038080017f021f98801c056ca0002a364674005a0831e29000168800c15558000423fb6c4001e0800fe900c840804a49a0a40576080139d01d9c083cc08123dd0002188024080061f48fb6080060c653af0000048006080009d0255f8801208002ab016754803608006f13c58a8801e3a471c004c08004270a722c8002080040700d660801ca8c048001e138dec006608003b30058208012082d00100090c80069e23500080089726d0000b0800a0801ba7004e6c801e08007c301e72080a8020a300012080013900d4648024309834001208001eb412a40800613ffa4000608011d1006738800879883800120800089024f2c80220841fcf0002108060080010119ff50802a5d7e3c004e0803fe9000f0080300800d1f01c9e0806008023f90112208042296094002c08023ad001d6c80ba0800047086510803a0801391003984803e0818bf300032080520838f2300018c805a,
  0x8002dd06e1a8800c20d69000020815061000584804e0802fcf0540108048075ec0004606ee140048b8e84c003c0800dbd0047c4803008001cd27321c80aa0669c80546220c64026e2bc1700006080035b1c7ba4803c279bc400089ed55c002208005bf005d788012081110b00030c80320807ba9000370801608007e100249c8012080b5690001e080122852c4000c03dbe400260800e5d134ff880ca080017f1725b4804a3b78f0005e0319a400360287880092080cd3d000ac48016080023b080042701aa190044102370001e85ed9c00a27393d00004627eb800b484dec00050080002f080004306472105c4080bdbb00282880b80953535000018801808039a1034de8807a081e83b00035c80be0804577000708801e02df3c000808016eb077ad4801e05f680000a805af4004a0804e6700086880424121a400ac0bc19c00d2080830b0027d88104,
  0x1d9d400462030a5402e608183cd0015f0808a0806b950002dc80500c6fc4000605a3100024080093542e3d8801c246a50005c0800119119e8880041733d000020412940082731a1800d20467940072204660001819fa700018036e400056299b84001e0801b4f0086f8802a08000b501807480ee72e4780002054b140016080299b000e288012080121d0115448012081f1830010b08014080027708003c70163d9043ebbff9c0420035444006c080279b01a5e480d88736d4006a08042b50428108030080ecf3003e10801a080035b03f964801e080152b012b20806408000d303f9d8802c080015d24c800800a0800c2f0036fc8090078c0c0008026584001208009490134a880520803cd1000924801e081dc1b0003488020081073f001a38801c080026507404080480800dff5849d08024a8ac98000c08001b104f0b0803c0525a8009808008710024888010,
  0xb0ed900198080021d011b40822ea4fa4c001633913800241dfa90007808000c706a500801a19ad640060c622e4001208014330027988082dd724c000c08068390013ec801e2b7550000c098fb80032031a84006a3b45400002081b41900051480228d34f800720800239011694803e0800c25005de88016080037307701c8042a175b8003e023d5c00182c8e9400220801bd704b88881c808035800e40422a0045208009e300700c825c01ca9400027250c0006a080095f0084e48030c8d09c0060b5611c001a08009f500cb9880540647b0006a080273500378c8020081ad5f00047c80060807fb50001f080ae080614b00661480e208000c50cdd10802a08002930232bc801416001c00161000035089ef880800808d79003f98808e08033c1013c8c802604d6200030025dc0000a0408fc000e080154901c6d080a8,
  0x4af340026080078b0ab2508012060cd400d21abcd800180800779070268800a08000e302ea4c80a42e83a4001809eb6c003a0845b110000788002081c94012a080088331b000805071dd600018556d30006408163c700010882300b6ca7500000880f60825efb000064821a08001cf217f688324083e4e900012080920939ec0010080451300239480b4367ac4001a05c6c0002202cae4009608020e305a15080360803e2904c44c807411f344006a08003d144ffe88020080387101e778801c08000e908e710803c08023f301fd8880180275b8002c080d5ef003d708042080e22b006724803a0a73b8002008039eb0011188018080150500aef8801805748800120594ac00520800c73016b9081380801ad715bbe0809c26fd18005a0800859073dac8020550d7400122adcd0005a2504a4003c1e82b4006c08001af0312ac80404a29ec030e,
  0x82598d0000b88034080022324c150803c090fa800860801e13002f74801e080021d0f0df0801e080074f0038b480044b47dc00840829f1100006c804e96bcb8000c9b2b30000e04765c006a080033708c4c080380807be900bf9080223f11c4000e0809b17001c908048080033503a6608082a08534021c0801bc5010dc4837e0808e690017b8800e06253c003607df20006451a548001a080157f091994805a0800d81001250802808021f1016aa0809204fd5c01689f0964007608001a508001f7035dc1001207c52401bc08015250c771c801a08544b70001908012081209b000364800601a740001208007cd1669ac800a0ec3b8000605cf34001e08070f9012b40801e703134001e08179e3001188800e23699c02c42de434018abf163000ea08001c906ede48432080b303000828806cd8d380004a0e092c0004080577d0004bc801e08002230255188006,
  0x816b7d000140800a080038fafbc0c800e022d90005a02680c0028091fa400141eab5c011411191c00f001d4ac00528a6ac8001208000c711b584804e068b08008c6d0a2001180801efd0a3050865a296e7400060800f0d1fbb7080a808012b90eb5608002062f0c000a0800d1f004128802c08008f5001cf0800a082b24005008004fd02acd4803c2ddf7c001204a5a000341d6148006e0833b4007c1c746c001e02fb08003e080164f002684805a080065b016af8804eb56cb4000ab6b0f8000208120a9000c1c800a0828c430002d08014086a2a100002880c01dfc98004208019b1000bbc809608035c3003118803460a1d003680800511007de0801c0823dcd00052885d208000e305990c801c08040f900abb48014be929400180739340010080012501248c8036080058f033a38803888023800460800a13331df4804a,
  0x872e80270d0150800b001d558000408000470800059049831001e3b522400320801ee3000ad0803c0802e7f07b0c8800c08010a50d5800800a0802c090132b480083d0c94000691e91000340802f75049818802001fc58004608052c90002c4802093b7a4001203d348001c15ea0000026204a4005a05b858002808020770169f881ce438864000608000170800053338f1100081478c000048b0f980044080b821000550817e1de44c008c0800f4d0037fc80e408008531f7c14803491c194020408036050019ec83ec01e5a4003a080f6970027d8802cbc7940005a134f14005a08008bd69d0b8804c01af40000e0830d5100004c8018cab434005e0a51f800a2086034005a0801c4f003240828e1c0374006e1af228001008010252b9f98800e080cec001608000a742e82080124d0ba4001a080074b024fe88024,
  0x7d95300028059e800018092b13b000030807808070cf002fa08032046b7400c4080c3d30063fc804a0b57e00088080055702f3d0804808066b9015540804823c37000ce038a340022080152b064170800cc2d94800120811e3d0007a4803c0800985006dd4801208002e300ceb8804a0800fd128f9948022080074f1cfda0802a08008c31d667c81ac02df5c06180478dc00d83d565c000449e1a4005c0800409445a5c803c4e1a74001e1bac6000300a3040004608000e901592480d80800ed10031d480380802f450018ec809a08000612d4320803066c7800030083a9b10001e080082231b000166ae8ac001e080112d01e5288008080022304caf88082504c9c00d2598650001808002092c70c0808408001f704f158813a081e4f9000164802801a94c0006080ad05000af88056109fdc00c60800ef95ee3d08022080098911bcbc80200807d8d00205c845a,
  0x8001a30b01c0801e49ea8c001a0800de70064d0802e0800a6104593c803c0f8c4c0026080013d080019901465100960806ff50190e4801608016cf0c7e788096086403900011480320800841005278809601eddc003c2b70ec002e2a091800a80800755256e7880244bb6100038080b11f001540805a080118308f0fc81120800b2921a2d881405bccd8065808016f7002bc8803c227940000e0c5cfc000c081fd4b00007c80280a00e8500000c80080822555000074808a08000b3019208806c1d564000b808002ef0057f080120645b4006c01bb4c007a08025ab002120801e7c6b040004080d91b001b0c801880a54c004a0801ead003308800a1cc5e4004e08002f51600f880620804043016b8c80186c45d401660800cb30407b8801208005d100ca74808c080015100f74c80060561a000060800b5100305c8436089a45d00001881880eab7800c61cf47400180805c1d0036348006,
  0x28b798006c41ade00002068d44007c081836d0020dc801e0b4c18022e9ca59c01500801d23047124805c1833640004270f6c0012083f2710005e88038734bb80042083823d0001c480245fa154000a08014e3105e28805a834b04000e080101f555da88042080031d0a157c8130048ce403cec69e3800be0803b8900dadc802a0807bc70072d8800e4c6edc00120806fbb001198801601cddc0062c1feb8001ca94610002c08c214d00003880a00800d3f0051488042081833d0005dc8086080193309a4f880e41cb280011a08007550035cc80ba1ee1c800b4081b2d5000410800a080003b3249fc80260800be93041908034185628002a08012d100294c8026472c2800ee364e0c006e0801dd710679080702cbb90046246089c000c08001990ea234803804a45c00120a6d0000880801da7070f50817a080177b146dfc801e,
  0x80130d00361880120801ecb002124806e03ad38003c030760016608020a106cf0c80ae341a78008a01b0cc00028c79200060080c137000460803008000590743008024086b60f00003880a808502970000388084868160004c080166f000bb8801e05bfa40374080051701383481780800407be51a481ec0242c4000c08000f121b7fc801e08001f308002e3047d49001a080260f00238c8036037b2800040832c51000060800c08000c702f5f8801e580f5c0044818fa400ba0800c9d2031b0804008001c900fbd0805c0805f57007a08803c080041b019820807008003591200008206028424003c082528b00008c802a030938000a03d5240012080d4890013b0803c04daa8003e0802135000b8c807808618df0000948042080003b03cf688034080006708dae08080b7572000a008477a90001208266977d8c0034027bc40006080fe03002ee080260811c3f001bac80366d56580058,
  0x262f8001e4d2c8c002a08a56a70000188060026598008a082347f000c9c80d208009350153c080360800b2307d694803c46bc3c001405a97c00420802077000c50808e063ccc00020500b00042b3483c004681708003f80b2010002e08000530415148018392e14009c0800ce31c2ce4801e040650002a27e58c0026082fdf10009b08016080008b01dd248032090d557000020801e080290300a18c80602230c40040080024100a164806e1345d8000a080262701578c801408039af0074248166027600017c080022d1b2d08806408005d541d840804e316efc005c08006b90044fc80360801d630c47808580077e8000d2081a0e100084c80561f9d50003c081a96b000c6880169068ac00840802897007b24802a0844eaf0005108006080027712a94480020a1ba0001e080463300430c803c0816699001fb4800608009054e4220804c0623580078,
  0x3b6978036052e098000a17d51c002a780ff0001211e50c002a940908006c08000e9108840802ad3f824006e798290005a0dc2940034097dda300000c808c0893b4500005c801cbd80940050082d3410001048136080033d00a57880020800f0b004cfc800a06b28000241a51e8007e15d2e4026c01e46c008a08038c90010d0801201ef14001208e0e8005e083bc6900008480420823f93000318801e0806c91005e2c80540801fb502e494802a080009703a7d080420800133070404808c08009eb001e64828e420038004e08013df0052cc80c60fd25003361037d4005801d844002a0800d855886c08024080052702344880482f23f8000c580d70001427dfd8001c6bc3d0006e083189b00008c80b202d51000e608006a300c05c80e802eeb4002c08001cf06659c8010080071f00b61c80140800f53089cec8016,
  0x8004cf0089f48110080011b08002b309a6b5001c0800455020154800c080157d0628a480121bb6a000061c92b400120257d0004401b4b8001c084ed00032081c41d000bfc801608012d103d860810e0801247176e5c80020800df338020080de0800a310016fc80060801db7009088801c09780000fc76a3b80066080269f0343bc803008003350085d4808608013f905b070812cbdfce803760801b2f0057e4808c086d8e50000dc801e067958002202f9ac0006067ae8002038c588000a08020b900a77c812027d56c003039747c014a0800943003060818008002f900c42080380e4370002408146a5003128804604032c0032021f58007208000711ac9b4804c3d0dac00185825f4001808006f100240c81b808004ff2d53248024080456102bbdc804887260c005408151b5000134803c0800fef027314809a0800ce5335dc08072080080f00defc801408043af012b8c82be,
  0x3c7c4400240800cf73c83c4811c040a0c00100800c5b0014f4803812e7dc001208012710297e0814208004e1007ac480240cb82c00321efeb0006468f62800440800259297920807208003b900484c80460802c7701593085d0c62370036e080008b0394e48006024f28007c204c30000e24b944000a080051b07a640804808610b50000308060080028d10ca70804804bae0005c01b7b8002203a884002c0808153000644800c02016400240812dd500017c80127e3758001001b2b8004eb0fd3c002004a06c00060811ea300028080666a17d4003a01fa4000e00800a6705d080801008001df044160808a5e7ebc002008f415d000014821608001671a43a082cab074f4046e046750001c08004c1021c7880140d74b0001e08000d301bf1c80360801f9d003428800a050acc005a080010700efa0801208028d90b8f2c8024,
  0x8613310001208008080041902b7f08028040380001808004810185d0802c0800985001b28806608005fb0ba07c801608000b5153f00803c080eb5b0019f88024080a001000840800608000ad0800287021835001e0802a250007c880060800af1004434803c080669b0005dc80a8080804b00854483a4080121d020c9c8234080a0d90037e4819808020ef00442c8178080a83700024c800608009e3005cb8806e9f18a4000a087233d0000a88018460548002008000e5013c188064080004308001f70b9fa1003c084ecf700007880980a04480024466150000408008e9003378802408008ef2cdae08014080157d0830d88052080ebd5001f2c809e01bea800641dc55000060805723003cfc803208001fd0bb0a08210080015114a080801c08036e30106f8802a080136710a76c804808027550023ac81d008000df08002570726f5033a08061cd0064b0820c05910800100803c1f0019988014080017b08003a100afd1007609549c003203382000060820a2900007480240804cf300163c801c,
  0x8010c9001424804e049358000c0807f1301297080280806c59004680804a29b67c0004080b1bf0002048084080526d0005c48090080f503001584807a0808a7900df48822e57bb640306406a20012c1d8028002404acc00310ba9420005a1d7ce4002a510e88003208cb6c00060800a8b0232a88034096840004e08001d30d14848030086f65b00008480423df8c00054020a18004a8bb5ec00120800f4700226080400802a6d03ff60803808091f10016d0801e08007bb00213480963b0308003a10c89c00a20800ef931d67081b227215c03d8b965c4030609a19000160fed9c0014081072900185c802e888600001808016d3009210801208001757399a480780800f29002fc4819808450f50000b48018080055d012c248038080103f01d2048018265a9c001204ad28000a0803afd001434807e08039af000588803e08cf8c0016,
  0x8002ef080062b00b329001e1f2294000208054610191188028072b28000e024254002408014e300aab4850a0801aad0013608040159ba0000808001bb00a5d0803408009eb006b8880300ab8b80038036c2800640858547000210804208007bb00a9a480060803d2d00d980803c080003b080020903ed790054605ee000180800287057270800cb62f38013e0805dd300e4b480c00804c5701101c80300808351000624824e08d2a4500002080066e78e4000a080013903420080083d255000580801a2d0198c08014086b7800160f61ec000808051a3007ae4801c0a7cac002c1848c4000a32adc8002a39036c0008080606b02257c813258ea10008e08017e9005154842208001fd06edb080d808009fd003ce0800a080009704c59c80aa080026500d948805e065bec00720f2c58009c0602a0001a080092b009e4480120823a890005d88048080a039000278804ca19fa0000e,
  0x80f5630005c08022080b269003ec4807a032608001c08008a55a4f508050080119b005e70802a9f929c005e080035b1d57a0801e08000d3080010f023365001e24e238002008000fbdc4c68802207e60c000e0800241006ef882320801139012c3c806e08078070002a88162080084100787c800a2b05f000080810489000520806c081afe9001e28801c0840f43000210800208032ad00fdac802808537c700003c804e08007132bc3e0800e0800e1d0016f4806a068fd00018080004708000531a64c1001e080092507853480260807ebb00ce18802230cad401e80800611034f04806a0be1d0012e6cfc640118060b940026048d48007c2be900005ca97fc803f00a3298008a0ddfa40018081780d001394803a3a4f70003c09c22800120802cdb07a9f4801801bec400bc0807669002d5c802808096e500e5d4801ecb21a0000608001fd01b444800208765230000508078c4f5e0001c,
  0x100003db530d4802054c9dc000a20104802a81562d801800e67b800d0080b28b000378809608000530ad2bc800c080032b008274804407052c0094080056548de24801208002a100ce108020383dd0009a1548cc00182ac9cc00020801ae3001478803651349402a40804459006e6480720802c5700cdb080387fd000007c042af802e20811f0b0034d480020801273024bc0801e0ebf2400181bea7400903a0c0c001e026968000c08026d5001de08036037004002e6c96d8001a080003b0c34c4802a085033f0000b0804c10002c502f5c8805c0801cf902ef40801c080084100a7e880180a2df800c617db9400d4674b9c017adbbe10000a738e1c001e0800d8700ee208002080bce10001ac83bea6de2000f0d5d6800032047c5c00cc11912c007c0801b370e2344803e080201b0c4630802aa1e0ac007e,
  0x1bca200086a7da9400700b44ec01a60800a31004b888282080430f002fd48330024acc007c238a64000e08019fd02893080220b7edc00380b86d6d0000048042080156533e8d88004080147502bb30802c02714800164e7d64000608014bd3818a0803008002a508004c1007681000e042a3c024a08006d900a3b08144167ce800140e62a00010080e87900090080e00802ec1002d40800c79c26800220e1534000203f8e000b808008e10b48d083ba49dfdc007414d3c40046135b88001a16ef04007043b18c00aa01a06000b208001f30207248026154c70001e0800b89001d6c805ab082800004083c73900013880120803491001be48044bb25fc003608d85a7000020827608001510b17048012080058120daf08096027f74005e080009d08008bd01954900500800f17003bf8800a080051136ea2480120804d27000990800896fc80003a,
  0xcee94042c54649c016ca0566c000801cc84001008003f104df04802a0800fb503f1b080320a2193900001480a002cb8c0032080f0e90002f880280839a6f0005288014080753d0045b080182f8a2000820806faf000b4c804e080397d00060080140809f9100b728803a08008710a6c5c80e6053c7801560807c670002ec803c667bac001c029bbc002a08102590005e8806208007b5016634800a0800595008f70801809ca20004208009d90d479c80361402b0003c080305b00dd88802c08004e10a2fa08016080006507182c803c0813d2d000fb4812608028610434d0809c08077350062e8811c469340023a0808a7700208c80d8291904002808016f9001fa48030179124001808005e7021bdc808a08002950e4e58801e0218f4003008055e70081cc80180804ad500063c807e03e2e0007e0807fed01428c8014081f9d300010c80180800ceb567544803c50d93400220253b00138,
  0x800101416188802408009ef010c30846e08c00e500001c80f437227c00260802e6f0157c08028080003b08000618b6d71003059007000b44df178001408015250bab0080040b01480050085f3b30001e8808208003df119a24817c13357400120803e77061cd8801c0800035107a0080780d851001ec083a879000528817408001910092d080020800a81206bac808a080004913d34880780800fd30108b8803a0f8bec0086970a78007e2cc1940004080061100c12c80080804b25002f0c802e22d178030c080029300abc080140a0a080010085b1800320d2de4005a08ce0710000208210080155f043ac0802808000c1078570802a080023b1f7484800e08007bb0adb00801e0808041002a748010080358d006084800808004813c42ac801c0800955020f1c80d20d3518002c0800d1308d26080060803109001f7c8016280c98002a0800e9b0017f4808c080d73f000914800a08095350029e880780801d35030a6880da,
  0x1a5c800ae080102b019644823608718b50000808018935a50002e080023903647480324384d0001608031ed0035ac800cc72a44003e100005903adb0c064bb921800061e0ec40012080a0e500130880ecd5dd00002e4c9f1400360801dc513d1788056030d04000c0815df700040c814202c610003c08aed370000188056080dea700017c83ae3e353000d2080035b93000480a80817983000e24833602303000826d371c00f0080008b0a272c8002080038bb41c5880180801fff001c788004020130001e0800905017f1c808a27876000622314ac005208000590aa118800c08000610800337177a2100320bdcec0034021dbc001a060fe00004080016108001bb02e369003c0c186000069e0034003202017000700b5f500096080eaad001adc80480800bb7700e3c802c08037f10009d48028080137b007d7c8002080188f0097188028065dd80080,
  0x223d0004842ce600132080431f000814802a080d6af001dd8800a8830ec006e0fa3e8001c2176800036080006b0689f4801203b790006e0811b0d00015482a61ada2800880801a89004a2881f4c4285001fca8868800480878bfb000108804a080467b0003c48082080f30b003d5080f00889cb900003080680805cdd003a008028081bd01000330803c031d880008080008b069c088004080011b0124e080082ad250002e0804ea1018ce480722ae190001a0802fdd00dd6c802a0801837007148804014fe68010a0e6c4401a4080062300b98c80cc02f3ec00460805713001a5881a008019ab0ad90883cc08004cd1cc21080820843e8500009c80140800449006e54801676939800141a6650007c080dae90001f880c80800e590032688070080ed2f001428801e080dcb500021c80500e338c003c083986500062c80280802bf901b774800c27693c002408010a5002e5c801e,
  0x802be700341480060869d3f0000f0808c080035b00a7f881022ccc3c00100801537000d4480c6080025111b8a880c6629bd4004a0800f430015f8800688025c0016085491d00003080060800641018b7c804808011ab2ec05c800cd1159400321b5858004608016930242f48014346a240028080028726cb748008c8332c004008001e71b52bc80d209414003f004392001200800035a64fa081fe08001eb06b814803219604000ae06bcb40004cd982400600458ac000e0800209051280803c04f6d8000611818c0072080122b0010588054080bd4f0095f0802408005b326d148800608007b52751ec803a08030df0271688042024e7c0054154a9400260805989001e50802a0bfd0bb000004804c0ac11c001a6b9f30002e30924c0390080007f06a884802406195c00560279e000580cd170005c03e2b8001802f848000c,
  0x8075a100af20801e13d9c4007204f680009204822c0024b98bec0064927a5c0020080da230027dc803c1606b4000a0804b4903738080240801bd9000888801e830cdc00a4060fbc0010242ab400aa02b040002a0800125057ddc800c0801ad7141104808403b65400ea0800251008a58803408002cf63a83080e0080189d005e3080280448800018080128f0140108098080123706a3608034080623b0055f880bc080010f0800599014141005273dc940032d83658004e094174015409202d100003c809e08000e3047c3880062e68bc00220246d8006803591800240334d005460809e33000ac480be0800329028638805c08010910014f08004648108002615ff14000a11b008008c0801a2d000bb0805208000c181b5ec803c0579840036d36728001e0804a6b00060c80f608001c128da60806008020ed008160802a0826b9d0001bc8048,
  0x801c130774e8807619cf5c007a0803e5701f3d880527559dc00b4092523d00002480020a0418003a085660f00024c80380805d47000b0c803413e00c0084080281f000cfc806c080d685003444802c08009230078348088082ed0300030c80a2028a1000ce080692f00eec480369e4718001e0865ef30000c4800c08181030002ec8028081ffab00011480060217c8007a08179ed0011fc803c0caa94700000487240697bc00300806989000e948002080b5e7000280809a080582700531c800e04ad500040080040f0073b080120805945001a7c801e3248d0007a5a6d540012080014b08007f7012689405a080080f006d9c805a5ac8f0000a0829ec001409d95400c008113510020ec802e08d1ad1000018800c15ebe0008c08017e900d868801ca5acb000420800959004194807808040db0054cc801408021e50fc2cc8060081e29b0002e480180800d81002b3c802e08000e500fac8816208011f500381c8582,
  0x674f8001208007b509b68480aebcb5f8040808003cb2db87881b606897401ae08009d923c8e08044080079f002288801c08014e70013e080380801b2f0033d080582ead00002608003a9005d5c800a0803f790005a080440a0963b000008800a088d6b3000054801e08073df01a238803c080008b080020907f7d1003c0273d800c0080b56f00bfb8803c02a120006c0800b47001a5880060806e81011d0c800e08003c73adf60807c080de9d00019880b02c5928008408000c7013880827608b42b100001480ee4e556800140810e49002470802abf136400160802fdd001e90814c0807e2f00068880ee08001af0098f4828a02c5b8001c4f0bf000660801253000e048060087894000c0800a7f6816cc809e4ecf10002a092e2eb000014800c087f6190000c4801c97fb6c0096080e76b000960801408009352af78880be0fa884001408013f9016c9c8066148fd80042080068500f0748048080d39300026c82ee,
  0x65f38010608009f7041ed4800629e5f0002009770790000108028172ce00092021f94004608238c30002108122c4b244002214fc88003207ab54003c080102100286c80342c6a54006c0804771000ef480120800905005988801415e3c0006408001f7049368800c08137050008a080146e1e380070080023906dea880c20d2a6c01c201cd3000160800137028a64803c080501b000474845e08013ed007af083900799f0001668da8c006c080010104d81480440810645000af4807206f6a00052208d04001808000bf08003fd035cad000205f9d80048052ad8000c6563e0001008000e5508d408068780650004602a3e4000e0800347009458800a080094d00600c801a1c6d000022080092314d39c8056ccf5f000101b25b00054080658f00130880360802ff9007e9c803c0805777022d04810a08006b97c8770808275fcb4010a,
  0x8003b90800443014851003611f0dc00920800d8d009aa0800601eadc0072020930001808016e115f500801807c2d00006102014002a4bf9b000900403900006080655300f08c800c06650c003008030ef00051480a20800dc70027e88012080002b23a5b4800a100003d9876f080260807b3500edc48004080010d08001a31552a500380800ed500181480060800e21008780804e521684002a08000e90231d080960804d810143cc80060806a2b0004888004147f90007e10935c009007d40c0006080eadf003a98801e08000e9840684805405e65c00aa1251d000281507e00044acc108003c01eda0003c3a4b180132a6d47c0282163b4000fa080040f00819c812208003290b2f4882e808125db001d68802e2a1ee40012481938002a080296f052fbc801218a440001403102800bebd16d4000602e8f0001a0814d0b002044802a,
  0x823cb90002f080d00800503217d70801e02be6c00666d78c8005c08004c70e9dd08010080199900a9b08014081479d001b08801c080013705dc90809c080051b00cac8801a081215d00015480040851b9f0001bc80b4050fc4000e04275802a008000a72a7b28807008003730ab28880560811c770019fc802a0804fb700237880160801979000d2c804e08007511f4eb08002041abc05a00800067312334801008190bb0001bc800c080012508001e7049c150048550e6c00080355ac0022080298300fcf0800e0209bc00243c0d6c005e043b90003e16aecc003a5102a0007e0b48c4000e094388006a08955cf00002480300800cc7001524803008018fd0033cc803e08015c501b7a8800a0800bfb0014c48174080819b0005c4810e0d85a0004201d844004a080319f03b0488018b122480040a08858017a0803103005064800e08088d3004558801e06ee84007c080025905439c84f2,
  0x824d75000b94804e08225c50001388014791aa0000a0465cc005a08321a70001988096080254f0658bc80b40800c25016e848026081acdd000848819e08004c11fd38481025ce078003402be900024080000d1c432880480801d4107381880500824cfb00060880100366d8001e4acf4c006005892c003838683c006608072ef0002c0811a131e3c000a2bb43800120802b6d0007d4800c0f7554002408009ad1d8e5480020226d0001e0fe22401060803577043ab8824c06003001b80800053037f60808e8bce24008c080332b0095a48042080125f150298800a0802051016f4480788f35a401e2075fe0015401c6980008080a91b0043a8804690edcc003c08029e304bc6c805a0801391003ed080500801003037cd0801e95d92c000c18a8ac003c0a2004006a08006650235b0803c0f217801dc2c17c000a803e7d000f0,
  0x800dd50061d080a2126304006a083b18b00010881384fbbb8008408006d309d98080264207fc000ca299f4004e1862800018080b81900a4f0800605f08c00284436940026919ac8002a0800cb30190dc80180816727000124805a086dadb0000b080ba0802d3b01c5ac85209cc4ec006c250cec003009cf6c000e1e0c8800460441840030a89f6c001208010b1180d98801e26928c00500804d6502fe0c801e08022390182c082223e061401bc081732d000f1c8006080063d002458801208054eb001bd480781426e4000a9d8d5000780803d3f00e5e0811626a37c056408024050170fc8012d49af80028dab51800240822711000270803c0349c80012080001d095904802a0800dc713b540802608645cb00025c80123214f000280dc500001e08043f1000b7c804808011450084fc80127415d0000812c200002e,
  0x80af330001d480b0080540d00ca94800a1ff950000e08263b90002ec801008001eb00a80c802c0801ba7105d0c802e3d4dc000180576300012093794d00000c80500847a4d0001c4807e6eb7b0001808a0013000020800c01af980022080202906bd24815e080abc100cf8882fa080470f0003348058217f44005408bb991000024804408020b900071c805a0800371045b00822e01df8c003608130cf0018c8802e08005c903467481640801a6b0019e480b4080856300061c81260801471004be0808e080078d011c4c800c03420c002a34f158001206d29c000c0801f5100921c804a084c4f3000098802e0803b45003ec4800608002c501de20801ea8aee4002a0800b994c2e70804802208003962c2bcc0032080006d0be7b0805a068e3c001618000114dd8d08042080bdcd0001a48126080042d2bbe4080ea0807d09002c9480564ce1c0003c3b6fd8004e2b813c004608002e7127fe08008,
  0x8309f100092481ac0abca4002801d5d40006757bd8009c0800e75007bc0805c0803dbb00041880a63301a400144570ac006008004a3003fc4810e02240802040800fe90291d081a80800115011ca0803002e5000002080ac4500220480180800ddb00578c8070518c04004ab232c8001c08004bd0046e08074351608000a0d5abc0020021fac00461341d80026080091d57756480ba22ce38009c08024cb104e6083ea080011901069c80280802a890b940c80063948f00036a3aacc001e0801b310013c88026080081501723c80040801051029d84806c080082900207c8062080075703b21880ca4280f4027e08003f1026368805408380ed0000e0800a484b0c002c14106400160800409037cf8808a0a83a7100000c805408009f5001f7480020aa986b00000880a839f6b80016137bd4004208013d50cf738800e0810c810024d480100800e2f0062ac8054,
  0x80038f0382bc82d808305450007c48286080079d292140800e0820135000394806a0815035002eb08038080017b00af6080060801b6b1771cc801808034d3044b648012625a800052080006b04c254808c0809c6500040c8018339f94005a28d8a0000a064fa40066ad6100003c41e128003c0352500026220bd4038808441ef000444802a4fa460003c094880d000018809c0800d2b402bd0808a0800821002d5480fe081171300256080123bfdbc005808cea65000054803e929870000a080006103a854824c080020906b28c812e0809ef5002ff88076452a24005626119000060b507c001e08fdb80046080009d08002dd0382d5002c0b76dc003c0538c4008a080252700c42880280807577002958802a1a80a4006c565884007a0803761013a18802408004190204408046080690d002c4c80720813ddb0008d08060080002b60b850806e08176030000dc80280800ed1001464821c,
  0x42b51c01ba089b5f90000d880e61436e4001008017e1144d2c800e0802a5f001d5083cc0801223002e48804003b6e8000c0801da7006cc0804e5848d4004a083057d0002b0808408005ab4721a8814a0570f400042c0a0c000c081092b000b04801e0800aab3ab0d8804808003f5931e48800808015f70a11588018021118000a08009fd00dbfc80780800bb92e54a480d852a79c0096082c89f00052880320f017c01fc62e8e4007a082a4870003e8805e08024d70d0a7c808608027c5026ff0837cd9816800080800a8b0022588010084afdb000048803601aa3c0098088d7ff00006480540817195000d9c8100084d23900003c8002b9446000060696dc00040801f1b0041f4803808f722300001c807208006c500de68800a08002ab006684828a08294dd0000b0801e103c34000a080015b0e280080a2093a8c010e0800409039420803008000c506d8c0801208002cf076c8c80201b75a40070,
  0x258d800068087ac030000d08034080962f002d1880060aab2c001e0802683020d00807208031f701676480da0805c3900f788807e33d6c40034080008b0ba6e4802608076db00032880400800295b2e22880421352c400247df91c002601b3e000761bb91c001e0800509018c18804810075803aa028b7c00a208000f10800139017291003a080050b40e264810e08028d50012c0818808032ed000710821408003290ec9588030d4e128008c657df0001001b270007e0230c40026588fc8002403206000545061c8006c080a5df003020801c3ee7b8000c08000a3099ed080200c3e30004e4ce44c041ebb97b8001a0800ab50029cc80ee277a580036057d74001208002ef080044f018d0900203f24c800342e71f000145ee118000608d6bc00120487b8000a080254b044f1c8078063a44001a04f720029a,
  0x3b06400263a9388003a045aec001e01c9f8002c0801d7d007cd08058080037308003fd00f601000208007db89765c8040037164008444fa840012080f121000330805408008a50701b8800c6df5300038202e200004021528001a4a9aac00540454c4010c080187d029de4821c080028d1d307c858815993c004a0808ce300cc98802408000f10178008016080399b0141cc8014556ff400300800e7d0021c4801607ba2000aa080771d0019b4804608000e3032dc08012847c740068037c2400425ac4280016180000508001b73c07bd00260815b330024d080240800dbd137cd8805417f120000c269698001c08013f90272d080020800bb9008854801e080227f12ab108016080410b00a7048002080109300b120806a08002a58a717c80960801afb001fe082d808000d302105081ce080094f047cd48348080a7fb00c29c812608018df00f238800408002ab365190800e01d194006a,
  0x1ae5dc0072093c4000c68a1f6c0010287604002a080205f12ffc080480cc0f000086fc020002a08255f100040c803a0910c8030e0881ee700001c825e080189b0d940081cc08010c1001098802008000c101a1f88022135c6c001e086cf170000a8806006ff18001e08000a3c1a6c48020022f840088d50dec00900bb70400320800d5502db78804e0477d4001201ccb800ca0800bcf015c0c801e04bca8000208006ad003f7c802813fd7c003e080038b107bb8801e01e9f400220802ea3056d18801e080013902436c803e0802f4b0544c08004027798003c1e714000260802a4f01b394800a230a6001528005ac01ea080010100e8f88002348074001206c340000a080bcd100594c806208001a312d95880180ef758029a082bc97000ca4825e6a9748014409634000fc0811be7001108801608015c500912c800c,
  0x186e60032e0800ef9007eb48146081e48000c025ca00012081c853000334803408012c11353cc801a0800dc9081ca08006049f7c001e080b41700071880221b60e4001e0801ad700964880360800df30044dc803e82d7d000dc0314280204102ed000bc1ea5f8002808006f100529880901732f8003009922800020803379001d6c801e06a82800600eac280066b188fc0202091ba8004a0805c090055f480220726c0001408096a70043888154032130005c09e018000a081ad710000e480c60803275009fa8830819dd88007c119f70005c1185980040080002908001f70c4b7900c20803f410005ec80fa01b660009e35dcd40052080001708002572c160100aa8badf400060715a00046080473904263c8024080a1b7000324803608e9e5b00006080b086ae0000b208865e10001148042022f680024080002907b5d08056,
  0x41610c001a0800277007780802208276ad0005ac801a0cd108002808007d3003498804a0801f9909a9b4806403f15c007a0807ef1000d58801e080a349002054804e1675d0006637f80400063f3068003c0802cb703ebc081a4080037135720882a6080403100037c81da01b548024008002833dac38806608002e707f954800a0a1b080062021dc4000a0801c2b0275408048080202900f2d0804a080164502044480222daa880024c4d2500014081d2c100036880100816637001e78800c0801b91000cf080120803d6f000ec4805408012fd02076c80601a5d4c004406ae2c0006080623b01c0f0802e0800943300444803e0812a8001c08002bd03318080c6124374003cbec8e400d284dc3800360802dc70006fc806c080133700998480620800b6501b3d0802e0870540270080046900b2a4809003315c007e080012501366880ce8e87fc00640813b29000abc801a,
  0x800ceb086b148032080c9bf0007d081bc085fc3b000038817224717c000808002a5080048101a8b5002a080b37d0005b080d0136a10002436d038019223d35400081bb8c40004083645500063c8080c473cc0012a5537800b4080392900568080340802e7900b478818eac769c04f607af100002027ca4001608a2b5d000060801a08049e700095c801608003e50df98080260987d4005a039b800034219468005003c988008e739404003e0800c250030e080241f452800702f4dc8003804c77800ba080296f00792480f45c74bc0068080240b000e6c80100fbc0400ae29d5a000800492a0004608013c3057bac80660824ae700031880c6080002f08003cb12c30d005405af2405d628f63800360801ec701158c80660800b9b095a30802c0801dc500b278801e2e745c00160802b6d000690800e155fb400960800e7d5dc2d8803a,
  0x395e64013c080095956663484d02c447c003a02a648002005bbe8004c08004a90ecdc0800c0edaf80036255e1c001a0e17a8007632537400de080006503a3e08068080489b001e70804c087c8cd000078802c0803ab700d2e080040800cb3030108802cbcddc000060c71e40064080204700ff9c807a0804bb3016328813e0afdec00780e66b4012c08006a10d6124823e092fe8000808013d9014078800a08066970003fc809008010c126bee4800e050918000c08002a5296bc0801608015490281ac80b04a807c006637aa280228080206905da2880e808001eb01aaa88044080092505cec080100836e8f00006080f029cf40000c0801d63006b58805a080794b00fa14801ea52b98010eb5622402060806a4b00869080ba085118100005c80ba46ccd800f402d840001a080004f0637f480580374040018080649300246c803e186350002e,
  0x8deefc0010080a6c1000ce48008282c040022098ad8000c0803ba700a8f0801a0808fad000c94800c0800a930268ac80460d3ff800080a4c18003603f88c00a6550050005c0805c2901412881360a5ef4002a0802d49003798801a33c3a4006cb3878c00460fed0000a4080e6bd0040e880d008001df0216d8817608009eb32bf6484ba258dc800e40da670001208027d100a44c807809feac003208010c90012e8801e080003b080020b0922fd001c2b1bd400020803df301220080660800b571eb594801608009a3022938803827c158001c080136d0157e0800c08001b7185268806208007cd29886480360b1c0fd000008811e160e2400c81f567c0046037bc0000c08c7e13000078808a0800481052fa4811408279d700027c802c08011a10200a480b44de8f400540800ed10a8c4c801008003c7039f9c800e0de9e800060ce705d00000480700801b3702d474811c,
  0x804e9b0012dc800a0800301009450800601efb4008c0ca1840022080059f046c38802c081a2c9000a1080100790b0003c89f4a8004408008ef37b350801c080259f00223880da080428900325c8312af3c6000060808c1700044c803008006b923dbd4804c01d904009c34487400320800a21cbc78080040800577042cd8804eab306c002a241a28006008003b9042108809e080064d0347e4814e080024104e51081ac08037a901baa882a612a2c4001e08008bf0021b08028837e40001e18c7a40020030bec00180bd08c007205bcd0009a08069bb001ee4801e080575f01434080140800de5051058803a084885900003c806606aa280078147d0800060eaa5c0038023ee4004e0801e170017b080700800a1f004e3080cc26e39800d80800a6107ab3885f6b631040090d1addc0010080067f0068c4802a08003df00a1e880500854e630002788066,
  0x80035508003a1010809002ad2d2c4009a02abd0000e0800c9100b344802a13c34000fa0ab5b7700000c80b008001370475f4805a08ba3800ae0821cbb000e3c809601b970003a080317f02415c80620800a970015b88208188f58000e5c19ec007608003c7033c60800608432ef000174801a08015f700ae2084ce08016ed04899480280800edb051c24808008172670001b48028087808300006c805c025e4c001c08017f3002cac801a076cc00018080327b00bb908058172aa0002c0839b0900008880e2080033d0097a4804406455c00e826433c00302939f4002a3ac84800320810a83000104804e084892f00006880240800dcd0011f0808231263c017a0803b7b015bb880560800cb5012e5c819078b3dc005408025f906905480b608000df2402c8c0904ed28801f608008bf012ad480b608023c50099a08190081191b000180808c0aa410b000008801008009050223988002085bca300008c8090,
  0x80b98d0004ec80260de3b000041d1138015c08085a9001b3080300801fff000f90800c08000c50a5d9880184146a8001e08003732049cc801e08111a3000270806e0803a27050704803a08010a301f5c0801208017cb00e5ec8008102e24001e09f6985000010801601d9ac000e260e48004c0800d79204270804e080128f129dd4801803669c00200802ac502135c80580367d4002a0e6d60001e0811b21000d8c805014591c005a0fbe10000a0801a11000f6c80420b7d68005a08024b502126480481df124006e85c38802800800883004f08800608000b30ea30c803208004a904f388802e080148d01b1bc837a08019b10620d881f0080556f001e78801e0800bfb001824800c0f9c6c006e080014b01f288800a098611b00000c80140711a40070080035f025df4801812759c00ae041e200024043f9800860801b2f0033dc804e022970006c0801da50011188090,
  0x8000b508002331be521001201ea8c002003a6b4000a284e38000c08090410013508030419f70001e0810e49000264802408009d9087e7c805a08012972d64f88036080165500e0dc800c0802a8300276c8042080a079000c30802a0800ab5007fec803e0f16a000b20b7c54000204ff2800240801b55003a70801c0809f730015d881ee080acd9002f2482be209d2000fa08072c7008cc482420800283012308809408001c100a500808c0801c2700f028809a0e2fbc00bca9a6a400280805bf10028d4801edc77900030080425b01f3b0802c0ae0f8001008000470d1cb880801c00880004080079f3243f08044080e1c10022888016223f5c010208019a30620e8802a08040430039cc805c2ed0d400360698600006447674007c0820345000444802a08049e7000348808408de400050107c6000de0d371401b6080480b002a88842694079c00e4025cac0094,
  0x800257dac3e8801e758154004a08130d90013b880c43f5f7000080dd30000d808000b3367ed0842a087cf6300003c800208042e30535b8801c080033b02c4c08014048b9800a0b00748003e4006340030148ad400b801cf7401d044b55c004808023bf0e89f48040080cc0d004b6c80c8087d4fd000134801808000ef077324804001a7540014974e34004608116290007c880141271c000280804e8500e07080120227f400de722f1000560800581018adc800a08080bd0057f080d29ee6a4000e03fcb000300800b6f0309d0802205b1ac003602d18001ee080e93b00016c8600331c7c012602add800300805615002198800a08000e9080015b084c25005a0807a7d000e108018080001d080006528860100720851d910000e4800c1b5544000e4eee2800c41161600068062bf000044b77e80002138134001c03c69c0036,
  0x88f92f000028803001d01800060801c8b000b5c813c0800053382a34804a080a6c90011c0801808011051de31085d402aeb8000ca6f8f0001a7080ec001e08003f117c62080060800641006f1c80041d27dc00067b56400014082378007c0800ce3004b60818c09eda8003818111800ca1d796c0012080149f030a2080720800b890027fc802c0800649a1617480520c30000032163e7400580971dc003814d62c008808007ed3f0804803ed6e79000de01b14c01b6080e7e9000658852626003400900800bb700243c804e0800aed0de2408006024d14001a0801e07081f80803608003c70061b480a69738d80068081739b0012f8800c08010792745208078080028101b8f080521617fc0006080035b8bb6c0801e080052f06b22c800675c10800060800a570026ac804a91176800220800f0b00f1748006412d5800ec080065b0030708064,
  0xfcdec002c331dcc007608251e90005a080800309e000288c30d0007408030a9007e98807c0c2fd0001408001f35708488024261e00000608007cd05b57c800a0844cc50001e080aa0800097033cd4801c0801d87028b6c800c06c354006e08001bb0087a08004080e035001b188158080872b0001e880ac2599500158082509700026081fc08009a90312d8848608000c708002770288fd00264de570000c080763d0025a8801e0804b07022bdc801840b02c002e0803b8900663080ae1359cc00cc080069d00225c800e2909e0000c08967450000e88040058578000608005cf0198e4809208004c72e76d8804e2d0a7c004808029f3097aa480220801871005388803617b65c001e080011900fa80801a080315d02abe4801e0a07161000010803c0ae98b9000008806a08002ab080037100fdd5002c0812fe5002c548006081714f0017208040080684b000720801e30a35c01e003f9cc000808009050785e4804e,
  0x80193124fc78808a080474b03b67c802a08112b1002430806c02d918009cdcfce0001a0800af30135a48028080177b043e24803c080116f00258c8126080247f0050e88254080177700ac70800414314800ae080013309f50480260802e8500e600800c0801e2f00153880a004a208001208023d5000a8c800e083949d0001588012080048b043ce4800611657800464be3c4003e084e103000050802a2973ec01b606f3b000d608005c925782c8116b39eb802d00fccc8006608005090940f4801cb42b8c000c080a0bd000354807208d378001e8edc04010a08271310000e8806008002771d40e8806408029470394e0803c0df368002a12264c002008005fb04562c808201afd001166b276c004c10d0dc00320800e6b030f288022088dc1700002480787e4e3c00d2081202b00033080800522b0023e08017c9045e9482a6080033d0c94988110080a1110057688022,
  0x82a67300006c8096080020900b08880066de444008a080201b002d1880380804859004568802808dfd800ce08012bf438064811a0800b157aca988064080279b01f1a0801e3794040014059ec400120800493a7cf38808a0821301000ae481b408027370026648026614210002e08004e121ab848048080023300a794801e080164500e0888014269300000a55d9940062097d08002408000bf0ecda080dc8dc648001210ff44006022413c01d008019b100679480283c662400c608065210044e8802a080063d01193481dc0804f2d000a9c815408003ad34ac04801a081059d0005208058081fbeb0000908012080009556daec8068080008b08003730263450096080c2530007f08028080031d020f4081280802e3f000b9081022e6e44008e57a8f000120800e710087fc80200800cb94f5e0c801c080dbcb00024c802a0808119000d20802a0537cc007a08031210353c880f6080125f317dc481180857640072,
  0x1153ec000e059b7000842f874801aa029d7400ca0832a950000c080480365d00122080098900b70483e4080028703352c801c08009ef00345c801808008ad010974803c08009772ca8f4803e089b67b000068801c0800fad032850801258ebac00b60800acf024880800a0807a69000234800201df68003022848800420c4c24000a080e90b0002708018080035f0720c080300821a090001e080d4093244f000038820a08001a5d2e53481aa08001d3080022300ccb100160650dc0042080006508003fb0cb461006e080cf0b008234804804db0c000a0800359547860801e08076b50014dc804e03f5b800840800107199ec0808c0801e13011ff8805204283400121b1f20000c0800d79009e588024113e80004a0b49ac00940202ec03c814219c00160806e810003488054080084139dce08050080eea3006bc080124b623c001e4a446000160800aa90ee73480560816b17001ec88022,
  0x803991000a48801e08003df00a4bc801608001fd04fef080b03e549001200897d000a00801fe70354f0800c08003cb579c4880320800ec3078794801e08001612b61c88016094f2cf00000c80140800cf12fc17c80108e8e64006e08004e105238880100800c616329b8805a09d5dd100000c80060804bdf0023288002029bf40058070314003e23d658002e08094e70008dc800e5edb0000c00800209161680803c081589f0002d8800648d3ac00460806f7d0002d0814a080003508253c81ce08001195925c082a0173700000606b3dc004e08002810963d8818008045f50006d8826408233a10007b0800e08035bf03ed94802a0802333003ca0800c683ed80010082ad67000af8802c0809815003550802a08008db00212c80963dcc70000a1da0cc004a19cc48003408000650ed300800808013ff03fdf0800c080260f00291880e408001c9057d70807e0800bb90144ac805e10369800a411581000e2,
  0xaf47fc004401c06c001008000a741abc4800e07cae0000c080a4d1000a88806c08001f7080025900797100660524d40012080013702f780803064df20007c08011c30d71a880320803143001024801024e85c00d2080135d1be400803e084023500028c804e08000ad080011b2d11f900480854d8002a0800199093c64803618000170d8cb880840801b230ad6b0801808003c70fdd20801c80e0c8003204f7840030080201b00dda480720802f8303bc8082081593f003260e3abc0036116a880012080550d0261dc802808002bd53a66c801a24f2b0001604c82400b674c2580024908fb000220801d5d113b44800c0a5ed6700000c8030080fb47004ecc8080095bf63000014800c08251c3000d6480100a05fc003c5693f400201a89ac00760f037800360febec0032ba0f88011e22524c02780801bf70065cc80e4080fe930022fc83220819eb30000f0805c,
  0x80035f3309f0802a0801da70095f48062040768001236f4f40022080101f0038d0809204052c00340800a99001a04804a10a5f000d603c5f4000e08000c750b5e880a606e81400680838c6500010c81926bde78019e0804b250111c482ac0801e0700e8fc804c081bd990002c4808411cb14002a0fb160007e0800fd90067a4803ecd403800c605be4400963a89b0007e080008b02c6d4801c6348e4006620f07000240808bfd007d28802a384eac001e080f5630011b8806cc31e00003e08008690233e4801e46f8c8001e080081500a1b480280800c91038fac800620097000240801ddb06b208815c080043f005b50807a0820e190000bc824a0800b8d02c3588120080040927c4f8838a08062db01fc44802608000e3080015d1268d9002a29c3b4000408001850372fc801e072b100054159b2800f6083c2ed0005c4800655c950000820ca40008e,
  0x80fa07000438805a08008ad00c6fc805c2571a4000608002f5011b908040081f9d90000908014037f18000c0264700024b0ad8800ca09586cf00002480c00801e8f00324c80b00804db30035d481e00874c401180807b5500bacc81f804abd40008080177705962c804c0f58bc0068080052901535c80b20ac00801e8080010d00dcd881006e3b68004408047fb020e6080480800641004750806c7a35880024906d1000460800d690065ac800c52edec0020237f4c000c03f1fc005e657c480006061e9c00185ec1ac002406252c00300a5dd5900000c80780808909000f2480269595e801f2080019901051482e82122dc025e08054d1001cb880186b963800100811cff000c48800c0800a8b7fbfc0804408090af001a08800408003fd33375080240829f690000d880600803383001188803c080061100405080aa08009ef04b1fc806a08004450036d8803c,
  0x4d334c001e081c1b3000918801e72192c00360801bef0043e080ea083651d0000e480a26d7d48008c0800e2f31ebf08006080072700355c80120800371004580804608003010571ec80de0ab3d80002696a6400dc0802e5700ff84804e0203a0018802a0500364cd156800620801e890b05948060037444005a0806d5d0003d0806a0ab9b4008c09cbee9000014800c14c164009408006f702fd3c807808005d58686d48014080049303857c8016bc0ee0003e08004c703c43c80580801ca500791480060800287129b28800c4652d00032082847b00010480040808d3700b10c807408002d70bb15c80580835a5300009c823408015f71233b4852e0804e050231788126080017f039c6c802018323c004208010e70f9308801c89d6000084164ec8002601d4dc002e0800209020eb080380f1ae0002a08027a700971c804805a40c0046080009d08004070787b10008178660001c,
  0x8034d300ce8c803402010c000e0801d1b118b58807808015b520d8f8808a027ddc001c08006bb0c3b0480aa0895b6d000118801c33966000360800eb106c4a4802a08019a30d116080d80801de1000c3080868fad94030a08d9300038040be000040801b7f03ad8880623cf9c4001608074b1000af88092081d37d00011c8054061f7c004803d37c006a080096b1312f8800e0239a4000a7969380086080028102828c81f0080075100548480c60810b8b000ab0802a0da36400063b6370005a0805a1700029480080c167c022809265d100001483543607e40096080c7310022b88016c2f4e4004208005ad10c728803e080050300386c8016080032904eff0801808000ad083880803c08000fb29bb1880202203a8007008129af00085880067d55fc001408006f113af848010084f5bb00006c80320655f0004c0800191363eb880a4080010d08002ef057cd1002208021b50046748024,
  0x3029e400101e4c14003802c95c000a08039fb000bb8802a080adc3005664802420ea4c003208032b300164880240350f00064080034700f228802c0800e1d04c390802a0801efd00a85c810808012c111b81c809002656400b42931bc0216030ad8027c0701e0025c0800c6d0029e8802408001a3806be0803608008c30264fc801a080c27700a1c0800408021e501ca5880080810c5b000118800a08000b30241bc8072148f50003cbe6878006e081ef2500047c80583571ec013e08002231b9bd0812c5df228007808001c10516a88020121b380048080a2470001e88006080035b08004cd00c275009a080474d0465d88014080763f0111108022080017b0287dc808c081a11f0004cc8016082b1800ea080009d1828d482ae0802fe7000c0880300aa3ee300000882f80a399800485658d8001416dc300036080694300121480360c7d78005e0800cc71ac184801e0800653817560801a,
  0xa9d64c001e080085d0a7ac080ba01e624001a0401a80450080003507184880ae05744c01c898972c000a08016db002fb880147003d000460825a45000714801a080335b00f8f080764040f4006608616370000488050142e580028081fe61000588803009668bb000018801203b2a40012080316709e64080780818c8900009080060800821168a2c801a080017b0c2bf0800a0800d8b00a2e480e401c0bc00480801669001194803e0805d670012c880347599c000240551b800a8084336d0000a88014080de77000800802808001150800185096031006e316cfc001e0b69a801d808000110d7f2880b6080127d01926486f40806401000b1c8008c13cfc001c080023b08004a3008e2d00140c8106f0000048010080b5ab00096c806c595be4003e27b570006c080a52b0005d8801c080c70d004920805008000e92440008076080646701137c8036080095f0e58d88042339a44000689e6c8000e,
  0x34614c003040a3dc0014080100f0615ac805a0243700028718aa00054063f480006080364f011ebc8132080033b01b7988134080737f0006a081140800d3d29ed6880482f9e7803ba0e5e1400d80c871c002201aa0000502a8de00010080002f04d1c080480ca9500024063918008402bf2000500827b95000140800c080096b010a98804c080018d08002ab00d95100a45aa9b80094020760007a080023b00911c801e755ed000240cec18002208001bb012144801e03d638003c0801f97049710805a43656c016a080164f06bdb8826a081140b00016480f008079b10044548016082ec13000af880cc08989d500003080de080018d0a9fec80c008000c7023364800c02553c00361d28f0005605840c01724c6e6000800802b99001160804e11dd84000a0819c550000f0802650e19c00280800449004d4c80980804c210025948034,
  0x9ec300078081604b0016c0803608003f100c55c80fa08002c50166e0802a0a008c000824c334000a080004f08000b5568ba9003cc51bd0014401a17807bc0318f000480800fd303402080505b58c00012080c1190013cc80060690b000060800b4700518c80300800a99001a148076080032952b8b880a40800977005350807e5f0fb4001855016c0024080b93900026c804608006cd08ead0801203687c000c0806fd300021c801e08004430cdb18805a0552e40014080119b04e23c8058b09f1c004805094c00a806b0ac00720800e2702cdd8802608016f701b5e481c2c40798000c080534700ff4085d041faa0017e0807cd500651c816e071718000e08005d100ec148010080010701bdec803e080010d06a9f0802202d36c0012b4eb980066601b5400086d77bc00340800d55025f8c806208064ab000520800612a12c002e0e9e680006,
  0x8016070d661c800ac79ab8003c0638100002080023301a39c803a10177800960b265c00b6080274d02116081c202182c05580806c7300176c8022065e3800842ba7600018080015b0a96b0800e080010d0800445011e4d0034405e7c0044080089b0020ec81180813f3f002e4480061a7738003c16bbd0001e6744fc002403aadc001408010a500199c802e0812b5700043880020800f7f0d83bc800a0800f071ae170803808001cd008420802801aaf0000208000e301de84803403ce1c001e080253d00bd18805c40aa500046ba2b8c0182080062f186320816c25a3b801b208001854b24c480fc0a2a94007c08584450000cc80ecafbbbc038e08006fd003840800e1b398c002e60a7e80012180001191386c801a0802239057dd0804e9bb79c004c0a4acc0002036ad80040080169701d56880ae557ab400540817c9500054c8002,
  0x8007d348dc18806a080024178d794801206a7a000660c884400860800ae5af5d7880102138580014080340f016280802207010400060b4ab0002c0814da30001488040080079f01ea38804408013ed074950801c24e058001e080a0f100342c8038080325903cd1c81b608002b3005f8080d2085d2403b4084fd5100008c804608b3f80030733218002a080480103ec4c803c08004eb0038f4809e0800ec303608080040e1c1800140d2fb0003a08004a316c61481a4223cec009005019c00260a40f8005849f3680048118ba8006c102cf0002008f1d0006c08007eb38b5588030080071fb8cd688016080023b03465c802608046430246a0804c10000c708e578801e08007d304a1cc8030080047f077784804246d71800240800655424020801808082df000990802c63617800a0080028d33ea48801e080037104173c803c076cec006608241e10001f8800e,
  0x8289810004a4805c0801051194f7480ccc49dcc0010080d279005fdc814a08000530800989030cf1037e08040b700dbb480322b60900060388790001e05918c006c08057d1008cbc813201ad68001806378800a21b4d24000c0455a4001008000a30183fc803210bcf800160803b1b0009248066080139d012810800808001b108001e7014aa1009408030a9002ec880328e67a400240802fc307843c8100065c3400fe0803d9d00b710803c8a00f8011801ffc800a40801181019a20805e0800e6b007d7c809c0802bf300eb2c8048111c3c001404da44002a080243d070a20806009007f3000020802208023c90017c4801e080c2030006608060080035946d3a0803898abb00054080166f1b31588034037aa0003e187c1c01de0305e8051e08003f100e2f48138080351700103c80063046d00078089c4f9000100804c03fa68003016a808001a080002b5151ac801e,
  0x800c0b02895c803e0800f310074808058022110018208035c3000e4480406a6b24000208000fb01e878800a0572640024080015d00d854805a08000830b2908814a0800125661d7c8098231254010c080da1500012c85a01c9ecc006e080001d4aaec0801c08001f7034c9880205194d8001e08007c9006b4480128896e800180c986800060800071080022d0de9c500103cf54c001e0801c2b02d8d080320800be90018dc80a80807c93003bfc80be1412a0000c20f778003208040a300077c801c8440d40002063b68002e08068bd001b6c80026cc418004c6efdf000fc080024b0612d8840e080042700651c80380801db3009154803a080002b075d68802a080ed5900078c80140504dc00240805bfd00a7e48036080164518e398803c0674b0001e0808ff900cc14809402e80c000810bc4c001208001c92d09c8803c080122b087bc080a6080076d020b44803c080064d00c9b48054,
  0x1a82d000dc16afe8003008016e1176cb8803e02e09c003a08011a53dba0880681dd5780036080562301765c810802761c01fe08043a9000760810016b4e0002a080ceed00201c81562480a001980804cf1001950808010c7b001420802ccb00ecf4807a08005173f0398801208000c7288a8480160802ccf007818801a080156b00c91480060802737003dd8804c08006c501b990806604931400ba7ab0500050080028108002c5012911004801aae0003608001fd00a5ec807e579068001c7c17c000420f7d4c0012a94f58006c080184d004740803207252402b6080050318ea30801479520805580800a31008a088030a6fa18001638580c0030080013310089c80a20804c210200888020346148006c08162df000d90803a080c253000294801808e79bf000024802c03ac4c0004080065b18651c802627da80008a08533b70000348046080041910c9e08072,
  0x80ecbf00085c801601bee80038080143b0110c880600eb46800580823939000108807408002bd10ae6081ba347e5c006e08006df7b4f30805205ef2c01644f6cf403ae08013570131c880cc0802da9000cb0801c0800727032d18803e0aa47c017a01ccd8003008040df005848800408115f900042080181327b0005c2ca628000c41872000340298c8000608051c100b52c800c085c35100008480c610000431641a880980473f8001c13dee001341f2c5800460a0662d00000c800c081b2270000b4800c080f2bd001014802a031968006808043f9000958813208001b106701c832e600a0802f00800a2101a06880ee026c4c004808472730000b4801e080321d0112b080126029dc000e0483d0004e0818ead0001f4800a0800623108f6080aa143d04010e08000470dc69080400810b61000e70803c01a0e8001413cb50001208020ff00b3b4801e,
  0x1ab2c001806f6cc00660800d3f008cb881f80800fef03541881760b38c4035203a0380008082b7cf0003e880b202c3dc018008001af07401c8014083c22f0003dc801e68117000be0801d5300a50c802a269dc0007e7d6ff40012ca1fa000240816579000138802c177d0000660a116b1000014801e08167890011f8807803f81800186e1fc8001e080fbe9000124800618bf50004007c11000121ab62c001a0cee5800480311c800520380c404ec080b9f9009e7c83b4080748900164480626c8780001e3bd244002808029e3007eb4802c0804549001064800c0d2164000a4008900008073e2000b4b0f588006a6f405c005081d834001801aac40010260bbc0014080043f035e54805e080263f0b1c908008081a66b00014080220ac32c002c0813531002df480361a5b280012,
  0x8001f7080056500fed9003602d5fc00120802a830019e8802e0882175000084804227d60800265039a4001e0801f490025a0800c08037a300c2c8803a08064150059948030a93cec000e08083e700eae8802808006c516d958800808039a10010788010080083301f218801a8596b4004c713e14004e080010d0da6d0802008002e709ba508004086fb95000048801408823d30000408006080035f00fd84801e62fc78000a080143b004efc80481c4d8400da0807bef0006e081b0080474d000440826483685802d00800c5b1dc278818008112130001d8800c08016d900f8c0804605c1fc000c08000e9147294800608094e1009ff0802403cfd8003602d4bc003c080135700aecc80980d271c000a080446f012a20808c081949f000a7880040800821003f008006082e0390003fc801811f34c004a090c10005208006f100b9dc80ae080ca75004530802c080033707e5d8802a081ddd700010480ae080749b0029388022,
  0x2286b4002c0802fdb0013f480605962ac000ad6b480004208000c7080025912339d0032074018001c05eaa00072070a3400120796f8007a08171df00023c804808228290004348078022294066408008dd001fa4809e0772a00096080b449000494802a08000250b69e0804008005570260a08006080ef6b001824805a1e50a0003c080421f0246a8801808572750000d8805408007f70212d08002080018506af0480160801337047ee0805a05253c003e195d9000060ae3bc008a080538300adb080420802f4b0017a4800408000d308001af059f7d007e031ff8003808000a341381880583d0098004208000b50800551015f6d004408003730311fc801e3fb6e000ac0803c5b00e9b880b4087799f00012080380845887000050800a1f4ba4002a0800cf70035b8805a080049d027ffc836670a358053c3490d0006c1110e80064027c90006e080394d02a3148012a44050000c,
  0xdcd84004608010a5002c1080120696b4001a084ead50000388012080013300e03c80420dd7500096080d8d7001cf480d20802ce302efc0810e7c1114008e08003770092b8872eba6adc00160800161116e80800c0800565019c688020080a187000778805808000c51f099880420809df10017dc80420ad9700012085794002015947c00400802b8d003abc8002c09388002851a24800300f0498002004d198001808055d90020d880be080560f000594803c03d3440008081eea700050c8028104afc00140829f5d00014c800c0803a2b0011d48004080037300711c80180802c0f005304800611af90003c0849be500010880140802fd100a390807e0800b9b0ee42484d80825e230006b484a60829eed000218805408108f5002ff08022080e70d0009b4804808006d91072748018080187d001ddc8002081695b0002a88018080e35f0004788024505a50000c080decd000f388088a85dd8007e,
  0x8b47dc00160c59280012080007f96fdd480842bc0ec001446da4c00820800d8501d310804e08000610d4c4c8026080bd19009388834c080481d00165080480800ec30067e08008204230004e080094d31d40481d4080f1e7000454825c1ea0d400a208003050053d0827c08000710a7aa8800208014b102156c800c03812c001eb64ec0004c02dca800088e51780006080dc6f0001b48018080cac30004cc800c08006fb0030ac80280a6f2c001216be70003c032a18000c080004f04164080620808cc500273480520807027003c7880a80813feb0005b8810e5acf0c006e07c1300060080d23b000490800a084fbd10000cc815c02139c03e607145800760810da50013a4820008000bf4630ac804608007574bfb40802008394210000808010080020b08004c700732100365d36240006035988002c080958f0048708006352c6400163c3048003210f234012c,
  0x1000047892d208096364f94017a0804955041b40804808000ad08005110574f10006080d41500106480160800355aeb6b880a808002572579b8801e0800c9d002334806e08018d1032810803c3053c8014a061d2403ea080312100eab080fa080069d0281f48078080006b03f714800c080004fa480a4801205aa50008a08000a308004810217ed016e565e600026d9ed1c000a080777100024080ba05d99c00200811cdb0003d4800a08113ef001e78801808000c11131d8801408087b30147e08036027a34009c085b4cb00007c8012b6d2c8001261ff94005e5d51a8007e05a92400e401e2f400e0053edc02a608009a97946688228080013d55b268822c061c80009c0800617003fd88056081541f00010480c6682a5000160800bfb07e6e48020037a84004208018fd003e20805a084a3db0000ac8022080c8e7000138801208021b50053348002080110b001300801008008a50b39a08006063b3400b0,
  0x800f5900100080240800cc7039fe8809c08005c908df8082f2080031d00e97c81e29fe90801da080201d0015bc802e62f86800840da7c0015208011a7002d648066086faa5000170802808001af080067f014401006002eec0001e0800a850062dc800e08002a5462688803c0801b47001e10802e1c7664002c08016970265dc806638b2d0001c2321b800aa3668e400062d783800420801ca5003ecc80040939279000024800608175270000c08056080152501822c8028080011502b3a4801e0800185031a88802a4f1b1401220804c33009a708118080043f006e4081e8081f3bb000190803a486e0400d8080b0150065c4801a080007f035f48824408000ef04515080620d81540010080a0db00176480d8080044906c5ac807294d08800060801675001e3c804a3a28f80004080572300a1d080981c82c0002a085c38900009480100d99740024024f9c00140331ac00d20800e0932ca88806c,
  0x8003a10c94b080783e6280000c080a0d9001038800e0801bc5179fa4800608079070014c0806c08062ad0080d8800a248a6c001e080729b0112c8801408003df00575080880ee6200002080139f000d34833c08002e70056fc81800804819000d6c80420d1aa0002e0800335080e2c80060803b5f00ab18802a19bd8c005c056b6401660801ec702baa0801a08959d100007c802e080007f01fad0800601f89c00a2080016708001f701524100de0a63d3100000c801402f7dc007808023c9045d24806c08009a90058b4810008000ad01fdf4801e264108002a62a17401f208006fd02052080740c6ed800c4080172700ba9080d40803f3b006db8810608005930039cc8362ca82a800040801ebb06d11080420800347305a84800249e098000c277ff000180805683018b60802a08009433b1154804608000610ce400817a0803cb5000624802409382f900000c802c02cc2400040801f51038f1c8006288e28002c,
  0x29721001400832b0300007080421f449400180800b89001a14801c08012970ba66c8026084e2710001788042058de400040800fb3062f7c80560800fe903224080b40818b4d0002488010080628300b38886d8116d48003e028a2c001e08021a100bf30805e080046304884c81220813fb70000d0802aaa710c000a080050b0a11a880120800ad903939c80249565ec00360805ffb00ea90805665d304011808015650d856480f8081fefb00010c80121a2a20001e080867500a564800a08001370485d0805a461a54001e59a060003e03bb4c001202f4400018080016f18d4f08006080451300058c800a082136100069080444e1a7800d20800d3d001f0c806a54c030018c24cf480264080025f00ba30815608007cd5967fc81becc215800180847e630004788078023c78001c057090005662600c001608016b5070a588096080404300164480cc082243f0002f48102,
  0x8000952d35ac802c48d274001c1df91c00840802159008724803608015cd0019088006083aa1700015c800e0848ff100004080420828aa7000ae481e4080003b080040905c3f50014080131900859480be17af90001a76297c03ee148d40007a1b9d54006a080555b02473880de40b30c013a08346c90001d88076080051b0d9f7480ce0810391004e40807c086aa800020800641003bcc801c08012b909e25c800c08006c5002c6480902fd93c000e04b4a8000a1ef0e400801cf46c00360801c13176578800608004550074cc81860800373183760801e03aebc001c6cb814018808133010008d48028080230b0635c4830208022670c695880ac01edb003b6080220901ef74801630c948001208024a10646d480020932f0003609a492b00001c804c0ee9a400060800679060ae0806808001e70ab910803a1ace5c00200833e9300014c8012080491f001bc8802e02c1fc0036,
  0x239a60002606290c004003720c0032302db0000a08005b32aefdc801210948800146f97d000160a5c9c009c1c89cc000608002cf00a9e0809e08083dd003dc4801c1ec33c00800214f4006407703400422ee7e0002425933800200de748001008000e308004810117a9018c080688700282084280800be1001670804c18e7480012696e1c006e23cba8000a080217d12696c80080e12bc002a0ab340001008005c9020d6080360937bff000024800608040f9001d58803c0803fad00261081c408004cf270e98804e08b75090000448126080260b0145c0813c0803d21031f9880183ca7b800424a15ac002cacd914007e08000ad063dc08046080b82b00044480140801a2d000d548174080556f00060482fa1e3fb0002408002690079d8805202252400ae080690b0005b880268f51bc0010080d52300051c80180800e2703beec8030,
  0x3dd7c00026bb22800720302a400c608032d104d438800c08003d704aa50803a07275c02cc0727ac059a080e1ad0001f0800c2a7f48000a02544c004e0832abf0001f88044080028d033e0080040800db7117048801202480400126915900012081b6850002f4802ac852a8001203b42400c208000a704a350800a0803259007e3c80660b4e700032182bb4008208003d1bd9cd8806e0a090c00240800f0d00aec4800a907590000e08063ef0002ec8060080047f00eefc801e06b378003c08005ad07af80804e08002e3058814800a11ddb0007e03ef4c00062c84b8004a0800b03010b648058080fbe30032f4803008028490026ac802c054c4402d0d3913c03661d0120019e3c5be4002261e9600078080017f09c7508024729ee8000208000470800755046a3d001608000a708001b703502900120801d9900954c803008038530019a4802a,
  0x8000d3080018501b241000e3e7c1c004e0804109011b488064080277f024cc0831e03417c00020801db700be008030080123100eaa0821c5543d801ae0800a93ca562480064b720000301817a000b4097742500001880022f1ac400220813523000270801a95d1dc000a080023324f708803008003d700e1a880140518e00010bf9700000208446d500008c801c0800989088a4c803e0816f1f002738803008012cd0018c882fa082f640034080370700bab4804208000b3cb8ff880067de4f400ea9ce838002016bef8006408000253971a0800e082cccb000544805401e02c001608001d31ca7f081ec2560c802c6080016f0758bc8010081b1ff000f5480aeba1e300062080d2610001cc801c887fdc0014081f00d000124800a0ca3680032d726f4002e079f38000608202fd00038480140805fcf012994809a0b4c9000a4084b5a10000f880061be63c0040,
  0x809bb1004258808854ffd800363a905c008a080188f006fa8802a098934100000c800604fa88003e04b40c001c080049300765c803006186c00780800071037d1c8018080a3c009e08011f51d387880220809cbf0074dc80360800a67311298800c08005bf6c3bd0805a080015b14dffc8030080101f000e04800208000bf220858801c08001cf00c180816e6ba0fc003008291d900006c84883042dc01960800b5d00337880f617fd0c00060800067594390803272ecb4003c08030e50105a4804608000a304fe48807a08d9a40016066d98007808023f9034758800608003e5144f9c802a080175d000c4880080806a93001b58800408000c5057f6080c20800d8164e64c803c9ff65c0066250418004e0b876c005247317800440b0d50002a0805c6f00094c8076080c685008130800c08000490c2538802624fc7c02ac080244100412c801e0800d1f013828802a119f9c0022,
  0x800fd316f4a4803608039bb000400803c08001fd238a08801e08000b301eb248036545da0002808009a30245108002080075158b95c8048bc098c002408003350350248072080096b005890801e10cc4c003a0825a0f0001e080a4c85a6800b808005d529a2288018080023308004c1010309003208002ef03038c804801e18400580800a3d069e0481b6081ce61001d888116127e2c007c0800397012ef4804e080664700052882a6032d9c02b80801625053b2c8050cae344004e080933d0012b0801008b9689000030803ecdfe4c000c08026c300122c800c09afdc0012080268f04fb80804e10f9b400460334c800d40fc4d000064f4f8c004008c0547000054801217ac00002a080296900fb648042080002909a188802c080060d0050b0801e0800955066c6481aa0801bd10020c08168080bc6f0028d0829a11354c022e0806da50002e080480899905000070805412546800ae0c832c002a,
  0xedd7c00360800c0b004040802808000df017fd080561b75f4001008001b1100dc4803e194a68004c08525d700003080d20800cb50266dc801a08008db003538872603e2dc0096080157d00af40804e09fb740012080033d00af008004081948f00013880300803c65004338800208082bd0034cc80060800a3d008ea8809a0691740014217c840096153e00008a18000133bce1c807029b5fc001899684c000c08063eb001a7c801e06baa8005019c6e800a004f9980200080033b080d08805a08004cd7051f48034083ba850000cc804a080baa100158880040dbf9000600801655000b10801e080006d2c115c806805b1d4003ab16b10032a08009f75eee1c80662041b000383c39a0010e057fac005210001910e2fe081f8081930002c01b6c8002e080a5610001bc8014080046900e8b4800a080004f0d068080a80800989013ad080140400e8004e,
  0x814b330000dc80041852bc000e08029e3003cb080160800925002c4c801208035dd0058e0801808000350800095aa89b10042080002b0c3e1c8066352aa0008a05eeb4000c080059f07b714802caf14d400120a59f8003c17644000f60801afb022414808e029ce8002a08ed1c003c08002e301af948042080013d08001a50123d9001a08000b302a1dc8006080363505d9f8800a49abec003608002ab1b9dc8808c1c157000d00a92f0008a0a28dc003208004ff1da6c887f810cb88002205e74c000e0a00ff5000008804c080a1290026d0802c084b803000188800608123bf00018480120809e470009c8800608f2fc007808290110000a4800a0801d87024348807e0801a2100d9a4800e08003fd007420800a0800ffd007d1c8018080109312b154807e0818683000c60801e0831d6500024c805608038e1004bb88036080892d00032c80180328c400160800425030c30802439c2b8009e0800b290adaec8060,
  0x9edde40004080d4dd0025748026080021da9e610801c084a9ad0000a8802c0800fb3022c00801c0aab680048080004f02d4f8803266372400300803fdd00481c802a941da00042081dc4b0000c48010100002519f8b4803829c69c00345703840008080a18d0041b4802a2a6f4000a8064ff0001608022e1065b2c8026815c680034d57e3000a2024da401440803299045dd480d4080356507cf9c81ce082f3b700010081a41522e80178417c480216a2e76c006e0e494000129f2eb4002808177b3001284804408000b3014da48042b365c0009c0800ce5030e08803a01dbbc0038080395b0331b480360808e8002e3a9be400060800d0f02c790802a0801bd70018b4802a084888000e0c8414004601bc0000ea080939500233480f2085768000a037ee4010a080041bb043208084080ea11006c688684080136d01f090801e,
  0x9b0b8007804cd28000608005d5149fac803801cd5401660810edd0002a0811a31fca4004a139e28003c085a60000608001af01534c80467c9cc8002a86dbc400b6082b357000c388010087837d00007880780403f800080800e57006ae8802834f8a800240342f004e029d9f000123edf3c002608008f900586080b408012af079fa880480802d0700264882e208006850b9c2c8100080756b0015fc80c80819ab100025c80100e9034008a080152501f260800e4c639c00280801993002424801a0805b8702e280805208000f1029b44801401b27400161be4d8008c0800dff0abcb080464c3d7c00084033dc0078080a5970047a48034080080f012dec82c60314b000300800e27017570801c08164a70003d8800c08016691dc7c08066080236b0006e480803c92cc0046080058f01cbd88036b0a53400d8260afc04d6080063d021560801e,
  0x80109300eb8081040805b670034b88076080006b65dc9c80661d79c0027029ac60002a08020ff023244800e080026507aff0804e0ed31c002a0841f4d00008080c4080151f001ba8821c08099d70003c080142d8f48003608007eb69dec48018080267b0063d4804c40470c015c082feeb0002c4801208058d501add8801408afee90000a080b40a82c801d808002f92d715880c629c034000e08cd9e100002080420802f5106ff7c803a0801d7d0a6cf88038086d603000038809008218ab00083881140460700102080aa59006364803023e484001e0800bb705bbd080280800293068100801e01d6dc00d4bf261c000c08007611f1a6481e608185f50005c882b0178b480006100000b08000fb38d62500060800067038f40802a082c99f000114803808055790005d480640802f1100c66c802a080023b009420800e2e44f400280802a0100894c8054084024d00006c804a0801a6b004b088132083d2830005e480a008040b101497c801e,
  0x800463047708801008000970464e8810e0240e40026032cf0004e08000fb803464803c08004b13bd36480480801bd10224cc803c186de4000c08004e1885b5c80180813d9300016480400805399009f848030080085300d7dc80300801391025b9c81a60800529d0444080480822963000430801203b204004e098496f000010807804fa800022080931f00b73c806008054d1001c2c80420719b800a808070e5000c48803225949c00a0820d6400440813339000c44801c08019c71a85fc80a2080008b0800373091501059629156c00be0d7898000e0801b3b008f2c80461e19b0003605f124000651eb3800600802807000e88807208019a3066f24804e08000b50225a8801403d210000c085512d00009880100800dc949162880540804a45023b50805667b43400b2080161b16b42081ee089c2c000c08023f300070c80420800bcf08699880040b8c20000e088947d00007c801801a9cc00ca,
  0x80fb170004e080020800397050fcc8148c34674008402124c00560802e9702e0b8801c080483d046da0801e0807ced00ae8480b40804fd90003cc801e08003ad0dbc00801abf6a04004e020b30006a09bb44000c08023f9003a5c805a08031db0095108026080cb3b00117483c60b0b180244085c2c7000090801208003d1080043f0094150056080055d075020807008004c1088680801e0807d0900369c803e080058f012f58823808237830006188050032de8017e30f7440050080042d00998c800c94df9c001c08035330012b4803c080032901d28c802a0801cb700570080360803d75009b0480a208018d9002c1080c8185ec000640275880008080c91f00053880060801fbb1021cc801208065ff009c98803c08280970002c0802a08012b500db5c800a080297503355880902cd3180110058228002809b3e801c408053ab003940822ca631580336080062314b2fc805a08019990513d8800211bedc0006,
  0x80154100ea74817e08008510031808296056bdc0268080001f08001190c3f3d000c9a93d400324b111800341789e000b00801dd70053c0804008011fb0095408014080540d0201f88010259608020c080044904ee20807c084158d0002b880ec0803e0f01b5f080060a294ab000014806c08017c900d834806404abec001808000490345b4801a08013d5109b808048081314d000af080040908563000018802c88e49000040801fff000cd8809c13d910001408022f70068a88118080009d019b488212080061f0909c482ca08002a1018dc0802808001e71bfa50800c08001f31c105880b408261df0007b0800608030fd006324802c7af5f4001c62b11c002a0801f97007c80804e080025fb4b09480200804b25005b6c802838a96c0170103dfc0190bec014014062443400c6237b4800900802653002498821608001c105a3ec8078c6967400520c14580018abc858006208063d9007ff4800a,
  0x814e1b0012588022022dc400305bdd6c003001b9e4001a81cbb0000ab00484007e08009a3002ee080a808011a50037b0803e0800bfb0400c4802a426700004e0c3884001608002f502cb08807e0800b472049fc80860804c0100b290801204f6b4001608000e5080031d037c21005a01f08c00200802be70380e480880809793009dbc80b4080064d63e7b480fe080908b001778813c0801aff021c00855219686c00063cc630001402de08000408004cf004e6080b00800095327a408004080044f0747188014885010005a11da6c002a02f5e80004080074b002880804add948c00d2083d33900012880ee0800199080026502063501166461c00010080035518b220808a4d7c6c00320800137018508806a07b27c00420804109004170801a04b4c400d008035090044f48024086c317000084801a56bd000048080228500385080844cb63800d2b550bc0024,
  0x8f114100002880040800083060c008030080c395000420801e1db2fc000208093c7009ee0804e0800df30149d480e40800a390033f4801c0803cf1003e0480425bf440012c0801139009c78816e0800049080008b25cca5005c325cc40094080007f0492b481220800035055d48806c08019990010d0801608002c503447c80120800d870011408162080074f1307ac81a002f084034e08000a7020960803c08591d90000e8801c2a04b0000c15d3c8000e0807a4b0063bc806401c8e4001a0f36400054396ec8007e082188f000ff4802808000d30392f4801e075090002c0b5946100000880040800b8d006d50802468101800720864981000264801a0800d69004af080c008004810315b08022080069d2ceb0c801208003b915712880480fd7580044081415b001e1080164b27e401341c0024013c5e128c02a811234c022c0805a0100162c82e41cf66c000408a81cf00009c801a04e7b80018,
  0x405cc005c11d83c00120806ceb0088108084080067f17b56883c0080c56b004e8880227a3cac03181500540026080006b0457288022023fac001a03f31000a02b5990001a08010fd0753ec807208027170829a880821123a400140832b6700098c8046081619f0025208018082da7b0008d0805a01ac4c00b60309b0000a080003d93a704806c1c35840048080267b003fb48006070d28005a08003550300fc8032080060d018a108022123f2400b0425324003054dfcc000a041b08000c08058bd00258080542cb54800240800083029c70801402ec48010c08008690ddd90814a30105c000e05a9e000120803eff046c1c808a0800f07139298801817ca68001c0803e05005a00840a080037700f094838a080059516c678804604b99c00080902ed700001c8036023d1000640801645017178806608006d3dbdc5c800e0800425008720800c,
  0x26ff300072032944003a080035f004218802a56f73c002001c4d4004c135eac008a0875faf0000d88074080146f000d90802208035bf007434800c03a67400148c594c0046052f80005008001d30a9ba08028080003d2177d0800241c86c00340819457000174801e08f11d70000188060080005308002870ed829003207c2f40076929bf800de1455b4006e0804f81007e4080ae16e6ac04de0802cef000e88802c081ce470001d0801208036e301f364804e08000a70a02d080966e34bc00300800fd10013f4800c44a99400303325b4002e0a9110005608041930003ac806c1b2ee400281d5a94003c2df39c000e029858002a034eac001c7aa2ac01aa08830800060800a7f04bc0c802403834c00cc0800061148e2480b408009ef0c642c806263a9300028080006504fe00800608001af06954c801a0800397004b40803a,
  0x53934025a58c6b8037e1703ec0198080e13100604480120804b590048088078080017f00a5288018037b58000ac9cccc00421682d0000c080051b0b0688803c0917a00078080476f002790800c020a1800140800653dd5e10805407d2d8004608008c302175c802408005176b130c800e08100800342e1850005a080006539caec80800817f210005cc827c0343940306080ed2f00419880d6080013308002e707fe85000608001b1363b4080a499ab68003a080038f00d2b4800e087208900005880c408130d90001e0815e0800e950076fc803a31f350009008019810075908042d35e340066080002f07b840800e080089b001e2c804c08001e702385c803c0800d850267b48020080df550007ac805a08012af0101208048875e30000a080033b01b804800e058360002e080e2d300345c806c080364d00839483c2028a98002e080184d016a94803e02885003701d307000b0,
  0xc041240222080066500425080280bafc0005408025d90010c8800e0800e1701693c801e087b46f00004081d8085058d00009080ce0800af30018c4801603d2d800420800b9b8e7a3c801e1e0888002c08180550001f0805208088850002ac802608005151e4340801c05ad9800fc080083301fe90802008032170010d0805eba1584016ea30ff8001a080b56f000a648172080090700b9a08338080035500c43080280804c730003608026bea5cc002e328e1800320815e510003dc80241580a4008a0801a7b184648808202604c009208000c707ae30801e32b8ac018a0805cbf005580800c5f67a8000e0803d19005df4800c1ce1ac0016041b38012008000c114d40880840824f53000cc081e22dc6ec0058ba0e940066080079f086280803808139d500037080280800f5b0012c080020805db90010fc802a0d0aa80024080291108872080040800167037638801a88cafc001c,
  0x801105009f2480181343ac004e0800029080010d063dc900b4080dfc30006c08038112d900016080139112c384800e08021fb00d898800408001f79d8a8080020802cff004c54803c97eb54000408079b700f87c80180802b6f01653c804208016e500ae1880360d91dc0050616ef40010099a8ab00000c809007436400a4080de3b000124803a080019108003cb01be410044172e9805160809e3300017c809a325e1800300ae6d80030603df8005c0270a0003008000bf016a80803a05b29c01100839b3300042480180801a2f01b104801209423800302069f8001cc1e600001808077ef000b708042081875d00042c803c0bfa6c002003a73c02e8019e2c001008001a58a3dec8012073f80003214ffec006a050e68004e080765500024c8048392f940044080164f000b4481c2196330016e288e3c00524b6f90005c12e2580042,
  0x8db04d00006c800608002b30053e880321dc2fc002a0801459010eb0801c96bfb80072410a9c03f00dd21400120800223045ab082c46224b801140800065080006b0285c10006080285d04851c8050afcf6c00400807c49010e9c802612f358005a05caa40016032cb8000e19e65c003608000c101fba0806408e04ef000048804e0800a7b95b35c800e873ee0002e0d391400962942580044080142f0052f080063ad834004608384a1000048801808718150000a880060802849013cbc80264c895000240802353000d188042080011928b4cc802417e3b4002a080009d03f5788052071fdc0044080115f1ba81c803408335470002ac80500c992c002402f65c001c0bdf0c0038092494001808028f702564c800617bf2800720801a7d00139482f408016ed0039dc864e08009a303878080185ff1b0005a08002390084c4801c086f83b00003c8078,
  0x3da900008a080011912b1748010d06d6400300eaf0c00203d3c6c019808071fb015b3c80a808001f70093bc83887f72d4010209cc855000018800c08064f10055808026080017f6ae21481020800bf500221080940a5678007801dd1800900822aed000138806202a1fc003408005fb0040a480661bd2000104084ad1f000088804c1000025c8e56080020801241000d6c8046080004f1896f0800c08071210058c88036034e0c005008001d300b97480ba0808af501073880a8080139136ecd881a20805e4900189c80aa0b76b002a0dde3f002b8060820004008005ab00bbe08038080416b02e9308078081b2db0001c0803408ad305000078806c48018000b408000c50296888002080092542ccdc800c08000df0800565021555006a0339a8000608053fb0012e480186ae8940038081ebe70000c480643a42a4002408a079300003c8012025db8001e0801d9500129c804208722ab000048805a,
  0x80064707794c809e0801b7f0013b8802a0f7edc02ca1403e001142d7b68001c0800223015a80803c0803c3500d5a88062080047f08fa5c80220800599106e0080180800f0b0c46b080fc08000e301885880840800047080014b0659d1001a080340f002d4c802a86da580076080605f000c9c80202be10c0070ca2cb40008c0a5bc00720a90977000008800a08005d500624c803c080005308000974f9d1d009c0806a8d01a7fc80a208000ad0180c081be02f0cc016c03f33c030208032a706c7b8812c0dcc10005208003f500cfb480aa0816505001958805e7bc6fc00022d999800040800301123c3080060820c210003fc8066258588001e55fa1c00425e1d78005408000f102bb3080300803bad004290803008033ad017670802c266f08001211d3d40004080c9d900084c806002a9cc004444101c0004080348b00a68c806602ba10004e08215f500048c806c08003130d947c815e,
  0x80156b00f9508052080028300ecdc801203532800b608002e703f40c80585385b40056080442901cd80800408017950067f88008247138006c08593a10000708004abd698000c0644700018080076dbc1cc080741e3cf801ae05556c001a708a2801c00801ac900a42880ae085974002a2f74380050080903b000278802408019ed0241d0808a0aa20c001002741400146a6e1c0004080d58b005d3c804a0800b8d0ce5d880dc0804705008d0084681844d000320802135014fb480a00800bfb1dde04800e026e70002e401e7400c8080332b00125c8046080020983d498804e0696fc005436a46400a808001190eccac8020cd943c002a51bab0006a1e73140012080037713354880b6080074b0030ac8018080298f0023ec801e0800443341600804c08945eb00007880081b095800ae1c9f0c001e080188f003140814a027ff40214,
  0x8072cb001690800c0801ba702771880dc0331800384031038018e09daec00360389900078961a0000100800e09012360800c0804d29005118801208008053bc9f4803c08037750239ac800608007c996d1a08038080c30700019080ac080223101c758805608148a90003f4803608088510052c0806012f68000724f5b74008a0800287080048b0139e9021a08000e501218c803c2574b4007e5fc46000740800043085a48808a2d74ec000453dbdc008a37ec18014c0a4e300010080023301ecf0803e080050b012fac800a365880003e367364005808005fb03807c80540401f400d2152f2803240800fbb4b50408032082b7c50004e4802a0fad98003aaccc14003208078e500061080184a8c00002a0800cc7028f34801008fb15500003c801e061cb000ae0808acb00045c809e1bc41800b2b4288c04c4734a4c003008044bd04f65480ae,
  0x80013900ed18804a24fe240298080136708f01c818208002dd0954808006091e4cb00002c801c08193790000cc803c080249b00417c802a296cd000620800277092c8c804e080acaf000b90801c08197cf000198803c080006d080023b17d1e1004208018850011ac80787c03a40060082de750008ac803c0df9440008b3de8c000c08001a5953774807c0800265012c9c8242c338f000b2080010d022b3c80021c3028009408008bd7ed380804e08008a50048848020d2553c0048060d3c00e40560cc001e1782700438080184316ada0801e735c4401203338d4000608001010dadc8801c0da760000c047688006008010af223ff8800cdd9490001e080022300b94c8012080ffd9002670800c080183b1776a880e430b010005408019b501a53881020828dad0003e4828810000291390d4803e080cbd50025888084188d1000044ea3f8005c03b8300018077c800018,
  0x76b380000a080069d0103ec80120800c910058688078080db310005588002a6291c0064080009d08000bf06f415020c08304ab0007348088080082907c59c802a0bca9000080203000058365730004201f524009008000e5367ee480200803749065b6c803a028ea80018080036d05ff588050084776d000058803a080013d016ddc802008013d500398c803008003c76b5634809408002090b4d2c80022bc2f8007608001eb029ea480201c0bc4048c52c5bc001e0800f0d00194880882230080002083f10f0001b48016080035f0832688024c977a0003c080002f1734788048080013d01b6d8804e1e396c005c04e0bc00700800fd102cba48140c72f940022080051103c1208036081db610001bc809e0526e800c00802e010100a8806608bbe2900002c807e0507d000d683bb5400ea080050900f090808601a4c4001c08005ad02fe2c802c8e0d6c0004a384a40042,
  0x75350c00220810c3d00010880140805147000a60808808020c50b073081e8079a800250080172305d7208024031a8800081aac88000c0b2610000c0622d8000a56c52c002a0863337000030807e5099ac006c0fb5ec00d203418800660801a2f000bf4803c0800c0b08e38c8054081680d00207c80500813fdb000cf480f60800d0f0d1600803006dea0006a2db64c013404bc64022e0455380234087b03d00002080ee08010e7001044805a080067f080af080300797700032082573f00053c801c6c86c400560800dc71163c8820401a4a000720801cf9070444802e080013707116080447be9c8002a080477100c184804eb907c80064043aa0002a1298dc002a819e880006081da230015b480421a2668001e4571ac004a6ee6a8012c074c8003ee0829fe9000aec8008169d14005208018c10010b08038,
  0x7c337002380800e4b001140842008003a9029a0081c415d718000a0f6f54001e0803e33058098800cb6985000120800e950012fc801408571d5000064801c0802a0103c804806805e304003a083acdb00007880440506c000180e04d0006c02a698004e08001f3122084808402b17401c6082fc95000108809c06e190000e0810751005a5c801e0800c8900347880f401bed0003c45e23800aa0d89d400482c608c0034080110b008b148020031d8c0030384784007608001e702db40818808002cf029ad0801c0801511000e88822813042800426d30d400367206480008080063d0095388084088d2a1000020800c084c17d000148821c080e43b003c1081de080061700696c802a029c400036089cab100006c80200800b15c463dc80280800779156d1480fc080023308007f70088450074080017b01ce5c802a036a1000ac08008dd001968809e080353301a20c8018,
  0x80266f088e9c803e0800bcb01b170805e080021d08002830190a5000e0800281058168800408018c70118b0801a089955f00002c801e0800599234d4080220807eeb00033c80480934e8100002480900800463008d9c806608000df04e48080980800db70523708148080214f00a140800e0849c8d00010c804e0800853001d98801608005030106a4801209532800780803aa501fae8801208000b5080015d32e77d0066080485b002cb8800808014cb01f658800c080177b08bf3080460e6124003c08007d316e74481fa08123fb00036882d40803cf103c7b08002080410b000674800408008ef0096e480680802e3900281c801e0800b3f0051f8801c080004f03354080300322e0000c08000657841288086086b34004e080112723a26080a6082113700036c802448b79c0074059fec00a8d05be4000c0616ac003a0800815002958800c08223000120803f41001e54801a081095b00279880060800c5b07e07c8052668c2800244c836001e008020630007208038,
  0x80050905eb6080060801f990830c4803ca5788403721d58a8004a4ddd4c04d208003c70085808020080017b016e40805407b968001e02c4ec002208065f3012588800204c43c0004068454006267c658000a08016f7000d2c81043e6594003012a69c001e03f4d0000a08004a90068c480620b6938001634bbc40032c5c768002a023344000c0800d2b1f33f4800a08006471085b880380807c49000208800c08145150018a0801e08113330016fc800a08013070e4f90802411a01800142307200042029ee400580801aab012dbc80320803e1d0434f88024082148d00098080fa08009e307188c80c80827661000b24803c0804625003b84801608004690a1fb8800e0e0ef4002202f1d8000e22aa8c008e080059301e0c08056080017f2f597c808a0ca10000660800bc30b05f4816808016bd119dc4827017801c0006285e380436,
  0x80509f003b48802842ec28004a080843b00e8fc8052080089f2be300800e038b7c00b40577cc01260801dc500125080400800607006ed08032172dec000a0821d550004f880120800c2500e40c804408005b3004cfc800408150910005ac800208023f90311808064a2d8d800686d1ea800a00801541015318805008056ff00f5a8800a08038cf02daec800604a0e8001e02d11400ce0a1bd000047bdb78015002014804460e950402b20754d8009a0d13c40002080a1a500334080120fd61c00364df650000a080a3ff003b9480e40800335029874800c2d0e0400120d59a8000c0800199042480802a0a0cd40026100001162b460810e26ed0c005202b0e0005a4608e4001408001d33b407c800408008f500414c805a0816efd000f48803c0ba030003e08020330010cc804608009f50057a8808c461db000c009ebe4f0000108028,
  0x8369d100030080141b0d48000a04c9d400200807f63001c3480c60802239001d7881ba0800df3011a6c81b808004931c1e34801612ceb8003008000c108001d3013039006e08004630067fc80660801a8701f8e0807608015430369fc80269181580066081e35300010480120261980004022350000205aac4004e0261d000ba080793f00e44482fa0804739000988803408017a513ecc0800c08003c77e1308807e0c2844002a0800c2f6d90c880124df1fc003001c29c00504597cc03520804d6b000d50801e0800f3114f0c480360800251475db88038080064d00afe88054074530004808000b307c1c0806a080144d002724802a08d348003e69e1ac0042028f28001c0831b310002a08050182ec0000441f4a800200fa5980022080059904da248018080074f0081e480600348e4002a0937b000020f9514006a6991080194080020b014bf08534,
  0x8001670bcaa0807008000b52565c081f40800935018808828e0800fb320341480ee1160a000669570e4000e801ed8000c0847d370000a080d0080118d1a88c0814617d6dc0058068994003008001a30a026c80088ad6dc003401e30c00320805a5b00192880fa08ec8af00003c802a081abcd00048080620809e9500c5bc8054085af8500010c80720801981002290800a080046901c80c8014083a62100023c80880800a130023348014965854006402382c017a08006830de0008584390088009408002a1080047f0056110024080403f02536880060801241001ca4806e080d0690003a0803008581ff000040805808089270002d0803e02a4dc001e0802173001f488010ddb1b801e608005fb00c08480b008004fd1ac1748028080011b080015d2be775000e70e9200030080246b003dc0804c39c5b80020080038f0800551004179005e2ab4b4001a0800199080026b009179002207212c008602120800720805a7f00069480e2,
  0x80063d00357c802a080069d00ade88012080004f0f39848158163b1401fe0825ca50000f8800a081087300063c800c260064008a086d6bb0000488008080028106ba58806408120d7002fd08032107c3c002a0804ac300081881ec08005bf011fc08004081af65001548800c09c3600026088efab00001c803408006d323b3748012080bd9500088880060800cbb053b8c804235ca7800aa01bd64000a08046e5010d10801e080013708002d703aaad0080c26aac021608007e15deea880e4080085f112a6084c808025ab0009d0803a0802519015c3c805a096e0dd000018802a0800ce36a8354808c080092528cec48004080002b0800107689fdd00480800f2500e8bc806c0800a8100d314801e08006ad034bf0801a080aee300196c80580801c2b0f009c807815960c003208042530017f8804c5a8d00001808b09d5000090800808007d324be40803008007eb003c20804c0802753007368805408038dd007aa0805c0813091000ed88028080b91d0045d8801e0838e1b0000b4809e,
  0x80093500c73c8010b0f124001213dd900078713fa00026080018d04e94480520800133042030801e080e23d0000fc815e24aac800526d952400140803f0d000ee4801c0800b2925433481523fd4f002260817ef90000b4800e080a00d007678815409108000f008007570149a08158298a30009c0851c91000058809a080655701c95c80a208007ed0e9ac080200800305041e00800a081f607000714808c310144002808008ad02e794805018d4fc00100806b05000f5481040800d2100289c80be0b274000180800409094b9080201ac35000960803d0d00326c81a204e7e001be0800f17002ec4828e080f779000598800c080164f2001508046080015b011e44800808001df5cd5bc805208049450047d0801e08001a3080023901a7b5001e083c4810000a880180cbbf800fc02b6b0005a082984900021c806e080149f00c940802a081c4fb0000c48066217520012c0800ab5006da8840e0844e6d00007c8010,
  0x8032ed053dc08014a26fc80088086fdc30001f880680b4fe8006a081738300078c80ae08556ed0001988084319e0000ba01e5dc02660254c0028e082b8ad0000ec814403d42400120800883002558800a085b9c00360802f4d006198801261d5740056da403800820823ecf00080480061684080008446f9800940800047169c20806808219790001308012700fcc002e080478700501080a401b208014a08053f300122c8064082f141000204801a0f483800460806ae700068481400805ffb00096480e808003b300765c81022265d801b208038d5002524824c0804e9502a724803676a8f0005a08004690084dc800601a59003ba08006d900476c80220801223006ca8800c044ca000022181dc002a1046d8000a0804393013d04802c026d7400220801d7b000918801e081144008a076098006c08001b7118170804208000a3016e24802c,
  0x2ade000302cc040002a08017e90dd1cc806c2c084402060814b8500014881aa03ac0c006a08000257b98a080360c35ac004a08003e500d2e081b0080d70900028082461234fc01c808e59b500001c80048e9e9c0002080034700a1c8803c156460001cb77ea80012340b84000208000c501da80800a0988bc005a02542800a80802cff001ab8801e08013df04176c800c08247030005f480605ecf44001a0ce1e0001e250f0400880ceff4011a0801bd90046e0801a02587c00a0049164002a08005775c19a88530080134303beb8802803fb28001a0962de100002c80b808c0ff700005481b2080044f1de760802a01c7fc00580bcf1c001a080016749d9a880040803ab7046020802008fe113000020809c2773d80028080051b05d6d8800e02ca2c00400bb85400e60290300024046b88006a080025111934c802a,
  0xa7e8c002c0805afd0012dc80dc08834a900011482e20379b0002c080582b009bf880ae0a92ac002808004b100cd4480180802185055f2c80840800d13001f748014080972b0071148010080006108005b305b91500960925e0002a080077917763c80c60daac0000c08006f1002b688002158624003067adac004e1b2218001e080183b000c9480845237b40006080236b0184d8800c08187610026c0801c1408c800aa918604009a08001d3016e008182b041fc04500836c2b00019482760800f43001870805a4e763c0016194c7000500800aab0034f0802806d9e00054080028d28fd88803e05bc84000c8f4ac40034080006705e2e4806eb8d7a000405837a0000c380000388a0b8800c030270000c08046810010f88012775fd400204a74f400061491c8002208791bf000084806c0e02bc00200757b4006a08001f3009948800c,
  0x47774038ead917800ba06bc94002408012c100216c8096080044f2c70008012989a0c000617df300074080fb7d0001a8807e04d9cc0030081f2350009dc8208086876500005480561659100072080fe7b0022548018080478901d404812c0cdb1db000004802808001bb0091a480300800617002a6c801e15358800320816307000f648034c2f8ec0206080142f0ae56080d008002a5007e00808c080006b02b298828e03cf7c00e8022a7c003602edd0005c080b309000c58801c0801ce10146a08006080048b006d8c800e0801e71000d78805e113364016e0800133080017f013da10020349360003a08025bd06aa1c8006080008302cfa080361e37740032080166f002b30814a33526c001008893f9000054804203bcb800a408b3f003240843673000128805a0800a4900ac3480060801fe1001468802208000ad08000d34d9995006004686c00540804dfb03ab6c800208003ad02a008803a,
  0x800b6f0013b0800e08000ef080026504d08d008a080205f002240802e080118329f79c800224b8a000640805147010ab8805a0801ead02b854801e024b58000c4d7a50002001a330001806e360016e08003a902585c80a808083570001dc801c0806f8f00819c801e023280005c65d848003a96189c00e0020d340010080099b07af1c84ec08003ad5502e4800c0807beb00054c80020804bbb0042808006094b7a1000014800a0800af30f7620803c08014a1086268800808004cd08009ef002f790010080014b09e898803c080060d53acc0807447880800c6068ee400600849fab00004c812008011a50024bc804c01e7a4007e1378f80008025d68001c080373f000c3080080800209143920801008001cd0174c08012080064901440c8084080041b06f9cc801e080657d0017b880140801f0f0013d080300c851000f612eefc0016080609d008a488030045978002408010f101be10801e082ef8700024c81e8,
  0x8195a1000ad080240800a5703a898803c08003350800373005bd1006c0faf5802ec0800b3f026ac08008a6d4b0000a2d20c4002a080094f26e9688048122bf800600801d69007248800e0800af100d49c80420803c350005d8801e0aef0400700800e3b007b0c80660e0bb001ca080242900580c8004083aa8100032480260826d790008f88006080107b001544802a2a4388003008002a50816b8804c1c893001fa9f2a2c037e08049d30007c080280800949002eb08018081251d000cc0800c13e9a80018021288000802ebe80082081f6eb0001d4804408128dd0007e481d803a6bc002444579400900807b170002ac800203b0c0003c72b558001c087f91b00009080080800b15404c0080346a58580006080195b24bf3480321f5d1800ae02dff40250cac79402340acf12900000c803c0801a1100d4dc8324122a240008a9467400729b75900010,
  0x1261f400240815daf0006a480402de244025408045530027c480d6953718004e080006d08000e902d78d007e5a64e0002c08020fb0f30388118080050901e6a8800808040b70007a8803a08039a700ac8c8024083d0d90005c48008081e167000ac4806c3f76040064080e73d0009248026025810005208c5c9900003c801416709c0534b2c544006a08001eb026bf8800608004c702b44c807e02b980003602add40032056cf0001808c75cd000080809608019a3000b8c800c080534700143c81720801f9d03ff4880bc08034d3004be08046797334003c080115f196ddc809819a30c001808b1a9f0000bc804009e85c0042080ebfd000738802c08013ed19d1a0801e878d44004c8a3d5c00b008041e7004f24809a0800905058a58813e02e9d4000c08003d1008664804a01def000be430f5c031a0803983001ee080161cb3b400440e8d0c003c08cbafb0000448042,
  0x8021fb00082c801c080031d9513fc805c0d1854005227a8c00026032894004e08125d7000578814205a2c40014d63874004e080006703bbf0800a0857f2900003c80200327f4004c089326900009c807e0801c130015788024080011513bd2080a808062530023708050a9e35000ac080103f1fa568800c03438000320814a1d0000f4800608349bb0000d0805201a61c004a08012af05966885380800035066cd880840801b6b0a01a08008080020b008930805808002cf080065b0057610078080091d639870800202f774004005910c00ce082f62700019080043f1ae800621a7c7c00ba08053ef02b13081c22d6e6c00340802e0d09bdfc803c080374502d564801201aef8004a080030101f81c80060804d65002d888046382344002008005570123048022ad1b88010803700800360801a2300114c80020801ead010648804c08009fdb6580084741704a8004a0cd95ff0000048078,
  0x8002d7159e48807808005d10086a88016084db6f0000548050b45c24007202e1780006080010d080024b0144050006080078d3b09c0803c082591f000118801e0800119013f248004080153701527c801a0ae47000347af8f800c004087800e60805c8900146c813e0a07e003900800133557d80806008095bd0067c0836608000e91f22b4801e184d68000a08006070061bc802a0838f170005d08048080006103d5c08014026d58008a3b828c004e2041a8001c1f971000200437b0003c0806a7b000a78800a0803e2f00128480020800bdd003a608046080202901146c801a653c6000040801e0b051f4880080369e8001c0839cef00015080420d16f4001e07fd70000e0b1ed4002a0213e0001e0abaf4000a0803653000e10803008e4a3f000030806008004fd53d75080060800fad06c084807a0803cc7003910800a0800d3f001f44822208534f1000048847633e104000c,
  0x80076100a02c843e097f80004a306544001e4e5d10000c02ad28007202684c003c08077b900857c801e0802405019c008030082b9870003a0800a054684000c0800a31002e8c8032080035f00733081000800a210b379080083c4700002213740c00563373f000281c98c00054080006b03eb388002056a1400220802dc505d7b080205a8890000c,
]

theorem S0 : RSFrame.seg 52999996000000 52999996997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014410104114414014504104504105115515554555545145545145544545115555155145455145541155555545555155555555545155555555555555155155555555555555555555555545555555555555145155545545515555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999995991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52999996000000 52999997000000 52999996997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014410104114414014504104504105115515554555545145545145544545115555155145455145541155555545555155555555545155555555555555155155555555555555555555555545555555555555145155545545515555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999996 * 1000000 ≤ n → n < 52999997 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999996000000 52999995991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999996 <= b) (hhi : b < 52999997) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999996 52999997 RSData.cov b hb hlo hhi
