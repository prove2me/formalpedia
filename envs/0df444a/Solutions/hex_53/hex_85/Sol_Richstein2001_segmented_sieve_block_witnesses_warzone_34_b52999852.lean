-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999852
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:46.123622+00:00
-- url     : https://prove2.me/submissions/a0d607ba-e90e-410c-91f5-788c9d50453c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999852. Every even n in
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
  0x809efb0001948060055cdc05520893f0001602dabc004246f9e0002408312710004c8801808006790762a88020080112d02e8888160564af8000808001f30800257053549000c080da7d005a80804c08513df000048800e08054b3000634805a02f09800a808017c901ff188046036f9c001e08002cf159000801e200000553160c8030046d940066080007f08001eb10240900300800b2d265c988174626790002c080041b00c9f8805a1c441c0010639bc4003608043b5000d08801a8eac9c0220080010101302c827608004932b4a1883a8205968000c75eb500032080309105c03c80240800a31005054800608000c7341248805a08003131a944480041cc02c0056081fbb30006b080400805a2f002190801408ef471000058802a082cb4f00067c80367ca938003a080026b0615b4802408dafc3000024802c08081b3000ebc801e46646800340802173001710807401eb18006408000c70a32009604,
  0x80151f0188a0803208006d3109a5c801c04440c00b01d399c002e080577d0003d8807e080011b02682c8216080446f0006608164239fd8003c044a20004608002f9013ca4803e080a05b0055e8812008001610397d88036080d09900022480040800ac1105c3c801808001a508982c8030080068518c6e4800e5c2288001c0845f9b0000c0807a19f5bc007208134050013288016167484001eaaa780005a0804d2f005b2c80bc080443b019fe4813c5da83c001a080067f002be8806402a4e0007809051006440b1bc8002e0ba2ac007a0801421001d9880162fef8c0036080045d080048b0037810006084df3900006c813a080068501a300800408278830000a88014cbe0f000240307e8001846d8e8004203d0b40040087050700005480440e926400c60802f050a544080c4035c580080080189d002ca8801008118fd0000d8805408038b7002730807e1a396400e0,
  0x4eee4011808004c1072e348012080f4db005670802402ffb8000e2d5b34002a04d3c80048083abef00038880940ebe6000840f2898002a09d68c006203fb8000a208006852034a480180fb63c000409170400421912800024080042d0289988096125c3400ea711d68012208642d300007482221e3eb000046bfb08001e0800dbd16826481f4080022d095b34818a361a10005c07cc78014422649000a001bb10000c059448000e06eb34001e154a80006a080016102de4c8078042054003603a71000180800b3f08bf20800c080006d077bc8800e20f68c005a01c418004208296870003d48028044afc004e08004090dd6b88038080026b00ce98804608028310d48ec81a00798ec00be0812aff00087080660800923001fd480929b90200004081d13b0003a880b61d0f0c0046,
  0x87dc4d000130802e04c3a400423176d0000203d5c4002e0813991003b70808608c044006408003ad566bec8020080030100d0e4806a080009d0190c881340800ed1057f408214082188f000078802c0c3ec0001c0abc7800060322d4001e39bf4000780e66d0001a0232340012165e98002e41721c0032081ba51000ea8800c080adff001ae0804e0c16105000004811e0889080152033cbc00de08002d7080050b0097a9032e08011c500174c80360800ab564ae208014ba8a58000608041b7050a748022698628010409dd20001c08007570038b880180800ed5572118803c0801a3501f8c0800608175db00012c802608000e50c476880640800269062460802c081a94d000248824603d574026823cc4c0014080094f35a46c801c080013901e114801a0443c800c408000ef1f67108044943078009c080010f024b90824005b810006416dc580032,
  0x314d2405528ccb98010408011a700e330801c13f458000692de040050765c4c003c52a194001e02d2d8000abfb554002c080e14300245c805401c724004e07d3980084100003d06bd4080d01d9520002a068a6c00203518b4001e080046303f8f0802243a334000e6e0f300016072fb4008c092b4dd00002c80302a1774002a03b4880064734cd001020805dc100060c80ec08001af016b4484b608094a500021880420cbc8c000402a75c001a08115eb001c48800ca62770035e080013385a7548068216094003485a46c00140800ab535834c801e273b980028081c70b000bb8804e505d94000c52dd0c003c080002f0766ecc01202ddc800b4042210002008003ad2381b080963c2bac0016080368f00d1e88294080608500489080aa080037704567c80e4680b640102,
  0x4dda1400020800c07006020804e6c163c00fc091534001208313d30000c8801e065fcc0004184b3c0074080048b11ef04800408002f5009f0c802c0804d6b0013ac802ac2099800347543e00002081682b00016480460259b00036083dc150001bc802a0802add001ef0801e03528c000808021e5000acc808e0444a8010802fb6801dc0802c87018920817a5c9f5c002e2b1370011408029ab0074b8806e08f4dfb000014821012ceb403540a11f2b00001480340e127c0020040a8c005e080010f0bc2e0802c0802173013ef8800a0804c67001d94801a0800dff0011008004080635f004638800c080059f031da0804e46eedc00960266b8008a076a340036080035904f2a88044080118d016630800a08195790001ec804e2dae6000de0307ec0002080008b08002b3038b61007c1191d8001408243f7000080808408035170292e8800a1a7e9401d4,
  0x87795900012482b208023f3023a088396020c9c001c0800c5b02ae94801aa1a580009c911b5800180801d4b0dadf88042080038f20b37c8082080193115b67080368314bc0036097a10900001880320dcbac0010080ac8b001e0c800608008cb035fe8800c081248b000b70800608032f9042ef4805c080016101d2f4800a08003b900aed88066afa274002a08000c1080025702c0e9006c3ed240006e080dc310008b4847e02f77800260804c7f0044fc801c0938ac0036080cf3700199880201cbaa8000a080dcc7002cf4806c08284b70005f48026080006166ee0080280894c7b0000f0802a08d982f000024802a0800529019f9880a408006fb0269c0800c0802da1005e8880580802e33012c18806ebaa3b40006082cc05000170804e7c49840154080023302bf74812c08017ff003054823604077800520800c7318bb2c800e080022d3be23880d80802a1d012688801208137e7000cdc80840807d3f00413c803c08007450b1b0c8028,
  0x802cad0007d88024080000d08003f545d301005a34a7c4003c03cd0c005a085969f0000a0800403d698000807094800061c1ad4008e14e920000c080018559db288074084ff81000160802a08045ad000334806c1c8d64002a080970d000e608034080122b001fc880240804cfd001a70803808068c50092c0802e081be1500030c80fe054ef802e8080098f003218803408001b75a627085a21afb4c003a0806bbd00ee98802a080b9890042b4802008022ed01033c800a0802e1f007b30803c0409f800120ea75c003008006c513c734801e08c7a8000c080d2a3006000800808001c910969080280809a610032a0805a08000c544210480020a0d187000008801e028e2c002a08004ff007e38804c0800fb5005dc0800e080099b0231d480300807e01006dac80a6d31a78007a0823f6300006480360819247000808805e080a283000ccc80660839b6f0004b0806803b3c000469bad2c01620801795001b90813a,
  0x206c0002208ba1c0012080103f00898880502ac9f8000c080074f07112080940802c57006a388050156b6800060c58ac0196089574d000060800e602cec0054080019100bf8c806a082f3630001f8805408001eb0800529019c21001e0815b770026c48012080045507e180800c0885e0b0000d8805acd0c14009e087222f00011884c28cd67c0106080004908001191354990014079cc000a208369950003448016080015d080032b0181b1002634e44c0064cf0144006caeae0c003008024af004dac800c099a5c002a02c9b8007a08020e71567b480f01cefdc008208004e11ec9c0802c080d18700459880dc0800373051e7080660aa3ac00ea0801615004cb080080818341000200805810000133da6d080180c996000ae08518a50000cc800208001390277408022080011568900480d20815a57002628810e0b5b8406a2588468000608001e704227c804a029318003c022b20000c,
  0x23694006608021c70033008092029d74006c0805747003b0c802e2798280054080268f003600804a08029d70300f481cc08002ef02cdfc81340dc5dc043c0800e27011ebc81ee20f3a8009c93abe0005808009d90038d0801454aac8003a08001b721447c80620440f00010080378d0019b080260800ce300241c800c0800a970033d480183fa48c0042083674b000058802e0801a35083874816208006170040988006100001fa3ee04802c08034a5010dbc802208004691ba470802c080221b0047d88046080052f00a824808a02d348051eb2b68c0048bc4f1400460808675000d80805008010e70323e081060803df3002cdc80322deb10000408001a50800223008749002a2ad8840002080458f043690801039fb100002195f8c003c2800005426a64808408001bb02cfa4803a08003cb33277880c821afe800f4c0b580009e0819507000134801208006491671a080a20800223009304804e,
  0x815e59002204800608016690123b8800c0800925005260803008000b308001a509628100b2318f540018346f8c00b4080003d231ef48404080006b08001bb04342d01182397cc0014080c6a90006a4816208042970237208054082334b0005988072081494b0000bc80160801c99037c68800e01e2d400b8121f5c0012028b1800a8075348000682176c005408025f90784d4803c08010e700b76c801a085d017000068809c0800373656b70801c33ca38001e10ce24000e082b1d7000080802478de2800a0bda158000e080aba7000f448064080091d02c18481ce08003296f8fb8845e245314000a09c0d800320802c0f07be8c803c1c295c00343a836c00080809931001ebc808e2516e80008145aa80010080cd49001488803607e69c000626e11000183ab5a0004e080003517d0cc80444eac94002808015bb0014f4800c080025100da3480620803dab0034108022,
  0x80006b5788f080643933a8001a0c2f9c000c08006bb006244806a0a6818000e080bd710003bc806a0213d800b0a41e08031e080629b00038c82500800eb70067ec80aa0800c073e525881cc06d5f0007208012af001c14801a080028100a3288058080341903ab4880080f87c800962b00fc008208001b1080037103c169003608001518909c4804e0233a00038cd5350009008002e3117e90802e02ba9400020a2ad00016080017b146c4c8024080155f0413dc80a21e511801040801459007d5084a408053230005f8812c0802593000e3080160800a930021fc814a0803ba7000c30800208004c1058814803093fe2c001608010510309008006080037735946c8024086852b0000fc801208002dd0164e8804e01a07c001402c59c0040234dd401ee080559700164880640805fb30061e08018390ed000120846ee500003c803207aeb8003c0803b7b0034d080120a43740024,
  0x83257500008c801e08a02000580556b000600800455371f10800801e86000c4074d78003c08025cf001f2080b00b15000528161870003a0800c5b0025ec800c15e55c000608024050007f880180d77d800860c27c9d000004801608023f304cef0801412f548002a122c140076080008301f7e8805c0800a7b1141108012431584003627f2000040180000b35b98080500800119025ea0800c080061f329fd880d2060d4c028008004ff09d224803e1abad8002808004630a6a58802a44b71c005a08002a5006570800602808c000c137cdc009cd5e21400064f8b28003008014e7011898806208f9e4002a6cf35000120802f7d00060483fc08059f3013bdc8016081354d00028880423dfca400a20803835024ae08062084da130000f4802e0800115015fc080540807e41000498800212d5a4003a082c03f00006080360802e7f01aa0c8002,
  0xa23dcc01240800f07001524809608001fd00900082900577600216081647500179c8064080686300098480500536d4004e092bf0003008615000664ab3040028d3482c00241a370c002a0853947000078805018bc080124080037704a13080840802cff0a33c880069f4a34001402993c001602467800300800175593e6880140535c0000a0a6eb400080f0f5c000608003b30289d08022080027702477482702bcf5c010e24567005940800b6f0036d8802602b4b40018262d54001c5f0a3c0018080206300bdcc804a45b750001008d69b7000030800e0800c9d0a40a480420800097033b50807c02d97800062dde54000e0800853003b90801e0800f95001ec4809608e8f80048080088303c02880ae094201300002c804c085c51900012c804a0966d9b000010806c080098900b2d881b6a43684005412752c0024,
  0xa3192400180833f890006bc80580800c9106f75c802c0bd806700000482700bab13f00000481740800985008444801c8327c4000601a68800303843a80048492af80024080102107053080360801391025adc804a0801237149bd0800a09e7d8100000c8086097390007802aec0001608001eb0266648120080023b011e7480560800053887de8809608079f700074c802a09856c9000028805208012b304ac94806c19b5f4008c0801b4700f71c846c082f40d0001ec811608004ff004d3080fc12afb800420801aff003ac480460802ea500e838804808010250f3d68800c08009a3239460802002e3a000c608f1499000034800a0804f2d000a80818801c690000a0800047080006b03b82d0024b6727c000c05919c00ba4a43a800140800d0302e2a0807001c980008a179ba400aa0aaab80022a63bfc000872732400540807a0f00183480d808012c100295480dc943a040020,
  0x7b0340036bd1d6000121fb874000a080235100526880440800e8f020c6080340851e750002e8803c08008a5005100803808003294289f0805e0800a85564804801a0800d8b0233e0805a0806bbd0047fc80ac08cc94000e0800c890ec198815c113a4001d4131528033c253ae00306023494003409ed6c000617b9200020087b84700002080100803e2f00cb40801408a98800108866f8002408717170000f0802008085b7001cd0802e0802287013e9c800606d1b8002408000b3a7a6c08066252684000c08011f50342cc80a80807bfd00075c801208083b9010d88801408018eb002e40802a0854575000374803ad6b4380002080d29d004e8c801c080089b053b7480663db9f0003c08002cf007f68804269072c005005014c000a0654c0003c080061720a04881760258bc00120808fd5002eb883362961c401f008001a505801480244c857c002c,
  0x4035d8001202088c001408b3c6b0000148048080bcf3008734801c0800fbb48bfac80e016dbc40006086757100002880780633f8008e0f215401700f05b400dc3d5c840270057ffc01340801e2f002354804208240d900017880ae0800dab003614803c01bb4402e0080040f00843c801e236d780020080096b1911f880280fb1a8001408000490cb3e0801e0c47d4004e0ae5c800180800a7f062558800a080346900084c80203f2f6c006008003f100d5d4801e080ce7d0005c8803408000f102eaa080120803a150026348020080094f06e11c80280805a17019434801e091af31000030815c23a70803d474707000ee08002e700a8248006080bae30006d880680800089092b18807e74685400ee080059f0571808062081207900116c806608096a1000a9080240806553000ab8803422b3c0002a080060d03179480240812f91002d2480d208004ff76aa008048080169f000ff08032,
  0x247c44002c095fbc002a080cd3d003f98840e08017c902c8cc80040c11040002080080f005300809a081bd010001448006306840001e08000fb24261c801875a1f4002c0802fa5007a74802839bf7c00c6041be0006208013c30049248010082b847000984801a52c08800760f7344002a7566d8002608007bb0fe7ec804c08062dd003594806c082e25300057c8002034ce8004c080006d4038f0804e116d3c001808027c50094a4800605bb1800320988ebb00001c80540800a8b15716c8012066b4800160800fb313dff4825e087634b00018085e808277d90000f08026b7fe5c0064080092b52677c804a0905a8002a0801615002d748018ce13d4000608002d707eda88024080067f2c33f0802a0800a3d01666c800c4286d40010080095f0077c4806c23210400aa080327b000548801008003014227d8801a0238ac000c08010391568d480061898000004,
  0x8032f905a0908074080746b001b5880d00800557830b38801a08c77400060800515006928800a05321400300800d850de4448068cacd84007e6ece780064073c2000b0080dac30005808024080380b00192880340966f000ce10e82c0070080052702f0948020361a8400127d09b0001c0800029080025912b209003e13b1cc000c01edb400b2080048b022740834808000b50800137325231042e0815edb0010cc801208092710001f08016081c08b000474803e08005032075688016946d0400c208030a90004a880783b6a6800fc080017f9ab230803408003711c96c880060813fdb000114802401e48c001208009711cd73080060825b9b00018c80b4074d54002008001eb032cbc80223a98d80026080762d011d748006080040f4a11c08024080f7310000f881b61ea96c0064086db53000024800c080a463007194800608113810010e08080105020002a094efc700001484140344740028,
  0x776ac006608001330133508102081773500192c81520800b6501ba58800c08574b70001f0801297552c004608000df0547e082e88efd700074038e28002a0ddddc004634cab8003e3f5e7c0028082c98300041480620800683002cc8801c087000003c3c6f18007272fe1c001806aefc001a17fbc00018704bf000c408044510192d880ea080031d008ab4853c056e04003619d6f0001208022bd014f3c801c0855c37000054800c0807e9b003b4c800e08007bb01f940804666a2cc0008080251300061c801c6df86c00780800bb75cc754800c0802e0d001fbc809e08a7a8b0000288064080253d00636081e2038714008402826400ee07234800a2027624001e082e9c900019880240800ffd00e1f080443cc928003436f600001808034d300081080c807214004720804fa500d11c810a0a28d8001e081eadb0000ac802e,
  0x800ed5006e94805a258090004e0300cc00120800cb520a3f080180800ef903a68080600828c0005a025404022415e624002e0800ce300385880060800a49001a04808cc9043c00d608045530042d88090080046301870880b0084396f0000e88018080410b000428804cd0c83000380804d33000320800c080cfcd000158807008021f5003498802603bffc001c080083f09a86c80480e7bf4000c0804ea10030e481220802bcd00170884e6080613900e51c80720802275044b48805208011ef104d5480300800859267ef4805002081c00fa5ee81000da0396ac00163495f0009808009eb003fa0806008478450000a080c608007570b5f6c8024706114002261c818000c0800aa92afb70801808000e501cb0080440856b7900008880420800d55006f1c802e08016e10145f880180800eb1054c48803c0263d000cc0800dd302ad6883a4080004908000a316f311000408023290b29c880020807577003d048034,
  0xb0ded400940b7504002a080556f000bb880200800b3f32db08822619feb400f008023090014f4801e080158f23f8e0802a08070a50136ec80240800a5720f4cc803206932000840a0b28000c633ac0003009e1e0001c047a18003c0801105191e50800c18d3f80042da865c022208001eb276bd0816e08003c70b8efc800e2afa1800181dbbf800063a3eec00b40f0d4c005406174403de0aee3000de01edac000408000df029094804a126688006a0804e5f0362ac80381e080c00048e70ac004a080e917001508804608b4940042080035907fea8800803f8080016080213503dcec80a87be1e4001e029dc00026197ecc0096b87ba802c818e2f800422d3a440038080202d0f7994805e08070bb009d68802a75dd34003608041cb000dc8806e1dc2c4002eb086500036,
  0x17f72c00d808251650001fc818c0803d73068894837c080577d001104803e08015170257c8806008010a30993688004028da00012087b00d00002481822fccf8025008000d304b618807808069170071e8807204c92c00140800c0b003b8480a6bf1f30005c502e08003c185c200006081af170000bc805a0803841008ae0803628c804002a105be0000a0802e25000a5c801470e1f4001c08043a50004a48066080008b08000c58c4d21001a08013af01410480040803db5041214802608033a30006c88142065fc4010a0238c000ca0828de10001bc80fc080860f003bdc80f81f6f34020e02c4d8037a0800065264e14804c080003b0951fc8006aa0cd0005005b45000540808641009ae88006020954003609c1f000580801a2f000ba08008080017b064c30801c01f758000c65d9c00008080280d007c30805e53538c004815ff0c0008029f2400a8,
  0x80900d009bc0802a080089f002d64801806dfac0040582b4c02d02bda3c02de08d76000b257b55c003208009a903ad188030080009508001990b9ae9002208011a5020244805c057374004c066bac002a08052150005d080140826c390000b8802a029cec004e0800e1746b1b880940805b010195f0802a080269b086d0c8008a84d14003608003370679c080d808004c13a27d080780800f7f041aa0811808005290827d080680803413002ea080b223f36400b6947170000a080091d003dbc8060347e5c00fe6009800280080041b008280826a080006d0275ac809c04df7c00c8080022d0ddec4800a08056ff0003308038080109d01b3e08018080416b0003d0800c01b7d8003a03b28c002caf86a4006402df0c009c086fa7500017480540804111000c54801a080955700047080360a9084002eb43828009219946c00580800e0904170c800c0b982c002c,
  0xac0fc80048097ab8000208002c5054694800a080005966384080480520b0001408030b90007e880423d2fd400400800fb30054fc806eaa79580090081f9db000218801e09f00400b403c82c003408028f704c464800e096a60001e0800ad908c674804c0800101023e7480780801e250015548444080039700621c80020806607001970806c03c6e8001e0dea0400820800233396588807e11303403180800c5b00369c8186080296901fa40800e2417cc006c0821df300007c8030363544001207a3a800361396f4000c067d0c002408b9ab3000014802208008bd01f2a8801e080040905199c80380c439c0012080c11900189880ae8c1c1400a008002f50a78a4801a1d0108000c08000a364fa0080120a30cc001878a69c01b40803cb50006e4808cb3bae40214b52444000c08002bd55cbcc800604f6e0004808001a5008d908008,
  0x80026b4898b8804e08122b300030c804a0800dc930e8a8801004cc9800a80be788003206c86c0022063de0005c0811e3d000418808a35953c04020800bdd37efd0823408bd6fd000058806a080008305f13c8032168c100004080fb1b0001c880d8036108000246aa6400460803e2305a7f8804408005c9003c20802a04888c001c084600d00006c80a20800b51005cd08084080130d1064288008080004f080017b09c8d900160859a9b00006c808008054410076fc80660bb7c0004e08003772e3b14807008005955ec9a4800c4e4194000e15ba70000a022e3c003e078a00005e10391400ae90d998006e080038f00617c802a0800dff6815c880160801ac901cc74803c0800a1f005c7c808a0802ff9048300801e080260b0cfe7c8096082fc80030080673100f2b88078080974900ab7881c4080006b080024b041b4100e8080009701ad9080f0082770010a0809fdf0044e483160854da900003080b4,
  0x39f54000e0800223104fd8802a0800fad02951c802408394fd000104802208017cb011208809e080033b237e3c80161000067197700805a080279b0296ac804edbddd000021852e4016e10a7700156080135d01bca4806608002dd0915e880b271ed1c004e08002f9435468804404a710006a08020c30015b48006203370000e08522e500010c8010080082703465c803629b60800080800295ca1c0880cac4dd240006080341b002508800c085073d000180800c08005c96e4dc88006080009d08006b90229d5000e10d440002e08287c500012c80ae81d6080312040fec000c080217d06062480960801127007ce0809215911c01d808034af072f24804a2fba08004c080045d04c86080cc1aa408012c0c7ad0010a081e14300114480180800c070a375c809a5be4c8000e2fb6f40006049150003c081ee53000da88004080035900bfd08066081aa0700009c801808001f703ff9c8036,
  0x76fbc02660a5e0eb000010801808000670489808048957050007e0805aef01de84801c08001911ca934801408041090200ec801608001cd007ff880c633aac400cc14b53c000608014b114ddf881b042c40800b613b6ac009c05f854003c3109dc004202add8001e60fa6c003603c770004811d50000342ce78800d40800f430537d080780e6800022c02fd7800360803d3f00ac1480260800abd00e7708160080098f003f908074080c72d005938803009d3bf3000008802437b6e0003682291400b845ef4c005a08001fd009210803c0247c8001e05a864006e0609800028080058f42e970801a0801981005eb4808e080002f080003511b021025251eb440036080467b00fc90801808010c1001ce080b608004c1010e4480b80c9444008c08699fd00002c836008028df00074c800c0807a270008cc80182add14002208007270064e0807e,
  0x800067111dac801e080069d04f3288160028de8011a46e66c027c04ea74036c0812b230004bc8006080047f01f338803c080009d080013d1acac100320830e5100067c80221c3e18001a08001b700a49c803a08111e900207080023825ac00641c6d1c00c20656200088080042d1054508026080061f01f304805a08010390059f080ba08088510055fc804e08007450bde008070a44720007e108a74006e23b3d8001e08019450254a480040800683ae19bc802601b3f8001e08187ab000db480a81ebaa4003a08003fb0229c8805402253002d801bda000dc08000e301ef7881b263505402fe876c4801c20803b9f028bcc801406601c00345c070c001401ed4c0030080010f01f5f4803a08024d700bef8801408001b108002dd05e7b10040080025f59733080060800293080029500a585003213bb6000100801d2310e30080260a946c001e08dc7ef00003880100800419005958816e,
  0x546e800240800edb228350800c080550d0008c880160800b4700609c8018081715f00267c806002dabc003c02561400621ec4a0000c08000bf03fc8880e40802273008600807808000e91cb13080280803dab000e40801a10e874003c0800d035f1434804c080356500200480ce08006d308007b50028a1001680f2a40024080d427000aec80540800043afe32480fc753594016ea2e6d006080800119024ca080d63283bc0054080b131000c24802003ccdc003608002d70103a08036080034700644c80760811c800500df5e800044caee0001a03544400184a8664004662e7700056080174100f80c80120450e0000c051e7800640ec040002001c40000780800e2150623080b40800d0f001b8880344e0b4000060800065026304801e081b0dd000258801479aef0003a2ba79c005a080003d08001251f6ed900060801fa5001ca4801e0801619194160800e,
  0x80144d007e30803e0801afb00118c813608004a3061ea8806208001b11d96e4804e0801f390bd268801808006df003b18800a0934f6f000024801a0816d2700109080340da538001208001190edd1480841050e400a837a1cc00120800dab056028800c4e651000362bd6c4000e7b7c8805867e4e54010e080003b08000e561e24100620278bc008e5c35200026080214f1566d4801c08001c908009a300906d00061317f0001a037f64003608007ed01b890802e08000a713374c80680dd42c001c0803e41005a0c8006080035b037d408020080616f0002808070080085900252080201c9ba00040c5e560002a80cdfc015c080062f003594808608022e10051088024081dcab0015808016080b0bf00030c802033cc04000caa347c00540813cbb000284803c03895c01ea0802309003588816e0802d430121a482220800c91007a588110041998029e080538f00243c8002087dfb10000588078,
  0x80098f7260788012080010f02f9948048080016104ff7481c4358c0402c4080085dc0920c801808004d515b2dc801003825c0090c65b5c00080801b7f0d19e480585216c40122080010101efa0807848b75000640801a05238ea8805a080071f00459c800e080c91f0087088006080280d00283c80220802659000af8802641ac3400c408001910434c4802408001d30e8014806008002591c02b4803c08003970048e4802c2872ac004c08000f102b3a4806c0831a3900011480d2c617e8003203878c00821f3020000c0801079011c88809008533dd000108804a031e1400340800511008f348018048bf400243aab74002c48ea94012a80041804400800e270feee882a601abdc007e08001c108002b300d941001e080691700abac804c5b9e24001e0816add0006908044023d280052080011b1445c48018666504000608025cf002508803c05a2d0000201c4a400be,
  0x8a66d400300800c7702d1e480120800119013df8808e16e96c022e0803ee700177082fab2f2fc038a083fe81000378809c0800059060390803c6f28380008c65fc8007013ff08001a3015ec0012077230005403e2a8003c055430002a080030104ea7c805a080b0cf0055e8800a0800a39811bfc80080757640042080005317b4008010ab4ce00014a049f8002808000e903fbb8801a080018d6d85bc801208471650001d080726176a40016080a0003061f85dc0086080004f08000713a0d99008a08113650001cc810616c36802040516c0001a0801537001cb4803608646f30000e0800c08514250001b880300801ce1030ec8807c0801073010bf080204cff30006c24651800160820a8900087c803c08011630aa5bc8056124be8012a080215b0133ec82f41f0e0c000608001a500a500800e08130690015ac80120800bcb005d40805208051970306b48042,
  0x192580063003dfa001c20485140004024924000c0801237003264800cbc955c00060d50d800240c573000120802d71014e1480600904abf000024800c029bbc011008065a50002d4802e08017d5008ec8803c08006d9507660803608008ad0f0ad4801e040848001a192dc4002e0805d1700ded8800e029984006a0382080018080979300019880141471a000100805f09000a80803808000611072f0805e080164500fbc480180800a639746dc800e05c93800240800a6f630f4080660804aed01fd7481a208001b128d3108548080078b357be080040800f290205c8801408ed023000010807602829c00de05263800180800e090021a8800673c50c0054021ec40078134c0400b4080021d29c6f4801422a8b4002407ee74004608004930080d0800e02ddc4000c08001390ada5c80340804fdb0039b48032080cb99009170804c0804d3301b4f88056,
  0x8017ff0076f8803c22dc400044026278002808008338d9f788026688834004c08008bd12aefc80720802dd3087ea08104087c667000038824408028f7003c90839c08010850616688020bbcce801de059f34007e05fee000ae0800827043af480020bb9000006206764000409294d900000c8024021e94001e20c35800020800829004ea48070080377f00a3bc803001c95c000808010c9024be480c001f8a4001e02d628000cbae740001804e7100066080eb0900026c8078081012d001dec800a498540006802645000ea0801c7311995c801808082b50028c48010080098f7336d4803807767400540801d1b004654800602cdc8001205e30400120800a3d0015e080b2065a0c002c080048b03eccc805acaceb000520801159006dd48044080028702773481024748c00022080ee210003cc806257e7f8003008a098012c,
  0x5463b800180441b80016080052775893480380259cc003601aad001f865b6a0058e08010bb011e54803608d6133000068805808004bd00e7a880020889605000094803a97cb90002a02496c003802f7c4000a080658f018678803e0ce888b000004811e0800259032220800608061e100d80c80180c3fe4001a0802d1f0004f080400215100192307974009008001fd009c3c800608000b50758a0800208020ed0022ac8096043db00042080b2fd000a1c80189ae6a4004602ceb0036c02083800681fef68018405a780022a6ff0440058083e1a10000e4805c1d755c009409e6bd100000c801a08002ef027d18805a0801ad70017e4802a08057a90109a08040080015b0800191012ea1004e0910a40044051bbc001e942c80001e1bdb04001808049df0226ac807c08007ed015ccc801e08001150590a08020080ac5b00686080160800175010434801e,
  0x8070ff005bc08024034498000c080062f0037a0802a0e968c002408132f1000a6c807c0800dd306bb8c8056080445900ab2081aa042c6401983902b40028082b4e3000a44803215dcd8001c3e00d0000e0806d61000a1c804003e82c0024080009d08000a31253350042080016f02302880ae089d7e9000024803614cb80003830cbf0007c0801369005928800208089510078dc802208000672075d0803608011a100849c800c21aaac009e080020900d090807e08455350001b4804608000b5080033d01870900240801f49008340809008004431358a082101b270003140806df7005f788244abddd00008052640006a068e1400ba0800f7f038ec88134866590003408006fd3c7878802c153a30001c0813d8002a0800c250200348012026820000c02fa18001a061fe4000408001c10309848032080dd6900077880460aba7400145a89b40022081e6710004508014,
  0x80150b001e90806e08021490053548048080009501d824801e08007bb008d9880765ba5bc0032049c18015a0800eb1060e1c812801bfa4005e1c67e8003e080eec90001cc81187c770c018608110870001e0802a03dadc00787fc824003008007e17e6c2480aa05868800782416e80322080028385fe0c80ec0800e6b0015348042051a4800120807ef700e5f480120807e01001310800402c1d8000e0804c8d01a71c807243f1c800a28fa2cc00a07d78f4004a467290001e2138b4005e3152e800741ee0f0002201ae7400141d0abc02aa08001df451c5080e4323aa8001276a8a400200802c2f001ccc8070080079d003684804a0800e870082d0808e8f50d4004e08007d3090dc8803829cc08020e0800a8100549c83c84eb8f4000608064c70009d08028bfe5c000180b1150003282bf440036,
  0x350500010080006d091cb08018065700001e0800151213804805603ace8000a9b1e340020080994100fadc801809cd54002e03d6f800f005a34800de08172750000e4808a080187700ef88802612ef8c02a408022a30e9ba485c40801093029b448014b7a3540004c463bc0036212010001809486000560802b3f02d5fc803608769270000f8801e080044f00e2ac806608012bf01fa808028045a50008c1ff118003608198190000a4802e1536900008116bc0002a3f5d94002e0802a55007cb0800e080476f005ca48072610c70002808013f90f90c08002080059f4ce01480941eefac005008c978d00005c804008002efd8e8ec8026080028102e2988070a698a800240ad280000c0802047034c38800e1000025a0c3fc8060081df750002bc8018080136d074764800608003770045b0806c42045800240800e2700121080045aa8d800cc,
  0x8002f900e190800c080dea10030788014080cf37001c108096d0e94c003693a3880054081c5290008f080060e9bcc00641534bc00980804cf100a514801e0e62d00012a80dfc00d6221160000808008235872d080580800b93345a20800e0dafa40010080da5d0006848014074b3c00282d5874003208085f900024880643905400006023c6400126af7d0006e08072b30087f48006082f58004605fdcc0014074dac002a62dfe00138080648d002e30807e0800bf5166d44852e1c155802b20801e2b000f048040080334004201c83000246ba0a80014080377f004d80800a1e6054001808043cf01ba8c8074080041b0ac0e4804e0a5c98004c0d1760006c14b398003008043a5000d988026083f7970000c4803418162c000808beee500007c801626e0f8001e08012470404ac806208007731abc788054,
  0x8002e700cf908018080052fd53300801e11130c006e08000a30258e88076081e69100012c803ecb6f80005231c26c001e022b60007265d5dc002008019970081ec80b40800089080015d01ec95003682998800c4080da0f0041a080ae0801d9502b0a4868c08001cd05e754804e383530001008001eb080034701dbb1005a091fd400060d557000120806dcd005cdc802a09ce28002001aa8800280810651000318801abb8e6c002e0928263000048801e08008230442a480180800d3d006bdc808c741a6400dc1ac754007208001cd080044f011ad9006208001f70431848018080722f000dc480120812f130000e0800a08013d90012e4807408013df0d0d848052080cb53003fc0800e682da4001e1f2068003c0801a4d0898d080600801e4f056810800a088fc6f00003c804408053150002b4803c2322ac00340800af10024cc85fa080047fcf3b4081a408195d100034880682f7e68001208000e501ad2c800a,
  0x1d68e4006007f6f4000a08a030d000030802c080013901bfc8802a08081df00f8d4801208003a1005b608024080033d08d358807c08001b14e86a0800608008dd081c848050045a64004032fa54002415b61c006ec0fbb0019e08064f900b3bc80060801a51005a68834c948ed0025a21f2b4023a46ddb8000c080470002e1e59ac000c08a5e5f00003c804e08006490044a080380812cdf0002b0803608008bf005204800a023d900006141714007e0844d0b000168805ab2050c00720373500012742d1c000c0804db100060c809e01fee8000c08006cd8545008030080cfef000fe080c00a9ca000280800bdd014c70807e0b2fd400a2080003514919080084d0f80003604ef4c01f85eae3c02be1cb9e8038e0a2e7c00a40803f41003a1c80243c977c003a080025f047208804a083a5310000bc80609c562c0082,
  0x2826600002080025f080028700b3b5001858aa7400040807f3d000ad4806208001332f5b20803a267b94003c0409740032087fa0500007080220e4204008c0801cb70ae03480c452212c02d60800af10b5500815c0802ce1004c3880560d453400220dc638000223abec006a029b80008c08f27802f20804459009a14809208000df0b2ca0800a1fcc1400ae08122c900045081020816055000144801408a4d0b00004c801c080041b0070448050080238f00a654800c7274e4000608017cb01a548804809bbb80012059adc000c080001721cf64801c1ef9cc002c02a76c0352080413500c01880326b86ac01900516540038080319900b45c800a04644000420824cd700090c801223c8680378082b31f000078800c083d45900015080140800b1183a3e8806c0feab0000c04a638005a08005ad005dc4801608001df008a78803c35ee60000e,
  0x8016f717b92c805a112530008a08000c747b83c805a0bf0b8000c080035500c93081220801b3703e0cc8060179ffc007e08252a70000b08594082e3d90001788172083f2030000cc801e874f68004e0814ed50001a48068599f3c006c0803d37002bc4809c119adc0006080064118188080640805a2f005f58803c083d2370000c0800805d83000100800337621f30803cb5375800320804b250003f4800415fda4000c0800bcf0050c480300954b2300000c807a08003290370408010045420002a080554f001d7c80aa08004bd22fc58802808491990000d881f20818bdd0010a483ba0816e5b00219080ba080178d001194817a0801df90882d880568406640010080096b849b1c807a195db80064080169300d2608060080aeb90038a080a408018e50252f88046089ea29000084806208001370a7fa8801e0804f1900373c8036a6be2000240835c090003e8805408001bb080026b016b1100603d2110008405ca380064,
  0x800233aea1d08108080808f010d4081e84a119000043db4f800a408a38f100002080722ad37c0006085655b0001d0807008117050008708014088c6a10000c8809405f7000006080016f080032901da850008080147503f1fc803c083b5810000c4800a30a21800b00800115016168801008006231ab63880680801777000b388004080008b080088301bc0100380864ff90000d08064030678000e163ea400d2082bf210000e884ce08a67f300007c802a080058f00aef880b2075d74000c087097f00002480ce43e40002ee0940840004047e44004208000f1080016700f619000c08001af0319808008080155f065810805408000c108002950153f900068345b4009008058bd005404807c080274001ea2ffd800ba083ffdf0001d48068080605f00b9748024083b243000184800a836988003c085dd00030081357d0016b08030032190000c08002c50077288066093e6400542b70c400362b6368005a,
  0x80c29f00034481ec4f621400220803f8b008418803c08001af02e83080c0089c10002c659608006412a5900006080103920439c800c023dcc00420800059030c48807a08037d50011e480120f6650060a083923b000144800e08008ef020d4080045f40180030114888002608002dd074d14802808062a5001bfc801e06ac80004a0800de706b644801e08632990000b080881970a000068f9844002408683050001a4801e0b2c50002a08045c70065dc80780800ceb001d1c801eb4501000780e80e0007408001e701eec880b80800c6d056268803050548800264c378400041722b4000c080077900689480a40824e09000b6c80060695f800282ee85800740800871001db082440825771000ca8817c08001d315ef50838e162e340036080170f001f98801208031c7015d1480507f955c001e0800101014008802e160a64000608020510127808018,
  0xc19300072054d7c0030080746b0013fc80100872373000024805c08032ad05dc148022080b9a70001b0819aacd23c0022080016707bd0880360802e0706c42c83d208001eb102d6881044a2ae0003008001b70800359018dc1001e09da1f100001c802202a24000e420d708009e08007b506b2ac80908ca6ec021a1cfcc80008081483100021880240805b2b0086f0806a919344005c5ad61c0006080013702b988804c080bef90061e080240805507000708801808005090644e8802c095e97700001080241700d8003c080048b51277080640800eb96f16f880da0800bcb0702a4838e08092a10013988006068e74002a4df41800720800ffd20e95c807e0806a91003048802609bbc40046080399b045de0810a24c074004208007735a0c08812408005a700a440817c3d910800601428b8008e1d0c04003008013f300fabc8002186a7800180f3cb800a615005400d4,
  0x31b9e40078080042d00894c8042256020001808001cd0d8c30802c087d6e7000068800408282130000908050080368f07241080d070a490004808000c53d5b4080020c05ec009a080007f08003fb075d690050063878018003566803281e4a88000208015cd00d3dc801c080008b032c1c8018080244d000a5c80320800137018c0880940800623338820801408329890000588010297fd8000c0800095041640802a080aabf0001bc804e08007130053708086080d5310001c48076080f48b0002e883da0801d9f037a24800a10000611bf27080380768200042080686300800c803a080329f0578588006202aac001a08005033272d88054cc4f40001008003fd01f0e0808c0811fab0012e88028080022d080079f00bce9000234a14c000a08007730846608168080009d0977d0831e2400cc017608043eb013f58801298d10c003a080018d080082900c99100300801d3f00b5b08002180a4c00c0aded2c004208083dd000628800c,
  0x8000c108003710229d500020e7b0000280cfcf0059c080952100195880b80808ee70001f8800c0829a3d000210801e080060708a09c807e08002bd08b3f8801208007bb00f024801a16b92000280800115080023b044a91001a0800869002774801c0801d5d00474c808408066e3000744800e0800c4100ec80806a08000ad056004800c080edd700588c804208152210036f0803e17000c001601f188001408007e123f2c08012080727701dfec80460800bfb6e0730806c0826b99000318800602f55c008c0260b400ee08092c300cdf880bc0800017080067f0b39c100ccb06b78020408038ff01c520800a080759d003444855ac66b7800220aa61c00187b7734009011dffc000c1a1b94002c080427d000cd4805408005950b648c801c080002b080010d0bbddd000c1c98240012999be8002c13eee000d608000d30800359086e2d007e08026f5019818804a080e73d003a4c80100803e11014a9c8054080085f11f1b4801a080025704cb68800a,
  0x9c5170006c080aee5003058803c080013350414080100801e4f01c8608024312f78007e0800053080006bba68dd000204aca8018c083fe2900004080900b88a00024088c19b00008881800813aad0003f880160805fe30017c480181061c4003c0aad3c005a03bc700038080033b0301a0803a08007eb00c11480120804879001518801801fbd800a8101838008a5a0dd4003c0b73cc000c047e5c0030080010f01fdc48068082049700010c8082037dd002e209858ff00002480b005126c004c08f40c00e40801d23000d74800221ad08000a0a9a14300000c801405d39401687a602c0054080700f011d5c80040800e35072804809c174624000e080387d014278800a0800abd009b7c801208001f30800283010c210030083556f000240810a081f3630004dc81084cf834002408021c10331b481800821f470007cc808208054910042f08054030af8000c0801da70100b08006,
  0x39010c01e0252b1400280a92cc000201a080001c08000b3080043f0144d90108027c48015808171f5000db880340800d8b2e00e080d408724df00006880d00804a8900a48880cc080144d067440805409158b3000048800207a8dc009a080031300fde0803c081ada300220880081d0558000663f6ec00fc0800f471e2abc80a22afc50000a083523d0002dc8032102e78004c080224b11d4808068082515f000610841808003010f258080720211140036315b10010a08024050021448114058da40130123cb400120475b0000808010f31a0fe080120306d40126080135d001610802a0800ed106a6cc8022443b38003e080046312a4448034080470500737480d80243840014b183b40082080235100d3f880ba080247d00075c800608007f701b28880e60800c11089cec80460839feb0003c0802a30d44c003c7e4fd400bc10f05403f0421c6c0006,
  0x800cf700cd4080600800529d664808082a9727400120faae8002408027e30820b080140808a770013a8801ebd3c1c006a02eb78001a04bd0c00160800bf5006258803008001a3017a488020320918000a0800e5d2fac3c8006080efdb000108801a080b39b00061c807e09275b50000288064199740002c402ae8014808021c1005868803c080038b1090e083720b478c0120b0664c0264065e2c025e0803f910254b8800804c08800240803565005ae08024040a3800040b4750001408061c7003518801808002090121a8800c08005d5506ea080660800871001cc480289af5e400981be9ec0010080013d00e7cc806e08020ab001478803a022a04002a0801faf08c73080440a8b48001e6dc8bc019c08017e9081bdc800e2df05800300799a8000a08000e5013944818608068ff018c48805c109340023e080518900273c8024080354100261c8074,
  0x803923000540801e080001108001a317547d00182c5a6400020800097080025906a491005a10aca40042032e88003a0811ca7001ee4809607081800600801d87020bf8804401cdf00046062fc400505f76bc00060800dab1443b880240800dcd0081d0803c04383801680809bcb0014f881b6021dac027c083e75f00025483a80828b0b0002148036035288001660fa2c0008080116f39dd6c80100800a9f023c348018042ad4002c080016f06f1048046087da4d0000a8806628614c001860bf34000c08019c7014ba4803674dac8005a1f758c007408004c10e160480280bcbec001e9ea570002aa9ac6400620dc70800be08007bb33bcc4800c080097101833c80060794e800420802bf9008a2480a8080177b05145c80b61cad080006081c6a3000c1c800c08acd1d00002c8010080ea710001d48060083ac2500017480aa08069830003a0833008072ef000a0084e0,
  0x96b5404c6080312100145880302df61800441de7e0002a080035919a80c80340800655220aac80260800f0d058b38800a08044830047f480440800a9900275c800604b8f000f0107f900028080020b08ed40822ad793ec0046080362303cf60803259926c006a1d3a780054031500003808003ad1e4690804c0746580054984210009c080067f087f7880c6081f73f000d14800e9b56f0000c08001cf042368808adc444400600dc5ac003c08003b9195484804603678000060803379000f0c80261fc888000a03101400f2080014b50fc90802410290800b80f95b8010ab48e9400fa0801a2303705080cc03feb805940de9f00006093fb170000248014081afe900118480880800d2d028b24802c084f44100016c8084080142f00c044802a11c488000a63a11c006c08001150574a4805c27d9dc002408006d90b62f48046,
  0x8233fb0003948082080013d04cce08078080038b05d15080f608006532e7c6480e0080014b8d052480ae09f478006a01c4ac010e15a4e8001e08220db0000cc8018342cfc009009b8ec00240274bc01be0800ae700720881e408008c3c5136081441c2f4800420806343007464801a08001a301a4e080065113640028080003b04662c80020800097037840802408003590e5438801e0806a9100280c80f008001b108002a500df650010080089f00e33480440801163344b0c8084080c3bf004054806408015cd1e3abc83b06f4aa40070147fe40026336c980018020368002a080112d004d2c80580810181003d5c80300801c8d0b78f4805408240a100008480cc04a0340020080f38b00512c80d032dec4019a0828c3d000110800c080033d07d1b8801e080009d06f4dc8142052a88006c08000e91a9dc0806c130008001a0cf0c4004e080020b1c46f8808a0809a9d002ecc80460801003001e788032,
  0x80003d3d1d508018056d2000304d8fc0001008009c78b2d20800e0805a7f009a54802e0805beb002ef88032080119b0030dc802e08001d300ea7880a4080059f07d3e0800c189908003c0800185043f30801c0334f8000c080509f0003c0801409476d7000028803a2a32ac00140890b400060800c2f003230806028db10002a219a2400340809f43004e9c806e27ffb802a6081039f00052c800a0401e800020800b650046fc80061ffbf8000408040250127e08012080429d0106d4803e029300005e0ef21400fe06428804c00443e8005683eb1400fa0801871168af88024080b6db0010e0803c080068300d54880140800139080015d037b41013e551a94014208003590b07c0805c0b8b38002e08006790787148002083f7f10000c880640493e0001e389c1c0008c87c8c0028100f5c002a0833dff000870802a08016cf003cfc800208047b1041648805a,
  0x9d1dcd00000c80a4080da0b00013c80240800493017e34803008090c500fe6c805808069c1001af4800e08004a34d81508058080015d4bd080801208003f50fa17c80bc08e81ff00004480281c86b400a40801051169114806005275400060d948000227fb6fc004a08031910017688046081c735000a2c82ea0804771011e78829e080025700e5a4801a080016708003fb01a04900d62fbca402820804613000438804a01b68c0030082d8fb000634800cd03034006a0800b65030e58805408001cd080091d007ce1000808008f501d170801c08001370836588062310e04003608001eb080033500da69007e03b93c009008aa86700001c80660451c0006c0800a492ce6a88028372ac8003e08011a1003de4801008ee5400de0f63c00084083219b000228811c08002ef009680835815291001860801993088ee483785c2c4400960801e2b00ca38802408001e76a0b6080b6027e5c003c08006cd234d1c8048040dec004e,
  0x3457c000880800a4906351080540c87d80056200000bb7d07c8040080392f0041ac832a080c455001ea8812c0acc50000e1e746c00242d0e440010cbeecc00080801d390eb5748108080170f001ab4805208000c5cdd6b8835a080058105dbdc81501f2cfc001e5e924800180800bc30095b88002081b1b50000c4801e1799980018881098002a080f605000adc801e08013bb009c6880365e06cc001e57ec8000420800d0f00391c8016089250001a244ed4000a080990d0003a880540802da1037da0809c08001f312f258802c0800d3f2054b08048080bd59000d40801e08011c5115394803c080899500029c800608000115e8800801608005ab0214a48014080029329834c80e2080540d001fc882b40801741098a808190520da0008008011f50081e0801608000c501faf4808a080c06d004320807e08077c500150c814a78aad000a80803b2102d540801a02babc000608147d1001a00800a,
  0xb4112c003c080fc29002a74801802c2fc0066080f8000040800e21047d48800608050470018e480360800607703800801808b90a700003080387a9660003c3c68f8001001a538003c080061f1e7950800835c74000060b9ddbd000004802a083bc110006e080181495d000723d3c6c0010080041900edb48006080006702b3e080bc08019b1018aa880a2028a14006408009ad0053ac81e805b3dc003c0800bcf09754c825e31883804d4080269f003c5080cc08dd07b00006880a00800eed00943880182e35780006081ea9700011480569382d0003a080185500702c800c08000610759cc800c13fc14001e082457d000150800c168978000667a994003e08003770702d080340802777029d1880126f8424001e2c74f80006080058f021b9480060807d3b000210803c08001bb080052f009259001e083861d0000cc803c0e9db40006080c88100043880029ea29c002a,
  0x9f59400ba7cd6b8005a2cb2cc000603dab8002a08067cd0046ec800204057004a4080188f0016d8829408007b50023e0803a0808ce30005dc80120800b29031bd8801898272800b408023d505dc308074080017501b8a88034080125f0ff1e0805a08184c90022ec8030080265900feac800e0b5cd0002a0800c9115e59c80041b25a4000c2a64bc007208e379b000018801a31a70400340860dc001e0255c0003c08012bf0d04b88096976614002a08d90ff000018801a081f4c0054080c8530019fc8042082b3e70003e8808a7bc184000a080a6f70005408042080022d1b575480060955b000320800593080085300321500220925f8002c056690001e080010f06d49c805a08001af05404080b80801afb0c351082b2080030502202c84583b52bc023e033fc0002a055cbc001e08002650114908008a855a00024087c2cd000038805a08071630010348018,
  0x80340f002f7c801a0486c8000aa6c9ec0012525a20001412e8a8001c204180004e48c714004208000350800049736321006c170628003c535bf00012039abc001e6a4550005409a7b81000018803c131f7001820f9c7c00ae0800fa700ef30863681256c00227b4980000671ccc4001208024dd001bf08008a9a240003a76b324008c08003fd11c83c809c038e9c006a084395b00052880020800a630039a480520bb200001e08022730045e4806208228d90007008088059c100020080075102e130800c4424080070d0e858003035a28800840a9a7000bc08008bf04baa8826a9cc4e40174080ac27002efc80a0055fbc006c09bf640002080017f027200804608274f90002ac81340800bb909b8ac80400833bd7000084801848ca140038083b7d700004480ba57159800e4900b90000a,
  0x8005fb096888805c08003551bc02080365db9e40004038dcc006608055a9001020812044eaa00060090720007808036310050d080c22a811c00b4082e4401200935e400042bd394010808220df000b1c80d408001df066184808e64c158004e25c4ac03b008005fb0373cc8010298614002635ec0000220993fc00c8081925900193480a2080136d01f7688022589f5c00029e76e0002208009e3147f54809c080d73f00092480120cf9000038031bb0001008011a71f5db0811c033ae8002808016150e9e98807ed20b7c000208999250000588010080d957007f6880a208006cd0882fc800c05dccc00080842f5300044c8180080079f011534818c155144015c09b34403ca521b68002c1fc4e0000a080015105348480023c8018036c08002770ffaf08040083f09500009080260239840012297ac0003a,
  0x8001672b5b6c805a66ad200072080136901fb34801e080273506b54080b208371f300030c8050045fec0046084e2650002d08020048430004e0808587001f7c83640b1024039c3ca89c007a02222000240b4668000c08003a102510080160804e9b001b9c807e082871500007881561dae940048080015d7febdc801a5ca8c80030065a58000c926530003412e1d8001408008ef04c8e0801c08001cd39c6788014045100003c0e2bf800460800b47003ffc802c5a737c00540808e7f00022c816008001330c1d048030092f18500000c80020248d80016043974002008ad9d100004480064ab5a0007c9ceef800f8026d28017e080127d09401480d897737c00860326c00136792ccc024e080ea89000bf8809c18718000580d2510002c10dca8001e3018040064074f1c005c1858fc00b2,
  0x28167000f2080092f1d3a1c801c08001b10a00448638b24abc00120a9820004c283ff800320800d0f00e174801843ec8c002208000bf0b2cb0806c01d62800fc6741600032080049d0a4f6c803a239ad8001e58758c006208095390002d8800c08036b9029ef0804808019db03536080068d8bc4000a08006a1790f80800c028668006c08000a706c8d0806608023b10008348072080055d003360801e08007db2a9ffc8026080025796c1d8802a0811fc001e08002b309a4d88154080016f27e460831e0257ac005c080e567000efc804c31a7cc001208005294bec10806808458390002e081d822323002580802f510195c0805a03f11400080802cef0009948012080eaeb0001188064080358f001590801eb09e74007a0800e5705ec60801008009fd00b34080ea08038050008c4802002968c000a1b48480038267028002a128614002e8d76080032,
  0x8a69e40038085e54f00016c80484b1e8c0046113a78004e0fd29c001e1f0a1000780856e01000120810e0625bc002c3101440012670fe8000a080024b104604805c08022390009a4803c47e04c00060358a8003409ef7000480a608000920398ec019208735cb00002881980804531000548834008002a52bc66881b808003a90965c8802808006550137b88044080eac5006ec0803c08084f1003ab8802808001b71e46f88002080037302a56c803408019a30160d4804e08004cf003cf081200803901006cf0804a1c225400420800977002b8880280800047080004f1479d900660802b33000bf4801e08003e52f88c08014080118d02af58801c0800e7d04d52080140802f4d0008388010300108001e50e9a4001a080da9f004d08802a080236b024e24804c0810e7f0001d480140206a4013c080010740ad3c80ce61e6800066080187700178c81600800223008ab48024080253d001284804e,
  0x805827001e008026082296f00068c8042097690014a080047f06367c820e0815faf000780844c0814065000c58800c03dff0006403f4c80012080003b0ac0bc802a08003b9006b10801e080005308000a70d215d402608002e301fa68801c1f86900020080065b0041f08016080263f081924803215e3000058083c39b0000f0803208009d905d6748028080e327003f0c800e080e419002c80801008007cf016da080020800f9501a32c80780815c31001ebc800608000e508002a1011f61002e2ee48c006c5da2e400b609331950000408078080c55f008d508088080008308000c5201fc1001e01eb0400f00801e0b012c3c80481e680400aa04e64000e8081577b000570802c0800bb759b8f8800a5b3eb400fc08018eb0533f480020272f801180813b61001b48837a4625d4010608002ab00fcd882240bcab0001c08000e9117678800820f398002208000890212c4801a080150b000dd080040800067080007111c389004408137050001408106,
  0x258f44002a15cc500054087466f00003880f4100ce0010e03bb740312080476f001560809cb1dde8008c032b900046080052f026a8480140803d3f001dec80301850140006080016701e650801c01b438001409d8745000010801e8471e4003a08000e5024ea08002978ddc006608683a700017080420ea48400900e6bac003c556fac0022080048b004e9083e40806dcd0016c8805008015f7002338800608249430003ac803c0800eed0156948022080024b055ec0802c7ebc48005a074fe40034188e2c01ee0800119080028d02081100ba36c89c017a0b00d8017203a88400a21eb5e000260248a400100800f250010ec800e1882a8004c08004495f7fc080184b1ad00068b10ac0003c0800c41005b4880b2080006d08006fb0223bd015c08008710de30c80c006183c002608040210201e0803c1cc9780006080008308005c9053865002e,
  0x84849300007c805a4e36e80018029be80078073d78009a08002934bce4c807e080384101b9a8801408011a5005fe08006d3e01c0006080051502a3c8805208107950057848012d3f680000e087e0c50000448018bf67340064080023900f81c8014076ec400660800c316d1488803c0800bfb00aa00800a053fac0054080009d080013301f5b50026080fb3f00023880580800151080024b00dbd900840808f23000240800c313488003817c75800780800b9b0068388054168ce000600b5360001e062624008e545b380014082197d000e20810e8cffcc000603917802dc080006d08001c904f1010108080076d003d30803a0441fc00084020a40052080a49b00bc28801e0800e1d00cc6c80420e1b28002c0800fef1b40308028401a6000f008002598f7a8080328862a4001208009f501c8b880120800d8700b1f48064080014baec2c481bc4a6e5c00fc02b77c002c,
  0x8006550484d480f661fe3000182e55a00044081c28f000118805413319000420ac77400720a5658018c0801f9d019eb0820a08069f7000d1c802e08025b101de808018080055d00b5b080421774140056080010d1ad6e08042024784003615b5f0021608007db0086a483e408000471df014801e080061f01d000806a573c6c00200aa6bc0012cdd9a800160230c40048120d4400600800cb903710480ea8619a800300808da70025c8808a1a37cc00366b1948002408002b3006bd08036844aac0072547800002a080030101eb7c807808006d90032dc802c080486d000d64801e5f7c28001c0800d870036f08042039a5c00b60800281143c00802802b2f0003c5b1c88003c0803dcf04b3c080200803b7b017a8080ba0805a0d0048f4800a080353b0004688072085b5400ba08024f70043e0863c4d42580222032d0c002c,
  0x28ab8001e16482c000e08681b5000160803008306310002808144242b28016208003713f23a480160816a9f000528802a08075eb00042c80420dadf000200800af30019f080180800665004ac080066281e400e808ad4400a20800a930031e080800809e0000c06aa08001008000c10800175125ef9008a080010701245c8138080676f00288c8494146aec00120802f7d0006b88018085c4f50000388042080572300508c800a0f0a50001208019ab0ca944800222ea48001c080b7c10016b0803608122d50015e4804e08001b70fc558811a214434006208499b500005080180539c0001002e8600080048820004608189f500009c806e08024fb0045e880182b64c800065f225c009006aa8c001c08002e7120e1c81681524e4022e08004b102df48803609d685100000c8012080089f005d4880680e4038001c080101f04d6a080388c197000480802f110053208052,
  0x803ec90007a88012080675b000584800ab7a1d0006e067564002408098a70043dc805a086bd800240800c733ebd90802a08004ff52d254805a080076d055bf88024080137b00c1a0803c08005d50787288024046f60007e72a02400341dc8a400388419fc0064082b2d90000cc80860807aa1003a88801c99084000f22132540186082392d00013080be106adc00ec08004c1004c6c821629a7d0010008003010c3b708248b9edc0004e08003ad807424801c08030fb002eec80060801807143760801408004072d52e88004025dd00036080526102df5480b40e631c001a2d00f80010081834100169880120801cb50059ac80240801741002244808617c4d0013c080afb70002e880600801147012978809c01a22000140806c83016328801608045310291cc809813763c00d8080017b0187f485340248bc000a0800305080047f008f1100020800a1300f544806a84e9280030,
  0x8027a70006648024085dac300007480300838dd70000ac803c080da1d00266c800c080006b38b154807205eaa8016209b8dc01c808001d3178bec812402a06c008c615134009608001c9039f0880be08ef60900003c81b0bf33dc000608000b50b043080200315b0001808021f101c120805a081b59f000c2c800a0800139013938801e081833b0006e4800e49fc40003c0800611771158805e13bd74013e080d7110002d0801e08002cf6efc1c8002035210003c0a1adf500000880e85bdb0800cc0c6270007eaa516401aa08003f501de208008548c5002fe08001d3080037700da1d0096c0f4f8001a029a0400180800e2f022e2c80540803f41000cd4803c0800fef001744808414bc3400481a2a6c004c08027b30015b4802008003d100517c80b4271c94001c08be66100006c803c0804025007b3c80c2080030124a9e8801c7c0560003e03bf6c003408000e9071a6c801a,
  0x6ed428003008002a5008c78803c0ea97000180802b6d06830083660803e8700c1c480360802479020a388004084baa90000c08062784de400dc081143500065481040806221008aac801e080cca3005500800c1faae8001026e45800920801ac9032b6c80b20b4cc000bc42e578005408053f5000c2080043fff1801683de94800b40412e000180806bef01c23080120eedf4005008046d50003d4800c76141c0070041ea40294080137b01fb9c826a08004a9005ce8810e163644007803354c005008c80330000448084080f961000314801212392000060a991c000609d783b00000880b408638ef0001a0805e080051502240480de0983280020080050950b058809608035810122fc803003749c00360802da10574108096081169f0002fc800a08c3f2500009081e60c4be40138192a8c00de07c098005408017e101d2b080482758800026,
  0x8004250b91e480120398280036080067900225c801a321ab800d208001752fd49c801c0803457000624800208224a5000b188018088c2f900003880120785cc0028082589d0004a4805c080051100f11c805407028c0004080010d01f704802a02f748001e080ef27004554800e22261000c05238700048051a600030037a000004080154300d4b880680a1af80072080903700b7c4836408b5f0f00003c827e08019cf00308081f6080004909450c8012080007105b4d0802c1800f800ba088502700003480600800a8b001e5c808811808c000e01ce380022ca0f740050dbb23c003408010af10b4a4800824e144002e080f74f00030080140801127017ff880360801795002744800408e8840026081df8100192880120994cc00420803307005630803a08003353fabfc80980dc34c004605e2c000c60838c9f00009c808a464a60012c080052f0097688020,
  0x30cb8002e048fb4000608000e3010230800613fd94008a080135d015e7080565798fc00401c2ef40054c2cc940014027ee400280844c53000054803037b144000e08004e133ae68807e08001cd009f7480ac0f1aac004808037a900c324805608000970800455034fa9070650c48400c21089b8001e25bf1c00341880ac000822d204000a081e8d5000180801408000650329488052080c6a90008948032080f8c90021508024080457d03108880280b87b800489eb1b800ba08005e7018c3c806e77eb280142b1941400122862f000020ae8440004080e40100020480080d95ac001e03eb7800340800185213b7080265cec24001208001a55d70008048754eb000060f549400701660d4004a6eb070001c080098907de08806609492eb00000c8054833acc01ec07c70404ec083f9dd00003c8264,
  0x8011c533bf588014a68e20004608000ef079a7c809e021c8804080327f8001e080107b1aea8c801608015c50232208032080040f01df2c803a0800b2d0048a8802a080098f0036fc8062080047f00b27080d248b80400580800269d28a54803c04acc4003e110f08005e08006c51386cc80da0801aa701b6f8811e080049d48b27480020800167adbb28805e08120e90015e4800601b03000120801a050049a4800c08008510364d4805408052eb000bac800e5b05d000067635ac00300801de107004c80886a671c001e080169300cac88020080124715281881a2083dea900006c802c0801c090dddac804e080163d00f6408028080e5cf00087080140800949002be88028180001d5b38a880260823f990001fc8082082266d0000a880600820f8300094881be06778c06a6087b9f500006080380800ed100aa9080420add4c00420810181005bb880721b6044004ea83ea8002e08013bb12222c803e0c5ad0000c,
  0x5ee7800180802ce90007c880140815c8f001cf0802e0800c4100177c802a080222b067f20801e080067f071994802603d9e8000608062a50068548244028d9403c608013190029b88008160978002408003059f9da080600344e0006404c7e80090058f38008a08030d7001b5480de0800061042fa88252080014b080020901c6d5003e08382e50004d8803c3559d0001815faa000102081400048080f02f000450802008052150252708096088594300002c801008030cb06ca5c803612d878002c2efe200006ccc6ec004208000a3032c30804e080202900fb7481b00d12f401ea19140001700800f4701276080ea08f84c002853b7c4003c030954006c0802c9f014ab480d40808be100614c803a0ef1f001e238adf4004c02fa240002080005308002ef0c2471000c29d428009c08000d30348e0802e08001a50800641008a55005417715c00140c46f40016,
  0x80035b01540080a808002e7042a10801608000c10e9afc8012082b0e500006080860803497059cb480122477f0009a0803c5b010224806c2eaf34001e029b680002032e54008a05ce300012080356f000514800c08004b10bcf6c80120261b000047518a8007407dc80005a705e5400a0080f1af00038481e8258c4c00960908361000010801608000954c971c802c0caac41000004836c080351d00058c82ca0808d5b000260806403b7780014080260b007c90805e19089c001e08069f70003a88060a070b8001a24ece4001c02645400362e67a0003c96a72800487445e80018080262900187880540810f030008408002080138100f82c804608004933bb6b080bc080024b024ad880240801271173690804605c3940006970b7800140800101047e7080780752c000d86c13d0019808000a3080014b064ca100541edec800108495580078,
  0x136e9c0026037318000a08018f508e94480500807b8b00f094813c08005935f8b6c803c080025f1cb69c80240fa71c00082067ac00060800de50086808030023720000a08015f7090654806004722c000608002bd006fc080c60811c5d000a7480320801619256db080dc4130b8006208038e107772c80fc08520ed0001fc848408f9c4003ea5b1f802aa11cc340098081053d000f4480ea08000c50de400800a08009ef9665c4803c027edc002c080055701904c807e0711a00040081f7bf00012080120800d3d02b5fc80480802291032364801a0800b519b6378802a080026b005e9c802a085d689000070801c07c1280002039214001608011c30c4ed8801e0800f59288dd48092080055d00665880be08023450d983c80d40801f7b012b5c866413e864000c0801565002454803c08006f102bfd4803c080031300eb14802a16fb00001e0800c730d1c3480420a5840000208001d30153ec801e,
  0x2bdd4005808006858feecc80c883f46400ea08b855900003880420804e670006f48046080046300c918800208048b900340c80a008015d72689448044067da401061ad480049e0801c2d01a1cc811408008ad00954c804a080011908001cf0806990006229e44002a080451303a32880c60356ec00660801a5102293080c40800977009d98800c080008b3079b08002080f931001fc4803409b094001e080062f007428806033268800660640bc007e080085d1ef900800c04a0880026085ad6300004c806603c910005e0802359002acc802c65acec0084080b2f900490c801e653858003c08002a500b90080480800d3d077c30804808170e9002e608030080023303878080660280cc000635211802ca0ea61c02f2070a1001dc0460a8002ea9b1a4002608002c500b830801e036cd400be71ed580014083719300071080160801c2b0008ac80300800a7b09ce948048,
  0x9a56400340807baf001b6c800c08003d192c70c801e0467280002080068300223c80040a425c0056080055d0a3f00800602ffe400461b0918002002b468002a080aa6b0002ec80c40802821002634819408004e100f04c815428bb3400600803071013524804e080371b0217e080681e6a1000660806c7d002e9480600ee53401060540a800b40800bf5002130801a080819b000f04801008006a303d344805408000df0a33d48108a057ec029a24afb00032080303701727c801e0843253000070801808048ef003dc0807e08127250000f4805a4e0a100072080d8f500209c81f00d47fc01bc0800d55005cac80380899ce3000034800c448144001e08028db0064f0805e3a9b3c00ba0800dd300f1e0803e03b05c001e090328001208114d30001f48016080010d08002b3017cb9000cdaae400008771f70001e080077303a234800c08042c5000b24801e0857c370001a08012,
  0x2de340072372db0000608069470057cc809c0ed414006c0800083053244806208004e1004e7080040801b23000dc8801ad2f5b4003608003a14dd6f8802403afc000400582c0008008001b108001d30104c1006c881008021c0849ed1000050821c0802b330086d8827a081de870000cc80420e538000440804327000c98805a61e9a4001e080018d08002810098990022080014b0211d480069f3408004804e9a800080533d80048049c280070878c88001a080fd6d00622c806a081c4db000420804a0800e170cdb64803408060cd007b8480b6080013308001a5043709004208033c1007a8c800405eb54008a3da1a800487e5868013808331b50001388062088a6310000bc803a2077e001ce47c43c00d40800515003c4480e4080019908002b301e69501ba0208e000122e5594006e0800dd53296e081cc08364d30007688044155a40023a0b5e14005e0691b0000e,
  0x858d41000118816808013df003e08803c080017f3a1b008004044e68004207f74c02a20c499000e4083c22d00005880ac03ba90009c080658d000258808c08030850035c0800c080074f02213883b408004270076c080cc080040f004408805e10d904002008005bf3e30148022929f5800120800c0b008f0480663981a8009c0808a5b002940800808046f90294d0800a08916c002012ebfc00582d0dec00149417d4001601e8e8000c0801fa506b04080060800cfb0049bc80960800b9b086d1880540801307002220811408069b30010c8807a08015f70023b48078027c04019c1b021c022e08002d71377c080800deac000a0052200001e080ee090015fc80420803aeb032940801403fdd8003608057ef00055c801e37fd50003408ed28000c66b490002a18df140126080a75700033081b82c342000040801237014ef8801a0801b4f0012bc8118,
  0x142a70008c1912180118092790d00004882b80800209014e9880200801229014f78806c080139d331fc080960b654c011e0801a5113ac888030d8fdc800260806d9300df0c801808bb63d0000348036bdd6d00070080010f014eb0806e0857e47000064803c04b9ec000a0800175056ec8808c0806ccb00415080ee0804b43033e1c80781b7adc006808004270800515007da501028993b000945c5518002a082cbc00c20802ec3029530801c2e39f800140800a670043708010081aadf0005708038baf1a00030a732c0001c4b6a6800fe03a6e405f808007e1001c8c80b47c212c000c08031430005f4800802bd44001c080002f0800053087c6d001427f754003c08030e50013248048080911300604c8024082f815000814801008ce47f00002480aa08005fba91d088046429cfc001e081e833000c60801203c87c00200805cd101141c801e0806b9f0159808036084c7d50003a48066,
  0x8185b7000094803c02fd4c0028cb9c04003c30f27c001e264cc0006e05f8940042682be0000408000c13b7168801a08004070421c4810c0695040044080145900d91c808a08000bf04b3d0807c080127900d4e88012080006b0800773030e950054080011b1611fc8092da1f8800ae0815e1b00309480240ccf4c000a08000e99a3cb0803603fccc004208098b90001e0808487c9a802dc48e0a000240812ef5000348800e08041650005cc8022080a7fb0013c88024080101f024d5080120811e1b0001ec8030083d90d00021c808002b5bc0250080103d003bc482840834c6d0000948072080035bbf7d60801608192b50007448002080d2b30007708058080028101914080780937b0001408014cb004628806c08018b30011f08084080230b132338801601b36c005a0807ba10006488014433f40000c0804eaf000908806c10eef002500838795000210802c01b7a800c4080158f0439508120,
  0x8018ad005d0c8116393b20002a0800859052954803c08005570de79c803c0800c6d006f7c80960800e8f00dcf080480814db3000ce0825008004eb009b4084be32759c007c01c47c0002042a88003a08009890057b4800c080297506c99c802c1b9f5c001e08002c58bcaf8802e080030102c6948032071e780018100ef80022080236308c70c803c37401c0006244590002a080e4e9006e64802cbedbfc02980803b9f00054c80140668d4001807ed6c00162f2e9000080808ecf000700803a9e96ac000c0801fbb009744806e08004c101d7c880100802635001c3880c0221898000e0800de7003e0c806a0d59a8005c0800119080015d08765100100800581003db08132084d5af0001148140081427f0013fc840c0821029000a8c80500801607179ef4801c8341140066081282d0000f08008080341b001780809608071cb00509c808e082001d000078804a03e71402041800005c444d48030,
  0x1b5a78007e080014b054f84818216cee8031891535801a208001b18b601480501688fc003a023e80000e04b2d4000c0c79dc001208098bf002f688030080368b00110880960bf20c00581c0d4c000608012290607e080600800161c676e0800c01bdf800062ac71400604e2c3400aa06684802d0080ded100024880461414ec0072080036d333618800c08043af0003c0802a096420f00000c803c034b9c008a9d27e0035047d04000162dee5c0090080dd89002fac802408001cd8c670c808a03b23800020800761018e0c800408005b300bb2c801e080a0790004508044080882100297880d2080036d02824c801009f24c002a319e30000808013870ca36080b81145d000380802051012ec0802e08029c30006b48044d00ff4007e0c9e20005e083d93f00015c81321f29c000060813bbf001344805017b5a400c4,
  0x80266f002c58801494f3c00042080227306451c8036080848b000d30800c08026dd013fd8803c0806e7500c1c0800c08030bf002bb88070080001fc52ba88024080009d01ab80805c0457a8000c7f307000280b26200038080b6d7000370803c0778a8007c087aecd00018080420800be12d297c815e4306c000b4022948000408013d50dbbd0800e082d6430002a4845a0811bfd000300845208021e50006ec800a080aa4d000198800c025cb0003e081692d0001e4801c080028108002a102c13d001450111c0018080035f18976c803a0a5f3000141223c80016af07c400540831591000054804a0d4de0002825b870000cdc5d38001208005ad0144cc807e0800b5d030618806e08023270062e48010080921500068480c220af98001608070510139d480261e18a0002404d5e80004080002f055770801408130eb0019b8805e08023e3005a84805072e914001e08009eba7821080c4,
  0x807f13000dbc806e0800e350027f8800c061f7000a808036610004c0804607e3fc00020254300268080d4dd0001e0836e08ef5b100001c81c603a4280008062c78003a190bfc001e080391d04bc78800e080139d01051c80480ff1840004080c773000e7c80483ea9cc004e080108700feb880500800a9702a33880160800d79056b44801208015bb0287b8806808019491093d88012081a1d10000dc8066080c0d7003ad8800a08003fd080079d0048fd001408000c7130fb48042074ae800400802d71000fa8800c0f3bd00152080b213000724800a8c92f8001a0d458400849c589c00400801d870bbfec802c6f3eb4002a08000a708000b322ee31001808001b1080039703260100cc5129d8005e08020ed074b2c83180805a290003b48120081ac1d0006b4847a080f2ef004848804a0802bfd0a990480060800125b23d18801e2214f40028081560100093c8032bb51d8000471c67000140803e870017188010,
  0x83e87900005480685705cc00ea0829c0f00094082880800655050c30831808001670800515026f01002e0b336400180526140002042af000040800097db3d9880060a1250d00000c801a0801bd90d667880400802a2506805880321e0b3c003a03afb0004808499bd0000c0803c17ed58001a0809f7d009e84809a0831067000a2080060372e400fe0800d690050f8803a8ac9b4003008143470024548134080234500148480888255ac0026a9ae4000c60800829001cfc80ee0e8458003e32cb340016080029301dc7080fc3c6c7803de08004c70053648032d278e800180771f80064654f6000320804c5503abf4801e08001cf7c1800802a0800c8301ed34801e0c8d70005202672400781f91340110431f5400ae09534c9000020804c096732d0000188006080370100d8cc803c080efc300065480842d1794017c0e5c6c00060801343000c68809a,
  0x801cb7138bc080363e75d40064085578900009c8060b1df140186080017b00dd40812608012bf00350480740800347116d04805408005bf006044801213a1400048082815f0001d0808203e70c000807b52400160e9670002612a45c001e0b07841000008801205251c002201db8000d207c46400140800acf16354c804e0a11a350000088006080157f023824809c0800edb00601480040801b6b0024b4802a080198100aed8823a0800727043314810275960001fe080844f003b94834e0802a8b001d2880920800aab001aa480340803c5300225c804e6f93c0004e7a1b7c000e228548006608005fb03bbf4804c485d3c005a08000e3013830800e031564003c0803b210026bc800608002bd02e45080840824dcd000f68806008006fb021338800422a400009201a354000c63b3d40018082a4cf00005c805e08008330770b88174080051b048b7081340800b2d1ef72881d2,
  0x806ff500f5048018589eb4000e02af700058bba1c0001808000e3080089b0143d100560319840162ddae60001808003b3012d708046080089f38a18c800c08030590031ec801408008f9009fc480160800e9b003708803208002950058dc804c07b0b40068023eb40438034a8c00ba0800eed00266883240800641052900808e08006537e717c8018081966100024c8048058584004804809c0042080258100a170800c081213f000e88800208002a53d31e4800a08117df00066080d2080015d289fa4801e080008906a8008062085424d000244803a1a3e080014080078b00392080242833880046060dbc008a080028d0120d8802408018c7015d508032411df4004c402ad4000e08022a3001eb881e00801b9d0014a8818a08018b900d22480f0c1aab4011059eb5c004c1ed05c0054080049d93a0a480740860f5f0000dc80820801cb5010d8880360800d3d08b374801e01d2500038,
  0x4ea148000c08140fb0011f08012080014b160b1480060321a00024238aa80006081ede1000104804612624001580800fb5001910838e02d84c00140605e400a008000b3850314802408404d70000b4804a36733000362d58dc0004080025902a7448074dce124009a0685e000241b4098007a080094f0027c4835a080279504a59080a008002dd005f70802401a8980080087710b00012880463e982c00080800b1100b6e4810e095fb00034794fe80014080043f0096e080100803c5b001d40805a0850df100018c803e08007c900401080ac0801327006df8800603b58c00020800dab4328a8803404194000a84780b003740489280078081963d0005a8801c0800d130df62080120804963000384802aa3b018002008005cf25bed8805808044db02b788800c0875bb900006080122dd44c0006081b5c30001b0805a02c49c001e0800bf500a7408042,
  0x6215c002a055be8003a14243401040800f6b077b7c8142084d2030000a8835a023a6c02c40517d4026a830598006818d85800a808013af00719880180e5c2800041e6c0000060889e19000024804a0800bb72201e080602857a00012080153705df8c801c08041bd00cb348026386a88001e08004b100796480042eb7bc003c0fa1dc003e3f6a40001250be2c002a080240501b9888018696088007c08019ed0b74208020621820008ad521140012080094d0241588030080232f0030b8805a517f1c00b4085363500013c80360476c001600804e3500d80082b8160ad0044a4810ec000203cde800040800ef9002eb0802c033008006008a2df900005880ba08010c100238c800407eeac00327531a80030080e189001f7880460800b6f897e7c8042697428012657ac1400621dfd080048,
  0x34f4400263c311800361459940034080055103cb94805a0800c6172ab30803608001c949dc9481f40cb984019cc31824005408024f702517c8054cbc34c01380809af3001c5c8018035c1c0024052f440026035a8000060dd0bc003c0806f9d0006d48006080009d028870808408005e704ea88803008002a1273ff880a2082e2370002a4807008024b50009b4800e0800abd006b988048082427b0002a88046080341300b25c8012080296f00bf58809c083dc8700027083aa08011d103406480827df058030e1cd6b4018c07bdf4001c01dd8400180800aed88bd5c802a5469a800300800251080038b012dc9000808003cb3cb97880280800d3d0021488014080669b0006e080460806b5f002e2c802608f6689000038803408098b1000960804e01cd1c00a20809e870043808044800428003456757000180800a3900dfe0803608004ff026b2c806808002b30141d4807806017c003c,
  0x805411001d508052080892700407480aa0855e8006409885001bc200958009e137924000c8783e4009a04a670003683f97c003c0801ba704d784810e080469d01e030803e080732b00043c8028080022d065cf480a4034afc00f408009c706d974805c08de83500002c831e0800c4120c8c08156d9319c00646527f4000e080854b0004d0800a080302300068480320802eeb0021888034080023304b0f0802c042f08002e90dcec0104080006d02d7e4826a0803a130028c080f0080346d0017608006067cac000ad3cec0003001d82000060800e597194e480240816669003114805408033a105bd7c807211f700000601f0bc00180800f293ca77c802403b724002a08000a304c8d8801801e67800240800827013470808c080002b1a385880b408004cf0ea650802808000530709e0801e02d4ec00c2080080f0cfe20814814a150035008002410465508046,
  0x830b4d0000b4803c2ab5d400262779c0007002c2e001fe0805c2f001734806e080ae2b0001b8801c151fb0003e066f94005869867c000e066028000c08e7f0001e08023d5004aa4805450b55c019008000b32c802c814c01bf9400466b50f80018080019908002330bb9f9003248ef1400100800d031885bc804416555c00180840140024080d8a1000994801e23f198002408009ad003cd08022c91434000e87d67000fc4d1c080036053a14000c05cf6c00280813d1500083480bc080a099009d24807801af4401560800139016c10837808beb730000208004080878f014508801e08002b301b45c808c273c5c016608032e90162d88066274d640002080c15b000238801c568350002a0801d3f14838c801a08097510023c8802a36fd34000c0802fed00b8f4804c070b8400541aa24c00300800c9d0fd9148056,
  0x8011450039f880580802c0902d888800c0807e7900573081440802069000ee8807209abc9d00000c81c822f3a4001408000e3012e9c82bc9e2e5400180806fb5004c5c80f20800ef901978080280595b0002cc518480024805ed0005a080d4270047cc80943d0a4c009808001850663648102080009708001bb034d8101ba0270240014082aa43000244801c1c7c7c00140801c8b00b0b480180800f4d01040c80dc5162dc006e080250707bec080c450e54802ac05f220002405c4d8005c080006103296080220ec03400d8080de7d001fa481e8080045d4234f480ac08018c7002f9481ca2b445000060800abd07228c802e080010d080050b00ead9001208e60ed00006c80243353040014080040f005c84813e080f21b001ef880300a0f28001e08005a735893c800c125434000c080bd5f00383c800408001cf01d8d4804a0801d9f04661081b00802027001550814e085c2db00024c8216096f180012,
  0x8006a3039860804c08004cf00412880320800c770122b480460800043080026504477900800808321003de8808408093b3000190819c0800e71008ad881c803c828003605721c024c03cec400360806ee3009e88801a083f0fb0003d480d04c005c000c080b70500021c80fc0812947004554809639d0f8004203f06c000208008bd7682c08018787c30001e0802b4f009bec803608069a3000968800c080008b74c750803c06b198006c36db800084075878001c08000c701ecc081802affc004ac0801c3300ecd8801608042910007bc804a01f67800602ded08006403d860002605905400341bda64000e08006b90067d0805a080429d00121c801001e0b4003e080020b09e680800a0800f4f00d7ac804408005150cadb4800a06c750000208000c1080011b03f2ed004e04d7b000180809b1d004900802e080475d0074f4800c032f3400f84ac41400c0115e940012,
  0x8001f77218848002080bdef000340803408001850320b8801e2c3e44000e0804bf100c38080400804000044b49bc8001214407c00104c815c00320800fa1023b30801875b720004216fdfc004608008ef0a7790801201d4cc00261396600004202a58003c080102509882081e6080131939de24805c08079d5011af481000816a410004bc80380808e75006de4806024d6b40004027b7c003608005090061988024cd13d0005608044bd019ce48180045df40510c4465400760802a550006d8803e0818a4f00017c8004080090703750c8044080474d04330c802e08b451d0000308014275e88002a08021a1000dfc806c0800d011815ac803408002e30824c48018089244001411cb4c00d8a816b40004077604003c0801675022f8c80260dd9800046029484003c023e5c004e080201b02e860805a08002ab080032b028975006e08003b9342bf08018,
  0x3c8b4005a09ac000046080a17d000204808008d39400120800bc324cf7080a80a4900000a08039eb000d74809208038d501f558804e1fabdc001e08001df00f850803416fd88007249044c005a08008bf3910b080209e7af0001e080045511600c80ae0805e8b000598804606a25404d61da6e0003a0331bc00b40801fff001734805a08103910002d0800e08277930001c480cc08004eb07ff34810008083cb000c248042080001d173568804a088c21900013480ea0802077017ff0800402c418003808011f5014a88801808011fb007da8801c05e830006608004a96927b4803e8456c800300814f81000c28803c080074f01f1f080880816ed9000360803c08078e5001398805c08019b50082f0803c0803437010e288034096f90022404e9f80016080d4590002c4801a1beb78004008049df0003d881fe0807eeb0011ac8132799c98024880c6d8002e080253d0006b481ec,
  0x3066000260c0434000673d398004e08026c304b184805807182c019a080099b0020088076026e2c0150238c44001e31b540005608005cf031a9c800c08004e10505348028080183b13047c800808023290013c4807024699c008008012cd004ed48502081052f00202880122a6da4006e08009430035488028080010f080011b0172c9003e08071050074748066080eab90001a0803c080004704abe8804209973c00cc08088f3000f94801808001a30eed3c814208005b32a280880c60846d3b000084804a107ca80006080289f000a34800c0800281560a2c801608004450534188006082e5fb000144801e2ae160003206068c0046c64dd00024029cb801449a6860004a0825753000a7c802e085b76f000090800e08001c9092294805a025520003a08006d907b714850a032f280090265608006208046cf0086e480300b81b40012a944500004080438d002ef8807a,
  0x1c26000060800049080081503f33d001e09719f5000018804e1b6b940056363230000c12324800520800e2140a604807e05b008001408009a900353080361557ec004e692468001c08009c7004890801e080133712fa14802408017771b15e4805a0501d8009c0805215001a4080bc08067c100054882c808005d50061f8833c082e6910000c0819201f89c008c361e74001809145c004c08273970000b480620935d8001808003e500d708801c0800e87133350800201c864000a0818253000828801402267000163ea45c007e080028100cdc880ae084dadd00006c8014671e04001808006d902306c80040838d4005c3edf340072080062f02f330804c080031300bf58801a026c8c000a08275170000f08020073ab00024084e6a900006880dc0800a750035d083a81706a0003208092e70062cc8024080235903e954803614c188003c08008230023908178,
  0x804177000e9c80a0084a11d00003c8018080101f0024b4804468ad04004608098e3003f60804401a24801ea180000b2481b48096080005350485880201037f80064088f09b00003080020c574402980802947002964808c0801f010e240c811e0806d5d00c01880603b1ac8000208077d50056fc801c0802197012ad480d2c61038004e9a00a4001408009ad062dbc806a616dd000306df050002601f9dc0012080f87b000a408106756d2c00020ac310009408a1809000078801e080024b036d44800e08005930484d080ee098ef0300000c800208003730065f0804c080f2ff003228802a080187702c64c80780800e5700621c8014b454dc0006081cf9f000340802e0801a3f23480480420808fad002b20803e0803feb003a0485da1d2b3001763e390c01ae0be8a80012080040700e01c8026041fc800660f10e4000c02fb3c000608001cd00e588801eac9f7c0076,
  0x80b0530002e8804408ae8000220807e2b00042c809008006230049a480480689ac000e0800c11009e308240080102500325081480202e0009220479400240a1547d000014800a21552000983860b0000a0e36f400240893ca300006c80020800d3d0090b080a0080010d02cd30803e052384000abae880000c09ee9800600800b9b7459c883d80c31c801fa173414005411d7240010080ca010039e4806c0800e756bef148050080035b1381b4800a1d64f000060802a9d0ca76480380800b570300d48058082641f000174805609dcf5d00000880ee081202b00035481be08032e900548080b404d038006430de90005c6597f8001203568c00a6080f8770017b8803008f8b2d00004880240800251032580804a151b1c008a08001a302fa5880b853467800da6bf84c00dca50a440020512adc01fc08000c710497c80aa77c89000c6,
  0x800233080032902472100360d734c003c08003fb005cac800e08012b337e02080ba093844012a08000e3010b188302080824011e0817d2900010881e25bda4c0012080c9bf0003d0802a080c1e700049c800a0800709031a88800c48eeb0004e0805a1f00783c800e068be800220800d55008a6c8032400870005208014e3010914802008063b30017cc80d029c4e400f008004c110ff2c812e71d6500042577d5c000a04a6b80032134984000a033c00005c0258280084080220901d8c08064080280d0e02388092080443f00490481260c0a2801e622255c00c04efd04010208108d90001a8800a0e0d54001e03b058000c0800dfd041af0802a0d83b4001e0800161dcd940801a080420700470c83b22f9178006201ffe4000a08005fb016b30802a080015b07db7480c8080490d001dcc805edcb5700020080038f9475f0801c0280980018,
  0x86ba400096080036d01b2348162080003b12f030829a089b74d00002481862867100434080026b5ca7b8800601d45c00042c32d400240801b7f026b7480080c11a4002463f2fc0030401a74001e0800449567da88028080025908008ad008749002a08011ef029574800801fde400a22d8d2000420af3ac000ab88288005008032350388d8800c0800c0b01f250808a08029d50053d4800c1ac50400460d3098003c08000670764a08050080397d0009408006203ad40034080136d0567fc81940e44f400880efed4043a08247f3000220800608042190006dc807c0801edd0038c4801453cd440006080adf30001a8804c08003358d849080060800071080040f0b787d003e0806d9900e48880580800d3f13c7e8804401b730007820686000d6060894007e0800c83142728801ea5309c000c081f0b500099c80aa509290001e18f9d400ee0f2bc8000c,
  0x83337d000070812608028c101b67c801217b2e0007201e4b4003c90c32c004010a814001403b87c001802b15400300805d670012d4800c080a4cb0018dc800a080010d02af60800849b79000520800c7306b2148080081a7ad001e14837e4f02b0060ca08bc8006673ec34003008003fb00598480163c86400012043d1c001a080fc37000128802208051230002c4800c153a8c002c0802b550008cc801008080cb0031448024080022d20d8348012058518000e02287c004c1c3d340024065cc40054080008b0d29e48036103cc8001a344cb400040800fa3002dfc804e6f57c0006699207c001a0293c0000a6ea51c0066036f60000c371a48008c08026ad007270803a08066d1000b7c803c080095f005334800ecf69e80018049fa8005212fa5c0008040c3c002e0801a6b0034c88054,
  0xafbbc00160302a00096080239500209480a4ad4aac005821cb34002408003c720b56c804a088120000a0802eb70862ec83fc081d5e500008481642b34240010080d62d000204804208000b508004bd0263b900120827c070001d4801a0800599646430800a080122900ae3c80180800293213c2480f6080063d1ca5e080423babdc000e082d9370001c080309cb5a0000c0800101080030102d7b90028020e380062080026b334e5c802a03c62000360b1584004c03dc2c008c12642400f6b04fc80034080024b00a2f080561199a400ca03183003a20801ad700cc9c82e2081f1a70008b8819e32badc003c0985ec005c0802b6900169c800408001a3872a84800208003e54e35908048425ba0004208331a500004c80240815607000254802208002ef028cb08018056be00066180a1400181f3c8c0002198ca0003408116e7000138803e0802f6f008b7c8036,
  0x3f93c03c008005cb04ca34802a080001f0800313121e61000e08002b3018e3c8042080303b000b0080dc21b898001a32125c000a496b00001808000b50e13f0801408024f7001138807208db43100004c800a080067920ceb0800208011ef00152c808a0816bd30003b88052137f040008081b9b90000d48060080205100185c810809939400d208002cf015fd0811a030994007c08001e7db0ffc80123c4c20014a01d0f400e4080184922950c812e080da15007e2884a4354ee0000a058aac003e1276d00010080e53f000e708018080091d016140804e084086100003c80267967c80010021d98003c037a400018080166f000ab080180800277080032b012d2100300800b57618f00802cbf31b80078080535d0006c8801e257dac00242c1e7400640803707017d54802c0f77440006044408008208007db003174801e080f7a5000ca8800c0801127002cd080020809ab700446c8090,
  0x8b1eab000014806408004eb00dee4800e03b008000408000e315ba9080780800c5b503d0080c20930ec00460800a1f104df08024080a561001f98803c10aaf0003e0429140078082ca9100008c80280806f9b00dc14825a1f4a40019c08483df00010881dc080e62100235081980800a31002ba081ce386864001208b2200046194724003224e1d0002a0800101030afc807c08001b7049614804a08003df23ec7080280ca8c0000c080e2c1000168802c08001e7080036d036a31000a080033500fef4803813a024000a0817b5d0029b8801863f978003cd1b4d000920806929006af4801c0bb9ec002a0814c230001e0802c08004cd18fcf880b202408400120807a5900618080027229bc000ab955d8001e08002a101bb1c82041c6f4401d03cde34006430bc640006082b583000210807208007730126fc802a0301c8003008001e7025ae88024cd95f000ae,
  0x9462440084080032b28fc1c8016080018d04420880020a589c001c0351cc006068733c003c0d0284000e27237800be0806a8700138c8102080024bb916a8837407ac2001d20800eef010284802a41cb08002a060d44003818f61400ee02152802a80803c35012578800ca5c260001c0a5dc8004a080872f00022c801209961000042a3918001418c580001c01ea68003002f328005c08008f905cb10802408008bd1c29c88060080011908001c11373f9005a080085302e724804008007270070a4800608004d509061880380806ff70002a8804e08053230004fc8016080149f0bf6d080ae083fac018e03ecc8046c080ca7f007020822a06c914016c921f9c007a0801169019cc080180802fd100133080040c7bd80030080112d0a24688014080229d000c80801edd28f4000a049a70006e4fed54002a0c9b000012,
  0x8000ad072ba0812e09318c900001c803c0436cc01480cafbc0008083b3c000a0800b2379fa58807a12e774000402e92c0044081b149000344808a08000710a564080304c7e6000f00802f75002180801e085cfed00004c800a0a91d000540801f4b00cd38801a0815fa30007fc80040801115270504807ecba99001041099e8019c77f3d0000c08006b9004188800c6df3e0004401a69800a80f14c800400814137002928804acf5aac00221906b0002008023510008b080a802caa003fc088e980024044ae000220802ddf00057c804808004cd091fa480300ca8cc003c57ec0400601698840036792bb8003c034dd000440381f8001c08002a1038d9080540801a1106b028805a08048a1004404807a2dbc800004080039700844880060c488400ae080008b144690801808004270085e0801e3f558c00ec,
  0x403c04005a03f1e8002408002f5007b80806a080033765499c81d40807af900519c8038106b0400600804d3300a76c808a0e444000c4080065b5465b8806e086783700023c8010084d0dd0001a4802a080501d02ff2880380871e80010080157d0a22b8802c033500005a0801bbf012c44803c02030c036ac3db0000985164f000c420668800725e9c2c017a08041150283b080e408000e908004cd03e32900e408013570046e080f20a85fc00184666b400120baf88002a42dfe40018070a2c003c0801163004f94805422c2940042080045d01148080d80368b000be027a44001e080d981001038801808066c5002988800e04a23c0010080392f0015fc803c0801fe1002b8c805c08001d304eafc801e23ec40039abe3b8401c4080033500670480360800a631f1c08802808096fd001368800c082fce90000f080300807d3900033080320f68e40106,
  0x5a6bf402d00b354402ee083c7310001c88002080f6df00037480220800133080025900bc11004a0800d2b20e114806008002bd04a7dc804208249f10001d8800ac37c14003c04514400ce084268b000410802208003010c8e2c80800800509004edc82aa0803ff1003df880f0080033d1274288008025c18006604ddec006adabb780014b46860001e08009250af334803a08000b3080035504a91100382aa48000120803bb9007dbc80a008d4647000024812e08000bf0800133023cc101900382e001c2090a44001a08014e3000d48800c080a5df0032b0803a080042d003804801e08001155e97a0800c110928001208005e7002d3c80207409cc0066080ae59000148807e080063d057f94801e0801cb50867e0810c080069d3191e8848294d65c000a08001bb0bbf50800801df600012062fa4006608001c100839080283269a0003c08002b30090d880541d9400004208010f100111c806208003a9010bb8801e,
  0x4845000a82205c000d208001cd4d6b14808008005cf6b47ac808208018ad03b26880300a73e8001408034970040f0800a04c8e4001e08000b5080025706bdc10020080044300e600801208006f106a1b480540715e4006422c17c00140cf23c011e080187f004de88020080aa57000e38834c080003b0c621080f0080098900cf9080440835fad00068880de0800a852bf06c830008000490898848010742b5400240802ea5002fdc801408009050019e4802808028610012b4811408005cb2c2fa480960803cdf000ac880624e7804003c14ed5400460805b49008a9080540806f1f01bd38801e08002570063848062b233d8002a0815edd0001b4804e08002f501ffb880780474c8010e08003970071d483180816e41001604801c08041bf004b3c805408018f50094bc800608000978f34f0802603584c002e1ed2d80072080112d005b448032080033d3d5b208042080c28f009ee4801041df84003001c0740054,
  0x6fb35800aa27f4b40136167fe8003008009c706637880440800b2d00182080ae080c02900563c806408016130016ec809e0800c2502b0c0807261c07c0010080023908004a301863d004e080d369003c608084080010f0f32288030080b9990096d881ec4808a0000c0805abb0002e8809818632800785ca728001e0d8c4c013c08251830001a480f80802ce9033fec824608664ab000028800c0803ec300ec2080820801a870009e4800c1334dc00060f2c8800f208008a5001a5c814208001b700c0f08012080163d00db3c806e4cf5d000126fe97400300802f09000b8c80645a89c400ce03b90800b80800c2f36f07880e6080518900290c800c084b2cf00017c8082cf3a5000320801c4f007364850e0eb8f0003c12a338000804fb58000a39e46c001e59e8d8000c08002e700d4a0809201cafc0012055a1801e0d13df800ba0802fb3013f1c800a,
  0x81208b004ab4800a080153d364ba8800605432400240814791002574801808052bb00042c800608003590800503006e8900080ae42f1000008803408004c7004b3080440801cc90016888042080abd70001ac800414a51c00740800a3902140480101d9d6c001401da340076080036d183000800c08002ef0800305019009008c080134f08e81080b445dfd8012a08000e36685d48318080f4ed000dec83e49588b4005a2ed35800960802d6500ffb480020800a7f31ddf880240548f0003c0adbc7100000880b4031bd0000a080368b00324c80380802a1d0046048006c23f8000485e5770008a08236f30001cc806601d210003408010af3072188054098700005c080006508000979b46c9004808051b90218c88012080144d012214809a0805d4700282081ac080384b01d0c8801226537c00580b31540098da0e94001608004a969baa8801438f4d0002471bd1800ae06f92c009408001a508004c101647d01ce,
  0x744b00002a08003f55a6ab48010080006102c40c800c0800eed0175bc80846211ec00260b5d20002e08196750010ec806602c718001e08010690057e4805c095b25700003483700809ce9005bd482900675bc009a0800a5700a830802408453f50000d88020080006b080051108d299000408000df080049d01bb410006205c74001e08000fb9c196882700800a393efec880ea031cbc00021f5f40003a1d6a54000e5536d0000cd8f098007e19e77c0016080e25b000db0808a08000c701e21c80200803dbb00040c80101478f400c2080005304dc088028407ad8004408014bd0077608040025ce0010a5f619400360804be5000ce080fa2c0ff4000e979a30007c0961c8009e980c9c00360800f290590f0815c09e108010c0804b85000d2082f6080268f002144843810b49c0036081b15b000f68800a4ddf0c00e4080006b080075703f805004e08004a3121020804a,
  0x8008515a1c00801ec7835c00060801837005258801c0800a67005880802a2bb90c000c0fda6400a81fbf6c0090111b3400cc044454006e217fd000ae08005f301daf4872608003cb04dab88010080164f2f25a8803833dd480024a89850001e08001a501f1bc80041756a40060080128f04ac04809609fd800018080166d052650801830fc60003c0806845013db880a208000b5080018d0260ad001e295e78003c08002f900c99080081db1200084427d6800466a4fdc004a08055510005188022b6f66400180c02040012080064100d3e0805c0800e750044188174080004712e8c081f8075a70013208037a9008dc4800a040d28001e081837700270c806c27fef400fc0271d40122096cc800780800b1b02f048816e050d340016b81310002a67e05400684826cc000404620c002a08001fd0234f08008,
  0x8010c1001a08808a08a38e3000064801e08007131ef898807008338e90001f8808ab0ba1c000c0800d4f0038dc8012080062fc91788802a0612fc0230080011913ef1c831c0804bbf0005c4802c96c494006c080065306384480160800277906f3080241fec18001a0414d4001e080076d04a918804c1800005080001f339d21402c6dbd28005a5a1064004012bc940024080060d19911c803c0d338c00960980b80042082655500029480e018a0cc004c2b7b2c013408018e500791c801008052ff0033e4806e080a10500e2e880a808008ad001e98803a080038b0800773003f85000224bce000a8080568f000eb08022080217301e3e4803c24fad400ea080063dc48b40803c080024b08004d500c0d9002a0890e470000b480723313b0005402f4d8030e01a6440108277da400540801e0100334c812c080772d006764804008005273869c48042c5d79800ba080788b003a1480560801723004bc880cc,
  0x8042dd00570c8150080026927b0c4801a08021fb0017d880282e6c98003808000530a0988801201ec5c000a08243130000908020080281b01225080b408008dd00fa788030080e7c50072e8803c229a30009008309410000708006080263b008ac4800609e8a8005a26ade40006080224b0deff8806c56db60022c080287500442882040c33c0002c3203780018133298004608004190082a4801a08002515711088006080ad45005654800a02b18800a8643de8000e143ca4002a0e8ce8001008000951e5028803e08003ad014f5c802a08008e9029e4880223d107c0234080187f044c7c813e080028300ac8080201bc140004801d5d00024074ba8003a0800c1100b8bc80060800af1020bc8814a0388a400920800d130014508102080035f09c0d4803c167cec003608a279d0000388028080c1e700727880480802ba5009f78807e7c90d400f208797c30000588168,
  0x80047f004fbc80a40a23c4002e080007f612a808098245b3000360d489c004c35d50400080644d4002a080041b00b7e8805a080017500b89c80b2080017f00bb50813208005ad0af9d480120800827c628c882280801ef700118881020766a4022e07c0380336080be93000504803208009fda06c58806601caec00220805035006e88804a103364001ebe6048001e23bb0400060801d090065208004080013d886f98803e27d9240024080010f0541dc80de080df4b003d888024201d30004c08004bd0049f880740fb590001e195514000a080043f4f29008020080330707514080060800dc903d80480180804ab1004334806a8b8cf000560802c2f0008bc807c11f0c400f008035a103a9d4801e0806f4d00657080960801e6d0016a4800e161d080012080151f06d1b480300800a610476fc800617aec8006c0800a8106d340800c0a601770000088042080a26b0021d48034,
  0x1d280c00b00db6d4019808097eb00fd6481ba081e29b00010881280972b71000028801c045090000c237cd8004a08002bd060b5480100809caf006504800e0467d8001033010800f808006fb0afce880ae088195500005c82820800293041518816c0805d130031208108082931b000090804804068000260a721c001c0800e7d004344803612d5f0000808822e3000080801c050e3800623e749c00520801a89000960803606734400321d1fb00046080489b0061ec8050080aa950006d4804c080028143c9d4800e0523d001f008065a500771080264e12dc00a6080101f005c28801a2c8b5c0070080285104a28c80480f97d40092081b97f0001908174070708029a4a0c440040080417b03783c821208a22710000b081c00e8350000c080011503bb08800208002d706f9448006081a7010000c8802874ecf8001e080194911ce5c803e62a880002e,
  0x8008710030d8801a79e53c00340463bc0038ce42d400821e0d3800020227a40160080010114ea9480b008080ad00732480100801c0900140480180615b40018080ed1f0002348038089e9c00dc01b7a4001a2e4ba800a008007bb00f4f8803208096a100119c80280618840030087e3df00017480ec0429bc00b4cdd4d40084081da9d000cbc84f8aa66a40042c18f0800100802bbd001d588024080006708001250371410066080b17900b22c801e13dfb8000c080006d080009d1517a1000e0aca0c002893b064001ac4de00004c2464680216080147100432c81d60478d0001c0800dff2b44a8801a11eabc000a0803c4f00363080e60d4ec40010084717f0000fc806c0a5984006208e8a0b000028800a08005656ca2b480e412d38c00063e9be000e41b0e28001a0803079001214801608002ddd0261880020804d5100112c804c,
  0x80047f005a00821e08002e31c59ac82e60801669004938805620000074162348012657d8800368aa9340142080009d0af21880560801b6b001f04800a5f5fc800540801537023310803008108230006f080142ad2b80006153cac001e0800557174200800c08026ad051ba8809a0800287022cbc801a0f488000f0082761d000aa0808a3057a400282b038c002a0e57b8002a0801db311c61c80ba98eda001a631cd74000402568c009e08867bb000070809c0dfda802e62775cc002a021f7800320963740066080319906e278803c0800ae52615f08010080082900e3d0806608005578fbfa4805a080067f00279080f008010af372e108006080b3a5009c6c803e08001250f45388072080156b00f0ac82f440a5c4003a12da58004a08003a9005b3480063b8388008e0e093400500806c770006048004974cf400b408062830046ec824208000a70aac3881d8,
  0x80858700556c80e20801cc90c7c68812008001b1050358801808012b30116888032080014b01c9f4810209aba0001c0ffe2800428c14d40056195118001ebe0a14002808058f100666c81d40801025036a14800608e6431000018802c07306000fa0802335000d1481320800295080034700781900c2be3bdc007e1540e80030080dcbd0065d8804e08003f542d36c800408000e503054c8056cd8818006c080074b4ccf0080540807fed002c68801c080010701b12080840800fbb0335e8814c080036d0cbf80829a092959b00001480ac2465c4000608136f100064882d2086b3c002a0800db7004f30805808015f73143408002080015d00a33c800a080061f00838880020c4fdcd0000048040080271703fe64800203aca00048080010d080044f00e53100c40486180104195880007208006fd026fbc80c61a09500034045108000608037df01242c800c577f7400c828d0fc00b809a078f00000c8042,
  0x80f7d30013a080ba080901700215c81c608015670ae1e08170080010f0cd9008006aa29b400880800313080035b023cf500620da5a00012080064d3af26481860830f79000230831008000891a92b08054080183703fdc8803c08104f9000b1080aa0bf03c0006082f3b70008b0804632241c000e080024b00762880283b0988009c0806ac9018ea08036080074f26805c802c21278c005808007db08008f9001fa500020800a210afdf8804e1a22dc011208001eb080029301642901b60800eb920913c807a16ecc800e4086c08500004085640bb85800a603a5cc0002ab00b800642ab16000127c7c04000e03c9e000341a6838000e080005308000c50954c50024522064009014a47c000a080035b0046e080661049c400020800a938d493080520800fd160beec80243830c4002cbc240c0006080030103db8080220803b1b014b74802c034234004273e220007606738c023c,
  0x801d71032fc8835a01a26400660800bc3002f088018086562900005880400800397c42fa88036020c1c003c095160d00000c80060878305000198802408004cf008a308006080267b0015cc82d8a56c8c02be0dc98800a8190f480006081a975002294800a08149db000138802c05bb50002808002f592bc8080480800e3b00e790801ec29ebc005a08000df0951008020080026b15484080340800c6d029b3881b87c89c8022c0801d7d1261508012080a3ff0009fc80187819a4000c083aa810002ac8074080204700233c804008009f5011ba480140be354006c14801c0370080227f003984816808002650242648006270000000608032990023348030297ec400380e1f3400102490540068a5d1fc004c41073c000e737680001008168d1000120803808091f1005410807008004a90603f08008080db9100140080280801f750b2110803203db94002208002331bd8188014,
  0x807baf006ce880040801e2f002f70803c0a28b8000e08005033db40c80a008000a307bf6c803808200290003948054186e5c00cca3f4fc03720acc58035a612c14000c0a66fc0082080a04f0006d8804e08c6ac004208008f90e70d88096080524300a8cc801408004550047e4809a08011a5009a5080140800b1b009b088046080065500294c8150497904000608aa281000030801e0800fa301c464801a0800151021700802208140570032ac8056086f821000190803608387d30000ec80640801e4f0011ac8006080083f005cd0812e08005111a6aac804c02b6d400c0080597b00288c80185fbb2400ea08109030013f8804a628b4c01840800cb900dfd480d2037de8015e080160f024644807c08059d1010224804a259190002e627edc006808003010468bc800a9043b000ec31f7c8001808235b1000508805408626000761271f4002664be0800a2082382b000c448096,
  0x87e1eb00002880fa080663b00864c84bc17d02400080800577a749dc800c103c840030a3375c000a080f269001b3080148128d800a204e2d4003c141a94001008017f50063b4808c035fe40340080024b1051448030080a98500375c8024080075502174480260801b7f0edf20805a24518c0012080823f013a38801e080002f08004a90604b50052080227502bf688048080008b08001c108e8a900140800f17055090803a0354b40026080112705519082f236948c0006080102508a48080260cc7b1b000004800a1804e0006808047e100abd080162cb92c01b808002a10358ac82c20800be100843080c6084f47d0001d481ec0801c1307e0548012089cf89000018801e0c4f8c00066e9520000808003e5012e9080245842e800480216880012080127d00e06c8022080024b80cfd08038d8986000700800259026ac0802c025bf8002e0c47ac0026086b43d0001c08006081363f000164807e,
  0x80269f01471080060800fad03f6ec801e0800185717d4880280800ce3001ba883f2080009d01b1ac803a0260a0002a0806ef9001dc48086080001324794080ba3a4bac003060f40c006a08019a303e0e88030152118002004f7a8003a080daf5004f8c8006080403f03808880241351b0001e0b583c001a080705100e74080d608031ff00861c837401ce0400240801da702cbc48040081663700081c80740c0832f00000480ea0804855000928800a0a7115700000c823c08012410dc15480460800035388650805a06dbb40098080360702553480de08018b305dcd08010080f4990000f080780800e1d2daaa080681745f0000a51812400361b7170002a080b56f00021c803608069c50041d0803c02533804a6080136d004964801208001c102a3f8803a080300104338c800c0800c5b03dd7c8078d09884001a0ebe580046080d21f00051c8018666dbc00060871fa5000090800e33374c004e,
  0xa357dc00a0080144d00e93484a06a852c001c08071c3000a4480240800191029c64803808013191cf634803a08016c3015198800c080089b37f4a0801a08002ab750ae480120841d310000f88064080137b001d40801808000d3011cd0815e08020b900cd8480a818acf4003407c05c0096cd6fb0003e0adcfc00460805deb0011888060020418000202a85400a20b41a003061e8074006614273800c0080019908003290119c901f009a51800b60801d630a3f0c81540d965c008408001cf00bb14801e08021c112c7b08044b30d080004081fef7000240800808002a508002dd01f3f10006a04e1c00040818ba10011dc802ab02158001408000df08002830556a1001016f800007211cebc0012377c58008a08003290282e48018080efe9001944801e0446b800969f5bec00861d7dc000ea06941c035e57e910000608002c5053ebc80320801073042a408018,
  0x800e096abfc0805a04ed74002a0800ffd2910a88018053b08002c08008e9137330802e080125f008f94803866646c0064089521f00003c81e247409800460803d1b000c548030080115903deb480440800fb501538c8042080327500376080041ce6a800320b9586d00000480be08039dd0008b8803e081b8c00307bc5bc05f20800c7701e9d880b605d3bc0078bb355c0030084832f000064801c081f90100009c802008155e3001e8c800408001a308001df00e425002408001cd08001fd02da15006e0813c91000208801c08004fd549d20802008001e7013060800a08691f300003c804408077c500263c80163023e8000c090780000808005db014b9081200ac3300022d4e3bc007a080028d07d198802e0ccd440012081be650005e8807e0431f4007208091f900091880fe01cf1c0156080254b007d3080e2080132704331480140804a6b00256c8094080127915aa34802c08000a701d084802e08023f3002da881a6,
  0x194a9c00b473fcbc0096987c18002623c05c002e080161901dbb08008080074f35bcc0800a09367ff00000c8056171e00001e08008c305750c806619bf68001802016800420822025000ba4801217132000220803e0500e85c805c0801b3707759480180808840040c5759400627a1bb004b408003b300a128817a08000c1040194802608cc0800220800871010ddc80ce1f3088008e04a094001408005bf080063d0064350024080385f062edc80160803d970004b08078080009d27ee808012080159b10b9fc80060800fd90083d0800e49843400360800e8f0977f880300800d4f4d47e881020e1d9c00540807e7100178c80fa696eb8009c08023510190b0801a0b45e4004c084417d00003c8018080010d080026b04263d00060800bfb0becf8807a0801afb007bec86a20581b00046080018d02565c805a5f37f000200742f000605158d000100d5db00018,
  0xc4fc2000781ee97000665d6dd40042081f3730001208002080241900071c805e0545a0007e08008bf26efbc80180808c4700ba8481040ffc7c060a0800b8906c04880bc0829bdb000220801008001df029ac0805a080add50028448050080156502c674801808477c001e373880001803cb50001008003f101a67080540800907004db88078135c48002a0362dc00620803fad003680805208382ff0000848042080078b119fb8805408041350099908036729cfc00140800cb301cf6481421070e8008c047680005a0917b150000148004080050302f8ec801a0800d0f48a2b0800c0803b2d01b028804c08002830ac920800c080041b00ceb8807a0d789c00300800cbb003aac80160802033000a088008080010d261e48801e06d18c0070358074002608005ad0106d081a20848a33000054836608001190183c08372080040f11ad14800e3215c000a8080062b004fd0800c02040800a6,
  0x803c430006a88026080052f006734801208000d30434488034080044f745ef08012094f6b900000c803c05a6e4003811d824002809bd9c00e6080034703eb58804e08001f7088ea4800ca0669c0040085eff70000e480500801e1700095c804c08759400060b71b000020800c8321f74c808a08008230355488048082951b0003388060174e380016080aa3b0009248048683f6400bc08038cf0447dc82d009e96c0468080570b009a348016080005908000656493f9001e047f04001808000a70223d4804a082dd8b0004e8803408008f5739dd0803e080eedf000464803408007d33a8fb480420802b4f0cda2880120544ec002a080c4eb004830802a0801b59146a0c806c0806bbd000d5c8152089c50500002080162fad8c006e0802cad00714880400800bc3081048800e080025100c3d481000b47a40026029e700024080193300a10880040800a9f001e6080bc867388002a08007db020614803404377c0006,
  0x8031a90009cc80920fc668004e2410c400d802a6640010080005993f39c801e4cdac000380800035080010d8be2f10078022ba000c608049e10019ac80de0ed2380036c9c2cc0058080305900066c808021cadc00a215950803e8083fab7000048801e5a885c00200c4e1e9000004801010b42c0008080028d08004ff014abd001612fed000a808000fb04c740838477dbb800320800a49005b9c8052100009d0f771080080808cc5001de080100388800122080013d08001a5026ca5001e080023b0107008054620bb80016034a1c005a083181900007880182cf748000608002a103519c800e9fc920002e03546c001808000bf04a4b48024080103f02a24c803c020f1c001422900c0018081624f00011c804c0801fb5039c9c80082d59cc00ea81cb000058082ae2f0000f082d209538c023208001cf007fc8816e0800e9b00dee4824c17fc940036,
  0x800595019b30801e08000e92c6d248030378d2c0026021448000c0c6610003a08025430e8bb48042090febb000048801a080078d35b22c801208006ad010ca0825008005573f7c808036083f7f9000174800e08002510098d8806009429c900003880ae0803599001534806a0810b610001f881980800abd19375883fc080150b009ae08048082513f000c9080420e964c0032081110b001b0880180a9d9f10000088046023d54002c5cb934000c0efaec000408036530247ec802404257c0126080013908001d3010e61019408db9d10000588006068c5c00360800277030a008024080128f014788803a0800b8900383480da080ab11002210807808063ef0053208034191628000214f9bc002e08a138004a049364003003f7e400600c824c007008023e300f21c840e26bff8005a0800a610750fc800c0806b2d00828c82a0505ac4017408006a100d0bc80140bfd0b1000004801e0d46900022,
  0x20c9e00004080722f0147d8801a0805d0501828c8046080c5a1000198809626823c02ee080354101a910800e64c37c00302bc58c0012080069d01e7908036bbe9340028129084001e402948003c08003d11911c080d48f210800588b6ff8014a080a35100618c80c0297c6c01700304ac02b808035bf002c1480060800851005f68801262b414000a0eea40000c0797880036077c1c0002087d2e5000028801e080071f00224c801c02b44c003208003a962b36080182fe570000a074d8400141c4cd4005a682b40026851561003562cd7fc00b2080025f080060700aaa1000c08e3c570000488008232eb8007003cc18012c0800683043b00801e0801c5506b1cc81340405c4002a080a0b7000428802a965344001e08003370e54d880460801ab90a0fec802408ebfc00020726e000e40344180034,
  0x3f92700044082b6e50001e8802e080e7cd0006e480d2201e280002081157f001e648048d4a3c400280804ded01e27c802615af1800161661f4004401fa2c002a01bf10004808001611cd3208100031ce0015208084610062b4811208034e1007128834e080229d080acc801405c5f4001e080240b000718803c08001e7080033702542100040800959bc1d9880d408009ef005570809c08542350001b8809a0800dbd0ffe9480360800cb32a33a8803c08cf499000060805a697cbc000e0802fc3001ed081b608003ad010f7c81066758e800c60800713325a64800e060fd000360804c7303d3fc8022102f00006008002cf0096c08002080f94f0029a4801e08000d3051e00806c03c6e800f60801ee3001dcc8456080201d001ff0804ca93b480020080008901ce98803408010910075908062080325d003b6c804608005c902dc00800608009890079d4807e0802a650052988012086818f000204800c080026b072d2c800e,
  0x6369b400200844d9b000104803a645948003e080cb050015f480040800b511e9ef4804e08039eb0052c880782d20b801885fc2e8030a0820ce10000cc812008005bf5f9664808c0800f5309b6cc800a08006d916b5e880903c0a380008080025703b9f8802a0432640006080016f2566d8801601b024015e080263f001c008100053a0000ea080c97d0030e4808a08094b500133880302dec88000c2293e00026082e2f100014c80b4b39fec00780dc07c00340a42a40014316514003c0802c17003afc802219a010000e13f3f4006a08002810075c0808004acc00048080214900173080a608004cd008994825a601ff00346080059f0d724481620812eb3001ce0804aa9fa6c007e0e8bd0001029d150003ebafc8c003c0d724c00100803367027474803e080144d00cee080340beba8003ec1d88400404b53dc0006,
  0x814ced00167c802e08a9adb000018800601a9640008080065b02020480dc0c6a7400d802b194000604c0680014080365302a08080662642a40006081c91f000128800c034030000a02b944001401dbb4004e0afa48007e0338cc01181c958401d00801639000a6c807c08000e312234c832c0802dc702905c80047c80540002080037394e8f08012084821100030480780819b7900043c80ae08000a3080058f01682100942204e8002c9d532000420634fc007c2306ac0036080e32300175880064be55c0036081ef130009c0805608923400f43b6b14011408011d1006684810e430ab8003851bc38001c08000b5020f40800e01a78c00a208017b90014e080ea0802ce304ce5c801e0800cb9023cf082dc08004fd008408805e24d11c002408006170a1acc801e080014b00bec8804409970f9000010804608011590190bc802c080214f000e5c8010,
  0x8005ab0095ac801e033f78001e0800c9d270b7c80500805c7500b2c480a6080011b080014b07485100c60743940048080682d02427c8012894ed0000808004d50091a0800410d388008a08004c10243cc800c08003f501ca1c80123582a80024203b80002c296c48003c0801727011930844408026cb0a0918844235ec8c00267052680070080094d00fa988008080141b000c688028153648007801fff800500aaf3b3000008802a080c73900041c8012081d7550000b0802a08463b500007c802e08011ab1cc320800e7a3434001c084add30000548012080280d0084a8805c06a970002a080405d000d7c800404e99c004a01b5c0002802b830007e1e84cc00a40a679c002e08029690d4970806e28c37c00be08a88c900001881a4080078d00291080723db62400080307b403fa0803e77001de880fc723210000e1689f4005408032cb058a9c803c,
  0x4e5460003e49a0fc006c172ae401c2080031d00a53883543cb4a000c608035dd008f6c802208004c7003150809c1e8838000e080016f00d364801c08116a1000744800801b5b400520800305371c708032080222b00c044828208005c9008918802e064a1c001e07f05000420800c83002004802c0800053057e3c800601b598000a03d8cc001a0832d55000460800a0d085400d208058a30029b8804808005b3137e08810a08045c007001cfd4002a0415b00014080142f0031b8801008c6e800360802fe7001584802408003c7006d8c804a080782b000f8080820801d870028bc81220800371199b98812a0b205c038c946b34034208089c30008d880ba080169f038e048052180000708000fb25599100143d4398002a080010f0262cc80940808bdb006dec800c080959b0002648006080253d01f66880780800f6b0195d88036080098f04b39c80380802ff9001a3c802a559c18003a,
  0x88a800030080032901ac208058080dea1000450807a0809a4f000f64802208001b11fea98800e09f63400428fd908003008089ef002758801609c00c003008001df018d8c80441bc1b4005208019db089e8081e801c9300162b4ee5400f40814e13000174801894632c0038080430f000484801661ae6800540800a990632d080360800089080032b06678d00980808cab0099d48082022dd000f20801da703970c821c030fdc00e802000400b408003771b8c7c80ec4e07dc004e0816bb9000d88801e0803ee1039efc810008021af00e1e4800848a42401b6080013d03877080f4080637f003f7880960800aa900d08c800e0800e573f3440800403c1080024973d700018080c499002c408048034dd0002407be5800088511b8000a1b09840042080092502bbc080e00800107065780805a089ef150000bc800408086390004d4803853664400a2083cd810005f08058,
  0x26440000a054f6c00b60800337043b40809a01e7ec00b40be32c001e0800fa103c0188006112b6c001a01e57800300b71e49000008800a3ee74c007e08ee32d00001880180800b890014b880600750480012087da6d000024804208004bd011e20800603f9b40006b74e18004808008410098e8802065e59800243204b00058080ae9d004a4080cc04d9e800780792180008089cb23000028812c028730006c25e0f80088080259f004bd8817c0805e49007750811eba2f34001884a5fc001a080091d87979080400ecd900018080038b00b3a08020376220000a59e9bc008c080881f001a2c809004ddbc005e0ae3d8001e080009d04cbfc800e081c861000080807e4fff64007c066354020401f65c033002f1e4005608152b70000c880160826fd10008dc801e08002e70075f0808c080028700d2b8803c,
  0xa7e4a4007203bf18017e0800a6358044c807801ccbc0056080011b0a69008054617af800d606e31c006e1296b0004c080340f001e188008982748016e0ea51400480320b4003a5722c8000c0813e1f0000f08054080035b01ad1881640ce54001480801aa70104d0800c0807efb0009d8805a3e22cc020a9a9e9000060804cf300c6548194080391d005df482a40801979003a8c80380933f1500002c801c0801d090301a480261f64e000700800e7d0054008002082013500028c800a081abe1001c68803232258c00360f80f8007e0807361009cd4807e87f0a0000a68c9dc005a066468004e080089b13f53c8020080135d016ea4804e77b5e000489fa51004f876862001380801381286fd0803a05e1ac003008193df000294803c08000351934948062080fe8f0033a0805462af3800280800a750c08b8800208010c90e14048012,
  0x5334e80082080006b1ff9bc800c0800a490018848006080071319d34080501172e00036084c39900004c804e038768000a04f56c002659e0e8003c080043f005140803408012bf04cdb8809838ba6800060c5d6400b4080009505a33480a00800779058fd4800c0846b25000114801a0587d80042137b0c01b40803aa9000ec480a4082258b0000f4804c2fbc1400502cfd44001e07738000dc38812800da2723440060080243d000d1c806c0801e8900f3ec816e060da000de081d86900139c81660801b650009a88006080052905991c805a394038001402cc5000b20802f830077ac80240800eb900f51c80180803ae50013a48032083f2e30000d080d2080220f013ce480a60801387060c008072a617fc02a6080222114451080960800a618caf3c8192088380000c0800fa31caec88074080084100988080180caf9000300801bf7039050803408002a1020dd88086,
  0x8000b30cfab080e40242280060087c86d0000d8802a03c7bc001e0800061af88b88014615ad0001808013270174a0800a080069d037a4c8032041ae8005819d418006202119c010228bad001ba382a3400863e6b30007e71ebac006408002a506be2c804e0804f07005d30800c01dcb8002a0837bcd000174804e0840a801da453dec04c4080048b04a084800a116f5800a40815f29001cf0800c080069d0028288012c8c59c000408051b90002c4801e0801b6b00a3b080201fa9b000220804d2f000354803209eca80006ba1ab403d00716c4004a080139d003e38800408009c736aa40802008025f7000c80802208011ef01bc3c80da776038005808009490630d8800e23660c007e08fd4000342baaa8000614685c00f20800277138058c3f40801a4d05478080480801a11002d308024081807d0019c8800e7c2bd40012,
  0x8e4e000640802b990259688078080010100fbb8868608007bbbb9504804608002090800301007531003009729000541a7558006c38b350000c051a0800420800be9a59e7c80180808b09007584802008003371a858c8004080548f001c2c8032122be8000a0800f071b5fc4808c080015d0156ac8048081479d00125c801e0e81c00028023910004a2dc2840096080463d0453b08120080275f001750801008003f512ba308002080001f204f7c8030084760f00004c808202ddc800f6bb4ab4003603aa1000360836d79000054801a08016690c8a708090083e51b00017080161838340018080035f08f0dc8036045408001408004b149f3a0830c0807eeb0016b8851c080065500a550802808214000180244b00018080017b01d1608002570f1c00280800c3100c6fc806c080098501ad54800208000c708002f5073871001802c080001eb40224001c31cefc000208002dd2c0e1880dc,
  0x816a330002a885b606abb400200800071ab4a4480780805bf30043dc8096097868d00001080943446e80030080010f750af88030aa94a8000c21543000320836f890000dc805208221a1000468800c0cadd0000e080e101000364800a08005e700c54080020815b33000b5480b808e4dc0036080457d002be0806e650c740190080075115e82c817604029800580b7c78004e0800b9b0980348032080039700d7688040080004f33b29884e208053fb002f9c8078029df400fc080741b00095c801e13dae0001201c324003403e1e400540804ac5007efc805a08015490b5ea880540c6ff000128bd54400862032a0001e080015b012ca480600ef074001e01bd78009414bbc000547b1728002a080037383fab480aa01bf50001c08001eb080033d00db19009c0802a8b03c18080060801d9f04208480127204b0000c0be158007808000671d8d888074,
  0x80001d080007109ff6100360801dc50011dc806209112590000108066080c2cf00082482ce080453100175880140826491000160802e08008bf1ddfcc803c0800b298cdce4802008011a706a7d480180831a7700022c8018cef384000a693af800b60800f6b004f9c805807881c00480803611006054803004710c0002080a8290022d880160824ffd00014480200801acf005c7480060805dd70028f0801609a186300000c8024080084100345c801e1f4d6000b0080ce21000e00800408066b5001e18807a52948c0300080738d007dcc82ac1b1ccc008e08027770089708090080010f4002f080180800097027e40805a169d040002080420700a498800a08047510166148038081672f00100480120805e0d003ee080220800d03444da482120800f4d019828802e081934500039c80200800a49003fd4800a08030fb004b78804808023330110b8804208007c901b27c800201f090000a0802ba5001cd4800808014751afb04805e044fd000aa080157f000be48012,
  0x800199114c388016019e2400480cbcac004201de0800b6020f6c003a5ad7b80002080016f37b16c804e2a3598001e08b283500002c8054b4300400b2080028727ff60808617d6c4005e080101f002b38807a324b8c0046081b205000f78805c076fa00052264174079a01c868001e0800b1b00880480040801567002fc4801422c534001208c1280076079a7c00202e7c2c001608000c70b3760800608180550018248062080004908001510dbef100701ab350005c1582580006080008b0514c48010072a5c0026038a80001c04ada8000c08001a500b3708060087d65f000030800e08001f30173148006058c1800160800bb9004c2c807a02e3580184080c5d70005a080c00801db700e52080443ac118000a0800ffd149a2482b40801b91022504806a08001eb00a1e88078030d980096080013300ef94802c080009d080048106ff35003a,
  0x81898b0003c880b408004cf0113c08028b895f00042c1b00c0012080232901a4a8804808030950236e8809604b594004a240358000c0222e0000407b8e8000e23167c0018080085318e414828022afdc007408009712539848022080f0e9000120800c08060bb01441880241c9f8000868fc584002eaafb68003c080de4f002760809e9c4cdc00fc0800ac100751c801c080162500156c805a082d905000180809c08196d30008288056080107b081fc4800a3b6d480030aeb9b8003602b014006c0323ac00aa08070f901e730801c5cbc08000608080e10028bc804406ce24003c0800d550d394c804633fb40003039b8e0005c08203e70001588060075988001e063f1c0016072d8001768b468c05c860f8dc006008271130005dc801808002bd00a0748044081b5e700013c80d00800dff011814804e0803f650086d08014,
  0x80045d080047f005a31001208059ed00029480200cccf73000004801c08169df00030c803c080009d080037101ac350066284f700032192c2c00488cfcfc008819ad840014080f99d003124800a0800b2d003ed08048405000019a080161b00b7f48030499454001e6ece90000479d77800084deaf800a00807ed3000408801a08003fd01bcd480d60808df700022882e2080147501e0b4801e080092f0b56088020080094d002048807008041b7000768823a5e745400ea0805387026b5081aa024954004e2ec0e000080fdf700012bd81a4001e0830bc50005308004080163901156880266b6c8c004004d874001a03a0e800180800295015578814808042d3000678819a080edf70000f4800a08031b101ec60806c36e9580098080004f080025925119900a8028ac8003c080152b005b9081442cbf18002e08050b702090481a6080624b00076081f008023030006c0805008037f7000ee0803c,
  0x4697a4013e0800c6101afd88034032460006e0351ec001e7e0fb800220353ac0072080184d0aede08018,
]

theorem S0 : RSFrame.seg 52999852000000 52999852997894 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004415445510114545500450510450510515555150551544555554514515554515550115510515555455155551454455515554451555555555555555555555455550555555555555555455555555455555555555555555555555555555555555555555555555555555554555555555555555555455555555555455555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999851991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52999852000000 52999853000000 52999852997894 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004415445510114545500450510450510515555150551544555554514515554515550115510515555455155551454455515554451555555555555555555555455550555555555555555455555555455555555555555555555555555555555555555555555555555555554555555555555555555455555555555455555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999852 * 1000000 ≤ n → n < 52999853 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999852000000 52999851991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999852 <= b) (hhi : b < 52999853) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999852 52999853 RSData.cov b hb hlo hhi
