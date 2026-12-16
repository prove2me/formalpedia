-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065058
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:35.765809+00:00
-- url     : https://prove2.me/submissions/85560f68-c003-4d3e-9974-094d875289f9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065058. Every even n in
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
  0x8000e9080016135cfa100440f40780034c4c2f0005408028bd0104e880240801b9d007f80800808026c3001550802e080284900b79c801e22ac8800a4080181d005390803408001b101d1788090641b3800060801de102531480861094300090189d10003623577400100802c4105ca3c802a080008b080011513d49100360802e9d0055ec809e0a391803840802f4d0022c0843e0854d4002205808000240831f370008b8800c08092bf0023a0807208012af0022bc806808000970436cc8040080683f003bdc801e080005908005b304da9100240f4bd8007e08000950341c4808a08073e5013f68807e08016ed00f804803c08005576e144480020810b13000e6080540802fe70064a88060080059f003548802808033a1001068800e0803fd301888c80827e8c280018094998001a0266e40022080038f08003d10130e1000e02749c003008042e3000b2c80d60800a21001ae8801a08030950094fc8012068a2000a6081d34b0000fc95ce,
  0x24640002a1df4ac001208076df011fc8800a01eb4c0036060438002002ce78001e0c95dbb00000480060800e35001040801c1c774800720800e2f08e4dc802008600a100005c800a081c30d00093080600802dc503363080aa080188509c70c805e08006d350c400817a08028f704584c871408001150fc92480f608000a3080021d01fab90002030b5c001c04fb3c00200224a4002408969890000a4803437125c001408011a1009d1c800c0254b4001c01ffa400080800d69059f8c805a0802b4b001150801e084361f00029c804008023290a83fc805c02a5cc005408000c508008210146b5004805a0dc001ca78584000208018c7002a5880b8019f0800426a1814006e0801f9904e45880120273d4000a080f11b0007e080540818b350000a880e60ac174013e0800617004d308366033914037c08008ef006564806c084e4010000b4804a1aeb800006080066502e25c800a,
  0x1ceb8000c0867b910002308096080f0d3001fcc80542a3b6c0004082d5f900039c803608e55df00001880aa0800b23002a8c80b233ccf0003008011a5000ed085d80824ba70000e0803016d800000a081214300045c809e080092f4ca2708046b0fa54002603ca48000a22e93c000c99177c00120800a97c6349880600800af1a27e18801e08002e324690c80920895725000028803c08123710005f0810e1b7dbc00640802cdb01296c80720800745433e488072d4741400140bf3440132046aa800060ce5cc00361dddc00060080174102b480802808037df078870801408016e1244348805808001c940dad880180d3578007408001cf00c2c080884f8e70006c0800eb714077881be58d43402800812f4f000b9483b0080606500317c8012080019101dd58800a2df5dc00360800a85031518809c08000e508003a101e9610030080062327bac080d226c31c00020800f6b001b08806c,
  0x800b9b0c0c5080060583dc0006041738007e080052f01000480180800089055a5c8028046c8c00c2080068509876882b6025d4c04b20805e570017188024091a000004665cb8001e0818bad00183c804a080c3c7000338800c0801c3d03ff7080c608009c700fe54806a08002870242d0800608022e10021848032280640008e0800b03018f3c80327f1740001208003e5a97c84801c083270b00024c800e08016bd02120880e40d7c8001260805c8900214c80460801bc501a8f8801a31abb4004608007eb0c2f88801e0800e2711540481da08002930576d88122060754001208005cb3cac1085440801159265188800cd7f8b00014031958000a0802c0f06dc5c80320e3bf000a8080000b302000805408a06e7000038802204b05400201abef40030080a9df0079dc8004080082900e514808408b777900009c80060869a49000078808c08051cb00064080f0080038b019be080041153080068,
  0x30cb400127cb288001a0800ab50094dc8006089fccd00002880220837b6b00023480e608133e700021884901000011a7761880749eec0000100801c9901a8e0806207f5f40016291bd000322c1ac4000a023268001a5303cc001e080021d01e0288046080010d03951c8002080d4ab00170880281658880146080047f01a01481ce212500007008003c7012ae0801479815800a80800269072a8880ac60b070003c08cf577000048804208005a7075dbc800e6690c800280868377000138802a2dd04400240800af36edda4818008000b508000d301ffd50254080645d0002e480ee1cfc98005403c120015c09a8a8002c08003d7063cb080600801471012f7080a00485d000c0081e7ed000090802408005f3002568801a086b11700002c8004082ec49000114803208433450003688048494198007851fab8004e080ab01000364801008228e300081c8036081205b0015008068,
  0x80228700165880a833b7c801aa080013304cb5c82100801e4f02ed8c81863e26a800e4036dd0000411ef98003672c714007a8679c8006c08287930000d080162fbc1400960adb38003010b2e800b05207c800100810c03000438807208004cd05432480720900d4b000030803608016af04ca9480320800f5b112be080480800313bc47d080a808001c102e600800a18d2e4003e0807f5b0004308010080756b0011d0807208035bd02f424805027736c00040800f430015e480420800ed502964080724c93ec00d808279ad000714844c0800d8d03ee6c8036255208004808000473154e8803a06360c0018080ab0d0002c480780c01140012080122b033ae0800c080f8210001c88032080132701621c8024095a1c001805921c002e08020e30638108054109e7800f00ee8a8005c021850003a0800f9500ab8483aa08015cd021bd88040cce6e80006,
  0x77767c001e0800b7b337bb8801c0811e150001b0802424fe880020080ace1000208805288839c001208054eb011580800208c3a7b00002c80060238f0004c08072cb0068e88770080040900cb1880160800de525a4548080268f6c00420800d2b01eef880220272940018080011904a10c800804c7fc0076032ec8002c022580004c066438003e259fcc001e03c9100004080413b006a08803008003b30370388024049c8000480804e37003cf080507157f0008a080552b011c4480fa068208003631e72c003e2403a000420200e40124080082100d4c4819a0800c890149e0805a04b9ac00280b7d74006e084499300008080580800359bc34f08078080017590d6208102139efc00f65879d0004203a05c004e01b810008458ad1802480811abb002c988036020b3c0028052e0c001e08039fb00f240805c,
  0x800d790c965c802e0800089080031301abc9001e4dd2dc0014711764001808027e3002fcc80223bb7100008af6d6000520aec0c03b6083c5650000b081ba207dec00e0080040f052c1c80780813c91000454827c084678d0000448010031ac400080800d014188ec8034c7d274001202158800540806b5f010a70800c0806f3d016548801e18152400180801a2f00519c8020080d0690003d4807c0809025002dfc80142b637c0094080402b001704800608070a50010c8801e080562303419480320804e530002d88022081b0370005c4805c080276d013cdc806c092c540136080e675000fa88146081e71f00038c8408080266f0097cc80220806a370023e880622aca7c021a08002b30bc700800e49e0a400040821c950000fc800634ee70000e0802821011b6c801608027530024188012080629b0034ec801a08001010800199070f7101906253500018ab1fe000187d3b50004e080a39f00021c8068,
  0x804f63002f78800c08007d300ba4080221f3f1401ca08003df0d44f883046f2fa0039808007e1184bd0801008012b5003b108068023a40001290859c00100821f0d0005ac803e080003508004ff106d01006c0ff4b800180d55f8006a09c583500000c800e01b9f8001603158400a8104d24008a08000bf07e9788030572ce8002c080448300194080d0080086901c7a080da08005d5694144801608c640000208021970416bc800c01befc004c0800e2f002b5c800e08158350002908004080038f01d1488036119cf400120801bd1029fb8827001a598007808089ef0003d880860fb74400fa08011391e748881e2080326f0005148274080490d00098480060800469007fb080b008057c5002990801808005e7015d40800408022670098e88072034c8c005003319c008e080035b08005d5008bc9000e0802063009f5c803408033b906acd480200806c6500a2dc8028080049d00815480984d395c0018,
  0x80002f080017f77710901ac080098f0c34c08064482928000c100003d05ad208054b73bb8003c08004cf010140805608026c30e55748034080032b68988c800824aacc004e0800ce3002680802a558dcc0154180000508001515783ad020608024cb001dc8806008013270b89b880640342f000182bddc0002c08023a7005218803c0807c9300029082288859e0029a08000ef040d44801c0907e8d000024808c0800fad2d6934800a914028004801dad8001e06d1dc00185acc8400380198ac000a4a0ad801d426f2e000cc08059e900997881f208003df16821c803e08199af0000e880a208006a10e77b48028080214f00a164802c01c8ac002a0800449c5d7a880227adcfc002408107510058d48044080adcb0013ac801078942c00421eef1000122a138c000e1954700084080075708008cb0023d9012a01a4cc0012468cf0014c484da80046080036d6b121c801a,
  0x80026503bb5c801e029118003e0c3c44006c07acb4004c8dbde400146b79dc00546f905c000405a5c400c00464f400da08018f5002c00806055f540004201eb6c029e080017f03a3808012019fd403bc39b4ec007c0b831400b0081fd3f0002cc80400800869035f6480ba03f528002a7c71e4001e2889a8010208018c100462c800608173710001988008488cc80048556af800b408039eb031a308010080015b12c4b08018047ee00042080fabd0002948068402eec006c080010708001af012b5d0028080340f00051c801208000e51662008008080cf4d00013080644e8a78005c080024b081dd080de75334c00c40803f7d00096c80064315e00012080191b083cdc803e089780002402492801c00804223018a6882ae8be6f4000428caac00022297f0008266a404001e105090003c,
  0x801ff3011b6080040801a2110c158800c08009f5033840801a01bea40070496914002408024f5062094800c083047f0000b4802601df80002208003fb003aec804ea051e0015c080cc91007488801e0800d69495654803e2e9a50007002bd7000e636fdac017e760c0801460800ac102173c81ba2b9f68008c0800737002ed080061de8ac00520558c0002a04a87400420800f4d3b2848801e080138b1ebdcc80382a895c00b4024014002e08000e901ba08808408000fb01be10805608092ad002cfc8016078258004e08002811695e480541044e4004416c8bc0120080f7810016b4802a08020a10057f8807008512801d4080002f1b5fd080cc10000f11298e8806c08000a30537c083aa08002ab029a04814e0802c410163b080140801ead004ec880243a53e000520802c81001854800608012d107bf9080ea08f93400d4085bc730001e480120a0ab0002e,
  0x1cc2c01ce08009a90c9660806808027c500791080060801525061994800a0cc8100026946774001c9e5c8c0002878578001608017f5002d6c80a40804e2b00d1b48028080061f6d893c80360b647800b6ba311c001e4ac5f0004608005cf00656480440800821004e1480c610002590f03708028b6bf200198023d90001a08019c71165648072080009d04fb88800c0800a930af280807003d7a0000824a130003c08098810003e880180801dd7062be880e40808a0007e080388f00b6b4820893c83400600800f950e99c481d60782780172028944001208003130056a08122092b24004e08013f9020e408064080009d0ad3b8803ea92bec00060a15d17000010804809aba000a20800b03038ec480288456f4000c0802923000c0c8012260c10003005ac3000ea08003059781d4802c08004a91943248126825128019238e4b401da,
  0x793cb8003a02300400960b24b8009c080321500e3708212080024100adcc801802c2c4003424da4c003c0931d400b64c97500102080081503e4048040033624000826f89c000a0800239009e288092ae8894000a080b6e3001c50817c29b298011a080049d1c4ecc81180876cc02460334f800140800565003b20801c0800fb5039cd8803e044adc00100847f8f0000fc8038080177b19b0d4802298a7f8002008000b508000f11e543900820800191092bbc80fe3cec0801a84e5928007402da6002b00801b5501aa00804e08f566900003c800e0883ed900014880220800ac119b4748068080baa1002a5c801e0300280016080003d06cd5c80140820e330001fc80182528d400480802ce303d504819c080289f0005f480201680040006080017b00e56080040804faf0006a8800e08307f70003f480700809ba700fb7c80a808059b100153c8674080002f069e748034,
  0x800fe9005844800608076730047e8801a0805f7b00397c803ac263a000260800ab50023148012b8c5d0000c0647f800340a4250001404f238000c08012371ffdf0805e08000e30fe27480a408098830005e4812a080006508002a504ada9011008071d10006f882bc080096b0048c0806e0271e400100800fb32dd914810a9eb09000401fe270001426ada80022080040f24801c8024081ae990016ec801a0c3998001c2549100006037ee4009c9cbfc400080c03ccd0000048006080204700671080100592b00042080075500657c812e0801d41114af0843e0304ac0048055c1c03d60cc468002608de773000014806607f060001e58bc1c0016080059f166a2880062c8ecc005a082398f000ca880ea57b844001a3aa39000160a830c00020f9d00004607422c001a125d40000435989800246206100014,
  0x3c4d3000720b7ec43000004800a5a0738000e080023305767c800608fd5bf0000108040037cb0001e0776040050080036d0219ec8024051094007c0af0d40054080062f075624800208037d5011038837e97ac8c040c068514006e2277b8000608092c300026c807ccea21c00145d778400187428d4000483c274001e2769a8003808003717e9ff8804608110c50044048006080125f0776d0804e08250810009cc80120379b000e0081eb0f0000b08040026f10000208060ad01d614807076c284002a4dd0a8002c080014b00d3c080720800e17364f3c8066041d50006a2fe11c00440c38e0900000481f053eeb4057699e62800620800c890036ec8028080594d02a24c800283561000a665013c00140802dc703adfc80fc4be4ac005808004a3021ccc8002080029302107080043b608800260cdafc70000048064,
  0x800d690390e080226e6ae4006c4400ac00962a19f800c002ca18007a35214400e404b464036c0532c401140804e0b0074148040b2182c012e080f3c1000280808e0295d40098081649b00014c8072080425b0027d0802ec24f24000608000530800287141d3900188ad6380050058078004008010f30015d8807a04a77c0004113ebc003c0cb94c001a039cb0002808416b90001e0803008002cf006b408290cbae20000a08003590240e4806c03497400380804c6700278c80405c94cc0062039f80004608003b91510bc83660826ffb000258826c08011c3124670803c080056516a91880cc07cf40001c081dc35000408800c116c10001a0801d9900966480040800bdd0632348024644754009e080060702c630803408000470877f8803e28fa54000c080156b00833c807e0eda58006c03a720001008000670c14408038,
  0xe1c8c046286fa500004080009504e4688036080009d08000bf18b9ad009808007bb00e44c801e080201d015b90803604462c003408008533952ec808a0793f8001408005c9029480800a616c2c005a1ea158000c080028d09f420800c08009ef2ae8f880380800b7b2c7868800657467c00a6080006b08000d3bfc34100540806d25001878809605c82c0014434944006a3279900018080118d002340807eb6ff9400d2080006d080015d0e51a100c808001cf0bd5b0806604231c002408647e1000224805a44bf48002895953806ec08003e508003f1007c6100300800fef057ac0802e0800fd90156fc80541b2124005c98e57c002808000652eece4800e0801df90e29b8803c05a1a0004e883594000a0800cb98b6c508044c9fdd8000c080298f037e5080a6080028d021d14801a080015b11e790801008005ad00627080e459a4c800ce0805921017204801c0811093000c24801408030b901dc3c8006,
  0x801e010a059881fc08073e70059a082f608007eb1d8954808a08018370056608004248838003e88fa440088080815f00828c8054a29ef4001205c040006608031c7000b1c809c08002e761083c8002080145900e0a8805279d2ec001a0460a0003008089270034008024082ed570000f8804e0814c5f000574802414e80400360d490802be646894003a062ce80002085b2ef00007c8004083d561000234808411ad8c012008016e500b5ec829a080004f08003e503fe710378080079d368700802001cdc000460cc21c004a080007f0949608052080029502d12c801401c034001c080e46d0001d4802c28ca3c000c081f72d0003048006080048b0204e080723e8bc4001e08084a90157008018043eb000100236d00056a6589c00124c91600028080dcdf00027080540800f0700a698802a0805209005664817c100ed400100b348400c82ada3c02dc,
  0x2dec54003423c13c000610069800140800cf10101208016062c64002608005a700a1a88052151fbc001e047298005a0800f17416c34808417b734001a49c3b80016080031d03c03c80488f202c006c1007ac0026ad355800400803aa902c3b8871c080048114c0c08028249810003008000653938708008100003b0800043234c8100460800295007e9c80360800313005448803c2c145000d80262e000060800191379cd4806220e430001609043650000248056080033702e6a880222ebe9400121771b0009c0800517012858800208132f100071c800a08011a5019500808c125138006608028bb01402480480807e5500077c802e03e670002a8c98a400245ece6c004812fbc4004804aba400c0080d397000ad4803004dbbc00200c33db300000480300802db500054480ee08332d7000078813e08000a7031c14811a08000b50d8c488068,
  0xc294e400360802a6b01c0e0807408000ad01bff8800c4a7020003a08052c70014dc805c0817e4f0027ac803a080030100d200819a08002d7010dec80be08003b901815083cc8e8f4801320800277754ca48024080097700219c801e080285d022f508038080480700ffa080480b2db0008a08002f903ae948016024b70002056e6f0004205ef4c00366ae4a00018021550000a080162500768c800613d190009c0808b090004388026764dd400427f094801c8080027708003d7018359019e03508c05a008042850003a480426265d800161f6764001a08018c1098d58801e082c3c00aeb0bd80003008003553309a080280800e270233708018080148d000c60806006bb20003e080005303108480061e459800160801b3b037014c0120612a800542b776000481e5c1000600800233019050800c138bb8001a93f94c000408022e10888fc8080,
  0x834967000058804022aa78001e08001e78d0ccc801e0807f790058e0802c03c428001601c524004a019ee80018097868001004d4a800540801795001c50801a5d7964000608039cd007db08012089553900003480060822acf0003a0807e454de400b807ee7c00aa0363a000420ae55c002e08101bd0030c0828a03a55c014408020ef05571485da2faa500050320e9000300822045000410801606ad64004e2cbcf8001e08001cf1338b480362f5e00000e0800c5b1c2404802a165ad0000c29fc38003408004e1015330808a0819061001a34800807bc6400840355c4001652f818001ab7032c00040a63b8b00000c801a08f495d0000288028047ce8000c646aa000500688c0004c081ccc70002b8803c080141b0dadf080c215c5cc001e0801d230009d0801c080fe9f000258803c0801aab07ddc0805a,
  0x807f31000288800829ee38006408001f7558fc0800208006fb00794c80120801acf00a5c8804604a9340008421fb400a2052468001c0827ebd000480801823b29000b0569e9000227ac5d403c20d5ff8017212fa2c00805edd1c017408007c902c4a480b401d0b400541a1584002848ce1c001e0a04400002084ebd700008c80220801e2f005cb8802408005cf4c43708054080154929e3c8805408000e301d5e0821e082607d00026c800aa81830000e155cbc002208093dd00f39080140803dc10047a8802208042910016148014cd068400606e8b5c007008039af000834806c0c19ec038a0800e8701f6508036080101f172a9480020800bcf025ee080ca08add4044a0801e6d0180d8803608066970002348032080c7390028a8803c162d70000604289c00220802d710350a080628a5f74003064c33c005e08000473918008014,
  0x802c0f003b04801808017cb0112d4803e0800de7016850807608017d5000cfc80064de21801440c9e7000b00800409457ed0803c080055101d978801208290110007c4800a3865e000020802735002144802408d07c02460802159003ec8802e081ad400cc1df4b4000c8275ec01f208016eb0015d881141c4e50001a08101c00240814b85000244807879570c013809127c01aa5179c000220288540012080033d047bf8801804987800440806ac10134e0802a08000df113c148004b9cd84006055d274005688af6800dc08000f10a686083027696ac00520804813005538802008194db0007288090948008005e0801bc5006c6c803810a404039c03b83c0052181a1000363c900c005408008c3004e3c800c1248cc00183209dc00780420e400b4080885100638480de703e60005c1078580028,
  0x833125000114800c080364f002274805008084130001cc803a033e70001e080793f004f148066022b7801f407dc8000720800f9500ade480420805bc90013d880701958b8000c0c6d20000e081505f001604801016e27c004405ca4c004608034ff0010508006080215b02bcec807808023530750b4805c4ba4ec03f008004072f5d848042227ac8000a6c4a340032080033b006340800ab7459c003608005a70c21c0803c08000e308001fd018f1900180800239096798802a080038f01b9e4802c054e54003c080575f00432481da08002ab3a1140800c01f678002e08000470a817480840a96cdb00000c807e080132d0122e881c459ca400018028f70002e0800d2b002f948066081f84900031880427a81dc000608001cf053178803c08000c70fc66081ee030bbc0264c544b4000a08008ef00214880364cdc4c0024080c9410044ac8224d25a74007c31302c000c,
  0x80006b0800199157201000e13538c00102be51c001208056b1007560800c08002590423d8801e080026500d50c8078d11ce4014c081a6ff00046482d008293630009648016080008b08000bf08a8e9003808088850001b880821f773c0032a5c620004e083e3cf000124801e0bd3b800100906a8d000018805408000897531808024080138b1f78f88042aa9cf400202fc1ec002e080258d0a18f88020080074b7f00a8832a98542c02ac08002a5037094802e08026c301bd50805408b2bc5000048806008000e5080014b05eb79002a08006b90065c4802a3eebc000860800ce300192480060c6128000a0800c5b0090cc804a0853000034a36c68001e0800107421e54805a08006170047b880960827b510006cc800c0ab7740066080009d29197880260b5e5c000a752d78006208015c50e4ebc817a08001b104b380800408000350f8ad8803c0e0d00001ed27fec006c1b5ea4006e029f90003a,
  0x82a9850000b480c80801e71000e9c81a408008e105c9cc81080800d6900197c8022080316d03612080921f68c400100807a650036248020080207700442c801e08ea20002e08e0629000024803c08002cf00bea4801e19d670002c06d348001e0847b4007805806c00b2080320901ccc880a208006f1048c0c8348080892d00105c800c08000bf080024b0322d50026080007f0a4530813c0801b5507ef488032087f1ad00001c801804e2cc002408e82c001611d4b0008601ce7c000a08002a100b5b080960463a40008470d8c002408002ab06a58c805e0802975004f508056080079dafcfc4820a0800da300307082ac0803413024a78801c083b8f1000540801e1b02f4001e0800d79002358800cae1cb0010e087c96f00017480141de8d4007808016070030648012080003d0530a8803a08005d5012a5c80980800cb511be7c8222081451f0000d081ec0800a6f00e5d8818a08013c3016e84801808002e39ff69c802a,
  0x81aaf1000c4080300fcda0001c080010d74bfc8800c08000f105fcd0801e935db40018ac0e6c009c080e2030006cc801408004cf5336e480e40800ed503b03c81d80f9dbc00e0081396f0039f480220806c8f0003a8807e0a26540032031eb8009c048850035a1ff5dc0066c8f2d000707199d000200a32cff000010809608002a10b56dcc022433b600024081a957001fc8804e33f33c00122e02480018080181d018918803617b824000c208e9c00080c443d300000480460809241000978803205626401a40813b790001fc8252219e980064cae330009e083c0c006c123bfc000a080557900ba48801e080008308001d32d7c45002427f5dc005603ddd8002808025070343c88072574314005a08001eb53427080d808055f30003c080360801fff02b02c80080800ac12d7c04805a08003b30d8530802e0805449005cdc800cc83b740348,
  0x3ade68003e0801a931034fc800408002330113c48074100060d00330480a0026d54015e08016af00f5f0804808008e10032c0806602a074016803f9f402fe3787c800540c7500009e08033a1000fa48066602f18001e210a24004601c5300078166a400042080013d2b76f4802c0802c41002e6480222401e0005a026fdc027008003b36c6f84801a080079f00af88801808128110029a8808a08020b100a4ec80900807b370039348010181104000e0809ab7001f78802808043c7000b28801e2d5e14003c026724002408001b708005990177b500c8039b84025808004451e5104817e7458f001ac080052703e008800404095000780800c414d02e080120878cbf00015c80120820ac7000078805408013491458f0801408448610003f8804c487bf00110052e50029a080fd85000dc4804608026cb03e7f081a008001f3014270806c58c958001008cfac7000018802c,
  0x8004ff0772a8802e080366d003eac81c2ca8018004408200c30016c0800c084dc6900036880300a89165000008800c080036d004570801008005a7007710802a88ed1400800801741000d848250b46e4c003207ab7801c001cae8003e0843fcf00004c804208823a50000888088080007f08000fb080329009e08021f107ee2481cc05f91c00060801f7b1349288002080013d02e7fc808a0805aa3003590807219a4d401a2081319900043881ac2d9050001002ded00030080ea35000810800c080021d006d688012057cb40020c8af1c00428557f0007608130270004148014045dcc058c08005ab0391a4800208001af01b800803c9b4178000a066e04003608000bf08001df01e1390062bb189c0064036da400080808c5d0006048018041cb400040800115094f2c802a839be000e0633160002812c210002c029708002ecec31c005001b1e40022,
  0x8001a55b880080160800049080006ba7b2cd001e2bf3980036046a04001e08051b9000ab0800c3f2c58003002e5d8001e08066cd006ef4806e0801a050522a0821cd9e5f800f40801a3f0216c080e408003d10372a8800c080050b0958e0806e4df08c00be086c8800080b3998003a08000e9012ce480ce5a7d18038ebdd9bc0030080028d9e478c80a80800b47002e2c800e080115f02f000804608023bf0110f4809008023ad000bac805c10cd2c00040818833000c54801a0802dd30163a0803a0800223006abc805a1987680002d9d99c01f20afa9000180803feb055360802e080746b0009cc801a080899b0003b080420290cc01980633d4002e0800bdd29ad80813a08002a502b45c80520804a6b001248801e0847c0500003c80320801543000b18801ca7a09000180802e39019b60804e0800053080006130744d00682a4f6c00a608008ad0186788156080433700294c82ae028ee0003c,
  0x809535006eac825808011a10026c48264080d3b100128480cc0810ca900048c804e0bd0000056152c44009abbe4e00044080094310461881925a5c2400ca0415e000180c38100014338318000ace7564007265dcf000021b18dc004e081c4db000ad080301ebef0001e133d14001c080042d00d6a4806e080144d025c408036080224b00769480780802b2705617480a816e3ec001e3437f800e8089653f00004881403620d8042008017ff092528802e08002ef3b89148014517d0c002208062ff001b008020080229f01b940800a06adc400480812faf00039c8026080006108002f903d131004008265fd00051081e8080023b009c8081e00800fb5003c4080fc857b780028080122b00163880065efe0c000e0800c77001b5080040800335201e28801808021e90203e8800263d18c0006080030508005fb005349000a080150500bcac803c080bafd000bf480260800b574db6708018,
  0x8002f50199ec800821646c000a08010031758d8800208006fb006ff480160801ad70196c880320fdc540046131088007401ac900064059a18014008015050027c880ae080055100686c806608217130000e0825e0803bcb0476e4851c081f66d00113c8010022d6400363056a00042b7584400240800fb50049d48084204ccc00302090f40054261c0c001e08220f70000a8801e084a83900006c801a080023325d5288004080080f027e108030154dd00006bab934001a01c1500060087dc77000050800408006fb0b76a8801e080535d009684803201c8280012081721b0000ac803ad4e950001e08008f902646c800c0800e7d544fec80240800329058fa480562f58b8000408007510062a0808608660a90000ec801609dae80018c56b9800a201b51c000e080014b0d06188012087c9990000c4806008075f501491480a6080ece700220880d80801387004a8880c6,
  0xd59894004e0800b290a2d50803c08000c1015b58805408080f500021080e008aa3000a608009075dc8f480e408015f70097bc867a080013308004cf00ee49001602b3ec00307a36f4002cb6ec240030118b4c000c0800bb907e4cc80100678cc00300802467006dbc80845d8964015c080037108004d5004d7d000e1fd35000600411b0004202f2e4003c4d2c4c001e0800e1d0dae88800a01a5140006080056501b1988062414af4000c0a7c74001609d0b000089674e0003a080cb63000dbc801808004eb576aa480201586fc007e0801357037a008052655d04010208b308070208155c3000174805462fb5c002c049774004208003cb0076f0803c2617a8000c0800f0d07abc080940a27c8003e08d595f000014800c080463d000f1c801c08014d500e8bc800814c75c00340763a4006808010a5025f8480460813f0d0000d8807e,
  0x74f04000208168e3000110812a080033d00b8748002032c6800640d0a10000808009778ea620822e0802a1302f27c860a080413505a450802c071f08000a1f508400180803055002fac808c04db1c001637e4500012080025708002bd00ab6d003801b17c0088098d4ad00000c80ae5cdc90003608145450003e480080817a3b0006f480a0080022d0074f48012080079f139ef0807408003b9007408808a1466ec002404d90c0022080827b005b988044021160001e0807eb90002e480520804429004440808c08000d36b970880c408008f90aa22080fe0372340492080059900ef808142c46af40030bd2b2c000212d5c800241a3fb0008e4dad5c00804e05fc010c08000e308ff048156080179f000e1080320244dc0040080153d0043d4801a08030c70975b8801209862db00001c804229b3d0004e0cb65400429a5ef0001840c060000a,
  0x80aa470008a4802a08003e5007850828e08058f9006e44802403a8f401b005a6ac000a020ec8001eb1c5f4003e31244000240806857012ef8800c5927e002c408000a30c09b880287547e8005a08001370262148032080276d00e510800a08000670ba50480aa0803437000b18818608023c9001cfc801c080184d000c24800e0861d11000268800a182124002403b4e4001e021690003e080016f01f93c803a080065b3bc520803e64661c01fc0db21c003208004a3566638805208019a901ea148008589c04006a08000ad050f4080c6939564009899f3ec004c08004cd007f4480a811006400327dc548015a0807a59001944800608102bf005c58802aa47ffc0012080093500f780801202f8ec001eaee76000380803bb9000fb0800408bf07d000048806e08e99400dc3026ac003e540a88000a080025100846c805094109c0028,
  0x80011b0800301014a4900140e24e0001208007130042f48016080e0030003308062080491f01ab6c80cc361f7c0018081ddd7000134805a1804d00004085578900004880140897bd70000208048a44cb0004c08004630034f880ccae4fe0001806039000ae0804e9b00243c8044080684d00607c80a802e29402041deb14007c080143b04fa1c82180a627c003a08000f1039f188030420018000c080010d1150208024037f08005408011a500303080240801d75000a08816e08062ad001d34816450db7400045cc70c02240fb8b4000608000a708001911294790016135894003e0801b73039700801e080510d00110c8028080005908001511a94b5008a0800a1f08b1a08002080778100050c808a08000f10f3778801c0802ce9008670803208019cf003374800408002cf01929c80265a86380058080038b11b6088096080df7300027c807201e318001e05a95400560578900034081fddb0001688152,
  0x8000c10135c4802a0433a8001c080332f05f730800c0801445002fe880120f8cdc0008050404006a08145bd00099080240800a39003138814c04fbb00078080020b008bc0816e01bba400de0738e8012408011050b8fe0838a08026b3004e248006081642f0000c08024080017500a848805c137ec000060801aad0014fc80040803d9701bffc8012bf2728010247358c01740809931000564800e080035b08b28080360803ed70156f48022080055d002eb0802408000f135e5d8802a08005bf13914c80181982ac001408004930034c480360803b9b0017b080480812f8f001d60805e08048ef031fbc80260aad1c3000008803a080d6c70001a4802c11f66c0024080067f34961c802a01dc50006c587ac8009a4e3ce40206080085302597882c214ff34016e06c28800680800c2500fc68805408043f9019d8080423f469401188e790400de319a70003e01f1b40046,
  0x8006b9c33ad88016080055d0034148042080031dc73878806e08000477f09548072145d7800100b4e88001e08001cf08001df02b1c5001e083b11f0000f0800e236d34002e021a9800540883500096b235fc00248cb73400b40802d1d00281480b408002417b1d94808408030a301c95c806e08000c5375598801c08007730f4dd0802a080170f00525c801a0244d80024080238303b20080040894d8000608018d70b451c8026022720001608002ef01e87c8036019ab80002111cdc001c0e274c00067017c00078d2df5000a8179e8000a80800bcb01545080621612f400400804be502a054809604f440014a1c59fc034e1b057001bc088b78001a1386a4003408016af1f9014800e29ff200006048cec0012d6dcf0000612c31c003c19febc005401ac8c0042083828100068080721119c401b0,
  0x33750005608026350015ac811208006b9003c6080063a845c004e0801a3521f948804207488c00020808ed300037080a895c66000040800e95001278804e02171400146a6b34005216ba5000560807f4b00b5948064171bac001e7dad8000900800e75008be080f23fbce401320895ef10000c884f89d67f8002a0800f17002e94805e08004d5244ab880240800059080022318b4f100546f88c80042285ccc00180cbd84005c08025f70434cc800a0476580030097771b00001880c20800bb900235480a808004cd0185ec80221577d000300802acd011d3080140802c69002a8880700f59b80030080153d235308803008000955d42d8800e082e769000a4c8004045d5c00ae08ab28003808000470800481096189021c080a59700016080fc080115f2f4158800aa46b2c002a045480002408e7bdd000018802a06921c00b63a503801c805d7d804c8,
  0x80227304a778806e08024df000ee480520800c9101c36880120800209018b94803e1eb428003608000590442ac8022080b659003198802402b14000060800eb705247c80481afa6c00080801021015dc48036083233b0006e882da0800cb303fe4c850a1691a000f00800259016e0080800803bad0197008006cd6bec0022038b50005c08000e508001bb0730190006080a2b300baf4808e070b90007acd205c0012274bf80024080180700a850802a03c9ec00520800df30076688020080e1b5003ad8804c0802a550005a08036082c5c001808001d393ad94802c08890400346f9e34002c0800aed498e5480d6080013d1d27408002603e74005a070088009c080003b0cfad0c0d009fd50051808000e508008ad01228100d00800f0700d3e0800c0804445002cb880380805747011258804262d7b4004c02f3dc00360a4910006c1e92e8000809dd780198080076d003ba88064,
  0x806cc7008c4080f003fea0004e26c484003e08081df000f98801e02660c006a01e8e800620800bb70052cc80281ea98c00980678a400eab1ff200094080116300328880f0034e4804941c135000b40577e8008208b9eb1000054804a0800fa7000f708018080b5a30001c0804c1055e801760801f3900791c803a0800059033c48804e6a88040020082b0f100067c803a0800425005f8880cc080184d26eaa0801a17acf4001006800400445178440070d333a4002408053630061bc80500805da30003d480762999d0000e0767840042080016700c7d0802a080556700d44480340daf4c0080081f07f00008c862409529c007081c80400b00811a4f0001f480a81a227400cc1727840076348ca8003608008db001b9c803c31f35c001a18970000580e00d0003608000a708002c506105d000201cd600004,
  0x80116908895c801a31781800360805fe700037480723e7cf8004c08029e9006de0805c17aa4800340803419004500800608000f1091e0c804a080102b0027208190ad6f400152084647700024481ea0363a8004e7282bc00aad05d280136054594021e02fad0005e08193e70003b480080800773008e4c803a08009f701bf30807808000a702ee00802008001a301f640818c080289700a108807803ccb800a005a4c800c2488abc000a0832a310000608024080026502a0188068080467b035fc8803c087144d0000d0800a0801fff000d1480440815b89000104803c080026b02829480ac098d50b00000c804e4d0aa80002080010f025f2480a808000c56719d480fa08001c9080028d0537010224080e8a900026882200d8438004408021f504033080a004b2d000feb953540036032a98000408012b3023040802008000f101a600801e080786d00694c80243cda84001c080ce2100018c8042,
  0x8001fd0072cc804e08037f300472880b03acbc8000408017a5288d80804208044f90092948084167574018e01fc78034e0949f4009c96bdec017a0832f001260800aab002dac80520b77e0001408050d501bdd8802ec973a400120802d71004d888020080f35f000118800a01d31c001208001eb414c0080180806b7500f6f080240808357006fa8800c293d30002a082beb90007748032772438003408b6f830000308006080004308000713cb52d000c5687340012080063d0fe80880480b2f0801880b45bb900000881f83b5238047a0bb534002208016bd04f2c080060849f3700008480241a886c00180803ee700159c801a146f68000408448000501005200042080635f00b7d4805a087f8610000288004080431f00042080360803127008934807808009eba9458c80908b850400ba0838d77000270814c08003d14b1f18808208005fb007044800863007c0064,
  0x2b4df0029408000c1b47d2880200805395001cb8803a080025752bda48054080148d003fe4803c9133d4003808002bd01048c803c080254301f6e480187f4684002e08094130003c08032080944b00215c805abd2ba80052802e8400b60801e2501bf6880600805b1f017458801819cd3800220d4f6400140803fbf0003a4802a080b0e1003db881304b02b8002601fa3c04928cd8f8005a4f13ec001601cd8800120800ed50180e4800c08003550364bc80380e52f4001e080a4f3005e1080b808025d901bae08056080014b12288480163f4bd8003c080085d2ccbb0806c08058b500070881040800ce52a8e10802a08584bf00002c802e08012cd0072008006209c4c002408005e71baa1c800ebb38d0010e080010108001370596bd014408494290001848034080021d02f88c801e080062f066be8804a03761c0060d093b4002a0800067080031d02dce1005808016f900af50802a198edc000c,
  0x1892f8005208ede1700003c805c30e80400b2080259f10c728805057735800540a324b100001080060266ec005e080002b080004916774900c808017e102781880180801de102e9a8800c0895c3300005080a05381d0000201b064000c080022d06062c805408030c700098c80360802a6d0499c08028080019901461080060800b5d056ea480180800449a17d74801a5f9680007008037ab005fa081b604196402a802323c0004080060703075c80aa838618022e0807aa5003b9c80a808044450037e4805a08001bb1236c8802a08017bf0059ec802a033e80003c080232f003998805808001df01a748801e1c2f3c004e080068308aa8080180800d030071d08084081412f000228806801b33800060808819005abc801030e634000e8c0470004008019db0611108096080141b011e148042080012508002090c9601008c0803d37000b488012096fe6500002c803c08027af00176c80820800f7f007cf8835c83f33002b0,
  0xb49bc00c401a88c003201bbf8000603d2dc004608006498193c0800619c74c001427f22c00840804e79000464802419eecc001601db5000cc68c08800ba108204001208000b54e4b60806e08028d501f13c8150081b03b0008cc814802d39c00140f1fdc001e42cfd0001c08001c9062e0880a807cfc8002c0948c8500001080dc08016f702d4c8808a2e719c00f80803dcf00ff5c8006080047f0834e8803a58572c02d608005270b93b88038a12a0800b2080346d00734480560c0c28000a0bf13c0020c084ec005a080103908ab608028080844f0004b080986f46a0001c0801a870191b8804a01c324000608003a957203880040804b5900bc40802c036368001008057130044b8809009166bd000018802008001fd058868852605538c00480b61fc00140803d79003d0480940366540024033684000e,
  0x8022e502494c808a121df8000c272d40004c08018eb027eb880e6a12244003c0802753000a4c80107eaf14000808180550025cc80060802ff5000688802a7e66d400345aed84008c1d0744001c080092b2175b4806c08001f308004b100a74d008c0800e7517ad0c8048080ac610003ac800c08150e300115c800a084f07f0003308104080f6350047f8802823bde8000c0216000026a075fc026e071448005452dc700014080556f0005488036080213508d1f4813e08000f10b2de080360bcefed000004811812e0c4013e0812b230000d8804e080280d004344802c1d5684001e019b5800180800cf70079d880480804787018b788066080050300c0f48258028a440028081dff5000414804829bbb4015e8a3500001c01c248006e93a3ac00100800b5100bf1c8056080008302d760804c080006546bf18800c538a1000c8080008b0800269025ae102084af67002c6,
  0x81a93f000d58823e94a84402a608000597ad3c080a4086258002e08039e5001a7c80080803fe900277c80640800b2344e5cc807e0800ce3018e28828408013eb001ac0800c04355800844612a000282162d0006c080042d44a9a88020884f6800a661230c00320fe0a800f6080aaef001364803a01b6d8003817cd88004c0254a0003c08003a10124c88038080007f08001191f335900ee081bd3f000a5c82d602d33000ba0889dc70000b4813e08004090a704081500801bd10080a0800e1fea6c00d808018d1007844803008007d30b03448024082fd830001ac800a03b6b800740806d27002b9080183fce00002a1528f4009a0803eef000c188086083c6cd00004c801e0864c87000170801e02ab44001808013d903ead4800a08051f5003a50800808230990004608082080204700d5fc80de08000c70319e083a8081c4bf000150812808030bf0061c0813c082ca1d000078812c080080f0064508002,
  0x99a514008814b46400120800ab5054a088002d504e40082080000b08009f515f901001811e41000cc0800b29002ec8818808073c101ad8881e00804bb5000898821a0802e0100600c800e08077f900222880240890e6f0000d080162aebbc00360489d8000e01d9bc0018082059300011c8010045954009608008cb012ba0803e1dbdd4019e7b2d6802561143b4003c08a38400120804ec1036f60806208013df00541c8004080004708001f30d4dcd007e2829a800060a1601d00000c8042081605500016880500801d4b0071488004080022302cfa080ec08039cd0186288046bb7de4042e467c60004e01bd840006d2c8f8000a0939e40054080025f007254808604d4d000521e464400da4670680016080fc290023c48026093a6db000020800608156830003bc800c100004916849c800a055de800180911e800620813ae30024ac80d008008a51b98c48026,
  0x800c9d0057648070085b2c70001a4806c3ed18c007a0285a0000a0f083400e02eedc4001c08002e700624c80207482d40004094648900002480324690b8005207f134002c2d08ec003ad25088002077aab8006c411e20002ea5264c001e28e4680020987998000a10fbe400f00800cb90256d4808008089f50070cc80665afc08031e127f1c014204210800080808617000968802e21f954004e180000b08000951716c10032b6feac03c6080006508001df107231000a087d4910000248060053b1400060887c5b0000f0805a8df054000e3475a00028080e339002550809c08002a10540d88002080214904dfa4803a080a80500cc60804408001373891e8805e9530dc000608008c30738f0803c04f368003e0809bcf00661c801e08000670245e080f40802b4f00325881e8080c8ed000d8880421f684400223b2f2000f2,
  0x80a6990015e88012d7ae54001e1d56a8001c08085090005a08002153694008e080045d1d838080260804df9001f3c801609c048000808f43ed000038803a239d6c008a081d405001110800614b5fc00ea0885dd50000908038316f6000780828fed0000d0812a100002b4e8e74823c080bee70004cc829e0cc9d8028a080189b000cc480120805563000430801c38a10800500c3758003608105f1000bb4802e7e9e10004e08013f300147c806803a7d4000a0800b6f00ae908062048044001c0e778c001e081027900211880420272c40056cc5498007c0800f2902c25080140806d2b005308805e0801d2313899c800c02c4fc00080802cb30027dc802a044a70002a080058f356adc80ac07080c000e1490c80004be4040000c0800185080097100aea9062c0805c2f008630806c08006df020c78802a08013ed0210dc800408de040078a4a12c0050,
  0x2a684000e060ea800d005e878017015e8e801381853d80208080486b001bd880f205327c009c19ff3c0030080035b05680c80240800c4104a444801e08421f1000238800407020000661837ec000c0801ead000e7c8024080012504ac4c80369d69c800564cda940004080630d0048248066080283f0613f8806808111e50001e881c8080f931001e68801005b1580018661578001458e410000a06f21c004a15f808009a080051702417481be0801021002a2880160807f790022ec80a203c048000c080580f00171085364b13f400600804159034c94806005cc24000403ce1c00067172d000a83acf20002a08036e3001734800e09fd7000b8080003bad4000805a8a684c000c080154103fbc4803e08002a10229b8803408024af008af080080802d61001dc080100800b9b0062a0801850b83000021accfc005a,
  0x80001333ee8880661b74b400060a06e3d000010807008fbb0000e49445c00540d1a8c00100800a93055314802408011ef00102c8032212320028008000c1120660802a01fac40278086c81b00004480ee2580c000b62bf21c006408000e302e68c80060800fd1002d00803208000c7026b9c8052081169f000138831207adcc001439e3cc000a0806409001a58803205c5cc0016081b14f000d988080080a7ab00893880180800035080003d1744d900480802b3f00063880460819a1b00014480b05291e4055c083c65f0001d4803e0efbd8001c08585fb00009080620383740048080ca8d00662c80167d5170001e0578f400084bf09400160868b970000d88054c5df30004808001b102cc408014081c6df000a7880120800c0b00180480721ac090001c0412f8001e08002230800293046bcd0032081eeff000118802a02520400880802159078ffc814cc6122c01cc,
  0x26fe68002408003c78662808026080043f004edc814e0996480224080013d00c710808e0800ad9230fac80800301c40018081e8330000c4802e049098000e09d9e4000a08000a3080015102a1f900ce02b91c0120080e00300551c83e4081e30d00010c803008021b3049fcc804c16749c001a080276d08a8a8809c0f5ff0000a080ce7b0001a4803c080019907fbfc80360800139132558808c080064d1609a0807c080007f08001070e3ad900540800b2d8d4740804811b830001e08021a1000b1c80060801c450007f880a808002dd1c7e08805c08fa2000b408050e30002f88040080c91f0087a88042080006b080007fcfaecd000c08071ef00645c80780d4d54004411c0ec0012080101f2e8f4080821e426c000c07aa6c000c04c254006208d06800223d4f9401be03ad68006408dcc0002a080629b00eb74807a09f2c8032e0800dcd074664802a08170650001688002af1bdc004e,
  0x4abec0000e0800b234ab784801008002a1028d4c80aa1a6e100016080059f00fc6c80a206f84005c608019a30030d480040800095080031302069500360453c0006e0800e8f001994806408001a503e91c808408021f500a2e480300803463000534803207c430005478c608000c829a50003601bdfc00360800955958f28801c124080000c3d50a8004808040250022c8804451f2b0037231a93c000410f43400240800dc900b1b480380f1b1c004e0e1a70000a08a537d000054808c0809031000bec802e080096b01a9b8801e0a0c3ed00000c80900c2db4000e0800a9900527080c608000f167a50c80b8080007f0317c4800602de8800321e76fc0046082272d00034880f20808f230002a481860801fff01caa882bc080050b0047d0804208024cd0011dc803c315aa400720801c19001350804261c314000c080094d319c8c80080835c110006dc8024100001f5c00b4800a,
  0x80020b1ca7dc803a081b395000378804a080170f0b29ac809c172ea4012403c47400a408006a100881c805a8427e8001c080127d095460801a08029d700ceec801001d7b4007e037f50014001ced001447ff26800400819aef00019880200810e53002ff8804ecc58f400720ebe08007008039eb01f54880da08008151e84ec8408084b7e700022480ba08001e72cecf080167f6a94006c08019970282e4801808a12c00244f068c000208003fd02d8508028080151f01a160800c1f9038003008018d700562880b0080195115080882f43732e000246e29b8000a4964ac000e08511af000128803c081d1bb000170803c08aecd7000068801c074340002a2258040006945de000181ad2d000565a60a400460800a81ae5ad8800208c7f03000044806408107770013d4802608003fb0d9ee08064080085f606738803c0800581014be0802a0523a40006,
  0x8002693912c080424e531c001e08017b903600080a80804e190332d080980800a81047380803008004fd56386081200857fd70000a08304080309102d01881d62d07540052080154322ce488024199ec0000e08032e9000d6c804c080358d0120fc803e05a110001608006fb09ae6c806001fdc400987fafec003a1000115892380804a0a864400041b0e3400320800755082b808016309b34001e080043f1bc678800e0e2204000407709400245ac054001ad3fd38016c0803a5b015c608006736284004a0800469004700809a8d5f94001a085d823000058801c0248a000380801ce1000c50810619521c002c71032400a6080264b008340804a08018711be0bc80103f1c2c003e02d5300010080009d01fbf08084038fb8009008dbe80096081180d0006248044121f0c00c0b293cc02bc0806785000ccc81980357540008,
  0xb5c900040080201d0787b0805c03acd800ba0800d55007814800a08019990013b0804808000d365760080480280b0016e0802a8b05283c813a97372001da080127105a46483ae0831d001c20802c1707185480120806601000e188054022fc000301d07e00040116fa00018c88590000e080ea1100011c800a0800d790a9080800c08ec9b3000018806208002951ad98c803c04138c00460802c2f01776080260faa14003a0804fcf0037e0803608004bd01440c802408006530d3764800c0800161080079f0113dd01080800713058a7c80604513d400de080d2a70001388552113274014008031430009a4804e020578001c0800061067890803208029bf000604807c080077900432c8030080134500ed54805c0801c5500136c80ba483a78012a08002590d5b1c800e1d4068000a0821bb300042c80980dc18c001e0801ff300293880180804879003f28800c8de410003a0807d030001d4801e,
  0x8003f519dea880ca07b864005a037bf0000c7184e80018031938003c0d1250004837c9e000cc0801f9106163883600802acd0370f880560803c53003d8480060b5630001208005150070fc80700801e07086d6c804408049370010948006180d480076081331f0023ac80f808137c5000f148034040fa4007808003fb0177fc80322c1b6000421f9da4003c01d57c00361019d8000a53067c0084080206500188480380800e9509b29480300809f3b005d2c80340800aed0295a481ca0bebd0007008010690ac530805c1776c800120862f1500008c8022089ed17000030803201d0140022086c35b00013881400856e63000058816008cd480450081de19001368805621992c002a1591a8006a355c2c00986572b4001e0803c43009178802a08002810063dc8052972150003c689da80060080392301033880201186880024,
  0x129ea8001e2e396c0060037bac003608000a7563a8080ac6c0df800cc0801273000f308342028c2c0030080010134e6e480320fbf180094080010f0103e0804801b990002c02d78800180804ce100fc388018821c3800240803d79007f70801008000df7cd79080780800e95232680802608006cd383a5c80120e35d0007c438768001a080796700152c804e069f9801cc085aa510001b0823c0814f9500011881d4dbd930027c0800abd0014a8803c08002ab00aea080180850abf000170807c0800419004ae88074b6ee700034041a780026080049d09a33c805e0802b33083ca0800c080079f0bfd4880060801fe100288c803008000e50886ec800c3b8bfc003c08006fd697e548002080092b00d89880b20801fa50a1964805c0802273000764812c0af88c026a08038d50071c0801c08002b3087cd881220802e9d0053bc8010081ad4f0000e4801a9fce50001608069c1002b8c8026,
  0x3823f0003a08036bb01490480de080016f08004c101e6c1004a67757c00dc080193302bb5480f008008f51f71b4800c052ecc0066080003d03bf708014112388001608013f903927c804a2e6978001e1da82c0042080550d011998801220f254001c46be640014080db8f000514803011921c00100803199001314806e11c79800ee5b0d94003e0803565014390826208003fb1180ec80420800059080009516e1090044080004908007e1041e01001008005cf003c60805a027c6c003608001190800445018fc1000206b6fc02f201f1e8001a0382ac003a2fc7f0003808f580d000040804e08481f9000344805894a7b40002506e30006031ab900078d571c000ae08296ed00034c812a08026350008708008080082301ab00801e080409103ca1c802e4c64880012080050b00879c8014080189d0447348016493cb0005a05403c034208001cd10d8c8803c080015b066b40802c,
  0x82c61b00007880620866a93000094802a0c1610001808155f3001ee0801808000a7080067901e83100040cfd68001a080bcab00227c8010082971900027c80180816a0b00197480aa0a1756b000010804208024dd00393480724a415801a408005fb1727e0800a047c040002080026b024d888054565060003a08023e300d0a4804824e25c00a81b27b402784474940082283b18000815ff08000a080013d0537cc808a04e2a00144080332f02dd088224080c6a9001b10828651c81c0002136b40005461b658006a08001190a878c8012069120005c4a8af8008a080aa3b00064c802e0801115002568800e567424003615f370000c043a38002e0802b5500f12c80020217e8002a08078fb000644800a0807af5002250804e080016f00f60c804419146400de0801c2b17339080520800b5d00732c81e831cf3c01ba08049630004088260080037105c6c8800c,
  0x80078d005b9880ae49acc401f40802159002e3c8184082e62d00012c82c019c3fc009a4f6638000c2ab070004e080074f0dfc7480143b852c01f608000490800061321361004e084958b000084800640cc38004e22b48c00ce089091d000080804008002d701b900801e249cfc001e080384102ffb88002a4e30c001cd89024001a0cc6580018035d380046080161b1c7a9c8042080019901843880aa0951c4002a98ea9000d20801537000c1c807c01a3f400687f2d2400400805dfd000b64835c079214002a080035f00c08880120443fc007e080027705d088805ea9623c001206b148006602ddec0020036c34001c0c6fcc009808009a9001894803002601400060801999001828800a3df2cc001434400c0072080e3c5000268803c0800a13011840803408000ad019788800e080203300889c807e107b40022c,
  0x22190005a579c4c002a0b1148005e439d64004e080832900aad080b655f5a401620fc0e000c008000e949cd20801603d134000208061550043708004080512500a1e88014030c400028272f70002c0801af30fd8e88010080006702ce08805426be30005655dc2c000408101ff00017480ba08014593974888344080017b00c0a0845609ac38700001c80288f9afc005a2cef50000603b13c003c0800709003ffc801208011e7007ed88042061adc003009396c00140801a2103fe84804e080c5db004f6080a8034d3000ea2fbeec00e408000ad080015d2499ed0094080f0f700207c802a1922880018080002f186a688018533e0800320800c911cd83c800c0637cc00460800e590d35908048080006508000ef7ddb41001e23bb84000c51981c002608113cf000160801c97ee88002609545d900002c803616b530003ab0aedc008a,
  0x801d3f0abd90803c0800515192298801008bd449000048812012e3880066187494003824c1240018080dbb900014c8178085623f0000b4846208009ef00d1e880080805fe3007918803408865130000608044048418001825d1e80004a04ca0000e05cc54000c4faf5c001c080010d090c84800808001a5080030100dbc500a8022e2c00ac05472c005c7fc18400c64b368801c0082015500166880fc08016af062e808026c6f20c00600817ac00220800b2d6699308060090e1000087d1da00048080210d007d90802264df4c00420464b800420801b7f003714802a0231f002a0098190022408391b70002d88100033b2800146cba800024934c8800220800ac1008fdc80727cff5000240a7bc8000e1347f40042d0fe3800160a08840386693b5000100dab50001a7198540036,
  0x8042d30229e0802a082c70d0002f4801809a6d4007e394b600018080042d1e3ab0801a28afbc001e08247ff000e80800a2ab79c045c086605b00003c8014081595b00017c801808039bb006ecc800602a67000520800e570032f480060802113119be0802407abf8001a22379c005808021c700f0cc806810a31400065b6298006a0802069001044801427a32400880e0de4013e08007d322f59082cc19dc3800280800107370698800601f6bc001e0daca000263a714c0096080316d00ee1883ba1bbc74020a0800cb3001fa080360830d490000c48004080390100081c801a3b66c8004201a69c002e0306d800a408033d300e450801008000e508000e90489910026082899d00005c80060802afb001438800408003550127b0809029faf0005a1dabf40012080158f0018d8808610129400460800013699300824c08164c30000a880e40472200008,
  0x914bef000030800e0bfd2a3000004804608003056c7c9880c20c5d340034081943b00090c8012080008308000df086e690138080024b01039880fe0801ab10036bc8036117a00016008088cf0042c080140456e80040197ec80050080c59f00024881180802c690095b8814c042ef00048080ae0001008000ef445680802a02862c001808004c11c90748218080019100cea481bc080113922eab4810c08003cb0cbfdc80562c10d0004019a4f0009c080060d030a088056080002b080010f1774cd00ae3850d0008408411df000208802a0808aa3000734800cc44d2c003a346158002a081efc100033c80c29ba3b0004008044c9000390800c0803745008088802408000892395b080120803cbf00fef4806653d540001808005650507908006080edf1004d94803c8929d4004a0803a4b01d458802e1a34fc000e080c7e100088084de06714c00c2091840004e080ad05002554801002c6ac0072,
  0x24078009c0804723001d4080307c1760009608004eb03b3f48044214b3400580f0da4000c0801c2d001f2c802c080ba41000254810c12aca400e608033cb00bf0881920803e81005e94800608070e50131c880727b5d4400d849870c0058d58b7400426c4770006809194e900002080040800047390528800c080a4c50024c0801e9a7d0c001a08003b901e37080464f0d1c001802445c0096263da8003008028970b2c088104026d8004120800a4900f0fc802c66e164007c082c7e300008480060801e710f8a00809c8113f800260815c3100118481180806ff70004bc8098617e9c001c08009430027b481700800d8700d26481bc091ed4001c02244c0012080762d001ef08008080187717bd208010080017f3306008012080ebc10008f480300820e97001194801408019db0349548184264c54016ecaac7000a4198a2800040801d6904c9e08048,
  0x8014e7000c0880545d553000060806d0f001bbc80180d9304004065901c00aaa0b200005a03a06c019c679ecc017008028db0053748096080109105d5388088059298008a04ab2c003e6e4fc800301541080034080044501986080306495c00038273f1000420894ec500001c80c66d08400352080090501758c80126e5938001808000b5080023b037639002408000358c8980803003c72000b47085880056249afc00280800ceb62d74480560356b000a208010e7001c94804e0800df304cf908442080020903f4bc8036080089b0051c08014080b04b00090880040800a8b015ff0803808000f108001e7024921004e080011b12d75480420800a49005d80801608300400025d6ad00058b621a00030082c78f0000c0800259059c00480803eb900f88c80300802c35000a3c806408000892d9f9c81ee19e51801a42724e0007ec9daec0076,
  0x8007b51227cc8012080006b3b19d880144b4420005a0822a89000334800c0800dc90189f480822e011000380803275000620805408f5219000038804808006df0754d880a608006d9017124804a38fb8800be33caa40012080a4f3000198802a0802a5500165c801a080003d080004918b1e10030080007f768d00803404c068036808000b302a4d883b4080e48f001220803c088502700002880ee03bd9c00ba08001191249f8803847e7a800acc8af30001401fe8800420a2ca4000a0800e9b0026d0801a0801c09013e7c803c080023b0189dc80883f1efc0048185e2c0002abdcc000464aef2c002602d9b80016097b3c00180800095042624802a0809ce30003488096100001d5c94b48072382a58009c08000ef33801085c005cdd0001616eb640042080244d0012c0800c0ab048000c6cddd0001a080f04f0002bc8028425d24005c2d6e6c004e,
  0x80349700abac801227aff000162352cc004403e2e40028080047f94b51c808c081d3c300007c802e080051b1a530880d80800745005f58815e5b367c00407232f40014423db40018080033b02b204804e08838800162babd400065bfaa0005cbb2cb8002a0584fc06ba080107901ef20802808003f1005a3080380da2a000040800fa3000ee8800e0630a4000ad4a138002008078bf002c388052080006d02c79c800601b4c80048080025f007d28801e0807e05005a3c801208005290f00a8801a080122907908480421306f00058030360003c08000c5087af880f2080026b00607c804075cffc00184a7bac000e0804d29000b98807008012b5012e88809251ff7c0054153cbc00d00805da300eff48078b60c34001e0800071768e408048080388f014b50800e083aadd000044808208000f105a1b084ac3c2ca8011e080155f0779ac8228,
  0x8d8a4006a080146b024d08804e0800bf542a47c8084070c2c01b6080013d0690a880380858315000038806021f15800cc080017bc1f000800408f9e9b0000188038080158f05cc0880180837333000158808a08006c50c998c800a080006d080007f4c92310188080006515992083fa0800a1f0ada84801e852870000c0c71b8002608003fd08004810037b500523b51b80002081d60b000dc4805e08046090004c880740801feb0140c0801c080004706649880f27772cc002406fa7c002208001670e19a880560800fb30b4014803a085e4e70000a88014940f10000c080711501a8d8804e086c2b3000074801005367c0074080025f314d7c80a801bdcc01300802c77068a6c800c029304001e08010912c5a7080540821fa10001f8811a952a7c04fe080100f1a2ff880de080135709d74c8014817054000408107ef00039c806c09a048900000c8002080011b03e9b080400803c7100051080322c31a4007e0829717000070801e,
  0x8002dd21f9708300036b5000403aa790004e080003d109af48008080059f0421e480300817249000f2c8096090868008271912401b8080644900034c80402160fc004e02fe68003c0817c750000f0804e07f2e4007a0800737174940801208050e3002d348016080091d003390805a0213cc00680948ec008808000bf014c9481b20acbb8001c14d9c00012080177b168e4c800c0f28bc006208005810071c0801e08018c100170c813608025970232f88176081908b0018d4815a051888001209f1ec002008008db00472c80340800e4b00564c814608013df0a102080340800a971378388044063cd000220801a2300096c8026080092b9c7520807208f4f99000034805e080003d049500801e2c168400022a5e40003c08020e30011f881da07fc04033a08000d32a846080c60803d4300219c803e020cd8005209b3dc00aa022ee0003a028b540080,
  0x807aa5004dc8806a0ba564008c080ae2300083c812c159acc000a08003a12d0630832a0803401000e34803204e9c800180910a4d000038802a0805c4d00724c800a0807c69000b408032038644004828d17c00300805ed9009c7c80120800425080055700a0890054080577d00c7a0800a08001330fd3bc801a6733a80034080089f00b6d08098118940004208000e50203ec802208009c70a9c08802a052d040012035a0000320805897000ddc807e081631b000f20805e03ee5c0020080d5fb001f3c805a1a02d0003a08138470015e4800c08047cb02fa9c80420800097080015105e1a1005a080005902e20c806e080043f06f770804610d7cc000808004a306739c800a0c9f6000020800aa9072e8480480449fc0060080738100bca4800c0801583006874803a08062dd0018c0802a0800359008e44833601dd000044080004906e7f8804808c54fb000088803008003a102d3e8801e0276140096080008b08002f908ba610048,
  0x37a7c00aa0801115013840808a855004000a081084300085880780800241025098805a080014b1c29fc802001e56c00060effd8005208003d1007674809208019810018a0800c020738004608002dd0506f4801e779e80001437c198000416d7f000180801ac9043860808c080016100baf88010080615b012be880ae936ccc0140080788b0006dc8022cc8718019209470400ea08000d3012990804a08032170009dc800c0836bb100025c80963e3ae8016c085b8910002a081d0080477100308082260a52b7500000c80321f26500210446a10007008781e7000090804e081106b000c6c80320807dfb0014f080160e880c002608001c9009b78803a17c52c006e0807b170072e8800c080016f0552d080220808a5b0010ec800e9907d0005a085f443000184805208004e10febc881fe4c77b401f8080017501e08480ba0805d650108d880141602b00058132c00008c,
  0x10a410004c080179b00c9d8809c14bbc0007408001bba23a28802865f74803c8080a7d10002188018086c14f000038802a08005150070c48022080f0d90001b08024080275f0015a8801a08034d3007e2c801c26f6f40006080006b080035910f891006e02bb34013e08007c9027ea8849208001a508bab4811809994b900000c80122b99e0001e08000f1014604801401b81400220801e13093108800608002ef01be0480320859dcd00002880122586bc00280843c490000e4805a08003d79ec3a080420800355a01fac806e0803fd3006880807208016930139cc800a0819033000648800e1464ec017408053f502f5b4805a026dd0009ad55d3c001e2a91e000660802881000dd4803608005774ba158810a0805dc10002bc8064080009d1bc114801e08174c50000f080300380d0007a731eb405760801c4f002050801608047870092f4805a083ce9f0002d08048080013d08001b107632100140800713283508804608013eb000bac800c,
  0x5178fc003e414f40003a082d9af0000e4801a39d2e8009c041ce001ae080844f00062481769d5ce800640804819004050801807d3a0012e049a8c01440c16819000004829808002a500f96c80e608009f7001ac0800a0fad4c0038080a9fd00016c8006080f209000b30804c0801feb003048805a08008e90024cc8048080349d00051c80da080011901dce0805408010730013e880f0c0c8c8001c05bce0001208005776c2d0c80121c96c80018bf43d80050080741b004688804205b63400f624b94800fa081b145000954811408110810029048084c0638400120801a17002a3081c40356a801960800527008784802008006851e92a4807c0babac02880819f0300054c804408029c30011e4806c0283e40046080c7070001f8811c5ca5b0000a025cbc003c13d64c005008000ef01276c801008027b3003dbc800208000c70cac60803008662cf0000408018,
  0x81e991000270805408000c5080061f02932900420de29400060800dbd001e7880300765a800660800065038c34800c06aa94002a08006c501d5e0808a097a4c001e2734b0003e1cf06c001c669e4c0032454798004805b7c80094abfc00003808020110025f080340ccb28000c080092f002790803001bd50002a1ced5c0006081a8a3000630801a080062300274480a60800aa90174308002080130d2294ec83cc031cfc000408002dd010b0c8018be532400660800527037ef0801808000131188008024080135d030af880722172540002021070001c59dfd8007e0800a9f04164c856424ae8400080800d81003f148030080094f8ae15c8028080007f9e0fac8002080109d00101080a6080d74d0001ec8018080032b08005ab00a14d005c0908fa900001c801c0533340006080021d0d2eb8803e080025f4c5284803c081039f001aa480182df304000608005cb0051688016,
  0x8061ff013a44800407628400020800371013970805a0807d750008d4802a0b656f3000008800604105c002e3e41e0001808009fd002bb080900801b9d0284d08008080be9f002bc080720d45640004144b7c01269aa9b80042a7b914004808003a901c0d4800e0806a690015988076027cfc06ec9ace44016c080035b04cb2480722c7ac8000c080909d002c40801e080abf10014f4801adbb870005e080089b11403c80600592a40068080368f0034fc8030c284d4006608003590b99188022080786100057c80141e92e4001e0863d930000708004080594d001878806066676800f20808f8300097480460801dd702e4288066d1dcb400620f5398003003dfe8002808012bf1875488020a89d78003008244f1000218803c0395e0000c14ce1800905bf4a801da0800acf04aa448108089a16f0000bc83a806bb54036c113edc0046,
  0x621ac006a0800c0b040e908012080082904b14480840804771002ed482d80804efb000fac807018e2d40024422ebc0026976f60002e0803835002514835a0801021005df0808a08002331c596c804a0c59d80078090b0d3000038803001ea880016080016f03a6d480b4a08ccc018608032d102e48880061d559c003c19e54c000c413d6c0030b37c84000e080378d01f4208010080013303b4c0801224654c003608017b900111080120841e7b00003c800e080ba530024b080106e5d70009696ce040002080329f0088a0806c082f695000118803008011590027c88006080123723b8ac803608004e100e5f08016080bd4f000a8c8032080076108a7a080d60803cdf01e6e480240cc6b400b603848000580ca35001265bb84c040e080019908003e501d2c9016807f2a8039e08298250001dc802201e2e80008308c48002a0800fb30023fc80062125b80006,
  0x54c04006408063d9000474807807d60400a208009e3123408854e08004bd057f1c808a087d82d0000688006080198111a8bc80961a09c0001253f68c002a080349d06050880180838e9d00065880043e74b0002a082419700107480ae08004eb00312080480bbad000080478c002a00800089022100803634c904005e230ce8001808000b502632880240800bc300ac2080240803c6b0003a880060801ea102ae048086080092fae52008010080027708aa20815e08009a90055dc84f83cfaac002a4d8ca0000408002ef444ca8800c104dc000120271a400321c9ec8006ac15c0c00420801a3f012660802014a3a0000672521c0028080017f010ecc80385f714c006a0804ccd000f00808c08020770f5ac880a00800101a5520880f20d810400c408001b10493148014b9a40c00060808f9900a10880c408024170124808002080085d0679cc801008017d504683c808c,
  0x80386500068880d6215334003c0814281001a9480aa023c20001c080108507a41880ea7855bc001ad44c200018080283d0089b08024080156b32fde880581d37a8001e08058c7000e94802a91de08000e0802cef000ed48030081057300022c8010080023304127480380a9ebc00c40800f2500227483aaa1dac00034080406d014d48804a0800d8534e254801808a0d3f000034806608006075385b8800c0801c130015d08028080056500ed6080480802a7302aed080120802597001fec809c08001df0335c48036093f8f5000018803271867c011e0803b2300169881f432b00000c414b788006208007c300226480160806a8d00154880181aa0a800780f3d08003c0800745971610803e08014590cd58c80540804087002644809a0800133080030505806902640800407005910800e080033d08003d7019f9d0012083a85f0006508042220edc0064080b9f9002f0480aa08814f9000110802208007bb0c513c800208003cb0047f88042,
  0x818c6b00049c80903a99dc000a0806ca90006d8801233dd7c000216f06004320801591007fdc804608006f702f0108066085273900003c815e0805da900093880a806fde80010028548002408001bb06e550808a0801645002784801e08055b1001ce0805408002650f4698800c08007130061e080e608005a702aca480ae084b179000098807e249634007e08000b302c240807005a720006608006fd00a1c4808c04d63c003a0801945004098802608002a50e6d5c803a081f8c7000c7880c00800617602d188030080010f0e320880565a109c04960880cf3000090806e080020b029b84800c080058f26d61c803a0811eab0001f8801a0800a990049b4807851b90c00542145640006757c30001c08020e705d1f880620325dc000408463f30001ec804245a5d80012bf03f400de028668004470fae000ae0800295080032b0268650024080243d005c2c81c60809acf001dd080ec459a2801e0,
  0x4218c00500f82c40018038794000c0805a0100adfc800a02aa80002004f540003aba147c003e080149900fe90804808024a10243408012324404003008086c5000ba4803c080f1d50003d480540c85e4003c835f3400880800a85134214824e08004690800821003e0901a808009fd0050588218041ac80022080163320e38c8056082b2890002f880460b589c00320800cf7017ea880720818e03000efc805e0483480038d5aad80040080296f0333488024080090511acc0806e0603440046080067f0453d88080080170f217b9880600c0548003c862de0002808000434200f080b4080048b0032588018081d7a300019880ce5b9d540004081280500018c80080809941000c94807c5df24c027e0801bd90008f0830a0800b93002274800c081fd270012cc800208001d3386f20800402fb0800020d0cb4000c0802af1030704801c48b7b4002a07257000da,
  0x8099490012e4805417b0440098080021d0db1cc80040803d19004aac806e0807beb004c0083601a35c00480084c2eb00034080e412f0f800240803afd02b1f080349f5808002a0800cf700be44803008004bd0320648048114b34000808000b554c194802208020510174f0808c041948000a171fb4005a5170500024080010f078ca8800c08118c7004d10806608004e10a443c80180801bf706ebbc8036080b07d0003a88024032c4000a4715ce8006c08018b30a3a20800a080271700477c80180321fc002c085bfd900029c802a0800c0704ce50802a0800d1300b65c8046755970000c0e16a800740800cbb47c570814808000ef018cc082160ee47c026404c164027c080465d015c84801e3d579800a2080759d00045c801a0c15a000342fa91800442e931000642e3608001a0803c350287cc801e080029500767880900818e59000b388018607e380016,
  0x47f554001608012b33fde18806605c784001e0804600024449e680008083c73300015880700800d3f1441c880780800191008e08803608043690021e4801e2be0f0007eab066c001e325c08006808013af04d31880047f17c0010e0800c5f3a46dc81b098736c000c096955300002480081564cc00460800b2d03b1f0803e0801f85000d94802a08039b3001240807803f470004e4e01b4002e08047e1002c5880540801f51002790804222f2b400f008052db000c24821e078230038808556ed000300800608003fb047c34803c0812bbd00155480140b3b64001808013d9007334804e08001612315d880060c4be9100000480360803f3b01c15080840801f970028b880060800ef90232e4801290da18017e2e2354005a083177d000078803c111ed0007208009ad0016ec807e18f330000c096931b0000188020080215b002cf8800a15db54004408073ab000b448010,
  0x8010fd26913c8008504e8400281fdfc40002c954b8000c0800463006af080180207e0004601a604002c06493c007e02e0c00052c7133400080818a750000ec8022080baa10050e8805c085723f0002f08088080044907350080e00808ebd00224082c436edc800e244edac00243c5e2c005402ca3c002408012d1000ccc809c08008db0439a484260800d0107f8488042030cfc0090097f14001a08006c542f7a08036080f99d001484804e1d30f800220bae1c000840751c002429465c003c08007eb00307c808e02faa80030080cb53000228804a08003c708008830044250034081d9ab0008f4802c081682b0002b480be080076d005628821e0f06a40136081b6d10000f08050080028d05f050802260bebc000e0b04700060080085dd9d330801e080038f09c8bc815c465d9c04080573f4000401a2bc000c482c7c008c,
  0x776dc008a08dbd5b000018807a21b7a4020a08020e3000a70804e7fd62c02980f27e400fe0d373800105623c8002604eb6c005808016a9000dd48078047acc008ac41e08000e3e90140094084a68d00003c8050203fb401081a447c00220a953000a25c475c0014096171f00001480340801a7d001e2480aa080013d04176880be0562a4012e080474d003290803c0803091002b28811e080015101e654819208000d308000ef02bf690134080570500041080b80800773227940801a0809b77000f6480de08066b901d590817a0801eef000cbc819c01fa64001a9b0d100070080011b080015b015bd1003c080149900b298801e0e130c003c21438c001208000df041f40804a3fa2ec005a022258001206339400900800bc3015a4c8022039e700510117630007e080a463000bf4801404586c000a08001d3040e4880300a0ea80036,
  0x8006b9002738803411cfd0002a08006bb010014800e080dcb5003a00800408df6f7000048803c08186d9000180813e081a63900102c80261b3f38007e080042700e9a480720800e350421788022080062f1fbc84836e3dbaa800c0080305b02ffc8835408013490212b0802e1cc44c0008080e6e300195480220877791000120801412b468001001d7a8006008019b1002f28800601f02c007a0ead88002e084717f00006c8002080050b00435880dca9e840000c08001d306e8c8809c08020fb00b3d080600801d630077d0803808018851938408004153be8003ccb8440013a09713c00600ccdac01003970ec0044080109101261483e80800cb30b828481d6080b6ed00a6488004080c109001080804808005cf5b31d0801a08028db00391c800c08043390538ac804c15bd9c0090087bfa10000848032059348000c080224b005bf080040ac278008608008a50042d480342960c40024,
  0x8083dd001c78804c023640005434bc1802d80804679000c98802401a5a00304080083f0194888054090377b00003082ca0800923006b04800e080a7b900124080240215180006088587f0000ec800608004cd29afe0801e1dc39c001e37160800d01c6008002a05d9e4002a08003f505d0608062080004f03370c802a0801e2b005f98807e65ca7c001e083a97f0006b08052080061701ac348048080020b03bc1c80380edc44001001c10400bc08026ef023f0c810c3706a40144833a6c00262584780048192f98004008002a108002cf0242890014080cec90020b080cc08000a7080015b0fd259074e0b47d40002080634f0022188036081c23100163480062299c0005e72faa4001e080232f0014e880420297cc003c08026c3001a348018080016f00cfb48006cfb0d000327bb374005808001670140348006071b5000f00622b000020800407025c4c805a,
  0x18ea0000380803fcd009ef080420800e3b3f0e1481d208001a508004810104290032b01a6c00040800e094bf84c863e0802e33000f8081000800151080020903be81007a080338302ffe4803c027ca4002a085a98b000040800a7d86140048080009d0bb44c8030080107300125480620b1058000a080151100a17c804e080011b08002d702b309003c051ff000380802ba50c05208022856af4000e080125f165100804608113330001d4808cdbb4f40136080023b00975080e4080116301c728805024e528008ababd7c00240206cc004e082a4fd000130811a087be6f000134801e022360001c0800c11002718821c5c3f7000626b3d34013608023d50688808144048e28012202938c00be1be058002608006fd08d97c8066196ca0005411ca0800060803e63000d648018080162526c57c80285b4124002425e4a4008609ea45300000880340801777000e108026080033500db048006,
  0x8014e7194940808409e9e1500001880600800ac110a83880300f9528002a080446f002b5c8012ce56e0002a02f10c00a40800463080089b0047b501307171bc000c08012c106093c800caa26140026125908001208d79c0078080467b01054480d8a66604000a54d1d00006024dec001408028f70011bc800408002237ed6ec80420805e4901437080540803f370089b880081dfcf800600800a310fae2880a208000970ad44480ca0b6340045610efcc028a48908000780801951008990805226c79c000e080e2ab005890801e080329f0075ec801608000116a24088050080a1a5005bb8806408000a7015900803c08070f900958880262304dc002402628400ae0b13f8001613707c000c512364008a08000ef05c1c0803c08033790048a88062056d04011208000970c65a0804409d9b80028080017b9be6c8804a08028ed04b45480189981dc0022,
  0xd1f70003c69aa8800180858dbf00004880ba2d1fd4022208024bb0008d0806e01c16c004c08006fb01e5dc813a0802f830069088028ac8768006872b3d8007c0801ce1112110810e6dee7c0026080050305282880700198d8008008032e905e178801239d10c01620800593081a0081b6620e1c00585e191c003e30a59800220418140042080055d0ee3e0802008004c7003d6081ce08039fb01f86481780470f4006c08001255bce3c807a1691f8002209a554009c0787bc007a081fe85000c6881fe070c0c000a1d5fc8000808005d5006c9880220204fc0012080009d0920d080486070800018082b021000150806e08002e708003fd015395006a080121f18ada0801a03e0bc00ae081bfe30010108438080134500182081f8692c500022087f7d7000114800608064c90260a080060801eef00be2c80246242c400121121b80054,
  0x8005b307bd0880080801a4d0d32988076020b7400ce0801ef711411082e208009a900d9dc81e0080050365fc9c8138a1b0b400280401340042056bf8002a5e935c00380808963004dfc80060800653004798801c73fce000060804d95001434800229b0d000580808db5004f208060084e7150003608018c11bb0002408b2a4700001880c808091d900425880b2a5366c023608056b10017a880481d8918007c0216c0008a08003971bd77c801e0800043057930801208064010015cc80267496000048056d100106080162528dff480a8123d74004e08007b5027708810408005ab106e7080aeb1dae4002a068cc0005e12ce94002c08001df00eb0480100ac76401440800ce5063d74815c08073570034448026080010714dd0080720291a402dc0800a7502da9c813c0800fad0d9b0c80aa080510d035228803c8f0a2000ca0800a2100645c80440800e950c0b5c803a,
  0x5ca194002808012fd00510c80b608000c101f1a8807008003d70c9ac8804812eb6801ca4cb8d4034012882c010a45cc2000b4b7a31802581138e80030081c8c10000b8805a080e6290014548016671e98006c08e461300003080660871a4000c02742c00061ffd40008673073c00640800aed01b3e4802044642c0004080518f0234b480840b4834000893282400524afda8002a08008db001d1c8092080012501d9b0816808004fd5a7be080ea080033500787c83300814fef0000c480de08014b10102708004aeb4a8005401da00002a080b39b000384801208080f50008b880de080006d0239c4808c0287e40102aba49000340801ca30840a8801208046450011ac802a08039cd004fb08072080017b1cdf1c80ba0801d71025a58800e08039dd046484803608023c91097b0802a31946c001c08030fd017904801e0800419105fd8802411eb60006c,
  0x800e1d001b04800a080015108003fd01375901b608000fb3704c487aa08005d55f7498800808002ab006ba8806608020a10012ec801c03bfc4000216e500002806b6100006299394001a7781900030080006517b250801e16a58400241000071387be480a205dfe8002a52c24400580803bb90378fc801e0e3418000e1a791400220851b65000048801a0df4fc003a0802b69000600808003250000ac3292f80030439ab8002c17d7100064192bb80038081be1b00011881020bcd5f100000485d60e69980210c82a08003004b6e8001e08717a90000bc801606d1a0000e085640d0001348082092a00005408004090145f88018080215b00f768808ad1fed4001e0807b35004b78803c0800b7b00546080180801d210314d0803608001cf60cedc803608011ab00343880243a97d0000208024c506ff7c800408043bd009cfc804ed1e248001a,
  0x1740b400141c6534005451d6fc002e080285b0a0b30800646cecc008408000f1080011905487d00d40801b31002354800608593db00002881725d2ba4000e0999b8000609a574002808007ed52254c802a0ba1980048080011500f4f88030036228003e08018fd052624803608003fd00d04080601a1a0000460833bed0001bc80d208005b30093f0805a08047b100a77c804e0800059031680804808006bb01443084b819a180011e0800b6f025ee4804a0848281000070802e06ae6c00360f3ee80044080000b407ae0801210a53400a208004d568d8c880d283255c024608041cb000728802e0804627007b6c80a20800a61007b488026080005908001190fdb05000c1cf55c002a06a5d000120803b5f001f04801c0872fa3000024801a0fbba0002e08051d3010a7c800c0805d4f00093c8044080093508000c8022081ea6300192080740803ae10003e8800401fbf000300ddd900032,
  0x800b6506aab88188080e363000178802830d3f8003e0800f9524a774801e077d5000b8081fe530002a0801a027aac0076080ab71001c808206080b7d1004bdc81f621334801200e90e800bc053030008e0bff04002608005d5013f288042080307100e74c8004080004308009430361ed003808004a90040dc803a08dd68006e0800a1353109480420277a800160800f0d002db4802c080b1dd000b9c800a08152e1001200801e0800bb90014c48050080d02100158c803c215d74008808008690222548090089501b000024802c0800b571b674c80fc22c07c00700568a400a2c5d4c8000e1621f4003412aaac012008013d90793d480e648bf0805a62d2014002e0816a33000e10801e0802bf30812f4801408c1a4700006480660800295c7802080580800b518b85d08044080327b000bc8807c08007b5247e90801e079b9c004e40d5f8008408000e508003470268b10026084680500008c8004,
  0x2e39400180800a3935caa4809c70a7dc0036080bbc90002d8803aaf37dc015e0b69180400082f1f10006d883ec08d8f000100803c4f0150f08050080076d0047f080460800355080069d00552d00ec0818f3b00116c8016d14d20000208190510001c480820a33f80018080002b20bd5880380b6e2800220a2dbc0014c43fb40048081fe3b000b2c80460818b9f0000f080140800af11407f88012083ffc004009266400a832d264001208011630c5730802c664b68000c080121d03b8008268080036d01905081b60806817000264800e07ffe8004e0817cb300196480ee04b75000487dc3a0000e0800ad901e70c80120beba000420d5b2c01240803bff000a8c80de080cbff001a58812203248c000a0d7b80000c080001d080010f082639000e0806b570020b4803c0801499001b3481421d871000ae0914340090080023929079c807a081fb6d0006e080dc,
  0x8d6a7b00003081c476a5e8002a08a24a300005c80120598d00072080c145000ee48010080341b0007bc8008207d2400a608004199cc870806878ad60005e273984004e08009350b3e98802608068990008e4800a0922cb1000018808408012710032a0802c0801327020b18806a06cffc006e08af93f0000288072081533b00032c802202c19000780800029091080803e25bd5400280804855000bf48018080181320b8b4806c62e344011a2f1b280576d4696402b208004cd05d64880c60801cf30007bc80083e8114001602e860005a08018df03b6dc800861c7d400360385d000280800e210128a080a80800a6304f290800e081ad1100104c802801d4cc00320802c35000940800a080283f00423c801a04ddc8000c3b49a0002e1672d4003603e388003e08013191ddcd48006c2dad0003ca84508003c0802807005e60803c0800ffd03a048804e,
  0x801253001008808c0800557005d80805e0801b591e1ca4802008005d10ccefc804e070538009c08038a7000a10801008006fb014730800c0803c0d001458801a7c688c0066080732b002e18802a030cf4012408005ab2b356c801a080909d000de8801c08008290b74508024080078b028c3880ec02c8d000fa0800419056e1480b4080006b02bfd4838605ec4802b2084e0770002b48012080071f2971608082905c04001408002ef203e4c803a080045d180540809002aae0002008ded570000208036186ee40018080590300032c801008012c107cb0c80360305b8005a03081c00bc08005170528dc806608031ff0802c08052053f040044849c2c008208002810154b0800c05cbc800ba0800a3109be7480360800e75008ad8808608149e9001ad4803c08d5fc0060080092b001ec4800408004e10bc5bc82120800359532c78815a08005a70028bc83120800623006bd0801e0d7a3c0098080120d02a194806a,
  0x2cb60c009605e5a0008808952fd0000f080aa02263c002810000890c123c80020a51e19000008800a026c7c003807b814000c0c1ffc0022a0c488000e024a9c0016080002f08001df0db24100da08253b500031c84e408086f500021c80840341f4003259ca5800be0a1a0c0032080007108001190364a9006c05df200270080892d000340808805343000ae082634d00015c800605da98002c08006fd007070801c463f38000c08018b9000ba0804a081909f000ff4800c08001f313d6d480341ca40c0014224b0c00103be86c003608177c70000d8800c0800527005940802c01f0a8000c45d2100004080051566f318826073a978035e0aae1401c808021a10e75f4808008003056ae274803608008dd0345b08012baf16c001c1c8aec00021b20b0001808011c53cd1c0804c0836e2d000078803c023cd000500800a7f01ddd0807c,
  0x7550c00120800d1f013a608040080037319a3a0800e08034c9002e4c803408005a705265c801411c86c007234bcd0004208000ad160db480702d42fc0002037268004c3fea30000e54002c006408001330129fc802444cf640030043eb4004a736670002e080189d0017f4801e08159ad0003a8800c080457d029040813e08072f5003cfc802c081acef00009480f6080015b010d00805e04d8ec002a082d6250000908018080075529c7c080060802ddf000ef4808c2189fc009402832c007e080085f00c85880200774e800540959b00012045e74000c0800c5b227fbc807e08011e70256e8808e0a8097500000c83fe01e04001720800a81001b2482ae0d750000126e1ebc0018080202900464c80160803e2302a480801a024b44005e082214d0001508012080399500dfec802a336ca800420806f11004344806c0804be90203c48032da90680006,
  0x8007090e4e148124548cdc00083bf2e4003a080153707b318804a22ef2c0094448cbc00322a5e58000601fce4008808038ff00728480aa0801a87008b78809c08008590448408208080161500663080080800af1009e60800404cff8001e080341901389c8096080e6ad002f108024309318005c08009490109f0858c080026b011b98800208b74400f0080107322ffac80300808509000cbc8022354090004e441fcc000808040eb0003d4806608000e91925d88064032c1000840801b5500103880360802c230041348014091f4c005408002c502c44c80600845f7d0000c480285e1c4c003639d3500008080003d055f00805e2514fc001e77c058011408002bd0079e080623b2c7c006491d1cc0014080ef9300237480dc0803379008b14801a08006fb008a4080040822e3100013880ae0807d3b00420c841608015410e01b0800608004b10cf39483e4086a36100008c800c,
  0x80029503abc081b6080002908002a50ce3c50390080008b08001911731cd408428bf24007e2b4670039210bc940028080074b1b4c14801a538658001e0803e770182a48018385124001e1093600022095f7c00182496fc00060dfda00006081ca0300165c80623642100024027158000a080108730d404805c08000a7069bcc8034084f6df00033c801a0f3260004201b334001c2f2e9c001208000a31185008044082b01f00063880d208569530000748054084821100012481e008016e124e77481aa0804e950003288126039a34008410ba3c00d07f725c00d40fe92c002206c9d8002409bd900024083692900043880e609749f7000014807608de70001e0800425014a54803e3028e8001c08012b900240080420801843117564803c080008902dda4808613d39800a6083e6bf00017480ba08000fb03937881220f4c54017a08262c10002008216,
  0x80010d01e8ac808a0903c0002a081114009e080ae670041308118080008908000a7033d81001861029000c8082494d0001c0801e084a3570000348010065d84002ab4339000321dcdc400280eec8c002c0c091c003017dd7c005a09ed94f00001080d80805b2b000340807e0839ac70003f4816e0801997000b18800a14a474000c01f83c00082f31f4000a08000e905b8d880cc0800cf701968087580800a75001ff080c608056ad0068b4800a483090000605361c001e0804289001728800c08016190276f0808626d4e400280937add00002480080800923004c6c801617eab800680803be100fec88022080a10f00093c803830980c00220800425094950807804ba80001243ecfc0018080032b2ec434806c08001c101b90c800695e1b8008c087490006a10cf74000e093dc0000a2a594c000208016cf228508801e085877b0000648016,
  0xa4e0bc001e0915181000018805a03a91400600f201c00a208000ef0800269069f61000240e3dc001c06a0d4003208001d3020ec0804c084a9c30003d880423dd97c005001c76c002e2a9a68000808065110233788018024c58007e2e3234006a08005a70048d8809208096a90006a4800c08234e30001e485640b657c02880803a6d066044803a112a70001a08001d3383d748004080285b00a0ec80660831a57000168802c0801a4d0015b080060826251000cbc80223e23e00006088525b0000b48054080016f00b6dc804a04a0a8009aad0f4c004e08001a508001df012409001e4967f4000e0b2910000a08425f50002dc80560800047034a308034032178006608000b308002f904f2e5005608710ff000050835a08017230013fc83ee03b1c0004e080823f00c4d4802008324a700041c802808000c50313d4800608023bf01ed988014080ef95001d60801e1c9904000a18b910001e,
  0x8529a500033c80860800d035665e880840842143000370801208aba8d00001c8042081f1270009b8803a1cdcf4008001a144022621d068001e0e0f4c00de08d3df3000030828208092c3006a748038168bcc0082080291100b0b8800c08001754ba5c080300802e1f03c5a080e00800599007960801e082a40300025c8024123f2c009617827001080819fb10000e0805e080db3b0001d480540800fd30a8f9c8012038658008c08000c1185ec0802805aff0005408013eb32d34880140809a2500146080180825c6d0004d0803608005cf017644800608040bd0017a880b40804133013250800c080016706cc2880640275100116533da40034100000b08001256af6454026080045d004610805e08000bf1b1fec80120804b6d02a5d0816808000b52068e0826c095071900002882b20805ea501f4b4809408aa1401b223eb0800060822c370000ac80100805cbd0008f480247ad4ec003608006fd60d27880c215419c0010,
  0x8007db0173b8800c088372b000120837a081f9a30011248192368168020408000f12e054080840857df90001e882280808d0b000248804207aecc0040542664001a1330d00028265b6000480833d390005d0801208012b901908c801e08005cb00465080087f6460001e042f8c002e06928800544a81a000420b68a400aa08005d50180b881de01e3e400061dbf80005699ead4000609216e7000028802808012fd00b38880360c9a740018300504003c70307400605e440c009008003c70f7a348048080df990033cc80e6080132d0ac37883ca080193300641480b404c1940084425d3c00a80804061000a8c803e08014e7006ad8802a0241ac0006080976f00bf18800c08001a5042020801c0800761a4e548800e07ed3c008a087f3db00005880c6080011bb3a574802a08ac88002e84f5f4001e1a7300014a082a25900078c8114,
  0xb0b82800180854af90001a880400805abb0002b8800608015bb01530c80602592fc00200e37bc0102867dd800d2080337f0107fc82620802b3d001680805c0d29f8001e1037fc00acd2896400ae080cab5007e4880020a41dc00642419a4005a08016eb002c88801208095890007d4802c1bc56c0010080605f023de480720e9268003c08012530134a080d8090b95f0000308090c23f10017a080565d00855c81b2383ac80096416dbc00360911d07000020804608cdccd00002480240800ac100230480260800c3100268081ec155e88016e1b655c005e080bb610003f0804208232a5001284808c6315dc00760816c4f00220880180804c150006a880140800757859bd080f0180b900006087071100004480a608001cf0800313012589000e92036c005a080143303e668800a02019c00060829ba90002888018080d981000c78802a080139d02952c806608a8ecf0000188120,
  0x80092300c89480200803f65002abc80780805d0501f9dc801e08002d7005fc880360b9cb40010530d5400360803fcd00afe080d208007db1011b480ce08000bf01496080ea0802b3100752c80e40329cc002e0494b8004a21a604001608658c10000d880540324c000c80800d4f020a70802e080bcb700054c806002fd3c0372080026580325080d21f707c00242033f4003208041f9005020803c08000e300fe1880ca08004cf77a27c80d42134fc023a369ba800060ef7c400e8080028151a0a480681b35240030080ec6f000a34803a81da58002a4220f40002080016f08002b30132a100580803eff025c508044d78e58001e080005908001bb060cd500940801d8916a6f4800c2d0b04004a080995300117880180800bb7003c6883721525fc001ec73aa800b8080041b0b84588024081c6a30002d0803c0323e801160800595002e94804008000c102af24803c08027370045848026,
  0x8001070150f8802241c7cc0002080722f016f30800cb4be8800581a3628000203abd4001608c1879000018803c0a2ea0009008020650018c0801a035bb4005408005d1a83b3c80540860ff700005c80f00819e8b0000d4808a0800d81677e88801c08029c3002970806e0809ba1002584806408fd6c300002480cc675aec003008002b301cdf48050213d2401180802173001194851c08038c900105c80f0085a55300018c81040212cc002a08000c52668d0802a11d8ec001050250c00206fbe540030b53abc0052c66588001408003fb01b2b0800a0801ec100d41c80cc08039bf000f0c800e08ffc8b0000588004082fb0d00048080060200c4005601b84800784592380196080079f1aa6e480e00208cc0196080019173adc0800808048ef0006d080d6080490d003a4481aa0807f87015a50819402db48003a080230901a0f48098081de850004b4800a08002333ce7f08006,
  0x803ad50004248058080038f0267cc80060803d7b00a7408014052e8800461094dc0036089f8a100006080208fb060000c08059f50095788084080064d9d484080300504e0000c365ae8001808328e70002c8804214473c00240b5f040126080b7ef000700814e0801cf3012204804a2a5510023a08012b5006fc483ea1377f800d03f2748005c08038d5004b7080040529f8000c0719d0005a023d84003602ca90006c08002693b5248802608000b5264ae480840463e4005208001df127260800608031c701f194801814349c00325d6c80000618e7dc003c080059f62d7ac801619c89000ba07c1c4020008006f142ac348012080db8f0001e8801808039b30005d880840801faf0a5b00c09a081eaf7001314807e080746b0005d08588080009708000e9019141000846f9d000720800de7001994801c1274c400440b9f540084067d2c0036,
  0x8f58fd0000448028021d7400242979b400320800af12540f08022080042509c51c8014081e1af00084480103c7d94006c474414000608002f90077a0808408000f10106f880b60b14c401901b3534000602bec0009c0d70b8006e082bb55000074802e0a401001b60b56d402666b3cd800c411907001a60c19e4001c081dc4100062480060801139083280802408001390624a8800808008ef387ab8803c0800fe9005e708034080022d105108804a08001b1080046902a3ed00180800a8b003464801898036c0030083d7a1000104807c089eeaf00005480380800acf80d694803452cc14000208006230090a0804c080009705e7b888340800107080013301f0e1004e0800949005bd4800e2392880016080095f00339c801408011ab0029b4804e080029305d0f8801c0800ed10102c0804a020e1c0012048028001e08000c508000ef012015003a081073f0004388032081dca50001cc802a080061f009b608012,
  0x800737039a1c8036184a6800280801e950200b88008673dc80046081ddeb00011481ac0802a6d058f8481ae028578019a0800d6900d804801e12018800400392580062b3c854000a08055b70013208026457acc00280232bc003004475400d20803bad001ec0801408001fd08003b900dcd9004c34308000501c31e000040800293bda78880960803bd70006e4801ed4901000180807d3300bac080c80800167080049d02953101d20477b4007e021c90005493ae4800063a3ca4006e06968000be0811cbd000864801a093490006425fff8006ca10850000e0869fc10002148006080c8cf0001a880660804ac503ec2480645798c401882919d401600802bcd0c380480e03be87400360b3018d000008822e2621cc003c080010d43aa44801c08023ad000d74804a0801d1b0009f8801c539760037a08001afbb5094801e0802a6b000af08012,
  0x189108003e0801eef003ca4807608001df032c40803e08004c7005ac4804605c74801440fb61001c801dd60000808016cf001a508006117c74003c5bf55c001e5352b000160841e4300003c80a20226e0006e0800cb301eaac80061a58c804980801d53002d38804e080266f009214801c0802e5b00099c8008d4adc401ce0800151080070900b159000408072110009c0804e08003c7039edc8062421120003a08029690ae65480060803ff1028b60803203fd0c007e0800a6301a68080660844d5b000224800c977cfc004c08007ed015b94809801e82c0052080334100153080b4080a82900439880500800c5f0372b8809a2340cc0084080010f079e3c80661511a0002a05010c0078058d1c0054032e1403360804025005a7880f2080059f0c6514800a0800a3d4af190801408075f50086488058055cf800140329b000160817d4d002424800c0800d033d7a3c80ec,
  0x805d9500decc80560801e2f0020188072080075505fe64802895b3740038080c0650054f4802808002ab1401b480c207f2e000288339100054075528004e080078b0074048002083aa290000e880240c9080005e03ecf40002080069d0308c0803008206170003e080d808332ab000430802a081a64b0000dc84744366c400280800017080007fb0700d050c085d7d500004c801c08008f90040ec800887a99400100801a21060dbc80420f41a00014080dbb900138880040801297010cb0800808005b3029120801008000ad683ac0801a08db21100001c80822f1a68001e08045a301ba1480420801ea10dac28800e03f9ac003a21da2800600821713000108804a039574002a080ca6900043080180800a9f3539e0800c0800c733308d88058021168007e03c27c01fa080e20300098881ea0496ec00200813f870010dc802e0804ccd000b2880c0029658002a184eb40008140c440016,
  0x86ea4d000150812c080002f05f538800608021850040bc80386bcecc005a09ecd01000008804073a7780036080130701140c80208e1a0400820e4378003808003e508d6088054019f40013016f56001a008123df00022080a808014cb00821081f2985e2c011a080003d080010f044259001208002ab03c8fc80160805563002748805021a4680010085398002a08078bf001d4c81da01c6200092020b840214080013704b5ac800c01e8f4002407ec84006e08008290cd898807208dd3c003a59ae40001a080041b00e2ac80b80e2a1c0092080078b00207880ac0800509054060811003c3800028208d10003e08011fb02741c838e080060700fa388044080013900be308006588ab4004008005270800679002b75003801dd7c000a1000007080002bb8e001006018dd4001ee0214dc0220023a9c008a0861f1b0000f0808605b5c4000a0283500036,
  0x80023b11f36080180c77300010080015100fd50812225fec40010080024b03573c835005fffc005a08003053aaee880243e2ff001bc0800de50201b8809c32b760000ab3b56c003c04887c00180802c6904a81480660800083076278802a081ad7100069c800c0803991002c6480180865ee700006c800e45a5a0001c08248f500007880ae20057400c60822477000240802a0fbcdc02069d6d6001aa080ce7b000c348082727578004a0f04f4004e180002b130d088064583b3002c60807597004fc4807008397c000c080146f01c5e480500800eb90158b480400548dc000601d160008c01d91800220800287006594801408073e50005848006080485b000350805408004c10041a8801608000350704f480146b9734004608019990527888018080085f0098b8801a080167505201c800a08052c70013b08212122c6c001c080041901ec5480360830a790000d8803c,
  0x800d1300fe4082be080230b0cd83c800808b19f500001c800626a628001608001a508005db010eb5002c08085a3001894801814089c002e19a1a8014a07c2fc00da080293f02789080e8b29680003205569c0036ae8750001e080e91700494c801608019c7001068801408006f70046a08096021a0c000a01ad60006e3af19c001c0801da5000c8480660f960000a8219390006614ba0400140898dc00542c2aec008208000711234b0801402d5f800588cf568000808005d50087c880ae0800a9300a3e480b20806227002a48879a1e32d40016080025104bac8801418bd20000c93d718002808042850008b88032b3c884000a052e0000ba03a10400060a7e80002608011d1004f1c802e08008210099a8801e080028d21641480060800a21004b90804a07f27c002a08004d504ed1880c6080518901006c80701a17ec000e,
  0x23ffb4003608cfe00006061abc00660803fcd01b268803456a8a0000e0321140004080621d006ce480b6040550005803a5600002080591b01b8bc801e08002c50e612080180800c31017ab08064080184d0022688020021598002a0801bd705f9bc815c080568900060484aa08013ed0072b880d80804705011878805a09a1aa50000148004080644f00066c803608083cb000d50805608005110320d4814e08dd91d0000188150113ef80026080376100190c802812e8ec0056080e0e30001c0803438a888003c04aa6000680800a97052ed0804e1ad23c0010080078b053bd4804808000a3022a4c805008008c3001cfc801e080022d4e99688016089934007407a7ac004c0800e590010ec8204688d6400a408088cf0120a480220af4b802d02aefe8004a16951c00a8135ca40012080224b05ea80800c08042b5007418801e2713ac00847041c40172,
  0x8005f391e43480300808ddf0039ec8052889aa0000e78d4b400820800067051b408092085452300010480ca08d828008c16e110001e1079d400285f58b4012e080592100164882b241e624027c080100301e7e481ce080aa5d0006d0800c042d78003a080032b033d8c8020112604004c080bf6b00210c801e287a30002608010a300b09c8070ac59cc002a08008530968d08048122b20004e210c9c00120801c5510932080120806b2300135c806008011150abad4801a0d1c68008208001153288548066080823300ab7880440203f0000a08003130800373007bfd00140806421000b54805e54202800260800bb901b50c8016081e4000300803119000c60812c0800925003f1881040800295005c00823297d34c0102037ae8031e0803e4101c85480de55572000da08007cf00233c8012174fb800040a47c0002a0800cbb005094803602d900007a,
  0x81b2a50005948006646d10002a080f5b7002a24800684ecd0002c080e5750057b8800a08190cf0000e480020802ba30b7560801e0831f2b00016c80060e1cf8000a2a7254000c0800119080013d021685005008003df05cbcc801c046014002cba752c0028094c6b900000c808008016e5023ddc801008000df164fac8002080095f0043a880be1b678c000e030af0001c17e9c8006c6316e0003c08001af0800239026689005408003010090c08026305254023a080008320f00081c20240c40426086b02900013081620d8bb4002808005ab53888480a2080079d4cdbc8804e080ed07004464801a0498c800a68f30f4002c083263f0002b4801e1fe308000a0803ebf0020c4802405481c001e39111000080800425006980802228041c000608026c90190b0800c048af8002a0800b65007f74801e09ee38005c424c90002e194a2400360800ac100ff488092,
  0xc389af0000048012080c775000128803a0800d8b00369c803e0806e3b003f28807e3cc9440016082ef070000f080361e7ca400b00243ec0018036d24004c2ff2ec004808935e7000054809e0805b870077b080480808ba300a1208024028c1800060abb8c00ae850870014e1b690c01aa223d40007a08265790002e48012083c2ef000218810ebf1acc00240800b5d22e0648154097fb9f00000c804e081a24500108082a8080010d0112f0802a080973700d1d480240a3d2c00ca0a6800000812b47000186c61c0001823f150002e080e6e9004dac804e080004908000650659e9006c080011b6a20c080140803847001a68803608007db005cec801e0803a790003d080280800b1100cba0801e0800035064a7c80240800c8904a8bc80689f6cec006a40d7d800c20801bc5012b8480d201f7b0007c080031d004c98808c0da2c00246030e440028080006508000c7112ca505f4,
  0x2a430004804cb800028080009508000a706bfd1001208002ef0401f480060805ad3000900802c08001d313c378805410000137f1800802e7bdf8c0018080628300a65c800204d51000040819de10001c880a208003d1020b5c80620804a0303a220804c0dcba8018608018850114b4801a08028bb01ecf884920802d650779d4811a0807115000f7083300bbb10001806aa600016080187f252294801287da10001e080341b00252c801208001f7013fb08054041dd800560800bf501fcfc8036080093501a29080100833f410000f0803e0dd764002e1b0d680006063f5400c80801a6905b6b48022080058f004de880322c75bc001608006cd0106f880440b2c400052223a9400540823a650002f4801801d36400780800d8d0519fc8006a7683804c808095cf004548807a0800bdd006be4803a080164f016110802a17244c002c080044301fdd480c421f08402340800e090210cc8014,
  0x8001cf08002f50493150026083338001ccfa32000140800b7b124da880040807f8d0062d0801a0805d1300b32c8048080011506638c807008002dd03399c802008391d500014c804e3b4190001e1f676c0066080501b005c68801e057cd4004e083712100029080700800905003ab08050042d70009a01fdac007808092cb002844800e080008b025330803c15f7d80058044ef800020a8b8c00460800409004ed881020802c410124bc811c08003771351ac80460efc10001a080013d0ad7648084a445140006082f809000148801e0803daf00197c801808069d300087480840819777000664806a08002e30052808054081bf2f0005888008082926f0000e880c40801073058140800e477c0404f2080017f043640806a0ff20401f215e0e8002411cdc000365303dc008408062d500291c817a0800eef001188803e01cba4007803337c00300821eb90000bc8064080080f0e064c801a,
  0x803ec9018a7480f858fc54002e709188001802b57800480800445005208803c0800059896ac080e0080138700b8008010282c6000780802861019d70800208002ef02640480480bf5dc00e201f15801020803775000414800602c778003608000e53628d48020028384003405ee540210041fdc00ae0807fc3000798818008001a504f75880060800f670015e4802608017e90036e080063517e400ea080004746e8c0803a350a8400f80805ebb000f7c806a080040f0038888168188ad80026085035f000184800618f0a00054080323500060881020802f8303adcc801e08029d50020a8808abce12400ae10fe0800d0080017509ce2880c8080028301268880640800167117c90800c08000c7014ce8802a08003fb00867c8036080089f44dfa880b47e555000560ca27c001e080ac3700468880280801d2300cf18801a080d48300517c80dc08001b12d6fcc81682a257404bc,
  0x80b2bd00a5cc801e0847ef10002a0804803b6700018414a20003e08021a1063de4803a04c4d000f206610c000a11e248003e0d510c002a04686800060906b8f00001480283be50c002611068000540801c2b0014a8803008006c5037e888028080a6f10007f8823c29771005760809e1700454c809a08011a1002cd0801e080075702447480684eed5c0016080ce65000348806c02b68000660a530c004a04c7e0001008001cd01ef0080180807735000b1080120a013eb00000c806008a046300009c801842ae0c00420287e800240801aad1621b0803008002091d4c90803c02f748000c080b053000600802c08000490ef5a8803c081741d0002b0805a1f9f0c000a0802803000768800e0956a4000c0801f51070c1c801e0803ad5019c1880280b6958005a08000a702082c800668b5780054289d40001208008ef016704805a3df1b80012,
  0x6b46a800080473c800404469b80006081143500306c8024267204003c093dec00083bfc84002a0819fab000298801e0800841001f3c809a08608bd0001c8801a044bb4013008001c12db5d4801401ae7c006608051d300320081ce01dabc00e808000ef0312fc8096027f1800140811d1100124080060803e110028dc8070207e7c01044c276c002e15bb500002081842b0001cc806442bd3c000814e6f4004201e6b000104128f000721800007080009d9a7a9d006c080166d00642c8542080076104c3f0805a30f24400ea0b2d78023aa9c31c00580c321c002a080e34d0023708044086b5ab0001b880cc08079ab000530800a08003f504e1a4803802821c000a1995d8006205ca8c002808000e3080015d07c6d500480872d3d0000b4800c08011c501d64c80060800e71403b90803c073998000c08007db0a15e0801808234c1000150808a,
  0x39440006c0800125040298800c08000e5080020904051100220800de725c464806c0a9014003008030df000ce4807808098fb0056f4800c08001f700a89c8002080068305c8b8804208004b10bfdec8004080a7950002f4803810726400280800f0b02e82480c8080003b080044f05bb95001808319d500087480c40808621002634808c080380b006d9c80220800347004bd880069ca4640134080095f07aaac810e0842f1900003887120800c73001d7c800e7d6348001e08000bf01fbf480760800649022920800c23005800080888795000028801808ca4650000388046080017b02dcb48006080004716d19080c008008dd0835b0801e03f03c00063b62c80020080040f0039f88018080247903447880300801b5901ec38806408003c70a58d0802a93ae6c00300804ffd00582c80e40813931001f2c80bc879b6c0388083758900039c8042080002b0a29d88014080080524bf60814e08038410030e4843a08002cf0178f0803a7c6fa40008080062f270164800a,
  0x8001c1019d0c802808000bf032c1c8030071dfc005416c10401e803efbc000c18ff0400464e93d800a2557bec0018080454101116c804208b11450000908038197300001c0663d8003611ca0c00420bde2800b62c6564001e413c5003ea0800be94ab0fc808a0800449011c38800c0802da103f9b0805250d5dc008a08aa0d500001880303e1f48001808001a32808a88030080250101c1b8800c034f500008080012501826080b40805527004ac8803c08013ed030580801027f2a0003808b1b003b20808ac1002f1c804808384d300006c808c080b56f00014c8028bfaabc004e0817b5d000ac8800e0810f070018ac801842a12400480802353009704803608242e9001030810c7f1808008a0800419037adc804a10d9f0001c022ab8002408c00f100003083b015b2300030080146f066cb0804603681c000e2d84b80024,
  0xa7ab00010922410001a89ccb4009a41cec8027c08002b30317d08344080025708005cb013179000404a70000a4080150500a0d8801846f238004e04f27c015408000e527d134802c1e3be400b223e36800b00830709000058803c080010f034c708070080214100e79080c80800b7b45f7408048080270005808000c1080047f037501003e0804fbb002d34801cb05734004e0800f43062d30800c080063d3a91e880024ee48c00340801cb50837cc80da0b6908006c041d20022e11523402140804879002634804e080051b012a80801e08077a7019734803c08000bf08000e508bf45002c24df0c01fe0800cb310fa08827608142a90003bc80460b1f00001a0801237002a74804c11d63c003608002f527b0b8802012a958006c0801d23000d90802207682400a26564a8003c080167500b49080540800a850097f8804808ae580030052d5800680839dfd000518808a,
  0xc2e784002226112000ba0c5fc4001ea49af0003661bb64005608000d30121788292136be4024c0809ef500029481b008000f10d377c801a0379a80028080006b080074502f839001a0e85ec00221d89800002080a3e7000334804e1a2420006612cdac008a0800fd1033a00802a0800b9b2ccb6c805e0800d55001f5081f40827ef5000808802403dcc0000a0801fff0dec24803c0800d3f090aec803e03140800602bc808000c080092f0882208028080001708003df30fcf10096023eec0018cb3d8400c208022a312ff108108033e2001ae0de1bc02360808447002128802408001c933479080a6080aed10003fc816208003fd080064100888100a40ac53c90000088004080011908001f7021e11003808025e1001dc0817208027af0070d481320802c59016c98804e0800419005f4c8008154a8c006c080d8fb00133c8010cff1bc00060809a25000d98800e0801d950199fc8024091384002a,
  0x800bf5002bd4820a080107b021330811408032f9003648813208166370005c48006080137b076ae8803008206630008b880020834b7700085c801808004cd019114804c17d05400200bbbf4003c116a74001c0d6344001e0556e0008c0800f431caf9880e4080033d747e00813808031c3002cb0807205b0e400a6080031d015ae08086080078d49ba3480600d5a34001c083eeff0000e4806608006df79e2d0804e01be94004a8bfca0032a080654b015814836c080013d03df848022a05c900042273cfc0002174e6800340801f7b02eb0080060821cbb00048c800c13d27400300800cbb00282c80060800029080022d0939f1006eaa04bc0196080540d002d7881520800ed100ec14808403361c002208001c1008dd8803802eec8001204b79c005e1d14f8004808025d900187880240800949057b70801808029d50202e0808008062d501322080dc080201100964880920812275001bf48150,
  0x8369b3000064803a080013301461080062bfa1c006c02c46c00200836a2500064c800608b03f50000a080160808f3f0065ac8048080ce9900699c80083a432400280a2b3c100000c800208001016abc80805808000bf8284b0804402aa58007008314bf00046882cc08002831001f080161049c4004a0802cef062030803c08003cb07efc8802e086b59d00003c8012062e38008c080729b004d00802802d8d001322327f40092080a7e30002f8805408010bb00148082d408024f7003d38819a9db3640016080bf870026e8804a080060d004c3c801e12dad8001c07d0d00032da1184001e0ddbf0002e194214004a08003b900eea0802a08085b700110c8004084b14900011480026bbe80001c08018fd012468801a096844036406e54400e6080009502de80801c2199180044b81240003488a748003e080892d002c8c804608b70cd00003080aabc5eec010c,
  0x80bfe1000f20802a06b8dc00f001ed0c0018080468d00340c801e789d40000a080063d00f86480140813edd0003bc80249b4e5c0022080427d000a0880140824629000950804008002cf005e50807808000ad08001a3017221000608409270001148078803bec005a082b57d0000908042080004f080010118bdfd00c8247084001230a89800040800527012f308014429a180028080120d13543880021307ec0046081198012002086800d40800fd9001f00806002e7c002200800283006600824ed0bb440046217f38005a08021b50037bc821808003730a666c808208003cb02481080c64fb3e400a40813e0d000934800c080111509d08480041891d4005a08cbc8004a080504500712c802a09135810000208006080002b080041b1b1b75005205e17000980801aa70b4880804c080329f018a38806e08008db0052e4828208017330025d882140801505051de0806e4d9b7c004604e018001a,
  0x3c87c0086080115f005bd8801c278a30002c08008bd014158811e0800ae50ad7b481580804bbf00055c80060800d5540664080120c95bc002a0d4b4800300803b8901ac68802e083111b00008481160800acf1b1a6080480801159002d7081a40c06f80220040ba802c6080112d0588148046080077302307080180800647002880802a0987cc009608000e90a2f0080140800b2d003878809c080036d111b6080340256680026081b74b0001f48034080069d0029dc800c080049d0eee54801a0800fe91c8a1880047efe70001808000df0ea000802008001a50332c0801e08022db00887c803403ba8400200c4e9d9000004801c08e4ac00380802b55001f4c804808266a7000424801c08013070b70b4805c0801aab003b9c800a0286e0009e0805aa301f2dc802803209400869ba418018c080041900671084d20804ac3001224803008044ad008a0c81524c49180066081c2c0034080c12b002154801a,
  0xcb8380038080059f0674488010081c73500034880f2904bf4005201ffb0003c080062300f7c8832a099011b000024822e080050b003a38822e08000430c042c808c08d89c00300800f072558e4802e449988010208016db0d611c80620bbc100012662794007c4b3c5400380cda2400242aa1a4003c2e8a0c001809c19c007805ec64000a08009ad006870800e080046303aea4801e08009770cbe28804208069c500055c80281964f4004a0a3c3570000108042084759900005c804812203c0030bda0940004080021d0800503008c4d001e08182c500040880f00804d510008888224ac639000ee08009d9003d448048080040f03d82481ec1075bc00de0800301102c90833c08019b504ec48803011dd9800023c329c004808007f7009a9480100806be10008ac802a0264900030028230001403ca780004c21fc000081000011b40790802e,
  0x8007e11ae3788054bf4710004cc9649800603700c8003c08000f1019c80807808001250800199174d51001202dc3c002c089fa8b000074800a08001f38f0d0080021b1ccc003a0803ee10017888024080016108001b70564c10018080009d46ffb0801208000ef080025107af1d405a08001510415c8800c080349d000de0803e05eb4c001008043ed00549c8134080064d0845a48004080038bb3cd8480d40a502c004c01d4fc00b6080191b12a268804637820401200801afb02dec485ae0800a13002a40815c0800dd525b29880060cf9140006083ca79000670807602145c0048024e1c00120800c73001890801e0800e71161db4804403ffac008201baf8007208052c700ab3c804a08003d1003eb080420800b6f0570ec80421b6b38004e55b0440016080003d04344080120802fdb03ed6c800e08014330f69808006080148d000d24802e08000c5854478803808034d30154288030029908004608038dd0006fc805a,
  0x2983c800200ca3e800a851def8001270a6fc006c140b6c00660804c79012d908012d65494002e07d4300018080076101b780801e0953ee900002480c20800755012640811e1427dc002a08001670591f08044080052f36d3a88004081034f000120802a030d8c002c02adcc004654487801aa080df3d0002c485be50abe800ec0802a4f01bbc0805a319fac00161dcbe0003809d22f100001080062f19dc003c98e6c400880800dd50239c480200256b40096081b00b0000d0801e0ad82400100801537019b6c80247262dc0068080319f01458480460832281000090801401f508001e02c00c002206217800241bd98000561a5f3c0004080177b002f7c80425d0dc8002c08005d500b0f0814a04b854026e080026900e880808c08001b1084d7880de082f3d5000a6c8288080c3bf008e1c82460802bcd0027d0800c,
  0x800829002278800a3c2d2400060800a5722e28880201c3ce80082080045d02e7348084073e54002a080075520239880240802eeb00aaa080a80813b0b002b508014a6c4180084080006d080042705c8a100765111dc00421000017080004f6d9171009203541c00360800db71c21a0805e08063eb016d348068080157f00221c812c0801327008e7c82680238bc009c08010f302a0fc8224080107b0018948150086b22d000074809608765f500002080240812f970005f8813c08008a50041a0800c080058f2448d8800c07d5b00068041f6000409c31e0011a080e7dd000504807416ac74000c082cba30006ac80120801613000c58802a2a700400240309d4002208003770218e88174080569b0132c08054080c51d002b6880061583ac00c607200000440801d39001f18805e080048b06e1b480e00268fc03cc08000e90462448142080021d006d2080060800a9701fdf4808c0861d29000034802e070560006c,
  0x80002b318100804c060f78009c7324b000ae083ef6f00015c8032572590003c4a5228000408000bf03bcd0803008374690004b0807a1cec340058080a22f00218480120811e150003d88014080062f132260805e080014b0a35b480c6080011b02659881260ba5ac02e48c78e401fe541ec800a00801c8b015438806c6b4b10006032be300050080010f12e2d0805409f5f8000c08001eb013f708040080024b1587f0804208025b100588c8062080023bb6ac58802408069710034008034073668006e08007550030d4804817fb0c006608e660002e03c654003e08020770420e880160800e7d001a94809c080096b7768d480f895efe40010084ce6700039c801209dc50006005919000180800335153c00800808ed81700005085ee080366d005abc82160800823005a58802e30d44c008c08bd24d00004c8054080be790016f480520800fa108d7c8807e080005308001f7052d650002,
  0x800133201240804e100be4005a0805c47018510817012253001440546f8003a344f040008080063d0a2394800a080071309b5b080320805903010d0c8048116b2404aa03ae68001c08f7bd70000308002069cc4007208010bb1f976880480802ecd007148800c08240010000e0802808003cb009e10804848f780001202fe8c004e08005150b52c0801e080006b0cfa448090029cf40006080c8ef001e788012082508700078c8084083f2e300012c802a027528002a08002aba45f2c8024103bb40018293bec0072034668015866518802a0020c18003c0801ba7000ec0806408033b9003588801ad3174c00640802fd10035ac8012080e003000108803c02dba0000c19fde800180826b37000498801e094965700000c807e08021850677a080548192580056087e50500006481ba0801fbb00ad28802009e1c8000408057050081908014623d680054,
  0x120a8c0038d911ac0042080017b071f7880100804bb3005c5880540801cc90012308038034a80000a0800fef20bdf4805018be9c00220806037004d888044080015b080029303e901003cce16b800a606657c00660a4970027e0800ceb0bafbc8006103bb8009608039230014cc80ba080011b028348800c0800ce303eb1081f609dea7d00000c80ba66b25002c4d4dd08000e08004bd1f43bc803008005cf003f5c80183321bc0036080008b03265080040800dc7326e3880501b1b680012080045508006cd00599d004019bd440152080c5ef000c40803a089b9a50000b480120800cb93dbe88801a0826c81000ea4803a24cd8000780800071400d10803c01a028003e08002e30ec044800608003f50dc0f0812602d22c01c856a1940328122664005a08046f9001dd080320800aed06211c8016100001d0d12e080660800b23035bd48038127aa400cc49508c002e0800239029a308018,
  0x8012c11ab584801a094948000608003c70f323c803c2687fc003c14e6dc00283a8aa400180805471028e6c808c6a420c0054080017f046edc802208085b7002dd8806c97e2d000f002da5000620801b2500aebc840608070f900a9e0803c07b948006808017230066b8819c08002b3007aa081d00311c001086112d00064081df5f0001f880d4081381d001840800a08ea4c0012087b42d000198806608000471bfcb4804a080135d27581880040805f3b006ba0801e94fefc001a0735d0000a453e340002bd3d28003c0800cbb0353e0804608005ad01089c801e08000590fc8288044082c5fd00011080c4a71918003202101c000408012791b573cc0e0080b56700450483e808004a3537d4484bc08001a303db548014080253d00232c804c01bd8c0030080384b01bd5c801a0b170000540791d800600803e1d037628800a04a304000e47b888005e,
  0x2f13c00020801733001fd08060ca391000220802267022134805a080f01f00082880440399d0018c07f62802e80811ba900080880dc040410004e08113dd004254800e0a0d46d000008800621046c00540806a75000a248010483f3c000808063c100e41c800c154154003cb364ec00822a6840000c080013312901880421b4f440086080e6c5002bb8804c105480008ca7760800a0080018d0167e880b0226d68008274076c01bc87c1740054080dd9b0002ac850008001a508001c902d6c5002804962c000c4b4d04006c080047f0076448024025fec003e080017f0f69a0800410000257563a8806c080ac93002dc0800208004cd01edcc801e3d048000821836b4002ca43cfc000c1ac50c001c0800c31028c74802c08789c002a08b191100005880a027a2a80194081d7910004c080fcb9a578023805b488001e,
  0x6d410007404e3e802805ec6c8015e37d6a4002416365400960732f8000c0e50a000be080bd8b00611480bc01a05400581a4b64000c080f2650001a4800c080004f080032904362d001e421a1000d208007e105c4e4802608b9e2d0000a080a008030a901392080360804429000d748056a8d92800640803c970369c082940627780008080044903524880060b50e4004c1000047d939ec808a0373b0002c081affb000748813624a56c00f201b038009c0802221018f10834c7a0718001444509000046244f80020be9cb800940800043080006112144100320802d6502e3f480544473a4008a0800095028820806408016d3178ab8801e03017400660805b0000627297c00323e47a00010080050901f5c080ec085ff63000028808e087cf0d000024806e0801549001c1082fe082eee500005480065291e80062101af40028,
  0x69e4c000208006fd130f00801001ae20002a08061550273e4802a08000a3080013d175039002a3f1aac0026080215b002128801e0840417000214803008005515ee82c809002d16400640af9a400441139d4003a16825800080800b8d2746a8803c4ad470001e06404c006a0800ac100318081320800e5904f95c807a08006df00bfd8849e02f474028808057230046e48102080016708005d500a8e900940812dcf0001b0802a08004c1065acc806c05778c000c080281b003d2c80501d1c4400040855bcb00020480380430e4000a2817c00030080d2c700012080200805d65002120802290da4c00080381c4004e51ef5000b217205c00200800e21030a84805aa4337800161ccefc006e4bc050010c0801c190d5f48800c06b16000080b50900070054cf0004e02754c002a0410400050080065b0216a0802ac17b3c005e,
  0x12d8c0003808001eb298f9080480d0ac000d008003a908d960800287eb3c0016867930003c03bec8003c1a0700002447f718000608002ab0e796c8038082421d000104800c0810d930002fc801633d158003808002519503a8801e3a9a440012081dc5f0003688096728e8401fe7bc40000720666440120086041300008c80c6166e7000888382c0003c08005290062588060080001f08000430e29c90062062b0c0022080012508002a501440100320805245000fa4803008012b5000f8c8016336db0006c06f1f8001e080021d035e44802a0808b210009a8801e08001f701f1c48002091cd8001c0899f5500009080265341fc00280801db3000b04801e080003b109de8806e08016bd0cd8d481420851e8009e08007f73e22f485080800a1f0317c4819a0800581008c988052594f0c000c09ba2400c008128d500018c802c08051d300b1348016028ed8005a,
  0x80c811005094808a0ab54001024675d4002a08eb480014080078b03d040802a08003d10a849c80ba080008b08000a7021ff9004c08023830cc2a0819a0805989003874807c080052900f51c81100823bcf000c1c81c62b5c4802cc044c50018408018d700c7c8801e08000ad0c56648036103d40005c08013d5086738801e1952cc006a0758280014050d70001c8e85e8003e08002cf005ce480d6080387d000cf0801a1bd424001867c3dc00400ba8ac0038077314004024e8bc00840c222c00020800e350368908006080015b0f13e4805208045d9009f60803e1872a4013808010c101d5e483d20804531000470801c08002a106fb5881c208002e703e18480a85d99b400840805dc1001284802a90eec8000608009ad2734ec8072b4f5e800ce1f9e44004008178070000e480242bfdc4002c0800647653b7c8034080026b10955480560c63b80034,
  0x8040b700036c801a0803f0b006f58803c0801021001cf08010080077903c2d08026025e740024080edf700037c8076080074f011af0800c367b48001e08003ad012c6c801a080141b020e18809a080065b00786c801208011ef18717080380e7100000a08014d5001e8480e0080b4430015c4812a08003f10800815003f490350193e28004c08005030055e0802c08005bf0028588006080d01f0008e4801c10ccd40024a67a6c003205bdc8000608009858114d4800a01a05800080800cbb003a18801608009eb779634800e1afb6000700800c5b002d00801e08007bb0a7b5c80b6080483d00cb18833a08005938e70ac81263dba98003e16ea9400be082634b00012084a60849add0001c480242377c4003608002ef00d9608006080fa5b0011e48018080a6bb008164805a050770000608003b3003d5480040801f85001efc806c0801aa7001a3480380484b4000441c1b4001e0800641cf3bd080080800b1b00be008016,
  0x42c9c001ed607100006d04b2c001e080335b0007688012080124100294c80f208005575b1ce0800a0801d7b0255b480740283ac00f40fa43400da67a5b800a80800f470374d88576c46c3c007e083e153000130801008001c908001d300a4110018080086900af80804e08034a5023afc8024080020b011ed480543b65ec005a08003d100414080320801867014dbc80460800755084870803e0b6264004201cd900004080017500e148801e06d62c000803227c00420800dd501cfb88066080134501965480120800dbd0e0ac8800602549c00060803aeb0011308004080082907dc28806c02313000020800e2f2fe474804c0800833012ffc80540800b3f00267c809e0256f0001002007000540800e59008b68807e0800679013c5c837457f43c025608001eb0830b88302077bb400660199a80042046a2c0046028ba80018096e99d000018800223816c0004,
  0x80e01d001624801e695518002e080a4ff002544808c080003d08d7ac806408000170aa94c800808003130133ac80220abe88001a029da401ea08d3529000030802c080193107af68806c134f2003a008009436221a08284359f480118080458f00e32880d808004b136ef28804801dbc800022d2dc4005808007731c947c8026309c68000c1dad30003c01e208007c0f31e000540800f6715ae18802a081555700012c802a08002b300b490800c080160901ecd8800601b33c00b61d1080002a08023e30442fc802401c21400360317d800300800dcd00cef880d808025130ee3e881e4080004708005150ac56104c2080080f0ce8ec803229d6c8001c1c87800032076f7c0036028a30001e7af9e4000608bda3700005880040272a000620800a6700a8d480127446c800061b7a8c003cac7884004e19f718016e0686d40028,
  0x56f94003c0800a6703cb6480600800c950414fc80082b043c001223e7e0001c1776a8001e080042502322c800cb3cbbc0014080664d01a2348016080006d02610080bc02de38001c080017b025a10802a020bd400080800cbb005fec80280800985010674802a08000890800119200509001408000df053de080160805e45001d0480020800067080028d052391000a08005db07131c80320801dd70c49b8802808da13500004880420801ead0337d480368eeeb8004e0fa05c004899fbdc041a02ffb805ee01e0540038cf8a2c005a080b0fb0001a88024094aa61000010801c0802dc500118880203446d8000499945000182252a00048080176314895080240801d5301bfa8804a98a0dc0018019e8c000603b55800180818ba1002488805428c0a000826a6f8c000c0801051003bf4800e0808df700062880180800599428cd8800608019990d616c800c0800287179ef48018,
  0x842ff7000094844a080043fa861f0804608000ad0f2cc480e4080228500789c80240199d40042080189b0298b08012,
]

theorem S0 : RSFrame.seg 52065058000000 52065058998422 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014010514110404414004545144504011454515410511414504141541505455114414504500015541555400555550051411551515451555451451555555455551411415555455555555451454555551555555555455555555555555451555551555555555555551555451555555555555455551555515555555555551555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065057991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52065058000000 52065059000000 52065058998422 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014010514110404414004545144504011454515410511414504141541505455114414504500015541555400555550051411551515451555451451555555455551411415555455555555451454555551555555555455555555555555451555551555555555555551555451555555555555455551555515555555555551555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065058 * 1000000 ≤ n → n < 52065059 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065058000000 52065057991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065058 <= b) (hhi : b < 52065059) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065058 52065059 RSData.cov b hb hlo hhi
