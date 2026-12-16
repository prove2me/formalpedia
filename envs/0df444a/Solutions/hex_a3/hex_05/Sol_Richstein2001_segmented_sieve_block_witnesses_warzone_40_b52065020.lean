-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065020
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:11.696832+00:00
-- url     : https://prove2.me/submissions/6d705cda-173d-437b-b400-39d0dde3fce7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065020. Every even n in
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
  0x930a80014162b0000400802c9f000a80818c085506300007881ca080098903403c802218633000d80a8ae0039e0874ed90000c4801c8135f40006080970d0004e0800c08000a308004c1044a4900260f2b940052080329f000ac880e4080b79500033080ba4befac008c2fa604000a9f915000081655e00024080a52b00036880180325a8000a081c4890000e48008080074501f504801e02a7d800120834e41000494802e115b78005604feac002a495668002e42cb7c036c080001f08002230fe3c5040e08001151e76c8804e0802c17005e74804a08011d1003d78803c032b30004c080ca69000168800208178ed0027f48012080028700feb0805e080759700384c801a08000c70a352080960800e570021d4800c3a63cc000a2096e8001e080476f00060c801a03a808001e2e7aa4000a0800a750020b8803e4d4e3c00185228ec004c080d70b004c2c9546,
  0x80006508000c77af1e9005408003557fa98080601057c000962f6264005a0d0660003a3f02f40020652bc4006408002c50ac6d48018082c1530002c480a80a704c007a088b4b3000130818a08003f10a488c805a08006df002ad88182080045d1df8fc80760234a801b80802c0f001c1881fc032910009e031d2c0004080100f004c8c805626f5a00070080001f080071f0960010054064908002c080116314f90080180800b0003a2c00c4003033d17c001a2168c8001c08006bb804f9080b651b98400240b156c00a00803001088374825a080064100f9e8828602867400d40800c9d01983480840327a4002e019d10002c218ff8003028d40800040802c410603908026056104002a080ac27000250801c08000c50a159880bc08012470017c08072080a355003ea4809408922c9000024801e0801583001ae8803808000471e4928805e0802669008fdc8012,
  0x3e2ef00008156e200006080125f00ad14807e1643a8003a044844001208006a1137400805a08008ad523d348014080010f06ad24803604a788003c080efc500184080be2a7e240108be3b3c008c026134002208000e909dd5880fc0803865007aa080381148b0000c080094d00a1a8807e08010510351bc81c60801a35002c70816a100001d41537cc238023484003861f3fc004601bc90003e136064003a441720009205a6c4001e107ec00036043174000c034f6c004008093b5001434809203cfc80012082f0f5000524811803db540002080079d2146c0804e062f24002a166390001c1a2158000ead14c4006c080077305044c805808000df0122ac80f208000bf03601080220c28a400420800d81233d18800c23a5d0001ac9bf3c00040804d6b00054c801a2b66c0000a39855c0002,
  0x80b7cb000ccc816208000c10d3db88056076b9400ba07943801967fad3c0336081e93b00132080303ea3000002080005930304c804c08280ab00006c80380801ebb001e1c801208017f5002b10806608a3e4300001c800a202590004a89eb04005a08000b302a448802808013d5000d08801a08027b900967c81660805dc70249488254080160f043010801012cd50008c08085f9003ff88028080079d003018806801e5f800240800977652e708030080545f0003d080120800935003b9c802808004070b985c802a0802a8b01228880480803d7b00742880c2080f17b0000f4809034ef5c00e408001bb080020b018d1d00360800ed1001280816c080017f08aee8814c03fd9000b208036af03c4448054080001f080015d2c16e50024094644007208013f932c4d8803202494400fa080296900198081a408003fb0881b880aa08004eb75a0cc800c02b7ec00546a85fc0016080024b014a7880140800dff2bdbd080820805c7500300c828e,
  0x1e181c00100398ac0038b88334000608302b3000050801208001b7747e84800c080127901f14480ee2b47a8001e92136c00a40802b4f049d14802404294c000c0f27ec007808006a30187cc80aedac018001e080089f062fec8024080c7f90039bc802a15aab0001c08117310005288032091d9050000148016080c109003a68803c0800577809bb08104c45178012008001850283e880222a48cc012608200290002b884260833c402a0080229d029754801e08018df017550801a10dc74000643fe50002808000ef078c008012080a2bb005ebc80020802719000bc8800a0a28bf900000c800e230a38000a0a701d500000c80140d4c8c00540be5bc000a08396010003f0810208003a133f57c80a4086c89900007c80a6080015d189f48811008005cf052e888060b1c3c8007c080023908064080440803e290007a8800c2b20e0003008000b503cdc0800c07e36800a6,
  0x810073000e9881e4080be0002446bcd8002408045530005108062080357b003134800c080076d0eb54c80a8080042500cc5c8024028a5c0054314a7401c2227e30010e0817ab90002548010080013900e00480360800a49035d78808c080004708000c505885102c4030098000a080518f011bd4801e048378005c08018c1012620804e08001d3080042d02c3e50016080089b00301880204f75d8006a3c0654002a080a04f001a70803e9b7b3c0046056a7800364093ec0056ca9010000a080017501a4cc801e0800347a6cf808006602dcc00660800b5700973880f8080386f041d98804008001d303436880360800d0100b28c8002080088379cb88806488a400006c818da8059a080e2790009fc802a021c600054080038b106d888018080097701f75880446b42c000125a4a0c001e0fb1e0002808004d502d3f08054036408004e08002819e46fc803e86251000d2,
  0x9f3fc8000c08014bd0049708022080f0350001ec80240e85e4003036aa9400020800593013a60803008039fb049cc0801e79efbc00344c2f8400021582a8004817a2d80022080397d04d394802a0579900054027bb8000e08004cd0413248036549ec000880800283007f50801a3330dc00ee08001bb010b60807e080296f001c74808c0802a73000764807c0826e8100006c80c0080358d0032f480d8081a3b900012c8062080391d004ea080e21817c4021820a79c01482ca294014608094b50004d08018080ae49006b20801808016070d6db080164abca40026080058f170a3880c60bc9bc0016081f85f000480814646dbe401aa0801837000b2080100800e5759da808002080259d033cc4802e2a0a200032151b7c001e08007ed001e808052097b6c00a408000bf58b304802e08441f5000168813e08008c3067d4c803c0800db70017c480381b48140036,
  0x80023908002a500753d40c808016e501648c80f6080009d08001b708397900ee08001df083454802c0211640024172ffc001604c1d00032080cae5005b7c805808002f9010ecc8048022a4c001808003a91ac04c80180fb4cc00cc4785fc04b2080e4490006d08018153d6000460801613003a748006080143b004848806801b368005a04e19400ba110410018c039008007012ade8002a08010211b01a4802608001150101c8801c0800e950012c08078080b249003b1080189b5f200012073ee4000c60f5dc00c205d320009c078158001e03617c001c08213f1000594801408003fd0172c480160803bd100372080420800fb337ed4480084386740022444528001218522c018e083bb0d00015880880805a0d002ad8815e2863e4018490fd5c01b60838795000168803208018b30c59a4835e03c8280140080059500d378803c0805b2b00d4b08024,
  0x10dae4002402709c00fc081ab6f001b9c801ab5d2280040080202900aa88801e2ececc00b41076f40012080092514f0a08020080047f0039a0801c080669b000528808c0800bcf03011080e42043b804800806d3f007dc8801c0800151150150800c08001190bcb38802cbee760001c4c14d80020144c88001c0807cf70023d08030868cb0002a0816a59002acc807808024dd004d7c807e02c67000845c3b6801e0080033d006c48804408096a9006b0080160802a9d01a7fc802a080001d080025f0c0d81404408002e302efb880482bef98000a04224c0024081ebcb00009c80fe08013d90134b080100815d1b000150800e04396400d20800017080008393acd1000a0817eaf00144c802608034af0018b08052035f7c00245e8b4c02e8083643d00044481340819b0b0002bc80ca089a57d0000488014080f6eb0001f0800c10f28800180802d1f00774880de0b7a84001879d0e40064,
  0xa9578000c08000c530cf0080300784e0001408003a1075f888004082ba8100027080022989f4009a08058970003a8805008002953ddb18810646035c001408362170000648082080b2ff002b20803e08000a312511480941b077401e0080066522f9d4826016b6a402b249ad3800be08419e9000054806608029d5000870801410000e50526e8800a02c7cc00200800d7902d90480120e3e9000701e0f30002008033eb0024b0800608020ed031e348018080184d0995bc80302a041c0016080207d0302588024104dc000440e46c8006408007f707491080965a88bc00560a74c8009c08016db018e208108089a70003a065544002088ceac0114080130701528482aa08076b5009360802408013870510d88002d4a3dc037811d7b40054080112d01012c801e08001df3af400802844c1300012080042d00be8c8002080060d18750880060811f39002a748010,
  0x80d04f0002f480c808002a10063bc80161837b0002008000490800425064b71001004ac70004208035e7026c7c80620800815018598803c084aed30001108016098c99700000c8030307c5c002608011c5023578802a0800fad00300480c0080254b000e84829804866c021c08013df0b66948078080006b080035508a81d026408011d10053ac801e0227b80152080045d43474c803408001cd00882c80023323780012098044001608008ef001ed880260800aed4d984c803c080018d0512d4801808459290003a480240cb764001c08007c90099b4800c0a7cc400020805e2b0009b8807e080035900aedc806a031008003c24e850000e080058f01de24806607fcd80036d0b724009c11536402700801ba71acb3c826a079d50007e185f3c002a0800b7b03c0a08078183350001c08005b3299cb8804808000530c6c78816a0800761a7ec9480642a19740062080033b0454e8802223d4a40036,
  0x804dfb02a6f0800c88b648002c0874ecf0001008028093a500008d302e0003a103254000808000890263bc802a06353800340804c0702d2a080383064f000060802b8d002e24800a1ca370001e08009f5036fb4801e080162522a1d880260800f0700b1ec8048080387d02d1c480ae08000bf02d4a0802e03812400ce0832cb90002088046081f83b00099c81400801c3d027ac4813e0800059080016f032ea100060807603003e8c8042081c67f00041080b80800943002460805044da0001fc08003730059b88080080544900c7d8837e0800e21147eec804c0801b3b00102c803c0800239a738d480c83b0614002208018f5002e38801408002d7200b00803c04c7f8001c084ab00006080222b006aec803c08000d308001d302c185001a080052700eff88012086a249000194808e623e080044092114500001081243d56d8014615f3ec00180862af500004c813e08005b3237c70800c9aa6f8006a0801d350038f4806c,
  0x8061c90003a4804c08009d9229614808a0556c8046808020b90b79a8813e08004bd009dd48018080ed6b000b1c803e08091db0002c0806c0800d01001258800c08090c1001a50800643fef4001e080276d02799880340807a590007e080302e824001020801933000da480f218102800a81c1dc800340f9ba000020415f40046ca33b00038205820007e1c2ac404b601c4f8001c082085d001080800e080f9fd000484800c099d10d00001c801c08002414c08b4801a080ab5b0002e0804c0803a6d04e108809208dad0700001480c00804a87000b2480240815e990024dc8006058ff000420803979000ab4800a086b081000078800c20a7e0001e1361c4002405eb5400600800d8b0394bc802c080099b02710480400332040006893bf8005a0801ec7012fb480980800049080014b04e64d042408000df03f4bc821008966b500006c82f4b2c7f4002c0762ac000c08000670472ac80b2,
  0xf0f18001208251e90000fc80840803c53003b94802608007ed004ff08012080003d186514801c143fdc000e077d68002ab083fc00181000017112a0c802e0801fb5004728805a08008cb01c6a480140801e6d000b8480420c14080018080edc5002528800408028bd0bfa00822808002a11c22d0820a9acf1400a20800223006bb8800e1897cc000c03bb3c003c02c59c002ac61988000c084af570000408018085065d000070802e1ec84c000e08015f7002b58800a080538300656480fe0229d80042080dbeb00046c809c0801583001c5482e20800fd921c5688148076188000c08006230080a080560806607000a1c800c08001916530ec801c080276b007a6480680800517006574800608182c50006f8800408c88000380aab3000f037eb90014a08f1db300005c80ac021b4c009806fa6c000a080a28b000900805a081df27000534802408001af842acc803e08091c90080488012,
  0x805d17000c44800405e6a4002406b2740036093787f00001880120e6a9c0060080010f05eb9c80b6080112702ab988036083a76500004480280803c4301d85c803009a4c4000c01b6b4001208010bb001140804e080026930744c802a08011f5005610807e0f7e9c000608321190002b8801807d7780056081d387000cdc801c3b358c005c2f45fc0102080655700dbb8814a0800a1f001b2c800659cd28000c0e63c0000401e8880096080040900804c806c0805f110011c480a808030fd000564802a08217b7000090801208010af04536c800c0381b40084054c9c00261764800052a7ceec00560805f65000af0802a0ca414002e0800481416e80800c0805f3500070880180800b5d09d548801a02d88400462000580284080953500043080becbdce400261b9188019608050fb0019ec80900800d8500c05480a823814c024c0801fa500402c8006,
  0x80268f001444807008004a30f468c804e47d6a800780800419005c2880020800529003a348046080154300e9e880261fab24001e080183b292cd08006080031313cbc4804608ef7a10000188026080b08700127480067205c00006080026907e4fc804e0a6a69b00000880480801ff3017798804c080044350b7708044080bc9900036880340800c6103e580801e02d47400180800abd006e4c805608003f5003c28801c081cb250003f0805607dc7400180433ac0028080165501209c8002080f8710005008064080033b0109c8802004b50800a08dc5b800123449dc00d257cc9001a6086fffb00002c81ecadf82400d808090b900c7c480540804783005674800a0800a99001f2080900802755000840822a08021e901ffdc80ca080ac610001c88012081359b0038c4801a649400001008006b993ca20801808008ef03c93080920822f990000f4804e0423500198080fde50015408070799b600020197920007e,
  0x42f6f00032080123100e674803601b520011a08d58c00c402c31c00440801115090e44800c4c17ec00160376f8003822028801081aee28004623c3f401680806a3d0091d4815602b59000360807e7d017634810a082a3010002f08058111ea0015e080050900ab4c8058080335b002f1c8032233390001e38e21c001808199270012dc801808067850004dc8022081acfb00009080de08012b5000dbc803608010f3001c388234080dd7d0037e0803e080280700f8ec800403cedc00380d96e400040800cc72d4cd48032087dabb000080801e0931c9b00001c8060091804008a01e2f00034101028000807d008004608003cb006c9c801a08000a7080015d11ce79001e11fe1c0042075c9800be0320c400601babfc030e0802e2d0010a0819c0800f47003ca881f203e13c001208004ff0a7b20808008003712a3a608090060bc00006,
  0x8001cd007e9c828a2f52b8005a08089950015648018a0930c000a0803623000b708042d96974001201c4e80026080102b007724804e0ea94000360808d91000ddc803a0238200020086ae0001208005cb024554808208002f900f07880a408a7651000070809008028130e393081360ab974b00000c805a08a0ef5000030802009c4f000f001a77000de08000951cc7fc81a433edec002e8b1790002007cab000040802185002808800606a0a400081ee0a4002a0806c5f001fb8807008000890301c880c008001b12fbc6881f808004d51538b88228080130d000e88822e0823d37000a2c80180801a3f12525c8014026f2c0012080002f0634c0800c0800a99002708800c080146b1cacb0802408001d3029608808e5bd6ac0078080006508000971c614d02541d0194002a3c1f4000180800647003af0800a08001d30568bc806c11a474001e08018e500bf58801a080051b07981c8082,
  0x7998c00500ec3740018083688700046c800a080fc7300037880782ac04800ba08019ab00099c805a0800e6b027420801e080060dbdb58c808419f494001415c43c001208004b100b9f0801c05c29800fc080035f007620817c10c868017e08008cb004a3480300806947002814800808000fb013f54804608053b90016b080689c86200010080016700fc00800e04ce5c002e0b4378009808005ab5633f88124080043f0052b080140df10800a20806113000284801c583b24025e087b72b000030807a731284001c086818f000054801a0e59d0004c08281570000788044080060d057b3080aca924c8004a080bdeb004874804c080009508001f3022efd001201c5a802a808018c1019ef88060bc45380064080009504b39080420800a6737404c8008080bacb00073c8052080015d00f168801e080116f040344806808145400640800481007c44802c08002e308006bb005f0d0066084bfc50002808112,
  0x821e45000794801808001fd0bcec480120800925049bf88048054d28005e08114d300453c800e0957d0007606345c002a065970003e07c2640010110a6c00020806a0700dc30803c37d5b8001c503ac00012080321700471c804a080052f29c3d8806c08297a30003708030080015d080023b01e1110124080071f15ac9881086f685800560820d7100008c801e080019104c130834c6ecc28008c5f45e001c60812a3700011481048b1b6c005451d8ac004c4f49f4000c08000a308c154800e9b5688001c0800b9b03e5e0804e48cb64007208020ef005a60803c080010d020388808628c9ac001658e210000204f3c400120809665000488806492748000261b9c4400700805ed9010af4800808004fd03d6ac80ac080293f000b7c805a088492b000078811c0f0d0002ecaf1ef8008c080024b071e90801e0800c7363d9dc80060b323e70000088016,
  0x80f2bf000d80808408002810e96888014080c1bd0018b080400800f07000f308132080033d0223bc807a13a9f800e80800f3130b6b880261d2094001e0805fe7004460800c08055c9000b08802e0800295027e34806204caf80010083e3bf0003a880180457f80372080c8a100056482c40adfdc00fc184944000e080004f0a32e8803c06146000720800115080026b07d8b500ae08003c70288e0800c2abc18002808042cb004248806264c0b4011408000e9080022d07aa8d001e6eb0d000040801087001d588032be2afc001609293310000188054081b22d001dd080141d39d8004c0805f090127b08038094a2000fc424e28001208007ed001d9c8046080576d00dae8805a084f8fb00003c800c0800265022494801208050ed0009d8803c34125000329e5da40124081f94300162c81280802c69002d44813cac4fdc047ad329a800020800607004e8c802e0801069011e38802a1b38ac0014,
  0x80269b00476480080806fe900037c8046080092b0435c0802008001250c9e8080040800e3b1601b881260a2989100000c804208001eb0be5a8807e080062b00c5dc805608001070abe00801608000c508000ef047a3d00963f97c8028a01c5c4029a08005ab014da0802208f7cc000c176c1c002c0802dc702644c803608002ab1afe40802403fa58000a0478d4000c2a248400080221a400040801867001f8c8012098fd000500800d6906a27080400802d4d032f7080420c17dc000e0802e790015708082080005927bbd4801806ad34000e1f6e800498080229f049a30811a626d1c00280800167226884808a080222105ef98800e0800a21005cfc801c30e8140030c92484006008021a107014c801804fc5c002001a39c0016084b1490001c8801201fe3c000c08019db002ab48006100000bd78fe080240801a05008da8803008020e7004278805c01970000043f2088003c,
  0x287b040028467574007808128110025748050119e8401ec0349cc008e386c28000612fb64001e0c4f200006137c94004413d9b400340800e6b04500c800e081f9e50001e88064080177b054540801401ac78002402a23000880f8340001801d070004205c81400320800017080024b1b8ac9016808004bd004cb8837c08002a5080032b0055e100ce082c32f00043c80600800f5b001e34802e0801163044b38802a0b7e4c0092051a30003408000e90225d8803c08016f70059108050098030001e0204a400287da924000808003e500a1bc80160833a7f000528801808037010008888060080260502398880080803cb500d6e880ca0800d2b0d6ca480302d5d9c002408bc79d00009c81207207d4006e081e917000650800c039338005808027a703949880148fa260000c0801ce100350880060807ef100292c802a07f70802500805a290184c88096,
  0x804d0f000398812005429800540801cf906c3d08046099186d00000c80920801127003140803408013ed084af880fc01b660003008008a5017e80811c0800f2504200880220df38c00182dae3c00020802dc50005b08006116c140004371fc400784ee96401280a1dd570000148316080044f335a90832c08001078fb25881de080022300819c802608134ef000ad0803477986800146d3c60003a08176b300039c801408086ef007ba480220af680000c9778080050080011b0800133048449000a3e9184001870fcd40002080001708002330b01810022956bec0012080618b0007c8803e080142f0013fc806014503c000408010c9001e6c80ce08010c1000e38800c08003a10513a0801e06d99c0010082b2a90000848054080051b400ddc806e04f840010e080bd8b00028c80060804393000a18803c1f4fe0051625176400fa080146f004380801e08001f786ffc480260ae296d000008801e,
  0x8003ad0a605c801a08018a70c718080161132bc0018a99fa40012080e593000600805c0bed0800420800859018c7c803613a96800060805d0500481c801608036bb012120803c0802813001698803c041bb0000808008f9132860806408000c70cab48808a90051c00140802c3501756480360801ad714a71081022ff83c00340803c8500048c81f2080051b2e31a0801e0805bf100092485d01bb1b40036023ef8006008036e3005418800c177b40010e0800a7501665c80187fa64c00060405d80020528f88000608127bb003dac800c081e09700008c8012080037700e7208016080179513077c803008113ef0001448002080049d0052d0800c754ef8000a0806c97000594802a08006ad021e10808c08005951db62880100806b890191b880024989ec006a277ec00038080008902039080a802a980003a3f00fc003c386cc4005a0800115080033b00f5a1005c72e4c800a8,
  0x80a309004308801408007c9010a90802a1355e400460802ce9000630818e0837dbd0004c48046080013d08001f31062d900da0be16c700000480460c1de80068148b2800cab4516c010208056ff0004208042081451300018c804a0800a6f003028800c46fd500018080006b28a080800403b988000608002dd058794803807611400967675d004ea0800de701bbf483080806c830002d48078363cd40010080077903b8ec802c080055d0800617006a950006080133701cac8805e081e353000084801803aca40044080283d00166c800408175f900014480089b7b44000c08107630054dc80781ddafc0024320a640016019b300024047bc80006083b1400380800f4701606c801c080019118ee8c801a0802ff50007c0801e08008e10194b4802e084eb8004e0801e25001f14802401b3cc0074058cb402920806d99001fc8848e0220fc01e008037490193f48040080ca930028ec8054,
  0x370a28002ab19b04004808001e70c7d6480080701a4001c01faf400447af5ac005a0e3e60002408214b500027880540aea90002e16cb84003826398c025c08003df065244827608045f500084081e80808a5b000290801c034968006608514e700006c805a8ffbc8002a08049e7001254802c1f6304005a08036af07d948800c0803e2f0035c0803a0810f0d001d7c800c18000058049cc800801b8a4000408004b1006cb4803208000fb08ddb8804e08003b955ffb4806408003fb09a68c81b802469400b80f74dc00d8048abc005c2853940012080811d00ad98801635619c001e08036d100150080ce08085cd004d2480eac207100142504d740042080259f050e38814c05731000461bc3cc00140802da90008ec80c0080d1170005cc810808000f104c90c80f408205c30009cc8002080044300a4c0807e08003a1004664802208117130019808024,
  0x1edb7000944c12680168080014b08001b10133c9011a404244000808077b300f79c80663705f8001815adf8008e33d95c034adc2fb8001e0800c2550312c801e086ed00030080037700b1d0800abd1dac004a0f83c8006a0805071017994804e0800ce536946880ec234ac00046080004f0aae14800860d5d4003008050d5000bcc8064a2833400b40807439001194802608000fb0226e8800a097bad100000c804208c8d67000030800e080166d000b84800626dbd800720800aed0768dc80160801b650009d88050895e68005803e38800d20800595003c0c8038095e7eb00001c82520800ec302455081d808002e75dc3c082d270949c00c60800107055550800c2780180016080020b5a04d4801a080009508006f702172900520838aad000054805a080017f080040f009cc100625ae2f40004080010f01bb1c80063a3d88000c025290002a18a044005aa082b80060,
  0x5197802e808007eb032928806c080028d01a430800802f8a000c060f1a0004211a6940018021f2c0034098b95f00002483ce08008f505e88880d26e68fc0006086098001817535800460efbbc010a2bb4a8002805be480012068db4004201bab00006d97db40044080017b028c34804808047e100dd6c806015a57c004623c940006e08005bf06870480700c1b6c00561cc4a8022611b28400362bc8600060080010d00e9a0800c0800761087ca880660811ba5001c2c802023d2e400360f1af0006a080011b08002a50139ed0378024f6c01dc55853c000c0b041400180336dc004608010210b9e80801e056f94009607c9c800aa023e04001010001df190014808c0800c8900166c800c02c134001008000c5080020b05718d00920803c35000bf0811446098800a203373c002a,
  0x80003b41f0788036080357d004234804e26b300004c48ee6800900803335017058803c08001a3034fb0806c0805f63022e48802605d364001809fe74001e0840400118080305901515080a86534c00014080493d003868804e080019900a18c802e35076006c2026c9c0010080003b042234805408000ef02784c8006a2433800304651c8005408003ad2625c080300800b4701572080300805e85013c80802a727824001e08023f3063330807207476c0014080588d0003dc8036080828500b49880523375840018080778100126c80143547dc002808001bb00942c800e0814dcb003190804048c2d000924949840034080035b00c24c802a32b050000818c9a000040b14c8003c08081890007e08018080760f00021080241a626800780800a6f1830488044ce72b0000a0801e2f0026948008080008b08004250585ad002808051a3001464804a0b13880088,
  0x28a2b0003c0800ae702194880ea08027770052a481be01d3c8009402cfa0001a0843e83000044801e0800301044690800418a2780042135e640002074360006401e9d800625821e4001e02817800ca0dc97401a60800101bf183880482584a8001e0812dbb00109c804608075b9000420802c0805815022c8880160801ac900d5fc817a0812d2d0001c8800208022730713cc80d2082398f0008c080840aa6c8003008008db00da488028080f475000258801e080af7f00210c80bc3ade1c000a08017c904fbc080b4040ab8009c080003d08001cf0710a102600872467000020804e1fbbd400542e5094001008007e1a3893c8036080422f0114f0809c093be8004e08170350001bc802a080a5e30026e88030081b4a50012a88056080061f1d0e6482980801b31001bb4805403a56c005602ea0801960800e35378834800e0a4ef0004608000a702499c802c16cf6c0012,
  0x9ab48002c080e0d50046908010022f500012310af40006a9cb000038082557f000170801c080114701153880081143380064080008b038b80806257e684000608014a1001b70800a57dca400385445ac003a08094b5001e18800206287c00be07294800c202043401141b955400b4121c04000a226d700048028f80000c080004907aec88146083670f00006483cc0854f6b000164801210000653d8a6080b40800cb90747e8804008020c5003c188096080227f0011dc806e0801a03003410802222babc002a36b2f80018080064d019bd8802c1243300018080045584e4e08034081c98d0001c8800608013df007a948018080044f1e15e4802c080477102bb04808e0800c1102ee78800c1cee70006c08000fb03df6880540801ab9116a3080260807af5000584804c080112700b6f4813a0b8e68021aab68dc0030080028d0455ac803608036110187c88084,
  0x800b1b002fd0803c0649380020796258007e080146b08b48c8024031d0c006c180adc007e6de5000096081084300010c816008001e70087b48012021a5000020826cdd0001cc801e1290d0003c20fb48000a0801e1300b9dc823c0654bc04fc30207c003e01f978003c0800dc9001cc0803c080b5d5005c088004082ef970000c0802c0809f6d000458800405f9a00008048e900046080139f07d51480300800e8f00228c802c080179b00178c801e11557000160807f4b00414c80360803afd066e588014572050005e080015b0190a480800800d0f00134c800408811ed00008480182214b4002a081a4b3000f78803216a0bc00300800607037c0c8040024a8c00561856f80040b003280026146aa4001e08036cd07ab7080184b63e0007e27185c00f453ec4400065f0190044c0800e4b001a6882fa0803f3b011aac817e,
  0x87d1f10000cc80ec0821f5300010480041b9c6c008608000b362ddd080e2080024b6054cc81f8080186700093c812e080010f041000801e08000df080010d0f48bd01c0098214002408001f703a4c4800808013d90020ec800603bc20004696f5f400320801d21061190828603e0340008373abc000a3eafc0002001b680003c04967800360800883016f04816008001b73d6d64821201a88802ac080089b05f260801208004ff0c91b480100aaa24001a33ef68000408004cd036ea080187b49b0002a080810500039c8056083886d000050811a0802e7900068c8048ba75a4002e8d58b00012080a4d500024c802c8cb78c00823aba50005a08001af08002570093b5000c3406bc000e0800c2f01251880b808084ef00388882a80801ee301a85882c8080018d016ab880720c0e340090080a18d00bfdc80122db4f00054082d5330000a8803c0800a571f5c3080140ccbf8004c,
  0x1a5a401102d8aec00c0080864d0001e48220072e7c00ba027eb8002c073760002a087c1c00820371b8000e080199700384480640800ed15e5384807e0f7e18001e080028d00675c8020079d54003008013ff029c848018055bbc000a0803a8700310880389f3148003c28cc60012a08509db0000e4802062311c0018080c69100034c80c4080031d08af848032080076106fef080a0080022d08004d500de3100860b035400780802f57006cc4805a08a10e9000080811e08078e500021c813408c1bcb000034801e0800d8b04c8a0803612772c01f2080023300e8d0821c01d4e80162081bfd100199c8094080909b001764800608051f7000420803c082f08002a529cd4002001c024000608256b7000088803c1481f000460806d4f007e9c80600807dcb0004148018082c79700063c800c08000d303a3a4802a06c078008a080792b000bf480140467bc00b8,
  0x80541902f460801408001c100f8c8800a8e9d7c009e0340b800463dc824038029daac001e05ede000cc080007f4241a8800a873ce400ba05e2c00042087f9c00720801f99000a08802c0800da31ff00080c408043eb00d158808c080094d01a32080ae08e825f00003483360804f19004c7880280800d3d0054a880260801b6b005494800a08016150047e880080803ebf000c08803c080253d00212080160801d5300237c8014050bdc001c0800e71003f0c804e0801ae30013c8801e09b82c001a081593b0003c880100902b8008408000fb010aa0804208016e109279c848808028030007fc816c0805bc008003320c009601c0e8000c27ebd0000a0800f0b0b0514800601cb30003208171770010dc8016080121d0af8c0801859edd001620800b9322fb84800e08054fd031070800a5dec64009608001610f29d0805c04bf9800fa02082c0036080d3fd0013688066,
  0x5d1ec0018d3c6d400d2080008935be78804e03bd5400260800cbb184cf0803c22fe9800120500740028080102b08b8248006253cc8008c08009c70065208022080089f003864800e08a224d00004080be058704005c924fd4001e08006a30021b0811e080ab4d0026ac805a05e920039208002d70592fc821037037c00c608029bf05e330803a09fcf5100000c80860801ca51a5cf081aa0806d3f00073c80040808699000fcc804e0800b230a1ce88012080276d000c3c8002080349d011ad0805e585eac003610dc2800ce0fb264001cb3a3cc004e054df80002080013926bbbc800c2760940064020484006e080007f0800095117d49004c0809a7500078080540800ae52537e8806c0800ae7bab70082001d810001321c52b4008e080002b227e8080122820e4000808002e7010dfc811ed93470001a0800925007e2c80460822591000870801208004270db6248006,
  0x805815001be4800cc81f6c001208005d11dd8a080d20800257077664801208001fd080022d090dc9000c0802881017ac0800e087bc9500002c800a08001d3026a30801433126800be0800029080006db2ee95004408026350009a4800c044b0c0096080061f17c260808a1693e4007e03b11000484e638000364799cc00720800e0979ca50802a08000678239e4803c08843c00307319cc00360800d8701b3f8803a3f30cc00b4080069d00ac448014081180d00292c804e0845c47000188801808003f10f0b08803c0800949018e90801c0800115018d0880440427f0002a080043f003994803662105000c63d5494001c043bfc00082dd05400283dec84009c04a79c012c755d9c0008023b2404fe01c4300034080a91b007bd8810208334ed00038480300e3afc00b6c5dfc8000a080205f005064802a0801f0d000e7080b6080110500104c801007c8e4003c,
  0x8002f9009d68805608049e700dd5c802e087e9430000c08018afc41000500806c290030508090080067f047f5080127c207c000a01aa18003c8d99600008080a97f0029f08028172d40002a1d04fc00185309c400302c126400d4877d2c00b2195990020008175850000b0805a482ec40010080048104ceb480720800565004b488060085412b00016880140590b005ee0226fc000a23c340000608012b936560480240800c950017ac802c1c47a400040d605c00060800f6b07ef008006053bec005408099af00020480269de8000016080037109ecc480260800761326368800c11dfd00006057184000a08000e9097950807aa3189c0198095434002a1c6778004c080008b06ad40800681b4fc001a080006703160080820801433025a1c801815806400120800bb900130882b241fd6c03908cd57c0024,
  0x8023ef001bd88012045a74003208023e30291d080229533ac001208004692add2881644c9c60030c384ab8004208007c910ad1c810213fc0001aa07e0740042023a6800280805989000b58804208001c1118dac800e106598001c080010f08001cd129f01006c08003136bdac88054080019901c68080186b5830015008001cf010a108014040c28008a214a0c0010094903500000c800604627800500d5218001e0ac13c000408000a30581ac802a0b793000120800be9578a0c801401e8a400040522b4000c5f8bfc001e08057d1025a888030080002908000610a9c09400207aeac003c93f70c00f40800b5101040480060807ba900226880128fb2b400660800427004608817093ccf8000c03bb30004c0800d21001158817c08a3c810000a08084684a880282080f115001e74801e029438004024dc0800a2080011b0101948066,
  0x80014b0136f8809602657401f2723738022e02814c02160800827001f80801a02c26c000608077c5000a40809c0800aa916073880366b8acc0076080d081001710804e019974000204a810002a0a898c004e468b20002e0800151026514800624cac8002c080036d033ce0804008000a301ba20805003de4000700860b4b0000608060750c60009e08398390000ac803627755800521a217c002c080123726f4ac80424f563800900597f80106080023b0100a481e89b240c025e067940016e290edc01c0080049d003b348056080110b0072f8801008001c900a578800c080028301ff80802a2fb1f4002c080179500253c80406fff3c003010000ad147954800e080f5210017c880902ac2d800540800347116bd080240801433042b9880180859e15000038804608005d501d97c801208022850e0088802c683870000a081266700033c8012,
  0x1f8854003c202aa4003c08024b5000f44801ea4c5e80004080166f05cb80800205620c00460800905006090800808083330003a0808e03672c006208020ef00070080221a3544003e0babc00006080062b005c44801c7b5cf400ea1ac7d804b85eaa8802be2a188c002a097d48002e08082b100d9bc8018799fa40014c50ee40006080031d0106a880cc0801127002ff0801e0811eed00147480282f336400241548fc006609093000320788740016bab220005635fc1400281aa1bc00020387e00010080067f188f408048081e94d0000f0800e130b7c00280802e790006fc801e0800a9f4047a8801ec42ccc000e08000b30b231080400803f67000bd08012081fbe50000b4802a080903b0001c88024081b41500189080d208018550016ec80200b52d4003a949c6800180cb7a8004808009a900cca88120,
  0x8cf50007004e030003008155f50000f0803004a190002c3db8f800ee65a5f402d80719ec00280812c770022a4800e01e260003a080031d059b8c80680818a870000948096080476f0017b080f60800a57002cec802a05c950001015c870002a080055d00c864800e173da00010100004f11058080180800aa9021db0802c080177b002ed880724b1d8c00b209a470001207dc64005a080065bce55a882a8039688000a0804787029d848024080139f070704805a0832a890004c880300807f43004ff880023f313c000608000ef080028103a5e900a80a89c250000088040379db8039633bf9400840ee7f40032033020001208003350169cc808a080059f00eff8804618ef04008c08003e508003fd005d4d030412e9f4008a3f217800c008022db082fc880320800bfb066c4c807221982000540851d0900014880360801c5500163c800a080214f0c7b488002,
  0x80006b2d4380800c664a28002408382f90000608002258b54002a0800a810f01e8802a6aabfc001e0801db7002a2881de080115922122c80e6175cd0002e0c50f4000204add0004e0623740004082d2c3000444819a080282101c078808e0804bd90008f4801a080b30900836881ae05015400a80801c4b0012b4823408003e504263c80a208000f1025770800808049df002ec0809608759290000f48028085437d000054800c08008e901956c80120818d4500031880200daa8800126178ac004e098035b00002880c678c3ec01ce080306700136080e4035a6800780800283137ae8804608017a5001b248002080645d0002a8801c081ac15001620805a0a197c001e08010c1029c10803eaf490c005e0264d8001a09577c015601d2e800a08e5408003001993800a20b1a2c000c0802c0f050a2480625eef88006a080333504ca64801e0b0c58005c,
  0x80608500063c805a0830b1700042080424de6d400601613f4002a349c38004208002f500e42480182bf4ac000601b7c8002c0282b000a8080010f14ef6080de08025ab00a86482dc4d58f4030608047350333208022080341900acd4801e08000ef080015b05a66100060809a250070ec804208011c5015870807e08007b5277a7c80022b6cf0001604fb0c0006081b8330008e880480801f9d0826f88020433798003a2dc00c001202ba70004e2c4024002a08000f10800823010e01003c08000890800565022a89001408000175aafa0805808034af0140d0801808004fd0b7d80802008004490f56c080b80801aff001350803e11510c001c116274001808000431aff4c815e08008530026f080060804c79007c648100080115f0899c48072081d2fd0000c080560dd30c008a080035f00b78080700800119171360814a46b8ac003868eb4c0076080152b0b82f0803c08013f9000eb88222d49c1c00ba,
  0x809f6d00653480380c593a100000480220820e4b000a38800208001df00ac0c803c63cb24001c123f0c00f8080cd31005e9c84240800683046b54804e0805747000420822aa386a4008414a2d4004621e358006820a3e800dc1fe6300096bb9494002a0802795005730801e201e1c003e0802b8d0052d8800611b1cc002a043aa8000a0802b6f061044808a174b10006808017f3012760803c08024c50d8e988120ce4de8003410e6c00020044b0004020211c4031e083ac630000408072050504001619d850003650e974000601abc8007208011471e70ec80182df264008c761e64001c3bca54004a08004c700f040801c08000bf051b2880a808007cf012048803c080262905f64080200de40000968474740042080008b7a987080460b56a400140800359004e6480100800ae700303c801817cbec003c,
  0x80751f00a1e88078053f58001426e15001ba08001af032244813e08023d50254a0807e125b5c00080bf17c000a080396b0024c0801a08007cd01891c80ba080357b003fc884de44ca3c00f2082451b00036880b408e2823000010803008000254385f0c0040801a7b0011b8801208019990077f4801e08516dd000138802a0801093001b2480680dbf1c001e325268000a04dcac00560800e4b197b78809c08000c1506630808a1901fc0064080034700a314805a0abde000140be8380142200000574af9c815209307005280800a13013b4080101631a0001205556c0012080072707d4d8809e0b41e4004614c130001e3803ac0020080d82f00733c805441b87c004208448af0000c880400800871106218803c08289000242f25d8003655e48c010408009f5004154801c0a497c001a12a568002a0822df90000dc807008002a50800335005cf5003c,
  0x5f33d0011a01d694012608001371164f082c00803a4b00079080941d7e280014080348b00140080360804c73006ed4805a08024a1000fe0806c080b3270001e8813808050ed025f18811209d68c009808025b1014884806408001eb17b9d4802608006110272f080040868ce30000d88026101f44006c080058106dfdc80400809221008cf4804458e10c000a7d12e80012cdef0c00180808957000e0480020800443014cf0809a08009f5002664802a0801a0508a048811a080013d09b61c805601ba28018a080019108003b3013a6503fe03da98027408002d70221d0801a03914c001877c2e400a83ed4c4000c10cb040046479c2800120800e8f5a12fc8036085e471000048800e179324005208008ef238cc8800203fc2c00de080042d05a9e88004080e983000fc0804a43efc40016026a0000720690fc00140801ae300211c80047745c400081c2a64003a,
  0x29b95800280c64c8005c080008308002d7045d31006c13a81800ba64d3ec01e0095e9400580801ef705eaf4801a0d3a200060080010f056020801808011fb001f708004080143b005178804808add83000018801e082672b0000fc8074081e5b300035c840008101ed00066c8006080030502fd78808a080025904adcc802c0c9a9c002e7199a000720826ef100042c806c24b724003e080137b061b08801c127050003c08057d3025b4880d40800af1005cf080e4080010d0907b880b80800b6f00172880924c8a9c0016cc3f78001406f1a000a2082fe0f0000948018080048b037094802a08000e904b89881185594e800b60f384401ae5675a000c80802ea50005b080b20409d40020080a897001ef48006040fa000e8838830000c08001afaea8d8800c2d1920002626f254002e08e1b2f0000188014064a30011a08000d301a57c801e0800a7f017f2080e8,
  0x802203000ac8801408071050007d080400802d650412b0801a080206500080c800c0803623042634800c04adc40064080059503f3248024022ca400188bbc0c00300e8e9c00120809fdf000d98802a080062b02936480420800e570386108048052da000141582b8003408000590cd830802a08157a5000a44807e0800083043800801e0800ef9002cc483ec09371c00e20800ab500b298807296feac0038205bd400ca0800d790e25c0803e080794b00050c81ae0296e8003805b2e800480800515a3e8d88096141b24000606cb50008208002652c03dc80b437686c00140800a6f03c8a48022050e08002a080018501ce9c801ac516b0002a85ef34004c16755c00e6080e2ab0008a8811e3e487c008608093e50006d0804008001b10231f080bc4b5de8028c08002a508002e30252c10030080082100456080300e34000036086ff23000024800c02c27401b2,
  0x1bd5c8002808028df000e88802a14376c0002080025f08a9b0804608003b317c664804a080aa4700877080545ab1b8000cd1b57001300bdf90003e080068300b39c805e031968001e3b6b5c0026081ec4f0003b0802e0815cad0001bc80b6082d97700066880cc74db300376080044f00f12c8408080b1400240be9140006080bef9000180802608001250166e48028080055d989c4c800808006a14bdb4c807203ac300012030bcc000a10f3c8008408ca879000030803004ebd00032456694001202d488002202fb7400380804fa50116d4805e02b578001e08002697c1cac801408091c9000184803608031610186688018080085d003ec8805a0805a77006e2c80249521740036db6d30012008fa7000900802fc3000590821611ddc4001658ecd8007838f298007a0800f0722219c812cb681bc021c0806f4d0022dc8256,
  0x1991e40042080017b0832e8808a02a3bc000c080005908000d31b36f500040801f9d00174c80a4d8f0ac001e2505e000402df66000bc29619801ea597e64002c0800e270020b486ccbb793c0028080d6af000da4801801dd3c00320801ad7000b0080040804dfb0073f88030080001f09b4d88008b61ab800420800823003b5c8042080588d000280800408018c105c0e88008b383a80034081b1ff000300803c0803991014f5880140800c2f007d608024080021d740b58806c0209c000340800d1f103218801808035dd007308803c08006f1a5cc3080180814e5d000c00800c1977d8002c064c70001e08013af0020d48036083a08b000218809a1fc4c4008014e9fc009a08011c3014e808044080011500d73882880a917801ae0828115000e4c817008038c50009a480a68ec620027e1f003c001e081110b0002688028259188001e08007ed39b87480060806859000b10805c,
  0xab7e700054032a68002e121a94005a2a02b8000e19b674045a080286700fe58804e065d24005008001cf080031d00f26d001809d2040004363bc400540806ca900162c80120820063000348834a6053d4002a09e620007806e6500022081d3950005ac80420800035080008b9e7859012008041ef01e4088014082daa9000580801e0800eef00533c8006304dd8000a0805afd001ac48002ceca20004603bd6c0044080152b0310e4800c08014b100ae74802a2aa1e0002808002833c00908024080023914ae288276080510701dbec85641ba20c002c0594ec006c0800dab07671480120800de7092500801608011590065f480300802aeb00054c807a02eb8000a82a93d0004c080285d008118802c0e38400066072f4c000a08001cf08002bd009ba1003e082860f00030480060800f4d0b8d1880220803277001b548008b751c4000a080170f145410804408042d30201c88006,
  0x800d7900145082261582a4000298cc80006c0800f070bf7988028174cd800367b212400060800355766920804e0d4d240038080729b000454809a084af2f00012080747ce2f800040570f00038d6d3c0001c1658b800b6080bb5b000344801c087cf990000248030080022d013c2c803e0800a617518588168080cd3f008f78831803daa8002863fac8000e080064702a79480220843565000048804802f71800540802a65043e60802a4df904001e26a1b000200800a9f004b7080420804ee90100b48010080037767620c8032081afcf000248800a080065bb36b74806c080dc6f00075c80600801c7304e86480c80bbb64006a221e6800440801039012fb083580c7680001e08c9c230000548050819c44000402a984007e0a43a0000264e4fc004e08002f5004c0080220806e3300aa34802008008051eeb548022093f7800060930e1f00000c806e,
  0x8244bb000af880921f0634003c0802287000cd4800608003fb012e30800c03ede8002e0801a890ddab480503fa8ac003c081eb5d00112c80467f0488002c08003370872c0801c19f938002a080045537253480740801d8703c5848036d4572000ca237bc40162129bb800660805395000bf4802cabbac4005a035f5000766685440092064720004c080d70b000468801a0801d5d0f02e481266e4ce80274020d60002008006492aea20801cb5426800381a459800d20c732401f6080000b61b4f8803008024f500cf7880500800f25144e388046080010108001b704d3f500ba0800e09003468801ac59f54008408726bb0000a4804e08083b90005f080fc3a5058008a082171b00026c80780817a1d0014b4804001d7b40026080c1ff007118801c656fd0002a080098f005c34801a0807ef1000518802808000f15d1068809c08000a7080039704d4c100240807d630025088014,
  0x85f1f0000608004ff213c34804e0800d1f020d3880900800ed1044348802808008ef081d98801a1122ec001e0b1cc0d00000880160f5e7400482c8efc0008084dc8900035c801808c6e9b000074801808011450f95548048080be8d0078dc80180800a7f0211fc8018082db890000d481120827b590004988146023ac400ca0b3cb8007a0801d2108cdbc803408029ed0018cc809c08154fd001464864408020a1009af48060d979fc001808001b70274dc808a08001eb0172e8801008172810020b8804a0303c40006022838002808071e10001f8800c1f89c000fe57c76c003a08164ed000990808a0894cc000c0805b8700027c800c0800665033c6c808608057a1032080801008067e500072080260252a4008a0803853008c008034080cdfd000558801e08017f3001a648092039c08001ed2efd400181741240070080010d145224808aa82bf8054608e10400327b27c80088,
  0x80115f01ea8080420e3d54009eaa8dc0001077a360000e08003d1009884808408089cf000d54800a1000059144288803808000bf07262880540815871000a3082a601ce2c00fcb4f754016e02d410024c01be08016e0878b8700010c80540801e95000c64800a080010f0d1400805a216a14004808002390131dc8026061b5000041d7dc800060806485000714800c08068bd000c6c801287a62000ba03264c000607b66000540800abd001938801208018130d4ba48012080015b08008cb00d4d1001408013af017d6880180800fb30e7e68801cb8e720007e08075fb000aec806602c9e800b60800737005d1c804289e8f800040801b9d01dfa0800208129d90001e4801c080c09100057c80781233fc00201be86401547a9d6c01023359b8004e08062ff007b0c82e20800af308c538834e4db0bc0026c1f000002e080406105324480180810643004e548002,
  0x80049309d92c81d008262bb00009480460802b690b8cc8809c97b4e000f011b5c001620800bb745d014803c0803e41002d6c809e0524a8003c01d410002408008dd002e48804c0802029016290801a08004070263cc83b88ae24400b084f9ec00043aa9f4004401ea64008e08002bd08e140808c084039f000038808e08003d1080069d00690d006e08003df1ada7080362e85a400cc08007eb03d0e48058080a7d70016bc800e07ee60009605a344008802f97c002608030d100587880220806a2b0144b480b6080078b0030b8801c64abb0008408004eb3d891880148450c00064022cc8002417ba1000480800fad010e60809608083b100033c8654080df1300219c800808016b50c367c801c08000830674c48066080017b080055700ddb9004409ce343000010803c080fabb001648802a0803b39000ba48018040534001e0801f9900ffe8805e37dcac000c95c34c000e080058f003f288004,
  0x1a1e4021c069a8c01700801f1b090134803405373c004a536f4800960803119015424801208018e5000ad8800a07472400660800f07000fa881989949080384083cc4d0004e08038080007108000c503bd510018d6bf4000240a75b01000008801808013d9002d5880162035a400260800517004810806a67f9d40038080010d0136848004080d7210005ac80781e7e9c0156080dcbd0005288102080100f04e744802c02db8c004e0800ab51a6f308070c02eb00098081df4d000d6080240800161029428801e08036d100e63c804604be1000200801343077c30802a0800269031774801e258680002408196d30007a8802a09037c00a008007cf00cfcc83980c66555000004804ebb70d8005e037434000808001d30121f4803c080020b1aa9748030031f9c000408002ef197784807408f5adf000014801c08a5caf00006c8002080103d0016a8801c08020ff00b790802a397bb4003c,
  0x817cb7000408803c08042e3004fe080c60800ad901a13c800c080009701d3f4808051ca1c004e22e3e0001208113bd000cec804608000e3080013706d1710024038208008a08007610210cc80740c1e8c007e06ac90025205a74c00100fc2f40170082b8970004cc80520802263020a4880381b9fb800c60800ed5004f04847a080084140d758801e08000d301d3a4801008000a344c334800c110154002408005db0027cc806077214c00182f568c000c6283ec003005fafc000e02ca080046080383500f39c806208023f300101880a00800ec30125e880a40805f950113e08204080065b11a4b880e4b87ad0002a0e158c00580327240006080071f023b80804a08002bd10451c8022080b7f500271880320375d40034294ad400180800d87020b8c803e028190003c080033b00ff28805220b4c4000c0814ab300014480320a94f17000008805e187aac00c0,
  0x8035ef061558804808000e91a7608803a0800107080025104716d0008530a4402020814323000390805c522c8800121fd50c00160808e25000c18813408080db00bbc080100800065041760801e872d84000208007bb014d20803008005ad04a08080660800e3501384481de1eab7800181000011741498800608012df0015b480024d85280034030ff00050080531d000a3082bc08027d109241880bc09f4c0012006538002460801d35000f1480280801ec50340bc80260808e5100042880180371f8000a08081af00a67480080801051003ee4800c47161c001208096a70031d880040801b7f022bc08036080012501422c80060801b8319105880ae024384003208410a10004a880169a7cac00260801393018950808207b0b4009c0801d410018e481e61800005461ec8826408008e10ea6c0805a94fe240030080007f0d5804800268da48001c080097100e0108002080bbcf0020b480c618f1a00004,
  0x78b4e4000e045278003616654c01d40a065ff00001481f208009a900b000814408018a700300880a202df4c01500815a690001048016026448001e04ac34004e08001910eb5f0803c0dad18001edb8c4c002a043ed80012080033d0800683007b85003208062fb00f500806c0800f3110bb3880180a2252f000008806a0801697000c248096195fd8003c08043f9039180800e08059030176d482040830083000094804c03adac005a8fa5d000ea080a3730008c4809208003a105d89880d80810cd5002fa8802a0436e4003a080001d0800119bf5861002a194b440030080044f00657c800c0800a8b06920480c6080028312ec8880080801b7300186884060802d65077bec80665344e00098080307d0078b0803cd6743800240808003000310805e5894ac000202eff0001c74b188001e027264001ea6e60000380abf5000163b1c6c01c201b8a0008c,
  0x801aad1c4d44801084e8ec002a376050001e4a3ba400560800dd3005a88805e08002ab012a44809608000ef6296a0803010860000ea08001df03c09c80123a8948000208070c7008974804e083c421000458802808001f7080021d00bfe900661129ec005606aae00004080064d0337f880a4080008908001152916b1001e58df5c0048082801f000064800c1e0cd4000a036ac8005a08075b50073ec803219f8400060080032b008d80808e080183b01b2c48228084281b00045c86660800b990047b88014080040f5ebe60800408077350067f880080817dc10009e880120807e9d006bbc802a01b5f0003c08002a14444a8800c08002f908004a900a60100100803401003de0800204faa400160801e8900165080141702d8003c08008cb90e9508024080b60900093880220433bc000608019b1031a8880c20802cad0940f4803a08004cd9f4680800c271878005608003a93fa304803401fb0c01dc0410e400c4,
  0x7df58006c1734f000142c4368000a08001d363002480b408009ada42eb4805c0806ebf0010e4801e08006bb002b288030080214f00c418801e0800035080023942f2850030178ea400221848d8000c650520005608067e501bd64809003595402d602f3c803d808236870009e8801c0e64c000140856280034081dcc3000210800608037f3001e3c801430028c0064076674002a081234d001560800c083409d0006a8800e0803f3b0033ec8006080047f014da08010099c00002c01e5d80072994e740072087ab45000020803a056b44001225fa88007e08003a91689b480a80873d4100008480b60975d000120cc19c003433198c00aa0802f4b002390801007b75000900803a0300141083c008004630123f0837401c5080072028fcc000c088b7c3000134801802b0cc002408077a70015748006080988300e1288004721080006e,
  0x327b74002e08060df011580807a173d44001208020c300fc08800408007ed06f1208006080103f00f3fc80141cd2ac009a18b0e800060808f2300605483de080452b003b1080125f37cc000c0800829086a9c80aa0800c959088a0800c08001b10126088066080a43b00318480360ffdd0002a63e5ac000c05b6dc002e06796800c008000659717d88044545780001001c6e00018608af00032330664006010fc3c013e080acbd002fb080580800047cb53e0800e2f76bc0010a26174000c080025108006d3008ed5009c19a7fc008c0807ba1000f0480281f88640132080123100169880260837f210000bc830008000c508001852fe25d005804691401a43fad940144086b591000174810a086c079000068801601cfd4005c0266bc0060080148d05006c800a0941bb9000030802c080366100050880641b6e7000200289d0000a0813f5500081c808a,
  0x80f6070009108040080026b15bc7080540822133000d68801808982af0000a8800c0804c33000f60803c0958495000018800e07e82c00164345e000680801aa705ec70800408016450012788014a3276000060808df7000ee4810808008ad36a3c4801008007c902757c80060808105000ca8801401eb90000401a0e8000e01ed6c000608141110019c080462ab85c004a026ea0008e0801eef001644805c5d161c02c808008f5170b14814608116c30043d080d64f5c3c00a808242ef0002c483f208125f50024b0801c080059503ed7880181792980018a579f800141f1d100040080107b588cf0808a3fb0c4001808002a1015804800e100002f0cf1108006080d48d003c1c801e105fe8000a082c1bb00093c8074d1a6dc003608882e90001008004080308500d7888002080139f1263448046080ba17003a98811a08024d90764ac829cc54464000a081c853000618802c02d790005a,
  0x8005f3198ef48072066f90002a080018d08004c102871d037e08002092296e0809640713c000e080615b0003588028080023b0d9728801a20c194001e08032c90131a8806008006f15e8238801e01fb1c001c0800779007c2c80e0668da40048080012502483c8094a31994001a2ca908002a37cfe4000c03be4c006a0801931061818805a2d4e54046204a4c00054026dd80068431f18000c034030001e080c43300024480760812eed00010880720800a995226e48080121204005a08004b10135108016080d2fd000594802a3efeb0008c2d74d800a00800d0f004bd8800e23e19c005408102f50016f480127594f0002a039d4c00124fb3e8000c45d1e0004e08016a9004024800408233210000cc8038080015b6151ac81062b038003e6081770d00053c8004080188500d83c801a23133800300800be1003388807e08037f10174748006,
  0x50b7d40138160b6400d80802b330022f48162031b2003dc0800a9720dbb880182ef278004e04281c0012045588000c0802897004320805c0808477000fb88004080001f08000433d2f61001e2fd9cc005ca87244005e0ee0b000300801ead000810801403f718007e080558500079c80b871430c003008001750a47548080080018500e134834809b90c00b48d1bc400220828efd000420804233e61c001e58866000b60478c400282102dc003011f424001a04fbd0005e0802c1704f5848006080160900ba48801208016af2c7bc480240804c7f026ba48006045b70002408000430fbfb8802c0802b8d0414d08006080034700e8e4803c0800107080025f010d25005e08035c3009270801e098a3c00060802c81006798804e0800c410404048002949e6800040888c0003608227b900045c805a0800175080059301c9e100720801a0500ee2c8332080052fb301288022,
  0x80d0ff00275082b80577a0001805e81000340831e9b000618803c0808e1f0011d0801203ecdc0066080085dc19da080860bd554009429a33c00440824193000064803c0800f0d1e0dfc801c12441c0002088a90003a08002930067a4810802ef44006e080507701ac5080280800f59015f00802a081b1cd00036c8006034da007260801ce102b2b480722e1910000809725fb000020803002b7000036028bc4006c731ecc000a08099e500058880200a7398002403f7a000160a19b2700000c80300802a6b0a8b4c80143c709400160800a31003240801a080095f4515bc8024080d6c70022948042080017500d0c080660800655648b1480640800c91010a4c80080576d4002208d8e8002c0df900002259528400260800b03003070801e080673700033481060801d21008a7880260809b1d0028b4800408004fd27cb4c8056489658004808010e715b038808a,
  0x8019930b3154805076670c0022b383b0001a0dad4c00ea5dd228004c08009eb0055b080ec045a2801f208000a705b8f4801c08000c501b774801e0807f8d006cc0803c08056ff000ca8803e148ea400242a832c0004080d8fb001d3480300326f400ae08030fb0180c080da36016c0070c54dbc003008005170d448480b0207ee4018c19dc9c0168059e1c01500800bcb021d7c805a0800061093c10803a4df4e4002a08000b5257da880506a3bc800780800cbb055e388022080022d0f291c8012080010702f010800c080a10b0067688036648a14005c0801693015004801c09f159f00000c800c0818d5b00038480c608000e9071da8814a080011902b92c80200811a5f0044fc808208004550a7d00808408043cf00e5988038080871f00cb78803c6a72d0005408001e70134c8806a08013f9082e3c80840800dbd0079a480c20801241027f68802823b7b8015eb9681c0036,
  0x562300007e3a4f4400360876cc90000e8801883120800d80f0a58003a1d7a4402ba2900900070080864100033080c008021130067b080360d55940002080006708e300804608000c7abed0c801e080005905e7b8804408017b90c7b10810808017cb03ba20804e080050b3fa91c8148d56d7401ec080010108001c1089185000e080095f036e80803609bd9400a208190cf0004108192080011b08002bd02828d00160db480003c080009d08000a3152029000e0800dff109dec8042112898004cb39bb000d2080377f0626c480c2081d5e50001888004276ba0000e080013d01d17c80b4a31e6c0052b67348009c080010764f8c08096108f9c0260c2a9a400a0a39d34002008003fd0413fc803a01ae20005615cba4001c0800d69003e3482300b8c16b00000482680800bb7228edc806831e5b4001c273b34003208010390083e0802803c69000261826140028,
  0x80223100533480360800161152f88803c037650003208005f301d0bc803c3d445c004008005570c531c809c08251090000fc804a0260f8006a051d5c02d86cc79c002a0a5e9000b892ac000006cf25a4000608007c94a99588012049b3c006e080010d00e9688138085b9b7000028834208009f707c23480ae0a8758001608001fd00acbc802c080541900086c8012080085d005a708046080065310a184809c0804511000714801807e864001a0803aeb06ae68800a08003f5080c1c802c0801127003d4c815c0858799000064812a08014b73476d0800c08005650034f8803c08085a500d5c08008080e53f0003508018080109114e280801c0890a4f00007880780801529071d188002c2687c006c047e3c0052108a98005a0754d4002a080047f00c45080080828f79000ac080b21c4a6c038408001e706714c8062aed0f000c4080acf90085f8809e081007300016c803463e0c40032,
  0x8003a951afbc80620800d8102824080420806023003e54807e03284000820809a8b00207c806204d4980058055cf8029408000f106b3a0802604a83c000c080574d0002bc801c081cf9f00039c80020505000012083f2b700004480822fba8800740806ef900dc10807c08017f5019db8802a08001f300d14c80440be127b00000480060b04d0002402ce4800584f15f8002c7f28c0000c0894759000038805a0802581006bb4803c09f0f4005a4635680028080023300e65881a002dd4803040803445073470800208000bf2d3274808a08044ab00f9f8801008009772b7418800208009ad026534804008024f7051d2c802411817c00cc080f80b0037a4803c0215640008080118d0fa274802a01f738016608027a700221480f808005bf124d148030080c73100650c8022080100301d83880060701c4000c080021d0d6254804808000b308d24c807a02c4500028080222b0068a08006,
  0x82a96b0000d88032351dc4001208008e901a6f08010080067f2dea308002081600900071c804603cb40006c02c29801c8119ef804a49ef190006208000a31fc354811a081c27f001078800c04cf000004080010d12e5c8803807cf7800120312640010080006103324c8054d7e47c00021033b80006080649f005f3c802a08004fd3d97d88024080ab9d0026f0802208003f50682bc8024080032900510c803e08123eb000d488066080279d00543480760802bfd04fa108026080031d007a5c80a6080e65700010880aa07ba6c002e048be8003208021d70090748046080015d044d188252bc7da4020619aab8004808010b10042c8806c2d87e0001c08006fd0151f880140802da10138808016080085f20ace4806208001a553b6f0810c051e58007a0803d3300085c826e08012d106d0c880240b1720007e08001c90e9ff4802408ec80900003c800e259d000040891d80007e,
  0x80084108907080aa083241700007c800607b73000a20951915000014802a4cd368003008000c1554c18803a09ffb4005603ae38002eba58ec010408192a700071c80342dea3c005a0802285025848805601ddd4006014cf240088080066507b87c81e20ecd08001001d89800ea05e9bc002aa2bc70000808001f71879c0805a080021d0445548078021c2c00100258e40038085ff0300007c80725e635803c4080531500fae0805c08029f3001778800608018d70040248064080240b07847480aa38dc400018080020b08006bb00fc51001e0814dc700151c802e75a2d8004e08006230468b4816a07b45801b601ca9c00700afa6400480800277d73364807e0308d0002a0801b410041dc800c080988700fcfc8098032fcc008a080017500dd00806613fedc0036082477b000068807c09546610000308032119a1c0160080247f00c54c805a,
  0x80988300a23c8026164f08000c0808d71001c10805a97896400e2087afe1000168812e287d440154093077100000c806606c64800ec08055ed02ff30808a08035a1006cc4802abaddf8003a08004cd9fd3a48050080017b0b0bac802a08001bb08001fd00fdc10052081643f0001448020098a4c0166dc33b00146082964022c0822ce700009c802602b4600030080065b006400801c0564a80048080011901baf8802608002c501f1d4804604206000382ae7100090080a7b90005b0807c08023950c856882ccadf440002e0800c61240d8c801e01aaa8000608003051d4714805a0245b8002c89a29000120800bcb0082cc80e201e3d8001a08000e901eb5c80060801279032fc8806408670550001e08014257d58005408012af02ef70802e080118d02225482160801c730010c881e008002f903352880780802fed0005e8804a01ea040018080031301c01c802e08000614afef88054,
  0x208938016808000832ec638807a3e143c00241b1eec02c802d3fc00aa0800517005348819c094666f000030822408000f10295b8803408008db175380802028b8c000040800eef16396880328f9d4c002a0800a9702a58080220cb3ac00260290b000300f59b0003c0804903000398803c1d9de0001c08110e30001f880060ac764003601f230007a0285dc0036080c277001cd080e4080016f4ab6a8805864264800120814a350004bc80020800a130c62f080760e6034022808000df08006ad015aa500e4084367b000054804208defb9000018800e08030df0059a48022080090704c4e880c80260380076082f83100012c830049d37c0020080044f021aac801208025b1048988802a08084470005b4804e233d2800823ec6c4007408f104b00005c804c08080ff00d494800e5f5fa8002208038cf002b8c8002080283d023c30803c080dcb7003ae880180804603000868800a,
  0x80ea400560800347127598805e080083302e01483800386d4003654770000a0080006708001cf0474c1016803825000ec08006bb00210880f45080b000840800c89007398802c0800035253e70800408000fb08003e501ab69004e08009f501a9648078080091d10abbc8014080094f265b74807c082eaa50000848042283908003e08242690000bc801208002b3037bb88018021838003c0992b000041bd278006059a2580050101ac8021608019490d162c802e080103d135a2080240802ba50279488050081470500110880180f792801fc0800b89a268d080480806df7001ec0804a08559c10000348082080002f27bf5880360c263400f80800599005b548072080233502afc8817850c9b8004a0800233045e14802429bae4001e08005d10053208028080041b2827b0802008082cf0022d0803408132d9000108803ca0bff00060a151d000ae73d40c005a086ca0001e01c47c0006,
  0x8000c7707c94803c080b48b00015c802a080055d00a3b0806e080317f0424e482d69804b803d807f16800545facb000d805fce0000a08026c3019b3c80300808bfd0002ac80060800a9f107220801808023f901e6f0801233d9d40014083edc00640564b400980804eb500073c801e087fb170000b0802ebfa3b4001e08000b50800139037ae90006080553d0084548062199fb800460805c0900c8c480124d6e0800500812931000d488030083550d000058800a15198c003608006df011ce8815008010512edd18823a081ff990002048492080014b080025100ba6100200906a0000c0800b990a4728801235571400820800013356a6080200801a050079a0800a0d521c00141815a4000a080005308001510617d10002272774000a0800b290052c8801863e5c8007401dc600024080094d005f78800a080011b724c8c800e341ab8004c081d8bd000870804450fc68008e08019b524183c800c,
  0x801ca50191c880786994180054080085d003aa0809008003a9638240803008008510105e080160803745003c9c807e087253500004880ea080250104db4482f00227ec004001d514002a08004a93c4a1081167a93e4002e08002e31819f8803208f761300001c80360800d810026f88024050b70003c02f458003a0802e85000a448002106720006408065f3007f98806220e42400fa080038f85b8a08030080059951cfc0811608024cb05374c80b80e2ddc01465bb7a80054080029500cd9083481e2360012c080672700e4f88058288c7800320800d1f0240f4801c0809d2d0015fc80020801475041438801608096a100687c807e110d90003e46f49c00be15b6e800180509b80074c93380003c7a9b58002208004191066ec80600803a87006c0c80c0144c840038080b6290011d4803c080059535e7a480c008003cb098bfc803423d24c002408310cd0001d48018,
  0xa1ba4d00000880220801633004a0480de0520c80018090cbcb000048800c048e4000020802d490110d480300800aa9002a44801274b528000a080055107464c802c0800751002974807e080018562b13080880803e230072c0810e08005c9003e04820c2c71b4009a086db490001c8805c0b67e000d0086af73000180815e0803e1d03b954801c0800bf500bc34806205037801da02df74009404ef0c002a08008a575aed88038080863900b818800a0840ab1000054809c099ee41000024800e65a340009626162c002408006b9826b748082080157d23cbc88014054520000a24fdd400e0104edc000408002f508003ad0162e5004e08016130333d882ee0800df3035b74806e0dd27000960800d8d04bdfc8004080b1bf008a6c801808006df0684b48006080035f04458080bc0599c8007e08004e1007cfc8042ca5f88005e0386dc005c08044a100bcd4805e03a4b801b60804bf700570c807a,
  0x50ab08000c08039a106d400800a080374f02deac806e0800eed00fdd0801e0551d400c6080125f00531880460800685c9a74c807e5712c00074080d951001898804008000653a8828800c01af40003608017e900156c8018080508300153c805a08756710000908078117c00007a080531d0337fc825c16359c004204a3d00224030988014e080388f048dd480f2083643d000058801008012530b3628803c080135d0ff4b0805029bd5000220802221004ecc8062069368002408004192e4f8080b407c6480064109a7000680198800070080055700606080e49731b804a60ba91ad000004800c0800bcb01f88c80ae457bb8000642d474002208007b5074358802c1cdc90005808002f500ce4080780c8370001e8706cc003e025768003c08006bb007160801008000fb102a8080ecc697a8002e07722c00084376a4005201df880008,
  0x8499000320a2c0ab0000148040094d34007408012df002b8481aed5bad8000207f1ec002e02833800542746e000de080a5610003cc805077f7bc0082080e57500324082ee12ff540212ce00c0000408044230440b880020213a400e4081af8f0000a4806a08080db00d9388006083495500021c800835a73400060802cff001790807e080d21100035c80582ca33c007a08120e90010908012080206500424c80064e5ce0014e08000a738ced4806805b99c002e08003550202c88048080fe0900052880e408000e3080019111fa01000c0800071033108801208105f5001c44804803797400360801693004578806808073e5006e1880480800337006f6880541ca74005fa023da400e4080064708007cd002aed002403568c002a080061704e45880580800305024a38802a47ab9400440800d87008414808e080b82b0003c08044823738002e2b007400065a5190005c,
  0x34405000600800f7f03ccd08018080599f02a88080285bedb00026080154113369c801c6225b4000c0801f9d00d1f480080804325013c7c8078096c339000014823a0800b579e246084500822291000380801c08023f30f748880066283d4000c08007bb07092c806c0803c350179ac80360236a00006083544f000144800c036984004e054de000385b46b0002208001754195a4802c61fc1c00340805e2700510c81d40862d400061a482800146fbdb0000c0de9b8001e651b840016080035f02793080320d649c002aa65448003008027190029f8810e932b9c04480ecd6c0066081240000e080016f0d664c801c080040f2615f4807e08023c90255f080560824f8500041c80360fe2d8002e08005db01038c8006082164100159080ae0a65af900000c800e1ec92800ae19855400c01e3e54005a083825d0000b880400824e8000c,
  0x800bfb4a8d58800e01adac00242c26c4001804e664000cd9c60c000a08001b702086880965610cc00da0a5dd8021c272dd002d6082f10d00029c8006021b98002808009eb0a27688038080d4f5000118803a02055c003808003cb004cc48004057a8c008608006850a12a0801e080a4d100056c807e89ce88002e027e4c0018549dec000208c5ec900002880dc0800655012de0800c2f94d8001258fd04003c221064001803c444003c080c7bb00228c8024127d34000c082e540002080020b0072a0808270fc5c02480536b401360800c2f053e2083683ee810000c39945800a01fd778006c08008bf029220809e05c7d4001e0802329000788817e080181d0ba93c80540c354c003608008ad00b088800e080007f0376b4800608000ef080019902fe31000408106eb004c98803c08002f5024ab08012a739c4000e,
  0x80125300f5c480f00572ac00eaa2a578017c37ebe0002a0801877001cfc80580808db50002ac800c882174001e0801e0b0080e880aa080149f2f73948030042994046208003f50050f0800408001851c819880600800053259ba8804e02ac3c0002acaaf8004608406e500003c800208007db0080d88076100010101638c805a20cda8000801f0a8003cadaa100040145a10003203cb6c00160800f4d2a10e08026080059908380480161364e8009609764c700000c808619a75001da0275a4014808008292a5b5c828e080134500fd50813e080136700e10c801203def000ea082c77d0001bc81140293c4002a080064d0068a0803c080040909e9e880240802795005760803e0804a890010cc80ae35b078001e261e24000a080003b08002cf043639001a08023e3002f6c805218c060010a166454003c0807c1b00036480820809e0b002c70801808004a3053820809c,
  0xc309c003824e104003a9bd1e00032a92094002a7cdff8001c1414b000541151b80048b6ec0802c608048ef0003bc8022080e52100187884ee08003370c1ffc8022034278004e04bd8c005c0801307001eac8058057ce40008080067f03fa0c801e4bd778006637705c00580254f40044080039708003a90123c5001e080959b0001e8803c0800cc70adf008048039a300012082c22b0007b4803c080130d0191fc800608020c50c3da8803a21f7a4000c0800233006ec480240a79f4000c080109d0fbc7c800608003df00d8f08024048f18005a4c81a40006558f48001ebfe8fc005a0800959bcca788018be5fa8000e116914002e39fbd0000e0ac18c002208010851d3b50801220e19400620917d800a0080061f027258805a02db1c00500809ebf000d048004605c7c001e080756b00231080a2,
  0xa8c75d00000c801435428403640800067a099d484b20801cb7006f28804e9f30bc009608142c9000190800c08000678f064880240807a0f0002f0802e027c24002c2d8954001608021d703c2d0802a0803fdd00213c8012878c2800aa0801fe701147c805a084ca87000050801605637c000c08012bf441c84801208000fb01bf78801208014b1142c74804a081316f0007708054048e98001eb925a4004608149cf0000c080500801933007360801602c8440030072414001e0800c5b015348803c080cd5b001020801a58eb14006008539e100008c800a08000c731b258802a1dd35400d40800d851189ac80300641ec07a41d13f40162484b10001c080a88f0007f8802a01c4ac001a0801367127f90802e0809095004cec801208017770933308008080503500956080640813c430012488008080083377f228802e08005ab0056c4802c080045502746c800c682694000a0800283015f188072,
  0x2cbc80012c01abf8011a0800be113c134838c092cfc0034080d3a500135c802608003777cdb488066572714000a0867b49000048825a10e79c00187b421400a008003d701602c803e1e2a080048080047f08ee088016082bc7500005480120804ccd00d1e8807a08000ad065abc80040800ae500248480421ab18800543a01a0000e080d50b00047c8042061400007e02c6e4006a08003a90170708096ce5dc40030025e3c004a8da7900094080b9f9000ac881bc0800fbb033ed0814004db1002a6080d55f00025c82086270cc00bc1d1244001608008c31da0308020080014b08001cf01b01100121d80ac0006080013d03b780800a04aa3c008c0c7d98b0000048088080031d1be90480540a66a4001408003fb06203c8064ac718400240cce4c005a08a510006879dda000160fdee4000e080062f0800653005f19002208000c7026ff48054,
  0xb07200001c080368b033dc88006390444012818e8cc0124080146f0189b4824c08002a50080ac800e0a2bac90000108004080a1ad0001f880742dcc80002808004a343af10801e9422dc00440800b6f015f8c8048080067f005ef480420801ec1009e98801c08053f3029820801e600b04000e080100f43529880660801cf900307c8018080026500998c80360801025123fa08012080016708001cd00cf1d000a01a0b8000e0800bcf005f44804608013811bee808050080349d0007a08058080139d00387080420800a6100d044803e080735b019730828c4595b80008091f07d000028839c080019111cef08166080017f0280ec8188029984002401c9e400120816bcd0003288034080033b01a5e0800c08008bd007cf880146ba8e0002a95953c004c08000651b15fc802ab6376000a8b6d870005408188ab00013880080defb8002e080771b00231c801a08036bb0008c880221171d4002a283a700078,
  0x57a5c0056080005306d790804808005bf1ee4e080300800191080047f00d701003c0e1b1800cc04a99001c00802c4100423081f40b0d4d5000008825e080038f142d5480340803ff10006cc80ae0edb8800681587e800420209d4000a3602a0004e080047f046d1c803206cee0001036198000b60814c6f00373c801c0800017080003d1025650072080042d01df28807e04af04007808010852faf8480240829411000144806808043f900acfc800a080017f5bb720805451607800c00812ea700085880240f7710001408006ad09413880d00ad0b80002085c3890000648028080144d00954c802a056a000042026724001e096cc00086068af400160800095260f58802c08067e500403080240808a5f00bed8802e08003b30af08c80123000003bd36d8804202f25c004a095a5000a008007f70e29b0844c08038a70010e880480801bbf05db38804608009f7005b2c8008105a1c0066,
  0x3c64f800680805e3900035880220800029104bec808c0320cc0012036718002810fab8005c0e1170019c08007cf01e6d882160c8f9402960f884000ae08015bb01599481960800c9d00331880e408008290e3430803cb109d800140800b7b6c2590800c0801fa500a2f88054080565d0034f0801c0817c15002028803803ba680084080146f01aae08004080e01d0001088042080019101d7cc8008080059f0c05ec804c83c16c001405ea3c002408005c924ad7480362425300190294e70008c0236a800280804067011088802c081e88700067081da080854f0001ac804608001c90335708218080016107f18081e609ec44002243479000480800269bbaee080f818b0900022080055d1a97cc801202f05800f808575390000e8800c08001e70098808046412a940014520864001c0801d1b0826bc8078080016f00dc448054061ee400960834129000150811a,
  0x8057050011f4801a080141b0011d881ea03e85c02720803a67010ca080061c0034001608025f70014588084080072795d960801a033bbc004008023f30033e480140845c3500007480060801a6b0328e880300801271004f2880040953100020aec710001801bfa0002a0855df5000154800c08078770109548088074d54009003d01400301102ec0090081352300078c80380800137881b0c808202b6b00048080023b14838081e209051400be06ccc0040a080a6ab0077cc81f608a0c00062b29ce4000c042d24000a023eb000c80800097206fc0801c3bbf38000208044ad003e448040038994000608006534783f8804808030c70075488014a2e9c0000608141550032bc80240801c4500189480d61c08c0005a08011f5014de480420d6ff8001a080010d1084fc80040800595006b6480300e0874001240d7d8005a08027a706dca48036,
  0xc49e4000a08033670006f0800e08004cf00482c804e08040210014c8800a16fb0c00180802a13092f4c820c0ca6fef000004829e1abd400018080007f1f9ef0801204cf2c008c080268f01250c800a2664c0000e0426f4005e0933ecd000018801e08000c70e79e4802c0b54cc00420929b0007c08021f10c346884440800097080041b02c37100120800095024684801e01e63000205066f0001e08082fd00023c80300807cdb018454804809a66c002248174000c2758354000608053db002ef0802802a2a000420a5203500000c800608002333655b080203f17f000d0082f0450002d080aa947924023a18440800a201d00c006616d228003608381bb00007c802203c0d8004404b460001c0807fcf0059288098039e6803ca080025f0502bc80180e67cc0006073ed8000c0800683022ad080b0089877d0000b080fa89f7fc0018,
  0x840f54000c042fb4001803b4e4002a0802c590b982080840802c3500d218801a0886ba9000044845a81a8f0002a0825ab30000cc800e041a80005e0804b07001164802a0869d00018231240005c0e4bd8004008680d10000d8800608d458d00003c800201cb580066081619b0000a4805408008151cbf9482e00800a6106e634817608006f100830880460371ac000c080068300c6fc8036080064d002f888014038420006c02be280048112a78000408ce0690000308018080004f6ba00080f808007370712f08126d425a4009608002cf080031d02d68901a808065a5000e2881441a2440001214b2fc0026080585b00b41080242a0fb8007c094dcbf0000308048081b27b000780803208043070006048082089971300007880d26715ec001e080137b3c0348800c08060bf001b6080060803c4f0054cc802008140fb0002bc805a08014cb001360803608008bd41d574843208143c30003108096,
  0x6aedf400160809c350002d0805008002dd018470814a0800463b0002c80a8065efc009c0801445010a6c802408c281b000014800a250f08000c080f4a30007e08042177d740014083559f00064c802a09fe200004600fd8000634db2c004e04f1100068a28b60001608026cb000b1c80780803577030d4480aa080ec51003b5080a60800971c9b6ac824c08061c9002664812815261404de080507700fb40800c07a448001208019931616c480440805f2700f14c801e0801faf004340801e4a7a64002802091c000c0340bc002c239b0c00180800c9112392c80100b9124004408012370065d4805a0800e75048778801cbabd000026068dac00780805e4500109c802408e5ea900005c806c24c40c00888573f4000204a510030008005cf121850800408032cf000c78803c4fce9000020813633000d1c80540795ac00b403a4840040,
  0x16348c00100f05c4004a08009d90118c0800c6cf9e800b4b54fc0004608023e3004a1c8024099534004a081b62300050880104c240800da0806c97006ebc805aae337000823892ec003632eaa0006c0800f7f034b48848208003730147ac8046080f8770002288068340538005408155f300148080d20ba9f75000004805a0547d800525ebd2c003c02712c0008029104004208027b3000bc880044fc53000120800b15002e2c800c0815d1b0031bc8002a1b8d000723cd3dc0142080271902023880bc032f300196929fac00740800a3914ec7c804008008831ecec480ba06ce58002a08069830021cc84da08787970000c0807808013df0e205080921de5d4003a0cb448001a23b69c001208000494258a0801c08001371a9f28800c034c50005a2416a4002608002097101b0804804e380001e01b6f40024,
  0x10731c00080800493006fac80de02ebb800784673380126305a8c000a080412103136880ea08019ed06f2048048080095f0ddb5c81280966b7f00001481420802abb04716083b6131aec004c0843c4b0003cc8024080084103c3b480182c23bc003c466f740014a18f84003408099310094d4804408575400061253080004212b8000240800955015f488038113de8000a0805003001be4802a08001614395608012080009508001af02a0e5000208032ed005e28803c08005b3005ec08006080ceb700046c80ac01b0e400300803b2d0008948002080017f03d748801c08000471317c0803e091f88d00001480dc080018500a71c807a080351d069d18837038a2b80012080031dcb334c8054080009d08000e31fde2d00063580e0001808002f9020310803661971c00148c7cf4002a085939f000028802801c368018008006d30102a881461656ac005a0808a6d0116988084019db0001e,
  0x8108430001288102100000d89f9a4c0b404ad4401900804fa900db2480440806ac1000ae480b40802f27000e8c81603cc4a400b40803139005d84823a08032a7037aa080266bb60c00042b96bc0020083b8f10000c4805e0802bf900a71080062e32840062047bc00070080014b02e9e080080800fbb001eb0815405cfb801ec58f41000f8019a200064066408001203da7c000e08003b900c06880183bf738002808017770178c88020082f4d70000c88004080015d027cf080240800175159f788026080150507a4dc80880802fe702151c8042080036d7d638880a42b25e0002443d61803f4080004308001a52f379100f0181ad000480804d5903bb808026060164003c08348530000c480ee080007f0e4de0825a08001af00946c802a0f91d8000a0803145001c2c8054124f2c001408004b1003064802a08002a107e4a080289e16f0002c08005cf2a4ca8803c8592800046,
  0x8051250079f08018485960004c080155f21436880840800f0d007800800e080075500478480a8029fd400780800b510077b4802e8355d8005408bde6f00006080080800d3d19c990804037f470009c45cd38000c4d9c40000608cdcc01040973f400e80800a6101dc7c80da08033ad0005688016080010708002cf0563c5001408010210be3fc80040800a3923a86480420802b6f0007f880180828fc1000d3880b4080299b0042f0802c01fd4800780800e71002c9880b80805a130114a883a808001070514688176c5274400120800cfb0015b8800a01ae1400120807de900e3a080020800d2b1424cc80300802351008ccc8052080004908000bf1c7b6900988ae5280034080405d000cc0805062f920020e08447f10004ec802c8bf304008235e9080060080139d083bf8803e04fb7c00be0802ce3001dd0801a21430c00724ab5e800163c7794005a0800a49025638805a080092f2e2f9c8026,
  0x21354001408004095742ac800cbdc55c000a20d76800ba080033d15e1fc804a1e4730001c080224b00bb08806c080038f021300801e080029301d0dc800e08008f504ad98802a0801d71004834801c0800469068e74800c08029e3000dec801408019ab00190480041fafc4003c0804f8700036c801e0317a0003c08e6bf700001881381127b8000e3147ec00040805dad00219c802c08001671051ac8048027dc400040800125080042501ae4500ce132c88003c08062d50023b080b80806c7d00e7608384080047f195df8801e08049970018fc810e08000493bba40813239fcb400501166440054080ab1900d24c804808000890339dc8016080064724a548803c4078e0002008011ab008420801c08001f3168d08803823d238000611cd740024080fbc5000dac80524c8a8000c807da70001c0802543000f788020079f580030080125f0013d8846e01bcbc001c08a8e33000024801a,
  0x72f540006080006d08000b38d2311004808000a308000ad01de21000c0805083002ce880320800713012b84804804a41c003a0253e00044023758003cad7460005408616af000058802e590ed403a40800e270516c480520814f810005d0822a6a7d7401540806fd70003cc8176122638004c06b9d0004a0c2a055000004800a0801951006048804e0820627000924800c19c4c40006034f68009008012bf03f9d8800203007c001208016d9126bc080160804a39000c2480420800347088ef08032023ce40016080c5a7001200801a19d5b4005a26525800968ea4dc01320801105008e78805a43d254004607747800da027094042c0817ba3000a6480b855a55c0026090b8000100e292000c0080012508001df01c7a100a8089af000422b0e9c00180801337190fa4802a03ff48000802958800640801a03001ad08036084e3490000cc806c,
  0x3bebc00e40ae354014c08bb8c700005c819615e8200266081efcb0006dc8058227cdc000201a560005808052eb02f6d0803e0591ac001208039b30377f0803a080110500b9dc800c046c8c001208005ad002ee08008080067900a79080280d41000144082f85d0001f8806e763f6c00ba08016e1035b2881a80807be9012dc8800808040db00057880300800f0d1361a8805e0823ea3000174812008002830a57bc817c08007d301753480ac08005650127bc8042080018508005ab00dd89000c070080005c03b878006a225bc40032654530000401b1380008b99858001c6f2f400036652a64000218d5b0001e0b82ba7000004802e17ed2800f00e46d8018e080f8dd002aa483160243f001041415a8009a08002b3065c94802a0802185038280800801a4b0003c0252f8001e202c3c000a06c3d800020690ac0094,
  0x81fed1000134807e08026c90020988004082cf35000060809608005db00732c8002080bfcf00019080e408173570001488016080166f00189c80180800397021c9c803c0b1894007211679000503f06500016083747b0005dc804a14bab0000a08053ab006dbc8092080d0850004d88016095c940012080e8a9004c68801e0800a9901110c803047eddc00060802da10467a0806c080008308003fb04efd9004408003a1060f4081720d50fc0374080224f00112480100800bcf0160bc80f8093e9c000457cce4002a0450780030024fa8003c081c5c7000f308014080a49b000358804e0844d0b000064803a06b0e800240800b991100708008019de0000a0801b65000e048092097b9800600422f8001c8cbd70003008033cb016cb0804e37692c0036c403f8003e73172c004e0c2950009c1565480034c49410002a8b31c40012080027745d0f88036,
  0x8d23800a20800af36c3d9c80128d3800000c080013d100fb8805408001332764c0809c080021d024b0880160711e4001471b79c006c08023f300143c801c0833c7100063c823a080040f00b5b08018080003b08000fb15c00101a008c2ff900004083b206de3c003214c70800880803ad5065ec8800c08000b5080031d02bfb10084099d9e1000018802cca0b10004c1c71d8000e18aaa4001e091e80002e080158305d30c80c6080004308007b504cd590008d41f98003a048dbc00741b8a4c005808005ad0c4e24806202a788001e093a6c00120740c8000a08130b70000cc800e082b01f000c68803003095800400800d3f03be08802c056ed001c2081e8590005bc803408a27870000b4809008000e908a81c804e08013f935a97880f0770c28001a096094031808000a308001bb01c69d003a6de510005c0800955002f08807007c3c8003c08004559c7680800c0ac84800c2,
  0x8000434a1fa8802492d5100044081af7b00060880ac025530001209eee9700000c80aa10bef8016c080147100318082d2080011505deec81e055d224000a0815a91000498805a08043070102b4807408005cb059efc800401b80400bc0801a3f042b7480060800c0701756080a205bc840084052ce4005812825c0002aa9360004e08018a7017d04803a08008ef023d9080480802d89013ec0802a08007510062dc8066080d6a50013e08062024b2c0016080014b0b31308042080013d00be8c80020800209080040f02c439001609e9cb900000c804266e47800eacc5a54033c2d354c00260800b11b2c96081540800d2b17e0f880540807a5f00093082349d9488001e03d6a4008642632000300800125074e00802ad12894000608048ef0003e0802a2ac4ac00ae0800283005e30801c0807d1b012f7880603b31d80018080473901eee880620801afb00fdac80363c82a80018,
  0x8000bf01c354807c368afc003c0806a6900087c801808059f5008f048074086501100002c80060868580064080010f02f2b08014080035f93537880306b65d8002801a688002c08005ad019300803a0800a3d5f92a480140a4f9c0126080315d0368d8829e080089f099b94804e08006850800761002641001a5dde1c000a08001f70075d8804208004bd01bd74802421906c000208ff29f00005880580a2be8007208ddf9300006c804408005270056e4800c02fca4000a08092570058e080540802fc30065e8802c02dca0037043770000080805fbd005870800a39150c00144212740090041084018a0801565091f80803e08000f10172b481a2024e4001f4081210f0006f8802e03930c0038b4e344004e2e52b000107b19b0001a080214f008b4c803408003a903590480848297c40008080159100302c800608137fb000130802a080206301642c8012b9a2780010,
  0x46a500012dae3e4000a1476a8000c1fe780003e4a5d74004201ac80003408002f900a1b880de06cc0c0096087131b000030803e059644009c1bcac4003a0a684802fa0800a97005e748036081b9fb0002b880080200780048aa85b8006a080085300396c805408000b308001c1016c8d001a220d080040080380b00040883da0805ae50057948022080fa6d00036080320801915002fa4811e062340000271c3e400120e4db800581c1928001a4fdefc00760328c8000208119e1000a5480a8080323500859480460800c410dde38826c080010d080020b0b31710030080043f0041f080a808042c50139608010080214102214080240809f73005988801403629000a008268190000f0800808006d9231b00809a080289f0005ac80fc08e2cc02d608006b9005d4881160801c19001c54806447b014004a0dda2000240800fbb0119f8800c123f40005a,
  0x8006652a7604800405070c000c08000e308004a901c14d0032080019900ea88821408001c10bd7b0803c65fa480056080319907badc817e0800b65026bb0838c080b7130012c88006085bb4f00025c80040802abb070dac802c245f44000a0c1ff80084021030000e082303b000734800a08002dd71acc0802c0810c3d002c48810c0859e670000f080b648f35c00c03be2c4000408036590459b4800c080245f004a4c805008008db0895948064080035500c684809608017a500cf30804e08008154ee6f480d219e9f0001413f28800060bf80c00040d9b9c00246bfcdc00360800c6d00198080b008001d3079f60807605928c006e4e3238004c02154000d41cb8f800cc443080003a1c0c5c03fe08003b90093708022080015b08001910613bd005a08004b103ae7880b408056ad00b37081d00800655003490801238da9c00180800eb10103b48054080274d0018a480160812173000168808c,
  0x80f3c10037f080781437a00184238ba8002c08d080002e25baa400500811471001a0c80403dccec0014021424005208008ef0226f882f6080100f256784827c01d354020408001f708002ab0091550024da05fc00040800191067a04801a080d9b5000cf8804834f348000a1f63d4000608020ab000a3880541a4d50001e70266c001e08001cf0800283011da9010262dcfc00862f64b8000408017f304d1608024080332f0007c8806836bbe8000a0850ce700006c8018080c6cb000fcc806208001c17a1d4080400800b23001ec08236083b1d10000dc81440805c0900118c807c36920400cc080e1ef00072c81c43ea5fc00120b2e1000b408170bd000c2880100803c17006bb8805c0800ac133ef50801c5c4be800481c225800500800815d6553881e488bea000a40801de1006cb880060808c8900023c801c0802b3d02fe8c80120804b4301a8b0803c688008000e,
  0x8003b9102fd48076080020907a088800c08005cf0582f080123cecac000c080475103aee480500802291009f4c800c69fd54001608021f100b85080180800b7b0039c0802a08002bd5a3a5c8096080004f05ba408020149e00001203a994003a08049e5014aa880840be6e00020080154100e360802804a670001a0820db500031c811a022cb800ae080074b00b51c822c080bd4100369c800c01a45400020804c67007d18801004acb800aa086aec002a08037a3004850800c0648b80022069e0400ba08017770c2400809c0800821026e08842c08011150396f08018054cc0003808011270d44d0801608db37300003c802084c65c000609ffbfb0000088070080170f004e48803c12480000e0084fba3000040803c080050300ae588060080026b0dbf88800c0bea90004c575d48007e080060700c30c804e08005bf0351c080020803fcd006c4c8046a83930004adabb7c0066,
  0x529b10000aa11c6c00440205e400120cedd000220593dc00020417b8005403f4c0000649b8cc001008008cb001a7c802a0801ab9008c40801a3d3dd400720803bad0014a88082078ccc02ea0e5b7000040808423001e488008034aa8007808f916300002880ac0801cb70a6ad080480813d1500036082a608009a900444c807a073e2000180807e35000b3080a2b088bc00187f4fe40028080064101cf8c802c08101f900556c8082476e500056020df40078080103d005764801008049df00d5fc806c0e4ef4000c0800059080011b07fbfd003cc9129c00900803a4b005544800808000ad08001cd12fdfd001201bd78004669d7dc002608ca19b0000808028071cd0003238fdd40136028fe0001a0800581084c44818002b3fc001e0804603012c70834c0d3818039e0f41ec002208161fb000108805c090f1510000208006,
  0x91390013e052dec003c082563f00040c800c08033ad00095c803a080004904917080420820ed900008480423be9c8000608622c00444119a4004c4f6b84000e8ed080003608809bd00001c801208007e1006590806c08007cf4ae4c882867dddec002c0801da5029f84837e01b1b8020a111974001c08003b300528c80200264740054a1bfdc004202db000006080043f0a0e4c80400800755026784805a08004bd7a16c0807408000a7080010705edf900040800e75099b7080680800a8100d000800c0800b570138f8807008000ef441b588006893c4c002a0837d09000438803608000a711c0dc8042080035f1d44f8804a08000ad4de834805eb4b17801100800f5902339880be02f01c003c080002f0e97b480de08026590006d8805608003fd04bb8c808e080b93b00ab9082e2080035b0aee4c80ded491300248080202902e4c08004032268007208073930006b48020083af9900031c8012,
  0x3daf34000c080a597000fcc80240801e4d002e2c80120800eef0044408360080003b08e3808062bf5aa4000a08226270007f8805c74f29000480801051083d20802808002576b7750800670e66c00200800943036a6c80581d8cec00ae08015292559d8808c1bcd6000e4374fa803ae080307105af04810808140210037c4802824d80c00500465a4003466006c006608006f7010188806260492400220420c0005a08b584001a040588002a0874407000034800a080022d0a7f10807e080074f01f8b4800e080f7790008d8804c081adc7000240800e08a18af000074808405c86c00040800067080015104cecd00ae27c4f8001a34abcc00ca081c900054096f339000018804e07bd74062a319db8014404f71000240807d5300025880200293f8005a077c84002810a0ac001a080151f000c50800c211718001cdb35400038,
  0x13a85c02ac051a5c03720800e57022f38801808089cf002ef88006cd3b24000e08000c70800463018581001208007f723d88c801608019930175b0807203fe640066080002f057a80800e05aa7c001e08d20df000058800a117b4c00260809180006080187d001bd4802a5c4338002804fc680014056770000c0632f800460800bcb08c094801e0801ad710fad0804e080013d40a844809e085d001000248808e0856eb700003c80da9d4758000c10000c1743ab08040080026b0167708086080443f00683c8282080013308001cd024f4100e45236d800284f82e8006ed9f8ec002a08001cf0368f8801608230d50003b4804e080042500b130830e10276c01d414c8dc002a04d048001c1d73600048080010d0800337016831003c08028bb000fa8801e080014b00e88c808006908c00280f495c004a7607f8000a507a1400120ada00000c080308504beb88012,
  0x801ca502ac8c801021db6c005a196ef00068080235301e80080220800e591a5c14801e080aa7100018080360802e6f03e514801e23a498003e13085c0040095f6cd000024811c080352d003f4c80160a2b88006c052320001a0806a9300028c804807ec5c00900800233080038b00c0750010032e740032080017500eb28808e090d14001e080b8cd00b1608444058758032689d44c00040801c090007ec801e02db88000e4e338c0034080061f0025bc800ebff8280030027e7800fc080189d0da9908024257948001c081eb7d000e70804808002697272c080961011fc001e063768011ad12d7c005c0ad1f400900b3f14001e04537000520801583001be4800e0800f7f08fe90801e01d29c007e041938000c080008904b400801208000a3022a74800c24497c001e562b9800941aaea00062081da5f00181480c4,
  0x7d6804000a0800481080061f008e3900421be31c0012321cf000263819040004081b211000174801838db7c008c0804c4b0013848004080063d0294e4801450299400460806dc30010f8800208000710660a48028080901700daf4800608000890543a88026080230b077b7c8046032880000208025f90038cc82b07db9a4001808004cd0086dc800c08019b5016d9480300da36400500803d9103617c81600800f3100aa1c82241a036c016608001e702940080080ccfd0003608378ef0004e480460a04b800061662fc00141362dc0096041fa800405f5c98007e082990300042c8086080118304ad70802e08000830484d4800c0800c31161304800e2895800060b43ac0001c08003ad0906a882a2a73ffc000a05cf7000620953bc024c0a1d7c032a0804e5f00098080700751200032080011b14a85c805e08007b5001f80802c081a7010002388042,
  0x2f66dc00180801f7b03cb94800238e2f800a208001b100c4348016080229d000be8805a0690240006301b7800080a5ad800ac0802605007cb08054191d4800140854dbb000080837e3fe5c400e89a430400d408029230133ac808a023ca800f4080024b0800251014b510042081fbfb000b7c8062080020923d2a880420bce1c500000481b611adb800f0a07c7800243089b0000638dae4000467833c005408043390006b4803e369ed8002808018e50443e8801808103270038e88006080019113578c800608008f5009ba0800c021a08002408628000fc034a5800c608004070169d4805c081b11f00010481208b79cc064c34821c011628684000720805179000e5c800c080128f01bf74803a0800e7d03db9080080802e0d001540801c9b98380014080010f0ca360805e0800107195e04801208001750800305025081001e0800ab50044ac807a0276700042,
  0x13840800960801615014bec800604faa0003c08013bb0058c8809246947400060804d2f0258288048080290300e878802808008ad0307f882304103f8008a3eb3cc00fa05ded002520854e170000e481580807b3b01604c804c01faac008c0cf5d4002808001f307b834800817f2c400242bb604002e08094a5004e7880240fee20000e0801855005d6480304bd244004608026d501450880120800f0b16d8d4804440408c00040800c89001674804408dbe4003608004190675d080060891bf1000064800a08003d706135080620805d310032a4808835061c00da08c4c8021a08099c7003bc481b60801cf30133c882ea0802033013d74802408008ef0ce48c801c038f94002c080092b001f9c801e117080000c0800d01013438804c08065c5000c3080200ac390003a080279b00d41c80e40800a7b00a4ac800e07d998002a0804eb5001f2480602e17ec0004,
  0x8000e5080015b0d726500e2080020910194080143c1a6800b23c51fc007e5177e800e00805d3d004658801601c50c0012880bd800840800bb72815e0808c0800f67001f18812018d9e8025e95cf9c022e44afb0007e9926ec00ac1000071337b9c800c0992f7900000c800c0801247034d04803608009eb01a940802c1186d800a80559d801180800e590129a880500800305006248803a0800161021294800610aaa800364026840048a6665c001208001bb053478803816fc58001808029e9000ae88036210424004c0944c4016e0802abb00cd3881a40c042002a201a95c00d201ad68007c0802543013e008006080179513f944802a082342b0001e0805008006f1250d00800c143f0800520800757034e2480080800a6103f574800a3396600038636c700018064e800082080013d080016f02efbd008006e014000c59f53c0046,
  0x8015f72658908018084a0d10000c080380800565191b30800c9ac5e801980801e1300372881c60255b40024080069d19d73c8032080a021000af0803a080163900fd2c8132922ab8002683dfbc038e0800e6b00cc30800240ad04001e0802d89005470809a0802e5b0315cc803608005d512be50801208039eb000c6c80c00802fb3028f748066045840000e02ad1c000c2c603c003a034998001a0840fa90000c48028111edc006e047d68004ebf3234000a080027701294880200d45780006027614009a0800fe9036528805408438f1000060805008006ad05cec08124080094f05a9d880a48347700162aa91d4000c0538cc011208044a1000b708012088572700005480260800265011e408016067a6402a81308f400c42437140056080134f007e70801c0800125131088800c081073f0008408014080250100c308805a08641ad00002c807608adf8007a,
  0x81a16d0001b080a40800b114dd21880240806155000ca080a2025904003008008db0019948034080227500495c803c0803b7103eb5c806e080094900a28080a20bac59d000004801e0804577000700807007e7e00036064bb40020082f51300010480464c17d800440800ceb005a20802a2a970c001c08000fb080042503840d00140800fd900c3c480a0af4cdc001e73869000b405f4a8002a05dc3c004e0240a8007a2fd6a402462afbf80484080032b4e78908032061bc400b801c3d4003808000951f9d6c800a080cb5900058880240810187000330804e0801993069fcc8002080892d00421080b85f50e00048080249b000c3080080800f6b041c00801e08099cb008404807e6d6f88000a083190900026480d201bff0000603ad7c003c658d1c00142096e40016080060d006648807e09e62dd00000c800c0800a851740e4801e02014800200804a7d01a098801c,
  0x8005cf00332c801c243bf400960800f290061c8811c0800cf700ee30803413132800aa08004c7003814806a0803400084678ee8005c0817429000200805808006fb0d3e30800c08006cd09f258806e47a814003a080259307fa288092167d7c0036049ee800120800c8932d73c801608006a307fae88066080472300543c80d85b19f4030208029ed01af18812608003f500acdc801c3235ec009608002ef00658880ce0381ec01ae08003d700ebe0809808001f3049390803a0800ab50acdac80020807a11008f4880040800fb30014108026097a0c00348c7894003008002230089f480de08021dd001ce0801a05134c00900802543000854805e080074b112f50802c08000c70309388046665bbc007a28abe8002e0800977001be480540596f4000e09732800c408007f7004ad0800608030b909fc548032080004f3d81a0805a03c67c03b8080b04100057c81dc248554000a,
  0xe9914000408005abdb507c802a08005fb5f5c80801208008e9080f64802c089783b00007c804c080101f0023f4800c0fd0d40026080062b003088804c081a371001bf0801408000bf1ac60880280806689000558800e0959a40036242c9000280802507004fe080080803701014230800c056a280046080b8750075fc8002080217d000a58807618210c008c082ad0100025c8102041960007808000d3561df0831e5e541c02ac0800a8b001ccc80480d4ffc0010080011508003cb01a8ed003c08004e1011b5c802a71bfe000300800017686a00808608c26d500004480463ca87800142dc8c0003a0834ea7000174802a152b680006177ec40018080006708001a3048d2d0006037050007a184dec006408024bb0055d480ce0802065012f6880720800c11045994809408012b9000e4c800232447800c4042e40012e08001fd0f78648148165b1c002c08029650095bc815c080157f08d7ac812c,
  0x80737f0022f8800e08070510007b480be08046c900c750802a080022d0065f4820a080008bb9653880b408209b7000fc080381b24d000820813ab7000714846e062fd00048088e82f00006080b0080002f08002a1439b810058146b50010808295430000c0800c9f67980044080281f010f60801208103ed00026c801212138800240800641002d10803c153bd80006179b0c0082080007f1df4488044072e8000062561840018029a340042835e40000421481800601597c8005603e4f4000451015c001e080667301531880865571940018157a14001608031270563a080380844f0f000050802a264dc4009449b9fc015208001a3a086d08006080e22d0063048082080398300180080802b270000d80351d000280800d3f057900806e080838f000de48028080ba070024fc81be40b32801fc48426003a8112d1000020800ce50306ec8018,
  0x80326f0008dc81323546f0074cdb2b280034080bb6900309080060800b29002db48036081897d000678800e495eb4001e0211a0000408cb6b100001880560800853002c5c8016c0d140000e08073c901448c8030a1401c003a08002f5080048b0096f100200230b000a808121b100014080180801807003a30800408099ad00e6e8806808014cb0200c8800a0e5fd4007808002a5012a44807a08587b3000040800415c978001a0806a7b0021648022a5da4000f008009230019208146031c64021a1b67e000488bd1f000920800f4d00f1cc833622fc0000060804bb5001c94810ecae3e80010a51fc8001808000f146ce48800e080150b004c3c801c0800071080028105b915005a0800623005280802a08026ad00e0f480da08002e3016a08800a8e2c54000e4406a8001004a178001e080000d1362e48014080013d02220480280879ea10000b4801803389400ce08002ab3f7ca88040,
  0x82c5fd00005c806001b9c4005408007f70022048004080160704533c8024273c0c00320801b23019760800a084a55d0000cc800e08ce30001e5682bc005a080006d08004cd08b70100660800a991da25c80d22b00d00004080227f00c6a8805a019f5c01c80800f0d007a7c806817c77400ac080102b4dc1b482f66dd750029a080010100fe5c8022080476f022728801e100001d080009d2a85a5001a4caea8004008001330b6718800e080128f00e564802e16b270000e0800185024d6c802e08006fb05389880181772b800420803085020ebc806804b55c000a080265300e7c0802408003f1004848802a17271c005c07a5b4004c06293400680801aa71f38748076087116d00016880080801e0b0dc1d88024982840002206591c002cd17b54002e01bdf8009608002a10a506c8018086272b000024807e08013930012908068563ea000340804a1d03cb888056080002b06ca84801c,
  0x814137002b60800cd129280046098ea400620800dfd5ac158801e0b33d400180803b1b00220c801019370400061fae2000d20808ff900b6dc802601c0d001a208018350abdec80da437318005208002090209f480140801d6900b98c85020dd028003c08042e300945080060323dc001a08010e700ad30804008973000067612ec00aa08226b7000490802e08000431298dc802c01cf1c00220217680014080025fbf3170801e08056890180d48010080161901265480f008005db0117cc801a18a4c0008e16820400aa0805107009c108006080017f8163448046244db8004208002e70065ac8126030fa80032029c9c000609b1e80054080804b003fd08082815bd4009c080a1a50002648498080570b0006cc818019302c002c0808321008b8480ac42f66c003c080003b043fbc800208007510bc848804e08013370f4ed4801209490cf000038801e,
  0x80018508003fb00a3d900280490f800860800cfb0031948024080074b182474801c02355c001e08003a90129c080ce5bcf64002a3dabd00058080ebb7000ea082780428b0011801d100002c0330c800ee080038f0fde0c81a0080ca550016ac8178080013952571480800800b5100908c81660808ec70004b08084b945e800260847c9b0000dc80de32a7c0003a513d4400142f8d84003601b038000417de10005018d1900046084767500006c804a3c06d0002a100bd4004002bddc00361ad030027c10000ad93e148803e080092507d3d4809a08e524d00001880740804789000460800c3e6ff8002e0801609000a4480c8028d2400be081d0f30002a0810e269a3c021e080a1c500e498803c0820c090001908022b580540014080007104d93c801002943c006e02e1f800468248bc001e130920001e0800e7d4bdc8c8062,
  0x805a9d00dba880060994b8100000c809008002bd080032b013b55001e08001196d2fc08044b448f8077408001eb446b708168046700004c197dd8003201bbbc001c08019b501c52480060800745069cc0803ca6a448003c0800ae50026108096173124000222d4e0003c0800e092ded08802a245684003a080074b038d60802a10050c001418c794001208047b1010f40800a0809a0f00317480180802a25008f94802403bfc4004404aa1c005a144b08015a08001bb03167481340800647292a2c801c05d00c0012031f8000841000377025e18800208008bd0cc26c80a008001b70ff9cc800c080022d023cdc801a0806d25001928803608167d7002764802e08645dd0001e084560c1df400e0c8892400240217640012cb997800f620d9ac005808d010f000084805620dd00002210000476e8e54801e0803cd102988080240815db100013880740801a870051b0803c,
  0x72fa74023038caac01680964c6f000014800408000290783cc81b826ea0c00240804159003854802804ab14011a032928002a8c2c1400960d87f80032080089b014dbc80ae080157d1454a8800408002a18d99f08006053a3c007a080263b063010805808133f70000c080660220ec0122080045d003a708018080059300a300803c0898d590000988028080025906034880080803f37012068801c08001b7032190803008fa81900003080ce08032c9027ff480300800b47159e8c807e0837ca90005f880c4022a700176792ea4002808004eb14397c802a01d8800360028ec0020c0802e850066e880400803d03005e98812e0800fa30ad99c80060800943044840803a08003b9a506b4803e028910000c0801025058a1880120ce28400586007ec002408c3e9f00002480060800cb30069f0805067057000ae0807669000434800408087a100ad4c801a01aeb8004208006bb2e732c8016,
  0x800515008370821c0b5cc8001e0a5dbc004428e46c00d00802e1f0041dc82880801085001044802001ea3c0034023acc00200848bc006c0801ead00796c800c101aa400960800aa91071a0800602795c0036081843f00162880245055a0001608002091406ac807a080103d001280801e080d5f50003f480b8024fe4002004ea84000408000c11b737480120800d21738eb8801a0800fd30559ac8070ba60e402d8565c6400f61e5d88001c528d80018209e21c002808efd400a2024a68020c102f5001c801e640001c080052f009288802c08002950112f0803008027530168508016bae5bc000603c2e8001e0f43ec0006080019100e8b080541e7578000e0a08ec00060a7c00001808052c7014cf08030081df1b000410809a08004cd004044809008b67e500002480480805bf3000384803e08008a5001e7080b2,
  0x84ca7d00016c80a608000831b1d58800893957800422f29dc0010097528b00000c800608001510ceb08800e0800dc91649bc800a080246b017898801408196b7001c4080403ddac00036080360701998c812c0804e9b001cec80507b698c002e0800af1106380800e093424002a08021d7002870801c0800935006fa8801208006230284c4803c10cdf40036080055d0c80708038426620032a0800cf70019b480c6081e71b00008082f40261c801860811ed900016c815c01f5940028080116f0ed69c8006c27cd8002a0800a3d00dfd48012080016f08002e7023101401890fd50006e3ead6c002e99aff800060800ae5001e9c80420800313042c48800cabc69000081eabe0007c080e323000b58802420c6a001e80800293210d30801819afe0004c024c18000608009ad04ab44809c0802ba50107ac800e293078003c0ae9b00010031bf00080701fb00100,
  0x858b4f00008c81381879f402c26c2508000202f86402b203a250000402c598007e89ee3c00cc04bf0c000e080067f002db8809a14e8b400a841d96c0030020e4400a20800359007cb0803039483000060802a1d00090c804a0800527039b50808e0803a5b003c3c8014070abc002a0800251006578800a0800b0394358480300800355014ba48014022c54001601ec90001a17623c007e7677e0002e0806367000b7c8030166a64003e080003d31db488046080129716a6348020d69d14001e28fc6000300800a570233c0803008a290100002080c4080137b002ad883c604ecb400200867f49000034800608003cb00c380804c0369a8002603aeec0058024c0c003e083002300013083b20d55dc00320808c47012698801e0f55940052080006b08003011604b9000805a56800a00808bff0003d880920243140018,
  0x40cb00001a080037705e69c80188c00a4001e08016330100608090019f4000dc08000bf048a38803008095ad000258802603829400de02116000720810d350051dc80d608000a35c9970800c80a408002a080102b005dcc80020802627041f608088062610008a030954000ca6e12c0036019ae8002c0b40e00010198300000608005bf13572c800c08092b90007d4807e08028bb0010208002094cccf000014805a0800565058a48801c080080505d8d0804a08e3cc00d00b771400ea092319d00001883b008001330491c883042e7e80015c045f780018080079d005178803208017a500c05c80460800f9506e418801403f680001e481b1c0088bd666c000208016eb0041508012d1ddac002e08002c5a33bf080080801e890b6d20802a0821803000214805a08018df005e78800a7c7ab4001a0800373016030800c0807fed0002c8801618e97c00b0,
  0x80637d00fa3c8022054e1000320801871000a848022080bf8d0001c8802a01c0d40086034b2800040ef0a0002a026a8400360e75a00086357c5c00546c176c01020b3f3800b802b06800120800b1500395480b4031734001208069c5001f68804e9c2b1403660800655005b20802c051268000a100002f08000532286b50012ca6110004808002330bbe008050430e20001e2b130c007808005a701766c819808015bb00aa14814e03fd380030071b98001a084b427000034800c16af4400764bccf000b008001b708002e30083b100120800d55012094800a2b2948003ed63c6400f41922f4002401c11c00080943b2500001c801c04257c00260802c870559a8807e08001df012e3c808208002510d4808819a0808e1500083c8334084dd6700009c801e0afb600018091e90002c08054190216f8803c08220f70002e08010,
  0x802fdd0a4cf480540800949001df480120800455af8ee8805a1a135400320a35d000100807a59006ab0801a08990790000d4803c080037103de2c809c82c06c0016672e4000021f5a6c004e05ed2000520800c6d0044dc8008083f761000254801e080095f0088f0800c9c4cb8000616f6fc00180800329446824801e0800de500a8a0802812d230006e08a77c009c0805b0f02b19c80368fae500162080012506c3d482460802ecd039580801c080059f0123a880180801a69000cd880203d48b800100801241015e28803608000290d4dcc80540966c7900000c804208021b507d52080bc08006d3554b8883e40800e3500dd60802a08fee400a008022870396848012080bfcf009bb8801e08161d700138c8006682ce0001e5a1c8c0060081222f000f3c806808010c900308c8022032df00024080067f0027a880245076c000a28f3f340002036518003c1751800006,
  0xa55f1300000c80420800d3f059fd08012080636d00794480025e0658000a6eef5c000e08012b5000c98800c080044300cda080540876d6f00003880100822a80048608b6800020854f5300007c802227d2c0002008006fd00ed808052323c3400201842ec00ee0802b3f01ac40806c0800b6514647880681d9c4805641eda30001e080047f0437e4807c0d1874002c841b9400160804e53008628801e08032a703303c800e0845bab00004080163d3434001251cb700050059bd0004008001f702a6908096080020b8ceaf4805c08001a300b974800608005bf00ffa080300810dcb003680800a0800827013fbc804808009eb013ca4800e081a4c10001c08028080545501f830801201f7f400481aedc4006e080043f00e1e08078c14450006408470510000d8804408146a50003a083fa080b173000a1480f80800d0300298c828c08001c100acbc804a0448d0009a080015113bccc8084,
  0x817ca1000688808808004bdd43268800208031430116fc80d00824b9f00098480e6b63ae80172108ef4016a081411f0002808022081551500320480740336bc0030088fd97000074802408070ab00034c8090022d8c0046037800000255f94c008e0801db7102ba08132086904028208000650253c8c0300218e8002408355910000908026080364d03c82c80423f8200007e08001d313361c801e0454880022080beb1000864800208000470800053057581001e0803e2300166c805e08002b30b5308805008855950000588030b7143800060880edb0000ac8034080aa35004d1c80b60810e2b005128805209d638f00000c80600800257007224802c55dca400301851c4000a7cd178006269652c00720801d71009910804e0809b7700ea4481900803f3b042a448200096ebc02740802263000dec80560824797000080800c1821f800c00248f8003008061870003e8820a0805a130010248010,
  0xdb090c00fe080155f1ba970817203a1ac028e080df3d000330805c0800ab59151b88046046a6400180804e0501761c80066a7250007a904f5400062564b0001640a754008008036e30006ac801e080026b03f3288024080496900bd8080c606cb5c007e080010700d7488004aece10001204ee94000e080163d00377080460370bc0038084d61d0001f4805e01ba3800ec08006fb02602082aa1a3d2400c008886a500006c80620801ca31c55d88066087363f00002c808806866404860c5160003608003d70180e480263f2bb8003c080085d0243b0800c02ca2800640b2170003e075ebc003012dd6c000615ae680054083104b00010080060c751c0004080f1e7000f6c802a2257c8001a87f424001e0803703048878802a080253d000efc80520cb0d0000608069e501631480360199c800120801e951278cc806e,
  0x80164f002144800a0802beb00b718806c08000170a7610802a15c414004202c8f80018a5fd68009c3a8bd001d008002696c4070804c080094d00205880122be264007208fc15d00003080242abe38005c6121f0005229ced400081e7454003a08020a10127f880660800abd04e35480180800fad4cd61c811608004ff0520c08060263c8003660807b2b0013348054080a63d000224802e0836a610000908036081b4a50000fc800208a0c73000040800408076690019f8801a080013d00edf4802408203b300017c805a32cf0800280c9888008c0806073009e2080660e32e401f20806f11000f508102080015b01e37c80040b883c002a080e17f006ed0800608004bd0105cc801e0290b800983ed3c800d00807825001d88801e08079390040ec802cba0cf400060805b87006838809a080ac9d001fec80687451b400521e1ef0008a69975c0072080020b89665880c6,
  0x8025310006188002088c6390000f4801008005cf0066b480b6080eed5001fb8800c5bbd30000c12e8e8008208045550014ac80380803367034544801c080051b01f5b48084080022d018a74803208000c70800175016b21003a0895c7b00006c81b208039ef001498803c06d49003fa080dd5300021c804e397a40000208017330a2c74801e624d00000433ea4800540800da301d7f0805a289f1400320c0b18005e029e5c0122080083f414bf881ce34c0ac019808005570035748060081add7001534801004d7cc00120800cb505ea58801221c7440090271ecc001842873c000605ca4800081e4d68002a0b01dc005eaee148006608001752d3624809001d54401280808ab30092a48048c3e9cc015609c2500102080084104174c801e080375d001ab0800a0c7cd4005a076b48006c0816da10008708048080004708000d306cc6100b60804e3d01ed64803c,
  0x80040f1566fc8002080220f000bb08016080010d04740c80069bc328000c0801f49029fa080de08000fb01317c838a0801b2f00f870821c0800a570440e8807a20ba3c00121efdc00018098470001806e4a00018080044f0035b0800c08232e7000ba8801c0838bdb000060800c0800935001e48809608005db02e6d4800817d1240030526714006604e220004612f0240138082035d00008481aacabcf00108831000001e59ed640014039334002424d84400120801445176050804808015cd0588e0801e0cefcc000cbd59a4001e292e5000240800fe92d3568801e0500bc002862778c0014742f9401927b4a300390099675f000010804808000a70db940800a08034630053dc80423ccdc8004e0803565038bd480600800233051c6c807208390c50003a8800607953c00c803a7a400040802c57000aa4800608b971d0000488060,
  0x1870e400a808001c108009590099f50120080745d00e36c81680807c070025948016080025100fea08030c46bc0003e08016af00390480242b232c000a0e1be800a20598bc0002080817f0009e080100802ff9000a808050080020998c4a0802a080022d0091b4800404ce2400300800565005b448032080161300364084120802a8b00b9ac804e080004908000717f7a01008008006493f61008016086336d000084802a081b6a10001808086080035b04cf248034080004fd332cc8020080319100582480460800b938d60c0801e0da1cc00d21a7ea003440200d800420800a3954e74c8006080018504a128801c08001150800463022111000c080034701abf8806208151610000ac804008060bb00951c80a2080103f001f50800e09de8c00a0080023308025c806608019310b1cd8803e08245ff00019c803408162a90006248042080013300e6a08030080094302ec80801a6435c400181922e40372080062b00c5a880280802cb3000e88800e0806efb003b0c804c,
  0xc0f5a0002408000490332b8801a0864d9900002c801208019970055c08028326370000608011e703f774805c0819c87000eec80302e3e7c00100802185001524803c080036d0068348038052ef402340412040076080032900fc90800811c1a0003408a6180020080006d08000c7702d4900048e11300042080166d01790480260800125080025f023ba1001045e1c0002a080224b0bda748036080027708004eb01350100540801619013ab88038332608002204c86c05820801ca30008a0802a08000970203dc801e022dd0006c067878006608006833de38480188e794c0008080116905fc5c801cd3a874005c0eb27c001c0800c89007ddc80080809ab7004c8480240801ec102b8d4803a851b08006e02045c007e08147410020608066732ea4009a6e0d6001d40816e410000d880080802d8909afd8801802aa48006c080188f00116080480c721000e20812aff0001a481d0,
  0x800fd1001998800202d71c006408d0cc006e08066e30005f0805e08000e9020e1480ae061068002408011fb10cbf0804a0d2aac001e087bd1b000020800c06dad8002808053b90003488030080006b065e688018081c8430001c88050081a08d001288804e222f7c014208016551569d880780823dfd0000a88156080a351008b4480ecd24fc400b40806b95016c2482d4024c3c00860804307000d1880040803f4101c7d080323900c4005a116848005a13c0340078240d0c004e9ae2c800cc0ab52000405ca7e00018044af0002a080135d02048480180803db5007c1480140800713002734808802321400060800ad904e40880301912f8002c08000b52358d0810608009fd0a4ae4803ca9ef24002c40270401bc01b8bc04f208138cd00045880105ecae800bad455e40012080006508000a316e301003608000f105a69c802a080009508002330c26410030,
  0x80008baea8c480100800bb7508e0c801a1a95a0005a0802a4f00346c80280d6d1c005a080149f011f588030080144d017928806e04440400400802c4100e784802a2adea8008a054cfc0048335c7c016403712c021c08000e53466c4826a081652900052080340804a7d0046c8800c1c4a60000207f5040088080de6d00092480d208005e752852880480821149001308812c08002810af2c08032b6ff9c008a036bc800541d426000040818b99000138801a0eab2c006408005a7003c8480324aa4d800045afcf0000e1f297c001002738400200800fe903f0d480360801237026578801815b8d8004c080139300228081040808a4900168881180800329250638813a0801ce100102483ca080005308000d31c77c102360803c1f00083c803a080545f0011a08026064ba4008408023ef0007cc8012081120d000758801e026354001602718000200805e0d01cdc08004,
  0x1de7b800961bb784007408ab2db00005c832a08003fd0f6500803403cac8012c0802fed000b40804a0803929000ecc80240f0cbc006402097c0012080044f05443880201aace800040801f75036b70802c080074f5dd8e8803c08ba64f00002081560800f2909f0ec80660801319001918806c7fe3b0009408005d5030df8802427ac20001e08003b9080040901218d007e0800665003f4880440806785002ae080060800f59668fec8046044928003602acfc0018080047f08004bd00a1c50050126d0c001c080098501e99c807808004b1080064d0057e5001408006df0511e4803462c31c0030080042700585c840e39ed480284081cc79000cb0800c103d18003c6f62c0000a39b1cc00d2080001f08000ad0fff190006080e78900012c80260800ce500e230800408000fb32b6c8802a081604f0003e48056165d28004008b682b0000a8805a0a830c0044080010f080015d02e00d01500859b4006004d1bc00cc,
  0x5f5f0007c792df8003c044ee002060810f3700511c81c839658c000c168ab400282a32940020128e0c00280801517044bbc8014080149f014b348060080079f10fad48010080105100c39c8108080c88f00023481880812ec9000c1c814a080465d00aaf080160842e330005348002080008b0800097054fe1004c63238800200814d790010a8801c08001b7525990804e0887cf7000024801404c55c000c080051554595c806c128f8400ac08304790001a4814c08005b3004a6c8058080002b080002f0a38cd000201c4680046080028d08005f300780d002a0800125022a58808a48d1c400420800239080071300d2c101b8d2da3001683800002cdad80c0240293680042097878d00001480160801dc50025c8801e251ea4001e2e47f0000208011a51c4adc80468d66000024080040f0252d8801208b3a400841fae14003237115800960801ef7001054806c05f2c40028282b940036,
  0x830bff0006ec804008002233a30748030080b01500173480c20800745002140800a080049d0363b48018080152501967480206c14d4003a049ba8001e0801d750014048006080766f009f00800604ba14002a08006c501ff20802408006850065e880180802d9d00ae4881d6081f97b0008e481ce0801fff00092080221d0034001801ef8400060815c1f000360800202303c004e0cf7c0000a9cdfd4003e080045500fd70803a08007b513b7ec80b6080855d010c708064080090700c55880d208013d518117c80a407cc64031e10c5e00058080026b08002bd011fd10008115fa0002e6277a4001e0800ec303ccd8801465b820002e31e3540018341a24001abc11a000e408010c9005e48809ac1854c01c405d4b4005e080bcd10007e080183bf9d0009c080058f002f8880c21a896c0012080c13700785080dc08168e3000f7880a40d46900022294084003e,
  0x8037d5000e4c800c0804787034efc802a251718001ab3b334000a081ad070000f0800c208b7800140803b2100ff708042894ea4000c8eeaf4000a080a10b005fa0805a08106eb001734802c7daf2c00421d26d0002a19f90c002e08004190056a0804a77c6cc0028080092f06170480245cdc9c0014031a54003403a854003e080025f0427d8804c09b6d00156026cdc00f262c5400120080004308002c5229701001e0800823011b84803c0885e6b00006481ea02ec98008a080380b0004bc802408000fb64b3e480bc0800d3f00cc8c83520800b151ad3008056080b1f500b83c80160800595030f48806c097470005a0800f591a058c80320b8298009a49fc2c00740b1efc001608009eb5c8f50802c080060d0279388028128a78004401abc0013e3511b4004645fa38007802983800c20813d0b00237481800803ea1006b2c82d0,
  0x81dc5f000488806480c190004a08000c508002d70d6a3d000608000df02aa30802a08000fb08001f7021525003a05eb78005408008150570c081dc024ab8026208000a308001b1058c8d002c082b1e100086c8018080035503946480224c73e800bab2a8ec006008017f51b35f4801419e604001008000c7038acc8068080900700027480360781c001440802b9700e3388094080025901e8708008617200002a08008a5001aa4806608009e30a62e0804c0359e80072af3cbc0030085bb2900012c8078055bcc00361145880126022f5c006e04e880001e0e4b840090080203300343c815c9c29bc031808001c922457c800c08004a9088f3c804275706000785b81f0000a0800095080028d0492b5001808006f7021dec8054081d2cf00080480b43bc10c003e08004ffc5e9a08040105a20003008000c708000f1046b0100128feb84002a08fd7800ba1a799c002426f31c0024,
  0x95623900001c81ae676d8801104ff85800de184d24003a08013d907ed388018c9b20800565ea204000a08012373f04f88008023bd800363100cc001c60840c008601e86800880800c0705ee4881163a2a9c028208007d3008548807c08005cf138b40800e4b176c001808009f70144dc805808002f503f78c80300801f850008c480320802141000700802a0800e270fc6ac800a080013310b73880202d9a780012081a7e50002e4801808003e5046e8c8082080013903c9008008085655b0001708010080309100bbb080060b8bcc0090300594027c09597c029c019ffc01c01a64cc003208115f10005f0802a0e80dc0042141d580064c605d0001a3a81cc006423c52c001808002ef004bcc80f208026cb0119e080400218a000aa450064002e08005570986708018080002524df808038080010702c6f080180593e00024,
  0x835b75000084806606f69000240804c79000438800809d3a8000608026050010fc801e0c36500058a055400008059ab000462da5b401d608334430006b880160800455010524803804a89c008257478800180801f4b0b5ae8801a08018df0736fc80480800ab5010324803008233c00400800971001b84806e0823135000248808e081ed210001bc8062a147b800de34c8040040151b6c00c80801bbf02fc4480c40973e2100000c80c850dcc402c203462000142a0e18000c1d5c60000c4ae53800a0040ff8001a02de24005e6c1ea80054080031300ae90800c0851079000078801434bc5000180801369368ec080e20800b150682a480660d7f70000808000490e3c608064085be4900016880c008000490398e883a20691ec008c080906d002dac801e0b1340004207dc240048080017f1df09c800a0800427061d288062,
  0x51468001208064f100125480440806d2b00094c801802cb84000a0800985547cc88008090bf47000038804c3b016000b008001a5032f80802e080be250003fc80140806c5f0021ac80040832e81000054808c3938ec01300808b1300051c80660800cfb019d7081c20802bcd000bf480f86d2ed400060368b0025c080046306bb68814c325820013e081b2d5000bd480de137ba80048081f80d000908806408059db000930800208048cd001364806a080d711000258800208f24b9000034804c674244001e0c8d60003c179088007a082cc8d00035c80340ef5bc0032080cee70005488016080283d0a089c801808001af08002a500b8150018023664003208157c30006388078bb0168001608072d900479480360800133076cb0801a12bdec007806243401620fc81800c4081e611000a8080d20801e07040404862c0802add03069480220812b7b000240802a01a874001408008510023b48034,
  0x261710001075c510000c080074b02fd48804208001e7032784808c0211b401080802b1301045c83be01e2d000020c25b3700000480060800d1f00e0208040080a4630019208062080011907f4cc807802f33c004608018d103f2a08044080f409001bb88010080049d0050b8809c22ca40008a08015c1001b3c811c080158303d244804808107a5004234812a0800449159390802638abe4004e0800083080010704aa99003c0813873000530800a050c7c003602ea70001e0848f5f00005480060800281211938811408066d10008408032083426b0002a4802e3ef580039008008bf0f4b6080482e1d900030080160700213080148eabd800462fa90c014c01ea9c03240800137080033701addd007e0800d81014ae08040040fe000b654a27c005835c574007a08012df062c50804008000670eead0803c356c28000802f8a80030080040700647880220a9a9cb00000c8018080891100471c807e,
  0x8004d50088e080540800355014a4881e8080026942b5b8c00c027a3000360806f2f0006ac80287b0b7c002408004cf834414804208028f70460c8819408010f300b8a080640824c3d00082880180800119080018501945900380801c2d0008a8805808012c10010f8800889fd280012341bb40022084fd5100003080846db3a80288080240b000c18829c080215b002a80808208000fb061e5481760bd430001208004930e928480967474c0001e0800cbb0016348034028e0c0026080085d0454d080580800e5902d5a0800808011591fd57080220ab319500000c801216da78000e6d361c004210f1a8000a03afd40054080078b01de8c8074080083fcf4aa4803a08016db055350807e1265dc0008080909b006d6c802e080059913630880ba08005fb3bb07480442215e4006608018c100bbc080360824fdd00055c802a25aa80002a1e1dbc000a080f463000198826c0f2ec0008e082cb13000a4480aa,
  0x3738600008080d4a5000f50803406f378002008019b1047618800a080463d026f9480080801c8d001dbc80421aeb80003608006bb014bb4803003afac00a2098ab0002404fef8000a08021fb00d20c801e0c92b800065d0ec4004a0800095045008814208004451155e480aa0802a6b0650e08034080cbb3000af8832a0800ac100423c81ac0802881030e4481ae080266f00be508080059f9000340800043046de8800e02755400220804a870017b88032080035f062e3c804c4d8704000608001a3c1c3208050291f80008408002cf080035902eb99005a08345e3000704804806a7cc005a6ad6800040080003b214200803e0802a730426bc801208009d9005ba080e802b4d000680812dcd000440811808c7f00350084608b00025080100802a2f065970802abf627400089872ec00040ee29c00080805639001c84801808005d500938c801c08129d90010bc823613c2800070,
  0x80098f74587c801c309abc006801ee54003c0f011c004008003b9024bac802c9bee9400ba080243d0024288016082f4470004ec80b4080024104b47480a20800a81053a30801a1c8a34000a0828d8003e08001fd0e2324801608347530002a084a4266bc8003e16346c00520aa688006207a3240016080222b0015d8805608080030015a4800c08008f90e8414809c477a9c01440805281000b4481720f1ce000204457e00042bb5d64000460df2c001402eb04000401d4b4001808021e9007fec802a0805d950004208056080010f03f73c80309acdcc001e0804717018aa8800c81484000347035d80006087125d00015c806608017f3004b00802627f7e401720800a7b00453081802fdb1006c210468c00161534e0001e0877003000054800e3dbe3800844e73c000220a3b92700000c801e9e2d400030,
  0x11c59c001c08006bb0045cc801a0e935000100814a350002d080c203c66400900812e9f000494807008019b1249bf48054086e14300009c80b40475d40026083efa10004d08096080100334062485321000029a9e900803008041cb03fde0807a1a03a4008208b81ad000018817404e3c000140805f650088a880240803eb90135b0801607d5a4002a080020904e6f0801a083022900067c80780800529003b748012080faed004408803408016cf015720804a089ba1300001c80d20b1e98001008024850008e880620802eb7002b54800cd97efc001c0219cc00420801db30af2f080f83b2c40004e064dd4001e08050470005c8802808003710c44288050080154301722880583cf4f8004801a38800fc0800c11004d40805608001a550368c814a08000c704390083ca0801b6500c84c803c040494003e091ea53000028801c08003a90753c0804808081af000690802a0830bd50008dc81e698cdf0000e,
  0x803be3000b1c807808004eb009834802608008050fdd18801c01e6f0002008008f9001bd0802a0815b0b00109c803a84d938002025bc980012083bf59000604801e08003730e01c8801e08001a308001eb0ed2ed004603c3c0000208000e5447434806a0812b6b002fe8801e0261cc0002080110b00444880522cd444000828b70c001e3545a8003a08016070840cc805a08056f3012810802408000a3348dc8803c0801b310261f0800e0e873c0064307a9400420801bd7039f1880240212a0007a080266f000664809427e82c007a08095ad009e9080acbecea8024c08e920006c86f9e806420952f7b00000c801a08058d3008ff0800c06a478000408121210001b0802c0800329048f28800c08005cf003e8080540803fad001c888012b46e8400120761b0003a0803e0900450c800208091ed0028788022676d4c008c3dfd5c0004412efc00200800b3f04162c803c,
  0x802773002adc8018080013d164a34803c02d87400604ee83400187bbb4c00402dc624005c08080bd00997480220803dc90012908014d385a80006080a75700072480360a3e50009a07673400082c653c0066138fa0001c080002b0a78c8806e0800dbd08c6a481240fa134018c08001cf044f7c8444433884000e0ad51800a0080204702a1388014074060001e2625c4001208001370800293011b0100280800851001fb0807a032a4c001201c988000a0844375000204801a08022f7000b30803cabfea80084650630001223fb6c0048080f8630001cc802a2cd9e80084245b40007805279000285c11800006122fdc000808040df00b7048024039854001857babc0034080057761434c803c080144500747c80904368fc0488083edd100007c80d2080099b4ac728828e080025f02b8ec806a0802ddf0030a88012,
  0x801085015b74800c0800683004f1c801cbbe0fc003208bf780094080004712da408084080009d01a3b8852e100035503098482660801b7f006490801c0a1bf8007808004a35df138803e083911f00007c80781206bc000c0800d8d09472c803008008db001b4c805208000ad0ab1e080720800abd0046ec80320801a7b002e88801609cb9400140804cf300105480189c4cb4001808000df080063d01186d00280803f3d001944801a080917b0002608012a51dbc002492694400780c24ae7000004805e0801ec1002958808a080045d041fdc809e02dcb80016050f64002c080762d00635c8060082124d000adc8018087a16500003480ae08065ff0003688082c82f2c01c4080059900ffdc80161184d000a80801ca5000d20802608df3a300002c842a7ce600026cc31288006a34d8d4001e0a0b1800020800be900349c801e0810c19000608806a08125cb0007d480061996680090169968001a,
  0x80127d00177080320800c73518e848046079a40002a0800de51731b4800608001b101bde08036235824006010295401dc02c4dc005a0817c5d0002c8804e0815c73000674801c08000fb08001c110737d008409e52c00200801a0502eed481722c50c8010e6a3cbc00180a3054300000c812e08ae0070000a0805e9ab3e400da08659f9000070802805832000380810fb5001b70812609ea140046415b48003c080e2f3000ae0801a06a7bc005e4ff3b000140807b710001e88070080dfa30005888008042bd800460527ac0012080201d01dbc880201e1618000a11919c003e08016cf018458817a620af403f008010a50019dc80ea08005a70029508004080a5f70006a880240800751096c60803003fcc000d8101e5000740e88580018544df800220800c61026d6c80060801163001788800210f964002803fa5c001e345378003e,
  0x80052700cc2480300801835001d1c802403dddc00780804d2f000aa4801808000ef011a84801aa8164800040804eb50031508072080119b0187148024080014b0174cc800608014d51d8f68801e0508440012080013d905bf8809e081984f001acc807208047890022a8800a08355e700048c802c040cc4001e0802ba30056b08004210f18002428000030800097a87e0100fc623ec80188080008b05576881500351680126116f4401eaa7f38800ce1ec06400a074423400b031de4c001003b754006208016d3093278802201b7d4007e080327500385880247f3590006e0802329020e8480be08000711683a880e608001332b1fa4808204b2e80036032bd40002080045d042c98801208784b1000044826e0807dbf00052880c85c34380054082e7c30001c0806001f40000b408131ed000cf8817408002bd08002f502aa9100240ba4a8001001eb88004a0d41ec0142,
  0x3831f40024080044301d4d4800a01c8900050080006508004070c55d1000409cd0800367f5ce40084,
]

theorem S0 : RSFrame.seg 52065020000000 52065020997530 0x410400000511541114110555514450515551414415555555551144555454011555555551544555551545555451555555554551455511551455515551555451551555551555555551455455555555555555555555555555551455555555555555555555451555555555555555555555555555555555455555555551555555455555555555555455555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065019991808 0x0 D0 8092 = true := by decide +kernel

theorem F : RSFrame.finOK 52065020000000 52065021000000 52065020997530 0x410400000511541114110555514450515551414415555555551144555454011555555551544555551545555451555555554551455511551455515551555451551555551555555551455455555555555555555555555555551455555555555555555555451555555555555555555555555555555555455555555551555555455555555555555455555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065020 * 1000000 ≤ n → n < 52065021 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065020000000 52065019991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065020 <= b) (hhi : b < 52065021) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065020 52065021 RSData.cov b hb hlo hhi
