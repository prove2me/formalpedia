-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065318
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:28.425675+00:00
-- url     : https://prove2.me/submissions/484f2f48-c0bf-4ff2-8d55-916f72f9a8ac

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065318. Every even n in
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
  0x86ace10001448014080187f003194801eb59a9000060807e7d004cc4801e0b90d800ba080036d00a4b4804c10be04026c8f15740012080031d02ab0080240800427009758805ab4179c0006a5fde80184080009708004bd04c231002a080064905feec8068080fd99000124804e0803e33000d108016c7a544000e09a7d8002e0802d4301470c8042080008b08a228c03c0800067116bb08558080025719fce080068832fc00560c7d08003a080065515a7dc807ebd8868002635899c0006750860008801d4900062451b4c013201faa8019c040bf0003e0c1bbc001008001c1ca7b448048031bb4000c08ec5c0092080a207000218802408004eb01ccc080241a4ed8000422ef9000300803edb000db08002081daf700115480280806971000bdc805408159010003b4801a080875b0009a08046080039700708c801808054eb000414802008000f1199eac9636,
  0x80103f0bcd7c800a08004690186f08068081fc4f00076080180800cb525ab108004022ab800800802c69000cf881cc01a8b0002aca36ec0012080635f0040388044765af0009615119c0060080be8b00173c800620ac38003a0800a3109ff5480840800c5f0957cc803c08013271300ec808a031cb003980800f1702bc60800402f9e800260800dcd12398c808235be48004a053744007e080442300eee8824608005a702953c80240fe71c000608326d700009880220801d41003fb480020796300004081fdd50004088006080a17d00ad34817a064f68007ac5713c00de0bf7b8004c080017b16920080360802ec3098a3c811499120c0066080038f99a7a080481cdb50000c85ec780038cbbda8001c0800599c1f290808cb19d2800a605fd6c01327909c800cc080122b0021908030105b1001b6080033708bc2c80bc113b64007c,
  0x8002390097cc8118080157f09270c815208002830ec4f8828e0842d8500011c81ae0802d1f0adb208008080102143b6b0801608001e7078cfc800c4ad414000e080092f013cf081440828115000ce88046b22c5400b60c6b500018080924100020080640812ca1000198800c246c600054080025f1aa408802408003f5015f90808a16dd9c00b6087a3bf0000508052d19de4001408017b90014cc81021794e000820488dc013810a2ec04fe21bf100018047ac00008c6871000064a614400900691b4006c081fb91000154801808205390005d4803a033d6801820233e4001092d1bc005615f6080012080011b080015b019755000608076df007d18802e080afbb002ae48036080121f1731c080d87ba6b00036080006d4e79d4808c065fe4004c080092f6be9148392080022300731080220d74b40326080db170001c0801210b9c4004c9595a40020,
  0x15dad8003408001cd0091b0806008022750dcdd0803e080069d09c52c80160800bb70016c880020800209373c54802828a7fc00601352f4002a42f480003c996408009608046a90013a480480cdb84003808022090011448022136158009ca47ea00014080014b034198803c0800443007e4080460e955c00366140280044165f4001482b11f0004804e06001500801f3902fb80803c6278580708035ec800063b26140062084278d00008880ac08000a301dc70800e63475c005a080005907c00080060646dc00060818fc10002f8800c08023330d8df0802a2f88dc001e080163d0500c080060797d4002208007eb006f3080182dfcc00098080315d0010908034080146b019428804208345650000e4803638ae580074548f50004008035a102f190806e3116bc004e082f21b000208804e081174f004544802e081f92100012081fa,
  0x1de90003408001a35525588014400a60000a080015d00cabc80b4080102b00641480decbd288001401de400034b1e9b80050080607300422880ee08033a100867c80749376e4005408053ef0007fc803c0c0f64000608023ad061438801e0800c776fb834801ed7a430002a0513ec000c08005d103100c800c2fe19c00f014956402a6086d61b0001a081fe0802b27026be481aa228f50007218ad5c000a0807e410001f88012080021d9481448030080766300027c802a0801d63002d008018046d1000cc080684b000498803621479401c2080276b000b28801e0805c4b008ae4801a02aea8000cb9dac0000406f828003c08007f7064440806008000fbaf1b8080aa93c22c000a08001f78a2d488086037904002e02a3f0016a17f0ec003c085e4ff00002c83f0033c5c02460803e7701ab88807e080f4bd000e448018080cf190072dc808a,
  0x17868800de082b80b00019480960fbf0000223cf6b4002c080892d0001ac801c080033b053e4480207e9ee400940800557b42db4804e089a3bb000018802c080fde5005710804608024d7007284801e370d88000c080010f0279f0802c040bf8005e08000653cd35c80a808027af029cac800e2c40b00024080210d000f28800a0801391005154805408000a308000c1084325001234d2c800240801345003f00800608176d5001f8c80083e2a2c000a0a59900066080115f00e94c80360802ce30886c8803e196784001c080042d005004803eabddf800903a6288002208017bf1765d480d20810d93000a2080200713e001b60c884c029808005cf0059dc80a208001f704fbc084b0084b5dd000060807272ae24002c0800d3d00254c802a080004729a490800607c40c0022080003d03a800800608003d144a7148018c30d14000e3b333800060802bf9000f4c801c0801ef70023f4801a,
  0x1254c8004e0ca42c007808012c1015f2c80180801a031fb7ac80640800c7705003480420833c010003c08020080fb0f000100802e702cb4001a080298f004c30801c0800f0d16ab6880060800d010dbe4c80684e11ec001c0801d9f007cec808c0778e400de0dcf70003c08003fd1439c8804609f6540084691134003805e2f4003aa34ca0009c132828000601ebf400200802acd003164803a08000a7267f7880e00800b57001648811e08007cd01b6fc806c0800fbb0269dc83ae080b6d70066a882124e25b400a8479614000a454d70006612c03c00480800de73cbfdc809208005d1027610800a023274004a071d5800960355b40052313938005a08273c500051c805003bc8c000a08000ad016fb080080807d09000340800a0800dbd0fa9d48008080081508d89c81240f7f8c00200c0a9d5000004803615f688005412398006cc,
  0x80065b005f3c80040801669012dec8008080392f0004e480ac0801d6902634c8042085ca050001e080ae080481d001b548074080051b01507c801201ebc8007e0de9ec00040da97c002a0ad160003e08144e90006ec803029ea8c05b624a1e801f40bfc30001e081fd4b00011c806a451860002a0804c0d00128480020800e8f02831880580800fd1062958802601eed4001008734bd000054800e08005ab91acf0804834aa80003408000d306a278802408000650800709043bf1004214ecec00080808a6d0083d48012080058f006a18800c0801319019100808eac6bb4007408008dd008b4c80e8080142f037a4c80d4575dc4005a2132b0002412f098003c082ecd3000050802a08018d1031e4480160d19d0000608000612506d4804e084fa090001388006081aa4100042c8006080002506e370802a15ce4c01380803b390073d4812c0802fb306c5f4813a019f4005700805b0f00cee0800c,
  0x80247d0051c0804408332fb000548803c080543b00a9c08060ce1200008e4886f4000e080c4f70002d8800608daa5b00001481200820f5f0004b4803c0815ed100178c800a0800e3b2a74d0802a080028d2082e4811008017f324748482c2215ad8000c080031304cfe0802604b4dc000608192890003f880a608002650c759c801218000114cfbd8800608001191b0d5c800603c000001e0800ab501ac348018094cd40038080023903352c80120806971000700800c10fa1802160804205035884841e32c280006e0229dc000a080146f008af080023548b400647036a400084de64c0082080047f566f70800c0816217000168805a080005340f86c8018abd17c001a0800ceb1ab580808a0a7534002ebf0bb0001203b55c00840805c0b008cf48012397bc0002608032f90040c4801208017ff015a108046080824f00d2fc804808022390567fc801e0800dff0052f88014087410001e,
  0x711368002e08047cb03dd7c801a07940801360e43e40008082a7c100034c803c080006b080007f043f5500160800e59005bf880a824235800420800f531a75c48126081e4f90002e88038080dfb500032882620800191a07064804208005575b5f0080240814fad001518803e08285a70000a4804e0800955356420801608012b319b24c828a08004eb2ba0e0811a080121f014a2c81260774e000060801fb506b3a48046080010d0fca98804e0819fbb00009c8012313008000e080025f007cb4808808001c10bfe8c80120800cb9037368802c0297e000780802cdb021050806604e4b4002281e6a0000c080010f02adc880980802635034958809c08008f923ae20805e080047f08005950034ed0026cb6fd8000a1667dc00c0081b4ff000b1c82ee0822780084081d1e3000360806e08156610003dc8030080091d07f85c8016032388027e04445c02fe0685800020080159b01e640800a08003b301467c80121479d80024,
  0x80009d060840800608007bb07388480260388180006080546d01ba3c80361639d0006001c5d000c410b0a8002cdb66100088080003b03cb40800c08ec791000018801208006f101197c802a0a42b0063e080026b16e61c8028083b3f90003fc803c400254003639ba000032081b4f70002d4803c08b27400040800fef0025a4805043f66c000408000d308001cd011de5005c081dee7000134803ca821d4005ecb64d80036080bb97004d4c8014080bd6b002284802408e44b500002c807e08026c3003ad080301a3d10000a084f3c002a080120d00f8b8808c081b9eb000850802e0f87b401680800ed1019bcc80440495c400fc0804ce7005bcc81ec80f95c004c102eac00363c922802720800df30040348028080215f08cc64820c08092ad00d65481c8690ae4000c35e8140004080551b02355c801263d24800140800d8d00c500801c08000d3014a788020,
  0x8002ab007b84803c080035b08004a9004ca5001208000fb68d600801a0807ebb0044a4801208e438000c1425b0004c08030d100223880140802a830050508004080543500517881f802f598007804c30800320804333000bbc80180800be9729bbc803a080028102742080085b33100082080147101b174807a0800fef0c01e88046084e5ad00021c800223f158012a081f3cf00029481340803eff000b8481260800ae701e34081840803635062ef88036094bcf900000c80384a3ecc00180809b6f001db4802208023f900a12880b084975801da22088c0040080a1c3007a4c80b60905f8002e20aabc007209599a70000188018080dc930011b880c00c7e48003e08406400160800137016ef080d81483e001700800d7900434081300800e3518912082460806e89001b24800601a658006ebf872c00480a018400420807f1300414880be2d66fc004a1dffc800a8080010f030f98825c,
  0x8080e10033dc805426386400300805eb700049c8004463f8c002608040db005e30800a129a7400500568ac00e20805d6700e748801409d37000b828db2001ac08093f7001ce881e00d2a2800341621200566080a39f001ad4803c033b24002203a938006e080089f0e5d0c80160800cc77b92108002083899f00059c80161000119039960802c0209980010131c88005008021350008f880580525d8000c080260505f4c08024037c0800780801b3b0017e8806e0806aa3001c34801e0809ef50001908016243aa4003e08003a908004a9005289001844fe180006053edc002e18fab0000e083053b000184805e0800e5d0011888006076bb4002c1e99c4002a08002a54359e0803a0977c79000024801e085d19f000030803e01f87403d63ad68801fa081ed0f000e5480101c70f400e40a15ef100000c806607c620003c085a7090000a88006,
  0x800f2500492c80060800053080011b0b42d10044319c5800160bec4400aa08002d7007508804804feb8006ab880cc002a08038a702d0f080840801fa5000ee8801a11136403400818dcf00236481b6082ccd50003a880200803f8b0007a8800a4a202c00140801ad700088480780807bfd0174bc803a08c73e700001880aa02117c0006514478001c3918f0003208260ad00016c812a03d15800f80800bcb4fa88881ea08003550043ec80de22b1680032080563f0258dc800a08171f50023a080200803eb9001060807e0801345072064802208003d1d49e2080200800617005920803c080016108001cf114489001c7efa50003e0816f9d000e3c804e080181d013838806c0431c000180803aa50042d081fe0b6f0c01cc080d1ff005094805408006bb03144c8086083e25d00021880a0262d28016869f1c800bc0800d033082c080220806cc700a6d480727236d8003e08063eb0044d4803607dcb00072,
  0x80abaf000dec801e9468c000d20802ddf09f744805c080047f0035d48022781320013a08001f7180c448006d848e000e204fd1c007a0213c8007008039bb005358800e0812f83003cec8156080098900d3408234080275500af88800a094b54003819adac014a7024c0025008ceda7000060804e08008dd066b348008ab7784000a035820003c08089db002e38800c08000a71d0f10802a02b80c001e1dc4c00008080025701f09082f20804e7900513c800e2edef00016763dc4009608006d9007f0880620f400c0366a99628000a7c1ea400361b9af8003008001fd0f26e8801e08058a90229d480081fb3f40028080040f004b84801a6522f8004e0802eeb00575c80fc0800c070b689c80286396e4001e08023c9023808802408006d303ac50808408008c300496881880b7e380010080430f0038b8800e3b1344001c0800f7f01515c8174,
  0x8200c30015988066080023323904480a808039790022e4800a03427800c64688f4010820e77c0134080bdbb0001ac833a08001b1099a80801408003adafa698801808000a308005ab0251a900162635ec00180810d3f0001bc800e08023590007108060080f7b10042108022370cec00440d035400180245fc004c080010f05832c81380637d4007a080890b0005d88006020e7c003a0aa418000202dd0c001c12fe340002025148007c080238f00084080c60801d4b01f8cc81fa0ad140006a20ace40018020ebc00180819c1b0004a4802008d11c700005c800a6aef48001a08030b900067c8142080217d12cd80815208284890009ec807616a370002a172014002c080621d005a04812c08006230109348334080c7750008dc800e08011ab008ca8809a08ffc4006208002c500c710800a02b50c00120825e190000a88002080078b1c7e24800c080468d0063a48010,
  0x7d6ae0001e080015d080016f00b915001608a208300004881560e76cc0090080005308000f109675d007e02649000cc08011fb0041b882ea37534c003c462d0c004c08004c10db72c80685a7d54003a08003b33f03308024658cf8002a090bd1500003c82fa08001f708008f5009361013e080056504ea5c80181bf7a4000e92dbf8000673edf400120801df5000e48807e62a6d4005408000ef06ddb4802e05ebd8003e08b831f000014800a71a9a8004a3ddf840036ab67b800b408031c700143080ca08027e305247c80da206b4801f84d6c08006608001f3080020b020445001e0801597002650807c58f12800360804bad01206c814c054874004c0801607000f3c801e0807c810023a08018079a70005602f0e4009003737c01002876ac011a0801a9300f1b08038086845f0000808226ba4464003208026b30006d0800aa4f7e4003e080004339fbc0800c,
  0x80305b0023ac800c080008b147954803e080019907b538804623937c00066c54f00024080029308003f10056e90008026ca801cc08032a707fe6080b698069c00b402960c01c60800089080043f02f041006808000650aae308058080028d0e04c0837a08016cf0058ac804845ef2c007602a5d0002a08002650800409008bbd0026a34d50005208191710001d4801a08000c501b65880880857aff00004880381ea5280022080273501a2ec805403510c006879e0d4000604a8f000160800b891175c4801e1cf098000e03f724003c100001f2a2dec80040811555001a9480900b76b4007a080cc43000188848c0ffca000dc08083dd0009a88128082f0630002d881f801d06800666ca21400a00800607014a3c80260ee550000c02217800400aec78003833fab800520a2e1c00060800503007db8800c080112d3edb4080020801a6905e91c80460800fd9016c508008,
  0xb9df0c00b450fab4005a08006f1877f80814c084a16d0000388030083d537000208800a2b59e4004e080557900820880060c5f040162083cfe9000198800e77093c007e0a25500024215068007e239ac400b405e09c02b60802ff9000b88803809a1c8002a08f4f4900004c8028a7b56c001a08005c91e28d0834c066ac80006b25a2c00547387d4000216b74000181f073001144a874801000800013195ca880500800fa1071db8800c081b529001ed080ee0810b2f0043bc801e080017538a1088044080e61b006d3080340800a8100e8f8809809a6e80028080004f2f1438803c0806da5003db080fc1b06d80044099771900001081c00800e270123908030083a8eb000090801a080042d029b6480100800503788d54801e1f3ec00068080628301001081da0803eef013fac80a22ab5480084062f9000820809e5100510c801e0826b8500021080ba,
  0x806295002538800608044bd000c54800e20f660000674240c001e1af91800340802a8b0b8fb080300801cb700099080200800df3002ad0800a08007c902ddd48026093bf0008808007cf03d1a080601973a0000206b344003c08000c52dd24480586c6e3400c00805e2d0003548080084a9e1000154804803c56c055808f07ab000014815408005ad022ca480a44043bc005e76a2f8002008e66a70000288058046f9800b0037778006c08018c10048208114add938000c08003550555a0809a080118d19a0c4801a08033a30087c8803c0800191018880800a08009c70146f4802a096a329000018803c01e1200096080e48f006bdc80120805fcf00f4b080320419740004032f7c00386c693400a212e23002680802c3500552080060fc90c005427de84003608001010444c08174707e08020c080083300fd4080401455c000080800bcb008ed0800a,
  0xbf5c44005002bb0400de08581ff0000508004080015d0800463029149006e68d8bc000a6d2738001808018ad00406880867f0dd400100801a87005d24808608026cb00e0f0807e0804d8100758c801608052c3004a888050080004f08001154fb3e90352080023b00927c80020841a0007809149c500001080ac7f9548000839d108006408036ad0018c0806e0800f671b4da4800608003050066888004081ddd1000930831408c781100002880300dba18000a0800397038ba480180802a5f012774800243a38000280800a61005b50803c9273d8000808004d5046888801e0abd64000c080491f003314804605d79800420816f6f00021c80906fde6c007eaec3d8002a08063710010148002080a5610004f0804008441850001b0800e1e5ee400d208019ed00ceb080e80802e0700084082de08021350037c48330a82fcc002208014750077a0802408001f308004c100964900ce080115901e3d481120803ee10296e880a8,
  0x808f71000a80814008020b1053e0080600800d870038c080220806f17000d2c8044080022d090c04804608001cd007ff8807202085c006e8a9278001008000ad08003b303ee6903c0787ff800180801feb0b6838804208007cf00873c8044096024900001c8028057b1c002c07778c00b4b4ec8c000c3aaabc004e689de8000602708c00ea01e3b8000605f48c002407a8cc005456d6c4002e08831c50000908086c335a400d81153e4031008007f730f84c80560801d5d0f3ad880220802a89001254801a0801f6702d770801c1f6338002a0801093007884805608120a90012e88094081c5130001b081e209b566f0000148328b6bbcc000608002e303141080120803bb7031d34801492f384000a0feaf000980c5140004e0fbbac003a0a09b0000808001a52b36a0802e08000e51446fc80383619240108138d6c00880800f2506642c81d4,
  0x8021b500f9b08022080010d1727f4801e08012af0073b0805408003379d5bb88014080594b009940801808012cd0030d0802811a540033654b22c01bc0807dcb012d14800264cdc80012080a6bb00209c807817cc2c000627ba88001e08085d5001a0c8036080125300aab08066080151f11f06c8034080181d0018cc812008000b301719c80203f89ec005a0801f51000d1880060689140048080214903442c81449863d4009a0800bf500a830817c0800d3f0033e8800a03b73c002ab03010000e0801c990113848028080122b0159cc8044080013d86adac80341e7c2c0050080644f0089fc8090019f1c05280841f95000484800a08006833ccab0808456ac4800301e9b58002c0812973001bb080120800107020ddc801c0881e7d000024805a080036d4c1520803c0800823008f588006080919d0012cc801a08016d90030e88004140160001a0800b4700206c8172080075700fd9881f4080011903cfa08070,
  0x80158301b920800a081624001a059428001e08023590ee6e48036080013908006b900daf1001e7e4c3c004c0480fc00600fa1ac00240240cc001e0809eb30058988080026d880036080004908002f5084b150082cc1ab8008a13ce3c001201d910004a3ee2bc00880c8dcc011413503c019a057a70024a08002f90062ac805419998c00080804831008c2c802e07984800320801df5000db480ba080006b0384d08054080007f1a50d8811408001e71a27e082b0080d94f000c00808408060d900361880060801a0303e5bc802634eda0003408006235af6188018b3f4a8000e0800e2f0011ec8078090157900004c801608001af9e09d08026082a5e70001e48042080040708004a900b001009a84540c00c8151d54002a080008308001c91a9ed9001208029ab004d54802a080e1610032508154080062f0a147882460b1a5c005a080055100655880440811bc9001400807208019970012648006,
  0x101b7000a808001a3251b00802e0d521c003808005650071d4800a0825a2d000d20806e08005ab016c9c808e0fe6b8006c08008ddb2af70801208001fd009744803e080003d194bf0800c0249880048083d0c3000098805815e4a8050a0800a579bcacc82d646678801746bc970000202d554000ac30378002008223af000358803008041bf0018f8806a080024b39f9248038d55abc00060800283070a0880540800c9101640080460800577b745fc806e2f97f800241026b0000a0801b7f0008348014080b609000c44802a021dc0006c0807b9b0036388004053ee0000e2f6a64009aa9a49000620801fb5001144805e050fd0000808001610e7a00801e965aac0070080050902d75c805608084e300287881c20838e6f00010486ae026728002a0803e1d00070480420809ebd009680802e068f7c001e08368800265170cc001c080075100eed48002,
  0x80013d00ee4c80160913200014080d0bd0002a8802a080120d0026e4803c08000173a03e4803c0809e1700040c804824411400ba0800eed0aeb5080300804177000530804c05bf08015801ddb8004c08009052b54b0802601e8cc00521bde000152080033700d024806609cd3000f61d43040208080098f00e40c80bc080772d00070c805e08001eb03d3e0805001b5c00048b61b900022080aa4d00144c801a085cecf0000f880c60eca14007608003a9010a4080a808029870144f0809c08001d308002f5008929001a1cbbb4008e176c2800440993e0008208038ff00099c8026026b90001e0800c070878cc80341340ac004a08256b7000658801008563d5000078811a14112c005a0839edd000090810408178ed00111880c008007db024ed884b008036d10162c8806a34dc94006c62fe14001808010f30555e480020be198003c08046b1004730805e024f3c0002,
  0x9d44c008608005090111a0801e1d7044026808142c90000fc8096080060702fce88026104bdc00880b49fc0162532d880074cd41e0002282f25401d608030b900ca7082e0080a6c100dd10802a53532c002609a930005e17607c001409e95c0048080082704c24c80a00800815019a94804e08000c70800869014d01001e08028ed001a64805a08003ad1469708044080010d067b88806c851170003608e1b400343739ec005404a814001402cb4c00040801607000cfc80800800f0b071584805a3aceb0001808008a50376608028080023b00add08038080044f0307a081fe08002e300e07480400800ef901db2c801e08012470443588092426e5400580d7b7402960418e803bed5777c019208040bd05287880020805ced001b14800a08009d94ac190801e0800d3d7e111c801202f0d0001219d8ec0042080fc79002dd88008080094fae68d88006,
  0x805dc1004d948002810d8800100a0e78002c0445a000945e30080020182ae8001208003e5035da48040757dac003805e1b4001208a27f7000080801e29fc3c003417451c00140970b7300001480180801ec5047e6c805e08006f70abf78807408003ad007a60815a08052ff00099c83ce080027707e5f082e008023ef00069080200d69d000602f9d70003c0860f7d0000588028080b07b0049c8801e1800013120a44802008002bd09831480ea8f6f4800d808008230051b88054080136d018820802210a0ac0054187ee40042080065308007cf0028b1000e6419cc002e08001fd3ccca88006080094320dc848068d37a64001e08003770057e0802208004cd2a92f480740807faf000284801008034e103af748018080375d053e2c802a0814fe7000ff080c608014a1001404801e0806c5f000e28803c02b710000608361d90005c480360800277080044f008089001e080155f0c945c80b40802a2500ef648024,
  0x298110006e023cd4003004148c00060800cbb7d9f988036080123100326c800619cc70000c2f2538004608004e100b4b480c60818f25000360806008004d50476a0815008000651d22c08030041b2000201451e0003c6aa7e8004608f2a1d00003c802c12680c00186ef71400547d293c0024081500100040480ae080047f090b3880120815f850001f485b8033a1c003c0b1de400224699080054082087900009080a80800151080068300d981004808013ed021d50801243a724000808ea0c002e0764a0006212097c0012080014b028e88800c08013370102e08078883c7000100803517040710802a0817c59000564802a16b8e800e40802795041820800808003c70a549080220386dc003cb14a4c0038c7d3d400700800ec300998481ac080009d0e370482080807a5f00386481e00570fc0024d2414c04560837e050005888006,
  0x82e75900042481a80801bd91b5b7480320b13b8001ec275d400220800191019a8880360805453035b44801e025590003c9192a80024361e90003826d9800024953e18001603c9e4010408000a308000bf30a6f501d493ea7c052c0bddec00360800fe90561d8807a08c2dbf00008c802a03bb1001562c11dc004c0801f7b00a2e4803c093babd00003c800c0802e9d002cf4800cb2614c001208003c7c078c0806008004250bc580800608152f3002604801a091640003a0a950c300000c805a080189b022f088006080040f01dd9c800e080338300049080101353f0006802780000247f8478001269c34400f00801ec1002b94802e090683b000048810e0802513000a4480920802add095d98803a02562c01ce08008f50634c886d20824c1f00092480140819bad00233c80340804bbf00801c800808009fd001c348018080067f005b348036537dd8002a0801acf00b84c8022,
  0x88ccf50000248024080094f13c89c80141ed9e40052142d1001a0ad0bf0007008001eb279b1083726696240012080003b08000b529aa6900500823207000e38827a13c59c011404bfb400204466bc0010d221e400b40801aff0010ec80de080031d08003fd00c649000ea5e92400545b216c0018090fbe3000034801008057c500039c802a08030df029d6080020802d490b6174802408013f9000f2c806608000d302d98880540801df515e6208006a79f54002a080628d0004408028338370011a08113950005c480b00800fef287abc815c080009504d93c81362b198800d29f615c01ec08006a106adc4831e080013302100080020b921c001c0818431000a5c8014169c64007e080221b020920803c0800d0f027788809c080285d000d7080180800bcb007dc0801c2818f80020080299b0017a8801c0800511002bb0800208af8c001caaaeac00020835a77000290808208001c901928481a0,
  0xccfc000b603c9c4034206587002b0069b10002448d1e8002408038c505f16080260800edb00197c80640bf9c401520800fa3001a68802a0820f230005bc8030080040700463c804837509400e208027a7006120801e0800d2d010f44806008004430171cc80266bc8b8002403c1d00034080a83b0037c88050042478003c04c6d00058080d54900012080240801e89150138801208de455000024808008117df0000dc801604b798001a026ac400a008007e1002874808c08008710f0a94816e01a660029208013df00e54482c68d9e50005259feec00060804ffd00078080087e703000360814ecf00128c819603c8280054080142f009b70803804d5c0001ec7d5240010148b84003c08003cb00444c8018081707700063c802c0800d69002aa4806a055770000673875c006e0824629000428809021fe48002a080395b01255c80b8,
  0x8106001a605200c004808a5b6b00001c80360307a800de08006bb04b9748102080023b1b4da8806a080017f96a20c83982e478c000a08001cd007ec0808c0a8aa800100800c110173b880088781b800160800259167844802a1e2f88005c074ec0004c627bb8003e14090c00280800cb509318c81823f1c2800104056a8008608066cd01ee44823e08011470091b0806c0511f8001801edc80014080015d01f0008010080004f08001851ba261001e0808911000654801e087c325000078805c0806859004eb080e4473d580160123ac801f4080008b03fc4083042138e800fe07699c0016080037301db50802c7aa2c8000608aa3400d0238f44000208000df04328880542f3a2000122089540064769554001e080223901b858801408040df00431080c011ed90001c0802f41017fb8806c02c8800072080009505a02480ae,
  0xd80f00090c81e7000740803551007b28801008000bf4ea728803270dbcc00780c8ec4005e0800373da9088802c080501d02578080600808a4f0001c0811e040074003e0804be3043258801055a74800060302f4003c0249fc0030034794004450e36c004880188400c608001f7848aa0818a2093ac02f4080115901359c806c020ed4000c08034370004ec80020804bf7005590804224c3bc00820804a89000b88806e0800f0b0a79fc802803713400146aa38400a203a57000ac08a1d8500004880440800a610e35d0802a0812deb00021480280eea4c00440804fcf0024f4805426383c0004080041b10cac4807e08305050001f880609ead68003208013bb37c90480a8054a34000608001b1080021d0307890012020fb4003a08004072f328080ea080243d00a46480ea080046306cdc8805c025ee0002a2d509c0042251c180034,
  0x2741700062082791f0003c481b40d167c001a52925000d2080541300050c80061be900001e08001510879ec80be05bab80338c52898001ca750e0002a34d8bc005a08c83d1000018805a0805a5b00e91c800807c2bc004e07bf98001e1a615c003a091038300001881320893287000054800e080040f00a9188006080024119b62c8018030ab4000408130ff001bfc80e408003cb2c7a2c807a080be270002788066080c3e3000344825c3a610402fa04a5b000140801813019e38807608005c9338ebc80cc089ceb300002480260d43c8004008019790fbf588036080011b0854c4800e030f50007e05132c007253c6b0007e0503bc00363e2388003c03d490001c0832953000078800e083bab30000bc80540802f090031dc814e65578800668d0a44015008000830800871024415003229b0a80508196278001a082b5170004fc800a,
  0x8012cd001e2c8052080097103bc4081080805e07005fd0808a063504001408013ed0773a480287a27dc00560254c8048c08000bf080061f012ce1002408038e1000ea8800c07580000580801837041a90810a080028d08002d7019275001c0cea3c009c0a6974015ebbe89000d2092cb4005e080055d0081f08026080166f0242d4809448db6c00420d0518003008015c50bf1d880208075d80096080c22f00037480400505ec00a480c6e400ac08005b3002a5480069b76c0009808012b90048b080760801c45008f34804e9eabb8009808a246f00002880820849369000294834808002e30881948036080009d056148801e5fbd340008070bec006608003970f01c080600b8600002a078224000a0800aa901b0d880da11bd2c002201c560001a4b373c001c12ba0c0020041dd400a80800aab24a4fc822002c6ac000c05ea64001e,
  0x80468d008c7c815c0811dad0000e480260800ae5009178802a0804ad5036bfc803a0801c130097e0800e122b240024ce5fcc002a02bbb8001c0557d0000e0cb447700000480120447100064141cd801160805b67025e7c800a0800ef907555881103071a80294080069d0045a08382080008308000c5235d350012080082900316880429f5d3c00440800e1734ac5c80708842ec00d20803c97007278804208006a337e72c80720802275000d80800e1d79c400340807beb0005dc80300c03cc00d811edac000e36305000340801bd900c378804e1a3bbc000608000a31cf8c08006080002f627924800208098e30070708034410808000e85276400064a0de00036080a8c100016c809a08051a301ed80800608007cf00612c80ec77b91c001855f5ec00480c4e14000408004cf007584807e7924f802461b2c94003e0e7d30000a0800649002a9c802c,
  0x801ae30008f082ac08551ab000038808409bd3f10000108046019a34012208d33b1000020807216bb3c000a080015b080035b0219790074600a00004c080226700976880481245d80012080038b1482b4802a0b4c60001e355614000c02cd8400180809c110012e48066080080f00375080481f0380001a0809deb00bf9c80fa080149f0036788162353e2c01a01783ac0064080119b01f7dc8218081638100025c8094080722f001c8c800217033000280800239056760808a08009d9007a7c80da061dc800840806703007b10802407089800066f12640054081a1b9000a4c80040809ab700f6e4801e080131900243080a2919e3c019404c214000604e48800042c7690006804dc800012080013300bfa4805850718c005a0800e6b6a516880e00805083007e0880160908ac05940801b6b005a24801a08107a10001f080220841c4b00009c80300803cf10068c48090,
  0x25d5ec0056081f7cb0003e0803c080020b0074088018079378002839c5e8000c08022ed0c2df080080807a0f003dc080160801b2500564c80420800aed075d50803c08001b702e8d88036340fec00366335400018080b00500aa70800806a180003c5ef5380028039be8001222a16c002a0803c6502bd40805a080035901acac800855eea400881c58dc004212f22802b4081bfe5000080853e08001b70a1e74804e1279f800248cb920008408000ef018ee8800e6f7eec001e08015c10025c0806a080016f00b8ec80120800cf704e858809c080384b00927080064d6dcc003001a8bc0066080004303b448800c0803f670006c0803203e2e4004e60c340000408006cd0b6d18801a14d1c40018374da4001008007c91cbe348026080422900bb28803421ed00000e080013d19bcc4802e2df7f8000ea52d1c005843926c0056,
  0x8073df006d94808a08003a96fd948801806d9a800400d0f68002a2a6a5c003e0800175212318802e0829d4002c08004c71e838c806a0c90c0044c9f5d68002a0800c2f2129ec801e2d6158000431c35000a47f1948028c080046308ff70810e080940100021c800e080622101125880c4080606500447080687735a000220767ac002c08c21bf0000a4804c08002bd063a8c802c0a82440012085ad37000050801e5b4f8c004e03a8980004080399501ad90800208001b10c16b4807e080038b20edb08034040848001e06a7dc001e210030001e08119230011c48008085caf10002bc806c5bda8c00340800a750023dc804a0801b6b07c210802419d908012c06559003a2080091d3d985c8016100004724468081460e0ad403e41a842c0004964cbc005a0da3d00020080008308000b33400d1000a08008ad10e744804434843c0004,
  0x4f09b4002e1e6b40003c0800355018e58800c0802e0d000870817ad920fc001a0800af32572d88004078c0000c24617940058080022d006edc80960c17a0008ab43d8c003e031f10012416f0c800120800d2b18333c800867c07c00546388e4010008034630007ec80c208004cf00654882b2312a3c01e60866f4d0000388034080035f01e870801e08002ef00fc6c801e0800ac11d28d880025f5d3c0010080058124ccfc8002080aee9006c70804608004e100bf7c804e12aa28001418e1e002a41423f80026080181301bd1c808a1892c8004008004d550e6f8800613e714003e082b69f0008b080102c31f001f808007c9990d20811a08002330a5c3c827c08000c73c5eec8014080068512a534804e09e3b00034080040f00acf8801808c481d000018800e0802ba304571c802e080013704dbe08008080017b0c0a70801208aa46700008c80360801a890014808012,
  0x23e0b00096080d369005d84802c080060d00cfa4803a08b9e3f000018812e080902300083c818c080664d004fc482ee0800c9d0044988022080bf39003aa4808a622fb000260da00c001c0800a85bf013c801804d304000c0800f6b009f6c80300980ac000808001fd0135c4802250b290003008005fb00e730801208023ad0050dc80900af50c004e08201b30005d0802a0800cf700413480060800e570a07d080120800aed01f70480060283e000180800a490023d080500829995000710802e21795c0032080099b004b1080d608003d70e22e48014080793f0119e4819e07b280001c0800427026c28801e72aca4002cc9a69c007802e67c0186bd20f801bc08020b91225408394166a58005a080626500096c800e032c480010448cf800180800fd30017588032083b0ef00020c8096448288000408219230004e0801417862800460800ce500167480120800bb951cb8880b6,
  0xad11d8003c1616e0001e0803fdd0016fc81840800dd545e1fc8050063044028c0b469c01a0080010d080015d0a742d00180800d3d0dbcc4805a06044000786afaf000fa08002c5711c3c8074080ecad0033f480040e7a5c001808007b501eb34800c0289ec000810a53c000c02cc2c00180db8cc00900800e5703deac8016080006d6b1480801e12528c017052e51400cc08027550a781c8070080033b12038480aa8d2e8800ee080028d038d3c801e4b7c80001e08059f50051fc80301aa5f403fe0802b33003aa8830ad6fb3c00140690dc0022aa8d28001a082420900008c801c0801319003b64802008045f5007b34801c05883c005a0805e2d007d70807408005d10188388004062220001808079670003f0813208002a5373974803e080024b08004090214d100184e0760022e08088ed003a9481567301d800540801871001bb0801608020ab0600cc805a,
  0x8001390620fc80540800071132df4800a82a0d000082aa400000644644c001809673400120800095080011503bba1000402a9d80006030bc4018608003c704c680802c082059300131880183ae2f8003c1bfe800042296e3c024c0dbe8c002a0801147022af08108080003d08f80080ca6af3740008080006b080013d2de175000c0b188c005a08669fd0000508160080059901bbd080120fca44002006d6c4026408039eb00971c8046252408004e08aadd700006c805c08048b900164c80120800a61002ea080780ffb30001060b910001e69636c00de080004308002c505e129005a08080d7001a7c80de55d2680074133f40000605282c00ee0415f80002080079f00755c80b208001df23751080780801da5033f008056b14bc400540803f3d0091e4807008032ed01b714809074493c002a0832c0500007881fe0800aa9010914806e08006b9167d808054,
  0x8009852692988002080205f0045bc80100806817001824800208013c323ada0802e0805b1f00036c802408000ef080043f04449d00ae0392a00068080033700a27083b808da04b000060841412ef28001408027d10040f080dc0803c01000a68800e03e3e4000c55082c000413902c0002094f489000028801803f208001e08060cd00df3c804608000430c7fe080545bedc8000608079ab0012cc802608053b9016f60800a14a3e4001a08011a500951880540cae70001e08621f500002c808405ce34001008002f5085ee48032080000d08007bb1defe9003a0264cc00360823e2b0000a88092470a4c002205b260065a78800400ae2531d0000608001d302cc64807434ba2400124176f80024080402b000770800639643400061964c8005414e8b000e208004eb295af480c008009350044dc8014148cc400dc0801a2d0c23f4801408299f30002a48024afaa340048,
  0x804c6100095c830a08017b307611081d608b7fb3000014802ac0b230004279b0dc004007941c00260800af11b10c0804e050c0c00228e87e001a00802da9004ca08018080e6b70057b080e884bee001760809787002a4c803c0808621015164808808440a100051c800e9f22d0000a0bab4c0068041c0c001c09a59c007211b59000ea080103f00686480020801849005488800aa26da4000e0800c0b023b28802e32f604001839309c00381a1b5c00ae04a890001c85a298002a52b324006c3f2ea4060e0595d0007e17ecf4009c080184d01d89c81aa6a0a1800280806bbf0053e8809808155d5000ae880100802b4f019ba8801e080145900ac74806808000ad01bf1480160445b00068541a8000100800e7d068d6080061285a400a4082a40300078480a6080019901f2c0801808003290b0bb080ce02bd2c0016,
  0xeb8d4000c080b5870041bc805203459000540800d0f10b7f8803208133c70015ac804c09c5c4008a0a3b7800382b87b8001608003477ffc74801e0804f87000f00805a2cb884000c08011fb011ba48042087049300003082120429c4001638df6000080804e170010f080881cd4c001be02ad3c029808082cf012fe4800e20576800347610100072081d011001a4c802408008a50176c48008080238f000e4480401b4044001e2d940800600800b65045c48808c0800013080002bb6ccc14004ab0288012e08171b90007b48004c813b400180fb30400060801021004ae880501a2c88007e0830ce50009f4806008a41df000064800c0800a9fafdb54802e080a111008298801e080048b0504fc803c080621d00075c80180810e1700018c8096080058f5372288030080bd67000f78802605d70c00101b83c400240809f2300281480a80808041000714807808001af065c9480e0,
  0x80481d00f230809a07802400ea404da8009c08004810033308044023f68001205116c00481e720400301df20402da2a8fa0039272712400180816f1f00055480160376e0000808d413700007080b80800c0b00f660806008046b10421e0806e025924000c01c26400341190c4001ac4b89000520b502c004406d42400c03be624004e0e0918000a080016f036294802aae0f6000e08b0a20002e065f7c00180800abd5c14d48036069978000c080048b012b10803c197e6800181976b80014080fbc3002540812a04d43c004e08a390019480a788003c7714300036062ccc000a08029e3048ff0846404b908022e10a554003608048f7000c20800439c9d80002094304000a33f180002a0801b7300225c807e06f990007e08014a108844c8074,
  0x800d870049448002080023303fea880360801223001e748316080083f021ae080ae080066509cf3c805ace6f10003c0658c8006821492800e8080569b004cf880860808f6900499c802a061af8005e0494dc0030080334100051c80620810763000488803a2d215400022b4a8000360830ec001e080e5370002c88004080b8af001290803e080413b0544ac800c125aa400060285b0000ab56554004ab419180034080a2d1000a2081d60868ae9000044823e080021d30d8a883720803cdd006054804a0810003003b80803c0809f77001e38800a154494001816c41c00240801a0305e38c80080800565010f0c80060800115012260805413c44800700804a5d0004c8801a08124cf00076c80ea08259210000b0804c080028d08002f50084a900f00800097080018d062e09003e0945940046080006708001b73bdcf1000c080092f00565880320800a6398ca048022ca1af0000e0800e090825c480486b333c00ba,
  0x816a2d00009c804e08000e96dbd68809c083a9d9000270801808017a512f72080300800b518f8a4080300b96a0009060a740018e3ec204005a285190012408024d700ec58806c08000b508002770ab9f10090030bd000080a58e0012c256148010608003cb005ea480500d063c00d0080206500df74800c094998d00000c800e080086901d5e88016080006d08000b30534e5009e058be0001805c27004ce086f8690000348016615228000e88cf3c000c8c3f84001808034630057ac801c04566c000608087770018c080b602c45c00be0808d8500c558804e0817929001a94800c080006505ee84801e08000d382cd28809834cce801320883f8d00013c80ac0800239019f14802031d324003a0b2cc8003c08001c101f3b0806604a6c4006c053bec00125e41a800ae0800125080014b2f36dd00060801f9d0024608054080023b01657880240803e0f007110804206f6540018,
  0x805a7f01ae088024081381f0001b0803808000b50209e0803a5d7e0c00a416c004002e5d346800140800a9700ec608306134e240094080082900963c805a05020800180801039004ed88012080179f08598c807a01cc9000460800c0b0089dc806808025b107fa5480a6161538006e08071c9000284800a39b5c8009229e7e400a808096a100031c8052080020902c4c0801e08003ad00db248020080283f0112cc800a0800d2b0038d0800c08000970800167054f1900501d958800220830dd90002ac805c0a20ca5000014805e080035f009e4082d8dc2250002808016e101a4c084ee4c69ac0090080048b06245c801608027b300c73880a4075ef000b231410c003c11d1440026080011ba02e688004080016f0f6960801a201b9c005421aed40010080009560b01c80620801619000b608052080002b12e1fc801208001f30d1b988002130b14008a083b4df000400802a083cfc0004,
  0x3a79a400041285bc0054080134300915c8030028f14005408009a30113c480060bd33000140801073002b48801808000f122719880060ba52c00289d326c004e0800ab5040800803e0801723001c0c802a0996dcb000010807e020fcc00542980dc00be0569d000deadedf4009202ac10007808069df014b40803407c00800b671d88401840802519008a54834a165cd0009a2988b401b84bc28c00060295a00012080028100b9a48012082227d0000c8801e0803277006694813608012370096f0801e085e6310000b480c803929c0016080135d008e688048d29d680056080011b08002cf0255450046081c6f700087083d411bef8003a0802ed3018534805008dd45900002c805e08000a3080019127457900020b29dc000a0fb1600024423df8000e08002bd67883c80e208007d30ee36880daa404f402e601d53801f43ac690001c,
  0x800097080046901e80900108f9d48000e080694900286c80160806785013950807237f1c4008407fb8400080f30c4008e08203350009d8801403881000400830803000150801416b1a801d408f7c2500004081020816d3300010480640fd3a4006c080285d01ab2c8020083d53d0001cc8040080e339002a548042080062f0bca4881200808edb0004f8809802762803601a9f68005a0c62ec0028037524002411b9bc004e08005d1005ac0806e0837e2500023c8106080021d06d7b880360ccc0c0062263318002e108684003c07ccec00b40800455080064d003565003207a408007008002cf0134e8805a080199315d4ac802a0841ce700036080443a8ba8005a0333ec01f2080045d87f400801008009590134a0803617f25c002ac8d2a0005007e680005e08012730047ac80143efad4070208004e11329e880040cd89000060800233329c648038,
  0x82c31b000bb8803204782404ba2b4850001e11c04c001429309c00460813d81000b40802608047fb00067480061a10e802eec970e400040cad94003e080756b012ea8803408005cf045c6080060335ac002a1ec6c0008002434000280ad3d0030e01d1dc000a0800151016440802008003c70854008084082dc01000128813080005800b6087c6fd00006480300dcfac001008058f90076ec80120800b9b0026588008080adf3001f188016082711300006c809c01e9e4002a184d40003e23e76c03340ab18c00560806187001750800408921d9000048800608141550000e4803c0e216400d208127fd002100802c5a5888001c08005e7012ed0826611f80c0072080074b003c40836608219f100061c80d8080152b003184803a08018eb122f708012050424000e0801c2b0e63b0800a7fedd4003608093550008d0802a080836f0014648002,
  0x80298700099c8318083471b00063c801a08098cf0005d8809c0802ac50031708022c4f4340336100006d10ffe0800e0632e40010169e3c008c0a8afc01a201dc2800242f2bc000b00807019000820800c08001b708003b30197d90034492ae0002c080043f01ba1880103d65480050046e2800540911995000020802208000291c28f484b28914b8002e1da4d4002608025e102d310800c06402800fa080087100ef4c806208008230d7c00804608005fb00582c80e0085bcd500003480580800ac010e08050d5018ee8808c08004a9147ad0803408471610004c8801a08006b9005dbc800c0800e5d016594800c01df540016695958004208000e515cbc4821608b518017008013ff00612880060810a330003c48082080035b01a17880aa073aa400a21ad6a000160806bbd001f1480620800581018650805402bd98007c0800a1f0acb90801a56819c00400804dcf015474802a,
  0x12cca4000a826b78008a025c74008004b7f40016081013b00043880320c5404001c36a644014608001c10fed2081081de8100208080013d02cb8080cc08118a900013880300800c6d0aea3880d2080003b0833c48026bdbf680018082a7df0000f88024080393d0009e0832e03f56401e6082158002008006cd003cc88034080c1010001b0800207919c0060082c61b000334805e093db0001a6246ac001605be30004e022e0c002a08000c101488080800ca58000c605464400ac49d0040020081ca15000e2c801e0801ad5015fa0803c405028049236a1fc000608000b3044c38801804d098003a080001f201354803c1150bc003008022b70074ac8018081cdc3000ef4802408004d59e211c807e0bb7b800148dcfa000600350200094586cc800140993ab300001080460d6a64008c024e5c0160,
  0x2129000a6080ae6100083480200806e9501aa348016080221b0bc41880380b4c0801c6081ab550001bc804208095cf000348802a03450c01a455fb9c00fc01a06404c208001390e6ac080380813b95000d90801005fc70003c024558000808b0e80060080bf39000958801e148fe4004201d3c800180807705000568800c0802e25013420802a1e1f6c00240800d6900745c800601a5a800b40804ffd0007f080040acf380020278be8001c0801727017fd08020080004f08000e5043f31009008024cb0043f0806c0800dc900c5188070080e969001ae880ba0800eb900387c81580802467000b8c80f608008bd002a08800a080073700dc14803208010fd007d508018bfc000005808006d9039c3080a2080063d0030cc814a0807f4b00d30880b055647803c41ef9f000e60807321008c5c80180ef9a400d6029088000208012973cefe480065563d800dc9afce00002,
  0xc3b04001209fb700060461fd0003608013d9001efc802a3e175000fe080055701b78483880802fdb0028a480900800397037464803c12ac74000c1f5c24004e0800af10387d880bc262780003614e7bc003008000e91b08a4801038709c000e0800047185848804e080033500d0348016047eb0005a88be940002031c780088080006d1191a8802a23a06c002408024cd03b37c803608001bb044760800c0819e7d0000a8809e09875c001c01ef3c002a08002f5510000805a04022400c0080021d009e64815c08016ed0105b48026080039700fed880a80800e5d002488863c080020b00cb0080304431e00066080240b004e2c8082080762d019830800614ccc400441ddf5c00ae80e820007606cc3c000e199568000ac6c09c002c3464fc002208046d500169880b415d5c00030080049d010c20803008c1000038,
  0x9b0b0900001480ee08000bf08001df01df4100d208043b5010aac820c4882b402621a664000da08013c30026d480220800edb0038e880122f370c0024082490b00066c801a92ecd800360801345136664800a882d98003c0808f9f0003f0803e1a17c4000417add4007408007c375b78c800c0801d230870d480fa08073c1005f8881c408007130140b0810802fea0006608002b303ebac803abf75a0003e14f9ec004e653e18000a01a79c009c038244002c08013f3000c2c80a618caf80128100001da17728806c080012509307083e806c7e0003808031030053f0802e083adc5000474801808178c0006b4d9080032d50494000408011591efabc80a8430914007ea5d26000500800ce500d8808034080051b0ad0e8800e02b60c0004b71e54002a08023090023a0811603b5fc00cc0db91401d40810f7900017c805a0803fdd001b808046,
  0x80002f0800065166e0100420800649007e548012080fc970052c8801e080244101df9480360800407030ff0812808000250be8a0819c08001df0d4b98801e38f0f4002a08002cf00e118806e1f6264002823bca40078080d08500015c810a083f1550001488024026620001008000b384120080360800bfb008b2c8008080363700603480520800abd01caa080180800ed50074d0803c080026b00847880cc0895c33000060801e021a7400801a7aac00b8080113900593481c254e6d00026094c0c002412a24c00f6080004908006c504e97102f40800e59147b488370515658002608001fd1e2a64801608002e300d6b0804e0581f4004a080896300e180800613e02c000a08090df00d320802429c6e800187a305800201480e8000a080e0530006cc807a087ea3d000020806a08000a7080028d03d765007e080013d1bf27080aa08001d300a39c803a0806661014bf8803205ba5c00e40db8e400ea05ef7800f6,
  0x1b664000408007790193bc801208004431ed2788018080247f000cd880720805a0d00309c805404533c0014080307900928c801e080d375002a9880c4023c10000c9d8d9803d8110a18003608041bf019164805a35fda80032080503f00038c802a0a82500004080075500826880120822e7900015c8014091a79900002c801e082c0bd000620802e20badc007e08e6c3b000048807804234800a80801cb70008b88038086f13900014880900df358016e02f30c02ac106d2c002e0800d3d02a2b8804208012d10098ac8032942c40002408012972381d8801c08004810408c081140c6a3801220800bb700e3ec812c15f934007c08758a70000fc80560801e2f01d19880040804f910196b0802a0330cc00ae08000e50176a0802c121fe801aa0b6e6c00045c1fe400420268c8006c08000d304ce308008166e800016898a4c001408a20b900002c8016,
  0x800d038a4d80801c0536b800aa0c06b83000004809ca2f88400ca0800a97003c78801208042850059dc808c05633c02d430a2cc018e4af1c800300805e9f0074a88016085805d0000b4807a08000a706c98880e408022850adb60841807329000500809053004270802227dfd4001ac962f8000a080413f002d6c805a31b570002a06d86c00263ec8700018080eb6f000800801e5d775c00769951d800020c6eca3000004801608000e90b46d8804216470c0062080024b00e320801008001f300c9c080b008039a7003b608118498f9000620ca7dcd00000480dc080501b00c44480b008080a500061c810c080046900624c827e0800359012ac080e412b618001627ac2c003009210c000208061b50004d880946ff0c0003e080022308004ff0169cd029408002f9188e5480480800a8baf42dc8096081f16f0008e08016083cb3f00006c8008080085d00a1fc80300803dbb05ab2c8030,
  0x18b188001e08a159d00001c80060800b150023c0804063da40002c4ab1d8006c195f50002a08010af28de3c805a0dc14801a2095a2400180a69ec0014032e6402046f22b4018a080e5a3004770827e0807735008834800c080396b005a4c802e08014bd1bf120805008006f13ec740803a88cddc001e0800fb3011f70802008004938428d0801c0809f2f005238801406f41000540ab2c3d00000880dcccd470006c0859c9b000078807808005578f176880aa4acf2c003a08001cf00c780802c080043f546418804808002930589e8836c0206c000f0080335b0366a08228055c1000b2084838b00003c800e08000fb6031308028080006108000890dadc1003608045410018848048080003b08cfdc80120809851001920800c2a811800a21d40e400200800bb982b2cc8022a679400014085148009a0819e40060208d04002a08002e7016170802608011c300268c8042,
  0x6d04640062b53f18008497ecb0007e080438d048fbc82164b56f800b2162c9c024e08485f500005880160db8f4001a0800f4d0067488028674e68002c080037308003a101e981003a15b8a40030080002f0951b480120802e2500793881bc0800b032fd5d083ae73734c004408000c7027dc4801e099370006c082a8150001b880483260d800105f08380056645a0c00540819ec50000f4800a08016f90459008038472e50006008005cb0326908064082beb900034881ee0803707047204800608003d700a96080400846225000060802608023950451ac80700800d4f0b7e4c80120800fd315783080b6080072700cfdc8030799e340076317b08001e1000013348744808c084980100010482140804ac30021b482fa080032b00b148804e057d44000608004fd0cb880804a080025f0ac8bc801e080007f080044f08b7f1004e0800161220f24800a0801ca5035700808c0800bb7002198801246d39c001e,
  0x834f8d0004b0800808001af05ca2080425676a4005808007e1024ffc80660800fa14af8e0800606cb4c000e083ec35000158801e0828e0d000e5c804208134290007a8806c0800ed10621e0809c32cd0800d608013c300e5d481be0801eef09824083840804c7f0038c8807e0801529017534803a01c2a8003c08009e35b7910802a080017500c6fc805a086afe10001688050080243d021c288064080229f01ffe08020a8da20002408017ff037b5880280803d1b00fcd880f2080010f080016708906d00b40800955036bb4802808023a70022ec801804ea2c00260a4e533000010802e031f5c006008000b30ac41c806c02693402e401f90c04a48aa26400342335a4000808013d500894480280806cc700369c80120800185049380802c06dce800704095a800080800ec3056918801608003c70262bc803c0827abd0000cc803c440fc400a4080103907267c805e08002c5224a188024117cf0001a0a98ac0190,
  0x80055d107d9080260f39ac008408005b30ce41480a8041f0c0010080087100d2fc808090c43400e404261c00be08008db0d1cb8800e183d9c004c01cdf4000e1037480036082bbc008e08023dd0022b080860dbc1401dace8f300040044850012008002950800347006271001802a3c00018080b303000c90807a080064d592b94808a08039af062b2880700822147000348829c03aaf00298070d40000c14fcb8000e0800455007d74805a0813d1d00113880180c10b8000c7504f0002831ee400038080033b35f930802208017330686c480c6c7a70000420a4d13900000c800207c8f8001c4e42c000020fc1ac00d6675690003c046ab8022e0800bdd01eb64817c151ebc008ebe2978000e08026ad000e2c800a0811767000c1880f20553ac00649848c4003e0e44f00190082f1eb0003308120,
  0x3b064001e080015d080059900e4a9000c5f4c90004808390d90000c0800613a06400020453d000de0e3204000a08f3a000b608025bd016f648076080228500838881500800db745f4f8806808204850001d8829e0806f1f00bafc82be71c8e0002c080024b09bae8809008002b31d7118806c1f06d000280804045000b40803e0802a9d06e38c80460c7c08003e0801c45032d14804c080018501b774802010bc2c000a0ecaf000443c7378002a083260500055c807e084c06f000268804c0802ce90b92e0808c6f2e78005a022dcc00220cebb0003e080018d03dd9c81ae0c3258005083d128007c0503a0002608345c5000044819624ea1804620804223000924804a08000e30304f0800a4d1d8c00541326b400720b09d0012202d4f4000a01e2b800660d31ac002c01f3e4001e08468cd000038800408016690142b08030,
  0x80011900dec082fc0800d03156e08802a08cbb400040800347009bac800c080132d00576c8078a48ecc009008079b7011dcc8116080405d000688815401b1500242080018508001cd016c9d0046040920002a098c9a7000024801a036818007858cfe80054448240002a0807f3d004fcc803a080321d02c418806c028e6000260b9045d000004804208061c70002b0801c080acbd000378804808002cf080037100feb90050080038fd3be788004081ffa5000ba0801a19156c00400c977400020804ccd0008988226080005906318c81389ae18c0032080c6b90022588006080033d00a82c80240800409005bc486c60800c9500351880ca081439500021c800e11ab68001808009ef065758802208004ff1095e48026080a0fd000d48804008c358000e4f6cf4002e080903b00ad40800608003ad0302648012179bb0002ac6f804013408006790103b4802a04f600009606fdc4000a080003d080038b0c8641004e,
  0x8006b923eb788044023a80008814c97000a408065b901b218837c080003504ab50802cc57a5800101dad08000e08011ab050054800a0800c25007f38807801a32801dc080b32d000aa0812a0ca2fc00b60e07e000d0a51c80001a01c34c001804b0ac007e047d20009655ce14003c32ebc400ea0801e2b0027b8800471df60006c0802c810c1368807204e5f4000658540800620810217002174802202fe5000120800557010284802a26548800de14a264018e081dad7000080809c08022b70054c88052080826f000dd48080080050900337482c2080e159000c60806c08407800060801a2d002e14806827bc9c000c038ca4003006107c008a080043f06c8e0819c081c97f0000d88012027c54002a6eca900006125cc4006e6d43c801ec08018850011308004032ce8002452b2a00030,
  0x8082df00b44c80e4024f4c00b208000612b3590808416d08800ba08007db09b7b480b608016af028e38809a08f8bc01d04d2a0c00220803b7b009f3080f2089282500001c80ae0809d27000c50845c0b8b58001c0800b15001da0800808008e10081b08030080159b0957108052080011bb22474801e08110830002d0800e019c5400880803a310008ac80300807fc300180c80061864f80008080094f1c5418804c0800abd001a7080320800ce308b7ec80341e585c00f00800bcf001734803c11ee3c000e08006d309c170835202937c003c081556f0006848006080018d00aa28802c08000b5080010d02f391001e080015d0225bc801c08016550615cc8038b9dd6c00462de0a000660803761003b4c8012080122b11bb308078080014b9f7ec0806808004a30e6710820a055394022c0800eef0db4d4809608020890039a8800c6d134000d80808095006210800e558524001208009d94c8dd0801e0802e39044e948046,
  0x8001cf01c67480fc080df6900024c80aa8973c80060081600f0003b88082027834001e08000bf61ea0882ca0811ec900177c818ea55de8022808001df11f7f880be080007f08006a301e63d0002089331d00003880c40801733070cb0801e08000df0673a480200804e3700a2048024971e0c001e08012b9003ef0802a037244005e08005d52812e080060815ef90003fc800e0800b930589d8800608fd2fd000014802208103270012a8802407fda000d20801a8703f264800201ea8801b606d484001608124cf000f60807808025b1005c10800c2b14a8001a080006d08005d1024acd00a8080f7cf0001dc81380805e7500b324812608555350000b88310021078000606a10400a408051cb01fe948046082150f0002b8803e0801127001bbc804e1cb680003683191400160800eed00af98804e080025f019704804e0800bc33b23b0800c0801511030f78809c36f360003c025ae8000c08006f702dff0802008001852fd010802a,
  0x802c0901538480080800463099304802a080f8210044308096020f1400fa8d9ab0004408628610000c880340addc0017408000f10d6788800608013370029f480681cdfb40058080001f08001af3bd985002a080039700d9c880560ae4ac00360800fe904a7208036080eac700561482be05ac0801b00803bd705aa18805208029830181ec803008006df5e9dc48042080018d15db3082900800f6b2f8b7081c8080b82b0028a0801c080051735bd88803c31adf000780a8cc0000601c29c004e0871f800620863aa500010480a2367730003a080005313ae5c800e1b0400000a3c195c004a26f9d8002809153430000188084742200002a3fecac000608010a32242e080180800e27017fd080fc081f51f0003d8801a080018500b20c800cb1e32c001c06e7e4003c0294b4005461e8f4005a08003cb3d48e0804408006b902d748802a0801a51001294803a08007cf0da85080c6,
  0x278c0c00285bb80400060802e390006a880900645d80002579d4c001c0805053009d5c805408024b50006b4803c0802735027e948066091b1ed000030801e05d294006008001af1b9234803c080051707533c8020071bf4003a08001cd934c9880180984d8008008008690929d88060088f5730000f8802e0edb6400420800e4b0e0088801808029bf02bd5880600801d87007e18800201bf8c001c08014990b84ac804e24a0b0000e2a80cc000c08008530aaccc805a08008bd3ddaf8800408019b5004980805408012231d3f2880fc080013914652080960801a052003ac83b008098e30054ac827a08009d93281a0800608036d10046ec803e0800ffd00b108807004654800d21eb9c4011006974c00040806ee30094a4802c08075eb009214803a4999e0006e080044502ed9c8004080013d080076100f2dd00324cc98800120811ce9000784801008002dd0080c4801a08000c5080042d01bc21006a0801bd10a779c800c,
  0x8000fb08160c801a0800c310eeac0803408058f90003a880149148f0000625aa8c0078082aa570001ac802416f70c004608009e3001e60806203c07c006004a8c40022080e08f005bc8807401dd10002808ce16b00006080601c5d20025e0802c41004fec80de086bf80056056cec000408741e30000cc80060801e01001008807a0802ccb066bfc802a187ee00070080556700084080680808735007a5080180437c000d00800eb96f07208062090a6b9000034806608021fb0264d080be6a46f4008c061ae4003a13678801b004a808004808a139b0000188212b8b50c008408153b900065c815c0805b1f004c3c80ac03d38c00ec18000119223f4801808103a30002cc800408021b500aa94801e0800049b622f080b4080ad45000198804203a134001a08000bf0800185047451000a080073726c5148014348d3400520800239080025f06d5f10146080243d00476c81680316f404b0,
  0x8064430003cc803c1701fc005a232cf8001e080050b003c0c8012080279d00766880260801079001e14808271c2f8005a08000e508002cf023eed00eab524b0029a08002ef080047f017e4500b60803497010c30800c0808285000da8800408002bd31fd1080321b81bc005a0558f8001e01d8fc011a0815f3d0002f8814e0800f531f9734824c0801f75001cec80020808edb0012b0800612de14000c5de08c00240f9c340060082159b00010c802405878c001c764e74006607fc38009e08006d3002f9c802a08006410027388016080015104f92c804813bf6c0038217d5c0048c7a0cc003c232b4c000a039a2002b80805c2f013110827608049730003b480b006ac94000a08001a531f410801201a814001408002870c043480600277fc00540f819402440806bff018cfc82a834bb6c004208000832e844080040349980024a8bd90007e,
  0x8070870106108058080008b210fc080500801271437ce0803a22409400320807a5f0111688004080062b282240817c0824b9b000098800a080025901ccd48032073e5000340800ffb01126880123f94440020065e7c002e07f5a8002a080025f56bb3c80660800871001ea88102146124005c08018a7029d8c803042718401421b09480056080b74700a424817a08043bd003da886364e544c00c008184a90003ac802809180c0012d14c18000e0800fef0e7aac8028713e4400083752e4000a098aa8002a08004bd085a4c802008025730013ac80120689e000521006d40044024afc005a08150b9000740801c048dc8006c081b80300171080ec058508000402d5d000420800b1b0021e4806201edd800e40813a41003d4080660800f6b00b3e4822c0800d03037b8483b002d6c4000c3c6e0c0006080025108007d3006ba9001c0807e2f00b1608006,
  0x80022d49e57080600801a69229b308014081cbd9000088805a0292e40024021fac00223d12c8009c080392900cd5080140804c790012e8804608006410057e481b239ee1801e6080033b08003d701a7ad01f20804045000508800a1517ac004a08000d3023fc0804c534348002a1b1b24002a058f8000325c19a4018408003e5d6dea4813a0f4ee0001c08042dd003948802a080e7d7000264804402729c002e081542b00027080143b69f80018080ef95000d18800c084b3b5000440803006c5e0003c227d680010499e78006e1db0cc00061416a000223ce4cc0084080157d01a3c4821e0dfcb8057001a4f8001c085f3bd00024080200801cb50a0400800a0801ebb0135b4803c05f10c000e02e3780090080076d04bc8880ca1708ec003c0805da3015114801808008f902643c800c04e174003e088124b000128801c0800a9301b9908020,
  0x19c13000dc0805e750003d880240c363000f60435e4006e0801b6b0029688030c5a5380150080049d0136b880ee0807f6d00314480e655d0000012080020900de94801e01ac20002a0802a2f02bd84808e9d4370000e08058150019fc800ab4f600000e15a18c01fe0805dfd000878813c3d4d900128c21d60006002c92000040845f95000108801a08174550001548004705a2c0024080c145003624813a080041b0075e080a80800989609e90807683bf4400207a0d1c008208016db03a0e0805a09429c00240800c5f01dab4800c08997c00321ab558009a0268bc011c60325c02e6081fa6b0000f082240800e4b003d48800a080a12900453c800227fbf002460a50c40006269b2800280bffe8000c082a5b90002d080369a57440012929c40003c080064d396198806e05aa54001208007cd01e208801c,
  0xd64a58004c0804b1301a0d0804e0800ab5052e9c808c03e174000a08089ff0001c8806c0800071078a50801864746000366733a40374107bdc003a08ccf49000078802608065a5024404833008311f90004ac8102080493d004888811808000610456d880742a2a7000b808c5e000500236800046153d74003e5c4db8000a080064d00cc6c801a080028100aaf080040ca428001eb31624001a080094f709298804e19f43c001e080085d003d60804ca78368001802bed800ba0c4344001e08001b100c49880d80805b0f022038809e080074b1ba6048016d3fb30000e3e2e740022080009d016950800c0805ffb0103388626080ef2f0002cc80060800c8900c580805246b3cc002aaf1ef80080a91df8001c080178d0022b08032084291300035c801603abc000140800f4d00339880120802c35021584805a080029334954080406f5c400068,
  0x8000a708003d7050f41008008006495374408030080021d08002c501f5e10040080002b08000831af821003808029f3001f90800408001990273d8801227137400620803e8101360084600801613000b4081200800233080025f01b901004a023edc0024084f1f90001ac801e0803cb5000658800c080696b01a8108066080a8a90003ec824a189ab000020808acb0001cc813008059030005ac8108080269b06d47c8018080063d00302480120802b130610f88062dac23c00100ad22c004aa6457000480370a0008e80fbbc005c079894006cd58d14000a080079f1abf20805c08002bd25b998801c08000a708001d3234f31023003ac3001980801237022a6081200801e49000ce0837c08001c913c428804a08208cf0002548010080bed90035ac801408008592b9db4801819cbbc004608003fb0471f0807e08024df000ec4800208003d108004c7006e91001008344c3000090807828db8000380800ac118bf908006c49c1c005e08002ab0126a88030080121f01e0a880b0,
  0x462904003c0769e4006c08005e70074ec805e0800cf70129608062081059d0001cc801e086964d0000a0804008813a1000120802405ce68000c75f000004e1fae8c0078404c6400a40802e0305e71480d6082b7dd000a80812607df0400f00803eff00f11480c00801ecb00d044804e0800cbb017448807808018b300d69880060fed3c001408000fb3a009480244e92840060080035925cde480180801bd7002cbc805a0806d25005fa880120800599080079d00410d00302c6dac00040800cb51bcd2c801a08002a502a32880780800e1d086e4880a80803bd1000a588232080024b63368482a20800815009e80800480a7f8002008003f500b79880160954c4f00000c80320801a170980d8802808039bf04771881824340140010080042d0ac05c80743ebebc005e080003d08000650d3cb1009e080028d00823480a008000d308000e304dcad02c4080bee70005dc809e080532300157080061cf0dc001c080048b49ece4804476910c0022,
  0x6781c00060808861001468802e08030a903b64c807808331310000548038080031307df3c800a080378d0004388026c5863c00cc06ce3c03702152a40006a5e058001408533c50001a0803c0ca778002a08017cb000fdc80ca0823437000300808408058ff01ddd8801a08134ff003b74811268a8a00060056d6000201a7220036c4027880006242b6c005404f1bc0054083a14d0001ac80061958e000100820801000540801e372c840044080c6130071a4807601a4f0000c0800355081be880620803b5f01502c810c12042c00660815bff000870801201a844004a080109d0045088024081c6370018d08040080707501e090806e080015b11a61482ec080010d0df7dc805c0553f401e60c02f802a408005bf00759080060c37bc0066080033b01b318803008020ed008ef88084047670009e923efc002a0832107000100805808031910024908032,
  0x8001b7648ed08008cae920003c99638800520800eb1108a74800c082e8af00014480240800edb04b66c807a4894f0000c080130700248880480801253020c1881ea08056ff012c9c81460840f801620801ef7076cfc8126424298009c08b5735000020801008010fd001a408030b34d20002a0819d21000564806c08001c100aca4800208064150004108048023c600052479a54008a4d4af8006e15a2dc004c080af570005c480c201fb70000a02d42c004240fcc8002436b130021604968c002a08012b913b2d0810808191e100210083c01dc2800062080042502802480120b1f58001e08004e108004eb002fbd001e08041ef0029e08084080d033004708801209c76c3000014801c08001a503068480360810a0f00015080021fcb1c005408063ef018ecc80160801fd3006b5881e217434c015a08000f101a10081b80802e93003670807c08d99c100004880203fb9c80012,
  0x8005990029ac80604ff1640032553c000054265588004208001a50cc484803c08228ef00080c801208035510036f8801008030ef0068e88012080005317925c806c08001a3117b648008c13a3c0018080028300edf4801608c281b00009080ae08215f50000e4801808001018d816c828808007ed0693fc8258080fb470008348300080018508001eb10abd500022ce520002a064afc0006080e0d7001300802a0808ba3000794802a01aa38000608016930307f4803c080169700245c816e072c5800c4431f70002678a10c000ac76e30000608675290001bc801a0839ae5000230807203cd9c0024082d49300026c801201ca80004608017270047dc815008564fb0000548092081e029000370807008000c5080010f02caf100ec082135b000e688018080097701ae48804c08000bf08001af014bb1018208a4bc900001c808808006a39aa7cc81ce08001f31d2800805c0ba23800b208003df038de480aa0801c4b0cfd30804e07dc440262,
  0x8008230046a48044080a7e30003dc801208002f90064a08072080115900172480ea08015b50029f880cc08001d313f37080420916ac004808016072654bc8264080908b001d6c830022aac4008a0857abd0002e080ac080077301c188809808001910255c8816e0800655082f84802284c5e800421206cc00667de2180018bee048000808026d502a9f8802a1b7fcc009a5934600006080e43b0012cc803c0e09c40032518f7800640800115055770807e863364004e08008a509d488801408005bf05a8f080160800517024504800ed4dab8001c080035f0167708096309e340042170b80009008006d334b4208030081f039000f0080a214c394002a046a58007408000590800067411681000a3054e402de7ccb70050e08008210f339c801478df240010119514004a0810549000b4880340951f0011c08009550483e880c436579000200999100016,
  0x80102b001dfc817245e1c0003c69af08001447bca0002802ceb00068084351d000080804e0809041001d9c826408102fd00046c82ec02c22c00440685ac00480ccf7400581c527c00a2023c580048025d88002a081a47f00009c80068e99c8000e02c644001c080008b08000e505856d001e03a938005a4bde3c002005af94017852416c0096081f6cd000bb881ac0803eff004d9080480251c000121a5a8c00780800a49008a4c80409b883c005a8236c800f00801a89001008802a08007271bb3648032088c89f0000e083d008004bd8d2340801e3e06ac002a082b4e3000390801e08171df0000fc801aa843c0004608002a501577480b4046a0400200800557009cf4803a3a01e80018080024b1de4e8806e1f2154007e08068450010d0802408008f5049ce8806408005030583808006080024127a4ac800c3a890c0048,
  0xa969f8000e8e4bfc004e08003e500c170801eac3b7c00de1ff8e801900808b0d001ff880de0a983c0012080080f002ef8807a080349700cb448064a1ff3400da5a0238031608012b900225c80b6ad64d0001e18f79c005e08014b7005688802c0801df512df00804e066a6c0058080010108003df0146ad001a0800a3d006580809a080202900732c80e607dd80007e92738c00121b50e0003408007db011298800606d4ac0086c71da00024687518002804bf7801580b616430000088004038eb000720813a030001ec8032080386f001088808801f908009c080100300ed0080420803c01000ec480e00803a150473cc82d40f9d5c01fa0891bfb000020810022632000020800d854e16f4804827eb7c000a0803b9f03a03880420800a610e2af4801e05e218002a711e04001a069a7000d6080f0d90041c480441b7844006c,
  0xecfa0006201f1e4013808009a9021b848070081942f00023480800bb054004e08004eb064910808a087722b00011c82760800815007cd0802206f63c02a84ab75c010c080060700ff3c80c00807277003ec4801a2ef1b0018a361cd4001a080562f0010d8802a336bd400182f9b7c00100802ba30bd89480326c8cc000280800067a54a10807a083b3d70000c48058080958f00380480140531ec003a08000b5080014b036091003e059c5400340299c400843d608c001208080db0004e08006bd744c001a01cee0000618a63c00340802eeb0005ac804808001d300b1b481280800c07009f4c821c080089b003ee480540800647115c04802e0491100054080020b015d98805408000a70800167083d01005a080009580a144801e1e6c90004a034afc001c14391c00ccc9e28c00780279cc016e08003d711ac608054080103f4d722880140808341001c308004,
  0x1bfcf00048081a2310011a0808c08049d30432e882080800f17012648856a04f34400309b2f8c00a2a11a80006c2536c800500807d590062688084080f6cb001400800408005e70c5b388012080169f002934800812230c003408043a9025cbc802a025b180054080264b02a7e0802c06a0e8003c03f170005a0803c97000d948024080158f0521bc80843acec40036032360001c02512800b05bb628001e0c8894000a41ebd800a408026b301bfb080127ea8ec001e05d8900016082a073000bac809e080775f0020a881240800047080006b0c65a102ba080166f0018ec8048610f7c005208003fb2577a881341f643001c008000f1482790802008002ef180c708024080317f073948800a08018d9001494813808009c70412bc801e0803c4f02b0988030069798006e154484009cba508c001e2733380004088710000e084aee1000044800a,
  0x87682f0000fc857623da2000f208193b5000344801c0a6fa4006c02e31400560f3b00009a0802a8b00752480146163ac006a0e2a70001a43691c003c071aac00160825d89000288806206700c0070080766900032480084ec33400c00800f4300c374800601f22800060b1a7c000608004b10096a0802204b4a4000e080636d006c40806404ae68001e722484001803d7f4002acc1a8802a809e8eb50000088636c57f8c003608008e9012cb080221d31e400501dc614007e080038f009c5080040801a6907f098803208108ad00073c80120800f670afd20801e0712dc001c03fb1c00b6080008306b6c08016080074f05b3bc800614596800427acbec00540ccf3c000609ea30004208000890921e4800c1e7cbc00304aa2f401020a88700048253140003c35ea58000c,
  0x80365302b2a88254080280700097080041d61d8002c062db00012080112d04793c802808000fb08001370c321d002aa91838000c080026900fbd0804e08002ab031464803e0801849006aa8805a03923c0028431634003804964c003c8509e40046080327b002b20803608001f7007d1c800e60a6d800240804855032f30801208023f300e75c808a080260f08b1c88118081f4bd00034881707c5778004008c59805a28a3d54001c0aa00dd00000c80620848a250002088016080101f00a5cc80420849141000378803c08001cd08001eb0164a1006e07eb14003404fac4005a0800f7f1019b880180801741001548808c080213503aba080040801229004cf8800e72df0c002a080085f0a127880120802cff00ba34801e4b0038010e090364006a214758000e0fae0400a00800eef0091a4800c087cb67000054800e080197900582880520bc8a400320803143000500807808130910002308142,
  0x80010d00e994802608005650088608058080006b08000fb0456f1002a77bb3c00de080290301c62080380f1db000220c0804000e21103002141d7888003c0801fff03615080120808a5b000a2c80182d1bcc00d4031ab40060080368b00184c823a058340001c08004ff032ad88066180002538511c806808087c5004a3c804008008695272d480240801da5001bfc80687194740024080151105ec6482ca0acd5bd0000088174080031d08006fd008891008208024af03eae4800e08003fb0bc7d080240800095032d988016b4e5bc0002022738007c0800ddb33f30080060331ec006c15cdec007e080075503a1a080de035a8400784c1364000e5191e80006021034000c0803ca701c66c800a0800fd9002be08066080062f00372c80620818f0001c0801c550151088036080bef3000c24807e08001670e7bd0805408001a346f6f8800e080079d29e30482440838f8900054c803c08029470127d4850a,
  0x30af34003a0a29d8008661c784004e080002510450080220800b150018b4805008d246d000034801e081be00094019e4800020a198400542a8bac000408000e901434c8420082320100008484e208000c7a4f000808212aefc0048080002b1043ac8018083604001a1000043080004903bd09003c08000710a4c908034ac9758006e080096b01599480060807a2d000f408006257e3c00a00b031c007208273ef000ed080321e760400040835b730000cc804401b4f4000c08014e7001f3c801c325c4400e402dc8400420800f53443280802c085ff1500003880100232c80044117c80001e0852740028082a7c04ce08000c101f848800808002ab0793d88066030284003a28e1c80134080198105a160820408ce989000088806c080043f3efb40806a182ebc00fe084dd670001f080345aa51800740800551ae88a0809650cb840004,
  0x13358000ca0802cb700441c806033a25400f61aa2400404c77cf8001e08001c107028c804c04d42400740bcefc007c2235fc000208010f106ba80800a132234003208016090dc16880040800191192600806c2383c8001a07913c004208530510000708010080a72d0011d0805001abd0006404e8b8017008118fd000c288220688758002a01eb4c00440822da500016c80122f56480076080c64f00393c8092110048001e0800305013f84803602cdb0004808000e908c780803002a8600048082282f0001908004082d39b0002e8801ebc0604015e0903c33000010843c08000c7191538801e080aa15002fdc8002059e480082079dc4002a2d8580006e08197e10002a4806a0801f49002730815004a7f000564a78240004080064d003aec800e0817b850011e080340800e5d15af68802a0c12cc003c0858fe10000848008,
  0x12202c00f00807dad000ecc809c08f3be900001c82880802ee704570c80281518fc001e734070002414afd8000c87267000020bc324001c0454d4002c08007f7008e848012082f7490001d880280206b800121a9e7400180805cd100138c801e08016ed006438807208111fb00014480d80a0494001e080004705989880a4082a7e100074080100977a00630082588b0005408014080269b09537880420800bf50079fc8010080013318f45c808a48be200182059b9c006c15b55400d020ec5c005a360ab000202b603000842abd98008a0890ea50000d480289d8dec001a08070cf0027d0808808001250126c080129173f4002078c00400300e62dc002a23dc880006080016f080035f01e35d00400801727009edc806c234fe40182022ac000480800fd1012250802a034c3c0078023354000a082b02100058881ac,
  0x1952a80034080135d0e85908030c62af0003202c72c005a290b5800a80ab7539000008801e0800b2d0d7a94805a086171b000158821c50f7a000f606797c010202699003f008025f70068b080be0827cad0000b4800e04a618002e0800233042dec807202191800c609b9640024083d53700024c802a0800265026250801e080006713d01c802a078a80001e080086900255c8084178134001826925c0006654c0000445ef598001208008e900b3ec801c08058d300342c80ae1bfb40000c06ab18006808001f70752a88034080042505f73080260800f4f00221c81600806da500a08c80180fcccc0050048b8c001208001150248f0800a08312710001d4805a3582d8006c0801b831c8db080440801867008a2882ca08001e70089a480fcd00d6c003adae398004808000350800287113e9900543d5d50002a080582b00641481b8080064d0d2e7480e4,
  0x8018b900f7f8802c08020ff078c7080100865c710000f0802008004cf0057b0809605940400160d3a8800680d28c801009954180014080b58d0005c0800608002cf080032b018f4d007699ed18002aa976940018c2637c000608009899d7e98800e08007bb0077bc80640803745016fd4801e080070900793880600807bf100106880441327900004080ef2f0002e8803c080e22b005c70800c0804045017b98802608e13c100001c80ca4eefb800361442dc004208104cb000888801e06a29c00c60284a003c03c2d6001a633b324001e080401b015728801808acbe90000688048080178d00cc88801c102ba00084080cf0b000258809608002e3c8364c805c1a916400ca01f62001da08003738924648072080132704f428803c080273700a11080387c352000360801979019dcc800650ca88000602c23400e2cb1fd8000e084d28100007c804002175c0002,
  0x800eb1001528802801d208000e08020ab004f34801e080166d253c10802a081c98700053c804e01fba000700a8480001e02c9ac0080a7563c001052efb4000e0800aab002b788016136a640036080346d00df508072aaae64004a082f9d500009883fc4800002d3bb06c00c960b98002824b9e8003c0801567253b608006080017b080022300981d00500801c8d07af44803a08154ab000600800c08036ad06df38800c08003050800407005d31003c0840243000048808a080078b00911480a208001af33570084e80585d00016080085d052f448044bf26dc000608000c508001392054f100100800107123810803613721400ea08013f302fd3080200801f99047ef0802208004a32de2748012cd0e180014080029300df40800c0e6fd8004008021a10157c8801a8bb4b4000a08001a508002e702fd610038081396f00217080520c9e340326040d0003d80ce210002a083bf59000094811226b5180048,
  0x850f1b0001e0802a08fdddd000024803e25ac30003a080230300aac4815e11b6a0003408000170d9ea8802c0862399000160801e0800265020714805e11af78062457d3e0015cd62a08005c059570004204d1d4002a080243d000688804c043b00005c0805c4b003bd8801208023630fc1e4801e0801127005f48806607ab34001208016e50662788018042cf8000c136610000aa5144c007403974c009008004eb01ad44800a08004cf198d80801e080012500dd34802461c7f4009e08033fd001dc0800401ebe8001465a910002a685d3c004e0800b9b003260801e0811b6f0001fc802e5d253800200800a31015ab880b4080035f1cbce080280800755062f7080d4021988019c080038f0da79080600800481005cd0816a0800445c8985480e209c6d2d000018801a08131dd0005cc801e05b358002408007cfd101a081300983400284080009d08001a30557190060,
  0x80001d290fb88102080059900ed5480e6176938000401abe00066080199300126c805a0733e000da0814f4500145c81a408029a105f82481060805ebb00da88806e0800e7506f71c806a0aa11800141a270000a80808023001330801e0833ff50000c48060088b9c700002c801c22f0bc00021b4cd80010526458002a08001af008bbc806c03ac8c00780800d0315e1cc801208003130e8158804266333c018e080089f01ecc8804e080007103604c8012080f8270001a880462aad04017c08000c1080010114023504de01ffc800740a37f0005e08041330043a48054087d4230000e4804a08001eb01973880482c6908009c0b4f5000a20cc58c001c341f3400300805f99000a5c8036d142e8000222781c0036080321d029e48809a08009ef00471c801e0800a390de8e8801204d1fc000208067e5005f8080100800cb908a4e0803605e1f4005c0800d2107013c802e,
  0x8003b95042e8801a0803e63000514805e0cf9d800120e508c001208000650a6d10802a08012c10045b480248d72e40054080314b0012b481fa05175800d69c60fc0222080f6eb0018a8801a08007cd025fb48006080015b0770d8801c0808d9b0017d0806608044c9000b7c8014432b3c00ee08049d300066080900d6f80034a0803b59004f6c802208001a370c39880148a0080000608124bd0001ac802e08002570ad778803c081a17d0001e0803e0801fa50eb43c8016021948002602046400782efc4c00ee099660009e44eb74004c0cddc4039e08001e7007d50804608098a70047f48002081ce61001340802808020a10027f0800608004d505741480a20800a7f18a560805408c878b00004880860801efd000a048060080085f0057ac81fe03f19000f40647b801dc080c115000650807e080628d000334805208000e30800269061891008408000c70800371089f89004e08026d50ea6cc80381058cc0052,
  0x8480a10001448038080e537000424800a0800d790a7238814404f2f0001a080045d019ce48030080074f009c948016080000b080023b21ea3100140805117008c78800c0804445016c9080760800eed000fb48002046120004c08006410855188002080037100f5b4800a083ba590000f0805c082f2df000088805a08042f1008d5c80884f6bb4003c8b8f8400180800e9b001e0c812e07a630001c0caf9800d20813a170000cc817008002e75327bc806c0848ec30000448066069eb000a80800c5f020e008240d5e180020414f3980012816ae400c408023590019448018080051700980480d810d334004e084f93700003080120806fcb0077c48002082daa3000158807801b098004843ac08002ebc9bd4002c0800449024d94804c08001d33b1c6c80120d25e8001e08a5001000024800c0800e27049b9c80485c94e4006608c767b0000188014080637d007660849208b51c00cc080013324b8e4802e,
  0x800dbd22bfe480fc0b9214000608001010de5d0819e080096b46ea8c81aa08006f7001fe083540801d75012ca8800c08056330002a0803608167ef000f2480ae080d469003198800208003f1009b8480d607da4800cc087c3af00003080fc01cb78003214235400360d5b680024036b80004208016d90133e4801eaa03c00012080b04b0014bc8070080017f080065b011e2d0032080064d5cebf8800a06c3540014080011b14350c800c1320d40042080280d000b8080542cfb4800b2080010f080062300f30d024c0800dab00b0c4809801a20c00340f98f403002b0d7c00440802be700448c8048080dfb7001694800c080f941001184801e13980800240672700060080003513a110801e083b7f7000044802408002650800529012d55009001d38c003a1a53f80024a2d3b0000c06b7d8001e57a044001e982ce0014008002931bdfa0810cd5a6f80104128e4003b2,
  0x26b1b8002408035c3001b6080020800e6b02cac4800a0801d99060c48802c08003b9020150803a08012cd0093fc80060809f370001b08036a5cc6c006e031838014a4645b4019815e62c0082bd0f6000366319a400300806ef9014394802a080151f005b80806008060230012c0800e080742d0046cc804008005cf018b4c8048080099b169734804a0807e0500020082ca08011c30032ec807808260330002a48252099428005205a9b4002c080746b01058c801e0800d2b044d2080a62b4ed4001a0dd4a0003408016e100d758802441cc7000060771e400a807c3d4003c0bb8e4011a343ab800ae080082116f014807e08008db012bd08006a6e1a4006e084ea3d000118801821809800d2080762d002e94803c0804739018f1c8064d28e5c004208052c9016ad080e40800a85014868801e442944002a08237d1000078806e239dbc00180a28fc001c,
  0x74c600078080a6250045d0801e1a3e940028080137b05d8ac80860803037001a988016520314001208000e501fc68800e029c4400700d9644009208006d39e33d880a00801d4b05cf5880660800acf03c9b480c808002a5014f84813c73df9400f608008e9002868803c080169f0bbd70801a18ccac022e0801ef7002c20842a0bcdb400301c8f2400080801fff00c79c80a00800d3f0016bc800e026a800030081af650006a08010081f00000e3744a400120800287484cc0801c0800e2117d19880361045d40044082d1b100008c8012355790003401a748001e080180700099c80500805a1701b5e4800402a38400960199f8047c080016f02420081e008047fb014d4080120802af10180c48018096fac005e0800fef000f9080207c3670002a87b494022e29dec000540468f8001032cd78000cae2460002a12774c0012,
  0x27a4040056ce087000340dba3800540802dc500222080067a439c00120802e33004f5080020811015000104805208002412a95588002080023b007d5c8012047b60004208032290015348064aa93dc002a0800071080036d0796810036525204001e080465d00d698807403ba100036109ad400a608018d9001068838c02bfa001a8bf3130008c021808035808003350be2d88036080061f0f05ac80608a99240002807ed800282a280800200800d8d0045e88028123318001a08013ff015754802a0800493012bb0805e09c1d4000808000c736acfc8010dae10400063f9858009c08000e54ac0408014410cf80058080492b018f18805606c0bc0022080038b004d8880560805bd500037c8028081b1c0026080f4a30019d08058613c8006f2061b74000633f7d00010080d8bf003750800c0807dad0101b88024a1e3b00038,
  0x51f94000a36ada00014351de8003608ee20700004c806608016e11847c080ae17daac0024082976d0001e4804203dc48006cc68bc0007e0844cbf00019c809abf9df00006023094004208000351c4d008230080004908000c50d1ba102f2080157d011f04809c02952c00300801aab02520c806e01f958024608e8af900001480a802b5dc002ed7d0f0002427ac68007a8a337c0034080125f04cfec80420859bbb00016880d40800ce504cac0801207806400220840cb7000408801814eab8000c0b5770000c0a53d8000c08015c101722080361a8fa4000608062db0002b88008912cb8001008001b72e5af8802008007eb06231880649bf370009608011c301dcf4802002108c011804979401dc08001612160f481ccc05e5c00f00d6cbc01b28c518001b60d869400640802527000d5c811605ba200022,
  0x806c970005f4812809eef400a208006110043a8802a111f4c004e08024290195c880220800ce3007d7c80060801f49053c28805408be00003686ebb4001e08009231949b8802a08222df000294808a0800251abae90811c156778020a01ec2c041a034d30003a020784006203d29800404227d800380804f75000e388004536ac0007805427000300812aaf00021080080807781013a608064080018508003050237a9008c080013703d40080541b93b8001008001eba83888800207af8400520800d3f006e708032080091d001d448076080ced70054c0801a0809505000b0c800c080ee6300233c8144080467901cb7c80b20800653d31a18840e080139d29dd4480de661dd001a604229c01965d0d68000c0803c290011a080020837049000044809c01fc0c009a01b270006208006d9040f64801c080006708000fb65403d000ea94ee80046080015b1cdc64801e08003b309de30800e,
  0x3628b0002c93ce180028090da7f000048802c120e90018008011f500d810801001eed000c008000b50b24d08018080fa0d000300800e271534006a35e6500042337944003e0804193024970800c0803d33016618800408029d50c9930801eae9c9c000e0803871007108807835061800067098dc00540800337093ac48034080059f098b44801208012d1321f4880740800985084680816c0800d030267a8808008017b923dae881080800b890036c885563f35f4001e08001c9185970804a08072cb00100c800608000a701fe5080580801d53006a20801a22806400100801945006e6480a206a308000c5909d0003c080045d756f1880384c38f800c60800095c52cc48006069d100046476f3400500800ceb093e9c8022080850d000e408032080d42f00087482ee08003b33348808066033bbc00162800003da8858801e0801e25002eec806208024cb023348802a080030149385c80dc,
  0x3f1260000e080c92f00151c8004170754002a88bfd8008c080821f001bb081780800cf10866a08200080085d01f96080066a4bc40018a64ac4001e080b875000a4880c408000c70552608050027e00032e089323f00008480840f0d44002c0801159103e2c80242728fc0088d45314004a36b4980042080549101b5bc80180801e6d00196c8024080004fa35e44809a080162500c97880140800b47001a00805a080042513c294804c0246e4005a421800004a082de1b00075480280810c4f0011c480688a8b84004808009591b0b848004031cd400ea08001bb00b8e0800e459f04002a1a641000b40800fb504fb588040081d98002c080051100a5d08058350e80002c081d389000088807c08004a945fbd080682945200030080124731ba00801667109400383a40a40156c5f828067e080d1d700013c803a0bba580018080024b029d488024,
  0x517ecc004e4361100048080316d008dc0801a0800067bda184807804e154004c085329900009c8008416bc400120800277052850802a080022d174ee480160804a8f001470802c0405f800660818809000e24809606950000dc3fabd8001818e358004402077000ee02583c00f004976402a60807d3900139881d6080651100818c81f003351c001407885400060800b29003098803a080040989aaa4800208000c51b427080040804d9b009dc8802602aacc002e083554500072080b608336c700006480041800007af6c2c80c2080187f0066b8800c080159b0f95b080b2081399f0000e4802a080063d00d278800808008e9001f4880463e0304003808005bf003b2c81c2080221b0046d88198a9a93800be0afe84016e08016eb03d5c0804a3dee6c003a0800dc70c820880140803c01001270801c08008bf001d288006ce7bac003202a368004008030790021188024,
  0x1e87c000c082874d0007bc801808021f5001674802c081f5850006ac8046042870000c08002090be66881982cc80800de01c3a400660819559001e60801e0c46ec001a08006d90059f0803c08069d3003da8803603004400280805e73003054804e126f60000e9a6114033437911c000e089aec700008080060882da500002c80420801f97014d7081304c9a700008080017508003cb013a8101560b7435100000483307f36cc00186489ac00b808000590f4c5c805408000e302793c8096049800001ec18ec4001a8577700036080204700697c807008003b30802a4800602c8f80036080011505bd648018a88fac00360a293000387927c0001608007c9983ba4804404585c0018019784004607f9b000a80800025097e008518081244f00077081b60800989a415bc804c080064d03d494818c080089f245364804a08049370021e0804c080218504f008804e,
  0xb4142c026475b674004808001d3080025f03cf7d003a0792c0001e08262a900012c806617f6e80020049a68002205e0140054080021d18f2dc800c0811461000c3c800e08038cf004bf880a09f1998005a0805a3b0077948002088989d0000a0801c493cc800b60802a2505aeec805208016e51e92e8802420f0700078181fe0003e06e71c003462c9dc050c085ebe3000034805e0806cfd0009488122080370100045480040814e7b000324814008037f100381480066e8d50002408006495932b8802808010f1059e6880323dbf4c002e7a3d48002a08019cf012aec80061afc88000e08315cb00005c804e6c4c60002a08408130005cc80821e9ca800b40810bbf0004e080443d31c800ee08002950875f481941b787401f23232f0002808000b508001fd02f3a1401e081897d00191480082944dc002808000ad19b36c80380800f5b001154826a02450001d2,
  0x47bd8005a08001f302dbec807859c3bc00640800359059ab480a2080083f019a2880b60807beb0039348012080006d080044303ce3900180a7078004c032190024c080b0e1002c5881760854d9300002c80960801ae30268c080be048e64000c08001f302c2ec805608063e9000c808028026d90006e175ffc001e01f9280016080076d0107f480b008082fd00467c816206d468029203fc3c00086c0bb4000602b7a80004080002f883680804a516f4c00880800b2d02412c81081eac8c007ed93a10000e0831e9700010c80280530dc01c422afd4007e158ce000d655542c01e808008330047b4804e05b478001c0801faf00c750800609a827300000c801a08092ad00dcf08058455be00002068e0c001608017ff0274b0809c0801fe100a5188038225fb8000a788964001e0800dff00574882c63c0b6c021c678d0c0054,
  0x8020c514e3ac801c07fe8400120855d29000168805a01971c0068300e24000a08007570c67808054085d889000048800c08001e7048e40802a080033b05b6ec80240802195002cdc80480869bc50000b4813408001cd00c4ac834805c63c02520876fc30000b880a0080b8cd004db8801e080074b004be48024d299e40006080009506dc3880080636f8015c093da000820801505006234804e0803e11004140816e0807217019464800808006df0113d4801208021dd001a9080ae0e9ca4003abec3e000060414b400501e56e40022080abdd00039080ec0784280010084768001e01a84400140800e5d000f5c804257053006ee0803e230101f4804e08004bd310938801208002f9007314800e0d4768000633089c001c0801cb515132c80328e3f30005a0be3c6b00000480100800ddb0037d48060080983b0003fc805008222a70001048012095668009c0b17a00054,
  0x143d940006135d40007e08151c30012dc80220ba780004803ae30004a08004a910343c804e041fc00046080e4d30005f4802a080027700cea0803c081c4510001f8806804de2801da080028d007acc85262f8c0800080811de5001a7880040800265037680803e08000a30eef04818401b57c0026074450005e1af3f4005411c43c010e08002dd0309f080240dde3800320bb371d000004800608001c1008cc8808e1f33a4003e080006b04a3e080060800c0700d46c8012083639d000070800a085f0ed0000cc803c0800a6f00b37c80380a0fe4008815d70400840843cf700017481700801087003fac81bc084ed2b0002b482da131fd0018e247aa4003a08000a3080025f02940100149210f8000a080026518cb94802a080016f3a61708014083b73d000128809427d62000441643080024080bd17001a50825e08077b3005104806c7edab40016080020b050cd0800e,
  0xe752c00700862a9700006c8008080067f06a1bc800ac83b3800267aa464009627fe5000a00878d3300003080560c5204000a08002c5c35df080740825d930005c8805808016f902e128814a0814c3900093c8420080210d0010748242080151f1163208042080146b002e4c805e0800233011a6080420800bb700465c808c94a75c0004032f4c0044328afc004e39c8780070080031302cbc8800cb3bce000261d9a34000c045464001e080465d0004c0805236d9140024080341b003534800c0bed040032179528007e0805fcf00e30c8036093649f00001080660807ba900157480120800fb5001700808208693ad0000fc872e0bafe001f622e4ec004408008ef01dc548012080b8c10001788006d9c6ac006a0800025080007f25c6c900440802383003ce08016068cf4001e020d78000c083e4e900006080021b61ac003c08025e101195c80409aab44002c,
  0x800829093628802e080377f0007bc8072737898034e09333c018e08003a1074c80802408005b308c8b88018080a05b0004e88028080cd1f000678801e08002a10076ec800e0ec660005208001c104019480080c1425300000480ba027ec800961200c400164f66e0000e041c9c033a080032b0c9450822830ea00000802b250001603f39c00260800b1bba5b58c00a080056522e0fc804a0800137080040700c3710040080914f00687080060800653046ddc859608009050022b880060e8954002205ee18000e0844e400060804d2f0018e080641ae698000e05b714001e0800161080c8080a60803145024f0c802c0c0a0ef000004803408002b30ead448176080062b01bdb88022142e24005a08001eb080043f0077d1000202600c00281c695c0048137ba4001a0803299016e98802e080b6db001164802c0800b11002b1c802a01f8100058085bbbf00024080066c78240074,
  0x8055f3029f88803c080e3d1000360801e0aac51d00000c805a5dbc10005a0801a2302cae48078080007108000b3045a8d002a08e311700007880140802fa50009b0801c08020b101069880fe08005cf02cf3c8060af87c400e823a21c00e6080b2b70017c0816c4a407800081cfdc8002a08032c900532c80540819ad500009480220800e095951e8803ca91a600026080925700213480a208faf3300001085ac07bad800580803cd1030fd880480868c7d000048801e0b265c00140818f3700046c800a185b80004218d0bc002a932298002a08005d50eff94802c04639c00344c39d4006c0b646c001408016f70309ac80900cc16c006408017770c0dec813e102cf0000e033cf4001008042cb0003848048026c4c007e08069c100460880ea07962c0014080029306572c803c01ef2c0030718c840138956e8400dc080b8270064a4803c07854c003e,
  0x8025d904d544802a080047f0058f8805a1859940042d16580000c08155d700043880320c4b94000a0800683101fd0802008016ed009cd080100809c49000510800685f52400c61156380006080244d0010ec805c08059f30020448072080a057002e70807e0808c9f0094ac80ee0656b8001e91113c00840826645000a14802608014b1016fd880161fad9c00540800cb979ee348308080615700044c8118080082715633c806e07bea8003452f2f0002a0b934c0036080016100d590803808059f5000f2082d00271c0006c074e8800d20a7564000a0556b0001204af4c005036412400180806737001ffc80c4090204003e077eb800d008067bd000618801e0800f6739e7fc8002c42bf8002e055f5c007a33579801ae05f8d4005008003370172dc8166080a3a90024c08038084aab9000070804c073c0800120800df3001adc801e,
  0xb4556000dc40cea8000c0baf9000f00b757000500800ce3005f5080ea02f93c01181adabc025e31dfd003c0080cf3b0040b080de087212500008480560804c0d007b888088084eec90000a8800e0bef9c000c0423c4000408012410057fc8008c786ec00120267c8003605b4740004080247f00222c801e754a58001e0721d4000e0801c3d0031a0800608279ef000afc805a0809bb7002aa0805a0832d7d00018480a008007eb3b7ce480600802069000984813a0801e01003d88807808220df0009688006080061724b5cc804028aa6c004a08003cb00501880fc08094010017b084b008000291ab69081bc5e75d8000406bb500014423cc800a82eeb68000408046a904d19080180fe8e000b4080570b00547880960800241027b94800608001c902dd80802408000a74eb628801208000e30799d48018080986b00194480060801afb118e78806008077590002888006,
  0x8001f37d21488066080d48d000194802a08171310003888040080020b080028d05212900c20494b400060298b80018080002f08001751f4919005a4296ac006a080a9b1000a8080022d1694003c083262f0004248022082398f0000c08260108e00000a0800371061e24807a081183d002548803096a598001e0802a83000a6c802401c34c00461800013381a98800208008c315ba44801e080079da37938801cae4bf0007a42d9ac004e0800c1100148080520223bc000c08001b12d4d64803202a32000c4168cd8007a08001510288ac8022057660011688939c064c31c1640008082a725000d4c808408003f11a706480040802a890801e48056080129700637080100a43d0001839aec0002408001b1015e2880180818e590002288044080013753e8408016092fc4000802fbcc006008ecfc001608001df0800359027859000e080141b09f734804c333114005a427e300008,
  0x4e9f7800480239e800180a5468000c08002d709bdc0802a08fc10f000054801208005d5046848802a080040f00393c8032020950005a080569b00106c816004188c001809c6dc300000c803c2d4554003e083e33f0001b8801c08000490d55408090080007f080009d2c00a1002408003d1031f08808c0316c0004c2674080054081701500030080aa032e1c000a08001f300829880ba0994e67000024806008024cb0b5be484fe083bca5000378800e0800e71005404804208003a9095ac8802a0808c47000c44800a45dda0000e080082700568c805408047cb0008e4800633d3700046088d7c00300808cab000b1c80080db04c00760807b71000318802008000df01b008803c0804a0f007fd080b4193b3800186b4718000602950400160800737064c208006081b817000084803222883000600ad510005e305d6c027008000bf04647c80d2080052903ad1081b001d1300074,
  0x210c4001c1e0abc0026082f1410000508048080023307a500801e02035c004c097720f00000c8036080d9f1001740801e0e0b74004875a3a400120802c09053e50802a08d60c001a9c39e80040100005912853887200809ce90040f880ae08007bb01722c80380800ed5006fd48016080012502b110803e42fb24002a0872d750000408030380560001c080087116ca888048084d33f0001f880300842529000258800ec68eac0036bb85b0004c080018d00d12880240793b0004e041ae4004a0800bb7088820801c6e1e28006e08005514a9cb4804608000bf08001b7134701003608006df04011c804a08002e3006800806607c2f400120803b5f004c30809c01aca800c408003ad12dd10802046df3005d4078af800c808028d90008f8806c08112e5000200811415f0e8012c021c8000780b9a10000c081f88003408009ad005a90801e4d031c001e,
  0x5853e4000801c6c400340800edb0af5e48042080269b00ff90803e1de4bc007217f4100040165930000e089efad00001c801c08030fd035034801eac602000d207c77c003257591800400801bbf003888801e023a6c00420800f59069d98801208023dd01bfcc80242ed7fc005408001a50c279c801a08006d9005dd0810c060eb8005008024a100270884080e084802040a0780028216d5cc000ad14438000213f6fc00220800065026be0800c080518f0134e880300dd8f800060cc1a4002605ad10005801d6a000260c7e8c0040021ec4008a0800167026ac080c6080069d0080648020bd8cec00120800c0788eb3080c40800f0b020b0883a8089333100007881160cc6ac00480810ab9001504801e060400001c2858b800360800d03001254809826142401620315e801681611580042,
  0x8006f7010278803e080766f004fc480160811e57001410800c08039b300c228804e04175400560cb5100028168ae00050086784700008080040808ab50002e88006080023901bcb4803201bb08014a5cead401ce0805d7901475884f8083c94d000068800c08378cd000070802e1312bc000e1ac7b8004c240cc0002cc84098002e0800a391e245480ea07981800300809e5f0003a880240a653000483d86000048080025108002ab008e5100121a9b2c0008153314002203bb98005a31b36c00600806f8f00095480aa080e611001e70804c41e968005a08042e30034ec800e0be778000497b240000c08468a30000d8804a08021b300352c802e3f7098002408001b18bc950806255528406a809b8dc017a080fb0f0001b88004080bee70085e0801808019db03d890802a081b65f00030c80020844ab900008880160800fd9037d1c8024080122b09531c800c,
  0x7ce5400a23df338004808016af000fa880bccbcc30005485e808004c080007f080011925521100aa08d76d500006480ac0a743c017044553402b60835ce70001f8817a08007c31336ec800c0821cc10002c4806287258800580800593009c188008227d9800160802add00d14c80360801da500b9708044080181d006cb8806008076c30070888064080132d0024c081222a7f9400780800bc30030dc822813da44004e1cf760005208115cf00030c806c080236b01d4548032080008bbfe6c08004080095944f4d8807a0804f7501805c801c0229ec0032084009f00050880a008007cf18a8d8802aaa919c0042085af850000f0800e0529e400e2b7a2f003d40803e1d00075880f0080033d11b95881a80b7c18001e087a561000024801e100000d5bd820801a08021130604b48016082aedd0001808038081dc6f0000d0805e02211c008a6462c000c80803cc700fcd0800c323b280010,
  0x2ea7c0002a0800bb700207c800207c6b8005e080122300d7f480360816e71002dc0802a085e7c900009c8006080071f041be0804a54edbc005808000c7080023902d33d001208000c50e305880540800283009ed0810e04b5c4020601c8e8015603e92402020802af1060738805008316f1000178802e08004b10099b480242147c4000e0801337002798801c8897a0003e08064f10003c4806c08002870fcc0480c60500000022081b9730002dc80546a21a400b60869ae5000028801208080ab0020ec802e407268003008c1c9d000018810e0804e5300059481f411ad1c00e2093f0003a808003379294f080300801a0300bd30800c080001f17b6f8801a08027b300d3548022227c4000ce08006cd13b94c8018083d2fb0000748042100006d11a670801c047c28005ca67480000c0801a890018f880240738a001324a2ec4014e059ee0006e0734d40006080480b001438805e,
  0xa00d9c005408409b70003dc805208047b100906080d40861db70001488016095a74700000c80900857a81000054806e02c9b000060577640040029844002008019cf01f5f4800423b05c003c08018d700165c817c573fac010c08012310e50d480141d2b7c001208083290003e8803c0800fa1021c50801c0800cbb038b98801404427005a0029a700016159924003cdbefac00180819ec5000c84801208020690253f8800c0800c950015008054589368002008027ef084c38805a08056750009ec80460803b110371b88068080689f002518806c080562f00187082b208000c108000fb01beb5003401edbc0024080110b0026ac802a0f376800080274e8005808150b9000a98803e4e758c001e080024b084cb0803a0801b2501b9fc802a0dad1800541729e0001808117d1000270801808026dd001080806219425400586dd46c002008006bb005e9c801e08029d70010908028,
  0x800ffd23241080e48285280048358d28000802d388002402920000600815607000ec080ae09a03c002a0803085007d5080283f71400008080175d1e781080420803af300d844805e08316e70001b080d208000ad080047f06638500c8080051100803c8016080002508ff70800c33ac6800b45aa59000500224f0000c0800115142958804208006d900373c80ca080006502574080f808001bb0517708192c0977c05702b12c40024080341300c04480120658a0002e08003551c4acc8030bfafb4000605ddc8000c077100002a080036d00c9e4801208008230043f8802006e378003a0800c0b0030fc80320802b7b08a07080520c552c00560818067000c20804c0cc1980024080004908001d30d0d4100860800175080017f0e636d003a080c3c70009c0800c081f3cf0000a8803c08000ef0c6a50810ad5db4401426148c80486037794018e08002570129508004082b7e70004c8803e,
  0x80066503d308802a08079f701737c8050080917b00094c802a08001b7096020804801be3000ea0fb2dc00a008002410800355024a8d014408093ef00687c80b68d32380178023c58006e084da070000dc8034080973300069c800802a0bc001c6855e4006808002ab044dc480cadbe98800360863ab100006c800c08005290c1e6c844a08002ab0094b0806e01e5cc004203e0b000280800fa709102080b4081230d0004f8802c1e41e000600893a3900002080044fc728002a0fc8dc000202110000125b840c009608063eb008cf08072033104008a02bf78001605610c006c0831e95000174829a42e580004a08004930079dc801e071c90000a0807885006684801a080005908002e304f41900480800ab56335a8802a07933c000c08009770b9624805e080dd390060f0804a087a1c003408c394000e08011631a7ce8808e0802947000b0481f20803ae10510d882f4,
  0x10125800180a240990000088028082dbe10001f8806c08000d34abaa08002036f64004c080033b05460c800211d8c0000c036c38003a9b69640608029ca400040800425039f9c800e080d40f003b8080463c071400503efd5c013e042d88004e081cabd0000c4805208001252db2988066080300d0210cc8062080188007c8dfb10005401a208002c4e391000780801ebb0389e08150080050b00628080420801231024c4c808208d44170000188024080006b559a108030170d30000648e8d400b0080bd0d001f7c803408023290022bc81aacd9398001408008e9002b008046084b0a10002dc807e0479b800440800eef0af7908442082218d0000fc8020025c5400f61732c0001203388c0016080003b150090806c0865cbd0001088014032c9000220360cc0008081fc7b000104801608005c9010650806c20f7d8014008027190021e88058,
  0x838de9000078800e08919030000ac8012080a691001e38803425032000140802ecd017158801c038ac00038080121f004c708018080328d0010a08046a70f7c003e09ef3800121da124001c6fc26400020800665003a188012084e61700024485b23e3450002819ae2000427e731400565fd070005a08002570a41dc80f4080011b24bc7c8024080016f792cb48264080eb0900312c805608069b50007d880400802ba9059118801a05f93c001e0254a80004736b6000200ff7a0004e080127904f07c804802c654009a08191dd000240820a080004f0f515481f20802ea500535881ec080648d001ef0801e08135890005dc801402ab84001808003cb01c6dc80406db3e400e0080c27700127c80120800be90024b8816002be18022ed4c2a400262a1030000c0ed7880040080038b7957c88060504c18000e66834400300800f4d002e3c8042,
  0x2e9638007e0813b6b00066c804208001b101b108803c08002090800527009781000e0cb4a400540807e730006ec801c03b7cc0018080d6550019748014536abc005a0bd09800100858991000168803e08012bf02b1bc826a41381800dc0800943021ed0820c08001af7c3f78815c08000c709bf8080e4080033b00d958823a08000bf013ed480182ee8e4002417418400340247bc006008030850020048024b40d2c00c2049028005e0833d13000054804808009eb004a948042080006d08000950306d900364a646c0008026bcc000a200000308000719182b9004808003d1041ef880120867f490000248024080139300285c803808001858e0edc801e2f86d0005805b1a0018c02674803d808045bb000f18801a080434f0011fc800408006a30f9444807808001cd15951c808002b78c008a0806b390090b880480805d130003e883700407b800140821e8d000c8080180803f9103b9f08046191604007e,
  0x21d4f400080840ccf00010c802e081a5ed000090800e0801a21135794802a081f04b00016080960bcd637000004804e04aba806d608002ab096fcc80422aeaa800784d8ab8004a0802755007ec4807008027d100fbac806c02f52c00840801a7d01e1ec8032050180004008002b302c40080380801b9d002c508028100013d15924080440801253012da88066022bac007608004cf30e1008008080004f080014b1e2031000a080089b6a04dc807a6084f8003c1064f000062cc95c00700879b5900003c800c0800c254ab4dc806229aba8009a0807dad00e7e4800e082b1690001788010082bd0f0003d880b008000a708dd88806c080e5a3004a00807e0823e090000a4867825466c007001dcc4001a2c2700002208004498eafc4806c0800af301674c801402f5940184156c6c0042723a5000620317bc00160ce9400024080b983003138803c08327d300078080440806e3b017d588040,
  0x7e394006a01e9d8001e0800e753bbc44805a080006705b248800cadca3000de08023830d64dc801808025310019a480061a0148000603375c000e080af270040f0800a08029f30052a4804208037f704990880fc07c500007e0e8e6c00a2b47bc002d20801a23004abc80700861cd50000cc80140806f1100619c80120800527011bf080840be49800040812eb30001208092ccb8dc00280800e6b17ad748614080b17900123480360800935001df8800408000670800071023f7100140ac808002208002b342942c800c080099b003d5c800e4c6910005408be00700003880101294c80024bd91200006080055d7964f4807a089d79300002080305bff400030080003d08000b530aae1008e0c768c001e156af8000e0819dd70007c480b40802e19001d8c801c0871bc001a6a5f9800164f842c001e0f13b0003c08000490800137038b090090080004f031968808a911d3c0084,
  0x8012b91bcdcc8006798ef800ae223cdc00160cf030004a052b4c00d2aef1a80024021250015608008dd0199e4807e090838002408001671d120080420804b0b0013248022080025f08002f502d0490036080271700084c807a06a2980012081741d0002b4804808003df0e0e0c80280838a1900021c807a0816ceb0000e080340c9df8011c4071400028053310005a08026d5008c4c800c672b0400e429b5cc003e08000e9022060801237fae4000c080011b021764803a026f10000e0234bc00281ac394000c1ae6d400d208235f3000138805ac1d85c0026079f78026408c15e500004080cc08007731234888186080580300c7b4821c1496ec00b80800329372e34806238a8b0004e01d5ac00060828135000058807e08006ad003df4809a0807195014aa880300800ae509a4b8800c080024b028b608012a2837c002008060e90039c48078,
  0x81b08b001e6880900aedb80088080f92500607880180957d800483b7948003c318540004e08000612f031c80120800b7b1d8800801e0a107c00180894b4001e08000c108000e501cd5900ce08017cb022664819821a004002e080120d015ab0807408ff2770000288040080144506faf880e6080127d043f548100081153900111c82d22b50c8000a170b5c0002082d00d0005c0802e080004f080010f03438d005c08003c72d81dc807608000c1080060702cc410086c84a04005813431c001a251e70008e08001150800239016a1d008a0803cf102eda0845608023ef00c9e480cc5cd7140026a0181000183765a00018080e9d7000790802808099f10002a08002af173400040801e010857f4806ed91c18007e06061c001c0801367003b1c802c081dd6100050c805a088bc8004c1000e170062a0801e213d5c020406fa4401500803ab705d804816808073ab000834803e08001df030b5080f6,
  0x801777000fe080a208000ef00fdac803a0800305068d1880180806caf019d88801a08f7faf00001c8006375248003c08016eb00cc8080e2080082339f33c812e08032f3051da080060802bbd00637c80660883ebb00002880047e2880001a0802ab9016e048034220b540020080fda90001848064081990300009c85367ed0d00048080207d06d7e0806608034570004ac806a0801c3d0066c080180b9670002454853800720804d8d01d544802408a3c9d0000248074032e84001c0800593c1f2e48020719ca4011214b66800d408013ff00299080480805a0d0020e08136288ccc0026042c980046080586d0004ec802a08001eb008928803e081c8c10012a48166080010f080017f04d701008070e40000700808a23008820804208097cd0006b4801e5d08a0001e0800c7300158480740801e3d01b0f4807808000df01666c838a0999f80030081bc35000a18806608000c7018d1c803031cdd400527953d80170,
  0x80850d002e8c806c804bac00260800acf02a178801e12251c000408000df1b543c801e0663d8002a01ab5c004e21b778002a37613400303a6194002a0801d3f0702c080bc0b83d800420434bc000acd80900036d01cac0030080044f18c57c80840850ae500009c80020807d8d00026880040349b0001a08090e90016ac80101a3a240032033ba800820800eef69f1a480900800dfd248a3c802408019a30670d480a80800095080059902f3ad001807581c003008f299900003c803c080d46300012c802a080013d1aaf008044c09748002208024c50187bc80120800d030eadb0801a300d1c000604f6d0006aaba37400c80800709263d74814270f5180396059d6c00848330dc00382b894c00600800d2d00289480545582a40160080091d01e92480de01eae00026d6d0bc006c08040df000c6480f40800aed059e44801a,
  0x9661c500000c80380801e13084e54809408007d300351c801a08002e700f9b880220804de101b18c80020811b55000320801208000df08001cd0511b5003403e5bc00683ec75c00300802f5701657c807608000b508000fb1416a90086778e8c002e08002ab2e3830800e0801e8f0033148028080113900a2fc85ea0801c55000a1081f8081c4a10000e0802808023030099f080300800c9505ca3080480800fad000ea080e408401a70000788020080137b03a798803a2c031c0012080534b000cc0801a0800a8b300dac80060806ccb002f808034080028127c1688012080303b0300fc80020e981000165f8a04001251b820002408004d53733988006027aa4001e08055ed00dcb0800e08017a503442480040a0c4c700000c801217a6d8005a080033d01c764802a0423c0004e0c795c0044081e0310000a480780e0f44009008001a31e994c80f008070c300dd7486ae0801c45143ad080700800821b5bff0800e08014d509e6e4800a0806ebd00d4408072,
  0x584fb40060080006d08002e3029eb5002a0476d800a6081411f0003b4805a08123370006a88050060b680048080040f03ddd8803a07224c0002080dab300055080944a2bd8009208009fd43855c84de08001cf0331f88398280988001c990f60002096a960001e4840cc00180aaef4005e205398002c05462000d0080f0670007808020198dc000520806f7d0015fc8006080002b08004ff106cb1000c080093500dab880081000061711bc8801608000c1041844803c08009a9002f4c80329f1ba0006a08009ef6aadb4800216b778003c89567000b80823fbf000c608062080432700412c800c08007ed26721480c6022f4801240806e8900b0d0815e08005cb28ca1482622b1d90025e02196c01ec08101f9000aa4805608138a7000250800418b9b800140804f670026008024080a17d0010e880663c0d34001e361e100040bcedd0000e223f840010,
  0x17bbfc0108263a6c01a408000c508001f709701501740803f6705841c80de080051508829082f4084b3ad0000d8802c310b70003c6d2c38001201dc2c001c491c6400380800427009a84801203a0580024205ae000360800cb5001724805208004e11306b08026080a4750001648010082f9ad0001d4803215698000be080002b080023b09e965009801eb54002a045080003a4fb47400260bb4c00064081a797000288802a039a44000e06a8080010080006b0800071057fa9002008013190287c883fa080c1db0001a4802c07ae84005e156a2000200800fa3012f2081c0081a3d10006608230082c3dd00010080823c453c001810ce54024e0800ceb05b0308048223a60001c227da8003c043f500026083074f0000648022100004f32fd60800e7a07bc0004023e2c0008082d18700024480461000011b938e080300800fe9049440800c08009890223f8800e,
  0x80007f17d63c805a0800fd90e60888104089df2d000080812044ca40000a08003290c5cf4802a492c480068082afd700005880100807a9b017988807e08002dd53e29c80d433715c00460802c23004968804e0b73cc0018020d0c00320444680096080a723001474803a0800a130220c880740814ddd0004008372082f4cd0000dc80be0800c2500276080800800bfb13cba082160838afb0003a482580803335000554801008000f10233c480360805a67000d388002092c97f00003480dc2d5574009008002a10862d4800cb27424000c1697dc001208a62d1000078801408007ed0096a08064080452b0154c8800e024e6c001c03183c004808012b5144b3480060818e29000168808a080940900b9048056019b58000a0845f400ec0b719c007223a4a8003c3f4720004087bb20001808001eb230790807408022ed00096880284654980048027948006c029f700042,
  0x80029300cc8880f01556a80004080102157ff90807e0801da7092ff48020d6fc340078305b0400a208005ad01402080061d9ee40040083c0dd0001148036081e2570005b880a4090e575000020801c080016f15a06880c21c15e400c4080f340026410c90002e080071300eebc80080808af100278c805a0be99000284cd22000b02a0a40007e083af2100065c8082080005920ab408114069528006639eba400840800377008f1c80e486cc6403e40800eed04c9748068082482f0004ac808a08003fb1024d0802a1536ec001625ba5000240802351056dd8805c90cbb000127942e400fa08000a303d51881e808003a10044c8801e085c24000a355998003808d23800960800dc901429c80ba2c8af8002a09403d500003481540803367001d3481520801c27000d4880180f8c08000437491000420758c4002c080351d000914804c,
  0x80127903a9a8808aabb75c002e08001d3007d58806e597724001c08ff640012080008325f9e08008cee15000340800b292c73d880549231c0008a08013ed025fa480262123200028ad34f0005408801bb000048808c08036310005308136080076d04146c842c1c1ab40336123de0006c08006b90348188030076ae8000815a208001803b6980084080279b000760807611a444000207c85000120558f40048080245f0006d4801089097c000e08112eb0016c080120807835000d6c802485dddc00220800dd302edd0803e080062301e2ec80240d8cac00f00217dc000a025d280002081b9370000f480421661f000540800125235eb880340dddc001dc08018d91e570880161d760c00081fedac004e08001331467d08078080bdd10001c080180775f000120800209080023b03c0dd003c08158690000dc807202cd70036c,
  0x826f530001a4803e088d300142071514002629faa000c6080e76b00015480dc36c32401ee0802d1d01ad4080d001ef600020198620000a48c9b4001a03c398005e0a74fc0068080229101d2948064cb1d2c0092080a72d000c208088080eedf0004b080c8080038f003e80817a1a74dc006a08000e56965e8802c01ce200018289370003a0800025080038b08936540323639b8010c0800d1f36144080de08010c12caeac8054080050b0067a48008080292300527c80060815e99000740802e08000710eb11c801e38b8a800320816e830012c48006080ec510065188028080187704b07880a408082c7005ae0809a02e61400023d6cd8000408049b500a26081140804a8f00ef8881ee080025705977485e264d728012a237f3c000e080095502ef28810e226f24002e673e90002caaf3780048195bd800040812bad0000c080241d6bf80038,
  0xbbe30000028b5344004e0800905020fe080b890ba90000ca9a658001a080b82700463c80180803e0900070c80040d2a5c003808026ef001064802e080003b080082104dee100200800f670070a080162415fc00380800e752b8bbc801e081297f002cd8805a08027d102051c80de45f8480024087b2110000b0807c08dc7800bc01e460003c08010a500c0088040080173300b718801a0800685056be4801604528800321f55e401d22c8e000140080018d02158080ac0800d8735950880141d7e0000040b43180080086cb570000e8800607831c0016409d40002c0800e3500963880240d8d60007c0800943b4ae188056066b5c000a0800ab5013d58803c0800de7002df0801809264000960804511003d14801a08b86c90000a08052088d317000114802601e2300136080006704950c83d2080025f0071a0801a08027a70164b480123358780096080033d020f3c8058,
  0x8001a50bd03080c6cff15c00120a266000500810b61000700802a023a640066081a77d00026080780801a3500553080e80c726001640800c41056e78801e080154900b1bc805a080019110b2d8800c02c4d00070019c50002c08001378d1928801608011c301746c8054080003509d0748012080010f090660805008000df00ff80805808078d900915080360800d8101a4cc803609bd180060080296f010ae8801e0807e9d00039c80260802ba50096b0801e0800cb3008f6c810008014e300b88c84bc2b4e2c005c080284905779480060800ceb202978804c08371f50000608216026724008c080022d00f094801812c91c001c0800463080050300c9cd0050080286701f2d480a80800f590293d48016080016105dc78801e0206ac0008080254b0007fc804c0807741000bc480d208100b50014d080148272a8004c0801ad508ecb080020806a0700038c802a0803b890005a88004080c895004530805cccdaf8017a0802141000a6c8442,
  0x8002f9414410802208001eb0253bc80b0149e6c014a0aaa0800fa64b63c0144080013308004ff014bed007a19bc58006a257d6c01ec080107b2e173c806e082089d000d40833a080132d006f2480020810fb5000de8810e09a18c0028080002f080016706a20d000208044bf021a78803c080d2fb0001a0800a134154000c19b9cc001e065628009e5b2e9c006a04d268007408000831ce400801e062a8c0046308ef8001a132194009608005a703d9788168080041b00813880846efe00002a0c5ac1b00000480b874b3bc017688c670000c080048b0c702880101cb948006c08000c1080027704674100249302580042080047f9c88448036080715f0021a8807e0805723005b2c803208020b9002ff88090566b7800040d008001b80802063001f30805208000a778fb7c84a606d6a0001e080485902d1cc800408064ab000954809e97a1a0001c082577d0009d8800c,
  0x8005170800551005371045e038ec4002e11f088005a17e98c002c0800b9b2eb85c8078085b9400460949b0000e080059f00cb6c808a302f00002203fe040008188cd4006a01f1b8000e19f3dc0028080391d001e9c8032080020b056ac8805a01e4ac0030080016783de84800403072c00120800ddb00556880da01d72c000c29c6e40048d13e1c00060800397005aa0804008006cd176b20802408007550bc86880862af584000634dc8000400802cb300c900806e01b754006a080cd3f008250806652940403b61b6478062208006ad0038ac8066080337f002ad880300452e8000808002f5006c988046080285100a35c8030196494000c8103e4000e08002832e6388800608050ef0009c4803610000bfad8600801e080025100fe54803c01c204001808031c300507480100c599400605f4ccc0008037a74001e,
  0x44c1f0003033dcb0009608004cd5a63cc807e249df8009602b314000e0800a130016a08016169794001a1f5b80001808004cf047d50801208001990094b4802402d4f400240806295000fbc8024080009d0905748028768c0c002a230b5000300800e27256c50806c19fdb800380fe648023a9a087406b408016db053da480cc08ef0c006a0800683042cc080300806601001020800e0800f0753a8bc801030092400180801ef702b80c802a74ef20004a1fd5dc000c0efe34002876f674006c08021fb0372b480060800685994740808608025cf000a7c802e0278e80024080485b0130b080180800c0701a6a0801209480c003803fa240046581640005a83112c0066080004908002950747c100181ccd10000e23fdc4002a0800293770060809a0b9a9c0018080090703ac2c80180810e5300026480e408002c53cc7ec823a,
  0xb1200004e08002411277bc80120f7b40002a255224004009a6b7900000c80080801ba701db34800a26722800262c87ec000c080373f06f01c801001e81c0078082a8e70002c48024a293b400800c7b9401d20271f8004a0800f95002a5c87e609c7de9000008800a13692c00300846dc900017480021b48500004032cb800020819a3b00010480400806db7003324806e08097c30085588028081a173000108801206db0c000802d8fc0096081523b001658803a0800463163254800c0bb38c000ed8ec90018c080069d01ddf8800c08007b5069b20804c19a0b8000c6cd950002a0800191080020906f54d00a8080023b018894801201e738005c01bc10000a10d13c005097d9d4058e3538a00226080006502dda480c00a7d0c001e0805e49003af8801e042c54001e0801b910011a08026085998700025480100801c550d01ac8042,
  0x8423f7000300813a081387d0024448268584c7c001808000c5585684800808010030019b4803c080017f08002f505396d005eaabed80038160aa8001201f2bc001e0653980036082d2a10001c481020806947000d4880580803f8b047538802a08000496c84b4801e08007b5007b4880446565c0000c08df20d000028803c1e2530000a0800bcb024504801e0800f171946a080662ec6a4003e0a0fa8015a08027a70447b481d408002cf07404c8056080028d008ff0801c080067900c6d880480802ce10351a880180800c730384a8808c0813a3f00040080be190a7c04089f5c04013e080720700427880aa080018d08001d3037955001008040eb0009b4802c057f64000c080061f00332c80120803d79000bb080240802ccf005828805808b848017c,
]

theorem S0 : RSFrame.seg 52065318000000 52065318997636 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104104510044540445010155044100105114415504145441010100144015014111451004541411104501144410104105104444001050004404504550041110104044454005105144104011554114451550554514105555544545104555555554555544555554545155515505554145555515155555555155555155555555555555555555545555555554555145555555555545545555555555555555155515555555555555555155155555555555555555555555555555555555545555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065317991808 0x0 D0 7537 = true := by decide +kernel

theorem F : RSFrame.finOK 52065318000000 52065319000000 52065318997636 0x410400000110500114000114100000414410014410104104000000110004010004104000504004104104510044540445010155044100105114415504145441010100144015014111451004541411104501144410104105104444001050004404504550041110104044454005105144104011554114451550554514105555544545104555555554555544555554545155515505554145555515155555555155555155555555555555555555545555555554555145555555555545545555555555555555155515555555555555555155155555555555555555555555555555555555545555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065318 * 1000000 ≤ n → n < 52065319 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065318000000 52065317991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065318 <= b) (hhi : b < 52065319) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065318 52065319 RSData.cov b hb hlo hhi
