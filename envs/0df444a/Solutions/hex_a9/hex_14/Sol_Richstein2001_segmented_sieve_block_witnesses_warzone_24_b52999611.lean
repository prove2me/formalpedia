-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999611
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:28:25.991987+00:00
-- url     : https://prove2.me/submissions/dfe63e9e-3ace-4d76-8761-6011c003335e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999611. Every even n in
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
  0x1a94a80056095e963000014806608025730405a081d408077b9009da882500800c77003fd8810402eb70004608025070b92148012080004f1c5a20802c06bfc8004e08001070338e4806408002a500eba4800618a27800600de768001e021bdc000e2cb1c000640801aa7002988805c0801c2d07c240800ca21bc8000c080136d00461080403d1010000e08030e50058dc83820801f4900087080c2076b94019008283d500006c83aa01c3d800060800251006c04802403ffc4001c05e1f4003c01c6d4006c90c6e40014cbaa0c00161c6368002008149e90000e8802e0801d2301647c8026080052f00a06080544f9eb800520801e3d01ca64805408000e3a9b75c802a01fc9800621034b400220942e91000030801a0cb263f0000048010080d2b3000a44800e08107950030e08070042cc0003e08003fb72c71c800c51a6040030376474162a,
  0x8e29d40004a3b75c00420801709044c28805004cdd800e40804067001750802a045a9c004838b81c003408f91f7000054802601b0880210080155f001798800c62b5e002c4021d180540065a3800062114fc00160803a270494a08012080012501bb34800c08181d50000fc80063e3b98000c0800b6504ca40801e08000fb01802480080802443016e14802e092816100001880080ff518004c08006a30048f0807e080004f08007ed031a95000e0839c1d0000e8801808015b500a91880760800f5907c0ec800c07ed440008080005308001c10e188500a84f6e34020808086c5006e948042080782b0183908030125e50001e082714900009c802a0805b49000e40800808005930029b0808231395c0042080649f0255188054311e80004408015912baa98804041752800ea216d2c00c0080d5fb005c94800208013370014e0809c0807b3b001148802e0feae400140801afb00cf348226,
  0x695508002a08002690a51a4803c080e1c100012c801208131cb000888800c085693b0002d0801408068690003e8804608005ad007c74801e08000f110fe008044099058000a080003d08002e308f69500660800a13048be8804e8fa864002a05c23800a8080177b004b48801e01baa400060800067122430800602e02c0090b04624017c0803805002a2c81c808000971ba5948054080128f001ed4803a23a9c00002071a44007e082f339000140807205bb1400280800065023f04801a052c88001c021f60005a0816b0d001614800c021624001e0800557013308800c083a0c70004808048080039700a710804a089fb400be08006f100f36084ec4df748012e01e8fc0036080c029002240804608039bf03a53c8030080c8ef003594805c115a74001e0f5c6000600805e57004e20807603b4b4001e0800de501171880a2d5591c001e080006b08001df3a54f90084042f300026,
  0x77b5c00120800dc904fe60801a05e714000c11d44c000408c16c000e092350002e361644001e0862c8002401ec3000020940dc00340361d4002408002d7080044f0080ad006c08003b9004aac80240800ae50046bc80a8080224b001b548032081ce730000e8800a080188f0803c48056171db80036046ad4021003fdf40162080042d032a08821608468dd00007481ce08006ad0812908046081075d00012c800c428bec0066b2d4c000440450c8001608004072b9af48018767574003e4812a0007c7bbb08007249d3dc0006092d2b90000188030020e380008080003d08001cd077b79002208184c004a080dc6f00031080d6084e2d100011480960801387021ac8802008035e7030a28843e0677b400840801f490253248048080016106391c800a809d9000f833790002043708c802162d54a40012aeb6180058,
  0x180001d0fa1408054682a2800240800a61b81370801408002d710c4a8804880fdf8000a087b3f50000548006187de8000c085c0150001e0801e2d4254001808ec8c00380802e0704f2a480780800ce538fb1c802211421000185ccbe0003e296b34007002d864003208034450004a08262080565f00431483960800b15003b10837e01acf4004a08004cf01f7e0800c0801a510267c8802208091030003e48006080016f080018d02131900140802c4100c350800c08001df080040900a019002a5ad9dc001082260c002c07319c00220623e800320800ad901db84800408228bb00006c801e6cc9000024080052f005e6881041f21f0004606bba4003e2f38e8001c078f90003e1c9e2c0276080f60d0002a881260802ce10101fc808a08075a1000c28808808c32470000488068081d2010000f880100ab528004a0643cc00de85a038055608001993d5b1c8054,
  0x7d064001e0909c0005008001d308001fd02c061000c084d72b000058807e0d2644003c7e11e40010102abc00320804679004430801208d35b90000348016080010f080015d037441003008a22cf000060805c2d62f8000a1a8a1c002606ef38001c399450000802ea80004008254b1000900803243f48400a808018670129bc80040804dfb039b1c800e6df8b8000c0424f0003c50a2a8000c072080002e08008ef00f80480322c354000dc08001c108ea888078080804b002f88803208fa7a500002c818c0a74440258080085d0c28b4800a020e08062a0278c4002a0b1bd00026165124001c01a70c0008821fd4003408071ad0003fc8050074914001e08156a70002088018082d3650009688004080535d000de08024080274d0017b880060d4e2c001e127f5000a41a2b9800101a2368003e0800d870168ac8076,
  0x113708008a4c7b94003647bfb800240808c5300083080700800061080051b043cb1013808000b3080059f02664100607db080000c0804b59002e6880325a286400280e2fa4000208011a71f367080be794bec00920800fa1003530807e07d8cc0030080802100103c802a19f360005a79c6f4003c083c08900019480185a7f9c000c086199900008c8090264424020e6166b001e803b4e0000608002a1033ebc830a080028d0e9940813e0801f1b000f3c803c0f2e2c0002114aa8000c08156fb000bf080040800af107b2b8801809147bd00001880480806a87008da880140475c0004c532b180032a64adc003608a00130000b880541d85500004112b4800080800683186f2880120800e1d0011cc80420800f0d007bd0802808001f7061fe08014932fc800a00fd0c8009c08006fd00ff008158668cb0000a02016c07d017d5ec0010,
  0x9267c010208019930017e8813e081564f0004bc80180230ac000808026c900123480fa080028108002a5043ff900083d2d7800648621a000205fe2e00070080001f1fb0008014216d8800a208c5ef100003485b208002cf08002f90141110012080d8a100337c801e797110000409245a700001880aa311f0c001c08108730059f480060802345001530802417c658004206cffc000e0802615001378805e168a2c00320860efb0000988034080227f053ac080b608b652d00001c802e02f2c800423429b4000e0771f8002a0800649008da4801c0803437000ad4817634366001020801bd1001dec811208070ed00058880720803bad0013a48020080846500251c801c30111c00480800445d8e24480840aac640498080ad530048cc803e0803d43000758800a08102400140b7f5c00400801a6b059ea4810e08011c5000cc0800e08029e304c8a4800a081a34b001c50800e563b24004e,
  0x800aa9787cd4802440a91c001a0805cbd001a3080400803bc3014a3080500801741015a108048a846c000ac0ca188009e0800d8500346c802adbec48000a0800ec300870c808a08014b71f16708008080187f0032e0803604465c04300a41dd500000c815c08003adbfa42c802a3d5b8800120800e4b001bb48008085b6a900008c802a0254c00012080127d00305c8036080163d01b7908046ce82e4003c084f7dd0001d48024bb6584005a08000ad29301080440991e8004208000fb04b4548012080aa83002f00804208004b100bb2480fa1b205800e0080028d017fd881980804c4b00a2f8831e1efe2c0180080022d009b5c8006080696b001cf080c40806f1f01093880120800419003b7c804408002770ed094805e08011a1006f60802c083205700047880e201e15c00180820c1100017480b004e68c005a0800167010d008082080064d003abc801821633c002a0801e17001518802008084cd00b4088046,
  0x26d5c005206b1c00008080acbd00155080540feaf8000c0803209000830809408009770044b8802a0800b6502a7148030484b24001a0924dd5000020803c08011c5001b88803c081a05f0016908018083140005a0a7914001c0dde8c002a080018d9f4680800c08010f10079988008033b9802c4080040f0800595004d3101c208000b308002cf06bb35007213a22801a20800493493d648026080c3e90006b880180801709000f98805ec3c63c000206ab080022b9e89c00500d32bc00940800b51039f9c80122b3338002a47a3fc010aa590700024366f5800b45200600006159c1c000a01c980000c01c248001e0800c950011ac80bacf1cf80042d0752c00f007db1401bc0839e6b00009c811005f92401ce08037ab00166080b20a7e2c01262608b000746c3928001e226064003aa718280036,
  0x385f4003408f76c003c05f39400c01bb4b4000817d094004c080080501080c802420c25c008a4373880032d99fb400160801bbf00805880240802d0705d1b0803694c0ec001e080004703b6e88006080014b0378848054093670900002480d80800d790092f480801d674c041208002a108004d500a321000c0386b80006080332b0530c480b0085df0b00002c801c08016af021e3480020522e0002e081070f000384804e080074f50b938802a407964015608002a500bfe8802a080070935c79c80140372f400180d36b4000608015bb003dd080602f32d0001e0800bb718d6ac803a08000170800049930cc1003e0dc6f4004e18680800284e0a080036080157f2ed30484981aaeac00b4a4ff34000201c750000a0800b23abf75c803e081223500034080700800ac17ba9208044080467f001348800c0803a5100de408100080001108001f714244103600808225000a80800e,
  0x80013701143c801e01f98000300800e3b05f460806c08009fd023508800e081920100013480dc080b6ef005e5c809e18bbb8005a08056150046dc80a2080096b107440812a080049300936c80680b9787300000480048886e400140813e0d00270480368ea48000be4194cc02180800c9d0018bc833625523800726ddd74000631f9e8003076c1c8001608019a90068c4801459b424020805498400120f4b9000240802395002f88802c0800685002fb0802808008bd00f4e080607ab0e000124ed2b4001e080cc2b000180805c080008904f208805e221b8c003e05ce900046080119b1f5c848030080013d02c8d4801e80ad98000c97ca70000c2f9b68005c08003f508a6808022cac62c00f208091c900048883f608492cb0000ac814a01d13800420bec6c010808db3c0022283b00004a1c0e3400060802e03006620802a,
  0x80001d0800025086065001a080048b054f50807e01a3e4002e614478000e081548d0005a4809402453400620804c0100ccb080b80800b23077460803c1352e8022e08013f3003474829404013400141099e4002440344400160800c9d0b95c880da0575a4000659c7c80072089babb00001c800408079070022bc808a01f248009003bb38003808382db000208800c0d0ba000100d0a40001408171850009f880a24c60e400d008032ed001974802c0801ba7000d548076080008908004cd06ddd10086037b5c005a0a4727100001080400802a9d002250804a3409b4002e5b71c0005008016af07226081aec2c73c00980802e2d0012ac857608045490049a880640801fe10013e0807a08001eb010c84801c75d43400720802c7700057080440a1ab8005e03fc54002608013f906c1c080280800277128cd0801e6e08ec001401a4f4000c08002a50cc50c801c,
  0x80b48b00688880440802fed00a2a080240ac91ef0000088028ad8998000e0d7c3c001e0800e570f4b70805a29dc64034c08069d3000e1c818c01d604024e081533b0004908006129a54001008001e71a6c4c80369c1b7800a80a42980092080103d0027a4801008036e300258c801208128e100012080120808951003624806e080035b00abe0804808019a9036a9080fa080d945001974801202d9d8000e03926c0040084ed37000084800604b750005608170d5000cbc800a081580f0013b080204bf650002a02299c000a33406805969338e401c8080461305053c803c0800b93130b6480a007065c0050080006b3b65b480b2a0fcb001105522b000940cdab8002a080030501584c805a02fb2000080f93700024087f98001c08059210010b0800c080701f019bd88050080022d48ae38800aabb7540006021408002623e2640004,
  0x2e9e0001e0800617c6417c80480328d400960802a4f001ab8802a0781bc00120805abb0255308044499958008e0c5cc400440801381001d5c806a04d1f0004208071330016bc802c0802d3b0008bc801805e004020414f44402442dfbdc003608c74590000488060080023303c0188062080026500644c800c086520900002c806a08015c10145c881b6098004034208352df0000d8800808000650930f8802a27ac0c00300800d13040f4c802804afc40008080036ddaf4ac80220800b8d93cae080329bfcd4003a03fe58006808073e50172d88036080211301c51c8048674ddc005e08075a7001f8080260c59781000004804e0800da30024b8802a5a8164001c08008690029f4802c16a62c0030ce10dc005ab6ee2000c603ac3c01fe0800b5d006ba8802208089390076a48060080024b00adac80360805053016068803c080015b0eee90800684777c001e,
  0x739500090c77af0000c27cc78009002c8380024080a2430009308012082a4f100027c801e08016f90026d0801222707c000e081d5030014308042081f51100026c800a08000d302d16880a8080a2d100022880240800b5d626400803837e65001120e384400060800053080008b72a1a101ac06de5800100273d8000808055d9002a38802809afb33000018800c0805e8b00117080380830451000500816008007510027c0816ad3df6c0030080020904657481780804e6700078c80b40c5ed40186026a7800840800bcf086e208086080463300c694819608008cb08a2288008629df8005e080154315468c802a1b6d38001a063b8c00ae044788013e0801ad50139cc800a035568016856113800260afb04002a0800f290a5d188168081a9510000b882280891a710000b8809a2f5b9c004808095f9000f3c80c2c0151001c81ec940004808003711e20b08088,
  0x8000e501c39080ac09f803b00001880b05af0e8019c2f0b20012e080077901e70c80c40809e5100059480f003aaf4015e080218502aca082e00949e000141acbe800a608002390800409006415004a080e1ef000b788064186ed00024080005343d7a880680802d65011e48802809e83cb000018800609ae0c003e080158302dce080120801e6d003034802208030df03aba88068080083f002c48800c080065b1dd3508094080178d00d668807a0803ffd05b52c80040807f3d001a34804e0802d8902c5508008080005932cf808046080063d01a784806e0210e800cc08180e5002380814a237d6c003a659bc8001a19a66c00ca080236b00087080da080262906cc04803c08036cd04899480ea09758d9000010803c0806367024ff8840e0816b1d00053c800a08018eb001d88803c080258101fef0801802c760008a0c843c0014b4298c002807c2fc0002427010010c034848000c0806b27013fe08018,
  0xc1cd4005034eddc00220803c0100d1d0804e080f8d7002bd480140209540018080056500cb5482d013a78c04f22e4578000c091b835000040800696cc7c0034080018d01fc5c8030080022300a2cc80060377a000425eaa24000c44de1c0006633858003c080008308000bf051b4100140756b800a208005150424648202067170008c44a3380010271758002008031a9003a28801208742400340800755009804801a080018502a8f880dc020be000ba7085c4022401b6640352080003b080051503ff010006080242900350480f008033fd00086480b017ddcc001013ebc4001e2108b80002080db17000a6c801c0802077064a64804a080038f0047d88040080230906ae48809808030d704f0888016080563901599c803e0805777000670800a098412100000c80060819cb10002d080023861dc00a2080094d6bcf08806c6456b0002e0801e1300078c8002,
  0x105cd000a208f00c00340b453403de0800905c644e8825449b7c0001001bea00026080332b0007f480280800cfb00fa5c800c08032990534fc80b0426814001608000672f57a081400800d851167e08028080162505727080140800295007c18802808000b30a8dc8801a158a4400a0277aac001457c1e4008201d298001406925000546f6208002a0248cc00180800b11023324800c080055129462c80643650c4019408004490b4f4480d20800151c7c948811e080035900666c800808018d100365c802802892c006624a9500012080017f052074804a029c78014826950801c403284002681bec100042026484003c08000610800685034f2d003c43b47400064fb870003286f9fc003c02d7e4003a36c66000020425a4009a080f277000f48801412e8c001960806ffd003354800e0800a630097488022,
  0x8000fb080015b054a090054080481900cb10802a08001cd011cdc8024080020900af8c802613b868005a6e1614003c7b6c1c001608008bd006270800208020b100aa54802a4ee318000a0802ab904ffd4803c0802a8b0031bc802c081ad230007b4804078e034008a08001a50443408090080e48f0017a0815e01feac012a03abf003f8081abe5001460808209d1af900000c8002080026919296880520a726a700000c807a080229d01078081960294b4009009bdd3b00000c8008046534008234392000145864f8001c080762d000b40802004fa800012080006d03c76c800408000bf1c3a9480080ed4e4002e0800c731b4de880a2082b7b70000b480da1db450004c080443f00037880725fa684003208831c5000130800c0800a9913332880160273cc002410341c005c06f2fc001c7cdba4003e088e799000028800c0800059086000806c0801d5d0012988028080006d0fbb088044,
  0x8003d776434c8090080061f08006d300330d0008073fdc00760a6578002408001fd5ca2708024080b7d1000f78803e082c97d0000d48046313e00001e0803df3000a4480060800503082bd88002080230b070c24803a0806f17001bc0802a9625bc006e080003504c6d080040806c650021a880d208020c30e75ac800e088f9770000b8800601a71c000407f9ec007a0c01c001ba08078dd016854802a036a6805a8080e417000a188010082b89700076882ac084e54b00003080b00805eaf00251080520800a6f06273c800808082930008cc80340804133003084803c0803c1101773c80080812adb002714800a08005a70cf408802a080239507b8f4800e0800a8100da18800a0ed66c00146611840054091bc3900002c8010961044000826ee140006083dec5000068801e07170400a208003470088b8807208022f700113c801802b654001e886438003608077c5000df4802408006f7042634802eb5f7280018,
  0x802ccf04f05c801802aa5c000c0dd79c00080801e0b00308c801c0802405005c1c802a0806d25000f9080080800e6b00410080d6967eb4001a080036d00cda0801208009f500e6a4818a081f48014001bde800b208004c70132cc802c19555c001e08f16e5000010804e084d9c006a08008ad0b7600800608006830e610c83e608000e90395488160080022365e188808c68e690002408011f5000f2880521ec39c00f869583400400801bf70014ac806e08055ed0012c8804c080766300ac808026080164f017a1c8082086a95b00003080cc0802f41001098806008004c17c9788804a2f1bcc00a8080033d0a74f4804808002330bae5c80522f994000541abd58000c5172000002100007f6746748048080899b00425c835ac303f801fc0807f630003c081d608002dd006af480462302f8008c0c86900120699590005a1f98ec0028ccd0a4001a0821d150006588022,
  0xbcdf400b28745f0001a081f9fd000364800603ad9000b4080c5ef00791880340303c0000203e584007e0a99c0003408004c7019d2881320b8d7c004208006f100315080680801f99001820816206946400f00df63400be08000e597ed808218080022d066550801e0800fef0013ac806401b5c4003c080765500ef64808408006ad130e84806e081dae900023082be088c08300007c80240800b5d00211480660800397011c60800c08083ff0065a8801659aef400361250d000540826c270008b880440801aad00f280800408032e9001bd8807e0815f2b0000b4800c5237ac002a08002695b74f08024045588001e0809f3b00d05c809009f96c000e08013d5004090800a092fac003e08317170001408070083c22d0004e0804408088eb000ed880be08040b705454c85ea080139f034c28809c08001f3080065300749100940800dbd001c68803202e5dc000a081b98f000150800e99779c0010,
  0x25a588006a09ea0c001e08008f913c518801e04db5c002cb70d24002e08a608d000078804a0804a8f038efc803c5ad90c0042848078009604c50400dc08012b5110bd4808a0800565018ae0811039f940058c08005cf1e29b880660800b1b0e48dc800c08010bb032d24800e036de80024080732b0007a08010080006b2bfd40805a0886d010000b48044b1296c000608004630c1ca8801e080079d002df480040801f49020f7c801e080055108005c9006139002c946de0003c0a71bbb000008801c0801537045c908014270da801080805789021748835808000715cb18880620297140018083bf1100004483701fc11c019a08006ad0ad780804c08002f502c23880320800b03006fac8010080037111739c801a080149f333a10801e11d244000a0479a0002001fbe000520800c070068ac80360801a23003630804a63151c0016048bd0006c10000a7045a08804e3325d40014,
  0x80236b067d6480420800b470ebe90800803ab20008408005d108cdf880282fa1c8004a0808a4f00301c809c08024a10f8ec4828e111320045a9d1f7c00c8080686300047c800c0b116c00540800acf0126dc804848443c000a0440e8002c512860001c08008050a4748806653b32c0026080438b004df080760825ab3000474800e0ebb5800a0076b78001e0842dc00907625340032080031d005a08800a0f65340006080a2b30007688036639684001e081ffa5001140800606d0440032074930007e080118100c54480940805453005ebc80984dd94c00520801391003858808a080075701467c802a1dcd90012c080013d080031300cbb901040800827001ff080de082f0690007ac810c080001708002bd570175014601fd90014e080198100782481860801d1b03a878802a116f7c009e038998001e13fc0c000a08041b702c65880081ce3c80018,
  0x33b000000a08031f708e8248014080363b001564804e3c1648003c0a80d000424fe8bc0084081a0fb000b2c81ea0800c0704a79082600800a8b571090814e0cd4f4003208003e55f8910805223181c00ec081b4af00008c80a00f4fec001408049e500c83c808208000a31f19b8804e08000a709cef480504ab91c002e08005b3011370805a0453cc009602367000060ef934006209a6a0100002080e80800a21279390804a461294006cbc74ac00520319800024080011bb245f88054185eb0003845376000ae0800cb50038b482260824c1f0000a8803008018071abde8803883c8a8014a08061cd001bac82c2080041919cef080f808009890d59a0800c0800b5d26eee8807e0658c400701ce6e4001e0800d0f48a8308012024f5400e6080089b0b9780807c083bf0900010880060800313004b3c803c025ddc006c080013700e97c802c080265900a4a48010,
  0x36858000c081d30b000300803808005db003010803408001b7009a3880c208646610001e4818a08002ef03957081ce1a762400140807bef010b1c80220862c330001c8802c0803c430005b0811e08000b313dc04803213e790000653177c0028acc9d4006811ff8c009a788df000060e0ebc00240800eed001464801408004ff01258480960955b6f000028820a03ab140034080beb500036c8054082211100018c80141e5e3c0016224d90005a080020b01dcf482e408100fd0002e4842408005f3005334803e0804e4f0049d080241ee968001608018b305f67c804e080001f080002507bb41004a082eb310000948016100007f09de0080125d0d5c00020f44a800100800871001c98803067d058001e080074b398d248014083e6a100004c807c057cfc003e1c2880011808002bd0092d0812c080334106b1d8802c051260009c0a6ca8006a0aed44002a3e91c00020,
  0x30924c02a602f9d004e80802fe70395c0805404e87800360800bcf002354800a080065b005238808401ce9000960800c5b005ea480360801741050aa8802c0ba820005a08ef8f900002c80060801169010ba0802e080107b033d2c800e0800e8f053c4880360800a7b0a6204800c0804c210031ac804c0c4a7c000e38b970001808035ef0287008022533184008a0329880072080188f00d11c803808021fb04165480b805637c010e33751801ca0f2aac005208002c500813080722d8cac00140800443003bfc805208002650d52a080e008050fb008720828e080644f0002d480ba03b1b0007e080006108000710375dd003a08006ad25ae20800e02188400280800abd077dcc8006080e5250030a881080823d830000a880507af5d800e40800dff01603082940800a6722e778806c09c1683000010811e080a75700269480420800067026250804814af600012080158f058a348078036dbc005a,
  0x2959c0023a0811f7d00497c802208006d31f87c88002080f8f90000f4803a08155fb000c90800808001754fa380801c052ba80002080206300391c8064080f5d10031748072b728f8000605eb3c00900f58ec001e084c03f0000308126a2582c00b030ff9400580800e3508b9a480a20802dc500303080900800053080043f06303100140daeb8000c68ed90004e08000e90cee3480100801ce10361ec80d208006df0028b0801a0801a6900125c80780da9bc003c180000dc5f47cc1fe55f118026235e6d4013a080036d04e80080b408242b300065880366f664c0016080029513ce00805a4192a400620804c0d000e08811e08004b15381f4802c04b674002208022bd0afdd0801e08031270012b4803e0536f80030800888008e030aa4001808024b503bd548014080383500043480520e2680006c08007b50c6ca8800608009f5076434801e04faa00026080a993006254801c,
  0x5a37b000320800de5006614800a080015d1050a880ea0344ac04b208006d34609a08060080085f00c62080ee042444006e08018d7001208802a08002e37e50a4803006f6c400820800b99002c708038aa3b00003662a44c000a080631d00c78081ec4f1b68004a09212c0028c6e85c00080802c9f002804802e08378a90003d8810891b9d800420216e4004201a34000440d9fe8000a20024400c803dd8c004cc56694039e092b97b000040804c087cadb0000788014080028d07fa808106080020b01a3dc8078b3de1c001a080219701b9508028080245f000c00802c1fcb28005808005ab004a88800e0802e9d06b5ac8064080110b23622c801a1be720000408014331048f8808608027b30009bc8036020ce0040208004251c056480100d937400240800eb710ad2480480872040014080098521265c8030070814012616d99002e8,
  0x80061704cd408026080014b02cd2c80b401c5f4002e08001f71c34d0804208023c90059348030080071f5661cc80b60609200006a8b5c4003408185690001ec8066080064d7d33a080900800029080020b09c30100200803dc90017c0801c0e7948006811b658000a08007090025d4801463d934002a08087bb00312880244e66a0005e020de400080c709400a8080285102392480d6080078d120768809c080004f080006113b5a100d406a6d80064050490008404eac8048c20c19000060806e3b002d0c80064124b80008041f18005a08020b910804480481fdfec000c04f244001202d93800040800fad2bb5a08038538090001294bbfc002a0f92180012081b67d00047c80600822f3700100c802208007454e5910800e0afff4019008026b3011de481ac080067f02c68c81a8080116f03423c800601c3e0006e028064002220ce800018,
  0x8012df17a550807e08019a90f00dc80de259ee80046080241900414c801208026150642a8801e0802197008a84803c08010f3015f5480081a9fcc00a025c32c001e080037100e2c8802c1901f0003008000c708000fb01847100040800761003df8801208059170027b4804208066f5006b40805008070c701622080040805f570012d880ce0b795c00ac7bd73400a80802f090088bc806808090b900a984805208041090128a0833e08044bf03a3e48270502964017808008ef001c2c8012025d10003e217a24001808b950700002c800a052110001e24b484009208010a5006e3080c4080152b0531d88098080aa150004488034080058fc1bb7080129577440032134fc8007e02a334009a114cd800bc0f4100002808102370000f0804408007c30a54e8804608000ef185cac8074080655f0124c480ee0800e9b004de8824e04dbdc00940800a67bfc7b4840e026f2800327433a4006a,
  0x807bf10003548036080232f019d5881be0803cf101807c80f00b340401981351f4019672fb10005c5fe0d80096080023b0297d4803402d87c007812ce940002080155f06dff080be268884006c03099c007e2b75e0011432ab88002c3970a000b8a5a710006e0802195054404806a4d6f4000e635630c003408004eb0e76e4805a08001676c5b38803634ff2c004e080481d0006f0807e0b309400920800fbb352270802420537800160805f35012c848044024a7c005e0800a311000f8805608067cd000b2c801c09b5c1700000c838a0801e89009f0080147ef188001808011a74cc1a880d639bab400aa08005f3002c78800c258a700022d1ae1c0014024d8400400800bdd0d61ac80021cbe600006a352b40046080031d23cf58802608c594009a08008cb002808824e04cd8c01600bcde4006e,
  0x800a21005054801c09192c000c0e889c00440803a4b000b6c80e40807115006cac81c00806ebf000dec81a002594c0166080166f00a8308434082a63d0004e880546727000010026fa00036080c7070029dc800c0807e6700e5a48038ce51e400120486c800040800377008640803c01d3e8001404a4e0001c0801d4100133880080802c0f0b8b8880821399a40024080e1830004a4802c08003cb077a2c803428e024000e70e7300042080e1430043e480940800883066ce4810a537710015c13295800e2080009502336480ce1cc1c800940805dd7001ad080785a2f400236084e2990000a480064dbb6800780802051005308809a2ff0c401ce0820167000078806e1b41bc005e080026b00aef080245ebd980012d4eca4001e08008e960b958802c08017f50034f080ee08009433ba54c80e004ee140042080092500df70803a04d76c0024,
  0x80119b001430801e054a7c007e08e8f15000058800a1dc97c000e0801ddb0031b88060086c6d9000188804c080258d10a91081701ca4b003d0080040908005d10060f100f6326a2400aa0800fb30049d08178080169305a3c0813a1b181c004c05a0b4006608c8bb50000188024224e20002a0801d4b020a6c806c0801e0706225c80207f0684001830c82c001808017b9000fec803c080b53f0054048018052d5c000a279c18056a56b824006808001250763b4807e080c8db0008788016550b5400129bb90801380800815068ad88036080014b1a41bc80180a82f4000208005a7922228804808029ab004b38809608002ab2f1dc4805a0801307031648804268920c000a080183b03b730806608008691ce51c804a080f56b0002508040080296900ce10803c09fed8d000018807a301484005e767508002c0db670009c0800397010fe88006080025f3ad5f4800c0807e55000454800c,
  0x81610b0020e4803008009e3d43c84806a07fd10003097683000320800c11001d44807608007d300e2e0805a080078d2f637c80180800a6700200480060800dab055410803e84ae3400521000013080001763d891040a08103e500086c80060c0c500022080293f009d8c800c609d5c00120800199177750800c08003132d1518804408153490000d080640807bb30196088002027c04008e2e92d80074082033300008080d20ef64400ea080484700518880161af46c00d80801543000fb4820a6e27280012080015d08001a3053d5500a4084537f00038c8096060980000a0a359d500000c80a801af4c001214ef38006e080121d00b3ec80dcd3e4ec03180cf294001408006f1c69a54804c080c3d30022148060080009d688644802c080adff0011548070180000d742c8c800c16395c001a21dab0002208000c1080065b01d6c5005c0c75a4003c8cd7f4000a07a68800ba086cdaf0000b48002,
  0x54860400748306bc00480816add0000ac804e0802e7901d5608004274968001e61b81c0006080161301a13080440753080060080574d000508803c0800c891e133080060800e27003df4805a08004cf0eaa10802808000df01554080ae080015d08003a1030c2501d401ee1c02880802c9f002b5c803c369f8402fa08001cf59334080320a5c2c0060021b3c003408000590835a4806814da94009015865c002408011a700412480064be6f0000408002ef0259c8803c01a3700014080044302676880540a92a0001e08001df784c6c801008016e100207c807401bbfc004e080609d00b5c08048080281303b33080c002ae500048298160002408195d1000208801608c0b770000548050114f4c00160800fe907e060801ea8be74006008042070013748002026920000c08025cf00452880783e6888004e598a8400b4084d92d00019482d05e46e40198,
  0x800a3101eac48004080006d056b8cc06208c7133000028806c3f181000e20e9cc4004a0cf0b80024082491f000070802e081a4530017ac80861a38880036068134001608934430000f08026080577700ef6c802e29569800aa080166d001b4c840208003f500e5108166084aeb700017480020800c91001cc08034080260b088d28805c08006a3085d608010036600000e086343300004480760802beb002d188096d5c84c006c080184d01b1d4814c0272ec01660568b0000c080262902a7c8801407a050008a69fe740070080006708005a702dbad004809869400500fa4fc00280839c7300027c8056021c50001e0807e0500044c8066055c1800760ab48c037808082810039b4814a0801c8100c408802408000c108001670147f10014439a78003c08037a3010c9080a8022e80009c01a55801440800347006140822c919068009645e9f40006080058100cf90801e,
  0x8000df28f7ac80e410872c000e3beaf8003a0826b3f00051c8008080008925ba34802a02e100012c0b02329000008801e1430cc0016114e40004a0f34ac0036080028dbe6dc0805808007b50f8070809803d060018408365800800800b99b05b98812408003a90069f0813808014330837608060100002b07c860801408016d90019e8800c25d960002a0800bb9052604801e0802b3100c9d080a6695664010801fcbc000217ef7000f438f028027c896d3000e40801ec5000be880380800713027b48802e08168ef00057c80140801499001b64806001b4f401800805df1002d74808208392cb0006308024080037104b528806e3ec45c003c3279a401a2027870021c2cd7680020080101f0281688012080378d044344809005a47c002e0800d1303604881b008003fb08004b1004219005c080112d00cec080160dc3bc005a7df8e00038080136d09b5f0804e,
  0x802867009b648002412190006620d5ec0060081715f0011bc8162170000034e2ef43c012611baa801fe133ffc0120131da4005208007eb002f888006087b69d00003c805408012c105523c804e083be030005888014080063d006d4080a6080181d0015fc803e0800035084aa88016080195b0027b4803c4992fc0030080722500585c800202d2900076080bb910003848050081afe3000604801cd11174003804fe7c002e080a3ff006ea080720800aa900161481be08005fb05690080a81ef4d00042080016118052c802808004250b3bec804e080018d28ecc0800c081d7eb000c1880ae0315fc00420800b233012d8804a0c927e700000480ac08001a306221480260811767000350805e21c054006608002f94c32a880300804963012618824089e4b801d604241c004c0310d4000830f55400fc6ddaac004608002ab05c8b0802c0801e4d13fc5880480d8c980016,
  0x8032b301547880e40800d210022c0801e0807a2700092c803429787c0048080013701b4ec80247082ac002402012400424981f8003c08001013b9700804e0800a670026c4808c080830b001894802425e85c00220687c000247f7ec80012388044003008052b1023ab4802abd54600032080008b07a264803a75bef8003e081580f0000bc8028081348d00032480120af938003c080191b099a20802c01d60801da0815a1f00069480347ca2a4015e08022910023f080d609295fb00002482a208127070002c081000801a210213c0817c4d65d80060080047f05e5388036081212b00032c808808dfdc300003c80020abb98001c092e50009008003c75c6cd080c608080410002dc8212080010d058900802a080089f060e6c80040406bc001808039230328448042080acf700bf70801e08001c9080051501b415001a0801d35007d8080280aa13000a4080545f000b488082080055d00327c8048,
  0x830af9000060812c4940e8008aa9a844007a03fc80045659adb400b40d1f44001603c240006008003f11f6f808002080122b00fe0c80160809073006a50802c5ad3d8002a080016704b1f480900db02c0088080ae4f00198c809808000610375d480fa044a30000603db0c00060e716800120802033009b34808a0800011080003b232801006204421c00244f60cc00061a8d08003c08001eb05221080540803c4f024d7881540869e3b00006083f008016c3000cc081701d5ba001180f87f0005a080166d2a1b2480021b6568002a080002f08006bb06b8fd001c080120d001a34801a0817513000548800c69d660005e08012b5011d9c8056080397d02465880ae15a79c015008046e500e27c8022066d98006c08005118a1da08014023a08001c09d4400062080014b080016701110500100c11f4000e070fc000a60800397178d0480143f530c05e2,
  0x8001bb00c6308038b535e0003c0805539000cb8808e0bb74c004e08005e7002b50801e01e9fc004225ce9000680802dc500056080100800ae5001d40806c83af780042082b7750004d4805c032924000a08001370800509026d19002a0800eb70093b4804208005d50075c080d8080b0150006f082ba083476b00004c800c08c5cc001c080085dce76b4800c080671900026480546e304c003608042230107a08020080013708003350261e10042cb3144009a080d4dd000978801227da64007e01e108004a17e6dc00de4255280388080100f4f5eb880ea295764001a08004430800685004ae1004201ca2c00041c5024000e4a2c58000a022e24003008003711652c4800e077db800cc123bb0023a080464500061c80f618ac7000a8080005908001c11256e100160804ce702255480064502b8003008001bb0e8ea88018069198000608142b50000e480209727b40016,
  0x83a6fd0000d88092080578900e4ac80fac2565000120800f4f0314c4801a080bd410010e880043c3db0000e19b1340058b05734002608026150269688004081396f0008d080741f5b78007205a4cc003c0806f3d0029148058027ccc00120800269010f08800e20bb8c00280ff20400025f045800180834cc30000e880a00800fe90026888326081cded000c2c815064c18400a81f371402520800779441cf8801e083b2b500030482400801a7b0a0b74801608000f10800119015bd1001e350124006e080658d01aba8805808003d700481880180801ac9079098803008003e56f2b38800c080080500630080141111a8004608000fb08001f703299500380808dd900b50c80b80800083046cd480b4174f0c006c469c2c0120931be402480657f4004e082dcf70006408034080018d135378805a08af9c100006c805c01c834000407686c00420800ed10571e0807e0804c010004ec802a,
  0x80a0210005d0800c08009efb7a9f880080802443060d58800606aa8c000a0806377007d5880300803413012ca8803825fce80016081f7d70008348002080a31f00812880580882427000078806806909800cc0802309004370807e080684d00e6d480060802149002918805208db34006c20484c004e1d4a50002a080084113bec4808003880401240800a6f03da0483b0080bb69009b0c839c05149c0016b87130001818aa4000300800b3f154020800c0ef148000e080102134b34c800409bc040024071484002c08022ed0078a4801e07bba8001603345c000608008e10239108002080e0d70011a480520807f6d00e0e8801844686800746fabb0002808004197dac0080380800bc300f73080ca08024d9001e6c80500e713c00a6080004f0acd70800e081fd210007548154081330100089482e40819bdd0003ec8166890c88015608001a3080023b00a195006c0c40a40036,
  0xbca53000a6518f04004acdbe30000c4dcee8001608011a1020eec83269e2100001e2239c40024080591700130c800a080033d00e77880180803853004a58807ac59194003a0f2bb0006811ce00006044e34000d80a25f0034808509b7000100818c080004315dcb8801842d23800582a64680138040c9800c25aa75c001008009850074ac8042059d30000250edfc0052d4158800060800b0300551480080800ab500331480180800b51048fd4801c0801951014ab480a2d14600004e080027702a06c800e08c3f800300801a0300768880300802add07cb288022da8584001a081eb6b0002308058080e0f3005d60800c036498004e0803ca700053480783fccfc012608000bf08005090167710008080727100bae0866696c32c00ae01e50800c008005a70dd948809c0345800028080364f04a3d0801e1117140012,
  0xaed950001e080098901056c80500805585006754803c49c07c0006080085301757080160845239000234803e06462800060936c9d000014800a0826aeb001068802a0809ba1001e848050026c6c00840839be7000184801c080078d775014803c080013706504c8030080e34d0004748030100ca4000c0801a8903cb7c8002042440002a080283d015f7480a6080052f009ba080de02accc01100874dbb00007484c006435c03780806caf016eb4805c8268c4000c972194000a06ac5000060a442e500000c800c08002514875248002037a08000c080402501ebf0806a085394100003c801408014e7005ec4808e0805e27009198802646da340018372b3c0012080dbeb000188803c0802419001100805208085db008e2c802409c0cc002a860940002a080025f0807548026040fa0000a080013d039294801a42c398002a02ecac000a0642300014c80b18006c,
  0x1146e4002a8322d8000c080e917000de0803801c9d00028080065515c6608018080030109ad70801208253d500009c80661dfd00007e08342310007bc80c016b5c403aa08000e308008bd0126b1002808000bf2c73608030080c385000180806e18a49c00100cae84006c02748c005608083e7000400809c3476a8006c08019b500a0d0801e03c4ac00429fee9000346b9478001e04ecb4001e066f30001810bd20001e08006f10893f480540800a7f0056ac80600705fc007208009492abbc8806808001f7007bc880b4034d20047a08003050800449006db50372081f4bd000118803a08180e5000204805465c3ac000c08024f70602948050080f40300203c80103754ec0084169764003eba1db000460803bcb03adc4809033546c0002180a60003a06fef40006081f3fd000f6080063c990c000e08007093fe3388058214608000c,
  0x803517018e0880280885eef0000d8802608003ad00d69c800c7ddc2c001008001bb08001fd0126cd002a08020b90629d0804435dfc8002a0800fb5001054801c517dc40042b50f0800360800a390faecc8038037234011249ce48008c080050301070080605e39c0001e08015b511f974804608007796506b8802c0800ae70043608048083823d00019080dc070698006e032c6c017a080944f00a9e883d8caa228005a08011a500c55c801608190d30001f880301b83b8003808018d10026d8804008001fd0a7a18801203b13c000208001cf080049d019301001601c524001e5451480024086c6df0000f0805a080201100099c8054021d44001e0813ee5000cd880600800a7500dcc88026080026b18173c8144080174104f74480de077e78003a08007cd045bf480e40a86240048080081501104c80200800755022e0480400800dc700444c800c08001b1009c548012080060d038fa0801a28b1ac0010,
  0x54eec0006d8d9c00022069c5400120342a8000cc9ef40004201d3940012081bb51000c18811031c1a800d6b5581c006808026830013e483c452499400148670d4006a08009f5a17fd880e001ce9800640800df3002f108044083f9c50002f88022080068574e29c80a40806d61003c04803433d8e401400803413000a64810806a924009c29e29401ea0800053080009702c80900260f0d6c00060804f6d01be00804008003e502a48080240837df5000228805a0810751000aec8086306208000c0800a6f004e20807c08279a100073880060cd35c001408014e305107c8052080e0f9001530804e0800a9f002634808a08004bd0082208042080e47100014483d4d80104003606a40801a8080002508000597a93e90260033248001201cc9c007e3b0888002401a270003015629000540a1678003404782000240801b830009d88020,
  0x80dbcb007620801202aa74000e029920003008004cd1aa2c08054034b88007608221b700087c80c60655e0002608007e100691c8010049e0c0032080e197003310800608064f7000794809a080048b036b1082480815ddf00020080ae0809da50013f481a416b184015c039a1c000a0825ae30004b0804a04279c02ee0800e1d00c2e08004085b8350000a8803801f288001c08038c9001e308038211d0000040ca9c800260b541400526ae9a800300c87a800505b96b8000405430000060800355098cc480ae234d9800ce080b0cf00134c801c3f221401463382a80376080019902441480b60802275141160806cac0508005e39b76c000608001b108002810137410050541960001c08012b3004638800e083fa2b0001dc80ac0800edb08b47c804e080fbb1000138801a01f65401000800de7002a5481b8080591b0004048060080187d1189248054,
  0x8000df080013d049da1000e617644006a080094919e930802424b238002a2d912c00446541cc01f2080370702e31882b60800071022adc815c0805e0700378c803608000a308001d303ebc9001e0805e49000cfc80680333a401560290e0002a3cb4f4002e08001b100ddd080ae0801a051351a4818893b7f400126eb3a000120859e9f0002bc8004080193105f1b4807e41629800300838809000138802a233124006c08002e71f0c8c806e080074f002b1080cc132cc8001e0800239c1c7cc804c08026c9000b3480327e7a8000180b3ef00030087e493000050806c0800dab10a1c8802a0f06f400540bfdaf500000480060800373080047f00479100cc062c48016616e7740122062a0802560873f3d0000b4848008145f30018548008cd0fdc000a024a68005408001a301c350803c080021d080035f01300900145e8010003608002dd01c2bc809a0801b05005d308026080029333043c8082,
  0x95bd6d00000c8020028024009006ef0c00c4080059502928c839208006bb002980823202cde4006c080d0cd008b148276081e28003805fe580004080033b02ffa0800c5fa708005402a3600024082098f00061880cc080010108002f501dac10014080092300ba58801230a57c00240801b4f005204800408005570a49dc801408138470001ac80420801307001718803c0f508000d8498b900078080802300026081a808008690e679080a23e20ec00800354140022080092f0028988002085c24007c9e28b400200801981008a34804e080a9b10013d08034048198005c08000d30800305065411003408101890011e880ce01bae40414080138100be3480100800f5364bb1c800808040bd0127ac808e083d9e700025880020ff9340042080029509a030809a0816dbd0013a480380b9f9c008208131150001f88072318d44004e06e988003e5c9cec00703a49c40096,
  0x42935800dc080594d0021608114a02a0800bc080017b1e43008040080756b000480867a034454000a08003f514ee4881a6080071f002804800c082ad1f0000c4801208007d30055d08010081417d001470805a080065b0615cc805c04252c00540801aff013f1c800416488c006608e87800180816efd000138801808000a3080038f0417190084080011504f380808409ec223000018800208340d90003bc801296b210001c46b1f800300800a1f40123880240803d79011af0803808002cf0aa500800401e3a8003043dc88002a9fc8ac0006080018545cf18800222bcf4006c5e699c020a8c7268024c08023bf008570806408017e102668880080800e2100dbe880160801fe701ed5c800e08027c100355080b2080080504758c8060080004908002dd0e6695006008223af00033c80620800377046358800608539c5000074801608006a10d1b508012080170f04a03480180806c7700068480c87d932c008e0230100012,
  0x8000ef9e6af0800608023270018b48044080091d458eb4802408423c002426723c0012035f38003a081e3400080274f400520801087027d808014080161b00c2d8802a08016930083d4800a0800c9500a770806e7d1fbc0024043f540150081c04500011c807c293e74001e0809bc5000c18805a0564cc003875760c003a099f6002546f9268003cc8d9400504064bf8000a080685d0078fc8012080061702df00802608004d545a654802a0803661000be0807808001c10800287030a71001802c1400004027b88000c07f9e0001e08007c30b0bbc808c080acf700026c801c0802cb303df8c80022511b000160800c41001404804214bf20003c08001391bc288801424fbc0003455174800f80815d9d0018e8804c15cab000440a7cef9000008807e0802c390031cc8036082a4d90000e080300804f75000500800a0482c40048090cb40002,
  0x5d23d0002047d5b00030080321d0043f08048a39b20007c0800d1f007248802c35dfd00018828220009608005091439cc821c1b7654022808005fb18431c801c0a6ddc0012035bb0009608010bb02e194804e0809c4900040880b40800137709da08018035f10003e0801bd712485c800a08000c181b3a08038842a100004035358001a08172810002e480be03b53800202ff638001c0800049065b80808c0800a31003c28803408014d50012008012abb54400020314f8002808011a50b1b88803e0803b9b03138480060800305014f00803008099310066a08034080467f008d18804aad002c006a3d5db0019808001e73949e0800c11956803f2080006d080028102dc4501540803ea10038f4815608003b9017cd0801408007c90161d88060080024b04d03880369c542c0030093cec000c1e587c003c0511b40024080028714e30480a608065930007c88144,
  0x77dfe400262779e80042032644003c048efc00064ea570000a026a0c006802842c000608003970048808096d6b514000c983f44002805097c0032095ff80046080015b10b48c8056031f900048080568d0008c080fc087b6c1000188817a0800199042d24820a474a4002100800c5b57c1a081a808008230055b0802c678c38001608099410001a480444066c400780843f790000d4803408001910800337050c1d0012080ef9b003f7880662f37e400a20804e0b003438800608023bf0008f480cc083e49d0001d4801a08000a308003b90a1961005e0801a03004eb4815621f198009217131c004608000a302eba8800216dd7c002a08004a330de7080122d5b1c000a097caa300001880243d8390006e0800a7f03d89480340801d530025bc800c08002cf04623c8048063cfc008a8be150049a48a8dc004608001cf09aa108002081e44f00061c802e,
  0x2cfebc003008006493028d4801e74aa68001408011d7048850804852136000280434700020052ab00036080c0f100016c804805143c001819a37400761ab518001a080085d3a6064801e48ac18005e0ac7dc00128bc158008c084e5f900005081e40c1008060801b6080124080b629000690807a071b6400120800dd33036f88036b92cf4003605a4000018b6bf900070139d1000060a02e40032029680001608891910000fc800645d578003208053ab01fabc800a07fb30001e08021dd003d448036080061705716880062b58c4003c0802e85000f54812e026368005408008a500ac60800a0e73b4009e0802f05001f10808e08009c703a73480e404c80c05c4080164f00389482400800b5d1e045c8030b5de440096080ae4d005598807408004bd37fb10800408081050005588006bd36e4000c,
  0x807a7d0001ec80c8077014004010d21400380b332c00100801247016b848012080010d074e0880180800377023928804408000f102d550801e08011450017d4803c5a418c000408002510800443009745001801d3f400560b482150000088058080181301b2588020020a68008808010f1465348815c0804c1501e840803c46e4680036083a07b000324804208003e500a51880de08002d70383c4805c029e9c01980964c40084049964004c664ee401a0080069d0061ac801808006d9350f5480240801a23022594805e3655e0006608002330438b480322ce3900030022610002aabc124009434703400380811b15000694813c158cf4003c05fc1c03240834093000084800806b944004e028b40001c28dad8043808026ef04561881086790c80050080282101fd0880300aaa28001608001bb080028100c7d500140804db103022c80284509b40078,
  0x24a340010d0d2a4002a080056554add0800c0801cb7016ab88012080f35f002364805008005c983b0e480900d750c001c1a9a6c0140080108506fab48016080059518945084ca08f0eb1000014813007314c00ea0854f550002b8800c0800301080048b01383100c808000ad01ee6080f0081855f0015408028080006508bdd0805409b148000602637c0014051cd4002ad05bc000100836a000020e6c6c012008004a30084a48016080267b0b71b080022b978c005a0800083080060702c319009c0220400066084f643000064801808034ff007e1c80048995d4003e080004f08000df03cdc1005808020ed0009308002080045d1841ec801208283e50000b88090a1cc68003a0808d5f00119480369bb668000e082552f0001e4878c080e9690001f48030080016f04a744802402f5540022080069d00f138800208000e5080021d017a35009408066d1004284806e08000b301afc080103509a00078d2d53000d2,
  0x80009708000b51422c1008608004930b399c806609c709f000008804208001cf02420c80181f5d7c00060803ff1001478801e0804283055ba4801e08008ef0093d0800a0800c5f0041dc80080801369000b9c802a085e6d9000028811808010a50be0c880720803ba501824c8146080571f015ba88054124ed00082080148d0dc28480bc13e5a400be080036d7d1c78802408008270185d080ce030ea4002e08006c55f52a8800e08018771b271c812608079ff003a30807e081fff300047c81440839dfd0001c48286181740000808029c3000d3080280804e350008a0802a01f044009017e3ec002a112308000c9a90800006043d9400d20a5450007a08002951c69fc802a0801247018c9880c01152f80024236540005201e5c400600800f2500318c831a081aee700009881c80802e3f00a8088064024b70003239edd4000c608f9c00be08585fb000078801808001016ec868801a08001df0a274c8048,
  0x82857c001808006850aa04c806008032170303b480ae0804f6d0005b8804e081cf2b000a148002080975b0001788016bd90b4000e080c82700038080282f6010002008016d3012070801636567c00020800c0b01fb40808a31915400580a73dc018e0800f5949a120805a0802cef00b8548072080025707f29880580800985046ed882243aa5d002d608004a306b30c821c8acbd400a008074b10003e4803601cec0004806a95000149f7798001c183330007e1af93400120803aa90057f0800c08035d500cd98808a080c0b5005964801208001c9131fa0803e08036230141bc8084080032b080059f0095a500720800455181b98809c0800373005bc080d0080007f28b2a0801a08037010030a4801008070ff00063c801a080c0bb00048881120803c0101b2648042080162500177080fc027d6800f0ab0e580050080d5b5000188803c0800b9b2d7c0080c00800aa9bcee80804c61a8c802340806f4d0004808360,
  0x803e0f0129948004080332f002b8c8042080a229000168810e045a7400440806ccb0017bc80600662e4001206ca40006a2316240048029e14001414fa6401d80802ce902f3ac805a0932ca9000030801408274f1000098801008bad670000a88066864f8400a4080016168b54c80820809f4300045084ce0803db5000abc81ac087a04002408001cf04ad7c800a0800a6f14d36080c808bdb00028d35b40003c05bf0800140800b03013960802a08011ef0063ec80a8a541bc000c093a021000014805a080261500d1b08012082c89100007480187de7bc002808000fb013aac80304d31cc00080435740034bf9fdc003208003a94e7910801c08007d300406880540836d75000210801a08004bd1e994c82828d9398020808001b10e66b88200221cd8008238febc00bc044c3c00d601da00006228a9b4004c08008db3cfc2480026be2200076,
  0x298cf80056293b64007008004b105c0048012080006508000df116689003029deb8005605176400780806e4500041c8196080445100438080c803d4f000de08707c000608030d7013f48800a0800f170ea68480720778b0000c08097430103c88042080006b6f5f048086080042d0391188036141e8405c818fe1c0018080b9e7000144806208016f903b6c880820802e3f02d6cc809608002ab0afde880480837a6b0003a8802408002a1005610800c0800dc9002c888018080059f0377e88074264620004e0808fab0018dc80b80803e09001c8c80303a96d4006e08004bd02e5b880280801cc9007788813408047cb004160800a01d4540002080dcbd004948800a0800bcb001eb4800e11af98003a080c24d00054c809267df800192080028701f9dc80c601aa50050a08bd39100002c8046080296f01a070800c080142f08ea5880860b1b8c003a0830f410005b88006082148700138c804208005e7010878801a,
  0x2395b80010080020b012948807a08366c0082024ea00002080703300f29c80fa1de87802360804b1f001834802a0814ed50005c8801608005bf01f50c80122688d8005008001b100d77880a061aaa800120801ea1000b3480428c9430003808000fb2427a0802206e934013a173ed803ea19e9d4001ece05b80052718b840030030d2c00260800d692d0bd8800a0281dc000e0b1e080048080033b00ad38808208012291cbc6c80360805441000f188006080207d000bac80622d13e800240484c00022233db400120814863000258802aa723a4001202b7a0001808000d3113bb08024173298000c58f8f0007408017950b2c8881140fcd40001006252004c4036da80052080170f00f414809c362ab400a2080018d031038800e35eb74000a2c3fb80014029c600018083365f0003b0804c,
  0x65fca4007c08014bd016f1480d2cc0228016e0faf2c038608006c512958080844c99e8006c8337e000120801a870066ac802e03c360003005b440001a08004d5aa683c800a08000715fffe88036084be4d00006c80021602c800100818d7300016880262267240156080092301cb1081900801e3d024450816a7bba8c002a080260f0054288018c9c478000a080aa570005f4808c0eb0c40004080024108005ad00ed55004e88ed98003e080a723001ed485c86780e4004208001fd036408800c08000590b9a0080120800283175e0c80900802d3b08d4d4800c15b664009c080102102e914800808028130cc4dc800619bf70004202722c00548f9084005e08074a7000648803241237c025c0afaf401c423f5cc000420d6e400020516f8000a034f44004808017b900207c80064d1d08001408002938de0e0800602206c004e,
  0x1b30f8003608016e5001fac802a70b74800280804681040d8880900805d170003a88006080161b003684801808003cb70299c801a0802f27000ad882a605cac401020800c41016238801e08020fb0dc76c800c0cebcc005208041ef0046e080420800097019a64805a42af68004e08012c10070ec802408000e5025344801808020e705073c809027c06c002408009551a7c9c80320800b1b0036588022080483d0016ec8044083022900010482260828c6f0006908050080004908000c5077dd100b808008510020a0808a561cb400840803b2d0020c48422081abcd0002008048063f7000061e07e4001c0595d4002a08001370d009880cc08ad5c90000c0810e08007570c7e5480500804717000d24801208c47510000208016061cbc0014038ffc007208af08004c080230300729081441fd4d800d4090a60012a04b27c00181760ac003c0c6c6c008408211af000fe4800e080358103c940801e,
  0x802eb701c0a880224e14c4002001dc14003a082c8e700039080020802737003bd4805a0803a5b00eaf8811222080c001855cf2c00ce3b4ab8000608024d900172480cc083e2eb0000748016080823f0165a88036087021d00009c8044080118d05a4e4809608154ed00017883d0577398039211daf4002806bed4004208000bf08001cd10ce610006080c6550007148042080002f080003db9073100f008290990000f080140892e57000028803c08006ad391b10803008008f51a069080180800c5f001a0080160ac224f00000c804a080036d080062b006ac1000a0d3a640038c898b4001c14e08c0024027a8c000c08005bf0052bc800815666400be080094d0179e88068776098007008000c508000f101ffc903f208864df00009480540d7b64000608035dd0074b08010080025fbc313080840807ead000228841ac230c4001a01ccc00010080067930d02080da31860400a2080006d05a3f88022a3fc74006e,
  0x8f760006d2080013d08ea1c80440427f4002e5634d800120c22d4008c080835d003f4c8006080018d00be3080401a21700008663fa0001202819c000612f73000300807e2f001fd08058080049d023820800803e5f000064f55cc00542a341c007008012d1002bd480e40816f7f000354800e080017f0299d8801e0806053003c4c800601b590000aaa28e4003e085c000054081188d000b488024080110b05f05080b20345cc007408005b302c62c80180800655002734805e1901e8002612f3f4001e64d750002a0b9aec007609d8f00134080d811000178810608050e3025bfc83249c2ff40068af8c2c00360273e8003c08a154b0000208006080aaab003374802e0e632800900801e25005ce8801401e83001084b752000fc21ada80046080279d0088ec800e08016250356c0801e04bbbc001e,
  0x803d7500420c804403061c004c0cfb4c00360800e95001110803008005ab00ab908044287548004202ba24001e080a2bb000178803c0e70b0004208000a303b59c8004375d8c00a801dafc002a049680004a02b93c001008074b700504c80540845bdd00015c802444cb14005a4ef0d8006e080078d0036a4801805590400220800c11002208801e163fec012c082276900131480b608022ed0008c8837e08718df00007c829408021970013ac8078090ab6d00001c811e249c78002408000e92e3ec0800e5bf51c001008052c900378c8018080144d00e544803008002b300e51480240800eed0038ac803608002f90134408008080075102c33080960812ab70019b480340807d5900a5e480e608011a50c619080580800137021de08014080179b0015688030080116902e2f8804808293390000c880340801c990269a080240800fa12863988084974190002cdb249800f43a1e5001c8,
  0x44f2800d40607700018792be0000608048a100add48040093ca0300000c802408000ad03a854801414c954027a08008a5321570853a080028d03657c804e080007104c0e08050080543b01b580801801cdf0002208015cd0028ec800c55debc00960806880012081a66b0000fc801a0800a2101f030802408001b700b2e8806caa92f0002883be00005008036e3000da0801e03cca4005a08030230007f0801e101a2c002408011d700365c801e9154d00024be6018003408032150009008012033324003c080001f3ab90c804408061130007b4809c0b41b4008808028c001e0806a6700bdd880207a1f2803a808232bd000a48848c46f8b0001c0800419108768804408038470051d0804c08011ab001638803c080057700ebe08018080343704d8b0804a08000710455b48048080d62d00281c805808004c100537c803c08082bd00138c804202e620003c30e6b80006,
  0x4be3ac0234080619d0019bc807a0239f8000a20c964000808155c001209ae7000827e6d8c00720800dcd0074e881341484c00006040d2c002e043f38000e080a3e100019c800c080088366911c800a0800dff01f3b0801e08050530214448048080033d0080f4826a080018503a4d0800e08040f90004e480400801b4007408095ad0040dc824c037874008208018ad04df108408080009d08001df0174c1003808027a7000af080362981a4003c039e74001e080d8bf000f1080100800cc778cf30803e03593c001c6bdce40014080dd7d000b2c80ee080ad810005b8800608106eb00033c8030083a840026463a20002a0804a45026284801608003290082e08038081dee70019f08058080042db85000801e0800709121224800e7e03280060080e5370014088034ca96800044080591b001738807821afd8002e0806cfd00cffc801a951f2800480e1ad80178,
  0x4bea40008473545800180802f0b001378800408000fb54a500800208003f500f41c80220b794800360803e0f0011f48026623e00001272ef44000408005e70082ec8012dc8750006801b160010c27dde80012080203300074480783c3cb4002c0803ed70010e480d608013450036f082a2084cafb00011c80be080a9850099f0804e804e7c0426087461d00004880320802b13000d64803caa67ec0070080038b08edc480540800c0b00230480380364b4007c01bbf40014050fe400220331500020080094378ac70805e04e24c0048080009d0800269122b2d002013bea40030c96cec006c1db444004c0800371d4cebc801a3ef80000b8040d7000064845cc007a08004c70aafb080600a043910000108046080029306aa4c800e14091801d40cd78000180801231008ff0805808025f70b7c6081a0132da0014e68c18401c8,
  0x80285b05b270800a0801f750443f48018080fa510000e48072080017f0800287083089001a083765b000124800a08000590800137058321000808119ed000790801208006d315af04801608005812d1980808a081708700021c804808001eb1ec5648026080048b0036b080180802291028720820e081449d00300c80260800ffd059a5880220801c33003dd4808a08003010349e08084080035906016885ee2eaf04004e2b0ce00042053424000e8c728000360310cc00fc080abf50026cc8018080025703cea4804608091c10103e0803e0804f7b00a99c800a0804831002fd0802c0aaf09700000880220c82ec006608000c50244c880120800313a3188c8014080032b049a74800608007cf0048508054080c0d90069e8800c080007f072fb0809008045f70015d0805e08004550800757005f7d00b6962a08001c08009f500d5f0800208000c1d1063c800c08001b10084048076063678015e279d5402c42eddac01f0080226700269482607cbe4400a81070d4002a,
  0x3b468001020c24f40334100003b906ef48042088410002c1a08480210460f28001c550c20000c0854167000078808c08007cd8fa110803c0755f8005820e4b8005612dfc4025e08984370000a0800a905de4002a08001c10719b8810250d0fc000803808400462fa8b8002a080035900e48480b408000fb080016712f445000e080179f0f61c0800a52fb24001a08993d30000288040080acab0006d88008083719300065880340800083118800800636b85c00026cbb300096080cca7003e748012081f3730006e0801c08037610004c881a46809a0001e08e32c000e2eaaf804f2129494019e0800aed001be8822e0f6874005408008f54591fc800a2febf0001808011272339a08024080013900f0a880300d7328004207c2e4000c080a8400320804087003e08801c08007eb004c80805a0801613000b6480240800565004e9c801a,
  0xb337c0084ab58ec00e608069b3001310801608001a502a0b48050084f5550000ac8046a77918005c344da00658473190002404762800268c2eec00280800f0700959480120801f491341d8805008011ab0032788030700fe800de2e339400ea192e480046c2eb6c00fe08006d318ea50800a0805b670076a4804a08008051c22c8800c0975d3f0000108010080011b0726f0800c0824c53001188809e263f2c007009c376300000c804e0800c5f0d2960802a09ee8c700000c809c01db2c02f408018d702b83c801208068ef00031880200801d5d0b5b38804c317e50004a081b9170000a4804e054ac0000ac7abec0096186300005606d214007002718c007a081127f001880808a080644f000794808286aa3801ce08078250007ec800c080422f002afc80148ef03c004e08d8abb00007080466ea9fc0014216f44004e5e86200090,
  0xdcd48400320801c3d00966880240822d1100007080540800a93058b0880040805d310016208060029fa0000210002590311b4809608000b536bf50800c0d9a68002e6b4dbc0020080095f00463c805401abcc005a080207704e9e0800408005d102b578803c08002cf0886208036080451300150c80260800c770019288058080035f00745882940807e35000b10802a090ce5b00003c801405747c003675d7c80054080671f004e408072080026902af64801c01fa7c00300926640086080d88f003b7880100800065080022305b819004a5b67540042080610f000380800608024cb00bb7c819e08013d90047f883ee1125cc009c080008b08000c77ff315002c080f241001cb48036500f2000063661ac001c6cb4cc006c08015b5059e5c8018082e625000084800608007090511f8801e080076d7218fc8026080065511e8808052080040f08c60481e0088734003e08053db002d208006080f96d0001e480180802f1104ddf48010,
  0x8006d93c89b480280299f400020efae00006080077309cc5c803c080062bb3eda480343426cc00140800527179bc4801e08092cb007f7080280818f05000240806208e6ac000c036a3c001e0805827011ea8810c0800cfb01a6d0847c08031f703569883342280f0011035d950003443d658001206ad4c00140805b01003a34801e080020901072080160f9684001a3b08400010124f20001a08008db013f4c80701299240050080029500a42c800c0813c0d002624804e08021f10092d88030080763d0003e8805223fed4003ec04738000a023d6c0024080098f55305c8032028f280046080134533e76c802a01b9a80006080e53f0069e480a463033400640800209a3509c800633e5b0007a0800dff0a6dec812cc6175400fa080046301fef0885208003a10070bc803608005570065a08018080007f6b511080324bd664002201c1580006,
  0x800ab50034a88022d49544007208000e90525f080140805713016028802a09950830000148004081604b00039c801408052a5003a6c801c08018490a6b24800c080801d00153c809c08009892a4f2c8050523e74008e0802ac506aaa0860c08000831740a88002080031db5aa5c801c0852ff70001a4804a080293f0014f881900800d010013f880fe0803bd70024348048080005348cefc80120a940800240801a7d0c9be080540800049097408c06441dff0005094d930000408016b500bb98805c080428903cd30804e34117c00100800e171574c480743f7aec0022479b380002109ec40016081f627000948803c53aa8000e4080c56b00124880ae083f1df0000848212080cfa900045884600800503005bc881e00800251015c78809208016e5026c3c800a1ff68000480805ea5004ef0800608067030009fc80060341b800320800fa100126480581f989c00260801c1904a12880341694d000600f1830000e,
  0x8cd0000304794600018080026500651080421e486c0026788ce000709b06400008080007f3c925080a00443d0000608213f10008f480442be9ec002e0801357189180817629bc34035a080079d019fa08328400000364be7080184181a00014080085d046aa8803c08423190004c08048080334700359080fa08021490304ec80f008043a5009bf4800803859c00520801d1b0009488006080003508000433c7f45002048823c002a942428001c81e0d0000884094000180a7c30001010000479e2230803208019930042a480660d12c0001c08005a7182dd880a205d294001e080019900c4f88062775c040034080033d0a30a480f0070ee40132080043f030be88192131244048824c994002208001b112bee0800e4bfafc0046080040f02df48801a08162110001dc80ba3e459000de0800971009c74801e08044fb022a68802a02c39c0006,
  0x50370c0054b9220c000e94523000824400c4012208a906d0000388124080bb5b002e2080c81786900042080242912b68c802a0802ce901b8488028081bbd700010880a26e9274004208001a300c4e08020b20c60000c048ed8000a0804ec1000f0c810408023f9006814810208026150dc7488010080074f004a28803808002bd2f2d6880ea084dcf9000034829408006c5002344802a08001af9910d8805208000c119872c805a2a4a100024080f0a3001c0880840992a0003c0801eef01c368802a080cbe90092dc804e080001d4bd0988012071a3c000e08197590000f88046413f6400602237dc00ea08e188001e1700dc00e608089810006508094080016f1d7798809e08041e7001274801008001cd0b6b2c8026080158f014c0080101148a000380803a6d0004f0805e0315cc00721d83b0000c08281cb000f18801e080258d04c5e480d208087710003788042020e2c002a,
  0x801c8b0010a480e610a86000b2080254f012654801404891c02807f45bc03025ccff000160834f090006cc804a0801e49001730800a041694000ec9d660005e065afc000628bfa80032082895d000274808403613c015630554001920a7c2c002e05ba40003e159854002eab3108002a1c0d04002a0801c3d0024c0800c0800049080029514efc9005a6bf2a400501418e4000408023b1023fc4800208693eb0000288028080d27f001248800c080017b055f2080566fb5cc02160316a800ac235950038008010870499d080780800f4d0eca40800cc5a30800166558e40056273a30002808000d308002bd074b8100140c6bd80046080a89700021c803601f020000e080050b0058b4805226e260001437052800165e3c8c004808001bb00e4b4804a06c9c80124080dd9b0005a0802a09147c000c,
  0x8090e9006848803a08002810084e480fe0800e710e4ed8822603dd64015c2af3e4002608001e70800265007dc902940c7a60001808015d7002ff0828802a4a0014a0800e7d01b764801cad86bc00080800cc7138ac4805ea9d298000c0b57d0000608030fd010734801408082df0043e480781070fc001c1a3dcc005c06ff7c000c0e1c5c014a081abe10001f08028080026502a5a0803c080142f00307880080800397a27e98803408028070d5a5081922d9b4c0042080110b06d3f881ee13e97c00c4605c34022e03607800d40800277010360803c1c4a08003a02cff4000208000a708000ad05cd5100540699680064080aba700510080e007a540007c08001a500a6088026191e3c000460f45c001e080cbd1002538806c08107650011a0802a0f9924000e08008a501c37080460b4a2c00b005dfdc000a081966f00189080080441e0003a,
  0x846430005e069534016808016b5000abc820408000710399cc817a5f299800560809a9d00a324801e08001cd1b57208006099f76f000014808a08014cb163ac0800c0801e2f00174880d073a568008c082dc1100007081aa9e2f0c0004080218512b37c804208046f9023790805a02f4b40008080b6ed000d24802407297400a0088276300008480140800cbb0016f4807858a92400340f56f400500800a3d03d75c805a08105bb001270802808095ad00852080de0803059001e84803e0802359049148807c09f7b007222bc3f40012802cb80048ccf5f80094080102b06a230807e0800f47158814814608010a30245388036109504005208015c50083b88008289fe8009a08003fb01323c801e080229f0019f8801a083c0fb0001fc802a1c8d10004e080696500853c801018b5ec001a0800257042040800408b7280038080017b050168800a08003732b4bd48002082853500007080b4,
  0x658b5c00a60800cb917182881640801345008750824605bc9402fa080295d0046108090416ff000040795d80006c24f2400920800c31102e68809c0800013080001d2cbdc1003c22260800cc0bf410006a06363c002a0802f7d0006a880064f1a2400240881031000024803608010f30efbf8801a8542b40004080496d00042c80a26e7fa8008001ba28006416c500007a04e82c004627fd80003c0800cbb00c46882d208004432f968c80e2080008b080026917f6a10110329d8003ae08e061700007c800a1e9450002643966c002a0240d0000a0418ec00320203180052061b2400600858f3100012c800208010030067108010019e3000e608201a9000b1480e2020fa0004a1e0cec001607e720005a01a07c005ace88a8001e080268100f83480720800cfb010c6880740807a4b0014f0809408080cb0004c8805c,
  0x1269300012146bbc000e080125f0049308010080028144949080660528fc00120803b39014820806c080d9a9000108803c1b231000207201f0002a080048b010f3480280803217000da4800208001b10bdfc880b293915c001e122508009640000039c1fd4803e080011b09c820810c08012b3007758871c08021f501f690803c19c768003a080028700783c802008002a50bc63c801c01a1e4002a08000590d0c38806e0a91d40030080283d00e45c802801ae8c00680b83dd9000004804201eed800dca7490000360800115080041b024085000e08013672dfff88082082055500009c806038d9cc00429341d0001408004cd617df8801c128d300038080464300412080180801b4f000850804808000ad0cb660807226f104006c0803bcb06d814801208059bd0006408034592908001a5ae60c001e0832a610002688028080049350e1e8803e0a0b3f70000148064080fa990031ec80f8,
  0x80179503fdb880ee03ad3400060e9eb0005a080083f00336c82c41d4594019a080003d0800277267201000a0804f1902a564803e08ffdf1000010800408002230093d8800650f5740024080a63d0007bc8008bae324000a0800f31213e1080842f875800a409204e500002080be7f7cac010e86ee48022a6c661c000a0803f91009ae0800c64ea3800085f03d8000a080059300ebd48024080844f005a24800e5a6a000046080050300360c812e091365f000028801c08002f908003e500ff61000e080036d01cd44802808003f1029fc4801a349340007008096d300f96080a408b2199000068819040b0d801162b756c032a0801c09042de8811e080283f00264c80680837b110000ec80100803a67001a94800c02c48400a8081548b0005348056052438010038d948000801ffd8019c43107000140801169011cd8802208004c105316c803203c620002408ec8730000288034,
  0x800e8f03112880140802e1f000b9080400853965000090805a08012790f8d84806208376570004b8819808007eb01961881f2360904020a13579000e8080016101728080300ce220008a0809cbb00342c801406debc005208013872ae7c08018bc8dd00026080842500919c80100804a8900045c802c08a795100001c80460800151015fc08038628d50008403e5a800be08000ef03951c81a6083cd8d000080801e030a24003a080020b18b37080121256dc003c080332f000ad4806016143c00b00800f590010cc805e0801549003f1883ce61e29c038408290d7000214800a0800c110ca9208020080015b013f608018080102102e8d0800408000a708002810817c90018d30a5800300801da70119b880200869e7b00012880160816cc002cbf2b1c00040d977c00260800223185d8080521484f4004209fe5800180800b6f00b8f8802a08085f9003b348036080061165fef88072086ff40116,
  0x68b57c00480896d5b00001c800a021c900092080ae2300049c800c054a640006a8f608000c08010bb003d90804017edd0001e54c87c00300800c610022a480b00801b550127348004210924008041db24004e17227001a8080085f72af808672070614010e46bd8000504b63200016db4d9400140802ff5000ed480120803a8700927880880801471001f98800209ab14005e08002330140e880420802e93005d0c8080080cdf700013c803c023464001608005bf7b165080960800c9d0ba6e4806c05cb8c00021754a8000a08002cf00f474801e080edd70063d8802c08063c1000ec0806008049df0005008028080000b080024b297391001418e278002aadb93c001285c87000ac080026500781880140802a6b001850804e4577d4003009e93c006a147cc0002c08035a100569880182db6480094080025108ee90800808001dfdcdb008034,
  0x801a1701850c81b6248e48001602d00c0048021d14001e080279b0c744080180807a27000b108036080021d23d27c8038038924037c0877bc004e0802ba500bfa0800e080085d067e2c806401c3140002b120f80006213af4002a153e1800a05e97b8000c07428000442702d800d8082d7bb0001a8804c08024b502fc708150d87a7003240437e8001854c8b8004a0bf0c13000004804208415f30000808066081d8270000dc800a080010d125160808c0802e3700174880722d5dc40028041ed40024080775d001194802a080124701fea8800808fe58002a0800da300200c80a001a49c001408023f300a1b4808a08023f9001bf882561932e4003802799400b4039704000a1a3ac0006c0826ebd0009a881980c5f5805460804b1f039774800c08731110000248032ae8bd000066c6acc000a0804ecd0012f0800e,
  0x81ad190008c0813608314a1000654803c01fa04013a08036050008a882340f9e80002a07b2b4007004439400560801549003e60807209e74c01021e75080048032df80006041084000a4b2928002a0800551003714800c08006f1007524809c0803533000eac80020805455005d208064080115901114880140805111030110819c080800b002da8807a445394009a377550003c08cb3dd000048801a08062a500025480401030140042080246702b0e080747aedd80120080092f00974881301024680048080059906c3a88078493ff8029a0800c5f001eb480b40802ea5013704804e0800cfb001e6080a4080f35b003578802a0d23dc00ba0801ab1145910801c027c4800182b597800260beb2c0036084b575000070817808d9000162080247f005b14800e8da2a000185db350007e0808b9300066480221471b0023c536a58008a,
  0x80599902d6b48006080048b1324c8805a37b144002a47dde001284a30f000040850daf0003a88026068a4c002850535c004e080a30900ec70800c9729a800200ba0f8005850fc5800360b793c010a0238e8002a070304000a080a7b9001b6080088f4df000e85516400014080042d020428826814d34801742f3820002c29921800180838d05000068805a86b5a4019019557c000c082bd7500029483f60a2d8000800800d21005180803408008e1003d08801a0434a400760801ab90954a88024170c10000e080103d06c8d4802a047540001208086210002a480604f73b4003c0835a3b0003dc806c0800cfb0024dc8028080013901a6dc808414ea34017664aea800dc0855f00072080006d03c0fc80020805e8b000508803c0954cd3000010805e080042724353480d801c0ec00b00802753000dac80d2,
  0x9bf9980028081183d004b48801e0807a59000324803808051f501159c807e08d5deb000050805a080cdbb0041b481480800f5b000fcc83ec812aec00124646f0001e01ac5c0036092d08037608001c1026a848098823fe400760822d77000960800e080044302189c802808018851463f480420548d0004a0800409011d0480248ea42c000a0802bcd00a1408068d70cb0003a0800a5709c0b4802a0831e4f0001f8801e5f2494001a0800083028ac8803a099dbc000c08846400180a5ec4700000c80420802b5501e7f881160b7e5c00960802b4b000620805a0800aed084e4481f8a0d6d40070386b2c000e080032b0800455005a810004080335b003258804e0c240c01760802f7d00fe3083c6080c7190010f48076079b7800600800ad908f2688078092e98001e02cf94001a0220d80030027ba800060808bd9001ba4801008006bb3b6c94809008286eb00027c803c,
  0x801c3306fae08020080018d0f1520801c01bdc800ea080030500570c837e58c21800e008297df0000b880700c30a8004e0800f29003b048006080139f0037b0800e0ff91c004e139318001803173800723ff08c001e15ddc800ae039a540066157ee00018080202d000a9081440800c6101d7c8812c0a2590003a0800191016cec80321018280004080038b012090803801d9c000e81500f00056080738d0006ac8028080052700651c8078024954004208002331c5d8081320456b400c808019a900510483600843f7300040c801008011d7011634800ec737f0000408026810017b880420800a97708144804208009fd005280804801c230006608011a500522c80063f4a5800140861caf00005080e4081bd1b0000f8800a0805c3300069c802a11a6c00098c03d100070292cb001140545880066027edc000625cc500014,
  0x8000ef015480801408046f901103880100804c1501a2f8800808002a50800419006699000a08043270207cc805a0827d7f000ba08024bcbff80038089b18003c080059f0272f0800a0805435000aec80c8033f94000a0801c3d004e7880328063d40042034a3000b22664cc0254067d5c00462a3f18003808004630e92788112080a6df000504815c0293ac024c080004f6562ec8246139ed8003e09d2f40004080023b00b37c802a3ad4f0006e08002ab0128cc8016020d48004408005c902c560800c3dc67800120e20f40046080009739cc1880329b097400120806b230042b080c006cf70007008029d701cf50803e01e09400600801f91004c7c80360a3ca8001e3e22740042209608007caf11900078080247d00f8a080b012a0c00090613120006006b260005439f68800100800727018fd8815e08036bb08122c80be,
  0x80006508008c302af610002272d2c00462bd430000808041e7031ac0804812137000040f50b8007e08001df01a934801a0808dd3008bd88018027a58012a083674b00018c80620800af3086510806408002d73a8d388072080040901d004802416ae2c043801ae1402ee08019fd07daf0804808003971bcde0805613f8f400101c58dc00089d2b9c001e2b7738000608056f3000824801008004b105976c8050088984001808089b901120480240800a61011dd480280816c4f0002ac80080e8b2c002a081eadb001670809a0e88540060745df40008cab26c002a0802309006848822e08398401de08000592fca60c02c0802a8900306880283f0d98005a4041cc00247fd6040026080dde9003a30802a9c0dc40046212550002008c6f0004808001df08001eb03efc10028080077312a3b0815805f84002dc0800175010a18817e08003b97336448006,
  0x27a1c000615704801a808000c589464883aa08172d50002ec80280841b070002f48066038d1800380803d210012e88054080298f003a60801c08031a9030e28802405dba0005a080b90300153c805408051790284f482ae080003b072788807203db14001608004a350e698801a0804625019b04801c661644001e080014b0307b0801e17e5b4001a08030bf008f80803c6e5e08009608021a1000b0c80b41e197c002e082feaf000078800239961400160800abd39ca68803c01b75000181d7240000604233c0056080028d032fc8809408021b3001ce080b662e36400046b046c00560797c0016608059db012d8c83bc579f1400760800c6d1d3d9083d408007db02202880820801fe100246c8012079a40000208012bf000fac802a089b999000098800408005290094e08014080a603002c488046ca9a340104080345500069480060801d690036c8801208007370a205c800a,
  0x805bd5013a888012080642700051c8006080058f9ced78801ed337c4002603d2b000d80802a8b0300a083181948d0000a090cecd00003c802a4ceaf800120800b15006dec80206d418c004608042f10003d880060f68dc002a080008b2f5008802614abb4000a081a85d000198803c0800f0d306c60804232915400360804ce7000930800e082c3c0006275068007008002c50174a880260812c95000f7c804602181004b60941ac007201efc000660800151080015b0b2e6d003e0802eeb0006e880a208016cf006b2c809a0800e750862808002038824007206fe080006c03f640054080178d0543ec8022040b600074104ee800d008000f1077e3880de03c60c01ee0802d1d002380800c080003d080017b062189001869f95800040f6ff00054b7aba8007a0818f590000948030080683b0002cc80ee507cd800260821b81000074800c01ed840018,
  0x801d7d003d2c808608012410a8d58826852d6b8003008003cb04fde880140d8b00000453e0380042080083f666aec80380522ac0030082fb1f00046c804c0812a0f00186c801847e65c0024025cbc0110081077d00035c805808238fd00009c8038071fa400420225b0000a72a3bc00b46db924001e042c48002066c668000a0800c5b012d5c802a022530005406e95802c0080262901305881f0411678010466c16001d80822af30000f08048080002507f1a0806208012b5002314805e1006e00006080075581045c804a041e00000609734f70000148066081a1b90008688034186fc000120800c83336024800c080bd190067a480c2080a0e5004f0080040812dd5003ac8805c0800313d939c0800601dfec001c0803c97001dac800608001dfc8dc30819a1a39ec03de081db3d000d00807e08206400160804f85006768809266aebc0016,
  0x83598d000134801e080f0e30001d8806abb9854003c02a054003608002d7080051b00c2a100540803307001938800c0802209006a20805a0802441005b7480504b03ec00220581b80018636228006001a6880074080024b00cd1081a20ede9400f808176cb00157c80827c3d2800f808904af00006880ca080349d0061bc80de081cec7000c78827c0803341061d40800e08af67f00002c8028083a9910001bc816a481600003c08046330043b8808808037a300d098800204486c00166f20b80014309aa000220803aa5000c3c802c3149ec010e149b88010c080002f0627f0803607cc5c000802f834009c29a424002810e95400f20800115024068801c080020b04dd908020083d1a70000508078096a000162055f7c04c0041eec00140b55a400120801069049f10804c08b7580054315f90003c463c680014091e5dd0000108016,
  0x8293a500006480541c1d2c0006d7410000040956e80044755b10002a0804609004a8c819860d6f4000a16669800382147480010587ec800383d9ca800a008001d308002870832990020048bf8001008132cb002f8880326e8d84003405dcb4000c14e3ec00020335b000a80610000028080030513035080b4080232f078eb8808c0802b3d00133082b2ae5df4054c0258ac000662cdb8004c08000a3103fb0800c0804577000498802a071244003c080004904325480140800d033197d4804e0849693000358801608022250e189480780803b39000c54803608072c70079208024043488000808025b10029088070104718000e0800445008aec80041c51bc004808349150004bc80120c711000600800755003db0800e0804115001f9c801005262c003c0800f17007e3c80540801163009e4c802403f834001e4680f0006e,
  0xf83a800cc0d4050001c02cda8000ea98e2400a00fcf9c006e125ae000220806713000534801838e824002a08167ef001c08800608016c31b81cc8050102d7c006408002cf0182048422046a2001c808004cd033f708010080006b08000c70dda910018082aaab0000c08024080023b01c27880480bd918002408040450006608092139bac006a0804a7d00d818800c080024b04d61080020c82203000004802e082bfc1000a5080140800d4f00ea888064035ac00054112b180026080e1bf001bac8150080198100190c819608004e129eb00807204b00c003608164110001508026080010f080079f017b9d0030927544000a0308d0009801a540003408020fb02341880b0080060d879fc8811808001eb008298816294bb1c0498adbd64003e0800b111b9248801805af98004c11c5b000200801051003eb080160800907a3ca7c801808003df25aa84801801f5fc0008,
  0x82aa070000908020069b900030080dca90001f0801e04e9dc006a360120001a08081af000eec807008040250100748014080017f08003cb00d2d500120843a6900014080280804751037050801e09b0dc00140e93cc0064080199908811c800e1073980054595c000048080119b050ff0809a08535d500008480260800233019d50821c0800fb300f8a8824c290fe0005a0930bc006402466c006208048cd003fe080423e1b0c026808004e10268a4828a8d0ab8001c08004a9010ec0800208003050842ec80760527d00006080050900d4ac807208001cd0ae4e0803202e81c0010086990700005480140809a4f001d3c800608393350001b880725240fc000a098f7000240801733094188801408021d705ce40836a08083ed0015b481c20800b990a9608808c5143d000180889f4d0000e0809008007c326a38080100807b190074a0805c17aa4800d008007b5003af8802c5984b00204,
  0x6c20c002402243c001037bedc001e046230002008051df000a908046023d2400380ad4a4009a2454c0003e15d3ac0012118ee000b2082e349000474809008864b9000054832013e424003a035ec8000c0804ed700585080aa080766f0027ac83c608006b9037ff080222fce2c00380dbde40030080a4b90006bc80180ab16400460800cb900132080800803d2d006d608028080169f000a50802c083b73d000268802808006bb017148801e08005bf2f90648006080684d0010e08014080059500372880280b4d98000e08002f502914c8072caba5800520aafdc005a0800c9d02e3b080fc0800751011868804221eb14000c08004eb010a0480a408646c90000ac81786826440144c49d94023431c29c00ba02cca003600808ba9002e2080f608001a5080034701b4450006081bfb50001688002080007120bd24803c0800f5b00e4dc80240d43cc000a,
  0x8003b30155308022080011b02e224804e08003fb28f9b080120c1b0c000c0805a0d0004ec802a0800bb70054008030080049386d8a080360816df3000a448164047c84013608001b713560081d408006d9454e18814456d7b00050272c50001205d05c000a08002512d5898807819a11800e401b3c003cc0802e2d06ca98800808016690337288018080103f2cd1b8801c08004cd00fc30804a08001755b39dc801e0804357005de080100558c0000808000e50b6270800429fd180026080035fd0ea6c800c080d2a70003bc80101de644001a784fd0004c0803bf5000ac881b00813679001ed8818605fe14024e08000c1035830801c0801655082a288018358b7800128ad4340038080010f1bda4480a63519a8002c4bbe70004209e294002e0800c0b1cf1108152070dbc002a4149e802dc1afa20003c08017ff047b788088084b385000378811420dab0000e,
  0x80158f003224803a107d9000480804511005e808002080078d1fc4a480a6b3c6d0002017803000fa0799d400325e81d8002408018371f2d30804c0467880080080321700dbe8801e08005e70b6fa4809c080359900064c831c04bb1c010a080002506d088806c5e4ea0026e11853c0054080332500131480083147bc0078790594001e0801bef005720802408308a70009688070053e08007a080b005001fb4800a08000c508d390801a01dffc001008006f701fb24804e080472f00054080120801faf036984801854e9f4000e04a2f0000c3cf84800124f246c004208336430002b080580a9f2000b00800dd50011008096080021d07a9ec803408797530000b480a4080c86b0046ac8076084c1fb0001c883de19a37c00c841c53c014a0800d13003998802a080582b00149c816e08000e9183f08801286fb1c0034080007103609c80b67f6c700060,
  0x8009ad0091c880da4578dc0028083a2e3000144800e0801871005d58800608010930066f48072080d925003e7880b40800ce5009b90809c08156a9001948804605f874003629ac60002a080503501f4ac80da05a9c803a008005cf30cbb882e4083c1b1000050804e08003e501b6a48018080f8470010c480fcb83bf4006c6e7f4c01d408172bb0000dc8016080002f08001373d70a1005c0800a3903ab98802e83a5f400020843380016184a9400320800191a757c88010080fed7004e48800c08d6c0003c0e51e8001a14d5a400ac08b821f00003c8066080015d080018d12801100ba732e4c00e6449d70004c0831a4b00040885764dbaf4003e1738d0002402dc0800e4080588d0069e0802e08017d5003504805608168c10001b880281aab58000e0807a23019904809608000a31634008004082bb1d000408802a080021d077844800c036f840074080058102594c802428726c006c,
  0x5369c0046b3b2a800ea0829cf50002648008089330700004c80644ea91400380a338400240802c81055c04803c466c1c000608008590c0760801208017f500387480340802e37001d4c8026088214b00008880400682c80006082163100008480149de3d400480d75b4003608003b90fc2a880220805db9008c94800226e210003a080010d17accc8018280914003e090686700001080e20800971212c1c80480a953c00440801d890650cc805415112403d00803103045d44806608031430193808492080040f005544800c08453d90000848030080d82f0001448042080048b357de0802409a131d000018809208005ad0080fc802a03a960001202d8840028080044f0132cc802048640c0024080360700529c802804f8fc003e080903700ec688016080cfb30013d4802608002d7701020808a0525ac004c09462c000e0233c80034054ab00054080109d0068288060,
  0x80340100f07480780802359000e548052793f08000608005bf04f9d4800c4ee58c002417088c0092080201d00261880282386f8003c17ac900008a329200024083b8cd0001d8800a08006f7011e5c801a0c12100046080169f27adc4802c01e704009a03d0380060080e609004f688036080068501220480060802d9d001380801e0c8484008610d368004c0800c7300fae080f608006ad01785c80e43e5734045e08001bb011d50803a0dd7b4003801a6ec000608028f70283c0805e04b9e4000e080218005408005fb016fc0803c0805dd7003248836408004ff140280801e0801223001194805c02077c000a0801bf7002a18800c080050902f6a08014081920100077880120800c8300c704802e0800581007c0880720d5c9c00ba0801d5d1b4f20803e021ee4003a3c05700020059bf000362c168c05e6080b3f90001f8803808009d9002cd8805a,
  0x441f4001c2aceac002c980eac0022080854b00e298807e0802653007d3480120de3a800386805480082038c9400140812ed100103c80360dd65001c00800dd503f1b086426b601c002a080480b014ec880ae0803df300057c801a0801807071ed88036cb1bfc004608024a1001bf0805c3298a8000c08102fd001060802ab795d400100801ad508396480124387680020074f68006c0699d000a227856c001c23f10c002a771d200050080029310f4008030088257f000160802404a55800220805a13003864807408046e5001c64801c08035ef01643480020800d85003470803649c8740066080356500c3c88004223d7000323f55f400903ee954001e08000b5080012507f4f100961bca840004165a74005002d3bc013e0809aff000e6086120b51fc018c080014b08003f5026b9d000a0a1e50004808001a30161408032,
  0x80281f06bdf8801c4c0b300012080280d000aa480060818d75000180806816f750001008106c900135080120803cf100dc74807a0802e7f00ae28805a0802395018bcc803684512800b8097188032c0810f61000bb08196087d9950000b48072080038b03a680c01823b290002c0805ae50004b8808408ffa25000010803a0e49b4007a0805ebb00035880600803ba7002878800abf9a3c000e0800a3d0068a8802e0800c25024324801445c02c001c0d7fc400240808d23000d7480a408030b9034e4480a2080095f0185d88022082e53d00015c80620800137323900804e03f494007c08000bf08000c10217ed003c08001cd027fe482040800ad9006fcc825a374a58006c32a320001e143ffc000c08164ed000efc8030080ac93000dfc8096080199301a180800a0804bbf0059c4819a0801c81004c1881bac264e40050a125c4000608fab80070080061f0084a880780800d87022c68800c0211500032,
  0xcf08d0004a044e340024081227b00021480b88620d40044080048b0131b480b8375bc400240800f590014648062083e581000260805e080064708b17c849e20f83800440528e000460800f070e6fc48006091f04b000018803813e388001e0770cc0018a0a74c0010082c78f00050480b02e3fc400400d5ce4000808059f500172c81960803be1000450833010cd70000e04a2fc000c0793c400ae0801b4f05ce008012080b98900013c8006080075707c610802808118130049808020080026508002a5017d41000a0bbf44006e080078da47c7080463957240048080065b14ce74802608016e106d858820808000657359d881a4089816d0000f080300803b89011550805c0805387013268807817036801a82ebd0800140803f7d0147108012612fac00060818fd700242080365aa174005a0385c0003a080153d0031ec80f803dae40244033eac0176,
  0x16a6e000c6080095906fbbc802208005d100a350800608088fd007ddc8002b0378000120804459009f74801608001eb3749d0800606c834006e4af40800480801999045e4880fc036640012c59c588004c0802e850007b0800c080db3100034880260f98fc002a0805b2500da9880120806ff50059cc806408151b50000e4802a080050b01d088800c0801231019ec080c003864000180bc130020a080195b03b4fc81340cb51c00c44daedc004e0808e2500baf0838a080001d0c58d48156080018d080044f010b3100120815871000144805609394e1000020804e0800e75002ad4800638825800a605e644000e058310006608013d51226cc808401e9a4004e0800a930c526080300805c87002c00805e56fde400382c578c00040800b1100330c80083eb124006608000e308002590ee011002402c0f8001001ea3800924c21c4037008006cd1067c480508a8b94003a,
  0x10d874023a08013f90414c0822804e93000c80801e3d00e1a0801616f434000808f1add000064804809327e100001c801e0e8e08000a09c3e400140806427003dfc800608005bf080079f00407100100878b21000030800601dc7c004e080058f034668802032cfa801a8080dd1700013881640811395000190811208034690315b481b80823e6700014c800632b3100022080413300084c80d8080003d08000832f862d002cce885c0078a621fc006008031f701e67c81800802209000d248024080077921640c8016080055d335be0804e0bd7a4001412d3c400160a2a500012093c86100003c80780800ceb001a7c803c080018597ee4c80620804625000b6080a007da600018080326f012db080b408007cd0590b8809c09aef000740ac2591000008809035e4a801805055b802f8080002f080026b2643190008080017f1496c8806408013f3006540809e03b05c00a601e37800300acba8017c,
  0x47868006c080149f0f06f080420389ac01b81bb9b4002e080993d000300803c13621800120a454400420801a69011be080200800bfb1003608004080010f08002d702e5d900243bbd70005ac542ac002a01ae0800500800265058d38800a0800335012e7c80747349a400fa0802fcf026358802c0806f53000b6082d00858d6f0000408354080045d0d64d880f60804c3300314c812c0800e1700bfa4800a080003d0fb040801e02fcc4000c086f78b000054800c38000035b84bcc0362ab7d80006080fd7b0011f4803253eb88003c0800a97972800818c08051350003e8803608003c775d09480120803b5f00071880fa534564009c0800199b6fd248036078cc0000608768e3000114802a08007133139e080480a7910007e08046d501c95c80360800cb30779b8802408a2fa9000060805c085e0800280800e3b020f5880b608001e7008c8480ac3afe9c0030097434003c1ca1b40024,
  0x8651f70000a0800a1638fc003c08003735e6794801805244c0018080059f024fe48020037ab400180252bc00ba08318d7000050817e0806a69017b2c843808014bd0bced4806608007eb0107b8823a62130c022e079968000204999c0006425a6800180800869191a38806c5de0f000060dc90c000a89e2f0001a0800139b9d1fc801008007db580674801e08001250120c0800208004939bc59c804e08018eb058ca08012045104002206a278001208026cb00102c801e02abe80032a6d6b4000c0810607004b1c801e975da0000c02090800b4080c99d0024208054080927d0001d881c20814c2300014c84ec0816ec1002aac801002afcc001402ae1400124882700058080002b155b8080320800133b6d334800a0b73180086080173317a04c8088083d9b50001a4803008000f1110dfc8038080b6b100ae6480a8080025909d6dc8034b3c8d4001e,
  0x80130d307a888062077e7c003a080030103aa70821239a184007c06e484003c17076c00aeaf2780005408004437b78788014080351d078fd080480802629001420801c0801a8900199880620b647c00b8080460100a82481ca0800b110058a080120f3f5c00160830c49000270802a387fcc000e080043f0066a080a01d8f20004808006a102c01080441ea088000c08025f9051e508034080068300712880745e17e000647a2698000ec35edc00ee02a12001ac0803ec900a888800a0f42b4002008b687f0000648096c59c4800ea081053d00064c84e60804bbf0050a8802a0840031000154803c08043c70003d4803426d6fc002608002e343f6e8802819dc2800d42298b0008208017e11b861c80661daa2000120a7b0a700000c8038064d3c004c080089f024fb480120801619005010801ac3c7b400480832acb00008c80480810ae90001fc804e,
  0x8005db51902c800a1adfc000f633df440024221e74004414b474002806891c02dc0806cf50015cc819808118bb00066c80500800593a419ac80180d17ec004821607c002208008f53464b880de08049df00047480807a6ddc000c0800199010144807c9883bc006c1722840074087447700004480604114fc001e9a7de000120800fa7001894807802221c000a2043780048080010104534880060202ec014a253ed8005c0e0f30020a02633c057c096105300001c801005565c006e5654180010227ce8001225b0cc003e0293d8003a0805e1b00a11c80a40c6574003c0801d7100ae04801008001c100999c80023d49b0000c04f598001e0ecc14007019544400360801a1700303080240878c11000108803008157990002888024080006b042ba0803202b4cc00521e23280018,
  0x802d1d055ca88028080013708001610c0be900020b7be40034048b1c00060bd8d0001e12eea4004e14f1d800660276b4000208083650005d8800a080903700fa5c803002448c00d208005f304a5b080320830b1700008c801c08031c300063c800608010391dd888806060fe28000202b7fc00be1c5198002a027edc00c80800665033334819e1ed388000601d6bc003a07b9d800144afc00004c08005bf009708802a0206ac0018081e8170019ec8096080011b08002950292f90008056de8001c080010f01ca70800c10abc800d2036a5c008c11f26c00e418356c0252080273500ec50802809ae6000ba08034e1046a64807a21e9d8023208301e100035481c222e0f0006ed4b9fc0022080b7ef0056d0801a0803d2d04690c801c2fc36400260ad7c800660843de90000448028080011501b5648152080038b04ad088012,
  0x48c2ec0022035eb00174080326b01db98801a174b8400720800335106690801c0de9d800244a7a5000029f4bec005807e09c00060806b870027908086081186d00029c801e02949804bc0b03b00306dd7d6400300800e2f00f73480160802897001b4880181ecb880036080629b00bde4801a08002cf00b138802a0800679004a74800408001cf01413c800608332ab000780808608001f31afce48010080079d26c8d4801e08040bd018948803e6bc03c002a03eba8002208007db002e7480480800f67231dec808a0800133012c60800c081a8e100034880a4033800008202148c008a08008ef0117a8803203b0a40006055f58001604331400262f4100000a3aeccc006608000bf3476a08080080670300116081aa062374058808001a5100cfc802808013f9038bbc807808006f7009eac80320bbcd800844b85100046037e540026,
  0x801517007764800808005ad00ccec8046245b8001d0080d235001a20812c5f06a8011e0800059080026b04cbe5003c080002f193494803e080040900e378804e080458f006874802a0800eed5e7708801e085623f00002c803a08001755ba478807204cd6400300800115040adc803e0268e8021a07002c0026080c4330001b880b42f71f000840800241016fe8803a6b405402160800f0b001ed8801a36d9f40028080051700d9bc800208006170045a080300804e3d002f80801e084872d0001548004661164001e0800b9b267300809c0800bdd005208807a08000bf0470248088c0ec9400144a01f4002808cf4df00002480060588c0002639779c00d02b758c000e09b03806dc1e70800032159d840034080009d08001bb0b144500242760fc0020025bac006c080178d27d83480060737d8004c08001a3349b30808605e78c00460801afb116028801877a19800aa,
  0x8083d500132c8006dbf270003811cba0005201ad840026697d50002a56ea840172080102b032178801e083169900006c811ac157f8029c08023bf0286f080b201d13c010e33b2b000440325a8002a1692d4003407563c000881077c001c080fa9d000114802c107bf400122843f800540800185013820804008025bd0e9460801a10eebc0262041c880206a7705c0340080118d01116c80ec19f1cc0012080906d0001a080241e8c980028a166b800120800277178f448002846aa0001e0b3aa40112080003508001bb21c901015e08355990006dc808407caec001e196900001c08d07ef00004880060800161080035904d22d00ae080decd000120801808000b508000c10210f1002a03a38c002c136ed4002412cb7400042138ac002a4630200044bb770801cc728340001ebb3a940234,
  0x800047080004f0bf0a10006149cdc001a0805cdd00bea08012080042d29c6cc80283cbb5c005c08000df01a57c80160ce44800141ccc6000120805189001fcc801208027af00582880220820a4f00051c800808011fb007364801ec140a800040802dd30129c0809e0ddac400240801c4b16b82481fe0c05c003b221444c001a0951c8008e080fa6d000114803e04a6b0008219f04400180659ac00020800985073b688046934e3c034a0f5038003083f1580036080bd61004d3c80a63cc4e0002a0316d4000c384114004208032ed05cfd080140800cc7225d58801c3bcf10000e08011ab0013f4800c0642ac000a04b2880158080565f00069881507056f800b208042230395c482eabe6480000c08000e308000e504deb9003c0801f97001a908004082acbb0000d880140800de7022340804001c2c0002c080157f02f40880640801fe71783208042,
  0x82d2450008dc800c080421900e4548078080c71900032480ea0934939000018816ea5a65c001a50bfb8000408076b7010ec0800e080ffa9003434803c0d48c4007803368c0084021124004e080337f000548800c25e400000a08011c30023dc804e080a1ab00bdf0800e0804fb7008504815008629403ea2164c0003a0882be90001148024081089d0001ec822208018d1000b4080260756c4003608000ef1d3ab880d80802077168ef880820800b51519cb480b45fea34003e0801a6904457080480800c61725c20806008004250800713006161005e08001a589b224800c0b3cc400305c5644000243f1c8000625e5cc00040800ffb0567cc8062081a0cb000a70802808004eb21e640808a7e480c0078080040700c4a484b07d63c402c40800a7f077d8480c002d654006e0800b5d00507880480a4eeff000008800c080011b00f85080426f859c000c089984004608047050036488024,
  0x7e7bc0024080461303c56481d6080011b067390816c080158f000b28815238f744000c178534002e080007f080050b01d10101e2080269b00248c817e0804c790039c08006d9d7e400300800cb902dbdc803e033c9800160835083000144805c343ea40022057c9000022dbaf400ae0800043098ab081c808001eb226b40808e02b0a402125000002963e60c082080229f00785480320800e9b0d70f8801c0809215001c2080660800c9d4c824c803c52a604007a01a0c800600800e712edb28803ad0bf8400320806c55000f70800a080085100480c8066023730000e2d3544000a08001e7d16b8080b008040db011c608030080e35f0022c0805404d6f802d001b47802b008131530009d8821208017c90033048012061ab000281e4f80002a080010101b60c800e080281b0193d0801c236778001e1f107c001e03de60002a0802e8500057c80440a417c0028,
  0x2f8020009612b124002a5b57e000120808e7300a95c8020145394005a08065530003c8807c08086e9007ef08002025e2c00701a44bc00b60804a230004c08058080263b019770803c0801ca50348188012cdc134000204cc30003a08004e102466c80900ca32c006c0801f1b0648cc80b40800f9501d9dc82a6080408701f77080440802b99000f5880100800115080028103bce90026099bbc006c6a7a5c033c080240b0733e482160800b1b00e620800c06daa8001c254f70000204c56400300cdcdd900000480340805d4f00048c8038080006b08000b30247fd00409d9bb400321baaf000100809cbb000c30802643ed040070080013d15fdec8018080025100c57c800608012c1143c288036080023904f1ac803c0810e5300498c8014080010d08001c107e1c5015c080006508ec3480a008006cd0be524801e0805cc902a8e880022b8614002e6b6a48003e0800e27004954802e0801e13005d908006,
  0x8006410b37bc800c4c7f3c0004a574ac001e08e1fe5000018800c080be75000d20802008006f100eea08030080001108001918ba60100a25dfaf4000c04c88c005e0810823000c48802c08000e5015af080a60812a4f002c1c8048081b64003c080009d080010705e3450098066b7400780856e1b0000d480a82d1d9c0058cb0604013a0801c4f0022b8802e085844d00014480420800595017358820c4baab000ca081b2c50000b4803e0802e070014e08006080d9eb0003048178080c83900135c8068087c5cd00002c800408010790035f4803e080041b81fd10800a080266901d604801a080023b0213b88034080052f00d260806608002b351c84c80c6746838008a1aeadc00020800029080017b188b1101384c0840036c0807ca3007328801c04b7b0002c080017f0f501880ac56c400003807373001ec3fac480124cb9010004e1e2f3400120e3a300002080181300383c8016080037120d4808030,
  0x8025310179e8804808001f3026ce88018025c6800066234fc00685f2c3c001ebcc8000066086ba110001cc8036080a079002b28847e09b4bef00000c80f0335e74003808008f90021d480462d0c30008c08012b3121b2880dc0970e0001224f21c003208007f714e6d8809a9d14b400f032aaec001208004cd5029e0809e080d4e7000a1c81720805b250162c080180806f830041d0800808020270050008012080165503e17c802438735c00c6080007f03e2e8805a0800449017f74802e0800815302fe8800c08026ad000d20802675539c001e1638f800660820c4500035c8054081aa910005448054028bec029a0666c8030a0839827000114803ed645d800420800469019d0c811808004270de4a4800c08008692ec92c800608000e9080015b0e7c61000602066400420801e8f08dbd080080800ac1057b00806a0800a3905718c815c080035517c5448080080bf8d002044818a080003d080021d05f2210026,
  0x3d20180014248690000c08001a5027e488016063c0c0030082dad300099c8012089d915000018803e080049300cb848048080021d661514802a0800959010808817a591e6c00480800a8502b9048018080a07500019c8040081fdb300041480380807211013c3c80de2e740800460dac64004e080006508000b50cca81006839857003fc080137b04089882e20a0882300001480585d17dc004205d6c0003c6181380012080062f00fd8c8012080004f55c800803c08001fd0b9988801e08013d5014f64804e1745100090039ff000800862ce9000050801c081036d000948801804aa180002080ec7b002ac48010080028d0b7c3c812601fe1800621212640016183b580006081836d00029480080809d1500e56480e80cf1d40032080245f00b518803c0806d6101360080160d0c5c007808001750fed248080081ba09000104803008b1f1300005c80700800959009e34803008007d301c4c48036,
  0x1061c400500801a6900392c806a080040f2b8888804408040bd005e00800a0840e1d00036c801e0800bb9002b50803e08010210a436c800a080007f080010d02d5a100020668fc004208007790d73c8805a0808021001454801647f1a8001e019e9c00800828c430005d4803486031c00a80576cc0036568ed80080081353700011880340802593000cf08594080d5b5002c8880180e06e8001802cfb800360800ae50a6aac805608000efb74910807c2a11b8000210675c006c08000e908000f104b2b5001e9933400118081b10001e14846400ce0801a2f026ab8804612381c006e0805d550101508048818bc000120ac28c002a0800bc304940880360941d400220801c130a58b880688c1118001008001014cae68803e539d14005e08089ff0046b081260801777051a8c8600080b50f0001bc80560c5c38002a08007550229c4803026d8240046033f180030,
  0x4d4594009c08948850000548042084050d0001c8810a08004eb073514801c0824a5100093c8050093dc40052080303b0073c8801e080035901d2a4801808008bd193a1c802c020bf40064249cfc005c08003b300e63c82260801993088428841408b30f3000030803c08019ed024498801a416c0c001808007d30800833002b55001e9e47a8000408034f100f63080b008005ad016c90804c057648000208037f30004f480a80213f400780801aab0014b4801c0756e4023008024af04f16c8070080285d002b5c8008081fc27000e84805426bd9c0046080204d017628801208102fd000e4c80c00800f29238fec8092046f7000060c979b100000480060802dd3003278803c282da0000c025d98001693981c0090080162500408c803e8a250000460800449ce2e6c800208000c508001f304a631048a690abc002644549002fa856f0c008201b3d8007408000d3080059301dab1000cb8ff18008e,
  0x5a163800660800fe93dd85c8036080010f08003a1064e01007e7035cc0104080463d00037c802201b0480230080efc3000778814e080153d135414803c14955c001208004fd0259e080320804d830071fc805a0800355020c38809608007cf00b73482e8080563300c25481260804be300554080d608001a501350c802a08040430006c0804217c064005408012b5072fb4809e0804c1b03d86880e401ddd0004806a6000012082e12f00080c80720802329001d08804008036310303d8807e0801837000e04801202257800240800053080006b1ce7510024080605f002a48800608009070095c480e43d2dbc006670ac8800300806305000288801e25835400240805f9900fd1480080802fe705830c8088080062300c894802a05a870003c08055ed0172c8800c080003d0800089075b410056080299b05fe34802e08017270015d880360800a1302c97c804210813800e409bb80002a495aa4001a08007cdd34d98803c0282800016,
  0x9106fb000014806c020b1c03ee080020b0366c082f60cd394002408013ff0da4ac804608000710ab4808014083acfd000098803412edf0004e190fec00022398300030080af750006b080840819c3d000d48803008445c10000b88034288a20000811e3f0002808001af05934080020244dc00900800d2102e1ec800606e41000720511cc006a080067900e628801e08005e73b8134803007f08c00060800b15003210806010635000f21601cc003408001c102040c80080e0194037008048ef0003cc85ba04d9c00028067050007a01d3e400120ad858004811c3a8008408001671033c0800a080028d09e814802a080becf002e9880140800dc9312910800401a98800923de86c001012134400020b0e60000c030998001c0e54d00044a4dd2800820800119013c2c8036080026b0f20e880180a1e380018,
  0x22006000b208b32c000c080484701e56480a45315d40472080119b012e288008080283d034a08803a354f0c001a08075bb01580082160800049080008904322d01aa0803d37055d808004080061f007488803c080034724c000812808009ad018610807e0800a9904723480c00662cc004835353c000a5500b000060800133637c5c800c08006530c34bc80ba9fe8f8004808000ad08e9688044304520001e08001b142e854807c0a3adc001e08002cf08006cd007b91046a0801b4708053c8016065070002c02435800042c6d9000026987d4001e0802b97001cf080be080011b030f3c801e18d84801ee080009d080015110f94d00162f733001ee080060743beec806408bae5d00002480123841f800805e1d98001e07f1d400541fc7a400ee0801b3710e018800c080229f0391b0807e08083350106bc803008b082100002480380e76f4004203e9e00048035710004e,
  0x800107462bdc819a01d6b001f008039a7000b10813408000f1080010f01b4a9019208002332148f48022080004308004c707cc810230080007f069d60800403d3980060081058f00073880ec08014b716bb80801e1516dc00e208027a7000780800e080368b0291c4800a0802add0334b0800e080814300043c807c0800dcd624dec809e08000130e3800801c080826100685880de08007f75c4504801eb856f00018080277f00072081021a2bb400f201da9800240d63d000760efa84002a0805c050002d08020080700f0002f080240805e3900029880780846d3b0001e882143bb5f000b6035c54000601ef9800dc1d6b200090080551b0123c0808a080667d0022ec827809f6a401f60e1b70015c083c5650000a880806c608800360a24e40022779838002408004251a7720801a044f84001c352c8c0020080db7300058c804e02ed18001e080356f005804802208000ef08001fd04150900bc,
  0x808da7006634801e0a2342f00001080283462c0001401a5d800dc08005f323d42080cc04b4f8010408006fb005cc08010bab5200060100000b080000d1dfe2100140b9c0800402fb968001a045a9c00120802ccb0031a080a6080127d00140481dc2218ac0012087181f0000f8858808084cd00c478800a0815197000d14800e039fe80028048b88006e080011b1bd4b4802e26ded0002c080d67b004438800c0801ddb025a8080820392c400120800641009ca880060a262ef00000c803cd37874004e08000a7029f588044191950004003a23000146b7278007e0800af336f5ec807c19e6cc008004d9b400240800df3001424802a080900d001a688012248654000a0800755004d4080180f9b1001320811ca70017f480062d8820002408033eb005898806208002d708cccc80042423c400146f31cc001e0613a800a608004e1165114803c,
  0x8003d703a798807e2e4e9c0070080011b00ed3c80d4aea354023a0d7510016e02941400040801c8b0710dc80069dbc00005404fed800c808003fd028748811e947e7400120800aab61d7d8801409bfc000043d3a28001a550de4006403372c000608000e503ebb080120800cbb53bbfc80440800d0f0334dc80280800139080021d00d1c50020b36ac4002e0802a4f00ad8880b008013f919554880960816bcd00091c80040e5764009008002930131f480620f2620004008000bf08001a502cbe103d808008db30c6f083360800c9503fffc801408038e302dcbc80c0083a50b0000c4800c064c0c0036082cad7000148801e1aa55c000608000e908001c90175f100400800e1d00543080ae09ad77900000c8026080586f0205588054080686b0016c0800a080feb30003e481645adb4c002a081e8b30003d0801e08021af10fab480100801145002964801408144c10008cc80100ddb5c0026070f60002a,
  0x80170f005704804c3b208c0110037a3c006c0801f39001d44804c0860dc000e08002b341161080400e7ff000783f70e0006e08009a30933ac80460740e800060803a1f00222c80140800745080091d00275d002408026c301b71c81ae08002f500d4a080500801387001ac0838213962c000c0737f400245b523400ae08052c700060080a408001c17a58e88004404fd0003208016af004084808ad7f578003cafbf40001208018d1011564804208048cd0003f8842408dba6d0000308072080269b00cb04800e0800bb94deb108076082decb0000b4801808004630035648162080093528257080207be030000408ffb8002608be98700001c807022e68403de0806629000cc0800801ce1000060800481003ddc80541a8e7c00843e86dc001009d47c007a082405b0000e0804c0804a8f0013f8800e1782dc003c080018d06f6dc802ecd3d58001a08024dd00232c801e,
  0x8029f30a0164804e08000c508000fb088e610050080018d23d040800c0807597000328804e6d23dc002a080b7350095a8802e0802eeb00164480aa0804e4f01ad3880d201fa2c026e0801bd101d2088008080063d004df8803ad3707c0038081a1f1000364801e08001a301bc988010080f59500322880182fe8a80006080009d080010102ad8d005a03a9f800f00806faf00034880360800f0b007794808a08018e502e368800208010e705f3bc8022082102b000120806805a070012a08005c907fddc8284096f62100001c800601b148003408007e100f900801a0817e250016dc80180805a7f003184806c080002b080007f0829250096bac4a8000a0806241009ccc800c08056ad00264c804e0800c911ddf30802c08999010000b88090080085f1adc3883d008007618e71a88068080025701211880fa0803e6500c4d480f20801d530043d0802216f3a400380801c8d0015f48028080395b04c6bc8008022dd40022251658002608c21dd00008c800a080078b607cc88002,
  0x8003350e5c88800c08078ad00a370801c080028dafd448816e08003e5102f3c8038a329c4001e0831553000050800a0800df31918ec802c32f624004c080d50d00021c805c0800cb37e8fd4800608001b7177f588006048f7c00120a87aef0000088120080013d02d118805408039bb01823081e6080056528198c83281f392c01866d45f800180803dc90010c8800808204970000c8801e09bce4004e139b7000ca0814ced0000b48020d3cc84009c3a6fac00460800199217158802a0803b5303cfb4808008116f30011d480060800cf700beb88028080204700b53880bc222890003a533694010e08000959007e0804801e9f0002ab74c5c00540351cc017408005ad08550c80681234c4003a036f48017a080020bb9a99c80360a7ce80050501ea80018d7c158002a040574003c0803335020d8c8036080214f00f080808a0801085015514814a081619f0006e8826e,
  0xd37e7c000a0801877008568802a0ad55c001808002810794c4805a08006470044a080248d03d8000cb3c640002a06c9b400425b600800845926e000ce08002414664d482f4080109d1e0374803a0803491001578802a0800443765864801a08aa1eb0000a08012505a5c0036080cd3d000350802808001a3070200802a0801871009b1c805402a18c0036080440b007d58800c3cd080000608001610140dc8002239b900012981a34003408003fb00f4a480420807af900312080180941641000030800803fca00094080025100f8b8801408057b500f6708108080229100124080c426dee800fc01b6c0003208020b90b4ab4802808007e1ddb38c80180812fc10003548018080a7d100020480c008026dd07c70480de08007dbb5ec90804e080074507a63485a2081d81f00013080480802173001e8080040833b0f0001c88038218e48001c080026517e4108030036330000c01e7980038,
  0x80976f000c7c803c085db4001e08001af022598807208a2cc5000044841289df6000720803ec902283c805a4b6048002a0a0a6400321b5170000c081c9870005988028084dad10000488114038940003e08004a30139ac808a2e7150025c0806e950124388014082a6d10000d080844231a80054094adb7000020812c08007db0699b88016621f2400840204e40012c9ba3001260802a1d0bc5ec801a0800167096550825c080011508004a303c6790018080015d1a6e0880743b6de000580800c89004ef0802008008e1006c10805e0801073003e6480060802225000df88008051038001c08001c1011b20803008025ab0027c0802a13914c00f23c34b8015060ef180204081eb390011208094082393b000be880120808d710003fc8002082b10001c34a23800083b7bc80016080109102fdb4808a0210d8008c053cb000a212535404ce080151f1f73908012,
  0x8005b30125e88044053ba000463f9d2c00364fcea8003c089a819000090805608075e500163c820403de340100080183514e524800883e8c4000a0812b3f00274880d209f38c700000c804a05b46000a008059bd008220800c080016100d5788006080010f08002230b985d001e08000e39ee8008044080055741402880eac3379c0028080206300258c810401c3dc02c2092f2801b80802e010100588024d958b0000a70e1a4000e08004810062e0802e08533f3000144804e20f718006208044bd01df24805408559a500007c802e080f5f90005a0801e03582c01740801c0900c38482121a313800100805273018b8880780804255000a0880ba0801e491ab014800608000e508002f90603d9001e08131c500182480144147540040051cb4037a0800133080013700d151006008003d100b090816602391c002a080570b003cf08002080064100d7e480241e092c000409532a500000c805a1257180056,
  0xf6b94005a080269f0cacb0809005fc70012605d21c03a8080259701adfc80ae08009c70346c8818cbe5fc00038080142f01b35080a0080009d0973b0800e080028d032c8480120801ad7015790801681392400080800db70686d4803c01d39c004e06c20000a0080011908002510981c1002c0801697003d88800651ab1c002a35b7a8007e128d04009602d860000a72d5fc003805894c004229ca980190aab158013804ace800740802a5f001420805a25dda4025002e5cc00141000035a1e0b48082080042d015ae080320800bc3027d1c80d60801df5077490803608000df023c7c803825c0340012d6d1d00046080085d008de4805c08002ef00bb24808a0806f0d00524880ee08000830aa064806809988c01f24fce08025816b4e8008208000950800151419a6d001a0803ab7003e008004080123701234880560817ff90004f4800a0df9380048,
  0x800191080023b0923650120380fac000808002d7781f54801c1c6adc0014080157d007a74800c67bcf400ee08032cf00682880140825cfd0001f0801012bdf0000661e234004eb12c58000c0807db7000a508008080060d35e0408018080042700f8f08034080293f0185b88014080075500e480800a04c7dc002408024fb0438b481080839c4000e3ed4180028059bf80050028f480720bd67b801920800463021de480040800373005a24800208013c3002d288016267da40008080afab00051480cc08002570080bc8004169ee400246e35a4004a0300e000660801279317d4c803601cfa80030020f98001c08029a7009150806c083d53d0001c88032100006798ea848042410b30000a0a58bab00000c80121c9458002a0800ef90105e48024111534006208008dd0647d8800638bb04004c0e98a4001808008bf0426b4800e03dbe80052,
  0x800a67015714809e0801d87000eb080d0081d9dd000150835c0800b65576a888022085ef0f0001ec835008007138c01f4800a312720001e0800b9b02907c805008d136b00008c80122c6da000340800751a6ff68804857e4480012082e7710003848032080013306946080460800593004d1c8026677ea800060812b350000d480b20c02e8004469b950001c09af08008c0801b91053e0080840800df3007d78807c2ba400002c0800ef90fd8f8806a667494000e0940b800480801ebb004b28805402a980002e028f1400720800f671659c080060881d8700003c805c0805cdd00082c802a03852800c408011c30da8e080840801fa50751688410082c807000268801008009f58d8aa8809c080007f299220800608084af001644805c08002b30081ac801069893400cc080247901b4148066080016f0119e881820813e3700051480be080179b00e9e8800c9c4ec000440b94880040080067904b678801e,
  0x925f1c0042038410002208d3ee90000248008080102b01e1f480160800d8b00d2308008d3a68000b8080008b02fd30800e022fac004608044290101e8800c08000670384f0808050eeb0037e01aecc00160802c5904b7c883bcd36a3000947633f80006080107b1723ec8012051408007e0800455516d7480021b906800488b1b580088080cdfd0005e8802a08000b51c1d6c8014070f94003c080063d01c3f48018d13e64008808054d1008a0c806e08176b3000118803c03a7500022071754003c080dbb900024c8036080187f006c18805408008417f6da08030082500000c6ffc780020080fd67000a18805e080159b00faa4800c0b4924002097c514009c080f1fd0003f4808202fad800960800a9f0295ec802a081bb3b000ac880362def6400061294e00032666b9c0046ae55b000020840cf300004c805a08095e9007e288046,
  0x805449027e6881cc083abbb0004e080a21ac52c003008011c5001efc803033a7ac014c08165f700025481560803a130005d8803a5f62bc001e8bbf18006008011f5006708802c080b747000470800c08000c5048db8802e08004c70636b4806c0803a5b000444841601dbe8000a08e24f3000024806e0807baf000338800a08318dd00078c80060819dff000168803e08106c7003b6c810201b9680172040efc0152080006108000c524280100600820b910007c080400fd440009c04e678006008003ad005e38800c094b31b0000308048080109d23376080e656e18c003c08362c300032c8006080d9330007d0805808004a9057f60800e1f931c0010080006d08000c108d69d0032080013908001f306da81007c173c88015c08000e330633080800810e53005210842a080010f04eb9481700b8e02500000481f008047ed02b68c809820000079baf148070080004f0800445076e25000208017f30080f880280800017111888803601cc44000202a2d8002a,
  0x8b3c000180379f000780b88a0000a6cb1fc006e080179b016eb0807008000e53e9c70801e0800d3d2e854c801467825c0030092e8400480800727018c7c80ac083e44d0004a480620b86a000e809ad1000f20317d40096052700001c7d9fe800600806e89001fc8802a1c30a40032054f1006660803c85005c148096080928700018880180800e21016948808e2c0a6c00300800d0300489c804e08019b1001b3080020215a4004c08013df006c248018a6ed14002a085f117000030802608045530004cc801e269ae8003408003cb032d0080240800bc30091c8800823190800360bc1df500000481f2080094300539880785c7448002208020a10213b4801808004ff1318bc801e08003370349c88018b7fb28004408000830b5400806408000112cfad8803c08018550210c080200800a61a9e580802e483144000e2d5a680066080010716cec48102,
  0x4cfd88000c080044f014d0080380800dab005e30803c08012df02aa4880820df34400963ce29800201812f80136082261b0007bc803c08038e10005dc80869c543800f6082cee70000dc83ae7f93900064080009708000e9179029006e0801c990011cc809c04805c002808107b700216c80020824b47001040805e0803cb50058ec804a080dd170007908018080016f01ebc080de0341cc00280800ddb001b54801e0925080036081533b0029dc800e08041930028d0800a0806b05009d8c807e039ae0011408004090094c8800e5501b4004008005fb03bebc803208002e7011098800a080002f08df9c800c03af14000608000c508002091a3881003e080396b00856c804e080009d0184e88136080062f31e1ec810e080276b065d6083c2080c7bb000a0c81fc0802f4d04059c82d208006b9085940800a036b1c000620a72000360a7dcf700000c800608099bf0031f8800213595c00040804b65006eac804e0802800020,
  0x802a650b8db880120805f5d00d40480080800d8d00139c8016075e580012080007105ad5c82f0115174004208003f172c52080420807d4d00064c801c0815e990004bc804408211df0005b480c608112ed0015108024080138b09cf388114080025701a3608070080139f13adc0801a0bbf7c001e0c583000044108c8005a08116b3000174809e08051a30141b8807c420ba001bc080021d051f48817431fb00000c080cbb9002cb8803217b2bc00ac2ed36400380801181038054800a8933e8001e08000e303d554803208f6e8f00002880400800043085ff8836e080480b0007b481d80800de7002d24800e06dea0000605a01c005404d4c4002e1ae3b00018133fe0008408031b1025008805c9843a0003c08061790025e880120837c9d00044c806c08003b90319dc80780801145000f0480ae1c7060004ec3ace400840810ec1000f7c804208008294df6a8800c0800ceb0482608064,
  0x800ffb00f94c8228039ab400100a89bfb00000c80180800043080006506a5fd003c513cb4006c080234505391c80c80aa8840016033f300084022ff80054080042d2cae40802485ed6800240804b43001b3080320800191045c2c801c080151700b03480368486e800a20811d4f00126c80d8629814000289ffb00006020aa400240824ac3000bb480460800e27003090803602f60400606f207c00267cf5b80148080015b02c62880140fc9e002160800167080041904162500ae08000b301b598805a468de401b002993c004e0801105004e68802e080085f00ff9c8012080661d0009a8800c080010d13f890808a583f1400420800f2502e5788072020064002a08024af00288083d40d68b8009c080030101f720800c01fe88004c0854e7d000090802a080044507acc4808608006a103da5080220800b51005664801ad8a6d8000a01ffd4001216fc20000c,
  0x800a97006ba4818a0838d2f000198805c3309a0001e01e62c005e08002a5051b28801882b708026661e97c00880667a4010a03222800060809f8900035c8028020f94002c0800bfb110bdc805a080743f00076080580baed0004e0800407014c1c803e08054b300045880160801733276dec80060800cb9115260802608c6f5900007480366f144802f808001a3179cb8801e0803983002bec805c087e1400240bf374040e080ee7300022080d208003cb0dea7c800a08e1ea5000018801801a7180012039d8c001e2622a8000c0800aab01a280800c41f748007e2330ac005a080014b08002ef01cf9900140cad5000a01686900068080dbeb00088080e2467f1c00080872c2b00004c80541f2274006a0801ead004ad0801e6215ac003208005170a97508114080518f00c2a880b208138b300011480260800dc9007eb882a0090128700005881b015e018007e,
  0x800035080016104aed5002a038a00002a24ae6c000e0984500046080035fbeadcc80020800469752b00807c08018c70047588044085dddf000080803a07920c004e460b3000b604676c017e08025010220c881b8086a3bb0000e8802e080fdf300504c8020080095500184c805a0805a1100e85880160647c40006040770000c291af8008a080269f032d248048080015d0800269076a35001e08074410002588062356464052c5e9c5c003807c60400460800035181b00800e081c98d0000a4801e0801bf70bf938804808020b1000ea8803062ac38000a08001b701ce3c8048080013308006c500bc950042320370007a080435701d3d4802e08004b103c0c0806e31355c002e0800b6f00b7d8818c082e79f0000f0803e4dae8401cc0800dc9003c84807408033cb0296b480180800853018b24804c081d7eb0000e4802a08003fbb89638800210447c0088080017b02fa3c803e145168009a0800445004d6481f4,
  0x802b3309aa74808e904c98001a0808e7900d6ac80c01ba51c0034080345500081c82ea0804bad0010d8801e1f9c4c002eb0a510003208210df00047c80220816ef1000fd880860843b530000c4803c04292c003454c1ec008a0802c9f023088847672d264006a0316c8003c02f85000020803fe900973c8016026640004431778800780fc8480012083af2d000154806408160550000b480a8bbde8c0246080266901fe0081380800a39004770805608022f701be9c800608022630206188064396c900054080a985001de88006098552d00000c800808008690c9124800608001af08002c502254100540bec48005a01c34c000608000f1011b8880340dabb000140800b1102064880f408072d9000a208078166cb0002c03b7c800180800f0706b03880460800281005fac805603941003180802b3f00758082826b6164000a08078e5002bf88084b87e200006,
  0x805675001034804c0800283023b14801e01b2b8005c12520000040800ffd001bd88024056a90006208002d7009cc480463868e0001e08003fb00579c8048080096b543ef480864983f8010c14ceb0010408c0a6d00005880ee03cf3c061a70b0f800ca100000bdb7224807e08009770136c8808a0531cc0042080004744121080260803c3500056c801611359800140801e6d0018d0801c65af480026080146f2dbb94800c08011c3001ba48028096c9c0056173398001eae2d8c00400804555008784804408008510bb51c80700853e270001bc8066084085b000318802cc5941000240801619004a0880220adcac003e0f197800e40838f4d00062080a60819c8700068483da75b020000a08046e50004ec80181ebc4c00920800dc7002eb8800a086b1290000b48002080002f08005b3052f610060d8b0e000460801d350d0164807e080aca90010f8801e3af95c0074,
  0x802135002214823c301fb40018a3f48c0018073e34001c12348c00840253ec008a08004eb020670811608026c300d6e4816e08058ff024308802e378da40032080017f012f988048880ee8002e04656c020c7ac89c01fe0801a51000a88803a080006bbb0224801e08004cf1e17e8800c08001a30544e080240372d80084080158f0d665080a4099e78009636ece4002203af3800560932fc00b2081a5df0000a8800c0802653000630802c08024cb04a248805208626050000b4812628fab8001e080006b63945c807208208250001c881be5a7fb4000a0800061080017f066c19001208053e90015fc80560800269007f28800c0800b996392f0808e080269b09abfc8012080002f0883b0808a0cbd0c006801d96c00160267c0001a0806f8f00b32480160428a000aa,
]

theorem S0 : RSFrame.seg 52999611000000 52999611998002 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014114514004505515105545511555005155545555144115145541555551555451114545554045154145154455554555514545515554555154545514155515555515555115555551545555555555155155155555555515555555555551544555554115155515455555455555544555555055555505555545555155555555514155515555555555115155555555555555555555555555555555555555545155555555555515555555555555555555555555555555555555555545555555555545545515555555545555555555555545555555555555555555155555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999610991808 0x0 D0 7688 = true := by decide +kernel

theorem F : RSFrame.finOK 52999611000000 52999612000000 52999611998002 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014114514004505515105545511555005155545555144115145541555551555451114545554045154145154455554555514545515554555154545514155515555515555115555551545555555555155155155555555515555555555551544555554115155515455555455555544555555055555505555545555155555555514155515555555555115155555555555555555555555555555555555555545155555555555515555555555555555555555555555555555555555545555555555545545515555555545555555555555545555555555555555555155555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999611 * 1000000 ≤ n → n < 52999612 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999611000000 52999610991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999611 <= b) (hhi : b < 52999612) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999611 52999612 RSData.cov b hb hlo hhi
