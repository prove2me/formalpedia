-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999779
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:54:11.965956+00:00
-- url     : https://prove2.me/submissions/fb99fa9e-b69e-416f-b5b6-f40ce2832e3e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999779. Every even n in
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
  0x80149f071ff480320806155000920821408001393acc088228080058f05a108802a09458f100000c802c39610400660800b7b3c6a90800c08001b741fe48804602bb3c000608142810000c0800e0802ee701012c802e08005ad00ba78800615bbbc000e0876cc9000020800c0cc308007c59dab0048e24db8c0004d8dbe4004e0800025080002fcc8cd1001e04eb64003c0f0ef40026082fa41000050804e7381fc027655cdf8003c2f1130020408003ad00cf888010081ee57000348801401dd80002a6e633c0016080006708001333a53010044abd3780076080119b00b25c801408014b702fc748046032c58000e3c0bd400040801e4900b8bc8042045030003001cad000782596e000b6026ca4002e0800017080042d09ce29000c11f1000008035110009a04fe3c0018089bbc00501c6b7c001e080106922771080641997e81638,
  0x80136d0294c0818208048b90042ac80221eef58011008000ef0800115210f590042080049d051acc80280800e7100774c801803966c006259edb000fa080051b0800527007b3d0066203fd00036080038f02ed1c800602770800ae05177400022daf78005201f404001408028bd0025fc805202a52800360a0b840036080045d1c335080440e59480022080618b00fbdc80961e82f800380800517003a48806608936f500011c806a08029ed03a8d8800e58b8a4016e0809cd7002a1081e0081843100191083720662ec003c09860c0028080669700030c8048b6dbdc00a202bb90001e087bac002c08aae310000448016080010d18beb0818802ace001a2cfa04400300fb31c00602c0cac00140803a03009d0c805e11c898000e15bbc400160588f0003c584dd8001e30ea84004e08005cf357540805008007edc2c2a0802e,
  0x23fe4000a021ea0006e01e844000a08000b5032f108014111ec800e40803dcf02cb008066043ff4003a080222b006cc0800e073c340196081773b002058800c3aa460001e0992bd500000c808c0801a7b029f6c8060080679101292c809aba5cb800f211b06400100c5c4c008608001cdc5b238801808020690433488046092aad5000024817c08002d704015c83ba08604a90000e0804c1d10d800540800065170ee0806c08008f9290478806e908b3400460804261002760805008010a50a2bc0805e31e27c000eaf4468011e0c80f40030080179f000b648038080310300056c809a6dbfa80026080023b00b0a4801c080356f03446480fe4ca0380048038b4801c608118a3001f44802408002ef016e2480360800c9d0030d8802a080c091000a8c8036b3a7f8006e01b2bc003003e7dc011405d514001070a58c00080803cc7000ebc8262,
  0x8019a30443788004258630018608009c70049bc801a080015b0278f0803c08020e30df708807e08007c3028b8c804c05436c001406f8ec003c394234002a17a3b000160814057000174800608df655000078801e140dfc008404e6fc00960802ac5002c28806e08099fb00043c804e08000610b6f308246059b4c01568e317800043596d0002009b23000f415c0180036197f34005a3c49380138dbd5a800320800ae5117e5c80e408001f700babc80fc080247901b81481cc08018ad0b4b7c8086081f4770001d0801808047cb009260802208006df0a0a94800c15c054000608000bf0a48f88012080024102e3bc80200809e2700628480ac02de0400300eeb240018080c28f0009cc802c7c9184005e08217df00049880bc0f38e0029802bf5003c00801a21001050803210a7c40010303f54000232c938003408012fd0044408026,
  0x1b0e100006080100300861c803836bfb40058081f3cf0010ec8018082090b000084804203a23000429bea04001208013c307cc9880021955fc007e090a88004e634a24035e0802bbd0130b0802a03dd34003e0f78200058080035b12f150807a080f5f9000634801e0b3440008808000e3052cb0809608004c700981c84b8080146f02fcb4804c25467c004e0805215000a208038086c50000405b818003019a02800080801d41000ff880181e0778001e15a55c00483dcf64000a080a6cd00484880120803be3010cbc803c3d0bfc0078045b94000c13919400120c2be00048084be630002108044080088300e578801209a5c4000c2eee0c001608038d500dc20825e08000df08001851bb46d02f60c6e680202080187d0062f4805c0253e40006a74950004e0800a7f0022948054080078b00dcf48066080030502d1a08054,
  0xef1d8020039c3f800e826bde800142671000024080023b08002d701064900460801c4500c09c80140803f590004cc809a038a3000380828e13000ca081540800f6b005418802a0800fd3274944803c080035501fe3c811608aeea10000408054060d28000c027a00005a659bc40526080de6d000300811608008150049ac8016080210d00a96880080804a45002a58801c080127100fba08048080276d01b2108008039dc0007e13876c0012080037713e3208010033480002a0801e6d09d74c80a80825c43000f248050081075d00209c8070080187104c6bc80b603c7f0003a0802d890474b4801e080106900384080260c81c400700800a7b4b4074800208080410006d0802a50615c00b80807b770129fc803c0679a40032080c5a100013081c808005f300bba080a608019ab02d8ac808015808c03ea0841aef00014080de089118900004481060800f5b012be8801808001af00a5d880141130e00028,
  0xfd1840018853c4c0024080154306661c80d80cd6cc004e0800bb90042808142080017f038b44800c08028310073a482d878094c028204927002dc77352800220d8ec40006122bf800080800bcf2b38b8805808002bd010ba8806804101800105cb908002c10c3a0000a08134ff000234802408026ad05d2dc801e0c00a8000808108b30055e8802801c0f8000c08002e72b3950805039409000f4707fe80216081804900018c80143282bc001e08041e7000a48805a0add34002209a8000048532cb00234b08c08006e07d8c4045a08005f3017e3880060a8819d00000c801808002e301b48c800608006850080d0809808000b308006d901b801001208005770d52ec80240803533050704803004f99c0006080933b00162880040800ddb0052e080020802acd008b348030091e44001c079af4004a08000c104c1908042080122b0774ac803a,
  0x3183cc047c083426d0000c48034080071f2ce4c480066957a800361c90ec00303cdcbc0012271a280018080118d04d4a88030360408006201f6e400820802069000960800e080008301d2fc8036087b1f300003881ea08006830af524803c08007550974c480328bf0b8001608023350f20948044080046901e5ec800608107e7000338807e0800517342754800408001cd02aa2c803c0255fc00060800b9b50cee0802a08005db0068348002080051100aef880069838fc00300803c1f00063480ac08005656cbc7c800e0825a2d000508801008e1e21000078806e155374002808014b10093e4814008026c900913c8046080006d080022308b29106de0805803000414800c0800b119220d480361a343000720a4274002a0897f57000078800c07428000486aa970001808002cf018fc0805a04d934000c20844c002c08015f71a45748010080004318bdfc806208000ef4e047880540391300066,
  0x80335f02014c80460801d95012f30849408084050057e8834e03f14c010c0b6304000c08567cb00003c801e059c4000a20945a8d00000c8038080528100555480100802fe7016be480607255ec001e0802f0b018330806808068ed008d208046663c240044029384002a0801f67020c7880100800e800127de1c4003e0a2008002a0819517000314801c098a6c006e03f07000969cdc54013e0356c80114043f40001c924c480656080052715ead48046080373f003090800608003731d741480120801357022c208014083408004812699800760812f2b000684804a04bf980028737598008008007bb072c68800451d2f0000604df1c004e14c89800aa83cb9400060a0808001008001af00fca8803c140eb0002a050de40024080690b010e24802a1800017873c00801408015c1022df8806c08001bb051d008196,
  0x800503080062f006c81001c08000b5096bb8800c080078d0058b0805a01d0dc004208001670fbb68800208002691217cc80c60805633000ba880100800e5d0141a880089c40d80096080065302af2c808808001013f9dbc802036bbcc003404ffbc003e0835b6d0003888004080187d1339508074b93e88000a0805b1f000c3c807807f824009c08000e505fb2c80200800f47001cdc803a0801145003228804e20a7d4003c10000c1063d5c807e080010d03709880080816fa50000e88064080116f007fb0818808436d50001008040080fdb7000180822213e84c02ee037f200236080628300b89c80c002951c00941e6d740014081934500152c80120800989003d00800a06efc40032344788000a265704001a0808f59000ac08088080028d080029303def1013808002513495c0803e71470c00543440bc0022059118001e34ac04002408004c71f137c80020e0a10000c0c3638001e,
  0x7a216004141f41380042041c7403060510f8002e0800281006ec480185a14f40026080074501d510807608273470003e4802c080d7d1000ebc801640bf600024025968002008074fb00468880060357ec00640800233080042701e0cd007e076758006c08000614b61b08006095c53f00000c805a080018d019e30800608065930168e4800eaa12f80010cfaed80006935bd40012080059328bcd88002080443b003994827089a214003a080017b1cfce0801e080248502df6c80380800977086cd4803408012af007b8480d205e7b80032080062300b4dc806c0805455003e0c800a0306a8001e15a314002a0801b910e64d8800c08186d900213080f615c6fc011c10e4fc00a80ec98c007808104530045c480ca0801c1900a8d88048708be8004a689a1c00524d8b900216048c3c0590260c54003c08514f1000034802e080040704be708008,
  0x58bf08006607d29c003a2005c800240809f37000330803e08305fb000104800c0b0b2400b2080009508a31880080636e8003c044f90001e08030df020dec80360a42e0f00000880700977f9d000018828a0800b290af57c800a0801ce10899a08032080010d00fa34807e082c8ab00050080360450f40094a83a8c00560824ead0001c080c40801efd00bda8805404eab0003e08004ff020fe4826e0d660803320804751004484801c080011b477edc802a132e2800484549380014d921d0002a1c8d6400640806a7500135c8006080014b15ef2880080b2bb8003c0801e4f0f382080520ac83c006e0222e001720aa8d4009695b230001208014710051e4803e0801223189a70803a08003b325cd6480a42283c4005808325b70004ec8080035be4012608051170050f880c03a68b8000608008db002594806c0802c2301325c8010080060d08b92c804a,
  0x8004bd0d3cb0801401c588019c068a3000ec0807b5f000e3880182002b8003008000ad08000b30c3aa9001c080438b00a5f08062081b8400520801951005898808c0250d000fa0d01c4000e080022d01a6e08010080151f00348080542371f8005a0848f0700006c8038081e3ef00035c80121c28f00042080683b00121482e008013070032dc820a052068006208004eb22d7c4802208004190204f0800609432c00080802fdb01d914800a0800049319e00808c1326b803720807d8d0005b48142082418d00048080083dc9d0002819b360000208005cf5df02c80a008017f301a3f480080801b9d00652c80040800b6f00503480a408005171300ac804208019fd14a1e8809c040c40018a0800cb501e69c80141ccc84003c07417400f41c802400020800eb7001720805e0800f4d0043ec80d80843b400c00800209332754802408085a9000eac81806d530c041a3b09b80050,
  0x1baa00022392874005688759000541ab3e8003c045d90009c4762b8005408024bb0029b0813c082112d0007c8851e1cc79c0142082a40300034880200811be10019e8801e1cbe9c01d49e875c001c080068500af74803e03ade0002808000b3080028308b651002c0801979000c68800a080022d01b9fc80900800053080007f0c9f25002c0866f5f00007c804602b9200020059260004c080a7bf00115880180e7948004a020be40034071a840180087cb3500006c8018082ce3f00024c8122262e980474080091d00254082da0806ee90008f480480685740032d32868007653d1a4000604a760003c08030bf001278803208104bf00073480240801a890067848018081de8500112c802208025190082688006050e440104080282100632c807c3659dc000c0802209010dc480780804e5301089c804ac640a0000602f40400460825055000078800c,
  0x572380012080a8e50001dc80640803191015d14802a07555800780803f370062e8800213e67c00640804771011d2482365b6d3002ee0802e57052f7c8088080064102bcbc80300800d1f00696c806e134b2800280802ff50091688012080010d028bcc805c080010101946c8010ab2c94003813894c0004066054007a080038b0800665006a9100cc63e57801001be29800b6081e1f30000ac803c0807bfd001084800a08239e90004e0801e08281330005f4805a0818f110014708030080031386439080200811317004e50802808000df08040080300277e0004e080d76b001a4c806e0831693000058803491c44006242ab9e800f20801d3f001b7480182af76c0004099f3c003c0801ab90039fc800cb249c40096080079d0025e08032a562cc00240803eff0078dc8004a8bcdc00081f00840012080065387f0c8801c0800f3100a380803214317c0016029e500008,
  0x804739001384801e2313e80004080100305b350805c08032d1000a1881120801e0704a4e481f406d21401a41316e40082ced8a00228051270001208013eb00d02c80b408003f13efe5c8002030d40019202bfdc001e08000bf0ad860800a340e3c004e081960f0000f0800e0800595079f34800a078180001408b1773000068800a0801bd9001d0480260802b970071c8800608013570d7a4c8010080808d000dec808c02a9ec010008169490007bc80620809fc10001f081ae0a043400a208003df027c90812608005d1006e94818c08004ff00a17c800cae15cc001a299b60006008019330008e0804e08008f500943c806c08009ef02c4ac81205860cc00240805363000344802407d30c001208115190014d88040080e6bd006e88805a3e8a040038089cdd500002c80040800971002004820a22a05802a875e638001c0222f0005c0653f80030080aeb90001e88030,
  0x8053f3000714804208032f30725a0803c080127901129880720bf22c00240964d4001e0801f0f013140802c08391310000588016080011900db248036080787900ca508068080022d029080800c0800c2f01aba88030080011b080014b00cdb9002e3691d400242266a4000814958400365b38b801d408009c7017fc080dc03cca8010e080012506b79c85de01b290006c080125f0980f8801c08019b10ac860807209113fb0000248024088a20900006c800c32760c009608013ed00a05080682291e000220223d400020807d1b0012e8800a08e7c4000c080035b0637bc800208002c5036d1880ea08306f70002a48036080bfe3000f9880100806c770064f880380800f0d17c218801e08001b1bb5c1c800a080139f019f3880ce08063410149ec80341e39fc00aa09c19000d0020fd00140080008b080015d163e1100ca2e3ddc00300f7b0c005c08031090015ac807e0a3168004c080094f1f65f0800e,
  0x2a00e4005408005ad004fd4802408026530060cc80d208024dd009a38803e1da6ac00f6080033b00d12080ca05634c05480aaa1c0064080033b042ef48056082c11f00014880ae080028d0297bc803008127610000dc800a08071fb000438800809f0921000008814e180001108000650e9de500422329c8005a08085a3000abc8060083ff5500057c80560800373009b7880a00800aed04e9a8800e5e867c00221b1038001e78a43400780e151c001838e854001e08026d5001bf0808a08021a1060c0c805a0800517263298800808057e5001c2880480e21a8006408006cd00b7c08080a330c000600800dff351a0082942fcff8042c0800653019a8081a4080074f088be8804e080002906160c800a08065b9002b98803e0800e170070dc801608f4181000060802c060998002208085d5000a4480420804a45000540804808005fb111750800c16e6480044080059500a2d080044c6338002c0592f00046,
  0x8016b502e05080540541f80014080263f00c22080340801183003d6881382c5f680098081e0b30012f8800601d434004608000530800239181141015205c5f4011802421c02a0080b7d10021fc804a08041bd00164881140967d0010260bf2c02700803419000874800c54fd9c00c608038b70017c88012081961b000f64803a08fc089000030801a08011631aeb5c80100c8c94006c08001b708001d309960d002a0800be12a03f08014080004f186988800404b4200006080033d04b30c80480413dc004e157278005a02b7dc01160aedf7d00000884f00806e9f0004c881a4080368f001da080320806f65002824802e256320000eda804c008a04c9f0000a03069c00300b15340092080002b08000f10a6239009c5fd02000ae080ba0d00454480a00800377023b74801e032b08001e0300cc0044109a240058080028d010a04802c08577cd0001ac800608163d9002710800a,
  0x801d7d00ac5c8024082ca050007a48008b9ba1400840802173000a548006080092f0023508030080078b00227080060c97bcf0000048058083562100078c80300800e7d0187a4800c08004a9025e6c8048082483b0011c4803808003b901e8848078080016707a42c80300823035000184802a0e5cb800340886e8d000030801e02f7840048095cac0008083f16d0004b4801e956d8800de02925400fa711e2802a6081374d000144836e08013871293a080480807ca30001d0800c08000e301fbb8807c080008313d34080380863500040080125f03771080322adc9c00360828649000100802a01c43c00ae080486d008b708054084b829000418800a080035901598480b60803d2101c9d8803c0803feb02009080400800049044f10802a01d40c003c01c494004e0396d80032b1f91c0036172408003c16ac8000240802a89005c18801008031a9000af88018080d355004c98806e02b6cc002e,
  0x80118113550c81660801bd7000f7880024de3fc001c08000f106bdb48036080026900864080800800305622cc0801682509c00920802683001630809008145df0001f081a208007c32ffcac80ba2729e8017411cd300068201c200018081b5290004d08004082a6a1000138800c08a77d9000030801a0a648c01da0807a7d01233884184f5b58001431fb1000241717880054080080f0d26a08064084ec0b0001088044080312d00b810801608011ab008eec800c08019a900132c802c2422cc004215d7b0000a24189c004e080035b025740808a02d0b400965f8200004a04d6240004c550d40014271c7c006404835400140814c45001754803408004eb048594805c080059f1b9c4480067938a0001602d6540020077ec400600802987000d24800c0c713c00042b452c00a4091330900004482f4dcfcdc03e207c02001c2,
  0xd7fe480030c8eb2800040dbd50004e0801a7d16cbfc802a19a5e000080f39100016080250100d7ac807e0800aab39eec8805c08003770407f08012bc22440004080033d463314801e08013930021a88018080003d08000ef046069001a080edbb004db480120d36c0006603dad400189a5d4c002a0800e4b00b59080280809d5b002ee080b62b5a3c00b431eff40066080000b21b000803008016450dc5e0806c082155d000c5880541a7da0001c0808c6f005718809808006fd678cc880420afc1c009a080055739b100813a08079cf00434c839a08006fb05ad9880800800c835ffbe8800c3a7b4001086cc8b0009408078dd0089b8803e9e5c6c01fc1f8f0c0024054624000208001c92f8028805a080245f0088cc805210b0f0001a080001d080010726eb15002a08003ad0f97188022025b54004e08000132588288012088443f00003c80360800a8b005628801aa3bb3c0048,
  0xb8470003266515c000c08029750132ac804808194a7001334800a086bbc10001508038080262900af00802a3d2d4c000608003ad0041208028081d42900081080c0046230004808000a39138c080608cce80001802ee300048082aa390000c0802c0801acf20d6588118586188002a08002bd9a5dbc815c4625dc0054080fbf3000da484740807e01010bcc81f401e9ac00300801c8b018d1c803c59b30c005a08099af0001b880120802659000b1480240800223019ea4802208005173f124880142bfc30002e08019cf007c4480180831603000804807413c1cc00360b8990002a0802a83037f3c803c0800287063ca480220985e0009cd62d38003008004d501bd0880140814aad0001a080a01f236000aa30ba5c002808051c1002ff4802a080c065000258846208000b5080022305a39d0048ab94d40432080d91b000210802c08c248007e2b0cfc0024023b64004e,
  0x8341d5000050813e08004bd007c94802e8e48080026080eaeb0018d4801c0806647007b0c800c35a9fc00382e2274006a4072080042080c029009eac8012080060d1abdd0800609edf5d00000c80146b7fd400063f38b0004023bdd00114080015d080033502ce99032c080092303a450801e0318d40010449754002405568c03c008001850203ac826c034eec00300902569000044807e066368000a0800a3d013c5c800c020724009e03faf0001e074444003c080095f01a24c80060955a05000010801c2d10980008072128001ca0ef30001808009f530a080802a0824ba70005f480600b3574004408021e50049cc80fa0830d000140800cb501413880de0800cbb00204484b05212dc01ba095eef30000188044080576d0043308016d064940048080170f000a5c80600fa62c00720df23000060800dd31274c4801e08019450025f8803c,
  0x92acc003c0800455119d9c80303cb73c004a020d0800160800dc73fe57480140806c7700092c80780801f4b0aa7f480100800c410bddbc804a080329f074bc0804e029bc400300751ac000a0537f0000e04b55c008a08004c128b5808042d765fc000408001df299544802409d68c000238e25800cc04e1f0002808005ad00b64082ee4bfc24000e080082900795880700801ff303bbc880de9e0e2c004220db28052e080224b0007a4803805a80c008e080017b136d40808008000a78023c0801e0c155c00189f0b44003008014590551fc800c02023c00280802ddf0141e480680800925012cf48018102ddc00ac08015f703510c803208020ff00cd30805e0e3f4c002a08006df0021c08014080089b001c488012080c2e300038c82980800581013cd48134090c8f7000014803a080894d002e98810808043af014958814605da640258080038b0d144c8066,
  0x8755f9000058800608001f308003f5008a4d00820b2f3803c20800fad195e9c83f0080080500617c802e080015b0d91888030080031d024ee8802a08091db001254803c6ca35c002c081bf2f0008748016075468000c08003050417f0802ac83b2c00300806e7b00089480560809085000250802808024bb002520800608023290113ac804408070190024dc80c4080f0a9001a9480fe0812815000448802e08008f958b78c803e08001b18396908030080065b0065b08054218048000608007eb0035cc8018085b80d000034802a0467d8005aaa84b4001c080159100234c801208000951116d88054080020b1dcb2080120800445020d248042099d7e3000018800c064e600102037d0400600800a8502756480da026c6800e20801127024b04800e0a85080010080041b00e1d8805c080bc770005f082dc0fecd802d608039a1009a6482504e71f400022486f8000a081448500270c803c080020b04bedc814008006833f8b64801c,
  0xf3b6403c6195888020c1eb41000404dcc10005a0873103000114802008cd5bb000074805a0cf068003a080062f00bea4805035ef3c0208080a74d00cb6480baa6b8d0001a0fb21c0022080010f672a08800e0802fc3007a548016080075100ae908056038a04003c0800355023104802a317e480012080a2b3000514801201b970001001e93000560800e1d0050b4802208007450046808080bf498000280802b990076508014080051109a20880ba1a71b40082080026b08006f7005f710038646ca00018080024b024a3082f806150002640806557000ca8801408043a5002ad08064080563900034880c2092b40100002c802e1b59b8007a02878400124325b00054172d08013e1e7844002a0207b8025c1445a000680801dd7008bf0800a080492b00075c8042c297d80024081516d000750801208000c5013b24800808000c1014a14802a,
  0x8bb4b1000024807815f90c002c08eace900003482f82e9674058e14ca30018008013d906a530803c0819649000af8803008058030032b880080899cb3000028803008001e70c542880180800751171db8800685dbfc00280802a1d0028bc802c490de400700f6ccc002c06dbac0018054184000c0586fc008803708c001e080027702014880620c8e0400720801cb50b9090801e08017410133dc805804c0a400de08e692100001880aa04c51c0430c5012400381a18140018d12e44006a08004fd0b9fa080aa080462700157c82ee7ad55001ec143788000c080001d251240800a080715f0002dc8030a8606c001a08052db005ba8807c083c737000060803c04d53800480800bb9a5ae78800608009250876cc8032080021d054538803408018491f8fc0804808917ff000090803c082bcf10002b880060d0d7c001e0d40d0004a0bdadc00f4,
  0x80001d08006830cd2e50054080247f060dbc808008417ef00016481143f5fcc001e0801a35019750802808015c5001e60800c08170ff00025880a41bb90000a0080015b0f7d408092080048b003e4480520804e8b0030d88098187af800a8051e1802640803e1d001e70801008000f1080051503ca5104ee086da4000a080103d0ba120802a081dfd10005c4803c080024b080036d0069fd0006867888001205cc340054271fd4002a1ad2e8000684f15c000808861c700003480247b062c003a0803cd10689d0800690f1bc000c08395d700012c801208001b106082880180801e0b00a878800802366800300b1ef80010049d8800b4968b20002c05c408001e11efac002808005ab040674800c080017528ff8c805c74989c004c087ef40038080330700056c803a028a10004e03f264007a06646000fa080008908000a70abe0500300809b9500e9348008c9bbb4004c,
  0x800869005ce480041b26ac0012048360000c10c008001e040cbc00065d048000140805ffb006928805808016b50051a8803c31233002fc081a2a300060880d206493400340801ad50012b48042022f38000e08066e3000464803c082405b000134809a08003d7049fe080560471ec002e080413f0005288008dd16b800d639a62c00de0357600284080322901796882143812100018360000000e06e2dc000c0820a4f00026c80129a25d8001e080018d1544e4807c08000f12d09fc8006368e3800840801a690c7ce0804a080176307e574806c146f8c03ac12e82c00260802d9d000b90803a119fdc005408001251c976480660827e80018080448f0081a8802c414b20006430184800f8080456100999880223784ec00300d800c001e14cce80024080056577be0080320800a9307357c803608000e3019090803a,
  0x81984f00009c8056291700001e08000df080015b02bc1d015a08002cf026850801882ffe0050c0c43d8000a3fb3940086677c98000a02c2140012080006d582db0807a08a972d00002c801e08009ad018440801004902000300eafc0003e08826b700006480a008000fb00eb148026080002f22a618803c0800ed1007340806018ed800010080003d080009d0880e100140cad7800e4080535d00539080280e7420004808016390575d0802ab1c7ec00c09b9eec00120801a87003d0880260801bf71e20bc804e082012b0000b080240b6717500000880cc0803fcd000b3081e408026150333a887a6080451300402480280bc6c4000e30cef00012296ce4002e01cef000021cf99400227c8e280074080d321000320807008007c304f440803808001af06fa7080180800e1d297460801e0b7554001e080409100edb8801004ed98000e0338d400160669c0001a,
  0x822acf000194803c19ce4c00240800067067fb4804608066610003f081260809da5001404813e0802afb0ad3b88068990a1801c21b037c04ea080890b010380809618909c000208005d10672b080180801d7d006ee08018080023300fa908028080f499002520801408002a50666c8806c0804b43033c20801209674c001e16e44000040814ddd002688809808591c5000038802808011470074e8803c080676f0072c080184b7d7000020366140012113158000c08015cd157cf080660ca534003402a8ac00560800fef3b5e7080ae0432bc00d8080042d019a3c81ae38d94800906bb2a8003c0805707008a9080380843027000280801c0521b800b608023290007e4803608000c708002a10ce391021c08009fd223a18816e0800823003ee48082020e68005c0958a0002881ae30000202db0c002202f718002a9d6c14001408134400660fd6c0000a,
  0x8176930006a88014062da000660471a4003c0800773003cd480102e683c002a08008bf2839688110042ff8000a100002f77c6f4811c032ffc0022058ab8004e080374f00201c81b80801945000e7485200804e6700af5c801408006f702edd48010069c24001e318c78007a0a5cbc01de080872b006858802a08004d50132cc801e080006d1d4048801e080326300099c80020826783000838807008a5ffd000048802606652c001633d9b00050074c30002e4df724002679ab48006a31d91c003c022f14002608007dbd8d91080120382340028080103d0f3264800e028ba000be08002570805a4824009d83c02660a5d8c900000882160803ab700082c80a20c555800b4080095901004080a008002a12b278080480800061080031304d19100fc08cbec7000048802c036860002e1cce3c0018024714000613c5780008143ca8001e,
  0x808c5d000a5881fc080018d00ab90819210dc4c015c06e94c00020800dfd003590801606887400e00803ed703f2848010080074f08008a50029dd001a080051102599080123bf17c00400800eef001e9c80600cd2cc00900801529008394800c0800eb100ae54802c027dc4000c03302c002a08078d900e17080660802d3b002a148040080020b1821cc800e21e4f800241837c000f653b36401c808025190025e481b6cb6a08002a031d6c00f4086f940024d9d2bc0018082106700152480262f9fd800de080009d08000e9589b6502560800017c9cb7081201580100018028b0000061e22ec00a8080052700ac8c800e081cfa30012c882c40800161132400803008ab673000020802208000d30baa8c802411229c0042080134300c7508008080011b080017f0dad81018408010c9001ba8806c08026830038a0801810f110001a06f934001066212400680d4c3c0022,
  0x33a6800181b7a28002c080018d38f110801e082a3dd0008b480400e5ddc002a080031300588080e6080c7f900027480183755bc0022080049310b240804e5ad3a40048081acdd0000fc802a08005a70194408050769fa00076746fc40012d02ff0000c08042850010988026044f0c003a5caf4800660de24c00c0026d3c002a08001eb04b9a88080080007f080063d0475290016098685300000c8008032e040238080042d21e88c804805927402e22a1cc802c008e3b800720800071389d0480ea33ede000605f7b6000240897c0f000088801c0802b33014a60802039d2200094080478901480880242c2d70000698eddc00620956c2f00002080d802e6f000160e9304005a3806d0006c052de8002408005653b559080140aa99800120802225001a74801017adbc017c2fc89c00d808039790015ac817a,
  0x20650800740e3a20011404650804901dabb80014080035f00847080463ce9c4002a08161d70019b0802c080055737e89880ca080da710026ac8020080047f610da481ec080314b002924816e5133d00036c6946c00060e1898000a0801aab02d6cc804408906610000ec802e080017b0b88c0804e0804db100033c8012080000731d5808002080033b00d40c800a077c88000c368370003c0f07980054080082397dd90802a080c09b0077c4803c0bc21401082f6cc4001a08005d50343a0805808005cb2cc070803208571270002d48070080004308000470641050020080189d04373c804608004bd0094e080c001e660004a15625c000408008211ea6d4804e08019ab0009d8800c07ad90002a08035e70389348032cf70a8007c76cf2000180822f5d000bd080bc624418025815c1d8036603b77c02ec08066eb000e948014a30e7c0006085c90b000250804c,
  0x5c118002629ac34004802243c011427712c001056d39c001208125050018308030061ad000840800565044b6880060800c0b00282c80060eaed0002477deb800a86324d8007808024f5005cb8805a30f23400aa5ac340001004f3e0004a0801ce1004c1c8072413378015c080007125b070801605598c0048af7214052818632400500388dc001808048a1001804800671862800240800101080033b066941002a11d5bc000a080c115000138800c080050b007740806802acd0006608022e503805480ae0809b77004cd880360c58ac0018ab29b4003c0800fd1115334801c2ed8bc00e602bd9000b2080361100f5f4805c082c3a500094c803608037490004a8800608126f700175c8034080de9d000444801a0800cb3018c8080ac0801ad5003d68804a6e386400a60850ca500007880484664b800304be2680048,
  0x844c750002048012038988018c084a5070000308068081898b002740801c080afa3008868808a862e6c001e026418004a1c4144003c08050a10003ec801e25e5b000484b32e00178ce15d0010e089e82d00003c806e0827f8001e080078d004f9c805809297fd000024801408045410089a480161e30480050080092bd6c10880540c2f9000ea0805d790033ac807c2dfe04017c08007270ca2ac82d0085a540214385adc003280558000300800ce5679ca08010082e43500060080960803dbb00093c8036087debd0000a88138029a4800d8083b18900016880180d6758001a0801ff30a948480184c702c0060080698300503c808e89c4d8003ec9df8400761c63b0002041309001c20398a4001c08000fb080018502202d0008080010708002ef032385000401c4dc006c08025e101ba14815208012370d3ea0828e21d38401c8080329f000f64808e,
  0x6f33400060800a7b0027e08118080340100081080300aaf7000440824f7f0001b880849ace400028080614b0131d0860603399c002c080254300133480ae081dad10000d0801208000c5080020915ad25001e0801733004150801e0dd374005208042c500cf908008080037108009eb0046a1002a30049c00120800b5734046880226445a4004409e86400ca0801763216e58815e051fc400940802773001d7c801e0800ae5064bd880845462a0000e082b7b70001b4804646abf800142ab650000a08039ef000e1c800c0b9dfc0008a29d0c002adab600001c0804f7b008418800e06928c00420f77f8000c080f70f00023080a008298ff0000f0808c0804fd90034a881f808020ed009b08828e0801a8900191c81e408003f103461480ba0d851001380804723009600803e08013df085954801208003055c4d60806c0800cf700897880ac05d1b0000c03ca08002a080002928a8bc803c,
  0x80534b02aad0803408004eb0051d8807a176a5c000a0801ca50275a0805408006bb18b2388090714fd8007408099fb00e59080c006a09001cc080068514fb68800e8b75dc00a608015f700267080020966d1500001c811a08001bb00eaf8807e3bd88c011201f93800540806ac10043b0800e080a91300176c80242c128401080801f4b0050a48352181a5800120843d570000b4800c081387f0009848006b3e7d0000e080055700c93480ba0800c5f080000800a080332b01a73c800e054fd0002a0b9f683000004805e0800425c8d240807402ecd8002217ccc40090080049d08004cd00d7f5000c14aef40338080bd3500395c806a080a3e7005ce881342263f0004e080673f0003d48022894cf00078039ea000e6081714f000b8c801808004e10eafa4801608016bd1370b8800e0802a4f0017e480e4080574d00a0e480fa17da20012064cda0005a0804b2500344480020800d8b002db8807e,
  0x2912480036bd11440048096caff00001480ca0821c530003a88056035d1c00283f891c001e0800af1130fe08048080050b01cc508086080335b00a054814a081799b000a70816e08007270614548372082647f0009d082d06dd51000280800293024d808024080035908006470067c900c00806d61002418803c042cc0003204368400580800419179fc4800e08000df08001330ff3d10016081ea1f0002c48030502344005c0800f591350ac801c080758900080480081b32e4000a080006102d870806c01a7d80020023348000408027ef004890801e0c762c0030ce049c0002213890007623d7a401160b8628011a08044ad00b32c802a330f70003c3fd5580010d3eca80048080031d010c688098072c2800d209296c018a08000f11ae80081922a213c02880800eed00d1ac80c80ae784000c0436ac00d6321a98001a56543c005a,
  0x80c8cf00029080d0080008308002e306d831004408060ad00068880482bd4c8004602bc8c002c080006d150794800a1280a0001a031a7400540800c73484e0481de0800b65008658801a0645a4000606ed58006c0802b55048bf0804c1000c8005c01aae000fc084071500053880fa08054530207cc812e0313d80316100001f080004912c27d0120087ee8900006c802a0804045009f48800e3688cc00520805d3d002148802664c66c001059f424001a080010da1fe78804e08000973da6d48024080007f04c804801e0803ffd0017f88010030c780008120968004c08172d5000b7080261017d4002e41fad800500801d95001ca8816c0800047080042d04a131027208538ab00019c80a008000bf08001f3093025004a0800e5d01f5388058143ef800d4861920040c032778003c02f97000020806ddb00544c800c0804df901297480280a839c00127a238000180800175009c308014,
  0x56944002e0805deb0003308086080a0fd001eac802a080051b16acb080a00801d35000a508030080490302889080380800b3f1b9e80803a706e9c00242485d40188c78bfc038448d4ec005208624c70000a880661711bc001a3d1b4800040800029100003d913b0100900801ddb008820803c0222a8001e13a214000c080009508253c8036080cd57007fc880240801e0b00096080360d1364000e13a8e800221b9354000608068bd015af880660800fd90deb34800c08bbc870000248050080139f07613c8064080024b0d215c8254044404008208000c17f497080140810f61000158804238d43c0004082d6890007d4805c080079f0079f48028080095f002b5c800c04a9dc00924c50980016c609e400ea8a061800f80803191000878835e0801e4f002b148042080a8c7001ab8800e080265300514c80240801d630020448012080038f003fa08040082cb01000ba0805a046e3c006e,
  0x80027703eda880b40801387001620805a3618240096750fc0003e043a2402e8059bcc01c802c7ec002eb1ae1800780b0568000c1c5f000038ac0cf0001e19600c004c02dda4004e34f860005a0bdabc00d42323e4009408000b50800115114775004860ed54013e0800097025050803e0847dc0114080114501237c80224720380014080016108003b902f4810006080071f005474807c0804505024a8c818c0821bcf000a8c800e38255800780806d9900042883940363300066081895500060c804e056b08002c164c50006a061b84002c01e0ac00242e79bc0058080006b343ac4804a26c82800060218fc00241938ec001e080055d269a2880241135a000ea08016c3055de4802408088d300044c80940803e1100147c8038032b4c0060080025106d02481ec080099b0e114c801225bbb00012,
  0x37f490009c038c98011808085630007f88054023b800102080b2ff00015c81029d09680174ceb4d001b008179db001c508270d2de90003e08010790028dc80128f7bb0002a033c5c0040080d2b30030e480aa0800d5503a298803608034e10780f4808404fdbc00180800427196844806c080119b019c348006086ea17000100800608371c50000d4803c08003d700461c802e080003508e620800808013d5008c908016080d6a50008ac80449de2e4008e08010bb0eb140833206284c0136080bed90003f0802c08003fb00645880640812adb00129080081b9a40005a083c5c004601d10001bc0822c850001f880c80801da70015f8806a0cd44c002c08001f70aa69c8006adf840006c0807e6700083880040800cb32917e0801a02258c00100801c8d0809dc80300349ec003c080031d04569c802608007e1004448801260b804003c080018d1ceab4800608012290029c0801c,
  0x8005d50041048008080003b07e16c8076080008304e2108362123b9c02da0800ab5093d688120c6cb88007e080399b04373480141f29d4003c0808e51005a2c801808078a100064c807813ea4c0012228418002808002a50160f8801e080056501b9cc800c0e71ec0038080032b099e848070ac5d14008a1463d00020080004f07003080640b0ce8003c080015b080052f00a5f10264456eb80012080011907290c80262709c8002418d01003d2030d2401d401f75c000c0682b400c00376640040080365300075c8014080080f92a0948016673248005a022704000219c8200052080a6c002408000a308001c10c5a6d004e024618003808910bb0000388046166e840006080057700e970804a0849e9b0001b4805808018b90f4cd4803802e6c40064039d5c001a1c6660000a0803c6b036ce480b008144730001cc8022805578008c,
  0x38bbc004a0f7c300366080125f0015ac802407aa44006c0a7aac006623787800300800dd5035ee88294585770000c083632f0002a88046080006508002570caa1d0008087ea7b00010c802208ff580042a10d6c001a083d92100022080542181e8002e08d332d000054806008000c70b313c80d20f1ab800840802669000f308002207b9c00fa08007e1435e8880540800bb701b3308018ad86e00042080026b4a6b8c80060814d0b0001b0809055a49002960800bf500346c823e04c6680092be7c74004e080034700821880220954cc0048ba8ea400420800b112cbb9080b408000df08000e90aeb2900020806b9f0044cc805ac995300024080115f25b1b88028061db8008408016d900fe10802c080307d00e01880ae03582400840805b6700bd4c804805a494001c08043250033cc808403102c012e1c27d8008202dfcc00620800fe9000f40800a,
  0x80127d00408881d40801edd0034c0802e080106928631480906a43dc000e08002c5009bf8800c095d5af00001080400807fc900aad080180832bd900006080120addcc00fc5bd18400060898845000048807e08003fb00624c806008003290148d480481c29cc00c810f754001224da38013048fc7803ba0ee88401401f5d0400480800607040d44801e08036e90278a88028080008b080019106d6c9005c113ad000160e703c0014080030100babc802211a978000c08004190302a080fc0800593236358804408004bd011c6080b2080021d010fbc819e080014b118bc080a8d41cf0001e642f6c00140254cc000c086bd890000ec8010077874002a08001990b31008080111e0000420bf87c012a04beb800840f6a2000da0802875011c4480126f4168001808013490068c8802e083a2850003fc80141f4e9c001213f750004808009a300316080be,
  0x800443106dc48006089f47b000018800608004093408b4801808014a103a77c8006cc13200030080016f080043f013501002a08001b1019e9c80f208058ff01974880de0c07e4003a08000c548c2288074a89910001608003d7060144802608002bd006a58805a4d703400c03591ac012004d3cc00d66e17380030170688002608340400160826315000b40803e0400ac002e080d6550029e8802a117f24017604b65802ec6627f000480801d7b0066c0803c08023bf000b88805059e468006a080134500bcac80960801d09001e78801203ab6c00204b9a4c00400801669000b6480b40800425031824808003493c001e08000fb024b20803408106430011e8804a06b204002a081c1ad0002308022084b81700006c81040865fc0132a55aa0004e0802e2d076754800a082ed59000390804204065c019404079c02340bf15c00c6414bf000b4,
  0x800d1f0089448022b7d1e8006c50c22000500e06c0003c08071ef0037d88088081bd3f001c08801a081067500023c800a08005d100eeb0800645b15403ce0821f530005d8802479f40000040804dfb00268880305b13880006093a2b100002480020291f800702850a8001401ac80006408157d3001638800243747400101db0140002070db0002a5f749c000a080020b08002d7011599018e04145c00820801da50014e881c40800af300f88081480800a4916acd0807e08013ed03e39480204bce2c00540ec47c001c09cc11500000c804e080048107b7c880960800bcb82521c814c082663b00014c809c01b584000447d96c001a0804f07000700809c42c568001ebc1eb4027c06deac0058083bfd70000548006919c08003608007f712612c800c080044f4e0da48062082298d0004f0814a0816c370018dc80464a2e30036848c9200076,
  0x4c6008005c0f62600048080006508000e30400910024080cd250015b8803408d730300006080321e4a5c0030080986f000244802208b7085000018847c091a60001c463db8000208001f71992dc803c08032c90021c4802a06bcf8009c0253a0014809897000fc14728800f0080003b06baa880200814da30012f880421e497c000a08076f100ed60807a08010690042f4801c0417fc005401ec0c000c0220d40080080152909db448094080015b0349a480ae0861a27000030801808014e710ce00801a04cc6400360823fdb0002e080360802141054a6c804823750c007e59729800a20801ce101117c802eccb358002008037f300057882100990b802aa25f74c006c08015410ed3548002b27c08000c5ad3a0000a080e7c50002048060093171900000c8068babbf402b008002dd2b1844800c09ebbc0008080321709331480220802b8d018210801a,
  0x802cdb06846080062915f4000e448858001c5dcb4000120802cef000cfc846e080092fafe8408056467ac40048080030108009230053fd005463e3b4005e080006b272be080180f59d00032081c30d000a04802a0ac9ce3000008805469c070004008000df08004690185d100f80800a9303ec6080fc081fe790004b88280b84b08001a0cf19400340802cad001554804a650e58005a0800833008f44800a080172701b0f080080faf6000520b0c4c00147c0db400d20367d0004c08690c70000788012094e84000c08005b3017c64806e08184f300028082da4a4354002a02038800200800a130a2cc8800a4d1fb400688276bc001008016ed000d14804405993c00c4a3b8ac038a08000e917a3f0801208012df109dc480260804f7b004a60806408021c1052968801238fe2c0006436c98004a0866c37000034800accfc00008c080376101884880e8,
  0x8000f10571e080140804a4103c658804c080ebed000de0801e09864c0098042c34001e0842f1900011880120800c770275cc80180d526c00a8437e84007008001b7013a048042080082100b790800e408e4400963dc028004e0801d41185e34805808019b500be44800208043bd02c998801803e678002e0801ecb06426c80c2080af7f00086880221303ec04941cbe5c00d006fb64004211e5480018080215f00f13880ce4a587c018c080017b04674480120803bcb000d90804c1cc2d8004e08f3fdd000054801206be6800322fc9d4005204e63000300830a270004b080c855da20014208074890003e480140c38653000004801e392f6801e0080ac57008f188016080045d0109ec8006348b40005c09e816b000008810e081429f0001b480526f5d78001e0391bc005466951c006008001392b0194806e019e980064080013708002a1039c010030,
  0x801607122b2c8018135054007e08001cd028b90804a0203ec009c097e475000014800aabd290000220368c02d008b47d300007c809659a860001008034f10018c0808408004090d83d8801208007d300414c801403b0a4002a08000a708b9e88016080019900f51c8096048540002a1b320401d408017770520ec8206080873500f898805208065110047dc80f808007e16a56948160222fe4001ab3891000100800ed50167d08024c2314800180801b3b02077880ba027d4401bc0801b31016f74802c097db4001e698558005e0fdcec00080801727000f648016080013d0130e0801ace6464006401d15400149cbd940048170fd4005a08026c901d038800c08026350027e0802e0f6894000e0864135000148804e080165500fc1c820808202d50008ac81ec01f4f401f208003ad0cef40811a081ca690000fc81b0086f371000024804ac92608007c,
  0x1dd01400120800e950188d8800c037840007e11e2d400fc080108500f3f4806c01e9ec04aa38ff60010808001372a865081e00800d2d0069d0800c219b48007003b6880048080032912b928804408139b50019c080280811b15000e70803e080137b03dd5c801c0a6704300000c80420800d6900cfd8800c72ff60001e0802e97027ccc80180809e8f00642c8024086ddc300003c80320800359039e68800a03ecc4004a080a00100f5e0800a14e8840042675048003c0815197000a50801808000a7080015101d52101040396f8002e080296f0007bc802a02eb18006221ad540112080119b002400801a085553b0000dc800a37525800620452240082080055d08007cf0032d100cc0413b801aa080039701e68483fe0802dd300aca880300808e15004ce8802a138f94000a7c25400062081032b0008e48016021750005a083ccf7000294806808009a300e8cc801e080281b006cd0806a,
  0x575368015a08227a70009b48174080008908002591cc2e5012c0826f8100012c800c0276fc001a0699f80048080005905cc38802a0e58ec0034025d7c009008396310000548054080003d08003ad0a0d7d00300800f4d004f74831a080c325005680807e2354ec00660803707004238804c08005d11c88a080380801993193b708006091c719000014807808002695b8074805a0800107191900802a08008dd36ad8c809608007c9005080807008000a3028da080f0080010f0af2c0809c0987d8009608004eb1d103c801808018d70098f480620801fbb0081f880160803a1f02bf14812c1e4a34007e0800d1f025b4881440800d810cab60807e3f717c003e0209d8000c13dbf00036103c940046080023b0473e8804a08096fd00857c802408003e5adbfac802a0809985006298804e08172b70006ec804c39789c000808093430014ec80a23e92a0000678625c000a080ec69000f008072080164500afd4801811d09c0038,
  0x800d1318bad880ce02600c00dc08019a9020c4c8314080099b001d8c807008001a5089cc4804a0800641106598807e080080f50783c803c08020ef00abf4809aa48830027e08000b508002ef02dff500be080015b08004cd0214990020081238006a080009516ee6480320800b29008f20804608023ef08ff34801208000c501d610800201aaf4005e09e3d000360803497005124809c68de3400a4080aeb90028c480a0082a47900020480020800d3f699880809a4e839400260802f8300c40080107e7fe002780801349008890801c4a8068013a06c574004817a43c003c080032b009e14833008466ab0004c481b60afc7000220804d8d017f4c801e0af650002605440c001c08006fb013b54802c0ed604001c0bf8740008034e640034215e44001208005bf003cc0801e45aa040014c0a05400845528b400340e69dc003c01f0bc0084053e140242,
  0x4afa0003e08019c713974480b4082ad9f0000748006370eb0006408031610531d8805408002c581d8c0803c0817b0f000138822a1dd46c033408000c1022eb4819e080065b05cb50805c3df76800600756e8005a0808c1d002b8480401a490c019e03679800a208163db00021c808403507c000c0489b40014080052f062a4c801c080233500132c806e0802353006008800a0800a93017ae4803208013433eb490800c66387800420e2acc003c30f8cc000404c674000e0434f8006603c60400be08150c10008708488080085f0044c080180408700054d64038007e08007c904252481c002e0d4023002d4fc002a9a1d68007e0d4e540064026dcc00020802af1001790800a0b730c000c25697400500820f890005bc801281ee000012b767f400040800dab03e07c806c08039fb034a4c801e4524c0000c,
  0x5f1640178080c8810070ec80f00803b71052c2c801a5b3ef8004ed3a014003008003e51ce2248054124a84005404e15400160800e3b0c63908048080082301b4208062080181d005e4c803608002ef00f8b080362b0bf4001e1a0f08002208009f5717dec8008b0c23c005e01bee8003090d5d800660801ead02202c803801f8740004c56784001408004fd004ef480a6ad6e20005c0800b2d008678800c01ef70004e0802cad039574804601bc1801fa08004d5011374831608000c508000c7020ad9018c29fbb0022e3b0334005a080e675000a2080261dd094006408001010310ec804408b9ad3000044802a0509b0002a085fc45000194801e080018525f520809c0c85180040080094d926ef88020080145912d558807809fcae1000008801c080095f277b0080021be1ec0012080042d2aebe8800c3b62c000640800443038ad88038080875b0015688034,
  0x5c384000962f7bd4000a0800259047d00803c080089b004248802a081019f00362480206e218c0052684630001a0800347422084804809ce2400880988f9b00000c8002080025f01e488804608082b100a8fc80121cd3e800020800655002f44802802e284004408ea7a300004c80160810c4f0003c08012859b6c000c08032f9008fac8090080064911c73c80125dd1400060080315d001080802a0800b1107d6048048023724003c0810a2d000114806c25469400cc2a82ec0006080042d5cd16880840801a050182a0800608b65ed00009c827020b43402d2024430004208056e7001874802808010212bacdc80260801ca30038f0802202fe14002608004c700a820801c08093010004c8802c08000e90110908052080cc890001d4802c08002cf006db4800a08001850096c0802408022db002ef880380ae7b800a8a373d8000a046efc004a082c4710003b080a60df8fc03ec,
  0x885ec4004408ae2c007e02342802a01aa38800ac432d50002a08005ab4f74e4805406ea0c00060803457021e28801408005ad002c008108080019106a2d080180800a6f082340802a08b61cd00002c80305ae8dc0096085fa0004c08001b108002b30232c900480800713057738808604a3ec03ca0806b930004f88062080286700400c802a080326301bb00804c055cf800720f3e4c002c08031b1000f34802211407800128b3b84004a03ce50003c08039bf00b76881320574cc02e208031030048b08136080ada100044480026e302000288c811000363a4e5c003c577b24001e0800b290021308018080007f01ed80800e0ce3bc00120efec0003608475cd00007c8028084125700024c802c0830ebf0000a480400acaac000608009059d84e0801e0802803004e3c801e0816e83000558809202d04c01860ebd0803600806ff5000a5883fc,
  0x230b8001409e4700018080228509c980801c08018130062e8810410bbc002a008008bd006a00833439bf5801163d3ed4001608140750000c08006c7812c005606fa88002e08039a10113dc8072087918000609c0cc00308bef9c005008004cd010f948054944024000c08043af0201ec81660318f000ce30a5f40010080067901c11c80260818d09000ab8823208062ad00053481f4447a0c006005990c002a22ea280010080061f080079f003ee9002a50c3dc001e08097a5002aa880500800287013f88805e081959d0003cc80a41675dc001608718ff000078813808000bf1fa2c88204289890002408002ef05da08803893fd28000408b8adb00003080080800a7f0b1b80801e08027b90018ac80b20819c2d0001e080d40800eb7101228805a02bab4000a08004450093f0803826080000060810d5300082480cc2ce5f4004c0f441c003c,
  0x1df988006cca35900020082b685000070800a3b703c00126697c8001a0834a0b00012480040ef694002a0804aef0034388012080187f000e94800808031090157fc804608028bd00e268800e080ed37000e8c80ae339470013c064c680054041df00074bb5358004c08003d70a659080300800833007470824814c740050808010870bb8f0804407d558000408051a30046e0802608165b90000dc80180b1f04002408000351585c4803008402a30000bc807e040f00000a0ad9dc0012080046901ec4880063d263c000c41150400720804e1d01224080e40800b1106d458800808002950f9e988004081f0f3001260801208027b302223c807e0806f7d001140800237f6cc004614efb0004e080001f08002f5314425003c0800e572f766c800c08d1b4900003c80a2083edd90000c0802402f5380038080098f52826881cc1440f00078083b875000480801408015411887688040,
  0x805aa1000eac8030090da400421963e0001a0ce440b000004801e01f91000a603ff0c000c08026b3013bcc8044080bdef000fdc801c08439d90002f4807e0805fe3005a90808008000951d2370801608150a30000cc8018080535d000aa4803c05f16c007208000c5080016101ab6900780801517021618826017b49800ca082ffa7000144806c75b8a4003004659c008408000a7794d84800e024b980030097778009c08000fb08005cf0103a100182d94f0001c08006f101afb88062080065b0a86bc800a045ae000743e4448003a08158ad00062480bc0d604c000a0803605052788808c0800a3905e060802803ac50005c187a9800a6b27d2400060800cb90022808026080e09f002234806611009800282b87c8017c0805aef00a4e082c40803805001e88845608428c001e02eff0006c1efb18000408528dd0000308018408ba0005608006f12296048046,
  0x1af07400c427612c0044080ba17000c048028451b84001808004a3014cdc800239ad08009008138730002788034ab1170000c080145916a658807e2c25fc00aa0805ed9001958804c0807a9301017080420800035080067908d325000c0801f4b00a29c801415322405ac08295b70005cc815408001af01b7a48018080022d32f34c8014080354102e3648016040998000e0669d4000608025b100fe60802a0dc72c0058080483d0013ec802a0800e5d6bd6d8800864b15801801f71f80072069f94004c0802e1901e2c4802426ea94002a080161901fe6080f608009ef0a694480180aa1e40008047b94005e9bc6b800060800503a883c4801208003fd3706c88050071038006008006790823b88504080b33f0008e080cc080514700788881c2399604002a8c8130004018a710002a0800065149b8c80120805c33000dc880420807b77003f9c804e08005e70793c8802a,
  0xb7a7400260800a1300f41080185ae7200058667a7000060802b130cd734803c2f02bc002c080069d0d401481de08007cd193ea883840882a3b0000f082fc080a2b3004b888006700cc4006c084c1fb0000bc80240800ef921a72480120b17281000008801e0801db705bbac804c08002d73c1944800202e9f0003676e5fc003a2e0b900050080c14500913080420800a9f53bf6c804608006072b08608006045f840092080504502a170801608006fda23a44800808e54c3000014801808060ad00545c805422eacc003408009a9015cfc8014047edc0034080dde9000d74801402749c00120800599004268801608028f700222c803e08000f10274908094248658001e080010d01308c8006081cb230000c0800208000e308001d30ad41d000a0f679800c6080a4590003248258080a47500090c815e0801951006d70806608000f107970c817e08008db017ad8801445bcc0023208000f10103d4810a143db800ae,
  0x2c1f00020a3abd000840803d33000628806a080170f00189c803c0801f4902ebe4803e01baa004600806785005d6080a81ed2f0002c081258d000418802808002931db9c8805a080050317976c800e0801ddb0862a880600cde9801863795d402700807c6900815c800c065cd4003605d2f800400800a673a375880e0086ee0f00015880060812f7700014c80040210b40014080cc8b000164804e088ad4300005080040328c8002457eb80001e08560ed0000b480364229b8001e0880bb100009c8036080588d0045f0800608021e50848c481e008003c704f23c809ecf842801065ec5e4010e0801eef00090083e408009f5044688800c069f6000324c5efc005a081d2ed000cc880a80800e8f1557e880960f0ba4000c0828e7100056c80128269f000969caf540072080658d0016c080580386700026080023900cae4800a08000a30595b0801473fac80016,
  0x2605005aa08003e5163e0c804812366c00028897d8000c0e28d0002208016550401c4806026a63c0036080048b08004a900bd0100ea057f3c00089d9004001e0330e00012080091d2ef934802a1000097059d08801e08035d500e09c800c0808be101136c80580815b1d00083480501316cc007024a1ac001ecabac8001e08000b508000e53f3ead003c080b047000264806c08020b90cb55c8036080009701f9b08716059674002a2d34d0003634acd400600807d33000b2c80d012f2040074808ebc007e080fbc3002a8080220801b370216b48014080219700387480100da0ac000c080009d08001e7035695000c08000490376448074080010f01fa2c800a0f0f78000e4f8ca4001c04107c01880840df50000c48004d5a44c000e85bac0001c080006708000f10c9c4900300b8f98003c4954b0003e0804be502803c802833cc3c0044081300f002d048016,
  0xaa015c000a080af13002f1080960bbf8c001e0800463009e28809e0e034400360b59c0004e08029d70030ec8030065edc0066038198000a080a8e500036c801207314000d20800301ad35a48012080462504dbc880840803f0b02c5b080180801a0302b2c0800e04769c001608000b3120b88800c117de0003208080c00106a3e9c00a40384d4005a080201100706080f608003a102d454819e082f1a30002c885dc0807c67002f008016080074b18ab6c8012080006108004cd0338d100780800d3d0015c0800c1c2c1800a40800eb727212080160802ce901b2c4803c08e944d00003c8072784a58007808001df00b1d880060801b2507199480200566fc002a660988003a081c2a30008c48020b7d1b400280800397080055100e8a5010a08002597f4f90801209529c000a08006ad21d728806ec1d1f4004808aaac00ac09327fd00000c809804d374002e0a1dd8029c,
  0x8005bf2752f881d620591c00de080031d0a29e080ac0800ce3006d0880125339dc000e0801e4915b3a880220800757801ce4800c080080f32411480300801d7b00b2a4801a0800a6701c11880760810213000c54800608001511ffce08014110678002a4740dc001808006490e808480640801de1000aec803807c18c004008040f90009fc801812a014009208005cb01e7e88712081b6cb0018e480aa0802e3f028bd08022081898b00237c8024082060b0001748008080728f007aa4800c02453c003a01fe480006b89d64000e14eea000641262580042dc5e1c001e089c9e900001880060804f630079ec8072133308002c0800827002450802e423b1c004808089b300f0b4802609c03800900850c2300006880fa08010c912a8b480c0188b4400140c6cc4f000004804e06f20000c42018e8006607074c008c08021b301a2fc861202527000b80807589000300800e,
  0xdc3b8003a04427400020a9d0000120803c8500799480240803acd000c7c80060806f1f000538800a03774c0006082f9e30008e8800801da5800180477b802aa5e4de40204080159b0cbc64805a0800eb7361fc880261d03740054370a24002a08000ef32d77080d60804fa500612c806005a75c001ea29678002c436330000c0800419010658800c08005d103766080063c26a4002208003e5011af080800800355b89cf0805a080191b000ab48012080038b20a598801e0879a5100019c8006080010d0800119096e31009630061401503121940046080002b7c0218804417729000400800d7900cab0800c0e059800b013d288005402d070003c08000a306c4d8813001f878052408240d90001d08010080060d078ff0806608000fb08003a902748d001a08073bd0004f0805e08007bb074c7c8008080119b001c0c80a01d48f4002a02cfd000200802c0f008ad08004,
  0xc1e88003c0804fff000ca080221fb69c008609c1e0f00001080f6082d30100030481e00803af3001c6c803c08006230230d480042c961c004208157670010208086045c64002821b85c00300808d9b00038480140801849001d74801c09794e900000c8084080056500ee5c804e93be2001d008018c7001a008142081ab1300014481028177880042080058105925c801a32e7c003780d29700010054e10002408000ad0d07b8804a0800509002e9c805a04efe00040080008b04482080080800611a9df30803c080713300048880be081799b002634805008009e300de4480e808004e101284c81aa15d878009653b20c001a08003e5006778807e0845d1f00008c8018a08434001208001cf069ce8801030f76800ba08000a708001370315e501261bdbd8035408001df027420807808082850015908002a28a4c000c94660c00246f2d7c008a080224b001588804808004c708004e1003a490018,
  0x80265300483c80f8080076103bb6c81fc08013eb030f0c813e0825aef000060805c04d9680004080543b000660801a080687100295480040295440032241480005e081003300162c8006080069d2cf6e880380801da7106aa880e82201b8003e0800f9502a67c807c11ccac001e030438016a0800025064a8c8030080d6ed000bfc803608027770015e8809650e52c040e7194e000ac08554d700004880ec08018a70180d0800a0800337080035500efdd002a08003cb0da688802644e48c00e2080b179001e48805439def0001a049edc002e080001f0b7c0080900803bd100a4a0801e555a7400964a9bc8015c081231f00054081a008011c511d58080160800139020d3c805c0cc01a5000004802e2e0d4000541c45980008080e8310002a88004080003508000ef054a81001401a7580078048c6800820d2c540036aa7a6800320829731000454801010b8f40144084ef8f00024c810a,
  0x800773005f6880360803a1f05fedc8046080a4e10002a080121ba044006c080023b52a9c4800625a5c800363ae4ec006002438400247a51ac008401c35c00240aa1b403de10f45803a20801a690c564c805c03794c00460a45b00086c1086400064a6bb8000a08010852b90bc80083110a400041c6d7c0050080169700126480240889de50000f480a6cee338005608003fd82b7848030045694003c3512e400100807de90016d4806209ded00058080004923a0008096cbd7d4017651fa48010c080021d269c70806c08012bf080868809e54985c0070080078b14768480d406c13c00fc0d82e40154061d34031a364be000480d48f00016082155900015c803e0214e8009c47ce30001c040788002408007c900fd5080060862f9900003c800808045550077fc800408054d10008f48084,
  0x1f68c000263f7bf40034080377507eb348038528d3c008e080005303a980813e01c71c00540889dad0000fc809208041150050d88006081f3730012a48006351a600094080d82300163880020d50ac005a0803e8104cf40808408156bf0009088016080b99900042c80140802fcf0047ec801008000b505ea4c80bc035e4c001608003b96855608068080aa8d006df080763a9c14001a08067030035f080240888fc9000068806408001af080078d00fa21000e1081240028080df85000aec80360880e45000138801e05811c000c0800b3f2b3134806c01d54402d041aabc027e080017500a280810805b2b00252080e375001a9c80182a283400165f3cd0011613f60c001e08008ad0198088016a78a3400260805527000df0801e5b48e4001c0812f350008ac8012282df8002a08005bf0044ac804406da0c003c080ec69000664807045d2240002cb07400114,
  0x8455ff0000508064c9a60802ba2a36340078082e3fd0000a48334080068500a734811c0810e1d00052c803a0800a99002a30804e08037450367ec800e0811ce3002318808a080f1af00017c800c03afe400160800883954300801e0643ec00e0080246b00ef148052080050905ad20802a02331c007a0824a73000e08817a2f4adc002e08003d702a8e8802408002bd253680801a20128c00360800595004520801c1e89e801ce080f3410027b480180d3434052a51f38800f0080bb2d0020f880be329cf400082fc4dc00220781f80006080c371007ac48018080048b0c153c801208002cf038ec880320322e4008a0814765000100809a0802ccf0323c4803808016b5094ff48022199ab8004e08003ad02871c806208000bf387d288006080122b02cfd4808203a7880008080ecb9003758802a1624cc00d64c88880176dc8d3c02083c9b4c02c4080943f0006cc802a,
  0x5a8bbc00362961a8003c168b70002a0800f67003bc481d608014a1258050836609158ad00001481860818d9d00066880040e34f00006899e8c00844a5dac001e08002810800427018f01001220e4640044d2be1c00b4294f94002803c534002c08010e700f82c801c35c334000c08039a7000ef480600800af3001b84815622ce7800181248d8003c080044957fa20804a08001cf080048b01003d007c08002a10394ec805c0800ed14b613c80280808af50002048014833f0c02220822ccf0000a0814e080ac37004b24801a08014bd188710809033b270005e080461302235c80380804efb000bbc82920c14a0016408254f5000308801011599800860802011002f2480520800649446358804e9007740158080d343000134802a036f980022080089f569dcc80960809aeb00ee68802008246050002a88040082b6db0001f8801e1bd77c002c0805d31008b64801608010730019c88014,
  0x4317a4038e04ca10008001f030005a080485900772c800c4db81c00180806241001954802a080040f033040803a50da740036178f200078084b39500039080384e80000018080201d08e1908088080007108001070c4141400c08000617079e88072c2070c00303461ac008c080614b00ece4806a3cc5e8003c08000495be900801a170bcc00100800a31702a74803c0800bcb020904806212211000660802da103fa0c809a3920d0003008ae5a7000030800c0801f7b00d698802c49bb600064819648015e0806209000964806a08193ff0025c8809ece416c00d00311dc01e2080181301da68806c783e30004608032e90793748314080417b00361c80522cb6680036034d3401f2085b2830001088014089242f000100800c6ba038004608047cb04479c801a0800e1d0016a8801232564c00360800dc9056cd880880800463010a58804a0594c40070,
  0x2f8dc004608011390cc7e0803001df40003e08006b9db1f6480640800053080011549d1e50008080092f0155d48006080166d04ce20802e08002e70f6a2c813810233c0024058344002008001fd1374dc802262d3a8001e02658c0044080a9bb000be4801608016e505f14882e2080501d000ad48084193b3c00e00278ec00ca08004490b1fa884463bdaac00540800065080011903b03d0018086346700002c80c6172118003a08000a709a7c48042357150004e080143b001dac80021106500004058968001e03f1440032c83518002a04badc0028450ccc0050398f8c00280800ed500bbbc80dedb65880008080c767008548800c48be9000c40826e37000eb88078ad1108000ea9e8e400880800305080064700903d003208108230002d88064089013d0000c08168677b50003c0800959008748802c5fede00102063e5c0046080051701ea5081b2,
  0x8059170031bc80380803635053e4c81320800b2d076a38825c0446d0004a0800d811167bc801e0671800042081089d003074800c0850e55000244802208017d5001020803820fad0001e0e801c00220800c9d0b5170803602af3c0006080062301561880f00801a2300493881d0080032b02f8d88250082b50d000528816214195400064b8a48003c08001fd0e6af0803c05e218003043c4b8003633b67c03b60e9560001602eb54007e03e058001408002872b24108018090eff7000020804008010910013e0800c080028308003ad010519000808077f30007b880040808927003d5080020802ff5001bc48010080914500021c802a081177d000468808c08019b500c7a0801c0d75c800500802719002eb8805e89d00c000e080122b0018d080660b37f400d20811a1d00014086c650bbd4001e3f3628002e97bef4003c23ee0c002a080010d08073080140803aa50041f8813e,
  0x53ec78002e08007612694cc800e67ae7000181e04c0000a08005f3012b348020039ecc005e080067f02e6508014080366b0017c8800aa093d4001a2c3e4000360807969000af4806c08035a10030dc80120800c5f002198801c08001b107c9e0800608010030c0a748072080009701b630812c0800be1001ff8825a08011f52e9ba48012080138b160a00805a043f9c00521795f800501824c8000a084950b00003c8014080004f04d9cc805401f444009c0812a9900141484b4d8b034004e08001911e94f8803005ea88002608f8c3300001c80044adce40024080af27008bd48020343d5c0016080094d330a808042083192b000264805008004eb08004ff0072a5004208017e113dfd88072080055702faac81bc088b3401840800641003b4c802aa66860007e0803085002b7480380800f6b011714802208c1af900009080ec080c28f0003f880b80800ae5002b68800c872fd000660800aab0027b480b4,
  0xb00a0000605712c003c0801ecb05754c81bc08009e300180c81045088dc001c08011e749b18c801e0802ea303a278804e1121f400920800c610326a8802801cc080060aad048006e05af8c01fc080009d0275048002080461301a68080180802027001330805a4d034400b20801795004398815008003058f674882520801f49015d2c801208000df08004550202b1005c01daf80078081cf2b00044880480708f80022080e4230022d482b814172c00260803ae5000ec88084859ff0002406bd28001c0800b290223b0803603e46c002008023290db974801c08001b7023364801a0def680078020de800060806fcd00485c80120801279028688801c08020fb0088e0800c0800cb900b9b880420800167010efc805c03eddc00780801b6b000f8c806608000f1080016f0171d1000c0807115009f08819808062170022b882383223c8006c0a770002a8080033717e75083d601ef3c000e,
  0x1ff710009c22ed6801a402a3f0004a081f7d50000ac81300801d21002eec81880f82dc01ea0806a4b000348818608001c101557c80b40d5804009e16dd88004c080b4bf00279080b410f9f800060807a5f00030c80a8029bd400320800cf1011618801808001bb065e58800c028e4000061c7924001e080078d113e88801218c394000601aed80028082f179000498800e080281b00e444801e37b1a0002a08174ef000f6480180c5946f000004806408691070000fc8102080037300675080fc22f458034272b394001408fce5d00005c800408bcec005c080438b00bfe480060802c0900f6e0804808fc3d300001080160800061287a54808609468a300003881bc08049e7007960818c024a78000c08816ad00005080280802a01011760804a0c6f9400040801b590016ec80c20e4c80023846f9b000620803ee1001cf4802e2b4190002c080166f1fdcd8807c,
  0x811c3f0004f8800e2631a4002e08475ff00006082de0800d790a9ad4818c116f2c006008010790046b4802a0a1a58000c0800419020ba081081011d0005a12306400f408f050900006c804808000b50a863c805aa1d93000120800d3d010b9c803082e18c000c0800a9f00525c81d43626940030082920f000c3c8002081bb950007a880120800859005584802208005ab0298e0809e0800af107450481920e73400058080277f003b108072080062b0027548042055de8004a0221cc001013851c006e0807dfb00d4a8803c0242200066081619b00205c842a08001f700df80803cc8086800f208002ab036a4c802a17b430001612f2ac004208026690009608014080d69d006478804608007eb0085d4804ea0edb000ba08564950000fc805a0801ef7001bd880500801f51005188801008001b100b38880083461a8000408002bd08003290379510038087c315000020804203151c0046,
  0x80013303d2a8809608005d5004e5480a45110c400fa07a100006e0803e0f00160c804c0802e2d0095ac800614c88000122710ec0006082913700075080240928c8008c0791b001c030dad0002a100004f7aa69c801403be9c001c0809bc5000174806208003f101e0c8801c86c640003208000a3080050301bcd5000c080148d015964809408462a10000cc810e083d99f00030080a210dd6c01ec774a7403960800ce508c7a88014080031d0a03708018310be0006027f920000a10000131650e48068067fcc00360800949008ab0801886d4a0001e08197c00060806857001c2880420804ac500a3f4804201b0d00022080cd5100861c80c80c841c00ee2f0820008a0801dc5000c6c802608078d300e54080a686ad5c01460810159000848811a082fe5b00077c804618c9a8000808008410379d8801608000d3080016f35b1ad000c082e8770000cc80140838cc3000314800a,
  0x80550d022bc8809a080286702082c854e9f2cd8001e57cb0c000c37e0dc002e08003970223f8800c0806859000f30808403c28801b2082a75500059c81180800bb901716c817c029a8c002e08000bf076260800e0bf7f4000a1bbeb0003208193790017bc803608110d70003a0802a0801f75004a14801c080062f095c3480800800a310099ac800c023fcc0016080944b000570800608003cb008bec801201c560006e080b5fd00499c80fa0800191080064700aef1000c080003d08cc58809008002f90063188036d49d6c00540802ec103cbac805c100018d011654822608003df146ac081d62332e400f608bb4e300002881fe0803a5102c1dc825202fdb80024080b45b000dc0801614763c006608000350b203880260800251a00024808e08092cb00e46080060800089078d5c806c01c74c000e138920003a080aced00056480024597e800285874a800321a369c0010090e04f0000548096,
  0xa53f8000100800e09367aa080540801fff001458800c0801fe70038a08044080121f044bb88010133128002c08012fd033ca080660800edb00335c80a6080202707d2088012080078d01a94c8036170ad801dc085e25f0000408144509ba8011e01b09c002a0803e29010158800c8cd2d000060d359c001a08002ef3604f0805808000b5080010103b5e10006607254003c082f4fd0000fc80020815719001d38803c0800bfb002120809a412fd4011c08017e901b34481a4080d565004b2c83cc0656e40198080244d0267f4801603d15800327d0ce4000a33cc00004e08027b900d4ac80840800b930047048018080009508005090392ad00320804fdb0062c880460805b1900153c8024080000d30bcf4802c05345c001e1a09e000280800f6b02df90803c140ef80018080089f004188801abbc0f4001c08005570051b4802a09a42800c87afd9800400803d3300109880660800c31001a7c8032,
  0x339fe000700800095019500804409a438000602710c00040800a930021cc8054ae1b84001208002390f2aa8804824d728000c28f53000140b5418004202f9a4004677206800a41196f000280807d09013860803604ab4400022de510003c42b878008402941001b67672940546083e9ed00039880e80802113006ee880140e2ac0001c0802fed05b8d880262fb57c001008007d306942c801a040ad800e808030950004f8803e081930900052c801e08000e5080017b26e7e10046080b8550025a480180800511338994802a080065504cb30800e08027c1021844802e080ad530002588030039ee8003c97638000720c198c002008007cf007f548022081eff1000138800c0802a97004b008008080187d1f05708052129f6c0026080384103a000809c04730801fe08146e90008bc822c080003d1595648026081cc31000338802208019a3002acc8032,
  0x233f400b608004a9014c088018492f68003a080263f0025148060029fdc00680a50bc0034024e4c0006334c800008080fbe90017308010080273500201080380805b0f0006e0803c08029c30313a880d20ac27400a2080003b0800043074981000c0b14aa3000008803ca38eb0000a0347dc004e08005d1085bc0806002ad8002fa706b24021c01c3a4004833bb440008080003d0606bc80d208000f108001bb05f05101f60470c4003c080247d025a4c801a05a7e8002a24edd4002a08000ad07fab0803c0c51580048020938003c02c270000a08038c900143480a8081494b002de48006082cec3000120809c2a7ab8004208003470d8a2c80020801ea101f960801008059450015008056029bfc00ccdb02ec006408039cd035b14826c02f21c02c805984400b60802f1103a76081b648cf4c02160b25b2500000880280ba9a8002c,
  0x80014b080018506b6c10040081a701000540807e08011591c37ac802c0801b6500352c80120801271090f98800a08006230043d4800c08022b7000e1c80380800b6532ebdc800a32d408005c0800c4104e9e081f00803481055080811cb72638010e2189cc000607bce000ac0802f51093dc8804808003f10138d8800c080003b08001752348a100180801345000db080860800cbb007d6c84442a0cf4023a08004071b87e880180805d5b0002c88004308190003008397f90000f08032080032b0183bc805e081108100021080b0019ff0008a7f53bc000a0420d800360b5014000694e750002a08aa7a10000b4806208082c7000bf8802e082d0e900014480180800b471d5d4c809608c520300006080b41d5ed80084080042d1f8ab080081ccba0002459d278005e0800713002124820a08005150080e880140631a00058080094d0486f080380800557003b80818a52194c00aa0c4ef8027c08000e308366081c6,
  0x2f6e400101b6e94003c080109106c17480321cd72001860800883009d9482f20801a2f004ad0838c021088006002a9f8001e80a88c00040804f4900363c80020986f65000010801c1de84800500803dcf005518802a09cd64001808270a7000b9c804002e4ac00300a8bc4001e0825c81000078800208dd6c500001c800a351a80001208004a9027114813408469670000c480c0023e4c000a059e200008082b1f500007080421aa754001c5cccc40038c694ac01545b659c00420801c2d15058880320895640076080071f01054881460800649009cbc80d21178c801080aa7ec100000882c808000df08002d7062989007208021b3018654801aa694c00010273120001e292674003c457fa400a20803aeb00409882181b2788000a1449b4002034a7c40054ca5f6401902f87c400c608018eb0021f08008,
  0x801e0700f0dc80cc203d94009a0801aff01618882d62122d4000e08000c50178c0801608005cb025ddc802c1b43540006523550006c0800761005f18822201f66401b40801bef00f8ac802c01ce14006a080003d080015d058981012c0802029063a3880187857d8005008a138f000058804008010fd550bd88018080022d00baa88044b0cb6000120c24bfd00000480180805d6d0109e4803003120400540c9e0c0036096248006008015d702432880fa08034f10008dc839c0823bcd000444800c0732e40030080c6550025ec800c080006b26837480081e33dc00ca081c62d000f788026272fe401601adf24014008005817bbd1c8004080641500036c801e080a3f1000198800e0802d4d00273480600823d4f0006648024080097751511c80a20800b03045d00805a080d535000904803c026074004c406b84002408012d10bfe4480ea08121eb000a2081740806d0f0002588008080099b0024288006,
  0x8008db0085a8800608009eb9017a4809a029d480050080416b0025288024080017f08001850561e1003c08095050028e8805207b0fc000209db80001c08007d3997cf880180804613042708800e08e7fc00180802c09005dec805a41f3f800ba0389ec0042080594d0003e0803c0302f8007e33a50400d606b7000030080044900702080380801543003850800c1eb97800e4080010102989080820803235003c24805c080f20f0009ec81cc081ddbb0015cc806c11e3bc05109573b4009cc1023c0020080544902c6ec800608008270a498080a60800b15103d4c80240554c4008608004691d3e6080467447740008080011b0dff5480160a28b8001a02849c00400800679bda5cc80b408000830c48cc80320800463015238801e0805e390063a48012080340f006868800c0800ad90473e0802e080253100828c801408003fd0ee19c8030080015b01012c807e0800a97008cc08088026250006e,
  0x802f83000798802a01a664013e080002508002391ce49900d40800df35a2c00810008000dfbb6200803e080142f31adec80480801ec50180ac8054080069d003fc4800a02ad98005408003c702a330804e08000e3018f24801e08013d9032f28808a23dc24002a080079f003750814a08002ab0085d4811a08020110f271881400800c9d00594880061e536c048a0808c990090d880443132a0003c057da800a203f8a400460800f6b0530e8807a08267bb000164802e08030670033d880ba2dd7c40056a2a468003603ea5c003608369c1000290805e08074b70003b4802a08003132055c0806e0800bcf00a0cc800a0800c5b00e7f080500825ef10001f0803609014c002208000b5016c8080120801a35004434803c0800c1100bcac811c027104005a080de7d005bd8803c06e08000281f73d0008a09882eb00000c80e408001bb18f984808a084e7670000c081f8035cd0040e1e936c00ae08afa8f0000488008,
  0x800755010d6880184234d800280831180038080d38022208002a5016f1c80de08028030031b880780818a7b0013b881020800871024464828e0800679021d888234080a1350033b0806a08027950a0c1480320805e85001fa8800a950964001e40447800260b78bc009408001cd0bedac800c0802d4300534c802419ffd4002a0817b67000b4080660803bff04454480240800b2900152480200800281080038b007c2500220b1d38003208067e50004b4805805dce40030080204707a27480cc08b698f000024801e080da8d005520807e0c18cc018e4ea07800700800f0b09d96881040803623004f6083cc01cda80010c3c528002ad17e64000e08034c90023a8801e31417c0060081be870006048084080d96f0001e4803401be64002408000ef2976248054222a5c004a080067f0060e8802a2711cc005247769000de08065a10153fc800608025b1017d188032082162f0004c48016,
  0x803fcd0008ac80300800ef9001ca48020080842500823c8648068dac007008019cf003ad480020800c0701082080240803517000ab881ea080006508005ab07067500e009224f500001c800a232f50005a08011630d3c14800c191664001e0800883097968806e200000d2423b48010080b201006144804a08001a3c2c5d880121f22fc003a248c40000e08032750132ac80120802b99011000800c0855a3f000188800408099bf001da0807a080075131bf14800a03b358001e29bcec003e0811ddd0022a0806a080492b000e9480200c565c028008008234338fc815c034f5c04101d2dfc007c09128fb000024802003454c00780808c8f010a24801814140c00600b0c3c00542966ec0034080120d0ecf7c8044080014b0126a480160801537005988801808010f3132708806e081d4010001dc80640803139020d6c8032726760003a0a416b500000c803e8c0c9000a60859f1b00030c803608165e50000a88050,
  0x21d934000c0808837000aac806c5788b4035266ae0000fc2207e802fc080154902ed90801e0773a400060adc2c500000880dc0800089089e50810808001b1298e00802a1f94c4000e0801bc508ae50803a06d1f4001a08052c70235a8800608002a11a3a648022080028108002f9007159004a0800515011a4c802e0283080054080872b00030080301199a000680813d57003b90802e08cbbdb00003c822a0801ad70010a0835a8a0554000c080018d01108480e20645f000261a065c003c0803cdd02aeb482bc0800b1103c4bc803e034af80040080683f0002e8801e080007f0cf7bc800808134050014e48012082efcf000488807c08003770090308044080446f03c9b8803408003fd50e500802c1ac0a800060806dcd0003048022094f39f000018802abc073c0018175014007e1b1f98003608015c500dcbc8042306948001e084d24900003c808c0809ac300042480c62f858800ca,
  0x1dfeac006408066c5013efc804a0249b0004083fbb0005a0800a99863e5c80d8080006b080042d092a0d0126080139101ec60800c080011b01c09882960800e5909443c8060789a0400b80802bbd0454bc8066080094d2a702080e008001c12565e0807208097d9000184800a0800a85029f88800808082150106a880640801ef7001d1080c2086314500002c80e273f938004a080100f001c7c80d602bf08006625982400260825c4b00011080364b6d3400d008006df003d2c80020832d3d0005e0837c03715800681ac3f8004208019b50493ac8004080970f0003e48066080017b01c200801808002c5080041b005d9100123716ac0122083823d0000b88082084b2830000e4805c0963def00002c814e085aeb100027081be0801efd12fc4c801c0817b3900024c802679c57000dc09fb280008092a88000c081eaf70005f0804008004ff164d9080ec0d3838001608001190193bc8030371a54003208002cf012778802a,
  0x80118d0406b080d2080042708008ad00404500380801f4b04232c8006082e84100005080220800dfd00794480ea08015670464e8805008db413000058800a06950406502aebac00068183780022644a3c004208000495acd50805a8c0a3c005002420c003a080028702b4e8802a08000250641048012bd9ab00086099c23b00001c801e41cb5800240350800034080122900b5688020080632f00288880dc0800269008ee0800608005d54377e480fc053dcc001e0c7560002c080092b004298803a1c85dc000608002e701fb18805a314c1c000c08078590043448014092ffdd000014803c140104000a0800a6f0126d8811c0803871007ed08276080735b0003f481c0aa07fc00140801003094c948028095e44006605ca60009208000df12f19c813608024d700537080140a6fb8000c0748900010054b70008c090af6f000058809c08029d70031a080400813ddb001ce0825a,
  0x3f4da4007812f98c0022039e2800120801d75000ec4800e0812b7b00018880186d8b780024031820001e1c1b34013e3db9e802940847b8d00004080600da68000040807dbf001188807e0800d85002f4c8090080017b0193a4800808277cf000334800a0800fa3001068800e0bc9540088022efc004e039090003e08000950ac6848022bffc10008a08024b5000984802a132588008c078f10001c08000f10140e88030080078b0f8b3880e0be5008006a080992900189c811003289404ba0221d00186d345ec01040255dc000c080b43d0008e4801e0a0588001c08001eb018450802608017f3000a6480041f30a400fe0326800052c081cc003208009850213b88036084ae8b0000bc810c082343700018c801a08040610019408088063870000808001010606a080344aa2e80114080607300c03080200e84b00010,
  0x28dfc00580803833010fbc8014087e8c0040080812f000b64802010925c001070cd940020080ded1000224802a036e38003608001cd423b6c812416c59c00a80806cb3007c148074080013d05306c8010079be40014080019908005b301d3e5009a080028d20fd30808608008c30034248088080003517ad7482220854d003840b326800680802ee701487880240351100054082082100014880602850280012080122b00115c8006080127d00227880820803119001ecc804e08009fd09a7888002336244002401b79c000a0800665002328800c0800f316a03e080a808000530413708050690730003a0b69ac01866381300110025c10001208000bf196d84804208056d5007838803c083b6270000b080760fb6dc004e0800949041f2880a208008ef0034d48096096af8004e080063d00bbbc80a20812a0f000948808a0800329b43ad484740ab2ac000208016f90497a88006,
  0x2db24400420b56800036061cbc002c0b93403000004800c0801d530020e48016099c937000018801e0800bb9007254808a02ee78001e080019900a2e48050086609b0001cc802a04ce3800940800071028d708156080d62d0081548078080860f00096c83d4080b08700b8fc8328080c42d00030c810e08000ef01ad608002a5ffd400300800aab03b68c800c08009ad03abf4808e0950c19000018805a080010f3463ec80180a755c004296f6600032485ce4000608006c5010a90801e08018770209a48018060bfc00066ace58000c038560001c03f40800366324e4001a080357b0195c88274b4ace00006080189d0584dc805a0816d2700012080ce08026c30141f480221c0ec005760866c4d00014482426b5df00012044a4c0022080621d0075d88024029b2000d22a55ec01a0080f06b0014e480060805bb1004510800a08022910008ac804408002ef40c7548048,
  0x24b7b800d20811ccb001ab482aa083ab850002408042080380b002cc480541ba08c0008080167507f2f4802a080036d6e3e70805e2e73c4000e08021e900560880160800043337e24800e0802e2d0027708018080008908000ef0568a100ca02cfac000608000291b06c0807208004cf0eeadc8006080994100c5d0804e7490340036080065b006bb8803808038d50008c88034080007f01c4d080b60800565362df481180804b59037254801a01dfe0001e26f39c001e0800eb701b8688018082892700009880120833b590000648046080183b0045d8804408325030001c080fa1b8e14002a01aec8003608065e301560c82d808308b900007c84860801b4f001630801c0320b80006080011b0800445017ae5006808040a9008a64804608004d5002eb080420802b3f06c6cc800e10000353046f08034021e58002c0805c51000b5080c4097e78004a02eed400c6b97fe800109b18b80032080609d000e8c800c0213a40004,
  0x865ec000e0800c5f0028588018041b28002a08257410001f480460800083027a38800208131390003bc80a20495a000400371a0009808037ab01d330804e080213504a1a480baa1aee0002801b510001a0800a49002ef4805803497404e208014450081c880221fbdd4000835c80c002808004491f8dbc800e9a4618007e25c0c40022080069d00ba78800844aa78001c01bc60002c081b5e700009882ce02084400480536940128073e74001828ebfc0018022654000a080085d09d7b8802c01d3000016c0314400aa3fab8004480559b000a4080035506162880062115ec00040800c31002c7c80b055fd840016027cd80014025be000100800c61041340803808297050000b0802e02925c00080c2cf5f000004803408004e10d4c4c806213c8b8008208000a307b5c4801a84f88000e4,
  0x802ba50010048052cb6748007e0812b3f00023480de01a4000050254360003c080051504ddc880040800115032ee0802c198218007808000b303f578805e9fffb4006208002e71fa518817e08014e70569ac837208033fd014e0880620804c5700b5e4800c031174005a2caef80006055d0c000a543dc800260c7144001e080468d000400801e08002ddbf8f6c80542aeee40262081c73300049880624251bc00ea080099b9aa840805433101800340800101d7e0b080080b5660006408036610363d88002080004f094f0c8052097a70000c08008bd98e4b8809c028e60006c080aea7000978800c0249f0003008001af3af3508032166d74000a22267803c208023b100088480b80800f6b0120b480180802c35001b3c808c02729c0064080075700348c801808020b103023480440800c073fce24831003c984000608051070087f080e4891ac8002a,
  0x2ddf50002a080002f055e2480a801c04400427ee0e8004427a34000de1c9e9401201735b405f8090eac00140801d0900206c80164d8800000c200a48002c080025727d6f08066c80dd4000a080028d080041901059100362ad77c00140800527dcaaf48082094bf19000018800608012cd02afe4809e0800de507e1908028726480003618e904000608002ab0fa4b880b40706e000320806a3d00109c80722251880012bedaac00722080300024082407f000848801661d394006074b7dc002423a594001a081925f000fa0804608001e798100c8084112c44000c0801d3900174c808c95f294000a0802d07032238825401ca200390421900005a0811677000bbc806a08015d700d3988066080010f0a82dc802630c0e000820800a85002d8480f00805a85006da4802a01cbd80030081d4ad000d08801408da0cb00002080a2,
  0x388c805e4080092f022510803a044ab400544652dc001a9a78c00048021430003c08009fdc7fbc88052081541f000264807a20d9a0005e080067f52800c801e11935801a60800dcd59a484800c0800295006754805a080130d01b010801c0800ab5003048800c0801e010096c080480829ad700009080320801d7b002dec801003b2a400960800821020580802cbdc0080010080015b2ed268802c0e81500004080a0fd008f28803e0815af3000ba4804e07bcb0010808040b7000580801c12388800fc08033f102cf7080480800dc74b504085ccd838c800bab0d92c005a0817d29001600806a0dd6940062a58f380010022ff800441c51c00088054cf0001a03a06c007e09f880000a134bec00301180bc00180e1e94000c2cea7c0042080009d08000c1a143c1001e080160700d32c806e080085d0020f880040e53200018,
  0x4e3b100048080e84f0001e08026080115f011aac80787f3f9400840800b6f34f724804e08001f70a0d0080ca0a0a64002c08018fd02cce480400809b63002a24800c080241702be6c802c080652f00025c803c080055703e8f480d20803fbf00587880c4080019900d980815c082074100130880f001d4d80002c1136c0064080127300b70c8020069fac0006080835700f7f0800402b66803300805b19006408837a0800aa90700cc804209f2b00006080008308001b704009d002202f820010408000f1080010d086739001c080062f01caa080141da1180030b12038000c0be9c00052080067975a59c80142fc83c009608405ad00006880d008001850fa12880c8083200300005881240800fbb000f308018086a249000060800e087c64900002c8010070c5c006002a6b400140801aab004d84805a0b0f5a5000008806a08000df0bc55c80080809bcf0003a4807e4d1ff8007608526c003e0a31000094,
  0x8006d302b78c801c08f4b4006608136ab0022b080080800de7013220825c0d1e3804800a8d08003808375670001b8801e08007c943f6ac80520838afd0004088008080074b03f098800a08a87c002013dca40010519714003c0804c7301a034801e080be0900a86080980801ddb0c4c70801c1bad58001e0804b4300033c8072076158000c08042cb003cc0804a02287c00c411d5f401f4063b6c01de0f8b8000488b1df0000e0803bd700194c800cb2028c00488f9d5c00ba081dd130001d8810808219b5000128804e08025cf0011e4803c3a2d8400480e72b400f00800c11002eac80a615a848003e27397c00b2080031d007fc880420ce4e4002408910c0078080149f00fec4815e08098000762237dc003c204dbc00360822711000090802408000650bef38800c01a6d0001e05f85c0156076068027c,
  0x817c2f002484803c031e9c001411e27c003c0c81e9b000004804e080082348d220831e1a7c6400460800989a929788030074808002c080cff7002860800a093834003808181d500055c804605d6f0003e1309fc00462323c80068066e0800d0090eb800081e75f800f0b8d55802e2080518f0046ac800a0237f000560800f0b0032a480463b04d8008c0801d5d0d8c80803a0b83d400785592fc002408003012f4384801a0801b0506a16080640518b800a803082801320800443116c1c8338620fa4005841fb2c006ea5b6a800120c6cd3900000480a073d13c000608084f7000a08801804f728001a3b40c400403da57400420814bb1001fb080384631600034081e3590001c880e6349dd400340226440012080004906aaa08056080949700d30c80d2080076103271081c814f7400006,
  0x80012596feb0803005b6700004080b5ff0003a880ec0809fdf007690802a4db5ac001268ac980036190a0c00104b3b1c0086082e40029a5b852c01420800a8b152b38806e080c145008534806c08002ab06a27cc3660802dc709a6488078040d4800040252900042080011b00f0fc805a0800aed039318809c966d20005a0801d9f0025ec801208011270f6df88044082f1c10001408076058194000c08000292846dc80b668cfb000120800d6900116c8034082e9310000e4822e08002570f160881220800985005384800a080007108003d1095971004e026004000e8b4878000a081256500195c801e118f080044abe50000340851e9f0003a8807a12b8cc001e08113e3002ba880103bc658000c08051e30025b0814a080949f004c44803ea0d4a000b408001910c977880ba094c7a7000014807c080100f00a194802608004bd025a00833a041274000e080240b000d90808e,
  0x9104d700001880080812ce50007e8801656c07c001a0800d8700728881de2872a40240ddfa6c00600800c4100da34801208003f51fa778807a0800c8900215c80220802f51000ea0808c01ebc8003c6ea61000f00800c0b0093b0801c0800b9b08de88801e080503501896c80260802be708237080400800097055170801aba53740108080025709199481f8084f0070000c4801e2361400024243c280010080079f002b9880301d94d800ea75b364000208003d1003ee08036a8cd4c00640803e23011ff480c0080007f08001f30b886d01205fb07403f60800df3091bc080bc080a7c90011f8801608030d700060c80e4392934011a08031b1048720800660512400180801c4f00ddc48026454a4800120800f25010eac802a085631d0000a08058080282103aa10802a0752c4009008059db005e2c802608008e9004990805a082e00f00019c80a8080130d012d7c80361103c0008a0907f27000034804e,
  0x802239005f04803207cb88002205268c006602e6380014080629501be50804006dad0004843cb0000080803307002f90805e08234170000848014cdef94004608000670800259033a810002063be4000608005e705cb7080280800869067020805008012291c3b80800a020a6c001e7b0750004a0525ec0010100eb4003202a7880058081708d000be880a209197dd00003c820aae5a30017a080e6750001a4806c08794f900015c81e6130098000e080c65900178c80c0083e55100026c803ad959a801ecabccf0009002b0b00030080009d080013903969100f00803d4300f63080020c27c400600807f63001694804e0803d850121f080060806b410005e4804e10c4d80012080047f08c74480480801bd90045a4805a05ad4004f60d39bc00325a5bf000a6080025704260c800208002c511dbe080040801bf70c0b88801a08ac14000c0c590c0052,
  0x80047f11a99080620b9464002a08008cb07a4b880b4623d1000280814a47002ee08050082969b0002808004080022d05e8d880120800665d7367c801e15d1b800c849d2b801fc08006a319695080181bf360001408055270005a880d0088bcc10000488066080299b00429c800e085aab700007081cc06c168000633d824001409de44000a080084107a3d080500c437004cc0800a97015078800c570d8000264626f4005a06c28000300805aa10003208064080aba7002c888066081a28100036c80060802861006480807a08176f30002e4803a087c5610000a880840813e8b0002d080500801b6b001450800410004e1027978801a0800175ad38c480e8081b37f00045c8006497178002a0805d13000294801e04de680116080036d0045f480420801e2f0062a8801808c72800480801ecb0e25b886c0485528000a1c76ac00ba08000a7754b90800612771c008c027f7401c0,
  0x80007f429e4c80de01b8e8005a080514900156c801a0b6060000a0800e8f009624802004b4240058080004708000e93f5d3d004208028d9008b08801a65147c0028056f0400860807439000548807c08001910470708018268b60002608e0f1d00001480180c01aa3000004801823068c0046051a08006e080013d00d484805a08001250747c8852208019491e3d6c81aa0868a230000408112081402f0000e4802408025f90061d480840801ea100102c800808438e3000124809c08006d90419e4802e0800301009fd8804404016000522f781c003008009e301c11c80240802d6100116480120801f1b0007b080485110200006083262f0007bc8008274d24008408014e30022c4802a033ff80012da6e0c002a0800751012c7080164a0bec00c8289fb4005a0801da70022c0838804f7d000980800043080014b09a601001208050a101731480be1ae860007a080276d004dbc801203beb800ac,
  0x1758000014213a7800520807957005dfc802a08000d307a220803e206a1c000408039a100048c80147080d4003c073184003408000ef08002a107dfdd00361055e80018103338000c080568d0005a0805c03b558002a01d7740046080013d014598804e08096d1004b6c802a080801d001c688008080144d01b3888210084bf610001b8821698d56c01c0084a45300015c827e4342c000040c9d9800181aaf78006008004cd05cb388060058ae8003c0800665069e10818608005db011b5c80021ad40000284e6a5000087f40e0005208004430372cc8006084c8f50003308086af3a240006085821d0001a8800cb2cb40000c0801b4100419880760266c40080080909d0004fc81120801ff3058248812267a74c01aa380000288ba00c37217933c00a23a8d18001c0800347037e60803008006ad0036c0801a0347e400b404e9dc0010,
  0x80009d10cd10805608008410134ec800a4be190010e0800b1100179480260800b03001e88802408037a300112080160800be103f0fc8018080042501f49480ba08038c5000690801e0c2f4c00020906100042080aec500016c80460e850001aa0811ca70000e482f408c5e3300003c828e0cbf58001a1829b4005208156a9001050808a080006d03573c81024515d8000e08071fb011e64800a08001a35aeb98806e1ca09c002a0804e9b0027c880241b35f00028100013d1ee4c080080812907000c70804208002e701198c8012362558001e4f666c00060879939000040801e88cba400900800b1500454481020ae1a0003a080257300e03483fe080ecf3006950805419b57800b408020ed016e20801c5808a80012080924700099c80140808ac100314c800c269df40084064f04035a080307900a8f880240800445311a40800a0800cfb006aec803202a178005e0800493c96f248006,
  0x8001150e30d080aa08028d9014f148136085b9f10002d0805a080004705be3c800c6d64dc00c03d731c01bc082141900006c8072066bb8006e08107f9000434800a054eb8005a0971c4006e080127d2617d8815c0800eb90e50108378848a80003c080018502a5c880060800083027d9c80100889eb700003c80620c842801aa098c8c005e0804bb5000b58800608004091066ec804e0876f13000060802008055f300be608064028008002c5e4800002202a564003c085c43700009c80b0080277f064fe480400801d7d0390248024b0c2d4003c359fac008c081345d002fec810608003f501f6808110081164500016080305a550000220807fcd0001d480d20805b1f0003d882ea0802cb707f6348046080018507933883fc08070750003c0802a080683900261c800254f458005a063ff400180809f950023d4800a080175d02745080380846f67000100803c086706d0000b880640fb4c00018,
  0x8025f700085c804008107cb003654811608002a524c0f8811e081d8eb00150c83e402a6cc00320f2060003c0a0298001c02c250004202d90c0020887624001c02877c0050080b4c10018f4809aac3860009268ed8c00062af190009c118b68001e080060700b504803a0800af14e5c8882c608000f108001c919739d000408176450000cc802008231d70000bc804cb7b664004402a4940022ca35300032080162502a9d4803a080042d00886880c808003e5089dc881b00cbff80034080ddcb000120802c32bc1800f6080098f16be3c81080b93665000004806a02452800ba080253d0a2d148080081fae90004fc80340805a9d007134801408008a59d6a0c80ac0800c9d11e38c80800804159041f14801c057fb4007223f3400056c08dc4000406501c00080b74e4000a08023b1017e088030080489700acc880780dfa58002a080043f5c5b84805a,
  0x479a0002635b79c0046073f38004a08134470002a480e804a094005415132c000c074acc0014234074004808012b5047524801c08012291d8a948026023b280060036418006a0804b6d00378c80320806b3901f4f0801808018550bef40807803157000dc08008290111a881524ba78c00161a3148015e0800f5b021e0c80e2741378015e0217dc003608005090050e08054080023900c8088004031cb000d8050c400038083290007803e4a000580800101434070812008009f7230910826c01e7a800581f0ae8000e0804ac500470c8046080016f0234c0802608002339351ac806c07c6e40090d4098c00460800ed10014d080601dd570004a08046cf01109c800a080072705fda8803808007c303c24880d2b9c1bc01d80800ab5001cd48270080061102265c8006c451f8002008018b302d4b88006080244300089c800c,
  0x800ceb00632480180808c6f00390c80380fe3bc006c025f54002e08000b501962080b001b58000300801a3f0039e080cc084636d000188803c080dfc700065080243d07f80024082af5900008081120802fed01a79c8308075974022ea9153000428fffa400040802ce303377480a2034920006008007cd00726080d40ff5a800acbf8fe00128080ce2f006590803408000a3165c78801233192c003208000ad07a9e0801c03bdd80014083bf3b0004c080103c9a20000809331000605dcdd0002205ef4400620a82c8000c29fff000dc0803f3b04a59880380812e770005f880b4080a49b009b6080a0080033d6e7f60803c08005090da4d88042080154105e53c80420807a2d0014a0848c080bb4f0001f8839e083c2830000dc80180800cfb08bdd4802e08001070800161035e81002a0802b3d075054804412b09c00127779800024c62768001c0ecd000030,
  0x81231900073c807e35674005d6082fba900018481980802ae300311c800a0800dfd00e6d080240800a6100265880ec0211f0000a23679c0008080dd6900037c804e0800af300181080120802b6f018304805a113d280130080665b00067880240242d000180805f63005f40801e0801bbf06e3dc80060dfde8001e0800e4b002c0480780801a89000e1c80540800a130848048026080254f0011f8803026a2680010066d0800601b8e3802e445835001861773ac005402968400a64b2850007a06de1c00840802c0f0648ec809a0266a0004808141a3002df080260808f8300081480040860f4000602ec50002a0800c1100623480a206823800263f5ee40244080161902b32c806c08009ad0902ac80e003eaac003c080150b02017c8096432688004c0801ca5033d5083600800397009c308030082121100087080da03c2d4002208070c30081a88012,
  0x80004f08001cf0d2a21053a3f63e4001208002390094f8801e0595d400560800f0d3a68a080300800c0b183200803008089b3000320803408020ff008e3880800832e8002a0800445011c0c800610b86801121151f4002a0804253049fe080ba082826100092480080c6890b000004802a219ff8002219c28400c608003d10c1c0880080800137a1ee388054080015b0d970080306f2ae0007e081854d00034c80a6080039714fce881be1dbd5c01200800f4f0104e4827608408a100047082aa086a79f00003c808402b044001e5a5058003e08016e10026e4801c0809e87003b9480320914000028372b10000c080457703dae8800e08065c5000cdc8034080024108003b900bc35006c0a30a4002c107dbc00780811ef3000dc4803a080000d08003ad2f5f8100a41dd3f80010165cd80036080001308001cd61c135004a080a765004a98800a03210c003e1cbad800040800d2119728080920803aeb000f648090,
  0x7cc8c001802133c00660814f8100046880448d320000ee070c7400660801a6b0075d8802a04c14c00361b1788000c7d11800018081e977000ed080680809a5500d2808022080d489000414809e08085a501180082567f5edc0050081f7c0060088969900003480102a9b1c004e0d7748000c08414e90001e0802c080074501446880460d431c005a08028bb047e988024080035f08003fb00ec4100181baa1000180806c7d005ee080b4080177b00709884a6080430f00d4ec800a080004fca4aa8803808004a9008618812a08008a50240b483020800bc309e0f081b49ddad800240800943345360802c0528e80060080dd6f0002d8800631eafc000a080022307e2e8801e0667ec000c08027b904b66c80260823e210001b88036025714001008f37c00b408006070c16748012080016f1a3190803e080002f069014802a08210290001a0803010b080008a0806785000a9481c6,
  0x83f9af0000a8809603444c005a080134f0a05d8800c133c80005012f620000608002f501555480040987cc00d8080100f0075e4803608120770007b0800608001f308262c8036028f9800380801c190269f8801c96d1d000200800b89148750805a06bef4011208016bd0137888248080006b1ee6a880840800e27082d208094080004703e4d8803c0805f090006c080a2080442304428c839c06339c016e08002d749612880021f828c00600804a0f010cf4806601a068003a4cb1ec0050022684000408014b1019b6c80146ae9f4001008006490066b4800c0b54dc00660cfab000320340dc001201ca48001c080120d050250800208000710b5fcc803c0800b030268048078080094d01d164801208001b700b6c084d80800b3f05b7d083380800a570045e08030080175d09b140816808007091cf0708004082ec09000318801a080011b070364803c0786f4000c4148b40010,
  0xf7f44008c01c304004e5486f8004c25c1d0008c0800f6707a9d880308684f800ac08007f77696e0836c08002510800329017869003e0bb78690000048064af06bc0050080296f02da4c802a080011b024b90801e0800d2d01ed4c8042db2590012a03a74c00180808209000aec801a0800445004508808808060f5001c08827c0fa410000c0801a170d9338806c080020b0117608012095eb7300000c80a408001b10800355049fcd0058069a1400320819bb90000a0800c2c07c8000c082438900007080964c843c00240397c4000c0809073000bbc806459a7d4006c2c8bfc0066591df800380465b80006080386502863c807804ec4c001e080002908009f705e671003608e58230000748064080abc50004a481040c8f8403a80807a9f000cd481f251b06001d408000d308005c9036179003c08169df000dc08040082f5910002408014080026901e5988064080326b0009f080240802b6f0250f88048,
  0x80d631004344800e235eb8001e056ddc018c0805e5700cd3c81b0080183b00ca4c80240800581053ddc861e080285b0203c0806a466af40018080051ba6161c80380802ed300143c80760808ac100ace0803c080037718e5f8800e06d94c002e0aa61000140800a99486e38800407df40003205cdd4001c08044ad00945c80501204e400224220400018080204d009270801a08aa63900001c8072080240b074b88801603404400963add60005408147b3000b58803604b024010408004fd7b4ad483d608000b508003f503c7f9005a08034810069b48068bcf38c009002db5c00100800869001e6c8008080097719000c801e0be0d8002a2b961c0006191c98005e04b264003808001a300f44c807008041bf0009e48408080236300852c80900803b1b001bb4802c0cb3401000004800a0801b0500ccc0800252e9bc007222d3d8000a08001b12c4cfc803808017d50475c4804c,
  0x8003f1003ab0801a0808a4f004c04803427dd7c0206090765f00002881060919e4f0000248302b3e9b8001608000c701e93c802c0800eb908b68481ec0807aed00277481f872f78400240800c6d0013c4802a52fd300060a7ad300004083ab770000a88012081a1d100012c8014080197900b6e4801608007cd07f4d08030b97f30000211be4c007e0801ab1049f908028080139d0025208002080846501483480300253940028083652f000264801aa3d9f8006408028df002d90816808008270064208062025ad400101a3724000e0803f7d0069e0801c13c06803780807a11000e58838a446e7400500202840064025ac4002610df30007e0801d99055b148016080122b0098588008629548002417603000040800ae7004fc8800e0804771000be4802a07554800220800f6704113c805635e958001c0801855000c9080aa080a1ed00025c804c0408840048,
  0x59aad8004859f7c8004e08000c1024784800a0800eb911b638802c080062b0265008030080121f4a22a08010080103f3e838083ce08c66bb00001c801e89a998003a0784ec00860824551000338813c22f65000a208043c702076c80120800cb9053fe8800802d5380006080018d086b84807e08004b12f9b30800a3477cc0072096d3bf000018801a08006410061e4803a7f64100048080001d08000717eea0100bc0808563000358805aac50ec00963f6de80046113c34027c0cf72c01d60808477008c48800408017c9000b10802a0f5d0c039c080094900ae8480620803847040660802408082fd00293880060828c4b000a0c802408fc61f000014803a0802d71008e50805cc3d138003c08029110060e080120800e3505899c803c08ad38300005c8036085e6800b20b8d1c001408019330129948046080040f01af40803e060344000a0800853006990807e17f52c000e5197880034,
  0x8006f10f039c800e08011c512da7880e40c2b00002a01ef94009608002bd094580864008001bb0c63008002080460104cdd480400811baf000144807a025d78007c08000b301cb30802c0822219000e98802e08002b30ee02c8032960bf8000a080026b2b2b9480120801aff02bbc080067ee03400020800b65007210800c086a2b9000088802a33ad840058081f1d700024c805a01dfa0002008009f5508e2080180801fe100427080460801537000aec804208001eb00c2a0814608003a10480bc800a922d40000e094aec003608000b5015268800c08003f506bda0c02a0804a030006bc841208049e102704881f218cec4000208000710388c08076099d8bb00000c8006110b08000c580a70005408012af005598800808003dfac4a8880100803379013e78800c39d140001e0806f83001734803e04334800e802626801d408005276375f08002385924008808003f116f56c8020080677900047c8012,
  0x3d822000ae27df3c011a078a10005495db380010080b0b100307880745d142003900888beb00010080060524bc003408000970284c4801e0811be700177080a2a01154002a0267a80032579d3c00400801d4101cbcc80724dab1000ba294c54003606e130002a07b18c00320812a2d00131882e030c078000c038e80001e2c7294008008027b30157848022100001d207f00805408006ad011fb8802a080058f0139d480980803fe9004c6c80a079cd1c00260942cbb000028805a01dbb4001e046d98023836847800ae0824be700008480422aee08002a065964002c17db8c0006082d0f70001908012080465d00086c80b807817400c00802443000714800e01d860001008000fb080013d3996010054ba75a800180804541036ca8817406b7c0002642d5a4000a083222d000060803e087336300004c8040,
  0x7c2380004081cdc300009080e4080058106e3e8803e0b053400460ad76000208c4220004e08f384000aa0e930004e64800c002605f0f800a608047b100036c801496c6a400b201c230008a408ef40086080055d00b6b08388080020962e8c083240804091000df88060161f28007216791c00f605cfb8000c0800b510031b080320804e8503505c801c0803aeb00dfec801a08013af014180800608004fd02e784804803d774008a7085f0001e08001b75830cc80540c1b885000004801e08003b9011b10801808002930ae980802456b2e8009c0801c27061300807c080033b442368803808000c70f3e08801e0800e3b00a924805e0801021031fe0802c0805b0f0090e8801e96ca34002823c9ac000c0809b9300f834802c359d44006a020b98023408006c505e11080ce087de99000104801c5d61a4002008034c9009a4c8048021f640006,
  0xef2a400200801b730011cc800aa6ae2000020800dff011b9c80640802fdb07c1ac802604fa18000648c55c00d80824c5300031c803a0804429006be880609a8f780020080edfb0007a8800c080768b001000801601b99c00147efa64017808009e3022d1c81bc080101f07797c838007a59403780800191073bec800402e014001208013930f44e880260855c1900022480700ec2d4000208155e30009f88006025084002a081cb8000a08003fd434e148078080006704815c8002080d27f000110801008002e709f3f0801808006a314fac0801aaae87c000c0800e7500170c8094080018508001c90320ad00a456b90c00b4081f73300073c80060800ddb0b4790802a06816400d00dc20c00a40806ae10220e4810c080003b066d8c83f20ab33801ec087fcc300010080c008007eb47c380805e080319100663c803c077214002a3f4788003010216800144625f0003c,
  0x4e5e8000c08005cb0045308008080469d00b68080d2080457f04b3d4803408001cf018c248024175e0c0056080ee63000880800408b1eed000048800c2ab8e0000e0800ec30010b48018512f54002a080391d00dac08460080002b0906008276080011900cd14804a080135d107a8080060418340054043b64007e080cabb0016308034082a113000468803218e9fc001e0800e1700c718800c057950001e0254fc001edcbdb8001e4b1bec000a2fa4f80018024ac800020800277160f94800408004190104f480260c24e0001e08015c500352c800a4104f0003204d474003c0355c4002a08008bf5b0fa0800612028c003408124bd00240c80200809ebd0026b4801207e998004e5a1bbc00040800f9501b8948026080363104b5f88034080631d01e570866c09533e300001880f00804a3902ede8802c0801bef003460802440fec8004601b804000c,
  0x24ad400fe01ba180010082ba8000e08006c53b8e74801e0800d8b007720802427f1a800241edbd0002e03b754004a08003e50054e081082c6ad000289a09800002c1dedc0082080a44d001428800c0800259026e20805a081157f0030cc80a21da19801da028d940246080378d001e788174ca44c0003c080128f03a00880020800551bbc5a4803c08001071bfacc801c0807e290007d480146864dc010c0801acf001c5c8252080a76b001ad080ae08014b118f1d480320a6a799000010803c020a98002808011d1006648800ea128ec00120802e3f012f9880120354ac00c0080074b014bcc801e08043c7006658806408000e908002ab0e22c100680800f6b09577080a8025ba0010208049e700a564819cc2f46c011056c404001e46587801cc0831ce7000090801208085b70001d480440816333001054807008006470ba564804808000b301995c810e05c95801c8,
  0x7899f0000c09712530000188012020394001e2b936800d201edbc00080802c2300274c8076080283d0022988056086058d0001e480060801e130424a08208080008b3772b0802a08006411332548066080041b005610800e08da54900007c80420800527016ff080041f1ec800140e28a0007e08001bb0121fc80b801d034018c663444001a080042700b01880b808017d50024a883506dfe080208080022308008dd00682900320305b4000a08069e500b5b0803c08024cb06289880420815cf1000414802a080004f08000532b5c010032943ff4001808011a70010c48018080393d00def4804608009eb0058b080480c13e0002c0803023020a68803008037f100897880c40ba060002c060f28006c0800b9b02657081ec08094a500fd7880d8080079d0768e880340804445025bc080207a63800042080792b0142c480a6060150002c632168000a08007bb02c88c802c07f87c009475e0f40378,
  0x40a00011802739001ec08003fb003fa8802608030cb00061c802a0836480090080489b01b1588034080003b0800053103fb1005a01f28400024c84580030080017f080021d01673900122d79c40006082a4f1000278801c08001190800509011c71022e08027c10066e480f004e17400080800d8d05bf6c804817cadc0012090b3004807929d000220800e87000ffc80ba08001df1caa48800c379f80002a064644001a0807ef700fe38801288d2b40042080076d00407080b4258dd800040800aa9001e60803e41db24003008327c0066790a680084080037307de30808e08004a901f8fc800e080008b050288800a93353400e6082bd1b0005a8802e08176710006b4807872cd2c001a080023b080027701db790016080081502898c80300b43fc001222a748055a069b0c03160800cc727f378801ab4622c00720805c3300445080180823729000f40800a2d1a34001e,
  0x1c4760002a09b628f00000c804808064c1000d8c801a036c68001608064150075b480020800d0f0048e880580807577009af880bc08001df11df50803608006110089ec803c0ce052300000480dc0c99cc00ba058b600116074e0c00b80297540006495978002c080293f001de0844aaa800c001e0802735042c70801616bbf4005606cba80042080132d00408480100800e1d3677ac80504af254003a0804e8500060082524adfb4017a080be930073c88030080519700211880066e5434002c24f034004c08021f500ed54800e145450002a08007ed0f38cc8004080050b0737048038a3972400461a2278011a09738c02d608018c7000c788132083dac30001148044086e45f00003480c6258dc0004e4b1b7c0024080069d029804803009ded4009608080c900f0d0801e0800c0b089ca48006080072709e1b8802e105204005a080590300046880bc,
  0x1a96180004a5c6300006076c8c006c080118332088c80480808c8f00189c812259a7b802140b96d000aa080ceb70048048016080031d23aed0803204d67400885fe0ec005c04262c00300800c2500d214800408044a100039c80540801b410f501c808408007bb01ab44805408051b903615c80080804eaf01547c81380808ff900e7bc80402d7dac00b608010c9001f18801c08007db00378082909039200042b9bd7400220a8ac80054080096bb67210809c08028510a0a888014081a05f0012108040080013d0529b0800208008a500349480181688e40012080b3030007d8802408f2c05000010804c080373f00aab883920808c2700022c802424f1c40030080ae9d001f3c82805967fc003c08002c52c03f48012150270000e082a72b00025c803008025f90009ac8016d65e58001e08001852441c48080080051b00d3dc801203ebe80072c9c9740006b4138801cc,
  0x808ca700106880180800ed14b97f880260841ccf00022c80242efc4c0090045d9c01c01d39f401d0080189d0a4a8c8012099640002494ec2800a00e8188011c080399101538080760dc08c00120853017000090805099da50004008024dd000bd0818808001df08004550112c1034e0801f97002b848040026bd400a4a21e5c0088080f35b005634801a026728000c4d8b80001c02f508002a18000c008cb027bc00640800107010e54801e080003d30b148800850f9d80082080401b0086c48110080007f020b6482d008024fb00401c80100961fdd00000c80320800685056f8081002f5c80006008000a70800107036241002c080a1a50005d880540953c00082080cdd30002c480b008001cf0157c481e60801ca500b450817e1094f4004208195ef0007508024080013d080029300c409005008004eb0332c8807c0cd650000608017f500870c801808420fb0000fc802008038c5039e54801e,
  0x8008e1a8a94480480801253002ab4807e52abe0000602c9dc00060800d8522210880126819fc030c2357dc0018084e1df0001ec80501f69640016080775f0009f081a40bc65800245f9c4000b4080005308000b303fa9900021589bc0084082e0930000748004080085fd35ad48048080538301bc2480620800737006e90801806ba4000f6251fbc002808e95fd00002480841f7a0c0026080a2bb00941080ac08027e3005b68803208018c10b1db4801e37cf580018022748019809e9efb000008802aae83cc0024080a0bd003304800c081019f000dcc806c080c24b00017c81660802c3900738081ec73a98802700800b3f00bf5880500801777001738807c02cbb00078a38b40002032a500000c0802ea3016ca8806006f11800040800623491b20800208033b9000e0c807e0262a00036080138b007a14801e0c6b08005a02b0e4000ab458b00024,
  0x8070c700140884564fb9f4002435cbf4006c5ee8ec000471a7d400264c457800040808861003090803c080040f09ebf8800e08000b372526c83406f3d4400720800bdd001818801e080000d08003b937f59d0026080283f004e10802a080413500a91c801808082b1007dbc80840800e27001c84801c08026c9000ffc800679d7c000780800ef9002e50802c03c8d8000a0808fe1009c6c80421defe0003008003cb0190808012080156b008a8480320800f6b001478809a08048f70028d48024b629d400fe0800581027b8081f0080007108000c1020b2100143491080016080250700399c8002317c7800120800c9104643c8088067ca4003e080896301416883720818445001ccc803c05d3ac002e081d1bb0002a080f0baba0000600e55c0001a080008b332084819808060370009bc80042042dc00021e1d90006a16c5240026648190004208016d3001bdc80183a81dc00e8,
  0x2b70a0001e080009d04a40c803e0800e750b3a58800a0801c81002afc802a080000b1f8000801206c06c009249cf8802220800ab518242c800408007b58ae004803608d60000080800b23b25890804e080051100847480040805d65021dec8048080f21d0014c4804e10a46000602b4fa00086b872f4006ad1e0800048942ff00080403430002208030fd017cc481fa0800139012b488046020a9c00360891bfb0000c080060800751620d6c800e080079dbf58f8806c18f740004808001b70098b0805803b88000c20c612810000048184c0ebec0008891fd4004008000df32196c80421000013080005947d06100780801343012570811a070554004289e968002c080574d002a2080420830a5d0000c4804c08004691f053c804217304000363a9d7c00141cd084004208068b1011738807c134310007e0804193003cb4800e556228005a0afc840096,
  0x804b430026dc823a1402b001dc080002b080016f1562390012080003d080033b05eaa50006080062b0830c8803c7562900036083df510000748022080079f030600801a43f13c0024080022d656c0c803a0206d00080080be9f00299081720660e400200807aa100b7ec8010105024000e0c3f1001480800f17006ae082c608bf71900008c803402ce8c003c6097d4020424bd9c024008012b502e1f4801a01cd18004e0803983000ac4800ad8ecb8005669cfa40072048838002a10609400ee08016d90197e8800c08003f103ca50800208667cf000044804c667f44000e0809a570014d880060344b400f40804c2d0066cc805a080017b08001a5036bd10212080205106f9c483040d89840012080026b8075408012c5c57400260d2670002401d068001e05a1b4001887e44c02400cc5fc02b203db98000a0800c9509c204802c397cfc0016,
  0x81ab2d0000b080281d65e000607426e00072080013903d6148018036b7c002408001253a586480c0080b867001f2c81ee1d9678001803b75800183984280048464528002e08166690000b4800c08016d329622c8096080161b005418806c0800607003840802a056454003e2df970010008009e303db30800c1f459800480c1ed8013220e89c00120f6fc0004808169e70000f08008021da0001ed6f6c400180c7a32b000004804e05aa2801c00803c43003078803e0804223002a4480e40818761001bdc819e08000895501c8806a08003c7006f0c807208001eb031c208300080004f05da20806251ff3400420800eb70194088006322ef40036080259f0263608088080041907aa30800c08000e51e226880380800257006cc88036044dd4006a086601d0000d8800c082a9010000f08072125004002408012d1012da48102501780003208030370012bc804c,
  0x6f8fa8004e0804d8102f8e4801c080d5c100378c8030081dd4002408001c909573c80302974a401a008045f500104c807032b644003e0807217002c508030080055108be7081e40312780132896ebc02fcd61c0c00060800053a742c08022019f2c004a08004633cf17880d2080580300040c805202ac6000c60800233012edc807aa488a0002203a4f400cc0802f7500aefc80480eb17c004a0c7ae0001e0806a8d00022480ae083058100023880720800581007c54812480034c010208022a301405882d8082d3310000c882aa3a584c001e08083650005e88030080e83d004c68803014eb18001a08014cb244eac801e080d96f0053f8801208001010119b4803a080049d100b3080801ed5b000660801c730191cc801e5dfc2800360b0c24007ed8f0e0006610001fd1689a481c202ac7000a80802851009c4080280801445002df08030080044904c5308050,
  0x76715800181cdfa8001622e5340026080247f000e50804c519a98008a080007108000a307f6a5005608001013d827880be044184003e08009430132e080040fd7e8006c6a1340000c080005904f098807e08761870001a480180a49c40062019eb8002e9d28640192803568001e08000610608c4802041372c001c080013900d1c4801808053630254c480e024b16400ac203eec00ea08dd9290000188032086f25f00005c81020808e7f0063808372090460f00002c802e08027b30030c0809808c77000c0031210001011e3b0003c01d628003208342df0001cc801c080022d1bf6cc80060801613008a308008081692b000740800a673f8c00440800cb500c5e4801808001390bb4fc817a080033b053c808172080b729000dec8044081e763000d348030080183501726c800a3109e0005c079e28002208014591074b4803687a008000c08001f71dbe60802c,
  0x8246cd0002bc815c3ae9c4019eac57b800a008d4399000018803c09f6c000620815e590005b48226aa05500018080001f080002b078a810096aae6ec001a702ce0003a080048b0060e4801e16f4100014023a58002225c5e4006208007370a99c0805a080028708005db00b39d007c0809bbd00219c80380800d2b00760c802824de840062081d86d001ab08042080493d03868c8006538b80004e080d643007a3c80d608002a1790e18801a17bc84011e8e4a4800360800cbb604fd480de080161917a2a081921a4a7400060800fb5035c7080540800b99016188806e080058f0040348010b21e14005c080385f017cb4803c0826540022084361f0004088012080a53b00b514801408b149900002c803c080015d0b164482c420b5340036080790100056081200802a8b00076081146227c8045c080059906b380801c05d018002a080089b05340c8038080002b08004810cc9d50028234f9c000e,
  0x36ce5c002e080006d0279f080563919b4003c08033070058248028083a5490001bc80ec08017d5000f8c805e080135d008178810a08004cf11dd0c8064080001f08bf7480180aea8c00860805aef004b7080060802db5000f94805a1d61b0001c080073703ac98804e0681b4004a0800529004a9880e409f500040608002510097748006646788001e7bd38c001403abd4001e08019ab05b268806403198003ec080819d00260880780813bbf000598800a08092570086f48042080132d0029a0802a987984002c2b55cc00583df764001402b7ec0058080007108000b3078b05005a080050b04b708808c0801733007760805208005b300ab6c804e1e4920008608001b12fe11480ae0b6b1802d6080158f074efc800a097d46f0000188030080020b2266c8807414c5700036080558502252c80580801bbf001644800c0801c33001bfc804e08007bb7b2460802a028b9c0080080518f00367480f0,
  0x142a5c010e0801edd01cac880cc0800a21038690818a080756b0031d480120803ae100061880180801fb500e1d880183ef20800f20ee82c005e0731e800741a5a9001980800fa711c8608046080228700222c801e0820cbd000198806802a7180078080b963002ae881ba05424c00740802b97034364804e65dc2000403119a000420803dc1006a8c8240115af400560d43f0000a0a55dc007a06fea800600813fff000148800a7a18c4007432b4d4003c0801d4101adbc802e080010105a438800c08005d500a380814a44d984005a083dead00004885a008e5d800140831a2f0001708006080028d1e93048066080025f00d5e8801e077d4400ae5e97e0001008001c9080044900dd4100020806bdb01a0d4800609ccb000240802629007888803008004b10ff56880240801307005240800a080152535b674807808411df0000cc80020803703007378803603f7cc0030,
  0x7a75fc0046080189b001ff8801808023a700409880ec08012b5004eb08030563db0006c080a72d00813880042727f00012080139f012d8c801225b138004e0611c400020800727010568801208740870000d4804c080337f086304809e080007f080008901fb1100d0083365b0000f080680800f4d0a2140801c308178001e080009d1650cc802608000d301ae00800a080006daa35d4804e181290000666689404b6025878031e39d74c0002080198103e878801e0c7204003a532878000e5381ec0006080020b0308c0800459860800028df724009a08025270a81808018080019100b67081b808008e10788e08034081509b0003a88032080082300d39c8006117308001208003fdc5cc1480187f41dc006008b75c004c292a4c00180800bdd05ae1c802a388b78001e0809b2f00344481fe080510b02e4a0820c1e8968001c1ac370005002c2100066,
  0x802fb30047c0811823ff1000060800b1b002fac8074c6d97c001208316f10005088042049064001e0812d6f0001d88004080543b00105080082117e000400343e000b4084b72d0000d88096080159b000aa4817c0d2bec012c2f5c940078084767d00047c801e308650006a6a07ac005ca85aec000a2a96f00038080387101ca80803408027b901aa18800e089f211000044851c08e2f2d0000348136269568004e080009513446c803c08898f700003c804427c48400040807beb0028d4800608400f300022880865766a400300ac60c00a236bc98001608650ff00014480121009f8002003e3980040080099b7c8d38802abef5b40062028d30003c34ab780010080043f04849880b40800a9f019a7080c2640dcc007008000ad02ddd4800215d928037202846c026a6962f0004c08006df256c3880020803607024be48018,
  0x84300002008008f55749c08066080069d053efc80beb6f448003608ad8cf00002480480f6edc009058194c002406da4c0018085f25b00008480ba08331000780800d2b01428080b6120574008e080160702485880380293d8011245aa9401340b0b3c00340802ce9022d648056080166d0ab0688040080bc5d0016c881080668e8034440fdb0005408004a3277bc880101d00580012079a34003e0860ff700005880306204e8003a066c9c01220802ae3008cf0801c08189c1000648802a08001750e559c802c080028308004b100ebe5008a08004691937d88052415434006802a67c02f80800265245ae4806601add8002a96fccc005004941400160ddcb8006205ad6c0034023f34002608002f90287b0801c08001bb136cf88020082426f000b98800627151c007e080d1bd000830809a4b521401260201f002a8,
  0x8001fd0333548132023cd0006808000d30d09c0822c08021b50e7888804812679800020d798c00962fa4d80018a9d4f8020a080010701f8c480720800827001d008010080035b01cf20800808023e3017dd081c808037d5004e40808a0826fb30000bc8064080135d00252c8024080040706351c800e08058c7004d00800a095f7c100000c8030423984000c08075eb0006e4806219e650001c080007104117880e604300401000800b890ab06c803008015b51053b48044024acc00520816471000c60807808058f101b9f080320372c40066131200017808018d90dfc50819402724803b4157b80008401fcb8000408002cf015b70803e040bdc001e0801dd70026488004065d90004e085993b0000848056080062f156a188022277ecc0012,
]

theorem S0 : RSFrame.seg 52999779000000 52999779997630 0x410400000110500114000114100000414410014410104104000000110004010004104000504014410004514414404504014514104110510454550545104545050104505114415114551055500510144515504411055104545401104011144410514515114054505044414504504550545114414554154405015454104115554504555554554115515515544515545114515554545554515555554551155540555544555555115155154555555545555054555555505555115545515555555554511545115115545555554511555514555155545455540555155155445545555155555555555455555555555545545555155555555555555155555554555545555555055155555555545545555555555555544555545155555555555555545555554555555555555545555545555555555555555515155555555555555545555555554555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999778991808 0x0 D0 7539 = true := by decide +kernel

theorem F : RSFrame.finOK 52999779000000 52999780000000 52999779997630 0x410400000110500114000114100000414410014410104104000000110004010004104000504014410004514414404504014514104110510454550545104545050104505114415114551055500510144515504411055104545401104011144410514515114054505044414504504550545114414554154405015454104115554504555554554115515515544515545114515554545554515555554551155540555544555555115155154555555545555054555555505555115545515555555554511545115115545555554511555514555155545455540555155155445545555155555555555455555555555545545555155555555555555155555554555545555555055155555555545545555555555555544555545155555555555555545555554555555555555545555545555555555555555515155555555555555545555555554555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999779 * 1000000 ≤ n → n < 52999780 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999779000000 52999778991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999779 <= b) (hhi : b < 52999780) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999779 52999780 RSData.cov b hb hlo hhi
