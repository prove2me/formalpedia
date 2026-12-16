-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999706
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:57.190976+00:00
-- url     : https://prove2.me/submissions/75a68fe7-d64d-4eb9-9c53-4c42fd389bff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999706. Every even n in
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
  0x131ef4000c080f34100029c82982ad50c0084080c0f1001464804a082ecdb0003088028080410b000df88042080636d0004ec807205bc50000e358b2c002aceac2000363f827c001201f370003a64977c001806ca440024cedd440030080abdd0079d4800c080043f00e40c80200c4986f000004802a57c878004e0807ba100b3fc8046a8b07001b8080139d020540820e0802f0b00fc3c80f2187f4001ec3a83b8001e080970f0005e4800c080067f010d5481a40800c5b005c7481bc090345100001c800408252770000cc8032080438d009c38801e4eefcc003a12aae80008080001722290880240a34e0005e0800f29006174801a0801837000e50800408001bbb370a8800c0810f07000690803c3d8ee8000252357c0052b71b300026421b4400ca08189ef000db08024212208004803efe80012080371b03447c808c08008ef0032149622,
  0x8024b5022bcc80120801b7303ace0806c0362b8001268396400b441736c000608001c90357908050063df00042080dda100026c80ac0404dc001a083522b000440805a0ffb3c004c06f2940072c10770005008001f307e4d080ac5cff5801a60803dcf002dbc800c167314023e0bf11801b20eff84004859d82c00420ace40000a081235b0003848090080b24900153c810409805c0054052484000409a32c007a02b82001e408005f300e14880b601a20c0078080109d4c03c4802808270310000b4805408017b904eec4800608008c327dd28800208100b50005ec8060080222500732482c86043d40044080db170003a48052080069d017ef8805c0820cc300040080100bbe600054c72318007a080ebd500149c825e083248002225e2dc007e0803307009fd8808041cdb80004046a40001ed8aaac008c,
  0xcbcf0016003c45003a8026820000c08001c9205d28803e08011c502ce64800a025ed8004e2c6f6400023ef6780024080091d6ce2f0805a0e3f5c000615b650002408006410399b880720988f6300001c80600800b9300a7448048021f7c000c0805fe300250480824d45e8001807f5180020083a7810000c88270588988013cba18f0002608016a9001b74802aa78a50002a0b8744006008036e9000d248024085aa4007e08bc7a100002880f408013d915d05080121cbef4009e0802fdd0072b0800a0260340018197844001e080016103fbd0800608000bf08004190161350008c93104004c080b9ef0011dc808605017003b8080006108001752bc8c1000c0803d21027f4880020800655548d348006025be80004080011b05c8b0812894b4c00066635da400e40816f5100053c81a40800e271d110480760338b800920800dc71f28fc8028,
  0x81673f000bd4806c0541b403c00d087c00ca0803ba5002040820004cac000420cc0ec001c082f1550001d48014021104006408017f306e28c80680801a6b01198c80240f47fc005239d398006c0f5880007e9718bc017a141ed0015c2ae388001208020fb000a2c800608074a7000fd88014bc42800022080460901482c80680a55d40034085ff350001148324080062f00474c8014028bac00060801c2b00ecd8803c0815d570007708042080bd5f00116c801c20a2ac00500711a401180800463051b6482d608000711f4628802c0802c17000880800c08058d3023258808a08007570261d480360817c170003b880480838fbf000068801804ede8006608cce23000014803c8eb0ac00220238e0001e01b21c001a088168f00005080120800f4d00c89c8016080150b0aafa0811a0807655003b1c805620c900000408003b311fef8800c080286702a1e08038,
  0x8006532ae3b8801e125154005604eaa0003408004931f9848802608008f928dd74804808000e5080010102f5e500541287f4006a08001eb08005d1016da100360800e87007d9480360981a8000c0802429000690802608fc2400c031f894003cbc677c001e09d030004008208850001b08032304664004c0807f6300ce04800c08012b50012cc8014080e48f0028ac804e080055d262f2880a008002938cb518811a0801af300183c80120802da1004b00802008073610004c0801214f08c0046cb679004140807bfd014d78801a2d422c008a2c21200124080094318b4d880fe0816da10001348018081542b001834801869d784007e06910000e805d1b000a40632d800a00806a8d00037880365f9bd4001808003d102c2d4802a9a11a800080800bcb004eb8804208106c9000d3c800a158850001e1c72ec00020820a3b00023080d0080020b05c5b080240802e0701b438809e,
  0x804e1703aac88100080092b186fd8801a080007108000a70f5b7d0030bbc3c4002a08001b70cd0a0809008023dd06e180800a0802a4f000e7c80060805d4700852080780800a8b0084308032d3203400220801475005e9887b207e35c007208008bf08b28080100847be70000608030080008b01b000801a10000833f20bc80222004480048080adcb0031688006690384000e0808a5b00a450803c01a588000a0802b3300cbdc800e2c6f4800220425dc004808006071039ec80c608000d3024c1880840818a490000c08054080565d01e378803203dc54007c214f2c006e0806ebd006e60803c0206d801c805e598022c0803d7b008580808c01adf800046484e0001808001df00cab0801e080534100195c804808001fd7d3cc48014061e8c000a060468004207dc1c005a080062b00f0f08014087ae3f000028803c035750000c08002ef006ae880580828603000528823c08032b70551f08604,
  0x80760f008b14801e02a2580006080222500354c804e0ffc000032834afc00160807b1d002d30810408000711048b8805e0922c630000248048081159d0012fc809008315d90009fc80242969040012080531d0003f0805a508a940066064230001408002abc08398800a08005e700830480300807b3700512480140802e930074e480f608006fd069ca0811e180000b3bcb44805c65dd9c000c082418d00041c802e080f7bb000168805008028750807c880b40fbf9000fa0801fbb0a431c80120801fff00238881a4a4c2b000180ac7a00030d6dd0000020e2b5c00342bfc5c0026081b9802c208005770800773004d7d00b60d99180040080071f01cc988092080d289003214802866e964002608096e5004e2880162f91e400840803cdf00294c808008005990266248022080044f00d1a08062047dd4002808000f1049e0c802a0801915090738801e09afe2100000c80b00839d6d0002bc808a,
  0x197398003a83a1bc00320c08000052080045545c924800608000fb00e910803e08001391011348016080f7910037f88008ad1bc800ac0800a9f004a4080ba080a8b50034ec81b25fec58004c7a76300002086040100008c800a5e846800aa080004f0881448030080241700096480160e107800de0bef5c00ba8c9d4800020450ec001e0800e2103d928804608006791f4d84805007b37c005a4fcec800a204591c030008008e1013bdc8084183644003a08002810075a88018083f2090003188042080006d080025104c89d007208014b1289ef0806e0804ac5018afc80280ce79c001808001fd0162e480cc0800259023214805608298b70000d0801e0803c43000cc484b00801b9d01adbc8004080107300a74c801e08012b3005df08078023c400006da2fd4004a08000c1015fa0800a08000950347dc80080800edb419f74803a493a88002a0801c090faf14800e081330f000248809a,
  0x21013400040811a2500266485e80821b9f0008dc801e100004954c1b0801235b7c400320fc6c8000c176e3000100801ec504ffb0806e1a2bec00e808000c108000f122200d0012022ce0000e171a34005a084af030001308010080148d02715080080809fdf000920800c05b5b800780869263000028801e0d6de400585dc36c00060801b8305fee0800e027db40018be1e7c0024258ddc003408b1dc900003c817c0800d8b206d2c803608089cf002500801e080217d00a8a4801008000c704617c8012079c80008c08025970150c882c20801c8d003114803c08001d311006480a41140d40028080c71b00063c800e0806065000a48801c080109d01d8808066080227f07bd748002080045500df108022080d01f00090c80ec0c6a94002e08010bb00e8f8806209049f500001c81aa1dc960014e080219503c05480aa0800d8700197081c80a9b20004c43ec48007813c0680020,
  0x8001a502333c80160800035080006b17afc100961b7b3c00e4081c26d0000fc8074080170906a42c802879b024001a061120002205403c000e084dc7500008080c00803653008200801c02833800ea49b0fc0008080377f009ed4800a0800481de1110800c022fc8004208064c70019a480a208000a705c2b0806208049b5010b1482981821240588080006708002870ceab500b4370ee400202efc8400040e63c40014087de430000ac80780801a2f00358c803a079470007401d168000416b3c0004402b0e8001c0800025080051b0fd801004a790084003c66a124000608005db142ac8802428f8e00012083fed700019c804c5f43b4000c62eb0c012c088ad0100012c803e27fce8000c0800ddb0052a0802408021c110f1a880ca1889940026080008b5100b8805801d32800140ad920001883aa10004c08cc2800cc080c61300048081be,
  0x80086902eff0800c92c228007c33b34000bc3721280106ae9e7c0042303f180030b5c4280236094c4c000408008db33531c80ae8ede0800121c32fc005a080575f005cd080080800233014da0801606f3240104b321e4002227c8e80006a003d4001e080ffd90005a0801e080012501af7c8002995da0012ac068f400c8d5238400900c1edc0012081ba010000b8808a08165950001cc8066080569b003e6880780284a8008408dae1f0000208004080037700d9688092081b817000e4481c8081146100015483cc08019db006b74800a08001df5074c880060800f0d00777c80063a78e0006c08185cb000138803804e05800180affa1d00000880160dd85c0090aa057400480b9604001208018c700097880501b2758002a080e557004f9c800402567400900800e1d0068948002052288002809aa880026,
  0x9f6804001a080097103ae80822608002d7080071f0056f503660800f290ad688801e080098528986c800e01acb0002208000fb091b0c8054080028d08007bb009f55002008015251ff604800a5e95300008544cc0006c1aa38800040800d13001320801e08010f30057cc80060c8208002c0801bd7001340804291b52c001808003df0562dc802208008cb05dbb8804a492124001608009ef0d43e880920a79a4007c080052f07509c805001b584010e794ab00300cb2f7002220801511025cb4815402ccc400fe08035e7077ac8801608001250800161010c45017c020e34001c080084150e83c80120800527156828802ad7fb8c002a080009508001df04cce10024ca285800ae086c18b0000cc80d20810223000c1880385a89f80034080d685001f8080120800b5d2709848002080033b16a60880c0a4c308009c212e600034161ec8002a0800151080020b00bea5000608001fd72e95880123b4ce40032,
  0x802eb70469ac81e0080065b51befc80ac673aac001e080025f2dc000800e08075e5000f94807008024c5000a14802a01f65000060808acb002d0c801e08038dd000ee8802a076aac00440800e350024c480360806e0006402e30801740800c25043b3080740800313a4c518803408004450aa6a080020c980c005e0803a870068a0802408001a30494888036080b61b0002ac808c082d59500012480540801aad00595480121b49280022085b10b0000848024b714ac01ee02a1a00022080545f0018b4826408025930615e4805c0266e4001208046c703a3b8819e0249bc01da080755f0051088004099a8000060800fbb0ea75c80601af2ec000e85faa800ea080539f00031c806a0408f000026001940034084f9e70000e480308a4a1c00486810540096032d780062087a3f9000104801c08009ad0039b4841008bbfff0000948034080c8ef00128480020804061000a608016,
  0xb48da0000a5a429c005c022c040054083c8bf0004f480c40a3d7c002008001c104e02c804e0800185519b18800a2dd0d4002a08023f312a1a0808477794800086817e8019c44e1d0008608005f31a23e4800a0800fa71b597080744b12b801842d7980014c37650800b2105564001a080035502f39081e608a71c005e1aa0a800660800e210030fc815e0804f7b00cbc0803c32ea38000c082172100053080580a5f000012080139f009c3c80360b5a7000060b3b2c005a01d550017615b89400583e270400e41033a4000ed8f0d0003448853800388f6678008a0802afb00086c804603d668007a0802683006e8c80042e89e4001a7d3728004064324801040801163001c00816861e5b0000408000f106b95880540803c1700c780803e0807163000f4c80d60803a2b00d1e88482,
  0x323ac0008081001b000afc803608005db0fc3988120039b48005801c578017c083779300035080041657f805d008005bf002f58804805cfe8007e361164002a948978000e0843961000224800603eda0001808001b14114708022ae3a2c007e080063d081690800e080730d0002fc804608000a30800137020e99005a0843ae100008481260da83800120804aef00918c806e349b58001204dce40006080024112b348802e081e22f0004ec80440bd0fcd0000048040066c6c001237203000da080360500bb7c80060817b31001fd080546dea88004208032cb003434806a080000b16d730c0f20af00400240be684000c0804771006c5c80820dfbd8002619b04c00e2080100f001c6881b60800511155b2c80b608da4c70000208178080746b0020d0802a0800de700357c80120801f3900f9d880080b6123b0000088060080033b130828802402eae0029e34a6ac0062,
  0x8010a30023708060080e6f3000210801e02597400ba817a40017cca2c6800a20809043009afc803c08000ef0bb15480161a7ea00012082a49900018c802a241668001e0800191aa448c800eb321b000160408e400141aa554004608000e50a45b080080800aa901e7a08040080026b0458a080121becac00680854f4100016480040829dcd0004a480540800833001ee480140805a0d017e04803a0801421033ae0807a1000a67002d4c803c090ef8900001c804601b31803480800119afc27880500868fb70001d8822c1f34a0032a080011b95b464800208004a35910c880340800e09002be0800c081918900130880421956cc000808001c902e27c80100800a61037c7480140823df50001c4801e0899f0003c0801615002588804e03d1d4004c01d25c0038124e3400a60de9180078655e780026049244002408000950184648010080c8a100012c801e01bdc8005a,
  0x93247f000038804c0800df3032e50805c14a3e8000408012fd003d50800803dfc000100800727002220807a0810be50028b4804e0f21b00024084851d0000f8801e0808bd90001dc8006185380004e0803afd0007fc802e080f5db00040880440cf200000c08006b9b5e3588012084e1570002a4801e0eb5b80084027580001ca1be480056bef0ac001008ecb1f000024801a0800ffb012ef880460809da9000834819808000ad14cacc804a0800f290185a8827402de100366080c4370006cc820608177b3000478807868fe78002a08b62f700008c800a81f06000fe16042400220800607009960800229a644003c061e7c000a080076d5b1fd080300803121001e908014b77a98007c0877fe900003080b6086032300028c805e0c05880006d4840400180800f4700660c80060895e990000608038080013d8548f080360800b9b63e8ac80960800599bcb6b884aa68846c000a,
  0x804291000d50802008001b1036f1080dc08002bd36b3e8819a74fb1c0076080022d1d5cf8800c0818ed50001e0803c0da6880002117e2c007e25b0f8001817873800120806d9300ec2c803c080f409000bcc808405fc84008e0806887003d0881da0800e7500633c8362080cb09003040804e06fbfc0034ad3484001a68099800f0081448000c0801c2b004b10803a98e4640050084a9590000dc80a208006d9002c1882441c3dd0002001f250001c08009e302f7488074020fb00006524a340006998108000a0800a670192e48002080033701156080423fb1d400480811a1300193c800408004fd00504c8024080050b33237c8014035624004602b818001e0803c650059c480367190a0001a142364002801d5ec00e44c0c44007e02f95801f8085702f000048858e18f114003c352f8c006e081b1670000c88048,
  0x2368c00762b866000241eabd8002a080892d00056480800802bf300079c800c4465c400787d0bcc030c080002f080028112d4b5001208000b501a980805e080214112d9bc8042034140001e080071f01dc4c802a0800b8d003cf0804a029d14003c080080f032fec802e0801723001428806236f404004cb28bc4006204703801f611403c02060800cb90011f0816e93e81c0042080a5a30009d08054080007f08000fb02a909000403612000c60819c5b0000b4805c0800b57004a6c803c0e3a2c000a3a5db000b60cc70c3000004812c9113fc014e08035bd00a470800c089328000cd35840006608065e30028bc80420800c5f005cd08054570c78000606fd74000808003f50438d4801603228000680710900148080357b000de0805a0806817000f24806610e8a0013e08035710009fc80c00803bb700606c800e08666a3000068807e080e0f9000b9c805e,
  0x15d940000c080259d0093b880123324f4003c17f1bc00700251c400e0b51fb400c008098090003d4807008006a1069054806c0800067084c24805a080152931ec0081440800c77006bb880bc08000951e080080060811395000344803602efd8004c0804ce7023790842008000c508001d307bf91020c0ac988004808000e9890cd88034848a600008b798500030083f0a30002508048080078d003520800a9e2f8c00204c019c0084b4790c000408122e7003f548018097c2c000614d300006602d21c0084080089b00b67c8134ddde0c01c00800e8700395480361616b800062036dc002c27a4a4000604e9b8001648240c002c02fbe4007c08024af000e34805c1671dc006408043e7022f74833e08005030075d0807234e74c001808002a508003ad01ecc5009c87f28c004e08025f90837888064080001f080006715f6c100309994e0004a,
  0x48fdb00014080b813000418803a5818d4006608028db02b1e8801e377ff400a408006654963ac801806c754010208001eb03d09081084c70800046080368f060684800606eb68003c476df0001208020330029ac806609b28000549118f8002c080271909e08080222510dc0012080062b321b58803608009c701f3bc801808018c1016344801e3f2040002a0800f5b019dac800c08002870ea8ac802470e774003608021a1029ca08044080150b000c088096080ec69000154800408003b300530480c6597b28002a0be8540032080614b011f208268080062309b370802008006a30eacd08012080021d0072c4808e08049450151b0801a080047f00ade4802402701c00be08043a903fcd883562a346c023ec9a53000248f1c7800060813db30004d4801827cf24000c080e183000b7c800216e47000c6a6d9d4002234f140003c080006b1c8ca88044,
  0x8030a306b82080623ec0ec0016080dd170066908056082f665000364809a080006d031f5080200800eb90024d080283f16800018cb7d500006080129700b3f48024080043f5277cc80800803c3500b45c80d8311d4c00769caf200030080025101c200800e08007bb002da4801c27ecf4001e6e2230001408017d505fa08801e0907f2100001c800a0ef238000680d00c0024080364f01568480320ce14000460805815009b04805408012730804b480920801bf7015c8881260800ed5002654809a08166bd00283880a8031b780318043518004808009892a8568815e08558a90000ac8022090a55d000018810e08014750703bc81ec32e86c000e05f188000a100d1c000e85fa0800060801393005674805e39a830005c5917a8003c0260200054080019900afa880b21291bc008008353e300017c800c08057a10062e484745f5d6c01f208005510127f08040,
  0x63a9c026208006fd210930800c0800e17002e08800c39c2a0000e080732b00bf84807e047ca8001e049fb400600800ae7005c6c80fa12a90802120800fa70d168c808408022b700088c8016080095f06b280802c32e018001e0801d89004b94805e08000e5033690800808006535a992080282dc7b000480802fe7001d4084d60805c2900058c80f439e5d4004a08004cd089c98803401bb70002632b0ac00a6042168000e0c21d39000004801608001c19e67908008081387f00164080700800a93002b2080200957c1f0000208058080003d263310806201a6cc001808001993c5b1c805208a74d70000a8806001f51801a6cedcdc0046086dc0007a4c3f84005a08073e7000748801ecf06f4001c029fc4001e08008e9558108801a1a4f7c000c765fd4000a08000830254b8801e0801a110036248098080758b0007ac845607da7002040800fd1017e288004,
  0x8e981800a208005d508006cd0029f5004e19cc9800840879600072360234000608002571ffb308026158fb40028187e24000e523468006c0808621000be08034632b980042080259700075c80020801c1300131080a01b927000627fbd6c041408a574000ac243f00012273b34008c0800ac111231c80a002196c004a5c48200022099bfc100000c800c1cd61c00a21e1ec000b09fbc2001cc0805381003cd880ae0803b59002934805a080007f2d54a8801e080b8af000aec80066afdd00074089fd01000038803c08209a50002f08060080016105f9b08004080187707da48803201abfc00300a475c002e08018df009978807208065b9003024804e08006ad0ba3d881b20808b0d00a96481d405c1f4024a571e18001e070254002a080c6eb001e7880840803d9d037ef0801408007550657b8808206702c004412bd4400b4,
  0x806ee300136880aa08016a900c14c800408026ef0bb974802a0802507003f4880a4157a5000280803bc30067e0804e0800971717aa480e6083233300056880060353840046080017b08002870719a1000e08081050002cc802a7dadf0002e080020b2692ec802004c714000a08003b98d9600802008027730031c08030087de5d000020804608004c1007a34853a07332000e0085237f000160801072c180002006d540000a08004fd02ddec808408009e306d9148012080035b843300816a056cbc0006121ba0009608028df01408c80162a0f4800300807f150025f8800e0310e400640800f95003bf4805608020e7011ff880340800fd11220108012080003b0a0b54803e08021dd002390803c0ee1c80034c1a79000080c8f2000660388fc01d40807e9d00034c81e60812d9d00086084560d0484000a08010c90382e0802ca2d76800100d7fe800560c7c8e70000048028b0baf40072,
  0x804ab100042480460267f00030080007f0ade50810e080004f080016708df9d0066080de4f000bb8804e08005db13d8bc803c08a995b00002480ec4327e400180941a40016080000b38b800802c080079d015a28804008002bd3defa883bc097e04f000010801c0313980030080f463000168803e080042708008e9003ab5010e080356f003080815a0806811000dbc800c180000708000df365c05002a0800647004c208002020464002408022630023b4804818512c012a039b70006e8a979c026e5d38e8002a0811129000d44800e080016700e3c88006080b73500920c80040992c9b00000c8032041770004823b9000040080023b049680806c080052f02e908804e08168ad0022ec80665bdac0008c080004308001df04e309001c08021e900069080308d7bf0003e406a3c02761ae61803ea080715f002294800a3b61c0005c02eaa8001c0800de50127b0803e08005db564ca4800a086c17b0000c0806008007db4d670080cc,
  0x802597100250801608012410117e48018066e4c00320800f17002dd08078080023b03c86080480280f0005e09e49c000e01afc8003c08005bf1474008036086c74001009114d9000054807e0800059080011b037e7901140800cb9205530803c0afc08000c045540001a13d074002a40cc48005a0e2dec004816139c00a0060c9c00804a5de403d80ad42c00b22a16e003262781c400340800e8700b4b48002c91ac8007006a7b8006c538dd000142a9b68005a0800d550b4b5c80820963547000030805c0663f8006a03b13c00300800b6f00603c801e08000c719a6e880240801a170343e0804e080010d080012518c11500140765440006080035906bb90802e3b1504002c082a4850000bc80400801ad50008c4800608039250005d0800e0d0e4c004c0aefcc0084080232701593c800c0813fed0017f4804408001911e2b34812c,
  0x1b99600036d0dcf4001808010390668048012080612d00aaa0801808051890022508024081682b00043880320e9f84001c08013ed071ed4801e08021c7000bd0801e0802dd30081b4800c080062f00af8c803c07310400840806ee9010c7480120344b8000e039ebc068410e9dc006a06762000060800d13002f34802c080177b02aca4801608002090fd2f08078088c20002a0806553019c5c801208000611f38a880080a2da8004073bca800ec0804e95026e0080660800fd900d804805a030e80004008000251e3000809e0800b1106633480880800757003c0c807a5f03c00046037cbc0026080010d1553a8800c0a7e90003008075970002f0806438320800ba08091c10039cc80ce08008f5007d7880a26a681c011ec90d68055e08011a700ad94805a08124070011e8806e081fa5d0005ec8006080064900cc4080040b4978000208091510002cc800a0808c530052208008,
  0x72974400300c0474003851574400160800a9f0abae080661525ec00ec0800aa93e9ad48054583dfc001208896dd00005080d0089d9df0000308002080028d00b66c801c0800185d01d0c800631dc2800140597a00018b098f000040801c8b004698801e21c93c0110080006705df148010d2b1e400c808000472ffbfc809408019990430d48050637e2c0034021a5c002a0801a11017058801241c97c00f8080122909f21481f8033efc003ccea04c04f2080002b262508801608054e90013748032080015100f3e8803c083252b0001908016080017b06c66c80020800ef9005b00801008004271336208054064ff800445046b00064549618006208006110034e4801c07536c017c08008c309976c806a085b399000060803608019ab03c81c801e7697b800360ae2940006080006b08000b503ff01006008001cf08002ef0303c10036207f84001461d15c00a6,
  0xdf8ac013608017630ce880810402fb7800c608004270145b4803a08005ab138fd8802008036f7012368800cb2d92000100814c2d00030081320839cb900062480e44810ec001a08047990087e0801e6f12dc004010371c0044234f740048485434001c080009502466c806808676403dc0c3174007a080f2b90026c8805e08001910097748066085b7c90000f0805a080011526729480a20800f7f00c798808001e898000434b030015c03bc2800806e1bf800de0800d3f004964803c397ec4000a05c7300014080374f00146880668181bc00040838893000054807e1168980044090eb230000108030046870005e0806863004c7480360944b800240689400050080146f002660806a08392d500012c801e04cef0001e3bed7c00260801273057b38807e0806ac100054484c241d38802ec0800ab5001d10804eb5c7f4009c,
  0x801c8b0258a4807212311000a602ec1400180800be1968b44801a080340f00d2408052085f5070000b4802a0800595018438801408003d10fd8a0800c08029c3000ff8802e08002330248c480140823efd00017c800a080032b0ec310802a7f142400121f7a4800120806cb3001b3c801a0680e0010810d8900034b4ade800bc08016d3045850813c0832ae5000228845c080a105000f0082bac23a34008808008ddd37604804e0442e0000608111ad00015c802c08026c30005bc801e08007f70388c080060817840034080f293001cd48008020c0c00100950ac006208208c7000308800c0802e2d0005c0806c08120e90002c8800c044f900040080028300cab08006080f48b000264804202f940002a080028d080030500df75006030cc9c00d4080051509d42c807c0800985001bfc80740836b810000648082025260017a08001f701d76c841408011811c8a5c8050080031d01d78c80160805c290068b88026,
  0x488bf8000208af81700008c801805794c020e080016f08004eb0171d900540801db7061020801a01c64c000c872d440028ce11ec003e1c4108001e6ed94c0028080749b0004d480261754500030080738d00a55080220800b6f00caec80e408000531bd2b48024087e5c30000e48438080038b656e74812655ec00003e2b1a3400463e1798004e44bee4006e08002e3016d80809c080079f001eb8801eae0a0400220840e85000048801a0c6ef23000004800c037384004e080819b0032e08048766e7000660800a57015224804e080004904a76880040830b870002a08068080119b003df080060bdfb1f00000480c608031b100cb38801c10000133152408020086571300020080280d23900116080144d1f39ac801201fb2000100803b1b01704080080800dbd0265d0800a1b6f24002608006df00d390800c080357d00981881aec1e084003e083c3310002e0835a1e61b4036c,
  0x80017501642880060367740002080217d0020a88030080abc10010a88010080f5cf0002e880420330cc0026080746b016628801008003ad00d7e880500ff418001c080044300903081b608001f701b2c4801407d9ec0046080025118c810805c053e780042080b9ef008b1c800a080067f1374608042080b2a90008f4806214549801a48bbc7004da2705a401800749e4002813ab5c00420800529003dc8801a7924e400180800cc70014bc8028080336b013134802c06c9f4000a4db038002c0801307079e10801080e4d000b604db34000a08029d7000ff0800c0801855002028805a083aebf0000cc80f20800581002b40804cd9da780090082090b0013f880780807ce5009e2880ba04752c006e080092f076e588064080023908002a103cf0102660800517667a2c841e080026903da28802a0804b0b003b4c813a037c70007e07222c00c608000a708001b1016689000a0800b15003054801e,
  0x80e521004e38800a2d744c002a0800cf1001ce0807208001c904236c800c080008908000ad20cb150050118384005847badc00186317c40032687ac000161fecb4000e073a9800280800ab5010ae880320816f130001b48028080006708000b506f9cd000c0800af15a85d480842e397400ce0afbc806c60a03dc009629ca800058696f9000540802f4b00088880367a16cc00020800641018448803007ec680070087f015000078803208390a900008c80180802fb3001bdc802e188508001208002650097d48098080163918c8ec8054cd49bc002808022bd03ad648068077924004c078204000611a0a8000c08012d1000ed080781e0540007a080ef40046083d4bf000240862c08078bf000da8802873687800180801f85000978803e080026b5d0d0480400811b0d0000e4802c01f384000a08005db004e0080ae0801f6702e41c800808038a7005a648016,
  0x8014210c249080960801ecb00078c80aaccf4d0006a2bba2c001208032770634c880742531f000f405f0b800240800017080017f38718141640c381800124deec4004638a28800024d9a5c01080801d4b020edc83f60814c9b002fd8808403c700004c05da98003092bc98005a08003cb005dcc8038080a60300a4fc801c08023a70c4cec801e080303b017eb0806e027aac002e080025f007158803c4ae740002a130fec006c08015cd0059348018080041918df5c8032080413b04fd00811810947001029214a40008080e6f3003c34804037d25c006e080127d018320809604435c006a100008b0392a0802a080059f007b84805031ec1400c60801115002f60822808001cf02ef9080220869cd100015c814a0800ae700409881222c33cc01a80359c400d4080006d02eacc81f208024af081208800407f0500062c6721c003a0536e80068,
  0x80002f080043f110305001e02071800500ed278049008027350090d88134029b70001e0a7c44000c081b5c50002e4803a0293580098080068554599880040800f59001ad0801a080058f0747ac802208005570baeb8806808015670cbd3881b004bcf8001c0803f59003330808401bbe8003208005d101a3748162080c853007d60804008fafa3000060800e0308ec001057836400180800fb304be1c800608001cd0195188024446ee0009e0fbfe4003a07fad0000e13c034000408001af01c1ac8006080091d0315c0806008e800002a0803d7500c174804209d4280042532764003208007456c1cc0810e08021f101464485c808051f700c47480123f52b000380a4800000a07467c00480800f3102e28480020803a79000d58800c022640003a08012cd000d748050333304002e086bd6700015080065057ac0024080010f010eb4803e0d6f000178,
  0x801e4f00b478802cb4b8a000be08031c3000edc8008162a1c000a080119b005940800c11c6e8006e22d0ec001808332d500007480821836d80002062534001209d5733000010802ebdd734004a081538f00098080160c3474001408002771963c480760801a4d01764080180802ba5009810802a080017536b8ec801a0800f4d003ae880e408000c751fbc0800a01e774014a0840cbb000048807208099cb004a3483aa75f26002c8080078d7419f0820608d3fb5000014803a11d0300014309928001ec6b9b400100826f3500008480562948200048ccf610004e080100f157bec802a025ca0001c080082712e7d880260cba8c001e08019b501cf6080280800265948ed080240801ab10012788068080189d053cd880100296b80068080b50100077881bcc46cf00076080b69b0017ac80f23f0f4000e2050c0400060c5b500036081a23f0000cc8018,
  0x4b744001803a65c00140802f4500573480e40800a9f03a27c803a080520902cc408026080009717cb6c8066080496300a118804829a0f8000608015c505966c80220801d6902d9788038036b08000c080199700c44080040c022802c6085246500014c830c2cd58c010e2cac3800ba15dfc4001c06489c00cc08001d302f25c800640fa5800360805ed9013eb480da0f0c08010e6210c4000c08032350484dc802a080006507348080181293b000340803d0305c3288054080015b7c464080260e3cfc002e02245800329d08740010080b6090052d4806c3db99c008408000e30873e4805a08001e735298081aa049c8c015c080033b05910c82e8039834005ccb3c140018026164001808229450005bc813210dfa801b00800b990863f88016256ecc013408031d5001e8c803c043724002a429638004808000290e80b88010,
  0x8052a501bff0802c08000d30112188010042228018c08000f10b430080300812739001f2080300800f5b01b6c08072080a7fb004ddc80180ce22c010e082313d0007b084e808000610e75c0801c08007130372d880020c2a640006082ea7b000b188030081fdd100071880106945a8000608003594443b4805025826c00a002a6fc01340801169051eec807e021b1800a649373400080afcdc004206c8a8009c0800c070aa410809408281d5000d3880ba0800fa100f27c800e089f2690000388034080808d016ad080020801139049bac80703dee1c006e081a2810003d0802e080000d196fa480800c290f700000480be080e6c5004ea8840804c33800180824877001038804408002e738d6d0804c0800d85010218836c08000c5080024101e06100146864b800281fdb08001a08011fb0142e4803aa5b100001e080d837000204804208007eb1d1cc0804408030230699688006d9bf7c00660800b15003ca08046,
  0x69df800bc0800c0b0361a0802208043c01dc0280b4017e08004ff3ce2088006bf475c005613b4d00046080122907adcc80140aedf400180c39cb500000480600800f4306e72c818c09c61830000148078080030106110c801c080062b02fdfc805608267110000e080040800a670557b880b0099c980004080295d0e0e50802408000fb2395f88006065e140144080f40300017480f608001fd0fd36881202c00e80156083bc6500038480cc080031300e964806c34dafc00aa0803ab7000cc880061030cc005a08033cb000b78829a0db22400be022848000802fe28003a08000c50a8ad4803e0936b801140810a83001be080ea07f3ac008a081381f000988801c082a2770003008002080258101c8f4801603e9100078073fe00026c6b984001e061e680030080fdf3002248802408037d5005b108058226e0002240800d0f0012e8807808163150002a8801c,
  0xa849bd0000088006083143b0006c4807e08004c102558080649ed888005408005814e7290803c0805047005ec88038dba9e80052080118309635480208cb3e4019e5ffb8801aa2a1dec04f2080061f5aeab081420801999030384804808001376aa844801e080086902688080260802d9d00299c801c1a025c002a52fa8800080809cd7001108800a0802615072d44803c080013300dfd4803e08055510029b080100802e390264f0806013ae500008080075551d3608012555104001608035c306ebb080a20800611004c8c8006080041b0fa5008002056cb400940800b890211ec819a08006d90060e08052804b7c0012249348005c0803ee70006208012061a44000c0805fd50003bc844e083b87500019880d8082cc210000788018080004708000e51cb16900960800fa7077d9c800e0819de1000520802e080116f0036cc8006284da80044080036d0105d0811e0800d0f1a36ac80380b712400121001981000ee08004,
  0x3d0a4003c080064716f1ac800e0809d3d0001a0806c08172e70000b8806a0494f4006856c56c003a081cdc50013b08072087435700008484140800c9d7acd0c83a40801e07000f8c802a043dd80030707a880030398378002e080705100243c802608aad470000208028080014b013c508020070250005a080f03500013c8030366b0c004e0263e0001601ab7400320801e010795b0802e08009f7027a5c80a47749a4001c0804955009dbc804e0803f9101d8c8800c082b1a7000780800e08091f300052c805a59e6d0004c871f6800320eff74003a0399c00056031ec4003008009770077bc82ec0800a850f5334813408075d900031c8388080013700de54809208015bb026740801008018130017a080ae05907c000c080d0ab00012c802a0805d05000a3880060800ef9003984805c08039830005b480a208001cf9b797080062918d4000c01f0540004080048b3a29b4800e,
  0x33cbc002806e184001a0e32d8001808023ef04fa48807e0800c110026fc80f408002c50388d4800e0812c950028888004213960001208039bb000a14802a02107800a20803c2900246c86f0080028302cfc480a20805db9013e00801408023f3008648803ca10e60001c08006f14e3e2880020d74f4002408017cb01c12c8040080341b00095480080800407003ee4802a907228000a0a5200d00000c8014081297f00023c8016080050b199890811c482af8006002e268002401f310001608004bd00ec94802a080033b01a7f0800e01c6e400281c8fb4000208000df065720812a3a0044025813e21c02780807357008bc4826a0513b8009601a3fc00d208106310003f880420880a1700007c805a08016af02fbf0804c08011270042188002486e0c005a3f53c000b208067910004ec802a081cd9b0000a8802a0800bb717ed1c80123352b000480801fe1003d808006,
  0x80526d000a7c83ac05f43c00e608581930000e88010ac3b78001e0809ef900048c805008028df00704c8148c3a2540032080cbd1003088807610d394003608006230452108074038c4800940d2a80002c03fb680160080102100cd08803607c29c0032082895d000698813c080006508000df02b9210018085209d000150803e0804fd901a1bc803602fed80022946a7c0084080357101494c80200800dfd01be448016087ed0004402b49800780802615002458804c15d2c0001e08037d5000594807408a786100002c8112080babf001f9880980687b8004e080146b009004855c03cd5c002a08235b10008a080020a4dd400820840007000288801205e11c0048080490300234c800808002a142f23c801e08838550000588058136578002a08008150566f480740802a83064eac8006080092b00a6a0807605b1f4003003ff8400146c4b34005216a20800b6,
  0x800cf103130481320dd768042c08beb001ec0802e3f000f38802eaf6af4002a06160800060801931054e4c803e8a46c0001c089a1510000488054080094307446080023b129c00540800f1700578c800a0800c3101b5a08060080189b0c6060803008002b3029100803c080057700544880260537dc006608062dd0029f08024080078d0a0718802202e65c00320d058000100803653001da0803605916c01ec080a41d00018c800e08040df00080081001aa600033e0811a1d00254c8222048bc001305d7ce0004202943c000e033d400030080672701f0a0801c148188005a080020b043b84802a02f460005a08000b3018a5c80080961cc00460293100044d1d7a8002a08010a50f37dc800a0ec22000bc02d5680024cfcaa00166080402100104480120812d910004b080120751ec002c09281c007e1a8078001e,
  0x80030555bab8808e2f2f2c0026080025f00c1c088a40800359009a988098080229d0974088006056a7c00300809acf000f04802408190070002548006080e92d0012e8801c08000fb035eb080240800655002b38803c01fe30002c08476c5000098801608029a7000f3c804e08000e90632d0801401a2b800523357fc0002080142f0045e0801c08009e366ca388014032140002a081d111001c048006034960003408000c508002830830b9001e376b6c00181d6f1c009e19a510006409a39803a2081152500014481e014b434023c0f2a74007e08005a71920d0800c0802bf90103588088080a63d00508880140944c000900744e00016782754009c080029301acac8068080c9190005bc803a0edf180044092d10000c0800a8b1bba2880123797a40022080edd9006c9080aa080098501c7fc800a081692d001488807803ac98006e0801e2b0013f4800401a7240014,
  0x80317f01c42880440826c93000760804e3d598c00e40802c0f007154801001fe0c003808002a50188bc802a08007c927e5b8801e09a8dc006c08009f532f01480300800e350d8ed4801e0803871077d38811208016db065d0c830808001cf94e9c4800a03306001ce080086915660c81344697ec01800811d6700039480a6088df4300003080020811e6f0000dc80040803e8100114c808612411800101feeb8005a08086d10026c4803208000c108002f5016f41002418000174280388048533548001008003a9180fa8806e080065b16750c801608000610b70c0801e27cfcc006e03c848001e080244d000a3c803c08051230046b4800ab4c120006e34a0e4002a08058d3000350804608000ef0845ac803e080008b02de18800a2d5b44000e0804c1b004a18801602b8cc000c099bdc000c08002f903f744814412d104004202a930001ea4034c001e90c9d8001a082e349000104801e,
  0x8000e5056000804e0a65340046336bb8000221ef140072055d900006089d6e500007c809408052c900294c80d808003010134dc802042101c001c080403f057b64801a0684e0003c664988005808004cf006918818608005090800641003b7d01280800a8b26ce1c802a08006bb08008330030e900a0080034705e6c880861e200c001c8d62ac002465307c00c8028114000cddea8c007008030ef000714807e0fce8800380800cc700c868845c0801d9f0050508070039450002a01ebac004412ea14012a0800e1d34800080a4081f369000358812008001eb0cfbc8814808005c9129af880182589a8001208184f90001148008c6b8e4005a08066cd019af0800a081387f0008ac803e01fe400010304e60004242db6c00f67fb75003600800397734f70801e080d9250006b4806027a9d4005401b0cc000608000ef0af14080b408001f3017a488018,
  0x3669c0038080138b07948c8078080001d083d4cc00a0803071000960802c08007db027e38804c08009f7a19eb0800208867650000348030080227300823c80360800d79774be080420810b8b00062c805a2d647800401df0e800140800be1046240801c1ec8b800380f032800b4080110b051bf0802408000ef00ef7880d8bbdde8003c08004a32fbfc08066083ded300020c80280a07f4002030521c000482605c000e080063d232cc0802408676250002188034286d1000200800d1f00b150802a080082701b71c801e0c8a40003606076c0016104e38003608001a5018c3c802c080b9150001648156bb1db8072a2c1d2c0014055afc006a36148800023fc23c0058081c23100021c805002182c0004060654003c2904540026c4e77800c4080139101ecc080d40550780040a2cca800120802ec1002064804e0801b230b3cb8802c,
  0x2ce280022080003d1b41ac80060801c270b779880e6080092b318104806409b16c012219a560000c16ebf8000a28a6f4000808004a3066e84807c0801ecb00662480120800b1b046cf8802a080094f0c9e34802408005650ddb5c803803568c072c15325400d208007e15099c0803a080ed65000bc480248a67d4004404dee4004608025f9009d50802608076f1000244801c16725c0006061e60012c08c22d5000048805a0577a4002c4f5bec00242725dc00400800295011e74800c080020b00738c8014080445303fee480160802c57037878800c21a4100030043230001e0801675001fec800c08d3dbd000084801e08026290015c0801401c198004c0800599088e00802009bcc000a0675a800038081b97f0000b0818a138c3c003e080540d000b8081a20800b23017b44848608000c7080016f26c911002608058df003104801e084d6fb0000888046089476300006c8024,
  0x5c66800544cab70001208365d70002bc8004080d5c70004a48080080d59700016480420800443003f8080480dbbf0002a08537c700002c802808002ab00d01480327768180024074260000a08073930004448002080041905dcc8802802a738002c08006f10785608004035d4800541ff170005c0800ce300504880100803ee7000528805008002b308c8e880360226ac004e08019ed0026308010025b9000060804eb300062480080829297000c8c807e0800eed009b98802a4bcdb402ca08014990023b08186080ef1b0022fc80c603daf801aa0802bbd00490482221089a000c60801741015bb4801c08001150149c4802a0800eb70061c880664cd28c00362081100054080018506202880120800337036eac800c0800223007d1c800608029a105f5e0801801dfd000ba16cdf400241c4874001e0fe29800440b83f00078053780004c08029e9001f988050,
  0x80009d08000e30b4961001208015050050c480540803121000abc802a0e0d000018080025f6afb90800eb5e254001003999c0024080094303105c80320800ae711cf98804e034e740010080c85300282c8060080033700617480300532a4026c083111d0008cc81e644cbd80276c87e0c01860a5059b000010804c08000ad08000d3c331f90008080f8e7000148801e080b639000a24802801f7f4002a0800d8506b38880140802dc5018ac080d6080055d77cd84801e0809b2f00ad5880661e6b1c000808012730292548034080024b04c5cc804a080020b1b2e00800a080095900cc5480140803ee104a824800a0262b000120800119091434801208002a1080055700a2a9006c6154b000a2521f340054b7dfec00800d25bc001e080127903674880280801b37000d68803008010fd005e38805c0800a610250008028080108545801085c40d84f801f80800e87071508803208110e10016f4804e080006b08003010d8749001808175f30001888018,
  0x809b6f000198800c080001308001b10d071100cea0fdd40172045c90062a0800a67003324805c66f10c0012072aa0000a081bfa7000354800608000b5020f408008049f30002e080244d0e111480380801183000fec800a0801e2f0306f080540803fbf05b5a8808608008ef0371e480760801faf003570803c08003d70af48880080821b9f0000e8802403db200030080004903dc00804e0800841081cf4800403f21c000801b7fc002a05afb80042aebb04003c08002a1042c3480ae08077410002208010081758500078081b8035a700118080016113c86080680832be70001f082d608005ab0055dc820a080083300623080600804f85004c7080cc0835c1d00041880100812505000d388002085161900008c8052080004904b2708060080074521819080680473200058087a8450000f080080800823051fa0801008093b500144080180800d8706a710804a04f32400105063dc0036080058109bdf0801e08002810bea04808a,
  0x8004b10085708004080210d0367f8804e3d974c001e3b601000c60800fa1066fe48242089268d000020814e0811ef3001d7c80300802d430007bc802004f5bc00823e53e0006201d68c001c0803f0d000a4480022c5420000c1fa9d8003416c620002c08010f100300880344abaa000c60809985009a8c808c0803901038bb480b86e2a34024e0c965004fc08003df21d57880a40a150b9000010800a0804561012e04804410b88c001e5f3e58003cc8d160002808143cb000690808403c798002608009f70020e4806608077d5000fb0802a2b2efc006a045ee80018086a9a90000d8800e080064dc581bc80184ae9dc001608022910604e0801208001eb080025901155d004e20b02000120801ba704e57c801a0800107080019108cf19001c20ac900030080eef1000ff0803230e56c001e2b56b000780801a7b002c60807008019b502af00806c0807d4d002f5880c0,
  0x19ffd40116b35f7000cada42ac003085aacc00ba042258000c080002b080004fbb3b91000c04e798005608008bd08f1dc8060154f7c01360808c3b013bc08312080018dd981a4800809471fd00001c8064cc447c00560fd438002408008ef001e508028188d00004a17ae5400060800bb7298a60805e0802273009924803608020ab01af28802c8dbae000c6c0f56c02e60802ab90025c880960800cb90f19a4801e0810639000f6080ba02418c00964d838000383ae25000181a91a00072080067f97544c80d8080041b05fb348244032d54005c01ec440096081565b000aa080281439d0001e08002592f45f4804e0806629002718800e5b3f04001005ee6c00ae176820008008000c50860608022080013903e6c480623ed178010c27c90001b20802d1f0015c482880823fd1000f4480be03a590001a0800eb90071248066,
  0x825add00007c801208001a30fc058805e6eb05c001a080d44b0002a880ac5188b0001ea9794c003230cfd0014246cc1400186f4bb4003e0801273006220804e0af45400060800f95003e68801c0801b2500e280800c081b4f700082880722cda5c003e2b1128016008014e3026da8802608000592591448046b7aa700002663fac008e0a3f5001a405e398001a08011690f3afc806c080033b00fa94802e01a8e00036080042d0e181c8176080b885000278807608166e100021c8050442d84049e0807217000980802429aed80006083eb2d00013c801c065e4400a86c267c00680716cc00101fe5640014b163a40022178ae8003c0802149005e50801208002f90074c4807808003f50092ac808a1ca4a8003009930690000188068080e87500069880c6085a84023e08002095cf9108030081f7c9000b70807e09a89e100000c809c,
  0x8088930003a4825e084afcb00035081ce080003d08000a7c736ad000c080207d001394802a08077210023a8803a0801f4b002b4480200b97003000004800608029a10010b88028080020b0073c880120847273000054802a0a4e2000480803ae1000510801a080277f01031c800407c3ec00500802c69000efc802e674628001a60e75c000408449f900051c8086027e5003b80800025080031d35b86101aa42c624010e08002ab006450802ab08a94003e080bdd1009f20810c0bff8801f2080187d050dfc804801b75c006e0806d310003688024080a44d000470800a0802b69014d54804a080358f0019a880305eb4d80022274c2c00360800923001b48801a0be51c009c0802da90012d4800408008530076ec804e0804e67011ad8803808025b107551880480801e01009d588012080068500ce248096520a4800100806fd7002208803203c85400301b5f9c00c0081a05f00112c87a80ef634000e0801b91002e288036,
  0x99edc009e0800d0f0705b080643ca87802d6080106900db84802c0802735000f948016355d58000e0800313008924806a02296800240800e7100e4c080080800d3f0af1f0800c875e88005a466b4400784eb98400b408b42890000148016080005308004eb0478e1001208010a5009204800e08001373911e08058080010d01b87082c6080038f2170ac803044339c002a08000b316051080246f185800660803d9d030b748084083121100023c81421915b0008c080064100c398815a579c84005c02638400de0454f0014a2bf2c4006c080f68900391480880800dcd0037a4805abb0c20002a08003552745fc800238c1e8005a0818b1500025c801008016450c23ac8054a483d40006080024b029340807e02d69c000620041800022e92a40006081567f000418802208026cb0009cc8092041fc0046c0d3518004e0800bdd001bfc80e60ca28000ea,
  0x8005fb0026d480ea080183700198880c408022850753f080620699d40088080eccf00060c803c035db4001e04a568022408005ad03e66080600414a00306153fa400280800af305202c806c032ab400780236f4002c0cc92c00240800527024e14803a6e83080074349700000a080fc970010ec8090064efc01040802f8102030c818a08003df234e10800c2174b800fe2edecc000c0803f3d01db3c801e080e9150003e880b2080052901b90c80d4148174000c080491f029c7480580800cf700281480807696f400480e117c00cc0800af1994a5481006275dc006e08000bf01a9f0803c8ad5b80012083d7f5000044801807265c005208000a71b7500804208006b9056d9c801408010b115da7480120801f8501ea10808e45cfcc00540801a0500a05c80540802b6d00a2fc8006080121d4acda8811603ba7c011811265c00a80801709000e4c8270,
  0x800b89010db880060ab1bc00a40800233647074806008003d7139304800ab548200080065da001c6202a34003e080349d0123588004082808b000150801a12f22c00060bd650001609285d500000c803803761c005a321a0002020800a7500303c82be080103f446e8080421be52c000808080e70011548042082e0930002c8804e080259f02e63c82f80da6dc00480786e4003287a9280018080009d0cf2f88060031b38003a1883f4002a08003ad01cb3080140803119047bb880244b104000280800a21155c7080500800089151030805408097330029c880ea080587b0027a4800a080009508001e702b4410024ad4f1800146294d0001803a4e0001808596930000d08094080016f0e63e881260807e010006b480681ab7d4001077985c00ea080a651008ec8803e0812afd00010480cc0809f91000b3c8006080055100db88803408001a3080021d06cd5100b4080d1d5000d68809e,
  0x80508300e9d88058080264b03d7e880a2080061106605480063b0d18005401db80000c0802cef0030a88008080357b017f388034045e10008a08021a1002fac801e080794b00102080062fbddc00540377f4011a0584e8018e08001f7013904831602d9300006080139f001c2c802c0806809001ccc801c086f38500012c804e08001b71f46e8800e08030e502e0dc80d0080028700d41c82300801877002c9c8022b24b0800e0080094901c6188016080001108002951aeb55000e08005fb0c6d7080780b2220006a082860f0001a48026080f0a300094080240800e27001268804008129b50000d8801a0801069002d04810e1e0f68008a849cf400640883ad3000054807a08001cd08004b101f8f9009402e230000cb4d398022a1e0d3c0190080c28900015c82a203a0a0006a08007bb001d3480480807b19003c3c802a1609080012080bce1003bc4804a08092d70001d080100800329081e708140080036d0067708004,
  0x8001cd08008e9008cc900189e8918000a080082900d7f48038bb7aec001608025d900f108802401f020001a3efe8400ee08dd86900003081b808010210034a0801e0801b370487e4802a1d04b00060080159b01397080b80800d2100552082300e488002c20800095142ddcc00c332d6c0002d4e4e0002409300800940801115004ad080481ab260000805c150019e0800305005fe4807625b0480012347db4000e3b8ce800065acdac0046080747b000510801808003fb6103e0803808000470800577041ad1007c0800acf005358806c033720020c83cfa8012601c9c404f808002e30b7b7480220804e3d01a2688030221da800120800971002db4806642de18006e021a9c00300400c400784fde5400340800da30b472c80200800d0f00121c80221664a0001e2957c400020973600072080110b0a4bac8046b8c5f00044,
  0x8018df000d788018080008b0800095a73a09000c039f70001e08005a7d695ec809a08052eb008b208284019ef8028808002a5008c7880a807985802040801583002390802808002e30d6c2080060800ef90038f48018080084100503480121840800012028c44003c08016c32557ec8036081c0e10012a8803c0800943071a0080120508440116c0341000be080021d10a5a4809e083a7b3000088807c0801c2b0444008012080ffc70008ac80480801537001aac80260806947009b00801209b0e4002a08009ef004bc8806608006fd099b5c803408030a903addc8012042cf0005a2c4a4400501a2d44009c08001bb07b8bc841a080004908001e733863100e208090af0005ac814a74c6e80056173edc00120a641e1000008805eca4bd400064b7c80003eb0e2bc002a08045ad00cd908088559aa00014080103f042b38806408023450028b080c0081997f00195081ce27e484001e08019db002ec88008,
  0x8006cd11e5d4803a130308006c100003daaee00802a695c1c000c04a15400120800017114db0801248cffc009c02532c0078080650b00140484fe09e5cb30000188198396318013e0e71ec002a08024190088688008034928003404d0d000080299e000f0080026b00e14080606b14000010080843b002b20802c08106bd000b08803008009f50689f8808e3f5f0400085a41d4004c128de400e002178400100422dc000e085a4d5000038800c0801de11114f080120800653004cc4801e0803d8500043080ee08def1900003c80c20801147008f90816e080b467000adc829201c530011408036ad01963880140205400028080c8a1006030809c080045d1acef880e408024af000d50805046d63000be748cbc0066080b7f500043880e608022f701985c80be0800269080035b02a6c10018080021d00a6b0808c080013d048bf8806c0879e0000a76afdc001a,
  0x20e500128121540001e085f0330000bc801e1e0338001c083dcb500009080bc08cfedd0000288030042698002217fcf400260c33e8003c03205000d26514f4001e080118300d5708084b454f8004c080b27b005d9081285874a0010e080004703fff4805808166a300071480300819b17000dd4802a080175d0077a08020080260b0015a0801c2c9b98006608001c903b784800e0803d1b000580803610df2c016e49710804e608088eb00a0ac8046695160005a080e96300144c80120801319000e88803c08000e305343080ae08026c901c1f4801a08033cb0037008040056280004e0800a571d73b4806208010a50046a08034024708001ec08994000c31bd1400a4d24e1400220d3cf8001405b010001008007cd18d410800e1343ec018c0853f1700013c804808009a3164734802a0801085046a388084080ca75002c50800a13f9ec0008,
  0x8002e7010670801c1965180008083d7b90003f880340802653001e00803c0802c39017e08806ea52a440052080275f01efa88042088621b00006c8002080004708000ad0cc881007008003552fdae08030080bd8f0021c08090082752f000120802c9c6338004c084b1000e0047710002a08013af04df44802808005d500cef48116080013300e0e080fa0dbc9c009087c78c00ec08a71b50000c4848a08032350268e0811008004c700bf80801c0802e1900115880320803c4305d584801808272fb000094803c0249ec006008003591d482c809a0566280036c6a56c000608001fd1414b08008080bbcf000bc0800a08005170037448042080543500e2c8802c080cd5b0040d08048086755b000040802e038c3400a408001c1080034700ba65021a08011e70685f8812808062d7002258800c0800a814e1600801c0803c01007128805408000e306c360805a2c961c006008006c50520ec8038080260f00c61c80463ef070025808001df031e0081f8,
  0x97b4140014080094901fe94801004c6a40018311b74001a362d28006a08000a3080063d02b47d0036096c6b100001880f0beea68012647dc6c0050907e5c003c07e454001208015112b18d080301c7290001e321db4005e08011d10b332880ba25599c00860833fe900006883703f8b3801dc08000f102c3c080a0080fc5900198080484a0b50001444af98000a18000117a3f64805c53ccec0136191eb000c80800b5d00f400802a0800c6100ec3c802408021f5022484800c081ec0b000314802e080016108002770297310048c20a600026080b65f00036480ac08001c10229d480ae08001bb38aa20801e08012b9225fe4813208001391728c08050080a64b0006e080fc020258025008a547b000018802c080401b0149f080160446c4005a08125d10002d0802c0813feb000188800a08002b300b3048068031b1c007c08217e700063c80bc0800abd010324813e40487801bc,
  0x90ff60003209f35a3000014804808003733512e480060990057000020801603e3dc000c0800e8744a1448056085c90b00007080460802b7b01ebdc801e0801f991690c8806e0807a93000e8c802208009770096d8808cbc37b002d60818ceb00013c8282162880023408096650102288012080b6830026cc801e3dfd0800be0b8464003065483400120801df50f310880240e2650005608165c70007e4803c0800a991489e4803a08016af006648800e080496d0006148028080422f00ae6c801208025f9004308803c2b5cf00002b90cfc0070048114001e08000a71a0250804208004cf080071300353500540a9adc003025932c001222fb000008081061f000d908090080122904c870802411a1a8001608898c0054080004305e89c808a4405e000061bf03c003c080615b00b6c4813809a77c038c683d0402aa08104530003c0806e04ca2c000401cb0c006c,
  0x1652c80216083c71b00004c802e0800011a421a080060865af500003c80481c9e840002080059504a20080040800685003858807e0806ceb00afd480300eabc4001a08005fb0bc468805a0800e1700160c81c65770f8020a0812373000a44800e19341800240801307000ef0802405c968001e5d0ee40430080325d0012b480060800859002dc080d8080143300cdb0802c38ad7800062ab72c00d00828d05000a74807803e8a4001a2901680018080134527e48880128ff3a400166b6388002608001a50182a4800495d14400ae0826c8100010880c001f0680020244108001c08046c90012c0800e04d00c001829447c0078241b64027a08057470062d08264081816d000b28804a080062f0116e480460800a6f00c8e882f401ac40001a0262b4000c0265b4000c080ba5f0017cc805408010851ba1e48024cfcb2c00122dd5b80094,
  0x815fd70000a8836811b508000a08048470498fc8030080b6e30009fc801210000291e77108026081717700028c805e08087a900cf78805608002f5097ffc801080859c0038082caad00006480760249c0003e0803f8b010c0c80220800fd100a20080566519a4010c1be10c016a080062f03e918801e08004450e2fcc8030105fc4004008007614a47d48038098614300001c805208013d9001c98812c02922000b4326ec800320963d5d00001480222e4c10004a01dd8c00b4080025f043ba4830c080089f1c69c4804c0802dc500051c803c9dc374004a08003cb18c868802e036a5c007809abfc000608063430003c0800e0b66cc0036080364f00041880ba0bf94d300000480a608011593d52e8808608002ab230f0c81aa19359800d006fe8800900f4ed8003008007790088688008cac568000a01dfac001808011a7009c0c800208004692e4a20800a08116f30020348032,
  0x80179f2958e4801e080089b2969708060042ed0002a15eb2c00320804d6500d4f8809a78a314002c08010c94d2e1c80282d066c00662f58f00020080052f00917080960d4b6c002808145f30002c4805a0803b890008408032081647500124c80ca0802b130c8e98802405820000680807f39009670829a7bd7d4010207823804b605335c00f402049c000c0802a830b0b44801401c9e4000a080ca69003ed0800808006bb7a36c0804208047b1000e44807e1052c00016651dd4001e0800edb195f18800c37dc4000720806d3f00036c8084082523b0003848030080151f0028bc80325c19100028080215b0e91c08024080dcdf007518800608002e3ba615c80480802a73056d3c806215f388007214e6c40082080139d004e30809c08006a305278880a208fc94001a0800d21003d00800a083078100005480140fa27c002e032b38014a0800c5b00912c813e,
  0x49fe4002e080a9130005e8802a08001a36e59ec802a081651f000a808020080048b8923c0800a080024b0108cc807408014b707baac801c08003fbb697548144080bfb9000144828a634c30003a08000e304329c80e04a1904003c0803fad0054bc801008172e7000384802a01ad90000608003f117a3fc801a038d70001c08000df01af58807e0806803018dec82540c01cc0172023b5000080820aa9000740804c3d93380072080275300f3e480205995040036080748d00096880340805b250008708014080083f007148808215b9f4009603a9080026080023302473c80240cf6ec002808007edb07a748024071f3400023ace98006608ef74100005c8096080e8330044b0808808003470045608030083559f0000c08038109f3000a8080066500ec00829a15562c03c0080134f0017a48106080003b3c654080b4081e2bd0007f880209a78780012061774002a08000c74deb20800a,
  0xd202400360880b85000030809608024b500683480240803fdd03e574800608001fd080038b012b11000208039290014e481422ca5e800900436c80084182d600050080004905a8c0803408000b508002ab0332b900c0080a58b003ee8841408005811cb690800e06a06c00420805db9003310801008013870015f0803805ff00001c043368009608015c501265481140800a3102bbb4802c08004b10085e480702c595c00fe080121d0040c080540800ac122b5688006080647500089c805e02bf500086090c3b100004c801218baa0002272e1cc000e0800a85193f40804202a68c002408001a5034184801608719810001c88002080008903158c80040c7c5c00ce080490300e36081686d0610021c9fc4a80130080e545000a68802a07fc7400320773800004080184d023538801a1a7ebc0064080266507e48c827e080194900308080ae08001f30343cc817208158930002408080825dc000de,
  0x61ab4000c080042d400c7c802a0928bbd0000408048781e70000a0800edb0014ac80180800fad34292480060804a890004e0802630194c008e082f10d0000a880264a1a7c012008000a701e2bc80400804e4f000bc480d8043d64001e080015b6f1800813a0805a1100070480c6032c00002eda2ac40014164aac000a080015d080019913ea090060d8d9f800f6080ef4500012c85ae0277a0012001d12000300805e7300b2c080181c6e50003008f1c79000010804c0810e8b001db88002021a340046080149908cd48803c080152b076e30801e03d284003c085095300003c808002c4f4002808109b700258c803642b8e000060804133003024802008047390007e4805e0688380018097878003c08385000060800761002acc802c08011a148279480c008001bb04ac2c80f08a13e4013873c624006008036370072bc808424b77400580801343009ffc8024,
  0x800985520228800604c5dc00581b3abc002408074e10024e4800e0801c2d043d188198080142f00aac881e006f928024c080055d0dc40080be385164003c080097100381c8020141284000a080006d03d518800c0804b13031260805a7889c4002438a3b400600f7104001e08024c505320880600801a4d0038b880da0817eff0000a4809a0800035077400801409bd60d0000088006af2e14000c08021e5001324800a02f3a0005a080093512b31c803c0801231008d5480302a315c001e080470f00b868800c0800199026ac0801ea2b28c000e08025cf04688880600803f6501092880640800529005be080e609a3813000014805e5407c8002608172b700048480fa080150b03232884e079fe7802c07fe998006c081108100490080120ebeec000408000df2dc66c80081de7ec002a080007108001b704d231003008140590002b080be02a83400300800be96cc564803e124f780006,
  0x80121f0039cc800c08001cd00819c803c08630170000b480620811f75000278800a080019901929c804808038c900146480080800259106c3c805a080a8b5000430801e080204d09b56c802a080076d006fe0802804713000360801597021dbc80ce5614180034080ecf30020a0806e1ac41400a26bba80004008000df036c00800608ffca9000024800608002abc0b3b8802c1809100046080005904083c80320c32e000960809fc70008b480780bdae4005e0804aed000b2880066be44c006c09c30c004ea7b278002c08146b9000bf0810e082e45900007c82ce1a96e80120080033b0216d8809e43d374001e128f80000a0803121002ab4807a02ee28003c0ebf00000c10d608004c080103f106f50800c442938004e0801a7d1b1554804a0800c91052f78804e0802333002fe480580802e5b00303c805a0800a63021cd8807e0a2534016801e594001e08001fd024f00802c,
  0x800737102188801c0b4db0000e16d8b4004e0274e8000a98bc8c0032a299a0003002308000a208007eb55265c808e1712a000742fa608008e01dc0401940800cb97f1adc84d4083101b00008c80700800679431514801a055798007208010a502f41c801c117d44000c142c8c001a93e53000220800f17004134801208009eb02ccb880320821d8d000a6480460800175080020b036589003c08001c9080020901e0010048a04eb000420ab30c003608016752a1f80803809a3100004080a85500019880423719c40006bb6848004e0801fb509b78480201b541c001c0801aab0f23ac80320800a9f00a40080fa0325a40014080f583001e94800a0803d910376508014065168001008004cd01870880b018fab800a8081c4b3000968842a020cf400380800a97bf48b4845c080588d00187480300802f0500054480100804e5f0008f4800608000c116c0b08012,
  0x76a95c008a080019949a4b8833c080152500217084720800241080025902b5cd000e0843def000110802a0804b1f00d16c8012a8e3d8004c080009d08001e7084ae1000c03e32800781969c8000e5ff45c004008007c914e7ac802401e51c0032080018500d270800a3ea1ec004a4a3948000a027ec400140804b4300738480460803a000380808563000e308082024bf4001a0740680054c4f910008808004e12fe2c080b40800fe903bbc880d408223e7000d90800c0aa3a97000008802e03215400c20800be1973a9880962b990c0096080cee70001a081781cd13007ce0443ac000c05bdc4002a01cfc80014027bc000281de77000128ab6dc000e24c83000124fd39c0012080b9a7000c0880040801f7b0622e080260815b690001dc807e8a1ef80018080358d0069f88034033f000086080023302abb481540800f95003edc8002,
  0x80016701004c81d230c81001320a56b4031223a9d80008080634f014858800c0801aa7000e608012069d1c00040e4b3400420808867001a108038080099b2126c0803a049974005c080055d1faef4802808152f3000d8c811c30e5dc00100814f5d00080480360a5600001808664750002108056081856900056c800c046ce4014a1553d8001e0801af300bd74807c129a5c0260080285b07a23c8034a17e6400060d06b0004a0803db50024ec805e082a99b0002408092080afa3001cb4811e080b629003de0821604f50c02e4082556b00007480460807f5b00066080060800133080015103da7d002c0ca66c00b2538548001408018c1005a70807e08000df03fc44802208001c908006170082b1004e080178d0041dc80260801723006418800a6b7f3c006e084f7230000988024080015101f6908018bc76a0004620019c0068041aac0028082e57f0000cc801a08001072336808042,
  0x8014bd3606d880560802717006db4800646b7d0004c58c488005c08005170514c080de0809c01004b0480101c9b0c00c8080005908000c10ac3dd01360800bb981a6c880aa080224f040a2480341f0044005a081f2dd00037880501006e8004e2ed4d40082050a7800fe08044c90004f481720325080072080124100c1bc83242c844c0008094549300001480040c7b6c00721c71f0000e02fc8c004c01bc0c001a67b6f8003c70efb000309f64300010410670009c06c198001e25032c002c0c3a2f3000004806a14001000b4081d0750010c880360817f210013a4800608016c3004b90801a16222c000c0815ba5000f74803c39e4740024080163315eda4801e44322800480834a4100011880460a2864005008016f924787c801e03eb70005a27400c005e1f48e00260080215900cf2080702b2c000026,
  0x80c460001208063d900318c801a512e4800d80696b8008e08008ef01152c80c03338f40342668ef80254080122b044950805e01f3bc00060801b7f021798804208098c90007448008089cb510000448042080179b0020b080ba5f05dc018a080260f0479e8809e0be376500000480460804681000420806208006c508fb4c808208008bf0039a880ea249024006201ba40002808003f1005d30801401c2b80042088351b0000ec80040c890400320802e190120f880c003b968010008085fd00b47880aa08011c5002ef48072081890d001ba0800608006f70c4f04800406b664004a0824703000ad8804008000e30578b880a80800649006e288044080144515fe208084020468007c080121f0224a0810e08002ab08445c82721aa4a001c0082991b0002a0801e6f17dc007a08005815f14f08054078968003a0800c2557d56c80380874047000134803c08019a900202c80a208051470015b88070,
  0x20ba340086063770013c0802ec104864881b0a929d8000630f51c001e0801d8901f050803208c40d300001c803c08008db03cf9480845faf8c001e081f2a100073083fc08000fb0cb4f8819013b7f8022803ccd8003208037df000ea4803a08005ab034350801408370f7000488803002f7c8001006109800320353b400580804c67000504800c080b14d0028a4804406acc400060cf42800186a3508006c08001010308e080661b8f9c006a2bfb0000060800827055f5c8078080193116185c804e08013490069d88030080a3a500016883200a6b5800ac08009eb03dfb080a80800449042ea080440e8bc8002e1356e4002605fad0016e0825abf000acc800a080028d013e00801a0366ec00542785fc00240805c87000fec800a083108b0000a880140686e00082036864000e0804eb5000b8080420800aab004dd48018dc50040016,
  0x8261b9000150802608c80c0054080c9b50010dc825608004a33c1bf0808a0816a2d0000b483965d12f001447fbaf800300c8028007a05d6ac002e08031090013f881880804229000c588034121b6000080835bf7000050800a07acc40020034a74001c1000035542b44803c079eb4000e1a4cb000a81000043080008304a361005808005ad004290805008002690398f0802a0801dd70039a4800c0804087008384804008055d9026f04804a68da10002a4e6bec004212eb48008a56e5ec02fac5e0900148080228700d1a0800c0bdb280044084c663000040802e0800c9102e3a48206088b1ef0000588348dd02b8000a081d42900129c8048080004f24f18c801e08009d9749658801825a8380002233ee400542c1ae4001e06dd90003a1877c400c6b86f500014030958001c08001b12eb1b08006080c4f10009e4801eb04c780006,
  0x8006cd014384801c2f65a4001e081140700514880d20227c4015e251848017408010f30015e0801ea0058c007c8d80ac0006080e8370001e0800c08092ad000df8802a092b37500000c800e08426190003c880060802ee709a5bc801e023330001c080152b0f8538802a049fbc003803a174003a6ee02000960802203004554803e1571380048080034701eab880100420d8009022f2780012080008b03744c812c01d22c00681e262403c41c902c00861bcea80096080abd70020b4829401c66c01143a6084000c0803121002e0480161d3988000c471c900042aaabf400021883480058b357b800780802b4f002b98803008007cd0ce268807a080198102176480040800b9301104c804208006d3014b6880120800c8321b3f4800e06d118001e083e6ab00023c80120800e8f0093f8806ccd5bf0002e24ba840012,
  0x161558000408055f302ade081080800b5d58941080141e22180348252d1800de4629c4003a0800833c07f6880260811d77001e8c800a08034a500c0a8801e080037700a8fc805458e32400120801ec1068f4080440813823000938800a081567f00012c80660827b7b000228809c080025708002ab00bbe10002af549c001209bc4800220450540080274e94000ab850600014080042701b2d8807c4a23800060080005314c940811a2dfb64028a08134c30005a8801207fcc40186080006508001fd028d99014408000ad01f64080462b1b2c0038080161501c55c802208002ef010c8080a4080095f344f088016080019967be34800e024a7000040802a250018488066358d4c00d4081d0930006ec81660802eb70009d88018080916100022880320932d4001c03d8fc002a081546d0027a8801e0800db70030548078080c7f90029ac80f8257fe4028029505c01402f69a400a8,
  0x8002dd01e6b880220800397050574806e0800b150014488010080327b0306d8813a0803c710031ac802e21d51803aa080121d001a8c800c080543b0010f4803c08032350013c480304e3a0c004008013070bca548044023f8c00720806809000808807601ff740024080059f34931480360923b8000ca935c0003607d4cc009808001c90807dc803c098d14042c31bdb4008e6efe38004e04b1ec000669141000240b85d8003e0647a400344b2a54004208016db0385e0802c030388003c081b49d0000d0801c01e82802ae080db25000634800a336678002a047784006e08000830b100881600cfe88008c2d27a0000a08006fb00ee44803ea13450000a087581b0001bc8006080006788ae5080180d3f80005408004a3290b388020080cee3002468809a080e4cd0001ec8024080028336458480da08178c90005a8814a01fcb402d6,
  0xef1f0005a6f1404003e080044f020900809c16d4c8002ed35c6c001e0801a8901daf0803c0801fe7000d388012d6521c000608052ff01747880ea04a7b4000264fab0001c0886c800026e243c000a080125f063720803296918400246012ec000a08000c11b39608014080107b2b61c88004080a22900e130801462f7b800280806403000738807e17a78c004438170400542ad31c0286080016100ad4083b008002f50050e080340800713005b98801e053784001808021d7006e94802a08059f500034880a40847f7d000110801c08005c9103d888024080008357a5f08006023cac004208006a303dc20804a08009897b0044803004bc8c001c1042bc008601b638000a04e4ec000e0af3e87000008807e25d1340042080025f00ad9880465155a400b408002770184d4803e081ce050003f8800a0800a21076e84840e0800335dca2f88050,
  0x818bcb0002d0806608007b51b765c80081f4a6400180800305a3336480420800455005c80803a08252cb0006b480140800c2f1c2454805a288df0009a0800083280b2480620abab8003047df980004080052f213b7080142ad7c8004e08004ff004ccc800a0814dc700025880c801c138000a1d5d1c001808003c700402c84aa01d670016e576c0c000e0802d1d0005f8809602c38c0042080094905bcb8803006fb38000c0801d7d001030801c080a8970081488026dbe174003006a78c00521043e800200808b07002b788030020fa800541b7d60000677a6dc006419808400c2188b580012080366b02b234800a04e8d000240805a2f0093d8800208c3a0d000014802a20a230001c080e101000e88801e0801db302bfd4808405e014009e08024df00a02885c80da868008a023f04004824776400b608017f30033288094,
  0x34c64003c0c03a4002408043eb0014cc802e0800eed0050b8800e080247d06e48c80185b987c00480e823400400802a010aea2c808608010af00689080a808004d513dbc0805a080012516d3fc823808029ed00c1ec800e19c900003427df3803e40800be99a85d080327e368c0018084ac4000a080963b0067f8801a0802851028d5c80ee0301680014080c71b00121080520804eb3038e8c8002082b1110008388096080921500d69480a20803f0b002438807820ff78001c0800083080015b231ff1003c0800409006228808c088de39000020815a08000ef0259748108080df370004d4806608121eb0047d080244eec880008080683b02139880420801b371d3fec80120826b570000d080d0080043f0f9150803c89e428026408030850151b0824c08005090160f8800808024b50122988084080074b021700800c08012cd01df48802a080077904f9e480280800eb12dbc4c804402f8fc003a5e1a7800c8095ee80154,
  0x55a070001a080199301d024808e8f2bc001f21aaf540072080004f05a1c88150157188039008006d3009d38827831f0b800460828def0001d48068080016f00b084803405fc9400120421200002080029508517480160fa11000143c7d48003008002b3014438804831a728006a080039704bf0c80200809c5f003944805a0801c4b0a2350801e04595c000c084441900009480060c6a3000404e11d0003208f30c015a062268000e02c7ec002e080004905f6a082cc0415e80006250f6c002208001cd1a5db880a408008cb0082d081d80818bad00078082c41b70f8002a0800eb7001b6c8072080fe41000cc080a8b726d0002a080e2ab000d14801208010790094c880326e842c00240801a11002714805a2c4088001e36ceec007020225400fc0ec094014a0829bc9000bd08012025ecc00320800bcfaff118802a,
  0x800a8b06842080a86a891000ca2f60ac03a2089bce30000788018027108048846fc480024222ef0005e0802287000984804208014712184f080bc083bdb3000068800c08006a100d6608046080001f14d2648002080ac370058f0806412343800060837cbb00006c804a08111830018b880120c3c94002208013670018c0803c0804115036198802c0803af300e7d080460800101035f648002080003508000a705c621005a098987b000014803003f9d4000c0805a010002bc808208002d708003290103b1000201ebb4002404c72400066170180058a48f68002608004450d9f1c835208000c5029bf8815e0c117402ca080660100950880c60812713002aa481140800bb938c95c802e080e7cd00028880320f529c001e21d4f8003602d2ec00360871f29000020800a041814001208000bf016698801e0736a4003008025f7005a548006080f7310001808042082a2b100012c800e080095564e9e08028,
  0x82bb401020800a57876540801208001cf0e2f5c803c08000491a5e0c801805f034006003696c00ba53ea40004408000c708002090ac7f90030272f18000a4f88dc00e0084a42900005c801c08f3940032379a180160081ce9d000a38818e02c0bc040e351d3000cc082232500050880046cea900006aa3964001e080047f412e4880320800ab51e21ec800a0866a0f00003080540806367000678802c09451470000108010086bb67000210801a08887c001008006d302b6ec804e080161301f8008096080112d501f9c805c0523dc02100803367007834800c0800b110043e480520eab400002083e1ef00031c801ea23b0000222bd4cc004a08314db0000f880580814107000348806c080002f04d160c06808078bf000dd0800a080218500273c80060800c5b0089708078080011b1cd640803e080028118a63c802208003d71cec0080125122a40030db179400540802a830240e4801a,
  0x80018d080028700ed61004a45c1c4001008055670069e4801e0666300026cd8ae4000c0804c73000734803a08054fd002bf880c091c81800d8082a75d0008e8800e0801d3502ca5c802410c91c003cb0de8400660800cfb018dc0824a0800b65003bac81ee17707003dc6417480050086a1050000c8801c080273501f5c0801808004cd003a5080083d4000008a08065530005d4809c0800b890d312c805808002590609548042080058f07ab808014084d80d000098800408000c708002ab0e5ad100326cf1cc003a0803fe90333d8803008302650005b880682e0ac800646eb98000a808000834dffd080080594e000840815907000a28800c080135d00d1008042703bd40186050150027034ba1002e20800e4b0028dc8120080b32d005a2c801608009851da420800c0802be704aa18801a080017f00c994802a080069db37a408034080910300487880660801f490343bc80a8383dcc00060459f00036,
  0x22798009a132e94007a0801837007f3081f21ac9b400480803f7d0012ac813e08000c508002950e8fc1015422fed801ee0ae71c01b008005b30d98c4804c43335c004a035590007c52d0e80006080f4750004bc80060810933000960806c080e90b000648802a19e9fc00661b85f800d88f8728000c176e20003c08bb2d7000078805408752050000c080380d95d0004e89b4a40040080028700d7ac804e08000831515a8812208007f700346c80a008f55c005c63911c003c082ecb5000214800c0cf7fc07de026c10003c080121d0015a8802a080006508000c1076d7d00020805b870002c0807e0809809003fbc80040261b4005a08212ab000108800808000d3033b08802206843c006eb1ffe800420fc74c00520800abd363e1080060284640014080071f009d248042c468f8001c080d0cd001d40806e9f596c003408008a50066cc810e,
  0xc6ba00032283bd400f003f71c00b2083d361000078828a0296bc0036080a7bf0004288010080064d015a6880180800b4767ffc88024080004f080062b037aa100080804b3b0004d0802e84854400140f255400ea080155f08ea4880900800b8d001d4880120800101568b8c800a0800125080062f013921003208003550169f4804e0804111009f208090107b00003428e2580014080144d000e3080643eb2a8001808023a701c3c880de08270e90001a4837803003c04e6080008902610080380802d890026f0802e090b4c00360802e37000a98805008003ad91f2c88036080151f000e0c801208015d7049c288058080013904d6b8800c081d1c50000f0800c5bccf8003c0801459028bc080080800e5d001db0803c0818c5b0015688052d0d31c003e0812a99001eb8801823bf78003621e4d40006087f10000403e6b8006608425e9000054808c0816da700223c80547b35e4000c08071950058848036,
  0x8009ef0a49e0818c71459802d40b4c600156080068500cf6c801208000a3080016f097351002408043e1004f98801e01d5bc0078080183b15c81c8042021228002ab386bc003805410c000c4f810c0030080259f0009ac80603f9304017208001c128123881260809409008454805c08ea8890000148076080485b005cb8800e080374f017e3c8024040a2c003691fa08001c05a00001260800265153a8c80180801cb7068b748390084e20b0001a4812612cee8002c1abcc00024080359b03c8f8804e08000c1a3e50c80de07c2200060082b3eb0004608058081a5df00009080180809d27000a808056080038f0b1574803c0b356c028c08017f5187644800208017770010c0800c024848003008c4b8002854dde8001a0b3b1c000408000c7014034813208005990064f882e8322de800140802ee700fc2080241ba3a8002a06151c0028080017b092784802a,
  0x803a870044e880682a91b8030022a6a802860800aa9004ecc80b46c9e6401440238ec00260800f290cfbc0801e01e80c00182b3a7400040238bc001405f3cc0006148e980036080011b02bc1c803408009353ca2e4801e07f0f80048100003b803f888012080014b03a8548032080004708001072e4b9140720800b5100370481182783c4001a080008919ca0886ba01e2b400160800be100f28880500a3e9c9000008801c08045f700927080265a751c00a871d8e400700800191be11e4800c08016cf06441c801e26a360006e09d174002a080274d0029508004080055d015dc8802c081ea010006b0800a574014006056c76c00180802b8d02325c80b01e5d2c00902d2c84005a08004cd6238488058a4d19800662f82fc001a01bdb8005e08017cb0024fc812e0c4e1000580800517897ae0802a082aa430001d48062aeb4680114,
  0x8007cf0e4c3080600805989005550812608000d31443fc8012080059503810080300814021001fe080080800083028a308006081005d00074c8018168df40078096876900001c804c08023330014c4807e0800d0301c89080080800529175f408054080435700dc488030098d231000028805ead883c002c3bbcf4002a08000134a3030801cd668a800140806c19006790808208000470a901480680801aab014ad4800657d970001e088a84700001c8010094ccb100000c8038030d0400402da134003004857c009808001e704624c83d0088056d00003c8008092120d00003480d27e212000700800607346200802a08001b708001c9013b0d000612612000240809e33003438802c081b14f000100804246b65c00400977f8300000c8024080051700b36480ae08002e7032268802c301a000070080008908000c50ae1e101160800abd001f3c81fc01af7c0054077c94000e01d8480010080150513e798803201ba0c002e,
  0xb98044003e8a3b900004489708013a22a78c00a20800061037f90808833bee0005a08004930516e4817014d6ac0342080011bc2bf888372080074f0739dc80300804325015e2c8028094179900000c800c080298f00438c80420820bc1000f788078080136d1b96a8800899ffc80004081bea7000210801a08002f52626e4800a08001eb094c08800c03e0d0000e082deef000164800a0ee2c000600800683007f8080180801f9708c070809c08042610046c880184ea5d800f0080051100c4388014083f30b0005e0802253b1f400200971e4000408170ab0003b480060870f33000078809003e8080024125ca0006201a264003408086410006548026085664b0001588004081ef170004e0800c02c3e8005a51e55c009e0804f250002d8802e2cf43c022a0806e9f008b28803c0807c69001eb08078080597501e44084a204f05c0164d7cf0c006a06efa00018,
  0x800469035e4c801012f7d4012c025884022208627290001e081b808005a7954bb0800c08000f10326f8804608000ad08e194800c08140590007d48218295d74015c0807f33003e3c803c080a22900358c8040085cdcb0000e4801e4844580066080326b002fdc800816332400480800eb10d1954805a26c728008a4161d4000c0801de11126ac8024081442500175c801e022df800660bfe84005208008f9001ae880300800c9d0d6ff8803e0801e07168194807c0800cbb00269480d208003df007f2080426f146400620801ca3005a888120080017f0e003880b8080283103ffa880aa08536c005e08003a9036438806008033a302c5f88146081e61100024483366068600208080009507a4f080f8080028d018a60805e0e85240032068e4000040c2028000c0800a811d15a080543283c8001808015c5002598805a080206300816c800241a37000460812faf00137480080203440004,
  0x260d4001e102bb0005a20768c00d608000b30c573081e8080026b007dc083ac15bda80002080060d02dd04801008021c70012fc80f808004cf00923c805a21f26000ac08039b3013a8880140805e13002c6080de08039fb003154822233d1e0005a08058d500057480220802335044538800602bcd4001e080036d020460800c080ef270008e8809608000d301361480361724d0009008035bf035550807a080378d00044c81ba1e10c80006080653f008d3c8002055ca8001c1a91600042080268102418c804a3c7b5800a608199610000e4803c08002411277dc802c080351700b7f480480603c4000a2a3e88011a08123df0000cc82c411970c01160801999001ba0801005d180007859ef50004e08537df0000fc8020aed34c0028080269b0134f4804a0a726e7000010806608009070045ec803008001fd00fa7c807208005d5002a40803a52d58c0036080b5ed00036080c2,
  0xb4b7fc0096b887380026d498cc001608002dd1e3930803c056a18025a4de46c01e602df3801d224a05c006c03315c007a1daa18001e080049300383cc0040800f5b08d06c800268c540001804e490001008000e5080026b0130b1006605529c003813d024009a0800013080033b115e01402a1f16dc00264eb3e000427e3a0c000408146b900015c805092c6fc003a08002e30189c0800e35a0a4014eb1202800385fa368007202df1c0118080023305cebc82be07843803c208232e700029c8082080b98d00678080ba0cb49c003c09dce4500000c8014ad581c000c080016f00c10c80481219540010093c88900000c805c75b14c003a5fb278008412a4d000200801393002b30801c08003cb3eb908801e2659bc002c080c047000284805a0800a8b06a5508004080045d031db8802a031ca40014,
  0x1ae07c0010033324003676d0a0009e7bf01400ac0821e0b00009c8024080976f000b04802c718e2c004e0c5ab00082080a5c10001ec8116080003d10c8e08054473dc800580d7658004408001af0feec0803408001a508001fd01b319008c058b40034e08005cf008fb483400806c7300021c80800c25dc0010044b4400720856e0000e0895cc00880803f3b000c24800691ee28004208043070006cc802a081f1f9000750800837f7800004034758004401d530003003d8100076080290300f6e4802a0802f450159f0806608008ef1d0274800c08049e101146c8060754374008606aa2000f40eeb78002c026ae000100800ae7372fc080540f97f80026622474001c5a23c40002424eb000400525f00008031a80008a0800727098fbc83400800355009e648030080006b08001071872850008080094318e3ec8034,
  0x11428400160800c83026a0080f033bca0000c080189b05daf8806e5c24e4029e1384b005e41de8c80030977408002808053810037c8800e0805f6500691c8018080020b0800305023e6d006408000fb08001150ff1d500680806e29006e6c8060082c99f000a248046080023b056c28806e08031270046548036080008b024d0080520806ebd006b0480181507ec000c0ca8b40032d8e2d0004608012fd039e7c801e8fa4f8002a0804ac5000a2c801a0803a150004a080541605c8003c03b540001008003b911d8a0801408001e7007ef8801e3461fc004805b39c01360800025076d4080a404241800a832754800d8af08b800cc7368a0004c01a59800546bf520014008003770053608510034a00002e032634001a08037a9002cb0801609299400326bfa2000340801d41002658800803b938003a476e2c00300800b3f0066248074,
  0x85d595000054800c02f904005ab835a80050080006514fd98800c080098f0377c08046080aca900051c808a48ed60001219f38c00fe080738500040080120801b3b04153c8046029a90008c0b16e8007c7419c0006c0801697004e18849e1004f400da0acd38004830bca800400802d3b05923881681538e8016202d1bc00260879bb30000c8801202900c000a08010c90023d080386f17200012b9f644001257dac8000c0801087006f8080c6080047f03f55c8028080060703cbf480143a01ec003408007d3014e5c806c023ab400200800c9d0bd7fc818c080023b009c4481f608025b101bdc88306080037100d86c80ba4311d8021e0aecc4002a05d71800220805d3d0140f48024022e540012043668002608009eb032834803c0801c1904612c8054a4c7ec009c08000950472ac8012081a95d000290801e33136c0084,
  0x30530002408001bb362d6880040800edb001b008050080c9890077e0802e08004eb09e75480420809017007380809c897b2800080801a05000bc88024a835f0000602d4c4000a08005db083c7081fe0800d79035a84801e0800a7b00c1988020080804b009e0882460816f930001648102080085f0047d880305f5a7801a8084fd690000a880a4080064d0c13f080a2022f9c00ea0302a800100f17e801d0081b565000b7880060b9924000a02fb98009008017d5003ac880080403b8000a4ae0bc004831fa7c001875461400360800a3d001db8803c080006502d330806216268c0336080061f00dcc080a002268000aa0802291075f4c802a080028331e2f88064080164506d17080360807aa50055ec80b603a86802521ed75c007e08005ad0076e880461c54bc002c0856fc001e08001af12d0a8801c0800233017f4080020de9c4006a08001cf080025f0302290012,
  0x800035081fd880260493dc00d2084ef0d00015881f00869cf70001c88036081ea4300093c80380209bc00881aecbc0032077c1800580800dcd1fc48880140801cb7065510806a0806b950011c4818e080245f02302080160801e2500933c809c083d80d00003c800e081b5d7000fe08010080027708003df0290410018080008b08000e5d2d771005401c78800f208008ad014564823a080f93100037080460210fc003009be440002080055702e720800a08001b1009bdc805a100002b744708805c0802ba5008ce08048134c9000f6080dc51002a948136263658004a080b867002aac801c0856cbf0000e4809c08085e1004a1c802406f5dc003c0370ec00a435192c00285fd99c0398022184002e0800137080014b00d05100300695d0016e0b880c00ce24bee80010080121f046a28801861aec800c608007b5073b9c801a1344c800240800f7f010b20801808002958bac5080400931b00050,
  0x7c6440006080ab0b000b10801a0921b6100001c801001b9cc003608001bb014970801208044fb0076bc803290f3b8009c0800c83001ab0815408e1aed000048837401cba0005208e80c0116080d09f0047f08010089370000c082c05d000078800c080033d0b86808026080075109b62c80300800c4141351c801008003df0b723480684dcd74001e06071800ae08003fb4590a480d00807fed0003fc80501bb62400d0080013d11109c81b208001a314010880ac080002b2beed0803c05c1d8002c080146f095fe080040800aed2c8de8803808045f70344a8811a0800647032cbc804e08000a30c28e881380800e0900a348812c0800469a4cd1080a8049180006605869c00b45f18ec019803186400d6080010708af9080064d1f6c00182a6a4400481acd6c0054696024000c08003a906561c801e08039cd05d4f8800c0801505002550801e0823df50000fc80a83b3904001e,
  0x80052700392480563790d8002a0804c0100eabc809c0e12b4007e08001cf03f380801006432000360803b590079148074812d7400fc0801c2d02f26c82860ae8b8002a9899640036080187100e988800e0f89d4003408014590025bc802a08002bd00bbb0801abe9e8c00040803e09002694800c0864e4004208006534477f8800208010af0014cc80161c9ae800120849eaf000414802401ffbc005c08003cb054fc4807208002950240a080a005df600018034e30001a01c754003c0856fe70002fc80720801cb5004960802e5bf224001e0c724801dc0800641005f5083d26d2efc00ea0473a8013208042530009048018047d3400469d81f80002093b2c002e8cf988000e233b54000a0ff768003c0802719013410805004d65000820800b471af84481500801d1b05cb5c804e291cf00084080044f21f0488066,
  0x9030f000080800abd0047c0822e0454fc007236be000018026cb000041405f8003e08013d5001ad48040080c24b0068ac800e01a470007608002331ec42c80321101200066847174005208010870a71f0804a1ed874006ace491800123bed1c0038080644f00192480a608003a9c48918808608c08400340800e7105175c801808009ad00ca2c826a08097490015f0846226f69400cc080007147c40c803619123800da0809b950013c480b208055e7000390803201c874005e080299b028b30803e08029d7004e6480c6940418000a08049e7027e64801408000e905c2e4800c08060bf00108480180800ce3001de480400cbba4000c538944004415fd6c008808005e711184c8032dc4b7000546335d800760802605002d3c8062082c5130008a88360438a1801ea08b8d7700002480845fe0a4003601c65000140800647abb9d8806a,
  0x8630d700006c80600800035b1ff3c81d65f0860001008016d3013a408054351ac8006e0808eeb0022b480dc080010d0593ac805064388c005a080019908001a50278510040080252700687080140800833105868805808006f712d248800c3800003a91ec080247246c8003e08802c9000104804826fabc006a097638015655c6d4019208005e73a73b8818243be84003402727c0030a7510400021366b80034093630009c0800c95004cf8805c08558290000a080123c63340216092e9001ce6f2824005a12d880001c0801867001818805068bcd8003401e9c0001405b678009408001eb112f508066080011b01c914807208030550006c0802ccaa6a8001c26f25000180812ff5000a8080ba058ee4005008015650717148054085725f000214808208002dd02cdc0806c6232f802f03b49c800400805f3501d118800e076634008e,
  0x23e21800260800cc702d8b480420e8478001c0834d1b000090805a08132ad001b24802608002a10473b0818a06eff4019e08003b309306081d00817d49000b0080d8da96b002aa0802f810060cc8062080c29f00050880343f2eb00008082ad210002c080160805ffb00029480660800c11001c0880209c888800402c4ca80020080092302eec8810c08065a10003308054620208002634bf340048080f93b002aac800a6753780164067cd001ea080c8a100036c802412831c00183af25400420801931006a808054267798003c09ebe0003c02293800740802e570a070080dc080b28b0014588036080060d075f8480240800f53172f44800808002e709cac4803008179950006f48066c202d800063f58e4005208001e77708f8809e6d585c00cc676a0c01f2a933f000d03d515000920821d1500007c82442b344c005625a0080016,
  0x8000e3080022d120ae100302eb540011008001f3d06ea0804e08006fd007f3c8010080074bbc354480425e60e0000808023f901c090805a082b7ab0000bc802e08023030162c080200800115025580801c08aebb3000018804a0811129001634801c080006508001510a878d000e024b200010065f40004e70ca94003c04a37c000e068a500076080030502630480c8080328d001f0480947855ec004808012c107f31480c80800f4f02dab4801605bce00032080057701cd9c80160800ae701461080080800071352480803008181510006e080d6095e4a900000c810e0813dcf000738852e0816baf00012c812c18000056fa6bc8002a55c20004652d3dc005002d88c00280ffc24003208029e30034c081020800823bc0e948016080016f00b010805c0800ce5045f58805a068c3c0006058e58001267935400960801c2b004a08805a0dd6140036089e4800100533e8001808000650a6f988030,
  0x80007114a37c807808000a704322c8006786520001816f1500054080010d0406a880e20806b270074dc80c208161fb0022c0802e0260f4003e4a0038000ca5b89000d808070e5007520800408042910111d882e202ae7c02a008015651f1d6c813422969c00280800751048b34814cadcc84003a080335b03bf10800e0801b9d198fdc8006b81bb800962dc18400c6080913d0040308034080df09006798813a185f6c001805a8e4000c080262700097480580803b81008ab4806609c810000808000e5022e4080045baaa80014791dd000340810391000af8809e01e43c000a4b1128008c08005ad0101c08016763d3400366e61180002226ce4001e2613f807f2080493700722c801208c8125000020801e100002baf3244801602e3680096023a6c00084ae6640012080002534f738803a605304003208043bd04ae408010,
  0x800cc703b200801c607cc800b405e920000e0810963001c6c807c0809f7d0015fc815e0805e8500571081360801b6508778c83d42a184c00040d49dc0114020e7400321f46d80022080263f011bec809e0801d890f809881540576c000fed193fc0024030afc000a052698002a0bcf1c00020283f00054081e7e1000cc88010090e02b0000188006035994002a0803f67000d388008083ee97000398800a084872d0000b480c820713c00e806924c006e081a9570000b880be0802da9016f8c80da080035508003fd019c5902e2083105d000494808e080015100ccd8815608005170cb5748006b5a4c0007e080045502237480680808ce900172c83ae08003f5007fa880220565ec0038032a640036083f167000088801e08006fb611fec809a08005bf25a778800c0801ec10494d0803e080321d06aa84800a2a59a0004e08041ef01c05c8012080011908001e7043ce100a2baf48c0080,
  0x82d68900093080840803fd3000438800e034354005408009490471f483c6080068300338883be0807e79000b34801e08000a3030ba080120800d4f01a694800201e3b800065171e4010e02efd000520735b40062051da800180a12a2f000008802e080082101428c803e080281f00cee08030080074b197740801e0357a4001002e7c4001808010a3366264800608008ad03c0d8801405c380004c04f8a8000c276e700048092c4000560800a1f0018c480dc080c0d700468c80f8080164f0511ac817e08006c5004830801ecd48bc00de0800c77001ed8808004242802080801297048eb8802aa44dec000846571c0048051fbc00c002174c00be495ee8015e080393d0128b4819608231350000f080480818c3500138080260227540016080095500c528801404f9a00024080035b0e5b688004059a90002608032b7000cbc801201d9600090,
  0x80351703edb4803008017ff03d07480143fe8cc002482d44c001c01c974002408005b305631c80e008024d900496484180801e89020e2c815208029e90010d880b8080562f0193f8800208d31c00b8080bfcf0052d480241a540400e6080055712b8c0816c16c9f800840800859021de0800ca205e800840249c00008252310007e120344000408009eb00732c8014080028318b15c804c080af5d004f44801e02e050003e08006ad0800833002a4500300800fd11247fc802e437bf800440800cbb072a70821408018ad00685881ee0802afb00400c80f65a9400033c08048b9003218803014bb0800221d24ac001208413290000c080124e04bc002a03f288007408054e90081e0808e08c604900003c80022332c00006081d5eb00199c802408004ff005f44802e1cde50008a67394400540a4afc007408072e3001c94802808013d50050c4801808454a900039c807e,
  0x8004490e3f70801810a3a0000208034d3000f74801021375c008a080187f001038802a5df00c00120806bbd002970802a0801df50017348020285d54003009174400b4080002b080018508cbcd00400828adb00006c80080800e2f016ed4800c02822c006a080030114c50880d48591900046539d6c007808001c1016014801a10a24000160801d7d02457c8018a338b400124cb9c0003e08ad8b50000bc807c04866c00022f4a18001e08003f1003dcc805e083681500021080ea083621b0000cc800608088370021308090086ed79000090807808043a9003420819e080249b00093c8042b0cee000c008038e10010e0817a56de4c015848728c003a080349700ca08802a5d1f14014c032f7401308e25ac00980800133027ac4801601ea20004e110ae400c20296c000ae08024fb0010dc803c538ef4005a0802d9d0007d8807253f414001c,
  0x234ac002208003b3008640803ca3e5b800080805341001798810c0808a19000420800e1e59d401ce14d98801c8100008b01e4d8807c200ca0003008405a70001808024936ac800060801a4d000f0c801806fd5c00786ad2ec005014e7e4001611814000a20811ae5001e2480b00808a4f00524c819c080217310ff2c805408003fd03228c803608031b1000990806608001992912c480620800bdd0047c0800608008e1010e5c800a166aa00032343abc00041342bc00f078ef64002c08044290018148016674f10001208133d3000774805003f224001608003a9072720800e6d17c4011208015d7018720806208151db00350c80127dfc3800540800b2900b5f0801e0874ab90001c480de2c85e8022e3890d4006004fd9c04980800c0b9ab61c81260800aa9135f80804c080006708000f1051439003001a778005a48186c00060800101091e18803c,
  0x18088c004e035e300034084bee1000108803c6f9b1001160805297000e74806c08008230048f480280800971161b44818802bbec00367b6980001c09dcc8014c0800209007ab08040080025fb5d910800c080551b026e08800208038e30267ac803c08016550a00c48042080010f3c4748800667719400040800b65001f8c81040acd44001632ebf00078080438d017520831a08475550004cc819e0803e7700ae7080100800d810127b0803607dfc4006601dbc800c60800b99001cbc80f603fea00206055e0400426f157000160800ce5033c848030081e29b000b94802a0805f77014550803e0a0204001208007094b8cf080286bc4c001700803a790012e080e20c6b7c0006cf2d3000147a97e800180800aab0196a8800603cba4009a01a6b8004e0800fd1007284806c080775f01343483682d06ec00420800713011bd0807e6f7cc40018,
  0x27308400061882b0004a08002f506793c8004081ebbf0002dc80d8314c7c0078080033700a4f480960d7ad800300809f3b009d38801a8c8cf400820801511314130860801d7200010080006104098080068ef824000601d9e80032080229d0007e4800c15d8ec0064785c340024080819d0002ac8042080276b006f488012080e2bb0027e48024080011902c46c803ca13994002a080277702dd20801e080012586ba6480b408002f900cf6c806c6f159c00380fc4b4008808003351833b4803236cf40002208042070278c48042080007f1c3518801408019931e86b080160a3e9c00a20801a7b001ce0810a080044901c444802a092078029405141000240834e41000098801008003770d4898800608029e902d1a48026082f15b000070808e08000a3022b3c80720800cb58c2d70805a7f797c01f408079ff00e3ec80ba080008b0800125052d0100be02b854005a048d500002,
  0x666bc01b40be944024c08000612f703c803803bd5c007006fdec007a046fd8005a0b564c02dc08009350022f481500800d3d07c204801c093228100002480180805b49000aa4803208003c768ba80800a0836b6500009c801a17286800b84cd2980006080570100b67c802c06343c00887a4e7c00380800e8700340c80f61c338801fe77d6d400460800119080046900f0f10032080b1f5000334803a081544300259880b40f57900078096cc0003c080015b080029306bad9000c01f9500036080229f00e8ec807808017a50028ec80180800cb9041b5c8158080403100068c8294091aec001008011e7015b7c80060800ab5001f20803808000ad6f15d0804ece86ac00100856b370001ec800e08111710018c8802408081b3009a9080646629b8001208cc185000024809608c2cfb000018801e67161c000c0232d40060081a07b0009248012080017f08003d10207c1001a08007cd0874848028,
  0x8189550007748030035e44022803566401700801297003854807c2d5acc002c0801d5d000e54802e08048550037988014049ee0002e080004904fe0c80540811713001c8c80fe08018df018f20806008c7e000ba082f405000104804613f56000da577dcc007e08000ef08002bd02a37100d6080d6c7000504802008b7989000014817a093ef001903c2cd003380805135001a00801608178ed001e24803608033cb00d8a88006080d2a30002ac800e8795c00070100000d08000974439a100260800419005f6c801608010851cb2b88062d9f82c0046080022d0a2768806e0802cad010ffc81908d5ae40110080146f12ee5480040800107080016f0677ad00246c0714005a0801f7b016008806208002810800511008055001608005ab01bdc88020080684b002e28801007510800863146b4003c081021300047c801208002d701d380801e03c794004e0343d8007e9446ec00221c56a800d8081c83d000108800e,
  0x803d75002cac811c31e0f4004c064d0400b008008f500224c8058089d6eb00005480480805c7700cef48080041c54001808095890096d48012080017b0900b0803408003a9025728807401d9800112400fa400620a53e8003a32547c007217d0c000080807a57000550801c0800bb70c1c08800e3a7f44007815d43c002a08035a102e2f88060080016701371880280aad4800d2083235f0001a483c20d0ae00198080006d08def0801208015250029b4802a080ea6d000ed8802a08008ad05b084807e08152bf0007e8805408001fd080064900ed4100160d3f7400428879d0000c080020b52c578801e0806d270094148006127530004a07f4ec001008032b700662480aaaffeb8014a0800de71387dc81b40aac04003c07fee40032082186900007080900b921000720d8034004caf5b94000c08001a3032334801208004a94bc76881440578d00096,
  0x77070008c080222505c6f8802a024784000408002ab1047fc802412339c001e1c84c8002c08044ad002540801c06064800380274b800460a50ddb00000c802c2a3f7c0006b805f80016080bd35000474800c080065b37b084802a0859c2f000030802602805400e4080023b264ae480160800d8b8554508024100ea80048370b1800b687d22c017a080285d000848839a08c0cd9000024805a08005950088b082dc199758005a09946ef00000c804a033f700018080013d0800167038781000608016192449cc80360857d2700009880ee0800827005154804e0803413000510800e080268301036480340a506c00545a3bac00140800c1100a31c802406f1ac00fa080352d01ad008056081c1ad001acc802a0800eb1541c00803008007eb092860802a0451cc000608005c9d71c408004080b377001908808c0802b6d002d20835edd073c002c08716cb000034804c40dd8400f0,
  0x8001a30770cc801e08002e700ad0880189a6fa8002e080022d00732c8038080655f003b9c801c08006b995b944804a0805d470012a081480800a13011670803c080031368cec88014080091d00a730800c071b48004e0800d692ebea4801e0230000034245da8006608005990aa31c8186ad6dc001dc4337a806e8025d88001a0801acf030cd4800a0800089080040f084ff10014582b78001008001cd0bcb38802a08084f70006b48080080357703d1bc80160811eff00424880020d72ac00180801dd7087574809a20e74000560804b07003a4c806408907c0036080037711a0608012240144001e262c800008031af000060b3ec400240822ccf00008c802873a3340030080922f0059f480180805e8b00044480564f8a70010808007cf039880819c0800a3d004b18808a7bc90c001e34ee88002401fe90001ea1d51c004a08099290008e08084080058f7db82885a4,
  0x8001a3055d34800e020fd800b2029c4c0390080266f0015e4805a07e7b0004230780c006e1202f0015408002ab91bd38806208106bd000fac81bc20adac00520802ec1001d2880da05fb6c00a0080018d009f6c803e142fe8000a0cea9c000e08032a700f09880060cbe4c001c4e5ba4002608004a3597c9880180800de70a4c48801006fa6800020803e8100086c805208bfa9d000060805603307c0054c68bc4004c080023b00aadc800c0cb9c400a803b1b40068080887b007dcc802209ce88002a39d88403740204c4006a0800d1f1acfe88020db14480574041e80000e2f111c0046080049d0078a880600a0878003e30721c007208024d9003cb8800a08773d1000054801a080030500cad0801e0800049080008b085bed00960802b1301f478800408000590800083067b0100140818ba10001788018080326f001fe880360800a3d75d5bc800c,
  0x1182b4004e274ba800f205fe64019808400b10005d4817886442c00a201fc20005c080e9d7000c28801c6c93f00026bd17ec000a085a869000030801a189a040058080149900b81480265d2320005a080806500dd2c80b208000890268c8805a080aa4700239480b008137f5003a9c8010027e34015608214bb0012a880200804faf0007d8801808c6a8002a0a1faff00001480a205de600076021c3c00783c3f840048080021d0088ec827e08004c7002ff880d21a7c64000a13c680022a02bacc00360800a317b07408004080010f030888801208006df770fc4800e108d2800880804c0d0115f881d008443210001a88184021cc00014da2e2801060ea744009c025a9400180c129c000e08001cf484f48808408000950b2c00804008002bd2da68080120800a1f008ba48006080141b0567f08002081c80b00017c8048080976f000d04801c,
  0x42e820004a0802cb7004b4c8028092064000e120e60002a02932401361870e003324247cc002e0801d71001260805408087f7003fa880720801a9310cdac80c80bfb2a500000480121154e00016080004338318480082d52e4001205cd40000c0804cf3000c08803008000c5080014b2d58a90138280f2801609e5c68008c080039739f50080e4080002b138f088004080013908003770406b100623f7bbc000608e66000820680ac000c24d16400e6501f68000a080353b000fb4806670e8e800846e8b90017c0cee5802fe080a3f100e31c80680ff7cc002408016750073b4800a08003cbc7fdd080b4085aa6f00025880b6158aac001c082fc950000b4807a05e870001c0801faf0c4ab8800c080020b028fe0805a01faac00bc0800a6101430c80b208002650ca7d081b20801f9d003b0c804e080bf7100a8708070d235d0006e4d21e400e8,
  0x800e17044ca480c0081a8e100109480401000035c80004801e0800dfd268aa0802408012cd059c88803c0809a75007f20803008005110a52408080081c93d0001408066023714001e08052090218a8801004f39800061aa3cc001e080007f080024b0432f100180800371006c6080429f831c00300804f2500e0f4806008197590001d480023555e8003a4444ec00c21f958003a8c05510023a74006c00c0080ffa900526c8028354d14001e41f73000726349ec003008027ef032b14802a0802b3109b2c88026082fe510000a4800a080067f8a90d8802a080675b009714803c0eebcc000856f2cc003c09b8e400340448440036080074f002070801e05c43c001a7ad3e00036083b8cd0004348090080137b037f04803a41e560008c08002410862188028080299b057fa88210080038b3b2c0881440825abf00045080f00800a810bee30806e080c6a90007b4802805d03c0012,
  0x805e2d000298803621bf5c000a0c1e48003808000a7021d8880100801da51a15588030080659300169880060805197009ffc8036080066553427080181e9960002aa08f9c00600800ed5073974800c0808957001884806c0806521000c6c801e0db060008451d00800b60800b1b00cfd481e0080116904813c82fe022290003c0848be10001688002ca2c1c0060080073706a01c8100080a27d000d748036b27bf8001e66e63400840482c4008a08003130086d0800c0800377008e08800e75e204001208273a90006e8803002276800520aa964002008003f500484c800a08003fb007140802c0220180048080201b020558806c0800be904450082e608008a51b3ce480320801d630b30b0800c08044bd000538803a08005ad56c4e48002d44940004cbca0a8003c085c2c7000030823c088371f000118806668579c0046080035509ba6080320845505000194801008003a95780c480e0,
  0x21138015c01d73000d8080109106b640800e0800e5d005314800a08089f5000cf080c889ee8000fa0803841000b1c807a0803aa9005cf8829e0800065049c8c825a08052a5000bd880ac08004b10266d08080025310003a2d684c00440800e2f017b54802813d964000208003df01270080180310700072028bbc000474450400200800a130047b480880800053080006105ca6d00c20800f4307a6308136747b7c01fe0804393006228801e023364000e53c33000d6078894001e87e2f800921a9674009c080860900dbbc801c08006a1017ba480500800c4119ec748006023008012604150c02e20800067022e9880040800481003e10801208021e902ac3c803e0809c3500029080460abccc000608004cfa50078805c0f3220006608464770001848094080773500b79c8206080017b080083f009ce1001e2b8ff40318080077900fc74804203eed000360805cd70007c48066,
  0x3e771c000c080003d080011b36d2c5001608337e1000360804e037014003009bed4000601ee580008c78338002e080008b08005a7027d8d000c08002e308002e70087b5001e96cbe800140815b0001c0a15f800780800c3105680880189cee68004208001f301f08c807e1a7dc8000810ef680052080014b0a7fc4810418c4ac00fa05c5c8000608ff340014a7812c00520410d0005a080031300e46c80127f73580030100001108001010f3d3941b02a2e9800200379b8047a080694300129481c20800e35002180804c31219800140934c0001c028998000c1ab77000740801537002d28801608043f90003b480080800f7f005cbc800a0804e5f01a3888080082a91f0000e8800c08000715448e0803c15c958002808001bb61d98880a2080be79000264809c108924004a1fd5b8001c881fd000260203ec00660bd3580028,
  0x8074dd000ef4805a15f52800180eb638007ebc4bdc001e08003f53db630804a082e151000194812a084637b000078803e0801ca30061cc803a0511f80018135618003608003a10a7154805a1ad16800c0080008b04a71880a4080eb81000100802208136070004a481be08061cd0197c0801008016130014a080861a1cdc00580831bf10000fc803c0810d3f0001bc80240970d400325a04c000fa08000ad01e81c80a2080179f00acf882d208007c3949154800a7dd7b00024080096b0060a8800204bcbc000c08015291310bc802a1d1b38001c080071f0afce080da42b5940046023be0002a08000f19da82c802a2bc6f8014008004194b0e48802e080131906570c808c081e5b1000244805a0800d0f0047908054080221b0009f880a8133048004807566800ba080034700d78c806c0c754402a0a9612c0378140234005e034f500042080363b00408c8014,
  0x29c49c003c16ec9c002408b20c00060800c11004d58811076ee0800ac083bc69000150801808002e3008b80806801b8b002ee080207d0012a48372060070011408002697d25588016080006b276ad480060378f00054080134f00a908802408030850007e080900802a55009480802455f818000639d8b40030259f8c00246d017c007a080014b080027700d431003a95361c005408143210003b4800212419000181031c000b40804549001738801608035bd044214803e10000953b91d08012083a1350004248004b6fc9400ba08023b1000c30805a5eceb40054540aa400600810805001be4800e0698f800424a5754007226b630029408e672900003882ca02c9e401a425fcdc01aa08000ef1cc3a880e4080094d88c370803008a2575000050803601bbbc000a7c0050000e0801ebb09bfbc80160820f05000078803640aa6c0018,
  0x800d810010bc80260808c810002c08010080006d309de0802a08009eb086ed4805a08055ed01ebb882f008000ef080011b0113d901c01de0980012af49dc001a5f74a0000a0802e7904e63c8038045cf400160804fdb00819080245d9858001a081f1ab0001b4803a99fe4000a808004250b40f08018080b5df001bc0801e40ed44018046be94016e08011150048488096061af4002ccf834400060801e6d0ccb988096080b0bf000cac806a08000df051018801e045204008008069e302167c800c08039010053d481e4639054036ec49ba000840807c8b00dc88803c022fa00018080443b0025f0806a07d8bc001408051df00736c8036080281f052bf88064080089f10efc080320b7cd400160375f000022a410c008a0808c8f00638880360802fed036a1c80040804d1b00801c80c008079c90081248036075a380092094187d00001480701f8f54005c1f501c0004,
  0xc3e970000e32caa4000608001df01b2d88118080545302c8f88036069c24002c0bea947000004805e09c9ae30000188032043604001c65c91c005a080143300232880080a7f9800280304c800860800509012f1c80ba0802e2500290880880801837005388800608014212790fc800e12dff000220a407c003802c29401e608008bd19ebf0851608001390294348060085c9c008e0613c8001213d25c00b60b240800040e697000ec1d46380016080080f01293c803008000d333f39c800c080078d002e14800608006f10063488054080c6a1001920809e0813e910001048156194098009c080064d00380080700800bcf108f6080180868f95000030803228e5fc000a08240010001f8801e0802f05042bdc80180801091000fe480aad1e0b8002a08042730094348106080038f15c55880061100f40002080004f0930f8801665d264003c026d3c000c,
  0x806e7b00102c8044062e640006080462701bc2080040802531038268800208c6a4003c0804d3300157c805434f87c005e0801025017e6881c80ddad8012621d40400560de3d0007e080044f3c45ec80585c0754000202f6c000180802c77024650805a0803c350010c48022080e5850028f8800e809504001e080fa5b0001c080960803bb900181c80660c97b800a6080035f019f8c80120cf1f800a405993000280803a4b000e40809c080021d5e2918804a0802afb00758c807808018490149e4801e081af69000688808415fd40002408009c7154118803a080392901cdac80200803941000c1c801e03fcc800160803ec5001d34800c02c5a4005408001cd08004ff0134f5001408343bd00056c8016b6cf88002a080269b0005f4801e0800e5936ed78809e18fcf4017a08000e50107a880f60801d5d02f11c8132297ea8005808001e72241788528beb948005610e74c002e,
  0x8000d301728080300803d37067f208050081b6cb001b808066080061100a324801c08059bd01b06c802002d934008207b738000c0819b230008a08012080bed9004b548008080033d03a46c80280800593045f9c802a08036b9048f488212080dbb900014c818402c04c003608029690005d080080800061080018d0cb36100e40801529003868800a080b6b300765c806808013eb0025b4800a0800cb30f102080500866d7900004082d0019ee003ac080507700be38800e0801ab90b4f94800a024228001403ba500040080020b080035f00c391001e30927c0032080025102899080423fa12c00061a5c40000408003a10e371880f2080195b005dd481242afd44021012177c003608000b3120d8080080851f0002808bdaf300006080140805f5700072880a80228080004080010108001f3037f21005402a348000e0842d3700016c8012707b78003408000610b703083780a64a001e0080ef2f0001e0801228b4ec0084,
  0x5e885800c008009070028c8804e027cfc005c0808ac700071c803c036a240018b32ffc005406a71400102f331c001a08000e93b1f50802a09b187300001c80de08051b900790080760cc96c003816dc24007008530a100029480545197ec001a080007112dbf8803c042590000a08016e1002454806e0803fdd001180826e0800a4901c0a483180806c2b012504801e0cccd800800806fcd00fa48800608024dd004c648196080094984ed0080a80742500084080089f08074880a85b456800501e86a800ee04cb6c0068b8e7fc00304683dc000a0800d8108ae88801a0931e40042080024100e62080040800a933790c88042448fbc00142277dc00600ab98c002a0800ed50321f880b20800257215ebc80020816f2d00043081960800269033c2480500a003400ba4e0f500310080eb390059d081580810e1d000f2080a204208c00ee,
  0x1ce000018040cb0003208c04b7000074800c0806fb500049c80520e42100002080071f011fd4809a1ba728006e60c9ec007008000830800577030e9500d40295ac001e01a49800880800049171828801e1480bc00200800bb9288d0480580af83c022a1220f8031606d0bc01a00820bc100031c800a080204d0238c8800208000b384bdf4803a0800083032a908020087d4950000508096a1b904002a0803299000610800a132264000808090fd0013c480160800823192b4080240800ae503ffa8801e02c70c007201b3d8005c4f246000582351d00006080293f027084800e0ae1d8012a059a9c003208040bd001f908046080016f0bd18c802a089c7550000308014056ac8009c0a4e30b00001080483f674000340800f670b3f2880d8080120d26350881e02bd448039827000800b401ea70000c080215b0050c880042f35b00054,
  0x443cc00303d880c001008017cb2982b4803808002bd02231c805a08022e1025af88004080007f080019101ff2100601a9be0003008052b1001080828e0811da70005c4802608001c1012818808e157dac0030091fcd100003c801408000c508526480040800c4000e87b710000c4486a8001c08000a3080015107e001001a0b5c1c00820ef05800ce09c6e4f00001480725cdae8012a128a3c03f010000954912a480f80e15fc0004080089f00dbcc8006080acf7000b108032080c95300016480720a74e800760ce3c400023999b8001e0800e1d024d64801e080817d0032e0802a08028d5005b3480a67722c0002a080253d000e04833e092efff000010800608e48c0064027b94003e03dea000160801a2107d52c800c0803b45000b3480620801feb000748858c0800b8d276d80803003b2e0000e24e3a40004096f54002c081710d00016480420808ecf0021a08010,
  0x147dc800720800313019c5c80380801511076e448018082e1400246762f400662dd4e0002e0803127000e048050082a6af00040c8072082c153000200800a0b30040080031de40022ce839800061bc3e4005a022b7800da0800a4962150c816e080260500806883fa080119b008e2c8096080a7b90025988044080207d082ff08136badb3c000c080019906603c80aa1a3818001223ba54003a7b72c0009c08951790000a8802c08039fb01537080ba15c904007e080833500064080340dfc08000c1b36c0001e42600c007e08075a101222880440800043280100802e03f504005601d1c800d60b05bc0042080015b020f5880b60734bc016808bd9c009c0817a7d000544863cb7566c007c2d04d4001a7afbd000460800259163bfc801201ec00008a0bd6b4000e09c5655000010801003ca500032,
  0x4306f0004826f0600006080206501adc4803608441f5000068802215315c007208005cf193500805a0806bbd006dd48006a25ac000720800bfb0d8e4c8128080b5af000484826e08010a334aa30820c08000470800829043a7901080801e4f0043b8802e080730d0170dc803c020acc003215e0b000246dfd08003c17abb0001c0e8e48005c4df9e000340801ddb041838800c089ffa900006080564b5564000a9f042000260cb2cc01ea07d340005a19ab7401266783c0013e080060d080078d0032dd0026085cda70002c88022080d393000d2c809808001f300b7a4803a08000535bb87084261801740026081b811000238805a3be474008a080049d149150800a06104400720803865015c1880682c9618001808014330049b8803421eaf000680800ef90a3280802408002ab00bee8801e0cbcbc005a045b480102105b1400d83b9c2c008e,
  0x8048970011c882fe080011b0c02ac801a08006bb027e488058523158006608000df3b31fc80bc0805c510007dc8048080089b006dc480ee08000530372d8802a08037a3020f9480140803d210163dc803056560c000a08005e705d1f880361132a4004e08003f121066080020802443000fa4802a8e01d8001201b4e40048080036d120f44805406b68c00220806f53007b7880020707fc00220801e0b00a0e08032080568f0094dc8046080076d015150843a026764001e9860c0001208169e1000694803408000e9c8fe74801808001d301251c80120800abd696c60802a09ea6c0008049e74003c06ac04006a08004093de1508048080001f0a686080120800bc30361bc809c0800985036f8480b408787c01f40801b3b00d9c48006080b52d008f9880a2b165b4004c0801345010df4801408133810012bc8010080004f0800761053d0d0026464ca800ba080127902014c816c08000830800277164fad033c091bb1900003c8002,
  0x80959b00f7e480180f220c00100b0a54000c9fed6c004e08058d30026e880782dd458005a08021af02da8c801e6a17d80086cd26dc00780800955003314809a0800827028a5880d208000b5080033b09921d00ea080080f01b87081f4080b9a1003d5881f204766c03464ec4c80014042b9000465775e40014041d7c0034080b43d00021c8026080c08003c03217000460800eb700216c801438aa0c0054c5898400945ded3c005005d28c002a08005bf003f888028055d88006608009eb01125c803602f130001a19086401da0800fd9009008806012e588004c080006d04f8308098080008b276e00807608024dd00c7ec804a08c1d99000080807225ea9400461a517000a2a06f2c002620c480001028242000080d89b000303af9d0001602df9c001211a4e001bc0801307177a6882c0,
  0x8ce1830000308024056b98019e3d5f6c043e080055101e150800680f2bc001a08091f3000190800414fec8008602bcfc0022081d7eb000e588074cfd75000460a9fedf00000c802c080179f2176b48016043a4000a4036e6800040800ac1021e7080080800de70380e0803c931b38002a0727ac0070080067f003ec480142c8744007e08023d5033ef080048b345800c6100006b0540cc801a0801127022388803c051e30004c01c48803f60a868df00000c830e17a4d0026a264dfc002808001fd03374480744dfaac00400f80c4003e47c368001608005e700ad1c8002c558f80010080690b000438801e080092f00218480140805a9d00080c807008018070306fc80021395b000f608009ef003f5c805205ee00000279b5d4004208000bf08000e301af19007011362800323c605c001c089a4b700003c803c0800065053fac8014,
  0x80109104fa10808a3880bc000c08000a308001af06c1ed004a1a6ab0005e0800c61003054832001e9ac002e4b6138000e080090700db2c800c6b91bc0016080010f01ec188066291bf4001412435400060800871864d188052082939f00045c8014080067f06073c808a080033b112768840899bf9801980820281001798805208592af00009c80200801da512dccc800a0641a00024080024100985880360800a7f0026c48054064944001812d8e4000608005c9d61928803e08006d906d09c80821d503802240800fd3234c8080f0080088300a52080cc08025cf0007b8801208142870000dc8058080163900b91c801808013430c8fac80601aa024000c080020900efc480ae0803ba7007a70805a081f7ff000084801419c78c000a0806db1000720810a0801d2100d73c803c0549d4000a08031450021c0802c0923f8001c080041b00e850802005d010003a080004f169adc80300803e33006b1c8066,
  0x64914003e01e2f000a60800b1501af7c82be0809ce90007c88254aea940001e138b540160085d0010001a480021963c0001e05363c0016107748002c08005a703fe00801e985b8c0072080567500b0208034269538006c08028bd011a60802a080ca070005ac801e776b5000384245a0000c5f6a580066080013301885480226dd028006608058df003bc48162baaa2800420ea6b400200809737009c1480460800083864078839008001af08cd78807808327d3000588804a62cbfc000c080babf000adc801c08016a907f3ec803e01a3d80030664c58001608000890503348018080014bb7f8c48006080618b01fc2080202a90a0003008025ab00334080960801ef717bbdc801e080290502eb08808405873000120800bc3001d74801208024d70122488022b435f4004e01d53804ce2d31ec0044080085d74c7c480960233c80034,
  0x1456c4033a080082701827080800adad0000a08006c510e5048006028ad0003e04388c00480800b3f49243c801c0b8e0c000e08008f9002a70806c03c9680076637f2c003c08001d3d78fd4804e0801163003d088066080356f04f61480f8080094f018f1c80f408045f5000f0c80d26cff9000f20801b3118b9fc801ea4615000babaccdc000c1753c406900801915024c8c80de08002dd00ce0880061f86dc003a01c3f800066a9fa400723dc068000208001390210ac800408028670008048038949bac0016080048b25473080440881b2700002880280bda38000808fa08008e11493c00de080653901773080bc1c2208003c0800eb9352f008052080594d01797c808a08000b30e170880180802cff002658800e1007b4005e0f9cc0005006322000300808baf001540800a26d144003c080073700c1d4802a0800c5f0035a0805a,
  0x1c49d000566d7dc4008a08013bb048950800c08127c900011880180b1c28001e048d04001208016f900cf8880642442c00096584994002608025e100089880765719d400240800b232169b480420e9f70001813faa00038d471f0004e1585ac002e1d73a8006c08005930033608092087a04500003481d20800aa902449884022284a4001803126c003c02766c000e080122b03aab080040800871028ba880620813d9b00350c800a080128f10e2d0804e08054e9000cfc808608004498c97f8805a0800f6b0065b48048a9bfd4004208000d30eb640800c0801607000ab88106430914004a026a6800840800e711243008030034d6000100800829028080806008002c511b5c0801e1fbabc000c08003b3005184803e3885d0004612dc2c009603f9d800ea08001cd080032b00f87d00b00d1a1c02045bd77c00520801a2f000dc881fa,
  0x80229f03bd2881ae15ab9c002c08007570cae34804208001390b61a0802e6ccd14001829178c002a08000c17c3080801408002a52110d8807c085aa0004e08008270055bc80500800f0706d4e4829e0805a850002888008388088001c080029502796080480800ce303ec10808a0800f9500741c805602da30004c080317305c418800e17eb8c02c4086ef8d0000c48280031cd400ba0800805088020800e08011592c05e48076053688003e08064f1000b848012041ed8000401d43000960803a4b00057c801a0800071061c108084156e9800120f1b940016083ebd50000488006080f2f900036c803c9b4954001a04eb80002e0802beb059664800c6f5bd40062082c9b7000118803c08000a305ff50801e080b62900152c803c2ef0f4008e1cef0001c8619d70040a3ff0ec00a00508a400845189640032190750006416a268003c,
  0x7d2cc0028080003d09ed84800221ad20004e01f384004608030c701201880b60800d0301624480100c4dc4005c08ff8b700002c802e080da230001f8814008001371ecab8800c0801433002a80801651ad7c057810a774001603db4800c811d3080078080252701b728802e080006108000713663fd006c0cd5fc006608000ef2997a880302b8a98020c080001f08000891de5410030080179f001220801808009ad004bb08010022290001e035bec003208b00f3000050800402eb48000e0a5afc002402438c0090080aaef004c3c80660d5fe8003a08042070042b4801a0445f000721b08cc0108035cbc0436080114704d2b080a40802e070abb488006080621d002f448004051594007208000ef012e1080200801b73002710800a08335510003fc804a08027e309f2a8802808008230033d88030030fa8003008181f90001688036080c763000bac807e08002cf3831f081ac,
  0x80a6ff002158844a080319f000dfc8300094128700001c800c3aa354005208187b7001f988014080302305a520800a20fa24004e0b6670003001f650002408119cb0000d88038080032901c0e88036087b84005e0800419063ff080381c01c0000a080159b006c6c80064b8ca0001e26406c001e8200c800180800ce5002dd880380736b8004ed5f97c0034080052705123480180847f830001ec80260800481047948803a0cb55c00b408018eb0fa884805409862db00000c804408011a502c6248016080254b040c508018080045d1864e0804a0f7ec40030082d7730004c481360800035080004908214100c6080032901f8fc8678025fa4012008001c9337af4802406951c001a08013f90469588024080144d03d7c0803a09507c003672d860003e0d411c000608016b500d7c8802a265b2c00dc2a42240038080bef30011ec800c0800ab50608248018080006108005d10266cd0030,
  0x4b37a800a208003df0137cc80043bc244007e5ec95000a20808a85000c9c80780805777005c648084080f583001d94816408007373216bc8118089f21100003c802aa4eab800245e848001b80800e09001c90801e1446a4000c0809b6300049c808408055630311e4802408005153657ec804c0f4bcc001a027a600028080013900e9708098485960001008001d3689d00802c080dfc30002d880300eed18012608020770018bc804e080006b08001614c0f610208278010000c0cbf88003602e40400720803599018bb88092432e2c02c8ba41f401d011ecdc000a08003053aa8808038074bd0004008004a3007bf0801212402c00062d58e0003e0816a51001d9c8016078af8001a1afe9c0016080bf0b001f68800208033b900ac0c805219197000320800acf03038c80060800d130015408076082b5b50000e4800602323800380c0b9802a0,
  0x800a8b37e2dc84be0dd1a000b8080044303b370806eb53e4c005813563c00de021dc800de0269340006199ce000780810dc50013b0802c08022f700111880100802a13000d988032080538f00247c801e080001322b6b8802a3b7e5c015c0510f4004606edc0006e2f01d4000ad638f000320807d390061e4805e124bf0000808044db00aa60801608006fd00780c80247e7584004408005a703ad14803408008ad05ea4c801e039a80006e08098e30002bc804608003e5006c48802c804040001e0800083080021d267c5d004208003d104a600805808001910efd90800e082d5e70002ec81fe0800463048158801c080003b080010105910100120223a4011c0800c31001b14808a08013810034d082140800d850040c8833e05d0740006373120005204dae4002a095fdaf00001880241196a0000c0800a63dbd5a8802a08128d700015c80020801337009350801e0801e4d00262480ae,
  0x803d19002838802a0b1774002a080609d00978080420801f3900bf3480840800d0100774c801e072a38006c0800bdd208c2080482f7ab000d401aeb8001204063c001e08169ff0002f880540800a630095e0802e36bb2c00123d8de0001408001f708002f901cfa9002208040f90585b4801e49d4a80014023290004e0803a51003a84800a026160014a0802051001464803e077ef00046080601100a49480080c3fdc00720b0a10000403b7a800200800083021b38838e08004d52dc3b480360803b81042b4082c008000c701e440815008014bd0764e080e4080020b08004eb00a6d900520ee404009c02529c00180b50d4000e080667d01b410800c0801a050061588022801b940044020c0c004608053fb0306c080240800da307324880320805a17000f2c8126306158004e1bcc7c0004080045504908c80365c1dc8001808003d11064e8805c0804fa501d3f080fa,
  0x4193e4024c081154f000374802208004810cb010803e1b982c001008007738b04ac8018080d7a1000594813e0c3cd80014080024b083440861e080624b000d048028083203900009c80680829ce100023c802a09a92a5000010800608010af1fe974805a0800a99032f508016021fcc002a031a700054,
]

theorem S0 : RSFrame.seg 52999706000000 52999706998154 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500411155500114451514554541454551555555555555551410515555455455555155555514511415514415515455515555414554550451555555555555455555515554415555555555555551555515155511455455551551555555555414555515541515555414555540555550555555555514455455554555514055455555555555555555555455555554551554555545155455515515515455515554545515555515555415455555555554515554455555555555411551554455555554551554515555555451554551554555555555554551511515515515555515555551555551555415551555451555515554451455555555555555551555554555555551455555555555555555555455555555455555555555555555554554555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999705991808 0x0 D0 7710 = true := by decide +kernel

theorem F : RSFrame.finOK 52999706000000 52999707000000 52999706998154 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500411155500114451514554541454551555555555555551410515555455455555155555514511415514415515455515555414554550451555555555555455555515554415555555555555551555515155511455455551551555555555414555515541515555414555540555550555555555514455455554555514055455555555555555555555455555554551554555545155455515515515455515554545515555515555415455555555554515554455555555555411551554455555554551554515555555451554551554555555555554551511515515515555515555551555551555415551555451555515554451455555555555555551555554555555551455555555555555555555455555555455555555555555555554554555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999706 * 1000000 ≤ n → n < 52999707 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999706000000 52999705991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999706 <= b) (hhi : b < 52999707) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999706 52999707 RSData.cov b hb hlo hhi
