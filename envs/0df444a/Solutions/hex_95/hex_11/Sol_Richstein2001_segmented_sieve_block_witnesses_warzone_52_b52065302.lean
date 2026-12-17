-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065302
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:32.131174+00:00
-- url     : https://prove2.me/submissions/dbe26e1b-a65d-4fea-bd8d-791e0d76ecc4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065302. Every even n in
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
  0x21df4000a08000bf1d2b3080025011b400302e5eb400700f3b6400b60800905644480801e0802419002984801808008bd9e82a4806608000ad02d118800c08fcb000d00badb0001e035afc006c0262a4002a1000013199218805008003fb007c888072080044f008f6c8004080a64b0097bc801e0810a830007208042080078d00429cc03808000c10916f4803a0b1c78001808022f70dcf98800c01989007e80975e3700002080d208ea44900002c808e08000a7021de0802a080064d10b87c801208b7b8000e0c8c54001c08821410000cc8006a70cb800024e140c002208000c5080010d04e6010026035dd4007008000650262bc80442028f4000a080008b080020901ff39000c0363600030b35a400006087fb7900006c8014080e2c1001f0c8018b922dc009c0cea4c0036c5a218007088b588004a8e77740060081908500200c804208001b108001f30163011604,
  0x80064700fef4802a0819bfb0000a880360b532c00b6061d0000be109d3400840803637000d44800217b3e8000a02b524001e08273970001c8809003b5f800869d427c0078080156b101674801012aac40042521b68001e050de4005a0216a800a408001b15c0570802e080139d007974805001b074001808010a50acb8c825808001393ad31482fa080644900a0a081d40837f61000568801616a36400120def78002a08ea94006c29f8140036098190000808076b7005140807c0804b310270a880ae07833c003c080011b08003fd00d555001874943c000208002b30425c080360412240082081c0fd000b1081080800059080015d1425c1003e1e8524004e2b8968001c474870007a023054000c1375c400400252cc0036080bd670002e88060303588014c080170f02c7e0807c08008bf001d28860e0802195010bec8024,
  0x80008304f83080500800b89079450802ad49104000c02d19c009a0858f5b000030801408c5f8d0000688046ba93cc001a085d1450000888454020700000c080004f04759880269a294c000c03499c003a08356350001b0808408009f52f81e8801e080048101670480c2080ed590027c8824a080094d0023ac81c20802f090012f08038079040003408011d7006af880505430b800ba08015910e72bc800608000590f3e188004081681d0017d080200801cb708665080185bf4c0003a04a2bc0048abf83400e095975c000a081fda50008b8801871d04800622ec034009608071c300b428800c080059f0100d0804212d0940054080263b0b8654801208000ad0208a080d0dbf540005608012d100cdf480b808004c11d889c80ce119788006408008053e28c082ca14d1140194083c8c021cce747c003c0800191037ffc806c0800935020314802a0801e010148d880be,
  0x800067064dac80c0080166d0164ac803c080046300504c80d806c8940032183ef800a2080003508002a104a9fd010e0800551015ba880cc081fc190008e0800a0800aed0017948006033540003c0804505015a68801808017bf012df8801236f7440038080130d00f254804006d4c4003208001d30311608024894ae8001e15bdc400220805f2700139880ba13ef6c03ea0395d00036785f7c004e0801d5d052f38810e08001af031a6480980316fc001c0daa5403d20800355014fa0802008006df00896080061bc67c0078080056503a07c80100813aad00278480420801bd102c100800e0b7ac400240806971000334801846eab4003c0894dc000416d7cc00861411a000060800199080022d03049d00100801915001f5c801404679c008802bc8c006e042c20009a0819acf0003b4811657e440002e14d30c00f208cf0000480801387006b5080d0,
  0x8804b50000e88078080205f13e98880040808f23006c908078183d20010a11782c007008000672c9a8480c608011690224a0800e08881ff00001c803c080bc77000184803a0803b530352c8806c080094f011dc0810a424804007c08005810cf8f48036080f94f0001c8800808094090030e8804e080064102bb04843c0807357000624828208a81430000608030080003d0800419096e4100121c96d4004a09a1a8001829e748003c0800af160f3a0804208016f91b49ac804c01c05c00b68b0c78004c2678400038080181300a1b0803602734c001808023a702778480120857c11000050801e1144dc003a08116590002a080060bb974002604e4b8007808083d7002708802a08004270cda6c802208020e7043500804a080ee1900070c81388af7ac00ea089ee80264057b20005e0414cc012808011fb203bcc82280804f3f0017ec800a08008db0049b080b40802cad000dc8800c28c5f00006,
  0xd3f734022408014e7219fd4807c0801fff0058a4800808002c50135748174091944d00002c801008238b500009c80140801aad1ef3dc8022080033d637a8883440811d65000850800c0802513038108802223403c0026080952d00a13880068aadd40034080112700102c80547f692c009e08001f30d673080129ae584005408009c706f2a480043b76b4000605ca90003c08000b30232c88038080005302bb8880b2080c2530040d480b03fcae400180832a890000ec8160d19b74003c772914033e2f7ec000222314bc00ae083315100006083c00804fbb000ea08036080025f0139bc8038078b6c0010080e92d000b64803008016e510df7c805a1631100008080074b3ff200801e0802027001a2c80c0080024b0d6354802a03ef50001e0803b1b000964801c08f454001a3a0918000c032b90002a01dfd40066080003b08003ad056d7100f00887b0004c0811eff0006188008,
  0x6940801e20800683129e0c800a192480003c03832800384b1298003401dc700002095f6c00180fc7ac003c080038b080042d00e0b5002a0b76100018085e42d000100801e080326b00e674802e08008e12d43f880fc08021d70024f0807808690710001808060ba9cc0008603482c00d00801e4f06fb94809808380c002804f50c0008080109100a8ac8016080009d19ada880600802185038d7880e051fa8800d20d8664051a08009c7499e00800c08030010037c8806e08006f102321c802805940c0012080032b032538801ed0a22c006e080001f507c8080043c2748003802ea4800960815fa700021480180d53dc01fc080050994acdc80484cd8740008081a43d001874801804a474007c080145900968480240ebee4006e080af13000aa880a008001fd0478988114080025115dce08020cfc460001222e5fc0226080078d176b50805a,
  0x80077900dac4808c081ee090001e4801c08683090000cc805c0918fc90000348046072018000604590c002c0321c4009c083f54500060480dc0829acd000294819e0807dbd00172880800822031000a888016080159b0601ec802608bb8000100c8ee0000c307de800120fd014003c01ac94001a01ead8001e2cad64001e0ad600015c0239f8004c18ab30019a06b74401360e52f0017c8441c801cc080269f04ae808090080006508001376eb021004408002bd006d8881060807a110006e4804875de54006c0800a6139819c8006aebb9800186214c80012972804011ac2cd3000260963aed000014800c08006bb02fdf4800a4a75880002080047f01780c804e0806c770014d8808a01fc840070080004903fc8480300800a7b0027248020021ed4000a0800d87009750805c0800409004e0880ea39953c03a608699070000d880f0,
  0x80003508003a90b598d01ec050a54004e0800e2101e96081f402ee28012a0800f53004adc80021e0be0001208070ed0029ec801e08019a900f70080a0084bcef000240805a089fedd000024801a05d17800760800305011f4c803208021950c16a880100800be900166880500804133039fc880c4080594b02e8c0855a08016f70c3bfc800608001c908003ad00a78100340d05d8000c05b200003c080566b000888801e02cd54000808001e70acf24802e0814e1b0007e080549cf58800d40801ebb001210801c0310f8007a0c134c00f008afee300001c817a08017f303f5b0801e0804243000394801208000970381d0800a19ae74009e0813ddb000ce08004bb4f580024080025100729080182abfa0009601fd7c00120818c7f0013b0802008008332b0fd0805a0801b7f00469c80161949d000800803847000d1080e40800b1b00444880a00830b8f00007883a408001df00b420810c080013712a72880300800fb54d31788006,
  0x1c8564000608040610006f0802c08a77e9000098807c040f20030e08079010001dc801c08001010cc7bc807408012cd0019ac80420801faf04c12080120801e7101bc8c8052023838008a13da540002c070c0002802403000300800e592b60508062080063d2d2b34804008007f76d6e548176081a2190003e0802e080f77300044480181361c4001408045a300329c813827b3d4003c0802ce100feec80220800137baba0080363238440056080092b009d88811253757c0002080019901a54081a4087f4ff000028843005f74800660802a73011a3c800e081b451000ad08016080001f080003d13ac7d002a080062f00315080c0080018d2f63708014144e080030406748005a3c1f6c020e02c478003e08009593f7bf480220800abd12d1b8801e0801337000c3c8006080032909a0b080440801297001da8802e5733b400380f9e5c019055f5b4002a89b518007a1b15040100,
  0x73a0e800026b0a1c00460710e80110c1cdf800be281cc4008a739d58002c675010006a10926c002c08043ed01782480460c1e18000e51b3e40138080013300d87c83000818613002764805222a538031e758a0c0018323e1400200804dc900032c802e080003b96d20080320b048c00280802fa50a547480a21512a8004808005d501108880261d0ffc00e408007550ca864802a2ec810000ab576640020080d1570006dc80049439bc00244069a4000e0814c750000d08034032a7800c008009770073988026039ecc0016080319f0329d080c008559000500800fb50074508226080132d0aef6c8008afb91c00160ec268008c0802b13033dd081ea0812d9d0001bc8036080587301089080a434c378004e04306c00fa1ad2b801d6080f04f0021d4801c0800dfd0035f480240801e49002d9c8018,
  0x3e0b0003a08000b508001250413ad0152080094d00320880b4080160710157080040800aab325e48800603b07c000e04bc40008a0c2ccc001c08038c9000b3480a208fbb0001e080075724741c82605daacc00600807a27001024800a08006df00426080069253ec00da143e6001420805c090051cc831a2e91c8004608092b900264c803c08039a7000aa480309e259c0056080259f004478804c08050350309c0803c0399d800bc080244d000bf0800c08022f7070f18801c0800199009300809e0801fe101facc800a8c66d000540800e270142388068c2f5280024180000710000135c513140040803e650102a8800c0801c3d04a01080120805fe300408c806005ff04006818ca3c001008010fd04d2d4808a0acdb800da023e9c01440800905001d84822e30b1d0030429c3880272080036d080051500afb5003470cdac00380808e63000b148052382818001227f0b4001e,
  0x8806e10000b880ee08152d70015e480080926faf000014806c16f9b4003608025cf004c588028080016f029898827808550e5000188802808005fb60e4a8801e0801afb04281c80421d1ca8001e080017510dcf48036c99c60002606d6040060080044f00697480e80ac9a4008401e624001a080201d0064b880188eef38003c08010bb007ca080c6080062f00b66c812403833401340491ec000c08017330dc694801c0806073000b7c8014080071f0e7cd4804e370a9000100800251007b3080500571d0002e06c69c00020803bad00281080460805975000f0c804e4fe9a8000208134c30000c480640836e7b00006c80c00800581004cd4813415abf404540801763025044805408028ed02b20c8006193ea8003e025d54002e08011c30091e080240803cdf002c58803c0bade002240807e2f000c98800c03074000040808851000678800c07aee000081093100090,
  0x1bf3c000e01b8200042080014b010474801e0d69a00082080018d34e62480d407781c028c0801ff305ce7480fc2143ec000e0802f4b029ac8800c08ad927000050803c08009a9177398806614930c0046080144d005b20808008005fba57ee0819e020494014431a4dc01ba41b248002c019e70002208026530070148092046e98003c2a90d000040805f7b001938803605433c009c08914d50000cc800208000671d98408040927cc0001e0805c0500e34c8008425ef4008417977c000a0800161080024b0923b9001a193ffc008e035b6800300800c5b0e7c48831a020dc4005e10d3b800960801ca502dbdc804a080026b015bc8803a08000a70fa44c80080c4a74004c08004693f8bd4808c1e2e9c042a0839b3300069080a408bd661000068803a3eda2c000608054b3019098804232d66c0012033c0000080803d2d0203f08054,
  0x4be20006a080277302e37480141d70f400520818431001ec080600800617016500800c087618008a080357703893480420c4a70003208019a90212cc801e0a31e3b00001080400800bb9761a90800e088eba1000044803a080132d3b98e0811a08179290005948134080020908002f903eecd401e0a6298000c080050b5530f0803a5a713400a80812940024082fe970000cc817c213064003c97b16c005410b604000c0800295518f24800c080008308000e54274b5003a08137fb0009d8801e08002ab00fa1480028adb280094080011b0b5680804e074544006608000ad08000c116c7b900780803a4b00b1a88188026ee8037c08015910066608116080094d009ff480466bd0a8007808021f109cfd880121bb034002a1da000001e36744c001a0a2e19d00001080780800fad10f3a081ba08024df007ecc809009c06c00240800cb500b3c4800208190f30004c08064080094902b068806c08001c901f8608012,
  0x80d9a90007e0800e5921b4000a0856a3d00003080200800095080028d0273d10004080fdf300019880080800c41026b78805a0800af3067654800c0ca2ac0028080214f00078c80f808101ab0005ec80160802a6d0034208024080007f09f0d8804408110c90002b080bec5973c02b408026dd00bd4c80120808a7700eab8802a0ef7f4005a3299c000162d354c00c80807b5f0002a480780bc4a4001c0811b2100012c804408002cf00685480180800f251422d4801c0810e7f001cd48044a76e8400c005c0bc014e081510f00325881b208088a500a7b48066080195100183881a20854f350000fc800c08458a700003c800ed9b5600010ad1600001804c230004e080a0d90009b4801a0801ee30c910080240de9880172586a0401ac351b0c011e0804e95012cc08360085338d00018080802d7580001e080428300053c8036080263501e5d88004041a90001a08077050003dc8018080df990002fc8006,
  0x377a34003c0800e570b035c80100c0fcc007a08000250800607085341001c0801949021fd8804a080037100a6c4800c5059640022346c9800a40819f39000e30801208019a3003d048030607edc0016319f200054080012508007370188e9006808021130093b8803c085b9cf0000d080c06422b000160d0adc009e087675700002882a00800c2f0bb4d881684d88f8011e080026500857480688bd4ec007e080220f06aeb080240622580006083818b00062c807014799c00020811c23000908802e080007f1ae884805442441c003c254f6400145a15bc000a0801f75019a4080500806cfd01cc60800605044c00ca2f190002e20802c93006b1c806832593c0090086740f000094802e085a30b00009080540802ec1000768800e1afef4003032eaec00a09113c4008446a784049208016eb0013e08002180000d72d084800608ba86b000050803004d7500088,
  0x8005170045708024025fb8001e0454c4007e08fe5e10000108154405bb80006162f24007a0800fb5009638803c100490000c08002930a0ee8801205cd7c001634e828000608017c90374c4801e080006504db20801408018ad012fe8804e03e234006626e99001926423d4037899bd1c032a08000b50800115083ab9005a4d54cc000a0466e0008008021d7021860803407b6d800300c17b80002080801d0008d48016080003d08004cf044a19001a05197c000a080187d1574a080183d665000080800067053020810e08000979b28148046080244d01f608800e30ebc4000a0801fe700076880420800f9500210c802a084cb7f000030805008717b300013080786df82000701014c0002403d7e802ac082c74900006080180801d750231f0832408bd8802e212c21c005a01a6d000860800581003e74801805e1bc0046081c6c7000228800e,
  0x17a0c8006a02508c041608299990000c88076086c7f100018c806e081b4d30002c08046080138b11b6bc80c80902d40010039b7c001e080017508001cf0141490026026a1400580800e3b02342480aa03b5d8032a080247f0006a480b408030230806ec800a0800f4d0083b8803c07daf0002c081e50b0003c88010088e74500007880260844d6700014c804008007db06f624803e0b52d0006ab44c2c000e05468000100802777079fe08048080009508000b30203d100748bd48800480804ce70006b8839a08177d30018cc81140800f6b38ddec8006080002b0e48108018081c5850008408036082df1300098484b008001c146db2c805608058bd009818801e0800959006db480180754dc003408007cf95e314800811ec64001e0861403000218801206f5a4000408001a309fec480320800a6331fe0880360732f40046367ce000a41b9f98000c08003550272c080100790e000020801a930013cc8096,
  0x6cf84c003008024410c9c0c8062275908047a3bf8f4021002f34401900806b1100606c80300805a5b02583c80200803a3100137c801003c48c002408008a510710c810805dbf400025611480064150bd000300804681010470800c1a1a08002c08006cd00e0c0800a0802b4f00389480b001ff04000a0800a7b0befc880300801a051426088056081dd3d001b0480a8080eb6f0001348060080561501472c808e09d80000020280ac000c02482c00300896ed700003480a608023090041b8837208072d90003fc80363170e8040208079f3001824803208000b508003a9021e81001c0250980084bee240003e246614002a1c02d000060827ae10001cc801c1f7acc001a08048e5002938806a0809d97003714801408095750002e4801208657e9000088800c027740001e08013f9003e44800c151f7c006a3387d8005c08001b70adf20805a02a0940012,
  0x802e250180d480820800eb1001cb080d224b49c00b408007c3028bfc80800674e400cc0818e9b0012f4801e188e10019801bd60026e08019310046748150d341cc0096080044f4170a88012075ec4001a02a5e0006013bfa00040c4f6e00012081776100078c8186081c289000090803215bfec0024037a6c002a080b9e7003f70807c0828b0b0000d880680d28680042080015b080021d00bce500042dca2c000c08000473d4c1c800e7bc448007c51b7f000200802fe7027a10801e67d3ec000c080220905545c842008001cf1be4bc814a0800c5f04e83881ea08000f115e2d4809c055c5c000601bb70000235dc9400520805243000ee8801a2b161400160887a030001088056080b33f001d5c80340807edf0019148002081b353000130801c184bd8003e080e37d0004948066acac900096080bf7b000fbc8058c6975c009841327c001c,
  0x8010930017088024080aee90038e08226090b3ad00003c812e08174fb00182881fc0805cd70012c081ce07305c00ba0800af100f1b0802a08001e70800233007b85002a01d5680008080d4690001188012dbe2fc002a2b8e0000461c82ac00a4080063d00561480765406c0008c08002cf23f468802a03d4a4000408024d9002334804a03dd68001e080121f0036d480160dac10008c04077800e41973b00282bf070402b2082f59100006882344fb9a000ae080046303317c801648ed7800123ca31400080483dc004008085eb000234804e08000c705ec08800626ae64000c08002c507838480142051840028080215b05b5cc801208018b314bed8800c17a39000180801da700d14080383b9b1000284e408000c80f93d0001c082532b0005e8804808019b102a46880120872995000024803658ac88000621981c00060208800026,
  0xdfb2400260809e5100090880724b3c2c007603a368003c08005bf007530805c0989f8004608006d319f2548096080fe4b0007e080300800ffb000f00803215af54005409c523b00001c805a080103d0fee4080d62d5e5c007408000b52250048072080389901866881f6447384001408537c10000648018024ba40088023dfc004408012730866fc804c423c3c02a2042d90004c195b2802de084392d00049480880801cf3002c3480084aeaec007e0802c41016a20803608547210000d480100801613088614801807b39c00a2080017517a7208008095fc79000010801008038ff003810803e3f208c00580800f4d0237b480020803463002440805e0800a396130bc8060080c1150003fc80840938299000024801e750180002608011c301246c800408034970155dc806808bb3d9000034804808c3d4008e1b6c30010436f2f8004606e46c002608000c708000e906c6110054,
  0x800b1b00be4080820621cc000646773000201c56100004083d5bb000108809231ca5400160c5fe800782253d80050b7c628003c08001390b71f0805808001850286e080367dfc7c001e6a9818001a0802665000f1484620308c001ce080108701b04c837ed023f8002a642ae4000a0800e59085d4080b6080408705798c801c08000dfd9c7f4805a08024cd001338808a0800199a28d9c800c3c1b6c0014153cf40004080013d028e5480061c1100001e02b49400720511e00012b8f3ec000608053ff0005d0801839d08000024fc2040010080035b02dbf4806c0800a57013dac802a080199915b490802c0802753062f18815a12ed3c00aa082f975000410800419a958001a0d8cd40096080124703a7c881d808036610339d8818617733c01220805917000ea8800c080326f0014b080820800acf06f63c807208006530071288282,
  0x80032bbf15c4807e449a00015e0801ad5003784818c0802881004e34800a09b898002a2d114c0012080009d08000a7024ea1000c0801c3d005ce8804e1c724400360800125026880805008005c94c92a0806c0801faf002a28813610176c0224083829f0003d482f80eeb2400028ef520001619ab5c006ebf99c8002e7fc9d40020021574006c080063dbb9dec80160801591130338808408001af0491d0803608059d1000444800608a378009205b2ac00b803036c0014080470500091c801c10000671066148044b87be400de080005304c300809464d8680020080137b030f58804c08098b100030080383848b001c601fbfc002a0801a7d00249080e0b4a810040008002590610b0803c0934c8000c080009703dc2080360801c330021cc800e08019790046a8802a08009c70206fc820a02f870021a0801d3f0390e4801e08001e7080080f008701000e3f32740012,
  0x8130c10039f080324db34c002e08246a90008108002080074500544c80dc0805435001f2c800e08003550213c88102b04aac0016080348b0054a8805a0804c7f000a44801a080003d278800802a02120c002813efb40200080036d08003a1004f3d003a08030a9000be8805a08122270009e4802a8f1de00078080022d08003f500ec71003c080189b06f76880c808018fd0a6148802e080018500981c802a08072f5000288802a08043f90374348074080061f00698c8058080091d12e21480c00800d1f7bbb8c81ec0800277080028103252d004808038a7014afc800e080187f002e58803403a3e000140800bdd001a18801208018b9032fbc805a080a651001060802a080340f016684802a0800ffd003038801208000e301677482ca473480006008001cd08001f701b441029e01ed5c005c0806449004da4803ab35c6800023f2d2c002a080055d021b0080101c96200072084861900036c804402d5d400160803d73007488805a08954830000cc80c8081c28f00011c8004,
  0x1f5880016854ea40030080136d003b1c8020080078d33241c803408001bb189954806208002bd015d6080e41acfd8011a7f0e2c001208000971c0780801608013af004e0c80123f7a10002a080003b03d02c802a080004f0800059030c4900421e81cc00480b4e4c000c08000df0686c48096088e36d000030804435d248026a080102b01383481ba080001399f66080120804d29013c8c801e080074500f600800c08000a708000df04a3590014080085d6269c0801208011d100c64c80d608008230046b0805008018e510481080460809ac70027b48066617aa8009c08008150102c08032081fc1f000604800402237400240800a49002f1c805c0d3eec002e08139bd0007c8810e0801271000f6c82a20800a7b06f5a8808a08008270054c4800a0800e870188d0800e08174010004ac806a25e18000bc08047bf0147b881c818ee18015003d298012608025310b9984801e0800f950026b0800613cb1c00520805d410291608078,
  0x800a8b001b9c80960801a3f0014d0800ea42774005a080071f00964080780838a430000d080be9c2e5c0002080c57500055080360804177030874804608001910377e8801a336c4c007c084742f0002dc827c080049d00ad348174089ebc017a08004093b17f8803063c91800200804b0b001c4880785fa5c8005408002958a03a0801c390b8800aa080e557001e04800c320434001208c8d800303d1198001e0806c5b017e94805a374998008417db00007808003fd00ca10810683c634017a0800b03005d3080aa76a7a40012218798000c08014d5001280800a01bb4c00380653140048afbe3c000a0801093003408800e08003732ae3448312139d6801f80b7c38002e2c4f84001e01cc5000360801609008cf4803008012b9387bf48006335c5800500a4a589000008811a080114747b094802808007eb0026ac803e08228950003888240,
  0x8198190002d080c00800e170abb10800608255e3000774800608005090069188054080059905589080a20800463019f8c8036080560f002be0801408007bb0b0168801c09b70000140928e8000a16c374027c08026cb00090c83e40420840050080047f0800593006cf5001e02bd98002408030df04d260803a0801f01007fa480360800a310030008002081317b001e4c80060800049080010f15b99100041d7408002c0803f370006b08024080079f4dbb9880cc0806c8f000a108036944af4006002e444004c08047cb002244813e07f8300038027500000c0806d7b0031d8803c09529000180808fab0020c0803036aee0010c01a47802764bf4ec01b0925d64015e032240006022d60000184aa110004893d9c000100b3a60002c0800ddb3cf47880243e648000cc034a38003a02685c0038082ca1d000454802e0891187000108824e08006b90121948028,
  0x804e67009e848066080624b000290800a083592d00009c8044080b26900017c807272c190002e080017f00e8bc8026023068008835dee8004408014b100395080acb0d7f80038b2e5a8000c052330002808052090303c08132080004f08000e918642d00f028bccc00201139ec007208003290368d8804e08003f101db0481aa0804625002678819e0800d2d055a5c80e208055630023b8836c3ac35000141283480058082a191000108806c068a6000122488a40036080035f004710800c0801ec506bdd8801e08004cd049fa48006080155f02d690811c08005290102c88012046814002a0803a8706e2c080180800d0f002d10805a080366d04ced480249ba2cc007c2e1484012601f0b0001e0817d730005948038080b9a700912480420219e001f25013340120080017502b0ac827012fd4c003606bbd0000abbe2dc000205b798005408015970022f08010,
  0x24660000608003552c469c800e363cf8007801b6b8006c080032b0979108058080042582d3408030b8f9e000240281e80042080003d33fe64c260080406d011f1480d8080010103b4048010022c2c0084081014b0002c48020a5df64005e080003d11ac00808608001190fae6484c20804d2700c71080820800dc92743a4816a085ffa10001288024025910001e05f52400280c1f8c001e1c7718000c7309b0001408002391e43a88016083c1690001ec804801e6e40024083d24002008048b9030184801c0804751000744802c02bfe4005808ae607000024801a0bb8d00214080042702311880360802b6d000d148008133e34001601d34000062a5544000c0817eaf000204800c08289cf0009cc8042080260507bc008036080027710f7c48014080397d02deb4800a3536b8060c045fc0000c033fd80018bac468001e0806e4500321c8020,
  0x8007730071e081de0800b93658b0c8002080bb09002020803a0b48dc005c0c78b2b000004803c92d4e400602125dc002208fe380032080123723453c823e0807a5f00088880660800679092a54805a9d87080008269a88000cb54ff000400800ceb002af08008034f60026e8bffa40026085ba2d000098800c08010b100b5a0804e06a33400700863de70000248012019bc0001a091fafb00001c80b80808dad000d8c8024458a3c01c80ff50400aa080b8bd007c30802e1561d4007a080023906eb60804608000c508001b71c92b5010a08012bf00130082a4080bfa100028880aa21826c004e0805d170012c8800a1c01640038407ecc000c030c64026a08051490080c880960800c890025c48144080039706733c802e53a1c8004804e0480020080403f013528805808000fb080013701939901b808003590160a8800a08037d50012fc801808009a3405c8480123013b00048,
  0x414bc00ea092251f00001080280fd0e0001e509694001a080009d1f5f50801e1778b4005a0800641002b00804613911c007e0801a2f128838803608080ff001d7c804282d0e8019a08038350070e4806c08008e12926b48142080477d012b88813a081bc85000ecc804646ae08003008001c100dc3880500aa5c77000008838a0e288c008219caa00042ccb22c0024075abc004a08080db0018808018accf30004c08060df0002b881ca930b6c00060804577031e6880340800fe90013b0801e080040913e17480264c70f800100800aab8116c8808a3cca2c009c0800bb70829d4801a58f9480010080028700dbd880300d5858001a08007c9002df4806a0801615000f0080c64b987c003808005110cca94801c0ed0cc0198080a805003ad4827042cc9c00a40642a40052020df00068080082705e0008042092824008a01a6780024,
  0x8000f1ca67f88208089f28005402cee000200964f2d00002080cc080d873000d5880460803c43000ccc82c60800a8b01cc1080160800ad9010554802c08005571340a48028080acf100090c80545481e40024080b4e300474c80560800ef9001180800a0800a9702afe4801e5111700008026f6000d616140c00800801b2f003994804603b08800fe080195b081d24801008e1ac0032080064d00a258802a08187c30024ac804238909001380803a3102f9e0800a081da0d000a8c80081301fc002e080011b9052208030085210f0000c080c0081c5c70000c081160ed3ec001608618e30000d8809008001d303820880546acc200038884110054a14e10400440815aeb000e748016080024b008628801416154000063383cc00ba0bda40000408004930075488072083e6170004bc8006082c359000228808404ca400048080025910683080020802be700182c804604f3e0024e,
  0x80025908ebd480960c8c30040e14a7cc034e0800c110bc7f88004080181300f570800208003d100409c801608001e73c0f60803c080003b0a07e880a8024b58006e08014b109d15c80e432db54002e1c96680042a09d1c00320801f850009b08012080079d0c12d48010080103f206c4c8060080089b01881c8090080010f016074802404e8f400022a40c0001c08181510003488018030a080062081c2a300029c802a0e2ac000cc02fc9800280a2d3800242df810004208030bf083d9c8020086e1410000d481b41cdea4045024740400967a617800500815c0d000358812008689b700002880b8328ed80006404bec00680806317000394800601f9a0006c081c0370000f8802e0801021430194801208036d10016c8802608006cdafe13c803a447498000c0805a11002a30803c08002e7bbde38803203efe4009601af68006c0812d9d0009d0821c,
  0x80946700ff4882ca0800b15021684820c15517400ba08316790000f8801608327d70003fc80aa198908001c01d580001a496a6c0040cf24e40036087e137000060805c080a60d000608802204c56c000e08013f305f8a8803c19a830001c08000a701d53880125c9de4003e08121730025a8806408000ef14f55080d402c8e80138080004308000c7193b69006a966fcc006208f7800036080008908001f302b2050034081caff00009c80b0ad9f44002894974c02d008009a315c4bc812008005c9079b0c801e080a4ef003c60801e080b48b0005c480f60800e3500586880320800a130b350c803008f785b00004c806a080cf610003608014026e2800ac0800097371d60803e0b6824030c0497ec00c40807853019c8c8024be3f2c0012bbd568002a080097704020c801403a33c000408f84400020801b6500c170801edb577c00ca6be740003007fda00032,
  0x43328400420e2530008c02373800dc08006f716b5a081f430a858006a087e86900005480ea01a610003c08018c700a60880560b5e2c003c021eec000408036af004b8480320801a93032f688006293bf40208080004318b21480e608008a539bae080782561f0000402e5d800420806f650017dc801a0802527000b90801e07e02c005ac3c4400046080100f03960c81da83a300040a096af40042080079d07c8c880062fb87c003419f4ac00060801b7f00b8f8805408045050153c0813421da18004022eb58004e0b619c000608002654a715080560802da908b91c803607b7d8002829dd680068022ef8001608058d5007f748056080d925003520801e3befac003446137c006c0801a69033d748066080634f0121c88122133a24002a080233303ecc08082024d5c00080802a73002ee480ee08000bf080037102ba7101bc,
  0x2aef1c03120807d8f0002e88092a5309400640803d3f001404801e02d360001e08000e9011c1c802639bfc800060803347091f9c801808003b32b880c80c60800265080037301f8b1004808a2e6b000040800c080312d00056880063abc0400120800e3b0614d8805a0802e3f07ad3480400800d2b04b1ec80120812b570005a080620801253007e3480400801e2b03bea48024080975d00315c819208004d50031b085180800ce353e4c0829a080089f00251c80640b4fb4003609f5b8002c080245f0050808004128628000c2c1360004401f2f8001208859a90000648046157f98002602cd6400360800dd36adf50811a080188f00354480100801231002814804407985c002a0805dd302b340805205bb9c0048080031d0ba06c802c0801e4d006a2480429160f0001c1170180006080191b001794802a06b238004e02eca4000259ee58000a08011c501b06c823409a67400e4,
  0xa9651300000c801a37a46800540900cff0000108148099a2003c801b01000dc08027b905974881b21ed03c01ec080f02b003404805855287c003003cc6c0048080006d1c1ebc8060081d70b000084802a080a765000bb8802c08004cd00df90801003db30008c080aea700a348803c08003fd015c2080220801139027a5c80360801cb70c19b080020be42400300800cbb006014808e2f751000200801ab1010eb0839619427c003408001330437348026080010f14f2d080c008047b1006050800a08075250049a4800208068170010288130026ec8000601fbcc006c08010a5012774804208324d1000210800e0804ee900fb5c811e080033700f0a8800c09f9c000121d2ac4002a08aa8c7000078805a080649f000294801407ed4c005a0814b7b001d3881e00ca8c8005e4589ac0006025e90002c603458000a1f290c010e215a180024085bfeb0001e082fa,
  0x1c10c0006408019791a98f881dc08003298b7b4081aa0806df7013b34800408d2f25000024801e08020c50072a8802408000f11d982080304413000044048e68014208136fd00273c804e083dc2b00025880c8066e18034c080181d02739080240801e01099c78804a0847f400a6080118301c81880120800373012204800e01f148000c0d16900042997514007808002a500a21c803605f8900028032b80003208053db00575c8064080a0df0011dc80324c11d0000a0816c3700009c801a0800c2f41eda8801c53aab0004212b81400bc0804633000a1c82742a680401da0802cff0022f882f40847b2d0000f08002351e44004c172224000e0d1cf801ba080b573000594801402b59400120804a87003e68802a080119b003a9c801801ac140004c398f4001e60f7b000063a692c0002184de000460808fe1000474805008010870ee9948034,
  0x69bef8013402b5700022080fa5b0001bc802408003b921e1fc807208005cb1391a080a4058a78000402e23000c8052ac000667e5c2400066ec198002a2e6714001c08085cd001914803c0d3734007a0801837002690800a0805471000f9c800608051350007b0809c08011e7004b1880680807a27003788807808008a5bd4af88036091704f000044803008003a9007ae48066080223905224081a217d0cc000c080ff0700123c80140db674001c1e1914000804133c0118081714300015c82c001d5fc03eea41b580038080081500371880240877daf000050809a1de80c007884ad3400060806fe3001680801801fa10001a080092500350c8036080095f001eb0801e74b4fc0028080035500540c80f0284d3c003604e078001e77d36c000608000c5328a10800e0a20dc003c080699700043c80a0d6e8940032080075103d73880cc,
  0x3bd220000a7106ac007e1a8f5001e60801ee3002e1482888c54f400da04a9c0001e0800a9707b64c80460800061101148800208176270002848042237370000a8e101c0020080013708004450162c5004008006f70800745002bed001808006a1015b7c80380800bf545d5ac801808077ef00433480820cd33800b6038a2c030407f2e4009616a5680038022a08001e3c07840006d81b500024080006b03333880e408001b108001bb00f2e104140803607000bc8801c0800049080006715978100301ea26000cc150f78003813662800400801e25002c28807a084908b00007480367619380046081a9750021cc800c08028db000dd48036c90dc8001408000135d80008082080020b0224c4803608d0045000030800208025ab000ba480047de6d4001208000c701236080060802cb700051c80320804e3500c550801803dac001900e75a002b89dc59000560801fff00208c8346,
  0x8015f701a4b4803c08074fb00459c806e1314b0002805d0c000541d8ba8004a07c414002804e1d4001a0b7380002e08007e1006c0c800e2abbb800180246b8002a0a54c4003a08001372c18d0800608777910000cc801831d844002c08048cd0007b4803a080080f278f58803c080306706315080bc08b058000c080073700460080821cee04003281c748024625a62402800807dad00042c807835b1c400a8ca121400020c21f8001e080b31d00bbcc800a97f75800e608065a500ca7c82ce08000fb0924f080140809221000208800c080c34f009e9080160c17ac0050080187d06c70480280800e6b006a8c801e06f1c800bc0800c0b14260080ba54aa8c000a080011905bdb880180b8818012808079cf00071880c4cb91f0010a083f2db0002e4801608008f90547b0807807df400026080b9d100a1a481ea080edc50032a08020,
  0x82f61700005480840807ed3007ecc8018080264b01bad4805403ea24001e042468000e01add4002a085ac5500005880940557100030a115d0002a05ddec005c08c152900002c803a0cc03000500321b001d208000d302837483c2af0a78003a08008ef03401480140802b6d0013e4804802c86c00160800b110f489080c8037a8000340800f6b1a6d48806cd0f740020a089015b000054812208056ff008a28804c080033b008d90800e6d8f0400286ee314001a0a7990009a04e54c00625c2438001c080001f080008b3e4181002a01c53c00c6051360000eccd19c001e0b94280024123400005a12dcfc001c08035170429cc802008004935141548012d5e410002e08dfa41000054810208023ef0315908182080094306a97c82080800067027ffc82d62a16500236168064006608004c101dde880125f14dc0028,
  0x805e31000e44805a0ae64570000088090168d78000c0a2ad000700e2d70002a0a10cf700000c80da056a880394080059514b560803618dd7c00a8082d35f000384801e1cafe8000e080062f00246480e40825c4002a08017091789d080c4080424302ccb881520be672b00000481f815acdc00dc01d2ec000ccdffa4001e08010b12ee8b8801848943800020800fef00fe9c801e080229f000e38801c789360004202507400060836d5b0000f08026080d9eb000814801008943b5000054803c26d74400064edc20004a0800985005d1480040827af9000174803e0807cdb0004d880580801a03153918800c0537000036080036d005a54800e08013ed0014088510d16ff8012cba7a0000ea1029ec00040800e9b08718c817c08000e5080024105f63d00baa8a258002a070e7c000a184c5000200b393000884b1200000638ecd40018,
  0x8000d3080035f02de9100ac08008a5027588807a081d1bb000c5c81d40f82b4035e314fa0001401f11800160800599002d9c80a408009e3012d3c802e029b68006c0829e150001b0801408010a300cfc8806a08000b508000d3046ac5013a6093a000d01c9bc0001413445800040809841001c50802c080017522ff1880160806b27000bf48044062edc000c07b41c000a0801ca301d7188054029490003628f4ac002007f97c00126f03a000847dd818003c080258d00d66081b60ffcf400100835d400ba080789700186080ae3de4bc021c0800eed1457dc82fc081d50300110c80c408064c700a59c80420827cf500034880e64b1aa4001603a2900044b6a2d80058080002b08002bd070cc90048080074b21d24880020801a1701805c802401b2fc00f4080004f0380ac816405f89c0024556544004608029230184c8803c082542f0000c08030157da00002,
  0x8010b1002e70804208011c3010364801008212a100039c8012430548004406964003d84b2c9001d2080028d00918c8062c2c6380022050ae40012080f3730003c08054a6e588003c08000c10226e0816208006d9003e0480e60800755004ff0804c06d5a8000602e824018608018b90010e08026080d4f900031480042d534c000226fde8001cd34850006e0801da70201a480120800517004b5080300801c8b00137080460800f9536fe7c80920800fd90025c080c41f4d48028a0801a03063574805808004b10167f4807208006a1007b30805c0f7ef803ba080003d0a81fc80ba08036310054d080b4028dd8002808006b91c8c18800804004800520f62dc0008046e14008a0800e4b008b60803a080187d024ec4800c01ebf4000e0b705800468736cc004e08001df04db50800604130400540361740050080010180e2bc80a06d48140056,
  0x26f8c005e9186f0018e02b17400180803ebf004aa480ee080018d080023300c0d9005a08180550000e4804eaff66800d408184f300031080603b9210004c2e5618000878b4f8002a69bd64002202fc70005ad69f74002008c88c900008c81060800c117d1f3080d4080021d188cc8829a080353300512c80120802b69000b50802a030ee40058080037302dcb48054271044000602a048000c0800071043800807808013d9009e70808a080d50d00186c803208008ad036fe8804208009ef0ed8e4801c08000c708003df02fc35005a08000b5187ae8825a0eb60c027c459944018a0820c110001f8800e094aceb00001c806408006c50076bc8018046b24001a08054710057a0801063a20000240801ce119ae388066042e34001e0806ef30002108074107c9800885110680032047bb4009a0800aab0df56080189f8970009e0800d8d00d44480a20801cf302da3080f0,
  0x53db40056037dc0004008000131016408018080566b003bd080d8b8992000440801a2f00ac788490080040701f428829c08001c90097008048095fb000580cc840000e080092391ae54800a08016a90011108210080015d323d90801e14e7f4001e0805e9f0172c88020080f18d0005a8801008063770005588018080928000208040670025cc80240807033006e3c801e0801e1702e360803402872800920800851001d4480b83bd9e4026008001a309f7548016080139f1138f8800208004d50169c4802208048cd000390803c3883980104080092b009c1081d808006410e718080b6080618700ff34800a08018c7002400802008001d3966bc080222f5a340038099de4001c0800c5f00f6fc83f808006fd0030f480160801c2d02bae8803c0371400018080062b00651080600814099000870801e0802f41000834800ebd0b98003c08001a3212480809a08001eb081dec801e1fb57000241d99b8000e,
  0x8000bf080033d067a7101a6054f4400c67fb77800700348a8001205a65400180800fad00621c802c1d8c34002e049fb00044122558000a0713940044223904009a080010108b9f88074accf100034081157f0006d8800c0ada3000c808006110643008010205260002a592b2400260801aad1f1e40802808003350211b080860800815008234801808130c10001dc80880bde7c00500801df5002c5480f6030548010218781405fe0803dcf012018801a0800515a2dc7c8022080026b0b8b608030080023970bfc0804e0ee704000e08ead8000a0801b05042abc806608000df4145e8807e081c30f000384800e8183b000a008038dd00939080620804db30233b48024082188f000304808408002d7143ad480480800f5900c9348048080609d00040c801e08019b11ba360805e78381c0006037a58002635f044002e0223b0000e08035bf000dc48034,
  0x800061024a3880b4847050020414587800a414bc600012c8a08c00280816307000b7c801808009d9003fcc80300a7f640012082f917000078805c080014b78acc0806c080141b03ac28802a0885d4003c080265903d64c800a1340b8000212e6ec0090080481302537c807c0a545c00128e8ca8003e080d4830004fc804806266c0094464cdc0620080328d00503c820a08063d9003440800a080061f55e12c808c1f321c002402daf4000a0e7be80014126e900028458040001a08072e3001f2480060800061035c008054080f265000178806a0805d310015cc80320800043080008360a7210046476a6c00140971ac300001480044d2c8c00240809665006b948072162348001a0801583035584809a08003010076508050080055d00781080281187a0014a08011450011ac800608001a59ad940800e080428501457c813008080a50064bc811c02ca2c03be,
  0x801241047264801c08006cd002a0c801a0854da90000d080f60808d370044e4807c08038a700126c807208018df010218807a0802ee70009bc802208004b109b1308014084bae5000218800614810c006a0807d4500052880020b1b6c00460822b6d0000a881fa0817aeb000afc800408001a30088ec804e10eb40012298605c001608041bf0283508056067dd4003c049a4402140800095043314827e0800167492518801008030fd038f28802408000610a68608066c45ccc00141a76a400dc0816ae300042c802a080042703f4e08078072c30008008028bd000f7080340800cbb04c6688032080030101bfec8006181f780052080006508001250e79e500020806023002a1080600800745005c30803a1407cc0086080475d01c4f0800a17229c0080080108500448480ae080035b00c28080240815a990010b8800a080042d04b5dc80140801e0101da4c800408f31c00c608688d9000228847639a6b4028e8525600004,
  0x8000f100f028800c081c60f00016080427a67bc01ba081011100589883920800925001c3c808a08029a1064790802a084b9e900011c806a09f94800c009dae8010e0801181008f1c800808027370051a4801c0805567014f7c8054080017f01a574804e0f2b20002062c920000c080307d01c348800602290c0018081876f0003f4807c0800101024864811a0800dfd0853e0805008008a501a2c080a2080011502bd84813c089431b0000fc84ac2b8de40018080048b0cf2e4806a05b458001408001150800805010281000a087634b0000e4804e685b900042080f0cb0006b480200811f5100053c8046080014b75288081d608000ad23215c802a080122b001880801e05bd0c000ca23ca4001e1d4950000a16fd0400120800db7045978803c33f0c001c8080004907e150809608001c901095c80688eea34001c0b6ea4018604b0f0006e0810729001874815403780c0246080150b0107a08002,
  0x25aa80003002d620005a08025e10dcff480ac080014b0d4544802059cd1c00780860eab0000c4805808005b3006b1c808608a146d000098802208267e50003cc803695cb980042080a79500642c80240800da3002f348008080013908006490156ad008e08001f30364808042080709100030c81ec01ed2c000208002a5005fe0801c0804973024fa88024078360003c08020b90101e8800e0806ff1019b948046208680008c080006d080009d63f1a900ac0b1c9000cc0235f801ec080010d6a7ca081b61b7a3401e60800c11a04aa8808a02d54c0006da63280018081a251000498800c0801ec7001b00800e10090c003c0801ae300a52c8096080cd93004640805a0516640096080015d00d120802e080010d0189b4c0a4046de4008402509400183631b40010080683f000d5c803e0801645003f0880b208000a30239c480501188d4006461137c001408004431d5c5480120808963001ab0800c,
  0x6ede8002208000ef011b1480240800647ad6ed4803e0807e6b000680810c0800a8b001c98803c1cabb0002608024cd0139b4809c08016c30037e4805e0801b4703bfd080240ae7c800420817071000b7c8002080042d062c60802808002590931508014552488012a04e1ec021e01cf58007614256c030602d7e001f43a4ba8002e08007ed0066e4800808007570126048042056fc8009a0afc1400665006b8003008018d9000eb8800c080009703273080482973000008080032b06de70803a0828ccd00027c801406d8d4000a080029300c2408038243fd0005a373934004e0800af3002680802a0806aa3000bec80100800cbb14472c806e080094f013010803c2d79b80022020c7c00560802507006b088064080013d0a410085e408020e302067881e0aa9938000c0803c530186a0801602b71c001401aef4000c0805a170030dc807611de580044,
  0x335478008a0800329009324807808002ef15c0e480540825b050003b4801a043bb800220398f4004208134d7000f90802008003b305e1f080fc6106b801d2080043f003a44802a080115904e2a0808408052270003a880020809fc1001474801e528298001e135b84005a0800bf5082538804c0800edb00177081224e52dc00b80802f81000ccc817c3399940382603a20005a0800493012a8c800609bca0001e0825b770001d48018080046300429c800208091db000a90807808003a1005980801208005cf0d6b94800c02de0c000603e5580022094dc4001e080142109ff78803808083a70051b8801e0227cc020a08009591bee18810608fc7c000608000c106c660808405a198030224e11400de019c7800220801d390282548002080017b1d47f0805208001c10934d4800c080f01d00303c806077e49400440d151c00220800167c8d288801202970c006e,
  0xa3ea580018080016f05cc08803608014210290e4805e0800f431276808012080146b000fb4802c02462c003c01f804003a34aa18001a257b9c0024080009720c9bc801c0801fbb00885c8014093b6c008208009c700b6288254080019103e51080de08001cf08005db007bd5021c080644300fa3c827a080023908003fd012b590012032d6c003c0800ffd08d18c800c047ea40050452fe40004026dfc005405b6d40032080033b0045408010080028300b160805602554c00040bbb240018080266f01d4e480d8020d6c002408000490561cc80a40662cc0144302da401744e88f400c40fde6c008608105830003b8805a142b74005a2069f00058080161b007560802a080176303881480ba4ffd5801700822ccf00047880960612bc00fa0a8858000e060074013c7ccee40054083806f00018c81b8057fd4003408085a300024c8006,
  0x9114570000508028080644f00bb80802608029c300096480180815451000224806403102c003e09674000be0aac64010208000672ae4c0818e08035410590ec804e0663f8027a080075100231c8026084a5800400802fab0008b8806c08f7900026abadec003a1070d0004a06092c004e0800293110300813008004ff59c160811408001cd03e7d88008080d29d00186880c00800acf099fe8804e0800061030f74802e08000670adb50800808002bd01762080062c044c00420806e33018f70801c08034690005e8806e080175d13da7c804c0319740038080dc930001ac804008009fd0b38d4825808135d7003ccc803208011050034a08036020dec001c0803f790589bc84e002345400c04d06ac01bc080844f005b5c800e0800dff002c7880180800e7d0b513880a0a6bbb800020800b9301459c80461800011248c28806208da54500001c800607dba8002a080006d077d44806c4b8dbc002a,
  0x8217ab001050800e0800bc300359c80fa0801ca308ac60802a08000490b6db4806608003d7036180808c0a8dc17000008807607a094011c2ae62c02b64818a80330080113907ec7880680800b8d003938800c08005bf010db0800c08003730066e8801c50ab40003204ccfc004e020740004204285400463792300026080577d00581c808e8679d80036082b6df00014480865f7250000605bab4001e0806f0d00051880480b55b800d0080078bae3858803c0800a9f3cdda08018083953b000210800803b1a0001808014b7014bf08010080014ba48350807a06f1ac00a6031c500162d976c4038c080061700eefc816cd3d7840080388e9400b2080d591000d9880da08005cf030bcc8018083a27900004c800c09c99f100001c80060800089062e30807057579000c802e000002e08003770de29480060800a392470f880a407151000880690c00038,
  0x3344f0019808001eb4e5b608012080dd8900043c811a0ce3380052d5015c00e6080db730001a880340a563000121e03cc004e08614dd0000f0803609573c00721538a000480456f00008080009d08001af018b8100960222d400fc0777a4009408010870480248006100818009c5d2cd000e00800f31003710806a06e604010e7946400020080556700310080c608006550a18c480160b30b802960800c070160f4817a05e98800b4cb75c0008a0802e3f013d4480225785f800c22513e4000c0800ec308ca14803c4aa6dc000408088370002c480360b2920000c0842961000258800265b78400342c1d14003c0c4974001e5e2a9800620816e9b000b14800a08001190104d0813408003010dc168805255877400120800b1501842080140800d790010b881900829d350007f8800ca1b5c0002658af5c0022,
  0x1000061acd8b0805a3dc53c001232ad6802f037f6a8004202a10c0028af6374000201a7e000c4080008302e09880c008007270026e88008080038b14f068800a08020ff005acc81aa08008e90e36a080240800fad01dad8803c125ca0003e083c8bf0002cc80660805d670007488006081ce050005b4803c08007130731cc80700801a350008c48044081a23d00094c8058080b53f0011c4806808010794038a482940801349001b64819608018d724604880ec1b3e0002e002cc40007a080f7bd0046fc800a0801b9d05b0c8804808ad38003cc116d00042070d6400780808f9900111c80b467af3401080d21ec0050a82e3c001c08000b303198c801a0804897000788804208018670e8fc4803602c63800a00800a6319b348808c0800443003d708084080ced70006b8800a5428ec00ae082d1fd0006d8812c080042d1a562080ba080009d08000df1200850062080303701ef08812408000490800071032fa10188,
  0x29ee98007008f3d3d000018802408000710800295029c71006e02a4f401600801517074e44816e0802a1302485882ae2afa8400a0186ccc002c03a3c4000a020f7000060800b4734692c801a08063410036b080120807e91008984811e8976300008081eeb10005e0808408015f7025748804608f44dd000024807e78d6b000b6080c54003a0269d0008417c1d800ce02d34c016801db1c002e08000c7031620801a08001911a1044802201f45800240800bcf03ab60803e080335f000d4c80b2065b80004808d2289000030802a080120d00c4ec8056080146f0022108094080044900748880d40800e6b717e608012081b7db00193480f608236ad000ad0816e08096350002bc81ce080188500432880520801933020e74818008009e300570c80ea080006b0c0720800608002bd011ed480060800c7300dff8801e080004908000e9286c15002608002ab005380802a08003ad08003f500511d007208001a301bcc8804608001612e53e48006,
  0x80006107b440800683dbec00ae0a737f9000008819008010f30036a880440802011077830807c172ff8019a391a8c01cc76719c00d808012730fc6fc804e080100f00912080022ed61400160812a2d0009308006080008b03a9ec816a08003371e6e5080c616a50401c81d1074006408017f30b32bc8008081895b00020c80640ca0ec0024080135702d7a4803629c5e0001408212330008788012300000547296480362e847800300802861000e08816808007092ab248828608003350091a480a20aca580062080043f064c9c8022080010701ab2080da080a2f70020e48022080038f030d3880240bc520000e15352c00420802ce1005f008012b9476400ca08023d500160880180800bb7012a0880440800977006d708238080006506b3a081d009d180000408005038e76888014af26d0002e086f0430001bc803808007b500b5cc8016080005308edb8802608a85350000648004080003508001a5216a8d0026,
  0x8034e101a304806c0823e0900030c8002051460056ada802400900bab140028282fb4000c080091d00309c809008013bb001f8c812e08000c79260a882100adfa270000088006080add1008b1c80360808405008e10805e1636ec006c0800b51007ecc800e08009a9008f0080100556e0000e03ef9c004c080259704a66480080853b250001248010080012504cf8c8044157eec00286515dc004e0802513003228804808005c902a138801e2e6dac03680accdc007e01eeb0002808009f52446e0800203e4dc00ca080538300127880240809fe5005dc080540871db5000048804208006a11613f4808045083c01120914d00278087fd9300008080c419d59800148955d0004e4bd294001008100c100039c8080c97cac004808012af3816148042080151f2cd80081300a6920000829e97000d00f04b000182efd400036080ba7f0018b4804a,
  0x80033b01ce1c80180806ebf000e0c80120526d800480813c1b000db8809a0f98c400327c007000241656b80022023a54000608115250004c88086080048100868c8010d53dbc002c080069d00bce480340802d4d002e2c801e08002e30800305024271002c4164b800a8086394700003885e80804c930208d881d40801a8700f770800608000e9018ae4803602bda8003c3d5b20001c0801b590ae858806c085e037000210801e0800d2d0036fc8038584344004690e0b8001261d40c00420800b1100207080063e633400320806db7009d0080ae0802cdb00cc8c802408038cf008954807e08017c90073a0800408e6c1b000018801203203400240cbe8c00600801aad15540c80060256200030080072704944080064ffa1c002c08048b90013fc803473bf5400140802ea30059ec8040058bcc0072068298000c0808735006f90800c105e580008080048b00b4c88016,
  0xab8e6000c0080280d0231e080b408080ab0002f88084591350009c24be4800c406a2f00060080071fb2ef3080a8080103900fa20807a080123100116c800408000fb33e01c803c0c28ec001a08003b98150d880040aedb0006c4809780024080c73100027080181454a0009c070668007a764e7c0048080044f028fcc8114996ba40016081198d0000f0800853d440000404a988000c3f13200024080037708004fd004d590012191eec0072080028d0079b0806ca3edc80002080002b354a3c81ea08001bb03942080440822e830003e8869c080157f071da08034483c180012080c1cd00015c8012075b70000e080062b182a5c801808002f9006a648042080b713000160801c01a778003008d4fb1000078803c0800bcb01dd30806c081fcd500019880548f3670004e72d74c00080bc254002208000470800167048ea100086664d000a8052400002a,
  0x16c668007e0806b5700693c802c33677c00189be3fc002808004e169f33c802a0800fa3113cd0800c0803e2f01b408801edafba4001e08001d30579c0800cce893800122a447c001a0800101023cb0804c32e00800e40801aab033c9080060800449003f9c804a080c2770001f08030084cc9f000410800c0ac45ab000008803c2a9e60000a080a855000c0c81b6080001d65f9a0835a08013190012e480ae08023ad0006f0840edb18fc000208000676cff50801e08005570ba7f48024079cb4001008107d10031d48014446cd400420807e61000460802a0807bc700086c80280800337192054806601bed00012669f3c006608001150162008032080cc91001d8c800601b2b0001e080330700c74c8022080079d00ebb08026080c72d00740c80340801fff0bcb5c800e01ccc0006608008ef001acc803a025500005608049e700037c811808002e708004cf00da1d0032080188f001b4083e804fb900068,
  0x21f58002e0800175080026900b78500a208179e3000288804e6089ac00140303f4003008004bd020204801e0803d7b006a48800408007ed0257a080020813fdb000a248024080024b1dcf54800c09d8ec001208000c70800623024d89001e05bdec00780bdb3c03ca0800c3100e26881da15f99c01f20804f09000480803802d3b0000c08000b502096880840809053003ad0804c6595980002090139500001480180800dbd00679480902a47e400dc082d98b0000fc800c080166d00e664803037d3ac000c38bb0c0044080032b0087bc801808a1ca100003480341daf84001214c628008c046f60003c0907de3000038800c080035b0067108024994eb8000c0fde5000f0080041b1c3b7084c209ee78500001482340800985019afc80e412fa1c001008119ad000f84801e6f4980002a0800c4174403c803015c3b4003e08002391224b080de0526f4004608001610a6a588048,
  0x8030bf00478880020803d3301a5cc809008007c900cfdc8078080076d5ec114809c27c16c00940800acf00204c82a002097c033c080109d001434802a08001a3068ad8804a08006f100ca0c803c73f2040006080689f008890802a08018550b8bbc802a0810a6f00063880ee081985900011480920800e6b001b688034080007f08001070468c1003602e86c001a08008bf002620801e0821fe900058c80a8647ee401323a02d0006a0804e910182048002061348000a0a45b1500000c8038080c4f100031c802808015bb03ae0c803e1c5ef80040144f780036697aac0024ac23cc001a2040e0000a08018d10053ac808a0808b0900157883a834fba800080800c0704e388809c31c420016c08035bd0198a88114080635f0011a0816e06375c006201e7c00042301c9c00280584dc001472fb0c0060081ab4300199c80121f3ee0002408005a703627880885eef180050,
  0x80218500fac8800801e44800404f306800064f76f4004a1b3e48005819165800200800dd3449398803a1d69c4004e080002b7043e880ae08002e3009f0c803c06540c001a0801367008a4080ac0800fe93eb54880d43e6240013c080057708f44881800653b802d81b9ec80004080021d0d035080180910e0052e080039701e72c800e0800fa305009880480f92180016083907f0001748002b48d38003617914c00221eed18001a30c09400040a30a40026080017b0eba50805808136f90000c0800c080363b00bdd880261a36ec007c02778c00300bc30400301023e400020800b3f2cf06080ae080abaf00424481320800449004ba0807818565000c63cdf3c015017239c01d2080055d0a0e608026080e2fd000584800408007e1004644806647a3000012080049d0287f4801205c148004808062fb0053288060,
  0xc2b794005a0800233080052700d369001405b81000120800a8b033c14803408d41400f2080e2030010a0815c036cb8001c08008db1ad7b0805a0c48e40098551d4c00700801ab9001ca48224246ea400360823a0b000ef8801008020890445988026082f840052080065301bbe8802c08031db03eb308046069ccc0036080094d2f2188803c080cfa9000120803c02e6980194080057702768080c008000a306eb008184389f58007a0801a6b133234804c0808461000384800c08018eb0539f480c6034f08003208be1cb000014801c0800fd9002a0c806608009ef01446080180cdc50000638cafc000809a4cc00be08752a50000a8808430e850006e08024430137cc82ec0503dc000608013f30efa30800808000c11259c0802a084150100011c80e4be67bc0198746ddc03b40803b450008b4806631ed4000046f63d800142cf570003cd2ac880010,
  0x5d1c8001a080086908fadc80646ed92400604d987400de2128e004f8048ed000180800029080017f09a2c100cc0867553000048801a0800a1f002da4802a08001070800151078fa100160800ffb1e10448008080058f06b31480480bf8b4007608023270f16f8800808017e901b208801809c9c9f000008804209acac003608349d30000b88016082c8c900027c801e095092b000030803808074b7017f2080580804d6500363080740800049059198803c61bf50006408000fb56c3e880bc08009e304d4b0806ad66f5c0014080854b0095b480243215d401540800a930048fc8014080049308e9fc8202817cc801b20c280402da0804229001260802602db54008201d1f000ae072bf4001a2b660000460f198c003e563728000a08156d700015c82b408740d700003480060834dcb000050800a08005a708046c804417882c001087195c000e08ffa8009c18a0a0015a,
  0x35f4600098954850009c02f648007c08283df0000c0806802239001ae7cb54c018c0616a401763188b000480543800034080074f0a81988020080026542dc88803a081bf1300089480120801e0b04f740803c080015133dd58811c0808041000d90801c89c8c80002021c7c004e0818d801fea314f4034604d85000660a4b6b300000c80080800125080020b0bb0950028080134f004d9480180800b1100e154803009d05c0002ac519000720806c9700034c80101d08ec000e0804fdb00053080de080286100abf4811208005ab49d5b081b208016bd0ec92c80ac16d58c00f2081c0d50000d0801c0804207004c688030080059f04447880205a273800040983d0000e7b71bc005416c06400640ad16c000608011630285d8800e02c404001c100018504f95c8068080040703b0b480180800f2901306482da0407d0002008031f7001450801c,
  0x8001019ad678807008248800480800bdd002a188020806818001208073f301301c801201b1c00144170ed800cc0e34a000220800199080030100dd1d0012c1dfb8002a08004bd09c02480120800821005640804e02a054000e13ac48000a0cb9c400780803ab70017c4800608d50650000188024080119b1db530806014a870017c07bd18000c0802065001a2080a808011050254908066080049300594482a625b72800040802ab90109b0803608001cd036fb480180800fe91ad30c803002ab34002a08012fd0059a082460800cb33b77148024139b9c0026100001108000d354e001011808425d500015080ba080195b004d7c818e0820bab0002c080066c70f4003608063e90031a8801c08000c147e7d08048080006b080013d31c8010050080023900c02080940801f7b090498804a080da3f0002ec803c080098f0a11dc800608077030006e08030dafa400136080198104fb6c807e0801cb5003288813a21cbbc0022,
  0x808eb100a524807e9023e8000e0f272c003a02e33800360a0923d00000c8042549e5800144bff50000c08008dd003d28804e0804ac300035c803a02a43800f2a8a5340124080a8e5004f14807a01d8d800c408000bf01ab80805a6bd294026442fa8c04d405be6c003608023a7003db08038080018500ff80800c0803cf1002a08801e180001349198480660800cb3016d20800c085248700009880100640c8006c2cb8f0002a080039713007480265a8bf0001808003a913c78080580801a2d0046508014023d98001207b56c0052080008902f3a08030044b800066080007104dd3c805408037a300b76c801209e8981000018800806e52800580a7a48005c8921f0003082bbf0001e080008308000c1028db50024021cc4001e08025f90a38b08030080496d02cf3080760826c33000a14807873f80c008c0800449004ed4837e080438b00c7008324,
  0x5c98e0009808054e9000d1080dc08001a500a608802c0825ac9000160801e68570c03a20801e4f0142a08034080d9ff0019c8805c5c164000300808893000e60801c08127bd0001c880b0129608003c0825bd300047080280807a1b00120080182c7a50001e134e8c00180803f3b0005048020080006d080012543528d00220800a1f00396080b008004e1066980801e706ab40004756654000e0924e0002e96d6a40054097265500000c8476080006720e010801008067c1007e90803208004fd06971c803a9ea798000e7e0bfc006606137000a006e6700014a30dc80064080018500d92080e60a711c01d208008330101d080f80803e23000ac081740800a21012c28808202a1d400140801e2f00fbcc81200801e0b061204800475d0ec0332082fe97000500803062d4600010026b800012153474003e0801345006460800604522c00540802bfd00ab94801c,
  0x28b2580024080a907000240802462f238005009b0d800040c9ed0001803c8a0003e35b15401200800d3f1982e4804c0800959941c648218085a8cb00002c802e080006108000ad03ffc10048080023902c6708056082b70900025484c80813d930016fc80ac643efc00380847fed00008c801e08036bb0018b0802808003e58611e0802c09d2f55000008801c0206d0002a6d9d1c001ea46b8000800d8980000a19d76c00b403bdcc008408005fb08007e1002bed0012080404301396880780803c43015be8801a12a72c000a056b2000481288b00036a15e2400ae02e578002c045230001201f66c001e080c109002e90803a08173d50000fc802001d204001e054560005a0cbe9400cc10b46c006a080074f003480805408002ef00a4b8800608018552639dc81042835d4002208000472f4d8080e07465c001965e1814017a,
  0x804451007a0880400819d9b0002e8804209c5f4001e20dac80096073adc00ae080035b034fb0845e21e324000a121aa0000801d470000c57dd08006a3b412c000608008f51b4578815c03d6e00038080241705d8f08034083b419000528802c521830011890edc000fe0802ea50573ac803c080061f00deec815008053ab0003048012080249b009598801c080004f22b4b0804e07863c0072080877700d7108024080456101c968801808021e5000828801401d350006408117d1001818800817a638004e0804e7900d27482ac04ce0404f2080a56d00b080800ace84c4001808008db00ab0c800c080009708364c8012080033b537900806e022e1c0034082bebb0001bc8068b27ad4002254f79800480e25a800c219110400160c0eb8004808005b30aa7d880200803749000c8880901157f8003677c21c001c0800337004bb48066,
  0x9d6033000018803e09331e9000034814808174ef00015c86240378240132080002f1059f0805c080013908005a7010dc90016080044f026e8c80420800d551a092880320805fe7000bcc8066026c98001274c87c001c2d7614000c5986d400320801f67009b00803a080686901ecfc801e080004708001af1d061100200e8df000186269e000181952900078080ac9d0020c0800a0811db500024c80381672ac00220277380014080028d008450802a0a95ec0036081e34f00029080960e788403c402105400ec080051500bbf48024083c51d000154803a02c4a8001e0802b310008dc8002026d68003cc98330002a8b2c2c006c08018130404d480d0a4ad2c003e08274270008988028080006d19e948804808006a30031c8803e0388f400ba0834fc3000398800c08007515645e080c0cd556001500607c0013608000a7031ca4802084094c001c0e23740032,
  0x8008158594d080060b1234002c4d3314004c0800a496f5c1c805ab16360006e080ca730051ac801808010c1065d8c805e08001b161f36880240805713003210805c075f5800b808008ef0286f880740803653005c808022059f340114400d9400140e8a440016080ed5b000e40806208162c5000154801c082310d000114801a08007e10048708072726c5c00840c0f94002a091b817000010867e080b629004ea4801208001f306c0d08010027c30004a5ed23400100b175c004815dc2c001408053db00fadc80940cdc14000c080009d08000ad13608d00c60800e8f1cdcb880f05be588002408f802d00003080680800779032560800c0800551018218802a081a5eb000a9c801008005a7017bd480500ad12c0040a506fc004e0800943007968800c080625300048080060800be9004764802a0beaa0000c08000fb080038b0117a9000c08013ed0fd3b080620801f5100119c800a08002cf1394b88078,
  0x56e7f0002227b52c01d008033730004ac810201a6f80004720ea0002414935800ae08022210015b4805604493000220909b73000024809e080254b042cd0801e08023ad00823480f63c6d1800d81be1e800780546b8033069cc88002208003fd7b66fc806c0802f8300192c801208005110d8a68803c1464f0002008007ed0241f0804c4711f8000c08000a70af14080140804bb500ee48805e6dd0640018d403ac003808732a7000044824a080006d0800293090fd900500f471802563d66a400542e2984002a081387d000120801a3a9d8c00542112dc0022019bc000560b5d2c002208bf6d7000030800672a29c0008282be40006081553f000bf8800634d81c010c02d414045208a9ac30000208022133fd4008008115ff000104804008002f908f7fc806e714ec00042086d4d700008c80180807d8d00029c805e,
  0x80017f08001f3028d11006808002391ee660804831e890002a108ee4006a0800b3f74b45881be1b7874000471ec14001e31c4880074086232f00004080060800bc3004a9c801e1000017645d48803c08072ef00050080ae0801aab06a18481200801cf311f9d483400801391105fb480569d8fc8001208006fd0030a4809a108c60001208141d30006cc807a18408800de0802acd014cd48064080667d007614801e08040a9008f2880420817c95002904804a08004c10123508010033bd0001408256010002a880520802659009294805a08a5641000030806c08137e300250880320790040238080c6550015fc801a0808a77013270803a308b1400120f0ca80044080112d00f070803c0f5d680034080118345cf9081160804fcf020114826e026e08002a09c5d4b00000c8062085995d0000508004080078d00b1488068081cd99000098800408523570000308060095067900003080a2080bd5900477c8008083d3b70000748006,
  0x80fe4b005d9c80980800c2f00bf54800a080016f06b760800e9bc71c009c1d18d40048c5fe34008a08003470049e8800a07560c003c079734001809bd37900000c8060080015d34bf8482e86f1eb4022a0bb80800240803d970028408030c11720000c08000ad08003d102d7b900062231840012103dc800ae0800c07002a7480667fdef000ccb46f88013614564400fc08defdd00003c80a474c7a40042080cce9007648814e045b94004e13d4f00006082fb3d000234803208623650000808054081a23f000cb880160803491012fb480323daf48004c0800151065e5081fe080046900533481da0800529974700802c1d295800965c0a8c000c080139d001b1c804e0801ddb005788804208030b9002a5c83d00800a85398ba48066a940b8007e080094f00c41480020807c490004d88072080341902a0d4800a080311901ae20806c0802dd3003c488008087d5030000288004,
  0x37404c0026096476700001080360802c9f00ae94802a227410003a080017b00d8b4800208031b100d1c88006080581500689c8016080303b05ed40800c0804897000e288014352d800010080368b009ba0803c0800f170a66f880480804ecd0003d8809c080035f073560800c1bdb180032080cc230034e480120823819000e8080224402d4000808011a501106c80340274bc0020081f5e3000164802208001a30f5940800c0803ca700106880540800593050b80804219fa6400020801337382fa8802810a028000859dd78003a189a8c00360918ea70000188096080477d01284c81e202ab180172023ea400c87ae8dc04a42369540034082061700093c81b65297b80002080299b0915ac80282f7234000623cd780032552c74000a080009d3a43a0803208076db003afc804608002bd07c290800808009f71edea080220801c5500c1bc804e080006b08000959b7a8100026515cc004c,
  0x205a80004e081f3a9001574800408013192e578c80080c8e9c002a08002e3080038b00867902aa09e844028e085862b000048802c043f9000480a526000400922e0003e9c2d04005a08012bf008ed08012290204006606658000283b05b0002a098359b00000c80d2080146f001728800807d258002808016152a1548801408046270355708004080079d00ab7880bc0803143002150803a020ea400020816343001c1880120801357007ae4837e0a1128036c080289700064080ca182e5c00d808051470040bc8020080036d559c04800c080cac3000f74805208003e50f28808024203028007a5f464c001e081479d0010e8801c08008ef01e4b08080d8cad0000608439d500004c802e080002966e92880140800bcb0503c0802234278c00300806fbb000234805008020c500277c80ba080118324d8c88010100008bc3568880bca5971001b002f15000040800859398d788606,
  0x80042500fa20808c0d2b78002403818000d008328c100012080481b30f0000834fcc0013001afa0000c0800065066fd8806c0800f0d06ad70800214af5c0072080094f3b35d880520800fa11acf3480080801549005fbc8018088947900004c801e3041d8000604a47c00480802a8b000974803a78121800c208355e700034c803a080007108c46080e40847c350001c8801ea1f12401c4adb114005e0803983004158802608022750dab7c8012051dd800fc29957000060803dab01b89c80a2080214902c7e08040081ec5f0002a0818676c3ec0224080011908003350701a5435208003d104a838802036f0f800060815af10009c4801ca744ec0084256944001e0800371040ce0801e0800dbd001a7c804e0805cdd0022f88032198314005a080259700527081600991b000800728b000600800293a98b50807e08006a10b84848054080017f0343548004080229d0110c48002,
  0x8cb09403c402f43c0048050424002a080016108003d7015b89003c080552700a9e0802408000c755ed68807808004c1056a78816408009c70200e0800a08de68500006c804e08008e9195270802a0800a9f51fe7c80300a4c35b00000c807405581c00780886a7300011c805e080102b018e58806008010c103e988803c08003471c77f0800e0893f7f0000ac801e98b2f8004208056890007fc800606bd0800460554940030081ac33000e94806648603000fe04bd9c0040b7a92c024e01d1b802a4080fd9f0038d080240801f4906a6688032081785100149c80280c7adc000e080233309b968805e080004910b7148026080120d0019f080580bc82000980800a57cc3df080cc08dda37000058806008000590e157880700adb68000c846720000e080586f004e0480ac10494c004e08002d718a530804802634000540800985602da8802c0807aa1000ec0801608018ad0023dc859608001f7008f488004,
  0x80f0f7005ec0801005e0200036207c24000c112d640018080671f0002ac807805e1c400060808fd50065d0803008126ef000b10803e08005bf03071c8130315294002a08018df000d208002080518f009d54807e068c2000540cda1800a207e7f400c60989c80282080045d00862c81e408001d308003c7026cc5002408331f9000084800e0800db73e9a288016c7c98c006697aac0027e0c324400ee0877a310000d880d8080064102671880300802ec300f138800ca6fec0009256cda40004021fe4000608000950eb758800e08086750009d480420800c310c03c8800c080ed790002b0801211a6d4008e0805347000990803c95b18800780800bb904ea08802601f70c00540800aab06e6d4806411e8fc001a0800805d5f95880b808001b7009dc88014093be0004e080550700ef0c800602d8c8005208025930008ac80aa0e5880017408006f1002218802a,
  0x8040db000594801a2fd98800c608002ab08002cf03ffdd002805b584002c1d6e84006008002ef092a74804802371c028e080352d000ef88190080094f2e0cf880a40634900028080006b08000c7a348e1001e080092b002eec803c0e9fc4014405d1d400920800089178a00804808003f104b9b0800c06a078001c0800971010860803e2c2654008a080136700cc10803a080d1e3005de4800202bb88001c0807663019ce0804a08009f560a85c81fe0802b99003770817e08020e3079f1480420c7650000c0800119080013309874900260bd844001c0803be100093c834a08029c30022608076080383300fd8c800203ba1000ac0803c1f004c988012080a295004344806608011c30383588272080c3a70008a480460734b8001421cfb000666ab29c00a212ecc000240808d910028b880160806bbf00038480120803ae105a558804a0811237000d04801c08000fb1f622482d80d68140006a750600030,
  0x80e327000af4804c4ac4e400ae08adc8002a08002ef043e54803c0842c400bc094d44002e1f7c8800120801ff30bc8748050155e4c004cb9559c000e040ed000c40800305da3ad880f60572ac00cc080232f003d8c814a08016c3063750848c3c952801280809fe500b9688036b77a54000c080795700d2048006544778002a1ac8ac001c08000b508000e91198ed00480800199079bcc809208050710008788004080106903ed9080028d8654002412b1dc00120801807160520800a080142119974c80541e192c001e405dc8001a081758d00010c801e08003370092c880a008001c1080027702710900ce080006d08000d303888500be080c433000660802c0800b2d02559880040801159013f80806c0800d0f00b83880980802a130019a8802e056eec006851d87400ee080006b07d55080f2080095903af64805829e17c000208006a3006ae88052080001d080031d4188b5018c08027350106448018,
  0xf539800040800b2d004770803c0803a51005628808610b13c002208000ad08001c125cf69009604605c00ce0801b3105aa6080be08004fd00acd4809c06caec004a08035e7001418802a0963417000014805820de94023408025cd00087c806c5e761c000c08003a91a40e48044080909b0015a481ea187fe0010401a3d8006c2999800132bc8f64016634bf3000200800851003e50801008446410002d0802c05ca38003008049190008a8806a0822c210003cc8014080121f000d7c80640800133080026500c87d002008004c70a639c800c08e4a810000448190105b7c00300a2e7c001e01ad60003e48d00c002eb0c8f8043a64975402d4019e6c00560689c000940843fbb0003188002081f9a30006f480160656b8004e01a5a4007a082f6230000b8801c08000531977608068041f30004e08018770093f4800654624800603501b80036,
  0x83a86100026480060803979069990803008002ef0f72f080080800fa307ae4080be06b454007a080051bc0ff50801c0800151080017b0599e940200801e17016808806a08001d301e1ec803c559f8c003c08006df107f94809603b5c800ba080011908003a101671d02d008001c912fec4819808000bf0ea38480500a11ac0006081ad17000088807e2f4614002808024d9000ccc8054081265900039c80360802ce30010f8824004b048004a08ef7c004208000a7028e80802808000df040e908056081e3c00ae2eccd8000a080024b12ae9c801e09ab18000e1b7d5400240987f4007e0802ba900b8a880c4081d9e10002d083540664c802d846bc98003a0845c0b00006c802403f72c00140835fad00009480100800925033fcc8002324a90009c0bea6800100801525020ce880146d98d0004c0800049080018d254569000e308f8c007c0800b2301f104802008011ef0d4cec80760b85780020,
  0x1536780036c81024007e0800065080051105fbe100de080b5af00219c818808093dd00040481c0097ae2f00000c8006080138703a068804a080050b047e54800a080be7f008e208134066f5801540800b5d07e9f0803e38035c00820878c9100003080080800abd002a80809008297590006208028080143323fc10801e0801381020424808008c323b00005c806a0808821009c00802426bbd800080803f5901a458801e15ea2c00ca080c9eb00955880860800223097c3c8066093800002a083203900004c807009534f300000c80080800aab030d34804e3264a0037e1c234401c80805111001e8c8022080491f0082b08032080259f07e514801c0801327007c14800c08003df003f3c803008047290004a480781c6b240006080008908000e5345fc1008608038e100106c801201e7d0003abff1cc000c0804531000834800c09f5f40060083525700009c801e61b270002a081470500029480024c34c8001008018130049c8801e,
  0x800371004b1c8414890b3c001c130a4c0018083abef00014480060809a1b00474080a808001c15111d0800e33938c002e0800eb942265880541342b0001a0874963000044802a08000b308003770634490016080df73001cec8008073fb40016080004f159ae0803008000ef07e90080320ebab4002808005290092f480540802605066444800604d6e8000e7acdf400100804025008304804e080002508cc408048080011b4101908002082187d000094802408039a1004f9480784beb24002a08430c30000a081fcd53d0802782ec7c800283701b8007202099400cc0bddd40098c3d4e40246081695b0003b080600833b410000d080160803b23000dd48044608eb40018823a8c00e424e7bc000425cbcc0018427614002a04c5180108080002b080022d0f4bd900a40909a0001607e0cc000c019a34004405558c0036afa3780010,
  0x80d50b001264806a08af4a500007882de0953d400d00801e0b1444a4803008031390013ec800e080222109b2108030419590006008004ff015df080049f4ff800482cfec800420857a4b00012c803c0eb5b4000e076780001e0809715007804810c1b594c0104c76e2c00640471cc02dc1e8a6c0008080009508001e70276c5000607f65800a60c85ec006208002dd0800955005e2902c81bdf380186304194000e08008bd058b40802208028d5007e24806c0800d3f005eec80480318fc002618a80800281af65800320838b0f000064800c27215c001e02b3c000a00801c4b053280800c081259f000b8880680807d3f0067d88010080074b0086e880260806d7300055c800c080048b01576c8022065af000180800757192720800208096a900050c809023011c000c3d0a2c044a080370703b27081380805c0500046080ac0800b230077288026a3c7440030,
  0x8002e70134c880640aa04000080806ae7008c50804e080f3fb0001fc802a0c724000525f27dc00300800a21024e6480305a02f4002c65a9a4005208027b9001e6083a806135001800800d0f0042308012790d040308054a34013c080d727000b6480801f942c00060a23a89000008807c080152b0404a0804408024170067e8800c048a40004e0813f4900058c802a5686d00052089ba9d00006c805608009fd3b6c80802a274a6c000608000e3034820801608147dd001c5c800e03bf98002208001910f9e04805c2fb4bc000a08013d90066a8801e08003d7005c94802a0801fbb002cb884a40815ae7001950805008b759f000050809a0800a810283ecc00e02230000102116e0000608008efb468c4804a573ec0000aa3c7ac001a080014b03f778809a3442bc00140c149c0030d62c74001c08327e50000b4814cab6ff400d21559680066,
  0x80018519b438808c0800287022820817a0800025ae7f7c803c08026350288348052d096b00024a316b8000608000830ac824805401ca940138081a17d00029483cc0800df37c4094804803e8740030175704003e6be2a0004c080111534fd28801e08639a900003c811c08fe6400063ed668002a080adf9000d54807808f5c400162d3558003608001a508002090225cd000c0801ef70556a480c6056628029a0803aa500d9a4800e52c11800720819f33000614804e5ee1d8000c080025f08002d7008561001c081fcff00016880440800b5d01c220800c080097104ddc8801e083cead00006480540809d2d00079c80404c2e7c005c02cf7400cc644f3c00b40800eb700db5c836a08006f1b5c66880420d4c64006002f724002c038434007608000532a7c5080920804d050010e481ba6cfd680008069f380010080930100b868806208000ef08001991288cd00122ef5e0000c,
  0x2eb200076083a7ed000384800208031190006d080103343b0003c020cb800b608031ed020ecc8216088e51900004080d601c53c001408011f50f2bc4802a0d1c18005e335e74009c04815c00a80802add00078c806e0808f15002938801635046c00de080b21f0029708132080061f014de48032086e1610001788006080c77f00641c8024080080fdb5d94805a35da40001c08a139b000048811a08022210047f4803608058f900eef880242da6e000e008002ab00fe208094080066501729880d818e4180084cca38000a40800599002ac8804c43f620025aa887dc02321b367800741460e0003c0806b950019288054080e801000380800601cda4000a08013af29c520800c0801e010059e8802008100010009088018025b8800540800053080061f0589110012100000d4d185480160795600024080132d001d5882302064e80024080194507a0908004080004978fb888018,
  0x2bc74c00240801da7009444807e047fa0003c996be800381575e8000c08111a300016080125088f4006690dbb00052bb54d400365e6b60006e0806ac100067480426940000078081098b000c10802402c998001c085290001e03060c001808134830007a4827801970c0112080c6dd000f30823c08063d900d048813e09599d700001c800408000ad01d64c805c03d5c4001c07953c00480f690c001404396c013c080019108001a303e7250248ab211c0042cf4ea0000c080356505bad8800a1c350c00482559b400740800959003f34802a08003b91b93e8801602bd34001e08000b503d9808036080006108001f705eaf5001e223b18007807a1780006080211300842480383a66b400400343a40032259eb800ae0dfa5403ca08003291cb7f8802c06fbc000e4631f280004549d500008,
  0x8004bd00425c802408016750012ac805a080595d00edf880220800e4b00b28c801a080001f080002f0ce2c10036a719ac0010329f4c005a0806439005a00804e028fec000633c498008c1b50c0000a0809faf000e7c802c0f0e5c008e080003d1e88688008077ff8009008010391f7498801602b1340006080f1550000f080b40800529040b7880c608655c05ca08358e100052882ac08006f1044d3080ae022d64000e036188002408024cd0098b0802208117130001d480121fff6800a46bc20000060805e8b00986c801e12fdb80082163c440002cb0f3000063a83140010080aac90019ec802c187bd4000402e23c00060800b7b2f8d88800208001390d3324801e08007eb00d68880c04195e8001c08002f500726082600e8720002a1f016c06d66b6ca0004807ce9000201cccf0002208166a50028bc803c080061100474c8018,
  0x82401f0003f080e62693ec00820800463693000803e080292300079480700801fe700759c803c08009fd03a35c80080519640028080136d01494c805408123cb0001748006080007f08002f9038ec9005c0800d6953dca0807619a85c002608004c7004ef880100800509063fa8806c08001c901ebd08066185f1c01400801931074c748096080020b013468816e04fa9c03ae080024b4af7808064080b23f0045a880021ff99c00186cc7b4006a459d50008601c7d4003404a22c002c080279d0351ac802e0800cbb088ab88012080152b00435c807e2cd078004208000e9010cd48018081c6df001a4c801808092c50013bc800e090e3800ca080c101000e04808a080002f080041b0849c1002420533802c00804087007c78817e0801529012834802408007510024cc80660803857070b18806c308c700014021bd8004e08161a1000a8480ac08033cb04a7cc809e029f480306080a74d0042dc8088d245cc0074,
  0x8029ed00711c80060800425571ce0801e618fe40048080086900f0b48044055acc0070080125301fe3c80023d9fe800e4422020005812db9000e0080fcb50002f0801608011593734648068019ae40004080510d0002f4800608031ed0004e0806e22320400280802c810083dc817c08892610000f481960680d002f408005db4e35b8801408035dd001540803c082e93f0001188090050ea800240807e9b000320803a088f3e30000fc805608c114d0000408078080254f001b10801c1d5bd8003c052860000c08006230380e88054258360017408037010045d8814002f0f8001801df4800100802e330119b8800805a478005a020bc4000a2217f0001e34dc34004a08001e7020f0080300289600076083a02700009c8074047804019eb88ef000b866bb200098080006d2986d080ba124bac005e90a440011c08000ad3f78c880dc,
  0x70f56c00c6080a63d00c018803c34e0600090080019908001b700e641006c9fc97800360801fbb010c14800e080128f02212080280802d61001410800c027768003c08002a1069000802a05f034003808018850013cc80c00802c69000d8482881790cc0352370008001408132cd0007a08004080094902bc088006080490d004c8c8024544e3c00060837f0700052880cc0802b9906066080300802c0f006d808024080d013001a8880684e3c28005826b6c8002c0800cbb0969a080240260980040080317f000d088014a85ff0002e0800d210099fc808a080016f08002590b3d01000e0e12ec00123e15c00022613a0400060800313014550804a082711f000314806009900f900001485220a9ec80130288438034a56ac5c00226d09e0001402ff38001202d614003a08001b1080024b0448e1000808264e3000b5080162c35bc004e080025108be7880a40e29c0000a,
  0x8027b30728808016080f6370001ec801e08008bd369978807e108294023a08008f5576a388188080854b005bb88058024df8012605f4cc002a0801f7b0032888474557e2000140f8518001008013df012a9880480aa1d8002022d258003628108c00343dd31c0020d75bec00246b88dc00520820cbd000078804a039be400120800095080016701f691001c074838005a0802b5509b67c8026080f40d00384880340800e3b016cb0802a080029300dfa4807a0d7df800a0096af800fe04c774014a080e449001d188036081c583000124822808e90c006c09852f100001c8046080004906a848809607f08c000208004eb077098834e080672701e3ac8034082816900078c8006064d88001808004631d1558800c08000bf08003c708a0f100140800c07002948802e0800905040efc804a0800eb9001538810208021fb0320248006127b98002208009d90baffc8014082635f000584801c,
  0x10f90c006c065164001e94d378001e08002dd016bdc8012611b88000408002e7d03530800e064b4c007808002b301c25c80169d5a0800080a004d70000088040081bceb0001f8809808cdb8001e0800137028c34800608000950541f08022021504004a04223800168053a400080818629000e5c802a080035b24ecf8801e37911400a20708880034082260005a0818737000fe48044081c489000efc8142080013d013da0806808005d1224170800431b1080032080045d08004bd00520d0166039738049a5e3e44011a01b670001605a98400140a5af400520809ac3000b288038080010107f1488030080138b00116880660210ac008422f19c002e0eb068003809cfd8d0000088054547b20000c080003b080010706f479001606c54c003e5267e0006a09279b100003c8036080305909612080320802e3f00145c804c100d4c0032,
  0x82ad670000648028080038bc78c24800cce7a2c001a0800c8901190880044396b0009208082c70006ec803404734c00180c5eec006e081f59b0008788042080230900355c800c0803aa500c82c80161116f000120a57d9700000c807877b9a4010a40523801c272cfbc002205a8a006020800407033a7c803a09636c1000018801e01f59c00f608001010e4b40805a0801ff3007614800608013370168008020473d40001c1a00b80044080eadf0007008054080042d00e578804274fe04000a08010693978c0800c080183b011418802c674750001c3059280032080016702848c804c0805111001e5480de0800301041be08030694e00005c0800d4f0c528880180801ac90064d880300e1608001208029bf0a0654800a0817e7f0007808014043a0800460878340126066d800060028140051608000e5012d74825e3180d800421462ec0014,
  0x80008b022f2080209ea02000401382a0003240529c0040180000b1beed4803c81726c0002080221b04d800803008008e1001fa080165b172400122063d000e008006d300e3908010080e6e30005708048080009d08002e303f2a101949897c8013212df04017405d57403fa080089b00589880140800a9304d71080a0080637f01f77080c80800a9f0836808018080298702be108108733e40002e0415bc004208025f7005820801e404b7400662e9f98001a0804bb300055c8022174ba0003e08011f5191d1c803a02c610000608005114cefcc808c0211540036047c60001c0800017080026b1a4d99005001f3d80034266ee0013808004c7062af0865ccdd2b800940872a7f0000f0815212f85c00360801139001c4080060800ab59fa5dc80060813f87002318803aa92a1400020802ce100dc10804c082c03f000ac88036080df1300017480a8c38d840044,
  0x80547100091c8042042580006a055c2c00a40810fb5000e2c8022344fa00078d44990000803b56000700800049055a4080620800133a79914800c131464000c08003b906553c801e073d3000580811563001aa0804208297730001d480920805917004c78815a2888f4058402e82c00b4080718300027482220802e0100551080aea335d40010969fb400060800095041c2880185dbef8002003c2f8001824e218008238a3cc001208002b308002e7028b01001e080dc8500264c805008069b3002f7480242c2bdc00220903d8006662b6ec003805d494018a080a8550097c8806c8cca9000a8080307d000d2080aa08009fd0a1824823e0875d4300009082b208014b10015b48062d7a428016686a09c00b4550a64003e080c1e100045880060807a23007cfc802a0800e872bde788066080005902fe64802a0802b550162988090080fceb00033880dc,
  0x812af900315080147e2fa8002212fbf4009e0801d211717b880480800bfb007ee8830a08007c90957cc8032080636d0022608034080233300256881341a423000180804219008fe080040dbcd80048080228703b17881042f5e40014208001cf080021d01cadd0276080453100063080320800527005c5c800c5ff404000408cc2ab000084805408359cf00009c801a08010c9016e70801018da1000e00389b0002a0800869006004801c080178d01d46c800e2fc0080016080e1bf0002f4800e0814f530000e0804808eb46900005080c008002cf032ef0804e080daf50074cc802208575fb000030801201e5ac0002302638008a1de76c031c081b74b00044480f0ba7dc4005c08001c907bafc80cc071c6c03ee092e50003c9d74480138578bf800080808dd9001478800a08032350004ec800e10b928004c080060d02c1f0805020afd0004008002d708003730096310012080083f068c648014,
  0x444dd4004208028970608a0820408009f700223884a03858b80268019cf8003e0494ec00c408008690025d480060a9e18001ed2710400120800c83010a58800878a11800c6adf3fc0004671f04001e0800a850110e880140800269052790801c080b1b900340880808e9da8000604e524003a0803923000648800808005951a7598803008045f7041b58802a08000df080022305e9ad00541a18a4012608004cf006da080780803c85002d108022080e903000234801234573800f802594802f408001d301aed0804c08009775668c8811a11f2bc01fa0a92b00106039b3400361559880018080092301ae38807809a2d800020c95cc001e080162527cba8807604e06c008c5764f40072c02bd0019c080009707e858837a09eb04000404092c000254f6280016080022d01be648002080489b011de88030080788b0009f8804c,
  0x804ac3016564803a080084100483080aa096a771000014803601beb000c40803761008d18802608034c9006164800a047958000c082c48b0002d080181b5b8000540800cf701d688801e0800805012c0c80240800761d6695c810a0800fbb42e8c0800a1eb5a4008408002e7346e54800c13f35c0030080d1b10005ac80127882c800081e858800700800043046578802608003ad5b02dc82464c61c0012601e6ac00f605c0f800b8771df80038080119b00408881620e4cc4001008001f338a93c801408029e300058c802827ebec005c0658dc004608032ed06c0d88002082a2c5000a5480041b8cac007e080089b012300809609a228300000c80420802e39000ff0808a08005171b3c54800613de50009e08003a102a1648076082c2df000078803608009fd011dcc8012080071f045ac8801a08003f10b8b9480ac080002b0ad37c805a0803199000e8880020800c9d002354805208002a1b81df08036,
  0x23cd1800d808368f900016880200e6d38001608002a5080045d0062dd0032a411d8006008001a5080050901781900b408000290e91b0801c1cc7b8003e08088fd009d948076080141b135ed0800c1093980002078ae4002e080b263001c68803808056d502c228803a4d343c008c0800e1d001b348046080fb47000cf0804808000f1080025101dbe100b408001b70b7888800e0800a311497ec80160800347005cd080ae06f12c00fe085b97b000098824408148f300075080741de4c8014469c4600126080027702a43c813e08021b3007508800a0803c71001194805015584c010808085ff0005848010080042d031f748054027ec4000808003b90c26bc804c0802c87001494800c080251900102c80540ae3b400300db9b400487d438400542826b4004808008db032c1c8030080700f00117c80360809e9500147080e60801b2f0a0ff4804e021cc8040e08000e3038fb482ca0c270800344a8bf00026,
  0x80a74d00036080500430c0002e0800af30042cc805a0a94700020867b50016008012470372f08038078640003a08001a30357548086080013d289dc080660bbb2af00000480a80805e0d00ebcc80ac0a145fb00000c804a913088000461119000120800161080081500e8bd006813df1402ee16fea00286020544003c08002d700ab5480200331cc00340800283079b0c802c080b4bf001a7480d6089f100080080037108005cf005d710252474f7c00ea3b21980022cecd24001e08363250000a8800c08002b308005fb007ce100360800bb98c8d4c80380800c5b45513480220d530000361aac9c0062080010d0800125023691003c0b3ee80018597c2800105a0ca8004e4d5adc0050080121d0088fc800a01cc9806ec080560b029ae0801c08dab1b00001880665c0904001208021730b1df88048313f080030080a2bb000198800e8a994c001e057790019c,
  0x8088210034888094256f20000e02518c006c08053f5000ed48010958c5c000c7c71e40066051bb8004e0800665003ffc8188177c0403cc080109d000f74800a0801645003ab080180803d85001b608036080a7bf000174806c08106bd00030c800807fc5400223a42f800120802113085b9c81341f4fcc009a09950fb0000188024085939f0000c0800ea6e6bc00161a6778004e0800fd3007eb4800683e290003e080132d002684803a0800fad0061e0806e0806c0500b4c4804c043c2c008c0266fc00240d267c024608dc80005807035000780803e1100492080da1d42e4002202db88000608070cf00086480420856c63000048801a8ecaec0034029ed4021e083219d000080809c0800f6700d8b883d60a557c00120893df70000788020080025f1534b8800a080074b2692d4801408186b300070c803a080017b5d42d88032a786040022,
  0x8001072650a4803c11247c00b008019490010ac804008000b5013b84801408006fd0309a480160803565021e5880545e0590003004005000020802773008e4c803008081310003dc8096080263f000f80815008001f300f02084080d7050003a080277f000a2c80560800b9b149810802e08023830008ac804e0800269d3b9a8800c0801e4f009ba08084080068502b93881ce49563c0018080161b0380c4803808306f70000c4803a0d7b080032080038b0b4eb4804e08011050a63d8804e0c9d1c006423349c007203b160001a026a4c00420806d99001318804c081b27d0002d080500800e4b01cb108232080026508008e10068ad0188081834d00124483781c38a4004e04f6f00030080352d0781708006063df4002808073570008c480320826239001070801008001b7019230803c0800185562458804801a5c801e2080047f007afc800a08004a98319f0801406a17800120800c7308d6ec801058644c000e,
  0x236c400b6085cabb00014083340800da37e2ef8806219f81c009a0800053080009d0f13e1000205eae4001e09b26000040202f8000e080025f080042500ed2d008a01bff8000c0802da1031d90810c1cab38002a081e63d0009e480609f71c400360800329004908804802a5e800fe035a9400480a34e4006408054fd00ae9c803e08015cd001dc8801008002ef0b0bc880963f3fb400660c33c001c208007db00c0e4821211ea1800b20803fbf0067ec8068081d3c300121c8048088722300014c806c0996aad00001c82a6080274d00e29080181f7d80005e080010104caac801e08165410000a880189118f8003808b5cfd00005880160a529400482c0fdc009e02c33001c222ed540052069d3800246bda80002a080144d00dee4800c080341900d56c800c081981700024c803c0800dd3264fb4808a08000e3856f5082b80800003c00000801a060c2c0004,
  0x800a750f8ef88020080c9890038988060315958008e08011d100dd0480cc06630c00c6080025902b1e880200800a630101c8802808011ab009318801409d4c0001c080059502d9788012080015b77bf14801808003e5005cac802431f0ec005408102710003b480180800a7b1185cc8068082085d0000bc8016ce7af8003808027d1009e988052080081516e45c821c087a1010000e4827c160b24007e16798800145f8870002806dda00054085f68007a1957e400220818b4d0019808026dbbf9c000608017a5004828801808009efceaff880ac08020ff067920800808041090004d0801202ec0c000c08037c906ec14805281e97000b4179dd8018208003f517e774808413b5e4004c2ae9ac00140802fa50044748078019afc00520849cc7000168802a0de504002602546801fe09effc001809872c001035ceec002a23cce8007e,
  0x8000a718c1488046080107304053c802408008590acfec804e0595f8000c08009c70045c0807242a97400540802beb009e7c8096080023b03a1288288039a08023a086b4af0000b480fc08003fb00543c81b61305600126080017508001a5024085000e52b118003c0800edb005a40801008d9da1000060805456b188000e07d5fc001c05d44400540809ff5008d24800e08149ef001ba0802408003470894e8801237609400288fb2b400266d49a800585c1c18001e182604003808021c1003344801e0847c000ba191fa400901151bc00965bb50000ae08011a7011a7c806008f051100001c80a82e639c05760800c73002288805a0800ddb0c0c4c80460800c2f0121388044080077300aba080041569780012080341b000744809613b078005a08040bd010fa4802a0815703000480800608007c3af17e48078080047f8244cc805c08781ed0000dc800408005937b21248006,
  0x8029ab0011b8809e8dacfc0490080045513e324811a1b2ad80080048d4800100800bb7082e48801a0803d85008a5c800a377ee00008306430004c081403500082880a4080782b00d87080ae081f6ed000664807601abf8005c05dcb0001699e73c00a4387a04000c080009d0f53d4805408006f100254c80720567c8002812ebc8002c080080f029b908042080ec6f0025fc803c08010f100a22c800c080157d079a5480222d1db800180800977057858804a080144d029da4806a44f7c000500800ab50042a0808e08019a30058d4802c08001cf00ead48046050e20000e083dc2b0001348042080044f01b280870808080bd0001f081e6080195b00b50480289f1d3400080801807003cd480280801d7d0b07e48032039dd00028080007f029c40809208002f906c3ec80100800dbd112e0c80140d9a4400040800ffd02ca54802608005e7002c80801208022bd004e3480540223340036,
  0xbb0604000408002f911094c805a080096b026928806008e727100004880a40805e390059808202096ae2b00000c814a0806c29000b88801e2cd894003e1d7730000a0c1344008a08c59bf00001880d208d7a4006e0801c19003da882280803aa500144880826534e400260d574800b2080002b08000c195ed7d005aa252b0007208000b308000d3019bfd001a08b152300002880180852f9700018880540800035080010d10c061002a080035f00724c801e0808ab500703080c0c69cd00378080224b0636a0800a080944b003cb4801209d97ef00001880060808dd900750c807208001eb00f4f880240724b000240804285023118803e0800e57016b44807616314000685542d0014a0801a930036ac802e681f00001204f74c00200293ec000408004930bd24c801e080033b16de98809e04160c002a083d3810000b880280808951008b68801a080032b005e4c815c16dddc0022429d380030a32f780048,
  0x5d6fbc004c052914005a036f00000e93022c002ecc799800a202b944000e5dab280012037e8c00300803259001a54801c08018130015b480320801a4d0089d88028c53958000c0820659000d20803e01cc540052710880003808001b10dddb080160ee53c001e080028d009648800c22749000b0639a7002200812e27001830839607758c00f008456d1000054810e080003b065628824e0802513004174802e080003d1888b0802008012790884f080484d890000520b862c000e08001b718e3c0802a080004306244480048abe2c00060800853142008800808001e7007718800a3f9354004808028c1001644802c2534e400226d93080002742ebc00a008931e50000b4800e0801619000aa8812c0805d19001df081c2080be750010e480a80805a5b0010b4808ac0474801a8083558d0005e8804a0551e400160801da70d4238804a,
  0x9e8584008c0808d9100086c811808003c705c58c8074080d7d100136c812423d084022a08473000040802113004638803c080a693000ab080543831d80140268408029a022fcc00401739c40008a0049c001e0800277c10f48800a1caafc00120878e09000150803c08001fd010b78804217412c0044080062b1eba1481ba1374180018d5fa68002008015490174588012080065b016eec802a110990004e0808d5f00127480460808c6f0004688014081f93d00008080042f51b80060080363b001038806609ad1c001e08001df0103b0801e0247d4001214f4f0003c080266909040880920b4b9c0006080413b0003e8801c08005bf092df08020083b10b00005081e401ab98006c213210010a3961340340080006106fb1c800c0cbab400060800b511246388032080144505f09c83c603a4c800100843d63000258803208005a74b1a2c800c,
  0x261d8402620806f1100f1f8800c0807991004530805608043570045ec801c08021c70a8f54803e0800419007990804e02143c0024046f4c003608000a70158e08022035de40096080669b0136b0808409fd9800860800e3b0018f480227dd618015065de88023605f60c004e0587300016033b7c003c083cb3300006c807e080279d01a8b080080ad900001e0bab5f9000004805a023110000c082563f0006b8800a32c7240032020a8002ca50123c01f8080ccd1007124801604d8500098028ae00052ab308400140805d4100581c804601c008006c08000a31fafd0801e08015410127a4806212a750008a080064d07250c81cc0894d9300008480060802c87001a588012081245b00050480268ad928003a1254cc00387bc554005445a774005e133200006c0800a97008b38801208004a9024f9c80480800061080008b04d79d000c,
  0x1f3380012031314000e080006b96e4c8801674ae94000e1cbac0000c3928580066082831300041c811e08023950ddb20803c0dd8c8009c0801c4f07347080320ef84c009c082e44500008c800c0ccdc87000004801208001af089cd8806408001c100c3f080f008017b9007350808c05822801204cb178001e0800d2b0016fc800a08488650000488020080218503b1288052080263b0448ec8066080016f030eb8820408005f3009e708288082c03900018082d0083c47b0000608006080289f068364801e0800107148128801408091d9011230801c0800e21275bf8803267175c000c051584002408014b727022c80400803c89034c8c803008012cd04740c8002080ce2f0005b0806032af500066a150b4020808003b3012ccc802a1a8aa0018208073c100152c80be846a200050101a80008a35ab5c00720801e49000d2880160839cc100057c803c0801517057d5c809613b5b80206,
  0x80cd9f0048e4809e080da230007908066080037101895c80300b978fb00000480e20800061b57580806c080001d08002392f752900440800f0b003520812a080017b030eac82d60807e29011e20812208021f10081ac800a082d4d50002b8806808038c90005d880060809c5f00070480104b94d4005c08057890009f4801009518400020992f0002a03cfd40016080bcd1009e1080680324a0006408058f100b598815e08075f50024d4807c0faaf4012ecd8e98031c0728d00062130364002a0801ae30a9678800a08004192fd4ec803220000052cfb00800c7fe368014a07ea4c00e4080468b03d0cc802208086b30007c88024080009d080016f29b8010084602928015c080010d12c3c0c0302f54a0002009632000180802e790089b0804008001373a839080200804d4100091080b8080179b17454081020806ee3009564800814422c0012080245f00eac8801e43bfa400520ae2b80168080136d01bbe88348,
  0x6ab0000260800ed504b4fc803a080002908000672916c1001e08000c5080016f05f1cd006208016c300af4080240831b2b0001488054080039702c3f080360805815000584802a0802c77000b3080100800aed262230804ed81b5400140801087002af480e808b1e3300003c80ae491280000e0800151166d4480d60853c81000228803807f67801b40cb6a000aa08047e100309480460807d03003000807e086f53500012c804405324c0304084c56700021c802a3eda2000c0080366b0019e0804208006552600ac80080812e230007f480400800107178df4802a2dd3c80044080f1ed000f7082620c1104012e080a46900085080420800557047cd4800a08088850073c8800c051060005c19f29800580437e8002408013f9029a30805a0800175010704800e0842d7b00052081b00b2f00007e080058f05803480304d58c400f40be1c4008028328c007009e814001408022db059ffc804c0c20dc0138,
  0x3565440102078840007a08002c500dd0c802e81a47001680800c738318a0811008010b101238082a40801f0f023478807408111470004d0803a08024d909309c801e0db660010aca1a2c016e08fb75f000010804e080014b01e1248012080944f002e90802a08011ab0012bc80d0085b9a900003c802a080011b0253f8801216af1c000e0dbf98000604e0d4001e12d9a000040800d0f222468815812549800a208ab9c0054849574007c08008210054e4800606e3b800120206c40150088091b00005481e2109690000a0800107c1587c8054082040d000204854002eb9c016a08001670208a0802208005991117a4802608158ad000130801029451000140805c4700fb788006051214006a0846a4500007880320c0e2c006c081f51f00032c8022080b46b0007c8801a0f1c9c00060235b802c208005090047f4806208000bf080047f01cc61000c064d480004,
  0xc31d401143be8b4002ad940400026052ad40006080033d1c5c98818408003010253e08170080025f075d0080a8064250000610abfc003c080019101f5ec800608566000a008002a1005fa080080800095058fd080240802fcf002258803008002f55078d880de08009eb01ff6481140800a3d01b83c802a0800971008030803a1c0c1400120802e1f0069d8804a552f04002e0801e25084858800c08248770004b081160808861006f6481a8086e897000054800c0810e7100054c806e0803cdd000a60821a044b2c004808015c103090c8078080044300dbcc805694f480000a083ec2d00012c809e080075191ef7080fa080602f00089482a80800de501b21480ca080cf4d00016880203c0b48001e01a69c000c080067f09a33c80420382c00048080741b004e50800608008330f41fc800686c078002802e2a800240801cc901fe0080ae0803ca703534c808c0f871c00580ccef4000c,
  0x4adef4004808033ad08c7cc80980f7ed4001008028ed008d5480305ce314022a08bd18d000020822802b510025eb6a1fc0064080bf9300047480cc10ff8c0054084c0c01225fc9d800ac026d90003c0804e5301fc98801208286d30006b480720803853003a50800c0800b57006ac8801a025cc4006c08038c5000d9c805a12f1280018081e575000268801008017cb05710880360801931001a94801a01d2d800220804e5f001b84808008b87fb000064805808006d90031448428248f3c00a808007570039bc80460802c2f0008e8831a376dd400fa080052f0082e080860bdaf4002a04a740001211e3fc00180c56803000004801208003732a23f8801610e60c0048081f21300069c80240800035080003b09d1ad001208007b51b9c60803208073c900074c80063e4ad00064accae80056080007f085bec800408046130008c4806008087dd00021c806cb5bbf40270,
  0x8f7354008a085c2b100016881620247ec030074c2ec0024082dd3f00009c803618dc80001408183cd000a18800c08002a502b6c0805a07bcc40004080098f007e9c80380813d47001fdc8018086ffdf000034800cb14004005208006b907bf188008080114700b5b8804808048cd008c0880fa139a9400ba08007cd018c6085d823ba500010080032904209080140800167080045500dd19009608ed8c004067bcb40008118624008808000e303075c800c0804e1d000474805c2b917400166ce820008008ee289000020801c02983800da2de94400060800cb3297ff8800acd68cc001a080004708000c728262100300803095000d40802ece6a840026066128003c0886a0000a02607c00240a6a1c005602eeb8002e02bc14002c080151f000b2480420809cfd000460800a08349cf00021c802a02df18005c05e0c00096101a740010,
  0x20b3b0000e88cf1c0024082a74300012480361dbde0008e129c540006047ce8003c1c18800014084a7350002088138338a98011803634800c808001f300b638814208005cb0433448038080124100a384800a1be220009011f700003808156bf000f5080a008000f104ab5081a41931880098080238f0026a8806002f9f8016008002571047a880eab5a244000e080019902be68807213867c000c205f3c00a6081c43b0014a0804483cbe8001008013eb00f49880140806f170008b080ae08004c105182c8006080175d006a78802801d3e800142196d0004208018710b24e480040800287016e2480120870c0003e08275b10008e480240803c5b0007e480a00ec34c00800815f3d00019c8088080059300545482760800fd10039c082c008011a5056740801e0bff84000c0820bc100017c802808007b514cdb480086db2b4002e3f50100012,
  0x7bba000060800d3f001d64803ed69d1800280800b7b38344880261d7814004c0801459004e9c80081809dc000a08004eb0072c0803e080132d00439c809405a71401b8037784013808020c30130948484080013356cbec812eae8e88001008006d3002478800e05ebc4003006d4fc0004ad63dc009c081b0e300111c8026080254300245080283e682000320826fb700079c80220814f8f000408801e2cc274007a9f29a80010080107b00b298802c7b9f70003008df193000010801c11893800d20811525001d4c80260808c990067b8804038b03800660860cef0000548038205c9c0066747c8002460800a1306b1bc80940801d9f000a4480d82343fc001ab987f8004046b588001e080946d005cc481d604be8001feb2f42401d20800427003ba081040804b6500116880301b25180076080008b1b4734c048080006b0466bc8006,
  0x1d693c00a008167f9000504801e080019102a6f0800808000c50280008072080009d08001c916aaad007c0c2d9c003c08487c00980805d47000fdc80220841f800540806065021c908024080006b2eac58801a080033514f4748036cbdc8800400800b890748f883d40b878000600800f4d001c40854c080007108004190a25a9400a1a6ea4004eb2972800600800cf1004a58800826e34800be5ce05c0002343d1800125d9614001008013f3046314801e08012530035288038080050b01653880360800cb30ce71c8016080021d0094208036080ae9b009174805ab098800030080004908001f33bffa10012080109d3f8c348026080127300be70801008ac10f000090802443bf48016a03a8440174080064907d984810808007130032bc80460808b5700cbd08020065ef0000a6ef24400720800f2548e268806c0801d53006660803008000bf034f8080de3e532c004e6032b800200800a6f00d2e88064,
  0x25417000101cc3b000320806a6900cd6c825e08250e7000190809a0800e4b45cda4804a080013308001391001d90006080f8710001fc80242af404001e08085090003e880120882a3b000164800c080417b02632c80640393b40030080e8190005c480140800d8508c95c80342000005955c148018314f940014080ab190069ac805e08029e3014f1081380800047bdd800819e0800aed1032e480c87e143c026a0806c3500026081060cdd4c001e0802c810506e880ea08022870a39d4802a080008907f710827089f790002408008ad091ed8802a080025100ec1c801a08009fd07da408006030d1c0060026ee40070c72714001a0900451000020800606a78c00064ea868002a06e43400420805d3d000e30800a6eab94001e08009eb8821e0800e08008c3001fc4820417a5e4043e08005cb9fe38080941338a800807a66380046083140f00099c800804bae4000405958c0014,
  0x80146f000cbc807813d38c00dc08a26400ae0801b2f004608809608029470020648008080011b9cab048012d26ce800400800fd9001ff88132348b0400723e8d10000e033bcc000608344ad000478801e086c24003c9bfbc4008a08004490f9fa0807e080134320fdd4801002b974002403e814001eb313c000a20863f610001d4815e86e64000528870040086043a500054b19088056408057d10008608030059ec000169da40c00080800b152ef93c804615cd680012080129711814c805c9465740082080016f05e12881ec0ea0c00008080095524b3f0801c08087710021a88014080079d038ad08028080d1c3000480804a891f44004208007b5038a5880e80801b250afcf88020080151f00210880120800d13113e9c805e0803c43018e5880566782fc00d0080013700eb448474080091d187d9481322609a0000e04dffc005a,
  0x80888500a16c8030081118300049c8028080158302ea7c801e080025713506080440fb698003c064f600046080038b2a30fc80d4080844700292c8036272080009c080002b08000975b3539006c08189ef0006b080541eaa080250080062f005bf8801a08001fd3a9684807612d218024e0800e3500367c8054dc20a401200801625023974802a0216700016081735f0000fc801814eb840020600d2400220b9610001408155150001588040080ad650001c8805008003fd62f3d8801e08005ad00ea8c8024080881900e1bc80e2080040700834080120801ff30263c4800608011a703e070809e01a7640006080b639000338805408008bf0aa120828c0800049054738808a081821500009c80300802969000d5c812c08af83100003c81200801d3f000d2c8414590d3c0002080148d03797080120b8154000608b2b07000020807208014e70048ec803c0c2dd400120828200078080130d00ee7080224b14ac0038,
  0x1de98003006caf80036054594002a224d480038080570101286880280800ffb0043088020080043f092728811a0866f4f0001648018c1e164002a9a5b00003a08004c7630414801e08006d9072690800c08004c1005118804e32352c01261ef750001e8f49fc030e14a41800464cfb54003203c50800280ed498006c08192d300012080561b19c4001003963c002608293e900009881f6080004948decc826a44f148000c080050b2271f0800e08618df00005c802a08006533da6808058080051101f6b0802c3871a8000a1000017080001f1d2855004e08052c3000438805c080011b080035f01c5b1002e0846b6b00027c8050021ed4000c042be4003c08000531da7cc802a08021350048b0803a08001cf011a6c802a056f5802b40810d270002008010080058f0baea0805a08019c7002094803068ae7c0068163f6c001e02b940004c08059170002b8800e,
  0x801733010ecc802036a114008e127fe000ec080727101c28881ce0801d7100088480f002d014009a6450180006100fa4001e0800161184a70800e0802be7000c1480580805411016d1c80600800347055f2c8050b1dc4c000401e4a4006207afa8003c080055d024860804008136bd000120803c0801c190047e88026084e7750002b48028c28a64000608008ad001b0080240200b8007e082a5b900021c803008006bb00e7848060080001f08005ad0c58d5401206f528005a08002bd0129b480aa080023b08002590104910010082a19900015080660796bc00d40802d1f00378481180806e77001cbc82ba4a8b98000a08001d31e90248048022cec00200c8624007c0801807018534802a08001e7008778800e08006170288f4802208085a9005aa880920801cf31b3b6c8042c1ca0003d808002c501abf0802e084386500003c800826e9c400220496e0004e46bb94003c08001df080052f008dcd005a,
  0x8023bf00209c80244816c4000a0908d000200326b0002a08039950014ec803c0832a8300040c804c06714c004e0821d4b000150800c714fa8010e080501b00eb148066080001d0e151080ce080096b001904803408003b904086c80800813fed0000c4814e33765004fe01cb24006c61190400022339f8003a082403d00054c802a63c630002609f104000608002390358a8805a2ea0d40024343064003012859c00640817ec300081c804808006f703e3dc801ebe57f8006c027b10001e080032b9bb3a4810a06a6c0000425bd9800ec08011ef09242080289f83d00074584918002a0806d5d008bb4801e080406d000b78802a08005f30028ac80421fc340000a080022d0e748c80444341f400780b3cec0028089023f0000e480ec0800e8704207480ae08024d700f8b0818008003ad02d6d083186b2180000a10000ef455e2c8018,
  0x803d1b0006c881300802e2d011748833001a5f8000e028304000a08006850f52388068080352d000cc88028080bfad00049880d80801ec105869880840800e2700168081ce13b2dc01ce38032800308116980014080181d001c4080242f42f800180800295080034701c509001e37bb3c00460800f6b020e8080200a27c0000635ce9c000cbb831400460804025000b70800208017f3000f2c8078080197901a084806a1b7128000e0800059a9a924804608000c501c0e0803829bdf00004148428002c062b30002a08131c0016081241b0016508062080d40f000a6480820ad68800bc72f3b0021653c4940610080af9f008cf4804e231b880002137254003c8ffac400060834a000b23d33d4000c0807c1b000384805a08003f112f9308012080359b01d034801a082d3650000588036021a6c002a0800edb5f0528809a080e1710065c4808c,
  0x804cfd01a4e8801008669df0000d88024224ca0003008002e701c140801808000b50800209013b91007e080085f0032c4802c4575bc002a085b05d0000b880100804627000618804e08001df1f713c802008009c70ec84c805e044a90001808007bb00b100801e087398700006c801408000c508000f14d4a6d001809abf9300001c805a080683b004318801c08006fb06978080fc0800a993bf3888044093d00000a3e709c001e080025940209080e408088f30006d881b017dc48029493bca0004a0878bc00ae08023000721427e4006a29f5080086a41d9c001608bc800204083611f0007f8803e0800449d2dcac806a6c3fd8000208001390800577017d2d000c0a29dc00821f5df80042c0096c00203e19bc00189bc6cc00120812db50000d080243e24f8000a1d8e6c004a08002a50cd70080c00800935017f8080600512c000181360d0000a08010a3330e7c819a,
  0x37c9a8005a080428303bcd4809a2e0f50010a1bfe6c00ae127cc000180802fab00d1908292199704057808000d350b9dc803408001612d9e64806608056b1005b38803c429c9000140801f7509057880180800e210ad37880280800355150ca88018b91348005003db6800100f0fa800029becf4005e08000c508000ef0276190056080023b033734801e08008ef9820108034d95df8001208012cd005064806806878c003c0800a75407e84800a080398b054c48808c17a5900006134ffc004025aebc001a01c4300030183a10006a05cff4002608000fb0a6fd080120826c1b000d3480480804d0f014d9480765fe2900266314b540012135340016808086d700025083e408001b708003b90104090054080068508f6808066022624003c54c244001204e05800060421b4003408b06a70000b480bc080df69003dac80be08007f70090908014,
  0xc9c7800187480c801e6080063d0b79fc80980809f43001e148030080543b0292dc80ca081bb1d000258804404fe50004249b38c006c08021e900207480660c6c08003c992e3000062348e4000a053d9000121038cc00980800b5d0083cc8030d06d3c000c0802f270179bc80a0086be6100003c80a808ec497000024802a080835d0001e080724cee04001a080067924a3d8803a02a3e4007e1cd2c8000608000b3297a5c80260800b471f1fc0870c073ae80020061838001c95de1000984d2300005408031990048688090030c8800889ea94800722790b4004408001af080032b02a365002a1549b80006091414000c080c88d00418c802804248c00620800eb70d1db0800a2ad95c000c029e8c0032080103f0019a0806408030ef027c18802008014e3001ef8806c080622701f040801208001a34e9c8c803c080844f00269c8006,
  0x80020b015338801e4b259400944180bc0020080074f0c029c801e081742f0019788034080036d045270800c08014bd000df8801e10000a70e484c8006080a65d003930801408928801a825fbd800500212d800a6080f937004164809e2fddf0001e08031c30886ac80160800ae71a79a88012080130708310c80061308180008032c38003a08004fd00dd0480020802b3f01cc108196080199700f0fc80d4080050b38fb6c80960802275003c508408cf226000ac08083cb001188819a2f774c00b20801807012ab080c60801843013344800208047050005e080ac080189b0089b8801208000353e7bc4801408172b70009ac804e08010730257608004080017b0a4e38800e211f54002204f278003e284f44001e08415f3000340804c05b9c80008023f08007c080035513bf6080440802a9d08c9d8805a0b02ac00700c5ff4003008065210051548090082349b00011484aa080070900e550803c,
  0xda374003c01ca140024cce8240058080085f6fb6948038080315d02b03c808e0b22f0002004373000341daf18005005d668003cbc0330001207dc74002e0711f000360b58cc034e080f241000d08819408002e720d680802e08012c1147024801a08e4071000010806408005ad002c58815008007bb0066a88228080a3ff00127880e4082b90003c0801c55089418803e6037e4002e022da0000c080006b0edaf88098d611580030080082308d0b8806c0810d890000e0801e02da5400600804c990064f480100800f674ae32c80505fb07c0048080389901031c8028080006b0800097105c3d00025000002bdfe06c00a4e729c00920804a5d000c58803c0a7cb0001808003cb09f3a08028063ff0001e082f51300009c8116053468003c080038f016310808a080015b02121480c608003f54e3df081c20c502402b208271fd00044881e4080048b3e10608044,
  0x805fbd0003e4800215c278002808004cf56d1c880021c502c0012080d50b003980801e0801ef700dcb4806c080de970003f4801e081d539000a3080240800f470708e880580805e2d011da88062080a71500026c80665990c8016621447c008a3455e8047005fd3800280302b8004a04bebc000a0800fd1002250801a41da7c000608135e900271080640827275000258803e080353b00133c82dc69d2c40006081058f00183880782a1688003a05a7ec000c08018ad04392c807209d8a2d000018801254744c010e05800800d41ff3a00024076c780012084456f000044802e0802ccf008fb8801e0ee80c007808017bf0012e4801408009a908ba84804608017b300f3a88060080005920faa8812608001f3073b9c82e814720400660803f7d0024908026025cfc001084b7fc0062080013308001f30186e102740808bff00f9d881ac046e20003408003050971588026,
  0x1110e0003607375c00100450cc004a890d400022080607901bd2c82720b6e8802aa08002d700b07c81620ace0000080800bc3002fb0801c08007d31898b8800c08058a30145e0802408008f5020358801a27229c002808001850b0d84801a0800199080023301f7210096080028d4d8b2c80121e0bb0000c0801c19020fa8817408001eb5192908204080f55100263881aa207e2400b20800b99020f708014080a0330043e88052146d6c00680801f7b0016ac80460320e8004a0823a5b0004cc801608015370021788044541ca00028080065b0358b08030391c50008a0801fd309bcc4807a08894f500002883b82769480084080b8c7008370800808032c901c6a0801630de24002c262bbc003408002ef058ee480800803cf7004c8480fc200000563cf4480462cf97000020875991000094800c7401a401fe15f9f801ea08050fb00042c80ae0800c6d2074388066cd4de40030,
  0x7c729c0166609780002a080004f094ddc80380802359033c4c80100805bc9003d448018080283f0008f48084080020b008bec804825365c000c90addc01be08153af000140806c085aa390000988016080e135004524802a0942a8002608004c7846bec80480805ae500095c802a077638000a0800a6702244c8060082ef3300012c804adbd910005e0751a400d406fbbc00f40824cd700006c845c080003d080006d058d05003608006ad1180e080740800101023438801608018b9000e64814a0800bfb28b9a8800c400fe00006492a8c000808049450026448016080c42d004f3880440800f310da33080704ed59000020800ce519c4e480a8080048100b0cc805a08004b100d3b880361056f4004e08001af00f56080240af46e50000088036080121d009fd4802a0803a2701892880240800c910311f0803a4e3fe4000e0800a1f001d8080100ee62003080801edd000a30804c08000df0128b880140800c7300ac308018,
  0x800fd9006644801e2ab7280078c7779800660801bd7094c5480f00478e40192081c3cf0001e8805808006bb62e9f880b65005c403305fe40c0046052260004e08056e70043ec800608001eb008d4880263e522c008207e7f8009e081381d00017c8078217ab400a22f0ab8002808b3c6f0000188006b0d5ac0018092b3390000248014924944000c0b995c00940800f4305daec802a080045d052fb080a408000590679888034080406d000f0080c6441bc4009c080079d33b9ac8126080148d00e7f0830ebae744001824f544002e080b3800b408000ad08001df0bd42100480808477004a70803810c9600018080035508003b3005b7102d620b0c401a84d403c008c0807f790013548012080e3ff00020880220800cf1004ddc806008015f70076d48026044cd8002808015911024c8800c6b2ec00090080006b0bf0a0801a080dae9000514808a0801763001e088306,
  0x80083f01c5bc80060800b990d6ba0803605fc8c010202677001e6080169f00257c85500b7324001e538a28005017f7580016080d823005ab480e0082c8b50000ec80760404d0001e8da6140030088092900003c802002f57c003a0803bd7016bc0808a080033700ed84800e1bd6d0006403a938003e081e6910000948040339d740002028ac8003608706790000348012028a0800660bb57c00760801eef04e600801a0801003002dec8010123d2c003208174d3001058802808004cd0346688006040c2c003e0808225005930804231b91c003c08003d1d6a35480ba648e0004f0080015d244c20804a080008908000971ce2bd002e0800e6b034a10807a759a04009a080002f052e48801e029cf4006e230cb001a2092652300000c805cd79c840054024584002e42f8d000f60800e5748e0f4802a08002e7329370800c0801597029988801a,
  0xbe87ac001008038e300f11480249db69c000e08002090a363081bc07ec5804322ec45c000c0800a319c991c807608070190005d0801208223f9000b0480124aad38002a08030bf022254808a0802b970c0900800604c434001e08350710005b8809e8116c4003a084828017408018b3003f608122a8c04400e20800883507e58801e030a2c00546a94f40020b0447c00060801af309a1c8803c7a8eb0003c080089f003bd88034080011b080015d17e77100f80a352000b808000b308000c50508b10126dbe34c00aa080c14500797082aa0bb31400a20c2b080050080871d006028804e08001fd01f57c803408226250001bc805a08000654cc9e0809808001eb0aaed0810c081452b000d08800c08008dd0c09c080540801cf908ca48800e9316dc000c08053ff005b4c801008000a70c1e6c800e08004eb32fe58803c0801369011590811e606fe4006235f830000a0217440038,
  0x8133d9003368800a02ef2c0008032b4c009c218354000408012b9237d44803c03eb14001408039eb03416c8034c2c61c0018080b11f00384c806e7d1880032408012c10019188132080071f03e8ac8082080154300e550804208001752478cc808406d50c000c08921b900006c821c08023c50167dc801a080009d0283c080184e4cd0000408065f3000288801e3cc78c000608055630018c0800601aa54004e0d8618002c82234000663ac19c00d60803d97003678803e5cd0dc0246080006524b3c0800a0813fcd0003cc801408080d700494c80a8080205f07d384812a0800067080011581366100ec556b2803c00be0b80012a14be4004608058a90003d8801e08360310002ac808c1e2894001608003a9009e5880382130b800940c0fc00036080139d002694802a080020b0800407007b01007e05b7ac007801fd4c000c08040db02816480142a74140060,
  0x80035b00e94c800208009f518b7a0804012cea00038080db6b0012b080e205094c002a0802a6b0037988032080028100b9448046653b08004208301db00069c8018338d9c004e081fba1000d98803c0804f2d0005a080540804d1b010f388012080065511a5f481883ab5fc0042039bc00078080119b01a450800c0817b99000e78800a0cf57c0048080079f009c8480065030e80012080b495000204803eae6d48010c08070ab00033080fc080cfcd000258800c0275400020080c221007280805a08995e100002c80120802bbd000c28800c08729bf000070801c08002b3528fd8801204a5ec005c082d2ed00092c8058080e3390008ac80020800be9002ca884ea084a13100012c80540804ed100548480380800fb300ccc4801201a73800180801a0309b608804e08010a5001cac80580808ad1000e1c801a0a9015b00000880460801e6d07df4c80084a04f400283472ec025403af7c00fc080240b0132f481c2,
  0x1e82dc001208013c30029c080061ed8bc00120ea8500268050340003281427c035e080092f4001a0802c1a8cd8008a09c254005a08095390051808058080001710fef08026080ac1500092c803c0888fd500001c803625dda00010aec480003c26bba8000c08014e7004dd080366452ac015e080098f003758808a0803a1f00061c8024080beb500527c80461cafa0005c792548003c0800853002cb0801c021e2800380860029000158800a16134c0026030d58001e085092300004c804c08002dd026e8c807802eb840128080035f011f5481c2080493d000b50803c0af5a2700000880460ed834004208004eb2734688008080e87900204880ac080006508000a30eeb61003e0ade84003c0d660c01aa0c94580360080051b00f8f8817a08c6eab00001480760804d9b005fe8803608004cd08006d30067ed002a0872f530001388060081bc3b0016f8800cb4b8e0001e,
  0x8e14a801100800ec30832b880d0080229f009df884a608dff4000a08000e30800107018679001402e6300034333f4800d4080653f009ee0810801f3900066a69244008408009e30ec4a4801008d4a470000548054080026500a314800c483c0c001ebfa7e000aab37eec006025bb74005203e118001e28da54001208059e301a83880501159b80124100001d3677a080b0c41200002a09b99c00341e6c54000208005d11408408028054750007208ec70b00002480e008362990001ac869a0883dd90000a8803c080014b0800257087661003808116ab004b7080520840cd300003c801e0801723170f70801e08011a50010a4805c2956cc00340800fd9033f9c80420f8d9000b614635400062da3d80046267fcc003e0801039023d70800a080024b01e0b480140f36740028080089f7a6afc802a080b7910004508078331ce00002074d8c009c,
  0x85912800e06c4d4800105a6528001808002ef01198880200a0993f00000880300802dd3001cb8801008054eb02c9288006a2bc7c0006080006b123cc0801e0318e4007203e82000600b1c600012080540d00a1ac80a2032988000e037de4012a0800ac1001ae88026080239506110c8082,
]

theorem S0 : RSFrame.seg 52065302000000 52065302997976 0x410400000110500114000114100000414410014410104104000000114104410405515511544115541115515155554555555555554555555554555545555554515555554514555554555554555555555555554514555115515555554515515555555555514515555554555555555514555555555555555515515555555555514554555554555555515555515555555555555515555554555555555555514555555555554555555555555555555555555555554555555555555555555555555555554555554555555515554555555555555554555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555554555555555555555554555555555555555555555555555555555515555555555555515515555555555555555555555555515514555555555554555555555555555554515555555555555555555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065301991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52065302000000 52065303000000 52065302997976 0x410400000110500114000114100000414410014410104104000000114104410405515511544115541115515155554555555555554555555554555545555554515555554514555554555554555555555555554514555115515555554515515555555555514515555554555555555514555555555555555515515555555555514554555554555555515555515555555555555515555554555555555555514555555555554555555555555555555555555555554555555555555555555555555555554555554555555515554555555555555554555555555555555554555555555554555555555555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555554555555555555555554555555555555555555555555555555555515555555555555515515555555555555555555555555515514555555555554555555555555555554515555555555555555555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065302 * 1000000 ≤ n → n < 52065303 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065302000000 52065301991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065302 <= b) (hhi : b < 52065303) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065302 52065303 RSData.cov b hb hlo hhi
