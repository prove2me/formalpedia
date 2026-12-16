-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999785
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:41.185643+00:00
-- url     : https://prove2.me/submissions/24aff709-b40c-4d68-aa76-d8f33ab3c7df

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999785. Every even n in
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
  0x6a9b4002808001c108b86c800e05249800400899bcf000018800e08018eb001d3c803404500c00240802a2f00fdd4809608000fb04128080980800e57039470814a08313150001e4811a08097b700272880dc07b6f0022408004690c0c58808a07781c02d008000e908000f15578b540cc0800c89004b7480400800313007644808c0211f4000a082cb13000930804808004fd13fb00802cb7c128001c04de5000380804c990010008022087180d0000e480421c6ba8006e2304a4000c0806b410028dc800a0800a63429a508078813e4000540808c47001968803011b518001269f4ec000c080634100342c807e080085306a500805a02094c0006081f8910000c080140800281061568806c971840003c52ee48001e56a80c00b20828df5000078805c08013c300313080123ef9540034100b54001e08000292ef968803e0c2cbc001c0800f43250d4c803008066f5001af4960e,
  0x685dc00e2084d569000030800802a680004e026ffc0004080077308b404800808011e7000e14800608006df3c6d4080de082b3d50004c480cc6a894c00580800c6d01245c802608601c7000050801e08006490351c48046080027701141881584adcb8043624bacc00381428740036080148d005110801c0801723039198800c0800d2b0034e0800808012b3004b50806608000ef136e44835a01e910001c0800167080018500c709003e843f8c000a080001d08000e31a4d99004a78287c00063eb8b800160801b550091d4805c0805d95000634803a080035b005e5080500800df3005ad080100e6130000208020c30140b480220a4028007e0209f400f004223400140a9fc4093a08035770355b080080ad980002aa2cf1c0010080d1870001d4801a15657800220802dd3000f84800e095828001c04e840000c08008234bbb9880023f6e540004080e1010001bc805c,
  0x85790b000078802a080247f030504801213f0b000b4080052900994880de0801c09055d0480500801ad503ea2c800c0801e3d0b948c804e080006b080007122a0f9008808022bd000b288006080cd15001c74807e0802303000780804408078ad009868801ebb0de4001807014400640800191080020900906d006c0801ecb15525c8048080029302b44c87109a3fe400cc034edc01206131240046080766900c8b8806c0806085001e0080c8080088300ec90800a0800e3500263480080800557047674800408013910764f480029af3c0001866ac700040080028308003fb010351000c0802add02be788056029f5400460800397005dc08044376618000a061f74000c2d828c009e17743000640801e170012a8803215cb3c002e16d4a800ce097a2c0118662a2402ee10446001200800e2f65082081ee02e04c0046081c1d10003188030021138001208005112d7f74801e0802a55001b188032,
  0x802e7900ab0084521472ec01ce080501b001ac0808208004ff18fe1c8002673a38006c08007cd02ea20803a71460c00ea08006530072a880244af790003008000e9080010d031051003e01c69c0012080013d00e110804608012d123a60c80060800bdd045738807e08002ef07199480020adcf80028031fc800021798e4001008005b300aa64808cb3d1fc0496080007f080018517b501006e1c5f4c028807fe5c003c0859f45000094802e0800a6701ee40801808007130047d0804e08000f122db5c800e08003f10800755006779001c0807bf10002a0800c300e2800380802275119338803606277c00180805633005da48046080179b01a19080b65d4f6c000a080ea4d001950805008041f900e4708022378114017a9771a80024049f50028a6a1fd400a22c418801900804eaf0006188108080cf7d0065588006080c46f00012c800e0804bdd0008608018405910002e75309c0006,
  0x80509f000454802a100005961d758802a08f17c002e03f5b80036581f9400f00a21ec003c03228c015e807428006c0874e510000a08064080bd8f000438800c080008b36a80080322403ac007e1de120000608072170004348046080091d0f9888809e11897c0058a3749c0260189664000c080038f007f6c800a0739b0006608004d50cee7483b608476dd00009880ee01bd14007208002dd0da9288014591a90003c0a97f800463f13a400120c45780056aaa4040064080040f0071c48056081a7d1000518807e080bae30001cc800a08005c90831a8800c08016552a5be0807a02029400c608061090179e0804c54cbb800b6080480b003e6c80a80850b4000a0800fa318e4d881b8c439b8004c081a30f00153080e469a69800d4185d400010070da00008080047f012ad080520801cb704fd948008b4bfe4002e,
  0x8037df017e60813808028670021d0816662382c00061b0df8002a95595c00440ba0d75000004801005ac24004e9e2bc0000c080263f002088800e080296f020834802e0800d216061b0800e0800d03002ac4804c08045e300b75480f602f2b003ec08d36800f676c5dc00220a798800180800e35213c18802408003970042f0802ca8cd18002803850800c80800f6b0601e880a6260ab40050080465d00db8c811e024db000da08036ad002474807e0831e0d00068080ae0801d7b120f44804809def401cea5d708004c0800abdbe78e080320800eb9037ad4802e23d5a000082027b000280a0bc0006c08309790004388054acd4c0006008021c102d00080a4080a213000ba881a81098a80090080156703df98800c0801369012db0806808000d30330a080220fd53c0114080a0e50091ec81b8080092b01337c817208008830386a0800c08000e52ac3a88026,
  0xc8ad400220a0470005c07e9c800d60f674403ce17baf0004607b09c001e200c2800f20e5f2401607f7ae400d20800593480ae0804440bc5800582a8808000c080013d00f0f0800e05453c003002ed14006a1be580000208001b706e5b4806602a110011a0804a0f00773c804c01cb9c00bc09ec2c01140803419002054806a080546d01d1f080020ba2ac1000004806a0801ee304933883200573b800ac03fc00003c0801f4b0019c880083e2118001e080e9b90018f4804808049d300a0b4800a083748000c0800c7714b080806632568c0024ceb38c001208005091ad7988006080044505d594803808e2c01000064801208122b30006f881386e5a7802a6086246100004c8022087ef230000d8801e08030fb0071dc8060080163300d70480200827e401ec08132eb001774821c0800b6f284ef48010232824000e,
  0x4c2a440012148560001408e8380024080ebfd00179080782e68400022082579b00027c802606aa90005e03cf9c002c091894013c0c12fc013401c66c013608158c5002370811a13490400380825a450005b4809458ce6c0024095861b00002480b002407c00121b8a38003c053440002898cf70007e08003d705fb74801a0800347017d40808a080074f01e43481923491a8014a054c04001c080042d0f717c801a032c98000a0828b7f000c0c801e0818b150000a8801408034d300eb10803c080336b04c25881f81496a8017490ed40015c080017f7bc268800a08001f308005170088ed0006075b5800060804f1902349c80120847e4f0001f8801a08024f500d33c800456adbc004208005db013cc88036cbb6bc005c0801d4b00125c81ae0841119000348804a0808ec7001d8480460aa658001408024cd000c50801c08023f31207088002,
  0xcb848008e074874004e081331f000b708104043d6800420801ee300791c825c08a86a300009c80142676dc007002e28401701459dc00ba0800b11043d308096823ce401ae668ec800a40808fef00034080244f9d98000a080518f0005f480a80868f4d00015c802408013451e9c8480c00614f4005a0804f75001608802a0800425221034801a15b0f00054092f38000c0802f510014b08028080013901308080301af8e000780800a6f001b9080840bc9e800b001b00805140800665009f60801408257bd0010b8809a0804c7903e96480083a4fa4002424e78c001608021a1001a40800c0805435024d0880080801615034aa880820898f2d0000b4804a7118000060080008308001cf0b57c100400800ab530984080240e7f1801c4524d7001cc080012500eb08807a2c168c006408422590000fc807e080003b169c208026129524000a08000530444c0807e,
  0x80204705f7e4800808000ad04571c8006080c0d3002d708046086ab5b00009c824803d8440088b003f401b81a5b4c001e0a00d800762b5dbc004e08000c708001a521edf1003ec87bec00d2516d3001f2023b54015cb70374002802bbe40018080f25700351c802002458c002208b9b0006808489a100004080d2a9985c000c4b7604002e080021d02e8d8800c080010d00fbd0804e0800053080016f1c49f5001805b4ac00180a1151100000c80cc2fe1640032080059900c90883520812619000234811478b4cc00200800f5b07402c801e053b1000be080028101566c800e08013c301eb3880d6081d70100027c81c808000ad01dd2480f001a2bc003208001e70078888030080014b033f9880120821e290012d4803c080288109a2f480342415840084b2abbc00380436ac000a080012508003cb01696900c608004a30874a4801408008690051748052186a500044,
  0x80010d08004cf026bf10006081235b0001548052a7d720007808168bb001fb0807408003010cf208804808086b70002f8806c080006b09f32080100315c00012350c4c0096195db0002a0800b9901be1c803201e7e800d22ff75c000408013370029ac804208262c1000e5880180802543094a58800c16b84000d40806a3d0040b880c0ae5738003a7727dc00600800e17099b1c821ec64eb8002808018c70b731880f008068bd000258807208045310206c481fe080125305d55882c40804f49000930814004a5300024c6f0c80060776db8009a0573e4002c0803e29001a8480661f6090001c08002233d6f38801405f1b0000a08156610002dc80080800bb706e9ec800a08000a70800269076f9900260809f61003fec803c0801777001aec8070080038f005424808a0d22a000fe10f0c4001e043fb800304e2d98001e08242ef00035c802a01abe8000c5a57e0006a,
  0x9b5e000720832f5100075c8002081ac0f0000c8800a080022d01c674800c02465400a208008e9172638800e028cb4000a08a4c8000c430f80002008041ef005740803008003c703bf60807007200000120cb2140018041e8c00240800fa1014c948002d2a9a00052105e4c00180927cc002a08002590e5e48801224a0140024078fcc0060255d14005c0cb66c001e0800d2b01287881ae1ac9340494c698cc02380801b2f000b1c801208000110800083392101002614d2a4000c0801ac90158ec801668391001286e5ea0002e0801cb50014f480140813a3f0002b480ba311ed80066080050b1ab3cc801c5716ec00300ad1cc003808431c900007c800a157440004208052db001284802004ba6c004e06e320001c08003c700b86880180800c2f0c0ca880380808c9f002e58816008000d308005030226c90080a86d28063c,
  0x8009231c6fe080060802b6f013f8c800e309d8801080800a93001a98806436f4e0009276c5c4002e693c600006021804000859f53c0036080982900afb882c481457003ca08013571b876c80fe92ad0000400843849000180826c03282800342754c0001402fd2800760801eef03a404806003bd84001208002690d2408800808026ad00e6c88022086ccd10000e480360e3a1800180827deb0000a88080d9d3480040080017f033c1880081e9878007e05645c007208083b1000a88805a022c0c0070080378d0018848012706830006c1bb8680054832b900008061a60002e2da8e40024080dac9001fec8024ae6bf4009e02f06804d49f313000d8084fd470000a0807008001990669c080480800593bcaff080300802225000db0802008303dd0006b082400809355001a90802a3c24bc002e080acf9009c608060,
  0x80058f00f3808010080064d021a20800e101c6c00820801b4f002c4080180818d750003f0806601a2d4002a038fd000480801aab011a60801aa04b3c00280801f0d00e394804473bd94002e06382800500802b3f000d58803c0801b2f08cde080100850a770003c08054062f58003008221b1001098802004f16800400800d2d0013c880240ebe90000803f320003c08021b3011618806a08370b500006c80384b796400220da2e000022c086c003608542230002508772026a0c01b25f81a800180800ac128bc08800c0821a630000a0801628e414001408502b500005c800608055ed02e6c0800a04da9c000242cfe8001608029f300bafc802008001f302030c8010080786100a1f4801202d8580014166d30000c08009a96c0d1880340801c7307e75080260803f37000bcc801648a608000208004c709d7d4803648c5a800104f66f80054,
  0x562ee4004a084a6f30001308046080127d00309c800608005d10f2238804e0800dc90f3b3480e60a733250000108282080009717569c80e4080030142b48c80e808012af2d5604808c080014b07f1fc8004080c349000714801e0801241002c288030080179b009d98806c07dbe000080823e21000850800a063d8c001e080134f16d940802008007cf015b808004100001356d4c88012835224008041f88400ac664014002a08010c90026288054080ecf300090080420800d130910a480061bd4100050082a20900023080ca0800f5b0074ac809e9a8d00001c08cb34b00004880021d3c74001e080431f04b208800a36b514000e08e2e2b00006880e4082fdc7000070801008052c3005490802c5bf50800109196f80066081d4710010a4800208002d700720880c40f68a0076408001a3070dc8806c063e0000840800dff00ae38801e08033f100fc44800a08001a5013e48807a0eef3c0076080004303676880a4,
  0x5116000660e560c000408173c90013d4801408032c9003ab481080807af50002d480a0134b5c00de08000e30d774882309708b80132081d8eb00076c80a00800dfd22b99c808c2a295c001c09a537b00000c8050080b23f008e84801852d3bc004c08006df06182480a208248800c011e5d80026054a4c003a081007900013880a2080170f00b52c80fc0807d03003144801410554401f25492f001f2059a4400a01e0324000e0805cd1012bf08012080dc9d007954801c3d128c00c248ad90000a0800257566a3c82c609aa7eb000010801210e80c005808012533eada4804208122ab0039d8804e08007c30025ec806c080669b002f94803ebdb608001202aae400221e46200060080153d012de0801e084ed550000b4803c0800617143afc80180800ef90023348056083c4d9000050803a0808e7300db54802029791c00040804fd90119dc80b401f05c0024,
  0x83a42f0001f8800e0d5af4006408026f50008c480c008003f1556374833e099a480004080080f275f40803808004c7132b308016094014003e01ea8800580801ab100cf4880140eef90002e08041f30009cc80ea03276003f01d84400048023a300032080130d0e689c803a080095f0f9fd8805a0801df912e3dc807a080152b003ef08010080222b003bd08002080606b01f1bc800c08005990062bc80280b0a0c003808fec2100002c80280417b400140ca76c00ca080009d080015b05ed5900c2ce492c004e1f81e8014a08000df08000fb0d92a5000c08e62ff000074800ad4161800080802afb00995882f4080015b2da9908088080121d02754080620520fc01cebc8fa001fe0872bc500013c80e20810675000960801e04106400120803ffd004d408024080161b2789888014285c500064039e280060080009711bbd8801805152800300800653004938803c328ec00050,
  0x800089042d80805c0800c95070e38804c052170004a02ce04001e64dd20004c03a4580014080283f000e60803a08044d70487a480485451b401da0464e8007408001fd049c0080460caa1c007a0b37800028080074502865080300803143000ff080200800a7b01def080ca0801aa7006f6c80ba08005d54a1078816a080006d08003010fdb05021a100002b75af80809632dad4000c38fd6c00022155b800244fc6d00018080049d0115c0803c11b9480030086828d00014880ba0800b890027bc80400800aa90017f4813825c74c0230b4d7240060081c36100058c801e0fc6e8001e085ae570000dc80365b6e80004062a600007808f7fc3000030802008000e51c561080b213431c00181a808c02d6080096b0033308068083f9eb00034080c0080063d003ec0801256e2ec00787045e400c6080002b080046313b6e10016cf13bc003c0814b1900078c802a,
  0x1e08c013e0f0ab800060800b570027d480040815c1900291c8018d3aba400661d020800421c113c00140800f532c69ec80b2080128f06019880540800de5004980803808015b514b6f0800c08032cb0013d880d609d4cc700000c800e0804aed00c610804002a570000608000b508007c3015865001e0800265689568800e080043f03725c80a8280dfc038e0800d2144bce08032080114500170c80300801bd914d4f480fa077c880038080003b03ffb8806408096c10050d080c63b19e400e408004bd01118482522b70e80008080026b080067f00c939002419aa20005e08005cf003d5c804816cbfc002402c394001208149f3000f18801a080122301267c8028091f2c00a425e27401080b87c2f00000480f0122d4c039a0800b5d0017b8800608000890bf61c809e63e6f0005208002cf03f4bc800c28089c0008080e32300010480180a705c003c6766e400540a1ce4018a,
  0x8107e70052c480820800ffd02cc10800808005c928a180806616fd24007e39c268001c01c380001a3fcfd40006080096b0080c0801621fe7c001e0da53801460a76cc011e080ea1900621081bc66df68003208001f314f4f480060803c8501b368807c080004f03069081287dc6e00166080a37300039c82f01df51c003a08001d300e040801a08d76c001074cdfc001a081a5cd000ed880040bb9b00080080239500e710801008000b5037a10c00c0801c2d06c318800e081106900052c801e08033eb0084e081960803127000bf481a6083a32500062881b6030fd4003a93ca08003e06dd44003624fbe0006420be1800860832e7f0000ac802e080124706ea308036080007f080013705e50d00180a275c00e60803413005b48802808000a30c5d18801a3fa95400fa082f01100033080c8080227f012ec0819208004a9006e8c80dc040ca4004a82ec1003c6,
  0x80cb3b002df48072082e62500012880d8082ceeb000068804008010b1343038809206a9840030080033b02163480660801faf00b4f880f40802467003ba080ec0804307005878801c04f4d0005a080138702c0dc808c0801ef7008734802a024f7000faabd41c0026519610002e0801529002124800c1000013080004767f5fd00b4080e4230065f4821e1000013afea788124102bd0018601fb8401dc0802dc7026a5c80160800bb70024608032038e0400242906740070080042505490c800e01a918005a08022f700a984801803ce6c0004d99c7400d434a0a40060189584000a0809cbb000690809612f5ac002008001993c99a48082080e417000a20809604d0c4013817853c030808000350997b4803a080364f01bd80801accd664003a04d08801f21dc9dc02823266100006080078d08008710026c50072080044900ed008080080023b2e7c00800c08006a3179638802a,
  0x846ccf0000dc803c4c516c00524be4a8029408003710ae4e080fc081a681000d388120322a2801e80800d2d06b69881f6080009d080035906d58500142a6e14001e0a5f96f000008805a0803bf5002494806a0800059392040801a0cb1e6b00000480280802c2f012edc80307c54ec00147251f400600801ca5001dcc8018d3b3f400fc080a9430079b48088c96864000ec74320000a0800115018d2c801e08000c7a02e708014080079f0d43d8811417020002466ea11c0010078d74002a52ad0000840800ad90028988048170a7800ba08012d13cc06c823447bc2c02d6080064104a6a080320334b4001c17d6b4004208082d50027c0801208022e10536948042032a18001e47d24c005c09644c000c08242ab00025c803c0de374001e3cde9800100813bbf000108806e2b324400360f22f00082080013d080021d05a69d01dc13331c0204,
  0x414e400320816f930002d880d208052eb0005cc8034749dfc005c080549d000574800608598800422e7e9c00281f53cc001a08000650c544082f208008dd00660c801808002cf0f39fc809008009a900cdbc8242080016700a02882d0820028001e0809a1b0001f48048020a7c001c08013d50256d480260af6be5000008801005da08003601cbcc001892019c00140802ed300337480a008003b902184c805c06def40036757610008e081500b002454812009e60400383e1f640082080021d228600810a080f13d000e2482380959c400380988c400240831a0f00006480820495c0036e0801e2500e5548142ccd62000ae080a913000a448018080d5f500044480560800713002e588018b741a8005a08064a30142248028110f34002a0808ee70005a0800c080349d002e98803808002d7008378809008007cd102a7880480804faf0003c8803c62dbb00006,
  0x80e819000474802c0800f594ace9c803c22527400405829cc000c6f0a2c002c03f044000a01f0c80044071bc00010baa1a001e608021af00234c80a408001e701d3d4814a08003f50b3a988172080732b0125c480680806efb003ecc803023ef4c004007e3cc03d20802849000cc0801408009d9003568806a0813589000b4c800e0381280006081028f00128c80180803ba7002b4c800c5a2474004602e8a8002408000c1080038b034f81002c080010100e668800602335c003002e31c0034445c8c001e08005990080e8802629fc3c0004080127900125480c8080018501505c80be080021d17548880500800cbb00708881c2c1bc44004c0800e2703b55c82cc8799ec00d0447084012008012470f443480860800d79005ea880a8080fc4f0014f880160f126c0062cd48b8000a27b0ac00a2861a200018080263b0035d080060f5a0c0054,
  0x68be5c00280800737249f9c800e060d0000703cf96000180803e23066150812c04b408005008082810013e8823e080159b000f6c8006080261503669080da0800f4716142c80c608000b53ab29080ac08019a9179bf880660864b4100006c804a080135d000ea880362b2a6c00288f12dc0024311f04002a08042070014a08116080094f007a14816e080026b00ed6880641ae8f001bc01f00800200261880052080281b00096c80320803ca70020b0801e1476bc000601b268004008008cba8b5c880e401c2000002080048b92ff2480940800833030b4c80200803ab700e3fc801c08001151e8d5481560921e8f000030816e08001850c33b480cc08414401464b56b00022080e09f000d2c801a0d89380042040cb4005e23b1b8020c0589a001720d610400f8080020b105b6c8214080259f03f834803e4edeb80006080179f002abc809a06f4980006,
  0x80101f00225881aa08039e502923c841408176b3002bdc803407053c001e4800d800120802e5700161480384a434401ce08001c985f9a881bc0bc450002808000e308004bd0114610092083b3d70001cc8004080045d040f1480060866617000078804e0801d7500987c803c35cafc007408013df0017bc80100482c4001e08004c104353080320800119094f0c801c08f67c005608001751fadb88012075dfc00060802a4f001c2880640800a812e8b70801e080c77300231c80062c9e68004e01ee7c00960800edb0093c08012080142f111e1c801e0800049034da0813e080076100b664800c08001af05df0c82003fa9c40094582654004a0fca70006c08003ad017d08824c080141b002260808e14c0ac000c3dd73c0078182934001a39b638007c100011507f6b08042081fed10008ac8078082a45d0000b4826c0800b2d00aa8c805808116db00024c8006d1059800620821f53000254800c,
  0x80669500f308810233b63c031e0800ceb0219f88354dbda60001e0e053c004e24105800040806b11004bc0801808004430428708048553200000c0a8888007408000b50155008016080074b02a0e4800e0520d800460801b550794ac8080089600d00001c808a080040f005c0880fa080098500279c8008080091d016a3c801020facc004e08000b502f9e8800608025e100faa483f60804e0b0106e080ba080037707f14c83840800e5906ed2480420481e00060080001708000f10f3a21000201b7ac006435a4d4001a0800083020ba0801e0802f81000a4c80420801051114020803c0513580088ac2d08000230d5640046756af8006208a1a7d00006480040b136c001a080944b000208802aaa4a6c006404bc24006280d8d800ac0802e1f000570812011d8700002080096b01e8ec8006086bbe700004080360e8b8c0058080163909e37c808c08002698f9ddc802a,
  0x8000b309c488810e02f564000c04dd34000409b79c002008012bf05e6dc805e08027e30019b08018038640000e08008cb0077b480b20806a910003c08030080749b0016e08002080247900265c813e0974089000020807801e1d00340080d16900249080122e868400066d794000300809733001560801a08009f50021bc800a0815719002688800c08001a30663008096080098f00756c807802153403360800059080060702d4f901d615880c001e0807faf000c1080580259e0001408004fd16c3a8807008a8391000018802608038dd010004814a08001d3091d4880160800dc900246c801e59be90003267783c00120800f432d0fc8803c0835077000050809a08005bf593a0c805a08544ab0002b8800e0800737003acc807e0800df3002830801e084828f00037c801c080413300cbf48048080177b0027b480560998e000182602300010080003d0e54708030057a5000d80806a3d000d8080300809cfd00b460814c,
  0x125ba800300d9d68006c080033b08d400801608b83c001a2892a0005acd555400460ab5a000060a2309d00000c801e0808023000af88012080110508ccac8044080010709c824806c0a521401e60807ba1001d0881da08006fb0030dc81b03ec63c011a2eac80000a08002a1008d6c80120800b89a85fe880ae080138101abec80aa0865497000088802e08001cf06cf0c80960828015000a50801e08010913828cc802a080005338268080300800029080011b0cf121007805343000200801d6312c8308192080128f00b7a480040803209008724802408001751c392c800e0801cf90066208028148770001e080121d214af4809802326c0096080009d087758803c080292100fa0080400a7b800018023850017c08007eb592538805e1f21a4005608001c95cad3080820841b3d00006c801e0248d0000c080001f6d3a58805a03492c012c02b1c40072118db801a4161fa0029c,
  0x80020900b1308018080032b0062a0803c041aa8001808007b50078a8801e08011c3126e04800c0800167066954806c01a46c00420801543003a38800e08000c10194a480044db77c004e08004b100d5488062080033b55d7f4800ad7d9f000ae1e1c14005616b6f80010080010d012648800e0801807002714804058aab4000628c56001b01f7e800342054b94003608029d5003e10802cc92f18006605f4f4001c8cdfcc00200c078401264a0cd80040046ff8006c080143b015450809e9ae0c4022c080788301b03c80c608035990006f0801e3b4b6400624c2d90001285399c002a15a0180084d717f0000a59954400080801feb03beac806608005cf9be6408078081ab2d0006b0802e0800175080079f00c2650002080018d166610801e080849101212482d41394340032061ad80004c6966000020800209092d748072,
  0x857e650000c080060a050c00360342180002057a6c00369d33a8003a04788c000859aa9c0046080017b027b28843ac3407c04600800eb91e213c809c0800757a48e3c802a08000fb0800125011b9900780800dd369610880480ea3480024080068301b0c0802a08073ab007a94800e1913f00022080011902dedc804a08079af00c608802e08002c508004cd005e1500320804261000a48807eb531d40018121a440040080165521ce1c801a082a21d000098805e93ec6400bc0557e400ae08012af014ab8813e0ba457f000004812a040e480002928714022e0309080264114eb0003408003d70043688012843ffc000c0e06f4001e08000832bf5f08012084259b00018c80480800cb303495c800e0801aad018460802a080658d000334801e2b6ab002e87771400078041dd00046080631d00066c801208018d7010e60800c20fce8007e080728f004e84801e,
  0x50f1ec002208008ef36ded880320800d550065ec800a080843b0012f08062080159b018efc80d01f320c000e08014d5028850807808002dd080033d01468100840ae12cd00000880400800125030be880ae58d97c00240820f5f00009c801e085c1310000a88002a2a72400640800b1b05940c80180801813002eec80060801ba7025e9080667e6a5c00420800089080025102d6c100543098b80050080113903f8d8804e0800277009d6c8004363f3c00425ccb5000120cfce4002a47d0d80134081e97f0007708822096a2bd0000148016080013d2c5200800619b71400024def900022021d4400c608034f1000ea080f208fe0c004e0291e000100801a7d210a8080380e30f000580dc9e000143c41d8001c0802903007800801e0c55bc000c032cdc000c080010d01f9a4801a5d1ba000842983b800100801b591980a880060800c5b02294480087e7d9c002e,
  0x810f51003024803e1d9908000c0800071080009702e3d1001c080006d08002690df54900c208007bb1747b4804c08000bf0492b480148ab2040172080033d0962d0804808002590147c0801e080028d00929480500800ffb03533c8012080cea500104080120806b3900025c805463a41400e2080163d0160b0805408040b1013f68818e0800ae514ac94848a0801e13002e0881100803373008cd88012080580f0053e4802a08002cf061ac08028080075700b2508036080cfcd00069c80901afb5c001a3bccb0002430b4680004080008b08006650388e1001e08014a10025a4802a02ed100086080509300065c800a080076d00b610807809abc000120800065023a9c80022ab158009608003c700b54c80460800101013f2080f608089ef000294805c0800b1101046c80068adb1000ae02bd44002834caf400380556c4000a0800869011a00805c33b5a80066160294009408002b3013e0c800e135db8025208064210026cc8474,
  0x80022d65d3d880263798dc000ad7632800025cccd400121e0d30007e1beecc000a07ac40002078140000165efe24001208000b5080031d0262510002083594002a08052c700099880600801b23009c6880540800f7f03f850801c08003d7374d48801435bd90006ca4ada8020a01f2c4020a1405d000180800d850016a0806a025c1400a4d5016c02703879c402820808f9f0002e08042b4373c00121453b8000408000e3019e30800c08077c50100f8805408013371ad5d08042080357b000444801a080017b6f81288036080cd63001564803a15b2080002080009d080015d2fb01d002ebd2838001e04b654000808026d50005cc800404fe3c002408015d70019d48084085fbcf00003c80c60800b03197ce881bc0801a230132308192080284900bf3480069769e0008c080474b025738810608000c7017f9481a6080623b016cf0810e5a72dc01a8,
  0xb980ef00000480120808215000c38801c0805a67004bf0812e0800833003b8c80840a199c00760800241cdb4e0805c082301b0001e8803a08b5e6b00006c800c0a50fc004e3540c001040b78d803820800287a7010c80360830c8500037880562e31140012aae658000a08010f1011fc4800608012d1004848805ac8a7140062065da0001c082327f000168800e08059ed01cfc480a015173400c60a8cc00024061fc8003e0807c1b00a0dc8028080ab5b001a7c81bc080038b005b8c802cd5a7a40042054c28002803f6a8004a0816d2f00016c80d223ddd00054cc27f8005271efa401e008000e90800115034eb5001a0da570001c05b2d8000c08040f7038040801408119990002a88052084b6790000e482ee0800257913a2880b0080748d0048b880fc08000ad0b98c0804085464004025fb644001e0807589017e80800e6158e4003606e3380010,
  0x23af001760800fad00bcec831e13fdd802dc08a4d6b0000708010054c90001e08078e5000294808a2800003c2c9808002be0424000a08001df1a9f28804a350924004608068d100091880065437ec007a08022850374c8818406b1c0006e08011d70dc154803a080015102c6d0801e0272ac00541d3f4c004401b314000a03b5b0003008023030119d0801e0843a51000204812631000800f808eeb8010e08000c5038c0c82ac275f0c00c408000d3038c34800e100003d1a9a8080400802ce30099008014026af8000601d38c0006364840001c503238007e032de40018a5eae4026c51445c0160080011b02ad14812e40e5f80046080501b00e54480120800a490145c8802630d90c002208002692dfee8805a100007107fa648014081cd6f000b7480480801039012e9c8042080803f006e7883be08008830bc1fc801a044d28001e,
  0x80046300361080a276de340076080c10100924080687734b000d2163c7c02c221121803189dffc8000618e4b400140809d3d000b84806a08114a7000cf0805608024bb022e348166080019908001cf02d919001e99a8fc00ba6fc3a800060800d0f0b0cac804a0663080094080031d0f1da08030080297500a8c08002b22584003010c624005806e79c001a08001370176c88006080179505db2480840f3e540064081d9b70011f4810a0802479005f0884386729e80340623ce8003e05ab9c0012080050919e448807804be38000408001f70309008006080041b0b6f1c801208004e13eddb0805a0801511023b14806e080009507ec4080280801253096f9080020c925c007c080a8c7000abc8024138774008c0811fc900251c80d608009fd002cb880320803e8700ae2c80102a1674002a08000e9032bb08084084c1330004088014176860004202d8fc0046,
  0x8146b70001a4802c1cf70c0012080f0c50007188030082f0590008488078086b8b50000288228080377f005ff882f406f050007c03ded8003c081bd250015008002a14ecc0054084402100005c804808009ad002bfc800a0800067022dd08066021384004e081b9470005288036080012508001b701772500266c4130000a5d12e4012e29daa0000a08003130074348006080074500e1008014081357f0001b8812608321370000748220173844001e09e490002a07d424003608009a3309c90853a0800b2d00512480320803dc90009c880600c36f8001e0800fbb030434801803920c006c0800151018d1c800a1924e000b4081fb0100007880021dcb84003408360e50000e48008080281300155c802e0800c2500fea0807e70dbbc0062083da0001e181cfc005208055d901c38080065a9eac00e62cb7a800de74a73c001e082875700011080e2080074b014bbc803e,
  0x805ba3006e48800608003a9006464801e080065b00253080540d4108065a0801f75036b14803409baef500000c80da0886851000028805809fa61b000018809608087b3000fe4808425b17400020804505046150804c075888003271aca4001e03f6f800660802965083d74807c08000b50db264800e082ab9b000058800a0e78340042080d62d00060080301d0160003cbc0028003eb0f21c00061c57a00036080463900040480463682f800d2080044936b4fc810a080f9a3002ad0807808015b5001900810e080030500c8b4801e059678006408007cf32226081680782d004c2081d17700063c80f051e0ac002c182314004208071cb015f508018080443b007e2080100460800002a3e29c000c30cc740028080177b000c3c8002080babf0001f0812a0aa5eaf00000c8012080280d0354a8802a04f7ac004403189400f4971f0402c408000fb08001a30305f5406c,
  0x8006791a94fc82e808009850699fc80241ddbdc0162080862f001f8080de4ae1c400440801b23003a3c80060496d000b408044450024f8809c080010f5ad1b0804808029a1063d00801c08228e3000078815601c11c00740813c2100040c80101001ac00500bf95570000048094242d0c00325b6858003a08000df025e5480e40802b33007cd4803822636c003c115f54003008bfb7500004c817e080657100c318801a08bea4d00001486ca08048010025e08006034cbc00620807991000b5080060403c400a2080010d080026b02af81000409e8080026afa63c001c0801b0516344c806803d97c001c12bc4c00021f692800ea04ad5c00042e9bfc0032291cb8002a867a1c001208004190060108028080115903f420800808002c5b5801080460863ce90000b4802008007550ab31480280ab5c400d408842b300001c8018080a49300d43c80220803280020,
  0x80201b008178857edd04dc00120805c2900eab8802abb1e6c00041eb94c001408003fd01a354803cb39cec002e080010d02bc50803e0806e770008b4802e0806d9300295880980b2f48001608002a10d9d3480301fd2a4003c5dd6bc0048044d2400b608004c70037a8804008eed5d00001880683002f8004c08001e7080070900ada10056377b9c002e06e6b8005c47bf6000125b0b44007208005030046b880940802ed3000d50875e411c1c0016081097500034880201a384800420803ffd000de4804c08011ab13539c805406b784000e03d058003003c2a80030d84ee800dc08009d99735908018048600003c0800025080003b13a0e900120ad3f400d40cae74002e12cde0001e08059170013a4802a162e70000208270310000c480420801169026ab8804808003df01b7d8803c080042d03c14080ee0359c4005c067dcc01a8,
  0x804ded000b2880e404af10001408113950012e88360083d15700024881a27d09ac000208032cb025c0080420801c130b1b84800a7ebe68005a0292d4000c520554001a0528980066080078d003d54811210e31800bc60020000ee080044f32ffdc8096661728009e0af5ac000c23169400520800d8564a7008066080009702bbb482369ed5180070053088001e080038f092c04804808001191ee76c8068080c893000eb4804208007bb002888804609c377700000c8050080387100199c805a0804a41011ac8816e08034af009c2c8234457ebc01720800101052d40803202e0fc001e0800af10101e08030080260f00a7c0803a0807a23010cd48066080ab11000d80807a8759540028080223100c27c802411e20c000808010a34912fc805e080087102d858801a05018c004689ca180020088aa8d00002880340807aa1000540804408000e308001f7188cd9008e080ea89004c74820a,
  0xc328c0126080074f10e83080a00802b6f00189082720fd57c046e0802b4b01a4b0803a699b6400020434d8001c08002232592c0806806f2500010098fd0002a080008902cd9c8026d9d41000340803277000a68801216bffc004a08002b308007c300563100221a8bfc001a0f9458006a2c040c003c06e7e4007a0d8668005208053810055ec800807e59c0046082559d000138802608325ab00094c82880f324401da08051cb03b008802804d268002a0805a0100429c80600800a8100c954800c58cb3c003008006f75f049c838c49efac007009ea0c000c1923cc000c0800665011d9c805008004fd00f25480a80807525014bc4811e080076d006be880d415bad0000c0800a9f0039e8804c0800397004e00801e080056537b06c801808108d900015c8020021c44009a08034ff002a6081aa905d9c01700800125080020901cf1d007e0805fbd01ff30807c,
  0x8004a9493188801408003fb10ad5080464c5984001407ecf400b808010c101899c82ee259e3000aa08033730272d4808208011fb001578805a0595d4006808005e7079c9c800c08013d5012574817a0b6818004c0cde9000140800655180ff880400800d8172b3b8801408003f5180aa080e8080019100d590803208001eb0795bc8006032aa0001604df3400060a3e7800f6080004908000611e420d00502a4ae404b008244f700016481a2080103929c62880b608001c926bafc8042080d7110001188004156f0000060b99c40012082e4fb000150813a080059313a404812008001f700943480520800737003cd8802a0802dd300b5d480060610f800300801b9d002298800202a88c001c0262ec000e2628a0002808010250068d080060803ae5002934800e080013d0169a8801049a838000e167b0400a2080f0bf003748803603b95400180470d400340804f8700051c8194,
  0x8009eb0242b4803017f8f400221caeb0007808000e5019b00806808005cf003ef080041334e8024e0803d0300292481a2101e68002a0802605003d1480560808a7900b9d8801e0828af30000f4800466ffb4001e0824cfb0000d88044080103f0042408048082931b0000b08150095690016e11d4fc018603585801ea22eb34005602a508003608077d50011fc802ecf3960001edbe28c0002023de000340800ddb0b8548805608131ed0029a4801c93008400023fd8100094080032901e4f88042026ff401d4080127116eef480600846d0900005482520803ee10205988168080ad5f000588809e19927c001c0810123000a74800c07e93c001406c5d4005a08236d500032080a80802a25005db08060092350001026769000260808bbb007c5480787e17b402800392f4006608012470c118880bc565ff0001e0802f75000a9c802e,
  0x800293c38520804a0800f07022784801830a4140006080c02f000ef080600800dc704d710806602438c01f2080aced0015e08198030670006002449001e65c84ec0064080277f06b36480661c371000320817861001804803a080056543b4088002080233300197c802a0ab8e00042080399100ac1c821401a85c001208003d702e59080540802bcd00e118804455b620002e0feacc007201c9e00006029cdc001808004cd003924800c2fd63c008c1a017c006c08b528f00001c80d2b7cce800100811e2b000768800e01f394003ab59488003008010bb001548802c080b04700191081e057f790024a0800607174a5c80ec24e9d4001c080134f004a04805608006fda42c00803c0444c8006008339530001e8801c18a170004208005d1003bf48270081af03001d6482dc0de3cc00800801e01000f44803a180000708000538dae010062080011b0b36548054,
  0x8cbd7d000084801408010f12160dc802a033ce8000a0894cc00c208018b323512082a403d6f800120804aed000774800c05dda4000e080015d08007cd00da8100ae08023ad02a43c8006080085f0022b880822fcc6400300816e5b0003b480840802bfd0007ec80ce0807d9f000230822608001cd00d32c80d402f90c010608001c90226b0803c0266b80194080035501fc30805a080d4b1000904805e080045d0099008026020cec003a080107b00c540800e2499dc0028080018508002a101a3dd001a080006d161560809a0832f9300063c80bc08000831df7a4807c09b05ef00000c803613c6b000500a25b0003c0800277045928800a0903ffd0000248020083e41f0001048058224d6c002a080332b072420846e340af402c428ee0400200be3b0300000480220844dcb00031880660800a8b0df3a4802608000b507e8e08034ad97d800c008027e300ce588042081ccc7001584800e30971800128aea94000a,
  0x88ea0b00005c82560800061151fe082b208008e18eaff4800817f9bc03280800599024ce48098080049d02b5ac808e081595b002eb0804e0800251512dcc80189075e400060801ebb061788802c0d15a0001e0f3c2c0018080c03700135480780351ac00a008ce56f0000248086068648001c2fa30000300800e2100e0a0805008000890800139250401002a6e5bf4005442a87c001e076858007c0807ba1002a9080325f77cc00180825709000194800c050abc00b2023ac000320b786c001e5d332001a20805a4d00119480d20800139040218805414b05000a49ec5b8016802850800340829dcd000a508336090141f000024808c080b1b300598480a2182d28001208b174000a95e710006208008ef006c5c8012080062f09ebe8800c08006470068b0801208000950419fc801e277f30001edb9cc4002e080552b006138800e080314500d4d48064,
  0x80385f018764815608000fb040d8081a8ab693000e018ca1000100800493594d5083aa1ee974006c70d21c00ae080006508002770fda190058080202903cdf8804808044db000558804408178ed000100802a1c27dc00a00dc9440038080068300ae4c803a08d823b000018803e0800065080019922048500a8080cd490003c4802e08072170002a08054080045da4dd68803608003132f532c801ab67f0800040800ceb0185d0801a07ce4c004c0800c8950ea94813e085bdad0000a8853c296890012c0bc6780034080014b02bf50805a5666dc00140d094c00764577280038081be530000b880520800239009bdc803e0f4bb8001c0800a631c1100800883cff0005a38779c000c0800119064064808408186530004ac800a0800dc70033a88030080083f01d8f880483ac098000608121730008f4807808b9ae9000054806665a27000360817819000264803808018e50037dc803c08008bd001cac8018,
  0x80c29f008564801c08043ed006654801e080013708002570122d1005c1e70e8004e89b66c008850d3b4001a08675ad000038800408054710142b0801e0800cb905e3d4805c082909300008c801208055fd00078880060800679025984801e080048156e8b080360800d1f006ba4802a0801c99040c90803408865cf000108809606bf04002408017cb0013d4804208039a1018690808c06ed08011e0801021003c3c803087d43400420803d03007ab8801a0803fd3032cbc805a0455b00076343d7c0402485f40000e21b71c00640e799c02222dfe5800260801cc9001dbc803c080bf710040ac801e0804d6b00ab58805a080c197000f94801247cfc000360801ff300301480040801c4b009c6c801e0800d69002310803208003b90048d4811e021db000c614793c0012dcd340008c6fefc8001e08006c5006a7c804008a9c9100002480260800c831af120800c0985880088450d080026,
  0x801b6b090d4c80249d3394028e08004cf0c7760804c0801625002898800e0291f4012408017d5015dec804e080058108006fd0054490018080051700ee3880440a3250000c080201b007fd880421c601c0028080076d044f948068080016702eb4c804e02cd08001c08056ff0018c080320809e270032fc8016042f900014684688002a5a304400160800dfd0010f8806005a9d804b05594e800c2080898100638c81aa0804e0b0005f0808e08038a700060c800c0e513400561706b00004080f7bd003c188026119434003c080094f005e1c803c080020b02d704807e106db00022d3a9f4000c080300d0021e4801a01cde000403c25e0001e037be4000e080009d02b988805a01db4c00520ff69000a8080007f08000a7735f610612080042703b784800c0809e950027b481d0080029300737c806470341c0024ba5bec00300800acf11a654807e0e6478001a,
  0x8121cd002430803c088c1a7000048807a5e6a14003481c72c008a63be3801980df5d8003621666c0014081d12f000314801208609c70000a0804e080123100b264802e084af8700004880060858a99000294801e08001c9019aa080540806a67002358802c0801b591fa920802e0d275c001417647c001008016eb061a1c80360805ed9001c5085f00809efb0002f08024080035b1122688004080cbb3000ae08060080020b03a3e08090187500000e08008150d1ee480a6080358d03778880da085525b000074822608742010000a880300800005080048ba6dad90014174a30001e3197b4003c080819d0001cc800a6e7fa800440802285005540800408ff42b0000188020080009708005d50198c900062240fc004608001850817e0805403a008001e28bf6c00441e581c006a08268c90000608020276fa0007669cc3c012e0801b2f006298814a21758c020208148000600800ddb740f40809e,
  0x82a4cf0005ac801e0800edb016320801e0c8a0c0038080d939000674800a3a5720000e55c99c00180e226400d80b4d54003608019990a308880480fd1080028100001d08000c522bdf900242649900032073294000cadc2dc003c337ea400760800833004290801208006cd0032ac809208044a1007298822e08085b7000a9c818408001af01550480969b9cb802064a0ffc00d80804c0d0007648028098974900000c80780451bc0044653b84008a0800b57240f408234424cd8009c01d5600034080044308005110040c9003c080031305ff4080080800be9001c70801c080015b05f868801802c1a8003c0ecd30001208004fd04a7548026443f2000104f22400078080040f0927f083442db798035a6b314c001e0800137173be8808e08002690211ec802608160f1002270800404603800500800d85278018801c08003d1080074b0078f1001e080214f05bd4c8012,
  0x880fb9000080812a01d07c0066080007f07ffe0800646bcfc0032080016112769080120801e4f01b46c8070991074011c08069e5000a9c812c087b8c01ae080035f28590081b208006f100412c8004080739f000f2480440800e2763955c80300809c1100052c804c0f3cfc00420e7810004e0ab3bb300000c800c0800b99007ddc801408009ef00413c80780300d400b8c89f3400300801619007b2482400809a7500c53480840800239159e4c800e0800fd9002a50804206d81c004e083d2fb0000b0815403460800c008410f9000258801408005e7006fe080040801fa50430988036080beb1001434803258cd380052080060d997cbc80080ce47ad00000480d2a5ca70009c02c138003c08007791a8c0080e4080026937265885140895b000025f63d400100825a2900021c804a080d7ad000158800468f370008c080141b002d58835e0800133036f9c801408007510f959c801608001515352a88006,
  0x5b93980008d90408003c3ca7c0011808011590e1810810a05845c00900c5b4c033ab4f858006e3592fc003a080015b080042d00b899001a029fd4000a08052eb005430801a080ee6300013c804008019491ef78c809233480800123e13340048350b340064080d69d0004a4806808003350bed9c80040803f0d035b5c80060800ceb005b088174080028742ad10823a3630e4009e031a8004ba0800a6f0e2c2c80068f8b000128d53d1000521336a4003e08008bd01ffd08006483a3c00660888ef700003880060826f350003dc804c081fa110002ac800e082288000c083d0370000a080040842a070000a8800e083e7af0001dc80720826927000068800a10ac0400200801ce10033c480720817c2f0001a0804c0e9b68003808001cf080025f01a609001613ff2c000cd4e6ec00ec58f69c0052083ae770001c880740800419003ad081240709680194,
  0x80026b97d64c80140235ac00520804b250031f8809e080ef27000a24822c0801ae30f420c832c153f4c000a0801b3b0d3e78802c0800d8b00a4808012058a9c00dc08001af06de6c80600800419008d9c802a080071313cb308048080001308000675dd80100c608001b7a3bdbc802094544c004ebbd8e8001808042830046d88042080109d153e0c802a6f2170000a5bc3bc004e080181d0203a0802608091bb001fac802a057940002808001cf23271080620cdb9ff00000480a202a4b802a60804f87000ed48270080067f0a97ec80100800eef0247bc811a080006b0e28d8804a080263b00496c801c080038b1cd8bc80240a752c0002080d91b0082f0808e081f2670007d480144650ec003408070ed00332481401c141402bc097eaed000024801e0bf85000180805ea50096c08036080007103243c805a0269a000083f60b0000a056f7c001e0800295021fc0800c047cb80024080285d0227a0800c,
  0x8007730071ac802a080026908893881a40824c37000240805c080598900414880e4080136d0cd84080700801ba7003720831e0804eb5006fe480300a39bc00300804bad001f44800608047890129d8802c08005650abb0080222946840032040738004e0800557014adc81080801d990012bc805801f3a40002bdf778001808000bf08001af051b7900040801145007ec0803e7b55dc00102f2ac4003e08009eb00338880060378c400160800cbb4df2b080300fc390045c0b5c38056427fed0002c080006b0808d8800c08000e90222e08012091006500002c80400803bc300c8f480060800a6101a250807801f380003ebc92c4003668a0f8001e080294702203c80185b510c001e081e76f0001d0801805fe40006401af28003884fcb800221d21340032080328d03632080304ba780003602e71400a022ba44004a080127901bac08084cf438800ca,
  0x801183005c50802a13fc3c002802568c001e0800f2901afd0800608ebfb700003c8014033e8c001e080006d0b1760808a06a13c00460801c8d005c408054087caf300013880020546ac000a05958000140c77f8006015bbe8001c02442001a4080022d58c008833e19dfbc0024080181d00536c8006082aa6f0002a8801808044bd029d98802266843c00b680f09800121c809401620801733003b80813802a29000f608012df000c4480460807c8100070880363f0384001e0800125504f30801217e0ec00120800047080064d06e119009e06b47400480800949c549dc80b8080467b022cd48194080048115c0a480600a339c00060a0f28001c080794b000840802a08000b5915ec480c6b61360004208006650ccda4806c04b3b4000608008f500274880480896e870000788018096fa8008c0802f41006f2080760345cc002a08004695c71e08042,
  0x8022a301c10c813c19af64004e078a0800c2080127100dce48048080046908c59480067795480022027324001e08293410000a8802608cf091000044800a1f318800440801b730204e080ae080089f001ea4801008003a905baf48030045abc003e01b9b800780800529018da8818a08001019ae8ac8050442054008a27b1d000100806439016d10802c0803c3503f24880940800a4905f55080780800a8b0078008156080232f0283bc8236080041b0534e8821c0587900024085a1c900009880280800a8555d65880600843d7b000078800c2558400048736cb0003608000f108001eb0dcaf5017609f57801fc2e9aa000020801795000b6c800c0807d630069c480043fa224003206acb80084081b937000910803614af7c005e080017f07e85880063253740014080008b08001df0303ad003c0800509003314803c08046030248b4824abd8c1001740be608026a08001f30f963c8002,
  0x6ae70002a0876b95000064803a080982900eb9880200df138000c080dae9000970802808003b3007e00808a08ce33900003c805402013c001e280b48000607eedc00789b850c00120801d87021cd8804808009eb034a5880660819021000dbc805608252f7000f2082140800ef90ffac8802001a9a80066095aee30000348244080571f00d3d481520800a617e7a808196080006d09416480d2080305500bbb0802008016151e037080300800a7f1278d080040c39a8008c0807f4300d97080c40dd5c800903497b8001aa6343c000a081307f000900802a0ff564000e0a7c9000b408a0d5f000058803a0807d5300054c801a0e3680004037ec00008c08898d50000e8807e1a8744014e021e7001c8080221b0192c080a40b64f801200c1ef80186070d8c00cc0800985002c3c8022080045d153930801a080814300023c80be0bfe200026133024000c,
  0x8005fb003804800e01de1800100800065ce2188805a0d749c003e0841f3300009880787ced8800840801a7b00194080be080413b00671480780625a4000e0814707000718800c05456000be0802f41085b24815e082bcc10001b88282080044300a274818414bfa40018020b2c002c080d37b006fbc82ca0845979000040806408006fb00691880262b609c009054b2ac000409bf06d00000c80244aecbc000608000c506789080500800377006590800a0462e40012356f28000e08002f900731c80280305dc013e080003b24c93080120c5ed4000601df400032080123119ecac8010091014000e080e32900022082ac033038005a08008a5002234828e080074f00536883544b31f0003a3fe37c002a18b8c800241f7ac0000e343cf4009a0809e870042f080540810213000888803e4784b4000a08174b5000408806008001cf0f57a88044,
  0x80be5b000bf4803208006470c13b88054080538f00115080780801e4d000d4080180800607007150809a097c7400960800c0701de5081ec080040f05146880c80822fe1000158824a080044f004344828e08005db004d28807408082df000f5080b20801a7d03bf34803e080075100497080180392e0001008002ef17ca00804a045e6c000a08016d9001c38801a08059030017d4800c29736400100806113000bc480b429b17c00861903b800fc616a8000281e9d50001806a800001e38dfe4000e08005b31a7d78808208002bd05c5d4803e1b3268007603641401c401addc002e08000710de918805a0803437030444806e0801e49002cd880d60530f4003608002b3005c70830c1e77e800c807adf8003408003df043260803c0986e8003c08540350000f0805c3bb448001e080044f01457c806008037ab000b0c802e0878cbf000060805a08001d305ebe480060277e0001e,
  0xd5525c009808004cd079f0c8078066dcc0162080aee9000658802802545800140f3b5001320800ffd001e3480e490e15c00160800da3547ff8804a0998840022080051700bee080a85a0870003c080020934c4e8800e08052a5000bec802e34152000080813205001a50806a08023b100072c809057dcd401740804429001af481d632ba68004607211400b6a6a930004601be1c00d408052db002b6c800410aa3c0096081275b0005e8814450976000fc08005fb008a18823a0cb5bc000e0804831000d18803c0f02e0003608026cb027814808a0b68a000de08878d500002c802408012b5009d04800c081de5500161c803c11ed7400220aab98001a0805c2900033483d608a439b000018807807af28000803cc58000c01c030000c0598780072080931f0004dc80282f5a640002080136730e6c080540a9198002e,
  0x317b800b408051a30005a082780201d000e208005fb1d9184805436d0ec0006028638001407ae300028080023b080058101200100240696a801aa080fb4d0003fc810208002d708002f500fae1032c261e48002a081066d00029c803407512c001e4a3e5000d208008f5053b14800e08ad8070000708006081d70b0006c48004100001108000c16bccad00060f6b70000814d920000a0eec2c00320ae7780060054b38002e022ddc0026080101f01e1c0802e0800a311cf7c4818208002ef080031d028721005408116f30019d88034080084102d0f0807a080069d00d39480c6080008908000b30940710046080271900765c800e2b58c800a008063f50194288026201fa4006c93d94c000c0800101040a5c800c5fa38c008a1a6c0000160ab983100000c809c080092b00bbbc82e20808ba900082880c831b148001610944c0054080003b080058f0b1dd50026080181301f958801e240a9c00a0,
  0x2bdbb000120800eb904113c801a0800edb00edc880280610c8001e7a4cb400180f453c001209ce28005497a670002c08068c500bf788016080032901424480121fe5b8000208003010086248052080009708001670c7d4100060801505008bd4802a0931200012080735b000954803e7e20c0007c0839db50001f8801a44b6b40030083bbf1000044802854d89c0098080026b19a1f480646172a404a6118fa002a00800851003e6080a2ae62ec0040037a1c000208004cd007198804e7c7cec000408075d90009fc803e080262700063880240b1350001613b5040084080166d1fe71480060820a190004b0807805e38000502036e0003c08150a70012e88034c09c00000c01a178000606c5ac002a1d4dc8002a08009e3611acc800e8e46980024352c10004ea50434000603569800540801b2f03ce80801c,
  0x1b628002e91c92c004e0805b49000270806e080077953c524800a08011f50130e0802004f4200016c6e5ec002a08002090a6560807e14de1c00080a6e4c0028031794007a219cb0002808001854833c0801e08013df010af4805c7b74e40076083ce530001e085a208181510028f481f008010bb00315c8060080277300125480c608002ab08005fb00921100800be730000496cbb800326ec9d40012aa5a2000480268d0002408000bf012a48808a0c0b140022087363700009080200807d45003b50805808424c10000c08074352838005e0aa5d4004e080092f009600800c0994441000018800208006790c43b4803008004e100ee64801608002f52874d880a80800071080028d1fb8b9000c0800c41305a90800e080326f0020cc808208607fd00003080c8080bd5f0007c081ba080082761533c820c44881c02c4040e0402a008009f50c3a4c80960826f810001c080040858780024,
  0x80020b15e8ac817a08007bb9ce68080c41042c801f4080637d007ab083760802b4b034134800813561c000a300f0000060800bb70e95a4802c0807b4f0033bc802a03888800040804d8d00d8c080084a3c30003a08007e143bbc4802a080007f08fec8806e0652e4001008004bd06bcf480b62e9f0000660800427080042d00c93500dc060fb4005a15b6880024080a931000a80803c0809635004098806e071024001608007eb3ab600803e08005114ee98c803404260c002c3e002c005a080009d08004e101f571003c4b2b280040070db800442bf930005808008f90033608050080026b4a0fc0805202fe2c002c0814cc9002114808208022ed002ac0839208002e3214e7480400802da100bba480081ff1e4003003007c054c188eac00e4049f9c0016080015b080019101db21000663bc940012189b700020368ad0000c08009a3002218803a080011b040164800e,
  0x8163c7001edc80160806db7000db0805c08080d70010d8803a02787c0128080e2f300031c8034080b11d0004ec801e080040f098a30804e0800db7001974805a083326f0006c08032211c64000408000fb26a20480ba08006410cdb6080aa85642c000c0802b990044fc801e3a7f78002a01aad4008a869390001808003f1026c6080220221940104081df8100171480720800c895d905080d0082ba4100069081706ff1100006c4e30400640801b25004e9c80b0135c7c029201a1d800fc585de00120304e60020408012230043c88008147b78003008009f5004d08802801b1980054045db00008080206300a2a080242fd278001ea91a4c003435febc00201980ec001c30c384006c28d6ac0084080385f022164804a3b009801780801a3501d8f880301f3ae80068080bd610016b8802e080f4c3000e94811006b6fc003c,
  0x804e4f002a04800608000bf08007cf01c779402a0aa0cc00062b260801000a7d18006c0801efd0044a0803208855cd00002c80f6188a7000102ef05000080800fad003e20806408013ff005238801e0804a1d001974856401d21400aa9a7fc0011e4cf71c005c080521f0019b4800442438c0006462828007808041bd0549488018059dd8001a083061d0000dc804819838c003c29946400601b5354006ac4276800120802a4f03e7cc80660800371021648801820a6a80002426ddc000c10000a712950c803c08962400b408036bb001c3c80943800003aaeb14806243d24000460a428c0002080026908002bd00a4b1005a05797c0054c0bc6c01980801051000ea4808a08017a5001e50804e6982ac0004080025904a46c809608017b3008c408318a34cd0034e08041150051cc801e0800337007ff8802c29eae0001808f8e07000010802a,
  0x807aa1004df4804e67a730002a147edc004208004070b0b0881d6b53c0403ca028cf800620800313220924802e0805c29004c98801e08006d91c50548044081fc630002a480fc42b0a401c2082c75f00006880cc0804d510048a080100e2c80007208085ff000504803208006fb7d847880e80801543036fd8800ca215f00008081700b000140803a080294707311c8018080ac1b001f5c800648b55000389526a00004ae8bf8003208002ab7e02bc802e0476280030b7337800960808ebd001fec8024080b25b0002f48018080be930029dc8006080edd70001388048080074b4b034880800803ec3033a4880a2766e34007c05aeac004e024120006e0315ac000a19e03000660815bb100195c821c0612840164086fb6300006482700800c2f0044ec81a8151efc0024080b93b0037bc804a367c2800041c91d000240e0e68001a08026050129348078,
  0x803b0300464c800a080006105c5b081aa0800101080015b01f68d005a0806283009e88809608015b5266f1c80080827e8d0000c4800c0802f810056ec802e0800e9b0141188044b13070004808000bf064d2080280206700012080040f03b8ec800e0903729000010802408003d703ff58802a01fe64008233ff9000080800d692fd3a08018391df0003c76da58008e3f66cc009e17cce00060077b60015046f180010c68cda8002009a078031689aa5c016402f51c01800804a23015664803a0440400030217320000209520c006a614808002c0fc5f000100800cb529a390802a021444005a08019930066a8802a0802f4b01c6bc8030080106900173480da08135c500022082e6187914005008016eb003cdc800439228c0006080c64f002b208032c8585c001e04bc80000c08002a500c9f880100299e800481e70f80036,
  0x601a9400e608022ed016418805a080207701bbfc8016080654d003dc881820801b25028ef4800c8a9ddc00220811d530002b880380f98a800a0080099b13af88809ec8d814002408001b107c454800407f50c001e080044900831080540811953000138804e08001a3133ecc80180811d11000d44812c08004a9016d7c806c0803c89002bbc801e0801b41160d1080e6080260b00410c804e08000e903563880fc590090012cd14dd80250024cd80164071cf0001808002ab05f9c08010063420003c0881679000078805c0216d0002a3de3ec008203ab48012808014330c9ce880ea931bac005a068d4000180801ef7000790800a08004c10092c480140801aa70016fc800a0803aa9005940800c0800685014a78824c05961001580812475000920802408000650800119a34b59001e1cf4140004081e265000324806c080052f136884808a0800d8b0061c883ae0d23fc0002037d680042,
  0x4c7450025208383d1000094801608001f708002ef016d41008a044364000208029bf0039b88006076a5c001e080009d08001b701a0e10028080042d083c708066088811b0000fc811008003f500bbf48028082330b0009cc8024080bbed003534802c0470140108c821ec007846de6403360800aab18c33880d00809cd90018488006080c50900929480420801c99003048808008013eb0048888034080038f006f90804808012b90aa2e0811408038710317e8803206f494004008001d3020ab4802a080835300054080ae0802db306bde480200800b150ac2c480b20803b39006fc08066707e5c00ae0800ae500187881220d238c001c8324040038080db11002b3c801601ab80000e08023ef0713fc801c08019810012cc804e24045000a4044bb8004c0737d0001e080013746961480080802c0f09fadc807008008e901773c8014081d31100026c819808019c7002eac828e0809ef9005ed0829a08002233f23cc802e0800061080010f0c2e810006,
  0xadd4cc000a0803cb50306f080baba7c44009608000532ab550800e05d3d4000c08002330068ec8022086cbf3000198800e0839d4f000074805a08404170004e88046080037300555c800208028d505c1988040c1e5b80044080179f000d3080340806a69019f38800e47c2e4002e0800641007d1080380810c03000aa0808e082f899000204803e1b83d80030080589700eed880300800503d66f2880820251340242080123100614080e80487b001d408043f101723880482bb0d8004e0c68dc03ec01df44001e124958003a784a4c002a08000470a02c08008082b9b5000230805a4561cc000cda86fc002a0803b1b001670801808003050077e0807c054a08002a08002c505c9c480363bb5180048081580f00151880860806f4d000664804201f658003c08054eb0005f08012066194006608001fd2289e0803c12a0e8004808011d7007028802e0824de100018c81d6,
  0x8000df080032b05f7590004138360001203cb34003e080011b036a40800a08012bf00b88c800608010a50efa60800c7a8008001235b95c001e080b9470034088080332878000a080399b00098480b6080337f004fd8801cbaca50001a1e68e4004e7334e0034e08006658412d4800c0800d850303048004d9a49c008a032c100104a6fb6800a0cdaec80204493500006813cb100058081937b0007808032bdb30c00460ab090002008377d10000d080883a1940008c984ff800041ae4a0005007b28000b20810e710006cc8008073ff4002a080018501e668800a093f6c0048032c640020094d6a3000034802e0800edb0f45d880a20801b7300746481e644c7d8038408012970307e0800208001cd177e9c800c0803d7900859c802a2270300064080d0cd000828806208008dd0056e4831c13bedc000c080058f00fbf48008,
  0xaa28000960490d4003e080298305c6d8801e08025130376b4801026238c000c0bfa5400180cb52c00e4080058108f2a480840815869000eac85b4080d60300013c8010092598100003c804a02cde8002e08009ad002ae480205376ac008208003a904da48809240d98c017e080006b1b8a78800808b23b1000058801608005fb11ea7c806809d034006401bb0400c2082c35f0006b080100801b3708d930800e08004fd08005270090dd000608002950408988010039378001e26343c000c080320900b18480020803e2f003b30801c08868c900004880ba01f2e4003608003a15ca498801a0823e2b000194809a2341b00120080049318beb080140806703003818800c02641000ee0801ad702f79c8248a4c22404ae476dd80002080357b001f3480220800139024060800608174e500009c809279cf70001606099c007a1eef30009008233000780bf500000c,
  0x8172e50001b8802808044f902e338803208014210028dc801e080002b08006530587c90030074fa8007208437e10000c4800c096db400220a7598006e941f14021c080127100100c818a08214a90000c080ec0827e51000698800401a160001208129d900021c8014037b2c007225ebf00102080e41900761c801e0a541fb000010800a08001a55a744c80a22fb6f80014080102b0be39080280803173007b60809635af3c004a0800c6d011720801008007db007a40801e06a67400240800e2705274c802c081b8ed0000c480a008004450da13c80320801c2d0036408222080031d19fdd481d40a068401aa08043e1008000801c0801ad508c9288012021e1c00369fdc680036080876b00c1a4802a08007e108a7c8803c0800017080002f19e6010044080bfad0003b8802a082d33100008c801c080022d014484808c047a94005a0ae7a0013203cca4009a080061703cc78801e0800c11009684804a0801b551eddd8801c,
  0x8005293508b08024060828001e0864d3b000024803c02febc00120ab6f0006cbe6158003008163330004c8801e01d4e4003c08001fd02d264802a080009706aef0802a056604000c06a65c0012080a1750052e0802a080059f1ad96c806e08050d5000430803a0800fa100347480ce0808ac10001a080f6302c3c0168080dfab003e2483ee080014b47c4a8817c034df0004e080098500a81c802808012b523a714809808002512fb4e4801211a6100048080016f0535c080580485100018080da5d0008a080f20802c39001ea480280abad40036400000358c5c080600800347009300803c02ca48000657a134003c099b4c0026b22e78000606274c00a6051360003c0a26480044031a20002a08001190911cc8058089f3400500cebdc0112080de97000678801e080286107e2dc82c40800eef006b9483f00a971c000c080010f08002d703b8450032,
  0x806b870003c081200808351000300819a23fcfc00d6c1e1e000de94a88c001a08054e903575080302bf0f0003c08044650028188024080031d00625080240826eab0004d880b4529ae000344b93d8005c0802ba50adcc0800608002a10682cc801627ee68003e060b5c002208000ad9d59a8800e04696c00120802b3d06984880be0800e2f0c777c801e0800acf015270808c40d198001e02ecac009008042430005bc80420808eeb0067e881da080120d001cf4800408032ed00255c803603051000e40812121001ab8802c08004930040f0848635899402e20800af31750c08054080057700c778803c08008f9449560800408007eb4ebf28805404893000200a62d0000608014b115c3f4803c0808ee70017fc80160806065000a808012080013d117bdc80020803d21004e28800a08025cd001adc80128b6aa0003c082bc2b0007f8802a0c01bc00020802eb7001610803a08000492d4cec8006,
  0xa8d4400481573d4005a08097510061e0801463cc380132080094900af3c8198080663100eadc81441d7a1c0034026d9c004204b870005c0b4ba8008a080033d22112c807808fa34005e034938006c080f367000a208066080021d00d1dc8018080049d0177548014085f44300023c8034033fcc00b604c9a8001008027ef0094c88024080068340194080802bc240004c0800c0700dd8882be080ad65001284800c249da400020801607025e70807c080b5af0008b880cc0804609004e008056082089f00104c81c2080029508003c701b4d1027603829c005208000a70155408180030cc0004e0800e75018c0c808c076e5c002a2a7c7800103412c8002c5c92400046081259f0003e4801a080010d08003ad0172010018080501b0003d0803603c69400be023628007215f63c000608e6c39000018801a12b504012c03d2f40136154e000060,
  0x807dad00061880843b2e6000020811bfd0019e480061298f0003401cff800c00507d8031e084b2150000e4808008025930d91fc8040080025f276c848014080263f06a7cc80120804679001820802808002a514d4b080383af6a0003c3a43d8006408003a141016080540812409001008802608041f90051a480dec083f001b00fa67001800801d2303cc10818601f00c001604b708003c0804de1002760803008000430800059053b8100180802af10026d0801e0a7712d00000c80266ccc58000a08008cb3c657c801e08002e303bda8807801c72800200836a5d0002788408081810d00017880760807105000ef480de080038b1aaff08018117c60007a858644003a08001c9080023b0429a9003808084e30089c8800603d0cc007808695090000648022080079d0279a880300808be1000df880d43ed4c001a208034ff072b1c821008005ab00648c804a082116d000368806c080025703c61080120800a8b017e948034,
  0x80042512a46c801ea9ee30000c08fb64100005881200867a950000288070359778000c0820cc300036080187fe2d000846899580332081708f000554837208001e708002bd01ac2100220800c9514b5b4800e08000e504f700802255e1a4001a6a2f68005e0802ea500206480300802327000a8c80320800827d9e158806612782c005208004bd80398880540800607079cb0801e13416c002a0802a8b0268e0804808002e7289770806e08000df247744827c11b834004208027730d6d98805e080082900bf64801a09eac8001c07bff000260805c0f00521c800a081518d000c30800c0808cf3006d98806608003cb08841c80500803d1b000754805410bd34000a13a0700024521bf800241775a0000c06e658002a2f784c0030315474006c0806be100495c8048080563f02e884806008008c3002f7c83cc3b874c017614162800180802b97012e6880e2080017f023e148006,
  0x1dfd000c803758000e2080032b018a8c806608016250031b0802a199adc009608008db9e175080c80823cfb0002608168080122b00abd0815a08001fd08002c503e31d0270080180705052c807e08350e700048080420867abf000174801a09d6e800b43a1920001e08788b300008c800c117b2400062f9800002208000a308000f104c585003002529c003663a1d000440857a69000068803a080109d059b8c802c0a32bc003a083333700031884623a7d3c006c0a433f700000c802a06f4380008081c6db000da880101802280002080051709c07c8012d491a000be08001b108003730193a500140da8240048080026b005e24812c080029300add4803c3c1e8c00120800dfd004bb88066c2a7f40016a0194000980804fb7003fb0803c614c08002408013271ecdf08030073e70004202875400900800955004c0c800c0801537067b74804008005f300bae480ae10d1d800b6,
  0x8169990015608038080d0c10008f0809c200c38001c080027706bf408036080349d01af34807406303402aa08000a708002a111c9e9008a080364f020ed480d410000e90cac24821496f41401640800e1d2b687c807008004ff09ba3c81d40821277000e6480c001e6cc000e08002d74c4318800608002f90f7f1c801c091e84006808041bf001eac801e054f98004e01df9c00820800665068268800208228e3000304804608109930004c8805c4b079000060cea7c0012058b20001008000efd7fc40804e46e15c002008082090024d4805e080b9f90049c880cc080023b0336f0822408000ef3e145884320cf2b40252816d40000a0800679017d9c802c0801fb501b214800a87e040001208006d96c0084801e042ae0002c1cabe8000a08001010103a4800804c4cc004e046d48003a080ea35000bc480360804445000eb8801e08006a1009dec80380c6cd400ca080229d029838800c,
  0x4c85c4008a084f96f000060807808ad9d10000308042080ece70002f480801455c4002408028db007f0c8082130020001a382954007c080006b02d48c801401dc4401509ba34c002e08150610002d08012080a5df0074dc80140800a8504474480480695b4001c08008cb5af144805a0489a8004808021c10605b8801e080011b080041b0111fd033e0800097268f4080c005b1c0003a080f6ad00198c801e0803d6f00465081e2023ecc029a0800b65003a18800a08066eb0029ac8006705e5800384288a8002284ea6c001204c1a0000c183e2800300810fb50000d8803e1c9d5400104f796400300800683002934805a0807ebb00445880204044f8000408006fb00909080243ecad8009604421400020804a5d00276881426dea2c000618b5c8000c080dea70010b0807ad03a5c01860804c1b003830801008014d504bff0800c0805e31000a08809c,
  0x287d8002809def090000188440139138000c1e48a00042081e83500019c804608096a70024f080420802e07008334801821cd2c0014045f64004808013690775c482520803119000680824c080015d0acec880de080208900163c80900801837000d3c802808006cd0052ec801a0801a1100f0f8800a0a9316500000c80240802975016a94801e6aac700032082c5d90005b48048080f91100115c808e080008b01e06080560800c6d0caf1c80400828c130002c480120750f000b402257801c24e98f40026101738006c080116303ab808082652824001e0c96c001b002e860012e7530f400ca0951c37000030807208000890df92c80020801253004088803647cb040036053ef0002e10bda40074080e4c7001694800c0802a9d026a8c8064079ee400140801a6b00954482b20804f3f024880807e08300050000c4801e08012b50dd4b880f60359b401ae080061701f2008006,
  0x2ba80002ed6d0c402cc08001bb020ddc803a216198001a75886c002408000f12385ac806c080ca4b0001e48004080147500ad04806c44f64c004e08003ad0800503006319006815d028002409919000060204dc003002a8fc00600802d9d004784818c08013ff0756f4844a08019ed004418804608006df00216c80300801c13008cdc808408034010091a4800c082a3310000e4802608001330da8008012085f5f700026c803a0801d7b007e78800208168ad0003348052139440000808004fd08005b3003a71001c098bf8001a4709cc00040633cc0036080496d00369080240803865001908803c022410005c080170925d8e8825c081a9570022e080600800abd0358e08030080011901008080c0080035520a300800807ab10002a1ea1a4000a08003f103cbb88014080003d08003df03e4e100b2080042d0301a4801e0800107080017b00e1c10068d27ed0006608750370000448006b8ca18001c080546d001320802c,
  0x29a5b00004c818b800323a778c03180800d1f0056a48048390664003c025e1c000c0800655a02f7480040801a111bef1c803608002a10226e08062081ecc70001cc80160813b8f0009f0802a5f892c00141bfc0402ec0a0bfc001e12a560000c08000bf022188800608034e1005eec803c8f325c00300802069000c3c807208006a301650080020815f79000a6c806c0800445015dcc812014026c00221561e00068081a75b000bf080d201eff401061000595005be080720801a7d003a2c8032033c08007808003f51f962880b875d638003e6daf9c008408051f500be0c807001adcc000608002d70253c8803e08671c02c808011a105a6b4808c0801a87000f3480280800287009e4c8006080011501cbd8803e080015b013d0c806412b58c00060802ae304fb48802a28cb0c008406dcd4006c1c8e6401680800971001b6c80184c2a7400c2,
  0x14f428003c041ec0004e0804ecd007594801e08000b30622788016080247f00653480140b88f6300000480463af3f800740803c17006620800a0b1bf4000206ad380018080230b1195a880d0c1015800300e37d80098037fa801ce6c0fa406c60820f7500038080100ab060001e3fae240024c78774000201cf1800302a3c08001c081315d003540802a82ce54000808005810139cc802804b60c002408016bd019a94801808000b508000e911ff4d0072739050008a04590c009e080041b00ffe0800a04b1bc00028b18e8001608046cf00093c800208000fb057608812c0a9540005808024df000810804e06b094000e08007eb010f58805e0911a0d000054802c0803ba5024ee480122f8d2000d6026424000608b480300007881e80ba788010808009070090c882922b6f7401a608005c96f50c880645e88d00020,
  0x800209080026b035e45002a08015d7015be88042080373f008d6c801e23d918003608003e5008c1c808c0800edb001b7481424b2a90001408001e7014948801c08077c50002708008332200001c08326cf0000a88020080134916b3b88052080142100138c82ba0805c0b00299083a20927ac001633d80000a808003cb0800599006271006c080009712931880720806d2700048c80301a6724002c568f94006c0802f75024124803416392c00f6080a0b700a5f080e0080c6550008f080585aab600002c754c40004080089f448ca4808602ecd8002a6406b4005a08002a102068080280802a970009308018060c000024080025f1375388062080118d001514805a0828cf7000d4080d208002f901bca4802e080001d0a1c408392080689f0004f4819c3051e40006082ec8b000618804421c49000caa9e87c01020db5280240080015b018fa8801aa01f54002808001b7015e64800208007ed91b490803c,
  0x80065b01970480661f54c8000c08014e30095a0804208005cb00267c805085bd0c00282ae4cc002a0435a8001e0800f2905247c808c081d755000e2480220818271000240803c04e70800b408000df03dda080540c9ac800ce0840ec00d8156fbc008a027b080234081f205000e90803008020ab0009b080b86fb5e0002c01af98003c01e4f000286ac800007e080132d347d84801208ea0e5000060803c080018d01999880300800b1123854881040806bff006400803027d9600016080ce2f0008ac802c077324005808000611c829480020800cc76c456881900802ecd0058c8810867bb5801f44a9e7002d0354bb0026808000d3080029510c86100620338b40084080189b001664802234f59000029c7dcc0022080017f1e187880089cff0800240812c1d003910801808059b301b400801e3df67c000a0800061089bb0800c0771d80006,
  0x80e6e9000ad0807808005bf115ca084620804ed70379c4800c082aaa900013c80ca081690005a080058164511480260806cc7002a10802ea5180c004a080025914b840800a063f3c00060317a0004a6d1c7400840803acd00dedc800408060230002c48072080009708000e5279b290060080599f0003a8801a0a289c002e0821cc100043880180804f7b017178809c22a6a002d80bc810013c08055b10079c8812017677801ce26f874002625e6700006467e0c005409c094002a6cdb280042080815f0007e4800a48d23000021d41ac0030080025f0e3c2480040801b55009a5c80bc0800fa3001d5480641938e4000c08010a3007d9481d006062c03c4053d9c002643028800229a04f400444619a4001c08004d502b23c80500b0e6400cc0bd83c0376027ab0005c17df98003a080265300864c80269f20c8000a,
  0x80be7f00081080600213f0001e08004b10a93d48014034a5c0078080160f00566c801008000d30268ec8006080307d002c1080203153b001180802eb7001740804e0411540012080000b08002e32f4001001479275800343ffed0002c084867300045880364a0e1c001e021e900072080821f00149c80820831c5d00058882400802d6504192884aa08007091a2794824c1c5ad40008170e54001808252a7000254801608037ab0011108044080696b0002488052092977500002480240814cdd0000b4803666b7300032080121f0011b48046080080f198ea08032080af330090f48006080ab070014508048223820003c3866a8002a893eb4001208060bf000610804221def40064080215b02052c801810000356f702c80120804b25002a30803008018c70eb770800208c9c8300006480660817795002720800c32c8180060080a15300066880ae0804bdd00fd24801e0800239080058f008fb1013c08000b5080011501add90314,
  0x8008db001e1080d6080b38700b7b4803e0839aff0000e880e40623c000760800b6f001eb4800c238614006208176890000c8818a02b92c00360802b8d0ad148808c01f0a001bc04f748034e021664011a12aef8004614a47400123067c8001e081b93700018c802408021130c081c8036080b5fd00a2d880060203c40060085167f00003c802679166000221b4c44009608005b308427080560436cc00700800043506acc80f208003df27a0008030b069e0003a0515ac0084080011508002ef03ddc500360804a810005888050080098560ca78802208044f900a224802a0804bdf00ac8080660802b6d000fe4802008119cb00016c801008005f35563ec80860801949003cf8804e2d76cc02da0800dbd001908818e02885c0390080166d01405c800c9d336c006a060f9000080804ffd0112c08070bb2f60001249280400727a29380074965ef00040,
  0x800581080058f0038c9010e2cd0040004a0164c001e0801a2305050880ce08c56fb00002c8010851db4005a082dfc70002b88018082a6cd000588807e0804eb500195c8018080474b03c6848074080114701082c8018392084002e0866bfb000138801a080042d48704c805a0803ebf00db10800a1708a4001808013c3000ffc8026081278b00040080a00249c0016a080e9330005a4818a08010f1002fb88032080a1e30001fc85281429b400880803235003654804a080038f007d808004ca86a8005a080a4f3001efc801a052450002408001cfb2a93880100f8778000808023c5016d188060080128f005a8880720e4814008801b054002609df52d0000088034a99a10003812afc000181e8ab00006080024b00b66c801c03081c002a080843b0007f8804e080114500dd1c800c13bce40026328e28006a08e7e5d00005480741048ac00400807163002d0c8006080062b0066308080,
  0x809a4f00266c800605efc0004c080009505131880120800265007b9c803c08016af09659480660800fd3014ac0803601bec400480404ac006898dbbc00400823b6100024c800e08007cd00a598800c08036ad00484080a608024b5001b6c80540807aed000e648014095b7d9000034806006ec6c005202334000780817aa3000b1081e621d86c000c08003a108006490071350020711f44001008079b1016254807808004fd3227dc8002b39db8008a0801f990017148304080037701b774800c5b7de4001a02a9d0000c081c5bf0000c8809406bd30000c84efb8000c0802275009840807a0868bf300002c80a8ab4a44003a0800d7902d078826668775400f608006f7005050822808137c500010080e24f5edc00380800eed29a05c803a06c678003808009eb0071f8802a08000e3136a8c80285914ec0030080017b00b40c802a08000b3080010701e2d1001e08000ad39c9fc80264702280078,
  0x59e9ac010208114f5005110806c080024b0488c88522259bc400cc08006551016cc8022115a880026104014001207b428001607920c0002080416b0003b8800c08007bb00fd408010080103f41e1a0804ac7634c00280a4d07f00000c80080811be100014c800a080a4ad0006a8800c01db800030080096bbc7ea0807408011391ff268808808001f702e098803021b0280012044d54004e08001a308001cf008fb90110080ae49000fc88028080003d080008905f11900720800ab532b9a483c01000029adf61c80d808000e308002230376a500304de4040324080306700be5c80320e43e8001e1d188c005208028ed03b568809e995d74001eca7c600030080004303e6c0804e08011a50295e4805216b480001e08001672c282480480800a1f00234c802003cb6c00182eee8c000408012410014c4805c080067f5552a480d221ce2001da02ae9c00400801511002b74815e0800409005dd08492,
  0x80076d08bc908036080289f0350a48022d9c2c0001808002b3080051b015b110042080629b00552c801e08013ff004050802c081278001205adac002a080037101a2008030045560002208010bb0023348018080078b0041f4805a03a7b8007e69b4e4009008000e308c82c80021d8dc800047cc2f000120800a8104abd480ba031d88002c2029a0004c581ef800ea146f4c001208002dd018e70812c08075b5000708800813ef8800a008013930deb58814a65e13401aa0800527020ac082520dc8e400600802ae3000c24808a080122b0047e8802ad5a4c4002c08abcdd00001c80361eac1000580ca8000018d4c4f0000e8eba640016081a8d9000528801450cda0001e3783a4000a08036af00c990805a0c3b7c0096136f50003c08008a51f27c88186080060d2e8bdc8026311da0002a08133c300134c803c080025f03aafc8090,
  0x800dbd0077b4804e3796a000640800185037fc8802008170e900180880063639d400700803ba700047480269500e000422432e4011408145df00017c80d001e6240432070a7000960800955007fd4802a089490f00003080440352b800840807e05001d20802407398800120800acf0027d4801802f4c4004c0e9574019201ab08000c0800a4917abd08020080017f20621080420801fff000dac80ae207670002408004fd303fb880045a48c000621cfe04003007b8a400a0195a14000e08001f72c02c08028080dc31000150827c02ec98004a5130940022089f379000060805002fc000036080ce9900061c8006080041b005f38802408010930025c0802e08001f744c58c8002191f2000420c6b5402b2082c4d1000128825e05c88400f4080122303b4e480248dd11c00420800347135d08802a08000b308000b503ff2500380ab484002a,
  0x89260005208004b135eb3c801e0800281029a00800c5c48580038080f791004da8801e08001c9080056500bd75002808434b90001a480120804e050002e880fe8b3214015617eea0008a31871c0010080094d0064a4802a08158800720802dc7027504815208025d901f19080345620f8003808a92350000288016080c92f00197480085f14dc000487e7b4005a0ebbc001d006b020002208006410034148044100001339be6c8052b05cb0013403b8a800ea0807b010090d480dc03e60400e408008a500312c802002386c002808005513521dc822e02d108015e080041b0514048012080332f0007a8803a080187d01aa9c802005599c000a082e11d0001e0814a08012c13e0814803c08007c33aa214800e08008bf28e988802e0802b13000c6c827808005db006754807608043ed00078080840f27a800c6c1c6a400085d6e3c003c081855300012480400802d490021548014,
  0x83774b00064c80160800d87007fc8801a080349d02cd94802a08011a7001250801e080916100e49480520802ee701d8508006080015d059b148050080139102c95c80121be420004008000e91db1a080a82512500026080011b0121f4819c0800cfb00fce482de080106900281080b80ab1e0001401e5f80060080285d018f28801e08054df004bac80280800e3b03fef48018663b9400060801d7b005b50804e0807c730062c4804808023f301f14c8056081673900278880726ead1c004604705801da06558c00ec052ec4003608005dbc19cd080062b1884003c02bf9400880802ba9022b3c80624892080046081052f005b1480360804f870340e0800c0801b2505455880560800b47002a44804e220700012408000fb1e8868805c4000002d57496c0fc3ad07800be086227b00009c80e40af31400ec032e84013208d1280216080028d04da64824a07a6b8004e04ae2c0026,
  0x8012cd257e508006080021d00d0d4806801dce400820e5f5000080800a810e93c0802e08000890208bc802a08085ff004830803e03c5d400120878ea5000050801c0800d3d1d7af8803e08099ad000a3c8082078ac8018608004493376ec82700800f25008e5c8120080103912fd5c802a180000da8bc88800808169fd000f88809cc520f0005206ed8400140859807000064800c35b544009408cb89900003c800202efa000060800581003424803c0800c770039148016535e3003c806862000ac2306b80008b2ef88000c08006cd0726a0802a572fb4004e0800cf701fa9080220d707c004e02b290005008016ed00e9b080160802b33050544805608001bb28700881a489ebd002747618c8005408006d90d2a8080840800bfb61c968807e05fe7400440801ec500196c802217bcb0000208023a7001ba480e408000610f497c8066b38e5801120800829820fd48338,
  0x8008ef0099048064083ecc50001148032080028d076898805a081b8030001248036080017505f558803008045af00179880829c7fd4006206a120011e1083b4008a08009a90028b0804408002cf0ead588036080aea7001364817a0ebb98050805f208001e21b8bc00320800f4d3606c88034068a900056022b2c005a080006508ef1080160438b4001414585c00160364b000602417d000745c33080078170168004c080109d00d5c0804e0802f8300c72c8014086fbef00007c802a01ab5800182addd8001e03e41c000ab534580012080041b00ecdc803e3fa378003c16eb50003602c75c009ccf322c03de4fecb00012080c6130045ac803a02dca801580808f590002c880ea24dab4002e080af5d004bd880c608005f33f9e9480b60800035408ac080be674a3c00baaf09b00018baaf200078,
  0x8004c1b5d5908018329020001e08008ad05a8a480ba0800755004630800a082d3cb00051c800e8cd8c000123de8d4000a0cd938003c080f001002850801e08010b102e5cc80146050cc000a2e9578003e082135b0002548030ba5824002816f83c03426579d8001e080015b080096b00b155001a1ae7f801840823aad00063082286d57e001260800d550053f4802c1fb73c001e0b6140001808000e306d810800c0a290800127e2a1c00de383c78002408000a319c490803408001e708006790113b900a803f7c8002008407c5000068801204b1cc00c018478400a0a3133400de0809d97000a9880680800e090517788018081609f0027e8801c034080008c0800029061c88801608261730001d480082f3adc00660964af500002080240801e2f006b488024047a70007e3695840016080e98001408074b1000f808082080a27900834c8074,
  0x1226dc002408045e30034d4802cab158c002a044708000a093eba7000024820408427ff00003c8014080eb85000334801208cb4cd00004080240802a25001a08805408b2af50000708022080477100204c80fc099955300000c81be0805213030a4880e8766c38020608015671cf624800c0800239080033d00bcbd001c0e327400900801c3300285c80260888c99000080806c08005c9003868802808004c108008e90035e901e20800923065f9c808e4f8c78018c08000bf080030506216100482b8e70000203c02c00125196c8004808005cb0b83788004b9b8f00072089cc9700009c801a0809bcf00833880820802fc300f1ec8014080fb4d0000f4802201bac80014623920006408018c711ee4880380800829036b4880220800abd0019bc80440823efd000244805e33b82000fe4e380c007c084a6d100006c82d80801e170013c4866a01ec180048346c08001e080011b05c21480120804b3103a3f8805a3536ac001a,
  0x80a4c50001f08024183b3800c40af800007808000ef0178b0805a39c7d40006080008b211fb0803c660cd8000c0800287680940800608037ab0013bc80320808bfd00b75080042401c80084080227f01e9c0802c08139d5000388825c180cf0000c3cb5c802ae08006492e895c80fa083da5d000078805c0203b001d404463800b808019cf01b228804ac33a3c003603af78000a083388100042c8012080467f001a4080120809b9f000cb4802c082223700052c802808bab0b00006c801a080b053000440802e20e3a400440b122c0034101c3400260801b7f0058b88198080116f000d4880cc080010d02a5e080047ca6e8058e03780c0002acdb880006130834008217f328001808010e70a4e68802a0309b400240800455219a4480e008f33c0022080968f00c2b8801e178ca400ae081a25b001440805cb3efb8003008001a51693b88046,
  0x81eea700019880b40800065ab7fe080b6080b2fd00337c81540804643000b7c816208d9a7500001881c80800e7d208cf880140801a930046f0803a631d6400140834f1300004c80720812275000850801e01b3d400126cfa7000ae08016b50aa7c4800608058ab0002f88072083844300004c804602a1c8012209feb40208121c5c00064d6958002a080048108007c30056c50092543dc0001608009c70a11e4801e2712a8003e081dd590000d480420fdca80036082076b000094808241fce8005676c454004806b56c000a5205a8004408001511281b080180bff200030025d00001e080079d003674800c2755dc00100801cb50471b480060800751004c80801808003b300dcb0801a080464500095c824008030e50028b4867e2559a0000c0bf64800960802051002eac800aaa84280038208208005a080029580938c8022080149f001aa080060476940002,
  0x8004c710676c805a080025f138d908064076b48000808007bbd539c8803c7fcba00076095394100000c819e083dc370001c880441e2530002a08015650160048010474594000206ace800180803a1500d198804605e644000803b9ec000a0c3fd8027c0800277009a2083240268f80024138e10001e08029d70ceb2c800208000c5080022314339100160803c6502670c803208011e701d9808076052a9400324894f0019e089358300004480400801bf70028bc802007c754000a08015b50023a0806208012d10186348036080135d10c27080760800bdd173c348002021e00024008000b508003ad066981000a08007bb004eb4802a13df58019a1b916c020a08010bb037d9081ce02758c00be053d78001e07a2a4000608f610003640d2d400360583f8006608003ad0069b4800e118f1000540cb8e80022080025f2aa97480320804d0f000b20804c,
  0x807b8b0086bc8016020748003008119750014b8802a0801b8319f3bc80248e8654005449395c00600800f2505e95c801205382000fe08001eb08003a10081bd00c608043e1021a4880780250a8016c0801ec101f5f081aa080dff300030c81d408000470f43ec8020081313b00166c800c0aecec001022e6840074081451b000554803a08002c5051a80803808016190018d0815a080094d00a67482a82bd8ac00540806449001064802435d26c00461121d000060800515003ad480020c6b8000581452300036080006d02b35c805608026dd046f78807c092ac000e06812000010080010100e520808c080c6910015c8804008001074953d882d208010c90b822c802845ff24000c08825f700005480500801dc500f9f480060800581003f508028082c843000540801a0e51d40334112a3400180800fb30df7ac802c080051b015ba480060802fe70280d08006c3bfb4007c08000e9080018d1e4ddd0194,
  0x91ba0009a08053ab018144802a23f2f8004e080020b0082ec807227dcc800c808002f5084da882d6a3892c00180800e6b07334c8046080650b0085e0803c0808369001818806e082247b001034815c0e135c0036031568003087dca8017a2cbab4004656065800301d7528000628056c003808019b500157c804602b02000480d52d0000608294590000cc80180bb0ec002a0806511002c4080600801bc5011d00801e084511f00003c80fc1624ec00749846d400821cb3600056033b3c04960440b8002a12807c009881e014000c08006a335761c801c081087300018c801408222df0000ac80b2080009508000b5c35a79004a02770c002e08047c30129a880e60cfbfc02ac089e08700002c804008015c5013d6480020800295068a108030061d300028080064dad6520802c08003130ca1a8801c0800b2d097b30800c6230e80032,
  0x800449022008801436fd9001ba08000a702057483b608003ad0a35b08040095abdd00003080ea0651b4003224a258001e08004bd012664807608005516902d080080816b170002008004068dd80008080059f00a208800a0827575000dd48030161c0400d40800fa700ebb4805a080474d0364e8803408072ef000450801a2f3d440004085f3710000cc81022a83700158036040026a0fc6bc002a08006550093688046086f359000084803c5997fc00560800c7387f398802803b71800142959f001b0259430008220eee400260808400034082aab50003188080a2ea6800d2d6ce140084a86e3c003a18cb58005a080134f003444802c08061cd01619c80823828a800420803c8500120c803008004cd029a3c80420800083028a40809e08027550056b4818c0954f4002e074bb000a808009f7021cc08066054654008a19ab200020,
  0xaa5a98001803cc2800360809311000acc80642b49640012062f70001e0800bb700f38480c608001f70747a88074080134f2e90c0803008007db0f93e08048080079f0065b0800a02ba94005415e40c002a21f0c0000c0801d3f00658880300800cf7001e78801808000c76d0ed8803803afe8000a03870c00120806aa3014c1080060391ec00ae0807c31001698802480fc40041032bde0036008004c7009be0802408037f100afa880100805e3900ca08806c01c860000292014400520803a310642d8807844629800320800c25166c54800a08287ff00075080240806cfd000558808c0a643000520586ec008060a55c002abf0f18003a0fd1dc000cd4db0400540801565000eac800847c374001006d7dc00aa0801b8300608080ba087d44d00003481ea0995d990000188036b159dc006008001eb08002ab01d2750078080b26300015c8012,
  0x80006508d8a0809608005fb09cd5c804a085a2c90001a08054080632f0003c8800ab4c45c00f2080069d183e0080400800259d2dc8080f0080037700ac20800e938bdc004608073ab002538802a081897d00018c802c2104fc001e096f49b000010822c08002dd021e8885ba092be400043f738c001e080091d067e008030690ae000780800c4101dc108050327b50000c0800b57487af8802411cbf0000c08023f9000fe8800c045080003a0801e3d001314803e024c50000a080890b00066c80361bf69000980814def000320801608006830c351c81340800bf500d00c805a01db7800180809fa300b768802e68bc44000c080157f00fda4808009ffcf90000148004080612d011f04801417fb84005808000c70800125035acd00080802bcd002c2480fc080289700917c812a08000350800047a0ec190674080178d0513d080fc6ee7c8001808395fb0003f8800601bf7c006409972a500002480060801fbb0008e88068,
  0x800683028ed8803201ccb4002205a09000601b567000621e76f4007c085f54f000054806616e948000805b4a8002a0adadc00cc08014a109c74c803c1007b400ba0800cf75a4300842c0835480292acdb2c00a23179400012080003d080004f0f120d0054080137b037fd4800e022d1800180800cf1435dd88024080010f09e9e0803443ed380020098d38000a6505ec000c080009708003011137b50038080100326767c805a0dd158000a404afc000c0800469675ef480020cc7780042020ecc00520803df303ad70804808003df710d00809e01df8c001601bf18003821d928073e0800a9900357480880800c5b00210c800e082790b000680802e335acc0008080094f0ccb4480161e3d680018080328d0067088044c21d9000280806fcb0004e0802a080201d003b0480120800e9b2915b880120805f9500030c803e2ed6a80034,
  0x34ae40048338464015c0810c1f000c1c84ec5408bc0004030744000e0801837000dd08060080016f080023306cd110010080011952a0d0805c100001708000e93447c9001e26260c001c1566fc001e3b73d8001e08001910159b480660a0020005a1db92c002008002650525ac802409de040034080060d00311480060811401002af0802c08119a7000838804e03d93c0084080155f029ef480640864db700018c80ba08001c901a1788180080016f0af9c882a0080dbb9002f8884020257c4005a080a5fb0021c0800c0810f79002658800801cc280084080ef2f003fd0801e20a7ac00fc0802f41000824804008095e300da948006043e300014080d6ed0005d88042802334001e05a488001208021590020a48018080f86300188c8024080062f153a7c803c080edf70012ec801ecb4538000a0802dc5007cd480380a7444009c08034ff0896fc801e08005ad002da0804ec2411c0016,
  0x80008916e3608008034370033608974110001048016083b7850000a880f0088a5990000488038057e78000a08019490126b4801407e77c005e0800b3f003330806c0800bcb002b988018b3d2e800d2089a51700006c809e499478014a085f28100002c813e08002591468d880040811ec90001b08038080062f4cbf8080480800f4700a750807608012cd00137480300705fc001412502c010e5c5d2000043f547800424462740540049a4c00c6080013d526458803c1d97f0000e0afef40006147328000c08027af00133080100800dcd725d90800232d944007c229bcc00120822a93000090802a08007510312248050083fccb00014c80105d5afc0066098c7000da026e1c016c65c094001e081de810000a8801a0800335008e948090080e75500079c800a412ec000b40800a7b003078800808042c5049148800608030a305748480460801ad50a9590803e,
  0x2708c01b43373ec011408003970180248018476514001a080092f326798800c184a900088080010f01b54080140b732c500000885ce0831c1f00026480264a04b0009408001f3080023b00985900200800565409c58802e080064d07ccec8036083ecf900060080621582540144b57a2c00760800445c0f58880240813a41003d80801408017cb042c08801e081df5f00087480284323b4001845ebbc00140b1b7401b0094edc00ea81a1c00016080138b006414801e080010f035b38804e08000c508003010a74fd011c0d9a9c04d4080340f04036480220802287003cd8802608e1de100001480520803c9703283880300801e17010158801208002ef0800493005f7d0006080006d97d5f8806c080a4d100354080c60800a571e5d84803e0805a850006f880642dee50001e082e2d30000fc804408009fd030cdc80220e8bd800423f17f400540800151b74e24803879a914002204480800267476ac00ee,
  0x8026050345fc801a056da0005843e2d000620802363069dac80340801445000dbc8002080033d0272c0840e06fa6c002a5d9190003a08062ad00f2dc80120800095426dc88018277788003c0803cdd068130800821b0000046170964005a021e400030080064701a220803c0255a800180801ab1001f9880142ffed00018080014b0800185031461003c0833dc70000588018120308012408115b1000390808a0800bb70055d4801e02772004040603880034080043f0052b0802a080049d003d5c801e089e2000540965029000018813233753c003c08016d3000bac802c087c28500019480be080009d329868808467fd400008080063d8e10f08054080004908000bf03a799000a0d3fbc003c0800fbb0015fc802a08031f7009e28801408c8000028080085d003d508008080064d004d20804c09b8f8100001880026f19f4012002014c00220819289001080805008002f5297aa08042,
  0x80002515516080420800eed5a3c84805408000a3029184802a080010f0800427051721006c024648020c08092d70096d082c80802b310010208254080051508005d50052a9009608005a70178cc8004a6f524005408106c7000714801a0801b470100a880b817fd780014780a1000240803e05002068801c08026530014d0804808013c31b5a0080060b339400080950140034083548900030c8036080022300a6b0828408009fd2952f8806623e7a4008e08831d1000120800c27fa980024330cc00002080f0e9003074801e080111500bd808012080013308001c1020b0d041a080368f0059d88252080618700195480ae0811ddd0003088040bfc238005a080038f004794800c080419300081c804e19ac400012080002b073f8c8036080a6730080d080121b9f0c00246700bc001e081fa6b0016688048040308001e200364007a027fc8001281cb6c0004080e831002844804417d08c02d00f46240010,
  0x803d85000950808801c8c00018be0830003008005e7292a708026288db4006a089b50007408005f30092188016080010f590d5480260508700052302e2c00560809fe500a720801808118e5000ef0801c0800581019938805003a868000c0417400046080018508001b109e3ad002605d2c801080800db701eb0880042cc9700066080306700639c800c0e5e6c003e0800b7b0053308096061c0400cc08017a501cc2480f402f1e400b40800c912d69e4801e08000c101b2a08098080841300cd7080a606b97c008aa6485000b43b8b780290080064900b648804208002410916cc80520803835020ca080b60801ebb0ba0748054083b26700007480340803925029f048026080346d061e2880703f17b8001e08001d300812480ae409ce001149da4180044080e575001510801e08002a10b7cc48034093b85300003c8002068368005a0a9264010208000df0f0d708058,
  0x8021dd0487f480668d8d580018080fe1d000368800408000c101dd0080a22b2c6c0048080495500084c80080290cc001e08001af023aa08036080302900349c804c080486b002e2c807a08001c9015db880be0a845c0026080110b084da0801608007550143dc80d20801a890067b0807e08000fb06a74c889c2d60c400b2468c7800180800115080030500de190012083681500081c80660ea438001208014e7017a6c802408006d3036d5c800c0800b9300198c805401efe4000e0cec5000522554a4000e044630001806c260001e080015b01b7b4802a08017f517a11080542bb478003011fe58002408025f7000b80800c0809d150002f880540802db30014c080d601f1c4004aca8f80000603f65c001008002cf04dd6c80620800eed060af080c60800185080037100cbfd000a08005cb00393081f808001b110e300809c0aec180098bfcd98016020644801fa0805a4d00de94820a,
  0xa251980504080187f0a3850805e0d6ddc03e43f1f2c00060801ebb013ce080120ec76c001e1b7680000608001330d08fc8032080055d153110808a0713d4003c0802303005f0c8060208814001e089b7800040800a9310cf80800601f8b400321e25700024be58d8002808000650c54788038080051b11dde88034525ba000066e19240032080c93d0012b0802219b6cc001a2ac05800700800371004e48803c08003473737a080840664c80014081afed000d308016080243d00066c804a0808e63003e508016080664d014dfc804802c7fc002a08011fb0c37e0801808009a90171f0805cc04bf8005a0f760c0036c8f87801300818427001188860608059ff00074483500229b4002408085f900d484802e080097100d9f880320800f4d00cb848016027b58000c133e00006c08003590176b8801e0800d210028d4801a080022305daa8805a,
  0xbcec802d82470e800220804c21001ca4802c02ddb4006a0821ecf000558801a0b656c0022288cc000120990cc000202547800180802b55031d48800c020b700054080654b00a9488004081447f00126080aa0fb90c002e93159000cc2a9b8800d408036e300ff50819e080c36700013c80d208022ed03779084140aec980016029964001e180000727aec0808008000d308002810211c1007c080357b00d2a880aa0800d4f365fa480100818ded000114800c08016d900d7dc80780801e490a26fc8018082514b0003cc805aaf8168003c3f70b000502cc1700028080010d08003f5040201001808003f11ff6508036080058f187d948008a53d04001608000d3060df880600803cdf02d0a880360c960c004408004d51118a4803c04c6940030058d44002e74dfc000300cc2a00012080028134acc480cc0800373c30d74800e4c6b38000a08006530045e4803e,
  0x5fc24400240800a61046284800ecb0dc8007c15e1600002056f5c001808008bd03be248040080187f1fdea48014083d91500020c80880802b99001134819208002f501ca70816a082b32500032c80ee08000c50754e085ee60d08c00540801e1700087c802408000e901fb9c801405d10c0006822220001050b2c0003608167ef00015c80560804193000e3880180808995007f488018085717b0001d8806a0808dc50002f4800608001c1009fd88014c79fc0003c08653b10000c8800ab5e4ec006e0804645023e88806c080bfcf00478080540a0b08002e4bcffc00026b66d800940801931018270802408095ad00391880560800cbb001c3480d608024dd002f70800808000357364e0801205341c005e01fd40029c0803d7b00054880dc067e90017487c8e8000608000a375f594804a08002e701a5a8804e6698e4000a7e26b801460800cf12daa44804008006f111cd24805a,
  0x80004f0f752480ba1293f0006219a42c003601dfc000a8034030015c12c4b8003ca367c0008219b774000e0927b5b00002080a00803c85008d608032083e1cd0003c4801c0800935034bfc806808250d9000d9c8082034dd0003008018550016b082b208001f30288e4816e080023300a710827c52b9180062032344004808129d90005ec803c13f304001002754c001812bd840074056d4c008408015491ca06c80160fb52000c609fcb6d00000c8042066e70000c053778004a0802429008b548018080061f0046c4805404a1f4011408002930291dc8066083cd09000118808a0800cc70028ac801e08002b308003050234990022082c8970009b48008080065548de7482bc08008f500882c81b81806dc037202cbd8006a080413b029d0c802a080062b0bb080801808000ef0b00d0800808065530149c08010440fa000380211700028081db1f000a208072,
  0x115ccc00540dd03c005e17ad200110487cc0004208084ef0001f48034080086942d7ac803e02ff7801bc085af950000e0813008003f109630080d4080826f0006e8801062fd18001208007bb00a824803e087384f000028808e0597fc015032907c0458d8d844003008035650009d48010110b2c00120812ed1003e28801e080131900678c80e6072280001222144c007c0803841000abc801e080010f08001b7016459004408002650166608006080da5f002a2c81961346e800b401fb00002408000c5065fb880181167d8004a1164dc0042129b3001120369240006082a61f0000c0810a080012500dcdc812c0be3ac003002462c005e08002a50d4568801e080467b00093c80200801471093194802e080035f0e6be0808c0800fef005c088532114edc0032080485b007d00802a0801c3d0eb01c802808222bf000aa4800c08065a500a7ac8036081fe3d00013880ba,
  0x8004a3016ef480a80801607040084800a3967b0004ad54a140006080abfd0002908088027e40007e0801e3d0034448008080e3ff004f3c8004080009508003470309550026023e60001e0806fb500152c804605f028001e33050400a4083e4f1000074805a080427d000860801c0803871002f28800c080422f015e7080a4100618018c08000ef0db610837e0800e5d29587c80fc080164f000d34807808094e700edbc800c08006ad04af3c804c5d38f400060804847002af080122c2c8c00200800abd002aec805a0808329000328806411d6f001141164a8011a0801cb700339c827e0803fd3003d18803a56abc400020a8b60001c080040919ef48800e1420540028080258101388480060803c3501ddf08060080011b01d6d0801e2b9d9403ce080634f0004a8803c0802a4f0143e0807003f0c00008a8cad0004624c48c000e01a8b8000608238450006d4802ed23360006e,
  0x1208b000044141f8001408012af016f4080042709d800500802cff00297880d00807a110041288002082bad7000cdc8012050ff0004822f6c00042080011501fffc808e1cf02000364b6894001a049700003608003e5b70a7c8072326230023e08005b3028b24801208706ff0000f080540800ed10ac818803613be1c00fe08009ef0af60082da080759d00528c803ebdd4f0001008005c964929080120800bf5003c8480ea08000a3038088801204437c015e0800d8b1b1e58801c0548a0002c8a69b8003005534800d60801445319434808c086ddc00303ec654000c0873e9b00004c805a080013d3ddfa880180801e8f13b05880342ac0600012083572b0001ec80ba10825800180822ddb000a0884800229980174080092f038b5081040800419c0e72880300861b7300002880184e2a9800d6a8f48c0068089f1790000ec806a9988f8007a,
  0x134afc00680874b4001005dffc000c0800b3f002e74801208001df090c90800c019f0801a608013d902848c811e688ad000b408003ad050d488018080026906de1880aa0802cdb000cac802e08001eb1dca1880440804ce1020020802a0bf284001e08016f701081080360fb2dc001e14f048004c02b4d000a8080045505580082361b85ac03520800233010290801a027a24001c08069a30165cc800201b580003a020484009008002a14038548062080051103801880f40800dd505a24080c2080d09f0001c481fe10c240001031d8e0000608099af00380480140803b7104aca4800ca1461c001e0b3c229000008801e080144d1ece14803a0802903008958806c4042b00018083da1b000120826c12ba680042080109153dfec804608000c508002ab0162a90104302cf0020e0800fa70273b4812c01eef4003004d004007832b50c012c61539c00f2,
  0x1a4650022606086401c80800e7105322c80b4081f2e5001614801a084cf57000118803c0a5be0005a0806415000ba4801608001a5031c80800807af3000a808012b50a3d60800c0243880004080004708002c507380100180804d27012e10800208024f506b86480480805707010e7c800a080396b009018805c0801e6d022610815008ad62d000050837c43ab080030080051b00d908803e6782e4003c0843cc700029c8190081405300129c83320226000058080049d0050708006080ffd9000954800e0681e800701180c80054083fb99000120802405962800200816475002d588006080094d197e24802e080011908004d5018cf10050080241900319080a6021bc400622d2c0000340802d710b3cb8802a08005d500ec1c80020cdac000587497f000126bebe4000c080d279004e3c808a46f140010808182a50003f0806e598834002208174eb0001b080140800c110144e88006047e940010,
  0x80d04f0001448164080875900aa6c800608013c300802080960d8c5c005e54577800aa047c2c02a602daa80114533330002e080013d08002a5029c4d0006319638000c0801ec701f6b0809c08001850baeb8801e08017f31a907c80de080002506180081ac020368002a080b70d00017c80220802353000810801a0e6564003a0d3b18003808790eb00005880ea0924a4002208036ad0314a0807e08011f5135d748002cda1e000460800d4f08a35480da0813d810000e0833a02301c00e0080716301069c8136080bc23000300803c01a0880074085e873000260801002f580000ea5770c0012180001124934080100211e00056082ab3500061c800a05c46004a0081e62b000160800a0800a1f0069cc800e1198300006080022d8165d480220800595012ba0801e06729c003e02f458004008008e9006408801403d1c0001613d4cc003e11c0a80024,
  0x8202c7001270803609633ab00001c801008003b9021cb4804a05cb30004e0eb5740066029e48003008047c30345c880d80b0f497000008800c08005ab005320800a8fabc4005c02ecf4002a08007f70cfa00806c08010e700d5b8801c08006a300fff0803e080018d00c734801c4ab9ec00a2080002518fc78806e08010f3001d2c822e080034700e9c084e651d91c00302f3bfc001608010b100a3c88024080041912cd20801e080346300cd14815e08001390142a880ac0805f27003a50801e99222c0024080071f13fdc4808c05c5fc001e0804681027c98803c090f80002206015c00740826ad30004cc80700800fef010dc4803634f18801d00801ae3068878805e02ed940024b1018c0032080003d0ff10080180800e9500ceb0803c0801b6503e318818427a470009008107cb000e708072080363701e8dc819e0800e3b04a610811a1babcc003209239800060800d2d0136dc801c,
  0x804dc9000dfc8036075e000006080050b004894802a080efc5001a6080480831a770000d0802288dab40002086e64b0001b880a20800b290062bc80ba61bcb0000a0832ec005a0249a8007408004b13761e0811212aa940342021b5800623728b4008aa06a2000640801feb1483c881825fba8c015008072d900265c80400801b250635ac8036080175d1b061880241e45c0002c058b0800ae0807d3f0045f4808808261f70000e4800c080049d00b61c80bc05a97c00041049340056080a45700024880100801d9f003a68817c3fd96000ee3425dc03500c8cbc0018098f7400220801f1b001a70800c039cd80012080035f01038c800611a7f80042509de401b6080215b040a28834808020ed016ab8805c08002a120f990800c080024b012ff8805a080f9fd00083c800a61fdd000060803a1301b54c801a0806791006f10804008046b101e3f08020,
  0x8002ef04b51c805608019cf0025c080100800a8500372080420c3fb405b8041a0c01b80813c9700061c801e0800ae7ca8e80801c0813cbb00010880200800c410a8148805e48a4940036080004f115b60807e0808c990013a48002080013d58016080040800233016ba8802401b3f000020801445018c94802a3a5de800241148b000040800a39002988801224834c005020e4a4003009166cf00001480e46d31e400281f623c006e0801f0d00a6f0804813c54000d004a160000e0806d7f001dfc806a4011f000320cb22400344db7dc003e0803a030016e8807009c404100001880cc086c70004a08103db0003c480b234aaa804b04acbf8020accb09400fc080416b014a6c80ec0807781003afc808ab971a000040804c99008e6880060801ef70167348038081bae500064c80043312e4005003757c00285c331c00540801afb00f1ec8008,
  0x800133080015b1bc1bd022208014e700ba30810814c2e004b697ee94001a080122b0934408016489c5400020800347010f708036080010f1947c48018081a5df000bb4804653bb180014bf65c00102078dfc003c2737c40034080a0df001704803e08137f50011e0800a9e30dc000e0801051026e908022409d94007862b8840026083ac4f000050804e0807ebb0086b4802214841000020800e950011b4801e046310005e08022b701b2f4801806daf4016a0a72231000010822c229818040a1b832c00e4080a907001a3c8034080134300e3dc806208011ab000dd080100df5f0000e080b8f9000134804808015490022cc802808018df0017f48026080092f047878804e0465140018031604007608025430253b080f866a4e000a80800071bb31f080164e3fcc0018081507f000114803208046c702a5b0800408021dd03079880540804121049da0801e0800c070e5d34803c,
  0x2e4d6000d824f9f000300a30500068081032100020080a6080015d720b94800613b7680036098ecfb00000c80140ce856f000004800408011a71543ec80420801db3002da8805603b4bc00126b45f8002808003ad6f2118806208001f39ca39c807c0842f430000cc8008052dcc012a08016250a9d5883180802e1f095b98810a08024d70069ac8352080cfc50002a080480800119017d908078074220000e080b1f100059c80060802f6f000a2880160800047080045d039b95007e08b4d0003c70df58001aaa4ae40046080004f14d3788062080080f006cf4803c02fc14008a080089f0d6fd88004026d00001a08016451394bc801202d928001615a7ac003648f750006e0e35f400240800ad90028b4804808370d5000074800668def000228eca34006e0adb90003c08199e50001a880300800427004a3880fa08001c9012ad4806803ec4400604d5d1400d0,
  0x8004c706a590805c0808eaf009518802408a154b000070806604c8c40030080164f2228b48090a6003c03ee09a86f70000188006080157d00917480a825e03c00320805d5b0072f8808a08fdac300001480dc1ebd9c002a08070870004c880080801f5112810880540806a6700fc708058081c4a7000360801e77c634002a03e310000e0800b9b00425c80ba080006b08001df030ec140a0081180008a0800b930025148002080654d00284880cc0800bb90096d0814a7f9754045a0403c8003803960800400801471003fd8803e0c6c1c004c0809d3d0026348098082416300065c8028080b07b000444806c08008e900936c80020421d8002e080404500fa74802a0378480020257fc80058082244b00016881ca177454016cdc560c00380800377008d948018080f689000f1c804e03f1600048045af0000c1a3d88036608078dd000f048004076be4000208245c50000a08040,
  0x8001f3038d388016080335f0006b480484bf24c000ec4d2c000421309e4000a0804955009078802c23f570000a0801c4f00fe0480f20802513018ad88154080049d03dd1081ac08007570198288022080317f003dd48008080c03b00015480362774d801ae06ebec02220831b9500070880c017d228010e080e8db000204807806f56400120800371065388808a08002ab15e13c801e0804e0b0019f8800208018c70035d480ca08005992bab20800208018ad05749c80060800269011d50801808001eb078c2080240d36a800c6080a6910077a48024032a7c004e08000ad1bc75881de08af840242084a7d7000068801801fdc8001e02a61c01140801ce10070fc803408001af08154c80c608002570193e081881bc5b000a82b45c001a81a5a7000020804c33001dfc805e080067913a4308054080151700145880b408012b300d1a080482255d0001e5dd67400120804b49002f108030,
  0x800b29a0f80080180800fa70052508018023ca00030080004708001b10549c100680d783000a008000bf0431108038080103d0616c0805225983c026c09a87401c808012310039d4807804ef8c004c44132400788c00340026325d50001608057a1002c64809c04e26400680804e3d00083c8300080082303164c801009f6fc002408021e900341480060800035085ae88018080294700d3f8800e0d084400460803841000bd080201553b0001c080b0fb004428802a895f44005008001af01421c80ae080283d000e08801c0807ced00435080ba037ddc0006419730000e080218510891c8052080115f005550801e174f6c024c0801327137bec81a6080089b00df70806c080349d05370880182e4ee80006116f3c0136080033b08004d500561100180802fc30157e080140acc7800fc0a8040043c0312480048080008b080015d0699d900180804f87009d388012080175d04e3248026,
  0x800a810042d8807267ce0c0096080049d411eb8800c0d647000120800de512f0e480d408002ef080033b022ed5019204eb2001e6080145900c58c811a08008272e036081ec4e1c2800c04737f800b208000ef011754803813d504000a0800577016860801a510c1c0004080082900258c801808012b918ab6c80b403234c000608069c500d440802a080085f0042cc809608000170bcac0803093dce00014c37e28002e06ee14009608025bd004d10801408000fb097d48817802f8c8019440e370002808000ad514c20801208283c0056461f5000a205542400580801d1b00243c800c1597440012155ee0006e080403f00942481320803a4b002e60809c3c0c580040080038b22615882de08000df02625480f6062b000040062580000e8a4d5c00885a702c00180d9a04009c080563302eb3c805a08080e700b2f8800295feac009a,
  0x8fbc9b00001c80342fc13c005a080151133dc6880320801871000d0c82aa082973100006081642932d80024087fc990000b0802e08006c503726c801420a724005437636c00400a49c9b00000c81100808d0100026c807c07ab2c0062080201d031658802e096a88100000c802a93dde8000c54f3c0004408001cf01cc7880c601a1f4001608000ad4fd58080127b495c00660ff0f000260800101080032b01e9ad00d6082de7500028882ae080534100273480f60a759001fe0800617003bcc80b829e5fc000c4c6b0c00c60359400014089fcfb00006880460aab1400020800b470067e880660801c8100a6e48048619da4007809af6c00a004fd34002408018d902432480443bf6fc007c08002e7d85e5c801e049a5800080afca80046080153d0320dc81160801675000df081060800b7b366dd4804a695bd000f008001b780eaf0808818000251237208054,
  0x8025190a7838800e2f0f2c003408021dd000ad4802c45a93c00280da8d4008408013f300e48480a2080738500a170804216b3b4007a08514f90000c8800a9ad10c0002a32520006a08040f704c70480142eb214005a0ad050004808178c30028a08082053994006c211c8c00028a7f0000360800fe900283480e262f9d000d4c5ec1805200801279002868820c1511b00006085e987000034802201b48000b0a5a2a000ae0800e95002aa4808e0800f4f0226c8802a4e8064002a08000590800095105001000e425d2c000c0804409004e5c800c7a97f40096035af8000a224fdc002408856cd0000fc800608002b3080a608074080028702028880300800071078c88803605d07c00d008008e12ee5dc8078092ecff00003c80120308e8004a08006fb053644803401ba14009c08007b5ada53480902c325c02e44f4ddc0054,
  0x812a63000cf0802aaee3f40054073d04004e080071f03a9c8800c08005bf0034e0814008003f1009b2085580807295004ed080f60804d59000914802896ec34006e08023630158488084162010000a080048103bde480200801b6b1d3f2c80460811b55000210802408003e5d02c488164081ca000f637792c002a02806000468f637c001e0800e950f6bb88006080fb3f0048248084080125f02763c8008080b8c10004cc801008002ab029b2c80ba08000970800281056d610012135a5c001e097b0000b408012af01ff3880380800f2908828880540afa80003c4b00080034080756b000d2080440800ffb0086a880100214380054080796901179080b6080281f013ed480520465c0035a0804307017d5480cc048edc002c08004e122f3fc804801e85c0022080013700bb98803208003350c49f4804680e8d8000e080e7df001da4802e080001129e920801e035004031a0803491000f108064,
  0x8009a30473208018cf665000720e4fbc00b2082ca3700052880180805f8015c404b80016408095b10009c8801056f5c8001a080061100b55480580219cc00aa4e302001bcc3a6a80070080050360145880ba0473c4005009f6dc00cc080c10100029c80761d9af00132237fcc01b8081c763000f7480243270a4005a0265a0006001d420001c0800053880008801e05967c00200812e27000d848028083d60100003c806e08001df36dd0080640511f800a8080399b000f4881ec376b30013a0c62f3d00000481120801d4b0538f880d80803091007f9880e058844800cc4874f001ba08007cd259ecc800e0831cf70000e0800a3d9a1c001403f74c0028081374700044480f208008ef18a1f0801c080dfd50001c8800c02ca60002a08344dd0006fc807a0801b25005be8809c0801e8900d66080d20802b6f04d13480660d8ad00010,
  0x21ddfc002408020e3006914800c26516c003a19fd7000182df8400044080023b010f78803a073d340246080099b00433881823cb03c01f00801741094fbc80ae09e0f3100001880200948855000028801c08000e3056e80803839f4300238080285b01eae08282215de4004408008ad0b42ec8024080add5004f0c8006080114509d0c0800408001751baae880060871059000024800808a6f4004c0803a510003e4801a0808477005cf080460803745078bc4808008208b70000ec8060029c14009a080017f080028303d7d100560800fd160bee480400e92740264080022d42a22480320800095071f7880280d63c80044025220001eadf6d400124202c000dc080026b02b8188036768d4400420692580014080056500aeb080360d7bfc030c05bffc02b6080808f0003008084082a307000708801805ce3800060806fcd00030c8044a2a07c00fc0800059867fa480ae,
  0x87a19700006480163742080080080252709143882342e3af0006cd08c58000c08c8deb00008080f408030d70013c8802c08001191b7b40800c0803dab0009b8806408008ef00e0a0801a08086d100062c80220b1528003c0800071094650801e1649340036080038b004398802c0d3df000c408006850b3e08805008043af000878804608005cb036f84805608c7ccf000070801202aa7c000a081c8430000a88048859ae8013e03b10c02f40ca884002c01ec4c00100800f95008b4480600482ac00ae080164f00d3b0843408099310072288054b33740002a14bd24001e0800fbb40aab08018062f800036080013905f5ac805431febc001e0800611066dd0803c0800f17022f28802808003a9004938812e0800dfd0734848022080e449001488802c0809f2f000350802e0803a790314c4807a08006d300d8e080280b6a30000e08656c000608001a300d8688054578800001e,
  0x800cb300df9880200820a19000a4883120800ce5001fb4840c19526400a80801a0315795c8026269c60004608003f101c764800e0aee77f000008801c047e800074169678000c080085300c080800a068a9c0012080015d025db8800209c44e9000014802808103370001a480120804a45002310802c030518007e0361ac01960ae810003202a3d400e2080d42f000438833803b7c8005a08043570007cc821c0b7554001c3b46cc0012080017b049110803e086634900004480300e4944003608004812f2ac880a608033670671c480c608fcd0002a06d344002a02ff28002604d56c00340801613136bfc804208001991deef0802c08004c103a2b8803a030da4005c77533c0006080063d0187a0809a080be1500087c80b4022a0400d20801fff002a608032066bb400fa08019a91ca23883bc08069bb014dd080060859c4700002c8012080098f004120804e,
  0x8f7c2100002c80709e673c002608000ef058018801e08000b308000fb01432d007e035560000c0801147002648800c08007bb1976308016150bc4006c05825400080800bcb00fb2c8012081d587000ce880040800a3905bfb08056bb705c004608ae937000018804245ef6400ccda427c0002080012500cf0880b4080150b0532f0805a08096ef000e9c801e0801445174440803608069c50010dc8058087652300002484e806265c02260800dcd00c31881aa0800049080020b05582500ba08285df0003c080081ef8900006086582b0000ac80540813dcf000c7480160801b59002490802c080062f008ee8803c0800c6d4c328080180801993002890802e08001af08001b70523ed400820a2bc001c14d1ec0032081e71b001658805a0811821000154802a6dc640011802bd100008080422f033400803a099fd630000248020159d34003008025b1001d14808207ce78007a080c5ef000b54803404c65c0074080591b000e2c8016,
  0x46d814005c24460c001834076c001e2b8be0001e12ac04000612f03800120358940084080357d005854802e043e90008a08001330ba6848036ae50d0001e02b92c00420820f6900015080d81481a0000e170fcc000a08012df00cff0802a0800239199f74806e080006708000bf04718100b20b88b4010e08003fb3d4700800e1b113c0076080038f08004ff004c69009801d3380064729000015e080107329230c82920802db300942082600810edd0006a0809c5b4e18006c080071f00d670801e472bac001608c68800140806689000440801008021130041a0801e617754002a98211000620b04dc002a080034780aa78803a088968f00003c806e08003f13d95c8801203aa3c00224fb240009e03409400b205dc60027008004a94014c081fe080078d004a0482be1759c80056b2a9bc00eedc9bc000fe,
  0x9a5b800067670bc0046078540003008003b901e4e080446f1238013e7d539c0064080137b0a4ae480060801091000fa8809208006490035d4803c02eff4021a0803ec904ae0880ea1c986c004e10c81800a2080076d65bcbc823a398f70025e0470c400481e821400320803c4f003020803c04ef98000c249c5000240c47080070080012508001c90159790002080aa47001124802448a5a4006008141d3001814803a080008b08002bd097819003229389c001c08000a73e11748002080014b0f0778804e04658c00120801a890103a880ba0c406c003008197c90000f480a808000e3080013d0a8ebd001e08006cd007af88064148f20003010000131d3040810a0806317000afc820401dac40048080a4ef0034b4802e08001d3452988802aaa481c0104abed5c00b2122598053608260f500011c800a0566b8001e72faa4001e09a500001e,
  0x51b280120166ba8000608000470ca1f4800c3053f4003e159e0800a808093d7003868800a1e2634000e034778006c081961b00119084840843bfb000048835408010f1000f00801408012c10247e8804e080066500757c8036081466500107080240802501000f98801608936650000b4800c0800da30034148056af7de8001808003730a0778801c69cb7000140801273001dd8802a69e2dc00302045cc005a08229130000a08016080ca4b000a5c80320dd7d00076080729b00e04c8054170e1400145f0414014e0a7d480060080103f3138a88080082e3b10002488016080007108000e309d1f50008082451b000cec80240cac8d5000004801e03c8680022080017508002f5049615019a08028d90019c083d0080399500d260801408372800100b38680060080139f007698803e4149f40006080039700431080900801619001490808a3d741c001e08000470800059234a6100040803c6502d97880e0,
  0x8222df0003788038080051106a3888064030390003e8e595c002e41fd78001a080775d000214801c0802ce30164ac803e27dc90041408002f900e73880fc322210006407a7d8000c15d350003008004b101a4f08096080099b05a654800e080358f007d48807c48d6b001f408017e9077bb88042679dfc000608770210000c88022185364006e3aed88005871e668001a08017c9033dfc80340803db5001be4802a0d6398003808021d703abf8800a42d3a4000e080118d0017a880940824fcb0000f08032a9199c01a20896d730000188264073c8003e00458c0000c080092f0044f8803a27bcc400320af1f0013c1a917800200803f5f001e2880640802a01020c10801e08002811c8cfc80620801e0b09ec90800c0d6178001627e4fc00140804b77037c54808a0801633007a30804013d9700044080079f06d7c8803a0801183046f148036,
  0x80008903c49080c40800a1317062880b608013eb003d7c8016080263500093080b604357401300547ec001864f05c000808003f1039cc4801e0804393006d88805208ac6cd000054809e0801279010388819201cec4020a08003f5057b3082921ba734001408055070134e4809c0800ac10119d4802ed5f5d000420800053080006504aed500120800a39048ee8802a08025f700cfe480360800b650488e880300812e87000678801202be6c00722dc7e0000e08008710739e480e205ed40001a0805bb101c73c8082a46c58007a080134f000be4801008571c003e08026d50020f880a20800115080020b011cb500a00eaa5c00a2080e08f00015081b802a2c001ea02313c00060800059080007f360f610044027b18027c0804a81039520809a67fc2c001e080069d07ccb080680801cc902b2e0800609ca34002a08002d733644080a808022210bac5080520801f91007b0c80a808008ef40efcc80b4080189b09627c8006,
  0x80e8690007f8832408001c10800649009361014404f818001a080157d003c1c802402842400161b2df0005a08008bf81fef48050126284000c08de527000044805a08584690001308030080f47f000430801e0802a2f00069480661357a80028039f4800260800e7d0053b4811e083190005608016130159ec8010a6ded400e0080576d006ea481004f7874007a,
]

theorem S0 : RSFrame.seg 52999785000000 52999785997144 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000410500004514500114100114110414514410414410514104010400510004114414104014504104110414514104514504154150555554155555510555554515515155555514155555515504555555554545555555545545505515555115555555555555555155555155555155555555515555555555555555555555555555545555555555555555555555555555555155555555555555155555555555555555555555515555555555555555555555545555555555555555555555555555555155555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999784991808 0x0 D0 7518 = true := by decide +kernel

theorem F : RSFrame.finOK 52999785000000 52999786000000 52999785997144 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000410500004514500114100114110414514410414410514104010400510004114414104014504104110414514104514504154150555554155555510555554515515155555514155555515504555555554545555555545545505515555115555555555555555155555155555155555555515555555555555555555555555555545555555555555555555555555555555155555555555555155555555555555555555555515555555555555555555555545555555555555555555555555555555155555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999785 * 1000000 ≤ n → n < 52999786 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999785000000 52999784991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999785 <= b) (hhi : b < 52999786) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999785 52999786 RSData.cov b hb hlo hhi
