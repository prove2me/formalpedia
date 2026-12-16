-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999714
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:19.228639+00:00
-- url     : https://prove2.me/submissions/556b75fb-7fee-4d03-aa34-11e45fe94494

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999714. Every even n in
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
  0x6c69c000c33878400c611f058000808028f700bb488072080095f038bb4802e080de190043c88038117248002208024bb01ac7c800e08033f10016e8803009fd58001c08017771dc160802a0f189c002a1d69b800020f0b8c006acadbe00078080fa7b0000f080863258dc00282f8aac000e0800acf015028804008004c146dad880a8080005908007cd02cad9003208005cf01eeec80346c5e2c01e0080090703c7a483fe08009f71f20a081720802e790009e4806c0874e9f00008480080932aab000014803c08061570002bc80040805c6f007434801428ee4400060802069078460800a077f4c007803a94400660800061080011b08463100121f863c002c0e966c004608002bd04318880420800cc76fcbc4803e060c38003026fcc80048080074f002b28800c031300002e386db4001e08004b10342d880187a52a800120800469080051b00699d005c0242741632,
  0x4cd1c00440810f7300094480b2080103f00a7588014206c0000a20adb5400964a6b70038a4a2de4000608045e3032290801201f174001c19c5e4002a080019900f0c080480801b65014a308006307e2400549e0724000e08027170087e0802a08093a700602c8058080017b011e74804a19d1e80042080086901405c805e78ce88003008b998008c03e3f001d8100001d2041e0806201e3ac011220551800f60803b7101e744804a0c9818022216cc540112442a10016e08114c50004ec8018080015d0c6504802408003fd00f4ec80c2080c919003268801c20f880003259e9cc001639a4d000a4084e4910002d8800408001c904c920801e1590e40032490900001030c060000c080003508000a30f57a9003e081221100232c801c02ee3c008608016db003ad8810802abd807fc33b10000da0335cc0028,
  0xb576c008a77a620004c083d4db0000d8803e08005572fef7c80280802db303bc7c801e08042d30007808020559f400046111504003201d3b000421fd2e4004c09ab80100000c801a08003fd00f500803c0ecc4800cabef64401a40800095061e6c827e08001f7059510800c080016f00c57880663a801c008208005d1007ed8800608028bd02db7c80023ef5d8001e3314bc003408009a90318b4804208010bb0fa5f08044d7edc80070286e78004e080ce2f0044c482a209c6b770000088114080044f0bc1e080160802b99001734800e080191b03123880105ac82800320801bd10008848076271218002c3fbf30002808095e90009c0801a080083f3ff344802e080050b007f50802c13fe68007004c9c80002080039701409c8028084159700023480e40801b23022b3c8098055e8c001c080013d010a04812e040f78047e20b02c0074ae0c640010,
  0x808f71008f148078035654000a788eb00008033aa0000a587394000236ee78003c080163900ac10805825a2e0003c080667d0022c8803e085cc40024067cdc0136080025f20e428802c04d420002407c2b800160800dff07a9948008080035904e944800a0800059080011b028579001e35109c004a080217d003998809642a21403d20801b2f002938810608002dd04620c82540889dc002a8153600058080060d038a908098ca19c0015cbecdc8007c0312f000240800fef043f08802a09b524300000c801a0815d13002d40801e0804bd9000434800c080a105000884800c0804f85015bd48042083663b0001308010080580301c7708036080279d004f5c803c0801345000c0c8024081196b000234801286f8e000d208001c91598948344080eed5001624843e09050800e208000d353a804800c077ea40024c18954001e08113bd0015a88066084276300003c802c,
  0x802225004e708054080699700045880b82aa098006608a6d3b0000b48374c8195c03a00479c4001e0801b91001c088032081c7c90000bc801e5280f8001e080158300118c80f0080bb4b0002548064080bae300123c80080800edb08c3d4801c08002690417b4803e080159100c1c080660934b43000034801c08068c50007bc8014080041907493c804812d88c0042080014b08001f700cb01000c58b1780048080031306b3a8800a0810051003aa48012080059f03d8608030080e07b002c40805c08038e1018ad8805e08006490073bc8032027fc8000605ff3c000a0803c4f018c1882c608026cb02ecfc85da176a180024084ee4d0000c0801885d85000200800a8bcf9310800a0800989245f7c800c080061101b7a4801a0800409022a90801e081aa91002024805e080bc5d0001f8808c2a4a6000344c3008003201d6ec003a0800115040aa0803c0800acf0b8e7880240800f95086ca080360cea3c000c02cc4c0014,
  0xfbc1000120835ec07e008978400148fc984002a0237d00054080055d33dfe880040cfde0002c082cb6f000128800acc8424004eabd03800360804ce70013bc80180811d530010bc8074253d24001e0800c77005e78801c080011906ada0802602d97400580805045003924801a0879d000101a71b00014080020b012d188012031994002a7a26f0001204931c006608138eb002800802a08066cd004834803a080010101cae8804a0807c73002054801c0804e9b00a59c81d605fbc001b608008cb7c3fe483e2aa289000445551d800060800737011d048108080042500391480880803b810004bc80861510f000061a7e5c010e080446f003538805210000173eabac80121072200042273654001a0345080028168708002c027b80003a080048b08be24800c068a3c005a50cdc0000e0801ce10071ec802a,
  0x8089c30018b4803c08a2ad900002480c2080024ba02200801608027d1067a1c8024080033b7a8cbc8162080014b3281b8803c0385b00014055b880076619f5c00f008036ad007d048030080025f005fdc80440b10640018577aa40030100e8c0066081f00d0006e8833608021f1003bcc805e080bc33000510819408002e7048fe8820a0829521000a248010a1133c0030080152b00504c804808012d10104dc801457e46400fa0edbe8004e555aa400924945b80024ae6c80007008003a93f82e080120943e0f00003c803c080008313284c80320801c8b0015e0809a08003c701023c8036094e000024080004f058f388024075b70001e0862a4005008002d72adb2c8028085079100003c8110acbab4002a080052708d7f080b81b312000060800d1f0042b480060800259009ee880320801e170117ec8054030754006c44506c00060859f1b00012880360830dff00082c817e,
  0x825a870000f8815a080107b0043d4802408001e718a974802c1a80f40114080033b030a5480760420f002e2b3a114001e08000291a3b508044338eb8037608026ef000ffc8008080071300370cc01008004a9cfe82c800e0800e2f00cc50806c0c7628004e08d4fa100004c818008124b10002cc802e1a45400048080098f005cd08062081300f000e5c805e096ab0000c080269b02eae880261116bc000a2f97780048147d980008080a4d500044880461880f400082ab174005e08008e907a7c080182cd1b0003e3d165c002a32e94000e208002bd011f3480203b69ec00ca0801ce1005298800801dc1803cc0801d9900110082bc0806283008508805c08639000060684ac00340801aa70da31c809e0800119080014b279ca1006c364648011208000b301734c804e08089f5005f288018080090700b05880743bc5900022081e03100015c800e252310000a,
  0x26b28004608057b50007748024100001f8004cc8060080591b0003fc800808002a103c77c8018080e68d0005ec80824f578000a8476a3000fc133de8027e08000b30800463058f8501069a3230003c1818180296080943f0004cc80760800d870b376080300802a2f006540804809ea9000aa0802f27000a54804e08006bb2006c0800c081fae300009880100800bc3001848800208008bfd8ff7c80b408003b30268548054080013d056204801e08023b100365880d2052874008a5cf480001e19116400160801b41009d388024080079f067e30804e37f38c0024080154900243c812681ebe0048e08e00ff00002c8234095b34016e0271400046318ec4003c0cfcb4000604ad30003c03c61800482e5fd80062021a8400220801de10199e0802c04eda800280800851010788800208001d300db74803a039c00005408007cd3084d8803e081258d0001fc8012,
  0x8011ab005bb880300804735000f98807e080011b08001c116da4500361963d000547af9f80480082132b000088811208002e306b12481766de7480030045358003c637cc00018203cb00010053bb0002c087c039000068807c0800191020e20801a042cf40042080035fdb7c488058080146b00934880b645f86c00941ce81c002a0800d816173d0802605318c0040080037700771c801e05fb38006c080063d1d05b0802a04fa7c030008046d30010a48008080107300289c806a0801981000b88809c08040eb00348083ae0800c830055ec808008035b703cf64805408046e5000584805a6675680060080570701047881bc080b827008290804e19694c00420801e6d0117d0801801a740001c080043f00c5588014080aaef004060802208896dd00009c80960800b2328ce30805a08c96d700002480682a0b2c0040bd97d40032093d26100003880340803659011ca0805a08001f7023f04804a,
  0x11a7e00014080918000ad0827c001e0802443090d38801208070a501e8ac801825ac94001808001a3022d648050081a8d90002a48022056340000c090808500001880180802513004c388006080a52900066c8024537564000c080e8af0002ac8026080002508000a70724c100040e2c080006c9d9d40012084ee8000206863c000a02ed10002a761ae400081f0d2400040cfeac001e08004d570c968809c08006851653f0805014677000e4094c6b3000038849608056e700b8a4803208129830001d881fc0800fe90010e0804e080252701d9dc801e025cf8002408000fb11988080180800827013530801429d0b8001e05f2b400220801b310024d880e41618e0011a0f2c6400de049e9000183b55c0000238c8f40040099354700000c800e16b6a0000c08002f90079b8801e09bead3000014803482dc3400200837a8900004c8006,
  0x54d5c007e1c6788008a08000c5022dc480b6080028303a94880dc08013690011a0807e025fbc001e080ce510024188014100010f0616c0811223ee54000608002d701383080540802ff9005b0880a80800a4900619882220651b400c29efab00024a337c80028a91a18001408008230022d080240a6e38006c080018d00fcb0832a1df82401f6023a90006c08013c300b8f88134080e4b50039d08012089206f00002c801e0810957002230805e51afbc00120800ab5003930800808b46000280800c2f009750802c06866800300719f8006408001cd09a6508120080069d05c1f0807e080008bc6603c8038080d2c000403003c00181a35d40018081900700050480a209ef2d1000018806217923400060a6d48000619afec007208023090ef968808e01b7740134081e763000194876803ae4c00a86174ec00d008e2d8100003c802a,
  0xa0c78002a084c2eb000104801805087c0024c1a2b4000a080290505494880b411418001a60800aab16321483dc180000708000d362738500fecd9b800088080038b0301b0814008cb465000050803a0a00d4000e0cc7600052080035f11bd3480a417e96c00280438e400cc1365fc00202b2bd400dc30e55c0006053958005c4d5c90007608002ab92bb8480361a4a68004a02afc40006080abd300b2288058082b063000288807e2bee340048089935b0000b4808c49d84c049e0813a810016b8816e0d303c002e1848f0000e3a088c01da1e77c000c60655f4000c0d29bc00060296f0002808000b308004bd032041001a2655bc00460800e2f00c18080126df0d4002628267000d00ce2500066080003b0800115144aed007808008533e13548012080c70d001710800c0800065080022d02c179000c08002b308b0e08006,
  0x80011b08004c7027f6900dc0f1b000126080044908f1cc8380089026500007c81a817cf94004808016c3007b84800e08006a1002a28801c08108d9000180802608017c90015a4804808000d3080030502f765001e08004d5402128801c130fb000980804613000700800a03cc24002435085c0042080002b2641e0804a0673940070080b8af0042cc8032039788006608000f1d0f6cc823202e2a800060829807000654804a08580bd00018880120805a67000b3c8016080229d0015d8802497c7a000200800c73006e6080c016bda000540801acf0023088016080004718d56c85a8080184d00100c803c1286a4002aa7d410001817f900000402c688004a0805e7501aa74800a19e3f0005a2aad04001a1b70b800b88edcb800500802983000568800c08204a7000ac0800a5d8094001aa70878008408003c7014fb080c40804b130008b8802c0a0ed0001008012df00ce108014,
  0x8009d901e954809808001617df884812408494cf00014482a8080024b0905fc804663db3001220cad089000004804208013693024e88042376954007804f52c019608072cd00025880c202890400ea087b0d1000070807c964908000625818c006e265df000460799a4003cc8a0240006032580001a0801d210c6a34801e081641b000eb0806408012fd0b2368808a3e2f8c003608000c508007db0136f902f49c1c20002c0804380066b417bc008a080130700aad880fa080a1c5008454816e0fe028002c9417800210080191b0074e080940972e3b00001881ce049c8c002a2a7db80024080064d0c6300803e030584000c0806983005fcc802809ae3d500000c805c2bf784002409984bb000014801e081f109000be080220ab7d3100000c806e080041b073f4080540fcad8005408002a5138310813808000ad08001a51a7801006023bcc000220825fbd0001148122,
  0x8018b31ede1c800a7fbf48000c02784000240542e800b69b8d2c0046baf180002c08457f1000038803608245750000748060080025900ecbc8006080025705677081ea080db730047f480260806631001fd0807ed64dd4008a09b9c000160804bf10004bc80429c3150001e080148d005c94802a0801a3f030a8080440802fdd0021e88054080013301e0d0803006643000280290a000c0080008bc9b4608012082243300126c8104080ef2f0017e48012084d0cf00005080346beb1800066c5acc00240379a40072080003508001d3175d110374396d78016635be0c01f80801e4f0161f48042080044f1b57d8807a080aa81007e74803c90c8bc004608006fb02efb0801a08021a100539c80420813ecb000188803682c99c002a073ca8001e54c25c00660802e25000c50800c080113902dcc880ee39abe400f620e9b00090080074500b9108002c2eacc0004,
  0x34a4802e008003b300f978808c080132700cc2080060987a51000014801e079b08001e02b2dc0040080138700579c800e38cb0000060800773005254800a03492000600800c611c25a0801814c0700074080010715aec8823e082847b00063c81fa15425801185e4868001e113d8401989bba6400c00941a1900003c8020110df4002808026cb00b8d4806202e74800c008003cb6afd78c07e81a15c00540802d1d000754804c317b8c00320800407003c98803c5193b00040080018d05a1b0805a08026290207e4800208000f10197788094083bacd000150800233de8c001008013690016bc80440800161231184802a02b250009408b26db000018809008001370282788044073be001ba6c671400141eb1a400060800c5b0ddb8880482568b800e408004c7868d2085b00800049080006b17c40100684865f0001608028df006a2c804e1e1ae8003e,
  0x80010d08001eb015d75002a08179e3001110802a083234100005480f80805d0b0004048006080061fa4a5e0803c0eb3d8000a75d254002a04e0c0002c04e0b800100605b80170080127300a328804c166fb000f8080894500022080d81ba930012c0800e8701149885320800b6515ddf480024fc810004058b270003614090400020800d69278080800c0801aa71b92f8801e0806791000cd48028080493d0012cc80a20800edb3c6bb880609446e8003e39133400a6080470f037b3080600800a7f066570804e776ebc00080800065023b7c80700531e4000ca6284c00380802f290292ac80780808003001c8480d070d16c0056362f000058080e5cf00231080aa080026508e8ec80a60802b7b008df0802a13b12c00ea080300d07c368801a23e0240096058ef8001852d518006408002d707593080720800be1004b24801e0800abd29ffd08066083cac0026,
  0x3dc64042ab6238000120f3f2400200800623031a9c800a059808006608793c0042144a68000e0800737003e5c801004e8dc000c0bf2d4008c27d09400342111c4000cae77940014082a5db00029c8012da1b80004c0300180060080099b0034688030d23738006c08009f5006db080b43b08f80062080023306850480e8080009d0f1dc480080c4fb8b00000480ba7810f00006171704009a98db70006e080020b07fa5c809c036934050a08002230096c88252080326b0041ec800408018fd1ca9dc8036063db0006609ef11900000c800e220568000a0800c07001a3480060802861000828800632463c002c7da1ac00d01db3140122081484f00146080427428bc00cc0801a8901bb74803439e28c00247ddc3c003e08006bb02d538817e08069a300026480c6080156502c3108078033a20004e,
  0x800a85022080801e1feb34004e08000fb0148c8802608015c50041b4823408072b3003bd48022080100f01c9b080240800611405738800e18e954006408018b30541bc8038c171ec000a02970000540c9f48001e04b87c006603741001b2080703300655c8220033f6c015008ee3c00f6080025766a26080080336b0000cad324800282df9d8017c0804e4f000b90801cd6f36800501021e800100290e8005a0803a4b04e6fc800e083988f000068803c4a99b0009608005f3002da48016080365301939880180800359a1a048801e167cc4001a0809275000208806c08006cd248ae0806a084dafb00005480c80807d630002cc803608414bb0000d080162e548c00e0171fbc00b21279800012080002b08000fb200725000808d1840034080096ba9f704802c7684940046082647d00030082420800859c93d9c80a80801d7b0a858480cc0803d9d00a18c81e0,
  0x804fff01350c80e408004690d2054805002914c00ca082d9550001b082a28dc5e4008e08013ff05e470803208cdac00180834a650000d48012084440100003880b20802b9700666c80800806d99000a24814a0800a7f00764080960ce32c00be080051b4d4f7880200800cbb0c8398800c06c940005808002e701f770805c672338001c2ead60001e080746b00d85480ae17f148003606414c002c919a84000c03d15c00422d7eb8014821cdc801746f38d000e40805ea5019608820a088392f00003c82de0804dd70105e88006190dd4002a0802b4b002d68801c080105101770080de0802ccb01eb6481503fcabc001a11ec100010081b1450004b08044c2e2f8004207d0540064080fc97001494803208001018510188012080010f08005cb01217d00ac4870a400680855e770002cc803c33907c00221883d00008047900001208008bd1112bc802e,
  0x8030d1000a148012230070000603c90c0012030720008008507830000a0802224d79404e004d22c0042080696b002ef88024080007f0270f08078024f6000e616e094003c08030c700ee5480064e845001200805f270004d0800a0805dad00027c801e080087100eb8080c8132e30009a0805c2f00096c810408101ed001c2480662701480036080086901207c808e0800fa109b0a080020c1d44000aaffba8000204598c0060347f9c000422d67c006e080e837002e60802208008dd023bd4828e4a52c0031208002ab0170f480506d79ec0004080032b008c7c803e117a2800420baeb400305e7e6c006408005a7071d6c8126080002f08001df47340100de053e8c01da087ff57000030800208028bb000bcc801208005ab01a9f88004083ee0006e029084005211af60001a08005bf094b748072080010d080032b015a2900ba092ce090000148004,
  0x80091d175f34806c10000a305aefc80f0080202d0038ec8036080024b01c2e8812a97863c03560801aad00116884e6149fa400d8084a4c002e080004f08001371d3ee1001208010a3014db4802008d42d90000148016080172309de30806013de50003e01c4bc000403e69400065afb40000cbd421800300896a7f00007880180800e1d0802088014080021d09035080060c7e5c004e0829ec70001a8802808001750d9758803c080221b030780805a0804d27001ee4800e08408130004f0804c339c18002a08044db00c51c805408455f500009c80140b36cc055605c418001e0bbc74004e0d14300014080f2bd000878807c08000fb031350801e26cde401400362740024165aac002e081159d0016b08024080079d0d423880200220e802140801ca5036cc080ce0802e9d0114a48058636cfc001a0800c83005e40803649732c001801dd8c000608010f10846b88052,
  0x80f7430016c88056080023306313480060590e00004091218001e09e79c000c08351e90008ac80c802de9c0016080107903b2f8803e08074b10003a4802e06789000480804ab1000360803001a7c0005c02d5a800de0815b57000f0482da080127300fe288008025d98001608008f500453c802c02157400900c232c0024080042d08007f7004f8500040807cc000602ba880084080611b0133808158080317f02ea3085084f6ec00008025a300084721288001c85c4100018078cc000440803d21013988802808316250000488060257c580006080038f0f138c80442101640024025b9400664800002a0acc6c040080871d00108080060809e3300092480203b731c00340284f4006e08210f10000708010255030005038171000224e9204002408005f311c5ec806217b4e00028080041b247bf0801402bcb80066,
  0x87413100006480841b499c000c1b47ec00460811381000498803601a46c003603d3800092080af5700037c838ab839e8019e036c7400fc901bf400de0ea78800a0080006d487428807a0983540022080abaf0004e0801e063474000608036cd0154f880240801d23026f70802602da9c008208000e508001911c8c0100ce0829873000acc812a08001990107d0800c08052c3006918800e0f6f8c001e08000c101cee0803657a114006a10000350a03e0800c080007f03b9e88054036de004e8081f85900023080a007869001b213be6c00180804b490017e4802408971e3000074808805076c005a280000368ebb0c012080105100612c801a116e4800d08da03800060808c9f00336c8042080003d08001c90f04f9008c080024105e25080820a5c5400060828cc90003c08048020af000120801b7f0148d4809608000ef014fa0803e94fccc001e024d280028,
  0x38fbc0022080013d02ca90809216291c004005a8dc00b6082fd8300050080580d6b30003802f560002405d54804f022d71800a808006df0122b8804803d758003c080061f006d20808cd587f8009608052e500038c80640800a9900672c8026081165900018880960806b2d00988c8016080a88f0012f0801408003c7086e7880760801421004d34801e35e020027e080219501f6e480be3b6118000804f258000a085a9400200800d8b008fd4801c080071300b814800e0800907d29df080ac0800265050dd88072716154001a14d1c000b80800fe906ef70801a080266500368c81c2ac29080090080d6030002388106080060701179c80080800ceb00e4ec800a080043f2ca46880060804d5100c90c80c208003ad047c38802e081085f000144803808002a1080059500f4c5004609e8e000c60800dc9044bd4810401ffc40004080009d080011904c26d020008002d701f79c80040a331df00000c805c,
  0x800fa3004aa0804a64cdd400de0696d0032a6de4c4033008003b948de7480361873f0004608078850027cc8036032f58001e08003ad0d383c8006099ab0007808001cd02b44080384927d00030080676f0163108022044dfc001278232800182d3858003808085cd0004888016080173302d5348006086a61500003080d2080555b009ad4800216b3b800120877d6b000034801e0801ad5006988805408003e51e6c80801c0552a800480815e9f000ee8835408086b3000270838c3a0768002e0808b0700050480780800a970043ec80360d86c0005a080015b08001eb022d05001a129658000c08020a1061e40801236d694007c036654008a22a1f00012080722f0087cc805c0c9d24007008115e700018c806204b050003a06033c001e0801c3303132080325e612400900e468c002808004cf00e37c803ebfe5100018112ea00006,
  0x8002dd080035500a7c9002e0801b41003474803601c0500032080e7dd006e0c809c0f24c400640951240048080001f084ef48008407524007808e142b000074804016a91c00b608006bb008350809c164c48001c100001f1a3580801e080106901a034801e0a9f980098080103f0e9368800a01e924005408841a9000024806e0800869865dc0806406dde8000e080ddcf0003bc808e02f94000721f284c0054095211700000c81b208006b90333d0844218cc3c006208001b7043558804601edd40018080420500276c80260801d71001100802808000e305b8308024c45708002a08002a10210848062154db00052940a34002605a3a000220803a2704497c804e0800035080013d2e1581004a54b89400e40807c810046c480c6040498004e0fb164003408043ed007314805a08000b5135f6082000800199ad8ba08058100003b0a45b0808408018d107aa7880020231640022,
  0xbe19c004609b928000c08001a31979408078026d90008a41d1bc002a03829800960808b130001a480501fad74002a0a6178012008024d70139488046054114001408011a505adac800a08009855139c0804a100002949f95481f008008ad004a4c80b60806cfd0048e08138080032b0800337008b3101ea0fe19c010e3b460000182b491000140c5158002e081449d000264836677fb800018074910001a05fe3c0094080830b0011ac800608049e500046880320802777000f1c803c0802a7302fe3c803c01a2240022084239d00009080380962bcb0000208024080006b04c07880dc08009f50e0fa080680805111000c708036ad0c0c00100803bb7002cdc803208018fd05bf60802208012fd000e0480380bcf9c00480800f290033a480340389f40170080095520383481680392ec048a08058df001e3080141c760800340307e0001803de90002c,
  0x800b7b0b42e88380057c280072080bacb00140c82b2085696500025081ce08718a50001cc802808000b501dc7c800e036548000a0802abb08c754804281669000480805c05000660803c0800af30307f8801208266a5000a8c800c1cc4dc005036fd54008e0803b03002eb0803627cb4c0038084099900032c800a025c80001e0803335013b84804a0800557018050804839422000e80800eef03e070805c020e48009a08019b5002394800e18335806c0080022d4b2008800408034d3019bc0801208006d90ed50480121b9d38005a0231cc0086241c58001008005110034f88020614d68001c042ea0001e0800481009d44802c8793ec0042080582d0012e88016344814002a08022a300904880aa084d6530001b4803c080416b0007cc803c6a747c007608010850330a880320bb2f7f000004801c080039754054c8026044290011808061f10009c0806008002e70fa080800e,
  0x80368f0017f08024080257306a0d880b4082feb500010080a6080052927a6148138082a4eb00063c8102080151f031ec080a41c0ec80028080187100cd68801207490405c4243c24002c02bbd40010080024b07fb3c809c2aad7c0018378d740006083132d000090802608002e7009194803002df140012080179b03f14080663d0f540004080218500bcf4800e0338300006080823f0003dc80581515fc001a82e9a0004c0808ba90001c880562d6e3c021a0801f99038328806008014210089b8816408271310003208288323c30003c0802c09002bb8801e0bb49c00664a2810001608001990178bc81a607e368001e080082100a4d4805415b9d4002e102f78002605a13c00069223c0000402b938003c080c575000540806647ae0400c60801fe7075d38800c060cf00018080006108004930542a10084080205100e71880140800de7004150810c,
  0x804ecd01d13080d808077c50005a0802a1379f40014080bfcf002cd480162ad78800740ec1d000ac0cdba803ccbeed2004ca0801ba700a1cc801c1cd84400681e49f4002e0d3ed8000c08001751538d0800208005d5023d04801e080089b01d5f080125292ac002802e6bc004808018b30010d4802008007570b621c801208001df01cb98804806c24800180801139003e1880520c44dc001822d6f400964dc658000e0800151080067f00eda5001808001c904fec484fc08001a50d53848068085da2d0001ac80ee0689e8005a8b17e400021ce380006408004b1003078806c08011fb004ce081e2080521300536c8048080251300115481c034c914000c03f114006e080055d08005c90033e900040801525000ab080540801b9d165438801a2cd8440016d85ce8008008001b11f2d88802a0800071080031d0b75fd005e0801b4f0086b8804e08002a101a04c802a080b1310096a8802c,
  0x3d4280080082e421000098802208002510217a480060800e7d2fe7b8802c2e49f000be0805b4b00078c863e08004a30045388036081d0ff001714800605ae60003002f480002e08022bd0172a4802408001370139d4804a31b4e800a00810429000d6880180df39800500821bb3000c98804c08008f902f5e0801a0801871000e748142080329f007ed880ba0800e5931d1cc809271f3f0000401cf68002c08032b300d370801601a55c00300804717006c24804e080016708001cd055669014408d6c0000e08b60c000608013f300143880780256b806480801bf701d82880100800679002e988042080043f009774804e080a4c3000198801e076d64006008003a119a40c80020536d80102080e93b0050448016bbfb48005008017bf00ad48806608026ef035e0480780c806c00340370d40050da1aac001c08ccd4f000084809608002ab0336608008080003b0800043b8399100180801b6b09c4608028,
  0x58860000616d6ac0006023ef8002c02f75000180800a8b0d760080420806d7f0149e4800c7e3754040809ed4c006a080bd0d001f8080d4048b4800400801091431bc8809e08005cb002f5c80a89a8cc4013002b86c009008002e7023a9c800c10eec4003c1278fc000208049ab0013a880101e17880014452d700024987ea801003faf98004a080089b06e02c80105e90d4000c08009ad1161b4800c7d9c4c005a0800cfb01bbd080ae4cac7c005608024430007488010c0f0a800620801bbf143d348046a09c08012208000712da45c824408328690002ac82a20e0db8007e08034d302c39c81ce08002092444b0800a0838a430001a4801e06bb2000ea080340f016b5480784000003b38c8c804e11dcc00014080080504abb88042080e0d500022c800a0801ac9005700803808004e17426d080288bfbc0000e080b5ff0013548016,
  0xb8fd001dad9274c00068bfff0016e08007f70df5dc8222080004f08000b51cec1103001100900016080004f080025f08bb3d00c008eb8590000548006080003508002511299490096080202701922480660803445062ca080541a4eb80008145ad8000a08004430b96dc803c026b2c000c0801a11081d8c8044386aac002460265c00520800b930024908012080222500fb94800e038cf0005808001d31294e080c00800107038fa0808a1add44000c080d565000174804408381d10002bc800a03b80800200800bc30202b880d002bcc8008c01a4a002e802d250001c545b38006c01a040002c030b080064080024b0085e0804402c42800fa0800fad002b4480120800133072d8081b00aae2001c40b4cda5000008801208107a5000704800a03e9a0007a0433cc0010085d040014a4f36c000c080245f003614804c0fc924002a08005995eaa6080c0,
  0xbd470010208040b100098c80040e6a6c009c08c659b00008482640ddd24000e080007108002331268d9407e09704e300001480c60a12a0004c31d4780074081681d00032080544c7ff800640800115080011b019cb100604d02b0002008003470a1a1080d21d24cc00600800595111664804808000b508005e701f57d003a080010fc2bb788128080028303fba880100808413000438802a0576e4003004455c006210000fb0369a080780817d710001108132080dff100378480f6080404300136080f001acc001d42eb3b80016080010d02ea7c8054080586d004fbc806c08003b300df2c8012080009d3a54f880481987f800020819cff000d4c8042080161b2c4e3080700801c99000bd080c008006790146108032030194015a0800223711d0880aa08008e1002c9c81427688a00060080170f002220803e0807ca30066bc808a02fd7000100802353005670801808006fb003240801e08001bb027cfc802409ea3c0086,
  0x34ed4002408001fd09db94800c08da7c50000648018080004f2e9fc4804c0d11b4000805677c002a080003b08b1c8800a0800e712e188c802c1d9924004608310e10000c0800e0c423c9000004806a32793000a80800fb5084f008024080546d00049880a40801079009050811a08f2509000034821a0805f2700b20880aa08019cf003c04805808c804700003c809608261cd0008e880200828e77000ae8817a08066d100125c80b20800125041340823616318c00120800d3d009a3081320800cf1031ec4804c0808c1d000264800e0e78a8003c028ee0006408006f70022f880360791dc00120810445000348800c45477000080800833001d60819e022fac00280801d870051fc80e601e6f801660808077008874801e08002330525c080c8080029313d7508028082821300042080a805bef000ea08000f1067b3c8024084e32f0000b480b401f82400080c2f8c000c0800815008f848018208fe40132,
  0x4a3a94007035e494033c414b6401104023bc042a0f87d8006608000b508000e302be6d0018080ace700017480260801e6d0509e0808a8a2c6c0018080029507a39c801e08016ed01a560802e0800a63042fcc800e037508001c080009508001910b637100d41c95c8004008187af000a98805c7d00500034080166f0284b8807a3884b400a6294618009e0800b2900388c81720801979000eb88188080100f4b87c8800408002831de0b0800eb09ffc00420804dfb007870804e0801c3d01051482d60b68d8008e080438b03c654807a080092b07196880062d280c00b8080671300060c804ec3d0200002080292100a96c803a51b238001808077ef000318803008001a302ec388030137298001809322f9000018800809969800ba0806efb00cb44801008003a108007570049bd005004c294003c0269fc02620800b8d00cac882b26abdbc02d6151ff80008615a880072,
  0x801ce10012a083f417df18000813194800100952f800380800133034198804608004b10546b4802629b88000461a58cc000201a1d0005408009ad4ecb988046082eccd00063c8072080efb3000558804a1931d4004ed8560800301edd48003c0800617004630804c08015c5116028803c33174000060800565033edc800207df90000c080a1e300b4688012c813dc006c55940c001208000e3080060d011fd9003413c950002c0800b1b016df8809a080028d006b4c80a40c717402b00801003029964819e08042e30004e08450083bf7500030080060ed78c00320800f9500133080100807fb500dc508012080035b4b0684804a0e02d800e2907e9c001e3f7b780024130d70001a759824003008b251d00002c801858e7cc003a08000c7012a988020c7b0f8000601f9e4002408a94a100005c808807a88c002c18724c0024,
  0xb88ae4000c0800fb3001994804c08000ad159e04802c08028810006648396080e5370039f88034080013d015870801e08260f5000414802008193310002d48024080340100134c80a20d3778029a1b29cc01741f057c005404840c000643f468002a09de64006001ea6c00160803b590151088050c798b8001c44c5e0001e080007f08001cd0251dd001e0471780018080025f0a483880064aecec002416d394004208005fb3759608018080749b0021f081aa08004813efb5c80f008004cfaaed1c836608000830cc3308080080341300065080521a232c00a20805b970132a88030080058149c75882d2056bb400246d378400286e64cc001a0207f80004080cec9002c70800209130c00180221fc00600800d010031c4800407305c000e02d2380072218bf4002a038260001202caa40138036224002208b1f3b00001881f4,
  0x188328007808001cd013f388020080049d09c03882d03136a8006677e7ec00760800de5460da080300800fbb55d700803608385d900015c80ba08000590800065037e6100300519c000de08021c100173480187b021c008a080bf710057c08024200988000227aaec005476d654001c1dbcd400261287e800e8186df800a894ff98004e04f764000c08008a51fd40c80321f5770003a08009ef00306c801a6988e800b45b1600001008074fb008160800c168b28002408023dd0bc880800208196f7000bcc802808a1f4b0000b4802a2415d80084154d10017007ced002461d6c8c000a080071300f270804e0806371001d7c8032783fb003f40800dff0016688024a442a00012af7c9400020820cc50000c8801c734dc0002008001fd010b8080160df25400300804b1f035f34805a1c8cc0001408032f302bc288096,
  0x80719500091c801010000612d339c80d20800955001d70823c088e9750000c8819e0801bd1000d6481ea082d4af00046880240800301d3680080a8026b5000600f615000120802593002d9c801e08a8eb900009080020800dd500344c800a085b8170000a8800e5d61c4001062eb2400120801e2b000eb880bc08001cf01b260802203188400321fbfb80010080000d0800059c1dce900c0618f48010e0802a73000ad4802028f99400220800359006408807805b93800420800095087e7c80bc0800e1d0729bc800a080ff49001a28800815c9f8001295650c0072080263f0660a080a20802ec3089d7c84e6080020b007330819202ff44000c05839c0024071fbc000c08023830012ac803a0802dd302988080660812fe5003a5c801e08006b90c66d880a808121b1002b08806608003290122dc8032080055d012d18800a08009771561d4801806ec7c0168576f3c002c088fc4004608008e93f5400800c,
  0x814f8f00068c800c08093ef0064b4801e04f358002a080445100196c802408045af01c364801e0800db72da4908016080058f092acc803c08011d103f78c813808000c5080017f14cacd003208001e7063ce8801e08298250006ac8156080222101ae9082880202c000840804ce1023f688010080b0e10006188018d6dce8000608022f705ffdc800802dee400480801ab102ebbc80960812a87000410805201f49400420801ec7008f888090065808001e2218bc0030080ca3900029480324920c8041412cda000a80810a0f000490801c080563301f248803c0802cff02dd20802a0800eb100c27c807e080312d057c908024080009d0800139352c39002608b7e2700001c80582fe02c00a808005b3007b3c80600800c0b029664801e11eec0005003242000a6080177b09f90c802c08018e505bd3c800a0800577002ef8801205cf640056176c4801b00800cb5035a9880b4080038f12b0b080520901a4003e01f930004e,
  0x80068515160c801c126fb401c47ee62c019c0800c9d02748c804808006a300b4cc801808647ab00009c8056070cc00240cadb40023a11768c007008032e900465c802a0a3308012608008412050d4804a0800dc9027e1880300803c43005d9880280800c5b232968805a1e0a1400183b526c0014080fda900100c802e0800eef2b4ee0802097456000c00800ad900526080100c60c0000201ffb4001608000250c4f5080720800b7b0018e480ba080127102f1188014040bb0000437d62800188cfc880012c1eabc00320804897000910801c3b5c9806d20801069002d8480ba080016f0b928080660a8b7c007e08003711894c882585a09a80006512ae4001a080064d047f18801c08008ad024e10804a02165c00120ba7e80034a57950001408a26a3000098801219cbd4000c11c8f400060811f89002b0080badc03b40018,
  0x93ffe5000024812e02674001ae0fd35c0236080112d0196b880c008065fb009298803c08001df00f6808088064350005022fb70000c080c6eb0006b880580804dd7000f18802002519801d408011d7001760801602969400867436f8001008001511657388012080b01b00033c80500a72540022081523b0009c0805a0a57fb900000c802a09a71b10000188054087230100003080486790800084081830b00193880b05031e80052080004908000bf0438b5002002a85c05d40e7e34002608406fd000040803028c8a0003008002b3089d80800608044db0003c480040812f9b003abc80d408dd6c5000014801208003590287e08052080013701eb7c821e078340001e08004b100cf14800a08015cd027bd0803008029a70197d0800e08146e90003dc80940800d55293db4806002ef4400480695dc0086080003508d43080600846ab7000410800a080069d0056f48134dd399c00040791ac0044,
  0x85fe910000508016080142f22bd148012080044f035520800208029650d4014801c0e1a14000c080040f004bcc8056080024b02a02080160806887000384801e080006b08b5d880f008020650009d88162080164f02676c802c06b35c002a0d3658001ccd065000781cefc00018bb0d10002008313b50000708046c9cc5400364c1928008c10de400682080006d0683ac8120039f24004256b4e80002cd6f04002203c3f00006893e74000e6e2e38003615d28c003608212b30001d080661b418c001878cdcc007230ce90001234a864002a08168110000b880780524f8004c94acd00018080019122032080024ebf14008808187ed0003fc8066080012508001af036fc1001e080019900bd0c80920201e0006a04d3940014080334702ebd4800a0261900012080080fb7912c80c0040df401ee080a7b90017f0809a,
  0x36ec40006cf499800600d85b800ae0c477c0012034998004e8c8ee400146634c400221a5710004a08032630073fc81301f03bc054e26aac0001c0802a2501e3d8800c080006d420270c00e08002930153d4801c40f9a400021540a80010038928009804bf88002e0ea354002a080089b06c8b880303c0498000208000ad38163480340800c5b71283c80241ff104002a0c34b0005008002e3d40f30801e5e39cc002a0808bfd0004008060080031d01ebc0805407d158027c253a20005421e0d8000a08021850f39fc8066080328d004d2880ae0227c40048c73a1c00304c0f5c0092080824500e79883d2084bef3000124824c0801ce1015694800408013af06e1b480184ce9fc0048203fdc000c0815a91000d4480383a754c002223521800120800c9521e63480980801c13003db4808a,
  0x12ba2000dc080052f450798802609047c0142459b5800f608031f70550148012080c989001578805a12897c0014080c277001ab4800a19cae8002c08000d308001b10ad08100120285640070094a2b300000c80ce08185e90025a08046076adc0566cfc26800ccaf01f0000a0800a930134c4800608000e9015f908008080119b1c2bc080720627ec002e08001a3023e808032080189b000b0c807c080d3a50004a4802a064590006808012410a6c008034080009702f5f8803e0680e4002e08002e3063b40810a0412c401b6084952b0001c0800a0804d33006894804e2e5450004808001a59da40080b0080072712122080043ff348002408088f300063080020801a5107b6c480b21d980800200b34e8007601a1240018080061167748482ae08004452796d082ee1b02fc00340803631004614806e08002a107477080160f8ff4003208072fd004780802a23578c0004,
  0x63f00008608000ad33812c803a0804e3d002580802c01ec6801300ef568012e6183ac036403fb3400ce080489b000ab880180805fcf00035880ac044e80001269314400720801c3d003108801a0823b2d0000ac803408002d72f2ca4800c412c5c006e1afeb8006c08023330009b0800c080c46f0001a881680800f4d004a9881d40800059da04808016080fe4b0021cc801427056c001604c20000301bd9e0004e1f89840012080404500ab608006080006108000fb43fefd00723b92b000560df7cc00b20262e0007a0804e170039648082080dd8014a081393f0000cc8134033c94001e02fff0000a080099b17b11c8020285d1c005e1eaf2000aa0803d9d00833c808e0800f950110d081040b8178003603d96c03e4219f44000408a9c5100002480240800b6f002f1c804a080db6b0031f0807c0800f5b11539881b008097250036d8802c,
  0x80229f01731c803c0e394c000c080cc5900864c803c08007730067d480180800c9d015abc802c0b6584003480730c002608004a904d8a8806425c590008c0801d410768e88064041b5000900800593244ad08030102750002c0875a57000058801c09cc6000a80800035071610803262d07c00183d841c000a0800871767bc880924b29a4000a08024a1002df0800e6eda54000a08000c10168c0805611489c00be08003710133f880ae04371c01b20801f01025e8880b40bc770026208225fd00008481580ac96c00520393a8003c8983e0001486c3c8000a081f9a30000cc8032080079f007340804c080043f0f322880201043f8003c0981e8f00001082a608014b10127b480460801393083bf88020241208001c0bf5e00012080dcd300027c8014046cdc007008023c5004a4c802a0801609000a20806608021c700252c804e080023b011988809c,
  0x81028f00019880686b54a80012a661d4000a01ca700026a366e4004803307c000a390e40000e059fcc00460242b8001202451c0012080247f06ad1080184e5460003c08023590013f8801a0403e400405c028c00860872dbd000088800c75373000c605fecc02aa0800503003b108186080ba0700549c849e0800ed538848880487e2b68001a076714000a080004f02f2b08048049bc00002174484001e03b90000903ef1a00046082653300072c80c804e2ec001008007ebb6e34480120800ad9c9be8080080800d2b698570803c080e755002ff8804608003d15c60ac8002031708000a02f3f4008c34c06400465a3f90018808005950967a0803a03810c004407b58400580800e7d00cdec807a080062f1ced0081380a1f611000010853808000e508004250176a1016a0860ec004607c7400012,
  0x20c8000cc080374f014648804811a3280046080648500ec7c800c1f380c00c0a34a0c001208046cf00453081d6020d7c024608021350042f88024c338900004099528001e080276b0049a480360803929010da0800269f5b400820f80e8004408002c5640670827c0801997059e18804008016db001848801e295944009807de24003c01ccdc00280812d9d002ae48012080ff1d000d80805a6cee14003e23113000641335a800ea0804219005d3c80c6caaf88008c086f2030000d080300801acf001f9080040802e3f02a1f8801a08001a30641a4803c0800259016d3c80d00845b5d0000fc803e52c7e000dc08006170045d881340c334003220804e3500614480a80824a730000cc80320802fe7021748800a03669c002c2d145403cc080028108002a500cbed00c41667dc003e08000bf08000c7017e41003a08005cf0295a480300692640054081cd410013a48006,
  0x807cf700045c803c1090a4001808008a5001b0c80620c8668001211794400180807bfd000584802a0a619001360717e40018080006b080006d1a4ccd000208015171d8c10800a080061127d29c802ca49554000a080c03b0001b0801e080738100b6dc803819eb8c001e13e598001207a59c002808261e300009c8066436728020c0801fbb014fb0803c0800a13058ac8802407ffd0005ebdff840102100003b2c595081e2037e4401c007d5bc01b80800e7d0016f480340800283012b34807e080016701f6f88014080bb6100a2d08036082d6f1000094802208009ef183de0801808004451994d0800c5d8aa800680a6232d00000880640801085091740801a08002c508005db009555004e0801a6900b4d0819ca5c048001e83e554002c080426101de3c80700668dc028407308402d0a1cf2c00102ffea4000c0802dd301095c80240917cbb00002480140826ccf00081480ba,
  0x1d1b4000e0d1cd80094088c34b00006080322581640016023c70000e080061f00578c83ccbc305400460802b99000ff0803e080092500493c802a0800d2d02810080220806ee90019bc800c0800ed5365394801e04b0780036080065b0d485c80060801855093f3080a40423f8003a2fae1c005c089ba130000bc806a08a9a8006c0f513000d42929a800c6a6ef2c0070083187f0003848012d35078024e0817f210008e480b80800c0b191124801413ed6c01fc0801b4100f38481f401f5a40004065de40050159a04002205d348004808020b9002aa8802008000c5174c5880dc081930f000150804808006c5a51980802c080396b00104880520289ec001208000df02136080060801091001a4c801436605c00060800c5f009560805413494800304c68f8008a02f9cc041a0813d2f001c708214080018502890882c60833c59000074804c,
  0x404bc00d801d98c0016222a680068035ee8001c08750230001208024080037307ad18803841816801c0431e68021e08013df000cdc80302c473400be0807597012150802a0802af1026e5c8236099a7001360802345020814813a820930003c0927c80022080098f13ac3480363eab580098080a3e5003fc8804608050ed0022a48006080035f02ea4080140802a5f02780880125451ec002a0438a00030082071d0002c08028080107311e470808401c9f803360802c3500177c820408003291bd41c831a080006b08002b31d7141000a18fa8c003008805970000b480180a6cbc001e1b19e0006e0801aad02f984802202c040007a2959dc00120801b590027e8801801b54800120805e07008e9480180dd06c000a080003b0800223445f51000e8b9c040004080023345bf9480ec08006df1829fc80665430f802a00790e80268082ac250007c8802a,
  0x802cff000c10814e8df63c00d808000655501648144080085f4a5a1c822e082e8770001e08018083ed3b000090805003aeb0008a051a0c00340802ba3008c34801876aff40014080b20100657480a00800eb1014ebc83ec08006d901f81c80488d66440042080a723004510805a02ec0c0028986d540032126e48003a08000d32b1d84800e080b58d009208805894a2c8000804dc18017e0802d61069ec4804821813c009c0803b45000c84812208001d3134e70804608000e902109c81f408004c71a701c80160ce8b00008080d973000b2080100800d4f722580801409b7c8000608051f7002a9480361b9be0004608014a10048cc80420ace90003e18e38c0172080127905f5b0802605eb64002802c4fc00aa08002331e0280854408019fd0028388002cd41dc0070080be070002dc803016470c0002080044f015850800a0801a2300a23c804e0a3200003e,
  0x80202705fa7880260aa0d4002431b6bc0072080077300e9f0840c08396eb000108806037d59800140800edb002210803a080159116d5ec80684bd504001208038d50239d88064123540002c01d5e800b41a26000058080483100baf08020cea41000101d78100012081e1ab001aac80d2080005908004a9065179001a099f04009002dbb4000c384c9401f808015bb0e3944851a0f47b8000808013af003ad8812c1a55b00052080036d05df0c801410331c005e1489c8003c0800ceb0027f0800603a41c000c08029ab0006e48030087f9b500003c801219f188000e0800043358184804880e21c000664ca3002a00801f3900083080280802b3f0167408062080100f00bbe4807201d6a8001004ed680030082505b0001988002080006b0a24048004080059920214c80140800853003f14800a080329f006750805007c810001808013190043008078,
  0x869ac10000848024080033d4067f480420846bdf0000f080080800013168da0804c41860801580870f31000158806008702b300014880e4092a32d00001081b60809221001ff48058176e74001806cc240020080079f09b9b4800408006ad64edec8042080e621001ed88006b5c3a4000e086212b0001f0804c04c248002c559520001c0801529000b2880745a824000f4a2784802e208003b304a9ac83e608049e7000a88800610ea040064087c873000024815064620c005008000e9045254807c080240500ad1c80da066db800465daca4001208013bb0028c880082cdfc8000628522c000a0800481032e088030080050300d4e8800c2fac30003c0802bf304de3880142c2990003c080185500201880460805a7f003414800608009a37c560081224719f4001608004e13035d080140a40f800ba08046b1001fb4802804170c0330308dfc016402024c000a,
  0x4af280004208a444005c0cb9a03000004808408004810215cc80720803d79019a98805a086d2f500009480d2080051703c70081d2bbbc9c0012034758006e080975d00de7c801c0805ebb000a14802a0806f65002f108060080000d08006fd119eb100500818f25000a7080e80800ce50f546081400fb360039a080547101989c8050467ffc004208241390009288024080037301af80801c080e61b001908803810bf28000424c150008a08002770087b4803e0800f6700d940802808002e73d29f0802a08002cf017a6c801a081792d000e38803c1240300048080e9e700106084202fcd200010080545300930080365deeec004808016f90587dc804440e40c000c32d2140082080008b0800241024ea10030080009702b800801a08085ff0058f4804e0a1b735000010801c0801051014208800c490fe002427f3c6c025c14f9ac001e0802077017268806022369800320853d250001f4810e08008412858488076,
  0x39400001c0800de5002328802cafbcb000220800cb9099a14801a029f38000669175c005808000df01c80c80060800ad9095f70807808000710d554080da2e441c001e0802add0cb5d08010a4ded003a4061fa8029e0800c3102844c80720890fc70000d8803206e644004e0811a4f001ca88030080221b004628800ab39c64006602ad68003ea38d7c0046080247900138080444ce6e800ee080235300099c8012080044f03f0a8800c1f9320004e028914002006c304003008001370b1f34807e088198004e08003291a06a481360801b23001da080a81a7ed002c050833003100801e7101af1080480800d690ccba0808408002bd012528802408019b5000ed0801a53d304002808642bb000054802c77f39c005208009fd126e70816808001a50958808012860124000205dcc80070080035f07e858804408003e5020f30808a0800a75001b34802e,
  0x2ec0bc0006080275f0040c8803008000fb00fd6880320511c40058039bac004408009eb0021ec8066084733f000050816c080398b000a9881220801693003874856808005a703570c80a40830a270003ec800c0842ecb00004c801e0802fab0190d880a608006798c77ec80081f7c6c001e066e50009ab3bd4c0048037ca4002609267d500002080600801d530018e0808e87f99c00120b74e000421e1b0c007e0803d2d001fe0801408051d30330b88018b20f580004080003b08002330f6001007820bb900066080005308000b37fa095002a080f95f003690808c4d2928000c08011c501cc4085a408020110013c88038042c0800468550540026080b6590002f0807e084bce5000034804c4c973401fa080a937003cc881cc080023b2f69d08068080673f0007408030081cc250004a0801208008dd005014801cbb2b7c00200801021143854800408005c9282294803603ebb00048080006d0819c08020,
  0x803a1300c8a08018245550003201e034000a0811e3d0013f88012024a440032080bc3b000d9080c66e58340270080438d0004cc82ca5b0cf0006408007b517ffb880860c304400600801a17001ad4801608001cd03edf08012080246700e3c4803c080169702492480240800e2f470e4480187200cc003c2cf3040098081c9330000dc8004080082700534c801a073bb8000c080434f00052080ac080289f03f5588024031ec0006c0807d77009318800e045df400c408014b1020b74801a18c0b0000601a91400b801e87c0102080006504a6d0864805640000f0080044300582080021309f40006dd0fb00024280ef800f44593600020b3c860000c08013ff1b7f28800601a704004008008e10b804480022951d8002408061c90019f080120800b5100812c8006080191b08d380804e08001b1013064803008156910001048096084f29b0001b8803a,
  0x631f0000a080021d0cb73c80080d51b400100800e750037d4808a092a357000018802a51756c02ac2be5340018080035f0800871004f45004408033a100530c800413b63c008009e2fc01000800067027b0482ee080006d024ff08168019f80017408007c3232c3880080bc2580024085077d0000408024068a88005a080058120e504800a1f68f00008266c20002a55c5bc00220c1c9800383d76380036097081f00001c803c0c1ccc00460800859041c28804208017f3001f2c81f802d81c00bc080413303cf2c801c08001153047c48008080074b067144801e1e72c80034080007f02751080b6080607300b584802462c06c026e08005db0099c082880802a97026970803803044000406f74400054080037701e978803229f6a400300809ef500035c80ac10260c00260802a9d002e908030080017508004c10104b100d60801a6900195c82901bf2bc0052,
  0x81b2710006c8806c0801d7502c15081800803dbb01ad50805e055704002422a94c0044065d7c00060803139089ea88006080d14100043480120807b01005ea8800a08009078d9714806078888c006e0871653000058804c127800004208001cd009bdc805404595400ba08007bbce05e081028b317c0006080da51001170801808035d50038a0806601a69401580806c05000d6c80dc0804c7300035480e408008e90027cc800806271401ec0852a6f0002fc83f0080016f012f5c805208000d3019518807a08006b92ab68c806c0e6d94000607d1a0004002d7e00002080b82d00177480460802f750255f080120802773027a1480127d4588002a080582b000f84804e0be84800480802e6f0961c880c60800dab53181c805a08007133b7d38804e051f0c00480f4074003e0957a0003c080384102dd288010080007f03b568807e54f0cc00065854800062568b440066,
  0x81b0b300036c8048075abc000c0ea0fc0050080ca69006704809c0800c0727f4dc804c0ea054005a0205e0009202128c00180800a8502404c8012081a19b000448806a08005d5104d24808c080baaf0001e4817408013f30ee28c82ac08dbc9d00002c80e2080025121a908836e06bb24000a0802327023bc880240804be500048080c21f3f04000661fdb000120804bbb0009f4801208003470068d88028082819b00007880667894bc000808210eb00008c805808564250001ec800e037f700016558bdc004e01bc7800c03f0e8800901d7d68000e05273c003c08004d5010ec4803a082ca050003c080300fd620001e13920c007a08003372edfb0800a0800c0b0013ec80aed21ec000780800e5d3029d0810808000b30800295027e4101b20828bd7000b8c819808003a9dbcf7c8300d196540096080cdf1003380802208000c5181e6c803004248c003608007c900ef708044,
  0x92670005008005ab006eb080881b8be0007a080156b15be3c808208000f113eee8801e08004551489d48080080014b8dedd48022111528001208003ada6dc64805c080b70d000ebc80280845b630002dc80380947b4000c01af0c00fa4be040000802977000bed1b2e401ca0800301004b2080d2080028108bda4816e63b7e000d80802c590045b080c007b8300046080032b02205c80062be3d80006080610900036c80ae08001cf01cd7080720800cb3002acc801a1792780010091a925000048803c0345c000503390e00364080384700a908802408000c1080040f03177100380803d1f00196080300cbe4002680800fa1016f50804208007d30029648012081635b000648802609fa8c7000014803a2230c8002408001a5080041b0234c100060801381003da48032080a30900c530814208019b5091e84822808002a1370b6c8006080082955a37080320800c1105c29c8076029520004a05ff840010,
  0x5431c00160804fb700037880069880d4002423bfd400240800fa3002364825808016c306453c83b402706c01e208031ff00401080220819d21000b4c801a738cc80012080b609002eb4807208002b3023710801622b27c00080806079000b848034080141b261f6c809c080062f016bfc8020c89a7c006c195e74010608009eb006ab0802a0887c4000e08002870122e080520801741041e74800821c824001802a5cc000c0800b518e1984803c20fefc00461d74e0007806fff00018080323502640080fc0800971019938806e080a5970022c480220800c5f091248804a080043f00d1e481fe0812e2f0009f880ba081650500082c80b85ca834001a0801ac90055408012080046325dcec83220800b570152588044080078b0034708066087d77d00002c80060800b3f17103880040804db10014d08036080006b94a4fc802a708ff0003009ef1000321dec84002a08008e10026488004,
  0x9718800920805d6d00b66c80041027a40062688c58004804d158002293b6dc003c08095b9001ddc80020800e09006838803a0802afb04ec24800243d7d000123f3ea400040802c0901de1480b60800251080034703c8d900b80cfc48001a0800ffd00c76486c098cb0c021001e4c4001e528ed80030080a4ed0056a88024080008b080022304bc110072080020b0800425006d350052038bf8001e081d4010003fc804e0800527008730800c080170f00e9e8802a08273b900027c803008016db045aec80620874d1d000020800612568c003a080025f611e20801201d844000802a6bc002e081ce7f0018f0805608001c90145b4803464be7c00a8080032ba1868c801e06ff90001808004d501c5008024080138701d2688026072824000a08059db01b9d8807e08000430800259047a3d009603beb0000e081315d0000bc80220800e710588f08006080474b017b2c80420800e9b0cbc4081320817a370003848014,
  0x81116d0005d8807c0800773004da08002080bee700600480300801d5d10400c8028164dcc000eaab510000a0800119080037304263d007404910c002e08036d101b5b880303101b80024da6c7000500804d2f000350802e080503f005b8c8312080031d01c110806e081c4fb000a64801c08005ad00b8bc8092357f98001c08d78000c81c8a3000f008003b3018590815c080141b00255880a291289c012c08046c700160c8010080d891000b348090080b0b1000abc803c02bcec003c080295d01140c810e03dc50004213965c00060b82600018080017f0333308002083b1c007008012d1063ef4801a08790eb0001a8804808005bf0088b88048122a58033c080700f001900802a08001eb02f014803a08000894cdbc8803c42d740005006a360000a08005037fe504802c072e3c003a082414b0000c08020080016f473000802e67c35c002a08235f7001110803008016e1020df08054,
  0x7c9d5800380800509048ea880180801a211dae1880960314240066080ce7d00139080280801c4f00c7808026080039716629480a2db52700024080116f000cf880360801345153b44800a55a2380024276d20012604dfdc001813f98c009208000e901d0c0818a080063d0291b4855e0202500012735f3c003e08028d90d649080240802203000bf8807291557400d20894319000100801e086a5c002a0803929000cb0803601e2ec000c389f3c0064080178d00a6a48078080008b02529c80320504100004080158f0a63688024080d2a700258080660a48d400500804025009874802a5077c0002808003f10369f0802608214ed0000a480ac08f6d25000024818c02f10c023008001cf045f74813e08024b500080880660803347000dac80041b968400180541a40068086980b00005c804e080002b0ebe88c3b801b318003006ff1800b40b6670002c,
  0x2ecc000040801d8700cd6880300800f670072a8801208005cb22a4fc803008b506100002480420802905050a90804a3b7b0c016c027aa400ec8f9d3400280676d4008408000b3039fe48078080046901fcd4800808256e10001c480ca218220001408236ad000488805e08047ed000c24804208094e10012488014059290007808002e700b0e0810c5a1de802301cec6800241429600024405f88000c98d9800052080556700f174800608001f7080035f029c71001e025224000819cc1c0060084825d00023c800408036110016a48132a70bc800bc08036f70007a0813c0626b800d887c768045e044c2400700800abd1989b4800e0286000018217fd0000c08003f5004258801e08013ed005584801008017330177b4806c0805b2b006bc48006080004fab580880ea02d5c4003c080043f01d94c807a08001070993b880220808207002d6c8036c580980090,
  0x8018430086c8805e080a4d500020480a208002870bfe08811c1cde40003602aa4c00060a6b76b000008800a08000c108002ef014485007a085799b000140817e52a9c40080080154900baa4808e081639900040880ec08308690000b0809a08001df05214c80500801a5104d26c800c0800db7001f4c8090054fa4000ad0c1d000c008003fd11283081100802300058080061f0131a0817a0801085056f4c841c3d26ec000ad3ffe000261fbfac003415faa40014047194000c180e6c004c08001c900d1948036038268002a05e46400124bb1f0007a08012790f3ca4805e0800167269280814a73256400142cdab4002e02f748009e081a6b90011cc802a09bdf63000008810c9c444000ec08075770001e88034080032b110580801408002930800577005e89003003a1f8006a026724008c01a26c01502251b4019e06e8d0027616d90c0042,
  0x80079f01fda0801a469204002a080a4e1000818800a0800e5900129c800808008692a7bdc801c0800c731142f48014a5c8a4000a0800329017100803808004bd22043080220874a73000024803808196d3000094805a0800bb91569e880c608042dd00d574806a08000b30800185109a89006e02a344002e831c3002b2080e3c500033c834208000ad0c07c881380801999001e78814a080e471003354802004ba7c019009ed3c003c0801d2300453c80623ac0280018080015d08001f30e3909001c057ea000022c123c0082080d021000948800808186250008688024080a3010002c08036080a2a90004cc8024080a76b0029b480a208022a3006b08801e08001df2a9cd4800c5a110c00060a073d9000008801e1dee5c00f608099d7008ec080400303c0001e8cc24400a4087e22d00005c807e609bc0010008001d3014f4082900805671030f2081b004ef4000102ec4a000060800d8b0032f480060814aad002e688008,
  0x6a3ff000480704000132272cfc0142124608005a30399c00b408001c1cc6864803825eea4002e02d390017c0800151080048b01145901da0805f95003844814e0796380020080058fa295a88042301394000a31f0b0003609866cd00000c80120800f174b5880805a28a0f400260800089080022304d081005408053f500249880580800209a424e8803e080394d00cebc803c0802065002d4c80dc0a7d9f300000c8054080004708003f50aa7250066059da8003608003b36f072c800e0809a7f0018808046080202d0025148006080a7ed00586880540800259080031300ef41007e08ae1a90000cc813e08000670238688288053ef8002008002b307ed788046279b1c0014083f0eb000044806409659c500000c8050080406100fe8480fa0805f9900265884a6319fb4002a08005cf0050d8801c080df0100021080441fad3800588f5a28001a080e02d005be48004081d00f00033c805c08002d700f62c801c0353940006,
  0x801cf900235880441a6620003a095d5a900000c803640f440001208001b70faadc803e6828a0003a080122311a15c805a080026508d97880a208003010ab18c8042080d5f50005d0806608027a7000834800c08007b509246c8008035084001c0512f4003e080045d0575f88028043878008404b21000788d3540001e08000e5062fc4801203c5a0002a096d03900000c812208c523100005881ec08009a9002d10806042a63004ea092e17300000c804208002dd029d18804403b9900010035a30008408001b108002330220390032166bc40052b20ce0000c08001c901d838803c341e500036082738900020481820808d410027e0802846d1f0002c08000e501b3b8809c08040b7000c40801001d2e000080800c25001c30801e083187d0003c4805a09488df00002080400a32600044080079f006ab88040080cedd00082880ea080010f1bca1480660e5038028e9eed340026,
  0x35cab400cc38864400140814435000e6c801e0800e5d0155088012038dd4006408030230007d4804e21741000a80802a9d065100822808115390002d08324083e0d10001c88062080da7700034c806a080052907965080d20801b7f00723c8306082ccc90004e0800208002dd04f8f4800608240ad000370801e08045af00358480123667f00004226248004408001330470e080cc08044fb00e82880ae08007d30049248006405d60004601e9cc00086054a400120808eab000e60800c52824800420800d2d14cc14808405008c007c0800a99001c8c800e08161e7000a48808208005e70114e4802a0cf5d000b429335800960800d69007044804a01f5f8013009cb0a900001880860800a8506fd3c804e0803635000460800c0c65a8039008006bb0325a882104fd84800162a87cc0026b10590000cd4dfb800a80bceb800280800c6d00faf88014080e07b0058308064,
  0x3fb70003c0204a80050080704f000c988004080080500de9080380801a6900242080d8035990058008001b1031530818601ba74019816d064003e13bd180052025494001e1d6cb800f001e798001a0800139023a8c8048082bb4d00040c803c0800b110018ac806c080153702515c802a08402290000708012685de4000c1f8224004808029e3001cdc8040038484006e4022a8000408000bf0466208050080377f0014c08024080b5df0045f8816c09c8a00080047720026e0338ac001a08009070058f08048080040915568080120250f40054081752700023c8016422c580018080024b00eb68801a080038f1ea394803a0800a7b001fb0803e2966ec039c080e621003cc48090a8d124001e7974a000060805f630085cc802e0e7738001e18cf24001e08001f70171c08050d64da000229ab54c0068091cc4001c,
  0x83d28500006c842608017a50189c080441a10c8028c08003470772e0807a0935d4000c080e07100628c806c08021c1000964801208197270001188064085c500048080424300dec0802a0ed9e400721645f800240829341000540804a08027c500149c800c07ecac005e0800c07003dc880080c59d8006c055690007c081ae8d0001f880360aeedc003606cea000080803bf50211108030080016f08002c5015dd1002a080786d000884800a12d8d80054078c60003008012b5000cc08066081a7d100026483b6477f080486abb02c007e0821db7000200805e675b1c000c11e1c4009c08008bf16650c808423bf7400380815e2100079c801e080020908002bd00e8c10010433f200012097804b00000c802408018f501023c800e08011ef0032f8803a080012524c714806c080164f00131480140803455000c64802a0800071024310801e0806a4b0045c4804e08001cd203018800408003b95839b08060,
  0xaea52c00160802ac50553208018081ac470003f08012465894004408002093a3c3480360822ab70002d8800a0828bc5000d44801408004bd08005c90040550010080161b010c5c801ed0368000267bea740016080009508000b5019759001e023e74000c08241c0038081a1310005e48022080005306d500802ad091c4001a087cce100011883f631e424002e080050b01a130801808000e56ca80080260250dc002e6540a80066080065300d50c801e08366c70000f08032080050907de4c8058096018f00000c80240800281104db4808a02b1a0003c0803373019bd88012082cd230008ac803205c120002208024170d926c80180d461c00320801d750024f880060802a890014fc81620800c2f0023d880100809815007ae880244d66100066ac55f40078080490d02c16c80780800bcb001f14800208260050010a0800409cbfb3000018807e0a0edcb00000c8006080169f001b30805a8c391c007a08591b30000f8802e,
  0x42bdc00180842f7d000174802a0800bcf0157688078081d387000588804a0b4de400ba080a6e700062081b4080045500c288811a080d1d70001d4800c0800071084234802c56a4cc003408001af080039700e75500202c2ed40094080014b00b1e4806233ecc0003c0552e80016080051b0e75f4802c0801981132db4802407ed9c0124163b6c0014080003508002a5091e95001c08018d1010fa48336080008b08003ad04a68902060aefc4005404bd9c000a12012000420d5264003e08009052f05a08028036690002429bae8000e08939c0034080300101005c80060800277080041b0061f90020441f980052080004304f194803c0b148c00140428b4001254f8f0004213171400780800dc901d78c809c080c395007e4c80300803e3300b98480c405639400de046500011008008e105be2080d01af7c000629e63d4010e08039790021a0834e902b0c039c,
  0x8b4bc000a080013d9ca92080a808000a3080018d311af1001e080115f00a104800c07cd340006071cd0001a082ebd100016c803c01ef7c00d80915eeb000014805a08008bf19f820819e5aa05400640800ffd051d448006023eb0002c0b2a08000a04182c00121e6840003c080134504c3c8800608001c108003b300dc4500360ea5d000382b6b20002a150c5c002835dcfc022e080033d0dae2083f2080170f00a3e48282080dda1001018806c080017f017ce080160404ac005a01fa4000180800469144690801a03b4d4001c058d1c003608003f50e0e688044080089b01dc9080460800599070fbc806808006df00707c806a080019920d7808062080102500179c801017439c00120800de70349c8800806d1780018041548007808006fd00e888801e08020c015a0270d8005c098d80100002080120804e5302e69483ca080654d002418807201a8bc0054,
  0x33e70000da0800d2109839c802808000c709201c803807df5401420281b800e0986fd800060800bc3084634800454df7400600e8c74001e30e5f8000c080094900c6608006085b2830000cc8014080c85300013c802e243b7000620801b3b002cbc80700cbb44010208000a721562880b40807033001980877c08003550234c8803408003ad215ca0800e0801af300d8bc800602a7d8003004adb8002208000710a2114802625acd8001e024e14001e080306700c3508028022740006c06ffd80014089240007008003df0916e0800e234b2c001e0803c97000538802409f740001c08131570005b8806002cb98000e68131c0016080843b000780800264f4a40046b9ddb000128797a4001208009ebd301e880d408045ad00280080040801df5009b5880060581c4008409dcef900000c8206080013700b79881860fe9fc000c,
  0x9087af00004c80c408c4ff7000024815e1de120001226a60400ac3ee95c0030d1072400320805c39001b2080c03e0e60004c08000f1017ef8809e16fc6c004208001d300fdb881443a6d000028045ff000481609e00018080002908003131d2051004407de28003a081f2790001a48066080aa810005588078039b2802b40953f00468080027700a700801608003df00801c80122489d0002412bc28001441f0c000ac19fb18001208092710002c4806038811c0042080c12b00078080121f389c00320801d89000cc8801008014bd00178880080804e1d018ae8809439ada00018367b900012080360705fc048026080474d02e900805a08302570005b480280803a67006dec800c12a86c002a236df0001a1a64f4001208491d100003880d808007f7026d28818c0800259080028304bd7100040803d7b000498800e080260b0007c480a00ba9e40006,
  0x1ab37001a208070510008ac80200803dc900284c8016739500000e040e14000a08008bf013e308078038ca0000c33dc6800020429f4004e500ac800b40b98c00030080022d40cde080363d5e8400105143ec00200800f31005654807c3739d4000e080009d08000df0af4810016080108701d40c8252041f700254080014b0105b880360800509007c1c800403243c0066065a18000808084230003f88132108fdc01663f59b801200800a9954562880a255cee4013263eb200068080007f6f7ff080061e0ae40096797ee8000ccd43800018070ed00022d0242c003e080489b047d10802808059030021c0801209705c004208004e1019a88811408001a3392970813811c70000b6183b440040080394d05790c80502511640036080980b0001a881cc080015d359910808c07e538006408001610d3e908056,
  0x80007108000b304d9a101c2080ed6b0024e480382d84f4006a0829203000078827e0803fd3001a44804806fbe400220803e110089b8802c08010f3070070801e0800223018b2480100802bf9000c0c8014022b3400300b722c002a0f76d800040806a6900b25080b008002cf126f50802e080048b003b4c80de08156c7000648841c080134f00394080400800f5b027540800e08009c7026224801c08000ad0f59c48032082388b0001b880769da874002408027c50005ac800805287c003a080059f0800679005cd10032077074023e086103100003080080809aff000920800c0819f85001ad88028080002506e9e880aa7477fc002408008530127b4801e08024290c4ea0802808001070800397010ef10050080227f014ff080180800c730017008024080015100ad98811a5e582c00464d6b98006e20f1bc00be26292000262479e400ee207f4802dc080010d0830408096080438d000b7c801e05809800540805b00080,
  0x97f31100000c80180800757010ddc800808049ab001324800a08009eb02de10803e07848400a60804d1b034608869e080006b8570fc820a0a1ee8002808007510078a88012080a52b0021e4802008b55c002e238458007aaecd6c004c0800dd348e72480320802bf300e0488004080065b00ae9080304e3090006e08009f505b93c802821eea4001e0800dc7001ab8804e080b8bd000fcc805c0803b5300436c803c0815fe9000514800a0800071080007f03022900260803f6500043480429e5f7800c408001b72ee0f08030080300d005d90807a080011b010d9c81020fb2d8028c0804937002760846a080cd63000154801c080121f1106dc80064b8f58004a1ef77c000408001bb0f024c8066080a0f10031e0801e0812ac7000234800e024e180004c0d44000840800c0b00fdc88092080271700562c8036080017b07e4888012080b8cd007da480b4c20adc0064020b2c00260849f8d0000c8816003d3080114,
  0x8bfbc800185dcd280012086c7130001ac802e141408004208003c704d154803208001f3015f50800a080bd6100672c80240802b27008cdc808c0911b7700001480280b3394000c08066cd0162b480020916ddd00001080540a105690000088004080136d00390080d808059f5007b90801e083d0430000fc805a0a0860004208013df0dcecc8080038314009c92b9b400280803f91000b4c8060080095f0094ec809e0800925002de8841242f35403da0800b1b002080801e08017b90013c48012bada200040b93fa0001e0803c97015264800806cb9c003a080056501c560801a568a3c00180c2864001e080059f00a34080363895c4001001aa24003c080035b950004804808003290d5f0c8002080d0bd003d88800a080f08f00213c80129a94d0002a0800e570cc0b48006080006b2126708056077e54006c0837f810000a4803c642a34002e081d9ef0001c88018080325d0121688042,
  0x9a3a0700001c80f40803637000bac801a0800b9905c93880060800347080037300749d000a3e60b800300801f510030a880060804e0b007734802a8a1128005051092801d41d5c700060081bf23000ad080400800e210087908090080042732d7b0801a0801d87019574802a11f9680018080006b074a38819e020254002a0802753002be8803a080351d000a5c801863e3ac00482680440198021c0c01ca08001fd08003f500aeb10144843278002202070c011418e06400060801bd706801080620808da70007b48010080002f0800067208ac500543c5874002a08086d70013b0808c0800e5771a4a8800a9a2324007229f880003c0812f05000c1880360800d130012b4802c02f65400243a1b4c0046080022d4c9fb081a008005db002e108120084ca1b0000708010080008907011080365e898400500b1644006c08090310080d480221624f8072231a95c0018902a4c0006,
  0x51c7401861482e8007e084673b0000648012161828009c60512000220800dc7295cbc802079a284004622119000180334e0009e080051b00851c810c0519b400c008165bf00066c800c027b04003001e6fc001260789001ac080395b004ef88336b5ab9400d205d908001c08019db009390802c0811aef0001288030100c4801da0801e6d038bac80580407c4002a0800a9957eb2080080623f0003a080a82b009f9c8012080d76b007db88032c69fac005a01ece0002e0800aa9038fc48024019e9c000ca35e4c002a0800cb50070508018082083f000de08006095b897000024807eb6c62801580800d130201388030599708004e0800bdd01c64c82440804c07000a14801808619c00260800a85637ca88088050c880192082dc4f0005648336080630d013398802008016e5000c9881540858e9b000120800e080518f00394c8078,
  0x8003290062e88014080c551000320803c0802ea3031ee88094021780000c0495480002080189d0091cc802a08001b71b1190809608220df0000a48024af4e84004609dcb0005c290348000c01ec40007608001a30255b48096085664d0000d8801a08008150b0df48064086629b0000248002080004f080026b27fe99005408020b9031a80805e6160bc03121fc0e0008c0801d9f008948805a0800bf5001cf4804c027d440014086616d00010480480600dc00d20432e0007e0b0d6400d2080138701c6c08312080bd4f000d9c805409238400180800b2d004bac805217fbe0001a01d25400160847803000240803c06859800a80801e1700250880c0925cc8002a43212c006208cabe900002080dc0804307005fb8803c08005510051f0800601c89c002a08150e30000f0805c08004bd09df1880ba07919c01ba0811999000c30803626c1e400ea2c63d00056,
  0x804613000348803003106800600508c8000e084c8ef000044832439d0cc003c080139d01a95c801c080025f6553ec8020cd115c008a673360003a0802c5900cdec80061f39e0000858715000a695d0b4002403c62400060800aa900447080f807088000224cf4c4010201e078010e03fe1c000c50cb140002022900006c0808d0d00105880101386780020080553d005938803c046cd001ae080edf700030c81c40805b1f0055cc81180800d4f42d5fc8410080470f002ffc8042086758000c08000430a8e808016036324001e08542f50001f880b44c53900066080041b120a7480b408092b9000c24800e080312707eb6080ca0800c614a6eec801803027c00560d09d0002808000b30e9160c09609d1340002567050004808000c1015be080608b43e0013001ca40022409ea580412080b9ef00273c8006,
  0x6800002b3008ac0540809113001468800c0bc84000b21a0e5c009808000ef0704cc80be08009d9023730812208000fb073a14811a069778000a0800dd501dab484c41526d4000a08009a90cbf58802405b440002c01d488000a0802dc50422c4806008096a10030e480980864f8b000064805873be7c00c80cda2c00340b75ac014c0804df900a91c80d015ad4c003202ed6000360c6a98900000480280888ae9000054805427ee14003e080032b00f1408018080a913005a1080420800bcb163ba48058049e5400320800dcd006a788114ab3e500040080143b0018f081560808cb1000474800e0800b1b1bc87881801a045800d60bc43c00440804c1b005e9c800403f66c007e0817375001590802609397cb00001c800a080019103339080a40805afb00393880a80ac91801b60803bcb00146c825e080023926f770804c080b01500787880120fd6d4002a0800133013560803c,
  0x80095f0080d080240800f432fc9888042080281f071d6c82100800d1f04ce9c803e6b9528000a0801a21006204800e083df070003c8805ad286e400160803f5f03f31880020800679009274802e174858008c0800e6b00260080de085c15f0001cc81c241d34003dc0800d8122c48880060804a8f00d434804208000e50d5e58802a0804c0f01a064806e080089b05e0b8802802f92800022c748400300819acf0017cc80340576cc0014b3a7fc0024bcd61c00e4083058100085480464a023801faad3abc001267c7900010057510000c0802eb1003b88801e086574000e080364d001ac0802208025ab000aec813208002ef06c078804e0803e6300222c84584c2c040046afac40002c080406d00041880ea080078d0425b48042ad3530001608005cf81d83c801408005ab01e8848004082875900024c8036607d28001abaf10c000a086debf00018080600b25c000e0,
  0x1c76400180801b310173c4804a08078e5004030807e1d623c001c4e624c001e0d338000200801ce10025c08010080010d080013901c3e1000c1dc9e800d80801073000df880720b676c00080823da10001cc8072080045d092c80800a080b10700096c803808105730000dc800a08002dd04837880140801c55003ac0801e0804339000dac8004c3bd3c001ecab6c000360800515080060d00759d000608007d300682880ae08003011dc85c802c3ae64c02106597bc02da08006bb920f408086080038f0067e4827c1a40dc0052c620e800743deef00010080465d0044d0804a0802ccf0009dc800a287ce800ea08986c9000024802a080022d00e64080e0080085171bf0080641a5fc800025c26b4009a08e500003c2b7088000e469ff4002e080033b48f0f0801e3b5464004e080223900f0a880740817e25000d90802233630c00320760780058080042d01b0a88084,
  0x80005928f3f0802208332d500018c805008002411b2ec480360802737000fe0804e080124100c5bc804e08020b100248880ac03e850002a0802a4f053d6c80081697d4003a0801ba701a208800208001df008c148004083a44100006c805a8883d80008080023b0161d880a20817429000134806c029bb40082026ad800fc080340f00abf08524080011b0683f880e425384001c80808ee7002ff080300682100016099981f00000c80ae0811ca70002e8802c091434d000010800ac93ad400265a8110004601ef3c001e15925800500812ae70000c88064080006b0367e0800e1e5f2c003063a1bc00163d9ae800060ece8c001e089635b0000f0800e03a7bc003c06ff1c0154479f4c0062080016f080035f012d71000c0238b800042ee21000540801ad50017888074080236b00cec087980801091073d90808811ec80002c0807925000bc880162edd540024,
  0x8eac8005a27ce5400ba0801bc50b5ea080340281880044080023b08005810145f100de081cc0300098c8024086642d0000d4802236c408002a08001390142ec80380804ed1035aac800c080e61d00622c803a0801d9903b71880800803c710029c88042080031d011eb4802e08006fd00241880021271e4007e0752c803882e7808032c080130700fbb0802e080c9890056f4801408d7e750000148090080d5490002cc804208000fb0134988016080768b0014048084b035d4004a85ef200010080b213000480800e05f194001e08000b508001b7018b49007c082667b000570802408f02fb00001880380b6f3800286a08a800240810c870001e08048080083fb516d0815cc1c578045e082edff0005ec8034080832d0007bc80140815c1300015480300800fb5000e6c805e10713000de40e51c00ba08080f5003c008126088a5a500002480560803d1f0547b880486441f8006c0a7620000c080009d080108800c,
  0x41650003a08006b9bba01c80020801d71002108801c08004451f11c080980add70050aa6cc1c004829243c000405ea9400420801db30728a08012b0fab400426bad68004208089ff000b34803c100006b1f4304801e080b08d00228080d243bf6c001a08017d5000a288082080010f08004cf03cbf5009e4dc54801560b037400042219ac00180805b490177e4802a08014332a34b0800c053cb80012053e44004e0b017800240910e490000308026c8389c001c0a763400264cdcc0009c087af5f000038803c01e35000060806ae7001f7c80727f3760003c0806557026698800a4009bc0030099f33300000c804e080595d000e88801e115fbc004a028f5800a00a3d2800ea08005c9014454859a0800d2b005100800209c38c00b2512718004e04dae40036080b98d000ed080540803b5900a878802008143cb002dc88090,
  0x8001bb069ddc802408028610132bc800a0803a1f04c878802c08370f700026080406c5be002f698deec001e16da2801660817e37000a5c8014029ef4001002219400260801625170d388034081de550005d0804213895400120d52b800240801a4d028800806008001512e2840821e19586c00067393b8004008052e5016638800c0811a950029a080924d419400120800443d3e0e880340800e6b00843080fe0803af3009df4805408006071ab6cc800a08062ff000b28827c39db0001dc080009d021778807cad451000503fadb000ee029b1400aa043e800012080e72f000244802812fa5c004e5ab2b000140a34adb0000088144080872f00a4c0822c080028100604880600800d852c0ef8802c080595700095080481faa40001e04accc00580800133029d84808c083f533000044802e080c81100126080d808084e300c3f08012097046100000c80062674800008,
  0x8039cd01916c800408003a9072f3c8006079ae8002c080947b001520808e0804f670022ec81da0805dfd00345080865f32fc0082148b00004208015c1002844806e09f0e000c40c4068002a02def4006c8092ec004aad8438004c080030100d5c08032080094900eb64805e1041600182080116925394c817a04275801561e535c00041a4e04001e08d567d00001880140efef0024aaf0c440008081ad0500010c802a0803dc90012e8806608033250466ac801c08048e500f12c81340815ef9001714801808006a30034c4801e080017b7879c0808e080080509084c8036032fe80024080074b00615080268507e4001c04a31c0072080138102cfb88114023460003c141d38000207f62400162c269801680332b80024080295d040560805c080503500602882f80802f4b00946882100800265307578800e27abf400460800d690b4db0800e,
  0x80070900417880943800003998820811404cae801d40801f67070fb0804208000ef06bd0c803208003590139d88036095104005220278800260800a9704ce34801c57a83c00125e7af0002a0924b0d00003c808650461000120800067038e5480ee080013901275082a028e870001a0bc083b000004802a08029ab004768805a6f683c00841735fc003c08036d10007c480120bced0000c0b98d80154ca92f0038a600ec4000c08032ed000b7c8062081f537000c408072084c8ad0000f4801e1015a000300803b39000640806c0be4a8004c080bfad00123080800807a270004d080300800191065b308028216f60006e08333bb0000dc8018080116f000f74802e08013451e9df8802004e9680114084590000c0228580018080023b017d0880183018e800340d20f000a2080019108001af02d5c5006629e860000ea54cdc0054b35db40228,
  0x805b0100088c80c401ad9c00140800ed53360bc8052c11fa0001e08b2240030080026505be3c806c08002b30147cc8038080059f55c7fc8144080223100244c804008055b1025d4c806608105d9000738806c080170f001230800208000a7026ca4800408097b10014c4804808003cb47e6a4801e558c78007808008539376c880c651b5d4024eb6af20001e08136ab0003bc809008000f1080033d01369500ee080055d18373881680ef8f80014080398300799080be2d6d7400a42fb7d40132080468b008228800422464000565b7494001c05c4fc0060080109d11f70c803008000df0de4448042080fef30001088020080009d08003f1026b89036608009850ad1c4808a0805e27017b4880040800a932157308014085cd6b000128802e080d2f100071480f20800ad90021e8800c03c1d0005a0805afd01694c80a007608c005a1e86b80032080348b06f19c80100800af100327c805c7f16ec00c008096c10001848012,
  0x2c100006e38485c00ee08006d3ae6378804a080009761d68c8012081342d003890808408238b50001e8801c058a70003e080616f00045480ba08d1a000540802c39073bc8805802b81800c80800683102bd8812c1efe6000162b17e40030080040f01278c800c08025e102e08c8032452af8022809c369700000882520800b0300b044800408001078c783480fc23affc001210000178a7b00801aaa71e4009a08001cf05d888806008016d9031ff8801e08001c929c8ec81a40804a4500051c8066080008b03a9f880363df9bc000e408a000006088454700013c8046080017500a1288128080023b05c7888082073104000825020400660801ead0063888058080922f000408803608028ed00093c802609ec500070294330022405dfe8011a0801ee3000cd4809c080009704297c802a0802719051dd8819e09344c019e039010001613590c003008013f91d25b48038,
  0x8080d70002648002084a4af00021880040801f5100ab30801a092f97700001c801208b51ab00005880066e86e40078020c8400060800737010490804208003350a93e480300d412c006608019a9001040800a08001c10348b48072abbc28009e08029d50d9f64804c24a4f4005408009eb1eaa948062082d86500039880782249f800189fa0e800580801da5001cf8801a080033700a784801e0801a2d001558804809145dd000028807603acd4003810f85c00221915080014080074565ff3080485163a000900801de100b5c080125f531c0016080001f090f3080e4080014b199938812008028db0034f8818805571800ac0800059032100801a08029690d5ee48084080020963296c808a080059f167830806408006cd0036d880b6ca1a94014208faccd000048806802dcc800224f09a400d488d6cc007c41a8f40002080006508a340804e07ce2c00222ce2600030,
  0x802d0701b318805008068870059a880100809c350022388048b04858001a120064007208004430a193080283aea20005cc99bf8004696f7a400060b6c1000360800065080010d0ceeed002c0a8ed4000c080691700968c80540800943005c0c8010080011902e7ac8032080ed6b000938801c0801ca5001230803c08cd0d900004880740803f7903ecf0808a08004191edf64800608013494103f0884a01d484000c08072d700069c80080801b471193ec807808006a10109b480300ce7940022080100345e040808408000ad184cf8807e08047b100297c804e080119b00876080c80800d79023e7080220b14bc0042080dd35000d38801e08bbc8700009c80560803b1b0300e0801808220c10010708004039a3800080800fbb002648801e09a923d00001480a25cb168002a080121d002bf4822c7dd78c059a01b9d80006125e44019808f5bc000e165d60004c08127bb000828800233c23c0034,
  0x394a7c005038050400ac08185530002ac821804f964016c080172300a2b482b8080026b08002950538d50020077a74003c033be4003c082ec8b000a64805a0ad8180036b08d5400400807267017a3c8072080004f034c9880260806553004d4480ca09ee98000c0307b0000e080258d00104c805e2593080002080a62500b72c80060800115020648802a08abf170000bc801c040d94001e08012710c48608012080690d000c3c80f2080004755971881020802fa5006ae481260802acd0107c881fe92d08c03840800737009d3c81d8b4f5340072080154902997080b608000590800071108615002262c34000240209b8002a0800083080038b01f1c5403008003d7080050300b785003c039c24000e5fd3d0001206f25400c6080002b0e2900801808005bf0800823002ef1001c080222b06e05880140397f00060244b5000c4547548018208008ad0637cc818a0813c79000450815c1780c80480,
  0x3517400120363b80052080428901a43c81f4080112d00f9ec8022c404e800083b4758001e0800c89004a6c80120800fd10d3798805a0801ab107f724806408012470056f4803027617402360802e97065ce0811e23a21c00de94786800080d289800160806d0d0002dc80387d569c006ab019a8002c0808b13000310802808021f107fe0083300860d4b000060802c080376105eeb880060801e7113e6ac807801fd84004203afe8001e100002b1a836c8054347af4000a080cd97001470801497710800b2080085d001b3c808009ecb402b2b33da0012008004a31f0ba081140803a27002978804008050e301915880143135500022080031d006eac801e08389d5000210800808000b5608240803a0800c5f01b4bc802a4bafc80068080c4c900077880880800a57002058811c080145901d120805808201710007b080560d7a2c00642fc2ec000c393a14003c,
  0x1b52c000408003fd9a34ac804208003e58200688006086827300021c803208000590b06f881ae0aa3ac00c0080263500cbf481aa0cd038001e0800cf70069fc803e080026b08002ef03f7a1003635c18c005423f39c007208015970196e8802e09dd04000601b24000a408004cd007978808e080011501f11c800e080025734b2c084f0045d20001417fc08004201d3b4002e090a3800200802fab000ff880340800ae5568b30809e080006b08001192673a50084080075508fa9480309d1dec0030731c0c000c01c3e400fc0a135c0096082682b0006b0808208000953db69c806c0801d39013404800c080ebdf00573c804a0804b3b000508802e080647500033c80f0080277f02787c80c2597c88003420ea400036080049d4c78d481200801391001d1c801206e910002008006a300571080d2080062b002824800612b680008205d594005405fcdc033208091d900d93080d2,
  0x8001f7395670800c0635b800f61770cc003e080063d03697082ee9ae7dc002a0800f0d014620810e0804eb3011824807ebc88b8006008006a1012b0880360801e3d022004807c08001cf01ad548078080fbe9003bac803008017f50331448012039810002a08001b72c129480844a4e340006080be5d0017b883c6076a94002c08001fd039e8480044f0644003015cc3c00180815f29000684806e0800e571785b082020802cb706e99481be08b587d0000b0807c080058f006a08802478da10006008001cf6539708002080183b0590b4802a0800b51036f68801e08002a5006c74800a0802225007b7880080800ddb04f3b8805a95ad24001ccf849c002c080013702194c808810000c11a3484800e080003506def8830008021b500254882c408e6c0005434e188002e080008b0bef14803c5437740002080079f0747408034080260f0258a8803c080028d583e6080080804bcb000470803415e5980032,
  0x386e40106882528025406a3c00150080ea6d0003a083fc0804e5f000c8881e602ffbc000c12305c002e080079d0033d8801e0800251010b0c8036216840002a0415bc000608002774ba3208026080112701c5c48016080020b02d16880120800d81004bcc80140862eeb00004c805208cee9300007880180a18f800182b30f800ce1f324c00420800059080025f040089003a081040900527480e608018370dc558808804d928002408023dd0113a080ea080b7d30001448308250b3401ce0800665067ba08094080077901b828803008000a70800955019729002004d3780070080082905a588802617be34001c01fddc001e100059f00e2f8802a1c947c00080933c4002208038410017d0806036cb1000a408d5d800ca4f48ec026008e99400100800137080050900f2dd000e0800859003d5880240800f6b0024d080289328e0001e0a65840020080097100661c800a,
  0x803c7100b39c80dcbadd1c0018d2ab6c001e0426000042081fd8f0001a4847c6446a40052080015b02bf20800c7ff158012002eba800020492740016083813d0001f8801e08021b5008ea480420801877065658808c080aca90002808048080244d03a450802808003b30d54e080200800107080014b09f3a1003a08004253c5dcc801406b2dc004e081c1db0017988022413244002c29cd74009c0c6ba40216622dc8003c080078b0026508046444384000e0800a1f17b77887d2056b1400369bc4480006080107b00c11480180800443279894800e08d073b0000208028080035516167080069d32b40066080025105e8a8801208175c000208112f90003708034080010d1ee2f880620a9934004608001bb0300488002365a140042080007108002a5116e110010080230b0325b0805693209c0046843f7800840da310003e0a25a400362f65d8002a,
  0x800b6f003df4803c2c6ec4006c29680c008e0801d75000d2080140e0218001c08007c30b1b4080b408b277100001880380336c8020208001850d2d7483860801c8d1aeca88046080068514634c80141bac9c001608015410013c8804e083a68b0001a48036034ef0005608001e78df00480040807af5008c4c801447bc84001c0c4f140024080c461001efc83080800ffb000e4480060803d3704ad088136080283100b34c806211cf78003404dee0002a08002e70073d4800c080550d0188dc806e08135cd0002c88012100004f5da94c807608025e1002328813837aef80080080062b3b3be8826a1e56d400425cb5400058080640101a01080c8023c00007e0794840132021e2000280800b6f5d4b90801a0e88dc0046172b90002a08013f900e7b480201057e4001c901efc00120800529568920806808001b108003290466d10030329710029e7aefd40008,
  0x8054370063b4803e0808477014eb881900801f750adc58803808429f70002a8802a0802bfd00766480280806b5f000c0c80020800f950dcac0803a53abac00146ba334004e1f8038079e361fb4002808000472c78c4800220fa68000c577fa0004e080224f00eb4c801c034bfc00500801e95001c8480340802c59002574804e0c1f98001288d3040090080d261000a44802ac99ed0004e080a5df00dbb4801e080229d000738808450bc50003c08000b58aa60880c8080102b0046a8801e133a5c00722eff58001808003fb05171880644d0790041a45dd04019a080027702df0880ac080010708001b71888b10026082bd1700050c804e078a78005408044a100a100813008032ed0820e0804201bffc00e0080c97900056c804002e494002008611c000a74aa98005008077b90001e8801e05732c002eafb630004408002090428a880d60800503009c3c8008,
  0x8006f70189b8801e0893a5100001c8004990ccc016e0800de5258558801a09934402fe0800313015f18820a080035b126e4c806e0802f45034c78808e08013eb01aeec82b80800377c2964c8014085e3330001cc804e08c4ab7000038800a087a9f3000024800e0801b7f0c11f8803008001a502537880460804d6b00128480088e207c0006080020b02822080720802335001f4c80100808d01000d2c801408090410007dc817a39ff400006080259d02889480400803e290049a4804e0c640800c008022ed0dcf688032080e4d3000b8c802a08014a100202080780803259094bd0804601aba4032a080061f012870826c08005651b9538806a08288400840800a7508ba7c80260802afb00e8d0806408012970a642880a4080f47500038080580918f09000030805008b23150000708028080463d0377a0803008007cf2ff58080da053974001e0bcb30000c10d3a8002808008a52df258802a0fe9f4009608003cb02e098804408004ff0031608016,
  0x800d8b019278801a7fe50c0058080b03f0023f4803221e48000820800cf104f4f4803222a5e800289e071800320800fd3001a8c800c0802291000ddc800410001c9033444807e08278b90004c8804408004a30e3a408006d83b24002a0828e130000a080161b0bdc002a080002508000b32e42e100a89794d0001a0875a7500004480b40800409013c6c802e08133390005888206c2cccc003a07bc78007a08015670027d48024d632dc020a3171f803e20800c6d2d6924805008058ab024994803a081878d0005108002092a34004208dd8e50000288078c99d48001c08001910474c08032081f3b10000748040825234006008046b104eec48014850454001032b71c00440337c4004809099e500002c80760d79d0004e0801aad01acac805a080003508000436d920100860824b39000d9c802e045d08000c080010108002770f228100a806bdf0001403ffe800223591cc000e,
  0x51225001680800b57781a408002081001b0006ec80100800ac10190a4800208028bd058fe8806c777140004605f04c00320802a5f0006b0809a08018d1009054836e083de43000140800a08006f100d41c80020801a69001bc8803408404470000c080300800043080042d038b2100d20800dc7083c648078082fd430008f480085c9a2c001e080243d0def80800a080281306057c800808004bd00863c800a4576c800f6080445900bdfc852208000ad08001af04c189000c08001e704ce00801408006df00b0688012081d7f10000ec8046080023b0e8d58802402886000501b7dc000240809a25000848800c080035502b46080a246ae34009008003f522e4fc805e080d17d00024080620800737018ac480120800b03008308800408034810012f0801408005a7002c1880580800199021048806e07bdcc002208a8dfd0000188008080f38001c080001f1ccd70829408006c502adc88410080045500cd7880360821fa9000494800a0806d7b0029888170057e080010,
  0x802ae300570c807eb15d900086080742d00047c80180d4624004663f8b80066080413f00078c8072080115900a1e8801e205d4c000c08006fb8acc6c802615b8a8001608009ad0017ac80b60807ef70156a0800a0800107011de48020086f439000044804e080187f037c1080107513b000de0801b9d031bb48464080338300389c80c6035e40011e7b768c000e0803661007ef88016080b5ab00015c804e08020ed0017a0801204509c002608085d30004d08048080044300dde080047ae908000e01a3b4007e0c5c80011e080246b00102c80c633b3e80074080205f0420d0801c080161b006fa8803e0c10d370000048006080203303769086d80ae7a0000c08038cf06c5d8800a093133300000c8074059bb4005808001a3078d8c808408002690565a48008080084114beac804008009c7a91dcc805a08004bd63c0f0805c080ec5d006e0880100804541000ca8800818c1b800a0080006108000c513f2d9000c,
  0x8003d1079b0c803e12daa8007e081abcf000e9c800408021d7002a0c803c080bdbb00375c8042080feb3001ab8811c6cfe90022e18a2dc03a208004c100791080121be7d4001808034ff005d94800a151368003608264d7000aa4801a14e018000a080118307d364808a03eca000f20806c730009bc8276021a90009a0800223189ef4802009b52f9000014804608004258fb83080483a4280003008008db014fa0800c080052f00a6388012080010f080014b0a4935009008005110c942c8044083f740120962c240396080adcb002bd0800a0800a494d426480c003a0d4005c0979e40010466df4002402c7b40050dde18400180a80440046c2fac00038039bb000460828ad100011480b008005bf31e8a4802227ae6000b4308f28002c01f96000d2089ceef00005c807e08001851a6540800406bdd8001e0341dc001e08000110e3640805a,
  0x83d70500029480320800233963f208040080a7e3002fa08078111db00080058c90006010b5b000163000003ca31f4c00c08069a3001f8c80321e464800b4080059f336920823a03fa6c019207a7b8004008ec98002a080042d6b6fac805a37f500001208004a905d1d480780811b630010bc800608043bd01c26080ae0224dc017c080092b0409b480d60815bef0003608006080664d0052ec80200d887400520803a130008d080146f0bd8005208003b3054ef480c608f388026407cef0005618482c00122def0000400800049182880803e01c1fc0006081faab001658801e1532a4001e08007cdc5e18080d2100006124e99c82ac11fefc00541db5d4000407770c0042080021d068190800e08047c300086c803c08035e7001ab48136080191b000f90811608033cb01016c807628ad78001e080023b00876c80740806c5900039480420294500016,
  0x13be10015e099d53d000014800c080555100223c808208043c7001db8814c08498670001c080a8606b50008a080006708229484380806f0d003a84830408011d100815480420496e0001a08005932662fc80042ac924001408015bb189884800a276918000c0b19900026082c02300041c80340872d9100003c804e0d9380000c2ab7780054080812f0033c080b0080297500172080464722b400440800dff09931c80520800c25816168800c0801039210090800201b5b4001e251db00042440cb400580800f670056c4802408000a702ffac8014082a79d0003a4805a08013ff0359d8801831c1380034080de3b0001e080f8080006d064bd081180aac4001e2080107304aeac80340c78fc005601cfb8009a080762d0008c48278080119b0bbeec83c60840bf70002a8800c97bd6000520800a6704d2bc802608013f9001190801e2d854c00280801e1300117c801208006cd00d200801e,
  0x9924ed000014801608038d70006a8801208001b708001cd02d12d0054bb2f6c000816f9ac000c1b73c400a608000670800139077269000c08001bb01a5808002030e24000408004c700561c80361edd580024061ec0003202ee44001608004c105037080140abe780076225fb40024080509f00497480385315ec00280812deb00201c803202bf70005e080026922883480140ee72c00107cecb40018080290507079480120800b2302b308801e3d4034000208007f7b1bcd880280800d0f01ae0880320bba9d100000482da02217003c00802e57038610831e083bfa700045c80600809deb00132c801ea49418003e0805f95017fd4802a489d4800600a777e10000088018082283b001088802a080043f4708f4801805e184000a0290a0000608019ed00141c801e01bf1800500852ea100005880420800455005dac801e0800df3052c88801c080935500ccc080021c514c0046,
  0x667f40002e083b13d0002dc802a0811f590004b0801e08fb91100003c808c4bcf9402700806f65019e94802208091270036a8802acc360c00366680e8001208000fb00f63c802a110a6000680d427000160b5be4009016d91c005608009f50116488004080064101cd708078080028312666080aa0322ac003c080078d002aec804e0805b2b00ed6881d80969f55000018804a0800dbd01621c8334080022d06882c806e0801c5512047080601bac7000e4081b5bd0001d8812c08008f5859e7080240800b7b279568804617c91c00249e65bc007808052610016d480180801c8100b75480500800a85609b4480e207f650001e29e83c005008001994169548010080077321e88c803c0804d33016a1c804e080041b14f5e080d4080136d00566881b648d95400781bb474007c081cba700033c80ba0827ebd0001508006146dcc00180cfd5c00ce03618802d609598870000148294,
  0x8017b3000abc801808012d1000cb4801acf5db800b8031f68015060c1f8035a62ad8c001208000250a9ec0807a08004b10410cc802a080177b005158803c0800cb9007480807c08188a500082883540800655163aa0803202867c0018090e2c006c080944b00041c802408001fd06f034802408000ef00f1248010083d50d00003c8062aabf000028080091d93699080e008eea69000010800a0802ccf01c1dc80920d6618002e0836f8500009c800608002330953d0800e0810ab700019480360801357013898801e12643c001008106c009c0800ddb095e5c825a10000474bd580806a080098900ad948006083a2a7000060801416c568001e0acab400ea080c3d10017f880880800e270ce2388012080921500069c80380807039002d5c800409e22c003e1694c0036c08133cd00011882ce081e21b0014c48002080002508002572d1389004e62ae740006c5cc60000ab020ec001a080024108003d1010bf9000c,
  0x800373014afc806c05546400320821889000688804608027c100840c801208003cb0182b88080025778003602e7e4007e0801d350013f08040a4b4d0000c0ac548000e0890bd500005c800c086cd2d00008c824c080115903fefc8054081ddd100171483de08bb98006c0810c3d00055080161e1bfc007e080083f00d0088054080002b052b00803c02bb18000209c01c002227dd40003e0253dc002a097c37b000010801e084aec300020c807637b6a8008c08004a9008b108004d4aac80018062838000c08082610001e08072a8111c009c08003df00882c82c6157f48016c01c320001e0800fb5004fa480325fac400006024fa400d20812ec5003e308340055fb00056080013d04fea48016080890b000348803c080048b00bf40801808025f7003db08044085c65f0001a8802a327f4c001e084ecf70001888054313b1000dc08007730024d88006,
  0x801d8900598080b2081279f00030c80e40980805000024806e08001fd0313b880d208026ad002bdc80ba080c18b0003a08010080052f092f4080180803cbf0422d0808c08000470368d8800408005ab18825081500800b9b06afb08026080162500cd34821c08f1f400d808004cd7f6364816eb97a400180089e0cb00004080340801591013b78803e08003730ff29c8016d18230009044f01000140809e17000368801005ce98001e033ef40030331f14008a05a348000839b248000a0841bc9000054801e08002dd037368801e08014d5002c34801a080098f4ba738806a080201b001fa4809629b3c8001802d888025405a7d002320803c0100084c8006031200002c136df8006a0e3a8400a408001bb0a7fcc800a0812ef5000228813201e36c023c027074002a0806857001648800a080065b063e7c803808016450159ec803c045a04002e0804e3d0037b08062d0af240034,
  0x2edc8004c08390110004b0801e0816ee30003fc800e3237f80022152a240038d14fec003a0800c0b0089708002d240dc014403c07c001608002956592088014080009d08000a70334f1001e0af244001c080332b003c54805a0825e37000a68803e09f1dc000a08004eb00b56880120807907004c148056080616f00254880dc0802be7000bd08080a11310000c08011a5027ef882a401cc50007208068e101a6348060350a0c002c5030e4000408011c324f6fc8002026c7800520803eef0139ec8006089054d0001088066080207d008a0c80540804801028284824808019490072a48052239b5000e6080042d007274805e3de79802a20803ff10172cc809cadcf0c00ee0800067067830803e08001b771fc24805406173c000624638000285571f000560868e40076024078001e0811fc90003cc800cbc22e4002a080461300201081980846c00020,
  0x83a8190000d080d2077b04003c1041dc00c4051d5c01ec0800935107f3481e008001fd009024800c080151f05cc1c80120800095053fe880086c75080078080016101b4a88054619430002809cfc0022e080238f05652c8062bd9860009c086e97d000058803a0802a8900a8e4808c08043390018948016127110001a0800b1b0017fc806629cab000d0118f5000501eeab000160817c630009e4802608010af00d0e8801e499d3c0058080018d10ff5c8050082c0270000ac807808024dd0017548040080044300627c801e08062d70009c080ba0cd46400323368980084ac17a006fc098258002e08018b3006654803222a0980036aca7ac002e08001517075e08078080004708001376296110042080299b0578dc802aa8d458004808012c100b808805a0804d650025a480180800b7b00303c801a0371500058080078d0284408002080018d1f873c8010080048172bab4804a,
  0x80260b00952080b8080110b032fd080ba02f19c0216080059f2def708056080b6db0037548036080a7ed002ca8801e080541300122c810208005d505edf8802204049400600879bb500003c8018081943b000534801e0801b4701a5f88072080d3c900072c804a08000ef08002bd045fd100dc08192d30017888348080161503a968803c01bed000420509640002082b69f0005c880360819009000f74804e08000e3331540803a086ac2d00012c803276d068002a045824003c08022ed06e354808e080002b08005d10e5c810032039efc00069cc7f000900800a750436f0808814352002520700a40122080538f00c208817208001a50343448038080290501dbb4802208003133c102080bc34d85801a4080268f01732080a006d320009e0800cbb14e1b4807c05379c004e08a833d00009080b6080015d08001cf00a9e500580fc534000816bebc002a080031d33ee3080244ae20800700806c29000438803c0701700020,
  0x800b3f004bbc80160408a8001202972400182905bc006208000a708003770b7521003468a078006e8f77c400b2080109100ef888044080279b02ef708040080afbb001530805c0801e2f19c4d8806c025360002a3510bc009c0801c991980ac80fa08375ef0001e0803e478bbc05262c18e802840adc30000a0b4684000e080004f05f1a08004070f68005020b5f800341c1670001205adec00602ba814006e2f9fb0000a05b6140038027ebc000a4ce318002c08001c9008c20800a2ce5e4003608002a13e5320802402b968006629ae6400d26e0898001408001cf029cc08054080106900302880420850923000064808a080010770d6008006080892d00604c84786e376c004a1a123000100801f75002eb0809c0801d390092e88008080004304967880060353e4000c08bff0300001480f408051df00036c800e,
  0x26d7800980800f075e8b48801608517df0000e4804402caec002208010b101263080740f11a800524e426c025a0ef530021c0806727005dc8857616fa24001c08002830800347024505002a08007f7018d2080320801297008e04801c080083f0058d4800808008ad00895480062a1cb80028080744100a1888030080030101e91880240552f0008408068c5015d3880200894c7f000068800a0801ae30033b480080281cc000407293c00060891d690000f0806232caec0022ac0c08001e080049305424c81525142f800ea08000ad08001151f92c5006a080163300ea60804a1b38cc024c080cfb50007f481b4117b7c03a254f1f8002a391df40062104db000060b9f2c001805362c009a4ec900001a6147f4001e66e47000220800a6700f174800c0800b2d003f3c8008c0d34c0016080612d000378801a79f6e4000a080031d0064508026,
  0x80005902b8ec80163fe8f8038408115f90016b0800e3bccec00180801a3f0044cc80760752880054080006d0317d080900818251001410802c079bb8003a08002cf015054803c053afc005c080233502adf4802a08000950463a0802208008293e463c8056080042708005950036d1001c0808a6d0019f880440803037000cd080520807393011e5c80080800611018bb4802a0454a80082080594b01e204803c080013d029cf480320803ed703f298801c024db0003e0801543036104801c186bf4006c08006cd0058448054080068524b7cc80ce0801edd02bd008022da034c0008080da4003c08048970378ac800c0819f3f0000bc8010082987300039c8084080134905c54480e621923802580802669004448812608641400820801a2f0161b8804208059f3000294808c02fe54005802e14c003c0825ab300009c801a40c7f00004ab7b78000608021c7011874804a08108af0002188024c091400004,
  0x2cd188002408733f3000190805e08057ef00158480540805281000a7480360643e00012819b4c004e080042d4d5b6080142f9a08001e0805fe700a10c800a0800047128148c03c499dd0002a0800301578d848030080017f52c11c80e006f55c00640802bf3040be480ba0f6a8003ba08001850170dc828208014b70568f880300800065080021d334d2902a6022524000808007cfd31794802464dd4c000a08005e73b13f0800eb733ac0072cb7a700034133998006208514490001948010052374007a10063000900803b9f04e730803c91c4d800364055bc001804786c001208000d30979288016080b5730051fc803c08003a10fbe5c80ba0800a930066c0802c0830f13000368801201ca0c005a083adf5000050804e29cc840004113f940044058174005ab466d000720802441011104810e065f50009a0a7fb7b00000c805078a234039c,
  0x54bd340028070b0c00120cace0011003a70000a808005170447b080f40801da70030d88200350d38005e0235bc0068080d70b0002ec805a080023301892880940800463005fa0809e08002810073548016080026b00c918801e20333400362b72b0005002f830042402f7a80038080425b0572388016082acad0004d4800208013af0b36688022211b84000607b888003c0800ddb2cca00801a6454240166080610f004500803c080b9a7001398800e35d8d4001c08088a5008214803e08005fb005f6880ba0806ae1001a44805a02ed5000f608165950001fc80880800a31029cac804808009593d20e4818e08023a705e35883ca08005110bfa54820c0828ec00600925431000014805a08001a30872f880765af48c00424a54280078080dfb700169880240800427a3e8a0804442df480070080011908001b10348794036108ec400080800295072034804c08194e900114c8056,
  0xbbd80017843df70008c0801faf002b28804008033a10082f8813408001f700a190850e751c5c0050080235301e5ec80060f0938007202bacc004c080103d41a5648110058a3c008a080031306696880040800449093690804208041590013748018b907fc0036428c70001e0800fa7000f848024084a11300024c802c081a0cb0002a4801808000df2c69d480e21a7c6001f8080010f9c297080300fe79000620848f410001ac800a0800095080028d0358c9001a08009e311116c809cb4cf1c001e6e479004a808005ad2295008038855cb0003420a468008a43170c00ce8273d800640800709b692508030080056544c6d0803894622000ea0823cd700040c805a2f74280088090711d00001880b4080baa1005160807208002c5080067f00caa5001a08086c50003b88046085044d000054803e19a140001c01ca580042082337100006c8032041c20000408075a1004cc88002,
  0xa3857c006c080772d00063c801e857130002002f9900036033fdc00ee1349e80042080766f000d74828210c7a000e4080b91d0094c8801a089752b00001c801e08064ab0004a8807c092eb00006084e2350001bc804a9d1d50006408007db00c4088002098224000c0720a4003c080663b000c348016bbaef8005a0805d6700a764811c46def400ba08002dd045bf880120a81dc003c2c58dc0084d4aaf401e46a2f3c03f81ea8bc001208003b900f0f8801e08002e30164bc804ebf81f0001c10d5080056080065515001c801c0800bcf004a7c8048035eec002405975400d402f59c006408becc00805a2c74009008015c11a05ac802208033c100763880060800b5d0414b4804207861800721db0ec00e4041184003c08024f7007b548020066884000a0800e5d001980803055b4e00050,
  0x8787390001108022080050301313480620824dcd001108803c080024b0554b0804608018130040ec800e08005e700d19880b2044634005c56243c004e38e3d0009635ca34005801de5c003208e35ed000050803066f950014e04812c022403479c0096081082f000460800a080157f0192e480260804fa9002ec0800a08005fb00375c801a088ebd30000388036080406100bb04805403833c00160800511c8335880d256b6bc001ad5eda0020808000530c8370831808028d90017a080bc3cde08000c055ed00010080003b19ecf0800e130e4c00a608188c3000d38805c1bd6900048080dea70001c0802e080089f00299480360bcda8003c08001a3ac7a00802a08009f5009b7c80360807e4300324081880aa2d00040d493d000080808dd3000260803008005fb4892c080fc080151f176798807e08006c500225483d6080006b08f8e0808a54645c001408003ad08006d9005dc50070,
  0x8008f502bbd8807a0dbaf400160800bcf01cc9880c808038c902f078819e0f5eac0028081dc4100033c80420812707001578817011fa38035808014b1000d0882ca14fa84001e01e01800080807f610007a880304590c80066082132b000cbc801608046f9000480800c3c8748001a0800151069a64802a080010108001250756a10030091280002809579000b4099d680116080048b0032a4800c08001b145e714809a2594700014082832d0000688006432fec00720838f890000f8804608219790002dc801408013491214448078aafd9401f20802f4b033e908024b5b098000c0282d000460264e4006602cd18004208002952f0994803223dd7000524cc32c0018acb48c02ca0fa90803c601c3d400425c49780050086b78000a0af9ec000c08163db00140480600802a4f00471c801408125a100010c80220800aab0034208038,
  0x804dd7005a6c800c082001d0003fc80020805cc90078d08030043c100022146ebc002c5fb3340016081bae5000168801e02a594008a08006490069d8803c080135701caa0806e08007730048f4802e080004308000491e505901043518e0007c0824727000198827008009ad070c6881920810c3300194480260b92b8004808017e90009f880c608002d700fddc805208104cb000468803c370b6002c00264a0000a0d08fc00200800ffd002a94812a08d70210000188002084403500044c802a0cfce000284fa3700014d4996800c68622ac001829c7ac002e03a1100030120e10000606ef340038082f9e900079480e4224aa403de0801ab900c6d0801008001af080041902c9d1001413d548000447d960001e080073701503c8078080016100f414801803540c0014080288106eaec8046338190008408c0e800321bf014001e08032e9007e388010,
  0x809023001b848006080f47f0001b080a20399cc005c08630c500005c800a0813069001380804408000d302b688800a02f6ac001208003a91e93c0806808050ed0160f080120802275016d3c8046080049d01914080780885ba30000f082e47117b8004e992d8c02700ada2c0064080038b01389c8066080364f004d288032081c67f0015ac804e871e6801d4024b3000e8080095f002100808430c978005605125c003c0824157000f6480720c8a70002e080003b5e31ac8012081f9db0000908018080082300cb40801a080043f0311a48004ba2b5c000608000670d7f8880b62ebd64005a331b98005e01e414018c3e001c02d201ff60012a0801ce1003cb480bc4bf82c003c08002cf28f054800408dff03000054801e0320b8001a1a8dfc007208001d3080024b04724101920cd7d402160800647db3af080220804bcb00090c800808006cd088694801203fb680046,
  0x80028d029ff480c866fc4c003a2a51a8005607750c001c08006d300be4481e208006c5081a00809008084e30048a0802a08024f705e18c80120214d8000636151c001e633aa00006c311bc005e08003ad850c08833e0282dc0028080232903c5f48224080088306a7ec80c402e2cc00320c76580046080006d080009d0767c500b608018f5031420810c0801bd903508880662954dc001808108f50008dc8042441768000e085864b00002c801208001cf00d858801c08018e522fdd0804408032f9003268802408001f7010a80802e08084a90005dc8012378900007408012bf066a1880300b6e4800ee10e8ac0398026f8402dc0800b2905e25c8006082457b000098800a05edac003608008e907363881100818d6d0001488108080ae0500b1688010d6d2c8000e08121a500091c803c080157f000f5c804208036b9001f0080106b436000840801df50070c88006080074b005a548018,
  0x247fbc002c867b9c00460800ffb2644f8800c080065b004560801e27108c001e8970d8000e066f14000a08002a500d0688006118bcc004418fb0c008e080122300d728802a08001eb02f754801208022bd013fb080089e6540004c01bf7800500306e8001208002dd43f04c80280da8bc001e065e3800266412ac01de080017f08003d700a4d100686a1d80008e080c85700054c802c080051b008be4801e080df4b007cf0801008064f90009f0801a08009f7d5686c804e08a695100002080061823540028371d0c009c080094d268be4807203e1a8003008002ab0219188030081f5dd00007886840ad9a0000634b924000808016cf00268c8024080469d000bfc80040803dc100bc948008080074bac7894803c0800a490dd734801c02427c00680806f2f00091c8006a459a8001e080071f65454480060800df3037390807e62c44c01120440100042,
  0x1a2578000e0394b4002a0801877146198801c7b9a200012080220f0167c480080f54a40010080468d000774803808000ef04dd8c80a839089c000613fc00002808b2f0005a081906300072c802602f1b00060037db0002a05e6640018080c9970036448028a35d5c000e088b513000100807248622402647b47fc05862456e8002c03343000460805a9d0002c480020806a2b01d86080be100000d0800043dac01d001e0c3d08001a174a9400280800175078dd4802008000c708000e301b08d002408a824009a08003e50041e8802408498d300042080060812e4100026480080809d9f005c148046080b687009a08800c080092b01b5a0803c074e680024080001d08001390ca9e1002a080652100024c804808181b10000e4801a067d6800b226094c0020081068d00592482640804d410028048006509e90054c067c180036080008b056764811a0800bcf035408805e,
  0x505f800560809397001f94801c081a0ff000264802660d3a8001e0827c55000154802a09cc88006c028960002208e8a6500006c802407e144001212f030000c4f9548001e080018d025ddc8120080d973000fcc80240800757161e5c8018080127303485480960ec328002c41ace0024a0800b9321e61c80b06bf1f40136058bc00210308a60019a0816ecd0014cc800a08175330001c88038023db800340d9800008a08006f1109fd482186ee154001e0801433001a80802e08003e5004d94803225b3400052094d64002408786470000e4802a08000250800047314e81000e02654c0024218b94000c088ab570000d4802a021b90004c082d21b00016880ae080085d043584801823be0c005c194dbc005a080109100136081d40813f0d000dd882a00800abd00a208812a080043f33477c806629f748006c08097c3007d40802001bd00001c,
  0x579edc00f258f5d0004609d0d4006619b6d8001208035c3001bcc805608011d102de08806008003370a34d88018080019933200880460807fc3003e0480540802ecd00414c80ec1c1b54008e1cbc90011c0ab0f800c4080011b04d0d080020800bcf01121c801c020d3c0026d586d8004208031a900665c803ac426f0035c0800b93186e78806003cd780214080464500da7081f8c6018000140801979002398803a01ca4c0084206274001e0c28e000380825213000410800c04f9d8003a207a74006822bf7c00040803c5b00126c82789774bc001e059ce0005a08052bb00e114809a0800a8100a428800e0804043000cd480240800e170018f4805e0801f85008e3885660801dc513c7fc804e1d77f00024796678001c081638b001b9080022bc0940018021b6c000c0800185098d6480042e02b4000e0801e0b0df3c08064,
  0x88644800600805e2d0039588018a3200800040800e8709c4e0804808008e1a39e90803007b6900002030a34002a7c78a8007e0614bc000694ef70002e080016708001cf0db985009008002e300617480ce01c8b801c208019fd00643c800431353c004a2260b8006a0800443019dc480920514a0000a5952cc002a08000e902f02880740802a9d02e9908036081b99b00173c80c4080226704b2c48024080213504872c80540995040086080397d0005e0813c08005db005b38813a080877f005eb482441a29a400ec021acc0016083e8db0000788018a0f00800060808909005604806c08028bb00ac5c802c1390cc000c08019b1036c4c810eb1f6f80088080003b5a9ee8814008008bf834578825608cc64000201eb68001608001df0340d4803050d00c003c1a53ec00fe0494c80078080232700438881d4078ef001c00800ad9002490801e,
  0x801df500525c81a02beee401549e3b5c0128554204001e08136f10003208064082cf8003203a9e400223360f0001408043cf00777880e4290f80008868019001c80801247001aa0800e1ad72400160837b890003488062088791d00001c80646f2d2400a2bf77c8002003f968002a08144670001348088147bac0198053a9c008c4df68c003c03623c000c080146f02cf248052080042d010fc8821c08001bb080052900ee5100fc01c668012c0307200032080049355d6bc805401dd140006080539f0072e8801297664c01680824163000394808408007790057f4801e0805dd30002b0835208086a7000c3c8024094aac002a0801bef03ccf0805a085c3f30001bc801201bcd800448553b0002402b71800d6442f5c01040803109000a7c805e080166f0926e880240800d4f0028b083a801cce000f008003fd00fc008014,
  0x8006411f85348062236888005e0814927001bcc825e08001850418208096083ff400320800047080004f6cf071005e1e23940024ca48ec00800807f31011e4c802a1ffd38000c080ba290015a080d0032280000e63832c004234c6a0003019418000280ed4b0006e0800a13002fcc80902974040024d53b0c000408001f704b66c804417e6fc005805480402940801e950a3d34840239048002b8080124132e0b08096080100f01b15c80020735e000283d7d30002408009c700c3a880140856749000220802a0800dc701f5f4803a08054410015d8802c0c220000284c1b50000801bee0002a08031910015dc8012087d4170000288018a9ddb8007c08001c1080048101d401002c08046250053188024085c58d0002e080660f166c006c19f9fc000c11ac740078023f8c004e2e1ea8000c080041901400080f0081aa2f0000a08166,
  0x800f470b1ed480400852aff0000fc801a06e4e8004c16f71000680929ccd000020803a0534cc004e08004933b0790806e1c36e4000c6dd69c000a0810b7900169880ba795384013208003d704eab084ce080e327000a4480320452500006053a5c00540676b4001e600800007c048228002c0f46d00382080031d50a6548002548668003408003cb26c7c0800e069b0c001e080010d080063d01ceb9000c0d2230005a08133d3000154801c083b62700009c803c08052c900e91c801808000b50935dc80060803f7d0138f0805c08025310e2dd8801c080201b002640806608016cf0033cc802c093f7c002208027b3002f8881dc05ce60001008250000c80809af7004ab0800408003590b8878805430414000a409edee5000008802a082cbdf00007c8208080a0b50065dc8012080360703f45080ba0963b40006080430f00ad10802408093b500d368802654b0ec0040,
  0x80017b0691e08084098838006637efb40050080fa990055ac80640800449011fdc800e0805f7b01680880160800137080025904dea50026080875901541080288cb980007408864590000b880f4082ef0f00021080ce08596350001fc80d201b77000067cda94004617b5d8001208240cd000edc80020880e6f00005080b808001010180c080240800d8d0309a8800240f3ac01c00801091107cdc802a08002cf0ed420809e0846e4f000154801c0453cc0032080280d0023a880220800dc7001b9c802608000c508001bb014f79000a78ad340014051284001e08001c11b47c0803c0d0a4806160800b9965cea48006085a99b00009080300803aa50010b0801408029ed0111c880c62502ec0106211e300012080009515be2c8032080018508003130300e900341405800008080010f01ddd08046081b0770005648026b1aa48000a339d8c02de0800455052ca880421281ec000604b2c8000606d9840018,
  0xc15764008a08004a90ad9b0827a0801c3d0026dc808a0800511049098824c080a3490009f0801808000b508002d70220810080080010111288080120800a49009cac801e195e20003c080f1ed003ba880340800175033540800c08041f9001b18802608006076244cc805a04049800220327fc00321ccb80007c0800b1501f788806e6bfb24000c080486b024be4808458b964007608001672fca6081b80802e390038908136080010706fb1c807a2d1c1003a8213c800154080064d00547880d8080023b15e178802450ad20000c0876f09000048802004377800040800061094c8080aa20bce4004ccfcef400140830a0d00014c80c408055d9001914800242526000487f5af0001c08235b1000c78807a08008bd007fc4800a08026590366908018080cea5001320804808096fd00a05082a808000c7080011509e201008236eafc00c80809e3300157c807c073fd404a0081a62f0015ac80362973280094,
  0x4d1cc00da0b9578003413d4c00372090382500005480c6064bf000b60813d470000bc807c0c519c012202e0780246589d1401de0884a01000060802a08479ed0000b4800e0f87d0000408004557c5318807808007eb04fe78802c082159b0009e0801c0801565000e88807a0807e710001c480100800e2f00bd0c8014452264009003d294008a40ac68000c08001f7080022d033ce1003008004bd00410080160812931002b1482f4083cc4d00008480240817b91000114802643fb8800580800685021f48802ad0fcec002a080017f032d0080426e1b94009604263000da0cb1d400702051340266080156708789080722f2c2400e20f6ee800063084b40044080066515817c8016038568001e04b6cc000e1e3d3000b201c794005c080586f006f348082081dd6b000150801403a298001208002950064ac801e059de80012,
  0x8006110317908072080214f007c84828006c384003608014bd0019e080362a2454001208000e97d46f0801e0801b651d039480e408033b90005048098081fc19000244804608001b1016e90803008dc3e7000030800611991c0032080056505f9c08004080095f1fafe8804a0409f4008abcac50001c08006fb08007790023b900020812653000a3c8018080ae8f0039a480360844d470004a880160801cf9002094804a08007cd073358801204b41c001015474c0002080002917a6b080ae0386fc04b008032f901d4a480b20800a8b0547b0821847d82000ae0e537c007008035510125948006080006d075af8803232675c00f00800d212355dc811ad7c02000160803983030f24800808068ff0089a480160801d2108f208806010000711a65088054080388f0100b080420ce2d40008080003d08001611bff0500360a3e700028080038b02400080420802f4d048aa4800c0800581023424804808053470002dc801a099e1f10000208022,
  0x67f7e800ba080022355245c802c08154b7000124804608002dd2224b08026dc157c0054019fe4011201b4c8019a3e3d6401c24ce100001e08242cb00032c800601a0f8005a0588dc00100800f0d1a6c4c80360801ddb01c068803c075900008c088943700006880d0033b8801341d9de0012408016a900415881dc08020b9066aa0804008003a10195608020080017b080020b0161e1009424fb88004e080006508000ad02781d00360802dc7002c7080180800f951fc8c080782c0910007e0800251141174809208010850311f08102026614001e76d050002e02292c0006080158f0fa93880120800c830061748056562b9800820333b4004a19a2a00150080c2bd000800805e08009a3129c84800e08004a9018278802e29f97c00549e6634026c088d5c0316080e0f90069608032080228506d37c80100886e19000024802c08169870004e4805a25b4f00030,
  0x23514005a08005fb039c60800c03fd38007408005bf0027a08024080058f3da9a8806c08023ef12dc00809c02ef8800660800d8d077704801e08000df23974080300800419010960808408000a308003f50375290018577eb803340803cb5001140818208016d302164c80c60802d8900f3d08018100000dc67900802e08005d1003654802402e05c00060800bf5001ef080a21b1974003c0800175080017f0440650002080014b01631081e608003d700526c8022089b80004e08000b3072c0c802a08002e744e2f080c6aef414004208034e101f98080200238c0008408001cd040fe88016080003508f69480060e2e00002608bef6f000044802475d2a400cc04fa2c00a021614401d0086bdc500002c8058080002908001cf48c2f500629f0580011a178a54001e0800059080008b1812d1000acc018c0048080a0f3005a54804e113cd0002a238b84002013323400460616b000da08084f100dce481ea,
  0x80001d080006114f2810012080068598598c802408792d7000054803008072f5005e44802002643400900804831003d948072081564d002ef0801c54a4e800260812509002cd483483c424c063a09dab990000188014bbacc0001036e9a0001e0a0d4c0098080d58b00229c8016080025704732880240351c0004a0804531001744802e080051b4ade7080200802e850509b0800aa3f41c001e21d2c0001e0801ac9000bf4802a08000f1b00fd0809c080128f0020e88050134918006008005170046a8801802f6f8001008006d3005538803c96891000600800133569190802c08025bd01463880781ac1f8007e1ea8d40058080875b000c2480980bc32c001ca20e640032326990000a0438fc001e8aa68000c008012310a4100803c023898017a0201cc031a080164f0149e0803a080684d001464806c0800f5300bed4810a0800c7700ce00818a1d0ba4000c,
  0x801393005ea88064080093504590080181008900020080001f080013d0d381140184ebb6000c40809a9d003f4880b6080062f2baa8c80100a392c0054b272ec000c08493c10003b48006,
]

theorem S0 : RSFrame.seg 52999714000000 52999714997480 0x410400000110500114000114141040455451054411554515510511555545155545115555514414411114515104515555454510455554455514455554545551455511545415555555551455515455515555515555555555555555555555554551555555551555555555455555554551555555455555551555551555555555455555555555551555555455555555555555555555555555555555555555555555555555555555555555455555555455555555455555555555555555555555555415555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999713991808 0x0 D0 7557 = true := by decide +kernel

theorem F : RSFrame.finOK 52999714000000 52999715000000 52999714997480 0x410400000110500114000114141040455451054411554515510511555545155545115555514414411114515104515555454510455554455514455554545551455511545415555555551455515455515555515555555555555555555555554551555555551555555555455555554551555555455555551555551555555555455555555555551555555455555555555555555555555555555555555555555555555555555555555555455555555455555555455555555555555555555555555415555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999714 * 1000000 ≤ n → n < 52999715 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999714000000 52999713991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999714 <= b) (hhi : b < 52999715) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999714 52999715 RSData.cov b hb hlo hhi
