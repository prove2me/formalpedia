-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065488
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:38.962187+00:00
-- url     : https://prove2.me/submissions/b364e98d-5ee5-435d-9fba-6be674686b65

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065488. Every even n in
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
  0x6ae86000580800191011df0805408000fb08001b102a529001408000a3020aa080f437669800b019805801a229801400062577a8000e121a0c002e0800071080016704059100185f5020000c485178000e4f01bc0036082855b000080857a0833c3d0000548132083a24d00007880140801af3003700802a080215f004e448016036480007408001250dbf3880180230d800040800ddb003960801e0e070c003e0f98080030193b2800342f5620004e080065b0039cc805c07450400280800df3001d4c80680803bb9012b8c801c080a7d70001bc80420801021070a1080200805b79023b908016055a7c0020066014009c02df14001608d1e000141797c8013c08000250d6800800203a9e400720c96b80064895bf00056cb5e1c004ed07fa8002e08008bf0026dc800e080094f005e308006bd6aac00300800f0d4bcab49616,
  0x882f7f0000f8806c0801d4b0073a0801c135d3800b006e3c8000408008ef00a740801808126a70001508038ad78e008380b6e5000606642300018080014b00e0408012b52d2c002c080a29b00a55c801c08212150008c480aa6a0c78002a0804a23010c3c803608467270000f88070080013d02983880440802fab002930807001cc50000c08130450001f8809e02849c001e08005cb030160803c080214f0006b8803a3b5e54006612c61800f04573380050080004308001af121809000a08002e700d7dc802008000bf080032b015f3502fe0583f802001a97f801b0080048b003998801206ef1400040803037037d1c803c6ea4bc00fe080872f0005a881145623d00076080949700149480080800dd502cf9c80462311f8001e081170d00155480725a745800262b660c00160801a87052a708036080229f01422c8042374220006c0a65a8000808002810800907006659000c,
  0x801b6b00607c8036080e22d00076080060df3cc003c031dbc000a0236b800120801877001d1c80060800d8b00af68800e0cab9400660848f001e408002a105eae88012083e15b000054806e080746b000ad880160801feb02f7cc803887de94003608168970001a0806a080195b0446c4803c0e301c00360f4698000e075374004671c1c0001a08000c12c020c802e080006d52a0d0808a081579700078c802c0800b7b023dbc80940803623000b04844a0819d9b0010c8811a080062b24138c83320808ac1000710800a080020b00717c807a080035b15bcd8801c020370004208000d308001fd09de9d004a08016e10305a88046080031d03a6bc8036080016702cca080061fc254000c0673a4002a2ab808001e03ec3400202dee04003a08050770030188002080e72f00016c80540800d1f0013948018a2a4140010080158f03954c80020800b230318f88022031e9c009208039af0014f0800c,
  0x8019db0055e8801e4edf6c001c07920c00780804f7b000b048018083233b0002dc80120443a000121794cc001e02c880005c33eb580120b351c80168093b3d300002880820800059029bbc800244ee70002801c0e00038081fb3d000070801e0c2d2c0016080040702c08880140804c930024e0801e1061d4001c97817400ae08006a1038fd0803c06751800ba080100f1f13ac811a893cd001ac234c58002e18e60401dc0e24b402560800e59055d888072080871d00051c81463cd1480028080035b006e88800e08001cd03e17c803408039a1000444803c0803707045abc8024080003b04da6c81ce080026900de18801e0800a9f017274804805cf0400080c807400426553480006081656500241c806001e794001e05d9d00012080227f032dec8024080157f00aa9c80580800de74f2bf4808c16aa0404560411d001f2,
  0x8017f3031b9c80020800641002440805408040db0043e88022ad3b74002a08000970800125041281026a76341c0038080127900863c800608000c50e33f0801e0800bfb0c54048034080010f048ccc803277abd800c60800185010c0cc046081bc550004b081f40800ce317ce88839041b67800061c2ff4006a08029e3010d588176080003d080037703d79d00640e589c001a0800281005cc0800a08022670018b48042c793680018080006108001fd04ca29006c087e04900006080300800b0300b04080b60800de53b448481b0080122918236c809c082515d000064801c03eeec001e082dde50003d880500800c2502a6088082019efc004a755a1000340804b130358f88026082f36b000184804608005fb04d3d0804e080079d13caf4801208006230329d080180800377014a6081560803b9b0018cc80ce59bbb801daa97ffc009c080289701e71c83ea0b6f38006c02be8000521f21d4000c0803b7100122480d20816e9b0013e08044,
  0x80d6bd00306c808608004430297b080665466a4007208007550140608054080187f1f66a880ae2d85c4004e03a340001208004690132c4802a15a388002a055c0c0016023ad8001808008dd0e77388048080be15000168806e083e64051408004431ace44806803cd6c01f20801a35006a7081ba08005cf08007bb00426d00e40800ffb0059dc8024080c5db002f64801808937c003e08002390e3360800408a562f000048808608017cb000d9480100800a1f006e04800c0800851023a3c802a080aca9000180802608008710161d480120814669000110801e01fe1c000c408c74009646181000048e86780008a1c6a8005a02cc24003a08000431001d082b40801e6d02fc48810c08000a71a04f081d40800a7f0052c8803235d08c006405c1cc00d4080018d080028d01480d001c080011507730480020802cef003b3880760515dc002a0810f61001ab8805c080da5f004d20800c0800db70010888022,
  0xbf8980024511c800038086c90001e0800ffd08b54c801e08003cb007b9880049169b000241bbc28001e080351702880c8020080cce50001b48064222abc01f2080430f00906081b8067570008a0819cff00121c810601df10027608001d31458fc81d09457e4000a08893030000308054081f1a7000a08803c080064d09db9080420807a11004eb4800608002690099c0800c02c1d800780800dc905a288801408765a90000d0802e7ab9d400061e1f08004a470b3c001e080089f095c788018362048000c4cfe10007c080a21300cf18802003a2c8008a3c467c00ae03b4380006541024015408027b90010bc85c008050710003ac8120080b98300014c8016c527b8001e8d417c005a08001eb080028d035779002a5faad4007e2e9158001a03b044002220ce500060c4e150003c031ba80006236b440018,
  0x8000e5a61574800c080064d088cd4800e336d30002e080020905553c800caf07c4006c083c8b900021c80620389c0021c080ecb9000178819c080089f00f690805c080249b02310880460aecfc015608049730013e082c4081487900118880440800c7304e070802a09352ed00002c801c080d375003f0c80aa8552f000300800745003dd0805408006ad014638807e081088b003754802a055f78008e0814f15000a74804e080a8970001e08030088080000208001674fb014803008019ab00c2d48018942f5c00120800e1d020c388034080b7d3000660800c082e3f90005e880363f95340038080624b00ae14804608004c10044a0800802da70000608215f5000a348060364684006ac985b001040800c5f05d0e882a0080279d0054f881fcaf81b0012e080422f00098c8064080109300213c806608000c705c400800e0801855000f94825e08097d3000b78804008164c30005e8802c080218500097080c00460100004,
  0x29245c000a0cc3d80074080017f015ad0800408001af0c1788800c080330704af108066080006b04da24800808017f51b360480dc6e544c0036080025758d370809c01bcd800ae08033a100177c800608747eb0000f08098080582d001fa0801602850c000808018350034fc800623c3d800047dfc1000500800133113930804203769c0006080e917002c20801e08873c005e080569b01d898831208018670766a4853a0f2010005c2d3b180006080047f00b414800c08086cf001f84801e0807079002768801603b49c00800802969002d7c800ca5f31c004608021e50050b880ba080261500ad3480500874c2300008c80302a4444002a342e20002a0806d3f008c748030080689f002c9c80160801391058e0080240800c3101159880480800059080009505bd890008080156503e12880640807663000cf08048d3f2c000029e68cc0066080032908004d5007ab1014e02334c003812d1ec0130,
  0x8001fd205e2080640ea91800024b2d94000a0803e11011700801a118a3c0066121a000006080a5dd00983c800a0805a6700036080183081f0006e080276b0027dc80dc185dcc021c02b16404d6080163d00138880d0080020b2449f8801419b23000480800223080023300dde100461b1c8c000c081a1b900015c80800809931001b1c800c1f2a9c00100f174c000e02ee08001c08024cb011850808608003a1005cec80d64a8ba800140804031002c90802808014cb17aa80800208023c50080d480280b8ac4001e08003e508005e700a7d1006c0805eaf001788800c05a00000320878ecb0001048046077d30008c08077e9000cf8806c080010d0ac360805e1171bc00380a44a40004080050322d96480120800e6b0ffd9880780800377ca1d18804a0801ec100130c817808020e70077c482960e501802860801e0706f2048092d7d3980006080005902c8e4802290da28000e,
  0xa23cf9000010800a082c72b00078c80440af76c005a080023b2ad00080280800b2305cc1081a6405adc04d808502c01a40800c83006ef4800c100006511f1548032080a8fd001670804c080017f00a668802a27974400aa0b797000240aead59000008804c286f50004a081cf9f0002548010081c5a3001314801808000fb08003b904262500560820a290002c0805808000ef2fabd08044080014b05cf0880b4080035f276fa08004080024108004b10197e900320833e400360801f7500288880160802e97007b84801801d85c00b0a9b51400180800f4f1ebecc8172080194924fc1887d0051fc80022188934002c04fc3c0034080007f08000f10a728d006808001cf080022300d9f5001608006d90d57c8800e02bacc00180501d4004072c8640006080003b328080805008002e700ec6080465a5bbc003273b410006608003b900bfcc801c080d2b30023ac800c8807ac0044199abc002a08000e91f1ff8800c,
  0x826ac7000d3c80b208089cf0030188026232abc001c2f787c007e08012290031988122080120d00212c80420805d05004ba0805808002bd025410803c080011507dc2880240885b2b00015080060805213003bc4800c08030df004f8c805608000d32a09208034084d4a1000258804a080b15b006d34807c066dec00140816361000194803408083ff000564802a0801933003798803c0803941017a9080380800265032560802e0805e2100039c80360801e0b001a58804817e7880072d15f5c001a01b350025208b9b403f0030ab4000a019c98007e43b50400320b54a3700000880060b500c001c08041590091bc8012071430004e080ae49006564802c0c83bc00520801d9f0040f8801808015670308288024695700006c08007bb0cfa9880020964cc0058d5054c0032d25710003c150938000a080002f080015d09729d00e60a7103100000880760842703000294803c0801cb701a34c8002,
  0x802af100a14081bca8049800261803ac00061a09900100777c30003c01dd7803ce08002f5080035b006ee500720395c8008a0800a994d07ec800a080173303c4b080a865cd0000e03fb0c0022c0da358005c08087170039d0803033ceb000044e5e380044acabc00022095a22900000c801a0801ad500f028803a080001d183ad480020807fed00f5f080280800cf1023a00800e3e1bcc00609f0614000a080003d89eef080fe08017ff01fe74800608038d700386880120ba754010608001b104ed6880c008050830005b88032080ed6b0002b48184080bbcf001cd4819e08001152a9ed0805008068ff00095080400800d810077d0801808004ebc950a0802601d61400160818017000108800803e828005a08000a303fa0c8052133980003c1028e8006e09a9c4031e05c210036a03111c0014d4500400280800f29003774801a653ab00072,
  0x8002a1372a80800e051ab400b804e2ac002a0801a35014be08192080085f009f6c8222767b9802b410121000180b6d2000101f1580000c080035906da28800208079b100089c809a054e1001be02520400284051d400625a54e0019c080529d027258808a0a433f500000c801a08299350000e0802a4a82740018080fd850051c4800608095270016308018aa4760005807d07000f2025c04007e0800dc70135b0800a0800377035e44800208014d502edf880c4188f700228080154301086080a4080025900fc9880061d86fc00820a318800f0454ea8008c08000e5c91c1081d40801d5d0027688048ac5c38010c083856f00054081ce0f3bc400c0019914003808006f7c5497c800a037fe0002a08004a3080063d00378d002608000a708000b5097301000c0801c091e200880b40800fd91f7480803a080029506afd4801e08008cb0070b0802c0802c93001a98801c,
  0x33b3c006025cbd400ac12591c005a08004cd0037508012457a34003e0801c990045b0801e08002a101246c80c032e4a40370229bfc006e07abd801c00800fa302875882c608020e30012d480125b5238003c08100f10054708028080028d0077a080140805fd500041880a2081208b00015480040464ac003808904400040c87cc0024080008301bfe48048081bc610002ac805c08015250024d4801208004076ed140803a08053f500738c8120652e0c012208014e303cfe8802e08047b1003b348018a6329c006e2804e000be47714403860800347007eb880b20800dab004dc4802a08003b3021a20806c08005950034688248080049d00fa1880beb7eafc010e18f660004408061f10002f88018080051b232598801008042d3005208800208009f500bd6480240c2174002408c581500004c8010a9fac400c804b104004e19cce8002a4a540c000a,
  0x80025700a65c80140808c5300034480c408002ef031d7c807a08009710034d0800a1a47bc00080800dcd00120480520800f470061f880180233b800060801b3b001b6c80201095f401000807a9f00b22c807e0801ea1071730800e0801693001b7480540800e3544e004817a08978803f672778c002e08e71000260503cc0006081181b000e18801e080086902a16c800608042b50023f080ac2c1a98006602ef14006cd5d344000803cd34018a0800e7100def080420a736400085fa4ac001608067910022b0805c080fb2f004d48803a080034700c9cc800c047c4c001408040df004bec810c10505400a21c543801ec08046a903a9b085240257380016080018d00c3fc80388111bc002a08dac0900002880480611a800126ea71c004e77048800a00803aa900094880480804f87001248804e143154000c0801b370ef8bc80aa292610002a,
  0x80064100c4a0804c100003d0f44b8804808005d50ee638802a090f54001ab53850000485d53800321a4d04000a08004fd813150803c610e480006080042700633c800c08001f7010af48072091f9b7000030800e890974007001de5c01342f23240054085d82300002c83780a3a0c004eace1e8002e08000b5539b1480240800ab500164480720738f0001803b820005c0fdef8001c0800de51cb99081c49cc2c801f8089190700003880e408041ab001990800a04035c001a06627800048c8620003c663a68004e4bf30c00900202a400243159fc003008034550103148024862f5c00301ebea4000608000fb00eeb08020080102b0115d081449ee808030690cc9400a20300e8000a080015108002ab0182f5001207c5c0000c080009d14e5d88054020a0000080952e8100001080a25fcaa4001c,
  0x1a830c0138080e0d7006fbc800a08ec68009c0800095367770802a0857d670001bc8008080741b00053c8034080026b0cdb9c800808002f9004aec80540df9fc00104dbc8c00c679abe0016a12dd9c003452809c000c0800a639b54dc802c0804d65000734804009bf80900000c80120800d0f0492f0808608127f7000f74803a2eb1500008059b000052080107342bf64800c027084003c0823a65000f6c805aadee78011404d0d00384044688006e1392dc003056dd5400d61a010000bc080baf1004358812a206f64012866fc4400f00800097024b3c80d6400428002a4c1364008a4a211000186af1400014114188000608a159700007480220b02380002085a3c001808007610e04ec80d60808477001758801a08017b9001fdc806a0bc460010a79b10c019e0801ce1011e30833c0ba848003c,
  0x729f8c000608013d5069f98807099c8e800120a0bb4002a080382101d010803c080752500b0b8800c080642b0012008110058820001842a010003408000ef02aaf8801e08000e902522480b608002ab03ede0813e0800bdd04bb54820801f73400360802d3b018138806c08001cf186f3080800800e8700f41080d00666f000cc15b9580102080266507cd94802c127f9400540806f1100073c8004304c4401a60811ca50005c0805e03204c00020800e5d001b80804601be7c002608033350024e8802e0800241008ed480180801f8505dce4809808001f700c4cc8082029a180026d3768c005a7d07e8001602295c0014082cff50003ac804808037f30012f48354080011b01071482ac083dbef0003648046080100300e7a880fe0b7eddb0000048028080201103a4dc80a80801145007b0c803c51aeb40030362544000606fcd8002408002696c6ab0806206ccac0090,
  0x828f6100011880540801a21018aa08012030b2c00ca0800c31044838801208709c9000054800208004930d0c40801208039b30017a4804228cd98016c08228ef0000c081a00804c55012400802a0800107080016f00eead000408016af1034f480380800821050a6480460800043036768802a0808baf000e6480440800445065e3c80580d1c3400a402872c003a0801d7b0009608048085f9d700003080da0989bb7000014805a080045d01551880fc06809000640d22b800f20800b2d0122bc812008014e70087ac820e03bfe80074080109d00c8808010110b20000c0803551005a4880e4080371b000780807802e59000fe02327c00ea3dbec000a0425e80000c0810523000168802a085ecc005c080085f0cfe8c808808025bd016b84803c08e5e2900003c801e5a7ff8000217884401b60801073023ed8805a0aa3840046080144d0027d880480f00a800061af7e400180800043080032b07e8dd0014,
  0x39e4c00301a51dc0044080012500f17c8174080161920fe64803c02f674020a0840a35000328801c0360000060080075704ddc0801e081762d00033c80684d720c009422491c00121197a800481edae8003608df3c007e0eaab00012080009d02f3048036026be0003c0804fa90009788008080015d0bc81880c0083c9890004e882285ba5e801900816c2d001a8880621d0abc000a02c25000080800067080025f07d0010030080b2630015208034051e280014718bd0001c080127100c888800c080332b00294080de08009351150a4801a028ed000040e3868002a08b868100002480ea13626004882bfa50004cb588b8002c0503e00054894cc8001008046cf002da8802a0804be300567c804aa82d50004c08d1b27000078803c08006f702a4e083ea0804f8100078c80260800551002e4080300802d9d0006a0800a310bcc0002,
  0x4bc6c008a687210003e088242d000104800c01da8c0010094de2900000c80680837bf100028c806a080a98700028880a208021f5006b9480fc0ce9f4006e080164f0dd48081a4025498000a08039eb00134480b008260c9000bec856a08004ff0574f0815a0802a89003d2c802a08102710028f8803034b228004e2c1264001421529c00522bd5e000120812a51001b24801a080028d06755880120806f0d01987c808a08001df08002f902a171001e080071f01787c8046080007f080010d01e079004408000ef17d14080523f2f64019e09be20005a05e74c001a2837780028080022308002cf0197590030041fb80068360ef8004217e2040036374348001e0b43a4004c080085119d7cc803226aaf0009a080474d019fd4805c080055d6bec3c83d808ae54029a0800199016900801e08001f3016a24804608005f302dd08804208010c90012fc800e093da80046081b52f000084803c,
  0x8139d500024c803608008e10981308030080008b11f0d080ae0800eb100a374800e05c4f800ac080876b002760817a08001eb0ef82c800c958b84071c022a9c007208005c900956880280802f7500064880140806427000440805e06939c00148840d400180464a40012099f9800220815b41000144801405cb7c0006086330000a080a07500c594801408053f301ee2480482105ec005890e9940026080738500026880b808006fd0053b880320a3f3c0076080016f1c8018807808c303d00007881800800dff011268827e08718af0000448016b22cf0001a0811eab00010480a8080085d00d4548114084c66100007c803c08006230289dc83340317ac0012034d40008a080112d2eefb48002247258000c0802d1f0070108076080011908003b304a005005008001990098cc808a0782300036bd9754005a5600b0001e0396f4000a0afe0000601a9640001e,
  0x80183500675c83380b194c002211f610005cc28a08001c08174970004e08056089dd0b00001c804608018df034c98805689289400480d9e5c0166a0abe0025a081812500286c80d003fcb4001208003297840088006080233500a19480247b4bfc000e0800ed100bfd8801c7b3600002004a54000b2085914003e08f832d000020800a0800133080019100c54d001abe557800c00805eb70010e880a260470c001008040b101647c810e1878d8003c0823d9b000d20802c0757e800407e3348005c08ce2df000050846ec54ee401200801bd100d0b4801202d37002100801085004fd08028080005308000a7137fa1000606e7540008089decb00007c804c3c0054003608009a9365340802602dba4001e0b0d380078080013d05d368808a08014710172848040046614001e789e88001a22666400100800683004e6c80500824a4b00098c8004,
  0x786100001c02f3b802540800af30039e080f479e1f8002408622d50000308266080bee50043f4804c08004eb00a9bc810a7cbc98003c080011b12c2008018080033501627080480800139080042d015f41001e1b407c00fa08178030002d080204f99f0003a1d12940018080063d1e5a5480180800935365c4c80060800449008310801e16afdc005a080007106750080300874e0003274cb1c001208002230a48a88090d12c5801f2080079f1ecaac817e0800049080004f071e39027e20ce5400160391b00024079d8800801692b801ea0800269080031d0286bd005021709c00c008000df03244c800c08038dd000454800c469c24000a3f0ab000061b6da40044205bdc00280810237002124805a08370e50001c880320800edb0025f48036110d58003a0801f5109d65c80360801b250bfda8808659a9a4005e2b36200056092a22f00002c80461486680192,
  0x8008410089ec804c694f8c0038b3814400960803cc7001c188004080055d002be080320775cc004608001b121891081f408003a107d8a8804c08001a300eeb0803cd0efd80044080023b080028300ad31000c080148d04907880b423e07000b20802d1f0045cc80020a2d48001008003770072d8800e058a44005e2ce71000a401f8b800d2080438d02497485141326cc015e0801f7505c8408024061c78001e08035d5001394800605a7700018084b000016080009703fa5c801e04af880086083481700045480780809a4f005df48004058314001408116dd00023c803c080f4250009bc800a02ade0005408000ad0800577014b09005a080d4590009fc800c30d53c004a08031090251a8811e0801885049404800e0dfb8000240fd5580030080044f00cef8803a7c18d4002c0802e970006ac807608005a70bd4e0800c080631700cf4880a47843c00048893c300018,
  0x806bdb000a308310080033508003d7013ad1010a01ccc40100080d48300204c8030150abc0024085e9c005a3de30000b608036f7002f44803608139f100081880549ace80003608023e309f19c805808000ef027984801e08008e902a918800203856c0088080099b1540d48024ada27c009e03c3d002080ae180016a0800f4d002b6c800408009d9c622d4800e08004a31b2758806a06c1d40036080029301bb888080045bc800040291c0002c08001331665c8813c784ad0007808022e110818080a4080a469002de880460587ac04080953940002088058002e0800529343524801407967c000a08007ed008d00800e080021d1fecc4800c0822ac30000ac800a14a378001a080a3fd0017fc802a5ad810001645be8c01580b6d040054baec8c006601f5a001206ea52000b45f9878001007cd28000e080319f001abc80f0,
  0x5766c02a208011c3004820804608080bd003dd481ce080203302581880ce38e294001c161c1c005c1c819400183c1d840058080dbaf0006b481d408000a708001a50e26bd00e416e21c007e0831b31000060808a080009d080065b02e7c5003008001c9bfc304803e08f0de1000010801e080047f612af4801c0800a7f83340c803e08000c508004eb03ddc1001208000670800151054efd005401b33400b4050cfc00061108000018081b9910003108054562af8060a0800ffd00597c800e43bf380016080003d1e1a04800203bae80052080017f15e4b480067b41e80050080029301c6d88078080060d2eda888066080358d0177ec803008153af00044c810e0bb6c00012c80da400340fb0f400480800593003984801e08003378ccf2880420803afd00306c807a7f7a100034c990a8002a1175ac0132030cf0006208000c5129c7c806601ff4001300801d95006ba0803008005b300ab008038,
  0x8000bf03770480d218a2f0009008038dd00579080f2080015b1c541c80de04bcb0006009dcf0000608001f701f76c804008035e7009b04801e080bc23001ea88036080655300563480300800cfb0013748026080da71004a3080220223ec02001b6c2c050a080d577004c58801c069fc0001e0800a9f02b884810a0b7cb000289ffde0002c080059501ce8880280800151065d78800c322920005a8cb83c00180818c0100135c819ac8ca980042080146b030db4802201e600000e08001b7080035901828d001c080118102c7cc8020080667d000b3c80b206c3180020030b08004c08002ab0bc8b08002080c98900067c80780800e710200e48012083c0cb0000e880340d2e10000c05f95800120256d4003e085422d000088802e0889c0900009c802a08001a308001af083b09005a1b851400780805e45000fb4801232fb800018080074b04f1708026704c84002a048b9000a6,
  0x80085f03b4e4810a0800cfb001498816c09459a500003080e6035054006060b48c0064349524003808005ab319fac8022716aa800140c46000006080201d003d04803a080006104b180803808bd50002808000c5080018d04cd410044216958010e19d7f40010090c0a9000024807408003730148b4804c080af8b0008ac809679ce3000d208011ab0317f4838c0c12a4006a0800f6b038640801a46c24c00940801d3900420c80020800fd1020620803c0427e8003605cc540004779c7c005004f69c0082c640b0002c38b0e8002a03e0740024084c4e900008c800a0801247258f788020080b105006238800c0804f910003508004080052714ddc880180803605001578803e38d85c0114080009745b0b4807208007c3008fb08004080226701cc38837e0800e9500f0fc804408025e10038cc80720888400018080050b01bb3080de027b3c000ca2a21c0034,
  0x8006fb0121708006028bf4005a08015050d29b080c0230e30001c08c9d2b0000788012080065b00f1ec80387d9e0400180619dc002e73f30800ba080003b046a64801407097c01482bce6c002a2565480014080309500113080b208004a30800557006e95005009de1400f608003cb029b0081f004b96000207041a001ec0800ce5001be8804e085d9310000ac811a0800593003ba8802e0810bd700461480b40659dc003c40581c003e063080000a08004a906384c80300578dc00a22c95380012032b2c00543b5854006808004b100cbbc805e08006c56d4af08030080614b000e10800e0d7f5c013208025f90005f080049580c800260803b2100056c800a080e507003e8880aa0805f57025664801c08002950232bc80aa01ec5801ea08b837500003c8294380874005c08000bf04e2fc804c083205700086480020815797001798804e03e8ac00a0,
  0x80391d035298801a1c68040004080031d5a3ccc809208029ab00dd78803c088ed3b000070801c08000ad08000fb03f739001408652b50001f08030080025f02e270804804ef80001c03fc78008a0804f2d000d8c80ec08007cd0f31e4801008004b1249dd48090080092b04805480440801297011eac804208017410e98108070080503f008430858e080a72300126c82b8080110502a78c807a049750001c08e278003e080046315bbfc80180800bb90024c4804c08001eb2f0d3c805a0802b31047b8080020803d0d000874802a08410ed0002c8801c267e70000c0804e2b02251880540800851832fb08024062b680044080050948d2a0802a3c031c00126512c8003008221b1000208801c080759100033080021d95ac001808b33db00004c80180a5afc00162e0a4001340eb6a8050e080585b00aaac828208009eb89a138804e0b6ba4000c03bd9c0012080496d0157e0801a08016f9290ddc801e08003370215508060,
  0x57a52c04ce08142370001008010029220001e070a9400120818c890001808072202b6c00441ec4cc0022080241907a01081fa19af8c007c091ddc00b445390c000ebd0b6000de7bf2b400ac08002ab92235c802a08062a50002e88026081efcb00022c80160802dd3032e80801a080774b00ef24805a08001c90a4c68803c08b2e0003c043288008a0892b40028082b2650002f4802a080015b34ef90807a080684b002014801008021e500f8c481d602ecf0034008006df0195f0800c046ae80038080443b0055d8819608261f700108c8056080658f004010804805dbc000825ef92c03480800943004b9c8006081680d0006608032456d6c0016080060dbd4a70801401cef8000c080d745000130800c08000b5016b5880180807c6701052880a208011d102c36c80d2080014b00c760807c35cad801860800ab500680481fa08f40801a40c18e0001c,
  0x455f80010080024b108ac8800e080540d03362c801c0802a6b006aa4801e3bc29800963b6c9401c4080007f080008b4b726501c80832b030006d4800607f5b800600802665004088800a01b06c00540801c4b00bd3c80188da9a400748d8d34003a08000a701c7d080300800b470908d080180854a1b0002a08038782ad0012408002e34c9998808a037b54002a080069d12af8082a8080048b1801d082402c8f70002806e76000380813c7b0001708064019ea8001808093a7000558803c0e6b8000cc07a1a800c0080013d3fc8b880500807f310026388046081834016208415f3000108803e0a434400e40846e890000a4800cb1295c009a03e838002c08013270251f0800a0ee0a4001a060f98001c240c3000440d716800fa7abfd4005a0804643013920807a05edfc001c01ec6c004a080052916dfe08196080015d0bbfbc802c,
  0x812cf10004448038080f9a90011d4801006dc2c005016727c00700d38fc017cd0bdac00c047c104003a03c10800060800acf0051e48042068f5800920808b0d0008d480a21d26000286089d24038a08b320000e080240b000cac802e0a1b68004a0800a310e373480060802395004dc88010825078003c86c6d000080802f0b027be080247a1c98004008002ab02e7888060080405d000978804408024dd0104b0803008282f700073080280800e170041a0800c0801d1b09ebf880020801a2301ea548042080277300424080760817bd900087c8060b70894001a081b09d0006e080041995a800ec08000e5080010118bf0100ae08278b30001fc81a408238fd0000ec8324879194021608194f5000968803408001f30800269007681000608005151c7eec800e086c355000058805e5d3f8400f00802c3500270c800c08021c70060548030080b1a900090c8068033c0400100802ac50045cc800e,
  0x8006d9007c68801408005b3009b3080480612e00042047b1c011a2862680094080002f095880812208000530800071485e050250323fdc010a2a9ea802822b870c01723b24a0003c08005fb45fee8801408002f942c700803008003b91346e0802a0800e5d02470c80041b93cc002c02b21c005208030370007088044025f40002802ba10000206f2fc000497d244002608073df003b4880dc06f7e00030080002508001e70ac80100440803cb50010d880420b34c400824c1eb0003cb314c8000e03ca9c008e080038b2b494080a2224f940026083a303000190813077355000c20803259070dbc84e4080502900684c804a0800fa1001ab080a6080166f00e664805a03f570000274b2bc0052080075500f018802c08036ad040850800a06996c00020800061080008302fc39001c0800101080076d00eb21001a084c7db000274800a0800d8d0019088038080041b00d1d8803a,
  0x79868007e0800b0300598c80a00800463015a5c8026083d2d70004d08010080049d0fae90804a0801a3505528c8016082d81700015080600800a1f004a1080480801c3d0708c08006105534000e120d780070220848013a07422401ba0807edf0002d0803c081d4cb000258808c03bec0002205001c001e0987c001b202a2cc00de0800139080018d0233210390936500001e04717c002e8af7980042080152902a624809e0800d551f7df88034080122b2f604080121be54400120dad1800500803551029b588016090aa85000024804208000ad044dd88038080082909bb58805808a625b000018801424b6e00016024f0c00420800ac106a3b0801467b21800524c54bc002a1a81100024083e6650000788036080a5dd0002dc807808005ad0800709005545008a2a38b8013e5a7d6400120809725001b78802a0801ecb0816b480027432a0001008004a3043a408054,
  0x8220af0001748066080ef6b0005e880ba270e34021e08063f500042880c628f474007c08011ab00c09c802c08000c708003ad05bab50034b1dd340080604c240070042c0c00660800bc316e28880060227ac0042080dded007608801a09b7a5300001480b808044a10332c4813e080d1d5004068803824b398007204d34400066b8288028e01edcc004c08084650032f48038437aa4006a68d6c00044415ee8008e08043f100210c804408011c5006d34804c0803491010b0c809c080149f04f70483320821a67000b2080463aa3dc004808003f10800641006e6500860bb438003003e9c80210cc3e6800120806e0300a814804c1a5434000e08035c300af6080224fb354003208022ed00cc288010041958000208aa3d7000064809a14c6a000500805107002d40801008022a3056220805a2d210c00f2080277f0daf688472080455301d6dc80f87f7404001e,
  0x3a6c20003808429770000b08006080022d055154804e4919780016c4d7cc00c8083b2990000648030175684012656962000c4080403f004bd880240ce610006c0800d2107b018805677145401d8020544002015e6d400600274240006080a5d3000a90804c03b538003008002d7080040f01cf09001a02d91c006c038bfc001208008e14a373880b208006bb00330c801a0b6b90004673b33c018208000a308002870481c1024c0809d0100252880b8025d58010a0334cc0034080035900558c800c021294002a08054f7018870801e0800c6d0c11ac803c0676a400261b7af000342a04c8008a61f734007a0801efd008ba0831608008ef0051e480b008002dd044cb480660800b2d01f688801e080308500094480820813561002cb8805c561eb0000a156e4c0008023e54005808016f901f98c80182d1524000e030350005e,
  0x89f505000028805e6f39b401862e728001520a7e94013608043af000b70803208010914bfac482be080817d001b1081f8427420009a06411c00b00800119080086900e5b500045bec84003e3bb3a80012080158f2206cc8034080603701b84c801e0c38400006024414003c0800cf70025bc802c4adfc40042078460003c0805563002558812a080089b02d15c80de11e608017c08176e30000a081f6080634300042c81a405de4c00300800f5b06f8c480323374a80034080cf61008880804408006f100cf5880acc0b2e00020106ae000046b7fa8004808033b90056b8803c93aad0000e0199e400540803f67000cf4803c0fea5c0022080416b000c90818c093b8801b2039994000c08025f9004cac802208211870001c8800c0826f0b0005a080b63cf094004208011a10518308018080149f0014c08034031e78020c0800e6b322ac08190,
  0x547f40012218f08000604cb040012080051700f9b880c4080032b00d710802a0800e59002a6c800c07fdc4008a0801169002490802ad561bc00261319b0005808002c50156c0802aabd68c002cd5e20c003a08000d3080048b015a2100c0081a68100036080ce9695240076082be790000d880aa087d38700005c85e008006790162cc803e31d6f8006a0812afd00012c800e08010f3000fb8803604538c0018d7e5ac00780a89f400660801ead00c7c080283f25b0002cd0aa3800a60a96f8300000c80083497ec00060800cb3001a3080667406440058497f7c00185d1eb4003007766400122800003d51080802c0800c770872d8800a169f14003015f5f400ae28d358002402b2f00032046c940058080caed0001d4803805fee40076088207b0000608012080080f5ed10c806e021f20001627dfd40116,
  0x80095f711510803608023d50394bc801e8e90c8009e1222b400c011020400b42efad4007e0549e800280809f3b00bbf880120a3d24700000c8020b02e1c00b2080413f001dd080840802479039dc88012080f8cb0007a4803203d280006a0517bc006c01b024015008000ef01fb9c820a080468b00636083b037d3c0004208004cf00c9f48036080016105de5080220801c8b060a5c800e05ee1000160800af30c21e48068081eb5d000724800a76eba0007a055e7401cc081de8d000b7c80260800727005228806a0803b230079448014080089f096b148018083d52300019c8018080ae9b00054480600345ec004218d948002208015250073748060594594006803f4cc004c04cb2400680bc0731000004802201a628001e0800e9b4b180c832c08098290009dc800447022c005408015c505e8cc80480a93c9900000c84320800083041df0815eb29da40084,
  0x8028ed009c54800e08014d52f86a0808a0238640016b5c620001a026df40018ade30c00580800fd10405cc80c6080926b00924080260801529003af480460804a450025688006090d2c001a1105a800963e67dc06101fffbc01be08005f3072aa0802403179800280b0ef8001e08d17400560800a97009e20809662aebc000407a5d400ba080d18002a0dbe4c001ebbc2a8002008121d500017880180873445000088802e0805cd100c44480081fada400300800565046ce480641988f400a801e804002a019c80001401ac98001808003fd2e9b3880be080077303e67c806036791400480807c930006e481b8080a283000574801208030c700147880120800067080009510b395002e0800cb3106c688026080033d00450485880803095000cac80700800ab50352148002081d85700015880160801a6920b3148062080bd6b0067d8808a10000119f8134800a,
  0x8043930014648014099404b000014801e08001f70cc6c880300800b3f0041f88070089bf51000078806c08595c30000608020088de3f0000a080480802285002db0800c08002770163a8807e0b638c008e71b7a0079408170350010e880344321b0001aba9f8c00186d0d14007e0819b730005508066080086906538480642b296c0056065f30001e080007108000b3032b1d000c080d6d90006f48022647598000608000c50206348002057d4800280aba98006008006ad003a68801a1f0d54002402b5ac00ac02208c001e08033a3000648800876ed2800900a6472500000880880800047034e18805401b2400030081284d0008a0802455d8f80014080d51f0001d0800495bf38090e081257d0001548016081e445000360804260d62c000c08009256b7204806880b68400180800e5900b68c8006083e5ff000148802e6734dc00020813c9300284880d05afe88001e,
  0x81f609000858804a080096b0939ac8084080d0ab0008748010080402101746c814c0800427004b1c804201e77000f4080f7b10002b881b804091805bc08000890403808012093d3f900000c80ba09c0955000018802c08027b300b530800c100002f08000710dbf89005e0800eb9023f0480081646b4002e18bd300018080244100e9a08056ac3cc40016080163d073fc88002080d4930010e4800c62ee4c00466c97e000060359940072087631b000030801e0801c271b870c803208000c108004c7037431006c08325db00027880460800d8d1a1d7480b00808e1500a79c80a00800199080026501d3f5008c0baecc00400230ac029a11acc0005c06b698001608310c7000054803e056c6000120800e1d2c51a4801608046d30006308054080884300e298808c081258d000c50844e080013d2df1a480e408055b100f8dc810a89b0180006135c04003408027b9008664800c08008210077ac80960800191020a6080385d81d0000a,
  0x863eb30001bc8050080083f001c1c80822a2d78000808000a708002331a4849000449af10008c08020110a70c8804242127400280800ed103000c8054080019109ffcc803c080aa830015fc800e08001f7009878813608181a90003e480200807dbd0012d4808a565dc800060800125023f0c800a080206900196880360241ec00fe0800e4b001640802a210c1c00b20231a8002008003f5009c28807e080c7ff0067fc82380801591004c748042080016f28ef188050080295d006c5885c8063018001a080089f11c3448004080f0a900027c802608028f7052f6080f008000c17154c0801c08015d701786880360802065000a2c80360864733000030803808277f300044080ae0bc86c002a08034550610d08022080072701c254801208009230e8d88800c08057d102ce508030080510b014df080960800b23261e1c80260800e71002c38801201a87c00340802c0f00210c80540802fd1000aec80325bd3e0001c08001d303ade8800c08172f10002108054,
  0x8571f400540800047080edc802e15dce00066054b94005603e6c800482a37580072327e840010100003b1cf32c8030080438d01dd0c8020082f5e100008c8048035cec001601e19800306f2bf80026084834f0001f48046080078d0378c080680806b750027508180076f10071e1d98a40002083792d0005b08052080049d6ac4dc80620813c39000148801e097d08300001c80460806e9f003f008026063254001808009fd35952480308dba64002a0800aab67781080460597e400240805387000e4c804e0821b5f001260805a0804a1d000a7480787a66f4003c08004272f57ac803648eb38003c08000290800101238e610030022b00001e0801cc9024cfc80140801d7100274c8034080783d000d4480200753f40046080009d02c988804e034e3c003808011630340ac808408ccd9f00006480de0a175df0000088120020a0802080802ff5057fa883a2027bdc000c,
  0x6de3800220801ec1001ac48074209a4c000608003f1008b10805408091db0003c8805e337af400b00805035005a4c803a0802a01003e28806011d0d801b809d1641000008812601eefc01d804268403b001d24c00847b7dd4003c027d1c000a08010790017e88020080010d027398804204f79c000a080015106186080421607940038067e9400164764c0001eae91bc00780385ec00080814369003854800a0803ee1003ed080aa082badb00044c80400800aa924f0fc80320801aff02a3b8807c08000470474c0802c08011ab1f34f8800608002dd08007db0054d50040080bfdd009b34816a0804945000cc880240be3c0001c080011515d78880507980e800520800029080011b263d9d00840a27a400320804d9b00daf8819c08005d5012c6083b4082a1370001c88300464da8000208b124001c200000d1dcc34802c08079c900466c801e06509800280800b1ba4e968801a,
  0x800ac10b3fc4802608042c5001be08004138d08008cae578000100800d791c68608048080010d18f150800c0881b80008081370b0002a8800a0849ab30000b4808c080187d011c748264082f9d50000d481f208004e1005050800c08000c7080022d01d279004c917160003221d55c0072a6dca8031e09069c1000014809608018c107f67080180801b41012140802208403c009c0807ead00096c808a0580b000240431b800660d3fa4006c95b494005409876c003e080061102b4e080242f8f7800284b3b880012080038f7c7bd4809608007d302ac4880ccd3e12000c04cef60001201fa64001e080388f0048c08008080d199000f50800a08008bd0043bc801814cacc0018080894500f23480180803a2b0004bc80124be9e8000e1207ac003a0800a310020b8802a08168c5000264800e4a09f8004008071fb008838809c09561000563060bc001e,
  0x9c771100000c801e02bc0800060806241000e4c801208001bb05daf88066081473d00021c802a08034910020888024057f00000c0801acf000f7880b4080002f08000970bdd81001808000fb01971081ac084b84500003880fc01b200047a1a9f3c0016080377f010f208042080f8ef00054c8096133b900024080227f001b488006080001f080004f187b6d001e080003513d760801408003710047688058063d38000ecb6c8c002e080269f0d7a90802c080011b5eb9288010091660f000018812c1b1080001e0267cc0036578388003e07075c005e0802363017a60801a0b882c001c0dc83c002008001b718442c801c28c944054e080048156bb2081d80800ad901f71080a2180000bc6bafc800e08049ab0010f080de080134317884c807002dfe4004406de34000c08011c3003de4806a275400003806bef0002234386c0110023bf4002a3732b8005a5b9ed4001c,
  0x8000f174b02c800208015c10150f8800a0805e8b0003cc80780819e2f0001bc803608026c9000cd88060080026b13ac5880260a7194001c08006d901b24c800c080fcb5000bdc8026b87a40002a08024f701bb3c8070c45bac00b4086ac2700002480800386fc00306c1b64001208326cf000220800c080028d0876b8803a086124000c080018d15f324805408d90c009605d708000e0801b3b003a6c8022080b98d00082880023476e4000a080059f26f310801a08016390032b48084080152b00db7c810c14373c01340a54dc020a080360700352080462238b40350081d13d000b6c80c00e101400520eaed0001208082c001808219b50004a4801e83b380003692790c002001aaf401ec04dd2c00c00832c5100028480425b1788001230a51c000601dd28000408001b1013bc08032792574008808008e916bc9c8012080241901e0a8802a,
  0x8008c3008730804208050b7027ef48038091f67100002c80884f23240012033a08021e080a17d0017fc80301ed75c0078080510b001d2c817e12066001ac08000a7080015b016c790048096f280018080918003a0800f4f009bac800266ea10005e080120d000e64807808026690a94dc8042ac4820004a97ec1402d40804e8b0028ec8038042ebc007027450c00120d2030000e0804f1901cab480241d14e4005e08006f100fd50819a2b2c4c01f221ab3800ae080d463000c64801c980cdc000602b2a800420800a13ae1674806808714650000948052d0ff2000120807e7d005cdc802a08053fb0016f88050583b58001c3cff3000560818431002294806408000e30800167072fcd00f8080268100bc5480ba0888e1d0000388018037a3804ae080124700297c831a08000490800065051719001c3ba30000600801297007740802c1ba29800305912080016,
  0x80224b04064c809a0800455013098823c0800b510149c08076194ab40078080826f001224800c08000650e295c803608065530002a081b202f09c012a0e887802f00804f8500416880340802777000ea0802605a1840012083f875000550801e1732ac000408001af010e24802408000a73020dc80b69a24d8004c0199e000185ad950001a029c6c004008003a9749a24807e0800c5b001380805a028b240020b4d00c003c080013920ecac80480805fe300ec0c802a080605f000a308022080194900938480d20801645001b78809c0800593005fd0862a08008412546ac80140800e8f060a848078080122b17e29480420488e000605dcc20004c04c8d8003008229cd0002b8806e0801d0900104c801e870bf000240aa1df3000008800608047ed0003ac801808013d500347c8024866744007808834c001c08009eb1b3da480b60800f4d0122f0801808003fd00fc4080100800139023be08048,
  0x80022d00e110800a080075702541c80080800c0b33cd5480181fabfc000a1f7b98001a7e7d2c00465305980012080fa07004f1481b8080b65f00822481e003d634007203eef001b605c9cc013e08000c522e3e880046d8180000204d654003a096d6410000188066080276b001d0480ba9d41a8002c0d1b10028838cea0005a080e14f000124804c0819d590005f4805408008150513cc800c08024c500090c806c08005d1005bbc800c07122c00327eda00000a081708f001164809208001cd080043f017bd9001c0804e530131108024231a0800307df7d8011408004490054c081949cf5f8022e0819c5b000244805402432c011217e290003e08007550084bc801e08019db006a188048080036d728b8880240873871000020804004f4a0000611af3c004801ce6c000e08001010b0e48804c0806efb001590807208003b9018714802418798c00bc,
  0x55c5e8004c02a2d000180482a0001215570c006610000297b0f308006080041b01aeec80b669278800cc62d3a000d60818b570002f4807a0815f7f002a80842c11a6b8001008008a57a5608801207179c002a2bf9b0006e0800d2b06dd74807808014a107618c805a89101001440602f8019e05669c004608016f90771c0801210acac00620800fa30416c8804608055b703084c800619704000260803761000df480881a2074000e080082302637880660800b5d02c35c806a080082910dad880480800d8b645978801a0800fd9002354801005d2c40018080239504acc48048080160f001554801208aa81300006080840802f29002d7880086d6178019607467c02d616e810021008003f50800595003f310056080264b00112c80dc080157d00bcf4805608000fb01f7c0803a08002b306c6cc80060f54c0003209265cb00001c804c28088400441d3b7c0036,
  0x3ccac8003c026b50011c08009eb0241d88016068e5c002a977928015005da3800fe0258d40370d47d8c0026080020908aa70804e08004190038e480548ce85c000a080068300c048801a082c99900010c8064080139f00a9a48006030690006203aa6c00a208000b50311188046080f1550009848042712488005a08002810800463005eed006603f198020008282e5000ea883820801a2d11a0cc8008080071f0080d4802a0801ec7005510801602e2240042080032994f020801e3e736c004e08000d3080016f053c5900385b815800042edd90000e08088430022ac801006ee14004a0800d87004340804608005c91aa9e480323b4cd00052080556700045c81fa080127304dff8804603bfc400260927d4b00002080c426a978002c080006508001910775010004080b303000198801a0809f7300df04808208006fb2517c0800e0fbe54030c08002cf1a1a7c80ca0800745013ed88008,
  0x80b7050050f48008080f4df00017c80182463ec0006114220005a206b4c00364cbb80001eb9458c0018082dc8b00021480a008092c30006b480060801afb009f48808c0805d310003508006a7cca4000a080134307413080500800e2f004f1080345d1c9800c00824cd70001c8801e0834f1300006c80080804f6d02f12c844a08008db06ebb8809426f1000020080009d022c40802808000ad8939108014872558001c084bcef000030805402bb78002405efe000c808010690031908010b4c9f0005008f4d87000010802808018c10a9f8080e6080275f00121c834202935000480806fbf0163a080fc1158580048c520e80046080136915933c8042080025f005f28801208001f708004c100e46d000208005e7245c208034082d94100022880120671c4002a0804307017d0080240800a61008e68806e30b8b400c425ad84010208335210005108104249a580064d6f680000c,
  0x80215b0304f880800883f7b000038800c6ef1e000280804a810011d0803c7708f8000e7483fc001208004bd24824880c439baf001a60800c950048948078080005908000a703c76d05ee08042e3018118801639d9ec001e08016af113910802c876028006a4c1ae400120803307082a40800208001190238ac8018156f74001008185b10014dc807808003c721d5cc802a0853e25000228800608017bf0018b4807a0801a2d002558801c084863d000090805a0812a850013d4801803354c0014080538300340480820f80a000320802fed06aa0c801008024a100090c800c0800bc3002ae48030081fedf000e648048080008b080017b47fbbd00440801fd3023a4c804c08034630010ec813201aa9000d41711d800280812173000498808c0800f47008a4080280808663012db0815c0802737001248827601c41c011c17e264001e08007f7002368836c084080003a08000255bc7948036271f20000215712c0058,
  0x81129900039c802608035e70047c88006c893d400460204f000320e4074001e028ab00078080076db7bd408024080042dce1f8880185e9c480084080001f08002571c4e4100460806011001824800e325cb80012085cddf000044800a081d1fb000a20801a0800e2700151c8036080002f06b2c0804c11f568003601a63400080800409d7d2148058064d640042080158f07477880720810673004aac80064730e800560801f85002a94808408a315700003480a801983401860bd3f800340bc8500032d3800400100800dbd3aa664878e08a3f790000b0801c18bc580008029cd80004080015d040aa0801a19a0a4002808030df00054c80741336dc003c0b80d17000004802e0fe6a0003c080008b01a748801212b3dc000c0803bb703ff84801808aab990000248030080080530f984802a066d0800380800be1497f7881080805873000908803a0804b13006eac804e,
  0x350e0001608375530001a48090020e74019e2657b8031845175800c208019b10022dc8126db9308002803ba48003608001cf77ba7c80021a83b800100802da108cb6880861333ac005a01c7f80114080048b201a7080d208001010a648c806c080c6230003a4801002ac3c00060805f330007f8803e02c46400dc07fc5c00420820195000ab080240801933079f9880180a30f800d80800fa30063a8801a020abc00e80801b6b0012e4826006e44c01900803865020544813a058db0000439c0a8005418db0000740618e800460806971002c6480140804165000824804070b744002a0802e25000ed0800e2735b4000a0801c4f0031e0800c0859689000078800e3ce7dc00ae1bbb30001e0da524000c080012504ce148034518ba4001a08f2c990000208016080021d1e5ab481fe0803af3059bc88014082f9e300005086ee,
  0x8001af00f968804c0801693002be080f22d9b3c0004d97d9c0006064a280002081d56700049480161cae38003c23394000300802ec10092a0800208100730000ec8018a047ec0010080669500282c80a82c331c002a0802fb300d5d8806208068bd00163c802808003290080f4809820729c001208078ad014a8080fc01a618028ea772bc00ca080004926f9588002080db85001214838a0801b830c604080f0080158301cb20800a5306f400180801cc901cca4802a0800649366df88006080010d3c5eec809008005ab100ac48006033090006e44a994005e08003c7044418802491947000360810567001df480ae042318007ea223f4001a0e02b8003c080033d080044f00d0c1001208010a5372344809a034c08011a433224001a0800611022100800a7dbe3c008405cdfc013208008ad959280802008023270008c080180803afd015e30800608f13190000648012,
  0x8124070003488014a5edd0008216227c002608002810290c0802e08002a500750c80087348cc000aca1040006628b894006208000c72d3c70808808009fd0310e0801e2efe9c003887810400420800a130063b080160800a7b002ff480240806ff5001c8c807a0801655001a1881e408023ef02754083f00806d7b00042081fa08028d90012bc80403157d400065c016000ea12615c00083f5b2400dc092c21100003c8012081c771000420803c03c5580014b048800022045c0c00d403e9fc0012028930004e3df70c00480800fa1010f24800a08077ef001bf08042082693900033c805c08000d3194dbc8058081b7c00060804d0503e448803c0b8bc000260800bc3313654801e14afe800460aa5e5b00000c80560803a4b000700804c096c70300001882ea26be5c0430094b7a100000c80e60801e17018e08802e0801a3f02bb3c80480800f070133bc8002,
  0x63f48000060835b990000b4801808008bf028464806008041b7000834802c022f340012124a18000608fb22700004c803c0801c9900318480b4080100312097c8006080285b0265908036052dfc00ea2e73b00048066ac0001e08005db0043dc8006ca0288000a080642100030c803602d64800b408006d30b34f080441e90080034080ef71000ae080900800eb700e7008074a6278800420f0cbc02342b511c00d29db2980064080637701a4c080ba0800a390051cc805c082496b0001fc800a121680002a08026ef00dc2c80269e596000421e8c54001608007b5010d10805a0883c2700003c8044bccecc00280ff144006e08005fb12bac880426c12740072186fe000280f2f10004a08061cd00b3b485c80801b910058bc800255ae7800060860be300026c800c3b566c01c8080103f3e9e9c812c08002f9033b2c802e89f2800024,
  0x807faf0059cc801e08017a5005548804e2cb38400ae08006b9007a50805e096ec7300000c80140801231003a7c800c02d08c00169b54e8003208a51400160807bfd000d0880060809ef900d584800808a4f4001008024b5000ad480180890b1700009c81140e178c009208006fd010720817229034c0398080002f05440c81c20327080108080210d003f38804c0807f3d0001e0800c0803259002ef880021abe140006080c2b300020880522384f4009608012231108f8800c33cf30002c526708001812e948002a0803607048fd48060be738c002208c45f500003080da080c2bd00016c807008005ad00b4cc801808000df0170dc8014080efdb000d9c80401606440038c73f3c001008000ef0121a480b401e3cc00a8080179b000f54802048cd6403ac183384001208001b1080050301c44104f208249f100015c802a08006add9af5880d408004e10800527009e610046080a71500039c802a,
  0x34df400060801aff0009488018397c3800a2088ee7d00005480060326b8000c080e0f3000c0080380814b01001fd0804608000b504afdc813a05945000a28763dc0010088937b00003c8014080079d00265c808e083cde50000a8809c0843c87000330817c31ca3804fcbbaf400024080095f004b78806291e73c00720800371018c50801c30c16800d4094702300001080280807a7d00a4a0801e043c2c0026080059990f5d8800c080022d008b00804c0803481033d98800208000ad080015b0208dd011808000250800043159a15005a08000a708000bf088681002a08408400320800925034d68800a19769400aa2fcb60000a686a0c001208126590006188014080e08f00050080785c35f0002a08034f102c44c80940823bf100065480203ddf8400426567d0011e0f2c64015c08014bd04a16c80f0b38bb4003e08006fbbc428081c0128d0002d00800551029760805c08f5b610000588012,
  0x46f03c001ed2f1b8008e0803a4b0020c4804e080026b00645083740a3ee710000088006080089b0046b4803a4543f800860800115080017f08372d002e10c2c000240800be13a0fc8807410bc10002817e4400030080085d00de60809008298750009c08020080872f011480801008001eb008160800802c2700006818b3c012a08003cbacf590803808001b7009580803408016f9039828809608010a51d22848030a5117c0038bf5864003a080049d15cca8800c5d1d70004408002b30977c8807e0803b7b00b8e4808e024090003209eaac00780f8c8c032a08067810147f8804e084618d00004c800408045c703dd9480ec16d4ac000a0cd4580050080052909b04880d6079e9c0030080009d01a004808608001017a3b0081620800d87316fe4809615ddf001745a7af8000c23fdb00016260f4c00cc0810dcb0007748006362340004205d8f4000c,
  0x81116d002c9c80cc04b5cc004c08003290129e4800209cde97000010800a08490a300015c800c082f47f0000fc8056080035f016508804808045e300173880a60802bbd00089480240811d830001d480802963bc005803e01c00c2080150b05f600808a080015100c13c84060803c0100042083f008000ad01b30080080805705004e50800605303c004615c9d8006e0807f8700295c8054084c32500013c800601ad08004207673c000404eb34004e0800bcf002820803008013eb31a4c0801e08044a50007bc802c08006414c9e8c80066d772000180815fc50007108018115040000c100035b0257d88046765d2c002a080245f007758801208000fb2b1c7c80260800fbb5db2d8808e2281d4005c20036c00dc080143b00ae5480020801feb000d2880400809b590002e8801e8c95bc000e1a8210000a094aaf100000c828a080063d119fc8826a052ea40028080091d03143480200ed0640030,
  0x1c04400262447f000ac0b7258001201d784001e0491e80056085d8170000bc802a08048e5002d28819c08043e1000840834408e4263000058825801aa38004c028a70001405a508007c08011ab008c7080360806a3d000e94805607dc480010bff118001213e72c0024080a4ef00acec803808004252118f4807e080121f0eccc080040800b7b816e28801a2b026400120801543020b60803408001e708003cb0160f9001e080033b30c0b4803e1ab64000820800fd30036cc80c0087ae07000024816e07332000ae080279d005b4480140811f6f00079c807801c99c006c08066cd0009bc807002b01404ac0815f3d00139c805a8e550800d2081cc9d00042480406738cc0030020d0c0020494a5c00a608000670323e8802008004551f8c988076084168300012c801e166890000204cfac001046d8bc0078081999100045c805a08047fb0053888002,
  0x3b42403960801e0b0c1908820cbf5a2000d00806c67001f8081e21fec3400280800bb91f0f14805a0567780012080024b00e364801a0f6ee0007208003b901276c803a080062b2bedc880201284b800429469f4000a50d15000fe664e2c000a08000890545a0808408323410000d8803801e118003a0e14d4001e080017501ff98802408000830279f0804a11923c00c002f33c003abe37e8000208008bf06ded480542f79940024081bcef0009c4808e080be21000498827c080206301d52081be08023a706835c843608005990121c880080800a97060388805ab522b4001c080004fc5418c800e416f60000cca22c8005e081823300159c8006080247d11f7c080620813a40042027788000c082bcd30000a080360805815000cac80180800ac10078d480780628dc0072ad94100042080bdcd0008ec8066150d600028080050300a41080ea,
  0x804b0b000c38804c080c6a900186080500800be9003340808a0802ce305d2448048181d84009402f61c026c081b5bd00194c805a1008f800402aee6800240800e8705a7e0802a02fb5c001e08242090002d0800e033224005e08024050073088038080031301223880360802acd001714830602cef000be2e11e4001a080808d0005608010080264b016c8080e07555c003c6080191b0b7094803c082575d0001b480b808a5af900009c805602d760000a04a784004e0802e39030150800279a5c4003008e362300005c80520801433001ff8801805d5280032d57a740040145af4004208d6f0004a080ca07000bb4801e222e800042a9bcec00285ce4940002d5efa8003c0800a1f145e10805e0805df1002574803c0801763008094801e080e129005ac0807e0804e4f00030c80a2080020b02f2808014080062f035e78807e08016f7102f4c804c3836f40030,
  0x819fd500010480120aa9deb00000880842ba1b0008201c854000e01b73000240dd8d8003c07819000960800eb72abb24805e080015b0b6e0880f007f6c8043e0808b0900477c82b251bd7800300800509d4dc18805c08001b70a3b108070126750009c0802a5f0005b8802c9a3f00001e04ef440012186460005e08018350a7a8480ea2d0d5000320801cb7002ffc80660b86a0002a09054400060800065080017f02ee81002a080220914dcdc80481468b4000c08002a50281bc81de5f17c80354080612d00432082300810c87004ac0801008302710009608098207f50000a169d7c003805fbc4002210eeb8001a080708d00734c802810757400200800e5d0025e4814a08006d900bb30800c080038b1191c8802e8fd924004a080dd7d0038c880248f2400001e0308e4005e0458b8009c7f1f100086a903640066,
  0x7ab60002201ba2c0044080683b012764803c02f6fc003c08281ab00085c80641bc09c0084320094008c2666fc010c2923a400360800a9f0090188198080958900220880205e9cd8002403c50000a20801253002eac8046046bf0004e080163d000bf4800e03cd780030080359b001238803c04b2200010082ca670001808068023350003c080010102691880060c8072b00000480420b7e98005e0803aeb000a4481fa0800b11001ca882b00a8ca8009c0836bb1000120807205b9ec008c9132a4000a080134f01b8d080240811ae50009a880140800b3f0043a081e0080ff8b00286081800804c570005e0801c080003538236880120804e050008f480200800d1f6539fc800c1b65440016080244d02b2c0800608007cf048594805a08004070c288080141b474800040c13500018080085103a6e080361a55fc001a141e80006408061ff000dc8803e,
  0x8001cf010988800c08034c9002da080048877180042080089b06b9f4803c080018506ed0c803608022bd040410800e0e2cb4008e0805a7f008868800e11642c0030080119b0089548010441b9400720804a870060d8801279406400da0c67600034093468001299144c002a08022210313808138dbb7f001e2639824043e08010a5027470800a5cff1c00c00806d25003d4480380800ddb000ff4829408455890000ac800c0800f5338935c8004083d7e700063c800e7d1548000cc43510000c110588000a08018a7258f84805a080149f00a3b0801e0800841521ea4801e04702800f83b80580004084fd23000300801822b21000240801345019188801270e03c001208001e700b7c08036080733d003054800808b6f8300004c804c04614c01be05ab500058080058f49170080060815a43001f44803e082e0cd0000c880a00c5c88001e0e7504018e,
  0x8002772003e08028080085d009b70801e19e05400960800bf502a9d8801228971c004408017cb0020e4803a2fef0800060908e450000248068081503d0000d4800408010690022bc80240807d9f003c0c804a0801b830336e8832a03aa240424080de610028a4800210ee1800040804207007320801a675d84002e726a5001da0805d1302c364800e0817000018198fb0003a08012fd0bfbbc8008080f95f0002b481260801127042200802a0eda7c000a06e7d8006208034690047bc803408002e3039e9480080800ac100d4548006089ab00010080045d08004eb0043510006080015b080017f00a53d005a0800d3f0ecc708066080564d00800481320b6340000c023d48008a080062b0333fc8002080006515f770807208163070003bc800604a420000a080018d046f14802a025f680012027a74014c0800d0f0151f482c408004b11b358c8472868e30000e099d94000602e7780078,
  0x30cb8001e08108eb0054bc801821c3a4000c5b1dc40006021a4800180802029000e1880240802a65000aa080160801edd07f7f4800c0800139db5964808a092fbef000018805c2068d000a8724c4004a4087017700002883ca08001e70800305022efd0032080020b02bc00800a16353c00180957add00000c8006052170004e02e0d400201000089065a2c801e08007eb00a1188004080154302583080da01dd64001608001370aeff08014260d0800240800de50fc940800c09464800160802fc3003e64802408004194faed4800202b690003408131c50003d88060080d8bf00106880200ae1a8000a55c86c001208000a3098670801834eba00056024e8c00c008021fb0033ac8372080033503c490822e0bebf450000048196080385f048b588024024f0000620800305009b5c80420800a5700c35880480801d41000b18801c9f9c9000600800b8d05637080900800185076a108038,
  0x800751035d2c801c0945eef00000c8024080047f64eb1c801412013c00060800abd42fba8801c2b97d000685b6220001009198000b408032e9000a9881fa1e73cc006a080006503f570800204862c000608010a311b6c080400414c0000208076f1001264813c26d84c052a172e5000a87d30200004080022d00b3b880306770e8005c08007731f7d808078083e5b5000310805e080c691003c848006822b580024080101f012480801e062cdc0008080152505768c805e39da88005c073e40017202f58c003c0808209001314810208ddcff00006080080803d0d011b70803044deb00004228fd80024816c600056080130d06b8fc80580802ac5019af481f208023530b2b6084e26125240022100000b500ad880065a8d54009017b2fc001208c7801000048800808006110174f8805a080375d01fc34802a0800fd1010750801608060d9004bcc800e,
  0x5738c002808072a30005dc802a1b8bc8006c242520001208382db00006c803e08003d100bcc0806c2b9ee800401b5ad8004220067c00020804e9100bfe08028080ae23006810804a08050a101379c800408009a903732c8032080041b83d710803c08012c100437880700822f49000078801e07e234000808145d90017e480360800139018f80802a0c0b6b500000480180cc1ac00160e475000800205f0002e08088ed009fb480240a38cc006e080006702f7b080460818013000c6c80140801a2f029b94800c4d42b400585d0a5c00b4306ccc02300822aa70008d484a40ec4ec00960803cdd001138804810f0b80022080089f0097d4803208338d10000e080c4080064d01939880660813967000eac801e08017b909ba9080848ddd280008caa04800943365d0006c0801acf1b26b8802a080007102c4fc808408008e9007a3480560805789012a1080181581800012,
  0x1b8100002035684001c8da494003208003cb08f7d08016080067902c724804e475968035a08025430176c482820dd9d000020df85c005a04af18004608002d71379ac81dc10868c005808002c501a06480c002f09400480926dc001e0bcb680038080044301c1f8801808027c500339880120800829010a5480280616d4001473cd14019c0804a03001c4480021125a0000403127800380804219000a58806c0816a590002f080600346d0002408010930689f8824403ba0001b80308b001300ee83000200822f9d0007d0810881d6a00010080075702724081ce0801591002964803208097150079c0801c080006db472d8801e88665c00140d03f4007008001df0490a4804211004000020c1ebc004e080003b1e836080483f4990003c0800199233db8807240a324003003bb34013c08002410800871008ea505c0,
  0x6bbbd80020080d6870003688034041e8000a4179018069a0800e090315b4801a9e8150000a06dd4c004208008330047b8800e0834af50007648028021c6c0038080022308006b9007f6d00340801391001ecc80380800be9002074803408006f700af148050080085d002ecc800c07a38400dc081c54f000954809e085d90005812a8c0002408007090461588012080ac390011dc801a4217e00010080107b1f1a008026266474004e4e42880004031d10002419a028003260717401980800cb54ed1d4825245145000e40b41180210080933b0004a880543cda00006605cb4c0064080118d0508bc80128d27a80056081500100066480161a40f0000c12cb5800c61623e4005a0800c250ad0e8803008011830a3698800e08007db042b0c802e08004eb0303c0800c080048b005c5880840810763000ea0803008002f500dd4080620b599c01c6,
  0x80098f00707880e8081f46f000fa881804f7448046e080017b072b94816e53ea1000200802e93000550804608001c100c6fc80020342a00012080058f00a21c80040805fe7018b7c8024080166900af8c808c0801dd703c884805a223c60002a080081500b65c800671c980001e080064d00d1e480060800d010126088012047ecc00b2180ab0004e0800eb1158b7480486f3204016a063b9000d2cf8bdc0046081a33b000a8080440a278800040821ed70010b0800e03e4ac02c808003012d5ab48050080135720105c809016421c0018080f91d00250481180800b65003324805a0810e710007b080380800dd3015100801e0802867004094805a10000715aa150804e277f1c0042080201b000a1080ba0811cc003a080185510cfc8802a0340a400323b59100088ca1340007808000476fd47080320802ba500150480220807f790018188036098a57f00000c812602a4b000e4,
  0x8001af6c88b080780800f0d01a7c0800c080144500c348800208121730015ec801c0db66c00060800d8d01bd20801e080224b012e348048080002b2df3fc802a081f9d30000c0804408009ad0cec9880480801b7f001b38802e5023bc00a2112998011c0800617147890887479c5a8001a1f0424005e022458002405f6700042080047f08004cf00821500328e9018000a08008e900954c8018d7dccc000808025310006c48028035934001208074dd002580801253d354004208011590e37188006080c881000294801e0804f910013b08012d97f7c000209614d300002880541882400004080015b0578e8800201fb44001e08000fb010568800ac7412400320e330000220802ccb000dec80541df4cc00900800617005c3480140846a0b000044803c8559a4006a08009f5045780805008ada0002a1c190c000a08005110470b880540800a3d00291080a824a9800104,
  0x82bd7b0001a4803011483400320805c510070708042080006b03da44801c1786d4003c080026b1a829c800c11282400240805aef000bf4800c080241700221480240c35c400b00d204400f60b10d0010c08000970935b881680802e25052368830608c140b00002482240800107080017b04310d001606bec8001a0807b1d000afc8034183d14002a0242580050080c1bd001628801208005b302bafc802808003a1085e6c801808001c1080055d00ec95008c080058109d34c803a03b4d8000208028d90055cc816c0810b8b0005048002023de8004e0811b2d000364804209ecf8000608005fb004c5480280804ab1040b3c814008000b33bbe4c87ec08002d73ec50480220805a5b00819080241b37c800180809a5500e6e880203321f800040432f00038086689f0000e080184dd85000341018c8004a034334001e081a25d0012c8804c08004ff0261608036220b6c000808e19c003a,
  0x5b3b000020807381001bec80b23d19b800d40259a00258085266d00007081ea08078e50027b48020345c34002456561c00640802333000b7c80d2daa048005408007d30e364080ae4576ec00380387a4000a100001d1d9be0802c15b36800340490200090080127100c900801808115450003f08068081a7970008008016080144d03cf84803c02eca400060f0870003c0800089047fb8801e0fc6fc001802a5f40014033de4001e0800557005ea880a608000c116416c8018080048107d3dc806c0801ead002f0480245239440056080050b01fc40803c0821965000808807608001bb009f0c847c08061e10079cc80041dec44003c02f94c00123075c0000c3fa5a80008028b08004608001a320e53c80924b1ca80330827a88008a0766b400300808ddf0003ac80361626080054a00d0000e222a64c0024,
  0x800c9d030ffc81ec08005db01f26c8228080029500876c80300b68440020080e33b00452c80280800cf7001b3c801a0833c9b0000a0809a08042730454ec80061258e0000e081dbbd000cac803a08001751646108008080016f00c9408036731714001e28ac4800100801f67000ca8805c3bb1c0001c1f43e800200803899003ad88006046544003c05bd2c001e423058001e08a10c004c40866c001a341480005406021800060c531402ca0800b8d12b72881980803c5b005a98803a0800cc703cce480540831d6f000054806808002579a51f480242a3c7c020408003df030ebc822e0801369030d30801608001f700891c805a20283000120800061080011548eab5002a080005324d998802c01f940000408038570035b8805a0800047080038f1858a50032085f6000540a18a8008201c884009c034c1400060802b2703cbd0804e0b9cac000802a4f4000a,
  0x249a80050c3852800ba27041c009423169c00240800737001f44801408008ad107374801860ecd40006080008308005bf035ea100240800313008248801c0802dc50499e0802408007e171e338801e080151702481c800c080049d01019480200c8f6c003a02ad50005c08139b500018880ac07ce000062023f5c005a0486f800e4041140013808004a9414f50803406bfe8020c02f45005640800133067dd8800408003c7af3b008024046f08000e034b7c0010081ce890002f48014059bac00161f28b8002c08148d5000d108088084706b0003c0803c0424c8004e08004a9035b14810e0803fdd0146d080c00800ae53ccb70803e0256cc004208166a30004f08040080153d0246f0802607b50c00180dc2ec00061500b800160806ac90137ac801e0801ba701332080802b57a000a24d916401924d0138027a021a1401ec,
  0x386a54003008778d90000e4803008001370698ac809e065000007e0803e8100b6cc80360804bad002f98804c080067900ae0080120813b8900116480300800529013a4c80301b692400320cca5800220a9daa900000c808404d4240032132f08004e6dad74003408055b1000bdc801a2dedd001bc0815ad9000778809c9ff2e0014e2b0bcc010e080002b08b2a880720e44d400ea03acb002fa080819d00458480da080169f004c48809408003b3003de0804a039dc4007e0430300046080061f00d674802a08278b30003908002305b940024080099b4c8844805803414c003802dcdc0054070a54005a080348b00ccc8800a08015b5000aa48056080003b08005170a66d9005a02947c001c0801ac90e29bc808408c18400b4080095f00654c80e008048f700163c818a0435d8058a085a1ab00010480700d611c00124907a000301158c0003c,
  0x801aff02039080d203d4ec002a0fb33800369cbd74010208004eb08f248806402784001020a5d5c00140ec75c001c08008cb001b24801e082d5bd00006080aa18a44402bc08070c700122481fe08051890069488020b210d8000c0850255000380803a0807ced0100a4804e0808a770005d0808408005ab135ee880269fc86c010008005db195f54801a0803c17000e3880182267d8005a0801505000e2c8028d3934400560cacd8002a140314002808005a70269dc803e080136d0075c880a01fb8b80038034b9800720800f5b00adcc802e0872e0b0000788002080128f0180a4800a0827a0002009668f100002080240800a13033568805a03fcdc00a20801549169de0804801fcf00028080052717d48080421456a400140993541000014800a08008bf5de1c0800204afbc00820800aab003648870a01cde40114b0c5340016080094d013e90802a,
  0x2b4528000a0809faf00078c80c008002ab05c5d482de080059f38ddd880b8089eaf10000d8827c080065341088081c2080050b046194806808000e308001df014315007e2f3fb0005e01ce54003002ba34000e082110700047880241f6b7000460800b57125fac804a08c51000ae08004c703f454804809d814000c0822ddb0001ac8048b4ac240046080077317979080440803e630140a880dc2cd3900200176e900006166bc40012080018d00dd00804808000fb01f130802a08021d7042a24801008000e308001c1090c3d00b40ded4400540800a7b23ffac800808283c9000244806c0cae34001008004cf2b0ca48038080146b10ae64810608007791548d882f6066ecc007c083b09300005481404389dc001ed4900800426d13d4010c02712c001e0803c1f039ab08006080015d08001c909fe050012080205f00aec080060805209018564803c3306240032020b780084080179503b6508030,
  0x8024cb0839ac8012080a223001d70811008002a1021310800a0800a2110e24c80124f63080024d4649000020800a9914a08c80120800e1d029168806a03a95c014602613801c0080a1530004988222089435b000054801a45db7000360800dab25b02c804608006df002688801e08039290037a4802c0229c4003c0969dd100002c80360801fb501f2a08094088d2a1000078800248058400600b0f2400ba1dd34000100811fa50001e0809e08001332a68d4800a4e7e900072080bc8300084c8032080623b00111880c649779400ac02aaa403200bfb0c044a080427d01c250803a11ffdc001a18ec08000409e0a0003646d3dc002a02cca000140812b81000c6880606a0978000a0800101d2d05c80440800067080012540eb5d000408003010800829007645002022c7ec000608004cd06740880042e3080005408040db00433880480803c85000ca8812c08093e5007170805c,
  0x8e4ec3000014802a081cf99001bb080600801127282cd080be1eab9c0072bf2b30035401d0b8009008022090028688048238cc800860ed58c003a06de18003c08358eb00006080800806241001d60802a26167c004e0bd5b00004022b4800080801ad50ed3b88016080191b006d8c803810000359e66b480e4115c1c00d653dbe80002081421900023c80401aac3c020c2e858c01fc0839faf000474804408028510056e4800c7306f4000a08004bd0657c08030097e60000606feac002c0807079001ab48066080004f219530801e03596c005a289c400246080554f000a0c81ec080059f002a34803608e7acf0000108010166470000609e304000e0843e850000e8801002bae800020e2bac001609230eb000018806c04758000840800eed029d788006080153d07b1748018715dac001a0800f4d009998803a080580d02967c8420,
  0x1198500018085606f00024080440802627002be88058165888009006c888005a021dec0006080006708000717b193900ec6e4af0007e2606ec02b00e421c00960805171022068803216c1cc001808025cd00fd4c80129c5db0001809101ad000020801008083e7014640801808026150094508036098b3ff00000c809865890c00b20844f7700039080540807fcf012198805a0520a4001e08004e101d298801e14d20400020808c8f001588809448d0b0006685038c0218080a6cd00625c80ac197bbc005c0800923044594800a080017f0cc57080381e6b800084080abdd001318801c2dfb40003008021a10059a0802c08013c30160d88052a2e73c0030140c64004e08001bb0091c880b60800bcf0486f48286080188f00093081ec080ea4d0029b8802606fa3c00f00800e09033664804203ffc80006be2b84000a0846bb9000078801408058d5005960801e,
  0x756cc00ea2048b800320800f4300158c80643c534c014608092d500034080400858c0000602627400620915cc700001081741f1888054a08002dd1eaa7c802a08186250001e0803c468f48002c1654f000120864d690001ac801608005d1011100802608001af009e8c806c0800a9f047b6c804001debc000674cd90002603c1c4002a168f5000ac217b7800ba6c0c84007e2e4298006808005a708005fb0037a9007293dc340016080230b001398801a0801945257b6480120800053459cb0804801b62000400d6e60000e4b835c009008a4bc90000c480a0080100301319480f6863748007208216f70004a48218080df55000394811e080576100058883da081ce730001cc801c080a1fb00e43c800ece032000163941c40014081f32500023c803608014b7311c60802a0806b87001a2c800c695df40064039c6c00481dcb2c0036,
  0x2d1a40390a0248c010e033bb800ec14d670001803e920004e08000c501462c80160800e3b1e02e8800c66da4000680614b000480802011003ca0800c080aced0003388012080017f00f2bc8018082e8af00012480240803bd105297c80a801a62402ee0800d790022008054083f6130000588088080049d381ca88006080010104350c8050147554002e08008db6140408020d48900005808007c904f29080d4080f583001ad882e2269c9c002a08106910020b0801608017e101851c803099c09c002008667db00007c806432ff3400d20806c55007728803012280800840807381000ed0803608002090f5f348084080051b0060548018080012503063c80320eff68006a01c2b400fc08e494003808cc2c003408006113ef724801e13ada8001208007db00573c8006174d98003c05ec2000240800529002c88805008039bf060068809003bd880046,
  0x82562d0004bc805ab668b0005a08069bb003ccc80360800ddb38415080203005f0001c553c38002408030e5007230805a3d9b84002002752400220812e230009a8801e08000c545ea6c801e03afe0000e07fc04000408045ef02edac8042457938000ca29ae0000c081c5ad0004c8800c08005db0484508036024cb400240805d05010fbc80360813589001230830e0825f45000b2c800415531c001a0806cfd010978807c10000130800035646b010222080087102009484fe08032b3002ac0802a0800191654e4c804e08018130ef49080029e726c0034c57bc4001a3a69d000180ac700001c906bb8000808948cb000038803c0803437009a40807801ce50004808009f5820dc0800c080aee9000178801e6b9b84006008adc89000094802a01baa800280415c8002c08dc4a7000010801c0801b2f01bf48800c01c1a0003008064ab0090008002148394004c,
  0x4c078004c080009501f380800c13b25800260856f65000134801008004cd045e7c800eb001a00016d80b94005a4e840000500818d570000a080b86d2330028a04cd6c02f28fb488023601ac24000669a28000124ecdb40016080007f26c91080440802c23015e18802a29845c00e8099a78900000c8114080095f015bdc806604b4b00054080085d26e908802625564c000a30f3d8001a04bfac00040800bf52674148012125958006e0800529012a34800a080036d24e2f8803e15e9e4002a6fedb80036080202d0023cc80160483f003a408039a700215883e408028610730408016080002f08006c507fddd40360b815800aa08002b313cebc805408039e5002dd4800a036af8001e080184d0011ac806e082bafb00020080f601c33c00420800b2914ce90803665b5ac000408008e10256748018080730300669c802008012790011148004,
  0x83e5b0005e081929d0003e4800c02538c005408021dd03485480720801af3032a908018080194900a860800808028d5001bd0807c08046030038e880420800d8504016480020801b47058690801c08003976808f8802a081e5bd0005f4802437401c00480848f4100003c80720802737058a2880428076cc00120809cd9005160803c0715f8002408009d9001b60809c080004308002b30ce839000207c7fc000a08003290706508002098c47b00001c805e9c4d10009c08759730000d8809c0b05e0008c080030566ca8880b48f1e20037e47ce3403b4080486d000e8480a00816a81000204809c080060d0158dc804a41b37000880805c1d025e6080060370ec001a03fca0003408004eb167418805008234c700006880062e4d44002e080097100a83080443331e8000c6f98b0000408059b10009a8800c0800053069c30800c07cdb80026d4d4c4007c080097700570c809c082de1b0003fc8002,
  0x800d6900303c803e08015492e4ae880880800481009c188048080b4f7000b88812c34a64000065d7bb4004ab0aa600084244fe80012c83ecc0052080095f0a719080a46929f800160810cd300380480540dcdc4071c1e692c001808000b3015bb48070283a34009608003136e4240800808000e91ba91081180800065080014b525f010032d194040004080368b007b9c800806034c00480e29f4002a92d9e00036080195b00424480340b35ec0012b931480006764034005638743000340f4d2800569fefbc001e078e200022080034799f4d4805008002cf00947c802408010a324cbb48072051850003c080fd510014388058083527f000438801208066e3000ad480c8080138708fe8481ba03e1c000441173e80252080457700569c81e0248144031804583c0004080048105bd9480145b1f540016080017500f9d8802c,
  0x4ad60002a7df06400080803509025e5c804804f81c003c08366c003c08038e30060a4805808000b503549c81260800065042240824e417ebc002e3420a80002082202500017c8018b90b84001c0804c0f01e5f486780800d8d00b1b4801808074b9000ad480429dc2d800020472fc001e3efd28000408bede900003080500804d0f00229080360800371010b0480240805789000d7c800a0800059080008302b879004e01f59c00021212380012080335f001f6c801e05579800302a3a280064080024b0286e0808408000b30e302880ce2322ac00420b5a78003004f138008ea8105c0092785f7801de310b8401a6022510014408025cf00482881e60800aedc3afb48066080899500061080de17da4c003a083b0030000c080120800f0b01494c802a08036ad00b5988008039148004608001cf0abf5480ea0620880008cf5338000a,
  0x81e22f0014cc800a08007eb5319608036080285b004f1480380800bcb0039348028031f8c077ca4a964001c019a04000214abc00024968db8000a995214009008096e500951c80387a69bc0040080002b0729e4803808007c300215c801221f7400022069f84002608029f3022d30800a0529a4002a0800773008358800808000ef0547b880ee080210d0134dc805008005a7065434807002d5dc006e01a180004e0800dc9331f9c800c376c84001c099ccc008c0a96540082080011b0addd88020080443b0024b8800a12d5cc000e080008908001a503302900fa042dbc00720bee30004803a7a0004408012b510c6b880480826b800de080189d002204810c1401cc0002080064907f550832808000e36541e081b219640c01c208021590027e8802e080838f00021c800c02d15c0092086b4470001a0808429d2680004b278500018,
  0xc6efb00244b6eb1800f059a0780038080031d09b06880060ee30403c0080041b42159480d20800edb0974788034097f200002080ca4b00020c809a02f028000c15ab3000d22b9e540072080661d01f308801e0a7e5c006e2a925000a8079ee00060097c600064094f38001a0815e350000f48012080004f07f880802a08ebf6300001c801008011a700e5ec801e0801807000a5081081644c0000e0809d27006f5c808e0cd0c8004408005090854008124080e3c9001d888090cc07c800261a78fc035808220c004208012290f30788078083149900004881e808033730144c8804e4ed52c001c0800b8901ddb480140f950c001e098d363000020800a360744000e08498f70000d0800c08004459acc88802e027a7400260827d37000310807202f834004211c8480052078b7c00080a296400640802abb00edcc808c,
  0xccccdb000004801208199930000e08028080022301b330802a080337f03837c8080ac2854001e0804771022540802e08010bb000f0c804208012b306e5e0806c0eee1800080cef6800b4080144d028eb0817a08021b5001dd480a6080006708005650338d1006c080366d002ad8803c0800ceb00b5808024080f20f0014e880180800be1015be8808401aa000030034f200096075dbc001e080010f039138808c518c20001c08007bb0145c8800e6321a402200800de5299e8c82be080015100af5080f00805afb0211b080020590540028080037707224c804e08006499cb94080080805527003cb0802e0801ec500087c80b0b139ec001830bd2c009c57565c00b40ec6bc003c0f125c00c09e83fc017e42cc30000801c420000c080191b141e18803c081e90005e0806785000894800281f0b000160801163050784803c01f92c002a08002bd00b1788024080011b02b6b08080,
  0x2c3ac000240800c2500157880021632940012056350001608004cd03d3ec81d00801a0301d9b483461a68f8030008003730064c88050bc1d5800ee0d25ac00cc08009a309ce7c8012080632f016bc0800208000a708001eb0d9e150024681cd4003408011450085d480e408e94d700005480368611f80012080089f001c5c800205aa10000c080b7d1000d8880548f1410003c074008005a080e9950004e480900829ef30000f4804e080007f1dd4b8802a0810e710002748046080050b3e725880200809aeb002488804c080a5a3001b30805a08003711947cc804a08035bf00324880180808675001f5880a209e35400a8080357d004d3c800654e0d806784af12800340800f531e07e080120800097019d34800c6986dc00aa6a6750004608018b9005f1c801a6758f00046cbc4fc00060695b800180a1058001e663a5c00d80216b4005a080143b08a8588032,
  0x8023270008fc853e080083318676881a4d085a0000607941c0056080063d049088803c0800f4f019250801e18620c007e080002b836918802a062ca4001ebb8218004c1d13f000900800a5777d690802608001c1008534803609f2c80010048738003e08005cf0273dc80300802fe7074cd480b20804fcf030a0880fc0805c39007da080a208a3aef000054800c0812db7001044810a0800de70023f084440800d6946b1b8804e9a1ce4001c0968c9d00000c800c08000fb0210fc800e0800377080076d0057a10028087b2f30000308062080d7570009dc80d008005ad006dec825a0834ce1000818803a0800b47058a3480720804c930006608008080824f0003b0800c0817c6b0000e8807808013eb165e4880067e9e9c0046cebcb000660807d53002a54806e363e4801b60d3f5400040b13e40006080014b0f8a48800c08036530201f080120acc7400120824755000138802a080094d05600480020800bdd0060508028,
  0x1cc13400a208001330b220081f808001af080052f00b431024208b51d7000034800a124548000c080014b00d6e080060800a7f021624804a02e6400100080ef4d0003c0800e08002413709e4804008005fb0044c4800c0a689c004e577d10000208016af00583480c62021e00028085c16d00003080141da24800780801df900167880e8080010f041a7881f46f464001cc03adb8000e08fec2d00001c80300802fb3002374800622ece0005208110e3000fb4802c3c988401f20850e55000040804c08019b5002448806e06cd84019666dc20009008b200009802c65000164820dc001208000d308001c9205f81002a4f7cc40146080133717d56080100800ce500cd80801e09915e100000c8102080010f41844080200807cf7000700800407bdc801e6145cec00140c4a24002408003cb00701c801240fbf80040c46068003016d898005c0a4900004e,
  0x2e2dec005c041e3c000a08021fb00088880ba1d928c005a0842e2f0002d0804a0801d6300163480961ac7b001140b9a28001608005ab01206c803c0804f3f00537c803083c8a4000287f2c00016080024b0180b4801ad89fa000220804d4100188480801943b4003a0807f8d00e268802a080065b00b184804469f974004002417400240802987041ba4807208016190595e080560800035063d9480540800191027f44801c0807f4b001224804205247000840812e77000168805408031450634e0805a06672c001e0805cd70067b0831a08579290000a482440802e03001794808c67acec005225b8b800620814f4d0003648028198414000c23eca40018080557901371c8074080277f0034e4801e0800481023ca880460803e2901b864804a8428e8002e547eb4006e08021850028a080220805f270075848068081fbb3000184800a0802ba50032b880380800277032ea88022,
  0x8085870003dc804c5c60c4002408a81c00320802bbd00119880580803745001b78801e080ced7003204808a080009701c63880aa01a7ac003a07aaf004200800eb70019b0812808008e91b4ae0800408105bb000af8801808038b701bd98807419ce80010c09220c5000018801408009357892c0801e2070f4003a1a5d10001e08016bd0d023c800844bfcc027003337c000c0803d790301cc801c0804ea100401480a2080178d00273080ba5e5204011c16ef1c004069c87c0050080134300173c8046088d2803cc080010d390120813821885001220800c616dc9348012080017502ea18800a0800e9b64ea74801808007130407c480140800f172bdd4480961335100010093b7000082689400006065c8c004e0800d010055d880be278a0c008c0800d0f001e04809408090730076d4821208000a3062368833c08017e900e84080deda01ec004e18aa680022,
  0x8006650347bc81028a75b000280800959009900800205705c001c08098cf007cd480bc0801aff08364480ca08003134764d8801225f56c002c080032b080038f00872d004e08030a30675e08012442a3c00485352f40028082fb7300098480120800bcf01fab880a89a291800240800f4d00ab60800e08001850187b4802808105850005f480721a6af0025442b2a800700697f8002608001c94381e48040080389903792c8110089e64052e08110830001408022083040f00008480140bb6291000004803c53d494000403e994001a08006070148a08028080010d081b10801e0801a69044934805001a21c009c08025cf000fdc80362671100028279180003c08000e9081288801a5d9134005a08922090000a08016080150b00273c80300808a490124bc80a4111de4015c2c168c004c01f2e4002a080067f88f158801808046270005e8807e5f6b44001e0288c00002,
  0x3c82980060032988017008001a30244588052080a03f0040ec806e0800cf700372880120a41c40010080ec0b0005ac806c08000d34dc6c4800827aa74002a0be198003c080314304aa2080580800c250ccab080d208000e571dcfc80660d8000002608017bf008da4803a0801f9714c34080666c350403e606e4e8002a030b9c026e02d588007a08119c001c080082101cfbc800c080037316863c80120360f000140825e41000148801c100001108000f1146c71001808006550208808026202a44002808016af001254809608000df0817f8806e0cc9bc006c0a904c00280e2dc400c608005291ceb2881440800905001f208020c9f2e0001208024fb0772fc800634bd30000c027da800180801445035eb880123b9864000602e4a8008816de08006e0220cc02d0082b71700041c824a0806e3300e538825a08002bd4ad2e48010025a340038,
  0x1e054000360802653000f6c800e081767d0010d8801e03f83c001244c93800220412a400080c2ca03000004804201bb80000c080006d0300e880b801b018002608008ef02384c812a08031270083b8815206961c01ce08003132d94e880280803379000ca8803608001070245c48012080016108001f303bb690048080007f08001cf129f7900b002dde8001e05869c03289c276c016e08000534428608044080254b0178a88006c49b14009a08056890051a880260800fd93bd224802808020650102fc800c08000471cb7d4803862c51c003c5fe9b40046080157f00501080fec7aad4013638ec680110715988000a0804223000684800e080608000c050320003a0812af900032482180805c89000d9c83f6203e30000c309b9800281441c8000c8078d000f60800a99026d3c803e066c88000401db20001e08ab44500006c801a6de110007c,
  0x8035a10027f0800e0800abd1daf5c804c0805d650062948030080153d0055bc80240823f8d0000e480680805c390012f4800a0562b0005a25cecc002008051e300967480b801b45c0104293bf4032a0802beb011f90826803db60001403e6d80012122f240024082790b0007fc805e080083f00cf9080320803c890048d4803a08000470800167059e99005c2f95c0000aba89f400200802659003704803a0802cdb0ad388802a08753470000248036080116f001998801408031db01ceb0800a0831a3b000324800e0519200010088f2210000c080a40806d4f00225880460779f4000c041d6c00720274b0007402fca80088124a58001e635e5c001208240fd0004c88074080044502c95081fc0522780452a03e4c012419b41401168aa1e00130080020b05ff408006080024b080026b00c93d002c3fe78c001e100d20001e6330ac000a0800859029c108048,
  0x80170900697880fe08018ad004cb4807c65112c004808005110065f480f81fe48400b47f251400f40f69fc00e6080019108004eb02153900ca178e5400f6080033b004d5880f80804eaf0013488264080008308007db0213e100480802f570166908016080065b1d49248080080820700040c803a080028d005af08066080697101f2cc80200883a1100005c810c0800af11dd78c8002191f7800282fde5800f65ef2cc000e0800647007250800a0801a2f0035dc806e080035b005080810008158c5000780800808002232bfe10802eac0074000e96947800ac8f796000c201b9ac0172209aa80030081895b000408807a07291c00d8080043f24cd54849e3b4118001e081f13b00046c8060030b6c007e022400000608b9b1f000064800a080004f2fbf20801e020184008c08001e7b31974803a08016090023588018040cf8001208001cf106ecc804806c41400504e6c1c0052,
  0xe381c004ccf729c008c0336a4002408112610026d480700808ff90006e480740299cc033a0862f7d000030824c7ccff8000221b624016c79d18400ce084d951000340804e75419c00120800043080025905cf81001c08001b1080024b025729002c278a100070080268f001470803c55a6e8004e03d56c0062051248005808010f34521d8800e0806e8101a7c4800a08000890ec898807e080021d107ab4801a087cceb00006880ae0653cc002a08019b5004588800a08023d500a8fc801801a7b40042080184d00915080180800bb9017580808c0805a670038c880420836d5b0001048546080197907ba4883dcd7766000c2080241700320c8058080178d079824804a081ff9d000da8804e08691970000f4807e227bc00016080025f0293c480083ab35c00106ec25c0012831240003008011d1024720800c18dde8001e08000c102975480020800ffd25e6388004064800000c,
  0x8010b13ebcfc801008001a300b70c8002080038b02fb00803c054dd8002a66f7fc002201f0b00038032d800004ac4358009206996400a0080503501bbc480c6080560b01b1c8823a08f2c5900002484f40801541002ecc8076080034704af4080200802581004600805438909800640866059000090804a032854004c388eb4000e08015830012888072080011b0bc4f4810676fba8007e210f8400080800397026c6c800a08085510011b880200c5af8001608aea6100006c8012080038b0106f880182abb98000e022d24003636e030015a080035f03e46c802a080099b02aeb881d4083dd9f0000c0829608168d900017c800a08002f9005a0081980686d000740851b81000148801c085e3ff000030801408031450044c8803408004cd68e9e080448acec8006008042b502aef88052023c9400c208b32990000b080602de150004e0806fe901c51480e8088c0e900003c8080,
  0x818f9b0001c480f60800059080006b0c2f6105bc019d5800060801c9900a614812808ab4e5000064800c08018eb007334803408006a100e55c800e09ead0004c080011500e2f8801a0801b5500d2dc804808044fb040ad4807004ddfc0030d3b2dc006e15fc08003008690c7000028803625f06400180800281befc54801e08002dd03f2808046083bfff00057c801a0801c4b007840804001a4c000060801ad5007f14801e320d7800080800d030c5e488030081e94d000208802208a63e100006c800e0a0da6d00000880a208030df003c648082080305b0005a080027286a40046080079f0d3ad0804808011a500774080cc08005dba71c48801a0ca45c06400800095058794802c0800bcf0d90ac8036270d70000c081545d0003b880185d7468003c01f5d00028080038f3a0620801a523f54008208000f1080041903c409004a22ca8c003608006df00e938803c080087103f9b0804204c86400164545c0000e,
  0x31b180050080059f005af8807008000fb4fb438826c083a4000ee50a0e401b208000a308000df03310102e208001bb1a2ffc81260800a9f0114d0807808001c10800329011c0100ae691f0c0004098934003c0808c2700647480120801cb7001e008050080069d136460802a0800d8b30593c80160802b3108e9208092192ddc00180800b4700b42c801c08f814001a0800b234049e0802808002810d61d0804801be40000c08000d34fb7c8804e5f7774000c08014bd03a6bc80800807dbf000bcc8052080391d00ac50830e080766f00280c81e4713dfc01a6666ca002b0369cc0000c082225f000528803e0cf9ac001c0800bdd237684807a080003d1dd8808034080d34b000318803208001f708ed0c80180800511002bdc807e2984d8003a0803865072e048038283c6c003407ffbc002c0826aeb00032c8010c8501400080800dbd0020fc802231a37000260691cc001c0801e25006ffc80b0,
  0x313a0004605f4b4005608003df0488c8800c081fdf300053080460cfb4c0012080016f017ca0805008e6c0005e08000e90a6c7480ae08001f704bf48808408001c11b31e08008080c00500805080720803e5701bc2c8034087448b000024801455f30400600b6f6c026408050a1002cd48534080092503589c80c6080109d030820800c0815faf00017880220471cc000605941800240c16b0002a080fe9f002f4c80b4080017f00fbc4801e0800f4305ca4880080800755043508803c08000430b27f0800a0800a8101386c808a08003cb148e18802408013370613808014915c6800720d4b0400480803e6500071c80481eff34003a08005d50fb5e080300802f11002e8080481b2d30003608297370000cc804e0804bb503b028814a0804b43000f2480aa08001bb2ac400802e08017bf026e14803e066d780004080009701d0a0803008716ed0000c080080801ec7000f508030082ccbf0000b0806a080269f05199c8072,
  0x80004f08001af03eeb10020199cf00036080031301262c8042b207e00064057e58009c0259e0003610000257b326480420800c5f04b2d0801e080048b043ddc801e1c91e800300812faf000f48805a08003470092c4803608024d900d2d880020a624400040801aa7000f54801e3b94f000920800a5700211c80060800029126b00800408018c100c3a8801a23710c003a1df370001a03b87c001050beb4000c08098b9003dbc8006033c78005436a3b00012081c08b0004ec800c0806b890007d480ba080035f031c8080420f9594006ea21fa0019e777ae400dc1109c4001e05d870000c08014a100ade880120803929010c8c805008001b112337c8088a48e2400141b44cc000a1c6068051e1b4ea400d0046af401fa028ec8000c0df5200070168c00004e08000d301b3b480140800463034594806c0930e4100001c8042,
  0x8012230018748028080059502ce5c80080a63dc006404d61c00180800f7f006294802001b4c4007c080463d0095948078082cc650004d4800e080074f0035388030080511102834880de2ea56401660800f29001c2080683426b000421e7e04001c865644002008006a3002fbc804e0808c5300054880ba08012c100139480ae5b73a805e05b6638001a08c2ac000a0b6d6000063c4b6c001208000c781a770801a85d6ec001008047dd0343a4806e08001cd01f640803a08093550059f4804e0800071072150803008002930066908024083e080008080993d000d188052024294007808007e15f55fc8024080027702ab3480320777b8007687dd1c000c08029e90010a48050080307900049c80223575d00096080ca930041f480140800503020614802437f56400580b7aa4017c080146b0083d4818008006f7056bfc807e080b69f000710839c030c880064,
  0x80010f00fbb8804a080017f00997c8012080044f0602e083a860049002ee080014b080028301fb150010080715f00024c80380801843001784806c080fd0d000184800a07a9580092db32d40006081dbfd00165880520823bcf0000e480fc0802eb7012c0c80441507c400280826cdd00009c800c97aa6c001e0822085001080803608000d30e20d480320800137017470801603906c00140ba43c000a08039dd0165a880120803b710045cc807e62c62800cc24c810007202109c000c0281dc001a14b36001a40732580226080008325b3cc81920814cff000858803887e458000608000f10800125015ecd001026f28c007245bd78007845b418001406b590004c080226305a16880020723c4002a144e60008201beac030c080008908002ef0e724d015008cc9400200c2579b000004800ca23f5c005e080bb0900057080204505b000480ab980004e,
  0x5f4abc03080849c6d000124803c080dc850001348004080121d09486c80b4021eac00d49054d400460472200050c0f1c0001c034de8002c07423000344c1c28001e03b0ac000e08004fd00d510800408021b50116888042080330703ce34800632e668004a0800683393e448072037ae000580800281b2a070801e08012fd001af48080084fff30003c4801602e24800621f5f4c00ae08001bb00f1a8807e2115a400e808044c90004ec829c117dc4008808009c700188481ac0845d4015a95e5d801225848e400280335640002032690001c0801633001578801808012c10186a881222c038c005813e1ec003208001cd007c10801808098cf00160080240cf9b800040ff630006c0803e29019e18801e03bea401b0080048b052fec801a0e6bb80048080014b01a588800608046d300568c80a00833c0b000204802a,
  0x2cce3400040f89c4005001d584001808000b304db9c801c53c334000808043930021ec800aa024b001f8266ac0000c09d60ef000018801a1c807c00045eaab400140833e71000554807c080019121ed548024080016faf4d9c808c0816579000fbc804c01a70c00c8539f6c0022048c0000440802bfd000608800c0ec1a0008a082827700016c803c046094014808833ef0000b481e20a26800190080001708001e70f76e100f833c250003c01fa18005e080169f001e0c800808119ad000d3c80286f9c0c0062ac631801721d8e5403020800d03003890802808009ad005460802a02e164000c0806209001a94800e08001df016b58800a1000035c6f66c802c0ffecc00160810f1b00024080a40802e3301cfa880100801a89007398800e0801ac91cb7ac800a080296f0952c88038362828004c080060d1103a0804e0804cfd021a74801a10d6900022,
  0x800dd3249ca8800c080510d0009f0800808000e9468ca0801c50fe68001a08016d30a7b64801c0805d6d00086480a80800779032eec80f20824f3d0002d88070084a5090000a880ea080187100cad4851e5117f800b40800a8b0017f080640800277008f2880480369480054080aee90005d0804a081c4db00020c802e149700009008002c500d620801e19c764002a87c3f0000e080e90b0000f48090c277f400ca08003b306e280804a2d9dfc007608008dd02d90080440804d59002a08801e0c856400400802f0900a0bc8032080135d001228804208141d90003ac802a0807a93013480801c08004cf016788805a080062b08523c812e56bbf8004608001252c70b481340d37d4001c08266a7000d448042027288000656ca84006824e95c0148097adc05d008000a70232bc802603d6f0007204bb2400be08001b100b79080082371c00018022390001e2117ec0078,
  0x8003f1029a88801032194800600802c2f023e38818e080009507546481f80392d4004e08052730122f0809a03036c00fe3b230000ba60a94c01200800a9f02825c81542d42fc003208df81f00004081864ddc5c00700a685eb00000c800e08011c3093fc8802e08001cd0469bc801808030b900c6248024086bd1f0001d480720804db3004080801473c348000c2588c0003a5d891c001e40959000060251c40018531d2c0050507664002e081c3ed000fd8802404989005ea87958c00c6080011b50903080fc01b7e80036080013994c4848070038bbc0012080010f0453d8802a080236b00137480a810000251f82c480202159bc000a08057af000e10809e08001e7080076d0090ad00664143f8009a0854a2100018c8074084105d00008c80043d487400240808d910003fc802a091998003008001f304819880320800c7703e65c80040800a6711945480ba,
  0x3a26b0000651da2400300bc73d5000004802814753400020800f6b002710803c1acbd8000c08115570007c0801c8b1898000e2b9e440040080c3830007a480060803b2d000ea08060080c691004560802a64148404942830f400cc3af9c4000409f20b900000c8042020100000609279c0006080003b191dd8803e023e0400240801f0d0015ec803407e6e400500803b7b034bac80049e21c4002685a97800667355e4007e080040784350080820802291012bc48050080035501421c80c603be30020a0245cc004002784c00423a93c8004a080763d0004b4818c081504300341c800a023118001e08000b50a4b8c824c02fcf4007a08014cb1211f0801c947f5800f2080726701b29c800c08001330518bc8028024a44002a152b9800561800007080009d94451d002208e27800ba01f6440018081b2c500009c8086,
  0x82e0430003b480140ba5fc006c08130690004948042080006b08000d3040889006401a28000c00800293055500806808008ad004ed08024080029505fe8880220804531030ccc8176081966f00015880a20801cf901e244802a3b9e60002e02244c00147d711c006615b350005a0803e110006f4801805b54c003a080023b07c3c8804412d4f000280806ff10014a082f0085072f00004083b83490b0004e0808e0100039c801e029e38000208000c1b97e0c800a7cb2a0001a033694001e08010a30987108022020a54006c2adc14005c0d4c5c00240802a8b023b04808ac2354000340801511008fe880200acdd090000088096482d8c0006080e0b70030e0804c08030cb01375883d80802f05001ae880c28a15440028080273700d5cc8084080078b011964802c08031910271e4801608028030026e880363b733c000e09385590000108018cbbb80003401c78804c4,
  0x800335122430823008001eb01f190806a1b61ec0078042504024e080022d00c2b080340a63f8005048fa4800527470cc00060804357000438806208b9ebd000034801e0808acd0012b8805a083050500089c80969a5dd800b401d5f0008e080a0570001a4801813b2dc0032080004f1600008024ccdcd8009406e67001b2246104045cb0fdf40034080128f0430bc802a184cf8000805e588000a04caf40072021f900030081140100225080780c3a2000a20800fef01f83c805608000e50138d081ce1190140030a57db400041035b4002c6ac3240022085637d000030801a2d236c00283918fc0018397c74003e08002810480e080e205058c005a085271b00007880126d893c0074054bfc0040080064700465c800c080052fd170cc805a04a01001ec02c2f804a4080ed110000f08072,
  0x801c73000f0080780804bdf0068108108080007108000c703f6010018102270003610c9ec001e87e478006208000b3016bac80040801ead00642c80300801ab90009b4821ed01a400006082faef000514804808008530080148052076f8001be08085a50001f482100801421001b34817204bc00005692b00c0022093bf79000030807a0801e170012ac803a080085d007248801a03d6dc0040081b671000174809013902c003c0800259070734806e0800d13014380800a08000bf080040901853500c60800f470268e0802a080183b1e531c802a71fad8006808004b105f31880ae081402100028c82620803d37002ad88030223788004a3bf554002806e79c0062032a400028080088301e57080b008005cf002e30806030a5b00280080013d3501f0819a0c3e04100000480b20c81d8001a080985100037c80161676280012080047f033f3c80200800053076e94803a100000b14e20080c2080222b000bb48106,
  0x8008a5022e5480feb27d40043c08162a90000d882ee03b30400080484cc003a031ab8000c9e9c10001207839c003c08a02590000e4808c0fd0c400040800089080014b01fa9500260e2888003cc38e3000640800e59249078806802b4680030080040f0072988048080003b361a38805a0822e7900010c805a09b1a7100002080060225c4000c080783500040c808a08f1a3500002880220808a1900035480ae080025100cd98800208006b9013754803a080098509e91080aa0b8eae300000480b4080a0fd0016dc801e091238002a092144000a0e3df000140894721000028801c251670002c2511f801920801b7f00e20c80a8080e9e700010c816e02d8f8004208025cd0138ec816e3bdf5800a808015c5011548818657331c00d208000dfbd0818800a0e15040024034284004e08098290001b080080800a7b0c9f40800408703570001988090872628000c,
  0x9255002540803cf7002128806a1321ec001a280780003a570bf4000e084890008e38bd04001a080008b237620800c0b2a445000008800c4f83d0004008026ad0156f080720830b4b0001bc802417301c002a03c4b000625f683401080801915005aa4802e03cfc000980800da306c6b081c20f2c9c03640d0e0c00324dc260003c83816800060810e1d003ddc801208096cb000278802e080181d01115480a402a7cc017e05a858003804e68801c04ff278002a080023b430a94801e0800bcb14c328802004fa68003408007db1293908044a7c9180052080012503090c80321a2d20001808014b125cff080340801e8f001428801e75d2e4003e409f100052c24dec003608000f15bc5008002072b8c00c00800089052dbc801c0807c190128f480020d9f4000660241cc006c4f99cc0070,
  0x11fef800ba0800e87132aa48012080041b005d30801a0482fc001e03a760003c0456f80042058034000a080bdd1001b308008082278f00008080708219a0003e0800cf7013964802a0293900010321450003e89137400841cf5bc00180484ac000608023630b2310805a08235c700007c801008008ad0079a48050053714002833afa40018448efc0026047350007608001fd00c51c803ca63164003c080059302961c809e084220b000158809620b1840018080020b090d0c802431e58c006a1d5f2000380802755007f3080720801c7300b83c81000803e23002b5c80024cd608045608020650014a4800a2d7848004e0308f4002a08046df011298800c08009774d730080323248a40072080cb71002a38801039a84800240800fef037050803c02dbb800c00808fb300028880c80800397080045d00bcc900821c4fdc014a,
  0x800e270194b0802228e1440012080949f003e888020081e7150008f88010081542b0023288012080016700a5cc8014080a76500028c80ca080433300331880860fefe4004e08055b701e94080300803347004e20800c08001cf01c9b8802aabea1c00820801f7b053eb0801808702490000c0803c0800a210098e880600800233cdd628813a2ed6a4004608bf2af0000188032080092b0020548136080014b0800329048a39000208055850076fc803a0912c0006e080b8f900a40c804810d5c40030081267100156481060800c5b01a47882700800137126dc8824e08018f500803c802408015cd000c4480760db378007a08b245700006480640800aab847fec803608e667d000030801a083059f0000dc8048081eae50002a4800c083270500010c802408019fd003fac800a080881f00ceb88156212ebc001486024c000c0c7adbb000004800a080e177000138803808030a302bfe88052080247d04370480ec26cbb401305dae0c04740361bc02be,
  0x22deec0090080792b006e4c8050027cec00700877bc00120800f0d0b3118800638c2d40092080013304166880645d59d000120800b93004284800e4bfc10004e080099b2cf81c804e08044a100276880820ef10c001a3cd460010e079c6403a208002f515d540805eab3624047a08f130000e9a3f04009c0c7ea4006008faafb000014800a080032b08003e50093a9000e080018d08002cf0120a5001c08fa3ab000054808008000fb080048b019d5d003c01cd2c000a37e2b80026084896500010c801e57aa00002a08000d308004ff048a1d00460805cdd017ca0800c2f8608001a0800fd902c494807e02c2e8001c080006b035ee080660803eb90334a480180817e570025d480e008003f5012cf48058080002f08000ad06b275001e08001f3a9e318804e0805897006d14800208008dd8cfc08803c7d8de0000c1203e80222080013d08003050486650066080184d02efb8834607ca7c02be05db100050,
  0x1e514006408008bd54ab3c80200801b4f00102481682d2914004871081c002808005a70bfd6c801ad65628005e080060d007af480240805917008f34802a080b76d002400800c3dd5c8004208045bb00dd0480e00808e6300056c8148081e6d90009b4825a0813ef10001a0813608131950034ec806c225444003c025854017408123e900098480960802ab9000ab08008080006b1e2480801e0894fdf00004c804c080363502676c81041d66d4006a0805789004590819408056ad000338804808001cf00a98880a8080c2d5009b188082070464003e08003c7004cb8806c0621d0000a08001d32bf8b4800e9dc6c0001615438c0114080091d114fcc808c40135c0016080e3d10005e882f608008bf00850c8036130cd00010024bd0008a07d09400d8080032b0093b482e258d6e800740604c0005408005f300bc3880760843cf300003c800e5713300030041b700052,
  0x800a57010b58802209326cd00000c8024019d34003c080050b007e54803c080043f024dec804408842401f6081064500106884380fdcc8003c080833f006540828817ca30002c10daf8003c081a1c5000da0801e069e84000649cb5800420802e03025cb48024080201b044f0c800a0cf2880008081e1cd00159880360231ec004608a41610000308048080041b0d0fe0805a97ce84003c0b5a340026082e921000358802a080ede3000434803a39efa0001a0818d15000164801e0801a2f001330801e08000891cc994804608000537c58b880924dc4ec004c08000e508001f302790d003e080454100b7d080060d4e64001808075fb00994c80ac02f934004a7e8618002a0803d210076ac805208011c5008af08200080ef9300017085d09bf450004e148afc0094080009d02415c80380804aef000c4c800408000e5080013302151d00021b1ed0002208009f700c2348026063aa0004e,
  0x92eac001e3a0e68000a0800593292644804468f59c000a080008393e4788018104b98003008088f3000948801a0686d40010021024000829726c005a1003a0001c08010910026e8803e0f6b24002419cfdc00ac08034ff010e3c800202ee68006a08c3940054080303b004e9c8024080023b039a14802408006fb015f6c8036020970000208006df18e3a4803a471df800c80ae30bd00000881748c15e0006408000e5080011b01984900180801af30013688086160bec068a08000e57b2b4880a601b114001e080071f1aed4080180801367000db08008080222b01ce80801e0981b610000148036082cfb100021880103883f8001208019b5012b7c8084146bbc00180807a9f01797c803602f3d000380804613006e8080dcbaf678006e05140c003a080122905e72880b00ecc1800821bc4bc002a6e49c00002080038f00ac348012,
  0x2c0554006c38979400122866d8004008436a900037880060ebbe4002a091488004e08013c004208000f1023fb880a80805273000b588020080a5801021e6d7c00c0467294027a095de310000308002080169322a89480700801a2f004974806c20f274000c081bfa7000114800608016d9017e508042529fec00aa0800d4f6b3c4881c803aa4800ae26138c00243393d402460814a1d0002488076021d2c003c0800185043fbc8018080813b014e2c802c08510a1000044800c080aee90008fc802241b5f0004e6ee6bc005c0826dcb000db480546fa664009a01aee00038080059303aa30837e2dbe54001c080032b0247d4800803eee40034170dcc002a080541900063080060d2c3c003685e52800428a066c00140805723000d1c801e080047f012590802808009a90ee80081be080804700229483dc7b8ae4008c,
  0x802af1000ed080622b3c7c006a080023301f2a881f40800b29005590802a082ebe5000334800c080115f01cd3c805815462c0002043e70002e131ed400d4bd53bc0076047ac0001808003a90146d0801208244d5000bf4802c02c7d4000a095e80007e59fc7c00020800ad9012080805a080259705b06c80a8041fb40018081df4500070c80461000a130036c080240802b4b07c7b8853608001bb227854824423d1bc000608003fd010e78800208153e300095c800a270960002608157450004c4801210de90002807b7e00014054a28005e080129701d82c827c080872b00069c8014093b79100002c8004080079d02d9e4802608273470000c880a2a1d02c00244f729c00220a55e80032091a54d00001c800a1ce9000050080641500106080ca08003ad0b46fc81b20800d2116584880480800ddb157a48801c081154f0007e0800e171e9c0042080106900e20083f6,
  0x801df5001680804e080e2cd00023480ce56b3d8004008295670000a881380800595545808800e08030b900b72c809a089ba85000048802a080009501f20c8048cd770c00b6024f88004e08e5a3f00001c8096511d90007811e300000a080904100270c80380805f350020b48006080d3fd003d30800a08095cf00cf54802608005273882b0801c0812f35002328830e0c9364016808004810d4ca4823a08259d3000958803408017ff0041d0802408000470d8a688068080a49b0047d8802e0293c4004eda10000020030ac000720812deb001e0480ee0802e0d056100802604199c0058045abc00360867d800142e85f000520d76ac0018080003b164a6c816a12a04800782855c800ac0800dff042780820608d0040004c07e24005402fcdc001a0800281184ab080762c463c000c080044f0127ec800836ba3400589822cc000e1c2b500370,
  0x80467f00163080160302c4008c26c1bc0046828060006020376000020800fd30f157c803408007ed00957c806c5d49a400260bb4b0007e0e2f0c0040107a240038085dde100010c8006171998001802ea4800060ba914007608010930337b0803c080038f013278809c08016b500d08080aa0929740046088791d000060804e074bec02303e5d8400d005661c00500800fbb009844828c02d0e4026a0800371006d388054080013912f5108018bfaba0000208001cd00f8d4810e4e0e80000a0805cf900920480c0a0b36c0006087792100006080567cfcfc00720807e67002890800618361c00121c7ea0003c080138700140880a60822a89000b4c807808480d9000264808c0ae9bc023e0819021000198800c0615c0025404fb28001e080143b0017d4800a08c63b900007880e06e2df8006a06dfec005a,
  0x80098f2c4d4080dc0800f1734c7b88078080047f04b438802a08177dd001944807e0800fb33008288018088eb6d00004880200810489003f38804c080015d015cc0802a08017232ca87c805a05b458001a2b1494001e0800a6100869880ae080864d0041a4800a08005cb2bc96883d201f98c008608092c30016e881122981ac01e60800bb90015788018d5feb8000e08004e101df6c80421949a800520802a0105abf4806221be00000c34005800d20265fc00a20800c7301b100807638877c001403d784000c0803c9700395c804801bed40018080521b00171480220880dfd0000308060080a535005e50800608016f7024804802c4e1d54002203613800e629a0ec07d811466c004409b9a4900001c8034062cdc0032089533b0000c8810c9031800020080199302cec08030091259b000020804208550cf00022c801255d2d80016a8f894007e08089c3009e708050,
  0x3739400b2148278000c0800e6b003360805a0800b3f002bec80ba08013270080588158185cc803e80800cb50c2c2880984c685800180836013000188802e081b52900008480260973d0000c023ae8014415acd0005e0462cc01a61feff80046080006708000a7066dbd00440a6ad4001608005800fe511a5c002208000831cc878809e355f3400363926e0000409bb98002c080042700b4808030081d34b0000a08028080ba7f009150801208053ef000444802a14782800480800cb3056c58800208046430279dc80ea01ea70000c08003473be13880528e3fd4003829d8a4025c082076b0002dc80a256eb48008a0801e2f0123e4800808006f7033914852808003d70097f480120800cbb01fdf0800408003a100442880020802a13001bd4804c080fa5100300c8018080275300c7d4800e080406100de40804608686d50000548014080187700546480282f0244003e,
  0x8006d3037470802a0801d21000d5c804808d90c006e2aacf001de08011a7057774801e08006d90064c880122df57c003e0801837005488801c080b303000e40800c025e18001408001bb014f00803a0800e570025ec80360cf9600026709f5400120fa6d0003408000a705ae888030080011559e03880960801afb00804c800c08391f100021c8014a6237c0052087c52b000108802a080082304359c806c097f1170000248008080a2af00193c80400806d5d0002f4801e0383a0000e0e152c0054081b5e100028c80e8081459d0001d483e408036cd009984802a080038b04d7f0801a9bd77c005472bb9c0010021f54003802f34400b408001370f692c8114060004028849fbac00dc3a40ac0050490ce400600803b450159f48058080044f004af48008232ef4001c08021e900a2fc803608022f70048488020dafd0800100bb5a80018435a98009e,
  0x8030290019c0801e0e46040040469b0c01381bc08404ca867e0000161aca5400560800b99005468805e3363fc003c0ccbf40014080022300802480240c13587000004800c1000035a6cf34807208048cd000dd8800408000e5080023b02dd81009c09d78d50000188014080035b005660807608003d703cfe480066dced8001808001df0800277033b290110125d08006008078a1004628801e9b2bd400640e4e1c000e0800a67001588806a0801f990056f48014a22ac40106035c10003c019ba800300fb7480032080031d0c0454820a209b6006780800623362b70805a01aa34000408023e300600c80080800f6b0e2e64801c080125f001584800c080df4b002ea480620905f00010019c50004208007c300468c801207b678003e08002cf00edbc800a1303f800ae08113330002dc8014080247f00061c802442a39c0064315a74008008005fb00c34c800a,
  0x81d965000a1c82bc21ce94015c08044ab02106c80aa080062f00fe80812a65690400f004a664011ab51028001a0a73fc00100815065000534802408071d10004ec802c06f754004e0663e80106080d721000b4c8014080246b00601c80402d0a44004213d1f000086517c00084080abc5002e58801ec38204004e08001cf009b60812c080032904b8d8821002ab980076080a24d0023948252080107905104880480801ac9081528800e08000b302be14807006faa4004a0802231001a4880e2137c34010e084eb8002c08001e726bd00821a0900501000024802a0fc5b8001408040b1001cd080120800151181ad48006020020001802f890012a02eeb40008b5ce74001008011590ccdd4802c0800119019ebc80400802627008b14801e08006b90055f8805008034af002d58804c32d120002a0800b29004a4c802641fa8001000802803016c8080e0,
  0x21bf6c00586c906c002c7233ec03300800f0b002c74837c0b042400e4540dbc001419899400340a7d840066080bfe3001b60809008032b700204080180800edb016f508002082a8b1000164806c08020290430dc808e08001e7080026507b3d9000e46540c002a579ba8004808000addac6d880100801c4500109881920800161023eec80180392ac00740330a4001e395f80002a8e48ac00a608316e7000060806e9f280c003608006cd006cc881ec0800d79001340824a0800241097af4827842871c007003e1e400360803059066a50802a04266c004408067e50045bc80ba0800907015b60808a0bf4025000004803c08009c700c604800a0805491000600801e9a8f9c0042080004708003590408c1007a31c16c005208a8e80128080871d013e88805e080017b05a26480200819e8900028c802e080009508001911860010018035cd0000e080399100417480660255580072,
  0x800a9f00a1c480060800fd106417080364d2bfc0048080a27900102c802608392d100008880181d8108012404215000bc0894e83000098821408003b3019290806c0800101080010d02728900020284fc004202fd5000580c3ba0007a080024b047eb480d608002e70285c080bc0805d050002c88078584ba802b822356800a0086c25d00013880021934e4000a0383100066080038b2059d4805a33dcb000020327a40036080e93b001ba0800408006074aa018803c0fb52000a2610014038098cfec00b808097250097ec801e093171d000030803237e14c009a02d6d800720800955010764800808149a500105481a203fae000c205d58c00ba06a778000408010850890a0802a08079c90039b4805a08005fb005088801e0b9364013a02e07800540800cf1111800804e04cd2400161918c8006627d0740012080b8f90046f88032,
  0x8042290073bc806e03d9480034080050b81d740806e02415400d808463403a6d0b048003008001bb0800265019bd9002a04656c00320800a63009cb0801e08110e3000d3c80360800337bad77882f4080006b08000830221c1017a0d2314003c8e90b4001e08b048001c08000c5cab2a0803608713d500006c80364e5f88002a080012523373c800c2dd59c002a080040900409880120808ac1004d4c80480804a0f001c14803808002f9080058f005b050046165828000cd85e800020080009d318640807c0971d91000018800c080010f01563080180204000068080ed3d00097080f008003d106bab080e8137b8001ca12ade4006408052eb00ef1c818c022b24004a08002b3186098801608000b30800265169735017cbcfaac017a027220035e08001014df1fc80140807a05003304800406ba0c000802c3fc002a08016db13cab080063fb4340016080062b024768802601bae40058,
  0x2a5d44008a08003470d53e0803c9b62e80004a9a0a000182caff0000608060df025fec808c0807b5f0033c48040080201d064b8480fc0ce43c0036080011b08001af1dac79009c03921000c806176001020800cf764985c839a08000a7080018506a0690212030944002a04f5d000480801979008ea08064080033b0fbaa880c622c7f400da046168001e080055d0062fc801e577060000c080ac39001a7880480d59b8003678ab8c000a02377800064d2a040024080121f075bac80500801069470dec800a09597000720c599400a828e2ac00b00807af50001e4816e08025e104814081180b703002940802ac50aad7880c8081bd3f0003f8816602e344007e080004308000650f2e5100d20803dc10261fc8018023cc400320800b1b0024e88052080060d00f1ec8056962eb8002a0861bd3000044801e0810c69003bc8800a0cbb5c00320806f79000b0080be,
  0x132120002c03df8800280800035080006b2c90b900a43e18f000a00a5b70015208001670ac4cc80ae080217305065082ca0818c9700019480cc0270dc002a99ee10002808097f7010020804e0800c0b0108848006022368001a08356e90003ec816e061b98004808012c10c2668801c080cee7000d20800e0802141000c5c80300807ba90053ec804c01a2bc005408141f5001b2480740809feb00378480280813d33000f6c8018080229d001fec80064aa7b0002424f7f8000606a5cc012627fe10009005c6d002820213cc04be6eb930009008011832b5590802a080402100067c802a07a818008808002cf1b4c688140a48d18001e06940c000c08003df017b4c8036053f380046022c5c00500c03d4002e080db1d00591080080aa080004008007ed01080080307ba3e0007a02363c002a9a2aa800040801ae305b890800e,
  0x73fc38015608018ad0049a4800e6bc86000720808ddf0030dc81cc08001150360b482b4080110b0b3b6c806c02608c0016136038000608710350000b48020080094f0183ac8016024d8000180809043006ab080324804940088080a27d003d8c803c3df344000e0811449000268805a080099b00230c802808006d30027cc800205bf40009a0806c35000bdc800805d62c00520801a23018f78802c0800dfd005b0080dc080046300f5e880cc0802c590626d08056089a89100005c828e08e4a801f208012fd0da8f48102083b2d900040082580801ef70cbcb0807c080227f000a68800c02214000120800b5da2834c807e0860a000840801a0304cba8802008004bd00353880168db5740008022e1c004806319c0058081b03b00129c804e01c5c000c2076eec004c0801d230c795c806603463800120800469054894805a08000e508002a5023a0100780800049227c7080a2080159b0013448156,
  0xb0604000606a1e80072084760f0000548006125dd800249aefc00002083013f000124802a082cb8016c19e210001e0800e1d01edbc807208117050008d0803808024df0be70080be080134505cd6c803808003050091cc803014f354002430c73c03720800259008f4884d208092d5002d84804208024bb0097e08020081c1db0003a0804804d2700030b217500016056b14003808001070497b4801808006a10453a480060804627005b18800408000a72ff070803c081005d0011b880680814b5b0003f88088391998005408001990800727009cf1004808035d5003840804e5438f4001abc9cf000a80800287050660800a08033cb006ad4801a08000c1025d38804208007c3497a34800a080232701c2c0801e0800a810024b4801a09d67000580800281046b6080020802e070018ec808208023e306cc7880182f3d780122021514005a0804445004cd080100800dff1752f0806e0801aad16858c82e6,
  0x80006b030c24809e0801c99005b4081980804ed1007a50825808006492fb0a0829ad5ec840022080015d080016f0111d90006080025701104c8018080602f0002ac80cc095bc6300000c80842d08c400da0809161002d88802810000432266c8803002e9c800d20800d2b011c4c808c08001750c529c804e081263b002c5080400af53000600206d000240809311002e388038032578000c08006ad0529c0802a04c08402ce7bf2d0006209bce210000148028089f53f0000b480080bedb400100800295731604801817fb1404ee0800419bfb5808012080027708005e7005b9d0004db8b2c008a731f4000d472a6d800582689c800721e46bc00300826a13000954807a08010692063f0806c08037750026c880420b1214004003278400300d2474004a0800b112a6da0814a21377c01f8d8acdc025c080096b010a34802408146cf0000fc802a1522c8009e110f9c0064,
  0x80313905e218811a02febc0002034f60019008037a900414080560800f590d2c9480041ed71c0078080025901b90c815814152400f608001eb037900836408010c102c958801208000c508001cf014605000c0810d23002f4c8024081e6970000e48068089baa100005c801c080b9030003fc801e08247030000f08032081bec9000104802a5a4ef8005260105c0042080101f09d8f080260800fef4e649c80d20804a6b000520804208010b1002be4802208053db001488800e80ad6c008408005030895fc809a02e38002004e3680004605832c006c09d704000608011e72d02108008080013308004fd0206010028019a1000e40802ab9011b98817a050d3c024ecb3a38011eb277fc005a081f6270004f880080801393003a78800a03ee14003e4ed2c8005801d478007802803800300800d8d0f38b8801e04acf400080fff04002208011ef1a1f4880020802b13024e6c801c,
  0x800a57482c7c804408039af0014e4801881ee7c0064556f74010a080095904fc0081c208125a1001084816e1293e000400800e3b04032080d4080047f055118801c055440002a080c1150039e48030084280f000084801439b56c002a0891fcf00005080840802a4f000f58801c2933d0003c02fb98002a082559500036c802a595ef000748afc28004607ef54009008007bb022a34808a09426a9000018800806c2780096062b4c0118072a740216080022300ff90805608002bd462d3c8036085466b0001e880a60800a6103d11c8086080078d00a3008478080083302d570801a0327740018019c3c001e1cf5d0004008d02c1000030800628119c0002080d757002260805437e65800180805fa10003b880b4080bcb7001060802208002c5005ea48096080062f01e99080141a44a8000c061550007208001e7016214807e02e6f0011208007b501c524802a,
  0xa17b6000520d80b4008a080035908003f501cae90014080fb8f004880806c0831b310001d88004a070a00048725490001a05a6f4001208057e502a6688054082595d0002f0801c26c0280062092e89d000034837202215000340800d033655c8801a234c74025208000b501ba908028166e60000cb5582800185fe818000c08000fb0e7cc0805c08001e700df8880340801bd10ec6a0801e0841f3500006c803608223ed0011b8805a55ed8c002a08016252b2e10800c046a5800441c507002100803143003df0808e08001bb008ebc803c1034ac001e0802ce1022ce0806c080051b00bc28801827b0e8007e01eabc000e0fecc0004c0801fb500448880360ad094000808106c700222480780b543c00ca0cfac80026086dee50000dc801215dc58004808730f3000028807208044a500633482da08001cd05f5b0804206dd9400360801e7109ba608006,
  0x80031308004c100f67d00b202eb4800d208000470aaf7c80060708d80024080406d030de0800c08008ad0086e8802a05799c00800800d2b018d54808826061c001809dd7c002017c02400041889dc002a08000291939088032742dcc04feb0ecb80220080019903ad88803c02964000065d5694002c08008515a9b0c81428ba7d8003c080b3e1003d20800e38ad84001008003052ad9d4802608002bd73ec388058c193c8002008108110057e8804808067cd0027b8804c0800eef0012c0805a08960d100003c803c08005c91dd51c802c510b140010085acd900021c8072080349d00a1588006080096b0022ec805a7d638800bc1b728001143b59a800b212c87c035408004a3020dfc8122046d1800a8080083f01a63880760ea36c000c08010af00b574810208002770800455007ad1011c0800c6101140880f0120dd8001c761fa000123ed4ec006e,
  0x83693b0000b482120800259047540c0fc0801f0f0608f880064e91dc0004080055700969c80480803be3004cec801808027b3007adc802c07c3040064080238f007cd4801a080204d0009a08004d0ec78003e077c3c001008025f7028adc80a232e818002a02d684005a08002ef1579b0801a,
]

theorem S0 : RSFrame.seg 52065488000000 52065488997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114014154550045500455144500105514005104141441000010044401504515555410145155555155555555514515554555555555155555515555555555515555554555555155555155554555555555555555555555555555555555555515555555555555555555515555555555555555515555555555555555555555155555555555555555555555555555555555555555555555555515555555554555555555555555555555555555555515555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065487991808 0x0 D0 7661 = true := by decide +kernel

theorem F : RSFrame.finOK 52065488000000 52065489000000 52065488997814 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114014154550045500455144500105514005104141441000010044401504515555410145155555155555555514515554555555555155555515555555555515555554555555155555155554555555555555555555555555555555555555515555555555555555555515555555555555555515555555555555555555555155555555555555555555555555555555555555555555555555515555555554555555555555555555555555555555515555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065488 * 1000000 ≤ n → n < 52065489 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065488000000 52065487991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065488 <= b) (hhi : b < 52065489) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065488 52065489 RSData.cov b hb hlo hhi
