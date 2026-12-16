-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999901
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:34.557543+00:00
-- url     : https://prove2.me/submissions/e09bbe2b-e4d1-475a-a364-95c6fc80c289

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999901. Every even n in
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
  0xa9e1c001008009a90233dc80de080005924c750803057b130005a9417b4001a088f85700003880601aa9c80016166f7400240802329045fe4802c0607b40028223fd400420806485005cb880020f521c003a0804f49002b50800e01f3f400a8080008908002ab0512d50036039e0800102e4208004a037bc400360289b800426ce234000411c9dc009608009e3003900809036ea6002ea085334b00003482b60803ea1018720810a080599f0268fc832e0813dcf002190801215354c001804fa64001a559948003c080146b158150802a08022bd00082c800c070a14000408008c300ea3c800e089ac61000020801216b4e40064080048b01782c801e161598003e080099b5721c4801208008e1108a88800a058aac0018019efc001e01fae8003608001a5013c74802003b4340058187fec001e8e05c01624,
  0x80e071002830800c08005770051288012080d2fb0019fc8010920ba4005a0801d2100102080901d7480001a08018851372dc8028049824000e024ca00030302c80006c0800025080010d0e0349009a7d64cc00260813feb0002f8805e080023b1fb5c4801832dd7400020800a670015b8800a498d74013a08028d5011810806008100a3000370801808039eb01b7408010410820004e0800bcb0d9e3c801808013ed00392481700800ed50157348666049df800d80804c990147b8804e39e444003c027f140076080275303b538805c080dff10001c080120800b9b26a994801808019ed0756f4802e0800137080020b016531000c08000ef020dd88012740d9c001208011c3078cf080a2d58c34000e0676f0000a080031d8db52c803c081bb690007a481260269b8005034085800ba0ea5e40096340c48031602fab4006e1c0cd00120b505b00364080078d1e0258803e,
  0x80160f0a3fb080063691a400660800c0700700880140802d1f00055080ea06812c00040a236c006008003b374525480560b05b8000c0495d00076080006508001150a32b5004e08614dd0000a8807205190c00321919c0003a0801b3b03906c803c080024b0065f48044081556f000bec806008077cf0006148046080019100b88080e60800e75006fec81da08091c100a700801608003b903a05c805c08008f9001bc4806c080be8b000fdc80d6080015111161881400803f910208e88216081846700031481c80814ad30001b4802203cdf800b0080122b0458d8804c16b2a000180801d7d005fd080900ff510001e080292300057c802017cd5c0090080152900561480281163340012038ac0001e08000532b4b7480621ef140001e02f40400820806c97001680803cc4f0680138080ab0700157880da080e22b0044d480be08056390127c8802001d9d8011e073efc048008001cd0173f4821e,
  0x800fa1080034800c0f27cc004e4486f800120a7c6400560806845008ac88054056da00042080615b01469c80240803aa50050b48324086e7eb000034857c08051df001e44806408001e73ab5f4806e08010392009308016083a853000294805a048030002a080177b00141c801e059580000c13690800080580d8003a08013af01809c80020800649536de080820801093001254801402c6bc0016080111500277880180804ce7000dc8800c08000c50191408110261f200078275ad00016078a74007808002a103f1a480060800fb50043088020ac1fd8002484bf80001e0801aff00103c802408193790000c4802208001a36c75d8801a399b8c00a008003a900b55c80080802e2d0009a4803003ee0400a00842ded00003c80080806dc300c26c81360800419b4d2a885540a4890003a8d6c9c01bc01df34002419512c000208001a500aa98800c080c293004b208058,
  0x63f43400041a4cfc00a808009ad00305480b00802ce9000c7c801606ee38006c0800829004d70801a080052f41360c8010036dbc0002361298000a07d8a40044081b6c700026c84128a700802400801f9d0476b8821c0800137080028700cf010072080332f001404808008013eb01df7480fa083fef900034880480800b2d00be38801e0803457060c24800c086d66f000084802608195a10000b8801c08045610029408012082e625000114801a08015d70010d8803008004b108007090039c9000c8134700018080010708009a900e541005acb51bc0006034c00001c08c3ab5000018801ec5942400625fbdd800900806e8101e3b8810c0820bcd000210826c0801a110008a8862a080059f25e464803008008db00fb8c801e08a9c01000038800608006833ce194802e08519d90001e0801808064a3009e10804252560c000c5e0d7c00061e3f78003808002c500bd088028080232704ecd8805a08113b70009fc8012080007f08000a3053eb10012,
  0x389ee4003c08018ad0025f4804601ecd8006e080bcff005d94801e4be480006008013bb017e408006168884005a08000b50e4200803c083be1f000118803c08003f50a5cd0805e31ab2c008a08364002900800c5b05afe0810608021403c238dbb0001603578400240800cbb001eb480aa06e938003c08dfd6900005080160801933005ebc804408206fb0000dc815408c67c0026081b02500056880420803dab005ffc80220816600036b9981400020c7b70002808003f100bbe0806c080060d039d088002080e68d00052480b808082b100af74805c080095900718480c63812f003e4083c71b00050880e408021a1055100824c080009dc7f58880340800115066600800c6465a8004a18058c00460828dff000138806608006f7003f0c800cd9c38c00fcb7d6d40032083c5d10000688006a0490c001e0800347024f40801608001b7064d6480420385500002,
  0x1b7740014080044f44c884801c0800b8900e1e480681ca204000c0805cbf007c94807e08001f36abd2881a2084b6bf0000cc821808005e7009fac8150378584002815174c002608059b30029488004080078b0521d0801295de7c00323d88f8000c0804553017e7081d48c598800c00b6d5bb00000880de051844007e081dfed0007d08144c14ae800c60809725002bdc8028023184000608087f7003360801e5bbf9c000c08007d3004bb48026080a213002140800a037eb400420802ba50010088024781fe0001e081a1730006cc803201b94001ae08506ff00003c8228031f2c022806d1ac013208090530001e0807a08010a500226c803a084967b000348809e0699d4004808048970017fc805a78a7a8001c46be40000c0804bcb001ba8802c08002a5008a10804635375400140801f8516450c805408001b701858480068aa3280118080113900ec58800e,
  0x8048070007a8808a080011b0197b4800c03d0cc000a08020270046c880260898a1100007480341be61c005a0800071080015b04da3100080e8f400010048060004a081bd2b00151480340800151da3f7c805435a84c00c60800503350e508078080160719b300800608003e57cb4a480385effe400a808bf89d00004c81c80800d8701bb3c80660800af300c5f8800a08002f90071ac80aa4ca59000de080d32b006c1c84860b484800a80802c3901b538804c08017d5254ac0803008040df008460801401cc8800340805dad001bf0803635327400782719a4000208003130e58d0801208011f50035cc804c09988ad00000c8024080018d02e4dc8072b394d800260800a9902446c80283cfe7c00620800095025aa8816c08005d51c803081b60e934c001a081b42b0003d08010913230001a08002cf8953b48034086ffad00014480660801da71057f880a401ff60001e080020902fc6c802808077a70012e48084,
  0x8001cf08004a900bb450026042ff8003664daf4004602ae70008408f7d80026080121f002da4801202ab48001808045ef008bb880a8080164f1ab35880660802033042e9c805e0800c110084f0809008004930800617004e9100f204ac0c0180080042d02351c845a07e768001e0800ec300f63c800808004d5046474801808016ed03a3e48004080c59b00084c80380802ff50034fc80280801ec700255c8096ac8e2800060801e950034bc801802b4f4004208005290800905003409008c5983f000fa3977f4001420ad3c005e02a3d80024080003d22ecf0c05c0829023000ea8803a080013710442480020802a550158808016205884001e075d6800c82ede58004e039344000608005ab153ca0804c08070e50090a8800608008f9b40b0480fc0249840020044ec401d4b560f4050208001b10111d8805a08035a1004bfc80240801f97001284800c0ab5ac00066fd4580020,
  0x80971500288c80f008005ad003ffc803c0954fc000c5dc90c001a0800115041060800c08009f500a618801c0819f9d00021082160518f400020802ab900076080540248c80016080bd4f00030c80020242080052086373300018c8026081b031000298817e2098a403b00801933006f348096080156b003530817402271800660afdcc002a080107b13769880240800f4d001cc08052080076d878c1c80202f779c00460800035046590800e8d835c00422a51b0000a08003470665dc80061459b000fc34c008000608091f900bcc4812e080026b08002e302df51001c0800f53001fc8802408240a1000630800e0860ba500003480060800b3f00260880c40800097017e80820c0f137801de02b86c02d608000c708940080a204f5240048080247f002394802a1d97a8003c0327600008081451b000790801e0820fcf000094803c08067df00022c8024080349d039374800c083be150001548154,
  0x8039ef000990800808000c7023a80800c080944f008be8801e080307d093c94800a21dcc8000608013ed001374808a07ccf8000c080089b14ad20808c315998003a03263400680800dbd05b6b480a8080010d017aac807c080768b0027cc8102080398b00dc688092c6bcd4000a080008b080010d0ac201000e0d71c40010562c2c0056080733d0007e8818a08000830800425026cc5023c5e5efc036405a62400360802813002808801e0801d1b00b10c8012080004f06b508803e080ac39002374802a412a78001c210e70006e080152500d12c8042024230000a29dfcc001a0800edb38ca58806008001330552f880400802c77000c1880621216ac017e6c3618001408009ad0044e08004263b38003208002f500d724803408001617298f4804a08033b906abc880302b3168013829ce280114080975b00334083d8c6cdd000dc698ec800e402079000320800dd501e04c8094,
  0x3f57004d01df810001208002871363fc800408011d1036d8c800803a34c0006054cc8001e25cab400226a5138001e080095f0175bc800c080031308007cd004c15008601c0b8006a602d8400ea08000e521e16080380b28d0002208116ad0001ec807e0232b0002c0c650800281ef318001a0800a63001b04801c080149f00246c802a0800db713d02880ec1213d00120080015d08002390773b1036a152ea4006208471230000c88076080009d02fb74801a08000710255e880100800355013d5880e00801085001da881a40806c05001bb0804e34472c00fc0807a2d00aff4802e022ce00020102620015c04ee080034242d00000c02353800380810007004f88803a085b50d0000fc800e08000fb182f48800a0803e09002b448078080146b00dca4807e064b480024080004308001150ec7610072080033d014a6c80e0080006d061bbc84c63f9150004407df4800ac,
  0x29a28400c62ee598002a080e2030051f480c6092408006a083ea8b00005482ca0800493ce1fc0805a04a28c00320805a01001378810008293a5000198818208004cd92046481f802064400ee080faed004698807808003a9042a98801a04f954002a117e20004e0ef3ec00243548fc000a1b01380018080015d01843880200577d80036d1a9ec0022284f28005a080d43300011480f008000b508000c501563d039026d23400120800cb300e670808638cd4c00481dc30c002808000e30f6c5480ba08125cb0000f0805c0813cdf00023881481bc85802d80b6431900000880421506ac00120dd39000a20806f850005fc8024080549d002ecc801608003b900af38803c08001f70249c0804208000f1021294802028c79c000a08000350651a8804a0800bc303160c80180800aed002434802808741f700006c801a0d15a000820814d8500063c810a08003d135a86880dc,
  0x8165b30009d8800202410c0010080138700840c80021149a0005a081034f000f6480ae080025967855080960485140046048b88001e08012710027e4800e080e879000f80807c080066501d3e88056093fac00341831d4002c080045d0c202c80040800647038094808c0c88cc002209dd77f000018805a0470dc0032378460002e194cdc007e081af8f0000a880120802033088b84807e13a568007e0a405b100000c83d4cd417c0030808bd40066080037705aa888010a13f8800b60802a970060d480520816c370001f8821805160802c41941700078567f80002a0809cbb00b2848016080018504c20080488cf790007e39c54c003c080bb3d00198c8012021168002008023830007a88004080217d01341080600f48300008a492c0001e23e28c005208006f709312080a208016250082d4800808021b301c91c80040801d630128648038,
  0x80026b5b46c4824e08002e704541880100806155002a788042031fa4000e08011c317aff8800a26565c000e08033350702f88012080af6d001cfc800a4b21c0004e0805e8b004224800c415e24002c081d42b0005ec80ee08008a5005bf8806c0800013080006751360102ac08006a106889880680800abd0214d88016268dc400124a0bf8000208a02cd0000648018080a057000284805a0801e130009e0819008000d301ae8081e8711bb00196031e6c00d40829a8300071c80660805dc70088d0805208000e302e524800e080364d006050807c080a88f0015a880120800a610144248036129b88006e3f83cc0054080c11900032c807c085cd4001a0801105053c08802a10000137fafe4801c08015b5001bb4809208091bb000c6881cc079fb0009029ea10000c07c3f800020855dc0016168b5800fe08003f51eebcc803c083bc8d00004480fa0805cbf00ea0082f008037ab0013608028080170f15c9308384,
  0x800a31006130834c08001fd00c2e880187a5368001eb3ef44014008049e700034483b20800e8f036348805607252400b4082890300026c801c37dfdc00020801073002ff880040803c1100051080300250b0001a08112250001348018cea3a4002e08004698ddb90808404d328004e19c3a400aa1786b80028080a3e700a8a88020031ee8001e0800f5b005bcc8034157d4c022e0806f61000348819208037f700d11c8074187a6c005404da640042080a3ff0001d08022220a7c005c08001f300974c805e0840cb70000488174080004748021082520803a5b000504816805c13c001208075f50011e8804408009050e80d0800c08048b9004898800c081bf790003808006031eac0018211544006a08358070000f0803008089ef00099080f6079c8c0008320944000c0cf23c00900800191010ab480847d2fe400c60de4a801fe34fdd401e4,
  0x800bcb52c450847e080048b00de24800c080096b0040d4801213669800445d18d00034080a42100211880c00800623002bc880380801349059b28803c08021fb000e6080a008039a10014a0804440c268000c0800d01024b808048ca231000060b45d4000608011690028a8809008006a11622088048047888007601d28c000e0800bcf001460803c08007ed174d18803ab540640002c47510000608010f102b31c8010080107902e26c80b4080035f00a3448146080017f0145f082080800017080001d77880100442cc8e8001e080031d02471c80480808fb9001694805e08013430028b0805608015f700ad0c80b808000e30435848054080baf1000b4c804808006df706c8c81760803e63000e508190080075704fad08180478e3000360800a130b0b74801a076e50004c0800d8500c3d8800e01d7ac004208a8980004080016100d410801417382800160894adb00003c805c1f126c003c064c3c004e,
  0x22f78400600839e230003c480aedc24600058083f3670000f0803ccd3bd80002278ca40010084d65d00024c80020800ab5324d3080184926a00022357024003e0af0a001fc080def1000888830c080004905bdd0802a18dddc00027cea1800120800d03087d84804601e61800081d8d680010082501b000138805a64cf8c004208000b3d49d60801408007bb007418803c0cd3c000a00800515008e808096080091d3917dc83e6690f08001810c52800160800cbb00c98480140802ff905c7dc80300804511000644801e0803acd000da8801c080003508000971a6c11006c01e76800d408010af167bf0801608019c71c3bfc8008079b440018080919900128c8018048f8c006a08000b5080016f198cc10030080040900a9208012083e67d000564806e01dce0005408465cb000038803008198e9000d78806c0db100001c080467f02194880c208b493100001c81ae0800851005448817c,
  0x804ccd00044c806608018b9001030803a1ca99400445064c401c6034a88009e080e4af000dfc811209163d5000018805a08007b504434c80060f72d80086080150b0018448006080ae71006ef0837c08004273291a8821208002230aba6480060800347007fb88004080fd6f001e6080120800c91009024804a0879c8004c306e70004a089c56b0000bc8024080b8550009ec8016080007137c33880b60800295078e5c80a8080047f0707b480ee18abf001e2080655f00a3c4806c1561ac0004019e3c004434d69c001e01f20800100800c950d9a88803c08004bd003f90805007d110024a080049d0bc3c481fe0801f85005700804e08029d700777c8026080006503d7488028132d38002c0801f490015708082b794ec00180804937002664806e06302000160800503003264805c6ad20c001c0800133080082900e7550002cc7c4000c6080312d01d68c80361575c8008208242b70003548404,
  0x1fea80084c7a1600018080d50b0002708174080004704099882a608004c1a0b96c800e08003017c3a20804e34518400120800d8d028ca0831808000e504277080160894fc300002480383d247c0004ab1d4c00060762c000200800833003e80800c587bd8004e0f90ec001c08000c501932c80980805e85004ccc80ac08000bf08002390d7e2d0044312bbc01b66f7e9800fa08000a707163480180360e4005c08029ed002fa4801e080020b02c000802eb03f4c001408001b153906c803c0809497009b3c80ea04a950005808022db118680819a08004c702a8cc8058080252700120c804a09db42f00000880d8080235300188880040800779005a908038080bfe3000460800a0805c6f002454805a08e30450000788078137fb8005a080023b00db24805067393c003a45cc6000e60c4bac005a0809de70005e081242e0f6800800803df300c0c8805a0804ed70003f4800a01f170007a,
  0x1a5d20009408000bf34d898801809dae800fe080100f03679481180800aa90035c4803608075d100b2b080420803b89001974802a08001e70c5328800c08000d3048000801e03b334002008022f70006648090a20f5c000a084615100009080c0080038f00e79080ae09f5a6900000c805a080399b033b408056080142101291c802a0304c00078080394101bb30803a08012230bc6c4804a080f835000518804c08000e9d25cd0803e080035b00862c81481629fc01221ceda002ee080123108ec4c80460800167019398802607fd5c00160800043152700800c089405b00004880200bf61800582d19f800240811239000db081a008326b70000708096087165300007c807e61f558027a080a5dd0030e4805a029e20005086e600000402080800380840561000068801206cadc000a143970003c089c1150000d8800601a6c40020196b940016080007f0764a0802624c0340016,
  0x8000ef16d800801c09262e9000018800c0802a6d000cf0800e0da434002e0801567001a58802404cb30002a0800445137c7c800c0800c73036a14803c08089cf006d5c8038028ec4001c08011c300131480660800ce32701c8820a0800d035a096c83662e12980282069cb400500df684005e0800b9301bc7880661c9e54001208935800a2080041b4bb96480020809ba70029608034096ca9f000018801a08039fb023a6480ea0800a9f00265080060a1fd8d000014803441dd1400326595b8003480229000260800b8d00259c807e08007c3019628800c0802a5f035c50801c0801d23018cd8802414211000380adde00036a17104001e0800301b50d78804e030c3400300809b4500247c8064167a24006e0825a2d0000c8800a2247b400500803607007774809601bb4801680806ff5000a2882e208056ad0004dc825ed64918004233796c00584c03d4004a,
  0x8007ed007fb08014081262b0019e8803a080005915381c803c0560f4000c0801d7d027f5480503bff8c008e045318006808032ed001d08803408646690000f0801e0813aed00021c808a0237c0000e0800ce303991c8042283a60017408509e90002f88436a48d1c00500801a1702821481d809d83c009008041cb00105c80240804d27000b04803e1e4198002408d6b000400251d0005c7840480058095b9570000188098c7d908000a080013d1b5ebc804e0941e800a8080026b23d4f8800e080ac4500360480d801aa2c0012020018004225ddbc01f00cfd1402c6080057752ccb883a23d4924002831e08400121a1660000e51250400120805f3b001d608004080351d00049880420802b4b001a04802c0841ac1000374803c2f11e4008a80f630001e0800dd3062164800a3f13e000200806c9b0027a0804208004fd2ae55480ae,
  0xb1b520006c15016800329dacbc00640801421006e1c806e0805f99000c408006080115f00650c8012080b0e9003370801605ed4c004e1ad0780224080157d066d00807008001bb6d07a081a655ced40010080021d006a2c80860800f4704e42880220484440042100001d6af56080e608045bb0018ac83b4080610f0006d4802e08026c9073a108054080f08f000918801a32cc3c005a22e740001e08082bd00084480063c96f800640800551056d3080300770d0001e99f95400480800cc700bdb480128244600030080017b6fdb00803008014331b3120801e11eb540032080060d700000801803721000d80806c5b0030e080640803b110022f88326081d6f9000a7c80d0b5868400c008028d90468248044080044f037d7480f6252ea80046064464000208006a1002648800c416b9000f60805d95000874800a080023b11a8d0800c2770680068068198001c,
  0x762f70001e080275f000d2482e221725004020a336c000a0e9bf80018097bd80050085c5250002c880760800e5700bf0480549bf2d4000808004190054bc804c14e65c000608008710160e0805a897264004a08b32ab000038800403fdb0002a080166d2591c4801408007f703ac9c801c05cfc40062086f54d000028801e4df0e4005a083e5d30000c8817209441c0026043628011e080299b00d224801208009fd00883880c64476540176080360500142085260a26c9d00000c80120803aa903309080260811bc7000724809608001eb0a0568806001f23800221e6ad4003602ea28000c04e6900068080085901876080422cb51c000409f864d00000c804808024430013ec808609065d3000038803008063770249b8801c41e560003c080067900895880260800fef0160cc80a0080015b06f09c806e080052707d60080060b3be4004e757e08001c,
  0x39c234022201a31002c40804417000408808c101690007c0804b31005928800c01aa00002609a6c4001e080215b03ee7880640800e2700fdb080240226680162087e7a9000054800c32ea0400383d480c008e080014b09300080bc97e02800120801a93002dac80426cf1a00024081876f000118802a0800ab500190c80107bdac4006e08000a3019da88004bd1d40001408000173e0578801e3e14cc00060c0d3000060801163012a9c810e080036d034138805a0800c950e48e4816254667000a257e914023a085074f000118820a09af6400be0269b80002124fb4001c10b90c0006c93a20000623226c0006037758002c080fb0f000b5080300800481013c108082127f74002a35368800960800f6b48840c801a080062b05b56880ca08008a510b1a480600800175014bbc819208000e93449a08002080abc1002be48066,
  0x80261508fa288040080917b009b88803e22487c002a0a3018003403cab0001898ade000740834a870007d88054072910000a0802a9700e9c480b608019db135fb0800cb8e748006c0cf6200028846ed00026080556f0091248160080f8e700182481220328c000e8080c5fb0005d0805a08076b700471c817a0800fd3010ab8800808000e9037948803c080023b0079c0802208019ab0030cc805c147a7c01662039580134089e60f00005081ea5a24cc000e080834d00a7e0804c08021b3000bb8801408053e90006e0806618565c001203787000300801d1b07933080640805c8700ae788042ca52dc00ba080019900b31080360f6b4c003215698000c63f1ec4011a08002cf1def40824c0863b8d00003880488b8898002408001af02cbf08034043fc8007eb23aac004a20f0c8003a0800b6f0c0e7c80f008001fd4e13bc805a02571000ae,
  0x25f75c00162ad968002608664f30000a4801008017230033b4800c080050903db6c803c34b8f400140a0e4c000420d93c0024080033d080047f006e65003c0807e29003cb4806803ab64009a082e19b000468811008016f70647f880040e610000900800fbb5c2f2081a00330200042080b3a5001c8480123af0d80010080097705cc58834208006f100eeec80d808026ad004cec801808001b703d0d480d807b93c0042080013d0281408008963af0006608a99400483fb794000c0800eb900b7dc80181dd7ac006608024bb0008c0801208008c301dbf480720801253059158803008c438002808121c1000ca880120800cb3545e2c80480886cc90000b4807a41e7200052080041bcc13a480f0045d74010a080bc3b0001b881540bb9e001ec54f5b80096080039700969c80060616500194029c78030a0800493080064d0034bd00440806b590016fc8024081b9eb0012dc801e,
  0x804fbb018f8480f0028d1c00180804d6b009c9c81380800d1f0ce3c48012082298d0007988024080048b5fa120802c08006adb5103880460b60dc00de08001af7f350080440db2d800780864b800a008015f70b3a18826c1d813000280800d2b2896e080325ee47c0022080f0d9001728807a037db400762467f8004e0802755002c4c8012141228000c080004f07bfc08026318aac0036d744b8001e081690300102482a60eee80001e0800b9b09c52c80580a2509d00000c801402b27400f6026f80000a08a03f3000024805a1000025080009d13db09001209828eb00002480420800bfb1658d0801ea45e6c0074083aec033c0803e6500043c810e298478007608002777f6b24803c2e2b4c002a08018d70154e0803e080094d0e426c803a084cf0001e08018c703828c8066083da800b4080650b004a4081e8096ef0000a0818445001c7480321822a8005a,
  0xd541c000cbfae5c011e366af8001a08017a500763c8042080009d018880805408047e1040c588030cc401800280803e2f0048d880144ac800000c29cba8003a699cb40030025ddc00080801c2b03edac8070c38cdc00684c514c005808002a500f174804256a4e0002c2fd338003c080079d04ed308010038df0001a0fd02400221a7f18001421b11000400802513002af080840802669005868804e083ef5700041480560801f9d000a40839c0805e45000ad883660ff3f4004c080161b000aec808608002951362c88010056c88004208005ab3d4fac801e192138004a0955f0b000034818608035bf004d9880163841a4001809a55400ae0800eb7002a6080060eaa2c00240801f0f04ef0c804e0e8d70006608000ad0170ac803c185c0400261106e00010084ecbb000240801402e598001e17d6ac0028,
  0x695f3c00160800b29032b0880060800a130d2b4c801a33e608003608001c108007c30092750022076c680024080045d0f55b080720801615013c5c801a1b3d1800480801b55007288803c08052930268908036695a94001e08324370000b880063e60fc004e0800241476aa080600e2ee000180e6f9000d208004191e78f48114081cab30003f4802e0801b8301795881b0080336b000d0886d8374d48001e0574bc0026080b26d002db0801011a1b000ae7f26cc0044067174001808018d7007a9c803008108a70016f4802a08083b9000278802e825834001208015430050b880422062a4000ec76a6800222c68a4001e0800083080016101fcc900620800db7100f04800c080554f00afac802408714f700007c800408838c1000054803e0800a61dd7100803c0811e6f001f78804e08072a3006a248048029a5c005a0800eef002f68804003e748048e08001e74f4e0c82266549c0001a,
  0x800ad90585c0806c861dc8000e08147d10009a4801e08004eb740ff0800c0800b1b55b8088004080385f036cf0807218fd8c0002080205f0073e883700f8328009c01fd1002b40967b800f008000670800515034529001e08c80bd00002c80422da9e80028dc2f78004808008cb163a2880a20802135037c74805c08010910037e48010266e5c000886157400220801f51021d38800802442800186db72800060800ed1033f04807608b6d47000060800e0820e40096129f38001c0800c0711fee0806e080869900058c803a95b650001a0b6f0c00a00802b9700093c804e080047f0f738080300800065080022302dd21006c034608000228cf94001c08000bf055c7484ec24e01c038a080032b0107a0800e6229cc00100800599597cb480e0080197900c3748048080c4f700323c807c080013908001c9018c0d00062b35900026a06774001e082ecb700032880240887ee10000408006,
  0x80bbb10007448036106230001a01ae640036080027708003fb01b111004e3af39400843da17c001208038a7016da8809c20baf0002a0431d4007613f890018c9a8228026608212150004fc81c2d331980072662ddc007801dabc003a08001cf0099c080023eda7c00460800a1f8f13f0801a69727c0016084030005c02bca8006c08001d311b84080580801915029970804a35f6b4001c0f88a4001e12e8c8001415a5e0001608088610045cc80841a2f74004e056790004e0800281101ae481bc08037a900db54811c08000e901c24c8142080002f4dd3c081ca1c27ac024408047b1000abc8158b143540048080020b01a5b4803a671910002a02a78c00180805a5b000e948020042d24001c025194006e08004a3003ba8800c080439300898080400800581040e0080142b24180006080009733a9dc8046,
  0x801367003b9880240802d0000a049e24000e080d1170072e0802e0802329005d3c802608046df00035880889b5218005c112b50000a0801feb01089c80844656fc0014025c54004e080328d053390802808007eb0218408012a0389c00b6bbff3001fe0800b9343c90c80ca170820019808000bf080013d0168f1021205e6dc005208002e308002e7038da901220800a9746dd94814a04145000de082c749000aac80464f40b800140c532000402fb1a0002a080099b01287c802a03dc38001a0c0acc0022080028701df408050080025107be20802ab8ee9c0022080003d0bff2880380800c07028ad8804608000e5101ba482666496400060967900000a048d74002c57dd8c027a0805e3900042081340800301007a0881420398c40192080166f027870803c080092b29fa48801208083e900411c80660806779003dc880500808ab5000748800435268000a2,
  0x81920c001c0807b4f002cf481347918b4002802fdb40014080026506214c806c0800649003e74805a080d4e70040a880401dfd78005008007514a7d28801c02d69000080803833001660801004ba80001a08009850139ac800a162fd8001428bb300012083cffd000044809691864000240800cb31d3ac8805e080d67b005a9c805613ceb002260801951057c6c817608013190034d880160819cc30000b48012297858002c08008f94bdeb0804e081b5c5000c1c80de081c045000bc880b25f12ac000e08002bd97872880100833cc1000618804e0801edd0055ec804a0812193000ea880520802b3f04c224800688b558006e97ff0400120801145075ec88082087842b0000cc80322af310005e45756c04380800d4f030c2480200caecf9000004804e0800b11013198804c0f2250008c8c139801540e8a7001dc080141b0f428880b82ad368003608000df04416c8092,
  0x8e9f68002c0868900004342978006e8e97cc00d84905a4008201ba98003008037c9000558802a08d9f69000084822e0806ee9005b3880b608894a100001c800608006df15b030817e17574c02ccca1edc00e80800a39892164804e08001bb00e85080960f9bc4003208008db005800802803e3d000480801d230023a080da08002390095b4805a12c038009a080060702bc748014095fe400b208000bf2fa198801202931c0048080024b5fc544800e0ab69801a808c50ef000018804801bbe8002c08001f70099d080120800d0f31e4f4801208001cda9247880040806251000360806c02f9e800aa0800617010bec800c49bb9c005405600c00fca8067400b81afde4005408010a5007d3481dc1fd6cc02a403582c003e08003358221d88046036d5c015c0807655000ce4803c080132d0f24cc800208562450002388064080015b011220807a,
  0x800b8905e0b0801808003c70092a080380800fa7000eb0809408001fd1b2fe8823408000c51ebb20806208005a72bb13c800403da1c01bc5a70d40470ae1b1c00580800665003d14805008005510130ac80b408162df00311c801208001df72eb60803605938c002e853ba8004a5a09f4003a1eab3000560e37040010c715d400560802d71000a78802808318470002588002800f54008a0e3f30011a080060d005da4811e080aefd0009c080a41774b800820d26fc002608bad800040803509000de0805091d80000940800e7d01ea3880840806661000b1080c208014590e96e4800a0816f1f001c38806e1da0dc036a083866b0001c8804e0807669000294825ad5ad780048081239d000b98800608046c90025e4800c3c3194003a4524f001168f4f04000a08006f1003090819a0861dd10000ec8036145f900028151ce0003e0c99ac002e,
  0x800fd3004dac80200808da70011fc804c29e884004e025e00007a3ebe1c00701eecdc00300801433007b84805c08019ed012f1c8012080496301a810805e080031d103a1c85e2042db0000e080045504e43c801e080094309da3880400801ebb02cb08805ccbcd2000ae0816d8d00011c800a01de500008a4b7200006080001f0ed5a480160801ec5012408802c0aa830003a08000bf08001c90b247d00480a9508500000c8006dd7840002a0324cc001e614b50000c080064d0285d88044b8a2f0003a0810271000294826c080051706d40c80c00f2aa4005a08000b5042370810208065b900376481540801d990025bc80800f13cc03360800a570a0c58808208180950003fc8008080c41f000cc4800405034c0060080041900672c800e08001a30c8b008046089216b000084800608017e10d84f880a4082f1b50000e080dcaefe58000808006f10387e8801c056460002c0cd358001c,
  0x80f373000df880321059f4009401f40402dc1354bc002c08001bb756e9c80100b712c0060080022331c91480800802c5700086c802e0800d6901e3608092087a58d000064803c080102b00166c801c08037a300e01c80060822d41001080801a10b094000c08112eb0043f4802e5fb3080092090e637000044806408000a30800653016555003c0802f270049ec82fc4a35340022d32b2800080829233000668805a02600c000a0800c898d2520803e03c6bc001608004d501a208804a0801445005fe4801808041f9007fdc803c9c1b1400e217dee800500a5bdcd00000880de01c78c015403a854040a080153701d020809008008a5015e80800417881800260809151000adc801c01a8a4001a0808f83001640801e0735740022080027724174080662b3f2c002a086e83f00006080fc0824f9b0001988080080325d0009f881d85f332800685b887800840800c250026208016,
  0x8004cd00fcf0801e0801d35001344802008029030bd79c80120801675037430803c024b48008a13810c000c080011b0123ec801e0815b690000d0803408008150062b8806258984c001261bd4000483e04100016118fd4000608000a715ef288062080832900c2848010080a9b100036c80429107d0005008008513090d0801208000650818148034080009d08002a501b3b5011a080020950bbf08230083eb1f000070802a081d4130009f4802208018d1002988814a0cfaec052a01bfd0002a08027af00736c80060a1170004c080022d036e5880060800a8b774e1c804a029bd800ea1c552c000abca330001a09ee4c007e0806aa3000e60806c080d375000268803408000e304236080080c63d0002a0a92a4001e08021f10535c080460800e7503690c802a0803d0d008ee080420802bfd012c6c804808003550044ac811a4b0468014a034c44003808e40b300001c802a2248400004,
  0x800b230197d0803e0804297003364805a0818289001b40806c599f980034080fbb1003900801212cbf4000ece03c00004080332f0184c88050ca55980046080473900140480ae2f56b00026224ee4004808372d70000ac805a080049d009ee0802e3e5d94004a128470071a08e98c90000148288080b9d100497c800608001cf010de080040856857000138802c08000df478400800a080062b00318c80420370f800540800e2f03e4c080262645e400340801079016aac800c08086cf00a3bc8018b6a90c0042080074b00d2c08030080080f012d208020080238f00d5e0806008016db2ee0a080220800773013a64803208bbbad000038808808003f50800745006d390030080051722786880860802c1700e50c808801c20c000c0800e8f009f9c801803971400060800407038478804e080010f0800125033bdd003c0800d3d0136d4800c080062f100af4802a08aa381000018830e0800bc300d1e482200803ab70041ac83e0dd449c0016,
  0x800115011dc080081b2d100058080004922dd00800e06f7cc007c29643c004a0810c19000368802802f35801381255f8036c18c540012008001af1333808036737a8400deaf18f8002605915c002808020b90013d48008069d34001808e85c00540c52b4009c1f1804002402e4b4009608213c500048880522698bc00020800bf5021f80809a043b9c0006081b2a7001440800e0806023000ebc80600803edb0009948072080183b000f80801e08202fd0012ec80fc080f58d00166c812c51070c0066080d84d002998801c08002233aa7f080200802267000d9080340831b8b0005b88018802038016a0925ef1000014846818085c0028080618b0058bc80ba080008bd603b0801208015830046a480240800da3005c7c80020807e6b002bc082340c948800282b285800b408000890800139020fa100900800095099000800c025d28001e1000017341034801e,
  0xaea48002e08024df0dd964800e0802b6f039c7080c4231b58002c08022e501d590807e08004d5038374802a080c551004c008024080772d002ab88018023cc8001c0800eb90015908050080a6c100bb30800a08c8c2d00003c806e080044f29f54081360803fdd000384803608001f3219b28853622c2dc004808295ff000d84802a05f188000c08006fb1a198080106145e000a40d14c8002808d033900001880081f73a8000a080557901a6f480420801ee3012c60801e06e90400f00539c40006080024b01b2288044adb55000880774600138080002906e910817c0811083001e2880400800ae500a9f880800a29a0f00000880120801163084fbc8054085e4f90001fc8082378be8016408296330000a080cc551a58001e0387ec00762b5120003e059c5c00060675980072512a9400061ca09800840804807004960801c08024cb0038b8804a0804eb5000f44800a,
  0x81079500382481da08031430014a8818a080132d002d2480bc080241700314c80d20801d75065518801c193f5000480804fb70012c0800e08122d5003c3480220a93200018080029300bbb080023c2f740004513354003e08003470727b8801c080055104389080ae0801fbb0022d4800c0853d61000114805602431001681f1a8003783b4a9004140806e170006c880fc023e7000060800167bdf2a480280416f4004e08009d902f808806602a7ec003c081da3b00030c8020439c9c0006080157f0606e880160251ac002c0800125011614801c0813523000d44800208015c51191b88046122bd400261dfd10002a047ec400220803e810026888024081f9ed000090800608004cd004d94800c080268f0006e4815e08ec97b00007081f0080952d010d70807e0526a401d6020b78001c4212300006080009527dbe4846408074b100130c801608030cb00135080060cb994000e,
  0x80413b000914803a08003d701ba68801e080020b3cc444804808086e9007f14804e08000650346b080420941a6f00000c8158081002b00046c81060c27f00090046e300254561938022e081f8a3000c2c803c1e6314001c40b56400f808006650034c4817418040c004e0b8a6800160cb64c001208fd2b3000018807a0e743c0046080020b0106f8802a080591b0004bc80a2080010d080036d0673210068080028ddd9bd080be0805d6500044480600ebfec002c08013d50cf0348028080421f0026c4800215b78801ec0812d73000e9080e80aab8001f2080341901bb048050080143302657c802803327c00b008003b9080062b005195007034fb84001283eff8002c080172700fd30802801f6e000aa02627c026e0865359000090801808005f30044408002081d3e7000154801e080019908004bd016301002809b550003608c9f40180111bf400740257cc00720802f6f0007488006,
  0x80052902937c809245d8c801ba32978402ee42fdc800f20630a401f2080303b01174080ee0c806400d4080801d0009bc811e080b57300048080202f2c4000340813d470002b8800c0812ca30000c0801a08054130063c4803c02031400d008030d10006fc800c03eea4001808218e300042c800813e094008aab3d58002a08000c50159ec806c0803307006f04803a08cdd800740800935037480802e08021850a3ee4804e08020ef00286880365c60640044081d70100008c80ae08000fb8bae8880ba08c9e1b000064804608013c3040b78825209704e300000c849a0455e000dc080006d08000971da979002608010930346ac801c0399fc003c08005bf00d79480381a9f4400065f3890001c5571a80006db2274012614f3a0000e02a874004c0800ce50bc39480aabf2208005e0800a390052ec8020080b01b0030bc803c0811cdb0009048018080035f01235c8024,
  0x324d8018e08012d10016c4803c0800445008e2481720dc9800228080db550002d0801408006b9003ae8801208829eb00001c800a0800fa70075f080660804c0d016a9480140246bc00a209a73800a00810933000378832c02e700000a024fe4000e0811cb30004908028340c80001e0800aed0079448036080ae71000f1880960803aeb00053480240880a7300006c800cbae0dc00022cda48001e08d458d00005c80067fa6000004080227f00445880440e9ed0005a08072cd00a0b4819261277801ec0803eff01834081da32b85c0064080259700066c802a124e900018290940001a7ef004007623b02000ce059d14002e069e88001428bb800034080015d080044900b05900740e1f70002e04d55c0036220e780002a655540018080035b08005d5008955002e080346d054498801808016450077288006088842900003c808cc6bbb40004,
  0x8074e7003f308020080085901b430805444e3d80052080024101557c80cc080c1e100060c802602638000100803d850019e0801e0802ff900867c800e08016a900c5788046215eec003c08006f7345aa48084213a44001e2b2fc000a808000c5020190809c0c7ed800c208b155f000044801c0804c8d00038482bab75a88011a080345500337c81480379a4021608003b92d14588008081be650003e880460800dc7047cac801409f13c003a080031d539460808c0802c9f0c0ec880060d57c4000608001bb057350800c0802e57020e2880943ce3d0005422d748002608039e5000524811e080264b0006c0802037460000184e4070005408006f704df488018084ab3300006881b665406400be026250001e080035f0044ac802a0809c2f009480803c034c68004e080010f01a8ec806208001a309e018808e0803f790012fc8026ce1a400036080006b18f0d480b208009250e4570803c,
  0x1902b40006080061700e6a0809e1af50c001606f888005a08000c116cf74827808788050000a4806008c8f5700004480066541e8009a09c160900000c80320af7b0002208e7ac00122a3ca8008c080026505d2508166034074040a08006850aaf308028080055700d2c0801e073ddc002a270bd0002c023d580010080683f000978801217aabc001a04c7e0000c1f96b8003608001b1025d9c80900e06a400fa0925eb500001880380a628df0000088010089e9a700007880500800ae7009e9880f40288f000cc134f88001a06ab4c0028805284000e08067030101388042b756d400286667d4008a080060d047d3080ce0800a6700313485c40800fa702818c822c080c3cb00819c800e08010a301bcb8800608008152688c48054519f74002404487c000a081c3af0006188026080e4b5002f2c8022b9ed880012080092b1c0c1480a2,
  0x8017a501242080900800bc30c9b40836e080042d03b45c809008019c700db1c809a0802a8b0af530803e08c62c016c8a59dc002c081ea390002848060a26e54001cd484dc001a4a898800a2108b140064080012508002dd011e2d008408021c1010dac8060080042505400c8002080006123942080946327a80054080187707f7d0801205e6140008082d5bd0007cc8028080015d1be3dc800e08004e1019d90800a0802969007d34818260b40800060b186c02f808026530012548114080013d1c7d8480c208590cb0001f080ee01a91c00e608001010101c882e214314c00660801bd7000f98802e08008bd676c74800c0801afb0853a48002a5ec8000166be68c0012062670006001a9100020b6adf0000c93ff9802fa02387c010c1f1cdc00f6080006508003a9024061006808010af00a390804801a5c0008808009f502355080140d5ae80118081d93f0005288036,
  0x8013913734f0805e02cb44003e08551dd0000c881ba78a2fc042c0246e4005c08017f30028f4803008ab4e50000648048080958f00ba8c804c89d18c00020819d8f0000c8801c08144910006f0800c081230d003d68810e080061f316adc80120808065010fc8800c2f3280002a259c14003c0850a59000084818c0826243000ffc80ba0801ba7057bb8804a08015670013e480788830dc004c080efdb000414802652b8c0000608cc3c000a08204910001208042080010d080015101bcb5006e0800ae5008bc080cc3c299800a6080655f0047ac8222057eb803201caae80096211c04001c081270d0002f4800e0403e8003c1980e000460daae4012c0802c2f00075c80ba063ca8001a080c9bf00043c804e080040f02a8a880a0091759f000018800c84bd60008c0803145009b68801208afa3b0000c480340801ab9046ac48068080790700088c802a08f3be9000028800c080c9790003808010,
  0x600c90001a041a7c002e08024cd00a320800805f830009008007cf0746f081de0800b150b54648174150444006208161d7000118800c1fc990002e0839601000084800207783000160803e1d013d048098080277f01e37c8004080958100231c8038082231500112c801824959c0040a8263400020367a8004e0803af30581bc808e08003130800409017fd10090080011b0c1dd081800cc5d00038066880002204316400380800fd101cb04811a1ab238002808064030063d8801408003d703ade08048080694f0026908066a671d4009c080006b0f11bc801c069e6402480800f25461474839008052e5015484812a0800463005c7080300800b4742fdb080086ba5e0006648646c002a021f4000340812b6b0009a8801a08001c91b5fe48046091488006e17bb640004080058108a36c80380803ad50004248052043fe000420a656c003e0819b35000be08018,
  0x22660800d8086814f000078800ca9c8f0005008004d53085d08094083a8a30000788078080028100c19880e408006d301797082b40805bc90188f881020801e2f0008b4800402372400120802735003c7880120800e95042ffc807e49ed9800443e4110001c08004c1009768803c2ff3a0000c08001eb19f1e88012622f14005ac102f0004a0803413000e54801e7b7f6000c408003b316d2f8803c0dbf60004eaf0efc003c1147a400aa081d15b0000f882b23bd91c004c0803139001ecc800813357c001eabf7f0001c40f998003c2565c00020039b0000162fe07400069a23d8003c080033701b5d080120ad1b4001e17dab0004a08001619f5284800a949d8800240800a6703c3008014080094d19eb388036080ba2500032c81a208278bf000078800c02bfb0004e79f2fc00ae08000ef08001510f33a90410025b880004,
  0x2ab3000040800745004ba8804e08022250cebbc8008080385f001e1c80160800125aa8a70803c08010f308a228807217a6b4046ed2301802701ea548006e2064d4003a3b91d8002a080089bae59f48002094d50002e0bd90c0032695c3000120800d21001ec4803c0490cc0006080128f001238800408001a3008d0080b00800d2d0303208024239ee8006cc23c800010080218504f620801a08001bb027344803c0801241012dcc804e08024cb00d088804840ac180124a49940006208035b706ff2c80d0081ec730017dc80660289b0000e51e554008808049e500099c80082e556c002a0800b5d06dd8084e008043af037f40811408202c1000368809c08005290d8c2080280801ec1056c70806c0806a93009198801a08022090006dc8054080146b002e9c802201bb58000c0800fef557a0080540738a8001a08037d500424c80120899b69000100801008001910179a08024,
  0xbbabc004061041c0006081c9e7000168800e0811269000c7480468278e000603002a00026080039702afdc80c44470e400ce080063d01135081560800293005aec804208560005523f569c0028080025706d344805a9979380020080a53b0008c8804ec6bb6400340807b370002f4802a0802e5b0492c0800608004eb0061448062b0237000400664b000840800cb3002c288018a98c18002c08081050120e080280848bcb0000908002080085f005f5c802208021fb000e58802a0806fb50102848050080229d003d7c8078080a3ff00c56c800402abc40006080349d006810800e08047b10136fc805a08189c100098081c002bb0003501c9120045a08003cb01014c81a4083cadf0001448014036e7400103258fc008a080002f08001b72c90b9004a080016f051b24802e17bc9800240459f0001a0a12ac001808011a7007c7c802408fffc003003151c005a,
  0xbc2e0008a08098c30007bc80482092a400980cd6daf00000480f6080014b03b1a0801c0c6ac8000c41f73000180806b410002a080360808d0b0002048084d45e5400fc08000a377c604816a8019e00096080405d000b7480600800cbb0021d4802201c9b000902e983000540805815005508808411f520001a068ac4003c14f564005a08001a3014140814208008db002964806e08001f704c8a0800c21096800180800bb7085e98805408506290000d0804c08036cd000588800c080276d00a8c0806e080010d0f085c801c080052f00357c803c02fdfc00ea08002690800419013321006c1d5128001408196d5000be08072080169f050494801e08039af007f4081e6a8bc5401da0800e5d029740815a375ec4003c080122b2a3d5c8018080011b0a2d7481767a0c78010895dce80028080e1fd005418808c08006df04a200806a08344230008c480c808006f100c02c80700800a970104dc8014,
  0x3cdbc0020080098500d5d4803a0b98b000200855a0b00005080362bea34002831fc440032080174106f2508004080f8d1000b2880a40800b03004a80804808011ab01f4308040083911300009080ea0806bef00d11c81a6081cc5100047080f40801d390749888168261108002a28e9fc001204caa0002c24540802080a1268033c0801a2f0099c08144bdc2b8002c2f942000243e2e380018080014b0227a8806608016c3012e6c80280986ac0008069314000c91b11c00520806ac900d800802008012cd0578c0801c327408003c080af4f001350800817c500002204227c009c01f0a40080080084100efa480ca0d04d000962cdfe401384d0b74008c01ef7c0156055df001aa115e2c003608000e3015b9081ae081ba010001d4806e0b36e0500000881500939b8004ea5552400368d15b00028,
  0x80247d000a0c800c082efaf00070480180882e170000a485aa080015108003b301ad3100560812c47001384826a0fa31000101d82f0003c068508002003356800460804a0f00bff4801408c4c4000a08003d7009330800c08001670cfa98806e080296f000be48052080008b1494a880744c4c30000a08003cb0325148072080629500e058804a05f7ac001808032f3041e04803a01b120004403a5c800220490a4002608007093359c8802808047390190c8803c0ec7c000a2062484004e0800ae5009f60801e12d20c0066080bb3d0002888138080074b518568844a08a5c7900009c80200801b2f002da4810229f87000640800b2d018e8882c4080acf70003c0801208001d300d26c800e081642f0001008012080193314209480180815ddb0000f4801208035650324b8802a3d32dc00280d227c002c08074e700532c80be0c51f000560804969000f2c8018080007104fea4801e080d94f000ab8800a,
  0x8000e901d800800408001a305e188802a03929400260801271060d48807e080514700ac4c80f65a29f000b40800b29003238810808001a508001af056129006a21caec003046b4a400b0526b1c0004b75b4400d2080004708001150f7339000608004c70033fc807e0ec9d00032080044931b49480100800f7f006324860c05196c0002082060f0016d0804e2f37dc000c080151100c0948028083285500074480020801d870090e8803408009f5074520805408011a10648788072254c6402040800971009e7c81bc0801d9f02792480140802a550026b480120800eef0012e88028080042d0036d880180846bb90000a880801331a8003a03e274003602c65800080811471001598801249b70400480815daf000af4801208016bd013100801208005a716412c80c40c3fcc003208132f7000650801e0d82440028080015d07bbac8026269f48002e0e7d2c000e0800c110030e0813e0210d4000c,
  0x1dba2800840800727002e20803e080eec9002b3c80180820663000214800c4b4484002a0800dcd01adc88006080a1b700ab5c8016080098f00339080c80390800144031e68022e4185c40012081317b00089880280800c07003228800c07dd9000440c04b801080800f4f00134880cc080f8ef0027a083b20a90bc00c8414f14006c8475dc000a08000472c5200803008013eb1096e080020809991002474801008384a1000414803c78987c003c0796d4000c08001df04d45480303e5494007e163d580060335fb8001208002dd008dfc80240800b4701cefc8062080015108001c90596d900529ea5f4004e08000c708002bd059ec90074216700001e15134c00a608bf98009e08422ad00013480c6045d3001b0080794b00ca908012080095f00940c80a06307a402300b9ec400a008016ed03ae6c8008149084000a080089f121938800c0442500008,
  0xa962e0008e083fdff0003cc80260804e37007118802e121d7c000608025f700225080f0080047f056f7083aa080795700043c85085171c400660803121000600806c0805a95000528800e080030102b154809cc3382c00040801fe101a94c806808296c003c01b59c00060a2aab30000088042635d94001608411b90004088020157dc80082080189d1047cc80060862b1b0001688002080013d0800167016125004c6f42fc00060802c23001e90800608000a708003470afbcd0078080cfcd0008ac8090080011b0382148038080963b005924810843111402380801bd708c04c800808776ed00008c800c1b364c006a0216a800f604c10400e408000350fff9c81200801f99167c048072339510033c0803e29002478805607b544001e08e3129000010805a080010d035c5c80243efc5c00220801999009e10801e08091c1001d34802c08a2fc008808005990e6d6c80200804c7f002b848052080010702c6b88030,
  0x43f04001e08005ab003b808046080445900318c803e08079910086d8805e4b2e5c004408001df036e9c800c0800061080017f0262ad000608bd30001e3c017c000c0800cbb07241c805208137c90004f88062082f62d00004c802e0c8148003c08002f905808080740800bdd26e4d881ea1dc6ac01640800cb38e303c80700800b3f1422b48116080033b007030801c0801a3f007a8883b636f3140042080d643000248807c0800bc300ebb0803c0802aeb00202880140803cc700c4f0800a08054c5004b84806e0800eb105df40800a080028713b4d48024095d77500000c808008014bd1f92f4804c080082300965480cc8c034c00123d4730005a08031a9005334801e0800d850032a08032ab334400121aa3c80036295eac00520812ddf002c588060023b68004e080050b004c5c805c08aeed500006480a20eb310000608003f50057ec807c06e28c007e0866c3700003080180800a81021a808012934e3c003e,
  0x8000f10928ec80c608002b3098160801403aeb800b4b240f0003403a728002008018fd0061e8805a028364002402c95400ca90f5880030068868000e0813c150002a480460803b21007dd080260800dbd0024048046239ad8010e083d3d900003c811c0efe940076080682d000a98872c0800f7f005160802a08001610735b4805a08009fd026ef880086441b8002a0848a3d0003d480120800265046f10800608019ed000c748072de196000640808c9900c2e8803c207de0000203c8fc002a07b6e800160805c4701149c80384e1b640052080032b0fec888006080292100072c801a0803d75001a388010081dc4b00007880320222f400a80800d8501293480720800ac1003410801e080fcc50013f48048136e5c00880a21d4003e020078027408037c9015630828a080403100044c81de08212e70006c080cc0808f69008d4881b008042890111d880300880f590000488056,
  0x2f178c000e08008f93e769880900886b810000f8821c041ec001ba08002410196a480c60805077001ec0803c08e39800140805671001120804008005cf08862080081ecad000640807ced018c18803e4cc40c001c0800151080029300d5fd001408002090075448048084d987000034801609b490031206d3bc039808007bb40110480160820cd10014d080386cb140002446da88000a2f1a14004a0200500006080663b01b35c80285228c4005608041350009388034080481d040c208048d4c13000385c6de000220800de535fc3480141bf694001e3e8228005e3083dc003608000c108000e522d1f1001e0800ce51a5c8c815e509b58005a080bd9d00043c804cd0f25400fe08010c100d6d080a804600000ca08252530001d4806608004a32264a085b808024d70011708014bd27c80018080e3750006f880240800a93003a30802206ca2c002408000b308003e502c85d000c,
  0x19d1d000880800b15001fe0802008000a308000f12ea121000a038b2c001e03d2f000240800fbb01585885e82a8f2801f201f6a4003e08765a1000028800c03a9c000580800125067c50802a080aceb00135c80b601fcd00054080249b00e968807e080006d267c2c803608004ff24fec0801602a4a40050276c44008205181000a8080263b0de7208060081f97b001320801a03fdf4002a071528000a4b1ecc001e080819b00c6d8803e04d69c00060800a31002f80808a080456100bad480040801867000f6c801a510b50005a0800833010c6c80f608000a302e49081de0802d6503c6fc80fc046fa401d4077064043408025930038e480284e88d4000c08001150a7094800e0800301020a28804201f874001e232468000c952930004e0a26ac00b4300f34001c251c94004a63b060002e080316d00489c80180814141000b948030,
  0x161310003c254538003e065bfc00420801a17001ce8801e08073e5001d7480300905f2f00002c8078022ae401e40364bc01ec080089b018cb48006080161b001e008018089723100003080560804bdd00229c80183601c4002e0803145000e88802c036dc000180802a1304b2f0800a57ff540014983f84000632b7c80010100001d08000b328da4900e00801ca50011d8806a080009d026124800e6ba38800d8c658180064086880006208022bd019ea48042132f08003a0be38c04020829d1d000240819a290ad400ae0800e95010cd080ee506b4400a20800fb309b3d0801208453f700029480840800071080016f0b0d3d00080feefc005808017e103075c803e08ae08500002880c0021418006a382adc014a0800119011ac0800201ac5c003008003b3713c9c8024080c8d50008748030080098f070874803a2259c0003e02aa3c0012080089b00a0a08018,
  0x800e3b047f70802c0805b1f0002d8803408000df080017b07a551003008008e9004f508048d3f50000360642240002080062f0ff730800a31a2a4001e080a855004740802a080046308005bf004ecd00020810bb300242880540800761012740804c02f598001804dd18003c0804a5703d800805a262044001e08c4f0007e0802c4104cc14804e23620800e6324014007630e1c0002676c68400280816b9b00018c80980617ec024c0806ddb002be4803408003e509e124826608268ff000088806c30f0d0017e084016f0002348050083c65f000434802805dedc000e41fdc801c808551f5000058801001e258000c08001a524408080d208024b5051c5480440e4ebc00460800551072df88086a036fc00223c24d8005a03c9fc007864322400380801855003cbc801e0e11d800640800c732e85a08038080d27f004c9080b20802fcf00ac7480060803edb00cd808468,
  0x8017410251d880ac08000531790d080140717c8001e0801c4f0989cc8004082e259000144806e0883e0d0000988042042e8c002220ce8001d6629df4040c0803259035dcc801e1000017158880800c11275800388d6c580084080127109b5f081ba081d32700008481320800d850033a88002080057714062c800408008f927c4448108084c48300005480147758dc0028081421f00215480020da4800018080c1db00029080460ea15c0042080003506fcc0c044080c491001c7880660801b37008a5c805274ec9800fc0800e4b007c508038041d20003c641108001228e9f4000408012730027fc8056080dd8900061080780800853010fa080d20b21cc0024021e9c0004068d3c005a0800359055968802a21645c0062080119b46efe0810e08000b508000e302718500ae02f9d800a0026bf8003e410cec01d40816cf300059c83ea632870001e113fbc0022,
  0xaefb470000088096080a60d0009d4818a0800b990981d880564a10bc006608133c3000280800401b7080014d83c500022080c18d0030cc809c064434006208013ff00b8308178cdc1a00072084ad4f00005481983fe4cc0080080118d05064480061ce200001c020ad8001401eb2000a212cca40010cf687c002c10a444002e09607800d216290c0348080110b02637c80788e7ed400020353600064083fbc5000138804402e9f00046081bbf90008348044a3d68c002e2cc1600044033808001e1b2c0c006c10299400900811a5500092c8202080009508000c14ae4a1422a03e57c0096080112d058760801e095b1a900002c802802d7a40078080041b18bed480262f75d800520800083020b8c806e0a79b4500000880d00803455054b2880e69b8fac01380800c2f1ffa2481540801a17137f1c8012080b569004a108044,
  0x8007bb001f8080420805fcf00aa7c809c296d9c0060225204003008001bb18150c8018080069d22dbbc80d211127004a608073810002d480d2080008904982081720800d55003654817a09d1e8000e0803b5f067b04803008320b700064c80060808d850017808078115930008e26fcdc000e071978001e080031d03679c800a0800f7f00325880967c242c0030b17a6400020b252800100800a570714a8805c0801a9316b920802a08006fd35881c80180800dcd00263c807e0803d3702b760801c079bd800c010582800b4080011b466200806020e2c00234b7b83800080a86e801c008004a9022038800802fae800180830e51000508803008003972d8138804007aad804b677d4a4000e08029d5002860803604c36c002810000173231e480142d69ec000c2d7c4c003a08044db001830807e080046900bd6c80380802acd00c2ec8028070ecc009e,
  0x17fc2001a402279802ceaa69f400f20fcea80010ca9ba800440800061080059903bb11005208f5a9d00003c80f0022c2c003e041270000a0800371005cf4805608003df38a830801810aa80009c3a7c68001608002a508004a30120fd003c08047cb001f2c80120800823011e808042080003b080c4c806008002f901926c802c112c1c005808017b90033b4808407b09c005425a394004a08014752e16f0807e612d040136080d0990008b8801e286fec012810021c05760800e2703e1b0800a080926b006024802a08002d7015dc88096041a0c002c0f8a7400480803c0d006bbc82160809b9f0035a8805408005d1052ac0803408002693502c8802a4c896c001e03fb28001e080141b37065c802408010a300296480181c3b540044080188f000d0c804008009f578332480240d8f540008084cce700016c801e080c911000248803c0800d2b1ac600802a08001071d6f8c8016,
  0x80f3050020b8804e663a8c0008c3e4dc001646b900000c04105800020800841004544804601f3c8007402c330020a6a8d24001003d77c00180800373382c4480067a07000018b812b0009c08002810399a8800c080024102418080261924940018024c4c0006080141b1b6518801008002b3011c288006080051500387c803c0826d530000b4805408001e707b8dc84a05cdb1400460d2c60023cd591e8002808004450a3db88014084a62f000050800c08380990000b8806a8a2b440074083355700070c800a081be87000a68801208009897f34648024d28dfc002a5500c80002911d14002e080006708000df2598a9009c0804ac30356d08014081199b0007e8814a019ebc006a08000ad080015d0ad52140080eec300046541224003c2bccec003e0e9930000a047ff400621b9938006637bf7c012a0c1cf801dc,
  0x5a890000a9d6c5c0006060210001a7e820c000412132c011a0800107012480805a08000d3049f5c804805d744030e66e1a000124b812c004e0240e000460536c401920800151171cf080f20a74c4034c0806ffd01823480de080059f7b0408801e080534702d6cc801e0e9700008006da00002208002cf01ebc4803e4c0b40002408003770566f8804e0807e910024ec800c01bae4000408005570041c4806208069c5002c08804c0800869007320802c08623a7000038801e13edb4001c7f4a54005408030a90188ac80c2a5b12801da0812ae700082c833077767c00de080028d1d6ca880643e1570000ed46dc4002475a77400f408027c5009c9c812209180db00004080780829b31000b50800a2848d400366b79f00068080010f080017b04e0810058023730007208527d100009c80363ffa800018175650003c,
  0x2e784004008008bd05169c80600800883005604802c56663c001e0800071046888801c080081511cfa0809602025c00482a3aa40074d3412c00fc080075502287c82765cd7b803545d17f0001cdb349800b44f0950003002fc1000300800f17002010801815eb20002629750c0028021534000208011ab41b300803ab93cdc0002080300d0048c88058080277f044fe8803c0800185012de0807a0a912400a208023a7043d188006081c2c003a08ce68001e55c9bc001e08039af000630806e080060d04b454805a08004eb0054a0811808000df0310508086167744002817d71400fc0800dc701ed4482ea0547b8045a08006410103d4803008022b7014fc4800220dfb0001e081561f0001ac80362ade28006001ef380004093240003609480c006c3ea1d400620801f8500279880360803b450030dc801e,
  0x8000ad02a9c0821c8ddd8800ec080d82b00029080100800313239b5080360805b87023724802c081d02300091480520800dc920b638800e080125f000e3c806a08004d500caf8805c01bc8000d80a013000a204211c0106080279d0af98080121762a400c60800e1d001a1080200900b0003008000f1027430809a0805747002e74814627c05000722d78d402e20800347019c5880f033d76800de290bc4001c79dfc4001e080015d676d5880660826ec001a08213e3000218806a0f417c000608007450bd948803e08b72350000448006222010000408119390003a8800c1609b0008a0803a1f00183c801e2d5220011a04f10400500f970c01200803833000a0482860800425938f4080f008021b30821a0801441e5b8004619725c01e208000c1029428819c119370000c5427180042080022300936c800807fed400066a8cc80006,
  0x800b8d9ad234815a0222600162080403f0013bc807808014330071c480140abf64000c0800be9115c3c803608015cd2e18c08010080321d01a6a0802c080018d00f8f880460801aad0a554c809c080041b07f17c805008037a900755c80960afa18002e0800043042234807208009a90234488032077a7c00060502a8003c0472700016042e0400440876a4005a08014e300c4b8848a08012af1ad60c8254080277700db94802e080039703fe10801edb254400500804e0b015f3480369d56880048050528003c4dfbc0021608016f90b096c804008002f5483ad480840bc0ac006c37731c00360806553017808800c01f710001251063c005c080c509000e8480060802e8500318880367722740096506b9002b008052c90120f08002080020b080025700d2c500184c8f5c006a6cbdd800065752ec0096088526b0000f0802a290ebc000808a454500008c8076,
  0x935cb900001880360a4cac00120801aab00430880541b15600108147a500056ca012c00180f1c5400b83cfdbc0140080118d1ccacc813e0801d53004f88859a08383c30003ec8018981424000a0808d7100321080fc257ad8000e03f274001208a19b3000038802808001e7007ae8800c02fe5000421794cc004e3d8f300002082e7c90002e4800a0819775001608806805b3e8000a0802813001ddc801e031668001a080064d447f8c802808000e515471c80c203fcd000be3e148c00c6121c3800d2046d4c002008066610016c4803a0ec9100030086b64b0000f080980962200034080c51b0008b88012048534002a080108500198080420492b40636711c90004e100001346721480900800fbb006ce4806e0407c8003a080059300f56480080807cdb007ebc8006248668000608058c700044c80540688240030,
  0x3de24000c06de6c001a031a6002888fafd004ec0ad7345000008804013969800080800443004c188076080016713e48c811a0800d79002148803c08001074af3d0801e1a71740002ae4c70002e080052901527c80740802c230133ac801c14bac4001a08001f700e3208006080718300046c8022080275f0578d080c0080015d32ac3080140205a8005408004a3535880801008000590d61a0800e02d2a400300800a6701b55c800a0802803000750802003611000060801ac9053c1480040800f256144cc80720803631000d6880182fdb88003e02d56c00220805093036e28801a68458c009c09561400cc607db401862b69d801d4146170049c7855080152080d5b900233c803602bfb800540800f0b01960080100802f050098a08008080f373001210803a08098830007bc801e0802c4102b7a0800c06e928003008002e703289880260711640082,
  0x80095f05ca4080600800fd9059d80801e0800301080033d00b0a5005ab005900018098720001808008a5009950808e08013bb0056f4803c08000a32b20b48018083b7fb0006e480120841a2b000288802408002f51b630080200de1c00054635d2800360800355061bf480a01389fc001a080147103aa78806a0801d7d0008ac8062095ffb9000020804883699000b86a212003743caaf803ee0302ac00260b15f0001e0691340048020174003a080ac630006f080da0b41cc007208008cb00ac288028085e2cd0000488008082750f000478800a5258f4001a1cc6300018041c20000a080201101355480060800f590dd1c0801e669b64002a080ca37000690803c08009710136c880500800035107a98801c15eee00092081792d0004fc8040082d4e1000054804208001071029d880307358280008080023b470428800408006c57ef6c080620812505000364816e280160009a,
  0x52f280046080224f001404813a08017b900faa881e602ca44000c0800be100fd3480525fdba00030083fafd0003c0804408003df004c8880885d64380006084b14900012c8032125cc8001e08006d90c209c80220914ea1000018807e08ccaf700003c805a080248502050880307abf680054080002f080005305418100bc08072f50024b8802a096b0c004c080074b7cab44826c080b8c700039480360aaca0300000884660455ac00140b68940040081b4e7001fbc80800918ac001c08000a3c7299c8024080179b01d0948042080823f003de0801808f910001a0e216c0016024990001a019fe40040cd011c00120809c5f001d8880480802b55000ee8801a946a5c00488297cc00a2635a20003008005172b2500807808295670007308072089a2c002e01a130001808000a7025320804408010a3005a98840c0808411008a00849e080064100567c800c08068ff00492c80b6,
  0x8011d7000d24801c01cc140050080023b2d8a34801e080146f179da0809608004cd004e34801201aa70005e0806295002a5480020801597000bf080400800527005e50805003a810007c08005770553388024080246b061110803608015050bea048006115518000c0800a81002760803608043bd0014f4804a0800a978c04a080040814bd30002e88024086cfc100015080b40804eaf001218801e08e2e400c036ab3c009008000c779626c80260801ead15eb0080460802dc7007d1c8048080f07700282c805a0800a1303897080ec01c598035e082043d000fcc820608006c50212f08048080a8a90004008052080f08f001854804a099a18002802e9680006080028d04f2fc802c0ec65c00220cd1100008368bc00028080092b0e7f9080180805e9f000fc080261a9164001c08010850289ec807208006656db28880aa076f3c01a20805abb0081c082360802e570055cc800a080091d0453c0803808002e3055ab08054,
  0x90460f00002882ac0800029140a208004080c72d0006d8801441bc10000408037f70026b8808c080163d001d5080340800935082008803c0418b0008a4604ac0048080015103894c801e080b52d0041d0803608002e3007914803c6146ac002401e1d4001e08008530e383880540804d0f00c78085880804adb002f7080500801d99005990804eae659c0012081fcaf0011308030080009708000d3025ff1000408548db000048800806c368000a0800c2f0e89a480480c159c001e0800ed150bf38801a07141400720801b6b1c33a080280b5e3000200805083028e508078b1c32000d68d03fc00060b57b800bacfc72c000e08024f7030b48800408001af8fbe90c0380801c090062e0805e0861ea100018c800e0ac1a8020a0802f110013cc801008004550058d480483c600c00060800c910ecd48811408000c501551081ac04d888025e080020ba31ecc8010099558100000c812008006a31fe8048014,
  0x80035b00bf58800808002d70daae880585c04a800508a728800181ad928000a097a4a900000c80060800b6f9c0df880020801c2b008c8c800a08015cd0069f0804a0ab5b4001c08007db8e46dc8102080d2830012c081400800053484540819e08005fb08a52c827c082d079000154816c455acc0062204230002848a920008a0804a230004ec800c080118300162c800208000a308003a9054d91001814ca40002a08023dd022b8c8046080e4eb0001e081fe08064c9004efc800829f62c005a01cba0005e080dcd5004ecc801208008f9113dc0808a08000ad01f8fc801e0a2f90001e08028070006b4805408760c009c086149b00011480360e4798006008008dd1cf338801e0982bc001a97bc2800420805e75006a7c80362549f803c61df3e4019808019810302e4809c09084a300001c803c160dec003608000650536f0801681a68c008c0803091007e2c8058afcca40002,
  0x8000c7080013316c3a900340210f0009802218000a80821f470004f080582b3680000e07db340042ba716000400804e950038a0803208022e5008c54805e0809f6d0036c0803c04dce80060080001708000bf4a9389006008d84d300007880fe080125301d85483d83381d4025e3abfe0003076748001b05945e000f00800d55002cc0804c30c618000808000d3015db88010080028d04e4c8803c080068300390080060800b8d07dfdc8026027b480040080024b16b078802a0ed8ac0068080089b001bd480224cb240007e082c9ad00008480980800083080037104b79500400ea8f40006023988000e1952a4003a08571c3000048800601d454000cc7176c004e0acdb80074080023320eab081c001d9d0022e08006c5016bfc8102080202d09c21081e20f7c24018408bb35d00008480740be8871000004804c080079d00a974800209a6ecd0000208048193ff0001c,
  0x27ba40046026c40004408000c107d938800a08019a901dc7c804e044418002408000c5080038f04d7c100902f7960017408013d9003d68803206f9dc000c122d0400d2082bc75000628800a08000f11011cc80080801b8301f39c8052194a3000240800dff029aa880920c14140054081cfdf000224807208304430000888016235aac0060080bf9300021c805a16d5c80018080087101f4b88014080bff3000260806c08032f900680883b20ab9fc00240800293032b8c800e65e4c0031808086c30019f082ac080b9d1001918803a080d2c70002648008080ba2b005bf480400800eed0016a4803c0ad49c0006063330001e146b4400d40800ae502d694803408025d90c21fc80240803b0301ded480260800d8d15b83080667967ec0018080817f000a9c804c04dc4c003606c15000500808a5b00adb08010080198102fdf0801202a27c00540a45bc00d80800a8b0423cc803e,
  0x2a08400420801a2313d1a88062535964005201c23000e4080092501f2a8806c9b45100018080002914f160805067a0000108080071f02177080340800829002aa880e608104c00e80801607002e44818801c6e400040810ccd002a0c80862339380028077a1802ae031eec00a057f7bc01b20ab5380192a6d5b4003a0808e6300126080260800a930245cc80540743140042080042509db98800408003a12a1aa0801e08278830008648008080030539b84c804ca2bb44000208134ef000118803a210fe4000c1f101c00361ad180009c0800679ba880880c8557ff80022080071f48f20481640806b11000334805408003d700c124806440017c001a08011d707f558818408001d30800305025201019408000f11d23e8844e0825f3300090c800608033d3010590805c0810337000388802a290d340024080a3f100b5048028080052f0094d4800c65dc0c0014,
  0x20caf000a8080001710000673cd021000808007bb0061908004c5db88041cac255001a4080013700baf88040081e58002a080adc30004ec8048055e0c0114aa697c000208001e7080052f00d0e9005a3a7cbc000c0801993014eb4800a0c39a800120ae2f4002a427e60023608980401c6281aa8003805d398003607a81c002808018c7000d1480020802ac50038a880220868c53000024807e080010d7cc78881dc08004cd474dc08460080002b08002bd21840100120802069000c9c8018080fd2b0041ac801208071db0039a880143560600018080d5ef000dd08030080075121a8508016c4497c00ec0800269080026b0090c501260215800216081d93f0001c480103066fc005404b9cc0018080023346470c8048080518f00ef1c809208007cd7531b880363ad97401b60802a89053690807008023e30015f08008080067f35ac20801e0d04d401fc08001f701a7848086080509f0010a08022,
  0x80067f007d1080c008016f900249081100df0d0002409ef071000008803c0812491002ab0800644a5240072259480004c080d9390007c880e402dc600060080040f036660804a080310305b1d4806605330000040428580032d576840072080f97100121083f00800761020b708082080187d08f8a480120800137080017f00bda900201a5478005e3f36cc001808172a900018c801e0801597001140801e0422dc03b6082f3b70001e88016080013d0a72ec8014080084100c47c801c81c90c005c0815d85002abc800a080034700b040809808007c9150af08070058050001a0823765000334801ea904c0002a084673b00016c8012576bd8007cbcb8f000080808891011b4080580800d8100d8908050364b1000ca17769c00087414f4000a081df81000078805013eea8005401dcf0006a08000c713d3648200080130d003c9480943dd5ec002c088d7eb00001c8076,
  0x800fad4f0b5c803c0266e4000a01dd18004808006b9004038800e0b70040082435768001a0e4ee4016c5ad6bc00360852487000090810808023f90c216083b4149628025a0801b5500e20c804e08004cf05d63880160800e59006474801a083730f0000e88018082662f000b48804c0820b5b000e40813a4ad35c004e08070f900c350801c03a12800660800199011ae4808c08007e104987c8028080a2290001a4803001ac7c00200800191022a2480e8030b1c00080801069102f34800c08012970332b4801e08010f300629080300802c2f0974f0801c0cdd88009212bbcc001813ab1c0040080094904d2bc802a08465590003f0806808007eb042f20804c08008a505d2e880f008025cd002bf884287e956800700801ac902ef68826c08000e90489e080400818b4d000de080600800a991d8da0800e178b640012434a20000a167e8c00120801de10e85a8802008075d9000328804c,
  0xd533c001e080041907d670802408007270183d880d208002a146ff2c80180804717000804804a080022d0859a0804808022bd04e77081c8080eaf50001408210080064d1bf5e082fa02042c023414533c002417a1c4000a9998280026080636d0075a480160be410001408018f502d2a8800a0806ebd00021c80e4325074001808025270017c4802441f5d4006608064f70019c880120bfafc0054080052f13aa6c800208005fb0056a88010730ed80036707244003608000c708002dd0e9221000e26a2e4000a083541300027080d80800c735ddc80801806e1300014080160f0148a880a61df70c000c080067f0084e480f808040db00230c8016080c47300043881440800059080012511e3e104221a5d6c01543ac4ac005c43ff9c00a00801a6b006c54804ea95ea0007e9620ac00200800551015acc81620801f9d0070a08040b0d960010808df1f300003080320b285c0024,
  0x6b92401aa08002a1008bb8806c080305b0493a0816e08002ab0055c4814a1f0d90003402212800120febec0042d17de0002608008ef0046f48010080443f00096c803608001f70cb92880080801597029f6880160817b31002694804e020df0012008001c90800509009e1101880800137053020800c425d980096bf494402e208007bbd2ce6881e4080144d256b9080441d2a38006408002390138c0800c4b1fc8005408201550003008072080033d00b2ec81fe2b8ba000200810327004520801e1226fc00721e98c0000c0d4468003c080a5c1001090802808001330ea7e08030806280003808007f733241080540800c7731fe0880960803a15059a2c806a0802905000888802608052e5000af481d2b3f418014008002390134c8800401a0700002080114704a554800a4f2af80018659a1800ba080008b02750480c2086caff0000b0802e080804700105c810a8c1f40003a,
  0xb18898000e0801ab9000c5c80366b3de00082080011b0cd764802c07cbf40042048f40000c02eec8001c080021d0db8708014027ff8004c0808735011130807416041800540821e830000e0807c08004ff00586880b60ec7ac00a8770fcc02160cf7c00010080541301c1a0800e080009518193c80100a4dfd500000c801808035e700efdc807487abdc02701199e402a62c2ae0003401cd58003e5d13c40046080042d0932708060080001f1a17b080020834af50000448016080013708003550135c10060080022322560080840803191001878808c06e62000d209cbd4002801cac4000c0802fdd0029ac8060050eec003c213c84004e3a4400001e080015d080035b03540d001e08001df03f0a880140800115080017b013d21004604f65c02d201bc10008a0319640070024e64027601d3d000120800dcd00b994802c0a0cb40024,
  0x4aab0030c080189d022df881ea08012af001b6c804402686c000a0949c8003817b95800220b14740060037e5400d8080023b1c67f4801208025bd01ff8080ba0800bf502898c8026080202d142cc08012080031d00535c80300805fe3001cf4800a0801e8f01ea088318065658004eac9cec00922802e8001c08000ad7d1c008014080064d0d0768806a7ebafc0050080098503340c80040800e9b004aac801a0cb378044208000bf08000d340d61d000e08486b3000058802a0801933014534800a086f439000060800e01d564004c01b93c0050422cfc006c08030bf0082cc800a080061f017ee08008781db0005a04e584012a0821329001038811c0800f17002290801e02e82c001c0800dd510818c803608001514586d080140827f350001a880fa4fe8c4026a080006718b940851008006b90503a080380800c111d5af0802e38511c0068c9779c001e9d7f180010,
  0x341d0800460800283250bb481409a406c0018036244000a2fac7800300800025080003d08df1900aa080b0fb0078dc80300805803002a7c800a0711c000360858b05000054803e0801ef7123908801c0809c4d0008a0801a25ff04000c081140b0000dc80b808091f10009fc803808008e10143d48064084b0a100012c803e0800bb7081550803c0803ca70004788024080052f002dd080e20800a4919bb4c8288cf122401c208fe980386090d087000034803a513fa8015601a544001a08ced800481b0628002a1f338400180804783003cec804251e920000a330594006808049d3001f94801e0800053080026b237e01000a0800b1b1e54b480060865245000120801a0800c5f9969d4801c08075bb0010bc80aa080004906952082d40801a2f00bad88078080010d080026507900900b00bde3800841747600004080568f00dd8880920863aa5000064801c08053f30018cc802c080103d00302c80340789b40056,
  0x317e5c003c368c0400480801e49000c6c80a2080287503af8081e008014590063c0802a4440fc0060080060d00b07c8002080009d08005db018b49003008032a704ad5880040800a61001d40800601c05c000208579ad0001108024946d48002416b6a000d8087181b000050803c0f04d8003a032cf4004208012b5204780803008009fd0065a080120803db5057c9c8078089f78d0000b4800e081e4f90001d082c40332f801a217da2c04280ae0f401e68aa7c80018080b0ed0007b88004080632f00747080ea08018b31b4794800208002f90082a8801c083ded30000c0801e08003d754600c80080800db71095648022080097700471080600807a05008f70801808017a502d9c08014080210d00429880120809b450003a4801c08001c908007e100d7dd003e02a640000a08002bd080042501c7350006080a1ed00216080ae389dcc00801472ec03ac0800b510a6a0480a808021fb00449483a208027d1002928802a06b5440026,
  0x8116b300013c804c3a04c4001e08001bb096228807e080038b1125e4804210000590800061053fe9004e08a085b00006c802a3170b80008a0b3f8009a080040f018a5c80440801241002ef480581fc4c40006084cbe3000030805608036bb006644810c4d2ecc00986517c400ea377d08004608002a11b8afc842222fd180094080179b0e9d90801e73d64c005407350c0012080a603000228810a05694401d80800ae5047e14800e08001073b9308826a08025d900ad14800a08029e90008a08060080061164b1e0801e0808df70054b480020804d6b0208a0800a08015c10c10d4803008424f3000354805c0800b8900b11c8018c39b2c006a1012b000260d22b40040043614001a0800d81022990814208040bd02cb1480120800761008aa8802008001e70519c88018621b980012080058f029dd481d410000298a43b484aa080871d003d288006a8203c00521fb3a800140a56a0006a,
  0x80000d1f3140803e081342d0012d480ca18d110000657da94002a0800c892ccc7080da7906f40172080075500cf4880962565b4003e08064670144108004080214f004068801408116fb0018e0803a08011c300a43480500801bd9000fa4802a25b998010ebb9084011e080005908000710a91a10390050580015002e020000208039eb01db3c808408000d307f48c8016080004754ade880180812fc10011e88014055cf0007808005773b12e0805e087b67d00015c801408071150007ac80600800241bc4be4804c0800e7109cce480360808f990011b880741a8f90000608f9440046080159100142880800800425784f288048021b3801ec080b1310010f0828606ad9401821b0f4000240802a8b002c3880d61685ac003c08000b51a46e4801815fbf40024908fdc0038c629ec001e08236e10001908030c33eb000ba0847fc0036a9fa3001d208005d50082748008,
  0x8003f1003990803808005b32cdda0802a026b54000c17a70c001e0802e25013bf880100246a8005008205b50010b8800a08000a3080019101e295000c0803a1301152c8008080035b006b6c804036dd34001408003e508a47c801c081250900011480260e65f0000c081385f002038811e8ccd5400d4743d940052080157d021ab0801a024a6c00047c041c001a033f800022080635f00035480060857d00038080042d092fc0804ebffc24002ed64f2800360264fc00380412fc0016080011908002a1013ec1018e270bfc00060a2a31500000880a80800bfb0b41788172048d4401b608001990144d8806e0801ec501ca0c80bec1aca000c208007b53b457480245b88e400825dd1d00266029d7c000a0540900050081b4330000b080e419653801d40dade00004198ca800183dc398002c080118d21c790807e0809a910065bc800a,
  0x80037102c4d480300493fc001e4ed1c80028080510d0005b8807a08040450017d4809a08137a10002708006080539f01064480660800d3d019f0880020801fb5079bd4801047690400a808001610568bc8014080a7bf001364806003e98400240985e400340805fc500039c801208005cf00ac0880e608075b50001f485323809280252037a040062080c763000130815c0800277068858800a0800fad59e7dc803072051c00180800b1b0028d4803008000715d96fc802a080028161f14080420800293005994800c09306c004808052eb025824800208016092a3590806008005bf0338b0801c080059517dbb8800e226f4c004208011c3003d8880100808ec700028880060800da315dd1c802c080017b02016480780953f4f00001c8030080107b086cd48066023698004e082cfc001c05418c006e089b5750000c8802a2a0f74001070dea40024080fb7500350487e20806ebd007658801e35fddc008e,
  0xb65080048081387f000378808a0611ac01ce08000612ac4388314cffcb0000a08003130fecf480144fbf8c0070085d1c0066082550b0001c8800e08c7a69000044801001a214000e0801f75000950801e08000f108001f310394d00060803299004978807e1887ec000a0c91f8002c07e560010233472c0142081afe9000948813e098fd2d00000c813e049b6001e008005fb01d2e082b4080059901caa88010083cc4d0000a8800c032a0000200806ae7005ec080100889c21000060800e080050b006bb4807e080179b0303088010081165f000228804a08026c900424c801816f19c000a020310007a080093500694c804e75ca00005a1c61a400c6020440006c37a79800829f93e4021e054cb8001e0a61e401200801eef00077c81180800bcf00737480c20801e6d107eb88070de19c80024146c70006208028db003d1c8066081fdf90017c0801e,
  0x423f900048080cfef00042080060800e5d0045248008080470f003f2c80660cd2f8003c0801d09006e00800407bb580026084c39900007480a6040da00042080003508003e50c3aa50026088f30003a08006d9005ba48014080472900bc0c802a41d86000341a7a68008a088683100015c807e2befd800240b26e0007e0b4e4c000c08008f902c67c808a080025f04ed6880ea0800061080010705d59501aad00890024c08000e908001af04c6690500055b9800042ad8900042036aa400200800943c6b5c4801c080013d4aa06c801a8052400030032360001c08007c92aea18806e3bc9140018080061f0026e4807e080741b00bea0800c054488001e01f91c001c0ec3c4004e080ac4f005268800e5a4f04003425122c000e03df88008e080079d76b4d4809612057000b617d0ac03be08001a3015b5880260837db900004c801e0813d930001608034,
  0x87bdc100007080180821d79000400800a2e1b8c006ec5c3b0002a084935100033480400802c870019d480080c4c215000004804c3b1e94004a0e350000100800f950077a081d60801bd11e0a5481da0800aa901eb8080fc08006a30092d8804c08004a9109f5082d2080dc9d007b7482320803e810004688014190cc0004263ec1400460803995003b1080307b8af00024080016f0fa908801406ec600024080219500d7788004560d30000808034bb001a808006080ff85004774801e081bacd0000e8803408138a70000f080de08007270193448042080013918d410800e0801b3100f1e480302465bc003a0341a0001e6d2f3c0066080092b01a38880e40804bb30042f0826c6c93b80582248c44003c0801b550019048016cdee70004a080475d0018a4804e082255f000160801c08000ad031e48801208053230130d4800c03e2ec001e176790005a4f81d4000c028254005a,
  0x8e2d2100002480560800a610080688754080001308000170fb0410036314e14000e08000590a001880226bfdfc0002518e10003c0800d8d0040a8801c080048184c0c0802a01d85c00f60a2300002c085b68007c0819f0001e1e9d8c0020144524003408031190004bc804e03f93000500801fe10126b0807808059ff00032080401bdce0000e1f1164001e080ae6b000188808208054d100084c800618f6a8002608337eb0001c4802a08094e1001ac882f8082c8430003a882540800a130c1e8080640800449011328802a0801f75000f9c802a080083f011370804e0a03a40044082ae0f00024480760a9e000048080016f324330805a0812eed0007bc800204e5380064047df001f20a4a2400300800a9f4c1934800c200000590639c8026c146f8004208000d348044c803001b7ac008a0800b6f0019f0801c026c58001e100cec003208069430038f88024,
  0x85551f000154800a22506000200803d6f03afa0800c3ed088000408037a30222c080921f0bc40006311a50001c0800e950697c8805c1cc1e000b808001c10202508062081af8d0019c48006087620002208054f7034b548042058698007804f09800200802b6f00a708808a6982f4006408114dd002d84804808011a1008e44822e080628d002a60836201e82c003c089a11500007c801208000650310c080781e2e100052080cb3b000e34803608000c103a140823a0fe64c002a080096b01fba880800835dad0000588070080013900f9d88030080059310b4f8800c0809f610088e0808c0800b03001b08800c0807a9f0003108102080025100a85c801246cfb800220823a9d0009e480200804297000404800a02a2d0001e03b2ec00241bc024001e08b0b000142960a80054030ee0004c081963d000168802c08028d90005b080dc16c098000808008bd013a48806a,
  0x387564003219dbd0001c08005ab015348805a0814495000114805c0800259007b44809a0829baf0000a8827608003470099e4802012f6c4003a0804e4f0017b8804208001df0df9ec801a08002650064a0806c08011e704e508802408596350000408018080c905001490805421767800600833637000058801608001bb00c15c811c0805ae5004904801c021024002608002231129c0800a0801a93001b6c85ea426e98000a08000df978e7c808c08010f1000fa48046080754d0080a0806e08030910021a48006d3281800400805d130204d88012078444004208169000026e45240054635c2400060800b3f017c78802a08001b7019e9480246246c40034086a07f00003c80800800a810027bc802e0800e2100ae1880244690b0006c08191d70000d8801a08d95c08020f82e0007e08018d70016448090080064d2a6fe4804a244c7000a208013931a8cf48004dc33d4002c0802eb701a54c800c,
  0x30ecac018cbffb44021e8e6120000c3b5328005a080729b0169248126080dc99000c28842606af54004e0800b5100a420801628f71c006843039c002208009592b3260802a132414002a0801c3d01dce8804e0800133147c24804e080048b005c4080180806727001e90800841cf80005808007cf271fb0801e083093b0006fc800c083b2550004ec803e08002337c910082fe08007e10198cc805c02ec840072855308007c0804be300045080065879f400ce19af78003c080377f01c610800a12d11c000c036504004e0800bb91cfcc880320802fdb005bf4803c06cafc011216111800a801ad4804761a430400060801ddb000dc0804817659000520801b3b001104801e08017f300e130804e0805585003c9c801402cd34001e08008bf01e0d080420d8bfc004c0acac400360806601002028809207369c00d60892680042,
  0x8029a100931c81420801877000dc8804853ae88022e44a02403d208312b9000258806604f494005c61a76400040899049000054809808007e1003c8c8048080f11500028480124f12a80022b9676c002c0ef10400223bd88800d407621000820806f8f0002ac80da08480c70000b8800c0822979000800803c08005bf08007b5003e39001c0802e1903beb080120339b4009e0801d4100bf308036209d4401561ade7800b201de14008a04f1a0003e08063d901051c806c0506cc00ea0bb688007201c3b4046c0800af304cd4c801816122c00241a65bc0036b4f1980012a4778c000c080028100b18480720801a350008b8807e080246b0028a480600800cfb004344803e085a565000040802808001df13a8b080143460a80006080413b0005d480101f0b540018080026508003710083950050b4fb3c0004147e64003e081ec47000158800a,
  0x896ef5000020804622902c010408026350427e4803a08001d30800287029659007a082f6dd0001fc80280837f4500006c80240bc694008c08049030004e480160801ab10dd9288014080094fccdee08052026184006608016bd2a66f0809612fbf401f20b68200048895a10016e0800c8302a59483840fc0e4004408026150211cc80600a07cc0006087758003c0800e5968d260803008c600015008bf6bd000020807210963c00060802911003fb0802245984c00660801e4d014be080200800359233ea0801228f99c008403e0540006081825f0012b88028474288006608009f500b2d4813eabd53000140800b7b183f3880c008087a1000a28802a0800493af92d4801c080298f0014dc801205e2d8008ca0dfe000360804bbb0007fc801e08103990007b88016080026b04c0bc8006a88400002008161270004408042080051b08f8648048042784006cc898fc00fc,
  0x8002591c80a0801c027fd800300800c410020b8808415e280000c08027e302cef88008123d88001e0a33cc000a080aac900214880aa08016f700ed4480300805afb00514c800a080009d080033b038ac100320804ffd00055c8082033078000c121ec000120803d6f002acc806e2abe400084085df530001b880300800101017978802a7a033c00b20800aa90093608090080177704338081e8021c50003406034800d26e4e04004e13738801020805345003ec483ba093c75100003080141b62380010080177b0174d88014b07fe0001e08003b308ab8c801802e13c0030081bbd700193c800a8c9c40005c10f2b8003c0e11d0006c12a95800040800ddb0182d0801808009ef0bca00802a080008941823c834808015cd00aa64827ec93f200018640990002a0389e4001e34d560002453cb1800900d7ea80030734cc8003c,
  0x8036b900f2d0807a25a644015604be50000a03600c0006021ed00036035ba400360800611884448802c08002f9027a40801c0dc57801bc088350015c448e4800060800515005034802a081ea43000078804e08016af191bd480aa0800eb700ad18801632661c02e4241274000c31008400640801c09002dfc807a01e4c000220802b3d0047c4807e081c6d50003008032080072701abfc8018080051118ee3c8004080102b005f7c81d4041f64000e08002a10459a0802427ef4800708a0528004208004ff0064a480200a9f9c003c0731a40018080821500587c800401c884000c080189b1ba92c800e047e90008a409d8c00660811ccb00017080d80801381001040801c0800679006be8817c08012cd00191080460805d0b00195c82820800043080016f8fef81032c081e94d0012388208080026b03e208803e08003f1d5400c8010ac88ac00301d67fc00fe,
  0x7aaf80036080f24100032c8018080f1b70003c48034034ecc000e080a6c900059880361e196c00e83fd89c024e566e9001180596a0028a02759c00400811e57001fd4801a08199e5001d388004080025105b5f080502791f000a00800d01016a708018080002b603e408036a03e0c0020080a457001b8c8342dd7ad0000a08103270004bc808c04c6f4004c0bbaf40044339d1c003a07b1b0001e080b1310004ec8066080122b000d6880f008025d90a0b78800c1aa93000561b8f8c002208004550094e0802c12d9d800ac03525000bc01dea80010080357100871881080310c801680816249001d588098b78248026208004c700cbac80aa240d10008a081520b002b2480ba09da6d90000088078080160f0044f8812008001a36a5cc880de080023b5cc11c803a0807967002e38800c14caf000084bcc200006c394c40052,
  0x1999c80032080368b001d3c8040adb6a4000c0801c4f002a6c80180800a7b025ac4804aa27f4806180eeee8002408000e9103a208040080ffa9000120802a08043570010a480020803067003608808ed936d4002611f4a0001208009d90027c4807c084e77b0000548060080109106479481040800a67701f84800a08000c108000c702c719003208090c500049c80220826f530000c0806008003d706f90080800805441018400801001ea200050053e4000580800065434bb0804e080721100029480140e7dc4003008007551b0e5c800402a78c005a08014e30175b08042d1a3b400600801297005ed480a80b2af403debbcc2001a0080468100af60823408033c1000518802e08000590605348002148a48007c08005bf204f60806c080d0850050e88084080003d08001f30c408100182b4370007208005db81d41c80600802a55006ef4801e08013bb27a050800e32988400300800ef918649c809091501c0006,
  0x3ccf0001e08047dd00636c80383060340036080039706555880a8b77a78004e2cf354002801b144005a08013570cb5c8805a08002ef250fd4801e0802fab015e58801a113ffc00720ef84000060541cc03a20825add00017080cc08003b328c078801608089ef001734803004964400680801c4b000ac4800a2dad88002a3432fc0012080106900a0b0806c04bbb8005a055f8c00f80800607002cbc80de1e46780118080016f01b558801434b520021409589bf0000188014098ff00070084da9700009080541a8668001e091a340038080137b1335dc80ee080110b007b00801e0801c13001d34802a080008b080015b100d71007e08600370001a480a8080c461006564808c08008f97df17480220822c2d0004f88050213808000a08002c502cc64807408385d9000074803406750c003e99b97800300750f8019c08010e70014d081ac08005bf00be288040,
  0x800241896ac08012022d4c005c0213040090081ca0b00046c81860805297001598800a0802507028e6c8006086285b000078803208024cb0064dc80642c0c0400022b4428049c0754b000b4080036d0653588026167e0c005e080102100a440801208080a5009a8c8014497a7400a80871f230000dc80040a40c2b00000c802408056e70006cc80500801a2d0c9c34800408143e10015e480500805c77000674800a08002653a60f8800602871c000e029d700064734aa800c60868c51000144810494f2a4001c0810a410004ec801e080005904290080268fd97c005a080089b00e20080a6472044016821c2f4000e080016700ecd8804608006494d123480323b9b78006a03e28c000e082dcf70006c8800a081a9bf00090c803c0a121402820802ac5006b58806e57964400b20800a1f0041b880140809725008830800c08001a365ee3880040809809000e7082248e2e3800dc,
  0x2453c4013e080009705e60880c00801849030048824e1580ec0048860f5c0028457104000c5bb624003c080011b014a6c80f0080033d004c5c83b602c530002208003df7fe0fc801a08340c90000588036080371b01e2ec801008073ab010b0c800e0801c1301a110800a0801e4d000984802057254c005e07380000808b2b00008806807000200e2630001c3d7f5800388d5318006008067130047188036041404003c0c5fd8b000004802e084284100007880f2b9299c036401e99c008013a5f4002208000f101f78880302799a800260b807290000048036080008b01d80080280801d4b002970803804f54000b4086a85900003880a058e138001a05ea8c0178086b7ef00003c806cb184b4001a0d3b98002e097dc4003e0813685000f70813207a5fc01360800577026dc08036084f9e70003b4801a04f6600070,
  0x38311800c6c659040056023ad0007c671c58052a08023630012dc800608000d308000e9048ff9001208058d500095c800c080551b0003d480040afb24000808007d392503480060b0e48002209308400b6772d680010080016101afb8802a636d7400da226f00003c080b46700bab8803403a1a0003c08045d9000c1880a86a83a800680aa6209000008807c031f50018853bd8000fcc8b89800480800a97016ec8801002fd78001e020db40054248ebc00bc080582b00709c801208080e1000de8802808070ed001068800208015bb2315b4800a072cf000a208039950008c48044080028701d5e4833cae833c004e2aee70009008009e301f8d08166080044f02e374801e32a4380066080247d0105e480a802835c00449ea4540024c4fcdc001e1ab0c000041ea0980018270d9800f2080061f1452ac8010,
  0x438920000408027af01a6b8800c081452b0000c0804254630c0012036cd800420800b570c64ec80300802a2f042fe480504412d401ae087c999000048802a621b1c012c09042c3000024800e080094f007b108034080315d027c18801e0800f0701bc9c80a8475674009608005fb97c47080500a0e6ed000010804208027170127ac8012080097101ee68811426d260002a080059500c364848a080194906a1288002082fb0d00023c8046c12318004e082656d0001ec80140273d4005ad5f710000a080091d01f014802430b07c011c5d2dbc007e0e5b20003408000b507f5a8800c0289e0002008021b3000860809625302400060802e790093f8800c034f1000244acd68008250d48c001408125d700028c80d6080029521f6908050080436900047081ba3b36640018080597b000a5c802c080c9e3000e848028024fe4006c08000e90dd9dc809806641c01ba,
  0x294e7c003e0d7578008a033df401fe3b1b78021408004ff02ce20802a023cdc0006080055d090fc08024080ffd90003a88012035f4c00200804bad0091fc80ea0f2b40006609b44c00525abfd00032166024004e080b8eb001130804004bbd0004e16c35c004e0801f1b0c8c58803c77be6001a60803307005bac82d601f468009a08000e9022f8c80024e63700004281988003e01ba940078273364001e307640001c193968002a10395c037a080152b003ac080c083a14000580800fad00de30805a823c140014080017f1b1c3c80180809fdf00016c800408130b7004404801e080282106ad408018031ef0001a080341b08b5d4800607caf0000a2f58e400182827140006051a8000560a7cec014a0800293ba2d40837e0802ee704fcb480060806e750087c880281305d80044,
  0x3097fc000a0800e8f010440803cb78988003810484800283ebcc8000c080b1650002108062082f64004005edac004e0b355000d808000c708000d30458a1009c0b66b80360080030104b288800c1ff770003e0fec6c006c080730300562c80483c506c0006080223906d2a0809008001cf08004e100b0c1000c0621e80004061860002a08ab40d00003c8044029804055208000c1147260804808564b3000110800c08026f50009e8801c08005cf0354c0807808005c9005f70803803f920000c08006650095388018d08308000608a944003a021ac8001a0b1a64001c080024b03203480200e83340028894bc4009605f0d0005a02f8bc003608042610018f081be04edac027608394f7000178802208000a71f8e648054080909d00077480242cd834001e082c4d10000a880486afba8002a0fb8440002080121d0d8530805e,
  0x57c9c80088080025711413880720b541c00b00ad2f401183c1ecc06bc0805a13001b4c805a0a6248f00000880400800139022848800208009857d0374801e0801807008578801008000df05764880021160a4000a080023300fe40803c44d46800202de36800301586980028080058f015c7880300800a7b079248808a0806341002d548108080391d020b4480120800a391b0990805c0800a990165388006020c1400360800f4300158080d00810dff0005a0811608c7d8900001c81140804f7b007c0c8378b8d0ec005814634c000c01c3ec001e30a8a800240800191671bb0800c4602a800080653080126402d6c01aa0806dcf000aa881ec08cf500012047d6400880802c590bb80c807e0800161010680801e08b0bf70000b4803c2608a400680821a310004e4800468108400424437f0018208000950253b4804608006070349e0804e65ad2c0038,
  0x80813b006314804e0800347006928803428a610006608007d3001ca4800842abf40030080c7ff00413c802a0808fef001280801008042f1048420800620aa8c0008080042d00a664801c08000e50751d4804e08012410152d08078070380002a0fa4c4001208021f50031688002080f63500010480d01712ac0002080160f003160801611b5b40656080aa5900b938802838449800ba033fcc003c0800f25049764800c08008cb53e9748042360930004a32227c00106b0d9c003802f9b4007608018ad07e960802008083a70068208022080015d0155dc80240832d0b0002f4805a08024fb00156080180800115196d70805047fc9000a008001b10e71b08014081bc13000878800a2be1bc003c0801381001bcc809c080023300887480322d0ec0000a082d80b0000e48018283e0c0006085f9ed00021080aed907ac002a0684c0008c0800161078988811208018d904e60c800e,
  0x3eae8005808013d9009ac88104080015b0be610801208000f1261efc802a119df8004c032b80023008001516c682082b608346c90002f4802a08109d50031e0805008144670014c0802e08001a300b96480140820fa50006f48022081962b000138802c0800a7fcabe60800a0a4ad0500000c8066080000d080004f60e641001e084490b00003c802a0870900038080877100ecc08060198a0000ba05eaec005e1670d0013210d57400aa080015d1411588228081c919000328825e083eddd00019480160800115080013702b3e1004e08078d900aefc804808018eb004d1c801e07366800480cc348003e07f8040004080160921f1bc800e021748000a081ab79000fe48032ae49f0000c08004c1629d5880280656e8006e20fc2c0028c38634008c08003d7008c6c853a0803ec50229108420080931f003ef0806408002e75791c880140800281009580801e02f11c00040303840002072a280012,
  0x8007511e53108038080085d00ede082d0080038b00df40800a080063d00753c800e086090004c09c576f000018805408096ef004e908002080009d08000c102fe05009a9ef65800180b7ee8045008031f70146288192080299b046c2c800e2ae408005e42bb8c003c0beb84001e08011630375a88056082b8970000c48004049dac0024099b7e5000024801404f0840006080690d01019880a808006530027b88012080004f080005905c51d0052080586d00b970837802e86000140802d9d023528802201a66400a40804031058384802e01f47000320ff99400060800aa92f36e080480800cf702d970802a06be4c0036bead1000480800f31136f0080fa08004cd8aed3c80080b405c008409d31cb0000148198045f5c01fe080055d016f88800408028610ad940801486e5580012081fe8b00044c8016080040907c54880a207839c00780801b051c96ec800e0801ec7009f68800491a49000d4,
  0x44a90003c0323b8005008001b1080023903413900343aa97000920800469080076d0044d5002a454bc8000c02ed000036046f9c00de08056b10020f8801607386c00500302fc000c22fe64001c0800115080017b1fa2bd005608b3ea900007080100800fd302b290806208034d300095c80122c4db8005e08126ef0027e4804e1c64d000c0219c30001a080098f8216e48040071ae40038038e640012594988000c08004c13d8830801803b4e000245fb298019e08031a900130c8588651e5400c002d9d4000a099a080024080013302d330805a0800907337efc805c080165500166c80220be080003654e0dc000e08708800d094ced800b4050cd0002a08109930000fc804808062e900057c801e080062b0079b0801408587db0000988018080cd5100564880162d9c5400180803ba502456480081ba93c003408000a745fe9480ea,
  0x80002931e0008006085425f00015c805c0800e5946d4bc80280bcbec000208d848008ed9c26c00080800223014c14802e08008bf072ae0803c080008b08000fb028ae9006e080cc5900128c805208003cb0093a880180800af3079f38803c080004904734080c649220400320802b6f00fdd0801e080007f74abb48006080514900ca488040b8237800a2080100f00a5cc806e08000b3080010d5b872900f003e6a803d20820cb7000374811e080025951760880062dd8240024081fddb0003848008093124009a0802fc3008e50801e08021dd01c9a48026293ee80040080139300f0488030083dd9f0000d88024087172f0001208074296b7802e206d4b4002e0805bb10048d880180962f490000188008083c883000208801805d5d8002e08356d7000474801e024f90005a215dcc00021028c80006080006b03c9448024086a2b300016c800a080b2490005d0805a04a5bc001e3819c0007e0774fc04da,
  0x8003cb0079a880424e858400726d37500106080a3a50091d481526fee000076082626d000c6c80da03ab200010080016f02124080060801d870030fc8066081263b000138801208057a9001be4801e7f5eb8008c1000049b346b080540801b65001c88802e023334020a0800fa1002dd884700801c73006e18804c080045d08007db0037e1001a12e38c0034109be4003c0803c5b00a7c48044051ff4002a03f5b0003c4b498800e8038778002408017f5002ee080320d780c002a0802345001618802a02179c000a03894000066a3e0c00c2133a50003c3ebec800301f0d68000604b0ec0078125c5401aa0808495001258808263380403ce0803653010d48818a0800cfb001c2c802a08004e1c696008018080028100aef0805a96048c00020ef3a8003c082dad30000a080ca04b9b400423d1f88003e0800955001edc8106,
  0x80125f2334648052100008961276880080800f430019d880ca08002a521260480900800fa300b6f4808c0b171c004626c2b0001808000df080019101ecc1001e081d3f50015fc807408010fd001364803a08021e500ec5882c608863090000d4836408721c003c08000a7080017b03f9e500180800053033e94801808019db000dec801a0803bf5000ad880120503bc005a0812eed0003b0811808003d78ebe40818856771001c608021b500e9dc8056080120d001d1880220800d5500bd84802a08001c9197760801208976c3000024802a080011b05593880083267c8002a7a61c401ae7e29580090080074b45529880300381d8008c159350001009d230003208007f7036b748024080312100158c81027f0ac0026e080024b01bb1c8170051044006608000a3080011b01e30900120801f7b017e3c808808016f9002a3c802026f49400041aa5640030084d5b50002dc801208008270add1880304efe2800ce080a35500031c8012,
  0x7f620c00500eb0ac00100804445005634802c035f14004608008057de9b0803cb2a328001a2a604c002e0270d800cc08004090137108044ad9c68060408005290075c082dc08012b90f43688008080043f0ce048805a9d97ec004816bed4001e08135af0013a880b40802e39003dd080100f5910003e080511100115480240c2ee400060808c1d0014608010080038b9652808054089323f0000a880260803b59045bfc800621068000164a66f4001408008290029a4800a08002cf080045d0134e900308e9278002c08001f301bbe080581664d00012080033700e2148002080025f0ce2e88018109a98010007186800e40c62d0005484f4f8026c08010932489b0826a0800db7700f1c82ec022f44002c08025cd007b1480300801a050938148022080042519582880082cf938003a080283d0b877c800208011471759a0808a0801d35004e348070080147500c2948038,
  0x8ec2c00560806db7000670802e49f6ec0020083276b00055c8028080116f03126c8008080009508000f1231b6d005201bed0000c080753d000288807e0800133524bbc807a01dc48002408012c10051a080420d1fcc002e08000ad0205808012080833f0031a480740653140012081d7470009d080300253f000160353ac001e08008db047aa880203956380018096238007cb33220005c081097f002e7880362e2efc000a043488001408014753605c0807eb4c70c00f6d375480012333f14005a1abc00002e080dea100261c8194cd6ce400de081cde9000140858008032b3003cc0801807f1d0000c0755e8001873ccc8001a53e204005a080189d011ea081ae7d550c00140808a1900037480180800fb507f60480283c9e040068080143b0b61f480a2177ef8003a1e165c001208027e3003ed0803e081b077000c648010,
  0x80001f0b6e00800612578c00660827b45000b78800a08004c10174fc8012080913d0004b0809e348b0c000a080011b065fa08006080917b00045c80aa08001850415c0818408008e908d22881b662c76c01160321a003b80bbcb00108082c20001a0803a8700184c8076081fac9000300801e08058ff03081c800e73b4a80006038adc002a040fd8002803d7e80084033c9000020c4064001c9fba0c005a10b000003808294d9000250804608010fd2b90748020080085f0378ac80960805a77021bd8830a0801f67025a4c8032080092b007820807e080434f0095fc81c6108c78001897db9800200a40180042088f54002a8eabd000dc080045575d128800208008e903b60c81d408096cb000a0c8060080094d04b4f4800a08001671f1868805c073be0003404a7480012086408500003c801804790400780223ec00421a5b30071a,
  0xc3678001a080891b00086c80283fe1240006054948002c0a9bd000d8080010d2ea54080f0cc3da0010c331b7802400edac801086bd5e804c40c9430000c83d628002802659800200a23a87000008802a0805ca70009a4800a0cd3e0001434a428002208620dd00006c800208010c9056d1080700800df301c770801242bc4c005c0860f2500022c801c080011908005110138e500204b2f2c007027ef9400780800277080045d00665500144ac8cc001e11675800100801877003d6880080833edd000818804608032c9024084801408001df0c02d48024608884009a0680e800a4030da00472071ebc00c608000e3678930810a0800a9300232c816c0da16c00200800101080013901e2bd012601ff580004d7ca90004a03b7ac0042ae37280048080b963000848805214f0f400508e9c4c00a0023a240002,
  0x6919440050081183d002144806a0849b9b00009080020272a4002205f2680014080f40d0002208072a7576c000c08284c30000dc803a08001f308002f904db5100180802a01060d8080e408756a90000788026080028d00f2cc801608000970800115574a410012080065b02022c801e08000fb991fe080ceba927401800814e1b0005a48036080b3e1000e788028080045d0176b8802a0bff940030082763d000204805c0803a4b03b31480d810543c000a080472f00a4888680bc79e8000a0804bcb022fd4801808018430022d4801408009ad051dac802e080045501155080a863d8c0000ccccdc800420800d2b19aba4802a0817cf30001b0801208053150053ac8002080038f01b898806008000bf094a788022d8c45c00426dfda0002413dc2800240802b990192308018420120001408b69f30000588076061ac4000c81756c001e26a558003c060f00001808002955e1a30803808009850039a08004,
  0x3a78800c80801c4b1151f8846e0801c990046f481ba0800eb1014c288030080044337f1288024a7b350000e080089f0051dc801603a3f8004a082bbd9000494801007c1ac002406f6e4003c08009ad0488dc808c77a77c0082022b78003c0909c0024808004c100f7108004084e715000048801408014b100160080040826cef000378802a0444b40026080083f0518188016704dcc002c0821497000304809034bbbc00fa037740063e02f1d400280714e40020080052704015c800c0822b8f000d54800a0ee128000608003c715a4dc8008049e4c00162c394000b4084f427000078807208162a9002064806008016eb00173480320802669000eb080360805383000a0480222c2e60000e0800a57001f6c800a08467ef0001b080320800eef00218c804201ca6800041869000012080059f0ea6b480c808005299294ec80ae025690018c0436e8066a,
  0x8003970043ec801e0f31c8002a08039ef002ae4800e123c08006c081aba90003d0806433e47800f008007c30400f880080800f5901e938803408028df0e6a908008bbd140001e4a2e14000a0800aab031290814008004eb58ecb08012cca3ac015a02a408059a11975400487ba9bc000e0803fe900fe4880a64e1b3c00440809e87008c54800c070d8c00541e875c001e058c5800ea0800ffd0017ec80403360b400485f561400080336d400c408255e30002f4800208002a18983488018d9886800780800aed0016e8804008006bb002bf88014080b5ed004460805e025fec002a08004cf008b50800808002c50b1380804208003e50067e480220f52c80012091de5f00003c806e0803a6700b8d8800474ffd0003205df7c0030624a9c007e059c30013608019a900dddc807402d5fc0114216524005a0801b6b051a408094,
  0x8000d30528808006093d0c00c4070c1401d6080f9cd000340857608011e713af2c801c081173100029480c62470b00048080004708001cf1068010002084389d00031c80280807a4b00059480060815ee9000120801a080036d08a1dc8046080334701ab20800608000fb054bdc801e0dc39801040804291010a90805401c3880114080003d12b9c0800a08005a700ca44808c08002810516bc803a08000d303dda0802a0800e6b1bd884800208009fd77258880420419d40064080021d5329148018080008308003e503c0fd003c0877ec017041486c001802e37c003a080007108000c1045e11004e083ea310000b480840c4d34001201d628009e0856cab0003048034171024002a08072b30078308062080312d041ec4808a4d126800340808c53010d1080ae08008712396ac82300815d5700257c805e0800aa9089f28816e08007790135fc81d004606c0024080051b10f33c8178080097100495c80f203c2c0007ec81b540028,
  0x843ced000120808404459801580802629001fd881129dc0bc00ba2631f0009e124a9c001c0275c4005c08001910803fc800c0805c6f00318480720804d65000d58802e083cd37000144800e08028bb011b3080be082270500008480020800481148cf08054049448014e0ae87c033e08007f715e71080185f3240002ea9659c001a028d30005e0927b4002a9c5d6002a008067ab010ce08278080616f017230801e080c739000134804c0800f4300102c80260801349027c70807208003f101fc0480520800097030498800e3ebe2c00a20965780004021f60007e78c24c0012080b5870002408002080006502b55c800408001c1515424806c0ee614008a0514c8015205f374007e0a6bf57000008807808aff3f000038801208016250062bc807008158690034a48042080002f08000590f1951400c08e8a8000c080648d01db808054083c01d0003788024058dd00008,
  0x8583690001e4804201ea8800a808039af002ee880100e37a8001e080b3030004bc800e08182b7000400804c08ccb800b4080004fb1a20080ce081d38900012480240800bcb001e1482bc09b58c011c31087402b00824b9b00018c8026080013d086240801e1686a4001c0800ad92f70fc8050081011100254c800a024588002a0800503039a44804a0e7d90001801b98000640803c4f016c688006080403f005cf480b4080141b03003c8032a9e5e0007e0834dc004e09bf18013608003555c3664802008022f7092c84803c0800af101700c803665c9180076080ab0b0017c480b6080006d043be080ae08000490588ec80fc081bfd900035c817e0800b2d021b708128080a5970005c0808808191e1000ab0801280d264002a01c69800320803379000e5c801c2ef524019208016e5001488804e0811ba900101480d4082a07300005c801e0800a130019d8807233c1fc00de040da8001c,
  0x89b2d8003208012b50019ac800c08283b50006dc800a084e04f00040880060800557007c74811c0d0c7c00460800a5718ffa8806c080228700ff9080563c5aa400ca0800329004a108014080c1cd00020886123e1154034208001990367a0801608000a30411cc802005afd4008e02920800300801b25154818800208005b3010b3480040800d2b017694800e08001a30d4b9080100841d5300009080360a83b400380800d2d00217c802205f4f00006061e0c00360801079014a188026080186700206c805a08de227000028800a08007cfde1a348066089facd00001881221fc33c024408009770244ec804e8b82100032080031d182b1c805231a1d800140800059052fa0801c022998002a08029ab0a8414803203fc70003a282bac0030b0256c005a080069d0305888108080199300ffa8801208000d3080065301f6bd008a01dee0000e0aa7ac000a080002506b8b0804251cfcc0050,
  0x90f640001608011ab02db04801441f44c002a148b9800b408010fd08c830804e08020470143fc80782c770c0078080004928ace48406116b38001e0800bfb201f8480084095bc004c86e53c00d24bb6a0004a0215b4008802748c006e356d200036075ee400040801ce1000c3c808a0602e800ae0800ab504aa3c825e080138701518080482121f0003c0c4cc80038080a4ed001118802e154fd400740801615000e7480121f4720000c0802a0102b958801c0800d8101f7d080685cfc80004202ef4c004c08000c501a55c809208004071a644080840800ac127770880be070764003c080156701b81c82100800e4b02aabc8314083f96d0000ec801808c5e5b00002c80160808ff90035a08014080170904fe88801e17b63400360802add00da908024164878002895ae88000e2332fc0018080260501b874801c0800e7101b60c8066,
  0x1be944008e080adff0001e082b21354d400b6207cd0017e5cc72400600808cab00111c801e08001b701f8d8803e9745c4000c0c5c84006c0800d3f0cfb9c800c0498640028080d141000414800e094358001e29daac00220804c67007488829608010af105124818a03c858000e152564000a030828000208003d70048f4807e01cc7800043013b000140234c801300804229023ec880140801ee304d900803c08001f324b978806a080cc8900057c8012080792b0107d0804208039a100200480aa083f93b0000f8847e080276d002664803e10000613fd540800a0802cdb0050dc800e01be3000be07bc9c00e4080007f08001151eeb5d00740800653045a6480c00804d0501cf3480ee0e494800e00774280006af52fc000455e8040096080020b03cf48801408006a111f7a0803008004a9012700800a0801c8107e6e480300804eb3005724807e08002390ac6508068,
  0x348bd001be82cc7c00220b5a10000e0a83ac0030080728f016454801e090994900002880040808ee700045080ccd755d800020801ddb00e27c80820800cbb03c2d0804a3217c4000401b27c0048363e7c000808002e3010474802e3c292800720804b0d035a3c801a080472302b46082760e20fc00e289139000aa0800869003b9c800a033c48009018103801521c2c3400e46d0754048a0800bb7a24cc8801a6f671c00220800a491d931080240aa448001e2498dc001a3c16e80024147a30001c0800a9f0576188014025a90001601a16c001402a634009a080004908000610a40e9008c1afb70004608032b3014694800639a0f8008608006f106785c8112080051502c838814004d5d80016080038b03177c80442bbcc4005208000d308002ab01761101260802653003f54800e029858002a081af9b0003d4806c,
  0x80018d08005b300e82d009c1ab83c007208000bf08000fb483e710018080137b0011a08086080034700c434800608007bb53ade880341b666000440d538800400281e8015e04661c005239151800c6414bc404d6081157f0017c0801c1f9608002408000a3080040f05ebc1000808698990000b0805801ef00002a080ac4f00681c802a080015b1a797880cc06c6c0006e3431ec0010080048b0083c48062ad410000c475f76800326d909c00f60800815003aa88006027484007007ad0c0048080018565e83c805002b39c000608000d308001cd0aeb0100540807c690007e8803ad88acc003e129ed800240a23a00048924f70000632e61c005a16b0d0005e56d624007eb69028000e0d06f401f60808231002e5080800800f59056ed0803a080148d01da9c80d499f2e40160115c8c0140027b5401ea08000a7080061702a5a10018,
  0x80038f010d0080349cb238002015a3a8001e04a0440034a8b964004a03eae000600998b4500002081ea624c0c0080119e04026a0800f5b018038804e64f64c011849728c00021db89800d20380a40034084fba7000174800628ea5000927dfdbc005e0803b1b0005708042539124015808010bb00296c802a0800355063178808208007f7071b7480844593b400e60afd30000c0552b8001c080cef500774080480800427009cf080240800f67004d5880360f7f7400d808000b3032eec81020f95e80050046238028c0801ca5004bf0805008003d73b213082b0087429f00003080140802ff904e038802a039184001e08029e902d57880220754bc001a088ae0000c080280701a82880ba0c603550000048150080398b0006dc81c2d22950000a01cf2c00080ead54001208025ab009e98801c0803ebd004d708042,
  0x81b0370000c88046052e5400320800bb700c9b8801c4c7fa0000e06b0140048080201100b2c480400f357c0060cd980c007e47fbf8006c205f2000e601ec5c03403ba09c002a0801fff006000808008020290181008004bd9dc8003008008f518ed78805a034d7c006630c0a80132080008b0655a481b80801499002f44800a08008290199b08050080064d01eaf08034081d8570002b8803e049bac001803a0b400221931b800260800e9b0d7e4c801e21b0b000180801bd9015380809009728ef00002080cc08312710001d8802e080160f01c74c804808013691b7e8480a801bbdc001819c25401e008045a303662481b8080337308ecdc811e08005930431d0830e13685c001e03207800400811f7500169880aa0801c8d086cbc80400800fb300105c803c08002e3009924803c080010701992c80200802c39001d2480401bd7ac001a08e4e00030,
  0x802429002d8880060800f4300199c80280965c5300000c800c894b1c008c3c93bc002ac318580006958384006a0820f930000a8803c080a993000db08054690b8801080806c5f000b8881f2080058f01584c801842f80406ea084804d000270801e36c084001409a2c400423c5528004e6b4b24000408006bb014f048012129300002a020a9c001a0e583800542b67b0001268a1dc0036080069d0034c080060801ae30d811c8018bd8bf40006057418000c1aa3e00012080036d0099ac802a0800a5703efc8800648f7540022686fe80030080006d02bf98800c08010212f97608080081e559000fa0826e08000290ca284808023ca1c00f095068c0160080013d0e39c481ac0802cad0196cc80fc08066cd00037c80f609c388b000008800a23a624000e080e755003608810643c02c001e080d16b005df0805408054e90026288020,
  0x5760fc00c608004450ff6f080d44dcee8006603ae64033c08000bf098c9c80ac4d3ea4001a0bcc4800d605f04c00420800a6f451e78837ea5a9a4008a826c98002c0800bdd0063e0801e08007d36ee004800a088d517000030804e08010fd493224801a08015c10011c080181225300064034f38001a08136e500018480060338180072089487f00007c802a08002e308007bb004f11000a02736c001e080201b0016808008080c367000430802a0ebc1c001e050aa0003a0802dc7016644807e998d90003208104403c0020e2404662ad14000021641d40016080063d0ab93080a40bd5f80090080d6ed00068880520a3c41f00000c8042080001d127500801408005cf028708800c030dc000160214d400243bdf6c006202d088009a0b49fc001a09c3a0001014ee0000500812ac70003a08028080025f0bcc108044,
  0x80161301402c802e0800d2b66ad288090080194500d5d880d21a45f40086094722f000038800a3533f4005c080004308004090351ed003603f670000a080025115dbcc806e144440000a49a0dc005408003b9030e04800c080264b00099c80020973780078080013d06d018801008000f1039f18802a08000a708001a504f2cd00120800e8f017be0803c080139125e528809008000670248b8804875b5f8001a0f922c0064080335b04239c8036082b4b90003f08030bcaf30000c080ae230019f881ac04840000100802b3f0017a085c4061db8006e03f0a4005e0897c0006008008bd004e0080060805e130030848096752358005a2eb24c006802dd64003c0d3984001c68b8e400027f60f000300803c4f0169f0806408dbe8004e04b654002008a194006c22d224001c08002d70a2534803e0800377039d00805a6c418400220801cb706ee088006,
  0x801ddb062258800a08000830b3d54808cb08ffc016e082c4fb000c1080481bfbc00030051b60000a0844c77000234801a0804919000598804c52440000da160d44008408009352352bc81d808031670067bc803e08004190043d8807804bb78000408008230ca920800608024cd00d71c802c08002e308005fb00737d00360670d0049c08d5c8b000018800c0802353088200805a0801f7508753480060800e2f005640802a0802ccb09a3a48026024860003c0802b6d0079b8800482f9e0007e05db4c01022d3d2000d4048f08010c02dba0003c0f1098004a080395b00664c802a0801345001000803c083f3b900018880ba0800b5d0171ec821008031a9047e84800c0805705002bfc835a8ebdd80010081e5bd0006a880060800ad92294948014070fe40130080144502ef74800666cdf80156080031308007d30062dd00089237a4000a1008d8005a2009f4005a08120370002d0800e,
  0x829903000144807408000b508001d302ffed013202a99800d007bbb8000695c48400480841baf00003c800808e13fb00002c805a03e4c8009c8fa08000360860e2100004c8160080008b07e57c816802a0e4019e09b958006c2fdab000420833ebf0001bc80200804c790062848052032268001a1b424400cc3d3474019608004cd0779d0819a080035f6eb8dc803c083c7910001b4807219bc8000340805cc9000be8803808006a158cd4880ac080346300baf0812e08038d50093c4800602b2c80040080004903a338801a08011d704de0480521ba830002608001cf0284748052060ba0000608003fd031c148020080047f0968fc803a08000bf08003770919e1000e080150b00837480fc08001bb5848348042a42d3800b43d41e002380426900018080011527d8c083ae937c14006008002f9131a3c809601bfa8004e080ee21001764801a0820c770004a880224205dc0086,
  0x3c8958002a080013d080023b0d84bd0020a0460c00100803c6b01f914804e070c08001808002f9006a9880060804783000cb4812ed0a5c0004e1f8454000a01fbf000d20850fb100039c8122080a457000338815a09567c02a6024a3801500822945000108805408000b53589e08008036fb0000a0801c0900210c80201b1a3c007e08021950044808024080bd4100941880640808ecf0016b082a208045e300bf5c807e0c24b0009a081807d000114800c03942c00780709a400200844840042080dfab003dd0802a0800e4b232594805a6a6828006c38683001120804a450399e4805c0872d9d00016c836a0801993000ba08200039b20009a859b6c001408013ff005b34806c6b744c003a028758000208031b1000aac804c0befec00660800b3f00339080983729a001480899a5d0000f0800c351be8000c3c34200038080020b351bf08016,
  0x7913805880804625003818817a20337400100800025080003bcc0dd5000e2e4e4800348b6f50003c08021fb011d78802c0803bc302446080240813997000b18801c080003d0e35208018bc3790002a03984c0008082475d000e54803408009770d7d9c802c0811f890005fc80065b0840004008019150015c0805a09b184004808021af08c0648078080f755002c4c802a080107304b978802a084414100005480120801e710036c0802a08014b100141c8014080f3af000cd48022080005908000e9069c01006008035b708394080420bd9fc001e07b480009008e4a001ac08005bf084308840602e0d402f62773100004080118d3d9c38803c08000a71191f080360804bd900b36480200384dc004e068a28002e0800a570055a4807e0811ddd0013b0802007b5b0000608015250019ac80060a0626d000008801c0b1420000c0800bb92fe0c8803808014b728ef3880520fbbd4005c039644006a,
  0x8057b5001f80802c0818f25000158804e0800c890c3a3c803a0800c6d0076f8805a0873f3d00018c8336047928003c080006708000d37a9b81002c080017f2cef288024080badd000460802208062a500d344809001ff44002c03bfcc004c082060b000804801e0801df50009f08050023d50000c080082714a8488066080a3a50001fc814a395b780318462118000608001993976b48040080caed00186c800e18d5a00024dbc1e8002e0803d3700173480720802a7300064881ac08004bd06008081987efa90007c0e9d48001e08006ad013884802c03331400160820f090001688084080065b0d92f0800c265518001e0801511002c6480060800097050af0802a6eda2c001e139620012e23b13c000633e8e8005208004c7005034800608012b304dda880601d4c48001403b8a00180a53ce0012c0800cf122aa98800a087894000c08000a308000e30194c50066083c10005c,
  0x8012b511e62c800c081ac470004a4801804e86400020800823003e80801c1a85a80056080010f5ff8b480100800ac104e69c8032182d88000a0800269007c748020080051701f42c81b00cba0df000004809c0800407074edc8052196bd80006280c2c000623c6d0002c2236d8002201bccc004808014bd0024b480321182a0015c080266f0511b8801c080018502ed10802a090275d00002480ba22a5f800b6025bac002808137f50001a4803c080410900e31c80a8cd2c84001836b364015c080268f007ddc82e808008f91065b4803601b78000b408105cd002268803808001b70e43c88018089f671000088802e4c9eb400a80808ed30046a481460755c000060856e3300019c80061816b8003a3bd29400c2302db0001c08001af008868805c0800fad01e7c0806c080080557d7088054080a76f0002c08108080b6d7003e90800a0808663000e3480e612a3700028,
  0xc6954006c34b21c005c080015d0f1f248028086f1c003801d344001c081f80d0001ec807a080011908001bb0350c101020d62c4052c07e0fc000606e7d8002008003a1003ea8805a75dfb4000c081d72b00021480420accb970000088006081909f000704806c18ed94000c3d9484008208036e9000498805408148ff0002a08018188c7001700802f5709943080ea76d5fc004207866800360803f3d061c6c803a0818e1d00028880120805e1b01c6ec803c0a80fc004a0815c230002388064080a5fb003ba080426e114400480802e3901ac94817a01d62803500824a73001168827002a2a8003018a0880016,
]

theorem S0 : RSFrame.seg 52999901000000 52999901997730 0x410400000110500114000114100410414410114510114104114104110415515415554115545114004555515155555555155514115144144554551555555554155104545154055555555145544555155510114555155555515555515555555545555555555115515155555555555555555514555555555554555555555555555514555154515055555545515551555154515515105555114555155415554545545155555555555455555155555554545555544154554554155555145505555555554555155155515555545555555155515115505450154555155555555555455555555145514555155554555554555505554551555515554555155555551554555555554515155555554555545555554555555555555555155555555555555555555555155555555555555555555155555545545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999900991808 0x0 D0 7533 = true := by decide +kernel

theorem F : RSFrame.finOK 52999901000000 52999902000000 52999901997730 0x410400000110500114000114100410414410114510114104114104110415515415554115545114004555515155555555155514115144144554551555555554155104545154055555555145544555155510114555155555515555515555555545555555555115515155555555555555555514555555555554555555555555555514555154515055555545515551555154515515105555114555155415554545545155555555555455555155555554545555544154554554155555145505555555554555155155515555545555555155515115505450154555155555555555455555555145514555155554555554555505554551555515554555155555551554555555554515155555554555545555554555555555555555155555555555555555555555155555555555555555555155555545545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999901 * 1000000 ≤ n → n < 52999902 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999901000000 52999900991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999901 <= b) (hhi : b < 52999902) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999901 52999902 RSData.cov b hb hlo hhi
