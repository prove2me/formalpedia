-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065267
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:03.543863+00:00
-- url     : https://prove2.me/submissions/4e17707a-1181-409d-af18-20eb7a3a6190

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065267. Every even n in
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
  0x8000fb02b3e083ce743624007e14d81800e808002f5015138800859be38000a0808df50012fc801246b4b000180801459000e4080380bf2f000400804e4f000510809208a221b00004c8016031b000014087b031000028824c03dfc00010ce7c60027e08e22c006a08dab0000208004d5080061f006cad001e02a2b0000c2542b800520816ab9001d3480060800a977d6bf8808a0800101281094801e080097703a7b880ba02463c0014080035f0ec1a480b8504fe400aa076cd800dc080085321df2080420800a67326c648012080430f007398809c0804c0d010800802455fcc800780d7958005408001399343e08084080025f20f7d88014385bd0000c08345650005a8800c26b640001c08019990b27588030080010100df98800e080067f1fb8ec802e0807ca300267080140511a80046184e6c00360801d75017370804408249850002c88048b7ac881600,
  0xc1389c00329ccbb0001e0a0b0a900001480120800959002150802e0809829001c74801298b05000300b31f00086081f1ab0000a48102c657e0008203ebec02c6080134f00823081fc02b9080050c27e7800164cec3c00ce0820f0b0001f0803608001c9080024100f55d00164066080030080277f02df48803008012af003318806215803c00340800e2108eecc80cc0439d4004a080083f09b440800613460c00c408002590717b481760800b5728cb4082340800c77006458800605066c007208025cf04f228804608019450283ec803823cee4007e0832119000190807c0805245000948802c0bd5200010cf780000780802225029970833e08b0f4004e064a18008208033cb008ae4806c071034003606bc70000e1286cc007008007551032cc800803dcf4004c02145c00140800dc7002e8480400800e5d02ca3c8072d411800030,
  0xeec8c008608137e7002b1880460800251879414800e02f860001e107fb4000a08000590800095106b91006008b1605000030803808002e7142760862e05d924006608004c105bea88026080283f0b3f6c800608000b50274a0801e0800e59002fb4805e1ca838002a177114000605d9a8000893b4e800640800841a35d50800236340400ae08003012a2390801008019b1144e70810ecdad0c00da0800f31001060809a7ba43400561be8c000a68090f40018080529701ff148038477794001c361c2c0026962990001e08000c508000f10191cd00841af62400dc763c140014076a5405e20800ac17426a880523c7b8400361c6458004408014710c9d3080300802e7f02ca10801808d4285000040800a1434fc00440ad89c002408004430059fc802402e51c0006082141f0010b880280805deb02b728805c129280001007d9a00066,
  0x8040bd000784802e0800529023d0081703a34e00244087b1eb000048811605143c00661a8de00010100002b430680803818c1f0002804c740000605ca6c000e0800e35259b38801c0804111000ea0806c324a3800200814731000328809608477f100007c801c0800f3100128480360289080060809c880032190bf4025208be100078027a4001aa0830df100006480545da8ac01da344f5000840804135000a7880160800c250078e480120802a6b007968800c06f1e000a80800c6d00a23080a205c964006c1f5d74005c0809a1b0004f4803c08001e702125c80640f28a4002a029a4800600801ab1003e588036080a1e300023480a80af95c001e0314d0009c882d380056085308700004c806403ab0c004e0801237025db882be08000b51f04c481220b3f7df000008801004ef4800202249d8001e080230b0986a4801c,
  0x80670300a2cc804e01da90034a1e6ee400100801163147ef48012080057700bf58800c0800017154500803e080014b08001b700bbfd00160801f510109988032080365900056c80280822cc1000c54803c080804b001e84810e122d90006c0801db3001998805a036264008a080004f0566d082a22d3f4c00be01eed0011408004fd002e68802602a1640024080028300739c801808003b3013dfc803c0802947098dbc81080802da900949c80d8080166f01e0bc8160080c6230007bc801408000e5014c6c8030089505700007480e8080010d02342480661000b5d001f08804e0801af300666c8050082fa5b0007e4809a1534c800320800fe90f409480300820ee700012480162e30f80152cc2a1c0208080038f0d1c4c802a350c40005001cee0007c08004e1042438802408030590025e0804208001150497dc809e08002ab1e48a080de9dfe7c0028ae306c008c0943989000014800c08056f30146ec81ea0800017618270801a,
  0x801d4101f3e8802408026f503f860801e5e41f40040102bac004eade4b80194824c200060080123700dca0830c0800f4300660880049ae180018e76130c003a0845ef90000f0801808016f9005940808008f2b9100004080fa251f7c0204080095918b364801e053cb800180826c1d0002b88074080046924d2d0802804e1e000146539a8001e0b9195b00000480520b8038008010a0980040080e33900217880d20801ba702a0fc809c0e2ca400ce186ca0001c08030b9002a488032049dd4001208001f70542e080720800f4f00c2b4803ac556c800c807fda8038a080004303d3ac800c080187703b45c80820800bcf00c648800c08003cb5467b08014247da800b405426000422b8dcc00c401e4a4005a21f120004208003b379f6448026080036d23ac10817408003fb2cc068800408016930cfa20809201f8ec007c08000c5022644803c,
  0x8ce90000408007370024a880240800ceb2f550080b608000c74e21f4808408003fdd6dbf4814808004c715adc4821c080015d2c49e481e2080010f0800259050c01007e2b37ec001e080e609000818806008098e3001438803608002655673148040112734004e0814e7500078081ce09b850300000c8002080bd610010a080ae1df08401060841015000078813ea9d7e400145b8734001e08008ef1d67b8805e28d2bc00322a8d28000a08099cb003564800808032630010f48090861c640126080480b02a51880840801d3f0dfca0804618e12400120801d9f0009308054466a8800303c9df800cc1796d0001402252804180811731000d088080080475d03c66881fe08000b30274fc8064030804001808d8c7300006c80420809283005dc0806809ebf0001c6e3bc800440800449bd82108022457f8c001eafa610000608013d500279c801ec80d480008b5d6080018,
  0x803fad058eb8802e2db544001e037ad0000e080240503386c800a05dcc000860809ef500325480a81b702401060800c2f003b28821008043ed0008e881981f96f8000288f75c001608087850117788026080079d00206c809a03c04800325755ac003017ab84000601a368000608f93c005a1c3c180024080cd8100050080280da6100008a7bd60001608006df01c3a4829c08008231d84d4802a054038001c080246b04d5b08002080012553dd248066084922f000220801c080050b00aed880500800b937ae888803a0800ce50020f48054034a7c00080800869001c0c8072308008031e164254028648a5f0001e01fbfc001eae75480006bb02b4000808065b900100c800c082789b0001b480246cd414000408009770043a4806e2494e80030056f98002808001d308005cf008ce9000203c3f400940819f9d00039c8056,
  0x154888001e0801615001024806a10d448015e0800d2d0059248292cd3d58006e080230905ff6c806608123eb000c80801e08012af004fc4801808006790164e4805e3b3a480024085c13b0002708108080108500f90080420827db100006c823409a75d100000c805669b188012c06e1500010042630000e0800611217aec8010080189b1e13748018081804100042c802c086f7c100009480d6079c80008a0804f7b0332ac801408070c70008fc81a408036530335cc827020a68c02560802d3b001290804808015b5325020800e083307d00040480060819891000bd8800608026ef017b9c800402b74c003609d9080084389cd00098386b000222086b6a50000348078080aa170006bc807208003cb0044a880129f1fdc004046ce840006bd3198007a2cb3f4001c02c2a40036080017500b2e080180802da10021f0802a080b69f0005648078032f64005a0801b3b0340f884b8,
  0x80871d00fc04800a08005a72d8bc8803c080aec500552080780800a7b0362d0816405f61800c60827e9b0000ac80d61d6c10003c08eb780426080c49100026480d26046080018086da350001f8800608006650b21f48018a5ba9c0066b65350006e08159b300213480ae3145b8001c080b40d0004208066022cd4002c08005a70ddaac800408f8f41000024803208006c500e3f0810208052810004c4802a080863900653881020804f49004b8c82ec03f504006e0800cb302020081e0d643c0006a0e7c240014064dbc001cae8c3400120802bfd0011588066036294007e08000a3080016122a5e1000c080521f000f78800e1417f4003c0c82ac0010080090500c864807a22bca002f408348970002688106c8184c0020091c5bb00001c807608001fd051540801402cd08001e01f34c0052ced6a8008a0800f7f004ac4800806686c00645a546c001a,
  0x184340000a02952c002c8aee6400280800cc746c7648042040380008008064c900778081a808002c50063f080200800c6d00d990804e01c754023a030ee0009608029e30129a481ce080035901b0b8825e1ffcfc000408002410745748050081c62100009480040831a8100039c801403845c0016087f78002c08ef00002ed790c4003c08000e926febc803012f6cc004803753c00027ea6b800b20805ea500065480660803661041088807e176a54005001d054002e08026c90005d080a80804031008940830208019cf05303c815a08ca53b000048805c0516d0012c08042d3002468815c08002690289408022082866700018c800633fcf000f6080a987000e7c800e13428800160a7094005407ee1c005acff96000540bcb98007abb60ac000a27a47000488593e0000208025cf00406480240801b590047cc8054,
  0x80380b0085a880100801ba7000c1880388478b800043b3f70002408002091f9c38801208004071c2234801e08592af000048803208001c10ec33c802a16745000181a5240001e085242100013c80600803ec50062e4803c08029ab0018d480220801ac9000cd8807a0801f390024f48018028ffc0004307074007e0801951000c6080c2080052f0800665005df500060813f070022308114080017f013ad880b48de140007629736c006e940b5800dc2b0bc0003c080d98b0001c8803808007cd01a948802408287f5000410801c4045c8000203bd94003c080023b08fc14824608002ab014fb080de69f95c00101f31dc001208011450273908060128b50007220b0bc01ec07fb8400fc08f42403081aaa64002e0800c913b62b0801808036ad001140802c1e74f800ca0dd75400143fc29c003a0812671000a98800277ed74003c7d2da4007e,
  0x4953c001824cbdc003e080006542617080cc07fa98001c08d492f00006080a80800d55004bf0803e0804d4100043c804e3e04b8002208461510002dc8008080883d0056b4803c21c4b40058083159100012c812c08010f304d904814abce170021e1bf194009603efd8006406d6e0003808100f10004d0802802eda0006e2d595c00700b519400da12763000241a74180046080044305fc6482f6104ab0002e306ffc007a08000430800139062b61002208ef74005a069048000803e998002e080464300402c80140801a35004a5c801e07f528006a080018d08003d101db2d003804dabc004e0800ce5004048806008200f9000778807690d4ac00740800c610016dc8070082bcc00140269e4044a080122900218881f6081595b0000b48030db33cc01ce01cf2001ce656b2c005c0eab0c0004046fa4000e,
  0x321f24002a080006b0a251080180800e87000f60800c0800e2f006c488054080664702496080d24ecc2400380800151094084801801c8ac001e1164a0004e0f95cc001608033470005e880ba03717c001408c7940040026d6c00ea0806929000dc8802a08136850001a480140804bd902ddfc80d608024a102f28080fe25278400ba17857000d0080501b00111080125d2c94058eb22750005608013ff0017bc80485ef8bc004808007db2deaf4800a080035b32f250807a080e0d7002c5480b2080025f4fee288044083fce300055080360800fd10016fc802e08416750000788020080a04f0005f8806a081b9fb0000cc8048084bca1000294803c0815f5300030c80b6080c6550011e081c0a721a001f208043e10005ac80020807d77015838804ecdef1400540d84f4032808043f904f86c81ee09cc68003a086c44b0001d480020a39eb7000010805e94bdec0002080017504b050809a,
  0x565fc00584faa9c00620806bbf001618802e1e3f54001808289cd0002f4802c0800d3f0023cc803a080002f08000bf06cc01006c7367b8001eced93c001a080008909d3d8802e0800d1f01190480180b154c007208011d126749882e4080121f034b8081ce08c5e9d00008c803c03c10400760803091001080803c0800d790087d8803808001c10554c88010180000bb277a880261ec5b40082c887e80090cbdb2800207d0098009c96569001f2080276d001dfc804c076824003808384fd000064808e080009d080055703f0a9004205514c0066aa61a8003c029f4000021e8644004e080136d0015e080b2080476f000b948018080187d108084800608001f302e080803c081dae9000108801a0801a870a9084802e9688680152a88764005230705002602675b0027c0a730800180800c0b3fb698802e080016f080060d016705003c0802c4105a09c8006082289500007880a2,
  0x80252701062c8096085f80003c08136f90001f880300f7e48007a08002a10b2dd4801e3858f8001e117af4001207bad80048080376107a58880be080cd630003248092c1a5e8010c0800f5305ee90806608038350173f48008027cd400240800c9d0433ac8006056c2000220488f4000611be30005c080c011000128808a7aa74c062a0803cf1000950801e080a9b10032a480820c64b0004808005cb411ea080620354dc0028c7c614001a0808a5b012aa8802e080014b022efc80182a3354002606c1c0003008815b70000a0825808004a90046f0802a044d1c001c63d13400720800a970087c0804e080031301a13c801e02c95800660b316c00420800053152fe8800c14748000600800f47016ec08068080160905a470801e080085301ff6c800a08000ad080013d08e3e100382081b000900804fcf00049081f60f8ea401a00262b4000c,
  0x80031d07c07c80dc040aac00ec08002878a60ec81a407fef401e0081ef130000dc809a080038b006f608024059bc8000e0224ec002e080235304d7608002113734001c0803cf7000d5c808a547110000e08005d100335c80341dc46c003608142c90004e0803202d0d400220800607057d6880240859e910000908060073d1000788a2c40001801c9b0000c080108500151880680b608290000088022111e640036051e8800145ebfb0004c0a4568000c08000d30ee7a08030cbdb40003c0806c83001c08802a0802e3f05b2fc800e0815c65000358808a4a97bc00fa02af9000d4080151700231880c62bc37c00dc080083f10b8ac8078167a84044a08000892fca60802a0800ceb8cc6948066080c9af00024080120197f400480811b15000774803c08091bb005e4480260802b3101a8a880120800de70d1bdc805407490c000a0800eed005058801e,
  0x801645002d80821a0801ddb002cc480140801da50d03cc803a1280d0003c08035bd002358800208ff60d000014808a080050b0088a0801041d000001208375ef0004148050414334000c1752ec00060801c2d01cd688018791c0800c4080017f080051100b221005c080040900d3888006080715900031c804608bf399000090800c08087350007f8803208005db033914803608207df000448803a080023b5aac5c80d8070c8c02a038f1e4048844e97c002807a54400540800bdd001944804408020770899bc8048949ff4001e344a08006c74b7500052080ad450054e4803c08000ef0f2ff48006082108500124880182a970800541da03000ea0800b238d57cc800c0802b1300af44801e08dbf41000018800e647bc4002807d4b400200804a8700094c802208005d10149e880080800dd5046f88803c08001d36224f080060800755004ef48048080a2830029a480b40803a1300049c8066080146b0025a082fa,
  0x82823d00030080320845d790003bc801008001a308fbd48038080098f22e0d4806408003df075bac80263baef802085376d800c0080018500d368813e081673900168c80380804aed00821c80542d39a40028bf556c001e034668005c08099cb00023080040805411003a0880080801bf7002278805808001e72bac2880260b104c00360a2590004802ee800036acf2340016080127900859880c2080636d00043480f609297803520803a030003fc803608001cf08005cb012b5900f814b0280042080210d00296c805eb5e94800301800005080003ba7ec3900140e8fd000483dece001aec8d0b4007e01a6b800204cb5a8002208125d70000cc80620805cc9000b8080668db94400280801d95061644810e08000a3159be8804e0800f5900e34c80f20804643001f788064213f0000380802047001a908018037660003001a20000160807ced00039c809c08013870a3d7c830e,
  0x10f52c0072145ca000041824d8002a224bec00261efae800a2136514002802d474002c08001b1088a1480040800eed10c5b4800e0800be90cd3b880300db088001c0899551000090804a0f578c0178080675b006a74802a080022301a388806e0805a950018c48030664b5c003408028db00864c8048085b25f0000fc803c0805003000a5c801412f454003c210f8c00128b5a88038e080011506e60481a6398de0033a18fb04006e073d500010081028f000390801222d55c00840904a77000024800808057d100316c806a08002dd7f4ee0800c5d5b380026080262705e79c800c08003fb03ac3c800408001b726847c8026049e5000420806253000254803c08529a500004c800a080260b0009c0800608d286300002480e408005d5009a2c80b6080238f000d008040080238309a980832634e524001859d434001003b6040044081d24002e,
  0xdd33c002e07ee280078067f9801b808f924b0000288190080074f15c048814408005030158a0801a41a3d400663ca5e000ca0800be902d534800e19f57000040800fbb174f4880300801e4d009858808c08000b5080024b015b310078080065301c700802a0806053001da48006080351d0008e080060c6ae4001e08008290a69e880d008004c125ada8802450fdf000cc4586280398134c480142080416500071480720800a570072c08084080123700d63880188a1e180014080836f003ee080d6359f7c00540afa4c002a223bd8000e10ecdc0024080032b136a7480365cebe8003402850000620cac1f500000481120800bdd437b38802ad6d34c00240328d400260802ab9001970802a083fab700006480400801c730046d4800e04b44000c00cbfc000a008002a10800805007f81003c3e7678002c10753000cc092cf8044210c6a40188,
  0x800b2901649c80180669bc00243e8724002e0a46b80006081c9e7000fb4800e08009ef022ea080124843940058080014b019e9c805a2949d803e608001fd0c0af481560805da9000aa08052080234500ef04803e1e964000640800bb70ac72880aeb3513400324753a8005209196fb00003c800e26e5280006081b91100139c80128c0108000401ca40007ed6f554001808d97b300002480121000025080006b1f14910008080365301e4a0805436c8f8025608045bb01ea8c81080323f401ac080023b08971c806a08016bd0163b08014a23f5800b4080098f0378408016020634010e0c38e801260801f0d001794826c080175d0025c48004080006508003f105f9dd003208006bb0399f8800a281ea4000e08005810800823002c690010080026b0b9a4880241b88b00006080077912fbc480260e7128001e08005d500851c801e3a4380000c0800dbd0c5c388004019b60006e,
  0x8001d3080025f024a69001e469524003005e17c004a084e169000268801e0800125112804803408003013e127c80060800f0b017868802685ae3c00702a7bb4005008171e500010480040800a7b02c90480060800eb9014118803e0801349010dbc80640800e090d1874800cb0a99c003808006bb06089c80ae0800aed00f8908094080e537000b5880120800b23019a6480020e5d0000d0082ef430005a08054043f38007808068d7001f9880e01a5c88013611007c020c05fcd403d0080166f0b5a34801e133368006e080017f08001e7017bdd006651fe00001e08745f3000154803c80f5ac0054080013308002930108dd003c08035bd002354804c02f97c0050080759d00277480b208fe16d000030800c08000f10217c88008086738001608038b7035124801e080178d020d00806201ffc400360803f0d000b50800c08011690059a88010080ae9d000e8880321457bc001603b83803cc4e53d0004a,
  0x880929000074809608002ef006700804c0800b3f173a18807a080045d003c4481980968b2100001480c02ada54000c0f6d04003a080333501ad18800209a4440022080c04700927080423cda940012108be8003008045e300052880e408eb6000c034cce0001e01f7ac000e1a4818003c0803b590058108316118434007408000e56fc8548460225eac000201e038000a8b6134000602137800140807af9000610809c2deac8002e0805077007fbc80120914dd5000018805003dfd800180805123009368802408001df0106a08066168d34004608001a30101588008081dda1000598801685c62c00a8082ee40054095773300000c809e0f0988001c080052700c2a0811a080919d0059c4820c0cc1fa1000004801c080050b360dd4805c96cfec002401ed0c002a11f338003c0808fb90009d0866a08000d3037044801a0801d7d0ee1d88028,
  0x80a3ff00cba080360291fc0026816a28009a0800d8555083c8044080703300083c80460803a270146a080200800047080010d6ff821004c21e1480050853658000a0aba2c000208007c90c0cd0808e0cbb2c001e039ac800500fc7a8005e080027708002f901362d00480800509003b4c8372082027f00166883aa05d49401f20800455176c30806608071db00044c801e080aa6b000208806608031db02a13c800a0624780012029b440012080006736c3c080863a14c400485ca55c000a08003c7045ed080140802113000808801e0850263000394803c0fca7c001c1809cc0012080001f092a1880680218a800180548d80024b0f030004c0822a80020080020900cf38813c084381700054080060746f4005a036180038008001f7031880839a8c784c002a08008050098b8800608012c10779ac802c64586c00060800445666548804604d4cc0068,
  0x800e091df9a0801808004eb08ee30802a080603701a784803c080073700e1b4808c080006105bc0c80400804031002d84800e2f687000180800ae74799c0800602d374001072921c0060080d081003a5c8036a4b1e8003830f598002202c2ec00800299440064941d3c00084c7bc400520803aa9000c488048081b09d00049880380802267004da887fc7215c000260800469003284800a17dde00050081003f0002c080340800175080018d01f93900247cffb0000812f680000a08112a90003b4800e080acf900b390800a02b59c008c0eca1c01f6080732b0149b880300272e8002408001d30c3b7080020270c400ac080070900a04480120b6850009e080a27d00e1bc807808030ef000584801608000430febc88014080020908003ad02143100ee08008710c101482ea048160008a2292bc02040801ec7001214802e0800fa7023aa8808608003a9085bf48024082bc570004f4809a,
  0x802ab9019c08800ed8f9ac001263651800421bfbe400363aa9780010057e280002080083f00b504803c0800f5b1b704c80ae098f8690000108004048a38001e080042d1176cc801e08253490001b080aa063f9400a06a5d8c01aa0800985037518800808983b10000688024080a913003370802e0801f4b0283ec8122083a9ab0001708364156bb80032041b6c00060801e01003e68806608004b100a5dc80b8022824005a1bea78002601cec4000a8314c8001e03b334002428f02c006e3585e80018079a38016e0216ac001e080067f00a340804c100003d828b588014080013314198080280812b3500015080740fed08006c01c690003407f2d800a4202f40006a08018eb0022748048294ffc03a40802da900054483420804025001790806a080337f044e1480729651d8005a0803ee7001d7c80360800053680958800c,
  0x80170900c1ec8002080025903378880180d6bb8007208a374006c1d63d400e487a59401f60800065486048801208000c108003a904b0e503a40801f1b006284801247963800180357b8001001cf08002401f440008a08005b308db4c80060806377001aa080180800e9b0012f080120486840026047f00000a36be5c00380cea74008808001a501f6bc802a117be8000808063c100dd1880040802089076b0080540790380066080011901a5a48068080444500079c80540692ec01ce080ff4d00101881cc0800049080006b19d161000e0800dcd56f8dc806c02b58c004207dab8026e080074b0068c4808008051f70369a4800a05005800480805615003d68800c08001afa388d08002080008909fc5c8058082a24b000114802403b544003e08009fd012bd8807602c36400145138cc00e208005e700e5808042d90ecc036808278cf00070c810608057230004e08114,
  0x8001bb0cdc6c804e184ee8005eba293402ea080605f0102b8807267160c00a6080dcbd0004f8807e0801eef01989c801e20dcf000b008002930199108142396f9c00e489e11c003610e858000803a89800640802593015a20803e08024d7001b34809a08032e9006f3082eed7871c00025e23b00076080061f53d21c80180801f9d07b7bc801a0800047080032b04360100188848f00012b3e4e400307577240060664174002204948800140804f4901576081b4080860f00058883ba0a9a1c00180800277023034800209df087000010804208032cb00094c801e080043f6644f0800a13ab8c0044080496d0007dc801008074e1000354802c402dfc00340854e3b00003c804e0800f6700cc788098080b8b700a7a8801c0801b7f0012908036165e1c003e08003f10038c8803607cec400246f7f3c007803d0e4004e080010101bcb8813e0800eb7152e948250,
  0x80128f00c99c8024080d069000b7c800e039650002e0800355138e04805ad5c78000120833ba1000594800e08037c903d940801c0801517005898805a2a051c000c081744f0000e4802a08115cf002c2880780802b550c5ec8802c0800397021320801008016f7049680812801dfb00096160e7c000c27b0a402c20801f490014b884920803e2f018b7c802c080022d2e79b480060f3220002e706374012c4b498c00360800119113f4080900817407000420801e08001910800287057415002a08003135cec50803813bfa0005424b908005e0800fb50014c4804a081bf370000f880420232dc000409aaf400b003eadc000c0802a9705030c8012080fef5003280801e46646c002a0801b730299f0801808002f51937c080c603829400240800851001f0c8018346ab400125c618800460806ffd0026348324080c7bd0098f4802408d964500003c80262adc70000604b5440060,
  0x801f0d02c50c8010080724300e2bc800e0803ee7021940801208024cd0082dc810608000c12e7490800215a22c00360800c77001b208010867c0007940800d010022a8804e2ca224000aba9918000223026400400823f53000b1c80180800cbb0063cc80500800871117a0c800c082496b00067480220803b39001218803210de3c004c058464005408045f50004a480320a1cb000b4080334704b6f8808e0343140012d7e698000608001f723b47c803c12a0a40056080a2a9000208846e080326b0005bc801001f98c03860e7110001c62db5800680862d710000688010197418005423f4c0005008058f10062e08054081d4130006588042049754009c080033b0925cc80460800d2b001590805408337db00031880541ca6a0000c081b1b7000bb8800874292800520ae204003268ddf00004080042703bc28801808023450581b8802004b8980022,
  0x1f22c002a0800025080023375e451006461e2e800720f8ba40012080030157060080e60800c2f0a5bec804c08249c1000aa4816a0800a3d001bf8832a08012b30033f484c810292c00042cde1c002a08201ad00007880022dcf2c000c05d3ac0012081c0030018b8802801ab68000c2702a000188746b00006080489b000a5c80d208000c508000c7016e01000602097c001408005650388c480828db238008c0c4bd00022080045d66891c80121a7378002a1403f4000eb9cd6800040802e7f04a9108038080e14f0009a08004080d5c7003e8880480831e5900085883de080b9e700017482f60800463108fe0801c080468d018df88192080298700f66c801e02092800440800f0d094c00802892b8f0003240784c002808003fd073e24805008024d900eccc800a08113270001688062082ef03000094801e01e218006609ec8c00120a6ecf90000088096080281f0888048018,
  0x8006230295f8801208038ff0018b4800c7e7cd40050080132d0ff464804609282000c60d92e400fcaa07b4011c080049d031c4c80400800ec301f8fc80e4da415c00de37cc20048811c590001c57a1e8004a08003b306a89480360802c59001628801805d5f8001e06a2ec004608005992c63a0800208004d501630c801e3db1a000b8080508301c29080782ba940006e6eddfc00041d2f44000202568800c43961b0005c080025716e508801208006177bf91c80360800067081de8802e08002ef015e64801e08007130022b080a4081be650001e8803a12344400a2081dd970004508006080051b199434801408003590f3214809608018b3000eb0819e08080ff000364825608003cb05ec0883b4080006108001af159b410086082cc650001dc801817fabc002e6d6ff80018080694f004f08800e0800cb50ca4fc800601d170000a0741fc003606d6b00056,
  0x5923c00280801159033d5c8062080018d0c1ac8800c231230003a7a3a84002608097330073f0806c08100ab001c88800a08d5340054402da4001202d9d80018208d580026096e0c0052080d82f0001f8801257b13c002a080122b05e6808038080385f0023f0805a0825bcd0000dc805e08022850008a08078080038b005fd080420800581064adc84b808002090366bc857c087b09b0000448030080245f014c4480184dc654002208727930001b0803855eb80001c4ce5e800240808c2700030080060800b7b0634a480086d5bfc00280205d4003e080ac610003c8801c641e20007e080e8190009cc805c258fdc0054082674900091c80760801ee30bcce880260808461000794803008fa58900004c802813aa3c0048080067f7bb6dc801e141f90005a080040703ddc4804e0800175011b80800c08226b7000078801208001b70083dc8042080358d060fc0801a083cabd0004248022,
  0x8000a708002090401010040b8ff80007216bedc00724b496800620d1f74016008025b105f25c80b408001b105dc848240080064701425c81da0800463020ef880440802c0904b370837005c8500026080732b0043dc802a025fd00018080f773005560801e0b9864000a0808df5009c308062090f1400d808095b900d93480520800409116fe8804e08017a5003bf4800e07b4c0000c7214c80010082b931000168800208104bf002bdc80480803121000a4c80540a85ec00340d131c005a15f9f000980815bdb0017808012080123144a9bc800c05768c000a0824ea100111080ba17cc7c00060e24d0005608001a3031f9c8004744b4c001a35fdb800d208002f504e94480664a3c98042a0800859005fc483b602bb0800109871980006039e040044080122915ab14804c3d6cd4006e08000f108001b102f47100060803feb003a0c80520804d1b0084c08002,
  0x801993001140832c04aff800185ba36804b00802d43000778809a310df4004202cfa000060800a3100435c80060800029080017f12a1890014087d29f0000a0802274bb6c00b410092c00540dee64003607416000080228d0000a01ece4000e080258d000860803ac59b74001e08005ab00b0d080380d5f4000180800f53285850803478d4b80008081231900387880461a8e5400322c063800300810e8f0024b880280aed080014950e7002640807d8d000d2880ac080028d112cb080066e1fcc00de02e398003c0829f93000270801a027854002a080045d0134988078082c9db000488813008001b13e2f988054080b915000210826c08001cf0091d880ea21ccec005a0800e710035b08006093a34010608017c90009d88018080273503bfb881020800305006864800208195d10002c08006294f14001e08155fb000988801c087a7bb0000c08020,
  0x1c1a6c00620800551069938830a080021d37a844801a080050300b20080120800a9f061874800a082df9d0008b880660800cbb01b0cc80602f4c84001e01a400008c0800d8d00129880a80804aed0239688054248090002e0803b8900f36c8006080139f1d7bb8801808028070022f880664f0e84002a080c6650021d8804e19187400322ce138003c02a44000be08000590e5d948014080062300661c820a080e2fd0034888076275fc4016a0ae379b00000881b4700fe0001a080127305685481c8080014b2035b4801c080539f02337c806e081debd000178800a642a74014a080004f0bd360801408115250019e880548e4fb00024567b4800063084d400220806217007e48801408004d5027610806a1b713400180802fe703c114800608013bb216b40803008099bf00162080a80801951001590801e04392c001408004090044d480820814dbf000528802606f04c00d24f9fb8007c,
  0x805e6900054c808408042e300092480a20801a87000a6880126890ac0086a1a968003008006f7082a68800a06c6b40008087ba1900008c808a0800d21001fc080d201f17400e208004c7017418805a0818abb000b1c800808044d700923c800a46590000060b69ac002408002410ff444828406d25c03f60bd608022608000950776f48060086f7c001e080165500dd10803e1a9f8c00040801ca5008754804e0deed000241e38e800500810a33000188801808025cf0ba818802a04931c000a0ae2d0000e62b1cc005208000138ce650805c61d9a8001008003e508005d5004cc900200f9ad800b208001cd0099e4802a0800bdd004ec0800c08030370080b8800c0800679006ab080920844c2f00035c800a0d5d6800300804b3b00487880140b0dd0002a08025d9001edc81842b63a4003c023cc4002c1e7a8c01380815d3700128c823417b69c0220,
  0x1b59c004208d150d00005080180808893001840804c080046300c4688048086444d0000a88074072b300034080082908fc2880543c8760003c4ae0f800ccb48d30035c0a1458028c11f9400020b9c78000481b3070000682a474006c5070c4000a100ff8000e080914500025c8024080085f001c0480340801d0900300c806608056f300a0e0809e080c385007d3c82bcb48a0c002c60e6e4000a08001612015408006aec32400020e8bd0000a080040f038ba4806644a4b0008c0800f0d0063c880b2080b8750032c480020801229003b50802210000ef01ed74803e080064700c67080400811bfd003c308006080768b000294804a0800175075230806a3a1844008a8c2fc8022a066d9c017a0800dff11d14082aa083e1a9000234801201f2480026085ec510000a4800a08009e30021d88002081e20900008c8028042054011c08052c3000acc8004,
  0x81ecdd00015080625fd47c001c62ee5400a8080013308001990208bd000e077ff8006c9821f0009408001df02b1e8800e07fc04004c0800d0f124b3c803808011a527abbc804c0800b93005c94809632e740003c087b619000168800e080396b00a3c4803c42e62400540800f250025b4804208011830040a8808a077c5c002a06812000b40801e4900d988809006dbb8011408009eb03221080100a6ef0005a0871fd100003c800e022d00004008000658c2680805008a3a00040080004704dd60801a0807ba10097ac83e4030784001008013ff027a74806e4998c800be195e4c015ec2c09000120ebffc0010080059f027c24800612a7a0005c13a608007065a9a800240800029080033b05640100080a1f3000660834b190007e48022041a6000360808af500024c805408000df03f2f4806c040d1c0198096babd00000c810a08004b1005330801e,
  0x8003ad025344802608005a721e128800604bb0c0052080024b0182b8801e0800b892aaa948036894d5000082df9e00030060a40007803ceb0000408000ef02d91880120802da90020ac8032080032b2575c0800c02f098001002c088004403a58000b80800af37c48b080620806187019c6c808208002e3a5e9e8804e02421c004a08000b308000b501ac1900067ab094000608942170001008004032fe8002c080074f52aea080ca0800de7024f6c81ca0eb3a8032a185a040088552b94000608005cf055d5884220801877005fec800605c5d800047aaa5000380801afb004cc08018157f90000a0800f6b003924807a044968002e08003a92138c4802c0800b653d0b8c803a2aa6e0002acd7694001811c55c00b00800e2700178c8010029d24006e22060000720bf3bab000004821a08000c1224988815012eef800d84845480384,
  0x4d73c008a9a91400060091380000c0800359085bd880120801aa700429c80840497640014080763f00bf2c802208005fb581f708014b2bdb80006094c79100001480400635f40008080349d07eb3c829e08002ef0aebd0852e24e5ec010e9bfef8007a081640300017c80280800871005c1c8002080aa390004f08048332c80007e14198c005208010f301002080064347e400b60811c9b0011f8807202de5c000a227910000e06266c0034080b0bf005e74800207734800120804045005dac800abd8490000e8c07c4000408161470001ec80420767e80044080003b0e3180808e080405d00ca7485400809283003b64801a08004550056b08438081e3130001c0801208002690064348010081989100009c800c080086901ab44801e0317b80020ccb51800340804fcf00810080081f84d0003045ffb00046086335900012c8012043ce00006,
  0x30f8bc0004080a31f00069c801802a27c002a0800f5b392dd8802c0af15000460800083048894801846bdbc0026163d48005e7dd384003801e06400520cdf0800e40645f0022a08009f5001a8c824a7c288800c608008510109d480320806539000ae8835e08012710784748048095a24f000024800c08009fd03d2cc80120800b9302541080061cd4fc00022d6a40000c2789a800d814e6a8001608001d326ddec8008c8904401140802141006724807208013d5004310802408007c3097c28801232d9ec0012080ca9f00032080306e7040000a037e6c000c4f9aac005c0798ac011e01dbe00650080286700ad8080f0080b7290001a08004044838001e0cc6cc002a0e53080080bd237800160c114c007a85a768000a08ab50300006c80380267c4002408046d301a224805a126f28000a,
  0x802209023afc8002081d4490008f8802256b7640066067cc80008d28be8000a080028349d4fc801e0802683062bf8801e08004eb014454801a03abb80058083bd9d0003d88050202e380024080102b1238e0804608000b378ff9c8090080026b67b78c80660c3c1800180803d37005c88807208fe5c001208001cf080026500fe11002a0514bc00ba0a4b080014ad27c00004082f1c1000138806c08013f300c8a080540803b9f0056e880440816ed90027d0800608001919bee4c800a086dab9000030802cb21c3800941c9cb000660800623002fac807a39bfb00162082655b0000a4820208285c50003a8801a0800c8301a30c800408020770918b48042080183701e558801e0813c6900018c825a5176d8034c0801df5110dc0801e0812eb3001c44804e080024b10ef48801a08374f9000734802a021b6000c00b32a0007e042724005208033f1008ac08054c4e948001408015b500c770801e,
  0x8008832b82a880a0097578d000018809808006550e1298804608004451bdfbc81e60eda8000d208006a101c0d484140814f8f0009e480440320fc001c080152500bd2480f20800aab0016f0806a08c5e39000054807a080b2630002088012d76d64000a0806bdb00045080026a034c00040800e6b01503c80b0080037110c21480180804ce10003dc80060800e35027038801e6d7cfc014408003a90674cc80724588c00096080061700349c801e0801327035a38805e081aee70001ec8066870270004ec8b2b4000203e8700030030b900034083d70500049880620800455012b5c801008004a9003ec4801e080564b005cb8800205fdd4003408001d303dd34802001cae40024080153d0b9a14803c01c714002a0803f67001c8880780800355004738800c06148004980996b00492080a74500017c80229cfdf80024080bfe3004ce0803e03d1840016180000d7ba5d88044049bd0000a,
  0x80003b08003e5045bdd000e1012b8003c080157f2b9f408100080098f06aa40800c0811629000318800808c2d89000028801808009ef0282b88010d9492800c208015c1003db4805e1b81d801580807f6d0004a880a201f7e400422eff90000a08a3d750000b480a2080001f08000830be5a901dc11aa00004c0800557008208806e05b49c002208000c705e8188018246e880012be0014005c01c72400960800853151730801c08002690af57880443afe50002e081f1ff000f248032091ea05000010801e0617d4005a080004f08001750b43a101da080006d0f3ddc845c080202d018b0c803a08000e508004fd010141004293267c002008000fb6fb7ec8058080813100cb4c80320843cb70004a881120801c550024e480b60827c2b0001a8800621c4c4003a19a86800c2100304001e75194800822e7754003202a1d000460803b3900513c800608042f1022ed8800c080032b150900802a080b48b00ad1c8032,
  0x80030101ad308026080904300026c802a0801e4f000e50803c08006df522ba880340808d23000b7080383e170000300870eeb000020805e0d6e54001208016450012c080126c21b4008402835c00480aa9ac00bc0803a63019eec804e6f63d000ac15d6c8007203f2c40008084a585000214869a3b8b300038080302300d4008130080042d00d260802647c4bc0036081be870013788010080d50d0066a880120800dff0172d4805c08009a90b4a3c8018080152b01419480060800f312e2bb08058080049d01a1008024a110d80006080021d32b5cc803c0371f400541f097400c8082792b0007c480600800e3b019a8c80ae0800565080096b002de10018047ff0003c081f0b50000f8800c01b3a00064080052900c918801e0805da301a70c806208014990466488016080006d1acebc801e08000c708001394463d1002008008331d2b7080166286a40036ac56d8000e081604f000be4807812430c001c,
  0x8010bb001830803c2dd5d8001208447e300003c801420d5b40018154acc0204cef414000408005cf01b8ac803c08006bb00da6480cc08032b70029dc801e580a400110070c600034027b58006c8d4320001e080166d0938dc80de0803e230008b88044075620000a069744001208016a90713588018025218006008005030094c8802c23f4e00016080025f1c5c6c803004f02c001208002cf066990824c080281f0113e881d6928a2c00100e787c006e07fc900024716fd8009a08132af002b4480440805507002eac802e0801d4b01bcf0805a0978bdd000024800c2d3804000234bbc000120f6d2400040b4b1c001414600c008208012711da528859a08023590530c4802c11b954001608008dd059d90800e0a883c00e808095e900099c800e019bf8037e7c71040010083118d0002c4800e081f1dd0001308040,
  0x1fdd8002a37fa54002a08003c702a050800a084a72500014480261a797000586cf0c0000c0803fad00757880020801b2f01828c80462b318802d607220401380809373005db483fe08001e7086000806a080531d001b6c80320296a80018080577d0026d8801e0636ac002402191c001254221000040800da3026dd8805c089d58b0000708004160818001808048970266e8800c07866000240800f25008fe8808c08001751c408081d80f303000da29a46400dc088b16f00003c809808007450a1d7c80420868f0001e080b0cf0024bc8010080062b04779c801808005c90058ec80960270a8000e33d12c013c0810b830006248230080017518a9b4811e865ba8003c08003df032c70800e0f6f64025225939001921cc24c000a035568001a080115f02f6d4800420c5d4002608017f501aed0804e081e99100017c803436375c001e,
  0x80344500045c80840801e8900179480300998dc005a535fc8009c0800199011bb0800e0803b710053a4803a08000df596a00804a080314000a0b5938005a086d4ff0001bc8008096bfd300001c802e08007e1003c18801a082959d0000a480820b0100001402d968002e08004933746dc801207dfe80024037b30004a5b6504003408000d308002570aa51500122f2b90001808005771ed2c08102080061f0048e48054092d5d900002480120858f001c4100002942881880a62c3b5c004805dfcc0050314744006a03a0080122052e64030c080715d000ee481ec422d04002208001cf0107a08030a9e6c0005010b4a0004c11cce8007e61776c001a080cdd9001bf8805808000c12a65b88042080c4cf000a748038a1e67c009a0802e19070500803807d2d000464eda7c00723f3f6000da4745a40046083ecf90000608134,
  0x8064ab007494800c06d524000c029b1400660758b8006008000c5080022301678900c053dc1800202cfdc80012080047f003bcc8030524b6c00483cc484006480646c00f81143c400468128b000020801b41083df481180807b0100d4f4801403d934000a0800ef9002be080120801df500102c80e00801a350041cc807c080312100e46c83ba08018770ac230801209f45c002c0bd1fd7000004801012b84400d20800b159910b081b60800a490053c4802c0853ce300022480601a35940018080009708001b70c91b5008e08002cf00b70080620b857c00100806a4b0163ec80140839bdb000434807008684e900003c804a46f180001c35eae8006c08000c104b6908050080037705c210807808012df0064a0818a01c22401343df2bc020a13627000400800101023d908054080aa7100145881520804f2500088481f2080064900536080248ad7380018070c780022,
  0x8001510800293016e19002c08003b906a6408004259c3800ae08001f302388c8024082c8430003cc8162034410005040ba9000885f346000e60512a4007008f5d402c40801247266b2c815024149402f408002e301802480500345bc000c1495cc002e081079900027080140805f3501f5f8803c0803745000cb0802a04efd400280800bf5049aac800204ff78005aa88f8c00660801003002d5880960bf8dc00400803229001e8480f00908ac00020811ce300197880521f6f8c00023d8e300018023b6000100800151080020b017281001208033d30004bc803e080e4d3000ce08024097e57f0000288058080016704a74880020307b4012002848401780800a3d001a1c823008051070082348414170c5c00de080204d020e908018081190b003bc080041a2008002c080079f4581a08006080038b080058f007085001031f26c00240aaeec00d208012bf0044e88012,
  0x121b30002408007c3021048800e080023b080037702458d002e100000b08000432708d100ea0800af1034f8c807e08006bb369a20800eb3d7fc001023aa8c004e99a7e800185de808000c080006708000b312bf41001e01b5dc00420403800078080085903327080140803f8b0140c8800408002dd03d7a0803608001a508002d700f6b5003e1c2578004008004bd005598800e0806ff7011bb48010142e6c0176080018500ee30810e0801613001034804c0811aaf00084c8008084ef050003a480160808ce900126080120a0af4002a01c75800f80dff5806fc0800773131c8080720802b13024de4801c08000350da85c804801b804000603cd98000e5465fc0076080088316a4c0802408009354729988024080011902a690801841ac0000380800923002bd080120800409121f9480100a2c3c002403437400124d3e2000025886ac002448ce8400220e7390008a0a17540012,
  0x80b9b70029408014080098f001888805a0800d3f0370dc819c083677f00009c812e08000c108001250552110004080019900ac9880720e9874000c08005cb006bf4803c082773f0000e48026202988013808099410005d882e008046a900e53880480800aab11a2588006080e65300228c800e0800f4f01d8a0805208029f300b064808c1c6e1c0286083158f00025880125013cc003e08005db1a44d8801c08001250108008078b900d0007208090c5006d5c800208000a308001b70e225900060800c5f013114802808001eb0119f4803e1a2490003a08060cd00657c804406479c00106ab924008a0800fa10611a080240800133012c18801402a6500082080013701baa4803e0e06f000e4080877f00aef8804c073ef00350083fd570000b083822bb81c001e08025d90eca90801492bc880034080062b0283e0805c2270a8004208014e3096244800c080271700160c80100803e1d00066c801a08001c91b8b8880460809a1b000f54801e,
  0x804a8901204c821c040d9c016e080189d0edda0800404e5580086080013d03da44800a0803b71000f18806008003ad005ec8809c4815c0000c080033708007cd004759002a025b9c00305c382c00987388ec007e01e3e8023a080947b00105480169c53b8000605bb24000c082d43900056480482d45fc003008000959c54b480180293dc001e08000fb03ffa8809e080ab0d004ad4813e0802669006310800a08032c900e6648020592afc00349120fc001208000ef5d30308042080025100d68c815e0800e7d02a29080b80826a190002a081b8090d543000010821c05d568008808010fd0b5ff880ba08002a500c09c80185f1a44000602f268002408005d11b00308032092c2fb00001480360802ddf000b2080180805a17008d10809008008e90f13f080e80800757604740802404d32800300803e410003a8806859ffa800e40776000016020a0c003c089b8f300006c804e,
  0x800a7f4ffc38808a2f20d4002608501a70003988004080235900cf60808c0800287abd19880a6068934004808000ad0ce3f4800c096eaa300000c807208042dd00f570808430e23800a202148c002034e49400360a41880046342c84007a4018e801a40c2ab001360800e7d0dfa3480a801f9a400380816fd90009f4804c08af76f00003c830e08006b900d0d0800a080063d159e7c802a6c12d8005008009f50d19c880960801a4d0178fc8024d6269400365ede58004c0915f000260800abd241f54805284b8e002a008002410073e0806e0f1a5c0006100c28001e081b70d001dd4801008011c301a76c8014081c85300055480040281c4000208010f1002fa8804e731a5c00724bb1880028084abab0001c8800608014b10e456480600800f3100258c800e03e2f0007e080094d6079f48064080744100c4d4817c08183250018a480ea02b36000f6,
  0x80055176c6cc80180801ddb0017e48046080005308000df17f581002c27a228002e1655f4003c27129c0018083a74500015c802a08008532ffa30801209a89c000e165fb000600811abf0001f08078080008908000c73b49e103300801a6b0146808010080010d015720801e088359100003c808a158af0001807b3600006080189b000bac800e0308a8000a08005771de524802a0800f17024ed080261ab73c0046c2a4f800203259e800d62c89140024082f13100005481ee2a84e8029e0800e21008d9c800c0800c2500641480500802abb00053c801c080138700a52480320f4aa8008e0804061056784803608001990769b08026257f84001e084de8d000128801002080800a4080570b004fa0819c0800a9900c5b8803808003cb05d0e8808495eb70001e0801f7b05fa44800c083823d0001fc802e08003771ad600804860fe10001aa21244018a08026150297d8804408001b707d6e0816c,
  0x80058f002a388312081895b0004ac8118dc18140018080042d08008a50047ad0020020f6c008a460a8000180807d590010708088080004f3af140802a0800617019b54802008018c700145c80a8081dfe100044c800408015110036cc800608002690245b880148d53600028081ef83000870801206a40400200806f110006f48016080042500774082d220144c036403f81c004e0802db505a0788018381588001208003b9ba441c804808005650031a4801a84b3e00034080079f00d788806c080206900ee20806e088576500015480fa08163610028508104173608012a5b977c003801a56c007e0813301000118800c0829999000490801608003b30168cc803201e22000720703340018459704005a1b8e58004e0809f910009c480040800ed100822c804e01acb80002080cf7d000c04804c0800097045eac805c0820d6b000e14800c44727400ba0800f6b00264885860800dab00dcd48038,
  0x80118d019c84800c1aa23c00181ef61400040800c95115e24861404985c013c08018431763f480ba0800c5f01060880148067e0000a7731840036080038f02d120802cc6ad38003408018d71bc4208050080035b0a8980805a0852a29000154801820a3ec00960b9ad0002e0805ca700189c80ea0800469004a408056081a1770002e4801e08000654f5178800a081dc4b0000b4800e080bee5004e58803c08d8fcd000070802e02b7dc0044100005922042c801816a96c00640800d3f2b245c801a4d70200046080092b0338ac802a04ca4000440830c7700035880220800af100168c800c02a984000608005930125708026083ad390001fc80420811471001d0080ae08001f3011d04808815f12c003c067e54002c0805e1b015b14802a0bf770001c08007090096a88050557ee80048026f48008e9c16a4022e07071000f008071fb005cd0813a080262902351c8072,
  0x800119053db8808e031a7c00507473ac002a08018370b526880280862c4d0000a8805a3660fc012c0c6d1400080800ed10e9a44801608ed10001408008f507b17880120803be1009e5480760800a1348efb8800e0800295009884804608004430579308026080154900ef3c8012616fc00012080085f08af148034080219500102c8012080011508003970196b10018080428902cd6080261eb23400220814d530016b08080080c49d000dd0812a08231af0000b4802a082eea1000198879e080093500414c804210aef8001e0816c7b0005c480020800239231928801e5a7f6c00b2092e317000018810808072d900a9688002b0bafc003c08000b508001af08919500180800a49456b3c80520801f010062e8801e0801b6500ce7c800c0801de1012ccc8032080024108007e1007911003a0838f8d00021c80141df2f400460873873000168802c0805ba3015cb0800613b4c4000a0800aab01617080260820e4b00048480a2033a40001221af7c0018,
  0xd91f4001a867878007c0801c45047a3080c61bc4d4002a080166f0272108014080051b0243f8803c0aa27000480800eef00b4e080123d529c002e08092cb00252080920802ba9004f64801008013eb000ec48020073da4004208085e1006d28809009fad67000008807608011a702bb9c8068080018501d3d4801c021984010a080006108000c703031103c00923223000010800a080006108003f503c685002a28e76801340941e0019e080359b004a0c801c0803e2f002274802c8c43c400460803367000eb8817a080050b3741fc8042048090000c65d7680086081432300057480100dd5a40068090dcc00127fee48003c0306a0002e1e8c7c00420561c0004a0808b0d0055e480483ba934002203ec2800d8080004308005b30605b9003c246d50004827e9a0006c08919c3000078824e317c5c05b602e740002a08001f7008e2c8006080165519cda08014,
  0x80006708001d33d0f010046080c8e300579c800c080061f023fc480140804625001eac800a080138b0292e0804208017f5003a5c803003969c000e2ea2a00048080035b0117708006080d9f7002c748004080059900342c805a0deb2800080215f8003a04bb04048c0bfd3c0576080061106bdc080f016d160000c08009070068e8803208059f3010b7480060803871000b1880040801b590072908032080215f000754801c023754001a08003f1517400800c832598000408006471cd2e0804a0358b40006080c91f00464080540807f33000998800a09acdf700000c805a0800269254850801e030d4400140c02e27000004805a82ef98000608d41e90000448024678554001e2830e8000c0800f67005f9080840800f4f00c448805e0801c8d00cf0c806e044fb000245de258007610b69c01641658d400b40eb57c062202d2e800240800427009a80800808001f7240c50800a,
  0x614cc001e082528b00019080120c16cc0010c17f04005608001c900aa0080460812ea700425480180fd3d40024080055d0ea72c800e080064d2e0760801025314000660802a1d035874806c72ea8401e80815bff0001c4805e080b56f00bc1080380210a0002a08004a3317734804008000e505718c804a08000c7012178800c31af60002808000471db5f0c036080060700d5b48014080332f00101c800a080017f080026902f749005408002c55f3d008002091ffb10000148036a7c170009c0b6648011801c7280032107d2c000408000b3095ba48018091c2c005c0800e35032adc81f839e68c02680800f0d45ee4481160838e01000088802a04fd6c003c080157f27473c80280801bf70008ac80800bf59c002e08001371c6410809c082011d000078826c084d49b0000a0806c0805d670076d88022080051733168c8048080571f0002ac80540abe45d00000c800608000bf0360008056387bec002a,
  0x412f8007237032c00089604fc0066142b08001208001519d403c805a3180b0004c08023d50c715883868a69d400540411d400109fea0c00c80c54f4002202a6f0001e080222106e3f4800e0c9308000a090a44001a08001f3038750803608115930001b48016080006b0800101162589003679f3440042081d86d0014288284081cb250001a0804e02c8c4001c08018a7003e94819aa04858013629c8a40012020778000e080526d0062ec804e0800065045d3080540a70dbd0000088096065ad40060080094302fa44806c080007f0c2f44807208007c901ccc08028ccbc10003c0946d6b000018801e080013301686c8066080cbdd0008d080bc0cde6801740802ee7003dd0801008651fb0000f0801e0802bfd0025bc803c16f044003064973400ae47ee0001ce080038f00adc484fa0c0a90000a08005c9005a6c801e13b2a0007a,
  0x802173003a70802808295670003c0804e08012bf05543480744efb3c00d00800bcb06573c82780825c130006448256068280000817be700040081ae51000150803608001f36ab81c804a1664f000282bfaa000260801d39001b948004080015db567dc80180801f910fa0448002033ab801744e091003be080b7050005dc8036189ee8000609fb6400440224bc00100431040060072f24004a0be1c0005e064d6400146e365c002eb26800006808095810004f0807c08000536c8e38820408003cb12063081be07a7bc012a0806c3500a020805008011c500d240804c080351d02053880240800a9f01506080120539c4000237263800780803b21017d28800608000f10d69348046276e1000c80800d210795e08340080013d03ca2080020815ed1000364802e080c6a1003840805005f6e0000a083e9f30000b4800e080122b001970804c705fa80078,
  0x5b546400400329ac0054080064701af94806008182c5001d7c80060811a95000c30801e0818ed70002948036082548d0002e880360804bb300c2948018080564b01067480e61f2a00035a0800151064154817a883928018c0802b550034c080105ecfe0001e08400f70001a4802a51fed0009c35a46800b408001390972f080200800fb303b650802808021e501ed2080540802135010908800e080b5ff0032e4806a05c7a80128c5a6e800760800607309a5c80a408166bd0009f480480804d33004a6c80100800af309683480261c39880004080038b012e40801e080577700ecac82220dd94000ce080051704e86c803a0800a8b006030801a0c492400040f141c00f2274790009408d3ec700001881640806187006b6082082d25b000741283f8003a0800e710c8e2c80803c305c00040803067002e8c802608002830557e0802a021bb4002e081ba390008708008096d1970000208048,
  0x26f40c003c0800139089e8c836c94e144006e08003ad006688802208030e5059b2c832a03090002340802ac5000c1880080839c800b4080017f108a60801203c574007003f4440002054568000c080094d90fa00801808005b31f4fb080040301c80026080018514be14805e08004d50c9b408026080018d08002f500f28500b40806c9100047c803c085713700013c800c0802209000cd4801ed3b340001e0804dc901e6348004157224011488a3dc007427d79c002a080083305b0e8804e08002ef0d11dc804e02d9e0006a08715fd000084815cb46d44034e08001eb105438801408575c50001d0805208000c10160bc801408023b100850c8004081e3cd00018c804a08003d7004168800c01bcb0001608017cb007884804408008f5199024801e0806a870176608028080327b0671108134101ee801c8ab90e800540800f530d5d30802a0800d010b6ddc801e08002f9111b6080c6030fec0048,
  0x7fc14000e0800815140ad0802e064d9400300802c87062fc48060082bac9000c5480a20800061032eb0803e0cc734001c080fe9b0003fc803c08005d5027114800208088eb006520801e039dc400d8080831b00020c8034038964002608001af0cc1408046139d64004208000ad02d570805408d198002a080078b8381dc8002176e90003a08007c9023ab480cc080170f00219c8054080d54900054c8162080c39d000738848809c070b00000880700836e5f0000d880540301e0001e0807d6300039c801405f5cc003408000652a2ed482061a8aa800540a0c60000cd01e880046230b44000e0803d1b0009a080603b3020001c0800c2f0088f880b64f93b4004c08055f30019148078025224001e148bd800120803c3502bbb4800208034d300e29080040800ce500a5a88042271e240008080019108001f70215a5000402940c00020a79053000008804e15ba7c00c4,
  0x488a84002a080649300042080300848c05000480803008004271807e0802c0c6fb8005a080362300177482e808014210a7644802808001fd08004550089dd0068080341b00046c800c0808a77005efc8012080cb99000e48801c0807ef10066308054080026501951880122f451c000608066610004f8808c1206400024080a1e3008f38806c0803a67002ea0806a9885e4001ea9a4f00114080074b5a2e9881dc0800649004ab0821612751c00c4031524000248bfc8005208003d10082ec816e0809cf1000e8880f208002390b9e6480940c7a4c006c4274ac003e080565f025a08800a0701ac0002080010d077e008010180000bc60120803cc3ded80006080044900627c807ecbb92000c608003df47090480d40800aed0052e4802808001a5328854802c22b99400ea186bb00060080151702317082c45e16d80378080052700660880ae11030c00ea081d4530009b88016766b3c0018,
  0x8009f59155f080340803d2d059e388002bcd424016207f48001ae80a834011a0be410002c6f29c800720a4324002a0826bb70000a08012021e3c000601e3b00060080f18d000230805e0800e7d041b5c8024081c495000564803608212ab0006008074099ae80106080cc8b0003b481a627af40015008001bb0092e0807c01f7880024080026b010c2080020e449c01ba0800ffb0024a8801a08002ab0426bc80785d1eac0004082d3d3000084800e01aaa001422ab8a4006608027e3020a90803256e06c0006424b200334080002f08000950a91b900183169c800740810ba90000e0802a6b092c0058080003d08000fb28b65500245c7444007e051e28001e0d283400140807d1b004b64809608001cf08004fd00cf09035e01cbcc0218a639540018063c64005808058b500a8fc803e0801697043fc0801c0806a910048a880260601f40004,
  0x800335080043f0046fd008e080128f006a688054148da000246e0e380020974278001c0e33a0003607901400da080069d0d12c08052080c2cf00026481522043b8007e1c8e2401420f26e802769261fc003008002bd2752bc8020022f24009453039400560800e3b00126880a001a8f800440801115022a908024080d5b900014880c0043b980028080007f08001f71b4d89000c0c5d600104d38b08003c02ab60035a080024101967c81601a39f4001202f9b800020bcf3b900000480162beac8003608076c3008094800c08161270003fc800812646c00ba0288d0001801da20016012b2e0000828ab700022819d14006e0804e1700095081fc37345802640c2c10003e0801a3f08542c800a0e9fa000f008000e515690080127cf2b40062087a780070039e58003e080a2950036d48006,
  0x8008710067c480ee0800655029298836008018c1001308800608001cd01bb34803605a150006008003a902f49080266d2fdc00720801af3017140801c0800223080028d0344b9006608073f3000d8c8044080038b014d5c804602b0980026081d27b00198480540800f0d001ccc80280800239043bb4806c08003ad00a35c80200809f7d0001ac80463f33c0005a08028510038648008080102b001d24804ec06ce0001808043f104f45080480808909008e60808a0495ec0058245f0401d058fe34000a08066b5000288805602c7f400b208461ad0000a8807e08001fd00e7fc800ecb7e000676085d93b00008480ba0800449015a20800608007c900914480142e4194001e1e9cd0001c08038c9009d68802063a838009c105b80001208004a90dfb2c829a70301800300800dc700c2c8801c0800d4f01815080a4031d78001208097cd0014a48028023b4400149015440016080062f01ed80800e,
  0x8000ad0b5418802a9e29c4039008001df008bf4842004916c00a20cd640000a0a0e24002a1ebe6800660d9d1c001e0800c2f00b7308032080c8ef0055348004080303703a4f4807a02f710006c01ab8800041adc30001e08000a7080013719235500420802d4303c810806e1275ec002e0613f8003c02af60006008000c70187e08066169584018876309c0334081d945000f6c80360800065080025f10cbf1002c08033d300fd1880460819c1b00063c8042080017502f11880ce08018d9001b4c81a8a659fc004803c384005408086cf00c0848030080065b0300b4801e08052150014e8800847f3d8010e081c96d00161c81ce08010690014c0800a08020110f372c80563d46800024083d129000068801008162c7000528800222622c000c6e5a2c001c0872eb70000248006080844700022880680863380034080116f0d0f80805a0e3e4400541249bc03b0,
  0x80023900669881620bf65c002808ab640002ba39a0002408042230015b880cc0800a81037700801208b5bc001c080122b006d748012a61280000610b78c00360803f41001668808c043f90004cacdb380008088cffb000058807017ac4800444ea420000c08024d70041d880040800779364a40809c0812017001188801402c7a0001008000290954c0803e08002e7013714801c0464c4003066e73c001e08029650042f080ba080614b011a9c806c0eedac02a0080dc85003f5481ee0a776e7000008816e16bbe40148031f5c00a80800c5f00d7dc80e007a20c00280804679001fbc801808004cf028434807808013d9010974801456beec00280807af9010fd48050083d93f0000c4802e0800089022668802408016e5072420803e2bfb8c010208338ff0006e08012080598902209480040dd7e4000808001f308003a900b41500540be9ecf000004804c1084d40116,
  0x80786d005578809a86208c001a08002330b7e3080300f8450002a242d2c0036c7feb0005408008a510c29880280801b41001a58800c1788600018080e1ad0014708006b0d9fc007808026d50151448050174b5c005223aab0016808412310002a08044520238004008011ab06ded880a408029bf004250809021af30006ad77624003e08010032e37e0807609cd33900000c828a08005d10030a0821c0801b05079b688216398c0c00b20805dd701eca8800e0801511367d44804e029da0001c08000c7280488800e026a1c005e0800935005a9080365d0dbc00600800a6f00228c802a08005d545beb0802c0803c710050f8804e5c73740088080554f004a1c800c0d80cc00663d6ae8007a0800c07005f4480ea08007b53b6ba0802408002b303e048807608038dd003834810208201fd000ca88086080586d000ac4801208000c70cdbf880700b9058038a0807af500864c83e6,
  0x8015f71e527c80460d82d000240800e6b075dc8804e080080f3f8d6c803c080526d001134807207fa7001a008008cb018cb0803c080d9a500024883f4100003d299730817c0800107080015b07e38900a00813d0b0030488008605cd8002451b600000a0804a5d014bec801808051c1002e8c80ae0ed1e00008636410013650e59c015e186898000408008bf048ea080860836fcb0007248006022dc8000a0f483c00d202e830003c080003bacff388024177c300030244e3000240fdf38008a07a0c400bc080118d1e391c80642a4d4c00bc08038c9006f1c801e130120002808064db001cb0800683c00400f008002e70a1394808608008f95b7c98802a1217540012080b9a1002660828e79036c01b0a81ad4009a08000bf080038b025771002a611a0c0012080010f0127f8803e18365c00366bd830020eae6b04031806054c0026,
  0x346e78002a08003f50cabcc802c0201bc01fe08003a13a2c4082201c320000063f3bdc02dc080021d01712482644cc74c003e080008b08000df0476c90018097e380022080793f00324c80326e56a0002ad5001c000408002ef0402fc801813098c00b43f351c0002124f18001e01bd0c005408001f30093c4800408092d5002034800208ec280004067b9000923b890c002e0801fff02247080980801edd001e808078080298f0182f0800caf78d80030038ae801a25b5b1c009e031f4801440823c9500025080a808027c50251c0847408005cf4450e880d0127b4800240803cdf002190800808006f1bfc12080063a5874002815dee4004208075d1003300801e080035b080048b00fef5001808004a308005c90036550072083683300039080800243b000ee080011900ed3c80680800b8d0b39a48024080037700430c801e0389800034024e28000e,
  0x80059502adc88012080b17f003fe4804208000a3a528e080c808062a50003d08114b2c5c801180804fbb00a7588090a2697804ca1316cc00ac0cd0d4000c0800dd33a2dec800e0be7d8008208004fd0ec28c809208254150008f0801208945fd00001c801e0800305022d50802e0800565003894805409bcac003e0800265071270801e0804031047944805a0802429032b00804c08013d5001608801217b71c008c7439cc0018024d940016080246b025b90803c094c8970000188030080009508001f718bce94422080df670001cc82cec3d4e8014c080056501ec8080641c57c801020802197111c5480980812dc10018ec800408005e7003924807e187680002a0811545003b7c80320852edf0002d8805a08349cf0002cc800c0802821026ccc800a080003d0800257388c39001a08009e30130c4804e080724300293880ae08005db317494802a08027a70006088060037d480018c7cd4800b210f5e4002408091510003548072,
  0x6d4484006e0803e290296c8810c0803bb90004e0800cc21f48003208000ef08001751884350046081686d000d38801eb89794009208017e9006ce880402157d800621993f40028cbad140002080269b000ee080960a04e4001208001fd08005bf00a251001c0800a9f001d88800cab0a80000c55ba98000e029dbc000408000e39fdeb4805004204c00f608562b50000f8808408002934a8d5082e8081b79f0006a084fed78a54000c080085d101dbc803a0e66580042080c853002b8c8086084fee9000058801c080f6370000f0808617bef40082080016f0800175080581001859d450001831cb60002a0800ab5075d748018b0f2ec000c1af5a40008080a3c70002a4807c080127100417c803c08000b30188c48050cbf6540016084c98d000138806e0325f400827b1818009608008e191f77c801e1edfb00038080009708001b102af8100a80804945020e30802408100fd0027e88010,
  0x16be8000cc1897d80054086e9a50001c0804c080619300193880180800d790055988060044898021208149d500020c843e080074fca26288120080085135cbd8801e080f2ff0005d4808208080db0003d88018ca03f800600771180042080002f77337c8012080003d05a90080300800fe901fc208030080008302f340800e0807087001834808e08000c107e9d880c6080a039000b1c802604fd30001cdb745800baba47c4004a08009d9002770800c1137f80228080d6c70014088010424ea8006646ff14003608442450003f080ec36d8c800040800269216f30807e0806d250008ac80360801e4d01d3e88030075f78004204d0f4002411d0fc001eb4df80001e01ed2c003008031090072fc80e405922c0018a14d1400260800ab50027a08048080079d14f8d0800a100003d1fd10c8038080059f00652c803c6d2eb402320bcd3001b80801e13031f408016,
  0xdce48086c01dcc0001e087fd530000748018165524001c08007db20c7cc80140800a8b25e16c800401b93c001208006230076c880c60801aa7042054800208004d50128a8802808000fb0796c880b4080bab5007380801408021b5000a888006080121f022e04806a0800089081be88024080026b106170803008030950207f0801a080026502ebd480720822b47001138800408025b1067d70802a04f37400b017389c000a01dbc8000208009230951bc80160807c190003d880140800a9f005fb08082080013904d3ac8194055b64037e0ef2d804b0082a577000068803a0800035250c74800c08001df04a67c800201c7380058065f28000803aa98001609e69400320803f910005088010266838000c083664700069080120803f67019674802460b34c003008005e719899c8042080031305c0a0801a2158c40010080001308001cd154f1500180802b6d0005ac80925f2f5800044ae2900038,
  0x29073c003208003770871788004081345d0000c080240c3288007408016f7001310806c0801b55153478803c7ce7c000b408047cb0166888006081841500106c8024080017508002ab01b095001e08217c10003e8801e0676c4007c03b784002449a994004808003710e27f48066583f50008c080cd1f005b2880280800a3904e0d881fa01ba94004608000950542b88594026a60001864f2f0001408007f7010df880287a83380048134388002c5e0850007808123710023e0801008003291b54c0803c08f590900001880060800c8900902480120800c77001368811a074d24002c0474bc00242faecc0036080be79000358804e08006bb460edc80062081f00072080e377000efc8082080028d0064088096952d7c001a080017b08002f900e549002e11c8ec000e8c8e7000100376b0003008013810086708038b96c80002a072f4c00962bbb000034,
  0x800175080025f04a4fd001e0b60d0003e0815b890019f480100800c5b06bbec803c08041ef003bf480362337900020554810005a4c012c0010b16d2c006610a490001e05bc1400e6122d38000a1f6c5c006c08095f9008dcc8026080107b0013d084b40819edf000198805c08000c1a0b41081c603beec00a2080006d080035902a3010062130804005208647f900016880360888d1b000024801a08001af0800257022ee901546f45f000621ab3c4000a08371650000a880560a106c00043468240032080094f063260801008003fb019bc080080800aa912de108012080745d00094c803a0afbd8003c0800e75444960803e081d42b0002e4801e08029ab078a788004023220000e2ef4fc0010080163d07f02c8054080013763c99c8032080032b1291a880ca081267100353483920806971002aa0860a08024bb01872c800c061a340030080021d0800335010465001413117c001c0854640024,
  0x286c4005a0751000004080b0e90003a8809c023f400024080096b01fc68802c080ca250009a0803c080afa3000d8880723e890400780800065080006d1ed88d00065827e8000c0801763000b9080220806fbb000edc8030103a7c0060021924005a080263f00b14880320362240064080085d010ecc83ce080660700c9508154080003d080004f1eb3e900c0081a605000378812613a904014c0801e3d00274c804008001390115ec801e081631f0004f880380803805005a28800c03ec80000cb61218002808a463b0000d8801208000df18fd748020081fe3d0003bc80460775c8006c335df00020661ff00010080058f01f3b0801208038a704a9048014080c811000b6c801882126c001605008800420800269008c64809e196e68021c080049d003a3083840802b1300bae881b053798802880b59880022208a04003e470458000a01c524008c080017f0535648010,
  0x8010390096c08024080566b000af88014c402500064080026908005f30088990086268d6c0036033970019608565910000e480de0809bdd00124880124066bc040208001cd809a00801208000c769a7ac800209f1580060d62ec8006c08043cf000f40802217108400020809ac7002f48801008011c30064c8806608b4c79000024802a03d6c8000e0a5de40004080024b0a617c80a8080a7650001a48080080061127e60c804008083e70003248188080071f0bbb2c8040082f563000114812e080c29300020881180802c2f051a6880020800223031d3c8102080026b0307a080400800089028da0807ea48e5400440809f6100353c804808002f5024be4800c01c5a400482a62fc00100afb54014a020c1001d608abb4500006481ae081150700034880202374a80064080092300306080066bbd9402400fe5bc00d208004ff0471f0824e0800a3d08044c8072080045d639b30800c9b57080012,
  0x5bf5000180801b2f054960802008001d3011c60803008027b30a2b80802209ecf3b00000c80320b204a9000008803004b7a8008a08375fd00010c805e081cd99000228800cd14ff000628005b400640815e510001ec8008085d08500008c803a06df800042080138102300480da869c0802141372e000e40818b1d000ee8801e9edc6c006e13f1c00006ae6f04004805da0c00402036dc00300801e1703288c8032080f78100092080068b578400e808141a3002b5c82705ecc140204069ce4000c0e240400080806ac9001144803c08d11a300008c80180800355080046300955d000608016190de440803408032a70185b8805c9abca0004008246cd0002a08074080227f000aa8805405a950000632f89c004e08017bf064948803a080035f013b3c80080800841306dfc800a08006cdc44f10807a08002573fa19c803001cfc40246080927100073080362013ec0022,
  0x8045f5002adc80820808a230093788006080eb9d00159c8036047fa0004801e4b000360278dc0014256cc40090085eac000a080a5a900019880023fe31400aeac62e8005a0823e550006bc806008043270055dc800a080215b0032a0807808291130000f0803208429a90000dc8094790ca400240874b31000054832a0803b81000978809e762b9c008e3ccc90027008003b9507870801408043e700bc68802408069c1000220801c5c4d08005608002a502b474803402b3a401223bf6500094053a18015e1923f4002206a0c800200804243012b18800608088910019dc80167db4d0008c08014b1316498801c04452000a40802db5007b58801c0800d2d006a20807a0805fcf01896480960800469204c808024057e18004e019e3400ca030f4801680800a85009ee8806c08001a508001f70b262100140ab4e4b0000088202623a8403625191100010,
  0x172170007e077c4c000648bb380032081fee300067c827a48baf00008081fbd30007a0800a08019a303129c806c0805e1b00030c800208038710108d080469d3fd40026080144d00b01880280235c8000e02364400600806a6900a99c8130117cb400260809e27004340807e08006d9002ce4827a080125307ecf0823c44cd380126038024002a082fde90001b88040086ba6b000048801e29e41c00260449f001fe02bc9400100800029479664804808047cb0012fc802a059bb000a8080387d001fe080a208d9bd300005480267957700004100000b0800071d6cd29000e08f734500001c805e080075501449080260800b89020e7c80041c0104004e0812f5b00030080800800065069a00800a08045410094d4808c084285d0000dc806c05ee4c0108080ff5b000124832208010a500ece8801e030504004e10f3500080080024b0800923006591010c0d552801fa01c88c0054,
  0x800b3f00f04880f00800a9f001818805610291c000a0802ce301f8d8801408044db00398080400800955051c00809607debc015027b76c01f80800b7b4a3b4482e2080f94f005b8080080807133000370806c01c858004001dd18000c0807735000300804a87d04c000c0801ea1003ee4802a0800d21840400803c0ed8a8005a113b840016080008308006df033a090008019ec8001c0800b51001c20808a09b394900000c8020083dd2d0003d4800c01ef34005808605050000b4811c08031d5002bb48006816a00008a0800b1500185c806604b3200118080018502d87080140800fad002968800c09c99d3000010801613a49c00365f76a801260800683008ed481b8372704001255a258005408092d50002b084c809b300002e080262903042c80180351fc000628bca800180205c80038c36868000619f1540028080079f06a6bc80260801d6901dea08028,
  0x802c5904171880500803d3305558880a808050fb0049e8805402f98000540d1558028c080010f027240805c080065b37c6b8804225729c0034080234500d6748012081c98d0005e880e60803e870013b4806606f860025c0801d4b061e48800e02246c008201cf3800c816eae8034e08251c00040804ed70274a48048727d4c0014080399b027fec805a0814ad30002f88058233dd800180803bf5018828802a08005db1d0ea4807244de10000240a344001250d83800480802afb00f6b88004087d2e50000308036056e440002368da0003408020b906d458801a0c8580900000480a04f11fc0036384558003808003f1080085f0041d90028080552b000768803c0803f79021ea0800c94d298003601b00c000608010c90028508036080eaf50001ec803608232e70000a880200805dad0015b8805e0cf99c002c080c4b7001a14803c080e4f500699480a008123d3000e648132,
  0x85705b00005480565e3d90001e0800a6f0da6848042127d500256097c65700000c8222080049d01ce60812cb952d800de08000c505184c80261f99000048080009d08001f70381d10022040b24005a080033d08aa38808008003370c46d880125b1d14001210d05000368aa784003008000e5a2eaa480a8297734001e080098f029f3880600324f8005808002b3046818807408001390489808016080013d19fb5480f23075100048080062f2670e080180800f670ef3b080100801c2b02a2d0801a0804429014adc803a05a2880294080215f008640827006fa2000a808002a5285c30800c039948005aa5f42c00980803ba7038a648006061c8800900801dc506ce7880543d5c4000ba72c8cc0028080ab5b0004bc8032080947b0005a8803602b90400a2080a0c90013d88028390558001292748c005008029650053a4800408239ef0000fc804213a4a80018,
  0x8005a7002dd880080801ec7002888804e0800fa1051ff480840f855406a258b0b00066081b13d000214809c286394005e08003ad0c4d7080780806d73000ba0805c0800e27082478801c080d58b003db080060199bc003c080010f0a2a8c800277ff38002a0e079400522e2ab00012041c4c0048080061103f33c801a08000471173f8808e08033c108057480245ebe7c000ebba18800dc01fcb0008a02754c002a080127300856880020da95c0042081c8830000a0805808055670010508086081e7f700013483cc08002ef00cb6c82680800af311196c801208025f7001de8800e080b94700037c801c254bbc007a778610002408008dd31fca8802e12c57c00aa0369c8001caba6e000d80800a7b9392d0812609ad7c00a840ddb400020800427013fd08052080546b0007ec808019437400a6092be000382762b0000608002570062d48034,
  0x4e604008417af04014e08005d12c5980812e86e87c001cc7d70c01b808000c105b36c8112071ad8036c01c0800108c4425000960800bcb70a04c803208028d509e1a0800608000bf22292c8004080743900acd4801276db08003c10000299b3bb0804446152800180a2368001e0801c2b069de480c408009f50086dc802001dca400a20800e353062b081c0171c90000e5548c402220801aab1182d08054297ce804748e24400036081825300022c8016080044f6efd48804e8b082400240809e87003bdc805608016af003c28805e0802f11000a5c811c1c9354005a080dd23000110802804e3600006080067923a80480680809d01002a14802801b174000208008c30365b0800a08001b70597cc804e1d3ac0000608011ef011acc801208003d70092d0804808001a30800355019e0100ea049c4400020802351006ce88058080019904bbe8805c08001df8ef940807c,
  0x8001610d31c482ac08168bb00039c803e058040000a08068c500f72c800e7dcf9000040810111000e28803258066c012c0803d2d00653c812052321c01a208003e5055218806e1925840070080152b12a1c4801208004cd072258800e080137b063944802e0835f830003308006080b8f9000dec80620e91e0002402a1b8001e080050306e59c800c08035170521fc804008058d300032480c608013eb01a20880c636827401ac0eeaec00c0525044000c0800bf51c085c808e046560001a09ac9b3000014822e4fa5f0002808002cf085e0084c808033f10009908030082e6b10004b0803e50a7fc000c32660c005e062940006e04a20c00060cd0e8000a086dc1b000024803c0800b9b057ccc802408000d308002c50bf965004808129070000cc805c08004a3b0aa3480123f5078004c08008e1034b0080180804e05003f90809c9181680054347c100002c84ee400e4,
  0x35581800668f148c0006085e57f0001b0806608019b10040ec812208006f725922080f408001eb22c63881a0023578008a0f385c0250080289f000a8c80aa082c5cf0000508018080001f08000493227c1003a29775c007a08015490440388004080009d080025f0417f100501bbff0007089f2b000303a37d0001e044cac0042080034712e6d0804265bd6400e03abea401d45f2244028c0801807001fec80320854de50000588040080008b080022d032e69003c50ed10001808000ef8c5da0801a0800269037b1c802e0ef61000600800bf5611430802c3946b803001917280102080035b080037101106d000401e0840006122fa0004a8ce1cc00041d172c002a40f0b0002a0801b41163bb4806608000fb01b51080f00801fd304c4d0803224c5bc007e0800a7f0482b0803ada87c4003c08000432b905c80320800cf700e440805a081c79f00121c80282ce3440294,
  0x103c5c00261b2a40004208d95c006a0800067080009517182900600800139110aa8803c08002415d1290806e080321d01d7f480c6c74c08000c04dcb0000c0259480006080038f37394c804c080078b1225a48012080275f0178b080e608012310014d4810208000e909a88081ba5a7b6c01f49408ec0166212c58004a01d864006c11f7f4001608003e5029940801808007cd58fd108002036cf40012081ac5d00015881380800f290197a881c609b70b700000c806008008c34d691c802c20b0940012034c900016020a0c00120dd82000982af070001e0801a1101d9e480f4080c773000534802cd4a4ac00a07d8b3c00260800bb91668b880ac0800eed00fed08008072ec001daa2c07c00780809841000ecc801e0639a0004008000a308b9e0801a0803b5902a25480460800f671f3260802c082c97d000658807e2916ec009a0800a571333f88048,
  0x800ceb0013ec8068182884001e029dc8004c61251002a62fc52c04e608000e30958388168080036d0047e880a2080439300c48c800e4f6ec800040bfe800002024dac00180848e6f0000bc8036081b77b000b60800c08000b327b3d880c69266540030071854003c0808ab500033480a2023020003a07bb4c00180800779018504801e0800e6b0435c080244659d8001408028c1000d70801c0800679242ad8803e3b37c400ae0801709290140801e0800de71bcb24806c08002d704ea9480841affd4000645e81800fc080078b00296080061bb024005a080071f00202080be1012440126080042d47a7c881e808001df3bf128834612bcdc001415d8c400040800259018534803008067df001a04802c0823ab300130c830a080429702f4c08030080033707ba20800c11d228002068772800060da23c000c08d94c007003714c003c,
  0x803517001b6080240767880006883d1c000237a3c800121f3ed400040228b4003601bff0004208021fb137dcc80740733340028080085f4560b4805c08169e700073480b22171b800500ebb680046080002b080010d0bbddd002608008bf00bba080281dd930006608532c00a40801e4f0008bc801c02748c0014081f03d0009dc801c080015108001f305ab05008a14499000420c7b8400320816af9000ad88042080b50f000c94800c085c1ef00027480120800c5f006ab880b4067e80005208009070efbbc8320080045da1429c8226065af0007e080233500348c80e06e2cf401c808089c30001e480241d9fe4005e08000e30ff9008018c10350001408004fd6d0a18800a022794003808006a300962c80420831b610004a0805e0805c6f00b33480420802eeb023ca08018084e40100003080380805227001640802e08004631cdd2480364577b800380800f170a2c38800a,
  0x10e2880066080047f0d6b24802c281b3400a2058cf0001c0d4ce80002081bd7b00067c805a0915a000361fd584001008028ed01c0d4800e028a3800280899db1000018804a04d8940034080cfb50010a4802672386000240801445001028801c025fe0003e02b5940064192b6406bc7aefdc002a0802d71001270801606ba0c00ced52d38006a08008f553dc3c8014080004308002a1151cf5000a080154100db78802408033a303237080660b5e24000c087ef5f000024805a080872f004f98801e0801945005214807408125470000dc801801b17c006a441c90000c08059b100112880da1fe94c0066080102b422d088048026738003602f9b400180803d97000aac802807c26c003e01b5e0003c080a5e90069388108081c0490004b880280800137080016f1ab849017c08005a7065d70813608001cd021b1c853c08089450002fc803c080132d01cccc800a,
  0x1cb900038b03ba0003c08035d5045cb8802808001f301411880fe5dccf400220845a750002e8800c0800b2d06f54081160804d0f002d34817408002830a3804803c01a374005808172070020f4802457f89400541f10f4003e0800b290953f8807208005adc0e5b4802203ef70007808562ab000180802408009a30281288006086de40102291b280182080857b013a2c81fc08016f90177548308082a95f0001fc8034022524002a08324d1000060801a110444001608002390bf400802c6a4608004e0b22a40030087ac17000154804008092210006e48018237c54000e06dd60007648132c00a4080e2bb003b148072045e080106081fe3b00111c80c0083479b0000cc80320806217007a4880060764fc00160800151080023300f961000e0808d3700055c803c08041f301bb9c80068d0e0000ac162168002a0c8ff4013408001e70800377008f2d01a208051890038b884f8,
  0x119c5c000c0801ec102a1e480acd3b21c000e0800a670787d880280bf3580002080010108001cf036845000a0803df3012ed0813e1a1234005c0800f5b00373c808a71f99800be080116f182afc801407abf40028481dc4000e0802a8001c0800ad904f1a0808608001bb01ab0c8190080745d00282c808a03ebe0009227ebcc026408034550008d48028080016700fb7c805408007e100fa44800818352400060311600090045040012a760f5c00a80806c9101c6a481bc0800a9301100481c22ed220007e08063eb000ffc80cc0800ae701913480f29a16f80028651408000e4747c4002e2680200038041b900012080064129b7fc80228053f800380804b65002d588010080045501f218802621876400340801f8504620c8146082c61d0006b88034080007f08001a50892510110657d70007808032b30523c082700800445628960806633f2fc0022,
  0x80481d00234080a4084b4f30000b880220f72fc00de08989d7000048803c080017b0648008008080069d2b489080641bd6f800b002ea4800061446bc00120cffc800240801fe1051050800403a51800480277c8009e0aecdc01c808abb7500004c85a4080e92d0002ac802008002f9006994800608009eb00b5188072091784700004c8036055b2800243badc0008808385970002d08068080c8f9004b20802808030a300051080060805eb701548c802008068110215cc80060a8018d000008805202d92400263c608800062cd734001008002e701818c802a08004b1071a78800cb89e90006001e2d0006608009490113f4801208000250800115118501002a093679500000c802a711438007e08000c5091c44833c0877da1000024829608001190323488016080a9d9000414816e08019b100123080380805c7d02414080d00800a85015ba081fa02e46c00060802bbd000c2080644f47d8001a,
  0x62fa580028080403101def88024080003b338c40809008051df0095a0826c024278007214408c00fc6461bc0084096d04005808006d901037482a80a585c000a1837b0002a08008a53c59ac800808001510426948012b174c8002808000ad0184c8802a081399f002724800c0326dc00060802ec3008a0080ae161b4400200800139080016f0540dd013c08005174a4e1c81e03a6074000e02e670002e080456101dcf480686aca540004080281305910c80ba0800175ac05d8805407adc001400807b9b00034080e20b199c000808010251f2e9c811810f4ac00d434847c0022084f697000030800e080055708005cf0038b5003009fac4003a0800a13007b6081b00800af1036600804ecb5404003e1dfee8005a086eac001e08095890002f88130715a5800e00815fd9000bd880ba05f78c023e12b6e800660806629011f948020080041900bb24808e,
  0x800dab0f863c876e080b99900202080880801c4f06531080320803f7d003764801608017bf0024c08012023514004e080a373001200801e08002511ca9dc800e080010723f228801c0800af3003b10803c09bc58004e07f3ec0014080302300f3a480226c387000620800fd90012d48072903278007e08009856fa9648078080035f083b948004042924003c08024430b751c807e080044314a960802c080aa810014388040086b8b500010880660805e730177b4800e72a9a0005815e8b001140800be9003a68826408002770e0880819a0800bc300204482440800e590014dc8068080115904aaf48078d3bab400042965a4002c588ab400828f826001a40800ce506f9188032080b435007694800a6022e0003208491c003404599c0008080245f000a0c8042a7ee800042080026500e3cc8024287c240034080800300429c80060800f6b0018c08050080018500c52080cc08008210099288318,
  0x80332b061cec826c04fdbc013008838c003608000c508000c70655f9034a08000b30c682c800a5af960000c01b708006e080cd510092ec804e085adb5000050800c0800463004b98800a080067f0121bc801e080c9890002b880200e7938009408010c93ce340810a08002bd00f04c804608018b91f58a0802c0b66f8000c0801b31004f30805e080141b0090cc802a080142120b020808c0800827003ea880162c4a8c002a0458e8008c095ddb30000108486100c04005a080065b0a3bd080dcc411a801e60773ac004a4e051800ba4d7f6400345d933c000e1c8520003c0806c19002cf8804608052ab01203c80929940a8001c08000a70552c0805a08005b363e25c801435d254002e765918003c08001b102acf0809c080233303c8e8802a0838bf1000114803808414fd00010c801805dff4000c08007ed1084c48076080202d0aa3a0804e0800209312fcc80bc0ba23c0108,
  0xd27b8002e080101f00ff9c8012026268003e2860c4000603e17000160804a7d01c6448020ceb5ec003a084b185000030809c026748001408008f5026710832e09937dd00000c803c080035f00bfac804e04236000505de3000036080a18d00414480d8080022d0292348022080028311d72080a8080060d197d90806208009553b1d34800408272570005f4804e080128f00217880061c8c3c00320801df9000968804c080026b08004a30076e10120096720025a080326f002194826a0d9dd8006c08015b50440c0802a9da0a4001c2e2f0c004e08016eb1747c8800c080f56b002d00806c0bd9d8000e0802dc5012424800c08199190000a480220818f6b00021080360c20f4000808004b108004c100669500220806053000b10801808018d7074dc0803e09490e900001480ee31a0b800e08910880010080098f0169f8801a08028df023344806401a4e400360652e000500800ce503608080ca,
  0x80037102968480220215d0005008001150218b0802401c34800100230280048083be0d0002e8800c080501d023940803208003d103e554801808008f914bef480781bbc840006084ac3f0000d08054038a0801320fd694018a0800a97002550813808093950005a085940808f3f000648803e0207c4000c0800565005b1c8064080a3fd005754803c02c9dc00088485640012080587b0003508006080657100969480100800dc9167c7c80b6124b0800580422e8002a08005990030b4800c3bdbc4008004c7a400120bf518001c08005e7005760805024d7c0003c4a6248002808005d103eb08817c081403500218082f204310400020800b893dc118800408097250011708002059434011208eeea700001880120813c7b000234800208005ad08294080240802851001888803c08044a1000c80800408168df0005e8819a05fe0401d4080b17f00027480160808bd5000ab0820c,
  0x800a67001bd4806a0801e01004740804a080b1e5004ab4801c4f6e3c00300ba14400cc01b9fc0056d4a1700016080033b0a96d48002080078d066160803c0c31a800dc062f1002a609bbec047601d918001c08001a506ac80803e06a01c002201f440004a056584001c087484b0001a4803e04eaa800babaa204002408012b500790c8024443be4000c1282c4000619e4d0008e0fd584001808007c901dc1c81161182380028080d489003e28803c0800cfb009ed0818e08036af001edc80220bded0009c080085f02ce988002080e819002324803a0801f85025800806e08072d700152c80281800005bddeccc23a0801849114ea0827e7777e401864525580214d83e70000208b6ea3000034800a080015dc70fc880305c43d8000c08021b500132080320c0a935000004800c0883cc004c070ecc0020080300d061ffc800c,
  0x8050c900f12c805a0800d554cbbe88018082ed03000408800802991800642661900012080d195001eb4802a0d189800247dc430000e43fcb40012044c5000cac3b8bc001a0800a7f02c70880d208010930053b48070080148d00756c80680c9f763000004802e08009f50037c88030082e15f00079880660805563000474803002af2400f007a394000e24d4f0005241fc4c0056088040001e08c1f6700001480160801877016d8880920801ecb02d6c4802208002d705bfb0805c0aed78017a0800dff5bcb44808408c0bc05b0206c640012080006d3308e880b0082ed53000058800a0804253003bac806208000ad540500800c0812f17002a88801022936800320800dd30485bc80d208005cb0060408004086c0850000d8800ebb89a40028080058f31524c80243a19c4003009296cb00000c803c08d6c33000024809808030d701402c803a243af8003c043e30003e,
  0x3a5a800965b2c840062534418020a080c46f00031c803a0dd04000263180040042277c30002e08058a90012fc806205bcd000420b34bc009c034e04002208002f5066ff080149fae8800c60253fc001e080105101f66080100de3c0005ab3514c0236405820043201e74c00222a7758002a55209c0006080006108000b52a45190002a6d9b4001c1f0eb4000c080220f00552c805a08000e5101790802a08029d7000eac80426cb538000c08002b301f920801408007c30446a88024078b500222049cc400062b3ea000522403fc0006044c7000240800f4f009108802c02b6700046bdbe8c000208003fd7a698080640800607748038801808002ab00b6888018041ec800389d7d880180081dd803340802b4b021d80809c0802cff05212880121fe5ac003008006b900387c803c,
  0x1c73e800545b79400014356b4801d408001eb080048b00c4f10024081e71b00090880960819aef0005ec806020b9f4016c08019fd00d80c80067b8cb8005a080c3ad00015c803699c678008c080074b0033a0821667bc44022635dbe8002a0801b47011d5480060801eef00115880209ce8a801060720cc000e0d5920000408013f30e3808800c419040007e051edc00500b28f400040819ecb0000fc80e040372c010008007db0032ac802c4166b400900802a4f000df480160801f0f00103880a4020590010008097a50009f080380800a973bec00805ad2e2cc0016080009d1d2620801a080f931000314805e08006f71380f08030080006508001c929865101fe3f348c02fa081ec91000120804e08000e5868404802c26f45c003a398448008a6147840032080480b001900801608002330123b4807408107f9000e2c805eb5a490003808015670331408004,
  0x11b40c002e5a6e88007e291dec01f808000e947e0ec8162080dcb7005718806068155803d40800cfb1a63c080360c6664000c0972c4001008001391a3e5c82420807dd5004b388034080062f00d89080d40803a31003ce88016080031d9b7edc800e080546100434080040538c800960816097000c548008080064d028d0c80464ed7700008100002f0dcb20808408002390169b88072071d4c0042a5163000c60227fc0010778cbc0030217d7c00560803a510148588036470d8c005a0801a4d124448860ac8073c0006425f28004a1a501c005208129430003c0817c0802d9d003cc8807808003f5041b1880040806c9b002e50806276594c001608003b908ac6080140487b8002202ac84002009d1fc003a080005904ecc080185f4f30000208000d3080060d014ded00640804ec1005724802c080118308455480a0080224f01b7a4801e0806ef90002708084,
  0x80026b075508801218ba74000c1e5b7c004865d08c002a0800cb30050d880b20a9550100000c809c706fbc0488080279d0011548010094508500000c804e080002b203e20804412a8b8005a01adec00120a8c80001808f030b000010802425710800901ce4280010038448004a08003cb007964800c22cd2c007e0801ff3026f20800a1fce6c001e4dd690000808004191078c0805e080124705fb14838a1a54700050080204d000e3080f005b3f0005e08000650558248014cb9ec400280dfadc001406e90c0046080902500b35880200801c2b00159882b80833151000898812c080001d08000b508408100fa08001e7018f9c804a1ca678001ead50dc005e0800b6542420080e05b90c0002e0395ac0050080051129daf4801003648c003002c364001208001675c47208008bf2630002826ff40002004f6000066,
  0xe3414001c080233507b2ac80620801bbf00bc48803a0462840084080008308002590f470500180804a89003d74802c0d132c002a08039bf0055f0809a259b3c0042080001f3e2d588054080048b019ad0806020e770002a7274f40008080394d00051480528a86280002080052f00ee3c804608002a503eef8804e08000493210e480144a8294009626f6f8000a10f1c400740870f4000415d0d40026080c6a9001748805203b004016403e9b402ac5b05d40070080004708001190cba6d03d409fc4c0120080312d005efc810c10ece4006c0faa94003e19d5c0000a08b599900003c802a403548000640e30c000212f5980030080071f016888800c08010e7006310803a2ab1fc001a02bd08000a080038f01de2c80060804e4f0333d880547d8aa001800c2460016808017d50042f0800c0415c800bc080009d08001df01da81000c,
  0x9d6d400127dcca0000c22f3f8000e080040f097114803c171c44003a90e28002000800a4900818080a008009ad045cc080120802e030277ec802401974c0002080972b000730802a080d27f008c0c802a08009a300cbf8801208064ab00fa9c802e084364f0001f8805601ea9c00ea1f8b380060050af800400800eef067b48802a080015b00c6fc80ae080047f0050e8813a0800b1500c46c81180801e4913c9a48194080169f001a5c8256080064101eb40806c6b92f8001a08001a3016fb4806c022fac015c02f4a4003c08006b9003674807018fd5c0024102b7c0048d9d514001e0800acf005f2880500827e5100020880161ebf340002080341308dc68809a0800419031464806e268898012612209c001008453950001d4805a34c1e8002004df08000a08014a1039fe4804e422d78001a01ce7c004242ea50000aa5f8ac06bc,
  0x800ef905053480120801ecb01fec880b2080071f259cbc80ea4f8600007a0a072c00460809bbd0001808012080151700bc64802a080106902f5688018080048b0041e88132051ce4009c0bc7b4013414d2840036080061751f958808a28c60c00cc01c54403840805d1900405480e40800ec302bc1c801cade9a4001e080beb5000708803208001cd5f5064801608000b308001cf015ac9000609a56c007a08443e30000c8802208000df606b7c803004559400500bfdd400480807e67011b3c801028bedc006ea8275800280800a750116e88054080493d0007e0805401e4f8000208005e704252c80940a3344014c08a07c3000064815608343f90004a8811e0a476fd00000c80c001ac3400128a547800361f3c5c000c0b7ef4003039a074045608086a500028880b06844b80018080f04f00026880060c2e4590000048036080378d00ae50813e0801237056b6c8028,
  0x8040910019188004080010108004b1015691013808006f7156a8084f840c170001a080041b034b2c80060801ad500977080300800dd5001bb0801208004cd086f24802870abd4000e0827b7b0000e0801808052bb0022d08022080232701c1ac800296a97800460812ed70009cc80ce0812c1d0008c08022080986b0044c480420b96b80044080010d9ee8108006081b133000934801245dfc0003013952000a20800b2d01003480462789d0009e080016105cddc807c06d2b402c0ac3cb40088c6fce400d208004c1008058839c01bb100024080110505080880860bc254006698ebd0001e279b240004390924000e338bd000181941400058340170005c0915b80030090a88001c76bb40000233b7c4001e080002f08000f11470810004080210d00a248801e0809aeb00f624801808816650000248038031184004e059500009c0806f850012688036,
  0x8071c9001d348054080bd9d0015fc8164080570b0045a4841e08002330800607010e3100500803a2700a6f0803c4530c8002a12707c0018020624000a1b9f00004823ca30019e07770c010228e810029c0be3e800341494f00038080326f062960801008007cf33c90080060840c7500003c80180a4e74000e478a6800360805723000374805a080069dcfae9880c008058b5003988805e03b5d4000e08022ed002150805825878000204e9340022e0800ceb3536bc842c063b54000608010f3174680802208005c90bf33480180802c2309d1c4807e080040f023850800c046b18009808003cb008de8802a115b2c009037e76400700328d40002080520900a750805278483c006008000ef080016701665d0048081d4d1001404803c0f1794005c081034f0006c48022cb6868003604935c00503a584400760804db30011d080c603ee8c0146,
  0x63df80048084aa4f000108806c15bc10000c0893b8006605c0f4001485471400421adb00009a080a91b00018c80242e17240054199764000802583400240199cc0060080ba2b0004dc80728cd32000a02036a0000208016af00134c827a03481801d0082f2a50000e8811236768c01c80696e400c02f9e140002082872900061080100b55f0000e08044bf000e8c801c0c948c002a080564d0142388116086aa0300015480e41f7fcc01ba0c88200030080045d2a99c0801a03844400540806d7f0020ec801008002bd188c6480320816c37002360801e02ac7c00100805a01003cb480c2080001d08004a911f60100c40810d5300016881b2080065b00244c80060236180022080ff0d0030b480087a10f4005a08000c5353000806421ad88001eaa784c007aa98b7800902ccb88003408042e3008e808012,
  0xd3fb400480825feb0005ec801002376c000e08018d10996b8807c388a70003608013d50016748002080386f0056c0803008a079f00002080160806997001a348050080013d03fb0c800602a69800220815f6b0001bc80080805c33013ffc800609c23800cc0802fab03cfd080dc081e9a90001c880f2661a2c00cc039394007209593804c0080aa59000498803c0801565005d008006083145100033c803c02022c0026721f70004e023b040064080004f08000c506b79d006808ceb40166080085f26367080080800d2d2d8b60805e6a3c8c00060805315013c6880320800419a80e4480160800af3001c6880440800b1bb91f408016080007f080016f055aad002408001e73cb0ac81f408031c300f0bc804617d28801501b9c78015e020dc400d6081d42b00027083440abad8004296ae4c005a084b1c300005080661d869c0006089938001008082b1000c7880685605d800e8,
  0x8035d50198fc802a1efe28004e08001d30084e481da2bb1680012709d3400a2080028da6bd808008080051b0cbbf08042080bd19000b4480ea0e6978004201e37c002e0c30d8000808040eb001d78804e0d7dd40030021d9c00420860c41000038815007dfc805620caa640018031c8c002a080189b0ca2c0806c080da5f006408801407c540009608004c7063cc4800a080b141000180802a0803259001f14801e0803be3000810800e081085f002f14802208019b519959080021688bc007c8d67a4000e0803d6f000aa880944a5fb00014080092f0138f8806408000a708001371a2021000e02b114002801a1cc002408003cb023064804a03f80802e208486190000a483d608006f70f469882ea0801e0101140480c6045068005e08034f1008484801a1f19d8000409a3b000060800f0b00276c800608009c7073e78803608002ab0454bc801e08003a90048f0800e,
  0x1b07080042081276d00212480381391b4008808023b101f4dc810e08001672b5c78802008029a7002d388024080014b1707d0802201f3a40042076a8800ba1a2af401224faf50023e01b80401dc07b3440226080ec6f001cb081080f6f600042bdce1c002405ee84002a0d7f40002006b3800012080150502e76c80060819e31000950802a03ad5400ac3b463c003e2f844800e28632ec006e084968000c08009c7146c90802806b9a00006525dbc0056a66018005e0418ec002c08001e703aa3c82220800067080011b5ab2d10018716ea001501846400004186138005608044a50029fc803608056d5002320802808125470009908062080918500c544801c0800cc70035dc8560042cbc000408001cf014c7c801e0800d4f0e289080600804b130003308014080085393f808800408d1e0000c0850093000078801e,
  0x8063c10167f8801c0800025080002b3bf1010008084a60b000130801018357000120800185cecde4806224bdc8012653536402d0085c4c0028273e34002c080033704887480180207d4004c546054009c08010af02af3c803c08436f10001bc80304130f4010a0551c803300804faf005d288270080b6a5005198802871a678003603c954004e5848500002080658f00153480120802185003ae88022080a855000174801e02be48014a0859d11000084809c08013810249b480140800095799924801c0ed29400680864f6f00023c80f60313c0005208003b90e50ec80360800c77016a1080da080201100097c80ba0800101023dc8800a054bf4009608005650626b8805408004c711c82082a8080219702e2108258075a60008aa04efc0078080015b00c88c804e080008ba5d780801601980c002a08002d70b250080060800d8d0417248038349aec0028080e003000234804e,
  0x8004cf04581083ce08007e100205c84da0800c0b0201a080040801da70092e8800c080008908000c7031ec1001e080141b000ce4800e0a811d30000088072084a3890000f4801607e1f8001e0824b470003fc803c1f1814004e28b9d8000c0804dcf005cd080140800125049e08809608084a90085fc800a080416b00124880140370a000821ca19c00086129bc00340800edb00a014802c080280d000cc480100800b47007134803c5c24340018080b37700492c801209ada0002608612d100008c80d00354fc0002080035f0800469013011001c08020fb049b4880b401bab007400f233000280804e67009cc0801ecfdf2c00240800a85c182ac80480800557002e8c801a080051b34d128809a09f294002a42a29000140801a210124b880240578000028034530000808000bf629fe0806a080004703df44811417f4e4001e01b2880066081bd990012cc801202fd7800086a41c80018,
  0x800971004184803a080017b252d088026075a0c0082023fe8003802b0b8009408001d302c160803e0800b7b01b5a48040081b80300033c805a71cb50002a0810dd10022ec809e083c499000220804628b7440006025038004408054d1006ec080100800283080063d0058e1003c081fd5f0010f88020062d68001c795cf000320918cc700001c8036229ba0001008001df08001eb0078c1007a08072a300feec80160ff66000069536dc0032080189d23cdd080e80800097054f60820a02007c00260800161080035900de8100300804f09003ce082680800277114cf0805424f588031808005f31fe348810408001cf011d50801c0d97e8003c07b3c000503806e0005e089eb4b000024806e0800a3101be78806c081260d0005508016080049d003ec480305ee5ac00020800c25028ae0802402a6f800245935f0009c03d018000a0ebe9c00020805f57001340802a5579e4005e,
  0x22393c006402b164013e080016708002830293b9001e47b3ec00a86f58ec0030337b84005c02ed9c001e02d2f8000a080058163a524804e071508004202298c00aa0800fb515dc00801802eb50001e08208a300016c802a08003730e2f40808e080139f00273c80020d5ce000304714c0008808018e502055082540823bf700114882b80886c1b000028831e08090070080ec80ac0404ac00120804ac50101a080181614f0000208001f332f734800a0802d9d0a8a08808008000fb9bee28800c083ea05000080802208005931b73ec805a080eadf0005b8802037f708008e054534004e09abf00012068fac002a08002e7005898800e8334f4003a08004e108007d3004de900441800007080006d73cd01406c28ad68000a080018508001cf06bff5002a445d400030080038b004aa0807208009f502d2dc803003260400200800c0701b39480ac04e66c025e081cf370014288566,
  0xc04308025e0bcc6400c801c73c007c0826e3d00020480781492ec00121bd830001438cf1800280f937800260805c0b00652c806c0803925019bdc802a08009ad160580801223df04002208000ad3af5d8802684c434006c0800989009adc80b808019491c740c80140849715000044820e0833e15000540823c08149b70000c8802808009f7039af880840800527410a9080200a1569f00001081c6129804008c4c6a1401b00800f2500cb0c80d60a4b80002c08040a3002308805e082ca1d0006fc802a0801ca306b9288008080048101a558802e1e8acc00329e0cf80084080020b03e6c080163808bc00b608059b1019ee8800a06891c00b41ace8c0012148e180042080dff100015c8036038d18003e080025900a64c80360809941001ab0807004137000200971b9f00001080c6080a10f00051480949f7ee400f2064ac8028c06e8e0025a,
  0x1c5f740012084d5e70001b88012b5fba400040803ed7000dec8002109a38002e5a60cc0018082a03d00045c805405fcc4000208006790831d0802a080d73f00016c801e08024d90137c0804e21bd94009407980c00c0087a8c009808002cf054b6c801c0801bf7004b3c815608002f50ee8d8846808422b30000788014080758901739080220800d2b042e1c80180f3ec4003e08004fd61f30080a2083196d00010c80ac58b5ac01c8080486d0048e480088e1d9400063683180006080163913d954804e0800115080012501e67100184535e0000c0246b8009c0800649053cf0809602905400a208041cb03f860803418c7f8001e14deac000e0c8a2000344f8648009801ebc8009c082215900029080fc08080770003e880160c7a1c012e08000a30306d0802e143c6400b408002bd08459480e407a334003208000ef718c60810608045770004748126,
  0x30df54002a0c6f80001205b25c0048082aedd0007cc806a08005a7347c88800e22e70c014802d1a400180800b89009e7c809c08023f300074480d413ba4c000c09cde40010d5f8f40032080002ba5d520801cc3ad58000208010c1007f6c80840802cad0a73e48058080079d01656c834a086a58031822593800182e3ac800fa029db4001408003973a78c480240802c9304c024801e058b58000420e6b0002aa012d4006c08000e50aee4c80421682a0005a0970d4001e080033d03c570800608002f505490c8072080026b419580804408099e5003e388030157e0800280801e4f004308809606426c004e18b580002408005d11c909880140801c271d0b10800a02793c004e080e755000660803e0f4fcc0060080094f00f2448022082f4d7000360825e04de2c022a21cfd000a885e980021401aa78027e,
  0x9e97c004e059ac00008612650002a2b6454000c123c640078080011b0419bc804c08000d315e064800e08030a90027e0809408005b3060a98802a6ced24007e08092cb00142880800803a2b02985883ae080336b03012480c00800aed1b195480880800161017c1c815e08003cb013c0081fe8ec19c003608163250017d88012023e24000a028320008a08000e301497c801e078ab0000e0800ceb00509c802e08005150142988002084acb700006480167120f800a8080b08700034880480802b4b001cc880240ccfc0000602472c0080080aaef008dec80760802443028938802a0803a0307320c801e0800dc902c5c8801e080014b527b2c80120800b15011f588002080326f007e748030080def5000104801c1801ec00840830e8300021c800c080135700296483aa0c0e1800180800097113af88010080021d44059880963bd4a40012080043f042fa880540f810000600800029080025722944100b6,
  0x211fe0012e08410401b47472dc000e474f80005e2290ec037a043510004040e6f000260801105005dac8048081f9070000a480460810817000198800c0802d4d0ae69080180802a8301dee0804a080d1690004dc80160a2ba0006008028310005a08020034a6000fa0353dc00800812bd10030348184c667d4029608030ef0104c8801c08001e7080036d0154810006081819900165c80084ef0ec00b20801b91001e008026702814005a080673100d1008010165a20002604f30c006a0880c3b0000c0800e080444b0019c4801e028da8004608fd6c00c66cec1002f61a2b5c00340802a6503690c80aa0446d8001203eaf400720800a97003860806a0806737000e1c801a12ffb800401b45480036139a4c00080800581006cac80f00801223015b44847e080001f080004fb8ca41002c080399b01bba8801c08005650799b0800c02f868001e,
  0x4919c003608e06e3000020802408005d100db88805a9efaac0012196a80001e0459dc008e081a101001338801e0800bcf00bbbc80183d8f54010808009a902b404807e080118d002b5081fa0f92a40138080642b0054a4801c3de92400780800139b1248481e20815ee9000220817e0811555003e7c80720800be930be80803e08003b3024f7c8018080051b213a348018024e9c001e0a71129000008802208017c9000cfc80b408017232acaa480f002a99c0024ce9c4c002c0800529022aa480100cfe94002008001330c504480b40631dc002808ebf2700003c83d2080013d00c78080ce3c24bc00120369400106080f3d7000e0480081dd9dc000c080215b0018ac80b22a36d8008a08000613800f481bc0801145057a2c80868411900052080024b10a5a48002a58e2800060ca28430000048036082f40d00017080b4027568003a0f01a4008c08080ab0024f4808e,
  0x69a50000c0802185020e98801465ba50004c033078007a0387ac001c080121d0020ac80cc3a8e0400da0804b1f010f4080b2080160900633c82c00800dd5001ebc81320803749013a6880a6080012500ff8480ba0804919001068802c0814c450030e0801c08064390002e880980806661000ce881800399c80040083b88b0000a8803c22d7000080080006b2d2800800a98dce4008a080ad5f000c78802a1893cc002c3214f4004208187490002f880360801871000b1480107f43c4003e0800dbd469fa0835e0814e7300110480b066243400300a5f340022296be0002608000a708008ef01769d0034198b04001e052b900012080052f015c0c80120eb128003657bf04000c2a14c40032825c40009a080017502249484b008066410034a4800c08002c50078b480480c24240032081c1db000620801002e200000c0d64e800620c2c6c000c,
  0x132324000808008ad137eac8034090dbc00f208070750004d0801201a66c03340801945000e4c80080803509000784802408005a702a9bc8082080030100b8988006081001b0010a4813808068870006e4808a080160721f5e88084083171700075080062658fc000208004271c3400804008001f35f538080540802b690756188086bd20ec002e08001c9007dd080b408023dd0038e880c02124d80072087789f000054800e070b28001e0615ac002a01d1c8009608001df149ca4803a080009d0201d880fe08014330022348096a365500030071390001808317a5000620809a06887400063cf7e000d20803373000a44833e080064901ad4081680803b810067d081780800139271c80800c0801421038148807e075a5c006e01a0f000d2080371b00b3b480ae080139100dc3080121b6d7c001c06744c002a01e96000302df48000960800805083bd48032080b6b10002f08070,
  0x800095263a9080300238b000540810673001ff8801a064f6c005e2338c8000c0355e0001e080063d075744801e08323c30000a8806008cd52b000078817c08e0d00076080d55f0031bc801822281c001a01fe200028081d747000ed0800228c864010c08327e500054c81080d56cc00d44c50ec00dc698b8c025403648400189d3a2c001c0800c07020d8480b408001cf007efc80740800551003374801e080018d039578807c080157f000f30807808011270be08082ee04aa3c000c080035f0132fc8014080759d010f9c805e0801c2d000a38805c08009771337b0800c0800329004f28800c90c140002e03cce4000c0be6ec001a0885c800cc080001f08000250dfd81004e03af84001c0621540056080008b080010718f701011e082f059000294821e08016e5001a3881ce08004b1004954800a0805c0b001b78808008032e900272880520a5174001e1eb5380006,
  0x3cefb80150080052fcf0ca8802608194bd0003448012040bc80054083bbf1000070801020cd30004e01bc3c00140800b8d07d6e48066080044f007c60800c8173e80084b17b8000060802f81005a1480a21efb3000580800ef9009d80833e080470f00051480d0080017500c12c830e08000e50149388034a5d1a0001e08005290247448038030cac004833688c0012b436800048080c70d007f3080300800a57004eb080520802c9307e9b4804a0802eb70052e88096a545bc005808648c10000548006080303b00b610819201bbac001e080006708004fd0357f100140803929000758801203b2340036045e68001608002a5080055100705d009608017d500420080aa080755f0034fc840e080e65700049081505aa5d0000c08002ab0887488046304fbc00800801ff3170abc802e640ef00030082d95300063080080803383022880816208011c500541c80600800107080017f0cd06500123848780034,
  0x801327055554804408009070354bc802a080107b00276880240c0320006aa1262c00800800445056dac803408033fd03738c8092034d0001c00800b6f00558082220802ac500573c85ae6fe260001008029e90222c080061438a40014080028d00b4148012080010f06e0d88004085fd53000060801e021a44003808002a108002ef0068a50022a69530001408005c90430e88034080334702b9208014082b39300029880900800239006b1880480c9ce8008a08025cf02cdec804808017b900f974801808d6c4900001c80540800923003d94800408009a900480c800605db280002080022d083f2c8082040830000e0810903002554803608011a5002b18800c080164f016b70803a02fc3400380388340046085e90d0002a0802c02615800044adc0000200c7ac002020c705c01be08000add1b94080460ef52c016e0806719000258823a08003d707c34480c20800cfb0594e080580abf300114,
  0xecf24002a1155e8004608a5c250000248468082a7df0000548258080035b6c9894805a7712b8002a092a8c500000c80680801d71039eb480428a64a0003008371990000408076081f24003e55ece8011a0c00a4003609faf0300000880340da25000260694f400100209940032024380016e100003b0a08ac800a026430003c0801ff3013128807a3491cc001cc16e0c008608008210dcca08028080029502cc10801a0faa3c0058080121f002484800c08000df080013901f3ed011aabc1e005d2081994b00014c8048107e4c000408091030085ec801e08008153b42b8804204f2e400720801c2700378081860800d5500285c800c080093500f6548030080686b00087c801a08000d3013a18800a0804bcb000aec801e0800d3d016068801a0804e8500161c807803050c00040800b154ea65c800801f68400340800107080040f01491d000e080014b0800373036209000c080546b000e60808e,
  0x3737c00240328dc006408097d900471c802c0809a5700151c80341495ec008024982c002a135290001e08022a300652c802208009a95033d0805a08032cf00aecc801e08001c900b280803c024168002648172c000608008bf0033b0802a0801de10037dc80165006d0002008064db017870804208004d501723c80a8d3adbc0004a9f9bc054e080031300a34884a408031b10178108028082d4550002a080720814f4d00018c801a08007cd00dc48802e400404001803fa2c000c080413f001194804802597400140fee4c0042080213504eb78804008001c11ded288008022fd8004808065ff006aa8800c0800cc7059930800a08000bf0206c4805008039fb02947c80040805053004f14800608003730042a8803097ae98002a4fedec0036080205f0081a880240364800006080059901ae14801808096a700f2f480420807b010003c080c002ff40001a04990c0018,
  0xb803a500000480040800cbb002d84801e080010f0b05c8807809891fd000018803e541b7c00701faf4c001a6a35b8006a0b0604001a08000d301d740800c0f44d8002a08000fb5fc3a4809051f8fc000a08000c705bb6080c008708890001e08014081458d0023c8802a1fe194004e12f3b800340800b5d004b6082d808012df13de9080520800971047b5c81be080d77b001cd083580813a2d0004e080080800b0300c79080100800119151b9080385ec2800060080035f0337c080a0080004708000a31d448100680263b000ee08d411f000024800608111bf0001988048b608c8002c098fe00036080cb350009d4801808003b9080050900bce500280800d0f008544804e127a280026080289f007f848010080632f000aec80ce04a830002a0800265158be4809608068d701d630812a08026f5046dac80a80801ebb057d5c8750cdfcbc002a039fd80014089f90003c123308001c211ce00026,
  0x6d3454000408199c000e08000c7080013d029e11002a0800445499274800404c8b400728bc8f0000c0805149002b98800e12b854002e08004cd00d20080e603d0f400123c8f300064080eb3900037880de5d9864029c15d994002808000970c221480380b34c401c809562d70000148270080df69000c4c814a0fcaf00030080c8e3007630802e08074dd0018e480320f4490007c03f858000808003770bd178805803ab18001e080199901a85c8096049050002a01bc24001408002d701e1f4804ed7db080046081dd9b00087c80483c9b6400187422cc009c1b446400440341b40096080458f04930080a674e91400240801d870031ec803602c700009008b4a0004aa0f63400be4c4f70004e7e6684039211e21002680ff3c000080803ae102d8f080282a006000c071c820022a,
  0x87418900005c8010080522703645c80206c296c00460801b6b00cbb8804e02376c003c021f0c0036081348d000e288032046d9c014e01bb580176080f20f0004b481ce0803841002a7081720def5400440241c4000a120ab0004203dbcc0050080483d000c748052080015d08003b300bec900846136200048080004703a1d080780800b9380efe08026086f76f00010c808a0816abf00230080301066a0002a08c78b30000148040086b6c90000fc806e08000f1080019901c8710024302bb800fa0803145024dec805a0802ed300b40080961f2f8401b010aae4027e0802ccb07e518811a089a84100001c803a80f070003c08000c130c07880260801af302a0d4804208007f700a6d880060675d40022080007f04ad48802408008a5003570802608009070a385c800a080109327c870809008148fd00015080500800c893bec308228080353301178080f60807dd500f42480e81cd8bc014a84c0f0009e,
  0x80b9dd00038080a80800c310036b0818020d25001800258d0001008003350cda70800e1ea594001008061b5002064800e080042508005d1008009000a055c2c00b40800f470a329c800202d48800640807f4b002df0805a093c90900003c802a4467d800120310ec002602c378007c080109d340e0081e2083d97b00004c8328080fca7004b6c80060959a00098080c857000cd0802207329c004208001cf1cfdb8800c5c99d0003008101890024908002080038f04bea4803a080017f01a8388050bbcd08002a0800a970494a48016567eb8004208130eb000bf480cc081dd3d00059480140e2c6c01f2412cf000a808013f90015e0812c080038b00426881300800d0f328c0880441a0020004207328c006402480401e27f3af00072190b5c00400b12ac00c80800de702760480180802ce900adcc801004e4d400743007fc00b21a5c80012e,
  0x1cb18002408006a10e84d080080800b8d2da040801c080019194b2b88014138da0005a019924005808004a90673d4815e4f324000420f6614001c09bdc9100000c801a08000a312d5b0802a08001b103f8a4800a082c05d0000788048080cdf70010f8805c100002f297aa080400800779008b20800c0800c5b00502880aa0b96cc0148080037301035c81ee060c28030a0800593021c3c81d6091e3090000288066d071bc0042696098005a57aa14005e080058f0260588012080009d06ad4c80301922f400200800d133323a480222a66c0000e0c46945000004809a4f8750003e080405d005b64812009035c0016080018500964880740800a7f3a5b60800a080181d03951c80660b6640002604caa400300ff91401f808019fd000d54807027bdcc005404182c000e0833c71000200801c08002bd13db98805076784800162e7a3c030208027b909d5c8803c,
  0x1d84b8002a8f9394001216f8f0008a0801169006ad480200801cf301d77c801c089c7e1000024800c1be61c000e080275f009e90800a080016109b78480800804273004a8c809c4ef52c0048088e9370000dc803601c46800a804cfe80210087a44700011883060800925001ffc834e08029c3001e508046bd71940026021298002e0800e5d0190ec80300801b4f1026fc807a0ca74801801814a8000c0801c13001310801e08006a132cfbc800a2466c0001208008f50031bc80181d8704000665aba0002a0805675012ffc80120820a4f000be880780fb26800180801d4b0033d8804408049b501d9c0811a01f49c013607d6a0012e085197700010c840008324e300018c80d4019ce400283ec31c00080806e89003224800a0750d8002008a406b000028807c077a90000e08085a50004fc8088080028308005cf0112a50074080156b0148fc814499d444005e,
  0x3aafc400020809e8f00e998801c080174100120080600f81c0001a080092b06a78480180789a400584770b40302263a38009c67847000240815bab000f588082058d1c0006080095504df58803e042044004808002e798c864802e080028301a31080681bfce001a408001752070c880900864580088235248001808010f1001008803202a08c000608013bb0051c8800a08092d50006fc803602cbf8002a080011b01539c803c523d340036080229d011c70816e03788400b408007795c2ca4800c17a63c00e6019918003009cf6800e808116f30020b8835008001a308001cf052c89003c055fa0000c080c9e3000ef8802e14873400180261cc001e080013708001c902c7c100140801bc51dd838803486ef5000500800dbd0e845082c4081b9d7000718811426cf60023402b588001002dc780014081a26f000f108010080166f000db08024,
  0x800d4f0116cc803608004cda03940814a081a7fd00011c838abe371800de0800b8d001e1480180800c77002f3c80065f9920000c08011ab059518800a080fd97003b94803e08002a501e748800a08005e70a665c801e08007e13302b8800643380c0044aeb444008402a92c003a1564f8009c0807b3700126080120c3ccc000c084780f0002ac80540f68340018487e2400bad278d8000c08000c1080011930e9410284080637f017a38808a08649730000a4801c0836be900021c802a08003051a7978803c08039ef0062a0808a080021d0ba84c800c080025f03ff5480120803d9d000870801e08002bd0189fc8054096e94037a0a2ab8001008000e91dd378801406ec30000a0800737005d0c8050a8bc2c00043297fc001a0800013080033748a1c10064080023908005ab01204900320800bfb065c84816008004a97b7224801e0803ebd035c5880500809ce30005d880c005d3f8000a080050303ea9c80321f19800022,
  0x9610401ba080477d0101e8800608002bd006894800c0800b5d00173480260c3cb8000408016db003d20808c4e8438000c0740b0001c080101f002988805608038c50629fc801e49121000226b00f400020800ce50a379880b808002330068e8802c1f21000132080130706b854818634949000a00801bf702865080140800aa9107038805495e58000700803635000a20825444f2280004080026964e5d08008080025f04fb20805208057a10004d480f60807f150040b0800e0be253100000480100805035005f648030aa829c000c0800d0189d384805c5a67f40010080047fd9d73c80b41d4d1400240800a75078aec810201e3f000060809929009bc4802c080015105bb2c803a08045f5042978814a080049303017481ec0806a7b001ecc8114080074500372c801a2079b00012081014b00147480060802287001c40802a08009e300420480124d09f8005a2f77dc004601b6d8006e,
  0xc95040096053e08005a02f184031a080033d01fd90808a1696fc001c0800c77060b1c8002082ed1d00016080120f9e84009a08004270058c8825829fe98017c038960007810e590008808017bf0e42a0801408000b3080064d02f0f9000a0805bf30013ec800e0800409120ba880ba05f17c000a0802849000780802a081d8b500048c800808071cb00337c801208008db007958809c069340004608040df00dbfc808ca53b140054aaafc4004608022390029e88066080011b2eea8c804e43f980000e0c1fd2300000482400cb99c01f614b068012208020b90c2074802834e2ac0048080064100354c804e08020ed0116e8800c08001150760e08008290b300028080004308000ad40efc1004803cb10002608033c1000e9c803a08027b308e590802423c0280014080376104f00080ae08074b1000574803c08037d501498c80346e76fc01f403de1400a008001f303582c82a8,
  0x80107b0293a0802008038dd00a8e0809c08013690343288004077be000da04433c000a08072250017888092084f6e50002d480ac04b38404da08002c5d8214883301133b80006080076d080f64800667683000087bb62000848a6f3800180802ea3087c68801cbe8db000b40801981021e8880200800e590108b8801e15adbc00cc080015b0bae74802a08000290604a0802808009a30069f08014884258006601a104005a080065b14079880a2960ac4001c08021a10008c48024105b3400500746ec005401d98c023a06f5a8005a0b8d8bf000004819c08020c3000c54821208002f51a9e58803c023f2000760bed04003c08012c101d6f4805c13498c0136080252701fa5880544ff4d0000c1eb568005a080074b00bd9c802066e9d4004c3269f4002c19a84c0010092df43000024801a08056f3000ee08018097fd9b0000108016,
  0x8000bf36b348803408b8dd1000030801202b94400a4086d6b10001fc819e08749750000888006080a0db008bdc815a80b3f800b6a32f94007e0800e210ee400828c08154010016f8801e08063c5008f348012080069d0e731880a42284c0001008068390059a0807a5db90c001e0897b0000408015171a284880600891535000078800c08009070106b0806e08003ad05b4448010085a7bb00006c800208002f5007f3080780800761005e6080121b5644002e081854d000720802605e0dc00c4559eb4001e080007f13c29083ba080042d007ac4815e20cc2002e0080099b002ca0802c031eb80034bf6fa0001e2522c4002c08003fb03c944806a036c48008c3bada000401033e0000658068c002c080571300031480040d620c0012089fd0006208091c9011444800a0800223020658804204c9ec0014111adc002445040c001e080004f8fc3988034,
  0x8004bd17b58081680f125000ac02a198001e0812dbb003b4c809e0800905003fa0802209bd61900000c803c0712bc000c0801343036b04809208002bd0a6a18806608117a90046c4806448983400500800d0303fb3c802408047230082c48004080703900050480200802d89000754800a0801fb50007b0810216316401a00b24cc0064b5614c01920802b6d0270608086080157d257f3c821a06b46002062d9f4c000a0a9380002608b6bc100004c802e08006bb0800737002a490042080006b0a9ac4800208016a90627d080300801223044930805808020470fa5c08084735f78000ecd2dac01180e34840008080002f08000b3160e4501ea022d2802b808016190204d8801e0687b400de0800757001fe0800228c31c005810000e313428c8036080015102bf808026060ac4004e0802fdd01ef28804e1b5be400ba084a653000388803a082d2bd00014480440800b15152ad4817e08002410800853008af101ac,
  0x8047390006248006080c9b5001608800e41c05c005e0800e9b0ed900800e080248500587c803a0810ba90000f080260c032c001604ea98000e23f174000aa2fd98000e084f51900010c801e0f9af0000a202f8c0048081204004e0941f7f00003080560d186402700cd37c00cc542ac40448080cea70010d4821e138440002a04ac3c001c080bb3d0029048012080013300ca508048a36b00002a12b88c0078080028300aee48048c635ac002621be60009c0805921000ce8802e0800f9501ff4480920801bd10385b880040802c590007e0801208014bd00d11c8026080024101649080280800833001fe08008080b903001bb0800603b3fc00460803c97001908803c50db40001a08048f70078dc803608028d9002d20809c024fb8001e076e1c00522ccd48007a0a75dc009c08006f70085ac82d008008830097f480becde9c00260,
  0x8026b30e8b64806a02a210000807cea000be01c52401080819e31001bcc8060086ae400ce98b378005a0801a2103fc0483300938b4005208000a30a1700805008005fb008ba081b60802851000c94803455434c00060800035271380801ad7383c0004053a24002a08003ad08005cb00681100020800517048674818c019b4401740805449002404804e09b47001c61f1e140014080015101bb74800a08000bf0195d8804e07ea2c0018b0f39400060e99d00018027480000608000b5604e9c807208007c902f37080320801915020504800401de44000610db9800187792980086a9942400700800bf527a0a48470684674017ea00620002429d55800740b73500010078c3000a2199ee400142779c4006623dd5800064b88cc0058080009d08001394d2b25002a01fd880044023c00020e,
  0x1b042000c60801327005ba48158035fb404c834a464002a081473d001cc08022da7bc40008080ef4d00140c803c01baac029a084bb1b0000408010080352d078f60801a08438c0046080a699001c20803c08000111f28b880140800043080050905a8c100165a438c00d8100003bb892e4800608000a34ee0e88060083a81100007880322bdeb4001c2a56040036080ae670005d080560800943275a5c8016080026b00e448805408092410008d08060080004f0bc250801e120d2c000c07a51400c888393c000a0800a630d0e78803e080374f005e94806048d03c07480800a9720535c81160b7260000c080020901b4e8801c0561f0003813f12000068e813400060813b79000ed8800a63e55c004e0801a2319f33880ce5fd5540004083904f0002f48006066c1800503e3918002e078d5c0044d466e400340803e57007b0c809608000d3030ed08086,
]

theorem S0 : RSFrame.seg 52065267000000 52065267997492 0x410400000110500114000114100000414410014410104104010410110004414004504004504004010514510510404504110110004500100410514500114500110100114514114110554544545514145540510515104115104445045010504544515514115051504155415010501144104110515114444511054514504114544541110514454044015105554514501154104455544044514415015054510400504501504545554014514140505105500454540545504115055504114014514540514504154004055114511115114155554514405501111550005414105505504100544145455555555545555555545555514555545554555555555554155555544555555545555555545554545115545155545555515555555555555545145454555545155545545145554555555554545555555555155155555555505555155144545555515555555555555555145155555555555555555555555555155555555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065266991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52065267000000 52065268000000 52065267997492 0x410400000110500114000114100000414410014410104104010410110004414004504004504004010514510510404504110110004500100410514500114500110100114514114110554544545514145540510515104115104445045010504544515514115051504155415010501144104110515114444511054514504114544541110514454044015105554514501154104455544044514415015054510400504501504545554014514140505105500454540545504115055504114014514540514504154004055114511115114155554514405501111550005414105505504100544145455555555545555555545555514555545554555555555554155555544555555545555555545554545115545155545555515555555555555545145454555545155545545145554555555554545555555555155155555555505555155144545555515555555555555555145155555555555555555555555555155555555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065267 * 1000000 ≤ n → n < 52065268 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065267000000 52065266991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065267 <= b) (hhi : b < 52065268) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065267 52065268 RSData.cov b hb hlo hhi
