-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065298
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:20.720337+00:00
-- url     : https://prove2.me/submissions/2a487d5f-cebe-4e83-be49-d45b2eceb680

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065298. Every even n in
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
  0x801db3000834808a22d6a000020808a85000c9480227a90e800680fa148002e39d194001a08000610318f8c06c081f6930001a0801608008e97e372c80260800653263a38801008021410a3d28803cd9fdd00036080058f012474805a080006108b590805604d58400280345cc00140cce1ed000004800a080059308007c9003349001e08002811959fc801e080268f01980086300800db70f71a0801e085d25700027c80207abbec003acb5b30003e2857e4000ca3ef2c00120800da300219880900fbfd80042080075101a7ac80ea0875d670000808136504504001a08b005f0000a08034080187f00562880c6080162503cce48036080335b015780800808009d939ce9080160803631029db4801408016090cc904805e0800d13038820800e080fa210006148016080050b021918807e084b9a700003c804e08019a31a9880801408015c1007ad880184355d8001208001673d3a2480120800f0b2e00a0807c05392815f8,
  0x8071d10006e480a41d5414003405411400c00806b5f0026c4802008051d3001ab480be0802a2f0007e0800e081096700021480282a70d4003e080fe9f000b68800c0815e1b00026080529ea1140320080012508001c10824e5033a02ed88018808218e7000218802e080c9d9003c84805a08a432d000018804a076054003c9d1fbc007008006bb1bc8ac80184c025400aa0aec33700000880060746ec00060816b170000a0800c08002690493d88006021664007ca127f4005a29631000740800a7f002a3880040800035144a20804e0800f4d1b1ee48072d391a00068080293f004ff080280832a49000300807e081e26b0011ac80140297740054080020926a4cc80be0801d7d0027a88326080af13000f2c81c208086b7000508800a03dbcc0050080286100cc0480061375b8001e0f74a40066120a60008408187c3000fb881302f9598006e59a784002a080ee19001658800a,
  0xc5485c003a08008ef0f91c8801e03bd6c002606704000281af3d0002c08000b5016d3880780813f0d000868806a2d8d2401760803ec304fbf880126a3e5c001608003ad007488804808173870000a88014080e08f000b208006080042d00907480785a93bc0052034a400030080033b00492081ac080312d00c9f8807208002931092dc81fe0803517008438807e2e4644001608024050007808032080069d0965b48004022fbc0018081092b0002f48006080010d08005db0197e900120801b55000bdc8042173a300042080107b3eb1dc801a0800277007b9880ac080993100042080507c2080022814213002040800ae70eba78815608013f901d48c804e0a9e2000640801471029b08801802e7b800360467c400023b1ed8012a08000130c5c64802404ab5c007208b104f00001880860800af100145c81ae0805fd5000990800c08025f900559880420aa51400483001d4000c,
  0x81b3d90000ac806c0800f670082348100081579700051c839e0800265037c40807616b4d402600802f7d0004c4800a0802a5f001680800204e2ec0010080154100b73c801e063d2000a2080007f02cb8c801e0802b4b0ca9e08026080034700b43480343dad2400120804f67022728801408002770192e0807e080078d009154807e01ae78001202eccc0016248ad8004a08000652a58fc801c08006410028748096081e58f0002a080300800b47001e00828412e6c80012080438b002654802e0865b6d0000a8800e080a931008c5480c0030134001e080a4c30001a080a008000713ed120816e080003d080049305f7e5002003e6a4005a08001a50181108028080049d01c8c08056081aa290002ec81064f4778005c02dfb000820800b292b5ef481aa08023e301b52882160800a6f00801c8062b48228004821eea8004e078d3400361fa17002940800e27008308808a0800233094754800c5dd5640030,
  0x80006708000890275ad00063301b0000608030ef08b16480020800d870025a0800c0812689004618801c17f670002008056b10049d0801c0805e27022d88801a08001333df0dc8118182c1c0006a388e8000605d96c0014056aa4001e161cc8001608ff7ff0000548062080042702d988801c0808483007770802c4f2e680096080d2fd00019c80fc080547100aa9c82ac026644005e08007eb0351c0801206435c01d002a5ec014a0a28c31000008823808000fb1b99d88014080f500034063318002402ca600008035ab000060801337011534804e374578000a216a8c005a080092f7207208044080161500bc988036080392f0006ec80c62da8a000061e6adc000a080072701d580802408012df006ee880300811407000288802008008e10035d8804e0f35e4000a08024f701048880de080115f1612bc8036431640002c080aae9004138801c2feef001ee,
  0x852b490001d4814a0801163108900804e080f6dd00015c80500802b33000e8c806628d0f80006081075100049c804e0800a1f2c30f0807c01cba800127ca9ac004e080587b01963880508851180286615924013a080373f001d788010bee4380006085ec9d00003c805a69a84801580bf908040e080044901f0e4801c080bacb0004ec801802e62c000624925800200bccf800420802405000f7c80520805a7f01aa90802a0800b032b8e0480020804f63006fe880240800eb700221080b8080148d00342080081da070002e080063d098e8c8042936ab00024482cb8001e0322bc003c0808be1001734803c6ebdc4008c0832d4f000154800401a994016465eab4000c09262400600be8a40070080134912c7bc80c0081bda900057c8024d3455c07280a254400480caa5c005a080063d0108808058080008b1897508020080d70006a,
  0x9a70cc001611fb50003c080002f0e9028808008006f1003778808e7478ac00322ec8080066080041b3928c4806a0802e1900232881ca0810655002b648492080079f5c28a0802208041bd0068dc80205e4134001067baec004808004bd25b7bc802a0800e7d1221a8803c07cb60008a20313c008c444ab4012a08002a501662080540349080006080065300f4ec802c08000f1aa500c8018089f449000034807008007eb01638c80f24a3360002a184d240006118a00001808008590cdcf080f04465d0000a080137b1bd7dc80440801c73003e9c808e08188270000a8808a08008410907d480320801ddb000940802a081d429001154802208028df0009a8804a080b6290006d480160800ceb0114d88210080044502482882960331ac0024373e44005208008ad0eee9080020688fc004c080e47100639c803208000530327d080480801d7d002020801211047c00707453140084,
  0x800e1d0017d0803208073ab008ca48028230ea4001802094c001a082349d000ae8804601b7140006080016706f360802c51c6c80028080496d005ce880360bf9ac0048080dd7d000564803c080189b004a4c80120800aed001920802c064838003aa7e02c002c08175f30002b48010080570500047480720805e390010088008080015101526880480800de70020388114109af0001c0230e8000c030de000127e1c8c002a080007102adc8802008014990012b88078043a6803e40800d2b005710800614930c002401f8c4001c100002f080005350fde5000e6a17580010749a48002c062ef000160803929002c6480900c4a4c0018082ebb50000e48066952e480036c890ac006602a030004808004499a098081a40846a9f0003788024080085d0035d0802c0be85800c42b03b001947d8af8006c080259306f3b0804643dc1c0014,
  0xd2efd8006c08008e951bfc0800419b5e8001208018e500099c8030345c54001a93590000420800119080037701bbd500360806791005cb08148080e37d0010808026080070901bf1c8082096ff00020a7e550004608013bb003384803035253c00a2062c4000740811ec900120880061131dc001e01e6b0001008003f1080043f00cb7100480809f89000720815e0f2384010c6517ec0210080011903f1a480ea080166f00274883ae526974001e080ddab004f80802636cd6400485be754000402b7c4003808080c900214480940606cc003205dbe0006008018c1000b208024aa88c8001008098bf0009d8803e080958f009dfc80520800329006bb8800e0cc37c004001be1c0002476998003c05a940007e2b396400ca080738500051080260800dbd0ab0f48066043c78027c0801e0100f4a085ac095fd7f000028801c0800aab5c19f08060,
  0x706d400200804337003acc8012036010002247f4e4019a01e8180012080038b004dfc810c0800481008124802accb86800b40b0340000608011ab1f998c8018080080501ffec8050a9e164044a08019b112ab1081b003913000340800d2b0049688008083a4ed000148807808186cb000188801c080a39f0020d08012342e94001808106510000fc801208001f3052008802c08004eb0c050080880803ad5026d90802615308c007c080059f0053648030080642700614480c87f0594005a0808af50012e8809a06021c01b20814e49002b90808404ca68003a0802af107b954801808028ed00b454802427f30c001e0808e15000240803cd020a800720e0bbc00240826251000084800e08000970468808058080079f160e90800e0800905d3ab4c8046033d68004208010fd000dd4802cd4585c003a08107ef000a3880c0080046917e0688384082cd1100009081b20800ed1001624802a,
  0x80040900a780802202b4dc00380802303072754807c080399b01365c840a0805e2b0055c0800a035064001e0886659000030802c18803800340801ad71443f0801e0208ec001239843000080ba2c0001e01ebcc00580842ab100035480f008001c10c9f24800e0805ae5001b88802808011c50353588008088fbc10000288048393688003a5fa30c00548b0e9c001a0657e800a8080004908000df76e29900360800a7b00467c801e07672000060800f7f00131c806a49d1c0030208cdc6900007c80060801997013ab08022d6878c004e080166d269010802a0f653400ecc4d09c00dc080057701799480200800b11664a4481ec08024cd00ecd4822c080024b00a26c81861ad330004e080083f17ba04800e2f30f800060844879000274802479f54c0018082f66500005c803608009e3002b88800a08074dd00435c801e0955f800c816b6e801180800551034a888012,
  0x65341c00060a0420003a0800223006ad4800c087714d00006c801208003ad09acb0800609c284500000c803e08086ef0002a8805274d21c001e080050900457880020800f312fd8cc801c08002dd466c2c80020449c8002808038650005e88012080009d04404c802605c5a800a01fd2680008080d1710003b881f008016a92a78d880ea02d41401a011c10401800805c0b001034838a083edd90004d080420800f0b003ebc8058080002b080003b0783cd00360e0250005608002ef26824c80060803ff1008af880a626b16400500801543010a54801803b054004608000ad02a0f0801216770c000608004930054c0802408041cb000888804a08009a901e28c80520800ae70030c0805408007cd08302880420a6fa4008c098f125000014803a083b6030000a8800208b6255000014808e068d48001e081e1f10001148024080fbc300024c8090080160f04497c804e0800dc903739880780826a9b000078830e8c4b74004e,
  0x810b9b001b8082c80803b8100639081e20a7c6c001e0805579000470801c08013d52c05f880020ea784001c1206b4003801f19c00de08522c1000190801c109db8009808003056b29e8802a080153d351ff4800abef3800074a962680016082744900030c80623708680010b6fcb8002c08010510665908022080011508001fd014c7d004e080002f04cb30802a0802e1f0059948378087b04700003c830e081dd5f000130819808003a9005b40800a10200c0072b241d80024080093502d780800808005bf0028908016054984002a027f300006080715d00c69c803c08b1a190000248014bcbfb40018081bb090003a4806408006070182dc806e082317f0002b0815615ad54018002bf5400ac080003d08000971003ed002a08000b501ff3880120800e5954b49c8044482cec00a66970e000600800259046e608230081f9510014008246862e0401a20465f000360229bc002c,
  0xdc3dc000a080050908006cd004c2100380480d000d23323a402d408002ab007bcc81ee08003715eab1880a02014c802ae18637c00ba08023ad0086d8808208054df00c684805a08028210012c0803207e4b40036080279d0011b0802e080468d00119480960840e91000258800e08006fd06659c802e086970001225448400f209227bf000028803c239fb00070100d70001e0801dd717793c801e08014bd00f978801e1e188400500812f0100103c80700801e9506cd8c8054080259d010c2c817c2410f401ba081f2a900007880a8081ebc90004c881b2088582b00005c8078139b34001c0899bb700003c802a339d08002609ad03500001480720eed7800280847ea30001988074285550000c01a34800527f9e24009608130ff002748832a0800cc70e295c803097fe84001a08080ab002920801e020a2c003608002410f0db8802a0800c8900bd1c80b813bedc007a,
  0x80246b005c4c802c0719ec000a080e92d004230805008057e5000f1080600de110008e0802dc5016cec805ca15dbc00820811239000d68811a08ffb1b000024805a01eb1000320801d4b0029d48024052684000408000650788f480da1a5f28001208089c30050148154081c3390000b4801408203b300058c80a202c870004e08000170dfb4c805223511000024d8bac001208002f9080033d00c2f9000a08009c7008a24801a080092b01d780801e0800bcf09f6f48070080016108001bb06abe50090080052f002d248014080050b007874809a072af805000a28ea1000008800c11981000900800e170016908022080058f30f54c8066269b2002d80796100048080065b0641e080040800bb7006f48801a31ecdc00360b207e300000880600807f43001b58801c0801aff002f40804a080144d0069d4800a08006b964d2f8800c08016f903b400800608092ad0044ac802a08000537c60e08032080032b01726c804e080035b0047e08036,
  0x8000c1019918802418fb20009a6ba69c00ba9c26e800060822ae100012c801e080083f16c65082062269fc005263498000b65105840088080023b00984c802c080103f065d94802e08037070064b080541fccf800b40726c000200802905003400827408297b9000d0880b00801085001fe88090061a6800aca734c000ce05af6400720ac4c000280802f57006f30808a053a6c00026eb898006a080bc99000b04802cccf14c00c6080163900682080d813a630002487e6a80010080002536b988803601de14000608068570186f08018080025fcc22e0800e5e65ac000c08006790102ac81183b11a4001e0378c0012e03301c001c748c2c001808036d1017c9480300455dc016e0800043080037705304102185aff1003160576b400561b6e080052432684001208000a702e590804808016d90865208042,
  0x80c211001990807e0809bdd000a94804c0346d4004e080004703e8808014080069d0033c8802a08022e500c314802a081cdad00083082681bcd200140036020006a080346d00134480d2028bd800240e3b20002008000e3423b608016540dec005408001a30094bc805ac543780024080ac6100045080120373a4002a04ff0800803f3e48004614cf64010408001990669ec80f6071f3801920a832c001c08012d100f864808c6b00a4016e053f38006c080f4bd0001108372061124004e8c5270018c08023290097788010570618000e8788c40022082a7490002e880060802fcf00089480480dd9dc000c0272dc005a080059fae3e10803c02c3e80012080016f00fc6c801e0442c80054bdbf1000063e99dc002c0800eb7001cdc801c089bddf0000cc80060ac7e8003203f014002a080064721679081d4,
  0x88a50008808001f308001fd01182100480801b2f0013b0800266026c001e08024fb0179b0802808010510018c0801e02966400020812aff00010081ae08006bb2ee75c802c037bdc00349cf144005a73acd0005c03b9f80030074d8800160800b5701731c80440800c610c0db480480a1ad4000a080139118c3c08084084722700019882c008000890e46e880de08400a90002e483460800fbb000ed080180590400008083c8ff00019080b20801a3f00117c80860800d850279408016c28a34002c081721b0001c4800608007b50035b08006317374001608ddc8002408002c5027a50800c08000ad080015d0a2829005009c568003a086d0610001748056080177b124bf8801008005170412f880141b9ef000543b16980004cca7a00108080033d0185d080e46a80d801d60a1cd401360804b43014eb0813e08055d90006fc800e027818002a08011390045dc804208001c9009b0080a8,
  0x8009f779ace88030080080f03e3b88006095ca4900000c81080eaa2c0042080069d028d5881580803623000b9880608f1068003a0a6fec006e13eb680076080389906b634807201f878019480677001b0a21bb00190080026b00d110802a04140c002008005570f27a4800a08003350a6218801208010390106d4800608000e903433881820c9cdc001008000b3080010f01665d004a08035e7009ee0802e0800ef9067c8c804a08bc1001680806d2b00146081e6134b4c01200b353c002e081bfb90000d8806e0ed9440046031530004e0800d8b019584805a080191b0edd80802608a5a3f0000dc8004094fa4300000c80ba080024b156dc8805c44630000d8080046314eff0809603d2dc00100481ec005408075d90004a48110905a7400588e87d4000e080004f358ed080c405e75800560800dc700130c806a080004708003f114dd6900e008009a9002ca8811e7d4c5403fe,
  0x484440246097f68002c080135d034ac08018392f9000f408009fd010fc880146f5f8000120803e1101df9c801e08093550082a08054080116332b6d8801e05149c00220800b473bafa8805a080caed000354807208037a304b8a0812c080180700a78882c4080a3090007808002080035b01ca748012059d58002a080080fc32234802e081bee7000f1881ec08001913c69f0800808036d1065140803c04c628016c0e7150030208fcb2300001c801c83796c001408017b901a0548084080ad5f0043848076080006508002bd0253c9002c0803f590011c0803011f060001208003d10231048004080abfb00015c801a0807b5f000500802808001070da430801209dcd8b00000c805cd6d1340030080040f0097ac800c08005f357623c8048020ee400122bb17800ae0a537400ba27ecc8012423241001220801867009eb48228027004000a0957cdb000018804a0806839009fac800a0802593004140800c,
  0x8005110030a88006082b2250003e4801e080102100597080960813bb3001fbc80ea08006d3ae9a5080d80800a5700684080140801d41004bb880240804b6d0397108064080166d0050288020044678003c0803f0d00ff10804c093263b000018800e4d080c0076080177b012930853a46ae14026c08651e30001ac8022080008927f1e08002080771b00272c8010a03674006e062020001c0801a051f39f88002081c08b0001548054080462702656c801801975c007e08048f7004ff08028080051b136bc080443de17800a8bdd418007004ff9801641853c0001608006790096b4801e2a7038003e08e36c0070080074f0070148030069f9c0008b53d4400fa019ed801a408017a51459b080960800611079eb4804808000951441a480021ecbb000ae08000a7080016103e825002a0808a5b001220808e3e8b3c03e4b6edac000e080015d080019100f5e1001e0802063000cec807e08003f502e4a88082,
  0xeae740006325bb8000408014b701eab080540800517219348803208052b100162480221c4d60003214f63c000a080fe5f002d48802a08140f300063c808008054a9009ddc80d00800aa928dafc82069aec0804fc169a1000cc31426801440dfd70000c08987430000188008c83c980034055a4000141962c800300307b8001008a828008c03410000060b6c2c000604e598003004e3280010b1f7c8008a1aebfc0042080024b02235080020802719089b8480d0080160f0e2ac4803816fc0c003c138cbc00225b2000002008005d10dfac0800c0801b73002618808ad9b94404aa08001b100d3c0815008009ad001ea0801e08041210030d4802808002dd84b7b4804808013d90107f4800c02a1a4000e2fb5b000720812f970002b4805208008290028088012080006108001bb4f2da5000608c747b00001880ba08190d30000fc8036,
  0x8019ab0255b4800e0802ae3000868800c08004e1006b50804e0800dc928c1cc8048021b5c000a08013f9199770803c0800647019b4880086c5d38003c08410770000d080b4084405f00015885880ee5280010080038f01936880ae080388f0018b4803204d22800280964c8000608052ab000714803220f30800240801aff04e610805408021af0d87a8806a080002b85ee7c80120540f0002c0ed4880016080ee2100360c803665c6a0000e49506400520706e0006008001c908002ef009061000e0b012c00d21833e0004c08003f51313e881b227b4a4002408000ef08006c50162ed003413f11c004201c5900020080d1c3001bd080b8080094f0030008038080130700479080d22d86ec0276056900020a08eccc00de0800d4f002d10812c15ea3800220804c3301479c80840802b3d03870c801408008db1d6a64801c03bd540054582714001e0ea6d80002,
  0x800ae7729da480301c053c0014106c840028080528100dc74801e0ec0d0000e08314e100004c800a019c20003c0800be102374881041fe0200178080035906df508696080004304ebdc8008d40ac40006080008b042b388066080a5a700076c80160a00b00038080061106f2008028084ae5d0001b0800c04cd88005c0447e0001e01e524000608022db08cd08807213a41400764dfaa8005a085829700003c80441bc62c0006080123705b28080104448a0005a031d1c008408004a912fe6480b65092d8001033e4d80014080089b00aff0805a45892c00fa08008517b9fa881522be2140178a199ac01a408061c90012b4823608000bf7fee008028080052f00ba9080260807057001c54800a09a890004808048190003c080c20d580c00220c44b800560800af1002f8c802403217c002a2fde900046ba79d40150,
  0xaf7c0400244f66440050082ee610000bc801856f174025e080492b04682882d00cf99803e408005e70c8d7080481225c0001c106968000c03afb000120800e6b00a17c803e082e32d0002f0801002a3300038040f4000820801e0105b0bc806e0800f4d0023e0802808004a949f050801e3869c40006287b98003c080045568bd70801e13a8bc0030080064103513c8054080040900da7c804e01ae50003248f634010e080019117f6b0801c05bcc8004204002c004496ac3c00a608000615369a0800e3be1d40048084baab0000d4820e03667801260531cc002c08000952f0ee4802840d9c400d46c55ac0208080836f00030c80260b52a0001e2357d4000c0d0afc00460800107080010d01464101100800083021ee0800c08036370004e8804e08004ff00b4c4802e2a91b0006808012290316c080a84f78100046,
  0x80055d0800647004ec1007a080158305912c8100080156501322484280c241c002a03ae98003c0800329005530800a225cb4001e02c5e0004a0802cef04bcf4806008016c3005254803aaa1558003208fd67500001c802a01c9a00030065c000210608ba001f817c57000b2080032931da3c801208002a50a97b88008080cc19000da8801608021e90008ac8078080002f08002a109450d003608095350001b08006544f5c0032031420001c080028100ce588054139c80005c080276d01a0388040080008b0b3238800e04bfd400160a7a0000b00812475000460800c1d6038010c0d8f90033e08001d31828c4801e0802ec300d5e88058084084700004880020269440012b49760000a084c84001a08231530000f8805a29ade400d204bbc0000a08004fd080085d003e7d00060a60e00018080042d357ab080120804603004e54800c081e1f300048c80121456500042,
  0x3aabf402401123e4001c1ff6ec00328c3090000c095cbf9000028801c40af400086080a349000afc8024080015d00fe1480280800d2d04fa7c811a3ff8b8003c338f10002a0800dc708da14806211a05800c60802f6f011e3481301d8374003c10f974001408032750081bc804e031790003610da3401de08491ed0000d8813e08003ad029964819e2f8470013a0e80b40016080100f002850801201d0f400b60271a0028008003fd01f4a0804a08064c7020b9480280f1944004a08016db00434880180800a3100998880468d3b4c001a0800eef0309888070094098001808089ff001db88014032d800090080cfef0001a080c00800d3f002c60803a0804fa500059483e0b78f2c002208a2b8001e01b90c00300810895003114801208006490047b8803c08001c100ad70801222e6b40032080018d031d3880180802ecd001a78801c,
  0x8022910620ac804a080469d018860803c080157d0069088036b6ebd4000a0807d7700c6d880540db30000020588c400720251d80024100570002401f298003608007eb00a4cc80b20c9ac800500815edb002bd8801ec0185c00521e86e801526ed01405440845940008882c440066287e90008e08012cd009d74801e03fca8001a03a40c001842544c024a080cedd000ba0802a1fea1400180800d4f30317480860800281006c108010089550003c06d6f80008080307d016b58806605f9fc00220803a870005888018080a105009828800801eb1800340385500032176c5c005a0801837001dc881600800b29071628806e15cd1c00ea08001cf02454880420f6ac4019e08028310007d8815401e300006e6c365c0046050da80060080392f01dc888096081c8d9000c8480300803ae5007fec8110,
  0x80115f012d1480c6080015b0800641019c09000e7bb0a400400800ec300129c8038930d5400300800d8b002794802808038410422648030a2aecc00d208000df1c19e881d608009a300952480b8080021d08ce5c825808007c914da74835c08002bd041374801c0805c4b00081c8002086483d00024880ae0805e49000704804025647c01a00ee2f400180febfc002401d104000a0800029123210804a07dd8c000a2b58880002080043f00a664809a134a900002614cd4003008793610000d4802201ae08004208006b925bb34801408000950a77bc800a0812db70026b8807e080261500621c80f0080768500183c83fc5a8a6c030008006a1bebb6480ba081f2e50011a080b008ab1e1000040800608017f5038fcc802802fe2c00020d7ce0004e08025b100076c801208000ad193fa0802a0804205000c9480ac08002cf012144801e08045c70314b880140805e7300047080ba0c09ac000c2de6b40028,
  0x8005f3002f10804472e6380130080046900d128845c5545b0002a03b46c001ab75798000c08011f5168b90801c080b07d00c6a880ce0be3c40006024310026e0800e0900924c803c080187f006d44810e785a60002a0a0ebf500000c806e02fd10004e0800a7500194c80420224f000063578e4003c08003e50115c4801292469800060c51201000004804605a4500002080062f6eb39c80360c48e0002208001fd080083f00afd50086152bd0000c080016f12b4088018021e9800be16062c00561567a0001e8083dc006a08010e700753080e00218b000d6080139f36021c8036080059f86581880d4766b10011208000c508001190d7b5d04640800119b3af1480b486937400480800ce320ec54801c08003fd01cfa4801e09e2885000018801a02a94c002808049e501afc4801ac13fc0003c08000710510f8805861a26800262d16e40034,
  0x809e2300035880160800aed1a53ec806e0800bcb0b978081d8081c58b0010508296080107902817481305251bc00aa08044c90005b08100080686b00675080240bc95800140800043080013d03ef8100220afb9c0056081246900073080040803e33006b88801a019ab4003a12e8e0011460bad8001a080161500c47c8082080067f11d780800e02983c00420800a49006c208018080091d4a92308024080013711f0a8804608013d9018b64803c08000ef080017f01f6bd001e08ca3ed000078800819f6480072060eec000c03f71c003008023a70c278c805a0805f65001f2881de081650500155480203d996c0124045e7c0212021320004251a9dc00be08003fb13ede080e00f8c20016c025a8800182beb880066080a8c700027c805a23ab88001401b5900036048ba40028080f3730001d480b0080707900077c805408f7ec0004ad2b8400389c95440022,
  0x8169a500067c805a0802ddf0158d88022080160f00138c803c08009a32489dc801868bc5c0050327e24019e023bd000c4068f5800ce081cfd3000d94802414954c00be153b28003078f408000c080012501e4b080020807c93002edc8010080048b4ccadc800c08089cf00378c80180806ff5001014801a08018c1034b70805a080013301ff04806c02bc5401d20811d11003ea0813e080245f02ff7c822808005f3005634847441370c003208032cf002df88030080addb000728800cd91330004008021b3007110800c0800fb3008a488078082eb6d000078808408005a74fc8c080440803235001fb880304d8a38002a08002bd01e35c803c01f504001e0b2070002a09367c0030080378d00049c802a080019100c938802a0aafa4004c080163d00c60c8020080330703db8c800608009a304063080787e82600006c7e9dc004c11d03c009e06ba400028081c41500165081f4,
  0x8068800a406cf40001e08002e701cc2480e40806221003ae4803a08001850304f8806c084e05900021080180806fcd0033c081e00807a5900198080f00a0ce001ac08002a10800905006dd9011208009e301040480369dcba800a4b0585000060803c43000854806a080186706fa50801e08001b1175f2c8038185a74005ec5dc78004a080052f04787c8072093349300001080340800b650059e8817cc35b30004008081a7006d5081aa8f1ffc00da080017500f8f880100793c8004807a6e8000c080006d080021d091801001a08027af0011b4803c0deb8c005a0802c3502b220800a08372eb0003cc801803e93400328b9e28000c08008bd04b52081200808077000920802408009890107c8803c08000b506fb20800408002ab0092588060901cc8003c0febe000420807ca3001efc83020c462800cc03e6800280080223102e0808002080259f020b0c803a08148df00010880320268fc000c,
  0x80006b5bf988803c0800013158180801c03e8c800180e77c8003c0800053080098902a7e1004203807c0030061b6c000c77f6dc0036045eb8001408127390000d080181442200034020238000232893c000c02c5fc000a470a78004e054e1c0056103c0000360800611005d1480e4080035f00bdec83cc08060bb0052dc842c121f24001ec43a60001ed4ca740054100002fb6fa74804c080f175001dc4800ec26fa800187a2c28000a0800dc7023b14801e08333950006a8807a089fccb00008c80342153c400300801d4b00632480b6080b2150003e0803a089454005408a8ac700006c801a1c5250000408edeff000018803c080023345081080060800a3d511404804e335118003c080374f037dd0802c08002dd2a2fc8803a08018710021fc805a807ff0014a1f629c004e824ac001320963df500000c818e08019a303bfc0801c,
  0x80033700e3f08006080027714d3f4800a080ddf50004b0800c0ad9e8003008028070006188014174df00066084b2e300004480520aaca001280801ddb0032f0804608007f743c77c83f25d74600418080205f09f9f0801a08027b30022e4801803dea4001626fca00008ced31000065697140010082930f00030c80140800397008df4801c080bc3b005094800208002f550f0008036080188502771c804008002ef06b43c80324b805001780802add01cbc080060803f3b000fb4800801f8a400be0800b03001f98806e08068710007248018603644000a0802a9700ae7880020802b3105bd54804c080159727b0dc800e03acd0005e08001eb055164800c91602c0014086984000a080003508002591ea8c1001e0ee50c00c208258f1000380800608025ab07bdf484e4080024b01203c83e00b8abc005e3dbdb0001808003fd03b70080201585c000d20808861010844800410a6c4000e,
  0x7d2cc805ae0c8fa4003c1476f400a014fd6c004e041028004a080b587000f4480880670d40026361f88000a7e6114000c085155300029480b4080085f002e2c80500809053000cbc801608006a300c1c8806608021c70023ac800608001cf046500800801b830002401bea8000603be34009a080011b12e7a8802c080253109b290802408008210029488078080027700b638808208005e716233c815202ce300094080090701240881e20686cc047a753e9000a208035a10007e48004028c8c00241ea104001208011fb004398803c2b7160000237f654002228e258004e1c3974009e911e0000e80fc27001100792d000240d770800463568bc001e080017501b300802a7f688400140801e130043ac800c1720f4001c0806ef9010fd480080800a855e34cc804605845800720801337005de48032,
  0x80018d0e0e34800413955400360af1a000d20800edb0921848002979a78000409493b9000030802c080233300d2588006084ff5d00019480ae080059503adb0802216617c001a131f68001e0805789001834800c0333c400040800419d10244808008018f5007b4c800c1c9e7400180800b5100b99c805e08012710089b88002080009d07bba4803c0afc0c00180827b8300013c8174429c9400b2080102100ace0809008003c70e8c80802617044400480868d8900004c81fe0800b1b009e6881fe3bbfac01862395a0006c0cef1800120802e33000914804808426190000648064611d5400a803e6dc005408150010002c48030080068302ce5c803c0802335010b6c80309206ac00380803d7303e764805e080015d1697d080182067c000ec10cd0800069630740042080d8730002a880221ae29c0072080fb930008d080780804ccd000fc080060802a6b0014c480ae,
  0x801e89000d3c803a6d8f300008080021d00cb80800a02dd4400600498e400081a9024003a080016717c6b880a808003a10d0128801e08091d901026c800c02f79c00666f508800500813405000188801c08000b349fb60801e08215c900012c80200825e1100007480340802e3900081c817c0808f710002a480e20802a0103354082d8080380b037a30825e02612c0088080024b262bcc812e184ec8001c080004f252510800ea1f51c0006081f733001018800a3b66040054080132d03291c807830a82400301c194c0038080087100ecbc800459691c001a1c3490002a081289b0001f4805a08005090d784880a05f13d8004a08024670020cc802e0504d8004a0800bb901720480a8190a5c000a0800083667da080e408019a3003138802aa3f17c001e0806f2f003ac88096937dc400c8080b1bf00046480d00806401002c4c855e024b1002ac0808231000b288002,
  0x3bbdc007608090c50081c0803608001750f035480028603b00028080332b003f00801403b8b8000633a2d4002a0801c99009de8802a081066d0007f4805a873910001e08003370ca30c802808000df0800293015d2d007e364458002a1f9b84003e5a28e800040800a21402f30801a04610c0024080166f00e7f4803486265c0042023598018240a5b40090080040f01b39485d60800d2d0067188120080474b016a08800a202fec002008004a9669dcc8028080017b13cd648092107d10002208008dd17d15c801e08022f701ebd0801201bef4004a08011050022e880040800ed1007590801e080786d0003b480a208005cb02af308036a1ae7c0038080028d00878c801c21d5fc001a02c2d8003a080ada5003aa4802408000b30b96c48060081c6a3000b34806c0830b9f0000cc807451709c02be080025902959082940800e9b0a0b68826e0252b400b60800c25084920804e,
  0x3d634001608013813428e8801e082405f00054c8008407bdc002eba2d60001a020f5400c6126020002a504104003a0843a6b00010880323fe71c004c16e45c001408003c74fca6c80a008007131af1fc80ce196268011808000bf27649880ae0800c111cbb34809602be600174080009d080017f02cad902fc08005c92c8f40800608009c700175c805a0800049313a80801e097dec005455eb0c008a057da80016166cec001208000490de6d88006c2eecc005a0800c830114d8800e0802a4f000814803c9cd0b4001e0808a4f0001d880c60a55b40022092e015000018804a0803805000e4480ba035150001c0b734800840801f1b018f9080060801f6703f534828e01f368013e1f649401e608006f10022e080a408294bf000a88808228c95c004208004071948b0800c080137b0065b8800202ac7c003c08788c0088021a8c0200,
  0x3075800881cb738001a0808ad700adfc805408066950085f4803c6e1a0c0004d099ec000c08011690052bc8044032e8400ac080009508001a30951b5006c084320d0002f4801e888b10002408004b107f9c880740800043080004f2b9d0100c60805bf100304c80420802c2f004db08030088d9000c4080d7ad000378802403b04001da03e07c00ce080214901b41082580800a610226408204070148009402a9f0005c110cd8005452d2f00010080118d0b0a9080140232a8000c0801885013c308016086e45300006c8008134eac0028394974001e044d480080161e58000ac0fbac00aa080179b001d608004080ac4f008d4880860bcfd7300000481ba080059f006b588354080004908001a5039c310300080349100069080120805413002dcc802cb627e4000c080177700bec48010027d44005a08001cf02ccb880aa0d0cdc005a0804d81000a008058087b4c7000090800e,
  0x80003b1ef840805608138a70001cc80220802f050065d0804208060650032dc800c0b0f4c0020120104017a27bd80002e08004090084b4801a01a03000540800829003bc8801008f11c300001880bc028c700016071db401222048c00184135888036c08001df0a7be082b20812aff00018c800e2cad60004808002f9009bb0801003d1d000b408000df08001af0caff9001e080124146d28c80bc1a587c0024080b4e500b8f480280812fb3002d24803608332bd0001b0802c034fb800100800dd3062268801408005d50c2690805a1facb400a2085b3800160809f8f000444801a080486d007568805209b0dc005403774c011c47dc8c0232080022d8d009080020805dc7001894801c08173710000b4800e08020b90006f8806c500000279cdf0c0dc08246f7001128841c080e7cd000250802208012af0018fc801808346cd0000548014080050b08005bf006eed00120cd2d0009a0800a63331f14813a,
  0x8003fd01145c807c080326b0207fc804a0805a2f00111885800800dff008d18803009c8f61000018805408005114c8870805c18e078004c0bd9c000141b0b980022d92e940024082484b00099c803c08007c38a5f34800c2c61fc0056080eeab000110800a3617ac00601545fc022a0801079000db8804c0804d8302feb080ce08016db02b37c8028081267f002ea480680800089021b848006080007138e528801e50f014000a7002d8001408091610003708082090ebdd00003c80120800d2d001ed8801e09e5ec003208003590050d880b808000f1080019906e44900320b950400880842efb0002c4801a0802e0d001d50803a080151f0abfe480a20dc7b800ce08004c11268bc8034478674001a0800f0d58e50080ae0816ed900041c86dc0800167080033b01812d01b80800a810029148028080188f0022a4801a0800509002db8800a080043f013134801e080b6630015d880440806ddb001ca080582174100014080624b0074188004,
  0x9c96a80018100001f0e5668806e182a8c003a08000e908001150ba6a90054080023302736080d2080bb9d000444801a0287f800302184b80228080063d030a48811a0847f9900025c801e085b0a500003880100eaa98001acfd16c005e08038210079c88032170e7c0010675d14016808011e704fd34817c087f61500010c834208021410007288006080059f025034808ab92708001606be8c001808a0ac50000cc80062a4200006008008510ab54080500801eef0029e0805208019a3001a64801e0800dc702a0c08006541254000c02a0e4003209137cd000028800a0800db7001554801e04df580080080023b08002e3012a89001e08013bb0013fc800408004c10f62c48012080002f31d580803c080568f0019c8802a4a895c001e02191800300511f80014080cf7d00055080221683cc001808028310578f4805a4ac178000c080fe2f000e1080185ddc80003c0433080032,
  0xde6a40412080201b01e9008042085d5db00003c808403453c001a09167c7000040806035248000d2080018571d7f4801c08008bfbc493c80c66adf88002c080020903b5c0836a080a7ab002964809008022910d49ac803e080023956d53080240cc5380058169908001e0803ba50255fc805008023bf004f6c806a0800eed4e1ed8800808fc04300005880245f1430009c0801a3f00db688064633a5000500204d000d2080658d00762481aa08009ad3daf6880162d72cc016a0aa9a4b00000880580807efb000c788044a4d5800064080102153b5d880120804d05000b1c800e08000bf08000d3ac2a79007e3038a4007e0800269121580800608032e900328c804e0800dbd01e368812c08003fd740a80816c08975cb000018828a0650140034088e1b3000114804e080015d140310800c08cc1df0000188018cfa8d80114b5e06000120800409026f1c8050021bbc004c02f9ac0002265840001c,
  0xb22144000c04e9e40020084e5ef000284807008000ad0445a4800608086870008e88090dbf378001e0546240038081ed8d000f8c802207b97800daae8ee4002a0800313bfb6d080300800acf003530804203e4bc000c040e5c00480807aa5000214801e2791b8004e24406400180802dc70676548018bea404004808000f103172c80b48389ac0018081c34004e05184800a80800049080013d0a4309005e08002a101d3f480cc080ff2b004b6c804208115a9000ba083b0084c841000040811a08027ef0b09b482500737dc0080085ca9d0001f48030080531d000e6c804094196400300e103c003606d5c001640801c55032078803608006f100262c802e082b6850000f080020a1654001602f400009202a92c00940807e67000594809208002bd00c4d0801208018ad00446c804c080105155a7b48042080183b00fbd0803c0802e3700583880c20807e730021948018,
  0x801bd7000b6880221b9294011c082129500028c81120800617012fd8807408005ad0068e0807808001b708004cd00e05100280874f17000060811c0800355004558805208263e100006c800ed6f0580046080057702ed04820035a7b403d80802cad09638c80420c3ed800180809319001fa8801048d938001e08ffd4900003c8036080fd2b004230815e049fe4001008001cf012174803c02a7ec001e16512000120835e870002c480780800d1f023ae4803c056664001e97438800b006a9d8006aa38b94005408001a30789fc808a1e3d080050084ffdf000088800c0b4c10002208a5be30000848018080112704c3d4800808002dd03de8c800c1af0d4003a0800059080050302f761007a26d5ec0016077f40000608227b10005dc804e082a58003c02fbe00038ad4a1000220802861000c3c80b4bbfcd403902a3c6c03ea08012b901bf90812c6928f80006,
  0x8016e5010f14800e081826f000950800a5562cc003cc0255c004441864c005e080003531e300802457a4b8002c196b2000420800bf597340c8016020af0000205ab0c00d61c0800016a0340e401c24da0f8003a08017e10d97f480060cdf68008002c6f8002820daf8001203e3dc00660813bdf000c188050080008b08002d7030939002819d5f8002408005a710b69080060a30bc001a0800fa70014508096082e59b0000648018080623b00257c81b40800aa90189fc828231bc7801b6080660700b9dc80200803a2b0080ec800a2cdb5800ba51069c002469a56c000e080082118a73080360809f73006b8c8208081aa0700023482a6087baa300007880023041140024327b74001608001df46c710802c04c13800d61dae1c003208013570196a8802e081019f00036c80441848140012080254f00fe60801808020650195708024,
  0x8006850022ac80280800653023724802a0801ff3083b088086467cb400940801421041664812c08033f105bb3c801424cfbc0024080059f01f3cc80341bed2400500803e1d00161c803008005e70671848208106f2c023402a48c000808f54d90000148016080202d005b508060084a2730001b08006082a30100009c802604ea88003008282770001b8801e080f9e900251c8094294354014c11fb34013e082f2210004c0807ea2a8d4004c02097c000e045530003a08308ab00078c803e02072000040801b55000a688014080015b0800167039891007202bfb40006085fab500008080460806421002c34801e080b50f000b5880069fe5140024080582b0058d4803641e2780026081683b0000a48480082e0c1000074810e08004cf01a47080460801fa500621c805a04f89000cc08000f12d51d8807e08000670c39548014037ebc001808000d3080030503aa9d0108039acc017804014c003c,
  0xadbf80044025760012c3d0a1803ca0800ed560b5bc8012080373f0137108048080108501e3c0806e08002a5592e64801e041e880004080098506ba60804405661800be15828c001208001bb013308802a080023901edec80321294c0002a081b635000a0c803a0802d3b004e78801e0906795000054803803958c000a081f78001e112a1c01c46250ac01ba02bb00012e062c0c004c08062ad0003fc80c091854c005a08028db006258807e883e6c0002080009d0eb7f8c0040803541000db080a41249e8000c08575000f07e7930005408001b7411278810e0806b8700046c8030ac5ac400e45862f4001cc0fa2c000608081df00d860818c08d97c50000788066080085d198fcc815e0806521008a4080d0114ea000cc0802f110024a8804a0802d1f01369481d8043a1c0122080017b424000801e0803121001fcc8040056844002c,
  0x80332b00198c82780b0b3401ec28d08c001204cac8007618b4240018023d5400c608002e7091ef0800c0800be900f79880c80fd8e801500800025268108829e080006b40077c800c08000492047ec802a0292800008080010d0800139073bb1001208007ebbdd864803401e5040006098ad800a25038a400cc947afc00bc0801607007edc802e080003b08002f90d3fc900060803dab00230480500879e1d00019c803c0800641013e8c80362c69f8002802791801380801c0914c32882fc08056830066e080e43adde8004808005cb00891881a8080511101348880680800cbb010d68801021442800067d3d3c006020a59400ae10c1a000f8080014b1190f080fc0800fa30375888006080298f03dcac8022085e4710000d8803808152050005c8802834fc38001e08004c137fbcc802c081f2dd00189480d8080069d01c28c8016bfcc8800b033b22800820802e57002f7c8036,
  0x5d50f400b00360dc00280803865009c3c8056023d400028080007111253080360800b8d01302c809808009a300a4ec80a208006fd0148108226a39494013e02767801228bda94002a03c8b00042080240b000a7c8082640ff800b60859e630001cc803a2c8ed80126080127308a2f480d408003f101ac2c800a0822b9700024080900855b2f00012080ce5613a400d20954a0001e0805e13006d3c807208a77cd00004080422197fc0010080b56f00b70c80500800925044df4805208000610800269059bf900380839ab10004a8848a080abd3000f3c8032190af000ca080a2af001884803826b4740004080008b81357c803c080e1ad00077480080800fd30b95b480a00803217001dc4804e100980002a08002810e040c800e080763f001ff0803608000bf2a8bc48024080dcf900028c80300b47f4003a08003590065b8801e080021d04ebc480c808032c002208003fd03b4d8803008003b9006348808a,
  0x2a3dbc002408006a3339774801e08100150001f8805a082b60f000b1c805a2a6cc0003e3099a401a20809373000180806608000ef0800241010555029c19dfbc01ea38cb6800603000003818f18800e08baa9300001c800c08017b3022dbc8028080042700738c800e0a5997f0000088082080030100728480a4081c17500018480640801d7101874480069f7488001889ca1800060f87fc00680808641000ecc801008006c5029a6c800608001a5008bb080680800377080050300506100c6080804100334c80d0081946900012c805c025e4c035a08024a10016a881a82e810800180801feb005508807a0800c830264bc800a01b300009e07f4d402c804617c00622934b000060800905036404805a0808d4100a750803a05accc000c02559c0012081e87d00060080320b6444004608001bb089e50805604dfcc0046020a4800560802fdb011204809403f21c002408001750fb4e48090,
  0x80010108001cf0e03010010080016f08001850133210020083ba730000a0800c2003d80028080c8dd0094f88084b2e870004e0a488c006652ccf80092080230b0007948226080017f08002d703d51900300809a1b000198804208b7f0d0000248026082c70d000878819c0801d9f02115080420824acf0001a48066080107b1c3ce08006080512500a3748002080156700cdf080900d1930003adb5f04022e080059f115620803ccda3e800320801fbb00eefc802208007516c7080801268c22c00260802f4d025b70802a080075718c1b480240b3b2400ca08001afdb4b608012738d8c02307a3e3401a80800277a444d48128cf03a401b00801003052ae4807208008bd07c61880040800c9d81987080241c3de80014093200001c0802867001b48803e0616dc00f607e5e000e408001cf05f368817e08000171048d48068080bbc9004f1c80040801fe701743c80140812605000fd4804029e5fc005c080425b000b6c801c,
  0x8013ed050370800c0801de1026dd880c004a478001472ca10004608066eb000abc80380804133041654805801a8a40048080ad53000474806e9e199800344d7f30004408000ad080025101dfd9002a0800125017a4c8042080003d056ed0802809cf60003604be7c007a08012790019c081800808fe10056c080fc08006b9003a48801e2f9b1c022e05303000a20f431c000a08000891fbbe8800c029ac0005a02db340012080023b726078801826cbc800380803cd1006838800a080195b0093e48012081d4130007b082d003231000740807591000388806407104000060847ec004e0379f8002a0802a5f01584c8062080c99d00250080240f672801c0c88ba800b60b38b400580800e2106ba84801a01b6280054080163d0016c080060805551011e64829a199f0002947c2ea80012d72b04004602a85800120aaa3c0002,
  0x8001b115f66c800e0802e39005ef08030111b3000782162200006d1b63c000c08007c90ad9e480160811bf10001b080020801ac9001474805a1400a800887ef1f80158080143300945881fc080004f5239e083e404f96800720229bc004e080038b07cb78800e04bee400063f115000480803161002f2080160804f810005948038080008b08000c12204fd005a202c9000be080037705e704820a0802e97000d8080800800277141680805808000e902aed080020a0eec00640800b5796bd24800208030290010008016080006d057a2c804a2c3fc0001e2af154008822aa3c014408031c70029ac80ba080002f0a80d880140e6ab000a83e2580001e282934000607be6800347682700096043b0c008008d568500002c828c080035f00477c840a37aee8002440fc90003a72e57400ec0802b8d00205480044fb93c005c08002d701967c800a,
  0x80023b08002d700daad002c5afb3c009a080011b0800167029731001e5f3cf4007a080005324f4008016080085100750c802a07f6800054095228d0000188056080264b0005d4808a080028d08002f901436900ba068fe4005408024050022ac810c3b2e3c0020256fdc013c092e5c03240833f6b00006c8344321d0400420a5740b000008801e08020e300461c800432736c005a080055d043b60804ac87a24001c081debd00120c800e08003ad443008802802623800140803491000f80801008001c902ac60800e0d69c400362118380130080005303c01880f2097dcc00280800d2b014d2482580817e87001ddc806c5b4cc400080801979004fc4801e08008a5002d508148029e2001889d4630001c0800f31261a0880483fde78000e0800013886f0cc0962e6f4001f20812cd90009a480fa080116f027f18806608719150000cc800e081da95000100802203b874000cae2b74018c,
  0x849b4c001e0802ff9001308807e0800a1f0066b4809c0806ee3000b3482e20688b00012080336b014c1c814a0800481003228808408766870001b08486080090509e7b480083aa294000c0821c6d000eec8018b3402c007ccc76ec003863dad400241f4b0400220801fe10007c8804a081b4ff0005d4802e08006bb018018802487258000120f921c001401bde400640803ec30005c4803e1d64b0001e1ed64c008a080094362a6e080067741e400060c5198006c08082070001d0802402c6a800c409222000c208014d50165f4815a0800e210c23588252072a44001408015c107e0bc8004084a8c000208019a3000910800c08000f108001c10153e900467e1f74004408004eb080051b0076ad001256008002140801f4b0821b880bc09dfa00090080e095000c4082da080211311c5bc804e7611f0000e699ea400044470e400020800dbd00db888046,
  0x802141002ae081e60a2cac00f605d6f80112080183508df24800c0806c40018080092b0019d4805439603c00380c0e703000004801205b6c0002a082cc410003bc8058080047f04406480120800337822cd880540803f79010dd0801abffc84004844545400300800047080007195eb75002aa8ecf8002e0830d5100024c803c081c69d0000e4807208003cb04824080a201d58c001e08091330087c0803208119e900037c802e08033b9013b00808a09a176300000c810a08005bf062078802208000c1080028303423d00b60800cf10bc04883cc12c290033c0804879000938803a109254000c3005ac008608003d101ee80800a0dd6640044033afc003a080ea6d00177080120daa6c00060810f51000840809c0801723028cf8804a080159700226c80420800b8d002530801e037fb4003a10000292b8840803808001c100ba5080420803fbf00422c803c0822d77000104805a0b6260004e080025700764c8040,
  0x30dbc002003ebdc0040080ffa700143480243cacec0072020ef80018080abfb000af880480800ed5029fe8800e08052130003f4804809e7dc061c03b454015e2b9118002e1858bc003c080048b20736c805a080fadf0021c0801208000df064d64801a8a387800120800e875deb6c8048b89fc4000a0d422000360814f81000414811a0800e0902418080aa1d347c0016080a6c9000c0080c841ad90002808048130037e0801a03e2e4001808051a300073480e4a63dbc041413c73c020208007f7005358803c0800053080007103a1d1000e55c0f4008e0f0d08002608006b9005d44813c082d323000084800633e508000e262dec00424e32d800060ebdd40022a45578001808d52a1000018800c080010108005ad028d710008177e000016080014b2f17148036080aefd00c49882100800067129bb881400800b4702e2c882506ae2880044,
  0x8011590e7ad4801408c6d1f000074806a08000e51ec648808a0800841b1cfe483620818b3f001370804e07d45c06884092cc00260800c0b0048e88028091f3d5000018801a0800fbb2121ac800a08172bb001f20801468c308000a0800d81006e94803e03ced8002208038dd0399fc80080816eaf0000ec801c08005c9924e4c804e0207c000180806e75000b7080500804c0f00b290801c0833643000528800e08002a51d16c48030027dac000c0800e090217cc809608038530044c88088080017f0800241009b29003c08000f11491f0800c0806e2900037880ce83e81c0340892524025808018ad02cb8c81ca08035ef000508827a0b46e4007a0806727002a70809c0805e310016a8801213adc400040ffb940014085bf4002a0b6dd0003c0802fb3049708801c08000530800581052201000c024e88005a0805efd00501c8030c8651400c8081551b00137c80760835ab5000438808c7c81c0000c0c4288000a,
  0x997e40010080013d1a39c480a408007c304b4f4811a15dea000063bb8d400180802113110e24805801dae4008a0809a55005820809e0c3e7f300000483221069e00170036e80018081fe80002a084db150003f4800a080047f005628803808005990322a8803a0b970c004802036401c40800185033a6c8016080006d08003550b7e11001a0d370c001613a9d0000803f9800028991fb000540801fd306fdf8803608351e9000444806612c6900210082270b000150815e0bb09c001e0805a290266f88048080035f00d3b8820811b638006229c50400de080244d0149d881cc080006d4fd58080c2d3a56c002208b5ac9000018800e080f8a1000d1c8012080c763003a48804608003ad0cafbc8002044ab8005808099cd006f18802008003d744ca88801608003cb37581c80180805ca70015248074080d3fd00716c807c080012508187c8054abb64c0002080259702e2108046,
  0x8003fb00d1c4801e0800f31007710803c879a38005083d4e800580803161013bd8800e08017ff0143e480f0056ecc0246063820007c0409c800601a7378003605757c005608018b9000950812a080038b229f2c802a0800d0f5adc68800e0802273055b34802e08030bf00e6d0809008012af09393080fc080008b080028701fc99012c019c8000c0080002b0cb100823a166a4c003c2095bc0008081def3000154801804c204001808000c507ed0c801e16e71800a60428ac005608015370875508316080016708001f300a08d002c0803091031034803c17fe0c009455cc2c0056080028700646080060800185011eb4802406ee4c002a217498005a08011ef002f8c8010080240500db3c80206713bc003c080044900c8b4805e22305000060ebb5400800815a5b002324811e08006cd0051a8810208ecfe100002481a6156ed8001c0807f150068a080060800a3d002cac802c,
  0x8000d308001c1015a8100621d98f400640800239015c0c801e02d078005a080002f0ecd9c80120801e0b056760801a3266740040109d9400201497a4001289141800060f2714011415557c010c08027a700153c857009b604001e08006a304b960801408116dd001dd88040080ae590013c8800e01f8f400061c90f0000608eabc00640393b4001406791c0022080ffc7000390801808002690233a0803808005cb02575080300800be90060d080240803277004cd88018169a3800240832575000470821c03c6f80168081da6d0002d88010057d68000e0801d9500095c800c0800e5701a144803a0809007010d40802a0800161012534800c08c82310000548102270e70006e0383ec00ea393da00100080b62f000960813a1900ac02400a4aec000411279400180d9c2c000e3e04f8003c0dada00028080033701e1b08012,
  0x808ebd0101f880520abb29b00000c80380807fb500a79c80400806d990038648024080052906a0ec805046d024003608034c9005680806a0432fc01320347e80134153860006c080139f025aa880040c00000008080045d2599d08024081f85f000958803c08068ff0002b080240800f07001fa882e208059750004b483161a8458003c08036cd003d8080563649dc004c0800fb300168c80089aa3d400280807dad00183c802608013930c9b30803c1302b8008261614c002a080009d025140810a080eb0700219480c008208850008fc8064231fcc000e2d18b800100800d550df54880260a497400ea02ae4800ac033ab0001808005ad07ae80805a04e24c001408e48c00a2080036d0b96e0804e08e04c00dc2c8554003c0814435000a4480a2080001d6d47f080801c76b001e608003cb24f81481981e535401000806d0d0009b4800c08017bf071fac80de,
  0x343200120080052704f92080fe0a333c006a024270002008000492c12b0c12a08029e3000a1480d408007610b27bc800603b2e80048080136d016378809608004cd2f5bd480700800d0318803480244a0ae401aa080254309d1d0816e08004a30151bc80086f1ce4000cae7c0c0076658020000208020c301c5ac8012080286700d61880240808df7006c508024846c2800287d96280002080c8e70007ac809c6b225c006613b73000d204892c008e111090004808014d5002a00805008000e567ada0801e83c5dc00100d562400e008000b502a8a4801e0a77561000008802e080017b01647c808a08004cd070db88014d0ee50001e0802849005b8480b4467a8c004c04098c047a080013307e54080020815dd90000bc8010052824000e021a00008a046384000c0a8a64002e9a9c98013a0912e23000034803a0800b3f0026708014,
  0x8002dd758f3080641df868000c10000c50346b08006922f5c004a08000d347ff30805a5a8e3c00d608005ab059bb086541d15b8021691aacc004e08011a7007440800208048e50009bc8048080310300527c800a08150fd0000d880140835b1b0000b0800603410c001e8969f8003604d00c000408638c300005480a4b55df4001e16ef10001e08006bb01e904801c08002cf0125ac802004f6e4008e08007cd01aca0801a06bd14000a08004a900a758800208031390165dc802a29aec0003c03de58001222daf4000a1d46f0002a080c0d70022a48032080028d3a44c8804c4e354000a2080002f13cfd481a40800e5914e41c8092082fa830000b0800408150b50011e88050080040f21e10880cab736cc02f6080059300f6f8800c05a31000063e84ec001e04fbc8003c08002238167d0801c09797cd0000188020427e0800340811e6f003e108168,
  0xad2254000e0769f000ba0fb5fc000c080060d0274fc807c020cdc0504021eac00cc081ce190008c48008081a56900008c8034054684012802eef40072088dd690000e0806025d1200004080848300a7e880c0082fd970004f8815c4253a0003826bbd00006072bec0054080169300122c802a0729e8001213708c0022080991f00030080320808d37003a6480166b1b70001a03541c0030080018501904c8088080001f080002908b1ad001a020968002a084173b0000448580d11dd4000e0b5669f000008804ebb32c400460803e65017a00806051a14000320800443012e3c80607ef1fc007e0804e05000aa0805402441800c6080709100025c804e0803eb903c910804624999c0002081b6a90002c080240885b3b0000b8808e1e2184001e080024b05622080f0080a469006cc0802008000c7015800800a2372dc0060080078d00246c800e,
  0x8e148005a02f0e4006c191e2401260819acf0003d0802808020770d776080140800737007568802a080401b000cec802e08001e70223f8808053af08003615a54401860802e3300b230803008001eb0433f080280800287c29ca08054080c99700013880ba08023290b1c2481b041793c02b409c9a4008802c13c00d205ee4800320800ad900a7e4802218102000321897f4000a0f25680072a7d7d4000208003ad07b9808004022f0800800800ed1002a9880c472a71002b408035bf0021988004040680002408000a39a5d08804a02c00c00120498800024081d41f00032880fcb70ac000580800ce50129908338080014b0800223011aa101fc01afb8001e080a463003804809001986c000e080035b0171d08022081f0670011f480806ddddc000c0808d9100038c80120800f4d03ccd08034080220300112880241b43800002096a9a50000148058,
  0x5fbf680008080224b000bc8800a080758901022480562ea1880024080e6b7001a9083ea08018d904e22480060801aa7009ef0809a08001670c31bc802008011d1001fe480100807a27000564800e08259d3001100805e0801a7b0113f480720802881021ae0804408004190295b8806c0800d2b003a0080b843f47000300800503a11b70813e08000c7cd14fc80602105c400920800fd30fec90810caaf268006e0804357000964805a2fde48003c08035e70463f0801005283001500801327001590813e08001c90800287051f6d00c8a7695405500803bad00629480186674040050080de0b0004fc80780824bf50000bc8006129458002237823400620879b0002a080279b04b7fc80340aa82c0012050070006c08016f7005d4880a20802a1d00552c8008080c0b300143c80280a8174000e69bf98004e42dd3c000609f227b0000108024081563d0031788012080034700f8ec80420802d1d0012a0800c,
  0x80268f0257d4800608049e7001f2880064c381c003001d21c002404b14c004608000430799f8800e080521b005504807e08001c9017b00806c3c95f80012080010d080037301dac5004e043ad8000a354534003e080006b308248808203690c001408011ef007d148036080036d37414080584969500050074830010c080229d0abc4883ba5f16fc02060b306802c4c5e130005201a3dc00120800611008d188090080af13003d38800e08002952f1ac480060802e9d0162408018080051b004a3080060811ef30000d480100800115080015d10d2a500c20801445010120801e05c7bc001c0800061080013d3a853500660800a3901896080082db8f000488fdb000030083e0770003a080a038dde0000608212db0011dc811408002c500993c80800803f5f01a4ec8106029b2002b2080183526379c827212c84800721000059368dc48010080d8d7000474800c48180c0042081aeb50018188048,
  0x19d1400240801c8d013024801e08050ef00935880901d9b4800760802359009a5c80505b2094002a0825b7d0000e880463e600400c806a5bc070808006d90322f480e40814a4f002f24803a08002f551e280801204b414000608003fb17c1f0803008045a301f350802a264984012c8c3a2400323ba7a0001c08029f3000a38801a066874001e0800125027758800601e484000408cb753000054800c08107ef0015cc8008080364f00127480280db3240042088de8001a08005fb00c3dc806408201670001a4800c18d194002425206c002408000e524869480a45aa96400040802c57002afc80060901d3d000018803e080588d00049c8022083b0d5000048800e0807ca3000fd480dc4b6894011a9ba96000b68bac9c002802244c003c0800af1054a8c834e01b9300360080509f00e4308132870e1c000c020094007201cb300086,
  0x73438006601ced40024031ebc00a239008001e00839d61000140815c0731380114081eb750007a080220ab95400a408a322900005c80c40804bd900dd9480f6081fc09000120804e08016e1000a2c8014279f7c004e08004fd0ca580801c344ad800140b58a0002408004a3375c988036081b42b00038c804003c444015c080085104b38480c00802a4f0831b48066c73608006c0dc950005a08005bf004014808c100004f14a05c800c06bbcc0022417528012e08001f70270ec801c0801073293ba4843804538400147f0c6400360804df90185f0802e080026960a44c8050080161900211c809a25086000200868f930000e080600371e000305b91c0007809d544700001080160c786c002a49317000082443c0001cc05478001aa32d3c000601e1b8004808056e70020d880120806c7300ee3480308a886c0024,
  0x8006d90032dc8036130260004403a828006a069d4400de025ff8000208bd51b0000348070029fdc003007601400c608001330129a880120ef274001a081c6750000e0809008042d3038780801603780c00aa0800427ad3900800c0800445080059f008039002e09ce1c000203180800360812565001b148046080076d0bddb080c20401d400d208021d70013e88018080202d0e04088100044f28007208012b501724482240800e1d03479c8016081609f000420803010000131a5680800e0800a9927baf482b0041f04032a477150003e08736370001ac802e080004908001f703e8c9000212ad6c006a08092d7007b008014080026551a958806408049550174f080920805ced0024ac802406c9bc000a080534700069080120800fbb267b9480680ea7b4003008006fd00240480120a4d98d00000880287218780054080004f0800407105a2101c818a9b0001e33213c002a0348000014,
  0x5d1b7c003c1b9e9c0012080130d0034a8802202c8a4000e3c12b8004008011a70f35b8803c08004431718708024084a7070000d8809c195810000e0be9dc000c080253d025c24803008113890006ec801002def400680800b5700263c804607c9e0001408028db059ab88016024fcc00c608170d5000180802a08112250012fc80f801efbc00180800e8f013dcc81e014a3dc00fa4fc098015e36000400fa0a3ab800f62510c402f401c11c008a080019100cb4080300802467023820802008002ef4cdc20800c09e9043000008801e1c388c002e90993000020313b4008a08165290025588052065394000808000c502cd1c823e037818029a08001eb06b1fc8008080022d00b794804608047890021d8800e09261400f0080051b1350bc8042080207700a2b88006080f5fb000224801c23999400ce0d6958029a2aceec013c,
  0x18d8a80050080047f03d358800a048a74003c0800ffb0729e4807e0800151119c7080540800d0112a8d880504c6978001c1134900008080017f0d3d6080dc7843f800200c5018004e063d9401c21d733801840b97c00188080007f0699108070148530003c08023dd03421880060800943002acc8014d29e2c00540804fff013c8480e4080341b021a3480e40807e790005fc8022b41818007408051170004408250027ba00068063e9000282d4c80002c3bcc780022080649300735c802408063c1000d8c800609ba90001808003fb0446a0804a087f8a90000ec803a2a1188005412fff0004a08015250045d480ac081bc9b0001a4806c080df730003b4800e0803c43006410828c0804945008bf883420826dcb00006c8086171db8000a044e14007a0800bdd0026608036020a04000a8cfa60007e08052c00b008bce5b00008c81b0,
  0xbb0d8006008026050a38688052090cef70000248104092924500002c8154080227500bb5c804202343000425d37bc00063bb8c0001e02b94400f00800c0b001734806c0808df70028ec8068083fd1f00004c801c17e13401860803daf01fba880c601f35c016a0800ae5017458814408007450af1f0801e08001f31915648006080021d01c6d88064080044f0120c0806e0802173006b6c80b80fb3340050080a2af0001e480060800c950159c8802a0813b950010348288027fc400fc080035901199c8034804804001e08012cd10c008803201e3a400580dbe640026101be80064029d60006608021b5047c4c800608778bb000048803c01a2b000660aec54012e080101f44466880244ac2a000600800d3f00886080220468cc010e08001610285c0804885197001e00806fb5001b308170080a5df001d9080a2329bb4003a5c1558003e0b930c0022,
  0x3bcb400760800b2d283f38803060d8a800120800f25079344802a08001bb10a13080180804cf1000c60806205874402262d5610004210f2e401fa080040f035d3881b60800be9003ddc801008000f105cd248066080002f08000470d9801009008051f50070e0823a0804e670005f4802408000976ed78c801e31828800540750c00018440670003277539c00420882183000158803601ea7c00240253cc001e086b8e50000388006098e44d00001480223d7ce8004e080015d00ecdc801a0811221001258800a0800047080004f3ce82d005a7a5950003e0800ddb002224808408051b9032684801c08013d90c5b5c81ca08007e106c800838e0800cb30055a4802008001250320b4801e05831802880800eed0022a88006025f84003a0800c6100418880061a35440032051fe8006a0901ab50000248072712ad0000c90af38001e295464009e05cba00060063320003c,
  0x8001b700e4108028063c6000141b04880084782530011a080c65900061c829a0800bfb00a8c880ac0803cbf00c030804408ae5d700003880280297a80092a9a03c004e1a0be800760779ac00960800c310189c080300c34e00020285fa00058129db0001405b168002208001cf6144fc80483096e4004ab7ad20001608003f1003f84804e080098f4dbc688096080096b001efc80200803bad004dbc8076080010705c4c0812c080a4cb0013c8801e0803d7b0152c480185dd1ac0042155868020c3c3ee0036401c7280018469878000e080359b01c1a4800c0940db90000148048080058f1317dc80520800617036f00809091752000b4080197900130880900344e8018261453c00240800af35fb46c8060080267b000ab4808409af94000a08086f5004350803c7b3528000208003ad00db2c80300802a8b003ea48070080080500afd48050,
  0x49e44003a200a9000b4080777100022880500800f310497d8802e08285530007a4804e086277f000030801e203bd4001a080023b02ba80807c97c968004408000a308000f10e7e01003a08010f100534c800c080b0050032dc808c81bf8c00f008002f573382c82ac0801ebb00297482880801aad038e9482f4130304000c080b7a900026c80580803e23033954801808022f7000a5c800ccf0da4001812de24004808003d101c7648032095237d00002880040a77f000247ea33800020800d3d087f7c802e0804e0500d338805c080041903593080b208135c50006e4824808059210020148034085224003c080166d266184801408042f100043c80184692dc0028080826100867c800606ea48001e19d094006c080beb100078c8210089398300003c80fc05874c00660800af10cc2d0823a080085f004d7c8050050a1c00240801f0f000fdc803a1a6c40007a02399c003a0800af30555a88014,
  0xb6f41400a008002cf0b09f48006080392f015d98825406f50000640803d1b028a588038126268003a0802659006cb480860f0818017208017f50124a4806e353be80030c341c8002216f08c00720800cf126a300809c0805ed90014e881e8080067f008768819208008db002c5c800602e2e8010808002570eda18804c59f2e000081efa90003408626800bc053ab0006608b79b5000014800a0867c2b0000f08044080917b000b988028036c780024080a27900033080901d0250004a0800bc322ce7480420800f4f0017a8811208b89c01229a7690001c0804b6d007ff880360801c8b00161480120800115080017f174ac90044096640003011e3a000543a62980118447018032c080195b003e508268080ba79005fa08018080b8c10084f0803608602db0000548014080be210016b481aaac75b80082080794b0032ac80440802e5b02cb6c801e0800239007400804e,
  0x80157d16d3e8875803b0d8005eb5542c0014024e6c006c0801cf30011a4801e0800e21001a00800608037a9004f7c804c230454001a0860a49000118801208a2a07000044800608016af0234f8801008007790260e8800801bc08000c052df0000c036658001e0802fe703431c804e254cc00022099681300000c814a0800a21010308809e0a8154002805945400061337d000844af5380014080021d0082a0800a08121730001a4804a080af4f001cd8823889fcb800660803eef0068948026080b6ed0046d080280800095cfae608104081cb73000248803405b230002613f1cc005833e0dc00628bea9002d00810453002110818c080007103cba880f621163c0064080728f00021c803e8e6a1800640e36400006030c6c002a0802cff0023a0803c0800017340f08802008407e7000038802e15869400063c33c0000608006c5011e2c8020,
  0x2bc8a4000c0807a9b000254802208057610005888042082e32d00005480ae080003d080010f1e1f09000c0a70d0003e03751c000a10000294197008042080d387000dbc8054080726700141c801208005933815d080120bf3dc005008001fd1cfe04803409890400c8080394d012944812a031da003f27483cc02ee0769a0002e03153c001e13e498005a0801b6b017fc48024282f6c004e0cf6900054080266f00cb5880082dd048002a0805e31000efc803ad28250001808059bd013500801a080011ba88c5c80768dff6000320802275000dcc80160801319049c50800c080008b091008807a0801cb7140c8c80060806d61005b188084081187f003650804c0802ccf000eb8807a22d774010c1a703c0072ab9888007e0d56e4002a100006708000b303af990032491254000a08009ad0c576080d208008ad0ff474802a096468900001880f82b64980016080051b01cca48012,
  0x517f2c00ce15dd78002408006bb00b2a0806a1915a4009e22aed0007c0804db3007d588006c70cbc020c08013190745fc80e2080007f0800335028711000e0805bb10009bc802a080001f08000530b9481003c323c9800640850f3b0000c080bc2432a80064080063d002a00802a1db05c003c080020908d60c801a01db000214082a2ad0001c882887eb508002006954800462cc79c00207d0374001208352df0002188006d483c404bc0867fb7000064800c03ab2c0034081135700018c80ba0800b2d02ac608048d48650004208038050010bc802c3d634c003408015c523901c8056080031310bb208058150d5000a2081dc6b001464800c08248270000e4803e083e70d0005188004082bf6d000330803608061b5003e34804e0803a63001428803008001cd264fd88056080151100115c80ae080b11f0003e08126080013d116dec83ae1c90480004629bb000380d3a80004e,
  0x644f8c019c05f45400e422f98c02883ebdf403de08021f500aaa08030080069d2a87c0801a0803481000ae4801808011fb0fb4f480221484b8001a094d5c0010081e73100084c80320800b0304e0a0805e08005ad522a4480ea08001eb1e2cd08042055d04000299bc18000ca1f2f0001e14f1bc000687c668000408007ed0031e0804408042b5003458800c0800fef00574080060803d3f000cac801804d3ec004e5f7788008a185e9c001826a044002a0800bfb00b83080123bf6fc000609b08e700002080840800fb500c78880d608227cf00026481800b91e4003208009eb0027f880540d286000302cdd000036080059901be44800410d54400f008001990185f4807e7df9d00038087ef890001408034080dc39000288801a815aa40042080349d00176080365116c400d20800065080026b049851020e0b50bc01826d7f900016,
  0x9735400100800fd301ab8c804a0841ba5000098800a08000ad09fe6480840831cc900099c80262762b0000c08005c9004fd8808e0813540020080280d0b49ac80280801231007b5480c208002950cf218835e0807a930008ac805c08003b370a0fc801c07df640030024ccc00060807e79007950807e0800cc70139d482c00800c5b0cf6f480d0080098f2f5bb480bc4d1e44017a08015b50120688006ce4ddc002851a92c010a080263b0c488880220802051142c14803208009ad01d2d0801201e5a4006c08000c508cec4800408016130064ec801e0540300036aec06c002405c00400781885a4001408018430037348082a277a0010808004451a9fd0802008003590395308028791d00006e091c6c0028080015b080023902ae7d002c02f0d4007608001cf024690802408064c90069a88056082ff650001b480be0800f7f1495e080388a9e9000122c570c0088080187700d4048008,
  0x3d9bf0001a08000650baf14809a0805c89002958802a08001510a1b4480180803565002cac8024080e35700030c800c06636c01160800c772dba68803a0802d1d017d848024025a040252080063d012ee8818808006d301925880a86d6a68009c080bb610004a0804020e3e0000206d57400220804e370031f8803647c6f4003e0825500034080036d2a1578805c08009a910a3f0804c0800c8303a18880d2084b6bb00030c83aa08018b900a1c08070153f6000361e04bc0008080b131000a54804e08001f336c15880223de24c000e5bd66800484721d80076b2c6d400c02265b40002080156b009238804608208e50000cc827e0267a00004080017b00c678801a080016f0154b48012080b50d00218080f6188e3400541b211c001e0abcd0002e2a311401bc28b59403fe4a5ba0005ea4d9b4000812007c0006080020900fc98801e,
  0x15aa5400ca08001d313011080f074d1b001640814f45001a98834e0807ef100bc54813e041930001e300b540042094130d0000108046022b0c00480800de700567c801e080f373000348801e0b27dc001801b30c00060800257005fa0803e32672c0016080645d025d588060080001d12a368801808003717bf1f880e40802c39014d0081520804f7501023481ba1b35880060080472f003b28805408001df127380802008018d9000c40803008020b90026e080240800427016768801808122d1002018805806baa8004a080bd190009348028080044903bb74803c061f2c00240f873c01760817a4f0004588396081f9090002fc8006bb3630000a171aa400325e4f38007c08014a1018780802a08001c9008c4c819a0822bf7000148822e3ebd9c006008005bfc448dc807204d428003c0b6c8000460848f4100006c80080a8c6400be22c6f8002a14ccdc0042,
  0x8000d301b180809e080167504e154800a026a9002f00800f6b0013f081901294b002ac066ca8001a04e464006a08080a5006db0803c080001d0d64e8800e08021c706acc480180802dc70068cc805e080040f008a30801a1491740006b00d50000a080006b08000ad141685000808015971116ac807e08266210004d0802e94c50c000608507d70000788090080103d000f188054400bc0001a326e94010809e44c00063a9ff0008a0f43dc007608018550011d0805c0c82b80096810d3c012a08062170037c8819a03c35c02fa313ab0002e03f39c002a040ce000020a716400c001ebd40370092a61b00000c802611b0d0002a03ac0c001cab681c0006082b3570001988020c55eb8004008001f7009168804a080046900716c800a2b6d70001e08043690062f480482bc3d4000c08024cb0426b4802407c2e40020,
  0x360b800ba08176ad000d3480543412c4047a028e8800fc064e70005808009f721c78080181937d0004e081d8bd00156c80085c2ccc000a1800007cf54908012080153d0cf294800c12f1740044493124005e0802479003e708020080599f0088f08004080004908000c10c883900240801d1b06a980806808096ef0008908010080017f306810804a01a8dc039c08001e70e22c4801e095cc8001608001af080db480060ca8f0004a3c2344009a08dd6800783dfc0800180800fb50292f8805a0f2fdc0002048a70014e0808233000354816e08011ef06aed880420800407043d64802c1317f400ae08010f3001000801608012df00210c80982d755c018408002f5741c9c802a5ca49800380801cb70014188016028b54001e0808ddf0004b0804e0800455086514802c162974000c0a1ca4000a080275f005a30806e081032b00128c804208057a9000f5080b8,
  0x50ce402d0082e89500042483e80323ac0068083256700004c80120813735000698801c0800bc30a1400804e83bd04003c080163901686c80aa0802e3300ddf8803611e4cc001008011f503264c801a0800b990513f88042449f440064170a8400183c0bc4003601b9f0003c0801c2700367880900802ae30090a880bc0800053080017b0f71210076090cfc00a4080198103876480462188200024089ba1f00001880240801d990028b08062083c8b900016c813e1d5f1003c008004d596e290802208011fb3bb0bc80060ccd80000c082dac90001f8803034b9a8000c634a1001140845a0f0000a8801408005170e68a08024c4b868002e1ffaf40002080035fa0d7388006085b340010080195b112404815004d6ac00c2082cfcf0007888234182240004691e324004208005a700369080f6173f7c001208008f9005a60804a46b88400280809a1b0076448002,
  0x800043042708809c08120e900069081e208002770800305006fed00ca09878d100001882fc082a985000ce080423ca5f400400830c110002648156159690000c024df8000c081ec310001808024085878300007880200a7ef7b000008802408003b300fbf080420803f37006c6480461a57a0004a0801669225dc48016080002907026080d4a48f8800100259f80098335798000c06f2b0006a0800cc7006624855408093950014bc801e097be8000a08005a700299481aac09f30001a0800a3117a7548058096da40006080cb35001440802c861f080052082b6e100018c802c52f4b40052080010d00eda88138081e9670008888006080035903bf6480060855c7f000240800e080006508000a704087d0010088a743000054809e55d588001e17e1e4004e080a2070002308052080063d091e84804e1778700032080003b29776480120801b550521c8800a080c13700843c80bad41c600014bce028016e,
  0xb1dbc00180814b4900225c806008cb513000024800e0800af101d5f080248814c800a606012c001e080028100d080801e9933fc0032080be070006208096020f7401f008029d50d59e480cc6334d400cc06030c0054086ce390000848002080147101ed18801801dd68002802caa8007208000c1080011b1bbb5d006c080047f1b92348068080035b03e54c80220800b8d008088811c24ae10004c13df88004a080051107e1f4835e0800e270024d880080a7631900000880c609b6a4001e11a17000a203662c01140507ec034c7626fc0014b69d5c0046080a8e5000858803c084954f00018080080a31b0000a08077d50047f4808c07ef040130125ff4003c0816b9b0006fc803008001b701c11c8008080092f40fdbc808408010e7000fd480100800ce3026bbc8002080157f00541080309466d0007c340488002092be98000a0549cc001e,
  0x758700042a638e40018080061f1f87bc801e08057af003d80800808035bf015bf08046b6b17c001208001b1009240803008289d5000060803c0800b89083028800608002e315a9bc808a08023290985988012080011b12f00c803c0cb73c00320197a8001e08c653500008c800a08370670002588068080027738c4b88004032a60003ca2c708001e5af894006652f2600090080f03500090080240800067069348816223a72c009c062afc0044080085303480481ba053340011a71bb84002a086254f0000a883b684fed4001c08d2ed700006c80120753f00026080e38300142c80480f2a44001c08005fb1a07e4800e023fc0006c52a0f8005408f44000760a4d85900000c80260800757062cc880543a97e0002e3d827c002a02d81000080800de70073a080d608012710b838c810a080025f0800641007ee1018601a8c401c07b8a24003c,
  0x8059f300370c80d006b97c00201216e400a2a062b8000a0803aa9000b1c80260801ef70057e8802e0800f59041724803e0801ce1115d5080669f88ac02fa08018c7000bb08006080132d000eec8022081f9f90000c0806206d4b40114080095500239c810e082d701000068805a08002ef006ea481e408007450673ec81a00802359001744804612f810007a4bfe74004608032f90773d080120c6954008408000fb01be7c8032080031d752060800402d0480024151ad0002c02a3e8006a08001370bcfac800e08001df00c2788010080dcd300016880180800049080052f0724090030080010d57841880441a7a70003a0c638400b65b1210001637aa9c00120afaa00020571b2003a855517001b00284b0001608054df00870c806c08060bf0006cc803c06b09401520553d000a210839400180800e0900145c80d20695a8001808007b57a8eb8804c,
  0x826f8000c3df4a0001e01c6ec006c08009a306f8ac807a08018eb00962883520465b401ca0da86000040803841000858803202bacc0046080037702c02880020abd7c003a19df10003008002658e7d308032080298301884480286d1244004a2c96a8002e080a98500021c804a08019c719c9a88060080349700660880720800fa701d3cc8010080fb9300029483c8080164f01169c804cc3e9f40008080cdd90004cc80061e54d0002208118fd0001148048080359b00867c80300802ec300114c8096080a0f100027080122ce23c001404036c004e247a1800a036889803d8357c4800662ff85c006294c3a800663335cc004c2d8c64004e082bf2100088880021ed55c00164dd6d800561aaae400a0080102b0d830c800e029e70006c0802d0702e018803002b1f80018b93678001c08079690002d08002,
  0x1aaa280138080507101c92881a46fc190003602c044000a07bd50002411bc0800a4080169f0104c08010080064d3b2aa080125fbe54003c080013701314c80149b247400160805d650034b08006acfa9400260800ed1006c68802803550800cc03c450005c0825037000418815008072e30023c880a00800c950042188072080397900e42480263578d8008213c49403320800d8b008840800c2c55c8004c080195b010e90805408e2f67000018803808027350071a88016081afe30000b4801e080f7430000f0800808000c11d2780804c078c48003047d4f8010a081e9230000ac82ac6fc25c006a082dcb500058880660801693006aa480260800d790152f080180b6600004202ac44000c08068e1018fc48022080130d0824a080c208021dd044c2c804602d6f002ae0803635008314801e042ea8001c0abb40006e080026901b0f480d80a3c1c00be,
  0x8000b3080015b04dcc501b0080317f01a7e484fe03a548000808004557cc5388028080d24700040880920800b034593ac80601f228c0004080014b042c9c80600800d8d00d58480620801b6b00a178800a080144533a9bc803c0801343000cfc8038080eee100166480d203e7b800401ae27800140800bdd310c008018080b141009a7080d8096b10d000020800c0801c19000cf880b40805a770008208018080766f00d9f0806012c3700034080ceb70010c880f626cff400ec080009d08004ff02eb35003a08029230026108288884a000044080ba550001a8819e082a45d00011c804e0bc02002ec08114d30003d880060801d69004adc8036080224b00165080900802e7f00cab080320c9044002e137bb00018082464d0000c0806208000c7015f2c803a080001d386cb8802a08000c1034cec801408355f30004c480045bd904000e0805c29000f5880840f0be0002810b030003607ac6400aa081f03700149081fe0805585004c9482a6,
  0x8018350b4a6880ae01d124025299df3800740800773016dc08066080c9e300058c8054080521f0028e4806a080097769949880123bf5d4001a61a960003008005110f1dc0800c05049800b832df180020180000dc3f0c8c004080545301bf90800e080031300e78c80060817fdd0029f8803c13abd0004e08111290001ac801c5115e40026080002507865080541234e80012082481d000154843c040044020608069b301f0a0800a086903b000024805c080269b0018d4802e0819211000618802c0809397000260813c0800a13004b78803058dda800a20801bc50101948002082801f000340803a43a01c000e08002e703ca9080300815f00048479cc00064080090500463880364b34a400ec0363640022105b700038080004708001e703cb810018082728d0000b0801e74c1ac000c04351c0064080081504ac04802a03ae60002004dea000a64e159c00f0,
  0x26c94001a0801181005bd88004db8d30000608031a902070c80200d08a40090080902500b6548022080015109528080320802b6905c35c800420235c00b048eb6400ba628c40005e0590ac001eb5384800740802dc70108208042080159b005b548048084022900034c806c080206909f6dc835a251e40017401970802dc0800a9f0b0420801c080a5c100a0c8800c08007550076b080060bc8bc0054080452b005e14800c08011f542e4cc801e0800fbb010c3880140824433000a60800608113ab0000dc801c080025900a524802a2fe8d8000c082aa3d000150806c0b6c88001e08009890026ac803008002c564467c80b601e9b0001604dc1c00660800fa300d2d880242229f000fe080eeab0001948010020b5c00200802fcf011c2c801c0800a97695b2c80140800b8d25a044804e0ef2880064080139f00117081bc45e6b8036c08625af00006080180345f00084,
  0xbf37000006080012514be3c800c08039eb02e4ac800208002ef02a33880400801e170013088006081714d00018c80e008003ad05b03483062c4b80028808003010243b080188bc0c0021c080033d19940880c405d48000da18a06c002e4f9cb0003608050b701d4e4800e1274c80010b399e8007e0a8abc0018afd694001e080007f08002ef0542a1002008000e9247520800c51df4800481b13a80028080fa9d0023e880120800b9b151b2480a8787ecc003220e810009a02412c00620818e1d0002d8800c080031d02eac08022080103d016734809c80dccc01f2080141b05eaa0807e0801b7f06d5e486c608009436e590880060ea864001e696210001a08001fd026c54805e080058f010920803808a3a0300007080540804a8f000f888028080160f05ec08803608002770698f48026080045501bd008012cc1c64002e080010d04a2808044080207d002908803c08001eb086980800a,
  0x8ad5a8007405807000a008006dfaa253080080837ca5000080805e080007f02a624808408020a100cd74812c349524024c08000ef64f83c82e409d054004635df4800a239f8f4000808cd80d00002c801c789d44002c20472400288e1c1c01ca06a9d0009c083b5b1000058801e08004eb0c044c800c06796c005815a97400180801ca5064f74808c9c817400100800b2304df648060080094900678c8012080059305a738802a080f5830001d480142544d4007208d8c3b0000388064080269b083a0080d40a08980054cc1b700042081ee17000a64807008024a10888fc8080783bec07241a2af4008615a628003a08132eb001c5c8020080262700092c80121e06e0000a02cc7c0030089e84300009c802a242688002005a5a8002a1efbec00d0081b433002064809608023a70021788098080205f000d788036080e6570019fc802e,
  0x8134bf00135c80020a1608007c100000d738000808c0806c83000ff8801c08001cd015150801e31efe4002a0801b91005520803205d09400e20803143007d28809e0805e69012c7c81302950bc0084080078b00234c80f602956802fa080061f01cf14838a082b9510002a0805608831ef0000bc8010080210d03e9f4803e7b0898001e57d80400163496b00050021af00018080166d1fa42080160800f6b08a17480180459cc00440802a1d0192648012080146b00c5a8805a08004a30068ec803a63c870001a32482400541d599c02321736d000c63d4bec000202ba20001e551284008a080316100ba508016080a1c50069b4805008054a900f26c80760803929003ee8833e01ac2c001808015f7039d7c8006982c6000280544b00020083e88100005080361bc05c006402acfc003802ddfc002a046af800660801a510202dc800a,
  0x8a0bcb0000a88044090730000c0640480030080405d0088a8801e080042d04b48480e209f9d80018080012524148885e22f02bc007e199518004a08006410928ac803c01ea9400720768e8001c080e2790005a080081fcc9000900808af1000a30802a0d610c0006844db0002a08001f3013514801c080025f019e24802c08047fb000c148054080082301082c80100800f7f014db480500803b2d000d6480be08004450053888008428e5800163a4844000e5618900060c2c890005e5d5d9c00900445ec00140802ff50004dc80340875eff000024800e0802c2f089ba880b408014e701b5c080361a0e340048080017f0800265014b35002402c9d4001e080f75100604080340800a8b0042d881700800377c6cb18831623c2ec038c08006fd04686480520817bcf000a508032080017b12c60480120801f1b001378801e080595d00226c8004099d19100000c8020088e6fd0000348004,
  0x8009c73ec88080120813f610017dc8038096c2c0028080048b04ec2481f41818dc001c080b327000e1c807a07e59800400800463026a18803808221db0000b8801e08025810023d4801827affc00b428e8fc00882f181c00ba12f8400098082db230002f080480806c29004280805a1270e4003c0225dc002e080013908001a30644890030080045570a0b880780819f5b001308801a02449400e4080093500766c8052080063d0083e8801a33c8a400400814e7300045c8008080148d00553481d408000fb08001af046eed009a2025180170806618001c0801f970078f0819a08086c50002bc81920800abd058388813cafb480017448d6680068080050b007d4880100801d6901d9e8803002d468000208007cd022d448082031ec0000808153d100025081540fc2e8004204ca1c00140d732c005408952f100007481d80826e75000ec4809018000135e34c4c062080102b0018e08034,
  0x800a7f131c9080f406730801040b114000b4061bb8002e080033552242c807407cc04000a08002ef2af30080120800a1f0731ac8006b556f0001e23aabc009e0805bf1021038800c1b40c0006a083d24100003c805a4e6b2800980c93c801145b8da0025008000e54464c08014080068506f928819015fb5800020f9b74030c0800b15003c7480580844d0100021c802a0814a95003618804e0474b4004e0c7320001a0801d7b000c7c803a080033b02b48880ec23542000100809ef9000180801a05404c005208004e1044dd8808c080204d076a5080fa08070ff0007148060080c8db0003248002080092506efc88072080045d0141ac80280803103009f6c804a0706100010080132d001bf0800e0800e213c910480de8e8118022e079afc00fc08a4c7100008c823a08044ab009f1080be0824daf00012c8156080d7cb001188810e0803e7702c07c801a08bc8800ac,
  0x800f7f001db8804803c40800120803ff1000c54800c09ea93f00000c804e08007d3314c708020080013700bf30801c080b1bf000dc8808c08014b70ceaa08030080c857000280817402303801f64afb2c008c06311c003a08000170b2aa0808408052b102c688801808155d50001c880540800c737cfbc08044080040706402883b417d83001420800ac102169c804e08024430dffb080d20327cc00500808f59010bdc80060800b8904322080180800fa7007370804608d1e97000084802c0802c5703673c800a080094d5444e88012092048b00003c808408023c900b46c8024080026902811c803e0801f4b00f48881923f1bbc013e0dcd48001c0823d77000750801a080229d00182c807e0800059b96cc080ac08012fd031f988030086808000808e69b3000058800a08001bb029db4803808007c311672c803a08001390dfe00813e03e10c00c605530800fe0cf05c003a0800a6707c30880f00480a80122d49be401da,
  0x8001390495a8801408029690007608042ad659c000a080121f001338801e080c005002f1c80da0a12083000008800c05dd4000120801e7100bb2480909ab5540030107f0c000a95f53800660801f390ec7548078ba9ad400080800191a25864801608021a10735908008080006108000bf033681003402a70801880801fe102bec885d00891855000038801e06bd7c016e0811a2500061080100802ed30391b080b010000531676f080301d61d0000468dc480014343040000a080091d00d62c8048080000d08000bf1ed5b5001202daf800061c332c0018080476f000a74800608010790030f080605faed000060800035080010d2237c50012b523c000ba0800a3100a6ec8026d9ec80002e08358e10007a4805008006d9191c2480be0874f8002a08002ab5b6b8481ee04c8680300036ae8009c07cea0002202c73c003e1021a00120381c20002e080229f002ba48036,
  0x80157f002aa880368cbca400140616040022713610004a08000ef080013709e45d00340773f40050080064d003014807e101e180004059070006201e9f4005808007610d3be4801e070080004a08001f301c66c800a09f73800da06266c002408030a9004274802a0800653003ef8801c080431f0006308014328b08011408094b500a30080d00807a4b003960824005eda001be01ab0400be5862a8011c081237f000dd0812413daa8006c032a30007a080360701d9fc80460467d00008080006508001cf03a30100b4193208001008010b1048108802c3667a00024208d08003a0801543010524803e08007b56cee48800a5c0eec001a4498a0003a3fff9c003c080127900f44480e035336c0204083a98b000254818a611148012c080ea7100198082f405cc58013808013f92cb848801e0297fc002c080178d1fe4fc8046,
  0x80808001e0a9cd40042159eb8002c2b6340000a08086f50002ac803e080092b00523080f00841ca1000050804e080158f000afc80e208001a3009ed0805008002f501cdb080e20bc6c40068086d2cb00005c80780fb0b402620735d8036c0800199b4b3108002055e440010072f6c002c08080ad00d16c8016080091d005b38804a33715c002a0800059043ee0801e08051c102c09c8046023d4800540834c930005108024080014b08001b707a6e9006808007cd029348804e08002f91a0cec805a16100800a008001610a978881aa0800da300123c814a08188a5000120800e0800acf0df79c805208005cb58bea0802c08007cf08f34880066e3e54006c027184002a25ddb0007c8425680002080085309347c800c448fdc000c08060f50002ec801e080d17d0003588024080003508001d31a8f610012080b43d00883c804c080e56d0003e4802c08008290067dc83ee0803d1900063081be0800883106abc8046,
  0xc8814001e365748006e0325c40006826b8000be18c1bc004843196400500804d3300f38c812015769c018408115a9000a5c81c40a213400823f48000072161f9400360858db7000030830822f7200190080045504ea80800e0e85ec0006080a6ff0003388004080010d00d41080240802fed0040f88062817e94006001b94c01560849631000208802a08001a50261f4801008000b5080015112411d000603c0a800120539dc0026080023b080028303f779000c123f50003a76ce2400480b4a74001e0a27500048080319f00ea008224069f38000a05783400245847fc00960800773a1b110800e0791b4048a0806065009f0080ea5764ec003605e2c000022d9e4400d201b2780018080fb1b0004788004104ee0006e081aa37000364803c0804255020f3c8028081432100147c802a089a780108,
  0x8001bb048c88806608006c50091cc800a08030fd0214988020080013d01a58880600d68f8004808010e700eff880de0744340208032cc4009008000c70392f480c20800bb901aca8801c0811a5f0002d0806c037098003208464bd0003948022080d9f100021080560813a170009f4822608057d3004f988096087025900005483122eaaa8002c129d70005e0262a40026464c180004080003b0c7d408062080156b000d04800c11b2ac001c01c314004408005d500d444800a0800269009510806e0816f39001f54800a080001708000ad934c210026285ac4003c03a5140034029e14010e080028d332e0880a4080df67000e90800608005bf00c1ac801c08014e7008fdc80020e9ae80096429d34007217a8c8019801e3f8030a080006508000c10891fd0134080acbd00c0ac800602770000be71bb54003608041330009a8801408013f9014030800c08045ef001b58805808013f3000f488042,
  0x80251901476c801808005fb03cf84804204fbf0002c080e7df000308803c080016700d24080040800b3f001ff880e0113a8800120800871009b8c8030092534000c5ff97400300824cd70004f4801603f930006813f70000120bbde40048104f74001e08001bb01b0b0801208022850007f484980801367001d1482080803b2d0218c4805408007ed04b9b4805a080018503e3d0806e54e9ec00ee28000030800059643ae9001e08c654700003c802caa221c008ac84530001c0843c4b000258811a08214d30000fc801208002830448e08026207d340018080014b00d24c8012080c1e70008c0801c3cb3580036080009508000f1017b450236117a70003608001f700998c800a022230000c18145800500804fcf002428827c02378000a0083dfdf0003c0807201f7f4005a90b8f800120806b2300cd44814a080035500f27080a208072cb0109ec800e05ad10002208092cb0003b48062,
  0x64190000c01fbb8005201d9f4009c0808eab007b0c826a13c0c80060274518001208013190f23ac80380800a8b05d95c8034022f7400aa0801f99017cc8804603294c02666dd000001801b11000a201ca5c001e6ee5b0007c0c6dc80018086d18003e080011b024b6c80cc08018df04af148058080020b601eb481be0e6e18001008e6ced000018801e080064906744c806e0800af100199080247dd3b800400801b23002cb8800608003971722e4802cad3c2c0058080025996390c81400800f670188148012080178d002cb08052080240502df0c805004330c000c07570c0072080251303c2f08066081646b00010480220800fd90ef46080120372fc003e4366c0006a08005cb0191f4803c0804f8502f724815e08d1fef000028838832cad80024080020b135f6080b6081ad050001948106084660100004882ca0b529c00180801bd100180c8030,
  0x58eb4005a080b309004fe0800c08003f1006558806e479b24004c0800065080009513419d001208000b329295080140858eb50000988028b34828003608004b10c7a34801401dedc002a3ea550001c5872380026080006b0800185021765001208009590055b880400800139646cc8801ed4a63c002a08001df229968807e11b50c001408445690002e4800a08013eb0023a0804a0a80440022080094f074b98859c080008308000f1060671019008001b10210f0826c2d5698006408030e501da9080240805dc1000348801e045f9c0036080540d0002a0802603a06c003a08039eb010c2080020800ce30eede480060a9bd00018019720004eb9440c0034396fcc0042080169f00aa58804a0800af30016548034024f24008620b13000460800b29002844802a100003d0737d08002044be4003a081228f002418809e050efc01360809589007950820a08001a300cbac80b60400d00030,
  0x801a89029a90810412c98800ae0860c55000124847a0801f0f0134988294361a50000a0805d0b0004ec8018750e4c0006780b40001808090c1000ab0805a08009f701121480300805fd50003248014082591f0003bc802806bba4005a0844f770001b0800c0800bb901999880244276b0000e08040f702845c801c01c464001e080242900eee080a8856dd0001208000b5022494802c080098f0bee7c803c080238f0a9cdc801e08016f900b7e08052080006508002410d1a0d003809225450000148004080048b3c8a548030030f24002008059f5000fbc801e83e4a8000402eda000540825add000a0880120d8a2c00543f9804000e076010004c080028750ec98800808058030057c8803c08001250a3a30806a3f0c6c00b486ca3c0054c7560c00c8080047f16c414846c6466a4001808003ad04ba74827208004ff0743508118149b200056080015b08005ad01250d003c08000b302c0748034,
  0x916dc000603cb3800cc08009ef001640802e0800f470079bc803808000a3080026b07f51d003664590800068dae8c002a0802f29081668800a04e324000c08000b302052c80440800a67006314802e080092500b3288002080586f001b94809a9cf8a0002c0a3ee8000c245590006c080033501d34881ba411dec00500800355015a0480d008004bd007fa4802002cf740108041254004021e214011008005c0034080340f024f6c80780803469002304803e080501b01456080405321a000320800d2b004ce48048023adc00c60801349009b2082b6080051504137c81c81868dc0126037878003c400fe0009e0803cc704e19c8028b5da24000c0806da5008e2c80500ae7e4002a08004491600d8800a080031d067134802403c4ec002ad40208014690bca400660f1f40008a080ed5b004e1c800c01b09400120bfcf00070,
  0x4b146401860808eb100106880180804025007638802c03afa0000625263400a808002dd00b8548028080dc93000a4480740ee1bc002a08000f101e98880044bdb3000aa08023c900bd94800407995c00729074700134041848001c080009708db10800250ac44000c04129c00a2af9bd0004e080120d0f5b3c81ae07beb800de0800097080012506593504205f6784005c08001c101afec80708f9b74003001c404003e08000590f0c88800608010f3026a5c803a08000430e500880e60303440010083a3c00d8083a505000294805008358fd000514800c080e9510036948046080052702890880200800f6702427880960800c61006f7480360a01f00054080422300f508802e44bcbc00020808c6f0059d8801e2dd55c005208013930143b88380083b97700015880600800d0107dea8816c05c55000f6080215b021bdc80ae08251270009a8801e0803983000c9c8014,
  0x80002f0923888068080023b080025900b4390130081207900283880980804603000578808494957001200800049ce815080520805d790013a4802a0846331000228800608008cb3e4e64800203c2d8006a080df550006e482de0800f4d0036c8806608121d90006bc80900800c07049d5c805a0804d4100ab288156095e8401260802ea3000520806010e32000340881b8002408013190edf90803c01ea98000caebfa0000202c57c001cb40fb400a8026c4c00060808d01000468804e0801a5100d0bc80061840e0003c08001cf013ba8802a08007db070b0c800c09d48b900000c80de7ae8c00078265b3000ae0800eed023d54808c080432500b8b480460800151014df0802c080319f00285880280800599004668808019eb7800160806155000a5c837a080094901c0a880e208004d50b0bec800208003fb080048100514100400711c000088df07000240800b930986688070b4fe88008c062930047e,
  0x1e4c400220800115036960804208001fd48a6d4800208004c101c1f8809c0800f25135c20800c1f4758001e01ee24004003588c007e0830f230002d080b60800611376ec480820828b550002a08014199a18000a081c83d000c3c801a080181300619080640833ebd000048804808e78800f00801a03002508801801fed8000e080017b00e824803608001d30ac600806c0dee1800300803a8700087880c4080018d025d4081c80800fd3051db080020800a930e772481ea2e8318034e0801271013c74808c11cbf4002408153c002e080023902b9808002080006b025b1c80a86f6724002863c4140020445aec000608016eb0020f08040087731100003080500809413004cd0808e08034c9006aec800e0807c8b006aa88036080067f02e2a480240800d13054ddc81f8080040f017bcc80480801ac90009ac801008037d500882c8012077dc0003602fdcc009e08077c5004f8880340801e2b016bf0815c,
  0xc734e8013208000f108005d10173c500420a64a000c0130b6000060800bdd026f64807408001a3013d2c803a080177b001e48808a08005270b0e8c804e085878007ad7c1ac000c08019cf0bfe6c808408019310014bc80b20803ad500081080c81e37c000249dff480078080004f12eb8880060800bcf00725c80240801a4d00c83c808a060920003c080049d00daf880480445e8051404209001b202f1ec001806065c000a08013670014e8804208002ef16eb6480185daa7c001e08002e3027e88802a080040f3611f48002089380001e086955900010c806c0801d7514d6c4803c0800949514f64804008012af0547748036205c6801281d6d2801120800161011fdc800e0811ce90014f8801c080109101374080200800bcb003400809c0800083080013703fa790024082c671000080804608057d10004bc80a439511c006a0805e75005d78804e0800a9f9e52cc81aa01af8804da08007137b11dc80c8,
  0x8003c7646e0080800801ce1001100801601bfe400360800c83071ad8810808010a3136ae8802c0813e7d000200801ebff72c00060bb2c80112106f8c060e0801223002c18803cc51100000a08004c1004ecc801e080030500e610803c09dfd7d000018809c080002908000a335c101002c082ae5d00005880340814dcd0000c0809008004a305ca6080b420e278007a089babb00008c801204b7a0002a080019906ffa4800a541848000208025430c5dec80120881875000050808a088025d00002c802808005fb20eee48182cdfbc8001017c1180048080363b003bb8800212bb6c001cb55f24004e11d9600002142acc001e021be000a8042950012a08002d78ef34483cca8e97c02c6081cc31000a28803608054eb00214c804e0440300024080091d02de98805e0800c610169d4808010c714002208aaa2b00004880420802ae301f89c8008025124007e30aa7800b8,
  0x5e5c000060806439000564800e076e9800360805f11000c2c80400a3d93b00000c8062083d88001e0db22c00e40258c4043c0800b15004c448122080050901a378802817569800147cbc70002e0800469abd14c807a9f2ea00036080c3830001dc800a3bb7a00038045b5000182689c0000606ce6c00045e3ee4001a080033502f828805808062270025c8801a0800de7004a8c83b203c6900102b6df6c00560803b39000880804e080024b4a2a6c801204cf40002808039b3014eb0800e043ff4002e080009503cca88014064ff0005804122002b810acd001f20802861008e8c801408005bf005314801608017c9009ca8800e08068b1000ecc800c080132701a82480520800515006660802a1000053629ba4805608002b313cae0822e09458c00d808002f90bcf1481c823c2240046083feff00034880120dc95c001e099a68000c,
  0xa1000800646ab1500002080009708000b50e10f5001e0800b29003670801208006df59ff44805808f1f9700003c80120800c617313b8803c08171b9000120802c08049e100e97880300800dab73df488030082c20f0008d8802a08002590349548016a669f8001408005cb0108a08070080098900d680801a080025f666854808a080ee730017688022083883700008480960800aab25f458805002558800581af38801f202c724030209086cb00001080720822a402680803d19000e9480d40800551ce97bc80820805d470211b080d2c0993c0014162fc40076bff7780036844cbc003808025970a7bf4803c0800277011084800a0801655001650801a12a3c4003a080258d001ae8804808009ad031a28803208007db11b15c806403d35c0014080122b00287c801008023c900db9c803e080a243003f58809c082096900007081aa080748d000ae48028a4415c0030086a75d00011482dc5963c4001208019450184b08048,
  0x8045ad00e6a88046693edc005a0800151013cc880ec080016f011300808a0800f0b008e4c8132080881b009c28801c03db90006008027530015f0805a0801c2d00096c801a9090c8006c0800043215f908070081bb81000570800e0800fa7052a2c81ec080084117bfc48046080044943deb080da0802e0100523c800c5db344018602dc08034c0c720000a4080038b0d523880040256b0003c095508007a080587b00306480780807eb9000bb4800a05f0400006080cdc00360d96c8004296c8640066a80888001a085167f000394811208001670d7ee080200803103004b20804e025a0c00240801d87004c34802235da080060284478003608095b9007674800c080536300072c80240f4e84034208026b3000f18804a21dffc00ea080058f0b7dc080883f9630000208982ed0000dc80a80807a93002834816e519100020807ad300162d45adc004a,
  0x37bb14034e0ea6200402082e12300034480060254900004bee978001a743e3400040808b0900090c80060f6540000e080045d019bdc801c08003cb0174cc8048db954c003020fc7c001e15eac000bc0800d2b7973188070080210d00ff18803008001b7026d18800c08acbeb000030803c080fe930010f880440803db5020030801e0b18b4001c32b32c000654ba90002c080002b08001250768c9001005e518001256ea4c00300400740044d20ea40010210fb400cc8c717400b017d26c009a08000f108001e70673210438082350041c0801a9300764880ca08233ab0011dc800208016cf00c0a08058080026908002ef040051003c08016690df5788008b7ce380012080c5ef004d74800c0805afd009e5c80401d3fdc001407a08400100800fbb003a5c8008176adc0054080f6eb0001ac801208079c900b4c8800408546850000c080080800a39004f30800c,
  0x800c61310b9c801e0808f150005e8803c0800dfd004a70801e378b9400120803413026490810a0689240004080069d19bc6c803c02f67c000806feb400280811791000a8c802a080b249001e488008080008906ca48807208c85c700007480060802911000938802a08783eb00004480241c480c001610000070800013b45a01405008005930c512080840802d9d001ad880a669024c00fc080565d00189c819a080531502c1a082080802c9f00537083180805f350080a080060801dd700d164800c9b3fac0050c64cc4000c08152630007cc8012080134304d8a0805e69f81c00320800f9502df808082088591f00014480780801625000b3480680dde1c015608024d700e6f0802a0804e0b000784801e0aa080008e030d14005a08000ad080059901b39100b008008e104e4d080dc08023ad020b98806c2abc4000060801e2b0736ec801e0800cbb0b3028800e2f51a400347b71f40026080013d00c71880240aa6200012,
  0x10000672048f08016080134534e5f4806221a9a000100800c11328b0080240800bfb005d4880ea0431dc0044559d8c0070064ac4002c08018fd1f03548010085765f00018c802401bd14000e080794b002de080040b6298000c080017f38658080020808119001ba4806a0800abd03ead8801808001fd41e008803caef30000088f255000940376c8020c628c30038e080074f0702e480b6080062fa06ad8818a03fedc0104081a147000134800a1d6478002a08001191638fc802697794800241e9b30001008002d70559b0802601b2a400240827c07000ea480068cc8f0005843b7e000de080058f149a9c805408007d30d446c8006082cdd30000f0805c0800af3237e388030080116f2e3df88054208e5000a6080010d01190480260bf3a800d2a6202c037e08057d10008d883e817eae800260806e33003b9c80280bab1c002a0802c690029e8802a,
  0x800a9704bdbc80f008025b10067bc802008002a100ffdc809002b6fc003c2d64fc001c080a5430092ac801e080008343b300801e6c13ec001a6210d000641932a800140804409035860807e080003b0434e48010080c893000c6c805cd0e214000a0457c80114b2eff0003604fcec00503db0ac00ba09b54e3000010843c9bd078005008000bf08003f1016c79001c0801aa7002940805a13eb4c004434c87400180801f4b00be4c827c74a67401ea0807525000798801e080103f00ca8c804214a3a8004e0f780c002a080249b001f38800e0801979000ae4802e60a9e0006008005092d4ce080120802d6101122c800e02e6a00066084bf470000bc80400803fbf000594802002330c005a080064d4380a080fc080138b0029f880dc1c77f002e4554d68001c16f71000360806be10006248230080634f0006dc807e081d4130000c88198081239d00083880b4,
  0x881c0000a2611a40020087334001e21b830003c08006ad0e4bd8801e0800f9507bf5c8120100023b058e8c8022040a2800120ac7c4000c666c24001e0813b11002b808020080215b0ad440806a08004cf01c9bc8030022df40090097e47d00000c80660800095b806e08206080019905bde48546b6d5d80102083b365000064808a024d900022081150900258c803c08044db00438c80240872ca30000548042d1d1f800726332ac000c084a7890000b4800e082149f0000b0800a080f9310007d4800e080f56b0046608018045110004604e21c00741cf30c00540800c9d911c9c801608112ed000c788042080004f080063d038f05004e89e2a8000646680c006c01ee94002408001eb0f3b1c8020080275f011f6c809a0808cb100022880365ec3d400b0070034005e080003507f1a0802a37367400128c254804100800815078c3881f65d096c0198,
  0x2e15480024080006108000c1035cf1001608010af21d77c806003918c00381016740006080010105714880302e5ed80016080a1e30013ec808c0840c0f0000dc8292080063d0268808372080243d117e348002082211b000d8880160800a39006bf480180b9a0c009c081348300048c807e0800347030048808c080011b01211080be080013d026d5480260805219004568802e080183b0028d4803008028d501277480020d05f8003a02a14400080231f4001ebc4968001e03db1c00660805d31004960800c52fe280204080001d08001cd0f1b81408a08018e5000e848036080023b0535008012080375d000604803a3c21180066225d44001208000e9a27c3880240f25b000360804fa9010d3480420811bd5000cc0808008000a305f0c08228080042d2aa750849c1af1480018080075702e1b88006095934700000c801e08244d5000fc081da080ed3d0049bc802c080006b08003df07238d00700800013636cfc802601f3580024,
  0x8015250088d4803c08634c001a0eff3800a83ad22801c8122588001808047dd000908800ab12784002478cf5400300e8e6c0048135fb4006c080013d08001c900bdfd00120800b51596dc080b608001cd011a7c803a10932000180800cf7001ad08080080dd870062b0800a70890c000c0800ef9001854807808004d505301c809608bba8003c6bb950007401af18017a03917c00040800ceb124aac805048be04002e080026500f810803c0802e79028db8801804e0d8001253b34400540b6004001a08009231728988198080074f24570880fa0a96ca700000c811c0849dc026414bda4003a080afbb00189080080800fbb3c3ac080040b13d8000e22f87c0052080020900b4788036464e1402a2082a4a3000968823a080582d000f4c802e03d668008a08148790001ec8024080649f001e6c803608003a9004350800c100001d1208e8c050,
  0x8002b3006bb480c00830bff0000dc80dc03c1a40012854a480014039640005a09e314002a08034f1060608802a080c4330002248060080064196361c805e08ec31b0000188044080067f1089208064516a080048080064900ab488038080079f009b1880ae8f035c00a208073df0149a8802e0c95f4000c08cb7430000248038081666d00181c820e0808c81010bd8809c080001751dec0818e073e2c00a6285dc800c24ab79c011886f54401ec25542c0144066234004e080002911536880600263e8005a0812fe500015c802c0802719045d4c80060800f470a4050802a048d3c001e08010af10cfc0801e0915dc003c080079d003c1480960801bef07e9a080180800e7d0b3a7080589e5c8000980a0db00010b3d3f000f25faa9c005a099e18028852bea800643c5dc0000c080195b23d858823c021fb0011201fe0c0024,
  0x302a00026081007900046483069a1c98017a080618b0006f480120800115057370802e0820c1b000324800675ebf8001ec8247c00083fc38c005208004b1095448806c20ac00005a9d78a4003208102130000e88016041ba4003009c1d4007808000e52ca78c801e0803aeb00045080020b110c005208001e708d9a8801e080103900e904802a080046300643880301123c801f4028810018c0b56d8004c080002508001eb457801403608091f1001c8c803808b7ce300001c803a12f3f000080803bd10033e080160d31f40030b40834005a782ee000b408008ad11023880aa08008ef006e1481cc0800af304ccd4803632f2e0003002b4400024080080f0757f8807e087e76f00017480440801871034394801c080c75700012c8014158204000a08001330b040080120d5dec004216558803209a2f08003a08018d1007cd4806601b348004a,
  0x12624000028251e40034080083f082404808608a1af50000e880160800827006324803e08064210021a0811a0c9463b000004801cd48b6c002408013ed00aaf4801401fd8c00360819d8700054880b208003fd0dc5b4813a0800f4305e7808042080010102e9b480280800347c3b3c4801208070c7001b48802c070f90005808000e301158080e6080028d028c1c801c08107b7000354800c08000bf019f14806c0a1424020caf961c00c08ed73402d6080e219000b1880220849f19000084802c0806dc10003448070080006d080033d022efd002c08014a100b044801c0bd1d4005a19af580048080046900af38801a0808d37012d7c80581fd214002a0804dcf00dd40806e03b4d4002208009490b0ca080503e9b00002e080009504e0fc803275e2c001263102bc03a808002ddb3e7b48012081b761000e808010121260001a08000291a66fc801608001c90210008006080066501b3e4801e627918000c,
  0x8010f10a701c80960841837000078806e0805e1b00175c83dc080881b0012e480244584b4006e8de93000040800acf1fd0b8801e146244006e0800623003170801e01f0b4003c080c1db00046c8022080187d0086e88062080dbcd0065548046080011508002ab014d49005a08085ff009f9c800c5520fc007806f3cc010a05709802400807ef700a5f881fe69efe4001c1466f4007a0800e4b13ba1080420802e2500184c806608020c300976082500252000036080083330a704801a05a4a00010c92ac0009640761c00140a7b0c001608000e9017c40804408b7311000028800408014330137108012237654004e01c11000480807507001ce080202d0da000f61bae2c001e0801e8f0235788160080095f001bd880ec0ec4e002d00800469006bc0828283d95c000a080153d0799c8804808003e51f9d28801e08001fd01f5e4802a129e88000608289db0003fc801e,
  0x1ae404002408dc5ef0000248068087d84f00007480424cc5500040080002b080049306efd1004204eec4006601f2c0000e0881c7300001c80040816cc700009c802c0801bbf00210480a805cecc0096bc5d680012b9734400881ca45400260812bd50000e880300803f370003e88030537e0800880800c890337c880067097ac001e55e6f000480809b450015608050a74500045603959c00ac08009592e4cac80240815145001be48030087b90100009c804a1ebec000a008001a308268080202038400076080017b080028d07a6f50008080037300a244800a08027d101e8708018080427d017100802408046c90166988090520e48000e080025929b3ac82520802d65000688808a10000619919fc80040809733000fcc80300800d8d110cf4802610000ad0c44f080280800035080008b3708c10002a63c34000a0803c97000a3880240803a31003360803214683c001e1e8a400016080005908000fb7c90d500f0,
  0x8017a50545348008080669500076c800404512c002405913c00140dea6c001c0818ae10002c4805633677000be934b5400cc0803c89053064800c080025101593c8062080021db66320805a08439c10001e4803415d434006608000e308002cf0188e9005a0804b310007748056082bc9d0000588286195594003c080161302016c80aa3e93c0007c080074b00ed78802c072e5000d03edc30021c080045500895881800800ec34dc2f8804e080181d1dc9ac8008066d3c000c254cbc002e080a0d9001ae8807408006070056b0801c08000610800757036d99001a0801a6b05e24c80c07ead9c00700802c9f052dac8014181aec007008080d700162c800801be44002a0814ab30001488094327570003212262400820800d0f05c02880145af160003046a8c0005408000e30800295015da900180800a9300cc588046702e94007408029e9082544803a0800e7d01920086e00801aab04edc0800a,
  0x7b4040016081678004405548000402fa000010408028f7002b888100080b9e7002778813aa6fe2c009c0800e21006ddc80e20800fa71700888464080061115a1c0804c0806c55000978801404e100001c08008ef007c6880f6cbe82400201426ac00224f29d8001a01f784001c080017b00d37480020807ea700aac88084087d60003a277be400140840c370001cc801c080236309c8648006a9c800001408007ed05f288804c040ec000842caf48001a0831ead0004b480602c9ce4002e32c238001e0d94f400bc0800aab0095fc808408018ad000dfc812a13b9a8030e081186d00170c840e080079d0144e08004080c437000198803c2cd1e000846fe298007e08000e33e23bc800cb9df2400081c0a5c004608001b100c738802c1b2230005408001d3010178804208043cf0103b480249620e400526daa48001e,
  0x8006110036ec8066ad4c40008e0801fb5001a64838c0801b6503294480fa085b3bd0001088002088870f00001c801e0803d75001508809a080275500494481140800c0b1f9dc4812602dc90004a0404b4003c080156715dbd4800a08027350032d080020cd45c005e080e933003330801a09110a3000034803ca823bc009c2ca074007c317fac022432b66400460800e27004e60800618c89400660c29e802420807a2d00046481ba0800527246990806e08002692970ac800a5c9d600008c47e70007e0808837007e8c809601eae800d220144c01d402779400f08b5f440016080026901d9108054609fd80098080424300a898801616e2c400240a0618b00000c801e0a0d28001821f3d80024080049d0d5d50802408061c90003d88014130360006a08018350065048030398e8c005a08026dd049d888048080006b031218806808f2d80072,
  0x227fb8004e0346ec0020b92bac009a05ca7800560562fc01264c7ad0008204497c0024080e84b0001a480260af768013c08000b30257a0814008003fb004120821c439538011409b8c0005e06a10400b00802669006914806c0bafc5b00000481ba08006d37daca88030067998001a45a96c003a08003f50a6e30803c89b968008408004cd028dd0800808009d9003740807008006c5330060801e2e61640128084ff4500008c80dc0c18cc00aa4517a8005203068400620800d1f00122082b00ce88000b408001f702584880e6079c940024080029505c6bc800ad360b00006af599c002c080110b001714804c08023bf0043bc823c096ed4009c08b48c300002c80422a8740006a08145bd000564802c0c976c0012023830000a0802c39052fd4804808002a501038c801e072bd0015008001991ce2108032,
  0x801a2d008158812a0800eb938d6b4806238ee7000220800101080018d05bd7d029002ebac0042da29b8005e097804b000024848e08016b5004910800a5503ec00560804f670046f0807205bccc00040a7a8400546cea84004208000670c346880ba040824001a0f64f00046028014004a0800257b3f270803008006d302b91080580803b1b0012c0804a022fcc002ed298d000ae0800053c66bc4803208004190b7710804e080427d008cd48006069e1800720801b2300088c817408020110099c48018081ae510005a48028080038f009fcc80f008011fb424494801a06ae68003a080fd7b000114806601f99800081ab6580070080021d00d6988042080065304fca4808619c59800a0080059508326883060237fc02c00866d4006c2510d4000c0916c400280f2a3c003051abe4002c0811b210044bc807e0802c690a0258800a918264001e,
  0x81e9550003708016115d34000808009a3029194803c0801c2d0c70c480040801d9500338480f008017bf21489c805008048a10005ec8030080007108001015c4395037808017ff02ec34806c080072702c644800408002ef007584803021f96c000e5ff4280040a66a2800f61e770400060802173003cf080865ec21c00be08ef66f000018808a0822bd900027c807a0b4340018608003010054d4817a5761c00084cce128001caf2c00000608092b90003cc806658e19800840821b75000120802a1677e4002c25d624005e0800f3104e978802408001370e3370803e12253c0034080151f26355c804208c4db9000048806008012fd000f1880600473880048437298002a08048b9036b1c801a22d990001c035aa8007e080296f0136a481280800f4f02199480460800a8102d1e0800e29239c000408006d3a805c4801a0a6028000411280000d2080032900b1b4804a,
  0x360cc000c080021d006f0c801208006ad00e700803c0267d80048080050b0316f880080e8ca8000a34b59400020800b11008f9080300800c8305af108048262c6000280212d000500800833120490805a19bdcc0076080035533fa5080380800481010160806a08001df03489c804e080003b6bfd308080080fd1900037081c008004a364e570833e0801a1706125c81e408173210000fc812204be68004e0800f4700c5bc800a01cea8001808045e303274880560cd30c001e08004cf0064a0809008006a3005a80800ad9370400121338d8003e08004eb10ad1c806408075a701464c80560801139000e38804602673c0014080a3b700323c802808008bd0033cc805a0800095080014b409021002025672000ba0800f5901396480f60805b19001700808ab84a64006a0800a8b18736880422947ec003608000c506ae1884260800409099f84802008db08500001c815c01a4dc0016ae51d80044,
  0x800cc7003c68811408145130000e082d00800fef0034008096080774100ee24803601b2a800280801f3904b91880240800607776b50803c0800e8f0110e880420837e40030bd201c010a02bae0008204c1c4000e0800af10394c0804e080166f002c748078080d355001e8c8022080120d00d590814aaa253c000836c64c0030080149f00913c80161bf0c0017436c2b80414082cf7b00093081a00a9a50001e08006ad386984802e080074b013998802026e768003ca008a00012b92864005a080010d11c0d8802201b57c000617dd38002614a2b4001e098f9f1000010801608007b508b7f4802c0800eed0225a4807c1f329c0092074bf000400b1f9000320a4c8c016031bc6c002608006fb002de0809a75c2dc00980805abb0006ac818a0807c730003d885480800aa91601488012080008308000f102a08d002a08001d30173e08004080cde5004d28804e,
  0x80d2a3001c388336087b040018b7d044029a08044db000348807a080534502d4f480120802209003020803608005b300e564801208014cb00bcf08042080102b0fa5d4816c084f2f500009c80a8080029301386c803e0806053012f388088080002f080063d09e329001a0804c15009944801e104a080006081b9730001cc804008e77c001a08003df0d70c880a21c994c00d008035c3030da4807a08008db024110806c08005170893c8821a08005c900c714802a0801fff000a508002152aec005a67f618002e6940a4001e082161d00036080b608060e900a5648018057aac047a958a30002a23984c011a0803ebf042cf8800408079f3005ac080360802c0f00cc6c801208484390000f0802608000c1080030103c14d003c9b61ac00481ac5840004080648d007eb4801805de64001808107a1001cec801eb978b8005059d338003a14a2940288053d6c0060037dc400da08004a30075a0812c,
  0x80008902fa58812a0873c270000e4800c35442c01160801fd30009a0802e406d6400180800c9590c9fc806808083690091ac8046080011504b2888050a72bf80010152dd800e00802e03003848800a1c80840006080259d006cd8806e07bbe4003608003a15ec2d0810008092cb003e10807e14d4d400c26e4c5001b40807a05005628801808d8a5b00001880380803481000958811411e9a00028080009708001cf30aa71015608001910222b483360800989001b4880081fe818004e089754100008c80540809557007b7c803c080349d01c27480240800ffd016e04808208078bf0010e0806c0800af10aa628807449a4e0003608057d300158c802a02a62000227b236400360677d000960ae2c4010a080004308000fb446a710058080290306168080b60c93ca3000004813008009850023c4800e0800e71076c4880c620df8c005837b03c0032065f3800102aa938002c08014b7000f8080dc,
  0x8019db0728a080c8080135d1e33d080be080819b01652480544e449400b60ad140007e022a2400f40811183002d24808cbdd57403d2aa9f20001c2770680002080078b00eb4c801c2d6edc005008000f171c6a4800c0825c13000cd4804c02a084004a35912800169b697c00308eba8c00140808b090002d480f029fadc01ae0801a4d0030a8814c0208c000360802a5f003ed4809a080092b0f0f60806c08002d712a638800c0801bbf03b370800285fc54003c0806d2b0030ec801c080230b0c297c800c0800f6700117c805608000c7025738803a080062f0095048006080d6af002b68809c080147101a40085fa090f240002710b48002e0cc7ec004a180000d409718801e081625500262480120345f800765ff0c400786f356400661257f00008061c0000060894763000074804c0818f3500012c804e0222c001a62736ac001e,
  0x26dc400a008031c70005c4803817e27403f40800e2f033354812808011ab003fec816008003010749dc803208001251b814081740489e8000ac91b54008a4a8530009008001994b50d08060080083300825080d202c844000208007457220c880701e05e80030080015101e2e8800225748c00244272dc006c4a38cc001808045e300958c801e0802b550017d88010080025f0437b880180823f09000378803c08001a5108bd0809e03be3401d4027584021c057afc04260802ce10043a8801601ed4400027ed5b800460781d4009208082150001b88028080024b0d0bd88036382a7c00360e3e20000c08017bf02e4288084080008308118080300821c8300096080080802d9d0188f080b4183ba800280800b8904a478801e08003350177548002354aa80016080043f00a04480800ff8fc002808145c003c0802267009f9c82c619df48001c,
  0x80078d034c7c85341422c4029e08000e5080fe8806c2b2c6000a208ddd6d00003c80260d2070001e0800151051404800c0801b4100580c803008015971095f480400668f4000c08001a508003d702f37d000608002b3008e08805006f1580004b8deb0003002c0700074080121d00114880520c1b9c000208005b3015b608084086677f0001588018080f9370000f8800a2943240038022ce40024093f44001620000037c7250805668dacc00160804ce7010158804a02a674006401cd9405a60800871204450820a0826aa30001d4813e0587a000260805975009334800a08001fd5ad50080060b6dcc0030080384b00ed548038083f05f000074807e08013eb00107880060805c1d014f14803c08406e700006480283b8d640002640490001208007db002594801604d400001e0800a3d0c8994801a4a149000b8080048102a66080b010eec0007e0800427006d0c803c,
  0x83468b0007388066c4f5cc003014cb8c002408005c979dfdc801e1408c8007403ddb00064080048b7f3848801e48f684001e0840fc70000f0800e080271900997c800a0801ea10505e080360846bdf00006c803c080831b00024c8002190b680034290eb00006b166e4002c0b6c8400120a9358008e080077301044c801e080001342b790808408032a7084d6880cc414ff0003c08000290f1c38803e08000df1c811c800a0801ec5084288801801c488001e08007613d748482a2083754d00006881aa080b8cd002494801c0800337019bfc801e08000fb080052f02f7f100261cb1dc019008016f700099c81ec1b5964010e0801b650d4010806c84ded800080801a93011d08804c040410003008003f102073080066279cc003e0811ea30003e88048081032b004d78803a080c8030084e4804a08036e3001b7080429a99e40036065380001e08008ef6eaecc800a0cb190004a,
  0x80065300ba308050092a267000010801c0804c150352c880203d2f380012080098f16501c80120800373004a50801808000134b1280802a08647400047f6d1c000e5cf18800522c3874002402aef400260891d00040081de6d000150801201f5cc0014100006527b44c80540808cdd000af48030081bd45000b74800c080085f002434802802094c006e0421b8001cb3898000ce7c25bc01ba0807c81010d1081b29e552c009608008e10630e0849828be50004808001150e16a0802e03d6d4007e080002b2d1e1880360805c050002f4806607c290000c081edd5000768800c080a97f0056a0804208000710bda7480140802f0b017ffc802a08112270021e0803a088b89500012c801e08003b90051908050493090006c080204d1333a8803c0892c00052080cd570077c4805a0815893000258800c0818e6f0000908008080ed2f000140800c07eae8000a080008b0e355c80f6,
  0x7aab0024a08024af00a284825e0800599159060801818d590000208044a503ca3c805a083c3cb0003e88022080012509249c805a0800bb7001bc0839c0802b330025c8801a43cfac0030080a4d1005e34800608055270012f8806a080136700a14c800e475d18004021df08006e08014bd024bb480300801f0f04ee448076ba46b0007208d81e7000024801a0997b800180800551a12f18801c3f86d0000e030ba4006a080002f555d20803eac1234001249c3c00018082d7bb00011080282dbac0000e0fcd7c00842f6c8c01d40855ce10000f4805244e170008c08074fb000c0880041487d0011601c024000c080071302497c80a60b0d60002cbaea080018020e48001e08001190511b480060854b0005e08002f900b0348006041478005408000c519ab208168046110051008001a50bab70835a6cc264001e08005290204008078,
  0x8038c5001414805a06a88800040d2c00003c0800c77025a2880080740a800e20acbb4000e08000c1114958806c02f4400028080006702ffd0801208061e1001dac801808008a5004c748048080089f00438c802caa5bbc0036d93048000cdb5d10001e080615b00c85c800a0800ab500c36080440802eeb0009b8800a02912400200b063c0072083be450001608144080059f003ec8856e02550c01ce04a9a000180800a31096b10800208001f30150f4805e4cdd90000e080da9f000a2480040800d2104263c8026080038b009ec080540209f8001008000c10272b8803c2d4b0000e045dcc0000618626c001e4812c80016c4f56c00120c2718000208153490004ac806a83b1d0001a080d40f001de4804e23f30000060800a6f2f29dc8024090f5c003608071210007c080ba08052ab00036480600884be100015480caa20d980104,
  0xa224700252085e21700005c817203307803420800829004fd4825a080084113e2f0804808072c7000760800c0252b800220808cad0002dc803c080004f06482480560803d03001fa08078080792500029080241bb458005e08095b1009354801e08002a10063908024d11618001408001af06130080ac0f77e8006c0800101231630803c085fa0b000168806608005bf00405c804e080015b0186f0802608001b700d21c8054369a3c008e08000b3071e2084160807c7300790482b008089b90012b4804a0818ed5001c40800cbcebc800101b8a78001803643800ce,
]

theorem S0 : RSFrame.seg 52065298000000 52065298997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410014510410104514104510004504100410510410514404504510000014500104414104100114104110414114400410051550504411554511400515414004155441505555410514504414511114411404514414050400504104551504054454515115514410400415441154510454015514114411515511051504554445010450014151014514510140504405104550054555100105410101555500510451510455555455514141551551555451454454010515455514541410414515550515504411454105501154441541514510554555451550511415455510540554454551554415551441415554511554455514515551555554515555515555415555555515555544555451515555554555555514555554415555515554555555555515555555555555515555555555551554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065297991808 0x0 D0 7577 = true := by decide +kernel

theorem F : RSFrame.finOK 52065298000000 52065299000000 52065298997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410014510410104514104510004504100410510410514404504510000014500104414104100114104110414114400410051550504411554511400515414004155441505555410514504414511114411404514414050400504104551504054454515115514410400415441154510454015514114411515511051504554445010450014151014514510140504405104550054555100105410101555500510451510455555455514141551551555451454454010515455514541410414515550515504411454105501154441541514510554555451550511415455510540554454551554415551441415554511554455514515551555554515555515555415555555515555544555451515555554555555514555554415555515554555555555515555555555555515555555555551554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065298 * 1000000 ≤ n → n < 52065299 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065298000000 52065297991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065298 <= b) (hhi : b < 52065299) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065298 52065299 RSData.cov b hb hlo hhi
