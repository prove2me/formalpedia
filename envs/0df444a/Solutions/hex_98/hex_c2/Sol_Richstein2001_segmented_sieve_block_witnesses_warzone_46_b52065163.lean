-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065163
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:01.060219+00:00
-- url     : https://prove2.me/submissions/0b43c66f-cd67-451e-b220-4c8cac137fc2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065163. Every even n in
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
  0x8077c500022080640f67c800480829fab000348802a214fa4000c080296501281c807e068e2000083111b00004022e180078056b68002a5742540018085e4ab000054800208045f501e910c0040804067006cd88024080006508001993e238100200839d43000040801c197aa8001e080033700a3d4802a080006b03295880380803a5b00411880ba01a78c0090081ffc300047c800a08001c10cf4208050080007f04a54080340813d33000258802a43992c0062080080505f1408012080047f0690bc800a2021b8002a0300fc008a0503a0000c08014710070f880540205e0002c08005770b2fa880221ba914005a08008830029d080060800043080009d07299d00180c693c003c46c4ac00420815e590000a8802008027e302d118801c08044ad005760804208022910047348012080014b01ffc8804408008bf005b90801254440c00784f4164005208000c50877f880080aae481638,
  0x8006d3007a1c80209702ec0102080005308000ef1c98a100469604ec001808015f72a2b2c8036082f59f000498803808008e1009fe8800a08013f900170480420b5ef0005a9fc57c004eb9bce00018080189b008850805c446d38003c0804f8100fa40809a080493d00039c804208002bd96efe88012063cfc01140ba1d4003c25cd6401760a2f52b000008850808377b3000618815808006d302894880640842ce90001b0800e05fecc002405c55400d25a1d9800225b26840032026560001e0807b710048d48070080716300021c809e08002832b25a88034080084104b1e0802a15ec7c003c0803d37004c44800808011c30024a4801e06f6f80064b1030000840532f80006080026502bc5c802c08016f71a185c806a2589c0001e0aefe4007a0a13b005280aa140002208069e501713c8104455e0400720835b43000290806408006170081a88014,
  0x800449007e20800a08010a50470dc8066100004306db0080364c281c0038259004002a0956aeb00001083fc01a678001008881410000d880840801a87004a10807a08000f10f5f84814208001b7094608805a080033b0070ec8024081023d0012fc8032080179b034288800a6df614010408001e738e924805e08002dd42b10080260cfbec001c183ef4004a126818001828b448006a16df7c003608233d50005588132080003b080050906515500eccbc44c00360835d050000d081140801e1300aac8803608966b500007c804c08004cd00344480a81f404c00180802ccf00252c808c5d56fc00de081260d000710808a0805df10014fc80640f97bc000614eb48009c08003b3004cb08080042e9000103a239000420802ff9001b9c8164097b92d00001483c008027af05560480040853b3f00027c80cc0667d401f48a598c005a0246980006082ab03000c34801e1d6ec0002e,
  0x804bbf00a2288040081ed97000498800c7eb1c000480e6970004402898800f03a77f800040aeb4000060800295080055d00693d005a156300001208012b30fff9c80360800dc900b070802a64be7c00620813019000638819808022db003e088016080047f08508c801ec351c0000c1616e8002608d4cc500002c80b2081bc71000258800808003550087688064080002508000c70e7c6100b038f740028e0802e3f0b1304802211a7e0006008009a97fe960801e01f7c4000e08006534d261880242f6f00007cb490a800d808f155f000018801e31cc14001408005cf0061cc80f012ea04004c082250d000bc48006d59b70000c0800565006d08803c0820f23000120801202d0b400720703980078123768004234a10c000c0812a0100063c80f21bd80800280800a610cc6a880360802309071c1c802a058638003002a85800180810c670002e88074,
  0x3c0c34000a080786d000f60802007b560001c25ea08003c08057c5026b50808012ff7000220802bcd001ecc808a08010510753d882468ab2d40026080011508001b701ea410744080264b006db8800a08000b5455544802a08000fb09e1308012080064d04263c8002088c5c100005880600800c2f05d868800a08001370d4c4c804a6957400030080663100d3a080420834c370000d4800c1ba5bc001e663758001808054fd0032a880180806e45000ef8803c0807bb30006b0800c3e2498000a0801025001824804e08005ad007fc8800204f22c00700686340006080dc3f000c48802c08436a90000e080ca0800199970fbc80420801ce1000ac8809008007f7052938815c0839fc50001b08008714ee0003a080280700063c80a44fa49401740803f7901f85c846635b0b0000206d6f4003a080023b6a72c880120f996c003e0811e1b004498801c0800199012ba080322d5774004214ad8802d0,
  0x269994000808001c1012ae48058080006b048abc804a0825c39000070802e08004a902c2a4802c08077cf00de4c80f60801e4d0f109080c0145fd00016092e59700002480260800a7f011d08810608000890f3fcc800e9adb900154169b7800060800cb90762e4806808a308500003480160800409010a4080c0080aa570054c080203e9080040c0d5b88002a081de6d00080480c008008bf8fdb7c807e5d23e800fc080008b08001b102dde1003c080049d004188805c0805293000850800662968401200800a8b40c1a4811808003fb01770c8002247f70006c08001af555bc8804008061790003d8801208406e500003c804a080004308000e90549a1009c0818f35000208813608008dd11b49481880801ea100823481321cc958015408005775de2e08110080003d097400801e080063d00894480c008003a11ed9848048156f34001e0801b910446688022c187a4001853fb5c0026593fa800589beed800484010280002,
  0x80ffa7005edc802405cd14003008018df01bb9c80100853b5500033c806c4aee840026085ee5500005080660805fa101547c8012505820000a12b84400726009a80024080e54b0001e080140b6f08006c0333a0018a0800be10021cc805a46d53800ce126494065a0800935052f78803a33c05401e843cccc001808040f70059cc8006086ff490000288022046e84003203e32000060801733010ff480041b987c0018098296f000024802409cf6c00080eb57400101055dc0048080095f05de1c802a0806a2b001ec08030080a0ab0088e0805c080a11b00047880ee0801a3501962c800e1ca030006a08ff3a100003c8066092250004801cb0001400806c730111808036032c8c033a0800065080007f177de1003008000ef08002810147c100260da1c40028cdcd6400a402a1cc009a096e19d00001882d24038640016192ac8002a,
  0x9cb247000018801808010c9361d88809c08000471b2070805608000df0785b4822e089511300003881da08014cb004cfc82760f884800640804177001ce0801208079d9000a1480188f0d0c0006034bc000900862add0001208018080831b00a1d0800c0800eef12f228800c081578700234080c80800de7644d70802a082692f00013c804208019c700791880820816217000bf480540801bbf01cb54803c0cf414003c080005308000f10561cd010e0a1e20010a0800d2100e36c804608002653eee0080a408024430041d8805e27bc7c00420887035000048804408152a1000430800c08024f7003338801e019fcc000a0801723001ed8801802d8b8001e0818167000354807208008ad020da88366080232f00d2e481040801c8d02a58481f208005270caa8080d00c67e000384c84d0008281eea40050080089f29d97c806008004fd029dec81fc080827b00150c800c0806ca1005514803608000952b8b10803808000df033220806c2f13380006,
  0x46463400022a5050002808000351101608012d606a4002a0800db70015a88026983624001c03ad0400861b5b58009c080341903656081a21040ac001808020e31360ec801208000bf1d3b98800c087e1eb00009080020801ca30008cc801008030010703148014082a145000064800c0859daf00007c802e104c7000027e5fa4000c080044fae55b4802e08026c90a6b48800e0804b0b00448c808a080096b0bd8a8803408000d3137b20802a081a9f90000cc800608001d302d78080c008062a50015008186080006108006d304eead037803d11c00a20801cb5003e40800808003ad1a87908018083682900008080360704b4009a08000bf080020901c621001ad8beac010e0807e05007c3080de02e1bc006caf9fdc000610e3b0000408337ff000678800e688354005a4427d800600306b80040080023b085068809c080134f01f3e08060d20ae000080806e17005330801602052c0096,
  0x89d2403f008001cd0168fc815043887c011a0802cff070bc0814a0800edb00882c803c08003ad01f6bc80b40803dab011184806e0800fbb1d1cd080120800cb900304c802807436400240460bc002c02ddb400ae08d8b0f000080801e2c96a400780b3b9400120800abd011d50801e080083fc0739480180212a4003608004e15cb388800c080116f00334080480802db3012d70817e080193322cb2483484cde8c02600800c070086b48042082bebf00052080220f8844004e08000110f7800c12e0800167080032b03c1850006080010708001330a4979000a092bb8b00000c80560816c7b000368804208006df00f58c802860c2dc00660830b210004c880440800c3100b9f0800a08052e50044ac805a080027701a388800e3b54540042080220f035c7880b4279b600012031ec4000403d25400d803c17400020801f7b060e008022bba7e4003013764c013e0d38600698080103900d190805e,
  0x80134316bc3c80120802ecd009540804a08004c10f41e4800a08013190399a8803e0800c915116948024080156700d19c801e080037311e56880760801d09147f3c801a05d7880004080cd3d00027080061c9b3c001a0800f4d1903708084031298003408013af005f40801a08033a3032a8c802a0802fc301f95882a0080015b01c4d880760802cad004a64816e91dd30000602303402a602029800260b9834005ac881d800720801a350bfbcc80820804a1d0015f0804e08022870012e4803eb6e4a80208b377c8011c0804a81030ef080728338cc01200800805029c5c80a22fe5080030080009d01ea7880901a74180010029838000c08005770b9f10801e7e908400f008024a1000b64801a796660000a082f9030000fc8014080f2f9000bfc80ae080008b499138801c0801db70011d0803208005f312d9dc80221f01b80008081550300035880240800eef0130f08010190c50001e,
  0xe9edc0004da0784002a08252a70002e880860800a210019cc800a6c6c7800140dc1b000d8052460005eb5581c001808035650006b4802a3da7600012080a3d500473480140ac64c002e1920d80110080275f0013d883b408027550044f0850a54724c002a0800e09004718804608000b5080042503dd4d00140800b5104435480120f01d000160800751a7af6c805008003b300db4c801e0fa6b8004608000a302bb24806c08013ff005274800688c6080042019f14000e05fa980022ca77b40032082036500007080040816d35000c18802408051d30019e0802a01cb9c002a049e4800080eec28003408039a1000d8080480713d000060803b5300fbf480b61333a801ae0635f4016a083cc3d0000b881c008641803800800e270012f881ba096654001e08005958e21c8800c082986100090080060265140006081c91f0002288042,
  0x2aca14003e08038a7001970801808093f70001c0801008168970001208050080240b00248081cc080018502d048806208d3e67000044817e08002ef01e4f880c24255c40066080cb53000ed880160b9d54003c564bac006e07bb98036408a57002240596d8000c066fd000360808c6f00142c80100cbc64002a0803ec90005d0803c097b18d0000188008080159b0f1bf8801c08012c1001c50801e0802831000f848072c4a250009e0800623010f5480945ba124005c0800fb500440c801c9f1bfc005425cf14007e084cfd50000488032081f4dd0000c48004889f44001a080177b021808800c49a8400048046ed0002808005510288608114080116f084b588024082ae6b000270800608007450023dc823a046050062c9c1558000c026f80000c051718008a080009576649c8006a80cf800600a56280090114308002ec9e82c002c,
  0x8a7aa900002c80240835bf30000ac8018090320100005c800c08009853f2bdc8064a444a4000e1c59280004086bd13000120814a027264003e22e95006460800d010f936c804e07bd08001408218b1000340802a49f19c00160b3940011058946001d201e5dc000e4484e0002408018370cf328803c08401990000a0800a085da910001a48054080073701e9e4808a080018d0441908048080006d0800133100ec1000e0800e7d04c804800a090b9170000308020c316d000660d7f84000a0800e9b0514b0803e38d10c00d6080d0a30060a881280a77cb5000008867601fcec002a08003a10651a880b4080028101fef0803e08004bd35f2848042087d05d000070800a0332dc00240e2224001e77ede8000628215c004e336c90002408b7e800380801cb70e9b88800c033ec00064080100300eb98801208001a5080023902277d0102080aa81000630806808000b5471b00800a,
  0x38628009008007cf179f8880180819489001f38804e0800ffb00fe4c8030100000bca67acc37208000c708002dd0800e90086086952700016c813002e0d4003c080030506e1b4806661dd480096302fdc00500b629c006608e1f53000070800c082bd6b00005880460800883003ccc80060800829002580803208000a702993c808e0800089080015b0c240100c801a65000f00802ce301ebb0800c08003b90800445008f190022080089b46fee48042080387d003690803c0225a8001e3e873400322bca6800300804e170092d8800602fa5c009c08125990000f48042080043f007c1086ee01b5dc00060d54f8002c08005d10fb2108018080f17500020080420e941400240800be9009844804e080f7d30032f8800a19f86c00660800025117ee8809e05a43400220809445004ae880269443b40034080047f00894c80780800b5d103df480260874a1f00002880ee0a53cc00360804091010200803008000b34907a08002,
  0x1ffbe400180800e9500312c801e275e0800188abb0800fc08013bb035610802008002e3080061f007bd1015a09ac4a100000c81ce020580017c1d2298018016331802020800049099bf480ba04467000061c64ac003203a8e0000c080170900488880340803c430382e0805a020e5c00240836e6500021c80120805a17002400800208005d124a4148018080045d5218848018080b7470002b48100081684d0002f4805408010fd002cf481b2080024100bad082a4080fdc9003978810a02d6ac002852ff5c0056080b6ed002738801c01fb0000780800a676ec250808c01cc48002408111a30004f0802e230ba40014256264013e08005a70033b08016080022d01278c80261526a8008e271dac0026080e80f0034f0809c082e0670005388018080017b00cbf88048033bf8000aa6aacc0014081ac690015a480d208002814d6458818608041f300166c80185e3bc4000a,
  0x8010af36c3f0805008008dd00f890800408003131fde3880b408002231c2d808002042f040012a6e358004208333ad0000d48060081c54f00008c801c080bc830071dc80560d4b10000494a7d8006008793f700004880140d01c00040080469d00084080fc041e38037e0802b97001c74808a080019961a92881fa17e67c001ecc3bc8001619e72c004acad67800600836985000578808e0806dc10079d4805ca6890401f00802383000654800206c0d0000a0855ca5000054803e084f2410002c0808a02337401060cee20007401aab8000ca70920006a082aca300009c8096080017b01bde081b2080571f002104822c04253400b0147c1c001c080273500b93480a20800595116ce8802408000835a7bc0803e02b1b4003a1b1e300008248d40000c08003552a63b8803a091bfc0002080144d01eb9080120c7c6c3000004802a0803925016eb8800a,
  0x80392f00059c802a08009710031d8801810e388017817734800b4056a900264080082100514880140807ca30017e0800602129c00ae080098930d3e8802e9269ac0050406eac005e08ab0b50000c0801a0c5e7a7000004800608006d3008600802408030c7014ed88012080034705de0c802a080085318c7c0801208002bd005ac4802a08030a303da68801e0a01eef000014801608000a30800125018c61003e082a0d30004fc80120800f25062bc0804e0809a5700328c801c99f204001a15c8c800540806a75008e90800a680ab4003c0800e6b000f5480020800313034a80801608096ef006ad480203afc24007c187d7c00741a58bc00c606e9a8004c080055748c4b0828247b224028a02442800e40d5d100042089174009a0933a8002a0800511bd41c480325b25c000960801ef7014b54800c01bc1400de08028610025408064080003b063108801a03ed8c009a,
  0x2731c8004a075fec00760800c312253a8804408008f50289d08088081d389000540801a2d1b1c00400801c3300b91c800608005037f0800805406d5480054aef630003e1a9bcc00161e0738005c081d33b00013080b208b9b2b00008481d6080043f42cdc0801c08000c7049f988030080228700f7c880503aad38002408ab427000040804608056150007d48132080024b051450802c080b8850076b881480800f3100f85884f223271c001a08014b1012d308012080025f02d134801c1d22fc0008ca14f4007c08000ef78df7480b004723c00180800a7f0065ec801c080d23b001374802c8b460c004c080002f0800049057ef500503710a4001206fa70002e0801183002a54800e0800287008068804808021130a4308802818000050800067a22b09028e02b2cc01e6091f50005c0814cdd00026880120e1b54001c08000b302610c809808002b301c174801e028c3000400800cf100495080c2,
  0x3c7170002608001df08005ab01186d000c0281cc009a08010bb1ee2f8803c2f3040006c030018002608460990002e4801204ae78006ab2842c00080801e2f002fec811e10000653e3aa880920817bcf00041c801c08000250cbe5c80122bdfb800500800d550d7168800408000430aa61080302cd450000609ea0db00000c800208006c5026d40805208003b904a7e48048100884037407514c007c280704021e044810015a05c454006202d968000a0617dc0020a17dcc00463ab3a8001408018350072b080300f5390000a4da6cc00482cd2c4004808004250800623006ccd008c0602a40010505a4c011c081d651000a7c8058081063900362480480529bc002005cfb400e407870c040e01d6c8032a08001eb09932c809658c11800040800ffb014b8080261552e4000a0806be1013f20800c080a2310011b88018,
  0x1c3b140084102f340034080004f08961c80800cd47401129a3668003808006d30f88b8804e08003b9080065500532500fab621b8009c080089b2d6600802408001fd08002e70235c9002a0241140002081d9cb0000e0800485fa28007a08adf4000c0e4db4002a06bd58002403b510000c0807d8f0026c8807649e594005008036ad006be484da0a8238028801f108000c072e9000284ceba000122d1d4c00140800557117d6c821c05b61c004e080010d11ee40802e7854fc00180800a130047348006521358000e0803ebd007eac8006383500004c051e280018080122b0bcf58809680742c004e08064f9018f908024093787b000018800601fcbc0024080a18d0003fc805a3463e000020800b8900e3ec806a01b1c8003c08000c108002ab060931004808088ed000b40805a083e813000384813a083b7fd0000b884c23ec3a401a2,
  0x8c868002c08022a30321b08006080015b24d5dc805e097de8000c08003c74e9b7080c608001af05d3e48156a2f738000e47b3fc00063df310003408178cd0001f880260221b4008408017ff1a87fc801c080028302b1c48036080020900e070804a234a5402c8106b8400a88b740c0398bc480c00ba354d58001e082ecdb000afc805e34e660001a019d3c003a97d508002a080436902e7dc800e7a379800068a223c00120803229000728807608012b301f554803208201e9000668805408001850c9760805a080083f0031ac8054409e2c00040ca6a40014323524004e08008bf56a3388016081a3710000fc801a08000c7220b6880be333654000c080020902cfc4801e080010f0138a8800e08062fb00d5f4805a08034370064a88094080428900423080a8080081502634085d0080157f03db60802003e9e0004849f450000c080047f0366688036,
  0xc501d8001e0800b653d0b8480cc0800443268bb48044c0bfd405e60803e57006db0802c2f9b880004080675b00123080541dc32800b4080013701ddc0801e081228d000bac800c8b45bc00441dd15400c608011050505288052080000d1820ac8030bb42d4000e08004fd0d23388018086ed8007008000b3080016714b9c9402a2371a4000205e0f0001204268c004e01e370001e2c1014002a0830c67000080806008012af3dbc4080a0030a80001a02418400b8080046367314c802004301c00b2080a0df00019880180b9328003c0dbd5000bc080070901cb88800c182800000a6c8e44002a021df800440dd0300048080137b0fb480800a0802a55000c9c803c2b9a3400440813aad0001c4813e080bfe3000af0844e080051112f0cc800807eacc005e0800b5730fee8800e087ced70000c4801e08011ab066f1080649bfb080060,
  0x43380004409977800360455b4002225d2c805dc0800503014d908068089566f00004080240274b80034187ef0000e080a5350004fc807808080950016c4800a0618300032d7eabc000a080b04b004ba8802c289fa000462c607c001437181c005208001f32efe78800e9b54fc004ea66b10010208000f1028fdc80340b0a3c00a2080543b0043e08008151ab0003408046cf00eef88014080025f8e41408060080079d004600802a1fc65400c0080103f04961c80420800a7b0258288300ade35802828d3a4c022e0801b7f046f18802818a008001a2e582c005a246d70005808e9b8500006080120413ac001829b4ac0014b40de4003a06d590007e18f4ec005408000a3080016101f8fd00201683a4001008098bf00830480260d29e000160847a5b00021c80300802ec1000954800c080065504329c8012,
  0x8100fd00054c801835313c03500800b65044764810e6d337801860800425018f4c811208091d9009f1880e60805c2900ab34802407c2f4002a5734700016080775f000264806c448c7400060801877044b8080384882f00018080004fa6a620805e0800463013194811a033c30001219be7c004208000e90aabf8801a0800137080059f024ac500040801f49034b54807201f278001a036adc0010080035508005290059f5000e080049d0048888054023f30001c2154a8006801fdf80238080a3490005588168d33ba800f204cb04009608aa23d00003880180803067001078804c06b6d00042080078d043044808408004070ab71482460841b7b000408826a08019ab143acc80020323000040081f657000180801442c508002a03019c0072080da5100056080060812f8f000dfc801c0ac4b6300000c80060800d2b0182108026080438b000f94806a08797e1000030801408097430009588004,
  0x4b6abc00260802ecd002d5080527703f4005650a4400016080029302bfd480181655dc00560800bcf0d53b8807601ead400d21dab58001a0801e2510939480040802fb30017c4817603f100008803b49003cc08006530142f8800c08068630006c0805c154aa8002e023c94000e0805b79029dd0803c0807925000598803a08001c1761ebc806214b360000a7e4a6400020272780064080069d00b58081704fb32001fc08036f701c96880f20800f5b0548bc80a20847b75000080809c0850075000038801864a248003c08001a308002f50126e1003a0800d03364f5c80020800edb0104a880be0f54fc00660800c11007320825412a318000408000c728971080620bf43400580800a7f002a6c800204c588005a08f922300002c801e180001189cbd8803a080ba25000294804808189d70000e4806e08001eb019ce880120800b2953447c803408013af02145c80120800fe9001f688012,
  0x84a5750001e8816c220fe007080800089221bb08032d79384001e08bdc850000708018081b21100020080240800ddb4f3e0880ae04347400065b1dd0000c08000e918f8f88028833808000c08000c708000e527c1b100420d12bc0038081b36b0000d4807e08000290f83e080469afca4003c083b0b700003c801e08003cbd48aa0800e02017c002e8e6728006e7d8b4c00308467cc0022080c6a90062b8804401ca200016080db8f0009fc802608001bb008458809625ceac014239d8d801f2080157f001a0480680800dbd0490dc802e08032ed012a9880020800e2f29dcec80700a7c34000e0809ebf0008d880180b8e0800064a8fb40016080709101c9808014080004f08000c10389c900a81b3418037c0741300014080ed3d0002f880040886479000060800e0cad5c0048080582700231483a008006830e55548036a8fb58002007f108004008025730016988036,
  0x2c1a8002a08079ab000b4c80780bbe2400e0c3c4ac00900800cb5009e14820408085ff013cdc80521a9118022a0810edd0001948040082235b0008dc800c0dd4b40020084a4e50002fc801074a9fc004208017f3001998801e08056890004d4803c67833c00329ebe10009605353c006c0260ec001208000e56dca68814808529ff0001c8807808003c72bc3088048080016f04c8d8801408007c92b16508034080008b080009d02d6790080159848022009feb80026080154103e7d484cc081a1d1000fb4805a23a2d00020959ad0004e08000c10447dc800a08000890e7180800808028bd006430800cb105f800523dd91c00320ae6b0001001be70009603a98c0098080946d0002bc800c6fb08c008a054e98001608db66d000024801e08012cd0a32c0801412e398004e023dd4001608451000d8188520003c080eef10002e88038,
  0x80540d00073880560c80b4001c10001cd20a5f480560874f4100008880600800ed5142af88058080cb0900532880600800281d4a4c880cc35f730008c0aa8c4b00000880400808a85000a0883360800a3900255c801e081103b0001b0802622ea3c0030097324003c082f61500017c8034080305b003dbc80b034bd940052cf5760004402928800488fbfd800583308580368080a7b90005c8808a493484000c0230b400342988b40020132f74001c081681d0002ac80660812a2d00045080420812f770021fc80d408116b30003448390203944002802d5c40050186f4400c608189f5000358808205549400a20813a570002a0803007a4c000600801e7100b700801e93639c0038081534d0000bc812a0800065080016141400100060804e1d005574801e080207d001e18801a08014450041d4807e18e18800400803173044da8802c078a1000e2080011b18ddf48012,
  0x753df4001008255a10002f4800e8c742800100e2548007208001d303042c800c0224c400120898b79000018803008000ad0226c8811a9d695c00ba0e892000fc08174070008e88260080082700d528809c085c3e70002508012082f3a100019480520802c93002fe880c8365e1801cc08003b906ed0083a8019d70007a080398301e79c801c080052900ce7c8002080010708002cf062c81001008275ef0002a0800208033b9000514800a080188f0088688008116968002408080ff0011f0803a1130ac005017f5e4006408c0cb3000054801e1fea38001a29087c00280816f61000414801aa7bbe000e201e30c010889400c047c080062f18a7fc800a080122b02424080080801247119810801208006f701969c8024025924003a080035b0800397009c310062080013301e62c80360800617041f2080360800b1b622b8c80a071fab401dc19bf4c0024080492b00baa48058080067f43ba74807e,
  0x80eed5000b78800a0800e9b6fbde4803808018370cc05c805a1cdc60003408003c71e4998803e08001a3017524811e2d3f00009c08013371da048810a080584018421b64c007a029ba8016c0b08e000422fea7c00a20860341000228813e06992400b6081ddd7000790801604e474001408b41b700004480600802a5f00053c80641c4a6c02ca08012c10027c0801408014bd035698804e6b5b4c002a0216980030080b5d50016e8805a08143cb000dc48028080416b00165c809c0800a31003cfc803808006b900717480760800a9700687080a2080074f004b6c808c94d4c400ee08005ab022098811046c56800721f6f34009c10b394008a02058800700800ac1b51898806801a25800460806fbb002fac80d408007b5016594814a08009850598d0815408005c90028c880020dc7240192088d49f000020803c080e3570011388094a4f1c00030080b5ab000960803e,
  0x845c34001208002e703c408806629bd34006c0815ef9002d9c8060081188d00321c802008021fb01133c801e0800551190258805a080e621001d9c804608006497df11880121924d4002a080c03b00906080de080224b04434c805abe173000264bd124000a08059b1000ff0805a02cb8c0050080089f6d98a480540813895001eec80304b9c4c001e0801a7d0644c8804c0800071031020802001a0e002385e0530011a081012f001734815c08005bf0052a480a4044bf400600817a1d0004048024083fe9f000164803a080062f02f4008012080332f011184801e158a60015c080022d00823883ba080991f00315c802008404c900004c80180afabc007c01a7b40014080a64900383c8006035ee8009056a208003c321c40005a7fef4c0016040320009608002bd040794802402d6cc0020d7b87c01a408260c0052080089f0717c08038804cb000fc,
  0x51b4000e40803c85002508800840e628002208019a30530c4803e080179501d578803a01dafc000c08009a300a16480a432f0fc002a035200000c1ee0c8007ea13b6c001e4a4d1000a0080015d080030502f6d1002c08060cd0104f8801e0800259016114801e1bf220004c50f1a8003808016130175a880300445d8002e096d0ef00000c808cb4e93c00dc0a0a94031808192e5000474813e0842047000360810a0b3e5403160800059080022d0356a100b408b400d000018801e2012c4001e08001a3cd0ec080140806efb003f88801208099fb0003bc801c080268100218480a22cb278004421dc70000c0802f0b00711880820b34b4002608000bf0a25a880125fb5d400060500080042090394001808036cd000df4805e0807a9f000d3880cc14af90000808070c30008c0820a0800833006f1c816876c2a40336081ec3d00083081b6063c1c0034,
  0x46838001026cad80006080028d0fac44800808016f7001c24804c01d01c001808012b913a3dc802a3c3750001808009550162c0800859b8d00174080357b0037b8805808053990005b8805008013ed0015f8807615afa4047c0812bad00037c8072634910029a0801f1b000c5c80280826c1d000b4c802a0800577005028800e06853c00820800137080018d02daf9002424ecd0009e08001eb080026500e5cd008e08007c9003048804e080040931e48c8006081a7010021f0801801cec000660824197000294801204e69000380802b3100e72080c4051978004a25963c003c081374d0001dc800a3ff3a8001405941000460802f5701182c80125815e0004e10c58400020d7d40004e0802443003f5c80a00809d55004434800e0920d8022609a794011cbbae9c051a08d2d0001857b8200050089cc0002804ee10000643e6840012,
  0x800ce312b1d880361421f40066080012508003a90135610284080665b00038881cc0f6b4000420808c6f002c4c802a589758000208002e707fc0c802e081b685000168813e09a83c00380807663000ebc809c035f5c005208090230006c0801208000c1059b148012844908006608010a5003cb4801e0800cb5016350809e0800ab5001dcc80360802acd002ae8805a08419d5000124814a0800335080039700458100100867e31000060800c080007f08002e71565590018080038b0194e880720800e8703723c804208003fb0bd5d08008080058f002fe0800a0808f1500689480020800c117bbca8807e1f14a4000a0800017137ec880140af87000a8080046301f60081420803f3b01980c813e0803fbf00cf00812608101f50000e4807a04bbc00076080032b263c1c8042080a3b7000e708020423bf0020208002930f02ac812202966800960364f4019e113060003c02b94800c401bde0011602548400dc0801e0103e6dc801a,
  0x646a38001008002f5bfe998803647eb9c000608010fd0054c0809230cc8c00122bc828004607c92c0060485d2400367d97c000080849d6b0003708018052f0000a0096cc000c82ba290003c2a006800180800a7f0019b8802e01a3f4001802715c00fe0800b510a450080060800edb000f2c801e0861a5100006880a20804787016d3c805208015411a67f0801a0823cab0001ac807e082b20021c08027530007b885fa10c2ac001c08009852ff37c80120bdfd8000c0802429111900801e09b66400300804445000dd48002088069b0001608016081e9a900141c8050075334004e164738003c173a80000629ac440082080154900ec1080aa080476f00133c8078038ffc00224b8268001a080046902b10c806ab380e0001832a39000180800089134580802a0800e170664bc8026080359b0062608028080358f072f9080fc,
  0x80472900fb2880068fba7c001e5f7ff000023074ec001c0234fc0018a51794001e9398e8009c080368f0081308018080a5f70064808006080236b005484807e080259f069588805a38ac6c006c08975fd0000248014236d94006a081f4990000908108083fc83000060807e03eeec00140817203001f3c851a3299b80026081ee3500022c8064a4a954000202da3001d4b5478800de08013bb00310c80f608000fb017a2080280803cc70098d0801208016bd0066b48038552494001808013490286e480160800d2b004920804ed77e1c001408001cf0a324c8046080058f3f5c10809660933c0006080020909b448801208001af03ff9c805a083580000c0815127000498800608026cb07cac4806208069b30034d8802a10e49c002a1b2e30024a084dbc00de080220f005460842608001f30341c4828201d610000e08000ef012e8c805a080a58b0017808054,
  0x80dc93000edc8056095f680018080174100dda8809c1992a0000c08a0e80012b5e04c00220801d6900c660801a080235300c73c801e0800335066250802808033f1006420802008031090038e0800c0801b230057c8801e08001af1e2adc80880800761003d1480cc080222b00069c803e0801a23009f98804c08009f50ece50810ead87ac022a08001616d09608384029cf801080812e27002e48804603c32400384fe8fc001c0802a5f01457480c8080029512d95480280800043094ca48062081975900073080640804255000f78801408006cd01a68080400b9700000e35f3e4000c08001390f16e48046120fc0000c0802543000df8809c08074e100189080960217d4009608734b9000048807ea414d4004e080082100270080a80258f0000c0b7828007e0d4a3c0066c839d00036087cb1f00006c801843cecc0020080120d2971248028080061f183abc801808385c004e,
  0x8015110b7dc080660808acd00f34c805e080253d014238807408003d70d2290801c0800bf500361880420804ce7011694801a0259a0004c28f57800300800fd115355880a2080010d0bf9dc81160a443b500000880342a7470011a08001cf12fb348096080082706ca508014c72f88001620145c002c08004e10083d48048080555b0054c4814e05c7a8026c0800cf106f80081c80803a6d0004108082023fdc006c080396b05474480d883c4b401460377a80022080010108003a101ccd500140806dcd006d94801808004cd037e5c801e24988000788a30d00078cb8d20001808004c700adb0802a710434003026347c0012086962b000028805805bc08000c02d0f000020dc88c005869a79400840800a496d947c803c0800e6b00207c80e406866400020801241002150813c2d15780204080006b7c0e3081fe0800ffb0011c483660800649003ee88032080013903124c8058,
  0x2b52c001e085d78d0001c080280800665003a508066081a9c9000414804409be8400460811a3d0009308030b0829000143e4dd800288e23a8001817b638001252f11c003e034a48004e0aa494009608005f300e1e080241b0358002a01b1ac011a0523d001d202199c007408210a100007c82f819f6d403da08022ed0cf3a0803402b69800242d23d0000e0826c8f00005c802e0c529800201cb5d8002208087bb00fe3480680a1f8c00040801e0b05565c8030a92054003e0835351000340800a5a55ec007408bcc400062a3bd800420807cdb00049c810e080023b080035f00fde900fc0806df7000560802e0829b550002f4800c6805ec001e027c90003c08006df007c388048a4b9980044080078b1cb6a08126080366d008654809c0800b5702849c8396c777b001cc08002a137f338800201e514002a,
  0x803afd0009b480080863e0b0001dc807e08004cf034720800c080349d0292e880580849f09000048846a08044510110fc812c08007e11cd32c807008000a708003290625d500020805ad302d388802a046eac0022202ef00006066ccc001e08004bd01b4388012080016f0800239011065003208012fd000e2081c8124ed0018a084564001e0805197006a80800c0204780036d3b7bc001e08005810c3e40803e14f71c0052080009d01e2a0800649872c005c08008cb01a19480341f77cc00060800065080044503b5690074190480009c08879df00002880520831ffd00011480da8e23d00198a66b4002a40cd60800267cfa2c002a0804d81011cf88024301510001c2fc9280038091048000608018b9195b2c803408021b3015084806e08c7775000038806c08001611ca0c0801e08037c90510048022246cc000c60857c370000e4804204e51002cc8f22e8002266765c002c,
  0x800e8f0639e480080803a6300053c802a080e143003b08801210ff7c000c0806ff500022c802804944c003c08031db0068ac8044021afc00120808641003fc8800a08008a5001c44805a08001a300c2a08048143430008c080108715768880e40800a930f33b0801e08029ab00079c80400801e0700b51480600800bcf0b268c808609fa95700000880fc08004d5052690801c0870d80020080289701a758802e0800e87004614804e100000b100003d71d6c10002b7e9cc003a080268100136881a00800dab005ba88616d283ac0024082e0c10002c48014088722300002c808e080006b08002a50228310036080067f0034a4801819560c006e0400b8000498697000260801b9d001a2c810c08002cf6c4a4c803826acbc003c43cf7c004c080013908002e3013e8500080789f4000c080406d001a548040438714002408103db00030c8036080075161db50803c0800b7b01981881020e477401160802afb002288804601dcf40018,
  0x5d148001c080286100a4a0804e0803a1500396c80a808113950002f4800221bfb000480a84a0001601e8c4005a08014e30b6b80803008e8600012070e540110082751d000a9481020fb9c80064080001308002b3248791002a088571b000054805a019b48005a2913240008080882100247c802806f93c000c0b385c00560cf650001008016250034b0807e576f84006c08174230008c48042080072702110880a8729d0801280229a801b00867997000028801c02a480023c08005770087c8803408000b5080026b158521000c827ad800560391fc00360801a69001b70803a0824a7300009c804e05ffa0004808003fb3f26d0806c08004c102f058800208015370fbc2c8006086eaad000058804208002950f4b7c809a08ca30005c0864157000028808e0a3704008a080b8a5001e78812e08008e10026448034080033590c8ac85a8082c41900029c8082080e08f0008d0805a,
  0x2dbc40002c080152514c13881d808021af00136882c408010f100ee508080080c4990027b0800c08001af025bc8800608086f500025c8018080069d06dc24800c16d8cc0060073b7c009a086f5350000308234080136d001218813a02d41c0012081423d00343080280801855006900804a0800d2d0044ec806a0813bd1002c88802001aa88000a080041900defc80089a87c400160800bb7042678807e82743c002c0f8dbc006a080aba700b82083921ed57c001208002a500bb58802808025d90235c8800c316890000201b0a40042080016f116f4880040802773000f6080080803a1f0624508010024b1001e20a53d402700802b4b00178c807e08002932855508022c3a6d4001e0803929003f30803c0857241000048802408000e9034350805aa4dfe400840804ffd003c84803c080019108003ad0235450006086d77b0000908014080083f5eb038805a08008c300cd34801e03adc8029a2eafe40276,
  0xaadc0100000c80b083cfbc003c023ad400700853d730001a4810e0806c19000c3080c00805a95008f1080740801c19003bc8801e08024d900cdc480f408000b5020fc480140742b4001e032480000c034b28001808000c106c2f8800408004cd297ff0804408006b91b07888048080119b001aa8804c1cb480009287c6ec037e08014a1094ea081060800095052fbc802a1788000170118d20000c535718008a2efb1c00dc088dc4000e61b9a00360080cdd3001ee080103b7b400014052388001c0de66000ba08e0117000054800608014750964e080260801fff0081ac807001e594004408015b5001714800ab9b66800bc0ebd200052543234003e08000830bbf00816c0806db100472880b6038cd401542367fc002608004cd37f8388154080017508001c9018ae10018a7a690002608005992a2bb4808a0800313005b70800a5f0994001e,
  0x800c7700a9c480400801af300309c80243d4dfc0048097ebcd00000c806606a080014407f6c801fa080efad000134801203fe60001e430c6c003017258c00540800d3f37789c803a080628d005748801210002b30a0dac801804c10400060800011080062b1de909001416f120001228ed7c00c0082982d000cbc814203526801b00801d950188b88302080243d08b1cc8006584b4800040dad000068084fd0b0002f0808208030fb067044802c01cd0c005a08158e10003a080d808016bd007750807ec8f6b4000401c3ec005c721d84000a08021e5007da0802a0807dad01443c800604af400192080a1a500047480de08010e71b2ca08050081db21000440807e1dec7c026e0800de7225588841420a3c0001a95f18c000c03b4a400120801c4500c85080220802e0d00162c80083c5bdc008a01cd68000a08133910001a4802a0800dfd007380801e,
  0x31b4ec0008080033d02083480460800e0901b9d884ee08009f71cee5481fc082a9400365de68800200733a800180e3458009c080062b345fe080185e807000281fe2a0006012786000920f23140028080680301881c80020802ce1004658808e5b6e3c010a08019fd000c5880280800083758e3880500d4ff800be0800ab50aa6f48012080e3fb0013c8800208058a90004c4802a049970001c08003590045d880ae080013705763c82b8081ea4500120c801e0807f6d002670807a1e0ddc000c083550d00014c8006311cf800fc0800745052700800c184838000a08161270012e480620800f0700ad90800a03f48c0006080097153d6f0806e08288c000608000e900fa1880540808fad00266080720800a4901972480100800107084cfc8066080002b08000c50d17910030035df003bc08339130000f88004083461f0007b080b6080029300a24480e80a316401dc08070ed009d04800c,
  0x1bd23c008c0818d570001b485ee08006470024e0803608107d1000d04800a03ebe000060800107013d1c80360801c2b18b1a8806808012cd000c988016b8833c0018034a64002c034fac0024087d41d0000ec804c0805eaf00102c801e080650b00034880f0245388003c08011450487b0800e08301fd00023c8046040488005a0d42440012d96410005c023ee8006a08000e300fdd48104080268f020b84814e085db0900024080140810a6f0007e8800a0d935c0090036e1c00b407e594005096fa6c011450c1c40310081268b00018c80e6080210d007628802808848800c80805cbd00d5b8806608017b902ff6c805208005fb002658804802f1d800429a2c84005a04bc30002608098bf0058e4800c53fe9400340272dc00240e181c003e07a4e0000a08092c30008ac80081bb93c0028080015108002d7029e4500780800a8b01de8c800c,
  0x76f84000401db440090080e4cd0005f48042738168007e0bcdcc00080800d0105e2ac808e0800e59068d3080200802ec10006b08034b62bd800c808268c9000548801c478f800042156ce40036080c1e7000390803208005bf080e34806c0802285000fdc823a08066cd024860800a080686b0006cc8578080594501708480b2080bd0d00085880026c280c000a08009070562208036022cbc009e26f3f80060148708003408096c1000870801808000430800089304fe10024080021d0c5148809008ac0c9000018804e084362b000204801e0800419004c2080029c4abc00180ae6d400a6080015b151fe0800818d730002808160550000c08042020c94003205a1a80036124cb4001c0803ee10029f4805a0808b57004b00805025c6a00022103fd400cc0808d410012cc804a0fc79000c4080f18d000d68802a08004cf00c77480484b7e9c001448ac7c0244,
  0x8002a100b914800a08001510316c880680801dc500b9688028080028303fbb8800e08076730005fc805a637588005e01af1c005c11c8f400582b1b7400323909a000480800f31003a308042080127904a95c803c03974c0046080003b5e7a188054080017f08005cf019c210212080386f00ad3c81ea0802d4307e6488252080c8d5006ccc806824979c001660a5a8001a093b2ff000014800c080259d0017bc800a033df800ba9d6614005608002870162e8801208115ff0001fc8052087ae750000c080140826f8f000778803aaf146c002ac54e700030b61a5000380b000000c00802f11001180810606cb0400082fe4b4004019938c000835abb4000a080394d06ad4080200803533042980807879b110001201e25c054608012d120c260831e054fec003c080036d080048b0048bd000a28a7a8004e136464000264a75800220290340038,
  0x81d3dd00153484f896d90400820a8150001e747aa4004a051640005e19eec4000208002cf005300801e790384008a7b2bd0008808002410afb6080d408165e50000c8801c080080fc354c0802a0802da904b7bc80320800883001ec8801e06cb74001c034c14002a08009250aadc080362507f4000643c5d8003208072fd009844801e033478004e08006852c87b48034074694006e08000df0269f881081a8108006a081127f0030fc827008020ab00d8e4801208bef1b00006080560800c5f001b14862e080079f097c98806e398fb400180803445018ee480040407dc001e3257e80020144718003c0802d9d093cb0801e0807a9b00161c8018080009d07121c802808001b100b6dc80240375b40044062ca400cc0c24651000004802a0266f8007605b2e40026ce3ba0001e0800f070178cc801e08001611d481880161011e40008,
  0x800bdd03ce848096c1cc18006604c5a4000a0621d8002c0450400006081f6ff000c4480ae0800095227fa88010080e9150009d88002415cfc004e08038dd01245880220a626c02fc08002d7054d4c82524904c80048048de8005a1b2a8c00100800151018c54805441bbb4002c090cb8900001c8054080010f21c0bc8010081d9ab0000e4814a0bb2a800f202cac402560823d9500037880240496e000260800d0f27790c800a15e040002408061ff006fa88014080446f00625080700800f25213db0801405ceb80070c29b08003c080025f1f23308044118d4800280801633009ee8803c0804dfb01a220806608005cf0073748384080207d02aa2c81320c5a1800380800eed3dc2b88012b3f26c000c08014e3143cfc800a0800989082308803804daf80012081306d0042d4807e08062ff000508802e86be9c002a080adcb0005b8800c0800089563a308026,
  0x8003ad17dc1480100308040012024f00002a0811821000924802a0800a63b7b1a88006644124001e04689000f0020130001a1c44d4004e0818bf30004a080a6024a74006e504fb8002401d2f001620800dfd010f2484da0747e802a628e63400040e07e400780805fe30006e480140820ce100055480164e9de0003c031a58000801ed8800100800a7f1bb568800c0810b5f0001e08008080135d005dd0805e080271900de3c8012064f5000a231fd3400120803ba700052880020c8894005a04f1900078080214f0039e080be1fb8c4000c1c06bc003008838c01d60f56800012d7ab2c000c08002ab08003290061ad01000800b15024bf4832a83ceb000180814ebb000cc081ac8071180046080028100ea2480326d6e38001c08034ff05c3408126080008307c41c80b4080048b00b2ec80480808551005ed4802c,
  0x809c35001a7c805a08137b90000f080cc08018070033a8805a0e17a4012682b9a8002c256e2000120803bd100058c81ec4fa88401480802e3707edec810221beb000b611849c0030080224b09304c8006084f3910000b8807237522c00341e2724015c08002e300f5f4808408003c706084c80a401dbac007208012230d43c080100811cdb001920804e08005bf1d25fc801e5955a80002b8b7fc001226626000240d4e28002808010e708c0b880380853cc500032881088b0e0800d20800f4707337c84d208005570354c0809ea8109c0052080193123dba0807a05aa0c0004a350b4005608000df016888807808005d579c088803a08003f57a4354802001e3440004a493ac003208001e702ace8801e0801c55001a44802e07aa90005408df32b000018802008003fb0148e8801c082472700009080240800115014b08800e0808ed30063f48010080040f6431ac8014,
  0x1ffc68003611c5d400840800059115b0c80360816a770001f8802c0800acf1fcc30801608009f70017ac804e0807e67002ef880420269dc0038080005302d8fc8058d1fe74001402ef2401d8c56bec003e080531d00c4f080280800f3101ae20803c05155800e60bb174002e08219a1000840802001c70000480800551011cf0804e0854af30002e480040800905010c1480ba17680800cc08005ab00abc083088860d000be05a4ec004e08024f70065e880c00800065028578804e5aa11c010401c3e40042023e70008862f160008408013ff002538803802025800540803259000940804608009f5006d8c8302080156b00437080121029440040096f54000e087421f000070801e0836bab0006dc809a08009ad0018008038090c500042082ad2100007480be080201d00891080c2c0f82c0220083c85100015c80381b59e400528942e8005a,
  0x5e6b000660824f650005dc808a080b813001170813808002950de120808688ba84001040f614008c081ef6b00062c80a812793c000c08041350003d48054080d427003704805808002a1080046301a37d000608015050046b08056080199300f93480300800133018094801004ac64000608000df5573588008080c1ff0010e880ac117e10003808732c5000140813e0802329000ff4824a0800151080040900b97102067234e400ee08001cf01cdb8821608001750580ec80cc0900e77000054802a05b770000c10000134d5d888008080276b0511a8805408c3383000020805a695eac003c01f9f400040801f0d016d7c8006057a20011608100a50001648006080017f2780c88088052d58002c080074f017d8080ca08000b502718c8050a65374001e08005b31008108034080179b0b4588807e08002dd00e01c80200800a5700a99c82ee0800125080043f02ac110378080bb5b0001a0800ac0609c000e0297b0001e08480550004548106,
  0x800611009c1c80d20802285003d3080a0913d70009008046a90004508042651c8400a208003d1324948803c08024af0020d0801e0804243000a1480a806fb64002a080ecbf0002d081e808000e5080030505f0c1011805883000141e7bc8005208003f5c65ebc80860815bb1001fd880060800eb1001a2c8034080055101929c8014080056500f124800a080015b0107b8800820c6c800400800a85001d288036080a09900305480784bf8c40002080141b002698804e1f49d400fa843a3804440800053080018d07c381000e08b046b0000748042080176301d4208070080000d56a00080200804d9b009d40801e08357d900005c804e0803a800e408002410a852080a0081dd590014a0802c081027d000478801c080131900a53080381948a0000408045530017b880088d83a800ae096194012a080457700064880840802ab900def080da0fc11c002a080245f004af880be0806e7b01038c81460801ea100500080b8b940f00270,
  0x5cf618000c080007f72e750800413e9d800066bed4c001208076b50101e8800608006c543d97c805432f364001a080c6a900049080280800a63097920801a080075700701c803c02a724002208003df04c0508072211e9c00021006a8002a23231c002e080092f319ff8802a080170900ecf480140800859003034803008011590012bc82500802803003e1c80a22ac2e80030b524080014020d50001208036af00be7c802434658c004014048400020813987000fa0809019ef4001de027e1c048e0900e800100f631800060823bf100047480e4080349700063c80481ba47c000809703c000408000e50f000c804202e818005c08008530c3410800a083b0db0001a480140800f2500ac94800c103acc0078080539f00040483ea0800aab10a1c88006080014b01a57c80b40803577001f048016080005902a85880449bff5000340815cb50019f8801a,
  0x8199f90014ec8006080555b00051880422a919400700800f7f02706c805003b05c0012080018d029f90807c080006b024c18803009c31800b008079c9000928801008008ef1605d880560804327000ba480460800e87001680800c08001390800581020c59001e01a754002008001610177bc802202fc28003c08007b5004170824801a9600616c1e06c0018103f5c00565390a8009018d5c800280800d870193688074080031d1438408016083fa3f0000548038080017508002d704d08d008224f120001832577000200800971005a7080305bd4500042ab55640006022b400006080575f020ef4800c0800f6b01f924800a08000970b25d88048084278d0001f880b40809d310041d080063db4a40014080008b01ec948004080057718d0d4806c019e84008008004690987c487e40807faf00c594805c022f1c006602aa10002e0800281021c3c802c137d340082083dffd0000d88068,
  0x206b30002408003e5010e88802e42dfec00180445bc006856a03400c404ef54038a1e7e90006e03e774000a080085101d4c0801408049e5000cf88084023db0001004599000c22d22cc002a08177d30025b880d8046d48005e02ebfc008a080052f005ce881fa01b8bc00ae06b498007e6b108c00a60800047080028712e40100060f4e8400480807735006834807a080139d005710803c0816b8300276880229407c400720808f2d000b708012d4e20c0018749d540024a86b64003c947fdc00da080d9eb0009b880720de94c000a211c50019201d5bc04501ad65401881955b4001e0800335021200801e084081300008c803c116c3c00360f99a0003601cc94009001a5fc0016034ba8009c08000c1339a5080262c731c00240806d3100caf4803a021b580092,
  0x7fa10000c08007ed00ade880020cb32400240ad2840024080f155006214802208005cf91c140802447e21800060844d0100003c802009cc4c001c080091d0335f4804823880c008a1c53900096081ce59000384801839183c000608000c1020d78802c080ba2b000310801c08445c10000a88038100002984bc6880880601c800f8109e68002e0807ebb007614812e0803fdd012070826a3e2a8404027f7f98004224afcc00a008886c900003c806e0847d800166dd3f4000608000d3025200802a0813d2f00198c80680e4b14000a02cf58007408006ad00ad20800c7229a800100803c35000c48801a08012b500158c80fa080047f043c8080240800d01002058803608002ab0800623008d9d00240803ae1001fa4803008000a72400e4819e220db802b40898803000080801008001cd02e0e0802a08398990000848024021d140002819d400036624dfc0072,
  0x87bbad0000a8808008005ad0030e8801c087e66b0000308036080068500e214801a185570001608000430d2474806e01e66801de84a1f40042082847b000138801e080089f0f9954808a552708003808014210016b88036080f0430034648012080017b080019100efd9003a2f10e4000e6e67b8000c08002dd080037300a5b10046130944038c079ebc0154757b2400840807f3d002154824e46ac60003a080009502886c800806ba940076021270000c7ae158004a0800355009adc80100847b0700003c80080e6b4c00100984e4001e065da80036182b2c000c0328d40002345790002a08013f3001d4480360801a3f0a0c10800608082bd00073c802e080028d0492788122080485903a174800c11b0b4013e080169f000af08012080cc4d001d0c807c06a29c002008003290b82bc876c0bc754000849598c001c21b04c00a2080009d080035b0473710060,
  0x8048540012080230b000e488024083c353000070806408001010104e8800208026810029cc80f40800ed500f00c803007bf6c007a0800761013ef880cc0800ef90021d082280800dfd0328c082be08155d50004b48066080e537000248804004a118002008829f900002880460804d9b014604800c080006d16c08c801a11092000040430c8002a0a0d4c004e080332500edd8810e08000c708000d307c4c50056171e60002e080016f0a707c800808005bf16dddc802a0534a0001008003cb069b4080180801393035b5080b00801cc9003e30800c09fbe0500000880be08001bb084234815628af10017a01fadc008c080370700cc4480061ffe680034080023b008610803234374400ae0801d23012b908012080035b1d0d8c81b4b6a3e402d211bc00004e080494500ced48048080016f015d2480640849cc000e0801ec5001930808812192000183f357000140800239d942a8802408003296430c080ac,
  0x800191043340808a080387d066ab4808208001190800161020bc9002a08013ed00180c80083dc06c00e20800065085e00809802d190000c08013af000d28804608010f1005cf48032080010d080024104c809006a87123c007208000ef080020b0395710146080b9a10003dc8006415bc8000a07b9540024080004308000538437bd02fa13276803080812af900038880c406d530008a080d2f1001f14804e080021d0385e0800c021108005c08155e30000d0804e52039c003008046d500049c80720941cd7000010805468e49800a008031c7030a3880561fe13400a6080031d09e610803208d0373000014803042bd1c002a01d1c800460802149033c0c802603a760002895b2900480080170f02de10806623fea4000c6c1d4c01320801da7005d4880de08010510036cc802a08e5d8001a087ff430001048012081c339000860800c0990e8008e6551040002081663f0019d8816e0801e2f007b5c8018,
  0x66f60001208002b399780c813a08001eb12a1c880042175c000148a7298036c080d88f0007c0803c08001df009488801c0803c890011108020a9bad0004c08014330502088008025b28000a0800eb9078da4803c0475740050080245f000d0484080d7ce400661515e00058a53cf0000c0800cfb262b788024080049d007590809c0808ff900e058804eaff4dc000601c9b000360800aa918170480661000007100001d747ca9002c0807bf10011e0803608003550425ec8048502414018c06db8c01240789fc0084083167900018c80f00806b2d00aa3480e02d86cc0006080959f00b5f0802221774c003c2a30e400189e0f1c007e0800c890d570880140800f3101660080522a2cf4000208003fb35b7d8803c080f8c9002ea080760807589004d94827808035e70109e4815c0271b401fc05045400021000065290590801c0eb15800a40801d890012d08048,
  0x26278001e0801843014dac81f808aa64007e080266f00d7508030110db0001008044ad0224d080185540a0002c9a3208003a08012b30305ac8032b1c290007608014b100131480200400c4000a0801f0f16c0b0803008053630356d08354d6297800da089030100011c80060804b25006358804608049d3030e64807808005fbbfba34803007266c01c20d09c8037a08016c3002e4c801c3fb2a40012080150b004bd8800e01c13c00060801655001070802e065e2c00f801d99c000c090730300001c800a063198004a6515cc000c2788dc01083201c40004080097708fe74803808030d7001c1c800a9ec3d000260bc5873000004811408039bb0008748214080503f0178a4801e0624a800a40806493000cb0804608000a707644c8026082406500014880340801bd1030e10808a0a820400de081c1bd000de0801a02c894010208020110035f88004,
  0x114438039c2fbaa0004808010854d09d080060802a83011094805c040f0c00120800185065ab880540808687002cc080404db140005a02eefc004a08005d1273c58803c0802cff016a00802a0801e130154cc80240800fd3000eec808a7ecd100024052838000a0887ec5000054804408021b30029d483ca02e848008c06214000160802ac50018fc80060362b80044062e000204080399b00285882ce023cc40116080003b080009566c0b1001c08000fb080011b0260590014080a2790015108004080296f0082688002080013d01d44c80100511bc003c0c26dc006202b0580010080026b067d58801818abd800720d854c003e08023a707e3f8801808001a32109b8802a3f77bc039c0800c95005c7480d86c68bc00a00800ad90028148026080060d06e24080040f2ad8006c0800371588ae080481a7c90002a2b0adc015e63cbc000104b63600014,
  0x8003f100876082ea0804fa5006bbc805808010c9011574805608013eb000e308030080f2f900071080240801727000aa880a0751ba8003c0800269046830805c19b928008e0800f4d383cdc800808006f101cbc48036081dfe10004c080300800c61468760802e01d43c001809812400080800bcf05d3f480184dfd3400d00857ac003008fb28b00003c804e080037107e168809208dc85300007480060800083028bb880ac080002b2e18b0848608003b99f70a48020080279d005f44804c08098a70037a48074080ffa90003f480780338140040080044302b0ec800eadab9800241ae8d00028080005903ba008014080822500024880180800dab001858800c0586300006080a9df002ef48076057b28001878b17800380800d1f1c09b880a23ab5ec00a00800a6f0c30b482f60b64280064164c400018038970009c08004ff109a8880ae080035503af1480140800b9900192480ee0f73c80030,
  0x1e928002e080013d080042702d5dd042c080664d00114c80060717a8003202ab54007208007e10c46a0801022adc0001a08029830045ec801e0818ceb000f50800c0800b57001498800636636400460804255005e2080320211040078033d0c00660805aa3001b808066b0ed2c000608003f19305188016be9d1c0002080064700ff688070087b529000048834844683800240800f4f0099c081620800ac112831c80067370d00020080c4bb0016f08030080080f001db0801c5e363800180800329013758804e08001b710d31c800e0802c69008e90803c0827dbb000788809c08016cf0db380802a08006fb3e644c80300839d610001f4805a8c77d8003c080077304042080121ea9040018080051b00d6b4800c092704001e1a9c18001008006bb013c688002b740ac00c60800a4900d3b8800c08000c701d050808a080187f031f9c800c2c25d4007089ed3404d40800f6b011b5c80ae,
  0x808f230006748036081d7a1000800801c08001ebdaf688803e5721340106580a40000608087b30047f4803c080019101ffa48008080856f00f7ac802a04aee8007602357402ae7853b001722de3c40042080ab71000618800c08005db580410800808006d301bf80805430e4f8006a08083cb00021c82300800b8d003e4481c00800d5500c81c8032090640001875559000700fc6f0008c0800da31ae1d8800a081a1010000cc804a630c100036081895b00186480420800ac174c300801e10c52c00d20804ce7036d60800c0802f7d0004d88058192d0801385fa348008a0803b230025ec800225df5003529f9bc4000227441800161ac16c000e08099d70005e08006d2842c0012080026b029e108012a016bc009a08007eb00ac38803079be5800247ff230005c080060d06213880160838a430006b4806208010030b5478806608004a304c3e4802a,
  0x808eff007abc801208029110279b08048080033700cee080360964340036080009d017f08800408005a70057c082400806d3900024083064306ec0050084b08b0000348006a091a800520801549014eec8026273e48004207f41401360801a7b0109f8828e0823cf900039c804a0800d55090ce8806a0622d4000e0804e95001d4880060a06fc0028063264003c081467b000a5c80b0028dbc000655c7d8000a03b31c007a080006508000e542a1c100160fd614001a087943f0000a0804e482e0400e811538c002608039830067b881c201bbe4011265b98001f24f608c000e081473d001280803026c2a0000c080179b0438088006c11aec00120c03580046087249100002480e0080102b008c4483eea45d100056492364004008bd2cf00005480182b6fa4002008002ef02bcfc80100801aff0379ec800808028ed03b7448004241d940038,
  0x4977c006e08295b70007708006090c53100002c80580802a01003e6480d4080017b013354816220313803a8092345100003882e208cf9d9000034819808013f90034e48058080283d00321c802a081649b002b20800c08754ab0000a8806c0800da34f4070800e080115f024f44800a08007bb01578080300800a7b17fe20801e08001670800251015f6d0066080112d0011888042078b04003e047b48000a0818ebf0000e48008080357102632c803a786d80002a08172670013748036081fcff0000c0803836f9700078080013d06ee6080481e757000de03054403d017244c0012080009535a270802a080029508002f900eb8d002c2e0ab4013008084cd0007ec802a0802d4300a9b0804805e860000208003f50b1c8c8028081e69100141c814408000a30268ec825e192d38007208096310053f480140830b210000ec80220828f3100028880325970bc001608006110553c88074080305900be008016084883f0001ec80560800161040fe8802a,
  0x12f8c4000608016ed2929b0802a08023f300792c80aa0812faf0000c88036053c44000a057258003c08001d37da7b0801e080003b08000970501e5009c07a97c000c1c1d0c0002dbc8c000885550f00032c5579c00ee081485b000270802a080013301bd14c00808070c7007a8c80240800c2504429c80280800e9b001c2c801e0800a750051a88036080051110d78480c008000650ab9b48032cc49a8000a0805fc500ae24802628e1e800d60e148c003c0800f53000f6c806e1481f8008208116f500057c82c608027a70023d881ba08096a100d8b4805a08030d1000510804a067c0c01d8080022d0152ac820608030df00c68080522ab46c000e027040003a2a65f4001e0801e2b000e7080021144f4004e080188f0e89f0802408023630008a8804605a9cc003e729ca0000a2b3fa400eab908080054a6a1f0002c0802c23003d2880460803e2f0146948060,
  0x80fde50054b4802c10001190fbbac80280235d4004e0800f175313a880c6080bee5000b4c812c147b4c01045c9e1c002207a47800080804e5f00228880400800e0900b9b88044105be001240806e801760725b4002a0803afd0066f8801201c0b4002e0803d91041bf8800e080570b01bc64800a0800649002ad880960685a400f208076f1014f7883b80c12d8001426bc000052080059f03bdcc801468e904001c084894005a01eaf800f00763f800502648f800120bce94005e080007f0bb9f880aa0802b330077b48006796828007c1b7770001808056e70133e080020803af3000fdc80b807c9a400b4019c7400f008000890356f4802c08021af0018f480ae080444501a1b080c4080020901e9788014080aee50002c080460801de10242dc800e1e78e806541fb1100076035afc0018080325d0010bc803808082450026d48034,
  0x1adc40028080013d817af4806804f9640018077fd4006a08000d304f72881225cdac4015408009ad01dc1c8072080010f08005f301b259004808dc11b00007880a40854fc10001c0802808004932f5950813408a903f00005880a20800ed500895c801c02297400080800905065234801e08012cd001540802808020ff026250800e98c9ec002e0801c2b00cdc88018c13e180072080046348b7cc80b6082998f00020882820800199056a1c81c2080061f0039b0806c08000671916f88216080115900962c805a5b9058001c273c00000cbab028004e0807e290073bc802a3ad2080038086ddb3000028803a0879f03000054802a08003e51674c0800c073998003c080017b00fdb0804208006478992bc8002101198002210001b7130a648038025c9c012c1c48b4009a0825d3f000288818e05c024001c04275c0062dafab000dc080028101cd588018068b080006081159d00018c8078,
  0x807219003bb4801208005c98b0678800a08019811359848012042ba0007e0800bf5038fac80740801a7d119b1c803c08004e10088cc80769ebe7800320804ec001808bf701000034806a08072cb0074d0803e0802e8503fdcc8016088b48008ab9ea4c00980cd0240246080463301937882200429d8001e080298703494482120822c5b0000f8800a8ada64003e080109d0392d880960800101190c1c80040810651000a5c801a37316000168b1d6c005c081c6db001bdc80100800e170d9a9480320803707006158808e0802333002fc48264412a4c000868326400f6084b3fb00003880700800137087f78803c080001f1c2780800e080110500aebc80061d99f800120e3234004209fa78b0000108076dacfac0026ce7458001e0800301010a548054081a1230000c4802208008150f399080240800139113bf8801a080552b02991480be508098014002dd48019209a560900001c81d4,
  0x8029f3010fe8807e08027c10010f4800c0801df9091f6c8084081f541000164800a12d81800381c1998006c4f0ae0002402fb88005a0c6522d000004801e7a43e800581195080002080078b109f9480402152bc002a38eaa004c80802a4f00ad1082764777d402e206e160001408a478000a0263dc002a08006651697d080180800fd10047a0800211c114007608002a52a2490804a080961f0001b48006aad670004808039b303afc0800a08006bb224e44802c01d4140004080c7bd0001d480744550140030046c0c008e0801aff0011288026025124000a063f18003e08040b10296cc801e089176900011080d8393fa000fcc8d89803fa0805e1b000a14803208000f1023690805423b7f8005a08039eb00046483a6213d680032080059907b77c806408175eb000534802408009350a6044807808380d5000054803608008ef03bef8800e,
  0x81a53d00051c80421be4f000440807cf7000f8880100370380026080221b0266a4802e08001c9075d20800214279c003a07024800140800125b838408016080cdd9000924851e08013490395a8803604a224003a03b6e8003c08002a100d6808008080064745be1082340806dc10031288046bcd12c004427388400a843d1a4002a0800dcd019750802e0807c070019bc80365e8948007e080220304058480cc10044c00a8059c0400080801609003d4c800a15738000143425f8001608031390004ec80023a02e800580802fcf000ca880980802ba30af04880340310e0046e0800137080017f01862501d00800d3d004e64806408053db008f1c8050080103d03e21c800a0802a830106c8802008001991fea18803a082458300032480b60a8409f000008804004a778009243614400600378ac001c08030550655ec80b608001670580c0803621f254001c081c5850008048002,
  0x7832000460943a400181e1ac400f608005a707f008841a0849d5d00012c80c21a648002b0082bffd0000608006081b22d000a5c801e0826fe90000a880140802983001c308054c510b800f603791c0048066ddc004e08005c9008990800a1ec8f4002a09ac680018021d08004408006530c9710800a082b439000abc80a8080009d018204802c0802335081adc804e28df6800340d19d000180802e7f006d20804a080b32d0006d4815c0333c402580800b9b07d654807208008210d1200802821e9d0013a13894402e81166d4006c62717c002a0800ed506314080821c30ec00420800599006b88801e045cb400060823eeb000270805a3e8494004e1971600012080002f08000a30a323d001808000b508007d3020b8d0006048e4000180424b000ae61e81c0018080a7fb00c09c80560801f6700a73881b403cf90000633e6f40018,
  0x368280054080004f0976e0805a06b16c066051fa8c003008006cd7b723c803e0800f7f036890807c08008bd15cbe880380800d030042e88006080c97d0002448004080070908007790025d5004a080d757000200801608079f3000474806e080289f02dc58800a12c5dc00b6080044500bde880760800bb75b0464800c0802c3501146c808a08000658381a0809e0808405011e2480a2080040f0055a08046aca1fc002c01e1240046080060d72e1308080080c6550007f080d010bd50023008006a30036b0806c021d5800640246f0034eb050ec024c0a3e3c003e080042d004b2080120814be70001348028083f53b00009c80120a9a88000204a5dc001c0800755023eec808608004c745b5c080a603d0a400200804b4300055c803c080060d0cab648016089e9e1000030801e08510df0000fc802c08016d302d92c800a080bcf30003a8802008e28d9000028804608017e90083f4809608058f902a5d080aa0800ce32a5d14801e,
  0x803bad000684800c096a5c00380804f09007f1c80545a1d8c005a0e9420007e03af8400706d544400661984980014080730d0079108010080122b003b1080a4080026508003470147390040080f04300019880b40819f250008408048057d50006e0801ad500240480e4020a140004080265300e3c4800646e828002a046bcc00442873bc0088080016101be1c80c808000715a7844835a217ee80132031ebc036c0803df300a5d4800408000c108ac6c800c07b71400f00811d77001f2c8036046fe0001208003f10229448024080071300789c800608282190001c880420800833403e5480020f8720006c1964c800120814f8f0007c48052080018508002d7023281004808002e308002e700b91100481b1e6000260b7907b000004801e095728003a08035c3048d1480a811c7240066080c02f000f78803e1eb434003029460400760815fc50001808038a08a900004,
  0x80c5fb0042c080c610006ad006654800608001010362888032080013908002570d2e1500dc036d14000208007db00804880040803e570040808050080049308d6a08004080f8b30014888086080098f0020b4801c0803821002274803c08007f70022ec8068080cbb3001a6c80060803cbf012ac080c602210c009a08017330469808080081afed001b808016080092f09a1348002028450001841c02000cc08016eb018ef881f008023ef0017b88014080b345000980813207945c01e60816ecd000b9081080818c230014c0822c02e608000e096cac00dc08003cb2ddfa4806e01d4c8000a0801d630028a48042147c60001808001750800191038a310018080120d08814080f0089a6000181000b00080767050004e0d49b40046081489f00010880420802b7b018d8c806008012bf0dd61c8026044308001e082dbd500050c80f003d64c007e02ea60007e39d7bc005e0803f590004f8859c080010f0369708016,
  0x800125038fa08006080013707a82c801e12f5b8000e080227f016f84802e08001df80c160801412564800348308b0002036b75000340809c010037088006080156b062a84801408060ad012a84801c5ffed40042080a6cf000588805a02430c007e0801517235578832c09d8a7700001083ea10c8ec001801cb94002a27f3080004021810002408000952c698880182191380050027d8800220b6a3c011c0819c1f00049481180873cc0044089fbc00280801a03005ab48012080f95f005bb0801e0800c5b0095048018080041900d59c805ad0155000260801bbf00472c801e5e2158003003d228006602b084001e0c8780005e2ac4a4001e0801763000c78802c0807a15004690807c08025cd0005e8856c0d2be001300800133099000800808008232afa10807e0804c8d000be480341aa6e40008080136d008d5c811404ea4c000a,
  0x30f198049202382c001408001eb08006d900997d00240811e2b000724801808001cf08002a10354a5004609c468005c055eb000a8080665b001de0805e13599c00120801ca51266008002080a98b0028e48012139a4800a80804337007c48802e1e39cc0008063cc4003a3a73e800780ce56800201d48c8003c02b60000065c52a4000a0802e930004e0801a0a2694007ca053cc000c072894005a0800c9d0f0ac88078745e780002080b309000404804e0800e2f0b30d887021d960c02162703e80006080134f002564804e16b58000100805c890091e0802c0800aed29aff8801e44fdd400520b99580032277ea4007c027fb400660800005080001d80a001005a0805fbd013d9480201a4434004c0800f5902be9c800c1210ec001208000c7748c98800c0800089083d60801e8be264005a18c450002a0aa0ac001e,
  0x46259800520800aa91523f48026080058f0151b8804c080918500174080060817aa300012c80020800dc767049080f00ac130003a10dc0400121ae5180098ab696800700800869006a9881e20c4664001c144bc400300805d190068c480200800eb101cd9c8006084ea7b000080804c2748780006a9ac7c003c02d384003c08041bd00198c813a080299b024898852c73932001c208000ad2befb4802a0831ead000078802a019f440044084de7500017c802808002094e85a480080ea6bc00180802b4b002384800a090d9a1000018801e1c84d4000813d83c0028080003510b33c808c080176300139c802ab2e2c0001c08085cd00052880ae084cb830001d48056080098f45ad80805e080451300d7948056080163919bbf8807205ed74001c0803cf7004374801ab9ace8005e082b8ad0003b4801e08020fb00e070802a2038bc00e60800a974c62508210668890022c,
  0x800e35572ebc82c0564ecc00420800527006c80801c068a18003c08042cb056490804e08014b1031e0c802c25b74c0012083c71b000238802a02a3bc00dc08001674437cc8038904f0c0070080386f02913c80920805e2b00d2f880060801f6703d2dc8010084f8410001a4806e105a90002822f56000180808d0d00471080125d0bdc002408014a10058a480481f5144003c08038650044ac804a024538000a13b5f4001e0800e17037e1880cc081093d000cc0811c08f488004808000e90c70488022080055d0048b4800602bb48006c12ad10003c752c580398051ff8011402c80001c8080e9b9001550804c12e8c800206b2f78000a0909b40044420644006c0801df5002aac809a0306f0003c7ebda8005a0801ad7063f6c806e244c18003008019150c87588064614040003c0801e4f001ba8803208010bb0fd534804e,
  0x841a402960804819031aa8831c080008308001b703b79101ec5ebb2800623fc334006c082c11f000644800c08fd03300001480220801b6b00f4808012080160f0114248032080565d0045c880c00809127002248803a092b16500000c802a08030e500d170803c08008153de3188044238ab0003409e6b8000e2558a400ca0800295ac8ca8802c0301c000300800469004660800ad8288c017408156230008dc808c080233302b1d4805e0843039000090811c08032ad00e888873808026ad0039f8803c080359b001db080462b63bc0030080e0b9000aec802038525c008208005990056408014081cfd30000c88016035e8c001a08047510005a8802e1cb42c00268a2210001ebfbc0400107dc07c0042172ef001260804bdf001434803208001eb00c100805e1e9a440006080c1790013988002086bf7500008c80300409c40040080051509921c80420d25d00248c7bec0035e,
  0x8008ef0172b4800408137470000fc806cd532f4003091079400c80817ea90003ac811808073e500828c803057e034000e08000430a2ba8802e160e6c0042083dd7b000048807e27a43400e60800125080013700f7d100721feb44003c0801b590432f4805808010b100525c802a082ad85000150803609522db00000c8020080017f17e51c801608001b70402a88042046fbc0074032efc02880802f4b0009bc81b60817a3500019082e2080f2400040be1ac002a507810003008000c50cc630803e0802d3b064d6c803c022c24002e061440004e08083b10009fc8056081500b0002c88006766c7c0082b89458002a0800a6f0c561c800c0800a8b07b11480727e6798001e08005e70d06448158944f5c00be08376af0001b0804e02e0a4000e081ae3100161880760c3f9c00428896c800360802467004b24801a048188001606999c000e8bd4a00076,
  0x8b680100001880080830f790000b880760298ec0192335d48034408010a50015a08004080095f00424880020809665000fac800a080224b11b44080360803aeb0041c480780805cf900570c803eceb50800164f1d9c000608002b303dfb080740db338007e09856c003033586c00360802e2500158083820814c450000b480840331a401520800283080035b007851002a034e7400580866cb900003c8032100001d684598804656025c02f608098fb00085080d86f19c000ea080c905000cec80040816c8b000354806002e2cc001a0808639000bb080280800175191ca0805a0df6bc00d208001b101ec7880ae01fb54002a080060d36ea48805a0801993000bf4802a15a83000aa080035f02e6ac8028080044503420c80984c5a1c005e909180000e1ad94c000cd583b4005e0826c0b00057080140801777021158828608074fb00024c806e0815ad900088081620814fe7000a948174,
  0x302000028080006706ddd0804a0872d75000044805e08945d700006080240988f2700001880500802fb3020c18800a01af64013208002dd0c0300809e08004bd2151d4803408000c7080016106642d00a432cb6c014804152c03c808040db000604802a07e460001e080011928174480b2080003d08002570d0201003c084d4cd000078801217144400184b498c00e40293c4000e790a5000300800b510037d080060cdf84007208083b900220081500800bcb0036a080700800c6d005280805408f355100004880080808321009d48800a081984f00014480260801b55003bd880340809faf00ab0080020802a5500a50481780d479c0002080085f075f88802a050ecc010c028c2c002603c410006c230af801da03f2a401ae08000c507d9b880140563c000ba08012af000c148024080315d001994800408029e300b0dcc066b121f00008080006708000d3123ee14006028b140036082edd10000688010,
  0x8015250ffa688014476c900006080387d0301c48028080ad650012fc801e40ce7800aa09a0c400d0080135d1af154802a5c67f0002c1aa008000a831ad4002c169904007e080de6d000470808208001855bb324816e08001513db5d080080695200004080486d02383880500d39880060080018d0536c8800607306c007e080065338bb70812408018fd072108839eaccd7401eaa23cd8005c08005570461e0804049fc2000260801efd00112c80ee645f78000208005ad0f8c9c801cd446e4000e08002810080608010080002b08002232dec41000e08035dd001aec805e57e8c8005a14b83c00140807f190005e4807e080654b002db080060808b0d00100480ae0803ba7007d98803008056830003c8810e080006b0fa5d480b403ec8c0172080050908aae08020d962e0001c08007e10ca938801a0802cef00250c80040873e850000e48078080a1e300072c806c0803ebd0028148032,
  0x1bf324003c0803c1f01a94c8012080003508000670c6841004808508e5000390801a0915d6300001c800a08162170021a88074445180008806aef00002083e5970000f4808e03123000560822b8300062c801208068110017808034080017f25294881e0045fd80012062ae40176080107b00171880940801bd1000d20853608007730079dc801c20b704000c097efc00560963379000028801c08013f303ee808056089195d0000448004094470d00000c800608002b300b94080b0080b1e5005d2080120351bc00040803b39000d2c803808001af00c78480b4080016724514c80f60800ef935acd0826a01af8c004e08004c10ad200800a0805a2f000b04800e0800cb53e7c10805808000fb08001f7023521001208000bf08000c564c83d001802495400420800053045948802a0800c890179348048020acc007208000357b3d8082222f792403560820d110000d0800c3ea69800a03c44e80014080d6c3003bb080129b33fc006a,
  0x8011270c211c801e05153800222ee1ec0032022b80006c0800373011b4880580938e8006808056750034d880123657f400220807969000840806c04f84800a23f80dc00620241a0001e0c3b3c005202ac0000c8087bb7700007080041582f8005002c48800100683e8004a081949f001444800c15377c00368c125000540801ab10008a88064082e47700006083a8579750031a080bde300019c80220577f8000203436c004c0800cfb0ea0248030123b4c0002080290301dd58804e08007b500a0ac804c0802195006f6c802408015b504ccd4821002eb0c0092bdee78003604988c002a7cf948001208038b700cc148048080027700c47c8022080014b00c72080241b5c88021e080032b006c04822e043d00003acbebe4005608211250008e080940809f050018a880aa080dff3000a9c8228080018508002bd013d2d001c,
  0x212f4000e08000bf1090d8802e0800e7d011694800c08020e7001d4c802c0d8e5c000a08006d9072c78803c6f73200092081897d00062c80520802e2d00a188812c08002e3006fc082a8039fb0004e0800d2b02a81481c022b57c008c6129940028080250100360c803e027790029408001b71b2d088030081478001e706b5c00520b6418007a041494004c201e64003e080007108000e90c9e01004e137f74004008002655ab7248078828bdc001e080041b0072788012080095900567c807808001b10b2ee48072869f40002c08224a50001288034080005311a300806c08004a9064e78803208008f56d96fc806a080007f08000c1023c11024242af34008a0800ab583d5d880120801fe1004e44801608013d90036d88036080ce9900014480cc8d825c0042121680001408004bd1aac588018080dea70078e8803c0a05b0003413ada8015c0307b0056029a5300036,
  0x80139f082aec805e0810e8f000fa88006080b41700072c801e7f8f900008080088300db2080100800503c0b100806605e52400e008187ab0003a48018080425500d75c8004790f44001a32391800a608012af00357c802c5c2dd400340829bc900012c800e11ea60024c038e5800ca0809ac30061d4832a0800b29217f2081080800061080009d0822f10002080493d0011bc800c06bf2400100800fa10191ac80180925a5f00002480d20801091070d4080a8090510009e3b6e0c002802d774003c08001c16d77b48014334354000a081260500051080360801d9900c354805c44df1c001004ac04000e028d3000220800edb2379e480cc0800dab0374f4809e33696802e81f61f8009a3e949c00921b45d000c6080a7b1000b0c825e01ef8802680d5be8002608008f90291ac80c00801f970b038c802251b1a800de0fa4c400480803cf10017048024,
  0x80729b00ce9c800408002877bc2f480fc7bcbac008648470004c608620f300003c804401fb2c001808005810064ac802e9cab60007e08003b91a0934805a0b721000060806ebd00ffb4806808dde401aa080018d32fc8080165a285c002614f2a8001c21dfb00042024354004e8fabd000da1dfd44000c02552c00420800e1d451220809008003350088c0802e08002f5007c5c804abf9c5000240800f53006278800408004a904a400801e06c3b400060800f473cb7d88066081514f001be48002032218000a080604009c080de0b0012b48020305f5c00d26d6d48002a046da402a60802c41008548852808003df005ac8807c0cd71000ae1aefa4000c080035b0057e4802a02ab88003c1461900062b3c3ec000a85ddd80008080c8e30029488018080062f2140188088080023b0551888018080003d94cf688002,
  0x4a2b0003e4d2024005a05488000040804f750003d8813e13eedc000c068db400ea068370001e08003a90d14cc80240801b2f001bcc809e08007c300577080b2070044003e032bf0001c0800529030c7880d40806aa3000770801c08002873e61d88050080026504a85880460816223000294802067964c001e1011100012081384300042486b88b059c005a80518800081688c8000a078324002008023d5000884805e0800a81002028800e08027730146448006080050900382080066f746c00300801813004bac80f008078bf01613c8006397408003a0805e8b018ffc808c04158401b654e6b0002a61a57c000a0800d03002808801e0801159000e94800c08d12c005a081a4c50003608018c3e070001e44b6ec00fe1bb2a8005a1297fc000605b67800100cc28800060909d5300003c8036036720004a,
  0x1d10000cc13bee802ba4c39540264088e1c0004080669b00536480b60800985003188806c9810a0001017cf400056747674003401c0a4008a080010700f9d88012080acd9001fd480a40802dc50b630c8082116dd8007a08002ef00717480782f8a8402160807fcd00023880160801ad700189c803608002690082808056080092505d124805eac9c08000e080014b080020b00c22d001e0800b9b0091c080280956ea1000030806625c0ec001e055b1801b00801f75022548806c067e30008006da50005a08001f3007cac81bc09269ad00001c81e004eba4001008098f900ccb4806608000bf08005f301f339001808012b52a1698801860c25800425a8bd40008087b2c9000094800c16232c00422093d80082080040f00dd04809608015cd17c02881f4cd9150004e087d01500004480420816b9b0003108240080eb6f0007d0827055afb000040d4e98003c,
  0x80103d010d7080080809a0f000ee0801e12d5140012080006d339dc0804608466d300038480500805d4f01ee74800a0800821204180808c03900802280361d8013e15548c022608004c1004fb083fe08006f7003514808825fe9c001810083c00420805b1f000ab0803808030fd056f6080220ce37c000208008ef00615880220806dcf00096c806008008bd079fa4800220d01000120801b31000f8c800a0800347727338803e3b2b8c001c080010108001150454d5001e0e7888000c5421f0002001f930002808012cd018f00802c118c48007c08010850235b0800203ced4003c0867933000034803007177c00640800611096e0480020804c93000da88036ce469400060805b3d0011508004080ff85000288801e080095501ed14800cbaeba400e02fb52c000492a714009208000ef04a2d8805e0800a9f0ee92c81be0802e01063e30803630cb44002a086abc70001908028,
  0x800301139a2080b21f2a2c002a8644f800c82e650800ac080034701d7c0810a08018c105894c80e205ab8800c8d5692800105499a80062080061761b02c802a0803c65000be080282d1ef000a20800595b716bc83780800137080017502b14d024e02558000160800067027cb48084042ec4001e080017f135810802c180000bafc95880181d384800ac08020c504bf3080380803e0f00244080360805e4500f404801e085d82f000068809408005cf0291f080020800119080025f08c7a5010c080013317c9ac803c046ac4002a1463e800086091e800b401b73000dc1e96d8003c0800dcd0052e0809e12dd740036080335b00468880305f9b5801ec038480034c02a4f8018c0801349000bd0802c080145900281880820801763001764801a08137290013c0802808a30790000308024478a8800fe84c4b4004c0da12400300806ffd00d26c80240e66dc001e,
  0x2d79401f2d696a000d24237c40106080281f00f8708054c4c78800060801f3900099c80207e39f4002416403c000a080413b00de60800eb3e2bc000a0803ff10014d08002087a4c500002c80309b8b1c004e080037701c7508040080071f049a108038954200003608018430047bc803a08006850039608066cbfc04012608a6f5500004882ac1735b000141dae0803ca8b6c2c008c05165c0066080036d00ab10804c0803b1b0006188032531b14003a100001313d820802c044678006411dd800014294f3800300801795010ec8806c083a55b0000e08022456e64002a080801d00475880260800aab3dc1848042080b5e7007d68800611a4fc001c4fa76c000202e1f000c408014a100d36880440a44e0001e063cd40006d65fb800042433f0003803fbe0001c0801609003fd880240800061a5ada08020,
  0x54e7c0006505848005c83ad30000aa1748c009e080161b00f460802207af7c002c04a37400180800557004ff4801065def40096080020b9c38e880060804813004a948044082362d0001b4800a0834c450000608078081ab4f0005708024ab9df800200801885002ff880280800ed1030d68806c081900005c2afc88003c08006d9164db080468bc6440090807e34019418d22c01da3ae0e8046602ac6c00180800059038ab480121aa108002608003f580736480060801583023390801008007e17053f08020020510002e08001c91bca148020087e911000064804808262c900109c800a032d900078080048100f0c08008401050000a084954000c0807c8b00606c8008865dbc005246d3d00026022e5c016c080247d00e94c82a20800943002ba880280f2b08004808002410073c8802a0803bc3002cdc809e080fe410004d8823a,
  0x80033b1113b881985178f8036c0529d0000a1928f400740800cfb055744800a030a20008408b56f700001880121302cc002a08002a13ffae0804e080badd0022ec804e129d98001a1760fc0028080673f00c9248018080109300807c80020802b27001bd0800c0800347080051700ce99001e0805ea5002f74811a08001cd09f5188162080020b03572c8132088f74f00004080825cab7c0050080224b06576480040800abd13722c8036080074b008058802408018fd0046208074054848001008006f7021318802a0f15240048cb133c0308086c6df000064823201ce00001a14a47c004c0800d2b00f68480060807eb9000d98803008024bb027ac8801e08004255c06dc803808075f500023c800a6c77e800260814425000cc4804c106ca400020822ffd0000a080522f7c6c007a0811f0b0009f881c80ddc48033605f02c0024080d8bf0013e4821c08056f300d30c802201c5a8002a,
  0x37453c000a0815349000198801e0321fc000c037d340036028a58005a18f80400324273c000d0315d200084080068506445880cc100001f83dc0080060807e010085bc801408132f70001c480ae09d798f00001081f8080007111e780807e030ba400403e567400120800139021a2080f8080ed1f0029b080160882c3900003c804e08033cb003af88054100008b028f8085f0135ca000240800083080008901e8790010026808001a108ca400220806a6900d140807e021b4c007a080b8f70001f080340801b050682c880440800d2b005ce0801608016f702c16c80380ea59c000a08263ff000690801208003d14f8da4803e0905a37000050803a0802f0b00057c8056056a700010062bb0004a0429ac0088ac53b401922097a8005c080079d00521081081e4640000c08005570051b8800a083604300030c800c080bc23000c5480740804b1f00300481a40801d0900388c802a,
  0x801e49079c68800e345d5400220801acf000c188030080041909ee0880020251cc00342ca7bc00382ac1dc008408006fd00464c802408109e70003048010059f04002408000b31f926c814a03aa7000c01076d002c40819009001ba883f608052ff001314805a3b1a3800084db64800f002ca68000c0815b41000440802207da8400660818eb7000ff0800eaa2f84003024869c002e081e8cb000108802c080003b0800139081401001020dba0005a0801a2100b934800c08013930045248012080443b0009308014194a08006608024c500cecc802a0806e81000b38804201c4fc0084921ae4001e080005908000ad9c98210072078b0c009c0807d1b00079480763b6388005a019a34008c0892340118080020b640b6c80380890e5d0000a48028030dec009e68276002bc080f60d0004f8824e0819b9700034480a88301bc00360b77100072,
  0x27730000617cbcc0016080004908003970ddbc9004e08000e569828c808426e8cc0080ac18cc000a0800655048c60803208019db00bf54815c0801f391058a482080804e0b000d1480846839f4020008009715ad63c800cb6caa400240801849004d4480ac08002c569a7ac80bc10708400d208095b700089880c00804285001718819208004430cbca4801020169c0108321594002408004cd03000c800cd84a3400063f9d080090081c2c7000b28801e208dc400aa074278006c08000951597d080041433580054080006d080009706f421001aca4e24000a6e05f8007e15705c00660d0d70003c6482580026037fdc003a08009e30476b8802a030f84005a083cfb30000f0805c03a498024a0800a75004e9c801a080016702e910802209b79c0024082a95f00039c809610ecd8015e080181d041624801e080201d00bb60803c03a3480028,
  0x91c620002008021b3032c20800c12cd78005a0802029002cb4801023eb3c0108080061f0035c480500809b2f000374802e08007db006b588018b8fcc8000808001a35cd53884900eb7580026080c9370009348010080011b13c61480da0802eb7003008811a080008b08002870480ed00b40800cb96e58bc81fc08047b10003cc8012423c90004e36042c006e0801843001198803c08001c101ad4080d63786fc0020081c35b0015348012d6e490000a4f155c0006080009d08001b7035eb100ec2215b8002208097150077dc8014080855d00496c804003ca740012080063d0036d8803c0809c4d0020d0801e080a6d5004f7484b2081a131001730808208005d102bc74802a1e76f80008080035b046bf880123a83ec000a01c11002fa08001b7127344811408001a301db74803c0815e990007a481f408033eb02944c80180804fa5003784803c08000f1080023901498d004216e508000a0801675021eac805c01aa040036,
  0x8003711d42a88084080ac150023c0821a080018507d04c802a15c6a800860803f650003ec80540e005c0034084c39300006c80b0081111700067c81981ca59c010014598c013208005cf010338817a080183702172c80ec0368540022034fc8005c9f092000163b196c0020081937b0002cc807861a95c00281501d4005603f0e8002a2ebb24000a3cb6a00098080548f001a3080901d237001ec231bf801de07d904002a08002c5018df8806c08010bb01d2508060022890006814ef00003420000055a1d88804e080430f0017dc84560800d2d01ad3080b605e4d4003412801c002008004270895048042089df0f00002880300800b290030b8805e091b3c00201e1e5c006c0800335009bec80480800949079a8c808202faf000080803b8902f96082da0826d7900063c80305e2c0c002a719028005c080434f001dc08010,
  0x110550004a193a9c000a090d6801460800cfb19fc3480360797f0002a080560f005ce4800c5c2a84003c08001a5009c748096121d00002e08009230047ac804a09a7293000010801e0802e9700b77c8010080051101a3ac8036096774d00001880800832d970001188022080018500cbf48012080035b08003730109e10122080059581b29c801205ab18003c08000112c6f00803a080069d01d3dc800e2afe50003a662754003054a17c00201a7ee401da081fcd300027883700868f81000198802c0805a85001a50800404d9e801400804cf101ac1880460800a9f010cbc802a080e447001ae880380800151037078800a08006a3014f6480e63684b8002a0d9d84002e38584801e20803437007ea480400800fbb0f6d2c803002b8e400f004e51c00121469a0006c08037f1002d48804a081e92f00016480064f662800101d12e8003c08009c70027908038501d60000c,
  0x801d3900cb588008080464501fa68801802c758002e08008db001f2c8054268a640152283180005808019c71b2790800e05a5e40004d7e2fc000e8002d000060f6724003c5fe874004c073f2c002c2b5e8c002a08006fd02fa588018080c56f00045881143f68300076080110b1fb6e4801e0801b830bbe4880748207e001121e0bac032a0800a6f00166880840802a1d0d07a0800204181c002436dce40016080ab010002588078172fc8003c080083305af0081042e3498013608006830dbf2480ae080034700eeb080680803701001060802208002390d52ac804408002692d5adc81300978cc00600800841aa16e480a2080013706345080021211e400120350a8006c0801307001bd0801624cec4001a076790001e6cb6cc006608012b504b578808408b540032208000c777744483060803229007410801a7ebdac0046,
  0x74424000608003fd02865080422ba57400260d76c00006bce78400244e24f40060081657900125c808452430c003a0800a97102ed08008080438d03b9e0800401bfd8000c08018070d5f0081620440dc00868f5190002e087b4e5000024801a36932000644ebce8006c0802ea30009008458080b9390015b082caa99e74002a0a0988001e0493cc002a0303e8003c080040f179020800a04011c000c08086a5000ef4801a080002b08000c70b8101009a08001250770ac801a0beca800ee0800017a082c481b2409c58001c0801391005be0800c0809c490040088030080dfc30004388014080008320008080180fd0f0008808020e302db40801e0dce24004e72a668000208032d1011e04805a0800d0f681230800409f558010e06c42c01501983540048046fd405422dedb80042080146f0018648006184b880070,
  0xc5cadc002e2fccb8012208956990000dc800402e3d4006c6c699c009c275c64000e1838b000061e3b8c00d2a836a0007c09c406300001880140e45000006080be27001bdc801e229e68003608017f501fad480fa0844b4b0000a8800208005151d1bb4826a3a0d8001ec0adf503000008828ea4341c00d2083d4db000178801025e1c80026080605f001c548030080022302f4a4801c174f0c000608055fd00058880240801c4b09d8f0804e08006651a3094800e08006d9006e08801e1025e4002808001a3a14e34803e0a3c705000010804c08003d1080050b00cfa900cc08000c103c4e0808a0818827000324800c04e36c001a0800883002bc08022278064000659df3000123dbe34002a0800de7101f58802a08092bf0002dc81160802479046348849c080022d0800443021fc10002084c34000a23bde8000c080009d024ff0801802826001581dbed0000a,
  0x811e870001e48072c7d75803e40802fdd00ce00804c6ecd78038c0801b4f0065b0802a08021fb0d9d14801c224d24006608000f1080039702f5f9002a204684006e08010a50054f8801c08000fb115e908030084f0af000030802a25899c000c0564fc0042696b400024085419f0001988008080015b916a388064080321d0026a080de08105cd00078c800608005c906475880200ed72800640820a65000450805c0809fc1003308802e0800bc30a6c5c801e0663000012cc060c000e08002ab0a984080703f10200026107984007008853c300006c80860801efd000e9880ba08068ed0053bc80e40801ec10009f4800a0801639033468803044af4801340ff8f000040801a35001368804208003d1164ae4800e080161b000e08802e08b3b5d0000248068a00cb4001eabc28001d24aaa5c046e08002ef027300809c0800ac1004f08800c028d700018080003b080037109f781006808041ab01b2f08006,
  0x80ef4d004350801a01e1cc000c0311540048088130500016c802e08009ad002e68802a080319f000f24806202fe40024c377de800a2080112d00c814800c08008bd00c62c803008539d1000244806602582000d00802beb0465008036089fc5b000024802408002f90dc4c4800860cb6c005ad8fb18004c0800a39054630800e08032cb049fe480d61f66c800300811ef30012488012090de5d000024800c08021d702f454806e10a450008408013f301215880880801a930ccf48846a9914e400160812dcf001e788018081ca470001f8801a11cefc003a95f94000e008000ad03aa00810008002f5117c008266b513cc00fc49de7c001e080513501c100804c0800c95004f3880485391780080649cb800040800239874cb0806c056e98001a258e8400100803d210006e480741ee164000a18000132ca4988012277d1c0084a60d4c002a0804b49000be8803e,
  0x840c6100003c8018204984000808007eb003a4c803c0803feb003f048034170814001a08004a90072b0802a080bb6d0055cc8058080f5c90010a481b008008dd032acc82d008004fd00cb948078080006b0800905026b2d04620800b8901efa88026048754002a05db48002208391c0002046730002a0801ecb00155c800c0801597003cd480a8083030500043c802a0486a000060942aa1000014803a0810a4100156080726747fc002008562b50001ac800a0848c050000a8800e29ba8c001811276c00120800dbd001928800c0801ea1085b20804c080241702e8a88006080035b7a3f1c8018cbeb9c00b42d7a04001e149ec8030608002876f4efc802071db74004608005db117a50802c2d2bb8003c080044f05074080ba031da400220808af500af9881c8080157d057e88831e0e93dc000608fdcc1000030800e8fe92400c41087140050080c757000854800403324c002a,
  0x2961fc000c080071f02892c8042080008b987f008068080aa4d0019308106085b33900027c82ba080008906f350804c08e1b800140800d2b0017f0804694bd8c00fe08079910056d883760802897001d1c800e0800745007ae0800c08044a1000e48802e080fceb0026ac80360800083187380806e1088d4005e0801d89000978801e0801813198b348002045e48001803a11800720802593000bec806608006df011468802a0801a03002b7c805a080139d001940803a1eae9c0008113fe4000ca95844005a17921000400257700024a5d6380078081cebf00025881023d5294007808039ef001e9c82580199bc03421d7330035408083ed015468800e08002a100eda4802208018b3000948805603094c000c08021b310390c80480e471c00060802273049b688006bfb0dc007e08001250800259021f21001e08023450a830480480802527021ff480422ffa70000a44ab1c000c,
  0x80582700102080061139dc001e0801db31501688024080035f00609080546749880078080021d08003b300d2190062080245f00aebc80de080217d000808809c0418c000be2ad10400b608872c3000038800a1a406c0066083a4a70000a8802603182c00bac8ada8000408001670e7b70801e0810bf5004ddc80300806011004614801208078e50060f0801e0298bc0128024e5c000a0803a51002d90806e08015b5006b8483fc084204700013c801002e0a4013a08021d70244a8805a0255ac00a88fba2c00d891834c00f608015430018e880ae0819ee500052c80280802275000b1c802a0803b2100052881042b5d40003008036e30140608004080036dc5c4788012080002f07335c801e080cac3001158800c080737f0003608012080004308004a303e72500661902900048cdfce000060cdf8c003e080098f0546e8808eba915c006c1c1eec0024086004007a055f780046,
  0x8002f90097bc801ab72960008e03d50c00200f0ebc000a19e5d000d808016db000f0080ae080358100bdcc810a082de71000050801605784c0140080d9ff0064348024080387d00129480220807d090099d881b67c8774055a0802c39000938800a08000b5d18b848012034e00002c08004d5328c588028130ea80056080ea7d00220c803c084aa6b00030480ae8dd1d800661e7934000406dee400180284ac0014bbd81c002e08bd700086080699700023c801c185a24002c24dcdc003a059940001408003f5005138806090cdb800061d5c84012a083619300073880d42895d0001809856001241cc848006608360850000548066080002b080003507e6c10062081afe7000a54804e080021d2625a081b004f7800102090c7c041808017bf039b048002080028701c4f8804890389800060801021019c24802e1b03900018,
  0x87aae5000028805e0809ded00a7c480740297ac003c2f86f40198080722500061c825243fa7800340800025111540803c0800dbd630d688180080cb03000a68806601af7c0084080b69b0099b480a201bcf0000e0847b8d00016c80ca020580000808028ed033fb080d808000bf0259c0813e08005990045dc80fa055e30002603e92c0012049720002a0800eed03cdfc809a08056230005e88030024fa80008b62a3800285ce6f8003008017c91222988132045c6c01fa0800fa1313760825688641c002abe28a0001e0800827007a1c800808014a108b14480100201540014080067902ae0c80a0c1ffec0008080006108002a5090135000a080006b080031d0c9049004408179830000a0803a083cebd00005483da99a2e800240801a171e163080840800e210029a8801c0808215003930800c2d8988001a08101c90010b4801e08037d5001d98800c080067f2e09f08034091632f000018802a,
  0x80b43500b88c8018080c551000ad480987866d400941f209c00ba08358000662bf1c4000208007d3002110814208044c90103d4807e080138b012ed0802a0802acd093fb4800c0b2a4c00300800d87030a8c803206c10000340800047080032b070a89003237a70400300811f51000f0480122c5b5000220809f9100458480440baeb5900000480160800a6f0022f8801208044bd0005f480740807efb00380c803608023f901de40802a08002ab115e1480363f1280001e05d644000c08004c108009250032150018291014002e31b1e004f808000c108001c1073e9100d8080000b08000e5b6400100ae01adfc00b4d9f0a4001242268800020861a2900002c801e02c8d8007e0811fdd00092c81060800d695570d080140800e95099db880c00803b1b006028809408000a76243008084500e98003208008f50046e4803066871c003608008052ec5b8809c06e23000188b256000220800301019bfc8002,
  0x81337900087880160812d6100072c80242444c4004a0800df300bc8080400805d5b019b008024028b78001a080043f0731cc803a0800cbb21c8d0800e0808fef0019ac80beb6cfe8003e08dd64024008870a300006480406868140036084495100027080b008030cb002e30804016f6b00084084e4010000788036c2a7ec004208007cd3ca398803e1eb42c006a0802b990026b8802c0815ea7000290802e080a76f00027c809601b76800724d1a44005a08002bd468450833e08029ed02665c803a080116f02c1008012080067901148480c020682c002c08781e7000094800637e4e8002a080146b012094801e080040f0d7998806a080112700348c805a1ca9a0005c07302800ccaa5b50001858f460004008298cd00036080d264edec001e246600007e035db4007e18bf5800440801e2b093980805a77131400120805461017db886040490200012,
  0x8000290ef7f482fa080e17f005c688024080149f0019d08004080015d0ea5b8801e038064003808043c7003cd4801608000490654f080660800313012eac807e08025e110dbf8801e47c5a4007a08010f10196b880ea3cd694005853310c00244e108c00aa0ec038014a1e3044006005a3ec011e080747b0019c881ee080521502cfcc8046080132d26640082042d51180030080075704b468803606f92400500800cfb008eac801e0800281510650802e01f47c000c10bb34002a08011fb311f888050064d08004e08060f501b90480123b5e2800720804f63031cdc803a08082b1000690846a0800089024964800a0802add0007f880140ad0c0006608016f900191c802412667c00640817eb50001d4802c08001070b33b480280800b5118ceac800c081edeb000084800808029ab0008bc80c64c98e8012c08000f1018470816203784c014408002090189bc809c021b6c0012,
  0x382e00036032e140012080008b119130803608430e5000144800e22c868000c0800515042950800a10109400120800c1101af28800e048584002808ab76900006c80240801ec7003d7480200812aaf000244809a08008ef001c5080c80800e1d008a408132642c4c015433165c03de052968003c080337f003c00800205193400240800b650405f4800602ba68005a1ed01c00722c89f0001e227684002a08000a349c280801852b0d0001ed42c94003a05fa60004208090c10032048002080281b0015b8800c080a351000800805a30bd4c002a08000f10637a88054bad7b000902b1590001208d94150000148004080004908001c1069ccd00304bb67c0116080021d0a205880d02294e800a208076330068c4834a080468b003b0080280417f00006080005308001250578f5002008002a500f06480280816235000dd48116073778008222023c005c,
  0x4f3f3400880813729001dc4804a969730000a464d9c0012026448007e13ffbc004a080065300f518808a080011b0141a4801612ad880008098ff8001e13423c001c080e1e50001bc80180ffa5c0008080063d0a774c803008005d1009c8c80720810b95000440801c080006d080051703dc9900d408012533543e086c40800b15006df880ce7611dc00a80934e400240801381005a2c802e0a426800200840e8f00042880340223e000120819fc10000fc801e76d940006209365c001e080015d0607c0804008126590000c0809008013af00d1a080f0bfc1c0001a09268c00c61327000078080023b068f508030d063d0000a02673c001426519c00280f38f40032305fc00016170bbc007e09baa80078080007108001df056fe903441437e002a608004cd0056248064080c595007344808a08089cf004c68800c6be1a00240,
  0x80427d000500802802e3b000180801a3508d48080080922d0007602aa4400080800b2301792c8006473c780012080708700031c80a82a439c002808014a1011f1c800e0800565680978800a080078b0073bc802608071db001eb8806a08015d7047cc4800e0454d80076020e2c007a01c9e803fa0801d7d0008ac809808108df0001e480789d00dc0294021af401f2084d3110001188052080059f3e87048020139c0c00040801073007e3c80320800c41001d18803409b2800072083d4cf0001ec801407a914000a894f6000540800dd5003d08801e080033b01209c800c0bfd9c000e080042501ded880040b5140005c080299b061aa880641188c0003c08001e7017688803208b6bd30000148072080011536e800805a0b01ac0256080045d04d0a08050080227f001600837208004ff038ac481364e40b0003008003cb072b708012196194005a08023510039a880c2,
  0x2f974001009cc8400020a6c10002a08003fd19ccfc800408027a700360c80180802f09015c3c801e57c138000609a5e403d80802bf300270c85ee1102b0002638d82c006a08001250272708030020370001e08005fb002a0c8030bac714003c66885c000c080366b0181448020080153d011794807e080156b017638800c08a0d81000070800c0807e9b012d8880040804dfb004530801a0802b3d007b7c80300800f17009be48012686668006604bed400a0080065500f15c807e1f6050000c21dba800141e343000c608018df003e54802a049390001e080095f0062fc803c0527740054404204000657a9b8017205c79c005c08174bb00070c800a019c98027e08005ab0190dc80340aa223300000c863c051ccc002c08015650011cc802e08008cb8d5ef880320806d5d001de4802e081c5bf0000a88044a04b60001002a5400020,
  0x8075b9001ba48094739ca40008081cbd90008148018080029366701c80288bfa340060080763d0149dc8024080284900437480688e10e4002e08063b3004b90805008050d5000c1080d008027ef012a50816e29f31c012c7a094c03da1b12e8007207c87400a2023f000040080ebc1000a8080260803c11064ae4802a0360e0013002478000c80e305000060882f6700004480280801a2d080cf480ec080382105e844800401bbc40012080b5df002430800813c1800022026ff4000e028ee000520258b400780da73c006e0307f0011a080b7cb003eb48052080002b08000e3077d19060e09c22c00240c781c004608005990037c8805a080103d266b14804e9b7b8800420faee4002c0815d130001c48060b8cc9c006c5b4b9c00160ab7c8006c8144a0002608005cb002c74810e0803e050030e8804e082baf30006148024,
  0x3d5b80016b428d4015e08005d502c4d080d0080b4bf0069f0802a8bd2a40002080b393005dc8800608052eb000884800c7ecd1c01740d3484000a01de6800ec3f9d00024626296c031e326e28003408026150082b0801e7142f4000808008f501e6f480220e27400078033e70003c71b8d8006c08077b90045008006080299b04a9c480867dca880046081abc300066c803205c6d80024080175d007d908010080055d40131080080805b1f000880800605930c0034080089f0069b480c2082a8390000f8802208006230350948476031a38000a08022f700387c80441a0104000a080004705473880c0080044f0061f880c80851a6f000118811a1a8c64002e1f58280036080422300a404801a08001eb080069d00b9d900040800bb7001da0800c414e580024080004726ac0080026f489400a60806b590008d0805c17720800ac08521f50001208032,
  0x800065080076103f0fd008a080399506d8188474080018d12c450801a080067f0c93bc80180d17dc001601de20002a2bf47c00840800b4709dd048012103da0001a1b86b4008e08001e70386d080260bb87ff0000048024085009500011c804e0800595003fe080a0080f8cb001f20800808003cb1193b0801e49bb3c001e0802a01055b68800a08026cb012f848050080ffa700017c80e401c2f40066080118d028af08018080085300922080120800e350019cc81740802c77000cd48010072f2400d408013690af7ec8082030df80182029d7c00600295ac007c086bde500002480321f7888004c0800be123ed70803806c3e000300800fe903ea40808e0801fd3029c3481f2080939700084084140b1b5800200800bdd002758807208029c300cf8c80520802fdd02eef080120800abd01b9fc8018b9f1840032080975100dd0880b2080082104536c800208020e7085790800c0800061127688801008013eb0119b88050,
  0x57ef4002a080260f00d470801a01bfa40028080125f00330c802c080389900577c8070080047f037f4480aa08000c702636080ae2232dc0016080006d0b65f8803c0bf5e0001e0878e750000b48012080690d000240807808000bf080030102f97100183203a00006038a6c0014ac8364005e081c03d000150800626c88c0020080199700274c801c0800dc7001ac4801e0822505000630811a080122303af5c80120802a1d0031f88326080011b0e7934829266b268009c4fdcd000020802a9d0402a480368bf580002801e9f0009203d1e4002a37c9d80214080044fcf00908044d649c800100801345017298803667e084008a0806401000348803e05dfa400060d03a00048c08690005801aa6000149b5f58002e0a449c002c0808f5300160c800c0259040012103978001e617c14007e08027530f17f08082080afab0001748330,
  0x8064db000a4480080b578c000a1eca9800b696db2c006c0e8a84017808065a10003cc80aa0802a89000650806a0803b2d01e6e480140b8d1c90000048006373b88000c06ac300046080183702721c8008080b915000c1c80820810c670013b0800e08022ed001b04800a08493010000c080260d9c0400a008023b106a86c809c08011470472ec81fa0800e8f0071d880be7c2f2400f0100007f2632a482a2080207700e96880960bb8d400be0803c430009c081560802ccf035fac802c0871ac000602a4900054340658004001d118007e08006fd002844804e15bd300098080039747b840802408b121b000028806408000e50800209010d1100900851b59000030802c080006702e468809008075f5000d188058080074b205698806c080a897000750807404b12800c60c07de5000004826a01eb6800a20ac7d4042c09a330f00001480ea3078c800400778680024c404d00006,
  0x8620d8001e087664001008022910240cc80980dc18c001e0f5b70008e2ab4fc0078082a52d0000e4823408015c501437c86b0081189d0029a480a20805453000ab8800c0801591000f80802e1386840008080020b08006650078ed00100823bf7000204800e147b1800040800685004a70800808000e508001e71778c10094081cc33000e5880502d9ae800701415b8000e11ca44007208026c90a8158801608000c10c2a24802a0802a130be7b8807808003370440288078080510d0002e8805602102c01380800ab50148848192084c74b00003881862f61a4002408181010003c480060803e57007108808202ae4c001e0803a03008d78800608006414ef5ac810e08000590c05d0823a080006d3bcbbc82420802cff0585c8801008000a7080010f05deb900960a9296d00000c801e08174c5002b5080607901d000120321e400183e523c00620815f23000a28802a680e54003a080009503f93081d00800bfb011890800a,
  0x80d34b00029480c60804bad00ae488006c6872400380811d4d000adc80480800d4f00749c8076080094d001b30823c174e38011e4d47740450034c4401140834f090005c48002080ac270037f080040a31580032025da400405f55fc0024080291100ce1c801e01ed80002c3abea8002e098320900000c806e0800709005db080061998bc0030080e2bb00115480deb24b480004080443f0006c08008080037100c43080480795a0002808005cf321c9080323161bc00060800b23026de0800408018131c0398801e0279b400e00227fc001608012b300645080020801d630056bc80460811e001ca5220ec00340a1ffc700000c83cc0801f5101379481bebbed100102081810d0001c4809c0356cc009c080015b3597ec8082d5df68000854b218002208007bb527d9c8150668574002a0801d35003390801804b2a0000e0801d990043cc8006,
  0x80b6330006b8801c080014b05e200800c0f2b98005c08017e90849d08030049070000a25155c0014b420bc001808002d73113cc80f4080582d0030b480182c4b94000208dcf7b000058801e1bc3a4004c08001a301c14c80660800be1004368806008019b102da68809c080160f05bc50804408000fb080016105411900885742d8002008019ed07afa8800a100004f2e6ecc8018080067f00678c801a8afca000b22fde7c00e6092f523000010805208becd300003c810403af0c01da086e4d10000b0860008000bf029ef08004082d1b1000108801898f2c8000608003a900ae0c8068903adc0052987b280002081bfe30010e4804c0801fbb01d0348050655f940040080555b01eb34800c95c79c0056071ae8005e080045d04b8dc800e08083570014c08034022f380008080004308000471ac769008e08002a111187c801214c5c801220c1a49d00000480160811f75000438806c0bf1c00066,
  0x277f3800060802ec3003a448006085ec490000c0800808006793a5a30801608004cf13bcfc80e015865400481a51bc006c07d5f4001e08013bb000ce0800c082069b000b68801c01d670005401f6380044082f86f000460803008121c1001840802408002e75101b8801808001fdb1dc18810608119a500074482d008abe6500003c820a18b958034a080017f0d0984806a43f26000320800bf554a31c80400b5d7c001a02ce480004757f80000823b8d00012080044954437c800a2b2ca8005408009eb3b445080ccc6ade80042080321501bdec800e08005ab004408800a093602500000c809208894af000020801212431c00120802089001bf8801c080007f08002ab062a6100a404868800123086e40078085352100006480304a24bc003c0800eef0022e4812c08039bf006394806a080055700984081340800b9359919884f6020cf40062770fd8001e0800241007094805a,
  0x815e510007dc80460800c07030db0803e0f9e5c00464c5b58003c208d70001859c1c0005608018fd0c2d1c800c2bb3740066099d02100001080d808004bd00d700802208008c32e1154801e22a580000e440e9c002204c1a005ee789f24016a08029470d913080c408050e300d3388066080037104167c803e032c60007e081517f0000bc80e2082ea390002a080a80801867000bd0806e01ae1c001e08070e500360880340802c930a9410804a045d7c000a0691c80014026cc00018181a90001c0802bbd000618800c08181b1000240801e08c067d00008480200c21a9f000004803608006f111b8388046080058f006bf480aa080061f1a78f8800c080083301022080d6080078d26ddd48092080201d123d1083240842b77000218820802d3a8004e080280d015d5c80241500e40114081a747000234804407d36c00a66be0980072080094f041c4c80d808000ef46ebf48036,
  0x8066f500d6148006080010f08002f50163c90002080636d00a174806a08001a503f36080600800bb90037e0808c0ef6d800be0821523000864800e0802f7d00b7d080840802ecd037ac8807208015cd000fd48024080014b0506cc801808501bf0000448018413e7c000c39ae04000a088950002a035814009e9f02e0002808051a10004b0806209fa34002e08003c701d4f0807e1c947c002a18dce0006e0807393000344807808039cd001f9480a0080215f005e8c8128080043f6599d48070080035f00a6a481ac080017b0d5d94802e080105100fbd081282fed6000660806c31002b6480483023e4004e23bf780124080009708005ad01c9e100ae0834c730002c480d2c77e20013809411000c2080258100263c810c0802db3011fc480b604298800120801f7b000a6c813e080018d01d0d8805205d84c009e0a9448005201d97c02b402d47c00580814ea30007ec80200939dad00001c8018,
  0x8005fb002568807a0800f4d00a2bc80160800d69009a688050085cb670002688030268388007870e4280076080003d08000977e306d000619b51001327447bc000e0800139012a10800602263c00122e6dc000ac08f3b80030090890b0000488056a1c7ac000a080377f012fd880140800805002de08004080114500ca98809c049ce001860943b4f00002484020800ec301c4d082de08061570039f48022032a30002c58a788001c080002f07e54080360805b01000354800e08017d5000db8802a080124701f874811a0807ea70058d0800c1c98f80022a3fb3c000c081ea010006cc802c080298f03701c8030a257940012080c509000460801e080774b0069dc801809dde4009a0800ac100204080380810f3f00097080220f1584009c080030100e6c4801a08017bf000fa08034022e780030080010d0ea3a881f202c46c05184189c4006608198670005a880ae045aac004c,
  0x81906700164081180806c8f009ff08008080006108004190c3581007608207d100012c809e0517d8017408016330019f08022080386f0268748006280320002a135f8400480cfa5c018e13bfe0040c08003590094c880020800905003674804008001bb01d214801a02b9300036083c815000164805804ea7400060d7da8002418b2200086080010112392c80060803541000aa8805a080014b02f8cc824402007c00685bef7c002208015cd006d688024080001d0800071132991002a01ebf4009601b5d00188074aa000dc08099310007c8800207e9340010081d12f0005dc803222c720003a138414009c0224c4001e16cb180008ad8558006408000170df860833c07339800020802a8b0005748078044d1401320bab5002520800761005f9c800636ec2000be99afbc001e558cd800200800fef009cb8801c0800905009b70803c,
  0xb384b9000008810e21521c002446cedc009c65911c004608052730108f0803255097c001c0812721001794804408010f30081c4804608007555616c080440800e7100167881bad0a73c003e08018b9060fe8803a080ca93003a5c8008d7607400401135a400320806d3900826080a608cba0b00006c80f00e613c00500800b1503edbc8172079710019a9b478400fc0805bb102464482440800529037a6481d6d2ac30000c084dda100036880103ab5b800a208004cf0049d4802a0800119670800800208088ed00025c804212bc68007015fd68008a0807efb001a04802c050a7400060802615008b60800ad6ac0400025b61a8000a9fe61c001472499c025601cb6000300800191080028102f6410024080a9fd0005e8801e0a84d7d00000c8032088debf0000f8807e080214f15799480040800067213954804a0c53c000220d241400788602ec01a6,
  0xc35380024080011b055340807608006d9005fc48012080005308004c703ae31002c0800b6509590880040bb050007a16cdbc005a019d98004808024f5003ba8800c08018c1121780800a242cac0012080092b5ef698806e034f7c0012082268b00089880780815dbd0007a880540365500058026d00000816a350013604ccd4000e0802d3b00a1a880d61e6bdc011001fcac010e08000650800233042b810108080a5a9004f90839613c59400d81a1a240022080024bc1cd10800613d9940066080009501cea8803c080008b08000ad21de01005008013431063a080580c2490008c0803145002048818008000e500fe18801ccc8760002608005fb1c4d04802e4d98f800060803fbf0016bc800c0f54b40030080136d18b94c8018d57c5c007218d0200018d25a9000743ef218000c0803a03003bb080e87c9ce00084084642d0000d88126090564031a,
  0x50c6e400941ecfb4003c0844ec007823d114001e092a780030080b755002148801e080077301449c80780800089a8bf4c800e08004cd0082d0808808010a30014a081cab3d25c00cc080059f44bd74824c081fd0300008c82501a3ba4004e080728f0032a0800e08552d900005c81203bce1c0196080024104d98880f62235fc0038588eb4002205ae58000e081e26f000694800a102d08001e230934003226ed18002a0f58ac00280800d2d39024c8072080039700a1a0803603b6f400020801069000d7080300803c890003d080180e5160004202c6fc0046080e423005e5080140aac83b000008801e0800757208ff48072079628002e0800425cd3a7c833605a78001ce01d004015c2cce8c00020ab6a770000088078080157d0ee738801e0c0f64001e57a3c000060800373043804803c37ada4001808436730000ac8042,
  0x8bf88100009c801804ab7400360801655071580803219dabc0052080913d0007688038080013905d4a880c6224eac011e0f024000260c904c00125d7c30046e1dbbdc03960e3f18001c100000d6b6430800c02c77800420885b6100009c8020031dbc0066022d3800520805d5b001a6480240394a4001e0800059c491408030652da00020a44ca000d276161400040806c9100098480d8049494000808366c1000674804c15f06c0042287f5800264f697c000408004b129fc1c80020801a17003ec0807201b734011428a5cc02b808001af2a2d44803a08001c100d3508006020f7c0036835f980458100000d5da6d8814a080040f03c35c80700801afb0d440c801a033980001e494bcc001e08046c90003c8801608006ad18e28c802a08000e3080013d04a5c9008c0e9fb000280cbe20002a2f9eec0014,
  0xc12987000004806a0815e1b000270801e0245ac00740a05a6f0000148022080145901750880424db0d403b0081330f0000d4802808004cd0035dc8038100003d4764f4801e059df8001c0661b001b00816a51000a5080024f30cc00a608009eba4d060800c0316c800120b126400140893c070000bc803402a9cc0062080299b07c6d08004080eb810005588134081920024c0800dff00779880040800209017a0080020807dd5000acc80360800f950015708010033a5000080802fa50035e080640eff5800080800065080059902d2a9005464756000040800bb7124fc8801e0801e1718cd1480f20e4bd8068e08049730173c4800e245a80001c0807dbf001d88800c08c8a65000030800808077d5003520807c08053ab0095e880c6d63be4001a22f4c800163cd8cc000808008e119c0f480240800259007834803a025b30001a985c54000ab9b1e800020d118c0004,
  0x52116400460803173001bf0808c98ac2805320804325005c64810a080062f0369208016083bccf00018c80420268b000a408062ff0086c88010034de8001407e7a000700800293009240813a02314c00306591440006080181d00dd208034051c48006c492660002a058aac0032ad3f18005408002f9009ac0801c15ec8800301166880020d5a9b8004e08016af004f4c80340800e5700659481b81769cc010073bc6c00ea0800d2d023a6083845c2db8013e0804d8100998480023952b8001c08002ab13e6608008060e9000600811f6f000a9080a00800029064ef0801a080010d01e62c80540816889000134800605b798002208007cd00356480f60800067080013704c609005408ec737000030807801db2000266ea6340024034f0c00fc080358d0021d480be080160f008e0882300803c1f0102e8804e082642f0002b480065cf9f00036,
  0x8032cf00138c807e080022d020cd0803008007e1006e708104080dc8003008008bf01b7d8808e0372840050080d82500016c805a1d264800a2bf5f9401480efe8c003808001c1a3479480044b1d94006c2bf5fc00080800e1d002f5c801e7a2888001608477f10000b480ae08029bf00210080548c79a8002408033730032708026080222b004d148052c002a000600810b25004560802a691bfc003c0801f910009b48026396868014e08054f70017f482484b2b7c034c080922100b22c802a07e150006e072184000639f7d8008e12657c00120800e9b4d2a8881b608000f1047ebc8002bd4778001609ab63300000c80020803ffd0004488022080675b001ac4807230c24000061ab4c4001a0800c9d24d00080220800d79012c9c802008018710206d4800c08083330090348016080028314695880560606bc00c0135134000a0850e55000048803e,
  0x801b7f00310c800608c8b910000688010223308008c080008b08001fd200961000ad273a4002608a94a1000040807e0bc50e9000004805208000b306a860804ea53c84004808009550356c4818e0a5a84f00000880d60800c5b0106748008be675c00b208084ef000f18801426e13000160ad304000204f1e0008e080042d0f58ec80da0800c950047b0840e0800a395117ec813e031d78005e08000c504401c8026080ea6d0009b0807c080630500145880141bbff00006022c5400220800199027a80800e08013f3000b148034080024b01746c80660800aab0032d0804e79674c004804dbec0042080028308004fd00c48100c00801e2f03de00806801ad7001660805d41001b54800808000f114e72c800a08011a70e13c0804e08013af025344803e08000e501a9c880220801613055c2c82ea08001b10185b082643a59380010081b1210001c8800208008530093bc804008009eb0066b48018080026b7e4df4809c07eb4c0108,
  0x8005650a2dec803812ca6400843044bc0042080363b000c88804608002090aee4c801808014990eefec8002080db8f000a18801808005510034b88046084a52d000054800601af7000b44c1a7800540df1400018080887b0003f0802a01bb4c008c08006a1022f0480641923e4008608f21eb000010839005f870012c0d3658006c0800095080015103bf0100823162cc0048819174005a08001b10246a880e607cf9c014208000e502f538803003d9c800662db88c0020230264001c040dac00a20220800014080b7a9001948802808331cf0001988036080d98100044480567444f0001e03284c0028081916b0022bc803c28944c00680800c7300826c80482103f4005e0800443007b90806208083ff001f4c802a080184d017ac8813c080033d35fac084080d3e300098080007115f20080042f2098000e035414000a080153d006bb88032,
  0x2013840186080031d363900819202e2fc00e00804eaf00412c801208000e5027a288034b60f7001d6080a6cf005e3c801010000430f2f1c805c032f9c004c0800bfb423924800e449bb8001208027ef058804802a0800d4f0015208010080002908002bd2520c100ba08005e7004aac846e080013d01eb1080f00801021001bf0800e0800edb092134801c08000fb01acac80860807b5f016f70803a10d544001407a824001c253adc0032080125f02b6888018080042d2ad498805808017271d041880140800ed5003dd0802816fc2000020800955001c7c8028080655f00501c80080f9c4400060800d8d20b0d0807e085f79100023c803a571ec0001a169da40006cff38000060800ac10120ac801e090803b0000288022187ac40080026f14046208021dd01ae1082b2d1b8dc000a0802da901f4b88012324da4001e080612d00409880d2070824003208004fdd3921081149f5ac8006a,
  0x30205800086584f800120828d6300010480162ac31800660326dc000e0800025164660800c086a81d0001b88012080f2a70009ac8048040ccc007c081ed6d00057c80560451f000700800923031530833c08001cd8d60a880120801da50230f4809201cd30008a2eef2c010650e9b00014029f4800120a53a4005208003df0da4008006080022d381e04803208002bd072f108190081e4450004b08404304e0800540803fad0029c080300213e0001c08006c50431b880021cbd9400709663cc0006080415902e2d88084050190000e0443140094b083d40060081826f001aac802408001617c8ec48012080033b957b4080f8943c70004808003fb008bc0822808007d300863080c408169a50001688068d05da8005e2b7034003608742810001b0800808000970672a080160802b55000aec801aab500000701eee20007a036f7c0010,
  0x9fa0ec00489f698400d4992084005e08001190684f0803608000bf110fac80140806b9f00567480520800d4f0e5ff8801808000e5211f68801a980dbc001c7e41ac001e080011b06ee808038081a305000310802a03ae44003a0800cfb03efe88066080039702a3b480b60411d00444032648004608003a90187bc8030cdc10400480800d3f32e194805408000c504281c800e08001850fc8f8800c0800b93001690808a08007276eac0480580770c4000c0803dc101f2b48002080155f05a430803a08bf2870000248024038c4c0002395030009a73482c0036787c500072093f24005c01b77c009a91326000e60ba5ec019e080187d0044a8808408023b10050b0801008000b3080051b0168f100540897f8d0000a88164741f8000280805ced023910806e08010c900f514804608025190fb0b8801e4a2a7c0014080059900d64c8226080312d0037c883c208004b1022bac8016,
  0x12520c005a80c620002208082b10005c4800608004cf0f81f0805608003b3004e5c80b8080001374c13c802c08283450004fc800a0800265038ad88048080006702c178801e0802209009b64801e0803023000780800e081ade3000164809c6e012c01ba28f638002008003cb069878804620c70c004e9ae81003c8080336b0008c0809a080091d006b4c81640803d210008d480f43e6b440068080c61300019c80b81cdd3c00209b112400780bc35c0018103b7c00a62ef5f000080c8b60000a0a9a70100000c8012080319100052880623bd584000c080007f043f1c80ee0371d000060a2bf40054aeba9c00141342e4005e2556d8003206442c001c080166f0c527480c808013d500382c872603cbe000185c4b50001808075eb002c8080a06726c000240801e9509b86880127f9aac000c87ae54001802b1dc0084,
  0x82c93b0001d48006080b01b00021080420802b310c3324800e080018d080029501e9710028024b40005c0800683003b38804e080408702251c81e608008bd019420803a062e14056a08003370863b8800c0198c000aa0807d7701230480540802a1d004124802408012df121a248016080aa47002070804e080009d058494801814919c001842b07c010e23adf8007a35140c0018aa1e5c002408042850065a4801c080077308007c3002d0d002a0800199070bc0802a7d853c0020080dbeb0044cc801c0800ae7006c9c802003c004004e0ef338004e0806d0f0015f4801617cb50005a08019c70014f4801208004ff0063d880e04e1ac8011e082de750006cc807a08012290306e8801e03eadc000a0800737064038863e08132af00017c807c080038f07a1b480cc042dd4005617cb0000b4025658004c114900008c080141b003a48803a0800d2b006da4802a080403f02ce20802a08019b1000e7c805c,
  0x804445000364833a0808d710005e88150071bc800b408007550034208032080a140018afa20c0088081e0a90011c4801a080222b026db88090080c1db000188800a04af94000608000710d63f880080a0d397000008802408102f5000610811408000a308003a9031f8900d008045c7019158800c080281b008d9080481b62400056139454001e08002a50a0568802837c0c80048080067fa4887880deccbc6400620806e9f002648800a08001c900f30c80080abd640006080188f03c338809a08007f7074ebc80240800083049a948024080028708007c9007405026608002bd016fe885ce0803cd1023ab4804e085080003ea9b71c002803e6ac002008000b5015b0c80120806d7f00997080308578f000220b0754000cabe7cc001829964c019a080430700731080480800f290078a0803a080260b01125c802c0802afb0029bc80420843105000530800a080033543610480aa15a598001004a83800c6,
  0xa2a8af000008800408001b709f0f0808c0809793001bc880100809ba70003188104023ed001980a6d00000608675b300004c800a0581a0003c08003b907156880240560a000807c11a000840806113000c2880a603e9f4009608015670041a081522c9a2c000a0c97c8003208003970654ec8034080722500dfd480480abce40050080043f02585c838e01e1b0014c08019c70695d88088080d74d002508803c080010f00d110802a08106d90001d4803835bf9400700800b23006144803008001a504ac4c80c84e08bc0162669d48005a3c7eec002a0ce0f000c413e6d8024204e01c0024064f24001008029870015cc801866ae840036080088328d940800e4f15ac001e0f8698003c019c10003404db68001e083ed400421037b80138080017f01366880620805029004f4c800a08001cf08002a500f001008c02c7b80066,
  0xb8f44801f8,
]

theorem S0 : RSFrame.seg 52065163000000 52065163997624 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400451540100115554115410115510410555551515451154514511554111514515414514551555415545114555400550555515515514514504455551554514451515554150515415515455114555551554554554555114514515555415055504550555551554515155414555550554515555555555555551554555555555555554551555515555555415555554515555515515554555554555555555555504554455555555554515555515555555515555555555554555555555555555555555554551555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065162991808 0x0 D0 7597 = true := by decide +kernel

theorem F : RSFrame.finOK 52065163000000 52065164000000 52065163997624 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400451540100115554115410115510410555551515451154514511554111514515414514551555415545114555400550555515515514514504455551554514451515554150515415515455114555551554554554555114514515555415055504550555551554515155414555550554515555555555555551554555555555555554551555515555555415555554515555515515554555554555555555555504554455555555554515555515555555515555555555554555555555555555555555554551555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065163 * 1000000 ≤ n → n < 52065164 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065163000000 52065162991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065163 <= b) (hhi : b < 52065164) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065163 52065164 RSData.cov b hb hlo hhi
