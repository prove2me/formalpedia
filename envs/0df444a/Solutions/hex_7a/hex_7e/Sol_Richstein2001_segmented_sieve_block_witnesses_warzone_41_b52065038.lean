-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065038
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:45.64361+00:00
-- url     : https://prove2.me/submissions/0bf83c5a-5373-4685-95d5-83af29a284c5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065038. Every even n in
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
  0x805a17009ba0800808000ef025ff08010970650005403e3880006080dd69000e7c801a081e7930000c8805e0322ec00260803d1f00ebc0801c08003f512a72880180847f800060802a6b001a04804a0806b2300365880180803f0d001498800c0b1a300004080034701e798803608000611624a48074176f6c040c0847e9700003c852802de4c006e08008db00c0d0803a08005930035dc800c08061b500ad34800c0932c5300000c8008081e67f0001cc804e081be17000400801e0806fe30002fc80040800871006bdc8014080487900278c801603d3f8000e04430c001008002a10305048068086c3c00180800ab5036aac80c0080dde9006ab4801e080009d03bd5080060800e956bd67c801e0801f51003db880040801e0104b12080080801c2d0033d0803a1947cc00129f2328000208054190308548004504744004a081903300107880660800611082924803008128c00de0800a75790e5080ae0800e6b05dbb495ce,
  0x1db080002002d6400012d41cd401065db1f000480ea780000c032d18001a0808d2300024480463599b800320ad3a401300cf57c04ec08000b306d2fc80f009d5b4d00000c801a08e33bd000028800c02b960003008002e3137180800a0f58d4004a90ce680006082e7400304a3e9c005a08008410028b880241b25f00010080006508003b9080071005a7f022400fc1ff62c006e04fa9800a808041ef00fc08806c08015cd002420804008008cb007b6080b604bdf4002e08110830029b880b694727c0024081a1970002ec811e16b948017608020ff003af4805410ca8c049c0800a130964bc80840803feb00048c8074082a8e700008c80040835cbf0000cc803816f724000a08018b900276080180842f19000210806840072000480403d00078100001308000bf5330e100043d58280060080006d080011b15da89001427ca900028,
  0xbd66c000021104bc0090450afc000a0800281080035900b32900e608006170089248016080096b2d4bf0809e08085a5001cf484d8080aa1700075c8006080d2f1000318806e5660ec002408001cf7836c4801e08005c900eb7880460803c97001a7c80a80802513001224815e5c04a000fa0834a6b000174801402cffc002a08007790118f0808294884c005c0824df30001348042081317b002050802a0836df7000154805e6a6b60004e08002c5015ad4806608109e70046f880f80808fe1000a4880d0084743b000078817c08043a90036b0803a3149dc01fa08000ef0118d882c4281f0000160f19d40018880ddc007a080fbc5000550808259c16c0036080101f002f40801a0aaadc001c0800ab5005d3c801e7c8d38004a0b2a2c0034084b46300044480260808c81001a30804c08001a5694ea8800208026ef0d69348076080032b5efb48802c080017b01c0d08124084866d0002e88024080074f3b77208030,
  0x112ee4000c08007cd02e3748026100002f38dfb88004080003508002230a2001001208040b10004ec800c080011b03b334801208000f12671e080360800ec3016fd4804416e94c000c09250c0012081fc15000070803a083c68f00012c800e08000bf015be0808a080015b01c75480a64ccc8000148a7e98009a080f319000bc480240800185013fbc8006085519b000090801a080f2b3000bcc800a7c9458020606802c0154ab351c002a080031d4a9e80802c138ba800d016c2a8003208000b304415c80340801ee3003d8c8018080036d0244ec803801bcdc003608018fd000d908006080059501997c802e08002b300f07882be0809f770028ec819a03c7e800a6080086900579c80ea08034d3001f38802a0801a1700186c804a0803143067010803688972c003a0919b0001203333c001a0803437004d688024083d8c500005080dc1ea488028e083899f0000cc80801354cc002a496a080094,
  0x80068504d1608060089460017c08069e500713880a601fc5c01fe080f4250001e080080803bff0036d08024081baaf0009588006080040901714c80540866395000124803a0fb3a0000808000c7080017b204311005208037ab0004148002023d68007669aa9400060800257011d30802a080092b13c28480500801f97000dac801e0404c0001608086cf0003b4809e200000725a878801c3053a002a0021a2002dc3b0ce8008426f3a0000e2143ac0064bb293c00024537d8003604007c005a08004b19b42d883880800c6d003ac880240821bc3000240802402a73800c625446c000e08011c30074f0800a080232904a00480081fb47c002a08017b30026a8801608008ef00a3bc800e08011c519f1b080181496e0000605c204007843cf6c004299f86000420800233076304805e0800de70034e080380edcb003ea02e2f4002801b1440510,
  0x66ba400004020bc80024085eca3000030804a0801f9109a214805808016af00df5c803620e8c0000e0800b3f058004800a08001a5080023900bc11004808000df02418080440a8388009a090f60100002480300a5dd4004e03fc1800b408001b1a4802080aa0800c89122d7482f81579a4000c0802cdb009f24801e4d9478005c0221b0008e0805da3001974809e496d480094080aa59000e1081d00429d0019e0804bdd008504814e08013ff009738800227eaa4000a0801a0300510080c608baf4002ac5a1e0002c0536a8002e080478300cb94801408039bb0008ec80421f48c000640800ed5012a988018080020b07c9c880080805b0f001288801e08045f5005354803408002d701623c806e0800751093d58808a02198c04b664040800220eed94007808008510c4dac802604dfa800a00e61180018080025931a1d8800608106d9000924800c080045520e7c48042,
  0x805a770063a8802a08004b10047f480261cdfc8000c64eb5001cc08019b5000ca8813402a43000880bdc000042085d479000294800e080eaad0001a0804eacdf74001008002ef00615c8002b92b2000520800d2102627482460805c6f0012f082b8080000d08000e9249001021008af147000060806008001f30800503010261002c072d88003c08004d502a9b080360800fa1375544800a0800281015b1080083032c00078021890000c1b554800108a5cb8008608029f302247481001db6bc000608018c711fe80805608001e70890bc806c0823b40010522f6c00260827b75000170802a027764001e0806a4b005b00808a5ed5c40030081772b00058c803057291400160800509339f00804e080b56f00089480f20800161016a80835e08024cb08eadc8110080033b1144fcc03a249270001407707800340e052001be08026d501e15481c208068d10029e0802a08385eb00013c8006,
  0x8006850207d88044b553d0001e082ad5d0000ac814a3aacc000708baa600014080657d002fa880163b4edc00020801b05002108804679e7a40062080029509dd08803a0dd1e4000c080004308004430e32a5003c88c95c005a080161300f60080b6019b4401b4083eda30000b48242080e56d0000f883c4080041b01eae08048a24e900024080061f08006ad005119000208002dd6fa3348012080017508003ad00a5a1003a080045d09663c812e019cd0003a080078b00285c80060a71300044025c18000c0d7f300058080179f00eb8080748b8e48017e080019101154480801d11dc00520344b800680801343008f08802e2000005433c4482481baffc01145e6bf4000c67471c00340623ac0024080187100bacc808a1d1f4801b29903640160130d040036080293f0a576880980648e8000a08086a7000384800e1630d8003a027b340006,
  0x8033c1000e6c80700801723006e6480c088c3ec00424f46d00006b2029c003c0800b1b00177c8006c06de0004e08080d700696c80ce447968038e69c81c001208005bf0bd1988074080ceb7004b808064080353b02b12883cc12fde000800800d870108a08034080004308001d30eb939005c0801b25013300808808407a5000270800c080004f388a8880080802f0b00b3788004a2b7c000083e305000820801b3b00434480262e9060005401a318000a884f4c003275d4c000067609c4005401b494006c082258b0000dc8036030e78007e3778b4008e08126ad0021f08038080371b0758c080960805c8701a80480280800c7700ca5c82b4368404000c0343840060080582701798c80523418e0002c08086c50035088030086dc7f000088804623a54c01227fd30801480800e6b04b8e881880b11dad0000088012080021d210c8c800a08275f3000f0080b4,
  0x61440023ad0d7fc01c40800ae562608c834e080d1590081588070080457f000ac8800e05c4ec00460808b07000ae0803ca84e78001aa7d604001808002d710b164800abd9870003c03b058003808019a9041488808408003b91c15408016080e3570000fc80aa081390d0005c080120800d79040594804e080003d0a87008058080008b03267080140800829433e988022080203301b2348026080144d0011f880480804483005198801208008e9008cb480b8080ddcf00699c802409d3140054080024b0a2e4c800608053150015188044145030006408023350036a8803c0800acf004b90816e02ee84004a09b440050406bb28010201ed0c026a0801c451bdf60802a277a5400300c6554000409b704300000c8002080bd0d0006a0801808009fd0b23308054970e68000a3ad79c005a080149f003600803c0800ddb0de3188008081aee7000578800408012b500bfd0800608057010112748008,
  0x804cf100115c8046190d28007e08002bd35da5c801a3e00f8002808002f506e118800808033ad0804288010080143b000b58801a0801e4d006a0480120806be10147408004d140a80032045dfc002808019cf000c54802aac8f900006080033504f7f480360738a800600806d0f00511883f6081b60b0000e4827c33f234001208000470800713049951003e08067270151e480340800139278de4809c08678b500002481c20800c31008c1080fc304a58002a080166f007944807409a37c00400c5e44003208010e739e438800ca00060001808005b300cf508024080015100ffb880300800f174c70188024080044300a48080060800fb300b23c802e0801aab016878800208350f50003148030099e6c00520806571000f30801a080064778720480ba0803d2101032880420800251035264802a30f0b0000c08014d5001f5880a821b278001c0cd5f000de0800fa710005c8002083a5000faca19ac007e,
  0x81e2c900008c802a032f4801549b418000062ab7fc004805b89c0054080602f005934802c3ba27400540454f4006c6c604c0004080ac270016a480ae08003057e7800801a08003a9003cac801c095607300000c804e0806779012e58802a026e2c001a08770410000d080825f86d40296080188f0035c081360800059069dd4817a01b36001b8118fd0019e0806c65006e2c8076080c64f000ca8801e080002f080004306813d00200850fab00019c80480803275009bec809408033830011648012044f7000963b63ac000c1bb01c00240808d40042080010f0cc720801a0800239c6500c800a080467f0018d8802618e5e400a2050bb800363fb7ac003a0800611039228810a080047f02bcc48424030924000e08018d1001670815608064f9000314812008304330000f481f2080049362f6608030080179b0126808066d87f0c002236fed0000646053c0008,
  0x801979005f5880184022b8001409a57dd00002080400800125511e60802008a61950000208238080002f08002d706c6910174080ee6700028880260805dd30003c4800c6477dc001c1488e400380802089009d9c803647c7d00048080008b08000c17ba601000a08ed4c000e52c75000180800c070016608058080008308004b1044bb1001e0829b5b000c6c800c084721f000354802410769401320ac11002b808000138a4080803207ccf4001211d53800705b1aa8003e18f46c001e22d02000240801105005a6880240802a83003cb08004094518002008003370067e8807c0401700068080007101fc40853e080972500279c80501780cc0012100003b0cfb80800c0801625002f08800408003b93f8460800602e194001416e5cc002a08004490072f88016080c37f00324c80725d5c58001e0801b59078324800e080612d01a390801222caa4001e01f9f00028080efdb0003c08122,
  0x81095b000e5880267d0c3c001208024af0479788070103de800c0a9a028017c136f10005a080015d02ce9c801008000490e63ac800c289be4012c01b624000208074fb00b9f88010a930f800080800c0b0edfc8803407c29000c01211100132b7f6840156080043f0349e08008087d30000a1c4f4c004810359c027614604001860800115413bec8098036fd4003c9a6d2c000c054134001208005d1009bb08034d7aee800140800a61008ec0804c13f8a801a60800095271d9c80668a39d0005e08006fb00d59c801a081c385000e208060915fa0000408001a3d96698802c08111fd00010080241101f80058102af800020801b3700916c80601067740004080004706eb7480fe0847ae300004081ae03545403bc080b57900037c80126419480010080986b005388802401eba0003214cffc0082,
  0x116d6800700801e010011b8803e0421b4002e080009524522080783e6d9000969ff114000e08079cf0079d880060802ce3001d7480dc7d59740008b74c6c0034083b2b500047480ea11a67800900809cd9000408800c08014bd015ae080080815da9001df080360801a7d01716480120802c390094c080280807d3b0008708002022db4004c2a720c00b67cc10801fc1c2810006602394c038c081bfd100010c806409a08c000e08632990000388028080008b048d08800c03fb4000420801f4b0247d48032112bc8000a080298f03ad7c801e0801ec500115880320803229029d7480580800e175371d4805c081627d0019648022144f48000e0c42dc00400800517013c5c802a080127d012ee8803808098fb0008488048080008329c038815c3b8f300036136d24013008024290d2a74804a3cd630002a5527b4000a0800b5106d428804e08013d900186c802a,
  0x8013670745bc804e024270003208519c004eaffd5000b80802c9f015f6081c808b046700009080200800f0701e7d080a002f85000980800bb70ca0a080062d0fd4000a081c0c30002408032080026b02102c808206922805220800b89162084822e021d68000e5568d4001e0804a81005120801c0808cf3000b8880440800823718720800a1000da3001644800e78d510006a5e833c003e0802abb0149208010113700001e66f0b40056080c4a500284880120c7acc00f608043e7003ec8805e08022a300071480f808d262b0000148022080010d080020b02ab5900b0439b58003c08028df00e2408030084af870001a080343000003618618802cb50a2001f82f42300028027ae0001449f7f800184d1bc8001008005b308007ed003019000c080100300e5b0803e02b11400a20802a9d0060b0805e093582d00000c80f05a3c240180080587300b54482cc257fcc00a2,
  0x10001372b5840805c0b5da8001608006fb0044dc80380802a1d0011e4802208002f5014148800e08042850003dc804c02fb44000858664c0006163c2800340818d8b0022b080322b43b4003608002690b0920801008000c1143700800808002ddc9d990805a08001bb029014802e0802cad000a20804e080b813005db48002d00040006008037a301748080fa411d74012608002a5021e4081700801ad501e3a080240800da3004478803c0805b190014e080061118d4007870ee2c0006080152b008908801c0840b9d000060803e0803103015ff4800caca7a40070080009701a4548030080690b00cc84800807aabc001e0c97c001a87aea700290081605b000b9081120800a750818ac820608006830085a0801c0800827001ba88030080006d080035f05f659008c080352d010c10814e45210c000809bb7bf00001481de5c29f800480800b3f02b458800e08001010152bc8012089e26d0000f8800615ad540040,
  0x8000d301a6fc805206fe70002478bbf800320800a970165bc80ee0800c91006b28810e080022304c044800e073fd000de088ecc100001c859e01bca800060803eff000aec8074080a5a700028c804c08017e11657ec805a1ce918002c0801525002de0801c1644a8007403388000c008005a700be00804e1e8b5400060841657000478808a0801db700208c801e145768002408004450158c0802208d294000c0807f130163bc808c31a9cc001008bf47f00003c802a27958800e6ca43cc0058086a90100003c801208043b5013818800601fac4003c270a1400600800025080003d081b65002002728c0048bfc7bc0076039048004827a638000e0800b151222dc801008b2b400901ecbf406180801aab1c4f6482462d4fb0005aa54b3c006e2ef4000004069dc8002623d004001e0d3e10003069f4100028,
  0x801345003a70805a109744001805f5c4001c0800e6b001a1c80660800e21342738801a0bce94001261f310006a082364d00009c802c730d44007023bdc400e008003fb01ef9480e208000ef045f6080504f2e00009408011c50178388006080e63f001d1c802c0800bb7048124802a0802e790030208030a6fac002640801bd100165880fc081d84b00010080d0080544100c4e080447e43d8001608005cf00459c80180800829069ffc8042080097707d1188002080204701ca2c800a097e6000380803e2f003ad0800402f9e8005a080354102df0c80060802ce30150488002061954030c01fcac02b2182068000a08069970005648030080092b5dc774801a0802519021080807c08170e10006a880de080010d0301ec80c008002418b686c808c080a4c3000d9c80d806952c00b40816dbd00022c801e021760006408001a5080051700b869002a080292300189c800e09c488001008004c1004f38807a,
  0x9df2401f6029160003008005f33c19808008085dd3d000190806c43404800720800f0d3be9ac80a6080403100ea48800e10a47c0594080c1e70017848034088046100002480262b56100022029dcc002c08001611500c48004080267b00fffc800c248e44000804f564002e083be0d0000a8801a0cdd3c00220800b47032790801e080167500951c800e0801021001958802a08073df0004f48040080033db17bcc800e026d08005208005ad01c0ec807208005ab222000802a10000350800053097a7d00140800eb120bb4c80160814b33001ae881b0073ea800860225dc000c08001bb8bcb1c80160800449004818801408001c902ac80803004b6e0000408008513b4fa880a407dbf0008803f9c0001408007550030b88036108724000a080a7bf002ef8802408053810003f0801a0806641002b0c801608aeed5000030801208068ed0062ac82a2300a18007c080529d000630848003c4b00050,
  0x125adc003a6d69b000904d469000a8080ab8900066080b6117c74006a0ab720006e078cbc0054cfa8940046029610005a084c92700006c8056027bf000520814bb7000b4c8050757e74003a08006cd03af988018080102b0ffb88801e0800e8f05b3d4800e150af0007e104164004608000e9080032b0817c900141ba9000036be699400229e57d0006c0ec92801680800a9f09b988813808883070000d8835ac7a394000e080018d080088300c02900122a11d400120696e000b8080474d0143d08060053d9000de07a0f400380804bad005464801011d5c4000801e78400de0805f09000538812c0800773002380800a055254001414b424003669c29800242cf81000040ca3f8000e08008a503680c801c01d3940026085356d0000988046080060d069ef48020af724c01a4083f8870003d48084,
  0xb8680000e032ef4004c0e7a14005401bec40036044ec8004213fc74003606f8e8005608000650330ec802808027af006b34813a0800d3d00456881e60803ad5001394843208000b3080014b016479004607f4c4002008015910416d4803005cc5c00240836dcd00021480104a18c400540473040060080026b14136c8006081a9810001e0800c08002f98600e8804e1e774c0002085939f000038803408212e7000300802c1e11680052080707900461480480fab24001a080115f00df4080c40806241021918804a0a630400280a3fa4002c080125f01b8e48064706eb4006608a5b4100001880e6080020b04bf4c81a40412fc00cc0800ed517881480040800935002f7c800608018490024a88020095b3c50000288028084653d00025880540838d8f000210809c2d8e08008a01caf4001808245750000fc806201d650007008007cd2b983081e828870002be,
  0x268adc0140082fd2b0003a4800c8236c400040800e2f005004801e0804bbf0050e8811c08058f90015108142080434f00cbac809ea632700402b66ddc006411168400380bab6c002a0803ebf033520802803e070005aaa1d44001e0800fa301746080f233de1c002e0800265789060800c9b1498004808007450026288018096738004a080683901100c804c09558bd00000c803e080033d6c34a08052080181d00d17c802602e6d0004ec76abc0088a7658c00420ab900001e08000c5031524806606aa28000c08054fd000360806e03832c00300cd59400a804b85c03a00804061000eac83080e9f3c009a080189b00153080b00800239008d70801e13e6040072080071f5e51308004082218d0007c8803096aed80110028d78009c080285b000a3080186f3260001c0b5e78001e08001cf082014801e285a500018,
  0x819b0d000af480181069c400d02aa6d40018097607500000c804e080260f011ec88134081ad5f000f5080760365ac01460829995000c2881c81c34c802b010ca58010a1e90ac019008000a7080023b01e93d002c085c395000034802a08012230ac91880640801843000f008048023bb0003e080ace70007b4802e0329880020233008001c0299a000668f9844006208033a3001a908022057ce4001e1e1110006817c44000060d77c400600800199094b748082100001708000952c1c3102280800067077220801ea8c1bc009808df66900003480a80803be30022348048080f3670019ac80f43b613c02722b20f8016e080551b0003ac803a05fbf800140ae5300078225f200106080060d0056f4806230df300048072c40003c087e2030000c880040805213000840802683b124001c080303b00648c80121688b800b6080018d0b534c8094,
  0x80134303b6348002331948001e080144d0038fc80820ef2f80006080983b005fdc807809126c005005279c003c08000e3876eb4801608061c90020e8802a108dec000e5eef280004080578902a4508080080a9d9000910803a16338c0014040cb40040d7ec5c00120832c810000f080140807a0f00075880046ca2c0001a44a5fc003008006a31378b48096195b80005238cb7400c03231b40096080031329a69080267b415c00841ca4f4067cbf130c0192bc2d4000b00801c2b0a6360804e09ba74001e1191980022080758b016adc803e3be0a8003a1e6fe4000608b640b000018803208030790004e480061c93d8001e116e6400065c43b000180c62e0004204a894001208016c3002d588040080075500469880140804bdd01ea30801008022b70119d0800e0804d2f03607c801e0d51480042,
  0x8f0557000018808c080009568f48080420b7d540154080a2910006cc803c081fe3d0000b4802c08003c7038654801c712a04009c030dec002a080008905d84080480818c4900009080a8081027d0014a0800e2c9ccc00420922c0008e080018d11403c81a4080016700a65c809e08023ef00136084da08c47c000c01b55c005a8a712000b806bf1000180bd480002002e1c0002e15f39c00545399dc0038025f6c004e069e900052080079d0516e4813408026f5006f94801805265400063392c8003408066610106808018081b4ff0001b080140802303012008801c080048163ff3081148ae2c80048415488003c042540000e02e804000a08023bf00d5f08006080013d035a848012046860004808017c9000e10804e0826527000dbc803203f85000d2204224009a0829bff0000a886c00813a8003c08002c5066300802a,
  0x7986a800540800305193bf08072086fc6500009c80ba16e198005408006c50a0ef080080209e00004573cd8001a36ade40154aa742c008c610184000c08000f1080033b0684bd003002204c004608010b102bb6081b043a4c000b608a7d470000ac80b2080371b016b9081aa01af1c0038080004707ed0c803608096d3003c4080100842b770004e0801a09ec14001e0822d690003708070038190002603693400400818e030002dc80ae084dd3d000048810ac69a9c011408003f130d3c48016080008b080029303bac100ce33a82c00100800fa30010d480240807781000ce4805a080017f097ab881162df95c04ce08003df4fb34081440800cb5003268801608feec0006080001f15f9008066039b6400140234ac001c080529702bdf48032071930001c080f2b1001188801a08004bd198adc804624af38008a080143b0039fc800c081352b00024c803008019b5013fa4802a,
  0xa7db90000a0803f7d000a8c800208015c1011bb88012a52c9c0034081cbdf0010bc80a80820903000b7c802accbf580056963ae4003603d010001c0bba580050084bb5f00020880787e6e680022080056500c66c80e6080008b080011b01c0790342080008b03cbd480cc081690f00011c844a0800043484e28807608039eb0067ec8024095557b0000248006083112f000078800e844bec000a08008710733f88030080125333b028803808007b5628ef88016083f87500003c80141ac764003444b134002007dbfc001006930c00780804465007b0c807272f4c80012096680b00000c805a08002a503b40080062d815400180800f4d006f3c804208000b30afbc0803e304a4400040341f40026082b1d50000b081860800925057c448042063aa0005e4a3e7400200802f4d000dc480040804e8501ae2c8002049868000a0800b890041dc800208016b50c61408010080044fb9cd608024,
  0x8001990100a48032081e5470001908046084e27100003c800c0805d6d00051c80421637b8006008003f10053288012055b0c002aa305f000180803b03000c6080020dd3ec0004889044001e050508007e0801b73002544803c080217303620480300800067075654800c08000e5562d7c80c808008a50023b48216478e5001c808000f10173e083240a12cdb0000088060080224f0095388064080d99f0004b0803208003f50b7b748034080e615000dec80a2080069d003cc08024bfd94800300648d8004808036d10008e88030553f68002c0287f000061f4b24000a101b50002c030f2800e8019ae8003c0800ad90136b08008080008305c200800a082e8490001148014080611b0018ac8028278dcc007e3318d803f663d704041c1b364c0028081c57900009c8008080013902e33c80160842e4d0001088054087a2000320800f2902cf3c802a0806fe3015298803c,
  0x2b2bc0022080161900c6008060080004908000df08f6410134379658008a080045d08004e100571d02fa0805a4d002a1083dc080015b018768812c08029ab03bc40807208015c1007614802601f0100042966154006032a4dc00220800a7b2daba8805c3e909000040800be9a264c8801203d50c004801cf2c003828cabc007c0807075001d7c80140805d310025b4808208016931bcf00801209a464001e0813faf0004e08084080392f00754880240e5bf0004a603ea4005a5a0ec80054080107b0223a0800c1a808800ea0800949dc19e4813c080548f00486c81e808062ff0078f4852e08088d30135d0815c267818001008007c900ed188056091994001008007ed0b5af4801202ae28007e3a566c001a080954b0005c8800c6b18c00052181bb40062aeb648006608039af000ebc803a079d28002608011a71d7acc806608b400006a0af1dc000c,
  0x94800d000030804215264c000808474d9000044801046d1fc000614c0d000260806b2701a764807008000592dc06c80020800f07006ce080460801d35017a9c806c080634f018114803c194664002a30f090000c080020900cc18800e3abddc000476548c0024020f0400b41ccefc007218d7a001c4080c3ef000f08802e0805aa9005b2c800e081e64d000220801cb3e428002a1a3f94001208028f7012a50802a53895c000e080048b4d52808106163bcc01d60800251036358817e08025c00023cfd1800880815ad90012488008059068003c2ad7b0002a08003ad079d9c84380800b57326e64807808003291550a4810c5333dc00aa084eec90003108034080052f0a5d988018080628004e6f8a6c001edb35a00066048dec000e084e3910003c8800a09bed4f00000c805605a2c800100ae76800449a20700006,
  0x800623207588803041b188000c080fb8f0000f08032080160900da0c802208003f50112c8801a0800209016cc4800a034bc00008bcd4d0013611687400242bf5b4006208aecc5000038803a08428a500003c81520802c69015b20811e08008f900c35480080858440030080269b01b634802a08001f702926080be3a02fc000c080049d01796480b4a93ca402a60bb638027c099ae0000223362400c008010e7005944804e08011ab00e740801808005d5021470801805b820008e08013df00317480aa08c69000180347c0004e08058ab000304801c080015b08002a106ad4d00260802fdb003fe0800a10000712ffd0c8014275b6c004015ca8c013e100003d5fce68803208000714b0c44809a303d50013a08018490012bc806a0803703004248803808000c104d0a8805a080161b28470482aa080092f0a0950801a080f6370024dc800c09c1ee1000014807808000a719f67c83de08009070025a88004,
  0x91de4002e08101ff0018008030060c60009208080a50006dc80ae1b39a00166080166f00a6a4807a080206303c5208012080586d000bcc803a080007f3ab2e880240801741001f8080380873700004080043f2fa888801a0e62e400580451a40054080bef3001044805010e1c4001e08005bf02516081ea081b12100075c805a093ee4500001880020a36e40030080b61b00019c8028dbfa5c000201dfe000a00801feb0065a0809e0c55fc007e080033b004b08810808004a30129c882460b0ec4002e085b1510002d080185b7f4000aea33104002c026704002e0f5250000c08002e3005d4880020801d870845cc806aa09d40000c08001336cc618801208040eb0104348006080052919ec48801208003050d71fc805c080021d102b5480fa08042f10061388116098c51700001c800681a91000be081421f0002f481940801fa500d2f481740c2bcd100000480ee44f1780030,
  0x9cf61b0000108010080224f006ed0803ed37264005e0af818013408000c7083710802808001af224a608080080684d0015e08064087348007206eff4000e0594f80016080002b089c4c801ead02500014086f6f70000c883ae0801ef70030c4837608003711a2080800c0800ad93c769880200f648800c00800a80024029fe00094089c58006608006a300d8cc8014080ef9b005dac80be02f8c8002c0802dd30015b0800a08000c5080038f01e1ed000e0801871000d40800408011d105bbd8800c027120001a082734300079480120805c1d00869880a208004eb06c854802a08020c30026f080645d64c8005c095fd2500001080e208006fd0c455480cc0803d750111cc80960874080074047cc00052080316d007c8c803208103630000e880602b99a8002208003e5b0f01c816e080079f0f6c1880c00800c5f19507885d208030b9000a3c8018bfc86c001c08000ad026ed4801208000c502c0888026,
  0x2aaa4001a080649f0068388034080035522bcc082600802429104c808156080cbe9000af48088080064106630c8002080277f016e408004080568f008cb88042030bc40020080997d000d4c801608005c9008fb88224cddc8003280800db73925b0806808000a7080010102d0e10040b2326000240801f0109f4c8810453c6b000220804cfd021ef4802a0814db3001f6880689eab4800040800593562920800c026c28002608020510767ec80a0080592102a4d4809008022850016ec802a0800c2f004a588044464780000c0808609000238801c08004c102577080f01ea7100024080030542b7a88024081ef250000c08086080be8b0001348066083467b0000c8800a07f404021208006651bfa3084720800fa3029b8c80382e9db40072347f480034080252709de90800265899c00120b5928000a02e89c004aa13bc000c42800003b11bd880906bca4800a4080085d1220b08028080013300d5008068,
  0x6baec00224b0ba0000608098a7000954800e086bac50000e8804c17b620001ea1f13c0030080614b00f8f48002966880008201d34c007208012b30109088084080016100af5081e262458c000a0493f8001e080103915e754800c53bcec008c215c9c000608e1c0000a08009ad03c99c801204fae80036080454900cf2480602eaea400aa04a6f80106080f7e70008ac8078080010177edf480120800377005148803e0800c91006a54808e080092300891081bec81fac00ac03249c033e080e43b001b808054547898002208026cb00305480500803d190014cc802a08005111482a0803089aac00018089075d000070802a0800241017204803a03d878001a08021e5016c54802e025d58001e0801367002fc4805414f0c4003c080e6b70002c4800603e37000180802821071d6080b02b7240007c1a1f78009caf7730005a,
  0x802065024c308032080016f0800185010cc50040a2c174003801cf0400360805d47002ef080be0be83c001e081673f00175880a208013f300a3d4803008193a500009c805608000d308002bd090cc9000408014a1018360801e06b874006e08035bf00ffe880640f198001b008001f78e5c60817a080102100ae84806e08001eb012e90808208018ad0014c4803e080032b080059f00aaf1003c0805047033c9880b4044390001c1d78e80248080801d017768801ec4c12c007608011fb000f00806201d1bc002208002ef00eb38800202341c016e0369e800ca022f14013e08000d35936e8800208028ed000acc80f0103504022602fb08002a080062b027b04802c08004c7068824806407052400065b840800120803b2d0079748038080079f238d748078805454004c25ff1400182ad7340036984420015e08031b10009ac83cc0824be70001ac809004a50401bc01f0940048,
  0x95f28002c0875bb7000040800c0800a6311e7388040080017b080045500eb6900b41effc0003215b57c00f40809cbb00054c801e067c3800780805345002928803808019a3031ca8804c0832da30006c0814408002e3018f1884aa0801393012e0482f40be254000208005e78c69c8801648d2b4000808000c1060c34802a080b8c7000268801e080a4d100208c801c0cbe4400085eec3400040800c070234b4801a0a676800540834a6500008080060da8e40024718cf400121554f8004808075bb0008a8803a02195401382293bc000e02754800ba0a721c001e12e168005e080f2770046ec8032033538005e0227c400c006882c01940e860402a4505c740198156a5c001a040ca8002a0831edf00008c806608026530c5e88802a0800527002ec4800a23da50002c082db350000f880480800959002af8807290b38c000a,
  0x50da400100800859001f448014080079d1a5fac80240800595098e04800a036588002608389bf00013c806a08030d1000e2880620836d7900004c80160801343003d98801208000b51d438480fc0800bdd0353c482040800097c161dc80140806ddb000c448594085fd4700007c800403006c0032082f3a7000598805208019310023348008080195b01a32c804e27008800d0091798b00004880021fcd2c0070a197fc001a0804f75019b108004080011900d3c880084acc48000408002330431108008080531d004c00803c947858008801a6b8009008042e3006738802008001af01ea5880040803e6302b47080146971d8003c0800445bf3390805e080d709000234800c08133d3000d7480e407b36c01e80804045000eec8606080068500de98800618eefc001006a9a400560800089087e6080341a7fd8007e35b0a400320fb2d800060803ebd02caac801c0824be1000114804e10001334b99488030,
  0xf2f4c00420800455a46fa0801808000b308004eb018ff100120815f97001bb480060800b03007d40802008061e1003e8081e4080bc410005e88240082b18021e083714d0001fc8078c51de4015a080028108003e501429900a4080b07b0003b0804e07fea400220800e71003c9080300800e21004e30806e87266c013c0800c25001e9c80180c9ce400080845d970002bc8028083ac9d00029480120810e47000228800203da2c008e080f2ef002988800814cb48001805bb680090083835f0003b8811a080162500376480580802089003d74802008306cb000334800428884c00301f0524027e08000430724c085b20810e8f00477480280800c77006804801e330b700024081d5670000d88018470b38000c08001010594c0804e6ee6bc007e1dc1d800140800805051580804c08003290d9a58807a08609f7000034803408008bd25b3e480560800059087fa0801c08096cb000378800e0814491001594803408031c7016be4802c,
  0x29ed68001c08002d71a4150802a08000c5015e1c802c04facc01f60800bfb0c0fa88012443ea4006e0a0d7f1000008800a0e70b4000608063c502125880080808cc500d358801608080c90031d4800608000a723f910800e46e124002801b29400680801a7d00133480364172480052080130707e06c803c0460bc0060a58afc010e5f39d003c805c1a001f0080493d03690080b0082f2a50000a08004030918004205ac6c00fc0807bd300036c801a0801387000c28803408007c913128080c20801d090430fc803c0808a0b0014cc804201b800002a05cf540016080bd350001808008109c100028c8f9a00032042bec005809e30400200800773017e7c803408187c300009c801470520c00040800a850039fc803609e83800327a5e74001608086a7011778805a14ff940038039134001608000c108007cd01ec79006208005170356248040,
  0x184bc406ca0e3ec8005608038c9001564803a062c8800300802197065dd8804e08092f3001434807e0801d8900ed008014351398001209b5c40010083d6330003248002245f900052080013d08004ff0178bd0048082329f0005c4807e0800089a8dc20803e01b4c4005808000a7056a54801208335410006f0800692f1fc0014080008b08000b3cc067d00045a4b84001a7765600018080045500a090805a63e75c0066080c5ef0098308066080038b00f78480ac08006070104f4822e0804faf02d570800c08005e702dfa880380569c800ea0804423009244800430aa94000e08005ad018170800c01e6e8006a029b44006e0800a1301bb988462049fe4007e0bb8580034080003d0800175078001008c0800295024ec880ee1307dc0090080052902af548024083d00100063c8020081a62f00042480c008bab3300001c8042080e3830034a08004080321d005dd880302fc448004408053830004f08114,
  0x105314036602bdf001c00800083154230813e08070e50072b4801808195ef00069c806208002c5174bc0804e08004eb262fcc805a0801b9d002890810808005cb05a26082dc0571a8001008000250a55288062083756700016480280811ddd004a7c801e08001330b6e088038080031d030c68800a08257b300045c804e080483d00fd088066049f14008001d3ec0150cc5d2c002201c9c800260800de55a8d7c805408f18c00eaa06060002e0802a2501341c80569c6238025c0803c4f028560804208057af003ffc8044c35fbc00ca08025970945c085340800aab00c9a8800c08050c9014c40806ea2c9a4005808000832e2a2c8012080c371001b308020049090000c08151330001d8802808046270016988030074d78009809a50800181ae7780004080007f080026901f021007e08034d30010bc801a081370b0001d080120323b4000a086b167000048801e08001f7047f648170a0d8cc0078,
  0x57684003c02c8bc00480904bc0002080a37900031080c4081bc130016f8800e080346d00c17c8004080a74500578480060800f430052c88008310b680006097f940022db50e8001a2d935c0060080580f0004f480301e3c7c006a080016100bcd0808c0802659000ae8802206ff9c001e085f68002096fa580006080558500c2ec800c0811f590031548028080108729bb24808aa0cad001a410e70805de080191b0188fc802804c3440008080f3190012d4805e62a630004e080a76f001a64807a46426000061d464c003c08035c3031e5c80161f3c5000b0722e70000633644c000433df8c001e08026ef0036c08024089d9eb00001880380809085006fb88012901e7c00341da9fc0012493b18000e097283b00001c800a080010f524628803c0800ddb231d50810e3210fc002608000e3080012509a8f900469519240020,
  0xd94a44015c8ad48c024c08000c50800281038fbd03ba080022d08005db006cb900120804fd900b554800a08015f705c490801201fc1400420800dc70022c880143af040005e08038d500084c802a08003c73981908018642f00001e08002bd097b24801e0edac8000e0bb1a0100000480460818cdf0004208020088d600034049848000808973800940807e710036008308131ef00042022b8c0004080672700045c80a807c5cc009e0808d29001fb880040a64d00006b116ec003e082ec3f00041880582fc0880014c8a730005a080103f154064800a08000d301795880720863919000144800e03320800a2036e0c0082080099b0bd7e082841a9d6800420802d1f0640dc800a08009eb0021c080e0459800001822efb00048100001dd3bbc0802a08005d50ef8dc81f2080062f02c7b8833c080067f1a98d0801e080a5290002cc802e54bd1800629f4904001c,
  0x80f937000e8c808243af100002080ca75003ab4801c0801acf012b64802402aa2c008c65da04003c0800d3f001a848022080478902eb4880f2080010f011a4c80c616038802a4080013301fda082b8080006502e890804a0800c3100c0c4822031a8a4006c0802531003624800e037858000a080052714a3e4802608156d700204880589e2ed8000e0c19875000004801008000d30800185015235009e0800cb90b9660804808011690db3d0803a080007f08003fd05790d00b008af440004080531d00906c802a2b2960003609a3f7500000c809630e2680012080187700321c803202b600007e0693040016058ea8002c07b3800054284908000c080089b81ca408096080fa210026d4801808001c902072c801ea9b59800ae0212ec009c29d2fc011e7f2678003c059e20001e08014b7001194800208003779ed1a0800a074154004405df5c00ae952e68004e,
  0x19a8180754080035b3443108026173a44002a080041b3daef0802216ad54002c1174f40004049b6c00480801565010494801a25cf88005a239d1c005496af6c006c081022300022c8088080082906f3fc80200803e0f005e4c801608264f10000a8804205f3c4000208006d300389080040800df3035c88801e0800419007f5c808a080158f101778802408002ef453bd0800232549c0078035fd4001208227dd0000f880180a08b800340800a63002be080c61068e40042a390b000fe0800b0301f574806a0805ae50009c0807a0d8784054608003d11acd4081c21098ac004608173b10020d0804a0800641db9d84801008756400860a29d0005ac3c0dc001808000bf0ccb6c808e085836f0002d08078080017b080026504b001001e08000a3049ee4802a08677fb000150800c71d73800060801e0b0409d480842b9ee40006081a4b30010c880560839eb1000094806c,
  0x8007cd0e4d38804409371fb000010803a02c664006e3383800070025b60002a15344400443e4bd400b20943e00086080041b00628c801829023c005a08014450059f08016212ab400ea0824c5300081080360836fc700027c80183c20ac022e081212b000168800c080e537000720859c080b165000248802208153e50018cc80e6080b01b000958800a0800355029cdc802408002c500cdec800e08009f706926080348fc748001e080007103f5c480260b96b0000615030400420459a0001c0803c970049c880320217ac003a24e91000021bc11c00340ac434007e08005e71b4518802a0800c1105af54801e082ab3500037880068389ec00021c1128000408001cd08001cf0525010014191fc8009608002f51f3a6c802408017230f0c4480160383b800060800bcf002a3c80b05cc32c00301721fc00ac080569b01e8dc802603c8f80138,
  0x8001cf08002510091b1001208002650215ac800808012bf000dc4802404ef74003c083d871000124805846679403082bdb6400420fd10800181382980010d3f9f800960a45d400ba0848275000348813408003f1cea1408066cdf85c01cc0801e2b00704480c82405a4014819b3fc005a080b417000678801e08006d902202c81100802263003494800c08c3cb500002c801e5baf08001201ed34000a025da000080ba9d0002808004c1012e408060078300002608136790001fc80c6080008b025aa8828046318800205389a80028080758901a1d8800c05bf80007808019fd00363080141f81480010069d980072058c74015204dcc0008abe292c01981c8f1402ee08ed74f00002080c014a3200016080561500098480440230b40082ab5748004e0800257118074801ec45930000608000b308004430158ad0096,
  0x800757254d6c819804c0ec0062144f10003c08026ef007198800a08017410301ec80725fd6c000081a4610000c08005ad059758801204f7b4001c080028d160d64803c08008bf0cfb3480028e8ec00024078d88009c4015c0006a0800f4d010374806808001c901091c8028d6797c009202037801620718240054080017b015cdc80a20816b830006b8805e18a58400140e479402c4082cb0100040c803a08d8e6b00007880120801cb50212c480b6081560700020880160802c870166a4802a08003d70800683007429003008001f7105ac8804e0800ab50204cc816a52d248005209078c0018080032900462c805a080026900ba30805a080035b05358c83ba06c1f800080800c6d02357880040802e3f0456908036080166d009a1480480800da31794cc802a080195b1acd6080560afbac000608002410277788012286924002a08001fd7ba990805802c34000200803e230029808058,
  0x3c0fc018008013df0013bc801a02c1e0001e0804f91019c84804608063e9005958800e109f84004e0801a350019a08016db950400242b62b4002a052a58007a08007db01b3bc8012294a00004608010a3028e9c805403efac000e08007cf09d25080100800905062a3080740ebd9800fc0303b003220ac04b900000c805608062650006408162084031900031c81bc08019fd012fec82340800ed500131c80280f54b4002a0204780044080013d15bf50808e08235f90000fc8006080003b354288800c17f970007e9e87640018080002f08000956d074d001ea58b9800320a921c004892c72c001e037f58004c0806b890007808032080efb300060480460aa370000e0800f4300db148004019af400060810133001020801e080026504ded4800802877400840796b4018a08000970a18f8836008c240b000048802a0800449024b7c806808003df5efd548178,
  0xd75688005e0ca4ac005a08008710987a880a808008516c2d48808008026ad019f48828608020b9000b64801883dcb4001a0800a1f012da880880800257080026501024900020806e9301c9ac804c0835b3700068480fc080b2b7001d4c800ea8d02800640800a9911dae0802684509c01900801e010023f482e2080161906ecd081260f0b1c0038081f2b5000f8c80a8033aac004c39818400440818d5b0002cc804205830000820816b49000e348092143e88006a9864e401627e594001621b4a4c003e150400000408018771120688044b1fb3000284270e00008172af0003408041b7000738801e173db4008c0bf0bc0016080060d09dba880080804bb5005ea88030198548007202a46c007c08019b505448c806808016550014ec8016083659500006084b0080010179578081402176000096080384704e634800a083114d0000c081b202b6cc0064,
  0x800f6b0011b4803408024af000c2480f89668d4034811879c040c57fe640056a85b9000064d597c00b208148000480807ed30031b08054120798000e0806a9100022c80480eaac400360d0c1000605d25f0001c033f78001e0808a5f00363c8020086a4c0018649b74003a02cc880050080116300168880340801c19002eb08006080661d004efc8018080230b02e04480f60800209080042500a579003208014330ccd6c808438d23c00c00199cc002802b74c0054080722f00207c801e1f81980024180a80013a0bb1095000004810821fc7402d0dabe1402c20805c6f00f1088110130fd8000c080a49b000160803a0803037002db48068080127d0090d4804008116ab0007d4800e0807901000340802a09f4cc00220452580018080538f001d288006022914001a0ded88003c4066c0002e086b6a100003c8026,
  0x8000e90800139264a3502620802f4d000ed0832c0800f4701ae288004095df0005049f6f0001c0801f0f00d068805a081d4a3000c84802447c7e4003813fef4000a840a6800680224a8004c705b10014009d6909000010806a160134000208002930800301020039000c2020c000120803029002f24803c1ceac40028042ad4002a080004f0f3d80807408000b3080029504b939003cbd1fa0013602a0e4003208019150758f087320d50740010057714005656f5a00006216484000408ba1d900005480120ac7b80006137fdc0002518b78000410e630003808011810f2c60809608741f700006480ac03f9b4000c08a154b0000548062bf14000042750d84001e027040000602639c0040080321d018c9c806e084edd3000098805a0804369005644803408003fd00558c80c608003f5256e90800c08024d7015018802c08109670001c08012,
  0xcb36600016081f7410004d4801e084f4510000a880442ba350001c08000c7080011b03112900660abf7e900000c805c5a685c004063e5ec0032080029500c43080660807e710012d4802a3fc5b00064029d7800aa0800a6f2f354c804e080003d08004fd0e5589010223b15402b8080271900488c801042050400260621f80054080041b08004810042110076080004308004a90ccccd003217b4200160080058101ab2081460286b40004080041922b324802a081be99000138802408000f1012ed08036080021d059e44806c08010c906b9c4801208080650080e8814c084ed930001d08082087547500018c80500800dc9001774808e4f4f100012080043f147d4480c0085734f0000fc80260dd5c0002a0801a5100397481480800305009f6c807e9d2a2000720800e6b0eb77c80501b247c00608aa1d40046098070009808b48410000a0809608374f30000dc80180800f59110cbc800408008c3236e7481a0072db40054,
  0x5c3d0004a027d3400220901df70000188008086db8b00002880700bad0800b00801cb7001378809a0847e6300024c803c080f69b0003cc803e575740003c08e60ed00003880101167780012082126b000084805001f51c004829665c005245075002b885adc001dc58ae78000608094670044d4800c0805c3300790c8066080c5a1000628801c082d689000120804e0801a4d1176b4805a08003fb005eb080d2080007f080009504f52502e2084b30100004881ee0237d400120a33b8001c080078d7c695080060994fb700000c800e053c98000c031150000c0800b29061d08802a58e73c00405d89ac00ae08166db00067883c8086d25b000118803c03ec60002a0806fe300085480ee084504f0000f0801808000b5080044902370100500d51a000061b457c000c5d13ac001e08002f5bcce00805801d010004410b638001008005770b9568800602e2fc003e,
  0x1adfa40006087fd1500008080520946740008080c88f0004e4801eade55000040821f190001388060038118005a0800c8956d9e480ce05202800be0801c091cde2c808c080b7c1000ea4803c2dc8bc004692406000ba080608500a3d481860816439000960801e091dc0b00003c805408005d100330c82406952bc0066075f9001ca0804c790074cc800c61fedc0024036bd4001e10000113a4c0080642dbb9801da08018b3000d7481ce080138b003d0880443e09600006073a5c0018032da4000c08001df01907c8046742c80004a0800f070c1a9c800a08010730a5fa88078080201d018318800e082409700034c80160804f2d00222080500800fa100b0008018335ff000840cfd7800fa0800d8702531482d008034190014dc8002080052f00af90807808060ad00094081ba08063eb0057cc802402d6cc003e080cfc5005c98800c08009257d4bb0801c08000c50263e88354,
  0x17b66404ce080161b0db5d8810ecec32c01864579f0001c0800cfb1a1e58803612552c00d20800293074088801a43139c00220422d0000c0b7fd8003608006f1029e5c801e08001f7017130804208003590f5cac800689c1000008080657d0039b0803602c53c001e0800829cedaa880066ccf74005ab9e4c8003416a760005a08060cd001fa4803608001910f660081620801bf7159bdc813808018d90092f480c60be44000b408000a7080018501cb49004214dce40056055e38004e08002bd0117f4805e12ea90010a0800517008b6480040801c8b05cc04807a080aeb9000f40808a045cac009608087a1000e00802a0b66e40064298e9c001e566a78008c74a170012c08068d10215088286334a64002a1e442800f0090e88008c080025f0540e08114024a8800ea2a485c00fa08e214b00003080300818bcb0008708002,
  0x8013ff0b397c85dc080001d1c0b0c800208005a704a30880160805fcf0009e480300800283521a84805008024af00d8a480ca089f223000018805a08005772ed724801208003730c6840806e29f02c002a18e030000c08406bd0000b8806c5667e0000621a054001e080030512099880060803f37000aac802e0f4bf0002a0801147008c7c80206a96c400d008006cd090dd4803e08001cf0223408036080444500712c80c4255714014608007553500c0807c04801800e6b7f94c027a020868005608018e500dd8c81f20800443064c18801021eef8025403851000400802b550035d08038080003b044cc0806c08003a101bf28800a08062650002c48050188f240016080303b009048802c20717000160803ebf0026348054080015108001e70682bd000808a1cf500001c801c080a46300882c800e080013701e87880b808001a5031a288054080040f00d6e0801202727c0084080110b49c3bc800609b73b1000018816a,
  0x789e4002a83c388000608014e3035a84806e0b4af0002a135b2c000a2e0db8003c3401100032080170909a42480e208130e10014b8806608fafc00264df15000340807087000d9880200f965800461f1cdc00423641e804d43f04b003960c77ac004416cdbc0030080051b04cf848054080055d2c51fc80b20804a8f0006908014080335b039418803c08004e103ff7080180ce74000120987f4001c083bf7d00030c802c08d31c00400800425006b64801416453400360801b910a0718806c08002bd098120800c94e9280024084b28300034080ac0806c35000438809e09341c00042a7d3400060273d8005608fe6c900005c8112080263b017ce8800e0803d85000fbc817e01dcd0001808014cb0d8780800234ef040022080399b012b58800e08005b3029bac80a2805fe8001e036d1c004008000b50253a48144,
  0x80808d000828800c065df000720800c73095f34800e074cf000d002a7b0005a08078250008ac800ec308e0001e08044db02fa5c8058030a7400020801f67000c108024089b3a100002880280801ca301f338800e08001a3009a64803c08008f900ed74802207cbc00036080bc4500033c8084080c34f0003b480066363c00008080130719f3d0802e0800b8900b37c8054080431f02aec4801a0841a0d000068806a080098901f02c806e0c27680108578b5801e608080db0105a4839c0cb438d000004818c08001670fa384800405547c00122d47700006080448f018b7c8036373c380080434f1800400451080012080ae5900207c8042080003d03cf9080180800089192660814608671e90000a4807e0813f27002c4880040464d000660d02b4003004ed14005c080ecd70008d4802808000f1766f748002c21238001095aa6800fc08000e901e3c0800c0630a8001e,
  0x80303b0884b4801c0824e510000cc802a080001d3d0e78c00cb9c970004e0f288c000e0a50380600038ab8003c0fafa000fa0802f51004c2c815c08017d500786c800608003590da718803609bae4001e036e40002003e3000012418b1c00b459f0b40084080709101016c8016080d235000240804808001fd05d4508060083ca510000f080080b31e0005a080560f0051ac80cc08005fb002c2c8046080028108007ed006fa900780800527036eb881020817a8f002ae48536080099b019ee88094080020953aa8080500d4920003a5c1e1c004a38b31800182a0e0800040806947002fa0805a08004d5029e44802a080576d0159a8800e08033a3003dfc8072d40248000609556c003c5cfe1c0004a727c400666cd8c000926f9a3c003c0800e5d256a8480040800f5300117c8018080ec0b0005948054080011908006fb00e21500600a661d300000c818828362406a6,
  0x1b7bc00781fb9b40078142a640068090ba4001208006d30092688004080083f0c1830804a08018710b8c248006027490000a3e6ae400d808000ad08001f705b0a501040860740162085af9d000260802e06faa4000e08009c70357f880600f1ce8004808000590ad43880c4080002f08000ad1764f1003e0cb4bc002802fb5c004e25198800065c3fc40026080a9fd00031080280d68c00006081a02f00114c81440800b3f004674812e92071004540826977000be880442b75a0000c08027b30111b88006081af65000824800c080046902623c80cc2a5434016608008bd0120008096084ca7d00005480069c3b88000c080038b004470805a081cbe3000294819a1d10c800ca0801a05000e94803211441000420801433000b7480340c984c000806725c0054084b937000214802e08003731db170800e08088d300359c805a080095f949a00801c086055300007880aa,
  0x21fe1c0120080050300402c80066c153000600ae8d000020800cc70017a480061337200028997dd000200bcb10002208000c708000ef0172ed003c273ffc00620802e79071f90823808000e308002cf016621019a080084108023c8022954978000e080878f00b3fc802a080013d01ce58800a71f6c401b208003f1010100837e09af08900001c809624fd180010021bb800066f0f5400360802fc30009c0800808002810b0350801615ae0c00320c64600004089838000c0ade8000620800ae7bf9dec8088031f14003808e396b00001480780802c8700256c805a0802e25039e18804e02c1f400523acfc8006c0801949049c80801e0d745400fe0449c80060080021d080055d009bf9027ac8adec012808031430011ec802e060be80342080014b083514801e080374501f66880240802135002220801a02542c00706ebbfc00a808029c30006cc80a8,
  0x80bc770005dc8032080092f00a348801208002b3007fdc8090b2ef2c00066db72800240830c0006c080013d08b7088012080259d00709480f4447e7c0056020030001c0807d3f0103f88072080004f08000674343ad00aa03014001de080006102ad8c816a348b30003c263678005a0805e1b00028c814822d1fc0014080005908000fb467e0500168e2ae00024511d88003e080526100033480a212de580064baec70000c0809d01000378804e08002b3172a948020080229101f894800408012b9001c8c800c08008ad003da4800e082c70d000b2080c40807e6b01141880681c86380150080568d00101884ce08008052aa864801c0802fe70025ec800e08001336cf178801c02fd0000180801bf713a4908006080eb81000c6c80620800b6f001a0080240274a80064179190003808001993b2180801c08000bf0dfe7880060eaf840008783e2c035408015f71d00a4809a6a1190002a,
  0x80015b323b00802e080c8390013ec802c080314b000f5c8042080152923ea3880120802beb003b0c8492141c800276087e03d00001c801001f38c00240800a5700bd9c801208004cd0bafd88018100013900d9988006086a84008608140650004c08010a3cb600006097399300000c80d808058a3001d4c814a0b6fd00122d6d24c005443326400301cb2bc000c080204711eebc8046025320006002c2e0002a02e05c000208041ef0004b8802404c400003c01e11800580800757062bc8800c0810655003fc0800e1f2fc4005403047c00ca083ce8003008295d300079880d2080735700027c830c04359c003c55d1cc02ae080472300e15881ae081a59300017480866cd0700018080102b0156e0806a0804b7702d5348018080ed07005fac800c080099b0036b48044663e44006c055eec002a184df00010151650002a04d9f400f0,
  0x8cff50004e080003dc458b48048030c14000a01e870004a038474010c573c0c035c0358b4002e0800a9f05025080a442a46800060801b4100322480480800b1b001a2c80780782e4001c1ee87400140802afb0500fc81181a946c000208004931d2a68804008000b504eca880421b2cf4006803612401de0800fd91d1dc880fc75876000080e3dd0001608001cf00c26480a4080018d1db15c80460f2610000208005f31f393480484200dc002408004eb0041bc80e2080006d08002cf04ce3101da080043f03c11480205766ec0018081d9dd000d3c80580811f8d00372c8332082aa910000c8803a1f89b4006e020d8800220337a4004e01c27800020800dfd098a2c80ac08011c5002fac800e08030010211f0805e0887af700006c80020801c810026f0805e01a094002c080919d000e1481320830f790005d8813846ceb8003a619404001a,
  0x8003ad00e82c80e4038ebc023a13656004d0080327700590080360815677000efc807c080016fac4d3c8024082f54f0002dc8014080090739717480a0dabcec001e0ea450004a08000a703d174806c19ddf4002808025b100ec7c8062080e2870001d0804201afb4004208030fb001568803c0842c8f0002308030b00cf0006a6a41e40060064d34000230fb68001c05208000021b97640034546204004e080e90f0003d880088eeb08008eae19d4001208027e300070880968df75c00b6080b4c1000c5080ac01b048042e08005e758d23c80c418edcc0108064cd400ae1174f800480b48e800fe326ee400241870cc007608031d5003348800e0800c950025cc80ca04b3d800684079d800480280280022080001f08001a34b8e8d001408008bd12391c802408064c90217b4803c59cd4c00ac0809b6f00bf648062,
  0x801619264d78830608013ed00751480280800125080013900d3ed009c075f6c000e086ccb3000128806c0801471016570800ac71964001208003010a4448800c080006b08000e308904100483136b00026083a0270001248010096dda100000c80485b8f9c010e0800b892de9e8804806acc800320822ae10000c48012022100003a0803acd00168c800c0c105c00440846dab00041c8024080055100674c802403a91c001e08012b30489e080cc542b8804960879d9b00009c82000800049080011b0c34c500285391fc000208019990056988024334340003c08039cd00797880060d1dc400580800283078cfc8030115a94005c06d37c00e408001fd10e9c4801c145eb4004228f2f000bc0361e8009408006d31f2570801e1a48ac00901470b401ca08017a500c3e080240806d930072f88040080049318d9c8801408007b500d6f080160800fad0175a480380ec84c0028065b440054,
  0x94079b00001c800c08459df00004c80280cdbfc000808709f30000ac804208002f900f110800c52a0a8002a0848a9700005c807808005930c43b4802e775d88013a0801b6503493c812005d214001208000c51db12080467173540066a0fcf800500dd248001c0800be90dfb3080960801777003c84803c08000c10c1a7c8006080bbb1000d80802408000c708000fb045859004808000d301b0d880666090fc00242936dc018869190c016e0d57e8026456fae0001c080139d0010f880061db11c00180800c9d01e15c801408003e5110d2c802425634c001c08040a30054fc80129c702000a40853dfb00003880420800a971be504801c09748ad000024800e0820557000080802e08018d900116480542c1bc4000c08002ab006534800e080756b01b36880280800c07006048801808131630000d88042080eaeb000174803c081ab6f001a4c807e08035090749d080383080e0014808004d5117810841c,
  0x800053080040907c6d50050080011901d89c8138093063d000014803607a5780010080009708000b50dff9940840800f47009480805c080004303a898801c01a0700200510a3000064451240034080144d086244807408028c1033c7c807e09ca7800549dfab0032e9dfb3c01c408045ef000e2c805e08000ef08002c50674110078080003d04980081680516f000020800119080015101a235000c065c540096080132d0099f8801208cb04100001480040de87c00500f212c0046084700b000450801e080095f7f260c804e0820080032080037101e70c803c1015f4000608195a3000250801008000c108005810189f10014898a68003003c448003a0800c11001a7c803c080002b080003bc5a15d008a045af800600802dd30071588024080006d0578a08050080082114c080801819bdf000760802c9f07bd7480325c290000060807d5900043c833480bb0c019a0c4fe8000c34bd40000408d9a80026,
  0x27a8f8002808002dd2163a8800275acfc00a208003fb00ae8080960800acf05fc9c801c08002e300759c804e1000007aed080c01408004c70064788036080088347bfcc8346080428900432080201e75e0002e080010d12431480a2080065300a680824e6cb99c019008028490010bc807a0804d0502bcd08180080036d0847f080101a6430001804f680000e08000b305359c80120800e21383240802a247ab4006a0801d99016488800c1800005a5d50080186e3cd0001a0800923002f448018081df1d0008a480b805a00c001a074e1800d0080a5cb000378827c08017c90688b0815805368000068c81a4001601e07800b402e860005c0dbba801de02441401e00802c690c1fd4813e116a30000c0f4f380048080050baa4078801ab04c04000c221974001204e3f8000a0776340098050d5c002a080004f051280800608153c50007cc8028,
  0x8001150800251023af90034080090700cab080060298ec001e02eba800309c7ab80024081b27d000900803815f8b0002808304000862a3d64010c05e26c00ce7a0980000a6400bc0068080011b056d44802a1d2ac80028089a46900004880062ae9640048094420f00000c801a062248018c14a850009408012af28b498808007f8280094022a40005c080bac100aca880708fd0a80024022c2000f634833c009e0804c15013508801c0800061080006702508141ac0800c0b0020388006080629f00023c801002c8bc0014af77ec008e414f180030080b4c7001f6881162dbc74010e08003011064f0855e57e4d4002877facc002a5e7eb0006e021394006008302dd0000648022080006522d1f0804e080032b23cd9c8048b4087c003c52f26c0018a63944001e08015cd033840807e037b840056,
  0x9d2e54011e08002ab008b80800208292b50002bc804608008a52838908002034f34002802042400660800d03014a30808002803000280807edf001c808008082a5000ac082984f0007c8802608004c10a9c048022220f6802660831b950008ec80280271bc001404d1940022454e0000620802225001c0c801e0800049059b00818a0807b8b0126cc829408026ad0057cc80240812337000a14801408592670001cc800c0803b11000724808a20195800040800617012c60802408001191624988080080274d00d468808e3766bc000210d73800a8085b22b000028801c08367f1000090801408017b30b5438800a080107901adb4800e09d4d7900000880121c53f4000a08025cd00492080142b3d3801200803c290125a8800604a23401da0802735003478817411909000225448e40006080003d0738c0804e7503cc00a208000ef048120800e08002390184cc83240641b40252,
  0x805e13000c00801219f3a4011408003cbab6654805c58e40400483e6dac003c01f4fc00280b76cc001408279c001291d4f8007687a41c04ca08000b50800581017a39018408033d300243080140801ead01926880240803cd1011ea080180f8fb0000a08008830493ec81740378b4007208017f50029d080720800a9900303c80800801f49000dfc824cb301340034080007f08000c76e1aa50012080dd7d000a98800e08016090014d480160800af3007200800e4105340034080013708003550374c5000e1812e0000409c6e8b0000188072080020b0811748024080046904983c802436fa44006208001bb7b59e08012083131b0000dc852208048b9009b3881fc71c3400050080a53b0004a08016080c18100a38c801eb2fe4800780805f950097f8801a08083a70009ec803a0800bcb01ba2080060802fa50023ac80ba02a4e0000c102ee8006608002ef04b5048008080387d024dac802e080881f001050804a,
  0x80abaf002e9080520800c1100168c80b608022bd02f0608024080310301c318804e965c2400240ffe8c004016fb24009202ba50004e99bc7401e015b98403220881700012082738b00006c80ceb5bb5000dc01b138001e6abd5c0074af47c400fa2c78a000c60809995000234801208018d1014af080081419e000483ec1500096080095501eadc800c20f554000a0800b9b3b6058806208007bb01cf84800a4d0b20000e0801c2d1d5ffc80c4085205100012c8242427ac80276080040f036ab481f6080e143002b2080080801a7b0020f081126453e40008097edc000c080a175000a4c80640800101091764800c08019db002e5c802408114350003fc802032de240012550f7800ead6ccc400d6080052f00c2e880d46b8910002808001e72d8700802a9870e4000c080a7d1000a4480540abcf4f00000c808c736eac006a,
  0x801541012dec8018078b94000c080006708000e5042ffd004414d59c00060833985000068800a034464002a1efe10000c09d9b45000018802a080b9dd001bfc806e2847f801d408f380017e0802947005acc809e080013d11b9288030088eeaf000028803a08000e302418c800c4e8e8c01b0080083f00858c808c1566ec00d20476c0026a080361100044c800a0ffd98008406507000d8512a60002a27801c004808251db00017480380802b3f01fe4c80240222940006083f68001c0805579002c40802003638000120a44f4000c080080f309094801687655800120805a950005dc80cc15fcb405b208032f3004fc8803c080009708000c5510d81001215defc003208001f708002c5010799000c9955a00024080035f79df7880820b4594019a03dbe0000a7ddc6c00203ac0b400580208d400420f7db800604c28b80014,
  0xba70400e80800335048d7480360805e750043e0801a083befd00020c800408019930038dc80060b47c8001e0800b1107509c804a2236b80010044cb800080802a73020e88808a0800511002e54801e3a9238009a08003fd28fd1c80621a89f002440803c11000a988168080062f024498802003569800420916ee700001480d20365b0001c01def801041c51f000220800f6b00c0fc80483ce52c0036080015d024a5080500852f570000b0801e08011c32ed914801879422400460800161545b0881280b0798b00000881b40f66c000c251e07400060802fdb004af0803a0800bb70312fc80240804f810030e4802a080003507896080500801faf111e80812a080082103eb14842e08024d91067f08006080094d020fec802257fd8000380802903010c90812c7496c800f605e6dc0048080337900466c801c0800d210240cc800c0801697002b8c802431638c00142e9fac0064,
  0x808edb001180809a08000a708000c70c34bd00420692580078080025100eda8806e0307dc005e073ec000240835cd5000258803605c16c00081181d4001e0803e2f001340800a08003d16e19e480300800eb1000f3c8012935778002a08001cf080030500d9450018080a5970002c4800ed10b180018676928000602dc64001608001bb08001fd0367e1001e080e1290001a4801401ea3c005a6e1a18000c0585d0003aa2696c00b6032630002a08000f10e0e6c831e0800059b38900808231a6c4007a034fb8002e8383bc001e080002b058e30801e42e0dc008c080242901877c8118596f6401d42174dc01b80803383006b74801605e5d8005c0610f00012081bded0001f4804e08061c7000350801004a0700042712b54004a080d655000b4880420848ba5000064800425a04c007808015b50cee74806e0804223016a2081666199d4035c,
  0x80038b01b234803808017270f7174800a3cc900003004d5e0005c0834b7100081880b40a858003e808014b701101080bc08d0c9f000068806a0813feb000174801e54595803d808057130013688006080286700372c80600800025194f7c8044080078b098c84808a084e1af000050801e0803e5700b93c804e1f859800341c6650002c08026c900170880420c4a2c000a082dff70001e080080800445cb4970805408002d702057880460817cdd000234813e08027350041a0805004858000460800a4900245481f208000ef080013d0b949100180801f0100222081b646916400268d5ea8001e0806f9b0067c4801608000b508001511c5841000e08015c500145c80067a49c8002a0298cc003a0800fef04a970800c0800d1300c31880025ee1b40046082762b0008588044084b10f0002608024084c72d0000b880cc057f4001201b3280046c040ff8003e080034704c2f4829eb7f090001808000ad0438c08020,
  0xfcc84013408011a100139c805417dcf4003c08002574505a48004080782b017154806007782c009008072b30131ac806008003f1004554801a08018c1000ed88066080e5402d0a22d3402a408001370cbb1480740809b51003eb4807c43a0c400840bc55c004a18e2a800063b3bac0028080134300af1480980c7849b000004802a03a348001e1b56ec004234af08000408001fd00b0d0802604a53c000a0816727001a708066080f69700039c8044156eb4000c15700400b80807b2b00e154802a080013d080017f011581002a0802a9d01a6dc81b60800e8f091140862010000132c3c808028390ed000e047f170005831ca40002603baf40100080e3e10029dc80440801c8b000a548012080792b00a118805a080010d028474801e08001bb03f188805a0c448c00041a8b6c005a320e08003c0538500006089364000e02d1280022,
  0x9a266300001080dc080017b4b47588246712df401981eacd40056080d4e70005b0802a40ec14009002e31c004e244760001009b880002a08005111590b4803e0800dab00265080169f0cb403120804cf30349e08008231eb000904da410003a080118d02556c800e08e8200072070d5c002a080065b5f3f9880160fa05c00145c4304001e05e79800121282fc003a0837c390006c0802a08002c524282c800e080011508001e701439100b40801c7304f34880c608059ed02287c80f613bfb0013c2bbd98001a083b315000154801e06c598008403b3000166080134f00120c80a808002bd00c3e480ce1d435803640802113002e8080f008065390003608074081fd3f0003f8802e082d41900006c8008170e34000608031090554c080600801237002c80800608000c734e374803c0801073005e9c808208019970039a8800807fe5800a008069b5000a0880ae,
  0x80042d025a94812c01c1c401260801dd70088f8815e1c0d0c001208007550038488024cfe6c001a4080377502445880820884bc9000024806e08220910001788052080089b00af8c8002086b7000642b9e4800c008001c9085038812802ad280096030764001203a0d800c40803c29001c808072080959b0002ac80d408000b308000c1032f8d0082080004f08000c508241100121f14b4008c080011b02cd2c8010080089f519dbc801a08004e108d5e0801208017bf00d2f480060977f0002e01ac34012c080f19300047480ea08051790060a88338080035b1c9178800a04a9c4003208021af006640808808125c90018f080380f35c000520f95f402120fbd5801d2080227f003f5482120803e1d0067908006904a2400460c6558002c080077901d3c08028081ac5f00039080020801e13148ebc802813473c004e189d8000380817c5d001250801c080033700472880d8163f08002c,
  0x1b3d80072082d09d00006c806c0800115925cd4804e08080a5001b6081ec0af0c8017c080bf7100181080460801a21006aa480b44af6dc000208009350bbdd880ac03bdc0014015ddc0014a093cdc02ce0800137097ad0801a3656cc000408038530673ec804808001cf033cb480064caa18000204482400100bac3c002019bdc4008a026440005409d067b000008803a08008f502b14c8062080195100c9a081ba080010102b23c802a080048b6301f88014080f4250066b0805a08000ad07522c83640801e8900560480725af75000140d2e68007c7f0b900060080029304b8d0801e0815b57000aa4801a08000a701784080b804701001bc0800dcd1bb8c880b6af760c00042e653c004a0800e2f09d45080d8b80b200040080ac63006f60800e08011d105fc5c80960395d800240963c37000010802a2e0f7c001610d07000620209cc00a0,
  0xb28780030040b48002008000590800265056679004e0679b40034080328d00b4fc80920802d6109e39080b8080134300738080a80800bcb085cb08138080037313dac08014080d8ad00045880e208002a505baf4816201b6f0001a0ce23400720808ab300090881a208151b500024c806c080df0900012c802a08024b5007608801202081400bc5c8c24000606fca0005a750b24008a28afa8033c08001190b7f20801c5eb4c8002a080bbf700021c806808055850057c480240802fcf00e2cc810c8802b4001a93be7001da03ef9c003408039fb031a4c8098036d540192073cc000b4633f3800be108dd4007208009ad00ab48800c049f2000320801e4d00aeec800c01be84001623f658004e080025f00e304800608001756e8530800204732400120801517000cb88028087d0800241f0f5000060c0d1400a8090ed3d000024801e,
  0xd52d4005808020ff000fb4814405b05c0030afc1640038055504008208003351223a0801409d5e80024063730054c020ff802e6b6f61c0012475c98003c02427000780800013080018d0dd7c10012081087d00018c800e14020000060800083421eec800a316c2000147a75c8000c412ee0000a080092303c5648030080610f0003b480360800dbd017640806208024d9002f6c806634fe7001320815f6b002ccc80160e20e000864a0da401543e6c940060afb75c000208008ef02f2a8810208648eb000064824c6e93b4002e08008f9033990808a080202709579c802070654c004001a04c009008023bf058bcc80621fbd7800040801d9900c9f0801e080085d03e1b4811408004a305ad5c8062038588005206d34400200800257006c7c830037ed940070082067100009c8012080b569004ce080260dc63c002e,
  0x24f600018b95d100024080074b004ba8802a080250700074480020805f4700fd1080820911c400e403546c023009c014500001483d805c18c01de3702d8000808027d1007238801c083f2b70005d08014080378d00704880d214794c00ac08002514f3f44806608195df000300803208029650072bc801eafde600010152c40005604a314000a0801567002280804e080768b005f048012060cc0002a9e3814003e29e090005805b14000080800617085cf080480821c6d0002e08024539578005a1ae6c40028a4589c018603d2180188058d1800ac08003a9b3322085c4080642b004698803e07bb740016094713f000030803c08041ef000ee8800202976400300879bc000608577990001d8806a0800ffb0a284c80f88385a400127f8320008208001993a28ac80200d180c001ca361dc0002841d20005a,
  0x80144d003b98826486cbd0002a082a2a5000a9c809c0c1c90f00000481c208001a500a58080a20802275023d348016c1c95000240800acf03a488803613a8ec001a0807a65001d7880340800115011940803c080364f0007f880540800aab057f60803cd2c6d800060339b400141860dc003a019980007e08002f901949480500c8e19b0000048006b6d8980064080003b08ceb08036080a00d000dbc80540800d3f0611c4800c080189d22c4648018080036d01dbbc8006080048b0053e880181cea980030080c86b005298800c08003476b700083020802fd100052c81c808001f703c67c80be08007b50098d081100a1865f000010803c083f98034e0800b3f2bfc6c800c6c988c00340ba264003c08021f1088dac8006b7f01800b61fafa400045a48cc0054888594001a115a1800120800d010025fc8010083b0db000354812c0819e7700015c80420817ce70008b880140819db3000da08040,
  0x8006bb058a9480063fd23000060807fed00153c802408003ad0f4fec800827c17c000408017e92176d48002040360000608012b50047cc80580800a49002a54800e080007f09fc88800611f654000408090250002dc805a1dba40001e08206830010748044080475103ce24830005a3a40240080510d0006bc805e080163d003240801494a3d8004c080006502c700809008008230095a081a6052fe401a2c87ab00020034fd0002a08cca6900007c8010080273500243c80320845c3d000038802817cfb8002a0688bc0030081a863000c9c808406f504001e08003d1005af0801225ebdc000e5cc750000c477568003a080b639004fd480489364d400240801387021ad4801e1b25b0001208004492b5a8c8036080796700b880803802e19001ae1f04ac001a080019907bb8080220800ef9001e9c8048082ce8700012c8078421a1c00480a27bc02ea,
  0x8010390053ac8018080038b366b6480060800b8d326478802c0ba730004601f74c000877f26c001e8052580052080bc5d000e048006172cf8001e02d5dc003c19aeec003c080004769e40c800c0f6dbc0048080118d31119c801e4c7b08003c04794000120818293000264803012a32c0018080026508004fd0063fd00563b5a60000c0800a49001f58805808342350008e880480804bf70073f88200043ec802680805ae5005e3880e40c4b9000f60806ca100050480500802d89010714826201abe0009c08028f700e35880020cad8400301372840004131a0c00385c5d3c000a080144509b7a880080807d9f0004a8800608004b1006a0c801213721800304fcb5800a208ee41d00001c80e208006cd60b55080181af6a0008a0e0c7c00305f01240056080098f1dde80800609ea1bf00001485fe01bca8004208000f108001af076a35000c,
  0x801ae300b6c080420806c310015a4803c0685c4003a11d2100024141dc800420365c4000c08006cd01f1c480141dc354003c07477c0010023ebc0002b1ce980052080013705f19c807408007790148f482be0800c2f00136081900804bbb0007808314bdf2c80028080026b06cbb8801a13204400360803749001eb880040436e0000c05da08004e080b893002b74806008007eb052284807e0800869011eb080ae08005ad004a1c800608006b90085c88044023e00001227b5b4000c0c284c006408dfe4000c080128f01184480560828c8700039880c60579bc00b408019a900ad74802a080059f048850805e0800337927294807408001af712d84807208015c11a0a08810e85cacc016809679c002808227dd00123c80301397ac0026d40080001608015370617948362da89d00246b4169401621ccf40000608026830047548028,
  0x8002b30213a8801808001190b14f8801405215000040c5fe800320805f110003ec804e4de1a8001c0800be100489080740803d330005f8810e0824065000724801826038407800800b930fcca4801808015972565ec8046039420006e01b17c00be0800115051468801408070f900ca60803c045de8002eaf6cec000c300354000802009c005419da1400100801e1302df54806608010c1004290800c082f1730007688020a917b8000a05961c0018080153d0067148032080440b000970802227914400300a88f4005a08336c7000078801e0312cc006e02d6e0004608011c5172c44811c3a2c6404b0dc1a5c0010080b417002cc481f208039250392e8809207511c003a0800bb70229e080f2081735f000374806c085bbeb0001348046020478000c080006b0d5b40804e40e09c00120800565006180801ea0d82c00360800397004428808c,
  0x8fc32c00c00244dc001c085014000221d8b0005830e4c0000208006fb100874809408002d708006ad0069fd003e080038b80afe880d208533a1000154850808000430467ac81860e9328014a1edcbc0006027828002408019c703039080020aaa1c001c08000950b3574800e02786800060828fe70003348016028860000635b38c00de0800af10306d880800a5711300000880700817c03000618803e08057ef0002ec8094a52ea4003c05058c002c08ccf2300007c809041a61c0168080033500697c808e08045d9000348802ca539a000723c36f4001808053b90015c4806c0d7f8c00f4095820d00000c81b608097d300462083aa01ebcc002208085cd000228803608004a90af6ec801e080014b00daa0800e0c34353000004805a0808483001c10800a76a43c00fc08370f3000444803c080cf9b007e6c8032085e31300017880063a0e1c007208025810007288028,
  0x86cbb30001d880ba0801b7f0056e483840ad8e4003a09b5d59000018802a46901400544a9f4c000c08895f10000b4801408001752880ac803aa2ac980054410f10004e08035dd049674800c0801edd004aac80620802141013448800ab5ad9c005a30db3001e0199470002a4ab29c001e09b160007a09af340042021d18001c08000e5080064d024c91000e0806dcf00097c801008f58c001e08005650e830880d8026a78005401c86000b008000e308001eb0716c1003608003a1009e3c801e01c3480054c33f100012182edc009602602001a4080010f45981881c691a5a401580814c8d0009bc802a0800f6b01bd28803c0806e1700091080b8080010f01dd6080b0932d80000c08047cb001418801c308310002c7b8a380046791cdc0014081ce470003f4800608000a303c2a880900444980040474738000629100c00e0,
  0x80021daad7e081221aa8b400180866b87000034806a0803bd1004fc8802001c5e8014e0800665027e9480120835af100004880440805deb02acb080721b21c40010026034005c08246b50002a4803a08056f30041a080204eb360000aa6e624006c08000830c330c801e080007f0c9c48805408003f102c67082060802c9303e1f4805a080033701ebf0804e046564000408026c900075c806e082d68300007080360831909000094824005df9402b2083cc8b000100811e08000a708000d3066abd0030080298f0110c480c0080019101296c8084080aa8d00402c804e0ad340000208006551b60a4801e08008db20810080827579bc0012c0244800140b6f30000a08832ff00003c802c081a8400b20803a31000ae080063abf6c0050080035b30af7c806a166da000e40800d2b43b648802408003df08004b1006b7100b0b451500198080109d11a1408102080524300cddc80160800e8f001b90812208196ab00140c81aa,
  0x8e971100001080d20800a610016f4800c081bb1d00085c80340805b8701ca4c801208007c90025f88014080013d055f00808e11bbcc000c080036d005c4c801a17d838002207f074004e080997d00f8b8806208029c30055dc80c00800dd5002174800a0805d41005d60802a080013d03b72480e69c47c004d8a84950002408005271ff428804402ee400028029730000608080e70007d4802408004090445d480a808008c308c3048254080038b007c64800a1e9cf0005408003e525b0d88014806140006608015c1008624810e047d880082081f861001464803e0832f11000148803c08023c90da2608082080467b04701c805617a670005208009f70085d48078643b24000208026b301e33880d80808acb0002c880ac0802e6f06b8508014080077301371880041033e000120d8774006234ab48013e544a240190040f2c003e40aba000ae08001cf022d14807c0ffb4c0276,
  0x80307d0013fc80280800c6d00fda48048080cb17003ef4808cc0baec008803b48400440babb400d875712c005e084b7af00024081be083c41b0000748208080026b02c1e4803c080370300af5c805608def00048080015b1f7a8084f20677ec007c0800f070012248024080026508002e701abed000e120440001c20668800960802069056a54801208011fb0086e8802a080d157003a5c80144c947400660800209ac9a30804808098a70027e080427b8144003c047d74000a080dfd5000c3080360e34e4001e72e448007e082fdd3000384800e14add002a68c67a400ca3508b0002c0a69c2f000008802e763f44003c08045e3004a1c804208001a500ac8080a8080026b437af0808c080648500e938844e1587cc003c080006508001c1256495013401a494001019326c001e08388a5000240801410bc2800060e540c0018080006505bd3c801c08471d7000054801a,
  0x800ceb03bbe080380a6850000c0800bcb0028788096080af57000d0c801208000b308003ad0280b900340800eed042ea0836e1fb7f400f608012bf2326b880760a220400320800509025bf880962bc61c001e7212e0003a08002f9046dac8018ab9c8400260222500024080018d0385788064080a0790047a0807226aa74008c1975dc00240816f3700023c80100ec84400682f31940028080297500789c800c4771740002110fc0000a026d2400060801f9d01632080c2073a7400420e8ca8038e65dfb401922d5f28012c1dd30001ee0809140046079a5800b0080033b7a89d8800c730720007ed8a03c001008030d100c5dc8050080a65d001c0480180d633c000c08034190006a4808e083e6530006008030080026900816080540afbd800121b360c001214ebf000506fde70001608006835a82448014,
  0x1644b40008080045d014594800a0804ce70065588024080925700a020801e08001e7008c04804e08071c9000918800607acf4004208004eb030fa880bc445b40000a1a80a40006bb79a0000c08037ab030d6880780f74b80014084743d00019080a001d3d00026084400f00013c800c08001b124002cc01c08017631baeb4804208000c508001670392d100062e32cc005a28000058407b080720b3d54000e57281000340800a97137298802a05ae7c008401f5fc0132d7f5c8007a995bac00be151818005c080fe4b0006808046080170f069d2c800607f87800720f732c0042080396b05028080443e74a8002a0996ec0012082896700008081ba0804faf00a4c4805421cdbc009c080002f08001a5053fad009608006c503c0008080080043f3e9500807c0985a8f000018808c1b1df0022666f54c01164d7808002a0d95d400100817ae900039c8072,
  0x664950000c083224f0000d880306871f80018080092b4a20388044082cecd0002c0803a100000d0800061be6c5d008c491e0c00ac9eac54000851046400186f0df4003608003d704f030801e080404500437c801008020b108466c8018080023902fdfc8002033220003602699c003c4a744c001808bb68700004c802a08006470277b880782032a80058026508029a0857dd90000cc82300800e7502ce54821c08003cb183b2c811e1d7bd00026573a540006020cf800f4080003b044b50801425ca78000c08077ad009470804e08000ad080013d027905000a04ffe0002ad2210c000c1b2c64002a299520001e080e8790001ec801a03a070002808000b508dae0804408149530001888046416fc400720804729000558803c0805d170002708012032c9401223a5ef803240854c5b000040809401a718001a0805dd7003c04843e0d4278002e,
  0x8019c70009a0800408031c302c928808a062e440050080134900436c802808002e7006a2c8002080010100ea70805808000350ae060803226085400580800bfb01062c800202e658000a2feeb4001e080909b0009d8802601e20c037208035e7000898800a080152511c4fc802608127df000868800c08003d1009290804608009c703fe1c826c0a7b3401f608007bb181a408008d61050009a053acc002408003fd692bd4804ecede88007e08030d7001d1c802c080025f388714800408002950210cc8048433cd40008037dec005a08004eb030758801608009ad1978d4804208008233ac57880020800d550032bc80d04b03fc004e08031ff003378802a087dd1d00003c8002080015d02d220800c08062ff000fb8801e05ffe4000608005c92024c0808e08001af009e7c80bc9dc81c0022080017b080030101f1e900cc05439002520806ae700cda4865608002f501ed00804c08010f300afc8802008fee8001c,
  0x265280003a084392d00012c802c01b1dc006a080cf89008ca080a8082ed270005d0801e080004708000e305f2d50006040e780030080034716372880bc083cde500005080d20fb3ec00d0080063d6adae4800208cbd2900002880480ae4ecf000008809608056f3003ab481360800043079b00859c080d65d00659880d6080024b0086948120080442901f554807205c59800140800871366950804005697000c80848f6d000040803c0809f610004b88004080254b033b40800213e35c00040801051002ed4801e0802bbd0132a8801401abf00016080007f02c13c803e79c888006c0dacf0000c153fc8001c08011c3023a00802c594808001208001eb814814803c04abcc01383e36d4042408001f70fb28c82660800223187358811e1f440c005008000e32d124c8022080038b017b68803e08000b3017e6c802a08021f108eac8801c77c220000c02080800269e956c0028090a5cd00003c8026,
  0x800fef00925c801805a88c0016038f8801aa171eac0228080575f00237c817a2fda5002346ef4a800b4cc9600005608096c10010cc801202f65000363028cc004608044bd008b0880ec080094900c020800c07dfc80046022c2c003e90bfc0002a08091c10007dc8018142c6c0070080151711790c8054082b4e30004148080268f9c00642224a40014081c43b000b6c803008002390544ac807243cc00000608010bb3566b4801608043e700ef28813e288f0c003208001750a6a1880a8080035501b9288070197c8800661ed7ac00061172a00038884dd00268082c20d00096082c0080026500662082ca7408b40006a95f80000a178d7c006053046c000208040310048b8802e081070f000f24803802648c00720804f6701a8788064080590301b0f08006080f22700075c80b4080033d01518c807408003a9080058100445d002a,
  0x8047fb000af8801214610c00620800e1d01f45080541ec92800d8084c2c70002088016063f6c06ce080012502885080100b103000181cff80000e0c440c00480801b6b0ffe9c80480852d2700002c8070aa8c74000810f5ec002a0801f9709d00080220828ad50001d480480800a49006b94816a3786b8004c0800d3f845340804a0d90fc0028080010104e6b4800c092cf40030080078d20901c8026080151f256b88801c0ef82000aa095584000c0808c8100a2bc80b48d73f40142093724500001882000800b570020c8840c080085d003750800808020270032608036080191b0017cc804c080546d00204c8020034904000c02cb240034022d7c0060083b440020cc8a7c00640815fe9000cfc8062100008320ae90806c080020b00dc4880b80801d7b078888810408009a9001e408006081b4cd0009ac80100800097050994801a267320002808001af055b908026,
  0x81353700010c80121bb3e00018080c013002dd08018080bfa1001240800a081357f000e04800c08006b904815c8062060fd00036c2fc44003008010c900e72c805a080909d00271080cc0801f91010378804c03c1e0001208000830c7464801e08003e5008c40801a08021fb005d4c807c0801faf00b8a4804a0800b2d00b200803a08030bf01db8c803208000ef01f5b880b4021d4000220802cb70081848080080008b029fd4804204b518002eaab4f400565ed7b0014e080163d00711c865468136c0072091d88000e06a30400be080d2f10003908020080051b903130805e080179f159b4c802006b4a4002a0741a000760834b3100021c802a0980a000140c85a8005a08161a1002f84804e0805d130252388046080130708c06480320813c15000cf8800c0800191010fa0800a05762401220a3cbb5000008803008016db0e7338813008007bb00b2f8803c24dd7000360276540006,
  0x8002dd64dac0803008003d77361a080060801675000c3c806c08001cd00c6b4800c25343400180802b27002a548098084694b000064801650e848002602a83c007094f71c00ba0326280042080078b006a748096080460900c67880aa08002d7005ca4804c0abb1c0020081564d000d7c8118080021d019cec8396080007f025800800e080024b02d1b480a81e40040042080131941d410804808cc80000a1b5454044a084846f0002288050364b9800100815b1d0023b880600806b39002418802609e81c002a02b1d80072025c0c000408010bb005934802008003d107574c801c08023e3000b4c801413d2b4006408008cb00f084800e0801511012398801e08017bf0057f4801202690800360800779040f3c804e02746000289ccbd00042d16a9c00a40800eef37b854802808000bf067224824c080052902187c804a0800757028288801008015050887e880ae049cbc0044,
  0x26719c004c0804f4900033c807e08010b1002fd0805a082fc950000b48044207b74000408126710001d4801408004450142cc804c0803f9101fb0c802408236d50003b480545a29c4001408145cf000254804603db7802ac503df003fc23fdd800140bc15000760834b40068abcb44002808033ad02a78c80c2d90ca000060cd804001e080074f025a788024080001f0dccd0801c080345700073880060c348c0008148e5c001e0800e4b00764080942ee438002008a2023000038800a080af990059ac800854ef0c001e086f6eb0000c8802209507a900000c80540538d400680803d910005d4803018973c00a8032c140016080010105fbe0820c0738b8045c08004cd0227908084867a48010e6b6434001608000833fdec0810a080766f0012ac8064070c74002c188d74000a0801181016f68803008005091e60d880502ad808001c,
  0x86bcb700005880280837c690000a880980ca64801cc0809da50077108386080179b00121482560800c772eeac8803010c0f8001408487ed0003508010080100302667080380805633000640804e56c1bc00900800257012e24804208002ab1fd000807812c89000480b7e800004080044f01eb288030754488000247984c00dc08069df000d2c8008080246703bfb4808a0800293193138801c08005fb01c500802406d1e80006263ff4001e08000c130def080e00264b0000a08018ad01d634801e08003010341a0809c0e422801560800da3001d0483260fabd003fc69f9e8000c0800c7304042080047d3658002675e18c0010080221b0072e48066080032905cee080322ecc640054080e16d00036480280805efd008484808c4256ec00241602ec014e0374b800140814ea5000e20802e08007cf0111fc80480434ac002a831ae00074085ddf10002a8808a,
  0x8023f30de8a8800a0800049080043f03acbd004208006790a5f008002080089b12aa8c802a081a25d001858806a0a99d40020027dcc00ca0800199043e00804e0800ad91b074480381c5784004c08092210001d4803608359470003f0802008c9e3b0000508034086da6b0000a88050081f9090000f8801205dafc007072f5340012080070959448080da3375a400c408001a53865ec803209468a3000020801c080686b019ab880240f00600018326cd0006c08013491ae39880de082ba5d00009c844c7368a40384081348d0001e4801208a5c1d00002880a80802ce9011e288060080dc490004e8804c0803b5300e1f0800e0412b4007e08011fb10a2e8801c02712000542dc34800080800c6d3527a8801c04ebd000360a6cbc002483fdb4001e08001d3080061700cf010002049cb400580804ac500528c801808041e7001944805615875000461d094c00540803eef0007ec801205f6b800f8,
  0x1b2a4800120800469022bfc80560800f07031198806608003d701133c801e01e550001c124218000e049fb40030081d813000ba480160774f0001208000df7933bc802ac2a82800ba11e74c000c02333400c2080db170022a8808a042d94046008009351b390c8074080227f12a594809a080025108002a50117a9013440a330005a14d6ec00840803071000854807008001155369dc81620805ffb017730801a08618d30000a48036020db0007202329c0010080a5c10006b480181ab0d400020840bbf000068800a0265ec001a08005b33480508028080103900e4c080129d4e74004a173a980030046258001e0991137000014803a10000498719088042080023b08008510091ed00723abb100068572b40000c08002b300dfa8804e69160c01000800ffb5381ac8108082e1ef000204804402ca4c012a031b6000e00800f7f008ce0842068e5a00204,
  0x8034bb07201c80060dc5a00058837a50005c129d7801fe080804b0173cc803011ecdc006408014a10d7cdc801e080061123b278801e05fd3c00187c05b4002a080007102f89880427e07d4008002f5b400e24db8300090080137b0080d0800e08120d3000b8c81780802b3f00dbe48470080051b00e0bc801c0806c05009834802401fadc002a0800151011df0802008001010373d0802408001b1026438808e05850c000c0801607002cdc805608137a10001288048765c28000c0800c613196a0803c6f5ca80034683e8001d008003710062e0800608be8d3000094801c02247c004e241800002c08010910019188054080c307001d008054377218003a080001798234480501ded2c00828217c00248094ab00378bcc440000a0800d2b0a6ecc804e08010a30068108048080042d0f468080f617b8cc00d23a0230000e0712c40016,
  0x80047f0033b88322080267b00114c80bc04eb2400520501a800060802ccf00051c80140801b7300c3d4805208000e91a1a80801e080025901575c80201dc1d4003408003a9021fe4816e080001d528b4080e00800a6f004d008054088fb4b000038800608005f30c3ddc80280806d5d001d7c8008055d3c05bcbf601c006c08045ad0005f4808424480c003c5abff4004a08000250eae38802e31d184000208182210003688066a39304006002515c00ee080006d08000b527edc100c00d8540001408002ab056608806408012791ce99080300802abb033b70808c2525a80100080034702de5881521559ec01fc1dfed4002a01a328000608002511463ac803c4c9734006e3fb248036a2b278c000647782800560800a133476ec803c080718701876480220800ae7162cc08020036b0000280805d4f0002d080a8860d60000208002a10061e4800408096d300042c8014,
  0x358958001e2d05bc000a0882b5b000048800c080159b026a90804e081ad7700018c808408004c17acf34805a080292102e9688044317690000a09fb8fb00000c805c1dba5c000a08020fb1160108026080ae1300a634800a08002939930f08038080019901e980802842b9d0002c08072a300d378807003481800541d313000860800223170bcc8028555c84002409000c00c208004c7005b4880480803983002a288012021eec008209e91000060801cb70074c4806803ef0c01a20bb170043802ac60007208007ed035f4c8026060910001c08001850126d880540801d6300279080326c258400303730b400465272800078ad607000ce08001612ac2248108080d0ff00012480fa408ab000f601acc4001408017950f54d4801e068a2000640800c2500a608802c83a28000120804cf300062c804e39ebc000600806db10034008024,
  0x804789000348800254ee3400161aaf48003008001bb08001df062719004208223ed0000cc8032080f667002590806604b5b4002a08000e90255b0804e22fe34000a08013d502c4c0803c0e5f3800cc0a2ed001b817644004a2473b8c01b801d2f4000a0829767000708804e0800a49006d5c80141d5c6400661800005bf0728808407dfe0002803681000024964140024080050900508c81200801949005f0c802808019ab03c3248060080014b080015d013cbd005407b12c001e053790001e6ea6b4002c080298300239c800aad94d8000c1989f0004a08005b31e3c94803c0be42c0070080a4ad00722481ac0d070c01ba0838d77000168801228500c00540542ac00d808004e1003894804a03047800a694826400920859dbb0000e881fe0834e4900087483300800b8d003c14804e0800679003aa0801865033000100800223068f70802c,
  0x8001eb01675c8780acf1cc00de7a90c000105c70600020751960000a36b75400560808207000260804829a6d0001c03f1c8005a0805a1300264c8042080380b000ae0804e03a19400060ce6b80014080b119003910801008070c3006a5080302aebb000123d4ab400f801e48400041710cc000614a7c800600800c91158fb8808c01f8700010678bd00048080005339a02080240eb2d8001e0809faf00453c80569b42f0001c08002bd1343288024080016fd3cd10805004efd00070080139f00fe1081740800b5d9ac668852408596bd0001c081000b844000502f8a6000302e87c0001219b16c00169d1fd00044080222500ef38807008003fb0170b880de0eb494001e019c5000a404dbd800a208038cf0029cc800a080103d0366f08012080a649004014806e01a030000c0801d21002af88028,
  0x59098c00100802383090f9c80360806d0f002c288062080dd1700766484fc080012592832c800c080010f06b724801243d850000e0832aa100016c80640813e3700027c805603e84001600b5e00000c0806241015bb880081a4fc8000408022f7020970800e0803bad002f84800c08004eb01165c800c0806439008dd48028080089b023634801e0822d690000d8800829925800360846e73000184801808007cf0e4d1c806608000ad0800515022881001e080055d0179448054049a2c0024080675100a49c824c081dcab0000c4826804931401d00800ae700e744809a080044510fa28803c1ed320003202b12c00ee08007bba172a080140804997001658801222db6c0004080031d03d224809e08047c3045bf0802208190c1000174804e93147001a412ca3800080bc6d800765dafbc00060800065026460802605c3d4001c09e3f4007a14d298003425d4c0005a0289140008,
  0x5b6ba0000c020c380078081f2af000398807808003df0239d880d20813c990002bc804808051df013514807e080019108009e3008cf900d608003e51bdfec833e504cb0014a0731ec00483eeef40022082204f00019880480d64e80054080039743a3d0804a084bea500011c805208004ff03040880a4038830001e08005a7011c0c8100080109d00bd2480140800e4b00e07480220800f43015d08804e0805045000eac80da08006f1a27bc880dc08009ad006900820c078868003008029a70cbf78801e080013d10b6dc8010b5c3d4002405a33c0030abcccc02ba08000352819f08004019878003802640800ca080decd00293482720802467000a608016363c9c0012b45bb00002080038f0dc92480840800419009304808402a28c0036080089f00f970801602036400085ab05c008e080406d04111880540269100230023dd000220805a77000f54802ab454d800c2,
  0x800029080044f15768100082ba830001c0800f6b4de8d880445360f0001e080429d039e6c8010080035b06dfbc803008006b90174cc8006117138001a45346c0042080062f7e3d30801608002bd00900cc014080051b011674801234f8c800048c6190005a4d6514000e08018f518a52080e8080029324045080120800de50073ec802a07c308007a080081534bd9480821a12a0008408107c3002bc880c603477c025809bb94500000c8606080332f02133080b4080191b005e0880060818b1d002634802602cff00036080474d003734802a0800ed50015d080060806929000b2c80405e529400140801cb7000c4c801c16afc4001a0800bb7001ff0802e2efa4c00060800025110e68802c069c70001e0800053034dcc807e080090701f1a8801e080cae50001cc8070696b3400a807e504006e9756d0001c08000e508001250b4829002a08009d94f72d480480eb6bc000208045ad008cb08018,
  0x8178a30000e481e603fa9800a21f2144045c16523401da034f38001e42e39400325c193800060ba8a400240801931213ebc800608010a52e1c38800c03ce5000060806e03000274800401bd5c005c08002cf068ce4804008003e501aa0c80141230bc00720b6d8800120801f750053fc80304e5fec00280800419010ac482040805cbd00c3fc80f608025130428108026394c2400de080034709f35880ae0802c0f00f314802808015cd05301c83e408005f3002814805a02ae4000206a2080006c6b64f800360806a7b004ebc8004080014b080065b0151a50060bf981400802e79b40030536dbc000a080006720490080200424c0004e01de8400726979c0002408019fd000d48803a03e61c001e08002955d0018832a08499db00006c804a2fe960000a0802543001c7480560803dab0009a0804608043e101b36c81dc11f71c056e,
  0x8017f5006390800808030cb000620802e0800025465894800e0a9ff0500000880460bd51c003232df08005a0806065001e5c80940808d79005e74815e08006c57cc220801206ed1c0040080136d0019d481280817d0b0004ac806408046f90136bc852a0802a250608b08036080040f078ae4804c080eaf50003fc802a08019ab05eab88050100dc8000c87830000180802ac502f390802a08008ad8f1bb480580725940042080f38b005c888012080013908002230229ed005a02aa50007a33eb64001c081e5b10000cc80303547ec001eb9e3f8000e081799f00032c80060802051002080801c0a6d28012e2877740076080d8ad000300802a9ea69c00780813d33000b7c802a025c68000608015b5001f74804a0809a7f008f3880060836e7100011c8078765b8c007e09ce9a10000108078024460003a0800a7f3aba44801423a41c0006173308005208002811163f4815c080011501bf3c809c,
  0x14f9f8001208d587b000074810c08006b901ae1480080802e010b5e74800476a5a4008a0800059915960802a588e7c027808009c7003cd4800a0800407b9f808801a080ebed000104803a0800119068ee0801e06f02400501e536c005a0800fbb024a30801608177b3001a0480020f18a0002a0800557211094831e0802ba900647083e4080329f022078800c0817203000b9080220514440014c80594005e0800f4f0b428880d80d654800600831a39000258801e080098fcd49ac805c2f1ddc004e08000ad0254188012080062302e3948054081890500011c80280cd59c001a04e3e8001e0aeab4006a0803bad000d688012080038b0800445005e2d0060097532500000c803c01eaec00c03965ac02e808125d10002f4822207db680002a3eeb4001c01d0c4003c080968f003264800e385b88004201d0ec007c0802da900510c812608079930103e08092080bf4d000e0c8046,
  0x16968c000608116f5002fd0802a8e73f4002a3c9d38003c01ee70000e08605b1000074802408005d5002654809a08002f5009378803e081c3850015a4801826381c004e535db000a80801b9d10d9c081fc4c7aa800cc0800bb923f610804e25c164005a0800a7f44c4608072080ad81000ccc80122382480008031a38001c0801c4f003c3081320ab4ec00ba08030a9032a788134126f5000f0080312700db5081bc080afb70012b8805a0c05dbb0000048156080e7e9000bf88024080963d0046f08064080146b00c918805a08001855086ec80440494fc000a09f3d11000018805c080085f4718008004080077344cec880a8080365900271880420e8f2c001a02a13000060801aff0b58ec80b8081b2a500048c8164080762d004b1480b808005f30a6b5483383ecb0c00a65776800012765abc006e027b80006a081e0cb0003b4803c080076d0031a4803c04020c001a,
  0x512eb00014053c380060080139101b4188022080bee700759c80da053170006a1d4abc007e01aa00005008410390000e08036b3ffe4006408009ef00a1c4804a0802fa501fca8805a08286b1000434802ed5b598004a08038c901c5dc803a08000c5080011901c98100ae080263b00ab6c800e5d869803903e591801f8080037700597880060808e25009c04801c0800685048c54802404aab4003021ad94004e08002f941cdf080b47e3c180086080033d02ee948112202758004a08b94430000948060036afc000ab7ff3000b0080075703d99080ba3b0524006401fcd4000805ca14000a021c300072087b35f0001448044d228dc007c08a09c000623a3c00020114d0000700801541002e20807208016e506fe3483660800347949d708176309584034e081c70b000c98802e0bb8cc003c0821d51000354802c08001370348748010,
  0x8002c52fbff4800c081224d00026c80300280f4000a0807a1b0031f880140802593003e6080048b78c80026080017b010144805473a6b4001e08ffa310000388030080062b00425880060a9ab4001e1a7b8000b8080b45b0037b080b4080010f08001f70319690074080490d032540804208010211a279c804608000c7080013d01b51104c40806e15000278802826a10801f40819513001f7081840833e4d0006d8801408013190013c080240800bb9003238802a080b8f900161c817abc11d0001608035b7018eac801e082255f000078806c031b90005a275c94000208000e308003d701e3e9000c3f1c60000a08013810acb2480145ca59c0052080010f3f744080240d82e80134080094d00c3b0801e0800de704a84c801e0800c7700218880340800529007e9082160801a7b0c06cc822e08006ad05245883660800773062de480443000340052ac68f00020080c91f006350801808000a71bb6c0804cb150b8002c084ea790001108010,
  0x802e85002918801c0801ae3002280800202a6d400480476cc00660c112000220804409003ccc800c08004630d21a4803c0206ac000e08006f70038b08024375c08003608033eb002cd4803c08023bf09e654807e79d67800ca04aafc01f20406500014080004f0800097471d29001c03bdf00104a63708007c04521003aa213acc00300802773001cf4805208005990d58b8805c091c15b0000208076080152903e90481980802c810039cc80e601cee800160231cc000e080024b26a5b0803a0837e400320840e8003408009a900d8f0800608086a50006548002b27da0002a0801327000fc480060800251008d4080d61218cc009017b23c00d8112c44009c02fa6c054608032ed053700805008022ed0159a080360823693000df480640803b9f04c8e480140800a6f002d7c80066b96f8007c080014b034200800808002a500b8f080ca08003b903c98480a4,
  0x1bd2d0003a080023905f0348014030bb4000609d078002807dd18003808050a100282881420824b8100008480060809f4300df6880d2080370101ff4482d217cd70008401d248002816add8003e4d86ac00d066c99c00240800e090f2e748006080095f00b358807ebbc86c0080081a2eb000df4824a1cdf88017609c74a700001c8006080411500166080600b3420004e0227e400360d87b800460a53f5d00000c80f8099fecb0000148058227e5c002c0819bdd0006ec816606be68000e0800287007c0c800410185c001808075770197648032080026b00c47080a0286dd0001a5ab24c0070080329901575c802c0800305080060d005055007e85923800340802573000840832c2aa3e802bc09418cb000030803608052c901a1b480020800061034d00804e0804b49000374804007995c00240800abd016e24800608407930000908086087a28b00013c8066,
  0x271840018ccef8c003c080908b0071a480880e172c010a6d1ba003580801c4501f3b08032080f79d0015a480823a72f8003209b1f0f0000148070032d9c00380bd7ec9000004805a041720008e1fe65400e4080103f01b4ec807408054b30012a480120827e23000350806c080652f01d038800408004556c669080180807fc3001560802a97181400ae2964f000e00803215000950804808000a72ef2208180080157f003ce0800476fc380024164bb000320807a5900df54802408448330001cc801c080332b009cfc806832c80c00e208011c316c428834e03dbcc0126081832f0001b0803231db4c0046080037733c30080140800dff03bb5880040805f0902961080e45738e800140817ed90000a0800c161308000cbcd2b00018037880013c08027af003a38843e3dc944000e3c86f0001e080e63900188c801008002950371f4802609fb38000c,
  0x18af7400480801d230cdcd480080802aeb00143c800a01e07800303107e8000208075eb000b54803640d1f800c605e784011e080030500d38080420c90b40090055cd4001e080e9a10004e0800c05c5f8000e08001bb08c114801c02c67c0014080028d005f74801c80cfdc00080b5534001817f46400302ba6ec001e122758001c080026504e6c0843a02a4f400cc08004e17f1fec8400080577d0012b48048080008908e9a4807208002dd5808c0805402617800248c76f0002408005770a8a98803e08027e302d29c800c0ec65c00e408004cf01fa84803005de6c00360302200018daa9b000360e989c005808069b3000474802a080004f08000b505754100240815cb90011288042665b7400864dc3c800221787f4005a080118d024e10811a68733c00fe08017f300b1408154130188018008000c75135288056,
  0x800b8d01d82480425b7420018008001f70741e0802a0800f293142b4801e0842f01000230803008009890b02f081180801ab10089408186080707900efac813a2cfb400016051e9400420801337019d70800e05c20c003a08006bb0e19008012080b4e30015cc806609165001520804bad000adc803a08002dd1b2658803e05092400280800c612003dc801e08084cd00b6d0800808000e32fe8e08004120498003e08532d50000f4809c0801c2d00080c83f0adf1d4006008002dd0800407008c6d00ae283a0800f0081dd97000f9881b002ca8800a8030d4800160800259007044805a62bc68000208010fd064f5480520800175080026b00e91100180400200054071448008008007cf0021e88058026478006008001cd08001eb01ae39001e2208cc00d8c58bcc005408000f10800107018b950012c1c89000140807b17006088806a0800e3b0a005c83c2080068509583080a2080f9e9000f2c81ae0800d8b0388508012,
  0x70bf78053c2ccb40004008001f304eb40803608052c0026993298004807d5d80046080f7eb003fcc8020080050901ba8480400803fcd0008dc801a02a308001208199930008b4805208010c9001b90803c09107cb0000188024080017f016e9080203a0c10006c08026290dabd880d008007e1332ec8824e0800bf5001d548004069bac0080118e74000a08000610800595072d81005a080af75004d94800e08000b5080036d0454d100600800f6b2c47f0802a31a93c00de08244990001a080243667580082080094902e3ec840e08074b1004608801a095e3ad00001c801208786430001a080d208003b3a311d48006082ab0005e0804ee9006e348008023ec4002818d47c0054080028d02ce74806e080110b0632b0801e22885c003a08d42000025965fc001008005150a0b5480800d08dc006a097398007e08000ef08004bd01b60d00d2080008308003290adb39013e03c39c00560803299059d20837e,
  0x1738dc01500801db70030ac81364a64d800a8080538f000378802c0a9270001c081f4c9001428805c0807a9b005f80800c5d50f800242da96000ae0801529000e14813608016af0029e880e02fe3180046080377f000cb4818c08011ab0b436c813204e57000e008000a7080025108afd1005e08019a9075d5c800e02d9b8001e086047f00005c805a0290a8000c09cbc41000010801e080b6db000254805e08005f35cad688066084667f00003c801408002a5038aa480487b77740076028c0800a80800d55017cb884f20916ec00301d8fd4001a08127390016c0802a3202e4012c0a058c00520802ec1007050805c08345d1000638803099ca48003408008bf0909f0800e01c6ac002809c654d00000c801a0802f810011b08018080121d01f7e080ba0f63bc005804001400d40803e29001c0480b8080037701305c80140814083002a0480f00805b1f0019548022519cd801b0,
  0x803ee104336c801272402800061cbfd4002408140dd00352c80303cb74c006a10ba20001830387000206cc250000a0807ead0024b4807808000890cd19480aa0803307016d3880821d89bc01080803d1900671480e008a29df00002c802a12f8300144054c8801a408000ad08002bd06472100ca0800e8f5108c481da0883767000138820c0800a21046b808010080019105c8e0802431189800029d8b44008208000ad067770803808018430011208010080179b003a80804a0d1864000408003df0a36d4808c19f66400760801c8b11bf2080860a385c00ba08005110116208094164178003e080d06900035c80340804c0f00246c800c08038c900ae54807802f37c005008392cb00048480d00844a41000054809802a1cc02b60801543021ab08114056d78006206991c00be0805209001db880140800b151d2420803408030c7011d1880140819fc10000b0801c66fc78007a,
  0x80dfa3001b18800808052c70040d880765a8e8c004a42e3180160b56cf8015c080e917000e70803e0800581009a3480240e51b40030080357100157480463f1bc0000c03130800c202b6cc0018080152b04799c80704ff524003c0a4ed400260801ce1000c7080700b3f10000258e9ec0066063020007e15ec4401200803c8903108483ba04e730000a0800d2102d39c8092d0f1480028095fe8013a080e4710029148196264d38000607dea4000809274c001208007570043a8801201a09c000a059190003eb7ea94003a0800bb93112e0801e1a39f4000601e888005a1f5eac00186c243c02820803aa90008708068021aa0000a140ed4000e0648b000ae0810651003eb480760806427002d7880bc080033b68af5080be2921f400b62ded0800d608ab1e10000cc80c8,
  0x3cf570004e6fe6f400120846b8500027080140800295025388801002fc58005a087ebb1000084805603c57800460809953003e94808c0801e0700ac6c80040800a5700b274804a080023b035fd88018080f1d50008a882ee27551c010c0802573056cac8408082202100009c8002042a70001c508d88002608000b3c5766480360812c2f000560802888041000540e9988000e080026b006c44806a0808f3f001cc880ce7019b401180819397001944807e0447f000263c41a40022080642b004620800289ecf400285c1954000821089c021a17419800c0023a1800200804fff00e408801202f8cc006007933c004808317b700049c804e080028355e338803c0800083080011b082581011801bff002cc080a309001408802e126b6400025df80800e408002339b807080343a79e8006608030b9043704808c0827ebd000634805804506c010e,
  0x819c8d0000a8803808001010a0d98803408128dd0009c0807408091bd005a58800c08020ef0017c08004080008906e718801a6548fc0004afbcb400d20cd068001a323b4c0072084871900004080400802f4500504080144a3258003608f1f5d00003480a627b6a000c8080019902d6d0809c08018fd01fb9881840801949015c90811608005fb018074847e0801cc9000d9880180384480078080a229004ff880260801183008a2c800a15a998001a0800445145c3c8004080ce93000ad48014080136d2f3e3c80421337000028080015b398a308018075180009261efac004208003d102427880122b5d9c00fa080006716d3408066081f10f0001ec8042511530001408709c900002880fc08003b9008d108094080006b0351d8821208009f70021d4817208005db125ca082060302ec001e080092f001cd880220800071080008320d085001e0815e510000a8815e0817e1500086c816e0800e9b030f40816e081421f000694803a,
  0x8005d15cdcfc80601d9d8400380800971001ffc803001d0b4004806388c00060862503000028803c571f700082080022d0800287009d4502600851c8f0002a48016080a9390001e086e423266800120964140048080528100e7b4802c04c094002a08089db0095d880186d0208004e022b440028080160f0410f480121f08d8005072afd8000a080207d06192c80680d4c6c001009fbdc003689d55800080834921000088802408003d70ac730802206060c006e0816ab10000d0805a68174c000a1874580024025320003281f3d4001808068c5000224806c080184d009e8481240c94ec0042080b59900199880180800dd3003ca880aa6bf6ec010e663158008208033d300570c81e2396c80007608114dd000abc860c27c50400200800301005d64800a0906d8001e03b34c000c05d03c0006080067f009d088018,
  0x7955e80012671cac007e69f0d800540736b0006608020ab013404800808130270000ec800c0800161041864806405154c005a0808d91000420801438efd8001008106af0053e8804a0d4e6401360818ead00019881da4c4b8c00c8091ea400de130178020808001a3725ad880b62d3adc0120080fef50002bc807608013810017108038087255f000040811e08048b9000bf4804a2c7b50003a0806e9f001884803258ec28001e5e8efc0060080e755007154804015711c00063ff15000906f3db0001e08003a1003f3c806c026a8405b409d249300001480640800151024c0c803009aecc00780820bbd0001148098080055118cf2c805201e468001a08015c100502c80541b27c40046080024b64b42080028a6c440058212274004e0861f0001e10c50c0080089a29d000044804c3c503400aa2b8b98003a,
  0xdbaa800281a6ec8003c8059e0003c080063d0095b88042080002b0fd53c810a2124b006160802cef032d2481e24fbe60004898add00088029280000601a5bc00240800905006fcc804e22485000021b76b40028080035b00a2e4802608484df00007080069a1f54009008040b1007744800417e53c005008079b700889480301d680c000a4d4b58003c081c43b0000f08026034124007e08000b5c0f898804c080004f141bd0800e0be46c005e3428b8001e0807e61005a54804289977800080804be900ff6883de2aa084045c0a573c001608004430046c8802a0800c5b00258c800608005770037088048080038b0b5e78802a08006791f2bac80480812b99000f84806e08548d1000038805a090ac9500004c804c08139d5000d5c801e080089f0296d08080037e500060be3e100006adfb9c001801a5ac00b40800d8119d594800a,
  0x17456c006c08061570037c48036080ac7f003de8800a08003d75069ac8024480d5c0014ad01bc00160721c8004e0268bc000e083152f000110804808001b70cc0a080460804511028374801802b7c4011023945c003a08001f300dd10801e06f63c000e0809de7001178802e080008b08000bf60af4500e608011470170b081120868dc500014487080800287b9ce448044086e34002a254d80003c4711b800280803feb00c228801a08035e70036bc800c01e85c000408062dd001df4801e06e478002408000ad08f8e080620804b43003c7c80180a23ec0030080191b01b814801802962c000608006df005c30801e08038d7041fb4802a0800cf12aa84080420800a6f0b806480360800971031310801e08079ff001ae480ba080501b001520804c080bc83007c688008821be8004e250184003a02da38000c06bdf0007a0800a8b0152b4804e08015d70067c08064080084123c1488008,
  0x80003b058014806c716c1c0002375df0007208167810016cc823a08003472b1b48802a0800e9502a364800a0807c8100519080121ec00c001432a23c0022080291101b7e08006097b72d00000c80560802ab9076028800a0d734c006c8139fc0030927e1c009604cb30009e08005271f07bc804206ba7000961a8384005487b42c006466b88c000213033000360b8602d0000048004049b6c006e01e4c000340800cf70066a8800e0802e25077464809a189ac8001e033294002a080cc410007f8804e08023f30ecf948018080033b04019480248cba94007a080be21000d708016034d9400260808105006f6880402ae6e800301c3c08003c0800815002220831e4f4ebc001e0fceb803a41b196000660801337002f5c806008034130164cc80fa080238f0169e0803c080015b01a0b880a86aeb88001e08088cf007d1c8020,
  0x8035c300aef08002080069d60c89c801e096576300001080580803b030009c0803e06e15c0030082a45d0000bc804c5fbd64002062b5740012501d28001e080080fcea6ac8108d092d4019c080cb8700045c81a0080e2af00044c81f2032a40006008004ff0bc60080760812e230002dc80600802a9d00165c801a0803e1d0035608042031c7c00b2080010106a278803208032cb00c3ac802e080357b01e2b880b008006652ffa088090226cd8004635d5640060080263b06e064800e0c7cd0008208005cf1369148006080019194548080201b7cc000480cc670003c89f43801000800821035b388278080608501ccb880c61f50a4003405a57c00061936c8001a01fbd400880807fc900a62c8018855474005a080393d001620832608001850b3dbc82dc0c032c003005b2ac000a0800f4d00115880085314580016080474b000ec48048080249b0201248048,
  0xd9710001808006a30d2a20802608002770133dc8016080020b220c088090080e1c100049880c2082c24002a36c85001781692c000500ceea0001c0af3f800ea066fcc01d608000df6c044881fe0801c730063bc823274c8380044080122b08d80080120802d070022c480160408f00092082d139000b8c81180803167001a4c80b408010c90048fc803e3d7a980076023c340048080606b026fac805a0803a87017d18801e080ca250021fc804a0a720e70000088028080011b080049301a359003840da08001e08659c00820800115a556b880bc037c00000417f8380044080024b0266b0800a08db94004a0800d850024888036c3361c002a080065b062228809a075ad400aa080038b07ce8080b2081a25d000edc813408038a70128a480d61925280128080539f02c3f880b80800a3d031ba8843e2f1084003e08029a103c610815a080356500d59c800c216b64002a,
  0x8004a3027c00800808027d10084b080700811d8300039080240cf198020608009850f5d1c851408013572c8794806008000ad0280a48036106608000203ceec000a57b7f0005a0817c6b000c6c800e08000ef0800305046881004e6ec78c0010080871d014e5c80660811489000438803208004190037b4801c1033a401b205b08800660430c4000a08758800566f54640018080061700ccf4801c5b93ec000808001eb019a1480b80800b65013a94804a081da5f00013080160237e4001465a87400ca01f908017008030cb0004888514a8de000002110bcc000c5a8fcc000a080001f080051512e9d1001e5370e4002477d7ec001e080015b080038f02085100200800c5b004e1080ee08012413413f482a20800dc9006fd0804e080645d00066480ba0c6620001808046a9000f10800c0802dd3005a688012080089f00b494800c080641500ab4c802208126ef0014e8807e080a67300a8248006,
  0x3499b001200c9b10001408085d30007d8802a0802b4b00a6e4801808152650002a48034084a09900030c804a08ab48001c0801d41000b10808a08000c799c1a4800e0800ddb007900800648ea2c00720800fd90f8f30804c08000b305c41880860a7b2400102bd0f4002a080013704a868801e084296100018c8020080990d00018480220820741000b58801a02713400220800989003cc08036080011508001cd0d239d00060800b513155e8802a0f99fc00080803daf05cbe4816808008c33f2ccc8064083dce700051c8104103acc022208000e30800595014801024a743e5c02480802f090012ec80100fb07c000c080a2a90082ec80b6748fe80018c8abc8006a080c7bb0015b480440801ca503f79c80c4080358f048d5c8020080b4c7007e2c8022080035f00ebe0802c89c548015006be280004080004903eca080ae036d2c0002032cc000280800b2d0053d08038080275301018080160803277061ca4802a,
  0x4a48bc0012b66c90005a080016104f2c48006080158f00c110801813048000703da8200062080026b2746f4803c0531bc00420813621003fe0808e1ed32c008a08004cd01a7f0802a0b17ec001402984c005e080c1190003d8802c0800f070168e080640a0188006004e49800060fe0c400fe080085108d7f0815408085ff012828815808017e100a7388262170d0c023c0803029001d9c80f0080021d0097cc8052080206501249880209e139800220804c5700762c801e080010f080016f09c259002a08001af07a88c804a0801085005990801c080166f023748806c08001f305d840808c01d0d8001e8d16ac007001a94c0044081267f00143c801c0800095080022d0b0c1d001a08134d700095880e20803e0f04499480620c5e300064080c07f0051d8807408008db0ad9e0806c78e5a80060cf5d98003408006b90088e0802a080064900c8ac872206c50800f01cf328004c,
  0x80940100469c80c4030b1c001a0350c00012080089f01618c808408033250013c4828e01c2080094484b90001ac6f2fc007c47ed0400f22195c000820802027001e0c829011de7400e425b0dc00160309a8005a08001bb00e1b4808c080271701cb74802808001df080026b01836d004e5c361000140501080040081dfc30003188024080164f02880080182a36f0002608000df31b3ac802a06e53001a208034e100102c811a2c2ae8016e10959c00e60808231000df080540806f110066688012080103d00feec801208005ab011fe0807c179298002437e5a0052208017e902a5c4805c0262240006092888003608009fd0d8544802405646400045a327c00500800c2f006afc801008060d9009c548032081023b000b18805e096dbc004e080011902a5a0807e1421640042080016f0800577010b6100240800cb3095e9880840860b0b000030821e,
  0x2058cc0008080019108001eb08e5bd00220808d9b009438804e0801ab9000984800208051070008788036056cbc003c278ee40070080227f02619c815e08000d309a6788018100014b01e728803a0800607017a6c804e8383f800c8080021d0a1ab8822608000e9115f448048095368b000024848e08062ff00349080640806c7d000fa880362e73c4005c2477e400060bf2e8001c080003d08000670e1541005a1d718c005608de2000307f3900001c0800ce500d63880500800f29025738801c08046cf000c9080500828f030000b080100219f0000608000f15603c48020080800f008b3c8006080545f016708802a04b424002808364e500012c826408000470ebdc4826a0811b550047b8801e5380a4008c080005303c2e4800c60bcd4001e08006b90aaf9080425a191c0082080018d5c31d880cc080413300a290807e08016cf00161480febbf6a8005805746800983c9ce8002e0801dd704215c8050,
  0x404e0400dc08027a700207c800608096d10052e0805412b3b8013808014990075a887140800427005b2080260801d21137a7c8040858fe4002408004078189f4803e0800e9b0105b08024257248000ca99610005a8c8d2c00ca082090b0000d8802408145c7000120801a080aa8d0004fc800a08029e3013638801a9f4e44003c08000ad08000fb01bdb5005e2c0c70003008059750085b0801a07d80400960cea1000240803121000608802202a81c00242e0adc00380efe3400940b1624001a0804a89000e30806c080056506890880a0055968005a08037f3003c9c80b00800cf1002fec80a004d7cc07d4840e1c002008072170082f48004025b6c00020306b0004007ddf0002c0a1f3e30000088040433b48002a080105136795c8006080006706cc78800e247c0c006a08008ef00610880866b3bb40042081e5b30001b8808408060bb0008f08082,
  0x801aa7012f908080042430001e080015130213480063e8b58001602745c000c08001672cfd3c82462edaa800c8080009708002690266a900100802f7d000ac880c602e68c000c0806a0700452480200c6c04001654bdd8005608799a90000dc8036080bed9002020801008005cb0756c0815808004eb6be010804c08010a30026e8803c080035502940080200802fed0009408060086071300010082e008000ef12834080e40920f5b000018806008003370089288084146c7000500803feb030110801e0802b31000e9c801e080042700cf08803c3e7a60006605876c000c22eb140024080041b01f66c8040080c92f00246c801a11fe4002521542c400c613387000ac08008ad1dce98802ca00ee0004cdb6978000805d5380024682c10000a0f432c005645fc70004c10ed980012cb2e0c004a08016a920ba60802a080062b0800647003c05000a0802fcf04b048804a,
  0x8001cd08002dd0103990024c32af0008407d8980020080050b05cbb8804e080690b00085c801e584d5002201e513000060800a8b1138d4806608173e300130881983b3e68004a0f40fc00fa01c44001020800d2d01425c8020a7f25400101a007c003208001a317d388802a0800b650faf3480120802ba30bc2008018085bb970000d08006080eadf0021ac80ea02e1f000589998400038a96430016007edb000de07e204006608079d90002288044082174500010080a20887a8d00005c801e211280007e12cadc00eea2469800d4080468b000500804e060f34000a091e721000030814008118e5000290808e08026c902b0d4800e0387b80058080023b02fc28807402450002bc2af0d8009203763c0046080018501a4d8803c0813363003f60808c0826d11000e18800642197c020a08010af030d58801c10eff0008c7177580004,
  0x8008c30afff88050030d88011e0802a8300a14c80900881301000024804408003b9070ef480cc08045e302318c825227a9d8001608133d90003fc802c08005170139cc8004080143b046c2c80720880893000108802006b90800c401e96000c808065e301879083d81209e00010083a8530003c080267568bc014e11b4b800500802033000a58801601e81c001a085b37f0002088052080051500381c8012080566b0002d0800e0f63f40006638eb8005408017951186c080b80804e9500105080ba208c8c00241ec77400860564e8007c080110b148830812602d53401dc0804fcf007b4c800c0a346c00280810dff00030c823c025564006a0837d7d00004880a408001df354470826a23d8cc00b4081cba7000604801e085ffe7000028800c0802e93046700800c081952b0025b8806ab35ca40018247e8400ba07adf000506b56700036573eb40076,
  0xa5c6c00fe03c6a00406088bfc005482cbb401dc32e47400ae08015f73200f88016080076d09072c80020199b8000c0a42cfb00001080120c5c26300000482e2068c18000c080759d005b30801608001df15ff84802c08074a7000664803c08038e30006c48004080007103ebbc801208082df0002588030c040f80002081e4750001f480402ee9cc00364004b80054088fb0003e350294000408957402220800137080031301f4b904e80803d1b000488808e088f49d0000e4803898c29400040be1ac006c5cda14003e1c6af0001e0800b930a71c48006238ec80108027ba8001e08035bf0075c48006398f3000489851c0012c0800595098fa88058d58c58000c1339e0000eb28b0c00102bc35c00783314f400e405b7c4000c08199af000e4c81b60816cc10000d880500800f6b0230f880a008001a5017a788018,
  0x8029f306d164800e08002b3005f808018092d16f000010800c080871d00818880d209ce45d00001480ca080002508000e5374d01032a03d56c006c39669c04a65f97b8004608039ef04fc2c800e0800e3500266080640800d698326988056d348ac00343ee13400120800017169c2080140876a59000028801845f5780024080015b1a3ec080180808a79002050801202cdf4002e219e1000065c8f5c003608660a9000198803208011ab0086fc801e59db18002a08bac1300008c80725eb1c000a608004cd113514808c0806c7700c10c836401ef24018c080170f002e8c813e198d800048019cb0003c080122935bf08806e0802bfd03d97c809a24b898005a080a90700243c801408068ed006df4803608005cbaa6aa08030725240005e02b92c00aa08007ed002510809c0802eeb011a08804608040df00dd04800808020a100628c80ba4db7a8006435d660001a0800d0302dab48028,
  0xd86cc00061594b00008080011b00df4080820ae92401fa08006532c7b688006080254f0088cc801e110a800018091d6fd00001080880f5dc0000c081fda50013f88008038e780034080016721f4b080140428c80034043f20002ccf44f8000c08008834107d0802a08058150021f4802808526db0000fc804408007c901192c801c01c9a4002a0816d77000528803008045530005888038119a9801180804a4101618884701746980396070b4400460801feb0fe760800237d50c001e08004250051e0809408006d9003e28805a0810f5b001974801808004cf4dbdc48044067264000c413be4001e0522f8003a0a38cc00300803ca700042c8074126d4c00400800a576bc964802a0243d8005a03285c001e1718580008080019132dd78802a08022b705c8b4801608111730007388006c359ac000c0801a2f002364807808003cb03d4dc803c,
  0x13bd2c00080800a5700215c802a0800d69007d20801c082fd9d0009d8804408018550098e080b8027210000c96acc8001e08003f1080052700bab5000e4870c0004c0801d99001a58802608035bd004ebc80240800fd9364c04802e273a9801dc080094901928083ca0812d190003fc8018020424001208037f702c9b8802a762144000e0680a8000a0319bc0048080305b004614805008014bd025fe4806608003f100c298801208003d701f48c805e0800ddb0c0c48804e63837c0096041bb00032080dbc700016c80580d398c018e0244c000100801b411c1ca0801a0800e2100cf94802208007c90eff28809e23a914002e080be15000b70802a0801c5500102c80020804e2b02cbe8805a525a04001e60fad80052c42fe4000e0806a2b01ad08804208000ad08000e91044ad004608008dd0c9d6881260800a9f60ed2485ea08594650000b880600846445000038800a0802c9f00852c807e08e0c80096,
  0x8009ad0349f0804c094668001e08003739cb43c8074ae362c001eaf2388000a09537c0078080146f138b7c804e086db1f000198806e0800f070015ac80c0083de4300005c8058081e1c02bed3b4b000320c71cf7000004801e043130001808a66d9000020806a080013901848c805a100003d070ba880a8047f58018e081097f0001cc80cc6c49e40328,
]

theorem S0 : RSFrame.seg 52065038000000 52065038997452 0x410400000110500114041154101051454411455411554104451441111455050455555414515545515454514550450515455554555545555450551551554551455155551555555551455555555455555515555555555455515551551555555511554554455555554555555555515555555515555554555551455555555555451555555555550555455555555551555515555555155455555455455555550555515545555555555555555555551555555555555555555555555555555555555455515555555555455555555555555555555555555555555555555555555555555551555555554554555555555555555555555555555515555555555555555555555555555155551555555555555555555555555555555555555555555555555555555555555554555555555451555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065037991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065038000000 52065039000000 52065038997452 0x410400000110500114041154101051454411455411554104451441111455050455555414515545515454514550450515455554555545555450551551554551455155551555555551455555555455555515555555555455515551551555555511554554455555554555555555515555555515555554555551455555555555451555555555550555455555555551555515555555155455555455455555550555515545555555555555555555551555555555555555555555555555555555555455515555555555455555555555555555555555555555555555555555555555555551555555554554555555555555555555555555555515555555555555555555555555555155551555555555555555555555555555555555555555555555555555555555555554555555555451555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065038 * 1000000 ≤ n → n < 52065039 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065038000000 52065037991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065038 <= b) (hhi : b < 52065039) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065038 52065039 RSData.cov b hb hlo hhi
