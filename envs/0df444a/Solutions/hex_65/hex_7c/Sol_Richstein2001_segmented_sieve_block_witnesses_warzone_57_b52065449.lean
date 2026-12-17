-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065449
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:09:57.992534+00:00
-- url     : https://prove2.me/submissions/603fee78-bcb6-4a65-977a-60fee3652ab4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065449. Every even n in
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
  0x8002a1186084801e71bc50000208b5439000094804e0800971008650804808001016c33a0806a08008054fe0fc801809d21cf00000c80620800c95003bf8802a084d5eb000034804c1412ac000c080033b076e84808405262c000e08008cb00ab70809ac84dd4001a1d1c2800c40800283017a0081280252100054080551b0044f886ca024e040030080f2db00012c80842244b4000807754c003c080042d0085fc8022080065500ef4080120800f4359ea1c801e32e4a000440801c990016a88066121afc002809631b900000c80020802485005d6880c687be94003a080017f087ca8805008017330014c880660801c1300088c803a084695500007880182fd7c8005401c08000020800175125494801e080166f0067c08030261160002243cb54004880174400143cb85400120803e570310c08028a2c6900066c3876c002c2e1444003c081141f000e0c962e,
  0x56dd68003e4a62cc001c0801499217a348002080074516d090800402107800200800065080017506123900360800d032297e4806a08090c500bec8802a0800065080010703722501681000017080008340f3ed04b00800acf0064a4842e080010703b488803a3780fc003e080259d000a88800608020e70d20d4800c0800c5b00e59c801609f61800020c341a7000004802e080253d0048a8800808298cd000d28802e08305810000548006022a10006204c20400182aec44001003a34400060801709000ab080064214f400207acec4000c1aef9400b40b9f8401360307f8000e07e1ac003404608c00b434f1ac002ca8ea64007e081e24100011886f6080201b01d804807008026cb0dad0c805085609400d80e232400c008017a5000aac800a07b618004e080009d019104800c08002f901e9cc80480800611003c9c8024080079f0049d4801e0800e2f0385e0800c1b7f98001e,
  0x8026ad05cda8802c0809c2f00053080ba08001b114c71c801008d8b11000084801808002e7080032b00b37d403c0802ec3000da4802411b86c001e2f787001320acb8401fe0800f670429f0839808000e9071c00802218d854004e080038f015d208030026ac0006608036070087cc801208001fd02e59080360801d710dc2fc8006080007f0b95c8803e080044f101ac4805a059788001c5743b00032080b8c1002fe48016701e20002408000c5029a48806019c72800b05aa1180030080040f024418801e01a1c400460801e1300a8f0805a088b4150000e48056080125f000df0804e080011901888c80ee080028d00c8288062506b540144082c82500005c865202d9d8002a0800f0700a0d4800208ee1000460803b7b014cf48038088edc00120800185035530807c03826800a804ada800800800d810023d880880802159001218805608007ed00652c800a0802cdb000618803e0bf774000a,
  0x46dd6000c80801e7100e81080280804db1024e4080241df02800320b9067300000480f608f54d900002880160817e2500009c80242fd54c000cae30e4003608005db8ee990802ccf270800640d55d0003c080064729458880180527b8002026fe48010c08001af080032b0328b1001a02789c00240809de70032ec804e0800b931cbc8880a2038d0400b41cf54c00c408288850000b4812e2c5b38000a43a7e4007e09b0f5f0000188048080021d00b9288080824db8000408001610329408080132f40010e0d323403ac07f92c0072092fc25000018801a0801ac901ccb480ea04a36000dc04f6f800300cb8380038db50180130080470f014088800203d3e4000a28fb60007402cc68008a744b74018089224c000c3c070c00540800fb5004ef48018a5ba5c003a0800007080091d23e381001808024bb0069308054,
  0x101e20001408005b30259788018021ba8002e08195d1001434801817e68c000e0800191018aa0801c08094670009d88014081449d0002808028074a90007209535a500000c800608007eb8db94080f220ff9c00120805029026ae88030021f3800541a8d90002a517ec4004e07b4c0011e08028bd003b1c801e604ea80002282a9400c00801ce103db3480d80802d4300142c82440801c4f000c8482400587ac0338080f70900050c800a12a578007408006d90039a080040803d730011b88002086c60d000064800c0801b7f04dc5c80120800a93007af8803408001eb044fd0803008005ad065e50800808001990268008004080059500622880620802b99002bfc800c08955401f60800043080006d0bac910026020dbc00d2039f40008408000ef02b628823822b678001214319c006208012c10121a0807c01d958001e0800989012edc807a028f5801c804e9080184,
  0x80468d00189080802f837001d408cb6a7000088808e080010d0a3674803c0807bf1006fcc805402c6ac007409b6b4d000014803036172400cc0d685c00a608021d70011a08006095ebc006c1b97a4003208000e5080050b025809001e0800655a25dbc801c080022d3d9c44802a08003cb0800581006ed101740800e750073f8826c7d8c10000a8273ac0018080928d000774801a527c3800422f6584001c08038b7000f6c8386080092f0cffd081d8080045d044220801a08002bd03e21c802a2cd058002808006c52767088048ba8bf8000245e92c00125d689000dc0820dd10015d8805001afd8002408018d71e1d908022176c94008a0801c2b198a9880780bf838002c0339d0001214ae0c004c1b8544010a0388000046080026900fbc4870e08011151180c8806c0800557015d80803c74659800cc08615a700003080080800823aa2760801869ca900028,
  0x80612d023c40801e08006c502b26c803c071e8c0008080008908008210279d5005e09abc0006c0900e13000018801208002a5005b2c80cc08054df00050481be08003550800371004b51004637dbec00a401c5dc006a2ae928004a081e1bb0016f4800a172c2000080808c39000cb0809602e46c00420804e53001ba08040030ba0003c0dc3f8005c255130037008e573f000030803808002ab108560802a08005e7010b04801608251e70001208050218980006c146588007e08033c105bd2c8016080a70f000780800808010691b3250801e1efd4c0048416554001c123c6c01c408017b3019514819e089bde50000388010039af80008856a68003408260cb0000f0803008002e70800599005f7100fc080074b003d68800c0833f5b0001208032080102b168dc480160801feb005f108036b367b40020030c6400ee0819fb10001f880c8080e90b0007e881600802e790019c880c808005650059d8819c,
  0x89dcc30000cc8038080002f211054800602e978007c080007108000973ad34101d608008f5010e7485f852b65400e408005990fff3c80020802f8100dfa88006b7121c0052080cc430018d880900800a930d0578804a0801ddb011d04804871fdf40054081fd270000bc802e0724200008244d30000a0800f7f0064d4806008006f71429448026032810000608039cd005c84802a08133f7000190803c4fe098002a080469d0068548006080075503a3488028080044970f458800e034934003c0f04b4004608018c1004bd880d808006170068b883200800aa900722882ac054a4000ac0827d9700049880420800c255a80ac801404f45c0004649cec0008080007108002ab028b8d000a05a6f0003e082082100028c82c48bddf40102080e5a5001388800c08005d5004750801008011f5012ab0801e0d079400246c8b2c000e08001bb047d70801615165c00080806f790020ec8034080033500d0d48066,
  0x802d9d00533480445a57740034080930b00495c803008003550047948024097fe9d00002480301000035ab0bdc80120880b370000f0803c0aa3e8001408040eb0007d08016028cd4003c06404400480826f8f0002dc802602699000a0080887b00c750801408019ab171fb8801625cecc00140530b400042ffcac00540800dc749fc5c8012080004fdbd0808002080378d00757c802e08be549000060801e08013070013bc80e66b826800228fd174004e1083a800de082b9b10000e480260ca3f005620807a5701469481e20edaa80030b85f6800480877375000028804608103e50005dc80080800cfb74a6dc800625e190001c08873530000d8802a080047f02757c80543c534c00b608588f5000190800a080089f00af8c800208002a1080041b00aa99000a050a540006876d98001e080902500a86c800e08000a708000ef0300a1010e4f7e54002e08096c1000f18801408678530000408046,
  0x857a570000b481760801c330d7cc880d60800e87104d24801e02fdc0000e0800f4700245c809c16138c00960800dc702944080180802b3f01d7b0801e1ebd34000c08009c701c96480280b68ec00560800e3500e9c0801e0803161027c04805241b620001e02b35c00560800a130da4688040297bb801f48594f000ee0aca9400ae3043f8007408041f90162108210080629b0013f0818a985944015208075eb00764880580eadc8003e48dfb4009a20ba280008064a6800600814e7b0000b880642827e000b002ac40000a081aa4d00042c808008003d70885c4802e1be9d0000c2ba4a8000e5918bc0370080021d0800223019ee50062037808004c08001a301f3e0804804bff0003c02686800c8080ed6b001b5883540800265022ee0801c08002416ac368801408015b51d204080343f5dd8004203f3b4007e09a94350000188006,
  0xb8230100000481320803925001b7081360804c61001ee4801e08001eb013ba88014080d0cd006080800a087c7ab00002480020800e5d00b3d8801c0800a856b3790802c0b8c4800062f35e401c608099910017408006084049b0002648020084c5b500008c802a08000434282a0801c080024b2aece8806c08001a500ec70802a69936c001403064c008e080ef1b00028880b01000053036c2880160427d40008472e34002a107408002a6c77cc01f02027640180080382100ca5c820a45ef40002408024190f6888814c0800fe900e4a080120808159009a4c801e7014800030d3f0a0003404030800122abe5c000608009a9019db880081d114800c00800313004a98800608cf5090000148004080997d006d2c81dc3d78f400cabeb7f8002003609800180800da3018668806608002813a60248040080c97d0019ec800e08003051be5c080060a5a040042080062fa12390838e,
  0x800281018680802898703000c602c04c001e0800bc30fb47880120511d400060ac6f800543b2290001e09e081500000c802454be8c00300804043003b1c8044160ae40106023ec8008c08002b3080086900740100c6083652300008c80d6027738006c0da1f001400844dcb00025082040801bf7000bd881360803a03000bac800e0804643001fa0802e081dda7000114800c1caa84002c085c9e90001948004858abc00a20805455002aa880140800a810096a0808408052e50177688030080085f0ad40881bc0803c0d0047c0801e080013908001e701a3a501500803109006a7c802a080d2f1000d10800a025014002a05d5b800ba084759100003c800ccb09f4001ecd8360017a47a84c00d2864b88041494362000800507e0003a08001b708002090111fd001409202c000c08072670015ec805a208ec8006a080080f001e24801a2b763000b408005e7b16b48808a,
  0x198fcc004408193a500017c80460d9b48002a082234f00009c801a080047f004370802a0800d69017ffc80227b2a1800969787bc008004528c02fa08000e5080025f021239002808bb1800ce080064d0041148172080e125000168808c0800d01004510800c08012b9000ec88034038af00006080011900cabc803c029b44000203dd78001e08dbc8900001c802e02b1d000b00800a7b0768708028085154b00006082521bfc0c00021def4800280acc38005c080045d01e830800a080563900032480de5f72a0002609c44b500001c8082080033b1667d0808c0abad4d00000880ee08472a300021c8062080050302aa1880b40800511004610838a080175d01bb44800677191000c6724594002408013930064f4801c1f0e24003c08007ed00768c802a080115901ae3880b40212100060080a175000690805a080094d618c6c806e0818e1d001cc08210080028307ba60802a51d2f40066,
  0x1e9bc004803692c0006052c6000540800e9b2167e8801cb24f4000800812d61003340804e7cd35401005bc35c0014027af4004e2e0f6000a22424a40004080010708005f3027595000e0804d0f009ab88028d31838007a87421c007249a87000240a4a3c3000008801208020c30009dc802e080079f03d3c8800c293970002a33ea84001408436010001c4826a0807fc30060e081025d15d40004080101f001044808c0286b400be0801f0f00090082360806845000574826809db32700000c814008014cb028f0c805e0803e1d0047e880684214a800340801115382ad08036086874002a07afd0001402b138000a0801a691c03a480325af550001608000a7025824802acc1bf0000658efe400860fb9a8001211c6e400ee0800b2d011f588260080195b000c2880100801d350484088024722c7000260806fb500e954807c,
  0x6b9cc000a0800bdd00dc50805019a6900084aafc48004202a5240022086d1bd000060801a0cb2f1b0000048006080da9f006560804c087ed6100007880901e469800183b59680036080080f776db4802608006479cab80802a08030cb02df34803008000c701b6d480ac080061f010ecc809e0867cf70000c88138080028700fd88801008005e70089b8801a08002bd1d276c80120a2ef003963238cc021c1e7f94002806624c000e01d780006a082a155000bf4800c3acdf4003e081dda1001168801e08004cf022dcc800a3f241800901824d80072701fc400120531600012684e7c011a086622d000078800e08003b339602c80be0800805124dd080182eea80004a0a69fc00062e2b2000f6083aa170000d4801008008151b579c803e0883ee50000e8800a0862ec0168085dc430001d483ae081715f0000a882d60804f750005dc804e1642b0004a,
  0x804273002bb880a8081af5f0002a880a83f51e800040800f4767b81080660802dc5001c8c805a0254d000261741c4003c0f4c3400240807877016474801008007ed0aabbc808601cd0800220806b890003b480242f937c0066028320000208546250000a4804e0800161188800800a08000d3064f8c80140decc40058251e1401c80801979023cac81aa0800e4b0e6af084be08140d10037c4805808001fd01440c8032262ae00010080033d012780808619e83c004e0801511009c688030080f88d000148800c080089b03cbe0801c080018507d7d8807e03606c000608026d50014a08032020cec00760800bfb06d530804808161450012c0804408293ef000aa880780806265008f08800c01adb000783e0440012a080a10b00207c801e0839cc100045080ba080103d18c1d481220802abb012698807c08119e7001f808600277980005408000f1079cc880388f8258000408009a901eae0803e,
  0x2036dc001a08378cb000040801008004633a6920805008002a1599c00800c07cdd8001c8edcd0006801c360003c6fa208002e133ecc00200959cc00643296f4006e08ed98004665019c004e0802a8300c300803608002d700903c806c04fa94004e08000e508005270389a100540801b55001308803008004c71582c88060080148d000d68838a08001b705241c80f00819787000abc83e60811d8300030880460801c450013a480120829aad0000788008087c2170000f88060080017f4facc8801806e9c80016085f21f0000b480301e66b4004808016930b77148018247914001808001b1080038b0092c5001a0f9b18007e55119400360688f000540225c800a268fbb400900800d4f4b1654824ca5b95c0046163da00030080881f007440805a0801a2102ae04800202a65800520860593000084800608295d3000d98824e025684030a10b0d80068,
  0x8191ad0019a8800a081473d00033c819a08002d708ae20800602984c003c4480cc001e080275f04c5e080640806c83001e7880303459a8003e973fc4001e08021af056cc0801869dc3000640803bd100556880060800fd10abb948030727d640048080018502b9bc80d49d776404720800df30e7cc080140fcf5800b4055ff0000c0c22280024081fe850000b0801808ec42900002080340801c2d000df8804e0800a2100351c80260c76f000fa147d1401e80fd9ac007c083e45f00009c8056034b0800165effec000813a2fc005437dd8c00100894d9300011480420415e0001a081090d0008fc803491de5c004208024b5063cc08072080e189000324807860f4ec008002006c001e32b810014a0801c090011bc849e080061f0094a0813e13c50400b4023e4c003408034f1000d44801a0800a39006460804644976c00f0,
  0x892aaf00003c80125dce70001808007371d0d60807e0802f27008c34800e14fd58001c060450004e355d1c020a0801a05024ae0806c16db380032346e2c038e44a708004a080f58d00011c80424f1b70005a75cbcc004c5927dc011c08002ab0192a480460800647b756a08032080098f031d84802402a17c0132084726f000050807001be7000660a4214000658630800200f01a8003c6423200028ad26b0003e0813ae300012480ae069da800dc1d850000b007d62001086dcf30007044d9f001762cd0ac02ec023ed4000808230d50002bc80d607cad00018080028100fc0080425bfefc003008205750000cc801a071df8001e02cfa4024008032f900877c8006080010d68f920801c08008e1911e68803c8600d000d80fa440000e5cd5a4002e1059d80050,
  0x803d7b001188802a0802443018e34805a484ef0002a56b8e40042d8caf8002c278ae000704782c00134025bf8011a9c75dc0088080ac57002bd4801408001bb080032904dddd000a080014b0f29b8800c08003d70273c0803208048130062a4802e0800283541680805c03a228001c119b50005c080763300098880ac09f18002a09462c00056d7b1e4007008002a10064d4801a080f2db000980800a4d631c005408006df013d7c8044080ca9300330480540800de700232c805e08010692b51c8821208f282700002c83a60266e8009208005a700d7e480060802b33002df88040033d98002a0360240012080002508694080020809e5f00035c802a0804639002fc8801c0800ce54ae4d0806229837c00b8080095905b71c8002080068303fec88054082dc790000b08004080040f0800527008e39003c0dd19000080800047080017b2e2ac1035208005db061ecc803e020420004e08004b10030ac8028,
  0x8335ab0007e480d008020ef0007d481d00800607005cb4813e08092f3000cf880de0dc3f4004c0a803c0084101bd4000c0803e29001524803e0802e7902bf58803a1f931401283b3dac03f608050ef00380880d80800d2b4fd948800a080263b00231c80021dabf0002808004091ffe00805a080011bc57e3480660ded800048080f7f10005d08006042aa40014080269b0017d480943173ac0002540d30002869384000300800dd5001b60803e08003730062d4814207d9a0005c0801e2f0021c880b20b77ec0006080008b08004a30273790014080f7a50033d08016080183b0022ec8084080173301488c8182082b7b700033881ce02da3c000408003294ea25480080e276c004c080599f010cec800c08003f12e4a3c808a9058e003da0e4a4c018045ce9c002e08012bf137f70800e0800aa91295ec80e25f49f0006e0fa5a4000451738c0018080076106ddc48042,
  0x2c5f3800da080a17d00cf8c809084224c000a3c90f002100cbf70001208008a5008094801e0b3c7000320716e400540820635000c74804c06e394016a02cc1800767fc98c003611f4600006080025f0800301036f550006094966300001880e6bb45fc000a042e58015c062c100066094a55300000c805090af0400cc25aa740024080b6ef0029e4809608226b10000f8804001ffc8015e0854b9900002c82aa080005308002b3092a19006e08027730010548082029ec800025c3e6c001e865298001208056ff000bcc803a082cec30001b08078046b00003666e934002a0800029066840801e4fe54c0068085196d000094803608005ad4090a88096080045527d52c81c8a13ee401f0096d74000e094c9c3000010800c0800943005258802208003c7004ee4810e50149800680800449004bf880040423c0000608027c5000a748020,
  0x8092570056cc800a08114d3004470806808010e70025c0801008001370113a0804818a230000c08402550000a8807208b554000202ac10001802362000600801edd000aa0803008008e90496c0806008009eb5c888081dec8604c02e2a05f00001408001a305093880280b0478000e08011f500214c80060a69a0002a020a64006a08029d5040cf8804205b86c003051ca2c00920806db10083f0800c201cc800160ca07400260f5d200070080003b05e2c080d44788b800240800e0901b67083cccdfd3800527cd1cc001808188ef0003248042044fa000860801da7001394800c97398400cc080017b08001c901dc45036008300df0000ac80ac0800b298ff7b48008056d64000a08018c7000e588018414978001229bb8400720800a9f00549080545083c80036080118100123c803e0801381020d2080b8080048101533080060ef3340006,
  0x82dc0000ea7b5a1c02b6019ec0010a05fe3400120804e85002e48802808075a1000b588050080d3fd000178801e080035911974c80e418c3c4039c08033f103a18c802405db9c003a04b4e0007e083d2fb0000fc8006669798005c089360000a0800e8733a49480420801d710bbb18803c08035c3000630808c5402f8000a01e6e4002a0d24b0005c0496e80046033f2400060802173042600801808005f3122d30800832f140000a6623940078080042d9fa254819808343a90007ec80d2080183500aae880180a252800020806781001bac802808005c90ddeec8062080015100a9a080827187c400320a3a18005840c42800ea0304a4000802ba8c046020ea1c004208099af0002a080500813e8f0002c080060801945001d2c80360837d950002d8804892f248001e0a1307900001480187145d4006c080017500acdc80a8,
  0x19868000669253c001805c534001608465f10000908068080045d00b500802e080cb09001b9c801a1e4d30001c0801475001a58800e081e8b30003bc801601c53000ae3a4afc00185c591400ba08011e7013e9080060806ceb005904804a03a4500048b278c00090081e04d000d6080e4080d945001af8804e08001150f5294814a01efc8001201eed4004608070ff0004088036080c51b00135c802008002c500845c8010080006d117b64804e0800067080008903a7d1001e08007c3018b94801808017950016d482f60800959023c0881ec021e6002e055cf2000481fe8700032080a3490001cc801c0800c2f0125c4801808021fb001314805c06bf0c001c080019955a4b480204f10d400180c2b9400ac0803e87000b7c8072080534b000318807e08005772450048018af6e84008a20b2d800140817acd0023c0802a0b588c00e208008a541872880020b6da40012,
  0x800e7d0a49ac81e00800047080011b7b5dcd00083ce69c0024887dc4001e0800185080058101aeb900d024d0f800320b2f04008a08000c508000d31759d100160834c37000084804808001a500c87c80560832bcd000398803c075df0009608007570466f4801628b3a800240800a7b0b1e1080d40800b5700bb5880a20801fd304e4ac810e30443801c008017c9004d58814c783fd003fc06cf0800a69743f400560808f7100772080100800061b52fc0801808023e30e073080300800101010230801e03fcfc000c05b1f400780878bff0001448014d49b340042740540011a080279507d8048006080009713a180807c08147dd0019f88008080089f77d9b880e40a9a30001008007ed01fa708024080067f0038b8804a080202d0015bc80a60800c0b32a438802a0800ae5039da4801e080d12d001908804870da48020c1c6fd0047808003d12921408024080299b0752e8806004fff8004e08028d90156848032,
  0x80005903bde4800208001c90d17e8801e3a9e44006638dbc001bc08013430726f8815a023694003c08007e10b0de4807409ef0c00a208cdf9f00007080280800649011160827c0373c800560840b1f0002cc801c5b0c1400060805f630010088066086db4900003c8044080041b004f8480e20c2d6002580800f25003090800e01a87c000c080074b0a936c8012080553d000598807e08041330028f4805ea3f920001a0bab8c0006080094972fe20809672cdc4001c09c9b0b00000c80560801d6304a2108042080073730e1ac8058080019905c58c807203aab80120080d6c70018d882dc08000110ea4808048080cfcd001290801208025bd00219c802408030e50008dc801a08018fd006fb0801e08060bb0208f48012080028d00673080d8080067f004f40809008028750023e0819610b9b4003e08007450858b880400807c3700670880505516680030081cfe50004b8806c08003fb011620803c080f17b0008488226,
  0x81baaf0005d08024093a6800080a596d3000008801208001df17a91c800c080a0990084ac8012080090700d6d8809408006c5042930802c0800f4d006fc8800a18ee140062134020005e0a1814001408034af002cd480cc038d5c007c1bf8f400021ad7a800b43f1400000608581750001cc80342154b4003ea6d110007c36e508008608018430009a481020918a6300002880700801b37010908817008000c52d53988142080073701b36c80f208032990081e0806404411800441302d001200800c610075d0803a080025f00a1c4806e01e200004c036dc800e0080082931d8b8807014200802308a0a48000c0803bd10020b080582efc20007a08089c3002e3c80160800a614dcb8080180ecc10002a08001a302a0e4802a0800a31ac60c88014080601100248080ca02ed34015808010fd0208ac8220080801d00c23481142fc46c001a0821b750005e0806a,
  0x805b4b000d70801e0b480c000a08014e3003fc080a8065370002ca8f028004c0800cb9001c8080541276c8004408093e500b81081843ec0e8000208164050002bc80ac080082704d7b48026080062b0db920804808003b908b250801e08087dd004e74808e080279d090f7880300e2458025408000c50697908552080083f005a8c804608011fb1aec8080080d9f70000a53400c00360801d87006f308006121af4002c386a7c0028084079300036c803e353e40000a081259f00348c80382e1fe4001603399000500841b9900029080460800ce552611c80e464f17c00840800047080007f0e5a65005a0801ead04abe0800608003c7a432d4800c03eb5c000208000c50153c8801e05b9e4003c132d0c002e08005b3003288800e08bf14f00001c80100c1cd400025287a8001608007bb001fbc806208010a3187a6881c2080038f0090ec83be0803cd10053b882d60adc7c00ae,
  0x802659001794806e2e05a0000a60b844006608002c500b3408036404a6c005a51d7a000200a136000d60800287013b54828e080026900655882a003d158040808001df015ee8800c1e10b0000e06e434000c066e2c00120802209000bc8807c035d600008097bd00030318610003608001073720ec800a66339000140814ddd0000b8807012ecb80008081ec7f0002c88060084edbb0003c8804c08024dd032d00802c080059f00969880060b752400180802f4b00dc2480180512bc0088081410d0038dc800209af88002808003b900430880cc043140000808015b521d990802808001cd145860801a0807f430001fc80f6394240048c080046900936881920aa1a400400508a400620800a67012740802e98d15c00d2080092500ad40803e7bb81c0004080003d08002510ea30d00248246dc000c080ca75000354800c08012df0ac344801a,
  0x35428004202df1c0004210dd4004405a71c000a0866a0002a7758fc001a080332b000ae88126080efb3001544835275eef801d61d7a1c02e23b0d08005a1b1da40046a6df88004a08167630001b4804c030ffc005a0228a80026080076d59317480040837cbb00048c801e814788006208020e300448480be08004bd00f618800c080074f5369d080480800a3d09186080fe08136490003bc8010140de4000e46533800340801087201840802c196ee8006a080159b02aa44810441bd24014409e89c028010134c0128080011b08004cf0107fd006403663c003608005c90bfe8080360800b931770cc80aaa6b340017407f6e801020b5834002201dfd00002080090700eb048004d551fc001a080030500bf3080123542fc000a085755f0000a880a8080064d00241880180cc978000e2204140040,
  0x1a85d801ac0803a2b005860820a0802fed0009c480fa0804eb5013c6880de080008b029334800208024f7003568803c080708d01e1608030509840007805d19000f608024b501f1fc8004085f9c300006c8060080be150012e4800c27f894002c08005279cff1481c2080eae500041881aa9f5ccc003091273400044d67e400260800e7d0120208028837b10001e0ee3a40012b900d0003c080016f08004a90131e90050999d48006a58f4dc016e082c9630001688224521aa0033a08070f90057fc804e0964500008082b67b000140802a080007108000b350e66d002a083d82b000218804620496c0074081ad430001f4801c37d51401ec0800ae70d4364800201beb0008a02f65c005a0f7508003408001f300d9e08074505a08001e19eb9c00161725f0005462d9a8003846c8280018080017b00fb98804208033c1000e74805808133bd0003248086,
  0x2d8b00064080001f080011b083b3900300c26580042080874001a1ce5b0005e02361c00840879c5d00003c801e08030d7003750805a0251ac000e080074f00ca60816809b530008208048ef0324b4805003b714007e514c300022024d2c002408004a9227f04800c0851e5900011480800802a9d00076c803612482000229bc394000e0801537012b00805808017a50d269080442f2958007c6e8fb001740804f75023328815c4791f000aa3679f40006071cb0002a0804879043abc804e9982a0007c06bce80174083478100030081021b6a74009e08003b901e8c0807c080721900037880140345a0003c3f07a8000609cfa4004e1692800004414af8027c0800a9fa5978080020944d61000014800c1060f4002a0815683001eb0805408117d1003d588024080010702252080280803bb7012b70804e0813dc5000fcc813e,
  0x918f000261acf6c0066080582b000ba88012080413f002e6c80340cc174007808004690162e4806c1ac3c4005008010f102942c803408000e9080018501a6dd002c080089b00889c800c16ec5c001c0206f4003c087d83700006c8018080059300de3c802408000c10800137014fc500206c8eb4027007a5dc003a0802669001dd080080800bdd005320802a0818e870011d4800a0802db3099108804e08037f30013ec8044080d55f0014fc805e080c173006528804e0804a23000924800c09a738f00000c801417a664000a080056500583880060813a690000e4801e0310e000020801aad002f6c805e08034ff0217e08080080008b08001fd02f861003aadbc2c003c080010d0ef844801813242c001e08001010c18a8807208002f5004ddc81a00803f9100c2e480fa16d490011c0801f7b0068788144080022303c9d082440d0f6802120800ed100edf4804e08000e31e76e8806c08001f700ca90802e09857400140802a6500f86c801e,
  0x8007db0026008012080032901ba6c80361444d000240804cf1031ee88028083561100007880aa06674c007c0776f40050566ffc0012081357d000458808e08003df04472480140811e400642b4334000e04106000481ac390007208236c004608003c70052208042080006d080015b0ca83d003e363ca002f816d7f0034e080045507161c81400802ba500739c80520802a73005af080200808963000c108048507a60003008001e709644080160809e8f00aa1c806c080064901ca64804495b0dc00120f94100054180ed8003c09dcc4100001080600862861000110800c08307810006b8800a08060f50016448054076be400080800f4f01a38c8012080fed700048880e808012472e354880bc0802c350013608004250cc8001a0800f17000f14801608b70a1000048804e0808c89000b7c80803879d40052025878032c083f3a70000e0845c0800ffd012538803c0be9d00010,
  0x87f919000038801209ba8d100001480dc08006cd0c4c5c805408c3697000054803608931fd000018800c08000ad0ab900810211825400d40800935001b1c850220a57000060801d87057ce4801455fd8c003408091f3000e4c807808016b5000b7c8014080c7a5001f04806c08028df004d9c801008009fd0164dc8006080240b000d98803c03d86000fe080556f00070c802e0800eed63fc188014d2c9e0001271b6e40036080015b014f908070084d23f0003f08050064130001c13c368007a0b7eb4006c415b8c002a080c18d0001788036125e24003408089d100092480a2031da001680800371019590807e0d0224002c0800d4f001984800c080be93000a9c807208001b73eb00080ac0800fd301cbd880080800115080045d04538900d2080030501b91c800a080431f00f4e0829410c998040a0801f5103f4fc800a14241000260800fa300490c8004053d3c004e0800107039960800c030c180044,
  0x2feb6c0014929d3400160805e31000d6880121b45cc0002080142f008b30806a04a8d4006e0800c0700dd2085e20806a6700a8648024b980ac003a080075500516080720800185080036d01d365000c8dadf4006c04a45400840a55c4004e0801051013a28807a025dfc006a0800233703aa0806e2815cc001c2a459c005408027b901dd24800c0808e7f006da4801812114c00f20806901001978804e02bec4000a08020c5091a588048091578003c21b1000098080024b00bd50801e024bfc0052109fb000920a1a4ab000014801e08017f50016308612080064120879c80c6075160001088fd400054484cc8001208009c7001b6c80fc0802419001bb4808a03b088003e088a5ad00007c806608001a34142608004080e323002718800c2ff580000e0800fef00109c8010080564d000294806e8c502800040a5ae0013e081a0a7000624806e,
  0x5ca9a000b40aadb8074a021a4c000a08000ad12a05080d2054c24005008516e300005c80040819d05001014806e0f08d8000c0805381001130800a08035a10051cc800c080150b0015248050cd980400a8082bd890003d480363a8808004008a5bd700001880060800acf06099c808a08067cd004bd8805a08015f729c844806608003d168f1a880124935b400024b3c400012073d9c0088092424002405952c005408055a9000bc480200e7b6c00660488b0024c080033d16a3c8801c080050917d9c08036080352d000b4c803209a31fd000010806a0b27ac054608016db1da4b0806e09dd740022080420500e19080f8080010105f00080ea081903300011c8036080122b04d8c080282ef6500006080827b00036c80240823f53000dd48014021a84001e0800f6b03dd3880049a32f0006208008bf2abb6c801c08141ad00030c815e04058800fc2d4300003a,
  0x80118100b4cc802c0d87f400100803509000b64800e08634c900024880340800be900b3d0800e0828f4000a080011b0310208006083187f0005ac801213851000320b98c4003a02fd780062084c6ab00004c80b414446c007e08016e502171080883588600030100001d282f0082f401c1b8001e01adcc00540827f11000ef48006b287c80042082204f00012c805c080744100040c801e080357b00095081a20491c4036608147190001e0808c0802e0100953880160801e4f15b3348002024d48003a0ffc0c001a098c90007e0806f0d003efc8024082c61b0000dc80401a7d5c00260800ec336d36080460801e950037d480563c86f8004c13bcf00026080157d001f64801208010c946a960803027820000180802629026b70804609077400147b7fac00480e1164001c080e60900078c80b448c57c0048083adf500059480720817e970000d8808c,
  0x2d37000121782a400160800aab001a40803009eb2000600800241b5fe608030080096b57e1c080f6080c4f7000cb4807a0802a8b058de08064080050900cbe88008080bf4d000298806a08018d91c82f4802c0bd71a7000004800a083bb010001c8807a08042d3001d74801656abe8021807b8f80004415d1000020800b7b01e8bc807c7a42dc0042027c3002f426cf2801f20a209c700000c807208001bb8ebe408044113528001608001f70306fc8006180180003e21cba4004e3efb280084096be0001608122e700132c80240799bc007e57d35000e0031130007c0805803003be8805001e3f800c006f4e80012080296900d07c802414821c00720804f850003f880488bdc180102087e74f00004c814208008c30033f081d6080058f0413ec84f2314a20000a08001b101e654805c1be95c002e090c82f000018800208008f9034d8c8094,
  0x97724c00060806f8301a468808808030df00e028806208001a50483bc80585881bc0018c8d504000e1bb19800ae0803d97033a0c80280819e8b0000cc80f8113adc012a080018d03e29885a2dbeffc016c7ddbdc00060820add0011d080501308d000a0033f90001808000618998e08026142d5c001e5e78a8003a08024c5068e5c8002080031d00c0a080580386d0003e087e4a900003480e2080130d026a30800e0800a63006a34802a08002810691c0801c048a38000208d45ff000034805e080031301ce18800c0807edf0069f080120bf904000c2bdcac002a6328e000a80800a3d036ab080860801e2b0020fc8018080c9df0003f48054a351ac009c080f7f100010c821ca8179c00d82cbc84000a71c50803d4080021d5f1b50808808000a3080016720c101000808009f5001bb08064080a5f70012188054080015d2f02808030080033b00546080140800f59058fe880b4,
  0x1520b001f897760002d60392840004080138b0a284c83fe579a30003cabc448002208026c303081c80d27a19f0000c1e0e88006614811c005008013c30e4734802e13c290000e0814b010001b4800c08090370037fc801c08197bd00060c802648974800540594b00022080157d002b8c801acf19b80042047c8400040800c2f0028a4804408003c703592c804c08033470089f48006081293100018080300801723007ce08056090945d00002c801640b7080048080a07900e9288078080017f00dc98807e3591cc006608002cf32dc008126080009d08000bfac9855013208000670800623028d71049a3b8de402d408003a9008dfc803008007d3066f6c8066021ca800202b6b680054080e629003fa0804604097400146fb1a4002408003a100ce3c805804cf74003e0801ee3001438801c0e7c00000808000ef1a76b0801863cec00046083cadf0002dc8008,
  0x406a98000c0b89900036082a289000acc801e08003fb087f0880641171e000662e2f0c00e00800df306fd54814e039e280122081173700016c8222080096b1b5950822eb09ffc02a4beb69c001e311310000229e1a4005a08035650185d8805a0800115242174805208276f1000180801e048c3c000608009fd008da880141bd3f0000c083f797000118802208397e500014480180395f4002a2737b0001e58c26c002c3f7d2c004c3be0d401c20800ceb009d8082e4094ee53000028803623c8ac002e5714d001380800c0b0031808272123574012608000b3427eb0810008118bb000b10803e2b45e400463299e8001e899acc0012031248000e0806f650003148012080013d0800239023ed90012774be4000608001a51a47d8804656dd14006e335fb0000a0800a3900eeec8030080143b0025a4802408056170013a48032,
  0x28a10c010e080cd93004d1080260855def000184802e080dea10005b88006cf8ebc00540818afd001314803e100002b78fb6880180539380006080028d00a85c80180800ab500268c80720809e2d007dd880400800757a8d1b880321ee4bc0096080894d00a50880ac0801df900b460804e0800059080061f02f305001a08000471266108046080a9fd0006fc800e08018850308a88028080071f0ef958810a1c87c400e807ec8401d6080062b007be8805808000c7080019904e07905ca417d8c00180804a390020ac80085a4064000c091f0a500002c806041fe9c001c08057ef0017f4808408002f500594c8086080af430023e080040801567005448804208013190ab624805408004490372fc805608027c503b5408018080e755003b3080104c55d000300800c61009210800c08013c30db16880360802a8b00e2ec80020a4b78004853730800760811e4b0012fc805a067458002c1f5080004c0397380014080d711002440800c,
  0x213fdc00344f1d0c0096094c50003c0801b2311a378808a08047cb007f7480320806d27004220802801e810006808004bd043dc0803c0a8988000603fbd4001e08001c900a4808018921110002a08012b50e7cdc80041b8bbc00f20802b97000730800c080092f424e088024081645d0003d080108786d00012860acc00440c67b40066080eb3100017880760872a2700003c81520450c807cc1803f0000808431630000e080829902f4007a5dfa580006080118100bcfc8004027564000e08017330b8888802206fb7c007a09fc80003a04869c000208000a31cf018803a0805cbd001494800c080694300339c80260b2e1000240ae712300000880160800265342f9c801e280000380cc80800e0815aeb000124800a08092f3002f10800808025ab0043c0803c0212d8001008377510000d881380800ae705cf58814a08001c102529c80f808337b50002d48574,
  0x80c367000248809a2a3b34008a080004908000950d9f81010201da8400ce0800eb12a1760801208027e300b7f48010085f740072a05288000c082a113000060801e37caf4003808a821d00008c803a08000b3021d80830e080084102515c814e60de780152080480b038674800c080944f00329c809008003550af18c83b8080169f000bf480020803e29003d48802408006f10045d0801ed8e68400180802abb05d6bc80341701cc003c0bad14003009df7400247e31a4005c080005908001eb0938b5007008178790003e48008080368b07ad8c80160801a2301ef48804e33ac5c002c080741500023c83520833cf10001b0835a024744025e080069d2349608020216e200048243df00012040bdc006666d120000c020d880042a536c4003408003a1007884806218864800e43a9970000602390c000a0804c8d0005108018182ac000540881b8001a,
  0x6d6f74000614e218001808102bf0010c88024080146b0357f0805a08001a5014ba4801402f1ac005a1261000064091ed800800875bb3000188802a07277c001c0801cc9001b3c803608037f30015c0803c65d468001a1117c40006080020920d418807e0c1bc400400800ae74c52dc8038073b2c00122936680042081075100021481fe081f1dd00015880ee09437400440808b090001f4828e080588d01fc2880e47d8730022e08062dd0016e4802a080130d0ea500803a083c51b00047480780800b5d0547a480de0800503455460801208016ed0bf3c480b4196a7c003c082bebb00021c802c08015830066dc800a03d470002c080410b029d6880640801ca3008af0801e9e2134001809ea2400800800f43133abc8040b9f45400720800d03015a80801a08098c300de74801c0805d1300219c81b8080259d0026a4803a080079f08b29081022e7eec001a5218880018,
  0x1105fc00160802e3f003408802c062d200006810a9c00041ef57c004a08000350ccfb8807c0315c000020801537000bec802e080bc450001e08032080080f12b2f4803c08039b300125c806c08005151592d4800c0a0f28700001480d60808ba3008928801e31b98400ccb2335c001823b5fc01d6080179b02954884c239196c00340800aab014de4803e0469f000100844e2d0000f0802cc868a800c4080029557d5f0803e0801c8b001e34808a08004cf1e71c0803a01cf8c0002069c0800180800e3b008d98804299a6c400525a09900030081bea70000f0805c2d32680034aa6cd000120959f4000608001cf2793c0809c31138800080802a25004b5882b8080b71d000548805e08063d9000534801e0807e29000930800c3fda5800304cad480038080281f073fb8801861e3c8004c080232f050520802a03bb8c002aab6f480552,
  0xd92b400480801d390012248108dad98402fa4c510800a80809b7700f318802404e3300036099038b00000c8042080001f08000291b00014036082f075000144800e08039cd002768804808001910800241008ff9001e080bd9b000284802208666a300010880680801541000da881fc03f66002e432c7380048081ab8000a081047b0002ac800c080baaf00036c8050070354000a08001390bcda8801e080290300b79c802c0811147000184803c17c39c021c0802cef00aa5c800a08002e3517b90803e78409c000404bcfc00062e428000020808b1300483480e8b2482c0030080014b01a544804408020e701cb74802a096dd0005872e340004a08054f70052c48012080972b0005088010087c6f100013881500780a802d608003b308288485580804bbb00fc0c800e08001f7022130802a029864000a0800e350786d88008080224b03b3d8802a08030a3003bd48042023c80001e08408970000dc8030,
  0x8033b900af50830609897b100000c800e669a88008e227a54000e79caf00018828a0000540d823800a6080aae9007f8c8024080013901875c80ea080008906d17082c00660700076080008908001e7057d150030080078d332c4c802408000e308002e7032c4d00ba080227f066a08814c9d78700006080201d017fbc8060080c4d3000554809a0800d87125c7080563822bc015c0a5ee4024650a0e0001c2eac28004208c8ff3000024803240b0400006078214007e086a00f0000c8800408066eb0017d080300800b930093f08042081996100009c806e0423d0010608122ad00029481ee080036d0420388150276b18001c0800167602c108084155ec80044087ca000720823419000bbc824c080101f0037dc803c0803c5b0016e480ea080007f01c41880580807fc9000df8802419272000360800407053004805c08019b101cbdc805e08003b31a6400801e03051c00180800af30f8b2c803c,
  0x441f30001808001b10ba24080262905f40078080164501c78c802a0800aed0044b086100902dcf00003081b853b1600076080004f3213fc810e08008f9205bd88044037550001293f11c00640906f37000024816808001b70159848018354354002608023ad0d7f78803408004c706ff308020080e8a5000670802408005291961f8800c080e2c90001108016084c8fd00006c803803fa84000a08002bd01ad6080442d8f18008e0803631000c6c80b4080f4a30001a48156085ad510001388104080055d007d2081cccb8968009e01fe1400ee026a900128109ee002ac2682f80016312edc00080d5d9c002403547c003c080023b283d9c8012080016f08002950600e900429221cc00405057f401149c53f40006019bf000144191b8001008644800447d386000520802e3900a80c802a08059ff000be8801208010af001d4c803008003a100462c802a,
  0x8003590f03d882ae08003a9906794803c0800cbb82d0848046080a9a30046c88014080486d0047e0801c1144f8003c0801ac91d8d70806e09c1cc008e1afbf800980800be900e1f880a008002390179e8815c08000b508004550197d1005c4ed6b8001652b684000608058b502fee0803042b28000600800065080007f0248410018080032b0c9570802a080095f15a644800c35286c005c02639c007217c51800180b8b98004e080031300620c803088714400164944900020693e90008ec9c9fc008a01ddc0001416a818003408001fd169e90802c7b0658001e080cabb00113c8196086471d0001b0827c0801d71000ac880de226c14005c08017b31dc02481c80801f49010edc807c08002bd080067f0072e5006208361800c61c92c400780e3b84000a080006d073fc8804a080092f01a7c4801217be500016080022d01218c802493f60c001e08000ef0d6ec080a8,
  0x8150b90005bc813215218800340800737002af082e208b0ec006209cd7800362d9e14028210b2780178080107935ae588030082cd6d0002e8801e796a340006092b20003c421c08000e08003cb172b4c807c080092501b9e4805c0800269014224802809666c001a080043f004b2880480517b8002a08004092d8d4c80220a1bb0008c09390800d25a00f4004008006fd00375c82a81660e4001c41aa8c005a082591500052880180934980116080e695002e3482d002c2fc01b408005bf048fb4808cc7a48c005e0d95c00008080fa43000730805a03f05c005e33474000a83a3e90002a08000fb044fc480540801b25001b54802a534c60002c01d228000602ce3401b008014bd20ca94800a0801a5101d3e88012080467b04df1c802a0800977005490801a084099900050c803c080028d00677c80841ebaa4027a,
  0x803401002fec80100801655011f1c801e08010bb016bc080020800f25000fbc80648de034003014409c00140800cf14b413c805a0800c2f01862880d60493bc00300800c6d021edc800c085c2d50002ac804e08000fb03df08807470d3300016083ecef0000b480267e2e88003492dab000480801b4f03cae0801a0eef4c00349f2e8c00bc0be034021608004cd6007a080520804c0d001584854e080a1c30003a0801c1d8f08006c080037700d0b0801e2b59cc00240800f4f2c648480243973bc007208032b307a6a080a808014213260108066080fe5f0038ac800603e32800440800c73039e30808408007cd0051b88004080281f00b820809008004cf20e500800e080d5f5002434800c09020c001cd3ce240002080007106f350801cbdd158007ed733dc001403c6940016080052f0f8598801e08000715b575c80260802795000980802408e9d050000588076080119b18e61c8188,
  0x8008efbeb5dc80080395440078080013362cf8c801e0827431000230802228baec0096080013d079aa0803803ccd0000ad4574c00b4080047f080079f003355002002ffb4000608001fd01a6c881620800a130b7b6c800a362190006008005d52aecd080240c2e0800060793ec0096080025f2df690801e08633f500021c80fe080021d01dba881cc06e340006008000132e24808242041bfc038e080025900e5208072080684d001104807e167700000e9b2ad4000a116730003808007bb004d208016199e84002c082caa90002548028083c76300066c803202c848005e080616f0021cc802c765f9400a8182fa400580803d1b00045c801408086a7005a34808e08001c10dc410806c1d5368004a081ecaf00086c80421d9c60004c026328005408003a100a26080b04f2dc004900801dc5078a208140065560024408011fb001698801a0802e1f00d4fc8024,
  0x8006a119785881180538f800da0800257042bbc81740800b2d0148f480c00805ebb001a5c80a608000c5097e0080aa0805b790031c481da0811ce30000f8821c268e400012080100f0019ac803a0807af9018df88072302e8c009609ae65100001880243dc890005408036b9006f78805a025644001e0837beb000048803c08008e1033fc0800e4448e4002e0801a05007cf8802604562c001c0e804400120bfb2000544b265801b0cc55f801d60516dc0024080c02f00170c804042056400120800397034200801a0334240004d197cc0006080dfb70047e880d4080c6eb00299080340347e802faa781dc003808000c10821a4801c09a158d00000c800e0803d1900e2d081000800283388ef080a402f06801367b3a7400b62c4dd00018394120009025898000349a042801b65307cc003e08100ab0008f0826a191df40028,
  0x80013d013440802403169800740800527016df0816202311c0268080011b00d2b480300801d5d1556048066cfc15000020809da90044e4803a43bf4801ac0800bb7136d8080666de494024408000c501ca3480020811a5f000128802eac367400180a30a4009808012bf0078d480120802593059828801209d60630000148156080016f00ad68802e18f4ec001808028d500057c804808058bd000c848060097a040080080a07500843480060801d21017210800601dbdc00be112e48036008006c500757881440800af35298c08318a48e90002602a2cc000c0872c4700006480781116ec00be0ad340002a081270700041481fe08061b500d2308032080014b01eacc80160800565b2686080260fd4840024081070b000e6c80100802fd1001044805a556758001a309f9400184f8be400300828a8d0002fc808208546fd000090804408008bd0725d880180800209080040f0254d90030,
  0xb4054007807e38400240244a400240808fad000384801202a6f0003208091f3008614811a080013719584880a8080050b00bc3881120803e650147cc84ce08061f1003ee883080800727072ed88036400a2c000c081814f00040c803001b7ac000c7380dc0030116114001010cb0c002a080010f02b098806202098400220356a000420800acf0034d48014d7fd4c00220800581005c7080ba0802fcf00087c800c08084f10056f4805a080035b1491f0800e08002a5934444802e08043af000d988012080b22d0097ec80c00803bff03896482c66074f8020254b01c00420800065031ec0804408054a9000878803c08093d70001c0800606d70c007c0804807001b54802a19e2b80018032148000e08096d30024348036304130009c08025d909fba88004080050b078cf081c2553a4c003e29d9d0012c0803865001088809402a270001ab78d7c00be,
  0x81297d0006d4800c080217d0027ec805e1861c8003008000e5080035b057259001a080164f0225d48018080181d009d2480480802d4907aedc81085904f4004808000e501a2fc81a40804fcf00033480166b8d10008a0803a4b000ce481b2080154910ba8883641726b0021e387e54001c080085d013aac801e0803a87000d80804e08000e90151bc801208000c503abc08038080052f50c9f08064082b7c5000c18801e080a57700027c801808014330bf46c808403a1c4002001ca3c001208001f70322d0800c08000e308000ef031379001008001150d1a18802c75106000460807b3b01233c802608025bd006dd8801e080032b012494801808068d70021bc804e0e6bc0027c0801dc503390882c202a4d400f603c4380110cc13a8018c7b406000ae03ce2c00ac0800907c37dc4802407236c002088759c000c0c0a057000004803c1fabc40010021d2c0018105a8c00140807e6100965c8004,
  0x46e54002a7233f000840803341000d6881045d38c000460bb02c000208002c500ca70809c080199702e74881f8482e58006a0818df700111c804e08314fb000228800e080dd8900020c805208143d70000d880b00805917001ec88028ba3c18006808fd28001e10ee5c030c01f2a40186741e48008a0859b4008e247a580086d62a6400a608088610012308008023da00010080066503c0c0800208020c301b79c80dc56bb84001208071f5000660801e056f34008408000f108001750220750048080393d0005048020080016f0800185027f45006a080050b0290b880124a7c54003c0809f7d00108c81740616d40294080006708003fd031bb50156080013d05ec20802070c8a00006046ab40054080040708009a9003ddd01e4049ac4015008003fb00c78c80ba0568b00030288ab0003809778000064efaac00a25fc6b0000c080c3d1000cc88036,
  0x801f9700bd6480420801e2b020530809a1b1974012602a3300038080e34d0001608054396808000c08220f70003208034100010701d478806e0802b8d02af7c80340800d6900b6c480ec08018670527ec806408001675065a48278040a540256080509300304880f20806caf000af4802a08004c7011500800408eea8002a08028df0076d4805419c434004a0800481004b38803408038c905af008014060478007208124130005cc80040de384000608613f300006080386fae500040140490002c0812ccb002f3880823a362c00380801db316936c80ea02a730017e7a441400a20802a89014df083089b390000d20a41f4028e0f77c0002811a2d0001a0804ee902bf94800a08004d55b2eb8800223bcac00221a15a00026ccac9c002a080006108003ad0459410046080435700e124801804641c003e082ca370001b8801615db0c004802967c0054,
  0xc35e8008408001cf01ae50802a08030ef0007a4804208000713fa7588048138198002c121f70001e57fa24000619b608003c8482300036080079d87a01c801808002770059e4806a1203600038ce383000960800e870090ec80462a979804aa10d55c01c80802c7705f514803209d990000a0808023007a94800e19198000040802a5f0152b880140ff0d000247c127800d226bba4003008380cf0003748064080760f00cf0c81a0080030104481c800a088a28001832b4b80044080040f02251080220800493007494800608001f700c8a0800e08018d100169c8150029d740012080f22700010081620803cdf008f3c80b201cae800f0103c6801880249b801609fe29801d6080e1590051ec807e080358f00578080280809145002c1080120802cff05a324805c50828c0034081d03b0000848024125b1400d20800827003f008056,
  0x8535fd0001148102c10128000808e738000a1af9640026a5f7d80006083ab7d00007c80181c1c2400700e2fa400200800d69002df485500800a31db4e3c805c0823f090004f480b4291cdc002408026b300bb1c805e020088000608000ef251ebc8096080045d42b940802a02a1ec017038089c00ea08000830f87b8801209b4f4002e08006470355388024080187d014790802651c13c007e048338009c0804031037490800a0800dcd001f14803878cb5c001c08019a308b5fc8006080052f0e01a8802c08967c90000b0804c0800665033d08801409663cd000010804c08001671afce8802a7b0b1c01020ad8e000120ada24003e0802a6509380080760805e8b00f624824808004ff08005b3007bed0514080042706b19c80300800971001e3c80140802e5700a58c800a0693c0003c08002570190c88018250a880012609f6c00920801a17123f708048080152b007e408094,
  0x8003a101ea50800c392a18001e84b9f4002ac8710804a6080b8cd0004dc817a08000d308000f107338900463d152c000c6e8554000808002590800593006315001c080183700a1048068082060b0012048010085837900003c800e08000a70584f0800608029a702c81c80460801d1b00e7188002080007f082034803c02587c0046b5deb0007826ba40003c963ca8001208000b508005f3015505003c0ad4e400120805d3d000b28804208ebcd300006c82060800859007748801e0801ecb002aac801c0cc63c0062080089b8df34081500800b2d0814a0808a08002ab0707cc804cbeb26405b40805a6700263c804208038b70435688004b81880005c02a50800280800d011247888008080070900ce988006080259d000b148028080982f00221480140e647c0036323438000a14b254001805ad8c0066080009d080017b01bf7900a404346000060a031c0058080061700a74c80c02a9f84012c,
  0x1bf54005a08043ed000558821c0821d3300009081b004f470000e16193c001e0803f5f02a848804c076b6000e60804c2d0125fc800a08001e7047b8080360801c3304c044800608000e508e2d8808a116c340312019cb000a80814017000480805c0802ba500fa588010066378000808034af010c788034945570002018fc100066080c09100214480822777a0002c350758003c01eb3000180802881001120801601bd740086026d88001607d1cc0062080018d08007b500c0690036380d3400300dfbec00a25115e8036608019cf00188c80120802231003ea8807c5d6f000038080055103e350814208007bb0e20ec80200802135007324811e080fef5005730822408023510006f880fc08006b9011990803c0801ebb0016a88004080006d0800829027691000e1a872400180b196400520830bff0002a0801e213984001a080060d012bb0805801a3400048,
  0x60eb2c00021644980052024c54001207c8c0002a0800d7901d15480920800ab5013ee8801e1cbf740004159aa4008608030ef01b598801ea1726c001e023e000064045eb80060c1c3f8003624ce34002c094d0d300001c803a05424000d20810f3700038480fe1dcce000b20800d21080c4c82f6087af0003a0802f0500afd48036080179b006b10800c197688001a0800859002314802805204400aa0800025084080803620209401bcd42ce4017e024360002608087cb000bd48046080762d0003a8801a1e01940286d6c8d800c00804159003eb8801a6af54400181e4cac0016388b1800147817f0004208088430001cc810209cc38002808005c900841880380800305021b98804e31edc400480806fb50004fc803c08018e5000ed480040800337016fd4807a08002411275c88102080398b01af5c8064,
  0x8004a3c6cf9c801a081580f0005b0800605a164001213ab600012080052f00664480840806073013bbc806017083400703e0db400f8082da0300052480362cdf98004c0370e000aa237cdc006a01cc0800c20817161000344802a0815fcb000fa0816c095a3f900001880cc057390002a03627c003c080364d00963c80620800a6300fca0801602bee400440809241001a84808844bd4c001e080f1550002a0806208000c1080065301dfd500b40dff5400d828255401f8177a9c00d209db7e3000010801cb3e54800b4022a100018084425100006080c60812a990023c4829c0800a9302bbc4804019abd40006080919d00dc508054343ff8000e084eaa500011c804c1427ac023042cf8c01660803eb90013f8803c08007c36a0a70801a0391dc0060081e2a1000ecc801208bdeb700003880300874c8300002880ee0818ccd000bac806e0484a002aa,
  0xb75df000a2080004908001af08fb2d00184c92b4000e080103f004a208006099374000a080076d038dc0804a0802e850095fc80dc538e0c024609b38801aa04d904018e14f878000a080030504bf0c805a25fdd0003858b44000280baed00036ae58d400e0081e7070000ec8160084ca8700006c812c025d040056060680007208298f3000134800403e64c000208000bfc5c83080180800d8d002a20803c1e017800180805f77000388803c0801163003a4080220bcc4c00320805d65000608802a080128f000d9c8018041ffc0042075650008a56779c01ea5cd1c803f008196d300025880180800a2109baa8803020b0c8001e5c774400b60800043062f50801e0805567012dac8024080153703820c801e0234b0001e084ac0f00008c803c27a36c009a0916beb000048827c2b9e90004e6f6324001e61a0e800ea,
  0x5ab480006a08110c90000fc811a0800301080060d007c39006e2057240022021528001204c7c4008039cac4003008251e900019c801628f1b800b6ac9e9400b40808b93005f54802408926c006a0801bd7000be8802408033670004b0800e63ebfc00cc0800a1314908c8022080a9070006d8800c080dca9000720801e2069dc006c02f2bc00260803109057d008226080009d08002391cd3c5000e01b908001e078664002808018670011ac80187b315c0002080002b08007570546c9000c08001cd036640800c08002e7257288801207ede40052081db0700042080c60801a3f047f6480f208066d100079082e008001c9022470802008097b1003fd083ae84e81c008808081050006cc80080325cc00100803f410004a480141e656c000a080008b066948802c080065303a7c08010084944d000120802c0801ca300aa0880400801a6b07057880980801fe70017c880723c7e4c001e2bfb580004,
  0x801bef009628801c0802b3103e0a0803608010734c55c48026022588004e8d2b940028080986f000fe480660804dcf0004b0803208001b70d9b3480488938e400160800527d4ded0803c026a78007e0813c5d0000b4801829dec400360802231028980809c1da6a8004410ed40006402101800384df42801e608001b1032fe485e60800f7f0758d080266d939c008e08000b30285d880120faa9400320802d9d01a300802a3e248c005401ab3c00780803d970019c4801008a2f40008080018d080048b013e65005a0f9a70001608008210a16ac80420800ae70dcc808008079010000a080346900cbc48038081933f0000c4800a1ab6f8007e0828cc300074480020801c7304d6d8804c082439d0006c0803816ef7000060819f5b00085c8064247a3400fc028f7400aa08029f30237708258082f62700080083580806cb30009308018080098500bca0800628a34c004a,
  0x801e4f000ab4803c8e2c2c003624ca4001da6ab82c023408004930311a4804c0801fbb117834807411390c003c1fe7cc000a08551230002b88018080020b0800373018f190060096b2db000018803802f4680016b21064003e0924b0d00001080b808002bd0184e08006049be401083691bc0050309d4c0006080052f06b498809a067f14002a26ecb004100855700208080166f006ea080140808c9f007a0880720800d0101c42c80280f83dc001226a5a000300800059080047f055141002a12c53400980812b810003a4803a0800617250c98800c0800e9500d47080b00800c07007f30808208758dd00012c80c6241ec000c208087a900d3ac80340ca5b400140802e01002444802808003ad2807dc8074080092b065c5c80a80801b6500b2548006930c6800a80831b800100800e710addd88020080092f00593880cc3a9550060a01c14c000c03630c0026,
  0x2ab70006808001850ca1808036ad63fc004c080038f069ef4805440388400141953ec00220296880038080128f032cc880160943a4002a0802d4302c3b88038035de8000c0800a3d02f5d0817e082fd83000054850c01c8ac00280800e1d12948c809c06999c0002080062306bb9080060c6adc001619a988007a050c5c000a080524b00bb50803e3f880c001808def7f00001c8006084888900045880420800de70d2c1c806402682c000802e5dc003609305350000108106080403f04c9bc82347ae53c00c085767c006608008f95a26d080f8080004f0d3d6080a0080050b00b5e083240800a8b641a48808c18f14000368e6a24006008000f104567c80880800841020d3c802c095f6c00246a8a24000c080e177001724806a0807b550108a8802408024d9001050809636af2c000808adf1d00002c802a0800a137be360805805a5100026,
  0x802531016dac802008021af00610c822608001b10a7a60818c0800b8d8d844883d40805a0d011c6080300268c000e80a05f0000e1642c400d20804db300031080280801ca301d46080140b09f13000008801c08004c701fc80802408000bf0800277051ca9003c08001f708002cf00d8c1007e08002571cf2e4801208005cb05b1a08044080187700a028801e48577400220802f7d0308e8802c0a9dc0002804701000140801369000cb8801808013070013e8809c056a2000105769c0012208013570013cc800430bcdc0036424d88003c02edd0001208001c1039b3480200800599172024806c0a954c00301f16ec02160805e750008a8822c071f10024808251dd0003a0801602bca40006081f50100016880860800907006ca4804e15f98000280800a9303d350800602b8fc006e0802135000ce88034080075118cae082c00806a4b0121a0801e080e351000484801c080108500b724801a116eb80034,
  0x5bbe48001008013370a8468804426dfb00046087915700009c80200bb26330000048018080089b63a94c8010080152b00105c806c08003b903d614808008098c9003764800a086ca67000078800c08003d7794970802a08000df2b9584800804fedc004208062db0063f8801e0800aab00796c802805dbdc001808370f90000848026080788500320080183ee85000e4081328f003a28801601cbb4009e080010f013ca08016029754032a0801f9708bb6080060accec002006e9b4008a081eac90001408028053250010408000ef010fb8829808002d768b54880ec08044db01b9e0800c4fc198002411fb0000160211ec00300806b11002bbc800c08029e9000a1480180835e790002f4817cca055c001008010bb20001c8050080004f0606bc8034bba46c008c080008318809c80d80d1824001e08017a5001b888016080066513905c803e0801127000d6080b2080349d00d05c80120800199080044f00a1e90036,
  0x800065073ee08006080b1bf004dbc8012c87dd0008808000df0194a0801a8810e400222456e80036088f4b50000fc803c080614b007704803e081a11f0001b8807808080bd0060b88028123f1800a20a730a900000c8030081b685001a7c83360c41e8023c0805c7d001840800402683803840482d000a201b1d4002c83674400460806a7500bda8801e0805a95005094800e02ab50001808007eb025b80803c080a3af0077188024087a06b0000408024521f08003608001d301b07c8010083b6210000e4801817340c00020803c29000fc8800c08126710010a0802e17ab6400420fa5c0002608011d706c2bc801208000430480d0802802a300001e02c664002602e538001e2c3aa4007c04062c002a03987000080801b2f000b20801c119658001804d26800a808013ed00e11880440da020005a08a23fb00006481c00800e091e6bac855a,
  0x17604400460800a1f07bae0801a0801f01005824809a08031b10243a880786deb2800420800cf12c47bc80ba0806403005790805a0819c5b0002dc802c08213af0006bc812603f75800d2946fb40420080894d00352c819e0800d850276e881024ee4f40046028de8002c1b6410002e08000830a779c801208002390185d0804208849fb000084809c0802d1f00666c80cc08090e90001bc804a0801e7105ee28800a08011d1002214801808012d1005d24801a09dcd000523d3e84003c5ab61c00121ac970000e081acfb0005e480160800acf1666f8807408072710019a080c60456ac045c04852c005808014e7010164832624f560004c54df38000608fcfbf00003c8036019dd000560800f251b989c803a160fb0002a080003d080004f05049d003c40c6bc02000b1d1c000c080217d00555480040aa70c0020080033701eb54800a540e70005a712adc000e,
  0x8c8edb00003c80de080c4bb000750801a07453c0010652b6c009e080127d013ac0804208016d90013dc8034080037700576c80120800a7f325b30806608004932f45f4810208028750028e0816a0800eb10027c4800a08001853ca84882a822d0f8002a080201b0ebf4c800a0977400012080002b105c848036033a50001e08005574e2ea4801a08008bd00a3c08016087eed100009c801408040450165a4800608062ff006ce080720568f400282e7c04005c02710c004019098c00145e102c002e07c890002c08cf48021c080006b0800359021ee104de0a701d500000c803c8abf1c004a08045ad01b1788016100000738a5f480360d3c80000893f4d0000c65d93800540679100028a71c60007e63f75c006008012314710e4805a02d0f000961575fc0086af63b8005a080015d00fca480040c7884002a01ba08003c0800af10721508002,
  0x8024bb03d73880180806929001e68821a080119b054f24811c0ee10c004e0204d001b0284050006a0809007001b6c803272d328002808042b50052f88044025ca0022c056a7801dc08008f500ca30806c223b08000a03720c00420847aa7000060801a080043f11c9fc801e0cadf0001c441708002a080028d0a4754800c0825a6500006c807e08004e10241b0803e080baaf005cbc804e0804b850043b880160800cfb1ccadc801e080036db5aa90809002079003f808007450020808040cd7a0000c204077400160e4390000805e3c000903f5ae0000a081bd3f00009c80064887000024080f8c9000678800808011390033c8805802d8e800320877653000064802a20074000e808151bd0017d080c608005810adc3482d851926c0030071e04000465d9e400300800455010a04802c053dbc00400209ac000208085870002308082,
  0x800ae700d2a4801e08001a50800527018c9900480488c80016095b5c007e0807e2b0015c081580802291001e7081a403f32800e204bf9c0092067ea0001e23a73c00046d7454002408001a308002c500a3ed00244e78840012080030504f908809026b9f8000c03267001580a1f8000fa080558500372c802c0896a2700002c81740ddb24002e01d010002603eaa4000404301401fa8c6d58003c058310021c02cde8006408006531dc4908038080094f023440802e9b1cfc000e08004cd005d2880120829bdb000284808e0768a8006008003b30a7f58806675dc8c00260801693001810823e1a83ec0150080091d07cfec8144080628300048c80ea0801279003af8803c0eae40005c0803f910098a8800a1188fc003e027658000c20786000124f47f4000a1ff308002008002d700fae8800a07d8ec0086,
  0x8003ad409050805008008bf040bb0808e080952700272480320a5410009408006ad00c04880de080001d1407e4802c08095b7003af4800a08000f101dbe08056080215b009d94800c08020c5001bf4800a0800a7b010b788384281640016e8b31dc0068081410d00019c80300811041000bcc80f42f7bf400e41a8cd40020080e8db0001c48030798e8c004805528c01867d7158004e0cd43c0006080006d0df2208046080031d008d3c80480c1c8c00cc0800223053154801a093aaad000028807820bd18001c034dd0000c080411101cdb8802c01e02000301d08c001e61b755c005e101a78010408003f107ab9080701229d00038080011508001190235a100c0028ea0002e08026d5042834808c080a9870033dc80840800aed310f9c801c08003b30309b4802a08329e1000078803c08003dfbe37a080261703140070080080f056e8c81d00800a570096ec821aa620600056,
  0x8038210046ac8058080644900069c801487b99c00640572f400020800d13077ff080047bb6b80014090fd9300004080a61c38fc007e0223f8001403f9d0012c080c3a70002f880400827c650002b880080801c8b023f18805a20d3c400121173d00016310d3400960800059153a68801e080ebc10013bc811a9c604800141dfe60002402fff800b809c94800140800e3b1849408006022c04005a430a800070080122900f8a082600800095085de08082c1041c027008013bb000d748284bf0b2400520800599007e90802c080df090002d880048c89b0009608001c100eb44803e0801981001dd8801c0833881000090802a081181b00030c804ab192d80010080a021006a68800eaf3dfc00060353e0003a08000f103c93c805a025cc80006080678500d284801837b204003e0cad0000cc08082c7000428813008000170a9548803c,
  0xb683e4000408007cd1946f4801406eecc00bebb1130001e08000bf022f8c80b608190bb000cc880129ad8340012080010f0975e0804608001af01755c80789aacf4000808002230609d4806a08001850126c080380801db30018b0809008005a736d73080100803533070ad080c608007f70e3934802cad09fc013e08032ad092ef085e8083baa9000260801258611400340800083078504804e0801ad700f9d8800c081ba250001208044c4b6e80004083f11b00051082060803c4f00781c80120803e1d0006e08004154b78000601bf6c00622268b8000a0800125080024b01f975000e0801609001448801608007d30ab7a480ba08113ad001068802c117aa000240bd8a8006408002f500b8b0801e4690ec0026a2a858007008005e729a6a8804e080034704181480380805633006754809c08000f1017e6c8018087a94006a366d20028e09e38f500000c807806addc044608000e5011db880ba,
  0x675d4000a080138b0c23d08032049b4c00900614bc029e085590006207c05400480800223316fe480180801bd900d12c8004a59ffc000c0806db100090c80ae080007f137d90801e1b79a400060f4cc800300805449000d388042081abe1000e1c8216030b28009c1876e001c2048804018208002510b50e880181a92480016084b4df0000b4805c01d8dc003c080102b00235c81360805dad00972080c6091a6401bc3657b4006e0802113041bc0800608024cb000f8c8016081b407001998803c7a9370003013c95000200786500010080a937002e5080a4080ffc70042f8800c043eb0004e0fbefc007006d41c0014105cc4009608041bd0005e080060800a8b0d9ae48052080022d5ef05080e6080249b000e5c80ee080556f0173b8838c21901000d20800133011af4800c080748d00080c808e0238f8009c13b4e00032,
  0x8010e700a2a880080346d80024080188f006490801c0800bcb001d58800c080043f24a9e0800e080cac30042c480a208086d7000640803c057c38000a0878e0500003c80d208003f502751080200aca5000340801ba702f178802413aa60002608037df03cd3c800408001f300c5f48032251c1800a04dcb98003274146c042a0801d3f0454b082b808003ad086d0081640800dcd015388800a0800b570bc91c800c0804b8500309c806e0971143000010802a0801b051ef88c80820801ab1003678801411d2500006080060700fb2c808208001a50800277020b21000e080016f14180c8028c49434004401e844000c08005cb1eb9a4809a080015d01602080500801bef0133c0806608025930029cc802202f6d000240800301024a68804a0805c6f001244803a08049ab0028e0804e080397d000b04804a080009d080017f02de9102440d05a8005408000672bf50082962cbba400be0801fd30f0e88800e086e04005a08002570911d88042,
  0x84d64b00019480061666280034064140002a081282d0006e4802a17af18013408008bd266ef0802a0800f0b005ca480062a8c300034077dd800b6201cec001c05f13c0032080abc10012a08010115a4000380801fa50ca81081320800fa113cf54835285978800080f2b78004602928c0060480714003878321400400801c4f00080481ca241da8015c080293f02cfb080228db34c000608033410005a0802a734ae4001e03d470008a08d302b00003c806216d728005a0da2040048092c0c001606fee8023a08009eb1c1d54807a55b020004208249c100085c8048080062f0b963c801c07be1c007208003f103aef080245838d8011c080624b009ad080060d24c4002a0828715000110805a10b9c400120802ccb00197881ae08000ad01656c802c0800edb002adc84320802419026aa0804c0805f95000a688060,
  0x50da4003a080083f1279c8801411a980003a09630c0030080028d063bf480600800d13095334806c17513400320800cb3001570809c0800f07463b08803c2ab900000408007cf554b3880060227c4002a080080500a1b8804e080438b00156c80c84aa03400220815683002628806c0800c9580b290810801c8c002e80800a1f021f908266bd2434015c08005bf990fd480a807ec8c00a211ef1800ac4b0c000066446d9c00383d41a40028557634004a04982000100802b270201c0803e08002d7070c1c80660203980004080074b4b3db08014034748000a08003cb008dfc80141920ec005a0801d2300ca88801611772c004e035a3000385dc3a000a608007279513fc8224020644005408065ad000bd480580800107080014b0267b5042208043c7002150806478655800cc07fe30005a091434000c7c521c0008,
  0x137bf80036080008913c4ac801a08001190800167048a59005a090c32d00001480b2080730d00f5708006099744001a2703d000460800a490023dc80020801a17006ee0803c1902e800123712fc07b60800a3d067eb880a801af98000a5b152c00240800e59088a94800e09a3d5f000010802808008dd00d800808a0802b3d000834808c08009050e158c800a2522400062029f6c00dc08023c5011d84800608126410003188078091a73f00001880061e954c001e08000ad08000d3268e01000c0a26a800200800a7b001f28804e04626400420802ec10694a8807c08101a50034508026080008902d7e4800408011050a8234802403870c002a08024b50008a082d82198f0014a08ebd402b21af798009008005110bd428803a57120c006cb400b400140816e8300010480a00819c3d00038480660801f670400688006080003b08e1c480366f1020003008016c300528080da080473500859c80d8,
  0x1eda7000020806b2300549480c008b60ff00001c803008792c004623df0000b00ed4a000280800ab5831ed080e00800a7502ef108058080204d00db6080d208002a50078b4805008000ef01500480160800161058d10804403252800a0080224f0071e8808c0801f4907b110823401b77803e8080078bc9229880626e1844002e01af8800540803cf105d4b08092080481300049480de08dc70005808003f501c800800c265818001e080020921e3dc804ecd029000140814fab001588801e1c83bc00be0314d001380802d71000b40800e08007d30169c48006085bab9000028805edbfe9401206cc7a4000220ad18005e333bc4000e080080f00304080820738b403a4085294b00023c800a08000533739e0819a032d14003a042be8006e0ba68d7000004801c07902c003e0cf488004e7478a4001c8974bc0110070bd40046,
  0x8e3b40000c170158001c08004c16ed750802602f2f4000c2b2adc003002d89c0054082df7100025c807e0801f990051c880540800f31009320803c01d16800ba0800a3d00181c86360802aeb00a2288052115044002a19c05000320227fc0034081a4a7000234806c0804a8100036c803c08001b1080062301551d0024459b7c009608002ab509400802a49992c009e6c8e7001ce081d80f000dac80180a570c002e0801f9700c198801404a560001619d7fc003e080cf6d00135880060e8db4005a0800923004628803a0805a290009fc802a080094d004a1081ee0812d910000bc84e62b18b8004894662800820801af30014dc803e0801c2d001858806a366cb400184de4f4006c080014b02d99c8048468d14002620558000280806983001590802a08002e30492248014081f7db00031c808e08251c3000828806c080034702ff40806208008f50580ac8046,
  0x3573c001208003a9080042500c00100780800f670993f08018201420001208015830016bc80660632d0009808045c704d3c0801c081a95d0000d8800c0800a63007ef080620355cc001e05e7f00010080017f009ed08042d62f0c00680800185012b44806003aa8c000605c210001834af00009631e58c0082397e900056081973300017c804046ebac008a06ef10006c08002950f8ef88564080f47f00069082be0848bf300048c801aae3a40002a081173100071c80120801b7300d448800627cc94002408df5cb000014802208e6fbf00003080720801499002c7c8054080101f0292148006045ca8003808b958000602ca4c001e44246000120805b49003a048040080055115ba54805657fa7000280bd840002c08035990581988052081be350003b4803208030ef0012a0803006ed800012080aa1500411480ae08001cd9e1500803608021af0036bc802a,
  0x80015dba7d2c802a84125800067f927c0036080029300854080480802149000d3080400800295c147308072080429d000a2c8002080279d011d88803608041210028cc80220800d2b005088806cbaf540005c08000470800053825149004205c17c002a1ecc10002808004271708e080b44a44080078096708001e080384b00756c800e73a330001008061790096f0801e09f81c00b6080139f008f18846c08001330477308108a722000228020a30019e08031c7002f7c80a808a0a0900002480060800e5701f008801a1478d400120800a130199c0802a1eaf04001c080493700066c804e42b6e800140825dc90009108012081135100014c803c080a0c900262c808208bdb3300003080020321a4005a094c3e900002880220802eeb0691448014019b34003a080cac90003a88014080011b04cb508060080013d78709080de080033701070c80484d37dc0078c3a9f4004203469005b6,
  0x6f5568009e0800313024f8c801608000970631508002081d5b70002b480240804541018cec820808002ab021fe48074087b00d00007c804e8fba30002a0c14240058504ec400140265cc002a0f1df0001e0808a0b000d4c806a080154101e0008012080028100782480c056a93c00d2083705d000438846408f369d000010804008006c51064d08042055404012808000c7017ee4808a0800a631135d8800a0810c5b00020480240843fd9000324802c08001011cd944802a0801a871b2d80803605b4fc0022080a0d90006308032080755f0006d4804c1d514c00924ac1d0001208031030049048036080004f069520800a0800209028224807e08055c90016508018a6ef6000144e3ff8001c080001f09858082ba3318ec0004081a8a50006b4808408005930c584482c4080a22900054c842e40e448001208bf8a300008c803a01e180001a0801d210094dc800a081c0fd0000d8803c08004c7005940801a,
  0x147cf000960804d59000c0c81a00800647022814812651f308009a0673bc054212b860005ad28b1c00966bec00000408017c9001878800c080025f0800277006a21005a08029bf0009cc801e080017f024a50801e01f31400141327cc003008303f5000184811a080071f0145b8804c04c8600008ae66700022080010112ee5c8096080059313b720802011db2000127279f4001e0800599249a40804806af1000100800d0f003ed080480805ba3009c0080321eda2c0058082ad79000ce4809633edc000020800af117252c80d80b31c40790080138700333c80262bca200030080006508000890634c1008e02c3c4000c194e8c0012037428006604ca9400ea066348000220e57c000c080d0e7000724802e08028d90006f0800eae3c940016080003d080036d0ef299004402db00001c10000e9065568801220940c003c0361bc002a,
  0xe264c007e0801459028220800632a55c0046881da8004201acac00540800a751be55c800e0801039156ec08028080794b010d70803808003c7008c8080120b652400120804df900098880760807721005cc4801e0800fad0045f080ba081e1210000e480082026840082672c1800f81772080018a55218004c080177b000ff0802c54917800b4080078b0033d0816c02b8d804ac0805d410004a080300ebb8000760800ed1067944801808000e3023874808c040aa40012076768007e2fe99c001e0800c07048f50802806b820002a97c6740032081423700066880128b684c00340801ead00297c807822700400720835ec900031880500877d110000b8804e09b65c00a0a9e8640128080383301b22c80100809539002e8c8026271e700024080403100068880100805ebb00b3b880680806aa3001438800c08001af27bf0080169b988c0042,
  0x3933400580800b652cdb948024080be93000c3c80744b5e84009c0bc50c003a0823eeb000180812805c0f0002808002ef08005cb00882100300802ee702b680802a080068551876c8012080009d2ebc18800c08d8f9100003080741972d800de080274d038c2481683f8cbc010208005c91ae5c88028d12428003002647800060800b2d0018e4807208abbb30000a8800c080ceed000b40800208020e70080bc804c5b7ed4000c08011a5015c0c80360800239016fe0800e900dcc020a0642d0007c0aa26800240800269017250820c080085100207880605f62e8000cc1dfc00034080dd5f000fa88042080024b08003a1023ab50014080bbcf00904c80fa165eb8007202dcfc002c080041b2f8aec801e080048b06c740802e08019811bcda480120800bfb043d408014080189b0c6d88803a0801f0d01a4b4800c08000c1074f348078080042d003e4c812208001fd00dca8800608002e744cf0c82a40801efd00aa9484f4,
  0x800c910108f4800608f3f8b000068804c32bb60001808035bf00b7908036239c64003208031730007a080524c3ee4007e080014b08003550378c100320800b8d9bcbac802a0818239000ad8806a0843bfb00006c80067c048800260801d0904885c803a08a290100007880722338bc018e080c4d3000538815acfccfc008408002ab0ebf8c801407c9fc0048070f9c019c0363b4013408001bb54b1ac82f80801ce11346f480c80804c07000b6c8016081c9310000a8802c03e4500078080030500ffe0802aa9a07400160800757b9f8e08038403810000a080283d08a294800c01e12c005c128344000a05cf8800e408024190b5d1080a4081b81100099880e208006d902d47480f8082d9eb00032c800402049c00da08006fb021a488148025818005c0ff550001695280c0020080090503845c813608059db004728809c080341b005be0818e0572cc025e05cd38001e,
  0x1eba0003c049608000608007b52543c4803008014750049ec800e01fba000161de3bc002608007c3124a3880280ea918002a080ef6b0000fc803004d934004e08000e3031d5885e411cf80020a19981c01422bfde800020801607004144805401a60c00040800377a8803480060800cb500364880060d5b1c00065d6e700002a2814400280800923058be4803e01c04000120800db7131d14806a1f6518003e0800ffb01228c805208006f1032508807e4461e4001808013d5240d2c80020801837036fe8801e30f074003608044fb019c708004080059f0ba678802a080046339186c8092033ef0046e0800eef02d364847e030d98007e0802ff5002c4c80022c0e78002e6298bc000e056480007608027c502bd0480120801ab10025b0803c0ffd38005a0806b7500d1dc80200800f5338d04c804e1001877002158802408006cd2898a0804e,
  0xad1860006c0759b8002808001b7d1bc08802a08316f10002c4815e0830f95000128803a080c55f00102c803c0954fc005001ea3c00780800095080060701aa0500760800065034e00813808000973f97b0808c08000d3080025f0c717900120800a6f18f5cc803601ceb8001c02c010006223c414001008263150000fc805a3f9a68005a74e0a400740802e79001edc800c0801bd70016348012080a5a300104080700800e0900d62080b44915f8002685d284024cc952dc02fa080010d0c6020812679918c00a8081cf8d00018480f6086f53f0000888010080007f08002dd030469000e08896c0034269f1c00e408010b1015594802008023ef01b7c4804608000b3080016f06afe1000224e95400061923d00022641f4c0030082f8c004808028c1006b34800c5525c40012386820001e0800aa900450c802a02bf50001e080067f15c99c8006081d5e5000078801e0802cad0263048036,
  0x8001a5034800803c389b680032080020b0c83848064080002b0e946c808a0541380386080179f0141f4818a95aaf80042424e9c000e1987b8003608001b10ce31480ac0ebdac00081f2e5c00360bd32800640804165000d80803808e6ab5000010804808000df2aff80803c08012df000c5881721f640401d6c8d278001c1dba400018080048100c8d08026080082900224c80040800683006e9480900800f530039248510080063d0044f480240801bd106fb1c802004933c001c9cc3cc004a080044300dd98806c18e99000c0080051105ebd08054080085f025ce8802a08004c72999748004080a3b70001bc80060802a6d0092408080c30a400046080017b0298bc805c271474003a0800313052e48804808005b30075a8800e019e8c004e08007bb03f04082400800119080016f04bd41039408027af000cd88014733ab0000401f758000c0800a99002c10807808006491750208020,
  0x8032f307b930800c092feef000018802408b67b9000030805c04c2e8002a09cc4400760ab018005a74b65c002c0808957000b9c812a01a4d800200800b99002338802203126c002008059bd00da0c80220801085032df080120800083040cd4806208001e7152f9880160800269021dbc8012080ba070002588078a22808001208238090007ec806603856800903aec48004e08000470511a480920800af30c40e88016096b7c005c0c578c004c0800ec3004d348258991e540194082602d0009f480c008c3bc00103179dc003609b33b5000018809c0800083080013d0735010032081084300544c8034080050300cfcc8024096e4f900000c8048080ac45000c6c81340800aab7d257c810e025d08025e0859e3d0000a48004080303701050c804a08006f700428080105827e0007208009a90220a480260800d8b0273d080a00800623009510800e0fc0740004065cdc00480820b69000d5c801e,
  0x811e910012808016091c88d0000248024080f95f004b3c8030d71174005c25867c01ec0801297080c9c811808012730016d4819a080955700cdb8807008011e716e768803002e038000204cf0c000608b538006c26b270002e0b40cc0056669ce8016608001df7fdcdc80380802f2700239c8030089a8b5000074801001c2840066080002f0800191503701001408c66bb000028803008007e16e9ff8800c080554f012520803408036e9038d78802a091163100002480180d39bc000c081e305000a8c82c40800b650915fc810a080754d0009408010080006108002830db06100504f8d00003a10e4d4003c5c7474004a080178d00278080580278d001203b469002120307f400480817b0f00026c80520299b8000808242b70002f8803432d9c000500805e2b000560823ace13bc01980809e402a008024cb035734803a03928800080801931000ad8800408003fb0baf308030,
  0x82ab35000438801e347b14002c0803ad50332bc80240800709184f0c8018472f9400ae0800c9501e97080060b211400540801c8100db04800c294154008a0800e57622b5080464b018c001a0808a6d000590802e08000bf04e69c80da080014b0197e0802ad0dd74000a1c720801b85aae8801f20f8aa400700802329069d5c806e080062b008b88800c080a26b0007108088080040f01df4080c80802239007430807217135c0006080004f08000a3067dc1001e06268400b83c903c000c253ac4005a0804b8500e598828a0801d69001814805412e294006a080021d037e188050059ba8024c080177b02e280800a21699c0012068628003008033f1003d38807803976800604cf9f8007e0800b9300576c8276080069d0aacd0802008047c3001910802808030010078c080980822df90010f0803cc081c800ba303bbc00aca67f4c00bc081254b000104802a,
  0xebf3800500802f7d014128802408024f50f79708090c7c670005a080cc1d005a1c801208accb70000288004080006105e17080380800b1110108080765aaefc002408001cd01b6b4802608002f507630080240b3078000a080064d0833ac80061882080006356cf4002039c884006c2f056c004e0744980034aa5410005428ad780042080007f6bddd4851808000c52366ec83e811696400da0fb5100058019aa0002a2110d4000808016f9001054801204df9800180a5ba0d000008804603d0ec0008080183700100480460801471011d00800c08002570729788014793e400024181a98000c0800be92dd66080040d26d800240803463021390801408013af00165880340800125253f80803c0802eb10444d8827c25b69002580800053076320800208005d5032cbc805a08038d70003e880460804be300210c82fa84c88800a2080949700042c80f6,
  0x8000c707eb588014080009708003350195a1005a0983e4d00001480c602e3a003102d3180005c2a9f280090080738100117881180800f29006f7880de378174001808004c1013944806c15a1dc0008080c325000a648052080728f00660080620803c850014b4803a080f7870001f880c008005c90315d88014080718300eba0801208041ab002a5c80ac0d346400140825f5100015480c60807303002390808827a6e00140080d5f5000a60805a08057af00afcc80d2080059f00e33885bc08001cf094770807e23568c003c0801e89086dfc80200800bdd11d974801c9b8b540018db5604003c081e8ad00042c803808130b700011c80ba0f7f78003a06b13c006e2a84c8005a083e7a30002b4804c0800b8d33ac14802a18c3d800088e764800040722100020341e7000061418ec000c3f59ec003420000079cede4810808314a50009cc807208002ef00e0708602bcce2401ba,
  0x80006d338d00800c080038f032898801208001f39b421c80020800b150256c0805408007db0fa86880400804c1b005bc880061dcdcc0126084106f000240826c17eb6800dc035eb0015e0802cb300607480044390d400380802f75002b9c800c080062f869a5c8018080254b00f97c814e07f638001e0801d7b002ba4803601f710003e098cb4001008000a708febc805c20d52400420800b89055a1880420f790c001c03657c00c8b47afc005805a21c00480804b0b0276248294080025f01bdbc8386164878001e5e9c9c0054080279b006b24804c08004ff00a434804476f504002a19580000643dd74800608d2c28000e080229d00109c801c08000ad101ba480120800935aef6008090080055d0c76208026083af3d0002ec81ce08072e300191880460800b15003a7480120800d8d0036a8801e08002930260c480488fab34009c04dcc400189ed1ec0006,
  0x800bdd045b48807e0801fe70028e4802e080183b17a66080b608015b500538c804e080020900845880b204785c018c0801bf700212480c204da980060080014b02711880100b3808000e02f6740022372138001aa95b5c00e41e47fc005208082430003a880300801393013398803e080092500183480e208010a50856388014080cf0005aba1d8c053e57480000020822d1b00034c80780897f3d00010c804c05b64400d22a27900018080009d08001c102ffa1000856c210003c0dfeb800480e5558003c22067000d608003b300e37c80361429f800c66e7c24010401b1ac0034082d28700009c80bc080356502506c803416c0d400066f2c70000e0851a55000034800a08002e30cc960809808297370000b0809496c1080008088a5ef00011882bc08023090cb700828208011c5014afc8008080051503a8f4800c0800a214bd414801e020f18004c,
  0x80064d01243880260354a40010080015101635c811c49376c0052080841100a0b08036080039700900c801e08005cf0086b8802c080152901c2108088db8be00006082e77b000234801434f3f40010063c54008a0800133038a78832c52c2e000a03980a00036080215f0146ac806e0802159156548834c0800ddb004a40812c08a45b7000018800208016b500a604804e0801d3f00c158800c080ed95005230802a081e7b50000ec80600811c03000aac804824aa540064080002908003d126d9b5001409d684003005327c001013a54400444ec824001c36aa4c005a08000b508001c909b4d900686de6b800a60801297002c4c8126060240019a63b24c006a080008b10114881381ba7b8010e6e6094009208ebac50000688316080085d04454480d8080314500539480260807de90003e0801608003734e18fc8044080078b0154c48028080ab710003248014080006154e8e480428e8b50003c,
  0xd05a2c0012026ca0001404e2c8012408043570238b0802a5f2a7c006c03494400b0087a96900016c81aa15c73002520800493009e2c806603002003ae08116b9000b74808a2163d0005421a358000608267ef000424802211f4480012080068300753c800611e6c800327dc4ec00400876d410000fc802a029c1000a41a5328002208718df00009c800c080440900342c8044041404004608008dd01dd7880241f2870003c0800b57005148801e0b4354000c080010d01557c805408000fb08001c10df91500120801a17001998801a1ee71c041a0800b93003c10848aa0ed4400120800a9f3dba38800c08006bb3624008020080099b39d7c0800c3e6878002e53b524000808000470800053053cd5000c0583f4005203dc8000021c11340012026788001208b7c3d000014800408003b303e64c805008036bb0087a4800405178c0006,
  0x8000a3080015b0ce465000413eedc006e0802bbd009868802408000f1135c4080a803c9700444080d4c500048880700b3e68001e25d19c001a080032b0c42c8805a2d386c001808023f900456480ac438d8c001a08026b3004fd8801808007f7097048802e0ad994000c0680ac007e0748080006101d54002c6b75bc00182023240058080076d049a34800808001a343ee84800c080019902c524802201a028000e08000d3088cdc8106100000b080003db17831024c50c478040205dc2400560803d8500075880040707a0005473933800c004f9980258080033b00b568805c080103d08c290803057c790001e082cfd70000dc8012080e1d10006508018048d600030be1e000012082cbdf000094803c08003f100dc34805403db7c003064c454000c0802f4101f15c803ca87bec002e28c230001414e7c8001008037610004688012,
  0x1f3aec00462aacb0000208024f7000fa481185136fc002a080bbed008538802c24a67002f21e8b8c007a05fd6800b8349548000e09e0ec02a4099243d000024802a08002a50800347033091006e1e1e6400820802821000a50814a037974016a0a6d51b0000088006076e2c000408093950002c4802018ddcc001e08006c514d178804678fb1c001e0803121000930801811052000c808000490800305033b5100ea5ba32c01f0080312d00a0d4801a0800949001d188054080038b039500809a5da5cc01c4080129705890c81a2b56500003c0800c77156a6880ba081296100068480060c6768000e086bdef000034802a02a328003a08002ef01f59c80242b5654001a0812a010003e880cc05d350005e08317c50000fc806808002e70c12c4805a08065fb000fd08082080bc3300045c83fc080036d00ad94808408043eb000f9c80622470a8003402ade0001a,
  0x3b5ec004801a2a4009828f8140022657b7000780800ce3003f00804210bf2400140b38ac00640a6e840050080af8b00127c801245ef680010080010126bd888024460620000e20800c0028080035506a704802a080001f4d1a2080440800a570038788004080107b00a95080800800209042130803c028348005a05fa64003c2dccc40048d544b400425f50e800420cbe640006094a48014408012b500a94080a630c21c00c60c53b8001403e840004208000fb08001c905d79d0234080e84b00296c848008002f511cd1c801c0855039000054804209ad8800120800d030fd0bc807a080564d0047808012069de4009608001df015550800a080177b021c0c80300294b4003e080762100a3408084082f6db000358801202a2bc001001bccc00480802c0f00065480728c448000600803ec50012c0800c08024a1001ff88026,
  0x81ace1000600801403e138008e040794001a080044505f708800a0232bc00449331ac000c03dacc002208004637b9a508044080083f0028e8803a262b5400361a6e9800185ab9b8009605f7cc006606cc0000120800e1d05520c800e08002f900a9c0803a08001076a05cc800c0809d2d003a14803001c3a400e00801337010064801212779000649fceb805d8080051b005c7881ce03857c006c0800239080033b006eed0108080e03500012480f692c7980028080052700a63880060804e53003a2c806c245d0c00020803979003170801008011a73954908048086003700006080142344880070397ba800500803b1100b2d880300400b8002850c028001206b5bc003cbff694007808026530120fc804e7bafe00038080013d00c59080061e2a940036080178d047828805e0638dc056013facc0298080febd002694800c,
  0x7b3ec00580800515209e8c8026081be87000cb0805e080041b0abfe4800822f09c001806a394000a664e600026080b1410007b4800a082c0410002408104105758003c029e4001140801b2f001058838803dbd8018808051a300243882a608072c70062ec8006667ca000880cc450000e080040f05e8ac807e55f328001008005cf00c828806614318400240805671000414802a8315d0003008000a723ee9080020806ee300170c80186cf98c005423980c000c02a47c0022098ccaf000018801208037f3002694809c1c2d8c000c02ea04003c081355900396c801e0800167080075500f4b1003608009eb037ecc80120e3520008ab422ec03b60800443007ee083d8363fb0001008002571bc8d08050080010d325a508040080037708003df012511004e29652c0048098c94001a0db790001c5335c80050089db13000038805e08002cf0160d4801e,
  0x2b73400380806fbf00107c80788facdc00643432e4015c0a3794005408ee2400d80815b41000804800e856888004e15f8ec01ec05638c026a08002dd01450081c00800b8911178081c445d238003008013d501a93880043845d00012081cd29001c5c805c100023900caac8052080cb290002708078268da00006bd5c040048028fec01341735cc000403711c006e5cee58001803503800540dc16000705e57800012080045d055cec80ba07d80800900848dbb0001c8800208027af02a194802808011c5009abc803208092d700be90805a08022a30c99c480468cff700050080241700079080280802573035ee0829c08003d718fab880fc0379700244082a58003c11d09000bccfb108001673e864000e0837e130001f0800a0800b6f04a88c801808066e3001d1c80c078f594006208023f3002d58801e,
  0x80015d080083f00b2bd001e080017b02fe98803e0807169000a1c84b4080023903af2c8020081de850003d4803028033c00060853d8900006882ca3dbc7c00220800dd360687080a80801229001e00801808002a5235c5080361178dc006608055390007f8823a175fd400028ed720001223ed6c007215d8b800300801a69124d38802e1df10c001e080bef90004e0801a08044d703a69480b20800517004728808407068000240800e8f0026e8804408e7f000a008000f10cbcd080f029c3100266db601c016614d7c8000e05860c0024506644015c085296f000034829a080158f0085d880820801237162f84801218558000785430f0000c0449b8000e0805c050031648016080052f03a2f080440801181007a38803632d6dc0012d42f88005208040c008c03a4d400522c2fc8007e080155f03609c802647fcb000540804445008ab88016,
  0x570748007608001b70601bc801201d208002a0321cc00260800fd1007df8803c0802fb3060640802808038dd011f7080180ff6c00024423ac80036080038f1afd848078080097100624c809c0800373018864806e48909800dc03687000180347a0001202fb5c00681a4cac002402e70c000c01dbc400dc034b9c011008029470007ac810008019db006c84867e8ec0f8000608741e30000248006d2f2a0001839eb500098080cbd1000280802a0894271000074804e315830002a3ef63c0046080078d05f07080d20800655003204802608001753288408034a306c800142183500010080080f4c0230800e187cc40024080020b18bc0c802e3800003aff4f080089abac00006080edfb0023bc8048080022d87b0cc80180810523000224809008048a10065448088023bbc002c9522ec002a08001a301c6d8801808900a9000038803a,
  0x93bf7700001080283b90a000300ff900000c2a0d68000e0dc034008e3fe490003608ac24011408000430800161060e65001808001f3027ad4815e74377000ea0d096403a22acde800a2a4458402d4080565f019d7c80121f62a8008a0859275000294802a1123e00002073e5c002403721c000a080035907b84080020806ccb00475c8006080352d00061080280801127010620807213a30400300801a8907452c804e0835f9b000600805a080038b0052a4805a036f48001e0803bd100069c80a4230ad4002804eaa400560807a9b0008f8800408d33b1000030803e088557d000094804201cb10001808000b308000fb4fd4a1001e03dbac005e1fcf6800ec0fd45003000803a030023908094080025f036768849259220c00140821bc500026c800c0810b9b000e84800c0468a4004c058854005a080043f00582080320800e750100f4802a,
  0x897dc30000cc805402e3bc0048080040f15cbc4801e0821ca7000438803208408fb0003ac802208000bf08000c70212d100540813e8b000648802a15b2ec00c03eb8e400bc13e23c02522f5808000408003d705f3d080b60816baf0010f480120800e1d061360807008025b1075e4080ae02124c006c58518c002408019b101c7c4801808011fb008ae480660800445012168806c080ba5f00345080480253200024080009d6e1978803c94f7a000120800761004734803e0800eed009b0080280801b6b000e1080b40a0398002c050cb0001c0d369800080800bdd0019788028080014b08004ff00ff7901580806c5500141880cc5367b0002e112764000e19f238001008003e50239b8802c08030c7003220802a08002dd022c7c80520800665003b2880560809299000b848046480150001808d240001e0800ac102657480b40800d8b007e9c8066db1650001a1f4adc00181679e4001e,
  0x8014bd0c3ab080140806e2900d378807c080005308000ef180f9100960800a8b04fa64802a68c6d00018134820004a778264004c0805fd501c5e4801e081077d0001988038080086949bbc8803a0808ebd0003b48084059f4c00480d19c40062080085d0039f8814e0c8664006201bf8800a6080180710017c814c080016700b7d482b60802b4b0b068882c006b668001e2093a4007e080b2a9000490805e097aaa500000c802a036d8000200c824000a2759cdc005e0800335cd9a40802a13d01c0008080163d0385ac804c9c015c0012080009720f22080020820b5b00136c80e204c248004408030cb002630800a0801727004554802c0941f4100001c801c01c9bc001404d4a400ea8b9ff000121a72bc00dc0242dc032c0bb19d700000483000bb25c02280804bd90011fc80242d3c1400040800c9100e1fc802602ca70000608c59c004c,
  0x8353dd0006cc81ca0377b000a60803bb9008fc484520805d190020808082080009d10e3848020080aeb9000184801c2b97c4003009850f500002480020800053159e6080ac05fbc80030062ef800ea04fbcc00320b1b50002888e7e000384f6690005a16b14c0022763a88001201e9e4005a0800755409fe0801a8f9f540040080d6bd000204801e8c51d000ce08091510001fc805e08008bd0d51c8812e0805111024b3c802e08002336f1260801801cf50001a080916700044c803a08046d30011b8800208004ff00440c800a07cbf000720801feb00db84811c1d04c404626e1a90000a04e96c004808005290049bc800208001cd3e16f8803008026d50112288046080071f08de9481160802141057ad0806ccaa3a8001815c9380114081177f0001a0803c7aee68000a19077c006008000f1148b6c8072081843f0001b0803e08bdbc0022,
  0x8001eb6e751c81a408035dd05c79c800c082a5f900042c8008080017500f424800cbbf6cc0012080b579000758806c08414f7000110808249703400de080035f006db0801407bdb8000430e400009e02f714004e080002b080007f2bd6a9004005b6380044080052708a5e080300804e35001cc0801c080208903aba880200800125080017b018ad9000c0803be302b8b0801e02f80c00349967ec001403130400ba0804555000910823a080353b001874803628b230005a08000670800095a103bd04cc4196f4000c08002cf58ca3480184f296c00240805cd102328c802c7a1014000602f0b000280d87800086080075505c1bc8048080015d62d784802213cda0005603d144004608000b51d84b8807a0800851005c2c8010080017f04db8c80360593e8009616fa04001ac07dc8001808000e974b748802a0800d8105acd48028084c10f00042c80600807e430007bc80540811ef30009e48024,
  0x80016107938c8038081116d000d04801c0800713004b2480500836740006081b3850000d080a2080218500105480340803c350270cc8026086af0d000028801210c324003c81e03c0034080010f0cbd5480080800049080014b030f75004c029ea400da558c98010008002236db3788380c2ea18006aad028c00480803761001c8c806c6e1a2c001208039cd00607880603beed8001a1f9d84003c13153c000a0823377000bb880124d151c000608e51fb000048803c06e1f000380800e9501e820823807551000960800af3014094803eca6778002a20b67c0042081656b001610802a0932371000014809a09ff78001208016b500491480969156d8004e3bc0f4012e4dff6000c0080025105b7e0822608005ad5c2e3c815c0803f7900048c8056157a50001608006470166d4800e4894e800b4080006702398080588a5c7000300801d7100ef1081fe,
  0x804e85004f38800804d2280022080794b0010ec80120a63b0005c072338001e0e51cc006a02eed800068c5be400362d9030001808012730020a080840796680026086291100002c802808002390235448014083a285000224803c080198107b8fc80ac02ccdc0134486d3c02da1a32c8004e19ca940126083ad8d0006c081140801d23064578801e0805761000d5c802caf8694006c477784006a080043f0184c882be080118300cc248008080a6f70006dc802a212618000a081de1900012c802c080493d01ea2480460800517bedd0080080800f95002b10800c080b2c3000148801e0725d4000609052ad000050802a080723b004c8480101f4724000e0801c8101ca0080060804cf30005d48186be406800100ff1c8014408000a701c8c081f453ac68008e0800ffb005ba4800ebbade0005a08000c70344848036146200011405e778018a,
  0x800527143a0080480800c830a203080020807c19013dcc80240248fc002e35029800d22d24e4002631e2a800c0080ed2f00033880040803cf7002d3080a20de594006c080031300ca74811a080002913fb008048080ab7300039083b4071d18041a081443500290480020800a8506e090808e02eb9c0122080047f006c10801e080dfa3004534807e0803a63036f88800c0800859049e208012080279b004024805a7cc47800220ac560700000c8032080dc7b000b2080040809ce3003bb88054080030584a3b0813206878400060800827001c808006030ffc00260800ffb072788802e080624b0200ac80420800269080031d007c39007a0897bd700002c808a08000d308000e9027ec1001821b0500054022e380006428c0c007208000830800167029de9011808046d5001c6881dc0858cf70000b080240804ac5000488800c080094900cf508030080043f00389080a808037ab06358080ba2529140276080048188f8a0805a41944401d2,
  0x805387000474806e0801d5301c4308004081ba1300139880420800b11004074809807ab9c000608175a30000b8802a0800eef01c4bc80ca0378000012082450b00074480480803aa50092948038bc75cc0042080187f112ca8823e1e4554020451717c014a0800593028440800e066b2c0018080b0cf00014c801c08001a5046f8c81740e588400e408001b7840d14810e080038b02607080c00801345015690804275d0bc002c66984400480803577000d3c8058081799f0004a4800835d2d400120827f1d0003e0802a080031314a334806c0802b130108dc801e102238003c080030506754080060803a67008f8c8010080380500ecf48014080e4c7000b2c802aa2d3d8006c045740002a04288c00a823e63c03d6080d2fd008a30809c09912e1000018808c080202d084be080be9755ac001a51c4f0001802aec0005208003e596558c800e081cc1b000e80803009b4ea30000208010,
  0x172afc002210a340001e39306c00240801a23085a6480186800ac005c361e74009403909c00064c5de0005608013c304685c800a0800821279de0803601b804005a2000400006080044f0ac74c805c083594000a4ae6c8001208000e304eb4c803608148d50000d8805639d6540018cd487c000402ea64007a08003e506428080cc080026502066880220e4bac00380a8ecc0202081b87700075080b008039a700095082a4080056501d088849a63371c004c081b8750001d4802408002bd052a948002598bb000100801ec10c3c908042877a04001e08000d3080010d12ccf10006080009508000fb028f150008080118307daa480ae0867b17000068801c0800c6174e6e0801219fcec0020080030508006790087150066077710004e413f5c00040806a9301ebac804e1c3350012c4cc5a8004402acb0003604d3e4001208059e9000d00803a,
  0xee54800080805d130003088088143b080086ba3eec00f62546f00010080006d139a7080300800283afca708188080041b06cac0809a24ddac001e495f300018080002b08001e75d8ee1001408000c115174880e208074b100054c8026080ddf50010d883820808c9f001dc4813e01ed0800a2198e9400620801b6b008720800c084f0730002f88034080003d0a7d60805a03231c008c065dac0078b28a64001c080298f00c9cc809e080040900c1f0804203b0e4005a081b9d7000088802808030cb0005b88068084a843000058802e08003df01770c8056080792b0003708028089d00002c080561500029881260800acf01004c80041de074007e08001f30800551017e39004aba691c00841b9e8400240807895001f5480ea151e20001c5f6f5801e00800f0d36a45880740802615072140806608726c053405b37c000a08151a9002da88042051ad4001a08012df01bdc0801e,
  0x29d9c00620801a4d000ae8806008004d5076118802808003d10069a8800608247ff000d5c807a938f3801140800e71005bd080780800eb707bb00802a08009f7064294807c0800aa9095cac802401be7c00981835740208a0fe6c00b0080005304e10480703c32dc00860801529005da080548fbec80054080037300689080ee0800b3f2e1c4c82840cadec000a3cfdf8000e08116950023ec804c080004708000e30422f5002602bd380030081e4c100020880640829b0000c08008e1005ef880300b5608001e034b0c001208003770269e880240800641003210805402251801e208009ef3ef774846008f6c4000e0807b3b004798803c08daf0000a07ce3c00740ea86c003c05134c002a0802ccb0a092880640802fa5001b00802008016bd0109408072034ab4005e08188290002a0800208022db00322c8010080085f003da48126065670001402bec80010,
  0x8023630200d08030080003d080015d059d91005c052918008e0823bab0007d48008080091d001e14803a8f7948007a02687c00649d2f9c0020100bd400160802c87040b3080bacb0a0c016a08021d70096b88114080036d309040800a85a2ec003208000e3080041b019329001e08107e70000ec803408004550f7314805c13e8e400ca080028700da5880300804723001758800608027c10042e4803c145d94028208001e7032af0821c0802ea50008e8802ac0573c0008030a3400040800c31023664807808cb27900002480b008000f108001d3010bbd007c04a72400621a204000a25d3bd4007818e7bc00c408002e300a35c80c20800757004a808054a178c8006438c4f0002a08008c30365c4804e0813b110002a080980806929001630805808001150800493018fc100200801aad079400828c0803055014778804470b7a002c819fcb0008408018d91bd81880720808333001d7c802ab03b5000d2,
  0x96f640000a05c63400f808003730800493007845000a0804e1700cb88800652670400240beadc002608018b30b868880780b0a8800a001cf6800b05c4fe8001c080026b052d408006080154300e10c805c0930f6d000014801e5bcfc000465c970c011a09258002fa61fb240456084d15f00006080120538740062080107b01079880348a46b000200806e17009610800608b46d3000064801808035dd0368d4802e0217c800320800b650d294c800c32ce9c003c1ef55c000c0d9d74005808001b700a68c815c0801b25003da480440806be10013cc801e0b0080000c080040f0a7d288028080095f002b988086080159b000b3c8030085876b00004480fa080050300b178803012eb98024615861c02540800f311ed664802a08528dd000050801805ad60004c08001511d2c988050055d9802c41a97200054080042501e7d880340800347b500508060,
  0x1e6c8400a4972c5c004e0515c8003a0800b47005e7480120800fd906e8e0800c08006adc49a288030082ef3d0003a8802a0800c9500288c801e13de680008080065b1952688022080014b605514800c23637c00540801e3d007af480780806c050003b48014aa278400d8080fe09000274804e08005bf01e6a080420811d110001b481c60803929006ab085100a03b0005c0815a0f003368803a0803103011fdc80fc0c194400504979740028080045d0040ec80780800f670393b4804433d39c00160800a610054d880a2286a94004438ce6c006c0800b5703535c8006080011501c768807208032b702a49480247ef5fc00a00800d7952b93c803266aa980004070950000c50de58001e04cf2c000e143780007e08000b36c7e4c805a0c643001842cc5f801583383c8011a08009232b5c0481b40800cb5001dc4813a01f4d8001231151c0012,
  0x8a980100003480361b8248005e08a5b6500006c802638ba80004808058ff0038f080882296200066114d74002c080b3e100013c80b45750240210080570b02bcfc80b40801b4701940c8024083dce500005c800419604400bc0bed5c0066080146f244288800a080019108002a100e0dd004444a91c000c080037305c444802e021c4800900800b931beb6880060d46dc001a08047a501dbe880427e5dc4009a036cf0012016a7f00132122ae4002c0ec87c03cc080015b06155c804c555744000e0800a6365d0f8800608b9ac002808001d3287b5c8062080419300a14880460800313010c44800c02711400124ac160000608cff4003009191d3000024803c08122f9000234805a08000ef01c608806e0bb86730000048042232c2802b8a727f80168b6b6b800360804229000e3c80100802dd30005f480247d157c001802a2dc0024,
  0x808639014f8883aa080151f056cd481ae080038b468138822408000e91cccf0804c08daa9100001881520801d21000a6c8012553bb0006c167f4800285dbc58005c083da1b0000508048b62700009408000df08002ef05449900020805d310023bc800a0801df5000e4080060800373015c9c80840dee7c001235ed88004208001250377c4c0500801567084a4c805e0801ebb015588802008e731100002880041fe36000320e478400c48dacd4057808174070002e4813e020cc8019c080013708002c501a6d1000e080631700289c80046237b40002080132d001b088052ac275c0002250100004009e580003809fb1d300001080ea0ac90c0046080277f00e4f08024862c38000e0804bb500a37c800a03d008005008001190100a8800a52a94c00020800ffd001180801808002e31e7390808201b21c00ba087f7f9000078806204841c006408006c50028d4847a03e3e80032,
  0xb533800120800a39bf972480360806c19001e48801e08010390829d4803c08024fb010ee48014023404013e82eec00028053bb0006cc82758000c080008b028c80803e5b1e3400e208034ff0006c080740803139000c28803a58ea74006008002e3010e6c80ea08009a901c050802460b118002c08002a501a99080420893c8b00002c80060571a00088080010102625080900801a21042e70803209e83400e408002ab06ea44825805fc7403b8080747b006c9c81e094be640024023d840032bce558004e081d8bb00040c80060800b5d00257080046d00c8001e0248ac004a080201d0006f8801008075f50002b880560aff0c0012081a02f0000f88010030f18002a10ff2c002c03d3ac001833100c0042080296500a6d880400804d41000f1880480804819000528802a05d9cc000c09156c009e0801537005150800c1a71280058,
  0x8011d1000e648008080599900716c8046080000b485a008020080a4ff00044080221d35140018080032b0f4d64801a0816c490001d880640800d2b17ca3080b402c47800b4080004f08001c903e281002c08151cd00044880c0110318001010498800080817fa500047880340808c47000c3080a2080004f4389e481c40803c5b003a6c829e0845f4d00046883b633650c004c08044a1005424802acd64d00008080d811000460800c08012710b3138804e07984c0016080008921b1c0800698ceec00b60a98f800160371ac001a0800397065438808e2605d4005407548c000608001a508f688805008000890795b88274445650001a6bd0ec0010347484000e1096600058081ebcb00009080088b8b2000129367c404988048e4010817260c005208094e70104288012318a8c000208030fd004f10809a080007104121480960803f0b0003f080c2160b140052,
  0x6a1590008808000ef0465c0819a10795401b60800c731c3c60806008286e10003e080fa6c21e4011008004d50781f4804e0a6a50000a080c56f0001448014080613900485c820a08273f50000a0808a080028101cccc81181c79f4004808032c900db2480660802fd1015840800808000890800469088db100340acae80066100001308000b57a3275012c0a1a3fd00000c80600800133011e2c8168080002b08000470cbf35001e06d218000c80f9400098061e50001202ff1400160dd340002c085751100005880040805e270016e080560804c1b000874801e155a38000408001850ae87080260803ec50292ac805208007d302a78080440814e7300066884ae08016f70101048248080ecad000fd4801c03717c00080e3384002a4e0a7000180800281cfd4c0801e6c2eb4002e0800481523578806e1663cc009a967fc80042081bfa1000384802c0802615000b6c80ae0800a6f004be0809a080e90b000fcc8048,
  0x800293080035f014dc1003608000c5041d9c801a025120000c08005cf007c188016080075107ae14800808108950005d4801e0853431000070810e069e2c00341577c4013e08034970008108032a1bbdc001c02bb9c0078081636d00030c800208070a5000380807008009d90c85208044655448000c94f400001203db8c001e021b20006623ad04003608012b9002848800c08010f304d530803601e124001e343468001232c17c005a08009232db15080d0080043f01ac70811a0800a81368e44801e9864c000020c14bad000004807814617c004e08031910130d080640801d750085f882e20f7a94019e04dc5802eeb5d3c400320ef1e8002408003471ba7608054084b72d0000e880420b9ce4000c69d60c002e08003d7042240800e0cc1e21000004800603a948002e4bba9c00ea08c1f2d000018803c08000d3047730801e080875b00d2e48032,
  0x93f9bd00000c808c081300f001844800a81a4880096080002f162234804a080066500fae8803aa2b6c4015c08001f3ad1504804a08004691aef8880061e0fa4003c8da79c000c0804e3703ae1c8090080026b014abc8028019dc4007204d748000c1fc9800090080007108001b10f3d2105ea08001fd0075148078039b3c001035d00c001e08006831425c0803015e2200048080611b012a5080123377c4007e0579f00002080045d059e0c814a08026ad0013d8801c0800617185160803e025ef4008e01c6f8002615449c005811868c003c08000fb014394800601b7c8004a346874000a0cd620003203431c000a0996139000018800e06d4ec000a2e0de8001e3c16ec000808df8830000648040893afc00080833c010001dc80ba995ff8004214faa400a626c6b8026a057f54006008021a10050348402,
  0x80871f0103f880062fa4d4004a08059f3005608803a0d85f4000823816c00240457e400ee20f340004e0801e49000b7c823c0bbf3c002816035c0008020ecc001c4488b4000c0800e35001a048138080b9cb003a4480ba0fe47801c40800f7f1224108046148a34001815c1bc000e0806511000338803c0800b99007fc080e2c3a28400a4080bb6d000a1c80789c55dc002e0800107db48a8802c080391d0006d0800c08005a700be28808e4f59b4001409fcec00280e91fc0024081198d00108c80560801cb5048c7083e40800641136258808408011d701d320803408029d70846d88012ab012c008a180001d0a230080148e640800160800abd005cc4800c09ed9c00e4080047f00435c815602aae001343f1e38000c0828b17000da0809a146a2400380c5b3b300000480400800f6b016af48024083614500033c813408698e70000bc804c,
  0x807a2d0003e480080823de500008c8066088962100004080d80801d710195d081380801d2100cda0800a08014b100201c80a4520f4c002e0228a8001e080092f008cdc80020805da30016888030080017f796828801208199f300074c80d80806d61000ac4808808077b30195b4801e085518f000348821e105a6c004802fb240064080351d01e2ac800ed41a58006608003057688ec80340802f090130d480980d27640022185a30005a080aa95000264807a95085800360804e35013bf480be080006d0800161028d410012d7e62c00560802405000a9080641ab5d800420251640056083c5a10000c88726080110b007c24800a08324cb0008e88110097738000a08006834e60cc800c081792d0000cc80300801ad500264c801a08073e700026880a065c448002008002933a8478800a080006708008cb0223bd0012a584000050080150b04ec20802805961000360805aa10018cc80262cab7800b808000d302caa8c030,
  0x800b9b005f908034080321d0009d881880801aad001148825601ba4400320884c31000028801e54a894001608000ad08000c503d5c1008004d6c00018080114702f8708022085331500006c80560800175019a2080400813205003c60805408007e10734b8800c319aa0007e0802b6f00236480680800b8900276481a208001250cedf083680838845000080800a0fc2dc0012081810d0001088006080006b08005f3039a15003e84ea4000280801273001770805c08044bf002d588064084f355000270800808058ab028d2080120802395002adc821c06234400160800fef0741a8806e080cd25000244801c080015d018d2c80200859fe10002bc805a080395b000550801601e4a4000c08015bb000f248062082b019000308816606c4440066085088b0000308014080004308001a51046990052082bd7d0000fc810e0bf9e804c4090404d0000408058dbab900006028314001a05a3500064080062f043f98805408002d726f6a08036080041900e6ac812c,
  0x8149b1000128803408003c708550080800801a210b0c00800a023f7c001408000efc3583c80880801a03000fcc81644132e401a4080230b0283b4819001ceb400080800b3f00653c80825d2e50005a2f9de4002608052c30142d080580bebc0015e081101500059c800a84d350000608002a1075f24800e054698002a0b839400300818e450002cc800608063eb011108807c0803a15000e708020087ba3700019080520804445002ed4804e228b70026a0a8c1c300000c80d40808c9900094c8096085e56d00002881ec052190013608001af03aeb480f20800c6d1c5dc080940800527030378800c08000a308000b303078100e00805c4b019040812c080035b029e48802408006a12e47e0803a0807115000264801e080033d02cdf0805605a854002e0802c23005808804214b28400620806fbf0102a0806048b2600076080045504c35c80bc04c2d400a008008ad287d3c812e4bdc600016a946f400c2,
  0x800097017da8804a08000e908004690146b5003a080109139e13080540d78f80008530288003c6f8c8000520800b5709f654800808aa68f00004c80be78e370009e75bffc03ba02faa00486020b7c00340803e870003e4803008003d77f90ec804e080009d08002d7034cb10044080011b080016f0f6ff9000a027ad400140806f9b0003dc80240827283000f04802e2ea6580026061b2c00160800cb3011a30803008001b14b8cd08078080001108000256a50010098b39e30007808000bf080010f6212e1001c02539800240224a0008a2a618c002a08025bd005628801a59027c0034178d04016a08083570037b880c4057300006c0803e810015a881b808001c100a9788168029588001023c3b8000e2f725c0070080163301a87480c208018f50acb2882f20800b5115f7bc80062f5b18003c978a2000060802b9902079c80320801105000d7080660806a930018d480105cecec000e,
  0xa4ba000040a87380036229d34006e0805c1d002a1081a408337ff0000e8807e0cb0cc001208010fd2734788034149040009608333c10003b4801a080042d00f820800a08028bb0260ac81ce080eaad000150802a08000b303e67c808a080228502638880060a39c2300000c80c2080119b000d1880ee04338c002c08529d500022c8018080023908003fd0272d500dc05dcfc00d408016db0adf5c82b6080201d014c288096080139d11df248026080405d026d1080160800aab0028d480180801997000f0c801a54ab800036080338300356c8004080013d01220480420619f8003e0810f510022c4805e1c21b00038080043f1a0fe0805208000fb2dd92c80d40801bef0059cc816e0801537075b488262080051b005f648032080069d00e6f0818a7384d40036047190001a08013bb0408ac801c5a19ec002467ebf4000e08008dd22d3c0805a04c78c001e080210d02105080420481240004080198107ff8c8006,
  0x8005bf022d94801816bdec006c13b7ec001208001b1018678804a05c3bc0060887854057a2730900048046fe0004e3d08fc003e02baa80054080abfd002fe0807808ab40d000070802a080892d008a5c8004080092303b25c800608025970b9c5880500861b4f0000c880a8094078018604fa5c002408013c300232c804008f814000e08005bf0030088016201bdc002c080d1770006d480e80299dc00120800577aab650802c0818377000478800a0801639002d6c800c05697c001808129c7000414800c0b61fc00b40807f3300047480fc0800407252d8c80aa08007372c4830810c080159709fdf8812c0804d2700078082d2687e24003408033d30006b4802c0870f4300002c80060800cf72dc7f0800408002c524733880540ab1e0004208012b91093ec80d808c9799000024810a0800b9900282880180802f6f000728803cbc3cf0007c080026908007c3007d5900d20ea96c007a,
  0x87ba5100002c810e08004bd0664e880d808017c900117882ee10000351c19ec837e08008a5032950801c0b2ea8004e57488400680801a1108840c80580856e6100012c803c0fcb3400121e84600020080158f067a2080540808015000ab8801c494100007e080016f080018d11f7550002060e00003a0800c9d0a8684800608003e5006d8080540811359000318801410000c50b771080402bf530000601b534006008011ef10367480b4044fdc001e08001750617408042080dc9d004ac4804808001af01be1c806669bbe0004e093010900000c80300803c17008cdc800c08513400500804021001ea4800a08000b5024678802a08006ad32c91c809e080025f00f5f880d2c1bdb4012008001f703f37c802808002773947ac800c080061f6252248002080067900bb48806a08022090017ac802a4c91700024080387d0175c88056080017bbc3e6c823ed64760009203d244001c080095f02efd4800607d9e8002a,
  0x8085a30005a0804a01a4c4009c08020630459ac8034a92ec4002a08001f702d0d8801e08047cb00f86480380816da70003d4800a0801733006798806808013690598d8806a4d1c3c04740400ec017608026290063a081186d599000b00801393078eb080ea16550c004013b144000e080109d093220803c08000b308001b7039309008a09f3f4b00001480cc551ef4001208009c7001b38800a08001f705109c802008013eb0373b4803a029d30009e081a30f00049c8004080015b0aaea4802408008e10787bc8102121440019e18ce340156090e49d00004881be0809bc035220569800123a1f1c00540802f41004c8c802a08190970008b8800e080132d00c22c8024567a940064ad829c001e08883000c21ca074000608024dd0d59e08004c58788003c04d9a0005627494c00100802ff90005dc80020803be1000a30800a0800655004a1c801a04371800ea,
  0x800191099794800608013bb1fd120804208011c30030c480600811f63001324805a0800a390158d88018dbb918005e080026b080028301041d00ae08004491d4f6081920839db700024c822208095bd001d88802c08015c50057a0806402b7880008082ce450000588024058a800006080078d006c7c80040800af3a80ef4801e08005f3003ab0807aa16954000a0e0358002c0a7450001e08002410aac848060080094907682c80820808293011850803c0800ae7014a788138a63c9800265e5fc400de21e1a0066008016e500722080d00800f9524c180804e026d540036989f580042038ff400200804ffd00191c8058309fe4002a01e3300030080033b202fb0806e4743ac005a611fc0003a080399500077480021ed22800040815901000840802667f79c003008003ad0450c48028563b140032080315d0006e0804608001612e5d74802a08016eb0b4600800c08044f90027a88024,
  0x80107301013480081d707c000408004e126c9dc803608000ad696c00800c153678002a085c12900024c800608010e704bfd880240808687000fc080420804fd9001d4c80840805e310144fc801e080157d14d07880480800c9d0029888044080065500472080640822d6b000c18802a080214f00a5fc80083342ec002e08000297eebc8800207ba84000c080883700052c802801bd2c003208012fd0079588190080085d03dfc8809808001850e0f0880400801a7b004b488042080191500239484a615cf08016c115f50000c0800089a47e28806e8b757c000a5db358005a0a521c00e60801181001888800408050ed00150080420a2c9c002c44828c0010080010d030174800c098fec900000c801a62d638003414e0b0001808006f700c960804208108eb00012c800e08000a708000c1018581007e6589fc00cc63db4400360801a510095808034080002519d3b880445bfeb0003602126c003c,
  0x71e104000808008bd005474807c03110400560fb81000b842d5c0000e082207b0000c4805e08085f90078d8803c080141b0146d080c8460420001c08000ad09d5a8800c08ad9270000308048080002b0bdc0081020368c4049a0390f800ae08001a51ee91480300c3b3ad00000480100382a4009c31af1c009083cc9400240800b29001f1480320806b3901b4a880280801d09010ed880804f97f800c0080015b0274b880282e5d98004426f9c0008408016db000f08803608036e300569c80100801b4714369480061da7e0004806f6f0001e080008b080009501d19d00560283a80028080833500295880480806fbb0163c8804408068030040c080060323b400400272640050408574004c0800c950034a4800813e57400a208015bb03ef78865408012b3055c00816e0808dcb0009ec815c080066500311c807008003b9015a2c802608023510070c0805415f358000a,
  0x3d08000d40799e8003605dba400102f4c6c0012a0924800665e7a2400802c1eb4000c075af4006c944924001c08001cf0345e481ca080011b12cc208204080017b0800469021e4901e00b11c27000008822e082cac50001fc8012d02c58000a08003fb5114f4810809d5b400060fe44800180806c9700c348807202c8ec0078080187f10aba48098113474005a02c9c0001c083276b00010880cc08004d5004b90800208012b908b97c807c4799f401620814e090001508014019c28001243e52c000408095f900858c801a08005030034a8801c04cb90003c0811f750000d880ea0dabbc0060080071f01d28c803808006fd00228480c60800ae50044d884e04b8cc8000a0f927c00120800083513f3080140a2c9b1000008800a58878c004a08001c908001d301dc21002a0803eef00249481cc0800377033d8c80380800493374efc8018053ecc0058,
  0x1b3e8000460800fef000dec87462f5af8000a08000b3115b0c800808c2b970000348066081919b00192880488d7708003a2734a4000808021dd000ebc809c02ee3400461dd420002c0825e11000098807e024a4c000a0815a99000468804408111df000250801e08102f50059a4800c038a14005808001a5aed14c801e08001f30324f080480800cb50013208026080be9f001cc4800c0bd5065000004803c232714003a08000ef0c02d0802a0829afd0009cc81aa085609300007880f2080f23b00040c805208c83a1000060801a0333740066080001710cae0800a08001f700b2bc878608005030800773005341000c080b7cb00700880260210c40072080023305522880480805975000808801202d6340024080564b000914800402c10c001a0ccf40003401984800780800049056478803e1e151400060994539000020804c0810751002478800e0540bc00420800493003c08806c080044f003dd08028,
  0x2fbd40078080c85700594c80080bbbb07000004805e5cc928002a01ec540012775050006c0f223800b647fbdc0066020d4000040426d80068080067f0553188094350ac0004a0803dc100e83480ba91cf5800b8081390d0025c880ae06e6dc002a08005ad04e5e8813496295001960801c4f1c7a5483aa081f501000110802a02bff400120800e8f016c78802823ec08001a061b7c00460806343001578802408116410008a0801a185254001e080536301de70805401e158000441dcc0000e1fe0ec00765296080080080a4f30090c8800a0800b15188e8c80c008003e5006a2c800e18b3a8000a0800a6346be04805a080050914454080061fd394007a0800c830262c0804c09b4a800fc043cb0008a08021b500351c80c03b3274006608015d70556b08084080244d0862c8802c08040f9000bf080060c91340072,
  0x309fc000c0804d0f0004748036a2b1f00006127adc008014f594014a08103910002f0801e099925300001c8018080263b00a2d4801008229670004a480360803413000798803c0800527016ce0c0300800d81036d80808a04e39c001808000351a1504800208c4c800b40802ec1035d70803a0802ddf00294c807e10a1600002080033b99d07c8040081044500230480ba0802ff500061880366eac9c028a033a48002408003970136a0835a08003fd080041b00df1d028608002a547f8208032a5aaec003008d1831000074800a021618003c548af0000614b4f4003c0a5f6c000c08001d313cf2c803009087c000e08109d5000a588016080003b092e5c8044054b6c002e080006d08001750520c900f20803db500044c80400c206400680801d7504cffc8034080080513ee1c828208000c14001e881e81bed3800f0c947a803000800d3f3d1128805a08018d700586c805473246c001c,
  0x80bd7100573080aa42b0bc003c080320904cc848004019a7c00120827431000828801a08000ef08000fb049cad00900f4edc001608017b30c7608800e0800bb709dfc4807e2a6040047a2f86040288084dced00019480160471300012845a840014085256d00002c804c1b1e54004e6adaf0003c097398300001880384804a80040081c201000288806c080009708001a53637b100485b0740002a080cc1900048c80440801931000914803c080283f078ff480a004e744004ec837f0003008008150033f080ae08000670b41d48008ba430c001e1ce9b800a81366880048031b28003a06b5a400500800eb1060e5482e83195140268,
]

theorem S0 : RSFrame.seg 52065449000000 52065449997484 0x410400000110500114000114100000414410014410104104000044150155510455544554555504155544555155555455554555555105145455555555555555155155115555155555515555555555545555155515145555554555555554545555545515555554555555555545555144554555555154555555555555154155555555554555555155555555555155545555555555155145555555555555155545545555555555555155155555515545555154455145555555555555115555555555155505555555555155145515155555555555515545555555545555545555555155545555155555155545555555555155555555555555555555555155155555555515555555515555545555545545555555555545555555555555555555515555555551155515555555555545555555555155555555555555555555555555555555555555555545555155555555555555555555554555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065448991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52065449000000 52065450000000 52065449997484 0x410400000110500114000114100000414410014410104104000044150155510455544554555504155544555155555455554555555105145455555555555555155155115555155555515555555555545555155515145555554555555554545555545515555554555555555545555144554555555154555555555555154155555555554555555155555555555155545555555555155145555555555555155545545555555555555155155555515545555154455145555555555555115555555555155505555555555155145515155555555555515545555555545555545555555155545555155555155545555555555155555555555555555555555155155555555515555555515555545555545545555555555545555555555555555555515555555551155515555555555545555555555155555555555555555555555555555555555555555545555155555555555555555555554555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065449 * 1000000 ≤ n → n < 52065450 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065449000000 52065448991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065449 <= b) (hhi : b < 52065450) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065449 52065450 RSData.cov b hb hlo hhi
