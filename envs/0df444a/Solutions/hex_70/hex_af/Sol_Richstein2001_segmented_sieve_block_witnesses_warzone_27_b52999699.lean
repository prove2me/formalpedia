-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999699
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:17.377306+00:00
-- url     : https://prove2.me/submissions/21285098-2cb2-429e-bc9a-2ea71c358854

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999699. Every even n in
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
  0x8030df002a2480860343a8013e0800397114a0481f208000fb08001c9010f79001008001bb0600d8802c0955c1d000010803408004cf1a0ec880360801c3d00444c800e687a00005208000ef02727c805c0801445007c1c80d208000e508003a105ed01001608023ef00690c803813e944002808002ef01f734803001e27c000e0803a13005008802e08006551d616c80a296214800c808002e30217788034080224f0a020080020803b5f001a1484d8020f040438082d6a300009c810e204b40002408002c5172668800201a0bc001e0805a95024148800c08003e5007d608022226ca4003e080283d00e92080a2080041b00a52c803a01a38800260817d0b0000ec802a5ce298000c02d17000280800b57003ae0801208003b90800425010555002008078dd000a94802e08001850277208032080169f02cbac80100809d15001314801a08030910138f88054080078b816680803666d93c001e0802717000d28807006a338005c080615b0145c095e4,
  0x1c8e44000a3c2e800048080025f0225f080f002895000501f9c1000400800089080009d01c5910084080006508004b1045b29002c0821b09000850802244e524006e0a70e8f0000108112080017b1c026c808a44d4c800861e22ac004c14445c0068079454003c083334f0000948006080018d080085300bcc1002a1dbdcc00fa6c54d8009c080395b0054c083260cd40cb00000482260802e6f01f1e8807808107db0001988044080015b08001990737b1000c69590800d80800e4b0089f8800a05b64400b608aee650000588066080017b01159c802e0800335016440800201f45c001c29d4d4011a08000d308000e9035671001e320f34000c15c9cc003808001a5025904808408008512f2d9c802a438c1000300800551818e10806608021b5089704801204cca00084735e98003c04b2e000f6080b21f00079480460803f7902c268810e08175d500155480e4081715f00255c80d4022a740184,
  0x717f7c02b673b49800a208011f5006c9c8038086dddb00008c809008060df011f3c801e2630c800040801f6701e6c0804a0ab934000c024f8c00a608006f103a27880080462e8000cc96260001e02cfec005e081da2300073880f00801f01009348801a0802d0706d7a480ac01d55c026a080002508c2f8830601e59400242f4c84007a096e2000105cb6800038080433900b7b081c0037d10005003ccb0004cd0291800140c05f00016080136d004074802c080026b007da4804208007799cf3388018039f38024008051470007a880b20800f2900d08c800e08002570dfac8801c7434c000200803173046a8080a608022250008f4803e08008f50079b880221a913c0024022434000c080266f05433c804824009c0068061204045a08008bf02130082900800de52cd920803c080009708000e52d5e49008425e4a00058023f70000e,
  0x35333c009a7e45d8000689d87c003804d12c0078083e1c700020c8154502bb403240fa68c02e83f894c004808009a302361c809e4e48700012080101f00d4bc803c083cd910002e4809607d07800349468c00050080359900c7a0803c080642b004ca8801064e228000c080006d07b9308030d2c450001a07396c001c0952740138080038b00bf1c80e00801e25006a1c80ea080006d08001910abaa100a6080b6b300105c816e08004c700d2a8803873a25800281896d8003c100002b2a1d40c03c08399f100016880440801025162940805a08004cd2f86b4802a01e2f8001673794c0026080032b026d40805a080a17d0011e4802a03402800fc0beac00172056c94000604d670001e09270c003618e478000ece05c400220800bcb00ce28801408004d500902082bc080001710a418802a082a7b70000e4815008505c00f8,
  0xfc89c00400fc324002a08036590027f080140814cff000548801c05e3b00030066b700086063454004c080008b049b248018bfb1dc00307553ac00fc0816ee300114c80a408002e703f9f48022168ee8002a02e5240026081056b000158801c0800427021660801808080d70041108006080991f00d32c800c0804445018bc48042080024173fb48809c5cae10000e07aa4c00180c5f0c002e08008e10f5a48805408000292b50008074080095502cac881ba080149901604481a40b133c017c07acec02d4702fe4009e0800acf002d808012090537d000014800c081f65700020c80161ee958007e5b3ca40030080232f03f06c8002bdae98006c087b6890000e0802808024670032d080200800161080026504d3510066080321d03c40c8016080671f00c2e8802c0806bbd01fa0080781b18d000824a04e40066080076d2916c0800808061930039b080220b74a40128,
  0x80189b00eb24802e397dd0008605912c0006afc91802c80806c6500b1d882ea268d2c008e05e998005008052bb0005c880a80479f800de080004f07be6c800408108d900045c806808079af000a848016080476f0025f8802a27f474009201a5300010080094f9632108038080386f0029e0804008000830269a08050021500001e0c1be2f000004803a080ae050050d08008643fc0006c0b9788000608fa0cf00002c80360803605001ff0806408006fd11a5e8801e08007372c2f5c805008059ed001bac802819a09400c2080280703d058801c0802737014dc0804e0805d5500654c847008000e331b5fc802e14d9a80512080214103dd2c802e081f9630012d880300800b5d00bbc88078d676280014458950002408006070ce2b88016080bdcd0016bc800c08a3483000084801208016f9094d4080080807187005ef0800623c6cc0024080158f00238c800c29248c005a080763d0004908006,
  0x207bc00e2c267d8000ebe24b4005a43c888001008013930451f8812c08042e300e73081c402b9a804060ab66c000e07b220007e0a5e9c00340800833023f048024080026b28a5d480060803cf1000fa880380ac418001214acf400423d2c10005a8e91a4013608023a700165080e003bdb000040800eb1003d98802a3d848c001e01ff08000e0672a40016d4f2b0013a7ebe1c001221cfe800c613c9dc00700805435000fcc8008080060735c0b48016080019908001eb08ab7100260800233020ef48168080007f2c93cc851c568acc0010080fd850000fc804208003fb0056b8803008ac38d000018802a080011b080033d01f195004a44b7f00012080811d006124802e0800827008730802c080351d0059488064080035bb5cd10812c08000fb095b6880242efbf0001e080692900b28c80d80477e4001a080011519f0f080480900a0002a,
  0x800347037398806c048b10003808b1b2700008080ba0802e1f02ddfc81ae080003b2346f081161563f4023ec773e8015c0800c8300663080360807f3d00063c80300a2051300000c8020239b7c00240801a23015a7c80ae081523b000220805a0891c8d00004c801808001f365215c805a040fa800240800c9d0188c08036080f56b0000f4800a086ce390000c080540805aef022578809808009a31f81b8807e089023f00010481ea3e49780080080095faf415880a60802e2500ba6c823a08000bf01606880c622beac03480802fcf0023f48038368e3c00542efa8400468955d80044080078b0e5d30803c2c2bf800360802eb7005284803644bfc0000608ff7400420801ee3079f90800a0801039019e24800e08015112aba808022206c0400c2b12d8800be023a84019811790c000e2fe0f00022117d8c00180800cc712d32c80261b4c700018b074000012,
  0x281b5c0030150da4005c08178ed0000c480460801b050ccca8806c0941307000030806630c0e40126080a331009648800e081d2fd0009f480ca0802dc500f8888032080058104c724800a1d8ef001620804eb5000f6c82ae0803cf7008b9081fc08017d50181f88008080089b0023c8808e080038b2f742c800608004e1002dc0831808003d13531308062096b50500001c80101a957400780800cb5008f1c80080517940028080023b020f7c80020800de50476c88030080983b000298806408005570d1f70803e07bd6400240804e1d010324802a080303b001438804e04135c002a8a3bc800ee01c41c010e08000b3082f50829606b89400602c878400060803a4b000c68801c230400005a089e4400300806a7b00218480a2080041b026268813e0b9424011012e9fc0012080003b4c8128801c0822c75000090802c080861700965880b40800e4b002cf0800c080021d016b588076021c9c0012,
  0x80035f0762cc80501744fc004608005c9014b808032080aca900154c801c08000ef1ca0f4804808139bd000f9c801e08005db004f68801202f37c000c09396c008a7339c80030082662f00007881d659e96c02a60c7c3000342c78880012d6fd7c001a08279b5000430804c4b9fd80012080006b03db54807208007ed012030800231583c004604818000300800ed500dfe080021b3a4c005a08004813dce2880720825dcf0000ac80fa08166c1000210807808005d5224820802008016f70600e0800a08021d7006f5480206a129404ae080019900d6b082de179d3402b80800161010cac800460d3ec0008080164f002aec8012080dae70070a88004081188d0006c0802408017f505c328801408000ef080018504ca9100180801c99052160803008024f70098c0804c080112d008b08806005431800081f21e8001e1da1c40016080062b02f7f08054080396b0007388056062bfc0028,
  0x80055700484882d60801997000e1c808aae49380402081626b0005c4801a083cb150000e0801202860c0042080871d009418802a0cfea400700804a2300063c803e081dbbd0006e88018cbf488001e0ca42750000048070080015dc58e2480cc03c18c00300805e2d000954803e1e2818006c08033a30013d0800c08007bb002cf88036081a869000184805e080170f09ec70803808003c704e940804608007d33efb8c800e0803901008a5880b4080491f00b5f0820a90900401e60836013000050803c080008959b7a880484458f8000a082640b0000e480440822f910012348018726b84000608cddf5000050803a080075700303c805a1b9c180042097d74f00000c804408068450016dc805812a9440032080238f02d4d8804008022ed0007c88038c6563801ce21797c025e0e8360000a022f2c008c08069bb007064802808002091065248002080025126b2e080280803c17010b308018080003d0937e0805a,
  0x8047dd00033c8068081a1cd00074c80060441b8004e0d768c006408001c992f58c805a03c27000380808821000560806608014cb00bd7485b80802bcd002a1480040800d852191ec8428050abc001c0800b03055d3480120801345007fb0800607fefc00ba02a3f000261560f4001068d96c007e0800871007c3880204d1788000a0f2d0c0030057e7c0008201a3c0046430f3800140d40b0000647171c001c08c42dd000024804e0800e570101d0805a08420d700003c800e09b6b7700002080180238100006080279b000694800408002bd0d85c4800e0cf700006a06f4ec0066270420002608083b900be0480220603f0004208005fb00423c8060049d4c00b035569c00fa33583800260bfa4c0010026d24009051cb7c0068129664008808002811c251c803e2605700028080098f0d5c0081d4,
  0xadb634000a399390002c080031d02b8e8804c080081561cda0839008058a3005a0080840239e8004e080013d025b8480200800083078e5c800a080166f037f38801403842000f601a4bc055cd0d4b4002a0800607063198803808000bf080046902a5c90054c03cb00030085c76d0000508018080df330032c08042cbaaac0058090316b0000548014080edfb00154c8016080045505bab8800e01ee44003627d7f000040800b1b0027a880260242d400e821c72c006602ebc0004e01a7b4005008001c1080040700c41d0028098a240024735cfc018c100010d062fc4844c1497dc00460816d59000270807e291594002608003f1047618814e0a33bf900000c804e080006508000f19975f1426408000e945e508805008008db00a048804c08002c5448890803602e95c002498f3ac0006080078b006e10800e0801c4f001f348024080597b0004dc801208055b10357f8802a020e6c0028,
  0x18fdd400069d6398000e13ff94004008001d300cdec80a8080217d006234805408518e90002c4802c12522400423c1a0802b008006ad006828802a08005d507f074801408020ed006424801c0814243000d2c802a06b820002c041fa8002408002e70d454081540800c83381d38800e0801aa70008cc802208045f700079880620801d990e85bc804009c8ac01200806f7d008574804801c53c0018b4a764002a7373a0000808033cb01165080cc080748900030880fc2a4a00006019294003102b2ba002ea08001e7013484803c029734000a8631c0003c08004450e4138804e08016390095ac800c080005908001150e4a5d0008080022d1cfe8c80a2d393c0000c08011fb0072c8801e01dd7400de051f500040080134f33cc908144080430f03a518807e08001af0895a4800c3d458c00500803383003cdc802808fbec001408004eb00d7b4805413303c0018,
  0x37e50004e08003f564805c83e29de5d0008c08281890001d88004078570003c0ec86800180801f0d008a78802008016e50078088040080025700622880022081cc00300800eed06b614802802b95c012888d9b401f06ea12c002a13e15002be080052700f1d48042020df0000801e160000c0d379800548dede0001e2bf6fc00c6080a3db002e78802414119000461072d4001e08021b3000ee880544b44a000ec1fc47800ea0bcc3fd000004813e5c1098001c08029d5000d80802408077d50001f88042080028308271c801e90d008002a0821bad00032480980bc05400040800c41008634803e55933001b0204670049808016b522fea0809c0841b7900006880f60d260400640805261014dfc804e083aa8003c0801b590070e080744d04f8001c0801a2d0132c080060805381012a8c805c080b38100193c801c,
  0x802581005a2c80600800d8500a8348094081755d00009c8024a273a40036180090000c351fd8001808013ed002928801e24f0e40036080943f005220803c0285a8000c0800065080006daf1c710020126e9000f056a71001e6025cb400a6080098900d158800601b42c00360800e35047520801a0b7f3400580205ec00b408002230800655011f05007a075da0029e0809a6100102c8072080067f002a00803808003a9ce0f90801208411af000074802208020a1009fa8802a0801511016df4805608100730001b8801202e1cc01d81049c403f6080230b0246788050080193100b948800401ca40001859fe50009808002930279a0803a080473901aed4801e0f3d50003c0804ded00037880f808c0780036080914f004a0c8022ae6cd8002008035bf032ac8801e081836d000974800408026ef003e4c8012021a5000124fa4840002081f7e1000218800c08072ef004c308030,
  0x2d7cd4000e080411504ae188010080d70b0059b8801a06a63400062557d8004008192290000a880061ef8ac00080801ca3022aa4800408005cf00615c80560815c8b0000b8806008078070005f8813c272d60003e1b0f04033608001cf0092c881840803c1f0012f0825427150801860818f4900013c809a05bbd80020080132703942880060803ae503a8f4803a552d38004808039230122288008701ab8004c08026b300345080080804b6d002600800a05b614001a92f228000a080004307a5ec802a08005e722bc30803008000c7090bd0804208467b900009c801a080007f184598801c5cdc00004808808570000f0800c0800fd10098e8805662e0f4001601f680000e080487901ba9c80ee7b2dd802d8080130d3944c884b44b56d000080807d39000ca0800a0801f91017664803803e254006408006490308348032039830001008012fd00ce70801208031ff000fe48020,
  0x8469090004808014181c1800040877b000240801d3f190d88816211316c00f808002810bb9cc808a116b40003c081e9bb000478803408024fb041820800801c550043e08096a9005bc480a6080033d08003ad021f4900800804c99003448820a096017d000014800c839414003c0857d4900004c800c17dae4005a2b9a38001208c32c001c0800bfb0ee674805a081a6e700016880188f3f28004e100ddc005a0803b1b041ad8804208d7513000084804808387c70001a48096056ce8002a08000e90cbe5c8074025e44004c080d8a100048c8008080022d0394e4801023ff04009c0f8f94003008189bf000e9480029de1e8004c0800377187950807a02f374012c080036da399b481a208010bb0b928081f20843c49000144802a080feb3004128811c04e7700154a43bc801760b1bbc000a1c4e3800b6c59fa4006408024bb003624808a0801a171cc020801e,
  0x265d000840805e21000448804618e43c006026c94c001e294780000c0804255001e1881920800cbb00858c80a888d25c01220800dd500169080e4167c6803b41c6b800010203e2000140206c800d2419fb4008a59cc800034056d7800601042f8002075d79800a0080064700c948802a0803f5900923480120836217000060800614ee3c001884c744001e080a2b30087d8801a039af400840800c61056cd4800c35f29400161dabe8000608004b16633fc801e080024b00672080b60a540c01900800af11194fc8012080008b157a70809e080077900864480ac089b5f300003c81ac26ea540136b87958008602884402ec01ed5c006805049400725a2380000c080061703b2b8803c08000f119f730c07003321000c00800b9b479a90809c080014b282eb88066080029505889c8002be44c80004,
  0x8132a10000fc803608011830060c0805c2ea2d803f608013c30011cc82520aee7bd000008801008001c1034d588024080021d10a5b080365e0494000208003f5023d20807c09289800140800b3f0629008036051e440082089789500003080fc08084f100412880b40800115046b90804e01effc0006c38448000e08002c5005d648070820e24000801b43c008e0801c2b0a82a080480800059080007105be91002a08a27e500006c8012080d0210003a8800cc5b8c0000808006bb002590800c022fe8001005e5d800aa08019a31c0f3480d00800527010c8c85b808058f900354c8008080010f1b301480ac5c6664005062293c006608471c70000408108087f92d000170803408009070027d8802008054910100588012d94d4c000c0800f43003a3c80a20800eb93b7218804c04b4b0008603821c0012080032905cfc080102146e0000608000530429cc80babcd36000b4082473d00007880d4,
  0x2c58f4006c16696c0028085788d0001a4802c08b0bc90000348024081bbf90004c4801c0809bb70059348074080de83000c5c828e666be000be3de87c02362a138800b28ecd0400da0801d4106aea0803a93480c00de795450006e087c44003a0805f77027de080203ca0a000b2080022302a984802c1b1ab400100802dd3003c54803616b648007a08020ab002e3c8144080561500644c80340341ac001408002572470848012081756d00012880340801a0503fc008048080010d0e8f5080a8080826f0005a0801808017f500db308284080109301f5288234028580006a0808dc5000b4c802c08670df0000c481600831b9500075c80cc0804f81000d44804801e834005c08db0c007e080c36500059880400804b4300130880960806e750003e48002bf65d8001235ee8c0058080003d08000d3dc13c541b82ccc5c0072393160003008055e7014980801608013eb00510c8054,
  0x80006d08943080380800c5f2bf66081860804be302ed9c80b40ad87c01183a63bc000e0a012000f401d0280230cfedc8011e3b4cfc018208122750003e8805e0800d131a8dac801a0802ff9013c188004bf37600036912234002c0800493008c8480c6084c5df00005080ee08004190d5f24800e0800a9fac12e880060801c2b0044bc80288f987400541211c4004e031e480014080008906d79080460818f050003fc80081bb65c0088162d8c007e08026ad03103880021de81c00b408000b3016a2480765d39f0019430708804f6082156300059480ec0800337005e24807808016ed05d85480760801ead000d68801e08018550419048194ccf424004c08000e907b6cc80f6186660003208000e50311e4801c0800a933a4f348032080011ba95620803a01f3ec00b608001b108006f700e141006c33a2e8002815f10800300806d4f000948800e10c004003c,
  0x2c9160008608060f5004bc481440e8a3c016c157074001408003fd007d6c801c03762c0012081494b0038108020081a6bf001630800cb30dc8000c0800427286e8080102dee200030080065589af00803807aa700022080010f080031d03227500721b0f480122080277701a2cc80ca081485b00051080da08031ed0011d4817804737c01585c88bc003408007ed0ef4cc8042080006704e750803e2fbaec000c06c6d402220804679041ca8810c080028d0f76e080e008086a7006620800608000b302f984802a5c38c0008e08016a9003d748030996f9c005a080224b006bd0817aa850f4008408000e9080014b01ad9d0026080080f00258881a8036bb801be5f1a1c00220802a8b0219d8813e0802773028794807a080052709bc9880300813553000208803408012cd06ee80802008033ad031f40801e03aff40024453cc4005a26f9f8000408000b308000d304410100541ba6080024,
  0x847fff0000b080ae71296c00220802fd10017d0800c080179f0f6ca8800e2be9ac003609949fb000010802808043c7000ae0806c080009d0413e8801808053db000378801a02489c001c0843e3700005480022299a8002a07779400b24247d0003604b1140054080157f003e7c8024bbdfc40038084d51f000244800a026f70003c0801ac900caf8800c0800f0b07128080661373ac02de53ad4804802a6cc8008e07f82400c00800e2f002ba480122f7108005a06bcdc003c081f80d00078c800208174eb0029a8805408006f101fca080640803b9f001ea880b4080089b02343080200804021000410800a080130d02853c804a081dd25000e0880183b036800160804c990009248032080b2690009888018188d580018081dd5f000c88800408000b3102ba080500951800106080076d3fcb64825407231c044e1875300050b9e37000120811cdb0002e48046,
  0x801b41086294800c08296dd000a0c80c408022bd00209481220800e27001798819e4d7d04000408001cf2cef44801e42f588005408079f7012ae080380800b9b008530800a0809a8b00455480aa081f1dd00008881c8083648015c08009ef006340801208002bd0e77fc8064be3e6c001808000e908004b1012bf500da080062301b130803408010bb00c13881580a9b15d000008800a08001af0d377c800606c1680032a7afc4003607ca480286086de790001ec80300821c4003c080025f00f804809c370e3c02f008001b100e1dc8070082ed1d000054805a08007cf04f908800c03f6c000260810ed9005224801e1e6f2800a6096abc00d8080485b00041480060800551004fb08014257d580072080045d016b8c804e19c628000c01af5000280800fa1004fe08014080024b0060f8804e21419c002e1000007100001385e0010068084f5250000b080780293c00150badee00192080080f003ebc84e6,
  0x52ad4001c08214ed00119480f2080fb1b00052084b0084b92500008080a2082cf5d0001348046080004f04a130800e0e66b4002ea5a278004ead0a54000608074fb000510800c159e8800181987f8000e08009f716ccb480545d4ad4005875c18c0062080467b0267b0800408023dd070cc8801208003a1009b64805a0801ff300d2f0802668e85c007c0a373400f80800427cf7ed480e40800e8f2e363481000800097080074502dcb5004228ce90001406d44800520431f4001a08003e500a27080040c2118008a053c64003009e9dc004212c5d000e009279ff000010800c08313150007a8813e080398b00190482ca35b83802380821265000078803608017d5004dac800e04405000341ba3c8003204831400580f5544005009267400ba38bdc0001c08011450225a8806c081b91f0000f0813e08066b501c2fc80662f45b8003e,
  0x8034d30481bc807808001bb03471c80ba1f7688005008016931583a880520816bfb000114800c080006705403c806e059a2000101b4a40000c080011b9275888038084c3e100003880481e5ac8003c0afff00028080486d02a4e0805408000b33e6bc88014020e7000ee05e92c002a09ba60008608797710000d48096080183b011e58842408037f303cba0806641e3440002802010006408002390e704880260820a890002bc81f82bb2fc0012196ca800c02a2e28018408022ed0019e0800813b910000c08065e3004108801616da54001208000e52cdd08803c080d6a500039080020807a7d0009648006080085105bea0800408040df0303d8806006ef28005a0800f250fa104806c956fac004201ae38008a0840c0f00006c80e60201b8006602ba5401320804357012c2881de4b79bc00240800ffb022a348036b913a80048080001f14b9c8803e,
  0x805ddd003ba08042d79f94000e08001bb009b80800c082d5e7000098804212893c000c080846100074c80160800e9b0028e080120801271003054803003a32c00480b394c003804ecf400340803be300120c805408009d90629f4808a09169110000188138110178064e4427f400060800c6d0029a0801409d0e8700000880180801bc51ef3588034080085334e720801808004a900d5908014133c5800101f70e8000e08032b3020494802e080006d1277d0804408021dd03d8588024080163d000ca0802408eed5d000028803008005570160e8801608103f9004bb480680778cc00046c5184002c63c04c001c0808023000dd4808c057c7400640800ad930ba24814c0a29ec004806145c0100080210d07a10c8638213cf4001003f894002408043f10081848014080017f02bb5c8006081437b000910802a084a111000184807e29f9c00082080164524c39c803612d890002a,
  0x801163143878804e633f44004608025bd06063080d2083a5ef0001a480369ef880001256e4f400020815fa70005d880100800283019578802608011a7044a8c802a08a61f9000028807c080098f001ce080141b11680046080b21f00042c8032094d155000038801c08000c55f09d082a6080017b00d1c482c60800409024ec880160800be900588c801e08005bf015c308024021b2800680a6819300000880a20323140096168068003c24a610006a08000711762a4803e080010d036d4080160815fd9000ad48050b869940004197c1c001a747f6800460800107080011918213d008008257b300013482640820cff00018480040800257006fe4802a08002f5007968802008045af000fb880b2240fcc0048503604001e08929800ce080384700040c81320840ab10003588150080048b003bd881da083270100011c80cc09682c00f04de12c0022072228002a0811d6500042c8060682374002a,
  0xade7ac00060803e33028c9880380817063000278805a0ee1cc0010750abc0026081a32d000868805a31ea4c000c08005090079f4807208043a9000538800a1a562c00800800151303cc480fa08003d102f61082d608001c1080077900e42500b00268b400240800a6308d7ac80360943f5100001081723550ec03f87ebe5401660802ec1027ff08002027f74000c0812095004714800c080cc430005a4800ad1f148001a08009d90f277480040800287017904803cb858ac000e354bc80016b7c30c000e0800985038b90804c0840def00025880180800a390a7a1880260806bbd00b1ec80100800b2300c69c80020c9ba8009a080217d0009848056080ffc70002a881ae08003fb0a422c800eabfaa000220bb8fc004208000a3421c0880aa04a39c00720800fa703a5e081ae0800611069a2c800cacea2c00e60800095080009d18c5e1005a0804b0703823484ae07e1b0002a080012500e22c8002,
  0xb096001b05303c0003c0f5d88000408002574161c0800e084c7c000621c90800ac080009d9d0bc0809008009ef00f7208006080004904860c800c03e4fc0092175198000a04f47c006e582d280034080010f080087100e881003008003590298e080020f583400820809ca3000ac88044080044915e53087d43eeb880084080052900b12080105b11c00012082cf7d000174809008002c503851480a80800551004f748008080127d0173fc800a08000e90cfb8880020348dc00222a09c00068080185527c530806634dfb4005208001c9837780807e080254f00060c800c03d2840086080064d004660805a08008dd00236c801c29aa140096080006b04924880120803a2b00102c80a406f6ac00a808073df00758c855c080658f00456c81daac572000325c45fc00780e431400340810e4700137480960801511028c08803e08013ff019ed480100802443014e8c80cc,
  0x533e8003c080109d0e64908054080024b01e5588018080aa6b0001c8803808000d30800175101169000a43545c004a13ea4000645cf688010203690c00120817879001e30802c0f023802220295e407e0080565f002b9c80040808cdd004d64802a0800fa7001338800c080924100df80801a080080f01c22c801e1f5850001808002c502dfe080100801e950011408020309f80003c0807225017228800a02ae04000c088c44f000024802a08001cd04b6a880440892b7f0001008070656d600080c60be0001c081d351000f788014080027702e54080040d1f580038277fb8006608011a10d5b3c803a55db38003608007bb01e5ac8024080033b099e1c805c09bb4c00b208002ef00949880a808008537bc19880980afe3801840be470027808607690001408082448be4017a0800287021e8880b008014a106a508802e194b8c004a0802abb000d88803a08003fb003ef48032,
  0x8b303900008480300800281012804800c79bb4c0026081862900163080ac083a3670002e8811a08074b1002e8c84f2080012503c3c0830c0343c800260bcfa4000c0800b4704be9c80520801583236ca080060803871012684803608072ef003df8802008055fd00fa1880b404298000060975109000014801c6dc61400320d4e880046ccefdc001438a4840054085484000a080003b0800071344bc900440822fb1000320800cd8e768003c080597b004990806008006558e27f0800a3b03dc0014080471700545c80060c9968003c2c82d0004e0800b890013dc801e080085f0079e880280802e37001db8824e080d3fd00022c80fa080162501654880f82ae2e8054416e660012e08004c109356c8018080431f00086c800a0801951019800800e138dcc003406444c00620801b4f0ea6b88034080307d0017708008089c50500004080182d1b700016039324000e20ea780010,
  0x80169301168880240803f5f0572a0835a08014b7001e84808a08349af0000788030080ad3f0002e88002080010f454e1c800a080015b03c1e08018081ca15001ad08068081396f0001a080480bc6b0005a08021a100394480304b857c002208000bf175b4880203ee208003c56f80000b40800ceb00f6c8800408000171e141080208c31b0006688867400481bb9a400b43a7e6c002e1563f0000816f2e000281005f00066080059f02c664808004f64c05a007595c01aa08005cf0c815080220802d7106441c801a372638004e088128300005c8030080014bbc6d448004bef7ac004a08047c300236080882e99500042080020b0076d480260be480004008018b3002a008062080092f01a6bc8004087118f000174800604b8e8000e081f1ab0006d4800a081a1e30003a88012085ce8d00006c800608a9b65000018800c01c4d0002c0808119000518806a08032ad0008ac8048,
  0xb8c50000e24c2ec00480611740046188a4800c608004ff02a8c4806211a7880058085218000601f95c003071f3dc006c08020e30d9e54803605e818006804163800060497d400420840e7700048880340803c5300252080c809ac423000010802a080e22d00065c804608007b50056d081041825a8047e080c56f0001bc8008087ddd300003480ba080284900b168818c080121d26b9f080f00803bd100f83080420800397015374803a3d83d8001a5d4f3c0024c865540004083553700063c801e0800727073d28800e0800329006164808e3174000080080a1ad000d008022080a3a50015b48066130770001e1223dc000e08676490000988016080364d00ce04803201d5d80028540fd8003e08003fb008744805821e88c004806b15400020801d99004688805ec9e3f4007e405540003c080136d023358837e08007e1005fac80d2,
  0x8044510004a4817c05434c00840815f7f002a14803a081348300019880b0180b6800ca08024d9000b04802a08001f7303e4084a64e0d3c002a08013d507ace080f4080a309006198812e05b0cc000a0800bdd020aa880260356bc002408059d100a6fc802808174d100009c803208001990a4080807209b5f9b00001c802808023b1000bac80024b72880004080074f009cc0810801c3b00024db25c8003c588ed0008a1a3dcc00c80803e57009bec80d0080023b03393c815e0fa550001c3f4a28000c02e86000a20805a9500519c801a080370700149880ae29d404010e0802975000cb0847422313800c408051d3004bc08036080132d00ab0c80424e8790002a081360700083480360802a97000f90803c085710d0000d8802c0800dd3003ec080220a5f89700000c803e69ba80005808000491b4c5082d80800313012ca0809406ec880038704398001e08005db029c14805e,
  0x53520002a08003ad02262c81d60bed60035401c4180184086d0f9000030824208003d70ba89c803c080268f006bbc801e08014590024b88040b6d55800300804b770005b88026129ecc00160c2b20007e08e7b33000024800c085ee400180764f40042085f10500025880c001db68006205062c0016080007f165b2880060840c2100009c801a0800a671bd6d8800a080263b000a2c800e08008db00b948805a1f06ac00160820651000348800c01c680002018824000f00e81e0009a080214905456482b8099954003608004690b64f08054080424300a5188366036684017a08000d3044b38804a0839ed700023c8036076118003c08057770022308066020224003008001c9038cb48010080163d00d55480565834c8001663b5d40026080006d07b700802a08000a70354ec80100800dbd4eb514803c081ab430000e4801a08006d318766080ae03d49c0004,
  0xbbc700238083f7670000c081f40808bfd00b69880dc08006650048608002080201d00450480722e7e2800c0080014b00b2e880640800751146130802602dc34003408372eb00021c80303f7734000209dd78002a14fb84005208004fd07bea08060cf71a0002a080009501eabc808404b95401040800397008dc4817208005fb0300d8842208002cf06cf1482dc07724c000a080010f016db8802c05543000161588bc003c08b0c9b00003c80020fed9800280804337020d188024314970000e080062b00fe8c802401b23c003c024ab40096092848002e0802d430005c4803c08002f506042c801a080395b000e608054036c38001e08002e7006bb4802234aa48005a0977f4009208000b30b7860803c06b258004c10437000a210a01c00b60a766000960801ab900a54c801e033f380010292818001802e8780024,
  0x823917000128800626e77400460800b89334050806608dde4f000054804409ed1e3000014803a0807d8f0043988048bad4e800d20812d7300030c801e02c0880044080ed070001f080a6164484009c080010108002a5061a95002603c4a0007c08014e7382c3880506795b8004c0964465000030808c08184df000608800407ac700056dd1df4000c02d71c003a0951d8000c08000170c3f00806e100006705a9c4802a8f8d9000962436d4011e1b304800ba0800b151f491c812c08013f9000b4c83a80802273033f54819eb337f00036151fec00a2746b20001446c058000a082f6350000b4803e036bf8001008943b10000188162080dfb5001104802610ef280018051f28005408209030004a080660803aa50063c4800408011ef0bbd04800e084234d0004f080960800d790011a48042082f28b00010080d608034f1002844805c08022030fb0cc802a044198000c,
  0x83edb3000568804e0d7dd4001c080007f161814802003de8c002208044a101b1e080240803db50068888002031d540010081193f00135c804235b1700050089390007806a960006c080149f0019a8802a01c504000608014d50057f8801608e5cc005608002e3010ab0801e0339ac009002996c001e0a6c78006c08000b514d020803a080280700d7c484289ada740052099018000e0ed0dc002a0800b15005d9880828fc6f400123a1ee000560a6de4002808125d700093c80f025ca94018c08001df52812c800e091a3c70000108028080000d7592408038085bcf100023080344b02e800020813a2d00010c801e0c2ba8000a1ee82c00080a887400420810ca3000e008042080086903556c8082080085301e4f8800e080f535000bb48018081ebc00940c0ef400320802c35038c20804e0831a810008cc816c0bc6dc04b2,
  0x8014cb0cc01c800c085f19b0000748150d97434005a0634c0009a5b464c0006a7b20000123a85c400542a4ee4002a08001fd0b06a0802408446800720809ba1007cd48036080228502d7c88036b4318c0012105018006c0830479000060801e08005bf4ca39480e6cf8ae8017808083ff006e5880e60800985012b8c800608008537a017080480e758001c8080013700d09082e001e210001406eff800e4085f4e5000040808a086c14f00008c803a0809c2b0058f8800c0800133ae78608012080a373000714805a0808bf70024a880140993613000020800c90e228003a08037f705d06c8018100d04009c08004091b606c80020800be10f4358803a08016c3000c0c807a0238c00058050a9002e8080116f3afec0813e080c8dd0099848044080118d004edc801001cd1c00cc080142101d1cc8038081e2c90002b4803a03de6003a809c2d000140500380018,
  0x8185f50011d08026080bb2700653c80c00b28f4002a17a010005202b04400c803ef74003c84dbec000a03807000680b9ae000220bdc3c005a0809a25007ed8867a0831a99000064802208001f32d80d0804e980214002008016e50011d4801807dfec00060811cb3002e48801208001eb0099dc8030080101f1c20dc80122ab3b0002a043f1c005e0814bb7000120801a216d1c003c0825a0f00008c8054080d7a1000134802801f6a40006080022d0121b080480806caf00c060801208010731fb59480481b6bdc0008080242900161c80e869488400d4080359900076480b8080f23b003b04802a080021d31b1e0805a04ead400da0809d31000fb8800a02a6e4002c0800dab07d91482b808030a904f43c816e03fc4002e819df300088080127100a92080360804d29000504805411fbbc00080800b1154cb6c801cce70540002080069d025d00802a,
  0x80bc4500110c80240809d270009bc801e02063000100803d1f0008708054082e5d9000a388024080032b016440804417ec280034080033b043350813a7d786c04c2080132d349b8883d208095ad0058fc80161f735800300aaa780068080095f2a1e98802e0800aa900c864803c08002870800503005e750012081dc1b0002a0802c5002480028635e38005a13e0cc0008080061100b504802208103c3001fb0803c051258004208007bb02a60c806e0fb7980030080033b51d5b880180803f3d0180e8805808005b300d9088002d2ffbc002e08012fd004068804205c8bc006e081ae510000e880ba080403100b1bc800409d395d00000c808a080051104a688804e02d744049e3d3590000c084217f0000a884562c4b6400080801615001afc8006080032b03937080520816a9f00029480022338880034080215f0015008030044e200008080012508006a30138d1001808340bd000560805a0a3ec4002e,
  0x80a70f009880858086d18002ae042bd4003a0894fe7000090804e2ffcc4001402bbc400040235ec001208018c7195840801401c438002a08eacc003a4a8d70002603477400040800eb700b13c80180804f7b02f304800201f1f800cc080127d00ad90804c08009f50054d8800204d66c000a0804cf1001500800c080ce65002298801e08024fb0154ec802608000c70a022080960803b8900da1480427f345000fc0dd7e800480803c0100a5e882fe080027742f59482ea0841d370004e8811e04ade400ea13c96800b0150ab800820801f85009aec802a08003970158d08048032100000e08012470025fc80062158d800240ec3b00052080e2d30001ec80060e1c60002c082aa8001e080071f9f33a4803a0800d13001c9880b4080144d1c5390805008008ad0980308018080044920a22080780801f0f06f0b0806008002ef966310801c084f4270002e88032,
  0x80513500187080960804a4500b3e480760804bb5009858808608135f500020c80648b485c00ce0337e8001202084c0042080071f00af4080420730b401260800c772360f0800408000c10912188048bb97e800200811e930001a8801c75c0600050080018500b54080900800d1f013c60804e085f50d00007c803a08003f12bde508116055e9400b86665dc00f008066890008dc807e080022d01fde88654289b90005c08173a7000668800a080a03300e40c801408861cb000064800408003e5080057700428500240801709137e14800e080f6ad00521080240bfe780012080040f0701ec80a6080f2090001f8805a126b94000e125ab8004208002e705b30c801012a3a4001e08038330074b880320807bf1001cfc803c06af54000c02ec94000a08017e9003ea0805c1d817800460800bdd005e448068031924003c01fe340016cf82080014080092f08b24080a825a1100138,
  0x8006170ab33c805c08023c50051f480ea046930000408164170025c8801e080d1690024fc80860804855001dc080463d00740006a5028800140c6400009c0801c45037a188022080543503408c8032081c50b0000e080042964d801401b3f5800a235243c040c0800dab0012848288089338300005480662fc2e000300805c4b004800802416beb8002608006f705c90c804831a294003608003df1ab310805a08016db276ae48042080030500a1f88046426174002601d320008a4ccbec00a8080158f0013f4800a401ef8002a18e7b4012c0b55540020ba95cc001ece9740001034a52000360afa9400448449dc006645d5a0000a0800373669ccc804e081235b0002d0800808bbe0002208003f500ca2c83360807d1b0009908290080023300feb0802803c000009008028130065a0801208001bb019cec80084aae8400de,
  0x20020002208845290000cc807e0822a090004e0800c9c1968001e080059f35855480c22a156801fe082ca25000844800405e35c002a0800017167970808c080060d0ba9c8801c0487200444080062b040b78804e01e7ec00680801073002104803405cb44004a0805d0500d0f0803408012230b3808805c24dbb0009c371e18007e5d0784007c056fc4009c08006b902ae9480b001ed0c0004024c9c00681c351400340d299c008a0800ab50c4938805a080078d00f5ac804208000f109a800805608001f708348c800c772bc4001e08005950031008012080010f489d248018080184d1813648046ad67600030081c645000e40801a06da8c006063ec54026a08024df000d78819008000250ab55882ea08006d90e01448052080266900276080261fb2540070d8930c012206c9d000a0080010f0161708036094914003c0814a6d00024c8018,
  0x801aab000e58807a0271f400fa080007108000c1041c410032021cf4007e0800a8115bc6084a42c9018000c0800dff026c00800c0818c6b0001888082080069d016704803845d94c00f00b128c0016058cc800900802921012648803624e454002c733a9c00a633a488002a0801c330041dc8012c90b40004a134e0c00347f6194013e089b27f0000188066080019104e5f480080808eff005b1c802ed7c970002a0344f4008008024cb000dc480a6080061f010ad0800608001330bca848002955fa0002e080004910f1ac80960801697001ea881440800f070e697083120808ab500147c800e03ac90001e0ba33d9000004808a08041150053c0800427f04800bc080585d000340804608504d70003b48038022c34002a0aa230002a082e1ab00010c801e0801c8b0077e0817a08005bf00d91c821415b0340062ab838000180bf1500004c1c3f80014,
  0x27bfc0013e2f464402200820c450002f48012039060005a249024003008000d308003f506930d00988867d401ec08039a10335ec837601b0a800da0372c400180801127073bc4802e11e2a8001a10957c00040800859005f1c80200800cb305e6dc801205478800540806c050021d0808208002cf01949480560d49600042080f7bb0000f4809c082809d00008c809a08188270001508012080382100fe34804208020ab0007388018029f2800a8135fd80138089138d0000a883c605202c0252082a2b1000a6880a8d03338006208003b3188804801815ce54001608024cd005598809e080e76b0006ac802a8cd9380012080aabf00028c80340801a7d00b6c4800e08001b70820c08028c00930001a080210d018a3c8006c0e09000c00adf30001e0800ffd05c554809c080015b30687480f00cfe0c00100886839000084803008005e78d5934800208000e90165388058,
  0x8001eb01d844804e080001345487880200806193007558801c080183500b4c081aa08009a9022b9c82060870cbd00002080ac0801c81128028819a08b02a900003480100800d8b2c4cb4800c02c9dc00060836be9000510803801d1e0007273bde400be0393c0002a08007cd07d2bc8018066d5c0026221a10002a0802a6b00163c80900803b1b00c8548052021048000c15f3c0003804d630016209aba401740801069004544809a2ed5500042bebe340008080275503da74824c2cc2ac02fa040c30001c08072d7002e68802a08046e50039b4802a080060700381080380807e6b00050080285f2cb00050d6c270000408000fb115fc880060800dbd0905c480185de784001408006490046cc8024082ec850003ac801c0800047127134800c08008ef6ede1c800c07ed44001e206bf800a208000b3080025f0193bd00360825469000e58806608000df03609c801e0456000020,
  0x55ec0002603fcbc001210da1000460868cd70000b48026080201b0026a88070081663700052880aa0a931c0040080c5db002f7c8036b88768002c08016db1d980080120802b3f016e2c8064296ae400300800a930f1014804a1d5d20003a04824c01620e13180024080006108001a502ec2101cacf419c01302e26840042120af8002c0803f0d000bb0809c020ae8002263957c0008080035f019d5c8192080bd5f000d608246080f7910005d480180801f0f00b1ec800408020e300162c8026140870007602a384005a080006b08004cd02a0f101dc08108c70004a8804087b808004808001a3080026b018d09003e0818233001a6c806c0f4c0400d60a42c80050728e88001c0800a85005790800c1246680030080156500f588806e6f176c00640641c400b025eb24014e721c98019a0800425010bac803c43fde4000a0fc1080012,
  0x49108000181e5750001e6f871c00300800293035bc48034ad11ec003c08005b300b19c803e0800445052f78809c082a3c10000a0804608044db0026ac817672d528031603f54c005a08057c500451881209faf0803502930d8003614adcc001008000590c73bc80360801df900d71080a808001850649e0800202068c000408002d7b2af04800204d03000a2090e33500001c801208032a7013858801c0800ed5075cf0800286644c000c257764001e140fd8002e0804ec100744c80060801a51011bb080260800dbd00a024800608005ab214e28801e08005ad4afee4800607c370010c0801a870008888186a1b4ac02120802cb7002df8814208009d902b19484280803d19000a9480060368c80024137c20000a05922c0014080187d09293c8040a261140086080003d05e9888006063064002408002230705948004098dfc000eba65200010,
  0x8003770145808006080501b00f62480140a23a400160848a0004e0800097080009d0450cd00061cd1d8003605003400aa0be7180006c03cd4000401a394002009eee5b00001480180807ef701001c81ae0af6f80126138294004a08018b308beb88060088b13b000038800612bf3c012608003d102432081f8082cd550000b08316080179b01b0b4803008009f7308964800ed48d08007c01d610006008004b1004d708062571364006c08018370046dc803c03370c002297ec78001208149e90018cc800208034c90042d08010082d7000140800377446e4880701c33c801c87df238025e0815907001b8480e6567790033a18011400780800025080049d1a7535003208129d900278880942c5aa000929f001c002408015cd001054801608000610e68c8801e5691840024080006d08000e504caad007404a88400900800d8d01b074800c080909d00427c8012,
  0x30c768007208192d300009c80b6080015d1e3838801c08001fd013ad0802008041bd028bd08004492f4800180831f7b000198807a036424002e0802ec3048288804a1062dc00a608009710057a8801e08017c900ac44802608001c1034dc080101a95200012080107901940487fe08002e7039d8081100826e3d0006e0803008066cd0152008010080008308002b306d3e10008080ff8f0006d080940560b80078084a1fd000348802608ac94002e080183b001e30800e73bb9c0018035e4c003a26f9d00020024c1000240bb8b8000608000fb021a7c800a08028810cae4880320800f5b49f6648036080a6df00602880f41f5cf000120801b05003cb4802a08003b94983488044026cf0004e08003590067c4820a08010c102b0c083a6133c8c034e08032e900a1b8804a080264b03eca4800a01be7000740800713006b08801e01a2ac00343750e4001a0800283020bd0802e095c47900000c808a,
  0x80025711daa88010c4e7c8004408056d5031e508052080006b08000fb469a1d001805997c004a080017f00ad08808aa3a2b401fc080a54300015c80540800067080011981a8b500024fea30003a0800125013b0c807e3936c0002408009f70059e880140803c110056f0806a0800137010824808c32448401ea0582f001b008000e308003370233d1003c0801cf9066b88801a08001d303664c800a1646700050081ee17000a3080540815d73000128804224a7b40052180000708000659f58810002080035b0108dc801e158cc0007039e82000fe07c36400400aa46c002602a1e8003c118460011808004630eca90804a44263c009abfe338006808012fd0109888102534bfc001c806a54000e080159b128c008294a5105803d6080e27500192c800608026530358e080300805615009fc08054080156b00ee0880064cbbc40002080841301268880124cafe400960803bb7041b5880a0,
  0x80046367ec4c812608016bd00a6608100080dea700096081262b00140042080721100861080480801d7d0093008026080022d12217c801e080052701682880163bf64c005a08003c7008208802a0800b57003894802cc0728c008e08000ad080010f37bbd10080346eb000220800a3910ef9c80b00809f23005084838808009d95bb18c801402f36c007810385c01b00bcd03d00000480a855f0c40246023a5800100802fab053d18800e08070c300095c80cc080095901547c8010027f0c001814991c000609610800420832e91000834800e764b8800360934ec30000348046182a0000060812c710008f4805a08001514728c0804e08059030009fc8026080032b50214881600865ba500010880f00801693033e88811a08004933043448086080067901d84880b8c8c71800f819be7802b20801afb11281c819809a93c000a0afcb000720803edb00110480320800e17003e4880940800115080020b03de010044,
  0x8000b308001071d5701000a080285d00ad04802c080e17f0013f4800c517e9400843cc73c00340fcf54000608057b50285008054080006d0588a880060800c61007044802608002870106008028085940100003080e62f7e6c02c20801ad7009de0801a080026b005fb48022080055100b05880120801e170046bc806208002ef45a100807008002bd0308a0808024f2200046080003b3eb1c480080801e3d002dbc80be8523a8006608002090ace5480a4021f44008234e69000800e161001b00800a61003370803a1c566c0084096f9c006005f49c00140800a8b02fb8480a8080f69b00488c8052080109300e8f8801408008a563ff10803c812a680046080085940cb6c80e408070ab005e2c8066aebf28013408002235b84f0800633f4940030086282b00004480c02834ec02ec4f238401aa08aee0b000018800e080d36900097c8012229a48005408a723700007080d201feac0060,
  0x87d57500006880240cb1800078080279500d270800c069488002a0fe05c002e0af158000e0801efd001ab4804231d728001608207cd00038480080800f4f0a89f480102f98a4002608051f7034d80802a36c044013608000b504fbc080ba23d8f400022713b80094112ce000500806191000280804e08001251f963c80348b2054007a0b65f2700000880fc0800a81004b7080240909e8014a082beef000064820a3339e001c003282000c24ca5fc00040a320c0024080a4ad003f9c802402342400665259a8006c6253e0000c080015b04bc48800c0802197000810802408005816c04f8803e08000c53d676c80160555c000ce080296f013754802a7d1d90003c1c062800160806c5501c9d4803808027af096fdc80c008003a920f77c81382511a400b8084fd27000324822802de4c002c0800251449e64812c20943402ee,
  0x8021b508c22c800c080006d0562d4802c02fcbc0060080089b05e7a4808e34ae50000608001fd08f9f4800655027800420800053080006b068e5d0186423768022e022cec002a080124727d1e880086b5ef806120800685008d1c801eb86538005207ec3c0014081d52100023c80040802c770489e480021e36100018080074f27ee60806a08000e9080024b132aa5001808011150018e4804a07e44800180804505002a988160080fa7b0016388006b9ff64004804650c005c08072250005e480120801b6b0ef36080e40806caf0028788064080086933bdf082460313140012080003507d8208066028fd4013203267002460800abd02c84481b68014380132080c9410020ac801e0e86f800440801d89001af0801c08002bd0b6148803c0807aa10001e080186232b0004a0800397052a248016080e851000ff0803e080069d00ee6480240802e37014404801e080044300d3108052088a040002,
  0x80166f05dbc4801e080283f00096080260808d5f0006148018069254001601c698002408001156cdef0800e80bebc002e089d397000078806e498e3c00820800ffb013f3880300803419003f1880ec057ca0001e0803481001894841a1110b001180803ebf024a80811c9dc0580054080065b03eb608052080062b01e2ac80060805e8b00d6b08014080281b003278800c08076b50007f0804e08008c35d5264801c0805999003b1c80a20a9f38000c080014b0dde80801e078a74007e08be5f70000188020210cc8000a08059e900102c80360c0258004a08005270214548066080224f1218588034080082701014080fc08341710000a881f4072fa0009a2e530c00b6080019112b9c083f06c272000be7452b4007e0260880006080184925704c800e080028d625b408006080c8cf00044c8066081afa500150880b2080170f006d7480a206e7c000320e837c000c07abcc0004,
  0x4b81800040800035722580800608001a501ec9c802a08602e90001e0800e02007400300f0fac00527212000026080098f06fe0c813c08027b308b79480060c59100042080663100038480c808081b30001f480eec31140019e0800bdd011dcc825e08024d7071268803208331cf00004c80723000002daffa8c0840853e801720800bf501410c80120800713118950801a080671f0006ac807008007bb06ed84805a0806f9d0094988050080017b02460880480808843000868801e08001c908003b9019b65000c0805957003724801e0f34480018084602b00041880900800de53f5b78800c0800059080023b038501006a080003b0800083bb58dd010e080060711a210819a02d8d4030a08002e7012d38803e08003b357a9cc800c080124701bd6c80168fb098008c0f4e1000047dd2e800b0080b28b000718803a08000a701b7a4805cd61494006a080014b08004090251e9008c080048b08004c1004c9101ea01d6dc0050080997d00229c816c2894640024,
  0x80002b08000f10d3811001e02f51c0040b93394005a08002090088208044083e7f5000428801e84e084000a1b2d480044080003d0800043160581003008006a1003da0800465f5c800920800d0f001264814ab93ba0039a080275508433c812e0813129003ad08046123b7c0002064f400012023e7c000a1025b80006494cdc003686091000140800c31009908803002b4a80034080881f0004e0800c421c68002c0f2fb0002247a8dc001401d57c003405c5a4007e08000fb125ca08030080052700570080480800097019050830e0bc79a30000048160136584000e0801afb0077a88006080efb3000194801808016a92fe60c8004080022d01964480b408d657100002481a0dccf840186600580010808f3613000010800a08001bb05169c806c029e14008a3121b000180350400026028dd4005e18f22800f009588ab0000188068,
  0xb0664001208058b50012c0800e033b540004058bcc00188c172c001e080006d08000c107d4f1000c080f0010014e8800802bb280016156f9c0086080534500c8b08016080179f004344801e52b7c800120800481159f5480c008000670800313051415060c080152b0042848270080453100fb64803e0804735001930807e173be40040890c34000e08189d700083880060f0dc40006080089f021f208004080010f0800133016ab900061b975c002a0801459017ad8800824a4c8000c0806b39000250801608001b121d8fc80087a28ac000c082c79700043480240800ab50e69ec801e0805df1002cd880120801ddb002c2c8006033b9800780801c7304541880c4b6b6b00036780ffc001a080045d1b02b0809a080033d75c474801408058c7000a6c80281eb2a4001a080076d002710803c3a554800900802a1300134884249be710001a080263f000f14802818b514005c01fed40012,
  0x44ed0002a080b91d00029c8010951dbc00720800d8129e1e8873808001b10d126880de080d20d000594804408006d308b09c8004080a5a70042e4803808028bd00314c804e101510003c09307ff000038803c0800ddb167000800c08008ad00e858806602443400060821ea50002508028080254b092940800e16684c0034080355100159c801a08003ad05acf880a825db5800de22b7e400041d6d9c004e08016eb068778803e0cbd34000a0800035074d7880321141240040080ddcf0006fc800c0807c490015cc800c5a8874000ca774140030080076112806480b608048f70206b0826a080f2090003bc83de0802267000940824641d1cc002e080287506100880301a2848001409bdd9500001080043d2be80078080396b00055880300245b800b408003f50b33d080aa080485502042c801806b6540006080032b04358080220241a4001e44d000001a0625ac0034,
  0x9d644002c0807211000b14803448383400a408739fd00004481200805c6f000b74820408011a10252f4851606275001ae01f5cc002c0f818c000a05c3880006882804000c082be65000054801a0dfc30005469387800100801ab90527b8801a08027ef02a20c803005759c0034083a8eb000054803c034efc0018080268105a75c800e08000490800161139899002804c8a8002408000a7506490805ccdff2800640801163004650807a1077c400a0bc36ac0096030f90080a080107b00120c80020802e85026df88010082e0150002b8800208088d300049c800c04a66c00420800a8b06b9c88048497ac8001e16afe4001e02db90005e1f86cc00d22171d0000e280e5c0034239f4c00086482d4003c21d2a400481f6954001c0801a35002bbc801e0802b7b0024c08036c9a58400320792100030,
  0x8033f103ca6881c8080326b00d278804401ed30006001d5d000280800061080024b29f581001a0800761024964800c21becc001008049e700126c804a1bb7800096082b1a5000094808a5c47c0016008028c1006a8080020d98a40010080215f003264800e08002dd5b6b408018c9d27000640801df902e7888036208df400a207f15800241932f000b4340ff80186080920300cc9c8020067d14059e02076000182d77d0003c08004270045188026bd3a9c0070026fdc004a057098000608b18c90000348072150e4800282638c8005c0831b850005008030233c2000160800eb108befc802c0803e23000c7c809006c18400240800e4b004a6c8046b20d580012080033b00771c804238c880001e0606fc001e0805873004cc8800208001eb00af648048080442900713c8084082e49f00034c801208003cb2c7088808208032e9000f24800c,
  0x80030101818c80446c772c018608000df17c828828c07ab20002c03e7b8005e080040f4fcd7c80186f429c0012082bd930001688062495c1c000449db14006c16998c00a40954bc0058449b44001a0803ea10010d881ec160850000c08020a100bbe8801c08108a7001a40806c082562d0001c880961a3eec00540f045c001408023c9000f1c80100800653204c6c80901e1b9c008c047c2c006c0800f9501165c848a1e89e8006c08023630e1e1080120802777012e34801e0bd570004a08003ad006c04803065557c00220800a81088cc8809608000a308001b70df1ad00608787b400360801ec703fc60802c021ed800540801073070ba0801c04c6f8015e2528bc025c0801d3f008244801a0f6680001c0800c890013c88006afbbc4001408004cf024d948030080238302f5f48012685c9000041d2a58000801b84800e8,
  0x800161109d80800a08010c115b1b480621ca5480084ababa0004208003b90064f4800402307c008408015b5009c3c80f008001df013c7480e4080137b053814805008012b92cb3b4801608096c1001a8880420815b0b000474810e0bcd18004e25053c03de06e2200014194818003612b374000c047e34009007d77c000c0804627003dcc803404d1b4001404664c003a1009c80008052178000640344400100806cc70007bc803e7f900000ca08000b3024f6c822a37bde8023e01b744005c1fe77c00940803bff01689c8050081edeb0000a4803a0275880072080321d0029ac80aa0a71d002b808005fb0b630080ca23d32400300efc04002a0813aed000828800208044a10005bc80220800c91425af0803e080327b000d84804e0803bcb001348802409de9e50000108030b5b190001c081625500151880360800089367c748060,
  0x53ae400068080038f004c3080ba3a796c01620800edb0039e880302d3908000a0800a817877c4804e0800ae700ca68803c081a663000450806625722c000c08024bb03270c807e02a270004808007c9004ec0819a080319900e5c4808408007513f829480340813f3f0009fc8018bf7ec4002a663ac8001ed63b84007a08d75610000388064023b20004408003590dbc688058072f48000e0e731c001c068de4000e0800e170079a880220b853c00f6080489b03a4e88116026d3400e208002230566e8803e08b4fc01682b393c004e082033b0005b0855c08004b100f6188018187638002c0e59f0006408059e300ff48800208093b5000334806c483dcc004014c91c0030096744000208001010d8bd8807e08038c900889c809c8c72e4003a6f150000260800335075454802a084f20004c080214f0cd5a8807e08006a10334748026,
  0x8005cb22fa5080e20444e4037208202a50005888024b0334000140800611003388800c080103f001180804808008f9104ef0801008016f904d2508086b08f840028080017f03a5e4804e0801d6308b5d8808c080343700c440801e66a0e4017e43f0380032078d3c002a39fd90000a0800c2507a34c80060dcf50002a08024d701379481acc231ac003602ed48004c080014b05eb0080680a147001fc3eb1e80192080ff9d000234800e0b6ac800cc08010a50012e0811e3b3bec025e9531180054080002b0800623061741000208e4a49000014800c08063c5000b0c8010d86d5c002a080c6cd0002d0808c08a337b0000c8808a029c9c0028081ae99001aac80360800b7b00169880e6080f4450001c4801c02619c015203f4a0000c509ee800a8238988000c0f9a60012c080194503c208818008005c900d478822601bda4019a89a6080004,
  0x800049080009719212d000c08018d70a9b3c806e1760d8003c08000610913c080be0800b510105cc80781f7a0c006c21efc400a498c0a4001008009ef49e12c820446653c009e0705b0003002ac1000360824b8d0000bc800a027210004a21a15400100802d1d00239480500800ffd29b054858008111bf000354808408001a5828bf4802c630544000c68effc004e0801e8f002048801e0632e400160801fbb1397a0803008007c3068340801a0801e13038c2c809408004a90800dc808008004cf2513cc80760b2488019a08019b1007dfc807e0804c2101ee7880581d227800440801d1b00875080dc252ee800c2080363b049d0c819604a53800683141b8001c0810ec50037e0802645860c005808000470800065111bf5007a0800419011e908130143a90020c08894ad000058803c080357d0019408070024360004e080110b295c4480060801d7d004bd8801a18a72c00ea,
  0x80e453001634813e08004a358b4c0804e080037112454c800c105f040052080010708002cf035b090014032e4000840803bff00e4388004081187f001230802403c318001808028310015488018080052f316788804203d9bc011008003c701ccdc8658228edc00300ab68400a8080015d09a77c800808e90c000acefee0002a27ba3c004440cf0c001e08017770034b8802e03330c003627000000183b68b000243012d80014080d825001120800432c95800c6080006704cf2c8014068e34003a080059901e090806608016930012fc809e0800d4f180898802408045f5006820800a32433c002ca26c44001e085b79f000038805a188aec00e8082dcf70001a4811c080e3690003c480220d0248001e5897640090080393d00048c80a208007d321cbe8804a033f5c002e080015d080024b035029017c0802069011ab081c808002dd08003df01ee6100220802273002f348018,
  0x80016f01832c80100811e8700165c804e080010f01c1a080660801f850a17b4807212f7b0002c032d8800420c03a400ac0800161523adc81ec08011c300e784832a18c4b000bc0801d9f000de8804076ae68004a01a834006408af09900002481dc0809b9f0003bc8042400000288ce08c0721bc9bc00f40970801000024809c02382c00060800959012cf080080802ab90436a0802808110e1004cb080381a7760001214390c00340801541055f5c802479908c000e35317000301b21b0001e080017500da5485d408001750ef274806c080670301e444800804d56c00be0800503003d68807226fd6c00920803e87022d80803a08019ab04d2148098080156533b59480300800bcf16efbc804c08275d1000204804a082595b000070815688e3ac00160800551005c888006080208901d3648096080370301d0408036080135730e9948044a06e8c000408009e303cffc800e0800d1351dd488036,
  0x80332b007c5080200800a3100587081ba08008bf0ef3c480b0c7f82c042a3a381801aa77abdc0066022c380080081ad05001e28801612c81c000602787000aa08001af04988c8006a28b30001c078978001a083ab590000a4805a03ae7000ba3c9e3c006408013432d09b4803608000df0ad9e8800e080064d0dd654801e0863f0004e081333900247c80340803701000b3480420809df1000a38807a8fba9c001c0f432c01a6179350071a3dad3400f6080cf370002f08058da1900004802f310001acfed740030019e44005e258660005a06d2b4002608001192b49e080520eb1ac00020801231004a988004089b5000247c60080056080009708001cf0564dd001803254c001e08041e7042fb080589c74a00012080052f02b584803c0cc36c0014082e77100035c8004af7e5c0108080115f00126c8014,
  0x728fc001e080015105fcb0801cb349a8001208000e3080035f03129d0048080078d008994805c0807e670006ec811e080830b00885082e4037a6800101099c800440db320009406c4f8001408017e10082f0800408064390004c8803208151db00055c810208aee0004c65c7a8007e080122b02ac848068080107900496c80724852b8010ebbac140228148e3400780800a9722ac3c801eb482400010080085d005be080540800ceb019f688042080010100fce4801e461478004e06498c006e0801f490124c081ea080023900ac8c80361eb10000a808001d307c6508018755280001e02efbc00f850da6c011408296ed000ac48082088b36d00013881b202888c001208001390159a0800a080c2930058d4802c080006769298480100800e4b0ac29c803002e3bc00241f62cc004a080163900b45880220805b97012fcc8008083d8230000dc800a16f1700030,
  0x803f79002814802001a104004c036dec006e08005b300e770803ccbb4f800280801d710025c8800c08001b1069690800c245778000633789c00925bce68000a0801b6511dcfc801421fe3c008a086938001008001fd00eb08800219981c000a08004fd101ee08012080124101b75c801e927600007a4d0d64003c6434e4001e08025d902b3b8800a08001af0160bc800c0800eb91b89f4806e0b22d000300804f87007490800c08001a3026d08801cb108a0003c080055d0e9d18800e5e9c7c013c0818cc50005dc80e050c324007619b9180186080161300240c8050080cab5001a9c8048094993b00001c801c08176f300078c808a0286e0019e01a13c0456080251300da58802c124fa0002808003a915e3d0803e08019a9019c94807227ab10004c084530b00007880080802ac50010a880480800fb5491f38801804a9680024080096b6331c0802a,
  0x8003710127e480100a2714001a0813751002f18801c080009708001af0cdb61009e022e34011808002dd080032b034e55000c147f0c00300465b4001205cd48000e0804a0f001984802a2817280030080316d0108b880a2080568d0027f4803a989370002a080204d002754805a09412e10000188068173318004202e3e400d608f3023000018810a7d428c066615c1e8007608000c508000d3050fdd001e08009711575c080020825f07000074802e080071f0025e080020803a2b0208b480ac21fd740024083da1b00006c80680837e610001b480160800617002640801e086c1cf0000848012080300d0004e0801201abbc000c0a817b500000c801a273a70003408035510008e8802a279e4c00021971100010080045d31d2b0800802d88000b8141570010e08577850001ec80240801105003894803c0800db7025584805a01e180003e0804255009f4c842c868264007208001a516bf088382,
  0x8001b70c10b080720800373007674801e0da0100020080505300065080420803fbf019eec8064081bd99000d5c81d40800bf500261c82a021d55401eca54af403180802a9d0163d48026080103f0414e8800c0ab41000060553fc003c0e18fc001c098a33700000c803c08005db711d5c800208009e3008ea880184ef268002e02d4ec002a08082df00e2c88150080060d0a0a58802ab6789400022f8840000c0800ef902d818801e080ed65006dcc804c08001c908001e7077c050014081b5c30001048034031044008c77e58c01200800e590184ac8094084e2350000fc80022b0ac00018080463902f930807c0be54800022b4d8c0048080017b00caac80820811a55000180801a0800fa10031dc80240adbe402bc08ba457000024823a04c668032612db44001208004cd015908808402c1a00018094c300058170dc0007a0803a4b0133dc80042116d4002c,
  0x80b5fd0006188170039c98000c080ecdd000230807c32dfa800060815dbd00012c801e08013af024270801808021e50142208026080006b08ec3480160801a930071588078080025707d38880440617f000820801ff304aa3c801a08cfd7f00003880040963991000030802a0835bc00800c56e4002408005931dca64803408073bd000294802a0800419080044f00673900da08043e7000adc80762971f80090080029300d3f8806608178d50000cc800803e30c0016091dd0002408008691fe07881e202002400b208003e53b8da0842207c82c021c07096c004c49b564003802e75c0016080010000222044400180710cc01da0842d7b00003880a6037194000c030da4000e046978001c525b10004e08004430dbd44800208022e112d7f0807e0803e8105938c80400800059347db4801a080004308000ad03d481005a087edbb00004c80340800dab081eac8066080062367ab988024,
  0x801df9043020802a080007105f40c803208007730242088030056ed8003a08000893aaa0c802608020fb00d5b882b20801885003f948084637f540054467ee400940893d6f00009c8102080fa510001688296027734002e082b00009808000ef0d8130800a0852c4f00003c801202f8f8002c080008b08001a306674100460d27ec01ac05a6040046083482f0000f0800c0800f7f213f78809c080109d01f080805c080153d0066f880343a42e000aa082a91f0000ac804e16f8500090080037108003a100d151000a05e62c001a08023a70f174880343f8fa0007e08002cf00750c805a1d1d50007e08004fd01065c808009b66c013e0800061080047f08270901bc125b00023a08036f7003e8c801c129534000c0801597056664801809662fb000024810408018d70082fc808e080684b00115880de5e0e54002a080074b8c57288008080514700033880ba4f7cb4001608000c765fb0880c03e2db80030,
  0xd5f48009008011d100f4c8802c022c700556d805ac00060800fbb0017e880262054e4003608c35dd000040806603f3d4015c032aa40046080380b013b9080920e2c6c01780800a6f186084801a0851fe300011880b20800a6102ec2c8042825300000e88dd2c002408053ab00b114803608052c70011b08016064dac005a0800aa90abbd0801202cbec00189884dc006608003012ed370806c588d980030044e0800a408000b301c150806008015830023f081560aada4006a04c65000740800821067ee880581fb4c8001a29f9e400400837f07000084803e080539f029728813e024cc40366082c7f50005e08016080276d00084c801e04b8580012083b2670006b48008080137b03b2f4808208004cf191f40806c08008bd009a988018145e7800420e8ca4008c0800e5754c754819608005951501b08012095a73300000c807408001df080025f00f23d0022,
  0x5d990022e0aed5c00b013c81c002442684400100801d1b00a79480c211c248006008017ff003d18815609cc44007808001a508006d900e8b5004608033830006c0802010000bf5b0a00802e08001b100846c80620801d3900aca080de080a6b5007d14810619c2a800ce080dd69007ebc801608001af00a2308036080a5610003e4802628d998000c03c6800088dd22f0004e0800acf1e0aec80f2080094f0018b08148086a687000060804808013ed000ff0805a0800167047bbc805008009fd004114823e08050a1017a008260080189b057ac0815c080396b0062488046080067fc4719c806c08227690002f4800c01c494000808054b300130c80280800c2500b9ac8006c3a56001ac0655d80006208edc00662148500018080003d07c1c0804c0800355148458808a01c47c00de0801c33000f7880c80800119013fd8803408000ad5e85a0810e0800b9902de34803208002396fdd20801208147650002bc800a,
  0x819b67000444808c08790400600d5e5400700b47bc004429465c00100806a6701950c80060805c3301df8880cc01abb0005608002cf0286f4807c08003cb71c97c80560813feb0008c080460d1b140026080d3fd000e988034038b80004403b06800b46312b000640800a6707a928836608000d301a94c8036080fceb005e50801a0819b9d000344801008004631bab9c8026a135d0002808018430cd62080660808a410001ec8008098414000a780c90001a28f60c00480800617c2077c819c3c4adc04920802ae3027c30800c08185e9000a08801a1b8bcc0012081510f000220800601f7a4009008010510019fc80240247cc00123e2118005a0c1904005808009250b304c800227c260005a0bd19c004e7994b0010e08005030209a4803603206800048fd9c000a208001f7080060700b1e5003603261000d208001c1326574810e,
  0x80045505e560802a08051f5011004808440e66c001833258c00363d5df800ce05c93c017208000890800623047059030620316c00de5198a0001e11ca5400262061b80058321e280014080011910810080a00b70c00008080452b001670800c08007cd00c968803008ba6800821638e400240833811000054809c06156c000208088510002b080340c5bc80044148c4000c62e903c00120804dd7000c10800c0ee868000c080f86f003aa0809608063ef002c2c80b208003b9103830812c23a7f8005c0801feb0029c0813e080076116fd8c81c208044a1009c4082ca080a351005af48028080721100042c8024080023b039e7c80c001c5e401aa08010e71b6e40802c033728002808023630168a880020808411000d0480361f1cc800043a36e000660801945007b3c80305e30140066083eca50000d8801a0800083080009704e945002a08007270228208046,
  0x803775016520800c080421f006188801808000f10124b8807208004c7024c1c800a6ed96000b608000ad01c45c8058082717500024c80ce03fe18017e08002f904151481b20859c75000038815c07b7d000280b9580012894bf70025008005ab9cccf080180815a00044080009504f20880120803b5f00b1bc801858ca2c006408000830370d48072080005361d9b8801e0800b47001b54800277a3f8000c080a4cb002c8080700803e29000660802c06f578019c08042730211b081a6a6a51c01c008000c108000df09c23501b206cc20001e7313d40004080023b0170dc80184c08b4002008c9db700007480183c9bd400a00316ec002003ebfc0064214cec0012080010f0ab930800208002e70256ac801c639abc00603f5bbc00500801f3900e0bc80d00807a1500518480200805c510005cc800a2b5900010e080206901655481340800dbd105c14801204445800dc,
  0x8ed0bb00001080423c733c00160800a13008040807801e9900062086bc0f00008c80ae3696d000ba03ffac009a0800fad0847988062081c14b000094803408ce341000024802607aef0000a081af5f00015c8008195c44007808002e30083cc808e08010af000de080c00801871015f60801405eef8000a0345b4001427c3940036058990004803ae800084081164100015880280800aa900e2088096cee5fc00de080e3ff001140808a0801369011fdc82d60803ebd018480848005a78000080821d3300017080060800233d791348006082bd3f0000c8801cb7d620004a04ef2c00060808fc90009808066080e095006a548082080013707f8f080260fa9b4005a477f50001e1d576c000625e118001e0801c2707cba480820807e67004bd8807802845800565926940052042f78000275f19c002442539c0046081208b000c308098,
  0x80016100db8480680e390c0004080008908000a7086d550030085c12900003c80a40a223c034e08007130052a8802808009c7750af8803c46e8d0001808013c31c0c2080627d1cf400340967a4001e08003b30800503007ab90026160c0c019c08154090000e480b0cd3c6401f8686b1c002e08041f9013128802608022e1000ebc80220b8068000c0800265385da0802c0800a49001a388004080f5f900030080260a7fbc00b40800a3100373c80a80800f3100556c809a08000e3057138806008174290002b88002304b34001ea4bf7800040800199025a408014084845b0001e88010051018002c080010d0800161015fa1000a0808699001cec8024071fac001808007553297248042b8a1f0004e082d1970002ac800c080a897005dfc806c080079d0064bc805408008c3276054801e08014b1002520806c080101f467328800802ebc801ba0816a5100189c844a080033b3af230801a6d0bd4003002b6840156,
  0x8004451da4e080ae08003a1012dec803e0801a6b0d7d5880463207cc003c3bc36400360e46a8007208006c5024264800c08000fb46bc3c8012bf61d8006208024f7038374813e080b33f000188804608020ff00488480200801253112dbc8054080d3a500110c80420802e19038e00814e39b8ec0186080bd8b0008b880e0081cd4d0002188022054cfc000c08000a301635c800e94eca000460805dd700564c802c0e2cc4029a809b180270b93708009c0a5a35700001080065ac20c0030084de19000274801603e838008c080296f048640801c08000f1080020b092c290012086c6b90000b4800c081d36b001164802a0805d6d00607880140805b1901015080280801cc9002100803008692db000120803c0802345068e08809e12ef4401da067f8801fc080009d08003470a0a4100320800761125564802e01ea800048080007f08004cd07f711006e0598e4006408025970d1b8c803008000c14a4b94802a272ce80072,
  0x3ab964001e024bf00094080f67f000288809213ae3c03a80381d4042c05f14c008e84e280002c0800257080042500cb69000a11610c0066080028308002f90425b900080e5e880010080259d0098e8808a08e2ac9000024802a0297f0000808003e5006ca08028dc03b0001472dd18002e02bd3400182e8b4c00426e3208000c6efa0000aa453c4c00520800d2144c6e880060809a610011ac81040800be10025fc804c79047c0080081a07d0007b482ee1cee8000d201a15c00420545c800900424d801b60800ab566a42c82104065d40006080040902596080361f4f24002e080016701978880061f485c002a080391d0010c880420b9cc4000c6ccce4003c0752c4000c3676d4009608001eb00a92080128e2f9c005020e3c400e808005c90195cc80960800fa30019e080240c6708003c,
  0x857745000120802056a0e0000c0800dcd0246c880a60801bbf0090e483180800755103e8482d8622f6c009a0833ba1000588809c196650029a080195b00c534807e01be40000c0808be1001f38807e01bf54003e08da2a9000050801e0807b2b00051480120800ec3001070801008ac15100009080120802b27065cdc802008124130020a4803011bdd400280800ce3006c5480200835cd10006ac800608076db0009108030080020bda82d080481d722001c2080095f5af94c82be08003710300a083960800bcf281dec809428b3b401100801e49005ce480a0080158300576c8002027c0800120803afd00490c801c080667300062480140b0c24001608016c3001ba8800e93508400220800e8f00e7d8807e327dec003208196e1001678803a084d7bb000084801e080121d0240d8800208001a5012664807c080015b0188c48006080b111005d00803602019c003608080e70001c8801e4321a400a808008511dfa248068,
  0x8461a50000cc8074080697101c4a48010424d34001e080022357f558809810deb8011407e5b0000a0811c2300264c814c0800cfb0099d480160dbb88004208007371471148024dbaaf40026080013908002a10406c100e4080023902e92880301062280018089b18001608000a702aa2c8006080384b0474f0809e064fc400ca2f3be000cc06025800800834e29000308807008004190062b8825208004cd0050948002a4efc0008a08003473f3674807c080012508001510e15ad013e080908b0022388306080016100ac74802486e9bc00140889aeb0000dc80120803bf500d508809008117ad0006f880061017bc00360d0400002878e310001a0288740090080024b073ffc80060802b6d07f010801808012b9130d2080340878bfb0000488032089d2c5000094804e0800bfb01503880a808039a100264880121f1cbc000c08061ff00c63480ac08000c5270f84805c080023b01532c80542b9e34000a,
  0x52424001803722c007e0801307000bd8803c08001151bfcd0802e0801591000d74806e024238009001a9180046080051704530c803c1b837c006808007130441f480664c6dd80064080d591000510806208041f90007ac8016083d1390000c0824008032a7001a4081ca02780c00c4080ba790004a4826008111fd00079c80882f298c0002038770000408031090381488014080238307e3e0805e08033790018e4821c08002230cc51c804801ee4c000e080069d003680803a0d22340014bd565400125b7fc00034080268304519880200848173000038808a080147100f9d4801299886000542bacd8004277095c0022426ed0015e08011401840804bad00d8e4805603ec000042da7c5c0022080102b089f888036048144014008000b31d5a2c8028066474004401ac84005481128c00400800167061be4805c0800d696da4d48364,
  0x802ae30013bc80506c5aa400a20805435001a9080040806f7d002208800608040eb04446c800e080038f01fee08036080510b000de4805429c65c001c03951c00d408065ad00aa5c801c1519a4000e36e1680004c57ff000380809c5f0031a0802201ee64004a080ca07008ff88016079b3c0008080115f000d948030047644000ab400780054024c3000a8080701f00066080f20666f400e2084643900007882d275ffac004e0800b155bffb88018080313905f64880cc0d3e70001806190000b20800f5358a55c80025f1ff804124032fc0036080011b03c7c8804201b99c003c0a01c400381c735c001c072504003608001b73c9e5880200809cf1004d78801808019330050488036080457f00ada480161e8130006c41053800023f10dc000a08051470015008042a29e6400d40cc454001610c8d8004a,
  0xd081800180803067005bf8803c080035f06ad40803008001d3014e20801a0804f85000404802401e254004208000f10800133081e21002a08cb27b00001c804608017c903db00801208b548900003c827e0801bc5032fe083cc08007edbc685883dc08015c50024308002080062302489c801c258b1c003c0832ffb0003b4801e08456470000608024080c349001ae8801a08009ef00274c80760ba6d8000e0806b11001dd4800c06d454001e087548000a0800871001e8480141cd33c00280807a0f0019d4804e0829d410000608030080042505e7408018080b0e1006510801808004098c50208050081040b0010c0800c04535800160821ce50007d4801e08002c5010bc08030084d6530001e08050081432300064080040374e8002408000831f3fb0809002bbf0037434bed805742f3b800038aa4dd0002ad751e4001c080e6ad0038f4802008001b71d05ac80068c4458001601a004005a0c39d80012,
  0x6359e8000e02ea6c002e3653d0006667db74017a567570009e0817cdb001f9c8208080050b01374c80de08000e9092388831e08010f100599480ae97d2b000380800107040d6080fa346c74005608059b30007c080300801ecb0009e0800c0808639000368800a08006fb01e3b4804e15f37800e67050c4003c080a355000cc4802a0803d2d000580800608003df0884b480720806db700125080240803a0300b6f88082080080f1d847c8036080051508005a7005c8900b41350f0007202412c0002165878007261762c041a0849ef500011081962df744004e3d85b800728fb65c001215a0e000a408012df001d1880280e50c8001a0b129c000a08000c50549c080a29a83cc005a09dfafd000018803203c29c01d403131c01421c3e480024057870000e08001a5080022301f935001c0805d7900083480440800047080035506037d00100802ed300063c8006,
  0x36763800020774c401080c3704d00000480660802581000c08800a080291100369c8020028bc400e4080da9f0030d4818a12655800440812aaf001c60800c0800be900f968800a7558a400540284f4007408017c900da14800a287730008a06024c00241f374c00b0081fe7f000f4480460dd688022e5ec074001e16a79000026e914400040805aa9002d0c801a02485000b80800241010380801e61a94c0014080017f0154c4802a08008ef029ab8808a0804a4101606480700ff12c00b601e7b80084029ce000fa08004eb01f26c80e41095240080080269f05b1bc83fc080003508ab2480fc096994005a35bc0000060800b1500270480603b8b7c0010082e95b00056480660812667003f78805089379800280800f3102a348806c0807d39001680802c134848006408001bb070b60801843c950001e336c540066,
  0xc58c8001206db9c00200735dc00ea100006b09aea0802e0388ec002a76599003ea080074f27a62c801486c2c400241ad34400160761400002080022d03676480540801da70025f48022097c500050ae26f0000c355ee8005e49e18c00960805dfd011bb080145223b8003c0800f0d069350800c0c9748000a0803085017a848062080c3ad00236081380800d0f1f1cb081cc951d98004a0806ee3000d4c80b81e0e94001a080015d5192e08130081623500018081640ab90cf000008803608082b100692c807c0800eef007914815c548a6c001409b4499000014805a0802ae3000640811203972c00060df6b000500800557011cb0800402af7800680800d8b00b9f8803c08003f10711a080b41328180130052ba803d40804ab1000cb0800a2e0704005008151610010e4802e143fa0002a2225f400180800f47025d4c8012,
  0x55fc0800321d2e64007c081314d0000e4809008020b10494c4802408002c500ad94803002a5c40026080e2190020a880282270b800c8080f535000668803627e4f4007c08001011fe0cc81b2080205f0019d081ec087bacd0001288010080041b568038800c08005fb01aa00806c16906800120a2bdc00180800e2f002d24807402389c02820801d0900917881c20801fb502b3f4804e12ef68002e080163904b9cc804208003b3076818803208010a500157c800a08021dd02ffd080720800779012d7480083749bc029408003d741329c807e0800edb002708801ecebb2c000402787c001e0800fef00100880b40800815011430806208064c10002e4803a0805ad30063a8805a08014cb0a5bdc805a080c5510004508042657bf400300801ce103015c800cce60dc001a0ea2e0001c0800c910052c8802ccb76b0014206099c03de080003d080011b80e05100360364a400326c9b000034,
  0x802c8100311480ba08000ef015540802a05c43c010e080136d0796b080bc030d18001c0807f31003ea0817c0395d800de3a9e2c006408000710c46bc803e607aa8009c08005ad00593084920803899002434805a0a08eb9000008800c08002dd127780800a543abc0014080374f000884805e0800e5d07585880f004ccf8008c08127bd000dd0803004f6d0003a08011c3000e4c806608004a907bdb080240800239080084100a12900020dbf4c003a1defb000060802d1f016fec800608007f70299288014080545f0149b081da926bf400d008053410006e480f00801091011fac815c01edd401e00800de700300c82767101d80026080758b0057648046127f80000e0b8fcc002e128c88000e0807b770064cc800676a360001808149f30001708024080090500c9e8801008006fd0043c88026173e0400240206240126080312703f6b8836c0800b6f009370802e08007ed0055bc8006,
  0x802a250532dc809a08085510003d882fc0800bb701fc9080f4080012507bd08806c0818e450011d0804e7744740014309074002a16e838001e85e134005ed4388001c209900f9000024802c0857a510000c4808e0a3ae8008c029bd000c0080004708005d5032391008e20ab9401fa3bb460001601d42400080fd8f4001808142e10009f4805a5bcdc0007607f3ec00200c3e1ed0000048532245970001208388ed00018c803e0801fa50bd370801e08f710500001c800a0801c9900e04080320800e4b001d2c80a00673d4003c08003fb050d24801422b8bc01080801fd300209c8018083e21b000524801008005d502676c80020807f15003bd88016ad661c00f008000c501fb9c801a080018d1393e8805a5434fc0192040880006608001c900e924806a33e5e0023c08001cd05ef88804e082ca1d00009480066dae40003008000a33f1d60800c107d38000a,
  0x808cf3003bf0801c0800065023e388002085fac70000ac801608ec5df00001880180800241058d28802408260b90003f080382a7c40000a080013d026bec80200800cb507b884800c1be44c005808046cf0162cc800856244400220806d25008b50802608018eb24a81c80703324b4001a0612b0005e080aa3b00267c80320806c55001030802e08054e9006edc8002169730001608064150002f4802c066aac00a608525bf0002a0802602ec54083a4c10200018078290002a04b40400460800a3106e430800e0f59a4004824a8ec002804761c00080bd87330000048006a9ec5800060800d13026a5c801849e98c000a086ac8b00013880061497cc001808003c7357a448056080002f080022d0dac01000a08003ad0a0974801805be9c00180803e63048d5c80320805eb70069f8803408093e5002940801460740800460805093018894806608000a7406740801e0254ac0044,
  0x80468b000924803e082b80b00041880660452740040027c3c001e0861d11000030803c0800b5d001a58807402699001360801acf009084842208bf2ab00002082c8080a1ed000330802c0468b8002208007bb004f2c801e1fd208001e08016d3006e4c801208014590340f8805008005810160a8800c021da000460819f21001d348030080147506723c808608040db02f0488012080a229000d1c800c081c217000404801e0800a6333ccb0805e080004f04c3a480180dab8c0012080039704f9208054080065b0054a880a817fdd800140800b895f5f408096080d64300070c80460802903025e788026478e5c0040059e8c009008005f303f03c80200e449401ce080006708005570334c1076c2001d8006208001f308003d70077ed000411c4cc006208012531ca2888010041ce800180800fd9001218805a081479d0001bc8002080d39300175080040800a7b035a18803c08096a90018f0806e080397d0039ac80360801cf9000ad8803c,
  0x8039b300b12880be01aae400200c940c3000004818006e2fc0010080a240012507fd80398080028133e8588136080006b02d23480ce2eb20000f6081bf130006ec800608d81e70000288166b5afdc000e080089b002720802a06650c00100800fd100567c801208005bf3e8c68803c08000b311fd90800e0b399c00ca08007cf01b42080862067c40082080266f002250807208003b900e25c8008080116900215c800c0bc75e3000004804c080249b00168c804803cec4004e081005d005e8080360801e4d000d14801a08147dd0012a08064023598005a28fd4c00c2082cc4d00056083ea0c8d535000004801c1289f4004202d6f00024069dc8004a02243c0018302524000a01fcb0001e0235a40006080201b000eb8805005a698000c0cab70001e51fb6c001c34d844000c09189f300003c803c19eccc015ed336f000be,
  0xebf14001e080071f2b25a080200800ec3110b6080823b55fc003008000e53e7d4480480810843000b94801a08038dd003c88800c039260002a0800a7f001ef4803c972e2400b208099af0013b080b6080010700ed04802e02566801be01b80c0018080086900fd2480ba08012410b37e8802e080329f002184806e08009a300e65081f801c5a004500800eed02aec08004026fb800144f4f90002e08004c122251c800c0811baf00434480d2028668005a080016f009c54803e0809b1d000fb8801608001671454ac80265606b000881998c0003201b7b4002813a70c0050081b5ef0000c4804608002330152a0803c080023b017ce8800c08002093626d080c00801ab903003080480564c0005408000df033f78802c08012df01b34080122d6fa4003c53a584004008145bd00011480603e826c00a2080e33900012080562aa0640052d885b00084082c84500010880c8,
  0x81a6090003188020348c0800540835c000900807ced000520814208026c300d854802a0848be1000468808a0800fd9415884800e0807bfd002bd8807e080009508000b592a25d0046080033b558cf0802a10000ad0fab3c8024028b6c001407121c0018d7414c00d214fc9800120800b2d44c8ac81c093639c05a202c0b0003608000bf0ea0ac800a0800a97016410802608012b3042b74802e02ac180014059d40001e080d2a700034480060398f8001008144ad00052880120800c9d001c2c807809e06400540846f6f00014480c8091e64003002da64007c080384b01a12480420801aa703aa708026081315700255480180801a8700146c8028028284011a04575001400835b0d0000b0801e082061d0003bc81e408009fd055554807e0800061948870831408007d308008c300242901025e7c0c001e0800841002af8801e080123100a7e4802808069c1003da480aa26540800222817cc0024,
  0x8112eb002bec80020802eeb0244f0801c08000c10997f880980801b5500e3f8823e333a5c00c608001a304a160816e0800c11029a6c802c0ce5940016080062f048cc0804a08005fb0bf6d4803408021af0434f4800803b4ec00367ec62800a610829403bc071f4401da080007108000f102281100040769980020113858005a08798c002e1f1f580062080ba55001f6c80041470840014082eccd00050c8052080074f01db2081681b2e5000505732f00024657548000a3d0b6c002037c81c0006228f88005e08032f9015bc4815c080a421005a3c80de080038b1aaca880b408089b900081081c409ce98000408008210ac7a0834a08546c007c3c801c006e080acbd000278802e0803ebf0364d4800857f5cc004209c66db0000088010069f78002c08000e50130f080727c4f3c0016080004f0800095d26cc1015e0a94fc009a08011052f73f08054,
  0x1e2c4c00486e5efc001a0806c77005ae0803608104290004e4803a08008530648c080021ceab4001c49337400120801ebb005e20801819e7500024035088001e08006cd04e8ac800cbbd85c00300807e35000dec803e082044d00020880ae0c0d281000004829e08001f3035b20815008002831cbd8080c207112c002e724b6001d00804e67004400813eb4262c015002cf54010608000fb03acc880320800833553afc8090080260b045eec807803065c000a838d700012080026b17694c80060254a0002a04518c001e08001cd028230800c08001fd080050901a8690042029cdc005c02b08400b40804679011b3480120800b0307061080a20802627009de48090226cac01da11634801b4080221b0009308072080096b4d94fc80360805713007b6080024e53bc003c053a2c01782d1194001401cf0c000402fb8c00140806c2b0022cc8004,
  0x93d881000014800a080673f0165a88030080380b000978801408006ad1d561080404cedb000060802033005214802a1583d0003c080c12b0017e880180800dab0058f880724be73c003e01a338000a080040f09e5d480a808024b500138c801e2707380024032f4000364b510c00423572700044a0a3a800244a1e800024592d18006a080075515aaf4801e0803b230268688008038938002216b7440056751bf800107bc4f8000e02200c002a081c5df0011f88082204edc006c086a840096080586d01c7d0816a18bf8c0198080169f23b3cc805208008cb03adb88018545508004e080177702724c800209b698000404e090002008002a5087370802a13111400c0b9fb1c006c087004034e01e6e801ce7ea0f401a2022908001e08c297d00006c80320804e190198288004080003b0800059092d01004e,
  0x77e8f0001e08000c70260c4804e2119f8000c080742d0015608056080138b0011bc80840d5a3c002808023c5001c1480440811f8900071c802a08000b5080010d07fdc1004201f8ac00789e5d3c005e0809133007230804205da2c002c3feb1c01542b24440152872fa8000a08042970301748002b49d10002e08a93c0104046e1c026408010b10f823c801652a2980032206884029a09fee0002e184a0401208f853c005008190930004b4800c083050500019c801e0822e73000070804208000b5134df48064540c54000c1f87ec001408004c72061bc800a0259b000120819b8f000294801e224430000e0800f4727a3ac805e022d28000c0801a3501c020803630c3e400180800455020244800c280b5400180800d8b051e348036080018d08397080d402b22802b21342dc003408007c90fa56c847c0804289009664803c,
  0x800427524720805208015831f2ce4803e080bd1700094081da08003cb2108fc811408099410007b4802e01a0b8008c08002d70473b0813e3f053c0246024748041a0683e4001c04f26c005a19108800141ec0e0002e5dd83c0012080052f05aea0801208035710004ec806c0dfa7c002a0c0f30004e08a0240024080161b003b94804a08003d71b4e688018097268001604fdc4003015f45c003ccb56a40012080188f026700805c08016e1006bd8800641185c005e08005d51822808056087dc270000bc80dc1f1c94000e26410000ac25edc800080803871000b488198c85708026e080110525d07c8012084633100043880266f6844004c08004cd00bd84805408a980100002480e622df50028e5591bc01c00800fef30d0a4801812b694000e02b978001e0800b7b00226c80160808f1d00a8c08014080b1a90007588004,
  0x802d4902617c80220808893006eb8801e401b44003c0800b7b0e610c809e0801633054ad880360768dc003a0802c9f0019f8801205b98c0012085da210002a0801a0816c8b00089c80a6a8fa2000300800071430680801e18a92c0018190b3c00020cd1f0001808046b100152080be0900b400240a1fdc00ec08069bb0005b4804e08012d100b528800a08006ad4b77348060080266903b88c830208025cd041fb083d003f390004808650a70000608110055580002408415490004d8801c08008e1048000805a03255c003608000c102e320804e08099fb0003fc80500802a5f00b414804e9584380070081e445000348805009198f3000028800a65c994005008079d900035c801204b5b000360803325000a6c80060836c3d000308806608037f10006048004089496300006c8062066e200006030e0c004c080b08d00045c8074bec15c00360a314800060d5034001e,
  0x800c83141c0c806c08249b3000084812608102230002b886c2080028312658c801608007513535c880440802203013ca08006080037700608c80180808aa3000674803a080058f19ff5080260386fc0048067f0c000c0800c0700e21c805a1c1bd80042089072b00001c8042053380000415e508002008018d9027f388052083ddf900054c809808796ed000134801802837c00181b7f34002408000f1080011b02c00d000a3989e80024080051b0920a080600ced60005008000a708007db020801000406304800127b2f94004408064f70024f4804004829400140803cbf01b61480243cf94c00044de14c00cc0800a1f004f2c800609ea30009009f7b0012e08006fdacc484801e08003a9005938801c0800199698f40804808044bd001b3080180801f85015000812625c194013a0340c000a801f6d002dc22d06802ee080240b007b748120a2074c00282100840008,
  0x80beb500066880040800239116b2080120693cc003208ad8e7000068801c9223e00002083616100004c800c5ffccc0028080052766c2dc801e45e2f800260807207000e54810608132af003120808c080edd700080882d008000490842c880040805abb0006608560080031d3153e0804c601ff800a80dba08000e26626c003a0801115007698805a093b44f00003c8008231c2c00280802b310105fc80200c36f40018067c5400427644e00022022dac0086080217d06ab508004792dc8009e09f015900001480341235dc0038bad814000a79bae00072081120d0000fc808005896c005e0804b6d002dc0803656bd94002c081ed630000a4806a0800b9900253880060a56b40006081104d004290800c085eda7000288806e081c4db00052480280369e400bc0800125010bbc802208945b3000030805a19c43400240809df100e93480961011480096,
  0xc1c74006e0a16f000703edd500014080085d011c48801c0800a1f002bb08050080115f0209f0800a08009eb005d24800808024b500413c80a0130b3c02766db3c002880800455038070846a08007cf0077bc80226266580098027cc800040dc4a0000654e09400060802d4307fa588012080179500e91c801a082d643000970801806a6c0004c05fe68006c0800ab5008190802606f4b4000408016eb0029c48054c6b4cc002008015b5025c9c80120e72b000061d83e400280800223c4f4ac800e0808b13000428802e1f4de400da0c0fb8002a08c8cc001e08308b900081880180801a93000f6880240800161080029303d061001e0c6cac000a080634300e2b080120a890c039608000250bff4080a4028d3800a08d8928014a080006108002dd08eca502180802b9906bb3480a80801b550432d482261b79c800141531d000647c58880020,
  0x80c0190004e080b05e498000ea01edf4004c080220f01d574801e080224f001d8880183c95b800240800a97009f608014080290300110882080800641028ed880860d86740544092b5c00061a81b8001a59d77c0046af6bd8001e4a306400380cfc4c001e08540bb0000a0802208018c102fb148030082362d000ef48042020ad80014174d90003449ca2800202ab8a8007e686bb400060800be1005560801e0800f6700316c802808896ff00006c803c08001a506626480542f276400140891db90001248070080560b001824807a080992900123880c004bae8034c183d20023a080371b00627c83620805bf3002cc880e20801c8d063b64800e0800d690015f88010080051b14296880262e325c0010033b7c00080800e5d004aa480466986a0007e148a6400200b14f4003a06ec7000024144ac0012080003b073948805e,
  0x8000fb70b584807608000c508000d3024e7100200800c9d5d9c10801c06a5a8001a080142f2b68f4801e087473d000038807201cc9c002e0816fd9000be880bc0800e59050f90801008004b1013ef0804808007c300ae6080661053b4000608003ad364ba880900800ed51b295881820801ac900410c80d8080467f001b7c80040800b8d10695c800e080091d00e990801608e974001e09a50a3000018808a091a04004208023c904db50804802bd40002a407d84017008008f933a66c82dc02a67c003408006d3003864801a080033d009178801c08000b50af380802c0878abd000088801c08001fd0e23b08072023e4402480801433032864816c1f382400a892f8740018080157d065de4803269a940006c5ee388015c6d3c100012039b1400285205b40048080038f12620480080800f0d269284800a08010870d0d8880180800e2f0044288008080118114c1e880220800d8d0015b480cc084e75700018c8006,
  0x1fe37000160804bcb00975c805608001f7080021d016e09004c022c2000d8088d2870000f0801e0b1c240008080524b00113c805a08009d914baf080100e7e70003c13f6680006080033b2171f48014082483900006480120805cbf0166408046080139f105024807e0363180012660dbc00620800e2103e530801e083528b0002e4801e08001bb072e98800a080844f0021fc803e080c905000a8880dc08615b30001b0810408020b10870688034080187f001920811c1005f8040605ff4c00f0080248500240c8060bd45e40006080009d07611080320801d71000dac8048080048b0bdfac800a0800ef9002fb880084ae9a800301a090800163cacbc006c6cfabc00cc08002cf00890480bc0808641000eec80ac08028bd010e84801a037bf80108080f4a30062c88012192d3c008454cd7c001611b1d00008080768b00d820804809011fb0000108028080032b021cc081ca8ef8d40468,
  0x80015d08005770148d50008081716d00037480240800493012544803008015c10022dc801e49102000de07ee6c0022080096b001da0802c0808a5f002c0880460808ee700042c827e08000e961c88082b6080246b0029ac80540893761000054804202632800720a5f0c00200809ef500260c8034084db5b00006c809201de78013608008691c914c803c075d7400480801421001af4802002477c003a08001675d7f50805001f4f000b2081640300069c8156080002912b2e080082efbb00042080062300d0b480180860a7900007c80160800905053070802c64be48004c0800647068880800c0249480032080654b002a74800608021e50099088024080403f000a30805a08010030487fc800a0800e35056ef8807408004492ca100803608004d508004ff0092750072c8ea50000a080015d00ec64802408007131b7b9c807e5ec3380180082774b00019885b4024e90006008016d92f4310803a9c123c00a4c63e5c0012,
  0x8052810012a88066080001f08000c50d6eb50164036e5c011208000f10dbf0080c208072cb00342480522b8108000c3cb940003c037a58007a5b1cfc000a0824c3d0000c080145618a8004e0905499000044810e08560b90000e0826e08009eb0022d4806c080474b01d25c801e067350013408001a34152f8807205edec00220803aeb000f608056082b7c50000c481b4080194901ad24818808556fd00002c806a3e0da80056083985100004c801012177c0054d3aa3c00540802e0d0030e4806e05be10000c2084d8001e036bb4007c05c994004e01d4d802a6785b2c02b20800829135768808c08329870008c0801e080115f038cfc80403a0fec000e020ba8005408006c50052c08066318b3c00a052b9fc00080800013106c0c80820800eb701422080300c24c0001208097c300a314803608000bf08002e702db71003e08010392b09f4814ebac61800a2,
  0x80496d000ed8803608078530069ac80422e3a3800b208032b7012834809808004070119a480180802b3d00df1c803a04896000240800d0f009378811c08006650043a08006080974300028c803c03a43c000c08022030440fc803412051c00ba04a0b80056080e0b700050c801c647004004e08013eb002418808c080088300fb9080528dcaa4033c1231bc00441011bc00660272e00106080062f00cb948092080022d00809080bed66ddc03a403064c001cba09cc0014080087108f89480c4046d7c003c08005cf0046748012920ad8000c02bef0001a080032907132c80183c1e2c008a06a6e8001e1e570400121858a8001603228c00060800bb70037808098b9f2300046635a9c01ee24644800c608010a300276480de080259d0f94a0800607c31c00d6c16188012838bfa80004062970006c,
  0x219e10021008001c105ca3081b8080dc0d00334080040978dcf000018801410ad70002e08001d3080035f0102fd004a084743b0002e0800408000c102a94880382e1c48001e08000bf080020b030ab500c60807183008960803008a7000084080015b150d48800c0818ba700016080582d83100210a2dd7003b40800cb50049688014081ee89000580802a080141b00139c8040103d4c0008080982900484c802a0ca6280010080236b0029b8800e3e25a4005808007bb004464803e080026b1fd6e0807808071f501949080189ac6c0002a0800bf5002c748016080170f00bc4080320584a4009c080619300e474802208017b900d320803008002f5bd6f00805408005170088f8800808723f1000058801e325364030446b9e4015208015cd01132081d808065fb005a9080e008080ab002ed081d208038ff01242c804e08049970005d0805a037efc00020843aab000178807c08000e904200080420365dc00120c36480008,
  0x8001eb13d950800a08018b3006b6480480810a03000954802c080361104a3a4800691bc38011e08006170030fc81e80b3cd401a8080353b0233c480060819061000180801e080a6f70008dc803808019db003694809a080ae49004c2083da0800907a440a480540801ca50008bc80242fd19400180801fe1091de4800a1c24c800600800f1715c918800e06df3400404bd35c005a08048ef0050e8800808006a3ac6e0880643ba6f0002a0800b0313ee04808c01e7b4003a0800ddb00de3082c0069a300004057ca800420a6044004e080001351037881100543c800c40804369001860827008003a930c9c08288080189b006c9080481e9720002608008a504c49c8042043eb0003c02ecb8007c08069430017a0802a08000fb08002d7036bc5000e080204d0d2d908006022b7c00040800a6f027b04800e080065b0ab1c080d22fb45c00be24d32000bc183d2800721ff09c003a,
  0x670348007008003d7070a8880f6402e64004808002b3341c94832011e1d4007809262c00460807a0f001e90801e03099c002485089c00840800b2d1fed5c82460646c800c808a90a500006880480802c870021688022082320700006c807a08000431aba80800a0802047002cc4804e06fc900002080010f022a9c80520297180002576d3c001232c500004e09570400307dc524008808015672223b480360801675012288808609ad54009404ce3c01045c766400280206ac00e403eebc006e3a8e4800700805b01002aa880120801d3f004cd4803e174508013e27d04c00ac08005fb00297c805008193b500010480a208035dd00356081e6080085901945480040d5d5c01f4080010f080039700f9ad00120800083286f408012261afc004c1a27ac00062a5058000c0800061049fe0819ab1d894001c080013738eadc8002,
  0x41f3c03be08034970083d0801e089604000c080006703ba24804e14f16000200245e0000c61a9a80012252ac400dec1bf280030af1e280028157098003e08022ed000c04806408001bb03e0ac80200800ed52aff4c8060080156501db3c81a40a65a4014e080f13d0027f080543532c8002c0820bf1000070803c136ad8019608135fd000da4802a08d5b8002608023510020ec803c0803761000cd4801008005cb0d530c806cc67224007e08009854b1aa084940fbd38003c080031303700080161c1874002a309d80004206ba6c009067fa94000e08020ef001fc0805a20750c000a08004071dd7f8803808019a3000f3882ee458cbc01200271f400760f8e800008d5203000d8080038b0059c080360800209008b1c807808b6c450000348022080298f00b2e08060bd13e000200800293006220800a5428ec0002,
  0x800fad00617c802a33ab8000160801d21001f7480060809883006bb8801e9bb8e4001e655c50002c068c78001c0800a6362e440813451b70800c011cfd8005e08012b909ba8480080801c990112cc800a0800bb900c978809e9feaac000c0800ffd2166ac804601fc680020080328d00092884cc01f8c0002add9c34008608094450035e0803c0782980004555f600014043748002e12402c0306247bf00026080a4cb000fdc80300806db10065fc800c16ad8c00360347e0000a081b9eb000204801e44b230001a08002690505dc80300800fa33082f48046080443f0009f0805c081725b0000c88030099a2800160800c951847dc80785ab8ec0020092e0400e80804045000b4c840e9dc23000fcb795e80008084a1800060802ab90aa7c4800c0822f490002e480302830dc001008057d30004d480ae08028030dce78803e,
  0x80ce6500019480ee0801273001fb0803c0800b6548184880da10c69c007208009d900a16084ce04dfa400180804f0700a4cc80107a2374002c068804004258ba4800b808028bd0027a880060ac2cc001e0a25a0000e084e3dd00007480280912d6b00002480362b6b48005628e08c0046085c58d0000308042080017b387c248072514788002a521a84008001d98c004c29ccac001808010690442a480d2080091d00e6b8804a08012370fb33c81d8a9d6c400ce090e98001808028510945b88058223578004e0800355047874800e0801c2d0886f08004047e6800360804b5900e2ec809840acec001c03b46c023a08015b50035a08186080d6030017c482820f42f00036048fcc00500803e57000b84803425f1ac0008080db25002ac4800c19882c0072063e30001208003d71a5604800c9e8424007c080009d080038f08db0502e4,
  0x1354bc003608002a500cf0080d2083f94005679237000a6085486f0000cc806c0801af3064824801a023788000601f4cc0028183e1c005408019c7013284804a08042cb03b44080240800d2d0247d8800c08023c902a76080120802e3f002554806403210c001435ce1c001e082ab5f0002f0805408001991d3188809c083a4410004d0804208099e5004b7481f2260d0800a66b6b8c04b201e6b800460800035068e5c80c0080050bcbf25c801e08014bd01ebd0805a089a5e90000e48080080122300535c806cd0454c00420800185047b408030098f2000060802cb7001e7c800a413f4000381ddef0001c030198007808000530a1508804274196c00500803c53001a8c80162797c8002c0811695000100801008014750023a0807a05881400120800a49003d188028083c473000618804a0800761017a4c817a077350012008037a9000af0803a04a4b40038,
  0x8007c3014a50803c64ff78001608013d904a2bc802a0805e450028f8801e080bee50051b4807280d8e8008c08023330026e0807c0800dc7005c8881be0413e4008e3916b0004808026530009c082dc0964c230000188314171460008e080f7eb00026480069fdc38001e080022d030624800ed1dfe0000608005db008534811a126ee0001256bc4c0016a2a4d000060800c77137f4c8002a657c000de0806ff700059c803008010af1698c4801ea6a3d80022080010d0139bc80260923b83000038855035ede8003c08030d100c840800c0801b410b2ba88036083856f0000cc80208c6d4c00280800e7109c57c802a080d1990002888030081588003e0522f4003a08004e1011c8880029551fc008408a0440082080085d0eef0881bc080b567001800802c0801fe70424b88012080082700832c8078080e8e5000e24803c02a6340034080611300045c800c080671f009a148018,
  0x31b00800b408284d70001f08028083c8ff000060816e080063d12959481ec0993b3500002481d4080079f00ee5c8300080353300bcf480901fb18c003802c2ac005e030d0800200811c3b0003b8802e56aedc008c08173710001048030080b885000194801e083365f000068804c08004c704653080141cb508000408000e90c4620805008006bb54ab4080060800e570e4974801e080091d00c838804c0800da30a77608014080d44b000a2880040800b9b0037b080140806b41002c98801231a414006008060ad00d21c8042a923a000966531440036a6e3f800280c3b580038650dc800420482ec02ec080015b0269c48140085ffb700003481080801381080044849008016f700b25c800e0800a9f0032e080241c61c800220808eeb002934800e0801837001f28802e0dc374000808038cf0021a48016080130d073ce0803808007610b4f50803008099c700b8f08034163cf8006cd6d6d00020,
  0x8043f10019f0809632ff8c012608014a1038348816e1aad9c000ca6972c00580800bf513f86c8014857bf400a2027e080046c7d5d4001a0802f4d08b258809a08023450e346c812e0800dab4bc448801808011f50024988052080d29d00279c80c2080095901b3e080600a79e00066186c4c001008044590003e4800c0800bc31f8b6480020800137011c088034425d30001a1807cc0028080071f35217c8078080015b0189fc8012080006706e47880fc08001750104a080bc0a2d480046082d5330000e4802008002bd00a924819202a4a8025674b74c00de543bd002060800a750544fc809a08090df000570803c01ee280038711f38003a3c9a8c00c273f5b000d8081a1f10005c080c00800f0701aa4080341d1c7800120800ae704f86c806c08043af003ef48014080144d007b9480183ec854002e3ade08005c081679300073080ac0446b80020,
  0x801271008a64808e080006b179448808a0806779002bec81700800595058f848012080402b0490a080483edeb00012080b80700622c8078670f94002221c1c800266fa9640030080010f0b102c80f0080064933be8480de0800511008b10819832068000040815691000198802a1eff9c001e0a4aa800bc4fd3b0002a0802ba30067f4801204389800940800bb9001590801208153af0027b480180801b3703e4e4800621fbd00018080319100edc0800c080ebc100010880860817b5d00225480e2080015d08001a303f2e903b4084a9470001b082cc10d6f80010098c943000018809001b6d8004a0a5184008a0800fd3241210807221abbc005e0800047053a30803807e560000402cfe80060080050b1ec9a8803008000c508001c1012649000808008db0dd9c880128616dc002a080341b000910800a082b1d70005dc8044100004969218c80180ea674000a33435000321f4944004e,
  0x805b0f0093588094080112d08ae108036583164003e08043bd00080880065d1ccc0066080470f0362b0801c2c143805ea032af40004081b877001794802a08002cf0182b8800846a9f800b825eb88002a080254304a10c804222eb100054084d8b500040880602fbbd8000e080653900bb4c800a082fa9d0000d8803208001670800191017f2500060eb898004e03b2dc0070080066504a574800e0800727047030800a349b840090085e0930000fc80360884d0004e08a80400a8445d4c010a08000650546708006080059900b914801e0846d71000118800c038b70008e080009d08000c703cd8d00e408007f73f02c4800c058b84004a0802443002740800c08000bf02a3c88034080008308000e504dc410138080332f034050806c080096b02cd48808a080a59d00021c840e08cce801640801c7301c88080d810b35000040d7b98000e0803ab701bb54800a083f3850000488084081c43b0000f0803e,
  0x80c93d00248882d00813627003a2880eaa68d34020a08526f300014080ae915af40028634efc0008082caad0002a48034080004708001f3436efd001808016552ff9dc8068650aac001c02277c001216e240006608938ed00003c80140d8554002819a424000c080024b0857348024080d7b1004d04800c07128c0096092a1801160807a0f013d3c825c02b5540264208b8400c6848e200008caff30000c0817d8004c08005fb00c66083980bfff0000408135370004c8803e0801f4b0055f4801c1478ac003c080856f000354801a34a8b80036712d44001008026650006fc802450589c00142dfdf4004208001eb05f7f8800a02036400a4025504000608007bb437060816611057400060828c790005b88008080041b052838801c27f9c0000c3370c80062353eb400840800a9957c35c820a08007f7006cb880d8,
  0x80794b0030548362080030500ac908034080a7450003488002248ecc000cd930040018087e91f00004480241d13c4000a080176309c84080560a1e9c50000148046c3ca08000c08006830057f0805a0505a400122587080032080008b1fa39c8070cf8634007e09f70800ea03b34c007a0a5fd0045c03ca78005e080137b144e04804208002e31b21788062080273500118480842461ac00b4083488f000154828e0801951247b08801008000b3015888801801fae80024082ec2b0000f0803e0802a13000fc4801c08016e1003714808414130c00020800a3179de10800a081fa8700024c80a445500c00343f5d540018080052f962934806c08008510035f4800c080bf8700186c80300800de50df6d480122ed17800143313a0008e0800017139f44c05a08100c30038d0807e15e13c002001a1bc00a006dd94004801fefc01867065180098,
  0x1fac9400200800ae500cddc803c09e3cc00340800e8f0d5324805c080036d587554802236d5c000740767a8001c2449200014081f9db00128880420807bfd0006bc8010084d5f7000054806e0802fc3032288815c036dc0000a0813f550000cc80260809acf0071208040080024100c5a080500800cb500a54081d2c9f39c00cc08013ed0060e483200802fd100df4c81f00fc06c003e0ba4d8001008007ed00ad288036080042720ef5c802608004cf1cdb30808276acdc008c0607ac001804376c005e08162a3001a28801e01f4ac004a47b1a8000a0a5da6700000c805c080387d0168c48060285b2c039c2dc5d4000a08035d507b360801a0800515014e4c801e0800025080010f1b3731000c21d4980010042288007e02523c000608756a90000f080180800239a02c00804286388c0020080563f00b4448052081dec1001998806808114d3002c48800a982f8c0090,
  0x3e72c4000c085404001806957c000c080040708005cf003bc5003c1000a4000227a3c00010080327b0034208006184884009608005bf1bcac8807e0800abd00b784801219da18023044fa0800dc082d2870005d08036242e74002608014cb041f78837c02b08000200874ed30001c0806c0801c4b006ae8802a082f6470000bc800a08005db00b100805409d3f800200801b25030188806607bdfc008e081ddd10007b080a808007d35494e08038080210d0007108034080ae8f0028c8803008005b3006b88806808012b9265588803008054f7005f78801e1965f4010c0800bc304844480c0082b88300047480b60cad6800ee0800bdd0033cc821c0815661002cc480205534fc00880d30440038080724300488c8006086ef110000c8800c05764001e625757c011208037c90005d08120080164f00a7d080680809cd9004dc0808a082c01100046480282da584021e035c600022,
  0x2cb78047408005bf412c60801c1e8aa8003c08308f5000090804a0800a3d0146d48016080d63100531080420800061080049304b5dd0036080152900ab00805a0800f530c0d2c81d006640c01bc04708c00d008025e1052bfc800e0b3a28001c4c05c000428f33640068023f74001e080074b1379b080160805d65000a5c801e080622100670880120a3d79300000c800c15df44001808008050037a4801408068e1001a9c806419b5640066080011b015ea080321524bc00340800269080028d00a1c50060adc2740014154aa4014e0352b00242091b45700001480ea08028970024c8816e06467c0378080ecdd0002ec802408032b700259c800a085aebd00015080380802f510173e0803617a614002824ba0c001271730000d20801d390015fc802605c9900048021b8000161c5c0c0018080075541c8bc803c080a51100b2a4806608093b3001860803008000613172808072,
  0x80a0010002e8801a0c5cec00462b80180072023b8c00323c8950006a081ac69000bf4809e08734bd00002080640d5b58013a02bb1c009c08007bb0039ec838417d85c000a08124070030f08032ab1ccc008e0800829b84d9080500800595003c50801ea41dac001c080650b00c87c803c20b88400720800d6903102080da2348bc03001f28fc0006094c7230000208010080007f095c40803c08d31750000788066080296508cd3c803c071fdc00480969fc002403da0401260aa220003008006bbce7300803006e0a0004e0801835000e9480067f4898001a2b1524001646f4e8006208005ab054fec807230f8f001c6082298b00081c80cc0800fb503012c807a0800ddb002438801c0da9a0005cd3ce98001008011390090d8800808033cb0351c88054467290003c088360f00005880100828e110001c8806e0b4a7c002a,
  0x8018d7026ecc809608010931357608066080063d2c953480b409b625900001485c8a9dcc40012080062f1f4bf8801e08003d70089dc80966af290001a0806e8100040c80d00838aad00006c805c021a6c00362e15e80010081ab43001f38803c06fb40007408008ef41f438801c1156e00006080667300054c8026681038001069f7980092ca96dc002e080020b051018801808002653ef4a8803c95df0000440802d1f0392788154080062b4ec9f082be0255b40006d7b0680012080750700266480020800727002da080340ad8c80648442ed8006c0c80d000205c93b00004082c509000498800e081689700016c8010080fc4100180c802c080102506cb84800c054574001c2a0a5c002419e8f400ce02c9c0004e2db6cc003609dd253000008801e350324008a37868800a80800049080023909ed0900e209e22c010a0800a131651c08004,
  0x1866a0004c05c2080024080243d04ec00800c080048b003828800c227cd0009e058ff4001202b390000a02745c002c08004694149bc80362a6938009a08003cb8395a48060081e29f0013d481b05d2ab40026080009708002e707b489008408041f9000b90802a0f16b4004e0807edf003200800a080321d0040ec80500804553006d4c801208030290037888036080a56d0012ec80ba08005bf0743f884961a3f94024ccde4d4000e08015652006a8803608006d326d8b480280823f5d00032480243f4f5c003005fa2400149fc6ec00a2080a6cf008dc8801c08008c30048608006080035950f64c802a0800ae5001e00802c132d48005a426884001c080021d00f3e480147ba95400840800a6300dd9c800602a580005408018350a78e8800a12290400b00800f4f00283c819008001cd02ea7c80263b3bb800060801231001ba480461dade0000e427eec003c,
  0x801d530008f4805a0850b5b000030807828260000320800bb989986c80ac08000950f3cb48036046ea800060800713002d3c802a979968003e0801ead06608c8082540c48005020b618007e0934797000014800405b164006c0c612c020008001a535194c84200801cc900184c8046080123100a23080c6080003b0f516c800ec32d58000a026e2c0012080526d000690803c080004308000c503a4590002b9262400940800d870260ac801e717ff0003c08290650008e880200373780070081e72d0006a88038528e3800340800b5d006d8080b04bf520002808015c1003f30800cd642c8005c888a00006a0800a490ad78480cc09eba400080805bfd0003d48046300d680096d1c25c007a21c248027c08007370180a08036084846f0000a4801001b38402de0800557073c18806c155cc0014e0815ef90007ec822e0804c1b006f4880200362780054,
  0x800c83082f14800c0248ac0048080010101173c80a4080e1fd0001948034080b07d00128480360805f27003ea080183ee71000360803a2b00f7d48038094208d000034805412c65c000c1f737400ae06c87800b808002e34c84c8804282f38c00ba080531d0231f0813e038f34062a080142105988080140808e1500a6b8801626b4c4002406726c002c08000a302ba44804207e728001e73ea640010092a24001408001df15e0d480360a63e800640814b8500369080380830e2d0005208040b1dda000240e6238000628745400207c6de4001c0801777000a1480500804d650109dc801c4ea47c003e5dd040004e84976c007c9af79400923c9ce800a202b9e40612355fa0014408057470003c880780208d8000418efa00032179ce4001202eb5800160779640002080035b00bb488022,
  0x8021731458f080561ac5fc008a0800d3d14a530809068d110001629bc2c007201a880000c076ae80002019eac00661ee828001c0acb60004207647c00240800241041e5c80d20800119010c50800e0804b25001ec4803408073ab00f03c817608009f7009c808178021b10043208006110065ac80b0080010d080033d0394050034080068503ab548024023ae4001a0adae07000008801c08008410149d0801e080568f00426c807a08013f9043280801e080247903658480400800db700e97c803829252c005401cf94000a08039910019388018080074b01def8807a080c17300025c80f008002ef050eac8012080946d00095080240802d43001318802e0802777012a74803809798a3000014801e082393b0000a08016097cec00ba080046901cf80807e08000b501f59c80800597dc053435927c004c2efa04004a4db0d000400800dd50037b080505a14b0000608037450017748010,
  0x80099ba465e080780802ce1054ff0801402d0e807aa081e6d90007c480a8c0b81c00300800139080021d02a2ed002808026cb0062ac800215f070000a12efac0008080002f05b93c8004080a88f00ae3c806c080378d04119c803c995694001a080026500e18080700801999151da0802a0802a730c8acc802a4b5ad8003008001f306c7388006081434b000f2480240248340024085355500003c801e5fdfc000aa0868e400160800c2f001d40803cc641b80056080c7fd00037c802a0fe99800043d77c0008a0a23d2f00000c8038080028d02f98c802834e3fc0048080009708000f16069550002188858001612c2c4006008006c51d6a3c850008068ed000b2c822e095251500001080a206db64000a08003a10147a8804e0800119095c4c8050082083f0009ac80400804879004dac8116c7e4d0005208010a50134c48038080115f01d0bc80060800c83007c30800408002514898b88024080327508b6e08078,
  0x3c58d40018081a91b0009fc807808004a90155ac800608009eb5fa2d0801208005570044c4804207c488007201c1dc0006c957180024174030002a080064d03f984801222738800301bfd08001408010b101c370803c5894f80028080e893003fd881aa0affec00060800e712d82c8806e0800f174247e4805a080040900390880c0080480b00578880ac0800c8918e94080ec08040bd048ff8805e08000c7080018d0d8c9d0062081ad3b000a488076080316d07f47c800c13080c01f42836b40006080f269003af080960bc129b000004806a0580b0001808021e502c040814aabdbfc003e08191110007d08078173540008237c74c01e803215c0036108080000c080029329133880d8193d18000c09b4e000280801ecb0bd93080024dcd04008808003f5505e24802c15580c000a08ab857000090803c08077e9001ed8806808044a5002138806a43242c008a,
  0x80030134e5e8801801a5c80018080311900c6a8806e40fbd4000c77ebd40022080051b003810802428ee280006080368b024aa480a21b59e80014466010005263e454004408017ff010a8c806408172790002c4804ecc2b80006843a57000540801b8300306880660801d530217dc801c02d174001a44a410020208008c3235df480de080139d1628d080f208044f9008fec8544362acc000808002870492a4800a08021f50bb380804a02e3b400461108200014081f11d0000b8801c049200000c08355b50002e8800648210c0024093ef13000024802c05507c00284b3ccc00e6030860009a0a4db400bc05f744003c0803a40162083f2db0003f8809a0603fc003c084994500039c801a08052150042f8805408072a3019d30804608034010011c480926f91000202080123118d02c80ec081ce9700010c8258585fa4004c,
  0x17ad540046110fd0003e08032e90010e480c422632c002406a614003c0802345000c24806075e874001e08001af1ee3d0809608000130bbddc8026080042d0618f880be080a1ab00063c80d40807a9b002ef482e20a6eb0001606c78c00201c1c0c001e1b80980006080028302624c800a08003fb39c348803c576870002a083a1d7000294802601f790006408084f1001b7881b281379402563f2988018699a0d400260815343000860802413e218001017c9880018080004f249918803808008690115a8801c0800af100f2a080560806a93001a5c826a0357200088081212b0027f0805608011fb135e14800a0917661000030805408096a700a2d880d40802113002f8080227fa034003008013f3071424809e5bc16002880802fd10026b083040c76c8000c3999300032636d64003c08027c10086cc800a03af8000080806ff50004108004,
  0x2fc6e4001c080082700e25c8012080005923bc20801e01c50c000208a878b0000208010080003b19f98080a4567298001c080010d1ca7008002c1de0c008a084f64500039881420800a979472d483a406c134000419aff4001408002950407ec80240a759c000a0876d41000030805a0806751010ee4800e49a8c0003633f64c0076080a6490018d880cc080666101bcf0810208011e700a0d4803e0800a136388308078080abf500bda080960802ce100166481ae0800bb9141c188068080be8b000b78800c080f7eb003bb0800c08085a30003b8810207fabc001608083b9000738801208780e300003c804e080062b0d0de8815808004a90841b8807e0803f7900221c849c0294fc002408003e5118eb48078080a9c100060c80060425400014b7fe08004653307c006c0800ae536b484801439596c000c080bbf900123480485f43f401ec08000ef053cd4825c080be2500261c801e0800fd920cb38803e,
  0x215d0c003e2cd940000a080089f7cdea480260800223125260801005b740001a02669c004808001f301342481ec05da6c004e08001150450088058c43128006c52f980016405a3b800280804b2500eef8803608205ab0002c4801a080018d08001f7009fe9010808025d9046228806a6fc66c00e0080399b00202c814208000bf06612081104c378000a83cb27000cc0e132800043eea7000420803983021984804e7990b0002a2999f400380817e4f001784808e08005cf007fb080380800b1b0058a080405680e000e6066afc0184100006d02a95480aa080001d08000e30bb199032e0972b4004e08c580001411afb8001c0801f0d0122a0802a08062dd00d74c801a283f58003c08015d70ff4a0801008000d3252f0080b408000fb08e9f880240800e5709c09080a20800b9b025e6c83323792b80004075de0001e82b354000e075b780006,
  0x80078d00dec08012080095f2cdabc803008007db00d80c80840802c3900e04c811a08059b1000a808012292d7c00a293cd98001a2e0d8400040800f250f8f1c801e08006d30020a08024080006502a22880480800035249ca880440800949021c4080466a8684002a08000e903b6a08008040bb00022080049d0557ac804e01e2d000a20803079000abc801e2275500002080384b00289c80123949b800c00801d4b001138804e8bf3b4001098337c0056080299b023620881408060df0106688030080028305f1188054d96230007208004fd05aa7480060800fbb0096c0806208070e5005af4801e2b84c0001e052294000608156d70003588006080d39700065c801e594a100018068c00001e1f2cbc0054bf0d040024082414b00073c80540823bcd0000748006080005308000e503a0a1001e08015c10810ac801e0b31f800340443400014081e83b0000c8804808002933fbf7880a6,
  0xc0acc0042083698002e08b1f310000b4826aab1ae8029a080bbc9003ccc800e08005e705bf4880240801faf009cd08114083052d0002f880a2080224f00a05480426208a0004027cba000502ccec000a008000b308000c55e2f01001a490e5c009c081c9e700077c802e26a6d8005408000f16c0210809219e77c001c042c9c002a0f79e0006207717c009008050c90005fc80583bbd340008487964001818b494003c0b0404000a3fe88000380800cfb00a6f08018088b1030000208042080098509c40c80a2080052f0c50f88120080648d000308808e2666dc004408031030019cc822c0800bb70d239c8014084027f00014c8004d0ad2400020804855021ef880160ae4ec003e08002cf6a940083120808acb0003d483540608540052038730001e0803d6f00051c8032080067f02c4d08004080038b74a70880140737c0001008016e1164ee08030,
  0x2b727400067703e8003c080648500f900803808a11000940800397304278819e0800239011f4c824008006552f7c0c8054080c89500708c80384479a40018080bb9d00ae8c80060800b89554d38800a10000595c4534803e0801d71006ab880940526e000020809c670019b4800c086b3830000748064081f9070002f4804847880c00aa08001a3080031300cc69019008069970082f880c208042970047d480240800f6701244c8040042f6c002048b9e400120800d79001e088066c6c8d4000a080135730c0788020048e08012a08008f90077c480e4080125f11f25c856a0802f410012d880320817f51001f6c803a08025730056a080200b3960002826f91000440807c8b0024f8808e0801a05210a8c807806486c0018084fb8900009c811408004cf0082a4805608003550dff4880dc080002b080015b1539c1000e08003d1bc932c805408014e707318c807e080000d080004333958100060693ac002a08b5a0000a081d0230002dc8038,
  0x8012b5001630805808001f7080027707b5a100aa0809521001534804c7c13c400bcdafbac02f80801bd70008dc806c1e1dc4010e08000c12acc18808466b790002639740c0034080056501e7a4803e2753e0006c032a08003c02a47000dc080b08d008a7880de06a92c0186467a90003c7804f80036080b5690011ac802a080b173000168800e0801159002bc4800608066cd019690802a08006d3012d3c8060080217d01f2f48060081019f00047c818655d5f00222082e0cd00006482820484d8003062d42800540811527000bc0801c1030680080094bcf9000028802802992800020804bad01a4f4803a0585c000500804c1b0055a0801628f56c007aa95b80007e3ec4ac017a6e1f5000e803cb4000489be110000c03a4880036080082704a904801e4f02f00014080774b005e288022b5b924016a08127b700011080d6,
  0x8000c508001010aa70500840805aa9007f24809409d06dd00000c8026080041b859990818a19a25c001ac35758000c0a48f0009c0299a80090156bf800a60801cb70016d4802c0800dc900238480a225555000beb67324006208003fb810910803408a7b7b0000488074ae5f60003c0aa52800648d03600020759560013e0a0b0400900801d4100920c81da08005bf006430820a0800371067804802808000a3041d848464207874002e080c03100052880300801df509f8e88024050ca0002407f878000c08007e166e6408096080d54900026480240846e8b00045c80380800d2b4ecc748028097669f00000c80060803259061800801e0e649c000c08000a708004cd02bcbd003e065b70002e0807dbd003d2c80080800a8b00311c80ae080a0c90029a8805a0801fa5003e9c806602ef8800101a5ab800020800e3b0228c480a893083c00400807b3700900c80540801ce1073704803e,
  0x3d374006201fe5800040804c0f0048c0802a080229d126cb48042080b903002aa88026080014b033c4480060645b0002e080064703233480da0d7b00007205472400e80ec93400800806a87000eb4865a0393e800100801297012b2880c2080033500f2b4800aba8820000e080089b063374802401ffac0040825d8c00c6080052f003b10802006bff0000c0806ff70004b8805e08067270038dc80065ae07000a808008ef076e00803e0a618400100801a210013748066081556b003468810a076b9400ba0800599ae7a508022080082100458480360baba0002a0800425012e048006080001d0800199d0d401005405afd800380800061034af88294080d50b0080c08388081a4a70007b08006080c91100756c801403f14c005e38c7c00008080ec21000310804c0806df70003a8800c0800fad000f0081b0080096b001aa0802a080033b0f7e9c804e0802ccf0424b08024080041901e7c8800e,
  0x41cd8c00ac080315d002d0c804e08069a30032a080e00abf20049801b67001da0e8e64001808944c00160811ddd00096080c808007510039d0801208001a52876248004023d9c0006080035b015678801e0f51e4000c0802287080bec80084ba19c001601ee88001e,
]

theorem S0 : RSFrame.seg 52999699000000 52999699997774 0x410400000110500114000114100000414410014410145144000011150015411055514000545445451445550410401455051151445510410410450550514440455514145554415515411454511411555554554550405014551541401515145454554551050554551055415501554551504411454554454455110411554015441511554514450515055455514554411455155155550055010455555414555401414515551555514454414514541450555515410504550455050550555401415510451505554055554450451511115154551500455514545551415514505155514551515555515510140454450555554555511415554515554514551055415544545510554551045555515555511415515555555551555551555554454555555555554555554515455154555555555555155555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999698991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52999699000000 52999700000000 52999699997774 0x410400000110500114000114100000414410014410145144000011150015411055514000545445451445550410401455051151445510410410450550514440455514145554415515411454511411555554554550405014551541401515145454554551050554551055415501554551504411454554454455110411554015441511554514450515055455514554411455155155550055010455555414555401414515551555514454414514541450555515410504550455050550555401415510451505554055554450451511115154551500455514545551415514505155514551515555515510140454450555554555511415554515554514551055415544545510554551045555515555511415515555555551555551555554454555555555554555554515455154555555555555155555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999699 * 1000000 ≤ n → n < 52999700 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999699000000 52999698991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999699 <= b) (hhi : b < 52999700) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999699 52999700 RSData.cov b hb hlo hhi
