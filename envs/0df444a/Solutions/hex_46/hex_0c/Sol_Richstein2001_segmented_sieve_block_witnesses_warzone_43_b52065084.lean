-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065084
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:25:14.391483+00:00
-- url     : https://prove2.me/submissions/44101986-a7ee-45d8-8ab6-cfeeaf418702

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065084. Every even n in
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
  0x805c2f009d50800c08032ed003768801230ff54000c080b3f900090c8050080112d03bc4480120804031000878800c084e2950002e080940805fb301ba68801e2d50c4014608014bd000f10800c0801613021908801c08003b90922e080141020b80388811ea8004208000e308009d900fc25030cd7528402ca083f6710000d8803eb27204001e080013301a2408012c838c4001e74dfa0000c0801b250204f8808808000bf2fcbc88002177044001c0802ce109702c800c18000171d42c4802a02d5d0009208007570073b4804e08001f3015f508028c30a80003e060eb400220817f830000c080fe2278040006083ccf70003c880282a6dc8000e15814c002a01ac48001e10390c001e8cfc800004080095f03f0d880080802b31000f3880461d7834001464ce5c002ab25560001e08069bb0002ec80100852c310001a48018520164003803b09c1636,
  0x8008db00b280800201ca840118080f60700648c8026080003b348800818c0374980196c84aec01bc0800d3f3b4dec80cc1ab2e404ca296e8800182d10e8002a0800ac1038c8480160809a570006a8801e0800125083bec8008064ba4000c284504001e080036d0260c8801c4557900012100001f4df304807e150ed00044080bd4f0002c880280800f4f001848810a0815c410000c4806665583800401a53f8000e0608a4006608008bf0023f0803a0801583000cb4803e082247b0000a08048075370006678319400e2080001f08000e9673a41006c01d2980728d7f57801e40804325004950802402b4580030080c3cb0004f8801808001370bb2488024086191b0002108032044b3c00240803f37002674801e0803d97023968805812565800140853941000170801204a11400300239e4003670d980001c0805cbf011f58802a08048b900051c80d2,
  0x80b6830003fc84f80216cc000208023510443a8806c08008cb0247308010080c4550001b0803608000e50141e4800cb8d22c0012d8d90800a20b23ec000e2ee278000a084298900014480b60803d0301632880406bfdd800bc4a26f0005a137dd402040d4e4c00d21098b0009c03fd48024a5fdf0c002c075334003a19e228011002297801c00800fa303df0880260b4fdc00c00801499139e748010080062f34f9bc803c125ba4005408018ad00afa480060800b3f33eee080320c51ec00220803ee100100880b001acd8003408007b5007cb0806c49a898009c0800959003ea08044019f5800be174e34027218000074971c8801e080058f8358f4803408005bf04034480020800f0d005710803008cd7000f4080006b080023322a8c90060080257300ebc8802c0803ed702d3b0801e08005cb004cac806408013ff073b3c801e080be6f0060308018,
  0x81b36b001e18822a0806971000c8c80160800cb92feab880120914e53000024802008367e700026c80340802a730982d4801e0803f3d01d8508024037e4800660800161076b24800c0800c2524d404801408405fd00013c804e080819b006d6080d00a7f4001740800ffd09de18805c0807d8d0100608028080153d15d050800608022c000208003f10233c0806c09ec3800483d3a3801ce0817ab900037480880a6fec01100800b93154154813e04af50035e02592c000e12f2a80076080009d08005d5016735003c08038d501c6d4804409852ff0000148048085f7c000a3a4268007eaf2e4c00180532440038080085f39e254802e08012bf06cf3080245696b8007208050fb003054805a55ef9001160be1c5300000482d64e8fa8000a702b4c001e9299e8002408030370006608014087e4b70000b880040bb410002c08023dd08ae38802a7f4ac4006a208410005a,
  0x10d04400040834540080c1053400040a164c007408006850060f4805808006bb0903b48098080e143001b94805a084ce85000050808e0848205000114814a080029359b38083440eac0803883d3e1800b00801fe1000e1880de41d9bc004008012291484ac804208001bb03ce88801ea0a76c001e08000e3023cd0800c080605f0168d8803c080052925bcc080200806f7d0006808010574c20002c08006476e7608802e0812e3900021c8044080197900155c800c01a48c0018d6c754001c0934dd700000c804e082c719000078807a08000a70ec41c801c0fc8dc01b80996add00001480340801ef716e0fc806615c2b80024080004f034e9080184101c0000808005c900f710809408006d30271c8802008007e1061208804e080312d000ab4802a986a580006086c5e100011c802803bdcc0038080296900509c804c081136b0024cc805c080002b12cbbc806601fd9002e8080115f34b0e082a4,
  0x800223006c88806008004a30131c8802a0f318401489ffc54031407a89c00be0803f37001260801a3fa0f400360800ed5007840805e08006230094ec803008af9a300003c820608006c5068fa8816e2b4794000ad4d3a800303bdfd8000208001eb08005ad00a4a5001e0800c6d02acc8804602b11c003c039e940012082763d0007e080480e9670007408dee3f000028800a081f58500038480c821ca64005a080ba7f000370803a0a859400060677d00008080004308000591db58100460892d8f0000fc8062080cd5b0029908028036ba0001e2857bc0050080f7510004248162192640037608007cd62756483501099b4017e0800f430c6318808c080071f004060801211bdfc0040080050b00993c8012150d380026083dafb0001dc80180806b4100823480840809203000bd4800a080074503e340801287aaf4007e0800989015a20800c080003d15fb58800e081276100127c8018,
  0x1cbff8000601fe8c002a0808b070005188006080008303e2b4801608001c104fa10808a09b57400540800617047c94807808003d102cacc8026080010d309e1880a80842d3700005880b46bfb6001f608000c72923a480980453a401361db78801c80800bb90213a880180806d7f0067f8801a080eb8500136c800a0804fbb03b25080200801efd1402d080ca836f040050023164007608009fd0129308080064b5000720da4dc0042096178016008033830037c8800e0800ac103c8148030080038f10648480d00faa64008a0824e090004c881ec1665c0005010002c5061120807053db40002062ec00004e08012711654248052d5c84000680aa7b001540802b130018a880ec308e10016c080071f0065e880aa080694700868480040800dab001ca4811a750ee800240800061080006d03a5c100ae080524b00090c80b00a6004000409503400500810585000814805a,
  0xaff58003a1481dc01fa0813b8b0001f081ce16b0ac0022223770001a080047f005e2480120810c79003758803c08007e10068e0805e0800329020424804805e734002408103bb0044ac805a2e24f8002c08002e30e4c4080c6738f4c02c48ffd0402a603dca000061bc37400040615540042022a5800300800b7b3d1838800c0805a4d00045080960800e9b34292480542b8ccc0006080c9370047108054481f08003208334c10000ec804802696c00460800b3f00f618810808001f708003730278e9006207b00401de031038008444337001104023500030080fde5001930800c1a97c8002808021d700a21880300800641021888801403bb40003a5cad14003008268c90000cc81626a4478005c080032b023d10817834350001b66334d40078081d0030000fc814075824c0036095f1800102763d80038,
  0x1823e8003c4d2f5000e612b7ec03e4080a2a9009e2c80520800e75072df8801809af68010203e0040128080399b0018648042033cb0016e09dbdd50000148022081c36100051080260d0844000a0808c6f0005d0801208021c7024cfc805408f9ed10000548144980754008c4bc33400dc080189b0021b4815608020ef054f60800208001af08003b300ac55007668b5f00014cbb588001c08003297614908032080d103000afc80280800f43003e348024023cac00300d920c00f609109801fa0802395002dec813e0a544d9000008801008017bf1b3948807e18dcbc00260800d2113e410802a0940f4009c0367cc001208004fd08005950072410070080041908f160803c06e1180134082ae21000200832e08019cf0d59cc800608008bd013878805608579290000f4803601a480000c093abc700002880280800095086538802a08018a7021a7480420806511000cc080420593640122,
  0x8008a500227c805813b6cc00320801d4102e47880c6080ba29001bc480d60a1b5005524e81240152298dc8000c0802be70006708012080179f006adc8010326de40002081dd77000b6880283780480096655194001408107290006a4804608006c5008b388036080705700057c803208042dd00729880040800f470017a080980435d000040809635002c58801a08000a308005170541dd002a39bba000666c4a0c007c08004c7005a6c802a080619300061880c00800955076878806e66033402c408038e300760c81b00800dd3002c3c802808023ad049d9480060f097800a202ac240066081056700037880da06d81c010e09bac800e4082c1a70004c0802801c350015e0823cab0000bc800c03e5940118080155f04626c802a0806a8d01ea08800c7a838000380808d01000f50801217666c00220802a2f013788806608237d10000fc803c01eb94002c5d8e6c0112,
  0x823178000c1cbc20001e02a8440046074b9800ea080402501afac8126080a625000d68835c08a0c7300008081562a13c40006073708002a08043e1041b0c802408029d7069a2480ba0802ccb091dd880580800fef281238802a081cbaf0002c4803043cf8c00480200f4001a0800137025850821c08003d1482e48803008188ab0021288006080019916d11480360800aa9004280804608002b30800377021b1d001e08029870014b8803cd48d40007a08001010541b4801c1cb5340060b8199400aac28100001c08003730041b88012081604b000dd48012b9b0800006098afc00b408009ef002afc826c145c4c035208000c108000ef1d9e510054178278000e0800ad93a363c80b23ea558000e0673c4004005a18c0006b6d0c000420805c5100146480843978b40060080c64f003834815e080a331002848801609178ab00003c8014045f4c00780800cbb07bf5c800c,
  0x74a534001e080c06500031880500204880012080021d0b3fec801c029eec0068084702d0000348156cce21000b8080004f02ee60806e032cec001608777bf00007880ae08072fd00057c80180873da5000054804a36a978007808eee8001008002410ee578807e94e5f400e40809fe50008c48042199aa000f004158000600303c000140219c8004e080f8210023fc8006080010708001a514c4710024080429d00248880a6080038b0099fc80b4080df1300297c827e486148032a067864007001b24c00860804393015728801808001b701985880881b7ae8001208002695cdb6480201cd14c00460560e800aa04e86c0006081abeb0007588126080aec500958c8102756cb8000a080535d006ad48078080cd8100135c800c08a3bd100006c80360849db10001b0802c38c698001c080021d1890c0801e0800a39001f2c81680805afb00030c80180805585002d248026,
  0x800b9b001c4880400a79e8000610548c007208270710000d88144806a3000ea0fd10401109d07540204059ca4008a0803229030b808016081a605001a7c802a080188500090080060804b3b002964809c08009590bb764811c0955c4b00003481062314c8000208017b9001a84801e0802beb014b7880280845b390001c880082a5be80046cca86c020cad66bc00a85644b40082080745d002d60802a0286ec02ba3fde3801f2466ff4001e0800377005668800a0801d7d02db04805a02265000720810c9f00305480ce026b10001c0800517050c28800616185c010a024ec8001201fce4002a0802cdb0141e080ca0801d41008a548098028e6400a602e3b0000208013491b6814808210fd580024080010f080064d00d081014005e40000ca080443f00a014814008005a70eee1c8226128d60013a08516b900025c806c082580b0001ac8028,
  0x8031c300089883b4080ba070002f08072081ea5700016c803c4b67cc0016080c4f700139880306a378800060937b6900000c80680831469000074801008005d50d26b4808c138164002a080246b000640800a1055f40054081f4dd0015fc8060080f70f00056480120802275066a208146038eac004eaa7088004608202c70000fc834a2cb8f8007c08001c9080037100d9e1000e0800251008554800a085b7c90000908012466cd40054080006d080009d024475002cc9bb24005e0da19000560801c1900086c802a7558f0000a71799c010419b89c00400811fe3000264804a08009590455e0848a09d4f400200389a40024065d94000a0712b00056080397d0283b480301b0d6c0052080004905d3c0810484d79800c63b0e3c0100080028d23423481a607012000360801f9d05561c801c01c014001a211c5800a0080017f0800337030ac9000608032b7002604801a,
  0x82650f000094801e08346670001a88024080179f04100080840802807016088806a0800b3f16fa34836c06a4ac0056080125f008f20800408001b7019d88808a080283d00ce3480080b6cec0036c1d8a8001008008219c2c28800208002390118c4802808005cf003c9c80060414a8002408001cd08005fb00e641009208011a501f66c8030c82604014a792da80022ce46b400ba080d2bf0050108038080010f4192008042597c5c024c0498dc011443a374037e080006b05ef408016c2ec8c003c01ca340170267964000608003ad080043f010011001c080a9370010088006080d387003a2c80421ff038002633442c00300801727023014800408015d700258c804e08021dd001c38801203ca1400441752f4000a08005e703dfc88036080874700603c8006080052f00fae08072072fb400600800fef00779480ec1cad940148b131d401865e1c88006e081244b000b74817a,
  0x891e9b0000ec80404b3f3c02840800d0312536c803a296580002008000b5080031d015ec100760800d13001914808a080067f659c408066080008905ed94832001d45c02aa08003474a7de080801bce2000365f4404002e0800c0701579880020dd09c000a0801609001500805a08025ab059f1c801a534598000629b04c0058080018529e8b48048d86b04000e08005150e9b708052332c6400120804f490110e88054080c4c90006c080bc08edc8009402eaa002b45f5528004801de780082a3a5a4017a10d01003ae08011273dc80c80a20801343000e70800e53e6f4000c08016f9014dd4800408113ad0000e4805009e5f4008a9cc9e00024080065309f428803606a604001649c5c00024080015d55f1b8802a02313c003201b2c0004c080103f00a90880060803029006ce48008d33c9c005a02f948001e08001eb02eb4c800c,
  0x80010db86db4800c08003f101a02c802a08955a90000e08048025bb000360800223b30d3480ae29bdd8030c080b8f7000ad0803410c6080024d77e40000e08026f500862c808802a864011c10c964016608001f30800511008731003eb9e58c003019fa6c0016151c6800609fa038005a08006a10a4ed480bc0217c4018a22c908002a08107470005f48044056d1c004808003a1013f348040095e140002296e18004604f0ec003c08000e503f4bc803608006d30556c8836008053ff002928835c080149901e590809605deb4004c02b1f400140b6a8c000608000b543bd1880160962640020080071f0032bc80a6080003d086880808401d6b800ec08dce4100002080f42d41b800ba0800be101b75c801a08002410132508012080ffa90006bc801c080116f0918fc8026080348100b648800c03de5000840418b8001608096fb0007748050,
  0x27fdc0340081f5e300090c8116080a86d000e808016080049300d86c806c080052f005b8c803002ca9c003c080085100e1b4802a0806ca100021080020820ee70012a480220806d99009a088038080020b069158805a0f3db4011499767c022608026dd048b70802c08b6a800360805e31001f24805408014710025dc802a08023c908fa50801c0915bcd0000188020025958000ad69adc00320801d3f0019408036b5d75c0028080077300a7ac8068080269f002104802ac86de000c408002871adee8854004c0c800260800a7f068d8c802e080385f001dd080200aaa5000782c38000046080080f00bf048026d0904800460265ec00420c84480024080259300249080500b79d0002a550c84005818af7400a2080d3c90021a88078186a9801860801b5903444c81880800b5d0136fc80460b83b00008127240001208001d3021e6c80122ec5880096,
  0xea740003c080b5ab003c2880048aa440003009bca000a807b1b000780800e8f40146080b41306c8008608054910024bc801e0802e5b000c50806a11b49400360a215000440800d2d01a138825e0800d1f0bc5248070080041b008d54807a0811c3b0025b8808e3db69c00320801b47035b488006080465d01417c803408003cb03a6d481101265b401620800bfb4f2140817e08003e528a3348138080422f00110481fa4117a0003408002810800751007d290026080215905fd148028080a85f0011348042081d3890013f8801a027614006c0800f4d0f08cc80041a1894001a08000e3080011b0853310024080028700a088800a24da3400600812afd003084800e3eef7800060da494005e13f8f00092080a4ed000d84816c438c9c01ac1959940012021ef800480af7cc1000008804c08007eb385d7080140806b59007168801e0801e17000af4804c0ad7fc009c05067c0188,
  0x801b4103ac9c8010080191b0028148026080c133002140801ecde8b4006a08058270304b0803008c456500003080320841c402a40800bb900318c8020080f97700010480189dd95c00060eae98004656976c003e080089f02b5a0800c1d73b800220ae78c007e02d8b800f6080074561740c806c04104c0192081e1f10005a084d03858400060080075100b60080220818c070006fc803e0800d3d79bec0801c08011ab00e838804e82baa4001208a80490000d880ae08000bfcc32dc802008057470006dc81c6085d62b0000608020085462f00032080180800bc3008c9080241179e80082030bc4000208036590061a080160800b6f2c3ebc805a0316800030080009d1315e0800808023dd107b10801c04ab98003e0801ae30069dc8192081f0bb00026884902feba8018e080107b002a7c800479b5dc002403bd84003c05a2c4001a086a4530001008012097c54004e,
  0xa23d3004f609ad3400740814f8f001cfc8004d6bcfc0006338448003001c7e801860800a930134c480aa0c5908000c080bd41000230801e0800d81009b14800c0340ac004c080016700cd5c80061c5af8000e201d3c004607f2f0000ca35f4800f22b79e400e20803e810196b0802c0800b51001648801608026ef069d2c801a0801fbb0f15b8805e03237c007e08059f3004ce080e47ae9f8007a08055d900067c80840800125010d0c82d60804cfd004bd081ec08033b9008b8880700b88d80048021588006008008dd00b92880ae0812649000264801e346410008c0455c8004c196fe0004803eeb0000c080b495004db88024080215b03b5b080502c37b000660808df500e4dc801c05427c000808033d3010eec80660800b6f01ecd0809601b0940070036e64001a08000a7080016103293100a205d3a403522e8c18000e,
  0x9b33040054080bc770012b480261514980012080024b133724803c08014e333fa54802808002a101abbc802a89cfb8014a0800b159eb40480500804ed70005a4803036255400547b2edc0012080265300074881f20802cb306331c806c1000161010c6c80c005ff8c000a192468005a08009ad0034bc8002049220000606c644005408000890224ec805208a88390000188042080195b053124809e08020c50da00881380800a310825c8826e08d673300002480f81039fc01a4343924001808002ab4e182c801008001df00819c800e0875e2d00003880101c94b8006c1109a0003619c20c000641bea80072080b4bf000354801e09ab97b000018806e2bcf240156c57700001ebc0164004e047bb8000a237024000c0804c1b00602480506b689c005403582400e8113424009605e21800c20802b4b00453480bed59ac80104,
  0x3463ec006e0a6b2800040802af1004ad080440800a3d8bc74880160801df90ea2ac806e09184b7000020807e08009890061cc801608003a1032988804408d430002e1882bc001a04eb60001e08001391df18c801e0800a67002a58803c08002a101d510810e1a6b0c017e0805680026027c2c0022080013d12526882c6078c6400280800c613accd480129bfec8009e0a058c0046080002514a000850a01cb240020088146d00007c803a080421900acf8802008004491a531880240800c6d0035508024422938002808a61fb00004880180800407030348801e0808cab0006e4806e02ea3001c8080bfe30073c0803004fea0006a1134cc0020080011501525c80642f0ae400c280e78001ae17a06c00b422f194000ead9de00052080060d0a88f48032096ce3700002880dcaf33e003360800e21002ff4808c0830b3b000464806408005290155ac806c,
  0x3cc63400120802db3001760803601eee400965f2988002e080804b002ebc800c01ab44008008007b592e04c800a080125301998080208753c0000c01d828001c080014b01e0f0800e5c0c6c005e88e6d8057066217803b47662f0000208018b3082f3c804819d254001c0800bb73fe2ec804424d8a4002a08260f3000ed8801e0830fbf0001548046267d20002c0802b7b010a08809008001eb2580688040089451d000018801e080018dc0af7480320800727097be8801203406c003426529c00023a0e980012085999500019c80060802fb300e7988054541ae000160802195000d14804e087a9750000a8800c08038410004808008c032b0001208030910008fc8016081039f00216080560878a4005e045b8800445ae8d0003c2be5f8008408000ef034150810eb0914c00b29c969002f603c21401120802be7004f208006,
  0x809dc3000204810e08267250005b880de4a519400fe01f0f00414148c48003a080438b005424800808016a9012e2480048a3b4c002a080179b024228800e080128f00f4ac801e0ca8d0024008015110010d0819808003ad080040f0170810052ba3d1400060806c6701e4b080141dc5b8001208033c100061c80660aa2a8000a084faa500003c800c08024df00068480600586a4000c0801de106f75c80261041c8000632e244002408f952100001481307f185c00ae08010fd006768800c05eec00048031530001217021400120802ccb00a2d8800c08006a1a68330800822474000ca13617c004408158ad000c4c81d80802a1301197c81c20800359106e90839c08003fd01f0c8806c1fd3a000385a34f0001ea36da4001e02ea980018080052900a2e8801e08244d300025480067e9580001808002dd008810800a02d0cc0008125f5c00b4,
  0x42270002c2e21b8002208030e504d70c8002080ecc300253080460807ca3012c3c80a4080303b00757c8094c4fe2401d614a86802c8080072713714880804794f8003a0801a8700882c803c0cfe04002608004070f8f00808435abd8000407b4500030043e3000080800089080015103d181007220bd24002e03444000082f4d300054028c2800be08001e70079ec809c0800371b1d824819208000c108002f501ca7100624a5bd40034080014b01692c8378088fb5700009c821c088f22100008480020803ae500fa7880f0181f78008a08001670dff04800c08064930002e480160376200014b31ad80006072bcc005a080130d2ee23880344ec2d0000e618e0c002e91d7780032267974007c06dbfc000e080110b2b02e08004b16be8005c04486000882c673000e0081b497000170804e080a21300070c801e08044ad00b7b8800a,
  0x90aa4011a08c8c6f00007880320801e8904c414817a080011900e0e08714069f280022baf834001a1e2800002a0284440094023eec001846182c00060822945000078800e01beb400040844d4d0004bc8024757bfc004e0800e5d0345c0803c0802a8901c1b880e408000ef02850080cc080187d025488801e081180d0007a48026355ae0003008035e7008980801e08029ed000ba480340a77e4001e086955700006080080800223013ab0802a080d2170022b4806408301ed0002f480140761fc002e081c805001bf08014695fd800be20ef8c001e0800257007d70869608009c702df6c805608015d7048f58800a0849933000384805c08009f50083d48016080312700ffc08024080210d00fac8801e0ac92c0068028edc0148083eddf00057c80ba08011a70019f8802c080009d034ab0804208005170046c480d80b65dc00180800d8b74d26c801e08067270067f0801808000290672408058,
  0x80004308001c121e10100800800655067c00801ec4408c00162edf58003205a224002e0379f8004a08041650035ec800c0800e9500cc64809c0800aa9001e14800a0800d3d46d52080e602c3e4004e0800da3007088802208006b904dc34805c080033700b56c802218a5a8003c08552fb0002408024042d08007208000b3019b6c80a21ce990003e1b8164002a0800c611e1d8081180ad67000500800b29037130802408160330000c8805a06f784001c080b3810004bc81ec08006a301226486840801f0d000b34803c0800c891138bc801a080de410002f0801c08133f70004c8803e19e4f4001c08000b5023b148050080035b60f334801c080028100756c80081ff0fc003452e32400029ee6d0000602cb7c003608045a300500880c01ce5180036022f84000408004c10598ec809e0801cb5004cb8800ca2b7d0000c0afdc8008248f1740042080041901d1f08012,
  0x52dd0006e0c5d1c00180500e4001e0802ff90050d8809408014710014a080508717c0003c6d3468001e08007db05ba54800408003fd1c8d8c804e0469f803f2080051500455c801608003ad004368803602af9c0002080016100dc78805a06b0bc0004080479900b46c803205d518013050c0e8027676395c0014b3377c00280825937001074803850f68400060800377005618806408000670459c0800e08010bb0083848006080078d0c2df8801e080028710b3dc800c080b8190050bc80124b24e0003408000950505f880500800329062918802e10310400060800b03066ff08074a5d4a8000a29601c0050308fa400a8080022d00e6d4805208001392068e08032055ab400b208002332478788164080be5b009550820e052f44002a080476f00e4608074080017bbd80788178120bb8042808007d333d9b88024231af0004c08015bb05f3e8800c,
  0x81072900013881140800fd30398408002080006b234574804608024f700b13080140803aa9020968809009c9f80010080a6cd000168800e0882ed100002c81960800eb907f800822e08032d100beec8050082ea03000854800c54bd34002a352d3800340819a3f0001508062080017524310c80a0080008b1c5b7c801a894848004810c2280034081f037000300800c74905800ec080306704c9f080700804b13029d3081b601fd4c032c04d974001ea84370006a08004c1041f4c802004586c00186f51ac0010032f64002a080132d00184880aa6c27ec000c94591400180805f990082c4805e0800233080025901d221000805087002f80718e00044089b18002e08027c10cf75c800e0d0ae000040825b010010c8805c08040670170e080244c2fe80094078ed0015603eae4046804ebf4006e080373f002168801e0927f430000348004080914f00066c8042,
  0x80044f01c24c807e2dac300028080166f0c918080120801a210009b4802001e08c004e031a80000c8a8608002242d50c006c080027705723480301b42fc006815d2bc007803077c003c080149900e06c81e408000f100f1bc82280c65ac00200805fe7008ddc80820d4cb800500baa28009c2db380002a21b6b4005e0800049049470806201f2bc0078080bd5900050c83720800d81037358c06a08000bf025044800c239e8c001a080040f011548801608012970067d4805a08035bd037b188014145af000ea064e04007e2a76a0001ca1ee180036303a14000639bb50002049bdd0001c235ae8001808017bf008718803c14da50006ea7e30c00341c9584000e0800851d54b1080880825baf0001208086080402b01bd54815a08002c500cf60806e08062090011cc8046082ae11000228804a027c4c023e,
  0x8005c9018018801a04e07c000402301c006013746c002c08003f501d66c8004080004f08002f517c935002a08005ab023718801408000e91f8530800a08028030399848062080025f00fab8804c080079f001f20800c080009d05bf68802a08052bb00255c809e080144d024d8880462b4db40044088749100011c800c1eda5c0082080004718922880300cb62800a41ebc60006603d27c00300d213c028c037494009002e0ec0230080e4d3000274802e080121f1f9f80807e080026914b4dc80300803fd300a6bc800e13a9780030bb5b9800640800043080008b1ca8e102ac0803367037ba8806208027170978d4801c0814ee50030fc80365d0f600032a757d4007c080006b24e8a48032080348b0018a0801e7c39dc00480226b4003c08657b90000dc8084080e2d300065c81d2093bd0000e08002230298ac8088080099b00c36c8228089d7b100003c81080569040042080085f2c6be0804a,
  0x19c49000520800be10c39cc800869c01c00541be97400a0026fdc000608000e90117d8806c0800bdd008670803c0801807126258802427bd900006081449d000294802a081027d000750804808000b5080068301a701000e1f3864007008000670f94d480f2085d60053a0800ae50072748030082c0f90005d48096419da0003c07c01800400804339000f488008080377f07311880220801223027ffc801201d4900060080156b0024f080060800b1502df84801e080a765002b688068098ab800ca080187d006edc8084082fb190006b4805617ae9000160811069003ad4800c358254001e080636d0017108012080086909b6f48096084096f0003c0807a0811351004b1c801e0800419004df0802408058c7000aa88024081e9f500020080303029e000660813091003f74804608001996a5af8801e0a6e6c002c09dba400700567fc008c08088190006f48034ac81740788080420500114480ee,
  0xcd461f000004804e08004450279e081240800527003168803c1a1660000608004810192e4825a0801f750e7aa0808e08460cf000054801a03b650003c08001bb625688801601d094007e432750001e0922747000024803879901c014e080008b430b78841c5232d0007029da5000f09f2fd0002060e470003a0802ba501d88c800808008c300b84c8022b07b2800502ca6680028a2eaa8002608903b300011c801e0372500012080215b009efc8040124e0c0162da9ef800d80814ed5000138801a080052f00913c80160881caf000108801a08045610003a4803c09352400d208e263700003885680805cc9000be8800c08004433966008006319d7c0002379c30001e08067790018ac80280b6f7c003201a300003a0801c8b016404800208002ef006b18803a31a7cc0014be765c0018088c1f5000094839631e770000a08011f51ba0748026,
  0xc5248c00a20801c1300140083e819a19000180813c7f000c0080b0080008b0a4f60804e57dc3400d808029a7000a4c80dc58ff2c016801d3ac00ae080472300039080182a2f40001e0800511005acc80660801f0d134cb8800803fc08001c08021a1019d70808007b2b00010223d70000e14902c000a083b8b10002a0805057290000ba03013c0006080008308000b5580e81000c081ecb300032880240246200006080022d07875480220802d4900513080780803a270039608048080019902b6b088e8080002f080003d061f81008008533b700008080429c6e0c001e0801393008e4080222d79ec000e8a3020001608011a5037df480685a720400060804d410051c880120801a870c8ddc80580801fb501755c808005c59c002a080021d0140508040080049300aef0803047a5d0001e0af914003802e22c000a08091bb0001b0803808093d700256080640397c8006e,
  0x806ebd000794806608071e100347880d225a6a40208082282f000a4481b8081a5a50000f481f00800d690158f4800208439ab0000508040329250007208283790008dc8042080397d00ad28805609ca0400460f5550019a08f80400340800fb3060d44802010ad44001e320788007eb5168400220803d7b0020b8800e032594002e080ef9f000a80801e082824f0000cc803c08154fd0024e4804e0800f7f49815080420812f130000cc8024080e93b005ff480384097b4000a08002390619e0806e08025cd022bdc80e4080f4450003a484a208010c10349c8823006d88800281ea908003808001616bae188004032490001a02272c005ab22c080034080030500dc808014080015b00f968802819dda8008c021fb000600805c6f01631080fa0800dd500212480380800dff21c82c801cd51134001e033438004e081bd5d00092480020800469088328802e31a7b4008c,
  0x800cb314d83480c608009250f9c18808c0801529025ee08186080016108005fb01924501261cb988019808280d900005880520800fef00368480060fc55800080865f87000098803408077f9000690800c08018c71a20f88024081bab10001b080060800905757d348014081cbc70007ac806a0ad2c800023cccd400d03ca5b4003208011e701b080806608002ab00fd5480d2082687f0001d085020800e3b009b04801a08f8053000028807c08009a3001ce080186f8d9000d890cf00001e4e737400362cec3800180800d1f22612880b4080286702ff40803c07c3c80066080061f0f2a3c80ec01e67c004e01b3e8009a080041b08004e100825d00b06bae440010080051b15306c80269be528007e080b8eb00092c800a8841d80002080085d012d5480360802bbd002c98809a0808fb30005c48054035394004417aafc001c080d20d003c54804a025178000a355cec003e0a287990000088042,
  0x803d9d000fe4821608000351e06a881b0080009708000a307204903120802911009bdc802a08065e3000540801a087b0ef0000f480461e8d00000e0d06cc000c08a021d00005c8090512cec001e09431c1000010800402cdd8002408028f70012608048032af0002c2050b8002469343000542037e80030c256d8003008004250590d8803c04b9b0000c059dc8003cad3a800094083b215000078804a08011ab000e8c8058176d5400420801931072ed081f40f266802ca084722700004c81e603f5f802020644ac00500801d8902cecc801208004cd9a1c80802a17aa54001e27cbb00076070044001e080046308005ab00ab19008414784000b40800061032ad88002082bac900046480100801a23004ca480360802add01f728801e0800b652de69480120800907008bf8810a889f4c015a08609a7000060801a20d88400760801da700378080025ae984019c,
  0x1000029079134807e09b4afb000018804a5a06d4002403bb7c00881fe36c001e0800755003b40801e0801eef00a6d480420801145031380805a080064708008f900254500207e2d1c006a0587e8012801e608001c08019a302a630803c080034708003a900b3b900260800359cce32c805408000df024db4812008000a3017cbc802e27cac80014577f0000340801093016788803e080045d005cb4803a15cd6804b00805cc30007f881d6146e3c0184080040f025c14800c08003cb1b860480b496a71c00300802f7d000e0480200978aff0000148046080082903d8d880e408079d9001320800e0801169004c24802e0808d0d000888804a058024003408002090d6bcc80566de7000004a803780014170e70004e080052f006754802a080c8b70008e080227c7db4000208000ad0407688072080089f0e41cc805408003d10ee0048036080002508001f31582610010089880006e365864002296a1a0034e,
  0x800a9f2d0b88819e04431c00624c1a5800340805a670012f080140800949001ee8804804d1f8003c08006d90092808010cc61e0006801e2f000060281a4001e095665b000028801802e0d800100f25f800de08006ad227c94806c080059f0ee3a480bc046394055c0800ddb00218480080851d400240853b3900002c802408007550f1d24801c036294001808193e100018c808419f1c4004a01ac30000c9351e8004008d3915000018807408010690039d0805e086e63f00009c8008031c6c004e0800d8545012880180800239006508800a08001bb5305ec8008030d0c00060804dc90007d8802a01d34400ac08020fb00d17c8030a58c64012e0eeb200034050238003c080029508003cb01c501023002ad6003bac508ac008408000ad080026906f73500160800a8b1ee6b8805a08010030641dc803008007cf0052bc801e64fc08005402be00004e,
  0x804bf703b69c80d807c9e400460800611006e7080240236e800147d97a00010080047f90fd8080ae29d624001a0d25f0003a4edaac002a08009a303eaa8803c0802cff02b4d08032c8bd9c000c0252a4007001b5c400a8463f1400a8db85bc0194082cfc30000c4842408017f3005d3c804a080010d080011503c2f1004210b8a400100801543000f3c804807385400120800b11030048805c080d5b90001a0801c01a9280012080017508001b10ff1d5005608157e500135881c82f4748014408004e105eb80802e0812aaf00021c802608003290057b8807c08001670800679011821001a087694002e0800d3d14a810800606516c003e0346d80094080962f0005a0802008008a5c006a0809c08102370023d8811e96c2340350086d21900003480162342a0003c080899b000318807408000e50143c0803a34965c01a40800d7900141c80cc8d8964010a08004812e4ea880a0,
  0x2557400303651dc0064246ef4036e0af2280156080011b04c9dc80d2365e48003a08564bf000084802c080060700454482a408059f30063548072507360005a0800a6701cb6c80300800679008994805a9a6c08002c08005c90044808010bc48a00054080ae9b003dc880440800b230037d080a008003fb9f9d508014d88758006608006c503259c8036092378b000010802a08107fb004c54801e3d310001a80835bf30007b08026080de3b003fbc820e13e52801b008000c1080022d1897c900c802ffa80064057f30000e0293bc025c08007e1002034808c3b42fc00242696a4008862bd9400720d16e8003c080208904a6d08024041208004a080a7b100028480640803b9b02552480da2e12480010120d08008c5c6d200078080927500101080f40eb038010a0800aed7aeed480ca080aa150001e080b60805135000c14806c080026b0155cc8228,
  0x228c3800d202b8f402e84a57840306280418007008000d31d0448803c499f80002a08767110000fc8030080132d00b16c80206f2a0400c00802cb3000cdc801c0418740038083818b00013c80ac0800cb300657c802a08270eb000a9880061f64940018080457f0006b480d408062950018648028098a24000e0810f1b001058800408007ed00bee0805608099d700153480420800b99003170801008003cb25b39080203b71f0000608000fb0111048046080004f080013d05e87900660800241481b9c80d40800b8901083480462caeb8044a082a5b90009248206080149f0051f882b808118c90009c880400802b6d015c7880182c854800f008000c70164288002080107b02030c801873807c002a08174890007d0800a03159c00080800de500ce9c800a052098001e0c9b4c002024be04008e14f9400008080006d080031d023871005202ac3c0030080659301101c80020800b47004e28801e,
  0x819dab000764800a339c18005413ae5001ac08024af00f39880ca080016108dc24807e0801b650014888032106eec002a08001b708002f50455b1005e0800935497d5480eac1bd200032035be4007e080010101520080ae080249b0065bc807008034ff005244804a08431000180802d3b0017008082080016700cccc8104032864001008024fb00060c8024080019101e30c8012080008b08000bfbf3509002c0803899001430806408004d5259398804e02fcc4009e080c3250006b0803c180338023408081b30040f0843808047fb004ea082a0080319f0055608010080052f004ec08054080024b19792880381ea7a8003a030edc00380801ab90057dc801008001b72df12c8032080026501b1c08022081bd6f000d4480240272f40020080044334fedc8028080095900525c8002080060726dce0800a080a0f10014c4803692f3a0004203f72c00ae8132400002080232f000c94803463efdc0092080520900035081ec,
  0x6519c00626d61a8004c080023b0063f0803c03e748008cbeeda0006008062510111e0812cc335f8022c08432070000f080aa0800239054fc4804082df04002411088c00f27efe9000820800151d9437c801a080158f00a558819c040ec0027e080030101461480ca0800dd500c99080027a59fc001601ce00003008003fd60eb2080200800329012da08076236304001a077fc000043d1dd80002080119b07ea248004080027708003a90180fd0086080a64b00dfa0806c2774c8007c01dd9002d601a4b4004a08149b1001d50803c607a0800240800119080018d1692710094083646d000048807801d7d800d40800199011ad080b20cf27c01a6082060f0015e080d6023a54001408005030180f4801e0d81f000280801159248e80801408018a700779881660392dc00b00808159001ffc8096555e00000a9a676400141400cc003c,
  0x800f6703c9f0813a3f7b4c0154083dfff00041480420807a65007e30802a18e19c01169500900010080227504cd70802408076f1000348800e2da1240058080152517e2cc805aa67508001208012b900ac44806208304af000620800a08162110022bc80920854eef0000b8803c03ba5001f808204e90004408024081159d00096883306236a8017a170e040196080b21f0009a880240807cdb001d10800e1ed184000407a07c002c0801e2b006b0c801c080eb31006d7480020b78080076080305b024b1c805c080312100201480160357180006884d0c00a80358d400780800b5d0015fc8074080db25000afc804c0802e7f017a84802cd857bc001241216000be05b16400660801d7100ee38803048b74800de4df48400b4080be9300938480d2682e30015c08037f10005e8802a377064002ca2184400664310c00036080bd950062148064,
  0x80e4190002e48022080a8e500cd20800e1142b4002e08003d70eff58800608ac56b00003c8068038b5400282ffcf4000e06bea00028081267f001650800e027fbc008e0800a310716e8801208376ed0001d480660800199cfd87884bed705e4004608000c7080016f2f9b2100ae08023e3000a5c8038080085300694c8006161fd800a6080a3fd005b2c803c0826e3d00012c80840808699000c3c803c08019ed00959480b6c54598007808bbbad000088834808001bb080033b03f4190042080007f0a1be4805a08939710000a08022247c44005410d76c007a0806f2f008c00800c08008410580b880580b56080066080218503e8d4820011b8c4018c06034c00463a4b98002608afec00220800c0b0012788006080033baa6ea4801a0450980004101550002a08002516c84b4830201a978010208008a5003a9c8034080c3cb001914803608000bf0800359029ac100300803cd1000420801408034bb00158881b4,
  0x80316100161880767a303400607ba8fc0056074e40001c048d08006e22c31c03d208013d504edb88016081526500015c8006080475100f45080860669bc008e118368000808004ff0170d88012080077300498480ac08005f3305e74801208018f500ead88078080159b00403880140800c7700eba0801608000ef63687c801e1b06d800120800dc92c3db4802a08012fd005100801a082ed3b00004c80102bcc8c000603a7a0004e0800b2322305c80060800301063138803c08000e5061c80803c0800c830d8678813a0829bdb00030481120804c8d00255080424aa84c00140800fbb00f9bc80400374f400620801087056680824c0800061186b3880d80b8c78000a0802069000eac802601cec8003a080092516e5f4800c09d58400ba01e76800d209ff78300000c8066061968003035f0880006080156b002214804208002e7999dc881940a3367700001082880800d7910a9c0804e,
  0x800035080006705c2b1003205cb0c009408004a90068ac800e080013901f2888006080380b0008e480060800b93014a7080466acddc005a0806e0300183080a8080038f17aae0800c0f5ef800900800da302ecf880c008001331207c8823c02a310033608026d5072e3c81a406d834001c08001330df914804e9747a80096081ac9900120c80f003a0d40054643b3c00180807ba1000264800e210d48003a0949440014080048b005dac803c080074b0039bc807008007cd01d004809e01ed4800e4023750006408019b5069768800c257b500008085c0db000100805a06a54c00a202a698017e2233bc000c0801763013b5480060679f8002a47742c00ce08313ed000098807216e49c021a05a5a0019a080008309905c801801fa9c0006080281b00d61080ac03751800240a4250002a180024001e080006108000653ee2c100960808dd300623480fe,
  0x817407001920803c08074b900e3e8806c0adf70000201f0e4001e0800c5f16f910800c7f5c08001e0f653c001e08007450108808006080036d024d4c804e0a0f0fb0000088028080b95100076880200802543000cf880664aa82400121069180054367f700004080095900286880540800f2500420080420eee54001e5e02c0002452e82800685f5048000c080045d1800b08072081e14900040480c6081212100362085be458e1c027c0822ce70001b480060f086000cc080c9bf0006e8805e080210d003414803008019fd000a8c8030080261506e7b480141b520400340800355044d54809eae43c0000408001cd080044901e3a9001e08054d1000edc800c08077c50002f480121afdc0002a0805449001e2480aa0b0aa150000088054080d981001e10800a08007d303363c8020083dc3300049c8084087c0b700005c82260801b5902275880420800a3912a1ac800208000ad076ac080180800e870bcbf08010,
  0x804603003010803016c01000480838c4b000040802803ff3000080825e530000a0801e08001c117e2c481f698485800423d26e40006024c18001e08006f1081774800608066f50178e0801208002f90db084808c08024dd0861948090721684000c4e2eb4007c0985a3100000c81a6260f9805c20808e75000bdc800e08083b100035880360894a5f00001c802a08002cf2f4038802e08008837e2dcc801e08004d5020850802a0800269018c3c801408f6fc1000044802a0819d59000da081200802e57046d60803c0800c912334c8809c34b3500084080055d020288801c919d10002a0e559c003035f04c001e0802fab0471c0800693b8ec0006080048b362298803c080007108001a516e451006c024cd8000e080253d00eecc8006438c10000408012cd010b48804208023bf00a20c820a0746d000c20800f070335d480240800c2f997ce4809010b70402b013e7bc04620800f7f0030008030,
  0x8000b50192c4801608000df2d1d88802a080049302040c8044080016706ab4480a808003f1049ed4843222abb8042c0a6040004e3b70ec001008b62b7000084806008b9d400362e68d8003608008152aec94800204d198000c08063eb008ab080760803ad50008ac807808001070800359013fed0048080591700330c801208006d3014640804e08002a50087848020025f6c00480807e4700217480120802fe700203080180803095003c80802808be900006b9319c001e0825cf9000618814056b91802080801a3503595880480888b5f0000a8804206b8d400a2080004f184200803608001b1384bac80d20802cb70352b0804408adc4d000038830408000e30161a0805008171770004408022082e59d0000cc800c080031310f644802034c96c002e0800949983b38800e0816ac300010c813e080040f3872f0819e08006d3030104801c887f04007e0800065144840806e08006cd007dbc80ac0474b400fe08000c7130c708030,
  0xd09a0007608148a300198c80120819f85001e90800c080019101cf988044080110501021080461028c400c20805f7b001960825eb12cec004ca1715c002605a940001659f76c001a7fc420005808000e9021ab080383688c0007c08031d50022c880060801b2500132c804e08008bf232920802a078f9c00545c20a400180aa93400060800125020cb8805618fae40010793074005415f894003206c950000a0801915000e6480123343080002080c0f100070480120854d790002b08084080ddf5007c58807e08005b312983c84a8080085f00ae3c8026237ad000a085ef3001b208321f10000f4810029007c006608005290eaa208014080e749000688806648ff14009060727c0010080009d35478c803602f10000384f5e30001ebd93dc0082058650006e1debdc0022594c300060080008b0800125191f11000e,
  0x16d1d4003408093ef00261c80061c4c880018080266f0006d880081a8b3800060de73400360800ac1004450801208001251688fc800408018a717d804800e080240b092188800a0800517004dc480020800f3101a81080660c56e4010e0800239040348850a01a15c00a05f27dc01160448b801b02ac518001c080287500a410803c5c76780080659fd8002ecbe9ec001222cb48000c0860f470001208024080007f024798804e1dda5c0072080043f4fb2888002a3247c001006b1fc003c0800f2505913c800e095cdbb000020800406be98006698b85400140a25e4001e091d91700002880640800e572e4be08012090516d000024800c45aca40066080037702a8b8807409fd90007008006bb04c770802cbabdf8001e1122ec0004081ab9f00123c80d80f4e6c00240e6f64017608001df119e30851a181adc003e,
  0x453e90003c08004cf02e6a8800a16d76c0020080033b116dbc800a02ac90003e08003b3c118fcc04e0804f19000e6880660b5c9c03ca297168036e08e918b00001c81c00fab54008c0809a6100ae74805a043b70000c080089b826678801007b5280024041df000060293c4000c0800f9501ed14805c03841c00245a11bc007805c404005408147c7000e8c801c08ab373000054800c08020e7001854806e0803eb901fd4880a00358f8003c0801d5d000b10811408001cd08003d7035fe900360806dcf000a2c801a08056e70078c88030086fe4d00008880240809e2d0003408022463bfc001a47a1e80004080114703bac0800e0a318c000c2f3a94000a080007f04a9b8806808006bb1aa668800abc3814014a08009a303060085be08268d300062483200800ed100155c806408024cd002ba480360800a672444d0801e0b02ec00502888b4003a080a291000b408002,
  0xa13b5c005c0806df7001bf480ae08019db0033988016087be8300012c808408b2f1f000024804e51f1f802a00b7b2803d2080014b054aec80540802c2f0138cc80440802abb0b98548010080082323f1fc800e0ced2800d2720e3c00f60a10c80082080006702e494800e718c28000640680400220802d4909dc08801a080122b1e49e4807804ffac000610f618001808018f5016f188016086a6910001a481ce080052701c38080c60800e1d03b9ac802636504800400a51380038b5269800660802f830037dc803015bd4c000c5faab40036080178d0092988030176ae801060b77bc04200843efd0000b481023d8228002a1eb07c001208004450043e0800e08012fd241f3480249aae1c00e2037c68008c0802a8b0649a081a2ca4994002617359000be0800277620f3480c60641880002080563300d21480520d69e00008,
  0x80cf94006e09c06610000108046690abc0254081dcb10001b4843c71ab94000e08025b1000bf880640801b6500a020804407f738001e136ba4001e05abe000400802e25000ba0803c0801db3006ee8805a094f7eb00000c803c08000c1080024b15483d000e0800f17004ca0802e080c065007a64805608ac08700002880721e57140022d868d0002420dc4800ce0800a7f5e34a4800a08012fd0053e88050080229d00b42880181217d800407acfe80014d4af400040080146b0051c080a20803f9103cad48024080201d0016bc80a206a4d000382e0280073e083c3b900034c800608003cb389a88804c93a4a00006abf0cc004ac733c0004e08008410475c4800a080337f00def080740800185080045502f2e900520801da501fcd4803e0bdcf800a2080906d0024ec816208016db017f00800a08a7beb0000248048080138b0222548048019914004408045310076ac800a08005db7dc0d0802a,
  0x21620006c26513800ac08865610000908348089170500006080300801ab9007800809e2f3e6c0028087ffc0014080a3f100468480101a7324006e1c4330007ea9d2c4000436e88c009c0815a550008ac804806e094005c04d3e4006a08030cb00aed880200812983001ee881c0080017b08003b902d709020c080163d000a608028080002f08001f71a0f71005a5d42cc001403755c001e080260b0dfee880580804f07010d28802608214550002bc8004080f93b0008f4801a1f568000b40817e4300129880ca07170c053008006ad004664804608031a9000528805cd8b1e0000c08183650005f8803c080441702c7d080120800371006c4c803008057e50007e4805e23f010003208000530dae4c80040800df30030b4800e0800751152498800a026544003c08001150800139010a95002608000b3080016f01603100e40ffea800e80806745006108805c058960002e0224c400200312f4001c,
  0x8031db000f5483cc080e68f002a0c8080080031300ba64806004c78c0022082f65d0007208048080cf4d0006f080600f7350009e080b795003cec800c08021fb00233c803acd75c8005a08024bb0068dc801a375d60008a0daf74001c08001330d63bc80a8388584014c07aecc005a14d77800fa038d9c0008055954002e06d788001408044db00d9f080040801c2b00904880740d238002220802fd1003b9c8046080010f03b79080260800e2f008a2c83407808ac006c0ad2bc00060801c99020700804e094a76d00000c80920802e85039040802208116dd001e54807e174000003c0d8af800e608008f94e8b04802a0803635026098803c080284900e47080160800a7f0018fc8278025604001208001fd0adb90801c080022306ec5880080800755874a48808802a9d800a83ba4f800420273cc00cc02724c00140800ae701837480120802ff5001ea080c0,
  0x822e1700006c81b8084c3cd0002b482c80809bdd00362480f0080006d0a7b5c800c0661140014080150504c274801208036e90051b8805e080af9f0002048024460dac000e0808be1001228801e045c9400601db21c003608497d50003d0807e9adc740030041f74002a08040b70006408148c32b500180086df001b6080000b24b544803208012af0015e08034c54d08002604e46c004e1050d00154080238304009882ca0800cc700132c8048080038b00537c8006028de8006215fe6c005424a8dc000608070f900094080720804945004d9c801608e7d0001e12d44c007e0cb0e8005007a468002a5665c4006008004bd08fdd480340521ac005008012970c6a34800c849364000c7f6f040054086e80300002c805a0937bff000010805a02a48400040899c610000548056317728007008000170800167873a9901ee08002bd705bec8148,
  0x60d90003c0808495000608800c28000055e0900800c1e0278001208001a3080022d008a35001608137c5001c688014095f300034341bf8008616f5340018090945f000034801202b4f8004008000350545e8800e08000c57884d480ba03fcf8006a080078d005ba481a413d45400aa080026b007508814e080071f05b95c801e080432700093081fa08004cf04aefc804608001511e31b080080879fed0000408078600eb0000c080016f00ed08803a0805f2700075c80600acd82f00000c829c21c614000608000df016f40801e06907c007008185ef0000b4802068297c001e08003f13310188006cbbdb40052080a535003d68801e3c2454000e080cd5700086080762e21a4000630b3e8048001b0a8002008000a3080062f018279001208070c3000604800a1b0f30004a0704b400280f5e2c00361520a0007e08006a100480c8014080013d080018501249d003c0325e40004,
  0x8270370005d880c408002652f157081520818c2b0005e4811e080035914f4f08014039748000603172c001e08011a709a240801804bfd000180804369044260800a0808105002dcc801a0e09f8008808004d511dac88002079d14003c11f68c00940800e9b021f0c80fc086a1b3000054821e0800c4151a7908478080087101b240800e16e7cc003421150c004e4954e0008c15dcd800100801ac907702880540800ab503294080080823ab3000d70800a0801dd71b042c800e08002e3008e00807862003000220a6c2c01740a22c4002a08005ad00fcf0803e19f534003c0800a9795a0d48030080824300728c803008023dd00a12c807210a7f8006c08060cd0045e0804e55bcac002a9f3730003008001c10117108058080033d00552080ea66d0d40290080100f1bd6fc800407fe3c00420800a39d58ee083ba0ff684002a529788000ec58ccc0096,
  0x800a130028cc805e308808002628218400160800779002370801a0f23240024080281f099fec80a6080016100e17880480807db7001968800c08195130000c08096080351d0661bc803c08004c700447c81c807f1ac012e95aa30002e11d4a4002407df7c0056082ed050000a08070080146f00378080bcd5fbd8007008001c930d9f8809808029e3021e98854008d48c9000058800409633000d80c0540000e0bfb9230000048034080254b0c3534800e08041bd0003e0800408009894517b8801a08008e17b010c80060810f0d0004e8801008001070503e880780801993001c9880960fca44000c02b6a4005608023ef0539c8803608033eb022c9c809c08038e304cc5481da03988000841673c800f60c4a2c002805b4dc00120c8928005454135002b8172b0001a408016550037988036080269b0039b4817c325ffc0058dc1d9c008008131c500232c8006,
  0x47de80000c0800dd3015578804c080032b012930803001d910012e034724015c1acb1c01320818c2300009880180800c5b07dc1880900831a81000248801008021b3006288801808070bb00bda8801e09481e300000c808c118aec01f612ae18001e43767c003208009fd075a18805408001330143f0804004e9f0000608ae865000024802a085ff890000f0808408008ad1db218821203fa64001c7cc554006e0802231004b5083842b464801ec1277f0002402dcc8003c848650007c08003df5c67d880060840a6b0000cc80140801b47119d8c800c0819f03000794801c0800c6100141c80244c7334004eb64b70000c0cf3a8000e0801ad700e95480100802e1f0abe1c8054240abc034a08002e70501e080300aacc0000a0b50ec009c6b4c2400360f4ab8004869bce800480800a7b211158807a0805399001e5c807c22a0f4008c,
  0x8152f30003f080062143bc003c0808f2d00b40c805408080db003ec4839221d4c00394ae5b38000ea8b24c000601a5d000061e0f040078080229d026744801008008cb108dbc803e08000531182288046080175d0d6bfc800c08f7a4100002480360800133039138800c0800bb70406508044081897d001138806a0827abd000234800e2bfbe80004080cd3f000330800808005933459e0808e08008f500221480da08001e74006f0801caf726800380db1e800181315e8002e080006b2d075c8102081c5ad00040881e808001a508001f3026cc9014207e29400d4033d04003c0806b0f002284801e080319908337880040807eeb0004e0801e0800aa9007b3c804208003294356608006080028d1473b48030193254001e66a6380072033eac00800801f0100141480547da13c005a08087850001d88042448b1c01fe080011508002c500ea89017eb7b16c004408001af01999c80d00807dd500144c804a,
  0x80139300802480940801d7b01296c806216d2f0011a080152b24e2e484180e5b6c009c8da95c000e0542d8005e01e27c008408323530002048038080121d02dab4800c08a92dd00001c800a0677e800140802573069130801e08004191012048042248950000a6dfd04004214fad800e4080015b08002a10777f100960812ab70003b48092107260026208027550020ac800e08001f70afe80802abb5f14000a0801051193c98801a080006d08000ef0e063d0018177bfc00b808003b903c71483e43229d400fe0833151000080802e0803071006c248078063e4c00620801fbb000850800a136764000208013690063b8804e0290e4001c04d2ec009e07545800400800be9061c08803208055a900d81c809c0c2bfc000c08002ef006d24809a0820a4d00042080601cfb6001ca0800bdd0049dc800608007eb5639808012068a7c001e080007f08003010c72a1004603d92c0042,
  0x80908500645880582c6aa800da0207ec001808175270000c481c60800fd3001f08814a08002410c9fb4801408006d901a354805a2eeb48001e08203cf000214802e3001e000262fa2fc0030049b7400dc080005908005810610bd01ec0800dbd09dfec81520fdac0000c1582e800520813649000e648026035938001e27d0fc000c080c51b0031cc80720812fa30007008018c3bf300070077490000607434c006c0a1251300000c80ec02cc8c02520a92b0003c5d4948002a086e1af00006481420fb94000a8d4e3b0007808002c5a13100803c0dbc18000208792a1000044804208020ed08aa008088a29d50000e0800e350241ac80400818527000d148030154104009e04854800340a5ff00002088c87b00001c80a60800c0791d10081c8080004f3c351081620800821003c24810408a7040042081342d0000e080065aa1a4000c,
  0x4a144007815b4c4003a080127900efa080985396f00004020c580074081d1cb000d4081ea080038b01518c81f208009357c663880120350ac000c080214104ef9c802008001b71db3e4806c70aa14000a0f5e2000080eebb0001e0803fad0075bc80281c8d74006c0896c4000e0807267000310807008000890b4390804a08010f30a9a548024080028d01d23c801208174c5000e50801209aab0f00001480cc0fa14400180806571000b8c80660800cb300b0188214080103908fcd080300f20d000505908300108080184d0b9d40809cb006a802d4080020b116820804e0377040044415f64000a0800e4b0323e88026673c4c007008010b14a793c8014024b6c001c080092b05f25c80de080059509132080a80804c7f000930800c0803feb000708800808064f90002488036743be4000c025ccc00360a8f88003c08000670800097081981007c7202880020,
  0xa2ae8700000c800c6e4bf400ce32b97800fc512030004608e53c000c022b540026080526d0077e0803a08000c105ae4c802c0da03c000a0800053080009d062c41007217492400240800377026334804a08000710b6e0081aa0801b3b000a1c83b417acbc006602e258002802f718000803170800a63c0f54007208202670009488078292de800bc080122b001b808046080010d111d2c804ed53d98002067d6f80022200c7c001e0e0fe800540800c9d088470822a08001c10800481027b2d00e406caac002808000c704c98c802a080049300d35080b40f79380048080014b0ad358807e85aa8400ae0800065080023b1c33210062028874001c080bb2700648c804406288402d40807ea700e364808a080bf330001e080020805c29000284806608003b3860b3080281e2880007805f49000421d40fc002a5292d80062a5b5cc0018,
  0x802fd10018f8826808005c9748038810408ad731000050814e080033d02eac4808aad1180001a080468d00c764800c1ad7cc002a0800a930879a08010080470504a7c080c2283ff400167158f0006806224000400800eb706e1c0801401d1f8003a836f94002008455e300004480300277f4010c08021b5000bc480e602d92000fa98220c005c080ccd100017c800a17b560003208044c900060481b6080085d1cecd080d210808c00727487d802c40800d3d4cf9008252028bbc000a06c94800240803653005a008012080004f2435dc802a04c1580062080020b0743b48004080421903e064800c080067903c72c8024b2ee04001e0e11e0003209d5843000014811808018c1000f3c805407d19c00300800b992a1884800608e5b79000018805a081a64d0001148002063ec00052080009d08000a315ea85001401ce7c001608039ef0330488078091638004e,
  0x2400cc02c4080069d0eeb84800601a46000780551d0020408005cf0043f881b60802a6504b0848024080060d00e55c801808020ff003204800e019fb8004e105c5c003a080016f08001bb016db90032045e24002a080078b473f60802a0866a1f00016c8034080017506b49c806251542000060806ccb00e1ac801027bacc002c080079f0035bc800c0a9eac004e081fb7f00056880a208006d300420480300caf9c02f4080335f001754811e08009710cbca0808a08115ff000ffc80180802ac50654cc801208003370075a88002170ca400060e1e9800220801d3f14ab94802a0802bbd002d3080500802e9300949080640800025080003d80890900bc12fcb0007e094ea4002e08b3627000018810408014d500529081260ac69c026e16cb78008c4eb2900004398ad8001a0800287078fdc804618ffd8000c08002f50dfef0802a080298301b57c8018080122b21a0bc803287ebe80060,
  0x1557f0002c081c3910000988034087b5230000308198b33520029c0812d190015b882640800e5d001de0801608002090e2044801a0805b25000500800408fa7800380800de52c8148803c08009ef01405080180803c17003920800a080b98d00093c806008027b3069dd4802a05f0e800381776080096080060d4fe1ac800406900c0012080006d0375f0803608d623d00006c80360dce78009c025fe0004a081cd830000a480ea0e20480052065de4009c10a2d402de081e00b0003e080e20804a03009114838c08043a9003f14804004155c00060801f3900d6f880c2021b84001c0457a4005008003a908004c100607d00480378040010081a19b00027c800c088e3c00140802605009a24800a04b0780032080bf5d0002e4801c61781400a27843080014080076d02df50804e88fc1c0024085fc4700007480360802e7f001940802e0800653024da48080368f8c0238,
  0x808d5f00021c804a0800a4999d34080c4080036d00bdd8801215e0f40020080078d03212c8034080055d00345c80da080003508001010aef89000a08002dd009f2480180805ea50015b4803808dd4a3000014809402e58400488517540026084000700010080a20e329c00780800df308cbf48076483a2003ec5774a8004c080e755004e90803c1c48f8000e080102b002524801e080202d0202a080060806ddb006fec8022d9587000b408002831175b880140b42c0049e616c0c001e080fdeb005978801e01c154003a0764b8000ccf5880005602d9c4000a08002cf08004a9008341001812fb700038080e14f004ba0806607ee540010030c8400381fb85c00464d14980012096c54007a0a05e001b4080599f00a6688002464d4c00c0080003d080009d2db12d001841b294002808073570023948066074b0801b00801381013848800c05ac900090,
  0x8000e308000e50630f1005a08019fd0020dc80200809a91000a6480308271c4007e88f240006c0801e010007788060080017f08002590213c9008430cbe000fab2c4c4005a08121f70013388030080137b330078802408376d3000510801829cee0003e01f66c0762030b60009008008ad015dc0801e310ba40010319674000c08000970526ec80308f4f6c001e08000e9080022302fc1100023dfea4001e08017e100b1108034080078d009828802c08024bb02e4b0800a01ee940066082308d0006908018924120006c024af800de0803dc102694c805a0808b0d005298804a583d8c00c0035714000a080102100a9b0803c08001a331e4f88018080011b0f7758807e0ace540032082bca90001188018080094f080b48801e12892c0298b3139c01fa04b18800cc09f40001b40bcc8800e0080011b08001b101da690040080810d0004f88050082e57f00069880240800557267dd0808e,
  0x3cb1000020800b8d00d96c8076037800001e08000e31ea3a480d2081b60b001020802013a060008e081684900048c801a0800bfb008710805e080016701218c835a080010708003fd01a9a100e008001a52e6160841e2e5ad4000c057e7c000e051010004208009a900894480120804339055658800abbc55400180a9714f00000c804e08015171c9a5880080801c13003038805402fff00052080cb9f0004d4804208005f301d088808a04740c003e0807079000398800408000ad1f8690801a33dd44005a035db8033c064570014e08008ef0d6a648048b1d55400da464f3001cc080064d027d6882c478627000440a01503000008800a08001390206c4803e0800161011dc8808a0800827004c2480420800c070069e080460d7b8c000e0802ff90008f8800408002415471108024080153700be088006036dec00260802a65000d90804c9d53a8005a0804a870015e480320806c910013a08028,
  0x214e18001404ace0002a163d8c002e04ec90003e0800a752f78bc80040825a750000cc80360825c2b000540816402c068004e08599ad00021481b001fda403dc0801dd714de64802415414c0090098108d00000c808411930400801b067c008209b4f000080330400076080962f004a04809c3fb3dc010802f8bc000e032710002a0800265d0d05c80100811a4d000ce4805a1d9b3800020b74755000004804cb18364000208000b301c2288040c9c4c8001a184e1c00360800409084ce8800a3fa9d40060137f7c003208002410309d080cc17e3e804fe1ad69401fe2ffd4000b20e6e740020175b14003a0804ac30018d8801e0801c270599ac800c094254002a02eb000056080120d04c70c802a0986000006080092f002b2480100817c6b00024c80060804c1b000528803626e35c0036,
  0x1b21e80066080125300e1ec804c0802f29019e24806c08014751f23e4802009437c007004c86c00d405da2400d008018350037a4836c0800167080033b02811d014c0800c0719936c801601b1c8000208016ed000a84808a08219f100031080fa049d4c001a38e08803760800c73001a94804203d3380020085044d000038803c2b5ce0000604c06c002e0800089080009517e249000608013ff00281480ae0802773000f908056080a3210026d4802808d39c000817e8c400ea080b9d1006f50808e080d7270002ac800e0a3f28000a3ed114000c080085101a96480c6080003b08000a7185d01020c342d7803e80800107080074501a029004e080035f0057e4801208002d703c978804a080151700e5cc802a1c66d00054a9a6d800480801fff002788801e0b53c402fa0800b2d21d20880ee0226140030082e1db0004a4801a31a9f80006154294000a081878d002238800c55bba0006c,
  0x802c41014c3480ae58a790003217e27c0012080783d002be8805409520000e40800e0901548884d83a1f2800de08146870000cc806e08010390015b080067eef1400460336a8001809c5580006084e06500003c802a05e1880032020b6c001c080028308007c3007d650078080acd9005ab480306afb0c001a08008410bcff8802e046a64011a08000e3080032b0354190026080a8970018748064080004908001f3399edd0002081333d000100800c08069710017d8801e1c20ac013e854b10022208001fd08005ab00749d00060811bc9000520804c0830661000708801201d19c008408001e708001eb00a79502b4060a84021a08005b3453a8081d05856a00046032f9400260d4348009408016930079e080120806d73016014801a040c48001c08033b9000d50800608000f1016bcc80060822a71000468804a05cbe4000a0802ee7000ab08018080028d0590a0805a062ea4001a08009ad980a888018,
  0x1b114009c080057701dd6c800c0801ec1000fcc802a1039800044080184d006bc8801208000c108001eb017d2d009604d78800168245bc01d60dc3d0003a39608400d40c8ad400960bae38000608137050004e4805a08039af013fa8810608000e92d657c805c0812ca100158c81969f6cd80020c8a578004e0803191032e34807c04b2dc001e1128d800060800cb32365ec801808305d1000054800608005111b048080380c22d00058080010718cc6080560bb61c019c080220903ed3c802c086050500003485803513fc00060826087000198802a7281fc00780800fd304464c800c01ef54005c03b2840006037f28000408002f904c530801a0ca2c4003a03e1d8005c080006d0800347123b3101721a6f1c01040edf940022029ca0000e0804ccd000a0c80360800277006698801c080000d129c60801206cf9c00560803a13000a908022,
  0x8502db0000508022387e3400120801bef0022688008021278003c080ac27000280807c08004c74c4ad8803607fc8c003ec76d20009408001df0aa1788128071c0800c408030010005a081ee08a83c5000074806a0800065c44910803c080008308001191625890014080823300631080900800bcb0a70b08432080d5c70029848018080138100142480160800053079530c04258bf2400780800cbb002d3c806e0c4720003c9a39b800541f1b000090b5f42000100803e810008408024d7caa8004e0801df90dbfcc80180807f31002ed480e408000bf04c644800c0815913000354805602ce60002e19c2b4010429a95c003a080201d000b288044080156b001540800c0800175075a48801006fb28003c08b1703000090803c08034bb0060a88098b711c8002a080875b00039480a80804e0501f75c806c08000ad080035b077e1d02da0803161001bd883063029dc004e0800d810096f0800208018ad00505c8034,
  0x81451500049880420cfd14000201c3a000c405521800480800b5100bb08802c274990008a08001df049c7c803c0d6c34002a074710000a080008901c13480600a83cc00fc086226700027c806e0801931092398805808000a3023e38805008d706f00002880f40804fb7000330819a542efc029e0801369006fc0806e0800ffb00543480720813e91001a0080f0080227f0192e0819e6a103c001205b040001e080013908292480b20800287005d6080380ad510001808cc0af0000808016082a8b7000a14800c0804f0900032480300231cc00500811449002cec807007485c000c38286c004202274000b605eabc02bc77445c0146080d99f00035081c8036640002e08cd84000c080f7eb00039c800603aec000360d0fa4012e556eb801985b94180010080024b190db8801e08002b307dc34801e04e690000e082f0770000948012,
  0x8008a5011328802a0800dfd0669848008037ab40046080018d05845880320805c510159148126615758013e1d76c40526080079f029310809004bdb0004e01d6040006080526d007ae880c80a7ed8000408025e10507f0802a964d4c002c5caa340016080017f00c738802046bde800a008000b30800139018e89007409132d300001080c40800ddb35692880500a11405000008815a0800061049c8c814a3000c0006e08002390e699c80180802027000d04800608038cf01fb0880340e79c0002056f20000061ef08c00480805a010005cc801c08036e90232bc80180956c4007408018d10102ac80b41ff87400ac08000a70bd33c8062080128f02deb080d00869d004c4080019905fdf8809a02d954011a08000a3125a00801811e5f00038084c43f0000e080e2c344ac001809583a500000c80568690c0006c080152b27e5d8802e79646400440805179022dcc808e,
  0x1a1e400d404275400a60806c9b0011888110023078001882e578004e0800aa9050e64822c080098925440c800c080025909dcec800e0839a79000070805e0863bf300006c83fe08000e906849881f23e9d7c00160835d0500007880480800d5500145880301428780084b9d030001aab3ab4004274f46800224dfe8c000208026ad0bc890801806dcc00010080048b0a2c60802a40c1c40002080014b0113d8800402a3c00054201b280008081ad4f0000c8814a080074593a33c802201bab0000602eaf40050080017502a364805e08001eb05c3b88012080296505651480143841ac0210080f79100224c80160fad10001e14fd9c009c0b3184007a11492800300845f1d000298803c049190004208003cb01a7bc8058080578900ae548032080d375000ce8801c08002a506d1a08012039c8400241ad0fc00720800be9639f30800c,
  0x949e7400ea045f70004008000252c28908048080026934efc080440809f3b00440880660801d870053b4813c0401dc005a05eec0005c08000610800335034d3900761fb68402b40803c4f050fbc8046047aa800fc0800167071df083020801fff009fdc8006080215f069aa0805808041b7037170805409bfe80014080095901876080ac0803551006c18801a08505f700008c80341798ec01221b0ec800d808004b114e1f8800c08269770006e0805a08030fd0006a4803a0816bfb0005b880020e06b40004080060700d3ec80060801d990094208062034d4400d6080043f05f8b0831459f1280016080756b00b454804408009ef16588c847808b6c3500006c8006145b18000e080017532ce84800a080040783b57880061a412c0008b3521c001e8ef97000400812f910009f0806208043570011e4805411d4dc005a08000ef08002a503ad31000a080658f00113480142038b400220800acf007890802a,
  0x80076d1fc9f0809c0804253005998802a080265300097480180801ecb0019cc803a080ae2b000540809809f3700090d7935000ba084db8b000314813ec29180002e0283bc0018053184006208073810048d080161d3874003c0800853002ba4803808009d9013534802a080015b080035b0418e900344e13e0002a080673100696c8050080872f009d24806c0800fb3031e4c800ccf751c0010b7663c00c808006a34e5174808a1f9a3805fe088d4030000e4801208017c9094278802c0bdd40006a080d1ff001dc4800209b228000c080af750047b0806a0805083009c548012080005908000b305de89002408000a70252f080060810aa500012c80aa100810005808001df0288008290080010f1ce460802205855400501139b4000a57bcb8005408003973fc840803e0812bd100010c8042613dc0006c0b3a68001e0800755a2e26c802e0800841001e90803c08011d7000d0880ce0801a030f3c6480cc,
  0xa54f3c00e2080009d08000bf02455901f40800251811c4080880b37f000180d710001800990000020028fc00078163510003c028c88001c080a0df006ba08020081a85700022081260653fc02020801cb506e7f0801403890800160513b4002c0804ee900064c805208000bf08001150b2d4100482070f0003208b3ec100002c8048166574008209c9d8016208006d30121d48168080095f21269480b6081ebc90004d880120802ce90226c480180800ed5174d0c8048082b9690006ec8060080177b00116c800c0805c09009d9c809c10b854001e048c98005208006cd1b00e4800e697df8001e32c7d40010080ba2b008c64802604b4a00042020b3c00101e90240020248bf400c4d7ee6c01740801ca5001eb4833c0801c73083ed4803808ac99d00001c801e0800fa30ab9588046130ecc00440802c410006ac801204b190008408e018003c,
  0x8002b3007b18824e08007bb17926480580807a2300038485be47e41000080802d9d002b60806a10797c008a048348001208004931a0d9c80121c7670007a7b93dc008401f744003a080002b0a26c08026aa1b3c001e0803b23045928802201d7b4001a080e1e50007c08024080266901c01880309966080070088bc150000d8801e08022750012cc800807220c000c0800fef00401c805e92a8e80020080152900b338800a0b7804004401a3a400840800b5d2c149c801e080017f08003f1012f99007c53f40000380541f00072080269b0429748196080037306f180804e08c69404f84a96c40258080013d08003d7030e1d003208001af015d608040c841e000140261e800420ec89c000c080285109e7ec8060080025708003c701c0250096c3c55000540b46727000008802e080169700c08480600abcb40018080074f0030b480140234dc00180800c770758bc803c,
  0x9af0800740814bb1001c10801c080580f0288a8803c3371a000de08001f71128fc8024080156b1eb8748032080010f010108807c080029508d3c08014080198100860880b4080346d000c70804208dfe650000148046081df1b001860802c071ca8002e080018d01f20c800e080143b02d590801853c720003c0818d57000418808e08000a301e6cc81767259e001360805441030dd481581fce640040630abc002601e668003608000fb3036a480b408008410031e4809a04c650037a08018b9002d1c80400800d037fc7c480260800665d151f080b28fd4d4001a0800edb0024c8801c0833fb50003608078080014b03f9f080087220e0002a08001b78b889c80586ad22c008008068c50225dc8036080368f00305080100801297002f70800608913c004207cb00001808d8dc1000030802c0802831000718800632d4fc007e3ec830009a080122b01650c80500800c0b01d66c801c0800371c7bf548096,
  0x2955340012080098500a790800607b1ac00160808837001068803c21c0000048320430004408000b34eb3a8807205e0f4003c081693f0001948004080049d025eb4803e025e6800280aa7a800309edeb80048080007f8809c8803e19c87c0030080006108000b50375dd0252b540d8002808002090800251010729003c0c4f80000608046d3005ab48012080730301ad308018080715f000720807408412e1000038812c08009f700ea2082dc048e68001e57c4fc006676436001a40802fcf004e2880b416ae1000ac01df280036080011b03a17c801e08015050b127080540487f800481576f800060800191039c9c80681d4a94001e08001b10d0420802208005935767bc805a0805db9009a9880480ebed800320800de504720c80345c1a740024080085f0033e4800640ad48007207670400980522ec02260801003188508800c08003b30783008024,
  0x24f54002608052ff0002f0802e4307ac005408002650134dc80e0080005321be4c8048080006bb097d480127866c8002e3a4fac000c041f64001e08021f1072ee8800e12796c000a080e6ab0008b8804e0800cc7789fcc80f6096270000208013af059b6481f2036b3800460800301011d2480180bc25c00c608000591b3f008174019f980344080a8a9000bb0820a08036cd000a3c802a1f76a80024056e600082034aac007a025aa8001804b92800a00886b0d000138802c0693e0001008003ad080067f0051010018080224f0117f0802c08051a3007598801c0800b9300f3c08078064b90001e0800f25266b8c80360802dc50330a880bc4f31b0015a080d7ad00564c818003402c028a0801ae3000fb8806608097eb009c64801e087f60f00002080181c73f0000408605e100010880de080025f03131480aa02c0a802560800eb913e4d4811a080d6430003788032,
  0x80010d0219e4801e08062dd000c30801808019a902ad20801402baf8000408023ef007dd0801808000a304950080060800611048534811a08017b303cb40809802fed000820800acf0468b480b408013f90079bc806c0801afb0103ec800e146030003c0800bb9012f68800608049df00616c8022066bb801dc4af830016c0801039003b2881280800557164c48822608007db1b1fd480544b858c02a2152c9000340770880026080268304b83c8016081bbb70000f0803e0b7164100000480100800061324aa4800e08080410024f88030187b08000a221ab4009e1295780096227a5c001008002f5196ecc80ae3873600002276154003a4baa88007a116c3c000a9b082002c61543ac03dc0800425080059f0080c500d4084c88500026c800c0807a2d003784804c080023bb920d4800c0800eed14efec8012080975b002718805005801800041a69a000c608016eb017fac803c,
  0x80009708000bf17dc0d01260a0dd000380826cbd000460808405d3580046a14a5c002008026ad007a0c800608001e721f70080be4807ec000e0801d71000958813e08bf5400846cd37c0012085160b00034080121f5a54010208078fb0008c881c292470c02f408000590a5344802e08e35000ae0802b4f0050f48006ae7d8800a809cc18001e08075a7007f8c805a08113bd0000d880540dc980008008001b1008980801c411f48000c0801da5005730800808006cd6f6b60805e218b5c007e0bf808000e08004d50037048042272b180018378f28001608007730038c48036080786d000300801e76a24400a4095f6c002e08033eb0007e0802c4196180028081836d0000a8802a02283c00268d9a58004607c0140134081810d001e6480d208001190800281012ac10414c853d8000a0898bf9000054800e0243e800600844b25000278802e,
  0x18cb58002c0801d99018890806c0a5e179000008804e164e64019804d6b40040132114004e175a700186044d5400141c6cf4004e6bd3e00036080c4c9000124805808003c700819c80189988d40006080560f007c38800e0859f4500005c803a0c32e800bc08006a304d800823887ff3001b01aa630004408009e3a2828881320802ba30169948136080065b0455b88006043bfc002a08000bf02806880ce029dd4006641ba900018037f60007e080c72d008aac80a80816c390002d4800403b0dc003c4c4e8c006c086b16d00003c800e123be00058b86fb0010a6866bc002a0395f8005412fa600018080136d002330805e8687f40168080029509885c83680bd165f000004804087b1240084077b8c000206e2d800700807aa5001e1880d80801c73000f788072080161300f14480784dc58c0024,
  0x800d810147e880ba1a1b84001e0800a7f00377881c60b12dc00b007b4e400762a3cc0007e081f55b0006fc804a0800fd10a54908250053bb0005c080283d00360880063c25f4002420ed6c005870ed5c000608000b50800151017929002a0800dd562af0c800208241cf0002f0801c3133c8022e0877f21000024827c02436c0096080602f0221b8804e080045d05277c80260800c2f00a73080700800745002190814c350248001e09b1d400420903f8005a080085f001d9c82aa26b7d000020898bfd00001c804608000e308000e9011b81000e0806a3d00740c80340d893c004a08018b9154088800408041bf004fe0802c06e018004e0deae40048d9cf84009606c6d0008e0815c230006e48362080673100677080840800dc70037a8801001edc80054080035f00d8008006081c73b000234802a080f5290001e0804e049d64007808a294004a04c780001c,
  0x800acf0b65b8801609e1e400d207eaf80104080ace70018a08022c756840156080059900a23080f810960000c01d0380005e0ad2740056080044f07bef8805206b9c4006608002cf2a70f880800800cc7363208801e08336bb00013c800a0cf88800428fc874002a080c2cf00258080080802a6d001390837e039cbc00be08003cb0337c880200726e8000a0d245c0044a6b80c000a08012b91379e882ea357c4c011e080098f02daf8801e08064090003248092031d0801f255910c000a080155f10656080200244a0001c4567c80036d914cc004e0802077001fe0803008004ff002dc0800c0802b3d0a0938801408000fb1349808018b80af00040080069d06b790820c08c9037000068801002347800482688d8006ed8af04008a08008e10702c88024022810000ad93c14010805799c00b4085351900014481be,
  0x4d04c00540812c4900023480c2413798002e0800e2755f9a4802c08006c547f8cc8034444b1c002c08004fd8c01dc803406d524001e07a670004e0800acf00267c838608db965000028801e052e2c001e08030550005f08036088b2c001e0813339000218806a08003a100d14c812601d838024808011e71640488190080031d107c5880660802011000f3c805a08072f5006b58804a39c16c0042080064703dae0808408110e1004d68800c08002d71873c080300806e2900a66080280844c530001b08032a04fbc001e08006530090d08076080350900b8ec8008080102b468ddc80044dc094000201a578000a310554003203347000640805da90019f880f00800c2f078378847c08000a708000e337cf71002a090537f00001c805e08000670606c080d4080050308005090060b9000c08001514d1a00803c088f611000038800a080260f0012e4803e080118d0023d880121c9d24006a080001f08000e5381c01005a0371dc004a,
  0x42dc1800280800e59001e78804808005f31565b8800c0800b3f8cae70800e0840d930000bc80660800151015568800c083504b000070803c08026dd01a938804c193aa000f63165e4002402a86400780801e4f012d2c808a08015f7003498805a2fe34400e00812faf00271c80dc020b1404ca01aeb800282234280048061d28004ad9af24007803a8c40036080e1ef001e88804c0933c0006e1b4d2c004c080248501d40c80080800305662d5c8006093c8b3000010802e084d94b000294802008082f1001c5481d8ceb9ec01c80800a4905f67c8068035d74001c0212f400ba081d04d000c78802c141a00001e080028700a8dc803001ef64005a08030cb0057d0804e080881900a5c4810008015cd00b03482360802e01002eb881200801a4d073e5880700807d0900dbd880501781f8009008005810735988058080018500b0588044080390003403a938002a,
  0x8000ad9bf0a0802a080016701634480249ad57400b4080991f0017948036080ae490005708096088f0810000e480980800b5101d2fc815a13a6a0004a08005d541f114800604e2000034080826f00adb880080adb88024469e100033c08916390000a880e0033178003a0800a31a127dc8002080008b1497108030080082100b090802208004691ddb4c8090132174000e08020ed0b369080120801d4b02e78481020811731000518800a08797c300009c806e383d38008808005990131b8802601e094001662193000900804bbb039ab0802a0959ac00180887fe9000024803205cee801260800e6b007cf480240390c4003008ef86300004c808a08002bd0148c0805810000539211b0826c79db1805f20800503006b1c800c0819cb100018c8056080033d08005b3005ed100a0080296f001350800e32a58400240cca7170000048028080091d01a814801808001f3080039701aa3d001e080035b0044d0800808016bd01c520803c,
  0x8139510013ac80720801e95001f108028080b983001320806e9e14cc0006b57fd8000c08000e5021160801e0803aa900b82480360824403000658804c08e62000080800239246b908144909a880160111768031a080123100e8dc805408006070b92348012044548001c080121d002070800e08028f700168480600800f250b11f4824a080049311ef20807408013930051b881860872e870000dc80ea08d038001e13352c00300ad8dc001c08002bd0e1a8c800c506424000609f1e00018022d10002408010a31c39f8802c2e9e50001e0a6754001e0800a31008678802e02cf64002a080031d01eac88020a12418005a43af9c02d008014b101f7148240091465b00001c818067562c004c35787c0014080245f0671d4800a080018527018080420800ddb00275480d27270c8002408643910000f080260800aa9003c7c8010080153d019224800803ef24003a,
  0x8031b100712880b0097178003c1fc2d0004208032ed000f5c8018035314002a080c911004e98806c303d70001e0596bc004808000fb28e844808a08009ad0044b087c608004930327cc807a0815f67002d508046086cad500003c8002080563900038080061b07fc003c0bc1265000004805e08000f1581ac080d20811e7300114c803c172824001e080461301b6788002250ab4003c051e74006a031f380030bd86b800060801acf06eb448008080035f007994801c1f03ec004e080a039002748800e0805f47001564801e6ae290004803dde0004616a46c001a0814f390004608004dbb0e8015c0800e87040e60824c0802b6f0038b884c2909f24001804f104003e07877800100800083080037705dc790008083664f00050880d208013d903736c802201a70000122f65d4002022a9ec0066d6e23000a8081573d000580804c0800dd314fb9880aa,
  0x80396b00a2d8809269f46400e8082e8b9000654808c0fdc3c00de081241300086080a008013870c63608354089db730000a8813208003cb0075e480b6080018d024c288006080644900038c8010080ebfd00593480680809b9f0023e480063798a000180801cb70472d08010080009d16ce30801207c8840008080188f00de9480041bc564008601d1880060067348001056056800120814d8500023480c8082c94b0001b480420262300054082fa110000f880b80800cbb00754880d8420f4804bc08001010cd41082d05d99900012190c8c0002080024b00b7e880400800185035fb880063f13bc004408004c105f5ac809c080015d01ea24804e08000c7017f80803008b282f0000a0805814d6f0002408001f31c78f880146fa10000065ba0cc00540812a990006dc805a0802b970ae96880cc0cc80000a20806d2b01d9fc801604287000482136000060080312d001a40800c,
  0x645c08003a08010bb0063fc80de0800f17016a58802c080c0d7005990800605c6d4000a08021850031b080309de1b0000e0847daf000094806015eecc00040836f400c60ddf4000260809da9000f5c8022080085f26ff10805608000e9012e2c803c04ebfc00160221a00036080c71b0005348212080008b0197508370033ab00006075d8c003e080b21f00bf788010bcaac80056080152931e01c8054080ddcb0004b48474082b06d000224802a047518002808000670e28d8801e080015b04374c800e08004810ee0108004399d08004208005cb08007f70041050018243e94001e942e58000e084a2030002cc802813ca1c000801ebcc000a08003ad12586880b40830c7f0001e08014080723b0098f88004080004f1631d080060805a7f01910480122aa5c00146344b640010055cbc0002090c5f1000010806c080a7e30042b8800a2a79d40294086d53100003c802a,
  0x8021e5000bb8802608717a10000c4807e1b83500006055384006c1c700c000a08002d708004d5009fa90056080230300f97c805e9d45b00074080040f048fe8804c08139d50011d0811008359b90000b0835a95e3f40072220e2804503f5fc800d20806e75003554801020ecbc00b4080043faa072480120811933000c48804208006a324bdfc801e08003d1005bc8803e2b415c0004080023b66c4bc802c080026b005e048016080009d1b4fe0801e0eedf4000e09b2e80040054918003c103050007a08011fb00959c800a043a5800480800515004a588008084584d0002a88004068760008008000b508005b3021a6100840a1ca800100800f9509e3b8808a1705ec00240801a05002604801e086f2a50001208102a5a37400f27fa48806760c70d4007a0800067080009d0aea89000408029f30005d0801408007b501c078800a33dd4c0012080120d004a70804808007cd2d79208074,
  0x83c2fb000418800c0b16d0002450ead8005e089adc90000fc80368fde40001413b2380018080ee4f000ea880128453b4003a0801b830063f080a206d68c002015251c00e808c107b0000848290080040f62569c80cc08a244016808004cd1accfc839c884f540004bcc7b400800532b40016082cc800200803299014be880221f503c002a080028d180150805a080929900021c80200800ef90d4b24804e7af620001e0c1804001ec6987800167546a40030080340101764c80260800f7f0265d0802208001f70220d48114081add700009c803c0835a6d00006c81c8019fbc026a1e286801220808e630004048006835678003608038a7000a6c8028c68994032a02b2a800f05abe98006e024d0c00520812c47000a3880068c5884000e184220010808000b508007610208310046a8cf0c004a3c4bb0001c,
  0x83f868005008005b33219b8800608131cb0001cc800408011a1340efc8006087f555000078802a0800b5117a33c809205edf000e808074b900708081c208005cf5d267c80440800337a5f5ec80404671cc000604c1e8003e02b174001e0838aad000050800408002b3009e58801e034f5c00240818a5d00012c80a415742400ee0801e2b000d8081880804d9b03a550825c08011f5002a1881a608006ad00431c80460808d0d0100e0800e0808b07000934804035ca6c002c05adc400160831cab0000c080080bed90000608024af0040e4802294dee003f00800283bb8780806202d16c000a0800755090138802c084c02d000070800a38490c00421ada0800923f818c013608025b100ac988036032814002a08404e7000078800c080021d02d9f080300ac17000980804d3300efc0831674c61c00840801b9d0c414c800608000c7063d80800250fd7c003c080098f20879c801e,
  0x27ea000c64b891c003eb3d7e8001205d584004602c17800d20800acf4a694c80200b32fc01360808f99002e08801a0d836400c40800355007af480bc9efa040042090020001623166c00a80801db304a37c8014080160700af4c800608042910018d08150019c3002e60813e91000204830208000950800481065fc10010020a6000565cc42c001c08f04c001e0ec100003008000c5083d60801e08002f50f7a94800e0ec76800782deca801000800e1d00133880aa0280dc002a0800125021ad0805a982e4c001e02f8c000065f110c00106adcc4003001d9dc009e61f7d800040800095086c70806008028d9001950806e083104b00024480e46fa39403f66b1e600184019b180012081187f00108c802008028510065cc80040d710c0036080246b000cc0802c081b217000ce880300897b050000288040,
  0xb79af8014025e33800b88eb79801aa3e529c05de0801d7d00df8880600800c0b00bbe8800aa2f8f4002c0800f0700e41c804608007f70081c0802008001a30afc008090082380f0007a080221b49bc0006080782500027080181d02200012085dee100021c800c04955400620801f9900d160805e0805aa90004bc805601eb180030979178000a024d44004a61949001b01e751000d0082410f000090806c43f4b80036080004f2aeb2c8090c039e400740800e3502cd8c86520ada00000c08518570000488006080ac1b001284800813553c00404477d4001475743c00e40801079006644800a08b403b0000788014b734a0002808000970a61d08062080250700151c80967e84a0003c08005cb0821d880c40805b49006660809cd2afc800260853bcd0001ac8028080c02f0001d480a40b83699000004821a0348f0007208003cb44295c80c6,
  0x4e826c00520800a8b044c28804e080008b11ada4803c080002b0b8dc481aa080013708002c5013e01033008003370ef6a081e0080003d108420811c08007cd010a38801e08054530022cc800aa2a458003008e15e30000188014093f8f5000010806c39bf980016bf13e400060800097080015b080641005a38e074009808018c1112f2480120825f45000508800c06e5a000a008001a326796080c00800d870061208014b037980052080031d00879c80ce08000350553e880120800071080009d0d030d00be0806e95000cd8811c117be000a2080076d018514811493425c02fa080046906df4081ec0800833009488802e08022bd10da9c80480802d6107a3c480422fecc80024aa5890002408001f308004d500b929006c080151f085f508036099597f00000c80080800cfb0018ec805a0b392000a00809d610023a080c0080010d00d9e08096590634005c0802417110aec800608006b901bcb0804e082e1150000a4800cad249c0040084086100036c8042,
  0x8006d300281c80a8080006708005db03677d00ae11324800060800059472cdc80040807a2d003924801a10991000166c9dd400123b6640001201dc64003c08079cd00117c8090566b2c001408016150310948012aafde8003c08000c7080013d019b41001e080c20500797c80364f8ba8004c0800649829b00800e2fe3b4006002128c0018955e7c00a09c8bd402ea4d7ce0012c0800a1f002788836009d4ff5000008801008005e700b478800e62d9c4007208000f120160880040809b51005ee0801a0800eed07050480180800e5700d8ac806c79e35c00585915ac003c3c126c002a0810229000168801e034fbc003208586a3000118803a01a0340024080028716cb2480a47d179c007008003a91f2bc4808c0254cc000a08025430135d8800c08000f153e32080304527c0000808024190328f0800a13acdc000e080286100298080b2080125f022ca48008,
  0xaa67bc00060819ecd0015b8804603d89c00180800e9b00786c806c081e26300009c80841ceedc001a05c5a8000a08008e1306b64801e08019990008e880e045bc180198770ab800a822a76800b402a1700396019a5c01da08109630002b08034021c18007e0800d7900120c804806540c001e0802a6b000900800c08012d1098658801208003b30b745c807e081fc99001668803c03d6b00038080ae61000f20801e270794004c08084cd003bc480181c683c003c08210dd00051c801a234a10000c7136d800820802fed026ae480140f2dd4000a185ec8000c0840f6d0000c080420800119053fac8012080004f08004a9041ef9001e326e2c003608028df001a1080560b909c0046083788f0001c880c896b0a8006a0807d450164dc80445cbcf40280080095901676481eca6a3dc00aa08db0a700002083c4031578001a0801c8b039d7c8030,
  0xa02fdc00349c5c34000e06ca28002e080009708000e5076a35007a077e580070081c43b001728807267044c000cd4d65400300800e4b00354c80ce0801f9100cc4081620804cfd002aac82d6080151706feb084ce20bc94003a0800101014ac08014080c173005df8800a081572d0000cc80420cf7800072c0a0ec007e0801b05002ca0800c5c4e28005c08042730074f08006117a7c0016080556f00994880200800347027f28801c0802dc5063060806608074a7000ad48042803cd00018080acf90029a080b4080026500e5c8802a084b1510001bc80382bfb74006408002b32c5d94800e0800d4f220c70800608107b7000154800c08018b9002dec840c080058f0bffdc81ec0800f0b00c1d4829605a8500058080021d0a28a0802608023c90c00f4801806f074006a080125301bff0819e8d054c0020080017f08003fd01284500100bddbc00080960b1900001c800c042be400300802a1301cb148024,
  0x8007b50031a4800c090b1f100005480540801ca50f368480843567cc02b48f0e0c0028031584013808029ed025e0c801a0bbaf8004808029ab0024f8804c08fa67b00003080747280d8003008032ed04ab18813202c584001e05f0a8005e0a239b100000c805608001a5145e2082443cbf58000e0800eb900176c800a08f658002608ebd4006408005fb007e54807201b45000cc089cb690000488050041e1800280800ce500edd8806e0991cc0034080162502450482fa1c5d5002b40834e55000178806c0edd30005a080078b01a26c804e08008efa1fc2080780805c0b023690803405dfa800624d7254003a08005e79563d080360800907752ff4802008076f100334c809a08002510170d0809c087b7db00004881161d6cfc001e0800af306f0708012035fd400040800dc70016748074110b8400040802b33002f64802c1b6f7c0028080790700075c8050,
  0xc54948009602151c0038080302308c80c813e19fe70052802ca8001620804f7500ada480160808851000bd0801e0804f8500147c802430f5ac002a08234610000d880484cf1e8000e0801ec100496c800401b92400b4080006708001f72d4ced0026081e515000b9080220297e4006c01fa1c009c080236304686c803c080109300aecc801808001eb080035f0250ed001e112de80080080038b6032188028080006d0800641045679008a07b1bc0006080328d003348801a092fa4005a7bc8c0003c081e9170001188034069f6000b6041e3401300800407025e84800c50454c0048d0f44c006c0819ee900030c8048087381d0001bc80080802273001e64807c080089f002e8c80300801f7b00150c800c0953c4003808003df01d5c480580800f4f002f7c808c0801d7100115483ac0a946f100000c8074c731a40088080062f0134348018043104005404d49c000e080c8a10002988046,
  0x80023b080025700d705002606ee10005208000f1286224801e080080f01eed0804408092b9000f2880160801871000dbc80320a03880010584e9800b6188bac003c08018ad199f2480160828a09000498804808bda7300001881080800be124dd88801a080a7400600800d03144574803c117f7401020207980006b696240060080406100058c8030080052f37a1bc805251745800ae0813d810022d48078080300d0a4d24824008009c701593c80720800445012fa884b02d6d6800e4217a70000266139400041b663c000e067a08007608000ef02cc04801e07bc0000320800e350ee96c8012c043a8007e081052300267480400800f5b0061a4808404923c00080800ddb007334803c080112d1e57ec803467c8840002021800000c044498001e0801933002a64808a7837e8003c088de8f0000e0815008005dbd409808034080033500bce88002080183b0031b48016,
  0x80149f0e37dc80cc08004eb0059848118121b54005c250e4c00e408004cf045854833a0800097018be88074c130c000586564f000246b6f580002632a7c0022080bd61000180804e08012fd013a0480440236cc00825db808002680de6c0066080022d6e5b40803a0800065080024116b39d01d0283ab400300d57dc00660800f47001300806c08834fd0000c880040800b4736d560801a90985400122718f8007008281b70004388030080178d036cd880ba080ba530006e4816808237370003cc82a2080de9d00010080a0080016f970bc0805a06579c000208009591b1f48808e0885fdb000054801e08005ab08006c5005071001a0564a40084081a14700058c816c9a0b9c01be08014450a72608018b9fcb00018080189b0038c08024145bf800180802da90959c8800a08354250001bc80fc084bdf300003c8030080032b008fdc8056080005305db30833a35e92c007a0803ff10179c88226,
  0xd9a52800061265bc00220801fb5016a28806e0800e5903da8c80e808021350198fc80a2369018008028afc800180807e710009f880960ef32c00960809bc500a2a0802e03870c00ae08013af198be8803c08000b506dc50810808069b30017a0802c1316c800960803ca7007034807808033410009d4813e6e663004cc3009d80014096c4fb0000108028036d200036067a040012183030007a7b64b4002876b8640002986258009008043f900051880340819c0002008025cd038780801c0b8a88001e080762d010a0480140809a4f001d74802a0bd9d00028847bc00012081d7bb0001a480200805a7f0074bc801e083262f00026080760800737aa0ba4800208002cf08003c701099100105bd2b0020408022e10bae8881700800757041fa8800a01f50c00620a735000a00802f11001b30806808031c7000a4080120b371c00460801ec107d3108056,
  0x6407e4003c080062f0055dc805808375ef0000e4802a08308ab0000f08206ba0a3c00105a68dc0006500118002a080a17500c1a480141bdbdc004804ed3c00280d200c00aa1e57c800940800f5b000fc08440038cc000400960c0001408002cf00b66880040800cc70b2bf08038076d6000dc0f4608007e1db08c029c04e0440024268984000a030c1800087b71a80024080006b08006c502f00140400800071209580801429afc800100641e8001e0826ca1000b64802c0803a2b00f70c80be01ddd8004e1efb7c05d2032938001203c28c01140800bc30166b480060800463006e508030080497300187080880250e0001833e850000e084852d000224801608017f50051a880120800b6f004f1480bc0802d4900116c807c08003a1017604809203ccd00016d919ac0062080cf79002800802208e26c004a,
  0x999ea9000024802401d73c0014080ab4d0059fc8006125ae800360801a690014e480124d0a38000a0800047080026b2a2f95005a6f7dd0009e2995dc02aa42b2e00156081faab00027c804a97cbe00036b518ac003a08003d701950080440809f950002688018080033710a528802a0801a1703694c805a080063d008e4080244cc4a8000436a350000608005570c123c803e08010870506a8801e594b0c00063667a00100080059f6f34e0823a03d8fc004208788f5000168802608004938294ec800c08005290040c4805401cf3c00c6080021d017e70801004749000140b9db80006080101f0e44f480220f8aa8006e5b78fc05ec080111500258c80a808080770002dc800808249430002bc803c09b336500001480160828ccd0000c080065afd14000c08670e100012c802008237c50004ac803c080079f13195c80ac080294700791480a4678604000a08c8c1b00003080f2,
  0x8007bb02a348801402a430000c024568009401b630000c08009f543bb88802a16a1e400240802b8d02b68c8002080391d0764a88040080b1f500073880740a02d0007806860003ba08ade8100001c81f0080ecc30059c480620801e71003878800c080064906f95080285f9880004841bf5000020398a4002ed2465000ae08000d308004e102c455014607df78019c080007108000bf02475100382135000082081a0a50003b480fe0800443016600802408002ef004bf88046080a4270004bc8006080006708002410281a10042021bc40194099a04006a081c5850001e080de0fe154007e0716e802a8aaa148001e083e9f30000c4800a0802467001128801408000d3013760807c0806dc30005e8800204dca4003608000ad025b8880183c06580016080055d2e15d480060800013080022d5fcfd1005c0634b8004638117404e808009fd0aed0c8048090360900001480400807dbd0002348054,
  0x8002ab00ba84801a080fd6f000a7880167a63c4003e41d1c0005420d718000a309ce400721ea620001e13c3d40066046e1800120608dc0024a68aa40056100006b17ff80800436edd8005408000e9b8a6708030080026b01329080329e05ac000a080a7ab001158800c0800481093de0803008011d1141180803c08004630dba38801e9a482c003ca2cdbc003043566c000608001b70d33c880420800305080038b01467d001e2c64d8000c08446e90003f08014029128001c08002a58a363080ae080079f05f7b480800809815000de4808808003a102d8dc802a0818ae10000f08030676c50002a08005930b796c800c08021c700d59c8056080a81d002b78818607efdc037c081c23b0000b48002168b500166080144d014c9480f808056ad002d4481b040552400120800653d35fb080520801c99004524802ac9640800420351fc000ec3f2680010,
  0x44726c00340803d730034a4802608005d10145a0800a09216c006208006a3016c28803602adac007e0810a2d0000e08018080020b015710802a23aa04001cda40b4006c7c761c00b61241e000961669dc010e01adf8028808003010afd488022a857fc050606f388003c0812f2b000a0080460800059034134800c07c31400261bd3700076059a0c00148a8014003c0800fad34f44480460802d1d000888803c080012508001912110810048080041b00ef108036764f64001808000ad080027702316d00180906240038124f04001608002b320a28880720800d211e4d648006080438d0108d88012364644008691955800128a352c0028080045d00ab548072080376100fab0801a08009a943b214808a080092522ef088042ac7af4043e08025f703f818806c080098f00239080100870db70000308006085dc4f0000b48026080007108002f909b0690004084edb7000030802a,
  0x470f403d808049550098c4825408ff27d00001480b801cdac00ae080066500edc0802a0803bb70007bc8020087cf3900007480e808000df0532d480260803f5f0007708070080003d08002c50632d1001408002ef24a7c8806c080101f0029308046080006704a2bc801a0800305006eb0808e3def3c00200c634c002e08001b701bc788020080698900057880520813c2500045c805c323c740082080cb53007638805008009f7003f588058cc3c7803e401b480001a080b5ed0055f4805e2583f00006087c861000024806817770c00220805093007950821c01e8580008080a939000208800c040b70003008065a5002170801208052e50048ec807e080090013c077f88007207b77400542f0c64006e08e370001802a8800034063018003808087bb009718804e081f14100032c801808a88c00160858361000030800e10865c00368bf018004802d9b80042,
  0x80801500a6d88138080003d08002590b07e9011a2145dc005801d9ac001e09a12800300817fdd001e48804a219f7c0070080013902c7b48014082b0490004cc809408076db00098480a80800f6702745c802c0816c8b000eb48028477b34001e088afeb000090802408026350798d88012080215b046d04803c080130d004ecc807a080263b05afc880046178b000780806779022980804a08f4c1500002c84de023970008a0216840042154ab8003297910c01506d4fa401f22e67f0001c5ed328004a0800a3d03ef2c803a0800ce301da90802435719800567e0f34000608510190001908052081961b0000cc80602ac354003849ace4007c133c2c003e08001afd87c788004082ce00024080044f011e68806c0801c2d09ed00800e0800bc3001cc48046029b68000c7dff40004e0cad3400380828c4b000e6c806608006df007468806443dbe0001e,
  0x800623002904800e0800049080010d0cf3d100888c5e60002a0807dd500ac8c841602be200024080016100d858802209196ef000024801a03dca0005e0199d40002080014b06bc60807c080006b099d98801a02fd640090716974000aad4f0000ae2c4894002a0800827036c90800e08000bf019fcc801c9d9224004207ac2800840810097001950801408006a102618880485bb088009607f0ac013808004c79877e4823a0802b69004e08805808031c7000738803c04ed8000f608086b7008b44800608023e301ab68810801db3800540800c31032a90836e351a9c00460806c290146b880322e3fc4004e440f38000608000e902350c8004af1fc400481e3d2c006e26892800180311d8001c080a7fb0010808026ae685c001e0bf428001603b3c400060800581016d4080600800119080011b0183010158044b30018008014b105ec30818c,
  0x243488001c05e830000e08031730026a484562e247800180803a870015e8802408012d100b57080100800fd9005eb0802a08b9bc000c5a73ec004208000a308000f1228a81008c17cc08001c116850007a080016101032480900800175024d048054080276d00400c8066080060d01e84882e227171401120800a1303f540800c0800745003ee8801e080004f080042704479d0042065658006626ed7c0012102138003e084024300004c809c0bca61f000004804008018c70073bc80d8081733300126c81880800a9f2cd2ec8208080700f000834814cb8e634000a080382101333880322e29a4000a0838cdd00051080320801d0900623c806c9a7c5c001e08053ef003868801605f394003008005ab02c22c80120230e80074343240002e1de8cc012208193b50000a0828c19855800b008079c90007b880040801b9d008460802a083ef4b00018c8012080269f015fd880320803c3504154c801c,
  0x290294000a084995b000030801e085698f00006c804a03a040000cb774f800102043d800620f79b400a208004b10cf80080c6281cec01d27140f001d005ed500016080007f0f7fbc800815b89401962b42c8003608022e500c03c80561f25b0027ac7623c002444358c006008000bf01a43c800208279dd0003b0802805bce0000808cd193000050801e2ef34c003a08001fd00d4a08050080363b06050081ec08001850a9f88803003d3780006084178b0002fc801c07377c003c08002d7080042500c48d00028ad52802f20e74ec00b422feb40330169dac0012153c48004e080ea850032dc802620b9f000b8080366b0082e08012080bd710022ec801e0d36800014025378001e080045547d1dc802a08007c30bad78800c08069830210d0807e0a5eec000a5317e000b404be88007a35eda4001e,
  0x80cb650004708084080969d0041c880ac09fb70014c083ca6f000158801cd6e5a00188080d2e30007f08006080031d080035f026c8d00e806252c01680800a311ef9b482e208027d102382080180802e07002f7080248d7548003208044fb000dac8096137f680004041610006208001fd03e0248034080281f009264804208001f70ce9a080c00800ed55732a0808c03e6c80016080fef500036c80323bf5b800063bebc4003c545fec000c15709c00300200e4005a355c780022080060748690c809e8c13b80042085e7e700005c800c07e16c004808069d301c5bc808e080002f080004704d7c10212080020b00e51c82260226b002d008040b1003e7080140e3d980076080cc590009cc8024080d433001ca480020801af3001db0803403e2080032082f0470008bc802a0376f0009c0800f4f033838816616a8bc00d88be4ec000808bb0130000348012045f880012,
  0x803119085210801c080018d00a3f880c804b3c8001c02be300036080b22d004fa4831e08015c5001908801e0802bfd00414c801a2c2a9800b40852b730000d0800602154400180b6f54008208004c70b8ad0801a08006f10025f4805a0801f0f00a9b88024080002b1fc5208012080366d004cc480720800b51004888808808001e702b69880ba0226bc0026080016700d258802402ec0000a00805fe30264c081a608034ff01db64807c08001010800185034a350090c1dfc40246d775d0007a01af7400661f91f00004080061f036f78802a089f9400266b4c38005408265c70001c080c006b8c00310029be000c80829baf000070802e0ca35c001a03340000520441b400120814c59000168802c999820002e0800445004e0c801e08003590118c880361505640006241cb000020319b40042020408001e080aa95001fe480180807e010145248006,
  0x67fa64003c080006d0286bc807e115b78001a0801f4b0c5a2c81c20800fe900524080ba77f2cc01d407810c027c03fa1c000aa80ee80006080024b0134ac80480804f910030cc807e164e8000660801c4b0016bc808006a6f4006a27ebe000600800283108ba080843d6de8005a01f014002a091bf0002408032350029b8800219022c006a0803ec302ae10823c080080f010748802806ec58001e0800355d055ac80620826f210000b8800c0800b6f85151080520a2f9c000c4b15b400120800c950046b08012080ded1000dd4803e0803901000970803a1d5efc00480d527c0044366cbc00220800035043a40801408156590003688028080177b029d48800e0fc50c001608000bf0c9900807a03a2ac0028080c2890025a4805601e53001080801d3f006100801242feb4000a08005294d58788162662c6403125672a00068,
  0x80016f02373080c80800bb90015e0857093f7c0000c08003b30350c8800a0801ebb00429c806c0227c4005a0803eff04a6e880080801b4102bc28801602070c00421616e80006080012512ee5c8006080060d00d4d0804a88ca6c001e08002650161608010099fc0000c08034bb027738804e1fad240048080016f08001c10378e50012080476f02acd880320a0149f000014804802500c004608001f71de338801208039fb009eac800e35e4980006080366b03d1bc80ac08001b700900c814c01eaf400e40221e40084747dc40076081f13900042080f601b84c016228c4d001741406880044080041900b3c0803408140800320810d2d00142c805a0c104000a8a0f8500058080184d15aa4080d408011a148035880fa082461d00054c80440800bfb00238c8030080005308006a3043d9d001606f27000540800b8d3acf08802cb6f9f00088332280001e0800ed100b76c806c,
  0x620828049e09752c0162034ec8010e0c05ed7000004803005860c000a0802fd104174880243591000042039c6c0006080011b08003a90555f100540803a67001968801e08007c90e871c80540802b6f000a7480061a5818010a080008b080024b03f1c50058080076d75929480066e092800089d9ca8016808004e199111880a21a9ee40022080015d1522e0801e82bf6c0036c6a998001e711324002a0800a9f009dc88030080179f074958800608019ab0009b4802451849c00fe0800d795d330880f60b9c0c012c08050fb000b9c81960801609006108800c054990006e038b6400160800d8d0120d8800812b1b8002834e4080024038e80001e06810c000e080778101638880460821e83000fe480300706d4004826726400141ad64c02a6c528f801f25350dc0004080092500b9ac800c12e82c001e0802b8d0017288024,
  0x245300328646f80000808001511a4af08030461e70001608013690049d4803c0214bc000808001077c1b9c8082053a7800020801e6d007c9c802a08000e5019c00800a14469c00060801f910c726080180800a7504b5d0800208011a539c034801826ba14003408541010000b4803e82047800be080655f005ea4803008b224f00003c801e08000b30160808036a6f35c003c08010e70012cc81be10001d300a5a081c00801709017820802a8510c40068202f34012008030cb013f54810c2b2744005408009fd0019bc810404303401140bcd2c002208005811fbb8880180802d07079de8801a08baead00002c801203ad80001c1800007cff19880140b4e600066722534001208003970cf670802808005ab005fa0800c0a5b28017a092cac01380531e400020c46600012096f44001c0808d3700e7cc803c0800a9327e21480120ebe1800c8,
  0x5c0700048080143b06a4a0800e08021a10932fc802408004d5005f8c801e0de0800082080c4b7008dcc80aa0456c800b20433d40072080b105000c6080da08cb09b000014807006d47c005c020a4c004e090f385000038802e16de2c00320800ce53a64c8800408038c50056d0801e082d54d00033c80242098440068064f1c00242cbb8c001694dbf805f008260050007a88214122e200048049050002438c59800800802db30007d8800408001af074e80801a08006d9d51e1c804c16499400140805a85000cd480121758280052b19fe400ba35d270006e08005a716653480400815c730007148008080ef1b0002d4801e0a35880006036ff400280800d2d0084fc801e025b90000e06ad440124080042d00516c8054473214012c08001b7015804814cb0eb04030611be6801cc1e65d000440800971018508800c,
  0x4588bc0020405b44009c08000491715ec803a08003b3bb31d081080800e094f94408050080c4bb000d60802808005d5bb119080a21b68340132080153d035b3880980809bb70063f88010080011508008e900cd3900244775d0009008071db008c70800e413b7c001e2a53a800120288d4001804600c004e029228006a3ecd54001ab05ba005400669a0006608016b521a64c80160835e8b0000a88044522ce000ac080058f10e918806609b195100000c801a1df038013601af040066080008308002bd04f4d100065946840018080ada50027fc802a0803e05001380800808b750006a0819b0b0000fc80920802e19000548801208b97f500004480f00bbf915000004800c01b8cc003c5fe2ec0004080006b1923e48042059dd8003008018130121f8804e08000c706e064807203ca680410067bb8013023bcf8002a08000ad0151bc81760847fed0000588004,
  0x734d90004208003b9126714801212f348000208029a1009cc4800408006fd1a96c4800e08421010003a080163a1dcc0074080042d027344801c08007e10023c480723ef0100020b915500012be423c0066080076db0f80080d6080ce150089ac833808003fb0405a48106175998001434baf000760326c4004e0800eb905e5d8800e091084001e0802605001010802e08108110048e480bc5f81a401cc028df4004a08009550061f080300806415012a708018089e23f0000408154080223110ae08804208001510800347011b5d015c08016e1002d5480aa080321700051880280800c5f001a28802402aa50004e29259c00320801915008ab08046085f9cf0000fc801412d15400460800fd102a4b0802002b8b000cc9dc4f800244abe7000400800fa70052508014249fe8035e0804bb5000b0480bc0a081c0016082687f000078803e01aa4c001ec8ca50000a,
  0x80022d0a3a4c80722a7518004208008e1002664801e04456800180800f0b00337880380284f800d2044f24004c0802ba9063b6480483976ec01a40800a4999831c847a080098f109da0840831173000500dead00046080fe09000ce480087fd0cc000608002930073188006080e3230001cc800c0fc32c006c1131a4001208020e70073b8802a10ac5c005a04d12000160800d4f00285c800207acf00064080686b01ad48801a0801d3f0358cc803607b8d80022106adc002a0809a91001d108008080083304f7608088539d3000120800283085284801a0800133080031d030149000c033fe0002ab735e4006c04414c001608000a7baab78806208008bf02eb94802a4b73300118021240002008006ad00b3808118406cb002120800ed517c39c8054080044f080075700632d0042080016f024700816e0848be100008c80480c9140100000482943811dc011e,
  0x80007122a6e08006080011994c21c801eb1b54800220801345018c8480ce08016ed0167d88036080051b03876480ee037fb0028831ea20020a082ecc001405572c005a0e98f0004208001c904da6480060951fc700002083889ebc5000f22505bc001808012fd11a58480289c78b4002408020c301a004800e0255e8000a081f2f500069c80180803aa9000954809c080005308000ad073b9d000601e00000080802fb30402d080541ccd680060a6f6b800480800acf0b48988022600ccc004a0800823022a20803c0e7e3800460800185022644812608181a90018f0808003f890006c5a83d8026e1e290401e804a96c02040800107112f648022080753d0123008014043838004c0800fb30096c081220801091008f2c803c0200fc000608093ef000898808426d5f00078080057701af80804e0802e85032dd48046080013701c908803016fd880006,
  0x1cc8c00ae0be8a8000878a3a80066043fdc001e120dd00054d554980060b35528001e0d16bc00220817f9f0000d88036083e8db00006c80fc080076d29e5e48012080007f2e42e0805025114000660fac24003c02ee940006083727f000730802a08009fd005774804e080319f000c8080220c0f9c005057a9fc000424eb44001808015c10c8f3480482f3484004a0800cc73628c0807c045918005018a2e8025008000a30e5008832617389c001e020a80001602927400981a632400a0212004008008b072300002c80300801b65019294819e02dff8012c021dd00046080a6e700060c8024b1b0ac001208021fb002ef88038a8c658003a080300d04cdac809608017f304eca8805a9448a4003c08ef89300006c804ea8b2e00080618b200016024324003c080017b20a1d4800e,
  0x1675200038093633300001080644677a8001a0815fa7001b2c803608001c9024c588034080013705b860801208011390023f4802a08509d70002588030080986b0006d8802008079b10002a88028080015b02bf98805402aed0000e97e7ac001e05fa08004c09d3e0006008000d3130ce0804a0806b2300055c80c4080124707abd480681d5c6402a60800ed51ab07880ca5fc9dc009c05337c01ee08000e308000e508338101e6080018d041d5c8034094f78300000c804250cb38006008602800300800c6d1fee5880a8049cc80048080002f3f96d8808408003a102b74080089c3c10008415a7f8001808131ed000128800c08000a7020da0807c0800a61a2cfa8804a0801e0108d57480160209b8008c024c70017204248c00300800f2903b51480360800a7bd901a083cc6f9fd8000e28b0ec0040a02654001e08058df0014d0804408003592f68b8803a08013070942848318,
  0xe4cfc00266141d0001c0481c8003801b118008208007bb027534801808008690059dc80a2200000365d510c0300803f67027ff0802a03e2ec0144545bec006804765c00040800f250010bc80600802c9f0510e480240803c1f008e8c80189f2514005c08181f70003ac8004080003d093b7c80500800a8b0926d480b214e4a004f80800c410104708122080178d00190c8054080006b080006d1f274d00ca27b190003c053a4800200921945000038808429b910007eafa1a4005ebc4018001808000350800137a28e99003c090a500032080680300a11480220ad83800260809ef500058c808e080004708002690791414060080006d0f9000800c0800edb002e6880120818ee90000fc801a080640301cd50807e080037701fb448052080110501d91080e4363af80062040634005a01ffd0029e027a8c005c0805cd10032b484ae088271d000120807a080006b055744807809428e9000014808e,
  0x80025f07c2cc8018b2a13c0026084140d0002e081c008001fd0cc7e0821008000ad02d90080ce01f90c00ae0804f6d00b378830c0803c0d000850815605dfac003408110c500216c800809bbf4003c081d8010002bc800a080004908000531638c100804444c0001055722000120a5406b00000c808046939400283a90bc00020834bd700029880c40800c9501d52080180802abb01d31080120925a4001841b65c007e08124790014a0805c4c1978017450cb0000b8091efc9000030803e0800f0d002c9c8028080074508028c801ec292c800301de218006002e368001e0812805000d2c839e08001d36fbd50828201c09c003a7ce8b800ae08006470039b480244bc8dc0014245b1c003a08000e5ab3258800c08025cd001fe0801e080037300e0c48012080661d001140800608003df1a114480320804bcb013030800601c37c0022021f00000e5a55fc0004,
  0x9b61a4001c0805eb7021f3c8002862de000300804d8101e200806a03cc3c0006081f8b9000120804204a2a4002a2921b8000c080017503bf70805a0639e400080800dc9018f8c803aa8a188000c08012410017a0808a3bb01400141129fc0070080008b1e5c3480d80800af100165c80060612480012080010d52710c801a0b86d0003608002f500f7c4814a0800943004b70830408682c9000048854e08000c108000e507d4a5000608788a50001008040081d36900018080083f0430000a143cdc0090082bfd30000848014080020b04a5dc8006ac050800305290e800241d39600042ad2924005808002cf499764801e0885127000030800c0a480800445ecc10006008000b5080011533b2d1000a0804121000bac800612efd0000e081c0910019e4803a37a52000980a171000403ff9f0003e0800dbd021e448016361ab801a6082239f0000ac8010,
  0x2943f4002e08011ef01e8e880020801639002cb4806404dfc4002a080863f0040088030080099b05fd188024971100001e08000e308000e900faed01080704ac02d88916c400700800fef09cb7c83800514c40088080565f0005948038081ae3100008c805e0801949007a28804e0810cd5004674806c080007108001cd03672d0026080474b000c38802208001c1144ad4805008003ad13c774802a08003b989a470801e080011b02e264805408024170029748046080009708002e3064681000c08003f5007c3880020800dd500388c80f008007f70fde2c800c080c4cf009a1c805ebf8e30002a080034713059c804e39bdc0000604f20c00300804f63002e5c80120800815007ad0802a08009890262748006080161b0029d0800608004fd0bf0ac8026080a60d007f18801c080006b6ed84080020c64fc0048081067500058483f6058cc00276071af4000a0800cb9001ec08038bc2f3000040806e9f00a96880240800821554d00803001c1a00002,
  0x80165501673080586a90200014080010d0476c880a210e4e401e408004d508005fb00428500ba19243802d6042f540206080326f00d3c081600800025080010709ab0100fc084ea7b0002888032080322902b2d4806613d4f8001c08004fd0932a0802008024190009e0801e0800bcf65b924800a582810001208007790100148008080068547cd0480184e7414005a1a7c080018080e6e9006e9880360822c4002a0d122800460eb83c0030081d405001adc80420800d8d01bf18802a08001b1050ba48020080c31100395c80780800f07017a44805a08000b50967a080a80800095079c7082b608095e900027c85600d9594000a0804f19004290806c0803a13002898801a081315d00167c80b8080175d049fa48032080035908489080480800d87004f6080900807633013e40800408003b301f18880020800841a413ac8030084e6910000bc8006080062f080071f0044a9004c1351500026621a04001008004190603e4801e0dd2f80032,
  0x2440c00120800e2701a18080845cc548001c2800003a09ec0808a0800b2d047934803c080021d007d048020049174000a08002dd005be080023194fc001c08024dd0017348054080102b00186c80381cafd4000a080363507537880d4073090001e0a7c0c00a20805347011290803a04404c003008098150104648026080dea7005630812c0800b65003dd8800608016b5003c2c8090080074f00739480047a2fa4003c080302306d554801208176a700106888360868b97000034803a08069f7007008806c0800503091470803609b564100000c80080267dc001803e1a4009a0f2970001e0803659004b6c800c9d173c001808012b900b82c802c080335f001084805408018a700a0e48010054954001a026288002e120174001408031b1028ba4805a17be200018c330d0001208213fd000e84801c2ea70c000808118270002248046275ec8003e0802597053a5c8036,
  0x80ca9d004988802a0800373095dbc81660824ec50000d8800e08c70bb0000448048c0f6c4003611e8700064080155f001de88006c661d40014089860b0000ac8022081e0530008d080380e21c00004031de8002a080570b000c6c80200800e9500244c807049416c005a08000ad08002e708f371031208001bb00eb8c806c085698d0000fc8168afc82402720803ff1018c2080880a2210003283eb04001c0a04b8700000c802a0800551072420802c27d6d800e47276c000468c10b4005c0809df1006afc80122626880012279584001e080028125faa8801c7ed2c00092081aa9100012480064b6c70009a080298f085f7480320803cf1000f0880400802a5f002e38802009bd9800040803173008c708018067c80004a26ce6c00dc0b91840134af6c84067c1ea44c000c570084004409f1b4000c1c6d5400280215f40014,
  0x396750001e026a84000213f610002a08017a5000b5c800a08011c507e4688080080161315eab8830c08004bd00c3d0803001b8f0006420f2380008025ce800101611a800140b6e10008217f31c009012f7ec000c5cdc6c002c42bf8c037008001cf10100480f64742d0000e08082fd005e6c800a0c1da000180800e21409290800c46ab68002618154c011e081e2a1000090801a5d041c001c6987540018aec54c00082a06ac00640801c2b0016bc808c03c15400123458200070080d54900078080129618e401ee08000b3017680831619ea1400200800c07003ab480060800dc76106e88004080010101e600801408007cd151858800408000f1015510803c08004fd005328805c6ea82000ae04fc9c002203b70000f2544cdc004e0804789000880805a05e8ec0034080cb2900297c809e,
  0x801229002fcc801cd9529400428dd0e0005c15fec8001ec4025c0016587880001208000c51abcec80ae081f23500030081ee08004630f85b4803c0801931003bbc8016080d021002580802a081c07900018c80060c1e6000680f6af0005a44a68c003a81cb58000c080cf7d0021308008080043f017200801208000c709aec4806408001a501088480b608177dd000f28801e08001c10098bc800a0817b870003488012bea9dc003e21c4d80018080004f07dab88040081e45d0000a88306045ad4052a08139690019188006590dbc001e0800b7b00a460803008002590bd500800a080615b002fc4800e080078d003ad0801c0800a750073c8802a01b18c009e0aa9d8015601f7bc001c0800a8b00b69480a808001f3012c0c801a080033b0247a0802e0800a31003b4c80443eb6840016081374d002c108002033dcc008298f11800120809b45004164801806fcb40042,
  0x80605f00d36c8004027e040096022e78007203ab5401140802d43010b5481dc148604011e080067f003d68805c14f080000c6ef6d8001808002690978e8800a6aa904009c03ad1c001a08015370a5fc880123b75ec01da0808d5b0048e080f60800f470010fc80286ec5d401d608009eb0028a8802a0b7214004044571c001208002a50420008044080006504a2b8c106080075702d36c81a62d6ca0023e8e22dc003c304704001e048e10003e0800e3500b7d4800a12372000320802fa504eb74803c0220c4001e0dcf78000a89178c009e12242801c808006fd0023a880dc08005570e2e30801e08001617f8b1c80364b6b280014d9c3a0002808031c30009308018c77fa0003225dfec00163d605000566bc204002a0800b23002450805808000250b45a0806e082344300010481422886c004b2,
  0x2a8d880052080a0db005e748048d308cc00f2086172d00004080461800011498d4480aa080010d013ca08046050a0c025808009d90045fc83600805dfd0023c4827c43806c00260800c11063160800a1b108c001e0800e57106bf0806e145ed400300800d811ab60c802a1c67c0006002678000340c4518005a080df3d0013ec800813a1c400540c5dfbb0000048010080107303894c800208000b302e298803c100002f08000ad0ecbd10052161b8c007a14957800066e0ce4003408030df0004d4806c093e3b900003c80540801e3d0061a480080a1744000a0800dbd002160801e259b9c00260804705000c0880340800445633570803e0800ceb0062a480d0082204b0000fc838c145d0c0012310d78000408037c9027bd080b4080016f12db78803821cbf8001608009554c16ac8002316cb800840800d030412008088080158303b3d08098086f0bb0001c0800685d74c0024,
  0x2f058000440803c53009c2880f00826d2f0000f8805a1fb9d400100f372c000e08000e50800233036209007c080b71d0039908020021f50006a0822ed700099c802605e5700034085913500007880080258b800220801af3000dbc80440800a9fce45b4800a08000b31b9a68800e035074004c01f55400c20804db1001dc083d20802fd10019cc837827f6dc0070080150b0025ec805a0814a9700085880260800be900832c802207e6d8006e0434ec001e08166690003b0803008003d1283b7080280801da700c0c0802a04c614001808010af016bcc80020c9dd8005e080015b00bf948012d21ae800660803c6b0036b4801802d2dc001872858c005c08092b90079dc806a08000831fb8a0801e08018710111fc80120d1dc000027babec00ee4502a00018080ab71000630805c081a82b0001a8801c9de2400006a1178c001e08457f1000468802a08001a31e6c848026,
  0x805f0900ae4c800a08021d700537080180800b231c44008012090dbc1000024804821ee8c020408008ef00a44c823a0801ac909d8f0803e1a01dc001e0361e8006a080026b00843c80142209b4000a0800a7f001878802c0802821001370803a080179501c50c8014b4724c000c080cd5b00101c802a0801a2f0d2f9880185229c8007e0807bfd00034481aa0506180438091438000c080010764cf60801003fa80001e08009f50043148048082f4e30000b4802a0800529008460801449af68000a0800fe900938480080805afd00422c80c60833d130005d8810806fbd8017e08029750bab7c81a40b2554000e0edce8002a08016f7021c8c800a080d26100069080300800761a09d1080660266c4003c05498400360803b53000ea080140807b8006a0800d69006054800e56d2c800400802ff90402a8802a276b0400e60803ee7025b98809a023c7c0276081d107001c688024,
  0x1527b40020109634000a7136a0008408176710000d882725aa21c01ea08000f1080029507026100ea2d096c0060080871d00029480200375d400640800ffb028404801e1cd8680026080124101c444802a080082902b768801e2f98ac0028056e440030080045d81eafc8012d4fbc8007a42890c000a08003290676b08176080392900658c8030081280b00041c82c208011a7005040800e08240730001c4802a7266d0003a0807e2b0004d48066080033b059cd0803608004fdcb4654808408cdfc001408001df8990cc80d62e6f68023006ef38008a0800f0b1c5ae48150080a85f00016c802a080291101d4208046080101f09ed548062083097f000070805e093e9400120289b0002608025f904f0cc80169b99e800020801039061e4480340802bcd0020ac80860800a491c6dc0802e5bb504010808165b50002ac84ce08032e907831880380820f890002988024080010f066580801e,
  0xb886400820441f001760230ec018c36c70400640800d810882e482847aa2a400220938a31000018800c0800a85009b40803c28cb78001a02b5ac000a08000431dbc80801201f53c00aa1115c800160801f3900c9cc802c1ae08400125e02a0042678016c00180800cc703e8048028331884000c16c68c00023a7e58002e080413b000684801e167820012e08001a500d96c8054064e6400040801f9d013c14801a08002c56c09e0803a04206c01c408018d100110c829e080fbc3003468801e080307d0011c480124278a800260800347004d4480b4080004306188c80fc0abac4004c08068450013a481220800047a2d480801608000b3017afc80840fdb84007e0b7b70003604a0f40114080d5fb00024c803c0801ad5006d8c8278080121d00265c801204f9f000ae83d0dc0060226574002e2a7b480042,
  0x6a1fc402b86c681c00783c3b4c0032080010f0247e8800c099290001e080012508001850dae3d00ee0cdfc80008571a78002a081739b000104800a0802fd101c7a0800806f73000fc042a1800160802b4f07e7448002060de800240d6a60001c08002f9005748803e0803e0f000424802804509c0116080102b003ef0800c2bfe5800480eb23800ba0fc77c00f6080228505e598801201e82c0048,
]

theorem S0 : RSFrame.seg 52065084000000 52065084997930 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004510400000110504514504514100010514414414510504114104154554155455555155550505155505505555155555505155155505115541055555545545455155555115555555154555545555554155555555555555155555555545555545555555555555555555555555555555555545555555555155555555555555555555555555155555545555555555555555555555555555555555555155555555555555555555555555555555555555545555555555555555555155555555555555555555555555555155555155555555555555545555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065083991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52065084000000 52065085000000 52065084997930 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004510400000110504514504514100010514414414510504114104154554155455555155550505155505505555155555505155155505115541055555545545455155555115555555154555545555554155555555555555155555555545555545555555555555555555555555555555555545555555555155555555555555555555555555155555545555555555555555555555555555555555555155555555555555555555555555555555555555545555555555555555555155555555555555555555555555555155555155555555555555545555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065084 * 1000000 ≤ n → n < 52065085 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065084000000 52065083991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065084 <= b) (hhi : b < 52065085) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065084 52065085 RSData.cov b hb hlo hhi
