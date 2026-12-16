-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065069
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:36.254826+00:00
-- url     : https://prove2.me/submissions/45586e90-46ce-4243-abd6-21ce966c7381

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065069. Every even n in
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
  0xa77618005a096ef0d000024800e2ce0b8003008002dd2b90a8800a080008302b5fc801e0800065046758806e080006d039cc4831e080001308000fb1400810034080003d0e689880cc0802881041b80816e2491a4004e128aa8000e0936740006659660002a91f9c4000a021a98002ca4ab600018088948900007080880e1660002c0801ead00149880640805ba300444082ea08deeab00007480060800bb99c3a6080940800503019bd88014081061f0001d08006251cbc003c080babf005ffc8006080069d2788008040cff780010e09bbbc048208008c300602080280801ee3029c1080141daef80006080300d03a874801e08007db043fa08010ad5980000209d5dc000608022bd014c50802218dee40002683de8001c0391b0005a1e4f5c00142fe6c4003a08000c136696080fcab5aa80024082f12b0004e0802c090332d000038804608113b70008dc9602,
  0x1a6c4002433549c001808003f10ab30c800c080008b080010d023365006208015d700ba98805808002698d1968802608006c500334c8034042b1c004e08005a70065888096081d5c01221906e8016015d308008008013bb003218801e0c148c0004070dc4001a087e92f000040807c08004cf004b48806c08005ab00f870830032d8d0000e2a001400a00802c5900c024810e0810edd002a488014080a7c9006f7080480801273009f408012b2a9d400420243e80018057958006a019d7c0086a07ca80094031ce0003618230403c008687af0002348008083d64b00025480300812721003b2480360800223006d78801c09ee2000081130f0000a08008bd03b934806808002931da76c803008023f3005644813608e3e000620801f7b01e1cc810608008050749d081381ea0e0024815c590003c080033500ae5880487095b80054080102b009aa08004,
  0x80010d02779080704259d0000c0912393000018813a2c17fc00640801625000c9c803847f1340078491ecc002e0800c2f001c20806c080486b03c1988632b4ccac002e024b5800120fca14006046179c001a081313b0002308030080007f08002591d5c7100340aa3e800d402704000063facf400ac080087140e69c801e081df4500096080120bb6ec004a08015cd002078802403d7e00016083f28300012c802008002a10800581006ea50088080026953ba34803c080c18b00522c802408000b3080011901781500240803bd100b5a4805a0800a210061f8802c080031d05dcd08010080223106063081ee07cdd400f015ce740594037084012008448790002bc80820ab1f8006e027434000413197c003c4a0a840086081000f002aa08034080023b02ce98800c0cb2e00006a37b44004808000b51241ac8026d4b0880010080b080038083e8db0002088016,
  0x86254f00018c803014394c0044080064d01ecbc80ac0bb9ec000237e398012c502ed001781bc420002a080009d080010d026bbd006c080077900bbbc804e08046d3004248809808024bb004b2880ac0810c19000210812008009a3027ab0800e0e96840076080003b17e36880f87166780090080406100eed8822208cd879000014819008045ef03348c80181840a4006e020768002890b928002c0806053000e20802a081189d0001f4807c23d144004a080045d015ec0800c08006c50046288118080007f0a9d58803e1224ac00640800e27660fcc8002526df000d0693150000608118130007148038080e789000f0481f2c2a1d003f4064e48004208123eb0005dc8012033ba0005408007510066188060082deef000888805a08001d30180fc80ae0bc3e800aa080092b193964802e0801069113c8880140800bcb003970800608070e500268c805401dbc400520800b2900c8288014,
  0xab31980038194008017a0802a550006bc82a40809445000eac810e0494100002080030500c314800a059628002a1d4834003c0811e150000e4803229b978006602c4a400545ac15400700800f4f33507c81100800773354f8c8028082e7a100036c80080af8ac001e08004ffa0fb688048080684500671882140258c000ce0800611002b8480160800eb10010c88032228d7c003001b6ac00e808002410cd4dc802006f394003a080035547511080bc02f0f8025206664c006a0802527005640826623333c000a0800cfb603a20805408007b5002388803c080098f0018c080e602de8c0028a760dc0068184834002e0802ccb0007c8808cc3ef200016081da1900182480720823b000c271963c000c08004270043e48082084170b0000f0804a1384b400460804067031590802c44b378000c08006a1004ba080120800ec30076048088,
  0x665d0005408019fd0af638800822ceb800068801fc000c07b8a4000aa6e000001408005290ed0f8801e08051b9002ddc805455a74c0078080097134b464805e0801ff302d858807a33be7c0030083f43100048480240827ec00120452d8002e0800e1702f994803e080087100b9508016080957500e7fc80ba080055114829080fe08009552b0b8c82760b5dded00000882760437d400e403d2ac01c00bb9440104140194002401d00c002e0819b670002588062080db1d0003dc80160a9e48007204a79c0006080efe90059888014080205f0391c08040080068556e2c0801e08019b100479480300801999008bd4806e0803ff101fda8801c809670009608010af09e19c812008023a70017f480420803167008be080147967080100c4d538033e6935fc00120800655027f688004080163d00477080080801b310e4ac080520803991010b0c803e0801609003b208004,
  0xbefa74011408002dd78b36c819c0667ec027e0806c5f018170837e080f87b004d3c806a0283e0008c08307ed00038880040f840000620800269049b74802a066688004c0802ce100b9d0800c2142d8000c0818233000ae08006cecbd4000604c308000819889800300394b800780298d8002207283400900801f67004bcc802c08003fb12750480820729d800300ec478002a080a00d002de4802408006bb01350c800e08008230418d0805a0800f7f10a8ac8060097d2c004808000953e74ac80f4080013302b11c81d40d71fc006603e430056a080006bae7a0480540ffb6400440800e7d02aaf4806abf5c0800780d96c800020c2efc001608088eb0024788096c5ff640026083d08500050080783ab470001208003d700716c8022080d459000198800668b914002c2bf57c00060801cf31a02788054080033d00f2b080d0,
  0x828b4300006c800e1711a80034100000d7a7e70c00808003cb202720800a0813aad00282c802c0800cbb0016c4802e0800f7f1aadc8804807b6d80014085680d0000a08040080a80b0034208056b63dd4000a0800355009f608044080050b006bd8800a080154309a14c800e231b9800480f1bc8004e0801391018f34806c053d04002877d954013873821c003e080024b020ae88012080afd50001dc803a080008308003970a4971006e08179fb0002bc82520a77700352080114700417c80320802bfd0076a8803008066290027b881ce3a5de400580801f8500179480209774dc000646ca30003c0802351001018804008002bd014238803614f004000c08017cb14f0dc8008080041b3b953c801644cd48004e09aad9900000c802a0806265000ac88054138840003008004cd0073e0803c02e72800c00402480030080029308004430058f9007e06d05c00188d4cd4009e642b20002a,
  0x21e004007201ad48006602c1b4000e0805e750176c080240800a8b00e49880540cc8f000a0080683b001c508030080191b02397080b0081afc50009d08018093a9c900002080600808c0b000ee0808810395000082069c0003a08008ad13d6ac803e080144d00193080300801e2f00f0508052027f3c0008080139d00b554801e1f5400016008007c90044408056a4c78c009a1fbf600746020adc004027675c00140cd8a8f000004800a187878001408009d90031d0800c24abf8009a4dc2140060080396b003624802605b16800240808d00028711300007808000b308001150550b1000808001b11c0400802a080b8cd007cb4805a084c73b0000588010086f8db00007880cc080026b2c91c08030080016101ec6080440805bf3027e48800a04ad6c003208000670ed9e08018081497b000530804e0801bd7000fc48118080028700d824820079fc9c053815c78c0180,
  0x1639880054080357d003050800a9c0ef4004a08008710d0f588034081be170001e0802c08000df0e0348803002afc8000c04cab0005a080124142d724800a2563f8001424b5a0001e08002c5141c2c803a080d6d90017d080380800445005e0081240801e0100a75880f215effc000c080244d00070c835a0800ae701bfe88406080004303b9dc808002b91c0034080015d333bf4805a0800c6d0cf5a0800c150468003c0800241014b50800e0398bc00700581c4002a0800101742500802608112b700229c804808071830166b48030080006115df9c809a085571d000030803808008830b13a0800a82dd5400180804ecd003654800e08000e31837408004046008006008008f5009048807a051964003602c3780030080ecbf0003088024080b5ab000970801e08069bb0040348010080130d00f4d480240802e2d02dec48008080549100077c80105b859400260809841002ab081a2080089b19d55c8540,
  0x870669000058806602173400060846d090000a0809a8a14c4001808001f7080023b03188500600800b2913b6b4803c080008b08f694807402c90c00a20699b800a2039d2401b6537e08058e4661ec0096080009d080023902d8e100280800a8b04fad0805a082e46b0003b480420800013347cb8801e08b66fb00003c803208005ad007328800a0800713004434804e080f60b00073880b695603c0028080026902b3a4801e08003290b0c708014b10058004e0a951c0028080041b170694804a042a8800460b6b2c00620800083080015108766900b408000ad0236908018080a10b001e40801c03caf80042080144d00411c814a0806c05016b9080de0803e81003e1c81b0080a1c50008c480ba080079d18456083900800529044ac0817a08068ed00027c8126d1490000480800347009870800e08210a100025c80240800aab197fa4804c0801d89178644802608000359b5498800602b6b400063b4bb0000c0f35080030,
  0xb296000280808ad1008e50802646387c001c08000df08000e53d20b50014047d2c003c042c4c011803abe400fe1613c0040c0800359c910c8809c0af890003c7cd5c800a8081c2e5001b78800806d35800720802b2703aa9c80a808e71400ba2d04700006080f1ed000194802e08008bd001ab880540800139132420801808006852ebcf08018080058f01c080801241aa14002608295ff0000b08036080add1000574804c0800e95001e0c802007554400340bd0e401c8080029501595484d40800529038de4802c08017e9031c3c808e08002650c8f28807a080153d2df134801202512000cc0826cef0004b8818a08004e1039da4803608085d3003ca8803e08029050599bc800a08031ed0094f8800e76c42c00720211480024ccb5d0000408000590a1118802a080030551b8448038080013d00b3ec801c0805315011e74803809883f300001c801001c85400c808036ad02704c802a,
  0x80cfb50001d0806442f3480012080246b03bed4800c1561bc00420800ce3718308801e0815a9100063c80021e7b98006402a6c000721ecb64013a080027700e55881c6138da402543f142c0028080b98d0009548092083da5d00004080d27f58bc001e036220000608057d300213480040801bd700b18480180802987000d148084a02bac00084d2994002e2e2bb800380800c2f017db8802a02792c004c8c8cbc0036271260002a08038570037a4801a081f7cb0002a8800422e09000620839803000044806a6cb6e803989222f8000408010f100150080e4a30458003608028070013bc80740805ca7006e3c803c08091bb00051480700800bb7029a3c80380807f3300f274804c080fbc500276c801a84d910002808000df069f0081e80a013a7000010816e080013901618c811e08002d71811b8800208000e315d85c804e08d6f8000a0668dc0002,
  0x8002dd00549080120801c7301656c800e021cd000d2093af6300002c81e64c47800064080042d2e27c880a80828d8007e080075702693481260a72e00056082c35f0005a48024080094303d07c80180800cbb004334800a0801a7b008c588096080017f08005d100fbc50008080058f00fd3c8012041ed8000a3409a400cc546d4400c21eefa8002897fcc801dc09cef4d000010807634ff8c04021cabe0005c08001e7080023301aba90118be8138001208548a500015c824e0800f67002998802e0804d8300e61c800e07aa400024080121f000f58801e080e4e900218c8042080161319499880160810bf5003aa4805a0878cc50000488012100000d08000471e08ad00960800305789ee88098433088003c08010c10b4b2080e81ea89000b008000b3289ab080e4043b2801620800ab55c5984820a08053ef02f050807ca1afd80042080e27500054c8006867a68001e25a1fc000c0802813000c0c8032,
  0x80aca90025948064d9b3cc001408007cd09f164804e09c3eef000008800a93f894003248703000060538240060c665ec01480a061a700000c8078080adf5006e94801859811c00560225c8004008114010004c88116080059f01453c807052e7a4011a081451b0002b880140803d1901088081c6b8943400ea4524600170cc7540014208004eb0800779003e4d0152c71668002a08006470024c4800c0807e410003ec80880802519067df4805a0804b07004038804a0801349013904806c082104900020c8016080314306dd70804402d6f800640800125191a00800c03cd08006e081827b00029c802e080526d004830801e080b3c500038480081610bc005e0800745ac3d288050c7b518000a080730d000c5480aa073e2000d070bc00043a593bc400640889785000084801a10d0f0002a026ad400540c8354001e094238007e53302c0016,
  0x8124bd000680807e161d7c016601e558008c080a6930011e080700800aab066e4080c60800a7f00dcd4813a080236b01e440801c027588000808003732a4e8880060800cb924b464803c08a5dff00002c80400200f40002080642700037080cc090ef6d000038807e3358240186080030500901080485dc4c000463f6414003808005ab0f03c481e64b9148002e0802821018eac8012053328000c080002f2437e0800208182e10017b480640f9d74004e179f58008c080440b0004608192cc670403d00eb614000c18d83c00a4080158f0040dc80042b9e0c003e0800425015f6880043507300090205ef0003606b55c004e08005d10052f8802a0806db1007cd480a2056d300030085657500009080480800f7f02e200804a08001c92fd4cc802808024af0021cc801a7e6e48009c0802a55002990800a0800293052d6480da020b18002205307c0008,
  0x106fdc0064081950100045c8060081a2510000e480560815a5b002788802a0397e400100bb614001e0800e21094b18805c0800cbb01c340805e063e1c0006100002fd810f8802c0802c87071ce080104dc880008c0804c4b001018801e31d7ec00dc01a5a401160802ea3019ec882ca05e09400122f7dd00270080e65300293082344d54a800701d6a780002a5f31400240610fc001610b210001e01d0c40036080cd5b00112880a4127c00000c173e780058af2e88003848ca48003a080041b0062dc802a08057070006008018082d1c9000150800c080746b000258802a08016d90bb4648048080b435000594801e42ec2800182c7648000c69843000840800ac1002fb882ae0816b770021bc8060a1024c000408000e91b5c9480fc08004bd007d64802acc187800a22316cc02408cdb4c0014080009d08000e501d0750036,
  0x8002c503c82880de0800eef14445c80a40802f8100223c803008e81a500003480340223d40080037444017a0907581000028800a08046d503cce480360800b6f0456d8804e0961d4005a5cf1d8000601e3e400383606a4004e08037df02f56080240f62f80022080090501752c802a04b6c0028a08002e706ee8483647ee634001a0a4838100001080c0080a60d000910801602d3b400267b82e800d0084009f0001f880d2080143b0696e4801e0800af344de58802008005bf01c04880223e3afc003c08083cb0025a4801a7f7a380072b30b9c00640802ce100282c8006045150006c08255f100028880740bb5100012080b38100016c800c0324dc00582aa20c008c1e8e0401600388bc00a80805567000edc84760817b85000670812a08081df00291c802a080ddcb001878800e0807a93001de4802a080006b4eb3a88036080013308003a9010bdd00060800bfb0048808012,
  0x88618b000020804e04e124006408292e10001a4807a6bb358001e05e034001019541400f008007cf002b8c801e0800f4d001a7080180fdce0001a0f4384000608015bb0287e080ea99df4c00100845dd300018c801e116f100008059e6002d00827fcd000d0084ec0803ae10007888010c0e2c800420e27dc0060080ef95000ec48012080575f00be20803e080253d00206c801202a700000418a458001a33ed9400d6cba438000c0800a6100810080600801e2b000b408012055af40014080962f0001e4801ed1712800c408011ef0be8f0802c0e94b8003408052450159f080aa0801e4f00238c80b2081295b00382880420800c6d61ce6c801a0800acf017c008372538de400f6055790002209d944001e0a0650004e080014b26e4f4803e064fd8003008021b50079188064c5c5b0002c080157d0e2a9880a608053950032dc8102,
  0x80307101d6c08060080fa1300010080360801f4905ad9c81060404e8005c08045d902767080060804e1901b6f480180916ccb000044809c03413c0084087a6401f26382f002d02c61d003cc07154800e430f9b0002e450cfc002408002ef067d7c800c27666c00124b3b1000120801edd001a34803e116570002a08000e9197e9c802a080040902ed788028080b587007038802608000c1080051501706d00100801a3f0525848006578880006e08003f1012fec800408008a505286c80060800853009e1080140807e7d0001d8804c3817b000d40801e890269c8801c192f300012080dd5f007b3c80b4080011512794481140800a2109ed3c80ba08004e1058cc884be352e5c001c0800815082d6480504c34b40016098b380014084e1990002e0801c01b2e8003eaaa5d4005a1f7d88005408573130000d0819c0350e8002008a33b7000038802e08006cd00825c800e,
  0x1079b800061e76140062021d5800fa0a217400080837fe700058c80160800577007c98805a0812b5700114c81ac0804a7d004ccc82ac9737440018080011908405c8034080004f08001911ab8b50048ae98ac003e4fc73000d2268eec009a0980e8001ab65e940018082a41f0000ec8070100d4c009808029a7001aec82a60638a80082080026b01820480080800eef05ec0c8004827d84000c4f1e8c008a0802ec3013ef080300800509005910800c0800e270139f880061741bc0006438fc000247f9158001808005950041b88024069000001ec6431400800800b3f02e864804009357c028201b0c0002c1c7c980070080025914fa78801277a294003c0800f070260dc808608005db0309e0804602b89c0060082c7a100006c801e276c78000208001f74144fc803a081affb0020a080420802a5f002d9c80060802eb10332708008,
  0x427d5c00340800a7b49ecb48006080094d09b6b8800c0800d2b09a9b0800208012fd016dec800a18c16801d40856da9000090819a08520e50000448066ba50b000c40805ad30052088020080322900b828803a08011631639ec805c04a734001008043f10142ec800c0800d211b795c8062080352d006c80800c0a47b80048080096b1c6b68801e0804c67003974801002334c00542ed184000215d870008808003ad0308408020cdec8002ec082678b00007880900800eb9086c2880180803f8b001de880a20800989004254804a0338800148080cef5000510800806bda00082080f35b000b7c802c12f20c0136055ea800e013379801e6080017b26415480ea080177709d618802208009f5011cdc8024a4aec400020800185018bc8801c030ff0004a01a69c010c025ddc00449a537c011a50b29801309241080114907e00003c58aef800a8,
  0x215e7004601d81d0001208400bb000144809c081e5cb00176482dc022a4c0062038378002408003b93bfd10803c0801181005518801e0801ead0885bc80120836dcd000058801208048ef00107c80340808d4100ebbc80440800f07022a248078080207d120034808a17c1a000160f60cc00186021b4002c080ac4f003184802810c0ec003c0801e8f000d4482a2082357b0009e080280d30b0004e08000c70bb74c806e8fe378001810df68001c0800095080020b01af110032081297300032c804608028bd0a65c081a008056e700068084481da39000180618c000a2469c2c00081b32240046218ee0009882fe10001608016bd02250c806c080018d08005ab00c68500180e8dac005008002810deebc80067ac510003c0412a8006c080041b0800509008c81004c01a08800503218a80030080023312a198801208021c100fe7480660800e71246688801253f9bc000c,
  0xd2fdc001e15a1800016c29bbc006c5f4ccc0096160ad002e808009890c01808030c4faa000300803a1501c5c08032080e05300035c80c008696c00242bba6c00222e5ff00044080112d24dcb880340800c5b1527608038083bb9d000310803c8856980036080bac100097c807e0805a850003b0802e80034c003c080bd4001204e768048e05465c00481d0024001c25f1f4002008000b50b9ec4823a03bd80020a04e71c0016024e400024080035f05a8e880120800ef90168cc808c08019a305bcc4801009528c300000c8006b85e70001408085e100c058807008055fd005da880ec02b1f000280f5ca0001e080c4c002c04891400340803c430003e480080800a97001a9c800a08004ff127ec080200802665001d00800a098754003602bf8000a403065800dc08007d301758080de080249b000dbc80aa,
  0x842f9d00004c804e019dc00034058998000c0ae3c00026080170900149c804e080663100291880180806c7d005d688064080035f00d56080720802a7300e58c8092080048b01a76883c00c126804e00801ec5001f788076080048b793164800c08002dd0209ac800608005031fa4488002086133100015480300d363c004c0f1d0400083f3b24003a08228b900007880121ce20400480390e40026080002f08001f70718490036ab1eec003c9a5cbc000c04ec1c000a145e780054080078b0025b080060800dc900224480500cd084002e043a58000e78821c00641893e4002c0800a7f0a56ec8016080103d108f60806608003ad1b0414801e08047e1008b68806c08000d301b30080fc0fba4800c80857a3d0000f880dc080015d3c48c080662dc8c404881b14fc00942fc85c00200925e40042080085100ffc8801609101370000248006080042508005db00a5c10002,
  0x800151c5d3fc805008052ff0005148040080004706c60c8080080115f000fec8070080068308006c5004eb5009e07eaa0004603ea840096082714f000a98800208020650063a48042081a747000320803a082cd6d0000cc801e06525000429f1314000e080143b370cf080ac080017500bb088068080e7fb00027880580800107019f38803c045e4000260ab3c4000a5f046000080eb9f000e20826f030000cc806c080096b01afc480141f51fc00060b42000010081d8cf001560800608000f10137f480a408001df60a7cc86d208033730006b882e2028a54000a080047f10c230800e0d97cc0052081066d000930800605d2640012088c171000060800e0801d53005594800a08003f500dbf080240802b6900c2e8802a7becc400b408116ad003f848014080094902f6d480180800b1b00827c8042080191b00b3b08022c8025c00260800e8f003f808064331668001e085a9400426327d8000e,
  0x8005fb006174800e3bb10000100d59600050118ac000c604903c0160155d3c01440800871001f4480a4085778700016c818607d338019008414fd00037880300f17e8000c0801069237d80806608018c10a6f448038080a6e7001e14800408007e112b81480141af00c004263a51000400801b911c5e10805608005ab00d64c80367c71380028083da8f0002e880120b903400780820363000bac832c08028f700428c82d40800c73159ef4814005f2cc00ca08000a3057a80810e28ca9400683a6d14000608b838d00002880042ede8000260800b9b005074801008137d500078c803e085a22d000028800c083d80009c080074f9f3d5880060802267018ebc800608012b50535708030082d79300059080880800ad90027c0804e036fb4001208047a500c300810208fc875000024859c08003a90122cc80fa08008a50058b0809c080002f080015b1d5a89000814c9a8000408024170112808012,
  0xb991002b408339610006e883be080065303528c802a03d2d8002a6e9eec007205c700006808185000b2270dbc008a0800ab5003ee8805a0801a8702e44c80141e142c002402ab6c000a08177dd000180802408000110e29c880360800e5700306c80321e1fd8003c02e61000242871e80018080a4ed00018880b8081ce190004c88060d27428001a02aa9400540800cc700366480300fcc1c0030080657100105480a08a29c40044084733f000214805407411400ee0808bdb0090608018086d77500003081c808054410097e081a6080949f0082cc8166100001d7b928880800275f801240805273001a4081400803a8700424082a008008bd004a80801008004a306f660803601c1ac005c057944004e08018d70025a080281f5ab000120800223018024800802945c00642b1064001408021f51064ec8042aa9158002209812590000248024,
  0x1fbe2c0090c7b77c002e0802be70316c8802a0800d03001944808a08003f500c120804e13230c02fa08000bf018150804a08026c907f46c80b80804a3903cd748426031b00000e080096b0024948082080340f06c060801851123000020807aa100170c807201cd0800062d33f400360b9c5000062fddfc001e063218001c0bde10002c080187d001868805a08033cb008ec481fe46f9b80010080d8cd005178802a0831cd50000b48020311d8c003c89c4f4000c085ada9000184801cdc03ec0002080013918428880040432c0002a1c73ac00443897ac0028080341301a64c8002053390002a08089d10001e480107f6fec00840800abd011db48002084a700006086a2dd00004c81aa0802b4b034430805401a2a80010081d855000108805a093098b00000c8050080f06700067480720823e810001f08010080114706e6d080ce069a640082,
  0x801d3f121cbc802a1f0200000e0381a400340812dd50005dc800e8dd3a0004608092ad0002c4802c0217cc002e08025310c10e08090080534500030080ea0256bc002a0808d010051a8802419c710001208000c7034c4480660800a7b0261608008080139f0092f080103054f0007408008cbd5f688807607a19c001808048a1010764807e432f900068089aee5000020802813fd10002408a56b90000d880240801ec50e82c08030080036d00f2a0800c08006a304dcb881a008a725d0000c8801e080c14000463a8cc035004e3140372083dd890000408004081b1f30011e8803c080011901a4c0802459ad9800a8069498002002c668000a084430f0000548006d06a8800140604a00028080010705faf08014128f680072134f24000a08003df006cf0808a2c5884010e08002410800337019e0100380bbbd0005e080243d00170480020b27900006,
  0x8141af001900809a08004691a9d54800808002a5064204802808075b500b994806232a028007c080018dc4eed080da03aff4004602df900152080586f000c1c8030080086908d6ac8064080c7070062c4804a08003fb1c3d308088080017500a800804209121c500002482060ae110040e03ebfc004008152ef000f5480120801ec70026d080200801393064b508022080608500054c806e60839002b6838044004e050e38004a067d0c00100801d1b002454801e0801615031038801ecda51400027aa81800100cbbf800322b18c400062bde88001208027d104811c80a006747c009e08003f101439880a2080285b03645482f40800653002f5c827c08071630010b48006b26808004801cb28002e0802fdb004d34807e047f700024a21bd8000c08080db001d70805a08280f9000114803cc223d4000cab7bcc003208012c10963088004707ac00036,
  0x800959006c7c800a0993f000421e0c6c000c080c4d30015fc80844f599c0026073f60022cd38eb8008c38b010002208051a700225c800c080038f018b94802401c14c0026166d8000425dd2f400360800c73002a70800c08002a506ca488022406a4c006005db4c003c01ad9c003e0cbc80000c2581a8003a0d137c00140803ea1000844804c91cd04003e08069970027888016c77f1c00a2b1943802e8022578019291fa6404da581d6000b6080481d010fdc80220384900014080121f007e088004080009508001c9297241001a080683900a1bc803c2a12d400241dcecc005a080052f007d4880120831b7900011c803008227050001048016088d89900004880260800bdd1d6834801c0353940032080089f00328080180a78300058080122b114ea0801402bd68002a0acec4000c0806f4d0004b48006,
  0x80038b05b580800608093ef000194802208014e300123080205c887000640714a80032dad16c00180859f890000d4802208000e508001df051cf1006008041b7001bf080182ff220009804ff1000540806c6500257881aa080043f0151e4803a0801bd9000840802a08002a1088734803e080316d000e3082404aab90002207f50c053a080063d003b88804e0804be3017eec8036d1c43000440800f0b11ee288018084e10d000178800a3db96c001808026cb0193bc8086d7934800280817a8f0002b8800c0800a3900c54080600d54800048dc0e30000808001c903aa20802a1d753c004c080f8f900282c800c08000897d6ff480120203b80050080164f0080d8800c080336b00050081180810b5b004650802c1b441800580c0df80014080409103cee0803a08124b500288c8002280a6800480801241089228801c1acee0013201e2ac00683c32ec04f80800aed64b44c812c,
  0x100006b33a620801208007bb01de8c80960801237000e7080f808121db000320802a080d715001eac802408006bb01a0148006080eedf000568801c0a95c001ac5cbc2800360804417003dac826a17279800d80807c8b00029880100806a930178c88012063dd4001e08000a3022668800c080051710f02080782bb2d00030b11d700056080035f05dd4c825cd1b11c0078429864003c7f53cc0002c9fd40000a0804f3f0005c4800e08002bd007c7080280805ed9000fc0803808009eb001d50802207023c000c08909c100003c802c08019510ee10c8040218814010a26de4800e4374e4004cc08023350b29f8806208022ed0006748054080742d001b04800a0800a639a20d8800626d6fc001a0800283005c1880060d0b4c0066080222b00b570805808005cb4192e083f608001eb1b5124805a0803037004140802c2148f8000c080011b054970802208003297b113480240826e75000bf48062,
  0x32d9c008461b71404f42589dc005e0d7688001a080c205004b04800c4041ec000a0806a3d0002588008b80d48004c0801cb5000900800808002b30ed1d08024124ac80022080098f535d4c800c0504e4005608020ef0470e0800c0807075001268804208092990006ac802208008a5d4dcc0805a101ab400060b3400007a0801ff302455481480804a5700dbfc8020080bb0900733c856403a3f40070080468d006444805602caf8000408000e3019860803c080ac3900c04880020c72f33000004804608792af000108806c0801d9f047a008002363adc00280801ca30b130c801208a0e9d000018801a080098913b524800c0800a7b0038cc80540803b4505c764803c0854ec9000044800a15e9e800140377e00046cb2aac000e08005cb3014f8801897bf9800826da85c00080702c4001602d88800840d5b4000080801dc50caff08096080de4f0008e48052,
  0x35ee600174081f3e50001f88014080026b007ab080a808005a7003a0080241a63a8038408008dd00f2b081123ea14400120802479004038800e05e46c001208026270095a88016080fd31001d34809006bc9400d408059750006f481180800de70057e4804444180c003408007ed006dec809e08007c3002e4880523b2fa40032084420700041080d2446a4c002a812b18001c4b7da0003008000ad08001670273c100721c973402ee0800d0f055380803e14239402208af15c008601bdb8006a08004e1366eac80600329f4000885a06c0034080023b08002d700adc5000e4af770006aa6248c00260801d3500679080ca0800b5d006624801e08a07c3000060800e080031d1d7b9c8024798f2c00100804e8b000ec480aa141ab800460803d7b001af48158080fc4100028c802e565d100020080f751000f10803437f5480044080109d039b00802a231dac007c,
  0x82a935000c60800202dcdc00040802acd00237c802c06d97c004c0812b7b000d14800c080010d029964800e0267b0008a09451c00820832d5f00013880320596a400e4080092f07853c803c0803749001964800c5636a400100800a6f4d15f4800e022520000c08b34b50000988022080ab0b00033c8006080072708007e1002e39001a08ab0b500008c8012348860016c080004f3769f88084218940030602e9d4000c080003d049f5c80020800985005f98800c15f38000108dc2a000c808023d5001db0812c08000c70ef4e880820800b6500ea9c82dc081641700086480020801529005368809018fb38001604284c000845ff1c00660803c6b00bdb0803c0802fa505039880a803bac8000a08005fb0043a481269460f8018608003df0465248002083e3f30005a8800a2b37dc003818052400300800d79001f84800608001e70d9108801e25384c00940801d7d0014c480d2,
  0x8008c300245480908f5dac00300800b570b931c8050080435700149c801e8d7d80003027c220002a080164f0033948016a21fe0001e02708400240807bfd00021c808408001c908001cd012ef500080801aa700292c80764d2ba800cc0c3d8000080800065046cd0800a080411101da24801e08019b51f96e080723e48dc01280803091065fa4805e01dbb000ea08044590005ac803608006cd0cd770802008011c3020050801c03ecb8018624186c034e08c00110000308230091e54300001080063cf85400120807115000c4080422114a400720803599000a58800c08001a5030dc0800a5733cc0030080480702cbd481520801ca50026488036081173b0002fc802269ef28001e2cf01c00c208008e1029998805a0a563400300802ff9033e14802a080023b0072d08058084c600078080345500a410801ea0ad84007804581c00d233d9200206082444045a,
  0xa5d22c007808024cd00410c800a057780002a1acf1c00562ef180005e2d1e54003608014bd0067f880381ee31800900812adf000c98808e9a545c002a2b693800020affac004c0801b9d04a7cc802c2f56dc008204e1200006081aec009e080013d047c38818a0805e1b0047ac813e4f7a18011a08030950006e4805a01e4e0027c421c68009c0801e490052b08080080059f09d8b0803c2bd2b80006080d2790002b480720805e2b00f148800654bfa400181bce14001608179fb001320802c22b36800cc08affbd0000b0803c54e378006c13eca000184093f0003c350ac8004c0800821001c208044023db8002a14bb4400043d8264004a080cb290001288202080134f0016a4805a0803a1f048750804453c84801840cc960001a1e74740540043b2c00cc3cb60c001c,
  0x59c0dc0032190b2800180804847001028802a02114c001208004810247608022080181d03851480420800e4b02aa988020080017b08001df03c989000a0fbff400ae080489b0027a88056080de4d001054805e0800ae700e34080560868a1900006480e8052efc03020805747005840833c080eb3100011880360c0b54000602b1b00022080745d0015e48092866758004608004bd53f64c803c08000590fe39480300800355457884801e083071b000888805672a514009a3f085800480800cf1038bf880140801f7b1490b08022085e4ff0000cc80380801615001bbc8046080078b00f690803c2a046800620802dd30008bc800a0800f0d0a1820804202bbcc00080800f2502f71c80120800ef90060b8807030c558005a080480100375c800c08017ff12e24480387e63dc008e029cd0003c08dc780116080146b06af048756337c6000160801a350d80cc803e0801f7500a0a880280801bf7001bd88032,
  0x83de0700039c80e00805d19019ea48366052ce8006057ebd80028055158008a2dbc6401980814e75000924805a0800935248d30800e080005908001fd0b116500faac95c003e40803145007d288008058b9800060c54dc001e084c111000260801c08028d9001e18802008076730078e8802208510eb000204801e08003a9092bc8803243930c02460801a6b000c58813e6f131c00360800377091630805aaab84400a20801e710d2818802202229c005a08003d11607a0800c08068870019c88032be93e4005ac11e70010608025f702658c801208005fbb80b0080300329a0003623ced4001a08017b906ce0084c608005cb005244801e0813589000258805c33b680007608010733ffc3c80540800e95004824804e63153000060802cef002de481dc0801ddb0021ec80d0057f0c0050267e5400580823f5d0000b4800e08000e916ac80809604891c010c09b7840048,
  0x8001b7009798800208004d502608c804608002b302281880240e8bc000121c01340018191b14001e08003350058508002080169f07f5c4802e08005c901c2f0801452a91800760530f401dc088602d00004c8196cd6428002c080028d006f80801c0800841104958800208015c5000b8c805e0803ca7012ac880aa5543cc00340806bef00d3a4800c0214a400084e433c0016563508002608032d10025e4863023985400060801039002440808e1ab884000c0348e40096242fa0000e080353b01811c804604420800d8038ad8001a080013d38f6bc806c080215b01c834802a08008050021e88046da0afc00e403b91c00242049fc01460741800016025df4001e0a42380024080038f05d870800e0800eed010bd4801c0820b910000b48018541c740042080824f00070880021cd44c000608017ff002978805e080326f000504800c,
  0x80166f001c70800c28b218001e08001a308002230216150006080025700c4f080be39d944001a08009590438408178d5633002760855e4300021c802040e824002a1aea300018021ce0034c0800329004e188260080077305b9788018032a8800102aba480026083f04f0000c48004123a7400140850dcd00002c801008075fb00252c80480802cb301c32c804a08000b5082c48806008018b9009308800408cdf9d0000308162080002b08000ad05daed00e008132670037fc811408092870008e4810e131878003c04d230000a080605300048c80180800071186d74800c04bbdc00ae0553f8007407333000c40cb3b800140a97e00028055410003e080a079003a5481f005d7d400e019ee6c015c2870e401c6080a2bb0014d0801219557c0048080077301ad54803008003d700d374801ac51cb80138080067f0d56888372082be7300007c80ba083945d0003e08004,
  0x662000004088a6c1000138804e0800565dbdcec8002022b3800280805a170011b880140800527002fe080667e853c001c05186401820a130050000088018105958000c08020ff0142f080105842b000020b9c74001e08015672950f08010081503d000390803608002cf01323c80a20644a000d80801a9301725082126af144007808006bbc5164c802a08157490021288076349194028e08013d900e04082d06d7ee00008080007122c9d0800c0803fd301d7f88012080035f00890c800cafeaf400100800d8113a484808c0800fe9022d44801c0800071080018d4ff375000e02315000488686a0001e0880b9300002c8006206728001605505c00245b784400021d236000120401cc0036081ef67000350804e08029bf0106e480a22468b0001c08004e114d228803e02167c002e12b160006e08026f502c2b4802a023a5000e81bc9600008,
  0x4a0e0007e1421b400360800b93009aa881068e36bc001e08000e5048690802c084e4e5000038800c08031210005008028064d70001e08023830167c4803e069cb8001658de2c003801adec004e08051c1004fc0803c249a880048080038b12f7788052080e91700123c82102b389c014a080006708002e308c46100200e2ee00190081089d00510082f4080187d0835c880e001ccd800fc08020e30a2c20802e080204d046f8c80080801163028024800445f954003055bb1c00180a0f96500000c80620807b1d0056388024080015104b5b0802a9f1dd400300cfa3c0028cd7574004214f9e8000e080c5770002cc802a0325280072085b7090001e4805a369f400088c6f39000120450e400180802c690b6b44804208035770004c8800608432730001ec8074080619100187482e20802c17000d60856e0800455005124800e08076c300021880b4080065300a8408060,
  0x722154008c42850400168b378800020816d2f00182c80c608037f106a47880900a63fc900000880a008005170036a8800e0800bcb099c1c808408f9e4000a0800a8509ebb0801801ee4000180870489000030801808002f500936080441a94380012080267b0f0f04800a080006d08003710460e100b6026b9c00c0049664003a080006508002cf0a35c10464209788003a550e3c003008006d90597cc801208000bf08002510261010014028e2800402eda48001202c0c40018083193100063c8018080006706efac802008020510a553c8064080021d01b24c803208008e1001bf8801c21987000aa198f2c010e916c40018c08344830002c8807608106c00da082118008205a0b4005c0803497000eb4803408032b70016a48062108320007e0800f0d0af0c4802808185cb00009c80669486a801b6080676f00503480de08000431906e0815c0aa538003c10ac100248,
  0x804a0f00f3c0802a089220d00002480140b387c002a5fb1b0001209261db00001c805a080062b2893b8806a60edcc002a3a2a50001e080387d027ccc800220a9d0007008003b900eeb080a8596b80004208eb97500005480920430e801d2080119b001af480200801999013d84801c081714f000ec48080080015d00da8c83ea091514b000028808227d134001208003e50084c0801a080ab5b00601c80b82b5bdc000e1f2e000010084151f00006080140807a05001cb880100808329005dd8801a08017f518b44c802208118ed001f2080301e4440005cb5ddb800c60800241268664808a0818d730000c880340800515003f00808a3e6dcc01080804ce1001f74835a08001bb0ef928836e08942c00700801bd10011048014046c84001e1c26380028083fe80038022508000c085c93f0002308052073284000604488000060805bf1000d14804a08043250010a08082,
  0x803daf0025a48054080125f00159c800c08314a50000b48054080327700ff0c8024055dac003e031df0025808010930d5280801c0805bb1000708800c17f010000208004cf895b44802e086970005c204cf8000c0802c69051800801008003370eeb608018b270d0003c232db800620aa5f400a0080085f019ddc80b6292208027408006470083a082040805c4d000c48801a084a4af0000c4807e02492800540800685024500800a0808eff0006fc801e08728870000908038c713c000460802195036b6480680d765c00302126b4012a0800e1d1774b0834a3180c4008208020ed0162a880080803263002878801203aaa4000c0802335001f0480040299ac001a13afb0005e63594c001e39b448005602f0bc001c08015250439448144080363b00072c80262c16e004a4093f88000608070ab004a54801c080017b01e42c807408029d5063b0c8016,
  0x2bed800023cf6f4004e66dd6800e80808eaf0054d88054127c5000440800b890054088048568838004c86d8a00002080f877002a5c803003ae1c00760800a7525a4f080242ae9b80068080071f00332880040868f3f000150806c080004906a338807a0a6ea400760261d803e00a456d100000881d80802fb300565881e8da2dd800b2080018d030e9480020802681016370801602cd3c002c6c9424001e08008ef25a230802a08003130f18c4800a115878000e0371d400180df7bc006a084b55d0000a8802c5a99500018080076100f080803a08000c103744c80300fac2c00d8081c50b00018c809208000c5d76248801c080161b0433e080382936300088081374b000d2080661b528c006008039eb0004bc800e1fbd18036c0800ffd0488e0841a58516c000601a2a0001ccac3c80012081495f00021c803224b1200022,
  0x925cc8005c9d5ec002800852e4700024080c808097b7001730802208099d70004a480320815fa3000658805208002d733cb4c803002c2140072438f60004e1b1a3401525d4f6002bc0800fa3000e2880480264a800540d4f10002408000710236b8802ab6891400560319d800280a3ed80068080124109a8c8804e08007b54df3b4805a06c0e800283959b8008c0800449006a90801e054fec000a08000172ccf40815273afe4014e068580003e080047f00d31c800a080db6b0007508018083b9770000c0806615903c00a40800be9040d7480be08018d900471080120800f070032ac867a026318000a108024009008048f700123c80080800a7b008e7c8010054c6c000c0e685c002c0f8fb40022081b36b0003008014080118d01b24880100800bdd013e78801a05f17c00940961c8100000c81440566dc007a1cd2a0007c,
  0xcc8b9800720800c914000a4807e185cb8001223c3f4003626b0c800c008030fb00fc78802c0805fcf0157908016080040711ad1480120c36c0002008000590800233059b01001c063a0800380f7258004257164c02949856fc061608010211f4880804a0800821009bfc80120811cf90006688012080050b08005ad002eb50010080b37700312c807822abec001208012b500d5f0803808000b5028400801e0fe734001608023f3030048802001b158001e08002d70076b4804e0808da7002a8080160808189002a2480c60803ffd0062e880120800b2d00653480245c7da4001859fcac0006080bcab00522080860800935006e24803c080051708b19c8078020dec014208006df781248803c08003e5007710803608009f53fb0dc80382e3f4c000c1d50b4001001a10c003e08000610800359055fa10054081855f0011788046080082789f28c804e080031300e3108042080146f005bec802011e75c00ca,
  0x82bfd5000078801e080150b0056f4800e11fd20000430eec80014080e557005a70800a2797d4005c10133c002839ad64002a759a80002abac65401040800d850013fc84240a1061700000c80f81d936c000608013eb35182081a40a847801740800139080023906d8d100be01e30c004a213ce0000a0802a1d0d2f9c802407ea2c000c0800599092f4c80241b44ac000c3041340078093e5e100003c803c9d5c24002c080096b00236c809c026a34000c080079d003c74807808007db009fdc804839e54c006c02189c00460800d1f0d24688006081db1f001aac800e047750003a502b0c002cd9b47c00220811e2b000120800e080a0df000c7c80fa08e9b006b0080013d1cf810818008019ed00121080160800b519fc324800c08011f5077fac80029958a800040efee00056164264001208059b3003650800609314c0016,
  0x80011b1d000080a608009c756913c80aa1d1ee0009c07d308000a022adc000e0800ffb0e00a880100ed9d803921d500c00f415aa34022408002e30079f480eace6890001008026590badb0800e0800fd10322fc807c08976e5000084802a0800047760ae880622e9d4400be080e43100031880505ee93800225c64cc00620801c2d07bac0800a083f39700012c803c026afc00ae5daf68002c08003d108ff00803c0546e80042020d1c00460800ad90133c88026128e84004846d35c00280800fb304788c8012081174f0001f8807e15059402c00948cbb00002c81d408020e30d672c822808006851a494480161fef18003c0801bf7103cb0805401c2d8004a080cb8700101c801e0b4ff45000008802808e3fb3000048806008001c10b34d8802408133810000c081f4081681d0000e8813006f9180020080163900bba880360800fad009e148040080247f0e83a4802a,
  0x800c410cdb3c803e080050b43d05080280800af12ae9a0800c083d52b000378800c021330006203806c00a008050fb004194806e0801b5901d810808a50341c00cc68fb9405440d8abc004e08006d90db6008002080177b0049dc801608025930e57108026087bb7700011c80c60804fa903a04880b4a154f00070179bb0004e972174003e0197d8006a0a4febf00000c800e086333700012880100809025004848802a08002f5005ba480320bf4500090095110008817a2a0005008000ef089800800a080430f00b52c80cc0801a87005f7c816208067130006f081b8080077366a5e0802e0800191121c148080ce2bd402da08006a105139081520452a4005257ce28005c14413000c417419800544d3d6000622b15e4000c08004b10038b4803c0899f4f00001c805808000c50127ec80082e052c00162ae8e00012080236b0070bc80180804ded0006fc8026,
  0x1ca40009c2c03580066080015b0800199182e2d003e0800269652cc0802e08000e908002dd03e9f50200b79034003408ebb405ea02c278001e08007e17c4f6c80040815e3b000204802a1069b0001e5186ac001a080051101c160801608043f100404480e6080148d000b78803a029b4400200800a9f00482c802e05f71800481f5e28002a01a0c4008a0800095221820c02608515d700004c801608005fb12bbc880480806ddb000a088006081b7bb0017c480200926e6500001480040cb0040018086f61f000174804a0e1b0000300334a0003cb403e8009608013d90075bc80f420129400245173a4065c0801ddb003d4c80169735d8005c731dd000b208027af02538c803c0804ea100030c8078081411f0000b4800208006170540e0800a0800dab0042248066091080001406b0780024026b10002a0804e3500a77480600819b250000ac801014b2e40018,
  0x8000e50439b8800c08f7ecd0000108028083b20009e0800c0704db0c83b4944d0403ea08b76d7000028801e082f7a70000648034080377f00adc4803c14cd0c00420802159019b48807a080059f003a3480460215e8000c0832bc3000630803c03070800381afe880010ba0408000e03170c0046080074f053d00807808f6d00024298cc8008655696c006a080033500c76880085e65880088080116f02266880060aec24002601a87000060802d3b0007ac805210dc400140083cc000a008001d3038400820c081dcad0005d880540800cb500d1c082a0614e00033c337168002a052e2c0082080006d279390802a088f8d3000024808c6a4d8c001608016d900ca3880120801cb50013d480320807b3700035080107f8bd0001eb7aa04000c08004090dd9dc800801a83c0006021680001e1e9094001c080071f12af148066,
  0x80012508001c10f9fd900c821851800eaae622c00c6080061f0254c8808a0441ec019834585c00961a5eb80022022be401a008001918a964c802a0801163493220805e0801f7b000d4480cc260b4400482cbbcc013a6e0c3800220ba4bc01ec0272f40018080151f023d5480260800419ab2b708006057d0c0006080067901f468801c5e76a0007e091c140024100002f72972c800608154d30000f08026030e0c00cc080273700119c80760803b03000780806626abf4002a081cd290004e0843e0aef2401ec0800ab5031a94805038888c000c0807861002fcc80061972d8007c080007114697080180c366000560808bfd0006ec801e0822da50006f880760800d81004c5c803008007550021848012055008001a080035f009034804208000adb52070803608036d10225bc8022180ea0002c0802987013f5880c00c4d08003c045b900024,
  0x11c0e000461000035c1e9e480b408040450258e480320370b800f0080007f02c9f8802e080199716cc2c80fe080048b07e8f0802208081af00b6dc804208011ab002fe883d86641e800480800d4f014d48800e04cbdc001895d55c000c0860d3900008c80360800823013e38803c19c700003608002a5007d74805405f7dc00589fae0c005a0fb0b80342c9564c00cc080096b00321c80740802ae3005c2c803608077cf0053c88028080aa57003be8807208b3f17000054802007397c005a080a2f7002cf080060801381065a7c80480800611da1a1c803a1564e0000e032144001208001b1072da0802e0800d791abc5c801a01f99000120bffd400820301f8004e080006103dd4c804a08003cb03f928806c0800b5106dde0806c080204d03efa8801824ce18002e08001c90bd024805c081278b000d4c8048080062b0027a480121219f000ee0803f7902c04c8048caf7dc00c6,
  0x14ff14005e0800c8906055880a4093d30007e08096a1003dfc80062adf28000a08000471f8984808c0c031400220800f470880388038080032900552880ee01d25c022a086378007608006ad196a04800c0b822400b60800089080022d063899002802f83800ce0800943005014806401a25c03540808d23000aa480d85d828c00140800fe907013c804c0801fa50021b4804208004a9012228809e052d2c00280a7b14002c99ad4400660800be100143880240812f170038e080540806fb50145b880c608567cb00004c82b2080179f004d48802406db4000040801d35002928800208276df00023c804008006230227948090080014b0f2a54807a04ece0002e9af77c0030033e040002041d20016007b8a0001208a8f4020008d5d2d000074806a0801a2d000cd8807e08000610800233026515000e08173870004f0800608001370838fc809a08047170092d0801a05f284001e,
  0x802a9d000dd8800cadaa40002401cd6800760aeb7c00185f66ac0056081b4d50000d08052080694f00120c817c080095f71328480d6080142f2662c88012080aa1500036c801e080077904b6a8803c10809000c80800e95003c80814806f9f0002accc12c0084476754003817000c01483a0e3c0068082d44010cb1cdbc0014080035b02fecc8040603c0c002ca3ad94001810000ef150e9c802e0dc1a00042bccd5400620380c8009405cfd0008c1c572800e408000650ed190805e0b9e2c01a414edac0056027da000640807baf001458808c022ac002e6080153d09a86c81080800d8b34dd9c800809a1d4002a6f1600000a587c640018996084005c07e98c011208001b70bc8208014051a78009089328800540806641009850804204cc6c00f42704bc0008,
  0xae4c000280802d6500ab90802c074b18001c0800265248ee080120fa44c00540800b2d0ba744807e082c3bf00007880a20aa9d4500000c8032080015b00b690803408726d90000a8804a0dc304000a080012508a4e080b60800f2500687480b808001c1030f9c8038080081503785c822e086b5ab00003883f4aa451002000817ed9000a30804e0944bc0016334ae800624b026c000401deec005a09cbdb5000018802c08039a7002270802a08000e302b37c803a032688001808002cf07480880ce50a97c001608000e9080010d0c6ed1000e04cfac00a6080011901a29880540800bb71a562082a82aec900046a78b6c005a1a94f000140804f67000358801c020af00038080017b129500808e080004f058674804e080146b00cc18820c08019ab090190810e0801bc5003d1c81f208000f1073a50802808001eb09cea08050080003b8cbcc08064053e08003610cc5c001e0800a7b074bb080bc,
  0xab9f8000a080057755a8748032a7b64000f6087c10b00007c803c4b649c005e1d44e0003223af9400a6083553700039080b408062090012a880540800b1b303120800c08000ef0144d8800e080118d000d04803a022c9802540800af30080b080781da8e0000a080017f958e9c801426360c001806f7f4000a0f3d200002081156f001ebc803a08189d7000138800c026cd0000e01fe740006080f01d0062d8802e08000e9419754801252e918005a08000c704bedc804a0826a9b0001a0813c08f0b870000188326080f2b900019c803a08003970b9d7883d44d4ec0003008000a321d360800a026ebc003208013eb130b28803a0c1e84001404ca24000a3a21c8000209964c001c2d755400783176f40006080015d080024b00ae01006008000e5298740800c8085d8005a080017bc914dc806e0365a80052087e79f00005480140800ed50129c48006,
  0x8011c3008de881960a413fd00000c80185996ac000c12042c002c08001750313fc8022081186100094880120801b7f00335480a8560b7400503c79940052034440000e3cfde40024080017b02600c804e080092b003c40801e0904cc0006098d58004e0800fa7009904808a08008410414388400080003d08003ad1365d90248080ff0d0014a880f40801a170038108050080b3e1000c10801c080f3d10007f8803c080008908001511527010072069b4c001e0deba0000824a8d000c40800133226248802a08001eb9312b4800c0800fd3031824809e0800fe900cb20800c08022a3002f78801e08005272b06e480122a82a8001c1e32100066080ad530002948032020e400028083dc150000f08012080602f005544803c08005cf004a94801808ea697000024805066cbfc006023059400f408004eb0121a4827e01b9e0000c17dc88007608082b501485c829c13f184025008010a53d3d948026,
  0x800fbb2f0b60803a08016b510efb4801408001cf0800233032fb5003a08002e312dcb0807e0fb9c4006cc46bcc002408102ad00032480185bc614001a080004f0800053056d71006022f750001e24b41c007e07f55801240800617171c3081140800409036e58812e1d95ac00e408014590022fc800a840390002a6f5d24002052741c007e09036f3000020853e080015b00a71c802607c7380046080b587000204801a61a9f800042e1b50001a1e78d4003a080add50015a8801e0808d5b0003e480f802245c000c08060bb001c6c800a0804c7f005a30808a036d4400b608005e751251082380800e7d08f16080d403674800fc080040f468f8080040802b3301fa888036080914500033c80480800be15836d480320817489000f388036080062317a34c80220870a80024448e60009c2ca558001a09203e300001480e8080ee73001c14802a08012d10204f081bc0800f67002bf88248,
  0x5e65000020818e45000e6c8058b968740012080019100c138808c082e9750001608042080015d0124b480240800eb70018c48016080317f0006d880384f77b80010b9e48800786f7a5800929fc28400a003717c00200a0e4400c00ae10c00c6a8ce48010608007e101806c800e162f7000100800607387d50805a1591ec00720a153804ec03df800036080129700d29c80620800151080041901b2b100180819f15000ee08058080031d080040f015211008008b8d00018080187f01b2c080780806c2900049080e21b510c01e0260b7400da0800bf5003a88807e0800ef9010034801208063ef0003b8808a080042704969c8012080043f3661c08052080008b4de5cc803e080ac4f0009e08024327fe80004080188f1cc650800208ec3f3000034800a4cd388008a0520d400ec531964039a080139d03a9f8802a3109ec0008080014b00efec800c080a10f00113c801e,
  0x21fc7c004c485004009274bb9800180900ab1000038800a08230290001448024082d5530000b480500800067080038b08b9fd003483394c002a51a92000304b31800002080bc4500244c8010051a2c00c8c9f5cc0018080064900c05c806002524c00b80c65dc010a08314a1000208827a08073bd00bd3c80307be93400fc644a54024008020330060548014032d5c0034240b64002a08003f1029d48804a0876fff00005c806608000b308000e9731889005815040801323834e40012789d50004e08007610356c4809e0800d55002d38801ead44ac002a0800fa1002fa8803008a6580016080094f64763480200650bc000abea448001402ac20001601df34003208009d92cc29080604551500238081660014c0800277012fe884805844c800be208d64000c08055b70002ac807808259370001148086b56d380034,
  0x2c9fac003e0894ec5000100812a08000c508008590182050066100001f856f20801e08024190048cc8008589d14003c134674005402980400543f9974002a080016f0881a880a0080077973912880a20800059053d0c807a080003d14d8008024057ff8014a08005db72f3bc803074e91c00340801e8f02a8dc801e6cd4a000c80810321000910802808004fd0a71c080bc08190a3001678843816ae88009c0382a0003a6ae3b400240804e350095dc80060810691002dd88140080605f006cb88006025684001661ff2000420800cf704880480740801ecb0063dc808203bfd0010408014d519bb18800408b90b1000060804a09ec2c00fa121ed8000822ad5800523de90c009e08005b3080b88800a0264e4003c08064390004ec803c081e7430006cc80c608066950025c8814c08021a1011f80803404ee28032c0800cf1010dc0810e080030101927480880c31a40008,
  0x803a6d0005708074080001d21b498801203e7340018038984001022854c001a080022308005a700d2e10010080e3290003c080481714b0000c070cc8001e08011f500360c80180800b239a14e48290073724002e080308502eef080980800035080006718aa01004608b5a9300005480fc080e18900318c846a025ca80024080100f0031608102080d15d0002cc8016080024b06bfd0801e1fd934006e08006bb0959488112089f63100009c804e0800e1d7019e8808a08001c132fd0c805008001f70357dc803a0224d0000e039d94006a080097701584081920800a7b15f1bc80080803e77049234802220ecf8001a0806a910161248060080238300836c80240800679010004807634f320002438e098000e080d76b00019481541f920c00f08ec1c402ee080055d3355c8824021c5b8000804a548005a0800bf50bc344800c0800607155eac801021564c00320802b6d02da28809a0802fcf01083c8024,
  0x8002e708003f100b3b9025ad214b40018081ba250003a4801c0800e5702958c802022fffc0012af54a8001e0cc994002e01c140002408001e7080024100ac99001e08013f900c8ac806e08000530676a0812a060354051c081a50100012c80b6080305900170880ac08004cf0e421080e408020ab012348800204a864004c52f1ac000267cb580034080134915aec080241a65080044080121d0120d0801e224b94005a080029300808080180812f3100049080420803d73000a6c811408002b3062164801e08015910030c8816c080005908001df028c51001876de20002609ce03d0000148084b759a40030038a7c001e0805e07006770800a02d8ac003c080ebfd000564800808e4d8700001c80180808ce900137c801c01be7c003208014cb076e58829408214010000a0858c0800ed10038b8800815f5c8000633dd9c007e1f1ad0008202b6ec00c608022e100792080929c05bc0046,
  0x7edbe8019c08000ad0b45a0806c080016f00ab4880e60804121041774807c09999c00620ab680004004f800001a084a94003008018df12e19480e208010fd000e28805a021ce40006080026b02dd988018831ca80024081013b005cd080080807cf700922080280814cd10006f0805616ed64010c22173c000208064a30002988040216018007e080008b25530c802c08003fb1e998c807c36e574000830d8c4004008b77030000548036080189d002280832072b6c0002a0802a65076e9480220313c8006c08014d50027f0803c032f88002a0800655002d0c80441128c400240800f43001eec82a40801b4f0167dc81ee08001510896b08022082a63d00009c802a0833abb00019880240285f00014562868006408005c901f2c080c20800af3199c8480d0083a9af00042c807a0802cad0005d8800a08000b5080030504620d0080080dfd50001ac803a03dfe0007a080038b003f94806a,
  0x85959100004c80ba2008700012080033502995480104d379c000e0800bcb14b69080580800259336a80800c0b3c88004808023bf00751880540800985002f70800608132af0000cc801a0372d000e80804ed10025208044080013307a1e8807208090af008dd480300709ac000a08017b306b640804402e83800940800da302145080ae04656c003e8efda8003a0803979004f5c8008094ad0d000014803008aea190000a48156085dac3000028825c037e9003bc13611801360804c0f0005dc800c0804c730032f480780801ab10397d480060814a47000138803c080319f06cf00801a082a70300013c80100800ad91c481480fe0800977bac5b0801808a541b00008080040805471014268804208001e794908c802c080268300d6b480c60800acf0014f0801e335e3c002a0802c09015f80800a04dde4002008001a53471f48186082e5110001a0810801c31002441fd238001a3aac0c009c080089f0052e48102,
  0x81f47c00100802803023f94803601d4900038080c2cf00196080ee06ef7c003e2af598000a434dfc00a40b41fc0046027c60000c090ee8003e08008c0010ac482c005008018350bb9248064080332b04cdf4800c08018ad002274801808001154c949480540800b8d00161480661a3cb8006808047b10014688696080560b01822c81b0081fddb0001b48042dacb58002202ef440012080154910ba8080c608009550ccec4805a0b13c000020815f2300157c807008079a30002ac80060c8f10000209158c00040934b3f00000c8018040f1400d22352f00020b387b000160a9ab3300000c802a080c6cd000ab0802c020078000408038c90006f080329f169c003407a1540006085491d000078800802d608007c027c30004e0cddac002608050530009f8809608059ed0026ec84aa1dfdc8037c080ed1f0024f08086,
  0x3c5f64001e349590000801ff00002811a870003e080101f016274800c080074b1f04a480122cf03800460803d0d00c24c80500f385400340a6ecc00240800dd30018b48084107cdc0084051bdc00980819379001064812603235000343d7688057c04b21000082e1c200024d365e8004c0243c00080034540000c0a1046f00000880580800419003bb880b608024c50475c4801c080068502bbe4809c0f3ef4003c84da4c00321b59c000c408000c72a3138c026080011b080019903448500580800c5f050154800e08031c701a320801008002c52a1200800e08023e3000d948058080019103324c805a04e7800002080016102d704816e989360003608b034500001c81480801511017db4803e081bb8100068880101ce0a8000208006df1097748096462e7805e808040a9001b98804c08006490130b080d40543e800a0180dc80056,
  0x8d314b000080801c01f5180012a87644003c3e2674001e240210000c081dc5d0003488014080020900d0708016028df4001e080098905f44880a2080181d010fbc80621211c0001e5217ec00300800185588a04803602c70801c2083611f00004483e208002ef00f9f080b00a37d790000108010080004908000950975910030cdd2b00018080004f080018d048ea10042323484006e02a10000ae080222b0297f4801202ff800076084a3230002ac800c0421bc00a81ca01c00c002655c008408b8fdf00002480320361c000e4080668900ea38801c080183b0018c08024324e28008a0817015000dbc8042047be001e2080644f00058c800c01ed94002e2b2138003e0297ac003c08032c90018ec802a128da0024075a960018a080094d01035c80120802a9d00895880bc0800c9d059d5080640801433090d98814c1797b0001e0805aa30018748064,
  0x8077ef005478805408005150193e08014712a38009aa16ed400260805f5d012458801808161a50009c880180800955020ca8806a0a6c44000e08002e300e66881420801a930747fc813a03b03006d6080f6890001bc80061651980026081af17001b7480280bef740020080cb99000bcc8066080130d3d5dd080060800ab502197480280804723019434805a0812ce5001140800208143450000dc808408015410058dc80103ab24c0002080024b1b55d080185c0fe0004c0801c2d03dd88800ebe3094001c166d64007e029508003235660c004008006fb008c7c80bcbb6b4c000408001cf54323480ae0b8bd80036143e5c00565256e00036080076100205c823208005db63be508122030b8c003a123858029002d2d8019608006414926b48012080f2b1000e28801a0363640214080664d0008ac80320800dd3009718803c08005ab1dafb0803632e7440102,
  0x86370f000150800c080021d0497e880304736880078080acf70003d880020801e3d01ae9c801c84201c005a0801ea104f278802a08023f905919c81043d73bc00760891fa900003080a208017b90038c4802c04ccdc0010cacbe40008084a88100019c803c0516a401a4080b5e700160c81329aad40002817e0b0000601b1bc0054114ef40072080006717944880f80f9268007008117ad00022883200b98b800a8b89a98002801de9800120a8341d00000c80420ea900001a0809c2b0002bc80041fc40400724f4820001812b190008a1adbdc0014080003b080004706d0250022080226300075080380819d29000dc0808aabe9a40004080063d0041f4800c08008f9045a44803028a9ac011a08137e1000318800e080236b0028f4804c080030107da84808002960c003009d3b4009a3d6a100042080099b020364803c08108170023648036,
  0x8d4be100005081200301700022082725700006c8014082429b00082c80600bed6c008e08068110075a8813403da000280367500000e54d6e40016065b98001408002e701c6f080a8080dcc7000a40801e16a61400340800f4700114c800608000c5046b9080181ee46004e0032b2000500804243001000803a132c0c011a080152b002808806c081202b000780800e78abbc00040802e3f00bf4c801a0b454800400802c9f001f98801a0c797c001e55de180046080649f00066c80d2080019961d8f880740807e610029e0805a0800ae506fd4c8048082b4950003f48192025e28005a01a53c005822dd84000801f6e4004804dd94011e0800f25003498808c0807033007820800c0803b4502e108853a0371ec0034c6b6dc0002080062b005288802a08003130b7694801c0810033001764800c1e4d340054164c640068020b9c00be,
  0x8001df0155b88048080039721eef88056093049f00001c80ca0831cdf0001688356080017b0214848030082816900038c8028080022d05514c801208015bb0151f8800cb093a000240802b4f000828803e02579c00d008004092f1d44812805d6ac002e063510005c01dc48011a0812dd5001abc82ac01cc1c005a1fb518000cbfae00009a83fab4004420a55c003a06d83000208bc6f0004e080055199d5a4803a080009508001cf20088100181800f0002a2ac96c000e08008dd00242080900801aab00b0c0808202d0fc00480800071080064d03f06d0086080036d08005d10048a103761a799c00140801cf901f744800408035d50016a4804228db8000503e1aa00112096234007e422dc000120801b050060fc80302e728c00cc08007f705f8ec8206080928700894880280de0d8009616bd8c00660800bdd015e10805609c04cf000014804862df8c0012,
  0x99e83002085721c0036c0800ab55e5d38800605618400380800581583b1c800a1f2a9800087695c800400801b31005718802657713c012a0804de100388882ee1592dc0032024ef8002e037e84001e0202500006080064769e4fc8002021740000c080bb09000278802808c6eb30000488008080529d003088807005fb38004a4d6254004c08001190800151022be50006080004f08000bf0d02f1002c19466800ba080d40500049c802208a72000180802ff9001fb080323e6b9400f0123f8c01bc081693300202c81b00ff47c01b6080007f01e87880ba0801ba7034fb481ce251728024c0800133080031302f8c1000a334be4000c7162a4000e26eb08001c0800281010ec0802a031fbc001e080bbcf009c30803c08018b3001a28801822aa7800060811407000114800602e3b0001e01fe3c00025ea5f0001008080650002708084,
  0x800b2d00213480dc2420ac0104080010102bd5480f0056edc001608520ed0000c080081370900004031cc8008615ea4c010008172f100237c80f808017090380e4805207c4b8001e76008c00a84b3abc009c080035930072c83b608002cf10ba488172080cb3b002b74802c01b80c00246408bc005e0281e8003002d618004e1d169c003808006c506cff4801208035dd003218803c0aef7000c40813847000a68815e4f391c004c628884003023bf8c0056051ae8006a08000fb01289482580807d030001ec80080eed14001059c91c00388cd24400061eb9c800ae08017cb000fac80c60c4cf001000f18f001040807159019888817236ca140006080013d08001f300f5e9008c08002e3012680801e0f0844001e08176d5000ae8804608004a30144548042080134f08a4088050426968005208060e9005f348032,
  0x804c7f0024248030799be4005c080039700f61c807e082fa1f000190816024375000140802fa504f8b8801608000e908000ef0130a5003601bc9000aaafa0440136080008b4482f080d895be0000445dac5803de080f107003af480a8049cb400720374f8001c8b737000c67feb94000208242e90007408030086fab70000a080120801ecb03ff74800a07198800480806c8f004b7880b4020c1000d20801a17002454815c0874da70000e480a29363900086290f3c0006023b1800280800443390558800e0b7db85000004804e221a70008208001cf00c7d4806c0800ef9294ce480ae08a8e8026c01e620020e080159102e3ec80b6b03438005208000650b0d3c800edae858003c08eba000360b2fc4003008076df00d444805a0c30a0001608001af0f53dc806c276d5c005c3b1f7400162ad3080018084afb90000a8803e,
  0x281ad8006807878800a2029b64002813fe2400300b00dc00da08006d309b780823e0800bc3022b548302080006503440080242671180138061348004806dc780136080071f0a3e24804e06bb50000608000717beff4807e0767580024080009d080035b0427210062094503300001c8034b3829c00540218c4007e08005950da25080020f5eac00a20846ea90000f8800608003f1081e84808415318400282fb4dc018c0800713005cac802a0806241021c7880980803847000788800c0849a3b0001308036c105c400e209900000f00806863002fa0853c08137fb0006588012080121d002024801e080098501a3a88012080006d0800151094cdd003c01a374002a0800551003d7880760802be707c164800e0818dc9000470806c059f78000a0800d2d414ec4802a780ab000303440d0005c3dfb980082d6eaec00380817ea90028b4800a08036070521708036,
  0x800d0100b3c88312083e3fb000094834227d150000a02b3d4001e08061c7004800800c0b614800840800509011ca08008087990900005080a0080081502535080087f40800016080001108003a90dde1500c013b05400260e1c0800161ffcbc000608013eb0094b08006080042d0380ac801e7af298002c20a310000a080085157aadc8146240850004c080274d02b638804e6432fc000e32f840002809f810000645204c0038097da4004c080293f01f20c800c0d779c002a34ab500014bc282800062d42f400582a666c00200800ceb0ba4dc863408299ad00006c80249a2ccc00b008083e9000dac82ce0801625307fe080de08003e518711c8036084b4270001f8804a080070903452c80180800fbb133d0c800c04edac0036db35f00022080ff0d003b7c804e08007ed01bb70802a415c740006080521f000ab0801a080005306286c8022,
  0x80048b006b5882940800407027ba0803e08005d50cda6c800ca3e78400220820aa90010988018c0e028000808000c7072628804e06454c00040800e1d00aca48006889f98002c083a781000040803008002230132e0808408002390d172880160363fc006c12fa8c005008204bf0002248046084b9a30001c8810a355a5400160802581103c6880f84790f8002a0ecd4c00520800047161a00801e08032a701169480264981580210080ff4d0008d880a650c07c01820802267000668831808196b7000178803c0329e0002e08026b3015f6c801808002cf080033500f6e5005a53e920001e07b684000608086ef003f78802a08051cb0005dc80020800373019e808052072e4c006802917c001002d69c009684e940004408060ad01f9a8816008006853d37e8809e0c42a400240774bc00400816207000264807a080150b001280803a081bb5d001d1c80787d739c0092,
  0x8000c708000e304c5f1003834bd40003a68d8c4002a65a3d8007a0e04f400f01eaf6c010208016cf1ad56082f2080db17002a24817c2ccbac005e08037a9004fc8814008016af01cdc880b80828acb0001c8808a5a650400a808005e7010e0c804a02e760004e9a6384001e43d348005e0808eeb0003cc8062080045d0493488016080079d0f23ac80180439d4000c0800061080011b16a2ed004a9d69c0002e25dfdc000e0801ba700140880c440000039a8bc0803c04198801bc0800bf5017cd082e40800cb3001bb882020800d8b01f1c48002083e129000280806cb1ab8800480800833031b288124021c900056949ce400060c3dd8001c080030103a560803ea854ec003606377800340821d51000e10800c8a046800480801efd02b698803808006113339988034081aa9b00021080603abd5000d8080004721726080240209b801e80ddb280340,
  0x8013f90405f880400449e800740803cb501fa208006080cb290001c48006090fc63000028800a080654b002db48002080d2fd0004d080520e100c004e17055000b408001eb155e9880a80804df90026e88156080009d03d7dc82c4d2945c008c0800d2b0046b4802a0803c3500290880103ac81800140801ab900ef3080240829411000238802808012b900d84880180ad358005a1709c4039208011a700199081180a83c0003c09112800ec0800251132430807e066d6c009a067740000cd56b280020020d3800760800043080004fa3f2b5001208008ad00c708803c08002770865e080200800c110019a08078080246b000eb0803a2cb7f40014080cc590006ec802a0df0c0002a099d6c002a0b4ff8000a2339f40008082f2a500084480060b7d78002a0802c930009c48012080944f000e90808208039bf008cac80d805022c00320a605800d6080049327663c807e,
  0x8011ef0db9308006080062f00324c806e56d418001805c078002a0f2cec0022080763d00354080500800eed108da0801007170000782f76f0002608002f90610dc807e542c78002e080173302252480080a8adc002a080064d00881880220ab83cb00000c8014080305500e20c803a0800ce300c7688008233a98005a09b26c00720800655035f8080180806989008210800c080016711cb78803c085877b000140801637589400da08001a300dde080dc0802383000d98804408002f508004cd00fb21000a0800139080014b041a0d00b0080b821000874801e03e4b0003c43305800640804c330035108014080076100ee5880220801073006d1480560803ebd00edb881260800cf700f32c814e07eab0015008a87001d6080186702774c8160187b6c003c0540240032081482b00089880de0805293002284815c08001b7080028701203502440986ac000c3bdf2400081fcad4001608012970052c88038,
  0x67a40006649355400440800133080028d04f68500340813d470001a4802c508dec009608002239f1a8080120601ac001c547be4006e0824f5f000c08801208b3c11000074800601bda8002408270eb0001908030080492b047890801008000a7028290803808034bb00082080f00800065080029302530100fa07c7f400c201deb800720803e41006cbc815408003590886ec803808002dd02f4ac84a4716ddc005808041f3001b6c804e05eae800140804b590004708042027b5c0046080001f080033d12654100540459a80018080990d00031880427686fc001a08094c3001b10804287bbe40138109cfc0016b49690008a082388d00006c80b0084e23900029c8042080a8a900042880061d2e14001865677c000a08079cd015948806250fd2c002e080043f345b28802408c5e0003032e200006608042f10008948222036e70066c26c3b80008091268004c,
  0x64c990002206f78c000608014d50030c08062211634008e0800d8d049020802619f0e400d221ec500066beb98c0012b5fd00000c02b868003c01a9f00004a73bf800429389c4003c0803fe901f91481f425f5940582025580001c0800097080058f03aa890024229800001408020ed0011d8801e01ba9c006a08001cf00cfa8808007e038006477bb00001e01b4ec001e08067bd01b01880063cc2ac0030080071f018d7480840801aff008de48012080017f07cc50808c0801ead022d988034080808f004c50803c0800067daf0588038021908003c08006fd0131f0801608008f509c44480560800b991c5128806008001510c14c8805801b2b800020805a8501d654807c08000a701cf8c8186075cc001aa080e31100242483a8080267b00aadc805c296d44009c034d24005a080269b0730188082080150503a98c80545acfcc0006,
  0x800419a09290806c080079f021f78800e083cef500019c80240807a65003f1c80888f97b40030083818b0003e4801e904218000208046f903d2dc806027cf7c00280802af102207480260907d67000058801e080199700ccdc800608011c50cd100804e0827cad0005cc80461f333800f2093f2c03c0080011b080018512f74d00d0083243b00009c803e080154100cbf8817a0801df9002414818c08005e70086e480223e31780014082ef070002208030777b8000300e476000040800a21bb55288060080017504a14880247f365000b4040c0800060995340018056034002c080007155cfdc800a0800a7b20160080660800035178d4c807224aa1000e4147258001205a924005c08344110003c4807e7ed0d0019c0803335001ab88318ab6f1800c008006d9042bb8805a080644f0241748014080f9770000ec803008007ed08347c80240800e2f00d99c803c9e3854008208000c101d0e8805c,
  0x80451103d2948034080002508001010f7fbd0068020d040064080102502f7fc80420a9ce0007239e10c000e0d3ca000040800d3d005ef88062081bef30001cc8070231aec008a079c200156080d48d0042fc826408001df07f0a480bc21976c002e048078001a05d43400420210200340a096e002b8080033d2aecd0800c0d9f0800020800eb9006244806608003010056f880100800a1f047478802a0801acf014bec801a0800ffb011de08004080016136e0b88062447974002a08002a506e180802a4c3d8400280828d0900027c80501d4484000608002bd007f3080fc2ba168003402c9d000382004e0001e08016c3000f14800c1de9c401741f6a2400100990fc003018651c002403cccc001407ae640018082d5330009bc81c61ab7e804860c65ac00da08005c901cbb881b408036bb03c5d0803c08043cf0309788024,
  0x16c668005c08008236fb3008028027e70006e8345b400125a755001180800f4d0dd280813a1660b4004c2c6cdc000608009fd0079f880720800b3f68126480740803bc3057244801c26d0b401740827f3b00048c8054080417b0104f48032083990009a0bd5ac003801af74006006e5c4001e08010a50080b0809008007273d35d080700805e69002490804e0839c1d00009c83aeb446c800027301b400460eef380020080b6090030f880120809a4f008ccc802e0748680020080093500fc5880720804f81003524802e0800115080016f01cae9006c27db90009808001c1031100800a0800acf0060cc80140808c170053fc815c080024b0395a4838e0f2b5000560805e85004eec80b20e9e20000201b664004e19ebc0005804641000261ab8d4004008018850024848026a04d08002a080017b23b4bc802e6f52080020087ad610000c88012,
  0x81c11d0000d0806a09a59c100000c80060805fb301353080a40802fcf00ca48806a08052e5000c2480bc037c240034557964001e0800ffb02b60880320802d490036a4804e088abd7000068808203bc1c0048080023b024a4481620802c7702376080aa2d754c004c01b474018c2661b4001408012b300349480b23f0030047602b91c00220859761000060802604fc1c001608006a30372d8808c080033d039430800603b86c003c08041e700512c8016060960009c0800cb3012d0880480801bef004b78803c08006850ce9a0803e0840f190001b480240c5d5c000a0801ac90261a8803e43556c007c08010a302271c81d609bdbfb00000880e408043e702fde080b419b5f800b207029c0054043c2c04d602510000a20800cfb0084148010b627f400126f8b98000c0801a23000d208090058a40009608001cd080020900a855002c55403c002a08017e104ac188058,
  0x805a7f003f98801c1ee94000780801ce101d0d081ee080071f540e8c808a08003df1fc660809acc726c001408008f5346d74801c021054003ea47910011ea5dee40698081b6a1000944802e08001330488e8801a32ae74001e087844b00011880180805f6301c80880120801433000b0c800a0d857000020863f0700004c801e0802753061cf08030475870002820154000aa08ea45b00005c804c51cc54001e0802ff50166f8800c08000c1493e0080680803aa9007790803a080264b0202bc801a083b9d100032880184b2e480052088d34016208001071375b080424c2474003247eb28006a08000bf08004d501da2507267707180020159568002a08512690001dc803a0ffae00078032d30001e08017411a2f748014cead84001608001d304ad60800e0ba885700000480fc080538f01daec803c080824300044c801c08000e501c80c8036080025700e070804815cd200008,
  0x1d99d000080803e23013be080061237240012091f3d100001080060804b850009d480d208000ad019cc0801e53c714003408002a18220e4806e0817401000140800c083bdb3000518801e0800e3b3a196c801e0809a7f007310800c01bc6800360801ff303d8bc800a08016d303c9788014041c90001e084e11300016c80480800ab50442b4809008068570022cc802208001dfae7740804a0b95cc00122ad34800544e6520008a04f5a400520b7bb80072087d1403ba080ce65001a7080d80800a490208e0800e9738d4010e08006b915d92880420809aeb0003f4804c080a943009ce4800e296950000c2b3e280054109a9000823618e4010a01f108006608fe5ff00003480460a2600003c0800a7b06f70882365cbcac0006110090001e080045511a70c805a080010d0140e0800a07655400785ac17400624c19f800060835c03000224802a,
  0x286e80136abb73c0090080c997000f9c812e38b42000100800bf53b9340800e080413300556c80120800d03009e00801e107b1c002a2634d000045d2328004a08009c7001ef480100a3646d00000c800e08000c1286198801608007f7154aac805a080909d011a48804e086f36b00002480b0892274004251fb18009a0805cbf0145d4803c9dcbfc006808016690010e483ac0d0e24021808024dd000bbc831c0450cc003c0b964c001450933c00060800a67550190804651a89c0048081ad230003cc80da080077300d480800c0805f6501869880421c9fc40070080a39700099c804e08000d303f1f8801a1a5b4c003a18f5400012080026b005dfc802a080062b0f86588002080402b001d8480041166ac001806cb94000839173c0028080a97f00030c80cc0800883001a1c82ee2e77d802d66057fc005a3d015800a21c055401f2,
  0x8062410009808004082841d000288800c1c7ee000380cac10000a089bdf500003c803004f32c000caf31c400200809b630008e4802807053c001ed6a838003e29711c00f45900640018080013d073fbc8024080a291003b94803608b050001a165b8c000408051b9000aec806608001670199c8818c019d7002dca824a8015c08004490f6cc080020846bc0016020f7000560890e2700008c8028080006d03f00c80028d6b90000c1e096804f003ad28000c080058f458580800e04da2c002208004810af9e08018080059300dd108008081b10f0000a0804e04922c0022080098904b3008006080004904eb94802c04ceec0042599cf80006087634004e08000bf08003a9024e310042080044501e13484c60754e0002a08010390362948044082367d00044c801616984800fc08000952117a0804e0801faf00771c806c08052610079a48152,
  0x217c800188acdc8001e0c5c7c001802d234003e3e97200022080b6a500051c80086127e40084080035503444480243b978c00280802e6f01ce6c80620790e8000c288e300012d32f7c0006080016706c820801c418d88001a080011b0232fc80d8d6bcac02760a94a49000008840e08005d503876480480804b1300154c81260aeda0006a08005ab0047dc8012080a0e50016388032359d2c003a0800047043ad0808a0805f470007d4800e0fc1a0002e08085e100239480503539e4002208007d3146ca08024080011b08004c1011bf9006608086b3001fa4800e080219502fd70800408009eb2266c8803c08032f30079b0804a080006d080023b02117d000a086a1800300800011080004339dde900c23bd6f40088080002b2adf1482961d57380448359808001a01af9c0082080157f1d4f6080860907ba500001c800c080269b03558480844aae54015608357970002488144,
  0x8387d30000d4804201e5d8002a668dd4001801d39c00d2080230b018bc0803c66db28003a148c5c0048080025921e784c06c0443ac020608000e302c06080044f888800306e8998000608003050117b4802c086622f00004c805208012531cc170818c0801a210f4c68826009bf3800220801b9100f6fc803e0b793800220800c2f018e1c804a0800509008080807e12026c00ca08133790000f081ac0802c23033b9881320806e3300136c800608036bb0058e8801808000670263a8802e08048a1001af480120801bd90020288038080026b005e48800466ff0000020802581005a8c808264ba680002080066503a39c80165f29c8006c08008f90b2050802609fe0c00840800107080013732b86500b401ee6c05500377dc00600806a7500f534802c0803be1008eb48034081406f00285c8014051d04001c0800c914696a48024080085932f34c80680a09b400dc0889ebb00008481b6,
  0x30534c0012080109d06d3c8800c080016701587080320c5b7c00540800cb5001934803c08002ab10adac800406861c007e313938002a085c53300003c803e0800935019c8880460803d21011f4c80a8227d9c000208018d90133e8801e35d32c016808010bb0268b481ce080804b0032b0803a04041c007e037d40007e01d61c02a804a7c400d81ec97c005a08011d11be3b080c008019ed0012d0804604e27c005a08012710105f0806c04a358002008e7fd3000068805296d91400563f0cc800ae080d177006314801008007c90104dc806e080517901289080a008054530002d0822a8d7a2c0094a0182c007405696c000408025ab032cc480c89874e4001608398270000d88012080061700b15480c6080143b1ee62880a80802d07005868816a059f240262080028313dc10800e444e6c01ea3deba0008001c120003a08001c901953c8020,
  0x2230400603b2d6c001e0805cf9000d10801008003fb004bf0805a26cba4001e0802ab900456080862a4de4013e0ac43fb000008808a0822d0900060481a8080092500d35c8036080006d16beb880b00800a7b00fe18801c08003d7015c90800202c8f400e208007ed8eed388090086a2e90000488044120ec000a808f4cb7000050819ec193240010080b6b10012fc80140b6b340046043da000780800445003cf0807808008db03a2008054081556b000318803c64cfe0003005418000c808aa8190000b0822898f3200024267c58008a08002410487fc82f474077c003a0801fe702fa1880420800a9700372c807806bb14003803739c000408006d9186a7480963704d0004a080125302925480100705840072780378004e0802ccb06cbc4800208cee0100003880105f2a88006050acd80006080051103dbe4814a15b3280116080010f08001d30c15650010,
  0x9c1f2100000c80020826e690005788054085a73300007080e40882dd7000058851022f9d80004080440b00a1a0801e06d2b4004e08015252a091880120809b59000c0c8038b498540042080059f44165080641a84e8001808003b30292f88018173d1800501162b8001607f92c01560807b7100183080ce086e53d00013c801608001750173b880200b04e80016080252700bbd4800e162ac0005e084e91d00039c80e408000952f556c80b60800a3d002ff0803a1f226400269ee97000340800397647aa8800e815aa40004080052704358480500375f400ae08000bf0207e880a00802c3903a128809e081ea3900008c849c080059500416481bc0801609150ccc80300800233070194803808437c0006080eec9001600804c0800e09005b6880480801df90149e88066080148d00309c821c080f60700471c8014086edc0054066394002e043cc80026020f8c00ba1f36b8001e,
  0x800fef41fd2080400810a75000720804202a24c000e67cc0000fa0800c890a262480e623b4c0007c0844e0f0001c8800e0208e40042080028d080061f0082b9002208005934687a48002033ee0005808197830019b0804e080065300f5648152058a50004608001b708004fd015295035612c9680030372148003a4f0bcc0006116e680042082a5ed00065480440800101021224819c09513c013405491c01d80438b400260804723000e90803c09eac6d00000880340839e5f0000f0801408044a501f388803a0804c9900e97c802a0801e8f014be0801208005d10043a4800608001fd045f3080186133800006080042d010ddc802608004cd19d49880060d50ec005e062d60008c02c978002a081124f00011c801c0bf214005c08001eb01267c806a034ad000f8d7f0c0030608005b300bcbc801043ec240060081f13b00009c80060800df30035e880020801a2f08980480c4,
  0x19fbc01c2c3c840009809289000301e7430007e08045e30050e4800a37b120004208015d70034a482540800773b2e97c805e1b8bc80224081273900061080d0069a50014a0fbcac000e0800dc72c9720800408260d5000498800c0803b5302a300804e1a462400740802aeb000a7c80f60801979015ef0805e02d8c4001a02d460000c0ac358004808093970009c880d20829d070004fc84c208032a700179080060cfa24000a1eb7300068030ce0002408005b3b9cf68801e0804f6d0007f4805e0809d2700486080120a8804015e086a669000140800a0800061038acc802a0805cbd0032e8809c0801615001260801e08026ef042c6c80320802fa500068082bc0801459160ea8800608015970ce58c801208117a90005b8802a2111ac006005562c0014054614000417bf2c003008008e152c14c80bc10de84002a0fb488047a08547f10000f4802a,
  0x25e840032080d0150002488030047b280058503598004402791000340800eb700b29880620814999000394800408005110319bc80061467f00006080035900942c801a080683900055080183740e00028080ea5f000210801e48ba5400e408002f500eb2c809c09bd86700000c8036120be8003e11f9ec001c08221470005f48012c5bc50001208000610aa934806608000a3033ae0801208010b1002e8c811a0801087001f68803015d1b8024e0e03d400ae14975001fc08010af37c008854e0803b11000a24800a080bf5d0003a8800c6292b00008080112703eae08022031314001408004fd00589c802a2b5e20003c08042c5020fd8801c04c350002608011f500364c803c0801c73001784801c080098500564c800c5729ac001e300a20002a082c4230002f4807a08035b707ac08808201eb34004a080618700088080061b04e4000a080085101d9a0804e,
  0x83af6900014480ba080179f002460847a08001c10c74648300081ee7700009c801a08002812e06788064080fd970043b08068055060000c080043f62c91880400c8f5800180813b490002888014064bb0001030a65000140807091000fe880160c00e400140800a6302849c8012230ef0008402cb280012084f2c00400800c4108d5c480060592f80014031a9000480803bc301cfc08018080061f087950801c0800067080011b048409003207861c01fe3d3e38023a3b83ac021c073bd40070141024004208001cf047dd8801204ad5400b6108128012a0800dd311f9ac80b0080009508000a3d519b5007601b018002a080074f004a04801421f644001e0848c3b000400809408ce07d0000188006082f06900041480560801fe71032a0802201c374002415e36400800ad794001c0c687c00aa08014d5025e6883ea0800af3027d6481b0080c20300052c8064,
  0x506bc00400a77b4000e0800e5d0031e8801008006fd0091f8800e10000e33d4d64801608020ef016d10801a0a26d4003608000ef04c2b0804608003f103c2c48012aee760009621fd14000c0800049080010d495b95001807a8d40024080011908003a90189cd00240805ebb015e6480661c9bf0009c08000d3074e08835c08000f1017aa0846202847400d208011ef19f61880a20ece34000c0805c39007f2480180805aef000754800a08036070050e8805408002cf010a108024080071303ee98801e0802b990049bc80180800ab5009bac8060080109101f65c80360800757002bb080062ee48c005a08011e7042c90801808186b3000360803c08019a3021a38801401a20000580801e17000a508032a8541c002808013f9347754802c0800397080089f0048f5002e080187f0035e8800205d1b40070021b7c00184d5c140036115f6800020801eef03e50c804008009f5665f34803c0333fc006603dc200246,
  0x9aa68003c08006fd153520806c1f6a0800467949c4002608000fb02917080040916c350000188012089df7900003c80623031c0003c0805fb3021a588034409b600054064d8800080345c8001666bcc40152080006d02d448821a08488d100003c80cc98ab4c0266080206901b4c0810008000471eedc0802c02a3f8007c0802ed3003270808a01a25c0002647fc8006c2f78800154080183b15d5d88048080075105c9588032080158f040ec480820d8c6000b61e03bc001808005cf002ec48004a391dc001e080127900210080020a055c0022158868001e594a2c000e0802485012c20802808015c100c330809e0803e09027e5c80b808002ef0051fc80f003318c01b2158c2000cc080391d000428847a080111519534c80284140e4019e30772800600800b23024288800204f6dc009407901400380804eaf000cd4803c,
  0x57a18005e7ae14c017c08053ff00047c80521000029080004f74298100020800097080078d017fcd001c08084af0004ec800e194a5800101d93b800260803e6300283480160800f4704a5b08014080028361d2588028080259d0007f8803001ad78002a08083b100e66480260800665622bc88010083df150000a8809c0297c0004e0927540042080035900be208222080031d0083048110080f911001e94821a03a638005408009f512132080fe080047f012a5480400199d400503509cc004208034910013c08018080102b001910808808044bf03b28080320806ef9001754800c080d721001c848046062598001805df78009c080118113d490800c03e4d800380202b800540800185b66ba0801c99ec8802e411792000ae8e69f400401c842c0294080008302634c82ea08694e10000688078424dd8003642fa240048081e29f0009748004044274006c080040900ba848032,
  0x1ddf500042652424009c08000fb079204815414eeb40024080b5ab000b04800c08001f7008d9c800608105e9002280802c7de46800420ec33c002229c5e0001a0801ead001f94816c080bd9d002cdc81aa080dea1000c0083bc019fd801b41cb7e0001e080d7a7005f64801e08030c703dab8801408003fd0084808070045c60003c08001df0212b8804477fce0000a07227c00020292280024081359b00304080180a7e3000480808b57009980806c0c6f08001cc4149000201480d0004815ce20000608001150800185191edd006408003734958f48030080121f0037a480543d5564007402c284003c022f3c00540806c650023fc80663df070007e0802f2700616c801c1e042c03420df068008c0800287025ea0814a08030df0012f4822215203800a2080442901d4ac803a0714f000360345b400bc86fc5400ea,
  0x80001f08002ab6196090018029688005008006fb004e588058d9a5c800660803ebd01b624805618000172352d081180804f85005280827e32c50400283a923c001a08000834e970081000800287024900800c08008218b8f188024080038b13faa080561aa91c001008036cd0010a4809e3a71880004080156702811080020800125080043f00ebc500460801d53000c00806808007613c15d080a60809e6f00e7b480d20807fc900024083740801849000e48800608d40c0024080016104e41c8018104a94001e08018df109408801e080040913c1248022621d98002a080092b02a15c802a2d2a9000245a2ec8001ab7df9400943e89d400387718e400ac08007790a493481ce285f48029c50c5d00118080368f01b300814c2bf748006608298030003bc8022026da8001e1eb4cc0056b5c2d0008a08008e1b1d3548024081bd3f0002748036080b8b7005d5880be0817b4f000534806e,
  0x803be1054bd8806408007d304ee4080a20804a4501647c81da481968001808000492f66b8818c0800067080017b1de8010216144edc011c295d8c00060802531023cf08028080c39d000540801a08018e506082c8028080138b10fb84804a08105490002d88060081133300170880120dafa4002a080b3f90017908024036538003c17ad90003a57ff9c0002077768001e5b5004008208001914da0a882f008197b10001488346080310900102c800e080019108002690466d100100801bd9123090804ab15d7c001005229c0012038778007208003550122ac806e720668004e052cc4001c0800277016dc4801e08034ff000b588056080281b002824800a080094303bb68800e094965700002c80843f67040036184ad8007c080154900522080b008009d9001e808028040ef00072da61fc003e08000e3629d5080de0800e8f01009c82c4080cc8b001d9c802a8e4468003a080060701a52c810e,
  0xa6b4830000108058080097105ad80800c08007559411a8801403a6c000180800e7d0049908004080065b144b5880268e8dac004607e9f000189eeb00001a08300d100053c805825d934000e08008415ca4008010036ae000180800c910238b080802d505000d625da9c007e0801aad1c0ae8803e08010c113319c804802929c007c080285d001e0c8692080f7870019a080900802593000bc0801808164390001d0802e151d4c001848ba9c00b61e6bf8009008636c100008880580bab28006c080538300465080080800f2901276080100806139002c40801227a5cc00320900b6b00005880062e0b3400160800eb9023a00805a0b31b40090168354004208007bb004c68800c08071ef0003f0801a080049d0a2a64805adabf780010080224f0d633880ea0663840032418d50008e080074f021e1c80320800e270462d0803419d5f800481fab680068,
  0x80a64b000c5c8042080276d0091288034080229d036930805a08004b15416ec80020a9378001c019c20001e080064728a07c801a366d10000c01f47800360800dab094b64802202f29800241d47e000080af1b000700880431000030807eacdd8406380d275401320f54e000f4071b9800c6080047f349734809816edcc001082dcac00e6032330001e050d94000a99a44000543fbbf8004e63a074005a056658000e02bdd4005a080082184fed880460800e2f06a8548008080006d148d9c801208000c508000e30bd8f900040480f0001408042f10112e8801e085dc010000d4803a145608000c080039701b240800e03993400f60a16947000008802e055a64019a0802b7b054f8883600801253025708836402a6600134081522d00039880045b6dd0008c03aaa80082080c82700633c8018cc8a84001a,
  0x35ff2800564d20640004100003d1f2ce480b008004b113762c80340c5544000c09048c001e08005d1002dd880421411a40050bb98ac000455866c00c6080a6ff006090800c080715900031880080706e800a0080004308000c50721c900120802d9d011a9c80241aa60c001e080047f2588a080500808a49001480802408084950061a88016034af4007401c48c009a4ef270001a352dbc002814343c001a01ce98001008030bf0010688014080264b00109080580b28c00086af354c09242ed584003c0d3e94004c182eec000cc4c0d4000e080161b194f98805a064a74000a143d60002623c4940052c61e90000612e54400020802f41001a2080340801693000b28801832893800482f4d38000e2f44e4001c01e1d40066caf8a8001809f0a80002020d8c0054,
  0x13f7c40002080358d03e0f88076081f3a9000dbc804a0802267004a0880280801c270522788074c381a000640801d41081078825abb8b5400040801a8707c554807408006f70565f4803408011454d4e7c803c08009f502e344800608007ed002b6880143240a0007c0d945801ac0800065080017f02c331022e087a4f100007c80ea080738500d36081f60801f3900072c800828050400b2356c40000e89f974011e08034970050288020080048b00f548801608006bb002b7480140800d8500165480040800fa10054fc807e08001b728d8b0807208163db000204800e2f9210001606ecac001208032cf00498080022390e4001c3afecc004208002bd008940804808005170f7530804a08123d300121480240801b5500088482500800bc30518dc80020852ab1000170800a08003c73815c4801e08075f5008fa0809e080120d00154c806a0801e950a7190802032c710020870e9000200080015102fb0082f401e9c80130,
  0x575aa8003c0ce7c0014409bb61b00001880b4089730010e01a30400140c299c01f20801cc9005eb880120803a2b0074a4804e7ea4d8000437722000020ca4553000004801c0800aa90653648026248f3801c604c23c042c10b984002408012b900807c800c0800265006b9480960801a2f178ab8803c0800833ad7ff080780fb4000014080178d00f6b8803a080002b0bad14800e2525680024a8b300001e09179c007c32b2b400c608002a102c4c0800e08005770070c4801833e98c004004104c003e0800607047fa880d60800829008acc80e6080626500f580807e0892ccb00009481900a58f40602080036d1e2e60801e08052c702611c8012075d00001c03a8a800060835b210003cc804a08005cb014af880221ab2cc002008757bb000074800a07533000ae0295ec0054081ca150006b4801e0800167cb08508074a730080046,
  0x23f12800102532d8004a08057b5008704807002e7ac0054080012508001f300dd35002c080103d082fac8024849bb4001e0800fef017810807808001fd01b7008324080023b3e0f1883c0080875b001ee880c008005772b7bb8805210b1bc001e080892d00334880300877f8008c442fa0003a080c0d700525c800c0a6f2c002a1c0c80003c7fa2680038098728006004acc8001025aaa80138096716d000018800808000130800139219a59005218acd4000c075b6400267f951000521337ac00ec08006df0030d480360806341002338838a08064db000e24804e08228d90001e8807c08003356b27a0800c080179f003d08808a02019c00240802aeb001d94800c08022250007448002080082109f35080be2823e400500724f4012008d35eb0000148262083598d0000f0809808008590034c081140378b800044612500002080109d0042ac80640f0fcc0006,
  0x800e87009a74806601f488006c093c6000300801a3502eb0080180c9390000608049b50028d4801a0800abd01c97080060830c290006f4804808010a501a1d4806619d9c8048437e7e00002080102516c34c80a64e35d00006066e4c0060082998f0001a480aa0800503006e5080b202676c0092169f88006c08b469100007080300448900012042dfc009664bf20000a05c28c002408023b1018a44803c080009504020c81020800493003888800c3a0650002608044a500052480dc0b9b44002608035bf0019a080460800025080003508873506ea08004cf36420080720800295050fc48036080269b02e7d0802c080b5df00ad7880641016d0003c15e088000c08000df080022d01c501000808001c9008b7080120803b230006f48046080008b03bc40807a08165bf0002a480a608013d936000080a205a4ec001e062e80002008009ef0467c0804e060acc001608002e702f8388038,
  0x1ee26c01680802309000ac4821c08009230625c4807e0802a9d00868080ca1e35ac00543667740012741ea0009608001eb059184804216383000200293b000040289980038080042d08ea08802208004490994d4809202f03000643ef058001814d9780018085d7970000d880982727e8007608000a30b7c0c803c080a5cb0091bc802008080c90001cc804eb6fd08005e02deac003e080045d12c88080f608023c90026d48076080010108fcb8802a08000b576b81c80c2080152b1e1b5080f6071ee405464926b800160804f7b0018fc80c608001fd1195e08036429b1c001a0801a21002800801c8b2c1800aa0e6f5c0004080360702a1bc809608016eb1379408020085a1ed0001008078706bd0001e0801dd713475c803a08136e50002a0801261899c004e0801db705646080140809b45003d4880160800a31003714817a12691800240668100006,
  0x800305011490800808101ab0020e080640804997000f18800c5aec400036081aa73000894801247efb0000c0800af1441b5880065db75400a21eea1800300800ffd0029b8803601fdac022a0c28e800160800bc3023f64800808006f1007a5c80ba0883e8009a049fa4000e1144e80058065388003c1bc600000204f1740066026d10019604545c030c08023590e5524821c576714003e0b8238002808003fd07426880081ef7580034082313500015080b473576800024f2b84001e0256580024080059918128080160921fc00983a8a340054086cc8f00004c80160800925006db080480800c411358408038080191b000bb0801e0802149004654805e08001fd3f25f880422112fc0006221bf8017c0803b9f0226d0804c0804b1f0006188008156bd80018080535d0269688082080011b0286148080080051134ef2c8138,
  0x2bd8c00180869a6100013480280800445013674801464313c00880f5754002a080016f2a1e30801e0808015003c3c804e0800dd300de18800e080a98b002bc4832202b6f801760830b3b0001848034082bfd3000564805c080201103aa54805220d6a800b4a0f800002c0803c6b00054880d80803bb700ab28828e0801aab217e04800a0c6b28003c280000308000ad7b1d1100060a0a1c00143795f40064080014b4b081c8026080544900126880101f8f7800240804a4101d52080120a51ec004808003b900411c803c91e684001e152f580008081c3cf0002c88052dab88400420802eb7003c00819a04ef34012608011c30021808010b53920001204d07c000c0845d390001a48012080134300420080860804be900040480c460fad4000e0880f001980800acf00a1e0818a3382440032086bdbb00012880120382f400d0085ee4003c0800119080013700fd5d001e,
  0x801a2300486c801e08059db0007f8802c50030000240802417002648800a0800463003da4803e0802e07071b7880120800f95029c0c801808133790000d4808a0801855022040805810ee10012e0812c7700149c8214045b7c00d20805a7f005bf8801a080337f007fe4802208242b7000450806e1976a400220801b5900315080180815ad500042080440570580052080759100c27c80c62007d8047c08001f70669108036083daad00004c80300800be900849480160ba8b8000208016af0e326c801008002dda1c73c803259b0f0001c01b4380056200b9c005402ea3c018c051064025e081de13000190803408eeded000048801e051f3c00425297b8000e0a8efc003a08001df0114188002080025102c8648034d77624007e0805a9500e5b0800c0801acf077b08801e08002330e20ec801208032b304dd7881b202f54c0202030a500164080187f1e18688024080000d1637808012,
  0x80015d00a9b0801801a340001a08055850349f4806c080062f674654832a0802b9900502080a62f877c002604a888001634995c00120ac458005c083b609000440801ead75e4003c2b7aec002222d8080036410b5c011608038a70095b080460800119014c9480081efb24003409399ab00003c803c0804adb0003fc806e0800829003b3880460800c7700461480300432b403420801fe114182880ec051b500004032c88004410f180003a0800883d606bc800c0802a9d0017ac800808030d7094c0c8028086916100015c82dc08001bb0a17fc800e080011500fa40803608002ef005c0c806a0800209273d80804208000b303d194807209e3df300001880aa08025ab0eb73c803008003b300e3cc800c08a14290000ac804e0800a810022d08016083b5c10005c480560469d80018080266f002b7880220c9c540056191de8005a08c0bc023e081dd5f0007c882de3a1c24001c,
  0x800029080013308af0140500800f6b060a6080060849eaf0000648022080035908af308068090c15900004080528f05d400a808a1ec9000054802a1601e800726a128c00426551d000c80c7600003a080025100f8c48068080051b03614c8358094520700000c80b0080011531283c80280800e09712fd48006080022d08003df021b11000208005db00820480642ae01c006e08006bb01392880ba080016f0e75fc80c0080015d01183c80540803a870004fc8216080018d068f2081da02c3d4002408000e3023fec805208005b30300c0803208036b90069148036c44530000aa9babc000e080027700b84080180a1a70b00001080820305f40092befe2800100800b7b389aa88042080017508002ef061b0d0062080040f00d88080340800bf5008778800c080033d5295008042080011900ff9c8006080dc6100507080b00800b030018108052d71bdc01a601d96000a038d2a00042080266902001c819e08000970abf6080a4c670b80034,
  0x1f7b40022080c51d0015d8805c080028d113630809608010c90d0144804608f05800300d9158001408056150094f080a20800fe900145480820a1ef80134080080f001f6081b408001df00b8c8800c080ce7d00456080bc13df3800b803b6880096080003d03ebbc8458b05f6400240806dcd00385480127f29b0006a093543f00000c80360814f3b0008d0804a0800709121fcc800ca866bc001e0800a610278d8806c091d50001e0862905000194802a08073610094a0803008d512b000040802a088be05000044804c05265c0030b7462c002a0805e0d0005a0800c08123bf001ed880480803c01008568807e03eea4003610000612806b080e60c8be0900000481200800db705b4ec804206be0003a20804847000494801e0800151442b80804c080013908001af01945900060801c3d00146480fe0a3be00114080090700773881ae0803085005dfc80140800e950bad4c803a08031d501d7c0801e080b8b700105c8042,
  0x8008050118f880080805c89000718803033c4a800b2bb194c000c0800ffb086664803206e34800763eeb0c001e0800371005a308032080015b078a34800408049e5006f24806c2dbe1404e606e940037e08006a104ccec813a08070f9005dd0804208022730043b4801805f324000a08002cf33919880240800bb73e52c08014101398000a0212f400020800cb300a000805a08441a3000154801e2b0d900036080143b017f4480182394bc005a08004c7050740808e080058100c33c8018083d71d00018c801408059f3009764800a08008e120da98804e08011d10055ec80b40801d6302befc8206080006b2bde7886b80801cc90ef8f8800c08000b38f616080260815cd700053c8012159610002a08467b100008c80760800b5700369080860800101080015101f1fd001201bbc0005208028810052d48050133b64001c15c00c000208107db0016c080122b0b4c007007077c0030080178d0420cc8008,
  0x8004eb002dc080380807d9f005b90800c01d578009c0800623008d80801653109c005a08035e70005a0804e08088a500ceac804a081b2110003d08070126c3001622f3c6402640801ad5014eec802a080836f0002708050080178d0166f081000801c8d17649082700551d001e8023aa000280802acd0a9650800e1f481c0022080017b6f34b0803208043ed01e7b48034080b747008f34801e2cd0a8002ac27ce40002127ab0000608016690046b48016afa6e8006c07bfc0008005b9c0001e05114c00360b47e80012080006d20b73c811211a1500096080310308589c804418861402be04ad2002040802a6b001a1882b69c3c9c00085c79f400340871d4000808003d1021a7c803cce7e5c006c287bac005ac67be0001c03d2a80002080020b016594802208bc2000f80803db5008330800a0805afb00051c802a,
  0x80087112b2b0803c405258000208000df08000e90b6175001c2028240044080cdc10003ac804ec8a7e8001e08b21c005208002872facd8802c080047f010d8080ba3ba04c02c4050eb4009a08068710032d080b616e59c003003cc8c0088186bc400aa080cff7002aa082b8777430002e0804bf1005dfc801e08009d9b48a4880180803127000888801206b8a4006c0810f5b001f2c8036083122300018080860201940046080454900739880200800c0b06777880400800d3d028ab8805a080024b08f0c480da0819cd30002c080464589ac02d80800c5b18469c8016025bd8004408d849f000050801e080445300295480720832bfd0005b0800a07c7c40018151adc00364b5100015e01d38c00de48e9d803300cb228001825cb3800040661b0001a080e6ab00028c801c8d01a400060ed618002008001df67cca8806408000291050908018,
  0x8003b30073c8802608000a31cd794801e655ab0005208009a3008ebc8068080487900131c837e081205b0034c0805e08001751715dc802a082aedd0003f0801a0800f07027ca480760800095028530800e08023a7000fec80760801df901984880148df0e00016084f5d90000cc803c08002a100a464800c04803c004a0804333044f3080b41306e8000408005570487e0801421bd68000a080226700b94c801a6f01f000340800b1b021d68804813c75800a205c93400380821a4b000d0c8360267404004e08031a9007118803a080037102aa448044698d3400700801181256854800c08069490042e4803802acdc001609eb38002a080028d00bcdc8006080002f04e43880240800c5b07b99080780e4600024006108000320803481055ba48364271ee40002080035913e7f0803a3b274c00060801a2f008a90808a0f38c4002408000e5080046902118d003695c7d8001e080006d08002bd10086d001e,
  0x81cf4b000300800611d564000e13d52800582c7a98002608005d500f26c81c20cabe802460d9acc006a0856a9d0001f88018080058f00625880240801d870d9c80807e20ce740026035e88006c08010f135f2a080460803f40180080118d041a24808c11264c003a0802351000a98806c5442f0004808000a701fce0803208085630037548078080052f0113d4810608010bb03a68081bc054a98001414926000247e6538001c08021af09252080200811e730010a08006080034700ee84800c0800f9500b4a4801c08002d72bd70c80d22d05a0005008049e700118080120800cb583b0dc80843044cc0034097cbc300000c802002617c0004aa730c000e07ad08003c29a6b002d0080021d2e4090821c0205e8006c08026c907fb20800a080388f007314805a088befb00007880328aa4e4000a080fccd0001e0802a080391d00aecc80660800cbb0114008024,
  0x89ee00120080bd670013e081b0080038f03f840816801c6b000cc080006b080037307de99002604ad4c01e008437b10000f480d808113cf000f74831263dd1800580277c8001a0803c85058eec804808001eb32116c800a0802905005550805008002b308004e1012431002a08002410f0cdc804c06e31c002008013eb00878c804008006bb54510c803603c798000c0800107080019901662100141e1b08000a20d03c004408e13c00703f64d400620853df7000278809a01b53400aa1c68100154080952d0099788476080043f08c07480f60829ed5000370811a0803ba7002a148016051c9000a401daf800ca6decb4001247085000240802e6f02b5a880720800c83002b7480020800bfb002620803a0813d2f000114806055b89400929bd2c8005a2332b400342b590c001e08004a905c73080060803c970015b480b008009490078a4803077281c002408004d51a88f4802e,
  0x80655f000820800c0e52f8006623271400d20800bc311eaa885a649415c021a099e8800861abdfc004608001854bb580800607226400aa5bdaa00010094b00001234f23c005051323c00280a6974006c0804bdf0077c4800c03003c0002080004f78d9288004080041b0800577006ab100482d23a0003e08000830ad99c801208003fb1e67c08040080661d0008408008080056504201080283bf22000b6080164f009094801208cb70000a0641c400c608008f901617080980803ec9000b80828831ef700360083caf90000d0803a080075500fb1c8014c408ac004e053278001c0591c00042080042dd3c28481b20800d6900279880c0088a607000028804007ba3800140805215000d108006070bac008e0800b2d552a688042080038b36803480600214740044080050303637c800a0800a61002ef8800808001af01a5188046080023b06a5548096,
  0x800025080003d0b202100960800eb100146481ec080b08d00332481b60800241078870806e0c925c0018081122100043c804208005cf0033e080184021f0001208013490c93bc80240804aed001d6c80f408603400201ad71c00d20800e7d001bb8801e08023dd0051bc80762d9270001a0802e01060e4480ea066b3800160828f310002ac807ed300e000200802bbd012d6080240859a8b00021881e60b6b7c0006080012504b280809470c66800203a9d780016036954001a08005112277888016080353b000654800c080189d0190d48044d89fdc002808001cf039fe480c608006c55124f0867e027c54002a0801aff0ff0c08020b22880000a660b4c003806881c008e088c4df000060801e08003f5080069d00530500444175bc0072080006b12d5e880640266d000445ef1180060080089f0174388016027d4400080800277077ad4804c0800e872e272c80060387480014,
  0x35d594003004302c0024082cb97000054800c081b92b0014648068081911100020c80180800c73900cc4802808035dd015654800608019b50d77608018058590006008005576dfef080140800f4f080e18801c080011b072db0804208019ab00858c804a080006b04572880340378900036af15ec01dc082380f00019480640800fa34213d4803608030a90023588002057bd4000a0800e09063f608062901ea40088080020b02748c800e08800db0000d08078080061732a5c080d60d2bdc015c080169f02f3dc80023a6dc8008404f21000880801b370102c081d43293e800367a322c0336080065b0561c08026c02a640010080004704773c802a080135d0249008008094ded1000010801e080228701826c802a7c42a0001c080013d00bef880d208002e796e28c807a1c9b70003c964d0800042a4b9000140801d8900b4b8805a47b514000a08003f5595e6080bc58e8180184,
  0xde94800541172d000544d0ec800080800f5b015388807808001a50dd888801e0841d5300008c806c0806c5f007bbc8066859648001e9ef5ac000c0806b93001394802e0806da500eb6880684bd898008e080aa6b000c0c807e080001f08000292d22b101344131c80162c174d402d6d5eee801180a03f8003c09a1100042080258d0017f48012083391d000108801409ff8000880810b89001710803e4439b40004080009506524480381dcbe40072050f08005e08937c007e080650b0002a0801e22d25c014a0ea270006c021168001a34b94c0028080051b45995480021249900046120534003e1232380024086964d0002208018089843d000070803008033a300145083780806bef0009e080a2033e140046080f79d000a50804a0c3588300000482b80800b65b46cd482fa55e1d800100813027000498805a3733ec0024,
  0x2d47240022cb6be000801343e0008a029d1c00520800133013c68804a080364d002aac80760801ead00f1f880480800305821e988056575bac00520501a8004808009a30079c8800e28aa04006408008ad002d0c80365d08580024088c6330000608096080045d014c7c800e71e35801f0a68048006e080267b006b2c8406368cd0001e03a31400240306b4012808008712cef348028080183b1b90548080080193300764c800c43afbc00180199fc004c07911c00aa1943080118080006108002512e1d7900680bf61800120800cb5117adc802a080039700c400800a08003a10ccd5c803008024dd01982480a88ee5f4008602c7b001f00800aed0069f081ec0876f0f000048805c16dcc00030093f6570000208028080017b0f56d080a8318e4000c21ac9ec002e0fdb60000e5c6c8400ee05e48800aa0804faf0010ac817e,
  0x801fd30d3838803c0f037000b4040f88002a04e644017208003f50f255080fc0887209000048806e080078d014f0c80180800f17001334800c080006b08001a50a3a0d000a08111ad0001e0802a034b54004437bcd401080800f95002f54803c03ae2c0004080070900b58c802a080690b0014a080126bd77400b625ee5000c00c8390033c285cf80058277908003608159b30006e4801208005c901f06880e606d3e40046080134503a200835003e6e00078c372d0002810f6e0003255595c000cd4fe7c00820808e0001808007db081cf0800ec3cb24000a080296906b040802a08019510bcafc811c08f54c005e03e298002403b8b0006c0800e2f009d98802608010390088f484263ad8c0003c080015108002a1040299001008005d13e51b8800c147b70001809f5a00024080772d000258800c02d60000a80800611004a108026,
  0xbffc80114080015b08002590628c1013e038924000a08008ad018a5080660801ae31a0d3c805a0800f0d0099f08042379164001e088950003636f2940006080025f007b48802a0810a83002a84804201abe00036080172700402c800c080017501775480240803701001fa4811a5b326000507b6e80001608006cd024b7c80966a4a480338b483d801862fc60c00de0199100018043cc0001e0804c150414ac801008002a1b8761c80300283a4004a0805e2102b8b08034080036d00e4a880ec08012bf0165d081fe08000ef01e0648058080039701077c8036080047f010cf88006080321d00336c80060800853063000803209908c003adb09a8007808b38e50000a8808a022164006608001cf0ee608801e09cb3a100000c80320802077002de8800c02dda000a01a1720036620e9a400daaeb42000ba0803325002c8c8060080881b00254c803c30754c0006,
  0x8e2b340020c58f1c00a808181f1000134842006e6b40028080a2a900a0d4807a350c000034494a480006080377500df44800e080493d00abd0801208514930000648036080224f0293e0808a0800e1d00725c8016ca1b200096381edc00420804dfb000a508048351ea0009c08a201f000048800c080135706c93080c2080035901ccc4800a08006bb07dce8807e06b01c0036089ea290000908014019f48009401b5400024080009508000e304258900840803995050eb08018081cc000300800709196f2080743221a80016080884300765c8030525bc4003806416c0060080033d03db1c801ebeaf0003c008000d301978083ba09fc7400641e49ec000e08055b700ad78800601aa64003008599690000a48010080c719004494800e0b1680007608020290007bc80303a614c0048297bc4003c208b5400184dc79c00300800a6700717c801a,
  0x80914f00d47c80c23620f0001208001b10b9bf4808a06b3180054339cb000660800d870015ac804608004690055988006180eac002c08009a31ac9b480b42c65fc00d81cfb4c003408006fb11c424802008c92e700007c801008216ef0000b4804a08005d510d840800a088fadd0001148030081c645000f84805c089eb4001c0801db700a6ec802a080035b043c08827e0ebf8401de0802263001d10830206a6e4008a486608007c08001bb032940801a084086100023c800a080076100a9c88066084e47300003c801e050af0005c0805579003878806a0800269109d7c80542bda24001208012310d4238802a0492fc001a0651500010080016708002f90284d1001803d5c0001a082d4c30000a480041067dc00181e46740074084d4f7000044800a0803b03001db8810a0815bb1000614837e080d5df000358801003481800600801105014f2880120806011015ccc800c045bdc000c,
  0x597e3c00a0080392500378c80120800d8703c540800610d364006e07b9b80012071434012c080442900340480a208005510777e880600759680264080358d009ad0847a97e2d400104caa9c00240822a05000bf480663df038000658f3440074637754003608001d3016c18800608005db2337f4804c08008c37350b480180800e210023f4801209c5d0001e08036af02496c802a0800bf510da00801804ed50001808003010269a0804209e683900000c8024123d8c007208000c70763b0800c08027b9007968802a08045f5019a7c800217af80001c02ac1800660800a39002ab480d208011ab15cdf88008072aa80076080002f080026b2637fd0138080132d0010d48096046a400026152f0c0036aed01800ae08e96c00344e9d14011c366aac0394386814001e67ced8003e080468100160c803c0820e61000ecc80e40801a7d003a84810c,
  0x801f7500d700819c0800b110b4ee8808c7ce0b001c0086638b0000f0828a080153d003124802a0868a5f0000988064082421d0003008020080010f01624080be08a5c1d000024815234fa20006c0800851003778800a0873f3d00003c80080f70f401966391c8001a08473e9000064800c08002870d5d348028083953b00039c80300800b930358a4813816e92400021f4a5800361e0b44000408001a30100ec8048024d1400c208092d7008180805408322a500026881320c9323d000004834c0805563002d0c836e08003470b540080ae350c9c005e08005650087d880140802dc5049cc0804c08010910de1f880082e8f2800520804831002f34801808957400de649b780012080040f0acdf4802008002831933f4805226bc8000c608c58c002049360400160800e5900310880603ef6e8011ca6d8700094080285b007d58801408005990a8ec0800c01a40800220800e7d5e2c248020,
  0xd6d4c004e08009fd0059108030cb01f002de9abbb403a8226f7c0004080074f05b0bc800c09e475100000c80080802ecd078b14802807b7bc004873dd3c00320373d0002809126000060812bad00012c8012080204d00387080480d1a60005008007510097408028080006d101c10803208024d7012c14803a0800503b0fe6880140f8150001ea1e40c004c080109d027b04804e080003d080004907380100440ce518001627909c003c066084006207f85000a808022310050c082688831700438080003b17c880816208451790002c48138080298301550480e02d2ad40078097decb00001c80600c5fbc0012083a0fd00044880185b3be800301e90880018288e180010080025900b0b8800c0801fd301fd40801e0c228c001e0815c4100208880606483d8005631421c004c0801df5000a8c800208015bb26554080f00812cf7000b608030,
  0x8004270166c88018080002908000c50fe4d900f222a3b4000a3c00c0005408052730058f8803608004cf00b13c802a0801c4b0059b8809c01f8600086080137b00c6ec80040806faf0087e4802403114c0008080036d0d2fc48012080031d2fdaf0807c08005ab00f37880142953d0002e06408c0012050a3000aa9875fc00480800e5d003f34800a08018c7001068806c081432900042082d07ba800042603bc7c013e0807ce500c1c8802408010a50011708014080049d07b2088042082640b0000dc80340805a7f01866c802618c770004808012af0e6900806c08000df080044f02253900220acd78100000c80322d6f800018083150000c14b478009a0801ead03162c801e40e948004418b0c000280801a3522d0108032080094900188c8024085a8230000a48042cf7340000a1624a4003c08003730080f4804403074c0156080010d3bda008240109780004e093b1b100001c807c,
  0x802a730010448030c0cad4005a02fe3800480800287081f78803c08002ef05db70806c08037f70004f880084cea780004081533b002a60805002240001ea080c77500107481be034670017a42febc00240ee6cc007e0800175019d488004082c8730000908060846750000e094e7c300001c80109a16040098461b04001008023830fb8bc80360804cf100a8a88006cf7224006658c6e000c6afea4403f6080011908001df118a5900b4038a0000260740cc0004080010101b38480a80800df300312c80269106900072093ccf100001c8028080130d001d1c804441a48400240fcd4c0006057200001807afb000341aaa68001e080189d20f79c8098080de0b001534802a082220b000c8880360924c6300001c807e080c81100214082340800d131f7518814408081430003508288080eb85000140826ad9942c00061bc4a0001c0801a8901d8988060,
  0x800f4f04c920806c0800b03001f388044080003d0800061051a410018084ec1f0000708010579270005c0803445000e18804203fd1c00060810aa500021880940927000032084ad2f00032c80c408002771fba14801a0800655009ee08040080f69700036081260f8d9c0084084b1490000cc809003a34402ae09d130012601beec004603f5580086345d0c00420800a97627418801608002f910d934802008468a10000f480060800fa1021650801808005cb5e92808042080335f000f1c80ac080df33004b3c80441e803c02c80800097026214c06608032b30014408044045038001605118c00d408040a3008be4818a080353b0043b0803608000610361ec800c27816c000e06f29000ac02947801380800b7b0bf3b881dc08646e10001d0812c1e41a80004080f1ed0010b0806c08032ad00cfa8803e22274c003023521c003c080034700580c8048051f44001008010910f8c348024,
  0x8005e71e62b8803e36ab8c001e082b93900014080be084a62f00003c8122080006508cf00801e01d9d400c008008db002b6c819201c0a00040080422903e9a0802a02d7bc00020d9298009608025cd007c7c80c608002cf0efbf0833c08000c102c4088004d497f0007e39b4b4001808005b300450c8098bc404c00463b0c880042abd2cc002a080015d8fe0b0800c08425170000d8800e08052c3003fec802a02ba480180080b3e10066e880c608050b700041c800ac1012801500864199000108801a08c724100001c800408005c903e2d4802a0800607009498805058a408009008000896773088024080009508005990390d100ac19acb80012080976f0048e48032049b1000ca0c8afc0020080427d000bbc80c607ac5000840289b80018086458002e080010d0ae51c80960809acf001b9080600802519000a5080b40888f49000078802c919690001008002830334508018,
  0x809e6f007b4880620808c9f000a6c803c093e8c001e0802c2f006ee08024050b78001c0800823022da0808008014710028a0804830cbf000120802cdb0092a480160807cf7000240808418aea80068080a8e5006de880ac0c549001b2080ac6100334c81020800c11035f1880d00800133b1d938800203973400520a4ee0005008009430047c0801e886fdc002805796c005652a878006401e3c000d4ace6e8002849efd8045c293c70001808002933fb22080240f9dc800060801a1105fa848006274980002c0a31bbd0000088024080044500f820806601fde4000c080fc970033bc801e0801d390478c0803608007b5044bfc803408e5b9500003c8072080015d08002cf030f79001e480edc018008002d7105aec812c1c21740036080649f00c228802603c35c00ea0800e9b0026f880100803635029dd880020819e890000a48052080125f002e20802408131530015188030,
  0x803c5b03da9c800c02c1ec001e08247f1000148803a080c509001a948044080483d00fc9480120a31161000008800a8c88e40038269ad400280af68c01b2082093f000170808e0ef13c002a303660001495bb380016083a357000084801a080160f004c1880ca6bace400f8605e3c003c7812ac009653101000ca2792ac00502cc15c008a4c79f80022080027702d864822e0940815000018803208650bf0001b480100e9e8c0002080085900e3808072208b1c003c08023ad00122c80221bd260000208005c91642fc800a080012503cca880680262d8016609ecc0500000c81ec080d5230014c4800e1ee578005a235484000c8d78f400342dc984000c037944002c81540400905b1d9400c408015f701b534830208016d90019d880101518a80080a25e48000607de3c000c8b34540046,
  0x8000ad474c00801403ad08002429deb000180261e000100801933004d4080380802969007d50803a08023ef0487148032080036d0121a880480801a03001fb8808201f7340008080042504eaf4800408007db001efc80020800f7f002e48806008075b901a068811a082172100007480340808e1f001b3c80ec35b75400ee087ec3b000108819e14e5b4011608025ab079c7083281bee8000d8080d18700063080e4080d2c7004428802008fa8cd00003880541533a0001e03949c001e161878002a085655d0002e4800c4538e4003a071ef8018613059c0062080a351006038803c080004f0c84808006042b1400360b339350000088016481d7c000c080014b0142d4801e0807d5300bcb8808051a2e8004e0802fcf03f40c802a0c8e88003008022b70017a8803c0800ae70118c080ca0814e430000b482a008069e500f14482dc080af990025d480626ab370003c0890cf7000088801e,
  0x140a1400be08003e57fff0880140fd750007c1ac538002637f82c003a0803d3f001608805c080b28100b7e0805a019b4c002e21bf700002080058f012e44800a08020650037c880026c9d1c004608030fd06850882240861a003a262dd2401ce0803929000400801e0c20840024088003b00003480160831b6b0006908030345090014a08019a906b85c801408004ff01289cc0223934500032080248503096480300c4c0c002a080b2f9003038800c1ea0c00046080092f3f929480060805e13000ca880260804d0f00839c8022080024b080a7880028b1cb4001c5e9af400600800ce30f57cc802a019758005c081886b0000d0800c3b5528003a0815b410000cc80d2082f41700012082c4180000da076e880ea01cfbc00180800abd93558c8194081f1450000bc8016325f800104080143b03d988831633270c0026080025f048a00803aa6f91400c6,
  0x8005d500c408807e11814c003208064f10077c880220814ecf00252c802c080a7bf002384800c080011b08002a5016a3d0022080aae9000390801e08006df02a654805408010b10d8ec4809c08022030095f4812208005e70164b081b4167fb801be01b81402260801271005be0800e04712c001e9ab298006a0864fc005002b4bc003c02f314000402172c00188066ac00ae0800bcf01e8b880960802419006b04800c48395400e608100c300030881906fec28027c0800d4f0745e0800228b074006ac72168000208001f30800293021cdd001e0809f610002a880700800bfb005bf880b0083295f000298804004d3580458cfde9800240809c11000410800a081e9110001a4800c0813643000174806203a520000c0807079006028803002c7b8000a08027e3000a1480140800a310017fc8034b43024004208033a3003000813808014e3074130800e080e58b005ca4803a08120770003008206,
  0x2b95e800160801ec502dce4801e0803e29019c8080500801e0718dee080dc08023dd07d3e8801222488c00500801ecb0056d480600deafc00303614e400be159fd801043079c0001e0812d2d003ea4874a7656d000340c7e48001209762e700000c801e08007c9016038800208026ad006f04805e2f7708005423cdc0002008003d716e680802a0806343000914801008102f50057fc8024065f34000e01a5a80022088fa3b000024800c19c8e4006e080094d00ad308060080a7650004108004080024b0136688012090b7c00420800061080036d13ef0100980382700064080042d7d8bd8800e0801feb00533c807e08004fd024c70805a0800e1d007cc4800a080023300949880440801949001960811a080015105f92480d21cce380220080062f0388f88290097b58024c1c5af00006080428301795480a608000c10156a880b60803a1f01c8ac80940800133080031303f1ed000e0800dd30441c88040,
  0x1bdfbc00200800b6f168424801c0805671001b84801808012bf00bd54808013bb2c003c0d602400160800e4b0dd520806c030b88004a08bb9a300001c808a04f0a00058080029500cd50802c08008e107e63880960800c2f00eec483582fc5ec000c69ab9c0026091618001c3883e000180800509004890809e3b8b5c02ce153e58001a080025700991481d22dca800054080a7ed0003d8803c080007108002f90eefe1008607357c004608002b308003b900b089002c022c70008808a599b000060801408002c5ccde08800614665c001c40bb340042080a58b000cf0807e0803fcd000bac8030080008b0b073c803008010fd009d44805008044fb0003d480721005500132082302900008c857608005db2cdce0803c08027b905e14880b804930800ce080041b04fb3480c41f34dc0026056668002e0800e5d019fbc801e0800869270210802408a5b800c60cb874001a,
  0x96bf94015e08023d50055e882860803805000c0c819e45e2b000500802acd0009d080240820c4b000838804c1f52700012,
]

theorem S0 : RSFrame.seg 52065069000000 52065069997486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150045100045050410505104405114141141014014154411004501451104541101410005144100500101014044401544510004114140045514004140140105015454114001540114451140450504501111554514004114101104555554014414144105105010554054051004105445504504504114554014500544010555114511105514455554504505515515154555555555555145510555555555555555545515555555551515555555514555155554555555555515555515155555555555515555554555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065068991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52065069000000 52065070000000 52065069997486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150045100045050410505104405114141141014014154411004501451104541101410005144100500101014044401544510004114140045514004140140105015454114001540114451140450504501111554514004114101104555554014414144105105010554054051004105445504504504114554014500544010555114511105514455554504505515515154555555555555145510555555555555555545515555555551515555555514555155554555555555515555515155555555555515555554555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065069 * 1000000 ≤ n → n < 52065070 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065069000000 52065068991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065069 <= b) (hhi : b < 52065070) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065069 52065070 RSData.cov b hb hlo hhi
