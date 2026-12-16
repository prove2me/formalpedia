-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065080
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:37.777004+00:00
-- url     : https://prove2.me/submissions/b601cab0-d6df-4215-8f86-2592c6b929d2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065080. Every even n in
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
  0x8182890000d880440800a63004570807e08051f5000d4c808e08056f300160880480801ad50314288066080049d018edc804208005cf015888804a0ea6bc004208007270350c0803008025f7000fe080227e62ac005a4f95a8000808962c3000028805a5878ac003a09fdb001a408004cd0d3398800c080016f03057080d405ded800a639351c066c0302f4013e02cbc80008080b683000ce8800a08000c5020b8c8002080c23f001220805a0834c7300006480a2080c347000158800c02c0900010100000d08000893d1c11402c01cb98000608c040d00001480542cc29c000608104290004d8804e082c02700005c8034080044f00e394802036a37c0006083c90d000058808408052ff000dc080280800f3112d3b08008080055d02eb2080060822f5d0004ac805819fbb4003208018d100284080527aceec001a01a608000409dfe0001e08400e10000e4802608007bb0164d8804e1b664c1622,
  0x8000c5080015b036d8101c4451838026408000b5065cb0803c08060df019fa8804e080a021000b2480346e79e4003808045490004c4802840716c00481b219c0186080022d01cf088084080049300cc3081fa16b3f4001613b6f0003008006c5005190806808004fd04300080060800c6d002774801208005270051d08052054bdc001e1846b0000c080751f0016388008080024b0635d8801213caec0096121708005a55aa2c0010088f149000054818c080314b000c6c80f81ba04c022608359890000908014027b18001808057d3008f38802e08687b50000248084080860f002cc4801e08002ef005e38803e0565b4003c080631d005a048060c3c8d400b40800509007f5484da0568d8001808536e1000148800a04308c005a1c08f0001e0801b470f6564806007d49c000804b8e4000657f1a8000a086fa370000548054117804004208001eb060be880f0,
  0x80143b014d3080369bd7a4002a6126f000e696a384004e019aa800461d9904036001c7c400ba3dc878002408001b7024a80800e0d7204001611ed88001419bd1000120888ac50000ec80488cb8ec00dcdaabc4023c3b8c640052033b280006092684b00003c80020800d3f2d7a78802a19379c0022080159103ac2080aa54d66c008e080062b17ead08002116434001e27239003cc0811aef000308807e08201950000dc813e08002b3069b20814208014e7007a1c80120800d690020b8803c08000a701650080023968a4007228d008001c0803581001da080300803cf1002580806c0801e6d00c8e880ce080d03d005b2480040804c6700705c82f0080014b31117c8016080a7570003188030080598002676445c001008049190015fc80360aeb40016208101f500144c8026083d90d0000508094080bb61000228803208016690050d48052,
  0x2b41d8032606500c0006080166f001930803a2a974400060800191013b90801a516c0400300800265561f2c803c051d54003acd9290004403ccc80042080336b03305c809c06b774002a0e5018006408008ad0074d0800c907f38005401cdd0002a18978c001e21d680003e156dfc023808001510800359012c3d01440deb4c00361a3d600020080349d0033e0809403d4b8000203828400720eba30001008148c3000a5080ae08004ff05af5480e608027c1006028806001ddf8000a088779300003c82104436f4017408000c75c5e54800e0802a5502d170803c0804c0d00b0088046080164f00419480260800ab500f340815c9b9d08007808043bd001798815c087303d00002080c408000c7080020b072bb90050080060d3169a88004023c70002a08000ad080014b06ef65006e312e0000e41073a800040c11d000bc08000df080015b212c090004,
  0x6d16ec00540a9bc400480b093c0012080033b0938e0801815a3f000ac2cd5e800180b0aa8002c080be250004d0806c04a12800ac0801e01002ca0802a083baaf0000fc80500b1f0400d62c70c001eed492f402a018bdc4040ed15568000a08058150056dc80b44cd1840044019bf400460804297045b28801408003f1930c10801c0800b030040c8802a03e01c001408021c1001a2c802a0264e8006c08000ad11891080520801bd70085bc80060800463b24340803e0802a4f00251c801608004bd30da58802a080300100144c8006082f27b00007880440803b230004d08052330e64006208025f90061e880040753c0006208043930007e4803a0804bd90027488006026f4c00cc0800115080044f011b15001411e7ec00640807a5900213c8306d8a5d80140082965f000658818c080103f04c6f080707a3af00086080af6d000d4c803a01bf9000b4,
  0xd2fe6000220f7c8c00500800cbb01433c8054080f5f90011a4804c0802b7b006a5c805a183e88002c08005d10d1ed080ae2597140048d359f4008a080085d005bf08012050b0400e8080538f014d9c806208001010800517012779001e45c2d4008a1749c8006a71dc9c001e0804e79023ec880ce080254300229c801e080041b529b8080a2080f2b1001c9c82043199b4053415f7ac00ae7a7fd000183883400018080a4d50003508010071670000c01b918002a1b01bc000808026590018ec805e0804e9100049880300803b59020b6880b00e0188000408018ad002250800608020c50e72c4801e0805f990003a8806008019510e284880060840cd300003c803c0800d690f6c0c80620804d0f00256081240801e4d0011588188080069d273d8882803e3148031203146400fc0801777041d0c80cc3b3d6c003206035000106047d00036ccf12c0014,
  0x2cae88001808013af003918800e898124003008022b700c9f480520805705003fd8801a08018c70030c4800a08003010066f0800e080a49b00280c804608003734e0af8800c0800805016dd08006080bf3300029480c61a8ae8001e08015830031d4800cb43ffc000c08829690000e480260802e97002f80801c080097784d3388060651d38000608005154f1ab48098080013300ef6c803408202070002c481024ecde0010e08001751b2acc83624f340001ae080078d01fc44800e083602300081880827ee81400600671ac02dc080efb300288c803208886070001188082089b8eb00003c8026080043f4f4618802a08001f30341fc801e080234501e3e880122c1c7c00340802813001af4800209ee0170000088030021a480004080055709801080b40802359004c98800628134c0050080080524d5c4801208008592d18e880100446b8001a0800f310c99dc80520db8a000081531f0001822b3a00060,
  0x8023f309dc54801e0800125080029300cd11002e08006f1040674807408917d700001c80600802a9d0005b480c60801087002060805a0803ee70006c4800655cf6000303593c0001008004e10cd4a080422b143c0108080a81d000984807a7047e8013814a30801d408006df02fa8082740800aed00fa6882702a6f7800560840297000284808e064b900012080065b068d84800608155b1000e40801e08001cd0302c480148b0acc001c0eda74004eae3a0800305ca3a800540801247003d8080b0080f697004fa08006b0b2a40012091bb0001c080011b01ed9880183795a8001401cea000360800d0f5ed984800403783c00bc80d1e400de02705802462cb594056a080025f130bc880de0875cc500002c8058080007f1c20b4802661d92000460802e6f01c89c801e0801d9f000fa880240801d7b04d8b0803201c054002208bb259000018802408076df0080a0803c,
  0x7ca9c041e03bd18027c080262903fed0806608001f30c68dc808a080040700a2308018820f8000180800cc700aa10802c08091bd0001e8801e95dfc4006c1010e4003a080055d11cd90801e2709b40056082920100012880640b06400030080077918c4e08014d866080048093728004008174a10000d881381c522800540214b00038080018d3acfa0801e080021d0308cc801e137018000c0c6c70001003e550001a082affb00029c801c633114012e99882801fc08000890800175094d110002059b6c00421800007080009d2478b902a6080061f02fb7c828c02ccf401c27d6f40004827639000425f7e4c0036089dc0008008000a70238c080460263f4001e80752800022752b40030080008303d34c80300801d4b0054a4800a080007134f5608002081da1700008c801208023c9004f18809a0ae444004208006c508c1c0804a,
  0x800f43001358803ad8831c002c088bc0100013480060801517000cd08046080062b0718a4803e080abf5000728821a08004c1112efc81d496c6240072080439301cc6880120805381011e2c8050080178d02542c80304cdf6c0040080a44d006f248002058a60001808004bd01a650803c08010af1a6b888004083c1ff000330801e080130d35816480200804b77000634804c08003290d3b6c80860800b6f0020f081fe20659c03c408ae3bf000054802c47fce40028080003b0df1ac8014124bf4007608010390040b0803e2705bc01a2080009706a9508066030a8c00260800869001b0880c00536a8000c088e26b0000208046023a6c007424070c00a010b7ec00140800833d8d66480523991e0001408004090154a8806c041aa000940f77b8005a0877f3f00002480380a3e340036823f880006080266500076480580845c9100008480c808004ff2e4c248046081eb750003308026,
  0x8017b30035e4800a0380d00026830324004808001e702abb480422aa93000ca08006fd0033cc809608006d9088ef08188174040000c09c3c800463c39cc0008502bc4004848e8b40036080293f047c508040082f9030009f0804408001f7130718800a022e0c010e02b0980020021358000c01b500000402881800d408010030034d0803a0fd794009004ac1c00f24792b8054c0805d47001540811a0800425008b048006080266f00d300807c10f5a8016a079474017808000f1055d34809808166bd002be480109d878c003608001e7263e38801a3ebf54000a080184d0027c0800c0801cb5009c18800e0800a1fcbaa7c804c080d171000384800e1769780010cb8ab8004e14610c01400801e0b0208e4800a080116f0322988006090b7c0036080033b060ab0800c019de801202c90b8037a0816ec100043480ae,
  0x8511930001b0807e080480702a3b4838602363804a8080033b08003e501c5d9000808007613a74e88006026d74000a052068001e85359c006e0800dc93030b08046085d1ff0001bc801e080238f0031c8814c922070003691e454003a08002330ebad08020038e1000460a4b4400180fd35c000203ddb0000a08005112327c4804a0805ffb029ed880100800377018a38805c080112d007b1080120801223000d34801808635b900005c8004caed44001e0800355013e7880a2091ff1d00003c805a09df800228085cf69000210816e1aec14039008018430025bc816808048f70006cc8026080169f0029488006080a4270006c4800408002e3006f84802c277b5c006a0409c8000e0802485002fa4801208006f7053278800c086f8000120b8aec001e08017cb013420805a0b03ec005208009f52a3c18806211308c001208019b11e8da0802aceebf4000c080f7bb0061548078,
  0x49eff400220802cb70007988048053ef800120812efb00192c800208052e500f3208022080982f006bdc802608017e1008ab0802a08001f30074b4807e080062314fc808070091da00042023934009c0801d23011acc80aec6c2b8002c0815c1f000130802e09324db00000c804a28454000dc04a95802b41881a005a4495a68002c08002410e1b80802408000290fcce8801e0801a0309a42480ac0816bd300111c800c1fb5dc000274cc98001257ea940010080092b7e845480900800277005e1480123ab60000082efed0006012ed10001e4babbc00580ed4d40008080313901327c8012056d70006a081d42b0004d4803208693490001d880180801d35127bc8803c7938100022080010100e0048006d9e5a0007a080006b0878d4801e3c8ed001020800e7d2f8a74803413a84400480b2f44003208166550003b0802e3b0e140042,
  0x1df340002080071301b4e8803c0800d2b00ba7080b2019f4405a89e4a6c000a0800449011d78802ca07750003c0aa49c900000880121e71cc0034081e7c0086080100f0062e08042241bc40076080b71300039080aa0800d0f002ca481181d78040030080230300918c8012080008b14c598801e08048010006fc80e00802597000704822e08001eb05cd50800a33165c00023a8268002a74360c01fc088930300009c8012421d28003e080e5a3002b7c803a080247d01312880180803a030495d880248f2320008a3b39c400c00800923542ff480aa08003d106cc28802a45fe2400c608007370276c8828003df680002080dab300047c80de0811f8d000418804c080a3870012c0800c08dac800264ffa9c003a08001391834f882b40800a751fbd00819c677b38001e1a4f6c00380800355009f5c8010080224b01a94c8008080dea1002f84802e0844d25000150801a,
  0x3c2f402ae080144d2be2188054080ffef005ea080180951e170000108076197ae4000808024a1056d7c802e3d2c48001802959800420dbc9c0036080012508001371627f9004a7c30f4011e39c7c800d4083c0b5000140800c08007f78c3ab8801e094d72700003480640d5e04001a09acf00070080280307b1b0800808004a31e6700804008000ef5e758080021aab3c00be0800dfd160b008032080046300590c8130082c20f00078c84ec084415f000054802c0afc84003441f394000608000890227b880c603fc6c0050080085311853481780803bb903c06c80b47941e400d808469e500003c800808002a59d1a8c80220eae10001ac84464000c080018d054efc800c09b504004e08681a1000050806608005030106c4803a080c691000e108062053fec015022d75c004c095de400480803b5f03720c80240801b4700140480060800d8b0045f08008080d387000620800a,
  0x80067f248cb0802e08000b506cf54808c142a2c02f808025f708bbcc80601f52f40018080341b0008f4805408417ef0001148032418e7000e8b71020005a0235bc00260801f850f45e0808a0305d4006c08002e30b884c818cda79ac005e08016e507ea20805c0800373080ea8808e080cf6d00033c823610b4a000b8080038b1f2ff0802646f294004601a6580018026dd80008080095921083883c603462400102489f400326045b8004008038c90028988084080006bd1fc408018093450003808010930019a0800a1b2f4c001ecf6cf0028a414c2c005e206d0000260800e2105374480120705d000780bfae0005e0952ec0006193278006e080083fd39ab480d6080041b0066f081aa08016e101ad24801408002a108005ad0086ed008e0802f7d02ea88805c0800409011b00807e095e34004e05d8d8002e01fadc0054,
  0x8011ef007e54800e08004c102ce6080d046d2800006080d09900066c802c0800c070559cc804c1b1614001e053238005408012df042c608348080010f0d6d708014751bb8002a020c0c003c0800df30200cc8010080006b0fefc4802c0805273029a3480820802aeb0136e0817c0cf178019008190090000a8801a08002c534e374803c208924005808078a1000d8c8114079614004a0551b00054059d980016384f84004a0800b2d0014a880348afde0036802c350003008000950e0830805a05d05c000c0802807046bec80121f1080004e1a08cc0016091fc8005420feb000e40a5c4800c008000c59c8c28804e05483402820801247051288808c08ad96f0000b080242159a800340800295849060805c01b6580006080283d00a0dc800c0527d400de924218004608009ef13709480301a330400bc080244d0b7a34802a,
  0x500300030088e6b7000050802289f6dc001a09614e30000288028159f780048b5bd0801fa09ee54000c080101f0343b481540802ea3004e0c81f813d0c4001a08023c502ddc0807601a8d400740659a4001c29a5c4047c080001f17569c80480819b170001fc801e0801b7f01007080060295840018080049d03fb3c806008008f90194a480700807f6d003da48054490ca40036080115f01d2808126081fe4700009c802453471400320b6448d000008805a081ba400463c6558007e104f340024a5acbc005a019b90004a11ec64007c08265af000b4c81104b817402aa995a30001a080501d002c6c800625edf00040964890000c0b69b800540c4350000e080052908005db003de5008e02e42800aa8f1524028201a0c00052045a14001e08031f700c2a080905badc00104080392f006db8817e,
  0x800af3027b4883f608098cf00097c80602831cc002e080149f03cb4080540801c13053f58802c01aec000340870b77000078800c47ea400030080201b008ca0801208355c00cc14ada4002a080026b0b2950801e0807bb30011348024acb4bc0014279f5c001c080130d06fdbc804a044d8800240800241006eb0802a080d67b0026d4813608007cf027510803691793400263998f80042089efc000c0800cfb00355c8016047610005a35fb2c006c0800bfb318864808a08001010a395080145cdda800fa8aafbc009c080009508002570da9ad000e080090509ea40807c9646f800c08d3318049a0806193009b6c800a08002832ed40080505567e00076083bae90000b4800c2228f4001e0825295000060809e080876b001e64801e022768008e08026b307f5b48008080094dda023c8030100005908000bf041625000c5ff794002acbf41000ca1b7ddc0026,
  0x8080cb01647c800c081550300042c801a310ee00018080020901901080424d495c003c09b6fc002a1cc82000481c75d0003c080dcb7005f188052080090701023c80e09b3c6c004801b22400280809d01001554806811825c006a0800c0b034e90821e080016f02f3a480340800599bef0d48026037fc0000a0802969004fa48056080546b01c000804c080116900da2881f40806d3f003080825621aa4c01fe35c0b80008466838003c084c59700005080ac0802ba9029e988012080026b00db24803c080269f001f2c80f0080645d0003848002144428004e4ea71400360335f00018022940001608002b354ebec8002d579300060818bd0000a08086d700069c800208005cf00be28804e0d7a94004205cc08004039e32800c05436480194023ed00022080165513938c801e01ab50002a026bec00323aa6d801f8,
  0x80571f00ce5c820410ad04025208072fd00eae08034080081505dac8804257da64000c080792b010adc808410000539a7ba4804208005030fef108066689f4c001e08004d5683bf8805a6c2e5c00120800859062070802608017ff003964802a0803d3300073081200804ab1004f90812408011d1004f38812208cee5d000014801e0ebc58000c2dd310004c31879800b608012710043e480b8080026500be74800e0ab9e0000a043764005c0803c430019dc80e880a9cc002a01ac10002c0808c1700023882bc08d7c3300006080d80f5a90001435132800242cec00003c08001bb01b9b8802808013ed0031388018080a5f7000198803c146670005a0801db70062f480061af3100068084bf890001008024082c40500020880a20842cc001c27cf54004a081077d004958807602be2400ba11e5a80162309bc400bc21604c04361630e0011a,
  0x83d4c900014080040857a27000198806c0802267000ba08032080055d00a784804c08011c321b34c800208007730573a0805401efe80022ae5c64000e08002a103de588012090e0c0048080f2ff001834801201a90001e407ae3801f4080c09b001c90802808000ef68a9008092026c14002a08003fb0108588010080042700655880560800161080021d00e2850004080015b111774812c080fbe30002ac803879bf4c007208013f3300158800c0800355039e908078080009d212000803a01c34400a20800ce502587881800801a8700cc4880420801ae3030bc4800e68523800600800295007dc8800a080611b01638c805a0803661000960802c0250b801a209f152500000c82224593c001380814261001950815c025f68002c2a34c00078be5cb0000c0871eab00005880040c95d0001a081c3690000c48090588c74005ada70e8002a0800139021f5c80160804577002778801a0379940054,
  0x808dcb00aa84806c6e5fdc002a080024108cd108034083bfb1000138801421c3a0004e08004eb027adc807824adbc0082080486d000330808c0802cad0006f8804c080017b08a1e0800e0804ed1001c9c8048080915100023c80f00800283006e2481fc01b2ac001e08008cb708f60806208001e70369ac810e08005d114140082be082df8f000a7c80a2080026b045dc081f20818aa300254c8052055b4800060800c1113b56480500803aa90030ac80222241180012080a0f3003f6c801e082cb33000198800208002a1080040701b9c5001ea8dbb80040080092f1054388006080009d04e57c801e055b600042080003b084c9c802a0638b8005a0811bc7000144807a080b855000b20806008027c10015e0832808001070800551021a5100180ec3a00140080010d0b32a080b20805219008ebc8026080094317bf7080420a172c001c0800b230057b4805c25543400425eed180046080963500bd24821e18b6f0030a06327c006e,
  0x8286150001b880480800b5d001f78803008050470124a8803a7a7b4c000e0805921007b28803a0f67d4000c0811b6700063c81460ce8400036080067fa889bc800a08003a901b840805a214d34000c16b1a400186c540c003c085412b0001bc802c080028d01d15c8016231c18004489f3c00064080230b002bc8803c0800c910b2e00801e02b46400842eb894003201fc7800180802d71002b88800409cc60005a084e1c100015c8026049de0004019eea0001202136c047a027618036c1f701000380800fe904ed40800a080a37b00416480441b626c00d208007eb004c008028080069d9229b0802408001b70117a88072170e2c000608047bf00a428809201fa2c001808019fd002ce48030134614007e080044f013f58803c0a39100034080029300bce880f008003ad006c48802a08007c3002cf480020806df70013f080604a0ab0002a,
  0x938cc003c0800cfb262b74800a0801cc9013f508012020964002a3df7880038265ef8000476f38000540b1d98004808546d9000078805c57cad0002e21b4cc001a080aa83000200809408348710000d8800608007e10047c4807208043bd03fa08802a0802e7f0009b4802408003292005bc81980859e7300024c81fa5e7c0801965434a4003c1f8eac0014099aac001608000959e49f080622d689c000a08007eb06c5e882be56cd6c017c0cadd03000004801212fd40000a08419b900003c80360801c81000cc0801e081d8f9000e04801a0803e57026570805438cc9800183eaae8002a08001750f82dc800407c62c001808007cf53bf5c800e085e651000070802e080031d01c8e48002080b2bd001e50802a0c34825000004804e24c700007c08029c30027788008d55af80058301d580126084ce1700023480e00d178c046204fee802d0,
  0x80235100bb9480280986ac000208003d100a8e080060800a49364844807c0800fd918137480265258f0007c081199b00031880060800061043bfc803605a06000da08012970a250c812a04bac801ee04331c001c03042c00620800a21145a00800c08006a105b5c8843e080ee09003e8c82bc13d0ac001e01b9d8001a080102100d51c802e100001f2b55e8800c0802bbd07923080560881d870000c48006080a32b005d88801c32f16000080800c9d00c2b0805e03bc64003c0801159001ddc805a09207c100001880120802813003204800808072550001f4801608029ed014e6880120800241057684807a0fd090001ec2eb2c003a08000830ea60080200801867001940802a083b77900013c825e08e8055000050858e20d1fc0028080049d27ac8c801e082b177000cd8802601cad4003a092a1e9000018801a08024cb0063dc82401d3f6c00541e3e7400044fa6c4002408050ed0086dc8050,
  0xbbf3a500000480ca0800d0f58219880440800d79009be08030080032b86b78080dc08000bf04c428801e080169311457c80020802cb7002c4881b4d66f2000fc083a5230000788144061e60015c0800f0b676ed880140817c000120800125026cb48054080011b64d8fc821a019d40021208b4b400060805c4d005f30802e080147500285c806204df5000484aefa000962f247400400841c270000cc806608000dfcff738802adb4cec0002a9b0d0009408000c508001cf01c3c9003cb6f7f00038a24700010613b30c004e080045d012948803c082ad2b0004e0800c0801b5501f8d88026bc5954005acf5ae8013608007eb387a8c825403ef3c03e2068eb0003e094f34003c0803af3002ddc807608453d10000908024080145902f298807e080b807000d5c802c0801d63003a0480f4081027900315c802a080118d000e8880a20298a400081189c4001208000970a1b408066,
  0x8008bf15b06c80b41bc1640172080c0290014a0806c02f898009c0800aab030150801e01f62c001e0800d690074e8801408047c3004a3080060c493c0054080928300460c801e0211c0002e0d16640020348c5c002e08001f30174d880020801acf0c7cf48082080099b74e8c0807237280400380804253001d9c82b60800a7f87390080420ff12c01b01905fc00660d4730000e188dbc00420b8370006c32e38801e00aff180028033af803cc0801ef7005250802403d248000e63252400063715400052080d5f5005a6c80420803899000978802a28637400020ab640005a08c1d7d00002c80280f05940014080058100a664801008004c7008874806e8e5c98000629c914003a704ad8004408064ab000410804033aa70006c0e1498003c346ec0003e07d15c004205744000a2,
  0x16821c002637e3a000f408096d1001038803e08005cb0126948286080015d08002b30629d101200800be100f93080140801bd9060f58804c6d9650004e080091d00351c835a391f200186080646700189c80aa02c740004829f4b0008831cda000204d4fe000363aba3400427e23900022416ba400266e39e0001e0804289006994803c080099b0a2f7c802808202810000848032025da8004e080bb5b002bfc806c1870fc010011b59c008a091fb0006e0825baf0002548010c127140036050f58001a08000c565609c80420339b0003c080180714d8d8809a0800595006c9c80500808e15002f8c8114080f89f00239c80ee4cdb80003c6174d800261a76c400460805d9500195080081acce00196081b77b0000fc8062081bc9b00103080c64ff63c009408013670012cc82de0870de7000040801c0800265899658801e080082900693c8050,
  0x800a49936fa8819a080739f00119c800404fd34004401edac000c2d4694000a1cd508005626516c002408034550013b48058d62f3c010e08002ab0800551005c890020080082700242880ee08017b30abec4836e99caa000821d93f4001808004a300c48c801e0801565007c50808001ffd0002408052150038c880280800c91001e48800208004d501e0dc800c02539c0076c6ea30008c064c58003c080059f1865008054080042d049d4880ee02007c03d40833497000344803c09210850000348010080205f001b9c805608053e9001f1080220800fd3006c6c800c084ca8700003c802a080016f080048b0269a10408192090002624392c00060800d4f04379880a6260e5c002c9ffe74006008c511900001c803a1f4b200038086d8130001d0809643708c000cc0326c00305a2e0c000a0b5578000e081727f0001e4801e080006508000e5033e61001c0800be9018678801e,
  0x76aa28002204b39c002a08169b10021f0802c0fd018000c08037f700d16080cc34ee68001208042b5024c8c802e0812725000648802c080088300ee30802801f920004409bc0800180801c0903b6a880220801145018294802c573184002e080035f007590808408000c10800133014f2900a4080028101c06084e008174290000e08070080002957db0080ba087ce40026080630d004b4080fa0cf6cc001a0800a210885c88024080153d002170806425690800360800fa312e25c80ea08001a50104888068080051101f4d8801c0804d270003c0805a11349c0008d95424007ca848e402280804efb00e6f48050d39f9c0006b40fc8004e20465c000a080052f03bce88020080160700f118800a083d00700003c80de08002e700b718806c0800049066d5080d201e83403e608002930bd7008006584674000a0812bbd000120801e0bdfcc0050081dacb00108480040801e2b0008f4805a,
  0x8021970648e48018080678101e4d4804409a7540046080003b0c7f388062080025110d96c8018080221b0ef6ec8066080125f017338800a6eb56c0014596dec012065b67c01aa0a4d1f3000008818c08002833122b084f20806785002d8c803a08005ad005b388072069114006c0848f1900003c80660800409035eb0801e0856e6f0001d4800c0800b2d1525748008046e14003407aafc006004052400088fe96c001ed3764800340834b970004b0803008004279a6e30803601e354000c030bdc000808003c712571c802eb0f1c0005a0800ed51db7dc803699ebe00026080035b0140b4805808001cd0657e480540b03940066080bb43007470808c080015b010988801c4cbea000ce0822003000efc81060803c1f001428814410ddf0056a0871a4011a080003d054c78806208000df012494802208a8a00042621f2400a408099410064fc8004080289700e1e48032,
  0x45998005e08004eb22872c816ed9fda0017c080017b00e12884681663e800720881ae10000f4807e49dea8005e0823fd1000684806e048aa0001214eb8c002808001d302e11c800208184fd0018b8805204aacc00060800335080050300d8190036083952f00036c80ce0800a57054dd0808a6be8d400c40accaa700000c803c080014b15e21480301baefc00140858c5b00002c801c080229d04acf480126f1ab8000e0803805000c748010081509b000534805c299d3400b80a641c00140803e3302044481fc6bfa2406a4080534702486c800c34d8b40006080204713edb88102b87014002ea73b08001e08333350001148026080018d0df2e0803408a14790000188050b631080076080160f000aec8066568b60003c0800cb3005238803c0800a8100d6508012cd8fb4000c3cbbd400140801cb7004d0c8018080511100962c805a03cc3800060dc4bc0040,
  0x800fd11af23c8024b3e38400ba03b69800b808003f100b4a880320800a994d94d480060800d13001fa880d85fccd8012c08097cd001310804896f440002e08069f7010884800e8631b8003a080015d080020b00c595005c049844003c270b9c0088695544002408014b1001104802634f18001200841c00288080cb9f0017308010080135d00e4f0801205f364005a08221e90004c8800208026830167bc80300308bc002a08007c3458d8080220800c5b04d994805a080067f039c7880f60800b991b7cec81700800185069f2c804e1ed520009a1f79f40006080008902c2e080120800bf5006744803c08038ff0006b48006080003b360ca8801e0958f7500000c804e0800fe9019f2080d2d65a140006d0c17001fa182e6c0076080742d000d50800c08005f37a34a8800626e47c002c08006d90171a48018080094302abec809a08001a301fbf0801a0800fad00109c808e080e755005be08014,
  0x80006b080009d02e4a10098080035f67f1508358080061f01bf00807a169b94002808005e7561d8c80b6307b5001fccbdd3800f808006bb0065f881d20810e8b0020f480120801b4f03bbe080120800167096bf48012080011b9e31d88002c1bb3c00180726c400c608076c3003ad880120802ec10031248022080a03900033080302281b0005c0801f1b02bb2880b21fa13c009e08021af007cd8809625180403ae08002f5162a708034080d37b0005888024080006102f940800208056e70004e4808852a0c4000ebac170003a08325c00020802a73001048813e080062b00c1ac803a0804f85000b28800c567ed0006808023510019c080400802029000840816a03587c01c00effac00541f725c0006091d5db00001880c00805c3301c36880020836b2900040c805a0800d3f00d400807608016b500ffb480f001f11c020a572ee0015608865e1000024800e0be6a8004208004c1005fbc8030,
  0x809f77002be880a017662800020802851016ffc806a080006108000ef4a9401000608879770000cc80180804d410012b4802c0800d2b007fc4802408040f90004cc8040080dcc700045c800808001671c503480760801d95066138800c080022d078870804a057afc001c01c56c00060f8ce8003cdb2340002c03b43801b40801f850d6c8080ce437854006a08490ab0002d0804807f680008a08005110d3fa4811ca12cf4052e1c2b68001edae95400160846f3f000090801a8052ec000a080013308836880900487080030080332b0007f8800208007c3ce0aac801284e180002a080167500208c802aacb8c80082549b6400442d923c00ca02ba280006080007f11ca2481040c36a4004e0821899000d78805a080835d00a0f4800a080033d0a8b408050c7ad2000280800e1d1080f0800208031210590ec801e080aeb9000d7080348f3d4800260867f8500015480be,
  0x10f4a801680c20680010080b2f90008b8801a0a1fdc1000014802281d6e000540ed01800600800d0300c438801eb91f9c0012080004f080055d05cf890006385254001e0800f7f019590810e096d9bd0000248272a7eb70016c08087c7006468802a0800335005064800c080109d00531c803808077f301349c805208002e30aae38803208002398daf04801c080188f0029c4801808003d1007bb480300800d8b01af0480f20803e8100a2388066022f04004c0aa0dc0018080595d000504808c080116f10ed9c80042ebc0c0098bc1efc005a246df0000a0814e4300012c802a080010d01405880240802e970056a080740280e807ce06fa34003002533c00460548d0004a080b2b7004154800a08009490dd3e880180646c80036a531bc003e0800d850029b0800a080033d006834801211f478000608126a700129c80ccbad1ac003c46b684004e99cb400014,
  0x4b4dc019804e73c03240800101080014b152735000a08008dd03186081580805701000cb08180083e3fb000290807e28273400de18fe48000a080307901dd6c803601c75800120b418c000c080457700039c80420800c830057a8803e03895400dc0802ccb01fca4801208001150800175045f61000c08003b90d59188038a7e89800041d8d1000480339c000126ea4d40096080f77900033080080800e5712bf608052081267f000aa4800c08000c1080015137a5bd001e02f388007408057af011f80804e01c30c0070c7950c0048082f29d0008c481b6087ca8024833b3a80204080183b1b661080580801bbf03e040804a08041ef0314a4804633e2e0003808029bf007430800a08009f54f1304806811e1fc02a6080023b0e9c0080480807859001490807e0845c470001348066049408000a021f0c000c9ab3cc00300810a0300012c806c08000c5175194806622201800f8,
  0xaa8f9c003608096a100023881380800805066578801c08039eb00eb80802a080102501d70c810a08001e7012b38800a08000711d5e84806e4bd4f800184d8318001e7e3bbc003cc6097c000408004c701cf8c8024204a74001e249f1800b409927000065091b4005c080800f000524805208092710006d880240809bb7006720803608082c7001e5480da0800175015f80808e5cd90c040e080001d08000e568290900e408005a703b880800e08358fd0003f4814a01b5f00004cf7db800d80800dcd0d546880263ce37400060800f4d00a24080360d568c001e0ca4480028083f88002618f4ac008201e708002c0779e00078080eb81002db08060085610000c0af9957000008801c0c13e0000cd6e0d8002a08010c116e0b4802608029f30055d8801e0802f09019bdc801608003df00600080383e6cf0003608018b9000e0c809641f19800c6,
  0x8000ef04eef0806c0b9668001248ac0400160e5e480062081e2a10001dc800a080b0b10002708078080de4f000e408006080330700e64c801e180001d20c988804e08001e700dbfc8026080004307661080186a532000e20800b6526c424804808036bb00c714800c0a86e400189cd04400420804b7700cfc08060080031309ba00801830bdf000a80809739000a80826a249dd400fe47d5f0026a0805ad3001ea4803008021c70892c4801e033f40001c08017e100685880600499c8004a08002a5064f34823e0802875008da8800c080007f023ee080360817a8f0002648006a91ef800080800f67002a98801608004ff0148a48024062214002651d0b80006080e61b001c04804069efac00320809a4b0005988106080065310ae8c803008bc51f0000248050020d4c00160807ef1003930807a02c05c024a17395800980800dfd00278881ba397464029c0842b77000064815c,
  0x57c30007808007730b7f608038024f70000c0aee48001e3993c400160382500008085c8490000a08016080142f001ddc8006085c7b90000d8807e0da85c036c080a63d00120c82280800d3d01167c805a08116950004508056088933f00001c8054a9eb6c003c7941bc002408062e9000fd4800c0800d0103d234803008028bd0278548024080008303692c803c0800b2d3ed4cc8028080127d2806ec80f616c308035408003b300c2a08024080029300970880060800755009e4c8054080098fcbbdf48032080aa6b00c0408010080bf8d0002a0806c1346b80024080044f6d45808068020510001208030d100b84c805802013c00180802ea3009b34801a1941e800060800989005c5c801e0808837000430812abae88c0020080635f0005cc80b404f49c02e808000ef080010d1352b503ae08152050000c8800c08034bb034af0808e723ce400bcd6111c0064089eec003008e2f3300003c8002,
  0x5f4e40018080008b22c44c801e0801b410775088020134938000608002397402348004080c42d0012b4808c0284fc001e08093e5000710803614fdec0004547e9c000c03c5c4004a0b49d0002e089fb2f00006c80d219deb002180804799001ea0802208283b50000e480ce083d2af0002808160061ec004f2019704001808093ef001f14803e08006d905b3308010080003d0800257105451005008e4e6300005080040205c8002cb607d0000a0801f010027cc800c08000c501683c802c1136fc0054080783d0018a4805a0801345007450804240bb140022080041904cb48807408004bd024c8080420800935019d5c800a08191e1000708808a05130c0272080022301e47081f2987374006c08026c900094c802a04b16000d006e64000900800db7005b2083308e8b40004a342a1c004e0449500048586c0000065ab11c0046080509f002058800c,
  0x8189f5000214800413020c010a080241900c97084d8337bc0001408128150023d8804c080017b018780810e0800a930f9b948014065fb4002e046e6000507a8640000a0806ae1020db480fe080094d093d30803a5d06b40012022038006c08000670582c08032080cd6700016c80d208002bd12339880180806943000548807041203800420801c8b1343f4805c0802eeb001f64803026852c000a0b3358005402b0b000500800b9b0014b0803ada2b2400140cd4479000004801208031c3001a908064058548005c1f89d0018408000890246a8800807e95800349307b000c8080247d0aa32081bc081d8bb00047883e80800d8d00310880240800463015270800808045ad000c4080900801bf7011f608024379f48024608011d7000f148052089e38001e03f0e4000608001d300c7e0801a080074f00c8e4800408037ab00ca74803608000ad0231788078083110b0000488042,
  0x50b29000362fbfbc0048b6bc140044080038b00980c8168abd53400540800071056c1481c008008830092048068080066541f854817256b56000a808005a700279083aa05f014000408006790131348024120bc4002008010c901f42c800c18524c00723475f0000a09af14007408023c504b2cc801c1feb4c000c080141b0116f480740800cb900d87c800a080158f044ef880840800427095fa08006080048b003e64800207b430003c080204d008b8880180804243000568806a0803761000bf482de0907a802344513d0008802dba00006080002b124e5480360f1db80008080025f00753880120d9c24006608017d50073e8806408018eb0602a080600800c95047ca0807a12203c00300800e3b012d6c80705dd6bc0054024f6c000816555c0114140e9400540ae5a401380800a631eb084801006fedc001e6b89380026,
  0x1ac764002a08123df000860800c080090763e3a880540848f050000e0807c08001a3610338804e01d13c008a63f6a806380811ccb000118802208512b700009c804e080006d09f6d880560801bd101ed248036173a1000760800251016a1c80140802a73062fd480580800b9901ed748002080083f0052a8804808004cf0f116880062744ec004801b3dc000a08034010066a88078022128003208002dd0956b48016087b2800601b42a8016e360b7c004a8e3b58018001bad80132061f0400a6080031d0104b880140808e790006808060080100f35da4082100800fa30122e082dc080013d08001a504751900160802635026e2c8002080080f012ab880240608b0005808004a302f04080860803d0d0013b480100800fd1027ffc8090622f2c001408053ff00872c801c751a34000c080891b008784807e080021d494100804866ea90002a0800137174c8480120235c8003c0afc800018,
  0x800f47046d78800c0800a310635908010080f8f9000c3080020ddd2c002a0814c9b000308805e04f83c0018080023b00d6a4803003aee4000e08003e5011ff0803a080055700c03c80a20810c4b000dc880600800d010f63d880448403b00010080d15900075080120801645048024803c08000b50800233018b7d00500f159400e80ada24005a08020b9001bf081220b8cbbb00000481de08018fd01443080560800bb944ee4486a601d8f8007a03b49400467617a8002a96c1ec0008080018d00b7dc801c080157f10737c80020a925a100000880660800883035e04807c405684002403378c00080801567059a1c800608078830004f0802402756800120800bcf00236c802405ee7c000c0f076c00a80800b6f0141bc8034131fdc002a025de8000208001a30118548076bfb9c8001208005a729c19c8054080014b019e0c8056080458f00d390804608003ad11727c80c20d48c00006,
  0x51d48000a081d081000b348002199f7000105d5d900036085a6400180a18440024080097103dd94800608009ef004ce0806c080307d0005888014080082982d860809c08003b300c908801c08008e909bf10803e0800f590482b480042dbd3c001e080006b0324f0801408001bb036118800a0800b3f0023c481440dcb0c03ae08006a3068bb0804440f618014a04f684013c080289f00c3fc822202ecf8005a080006d2338bc808c08129b50003ec803a0800241011988807408004b10910d0801e260d4c003c06f23c000a0802bbd09bf88802a08007610e7edc804e0802b550022c8802c08c027d000080800c0350f8008208004550d18ec8018080176326dfb480660801357002b98800e02bd24004e0583300030080055d06563080a81aa1000072080017f0195ec81d40802d9d002fe482b235219004d22c7abc00068642a0000808001cf009110801e08005bf004b2c8036,
  0x4500800220249cc007e1fedc8005c6ff4a0000a0f585c00b608006d9002fe080c00807c8b001e2080240803e1d000e38800a081c037001eb4803c0803ee700083483b60802eb7012f2080ee3267b4048868dac4009a024600002608021950913fc802a1ac7e0002e0804c550069cc807e0800fb3012eb8804ed3752c001e05db70002a15fec4003065531400320811a4d001258800c084e8cf000200808a154544000a0800a6f08f7a8800805e35800120812a5b002144805a08004a907d6b08004080163d039888804201bf240024080a70f006114801e081a4ad0004e080740800c41039f08806401d3d0000817c7e000040d5cd800380801087001b2882820804bf700d4bc83106a1e74026001c5740012081a69b0003208040849ba000560800e5d6aab6c806c08ac02700002c80420835580270b8007800167742640002,
  0x80013908002b30154a50132ba3df8039c108c3000cc766ab8000208006df6e9a74803608018ad0193888024241b2000220800853004fd480081067bc007e7a5c70001808022bd0410e08024019b38003c0801b3b00f260802829d870007ea74f8400d2081eedb000c90801408000d314bc788036074ddc0024080067f028e148012353210004608d76410000548014086c1cd0000ac808a082ee85000668803a09fc84004a0800277c651e0801c080025f046ed8801e080ebfd00012c803e09b711b000010804e08003cb00418c800c08013eb017efc80061534d0001e0802ec3003514807059577c0044091b33d00002c80720cea5801fe0804ad5005fa481fc080dea100189c8264093bfdf000024809209e3835000008800a9ca05c000e08080ad00047880e4080038f26ca5080340232c80030100006128a98880480805a1f00040880240800eb9009450802002ef9000400807f6d001a70802c,
  0x8009e30033848152080011500f3708012080357d0007648016080001d08004930fca8100300800b6f0ad2e0802001d7e00012080815900fbe48072703718011403fbf000480800199030f20803408052db001788801e086076300006c80800800233025f948004023814000628ea38008408000950c38a0800c080004f149ce883f20501ec004e5cc698000a080243d00291c82000800647090b24802e1e62e800787596a8003c50feb0002ccaddb800100804efb006f18800e0aa8b4002801983c007e080006b080028102b6b1005a08027af02fc4c80aa0810e47000208800c109790004806dbe000040984765000018800c5a21c0000c2efc08000c1471b00008080bbf90002008016080fb8f000c84807eb209f8011a08000c1080089f019fbd006c52aae4005003221c000c06ec2400241533ec003608418f30002e080b2080dd7d002bd480a408011a70031b48154,
  0x80d8e9005bc880b40264f0000c0800e8f1fc9f8800804dc6800160800ef9050b2c802a08000e90d9ea8804804d53800260803413009c948076022ec0015e07d2940034080bd590002f480200800b6f116dac802208047b10011e8803e13900c00780808f2d000e24801e08005d11f379081600802cb3004ad0814608093970003c480060a10f0100000880820801e3d0058ec8030080245f002a24800c10be6400ea08000b37ce6788264080003b05028080f0083caa30001e0813408052450006e88052080038b204504802c034264003a3c6348003826604801060801c190051cc80500804db100062c802a0bd3c8001c0801bef0014a0803208000673483d4803006b39c002834ca64016e08022db015510836e080109d0fdb44800a0800161019bc080440f0a78004e0816ef5000e0c80420800e71001378801e0802acd0231c4802e080392300b400805001f5e0005208044f901b9fc80740805ddd00dde48130,
  0x80022d0242e8804a0800871012f4cc010080728f013efc804a08002f50093b08018042da0001e080107b3a612480880802947028a0480143d95c4000a0657a80026080a85f00aff4802a08263cb000148806a04b6cc008c0800a8164e2cc8058080001f57237c8048087e5830000b480c2292358023823c718003008357ef00016880020d949c001c0b7f84000e8073e000a80809161001190801609d35c005a08011f50053d080244e757800120809737003474802008000e9cc9b2480460809bb1000348802cca59200094131bf8051e12467c001c8173ec000c189d740020080078d005434800606ffe0001e47d7f4003c080430f006e14800a082faf70009d880360809c35001f5c806e3173900024080043f09a3a8800a080080500290480ae080227f0006d8801a0369d40052080004306e70080381e85300268080169f0020408038082eeef000550801c,
  0x246f240032081a50f0004908028080b5d5000e40801e0800dc9008b8c80120212a000120802d65030fcc804a074048003008004a3005848801c080024b0bd810802a5cbfd4007206e2680006080028101acac800e313150000408005293ba8e8801e081db2100015c8036080010f15b280805608006f102ea24800a09c9c0003808122530002f080cc02337800042dfcf0001e03d8840060082c5d90006b480480803f67007fbc8068213ba400760976fb30000188078122d18001a16f964001608001f31b02888018024d08000820c7e8006c080c99d000a00801608318eb00057c804e08000d3080047f048be900fe09180df00001c8102098ca8020e08019db081e04827c080169700162c838c0a8824007e6913d00016080016708001e70a9ac500080c4b34500000480660800409006568806676addc000c01afe4002e08000df080028d033f19002a150a440002027430004c,
  0x2fa9c0246031e48002608137d50038fc80c40b9d2400f00800761002acc809c0800a5700245480140805341000b2c802a08095570001f0801e0ebb4c000c081510f00013c8012083855700065880460801c27144c848038080088308fe3c8178689e2c00360811c3b00156082c60831e8f0004cc800a06a08000ce080092b00357480940801e1301521c838601a330000422c818006008010c90a126880680808621001238802a0801709005bcc80a0043f44000e0804eb301a28880301260e80096088131d00001c80280813aed00015c808408187370020dc810a089337700005080be08007c33cc4a48002d51930000c0872dab00005880280800a7f03427881d05e1eb800160209040020085d65500007480249e5e64005a125f8000220647dc000c080036d02fa3c804445bc9c00582bfc8c002a080205f000a08806e08ac3b50000c483b4081bc130001f483e2257310004e,
  0x25eb6c003c080013d00cf1c808a028dd800462e691401220be568000a080c293003bac81140ac613700000c800e08032150005c0802405547800100f45d8000e08c44350000348064080014b05de7c806e1a901803462b377c006c03d2fc0018080268f016df4801208020330067e0803808121eb002750801808001e77a2540c066ceb7cc00361979d800160551f4003e0802ba900392080be2d9f0c0188080eef10001c4816e4b1b08010208ca4c0016081116d000348800e07e1dc001c64497c002a05eaa0005402683800d4080017500ccb0824679541c004e08001df080037100af29026214d354001e08005090f3048800c080033701f11080480c2400000e28d15c003626240800160344c4004208007b5d3c2788078082cc210001688066080003508000ef09d07500480800823292f74801e23994000800800f29002240802e,
  0x8049e10005a48094251304000ca5b3f4000608048e50051c0800c0233e800500847d8008470db00006a6c3b4c001408067cd00f7c4803608004632b187880ba08007cf283a2482980837b7f00026481c832b2cc00320805fd500070080960d98ac00060197680096080243d00167c80ae03014001242401f8025808010a31578188012080bdd1001b8480143b8e64004805de6c0054386b3c0006080d2f1002198803608032b3000ea4806a0abc48002c083c763000160801c9b473800380800ad901d16880662ca6640016080f44b002b808014081c50d0008688052080772100246c80568e6f4800ee2e4e8c01c40ab89c0226577b7800201460f80066584f54005e0800373861db0812608004552eaa0c80020290c0004218149c0012363c6800dc080b3cb00042080aa0800a93003d24800409b4540008,
  0xa281c022a2e3e68002e0817879000b9480020810d81001a1880581758a8001a0805cf900923c80545f9c0c000ccf2fec001c02f7840014080314b0148dc80065bd918006c4a0c30001608003b9009d2c801a3a039000ae09619401023c9eb002f808151130002a080c608006850fa104803c08035bf000f3c801802e6ec002c01daa4006a0802e3700cc0083da44d98c001e083cb030000508030082e8fd000650806a08022f7130c5c8038080022d05d0ac80660801f750014608012108844001208039b3006e68802208001fd03ceac80060803cbf0012a8810a02824c0028080179b0622bc80560801a030d397880d6080644f01439480080818341001084802eccba60014019d060008e0279fc02f008a374007613d8c8000801d4c8000a0bc2ec002a0802507000f00802008000650f19c080100876b670001208048080017ba69b908002,
  0x80281300186480a8085b93f00008c80d0080022d10d874801a08007cf0379588010080892300c558800ea810dc001e080a153003e20807c856638000201bdb400280802a2f00111c800e08012cd0f2708804c12cd20000208238a900045480fc0876415000034805a080832d00053080400812db7000990801808be00000c08001f70334f8801a080300d015d9c805203f99000120800a490d2b7c802a08004a9004e188030b1dcf80126084c9f9000324812c18d1dc00a80846bfd0000e4815204a1a0000c0806a67000338802408001610359c080a2781c0c017208004e173282881e07667b800a270e20400d2080035f01b9308032092bc4012a328db80020074bb8004208022b700b12c803c0800be90020a4809608011390095f0800a44f5bc008c080065500a31c80662970e80046a86114000e0221b0005e211be4008c2b25ec005a0d3c7800be,
  0x80008308000a301e221009a0801091539bec800c08000bf08000e508e1350090082dabd00033c80260801c33033b68801c0f4fb000081e75e0002e0801ff30037ec80c8020aec000408001010a095c801a080954b005678804086674801d607c2d400060802af1060880802208003b921fef48036080088306453080e41eb658063e080055d07dc74800a1093680056087f8d100013c807608bec790000608012270f9c00020800dc90015988066080c659000f4c8024081be5d00071c803aa4373000360569ac0014081f3fd00056c80280800de700b97c806e0816813000ef080280818c7f0002a080d80801e3d000810801408021fb00170880160800b470030fc803c080303b020094800e080739f016d98801008005fb018948804a0801de1002aac802402d424001208050c9002258802276e2040020082bb7100007480063135f8000a082250d000b0480023824c005980800071027c3080fe08007bb0052b4805202b4d0007a,
  0x8aae610000788014724480004e080041900b5b48006083c8f3000058803a2c406c003c042d8c02d808274c70004c481660628b00330080410b000930808a08012fd00222c801411a50c0088080158f1598948038080074b004d8c802208003c7080550800c08b3869000078800819f0b800720800e2f004ea480280800fa701de74801a080018dbf9d808048db4b1000640ca00800aacf0ae400124388f0002a0cd244001c080b48b0016d4803206484000d80800049096c70800608006f13fbc54804e072d88002e03dee400860800139087700803408000ad031d588014080008b02143080b402faf8000a0800125012f84808ac830a000c297a27c01680847035000074874a054cf8000625453c002403965c0022080211308bb608036621e4c00740811f2d001dd4801026505c000c0815f0b000a44801e4a7cd800120a305c004a,
  0x800239739fd4801a08005d5004ce88004021d5000244baf3800080805b3d003c38801c08001bb08003df00d3e100260800fa1012574808e35ef08001e08016bd002f1c80140aa17c008e080348b0004c880840802c39009390801408000351b7fe881e60d8374006c9aa53c000c08014b11e2c9c80d0019ecc0162081170d00397881e808001851ec87880280680880012080110505af24801e0800e95002a48808408080e70014a0823a0846c3700003c810e080bc77004dd08018070e6000687b8f3000100801247001110808c69e9d80012083a1690004548078136a9c0084b18f7402080800e590c52148068128a740036071870016e082e8cb000224802e22615800724c9d64002cc0e6a400421ef1a800720835af1000274807608004fd003c788050080005908000a761ce99007808000950755f8801e0803f0b00053c805e0800833287a60820c07f2f8005e02efbc0012,
  0x8008330bfb44800c080022d0173648050598fc4002802aa8c001208008db5859a880364532940054080362300131480321162600078080296f00a250802e082824d000a748006100001f080002f09d2d9004803ce5800120865b7500003c807a0472a00102080ceed002fbc80ca0800c952911f880a2523e840542123400002a08002b304aaac812a0802195012f488054113010000608000471e3da4800e11a9e80024512840003417fcb8007a030dc4000a0802051006870802c08001d30713788022080045d025e84803c0803079002c1c80120801475082398800e0807633000b44803c0801b59017234805a949b10003c02e328004c080003d430440808a080def50033fc808402079c0152041180013c93acf8009e0800cf7543d1c808e0817b00152089d27100001c81b608018ad00abe083000804115006a60800408015650429a8800c45ca8000c20999140028,
  0x56220005a09699c000c0801ab9000bc48030080036d008dcc80aa1c3ea0000c0281a8000a1cda9c0026742d18003c487510002818bbe0008a0800bcb03fd8c809020acb4006e080bc1d0012b080ee1ab40406200abfdc001e1ec08800341100d000c6097b6bb00000c821e08002ef060ba8800a080152900486c8014080263b0cbd7c801e08003b9008cf0801605daec0048081008d000ccc80120806faf001050800208224770012a4809a0801cb7001a58806e04067c000a080164f00184880020803b7b0014b4804e02e8f8002e20bca400180584ac005c080a553008ffc801e5186c8000a080517100308480f008025f9006234826a0800443080083f0038a1015808011a704e650800c34b628005a14a79c009c052c24008a0800f950cf358807c0805c0b00576080445441d802280801df900f59880c0080073748b33880120951c400d0,
  0x53c4d8003e0490540012080010101a1f8803c0c6e800084ca75b80060080005308000ef1c3bb900363b1f1c00520cfa38001e03f77400381fa0a4004608002779350d080d405eec80790080009702ec088002198d7c000c08122c90022dc802808003df125ba480320a6778002ec7839c004246baf8002601db9c006c3109340034080ece700356480601ed5e4002a08015b502dca880f01d6b68001e080001111f9f4800e1468a0000a62895c002ca2202c003c02f0b400042cb344003e06e28805a01aadb8035a06779c001e1598f800520804f09001404805a080390101c1d08024080030505a07880020800b5111e35480162e86180014178d90002408a4cff000028800a16542c000c080177b08eaf4801e0804d6502892080920815bbd0003dc8022081d1fb001098805c08005090097c08010,
  0x88603f0000708030021e300012049d0c004201b2180022054f8400d20804f63000a20805c0800e1700e8a885405bd908003001abd800280800b6501c668802408022f7074370807208b39a500006c806c08001b1080051b014f65008a5996a0005008037ab031900802a08004cf281e6480160517800168080010d08001750ada9100a808002392dae608084785688006e19c51400060802cef02c9b0801608006d343f83c80020801511000ac0804248686c002a10385800400828d35000408803c080017b2240d08018080902500ef40805c080247f01a42884b408004a90047a0801e492894019e0800fbb1a17f8802c02b27000602f8f3000220800b2d16d6ac801a4fa438000a083e7e30000548018080083f007a7c80063a5fd8005c5912300066080a1870006ac804c08031db0011c4807a0800bc33144588078054808003a08027c1007fd480b40803bd1004a1c801e084e8f3000390800c,
  0x1a6a00042a946c4003c374cf400840c5694000c39d074001808001010800281016d35004a08002870084408016080a58b00015c8012080c1db000810804207850400200ac9cc0072076748001c080db110005d080bc08008e9004498808e080860f00026480140802e5707297c80946010bc003e05a2900124adf5f804d408038710030c08008080529d01a9b080340c2538005c0800e09071f90800a01cc5c00440802eeb00439480be621d08005a08000b308005c9023e75000c0800e6b02ffc4806608000e302886080384ee99000b4047e28006608005db1d3aec803c13ec940060080084100322c8124080011508005fb0120fd007a08127a9000718800c04ec10001c08006b902d828807808007c906bc2880bc10153000ea0803d33018f5c803604f070005408003df0098188088080067fb05038800ca49e80000c89da08004e08001b71b222c8200bb160c001e,
  0xcd8c0002a619956c003c0815d3100017480b00800bc300ecbc80d601d9d002340803c6b0288a883187cb678000604914c002c06a72c003609c491b000008800a080009d12b6f480420fa29000a463ed3800240201a000121a0954001cb2be34000e24ff58006c08003f5005ef080120817d0d0011e4805a048d78006c0802e5b0330208052093a9d100003c808a6cb5c8003806f508006c080040f005fe0809c08014cb25c798806408030d70935a0800c3b341800c80802be7001a68802a5c5e140096080025f005e488010080025900fc48802c0800463006a00808e081bec90015b48032080052f006580800609cea6900001480460801ff3029838804e08002d720c67c80ce0844d000ae0dd44c025e0cfb6801f00800071080007f0d5a990116024e6c00fc02ec0c01f88455c400246f3c04001608001cf0352b080440665a80004,
  0x3bfc800520800dff11199c8096080013304b04880448ce66001a43db4e8027c8a4fa0016e91ad8c00a040b8c40308080063dc947bc80720801a110070908012060934001608006110a4ac080060c1584002a08014e706b5208066024c5400060a77d80014080048102d0a0803c03fdb8000c0824445000070800c0865fc900005880062337140016afba80001e86eb6c0060b6ab940036080181300e9b8809608a18d90000e4804e2bf6b000d27a48c400e6ce126000fc0800e3b08b138867e2599940004080263f02ea1c8020035aac000408002f900525c8044cb876c002e08022db0014888020027178005a1aa61c00520800ae500b4608030141540005c0be6e80088031ed80006080005908003a9093c550030082bff300068480067bb2800050080136d0011e08004080481900d1288020080560b0003b8804c,
  0xd56ccc005c31969400964c0a00000c080033b0426e880120800c610db03480100800493008ff4800608005cb005ad88024307b900066c3e70c001404b65c003a08002a5010428803009ee1e3000018800206a39c00280dde140072022530003c080c27d001a588488080118111ce8883645a660001340c6958005208001912213f4801a08002a50d54c080181bacf000160807039002a548038080e02d00094c801c0802c41051ce4804a083e011000088802802aa980060a2286800660800ce5099264803003563400140800bcf0913f4800c3990a4000408008db01de2c801401a00c00220804fa900721880200800649045e48804008023bf012168800e080445900067480180800c5f00380c80e80800655009924802610a690003a29f8ec00120801f7b00121880062caabc001a08054c50016a8804e18037c00362f3e70001014e590002c,
  0x82124d00031080c4080003d24565884d6a7b7e4019e15c940016861793000241093580016088f7ad0000b4800e035ea00022080341900048c80180800c5b00771c801208124b50004388014082920f0000a0803a080bb6d004c8c802c0801cf9004f8480523764d0007e0801445032c94808a01b5a00048080006102cd30802a0806b2d00042c802406dddc0068084081d00005c8016080cc4d0014b8807e6d1d84004e034fe00018180030000802ba2000d029fa00005c08002e30382e8805807b2b80002048b84007c080021d080028700a465003039fe4c0060084755700045c8098b2645c00f0080aa57000bcc82e8058364052e08016db14a640803a0803f410003cc801a08000950b62a88040080ae05002c2880187f2fa80006083317500087c800e0335c000160802209003ef4803c01c4ac000808008cb065b7c803a08010790064c8803c967260001e,
  0x80881900fd4c802a5c80f00012080e7610040548016080001308005cf0bb801004804e8d0007e08002dd74d624800e093ef8002806e778003e1e452c007206bcc8014e029fc401fa12d52804440802e6f0163f080160801051009384804403ed14000a086fd4f000078800e1e160400225218f800900808c800620856f210001f4801208013df09e720800c0800b6f00c968807c5d6bd000ba0804bb304275c8012080ffa7002e38800603a1dc0026191f6001020801159000d0c80d00fbf64001808002b3167fdc800608000e505e68080180800a390105308026099a16b000014804e080015d45b0f88088080af33004e18803611e674003c07ab8c001e0238c8001e0807ef1004e248032081250900114880062220dc004c082d7250003fc801e0800223372738803c080050b0cfe40800295388400760800ec3001590805408019cf01e76880d205487c00aa,
  0x8023ef0110dc8002080074b003f70805408001eb090a2880280807b77007848801e3c96cc00260801c0900abd080a80841ce30000a0807201db94000601e730000c7b7bf8009608002ef02432c80064c0660004004eae0006e080bd1d000374812a08037010020d0804a5229740244033d8c004e080c9970002288050080015d08001a50bc46901ec0c680000dc73ed68001a0870c3f000064803009e8b40004080d4590017948030080013787855c803208069490150b8805205f8ec001e489a98001a0800fad001ba480424084f000fa01edec0072080069d14de888072080025f0bba34811a0801a3f00a3e0825808050c90015f08032080163d0011b480ae0803dc900089080a2bf372c00220ee998004e0800a8b0a82c48002080011b00e66880540803581000da080e830ac50005c057ad8034802a038005808d1080002080465d00d7fc80880802f29000c0c8050,
  0x803e770247888016144a7400140e8db400b82d9924000e082a2cf0008088040080013300d9c88120697788003e0806caf00022480060801c8b000ce0806a0932995000024802403aaac003608000950b992880ae0e8b24002a08001e701b2888014080b213005f008262080a2f7000384829407470c0002028fd0002a5fb4540004088003b0000848068080040901065481980804e3d0008d481e0083e077000064806c024e0c001e08010c906d8a080060818bdd0004f4800661f0a800480803901000968802a08088a5003d94802e080132701e618806c080075156385080060800e9b002fac804e08009490f25c880064ea164001a1b71a8006c1ae790007e0800049a351cc809a0800b6f03d5c080d8080060d272d3080320800a810381348022081fcd50006488008080045508005d5005439005e0e65a4003008021e5000aa480d20800fe900cd3882ee0217a400e408017410025bc806c08000b313d3ac8294,
  0x8099f10001c4816c6446c4000c09b55c003208008dd02a898801814d5c800340800281014550800e08042dd003ed4800a08004e148b4c081f2080a039001b3c83540804d0f0210cc800e027fc8001e3180f4002a080013300e49880180806d250020688006081c745000244805e0800cb91236f080802f821001f016eff000a208009590f7a1c800e080040908004250142710004019c98000e080049d1e3eb4804e028c3000520fbc4c00a8081c6df0000b480d208003d70804a8802c08000b50800151142d61004e04ede4000c8b3564002208008591bf618802a0f1cd4000e37029800303081e8024009f645700000882520d313c01b682d818001e1474cc00160800a6f0d5ae0801251587400184c508400d808065ff000564800c224ba4000208001335131c08082080d7d100036c805a0f86280006080025108003b90126250036080ea4d0006f0824e080e0b70004fc8036,
  0x80065b005604800c0826a9b00018c800204f360011892037000082b74a0015c08009e3598418803608001851e6434810c0805125029a0c82120800089304c4081b008075d9004fa0812604a1f40046080015d17e4e88038071768002808256bd0002b880ae080555b0236dc801862430c00300800241080042d01a3c5004e080001708001751e00c100de35811c008a08028f70109b0804812d860000203b8fc000c080283d0080b480280807bf100707480f60801f67144948804401f7000036087140100016c803a08000a3237c60804a1c03fc009a080063d37cf688054126f3000a20800935149214801e0444f000fe080281f008af481060502f8026c0801ad501c250802a0800d8d01243c801e037cc000300800b112cf1a080360b56dc0004081bb510008dc801e01e750002c3c5ae8003402997000c8080116300766080ee08185f9001c1480d4055b4c011e080be790049208062,
  0x80002f087da480a208009fd6c3330806c075b88006008f8d8900001883200d9ad8005a080ee7b0029248024080107b19c204822e867da00084082016d00051880407cc7b80212085592700022480545a307c0016080058f036ea0801809b3100018a3ff800024096fc43000018805c0a3480001820ca50005808003470137a0800c08000df0b836880120800c7700255c80200277b40010080854f00047480301ab7dc001408045410275bc804c5b93a4004e042dc8003004e318004408038e300a3a080e2080051500afbc804e0cf9000074020f68009a08002956cee5c8056080149f001238810804ba58040c080cff70003f080961b5f040072080015b030000808a342b64000e080172313109080940800fb5003438804208006fd017eec810e0800281013ea880320804e9100ab1480d2024d00002e0800b1114b76480540800dff0222b480b0080044353b1d48010,
  0x80092518f17080100804e9500fc30800208f0a0100002c80580811ca5000294800e09190e300002080460800a630055bc801208000b3038850803cd4ea5800560817a35000eb480900800b11001774806610fa2000420800eb700751c803a08346f3000048804808021b30430f8807a08041090008ec80166e15880068595aa80088185f28001a081f1d70000dc807808008e905c1ac804e080ad0500a558809a3a1b4401320316800002080015b0aa6cc800466732c00da081a231000740821408007b5d2c31883d408008ad0939d080607d5af0000c103f18003a080221b000d5c80326ad9c0004e0dafa40028080071f00b3f4801e041328006e0805003013b4c800c2dcfbc0036869468002e08002cf0e577c80a8d3608c014608314e9000680819015df2000148888d800060800bf500d19c8046080178d03a7a08014521ae8003a0801f4b03398480140a6b740004,
  0x80006d080009d1137610528080025707e7b080180803263098160800c080071f01f248802c0803bf5000cb0802e0873e5300012c8084080017f07f5cc802008001c100997480062150c0000c080136901b6b8803a3a55ac00a4d07d1c001008009a306507c80180800b8d0cf99c803008001cd00941480269e15b0001208085630017b480460800a1f81d740802008029bf05aa0082e80469f00120080079d02999080a8080008b08002510bf361014a86cfa402ca599c18012c08010fd1227e08022083244001e080035b33ff60805408314b30000a8801e08000ad30669c802a081036d00097880242b07a0006c4765c80018080904f008e38804e90da1c000e0801ef7001d20804c057738000c02cdf00030080089b00447080144188b800486e418800d00800ab503f04880d2080085309df4480200804307020b6c80be0800ec30b0b6880060853d2900009c81b24fe338004e01ca84025c0a197c04e2,
  0x800251016d40801e080044f78f60c80300800425063eac804408011ab000fd4805208005db85da18802a080013d0b270480ec080092509121480b808156bf000984823c08026c9008434812a0804ad50135f083e0080069d080078d0037910088080006108001370558c1004803ddd00012080bd8b004ac4806e080028d18e890803a080092b00e28c801a01fc280004080153d00b580805a080493700144c802408ddbc000849179400280817bc0038080115902caac801004565400b008001d300afb480220800df30a7610801a571f0c00121dbcb8008e080159b01c9448054080031d55f134801a08005f300bc2080281000011080004749ad91001434541801440199a0011408003971f506880167ec3b400200800511d93f54804608003730b718080c2080acf10005fc80e8080f787005c9481b807c48401da08005cb00aee8801014bba800840801337016860800608000fb08001c1020e5d000e080195b173fa88016a7253c006808043c700289c802e,
  0x80015d08001af068c7d033608007130ba2b881920aae8c00140802f7d0004dc809c3553cc00e8245b8c0012080006b038f40800876b25000f608051f5002bc4801e08378cb000368804208015f704c8c4808208001df009600804a520574002408006d901606c80641331340158030e24013608075970009c0804e8be324004e08001b71a7228802a0a355400088d8fec0012904880004208c164007c020784002c080205100151480f61b64c000180800e27007430803a20c31c000e080035b02270082228d19f402fa08f57800060804b4300f964805e080043f00ba00800c0818e870002888054080009d08001a31f68c1000608045f7006eac806e08817d9000038824c080220f027440801c08064030072d8805a03d11c003608037450019f880360eb86c00020800233358b088048081903d000da8804c082139d000390802008003712c77708016b7f1bc0096080088325dcb8803c,
  0x821c0b000078803627ef64008c0800c95003e7480180814bff00025c80181a906c00dc08013eb1a721c80560801bc5008240809a6394d4002a080c109009138800818bb7807320274b4019e0803085082b0880360b92a4f000004806608040eb01b3708028080012500c780803618e7e4004abffc80002a1f2ecc0004080134526421c809801f9b4000a08015431739a0800ccc78a80024bb608000240800137c66e58805408089ef005010802a07ed74000c10000116a044cc01a08001df011290808e080025f06903c805a08040bd0067208030080036d22e9c0802a0811fd1000564803c08000bf08000df22518d008c081c34300008c8022d340880044080c59b0001d08034a358e8003092404800260805beb00a834805e08004a344e740804a0790e4006408139c016e08348250006d8803c0800b9b071af0800808274c9000580807808052ff00923080100ca5f0000c08044ad030e58805a,
  0x3e241c005c08006a3003544806c09881c00462924b8002a3473f40008080952700028c800a080064d00a2c08056081430b002dac800a080002b110880801e0801faf13512c800698f628001a0800e9b0cb7dc80b40804c3302da64800a163578000805ea7800220b139c001a43a500000a8d69240068080690d0052ac8142088a9f10000d880320800d132823948012024010000608025cd002d34805e080a805001d58801a111a04000a08009a902820080540800dc700673880f80800013105248814a11f83c05f80a755c00540802653098c1c80087d23dc005208014750085f8801e08002ef7cf5fc805a2ed98800120808d3700684c800e0858baf00006880040802605001e90800e0809a1300056c801239edb0004608013f308387480120800a99020fa080024c83bc001e08000f100eba080d00800281080033500fd81001a081cc5b000fa4804c0801aff0038f4804a059aa0004c,
  0x1b0e9000720808c81000484801c2e3b6c000c080023b080030500cec50018208eb400029abe3800040805c8901f500800e7a332400fa08001c93a929080980251c000160ddde4004e4d5f08003e2b9c1c0046021f900024080074500ce58802c0961dd700001081320812c2500068c81c608000591fc26080b0c6b00003c601bed4014e0b0e38006059a708001a577fc4001c031b54003e168f50004008002cf03cbd08038197bc000220805aa9009cfc8018080066502133c800208012290010b8801808003b9035798808208047ed0068dc8018080079f0071f4801e08185170000a8800e08000e516070c801e0804c7900d6f080280800287005e808048080bc5d0064b0807e0e63ac006208005ad01c7b080040bdbb8006e09dc64004c1e6d14003c0800bb700194480b60800335009b508244c158b805fc0a5ece90000108058080007f08001fd0385e10066,
  0x1c911c002a4b5b8000140d1cf8000608017d5018ac4802a76ea28040c08006d912ca2080063c24fc002c080e639004064803608018eb02d0d0820e080dc49003054801805757c00a808181c00e4b25dd400380803139004ffc80360678700028080037749f380800e620b0c004679e55801020800b8d00567c800e43d728007c08116dd00234080d24ff1ac006e0f38c0006a08027c100eb748014080683b00424c801808001cf4e5cec802a084bc000462f538c002c726e3c003006cb1401f208002510418e8852232443c00b808069290008dc80140be45b10000048088019bb4001804a58c0048146ff4003e082a31d00013080160b361c001e0984373000018801208015290045fc804e02c808003608014e7261f54804a25d5e800340ca62000f2197974009402f6340030081b340002,
  0x800199053934801a08012b30aa038814208002a53f31bc81100805a1f011fcc8016080179b001db8829ccccdc000240860d9f0000388082c11db4008c023eb4001e08000e508001a30662e100be02d18c027639b3880002297e6c003408006bb01fe0c801408010c900335c800a0803afd00c6308038478720007e0801b7301ed9c803a0525f0009808080db000700806008023ad00244080400596400054080008b028698803e0284ec0070080188f000bc4801e6d0f800210081fee30001e08252080532302883c8038148b7400720855f4900005880360809deb001ea480040800dd564232480260801c810141b8803408022db05d6c0804408010910040d8804e1e584c002a0811501002b48806c08003b9a2b5108018080014b028fc0803401dc280086080010708004bd02c00d00181aa8b4002a085a4570001288004080715900444080ec05e4f8017a47f62c012a4ce1e0004a080146f00f7b4801c,
  0x8005a776d9e0816e0800b651261b48340080ae2b000234810e3d08a800d4054640031c0802b6d06d4e8800c432450005604c36c0022080dd230046808012080737f000294800804bc2c00060800e1d03e24080184f7230000c0801181002a588018080050b06c4b8802808044d7001cf880300803d7300172880e6080038f01ff4c801c08000a702c2a48030080236b00216c802a0831ced0005a080180bccd00024080e6ef00025880f202862403be16fd2803920801a0520878480040203f40038080061f006ddc800a458b0800f8083c7d90000888016137ae4004a08726850000388028082ae210004c880240800347007b30805a054624003c0804eb300087c8108b01f5400680c680c00068380b8000c0800943004f60803c08001e7016e6880340800107056e80801e08201950000cc804867c4ac005408001c9080068500b57500566a93a0001c0801709000d088008022768008e,
  0x800e350b0404805a080b8f90053f8802205753400fe08089390123288514043380026a080630d0008348012080a17500c0d8801e080538f003edc807a080591b003ef8801208007cd15808c807c0804d27000714802a08025cf000828801a09ccaa7000014803408090c50010448002085e1990000388012080062f01cc9c80100808a41012954807e47134800269d417c000cc93a6c0042089bf2f0000a0804e2ce04c00420800761009a00809644e0fc00220800151012870803201c0e401ce19f55005d407dd1800060a2f19500000c8002081741d0029688040083e9800140731f00046082daa90002dc80560800259010e2880a008002ef048828805a0e62440002a09700000c0c1df8002e73869c00a4080999100e404804c0801e17000dd480300808ce9006e4c80742d43f4001214c3c00016031044003071994c008a04d7600078080006d05e0b08068,
  0x8bd2f50000a880206c8c48008a0801525003334800c08000892fd1cc8018085c3510000ac8004080010d8be48c801a0a150f90000108040084b455000090800e102514006607cd38000a0800515321ccc8038080253d0089e4801608007e1002808801a03a0c4006408000d30f2c0480f204fc1801a20fc69c00360801c2d0c346880020807187000bfc80780b57bc001008019b1195fb480aa50ae600426087cff70000a4820a0801369001a80812009259c9000040802a080e58b000124801c08251090002ac805a1ea800000c0802441009cd8803c29c130002c389048000a0a8f3c0002025d000016030c2400020d0630003a05df54006e0800049073480801064896000a219e09c004a080071f5148288028080003b0800049070ba900063f9f6c000e0812f5b000130801008294dd000e10805427d9f80014b751a001540806673000e28801a0f88540054,
  0x136e6c0002080263f010498805a080044f311e9480240805d0b00085c801802450c000a0800125747918809201aeb400220805ffb002820810e0803aa900e01c8432080017500fae080aa05a464032a0805c7500c488800603eee40024080521901156c808408026ad0384f4803a08008e12d75a8801e080bfa1009f9c802a0804f91001e48802a398b8c000e0f3fc8000607bc1c004e08c480005a01f4a400160800b11017be08008080103d0075b0803a0800cb50cafbc80900b489400500849a5900010c8012022748002a080b91b001934802808009230036b4804208001255d8a9080a412486800100802c81003048800c08f481d0000308014080c013001628802808000f1237c788012213324061808032f900056483c00818883000f3c803e2a246800160aef84001401d77400242c1514003a1205b8003609e4ff300000c800608002c5231840802c0804b6d0006888010,
  0x154de800e00800251008668806008232c90009888232c5882403980917bc900001c805a080188514d0a080ac080011508002bd01cb49016edc0bcc0098040294002408157e500045480240800a61001e5c80be07e0f00030415830004408f0a7b000028803a2cbb84002a08009a303660080142091f800400882867000048801edb62dc001805052c003e255e90005808bbc0008408005b300d368805c05de0000ca1fdc64003c02d1ec0038080014b03640c8012cab8600090080370100c34080306f05e000580808a4f00a3b0800e023144004e080011508001190105690058084905b0003a8814072354800c0198b380390080076d00a67880fa0802029001adc8218bd668c000a08010a554ce7080020908bc005225e138000c080026b046530808008010bb0019308046080534b02910c8012080120d012c00802c1196d800d008031990005b8801e,
  0x252bac00501d087c00f47c4f94000e40c8e8007602ec5c005a0bda38001408068b1000c80803a08016eb05d3b4801a33c7d80028080283d058e18800e080136d0039a4806014cf9c001010b1d4001e0800509004bf0802c08004a900c0c8801e464fd4006a080beb70009d8805a0812aff000a8c8054534f84009208115cf003b388012daacec000c0800071080011b797b2500c00808465002a64802e082421d000e7082c681a6c40078024b9c01f81d5f94013e01e6b8016208050ed0005ec800a080337903591080260804603002e4c803a0c34b000a208004bd1132d4805069edec00101503cc000608001852af540803c0801237006858801a080041b0090748064042c0c00c07faeec00620f656800220803cf700dc5c80182a4e0c002408048cd00159c8012099e88004e0fba54001e14c490006e2254fc0046,
  0x186e4400c0083c5a100061c80060f67c0012a08006f1005e14800c02e0a40012d6f9b0002c064d38000a081a20d0002c480120de120006eb85ca4006445b9c4000c08353e100006c835008008bf00643c809008003290053ec80101bc54c00720d416000060802a1d000f3c81040801147015644805e522ff00026034834002802cdb401b608045af031d5882e402d28000042603e8001a056eb4000a080033b00c990800808018430106a0802a08000e33f49f48028026124000e1473e0001e01b1cc000a0d437000440ac6683000008801208093f70005b480461235b8002008009f53522e880160801273049a4c804a08145d9000148805209a59c00440800907001ebc805419dbb400340814be700045c806c026c4c003e06ca880082080033d018744815202452003580805ad302a27083fc2155c80006,
  0x705490005e08044a500d8e4801e38f89800600807a59003e58806c062d60002408003290b4f48808c0800fb50829c08054299678013208000df080023905cb6d007c397f5c07ee08038a7000620800a18ed3c005408016e1050ebc8006080564d0066d8802a080305b0005dc8012024de0001a08052ab00b90c803a0808a0b00eb08804e08005e7004344806804b1ac00400800623004bcc80020801ef7007f5880640801d7b016440803e080308505858c803408000bf09e79c8006081392d0000f080022dddbc001203941800480800a8b002ac8808808015f719ced8804808003a10ae498803047d0a8001e05ba1c000e085748d000040804811bdb00022080035f006444800e3ba5f000420803e23013bf4800a082976d00082880a208012d104941c80d28f4f30043a08015d7001f0c806a06aa8801aad15a1c00ea814e60001a3de36400065006e0002208005db00ca5c8008,
  0xd08334000a08007130b8b4886a40ef7d0001808003f5932e60800a080006102fb2c8032080430703240880424445cc0012080010d106c408030983e60005e0a65a6300000c8092080006b080008b02eb810070466620003c08014cb010818800820f198001801deb80024080289701b9e0807608118bb0001bc800e3b6db800160801d99037f748012a21ff8002408009ad124500800c0800097052e1880f008024cb00499880140800e270163a08022080120d018dec8018020bec006608000f108005a7030a21003008005cf0072c0800c1c49b8000c08007454abe30803c01e0d801ac0616c00322080045d011694800ca1289c003c0808c530001d4809e080836f003310808410ffe8006a08006cd040bb4800e080240b00f32880a808074e70002c8800a0ebb3c000c0802e03077fdc801e08010af006780807e10000610427d48032186820001e0249dc001c0f036c003809ea2c0006,
  0xfaa540066080011b0a5028805e68931c0006096d20001408098b1000488801c0806c7d003300813202badc0008040f8400163fc8a0000608012df008f34800209b23b300001080160800eed001dac80e40835b4f000174807ad6e4e8001c177810002a080035514bdac8038ce0a04000a0800445006f18821c080049309bbe0828809acb0010e08073df015a14800e0803259002d3880780468c80064080083f7cad60805052a780001208002f900bb9480de0d256000580806113006450829408001cd00a6688018082d1fd0000a8803808054df000c08802a080266f00801480120800d550037f0801e47abe4003c236b1c001c8e52dc00560b89d800ee3f105c000208003f100ec78800625934c006c0988e4004001bcfc0020211c3c007c6ea2640038080e0d700034c80044ed9a4001a081c5130004d080f0080cc1900175080d2,
  0xc9d564000c03877c004e48c410001e074884001001de8c00200574f40012097a4bd000010802e08071ad000984806c0c40bc00926872c8003c02aec000340806b2d020e688008080771b00032880420800bc300dccc800a08060bf000ed0814602f38c01ce6b9dc8006a0800b15032a24801a3ca9000046080099b00903c8024162ccc01fe080f121005af080cc080018d00a99883a808432bb000168802c01de90002208146f500144c80564b6a00000a080c577000e04807208002dd01954880140489a0002a5418ac003008001a502fd5c8006af51a00004741e880032704c74000c0805f090258648016c067b0003e450c64002204ef90010a05d76c03c0a8694400cc0800fb30af4e4802214e44000d2019e8400080495d400760ca1a0002a08080f500b8ec806e081aaf7000410813e,
  0xc04b8009a080bd67007a64801217aba0002a080269b00075c80086067540016080015101845080180800d0f003ea080360467c4001a054bc000b808018c100a6b080d2083d6010000fc80380800fb501a56c8072160ee8024a080049d2e89e48084080074f05085c8162024438005a51ebd401be0804f3f00287880e40807dbf008780820e5d2c4c000e08048550081e8800c08003fd01315080ea3fca240036053590001608119e70005dc801208004256a56608066080036d014424805c08010911c946c804c08161d70003b4803c0801b9d00b364803806d5bc00540809a5700773c80660b5c480012031474007247132000580800035070e9080683ef86000120802273003974804c080448300d4ac806808023f900f9a4800a18b10001380800bcf01eb10815208032f30054d480e80800a8101f26c80e40434dc02301eb89403700800277019ee480ba08009e3026d60800e,
  0x8d3050004e064de4000a03cde000840e84e80006024414005c08e34c0016083047f0000a88044080872b00076080164c9c1401807c779c004a0812f8f0003e08186cba464000c79733c00100803277002c4c8018083794f00068481582f4b9c01720805e2b000c18836604715400de0800655012930809e8139ac0036081bc730001e880780a4726700000880940800aed059010802a387ec4000208006df099c98801e08000e30fd30c8024080095549e40480a065e08c002a0816f510006608008080011b08002410a5731005808035b700a7a08038080150503eab080100800829017070800c0810777000408806008002570287b881106731f801b00a501a1000008831e08000e5080019101d3e503784a4ea4002404795400220800f5b00138080380800aab340db0802e080011b1c311c801e08a138004808005f300bf8880320801e8900185c80640807f3100063c8050051c8c0012,
  0xd5e28c001e036a50009008001330229508030080017b1201b0801e02ea7c001265e8f000426e1e3400960800fd937176080680883f000cc08021dd03983880340800d2b4e2df08254829d0800300801139003b18806a082ef0f00078c810808016e50369b4808c0800fa100128c82224da7180072239c84000a0802ed3040710803e38ea3c00640800fbb0080ac8050080085f00977c801202e228006a080064d01a94c807208005110693f0804a0c9828300000480e2080098f09ef88802acefff4009001b99c00780a777f300000c813e0800eb902197880800667d802940801979008890805a08001c9034e7c800a0801a0301c278800808e028d000038807c08838cd0000608012168b04004e0801693004fe081dc1bc1d8018407a46000504ad640008208008adb0af6c80500865abb00004c801215d8080018155f0800040802da1076ec0804a7c816c01ce,
  0x804f7b0207f08008db6940004808154b50000d080060800a8b04270c8078080218502793480520a5990004e03e454011061ab6c04e4080044900351c80c608051e30021008002080f42100165480120818ebd000958801c05a96000205074a0004602a63c006e080765500f4b8801e1f0f3c004608005990124b0800208000f10852c48046082223d000660802689428c0016364ba8000808004ff2f1478802e080065b00234c805008000716010dc802a080983b001b5880b2080a9df0006848020080177703a354801e08004cd051d888082080429d001824804e03c558006e4d0f7401440ad4c400100a60bc07460610a8001e080003b09ff4c801612acb0001203f53400262ce120002416724800600800de5217e38805208023830f573c8056632198005e08004c724869480b61c1ea000424008bc000408040df019a7c803c080035911271c8018,
  0x8009352ad62c80a8080ed0700264c80560802303000ac0803c01ee48048c08032cb000c70808406fba8004e08004ff004c4c8016080a1ad0001e08018022ef000b07f63900058034560002a080a9a30001a48026163c0000044bed78000c081d11d000ba0803cca237800180805a9500a8d880d4080904f0002308076045edc00b4097f7400560805d4701ee3080d84d71a0001208049e500131c803c04445c00240578fc00dc0cc87c0042100002f46f1408018938a3000c60703a401a0cbd484042a092b95d000030807e69fd5c002c080305b0005748006021f70001c080046921e80880a208608a500003c8036080011508009fd00cbb90032080538f001dfc800605e8f80094171cf0001e5aad7c005608000c1112618801208087a9005d2c80420804c3300b60080dc0800611002fb881e2080007f0d28d4803c080024103cd0c80040804c1b014d9c805a,
  0x4b06f8008801cff8003c0c3930003e08024c508465c801c0800e5900122480502ff66c0022080161b00af68800628758c002406777c0036055908000e27d30c003008018eb176e0c800408016eb00f45c802401da24001408044bf0012ac805204c800010408036f70056a8823208a4daf00005480a80441b400981fbb54001c189c24058a4fbb68001608001eb204c54805a02e878002a0800c95013be480360800cc7029cb880060813799003dec80300297b400124c3f3800206749c800065a6074000610ef4000100807bef0001e0807a0801cf3001fdc80100816d7b00050480480800329005e748032080170f2109f8801c0e87a0010a6713ec005a0800251179df8817a6c9f7400ca080204d00ad108032212edc004e079df000282514c0001a08026f5006d64802e0800137013ef0809e080510d0017ec801c,
  0xa728b8004c080015d08001fd03c1b10036042d8c009c08000ad040bfc8012c3b868007425bbc000520802ccb00fc6c801e084c600020080b99900116080760811fff001b6c801810c5e400324cc1200024150ab800762ec824007a1e02a8007093dd5800de082de710000fc81b20235e8000c080029508003b30055a100cc0e97b8019e47380c0282081bec90004d880360cde140046080047f8b5750802417ba88014a2b5c3c002c280694001e089af3f000020801e09c3a400220803bcb00fba0803c22dc58003c3c62d000328312bc0052179e68002a080014b2db424802aa7ce8000180800fbb0021f0803c04d2f8003e03dacc00f0080715d000e2480b808008a500555c8102080042501e6a881c4477f8000ea08013c305029c805208007bb00ead8807a027acc02fa100001751e4a0819e082c94700005c8036,
  0x80016708003f500e95d0040d182fc001408013df034f0c802e08030fd05235080023242240012082b7770002a8804e035ccc008809703e300000c80240a7db401400dadf4029240cfb001d6024cdc002a0800d13036b50802a0804b4901091c8120080146f000dac800a080657d0025f8803c37a7300012084aafd000234801a4dd188003a081a11f000dec80500800905009274801e0d4ac800c67b35a4000a080f38b0003488020080285b03267880100801feb05fe688054020a0000320801a6b006f7480dc08332ef00060c802a132c9000540f23e8019a0828ec700067480100801529001c14801aaa816001d868145004100800107030b3081981f702000540863a1b0000988012bbec1c0034123e1c0012ac408800240803a2703384080069ccce4001a080ae6b0002808028026070001e731f7c02600800e5d08e94c801003d9d40086,
  0x3a39f80054080151725c8908006081242d00077480840e84f4006208003050b58088016309b34004406b764001608004b10039a880440e075000240266f8000a08000bf0c414c8024041514003c5f2404004808020ef0156cc8008054bb4027a02064001040375e800600264f800120800d690025f480b808002cf03b42480126dd9400036080028108005170063550078080518f009da480c6080059310fcf881100a583290000088148629da8004e635d6c0026080092b0031c08070080006d0497a080b4080006508000e3377c89002a08026d50165fc805608102ad0014f8803c03c58001e690e75c02220800727020d50801c1ea788001a0209d40082080000d198600806e09294d900002c80420837b650006e080ac080511100c16880120802f0500e2a480120802831066900811c0800511d756888096191bb4003a086d2dd000078812002d64802460801dc50249b48014,
  0x8b47bc009a06f3000024080180703967880425c592c0012080012501b1b080240802dd300d2a8801a0f53fc001208006793ef2f08046080c5750001748104052ce403400838807000654808608001dfabf8308018080090500232080700800283b82cc0802a080044504b51c80bc1738c40198ab9e8400040801fe71287cc800608017b900fb7080904c4df0009e08002cf00aba480a80803b9b009c74802208024d9091d4080c008058bd02214080f62bcdac000208004250381b0800c249da800220801af3009ec4807a0800133012e80801218d3f4002a0805507000938807c08348650001b0801808000fb26df60801440fca800a05e9ff8003e0812805000cbc81426fbcb800d41e77300078080060d002e608058080118107af1080d88ee480003e098314001e080011b02ea68825802037802a00f1ef8003408025130645908078303a80004a10d554000a,
  0x88689d000038800c1406900108021c20002e080fe4b0004ec806e022f88002208105050009b480080c2c74006a08022630042008066080002f0a466480120800277149070806603f8f40008b20bd400480800b51065f54803001bacc000c08007b505a2bc81fe049d900034080017b080037304d479024608013af074184813e08740c30000c0808c08011f544f9d8806642e98c0012082f14f000088802a1112e40046080755f005e98801e0801b7301851c802608221b70002f081fc080017f0fb0b88008080221b0031a8801e0811d3500121c817e08155110000f0800c1404780062080045d00b0cc8030080010d060d3c80f608007d3002ca88022084e06500018c80ea0801b7f0751b080243b11f8002a063c540026081b0800040803fcd0051608026034364005a08007130051e0802808002230e12d0802a307aac00a80801597001be4815e080157f016490828208007c900fdcc808a080016103b2b88072,
  0x899bb300003c802610a968000608009f500453480040800655080a24804a0d45a00006080029301109c805aa5ed2001800800b2900de20808408007c916233880180b271800420804847002d94802e6c766800c2080f97100488c800a08000951389f08012080007105b17c80f808044ad0010f4806408002956c9b34818608375ef0003488084080018508005bf01bc0102360803aa900421c817208d3c870000308002080055100cb0c817e093c3000960602f4003205986000300857f29000140803408b354f000018802a03f024002c0807fb5002f54800c08050530003ac80580829e6100014481944026a400160e57d0000608030fb03780c810408012c1001c0c804e4d10e00018080263f004f908064080877100547880600846e4f00004880381e0818007893f7b800a00802419001398853008026c90396f8800a578874002a080041902fc40805008002ab0b786080780800f7f0426b0800a0801a7b001074804a,
  0x8001a3055a7880f008003f11179e8807801a108000a16f74c008404d1b40078080127330498c800c0803ec300a0ec8008080023b025c1c8016080534b0003a8802408000498a94e0802c085469d0001d880c40800a7f046c80803631a694000e0805399033f0880720757dc05a608002d708004cd00d7a902820811a230000dc80b20229e000420800a9f3bd4bc801e0800119096060806e08002dd012b2c803a0800b8d016770801a0809d270046cc801611a5d0002616b1e4001e080179f083dc8801007cb18004e080010700ee44c00225fc18002ea7673c000c080130700114c806008006d9b8a364801a08024790098c0801e08059d100740c8004080035f29402480ec08001a50f2564800a08002950070b0801208099e5001ee480f60800bfb086700818c0625080558080059501e1c88032b1b71c00b408020e7024ac4804e01f810001208256e7001084800a0800565202cc880060803e7703741c8074080128f003d7c8028,
  0x1025a0000c0800071115518805a0800bdd6371f481d40801acf009084800c6e89d40038d2cbfc0036078c9800065a12d4008a0806539001b38817e0808963001dc480a20800b4700ece8801e0800a210016ec803208000679214888184080042d005af0800e08bf39900002c8012094b69700001080460911dc0008a882340054080634f00658c808a0807877005be8821408034d306b9108122081aa7300011c801208007570b432880120802ab9000d0c806c0800e09002984800c080867d002044802a080763d000ee080c42a87d800920800b1500d48c81b60800cc703c3f88156085d70900004480e4084564900019c802e668b08001e0a23d3500000c801a51e368002208002ab08009050062dd002001d114000a07b570000c08002830477d88062a6c714000a08004c7031ec0803c0800251007968806208001850196fc837001c56c00b00802fed000d9c8040080015d080051b00d1ad001e21a248003c082890005c,
  0x80064d0ec4e88036080050b483914800601e010006c08ad43b00009880f64730b400ac08a53400d4080022d00b4ac801006c60c001e080041907c530805a0c14dc00061c65300086037a5c007801c97c000ac60ae00024080035f0181f8803c18f2a0000e2286ec00480800ac10043e480be9466c8008c09cd6001fe66e91401425bbd20004e5262b400083bb21400520803761014cd0825a08a98c002408100510004f4805462be7c007607a940002604ea6c0028080215b0006fc8050080044500725c806a08006fd0b1ed0801e0997ec00ba080465d025f80802a08210b900009c806608002a11caa60806c08023f900b178806205396c00820927c00078080012509e430842e0800ae58b41ec801208057c50026f08090059230001c8e951800620800481013364802208002dd0126f080f203274c0076,
  0x4afa0000617c28c000e080060713a8d880586f48480026080178d15012480162d0a5000e07e8570005a08009a30054bc85e20800ab5035cc8800a864354003c08001e713941c8018030474002608042b5002230804c36f5e8005c035fc0000c080023b0249088052081348d00042c8044080605302670480420817fcb002078801012352800122067e400501e5e340010080db25003b64802c081d6db000b148028080014b00c5dc806e060b50002a1e9d4c008a5ee4880010080badd003258806003ffd8002408006232bf3e08054a6d388001e08d5dc001210b7980006080158f02dd14804a08005650aec8880780231f8000a04b324011403c6e4035611b82003f404ab3800260800d6945913c806c08036590148fc805e02ca780012080074b01c044801a080040700bb40805a080f0ad00091c800a03d9f80038,
  0xafb18038c08006170c7ee0816e08827400400801297015ec4805634da8800100802e8504acb8803208005bf0699c480a8080f2930002d4800424ff6c000c45534c004402890c00ac48f114006c6a137c002a08031a9064c9880088be15800060c3ab3100000480be407c40018c22d748000e0f969400060801693237680806408008a50021d8806e8e115c002405a244001e0d5548003a0806317006804801a21775000782effc00112081156300246c82b43d17ec005a080227f00fc80802a0d19ec001056ec740006080031d0a3b0080320804fd901eb6c805405b0c4000c7412ec003c0802fd1000e9c805808011ef0512dc80240802a890ad1b4809602e140010e0800515080064100488500920817f5100140080400801aa7004980808c0871e80018d9a4f800e808000b508000d307e3d900083fadc802340818d3d0001d08028,
  0x80006b08000df0225010042082561900015c802c0b0da4006008113390005fc80220800a6107596080500801dd7002d8080660948ed9000014804008098c9000da480540809b8d000cb4804808001a308001df036dbd000c1adbac000c1ab9d4000e01ae700010318150006e020a2c001008019cf0267b4801e0800115470bf880300807f3d00eb688024080909d0072308042d7f6f400141334a4001cb0802c001e0834de9000090805c08030290257d883a00803f3d0006a88426082563f0001a4800c104cf40012958ad000321b065c005e080004f080007103b9110024c02bc8008001c2980028535de80006080179b0611c480680804e79018404801e080855d001340801e03ddfc002a08014210f4010802a1ed1e4002a0801aab004b388012d25f74012a080017b08004ff024db1008c0320c80040081db7f000e5880360fbfdc0056080a9df0003e080a008005115602e0804a0800115667da480ca,
  0x929d7b00001480340ed3540032079d680052080a0d900a044806808b6081000034805e08107950006d88026020594009426922c002a080594d0010e0803c08004813fc438801e080189b0134ac8044080036d037fac804c0800949008d9c811c0c02b2300000483b2029af0039e044674000408c655d000024802608109670005e08070080b069000c0080a815f7b0002a0805cbf005e14801ab9ca58001c080014b02c9d0807a080134f04525480ca0800c5b02c748806c0800e75006db08002154a24000617be8000340688f8002a4a89bc0020081e9cb00018480640800fe951756c808c01bcdc00100803ad5001554808008081890055948036407648008208029650513cc80a8097af4004404ddec00c40800e714636d4801a0b018002dca51988054c08000710a63f0802e108e94001a6234a0000a0284c40048080134902d894801e0800b9b03b1c08060,
  0x8064c9013ca4800e023818004c01b30000200801aad002fc08058080009508000e91b747100fe0847a610002cc809a08006d3285de0809c5c5608006e0804a89002474800a02d79800cc083c5b700042080ec0212d8001c073a10009c080c00500013880600800223047aa8808a7be694002a080b915002130808a01de140056d27b100162399e44027c09781c006608000e51d2838807c080002b37c95080720f273c0036080025983c5e0803c08060d9005b98806e080112d014c8480f60f4ee0006408000ef080048b01e1390036a4b7f4007826dd44002608005152b2050804608004c70b7da48012204e40008608013ed00c8e48012a56950001c080159b2c6148809c0803541005a6080181af910000608004e109d3a48054096504002a080337902776880300703f800060802303020d848018ab186c000608025cd006b40801a081d0b700051480300807d77000b6c8084,
  0x81e5bd000bd48480080b587001814825e0800d8d0269f880046d8360007e10d31c001e43db68005c2202b0000a081a80d00009c80920806a69002ae8801e0819f2700103c80284112f4002a33b508006c0ed60000024481bc008e0800c83004020809c08018c7000f4880980f804801cc080008908000ad679da100620d09cc00dc790f8c000e8e4b180634080008b0b856080020801d2107750c80160806713000f90803203dd5c007808008334d381c8004080228500816c800227a330007010bf90000c0800251024fd8800e53831c000a01ac8800060802e190105b4806e0839c000068c1dc4001201b0b0001075219000260802e2d015ba4802e0851b7d00004880020800b3f001c84809a080452b002190801a080c311001054803408004810171fc80d20801e8f000b1081ac08000e30363088102c274cc00d20839be70001d08054061748003a,
  0x8004c70038a8800a02fa54002c9ecabc008208001b7080033b0157c9007a815294003a083850700015080261d78740034080240500a29c8038cb100400f607c94000220800c77218bec81620fe20800380b14f5f0000088040083832d0005888038276d78005a0cca64d000004801831880c0052080de3b001530808c080142f0b5bc8801cb97780006008008db5e92c0801a01a72c001c09195c0012080307d008d9080f02429d006200eaf50003c075d18000408002c50065108020080028717707081e40c4ae8000c7921b0000e08032ed00766480720941e3f00001080160454d4000c099173b00000c80260852a0009a1a2bfc01165c4880002a081b6dd0000f48012583a38006417c040005001e22000523116c400240801a690868bc80841e066c001208005b3380ec88018964ba8004e08007c3002d54808c,
  0x80215f0255e8804e0801ab9005f8c800ca3efd4005a08001e72be9d080a80284600004080015108003d10268c9006e080059900359c826202eb48002408001af1790d0829607604c019003a8b4003805573c00060a20b3500000880040801bd700612080720801c4b10df9480fc08021e901d8a48018080016f00a37480020801ca3026b10801291e2fc00161c5fc000026229ac00b4080792b01577c801203e170003608003cb1d7124800a08000c510a91080f82c75c003a86dfc10008e080007f08006170503350030b88b04028a09c82000400803901002fa080c850e210002808005d5020280801e084805500015c80249759840024020b14003808004b152bb9c8054080ef450051748006080006507b89080ee09a771b00000c801808031d500060c80440801b23148c3c80360274100024080006705b79880162788ec00020aff405000008804c5467800216080118107db148356,
  0x303c4c000c0805c890027bc8012100bb0001c08001cd080055d01c819001e0801813020094803c13c284015860888406d60bdf1800144fada000600402e0002257bba4003803b4ac00120ddbe800040802ee7001980801436f2d800120801d7d0079f4809a080009d01b90080380800059080006b276f51004603dd4c001e01e078009008a81fd00001880d24cd46c000825b58c0076080457f0038b880b60816103002ee4800a08008ddca369880020e8a3c0042094c00001c0801b6b007d588066080281f003a5c8002346ca8001208cb98d00001480cc0309ec020e080033701392082821c7f94025a5da468006408453ef0000608072080008b0800191089ab5001e080f0e9000180800e16e6f4004e4c317800640802291070800803e083071b00070c801e08000ef07719880520800aa9068a54801e67198801c808014b129e66880185a35280008,
  0x80b26900022481840804e6701da0c83a82183f40060c2d7a40024080549d000fb4800eb02628000408006cd005d30801a0a0144001c080082303953482a606bd78001e0a81ec0008258b8c002a36daa800300c6f38002e088e8ad00009c8014080227f00096480120804fcf0002f080120811cf50004c4808e0800c7723d09080242d3198006608c5b0100003c803e080083f00bf8080fa08006d30023c482060800d2d0336808436083afeb000054801e08019310ca458804a13b0ac001608011ab04cfc8802601d65400a8080105118f8bc8076039510009c01a5080086d7b5340070080097179c2b4803edbd2700034080a2130050b880142251600082040e6c0068080a4d1000734800a080f6dd006288800c08001cf08001fd00a6e1005c105718006008003d1006b1880103abf18001e0869c61000114803802d104010808005570060c4809409e6ead00000c808c,
  0x743680016080260b00672c8078080377f024dd480c8080ef7100590c8022296598000e08000e3080043f00fc7d001c08000650e658c80720411300026080467900171480c4080016f08b3a48068080065b0f67dc823a3f3d58008e0801f3901ef0c8038083c8e10001048034082a3a9000444808408002a531b77480140800be1007b948030822fd4000a11a84000480800c73092fd08062abf7cc006a082c053000768803c0d76a0012217725400063e947005280d6a00005e08003b9050fac802410e90c006c080210d004224801408010e7099efc80faa46ce800480e9a780068522aa801fe6e0aa4014a08003293cc9f8800608001fd08ff3c800a338ec8002408004d58832908050d90fd0000a1e954c005a57e298006e080732b00cc4c8096080047f08004ff0044c100ac0803d43005f588024131ca0016a04dd8c00040538d4001a103ab000ae,
  0x39bb58000a15ef4c0014080072700662c80a623ab40008a080d9d30045e4801eaf57b000860fd07c040c0841b7b00008480200557bc0028081fd2d0006cc82300804a81021e6c8046081732d0000f080084af6c0007e080005924826480540803dbb002a04802a080006514a6b88016b399dc004208010e72335c8806637080c0068124dfc00c48bfe8400200810f0300073481d40800e95003aac805208008e131a2f880069d9d1c001a0825d81000238804c08016690069f08018085f3450001208054058848011427381000180800dc901e1208014b4d2b8006008113810005f880180800d1310b5d8814a080022d0446a485e00990fc9000024803008024bb03ef1c80080322f400060857f800e208015910050dc800c080008b03558c80240800edb29652c803e080395b0031888052080264b00150c81e0197d8400080800e870010f4801e878f480046080122b39a38c8002,
  0x7b19c00301d17b40108aaa19402fe08000598702a0812e0800f43044714802208000f1239400801208025cd048f0c806e38f500001c081095d00106880d2052f440026080963100df28812c06cf8000160800ae70f567c80080560d400700e478c006e610fa8006408001b100ce408002084b05300005c802808008710128dc8044031934004608043e7037de8802a24a104003c08008db81f62480380253f4013c09141c01160835d8f0000e881f2aab25c0058080be93009924811c080e90f00032c82326ccf4800127d8bb4001a03b71000fc083419f0006b8800a08000e50866dc803c64556400b6085736d00010080a0080249b000cc080f2c27fc4005e32b7a00020080069d193de080280ec130000e08378ef0006dc803a080062307e0008006d4df9c003608ba09100001881dc0820d250000d0818a0812d2d00042c800c996d74006e,
  0x804fd901845c801ebca6d8004a04b07c001c0a0605100000c801208029a70007f880324d024c005e0807ed300046881f267c4dc00060801aa700da2880a207902c00140800859005a64812a084cd5f0000a8803809ef68001008195bb001338800e08a303300004c805e08006470bca00810e2461ec0372080055748d50080de08045a30162b4800c080033710f2e4808a17f3880020404fc8001c05d5a0003825871000540806fa300026880420805beb00178c80040802ddf0008dc8026080017507d7d0801808000c5080067901868100062a57c4000408001d306666c800e10e29000904ab3f0007e080f961000c748036073b88000c0800ef900b7b0803a08cbdd900008480d408008ef0e9aec80e4080052700357481c0029b44001411ed7400b802cbbc0104080af270001848024080092b0157ac8012b2a3c00022043cd40024080011500f81c809cae345c0038,
  0x800c9d00f9a480064a5be000243eaff8001e093f4400120b2bc8003c020a40004c080010d08009490103f9006e0478fc0166080139f087a80805008403a50000e081cc085adcd00019881320806467000f2480020802a55001d60801c080188f004f988006112adc0026082baab00031080960823887000574804c08042190025d48056353060001e6ec89400400801b3b069c24800c1fd394002a08000fb5915b8800208ff5400ba0607c00034080006b033b8880301d8698003e08001c90143cc8510ce8ae40046b80d10002008036cd0034d0801635f04c000608004c700319880aebd6e0400200851bb900037480dc08029030c80048074034a4401a40800469003a3480540d912c00580fd434004e7814a000505ff1400034198f18005008032cb003a78805a08022ed028664801610fe18001808001cd176688809c08029c3002c708006,
  0x800be900264080060db72c002c080a33100520c803a083b25100031880da080081500a6cc807608029e900490880e00ad263f00000880c0080b15b00b768822c86367000780804c610003c080180803607017550800808000531016008034085bbcd000048800608008e9937ca48032026548006c14a4f001ea0802c3500345c80aa392878003608002b300c12480e208082250001c88282100004975cdbc80c0d01bd4004409d33c00480814c9b00011c802408058c70002cc80060b4db8003a09960c001a615220002808016cf00d950805a4467fc007208075a7000948814a080062f1c3e9c80c6080003d0adb388260082019500035880280803a2b000768802a080015d0140dc800c07c5e40002611ba800604ee3c8003a0802777002cdc80a40801e0b002434807e1386e00006080f22700266c801c0877740032080085100aad8808a08c7bc000c2872ac001e0e76700132,
  0x8003e5020ef480460802cff063d088012080cf7d000234809008e9c7b000054800c07e9cc003002585400081fd024003a5d70f8004806f1f8000c0800d1f019c208050b9878000120a4704007c0824ca90010d4801408004fd00335c8028080097707c44c80081afa64004e01aa4000b40d25c80118080384b00dae880a4425aa0002247edc40072080121f004c0880f2040c64033c08040eb000e8482da08005fb00a218800608000e5031d7c807a32dc28001c08000c5033f3080320800c6d5d6a94801808112210028c48024020dc400100ca194003c0800bb7001b9c80422dd63800500805dc101a79880542423f00144088d287000038801008259550001c88056c9d36c00640800955007044802a8e1c4000240800f6b1d0bf8802a0787bc00960815ad9002c88808c0800f4d1f63a0809a08d4f2d00006c822ad6cf8800166948e40036,
  0x80544102fb98821241053c00d60883b75000138805608010a311199480d008006cd459e7c80ae08011690035a08030080026964050080902903a0000808000d310943080de0fe654018c08008ef059ccc801603e5500048080017b00c84080ec0369980046b7f804008409bc43d00000c80ce0a3f58003c08010c1036bc080040800a810024a880c0081577b000288807408014990016d0822812040001c83cecb0002408125b90018b8802e08013ff00443480c008005bf00bea4807e080727101737080840804ea1004a88803c02da50004e0807685000714800c0800fd1084f6c801208003f50b5728800e0800071054ddc804c08371e900050480024f9ac000220800d8b2b1bec806c080353b0074ac803c080161b0e9874810a08725630000b8819268926400040800293007a7c801a0800e590090388054d6ba30006c6aaeb8008289f9dc02ae107858011a080037300777482640800755144f2c80e4,
  0x1c15d00006112a0c00180824a2d000194802a08003a1004d80809a0815f2b00035480921c298800c6080025701c9f4820212265803500804c4b005258800a08054fd00189c807208004fd0ee500805408029830b7eb88060b052d8018c0800095038b80802c24ec18002e31c89c00087089d4003608024a100133080c62a5b34002a081a2c900017080283255600038081c6210000d080d2b8d86c00880854eef00020480080800a611b8e7c80700e4834001808053870030b4800e037340004e02bd5400120804a0f001c0080460adc34002c040ae402640800e7500232481e408b695700006c8176038920003a04ef84002608003d102d8e0801e2c012c00101281b4000801a264001e0eee3800a8161e580034080040908088080060523bc000c08078fb0004ec80125703d8008c0800761005ae08018023bd0010c,
  0x811999000aec8258080071f01fee4800c080617900282c8536080091d00511080244b10a80012080120d1499bc801c08001331f30ec801844abdc00240805f1100ad3480440802b6d002d4c80640808e75000264803e01e20800820802da10143348054080115f001944802608011fb0024b08084d1a958003601ac6c0022080cfcd0044b880e6080619d001c94803025330c002261c66800060870a0500003c80720de318005a1d796c003802e75c001208223cd000070806608100b10001cc8048185b5401560801a1105c7e883e803b418031272ccfc005008c3ea7000064801608005cb02b96880020ed4940004080094343a49c80200801ead02588c802a661fd8002e435c84004a0807e5500065881420399b400ba08004c10030c08030082abdd00006080f0080e3d100018080ba3072b40044b78074001eb766b80012022f4c00708abc34001a,
  0x82fa5b000670806a0800e090090fc806608001d30800257034711002a08001332513c48006954bd0003806224000100814fe7003660802625876400660a6838005408010510e8660806a0b7534003c073b54013e0801499005d78804a6c3a4c000a0d41f0005608005270077fc803408000a30379748048029a24001e02307000d205276401e2080303b0050d8831e23d0f4030c4da71c000c2984bc00420801c4f005078800a027b640012080132d0a9800804a18a3fc003c0c5b0e3000004811e080008b08001f31f828900420809c2b0003b4806e0420e80010081abe10008e88062080107b0a23f480160809ac7000348802c0e2570009408010c101336880240806ae70163808056020014001c080455300156c806608005a7005f10801801a5200036059ff4000c1195d4000e080035b045e0080880800d030164d08030080020901f9b08062080089f0a5c948124,
  0x1ed180042081c28300010480360800595002938801c0eeda0004808006ad1ffd7080128809ec02400840faf0003cc801a080150b04a2e880040b59b000a41049a8003a0800e27001464806808080e70037548024091c293000014803073f3040034080042700be14800e0f45e800467e126c0012021cd8003e080036d368d7480540800397666e8484420800161016ce08066080286100c8dc825a08007d3069d6080240197980046116424000e0807e43000610801c08004190039a8804ab96bf4003c08014590528c480ea282c28002e0802665000c848024080031da87a64804840ca940012080010d00e1008020032540001202cf240022952b78001408025f9003490801c0af36800801d03a80034530b50004804f800022e08006fb0e4abc802608000c501bff881862b5854045001d17c00c608041bf0005e0804c0801b55011208802c,
  0x8047ed005118801408000470800355036ec1003c080f0c50001188036130afc001c0800d2d05154c802a4bd650000e084653100003480160800a7f06a7e880202bef38007e39a80400f0089e26d00004480045f106c00561c78b800964f9db4021408007db01d04c82c608020ef0015b8801e080358d00058c80220940c80050080f121002b188240ac226801240b2950001408001750702b8801608002ab0e32a480920801e71003638800a29e5b40044052d8400282e43640024080364f031cbc8024080062300e40c803603c8d00006080016f07dd8480080ef2640028080195100123c803c03a194006808a7d5300004c817208016c32dce288056080683b004ce4804808489fb000154809408005290058bc8158298124028008033cb006c9c834407f94c00346e5adc00620803a63011230807848cf40005e0800907009b7c8012080026b005be080121c97dc001a,
  0x68a8040038080f13700051482d03588c4001c0c2cc4000608005570083a0800608024050010a480860800649010078803a08010e700af5c80260f5bb8003608019b50084048054080b413001a2480420803ee1000590803a793854001e080023b4eca80801e02337c00420800137012e408048060630005a0d5534006208009890c74a8804c7169a0002408007cd0048a88036080b56700036c80240801d890075e4801e080010f00e26881ce080755f014724801208001610a5f788134080c8810002c08016445ee400aa0800a31002bc080340800de5009888802a1c21bc0050072a9402ec0802e370009e480601a0fac02fa0415c800360805945010d6480140800115080019902ebd500069c434800361c46ec004208bb53d000028800a0800ddb001cd4800e049888000408001f7212310802008009f5002e90802232457c011602b9600142080061f00ed3c8012553e7800a8,
  0x80017bd5dcd48008080490d025e64802495014c001c0402b4000c1156ec000696aaa000140863e5900002880849cf3500058081800d0003c0824608acb6700005481463a589804440800061080010d3a0ca100180801e3d003170801c080041b020868806c08001010187e0800208054410068d4806608014330050908060030430010c268fc800fc0801c3300b040805c0813e0d0001488010080e1890001388038080279d001c588036084b2cf00005c8034080003d04f7048062616e2001a808047cb000570802a360e64020c3ef444000a0800347c444f08014110f18008808024a107057880e4087b10006e08101a50005d480c00800dab003ea480c410532400da04971800ba08013270495a48252080103d1408a0803609b31c300001c803008001bb4b81ec800a8cfa0000120be074002a08003b3008fe880960eea3400800b7e8a100000480d20800ceb009328807c0804801005ac08066,
  0x4371c00260808927000910807808017411d0d808018085df0003a0800cb5004584802a1dac480116080227f003e1480a8080062f39191c86ae0b7a70000c133fe80010051eb80006092904004e080032910ca1080201e68300036125bf40046080013907f458804202424c006808128bf000854805e07d7180048080293f000c7880302fb8a800260450c40054080644f019f9c800408039eb00ba9c800e084db81000080800a0801543008b8c806e080090709d870804608021410848ac80020800151106700807c0811f8700202881ec082de2f0000f0802c081d2030001d885e008a91a7000018802a119ff400903cae6c007208002a572ce40811a080146f20fbd48008086874900004480480801115228094800a2b5e58002008002b31893e88030080059900da48806608047a500d72c801e02ad700010079290001e03ecdc00240801fe700237c80620800407003748803a,
  0x8b46b4008208005db5e87e08134037b6803ba489704001008001b100d94480720829ef300084080c2592714001e0800b117896808054080027707a708800a6a0f74004e07a23800320337ac007c022ddc00f60a5d2000a248183c000809a3f7d00001481a80803a630010d4809009d73400382bb6040006049a200064080001742f888802008002e700bb888006499fb40016080a3730097e080080800aab0418108016088dc4005003014c003ab59e3004820422e400f605eca00010081c27f00090080380815749000190803437ee280012081715f0000b481105e0d8c00c4080334100053480de080007108000e50866a1003e08003fd00c61c80420801f85004960805408000e908001a3011c090078052b08008408001f3080029500c701013c557e68002a08022c00120800047057030801208001e7940d6480060406e0000e0801b7302216c8004,
  0x809c350001a88010baa0f800c21346bc0010080035903c5ac8038080028107c72c813008a48c700002480ea08030ef03141080240800265019f688014abdea0001c080bf8900013880200802e93001558801e03e2cc008a0835989000358803c1cbfa0002a08496bd000134801213e358004217ffb4018c080762d002d7c813004281c009c72bed402ae0800eb15d7ca8813607e2ac00620806fbf0051e8804004d0b800440bc3e0001c06efb800480800fa70f7d28802a08026cb0035648134b18dd400120566c8002492f4d000ae080040908fbfc802e0275b800060800599346d7c80200801a930f473c80ac02c5d4003c08013eb01a91c80060814f530000f0800c01a35800143a0e7000580805c7d00db608260080022308002410138210036159eb4002a08332000120848a9d0000448046086bf8300009080060a03e7b00000c8032080122301e38080ae,
  0x83c491000474804e0b5f3800020801a7d002bac8018081ab6f0006ec803c0800a575fef548028089c9e9000024801a0f098800703f733800560818a3f00083c800c08007e11720b480400f720c00860800407356e7880220240fc035a08086cf00906081f408002837ad5c8803a08058a301e06c8002080001308001df16bac1003c080215b004c188064650b80017610e84401f22ee170001c0800bc3006d38808cc3e92000584a7ff0000208b6a3d0000148052080006b08000a31c95d90006080281b00f69c801a08001f700b58880b8089d9970000d8807a083fffb00017c8012d44c40007008004e1005fa080300800455007b00800e10462400280277ec001e0801247014748806e28322c00ac080366b005994806008001330caf44846208005c9002ca0806c2c0358002a08005cf6160bc80b008075b5000a0c8072091210006a08000b304479c80d20800f310014588042080092503009c807408024f700bb94808a,
  0x800ce300f6cc80320827c490006b880121afe34000c02e9dc003c08017d5133d1480360802c690731a880ba090fdf3000014805a0ebaf0001602906400420800029844e6080200357a0000c0c8368001608006ad0049bc8096080549d011e50821208023630043248220080b3770001bc801a0801b3b03651880286b752800bc01c2b000643d7ce8000815f06800d208041110179e480040a61340062080a2890018c8808408023d5036c8081f008002a13dcf208002062654004e08167050005008004174a9800240800dd50a36b08018056e8000264f540400280b7ef4000c08009e322703480086e85440070cd8abc004e08002950eb440806644f34c03980800eb706ebfc830008caec003a2ff670003e262bdc0012080198102d3708022081ab7900126c804e09c870002408019450219188042080a2a9007914824808003d723a70c8070,
  0x1f5fc002010de54004e060358000a051e1c0066080128f1d3748801a081645d0007e48058080356f00087c80380809e8700090480280a695c005a08011e7003ab08062080007f0e1814801608000f101d3408054080087101f9f8805412f990002a165834020c0c158b5000004835e01e25800a8080037703eb6880180a87680002ae953c0054080091d1c452480600e2cdc003c080006513b914802e080039700d908805c0800f4d0031f08060080013d1155108024110d08006408149d5000300803660792c0144d0533c006c0800259074d2480020801e490012b0800657653c000a0fb010001a091cfad00002c800672ec500040971f10004211736c0648080d65d0046bc83180801c81085b9c8036302d60002c08011590831688006080b4950064e48028bf9a24000808001990383a4807e222ce00010080146f012cc0800e08010bb003b848034,
  0x800ad9153ad4800808012c13863cc8028083f2b10003cc802a0842ce9000108802408001250795908002236b5400be053a30006c080006b3e0328804e080d73f000234802a0818bcb0007f8837a6ae1f4023e514d5800b40801ad51805d08396305e2c008408083d5000bc4805051676c00065627f0002a19c2ac001008008dd0659ac800c08009715ab61c800e08028ed0146f880180815ba1000268807c08000590800269186061004e0801a93040434800e080fbe9000ad8803008001a5099e48802a0b8b1d500000480300a0d54000c08018851c8f74802e080ade70005a08026493ef400900801073023c848012080047f017390801809bc20003c0804a23000d7880880800251d914a8820c035380010e0801ae300358c80900a4a34022c0811d250027fc81fa0800f4300dd18803a08006fd008b8c80a210824000300800e8f01a2e0802015fc2000220809521005bd480260803a31002510810e17251c0118,
  0x8001330800199028d8500180916b4006c093d885000034804c08011a5002fc481b809f5440010041f7c003c0806e3300180c80080e0e94001e0803be301d348800a4b05f40012080138b0d359080141cc8e800de782014003a080049d00a39880de09e6bef00000c81f402394401f0070bcc003c0318cc003209dc399000008802204278c0020026d34009408001370374f4816a2bfa78002e080006d08000e304194d00362f5e30006c0285a80008053138004e080fd0f0016cc8144080492b0016dc82fa54aaf00088080b579001e00800209c614000a08003d702d288807408017b90013008022092b8c002a6c3ee8001808cb4a1000048800e01feec000c08006170206148198080224f00478482a6082c7df0000c8803a05925c002078e7a4003608439ab000218804009bc9ad000018803e0800f5900105480043aa1e4001a08046090007d08022,
  0x1088fc001c1875e40030086a7d500003c800e2603a80186022f1c001e0853e0900004081da080201b10da5c805e3694b00002080315d0005cc80282530d40060080247d000654803e0800dab011240838a081136b00250c8342080a00d0044d88012080059f520d3c800a0800b1b009150807808003473379808018d256d000300c9930003ca234c8000c08071c900c36080960806e1700063c80300800ef9018edc80383ece9c00b40361e400180800b516b9024823a08029d700da7880160801dd700e5bc805a0800c5f025ae88090080e417005dd8801e080041b02d5ac809608022ed050a90800e1b909400124a5e70000c08017a5000f888046029e5c00f2388c48025c20dd50002405f1d8001a08003731cbfc480040804d1b015bdc80184c37dc00141940cc004208002bd9c1d30831001f1700194a57018001cc6fcf0000c08158930008b8809e,
  0x80010d08001cd010679002a01fb5c004c08007e1002814808c08001a3020c9c802208002d7098cd08018080079f01974080020386e40036080016101bb5080be0820027000084800806f13c01980807e2f004d6c805e08053db0145688006080016101f02c803e080c8530002b080f0a6f97003480825a450004a083c6504964002e08414bb000048801e04e72c0042080013700e8f880180800449013398801808004251cf578802008000c7080013d040b29001c5be420001867e4500006080015b0177e4800208024c50afd20803c0800623008db881d4036580001608c7f0f00003c800e21ca5800b2080732100dadc804408001f700dffc80460d23c000800334c001386e89d0023a08000a761df14805802d264016a01ab58010c080742d000240805c38e61800641a5a400048080078b3095108012080832100300c801208009f500409880240800287023760802c43be180004080d32b0075c08002,
  0x81186d00467c809a059cd0009608010a30046748032080018508001a3011fe101aa061b74002e0821e2d0002d0801208006ad0a415480540800509004b24801a080014b00e530807808004d51f2800869c080a88f0068d880280c73f8004e080108501df7c801402bcf400182e1804003a27c2700062080481d0024dc800a08001c9042f4880060fd95c002608038350012a080600283a0001015c900001208265d5000234801e0800db7001aa0806208011ab0029cc801c087f8850000e4808408d653700003c814a08158c500016880e03aac9800280c09d8016208e164003e0293d8004ed1a4f4003c04c03c00400801693001a4c83a2035d6000f60807f19000cb483905cb7640012080050300df5080560f30f4004c4b39e400080810a71000964800c08003e500cd64803408000a306036c807a325a98001260955c007620e24800e008c41c90000888030,
  0x807835009dc0800a080041b01856480600b8a4c00aa140ca8000a08823d300003c802a08b9153000030802408007ed0ae6a8801e09438c00540809b930001d48084756924003208000ef05e468858c080124739c30080c20800d8115b63c8034080cb99006c848048055ddc0084082715b00053480ae0f02a000680800f1701f3d0804208004090091948004080024b1304f4807829346c000816f1d4002a036c7000a00802581002e50808a16344c003008072cd000414801a08057b5023dc880180554f8000a0800bcb6f7b0c80ba16bc9000bc851ea8013c080164500702080022107b400303d76a4007c51017405f002611400be01ca880008093e6a3000028801c080023b03b0a08072046c5c00200801a0505ab6c80240875539000154801e080077325b688801c061200002003b74000480805551004190801608000e3080037703b155003008016131358dc8020,
  0x15c31c0016080137b006fc0804401d0080006080166f00534488f8080085f03228c80e42c09dc002a08194db0001208006080348b0071ac800208000470bb8d0801010afd0002408e7580054080010104458080140801675006db880400808d0b0013c8805c08019ed0009e0802208006f7002c7c803e3071e0001243e904006a035c58004a08039bb00802c800a371ac0000608005510029c4800e05df28000608000df0b9a7c805a0800f47026858807224a15c0006080775f017288801e04c67c002e3c9150003206c41c00d008002cfb4621c8050021484075c080876b002bdc80766ca63800360804cf30039cc803208028bd000aa8802808035a100148880140802b31008e40804046bfc000cc0cfb88005a0237b400623b0830006c080016702859880364e07fc0048080f3c100010c805a0814665000c38806a60d9d4003e080010f02ae98800c,
  0x8bde8f0000a8801a30163c0070038424002a3dd520008c08097330002988094086b629000060806e0b7b0cd000004814a0801c450195708010080d8d7000150801408005ad0041a8800602383c001008001bb0800293010eb5001208000e30e7fa8803e03415c001e7a6f20001608001073157448008418534003410bf240024080023b12156c80860801e3d0603b88082062e14001e0397f80048080007108001c106a8a904640808e1f0001f08348169880003404774800540b7090003c07d2c800a831a7d8001251032400f20803cc700052080060812839000d1c80040802f6f004884800c080c7cf000c3c807e0800065033c4880080833edd00029880220800eb700513c804e0808131000258803288426c001c08099ad0002f48068ba51d4005228f1280030080091d002208805c1da820010c020bf8000808007c3002878802a98fbcc000a0801a05000db08032,
  0x80045d011f1c803c0800cb345b0dc801e1db488000c761af00044080059f002a5880d0077ce80014080a24300020080ba080b6db0084c4801003620400d407388c00a8050a14006c08059d1001bd48180dae6c4019808003f50042f4801e08001a501d6f080280801949205620800c0980e8000c66a2f000140801a17020cf8805ad8148c04b4095bd401820c33b8004609da06700000c8062080214f0011988082080553d0016ec8048122e8c001a080085d02819080a00821a630000f080900804eb50060f0801808005f30a32c0807e0242c4006008001c905e704802a0305100030080b7ef0078f0802645f79c002408041cb005e6c810c0802351005f34801212318000d40802d8007e0800ed53e729c80840804e79000e9c80a208028bb000f1083c001df30006601b604000409442ff00000c800c020364000e080067f015ad882680803b890106f88018,
  0x5422e000f0080059f006e40807e05b5cc004a0800a574f38d080060800f31012f3480660806817000ce8801e1175b40010082483b000324800208000ad156e68807c08009e30b070081520354f4020e0801b25004440801801e7b0001e220a3400da0801f97167ce0804e082bae9000754800a0800463069b10801808004070447c080f8080028da01770805802226000b06b77c0005e0485ac003808bb5c001e0b7ba8003ca9216001a40e6b48022c0803d75000b40800e08001cd8b438480100803c4f000834801433241c0066032e90004e691144002208060e90007b0800814bde00060080602f0171208010080c1330009c0801e0800823002f6480506400e4009a080b54b001830804a080285b000c64802a099178002419c58000663b10bc03940800ec3002394800604878000c60800c31013284800c0d4e5c0012033228004e,
  0x80143321e39480063a7cb8001e0800359d5218480140801a7b037694800c08000c501e4c4804e08001250126d080f40803e63017fb8802002f30800060c2164004e081ba0900092080342f7768000c08000350800065073561000c6e167800382104a800040807e790070b0803202374c02e208008291734388280080018d06b8f883aa01d3e4003a20f520001a080085d00313c802808102130000fc80900801ab908ae04805a080010f080023b028f09002a08041ab0065048032080032901171080360801127001dcc800a08001d30601b0800e051dcc00ae4e9ec80010080f5fb0003a880148fc290001008067e500e07080301ebc100026068d1c001c08001390800397037d4d00180e621400620800ec3002c38804050254800960599640056081081700104080160802ea3003e4c80a20806f7900225080380800b6f0127a0807c080026b05d768801a48ee3c00a86f4f0c021c080079d0023ec8286,
  0x800bc3163288819008012b5002d4880981d9db80046054d440030080007f105c3c80240800119116f04801a245680008409a83800100833e6b000108802c0800ad9057500804608018130df0ec80a80f01a40086080059300ef18803605babc003c02bfc40018080064959055480e2080023913df408140080238f014cc0807208497ef0000c480b20a5d9801bc08023bf11c700811408008cb1ae398802c0d2080032e080110b183a74814c0807ca300493480120801aad0074a88090080ed8b00012880122376ac001e080101f002fa8803608008150023fc80280822741000144808c022ad40010080000b1b240c8050080127109c5cc800a08013d9026340800c080069d0049c8801e0278ac00240801f490008dc800e0808b91000f88803c081c4770007908210081918d001810819202258c00ac0c5c1c0054266304003c080214f00bd848006081dba30004f880bc1220b00348080051b9c13c08136,
  0x3498400040219cc00e605c81800129cca0c001e232058001c082a05f0007b080b408018d900cdf880060805efd00744c8036861b10005a04625403840800b3f65f4fc80f20805e07000f50813608000f1041fdc802a081cfdb0001b0802a094f8c00080bc344003c0bbf7c000a2cc70000620803d43000c4480a204f3780010080092f05a0d880de08009850039e4811004f99c00120800089c2ee5880040e3f10001a09db55300001480580ca434013a20ac2800780800eef002128801c498630006e525f4401123e94900068080055d00ad80816823f650020a177e740144080ed1f0001ac8046080043f005ef8800e0801e0b0017548028080b07b0017dc803e0844fc30000a0805e0800295016b24804e0801b230d1388802a080001f0800425120bad00960800125015048806c07b09000260809931000e24809a0512d0006c065e6800b0,
  0x5e3074000808087c7003f34808e1d72d0006e5ef0cc00303d84ac02d40800d8d003a2c82a645762002760814f4700075c801416987c002408253db0000ac8036080892d008ba8812a080e1fd00297c80900806a910018548030080002f080038b262675000806a504001c0800a8100cb048020a6c82c002a0f02c8004808c2d7f00006880120802e25003b3c80a80fea74001c3186b4002008000fb080013d022935000a01c638006c1a2a40003219a16400d203e2e800c0080307d0664b88372081e7af0000bc80ac6951fc000e08018ad0189e0802e06cf54000e0803a4b04efb881680804ed10089d882e808003d70573b8800608015b500155c8018080455500d21c802e08004250e2a10801e422ab40024086a9f70000fc80420ae678001807801800066587f4003e94b7d000160806965014544806e08000e301df98805e35781c00a2a30cc80026,
  0x7fad00032cb27e400280808ebd0010a4800208010a33aaaf88082080560b00321c80205a6e6c004608bbbfb0000a8800e08013570033bc80061239e0004202eb44000c17f294000a080801500033080201fa7d0000602123c0034,
]

theorem S0 : RSFrame.seg 52065080000000 52065080997964 0x410400000110504114000154554045415555055550105545005114555555554505555145544145545554555555550555555155154155555454555555555555155155555555555555555555545555545555555515555555555555555555555555555555555555555555555155555555555555555555555545555555555555555545555555555555515555555155555555555555555555555555555555555545555554555545555555555155555555555555545554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065079991808 0x0 D0 7659 = true := by decide +kernel

theorem F : RSFrame.finOK 52065080000000 52065081000000 52065080997964 0x410400000110504114000154554045415555055550105545005114555555554505555145544145545554555555550555555155154155555454555555555555155155555555555555555555545555545555555515555555555555555555555555555555555555555555555155555555555555555555555545555555555555555545555555555555515555555155555555555555555555555555555555555545555554555545555555555155555555555555545554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065080 * 1000000 ≤ n → n < 52065081 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065080000000 52065079991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065080 <= b) (hhi : b < 52065081) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065080 52065081 RSData.cov b hb hlo hhi
