-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065005
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:52.236003+00:00
-- url     : https://prove2.me/submissions/6fba6af2-be39-44cd-9eb7-c42d2e86489b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065005. Every even n in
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
  0x5c6670006214f2840058080101f000fb4802009e4f4003408018d9090e4c802604e8f8000c01c870000a29846400180889fab000024800208133690001b88036080062f02a8fc801c0ad7e4000808065fb000a3c8012181850003c08050350008388064082b0f1000090800e0800fb500f6648016a2e41800382344e80234044cb007ea08173110004ec80121abb18002a0801b05078c6c800808003556eabfc802801a334003e080ce8f0066088012080094d00c5ec800a0822ddb0001b080383db6e0005808c71d10000908038086460700004080400812a37000540800608004d55d34d4800608041cb000468801a08c201d000014801e392f3800640800029199bf08014032488000a080518f00c60c806c08115570005ac801408169030002b48018c9f5e4001e05b138002e1c28c4000c080010706129c803008024d90007a480200801a7b001784803001b86c162e,
  0x8000530f8fc480fc08001750122648018082cb1b000084800e080c203002d70800605e264007e0800a9700e8a8801696e25c01aa0ab618000e080a1110001fc801c080460300666c8044080074f56ee34807c080062f084c84806208033410016d080540800755051998800695ccd40046028050000e1850cc0060090ede1000014816c0800c5f85658481700800a1f00322c83b40b0414000a080083fd39aa080aa245d74000a08001070800751016b490050080006d08004eb06f659000a2d3c3c00260802e0d003c588072026a4c0034080050905a144801808011830399fc802008001af105be480900804087001a5c80b40813649000f4c80a0a62edc0036080438b018228800e07a2e4000a081108008c0800ad90041c080160801609004be48018449fac007208001af1bb40083ea0800283b334b48056080064dc06e8083e80800ab5002a3080320800683012a0c805201c9380012080c46f00012c802c0806fe900029c80be,
  0x80457d0007908150035e30003a08010a500c48c8042081258003c0828e050002a080300814ed500360082f4025cf801b20199fc000a038b200192080919d006a748038151d14003008316e70008b4813c9cf08400ae1cf578003806c38800d20802b7b00078480060800c5f0031d8803008000df080012502ae99001608010030012fc805a8d0f1800503c0fc800780809f23001f1880180800a491271d8804e080064d715e4c802e080006d709bc0805422e43801a404ae500002455174052e08004fd67d9f0808211439c00020804115000878802409d2e000060800161235ff4804057a4c4011a01b12000140800025af60b8808229dbdc0002290e70001008000650704d08020083b13b000050808a08014a111afd4806008008e1007b44803a08038ff000858806c080122b002c10804e05075402840802c390108f48058083e987000474805a0800ceb001158808a,
  0x877f2100004880240812e230018308018080189d0146a0800c03b6e8000e08005d502347c803408000ad3cff3c8014136b2c0028080513500b61c801808003b3064d4c80720249a8007286d12c0066031a28004e02f34c000608098f9000ba080141513d8000408024790d9a10803808003595d1400806408d5be3000018805c08089c3000280803408083650014e880240800d2d001110800c1fd808005c0804bbf000d0083a808057230274108142080015d128acc821201a9c8000a08149e10000b4803c01e384000c080009501ae2c8048080083f00590480320805b670050b08078080035f4d0180801c08001013e4a98809608007c904e7bc801e0826e37000a208096117f8400480802669014e5c80060b4258008602f3e4005e03c51000020fae4c0066071d8000420207bc002208010a302095880d4022b7001080803e41013a00813008025cd012360805008011a70035008048,
  0x86c1cd000138802a05252400240800709dc2c2480500772f400340800b6f2f00dc803c080089b0034d4800c0800a6f2915c4802408002810e856c800cb3364c00140801675011bdc803c0803be3000a9c80100801271003e4c802c50dcc4002a0806dc10021288042080043f5fc4f4810614dee8016808111670000d88060d646e8055e25b1bc008408005c900411c80920815d9d000190800c838c48000c0b5e4000460800d8d4a32d4803808004430cdeec80b20800b510052e0801408002930a02688016264954005c65ae2c00d20921b0002a0800c31002a5c800a08001b75097d8800608009e306d16480a4080877700339480540801a35018d8480180800dbd2ef294801c0802e7f075e04804808001370ebfbc800c24ef7c000608006a3004dd080980800ab53f190080780800de70e58708012080170f01a6bc805a086d0800a2c565c402d00885c404bc0800083080010705785501981a668c000a,
  0x812bd1000e34801e12baf000b0414b90009a08015c10606848012081315d0039a880982eade803546e756000ae080028d170eb4800a5c04f0003608000d309dee4802a8de61000300ada3000240810e470005e8800c0800185150090801408023510007588016264ccc003878344c03ba080004f5d28588070080139f007ea88056080a52b00044c80347a9fdc0008192f94000a08002950800425008161000c08012df40c8188048081000300010880b408043a903ba3080140800b15002218807c08007130f56708048080003b06d9208020041720001e0801a21004e44802808343a90000cc801e0802c170078a88008080703300dfe88022ab009c006004770c003e14f8280178080052f007428820a04e1740068080914f000184836c0801e49007634819808024f7041ecc80821c05a8001e0800ceb18b9648110080059f003a34801e08000b3014d708036083728b0000a4804e08a44af0000588028,
  0x4fa0c000ae5a8eac00f42eba8c00e412d89c011608066d1019bc881601c252800a20802ea30064bc80260806c8f0004d8801281fd3c00060804177002e58800a09d5840032151b1000f0134b90006a080206500803483fe080c3710035e080120800a6f09a6b4801e080050908ed00801602de9400207bab1c000408004810701dc807e0bf0d0009c0220380140080011b447de8805404bfd00004b2c0080006204984005007d56c003c1e439c003c08002c502631480fa080011908001e702a22900da01ae34017208000bf080011b17eb01001208002b3013e0c800e04f1c00004080046916ed988020125728001ec44dd401c09b205c003208008f50492e88090026fc80264083fb000580801c2b109bc080121131cc008008010690015bc804608050830082b0805429b4e800080b4de8000a0835cf30003fc800c,
  0x9d4a40004081bda900008480780d47e4014608005ab003250820a080187d05553480b208031a9001d88801e097c5c00320801d3908adb88016080020b018fe480060f15000086080546b00aa9c81ae07a598000208022ed002a048036051b7803600bfdf80010081cac30004688002080098f0030ac802a08c4f870000708058080064700c6c0801808004b102c8b080260803029002234809c031f3c000452523400240800c8900825c807808007bb1280dc80480800239031c2c80a408049d300217c805430566c024608057a901964080402343c0005623a62c00220d2570002408024df089e6880ae0806e950002dc802c0d83dc007c08002c501bad480840929f400422a38700162081196f000ffc82667f9940007e07e314002808023dd00969c808a2de160001a0eefc40010049fec0044029d5c005837080c003c62b59c000e,
  0x16ea14000208000b301b11080180ef18000600800a570050c0805428a948001e080721901292c805403385c00060411c8002808000c5105318814a080061f004a9482160802a4f00295883d4080066503be90801e1191340016093ccf10000188026084234d00005c80420830581000088804008271510006a880c608056ff00fce480b60800b033acac0802a08006172ce754802208002930df5d8800619a5d4007414bfcc006c143ce4004c08003a11f56848056083f671000208806408915fd0000f0800e20341c005401d17c0016080277f024ea0805408000b3272c28802c01d2a0002a08016af058ad48162456c98028e0800355c8716c805e07545001a60804ee9000de48144026dac0054083222d000434800a1133a0000c0a6698007804ab68004208002dd00a5b480121769d0000c08002ab14abb88012081c8df00060c80a2026250002a08000ad88a6648044,
  0x800527003b18804c1920600686cea76c02561b1608008c08ef7410000108024080a3f10051888004080357703d5c08014080013708001f30744390016080023912a3448036080ae4d00ab008024300fd800180802eb700cee88072082c875000354801a080dee3004a50802845f660004a2e3ebc004610b00000080802eb106f77080487b0ce0004c080c691003eb880140fade0000c8dda38000a0800dab01d5ec8018080018d01fb0c80ba07977002ac080006b041c2885d80854a8004608017b300b7848026d9d6f000220800fad01fa1c804408000e30b7f5c8018080445900ee94801211abb0000a080098f029ae4809208026ad01b908806a1da3540008080181302cbac808a0b702000521dc034001a37c528001ec982fc000a08000f1015d088014080086900a5108028080174103ab00800c0800b11031d58808a2762c4001a083b3150004a0800a081e74300123c806c,
  0x99fd40004083af2100051c800e05498000820803bd100066c808c0891b3500005c801608000470616988012080b2c300015c801a5ffda000180e773000a00800655012090809616302c000203cdc0000a082e9c0054145d04003009b40b700000c80321bcbc000de0c2079f000004802e08000c1041d4880200800f314fd018827c080074f002ef083240802077024bd880d0080065b002aa880e405b440002a1932b40030701ed400060802a7309e40080120809a1b0002dc80980c101c01320548a801120778ec000e34e208002e498984003608000a7080013d05a0c100060b42c4004e0801b910104b88012080075102c13c800e217cd8001008001cf32a8e880087a5348007e080a3a5009b748006080002508006ad0a8021002808081a7001b3080320801b47011d1480ae1e5ef0001c1b0618000c08000e5021240805408000a31282c88036081341d000264801a,
  0x8043af00156480060b1d000034538698000c0800623469f80805a08013f300726c80720a83d800b0565648000a099f85300000c804e1c9bd80002080017500c884818c960e7400767661100038a3a9e004380800ad90198d0843808a67f30000808040080004f042f00804a966fac001e0801fd301733080060878923000184802208000a70176a0800c08001c9037cc8801e080147500204c800608003e50214808054080245f0038588012121a1c003804b0d40010083dfff0001bc801809ef61900000c821830c7cc002eab97080026082baa500063480100801a0300644480c60800059080023904983100263d3eac000c08001bb0148e4801c08007bb0528b4803008016f703c8c4804a087c00f000020803a08004c100693c80300808f99010494805006bd2c0070080035f05256c80c6098a0000c2080020b0bd36482a6084c59700005084cc0f6fa8003c08043e7000660802a9ebe840014,
  0x199540001e047384004e080102b004858801608846490000fc80f88f726c007008002d7667f5c8030a3f2b4008008046030003ec8024080258d00b09c812c287b6c015a0801b731b8b6881620800e5703a26c80380805c0502821c81a21bd74003600bca0000380803325000ef080065de104006a08002571909b080200814b870001f0802408325c900060880046b442000a808009a31540508054178a5800900800971001bd8800208029a10d406c803c76f64c00b22276b800c8b7ad38012c080353b0524c08070100008b0e0e20801e08003cb010644800e033b38010c081b66d000b70801215a20c000e6159b0001008013c30087f080da080033d148d9c822808002f94b80fc818a08001251e33488018081d6bf00013880920a23f40010125a0c01e80800925164a64802e08021c100f97880360800829006cb4803808011f500ffbc80240809cf1007814802a03bd20002a,
  0x1cecc4003008059d100115480a60d79b803ce16909c00820802f110013088002080035fa5238c80360802159001148805e08002ab00528c800e0537e0007608000830b3934806608002e300a5a8803008011c303d8d8802c080ac610021b0803008011050010108118020ca0004e080112d004d1c803c08003a103d4dc809803223c000c15533c0004be449c001e0800d87295c8080500801345053920802405e37800580800757029e088098097c78001c028f80026c080013d0800251094739002a1c9504001e03b5480018085b7d5000188804201df0c001c080653901436480500800f5b1cb9bc80f6052f600028225810001e0800a8b13a87480481f055404080802eeb000cfc82cc0803db5003cec8018177ae4004e9f29f0003a0801d35024e048032153058000c4787e00022080974300168c805a0b61d80018080758900bcb8802a080958100030c80f2,
  0x812fe50001cc800401f404001808227b100057c8038083946700007c801220f9f80010100002543a3b8805c03a25000ae0800e21183a7c80126e4ad0002e023cdc005c08010f30099ac804608132ad000690800e080044908006d300509d001e0cca1800244e22d000400800bfb0036f0814408247310001c8803e08006d90d889c806608010e731f400804e08005ab05fd34803a080452b00051080983127c000cc08155830001d880f6080603701084c80ee08fd6000c207a744001e0808eff000760805808012df0040b080e096eef001b608001a5175db481ce080da5900087880240343a0002808027770816f0800c16bd38005a081461500075c80500803581044e0c801c03a6ec0048080b8cd00a9a4805a0933831000018806002d1c800a2a280dc0098d097440058080387d00713480020800ed1001fc0808832379000480802f41005be0806e080023302ca74817e01dd4801ca,
  0x200000536bdc0804a08000a352d19480300823a8900016480d20804ab1032c4880be08000f1045c9c806208004071bf00880180dfec8001c0800049080006b03e28100a8080684d006630804a0800e750c63c480fa080b345009c48800e171ebc0048080003d564014800a0800abd353a1880e60d0f34000a0441d8004808001b708001f3011599004408083a7001e508028080018d28ef60839c098aaf3000018833201ada400520800859481860802608036110014a4800a053400000c2d67f800aa0800035080edc805e348c48003221f97c003c0803cdf001e4c808e09006000500801b231681408054080050b0b72a8804c0803119001e0081020800757bdfb4c804208001f7d6b28880420808957000294800201b050002a0f09d400060a11d000340bbae800320835045000524803405fc7c004a08012971d787881aa087302100002c819608000fb155a18803e106a3c01cc0800fbb012dec83ea3ec9a00056,
  0x802ec3002cd88004a8189000cc080300d0397c880360edfcc012ccd902c018c62b644001408013870142ac8078081f3fd0005bc803404ba14004a08088ed0004b8813c7754700108080309108f2e08224080dd5300081881840800da30033908012688104000e1067900052082c06b00009c80ae38b890004817ebc00026082451b00110c802420d0ac0064c4074c00080826f65000f948012080a5850072b08046196be40008080631d000c8c819c0800071080011b2a6e1d003c0805f330004ec80f808096fb000b9c800a080021d28f4a080b6b88904007608011ab28693880200800d8b4e5a98800c08010a300547082680bfca004ac02e6e80042043f94000410418400180800be1379a1c801e080179f114b7080360807b170022bc800201ace000b208038b7045f3c80507057dc003008ed5ef0000148016bb64100038080100f126be080480800d033616908028,
  0x24e3c8001008008bf11b6988024080009702571080c80800e8f006f40805208003b300acec80980d2d1c002808c123b00009c804e0809cfd009c00800206f0c4002408028f707d21c8012080010708004070115710034080155f12022880143a390000540251f8001c01b7e001be08510830000a4816c6273cc00c00800305009fcc8126100000b08000bf5c880100ce1107ac0448bd4e6c00c60802f7d000588801a2508f4000a08000df071400801e0805fcf0002ac801a081447f002ad0800a080153d00102c80200802acd0018ac803421c8f400269740f8002a08f6f83000034804e08001391cd04880240803a3104f7f0800c0800ffd007d7880400800737044568804a72e06c002a0800eb7257830800c0824715000278801608029a700996c800e09fd221000010802a24e7bc00ac0e370c00500b189c0156080f25700062881c008002510294a880320800f4d0209e480060bbb280004080083f1b76808044,
  0x12c0c80436c1cfd4014a080020b26fb9880c26e308c00640835d9d0000548026168f50001c080014b042eb8800608080ab0170648050021fc4001e08128ff00229080100800713015630800802c50000ca02b05c005008a46c005401a18c007e080010d00e99880e8b88f780156037bfc00860a612002dc1bc26801e40d1520001a08005db004204806602d2e000340a2168007208988cf000084802a67098000144e9058007008000ad3c1d28808c5f0120004608089090002c4803e028e68007c082751d0007e0802c080017501df98808208024c5000d8c803e1923f80058c4e288012e0bb7fc00ae0aa860009a0802ba5000b64810408024790aafec809c01e57400405158d400b4080510d030a44806027ff5400ec0800bb7001394835208000890eb30880121becdc002a08002cf04fd10802c,
  0x80009d01716c801e0a92480062080048100e074804608006a303b808801e13bb7c0090060744006221ee2800fa0801cc900bc94805cd78cfc001802087c0016034170005039deb0009008003b300643080b816adc000208b24000030b3d160006a097e54001208047800263e2dbc00280803a2b00c2c4817c0800905218374821a02b1a0005a08007e1001df481bc4405ec03c64665480002172c6c001c08008a5020d8480020ed2d80054d3bc40003a0829729000264800c0ffcfc002c0ab8cc00180801a030dc07c800a04b0a8010e0800a9f020244804404f204002a0800fb500356080123825ac002a0341d800280804fd9000eb8821202482c00600800ad900359c806608001c904dbe88040519b28001202706c00121552200002220e7400ba08007db0a87d880c0,
  0xd65ad402de2f848000ac08000df0138a8803216826c000c0800db7001f6c806a038b38000c08001b10380408044b9d1e800241840d0000a080037309483c80ae0802581002e80800e080138104e4cc808a34ba7000120f077c002e07d25001d45bbd080402bb5324000605b45800740800f4d025490801e08388390000dc80480252ac00101c7c7c02ee048f4800020dcc6c004608003e5005c5880c8d040f800361509bc000a0806ca9000e58805408007f701c9208042a7f66400120809343000b5880480e5db8000e039064003c0800f0b01b78480de02820800180483b80042080646700058c80540bc92e90000048036084f8fb0000d0802a08003770094ac803078d3fc002a090358001808009d90018c880889bed5800809b7f88020408004e1006e8081300800151325f20833e07726c0040,
  0x8083cb00b13c80561be1e0001008020ef048300800e125414003a080fbb7005790801e0b094c007e08ed787000048805a5b43dc0024080aae90002ac808a08dae2d000018800c085fe25000150801408059e3000bc8812a86274c00b603d868007201b85400a2080020901090080eebabc1c01920800047080020b05a001016a082100d00028480600805d41000cd48384080083f08e214801807f52c000608004b103dcb8801008091bd003fd88060080094d6c1a8880b41e05a0000c080007f2103d8802a2b341c003c080ed5900015c8036081930f0005d0804a08016191511b4813c08005514f404c800608008210047e8801a0810c9f000514807850e4d4001e08014b708dd88800408008c3cfeb5080bc342e78008202a1a4038c08010b13f8d7480280805c2f00ff3c8012080001d080001f6ce7790002080021d0f0dac8016107d78009e03b81c00040414cc00264eaeb800a00802d3b023d188066,
  0x81232300012c81ce0800e9b003450802a0813199001674803284656800040801b91002610803609454cf00000c8008080078d0240a4802a0803a2704da20805808000df089fd08030082fb00060080329904a91082c0274f3001e40ab70802a0080020b08003df018af900c60801633005304801a08003291cabe8802408000a303eb008060080006b4b79408054081380100215880420813747000604801c0818c7d0000fc8002248fd8000c0802047005cc08012081b9eb001e8c803a08004a3019428803c227190001e2f8e54003e0806557000b68802a0dfaec00460809bb700022880960800773003c0c807e080004708001b142dc5100aa03b21c007010ea1400083a8e84001ece255000663bc55400e407eb2c00540805a3b01ebec80583a8cfc00623ed2c0009c08062090059a881d434cd2003f00800101067c008120080052700c340801620b85400626cf9b0000a0800a75001ecc8078,
  0x3f244001c03a9ec00f208422f90000b08040080244101a190805c080013901f01880523c3bac011a0800ddb0011a0815c080139f001ea881e0080030500a5d884d4089340004808000ad210cf0800808d160000448d4e8002a05b5fc00420210c0003e08029a7064bac80060622b80018213e0800280802395002e08800202788400d208018a702f0f080963727f4000408006bb01b6b4800208061c7002a0880728b4d1c004ed3bab8004808213cb000508805e324654003e08001b1049430800a080002508003f51c9fbd00b608003f100b53080665d0e8400b248d1a000080803d2d029ef080b408000a72f91588030080118d001858801808010f13a7ee8804647fd6c00320800a9f02cb18826a08024d9014fb48426080003d080050309135900060309d4000a42412800b608c6cc002a1892f800ac0647700024031038000c05caf00012,
  0x80010d12fee48076713d480048080db3b000ca880146a05400018062bf0000603a62400782d788c00a2080132d171fd0801eb37274002e08001a303dcc8803c52dac000d80801c7304101080360b95ec004206cba0008608034c900589c80400801ec10008f4867acd3660003a0c714c000c084c06f0003fc800c0806601006a8c806608001cd00bfd080120835b9900006c804e0800be100267080626ade24001682f500000e080213503148c806a099930000c0800bc3002ce88030100001108000a35be7f9006c2067c0006ecff9bc003608008dd080092b0020690016205e6c0024578ba4007808153d1001464800c0821e2d0005ac80020b92e800060800f7f0252ec804ec811f0007018ef70003e02e354001c08018f5002ea480500800209007d3c80360800065080017b0251f1002e080016708001910a9f7500266331d8005a841754001e08001250464a88006,
  0x802a130043108054030998000c08006d3009fb0800406c1680024192e40002001b880003a08630cd0000b48062019a0800780859e800ac08000a3193200802008005cb004e40809408020e7058638819219ab4400300b11d4000ea116c8003624b174000a077c28007e0479f4006c080e4b5001bb48066080112d0114a883080803d9d008c7882aa0800b15002d0c808a08004a9d886a08032080019108001c9013665002a01e9e8000a0800d2d013df480740d54c4000608006a1002f20807801e830005e080ae2300564c804a02122000c40814aad000c4881bec72d7c0018080127315641c8036078c400064080008b0e752880240812f7700027080320800b57048cbc802e080013d236490800e0802335000f5c804c0e7a5c019a2f8da8029e08033fd000c9c821c0828d350007d480e409afd4001444df7400243a73cc00dc1f15140020,
  0x80041b03e54481ca080026b03eb58804608039b3012f248068080481d00fd04806c0800fb300de94816008006bb268e9c816e04c5a8007a08001fd080044f01fd250012d9ca300088083f92f0002a0804201df4c002604ee90001808000b301b6a0801608005a718396c80964c31e80030080122900cf48803e51f454001e6004d0001c27898803a808001b1023838801a08051d3000634805408a83d900002c80960803ee70468a080542499e8001e087a23f000134800a0dd53800780803029002ad8800207810c004208062fb008cf0801602f04c00aa08041f3004cf080060800b99008b0c801e3679d8000a0802c0902918481402e712c001008000e9012dbc825403f50c010c081116d0007d4805a0802c170292808014098bd8003c092660005e0807439002d24801e08000b303dc3883e01fd84800540da780001e05c4ec0024434134005e080151125f8c08038,
  0x800a631e8d28801608009710023ac80440800e3500304481ea0faec00012080009508001af0b35ed0026080044905f1b0801803e3e0008408010852e7588803027090800d82618c80010080260f000768803808302e30001b8802a8c6da4005a08004692b4c9080480801fff01b5608046053394006e1f05880010080493d0082c880c80801c4f042ba880be10da9c004a948988003c08028d5001e40801808000c5080020902f8d10132080051503739c814e0800a7f05151081c2080044f02c4e48390080075182170c80020aeb1b7000008803a080013d080085100be8d001e08508f900007880260b47c4001008003df009a5c801801a45400020806fe900dd1880360800c9102848c801804f814001e1591c00046080c06500069c801a026a80006c02013800060569cc0016085c5000120803373022764804829d27c00aa0800cc7007dc8808a0806d2b00c26c811830f63c01dc08057d10237ac8100,
  0x8001df00df808026080399500107c807c061d7c001e08001e7023d0080440800139071768803a08049ab044bec808a13bbd0000e0803a79003c44801c021bc400800800d2105a4dc80281b573c000201f888000a080215f000744801e0800565077f88800c080050900fde0800678adc4008c6442640018c3ae14008e08001851d42d08518c4f1c0000c8106c800160801885000f2480a84f61f4001208003d100a9f880aa03c5ec0016020058003eb1e894002e224850001408074890003f88022080fb2f00017480b608027c5000688805446e4f000240577180040098c0190000188060080049300a5188018080260501ff388002081aaf7000d84800c0802b97000674810096e5bc00f6024510002c0b33980108081370f00032883587f8918001a0809311002adc804e08002e704f658802e0804ded02fa9c81620800251006708803e0ed04c0012,
  0x247088001c1b7cb0008c0800b2d3143d8800a03e5ec0012080029536498080f208042e3001a24801e3e72600042212314000601b3b000100800709002c10800e08032c907bd4c804203bfb0001603051c000208008710422e080240382e8001608003b905ae94801a08003d700f838800c08002ef2b5020832e0801f750a2d5c83b60b4cf81000008827a080032bc7920c8090b852dc001a080887b0091908004080123100940880080f8e58003402b2300014080634300f508803c0801279004db08034076ed800360801a7b031fa4800c0aedbc0068080083f40753c804e05dd8800660dfa8c00a801d33c00420a65885000008807202295400760804f7b00115881b60802a8900c744810404add4037001eb4c000208000950900b0803603a6fc003ca8e09c01c6080105103222081d60992cc00160ec748007a03581c000a,
  0x80003b1a930c80404334dc000603705000ae083bd250000cc801808c8723000024802008009854e0df480b80801279034ac481e87d302404620466c0018c5460c8004008022b7013638803c080444500ae90801e22e18c000e5be4480004080e327001830807a080398b00043c80120c0208009408002870d9cb0800c7e8a4800620802f8100260c8072089114100007080121ffea40016534180002408000a308001cd125ef9000e0800cb520f4bc80300717d4003c0524b4003a0800aab042630802c08000b31fc0a880460800ac10240b48042091ed80090081714f0001c880060803a87012da480120833593000048800c0800053080018d0e5b01000208001750353bc808208011832a1938801401add000100801ad7002b5081267842fc02f49a2dd40324b30c4c01020546f000780800bc300a8c0800e080063d07eea48088080050300c3b48002068d10007608005cf0431ac800e,
  0x28270000408060cd007248800e0d4554001608171850005408060924780007808029830022b08008080033b00ff808064105198000e154fe400280800de7008f64800608000bf0800301056ac100500800b8d099aa08052086fc650001a48014080dcb7000e9c802804da6c01261986a80054080003d087bd08056488bac0036029fd8000c082ee7100032080282b59300050080170f00a2d0803c0815bab000118805a0800bcb2c467480040cc15c008c080857b0033ac84660800115010c98802c08002879cee00808a22bb140042082ce0f00009880040800581680ee0806e48b5c400a80801ef70cb674804608006416c3108807aa0c54c002e33fc18023c0800f0b00136081800801a3f06a460803a080127101a4e480300801511002d3c800c0845c5500011480080bbef40030089c53300007c8006080189d000e48804608026ef00ab3c803c058ac400a40800dfd0f31dc80160447000032,
  0x800c258b2408804808047bf003498810e04a9c400c8a6a2f400242a5224003c5a292c000a0800f95096bb8800e089e99f00001c802e19a820008a0801253308c04805c04bc44005a0802a8903f520812a5b9b24033e080cdd30015d0805e080037316ad6c801408003f50186c4800c5ab86400300c4334008e080134f01516880380802b4b01f388803a02f16c01a003c74c00360bc1c80154badf20005c0832605000208800408025310aaa608056080e91500058c800a08003c7005be080366af23c00240805c0900056480300801ac9028e0c809c75c714001a05abe000b8036b7000060801b2f05b0a4809650809800020817daf000574800a080040906b220800208013d5002d44809a080448f000408802a08014e71dc61c803c0800b9306f234806e080078d31394080165715e4008a636780002630e1a4011e7e1758001405b7b005a0,
  0x80082710d040804e084daaf00003c812e22b128004e082920300008c800482ad9c003608019510a1d48805c080021d014f00806c3fbdc8007e0802897003044806a08002d70172c880e008029a7011c988036277dbc019c04c6bc001e08019a9001e78802a0800f67008e2c800c080a625000504801408086ef00d66c80d25c8d80010008015f702418081c21cc8840116080346907ce10808808011a102b44081200872d3d00018081ca08001c102ae54808a143738002208036610046a4804208006ad20e110800204adbc001215a498000a08005bf069eac800208004270046f0801c124ea8014a0800ef9376944800208001370acd00801c0805da90008888050080014bab52a8815028f82800d615aa4c001e082620005608001cf24e66c8010dbccfc0036c3ffd8002c08007cf001df080185d0ce003f4025bd80012080a5a900701480a808000c1080065b022b3d005c08003fb008c848172,
  0x8004fd03a1dc80840358a400141ddfbc004008003c700bd0c806206f5d8001006a368000e137294000c08007cf003cac801c0808f69003144812e0fae50000a08006f103c1bc804a0801381009c28801808045c700225880d015de480368080013900df1881321d0c14016c08d27c002614e2e000be080eec900128480f008020ed00d14c81263bda3800544aead0002008bdac3000050801e0c6aac0048080095904097c803008017e11f598c8030080009d01c25c803c0801d75001aec802ecd3dd000180777c0005cbd72e8003a08024fb0098dc808c5802f4003c029c8c0028080006d148adc801803ba5400320801b2f001ca0826818b2b001a00806d7f000a1080880804dfb002580802008000f14900408148301fb0001408007db002dc8803a083af9900005480980809023002f6c803a11877003200cfa70007e18e914003a,
  0x83018b0003cc807e15c7c80026080dabd0033ec80720858a35000038800c929d500196080dd17005d0c80a8c9483c015e075b78011e3fe8d4001808004ff00453c803e0801c45000d70800c090968000a024864000c080103900180c804e036db0006e275ef402581dd3c401980db614023206c0f0001204b3fc000e08001b705ad10802208004a900cf84803803583c000a0800305007f688006052ddc001408014bd0728e4811208279a100033080142c4628000a9f4b540014060d7c001059c0f40044082e9ab0002b4802a08002ab00d570802215e8ec03005d4eb401a0089be400e2080175d026ec88344080135d0055a080780800e59016b70805a082c94001208002590091e8803408002b3318b70805a5b073400020b1d1c7000008802408000f10a0d50807c069d080062081068d000c4480300c4726f0000048064,
  0x96156f00001080780800061032c00807c0802d4d001008802a1088dc008c088a6070000ac80b8096b64004a08013d50029a8803403cf3000d208000c108007bb01c3d5003602c820006808009a3020dd081560800be107cd9c80460804f07002ad88030080059554514880600800089080010f102af90002080163d02c614800402c64c00d208000f10423188018dabdb80132727fbc007452fabc0030629af400ea0ef9c8015a07ea14036808025b102182c800a2a7b000026361fcc00060805c39000518800a080025905a36c803808929c007609de7800140800c9100af10801008005110fac50801208026c300138c806c080725501226480540f9edc02ae08000711d7d108064089fea5000078800c035e500014bd2858006aa24f74003e034b98001602d42c007e13e870003c0817401000c18802408000950bfd908068044ba0005e01c5cc0048,
  0x3b0d0028408001a304aac88006080b8670065248046082a7000a80801bf7007c80807e0858e970000848042080366b00210081621292640074300fbc00060800b1b0020f88036068c0c005e0800649231060800e08003f10349ac801cac452c000808005ad00a624805408fa76900001c80280800a2100615c801e0852ae30000a8801a032954005a11c1e00016080046318a68c800201b5f0006603092c016c080026b0091d4814c0800b5100c22482260800cf10995e882640800c2f11712080120230640044080015d13142c80042980a4017a763ab800180806c670203e880381387d800940802fc3002190802c146b48000601e48400480800043052184800408017c900a0448012080084100c39080141bfba8006c080007f038db080724ed44400400800287060624800c08305210003fc801408b07c100001480e445af6c00de02d938015c32e91001e0,
  0xa619cc001208013ff09bba080160801c4f078744805a0800035090240804a32d5b4003c081db09000094801008003f10f8cdc8066059988007e06c84c00480800527003bc48032135e9802e87075780046080001f0d7e2c80f80802333005d7c8136080022dd4eda08012083aeb50000b48036084018f0003f0801e082b8070006b482c408064430009b481f2869a48004809684c1000018801a13d95c0028552e64001a1bda6000e4080b1f1001ad880160811cc500282c800e080099b004f708004080062f32e8188020c78458005408032a7002ea0818601f40c007208021e91456d080060800551005c14810808020c3000cf4806a073740005c080026508002d700fc5900580272e80060b6ed58005a09d85c700000c80140c4d6c002808734ff0001748024080660700236480320800d21100f40800424409800363364d4007a08000e5362f188018080783500036880220801837053754847a,
  0x80e54b00036080061ee16c001e0802291006fa8802a080035900738c80025d9680002a169514006c08004d502d134801c080012508001f704b6cd0048646224004e0802ea30031b0802ac8d9fc002408005110088448066081f37b0007f885f0080914f0004888040022b4800080a8aa80046d41a8c000c19b78c0050d0ccc4012c086474d00005c80f61bcbf0000a08006d3b708f480260800be11992d0807c06b59800380800ddb001e58802408001cf155a80801c08048b901831880061b64d40042acc69800a8080021d03547880801862a80034080040702c700803e052384001c095fbfb00002480320801597002588803a11dc6c00300a81a1100000c818c080529d00093c8360080353302354481be08000e313e7c0825613a09401346bbb74002a08009490bfb18803c03c7a000240815d85000b78800608004ff0155ec800a4cfbd800120800829043b548008,
  0x985e8003a08d84c0050633b5c01e0afb28402ee0801529012cc880ee08da11d0000548018081b983000804803e036a3000720804b4900052c802a02bc280084081534d0003d0819208021fb000a0c805e08002c50162f08060080022d5fa9f0803c06a8780024083d0af0004b080720801b3b0526148030080048110f2e4802a75c0a800060800595d976dc80360b4840000608000df2537948002080015b08002330271110160080276d0156f0800809c3e000ee0802047015d74806e0805d3d00818880040f8760001e080006b08000a71b55a500389c2bc4006408073030130ec80ea0f1cc8017c9ccfe001ae0803dcf04bf0c80300813e65002244803889f914002808037f3008ff4800e0811651000308805a080080f02026c802462d4c4000a0800f7f02a348801a2bc91c06a203eb40001c4d3898002c080245f021310807e0604b40016080223100d6088062031c7c0052,
  0xa4541c0006cba588008c080970f003be0800a3a6d7c007a1bc128000c4800002988504c058133710000208055670008e480460817a8b001d408164080017508004430116f900ac46d5200026049ae4019c0800b5d099084800e08005275df5008006041c44005a0436c000482772b0002808048310151e0819833fbd0008a0934cf3000024806e0801aab009bc0802808069c101ef30801e7a96dc001e06fb88005c08000354ef340819c0801da702368882f408763e7000060805618512c001007164c000e023f08003623e88c002408053ef0005bc8040080425304b8c481a402b3bc009608008bd002970802c16c148001c0800abd93558080080f5090002a019c94001c081dfd700132c800c08068b100b70c80260801693014d808052080061700297c808c08009494f225c80a04fd79c00320a6720006c0815fcb000968805a0807c1b000aac8036,
  0x85968d00005880780801fff0046a8802a089319100001c8064713ab4009e080008b01dad0805a01a1ac00166dd730006808135fd0005c080540387680030792cc801300222a8007437e65000c008075070012d0800a7f8f84002408017b30036b480720803e6304a61080d80f7b0000b603ce7400be08002f5054d0883684e2908000a084042100026480f80801391045844800c02500c00ac0da1e400140801619003d6c8024080085905be64809a0801a930060f0807e0801bbf082974800e9e5b2800642bd790004e0800047080043f049ced0074577d54007e0802f4501bc508172665b74001401f8ac0058088723900009c805a02d2a00078080034701689080a20c1bcc001a08013930110f88072095e1a300001c80100802719006c8480260807163004b888028cdc938006808008290036688232a3f98c00300811d11002484833e080069d2dfd588082,
  0x21867000ba0837bd700015c804417326c01960801025077a78814c080017b199f10804008008db340f50800808000bf14dd00803408050a100076880540804d29004530804a1f274c00601f86bc002e08000e510d94080080801127007b50803c2d65f800660815035000d9c81bc08013f906f83c847a0800af300db808028080008b0319b080060800269080061f006f550012021000001a0805fc50005ec80640200f400060250f8008a08001510eba34802a728c1000022442ac002e080230301389080240805cbd002c5880263fda5c003c05a88c00480826f8f00056c808a080377f006880805804cb3000aa721ec400520800209012be8821e82f1bc0286062250000822e880000a0808da7001aac80362e1a0000840800a990a6d28832608006490183bc80fc081ada300016c8058066c24005a9114f000b6892eec004218e4e0000a0a0bbef00000c804a,
  0x802737078348802c0a823002fe08004c101089c80480fee2c000c2f4f0c009e4a909000b247ebcc00080c02fc0018b4f37c002a08057230147e8805438c470002a0800823062e1c80ae1000013b037a080e40800e87002438802408135a9001330800c08013190c0f08800c08018d10069e0802808d0ce7000030801a080045500632c801016d904001a08007bb004808805e08165bf000324800608000a71296c081e808091bd001cf083b808006791ace808018080151f0de1b0800649a82c008408002e318ea9c802608000672d9650802a080134900430c80e20801ce10251b883120801ee300db54801a0801433005c8080520662640014080648d000274800c12241c001e16c8e0009002284000460822d1b0001448018080011b080018501671d003ecc41180024080007f0c9a408090080db230008608148085e4fb0001b08002062fe4001008001fd041b2c8020080079f0718948016024d800018,
  0x804a23002af8801c081aa530006f0800c080730d010e78807208006fd7b21b48092d264f0007605d09c00d8dabee4001a08001333412a0809a0348fc000e0805abb0007708006083eb030000bc8004621a440068080055109454c807008017a50053c481860a2c0001520800aa9008d74813c0800dc900420c8476084b10f0002088064cd1310009008032290422d0808c08000e30a0538803c01a0800004080d5c10008288024096ed00030937c500008088040000c6fd348009c080249b0015d08006050dec006408305dd00020480ce8af20000340824280020080518f00b648807c0800061080013d02a7e100067ebe7400140c4e483000004801e1d24b0003c50aa5800280803c01037248801a08024dd067bc4800c083b21500018480ca1b7de80132073dac0306c07db80014055390001c04f9380056080e197001a5c8010080009508001bb028f5d0042,
  0x806ae700f630816a021b9c004001a13c004e088260011008000a308001d302438101de08000c72ab0f4854602323800741781f000720f51bc000a080025f18697880263e00e40072075488001008000614da91880023851fc00340612b4001a05a488001e01d9fc0048080285106bc1480060800e71057430802e080051707f86c8006040f38001e0824db7000294804467cd540052080026903ffc08002080160900ac0480460c58b000263e8a8c01a208008f9005520851e0838dbb0000bc8022c62e200012045d440002289838008205dccc006c84600c0008080988700070c8006080f8b7001000801008000d3013560804826e95000145b23f800d006e028008c08000bf08000ef01eb910162244c9c008208042f1033c18801a0260fc001266dd500034081f55b000078800c34d010002a0275ac001a,
  0x2ae68c00960800949006f08804208148fd002f44801608001150331c880da0801e2f11083c8022080229f00b8e08050452ec000400800223080025f0540c1002408009350b6e0880445296700024080c29f0015088034626c40000e0804a45001ae480a80338d4003008032cf001b44803a08007d392628080ba2ebfcc06b40801feb0e36ac819e0801d530273788086081173100032c80720806bbd000c288012045a240040539a9c001aaa5d20003008df265000040800c22319800121e5a5c002808011a5021c84801e0b4678000e0857bb900025c8006bb83b000ca0800ddb506ff4802c0c9704001810801c000a080201d0c52e0806e0800301080035b00834500220807d6300030080445c82f8000c071fe0008a0af3fc00400c2bec00080a226c000622d8d0005a5cec1c000a080329900a42880420223d4009e163a980006d2fc340046,
  0x8000e90576cc8062081eedb000f50802808000530936c080026d1e7c012c09cd84028c57fe1c000e080012508a2b0800c01b3c8002209c474002408408b30000b480aa081fe8b0005788064080017b00b6d080b40801247056bf882241e19c0029a0857e9b0001e48006080042d00d4808004080463d0003a8804e080018d01487480120ae2b8000c10e120007a83b9ac006412c024000608073ab0007f8804e322f140110080271701aaa4800a060d38009ea47124000410000fb056cc4801e6b04a8000246dc2c00060804ed703a598800a08000e30abfcc804a08fd1002f2080201b09804c81b2083fc970003c88024062a40002210aa8400241e3414003e080025f01e938806408078590053708582080314500846c8050080025924971c80049dd07c0008086351b00004c801203d6300022080720701a0dc803208000493214b8801c08000b3284850803e,
  0x80006d0272f48050080431f00503c803408000ad089e8c80061aea4000320813ba30003f4805a0801163003d288016029acc001e08005fb004ec08036080149900126c802cca32ec002846ed2c00b03b9a2c002e08001a57d9b5080da08000f1011c84803408026ef000ec480140b6c740052080041b08004d5005869000c06d77000240240180030087198100004880600807d3f000b2880d2080020b2927c4803006765c00620807c8b0042408054080010f0122a8810008000e357262880c8045628005e083052d0001bc802c0d1bcc00660801c13000a78819e0800115080024b00edf5006a32566804d008001fd022b3880940c1e30003608008bf12969c801e3e26f800383a5cc8001646815c004e0abdb000200499f000780801d4b088b40801008af60003c4d78e80006ae435c005608564fb000190804e0243d400280828c6100009c8014d321cc0004,
  0x80019908001af1488310002080095f00319c8012080358f07c8c88018080022d08002690181e9003a5d267c0084080cfd10009e4807e08008157a9e20801a08018d1002e84805e08017231f6c5084b208013d90027c4810208005db249998800a08067030126fc8084081fa030000b4802a4d8f08003c0839f07000060817c225a4800ba080406d0051948034080aa5d000a8c804e715dd0000c08013910282a8805c0801a03010820801c08003d10142f8801e08005ad0263f480300802be70c01148098584b0c00180803ea10037e4800408843070000248048080181d003d2c801408028bb0234c48064080026b0ec25c80ae080024b012d0880085d40d80010098e02d000018800e0803dcf00121c81d2080385f000b58811c042260001c08012cd010d888084b0e26000da01c00c0144161c2c03884d7b1c00846fef64000c080813b00333c8030d8ca5c004408022750039a480b40800e9b019a848078080312d002dc4803419b504003c,
  0xfad280012080020995fcf48020453cdc000a031b30002a038c7c0024019d340018081b3fb00045c803c080025f9a0a948272038e2800fc9e47d001f295b24400b80889605000024802c2f1f0400240199fc00903446a4000a0812973003a38800e0801279026414804802e4cc000605069000ca0848eed00009c800c55f254007808007c900534c802c087485d0000448022083119f0004c8803c08018c119cb0080780801ac91d81d080780256e000600331e000780801faf0527d080320800c91187a8c80480809a9d004bdc8076080013d02ecb0858e5939040062b2d65001e60800b8d01f27481980cac840010083149900096c807408470dd0001ac803a080176302d6a8803829bad800060474d4004e1183a00006a42744006a7afac0001e2309f4001811e50c002426c34c007e08054350249f08030,
  0x25c440044643034001e0907a47000028804608000e50326048036080006727e850801e08151b50001d480186bc5bc001808079b100987c802008547510001dc806c080b9830061dc8046171d50003026ba10001804a460003610bb640020080191b00dc6480120298d0007c01e13801c20883f7d000144823a0800bc30a09e081b008001af013e0084521eb2ac00de080d7a7000160811e08005cf0d170c8018080009d016e24800802d17c002208012c141e320801a0214e4001c0800985006bdc8032080011b8367508042080e5850020ec800a0854bf90000d8803036b6e8006c080055700fb40800244176c002e0807fc9000ba0807a0803c85000604801207565800181967a8001c0cc420003e08001cf03b804802a080ce93001910803608008710bbeac80341c5f0c0020080040f00a81480d20800af108ebc8819205532402fe0867c9300016880141493300034,
  0x804a0300048c801e180000757db0080480c2bb0003c0de408001208032630013148014080a4d500083c806c20623c00484efbd4053407aadc00ee0802135000c00804e6f363c00f20801aad071180801208017a500fd0c80ca08315cb000108803e0821a4b0000bc801c080183b007854802a08009050abb40801208002d702388c800c08002a5054dd4802408066e3000294800e080016f00f4a0801c080169f022db880200800d1f00b438805408001cf0199008028080002b1bcdb08006080481300080480920831055000280806408066c500ade880300804f8700a9688068038098001c0801f0d0098d080440235d801e608000e9080031d057245030001b7ac01e6080040f02e21081c2082ceeb0000d480de080566b00dcf08192080205f004634805808001c12a9c84c01808002e3007d94801e0c79b00024059178005a0309e400020800a63d72e10800a14e91400120804db103dba8802608008ad21c75480160800049080015127d801002a,
  0x800a75002f28802408012530024c0800c2afcd80098187f4800060d2c740024096c1400240304e4009a9a6d88001e7bc864004208010a50d5d68801e098a6c0008098d9400ae08030b9013f4080e2032c04005ca5c3dc00044a68bc000e0802209001be080420804d590292c480101ad7a4005413e8dc00420800f0d01257087281313800138080075547e0d0802e306024006c555444003e069aa00040080010d080014b00f42100627ce7e4003405c5ec00380812c010015f480340b4c5400242ea6c4002a09bdc0000c081893d0002288002082550b000bb4800a083f31f0001b080080800dab00d000802a0803cf70048048046083f0eb0000608026029024004c0893e8d000024803ca9a1e4003e1af06800403293b8000e05afec002201ae0800120312cc00187adccc006c,
  0x102e6c005801a27400240801bbf03aac480262123b000be08001a38225dc83960800d790028c8803208001cd01b65c800408000ad053b2c8026080ea5f000250800606ecec007e0751d8002e0801f970319d4808c09c02c001e08593a70000c8803a080037301f6d48086080002921fb088364126e7000486cfea0001a080016101c24c80fa08003fd920718804a0807a4b0180f4816e08942df0000b883b8081f2dd00070880180801feb0046388012072a4400020803d9d015880800a08017b901ae7480740800a3906d04c801c0bbcbc00209036ac00300214cc006004fb340004bf6dfc005c081c32b00017c80220800313080059300a639001e070c2c0030080902500066c80a808008410ad82c815e0801795006a40801e080166f004aec804608009230303188012080010701a1fc800608003291732088008036d88004c0800b29002820802c08010e71a4c6884fe03d57c02e6080001d134580803c,
  0x912c0c021608000e3080013301872100d808000bf5212b080421bdca400320bc558002e3cb5a4003e3bf4b000240447b800040800107430c20806c08058970009d880200803ee7009b48800c0bd2f0001e08001f7007cb48030080e41700208c8030080006d0800337020b0d0004065d540032080026501db5883e40797c001cc08003730516a8800e081f3cf000364800a080f7bb00013880140800419027fd0801808767e3000020804850735000284a13c0006e080bc402e80ea3c400f4080d8e900036c8006d33c2000060f65040012080012500fb708006058b84006815ceb4001e0803637002bb88040080013908002770a762900301f051800d2080b281006504806cbd28d400fe0fbf00001c05b158000801997800040800cf10037b080444ff58800723da7f400588e66a4008c111bcc025887a8c4011808009f5056b5c8044,
  0x8055d9033b7c80c819e01c00160b2818001408029f301ec80800a080102b00830481f23328c8003c235bf0001a0804bbf00b51c806c0a5ecc01ce4268a800900aa4d17000008814401dbc000301504a00082060b1c0002525fe800420af72c002202ccd0006c080005303c7f88248081574500239880247f3fa001a408000ef0a27888022080b63300138c802408017d52918dc80180fc39c00420800265075558803c0800101052da0806c092331100001881680c9558010a2c011c006c0802a6500095c808e01b2d00024080085101ed98800801a9a8001808062650004a8801012a69800689cb948003a025b0c00143f57dc014408063770002fc811e08007c9467238820c08000fbdbdac080180deef000700800b7b030cf0804808058c1003360823a0891a5d000024801a080395b0027e880880c75a8002408000352dfd20c08a,
  0x1f88c003c35a34c00303dbb8400220802e9d00936080b008018d722f1008076021d7400de08002ab03e8c8802c08003a1027a0080180c64f000820800cc71103c480de019d7003240f1458004208004638ba13c8020b25a54004e080df330026488022080496d00750c8008085a8d1000214801c080011b080025f07f405009e08c7c0d00002083d0bcd600000e0762c4000c080bc6f00107c803c073474001808040f700220c80040a8356500000c805607d0900018042d40000a08001bb009174802a08056150006188048452778008408061e102394080440806901004dc8801008001a511ede880020d613c0090080025707d7d48094019b0c00620804faf001748819c080a57700027081100f33d000fa02876402d85a7a74020810a2a400384214240024218c6c009c5836e40028068de400480805b0100150c801a244f48000a,
  0xd187400a80800a85638bd4828a11d48800700804a870020e8816a0891a6b000044810c080008b08003f101e27d004208014d5003198800208e0729000014803a472da0005c08035a1000c0880040a9020002c22c7080016080148d0049d4803610d43000e608005cf0800709004bd5018a080b687000210808c0814e49000638815663fd1c0012081c7630000888010c59e3800ae04f9ec001ebe95f0003801ac00060c08007cf085328801c08078d300375080080800eb9031d20801809571a700001080940800eed015798800c032070000c2ab718000606c804001408009774aeafc801208011fb023840813607a46c0098025fe4003c0800407384064802a08006b92ed7f880460817f5f000ef4801215d6c800480800241075c48800608028bd0084cc80180800cf759ef8c80c00848023000234800608004551b909080b644bae4000a15465000060344940036053448006e,
  0x80121d001808803a0800bcf00e0c4800e04991800ea5bd53400460800b9b00ca68804204dfc403420822f37000150812801ed60028008005116f56a0802cb43938003c080ee7b000470804004707000120498cc002c0a088c003ab01ba0005c30def8003c0823437000ef0801808004bd01e4c0807cd51db8000601ef54006008001cf015d5c801a080088300359880464276ec001e146b800020080052f2f0240800624cd84000608003b901ca1880280604980128064348032408935ab0000408004085968002c1485a0011408799f7000058804601db44002a080050b02aaf8806601e264001a9a32f8002808056d500082880140808dd300d96080340800013a2d848c048020a4801700800a7b03450880e4084c97500004080100804b85001560804408005c917e3b881ce080746b0080cc802e0800773016260800c081d081000228801e,
  0x802c77025290800e08069bb01c0c48034080076d00ae6c8018053ed40006081db6100081080b033b35000527ba35c008408098a70011dc801202e440003cbda848001e089ea97000024800608002ef01ec00800608d96c001a0801d9f00b54080280810d8900069082240715d800360a10fc0064027f0c01885a2a7c0054084832f00007480fc08002ef086b6480160803a2b00055880120805ea5000ec4802a14ce20009c0802bcd00c018802c08001c100b330807074f5b00024d760b8003008001150f1b18804815bd7800120802197003dec802a0e628000fe080794b00058480a058fb0c014aad7f9000da01fbec0060532cdc008e08001f708003a1012661413e08005272f81ac801e91fd880068080a3730019d880240800a935097d0808e08fbe8500003c800e08000650280a881021385fc003a03be2001ca273e3c0070080ac1b0007448002,
  0x81a3cb00016c800c0938740024080334100ea4c80040800eed022c5c80066d6848004408072f5000850805208006c500de6c8008083a0850002d480664415b0001c1d82a800ce828d6c00360803e33004cd080360829dc000c080c6550008a48036080033b04f160802401a648005808000a709c9a8806c110fd00054030ca8007808020b90061c8803808003d1003c28800a080003d28a6f4805c0a88bc047a05d8a8001608007511e93e4802a0800b5700ee0881c203bacc00740800dc700727c806405cd9c001a0811bdf00296081bc846298001008001b1518568801a080036d02f3b4804804771401143ea41c003408ad2c001208911e1000090800221b59c0022080062f01a868801e08014e70019d480900802b9901512c8006080017f080020900a0e100560804969014c44800a0ad160003c0832bb500061880500800b2d002878823a08009074ebf24844425e164002e,
  0x816a33000f5c80be0257a0004e080006b0302dc803c08082fd00047480180800ffb0058bc80300f504c008c0804f750027d480120813b8f002e408018080071f0e3ab080104ab9b000842488680032080018502dc7c80460800edb0026b880960800517547fec801e12f690003008007b50028508080096f53b000010853e03ff0c041c24da3c00061c4ff000240803c0d01dff8800601afa4000c07d91400120807eeb003020802808005a70be050804808003590ab480802608e9f400402e830c00302cfbd40048084ae0d00009c8036437898003c48bb20000e5fc8e40028092853300000c800c1aaf9c007e08000670c62a0800215e144003a0bad380012080298f01bbdc80ce080131907e7a880040801f970160e080021f327c003c080151f0672dc80960800a57015f68801602ab7c043806141c0350080055701564481180810f51003bc48020,
  0x8011fb01d4f0804408093b5005918804e032384003a0800359051cd8800c158c4000c6080917b000b9480a4444f7c000c08017a5020114805858d0ac009c0b8a9400ae091be29000030804408064c100147880825747ac00b403512402fc15680c02700800dfd1721e48064080132740b264804a92d6580034022e000032080048b007354805408095e90002d4800a08050350083a080240809fa30039188044080010d011510801604110c0092080023b05a8c080161156bc0092975d300060080094f0051b0814a08184670000d480d0080061f01e7a4807e080184d002280800e41cb4c003a08574ed0000f0809808008cb0c5d40801622f8cc0006080013307eb58804e0800161080031d00b2bd0006169ce0008a08000e30d2984836e09a010028808080e70035608004246858000c080611b003e4080d20551c400080236fc00060dbe00005e098cb8700000c8014,
  0x1a1714004892640c002408d2df100003c803038e0d4008c32dd1c0048080133703cbcc800a049ae8005a0203dc0026132d48001008001910c5d1880180418c8006608811c00c2038228004e080069d0106cc80a0080377f00b514806008009f76542ac81c813e294017c4bfebc029a0800c115b379080300c51b000340800683008598809e041174005e080254b02eb90806208357710000648016a9d6400020103000008a086c68f00007c803a08c7a8002ab89c2c001a8124d000162b4904001208002650163e080c001a5e000e4080f04f00019881c8080139d0014888014229f60001e03b8ac04920889cb900004081ae594f9c00320800c073014808030024920008a2c9a34001c08e77c007a839e6000340a0308002023cd58000a08041bd005b74800e08e888004c,
  0x802a83017f80802e109bcc00800801a3510bd04801003ca74009208001b70361a0801c08004251bc9d880c20800c25002b4c80a202732000420800175080021d03f675002a0805fc500e34880102fb3f8001a082c11f00040c8096031d1800a00c829801260800ceb00276c801837c0a4005c0529c40054091eac000a0800fa309a248801a226c3c0012080f1d50002008030296c600076081000f00011481280803991000484807274a580006008080030005c08042c42124037c350ae400322c252000480485b0006a0811b2d000834805a08003f5016d2880a808016f90076f882541f30d00046152eec0056080db1d0050c8801208004c707cf5480b408049550159a4804c0de3fc0062081b59300013080420803199001844803c1a641c000a38a8a0000c041118005a0803761000564806ccdd7cc000e080110b002360807e0803ba5007da48004,
  0x80fff10000f880162a0d8c0030396b7c0036252540000c0198d8001e080803f00543c80380808dc501113480940800e8f25abbc80183bbc14013805a53400140568ac0078327a9c001e0800e7513fc60801230be9c00703f3f9c002c327f8c003401a25c00204e5204004e021ac00190495660000e0754ac005e3a177800782a4fc8008c080233502cb4087080dd290001008009eb008eb0800808002bd06ac00803a081e15d00030c80260801e8900d4c08004080089f0023e8809c080002b080052f06c601000603090c00063ad65800080473f80024081f9d900061080280dddc00024390198002c080062f27abe08022080832900053480180801e0b00ee8c80201a20f4004207f378007c0800b1101a610806008177e90002d0801e974eec014a0802b4b014be082dc08003133c16c880ba809e5c001a,
  0x76b36c00140800593020a1c80640803c97013254801208663fb00003080202156b00054145948022008002ef0d426881a01167b8001c08022390163b0805a080b4130001ec800808076f1003ee480125c0c98000ac4b1140066b4b0b8008c08015f710f6d08018080043f071f80801c06e5f800260801ead0042a480a008007db007ddc800204ecb8001c081058500258081da0802f2700474c83ec0801693001b2c818a146fa0005a1ae5cc002008006fb01012c80100803c890075e480aa123f68004608001af105fcc805a3a1e9801ca99f01c0046034db8002c08e573f000040803008001a5606da08016081135900257480380453f4002208386db0001808026080044f05d994800c0800ab5084764800a0800e87343c68806e2d0914000c0800665006c1c8004038bec002c08002f508de4480ee08000c708000d317581901b208001af0335d480be02e488049a1a9c2c0006,
  0x803f910006388030084f1f90001e8801205b66c00ea2c11000046bc5adc00565e292800280805fbd00ab18808408b2a7700003081ec21baa8009609ff28300000c837e080146f01b51083c2080073700427c8012080067f050288800408001a300d440805c5b4138001e080050b0087bc801008002dd0052bc802a080240b00355880208f8988003608002f5066fd4803408002a1009204807a61181000120800ddb3478e4807608006790a9440800c080045500c558802cc16bb000963289ac007208083b1013ac080420803c0100c994804c0995ac002a08e16230000308020046b1000429f50ec0066ad9ec001c094a34001bc08027d101d59880da05ea84004c0808eeb0007ec8506020cf000306e5c10006a081912d0004d4803606dd100048080021d0f7d40801a0805df10038cc80160fc1e000089508d0001c08020b1010cf8800c08002cf10c980801e,
  0x14e7dc009808006072ab73480060801537016828800c032800000a0814d55000444807e4c87b000200830ed1000050800a5430e400300800d2100ed54803c03fd140078083b149000354800c024504007a275288002e08016e1000edc801e0805b190213f08002125c3c00160309000042204f9c004a080042d0ec278803a0800c25012d2c80b40a602c007202c23800440c2a200028080004f080006798ac310024080103d04e8e880748ee620006a080022d006d7480180800293065bd480600802f410012fc81020a3a880126080658d00186c855808001b700cd1480180766a400624207580010817cc80002080003509301c8066080236b0006e8804e0280dc001208055b101689880348f4f300078080017b01c7a0816208001bb0888cc803813c2ac00120801a4d0977f8800c08000b508001a31984d1007808017f51f0400800c081f80d0001d88034afff800014,
  0x8002e7080032901a7bd00c408001b70089dc804408000e501706c802a080ca4b0062b08046080015b2d8d24805426148c000608001a58a1950805a0816d7500036c80aa0b3d58900000882b80800827002f088064377850027e0809f5300023c81c608d1fad00001881ac3332900054080392500284880120a6304001e883c28001e32d44c001c01b774005a080ede5000b40801208004eb01e93c804242ba78001e0800fe909dd048024080854b00c06c80b408694b700003c8018080d343000a2c80300a9314d00000c805a6849d8009e03d6e4008a080006d07eb98801e5add0c00463ce070009c08000d30b350883b617f3ec014408050ef0090ac821c01b1c4010e0801c2d0008f08034080002510000290fe0890008045c980042080f7ff00608c80181a9fe400720254c00076080a1c50003848014080632f024e8c801e08003590b3c90800408e668006033f4c80012082702f0000848018,
  0x3a4734001e0806e03000830808808001331cd04081561e4fa40326080473901661880720bed2c0070080074f65aabc80080814141002d7c80a831e3f400540821df300022c801c037c8c00065fc2c8000c0800025080002b124da1004408013af00d9488046b63c640002080268f032ca880460807bf1018b6481b2080b6e300042880c608016d301b61480100800ae7004c448060080007f080011b022be5007405b50400120803f41008e60801e08451400ba0803079008db0809408003d19ab1c881b8080005308003971573e9020403035000ea020c84000a01c30800ba0821127000204804220c550003608030cb01a58c807e0801241012e2880140801d7101bca08202080842500041480140800679008d94801015b6c400380800e5746b61c803c08036cd000f148046a759e0002a67422c005a0810ec50010f880f00801565000b8880f0cb8848004408006d90257b080123c3d9c002e0802a550061b0800e,
  0x14843800765a6dec002a080115910d0b8800608005290de75c8086082414300020080460800a8b00375c806601fa88001a082de5300008c8030080096b020804802e530628004e01cd64004408000ad080011b3038ed001e264ff801ba093024700002481be9bea68019001cd880060036f18005608007cd00571c801808f08d500001c80460827c410002a08014063b98004e08a72a900001c823208102370032e88026106d0c01d4746e7c0034022a34001a0800bc315429880700800dff015d388068081c1b700009880423df5040022c46050003829e28000161e03b4001a084259b0002e0801645da94005408120b300036c804e08001611155908062080b58d0003d480d004c1f400f20800aab001dd8820208085e10121d48032080023b053300815a10e7bc001e0e21d0001e08007c325abd4805c602c6c000a117438001e08301e10002c48020,
  0x807cdb0015fc800c03deb4004401cf1c000408002bd00791480420801475027af8804a0800883013534803a2bf4d0007a08068b100135480780dda1c004c080a5350011c4801e080729b003a68800c080004908000a3667b01003c09b6b8000c080c4eb007230802a689c9400187488fc016e05f2b0002c0800257008b58800408054e900b850802a0801ba7002cdc805608020ef00479081020350740156080543b000500832808001f300e07080960800f5319c0d480a20ce7c0001e0804df9000d5c8026080824f00515880402475a8003c081196f000fc081ca08001b13b653c801e33df10001c0800ac10040088038065b2800640800f672f4a80800e076484001808339ad00025c80480800ae70019fc80780800b57020d2c811208059db013c508128083959b0004c0809a080025100d464802a0412f800a255ce2400f60805b1f00427881040800b3f3aa180818698b56400ca08002b32936a081c4,
  0x8003fb02914084620802231004c24801cc43e9c001e080074b01ae98801208018fd001194803e0801f67004598806a0800cb90019d48024080eab300117c804e0800dc902efb0801e0d82c4005a08002ab02a3c08006077244001427844c01ce080006711ca10801c6c6738002c0806ebd00086080b4080181d04101880960820c090014e48010080064917f784805c09f664005a08034af03e6c0800a08001a50800233027ead00720817ffb0000a880420801c5502db04805a08558cb0000f080200bf690017e08057a1011ff48024080bb91000474801808c59e7000054801e080098f07f3e080180802aeb0006f0805c08080c900066883f64ca0e4006a0db76801d60ac8140028080555b02556c802a08301c7000138801401a200006c080f8a1000118801c038850006608010af05bb6c804804953c004e08004c705791880360806c5b00075c801a25ec9800461cd964008c082260d0005b4800a072f60004e,
  0x8029d50007d0803608112cf00047c823e08004193db1f8804a0806f850006c4801c085017f0000b480020800f670ab868802805be4800023a924400960664a80024198c5000480812d730003e0803a0802e5701988480680805ea5001a8c80900800581507c3480cc080c15b0004ac838e08008bf03343880bc01e050000a7794e40044640da4004005628c0002081297f000a10800a26cb44004e0800067080014b105001004e0536c403d808001373b9f04806e1cb248000a080033704a0948050173bcc0022037c20002405ec3800f607461c0062080079d00c518800a08006fb0028d48002042590004e01a804002452d0ec02e82ac65c003610bb90001e08014b7003c7480b2080016f01b990811608016b500a214800a8f9b50003233a2f4000c08000b308001150678f5008e081d13d0000a880ba09b499900000c80020800f312416c08040058ec00080,
  0x3d61bc003408817e100003c805c90170c008a2b79600076312da4000c01e21c002c0836ac30003f4800a06fcf0000602367c004a08017e90746f080100800e57003930809e01bb44003608003d700e0a88106080279500a4ac843e0b52c003a402bf78002a08035650375ac804008003e531a61c80201b097c00180803bd100386c80223a2d50005c56c548001202278c000408000c108001990d8955001401b4dc008807a55c007261da30001ebaa5fc0042118530001a26369c001c04314c00841d9eec004e245ee0006608009ad0085bc80300806dcd007ee48050455414006c08003a108ffd485800800f5b0032948138080006b05150480500f2ef40048080135d00d40c803013e9bc004808003cb00c34c80ca843c1800060802fb300a35c800e080030101f6f0800a0802531000984803c5cfff4001a,
  0xd810000280808eb10032d0802608075d1001e14800a100004909597080080371c0007008043c701446080e601a50400f40801c450197ac8206049d20003a08002c52bc17c826408140570000fc807a08015910046d080c4080157f0046c88062090a6c005a08446bd0001108048096820008e8ab5a400120804d8d003de080cc08054fd000648801e0805bb101083c818cd786ec000e080121d001dc880180ceeb80036080164f004abc8048020fa400240c065c002a04c9700060080098f012dd0802e0c6b7c0012080166f02ca9080c00763b0000e0808ec700019c801808066950056fc802408000ef0369a480240820d590008a4803a0800aed8994c08290085d2650000e0839a6dd27400863bbee00004091d6010000188114080078d00d9b0805008049450003d0800a08016190a0524804e2e8720002618ce8c005264f1d0009e044354002a08002770f92208006,
  0x58b0000c00813b3d0007808090080d60004451eb5800060804f190063bc8046034ec000668dda4c001e40fb78000208008bf28c82c818c02a64c016808003a90b7e14804c0805723013fa480180800599009e94821e138c88047e080040902504480840682bc00080819907000dac800c08007eb00523c806a0808c5d0072a8809008007bb015558800208d52400100802a4f046a64805408005f308006fb004735001e080094d006f60801a080010713432c808e0800ac103b130809e0802921000e248016cd06380050029b88003c08e8faf000070802a080014b3b16ac8004b5c7940086021b48003c0aee5000280826bc10002a0825a08035170005cc80aeb5ee3004d4080401b007e08802e0800ceb0dd2d48012304428000208000a7080011b01e1550034080042d1e2004800c02a0fc00a4080d8f50001fc806445d62c003e0b4d4800a20811d4f000e84814208003b301ad908008,
  0x3f66000141012d800780805dfd002a5880040decc0001206e13c00320802ac5008038803a0813b79000834803c0800fd300594c8068080206300cd3480585ca924000602b740002008000ad179f808016080064700482483360800cf74bc8b88074080207d0190008126080202703649c8276083aebf000098818408000df08006c5010bc100140801f7b00e758803c0665e0003c080085900902880a8087bbb9000118801808018d106d5f8810e08001155a34ac80a808011f5005a748010080013902049c801e066660002a080918500ed6c8018031a640006687f90007808000f1080020b064e610012af227c002c01a6b4003c028a2c004c08099d70019bc8032478ed00046a659cc028e080e3ff0003a882e4080b8af00088080300800dab00122082b0080065b005340805c0865561000028800a055adc000e0808e0101049880d608011ef0045cc800e08022e50cd9d0801c090a3800500800f7f000f28801c,
  0xa10e0001c023f88000c08107c30002d0800c080047f051d988048080017b541c68807208041ab000ccc80c008199f90005dc80180666b4002608008a5a1741880460867853000024806e080008b080013705de610058080115900a0508134080013d20cb88800aa368540002080061118cc708046029ff401740802d070008c48420080001d0d467c802008000df26dfa4805ed5dd400026080283f02ed44801e08106af005978803a0806217000384800e088d769000128805e0805ffb0124a4800e080569b003230803a0800cbb007134806e08000b30e4700806609042d900004482d62d8ab8002e6bd27c002c083f695000044807005e0ec000e08015290020188046062694005a053e680036080af0900158480140800c9101f78c815404247400680801fff00505c80ac080e38300015c819a0801acf030500821a01ec0c001a0801edd004e08827602475400be080018504f6b0819408002c5007b8880348b65600060,
  0x8000d312dea080224ce00c0030080076da1630480203aff64004c296f1c000e446c08004c080804b0015908078080e4eb000f00801203cb640054080187104efcc803c099750900000c802a080a24d001b788078032e68006021f4f8005408117050008d0806808096e500e440802a08079ff00c5bc80780818440340035a5400842ea04c001408ac44007c5c87ac00140823fb1000184802e9fd650007208004fd264f24801475e36c01ce095e4803cc611050001c29998800800800c0b009d88802452c750004c0802a2f099228800c1d5c20003c080183b00dd2880061eecdc000c0800551014ba48018080008908001bb0836f5002c0826f87000a84803442c2dc00020802975010610804c0800511080a18802a57141c00780d80cc00500800e35029d4c80e40800bcb061b1484500801387076f4c804628c86000740b513d7000008800c,
  0x806c59002340803c043f9801586bc57801b60800137026ffc80701bf21c00f0080028d03f7748002760988004608df3c008605f6f0002805fb8000fc08008295cdbb88336093dec01b00802a830cf834803608af71d00003080020aae4c002a080961f001da8800608073bd0004fc800a23a9480038080041b0105988036693d64007861c8a4004c080ab7300020480ae081340500334880240cab90003808001cd010d608036174cdc002e0371b8008a0804261010704800e140378004e0802d71001a2c803c080042d1fd77c800c08038d700ddec80482aa0dc00368bf3c0001e08a65e900005c802408029a7000cc4804e08010f326cba08048080150b0139f080ea075eec01c841ef3400060800b290281e08094080128f010638803c019980016a080085f071a3480480801fe70277dc806c0801733001054821008007eb0c224c826408000e3080026b02cfed001e,
  0x8002f500a66480120805053000a70801c01cf98004e0800551006e1c80200800c2f00132480821ffc9800bc0dc6a000182a02f000600800409016cd080ae0801d87004244803a0cfc60002c080061100c35880220800e1d0a6d0480240801e3d00194480560800277006c70801c70def8002013c6a800160801b41006804806e2871b0008a321e140040081685b00014480080803e2f00899c8028083dbf1000084802a2d5a480018a1251800b008538d900026880ea6886e407f2096d40001e0e1bbc000a080007f020eb0800604c6d400240806745003cfc801408005030265cc800a8d1fe00030c10b00003e02a8e401e40fa284000e02be20000c075c280010080148d01e43880145ad34000120622fc000a08014990095b88036080321d005784803c160e0c0006080005308000ad06298900a208001910b708480500800b8d05c954803a,
  0x816333000d348022080020b00fb7080a80803ba70615c0800208e8e1900002c827083bb44028e080022300ac40804e080260b001144808e08348e90006d8803201c2f4002a08088910005b0803ab60eec00120800e9b06ac98803c664a400012791d8400360d6f50000608054df018654810408008f9837b6c808e1f6080001808006657fe5d080420805c05003a5c804e08003b340bf9080382cd64000360801afb0169ac80160846ecd000078831801bc4803de0eb23c00260806d730028f0805e3fedcc006208001994fdb908024080529d012b6880f074fea800289dfe4800720800c9135349c800808074b100053c80900b83f4001e424df80022699534002408295c005608009890304308004432f78000e6c9b4400880465cc001430476c000aadb80000ec088463500011880820800c61011db4818608043f9000528853a080d7d100081c8128,
  0x8000b3058280808a7cf9fc001e0802fa505875080040ce538001e08016d303399c803c02de1c010e08000d3738b28801e080060d0555e4807e0813a170010e0809008005bf00750080b40816ed70000d880f608000ef02162480c2080094d6a24b8802440dc60001e08022bd0051f4804e0801c4b049d78803c401b7004f20807a110005fc801008000250800805077665004808002c50245c48044086621100006480220389d0001e0fad7c0044082f64100028c812413d21400129ee2000024bac5b8000e08396e900055c8052080e1cb0030d8803c080096b016c80803c1474c800b00813d2d000118805a042c34005a080141b2c5c40801e134e1c003406111c0006080032b0427b0807a0803c1f0004c48052080013d2219e8804e0805e3900030c802a0800a8b0080888014080440b005020803008001fd08004cf00f281001e0801af3007bac802a08036050012b0800a08f3529000054800cc0741c001a080d279004010801e,
  0x2a06c800c401e8400150080049d0061208050080040f5e028081260805d67023114808808120f50025d48042080012505cee080c61fc38c0252080177b00e6d0827808016bd2b088080300803941010a20800c1a1388000a0eeac400540802abb000ef48014080236301e0a480060800b57007c58800a19f98c001a024310000a080061f3fd2fc8096081dad10000f080320760fc0040573534007e0801537001ef080ae05934c004e26d94800620800233049c6480a208002650dbc5080a203449c0018c0215c000a185b38003c08009350926708048080059500b5e08422080215f02ae3c8028085f2c00d8080061100e3c4803c08005c9003a14807412a21400e830a5cc010e080085903e3d080560803f0d00943c80fa0800061042210801894efc000aa1ecac4004208007c300627880ae087ca750000348094020ae400bc08001c103a51c801e01b4100018,
  0x8011c504a7c480ee08c6ef900001883260800089080031d0ff935002a08004690800565006a1900041f36e0007e08000650af8fc81040800eed08389c8082134868000c3de9c000500ef4a00006080018d08006470154c50042640c70001008001eb00cb708072080ce470001d480080cdab530000048102045ad8005e08008ad62a27c8158080050bbf7f2c812c02817401b408003ad02340c806208006f701fc2880840825e49000080805a080083f0cd1ec80f40800eb92cc93480fc1890fc02be085b6a900003080ba62805c000219f438000409ce70001208006cd141714803823924c000a080002b0641588056085f4f70000ac80720801f97001168802e0e235c00500809b17001f3480043e8b24005c78bfcc0126080045d021190806a08002230800527007ced02060853443000170800c0a4858003cbb6840001c63e1780072082145100006c80020800e710736a0801881cd7000460869a57000054800e,
  0x250f4007c12f84c003c080017bc39a2c80140965bc02768d87d0021027ecf001440803bb7039f8880400751680068089aa77000058802808173710008b8800c08011c30eb2f0801e06c7d4002401f5cc002008007c903bcec802a081d1e3000ab880c414a2d000e603bdbc01ea08000e3029310803c080321700142880cc08000a70474c080142f1c38002210cb5400cc3d2dec0026080321502819080706fd53000f814e4200408080069d007e50802459294800220800d21004e3c801208002a504e2a080a808002f50800815007111000c080238f0351d88096080010d01d22c801808008210176f4803208016cf002a3880a80800397008848803c0f72d0002a02705c00186dd9bc01360801997030d80806e06064c004c08005db01b9b481d413ab5c00480800029058c74803c0867ea90001148042080138b0b1cd880260807721006afc80ae7187f00066,
  0x8002bd03640880140801597018050800a080263f02d72c801422931c002a080052700602080f405a3a8001401c5500024047cc8004027a36800b60804729000ba4800c0854d400123b0ba00048042070005804bd2000441c3e3800280800e4b2d202880546481e00470bfc8000052750c9c0096571c5000c8022a600004080181d006be8808c65c780006008036230010408036728ad4000408021590010d4801a080015b08003c700cef9004208014a100166c802808000a308000d3693c3d002a0800119011c70809c08017f3008fb880aa18a0e400d6080006108003d10419290006080016100b2ec80ec0801ef7000ac4800a073440001804737000720801b0511613c802608005c910cca0801c06ac380054080548f0049808030083220017a03f024025e01aa3000500b0e1000460802a89002394801a08000b501a590803608005650086448018,
  0x2bd6000de5d8644001c01ccbc03020b5263f00000880f0081f5e90003388252083624001c02b32c002c08024b5006a6c80367eee48007c0800bcf007d10821c0807a2300517880561154d4002e08215050002108012080517100078c800608001b76f2100802a0ba6e400327b5548003c42eff00072019e04007e08016f90423b0800408027c5000a68801e03d5e40036080074f057b408002b5d09c0036020db0025608009d901b4ec80b60360e8004c24bee0020c08085eb0001d88120080397d0025288084085fbd9000040800a08048ef01de14800e01f33000360c388c003a08008bd015bd0800e1bc3f40018080563900469c80dc9e745c00e607216000a6025af400060800d4f0b4f78804a2f9b3c0040080006d02427c807e0801813006ee88186080c3ef001a34811611be400184156eb8017408019b5005a90803c,
  0x800eef020da8840208003977a292c814a080024b01ad008072080101f000e1c800c22eaa4001e080003b0e18b880e008000c7afd158803c0800943082c10801e0e002c002aac0300007808011e7004c90800408296d10002288008080c5fb003388802a0427f400300206cc001c06f2ac000809308f700002c805a87504800fa8eb8c4000e0378b8001e05b28c008808004e10800779003235002c08001c100c86c8208c9d8b400260800b89470338865e019cbc000e08000e5011920800a080a05700144c801208000c79f8688800608003fb0088748056080166f0140b080884709a00062080025101bd9c80040801b470b3cac80121934d0004e086fbb300006c802a3cca80009e07da4400041db50c00320d9b28000a08010fd0042b4800808052bb000ba4803008037ab00079c801003b064008098398c004c33d6ec014611b49000060801bef039f448012,
  0x804aed001698802402fa0000086628100076080af13001eb4801401db640028080076103a76480e405c70c014008025930028e48352080148d106aa082a03a16a000841b3a3800620800503003e6c802a7520c00028080085300cb10803e0819b1700023c800408001e705a36c801802d60c0002785f98001208065390041e480160274f80062080044304d1f480460807eb90002b88008936c280028080008b080022d03676900a208022e5001ee4801e0800709002dd880da28477c015604b03801f214a67c012447ba640182530a68001e833adc005e082112d000330801492c488001c65f6d0005c08081050004e8806a08058d500153c805c0801c4b048bfc802224541800805a1d6801d20800c1106681c811a0801f97119a90801e0802c390a8ad4803e0a5ce800300800c73001bf8805208048a1036dec80247c62fc0038080017b08001e709d0dd00b2,
  0x846a8f00024c8080176c2c001e08011a1052c10830a024f3c00840801ca309c48c800e084af9f0000e88018080c763000ce8805a031aa400060800f430019d8807801e23801200ec048051a09bd17b00000c801828d07c003068301c004a131cc000180800fd3001370802209660c001a069e48002e025e0c000608000592ef770803208077b90002bc803c08002a50af7e480a801a3a4003406af2c0030080187f000c3c806008008c3b7f27c8060080016f063eac8002081019f004aa880a808002690a1e78807208003e50093ac80460678780092cf8bcc002886fed400141342b400a8080e98f00377c8042080022d046a188054080039704b220807006d380003656a3b4005001d83c010008010a30a54ec802c03a54400580800f0702a84c801e0931e2700003080269a342c01240801f99013554816a0711080030082ce490001788010,
  0xcc77b8020604370c01920802e9d002e288036019bec007208026c9011de8825601f194003c02fae40014235564014a25262800dc08003a10078008002080067f0b6f0c802e08031ff0136e0804808063d900ba90800e0291ec001c3610ec0006080ba25008c108084080110b06cf48808c080062303dbd0801632c1cc002008077590009bc8004071c34001419aa1c005a02644000ea080178d018afc8262d3bd6801f2080060d01188c800c0800641003e34805c1cbb0c00ee08012df13cf38821808004c122199880e2784f2c000846fb9400242dfe8c00825cf688001404292000420f5e0400120801613026848801088b408000224dd6c001c038364003e066b20001601a64c011a400440004e080008301bad48002785660001e1b83a4000401e114000208006f723fb188016,
  0x8002cf0456a880e40801af303ad4080120800af3006864800e02e000002a0809883004db4809008227e30009bc80520801b05066288803247bbd4001805dfa400360882c13000038800c080b7ef0016d0803a080e339001944803e080a3c7002c608018080fee90001708012081a7a90003bc801cd89294003008038330012e48056783c88001209fd24000c07dd64004e0803761000790808808004a90134a080b4234318014c081669f000460811abba77c00164f62000146117f740304081ff01000a4482400801c271cae2c80482ce76400440802441016924804008004631571648038080b9a700061c802404817c001c0811d35002934800c137274008c1fe43c001808050350031fc8042080015d060280802e08001af11bee480140804cf30014b48004080069d4a9f0480122216d000300801949002fd0805453aee80008080020b007a4880ca75920400ce080039702811880b8,
  0x7aae4003e02476000b208040210004ec805a048288000e08019ab000acc80ba08000e513e868805a08013d920211480522290e0003008008f9b3cf40800c3d6a280008080562f01d5d8803a18300c017c08052930005fc802e8df93000500801cf301bf50800a08443ff0000e481641a71240048044eac000c0803701001d54807e08ba875000050809a0806bff00c12c840ab8ccb800540397c0001c080095506b7d8802a08d2c400800445ac001c8af6e40072955a280230080010108001cf00f1890058526ea8003208043bd04b62c8048cd13fc000a0801d9900b7008002c878fc0076a14cf0003e22e13400100374c4004e091b48003e01b40400300800f4d58d1f4801808017cb009cec806a025b18008c0800805699220801804357000760804c570003848012abdfe0001a03373c00fa282ca80738,
  0x809cf100033080380630e0002a0800985009a4c807808024fb00481c80a808000e308000f17102c5002208398390005b880a80598f80044080dd00004064c680102686334007a59a4d0003a08282610005dc82a808003730b7a3482d008025d902065c8034080a54006e080064932cb88803008f84f500002881de084979900008481220802405001168803c086bd1f000110800408054f7011b38806c1185f000c848000029a089ec01c0806fe3004ae8800e08000a308002dd0853c50084b6738c000a0407700014081a029000238808ab20a8c00246ee94c00160630600018068430001206777c002a0800265a14df8801899a06800d8057768011c080051b0039208190488d000254080fc430000e880e20bab940282080c41f0009f080080800241012e80800a5566bc00200800a491f19e480c0081e140024080312700076c800412a5e4000e08015c512ea408052,
  0x646588009608003ad0059fc809c080010d018704814408659401988967ac00160800c89008fd080560800a573988fc833c08001b1179a2c822602d2a00014019bf800108803f8006cda5ec0009608042c50479ac80065832a80054080c59b000a20801a0801349089b1c80220813643000108803c38ca3000080800f290038e080ac0801f0103dfc8808a02691c00c8080a247000424807c021aa4000815361c001e0800f59000ee080d00fa500004808096fd000bd081f408027950098c880168a1d34006008000353d24bc800c0806c9b000ad4800604a11800200816a5f002008806c0803e2f006aa08016080ae9d0001a48002a1629000242101780040080052907c788801401bd4000c04baf4004f00814be7002be0812608554e30000e4805c08059ff000c148036a4b630000c081058f0001188018185888004c080009d08000b50c25b10054080bef90001c8806c,
  0x800283b9eba88014084b815000080800663a6c40022180000b428bb0802008030b90417d0805808002cf053f40805021fa60000c0828c610000c8800408009e301278080ba084dd3d00003c8066080014b027e408006081d801000204805025a18c006601b3c8000422eb40000808268490004d0801c033108016808008334fe8b8803e721f9c004608f9e5900006084f808003557e91b080d8080001715180080b408000f101c638802a08001bb02ab64802645242800580320e800327440f4005408003d703e4d48006aa4f700042020e34005e08019c707b810801ea0461c0014080163302299c8042066b78006005480800f0082662300057880841e42a0000a08065930009b4800803c08c0018080303b00106480120817fb3000478801e0816237002c0c80100800c0703dfec8068080030100a4e480246c25c4008e080136703bda880c0080035f0258d8800206637c001e,
  0x8003cb0101ec8154080325d0648e48630cd5a44000e080e0d7002068804e835ff4001604ed50001a0806ebd00059c804601b810000609a38c002408001df009b6480020805dd30280b8801c08001b10eb6e080122b0b0c0122080051500be8880fa0991e4300000c80140800a13721cac801808a8e7d00001c800c0800a670be99480b806d73400360800d85439a288002d3c9840030081695b001a4480060817e5b0000b8802a0800e3b005d34803c0800665015a54801e0800089161200805a08f27ad00001480840be09c003c9d2584004e08016e1001c708018087f7ff000100800abc1b040008298564001c16ec84002676d73800640803d2d0015f0804808004b12d870080a408011e71b5c788196080038f06714c801408079d500062c801802d554003a08000a308005b3019441001a09ce9c009c08032ed008cfc84f2080008b5b15d0823808004075010008110080004f04f7e080040802605000a088018,
  0x4d138006608493af00008c83a6080a0db00a65080420807e4300bf7c8068080074b00721c801002673c001208000655d48a8805c08016ed0069a0804603780c001ec4e348004812aff8001a08001eb074344803c08032c90020a4804608010af01eb7080067c5aa40032080e5a30004a080180806c19000a10800408003a9006348801e0e355c001a08011d100158883fc0800313080051100788100184ce0d0001c0863e41000258803e087dc7700002c81323306c802ee080060787b074801608001af123f90805442f2b800182671c800186bac48001e102b9400140800da300301c81720803c4f03db608008123b300028c046800018067fb000389d5260006408045af0016f8802c0804ee90007c0800404ae680042d7748c00240865b3d00003c801e080002b080011bdc2f3100080800e9b0048e08028080181d068bb08048080009d37f14080260800a9f00205c805e082b23b0007c8812e,
  0x8000d3080013336a1350014080ae7100551c801008074b1004fa4800c3257940008080587300083c80243e76c401081ef46c024608000650800293034581001c080088390b56880140809a75002aa08082084672f00048c804206bfb80080978cf8000a08261cd00044480c6080011504b3488096661674012ed1b2b00394080393d0080b8807e080f30b000c54805608047c300302080360203fc0022080030103f4b0800e168bec006a08003b308005f3004801003c4fb9a8001a20996c00360817b670009b8800408006ad00eb20809e17d4dc00521d8b0001b80a801000e80dbfc0007218a9a4006808021490010e4803a08007139627d8800e04dbb4001e1d92c0002e023ba401b207d38000dc0805a1300097882720801f7b08c9ec8058417e4c00900800e7100f954801a973ea000600abfa0001249e25c00420801105001738803c080103f19df00803c,
  0xb38638002408008c300f930801e08008f50ee7c4801a01b940003008010c1001a60801602a95400020800611071d5081502eba90000604e1e400220804eaf0006c080a201b06c00c20800641069a88835208025d9076ecc8014050c5400820800125019998805412dc8000f20de2240118080006b8899ec83b608002cf03200080220e4ef40026080071f007af0800a565524000814af14000c080201b007aec804e0862f5d000028803a0b24dc00546d91ac00d40803491004b94801801f76c003408a00c00180800fb300278480081dd67400a80800cf70102d480d20801d5d031178808208007cd17df5480a41d9bfc025c2479d4005408039e50311f480086f967c00300804c93004924800c8237140066cabbf8012a08145210000b48126080021d260b0882e2086a2f50000548084081bb690001bc809201dc68003a0802a83044d848018,
  0x3885680006207d1c0036045580001e1041dc0046793068002cb7b6e0000c034148000a0800c07002094800208008db1c51d080640801a2d006b8881140b0ac0002020000058ee50080580800af13fc99080145cdb7803a80a28a01000008801008013d900214881e008351e5000168800e2533f40334158e740026080109d00120880160801e4f0069fc803022f8b4001a3970b8009608002f90356548048085b08d00026c800c080147528e7e4801e08037ab010ad8804e1c73fc002208037610038e8811405db10000cb1577800060816a2d000144808c08003ad0542748028080336b02ef1483b60800761077138806608002773fea44817e0808dd300ec10800c97cf0800aa029404006a08005cb480210817c08000c11d3008816c26dd80002c080006b02c318801607b96c006e0800b5100abe0800a0accec0020080016f022c3c804c2b41b4001e,
  0x21ef40080082eb0500053c808208051f5000ac88086081000f0005a4800a0800dc7049de88044050cf0002e0749c400b00e74340090102254005208001eb0cd230817a4e140401ec0be35c026c093c88b00001480cc08007cd9e665c82160800a312bddf8802e25f32c00183a03ec00920801b3700c268800a0800257080033702ccdd000e861c88003609172c00c4080245f081234812208003e50466f0804808000d3080044503610100700dfe60000608001cd08005030116c5000207bd90000c0706a80048085936f000058802e18306c00120eed5800206b2d0800b808001d30c856880d2a19b44007808021590766448504080fdc001e063d2000380802c35004af0814a0806fcb00908c802408004190758b4800a0803749031b00800e0802a4f001c7c801e03add8002419c4e000160800841003c0c80f0d0244400a808006fd490854805c08bb0af000094802a,
  0x8013070b19fc810a450a28000a087518700002480240a28dc001e08105d90011d0801e0803d73001554803614c1d8000808121d500024880120800e2f003944803ac672c0001a4bc23c003c33df1c01ae080968f003738800e080044386047c80542ea254004c1ceb040038080139102716c82560800c6d006b40814a0b7fb40050073e8c006a09d6f8003e6ef384004e0803865010de0805a1d875c000a2583a800660818b53002184801e9404d0001408008e9011dc8808e08001b708003550156fd019a0927b800e418ba5001d8048ba000027375fc0018080136901a6148064036e040002080003d080006570c4210136081f0370000b4806e08006d302343880be02f5bc00e60af4b0038201d3ac0042bc8998001208dd8c0006062f58000e0a295c000608001bb130c708078a0df80000c0bee380016,
  0x8008150074cc803037e52c00101344b4001a080b4f7001d3880540b6ae00166033d8c004e01e8e800e00802acd00941880c4082a83900069085fa080033d005b2c802608000bf476ab0803479a0b8001408024d70056e0800c4f0328002801f488008408006bb0025b08080094518700001080420e1ee4002a758bb8002a08016e500124c803c0820f83000f4c80280804dcf02b25480080802a550101e4812408018df00f894802a708630003c0800065080015107d779001246278c018608010e70112c880aa09e86c004c080a585004d0480060803f7d013170804e1dc82c0002080800f00f790803649f54c000a080045547c4f080200800137058b10803015b470014e6eda8c019a08fcceb000020853e03a4f4000808019db001d54808405255c000a0eef68000608007cf0788ac8002080002f08000a704f3290016080224f0025148012080465d021e28801a082c7f50002d48154,
  0x302fc0028019d7c005a0800dbd001c5080060804bcb0024cc803c08000b555ff8c806ca94c7c0020084249d00008c803a080003d080035505148100900819f2700012080260dec7400524f839000121163f40048081f1a70007d48012055a28001808012b901cd888044043720003404d7a800a46c127000180800b2d007c00810e080146b04e5b4803c081d8bd00075480ba08001f31956f88018bafb18000a0803fcd00066c8030100002923c2ec805408000bf91944c80088c7344006408037c900888c800c9e553c00300809e0b00240c817a080280d034008805408002b33ad34080e408009fd31501880b408125db000210808c080f0790000f880ee08708d100003c836e08b04000600800e57009400812c08077e1002b28803012d44802220e4ac4001053412c002c03d29400820296e8001a0837c0700009480280801ec7025cbc80ea0910b970000308042a0da6c0038,
  0x443f640038120e6c005a01f4c801ce08024a10179ec801219caf8000a080364d00380480480801241006d5c803e0803d2d0051c8804006e2380036080e42b001e2480660800b6f1b804080e00800c0b24bc80809a0800b1b00381c8030083c7d900003c805408011c3000f848026be0f88003a0801c33017a84807208002ab257d6081f40801bbf047ee880d65ce5fc042801aa64006608fafbd000010800408024410020288018059a18002a08050e302616c805002c0fc00400819ee9002124801a066e30002214fb8c004208038b70255d88006080028d3fd7ac80085e2164005a0807aed0005f8800c0800527004e2080640800049080010d8c3b39005a02a4a4000809218c005403798400600802029004ffc81c232984805c4af0ae001e40809c9d00097880840802e5b01d5b0802c3d863800120c2ad1d000004800a74a60000200808d23000440801c4f1718007a,
  0x1923700070080015d023cd080c62596ec000c135dbc001408001fd0f4ed48076028d8800186ef448007808abf410000a88098b3c84800062029ac00b802b2cc007e79815000ea0ea78c009002382c00ce080074501ef80834c080062b07b8e8813a0801b050031e480ba0813297001f0080b408017e90024f880180506a8003c08002a100d51080b208001b106afa480780822e190000b4800808007550fc6bc8004080305b0160a4804808011f500225c8032831730004c03b178005c0807105002ec080600f0e800006040c34003608019990509f880180241e800c4080059f03b370803e11308c00cc060d3c00100800265124134801e9245a000180800cf700123080240800d0f0a9d58817c36c6d0043204eb2c003a082d0110007c880500800727002488806619d9b4006a080051108005ad004039000c0845035000240805a02a5ac0048,
  0x8002ef03d968800e4a99740042041198006c080d39300013080286fb64000145c223800d00800305086bc8802a08011a125f374801a47479000ac08202c1000e8880a8060318025a08aee400dc02702400de458ca001c40806341000f888208080570500118882ee0800427023c4c801809ef6c100000c800e03d060001208029e902d58c800a1c4b98003e08176cb0006c4802a080617900456880300841515000058803a3e89ec00083abb740096080d37b002a2880160800c310158c4802a01e6d800c0039ca8007e08318010001a48134b816140520025cec0008080184d000cf480060e2cb8001e7165e4001e080021d13c490800608073e50052e4801208010f10144e0802e0800cfb018ffc804a0806f5300281081aa0442540162188b28000a04e594001e507108001e10c4dc002008075fb000334801807388c0036,
  0x8016a9004e3c800c08022bd12960c8020025304000a08233b7000588809c080517900ff60801e6c2004000e08006d903f068802e0800d8d2c9c9480240800649007e6c800809a70c001c3affd400120c040800de081b67d0001a4811c0cc26c01b44205f4012e3524800010025c20001e080269f00147c8042081d3270002a0805612c1f400040cef340054080016701905c80388757f4005a0c0320001202095c007008495c10001748074092047f000014806c080a86d001bf4802e080031d013800806e086520d0001b4800a080bed90003f0801ea6d2bc0024034a1c0032c01ef802160800607008dd48154086e4d1000024805616cbc800840812200028080090540fc5083800b2af000ea4661d40082080137b002bc88002d4912c00780806e7700031480061386e800307e870800640801ce1001350800c0800c1102eba88018,
  0x8028bb000d5c820c2d49f400300846f430000bc8006137a28001e08ce36300004c801614a4b0005a0801877101bd4802a03a42800980802923079318804261574c00160809f7d000738804808001fd0800241028819006c08642d3000060802a080038f00e82c802c06a474000c1d5a2400640594fc002a1d58c000021eedd400240804159004b8c80540cab1ed0000048004080008b97521c8054080017b07311c800c09e58c000e080ab0b000698802a11a814004008003ad29001c80ba08003d701e1e08068064e500096139f6c022e2cc0d8026a080078b5a184c812c39074c02e205a7e80066126e5c003408002d7005f7c80200803a3101d5048088b893a400120a1eb000560405ac007e08001df58c43880220808c9f006204804ed58ef8003008001af0b60588078081d873001338800c08003b9026dc0803008000c708001c9035ca100480890b770000908006,
  0x73380002408010790c4638802c080006b17f32080480800a3900cdf08004d21e48000e098644001608000b508001e701a40100500801dc5000be0809a0804de100090c804a045e08002e2bfa04002c1190ec000a0801fa50007508072081d7cb000354809608000e30270c080662fc73c00aa0800b93ac7b6080d60feb4400c035cfdc0258080065300fb7c82d008001c1080025701460500660912780050080c037000548801e07726400480318a4000a1d089800d8080018d114108800e1a4a04004e08017a5035f5080121256ec0054081000100533c80302bddbc004608000a7042df880f60382bc000e25f630003c080042501fd4880c0080002f1d2ef880460800f0d047b74806c08042b5000684802001ca2c000616c6280030085d9b9000218801e0800841014e94800c1aa6940016080083f1d3bc880140800ec3013a00802e027dd402188b5b24040c,
  0x800293a7cc04800e23be10000a080afcf008d24801e92f0a00054a6a5c8006808001cdc51308809c09ab100024171ea8000608001fd04ef34801c098d9c001402995c00187732dc003a0817a590027d881040803cf1001f908048080413f0064c0800c453ea800220a815c02c008004e1834c0480662756f800101af65803c8080e4cd000a48807e91690400220800191294eb8804a0817333000124806a3e2140000e0801ad500232c801ea50008000606c8d400520813bc10018d880860ba653b000004801c080086904bd44803208098f5000350805208002e700659480120801945064f0880bc0444d0000c4aab6800340c4f500018862020000208016af001694801e0804be500046080d008011051fecc0819a081725b0007ac82ac2d81dc015c27a0c4033c74d3d400420802287002e00800a080026b8fe85480308dc6cc0006,
  0x8006476043c880065cc304002008bc54006408004b12f100c80681e4b2c001e019c480024080016114992081d808002f908003fd01995100c60800a6301548c8026080189b00db68809c0800b9b0018a0801201f084003c54d234002a79ac30005e086ae9500008485e8080244d018984805a080d577004fb0809004e99000c20800a493bf1a48022081198d0005588026080694f002e04803408113390009b4804409793c0048080b69b00013c80480820c2f00016c803008072190055fc801608002a1c319e0803c0369d8005408002ef01a1c080861343740024081173b000a1c80166b904000961933a40002080094f007b50800c1fc1c8002450b6d000a8dc2fe0001e08281c00c40a645f900000c807408007ed00530c812c08002e705f4c4828001fc5c0282530d78021808080bd0013788066055a3c002816a2ec00d2080060d0c2268806c08010870552f080a2,
  0x3017402960be1c0042a0802f6f008a9c8060087f543000084805008000c501a41c804c0269940068082ee250003ec80a8080119b00c11c801015083400ba0800ceb006840807e0d0d0400141acd2c00226c5238005628f744004808e272900002c807e0894a000a61e0abc00262d4bb80010210378006e173efc0006d14d0000060803095000ab48004080441704f1f480260810f33001c60807008000c708000e914ae41003608000970c243c82b20801297001e3080507b12b0003c080038f0657c88060b88c98008208030cb00485484020800a7b046b90801808019510149a0800899529000e808011ef00450080260800d0311d994803008002f90172dc8028250b84006e080042d00b5188046080038f005fdc800e033580004e08270bb00092c80a8036c2c002a081d60b0002c0802a06215c003c0449cc004208f57000305c35900004,
  0x81d3c300009c8002297940003c44a53801180804bbb0160c880ce080020b0a335482da08043330008e8807808070c700070880fc08000ad057f6080200800b8d00e0e080067e4d8400120807633001a30801e062bcc00100805fc50019448036b71818000e08007f709b7ac804602e08000620a1c1e100001480700800d4f01da5481b80ba521d0000048160122c0400180a88ba700000c804a0800a8b00a628804e2784a401240818d5b000264827e01ab5800c0080079d032eb880880805cf9002c58806626c2bc000c0801b4f003a148042035a30000e0c7e3c7000004802a6a3ea0004c0801f851432c880260800c0700f274801012996c008a08181ab0016688006080028188bec48002081234d0011a880b4022c90007808449870000a08048085f4e5000070806408cc26b00001880a2080058122c614800808040b70550c4803022694c005808004ff1636148038080059304043c804c0594840078,
  0x80871d001388800c08038050061a08012aeeaac00120806e75000b78800a02e344000e3265a8004808017b913e1e8800a08009a9012834823408026590016d480b6d7023000129ed544000608062fb000680800404690800360803091010c14804288ad7800723f353400c608ad6800120801a05004404808c0d539400240800a6f0047848010761b14053c2081a4002a083728007e080d59700187c806a080100f11545880380273f8002220a2dc0068047fbc000a02e8c0003608164e90028a480621ea730024423b5180086073bc4013c07920c00028acb00003403e928004a08885c002e0809a1b0001c8803002a7c8012e05c2dc000a0608b80054281370006e086f91300019c801058842c01762a3e0800a208000830db754802208000d308002690264c101080801ec10a37d08036,
  0x299e9c004e0896ae7000088801008048e5023da8803008001d300d218800609786c000208001cd080029302b4a90072090044d00001c8100080003b08001991cb72d02a20cd630006023357002ca1ec1b4036a0add48001408021a1041fc0801810002410159d0801608007134a4ef480261ba448000a08022b7000eac80120800115010c2080360800c5b64685480069096d8006c08001eb032fd08042080033501b624804a082b6630007e8802808023a70ed708800c08006bb0da4308014080373f000668807676b654002c0849bad0000ac8006101df800184ba318002a03dd14004201a9f00004027d3800189d37e8002c0802285003d00825e0454e400e80804e370003fc8068022f1c001802f20c007c01ff5c05a244a668002e084b5090001a4801808003d708005a700635500ae080007f10e570800c080f02b0009d8806e08000c584d0b4801c59af54005408991c30000848062,
  0x8005bfd029408006080042d00526c807c08545770000848072080191500730880360a578c00260801073233020806c0237b800540800a130a33608280080136d01bae0800c0cb80800240808153000b4080b614888c008a19c6c001ae08027730007448386116f7801ead7d0e400660803d73039d3880120800565019e8480060802acd00f2b88006069f0c0018080f21d0015fc8014080227300839c802208002e70109e08008080040f01ecd0801c51724800740fe7500004034f38001e81471c0002084cb830000c8800c19b790002a084a1830003a480540a56d40046080013727bb08800e0382b4006aaf0db80032085048f00002c82fe0e662802d8080ae230004288138082063500008880a00800fd316d8f8813a0c9eac3000004805e0800185080082100c1c9001e12846c00de679830000608008dbd167e48096080007146f848806e0800175034b34800c0800ffb523bc48030,
  0x8006791b45f481bcad060c00f608028490020f8805a0df73c0084080ede3004c948154028c2c007808188830000fc801208004e101383080c2080394d00b26c80ba0e3e1803be01c2e4008cc28444001608000bf08004690215e900369b499c00140801147007b9480467318c800620c79d73000004800a080158303900080061243bc00320e76b0002e11d5ac0008813d34005a08036530517d080420800185080026900b56500ae08021f1001910801008009eb071c70802a08089b900f12c800e08000e314e40080a6168924003c080092501db8c835408bd3fb000054803e057398003c76e9a00078d9d09001aa59888c03b808b51ab00008480660817fdd0002a0801e080037716002c800e100011b076d7880040801f9704af40801a0d349c004c01b66c009011eb8400060800611253128800e0808e9100fff4809615cf80003408000c508001251e5989001415c4300018,
  0x86a627000048805c0800e3b003310803c08001a5008ab8801c0807663000360801e0806fe90003b480142ce9fc006c5b886c00f40aad2402d608001e719f410828e080465d01b65480900911dc000e080101f0065c880240339100036433ccc002a047e90003c08009a904b9f8801c8b0f80002618b2e4003650f0a800060f90c4000411af840026080003504b63880525ae1cc0032080a9d9000160806a029cac01760812faf000920802826487000060801ca5017cdc801208028bb00e76080423678cc01aa0803c3500f7f882d8263c38026204c8b400ce080357d004238800a080112704df7c801a15e870002a08077f9003b84802e08001b755e8408006080683f02007c80d208012fd291c308018080235303ace0801808038e3007470801a088313b000094809a08005c9006fa880027c717c00302d7b6400240800397014504801008303af0000548038,
  0x801537001b8c802808000e3016d348060080166f09a704804e08248b9000d688054082647d000060801408021b30061e8801008000c50376988014080a2c5000b30802a080cc9100051480180804783020eac801206da78000a0803a4b015f9c80ce253d3800600630b8002e02fae400c6503cd001ec08acc55000078803e080136910816c800a080b7ef0003d88264082388d000180822408809f50000f881f0044d78002cc23b00002413a4b8006608235f700006480ea047918002814c3b80014080254f003860803a0807e0500e1fc80020800035097408c0041178a0007a0800db702696c8090080187104a42c82860800a6700b400805a08000650dd9dc800806aa740004080072700593480ce0836ca70003f8803c01e26000460845f370003e48078080319f003ce480322370400172081b74b00048c816e0802f0900588080300802047007320800203362c0076080972500909080320828dad00032c8082,
  0x20c080024a34f90003408000a7080059501795900361baf7400120801e4f000e288012080063d1730f4807803a8cc0012bafa20000e058e7c001e08016eb003e68811448122000340805a5b000708804e0977f8300000c8018080060d650cc4806208051790003e8803a08034ff000504813a083afc300008080e2066894000c6797c403f007959c01c4243b8c002a083ef2d000038802e08009e3004cec801808a2719000054800c83820c0006082af5b00025880840800b23002af08026436a0c0052080285100bc4080ec01c37800820801c2d0dd2748054440ed40038193e4c00520800551053c288014080bdeb00028080341a08c800740804a1d000470802a01defc00344f4d8400380804799005344805ab3c8f002fa23f30c02ca37b75800100d5c780012080421f002de48296080010f12c4d8801c1921e00054080a02100dd288002,
  0x8061e10015848086618458002e08001a3338f7c800e0c47e000065f0e54001808019cf038894802454e614002e080142f0ea4808014522338001c248d6000388ecff0000c0800c0b00eb78819004fa880086028c8400ae0932e35000010812c149d2802aa22581c02dc08091c9000da48024c4aeec0056141b68001c0b5c80002a0816c4500063c801806012c0018080089b008bbc801a081a55b00059880ea0813bbf00055c808a01abd000300800347080037100c19100f40804a0f002e38803c0623100066080069d1399d4803202a74000100ba360000e39fc7c0036084db8002e0bd66c00380802911008264808e03ebb0000240d7dc008a0802db502c75880c039df48020408018eb0cbed0857608005db077adc8046080c59f0001988018294228002a08979e500006c800e0800239015c58808808000ad3344b88008,
  0x8009856aa7fc80cc13cdac03245d76bc04e2073a1800903bab38001c08004fd01ea50803c0730c80020a84b28005207d1fc00320800acf002630801c0800d01053e3880380861ac30000b8806410f740001a08199af0002ec8018080058104fc3c802a080038b1ebe28800408016d91d65808024529068001808005f31f03f8801a08010510088f48022080bfb90019b0800e08070c70009d48052177c30000832ac4000340800cc700afc8802053a418003c17f860001e12a1540010080040f04dc3480020800b990922c08022300b64000608000d3949cb0801808006230039c08060080006504fb00812c04210802c6a49fd400040754ec00bc0800095080037101d825003406f9e401b60802443006048835a080003d08002b30714e500ae0800abd03d0c880a408007090f6230800406db1800080819df90005788004080002f058b30800801c9c0001c0a36380012,
  0x62fac4006c0b01bc016c1e49bc0132080013903d680803c08007794ab66880181b310800241fe870006e02559400280800dc701953c804a08014b70a89b080d0ae645000c008037df000f3081b614ced400380800e9515e9fc803408004e140f614803e08018d7060490806c0c14080004b319f0006208021e50056fc8006080768b007b40804234bd3c001208017c9001198803a0802cb7000744805a08011690863d08096084191d0004ec83023d1440033613967c00580830a630001a48002080fa9d0003e0800c019fd8003c081813d0000b08010080157f00eb5081bc02575800120f5ae4000808012b30054c4800c0853ff5000094800c080050b03c214806a08003fd1d2a4080aa0803491040de480c008001c9080055d0084ed004608003d700f2a0804408056ad00b8d880180cfcb80030109658003a0801147020f1c80185c421c00300481bc005a1591500012,
  0xf2688004408003a91f1170807c8cf6e80060dc3098002c08000c7016fa080e208c317300003c802c0a66ac00d60801a2d003f78811c080034798fc20800a081b2f3000f0c80200368ec001c53bb6c00380abb2c00d6084048006208014d5032adc80cc1588ac00225b9038002a08002dd008124800e08525410000b8804008044f901bfd880ae08003df09a644800827c694003a0829159000dc880180803c5b0021d88002080909b00082c812a080393d03d5008218048f5004f8023aa0001ea3a1740016080163d2b10588048080229f002ad880603c3408002a08008e1a5afbc801e1ff8780060080f01f003d08802c019d80003408024dd0011888008080826f002ac8801608001eb0082ec80060800373008d90805008010850151d08034093adb9000018808008027a707b638805807ab080048080018d00f9d88036080011b4fa8d4800e08000a7024d0080220819f5b000bc48014,
  0x20db4012609700800080b645800120800f0d002e7c806408007511aa3248012082818005c08000c108001b70150e10192080637d007a7480ac0802eb7034e3c80c21725200004030a08000c080236b0024c0809008000df0232e080cc080020b02a2e883ae080029300e43c802c09a58c000c806024001608043a50007b0801e041a0c0048080477102b7f4815c081b65500087c80e64ca9c0005a080045500ed2c80760efa60000e449e94004008004b1080094f002f65000e08106c70043188012084760b00008c800a0802a73004290804e454254000e1d43980016a647b40038047c5c009a0802dc5001548800e70e9c400b4b0ee94004808243cd00053c8076080380b000408803e0807121007544807808000df019a14801608000f108000fb01ff5100240802c17008aa880740800c6101b6a0805e080389901d60480d20801e4d047a00826c080035b25d94883f42538c0002608032350037f4805e,
  0x8005119b85f084a4085bebf000198802a6cc7ec003801c37c002a080a7ed0074508006081f7b7000bd48042154f4000424d5c240012080249b001d78800cb491000034833a1800383516b8000c0802dc7016850801206d5dc006a3816a800c803d58800ae76fc94006a0816a81000f18801e08002830ac82480327aa218014a28c5dc001e1b13a8001808001fd74d6f88052080538f005d8480120804c5500add080f608001c908004fd01374d000e21f4b800482b93280034aae770001e100d34004407696c004e080223101e7f0800a0809751003f54801a18aeb800ba08001190800611016f1d00a84aea8c00d2080004908001c9042f2100729019fc03000800eb1014014801848b39c003c03e5b400725167d00096080139d001f648082080cedd000240800608006832bf554802408001eb08004eb00846d0068080125f0015448046081c300006,
  0x800a6f002acc80f2080013305653082bc029b68043808034af01b0d88122c4630c001c1201bc0014090713b00004480282e284c00120801b5500465080540819f4f001038800608001f700d0d4800808044450088dc80160800bb90868808020080092b0052c08006080160700113c807e080062300d5f8803008019fd0026d88058a538b80050080023900908880540c7de0004e654ebc004252b440003608018d1000cc4804808004a303de5c803c9db7c40022b29ea800180dc188007e08140db000264802a0819bfb002148818e0800b5757478c846e0a60d000de9fd84c00d6080032905b5d882841a026000300800fe900514080300811bf10003a0804c080028d164da88024080148d001680801808003351710f0806c475e18001e02d8dc000204cee8000601dca4001201f438000a0495cc003c8d0e34006608003d70cff3081260807e9d00900c805a,
  0x803768001e0390d400120802063001288802a08363d300014c801c1fb4740020087ffd300001c803008469730000ac801c5241e40008080012502401480600801a7d001ea48010080138706bc4c80fc0806c55002d9c80c8082d3b30000a4804808006fb00b434801c08052db013b9c80060800b2900178880025cfabc001e08040b7002828801201f1ec00340e18340036080015b08009ad00ae9101643e0af804f608024a10059c4802008012b500e8848066a088300006033f7c00de107e8800c40800053080015d540001000e08015c5008b04808a050230005808014330b4360804a080dc9f00732480a2080115911421880580800065027ac8802408000c70becb0801452ef88003408003cb4d3640802008020270009808030080007f0ae92080580801c130274b0805a7d2194003642ae9000240806f2f00ad28807e09aee4002c080260500124480280800883027594805624d8b8002e080195b000ce48084,
  0x8049450285a88032042c4400220dd610003608000c71327748030080044900830480120840d59000540801e0811357003654804208000d33cf60080b4081b3a1000ee880260800c771ca7948046080828500024081140917c730000188054268410008a3a04940068c9f26c00220567d8002025b188001e0266ec005a9b1f6805fe19f2fc0008898964003c0800fa10dfd5c80a808009ad516f448070080027789805c802a789ed0000808043270005808066053cd400ba08021e900e740809423ddc800380800dff006e188012527e54004e080116f005398801c08000e3080078d0105f1002c0801105068018804c051240007a08023ef03382480525b831800840290a0007208d58f3000024802ad457880012080228700302480848c571c0036080079d1614f080c6080360700081c810a0800a3d0784d08598080030503c780813e0817113002bec801e0801d890009188038,
  0x8001f71bd2788006080003520565c80780a2c9c003008005ad00d28480060801d5d00312080120ef0f400260ce59000480801b310008e08078080259d0107b081b6060784064c08259c00020806485003838805404ea4000100edf60002408002592154a8804e08095050040d48096080009d259dd0802a0afdac00361400d00008080872b005840805a3b5cb4007083549400d808001c1282bac804808017e9018b7c80240800dff018d5c800603904800140262100028026be0000808080c9004570801eb6c9bc0006a30bb80024080b8c700068080887b84f000260806b5f00031c8054cf45c40118033ce400b414694c018e080074501fb0882640802a25073c0083000804025008200801e081710d000eec801208012af13b9208004080032b038e6880081780b8004808029050b3d2880e40344900120291970002e080109d0b05d4801e,
  0x1209e4024201fd7800600681080040244998007a0802ab902542c804008030370031148012045a50005a0801625002ff4801252861800660801bf700098480a806d344002a0804969000738805a29dcfc00380802c3500a39c8126099c3802504be41801ac080079d011660800c01ea48006031b39800460838ec001e460c80002c0351f80108193108000408001af304050801208054130130ec806c08169330012548024255a8c020c080089b0219a4801890082401b0080548f00277c80100e8e54004e080332f000af8801808a77e300001883d4080138100335081206808d00186080a37900bcfc801c14cebc000608006a3004e0080140842f7d0000e88040080004f08000d31ea8d9002a2f4aa400081a306c0022080a6910010b0801e075cfc003e2ad1d8003002508800880340c8002a17bb3c0036,
  0x79b1e0003e0825efb0000a4803a08051350163b080f8212c80003aaf641c00560800059080009705446100361ebf6c04c8080004f08001bb0718e500780813b8f0000d48366080f583000268801c08307f1000690802a080153d00285c805601bef00034080085900e7188090639378001e08001af01c1f4809c08002d702f814803215379000180b0aa0006a0800089080060d0308f5000c080eab900015c80247231bc0090080016713e3848002727cb800640320400014054dd8000608052eb00042480400ecf94012608009e30050408006086a417000024810e0800869808c38808c0800d0f00388081ae0821d0f0013a4806c02039400380802353002f2c805208053fb007b488138019e18006e025dcc00ba50297803d84b21080060083e2c700006880182b3208002e0821c83000dec804808014990138e4802a0a3ba8017008bbb530000288016196344000608001c9027480802a,
  0x92e9e300003480d0080006d0800241112ca500120801ee30b14f880b619f3fc00526e75e800060861cc002c0800c9d9714c4814a96f700024c08000d308006d301ed4900722a181c00d60817c030003d88006ac032c000608000bf2c22c0800c284778009c243ff000920802eeb0091e4802408003d146459c800a39a7100002087704100010c80100807c1b001e248072080b501000be8802008155f500041880040a48e0003e080025100f6f480520800fad00d68081ca08386db00008c8304034eb402ea080244100485080180809af30021a0805208d1d40126080015102c37081880d84a0002a50609c000603e3800046084d4cd0001d4800615c258009e080031d0098b4800a08009f70047588008080062b00d95880040800a75004f80800e132d0400900350a400280804091000b4c800c9e856c000608144730022b080b60815745002d1c80525bbb40000e09752d900001c8022,
  0x8043e1000930800e17df8c004608023530011b88084080127306b0a080180802c6902bcb0804808032d10036608096080575f022254804a0800bb905d5e0802219212c0024103f8c0006080363b0008e880a202ac84005c081df9900011c807c089d84015e080150504659881621af68c008801c92c008608015830201b881ce081e5bf0002d482160804645001c3080342208a800c05083c8001208000c10bf004801e02c358000c0809575001e90801a036f7c0070083db970001a4804a2308580022080050b0047ac80ae080108750e1e880320800b93003b5c80f62867a80054080c29f0002b080460805e5700bf1c807a0bd850009a08b64400fc08004b10eaeac81520f13c0019008010bb00a3e0811a08012b500119480020800233011528808e5fdfb4004a01bda800d8080101f2a95788150080cf650002a880825d49a4003282780000b82bbed00062,
  0x8003b3080082900429100a80803dab004da0800c080064700c198800e0997d0d00001c801e0801345017d70802e1b02c400780800611086d6c80960801d210019c88134099f50001e32ff440040074bec002441bddc005a082be650003188054084d8b1000270807a0807a5f00c97482b808003c73faf3480ae08f643d000010809c9af678002808016eb032d48800c08009a900705080120802e25000b04803608001eb363b4080307621200006080ad650012e480480801591013254800208026b30028c080160802173088cec800608003970055c8808c0316f0000c08013df008498801e09322c004c868be40180084d68700017480422b1b80001a0492440238083013700009c806e08003df434600800a08036cd02c7b4808a034e1800842000003a80b7080bc1169f8030401a37000b00800e6b00679080423f529c000a0db0480036023fc4005c080b729005104808409e02c002e,
  0x805df101e474818e08012df00404884d808024a10627d880740e17000004020c5800920800d03003e2c81540a8d1400260800e710198e0804e080085f07001c800404128c00241dbd3400140801241005d5c802209f8d8b00001880b0080704f00066880dc0800eef02be30807a09d57400120800af3146248803a0811a1d00042c8066080dcb5001ab880840eddb00014080004703a5f880ee080d951000744800e08012b30104b0802408000df02d84883b805779801740800281072b7080080334c0007e2f02340048080555b0009c480120326f000281047c00018087990007e08000c70f7e0c80b61a5928035208005fb0088a480260c7ac8002a32cd6400220df560008008296110009a0801c062a48000c19b930008006f6d0003608c522700004480b41e271c00c6080041908004c7008951031208038b700556c8006080058f155140804008000950ec9408048,
  0x80980900bd2080060800b29003fdc80be080110b00fe58804e08000e30a70ac820a08023f306244883f638c52c02ee01e36000481d10f0002c0804bad02b4c8801e3697f400601b263c001e057bc0003c177848001608870400300809f91000384802608018491921f080040800cb3012e2880147cc84000b469117800480801af30211e880366584cc00160536100008084fe0000c0deaa8000a0303cc00540800e8f01056c801a289df800a00704b8015608045050005ac821e08bfd002ec080177b059508825a0b51a4006a03255000020801ec70070c4801e080425b010150803ac077f4000801c2a400b4080302300d8948042080095557d2e0804207eacc001e0800ec34867a0802808000bf0cbbb0800c2bcea800384db2b8005208003370d8a2c802c08000a3038e5480220804fb7001398802408339530005408006,
  0x8126490000f0807808006d3002ee082300803055000500822e081295b00019c80240812fb3000194805a01c438007c0800053080010d047491006608000a308000a703ba250078080151718e55c804e08048a1004068800e01db4c000a08a5f1300001880607d560800020801163007bac80040802a1d000c848108080e5250001ec8002b08f880076080351d0023f4802a0801c99000e88800c08a1b25000030802a08025e1000cb48026040610001c0800e9501759881b0080019102a8b8803e01b034050a0801d7b002498802e0afe9c0008080735700037c8090080760300119c812a2dd45800140804d27010ea0803c08000c1089be880b4a10cc0005817f670001e0800059080009d4436ad002a08025970e4c0080180800b510dee10804adc3184000a080570b01144880020498f400520802be7001f80801a426154013c62e0a4005402241c001a0c92d800300800d85001e588012128824000a0808c39007da08080,
  0x8e965700001080c60808c47000a84807e0804b430039e880060c26d4003c084106f0001248028080b71d0045e4801a08fc00007613f74c000c08111bf000b04800e0855c45000160807209049c008e08004b16fcde081162d229400281b3f0c005094d1740016090ee8000c6dd28000020805e390061dc803c14f40400a8d88c24013809fd4c016c0dcaf4021e0803c65003bb083240827a5500051880102be1980026080010f3f79848042080016f00ddd8800401d730002a08005513528fc805a080045d0d4c88806e0800313579004800a45bd48005a083004f00012c802054601c0120577f4c003608116ab00030880640800df31e0570807e0800925001fa4802a180000b1a19c080060abf6c007201eb10003cc16de800785cfdd8002608507fb0002448090034ccc01140aeed40004080010d085bcc801e0800a1f0a87b08060,
  0x10e6fc001a0800cbb013da880041a7240004208004930775ec800c0817f210016d4807408026ad00644c802e0803b5f061320802c03d7780084080467f001b808004080abfd0042d8801208001150446ac807e083118005c098da000644df6e800b6ca2e24031c0801c4f033f2485c408070c7000ffc801402af2c0040084719100006c802a081c05d001770804a2393a400060e37b0001e02838400401dd89400366184080002024b6c001c0803a1f000e0480320811d4f0012688016080044f00468c813e01b1e000180a1fd0001a13d1c4002208000bf8ea38880120800409007b0c802c46552400120802cb30048c88024051ad000220dcefc007a083f4ed0002c8808a09e73401380804b0d003cbc8364070f14009c080006504ebdc819e1c33680026100017f077c548072502178002801bd0800a408001b102b3708060,
  0x809f7300025880b408027e30358e080023ce85401ea05c358006274476c0324082135b000d6c83a6080253d0317d08024083228d000498805a2574b40014d55194002e1f4af000080801a87000d60808206b3c4000608049e1002f7080140801ae3000bd88030087b72b00009880100800bc3001fc88036080034703c714803819426c0046080008b07d4c0801a05a96400040800a1f00ff54805032bed4001608009fd1142e8801408012b5001270800408039bf007cf880240802e9d08b740802608027ef0008ec801e080048187986880480800df306911880700800de70098e8806c8c8a700054080026b0625f880561cb2a4016c080006d08000c50617350056c3b798000408057b5001530800e08066f5006044808808045550326dc80c622000800ce65cb0400660d0070028e645ecc036a080010108001f7010c81000610619400080807b3700209c800a08006bb003330802002b090000a,
  0x511b001345dd56800ee212c0400720809a8b0006488038080d727002d08802808140800244d31c000140801d9900b758801208b623100001c82260801b2300bc8880840b8fe00074080008b01d308801e08003d1006eb4800a08000c505abb88020080011901b4a88048082490b0005d880100807ced0106088032080591b0247848018131c24005e081e6370006a880fc0800b6500d4d08084091377900004880f6080425b0005ac82fa49e91801b0023b38000208007e104868c801e099a18003c0800d6900e530803038a6500012079fcc00480800313009e14802a08004bd104c688036092678700001c802203a3c8004e034314002c0807b3b001de4804208003a922772081ba0809e6f0024fc80921496d80010080037301bee880628cebec001208001b7063380805e107ab40014031f5400120ad681b000008811827edd8008c02c4d0006c08294bf0004888028,
  0x2e870002e35ec5c003c08262bb0008dc8006080155f02f730801808015d70ba6c0800208000fb06fcac8078080033501aaa480129f9ed8014a039f740064080060700e96480cc8b3dac003208024050086508168088036f00008082e00c84c002be083d1f9000294805408009eb1de2fc801a0800b230276c88016080036d08d2f48002075dd800065d4abc0016080a64b0015008048658350006e084a17100021480062da4d8001c0853deb0000308024080092b09feb8806c08002bd080071f00a3510062090488100001480784cf66c002808000bf08002e701abbd021e09fc04f0000108010031cb002122b5cec015408004930247748048080006b08000d3028a65003e080b8550021b8800a0d5d44000c09e88c00620811dad0001488070080e54b002c588080080bc030006988024562d60001e0802f7d02a344806a08005cb35cdf080262639d4005208008530076e08056080008908004e103820d03000804f490018048022,
  0x80007f080022d01d55d0006259530000808a6b95000040805816f8f0006208000a708003590cec9d00240af37c0024b08d6c00a013bc6c00300800c911a62a4802a1be83803740aeb6002b85b9c300052059c1c001e08175e1001e30803c139e1800080800fa300e588801609ce92300000c8030080065500b1e4800e1fb3e000d608013ed000c0c814608333bb000068805809b2df1000018805a0a5abc001a0804847002a708034080006d02e5188072080416500de3c807428000056d8224c082b3cbf8000c01b9c0000808012d111e090800408002230800305019b49000e082e25900043c806a020028004a08014d5006db480289a7064005c08000b309c73483880800d8102279480f80803605005b8481c001dc7c031a080f5470009e8804e089bcc002a0829c0f0006c8801008090af00dcc8812608006d3025254802608514c1000040802402b4680024080cf190005b08022080091d3b475c800e,
  0x9f5e590000088016135a8c0008080260500f18480127923b8004024d4b80008080469d0036f8802a0947fc00582fbc44004208000e3010e9080561a70740096080007108004ff0402c9000608001df080023901282d008e080f5030036f08006080003b0578f48002080028d19e2e080220804d6b00a25480ce6000002c70858c0340ebc68007a0800679cc69ac84c008000ad080010d03d1950054b23c2c001408016f90279c4800a0bfdc0001402b0b8007c0801a0507ffe080022fa6d4001e08010911014e0803a65f67c00b68f2f000054080070910b9c8814e080497301929c833e08b640007c0f178800260800e6b008ffc800c14957c001c0385a4000e0801fe702ab30802e13df94001e082ee07000078812008012fd00b3e882ea01b2fc00180d5c1c006607f1480130080069d002ec8800e08383050001ac805e08003551d62b080380803dc1008bc080ea0804e2b0003748088,
  0x4a06c0006024aa8000ac0684c007808047cb003a2c80060801247022428800e08776ad0000348040080a53500023480420800469080078d00457900060800b2909a5fc80380811ae5003994802a080141b045a58803c08015490cce8080120801b3b0d61b4802a6415a8000c080114500ea50806a0803c1700fdd4805c08002392c58a4804c0a3f33500000c81820802cff0061d8873608011052f6a84803e08030670012a080a00a7e2000022b5d9400b408233210002a480047a77ec004208004b100d0c88080273098000a080010108001a5013765001a0267e0004c08000e508001af04e07900240801d87004380802c08000fb033028800615546400120806c83012d78800405565000069effdc0066352b180032bf4b54004808765a1000044800a0800f2900123080120800463193854807a0227c800c43f3570010a02360c027001dd64058652a55000e408020ed0016f8800c0800139080016f0181b10014,
  0x8016bd03d0a48014080e53f000154802a0813d8300177880280801505006af8803e0800bc301d3a4809008008e10050e480d8080dfab004174818408012790012cc805a081428b002bb08044080048b012f9881ba0801a3f000dec80ce08009fd0416c880060800d85007dcc8004128064002a76cd70001820acc0005a2196b400bc080058f02db74829401fbac022e1ce670000a080021d1708a48050281644001c0802441052bcc8066080079f178c9880080801cf903b3d880dc0769b00024022488001e0bd5ac0042080011905f028800c3f67b0002a01c1dc009608006f70cd830821c11e9f80026208e44001e081ee5700013080c408001eb080038b0100c90002083143f0001048016069fd8000608007b50a11b4805001be5c0004080341b0007a48024a79dfc0014134b3c004c0800a490016d4831e0b5f8002180836f37000310804c08021490146888060080156502fd78807a,
  0x76a24c0112080009d64d6708020cf62b000220545ac0066065f4000a20800269080026b0206c5032a0800eb9008c588012080259f00065482e836fc9c00080856af700025480c6210598000c2e0d000070bad86001940339e8003c0800bb7210b80800a0825345000e3480560ca840000608009a9aeecb4806c0804c610009bc802808007bb005574801a02b9d8002e0800151011f1c80a40800191080033500e8fd01200803c5b0064348024025c1c001608007cf0ee2008068080349d0015d0802808076850067e080140800acf10d34880a808c6d8002e0802a97012a2c8018080f0f1001adc801a18b7c8000602b54400120878d800100800095080013d172f09001401edd001a4c1b8c8028608020b10e7684806e081bd1b00110080100800043961860c05c5070e800660800565018adc80280809aeb00138c8024,
]

theorem S0 : RSFrame.seg 52065005000000 52065005998046 0x410400000110500114000114100000414410014410104104000000110004010004105041504014451404555454454515055555444151551451551545545541450554550514415555551055551550555515550451455155554450545451415451515555551451555454455550515511555555455515555455450451551155451551411555551455554441155555410515515415545455551455554551051451455555511555455455055550450551541055555555551551551555555551455551551555555455555455454550555555555451455411551551445555450555455155545451511451555545551555551551455451515555455455551455455554551551455551455555545411451455551555451555555551555515551555550551455551455555515555555451555555555455554555555555455555555551555555555551455555555551555555555555551555555555555555555555555555554555555455555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065004991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065005000000 52065006000000 52065005998046 0x410400000110500114000114100000414410014410104104000000110004010004105041504014451404555454454515055555444151551451551545545541450554550514415555551055551550555515550451455155554450545451415451515555551451555454455550515511555555455515555455450451551155451551411555551455554441155555410515515415545455551455554551051451455555511555455455055550450551541055555555551551551555555551455551551555555455555455454550555555555451455411551551445555450555455155545451511451555545551555551551455451515555455455551455455554551551455551455555545411451455551555451555555551555515551555550551455551455555515555555451555555555455554555555555455555555551555555555551455555555551555555555555551555555555555555555555555555554555555455555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065005 * 1000000 ≤ n → n < 52065006 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065005000000 52065004991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065005 <= b) (hhi : b < 52065006) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065005 52065006 RSData.cov b hb hlo hhi
