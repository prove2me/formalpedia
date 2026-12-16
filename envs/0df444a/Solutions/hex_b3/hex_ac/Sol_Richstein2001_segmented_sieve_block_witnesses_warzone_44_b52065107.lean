-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065107
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:16.723738+00:00
-- url     : https://prove2.me/submissions/4bdef5b6-f9a6-4248-859a-571570d914c2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065107. Every even n in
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
  0x830e4100023c80f408a37570000248060156c5400200803d7300445c802808fbebd00003c8002082154b000070801c08002a53a7c58802a4c92840012402540003055ff2000200801307169360800c08b5961000058801e0db974002a08000431aacb880a80a1c08001e080069d0523248028080093500212487ec08017231fd93480120406e00038080263f000f10801c0c3b280002080894d00ac64805a0800c610700c080246e3048000c082b7930002608024341678002e080055103f63c801a0325280004080006714e6808074a7d0c800ca0800a9911bb54801e03f0a800260802e7902aa6c800411afcc009608083ed000678803c09d950006802cf00002208091270005c48008080267b000d0c800a9afa88002c855a4000103dd2e0000e0b90b210000048012080224f012620801e029f9c004c4ebfdc005008002871dbfe4802a080458f02aff89550,
  0x64b74010803c9d4002e08015410032b8800e083203b0009a48006241eb0003a0802d6100347480de151740001401a638000a080023b080030503b515009e080025f013a78803a08000532e6fbc840e080006513db68830803a29800b80728e800ea08000c5080024b0682450032019c00001604b624003608380d50000d88006080cc9b002c7c801a459818001c21d53000540801d990083e8801a08066b9007e74801e0805281029548800407cd10005007a3300012080029500a924805a08000c7424258801e0876c9f00010480360209500006080775d0053848018083703d000274802e0242e8002611b16c004602dcc000200820429000a00804802f750001608b82f100009c801a080092309ca90810c08000e50800287034ae901c40802f2702ebd083520800a81a0dfac804a080020906c20880ea08001af00892481380800c7706fa54807c080c3d10004448030082f4bb0000e4800c028e54002c,
  0x85f3a0002408004eb018f98809a08018e5000a448006080052724e448805a02f214003201da8005f4582908011a0800a63004a7480780c93c4011a0938c0003c08021b50019a8801c190230003008000970233d08018021f000030080351d006ea0801208067bd0011c4800e0b67a000161c986c00782ca08401220c5500007e0805cd702650c800a180000d288390803c08272570009d88002021814003c1ae664001c080097115a98c8050069adc0016080a9c1005ce880426f3e9400240800ae701e2ac81700800b150073ac837208013670091188102080c1730070cc801c08001c10800647013c2d001e080130d154b90803e06c914000a2cb7a00048054f30000e0228dc002808000653ea90c803e08037750004d8805208002f9bfd9cc809801b11c00280800b47004dc4809c120ffc004aa37d68005e02999401680ef94c0074,
  0x4e7f100082080328d009fe48066aa16c001aa04635c053008003d71cbc74800c0307dc000c12e8c4004808025d9000b84807e08596e9000050800cdb0d780010080003d0793c8802c2e6540004208000b308002a50e647d011a08050830003e880660c278c000a020778003c15f6f0001e822c540006080061f022ea8807e080089b01d6c480120805bfd0004988002c7fc9c0042080215b00d340801208007f7001f6c8018024844003a08000c5ab33a8806c080035f85e42080180800a630058508020085a30015a080586d004b3c827608000e30e6730802a072da400961cea50025a03a39401c006efac01165c611000220a4f9400300800b9b01659c8008084d2490001cc80220803b59019128800608033a304610480360803b9f011340802661e32c000c0803fd30556948004080188f06e5a480140808ebd00140c80c00800329016c248034035eec0092,
  0x8024050054f0808408011e70018a880380800f532d5708801803cb48004011ab88005017c5a8029a33dbf4013e0251780010047328003c08000c50800293012ba1023c33b6480252051104005a080065b1176b08042080102b0881bc801c0801247026cf4802a08000f179e78080480816efd0003f0806e0d3abc00640806f9d0058ec80300800a9701110c800c080276b0580148008a14dac00363733280004080017b0149708018080006b080007f1f5f6100300800107d302c08072080008b08000c1019b0d007e08003df11c6a080b40800acf0082c880121b5994003e08009490096c8809a0802ce10526a4801e5b447800a4080033b0096e08006080013724319c806a0800a930f6cc0809e080073760ccc4809a080006508000c1358531006c0b812800148716d00016080fceb002dcc8066080055700e118809636812400aa082d74b000478801e033c4c007608005b3002cd0800cb0bcf8001e0816dbd00132c8026,
  0x80a58b0039dc8006034e80005e06de24002a05a63000240805563004a8880200ddfd80064818a6000080802d07000550801e0aac44001e08086e9000c08806c0803379011a40801e05aeb4001008030290a23248006080010189cbc880d202abac00200a4224006a0805f7b008d60802c085968300008880060202040024080023b08002ef00c2bd002e01c278002a1df6f401a00804d8d00712c80a2054c40005208b4ab70000848032080179b049dc8804e0800a8b0078dc81560802b99084310806602b2c404485ca33c001408001df08002cf00c8150046911d600020080136901a560803c08003590393e8801c08003d1003b10801817574000f008909ef000060803c0800ac1095b68803808006f71dda58807c211980002608386590003f4802e07b948002c348980003aab84fc002a08384a100019880fc149640002c08033fd0204f8805e1610f4001e,
  0x80045d5cfa64811e154a4001c4080074574d038814808003e500a9688098080e0b70001b882ec080010f5a69608176021a7c004608066310093d8802a09ff540008aefcd4006401e534001a08114df0006c8804602b9ec001408dbcbb00004c800a080048b05c70080aa08017ff00848c804c08bc8c00560801b310482d880300a2ea80042080074b65e28c801008018c703e544803c08024790081248158080363702117c8010080155f002094809e0801025003b2080662efe8c01e0086b3c01a80800599016d0481d608063430102b880be082977300006c81168a94d0019c0801981000be8800e2249b400060356900004080033d06e088800e0801ec1008bfc806a080655300b868800c0800c7701cd40800e2a2e9400042234dc0024034e6c006808000e913da648040080240b001254801e8a75a8006e04dc44004e091eb0003a08078dd002e5c8228083ab8500056485c0,
  0x8028f702ad64809a1c4790003c77a288007e082b5670001a480dea80ae000e62b87cc00b20807f330096f080a408325db000098800408076000200800a6f00a460808a08010e7024d1c80c4d019dc002494d4b4007a080245f003068800a080317f012e04801e082809700010880c610000476d2d74814c080481304425482d604a8d80354745b80000c0800c5b006c888024080da05000160801008ee0000443e2a6800340820e1900015080120800517037a7c804208002650ebf6880ae57c414006e080d71100511080780800bcf002d40803a08000e5080018501e74500141e391c000431aab4004e2e14000026080346d0557bc80700801f99001c8c80660e1918001e202ddc0026080067f007180802e080154100d5548054113ff4000c080871700c2048006080005909e59880140802363003e3080660328b40016080036d236b68803608001d3126bf4800608000bf04d7c08062,
  0x77f9a4010008030d705829c83540801aff008a0c809017efa4005008049b50033648012081eb0002408405410001d8806608043070087148096083401b00005080180801e2b143e608148085d6f500003081aa08050350037d4801e08002d7013a40804a32c19400ba05efa800340800049044bb08008089d5f100004080ae7f5f4c001c08013071d174480680bcf2c008a080018d01ae48802808f372b000018816a080570b000314800615fe78006403efd0015602262c00260801a8915c098803630658c00c40800d21261f24801ec15d68004e6955a40122060958008e0b85240138506a6c001a083391d000268805a0808a5f00a2ec8024028454001005cf1c005402cf7c00240800269080032903000d0068080044912e03c803c09d654008201cb900038080328d0968c0830a0804787001b0c81280c6fb41000004807e0800d4f003160808a4caefc0084,
  0x80099b1104d8801a5f7ca40052080486b0005a0801205f6c40036029df0004808000a708001194e32410036080081500f8c480542cb134000607002000562e7bdc005a21de4000044d84b8002c0955c0900002080840ac0cb1000008804c131dc000440851fc500026880100801c2b005688801808244d3000e588036080079d00e0dc80789164940110081dca50005a480900800481063a948118aa22fc02520802ec108b6f8816a47ff84032e050328005c08000b50138d08054080d15d000f88800a08010b100192c801e1fe4c80006080010100f6cc8026138ec0000c05ec18003c024b300046080059f0138e4801e086775300007880fc08001672ab010802a081c6d500026480428c2f08000e08bf47f00001c801008033fd034a1c802031084c003008114a70045ec80300800223080065b0083d5005208001af08005ab00d72900360801d7501770c80140803ae50195a480a60800b8d003228803e,
  0x80122b0236ac805008027e3006a9c8004080138b071e1480121aec0800bc0d009000040800fd9042fa8802a08000e303a62c801a08002e702080080400803497000480800e0800907001d0c802eb18ce8005403f120005a080105100960c8032051fe800180a1100d000008805808000c109ea48803e0800e5900392c803a08013ed04e318801807edc80006080c2cf0021fc805c0809e33004b5c800a0804b49030210808c0808735000c388016080271700069c8248080202d00269c82020800c25007668802a08819df000084846a0308f0005a06a13c002808001f728151480300803517012bac80744b49b4004046610400020509e0001c4a7ee80024080041b124f20802c1d6a580012afb5cc000a08002871916d0800c081f1090001c8800808001f34b3c28804608023ef006edc8078080042765ccdc808a08000430782e8802a080121f01f0a4801803246c0006449508000ec8b6fc003a,
  0x1cb240020082b14b000224803c05818c00dc0800fd3000ef4803e0ab02800125bf1b400160800593003d9880860804db3005c5c810838cbb40010d21314005c0804e2b01d9d482e681a1b801980800061027fd88212053bc4005a0800043053d40802a08007ed001ec48088080365302b0bc80500800eb75265dc805e976b0000420801319031b6c802c2a7c1c00dc055c8c011608001750107c0801c080069d018af8805a055a4c001e043b1800380801ab900b318800a02ac54002c162c4c005e022c800056058a2c00281850dc001408011ef0011a4800a080033500b9588024226200000801de90004c08591a10001c8829608106eb0027ec842644f620003001a180005e31db14000e121258000a77073c00540800fa715a254802a02cd18002604602400280800cb905bd1c807e080246b0024008096,
  0x8018c70064f88002081b0dd00031c805808006d3003474801e0800e0900c3488008080004915f748809408030d1072b1080180801f010b20e0800c08009c70817c8801a030674004e08003df083618816c083137500006082e408001fd2619f8804c43efc0008c7796f800160832d0b00012c8062080019128bae880280800b150337f880480812af9000618801808007cd0082988452110c9c001e065ba800160802ccb05bf14800608021410019b0807a117d9400162639700032083294003a2508780008080a379006638802208009050054b4800209d7c0000a080011b378024800e10d170001808000b30685a0801e1e1394004c084af0300009c8174102e1c03a208042c500ea60808cb0439801ba0804c0700033c80da08000c50141e0800c081d011001a98805a24052400101fd604001a08025cf01d30080220d84ec005002a3a40084080366d0202c4801c08015f7160164800c,
  0x8068390007a480720802a4f00c900806c039a0800b608ed2c00460802d9d06453080aa023e3c03b20206b801dc08e48bf000040800a055644002408c2bc000c080009d0ef46c8002080028169b7f8802e01ba44007a080038f00b94880d0080826f000258802c08000c501dc0080060800af3003a348040080132d000c24801802526c005a08104ed00213080200f32f0000c08091f90001e880063dff64005408241390003a4804c18ecf4003208018e5003f6880d267f34c0024082481b0001c48028065e2c00380613b401420b6d18001a0af6e4017e08103e100016880fe08118cf00099481e6080006105816081907937400062085b140070327d8c01d68914d0001610fb0c0056082830d000268801e3d9bd4004205c6a8001e0808365000d048018080dd7d001d54802e08005290fe370801e455afc002c08003c709c1048022,
  0x50146c007601dd3000de0804bbb03665483267d98d800c4383520002c02c4680048080009d05679880840804adb022810812c08010250512d880660802beb01a95480100800c5f004074801e61503000660806343012a8c80fc080368b02d60c80ba07168800200715d8000620bef4003c0800191080023b00a935003c08002dd00d58c806408026050037ec803c08001c108002770580ed003e22c400000a0803f6500864c800206d32800c40800cb5003720812c080ade7007fc8802a080026900e484809e01aa380196080067f0a476c839e3e959000b808001396373e0800e2fb7fc006003e07400043d2864001a08001df03fd5880360805e27006bec8150506a5c009404a3c400080804369004aec803c0800b5d881bac80940800a8500171c8002080002b08001a505d3e1003008008adcad5c080280800955002730802c55aa38003c049b2000060800611003cac802e1b385800ea,
  0x8001b103ad14804008034af000c3c807a0802807000610801e3bddcc0030039bcc001234d9b000360508940006174238005441dd10004e20546c0024080327b00709c811408028490959248036c287180010132d98001a080013317960c8090080576d0013f480220dfce0005408027b30015788012131ab4000219bd90008897f74000c208005cb00c7cc806c08000ad08000e5049da5012c07d834032212724801e80800925004da88054084da07000070802e08002d703bde4805a08000a7024cc080300740a00218080260f003eb0804c0802683003b8880080806c8f000538801608000f108003a102673d000c0ea8f4000c08531cd0003248014082342b000304801e748e88007e080016702272c805e08042f1000e70812c80749800060802231000f3c80322023580022080004908004c7031dc5007e19fa28002048f818000a08030cb000c54803e080016108002950a0ef9004e,
  0x8001750e7138801206198c00140873a7b0001b4813e0800551009830801e273a94000a0800059080092b032dc100f8080094f24a750801009dd100008080004f19b9e08016080124100b8bc80440810e7f00037c806a08017ff00178880320800c5b00d13c859a08051d30004008012080b9930054ec8058080002f08001af10f95d00380801b73001bac800602c47000fc091c7801240833511000210802c080552b002998807c0800d01025aa080089ea61000460884a390000b4807801a874001208131e30024f0802a08000492e988480020800a6700ddc880165c4cb4001403b41c003a08001df080045d009ed1002007709000eedb453c00ec5336b40024080467b000e3c809c086f65b0000648124080221b022c5c806c08010f107b69c81200809a5500039c838a129048002437f6e0003201c3cc00640801b050cfd8c80c601f9980066080438d002544803e0803067002f6080482a36b0001801e4a0001e,
  0x8107cb0050f0800a723d1400261a8cd000520801c3d01908c8002065e480016080110b0b27ac8006082f3a7000a508032288494001e08003d1012a70808a0800335004edc805e084dfb30000c08242080430f007d3c80c604b610005208067910077c480180c73a40096080096b0134d0800613a04c00320b23400034080015b2bc2788024081052f000ab08236080166d035bfc803a0807f1500021080800fea1001bc080b3c50033e8808a08df18700001c8058349824002605e98800ae02131c00160b98e000d2080086900e7fc804a06645801c20820c9300079c80167cdaa800140e1410004ebc3e84003408000c1025b0c804e1515f000720800a750020c4802a08003a91a230880ea0252cc05ae080020b0080d8800a0801147064b3c800208111fd0020508076080296f077334800604516800d408314690000508004019ba8006c08083570017d0800c,
  0x8003fd348e348024080159b038dcc803c29f8bc000e0800683003d30806c080020b00d138800c15ac0000a0080043f003e4080380805261001330800a0800377ce71d480de080015d00bb8080500800b8d0366a080fa08080e7011ae480322665d800ae080048103a83482c208008a51fcea8812c02a5d0001e48bd54004e080032958bcd880b403141000560c7fc6300000480780ef9ec000a2b41600018041a900084047b0800680acbc6f000008813208013811618f4803c02ddac00ee08025bd000a20803e121d44001c49b33c00f6025500002605e084003c2cc9cc00a008002dd07fb2480300a826403500802513008ccc81aa081be5d00047880cc122710002e03b46c0054052854005408001b1080088300a47d00121359c0004e0807ba1003e048090086318500002480d828fbe40006080008910cd5880a4082e28b000080800c080064d2dc148803c,
  0x800d690246a8805008002b30dc7f8803408000c703876080780800dc90084f080141eeb48001e2fce6c000c03c59c000408063f500168c80380975bcb00002c8006080013d04939080280800b65008ca080320818a9d000c1c808e0801837084360800801d650002a03cdc400a80801147175354806603f6e0000c0806b23003b6880541914e000dc0f2358005a080337300045c81640800c770030a4813c08006f70026348008082655b0001b481ce08009a93c6fb88180080138702b70880283a3cc8009c062ac0008c01dd0800a23e67ec0030ba9bcc000a08018b90334508048080065b00de60803c236e980012080091d0146f4804e083c121000378819431a5000016457e540006081e8b3000078804803e658003008000e92e09c880140806c0500721080d0080008b4976d080560ca689900000482e0081938b0004748156080010f14614880500e7ed8003008001c184e6a88016,
  0x8b354f00003080300efa3000740800bfb006698800a08004d501bdbc80320936d0004030bc70001a056bfc001e2aad2000460800071079f8c8084164f7c0086062a40004006ef40000e07c52c004208008051017e0803c08033f1013f588052414eac019206e16000740f5ae801e60801525000b448006080006108000b307a9e1001c145908003e0387d4002208132970005b8801e27ec7c00440803a63021004807001b14400f6080118d0057a88260080cf19000ae881a40800bb70ca0f0805a0caedc0006080346d001150800408005e71ff218805c08017770073f0800c063c08003a08006a1004344803c16f92c002c0802fcf039754802808024f5007f1480cc05da4400241ea4dc000e0a5b48003408018d70e4c0080f023da2000ea215e1400aa0800527009de8806a11a9cc0156080636d005a488390090fb0100001880d8,
  0x80065b028cdc80421181980022080055d00ca8c80741000011518f8c80400801e1300a50c8042085986d0000488014028e20000a6c2b14004a08bef8000a0802beb01f584802408091f3002cac803214330800289cec88007208004490800529004495009e35e5580108541958067c0801763006fc08030080bcb7003ba080089faf10002a01a8f4003a0815a99000168800807281800a008024af03ea7880380820efd001208806a038f0400080800a9f825a348046080f8d1000888802a2729dc005a22989000ea04eeac0008bdc7b400165b764000240819de10008e8802ccdf4e0000a080d9a50003b4800e0800e5900197080103a21b000361333bc00382b12c400063d4708003c0803ee1012e308036080134303dc6480060800e4b006b088054080487901e7108064080013db24dd883c80806109014c48819608002ab26a20481a033829c00be,
  0x803ec301d258820e65543401b83786ac0168080057701dd5c81560d5c50004008881cf0000308054083a32100013880140bc5600006080169f000d9c802e080052f2eab0880ea0807879011e8c80265008a8001c080708d015720800c09e8771000018802a080051b005f34801a08007b516ae408064a9a808000e39d774001c0cf75c000c08006850bf73c802c0cef240034080013320e89c80c8019c1c0070082136b00009c804e01b6c002ca0801d5d00e9c4805408018d9007d7c84d4080082733a5b48018081d5b700027c800c0c06fc005c0803be3001184800c080254b00395c80ea97b3d000040800059041ef880b4b5fc80001a235c040006048a40004e08131b300029c801624106800500ef698001e085f063000034808a0801ad7002df88028adc5380014080064100daf080061ca35c001e080090500305880ae080e80f0001ac804e0804bdd000f50802a,
  0x4902800100807d3900a608802a08001f39185ac805402fd8400560800a61328bb0803416f728001e080038f0376ec805034e26c007651b76000360e95bc020608005d12b7f08819cccd4100018080007108002f9089f41003c08011ab058ab880a410000e9c1d300800a76d7cc004410eb5400ee0804e67007db88038080014b125e18808297b5dc0038080123701479481800801df90015bc82f20c9b40002a0803659004ca4800803742c005a080153d00132880400874b570000488008a05118001801ed5800f008009f7081ef880400802467008f5880324300ac0028b808cc000608003a1005808800e080135718b9fc8034081876f000f3c804a1d70b000ea292634005a08003734031c880645ea22001a602204c004e08000530890488022080b03f0005c4800c0fff5400540887f8b00005480200806f9d01c5ac80280805e8502072480181132ec009e,
  0xa2ad800d6086fb95000054830c0800301018a8c84bc0800e57034c74804e080220f113ee080140b4f631000008804217c7ec000608009590110a880c00800611020f48803a04f07400020800e09019030801212d694002208d5afd000018800808000b35e2868802e55f314000e08002c502584080060800bcb3623fc80220716d000120806bff004fec80b4084b7270001a4800e0847a610000388028080087107b8888054080099b002eb080140cca28003608014d5112bd4801e0dac80003008000831d5ba08066080beb10001348030080155f35069c80a80802bf300146c802408003b318e2c483662b235002e8081eabb000740802a0800f53039f94807675f180001858347000245ae898000c0800043cf9f90802c084b17f000038809a01fd9400480800fa1052134800c0803c17003f54806c0bd27c00720802da9002700803c080025f024ee8801e080206500bafc80800809bcf00bfd4804208088670005a88018,
  0x42af80020c86968001008005d10152e8809e08015cd0014d4800c8786ec000c2b79cc002808001bb2a7b0c808c0800dc91e84c4802a0863359000070800a0800cf1025adc8014080f425001eec800a0893c410000c0806008003351db5008020080063d72c4c080b207d85c002c080009707642c8072080008bb6f9608048083670f00005080640806d27000f78803608027b301d85c80a41a5f84026e08058ab007c3881a673620400be08001af08002870401110050080042562dad080c007ccf0000a08006f101fa94822e0802db5015d20802008001c1047a20803a0800829002c1c803e0800bdd002270805a081c14b0019fc805a080020b080035b0138890012080034759830c80640801655269034801e0ac7a000500807121000380800608058ff00069480885b1cac001e1974d8001408034a50043008058080540d01bcf0806207b14c001c080014b00ed3c802c279ba4003a08001d3080024b00f9d90008053ca80004226e30005c,
  0x8010bb0090bc805a0800989221a588024081c5df0006a080223fc45c009c080a837001fd480560803bcb011f9880422f478400cc08060d900622c80ba01a01800c0316408003c036d10002e080be750090b4800208005290131f0800a0293c4006e080010f4b69a0813008145430000c081dc08017f3005d9883600aa55cf000008810030dba8003008000b5080018d0f3d3900320612a4004008484a300005480420bd480000e38aa0c002a08080c90001d080b8080021d016860811c414ef8001c35e7100062082a8b3000194807093006c001e0809a0f0002d080182eeea0003608011ef004adc801408109570029bc80361ecb600064080103f002298800608098a7003bac8078080006b11a8ac802c21e644007e019888004208069e50021ec8262080696b0122408366220ecc000e0800e574a7548801e2cafa4000c08f9bc0094521364014a08002e700ab488018,
  0x8017c9001e6c8210080026b04c47c859666d670001cd9cf3800140800949c7b730803a0ea5dc001405e44400220809ebd003ab0801401a618008a08001b708e5bc80040a388400680a9dfc0040086f2030001ec803e0506200022238bb400ec10000174366ac80900c28b0d000004800c02024c001c0800cbb58988480900a05cc0008a13a4c003a08027e3002d90800c080003b104a7880120804879035484803208000e501aed080640803c1f000dc8802c080a7fb001210802a0819dab000704802808011e72e7e148006022380009008301c700042080960801e6d01512c801a0800013080001f69eb01012cdb0a88017a08477550000ec8004080031328a5d4802a0806c19003bb88054db48f0007e08000a75536bc8180080357b003dec83a801ffd400d808000f102001c803c0815e0300120c8014102e6c00300801d3f0041ec804697537800360800a99002c648008080fd670007948048,
  0x8003a1008f70804808005fba8f18080500800071058760807e06292c005403ea4c00420ab30800c03b53a8023e2a126c0008080025f0095548016140580003603f4a400020800b7b003110800a02e0a4006e2e3e200016082a6af000534800608001a5011d48803206c614011808052970007d481b207f3d0043608002e300657c8030a4901c000e4e9b3800280802a7300d4b88030162768001e02682c0026085534f000310800c08032b701e898802aa7cbe400060801ac90021f8804616a784001e0801f490058b080142d99f800de080b2c7003d04805e567d50005a0804739020e44803c06aaac001e308c5800da08b94eb000094803a25c920003c080ded7002b98808c0808be100a550801e0802a8b0254cc800c129764002814cf64001ad754c800600817d290012f8807e08021b500957480160a4850002a,
  0x82cb310003f4801e0b7148002a0801c27000bb480a608149800080b193d3000008802e08007b500edcc8012073c98009808307ed000058807608019a901fa648092080962f000ec880a05b7418002c0800b5701dc608030080146f025a808048984fd0060cbbefb8000cace94000ca08003770094ec803237c2c8004001b018001e22e14400021bd618006c0801ad50ce1b0806a05e47c0036ca5ed0005c08004430ab3888016081c265000324804e02cb500026869aa4002e080017f00b868801808016e5000a98801801a3e8002008050770016b880220378b400d40b52ac02aa1709b800560802ae3001ce48070080160f09d6d4801e0800035099a20806e08918650000648012a914a0006a080553900207c80120802141006d68802a080dd15000354855a080019908003cb03ed210040531d200014553108000c234a60001cd849c8000c,
  0x1a104003c8f6584007c0f3b1c0038080141b000efc817ebfb530002c08000c50fce48800a0804e910023f48314688fcc001608420cb000150801a03104c003608f399700001080540351280034080005362250080a85cf610000c08000b33212e88084b8f770007808023e30143a0814ccfb3c802a66513ec004c08020110020f4800e091ee8008a106454000402ee6c000608001af08003d7011b21004e0800175016554802a08000bf08001370647d101d408001b7020cb8830209026c000c081d20f001004803a6c71e80020027ad80084082cf5d0007f080120834bfd000104804620a6c0000e0804c7303bad4800a0873705000030801e086584f000024802464ec5400a203dff8001208148f300102c8336080ee6300040881561f682400861046800034b7bda8003208e9a710000148018026974001808a2ffb0000448016080348b0060188002,
  0x717000068080063d45005080240a1518003aa7661c01ee0810b83003158816e1cb364004608000c5080043f03ed91003e064f6400220804c21026af0812257e1ac021a080004712d1b8807a0800dd51537848054264914006608edeff000050800a03ca14000c364284002608029470012e8803a62f904003e08010210060688030080329f00d7a8801008069490011e8804408001b1080075700fca1001608000b508000ef0a1515002405a03c010208003470447a8833802be380028088c69b0000a8803e0257a4000408003352084f4808c080121f0030dc80a286238803c408002f502b680800e080275501db1c80340803a6700585c802c08044530037ac80061d78d80016080620900063c800608075a70004e080924cb304001e080048b502c00801214737c002a080184304b5a8801009c9780066080169702223c801210ee8800500800b2901763880720380740046080055704bbe8800e,
  0x1389b400b6080074f3e6228802a0de69400523886800072080ad53009ad4806804f8d4006401cb0c007a01e770003c2be09800100df638002c076fa00184080007105b81881be317cb400160800abd05127080a42afec8009c08000a30a59b0814408043570015c88196080060da0599c8098080360501358c80a01947b4006208000b54715f8800a84eff4000c090714002a02b788006803ab28004c087f07500012081940800305704788808203516c000c08005510329c480123288d800a4451670000c68c9f800c4080005304d850816808003b901c200802c09e2e800460a63d4003817dacc004e41b0f000d609999c02c4404cdc00140235b4001208004551dccb0803408016ed01a1a88008ba3908000c0800ef9001400805e1dee5400300811d3b00014480a88cadd4014a,
  0x63dc38001e09162c00440806ff50020ec80460811b6f001308800604f31400060804f91002a30808a080654b005bec8018080c73900869480120809fc7001248809608000d308006470129e50036090cadd000030801814502000180803ad5004f5080240831e41000048805408032cf006000806c0806c550037c88072c05acc001a080001d08000495f6771000a081514500021c80502bef1c004605307000200d69d000100914d000f2080033d00be3c80468e2600000208000ad3eefc4803477febc000e0800233080025900884900b408015110d0d5080460837b1f00060c801e08000ad08000b504e4c9001a01aabc001006048c003608002dd01a628804a0800905001bc480700838c0300012c80543a84ec006c08005ada330748044081e5c001601bea0028a08052e500591480a01ff83c005c17412400820808c0b000e708176080f86300023c8208080005308002771db6d500020803fcd01f0908004080040f004ed88072,
  0x800e7d11b7ac8042021750007808015290092408062080f001000454800a080112d0c67988018424ba8005c0800d4f1f580080760c16bc001eaff908003808000fb05e438800c0343f0003c39f05801b017d14801f21b29fc019010458c00c60800329271998814014d248015008031d5011758815408017f502b6208024080042544bc688008066ce8000a0802cdb03150c8018099053500000c804408016cf086ccc804606a59000080800fd3006e2080060878049000184803c19ad8c005e2051a0007808003d70ac290804805dde00068488110002e038d9c003601a898003c08005170630f080680f914001f8080010f080047f020f5101928c7e9c027c08014332620b4800c080069d039794800a08a31cf00001880060801393004fd4803e02120000760811b2d0002dc826c4ab9cc00660518b000940596b800200599480028,
  0x8128a10000f8806a2059440042080003d05415080b60801229192c4481aa085ac0700017082a00800ac108b1f08070291870006007371001081aa84000205a298000066253f4003a0805e45009300807a08073c10049fc8082080316d03c7f8815e36662c000a080007108001b7241c39009e899ffc0052081c231000258802c4ac20000ee172c2c000205e2200042080009521f944800434428c0026750a8800164ae314005408020c503e19c80a40805f110013dc81860800b03b0db2081b00846a4500004084020818343001d24802a034858000a09a89c001a175be0004c08f3529000018803c0810b550015f08018acb060001e08005570e57948084254cac005c0803aa5001bf4800c080099b44e8a4803a9be458006008a219700001880420ecc1c003c080070907454480185684040036080004308005ab080401001e06c504000601ec780042,
  0x8005e7002e8c801a01e8b00004084b8800a2082c5870009cc80308b17b40014080e0710003048034081307f0027e4803808004cf9191148012080074f189fe0802235445c003c080009508453480381d9c5c00160804e8b00ceb880e401f7400168080074b109dd0804a0805b9702ab3c803408bb77d000054824c089c259000054849827b4fc0084084cb190000b4801208007d30b010080380807e43010030801e0806ca900065c80243d0cfc00183a7f6c001c01e84c000808cc1610000148012953770002a03b4d400a050b5cc014a080020b014b6880022762ec003c08008f5001d84800c09c9ec00780820a55000ae4802204ae800086080018500be8480060800b3f0a6f58802a080026500fd8480542823c400640802e0108cd2480ae08244030003d8807e1406dc000eb733d000044b51d8001a08006a107648480060612e8002408000614de9a0806c,
  0x2e09800b408007eb05f6a080e00f982000422f154400280850701000174804802385c00141e9d94002a25d980000c08036cd00198880120800bb909efe4804208d5a5100004080280819d210001508018821940002a0855d9b0002ac80a405947c010e0aebce5000008827a08027e300101483bc08001cf080055d00ac85007e6d10e0000608b2e25000014803c082b35d00008c800c083d6510000bc80167e136800244d49f000960801d5d02c04c803c080035b010b6c800c21afec0030080034700aadc800e0808cb1000598805e11625c001e0404a000600d42200068080032927b15080403d06b000260968547000014801e08f0623000028802a2064d4000608010f3341ca880880829bdb0000a880180803497001d28818808002bd080e58822608000bf080065b023fdd01c4080bcff003ecc8186028538001602318401460808b5d002300805444a3880018080018d018bd88022,
  0x122110006c0446d801a408016750473b08046080026b7f2e3482660800ffb23a95881a808039ef010638800c0805c0f0168f080023aeb2c001c080028300cc9c80200333940028083fc40006037c98005c080023b047ae0801808006ad160c308022051a740036087e85d0000c0806c03dba8007a082b76500029c80880df5b4018808d1b9d00001480d20a72100300033230000c080025713247880040605d0008a080157f073fec801a085cddf0000b8802e080fa97000114806872a384009a0800ce54aa3488048080016708002a101549900422db16c0008082b7ab00083c8088080198102336480260800fa3057b18801c07f3500002082379b0002ec80280295bc001e0800c6d00b820801208013ff00981c80480800d0f6630fc82e40803b9f00196c80580800727d403dc80f208000532ee59080c40745380090087f78f0000a8806c080050300b31082a852d8c000169cf00c0006,
  0x81a597000640820804a970018009345000da0814b7b00286c8012080015108001a3033479001c0800dff004860802cd955d8003a0805437007e54806c0a0c5c005a03e538007808006ad016ba8802c080151f01be0080a60809f950006b4817408000fb0124448032b3bd9800160be4dc00980802d07005524806c0decdc007e0845c7f00003882ca0a9864003a88fb3000621100840066080c595000320800a14f76c00a808006df01a75482c6080243d07e83080640801b25000b28800e0ca75c0030099d54005808000bf47e134801e080159727c48081800800067080006d28728100a208d77dd00006c802c080006702a1dc800a0a7610000e08bbd4003008022b7001e648028080013d08005ad00e0c500020804b1f02ec00801c01d268002c17bdb0004c6130c8001e0285b400080800d691f475c81f61555e0008407e078006c0800bcf0c60c080206e09800078,
  0x11823c002617a190006a08c17f3000054803c08053ab030a148042173c40000608013872d6cfc800e141ea800940804efb010fb0800c27aa580036080107b00188480429fec58003808000a308001e7032349000c08c2fe3000020801e08000e501d7dc801c09051e700003c80662c9e20001215f9b4000c06819c008408a5a33000024801808003a1225624807e080cee3001110801a08021d70272a4803a04d268013a111ab4004e0803e33002f0880f408033eb0006f0803c08315cb000138803008bbfc30000188008188918005e10dd9c000808079670002848336b8897000d8080009708000c14ee6c102aa0250740048080da23002664805650dbb0000c0802239008d88800a08334d300006c803c949a7c00620803067000578800a02c8bc0002080042d452c90802a028fac006007c18c0040083b7bf00032482126514d8000408000df080024b096ab1003c11da38005c,
  0xb29f8003c080c9af0019508062080101f002d94806408000ef03e604809004740c00fc080345501f4c480147912dc0054395ce400b408031c301eafc80ac080017f06c35480c003204c015008007271c1c1c8014034acc000c5f92540084080f8e700020c8010081545d00075c801424cb8c0142089ff77000078835404392000662215bc001a080eaad0035208064080008b080034705f119000e2ce4a4001c080bd190002ac801a0801d75012b30809604defc000402124c005c0878abd0000948022080189d000ea080482bb6f000261fa61400ba0802063001190809a0800c2f008c348050080285b01175c801829b8d4001608005e7063c6080082b5310004c25b1c8000e0806dcd0014fc80241373840004080011b015f3c8024080229f001e2481b808021fb002dc481e6478528048c0811705000ad0802e080115f274d64802608008c307f2c880108fcb980006,
  0x80aee3006d48800a0e67fc003c1ae734003c080008908000df29a3cd005a084f6000cc080bd8f00049881640800517869bc081a208003130877d480fca69a7c00aa3e6bf0008a081c4bd0000a4812c37a87c00e4b2bd94016803cadc00840801d71092d34802408001f700b7ec801612efd000300805e49000990801e071b2c001402fb64004c080346d0266ac804a022e40003c08079c9000448800a2472e400480aeaec003c0803d1f003534802a0fdba8009e0d9864003a5b4808007808009c7164aa8811051dbc8016008000670800337056809008abb443c004408013f3010654804002e4f400141ec0f4021c842824023a080277f00623880060800029102d1c80529685980026080294704727c801e385690001e080128f0048dc805a0631c00046080114500876c802a1892a000201538e0000683f5640016,
  0x616e0000442389b80012080049d004e348034082bc0900009c8002d984a800067331ec001c081f2dd0000848018080c0f1000594803c0800061080006b3a6885007a150a480096079c6402bc0804937003c5480ba02a3f0001e08006411ba92c8432083019f0006f080c60801c4b01a994801a0d87d00006ba8174005e081f5b50000a880204cf3d800160804e67004c4480020232d800360725b40016080266905c1c080620801b9100128c8054055d3c000608029ab000718806a05e734001a8b31c00034046968003803db38005e08683dd00006c8050080374f00110c804e0803653004c9085041006e800d6173c9400984829d4000c19a1d40058080002f91d46c800208004930041c0801e0cc33400280800cb300177c8012099750002a057f9c0014080040f00e21c800c06add400400838f710002dc801498ffa4007e,
  0xdc00c000780802c9300a330804c2cd378003c08001fd06edc080a40202e800300806faf004a0882821ed6fc013e08564a3000068800a07c3a400600800185464a0c804208862d50000c0800e5834a4005a420f50002a0994e4004008016db02bb5480861859b00040687930007e080033702d06c802a08019810111c080360802dc701d7b48078093f9c300002480f0865b8400602b794c029c3ea35c0006a8e98000460802831004af480504c975c001e0ab66800a8080b7130002c8808808010930ed5b88072080615700087c803808000e5080047f04b69500b40800653013064813008155dd0022a4823a080146b0a2ee880320800be100a4d4805208841cd0000608006080006708004a30466a500020800b1500ecf08060080508302aef0802808000a7092a00801a080085f00e71c801208001610800199020a6900c6080025102cfec834062a594008c026dec00fc080357d000784800608009a90ff2808040,
  0x2aa344002a76f92000442d2ab800240805eb7005d50803c0860aff000038800c080041b2fa8008004225dc8003205f90c002208003f1028cb080cc08004eb006bb8806c01de200284080170f00b048804e05d07c003433c774003014379c009808008bd12c3a48006c4cc28000c46f8e00028ca0d7000080801169001cc08054067708003059c3c8000a2aa82400320800cbb008540805863c09000f21a1ab400e401c46c01f2a7ab0000c40af60800e008001af2d210880a0385d2801bc080080f03330080a803def0002607a47400160f7d2800323316fc003608c278001008119750018d8803008003dfd3453880e608068030152e480340807925001284808a0b5620001a0804e1901fa3c8036080092f001c00802208049e5000b348350059a7400540819f5100032c8030023b9c002a,
  0x80615b004bdc800c0488540034090822d00005480261764a0003a08029f3004bb4805a5c7948007a702e440052080006d0a8f60808608006832d6cc480060590a8003008004a305199880a020be78001e08021fb04637480240918ba30000248108bd2a6c0014080753b01ac8c80be15b37004860800065080006b0260ad0084042e94005c1b8b4c007208015c5002740804608062650032ac801e080003b1059d88014095ccc1000010801e034f7c00d64aae580026152cb4001e1c6ba0005808252770005d0802a080dd9b000294824c080e1bb00093c801a0d51d0000a08078770012cc80140804409003844806c080d5370072bc802a08005db44204880421398f4005a34f0d0000c0bebc8004c3c39c0003c061098004a080835300151c805a021280001c4fb25804c82670d8001430a690009c0801279003778804e09d0d0500001c8004,
  0x556698002621e57c003a370398001208009ef0024fc80540b4ffc0038081def100014c80346a755c0062080080f6f823080420729ec00b47ab93c003a1c1f70000c0800071021d9880421ca99400b60800a9717339880580362b806c208007f70d1f24804808e029100002c80460be3c800a8240b580008144db800b40802bfd00179080484ba820001c05a858001808001a30100c88020080e1cb0002d8801e080229d0c24948004083c90d00008480ba0804c57005580800e1c59dc002439d75c00c40804c1b014ab480480801693008754803c080eae500350480240809a750013d4805008001f704790c81087a8f7c0642083714d000350801c0802a550337f880480a6ea800180800071080007f6b6359004808009eb56b0088008037aa80082067a4c001e030bb800a2080051500300c80800f87ac00340303cc00120803cd1018918803e,
  0x14c0f8001c081918d0005d0801808000e3928140801a0805215006b1480de045bf0001c75583800320675ec003c0801ec50014a480660800fb3061c10801c08011ef00463880360d9a34005602f320000a12cedc00020803afd000488805207536c006c087897300003c8104041a8c0058080142f000f9c80020800313081830800a10226400180804bf701ebc48038080118100498480489704740064080876b01128c80262497a800365ac7f4000a06535800500b1bdcd000008800a080064900309c811c754d8c024a08000d3033f788062080d7b100119c80061b84f80006080095f018ea4804c0ba48c0002061780003408017330685c880e40802c170032d08024080c1150008888506080055d0031648010098454003007c5e40032088a6d70000388034032af0003e0729a4000c080a0c90002848012262648004cd314600024,
  0x36c3540050d18024001e08007b500ace880360803167054134802a08b32b700003880e20820f6b00021c801e080008308000ad0ed829006c01a7f0002a1a16fc004a08055ed0045f880460991d4007e08006bb18b280803e99bbcc00063979b8000a01cb3c000cad0f340048024384001e0801d4b001500804208001df49eeac80423da26800bc0808c8f000b808102080435702317c8522021fb802ac0304a0000a080009702eb54800e0814ac1001d90801c080044f004c68801e081b6970003fc803608064f7009f90802c02b9b800400802b6900e5f8801208024af0c92ac801e0801ddb001518800e08c38e100003480060803509002f30801c2ade48000c0358e00018052a100056080003d3d034c800402ea3400860800833004a3080220813af300045c82c6081ebe90009a080281c7d30000608d975300002480fe121c48017e08007f70129848224080191b001814804e,
  0x801b411744e0808008004cd0adba08066b140cc01e40836cad00020480902f2a0400de0803be1045150800e6295fc018a080002b080003d1ddc01024e08009f702a04c824a08012c1020bb0800e08079b700962c803608043f90188c8802808020fb001c6880200800da30017d8801c080b629000a8080448e81b80052081d15b0003b48056715f5800160802573000744800e09470fb000020803c080380b003668802251546c00c008033b9000c6c80320346c000ac1a683800080806901000a28805408002230070108556311ab403020826ccb000a00801c08529750000488006aa138400180800359029334803c0391a4003207933000e808147070001e0800c08002d7009a088006081b0770002c4802a08005cf04c608809e0800b3f03d06480060800185085be0802408161230021e88022c151bc0008d45d9c00061256f8001608000e905184c8026080015b20d40080ae08d3f400ba34a4d005e6,
  0xcf330003c08082850007c8807e0233ac00862c9ff0008a08038b70209e4801e0801e71011500803403b59800067a94b40054080079d05ce5c8036749478008684d454001c0801c55002364802a0800119b6082080120800fe9047f7c802a0800283008c5880240801a2f0127e080140805b4b0058188018044ee8007808ddb80058ac20d8000803c44800f60811ec900110c801e3e3d50001c080080569b71880fc0800edb2172c0810808cd913000090862408006df007c388032156814000a0800641016170800c080b0870030d88042080285100732c802c27b51c00480800cf70026448006080269f0044208162084c0330000c4808208ec959000018800808fc18002e024c2400b00bc1c9100000480122794b800280821d55000eb88002080156700683c803c08cc9c004208008150042b880124d6ec40016ac3cf800542dd9e0001e0801a7d0058448042,
  0x8051df0014f4802409bf64003002da740036271e900002080011b02f984803c0b785c0004083078500063c80560f76a0000415a128004209db3c001a0800517075da080340924a800560805197036a6c806032507c00f606bc6001ae080010f01674c866208325df000580803c08012b9009db8804261ea5400160b5368001408018b904d9f0801288b9a4000a6ae3480030080103909a1e8801804f75800842adc20000e080042701f8dc802a22c810005e2f463c001e069df800500ff78800064cd984003aa055e8003620e43400268e22e0005aca0634004e0841e81000070804608095e300231c801408001bb333cd480168e251000180801a930e5a408014080093500cb0880b4080177b029cf081080801003001760859a15b75c004c35d06c00180800b3f2557d4802003f784000a,
  0x8002e300dbb8801c080042d50df30800608001c901761c802a0805bb10002d0801808001af00d2c080183799500032080f7310023d480643cb49c01885a670c001228571000ac12a54801088d034801fa0a337c032202109000060a221c00ea08051f700075080e608045310058cc804e08000ef01c048808a08009a32c0cec803c3305e400060981e530000108018080077348a900805e080006d0800281073fd5000c144c0c0018086d9f3000024801a0337d8001c1b6b700084080045d01129880380800427003d1880049a0f5000385bafe000a008000b3080017b23dde100b608208cf00031c82ee6b8c8805080de198001803193800180800b231db998802009ff88005808001bb08001f700b9b9004a0213640028080169f00db6c8012080127d012930801408051b90011f88016080759d0002ac80080800191080040902f9cd000a0a1a1800480806d93000a68807e0800b470115748024,
  0x8199bb001a1080aad4a15400600815493000ac48016080047f2a30f0800e27814c00961d838800540c1400030cc2d1d801e60807fc90001fc801c080010f9da82c80387ebd04002e080280d044e388024080138b10a4f0806c056f5800240801979149850803c08016a9125328803208129e3002144822e0801d090063e880ac081dbbd0002a08090080001108004ff16b001002a0295a4005c1050dc004608012af0d3de8801e080217303783c808c080093501d66c801008000ad138aa48020080015113397c8094288d8c00740860a400645caaec004a0b1ae8007008016392fccb881200a9bd8007a080027727766c81363ef4180194080026b00f7a082f8080026501b4b0800e43def4001e080c4f10037e8804632d9fc003c080300d0018e4804a0223c0007e1d689c007c11409c00b00813a570000d480c40b63ac003809dc24002a08001cf080041b01e021000c,
  0x3e2dc4002a080041911c0108008080141b0296c0805e0823a890001d48012048c60001e08008538db97c802a19c230003c1b4e180026b09104004808000df066d1c80a0080069d5a02048236564b3001320924c4001208141f5000a4881320bff86900000480e212d620000608029e3000c6c803c191b4400302a1464002c68aecc006408044830058a4802a08005fb009af880120804b0b000e7c80300b861400a8080244100192c804a08015c100242080301d498000540808a6d000728801e4fbfd4007c6f8a0c006608004eb3249488194080123706c790819808001195d0f80813e080038f19bbbc817e14401801c8341538007e081f6a500072c8038801fc400341c137c00660802ce30123d8809c085e0c70001e0801e080290500189c80200801867000f44800c08326b700004c800403f8c4003c080085f003e4c804210d77800380344680034,
  0x9e1198004e0806ac9000d5c803e09b90a7000010804e0802f8103de8c814e0be1e800263102c400164b87c0000641175c000809147b700001c80420800cc7004120803a05c13c0062165c3800e4080044f28cba082ca09e57c033a0805dfd0004c8809063d2a8014a08000ef080015b07c41d0006081439f001218801a86634400400882f03000114806e0c993800163c5dfc0014084178b0002448022a81b30001a0800c3107ced4802208006b900b4188042080002f0c437480eaa0d3a0001a08e67fb0000148016080028110cc8080b00804729002720807064794000025f9ee400b2080003508001a504d329003e080260b00064c813203a178048a16c524015e08008f50095d8808e083025300006c80200800655004c6c800a06b53800da080e4af000a3480460800cbb034998802a1bd38c000e403f180034080007f2b566080120268440068080026b017e3480c4,
  0x800083080019903855100ae56658c001443ce4403c008003379468148028d86834002408c9ac30000248072034e30003e0834640064080064901fb6c801208006d9034068801808129c7000be8808c0899c0d000020802e0e81c4001e0e54b800020805aa9017d2c804608001670d29d8806e5400ec0036093ae33000010800a09c281700000c800e02b7c0000401ca8800240801ae300279080981354c0002ad2e9cc0034080007f081d748006080044311a738802a08007ed029d5480300478ec001e08000e5017778802c080071f148a50822c08011d7007698801408005cb005c30801e429ba400160803f4102689880d2034374009e080ac5b0012e8847208026c90ca11c800c0802b4f015c8480980870b8b0000ac803c3dd1ec003c8ead34015a080004308000975218f90006080059f00324c807e0800a9303fb108008b10b00005a02e78c0004080d6a5002ff48012080083f1cb7e0800c,
  0x256364002e080014b10a26880060803a1f000c9c80b00816ef100094c800c08262c900068c806608068870073a8801c086506f0001b08002081eef90000f4806c08002f5029c2c809c02b504002808005ad01d7848066022ec000141729880012080021d0e318c80460802f51045d9880720800b2d002c9480daa1351000a2081828300078481d408226bd00010481f8032f54035a080341900284080a808004c7023690800a14aa140048080047f005acc8006080020982284080061eb604006cd64b2c0006131df00002080063d039cc480a80e32dc001008004491642448060097734001804bdec001208001330849a880140803091046360801c0802b3301bfa8806e155c0c00400800409080049d0041ad0068b3771c007e084ec0033402a8b8002c080004f1af600804803c7d0005408058f10116c8802e08465310000b4800c080ac2700036c805a01b7200038080110512bb308010,
  0x80312d0005f8801c0800e1d76f440802a5931b4000e08053f30021508004084a97d000288805a04d28c001a08002ab017060816e0810f510045f480e408156a7002fec81c08e23e4000884792400040fcbf4001e0801a3500aa88807408023c506fe808016080078d04518c808a08004430261c08036080007108000b346d52d015001fc4401e202f53001ba0a02540152080735b000f2880040fe7f000267ebf8c001008010b1002154800c0800515006c84802c0806d3900031c803608050fb01829880361ec3c40006109e50008466e158007608000830ca7ac801808010a300c534801a083d0750000f880720805bc9026c0c804c081f2a9000edc80540800c890019d4808a08002f901ef0080c6ab119400e00c8f13100000482bc21cfcc028808006410e4ad4801e080136d0c50d08020080037706eab080961974ec00c40f6a1400a2080048b02479880360f195c009208523df0000c8802a,
  0x399cc001e0800c5f008688804408054a90047f0804c08020ab000a98804e0801d3f00e3ac818c0800af30271a48018080044f1f218c801a0800233013300801601c2b4006e08002a1036308802a0839f070002a4802e081e049000288807a0800e590028648382036ff00114891cd800260802f75001544802a080619d001448806c080076d0f7af080a208022310475fc80581e5cdc00240804e0500035480c208003fd1241f08010080166d01773080380800c4100a66080060ec8c4001e08074dd013fd8801208044f900310c804015ea240024080135d013b0c80143e58ec0174080157d007abc80b85c0ba4000608039010005a0802646921c0042081e4130009d0801cb21e08003808024f50becd8805208000d301e1a4806610cc68007a37f73c002206ca80007a08004a900346c801208018d11db4f8802a12607401a23cca500308081517f0002c0801204f43c009c080394d000f1c80f6,
  0x8000bf02630081000801db7017700809807181000420ec30c008e8eef90003654455400060ba3d800200a1398010e081027d00307c8010080a2a9006dbc8014027b2c002a16e04000640dd568003c0806c97001680804a080051722859c800608016f70c0b20805208136ab0038ac8002082c635000098805e0803f59001d048020083f2b70001f48076227970001a082557f0000d4814a08000b308002bd0286e9061e080017b08001df009ed50016080285100066080140739a8003a0fd9bc004e080010d080013702305900060800a850050c480a40995f2900001c80060354b80004039780001e0c5844000e2b32380076080e257003b4c80360800b8d4c03508054b7ad58000c08006a3040650805a080152906defc800c02d75c001a08005ad0062908010080042508007090070b1002407645800660800b9b001a34806e09a70000600804e530065c080b808005b30965d080ce08055270004e48160,
  0x177738003c0a5270000c1216c80080080010700e7e8805a08006fd01e52480ca0a81b002700809f370034508030019a7001d40800985350e0880121ca7e4001e072b58004aa378dc000608003fb004378803c0cfbf000b48a4b2800e209acec0276080266901a0e8804a080d7090049c4800c080020b05977c805acb5c28005423f7700004080319900910880028d4514003a2108d00002080098f0069dc804e08024a10321108018080169f001fc08012080503500071c801c0804a870008dc80140848cad0000ec80060800c610b1bb08004080501b02f028800e0847209000074802a08069b3002df880540dae10000a02904c003c08131390000e481e0080125300e12480b40b8b84000e080028319db4080062ac284001001a334000668341800148f02a00054080074f0dae78802e0738fc04fa080009d026f3880b2080b5010056dc8002,
  0x78e6001ea08023f9000d5c802608097f70004c08028080011902163080d401de4801f608000e506611481a6037b7000cc0315f800044f7910005a094daa50000248032080064905e838802801e0180002bf7ff400764b78d800501aefb8005827535800260a53c4005217e7880030080020902df48804279a424002c36c1f4008e0805b3d009600807a080091d003e0c802e0801a4d0756908024080399b044748801e0925d2500000c8008059e3c008808009070e21f48020080431f000e24803a0377b8000616fbcc00cc01b84c00867556c805560509dc000e08185b70023e080480800d0f00119080e205283c00260800823030740803c0a428ab00000880c402394000241746480020080d55f00023881b608000e3015004805a0801f4b000c588022080036d104de48006080011b03c528c0140800373017f2080160788940006,
  0x1eb54400740800a8500b2fc8156080071f00478081d20806caf010ecc801808007f746aafc8014081dc4b000a54808a0e7b30000c0800c1101da08801c080006b0800095c3cc6100ea0801bef000b1c801808083b900606c80140802543004cb48006046b580006080035904b514806c08012b301c6fc802a0801499063830807602dfe40002080a8550071c08066044a8c001c08059ed000f3c8072080138b012738804208015370348b480e40800cf100888c80f208000dfd1fd0880be08a78c00020812e390004e880340e7e4000600800581006900804a08003019a92f4830a08004bd004428802a027c9c001a080f8dd0009b080483b0d4000660800eb90c7094802e08447e3000078802008276530001a880304f5a8801da0cf8840090082e1b900031480d85c48bc00820804b1f02fa9080120332c400842cb67400420800a39080340802a080035b006f84801208131cb001518802004b5f80088080abfd002e08814c,
  0x9db4003e40800f2901448880040800823016bf0804a080018d080079d00fbe50004080a2130022a480960df2a8002a080019102b7f48090128ebc000601d118000608005bf004bb480080800ef9002ffc801052d97c0012200a18003cdb6d50001408025cd01094880065b80dc002a0815451001d38803a08002e7080038b016c45008c080266902b4d480240807ca300b7dc80720815edb000590847a080da0f00108483a0080032913857c80d811976c002a080164f02d1688012080049d1beb8c811a068880000808efa13000010800427c9a8001a08002b3257cb480061795180006053714005e08008210035a080060800233080025106f7d5000e0803f0b02a51880280804ad50083588038080030100efd88016080bac100051c800cb49dec000e05517800528cbdc4003c02ec5c00183cf35400f812685c00a81684c4016208015f700a138828008bb09100001880300655f8002a,
  0x80015108001cd00c0fd003e2c1cc80072060df4000a080011b01d700803c78cb28007e08002ef00a65c82e8080041b10e63c82ae08005cf518c60804602af54000e08010b108c1c8800a2fbb3c000208014e3004a608004080015b0137588038121538007008000a708000c10e8bd9008a080359901d4fc80de080006506472881ce32d27c006808015bb10c13c803c14151400180805e730005d480301c60c40012080e73d0035e080040801b250bbc68806e0254d400640800f4f07d0f48008080035f30622c80040813115001a64800e08003a10040008018389530004c0800a7b004338800e84bef400580801073548b5c80080e758c00e25c29080060149ad801e215e34400120800ce5006b3080460800ed516245c804a07e6b0001801e220009655cba4000a8945a000501b0d4000100819f2500042081340876f87000058802423edb000360805c7500387480a2,
  0x1f1dbc006a08030df00ee8080740728680046256d6400120d7ad80038076508004c0800373049da0800e2e3e44006a080be6f000d50807e4262c40104080654b000c948154030264000cc4aa0c001e2fa6f00014080114704a608801c177c300020081f99f00007080ac0815bd10003a880243d0d100044080ee670004788046080025f161904838032996c007e0cfb2000120802a7300a7748028a3bc9c00840801b7f002544801408020ef101b348136069e10001219e75c005c2a15d400580ba114001401bb24005a0801bd70074f8801602853c0044156e44001e0a1938007c0800f5b0153c0802416b528001409d1900054080038f023f3880240553600040734b20001208044ad0005dc809008025d902057480ce08042070089808048023f9000460c83640008080001f1ba8148070,
  0x807ed3003fd0804608133630000e480382cb0b400b4080cc8b000604805a01f6a8012a05fc64000204e8e0003a080775900063c805008debd100002c800a0823e81000fa880140804159014a708040080a03f0001b0817005a050036a22ff5c006c05817c001a08119e90000d0801608001f7013ac4800809bad4006a0800095080010d08fdc100ba0b0a54017408020c5013e3c8002080055d007e208024080009508003a102b689000408019000240e55d80044080a59d00c8c0809608027350005ec800608000e308007eb010379006a080024b08006ad00693d005a13a88000e4082818000208016a921de8c8028033aa400666ee698001a35033c005a08004270c2ad0802408022750571d88036083524002e080102b027d20800808000c744d37080060913c3300002c8018097e94000c08000e5015604803a08001e72b453880560831f3900009484f2080079d03495881c285af9c000408086170013bc802c,
  0x829aad0002fc803408003a104f7f480a22cc80800123354b400020800ae5093f40806608e534003c080658f00a0e4801e01c9c0008808002f517ba108030080a597009bd0807a08001c10231a48064080009705a30c806c080029546e29480020800013080044913e36900b407cab00082080071300279c802c080a7fb00562481f0084000300012c8288089cac00ba0800af300b010827208003f100ab2c806408052ab000744801208015430023408038047e900012267a54001e080748d0009d0804e08079930108ec8018080022d055b64800a08002330db3f0808a0802c0f000d148002165ec800d2082483900074c801218aa30000c3a406800220f7524005012b14c001045c744007e080036d05b9c8800e1df53c00421ccf28029808004c700a128809618b31c0108dbd1c400de4460100066080051b0dc47c8170080657d00c27480900fb2f4003067522c002a,
  0x8018d1000d2c812e08033a10033e08046080031d023eec826a08000b5953700806e18097c0240080179b00dbf481800865b510001ac8018080eec9000704808808003e50593c480b0031e04005a080015d029c50801e09bb3c009608002e7011c6880180802a6d0178a8802e056934000802557c0034392ea400066da808000c0800c0b196d40802a08005ad10dcdc808c0841d31000044804004f73400742f6294006a01e528001408013df03f6b0801c229b48010e0804e9100042c802a08000c7cff73880e096378800a608421c700012c80860e0a500076080cb6500027c8048081af5f0000cc805a07c200001408013910080f8801c373fe00426066534027e080bb090001588030080011508adb8800cb1a2a0001c0804109001068802008002dd00ce08804e05e66400460800665aa7e4080440800d0f002f38805e329a6c000c0dfdac004408058ff01f09c8024,
  0x801bef000a80809c0800425460c38807e080238f0031ec825a04eba80024100009726fef0801008130c10032d0801a08004cd282f1c805e080921500024080300825631000060807407bb1800100800a13012678804e0804be30018b48006080031d00d8f0807a0804ad5000a6480547a45b400720ca450006a080007f02073c800e080160f0064408084080065bb49d58803a080e287000eac801808001cf01ae2c802a0800cb90f9b4080380c3eb0001c441558016408016e5000c5084cc080012503fca882d834b688001c0802db50007508024080013d01bca8801486bea000040a6f380024082d39b000150803608077210121a4800e7818c800780843a1d0000f8800c0800617003680804208032ad0636dc800c51a3fc000c08000470800095269ec500580da244003008069470034bc805c0802f0503c8bc805208009d900a1a08008080cfb30004f080120801b910106e481c216dac800160800101049b5480241545e4003c,
  0x8015d7005994801e080c5a7002f288032080899b00074c80962a2fc800b47d16a000400804f070008a0809c08011c5009f78810e2d906c00aa0804be900b2d880d607134c006603234000140805789001358802e080006d333a74805008000c72151c4804008023350a6df48054080016f00b4cc80d4082b31b0006f4814e589950002635e8f401fc82cb84005a08021fb0eb4888014080064109b0f0800408003a906dc38804a0808e730049b4826255a2b000566d0dd400820d1280006e0809e2d001954801e0802f27000548803002e8c8000c7bfd300004080d28b00631880140379c0003408010a30646688026319b04009a08006df0576d880781b28c800320dc77400fc08008f500e32c818608026dd044d8082c4080768b000328805859404800301dce68000e056ccc001c718554000c080cbd70017f4804208000830a6b1880180804eaf01bc788024,
  0x809ea1001c6c8046188730001e08030950933cc802c31fb0400420a47b410000088040080013900b62880149327b001ea0239dc004e080028708002ef00f1e1004e088d7af000084802c47a0d4000ad0f488001409d79fb000010805230ec34000608007730214808098080102b01bf10804c72dab80042080474b0006fc80e601e77800122c5cfc001201aea0002a080067900db1c81aed0d9d00114561ee800f6c268a401a40880edb00002480600800abd009dbc8062080d04b0002b080783703a0000c2768980030080341b018028801890d4c8002806607800aa1e79b400300800251017764801c0800c3100138c802c10d0840012080346d009740803c0804e95022858801c06b610006e080020903bcd4801e080d5490025d8804820fa0800dc1f491001c41f16a800b415d0400106080022d03042c800e08022f70044a88082,
  0x7ab55400124100d0000202063c00300804d9b001f6c801608026350c54008038080098f86e9308046084b37d00003c800c489bac000207fb68009c0801d7b0250d080fa080ac93000e4c81d0080052f014b84802209b5a97000018803e0811ea30001cc801c0800503080064d0035f500c84906ac002836c3cc04c808138c70002c480b40aae29100000c8002639ad8000a0801a0500087c801208003fd364b30802008004cf04537080040a9848003c281df0000e08009550aba0c8024082a1c900018480482198b4001e2aa8a0002a0804b13005b24806c080317f02830c806408015110a35848030080c1c002008001fd3b27fc801863fe9c002403b07400300b932dd000004809a11ce80004201fa34003c08005d1008b14800c080474d00828c80320808281000c58801e080049371409480041fef5400240482c4004a0c7b88006438bce0037a0507a40108,
  0x800de742448c808a08000fb0800175148581004c7e20b80098080538f002698804848fda8000a17f1cc023c249dc4008818197400260800a3d002d408124080052702d70883aa32d4dc00fc32cfe400283a299c00088248640004081e3550000fc800c081201d002acc808a08027c10210d8802a08be6c00540ef2740006376dd0002605794c002a01fcf0005408862f7000068803608088fd000254801208000b320316880460847dfd0001a4802c0816475002764802e73d0e800184dad3800080e5618001e080202d000f94808208002b399cc18808a1b20c4029c08007091224f48010080c22f003edc805a080013707a0b880a40806f7900475083d0080059508005ab003511000e082c13b000be4801008954df0000248074080042d7df35c8004080042718eb8c805018a0dc009a080e585000270812e09d4a9f00001480d208006cd18a3d0805408000d3010df88004080002b08001a30617410006,
  0xae996c001408002570357148078081863d0011bc801e0800445003e8080820800511003354807808095b9001d4c801467a674002208a2f310000608012023db4002a081e6610000d8812c0807b4f000210804411c198002e080af8b00342c802a080035f01ef788044080022d08f050804808018550325008076080085f00711c82129b2070005403ada8004c7f8810001491aae8000408003a108005930058810008080027700cfd080182a0d4000420801421009a9c805a0803ae1002738814201da6c00c68456e800b627353c002e08d12eb00003080140803d75009cf880843ef8000106a7537402a60801d7502c088819e0800f0d002c948024031434003e0ceae800100800481007ea88060035f88001a080082903253c800408003d7004c74806801be84003c080051b08b99c801e0251a800060932a49000034805406013c00540afb94000a08077f90004988002,
  0x80ba7900093c802c55d7f400b8080550d003ce4800c08001195b4cac8036080236b017c1080786e38800060091bc000060800059080010122ae5d006668b338001401d8c0006c070fa80072163ebc030a2c4e10001e20b80c00980802ab9004e048054782b040004080015b071964801e046f6800020800e75002b1c802e01bfa800c801d0d803242655a000120d775c000608034bb01bfb0802e08003b301b7d48024080085300b96480300804d9501cadc80242104d4007e131c5800bc0822ae1000670821402d9d8000c080071f00903080140800a8b122828801c0388b0007a15275c00286ca44c01a60811f4b004940816608002f909792c80060801c1900a908802404f3e001160805e8b012cf4807e081ce470000f8833a08003f102d2c4802c0801c4b001f64802e08004a91e2e50800e195efc002a136460000a0800869158394803c,
  0x8c5e5500002c80660800a7b3406a080760240fc00060c1f38000e0801fd3028bbc8114080d59700021480a6080521300ea1882580800cf700a63883b00803127003998816033d3f80014025c600046080acf700756c8020080167501a56c80600804b310003dc800c3624640016080007108002cf0a73d1000c08044a5004548806e08004fd96091c8006297d900040bbfd700068080033700868080405c0a0000260802c87001edc80460800b51004218805c3bf03001720800c77002994812802009c00641fd6f4005a0809e17000840806e223d74006a088cbed0000308062082b4e300037c832a1a3608020e2a0dbc003e083e42b0000a08022080f3190001ec80080801c1300faac803a45c97800140800d810e8850801808017c90595c08028080a3490001b0800608065c50003fc8180080026b7648bc80c808003290049648006080a057006ab881200801a35007658800639dfc4006a080099b002aa88036,
  0x801bbf000c0880de08132c001608098fb0004e080c80806c7d00a51084780803191046860800c0eb848001e19f44c005c4e663400700802287013f448038085e1c002a0248f00006c7cd0c0060080a4210008cc804c081ee570012fc804e01aa30001a0801fe105fdbc8042088749100002880b4211ab000a208004a935899c80306a2cdc008208001cd400c68800e08018d109634c805e0800139080038b013411002a080103f18dfbc802a0801ca504eb28802008255a9000a4880dc08008535795d0809008042c5002b5081dc33bdf802a4080092f00e3d0805408025730825d880380802f09004c1880ca5d962400c60800397041208800c080002f07b00080060801bd7000e7c8086245d68005a02255c000c081a59300032c80060801b7f02657080040806b4100a278805a08001cf217614802c654cac00460ad370001408f7f8002408148d30004008046068f7c000804a1d4003c,
  0x8015370b04308050080062312e6f0803401da48005408010b13aeba080025d6fc4000a0805a13000708802674af3400ea0801ee300f728802e08bc2c900009c80c80be6e400d88b69ac01181e3e3400aa09d9c7500000880b8080157d03523880b408005ad72a350802a0c9cfc00ae0810327000d8080d80812f7900087080c0095492d00003081c470d128014a019f240094037aac00025d0f08003612e36c00102c79cc000608001cf012ed0806218737c001e080017f080035501b5f1002a080037112b3e4800a080315d0006188062082fd430007cc80b8080bce100276c80380ea3dc00f408002954bb5148056080036d082e70814297818c000e08028bb002890802408000590800269089be900b2080009508004bd0243e500ea0827101000330809208005a72c2f9c80400826eed0005c4802608005030152c0808a0800b8d001cc48054080051701f73c807016655402400802add006edc80488a32f40026,
  0x8004b100e23480840913ae3000014805425f54c001010c1c4006c0800115080011902eadd001e08005571052a080863c59cc0006044b4800c00800c5b800cc8805408027c100062081b6080015b08003fb00b7450172080166f005a308120040a10004e08008a5181a3480843e3424006c08006ad0afefc83e008009710308cc80124642d000880800df30a30e0805a0699e400140894271000044802e08001a501c188800e1798e400d809590c001260cbf8009c019ac00060022100018a0425ac0054080775d00caec800c3cc0e4000808003a900d51c8006081d6510008f0822c08002e705485880120801327001fbc8084080011b141504802c4d82f4000608009552ec4a88070811d2800b615997c005a03b908009a0800b5105e134801a080048145db4081c0080057701ddc08228080041920ce5081b208f676300005c81380803277024f7c805a080007f080458803c1dd3500070,
  0x8176d500080080be3e36c40014081667b000acc809603ea7000280801aad012d20809c099dbb7000018802c08011270c06b0803a08003f50061bc804e08021af000e40802a17e404003e0ac2d000a22c85ec00b80894f730000cc82d689511000ce2225a401fc08074fb0002c4803e08004c7025d00803608187d90000c480a008003a10049ec803208000fb08001250155b100820805c870009e480080809023001e04802a021b68003008097d9000fe88010080090500ca3880181e15d80002084bb47000074810c02a4140012916d880068d1ddb80010080018dab3fd880a40816793002920809a08000c108001cd058d1d002a7a299800441da610000c177e3800660253fc045c083884000452440c0044080b03f009e5c80be0836037000528805408000bf087c00806c070f3801a4080038f080045d005a6100020800a21001c24809c08029f30d41ac80040e5644000608001750980d08026,
  0x80ea850002a0813e07e69c001e080014b00f3a880240887adf0000608032082934d000914803c0800bcb005a44805e117af800620800407c8d9bc8012259b2000b40869fbb000158808808005770d06c88260080307d0018f880105631d8005c08002e707d5f0801c08ac18000c052f80003e0804fb7025174803008032d103df54801e0800551119c4880522ced6400020849ab3000340804608021350008c4800e08009eb03f7488178da5128000e0f0ebc0034cac7f4002a08003fb1f4a90802009901150000108024080236b010838801808003010064d880d808009f7002ff88078cd0e8801e008064010003988366080214900076c8034080ff85002334801e119a4800aa080223900475c803c04941400107463c40036080c4870001b08042378f240006318a2000720808baf000c248002080033700f668800c4fb5e0005243145400441f35a4002a08069830140208030,
  0x814243002d448024080052f002e3c80420862581000268807201bcac00360801a3f0241b8800c0bcb70000608007e1004b64800c0d6e040012087c5800040262800012087a5a5000054800c4c866c00ec042f7c00163b8d40002a084d2c100018c800608700270001e0802c0801e2b0b6668803a0800e170cc12c803069ba54015803a4a40108b2c5a401e4026ab4005c227c6c001e0b106800d00801d230f7db8803c08001a3018d2081820800ddb091e948016087ff00030061a70002a2f51ac012c0807f6d00558c807809db840032163eb00054081f421000448804e18fc940042080682d00a9b8802408000a7080018d021c81029a085877100006480a20802a1d041008802e0802f570572048054066e640008080001d08006fd08ab2500a808024cb00401c809a0800eb73c9810800808000e909812080400802cb300c2a0800e2f126c004602f388036c,
  0xac1180016080026923979c800e0a7060001008000b30800101045e410006080ae13000f3c80a20c3cf000140804505002908800a080609d000414806022407c00ce0800ce50018c880e2080015dad532c818808000e506dfcc83b20802ac5003ae0801a0814057001c948018b640dc001008138cd00035480240808189001284803008011fb002ff4800e169e0800100801253078c18806008417b30000d8800e08264d70004dc807808033ad025a2c8006ca82200028c9a890001813d5e000021c555c0004080a907002e14801804a85c004a08002a514e190801c091578003c03b6a0006c0800c610507d8800208012970051f48034080af7f0051b480743e8c34003499fe94000e0801c99087fb0803620d34c00a00804513000fe48038d7892401180825ce10000cc8006083404b00043880d21fbe7c01d41d72dc0246080001d7eea0083ae06cc0c00020811357000220804e,
  0x801d7b1acf3480b6080024b006fa08064022f08003c080047faf1e20808c080010708003fb013799004c08016e500edf08144080451100811880480800d2b0ce628818c08000c503e94080fc08057b5002718839002deb8003c08002f900f3908074082598d000ed880040800a9f00324080140ff778004e080dc9f00014c800a0800269099108805a07d16c00560801511033028800c0804a3901c39080580f09c000021f83bc009611bf700012026eb4001889190400600800f3102764c800c52dbf40054080abd70002248088080049d1426d4808c1285cc00be0803923002418801408010fd003430810e146cfc00fc0800fef0028fc8058207c5400620334180064080137b1e4e60801a6d8a54003005cac40066819f40018c080103f0781b880b203f024002c02cb9c004e080a2790075d080820408e400c8080121f00350c81ce08009550023e0801008004930e9100802c,
  0x5b6740096080008924895880b008029210020f880520805fcf024e34801202fd0006260800eb1015ecc801008005ab083c34805007042c003c01a374001e0832a9700014080160801505006f84804e08000590605b88014088897b000050801208e8d2f00001c800608001e75eafe080423bc6e4004608059b3004fb080480803661006480801eb52c84003e08fbe80024241580006c03b2a800400807e6b0013688012077a9c008c077bb40046080015d7b4da0803c371ce8001808003370061c8805a0803c89010d3480440f259c00d025f40400de08003b30056a080c008e1d2100006081763d7b0c000608000e510566885560803091006c84800e08001eb028120806c0833565000908804e13e32c0048027f04000c0804e05005254804201fcc000305d0ee0003c03c81800102d27a80030b123b800380800be900224880100800a971da7f88006,
  0x31e9c02cc0802a730023ec80b21cc62000b608021950019cc802413838c00121ccd68002a080100f07d564800a0802b2705ad20800e08034e100133480640800233042aec8012080136d0029e8800c080a60d000a80809029dae000920800b1b0014d48076080041b9a37d0806c038a18003008342130000d880686815a8005a38de7400125124d000400dd910013208015c502691c823003cd0c003a08000b3080079d01c9690014080108500fa90802a1044ec000a069ac8004408638570000e083660812f490003c48078125aec00960800f43011ed8800c04c5e000960417440046031038002074f468003a080159700db9c80140387ac003a0801aab000dc8803c068ee00054088bd800560751e400ae0d765000060b8e85f000004800a080674501809080065b58dc0024080059927c4148018080b80f00033c80120800025080051106e9e9002a,
  0xb983f4005a034dc800580f73f800602ee378008a08035ef0015b4808a0800fb5011b2080840e5158004408110b1000230800a080099b0ebadc803e13bd00001c080b3ed000438813e14a6fc002a080159b0511f880300807303000768808c080bc6f0074808394082ee250002b880a40421f000400804de10003f080a808001750882c0805ac57a740044080b377006634800c080023300f9c480160804a8f0006c0805c082244b000ef880280803901029208801202820c00b4080276d00264c80921acf6801d20804d2f00de2480560800c110a7c38800a0f32dc008422cac4002a19f8a800148cd6a0003c08002390164c88010080047f0211388050b9aed8002a080194900c2d4806a10fec0000e080b4e300345481066f0e8801082000007747258c2c008003d1541ee8809cb5597000181d372000120819cc3000e9c801c0803cf701a184807a032410003a,
  0x8001670167d8805a080178d01228c81e40800da335c13c804a059c9800160800641002544800c561e4c003e081fcd5000088800408011d11990808018080410b006e10805008016eb00adf082c202a54c0408080107b00120c800e019d0000580835191000450809207e2ec002408028f702912c800a064a70000e082170d000134801e08184f30006988052080001322b3fc8018080377500299480260816849000ad880a2146f8400d80808617006a54801c37cadc002a10b828004e021144002c34f9e4002408020270013dc803c0477bc000a081aba900009080420810a2d0023ac80f80800a8b001ea4808a040538004808002591d3b8885768d881c00a80800ceb00ae04805208001fd0a9128807808006850697f8803e40655c00280352a4001208006f108a6d8802008053ab002638801cccccc000301070a0000616b4d40008306004006a8411d00002,
  0x836e8f0000ec83842a73f4006cb2f36c002e0823e09000fd8801e08fa80d00002480548b5f0c000c080010f08accc801e0b2b30004e0802abb046e0c809c0b8c1400ae8a2880000608012970ecb7480200800e09039fbc803c0e045c000a033d3800f202fa340076119478000caa28c0009e0800db71cc3ac804608003591a1be8809e0837d4500064c806402829c00ba9cd680006806ab1000600800dff006190801231723c023a0391b801b001ae5800400a12c8000618b1b4006008003fd2aafbc8002023e7800ac080222b018d50809c0800e59001248805a290acc00f82122b400d20800773005d10817423c828005808002f93208f8803e0800d8b01b9048054080042506c104802e0812d2500034880960800ed1041f64806803a39c002e082b4b90001e080140688a8007c08008f53d53c080308859600044,
  0x831c51000264801408056390013848010080006503468c80bc05fbfc001666304800621916840060028574001808002330800683009af5003c080051704a1a480a0080028d109fbc80600823440074080017f065e94809603b60800880800241051888801e98dce400080801c99002e6c80900275bc001003edfc001e080139f03ae6081400823a0030628f9e4020a080201102b4c08028080ca9d0012f0806008000834946708054a126c8002c416050000c080a603001798809008576b90001d8804c080224f11fb208084ca5978000608057ef005a54800e080e6950069d0804608000a713944c80320800755009340800a032784000607b0600006089aa7b000024801e2408e8005a3ea17400180802e5700a194805415629400660814473000180808c08034c900c0e88040080011b010b18800631d124004a0a13d2700000881ce227cd400ac080391d00492c8098,
  0x514420007679743c000208003e5025ff0802493e4280030080916100c1a8808408007799b3840806608e5a0500004c813e561e1801e408023c90169b0808a7fa4b400f0080016f00af5c8032197df801b66988cc0072098c48012c09532b100001080280290a000060a242c003c08019490041648030104fc40002080032b24b46880280800d3d04bd98800202ea0c01240800e870011ac8012080052930688880080800bfb002288806405262000020800e950811c480dc08007c30229448042b639a0003c08eb8fd00001880e60b98f4001808026150057f480d008001f708002690133bd012e080571f0003d0803a08002a100b7fc804e08094670002a0818008013573a46a0825ed7327400cc080037105f484805a08419b9000318806c0f8340006e083b00f00049c801e08040df001b088012050a5c001e6c170800cc080035f01f2b08006019b4c00540802327004384804c,
  0x8060110011748048080004f049ae4801e1870d000940801c2b04d7a882dc8c5110005008000c5080017b23e31101ea02c7b4000e40fb8004240c09480006080008b029afc80242817840012080becf002f4080064d81dc002608030bf008258801e1cffc40030080106901129c803c080161514e09c801209c19c300001080543d0f28003a0834c5d0000b480a447db0c002e080f047000c30802008005bf04f550801208008dd39de4c808a0761f800485c96a8000a2376840066027d38004208001d3087ad4801423686c003c03704c01540804e530007ec81a00ecce4000416800c00020804d9b0005f080e41b58e800d608072b301232481a465bf2c0330277f14002408018c101ed74800e4c63900018080015d00d040800a051294003e080098f0231b0800a08007c900216c800808209b700009480ac1be424001e17c148008c,
  0x80238f015ae4806a6aa688001a08000ef046d4480460854101000138806c08032cb000cc0805a5871fc00c0080103f002eec808a03ad58003805d00800ae0800e6b0036f480780810c69000bbc803c080364d006cc4803c0800805003514800a28d718004409b2d0001203c7240024a17d0c001e08003c7146cc8801e0801afb0d0744804008053f3009aa4800208002959c1468800c9b03f00084d3d468003608007cf00acb480a6080503f001350803806b0800004080236b0118f8804446c01000462fe3bc00ec08000e9080035f0481f5032a084c2d7000128819c08000ef08002c5079e01003c36823800fc0207300044053b88014824f618008c08163330002e08084080006508002d70bd179003a6de21c000c026e44000c135da4000c2acb7c008c082943100031c801c4802940038281a94001608001fd050af08036aaa4bc001a0800be102aad0802a,
  0xacf0f800aab09a64014e080269f0008b88428081e58f000c38800603df3c00a60800133172c80803e080ff8f001aec800a06e670003c080024b08002a505a3a9000c056e2000263720c40006913838000a01bc6c002471ff64001e6713100056094b74001c793dac0042080b4670066488012085bcc30000548056029e4800520816b9b0001a4803c08215d100038480b642f8f000a2080dcb70071b4815c52460c01f00803be100089481280e0e6c015c080a9fd0042c4817aa58e5801544a3fd0000eac241c004e0801d9f0053c880640804d51000330800c0803e090015a88042080cf7d0002948012080170f02f550801a1a6bcc00300802983037c3c800a0807673008538803858dd580004080009503279080240802141003ee8804a08e65400660513b800944afa00003008078250001e083ce08004eb4c5a4c802ea0a028003e,
  0x800c0b03b1b48122080035b01e3208166216d2c002a080002509060080e4080011b080032b018e890056081468d00019c81f802449c00401323e400120800cb547e758800c08006fb00cde0800c080021d3518e88026056774002a080ab11000878805451a8800016080139f0ebc44804e080017b10dfe8806e08171df001684803c0801087001e4c806639f008000c080015105f680800a0811c170000cc80480800f4d009dd480a8080253d0ca79480ce08001f349f13080f408005db01336880a208195bb0001d482541275dc030402d9b4003e5a6c88001c08010f11109a080020800b230eadcc805e0801349107460802c08019b5235d7880c6083d55500008c8064235dac0050080010708002cf00da5d008a08129e50004c080427986a400240800335012e6c802a0800a570413e0800c1783a8002208020470d7ebc8006083337d000198801e08014a10017c4801e080025902afc08030080006b080009703fae10092057e9c0010088d940042,
  0x3c21800660800e090186bc8096080067f024ee080968e07b4003c080d375000a34800a0802b6f001638804a02ff14007c08001df0a6aac80c8924de40016717360004a087ec6500014c807e096977d000010801e3793ac009408013ff07cc8c80a208620b9000138829c08020270018d0801002f8b00114072798001808000e3024ee880508e10a8001608029a100083482de3cb65000240b880800300814c45000158800c080153d021d908084072d2800c0080c4cf000c3880cc080089f317a1080700802f830719d0800c074358003e038e9400360a381000400655b00050149390003008018d10ead30802a080d19500019c802a0800fd1019b2880040800101169f8080544651380066080b4c70001ec80ea6e40780074080419300c25081e608014d5041a64804008008ef4d228480060800653049818801801d838002404a88000c00802345000c00804e,
  0x80127100850c801208002412413408060080163d001d80819008003b9004b6080f00800a1f008880809e0800125103f5481d8082f97500005484820211f00004080326f019908803008aa1a100007880441796600018080810d000a308012215c8c000a323c280002080a88f0018dc802e7e4b480018080065b108d988012080042d0038f4803203d5e000a80800d1f002d70803401b288003e081531d00019480161332c0004aa82504004c08030e50113c480c604d928001aae80d4006008f2bf900001c800a082c5090006008030080025f0137a080980803565001730805a0810b83004fb4802209ea18039c080033d0090c0810ed93eb400320803901000740801c080006d08000b503694900260805df1000304803c05b7e400040809085002514803e0ab3400024080220f0cc998805e080cc4100131480da15d2880048394148000608195a30002e4806408078ad019f1481a464c0440002,
  0x8003fb066ec480060800d0f054fd88012081b2e9001c8c802047e154003608000b308000c501dc99001008009a930c2588014056db000844718f802fe08bc8c001a10f768000ab5ed440018087f7b700002480508ee45400160813af500052880500802755000b1880120800b474b4cac812c0c4ef40064085462500005483cc077574000c0802d3b019c2c802a0800cc7290d0080920819c3900187480161d9b500042b67a2c02d6080023b08003d7010c810014864f88000a080024111067c8012080078d007020801a096d54002e08d136f000030802408001fd877e18800e0801d1b0810048004c2f8d40002db33a00018473d5000b408004491c18b88042aa5424001223ae20002a080ac1b002d6480308685d4007e0f9730000a137a6c000e1646000010cab4200062080c76700432480300268f400ae050f600054019cd8002a,
  0x88e75000182f1540006c080055d186258808025cfe8000c08001df08001fd0576710030030370000c08001c9020fa8801c082407f0004e080561c9214000a08001f7080041901a161006808241570006d0809a087f51300015c82fa3b9f8804e608002a5bb2c84800e08003c7050a80801c0826d29000bb8803029f20800020800b29007594803608346e700024880100e71f8000e163e64001e080060700b50080360800ed50a14ec80060800ab5003d288054080033d7d1da08028086311500009080aa040abc00044a8d4c003803715c003c080098f00262c802a08000a70cbea880180809da50046d88018080040700501881260800c9d56298481ba08073e700fa088180cf50880020a0b478000a0922d9100003c8012080e377000660800e163e7c0024362f6c005e080020b08007450078c10080080010700e9c081540800443056298816a4222cc0264067a74004c35e29c00f20805fe3029f808016,
  0x8e039f000018809808051a101d6a8807e200000537a96c80d20800a31279ae882e80805419002cc8802208184e70007ec802c5068dc00a88676440306baaf6000540754880004719910003e0800bfb0aa7d480400803d970066b480480801cb501f2fc80023cee60007074340000365e1cf4002a08000670d23c080cc32c2c800062b0b9c00087a3bfc0010081f11d00057c8036080534700f30080780806df70093908056080396b01dffc80580801fe700cbf48012a1031000c88129000054080069d04f8c880b80e281800142bf940004008000b50984c0800c197b68002603e6440118080771b013764800c01a37c02de074828045c08013bb00c6a0800608013d502aea4805208012af002e50801e0198b40032b41bb0003a13347c00a40802c9f04f6848012126b30000a04c08c00241d8d7c0086232958004c,
  0x2627800301dad7800b40a7c80007201fe1c002808001fd469eb480260d1b00007008065c5007aa080d80800c11005f10808608006490687d4802e08005090487988006230acc006e0800dab00d1e0800a080043f00ae3c800608006df585c00806c1c0878001833bd480006080136d01abec800c039fe400129395d0001a0801ca3002374805e0814879000540805408005511c2b88808c080009d03b800803a08016bd0026ac80e408003b3d0b5f48014080892700ceec819c402e64000217b820002a15b95c007c0803cb5008ba4806e080ab73000bc8804608021a110eb1c80480800db70161ac8044081d2ed0000ac800a0800577863b808312081bbf90016a480d80800dc70076d4803c08012291db62c8002050650001c393618002c08838990000e08018d5fcd0003c062dc800660b9b54007883a07c0052131aa8007e087eddb000024800e08212b30000808064,
  0x11b850028e08000a3046534821c08000a704043c802e080040f123f00801a03be8400360916a0006412d9f8001206816c00241146cc001a03a67800100800b5d1429688012431a3c00244b1dac017c080008308000bf0216f5001c0809e27004bcc80a8051edc001e08041bf001ef0803201f32400460809c670030c0802a5c886c00200803f0d0514cc8208204a44008004d30c00c008012df01e9ac80b430233c005842107400440806ae100a49c82d4dad4bc002c0806fb500ae648172080018505de88812608016b505268c800c0801e4d081cfc802c082f17300034c8046080013908001f302c071002c01e818000603ae34001e0800eb7002450809a0800d0f1e603c80301b85140032097018000403e910002408001510227b8803209cb107000014815408006a100b07c80aa080786100039882da08178610004ec8030862c44005c08000e9080067f01ff55023a,
  0x37d480036db566c005a0f2d88001e044c24005452794400ae08010e7001e988042022d0c005a0812d9d0018208034087c525000078806e0802f7d0306ec802201c2a800260801619000afc80a805daac0208021084012c0d221c000e01ef6800760802e970183cc80200645c40004080b11f003dd4800e08071ef0006388010080245f001968806808230bf0004b8809c0800ce501f3c0804c08097c30004c88014081052f000800800a080151f0019ec80681aefcc013ca3260c035a0229b00038080099b03658080060844759000034806c437e94002e760ec000b60801ecb00832c8022080358d0060f08086080091d00232c8216251df8012c277d00004c08001cf033dc8802433366000060804f67001b6c801208009e30091b080380807b77000380800a0804cf1029ba4803808050b700206c805808019fd02895c802c082c2df00011c801008012d1015e048092,
  0x6081c00e4021f840014080010da77c2c800401f41c008a080b215006078800682244400060f6d80005a1692540042080401b011058851608586cf00024c819808000e5028c44806e1f1cb0001c0e53c8001a0b88f4003a080134f0972f08002080b93b00103c800a61c188000e08085d500028c8022080052fb0a0d880324587ac0030080050b014d34803015904c0078070b140028b052cc00321c925000183e894000120495d400300806ee901f36480604b4594007c08003136b2af4800c0802a6507470c81220800b8d04db488018080b25b00626880180802f83018c58806095df280172080147100d374829a8ebb1002a02d4d7000083d2f2000348c7b280002080830b00025c802408051cb000f1480767c26000056699944008a080107b003f408016037554007417569c002839885c0032,
  0x6442c800420304ec002408009890b645480200802ec10016348138080202d007f9c834e080309101013080220533ac002408005f32bbaec80780800295043b84800c0816add00144c80600802e1f016f2c80ce0313a0000408a198000c0800425005dc0802a0803bc3005a5480a2082cb7f0004f88018080035b00b8c8800c0800b150ed12081a6032e34011802d32400d2080028100d2c08038081f5c1000530803c0800c07003b788034029310000208003a909a33c801608002690060c08032080015b00a9648006154870009401b7f8006608000c5b5b33c80120800841aa16d8800205f8fc003c787d8c0096080007f08000e907ab7101cc081d3db0016f8802c21802001c03ce3a0009808006470e8810809a028614014692093001140297e8000c08009f51b5390804e975dc4005410dd0401020f3de8000603e48c002a5d482800403c87180012,
  0x80280d0007b880d616062c0044086e015000064821c135c04024617aee0031608005157ed5b4803e0258380004083988f000090800c080251307e8888036080817f0001bc800e0869f00040039e7000089dfa8000522bdfdc00b0126bbc0066027470007008064430005708020bad070007e03cdfc001c080041b003a14803e08003df02486080460cf68400120efe50002408092d7005aa880300800257135408804e08002837554548054080f58d002f6480e007e6c405be080142f0065c8802247b8fc0030083299900056480960322f800140804325006130803001f0700048081e335000320802a08100b7002f9c809408013d9001374803c080392500a08c8050080b8cd0020bc803402c52c0078174a740020080d169005684802e0803f0b018b2880d21005cc003208028670160d0803608001f301c1bc801e023458002225e744001e,
  0x81dcad0002ac810e0800065cb98b082ae08003ad069214807c08004b1003c9c8036080223104d730805a080033b0bc3c4805c084190300004481020825a63000400803c080160701a7588244080c57500630082300802ecd021fe0800c0802be704cef880880800ae7bfbf08800c0800185013e6080080462d00028080002508001e718e701002c09087800060849c8d000064803611fb1000040672d8006008005cb118008806c08003290671d08002095900d0000348036080107301e760801e0810b7900070c806a039150000e2d60440042083c139000170833408014752909e8803c01b630019e0805b2500de9c8302080d4f9000470811e0807991000aa4802c0311cc000a406248001a080049d1ffa9c80060801297022498800a0ea2f4003c0806c19004efc805008005cb47ae3c801c3a21d4000e0800371004b68804808050a1001508800608ca3ed00001480823e1318006c0838231000450802a08004c700cb3480207c607c0042,
  0x80006108003cb06ff39001019d8f800622d8c2400e2080015d0d5a508380081070027408000710390d88296080043f00569c810815c3c40016080033b0304808008080094f0408508016080128f00945c805c080016f46546c80123ce8a8001e08005930200e4800c600344001608b0c800180832dfb0001f8801a3fc7f4001007254c0026081dcd500027880100804f2d0011e8808a0807e4301851c801e0800d8b00db7884b608001b708005cf0086350018080015105121c8024da2d94005008006bb02c4a4802a0842895000230800c08017e900d2e8801e08006d30158a481840800d3d01c764823a0eb5000014947ac8002a0802c4100295c803a08081590013b0803eabfe74004c1002e4003c0aabec000e01caa8001eb313940048ab72bc003003fea4001208000bf048a5880180841c750002388006487f9c00304fa7ac003c585334007008e6d4006c,
  0x80635f02529080140807dd5001d48807e080611b001bd48034080008b08001e726ab4d000c16b414002a072cd800622c9f7400fa080421f03780081507abe60011a080246b000b7c803e02eb5000120808e15002bfc8004080e69500039c80180801337001ee480325e66d000ae6363a4002a08002f90244c08042c18ff40084080010700e50c807e08f39804e4080107b0105908032194f24000446d49c003c0800af102d78c804455642400280edbdc0002b61530008a0800ef9006ea480c659cf90021a0877e2100002480427bf70800140800b150898d08064080c13300049880540f90c0002aacbbc4000c0954cc003c080024b083274806e08005ab1ba1808028354f90001a10febc002a0803325001a18803408017a5003b40809618bcac0044080011b03b18c801e082ec13000050801ea4b0dc001808b37a700001c800a04f9b0002c,
  0x804f6300d1b481f223ef10002a0c72fe1000004801615a7d000140802e07078c88800a605844006803ebb40028080013d76f26c80f208010af09fd30801c54d7e8001e2fed640060496bfc00420803199005028802c0b61e0003a0454bc00120800955002d78806c080135701125080060800949006c24839203b0c0001608004550187a480140867483000064808e123570000c160f68004e05ab64007a080097704221880041538a00002834adc004e0800d014efb80800a04c5e400e0cf1414008e08027af0747f0802c08007db2ecf58811409b941f00001082b8023e600030081f65b0014c08010080035f7565a080420810963001464804e136e000038122ed000300802f5700493081f008002bd0715b0802c08005174eb52881b4424cb001a009dd0af000010801c0800359004e78806008003010800665007ab90036080060d016c44800c100000ba2b7848012,
  0x800ae5001a0080fc080018508004e101a1f9002203c0fc001e080081543c968804e0f4b8400842fc3dc001a08000710e083080b408018e5018cb88052206a9c01c208544db00006084c2080103d006c0c800830e35c001608068710005a08030080281f0006008014080363100e84880880800ac100fee8802c08007cd005c508084228148001808003f502a56880960713fc003a080625300f228804808e4faf00004880260809b450053a4801c081814f000b0480c2080009da12d00802e0800049080058104536d008024b7f4000c08040870010f4806408225c5000294816a0f2d7000c608c25bb000064800a080005908000bf1c9351001e0801d750415148014068a4c0016080157d000fc0807e08039bf001e84802a080019904be1080a4030538002e4f93a4003612ed60001e080007158dd3c801a0801feb00e830803a0801a7b053b1480de07fbc0003c24da88002a29d9e4017a080ab89001e00806208010030317148054,
  0x80044903fcb4802012b17c001208002cf01a9c8801c0800c73287010803e0348640016c3871800021d122c004e08001150507c88028080062b00c1388002080178d001f9c80d0034344000206f43001080900e001a40801fff0049788126080095f080dc481b6d247e001920b854400280351cc002402ea4c000c037014000c65139c003c080188f10f8cc800238a2c800b40800bcf001970804c053688002a08111bf0001ec81740804717000b64803608004a91f7310801809b220003008010a3007bc0806e080ab9d000b2c80161cce780026080062b00710c800a64fde8002c08000d3020c00805e0848b7d000444840208000fb02e5c0801a029a7c00041dae7c0014553c84005a089a3800100802ea30029b88026481e8c010849f01c00b202b818018806b398004804f508003c031c700018,
  0x8070a5005bd4808c080625100049480b808004cf00699c802035465c0004080006b08003050441b5001ead24d0006c075d08002008045530008a8805e08016e500171c802a081dda1000168807808041ab0035e8837a08001f3080066500bedd0130473eec016e02299800203b4e4800c00800af3004dc88028084bdcd0000488068080170f02568881909893b80006061b6c001a0fb158006c0801b41000d10801608000ad08002d70dde1500180d22f4000608052a500160880623176cc00ac07f6d4008c0800515005dac801e24dad8008204c4dc007a11a8c0008208ba9400501a783c003a080042d9dc4e880a4297a6000820845b1d0000548360071a3c001e080599900a0e080143ce648001808001336f72e8808a081d38700051480be081c4270007f880cc080003d6c40208062dad5fc000c0d598c0058080338300b544801a1649e000a01204e0020a,
  0x8052e500430480600800cf7001624801c0a1332f00000c80420801f1b099b408068082260d00065080644743180006c2d36c0054080082704cfec80260800b1500791880903b109800420800397227824800c0b9074001ec3e810010c080110b004038822e697f1402dc0951b400080598b400362dc028002408079250025c080160809bbd00434480300800af3243cb4800e0e4f28000c084045900010080103638a0000e08003550fc7e4800408014710014c4803e14884000180804be3019610803612e0540022080da510008a08024025458003e080052f002d148036080064d0044b0801e0803bd700065c80240800c9119a8ac800a022308003001e978000e08260a100057480600802051006cec81680318ac04140802bf900a544822e080222107b77880460800a63bb434c8008c3c7f4007008000b50800257090a75001458945400041cb47400240c81cc00cc,
  0x8007b504d50c806a080713300040880620c88ec1000004803a08000d307c83080080e52a0004201ff94001009200cd00003c8002b902b80016080017502d2348012d46f28000608016a9001d6480920804c1b000ef8801c503d0000329da0cc00ac080025924ecf4801a0882c9d000050837e065c24001208057af010b5081aa04092402340b2bdc005808001af1bc81c800c0802fe700087c80480800a81030024805415f90c001e08271490000d880540801279035f10806601eccc00440821dbb00082480640804451002f34805a0aa58000307229a000500804c010011808012c30eb40028094998d000024801e0808d5f003510800c080838f0018d8804e0804ccd005b5c8074279f8c003003e4c401a20801b2f002fd0805a080017f5d294c803e08001c1014860807e0422e4000a4f36b000de080017508004690251ad027008c210100002482de1c0ec8001069f468000e,
  0x80048b5a88088038080025f04242881f608023bf04dde4814c0800d4f03d7b4803c222a64004608077d5006a50800e3377a400183654a4000a603d5000fc0815145000f48804a0923b400100800e57005c4c803c021cfc001a0801ec5081448806c082e2c700010080040800151028278801a034cf402620803469001200821c125388000e080017b01c2f4804275da6800222b905c0008080020919c3b4800a6309c0004e01ad8400364e2bf80084d25310000e791c14004208055670005b080460801afb00b4cc8072082e95b00072083de8a315c001e02ff28004a0800fd3008054800c092aac0046080015b20bcb0801a0802659036ed4800c08001371186c4800cc5954c004608005f300a980803208128cb0000f48028084a9ff0000cc80081e958c000608553970001f0809610a534000c226834006c0805d4700784c82b21d30b0005a,
  0x10ef900056083779f00016480ca0566d0002001f2500030045fb0002280ea0400aa7eac2800220bf7e40024080179510dd2481ee06ab7000a20801981211b1480780359e4002808008c30731f4803026bdf400904942a402dc273cfc00c608003f1026298804e0800e2f066a448018080135d008904800e06002000400806cc7002e208038047fb0012c08014450086c8800409fb7000200800f4f0012b0800a0800bcf008a24801a0ed41800660a5eb4000a8a5088005a080064100570c80260803a2b0114b8806c08073e50081d082b2080292100b884805208008cb044a4880a2434ab400242c081400020804a41002918801808003fb030338819608000e908005650131dd026a0801867000b28805a39021c003830081400420341200012027cbc005231abc800180800067807fd88050024278000608086f5004c54809a,
  0x72b03c0084241d44006c0620d4005808019db1b02f4801e081938b0001088024917820004a0905cfd00002c80701db5b4075c02442c001e08031670876d8802c08025e10397a08018080cc8b0002b0806408002a1200e38803206da54005a16e670007606389400840805b0f01b48c802621e3f00040080285d001b90800e1fd0d4003c086ac2d000034800c080007f2145448052087300001a01e4f400480801ca500a154800c080040956393c80160788580018083f28f0004c8800ebd45c4008e0800083056670801a080061f0060048004080087106476480261334a8001208014e703814480222f83e0008c0800f0d262fd880640803e05000540801a0800f5b023794803c2429e4004e049f18002a0800a39002c9c80ea2338300582080f4df00074c8010080142f010284801e479eb0008c08700eb000028801c08031270025e0800c0800a613d70e8800c,
  0x1c156000d0085cba90000c0801808038330135908038080c7bb0005e0805416ac98047a0800f5900650c808208003372514008006080062f22926c800e080013d012c88802802b218002a2da3d4001404b85c00be088d10027e32d874002a082a743000140801e0804d8301bb84801c0857c40006489fc0001a08000e5038c0c807008032f30096fc808a08016931e3e5880207f4b18000c1640c000240801e17107098804079fea80036080468100ba6c803603f420007409f688b00000884300802d6503103881700804067018548826808006bb009af88054049e000068080102100c790806c09e318007803cc58002845c108003260ab4400120800b110eff5080100803299069db0800608004c7c56a0c8030d8f24c0002080184d04ba008016360dd400120832e550000f0800803dd200042a6cbac00f408ba799000024800e0800a850235b88012,
  0x8062d50002f880222c975400540eee3c012208dd480004d9c6200026095388d000014807066eb14006208009c70039d08022080c5a7000c9c807e083df5d0000f080e60883c400fa080091d011670805005465003887a3940013e08016cf03b6ac803801bb6c005e080057700a8188014220ff0001005097000840c68b800a20800dfd14112c80420822d5100108080b4080263f001ae88038a806c80030081a23d0000b8806c073c3000900809917002d70804e02dd94001e08716ed000088803c0800ae710ac008042bf383c014208005fb002d7883ec15dde000c408002f502122880128fe9ec000e698e28000c9018400088080031d016ad08020084757f000310804c11c658002408055ed0042f0804a10b614001001b2ac001a081087d00372880160800b29008364803e08006df27b98080d004ce60003207e704004e,
  0x8080c900442480420800b8d0018708048714bc0009ab248a40014080fd6f00011c807eadb538004008027ef0023b880902a2f28004a0d0024000608004b11c133880240800277080046300efe1006c08005e70724a8800a080281f06fb34802a08085eb000420804a35c8f4000a08005ad046e48800229813c001219a150000603e03c002408028ed0006f480180801ae3037bbc80b22fbcf8018c082ff95000930806072a8f0005608000c5080018501bdb500660b5339900000880340d72b000260806e950009ac804202bf600106481944038c13654c005408016b500daa4806018b39c004002103c003008004bd0043bc800208073210057108070080fb0f00111080e608074890016b4803c080121d023b84800608001f308002ef00adc1008e0803571045e1c800820948c007808001070501a480540806e9f00023c807e08005090075808022452d8400620807d1d00e9c8801c0218400014,
  0x80220f0844fc80100cea84003008002830a5abc801208009430df4d0806c0803bff027bb8800e01c97c002808019c7007944805608005110e6a8080c40800409a2fd988086080017501292c80460f2fa00006055aac000801b52c001c02fae400989c916c00300800d793c8f8480d202dfc801560f520c031208016bd00215881ce058e44003a9a24f80060082753f000108801e075294001835aa74003e080402b000b90800c0823fc500042880e408014d50a9970812c0800e8f001978800a03f624002608272930005d8807c03774000300802abb00942080cc08002f908005930055f900446508c0000cd7a0380022080136901d27480500802f5700a9b4802208003137485008006d5feac002a03eee0002c2876f801a2149a3c02c410b95403a2080194500160880680806295001f58804208000e508001610c6aad000409b1b400120993d80032,
  0x801c55002ea0800601994c005a0800e3524d060805208010510064a4801e087a1010000c0801e080238f01a5bc812c08299cf0000cc81b6080003b042cc0808008008210065c0804c885f78009660ea6c00140800751015f648010080015100e40c8080080122301b75480a28466b0001e7df01400a802e77401320800cb51ff280800408000fb08001b7024ca90144ba01500008110620000a09c0cc001408010c900206c802808016db04b0b48068082ec3100005c8010066b34013a0956b8d00001080180803d2d0014c0801601faf40020b4f8a400300800061073d848012082b693000070807c080063d003e8880604dcce800e6a7a4dc03521ce2b8032c0800a8b00b450807c834048003208004e100386c801047a5f40050076f840004080020900f8c4803c080a9fd0003b480267b134800120831e9700024480a002d3fc00180802cdb00bb1480da08000ef0305e08006,
  0x13fb8401860818cdf000df88060080130d0037f8801a525e840028346ac4006e0800dbd45015881c80805701000a7881e40800edb01a1f08254041ac801ba08005570ae60c8020688ba4000a08172000260884cc0016099671d00001880360f09cc0050056f8c00bea322a0003e02d7940046081125d003a988116152d740006022720003a080a3db0003e4800c93de0c001208005ad18f870803eb9086c003c24bffc02160832d00178080059909e9a080180801ec703891080a20800cb9004f74808c2e5964006608025310288f8810e08000c50b9ffc80521a647800ba428c7c005002d6f4012624350800040804d3300e820805008005db251d8080040800e6b001758806608000ad08000b501ac6500f608001cf5e07408102086389b0000cc800e08017c9019ba0802e0bbe2400c801af44009016efc400a8096c6e50000148072,
  0x8006490ed2dc802c75c974000c1fadec00cc0c978d30000048058080732b0059dc80566aebd8002a080b8670001f4801c0ce10c000c0895b6300003c803c080051103438c800808000a708001a3298335404208004251bcf68803a05eb8401880806db7001f4c803a070f50001a0225bc001008001c1010044801e0803e2f0060c0803266610400540800647438a9480240808ab300d84c80280806983002fdc8086530770054011315000460804955004f8c800808000b308001c1248aed00644d0ea4012c20cf4c002c2967a400a6080015108001a50b64910020080025f11a5b080ac08033fd00448880300817a370000d88012082dd67000384800e14be68003c0816b9b000b00802e03e97c002a5f4d5000aa080a279006dcc80e2019b78000e9fe7ac000a08009eb0dada88002040fdc001008001cd2f439c800c0800dd300435c80bc080388f00044c80360800cfb08b13880c408000df061da08066,
  0x8022870828d0808206252c00c8081509b0034048028080e61d00087c80aa08001bb01fda8805403dc900016080079d002ba48038be2c74001860c664003c08098a7002a8c800408c9995000084809608002dd61624880fe36d98400600803749000bb4801002544c00d21ecdf800cc15fde0002a08001eb07f5e4812c08374f90005dc814008005a702164c80481f9994025803a1cc000c07867400580800dcd00884480c60801bef0178e080ea08002d743e90c80c20800eef006178800c08005d501c57080580801381009300803c08400cd0001388068193618006408103f9002c7080d80800fe91fd7c080505e8460002808150430003308002080051528a564801c0887f83000054800208156c7001450803a0802629000864800e0800449004e8080240876f2b0000f8802a080029301311480be0800d1f0045d88540cf61080032087573100013480180803ba7014774806408006850037bc809c08003014a75c4803c,
  0x142c900190041d9000b0080abd700043080be080059515a07480020820bbd00037080122d259c000a08011d71ace388060089ded90000a88006080018508005fb00f03d00d202a28800140816073000a0080a208059f5021914801c08208c005a08002a108008530057310014584468003608018f501657c808808009f71581b4802c3099bc0018122c3c0064080132700528c81ee080116f01d300801e3fca0c004202eb4001e001e880018a84a8e402ea0e181800160b02d400081a810c002402660c003014884c000c0802f8101570480220603a8001a01ca2c0046080689f0087d88012080e1610001d4804e051e280062080186700dd5c800408136850008948008080071300466480040f5f34008a69f8a0015c0afa28016808009491245a881580811069002db8823a085956900004c800a5c6be0000e0801b6500189480242482dc0036,
  0x5ba440016080003b233a48803202ad3c001e3e474800483475280016100002fcbefd480680804cf1000ae4800c7266040016081b7af001b1880c808026cb000658803a1d48f40002080015101ea3080060801709001b148064086a98d00009c801e08000953236a0809c02cb38000e05e6e4004875bb4c00160805b2b013050803e080026b01300c80460804fb700121880c684cc6c016a08227410012c881da4089ac020a081e76f00032082dc05ac88006a03f32400243e25b400720800af379b8b8800c085e300036080341b01401c80060800ceb00e17880a208017d5080724802a2a9c000008080010f07c850800607007c003401eec400540807255001494801a083fbc50000a0803a0805507001d648018020a9c000c080050900f51c80120b97c000080809e33007d5080400e13f00014081436f0009c8802420fe4001f61562ac0302,
  0x375af8001868bc680038081c9800880808003001ba8805454f93000d80802275016620800849439000720884209000044803c080013d02648c81740802a9d0012bc8168542a44011e080296f038f40804a080a76b006f44804e53a55001ae1e3aec02300801c0902bd9c802e080016700d0688032080074b0b24748028b1c3cc003c8f8b8400063165c0003c080063d0d6428800e0329540028161d24005001d8fc002e0802e03020fa081b251479c011a08016d301b0588072080332f005f7480180800f9502642c804608002a50055f88042b8ec240078c978840030080007108000a34f5c2500668ef518006e0801105003a2480600800a1f6c5d7c80821fabf8001e08002774844dc8020080163903722c800608034a50048e0802808594df000030800602ce7400180a890ff00000c815e0807169001088814208000a708000fb05948502060808f3f002518836a080e83d001a4c80b0,
  0x8007550198c88016172e9c004a8dd7c8003a08019970d349480020800e270cb2308030083e1530000b0801c08004ff00502880784288f8002c0802e97000e90801e080013300fa4c804e0800241018e0880287723f80062080004f56c674801808048070025fc8024c63284007001a9940122081be150004e88168022598003c080007f0a9d0082400ee28003180800137080014b135dd10028080000b08001c1870001001808007090573308030080078b00dad08026399694003414e19400140801a03026d4c8016bc2d88001203192c00080805e9f000d34800a080006b2e482080260201c4000a4f7ac0004a0802ce1000544805202e398011cbfc51002f2080026500615c803c08023a702468480380e26fc01080572fc00160c7d2800068a01ec00cc3aa964001a457f900070080c98f0007508012519384001208008bf6c20e880c008001013334988090,
  0x4179c4015a080011b3c0fc080720800f9503e49c800208003cb03d988807c080ea4d0003608002369944004002523c03980800b650017ec818c080adff001324806604e50800100708a800380b1146700000880901026c8003427d170000c080235100bd48801a080368b01342c823a0800cfb022610804008015d700255080120802d1f002634800839af54001801ac6c003c3f8aac009604d57800ac05817000720827f5f00006c803c081a8a50001148066080002b08001e70658390018080017b03d5a880308e43580056080ba0d0002548010080010d07a6f4800622a100000c08000ef08002ab06928906780805491017e98813808086cf000ca880260812497000284806037dd74001e29c9c0001203f61c0016162870000e0845f4f0000d48022038eb0001a080057701673c80040367ec0044943aa400960806a2b018e208070100000b8769c080c6300000361574c8026,
  0x1b20c0088259a7c01ac19b8d402449e9c340182d762300058047ac0000808001a30567708016080120d011574801208001610c48608032096b761000014800a08068590054d8803e082e0930004cc801c1c82ac0002025370002e08009f7005f348024080009d08003710229ed006e0802905005350802e056a5400b608044fb00c9e8810001f2a80308081557d0003f880100807d5900c378800804cd08003c0801b7f008e9080225625b4001e08024f70df1d080bc1961a8000a08001af01fcd4802003c5fc000a080040701ec90803008007cd00dc50805408297a100028880a827ec880062d7bedc009008001df027244802808014e718a4dc80fe0a4f3e9000008803c0800c6d07c090822c0a34b8005608002ef1dd724801e069eb00016080051544241c801a02c9b0001608000ef01bb34802a297030004e08026b30a251c804a755900007602a12c0050,
  0x80e8a500024c800c0800ed100b19c80248429ac01400b7df40016231c78001e14304c002008001cd048964802837719c0042019758005407281000380801b65001540801e08014330ef1648004083e813000264804e080393d001aa080140ad6ef900000881369e06f400f2080562f019a0882f408000ad0a078080ac0800e3b01b1c8800c496170000e01c9dc00360819b730002c8801205cbac001c080a4b9000e1c803e03fa700040080b06900015080c604ca4c003c93f45c01820fe33802a40847741000120800e0a5e1400160823f6f000168805a0800199008d5480021ccca0004c6ee158000e08020e300091c803a082c22500034880482b9bd800120ad55c00680800e8f0d403c80820801b370116d0822e080010f00dadc80b608004d505a15880ee08711eb000054800208017f50027e8802e0c132c00080c1ce40028080af750005348074,
  0x22abbc000630b3d000860862fbd00019480b408165c700014c802e0800ae7535d4080fed236f4006c080033b00f524801608003c717e2c0804412b6a800104af208006e1d0d4c001e01d90000400802fcf000a80802a8cb9d4032003bb8401e4161274005a0800d2d00201080420c95ac00f008018130241d4807e0800007080038b9bbb31000201b514006638714002760800a610169c4802e08004070592688020484df8002e0800335263a248002666ef80052080465d00168c800808002870a247c801608011690b5c68804e08004eb362f7c8026080021d4c11d0801608004e1216f9c807a082266d0000708046c490ec014c0807441000d7c848c086900100004c81c608007091532e8800808042e30147f8804608003df29b22480448f24d4002e080006d5c1a68803808018f513f948801c080016f080055700dc81007a08003370066bc801e0800e7d04d53080123ec7dc002ac0f7880052,
  0x1babc0072087a0590000a8800608005093c1a7c803c033aa4003c080277700396c80500a1ea010000148016080136d1108b0802608024d700094c800c195e1400820252a80048080035f0f12a880423d011c003008009fd03063c80f208084a90007308030241370008856628000120671dc000850f4740016b10660006008008f97294e080020809133007684810208140fb0021b88016261d440050080006b0efc54801e255350001e769774005435e1240088055d34003608020ed006390801209120e500002480f8ad8c8405dc08051c100701c80ac08000e3024564807a08145150002d880120413a4001c098cc4000e0ed460009a080362302462480480807a0f00030c805043abac0016047790000608074b1002844800c080011b09b58c800c12cef400560803167000508806439afe000180aa5b00020080644f000ef0800a,
  0x800335007ad0802a08004e1016f74801e08002ef013bc0800ca31e680024080090706306080300800dcd131b808024082c8f70000d8800e08002d708004fd010685004001e84c00800713cc013e2c91e00040080169f04b360800c039e58009c0801cb5053d90808007b55000180495e00010080010104860080ea08c578500005484d00a183400b2080002908001f73c553900304306980050098dc80046080183b0013ec80440807c1900050c80c401a0940092080cf650002f880780802ea50752d880c0032e580028365418000204d744003c08023a70e1aac80d8080450500035c806c0801e2b03baa4804003488400204d23ac000a04bdb000181c0c200024080385f000a38803008000ef40b198802a103d7c001a0800713022510807c0852d6b00028880ae52c64401dc32776403fc01ee5c0010d147140036089de65000060800808168bb000710803a,
  0x80185504bf54800801becc001c08002f900a50c800608000d3013e188062340a140196080d397002c2881ee154ef400660437c0000a08001e708001fd02cf650006237120005408052c70006d8802678476c02d0080031d03da9c8240080103f0043ac8004080075704629c801208005655fd2a08014080078d017f4880b2080041b0074dc801ed793e8002a02aabc00180e541c000e08ffa800520800fd3001d4c80020800e7500157080700809cf1002b5080a466e0c800040801ae302f6a0800c363888002c82279000dc0801ec5012738807e0804db1012a1480421418880014026890001c08005c90d9c688024080b81900a3b080ce08001d3d7b52c80042d5e44012c082203100009c810a0800d1f0535c083ae0807dbf0083fc817409e134003c1f26340076021cd800420808ec7000504805008031210935148004038b8c001208050b701f158800808018e50057b88034,
  0x8056ad00405c811c28255c010c055cbc00e613cce8001e08076df000f64807c172ee40024080061f0029f4802c08037010070c4801c03315c003807f58c008803ff3c009e08000df08000f1022191023a08c496300002c83fa0800b9b002508804a3da4c4000402dc0c001a08001e73a73c88078080002f19ece8804c080094d04fa108002080a49b000fa4803c0422cc000c0802d49000c04800a0823e270002b880060800a494ca61c8048059334000c08044fb03b7b4808c08075bb002e84821c0800f1702f324801c0814d5500239480020906dfb0000388030031618004c285390001e2ef9740018041544004203042000860800647142a2c811e0876bf700004881582dff8801980800cb3081c6881de6316bc0018601bcc015208039fb0048088012079f9c000608df38006403fe70001e07af3400120700b0003c08010f10025988096,
  0x8001e7586a70809c08011452c6898800c08002952b3800804e21c03c00c604d958017c080010f1a4ee081780800d13001bf0805a08016ed005f1c801887bb74002a08003fb00a0c88096701afc04380802987041334803e08b5f5b00002080481dd4300022080092f7798bc801a080ce650019b8810c8ef980003248b0440012d65e98005408006530025f0800a6f3fe400140ae99400240800ae7005cbc8058092fea100000c80560807e010180708060080003b071390800a08004070646a480c208050fb002c18819608016f902b6ec80c00f762c00260c30a00046028a64002c080ad0500cd1c802e0800013300de081f202939404080800713013d1c8036480480000e4807040006263b48001c46d220009c0802b13016038801a13e1b4001245ac70006c5cea68001e4cc354003066cc1c000c03497c00163aed680042,
  0x797b1c0076afb708006c0800185050a008350ccf8e001381798f00048029de0006c048e68001632d6b400240804e4f033a74800c08015cd003f0c80540800377040fbc805008008ad2516a480e497ceec00602b3b8c00d6080018d0103808026080007f03c424800403ab8400a80801619003a748060080decd000e9480c228000072411c8808e08095890001bc803609021000360810c3d00345c8110ac10bc008a080017b019df0823242207c01f24423f800600b3e38000609fe55900000c80240812e470041dc8008b03674002414a3140030bff4a400844578040054072f7c011a0800d8b0852c880160803b7b00104480840809bf9000264802408041b702808c806208584fb000148837e0801a2f020b4c80960807b5f0098b0800a963b1c000203eb88001e0812f770000c4803603d1b0005a0800b238025c4804808025ab0075bc805e,
  0x2b3ff80078067f380008b799b8003608098fb002114802e08006ad05f0a0804a08010e704b98c80280800089128b5c800ec6fe2000060800b8d064c648006080240509ee58803c4e719000d0086a1b30000308024527298010a030f340048444c9400420cbf80041e0800f4f003f5481b00804c5700032480061759080054080038b0058b08132088eca900003c81c2094bd80002080b3cb000314800a39f630000808545a70000a080120820047000b0c800408007eb119574801a0800fa10829c0800408069a300616880d2080056500f87c806cc64e540098081495d00086c80300800977007d1480d2092f18000c053770000c0810ff7001ac88018083935b000068805a0820029000a24801807381c002a08044a104a4b080581f08c000b408000c70130088114080128f08e950800e080962f0006148058080554f000d5c804808011d700512480bc0800e2f19355c8054080704f0004fc8078,
  0xaa10c005408004b1c75594800caf84bc008c080044f019d5c80843c3e8400fc6e6c5400cc0800fd90fb6d480342e782c000c04503c001a1ce17800660800c8302a364801e08268490001408046022a4c00960df188000e0801f7b01ce74821a67d448024c080020908003b902d5a102640801b6b001998801a058a6c0004080031d235bb480502dc1e4006408058ff006fe4804808009f702265c80440bfe0c00ba0802c1702ebb880ea08006ad014fe48006411e38000a0801ebb0054e480020803b2d000cd0801803f380001c204198003c448fb000620e0aec00185aa08400220dcff8001a045df400280c690c0042080353b0040b0803e0805fd501247c807e150cf8002811fad8000e44867c00e808020ff0008c4818c080bd4100120c815208056b100bce08226042d1402ea02b10000b80a06500054,
  0x80083300373c800408000430571bc808c0836c05000404805a058678003a5bb6e4003e04847800540800d131c0760818a91ddfc00ba0800c7300bb38818c0802303042480810827ff30008c0803199033e1883d608000ef2736fc801401e8fc00702242bc0012080364d000780800208001a30164fc803a080096b167e988018226548003818323800840801ef7001a60802a01bab400820359e8001a08029c300ace4802a08084f1001480800c02bda800640802ba90092a0803811053000280800e1d003660802608002950a7b9480d208061cd000a3082f4080d1ff00054880100c8c580012080202d02b08c81fe03ef8801aa0800a930093b480c808cb5210000348024080061102cac4803c0800b9b00b20c80be53b7b80032080138b025d3c800a080142f017f708048080006508000c79e6ca1008a133ddc0008032b640024080df330033c480100812f010005dc8032667f100022,
  0x75098003c08009f501e610807e4d77c4006408009ad44007c8060082dc4f0004ec8090080fd550017c480321160f800360474f4013808193bd00071c835207c21800080814473001da880160802a890242ac801e08002591ba8f0803646695c00081eaa24002e0802f4b001b1880200805d310040888054082090f000310803cbaf84800069417a40046495a2000020565fc00fc0806ff500c31c80640800185013f44804408052c701eed4807014a1140236022538001e5f73dc00166c6a20001a01f11400640800a674a7f9c8014080060d384ecc80ae01b0a0000c080052f037d3880466e91240012080071309835880120ff5dc001e02a918002a06951c006c080713300729c800c7e69fc00120800097080024b021b11006e080d48d001e648004784d4c000e08020a1004ed080340342d8000c081f0a300165080600800b9b3d9b308002,
  0x800557023a3c851c0802501108a2c807a2e3df800400faa58000e08000b508000c50236e50028081034f000c3c80360bba1000200800bfb00a330806c08011d10072088030080018d17ba38808208025b10014dc802008ccd6100004c80b208068ff01fb308014356c68001e080002f2260dc801c08018d90058448036035838005c0a1ab0005a47eb14005a5cec2801140802849030ac0801236c5e401120808d85000a3880e6082739d0004f480e2610098046408076550007a0803a3e1ad4001e08000171639b0804408285800b4080008302c00080100800295080063d0062a100680a819000160809faf008afc8012080462502a3c08066080033b080035b0209f500362c57e8009c08000b534e630801261815c00382e855c00040f0b34001a2a6b80002e0803a1f006144801811fbbc00360809ebf000a38814c080062f04df3080186974c000462480940038d7d3a4004e,
  0x8448690001e480480800f6700bd7480a2062878002843b70800262e77140090080317f05c744823e1ee6d000a208007c929c82c80f0080d4e30001a4802c0273ac000408002a1080033d00bd850018039e1c00d408005fb0084dc80b8213684000e0806bbd000cb8806c081224d0030708018080136700e440803a911d540026080b0ed00028080b2080207705dc54806603471000cc0a64580038080a12f00557883e8110aa80018080018535e428801408028df01d6e0809008054e9000400808201fac4000e080035973f1208124080357b020b38801a082166d00015480280800623687e6480447e914c018c08015f715d5dc80d02bef2400bc041c4400960800c730032f0801808019510f7000804c08003e50cc49880480355f8003c021d20005a080004908002dd0aebc50026080154100d520801e08021af001324803c0b5234009ac07b18008c08009e300c9a080102bd7c00186,
  0xa625dc001e08002e7c4eed0801eaf17b4002c041a74001608007cd0042f080e413a0b8000616455c002008001f3200a9480b208250eb000108823408000350b3670802084b27000542ab888000a0801a03036924800202e09000d20800b8d67c0b4802a061df8015008314e100006880100a58b8001a0d393c003cd5ac3c00b46701ec001e02cd080066080292300081480e402006c0058c1c56c00ea08000710457b0802008002ef3eb55080100830a910008708026218e84003408865430000b480541af8a400600800239043e5482a2c7253000e20921e4003c081f5c10016bc80c60b839800960269640230085e873000274802a09035800460c86f400aa05c0a8007006d068008408045f7007f20804202324400200804409000ebc804e08000ad08002b30169410094091368005467c290001a,
  0x8003f5069aa0801e08001df02ac4c80846f3e2c001604ca100074083def10003e8800a080300d05669480c62392c8031a01c8d400241be044007e03a210000a080088303df44803008020c500dddc802408f7e4006e04a72800e804e1380276080563900191481160928ffb000010807c1d9bf8000c0d9b60005a08029ed000ffc808c02dfec001219907000960313b400063bc008003608006d902eb1480300807a4b00076c817420c1a400e208013c3036000802a523f8c00843fb3ac001497852c00e40c344c005205f850004401bd7800220800397050e5c81d6261b48003008022210039e8802415eef0004c0955639000018833e080366b0017e4802e0801d7501158081020d7cac01080809271008e14805603ca40004008012b916c4408078036c300026080191b00e9848018080b07b002fa48004,
  0x18b090001295f9fc01603680c40288080094d0e0b8c842c080018506438c8066152c280086080135d008edc8078776ad4001808524c300010c802a080914f0040d88012085af85000074803c0208c4000a2d46f8002a43209c0102074c10003c0996a8f00001880180f5b3800020804dcf008e848064092bec001a0801fe101f1a8800cc6d3f000060805cc900179c808408856a300006480120947127000038801e0801e7108a184806054962c006c08629c000608003b9011c08802e080112d10d01c803cc97e24003c090d26f00005480560800f17028b40801808132af0013908262d64d2400060800a750891c0802a20e25400740808233000b7483d0082a8d1000c3c808602fa38009a0203ac003211a140001e8c6bac001c08085d500daac808614ef40000a5cb20c000e0874a230001308106080038f00c60c801e080033b0439688014,
  0x1810b4000c1dbafc00760af0500096271884006e080357700066881ba09776b900000c801a0905503000020802e08003ad01cefc801a0808b9300a550801608006f70a3bb480200a55a4001e080c5c300111880360800b7b0366c480060813435000110806a0827427000294805a080027700b3888054acca4000320804643010c3c80400afa3400320802417005dc8800c080004908000fb092fe1006c08c698048a1a91cc001808016f70022bc801a048df000366e618c007c8d96e4003c08049ab0009848068081906700009480d00800133080028301755d02520801391002be08054082fdf10001c8800208010f3007684801c165a14007202cbf800aa10002590670cc807e080079d050188809a0800425026ea4801a1a6ae0001802e5d0002e08105e90000fc806e248b8800480801933001298801ca44330000608005c90066cc80960805b1f0004f880084f235800120807a7d000dac802a,
  0x8008530521d48004080018d37cfa480246f6e7c005404c80c00ae77aa2000f006b1000098080812f000370805e080c0d9004d4c80240802e1f002d3c800c080222509fe1c800c08027350009cc8050113ca4000663119000161f464c001e0db108001a080034700c4dc80600634c40096133178002e080051b0e8f448122080490300309884f801e448000c0816e070022c080366a5a9c002e1e8cb800300818b930001088048d5f678001e080877100e6ac8050163c24009009b141100001c807c3dd4cc000614d9d80032086b87b00002c80400856bc007808003df60e544805a08002a1006780800808001cd1510308028080138b0afaa0801e080009d05256c803c0802b9700056480080801faf0023bc803c05185400541ac19400ee0800e4b00a6e0801201d21401560800047080031d033091019e06de2402ca4a19c0000e02578c00a8,
  0x80125f03703c80520800cb30220e08008080121d017c508030033af0007c151ed8007408011a7000d3081ba29967c00146da9840018080b2c30007fc805e0800fad040d28807214e9a4005673b368008813b3a80014080011b29434080120805c6f028a5c80160800a3d4cf5f08018076a40003c080002b0f04f881100800a613e4928807008197bd0005b8803008002dd07fe188012166b540072080723b0182a080aa0800e4b00142c817e080195b0427b080142a5308003a68841c002419b60c02e468b88c02dc0801a8704d24c804608002578a94e0806602df8400062be048006808335110001a8800c08133690000e0802248711c001a0800b5d034d68806a0809463000744806e0814be7002c388022b6868c002cb3392400460800277065eb080780425a0002408001cf009378802608007c900272c802e0807f61013ad0800c01b28800180a0e78001a,
  0x49f8d4004e1a76100022caf1c40096080002f08001af586e010116129014001c08852f100003c808608298cd0000b08036083b6bf00005c80226f2a6000260802b310006f4800a080006d048a80802601c5c400041e4314007408062a500089c804c611c04009e080027708003b300eff100a29fdff400dc08350fb0006fc815808018490231dc82f23cb8e000200801a89009c20802e0dc17c0020082eb1100004c806a0800c0b01485080d808003a90f1f8082940889be50000d880447fab1000060801b59002efc800c1740bc000a08006df1352b880125fb17c00c2080d16b002390801008005fb3533d08038080543b026aa08006080572300076c8012080336704d2d0805419c2e800940800f4f1f3ce08036127a1c0108037cd4009808011d70011e480460861c070000788044074060003c3631580036616f9c002e0802ae3007ce084340800515028b38803c053780007e,
  0x23eb7c002840fcbc0056080b2b70001c08036081b22700140c80280202140066068238003008312dd0003a8817408001bb02307080141000029460558821a08005fb08006a3002995005608008e9893408802e080d559004a1c800e0ee7b000160801ecb0038f4815608d4f0b000048804e2804c400027c8f68006c71e120005a021a0c00e408000b5032fbc81bc08018df01f2ec80ee0804159000e10805c29e6a800460c449400c80813ba900016c808e08045ad00a7a08012080a65d00da1c804267273800663cbe8c003c33255c008008007e1002dc480a008001af048054800615efb8001e081d07700054c8068c7742c002a0cf508004e088354005a080373f00083880480801ca501db7883a00804b1303cd0881500822dc50001c880cc08004cd005c1080de040d1c002a08c6b2700006080380ae3b00048057ee0000a08002773dc5fc800204d138001e,
  0x80fc37000108800608032f9000bf480188209d4001408055ed00089c803c0802a2500296c80420c3668003a2b674c009608014b1017da8804808002390aac58803228e25400a893b93c001608000350b7228800e2ee164002e0833e510000f0806c1d518800ae0813e650000e480c80800137011f9c807e080020900b8f081000813c990001508234080188f1e57d880508c742800063a790c00d80800ac13b17948076080029506e8e08078080016f2ad4d0800e2c69cc00947e44c400b60d54000030464ce000e4087c8f700005880180805171000e4880467cf7ac000c68c5bc001808465e30000cc806011ba640042080d355005550809808013ff06ba2080100a074000960e64b4002c12952c004c308b74012c0ee0a402b408001b701e26c808208001c905cee0826c08003dfaabb08800a08015410918fc80120800be91e3ab0800e080ae4d008104803c,
  0x82735b0000808060080006b08002690440c1008a65bdbc01080800989007c9484081c5044012608003cb017a408018080ff4d002c9080161053fc00c60803b450080588024080254f055e90801e08000fb0e145c801a080043f0048e0801008008ef04f38080082501b0005208005e7954e1c80a408034c902a16c8010080015106b79c80c608110c9000d68812e080351d00c5e480581a6a3c000c0800101080017f053c6500120b65500006080061133f81c8018080fb1700048c805024aec4001608011f5000ca8801e0800c91003534802a0822c370003a88080081ef8b0007a8851c0800277032840800c0952d47000028802207f794009c080067f00e48480bc45aff40150b8b3bc00cc4f35c400645def4c0006bee55800067196ac001e08021fb044160801808003d700939080240413e80002080b70d001eec807008001af035de4806008027e303681c804e08008a501d478802a086478700021c804e080031d2f85188060,
  0x8029e907cfb08018227fa00006080017b080036d01926d000c6ea54c000208283df00030880360f6d0c002810478400c8024904002208001c1015678807a0801fe101abdc8060080107b00ba2c80de438cb8010e080145900208c80b20800313080042500cbe9001205b2b4006608023f300f528801808229450000d8811c022ea0000408141a3002d4880060801ae3053e74800c5e5bdc000e16697802863db1d40260b1f8e400c4080b14d00015c80ba03dd1000021f636c002a08019490f5e1880540809cbb0004708042080e183000efc800a0802b4b014688806c08001e700b2e0805a080046300980481c21400b800020801567000cf480120827c79000bc0805208006ad00c99c801e0837d7b000060800e7371bc000a3e4210006e0e510c0034080240500a4c4800e27025000640800097155aa8803c0bbb90000e01af6c001e57f5c80024083e4910003b08078,
  0xbbc7e8007a035f84001c08003730045e480c00f61bc0026021560000c08108800160801813000a5c800c08002a1046ecc801e0850b5b00004880300800e95076c98803003a27800188a0a080014080064101769080120800907002d348046100002b080007109d68100120802e9d004074803c02e89c0072c2af0000121d82b4002408092ab00a20c802a042540010208006852c45f482c008428410001e4843e0800b29037e4080340849ea7000078801413c9f0001c339978001808003554eeb38800677b464000c0cbcdc002c1074ec003a24541800246dc5f0003c8d118800140803c7100aa9080660801b370386e48064080addb00666c80260878e5f000130804812bb0000460804fdb003cb4805451a9d40026080017f309880802e08036d102e34480d4080107900314c80160815df70001b080800803e1d006e5085be255bfc005a026de00028,
  0x685e24003c7c5d5c006c2ea64c00306aa964000c080082100390c800c5f04e400540804cfd01317c80b6080529300cc88801e6e8c640018080ad5f00124c80040800737027d7480901ed884019a0803f3d00e36080e4080078b007b9882ca08e4a0300001c801e0979d8000a08036e901a67c8012086929300003080421a1354003608003350419a0802a03419400fe0801e0b01c0d081a402c758018c08019a90760d080600851d9d000230800a080014b05e4ac80180803d2d064e8480180ab564003c22a3340024080010f594594803c0801f010077f480aa0801d350079f08004038bc8002a08183650000b48012053eb00036080144d08c2d480120fc120005028b040001e081277900094c8018081000100013c800a08001f7080038f036fc1006c080041b006198803c08001af15759080300800de71628d0803e65ee04019808490030000dc81f80847369000044810802645c0046,
  0x804e9101149480180809d6100176c802a28e5b002b202542c00160800fad56cf40800603996c0078b9b26c008c06407c002ec783300014025c5800400800815001cf8800221820c000c08023ad0f53a4800a0801003543678803e08133f70008cc803c0e4a940006b88aa800180800827001be8801c330e10003c0818167000eb8805c0b6fe0007608003730800527006655011a1000071d3fbc0828a080025f008fb480d608006d30256808092084f8e500023c83f041c474015002176c0060080058f007b6480060803067000b90800a0802195002db4801208000c7505a5880060b0274001e039f90004208003f105af3c8012080033706d0c8801e080721100e454800c0800eb7372fe48014080636d00206c801e083ff1d00005080040800259006a08805608034d300049c812011db9c00f0097ed5700001c80e2080635f001188806008001af6479b881700b487f700000881ce08002410066bc8040,
  0x8009a945d830803e0b9216d0000048166080127906949880ec19f7b0004608006797f06148032084e5830000408016080008b08006550387fd0036080052f976e48806208003290c42dc805817a624002006e25400f655d0d800a0080230302e4888108418f68006c0803eef00df20802c185ed800040800529756180804a042c9400c6080f11500262080462631e400840b6fc4005a08017410d6758800808025b103531880940801f7b02eaa080b00801c730c658084ea1903140002080b2c70081588024080027701d420801c05a46800021407940034080079d002e74803806929c0024080416b013354803608650170001488018a9095800100805c290002888024080035b080076d007501015808170e10001f080642644080018080004f08000b304dec9006c080008b080015b063d8100780800269009c9081da08000e908001c9016825032a05950800500801d4b00ec9880280597a8007408015d701045080660ecb040048,
  0xcf93001beb1c85c028808562cd000164800a,
]

theorem S0 : RSFrame.seg 52065107000000 52065107997436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000114510500144540055100145054014115514005504451145500100454005004101441000151005400505554000110101004454001140100104114554155100404050450105015444504001154514045154144514511445154545114145155154545555415155451545105504545155055055145545145505014505145514151551504155155455515515555554545155415155154155555555115455544505555144554145555505145545545154511145555555554514555555555554555555555555555555554555555554555555554555505555555555555555555545555555555455555555555555555515555555555555555555515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065106991808 0x0 D0 8040 = true := by decide +kernel

theorem F : RSFrame.finOK 52065107000000 52065108000000 52065107997436 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000114510500144540055100145054014115514005504451145500100454005004101441000151005400505554000110101004454001140100104114554155100404050450105015444504001154514045154144514511445154545114145155154545555415155451545105504545155055055145545145505014505145514151551504155155455515515555554545155415155154155555555115455544505555144554145555505145545545154511145555555554514555555555554555555555555555555554555555554555555554555505555555555555555555545555555555455555555555555555515555555555555555555515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065107 * 1000000 ≤ n → n < 52065108 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065107000000 52065106991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065107 <= b) (hhi : b < 52065108) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065107 52065108 RSData.cov b hb hlo hhi
