-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065184
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:02.145534+00:00
-- url     : https://prove2.me/submissions/27e8f451-c7c9-4b95-abd6-87490e9d7231

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065184. Every even n in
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
  0x806023001080835c0239c8012a080161521465c8054143ff4009e0800b5d1555d0802408006110078888034080076d38c520801208000650334a48092080edfb003e4880907caab80018080c07f0003588052081b02500125480141a53fc003c0819f430004b4803007064c002a29d71000580e5c20003008002f50800419013ec1004408004a300aec88358080055d005ce8803608001391124048560080085d146bdc801808000718449e4800a0816f7f0003a8801e080353b003fe4802a080074b02a19880800840f3f0002688028080138b002388800c0d3fe000080dcf3000220fe55c002608004cf03a700802a2dabd400280800e3b011a3c80061600b00050080165505b9d080427be99c00180f7bbc0036080198100283080301407d0003484d3c8000209a041f00001c80120fc160000c0801d41000c68804e513214001e0270d0001202830c002857f24c1622,
  0x8067df00044480800800223009554808208001cf079368802008048010005f8824c083d5d900022082e00800f0b0020a080500803e1103f3808090100001387d760c1d8969d500042111cb4000808006b9047a3480229f232800125702c400480801f49001884801e1473d8004205868c009008010c9106d1c800888c7b4008a04dce00016082332700012c80980800eb9017a04800a0801e4d1809f080140b2198008a19274c001208032750010108096192284004808051250104b4804e080020b785a3880fa03c08401d60800e9b29d05880fc080021d0fef608052034a6400980826725000de4801e0ac1b0000408014212eecd8805a0803ebd00075c81443ebcbc012c09f018d00000c827c80586c0048080023b797a0c802a0800989048f7880200801ec700761880301eb6980012080a8d700215c80340b1024005a0802831039a68800208000c1018e54800ab167200030,
  0x959100092025954005448ee9402f8081ae9d00054c815e5606c800540800d03005750802408010930b2ec88042080005308001250a6c0d003c08020b9008084812608182ed001b2080221b2904000c08038710367a4804e0822d090002e880b60804fbb00319c80460805e2101d3d08080080033700a4f08006b7f55400785e74f4003608484c10000b881f04a78e8000808018e51b5108804c12ca80000e06ceec00beb6c0e800060800175014184800c036c540044a7b4a4011e080009502d90085d0081ff0d0004208050051bc0000a0819955001cbc800808053ff00391c801c22a34c0006080420701d958801a08002ef44fb24802a18c8300048771d40001e09bb4c0006080046322da088004058d70009208013f9007cc480762c08e0002c1c1ca8003a0803f6502ff9480c2080052932c77081680801ab10023c080101c1a60005a080ddf5000d5c8018,
  0x8005d1033cd8809c08005db112830804e08022db0007748056080035fc9320883d853822800340b5590008a08000a30a8ef4805a0816e07001098801a0801d3501a80c80280800b890019d480721f8fc0003608001af0ab4ec807808008dd91eb4c80080805f11009e0c80700802e1f000a2c80420819acf000090800e081bae7001cdc805a0279e00070080c96b0002408170081fa35000b2081a40800a1f0031b8802808200630000d880c6025bfc00181dfc64000e09ddda3000010804608003fd033ef4804208065ff0210608006080061700c42c800808f729100005c809a5e81b000f00821ca1000150806c04a8f80096080010f01cee4809e0801159015e9082687330e0004a6f7a3c0022081a083000108802004c508002225131c00180800a7f6a4c04808a0800c95001e00803208076c300033480844b452c001c08005151fe2948002083e2810000588066080321d03b534803614da6000224565340066,
  0x561780062080442902ff0c8012082d139000050805e08040db05088c813ab228600040022f20001208000bf026304800e0807fcf000760801e86a8cc002808003cb0befbc80360800fad01180880de080122b1b16ec817c0a7774043802ce3402fa4400f000060818b9f00097c80040800259a3ef24801a0ab7780070081b9f7000bb88008082d4bd000628806a080721100906c8018dc1bd400c0087c5250000b480300807e410060fc802c0811813001de4800c0804bb5005234800a080735b017b50800e01ecf4001e08044d7000f58800a080089f03264c806008ad8c000e08d8d27000068805e08c56950000848044080cce500035c803a0800655006c30811408000a3045e888266c15b84009a52ab68001a0801837040a44800c01e80c003c08003ad05305c80220bed400090080021d009ea080480800043694290803002a0f0000c14c32800da1369540022080038f045c60800c,
  0x8081af0033d08190080107304d4308026080002f04d47c80482b7c54006a541080007e4285a401f40800b2901cf548244080035586948482ca0800935088380804a0800b89002a7c807002e014005486378400320701000004080476f01423880020904b40024080574d00080c803408024fb02b08c80440806e1500328c801e05fc80007808486dd000230800a080106915066c8012080049d200bc880d280aec40014022a540108084cc81000094803401a4fc01e620a37800086b63080036080127323b78c80124634f80012080305500b59c80880800f174abe5485300800bf501809481cc080ca7f00291c800208058c700e828801005bf68000e05bbd4008805562c0018080062b511794807808256e1000e348026085173700004080280800df310863080020713b40040080010708002b30152c50002080004f0a6ce8804eac9d2c000cd8ebcc004e2595580010,
  0x256bb00160acc59001ce0d281c03b408001a505424c807e49d550002a03fad4003c08215f500111c8078080304000c080043f2086ec801408054fd0259dc8052040110004202ee3c000808001af020fec807e08004932bcd808042085f7bf00008c80660800083081ef0800a08b644003808039010035b48084093044001c0e2a6400140c3095d000004802a080c24d000eb0809002cad00012080e4170008b4807e0808e7500aed080e80804bbf014820803e02fe3c00de0808fad003518801c32d7b00030080302900e1f08386080130d0322fc80dc080f4a300197480e606ea8002b80e5fd000ba08e444001c08003f1013f8c804e0801d3504c9c88012044184000204cae0004e02187400109146ac001402f884002808004bd005bbc80060800665022560804a08009050c3c6480a6080e575004380803ca83e2800360800133033f248026,
  0xa9048000100f2b20001e04e08400a808012cd316d7c801460538c00281b7c74003849d59c00540622cc00d22cb52000d808001f300a6d08058080047f08006f70063c1002a03b0ac00426d9ea8000230a14400467664880062189a0c003a080326b085620801e23c61c000c08006f1149a9c8018080417b000abc80723f244800380236980046820df400d808002a101fc5c86620da6f800a808220c30004288028080003b080059f044a190006243c3c00fe080015d9960e0801c08007b5064398800e0800d3f00151480066886c00082080a577000744800c080135d0883148050080006d381d7c801208002d703e120803a081c7330002ac800e0800c950b57f08066080181d0043dc803c08049ab0011cc8004084974d0000fc800208007ed03160080520800d212c5194806e0d2f8001f24eb34400040808cad00168c805603b0380016080052700f0fc8026,
  0x205400016080017508002830811bd001208013f3001350804208027e30040bc80560541c0002830d5f0026c0e808800d62d90e4007e080a8c10032d0807408005db7ad6b8805e081e5890018fc815808061f100086c827c080233505b7e48006072358002208985c0060085d53f00003c8080080ca6900338c8034698b7401700800805798e248072081b54d0015f8800a0824bf500075c8078425cf400080297d4000a407f40003c23467800480800ddb008838802608006175de864801c0800c618dea84800c08000b50c97d480360801ac90eba70800643829400780512ac0078080065b00639c802a080028305d33080080801fbb0015e0805a08034e106064480768537400002036ca400280800fe909789c804e080bc330006f080240804e950094f88036081045d004644810e1e6300016a0809e0b00238c832419fa74015c0cace400a608031c7000c60806e08031f706d4248042,
  0xf9804009601b85800600802795080dd8802c080055d01ff0083540301b802d00804dd703269880600809521004f888046080076d002db480cc12e3c40032080036d03b0508010080061f0694b0800c08009850af908800c0806fe9014160806c02f5980066047604018c1b498c0116037b08004008038dd00b0e8800c080022d08002ab008e2100384ccd90002ac11c5c001208000fb04076880120816b0d000164804008027af0a01dc80a2088c42b000030810a6dcd2400e802298c007e7344f001b008003f50be410834a070de4002ed649a00056106d9c0006080089f0029688012081e121001114805e162918006240789c007c07afdc002409bab400680850039000194806c0b9645700000482ce387840002c0eb628004c767eb000982dcd60006408027550044888026080031d0283ac8004080793f008184800e0800eb10017188054,
  0x800f250e49448030085466b000074802ad7d36803b4087f9490000708264080042503c3e8803042a168002808007c950857880180c27d8003c2050b000300800dd30a8750805a08341db00074480303e715c000c0d2474000e0573580024080380505b04080120800c9109b0bc80220800599003558803c08045ef000360804808021dd07c7d0801e08006650053048054da2734003e08004a90c7c908034030ca801860832a1100005480c8080bfe30037cc835e08000e91810b0848808025ab03286080300800517124fc080580816f610000f0800c08029e90224288048049c680006366ec40020080673f001d84807e03d1e000180801c4f000890800c08091d9000728801808c558002a0a490c000408002950363cc807e080031db040f08008080146b01c9c0800608073df001f2480a0080317308265c8024080a17d00b0f480960800dbd02a300804a08046b1005a1c806cd5700c000a0800aed049c80801e,
  0x7084c005e08d5d0009044ee300014025588003c2434d0004e080720700350c80d008053b9007554803808018f5054e2480d20802b2700a8808064080025908004bd010b19008a08001e700af74802a02ee900044091be8004e080016f0411a4802808017e90042cc80021cb5a8002404a71000540d9d98018608065ff00236c80a20801aad09e158810c65508001100802597011ba08004075e280018adcaa8005a080020b00d6bc806e3833780358080e8bd006498803201d584001e0a475800220800f67268cec80b0080008b08003b30394ad00226e3e20000699102c01325ae73000120800097080010d072fcd00b608009859ad4a081e008061570063a0801c0278b800060835e310000e4801e121b600084d7c8c8006c080213501b3c0806608000e9010f2c800c4a2134003891ff0c0078131314000a030a68002008006071c9f58801e,
  0x803119093bc080be080015b00a794806e0810c1f0001b88004070fe0001a080024136bbf480220519a8001892710800204bb24800040806c55001110801a0800fef5811dc800408002ab005d54801808000fb080017b02b5cd00560800a31023f18803c08c5ce1000020804208013d517f534804608005fb011a3080f004fbf0000e0bd0943000004800403d59c00860293c000640803b7101879880d20802a6b005a54836e0c3c0803a0046e18004205eddc001e02af1800361f398c004a06374800120801d4b001d9c800c0806b0f009e6c80281797fc0002080019102a9288042356efc003608004450314c8808a08005fb1f9bec801008004cf00dc44805a080019957213080020801f9100e204808208000e503ff48804a1282e40118221b14006008088eb0003fc8062098a4000a60874cbf00017480080862ee50000448042080016f3b8d20804c0eb3c801081126380236,
  0x4f7d800464e81cc004a08002c59946a8800408000b308000ef31746101c40800cc7001c78829e0be92c00ea08013d9005148800e21d8dc00120ce6f8005407b920004604655400380cd94c01080803ffd004edc8010093b3400020800c730014b080160802ddf060bac801e05fda800a80800bb9004a2880e6080159b00580480a827734c00de0809c110021a080880810523000150800c20d258000e0802b97002cd480c4029ff4004408060bf021e8c80480273bc000c08011a106d5bc800a049ad00042415494000c420aa4001e08000f108003c7017869011678d0f4005408000953e7994823a0800709023210842a0936ccd00000c80de08000bf08000e30286e1003008000c701ca40801808001b7080025906d5f1000c422aa8002608063b300776c803008244d3000ab4803c0caef4005e0f1b78001e08005c9a548b48042526638001810e858001a06ae64005a,
  0x8001d300a58080040822645000828802433b31000420804c5702262c800e08005ad41c0b0805e0ba474003824607c001605ed580012080023308002e3007efd002008000ad080010701c5d50076103758011a1eec7c003020cfdc006805203c01489287f4003608befab0000a88180044ec8002408005d5126540812205eb5c002208517fd000318805c08000c5251200801288c424005408003970dce04801206bb7000220df314005608218ed0000a080123d559c006a080074bc35418802408025bd01ad6080785c1ed000d40e6af803d0080e7cd005da880020dba2400127c888000d6033d8c00140804df90050cc815608004550970008088728fd0000c065b38004e08017e100a62c81ce1142a0026c036b98000a2cb32c001a083a87900058080183fd190003a080bdef000fb4801e0800e2f1f9320801e08003376e571c800e,
  0x80517101a19080140800407099ad880721446f400280852ed900018c802c08001cf0248e4803c08020e3092ef48184107ebc00b6080d015001b50800c0800e350054588018377f38000408756d30000c08006080085f01670480561c355803700801c9902440883ba0800dab003e6480f612091800060a026c00b408001fd080035900fbf5000e080042d00dbe880880800be901ace8800c0800853024390802608012c110fb4480363e9bd8000a5badcc000601fab80008169a98007001c8180002080011b0800151021e25000a1c96b000120803ec5003e9480080802291000a1c8042205568000608001c115ef3c808a080e2af002bd8803c0e00e0004c08077ad0004088038019a7800284e61c8003e08004a329b3ac80580800a3979bef4836808000d3103f948156080d661001de080c608000fb22c55c81de22fa88003c91776000500ca58002a00430c0004c0547980014,
  0x80028d02f6f480060bd9c0000c080684b000678800208008c3006b0c8054027d4c002e080020b0209a0813e0801a69000b1c81b8106354008a08009430163a08054081fe49001528804608080d700f8f4800608099bf00f1e08078080891b009c90802c0ab2d800d00801f7b06e088801208001af1355c480620800c771a5490800606866c00540803b450007cc83ea08007090295b881440fe80001140800fa7018128800c080008b0700c0802e080064d016014802008008a50ce41480220f2ca0001802cbb000420801c7319059c80501abfcc0028080756b00075c806c080026908005e70081e5000c1ac4fc003608000e30372608078a9e6300014136a0800240802359002c80805e08068110002dc80fc0351240014080332b01d45c843608002e70206b883ba08012af00843c807457267400220801b6500154880120801675005a3c80180800fe903e49c80740312f4002a080049d005ba880a808022a303bd088004,
  0x800dc710e2208042afdf54005e32436000322ae21c02700801ca500b5ac808e08001b7034e00824c034bd8007408ace53000080800c65c318001c0801ebb0019b080020812f4f001f0480400810e8b0000fc803c18bd6c00540887589000024806e09439270000108028080059300cf60819208006cd12e814805408001390101ac80a84488fc0066022bd800ae38d57c00145515240024185b0c0004080148d003b048092513680016808007db0381708252080083f001d54800a14bdb8000c2acba0000c0800dd50010f880260c5d64002208006d3008e38801e08031b10006e480920807dbd000398805808013ff02f95880b0048bd80078223bf800a608001d30dbb64803e080ea6d003590806c08030d10004d8808a080594d000f5c831803f6c400a2097bc43000010801c0801bc5086178801208004a94fbccc807202a570000c0846d801440800493066a508042,
  0x87a617000028800a1ec3b400780763a400184167cc001401eee4001e080017b00e020804c140b68004840f338015208003372c3b0c82640803e4100748c804c08cecbd000024823c080094d023dac81420800e5d023a4881ca157d54005e08008dd1702f88042080006b028a64802c0808c81004f1c80720806db7000368801808001f70800617010c5900160801931006b7c80a40800a4900881c80066907e8005a0802717007e74802201f980002c0802a6501ef68802e080015d01bfcc80185dd44c002a0801835015cd8812c77aed002de0f0cd4011a075d0000be3cae2400680801997016f4c802809e904015e05037803ba033f64002259e1d0001a5cf36c000c3e9d74000a080016f00e3d080480802fdd07fb00801a0605b4000408051cb008e14801e080094d002ad88002070114001c1c095c000c04cf5c00360327d80014,
  0x29c1c00020248d800760800529003a748006081c50b00129080f60800b2d0166d4800cd28d3c003220b568011e0802479000dec80363d470000300801c551d24a0805abaf9b4000e08012c1010a508022b8028400c20801543000db88294023f6005ee081b623001edc800430c96c0030080064d097764802a080038f045288804203f534000208055790102408046156654000c080245f0335c48050406de4001cb381c4002008029ed0005e4805e757f08003c080035520469080540800ffd0323588002080be9f003d0c8018080084100dbf480428cc830001cd12de8002a080090707629c8042080061100b2208012086f0bb0001ec805410b204003010fa7c0026025478002e04acc4006208006a30550588034089324100006082660802fc300435480041405a40056080058f0075a0800a3c3984001e0242d00038048e600114,
  0x559878000808052bb0012e880722968fc007808000e9010ae482c2083d9e70004b080de08320f300041483f008007bb916c5c824601cb18001a08001073fe624800a0887d2700006080060808d0d0015248032031bb000240b0a680004080580d0236a0801408001cf8e57e8802e080017b0f648c80b6039f500060754f300036156ca4004206e0c00004081f139001668802a0b9e5c00443716ec002a0849111000038805a15203c009403c264014c080078d01973c8166080fe9b0005b8800c0800ae700a2f0806e08005d1004964800608001b104a58880520800bdd0e6d6c80023c292002b80a93d000181da68000d80304d0030c26eaf8001c08005110a9f80802a09810c003e1cc45000169f24fc006e0801db3091c7880060800d3f0b5d2480400850be10000e4808c7bc4e4001018d224004820e86c002008028bb002d748004,
  0x4a2d94019808002c500929483f2126b180052201234000e04eb08003c26ce30000a6d6a1c0020080b7cb0007e4802207c2a8002c080035fb59700804608032750106d48020080631d016f94807202d830005a030b2c0010080028704fac4803c2379cc011a1d02b0009814792000360800fd300154c801807387c00100800a6f02096480481b3f3c00080819be900028c8190080100f001a1c801492af34005a01b2c800100dd058002c51fe30006a08022e10027b4801401ab84003608010a306cb18862e5c4504001e6371d0005c080e48f0003b880d20800c251090cc81de490458006c08006f7007fe080247daee80030253b78005c1e458000540653a80006297f1c0012080018d08004cf00f599001644d63c006803b92c00160804ed70007808008080006b08000c589cdb1006008050b7036350801c,
  0x2b61401fa09e62530000088150180658002208002f5033444802c08000473f0b4480640801ead012f9c8024117bac00420800059091218808a39345c0024080094f0062648006283e9000060800fa70015cc809608d2367000078804a154aa400400800313057e1c800e0b0098001608023a7053394803608004a93a245080720ba3e400bc0802969009164806408016d90085d4802a3bb15800300800653055fc880365d05f400060801105003a20803248ddfc0048ad41b402880801d89000bcc80d2754d38000a467904005a08018df016350801408015d700e7b8807052fd58005a08000c1080044f04c0450002133ab00030943bb000160800649019374805a0804c01000f3080320800af31d31a48166420300018e080c13300823c800a080009701df10802008519000160824b1d000e9480080802b27003284806a0806785022c80800c03e328018e080ba7d0034348088,
  0xb8d9ac005a06ac800038080183b000ad082621d2f5c000e080121f081f50801e08000c508001190b572d004808004eb057bd4800c08012230cef0c800c03151c005e0800a3d00b118806608f96d300003c805408004690039cc81b60800281013a5881980ffd98002609d7bc03160695d000021196bc002a080045d0061188016082a4d300005480140832b5d0006d48022046800007408001750800269028a090024080051b059dd08066065624001e44fbb800fa08214d300039c80604652dc021c085cbe5000174810a080059954569880820e0154001808003c7037c8c800e0800fd9024c08803403477000600802e330176108002261afc003411250c001a080343701f2708018114980000408030bf00b9e88122070cac009608001fd0261f8821401de20008c295a18026a08090b9001fe48016051b5800440831ac30002c0801608006c503555c802c0802cef0040cc80d0,
  0x9f7bc005608007db09a4c0807c035fb8054608688c00c693c8100012081e1f3000bf4806e443b300004082abff0006a8801411e480006438ed88001a080568f00206c804810d804006008010f348625480180803e2f001e1c800c29081c00186eae5c0150080232f0007c4808208005ab00538880680800653502fe8804249db6400300829fa100078480580801d690c74ac80020804b4902dad080280838e030004e08044081d2cf000118801c083715d0002a08072086fdc00f80800a7b0106e4808e08024f50131d0809e08008db004844804e24bb88002e080010d018edc80c22dd3580064080844700bf1080020840f4b0005b4801e6e39300124080051b00307880f856be68020208002a5cf629482480800e5900dedc81a82296bc002082baac001208e54c3000010801e07e3a4002e080556300418880240804faf0015f0806086d7b00018080010f0378608036,
  0x593b3000420822ec001008010c901647c8032080078d003bd880940bc040003605bd1c00480802c410043ec8060402aa40054080b21f000774800826d83c003408021f501266c802432efec0048080a93700d7f4800608096cb00a080802c08326d70006f8804e0fdda4000a0800565028de88078080008b10c908800801a728001608000f10175d4805408700e1000024804e2af618056aa6f92c03980812fcd0003ec80d8080684b00034480782f2ffc005e080630d00805880140801079001580803c0a093410000088034042ea0003254bd34004008034e10008dc8038080a37900238c80041c167c00321dfe6000100804f07022740800c8e6f6800740973400064080ac63003ee8805477979000800800b110257b0800c0daa88007e085ad5b0002d4806a080156b0020e8805611ebbc00643cf4ec00d4676cdc0016080b8670040e0805a,
  0x80bdb30002ac8026022e20001208217f900040480041867ec004e08000a308000b3081df9001e083cc2500003c809808004cf1db8dc80d20556a804a408013570314c0837e08007f7050ffc80043e0d54000c0800b1506075c8032be2940001c080219700121880ba2844b4007e0813a3f000348800c4bc90000240800fa7001b78802a080030103ff84801408000ef08001b103e86500842a259400060801d7d004a78802e080184d044d84809c0fd674004a10c10000040ea438001815f13800a24a169c0006196ba80008080004f080007104cd99001008054f7021bb880780801de100b598804e080007fa9b1bc8038c0d784005a17735800b801c1e8008c0fee90005204143c0018028f7400360405f0001e08008ad0bb464804e08001f306f5b8c03608006c531f4dc802408000e51b8064800803fbb402d0539fcc035409ead21000014811ac5e6e80024,
  0x37c5400d60800551043b0084ee080007f1cb2cc81721b9cc0003008001b70e1120800e0800223081afc801002c244002a084408f0002d080e07a669000040800c110c8ad880480a0de8000209de640016241f380030168f1800267dc51c029202cef8000e08006b900ad74806008004400040800bb900561c80300801f8509971480500800713001f7c8012622d300010080f2930009f08008049cc0007616ddfc00020c13d0000608009c704096c800a02b0500048082d2510001e080aa05459c01e46c00240030080371b003dec809209ba80018608042f10034cc81b40803c1100426c8488c1263400540eb6340018080346907ad2c800c021c7c00603b04d4000a0844707000078800c1f16a0001ea70fdc008a0800dfd00429080200800a7b022a508046082ee1d000054809c18125400180841d850002dc8078,
  0x803e630003fc800e080863900542080581bed90004eaa4894004e1f2d08000c080100300366080120800443005c04804a080540d0096088048080641500056880300804325000c28824c080486b003ca08096081e7430010f4800a02f760002a08036ad00417c802403cc8400180c84cc00387c00e400342b2fb40066084f90001a08163f7000194804c0808a4100053480084cce3400ac08027af00b6ac808008030550807d4847e191580012c108e88000606fa14000c13464c004e5b31b80024267060002408023b10cfaf8800e0b7d2400060fb1d0001c0804ad503520880a40aeeb0003a0a6dc4000e080d65d006be08054082742d000128806a080099b003834808c080569b000d6c813c080531500030c802a0800ae508f4c08008569f5000301ffb50000c08087770002f880462172e400da135b4800420802ccb032d1481a4,
  0x800ae7008954805a0801337017db080100f24300056082cac000608001f714fb1882440868c8d0000f08032080004908001513293bd00164fd64000800574400072080597b00497c804e0800527210c40829401e5d803e80804fd90196088024377400000c080430f024d3880320800107080077900e02500180800a7b90c274801c04b06c004e080017b00f780802c08011a52ab9c880720802db3003704800a0800c7301f35080020803dcf0113b4801608001c1080037104230100060593c4002408043f900717c80c808016c30653e48058081230b0000fc8042050d18008403e3a00116080010104cb4c807e080006b0800071088e59026a4236a40028080094d117804801208182e1001950801e07038c00441c3cc4005a08001c101d078800a080013d0253d4800c0800d8109a7f480a8080025f098d9c80ea1a1fd8003c044eb003dad4d1b400180272bc002e090cf000420d15a400260802ae3002d2080b2,
  0x80895700226880a8081770d00139880d80800593003828835c09cfd001bc8ff1e802dc08004bd041a2080ae0811eed0004dc80fc90784c002a0800bfb0016788016080217300096c802c087157b00005c80280800e9b01bb0480381a378c002e080015d08002c5020329000c080a7ab001b00802403e3e8004a08001850225bc80120dac0000305bb9a00004080035900943880240802ed300051080a2080007f08004e1058fd5003002ffc40006080215904f8608096c3c8f40024080b8210001a4837408006a3010994813604969805a00800acf2835a8809008000c15b11788014cc31900028080008308001a5218a0100322937ec0006035b90003c0806f8f0037588004040ad000360817df100009c8008080163900535c801e0814281000848801e080370700cf44805eb828a0003008007eb86d9008056030c74002a059600004680111400262ed738009008082f1000308801008045af0006d880c2,
  0x800a1f03c0fc802a0bf32800e014a62800ba0813997003cc480420818695002800801605befc003e0803ee1010208801208018ad00deec803a0704400036080085f4592ac802608000c505fa88801692531400a80a4b2c00bc0818bd500044c80540315a40060080033d00efec801c080366b000a44804208001d383aa50808a20a324007402247406120800f29031f30801607068c00620800277090ca08156100b6400040800b1109f05480060dd2e0007e080325d0010a48030a062b4008c022c1c0006080061f0ae760802208039b300c39c802c0c83473000004809406732c001408003010363bc80701589c4001e08afe37000018801a2dd06c000a08001378a08708018156a20006c1027c80018179e380026263884002a08002ef1bd6588012080521b001954801008006ad0058a4801a04c300003c0a119800280203e80078,
  0x8123d9001134801403d4740064080001308000c53e99f5005a082a677000228804a105f3400660800239057058801208156a700014c800c19b9dc0034bd37bc0006100006ba909f880b01c97f800300800aab15c448802425b8b00082106a64002a3d222800c60b8554031a080017badb0a8807e11705c00060515b0004e08f1c8d00001c80309ed43c001c034494001a0803a2b0040b8804203e954003c2057ec017a0832c33000128814a08003ad003de48162071cc0005808000fb046b9080080800089188000801008001eb0a94a0804aa481bc004c07d21400782b2f6c0024081bb090001a4801265422800020816e410006f4801608001b1071538802a080038f04f5848014959c24009a080078b6251e88066080006109702c8066080546b001260800c080079dbf6a7880e60806283001bc48496082021b0001b0804808053b9007bc0805a01bd1400c0,
  0x989b9f000024801a044d400016aa95bc002a080042700414080180803a5b009c30800c3aa688004408003a108003fd011bd1001e080ac270011548016064848005008018d10683a8800c13ea3000124ee1d4001808001c10146b4802e8f08e0004e0800d0f007d4c8036154d28006c09e3400032080009708003df0686b501a49e807c0048097e7c01d2257220033e09605c01ec0800a490b1c7480362be5600022093bb1500000c800e2a9640004806fbf0001c080684d003b28801e02b8e4001211320800d2043b84003008008530473f48018082b33700006c80200800fb5001f4c80c601bb38003466d77000ce1ba8dc00a008001f33c0f3c803608004c1007c08800e08f18c0018b0fce4004ed98c8000be0801ec702a3b480b402592c00c608003cb0eca3081da08012fd0ba0b4810208000b50eb0c882760801307009dbc8090,
  0x96ea3800400807133017838801e084395b00018c803008001df007af4801a08010730d439880961bcbec002403f40c00c608004e100905880a2080510d00acfc800a08016e10071a0803c080160900c6a880120828fc7000594808a08000c1042450860808000c1017fe08186025bdc00280973f9900000c8038080055d00463c8004080327b01029c803608002876dba2080182028f00030080011b0800209013291001e100002f314bec806e0616e8009a08000a710b93c80ce03fcc8000c07c37000340803dcf000858804a083853f00046480340800ce511360480141287ac002a0825bfd000a90804604d1e4005608068630002d8803c0b41c0000c0d0a4800be08001010605f4805001f3c4003608012b507e560801c48619800480800e2f4018f880240800043080025f2087d100a8080010d0135c080420e303402b208000d39b986881708f30f801480ce74800307cf42802fc0801993001790808e,
  0x1547e4004011490c00140810c3d0003f4801c0523bc004e08000830cf6c0806e9302ec005e08024b501075880bc080191b00a75081506b20d00388080006106b400808c0806d990002388178080010f05ebd8801a0804e0500159480040b0fc4000c08029d500d584804862eb2400620c2bf0013003d350001e08017d5000aec8026080289f001a78803c159fd0004ebdb744001e080007fb7653880840803571001a3080b2c1bccc002618caa0000408026650058688048135e58001a02b624002808002dd0491c4805a0803a1f017d908050229f70000c107e88004221a88c046e01e1a8003aa2a9a4004e159228041a080020b08a03c802408000973ac434803808024f7017c14800c080c3d300050c80a608fd9730000488018060be800320696ac003c0823edb0001e4806c026ee4005e08008596b95c8802408002a5014cd08014,
  0x1dab8000060800c31001f0c801805a904000a0eded00138080118116b84083f008020510019e08032081ecdd00047c80100387b4004e0aa04000026e236c00040823e910002c4802408023350433bc803808094670020bc801e082341d00014080040800293009918800870c50800700801499004c3880080803b030043d88048278a980030b8bea8011806b448000c0810efb00018081d009782000246af6b80004080091d004170803e3b8bd400540803a4b00089c8108084706b00016c853e083a7c50001e0804809a23000421029b4005a085b77d0001988098080f5b7000578805a721f64001c0a3ca4004201b8b8006c08002dd0812a08020022ee0005e080157d00768c800c01b7ec00d40801b59010de4805208000d30800115014f4100ba48696c000201d52800647dd300001e2527440008081d3e70002bc8022080451301b750801a,
  0x8000950311b480580800c6101913480540c87b4006202f6c000c60806901000944801008056d50006e480185c8d04001e097ff800860c671c0142bee4c80132b37b9400360800e3b286cf8804aa482dc009a080015d080040f03f90100e41fcea801e008000dfb83ff882a0080b215000b28803008027e30043088044084e0d30001f0807e031744000a083f8a7000540804a51e2f4003608059ed002b4080700804f3f001560807808009430062d080689427a0006608021c102795c803c08044ab000b548048a36b94002a121388003630d06400060800419094a0080c60c015f90000048208757e6c01040800fa102902480a608a57190000308072118bb40050955414001e11ed3000580800971019aa080cc02b7580042080015108002cf041b2d004a0a365d5000010803c36d4f80088039648044c022330005e0f930c000e10dde8003c,
  0x802ccb002798801c056f40000e0983e1500001c8054080274d00331480720cdaf8002a1c2e140096097d1800460e65a4001e722eb0002c0809b450062d8801e0802a130291c4804c18ed6c002602c378000c0800c07a573c08010b117a00008080625f0003108072080109300cf748060082169b000f3480280800af109411c801a0800bb70fe348804222018c01540802c390031ec802ca77824007c0800469003654804a0c4738009c3b5ae00010032100010a48484c029817d7a4009e0844d89000380810c080043f249618802c049190017a495b54002802f8a4002a09e62800184dcce8001e08000d3023a9c801e0802fc30270f0801e08003ad11fcdc802c0800f7f109ae4802abad8b8007e08012413f972480a209c098011819ada800a808053e9008d18801408001070800239027101003639e3b400284023fc0074,
  0x812a370004a88016133c74024c0c744c042808030a3015b5c801208003d138c7508040023d30003812f200006403cca8001e08043cf004344809008177b50006fc82663bc7d0001e08019db00695c803401dd6c0014080033d038af4801608012cd0033d8809c080520900a7a0800e02278c002403d3640006080011b0186d08036080138b1d4e5c80423dd780001e080281f00146c80040800b8d00240c806075018c001208ef923000048803ea2dcac009a080933d00484884bc08003a9b0667080540800133080023b016609008a02696400081d216c004608044f900e538800e08002950a208c8042c53e88003c0800557013c40806c0809cd9004198806009441800300801369316648806608036cd00262c81c008001cf00b76c80c60800af3021cf0800e0803167000c7c802e40a44800680801b231ad77880121b7d8c00160811c3b0039d8807209303c00c20802c77017e10803c,
  0x800035176d78805437e6300006098a0c004e080091d4e1c9881ca0800679a3f174813808002cf047ef4805858122c001808001b100c7d4801408097150003bc809a02e0c8003e08054b300b4648046080141b002d0080020804bb500091482880411f4029e0803f91045e70806e080047f0203b4800408001b708003a100917500a40807ead00bfbc80a02dd134007e5d4fc8004448f340001608040df00131480080800419111484801608025ab070ab880060812c4900074480300809073001d04803e0803ec5055cd081120318fc03020e817800100223f8008a0382a4009015402c0008080004f04874c80ca077370012008036b90040b0801299462c000e0535f000c0c2cf5001f07800f000020811fd10007b480c4081317b00018c800e0800335030e9880240800815718d80800408013bb01807880200449c8006c08001e7059720801209004c007c0451a4000e,
  0x81352b00059080160de4d4002c0820437000254803408a5ab100003c802608006175f0bd8802412db50001c029ad8006e08003f5027eb4816e08004e1016000806003f7c0008a02101c024cb3e5340480080ce6500016480580801e7101e474802608105f1000838800a02cae4001e26b5a8003608078dd00399c80020816fa90007d88088216a38003017bcc800840cfc6000620c37b400046c20ac005c2786cc003a08017f50b9538807409b6800010080051b0f9720806008005fb9641a0801208073c90077048162590658002a31602c007408de14001803d204003c039ebc009a85f260002a0211ec01d0a283a4013083693403200274cc00ae08000c72528f080ee1193c400620f5ab000280818d570000c08002080346300a2bc80ac08002ab080035503290500146218fc004e080055d10e8208004,
  0x804ac50245d8802801e198003208009ef0128fc80120801cb500523080340802a1d000e58801a0801de112f8e48018439afc0084312cdc00a0026c4c003008001192cc42480260800095025490801635448c00c60a90380044101c50073001f9b000420a2a8cf00000c801e8ff2b0000e15838c00340f03fc000208020ed000a188042277564002a08113bd0025d080ca24cf9c006208001bb080031d01db7900220801ec50056dc800e0f2bb8004234a17c0022080411100b250809008b19bb000090803c2c3ef800200802345003418801008001f700eda88054b23dd000a808037f7000a208014080f4af00320880be080029506f09c801a08028db0007e8804208540bb00002c82620800b650bda80822402405800d019363801d002d03801660801a6b0018cc803008007d306d4ac803c6683ac000c11495400841f305c004a0e5a200018,
  0x80035b31d39c863c059344000c0800061074dd4807022fa04015e0800e5d002050800a21bba4001408016e101355c801cad952c002008036530006d480040816c670002348060a14684001805f57400484c5dec006e0803c850174f8804608002cf01a5a4807a90de8800301c2208000a0800ae70214bc80029b18e00066123074023e0802af10023b881820802eb700154481664a074800140801d890a62e080820802cff00a13480120805d190262c8822a0802f05018e748030080049d0a103c80580800a7f005514805434c50c000608030a30140a0800208232e70000d480060768b0002a5702ec00180878b2d00014c80ea0806113005dc880dc080064105f8808162080357d070d7c804255ae98020c08003d106d3a082143af60800320807e2900604480280a499d700000c810208000df028bc08060080090701998080fc41683800f8083810700014880041db3500014,
  0x8036d1073a20807208024f502d11c804c0800043080017f0627850008080189d109e94804c0800449c12594802a08065b900c55880440dee6000ae0800dd3002414801e3ebd0800161e55d400780273b4001a0803029000938801c1026c0001e0929c4001a08012790032b080280804b6d00a08080544a449801dc080531d00056086b21a04fc00d40256ac000c055774003a8b9ae8000c080006b0fcc90804808023f301c8608042080055107e6e4805a080002b1413d8801444ea80002a2e61e40012080177b18530880340803d9d001920806e080085d00662c801e34f0b800304b8368000a08008710025bc802c01a36c0010031d1c000e501580001c08000b5013878801408010390014e08006c42d340082080a98b0007b08146c36514000a08007c90dccb080b00800d13008e30801e0800b89001504801e08004634ca4288106080005302aa2c808a01a568000e,
  0x84720900038c803a080303700793880240866b3f0001208032080180725714c801021312c00360803d6f0018f08072080416b05253c822e0809463003b1085e82e0ce00012080281f001464802c08589010000d480220802b7b02fa60800e1e96a400a2067e4000180a4350005e08052730244d4800208001610d9310801208007cd9326a480460803173000660804454d828003a1701fc000608671a7000048802c080232701e5c08028080028d01fa7080865a862c006a08008c3065b50803c0809bf900208880020380a400a80841c810001ac808e6c6a380020d21e9800ba397a5403220ba090000c080107300e7788042514a94001a0800449010ee080120800d3f33569c81b4036f6c03d407256c001608023ad010e00801808013c3001350802408001a31750988026080033700c4dc801019e7ec00542fea94001a0801f85001c40804e021bbc0042080017500bde08060,
  0x8664405560ba3600012080009d080016102ef75003e082ad33000280805467ecb800b808001e70dcd28802c08001cd1f2c708082932a3c004408026b30035fc800a025ad0003c08004c10e35f880320804cfd0004c480ae03ff6800be083fa7300006c803c91be1c001a6300100052027b1c003c290d840060080052f006abc80140800907004924800608009fd085100805422c3580072080e01d0014ec8118080099b88013483c8033194048c0822c7500020c80040801ddb08f70c801401f4fc002e7a31f00042080028d01f6bc801408098c90021ac804ea2a3a8001e0801085032324804c08162a90007a480623030b0002e03faa4000e79928800240542b0000c08037490004d8800408000f114b110805401f128000c084ec490000f08054024ee80018080d55f0004988002051bbc000401f584005aca6c6800129df074005c,
  0x8004cfabb5b08098a099a0008a080b41300169c8010080065b1fba14800208085e10002a8800c0869c3700007080ca0810b8300141c80060800c910022b0805c02c668002808057a90002b8801a08d495700005c800a08054eb00e0a080320802b3300bbfc8004080007108001b7039205003e080415903728880460924bc7000024833c4f54ec01860807be9000648850a167cdc008c0815ee9000b5c801c08008bd122334802c08006490399c480180803aa900109c803c033f8c001852d75c000c08049e102776c800612e17000186d7bc0002e08183770009248008080b49d0069c48004525e1c001e0807879001d7080083b9c00001c080ac5b00a218801a550574001e080015b19634880180818df7001498803c320530005a08016ed12ff448070080026b1043ac80ea2fc2f8003c0803cbf000c9080240800161294f7880023a64ec001c06fc84004437469c003408003d7030a5c819a08044c9002cd880ae,
  0x80001fd395b8805808007eb050c288030080025703f408800c0800565002d90804243094400b408071510149648032573da0000608254d7000184801c08272e10004d480566607300006080298f002ffc804c07dc1c001e080028109aa10832c080716300c4a880a608247ff00036c81040803e410015d481bc085661500007481fc08005fb03b484800e080147122b05880181ca698000a139f740054080edc500213c80080800dbd03aad4800a080e02d000618804808020fb0077b88044080102512bbf0803408011a100db18801a01aa1400d6080226302716880ba0800059038ab48056080576d00fec88006084b1ff0001cc801e149380003c2536b800222315ac00e4040554026a3b0f880246080789700057c810230e8c800260801b37000acc802a0222680004081bd010000908272080008b03eddc80361101e00018080021d643a508090081b90d00079080120800fa3063d6c801e10b5300070,
  0x801f9101fa68802803f6d8004e082affb0004bc802a0817419000168800c7eb790001a081a77d0012f4806608000e9080019904e4d100a80d09a0028c0251e80192064efc00f6b614980056080058f05932480880706d4001e14e74000360993fcd00000c82940800d3f0105248026197ce0008210586400144733d4006a082bf01000060801e0800ed50072548038070a74010e6c9ab80018080c59b001958802e9f5cdc00083d6ce4000a022938004408000fb3053e0810213307c021c080022d00fcac836608006fbadb1f88006080101f000e14805e080094d003f9080560818517000164800a080a3730009308030080022d04e4b0809e08262450009ec810e0381f800b40800503279bb08046080f0a30008ac800c145fbc004210ec18003c080114504f1708014090818009008022a30310788034080135d0194a080180f1ad0005608015110012ec8096,
  0x8251650000c8807202de3c042a7af2b00140080076144a890811a0c7b73b00000480a8080d5350001f48034080d7cb000d2c803c02823c0038b4dff4007e0237a0000450e57800e621661c0046135f0000c8080023319abd08024088d9c100006880223a590c00500d6c24005a0800ec3003350806a028d94001a080428904ef98800408001a308001eb02d481001e101bec0012080dcdf002fa0800c134238004e9d2414004e0824abb0002d080360873fc900002480860801093056968806a2900dc01220557c000360806dcf008e8480dc03e0dc039e08015430011e083c0db49a000185eff300070080015b954b1080366c0fe4002c0877d5500007480521308a8004a05de2c00220801b3b035af0802a08001751e2274805a088120f000078800801b608000a080013709f5048024237d74004408675b3000034802a236bc0009c,
  0x801b6b003fe080760801aad004a3482b8080b9b7000354837e0802573042528801a0b231c0048080116302b4e480720d2ca00004087b3f5000048801408652fd00011080c408234b9000ee8800e0814a9700029c804608001af012780801a0807b190053248018464924001825a3ec009c0809fa3001cf4801e08e3d8002a30a354002208139b5000720800608002a1010464802c0807ce5007354806a080042705584881100802519049ce88016080619300c2948038080013302a6ac80220800b1b5f84e884ac02d9b00016080008910fd1c801a08254f50000d0809c08012cd0013188006080009d156ddc823425d91400b20e7a2000068b8f0c000208011a10016d080220806f9b000c3c804a62e678002a080076d00463c801c0953f400560807c31000ec0800a0800a1f00473480c6097e6000486bfbb0005a080259f00aa348104603bcc00061cef58008e080d991007cbc8030180000d9b4bdcc032,
  0xa5ccc000e063db800b408031450069e0803c0803c17000608809a08425e90000cc802608640e700011880640686a00018138bd00072100344008c023e54002805dccc00d2035a00000608000d33a9c14802c075a6400a608001f709483080960801c0900900c80420800a933274e0803e1eac9c022231982003d8080acaf0007908228097e1ab000020801cc62058000268b7ec00100802a8900daac805009824c001c3f67ec002c08000e9080010d023d7500280809cbf00f78c801202b020004a3a666c0082080009d08001cf07f0990006084594000c080071311ec2c8122081001b001fa08030c64a8000460815f3500198c804e0893fe5000048801836a6f8002a38b89c001488728400280e9e2c0012080083f46aad880ba080095902df6c8038080074b00467c800a806640001408008690aa2b880302806d800a0080205100b988814c,
  0x85b087000048801e0804fbb00492c801e0831067000060802410d718002a0801f5115dbcc80200802fa50008a481442cb2d40016080480b0031b0802a080135d03669c803c056664006208000c70800125050f010046080ea19002f94803e0800b57001778804c08000a704f320803c024c78004a0852c3100002c820408022b700316c8006025040000a4e68dc00380801ca300a2948016080016729ccd080660464ac00c60804c670005b880a80803d0d0057a880e610fd2403ba27d9d8022e0800f5b0038d4801c0800455d9b534800c01b1a400840812fe900018c804a4235e000a0020220004815eaf000263975dc001608005c903ff48805a080ce5100012c802c08013c3041dbc80220801367001e48800c08030c70280508072c3b6c4000608000712646c080260800727004334800a10aca0001a1b61f4003a08016c3000a38800208190970013e480100848dc000c08030b9026394800c,
  0xa91740190080727f0154a4800c081135700447c801e082a61f0000c080741ad268002a703274008a12c5f00004733c38009c0808249002fd0808a0c9e1c009c21fbf400920825dcb00014080ac434ad800b008006a10633b8816238cb1c001208000e508000e97c98e100640acb48000850f428006408000f1080010d167701000202356400b8080193300117c80680954140024080862f000b14804608015c5263bc8801a080069d0029a480160265c800e6080a0c900030480280800e1700870c806c406c4402d207d8f0013e06c7dc0028467364000e0517880004a1be000096d6c05c000c080065bcabcb481b8c677bc023a08001150121d8801c0f83a0003608146c50003b4803008099ad000bf4805409bc78700000c80263b7820000c0866bc9000098802208004bd02eb848042080002908000e5485a010060124440002a080187d04bd44802a,
  0xa88a08001e08003b30073948034081104d002184800208004cf01ebc08012080038b00a244800c0808771001dfc80dc5f103c0008080143b00607c801208056f30252b8805e080432500dca4801a0810c8d000ba881600800223012b888318080195b055c3883a20e5cbc006e080e3c50015988094080321d02b6b0802a08016eb12beec80200836e810001248004080045d5b5da480200d2064004e02fd980048080025108002ab011a59000c08004c103e95080760800b23005e7480fc0800a8500665480a20802fcf021ca8800808001a308001c907e909001235f0fc000a08011d7078d208008454b70003c314f38005a07666c000c05196400660807c930014c0807608003130868bc80b60832d4f0003f880ba66ba74007208003f1012950809c0802659023d0880280800209080037300739900482a532800022bc5a40030c6d784004e0cf03800840871c8d000050801e1df4d4005a0800137080046300d701007617cb4403b0,
  0x8002cf1005a8802623ad94003c080d9f7000374802a89fe30004608395390005ac80140829b870005d4801e08e7fa10000208036d39f540078080163d0612d4800c0801877220574800c08011ef0013cc8052080063d01c7d0824008009ef00be5085700e76f0002691a474000c02611c002a08003473848d880b808000fb021f78801e080007f0c417c803e08008db5a66d0802a081900900014c80060a5d773000010802e08009550072cc801a0806c73000280803411d978003e08025b1001ea480f6052b700036080799300309480060800a8b0b7fe8808408009770d57108006672a7c002e0800f47044d4880180800abd2363588078080201d005fb882f40831e4f0008408014082f6950000f88036093af7d00001c8124080094da74aa4812e087dd49000068801c08000ef24699081d608001f700724c8084a8a784000a30feb8008a08006d91e657c807a080b71d006280809408017ff008b38803ed8a6f4006a03c1380050,
  0x806d730085ec803c169224001a0807f4b00c688804c08000830800167024a81001ed1139c00066a489800260800eb702228c80700800cf70204cc80120830d510004c8805a082af4d00014480240b592c0078db80ac007214536801080801039073c38803008014b1033a68801e0800443034b0c80da075ba8005a0d8f5c00f401f0bc003c0802e0d031ee4801a079370002e084836b0001448056080161b0012e8805e0800af314951480800864f9d00004c8006978c20002e71586c00e609d56fd00000880120824cef0000bc809c11c3d4002e080003b1a5740806008097cd00d20080c20209b4001008010c11c4814807213c03801f2080051700eafc81fe080064909796883e40bacf0009608058a300579c8042080033d0059a080321f771c001843c874003608238eb00022080100800fa3077700801a0800bf500662c806a040128003008016bd00154880542a73b00084,
  0x80be5d000150804808000ad015ea0801e0b43fc000e2e17e800d0546408003c080046904377080e608035d50047b480ac08654c10000cc803822568c001857d904001005e3bc00141ca5fc004e080a795000f8880b4838ae00126088a3d9000094812057c8e4001207b79000f40c5a1800420804541003ec48084080006508006bb03d4dd0122307438004604671c03240846f6100036c80e403e00400d80410f40072059ec8001e1f49f400080800053080006d046605002203fac8000e080015b080065b00f7ad0046d1ebf0007a080041901c3f481f807463c003c08002a51379fc80120826d79000250801608225fd000174802603e708001c080bb1f000d2080680800223057290813e221aec00e4080051700337c814a080008b08000b5085a4901fe081e90d000154828292bfb8003a08022090d2ce4800c0807b71003b04806e0802dc5002570803a08008410061bc800c,
  0x8003b30116c480de080009702ac788014070ab000125aa69c004e0804855001630802a3523b4001603fc3000380802903078640804e09422c003c035bfc001e1a843000249866c8000a080015d104ed483ce08009ad0d9b0883060d650401ec056654002e08315d9000078800c0800a670293a0805008000a301a780802808000e955e4b080242fd558008c24c830005a1873f4008e0803ebf0069008018080017b044f10804208035bf004efc804a08036ad003fc8808208026b3000ccc801e1bc6a800260803d97001a848012088a5270000c8800a080f0f10010a480d201f1d0002c0800d3d84da9881300803ad5001e48839c0800655002a60801208003fd00a8fc80bc0a17ec0024080006103124c80100838189000384802008020ff000af4803436a88400a881e9ac030e9c68380082119bec00c2080026b0650c0800c027718000c0800f5300b8f08010,
  0x8016db001204801050fd84009605e218002a080009703be74803008000e30ac7c4803e0800df3001178801c080be7f0040b0813804caa000602abfa00042035b8c00d8198ad4008c2d65cc00488a7634004e49df6800ae0c72ed900000481780800a99005514824208016e1033358806a0801e0b049074824e01daf80028080026500da8880a4d514b0002a08012c1179ef4803a72e0b800240409800014080015d76c498803c080009572cbe0808808007f700591080aa080a7bf006cd4805a080051b03374880163066fc002024ff44001c566c04001e08016ed02dbe88008080215b0284388012175ce4006a0801e25010b60854c080127305b7e8805a53e4f40012275550003e0506a400360722a80094028f20000c3f2ad800507158e8005808013eb000f48801a19043c000a080c7a500135080060290dc00a8,
  0x60af800320803c6b00f11c8034080085d00b9dc804a49c35800400c1968000c080002b0d8ae0804e0803cbf03231c80f61fbdf8002608a6e8500001c802a0800a1311310880ae0800eb104c0848016080009708000b502d871009063225001280811e3d000640822e029314009a080023b011e50814c31e2d800d00801f9d068bf88012080008b080067902619d002c08222730010948010bb14e40014082e59b00006480ee60a72800a2021c3c005402c34c00ea0801ca5000858801a08003d7066b248130c6e58c002a080a0df0002d080e00b00b00006b5d63c00041e471c00924e3bf80048080153d26d8988150080ab0b00018881ce0804135059a74805214ebd800080807a0f002558800c2fc9e000840829b810000b8800408000e902d330820c0cdf1800f608002ab005374818a080cb09000df8806c0781e00008370df001960261b40008080129700182c8048,
  0x800fbb1d46d8809e0fb9e401c80800a490124fc84a20bd768003208000830eb65481f80cabbc001e03e8180036080019901405c804608002bd01ca10802c080074503b55880b20801ad500210c801e0802b9900106880180326e80012080151f02b014804208000ad0c6a8080480801cb7001d10808037c250002a08024bb02d49c807603225000060808861001224803604b5b800022f53b4001667ba6800080807e91002f08807008002830183d8805608010c100f86c807c3c3ce400f08f8ecc00c001b8f401022b91d00594437268005c0823ff9000250800c0806943000218803ab5d9f400080810ad700224c800c080388f004214806c0ab34c003a0faa7000380800071034cc08028080038f062310800e08009ef00c25c8054080017f929bb4809c0cb9b830000048034086b14014013b8fc00c6080187f000d0080f60804255001904804008001af080025700c5dd001e,
  0x80032b0223e0816408047ed0012f882bc08000711f66e0800c08002770165a880480836b8012208023bf0093f48172032a90002408342130003a880ba0841a2b00032481680800dfd01e6e480b008139400120897ab9000040800aba5a8401dc08026ef00103480061b3b680036080064d005f74804e461b60005a081443b000124801620f10000ae03bfdc003220c8c0016c0e11380006088fa5f000024800636ec100032080451300c37c825c8b9794018c0800aa9001884802c039f7c009c0800d01001844807c08023dd0089c4800e1de20800940801b370cc8d0817a08004e104f4f48282370de80020080085f03953880100800053080008302f4d9005098e3b8002a39358c00120884ac30000208010087e400036080065b2741ac809c071a9c00424340b8003e0804ded001eac800c4278c400b20802f7d0007e0803808004d500cef0810e44b76c0016,
  0x1c9580018542548005a1026bc0028026ed400362fa858000212a82c004008023f901e9b480307da144002007e2e400cc080048b01306480ae39ddb000160c8b5c003808121730002bc800a0800db75d1920804ebe37040014b56bf40022cf142800a2080673101293c80242d3714000c0a9d4c0042080023308002e7037e910020080745d0007d0832a08005c90b1f94853408000e3080043f0160c500340800d8b001ee480300805afb00033c800608000c1080010d084061001408005ab00a978800408004ff0653d08012230e74001808634690000248014080007fa4022480ae09cf49b0000088028186b58000c49cd7000120957add00000c8018080632f01302c800c080457f00d92c803608062ff02128881041469b000540816e050008d880a007ace800240804c7300a3e0802a2193b400480802ed3024e7c807a0e41b800240887c0001201e044005e,
  0x8017d500649c80700a70f4004eb52d3800420812ed10001748024b839bc001401a47c00280a73ac00240801115001fa4800803682c0034080013d03b844802a3209a000660820513000084803c080008b042b048086099bf0013008000c7031770807407e36800600800bcf1005e88004958740004a315004001608005db16aa0085e408002878e071880a60800e87001794809c100001f1fae44813a0218c0001611592c005a02e8600044431998000c08001e70fd840800405b218003c025ec00042080848b007044808a09cfd8001a08010a301654c80242c1104000a20aaf800300808a77001f08801e0800115608964802001afa4000c081a6630003f480120813e65002800801873a35000187e2c20005a080e135001e2c813605328003800b7b80005408027a701554880b40a121001d808000a304d1c0817c,
  0x8001d304acc480b0090734003c08007b50d9f04800a60289800d8082e92b000108801408005110407b08028081e9c700060080300803e1d005a60807a03cc5c00221a743800a40800095042020800a076ca4001e080296f004a7080e6080275307328c801e084f0cd0002188016080246b00599480540800dc944256c80f0080031300705c804a08009f5005f80828c08006c5002bf882760319140036083a300060ac36b000140af1df10000088018080017b00e8e88036083a2fb0000ac811480c84c003c080085300212c808263fbb8001a37496c00c408040bd006edc804a0592880010b03538002a0db3cc002611fdc8002a08028c10a31cc801c1007340026080018d01f600801e98daf40126080276b01ed28812c0800ed107ff60805a3550540034082a66700081c8036019c6800420800bf5003a1480e00453a402fa0800089080068503e261025802305000de,
  0x3d0ab000b20800c6d005ea48152080264b05723881562802f400fc080202900226c826a0801381383bd080300803d3f0018b0805408070570002488010080003d4ffb788066091b60d00002480420c5cb8003c080038b08040080060800dab06f12c80180814b5b000114803c091724b0000248098672b54005e0801ddb002fa0824808039a10119b0804608001c105b61480600800449324324804208001df0fff00803c01f6f80008d61c480028080071300e928800213351c0078093f44012a0d4e20005a35013c0066080a9390005a0803e080f7bd00043480240f824c00160801ef70020d0809008030fb06a890800808011c50014c0801c0801345031998803e02aaf40166080013d08003a1034bc101d08b3ea0004203e9a40474033c5c002810000430b2b9c806e080235901fa18804608002c501ded4800e104c20003a08000bf08002b302cf95001e0800c316564f0801a080028101a09c8048364b7400ac,
  0x2fd41000ee1725fc00989d4f2c026e080128f2ee978803847bbb80016083554f0000b48008081082f001354805e080159702f1608030080043f1b210080a808001b7027a50822a08253d300032c808208b813b000018803e2d050c000408005a7004c748014355a44004202a4e8001008005e726f9588002080022301c27480a6081d80f000198802c02d9a004900b25c0000208000b501e7b4800c082d11f0002b480a031344c005076d884007c0800c0b0015b4807208001510a63c8801e0800305026334802a080031dcdc27880b00801a3f015068803c0800097080009d064a01005e38c9c400320800f47001660802801bc30001e08001a308001cd10e415000e083bdb500015880521cf05c00a476018c00cc0810e6500208c802a080188f08a7a0801202bdfc00340801ca500459c806e080074f69746880463e4e6400301352ac0066080004708004a305a3c10012084ec4002a424a28002c,
  0x8018fd019b94800a080549101182080320800c83001c9c81aa39f3b805441517a0001a06f71c002a12ca780066080007f08000c701e2a50010080023908004cf009a15002a0252d80008503b5800163e619c00300803f0b002244801e0800c2f2928c0808413cf68012e080103d01c7fc8076080187f001770801208025cf0018cc809647e1a00066080102100fa8c8020080569b01dddc8066165d48002408002cf057f80802a0800c6100578c801001ee7c001e08001e700ea90800c08006d30186788030224cb80060d4a40800e0608188026208029750b8ee483a20907dc500003080a20809521000294806e03c5f0003a0c6b640086395c9000240802bf3000658805a08013f907ff24805208003df08ab108018080fc9b0002a0808cafae58009c08086990005f08072822d1c004e080a10f0002b08028080017b0800259081541002a080057703c324801408005510167e4804608007e100cd988344,
  0x80151f1d5c1081241843980012080e42b00039c80de05f598002c08020650060b0805e0811fcf00237c8012080028304f290816208006dfb4b22c81ac08083d5000c1483cc0280c4000a08770a50000a8801e759bac0038080c3170057bc80fc03716c001c080022d01665c800e34d810009425261800203c5c48011e0854ded00003c805c08006c5a25c5c81680856fc00100801025066a74801e08009c7026058800c1079d000080807b3b007de0800a467afc00245e947c00540801a1700810c803e080062f5c0260809408926950000488066074ff4001208b2a7100001880983932f80064080052f6711f0800c08001670726d8808c080e917000b208042642464006ab09cb8000e0f5704005a07c0e8002201d1fc00420307b0001806c3c000120407f4008407e8f40060089934002a261d80001e0443f40008,
  0x8019b10058e0809e297664006c080a23100067c80940801cc9001104800e01bc980012100006b4502cc80826c4260013abf7d64041a94db2802340809e2d0021b080fc0805afb005ac8805e082177f0011c4805a08128cb0004f8801e080013743dbd48038db92b4004608002f50c5c1080080463a00028019cb000241eb6b80056068e34012a06e8c8005c080023b39dcd0800a0800761006dec805a080058f395418802a08002830bdd1480320802063081170803408087470006d88026b0c3ec010608027a70007b0863e2a3bfc009c17809400ca081497d000f788020080247f002978801e05ebec006078ac54000a08003df003b28802408010bb02a570803c0801a2f1095a880264b016c00300d12cc001c087229b0000248048080d577000ec4803007f50c005a02c730000c01d8080096080009db7d11c80080a4774000c0264bc002a,
  0x397248000e130f0c00d6081f609000150808a080481d01a004805aca2678006ead01740258080055d020fbc847e7f09e0000e08010e700126480280811f39001ddc80309fd674003e0854c5b0001d880301000013283e88806a4fd07c000c0800f5b09c0cc8026087a65f00004080a201cad4005803248400500808f990084ac8010080312100501c80962524e0001e04fa1c0042041be00048066570001a0307840156b93c50006c0800fd10011d8804c0800fef082d4080440bfe5800240889d0002201e4d400120415c8005c080013d08005ab00e77106d60851ecf00024c8012019c8000c05dae00002008089c3008bc0809c0804d51012ea8800a083dfab00003c802608080e1000cc880a60f6e34009c26f37c010e10aa18000e080258d0045f4801e13e2b000180b830000040b0598000608e35c0006,
  0x800e750034b0803c08001e70436388084080006b08003a90548d100bc0f6c8803e2325a0400d8080283d005b74800e0800d1f166ad8800c08015650d66d0804002d2100072ac68fc00145722c4001c093175500003c804446a6d4000a0c5430000e080305b000ed48066080009d08001c90b0319008a08181ab0007c481ce080011b08001b11678e90348ab9538000415d260000c0800cb900a578809808c11b7000038806016d7e800040800e0900c93080380a53a000160e568c00120800eef02a690802a0800c61005d84806eae3ee000406853e003f608003ad006b04800c080eadf000744800818ac6400220802e85073428803ec9f82c003a080b7d1000a3880840860f07000090804e7ac88c0092080001d08006790b231100700800e5901293080082693e0002408000b3080015b0d6a09007e0728bc002a069e98005a0e35dc003008022670169cc810c3380dc0014080089f001b64811e,
  0x1a2bcc0062080227300426880c0c48b6801f208000b302a9f4812a080e3770007b0800611567400d2bb7ca000ea306fb4033e0801f0100133080780300e00034031d58002c080184d206aa0803c05202800600803f0b02b318801c080008b03cf90801a1ffc04001008002b300567c803009b151f00000c802a080c685004d588072075ffc00ec08012b902e2ac803016f894001608021350023a0803c08031c300ef8880720800059040df4845e0637d8003006a3d800160fb13c001e080139f091bc0802662ebd400be08c69bf00007880188afd0803260831a4d000884801603d650000650115c000e0800257087b3880840730600090080078b008d808054034ee8001608005290145d48006080d415006720809e080137b009d3c80d8080beb1002914801025fe5400184e150c001a0eeb10001218a37c0072043f48004c,
  0x36f2401f461fabc00526784e002d0080163d085b00807a0801273071eac80f6080013304c5e08016087769500005480561fa7f8000ab6991c008c0848b510001fc805a1eecd800d208051a1000b5c80b4080201b000cdc80ea0b63f290000088028082460500022880260e5f4c000a0220380086080034706bf54802e3923d000263f66ac00660805d130147088004080137b33f330805a0875515000024804208002770b47f8801808013f304b9a8804a3829c400163620b8003c4724d000801e85d006d0828450003e0803aa903af6c80b208002a5009750805c0801d4b003e488022748adc0002d6d530004006de90001a080457f007c9c805e080115904fa408068086f4150000b0807001d790003e0244540034081c891000444802c03391c0046025248002cad5010005208089db00053480240800161016a1c8086082aa150003688076,
  0x80032b0060cc8018d580640074080010d1a73f480ca2e6fc8000829376800181335e80006080432500d0fc803a080044f08004550082f90042a7a714007e08000351d28d8800c08000c7080015d0f432100561ec70c006408010a50010ec80380801247018764801802be5c0024080009705306c800a35a6f0004e9f41f40032038470003a6c9d8c005466d584003208152470004d08006080ef710005148034080010703ff2480124c55b800360a6974032408000bf0391a4820a08000e308003cb0375f101440824499000288801e08063b3011c048168bde604012c082d8e9000174818c08000a305b98cc02c09796c00721f2490003c16fd48000a4a337c000203890000480800971036df0802408008690161d8802202217c0014080013908003a100de15002408015250147f480240806983005864803c47eaec001208017c90021d080289ef640005008001e70800223009ca1003a,
  0x1ec0001160800a6f006904811839c7d4000809f484004e024908023203717c020c08006a3036e74801008000fb0628a48030684e040036081d13b000090803e06277c00100800bc302a1d4800811f1f4004603a2d8001415adf002520801999015b8c806c06de34036a080305b03e22080121761cc00060677d0002a0801df50007bc8012080007108000ef4c1c2900742b19f0009c0804963007288805a084a70b0002e481f219a38001e4091384f000018804e08000c70800101325a650054080022300993c804201d3d0000808002ef03596080420800649481e2c803025cd3c002e08027b907f92080020e2edc000408fe2c0036083ef810005e8801808001df0ca758802003674801320807fed000a3c8004080ff9d00123c80080800df30348f484360818b930011d0800206003400a8031484021c03f584002208005e724d800810e54501c0060,
  0x8066c5001cd480ae080770300c1e0808a197c1c001a082cbdb000b0880660809f6d000424803408008830bb434827c39654c016a0804ce1015928823e08005bf00432c80740802aeb00643c800c0e80fc001e0800f3100a4e080340964723000018804ecc2c64000208006531607a881ea0e0184007e080043fdb8328801408003a123cc608084080020901b17880466ecab4003c080009d080036d01aed5001a080d591001ee08048080220f13e6b0805811f160007a08009a3005fb4801e2dd0700106080127101fa1c824c04923c01380800e6b008454823c01af0c001202f60000169af08c001a0f7b2000160800c5f0fa344801a080068502ccc08016845a6c000208000c1080037303ac11008e08007e100cb1c8030041d6c00b008b094007008001a506048c81b6080015121e3e881280ad6403000008804e083324500013480281d721c00080841015000424803c08021950010cc8012080021d0d2e008100,
  0x4b98c002ec0802f45009ac8800c02fb50001a119f2c0018088143f00002c801208020ab021cf8802e0c3aec0006085581d00006080424c84d40062080047f107998801665c37c0360090b74f00002481e608000830800191058f21004406b8a8000caf8d4000180806c670023b0805a3e0a1400061011700082080183b00120c802a3db88801fa0803161000fec805208051110041a0800e0840f190001dc803608214e1000178800408dd647000030800c0801e6d000dc88072080006108002a50aeef500864e65c80166ac57740048565bb4003c0800e8f0c0aec802a04e7e0002c080014b0c47f8800c080031d0980308118085980014c01e30801f2b5a55400dc081715300012c80260b3200000a080115903f7bc804208003a10040988014080bbb10002c0815a0800511185c04807a0224780012434b1c006608068c5015ae8800a0800481053db48012200670005a,
  0x81591300064480401f36a401a60812d6f000d4880f4b1d1a0048274ef1c00220b00e8003c7242600002080f4750000f4802e08014cb000f00800e08021b50219ec801270c04000460820e790001d480625f429000460a3a34005c0800b51003b84807e08001152cf050805206642c014406c4140122962a4001780e1e10001e06327c001e1d6b68000c080099bc9bc408014080023b0092d88012080036d0085ac81ae08001df080025100c0a900cc294300027c080351d0070f8800c307ad000aa08aa24001209260df00002880480809e47000f388006040f94007e6dd320004c02a64800300802f830049688018073728003c045b4000ce0f2ad400fc08005952ea75c8090080062f4745bc80be0805135030ab08254445a48013e08369650005cc805e0807a0f0006f08032080e4190033ec801c080108509c2348192080063d013c508098,
  0x80326f0036cc8018370d9400480299dc002c0ea34c015c08037070055e4816019cadc00120286c8001401fba000480800053059870804008225490006308608080323500844081420817dfd00011480300802e2d00162c803c0e8fa4001a1ff2100022080001f0a1d0c80500bdbbc002a0801093028538802808051e301525880243526e00068275b90004029c85000746b1de800282fef3800300835a710001c88026080048b5de774801202caf8003408012b90727e0806e154ce4008e05ea2800380800f290234b881a40588b00052080018d84833481e8070fac018a08026dd0f2b08808a08000e308002ef08c8d5000c7a3ed4012008001150565a480720800359004cf8823a080049d03fdec80c2080004708000e505002100060800b8d005f9c8004083846b000114804a0803923000ff88042080019900a1ec80540805411000f1c808808066cd00186c801a080122b1dcac8805a,
  0x2376c00544395fc0072058740002c0431d80028080115906f7c8803e08007f70601dc807c080017b01bc84803c09e080b00000c800608c1a33000060806291b8b4035a0800bb7002d288294080025f385b808108159bf0001e8e433c00be468438008a081188100153c800603f2b80036081681300078c802a080745d001ae8808c045040001008000a3080014b11652100180808405000330802c0805387009568803c08004cf0135e08016080214f0e3b5c803008038c5000c9c80180f59f4000c08267bb000e9480360511e0003e11551c0004081693300033c803c0800e4b005de48062080085f002f208046080026b02598c809c0800233010c8c814037951c04c6080024b84f7b0803e082a8b30002548132080014b0d5b3080160801a17014c1c80543c63fc00300801f0d03a3148006080908b000c90804803dc20000208057a9005df480068802b0002a08006410100f480160803aa5000e70802a,
  0x9f3010004e08001df00c31480120234d000540809a4f00321880700800ceb2cbd88804a08005ab303efc8060080127115d0fc80940854721000144805a04f818000808003df00485882ee38730401f81a191c019608062d7010ef081ca284ad4003c080042d15332c801808037df01b874805a0806a370002608012267244001608042b50005108030080009701d9708030080064d00549080e009c8119000010803a08004550399cc803008010f12063c480060804d650030f0804e04abd400380e875c011808006f10099b483b00800e7d003bfc80700c89f400320498b0000a1f6c2c00300800fef1a2a7c800808034a5000e248076080013d1c97a0801e0ab42c00561fe3b800040801b5514d0f0805c56aab8010e8606140102080150b01ef888040575e980038080ca9d00036880349324c000d49c80c8004608004c7005b44805623e220009c0800e350461a8802e,
  0x18981400400808249009054801408003718af4fc80100812ee700051c802008007d33b58448064080081500b52c80e6080074f2d1400800a0805633000924808408141a3001efc806204f2e000e8375ab00038081095b00052080220d200c003208004cd0163a8835e0651fc006802cffc003608005ad007040804c098e1c700001880b00b659770000088022280734004843362c00200805da301297c810608024fb015ee8805608006f1002a1c801c081193900063c802a31c1d0000c38260800027c6e440004080006b128e7480aa89e13800600a94d8036a08bef0300009c82a0030cb4002a04ac7000087ccf40008a03a27c0028431cf4006808008e100e9a4806a08001990800443009b8900fe08067030008448064080060d01aeec80320c40f00078b436a00016082eb6d000054801e7f6de8009e0510d4000a134628003208057b5001934805a,
  0x1e78e0007e30a26400f00801619019dfc80e408002b30079fc8028080432700348c800c080e653001be4800e08000c104dea880e40800035080035b066a110214080ee67000978800602547c002a53f83800b04cdeb8004c08034d304c530805a593b8c04c2047958003c028ec0004e080042700c6848044045044000c08320470001cc800a1e20d0002a7681d4006c0800fd1010cd480fe3d8488002408021dd002080800c08020650f7c2880120806073007594808a08002598a229081b0059c900172080732b002a6c812e08001f31258f0805808005f3052da080c2244f0c008ac81cb8000a1d00f400b408007273a0e9c801a0807a9f0003588028648978000208299990001048046080078d0a255880080800cb302a5388040125c8801c204d9dc00500889eb70000a4805208000350800071b45b210108080065b3f23d080e60845049000034816806a7bc02f80801f7500bafc8014,
  0x3a0ec0002097b28001ea94b1c001e021770001201c2ec005a146698012408055850023708180080052905ad5081be34a53c0024080312700161c80360800a390129a0805e4e791400200814035000424835e080052fdbfb8880245c96a0003221886401560af2d0001608000470ba51c80248ec2e400c008018f5000dd48062077a080016810f9c005c080028307b89c8006080c3710007d8800c0800115080016713763100340800e5d0024a880242e1be000200b3f60004e080a4d10004e48024059044013615093000a4080091d0182988268036d3800780801837002898806e09e29400420806e93000208801226c774001808000e9080011505f2ad0172350310017c0fc3380166080011501395c800c08001a315ec7c80382eaa940078c8cc8400de08001df031a38801c2f3340000605ab1c007e08055ed0025f8802c,
  0x82062700008481b091fe24003c08026d501fc5c8104080010f033d9c800a0800773014910803008001990614d08066080ac2700111c822e0809a13000198801a20fc0c002e031e480050070288004e0803dcf032e34804c0801bd100ee44800827656c003008002f98f139480540e5444007e06fc7000340363180014038440007e84a1cc002a080017b949b70802ab76a6c0016080103f0011708074d48ca80018124568001208000ad08001bb036db500a20a647fd00001081720801d89023bd4823a080883d000828801a3bc4dc0022085c69b000060802c8b4ab800600253b801fc3f783000144d83a800308fb1c80046678dec000211a92800ca08143630008f4802c08005b30166dc801811fcd4002e35d000016e080138100273c8114141c840002603548000608002ef008c448006082d3dd0005208022080a9b100c6b48018,
  0x817080314080248500c26080184eaa5000120492c400940820140018080007f08001190297550006080464500b1a880200d69d8001e080024b0061cc80100801e0701599c800c08b1a1900003c808008e465900004c805e080008b234438803808029ed00105880820803a6d048f5480927c2ee0007208005fb002974803608020b1001b708006080a2c500061c80e80800727003c3c80ae0801d5300394881e840c2080328a2c588013a04a00c01f20800f4f0609e08010080943f00f18080540daa7800560803f5900a40c801e01ec50005e314574000c0743ac000e080127104c60080520316140018113bd4009201da38003c08008e9052030800409e855d000018801acdde1c002801f3740044068414005a080033500729880161e7c740014d9a9cc00700a911c00260802d710006b8803a142b9c005a0800b9304ff2080480801021191a9082a6,
  0x803071005454801819a4840062040cb80070080087128ac888066082e59d000054805a0ee398003808004e16a8da881423e1bac0114080012509999c81400800df300254c80040806449003ef48044047cd400361845d0003608003d7007c6481f808082df0007b4833c080152b077524800a08001b1013c6880260effbc0028093cba100000c8018080065b01c71c802a0800259027018803008e12800ec63b530003408001cf018d0880020800b6502f1c48012080003d772400801808001c1080028101151101e00802ed3008c3080466d76ac00e015169c015a08023e308f3d080387878a0000a08003cb04c6bc805a17de28017c0800be19cdba080f421f348006292ab5400fa08001fd01bb40805c08c27af00006880d03bcf280204080109102e1a0801a08005d16c41ec80060e0420001c034458000ec36afc006a07270800205fe3a8007008061c70263888168,
  0x809f6d000600827c0818a2b001ab8813e0811fc9001e5480d40ce8c40028081680d0004748012440b50003c127db8005008021c70009c88018633f88005a0806c650142f4804608005c901426881200800985011e68847408036530021c0800e06260c00061e615800120800ae50051ec800c08db4d300001480120843e2f000538801028a92800cc51ee8000900809b63000360805c0800593cdb358805a1fad9400ea08004ff0a3f6080e808000590be5f0820604661c00b4080417b00f1b4800a0d7c88005650e294007c0516540020080201b005a8c8034a4e44c003c0809401001fec80320800f6705ebe0800c0801dd7074c6880041573800050690fe0004810ddd002ca083848b00029c80d205492800d00800313b7fdc8806201f6e4006c0801979017294800a0800151080015b0d5589008c7bcd10007c080071f01dfb8803029b3c800301df568001e,
  0x294f8003a75e9dc006c0813e0d00026480143a0b1400521e8160051205d81400fc0487c400cc080e76b00022c80402e697400b00801633002324801808012b923ac2c8040080028d050fac80320805a17002b5880160a5ae3900000c801e0800f470bdbd0803808082f100046080040802b33002e38803008065f3005da880080a70a800fa080762d017a84808c0800f6b01b634819801c49c001008022bd000ef48006080637d00d5c08030842220002c0ea69800ca22314c002402709c001208004e1006138803c0e769000740860e770000b8801e120a3c0190be4db400a4084805500010c828c08039e5007044805008090b9000fdc80b2080062b004878801e0d37c40014080097147767c800a080016f032f1080562dd7fc003a080210d03c930803008000251000067169d1100ae0805cdd0149dc8050081a5c30003bc800408cf36b000024801a04e92800180d3b3800c4,
  0x801d9500117c842eb85d78006405dea000028dcf14002406cb9c003a08051710373e0803c080332b00082880060ce3dc002c080135d00158c8022085295d0000c081344b68d8001608003c7041e44801e33cc900012080003d09405c805406027c00680af31c004677a978008604610c001202a5a800222f03c400500800f0d01fcdc803c0805cc90003448040080727700fdec804218ba4800080803d9d00398881c215db7c00dc32d1a40014093fc4003a080e73d0022b0803c02a378014401ce900254490fe801840804f6700102081c4318aa8007c080025100a860801e08651f700018c804a0800137558b908006027d4c007c11fc9400140196dc0016257718000c080043f00cae0804e08003d73bd77480c216444000460802a89001e548206080690d00029880240997dc5000020803c05d5380018,
  0x8005ab008448826001d128016608069b300138c80f006927c00e60812811000130803402a738004803b0b80002080279d0014a4800a08008593988e0801a081d4cb00015480040800a3dc2fd24801e028f0800621be4ac00300ac774000408df7ed000054805004ab0400180801ba7096c5c806a100001dd71be880e672c9ec001c10436400320800dff2d0430805805c1c00018baca500044061528008e0816240218c1f4440136080008b9dd1908084082569f000be883a297224c017408003050078248056083ffa1000230800c707af80024314290000c0809275008f98804e080143b11ae8c80045d41040026080001f08000e31448f9002208045e302eaac8026080041908271880280800a7500259880c6107d54003e0329e0002a1a7dc4002808000e308001eb01a94d001408044bd000cac81980807f6301523c81600ff42c011c3bc74400f4,
  0x802f57003a4880360b9002300000480880800ac00120800347a527188024b26350003223a4e400820800a390b67788012080d59100017480060800ae50f0c18800c05b2c0001e2ab0ac0048030c9c003c080004f04659c805c247c7c01a2080092f0057008222080015103c9e481884b7a44000408003cb7f9c74801403f29c00a607bb10008a080136d00c0848176082daf90000d08066080325d001174802eb6acd8000e05efdc008808002410610bc800cc70644000c080024b1ad2c48036089e9390000c0801401e3f8006672bb7c0118083efc30000b4803c082a5770003fc8030080025702a7148050283d2400d24d4500016e11c06c001208007bb136600806001f1c0005e0801541007b54804e0800449185ad88014083bedf00064080ae039e8c0022370ce00078053730000c08209ff000d98802a094169b00000c802603680802c8,
  0x57c2c0028084bda900009c80060800515016368804808005e7048be8805a2d5334000c0800fbb00642c801a9f6c6800040cf6300048080003b0912008014777178004e0802b970009d4806a0913c8001a2090d40012157c3000643176e8000c0668d0010428b5a800e21942a400720800049080008330c481024208060ad0013b480fa08000e301ffc880da080155f0b005480be07df2800140803ebd002710810e230ec404624669d0002808011d116ae808002080928d00290c801e08b0e9f000040803a08003ad05981480067707c0003c080014b0cbe68800c934590002008004ff02d770801606120c005608002bd02636880181e98d8000a02c54400780800761575ab4803608019b50025c88002081a1070002bc800a08001a501d2e08012086c4d30000fc80d8043d3401ee07bd10010e53710c009a080050b27a6e0802004b0e00024,
  0x8218990000a8808c08004eb003fe0802208005db008fdc803c506c4c012c081426300033c80382339ec001e080083368f26080100d7880001226a06c00320801073025598803408012410122108074091118000a29994c0048080085d00432c80d2080002b1e67e085de0804ce1010c9c80187d9dd4003602eef8002e5c361c0002080021d592e2880043a18e0003808009eb007c108004082b89d0001f8824208f9311000034802a15b810001c0803871008a18806ed898e400660826aa30000b08004143ce80038022a48001c2241c0002a08007e1029d8480bc0bd14b90000048024aebdc40004085420b000054802a0317700006080092b01ca348066922ed80024022c50006e4d1b1400044d382c0014080428500160c800c08009a3005ef4819608009a99fdda080480cc210026008002ef008c5080a8048740041a08000890527b48144,
  0x18c450002a0d33bc00380a40fc00be0802ecd00b9d0830e0800089477fd4802a080004708007370566e1002a0807fcd0004dc80280800bcf005a9c801a0829cc3000118802808001150800469014989003e16211c006a080a6cd000e28806007a38800240800ac10c97208050c95180001e5742d4000c082745d0000c4802e080032908004c70141f1002c080170f058c18800a020cdc00a2183de0011c1b0e4803540800ffd009ec080700efca0000cd54db8001808010e708884880249b71b0000628745400120bb1a0000e2603fc01b40805db900ce94815802098401fc080002944ef44813a080127312eb00803a080b3f9000c3c800240178800180824cc10000f880608fc78800100615a800205fb2580016540834003009429b700000c80380805d1300850480160800e1d024810802c248438004e6c8f5c0088080334700126c81140800be905fb148036,
  0x15231c0012080006719ce90800c08001519ed708806e091ac9500001c8150080179f07652c80846ff3c4019202b2b000700840a2d00039083e4079c9800d403e7200006080bdeb000e4480060801d5d001ef8807e085264006c08001af00dfe4802808004c003c0ce8bc0056ba544000600804c1b003200801e08033b901843480840558c40006080101f001cf0805e093c840006080064d2ccb38805a7a80d4008c08047830080ec805e080ee7b0008a0805a080511100a674809e35cff0000a080249b06a914800206cb48003c07d7e00042081a97b0001dc800c0800239bac5fc8022080cc6100060080240fe358007808063ef011f5880084cd40800b408016390062308040050b5002584045e003722e0674006e082fdcb0001a0801002a6c0000208007f7007dfc802408003a100739c802e2aa638000808079670004a8801206c6c4000a,
  0x5e1c58002a080314b0005c4807e080060d0198a8814a020bbc03dabae3600024083f2350000c88018231548002e0801a7b0017348102096db0700001881b008006fb05f2088014081b98f000280801e23107c000c03e9b400b408003b904a53c803a080016f019230802cae35180028468af8002408000c509222080c0080686b0052e080b008007617b4780801802027000420800e71001e1c809005ec6c00300803daf00b554800416bb340032080004308000650458210042d7394400a803538c001003a914000e08008ad181c7080b421b198054a1c23240084080184307f8e4801408364990001fc80180802273014174802e08006d9239e6880140bf890003a38d0e40006da59b0000208002a1220484802a0800fad0035c8801208208a3000514804835ead400100812db7001c8c801a1029b0004e0808b5700059c80060805c33000338813808014590112d88052,
  0x448470015808002cf105140813608002f904805481da1a57a001ce0836ac3000444808c0753ac00060843fdb0000a081ba071a2400560803feb058240801e91402c0060081400b000554806a8926500008080061f007ea0808e18a2540012d6b660003c0802867001ae8805a95798400200804eb5026f84805e3c028800420800397049f5c805c03a424007e0343c0011a30b63c001e0800e870032508544225cd8000c08065ff016ad0802a034bb4000c0800301049a4c809c08007cf008cdc804a879748004c0a91a0003627803400320801127116bd0805a156f5c008814562c001208008bf00454880b6bc08cc002a0839e930006e882da080040f0f26f4806275e2700160080293f02679080121ac8a400080c15a1b0000048006042b900036080395b052a84804608029050c5ce8806655ad0c004a08bd3b30000588010,
  0x37ea5c028e08424bd0002a080985a00d0009003b350026205255400060f6a80003c080175d0896b880120809fa300066c802a0800bdd0e2ad080140802c770151e8802e29fa5400446c579400421d1800005a03f11c006008001fd23053c8028b961e4004e100002f1210208002080008b7a1fd4806416f65c00120ea210008c080374f003e98801e086bc401da289238048696dcdc0084b9cccc00240904cc0004a659540006080218500121880fc08005b31fd4c08012080076d2ac5dc8014103c9c002808001f303189c8048081421f000a14804e080664d0005e88098029d88001630261c003008045110006cc800c0801bd900327c803cba6ccc003cceaa7400ce610208005a4b2794000a0652b0000ca6bdc800a40801a2d01a050800a39ac14004a0551f801140803ba70007608118,
  0x38300c002e089c3ef00001880440d4840003a08004190081248018080010f18f2dc80367caf70003c080fabb0001f8802c189860002868595000120fdaac001e79bf30004a0800107080016f20ba25001c080c2b300033c80140800b2d0043ac805208000c5080015d037699002c04f04000240807597001e9880d60cd6d40020080269b0064b4815c080006b02a76c83580827dbb0005048008195044001008025ab00f90c801e08010930132a8804a028de402b20922bb5000040807008818dd000060804e0a00bc0042aef3c000381f28f000880800443050dc080300258600002387fac00163d4430001a2cf69c007008005cb04f7048084080072700dd348044613474008208005650503e8801408028d9004f60814a0cec5c00160800a9f003ae080020800283210d948012306418021c080019100ebc0803a080539900362481b20800829105c68802e0801f8500074480a8,
  0x1b0a68000808004e10739188028096a123000018809e225fec003408031730526748024080094d006e7c800e0802b4f001f308012c9b5e4001e01fe5000040800e1d213168808a080044f06a4ac80b601ffa8004203085400160800e1700544880c6080553900288c8566080269f001e40801e0640fc001008013d50134f48032082da8100038081600803c650003c0823a0e33dc0008099614000c58168c005205f88000c8080173317495080160802e25000ad480140800fef39d1e4803688931000400801d1b003e108044051388003425d04000080804945000f5080040800ef90082388038080016708007cf00c2d9014e02139c0146080d12f00019081da080198102d55c80600802635045a4c808a080276b001f48801e01b4fc005e0801d3501deb080660803e2f003f3c808c0801727107adc8004084624006608007790164b8802a0802773011dfc802a081e55900009080683de16003de,
  0x15b8e800420800ffb0255ec80420348a0004608000430ab93c80503e1df4003008537cb0002248024080316d038adc806a873e58009608a91ed00003c81260800c0b04c800822e0800851d5c84c86000800b2d04e92480321141c000600823869000980801008001f3012660801e07be1c001208008e1025200801eccdee4008c97fe4c0016022380000e0927a57000034800605a7a8001e4346bc00465b6350000e071f2c00040882d33000084803e080266f0005f080484d866000a8194290003c08003ad00f02880820873b3700003c80200807321008434801e080063d051de8803008330610004d88018027ef800360800377addd3c802e080013d08001fd00ffc100264d4a1c004811d374003c3ca904004e0800a990024d080de072d0c039601d938011a3809740118c9eb5c003c076ddc01800b7f540054033e940066,
  0x80234504bfb4818808601400b205c67000680800a97027ac0804008001a30800287038641013808012bf24f0908372128124001e08392630001b081500806b23006330804232e7ac0006080033b05280080a2aa918400200800641005dc4804216dde80016080ef4d0007ec807414807c001e08120830004a8806004da6800123c7acc001e0801e2f012488806c0809da9001e508154451578017608b46a10000ac813c0800f172973548084081bf730001d48030080371b0006cc8068080486d00088c804e080aac90018d080061535fc009002ed8c000608007bb2cc198805219878c023a08000e3037c80807a01e164001008005b30454a4806eb9eb10009c0b1a18003a01a4fc00d208000c101e84081140801f51002628808c080023904d900827aa1f82c00ba08016f90010f8806809446800340801ebb00f7e08062080376100d48c804c08111fd0001d48002080052966d000806c,
  0xab36000440f1d7800040e1cf000425ad68c0018082e6cf00018c80922dec38000c080009718b1e0805a03b77c000a1c9c38000c0800bb7003f0080020800a9903f6d4801eb5b2c0001e506c3c0004473694000e1724200048098de9d0000108046080cf4d000174803838cee4002a305a8000de0820b6f00079c80060800259524158801802103800100800025147198802a080144d00285c808402b3ec014a1540f80014080055d00a6d080281000049139e00805a02b0a401b8080dcd50012748450081eafd0006ac814e0881a0001202fd3c00181ad084001e4dd27000140804c99000358802408000430d1ba0800a08a084005008077a700044c809408000f12258c4809208004e10113208024080020b080023904d739001c9457e00014080701f002768801608003fb00cd14805008001b7028b7c803a0c30d8000e080f9e90043f4810c,
  0x888dfc002804247400480800853001b6c8050080011b2f902c80280815ad90003fc80aa08006f701aba880640479a00026409acc0048080125f0017848012080050bb00c608036080095904e514806408014712cc6dc8056500000275cf20c0462035d404ac358db4043e19d020000c3f9b0800522dc78c00320864b2f000080804c063c18000806ef18002a0cd58c00540801c4501aa94805809c0b4000c029a24001208009430322b0800c119d18005a8f75ac0006037488005a1dde7c0050080268100094c802808004430133bc80620949663000010803606bc5c004c0867e4000c081618f002274803e612278000a08003a900474c801208044290367e0806c0803fd3013008801e083ab770006b48002326ab800460ea3e4000c08090250043748042cbfb20010e0800757054bc48522080071f00b64083d4080cbd5006d78801c,
  0x80195b004e9c8036080815f0047708038080024b30d340803635918c018408001cf007b8480620803e0903c33884e408009f7d68e4080180824c05000090807e043cec002c08000611aec7c805a0801843003b7880060d505c008e08000710fcd20805009e2c0006424b268000208005fb00a73c804608726df0000a880060801df902c13c8062020a68000a10059c0024080146b0067a480680778f4002e08000b3122d3080120813af300051c80261235e00018080081515c910806012e8f000ac080402b000fa8803e080bd0d000ca480a80801ef70052fc80100ad88c0066080003d0800083b6ec2100c2080017b017194807c0805921030684825a14857000a258ab1c00dc10ac7c01525e6910008a080229d001d8482d60800c8300cd30800a081ffff00023480420800905006798801495b370008e0884847000054800c121464001e8824200006080685d003a5c8014038f2c0030,
  0xaf1a8011402e9f0000a080025f02268c8012080081500cac8800e08014330e79bc801c04743c005003311c00040dea74001a6c5f480028080001708003a1150c490008080052f046fe8800a08038e1004a7c806e080082933a20880820800b1100404480360801813003918802a088b81100005480060804be900061880500814e2d0001b8846813115801420802e3f00b16c80200802195007f348274080098f003e1c808c01c2dc00540803023005c5480540c872c00040debf4006030d29c001e080115f04be40801e0800de7034f1480020a258000040822f910007c8800601a7fc011c0fedf400042d69e4008408000650c1b9c800e3ac268022c080006b080008b480991001e4dd564001211a3900002076a5c000a0800455014c58806c02b9e00078623f10019465415800100803eff02e8a8807403404000549959480048080005908003d704a1290076,
  0x803d0d0003a88044bdb630001208010030076ac807c08003a9011874803c080189d006b04801208018c726a6a8806c08000d3041640800c080020b0e60e88056081b565000784805224e0280002cf3e440058080033d0b93ac801208081c7000900801404c7d80052080ef9f0001a481bc1ea3bc02c6344b70002e08003d7078f3c808c363184004e039b60006008006cd68ac2080460f4ddc001e735e2800302db95801b808003b30f5d6880660805615019a84809a08013c3000fa8803208001e702f1ec801e080044f009788803459b140001e08000e90407f48030083e4400a2080000b2cdc608030080507702dd80801811d0900044080019100f84880640801867000f0080960800b99007c74802008006fd003164809c08015d712971c8126093afb700001085500801ac9011c70804e080026b04b9248048081eae50011f48050129584005828d3f400780247d4006c0803a4b0010d4801a,
  0x80269b005e70806408024f50095e880bc089e72f00005082280ebfc00016080081500b2ec804208003c71012b08018080703900fc60800608016af0202ec801808004cdb3499c80081b4dcc00a0080058f002a84800c34c32c0042080035f006a6880300a9ea80002080076111581480480801dd7003254826808009eb01bdbc83b61e5e28007008001e7013e48801202e71c000c0801fe1005604800217c2b8002a54aae4005a0800ac112eae080760811087000684801208001df080020901ee11003008002776f50d0801408001cf4fd8e88156090ed09000014800a02de880018088e3c900004880380800853043cd8803a1b6c0c00840800da3042b948014080661d00427c80ea0802543008fb0801e08c364d00001c8028141e4c002c0802acd05830c810608000710c8a008054085a7090002b8802c080043fb5610081440800223051e1880a80801eef00264882881f6868023a09041fd00001c80640280a4000c2a5ae40036,
  0x1a002c002a027728001608000d30118bc803809bd699000014800441be9c0056ceab0800280a3ae8005c0800251032de0803008004d5065680801803d69001086e05c003d60ae3e4008408080e700932481dc080012508002a500eda5028609c4f8008c08014b11b197080220925b9d00000c804a092f9800243f08300006080aca900097c8006080008908002f908045900b2081240700045c805c23e04c001c23ebcc0018080017b00bc4c801e55d8c800140800d854bab70801639eb14006e0218a80004024780003c08005db004938802c4758d0008aa2883400ee0806839007740827c0a08d800b40814b190022208212084425700004483d807054c001e132ad0000a83ff4c000251cae8000a083f27500003c804408052190003a4801e7b4a60004c0b1a98001a081444100035c80160800e7d002e388032082e579000404805a,
  0x69bad8002408002bd0800463009931003c080d1d7000b28800c080091d00528083c851e81000365eaedc000c080146f000e44804c073cbc00480802bf3026e8c8026396458001e0821db7000f6480120803469000ad881c82166b80108a00a3800ba080046311644c8274057eac00d401e7f40004253bfc00240843beb0000fc80426ee920002008013c300f7a080520b22e400360800e270065d080480800029080017b395941003624b6f4009e0787d8008203bafc0240a6ec24003e0805cd7007cd880040345f0007859c16000080801837001d3080300800053193d9080b8081095700114080a81c08f0042009010c900003080241b26e800680cbc680034080002b08caf080262778f40048645c4400123ca5d00040080028d1d1930800819c7600028080094f057990804e080018d0281ac802c080a1c3003f7c806604ed300042,
  0x80017f080028303fffd006e2a9f400084934b6800ee8044a40138080a4b9007e8480c0255474010e0801337002eb08008053140005a08177d3000634802e080062f10a850802001ab3000de0801d3506ebdc801c22c284009608001bb347010800808002e700584080f602603c005820037c003e2d0b38001068b668008ad1cbec00323a47500064081db250001c880780800f43085c08802c08003d7003f8082a0080eac5006d4082380533d002d835732000120808f45003fc4805ed323c00002082308f00007c801255b12800280aafe800b6096d6b100001c8022080245f00bf58804a0804f4900a60c804c09c45c0038081d13b0017cc805888134c004e041370000c08079ff000408802408003d1132a50802a094ee4005c02e184005a2d9ef0000c0800517009de8807e084c607000064803a08007d306e058801403e1a00004,
  0x69ac400480800e750d204c80300b4a5400f0080935501171c8046054eb8003c08003293968d080200802e0707e1f081200807c81000310803a080026b080035f006b1d0044080045561386480045661cc00060804fff00bee0801e8042dc000208003b308003f5004a61002aa5feb4002e49ffb0001807a640003816f250012c0cea3800dc3612c00002080010f0187f4c0460800ec3001590802a08004931bd11c8026037a50000403c49800960817d890027b480e45c17d4020608020e7029d3881e4080006d08001b72793c1015008144c10001e0804808001c9546f9080980808c5d0002e081720972bc500000c800e0808f530005208034210138004441edf0000c150298006408005db10df10800c040cf800f20803463002eb4805e080378d0101288014687a300100094ad00008030820006c0801ad50012e881e4080001730360080c6082aaa900008480440800805027d6c8028,
  0x84216c003608138730008108048180001132bf2080186c4d70001e0800d6903da94808408000e905b554804e0ebcb000021291fc001e089ec33000050802a6f92b400a2082448009c08000a308000b3435081003008013af0e0c20800aa42404000608001990e400080425963340026080208906dff0807237978c0010a99404001e080ed550001b0808c0806421000928830c123ec004c80800347173030804208047a500fc5c80040806e950004a480060802b310007688036045fb40048242904008a080012502db8880500809c6500077880b2082d65f00029480c20800a6100310080220802363070164800c0805b79011c4c8032080346d002e40800c0806511000f38804e925edc000a080002f32df4880aec7c5fc0030081b4330003e4801a186fe8009a08b525500008481746a236c010408001cd01f9fc82ac0801c130fa1bc814208005cf642be881ac02a890002208003a10b70cc8014,
  0xc6570c00360b12b8004408036e9035c0082260800151080032901154500fc0bd1a401140237cc0024081a0b9000cb4800e083da210000b0801808001c100cb0080fa0803bc30010d48128080065b25451c813801aeb4003401cb0c00502f50ac001e080d5490049a8804e736874009a08019450082f880c808582970000688172080c3850009b480440801f9700fb7480060748d0001608003971124ac80bc080161902e55c82d608005278d5f2080c677713c00a616e528003608003731a5aac804e0802bcd000f00801e034fbc003008001b108002ef065a9d0002080580f0006e0802830ea3001080800059080009db166010018298770003e024c34001c080051b00afd480de1861e00032081e5570008d4801c095f89f000024809208001b112716080720816ebf000f5c801608006830ab9f0804808009d904980080c008010c902778083020803d9700f4dc847203ac680062105b6c000a08058d50137408012,
  0xaf68d8002c0872c0005808003cb003f90801202e2fc00083e3fd400d876a6d4004c0800617007bfc81e20800a9f2724b0842a021c9c00ce0816e4100202080b8820a1000060e54640006080016108001d30b4ca9001803db48000608898c001e08002510131a0805081e0c00048080011b95c39080420805afd00127c801e02d130006605d41c00a00804f070029f48138080add100045c8026027628000c0802cef001850809c0277a800460803217002dcc80ecbdc93404de05944800180d0d8800745a83e0004071a7e0001442b9780082080240b00357c8012c8cf10007804ed20001213c194000ec849a0007804abd000040800fd900184881560800137080016f16b5ad0008080010d00f394800c08c81250000148054080141b020e84800608001fd08aca080280804d81004650802001b2f0020a08022ed001d0c8004,
  0x4152b000ca159b64005608001bb0d9df08066d9daf404bc87b3fc00420800071461068822e096f94002808039cd01e1ec809015897c00260361f0005426bb88000406ace00036080f77900126c80120800e4b55d61080d4118928006c043f30003684058c002808629f500002480062beeb8003602b554000e0800b298d0bc08004080010f073908800608013570013a48042080e01700097880180801381010a28800c080013708001cf07062100548b6f68003025c4b8000c8e074000365b9ecc0018080121f029cc4806e029198007e080c763004e1c85dc1c2e6c009a08001f300b820800c080684500091880540800059037c2080ea08002f900e0dc810408002ef08004bd0064f50064082a68300069c80240804e9b034cbc80060cd188006e2b070c003a1e9e5800022a80cc00c6205768001c0b06d000140800641025c888028,
  0x1816a400680e084c005407b47c01a8083774b00005482e2080004f0800223043e9100cc080b1b90014888024550b9000b608006830e9fa4801616c248000608bbbb900003c80204eb7dc000a0806475000288800808875bf00002880223860f4002c08008db00610480060589a0006a08001bb00e75480200b4e3c000c0805fa1000e0c80180801c810046e4809c08000df1ce60480306d730c0088bfeca4079a080adf90062d8816e08003f501d63c801c0549e4001804a61c000c081244f004194803804da44000c081d0030001b48012080008b3fdd60c01e81c784003408000977bfc548074084881b0000a48010080098551e0ac80a8069dec003208020ed10850080100800a7f55b660807a0802a9d00887c801c080470f0011348032107b70000a08002b3080050900a85500200806fd3000334804687eb50008c809fa800160268bc005a0800e2700289880783b2278008c,
  0x801931000a54804c0800c7764bc24806e08ccc800544e8980004008001374de800802408015cd0d4e38800243860400120802fd1040190802a708ba4002208006a32bb2e8806e0d7f4400181cadbc0078dbbee4000a08004a9129a6880600808d41007cf8807408007cfacae40818608000b5080010701e85d000a0800dc90e2c208086055d9c00d20a97b004ce08000bf08002390130dd017a08011830012a080100fe04000500ea8e0001808030e5037390802e0a40ac00485c83d4004855ed140006332ce800684f04a80012035ad4004608005ad0bdd08803c08168fd0002d0802008000a708000f1018a31002e0800c31a0f47c80f6175a8800080359d8002a08051cb00064c80f40a462c500000c800c0800025089544c01e0800b5d52ab988102093f1f3000024801444cc2c01ae08001257fb2408042494a3c001808001af01ac7c800e0a44315000010804c051c1801ce,
  0x8003e500477080080808d0b005f00801e092a0c30000148082080006108001d304524101445fb0f800080a65579000008806a5b1784006e03e1f801fe08043bd000c7c83de08000350dbbc0803408011e70271c88020b3435801a40800cf10247308010080119b0066f0803c080357b03f7f880ae080a2310041ac8002080009d625eb8801e081503d001e5c80121b9398003408000ef0d7b508018ccc5a000680802ce908f0508046343fec00384c5eec000a08016f7074d008042080102103c36c807e039a80007287518400600803e3300909c803211249800520800de701e81c80023389300010025170000c088b919000108803008039dd00e1788102556e54005c07cbdc005e3ec340003c08006b9060af88050179108015a12960c034a08a76d500002081c0080040f015ae08032080048137b7ac80901281dc00400802351001614801e0811c9b0013e082be1b72cc0044,
  0x9b4eec004008238e1000084803c08004c10800971002ed50002080116f0331f08036080b98900095c802a08008e101f8b0800a0800e5d00af14811697a39000c44b1278003802456800fc08019a3001840807e457c1c0190080142f0035f480aa08044ad003cd0815679140401ba080305500c630806c0803bcb008778814c08c9f0b000040809608804b300009480b20803a4b0011d080782b8cc0004a0800b03029d8c800a08dc56b0000188060081c9d3000f78800203c8e401a408050d501db4c809403609c001e0800935029b08800c08000170800397373b91004826fd00001a08000710800301160e7d003a06c1c8002a08002f5052d64806e5c5b980018080151100338880e403b17004480800989903ba0801a7d70ec00185cc11c028c0369fc00660804b07002358804e0800fd1001b6c8026080003b08001c91360d10004c1b228000839f5a800540813adb000950804008001e708001f70a7a910038080085317af408058,
  0x217a4002c080f7430001dc81c0080218500a8fc80c8a4185c008483330c06a008aa9c50000248002021c5000180800eef0531a08004086de970000a880aa3671cc00280906c27000054800c080020b1d24dc801208605b1000048802405e2f000080855a0001e080035521e264803c080161300df6c801203e698003608006ad0033348012080f93b000178800a08009231f98e4801439588400240c447490000048010080105112a734806208076210147b0803ccc4e2800060806b950065b48034080acf100021c804e2443f800560809d9700de64804002280c005408003a9006bc48056081bc61000fb880287b4f6800686aae880034080335f0366c0802415fa68031808000fb016458808045d50803ac673ef000180802a6d0005408012080061f1a06dc8032b3a0c801480803b45006a68808a08009ef1c59b4806e08000ef017798804208002870057c4805e03232800e6,
  0x80161900558085360616b4022605dfa8000608099bf000bac800692ded0006003aa7000440312980084105c2000280473100026473554000c080014b06c5fc80221bb2680074080002f08001190a348100762b5b34002a0807fc3000b40800208006bb051034801215f748008e3f39cc003808668c500022c813040f044005608068bd00148080f41836d8025a0801f0102737484aa080024100df9080060801db308ab44804c0800329005d0c8078d9155c0036446fd00060080014b52fe90807a1b4a24001280f098000a0c7fec00ae033138002408008ef5b8600801408129310046288030b9acc800906de928000a0802c59067044801e0801229000fd880b40e8e600050197e00006a1736ac002a0801c8d12c078802a0dc1c40012080004fa2e9a080020802ce30005ec800a089f71b000018802408011f52d3000801e,
  0x8008e90049d48002081573d0000f8800c4909700018abea80000608014e306d124806c080827b00296c8012c58438001203112c002408004cf3300dc801808037a9004fac803408015bb001644800c080018d4bae8480141f51ac001c0802ae300102c8068032134004e08026ad00089080300800c9101b670802a0802b4b0008cc80c4080181300795c8032be1750057a0489cc000e0926523000020806408151190001f8802c080015100c7c08250bc17e0009e0803f3d00ee64802a0264d000840802d8900104880b4042e20001c08002870223f88002052c94003c17042c008401e2a4002808121c000e0800665002cf880164c50cc00080822255000814802813cb2400060800757004aa0800e08031210014d48046020b6800b0380588001208000d3017974803c271304001603f2100024080009d01d8088030020808006613de2c004e,
  0xafa624001c68ff04002608002576a0c70807808004cd02d4608084025b6801fe6a7164001608015910be7108092080003b08002dd0bc78d00bec0a350004e08012c131af6480180808785002ba480420800779247740803c08007dbb052d8801a54c544006a0802b7b002940808a03333c001808051f5000e1c806608675770002108032cb52a4003ca3fbf4004208001150403d080c6575a7c008269d14000020805a2f016d3c800a0466680116080307902b43c825e0802fb3006940812067af80009408000c70800185079519004a090155100004c802e3b0628008a08062510005f48002080165501aef0803a066e4c003208397af000068802208066c5002604801e0dd5980060452958000c080001d08006650996610002080768b00020c802abf0848001c32643001980df3e002820800c5b02b47c801a847828022c3d2a5003425f0e5c005a10d4180066,
  0x2430401d849e9fc00380800233006f04803009c8b400340473c40012d35780003208107fb00522480520246a800305fdfd80032c6e534006a080624b0047a081800c4ce0042e6346ac00c007786c00183362140022080d48d0008d0800c265638003c080002908000ad29e50100180800259080050b018b1100420826c930006cc802c0800a7b0032bc801005bc5c0036080610900664880300963e9d000018807a0817203000d3c802e98d708018808146b70020d880423df06c000c0d2cbc000c080158300cc5c80340801d0903e0dc80140665ec026a06ce90001c08000ef32002880442873900016080024b006b1c80680800aed175984804c080172302513480360807900012080d261003954802405b47c0090a2d02c002a0801b05007290856c059e780034080112d3e03d08018b7d08000140801a87004438802aa35dcc0018,
  0x480f000241260d801ee082561900074c816268d47801da08008cb245a5c822e0b9cf801bc08046d5001300813e295ebc00462fa618002a080017f08001bb014b450012ba6480003c09365c7000018802611308c001608008e102c0d08056aaf9840034080b2fd00369c800e080021d0a59a080280800751031350803236299c00640326c400060801541004f3880544a2c50004e1c797c0062019a5000a80818293002180835208025cd017f1c816e08022210e55008018080005311d390803c08042550006a88006082481b0001bc80060459c000480805dd300d77080b00808cad000a30822808004bd07120082088d6f3000a219aff400024324d8006c45b6b0004e3328cc004e022e080034aa0eb0003208007616650bc8022244908000e0823c5f000184802e0fa47000421596cc006c09e4b4000e080bb9d0063288186,
  0x7b020009602ecac013808008a5023584812008f8545000014817a100003d4398d080a23dfd24000c85d0ec00a003b3dc000808c2cd7000014809401a72400064aa2d0004e0807a570111e4806608020291145e88036276a2c0066041910006c0800b7b005c88803618f8f4001a080166f011d9880102db3e80024c8799000541035480036080041b00c30c801e8ab760007408310bb000248819003e688003693aeb4005408001eb1a35148050085dcfd0000bc80e2080c9d90037208114a0ae08004a08005a7014d4480ba080170f005bd08126080147100410c83c408005fb0035f4801203f228000e08007371cecd48060111d5400160800f0b0430b080140802ae3021e98805247541c001a08001071507708034418698008c01ee500006273d0400040819489001bcc802402799c006808001a30111a4806c30c17c005e,
  0x80023973d37480460800b5d032928800e351824003408016b52615c4801e080189b001338803c03b88000440801271008d888130034ab800aa0f2e9c003a936cf00110039050001c08d5ae700007880140309d0003c0800977002968803c03a2a000120852399000074801008008e100afbc80784d712c000608217810001e0806808003fd4132d0800603ebfc00fca8f2a40154080aa7100078c838a080224b004c50834804350000ae7a6eec00380800191080031d040b95002e01aa78003c0807957000ea08014025a48001804694800103ba2580068080a4ef008e7880784a4ba800540800f4308ca80800611db840040080bac100098480201448a4002874fd840042080130d00f1e08012cfbc94003232adb80018038fd8006608ee8fb00005c800a050d180074024220030608023bf0013cc8012061c9000a8,
  0xe4c24000208015970041c8809a08016e50113348036ae8d48002008003fb08005930085e9002a08053150035748012172e100030a2b6f0000a095a10f00000c805608003e50049f0802e08024df02ad14802cc3b74c000a138c1800740800df34cb3a0803008015c506688080661dd8b4001c77d3cc028238e5780432af0fd4011429bc74002003f9dc0012767cf800460804d9b0263f480fc0800d0f339c9c806e1d9798003008002e7005258801801f6e800040800e7d001530803e0800fad0ccb14802a0802ec10329c0800602a9ec0130080019112dddc806201dbf0000c25323800060801dc5014314807c0800059d81cd4807408551050000f480100ab3ead00000c811c086984b0000d480480c7e5c00ee18f3d802c007b5d8009408002bd00d7a0801ed2c5940032081b6cb00028080d608319030004a4802c080107300dbd480160820bcd000a508086,
  0x8446bd0001b08032080045d0035b4800c85c58c001e279c2800b208045110003cc803c16faf4002c08012af006b2c80280801607058884809e42e43803b40800dcd1e35b0802e01fe0c00180807a9f00063c804803ddc4000e0800ce3006278804009f018001e1b0d2c007e022320002c0808c6f0039888444082b40003408001af22ff688066080142f01f8fc804a0816c870019e8804208018d100541c80282afce400060a1928000e025564004607e7500050080d03300031080300673300046080010f080017b15d1c5001408008150034cc80160802bf900279080060531240012080d837000420802a88f98c006c0810df50002ac801e1ece28005612af540004024c9c007a0facd000dc4599a8050a6d8e7c01c2080006d13ec0080c601e684000608001e7054c4880504bd85800120593a40034080009508001d30193bd0018,
  0x8005d100746480060800161178d10805a080156701962c802a72061800da24dd44002208000490ac4d080ea080102b00f32480c008a0e3500003c805c318bcc01921378000022023e2c0704b850f400780aa1dc001008000a30e453480185c787c002c4b446c000c0269bc0012080c6590004a0803c08000e96e8c1880705c26c8002a0803d19000b9480200542140004092cc4001802301c00562627f00054087c9800160800abd129d44801e0ef400007e087538f00003c8032444b2000400805245002ca0803008044a504f4408156080009502d7a4801a0312e004fe0800f9501834c800408003d7003ce4804808e0e5100006c803608003e5032d60805c081268b0001b880400800cfb6d5798801829f898011a0b82540054958c1400420430f800f2080204700154480307ab0fc0048c77074005a08072a3000b508010,
  0x20edd8005ea5c834003806cc6400160800d3d22ab8080ba43f464005a048b28004208001cd0800209082d65037e080069d006bb881380800557004b78801e0835cc90000b48002080db670005488052104dcc0038080435700097480587fead4001a08124ab0009d08006080384107772c804641be780008387c8800720805afb000be4801c39687c00080801e1701e31c804c099431100000c8060022b3c0008a02aac000408019450048cc804408007c9c4e604851668bbf8000c0801f990783a085281c7990000408233270010f8803c080014b0d6b3080180334e0003e08027190129c48022080062b0d2c6080602f2aa0003812d8b000160547bc00120547e0000c1c3878001a04aa340004081278500039c802008004e126a59c8010159294001408000c7080033b01b2750094cac194005c080214f07c72c801c08089270015fc80ce179950000a,
  0x1fd5400cc03a76c00ba085467f000038835213ac1c00681daa0c001c080123100837c80200804f0902fdd480240800a6f0b61a480460800a850d21f880de08000c5865c2c800c0a21bd900000c801e0801e6d00475880600805ae500157880241e7410002608008e90a3664801c2ba64c0020081d3dd0013fc80483e285c006a0800269011d7881ca080368f04b1fc80c0081154f00067c815608003550cad6880160828c6f000aec8030100012502e4ac80120801d2104c068802a15233400a208b0db300006080f00804fdb000300818203ada403d88cbc24001e0d1b70001c0805815008508801a5f6bc40024081ecb300025c80722553e8003408065fb0004b0800e08001b704003480180be111b00000480100900c45000054806e080017f08003f503e5890004080755f0018c0810808000b540593080500a045470000108046ac095c00120800029415e60803c080112d011e68813e0801c8b02ed1c8122080473903c1788228,
  0x8000350800295061009001214e64400060800599002ad88038080095f004ee880ea08ca6a500004480c40262140018019ddc00900800e3502c33480980800773004394801c08000c108000c50fb76d00600819df300027c81403f4114016c084df1b00005481b20813aad000ff88006080a5dd00259c803603e920001c0827cf5000078803e080007103017c80240802831000c2c814e080003d08000e579648900380492e800102fae28002608017f302de3c80066092e000700803aa50016808012180001712729c803e0804cfd0046a08034080297501ab988074123b900010087c2f5000030822408056f3000bd8828c0d4370005001b73003420c519a3000004814e33d3500008081a6bf00014080400814f390000c0800809e7700046080ba2500192c8024080035b01d07c80d28f69b8002a0aae74002a0800043080028d19f591000808000ad37d98080220446dc0006032cd000660835cf30000cc80020569600036,
  0x1800007b027e8800608d57c0026032d40000c080be93000c08803606594400780a951400180805f1100929c80dc080028d38ae34842608149e100160880140d8130002a049b5c0024080014b2192d4802408001c900d61c804c693c3c00320a5b9001180800191019e60817c05985800280800fad015d38802a06396c00320abee000521775c4016808005ab0034ec800608003050e5ce0804a080074f015a4c801808003975555748060834a1c0010080041b00a7948008359434000a1c53a80002d64f840040576f24000e0800fb301fe088016082fc710000b4808c051d2400e80800cb300318c827808007db00218c81080800b5d00f634837084e7b400f6262788006e0800c0706659c805408096a700ce5c800c067a0c000a70c218006e080307d001f54801c2bdfc4000208b1901000050802a0800d8704f0dc802e0803491000ba0800c,
  0x8002ab0080848226081f35d000708804408003d74631f0802808007c90fe76080068a60e4006c08002951f61dc80c60801a03004dd080ae47d7ec01c8318d8c0008066f64000601a3a8009608005ad01368480300805bc900058480120800833001f18804e081c8e9000cec801e0818cb90002e0802208009558ea1b4801a0c1fa8005402324001ba08021a1003ec48434080b7f5002134800a081fe130002d0803e094bf4001e080393d000908802e08003c70abd4480540847f750000e480380b92c400423105e00006085d9e300024480400801aa7073254801a029360009408071d100289880361321140032080366d005378806408003d10d46a0807a043ebc003a080d75700823880080762c800a25a980c006a080004708001eb1c26f101260812dcd00338480f235ab2000280490b0004a080156503df1c807e0800a9302ed80807c3be30800ea08e62c004208001af08005b300d1d1018c,
  0x800059265ed080280800047080006d0954c100e0440f0000640815bbd0009a880540806703001a10809c0537a8008c02d740006c063c3801965a9444003808110c50009f480361228a001ec08000a70546c8800c1ed270029e02814c00500800a3103970c804655402801c408136fd002780802e0800e87001f2c80f00806f1100729c804e089d63f000018801404e58000040a0338000c0266a0009c080b1f1008e08806c080164f0069308126080166d07af6480747ccfac006622ff100046080281f0008ac803273b0e0005e0811eab00039c806e080151f000ec8802e080006708343c80da080065b01248881aa081b17900038c8186080a60d0001888042093e29f00001480484599ac014208086f50018c0801e08012b304074c80ba05979000500801d1b047810801e08395fb00006480340800b5d004a1c802a6285d8001208008710052a4808a08018df049d4080c80805723023a508096,
  0x35866c007008002a100dca4800808001f3008b24801c2ce9ec00027c06a0004e08003fd1250cc80ca0802597000ff0804e9920c400ce08023d5001778816608311fb0009cc815207cd0803f03327f8004c080a7290045f0804a080120d0038e4801e0263c0001608012b53931a4800c080011b01586480020804283007e28802e3fedb4008a7ee8f8000202533c00ee0838a8f000138808c0e94100070080249b0188d0802a0daed40024084e67700026480680e47f4033408003fd2016cc806ca08e1c00da080159102cc3080460802b4f003f54801a082d5530009d080941fb9a8009e02bf8402b6020ac000f6037dac0174080215b01cf8c802408000ad080020b0171cd00021d87600036080157f06c46480ae08000c7077e58800c16b5c0001808038e101e8b0803c0800ab500cae8800a0801e4f00843c8014080068500434c805e080f4450059a0816e080385303bb44801a,
  0x9a7ccc00360cdf10010211b084000a080fc97000348801e080012501a3c480120845811000048800608001f708004ff00b995002408013c3000ce48008080d2b30064f480541a53cc00100bfe740086080035f30aae0800a0804b7700042c80320290780010080055d88ad7880d2080101f085a4c80ec080160f00f944848c734eb40028080035f01b56480840800043058fd48012023238000e0809f89000404800a435498001203474c005408153c500141c805408000c708001cd018ec5007847b9bc0024083fdd900020480aa080314b0615b88018bb0348005e0855b67000084830c081116d0003b48012465d200012194fac0002083ab350005c8803a2c0a0c000204a9c0001603bfac007a0807861001a60804e08001df5ae33c800686b26801089f830801fe856afc011e08abd0003c0642d8000c0817b39002b20806804b670001c08453610000488206,
  0x8224bd0001708042050494001608013eb001a40800e08138a7000d3c804c0801387037d3480a2342b5803e60d396400e8087a9c9000024801a1c236800344dad500008080002f339200805a0b5c54008208dbab100004880240801813006c008008d80430004c05adf80104c1dc5002d00805dd701ac9081aa0d9324003c08012fd000bec802e08000890800265069259404e0806193000b64804aa36cd8000a0c9f3c0012080044f3df4a0801e08001a31e459c800c080bfcf00053480483e1dbc00060804d83004470803c080016f23d318800208792230000a4807e07ca1800360801aa701ed64801e2b9ab0008808000b50882008036080ab5b00b66484ee08015c11aafe8802208001e758e84c803608005990035b8801a0800ae7019cac80700800cfb0328d4802c045c5c0010ad59bc016a08096e5001168807e89cddc020408047cb001f64800450a114001e08032f903b0a08032,
  0x80022300b0d0803208009494576b48004080035b08003cb00f66d004208000d308000df06600100500800bc3003920805a08f1b07000044800408043ed01e3e4801a050bf0009697e0ec0004158b7400d40e2ff400f004c144000c0800277080077300971d00160802bf30014d080140807eb900a38880ba01c7b40034080135d00117c851e082993b0000d080060808d7900050c800a08a3a5f000090805a1cf47c005001feac00520807a2701399880121cb33c00020d43f0000a080440b04502480540800c118d6da48306080085f003c188096083909100039c8054080187f00453c80568d8068000c08001f3099430800c0800481053a58801e080671f007de480280594cc00660250e000b002abc000a2080062f06dc6483820800cbb04e9a88050080f847000f28803c82d3e00016026bd4000203aa9000180800347080083f005301001eb4d274005a7f9a50002e179a24005a7d2b000008,
  0x8011d7005fb4800a08b042900007880120800ac100174c809c26db64009e08195d10007908016d72aac002614df0800343c5fd0004eba7ddc00260d33d8004e08019b5001b4c802854387c000c02880c001208020290a4b20801e1206840050080044f008924802a08054d1026e3080b808003b3009f0080f008021b300336081aa2c20a400e40807e47009c3c811c090d9c024408001cf048804811a1f2ab0001a02595400129674f8006608000ef00f604808412bfa4002a0800119033bb0803603c0ac00d20817d89001e8080ac326fb800660bedc40014080016f00f7ac801205e79000544e2b780022254934001409f424002a0801aff00ad98805408275d1000400807c0a0038003c1276500138080023302616081f26bfe44017c0c478c003424e15403ae0804e67008880801448bb480034,
  0x8032f900b46480300861f5b0000348010080e609002f7c8012080036d0b9160801a097791100001c80187fa08c001e08111a3000800801208006d90031248018048c1c001001988400a8081f9fd00024c8048080a63d001644801e0804b85019230801407ded8001808009230301a880d807d8e8008405d320008a02a83c012402b55402e22a15c001a604ef4c012a08000df1cff20816252fd04004a02fdb80082080096b05d2ac801e0806d27010578803c08002e70085b080ea08378a10000e4803c081289b00014480140801591006f948006080017b080018d0294d1004c7f5078004a08039a7005bfc802a1f9ff0004808004fd09fa0080160801b37001d04804a08075fb00d3c08084080d45f0001b8801808043e70004a88012080010d2bab94800a0806bff005c1080420870a65000174800608001e717d240802608001f706614c842608a9980442081675d0001bc80181e597c003e099598001e,
  0x23d150000e08078ad0007b4802208000e3145530801ea32edc0002056a70004208001c105ccec80182ff1c40012080009d0366e8803a5042f400e6082a3530003e880180800373057ad8803c7227500042080060d10291c80460811f7d000d20808408017b900a7e8817a080157f00f6cc85fc08000d34ead248016052500003008023d501eba0800808006df013150801204f6cc000417db64001a08097150002908040cdb210004208023dd00345c802a0807d9f0008e8800e080def50078c4808a0803a1300b2b8804201b284005e084bffd000048801412d940003a0277a40020080819b011a7c801e080922f003e50802ac91ebc00241072640034080043f0066cc803c022cd4006208002f902021080d6080194500cdd4830c080017f08003d10100ed0252080031d016d58836006f37800380f1ca8001008041330026888026080a3db0001dc80669c80c00018082fc0f0003108066,
  0x88b067000044807e028af800540802195011500802408027770053788036080625300569c8316080e8db00012080420761640018c5c00403d20372a8003005dd980018021948000208051490015ec80300800f95003d4c8024064e94009c0818f61000344802e9c78180002108b24002a08024d9000d6080721c4e3400dc22731c003c0808bdb006fe4801a08024c50014688010040998003c0801d9f083040802614109400286799d4001408e293300004c80f00803a5b00a31c81300809a1b000d1481920813c15000e2880060e0d6c000e08008ad0019708024088b9db0000288036080191b0dd17c803c0f803c0046173508009e20d07c000c627314003608000c702e0888064080092337dc10833608025bd000dd481f208001eb0078608258025c5000507ff330000cc59c98000c4e37a000480800935087d30800408011c5001e48809c,
  0x23534804c20800209008b7c825008295610000b4803208363000520960cc0008080463901c624801889319400780800cc706beac802208002ab00b4a8805055eae80010081170d000dc88012080021d0ac2fc802a0800b65008e20804e0800133669b4c80240230040024085fd5f000054803011e4c40006059e38003208aa78b0000a480400801d75124aac801e5aaff80008338b7800124163bc00c08c2c24003408000ef35b10480320808fb7000658802841d73800aa08001c90800335009f5d008803b3340054080236300a23c818204b5a801920800503066184849011c36400180324fc004804899c000810ee54001e0804fcf01b0e8801c2f10c0011a735684000208036350406e8801008001010353b8803211edec002808000fb010cd480300800a850cd50c8092023e90000a080c3a7000804806e08005f30130408028080d5590008108026,
  0x198b30002808001b71234208048148fb000cc08000a305de28808c0800805002060802801a7900002080143b0010f480700800191080033b03668500bc0807d0300033481d808000c70330e4822e080003d080090504ce79006808004698755e8804c1000013b76240c03c10000591ea39880c0178c0800de080101f00444c82d008004e1005a0c800e0800dd500a8b0801e080197906fe548034080076d64bcfc802012bfe400480460940022080014b05eea88060575358000672cf540026100001dad300080480806641000f50806c08036bb003d28801e4086c4002801dae4000e0574d00046206a540050080dac001208089d1001720803c08001d305f7f8800a02d0b4000e0789b8001008c988006e637edc001208001bb77034880960800d2d00122c803410001157bfffc803e082ff57000788801c080003b1cf2f08084797d48006c080008b01d1f0802008020b90256308094081203700052880c8,
  0x80345501671080489c40e00024215658003246bf94006009b8f401120801ddb04deb081440800259014a1880140403a0002408030fb007498801002a0d80078024bb800324d7ddc01e60800047080029308397902ec08022250e5f8081460800a93006ee480181429e40006128858001c0800b5724c180804e081d53900029480200800ec3001f4c80340804f75028284802407bf84003c0913d3d00003c8032080159b010b58807c080009508000b3380b21001e41a6fc00741d018c006433327c00260a6c88007ea1a5b40196080566b001a408072107484031a9b69180204080082100602081d217cba4002c0ef284001e081d7910010888030080236b08cf98803008717b3000028800408010a521fba0801a08022ed003b74803a080122314e9f8802003c2a80040d7c38800540801229074eb0812605493c001eac3728006236914c002a,
  0x58c400078a6b3d000d2c14fa4012c3edf1c001608942f1000048804e0699b4008402c1e4001e04126800380800f430025a88028080003d07b04880e610defc00720c6ff80024080001d5c19d0807808000c55d4b20807654198c005a08021d7035b80824008003f1007e0082ae0894b2b00008c8028081d21900198c802a080009508001674e6001003208012fd002fb480580801639013b3c804e080206303ab308002894acc007801f9dc00ee08095b7000a8080a405db98001c080872f001e008018024390004a665d040034ae38dc0296080c4870063b8800692a4840046087710b00003080722839d400320b31e8001e0800d21001cc4822c0804963000dbc81560a453802f69b3a44001e081adeb0006a0800a0806c290039fc802408006fd7ea4c4804e0800469042a38801e5f40b400080800bb700ab2c803a081ac0f0002e880b63e6c140046,
  0x80016108002a500fbad00d81766ac042008003771264d4800808003e50174d48024080158f02bcc4801290efa8004c03081000540801421017328853a0802fb300981c8002286cd000120805d3d0005b480460800257036420800202d344004c3783fc002408001330580ec801a040948012c2053f0001296050c00040800df31b9714804e0800515d084c880020b6f24007808002e703e174800a080015d0800233018661038645ab1c00120800665b1271080280810ca3002fa080261000011b10fbc802a080bb090001c080760490d400200801db301e74c802e0802831000b28803e080009508000b588b22500de080224f07838080c608093110015048070082021b0000e4802a080198110efc0807e0805323000384804a100f100352a5ba0c004a72b6c800181094c800589ac608001e5d78fc0030088da69000024802a08e0080032389b7c002208003d72b158080423d566c021e,
  0x2c272803da08026c30036a48010b1a38c002a168630004212714c002c0c0220500000480dc080022d02d234807a053d380042095865d000014801208001eb0313408010083966d000420801a080006508001a518eda5002201ec7800ec24dab0002a0801ddb0076e4802a088e18f000038802e080465d00a9ec8014080317f013fc48022084795d0000608036,
]

theorem S0 : RSFrame.seg 52065184000000 52065184997776 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410104110410544144555414545154504115514515514555555514154554545514555441514545115505505155555514511554555415555555114555555555515154554554515515555555555555554555555155555555545555515555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065183991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52065184000000 52065185000000 52065184997776 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410104110410544144555414545154504115514515514555555514154554545514555441514545115505505155555514511554555415555555114555555555515154554554515515555555555555554555555155555555545555515555554555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065184 * 1000000 ≤ n → n < 52065185 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065184000000 52065183991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065184 <= b) (hhi : b < 52065185) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065184 52065185 RSData.cov b hb hlo hhi
