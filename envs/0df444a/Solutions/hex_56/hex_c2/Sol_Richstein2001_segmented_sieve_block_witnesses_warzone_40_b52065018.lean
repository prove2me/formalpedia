-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065018
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:00.802571+00:00
-- url     : https://prove2.me/submissions/0fc3d9a5-53b8-43c4-aef6-e9243a160b93

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065018. Every even n in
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
  0xba0c0003808059f300cef08028aaad800024080077900ee9881b80802f110589a8823408cc60001c080d6af004ab88012080bb2d0003fc8086080afd50008f880d00801247002ad8800c0a0d4000385fbbd0003a78f5f40060608514001801e8c4000c073e24006c1fb03c000e2b59a0005a0b9caf300000480300886d430000648012b8baa800b40803ab70032c0827a082e0d90001ec82781a0c5400fa083c1ff0002288006aa6f04006c0808f690026f4805a0afe30005c02c6780096080976f000794800401cbe400621d7820000c09a6180024329740003c080300d01f0b8802808c11800540756300050080594d00cd10804233613400b408004cf107534801e080064751105880280806f61001ab88030080a6cf000fa88014080229f0009d0801e03c97c0010080023901418480060f9d0800720801a8700e16c95f6,
  0x983388001208001f70070ec803e08025ab0b1c2880be0466d4002c8037940126c69c5800dc08059e9011e50813808012c10517808008080091d002fb0801c08005034d884881340801b471d5930835209c915900000c818c080037304686c803c0802f29003f6c807e34cce000620379840042081e3b5000ab8803c0fc86000400800a990029a080d80800ae753ce50800608081a7010cd4805c08019db00088c803008008c36c221c80940800b8d0116f4802c08021e9004e8c8006124f0000600998c000180e4ef000ae0800955005174804c0803d4300068480020801a51002698801ccc10e00050080103d027bc0813007566001c401ee48004e0800e090afa54809404365c0002080062f006a7080069e253400520803c97002b2080087a8e50021c0d82d8031208004c1004dfc80040335dc002492b50c001a08018b90032f0804608201d70000b4800e08002230390e88004,
  0x8066eb00155c8012080f787000d40803c1344980076080010708003fb01d7cd005c0800cb9004edc8240080006d0800295037ae505a008016d301513480180800f170bbb64805a080002b08004090d8381008e01eb4c002603abf8003a080023b0f7c74802c080017b07598c802208010f301807880240800a2134e2408014080c013001aa8803c4f0de00022080010d01734c802401a3ac00060801387005c58802a025fec001208000490791d0811a080f8210018b48038198d3c00cccc3d0c013c0ab6cc025a08003b909ab28802808000ad01cae8808607eab4025608553c1000120823c028828000a30879c0042044610004eb7eafc006e0803fdd01f3488010164e08004a22de24000a080009d53d75080200800cfb014e10805208001eb0c531c801a03bbb8004204e7c4000401bb4c002007f15c0030080abfd00c6dc8082076e7800380802d3b02bfb88114080003d2119708004,
  0x8000a702bf0080221330a400020886933000148801808072670049b8800a08808c004a68f1200012080021d05e574802a083e36f0000f880248d51a0001e0802531060cdc801818d54c0030c5c09c004e2d33f800548c0dd00048080010dccd48080580800fbb0ecf7080b408004a300c048803e0809793001024805423c4440088057bc40080045eec0046080c98f004ae88014661a80002408321550000688024080510d001750802406a10800040344a0005608037a307b124809008000a3046814824a08004258532c081ec0801da700085883660be95c01a00803e29000524802247e45800208b677800400f4248002408095bd000cf080245583180062143d8c000a01ee70004a26e58c000c03a7740022a00e00002c0800ab5005f68800c0fd310006406d6f8000e079a7400225517180002,
  0x1a0700003208005ab1090cc802808013ed00fc0c80241ed9bc003608005d194102880d801ebb800720f404400c282ec80002e3383ac007243efc00036062364016e7544b8005c0f8fc00018095f12700001080d02412300014080065506e45882b008001b7012e58806e03497c030c080076d03a5ac80fc080e58500059c800604b3b000220800397011514802408033a300a554802a08001df013830803e9ffae40010099ca4d00000c80980812d0d000f1480300801bc50050fc800660647800720a15ac008e0800de53b143880660f807c0024100006da151f480980ba5cc000ac0a080001e082d74b0001a4800c33d224003e21965004600800f31011eb0847a08006a3498414807230dea80060092838000c080076dda0f408030080f7f1005820803c02a558002a080115f001d648048080065300354c80aa01b5f00018,
  0x63a78001c080007f069d20800e095be0700001c801c08013432069f4803e0803fad002c508024932a3800040222c0007208025e1079d1c80180542ac014a080022308002bd03bc89035c08000b50930a0801c080d315002d788018080016f0f05b8809208047b1020d14807808020ed00076c800c252974001208000f1143228803a080020b131f1c802402235c005406024c007208038e30004e080840969a800181f4ad80020080368f04ecc88028080042d566148803208062dd0008fc805e08002810151388086098b5401b07280bc002a0646780012115e04000a08000fb011d00800c081ec910008b88096080038b006e4c810208001150250f880720810cd50002f4805003f11c007208005f300667082f408003a10057e8819e1496a400280801c0907ebf480323665f80024080c881001eb0802808009250020a0803608023c911fc7c800c08009a30ae02480147a8244005e310248003c,
  0x62e77001280800b030ba04080fa6aa8ec000e0800301344bf0812c166418007c08003f10296a080020800047285dfc80544faf0c00f6080282107910883361dc5c40070080abd3000dbc80120800ae701a5f8803c08002c5116b2080980800b23b29190802808086c50022208060080035f0500a08008037810004008002811692f0803c311958002451a5f0003208b19c00d60291c001280802f09001b70827a08793c30000848060080728f006c9c8074080510b0007dc806008003c700490c8052421f500056029dbc007208011d70153e082fa084c04001208002ab0bea0880c604e37c00340800d3d0377ac803c0801645003bac802608001b17c62d0801c63d9c8006008009d90387d880240801273002670808c2673e8005e0800d21009b34801e0276c0003c0802755021558803808002e70071488090080316d00587882e205aea401d2a5903000d208006b905d8c4804a,
  0x80003508000c107f865001e312428004690b604008a0802a1303cfd884e80ce6d8005a11b20400180800c7301cdd4805a08012cd0dbe908046080040f0066fc802c08066290113cc8028080064d00adf4802408025b105253c80a21ffb3000cc08000f1041bf8801e08000d308001af01afdd011c29ac4c0006080b8f90088e8801c08006df0989a08032080468b0168f4800608045530054d080660806bbd00058c80180a451c00b44f19540006080be93001900800a0803b2d000564800239c428001e0800683003664806a0800a2100de18861408065ad000290801e080293f01b3a4800a0816f7f0001208042d19cdc0068072e240010080017f71cfdc808c02fbfc00180800419019144803a0808015000270818296c6940042080036d080048100a6d9002403dd60001208000c508000f101508d000a12c5e80014080032b094a008082080122b0260f480240a2e4c005a0801763000c0080300801e6d0016208002080139f00254c8046,
  0x146858007807cc480058081d3890014e8801e0826d05000114802a080135d000d68802408001b7008070804a222b3c001808001fd02effc80407d0b8c001e08e04cd000030800c07fd88002604c984005804185c00120802ed3020778803808061cd00b5288040081aec10002b8800601c19400720800d1f5e2c18800c080096b032a00805ad43dfc0084039654006c080697101ebf4803001c734000c08006490dac648066b4af98003c4d1c30006208adcc003a0800101021648812c08003ad202320825a13fb64011808000a3026e4481740800f4f029b2c80f2571eb000580800107080031d0408c10006a9940400320385700004080046322e88880080260480018081263b003448801008007130d54f8804a5a052c01482d4b54028a02e2b0008e389964001408005271cdfec804008ffdf10000248032093d58002808155b9000c188002,
  0x82d7300054b3f14800ba0802ec300080481760800c11005e28801c2f3370000e0804855003adc800a08006a101d700801a08aa4a700008c80660d46000084c99d780166096156900002480da080247d0401c8802a05ff0c001003411c007208266e30000608002041d1c00401a31cc004a1387b80052211a7c0018c5f4fc0180028b9c03a408141ad00289c82800806401009dec80240801433002c4c800208030e5024320800c08000c125b6f880120b904400ee0800095019938806e080095903b54c80122a29a8003c073f3000160a92cc0048cddd6c008c0801ecb0a00e4804c080f017000d2c806e0803e2f002d888010021018003c08a6eb5000090800e0813ef10001fc8130364404009e080085137b518841425cf90003a09fad4d00000c8014033bcc001e0802d4900e728800a4eca44009c080066500306c80e60843bb3000260809c,
  0x801feb03a8a0800408000973145c8806208000a30512d480820800493017f7080d2080b4bf0008ac800c1f77fc00200f1c1c0022439e3000323475dc000608047bf0003a083060805f5d00f65c807c081cce5000444802608023ad016210800a340224005408880c001208016e500ebb08008038c2000b80816b0d001c5080327555fc002e0818e870002d08036893214009008275d5000264810e259ff801a6080042700de4481720801bd7000ca8805015cf9800300801c7313ffa8817e0800b1b00a44c803c1000035074cac803e0800e5d001198804608018ad001224802404c794001a5447e0009055828000040b287802b4080032b15a610810801c400002a0b638c003a08001992c2098800608021c7007cd480720b19780158081d35100026880a8081ef17000118805a080b61b000424800408069c50017dc808c3aec2c002e080c0f1003138813a55e364009a,
  0x8044db0189c4805e0800dbd002cb8800203a0b4002208016d31462e081460801b650040648004080843b00063c80aa02ade800b4833a50002a0800259011e04805808006471e108c80240801da502105480320801ec7015e20801208011c510759c806408247910009cc801e0801349002958802a4baecc000e08043e1036668809a080010102c46c809c02084401924579c80180058428005a02175c022a2ab810018a146d8400420807673001d58802c0807efb0029c080a60803ec5025b248108c1f97400382a3ee4000a145260000e0802069000cec80d80800f0b63af34803c080083306fc14806608007cf01c9d0800a0807441003f848026085e247000110807e0809f7d000734802e080006d08002930431e9001408029d7016a30804603d464000209212000060800419015f1c80040a890c0038d80f1c0042081447f000cc880121d5b04002a0a6e2003f008005950bc6008150,
  0x80472900be088014080006708001c90f4b71000a0858cf1000054802cb1064c01380802cff00790c80a00808c3b000774800649fae8005a0e7aa4000804ca840042080063d435200801c01a358019263a79400ea4336b0021e08032090065cc82b20805fc50005f080f4032508000608006df00bc34802c0a103c0078097e93f00001c805e9923280020084d203000118800a2bdcac0030080051501049480180a7c1e700000c80200674a40018080085371812c8144081962b0009bc80a05ec404000827f434021a08018370092e880fc6dea20000808018ad04cc10800c080217d0fcc8880b80800287042528806e01c8ac031c0801de100099c80120812d9d000e7080600833541000570800e0893a1b00002c80780800bf500859c805e080011901b4f880621ff48c006c0800cf10027dc8064080090500ca74809208218a700010081f20801ddb00f6dc80583782dc000c4dde1c0038,
  0x800751018af8801e34ddcc0036082a94d000060800c31f0c800261621e40012167a88001808bdca7000058802e080023925f314809edacd100016ae5c7c004a08eec93000010809a080a2d700015c80ce08006fd11e58080c49ac518020c08003a15a7fa080a808e1f0010008001671a0c10839008087c7001b308284080c6b9008798803a05217c002a080023919ba20803002bec000080812503002530800c4fe8c8002a0800ed102a11c804e0800653007bb8800a1983840024080032b00ac74802008024af0083cc805a080183b01e938801c2ae2e00050038500004001ea800012080006708004a903bfc5000c080044338cb44800808000c508001910672dd00300801edd00f9d4816c02f7cc015e0800d13784640801c0c7998026c08000fb029630804e08000b357179c82e0080118d00519c80320841f000123a1b6c006608000bf029a808078143ab000461b37140036,
  0x802665000744804e4b4e0000985fa19000360813d810009a4806a08023090101d0803008000710212708032080037700ff5c806010f21c019608071f500d7a083c808194a70010d0802408004490dd378802e21afd4004a38843800360ea6ec0034080069d0053ac802a080037701f6b080060eefec000e08016e1001028828835f13801425b332c00d40f41a4004608020ef03450080300802573001f20804e080562300146480020804ffd000e00801e08014e7058b8c803a0800035080040f0ce31140da0800d2104d87c800607c4b00010081d6bf0004b0801808003d10048c0804408005ab8f2928801c080010d609780807a85e0f4004c0804a8700cb7c816808003370559d4805c0f5e9c04249360fc008008022030d67bc80ca08010730492f080180361e000d87d55f00030080158302ca3080781565a0003e0808fd500134c803008f60c00480801a170b9dd48012080077902c7108064,
  0x27294045608118a3000330809c0801aad1470a8801404c31000220803a6303588c809c460f8c0048092846b00000c803e08003f5040fe88030c9a9b8015605fa5c00ba08002a50800481017b890030080489b00315880ae0866d4003c05ff24003c06d594000a3ea2b8003c05f4f00038d2a7e0009a080ed1f001a1c80780802e93007fa480260ecb3000841634780028080300d0205c8809c080c3670004208056037de401c808002dd5b13148216047c38001c06564000064ef294001a081f4ed0000808028068bb0000808004c703dd20803a1d78c400480800eb9005ae4807452c5f400106818940036080027729e9f880cc01ab50000c08026dd00094880ae09a5eb300000c803808027ef000d2480a6080001f0bd7e080deb4fd140206084d78001204cc1c006470068c001443d9a400100801d6900e9648024,
  0x301e000a40bfcc8006c0803b59000dc0805208017d50013d480740800373009d9c8042487db00004033f780002a268a40034081a0ff00009c80240c87fc00660800083120b8880c8080001d95af8880840815a570000b0803c40547800dc030060010209f9fc031804fe54000c9216cc015e252f28029208021490035dc81141a646c0014080431f002f8c80d6080040f2f6ad88002080003b22e72480120801fb50ec6508052080008b08000c70a0c2d001a044ae800300293a8002a08023c90a4c2c8028080031d0da0ac801873200c00080802287013b94801208002c51b5350814a0801e07003994808a68c5a8013c0800125069b7081aa0800c774ba9748012240fa800660801ec10019148008082f43d0001b480060973a0b000010800608006bb00aab4803c02f7ec00402b77b4000e0801709000a10811a041f3c004e080020b209ba080ae0459740034,
  0x8004d500a36880120801541000c3c80020c93700006244c6c00ca0821fe9000330804808005950299408062080013301b1c480285ea2d40120b995ec04821e47c800400802ccb045bb88054c0cfc000ba080ce7d00045c801e0271b000500800125080018d00fe31000a0810753001cec802a1e32280066087191100005480560801f99002ab08048b70700005a0802e07003494807601aa6000320803a2b0004e4811801adb4003c08005db003abc801a01f060000608029470500148040063fe40036158208003e081a96b000334801608002b301cc8080260991ca50000148018080025156369c806429268c00181c5fb400560750e000be08012af1a634c8030049194029a0620d0010a0a397c046602427000322e93ac00820807e9d00520880440803cf1047a8080ba080d6c3002504808a0807ebb000508800ab13a740030a141a40012,
  0x80c4570002848012080862100da30805a33c2fc00660df270000408de835000018800c174210002008006cd068cb080960803fcd001a74803c0825367000cec804c080578901404c802c022fe4005a0800151030148802e0801433004d0480560800a39050fc080c40800e6b003b88800c080027700ed6080bc0807d53003958800c1cb910000a08847c00740808c9f00406c80e208003470097b0816208014bd001b84803e0c995000720517dc01da08000c103c6588262027564005cc36dc4005208001af992718802a080047f143ff480447e6a84001e6e7f40001c0631c80030d7a01800361f416c02a8080011b2a9034825604ca40006208010910261f480e8080493d000b7c8002080af7f0006988046140274002008026d5013d3c8022080007104cd58800e0800fa100180480100805e2d00f1d4804a0d1798000c0b0c90016208092410069048036081d2d90002008034,
  0x80668900229080d8080024b095ec080221d2e0c0030080006d05aa74802a080a3e500259880141d67200006080146b0015f480180800b23006bd480100813267001f2c805a080310909a0b0801408002e7012188801e0808b57006874800a08002a5316578808408002c5006ed080240802f830008b88042081227b0003b480440803be1004eec806a09e7831000018801408dc74100004080100800a9f034c2081640800047080009d0715e900220807c7300528c821608080db0006a880de0199ec03c01b248401520800d13006778807c08011a500b7f08012023a3c013e644070002c96387800121adb14000c05a7dc00280805b970010bc803e0800d3f0028108004060ca800500f5db800063213a400306ba64c00a6086c08500003080241ac238001408008830272c0806c0800fb30087f88012080280300535c84ea72acb0011a0800acf052a94801e1cc500004e08161b3000c3c8032050e0000f6,
  0x21680400260802e1f0021888030080006b080008303dc4900300802d4d00116880640800133080028106b91100243ec688006032f898004e202c7400c21c959800340800b99001e6080620811f5100028c804206c74800280800dc7017568800634914c004a01e14800224857fc009603322800020804bad010894806c080341901feec80300870c6d000154801808000e5052aec81a2080077304ffc8835a04dd3c016a08007270c3a40817203b58c00d207453800e608016970b956c80246c6634000608044450003888054080ae130084b080180800869001ac0801c08013c31d53f88078019a2800180e7468000608005db82aeec80aa0802593074d8880180800685010648800627e6ec00520806d990003188032168614010c08000a703609c8368080008304e844803408028bb002a548074081f82500067c804008019b101446c805a084f7fb00004880420800f5900a8fc80aa080838f0005008108,
  0x8003b3080041900cf8900040800dab03ecd0800602ef5c001a019a50003a080022d0c10148002024298000408006550054f08024114c4800080383180054b80d90001608bcd40006080098f009df88014082eb000466699b40036080026502566880c808018fd0631b882ac02401002f4081b8a7000b78800616d384002a08010a300357880160800115080018d01a9350024080022301c764803047e9d40084d90cec006825861c0102084d75f000068808846c57800540804e5f0148808030123ea0000c0244f80128082b6fd00009880e2128f34002602c5a800521d811c00140801c2d0008cc800ace44080024080094300618080480651f0003c08086ef012a68804e080010f019e9c80181f2954003203df280064080461301878080560800bb90018c48148080043f2e6e9c83cc080259f006e6480360342c0000e08f60ad00001c8010,
  0x80051b00f30c807a0e8cd0001e0883aaf00005c80060802a89002248802a7db69400a2042610007808093a70003a0801201ca0c00040e2d34005002151404ae0803c1f0004f8850a02364c0012080226308e08080260b776c0016057828000c08001d36db510803008002f906225080541a4af80006080028711fdb4800c080477d0036cc803831aa140048080180700bc0c80660801f490037a8802a87249400303bebd40010517404000208039b30425e0800c045bd8000c0803f910035b0801e0804b3b021bfc801e12cc280010138af8001e256c8c009e0d6a200046208524019e02cd78070a080002b0a8b448042080006b07cd8080c60791d400103f7fa4001a0966e0001e080025100b7348030172b34000a07aa90000c0651a8000e08017950873c480a608009a90dc05080bc082d6fb0001588060,
  0x7f27c00b2046668014c080a4ef0002f08070080283d039750802408050450016f880e40801997004680800208020b913615480225ab238000802b738014a08000b34e865c80dc1c038c02880800b99767a3c806c6a137c000608014bd119fe8801808000c70d0a28812808006f7006d28805e080152b0092dc800208c877900002880120800aed24120480d24237a0009a0800443056ab480320800971021008806c02c33000180847f65000040800a0802dc5071b5c802c3cfb6c0006080690b01b9588028069e5800440966703000010811808000bf01f140820408614805e80801ca301d538802c08057c5005f90803c08029c300a3b880306ab39800580805eb7000708800c080031d074910805008281e1000f1080b208006f10134ac802a08001a5058068800628b99c005608031990006208004080f5db0001c8801a0e1c04005426c11c006608051230022108016063e4c000c0803e29000e648024,
  0x6f054014a1f2de002e4576548000c5a3500002a080098900a774803a080402504f2d8800808003550bc8b880040895200054029cb80068c2ca8800fc080067918c55080ba0806d7301e884814408002e700cebc81f8080265305c744806a08017f5044e5080360800d1376793480060257e800ba05a8ac00207540e4003401ed2c0044088f7fd00009481fe080df800e814b3980012080380b003c9c801e0800a63004c98809c26fd300090156c9001b6076a34003008d96c001a0803d91000a7080b80801807004fe0806e0bda51f000004800c08000c708001b114ee350078a8c424001e045ec0001c62d0480014080244d001fa0804208065e30080bc823e0840bf70002a0810a10879c00ba082260d0006b88028080518f0389288008080a6e700618880642faab000380473c00058094ef000627d5424004e08017410019908162,
  0x812fe5003524806a0803001039d50801e0fff3c0008096bec001008000e508002cf02e85500060e66b8000808013af0020c88010080069d0b5938800603780c0008081bd4003408012411182e4803c08004070c770480020800e35004c88801001d1d8000c0800a570258f08012080116900372c802a1542a800540a42b000603428d000ae079d94000e0e6b78001608d57c004808032d108925c806ec19060002814c190009c0801edd02b96882f0a41118010e08000d307b214800a08001a3146478800c7283100038080005308006cd04e2810126173894001032f88c004ab2f5800052b735c4002c08004e100a10c8010080999b0007148042080095fc7ea208072080629501488c80aa08017cb1f749881c60574740086080138b25b910801c285d9800c008004096e7d98810a088146f00007c80520ad16000020810b9b00019c80340800dab002c1c8060,
  0x1fbd60006a08029e90080ac800e06aa30002e08028750775ec802a137d000066028614005a4222800018036d50002c0504e800a6021b7c004808028070030fc805a080004384db18801e0800593004434807801bf6c00bca7c56c00b816ad84005008e80405e26db8f000b8080b30300018081a00801e6d014a4080700802bf90010e08008422f90002208000df08f514800208017b9000c388094c4c26000248004d8000c033180002a0808333000f248026080001dbab4e0802a0801a6b001c54804808000c1026fbc809608038dd02c5f080400d0b90002408003770638b8801e0801a3f002964800e202270000a080009d08003d1018e1d000c088840b00003c8018228ce40060b866a4001475b354004e0800d0f002f90809c060b9801aa08399490001048546128ab8028201b9d4006060c634005e0800bc33b8d88807a,
  0x80246b014d8480260800b030842e0802e0ce4e4002408032ad020a6c801e368d00002a01c7c4009e08018a703c9b0803a080475d000414803e08293270002808040080004908000e91b360100060800c89001d4c815c08020650043d480a40803ffd014af480be08007ed038a4884da0825915000a748206d08db8003a08048cd002094802008008cb02674c803c6efaa4004e081fd3f000230808e1c35fc001a01d960000c0802849000848804e2230cc0022108018001208009f501fdc48008d82f14001804eb5c0046081fe590003d8806002ecf800386aa6c8004003607800140800a8b0027a0804c033468004e0800f5900bf9481ca0809dc300eb28831e08abc9b00001c80463ff0300056104fec0240080535d018394806c080006b080058104ee8500f4080ac57002de480660804f85016188805a033834003834afbc004e080065b0c4598806a021504001a08001bb0d5bb08018,
  0x800c6107b18480543a4e840076080397d01330880201ab8b800a20265c4022c63e124051608000e908fa308042095a681000024802a047bf8017c08015cd006c2080220801ecb00090c8038081e1670001548018c16b440076142290002a0800a6101116c805a3a3a28000e29421400bad6c328000a2c226c001e0800ec3070d5880c8080048108a7d8806c18f8c0006608005572324ec80240800dc932cfbc800c0dbbec00b20812d19000a5080a405ef4800246135a00030082830d000a40802e0800b89003dd4803c086db4300006c808c080026565189c805e080099b01fd58801409f190005a0802a1d08b2d483240800d011b4cdc82da714fc001c40fe5a800360287d40072080335b00db9880240806dc1005c6080227058ac00446a093c001e0816a0b0000c8800a08000a3018114804808b2fc00260806e890011088082080319104e714803c,
  0xda25c00de0800c6115f09084a0080044302ad30804c033c4800a40800b8d0063508022d119e4005c08049e70003d4801208024fb1144d0802ab2b1dc00300fe29c00d608002090185d080120803899018d44802a31a3e8001edb11ac00d808da351000024800c08001c100b5a48126085437d000048801e02c5d4001a0379d8003c080050314fc808054078d1800040814f5d001c5080180801b91002220809608002e3006dd4808c44603c012c08f314300002c83ac0802cb300108c812e0802f4d001b7082741836d8005608309ef00005c8004080d3930002c480da080a9c1006e0080342b2648004e1bbafc003008006230b76cc802a081560100052880320895d1d00008c800a03a890008408ba95b00001880600804c0d0008888002b059b4001802b204009c080036d00ce2c800a7e0018005008698d7000028800c0802a2f056d7080067c8c2c001608001b70fa3988026,
  0x2be9c001e39700800441b46d000360e0474009c0802e25013e34800c0800329960184800a082fbd3000060812c11f95801b8080283f03576883360801d1b006b54806a080015b128568800c08020b1001200805c0307d8001c061650005008009071455b0801608046d50003248428822df40034bbeaa4008c0800b23001aa480280802e85004bb4800e1443c80076080c575000a74802008001910ee40c80100800bb90088a4802cd3d57c004c0477fc00120802fa50a28b8803c0803c350016b08072111654000633b4c0000c6a7d18000e262984003a0800493094a588060080da0f006d68800208001df3167bc80700a477b700000c81160801f9d149ee88016080052f36bf1c813e08000a39a79a081d00802acd00058080ea08027730014fc8054080017b0d030c8010080062f2c7a44800e0868a85000188800c080018500b330802e080191b002814800c147534001e0800df351a80080ba,
  0x1f16f4001a082c15300053881f8081f35d0004b880c4080443b0171c082e2098cac000608f4159000030806e0e4b4401120800a9909b5b081be083db910002b4802802aa2c00de08011150710e8800e0800977007c1c8006080006707c9c080461e2cc4014a0800089022920809e08164e9000c7c800c2966fc00040833b9b0003b4806c0801ab103f63c803e0800419265370802e2d120c00684eaccc002823001c0038080003b05f1f480840800277081c1482e00806bef00e01c828a0800125080022d07619900360802ce904970c80060800d81001930807e080e35f00041c806a145320000c01ea0800440800259087140803c081c5a30004d8801e080079d0c3fdc803cdb6f140094186c54007a08001f705dfe880960800f432d8bc4801c14ff4c002413da3c00ae08008bf03b67080240802351023fe8800808331f9000158804e171934005a5d11c8005208002cf4f415480480803fad000d2c8030,
  0x8005b300b680802a08001e7029c1480a8080a3e500b98c805a0804f7b00093880460f11940084042e9400481b215400260819919000568810c08033c100e6a0805a08003735306c480ae035b5000500801d5d005a70802e0800f07007a948096081265900124880301810680006086bb19000024806c08007f702220c836e2381d8023e0efbbc001a0802e010067e8800a08d971d00003c80b64baa3800760826df700030c802a0800469d3483881f2684ad400080800397059f84800608001910c6308803c3735e0007c08043c70382c8802001bc38005204218c0006078e2800ce080485b000484801e020ea0001c3896280056027b74005208107db000708806808044a5000568800a06d6bc004408023f300a46c804e1e1db0001c080138103f3a880720802aeb000d7480ba08048a1006480800c08032750043f8806208024a1000b5c807c08006df0021cc801408549b3000034804c,
  0x800cf725da64801263cc4000a008008330a8180801a038d34009a08010af0b80c880243d1370005402ee480038080251300ea98801008017b900a0c88090080186700172880360800e21002a24807a1384b802dc0294e003d60dc56c00082f90bc002e048588001a326c54000604ac6800a2080463900040c803a080fc6d0000f0804404298800a008959cb00004880180323b8000c0803e87000fc0803608005cb5f24ac80140803ee700425c804c10b14401620800043c959d08236d60cb400360808c270003f88010035b9800540800b11004530800c080143301d62880080961e80054096d4070000208052028a94014618ab500360080739f00061080d80866221000140800a22ffec006850e6fc002833554400260800dff045f40801c0806241012d6880301f83d8001a64f9dc002808053470047dc807e292ea80014,
  0x802eeb0008f88028088b31b000048800c08004cd003750809e20c10400041cae8c001462657c003a0800067080031d0b0a9100120801aad01e7d480a2081a6bf0017e8802a0818215000864817c31fb9402ee06c460020a08039bf005584801c080134900216c8006197d4800c8950828002a0801ea1003c8c800a080006b1a22f08008b518c000041fcf68006c2855a000c0080006708000d3024de101fe06399c000c09345e700000c80082339b40076082cd1d0000f080140800c73001ec8800c08130190011f0803408000e908003e50199c9005a08002410074dc805608038cf05d868800a0800b510032dc86f8053b54005808ff64001e082377300028880562dda74000c193ebc0036080205f13d038801e13cc4c0078263f9c003614c7d0002a08006f1067c3c800a08047b1001068801e0a08fc00021b8908000a1240d400740801ae300fa7c8016051540006e,
  0xb79c4007e068048013c0802a0109dcb0806602d08406360e40d8003220ecf4006620b79800c412c960002603917c006a0801db30069c0804a0801e0b09940480726cd1c8006608009e30231d4801c0bc42400440801223038d748030344c74002a08011590062988016050dcc00120800293005c588026116614008208005cf012dc88108080033b6a639880241a0190001ec376a40020080137b0080fc803c0804e8500044c80300774bc00280eddd4012808008213c055c80c408855f100003c8020080a5e300be4c802a08002ab0800745006a01003cc3506801f808027c10474088270080a1ad0023a88168028f4800dc080013900beb08008079220004617ae1c006608069c5000678801a08014bd012754806a080a64b005f40805a0813b290009e4801807c47c0020080061f03dd9c809a047118008c7ae3900112080008b080009d06489d019a,
  0x864009000088804c0817cdb0000c0806e0800a85002984802e0801c8b0009d880a4b86ac000f008049370027a0802208097390001bc8096080032900ddd081a0081d9f50000d080540d16f8006408001990192c0807e474cfc006002fbd400140803b1b0126ec800c11816c003a080139f00267080783f42600014176998001e0dc76c0034989844003c0800c5f0129248032080b75500068882b201ab64030a026340003c03ef580050080221b0f7328803c0801525001c708048080006d78292080100faf800002025724008a14aff800be0832bc3000114804a139d780012080258d0013c48036080098902cbb88132081bea7000334805e22e4c8003ccf3bd0001202c9dc0006080075702af00804a080136725765c801c085e03700003c8050081e6d9000e74800c0801e8f0033ec801208002c5008ae880041af250002408000e908001cf06e119002c0469300036,
  0x800c9d00128080120800fb300a81483b4082bd170001f4812c1136a4004608f0700030082f9ed00075080060800eed6b41a4807208007b500cfc080905a25e0005601b8d40064080801500717c801a8ea5180040041b08000e0804ad50003f48030081c14d000eec804820944c001208165470003988064080035938568081e20805f270005e481cc082490b000174801e025518009608001910ba11480440828bbb000c1c80404786440008080358100182c8066080991f0035a8800a0395c4005a080625f013ad08024080003d4a4d6880620808af500040c809a08003df116fd082a0102f90010e081b5bd000e648044080425300b09c8010080014b19a6948002127528000c06e6f00042080800b0081d4804208007cf0d1bb8801e0800907076d24806a080611b000438806c0fe640001a08007790074b481021919f803e806e62800206de4b800604f48b80028080c0bb0045d88008,
  0x8000e331383083f008000e50426308008d91ec00022080089b03b9048012087087100016880900586f80024080282101f77080a208001eb00849c803e08001d3085670805407e0f80088082e0a3000498803829a6f8000a080317f020f1c80020201b000643dced8006208093dd000fdc8018b560b4000a0800191048d20801a0280dc0036080144500158080e40803f0d002e5880a20816343002744800621dfb80028080008b057cd880140827e9f00019080340796980008080e8a9002f0882f208001390b1f5480aab608c0016c080006d0238f880b608921bf00008c803006c04c00160801dc5114db0802a0217d4007e0800db700bfa0810808013ed06cbd082cc130d7800ae03dd6c000a0e15e8002408008ad56ea4080020800b9300152c80484c81e4004206581800160804705000924800c081b12100015c80080bdac400400806bbf019164802c0802dc501ec8c807e,
  0x8026dd004588800c0801e3d0b8e808070080f5fb002d60808c292da8006c039c70002a08276ad0001dc806408005db00a1dc80180862be10000e48036082f04500022880f202c584005408000ad08000bf021a3d000608002b30063e0800aab603c00c608046250015c08116026e1c039c080048b0237ac83520800c6d01a178804e07faf4000c0b9c040026080675b000428801e0c080d3000004802e080080f0425a080b6082703700067c800408079d50041ac80060457e0004e080661d000abc800e08014e7214708804608032cb0359c480f0068c3400b60b8a90001c052848004408046810003708058080067f025e6080980a64f002b08758b0002a080005331a934807a24651800240800427004580801008000471dcb20804408025d908642880340802ccb00093080c20803a51000c7c8024473f2c0058088a083000024802a080562f0047a080bc060f88002408012b5313f608270080812f0130008028,
  0x805713023c30800c3abff800100805c4d004008807a1132e4011a082159f0000d082dc08823c70000588486083a3ed00025c8048055544005e0804e4f00054080b480a168001e080619d001a9480420800ab511c7a880561283ec000420369400423a0020000c0847d8500004880560800bf513723c8046089d30001e0b8974000e0800e4b00c668803a7f8e4c004408017b3011ee480100800ae7003864807e03e3a0001207596c00ce080064106a4608064080463d000e58800e3369ac0016114810005a0a55dc000c4f9d6400263e3f78012408008bd7015b08024238c68005a01a2ec001808430270000e4804201bfc00020080004f26930080a008018b900e4c081e2080169f000a84824a08042c50056e8826c10001330169108034055fc8000c08002e308003ad024ab100060800edb00ba6c8032080e183001b20805a0801381000b9c8016080215f001a408014,
  0x693f5400420800c611f7d00811402fb9802ba16ed840070040344012e0a5981300000882bc01eab001649f1f48002808028030425888002131a14000a080082305208080bc08a7d4d00009880180803e65000f6880a60807f8d00510c802010facc001c019ecc00025b45f000780800c6d067160802a08002813d6bdc80120800bdd0280288030080092f05f1e8801608001a50339b480260800d8500df9080a023139000240800dab003bb8807e080009712ae6c81220800a7b001a6881b60c8d1c03b808041bf00b61c80120800287014ef8801a17f74c003a0809f95000420802a075ccc00068d09000030045ae00018080c895005a308014329d280060080dc8006608000df07f954803c0800eb1003304803411454c0006227490003205b67c002a12a8b8003c0804ee90019a0803401edf800080817761001b58803a0efdcc0002,
  0x8026d5000b34800e07f2a000062463a4000408a5dc00b60801afb000b60805408004e100c278807c05acc000380ed41000cc0582e80034051cf0001a080002b08000a32a20ed000c2973bc0010cd13ac001a0803277002650807e080136905b61c8216141a880064081be53001bc0803caf54f8004476e34000520801ae3072b1c8012080029500b418801a56d1ac0054249164006a05308800206efd98007208035330005e4804eb3961800fc01bb9003ac080002f080004f0a1119006c2b79a0005a05ed7c003c03845402060a42b801d808023950080588138022758003c0643b000380803f3701c160800a50b20c00260205c00018130af00006089a9af0000a4801e320d6800180a848310000088016080386f000aec80380800dcd0648ac80ccb88c7c00a008cd58300006c80120801591039180807e,
  0x80012503011080285407e0002008001af02ae60808a15e5dc000c0800c89003074824008080e700c64480e80805315002184801807dcf400260813c690013a8803a0800a491cde8c80540449f4001a083dda50000c880640c4950000e032234055e08002510078e880160801ec7005d84808c08004bd00445c80040959a01000024803008000fb05220c80e638fb0000281be55000061000025933b4c803cadf9f40048080079d0033cc80080abc2c00160aeba00002118e2c001201c9580018080ba6500266880d0276dc800560804b0b002efc80b82517fc01a008001670523e4802e080132d0cf570801a080018daf74048016cfcf3000d80dc9e000380a44500040215eb0000221756400040800ef90023f48012080004908000e349ed81004208004ff01b2ac805c08000df080044f02c4d5003a080431f001fb080fe01f2dc000a3a31400120080017b64a28084c2,
  0xb8567c01500376ac016e08b62800220804adb0064a4801a03520000281e22b0000202f9fc00480443ec033403021c00920839d9300041080ca08005e759f6048002080444b002488802e08000b303d3ec812008008dd02f754800e0800e5d0b23c0800608028db00cd34807008050c9000384800c08013d5001fbc8044080027726537c800a11bb600012080055101df6480c00812c1300407480320800a850a629884cc08006830c240080d40566a80016034e9c0024080327500a59c800e2301e800160dbe1c0068080b9470002d4801808005954d61ac800c0806c9100050c8022080023314f7c081042ca0e8002e2b76c4010e042e40006c08009f50199688012080161300c1d4803e0800b89001f78801205990c0082080007108004490691e100e6080385f00cea4807c080972b0031bc80740800af30361b48046080094d0044e88030080b2130009a8810e0800209035f7c802cdbea640012,
  0x47114008a0ddb5800160802a2f09b27481100974bc011208e17310000188018032f880026080090701537480c050a5fc00580874a6500003c81ac0802a83000b5c81ae080135d001008803c080329f019260800e06169c0024087d9ef00007c80cc32507c0076080016108003e5029ec900864ab8c4006a0804c3302d258800c08009ad00558080484fb6f0019a0800f671f4134816805e034002408002cf0310c48034081c8530001bc8008080056513f394809408318050000cc800c08a8f4003c08001af02b2b4806c0a4ac1300000c81c47dff3c00460251e80002083114700019c8028080014b0dcd948440832d2c001208001cf00cd30800c0800a9300a618801c08009eb015e40806802cff0001c086645d000078802677740c00220275e800662ce8e40032c54208007c51318000480800581002a308144039018006e080259f03661c80360804fd90003a08096,
  0x801da500b070845c095cb8004a8e722400ae079448000a0800115080023302f19d00b0a4686c00060a96280016080a4cb0001bc801a3e189800480c15e8003675322c02a601f0a0000a0889eb500006c8032058e8800101880e8001e080762100162c801e080637101dfd0808608001e70800241085a2d00280823fd100009c80e40b0f04002c253d9c011285fef0003808301c300010080c60800c5f0bc9fc801e483aa8006008005030633e880d2080038b004cac82a4080028d05595c804208000975adcc88054080021d0374a08054080026b00cd68802a08021e505391c800e08007091ceea880b2a81bcc001208000c7459fc0803c0801619022d58804815b958000c080028300d0e0801402a3e800a808048970074f880cab8d874006e08202a5000268803064ce38002e0486cc00420cb80800ea0800b2906b25c834a0800a8101d470800a08000251686cc8020,
  0x6e64dc0052080006d076fb08008263c20001c165768003e0800b2909f7cc803001af140046080214f07b000800c080013308001b1016b49000208022e100074c80340315cc015c080143304050c8764080091d337b5c8012111698001e08043390092ec803408003a9011e148072033870005001e610009608014cb002b54800402b89c003e08001d3016a0080c43b3058000e0807033017a2c80541a8c84000a08002ab2a8220801e08856a3000084802c079084002a0800191aefde8806011f558002a08003ad05b7a48028af0644001208059ed00d6b080320800061105eb4c02a08008bd01017880100803ab70010f8801e2f88240024084e1690001d4803c0a8d18500000c8314573284002e0802c39001698803c08000d308001671045e1000c08c705d000078802c8ebc70002e0800b2d00245480680c45dc00120bbf600028280a1000660804bdd0008f4802c0364e4011e,
  0x800c7720d7c880140808f530012b08010080016105145080440516280018080038f0d4b188034cb31f0001203a6d40152213ec80612423af4007c080055d5d141c802c038da4002ebe04e8000e08039830007f4806608044bd001c30801208018d90c80a480840fdec401085901940016083acfd0004388002080356f01066480060803209005d58800a220a1c0042080230902064080b0080330704e16080a00cd3200036080269f00f8dc800802108c00160800287050e088006080040f00acbc802c08028970d97448028080524b00c27c801e568ab80006080017b07fecc80ae080745d0004e0807e08002c5b3202c8156080bcb9000138848e0800eb10160f48154027e7c02120adb3000100a5ab000083291e000100801a2d0207c0800208098090023148004033e34001a0801d53067480800a05bc5c0018080793f001b54802c08000a308000ad0348a5002412dc040024,
  0x801229005500818a08005570136bc838008001bb03b4d4800409a44c0036a85a18005008005cb0527188004080a22f0001b0801e0800859003a2c8008080033d0c9784801279e760003601af0c005a08032a7009d408042193f2400d608cce9f0000308024b98578001803c108003008005093893e8800e0801391003c1c800403a1dc00a206e550003c0801fff0012488108080051701f6c880a4080000007008010e701086082b40815c730008a885bc01e3c000c20801625001e4c801c080031d007c5c803c0eec7400260803f6500fdc0801c08008db02812880200800283010748801608007cf002d54803208017b90061b880ca085303f00009c80380802923010edc8036080033b3f5c48801c0659100038113c200010080004f06588080061049c4002a0801e89000ba08014080303b005d28801201e1cc0058085c7f50001bc80180800cb300f51c805a08023290018c08008080003b0480d0807c,
  0x17db44019808000670620e481dac94a38027c197fe000104a2ec00030023760005c080b2fd000328804018ff48000c080f4450000f080085704000010028fe0001808026ad062fd080560801b7f087364800a14931000120323c400144fd11400a0061aac01708a6ca401f208000e50c4d2082640516f8005a080f74f000cbc8016dc28880048080d081005388801e080197906e1b4813207ca880072080033b00b034828a080085318e5d0805e0cbc040036080296f001c38800260cf8c003a080184316317080560f3184003401ffa4002a08f83d500001880021a4874003006504400101f875c000c227784002a0803db5000be8809c0809a75003060800c0823d1f00007880020800dbd002a2c80122f5ee000fc0800f6b0637a8829a195f7c004c3d758c001202bb78006609c5340056,
  0x30adc0060080042701033482f408001a5080041b015d2505f81ec69c002c0bf4ce5000004800a080035f1c5000804e1c893c004e080006708000f1150c79001e0d25c4001a0800515004558802e080138b03d824800c08013f9014b8c80f2080008b115c00801c036468001401b920001cd126f8001208053ef00258c806007215c002c01a894001801c244000c080937300046c804cd2549c0032081500100165881441bbf600112083834d0001d482d2184c2801b008002390076b881980860d8012c05d7f0000a0829363000924800c082185700024c808a0801d750f22b080540801885040ab880440800dfd128d40800a080348100a044801a0801ff30007b880100314b8004208003f100855c8012080204d002790807801c8c0000601c3ec00081fdd4c000a093492d000030802413ed3800380812e230026f88022080166d197cac80f008001330189b480f20800b650226f0814a,
  0x80827b0003cc800e0804be5008b30804c6b3da800b0087a10500002882a6433f0400842aa90400788c1d2400de080452b0033f88208080597500b4a88060cc5ef80104164b600004080b76d000888807e0286140018080017b1171448032080175d0164d8802808110930000d880240800fe92286908156080003d342204800e05b5f8006056b378002a0625240030080b7ef00049c8022057c900024080079d0082c8804e0800b2d0d1c64847a01a2380144080018d198c308002085684f00026c80340e02ec000801a89c00780c2dbc003c08066eb000b2c800a07ce48003c134ca0002ca1b92800240b84c000546c1888003015a4f8013e08005e70100cc80360bcb30001c0800593afedc8802605459c000a49fcc8001208073030004a4805a080228702b860801808017a50015308012080014b1f3fec80026d59c80042,
  0x6ddf4000c080092f7cb77480420811da10012c0800c08005b3014298801e0812ae700093c803e0801b470c9650813208085db00a33480465c3280005c276aa8001008130cf000318804a0239fc00de34b2f800ba0802a730515cc800a08016552dcf3080180b9ca00030082a6d10000c0804214a684000608004815f5fb080787a99400024080017b7718e88008080060d197d8880280801565000e2880243ee65002c408001010800469019b7900565d03ac000408001cd34eccc803e27ddf8007815e2e8006c1bc7f000c45f641800480471a8050a0752c4000e027158007e088f0400900819de1000f4c8058080293f0027b4801e0806da5001b0080740805c29000788800c2cf600000ab17d1c007a0804bdd000608803a08003df08005170041dd0054a1d14400860804253012730800408029ed007f6880300808d85000258821e25676c002402fa4c004c,
  0x80023900cdf8800c08009ad013c50806e0803ba70033ec8012795c1000480520a0001808019ed0026f080700801307003b1080128f8f1400720b9478001a080022d4cea9c801e1211980004092cd000260802821004ccc800c30ca9c001e220a50006608017b9001c248058ac368c015e087ee8900003882640800c070089b081c20800c0b01b6bc801044ecec00181555d40018dbcc9c003e085f653000050800c027338000ace67cc001a03b5700046080119b0d9e0c80240802a9d00104480740e55c401da056920005a080067f0025b4817abe9dc8000a0803a4b03ca748012224700007a080cbb3002d4480a60342c0000e080137b0109ac8052241e000060080069d00294080d40c39e804bc08013af00b5a080581e4710002408012b50058f8800c0800a31029c708090098cd000088879e0001e71351c0064,
  0x8001330211088024080011b028410800808000ef08002ab02f18100160802beb03b22c804a08090fd0010c0808208001af0527348090829a94000202f4b800e82800003bd7768c0140609e000780800f0d002090801c072d08005a54c50400320262a000760809215000e948128080017b163f7c80d6080d157002838824e0c250e70000048190080025101d19c834e0800b1b0015608074080539f0034a8804608000897c70f48026ceb5e00004080062f30ba18800808001990e3c38800a01e0b4001808209b70001d4802408034ff001fa48002029968001254fde40118035fac0002024aa0001e0565840060080021d00b1ac802405d47c001c080011947346c818e076868001c66969000b0045f70003067207000e857630001fe033774002402f9f4008602dbf0007e0800859007364804806183400940801931033edc82f0080a291001184800a,
  0xba9190001c0614880002043db4000c080030501d42c8024052ad4003608b698d0000b8802e080021d02451c80062f8920002408002ef35419880440817e450000b0801608007450dafac80208b8c340024c6d604002808003b30415d4801a0802a8b008a088100d2cdc80078bffec8002c05baf002761f028c005e080030500b7a882dc0800137080019905415142240803b7b0067a880d2081825300037c800c08268c900008c8096080016f08005bf009b0100160800bfb001b2480620801669003bb08070080166d008b50800601c53c000208016c30051e0802a0805d65000c34801c0a790400aa08000172b3cc080040802ce901d778800602cde4012c174684008608030c706d5b88058080077303ab188074472eb0005e0800e2f00e8a481f40805f5d022a8484c608000530738008096080f95f001b0c802c081a9bf00038c805a080078d0b8d68809618e41400726d764800160800277012f9c805a,
  0x87f69700002880280833565000168805c0371c0027407fe18012e08001af74810c8064a35a2c006208005cb063b50801c080038f00454880920c68b400241191bc009adb89580030091c53f00001880440dc0f0004838236000ca0935e8100000c802c080235311e04c80244e9b2400040a047d300000c80980952e6d000014808208001cf0b80b08050080015b27119081d808005d1335460816a0480dc01c02ea28c00120800dff4b6e288026059674001e080010f25042080b8070a1001400782f000460800239080055700cda5001a03e0f0003c048728000c0821e290000a0803a361b24002c0808923001f9480a80801d210ff94c800a08000c71c0a70803c0800e350121388012043e84003e053048008a080962f00070c817e08046c902bae8800c850dd000480804c0100516081140460c800e008067bd000778852c10d5e00168a505700020,
  0x8019150062d880340817267000f00809802e2100034080890900046881265ec62c017475231c000208039a7004030802a08337eb00058480240800d69004e34803c0830799000424801808008e1045d0c801c03c06c00b6080009501ac18801c07d43000961b14c4004e03a548002a8ae574008408001b1064c2c80ba0800557002aa8809806708800820809cfd0046d48044084d6f30003d480ee1a7720001402f548002e08002e3005ea481d65d5ad000462e59840182084c2df0000a080540803d730054e8801c03fcc0001a0b05e400340800599079c5c80440801297005434811808006df080b8c81aa080078d007ed880da0444040006044d28005a0806e9f001ad4800c08020ab01f0048012094d7800241a8b2000460801efd04ca6480ba0854ea50001e081e80251b000040802363121ff8800c086497f0000308012080700f009c6c804e0ee4d00014,
  0x80010f080013301b1790018083b43b000148804e080af7f0008848004bc14bc003616bbe8004a041fa4003408001f315ea84818c08005ab0092f481f2027ed0002008002a500ea1080463eea04058403015400ac082209f0004d4802c05923400180802c09013994800c1b7ffc000408008db06cb1c801a06c2f800589108d8004408489fb000050803a080a2950009cc80020806c8f0011f8801c080019100b1c0803e050a640052080008b08002c5020461020623779c009009bbac000a08001bb731be0802415a428006c0800b291ad840800692ec7400305fe194000c057b0400a80804aed00042c834a0209f8001208002a5b87ee481d20ba930006e0d21840070080010f01613480440803037000d2480a6080163912e880801a0804a6b00062c803606196000300deb800034086b980080055378004208044f9000aac801e08014330010288078,
  0xb5e2c00460800611447c788006080035b08009a90046bd00062e5630004e473b2c005a081afbf00084081ee13ae2402d0080326f002054806c080159100526c8046080f5c90005a080080355d0001005fb500044080050300371880880805fbd0010f8801808000bf148968800c1e33f0003c080575f011358802c048e00000413117801561144ec004e59c97000fc3cf5b800e427c7b00198080008b0800095285b41002c0803623001b98804271c71c008441cf8c004c3cf6b400b60802fab000a2881ba082b40f00009c817408010913f15548074096de750000148072080065b68cb70801239f16c00240803dab042c2c80181421a400340821be10000cc800e0805f27000ef08112053b44032c08000e908000fb05182d002202e650001e080300101faac801a08027a7007d608030080001f0adf00800a086bfb30001ec806e0804e1901709080c00800dd3001010802803a440002c,
  0x8c7dc0030888514004c0fcbdc02300badf40064080029305486480140818af900149c802408004c702346480120806ffd000670800c0252c8007c103fe0028419f9b8004c046ec000cc025f380198080001708004c11a5d8900440878b0500011080160800fad015cfc808cbd5a4c000c080349701747480160800397023e68805a12ffb4004e0800137019608800c039780000e0800c7712454c8040099d11d00000c8140080405d00356c81ba36c21000260584840030080010d00f80c812c080035f00ef748076080020b1e720080a4938b8801ce08000970953b4808a057088015c08006ad011710817408001b7080043f015c5900240802479000860800a0802e1f0012b4805008009891e2744801608050830012c0801e080014b00e7cc80840ab78f100000c804e6f77a0002a03423c009601c26001460c241c5000004824649937800669c436400100b18ac0014,
  0xd64f400240800d87006144805a081a6090001e0806c0390d80048080116916c1288018080048b026e98802c0d64b0000cb1b4f8001606c06c001a08000c501217880520805e2d0038f480540aeb940038160ef4010e047360027a02dd1400c80ceeac0298080276d02924480b60800e750922c080a2083e4d9000134801016a85c00321e13a80016080040900837c80185c1f540012080170f140088800616b05400202b555c00580801eef0ed924806068f8d40290d06f24004627c270003e77adac00700800557044544801408011c50869a4801235b298006634f52c00301635f40286080224b00723080380800e6b7246c081fcd999980048080015d02d588801808005770093d88018060a9800980802b8d00695880ea7a99bc0022080014b2536b0805a08134ef000714801a08002ab34b96880040800bdd277560803e,
  0x549e4001e080006506e1a8808c097f0000ca01dc7c002a3ef4a800140800b2d004570805a0faea4001608000bf08000df0a7cd1005a08035e70799d4801217aca80012080b2d3002f1c804e201e88004810cbd8007a0a2ba4003a7bc780000873943000400803f3b000c9080c80801949000fe080420652b401ea08001cf038da88024080003b08000c106bf41006c03886800f879aa68013e080ae4f0078ac81e4080028313e56480264c943800841f9720001c07c21800320800f5303f6ec8028b22bf4005c083d68d0004fc802802070c0012080005303586880360800aed00668480380801a690b4b2c804808007db0c309480520803929029c28809008cb5f1000018800cba3600005a08151bd003174806c26373c01d6041f380054718060010e0870ef10000c482d0081b9b9000634804604843800060801387002bec80860801475015dc08052,
  0x802593015d4c801e0800b574d6d40801eafcfe400286a61ac00440206b4000408010730104f480200805ae502ab748094093ec6d00000c808002671400940e19b400064570980044080005933b680802a029a14000a080137b0048d880122f112c001a08044a500034080700592e0002c0802e1f0996f88072080a53b00b404803408000fb08001fd0bd54d019a08004273a62b88018080623b000278805e080018506231c81ce08002c5061f80818e2cedec002408199af0000a4829208452030000d880320803af301199c800a0808ab5009780802a0800d816bddbc80e01710a400cc0c2cbc00340941cd700000c80681b8f5c007c08007e1214104800851244400be080020b024d38800c0800d01060f0080120eaeac005a08ca7800a414bf6001500896c0002892c2500176040e9400ea0881e210000d0850e0807e550003548002080095f0021b0804208919af0000dc801c,
  0x19f6c000608005fb39152080ae08036cd0338e4807c042354001e0801a6b002cd080567c238c001c083dc2b0005c4803847582c004c08009fd003dec80d802e98c00320803ec5004b50804e0806449000554806006ddb4019e08484690000b88310c5395801380801c81000b588012081075100399c806208524210001408084042938019803b21800580800b2d00fc4880244449f000360800265244ee4800608000bf023f58806e0802cdb0078a4827c038c84002803294c001e08016e10027d88044767090000c085b9cf00002880163a8e04006c080018513f3bc800827472c002a075fd000040837d8001e883e3c00067b1560003c20d618000c0803e1d0074d08048139440006258b8fc0016ce4810003c0ad0b800c8080edf5002ed88088067f9800480818c9b001878882a072e6c006a7c86000002,
  0x80098f3e1e5881520802fd1000c4c80ae080026902444880a008c4bb300001882a001d3b801b20815aab00037480480e4ee4006c118ad400341114bc001e080ad650053e8802a080229d0014f480200801583002aac802402227c0004058a7c005691ec68006c0a08a3b00001080220801e17002d5481140800097075f0c820408029e902f5ec81320cfcd800140807a9f00e29080280800dc763d26080200c4ba0001e298ef400060801b47000ba880b808207530011b880a8080b07d0016f88110080d3b10016488012080380504ff4c803c08003f1013ed48034080298f003894807a080048b075140802e2b1cf40360080454900053480120808d2300a20080800803fad0005008046081e83b0000b4804a08046450031a0800a08058d501074c802c08027af00eb7c801e6fc4e80082201ec4009608018d1002c588336033cfc0044161e34007208001670dadb0800608187d9000dcc80160801a1104a5388086,
  0x6194000840b976801b4080cd97005f1081d60800a6303e62480040830f8f0003e48038080083f00529c80184d6bac0094082707d000924803c24129c00261080500024416218004c4c86f000320e5b8c00ac07f3d4007802fafc005c188f9c00240800f310010f48090080dca9002b54805e080002f080008b43213903e00812e270001b882fa0808be100409480280828e110002c480b6177058007c081e0f100054080062b6ecc0024022c2c0012080127312df08800c081ab130004b0803c0b0658000e081329700275c806008046c7032744802a0800b510017f8806428674000140840421000148c02e26db34008c05641c003c08006079a97e4800a081518d00076880ea08012370131c480aa09f9b0000642ed0400040d8c24003002bb9c001e08001255c094080500800d2d001ea0800a166c14012c080089b011d3c80fe0800eed01f3788178,
  0x98de9d000014806c0c913c001e061ba0002808008ef144870803c082574100022880020801ad50b0c0c806c0800277367b2c80040800427059dcc8006047e980018209418002438c2b00018080732b01134080122a88d401160b0c5000ae080207d00252480960800af1006bd8800a023634000251a37000a88ecf0001f008060370062a0800c266bc80008a78678000a080327b011bbc807a08d94cf000050803c07947800780802ce30848c881602667d8028808d1ba90000788020735fe8006a080004f080045503a89d001417cdec005403242c00883f37a4005a08004bd0a31d0803c019d28000208001b10ab7fc8052080020902241080481451a000180481b000504884d000780800133011a20802408027550050d8802e08043a900047481940805045004d8c823e080010f05839880c22a2594003c11e3640034080e22d00033c801a,
  0x80078d021ff8804e01fb34001202cd580018113cc80058139c0800d8080263f0081a8802c080040702b100804e081b419000104802a044210001c08d46c30000788066086e5f300015c80483a59cc00080809b7700030480a208001df08004cf010dc9000608100ab0028dc80160800655033570801408580800240867583000080803615dedc002a080ba53002240805a08002810076b4812a08001a500f37880800802d7100d2c8807008004a3011bf881ac43468004720b189401222993a800100e0ef800300a5af8003e64b08c0090080fa97002a8c80101b7f5c00360257d00006377a24003801c0ac0096080015d02d3e8809008152a1001468802e0800b5700b07c803e04fbd0000c0800269221a88801208030b9003dc4807e081a77d000278801608012d101011c8098544684000a064d280078080089b00199883cc08007ed0824a0841010d4400006,
  0x80057701e21c81a6027f28009c15cb30000a08071150005348018080031d0f2664800205d5680028080013d015cd88008080029500cef8806008065b9006e4880641fdb2000360ec154006208002093641b08106022e24002a08594f1000150800609414c00860824f9b0004288054082541500007080dc100001347c148828e09d2f3900000c83e608001eb00cad08012080003508000fb06427500600800f53017c5480040809f890002c4800c274764000c046b3c0008118384000a1a35b0000e08008591369dc80461754b8006e067a74009a05f9b801100891e8008443d6500078080e9150001a0800a022cec0002058498004c025cb0002608030cb011aac80a60805b2b0138188044cbec900016080580d004e248042020b200044081ce89000598815a02cf9403a2080332b0008a08288087a5150000308024080b7d10069d880600800f4f0093188050,
  0x8014710e0ec0800c080047f01d2e8810e10ab9c006c0800977003d0481860804541000578807c0800a99021f90803c0a3a28002c08000a7080017f027b6100a602c154002c0ead3c004c17103c001e10d748001a0801edd00116c801607efa80006080198100327c800607bf9000440801583038c0880820801d75065cf480060819513000378801489eb70016201b974001c080bb090038f4801803ee4400ce0801df5015478802889f32801b6131cac0296080149f003700815c0807efb0004e880420bf4bfb000004801c0800a810030548006080007108000f146e481000e212e3c02d0259b640034065124000808188a7000bb480a6080003b04200080487f53f0000c1d0388000202500c004208008a5bbce70804e50e0dc038a049720000a08168ad0002ac802408010211c184480181a607c000608012fd0796f8805a08013ed0010a4803226bab001ae,
  0x804faf0013e4820e0490c8001e080269b000dec801e080016f336e10802421bec8001a080055d01bf44809003e44c0010318e7c002a0d2660007a05c264012623c5a000d60800cbb43466482ea080095f0d68e0802208001f302d93c800c08097eb00152480060800aab048a088008188668006a080011902325c800808003d108004d500446d0030bc8acc007208019a30020c08024082506300057880040806fb500ab30801424246800120beef4007008205550000fc80a40800a679e63fc8034447834001808055a900066c804e05b3c8004e01da9c001802355c024e08042d3002860824a080ede3006aa4806c080078b069b1c800208da90002808019970c31e0805c43dd88006a0228cc005c08004a9013934801260cab8004204852c005a0800bfb00e080801010000290ab720801208024dd01041c800c052ddc003608009f50656e880c808008f90037d882f4,
  0x81f6270000c08074080079f0076488148080184d01a0e880c0080006108000d34c2f4901200802c57040a28807804f098004209c1d2f00000c800806b68c0006083c38003c0803d1f007700802a080040f0e5ed480480fd4d400460898c63000030801e092bd40080057724007087ed0c00de9155b8001e1e4464008a17ad9800320854ef30000bc81961f0db802d208011a1038af4805a2a3c80003a0800c25031e54802c15130c000c04639c00d04e765c0092146a0800d808112a50009b880cc0800481060dd0816c08007c9007c688096047d6c0012025698004e08003d74fd3348024080a4570011dc800807f43c0070019b24003808000893097c480661a1d8800a2022d24003a0801fbb0c7fe0802a08017b9000ad4800608011453000c0801825d070002634661c003a080008b08002810375f100aaa32b54004003c5f4029c,
  0x20e7c005208000b508000c151a8c1000c170268001a08030d7000a64801202d310005a12991c003c088aaf100001c80363452f800280842a670001088138080149f000dc880ea795ef4012c1b417c001a0543b8001e08023bf00189480040352a400fc0a39bc003e0800cc700bba0801c064a28009e79de24000c080099b15151c80ac2fb68c03ea21373801c28ca4d4002c2e3634003c7d331400040808335003c24802602378000120800e1d2dce0c802a4df6980064080003508000493bd6c1000e0809f6d00037c8012491800003c054f580006978a34002837d40c0032080abc1000838805a01bbec001618904800140553c0001c080006709070880320806e03012d34809c0801f4913aef482ee084674100007082a6080de5b00155c80ee08000a30c2268800c0863df90000308008077740001e080013d1c7b7c8022,
  0x8007f7004290801e08002e72a437480840801e490027e4808094c6f4005e191f10035a368a54000611ded0000608265c00623351200006080071300410c800a06a5c00014080082100ef98809c1ccf600046a16e5c0036543b5800488bb8e80050080ba1700368880cc055060000608003f12515ac808e0802b8d000fa881340414b0012c080107b008e588016080084100291c801e080016f031f5080b608249e9000284805a080005902b4508058080050917c88080a20810e2b000c3c80140800d5504308481bc0d904c021c080013300fb74800408e94d7000024803e08008cb0d79e0818a125f1c00d808016130593dc803066753c00320a172800b208002f90b2ee4800254f5f0001609381c001e088b78003069a7b80084080dbb90008a080aa0875eff00013c802e0800b11001770800e30d9e400420812ca10005f081cc08004bd003228846a,
  0x83a265000168802a08000892772cc800c080085900a61480aa01d4f800a0080260500e95883d808004810c1578802c080144500112080280801ac914be30801a080e71f00055c80060802c8701aff0809608e53e500002c819e04b458020e0800d0f84485480600853ba500003c80443823fc009c082813500005c804008002f904a7e4802a080017500e718803c0800b03109c8080440b4cab300000880222438040014080141b016c6c805a081058f000a18802808006fb00685880260808c3900800c803408017f302fd6c8020080214f00469c814808e908100006c83c203488000304a386003fcb531f800b4046540000c4787f800601e6d8800040800f310c4620801208011150021e480602a50ac004808f614300003c802683bd20005e08b0a400420800161040f208006088901d000084801a3f7be000049c7b7800360800905018d74801a080059f704ac8801027ec28001e9315fc0096,
  0xb61200016cc1fbc0084080468100138c84328782f8001421b6e0004008003a100c3608038147190004008149cf0003f0802608deb63000014804e08024cb02700880280da028002c4ad8e000b40800ad950f098800c080006108000710963a1006457bdd800366d26cc0050293cec002404eadc02761d64e800e202529c002075f6bc003a01a22000086d85b000780817581000b60802e080501d000e348044080e831000724803408010250772d480a804308c0132080015b1c9aa0803e37f76c00ea0a42d001a403ecf801da080378d006c94800a0dff800060080082910efc080440a364e900000880700618a800f60800ddb0f8cdc830608001df2498a080303f4b00000808004fd352cd080660809665003a9c804826090c004e52a7e80012080028d041f148046084a0ed000078807815cf480020080078d00e6188058,
  0x82e86d0001a88018080020b067c5880100809a7f000b5880089d3f180064098a900012024fcc00320800125017188801c3e18d000206b65700052080263f004e6c803006686400849293c4000c0807e0100033c807e067890000808019b10389c0803607c174000c091b7cb00001c80040813643000d44801e08009f7001758802a08050d5032334800c433314004e1fc4d000361000083024ffc8158080264b0e2a1485f20800edb0013b0828414dc5800180a97f2b00000880640801279006d508002d9e914001c080e35700660c8002773ad0000a080dbeb000bf48002080d43b000268801c08008831f1ee080206ebfa00010022800007a12cf14003c095a4c000a023280002c0800239b700b8803a0801c270f93cc80245d31a40072049d880032081180d0038bc806c03dacc00dc08032c90465b4833c08045610005c4800e024d000030,
  0x801541000c6880348723a0004e0800199018234801e475218001e08022a30136a48002157e0800e4c274400016082baf300021c80180805083000a2c800e080068301208880100800335251bc8801e0801b9d0dfbfc807e029c7000020474f4004e0801933008e30805eb1648c00ea08337d50000c08098040d30008e080a65d000204837a16298003ee084f04300014480060803edb05eff880240a7fd000c80265c0000c080006d08001af1a32a9005a071e04005205b350001408025730065f88004080d15d0007e0809060150000380805b19002690800c08011390bbf5880280801b25001d88801e08006ad065e1480080450bc015a03dea8001a08017f509d60c801c08016c312fa14801e080004708001d3091681016208012af44c37c800808001f326ed3c8054086954000a1d47b0000e08001fd03982c809a080009755f02082a008072e30007e082723a6f4c017408545ed00016482be,
  0x2b38f0000c0817a3b0008e8805052e0b8001c03144000380827523000c70808a1b8fa40024041c5c00720800b6f0daa10800c080032901e4e8807608008ad32763c8026080004f03e6c08028080201d01563081520807edf00128c863a22987800ce13a4f4001e080e3c5007480807c0835e090000a88026027bb4002a202a08001008099e5000a688078080bea9000918800c2a33c0000cd22e38005003209800280818b80014080125f295e10803408069e30010c88024080025704092080201cd5a000302ef040005e08003fd046434800e08004d5004a08809c08013bb001f1080180801d7b004a00802a080e7890006f480a209f8bed00000881fe080e6750004cc85fa0d00b800642d8b50004208010f100330c802a0ed198008a08002230096e4801408739bb0000a480400bde9400060eae10002007ee50008263ad1c0018097164004a,
  0x38908003a036eac013a36fa7000aea279f40064084a8c01bc08011a500b814801a08002a502af208010082d81700054080740804e350349b8805e080038f3009cc802c06063402be05f9d802e80809f3700687881200fa748000c08e0f710000208022cda4e40050080f94f00509c8036791ab00010c9963000901874d00014080eec1000148803a3f744c000802995c00220a67a0003207e5b4000a08001eb408408800c080028342bf70803c0ba0d8006202a26c00a626f1a8002a1d5c2c0012a11a50005a0803e0f059f1c83ae0800071cb340083ba08005db00e0dc81b8080052749e61480300dba6400240199940066724688001e08003fd84d12c800a0801cc90052f8802a0831751000324806e033ff800480801529081b088004b12d900054051198006008018070eeab880140800d1f295c008028,
  0x800503d4883480040a38fc00500930b6700002c804c0a224c0032080513502f1708070080319f008cd08074a755e80016d8057c00141388b4005a082eebf000aa0803a2fc3f400240800e87002e5c80aa031d9000180814ee5000d608004d14cd800260824d6d000064802a0808461000688801e080049d022a0c800610ce10001e08000ad10235c80a20800049080093503bbf10216080552b0023e48270037c34028c0804a0302eb6c820c0801a5100098c810208bed0000a08b6d1d000024801ed7c5e0001e0806a6700129c802a0803a1f02fbb08018089281b000120804803ec10000e0a18340018055e2c006a080009d0362d08006292764002a08027d10008d0805008000a708001150152f1000a0813195000114803808002a15767e4800a0805e13022b18801e080010d080015b0d2f6d000c080b8eb0008ac80aa080a55b000230805e080f35f0035f480082dd0b4000608fce8d00005881540803ee10003f0802c,
  0x804133007ed4803a02df480056080467b0453a48036080102b005b6080240321f80024088562d000070809a084f0b70000fc801808000e3156b94801e12fb700030099ed0000279c58c000608016d31b0740804c0800d21009d68808ab12ba405ba8a36e000700c0e40008a08010c9008a9c8002080485b01a7e88040090cd35000048800603b39400020385e80052080258d0094ec8036088028b0000d880aa090c340036080804700e40880060ab67c005e08000e5031c80801e0801cf30019448002080010703434080100311a0007a072f5c004c080157d00603c80366666a80008105158003608c2ac00061181e0001ecfe73401020803455003260816e08002e304d9d4831608175d500010881860805bf30060b480b00800ef927a81c8064080c56b000dd4808060677c002208000471fa6a0808c3f2008002432378000461000035b2d4fc8110,
  0x800283054a3c802e08023e303828080420800dc9002f64809608003d7080041b014bb1008608013d5002c5c809c4e638c00a008001c902015480060800281012840803c08009a3041d48818e082f02d00019c8268075e1c001407ef1402f201c65000f0081564f000390800e3317b40064080021d14acfc808a0c5328000c08e6ff30000608042080065b00555c800e080592100044080a20800223034f548022080014b04456880421b0e1c000e0a0dd450000088042080327b004a5c8046b4e748002c080124700b2f080226262140032080026500d4d8809606634c004e595c40006c458318004808064750020a8801c57dc2005ae080920300021481d8080df6900795c80c8029e9400720800c11001ca0801e585754000a0800b230067b0802a08000439d362c801e08011ef1f3740802a08001b12d339c809e01c1b00076081fee30000e480540800e5d2f585480780292a4001a417a880006,
  0x86542b00019880980809185009f888064051810020c08039a7000998838e080071f00dfbc80320297f80046cb97cc005408015050028d4804a0757300024080003b09a4f88052080002907e57c80121db08000140494c8002a27a5c4003a1ff4d000380802ab900d120800403c198006808029bf04ca78801241b9b4002a08000ad01895083ca080617900f2dc805a25a478002a080016f080031303188500802ea3d401980800b3f0341fc829e0806d250054d880080801ea1026e1880d608038d5006dbc80120800a9f01ef78803c080069d00357080480800de71a24a0803c081738001e080817f000a44800c0e52e40086082f2070002488006275734001c0800f0d07ebf4805a10dc10003217e084003a0806d7b000f78802c08026290009a0801008003ad0111c0800808055b7000f70801032a270001e086ff9b0000548012080107901cbf0803208011d10028ac806a08188270000d8800e,
  0x80041b0084d881348167d001ba9c8d9c002a4910e800b014ca08003608003a10f98a480ea7a9f480028024a98001a0803a87000ae4801008002f503878481e8063e6c002e08008150d5d0880261b67040012080016f024d888004080207d002ac080420800a7b0b564480260800509002db0802208024cd0968f4807a081370f001c8882bc08865cf0000c0805404c968008c08004a3106a00801008095350002a080180804bad015d5080840412f8028415fe2001cc475ea8007e080083318f2f480024d6918001608036d10271ec807408010c9006bbc802208004c77c37708024080384b00dbd8803cd885b000d4049b980024885d0000600800427126f408028082edff00009080060808acd0083f4803c0802581001644800e03bf9001140804a5700da98800a0800049050eec803008000c105790c803608039b30149e8801a080141b15277c80820805c8900153080d80a656001bc,
  0x7cfd800ae09af9403de0d256000060527240036ae8d88000a09acbc00366e27e800020823461000244800408009d9007e24807e0800095080016f080521002a41c3f4010a0801f510013a8816e027d7c00ba080bc1d00912880e40810f790003a0804c25306800306efd1800069c57e4001e080031308007cf007c210014182188008854d1580014086e0e3000080802808072c700e2508014084a780040081933f0000d88072080fb1b000624818c01a3dc008408000c5080041901f02d02f60a4548007e0811a9100096481cc25239c008a080068312ef108002084db5b000044803a2269f800020803ae1068c748054091774003c08017cb00f52c8010081aa7100042c80860800175012a8880a2d7cef4001201e2c00048080013d08001c10a451100821f7bec01920801b4f001548806e08017090051d48006093595500002080ac08001af8ccc88808a08001cf080080f007eb500ae,
  0x379684033c080335b0096d4810c080017f3aaa0c80320815127000140800a0816f3900012c80a8081b2a7001d7c800c4057a4000208008716d234080120804937000514803008085d3003eb48016080024b012ed080a213926c00388225cc00160808351012b10809e080153d00864480042614bc00de1980f0002c0805d31006788800c4d9cc0001e64931c00ac080943f00d77c814a08004c1059b68805c2af1a000a8080a625002470809c09cc68065a0801c99004b74800401b624003e8e40e000300800aed0d61c080280b4db0000209332a70000148022092418003208006cd08f21c802208024fb0153008020138440002a0a8914000a08015c10024d8802401a0d00048028c800078080021d857af080e41001280042080017b03ef04803c0800f4f00b28c8036bd28e00002080010f32d64c801e0a3de000041212a8001802d2280098,
  0x80467f0442c8811c098db0001212be940028080011b134844804408cf3c00120800acf006e3080a60806d310025ec80800805e13003404801c08001390157d480a81a9cf4001a08003d13020d8801c4da150000807b0200084120398009c305260006008038d5055d6081300801445017a0080aa0800665072db4810825e8bc000a0801c33001938802a1ec75c017c080247f000fbc80be080011902484084ac08023dd0016a8809408004630c00c080b408003cb0042d88002082647f000794800a08174bb0021c0803c080619100dea8806608007f749be7c803e080118d1ae40080420800f5b00f4c4802a08003df007b68801c01b3f0003c080009504738880b40800049813990805a0800101032fdc8018097a640008080a14002e073d4000140800ec3264bd880420818a750007ac806c080199900117480063c39b0004608000ef080071f0174fd0122080008308001c90d14a100340b0b08010e08010790859bc8194,
  0x882fc0036036e58004a019a4400ae04640800c40803e0900039080d808276f7000ae081dc24c688002a08095f90003a48082080375d000c90802a7a040c006c080028d007ac4803208001bb3373c0812c1d5b0804a808000b3082638801ecd473c000e7918c00016080044f00f4ec802c08010a502785480046133bc0020080016109ff74805ab2c3c0001c08005cf65a3788006081161700015c804208012410223f8800c0800a1301fda0809e0849f5d0000dc805801a85c008c14516c00ea3d914800c608001bb74084c805a0800fd1012f9880b23cc9e4003609cd6800080800989316bb8810c0837ee5000150801a08290870002cc80905fd9d4002e0bcfa000cc0605880036082f56300006c801a01c44801600800cf7006978837208038ff00393c807e084baa900004880140cea20007caec348007a20398c00823eb1d00114,
  0x803acd0073308016080565f0009fc803c037a7c021808009e3ad8ff480ea0805a010135b880461f509c004208006f7009768805a01d754007208034bb0085e0803684546c0006023c88002408075eb0001e0800c0801aad0013f8803e071d64008a0800c9d566f3880061003040040080062f01c5cc8002080102b04c9b881140801d2117da40803c0590d80018080025101fe388010080524300f61880180802fc3011a78805408002cf023160809c06f43800720800bb9004bcc809c0a25a9300000c80f8064364001cd3343400020800509427ba080640801c0903d008802a080051702217c80a808060370008f4836c081b43300026480860804e8500259080e2080283f07f53c8236088170100002080044b81a8001a080029508004270152bd000605552800a008004430dca28800208004ff0df094800a1cc200004e039abc0002305c2000121f578400181085b4002408000611839048028,
  0x605004000c0f9ad40024967c44002c0800419094d3c801209b6e0001208006d900778c800c114eb4002208b5fff000060803008002ab0dd3408008080fa5b0019f0804008003c70293d0800e743bf4000c0805a2f01304c80042d108c000e08001cd0485d880de08c17c008e080101f016500801a08001c10713bc873c3a5b4c000e080025f0f6ef880123a132c001c04a75400084a7d6c002a08114c1000118809a080016f05a4bc800e081790f000ce8800c5bab30002a08017d5015a1c805a0801655007ee8801608064030003b48068084fcd30001c480c458044c003608046f90005b88032143b640018cc2f9c001c07da3c0014080037705f03c80040802b7b002874802408176930010a4803e08003e511f998801e5ea66c006a0801f01015af880140298a00034080039726d2e8801409d0d000b495d238000c080022d008450833c080055d6210388174,
  0x803f5f0581f0805a0ca4fc00420d2f68001008001850b42e8803c08058d30022e0802623a5440034080010708001c1125b45002608000c70800293015fa1007e08005ab5bb824800a0802dc7001470803c05e188000c0a9b00008c1bd7a80016762714003016911c000e08051a1000bc0802805b470003c056e6802060800347031fb480d008009ad00f6cc82660803d4301460080f0030b20038813e6f0002408073e7001728801ab061ac002a080036d0065c0800a020cac009e1781300064080014b080021d029299005a085f36f00003c8012019ef0003208014b11aca1c80480800301732db4801c080975d00c834800c0802aeb01773c802c08060ad004f04803a08002f50aa4c0808c0ab448004202bd8c002a080157f000b90800a080069d116f34801267aaa803ea0800049761de4806e08017a50ffd48800c08001cf13e9508030086740b000050813011acf0030608022870018848084,
  0x1d0150005e046734010208068b10007508074080013d05ccf88088080041b42be38803608008290675e48452057a28001208001eb12ca34801c0800c11012c3c8002080a60d001778802e0802cb702a69c805008e70c1000034805e0801dc5008a908104080001f0800065511ad90024080084150b1008004084950d000048805cbb6b40004c12f318002a080075534afac80380800fb5263fbc8366080201103750881c8080076d006bd8801c0800e9b141a50802a161fc4001e0800a571419c0801e9d70340024080028700b5a4808a08044ab000b5880240800be9037620806240b1dc00300821540012085647900003880ac08024170dc14080bc0800c0716b75880720800c0b0015bc8094083c0b50000b4801204b408002a0920f4002a08565f7000210809e080af09000c948232085e523000030847c08055fd0092688016080624b005f4c8026080103d38446080220edf9c00060802353008f70802c08010f300117880400addd800a4,
  0x800d010018d4802e031ce0011a08182330009e480c855112c01b4080232700309c85787a345c002a0219d0000c080116f006268802402239000340802405003e5880660800003614f4c804e48a08000120800761002ab4807a502198004808256310002688034080052702dbd080061b8154001e080078b7d42b880540801229188880802c083678018c0962deb000010800a0804a45000cb480daa21a6800c608138110005b4811808000e9080010d01caad004e08010030f5c1080240800a13001e488026059bfc00d0080e0530006cc8008054d24005208024c509c1f881ca082ed390008a481f002033400ce207218000c1e9820003ab1114c001257751800cc5c3d3000262ae0a4002207d5e0001208119ad00177c803c08005f34431248002080089b004e808040080005305100080320559b4003c1f234c0010080022d1d9cf4813e45856801ac,
  0x800d8700572c802257a2f00030080169309f15081b20b48e4000408002a1051f248002080091d001cc0805404acf8009c080a43b00e56082506a8b40048e082b0ff00016c803c9472cc0016080002b08000a31ae50100020802c77003fc480a8080541900094c80040800883d5a65c80cc0fc26400020800955025418803a0218dc0032033070002e08022a3006c9c804208d9f0003e3383cc003a08004b100e6a080780811f4b0011d0809808017c919ebc08034080064900c018802608004550653fc800c08002651c2c4c800a085884900006080500cf4c0001c0800be1002a48830206e13403f40801bd70047ac8030080364f00041480500e70d40016231e100086054364000650bd48000a309624006e0807d3300b0f880d62230a4000208111d300480880120809e950011cc802e08004a301a89880140802e5b01231080a608018a701890c8014095fa0d000014805ea855e00032,
  0x80050b006bd0807808002bd080096b00582100cc4bfc4800080e7578000a6f090c00120800035132cc080660800d850042248042081b917000bd080380800cb305390080280833f29000210813408004cd607cd882ceb3d9cc00b408368c50001a48072121860002c1d5d78000608003ad01535c8012022388009c37bda0000a4581cc002008f18eb000014800c08089b9007f3480280a638c008a080007f08002a10fe01100c008013df0368108182080001d08000a311a825048a08000250800257651dc900020803d2100163c801201e2300138d3a3e000100803857000480801e08027ef01077c802c773d2c0028d00af40114033ad400b61147e800540801e3d00236080222258f40002648818001c11ece0002a080009708001a305402500a2080d12d000a3880b608132e900257c801c08008db036384804408091330007e48012106838007e0800373019ea4801c09cdd400060800c95001b188032,
  0x8003011269c0808608005ab032e8480360f0f38016c0cc0f0016e08001df01cbb480060db618003208009a9073f1c803a081a219001f50802a0807e40086034970016e1d113400600803d7900b98c824408033cb02b8cc801808003d708be6c804a080085f046018804808014e70032c8801c208620001ad8da3c0024117754002a13151001480805c0900654081ee080520900fcec81f012a2b400080396c400700800b9b100d4c805402dc24000e0268300018055e20004808097430010d0809a08001e72832cc80063b9370001801b2a000a298a60c00a405780c00c6080051b007898828808009fd004b28814408009eb02c2d080100805437004a10804e08026dd0bbb54800eb090f8001c080015b08001b706b76100020800e570251748010219aec0068c3d54c002a08000e5029eb880960832e7f00018482d44032fc00fe0821bad0001d8801c,
  0x86d6cf00005482c66365f8004808c610900002880ee0a8d44005a0806443014c2880183cbc88003e5fba0c00b2612be8010a0bdea270000048052080022300ec40811c080138100299881e63175cc0250080060d00372c801e0801ae3001b60800808072a3000230805208189050014c480326ae748006608064f7014434805a9c2a08000a7c6cec001e08001151676b88054080094f220c5082360b990c017207d4000060026ac0001442afb8003c081595b000e608036080051781af04805a27e080004c0800137080015d091c090054080004704d0408050645ce000460249e4006202f5900024072208000a080051104d8ec8038080151f01c34c80600cf92c001e081d1c1000c5880fa45f0240014dab22c027a080b993000af880800af4a800e4040c900082043e5401e818551c000a080017f0e176880363f4eb4004e,
  0x803c110198e482f001eea4013203629001840802a6b025248800608032b703dd7c800e0819f7b00010080700801f1b08d72081083c5c7000d2080c905007d34800e22ac30003c02e5c8003408001610464108026080029508a67c80600519ac0046080228700187881f808004cd002f888098080064d00ec1880483d992800060830c4700082c8006559b1000b8080007108000a7029521009204a37400540bc014001e05a8d800b8c5aac801021939bc01e008002c504cdc4804884e0c4001a080c8cf0003a08066043b5c001e0805945001388800a0222cc00086cf70c00ba517600003c08002e30f63e8817a0803367001c1c806008066b900d654802e08003370fba48818c080051519302080c094a760017c080e521006d78801ca8fed000141afc98001232612c001001ff44001a08002dd0138d0801e0c702400487762ac0088,
  0x7bbf94008c1f3bc40016080061f02c0d0803039d7100030121bf0000841f020013c0831b6b0000a881fa0e441c01da0802065007700805444df0800ca080008903681c8044080ae2b003ea4809a080038b203f888024080003b24e7c080c2080dd15002114804c08009d900dcec805609f6beb00000881200415b8007e6404a40010080a1ed00024c801808016f9116b14803c0e95140048085667700003c804a0b9890000408009230103c8801e03a26c000208075a100057880760801cc90dfd4c82e408131c50004e4805e02a5e8005608001f3164ad48070534594002669afc003c4366588006608047a502057480d808036590067d480140986fc00a0083779f00012c80180b0244001408016ed013d2c800602503000045d15a800120472bc0026080076d00dc28804809d03c3000008806005fc1800340416400032081af7b0001048034,
  0x80094f5a3044800404443c000296953000d008074890008d0805c059f7800ae01ce4c004608062ff001e9081d6a392ac02b80800d13001db4818c33f20c004e080266500c0e0800c220858001c080a91b000b10800e08006796360d480b26f38d0000e5d556c002854dd34001e08006d9002dd88024072f60003216e07c000a08001a300b0b880f00834f13000078800c08036e900a110803c08001cf0bc3888060426ca800b64e83ec0244080125305706c80a4a8e3d40280080280700077483740e08240004310be40012477a98000c08bd143000090800c0800cf70113888032757f0c000a080005908002ef02be01001a2fd76c001808b3c6b00001c803a040b4800800802b690093f8803408000491fcec0808c11379800b20800251019d3480ae08012730358c8803257043c00428d4f0000ee0802a550013d480e60599d80112,
  0x6344c005a135bf800b80800bfb004638802c080037300ef80867e0ee144003c24cc1c005e0801de100231080aa080ce4d000d04802a08042d30061588046080260506606c80ae080069d0045c080080800b3f14f89080280806c910148e0803801ecb00004100002b6ab588809608035c3000f2480740800cf1011834800a08004fd2b31408084080045d003318804e01a1cc0048039864000e08009890c4070804203c7e40004020f4c00120801e13000cc080447c508800462ecfd401261637a00456080108501e1d482d6182ec80018080004f080009524e419003008006f10c79c88008081861300011880481518f8001ec77b540048b942fc0030080210d00118c801e08014a10037908006592a6c00ae08001a500a2988058c603180048493cf80008d94978000ccb9de0009c082b1990008a88022083d7b900009c80e609489800ca211c4400a4,
  0x808e8d002898805c082d485000550800a0ccbdc012e09398001c0080052f1c5c0080aa21e9cc013608003133cce40802a243924004209b81170000188020084395b0001188052080135d0018b4802a65a5d0000e08000bf0cec9c80d807c7ec0022bb8a20007a067214000a0325c800d408017b90018508042080038b06286c804608346cd0002a08020080124100a46080721ba56400f407908c00560800e7d00876885920800dc90109148072482d60006208021d70009bc803a77ff8800a80800cb9127008807ebfb1dc00440800e71005d4c8082077190002608010fd00385480520800d0f0be0e0801a080cc2b001c94804c080079d003a2c807408054df0108c480160801387015fc08038083d78f00007080180ea9a00076080b24900a08c800e4c557800180b1ef8002a09c4f05000014800c03bfcc001e3bc5c0003a7c27d400020806bdb0003888066,
  0x80733d010fd4800c08331a5000834805a1eec400354080c2b3006738803e176d4c00a808016d9005c848010540b04001a08056e700203880040807591000e7080020d56c4002808021c700c33c800c080f6df00023480f00800acf01ce54c0560ba6e80024579a3000d602298c001e0801e8f051048807404c960005a0801697000d6481c6348360000e0800fef000e14824c557bac014826c46c00200800371028d84801c080002f08000970a0d7d001e1254780032080f6790061b480160800fa10bbb48800c080392f03eb80800c01c578006808009d905dc088100237138018e081663f0002b481f60807fc9000e708006080bd95005ab4805a080abb90002d0805402c0e800740ef2400034080037100d60880f0080094d001ed88038080d6d90002d8803c0de0500024080373f00083880d8080363b007be880d07cd268007e080747b00093c801ac875a8008a080220900c5ec8046,
  0x24ba64003617e568008e08013bb05d08480500292fc00586389c400968d1560005a081b4ff000edc805a01c0c8007e33501c006008001c900d0d4803c0801b6503af5c800e0b00d8002808593c5000198803008008ef004e788024073a10002a080014b080058f00ec05001208013df010218800c080038b007620805008008e10ce180804008027af00090080300800af3048f6080200817daf0025a0803a0800a49001ee4806c08003fb0617c4820c50950400960f061000c6b9fc84005202c7600014080a553000d78800a15b7cc00c60800b29002388806008001190747a880180801feb003b58803008003d1038fb8800c22719000120a350c000c02ff640164138b2c00ba08012970032188198055ee8024c080f035000d7081307908f000300b39d0001402c8d800060813019002e8480a205cf08000408002a5034950803c08004fd05d8888036,
  0x800a7509b8d48012080008308000fb25c819001e698dfc00242eb5dc007449190c015608030d1000830802e0802c09005c34801e080026501f1888018080a5dd0004f880029d9ebc001008901f300003c80480815e9f000174803e085a5590000f88012081a8e10007fc80100db80400540801a7d00090c804808003732f2b24802609ddb0011ada7b5c0132afe6c802740817f510025b080aa080018d00b26480220801693024a3880060800d8748b3ac800c13680c005a080071f00636080128975f400a2726bb800900800425019f08802c0801a6b049e40804008182b700054080e602c1bc019008004fd024864803e08016a90180f880362ab224000608169d30016a0820e092c22700003c80140b58ec00040800e2100135c80aa084fb8b00004081bc3274d800b487d4600016080085f02630480680800a630225bc805e699c4800060800a1300225c80b00807d9f001b1c81a4778bd40108,
  0x1aa340000608000e3080021d0d2975000a798f60001403a3b80004ad1bd000260801e890031b480ac020e74003c35f70c00187f40c400420931e000380803749003c50801608000a7080013901968d001208000f101a5e0803608010af05cc94801a1800007ce5040803a06896400b0041aa400420801b410175e880042f20e00042781f2c00c01505640078080f4a300017481a60af3a003640810283001878805c02446000b20820e6100014480440804a8701e514800a080001d080031d0e51a140302acfc0002408006df03e2c88032080354104997c806a0806409013740806604076400560b0678005e0800059080010f02dcb50026086b65f00014081c2023e24002a245128001006ac38000c0800e9503d9508098080b657000d0080160800eed002bbc8024086249b0000b480020800b110028e880580c8208018e87f13405200851db10000b48026080003b03e9f08052,
  0x7aa0d00090d6ba100010a643700066080134500134480380800bb90013fc802e080162500670880360801da500b75481381bcf240020282d0400be06c1e0009203512c05e8080fceb000104801c2494140032086030000a0801d4b008e5c80d824f864001a312568000c02a340005a080597b004c34802a081bbd7000e0880a07abba8003c08006ad007e00801e0800a990042b4801e2869f800260833a33000754803a080005907ee28800e287c5c002808fcdf100005480360800067045d50805a0800f7f006ec4803208032170006388082217224004820c40c003e080080507a1b881c80806157001a4882d00e6d6803300202b80060a214080094080980b0075f08042081773b0002ac802c47b214002a082ed9f0000a080b408062a5003868801c0800175042d808048080183b008610801e080096b099534804e056d48007e1e3594006e,
  0x8000970b6c0080422f950c006408011630bee3c800c0806c5f013e0c807808145bd00012c80a808129b500351c801813422c00d2a3fab800240804a1d0098408036082b517000a748030093516300003c80c2080c1c3008e7082161a8c1c01c20803a1500094081ae0800d8503edfc8018bbc17c0002080205f028b708046b828ac00120800f6b41880080021b1c0c00123b9798005808003a1007ff88018080b4dd0002e882cc08006d900cee0800c0800b5d9a9988803a080247d004ca4800c08939c5000114803007efcc001e08005db003de0808a60468c0038412f9c0036081443500085081960ef97c03aa08010af2b93d0801c080026b0a6ba880120216cc000c1d228400780832e490003fc8020605e4c003008039250322e4804608005119bffa0800c02c6e8005608034570006dc807c0803c6b00057c808a0d629000321658b4006c080a387004e4c80960b0de8000c,
  0x8ad56400220805e8500103880863ea8e400100eb764001a0800b930462c8809405ca60000c080010708001b70978a901f4080076d288d60834c41c538011a0801b2508c8d4800808004b10f4ffc8036025358003c271ae0002839fed0009202138c00340808be1001be4800e0800599003c988054082850d0001c0802e080dab3000204807e184188005008038b703842880ee08038dd01e15c801443b4dc005e0c7698014c0803b03017e9080be2879c4012008005270dddfc806c080028d01c764803e423260000a9feb5c000208015bb00512880886f2fe8002c3cdbe0003c048a4800100802ddf01cf9880500804c5700a528802a33c85c021001b6d403a2073190000a08000fb0212dc80660809da9009a5080020cac273000004800a0b52a8001e08059e300b58c802c0801607003f2c80180811ba50023fc80460888c3f0000a88006026c94000e,
  0x2764b400a808009490dae8480f008005fb115c64806402313c0038cad0cc002a08061c9008a98803008083530135e8800a0802a830012e48006080187d01d8c8800608003b34e771c801e0800095038c70805413b2e800080800443040378808a080654b01642c8004208494001a1634380058088526b000138800604b3b40032076768004208020e7055f64800a08005930031b080aa07ab0c007808120770029cc821408011a100aaac842008000c501812c802a543d5000f02d0a50006e08019c7004024802808004450038f4805a080206503b3d08032080083301a2848046080269f001860803008013491cce0080c00800065066a808002080052f006c6480840461840088080588d02eb6c80080802ac50069f4804c6f07a4008a02326800200e45a80036081fc190000a4805418cefc0010099982f00000c800208010691c43f080be0459fc00020800859003c108052100006b3eff048050,
  0x7d423400501c40740034080010f1d27ac847c080e80f00037480e208000b309ec5880ec25a170000401d4a80062534ebc000a08333170008d0800208003a90414dc806008034d301025c80d208cd1e3000028809a1f3fa400140bfebbd0000048046080038b0af2c0806004f38000440f44d8008404a6f0006c080146f0035a880104eb68800f808068870013e8802a080055d67cc548022080033b08003b30194d100c0104eb005ae080dd690016dc80d6080017f02adf8803208545a700002c805a08121d9000c1080420807d39004b9480180854dab0001248042696988000a0804b0700060c8042080011b0c0300800808014e30462b080820664ec004208018d1001cf8801a40694c005a0800305058e8080160800c0b005de480027e2810003604c97c0024466a3c002864f434003020d96c00420e9f880032081580f000434828c0800eb93a2bf481ec08eee403e0,
  0x19c37c0034082bd7b00006c803c0800c6103303c80a478883c041a083bf7b00017080520ee1c4002a13b1380296080083f00334c80120803ec900ac4880100fcd080038080025f0064b8808a0800cb5011a5c803008202370004c4808208000a308002b3064e6100500e2040000a0808b910003848012080260f000d388024afe0c0004e0806cf5003a8c81320803fcd0441c08050794360000a1fcfec0032080049d3e9138802e08ec74700005484d408178df00029480080216ac005408021b5000734801c028794002008038c500169c803c083e8210001c48060a4e76c0216353d5000e408071ad001a188072081ccc7000fd4809c080007f080028713cacd000a329ad8001492fef000040801565004488801430f640001c036c48005a082566700048c805c082d9a90003dc804c080349d004bb48018646704000e0800aa915a44880220994b2700000c827609c4aa7000018805a08036ad00c3fc8024,
  0x2f988c001e080010d080024101dbe1002a080da0b0005dc807a08574bb0000988088097eddd0000188020adf5e800ee153fe4001a0800755008b5880d0086999b0001388260b1cd5800485877e80012023d34004008ed85700006c8036027648000c16332000300803ba706c600800608002a500b40c806808029ed00a0548064094bcc00060800a85005a30803008012b502fc708050080458f000cb081ec114f080024045470047208591400d2080fbf3000738803602586c00300d578c0030061884003808081b300148481f00cbebc001e218c700002319394002e080f08f003c30801e20fb7400022a49f0001e080139d0059748016043278001e2da32c00744500dc00520800ae70041a0818808001a508006fb0098b100fc0822da7000428801008005bf030138800c085a9050002a0805608004bd6cd274802a0801b3b00abe080160803acd05277c8014,
  0x9546c0012040f200006aac67c003e66866800cc080246b03da00806419915800c2080aefd00318480480801db7004204801264e5000042080092502763480124d12480052080095900d44c804202409000d408011a5115f28803a08000c71fbe04827601baf804fe11039400240c51cc0012644f4000206c268000240802b3f01a518805408000ef053f9080040804505000b58809c102f3000445950a800d208051a3013b5c800cac33e400c40800a39014a3c803c08000bf080010f01827d002653d5c000480817ad30007d0800c09d1080060212f98006404c6b00002025bac00640f60cc0062080008939d100809008002cf00e5a081fc0800463264fa881400804e8b02c99880462d819c002c08023e301e23c800606d9e8003008000590a53f8806a652a1c0014080315d01481c80cc080843b0005fc84f897b134001c,
  0x810e2b0021bc802808003fb029a3c80020807a15000340807c1a74680002141a04002808070c7000384802a08001bb08352080a2081baaf000084823001dcec00f029320c023a08013d5000e08838a8bc7d400520fcb10002610133c0046080025f2a2178803008000bf01a6b88084c2001000720800805001d348006b6814000620801bd117c2848036080013d050570800a0847f830000fc801406bb64005202a9f0000e1a12bc00340800223012f84806639a920000608277b50004d4802432f46c0008080174100263c81200a2b20f00001480400803d4300efdc8042081205f000168800e02ed440082080172304c698801208006d90089ac80560804193042a288054068ea0003408005a708b5188072086f3405f60800c8011808016c31a9ef8806808012230ba3b8801e08655e1000034801008631c700024c80bc0804c1b01cea480a008003cb00cfcc803c080044f0ecfac800c,
  0x88c2c03ce0d9ff0023e080079d00608480b04cf2a4003408108730015cc8140080011b73783c8028020bd4000e080013d014800803a0800a7f059064803c0802867007a4c80020801391153770802e01b33c001e080ba2500a3988020084d551000328800a07224c006e08077810084388064050880002a08006498fe374800608000d307eae080140963f5b0000288076080013d080015102d145003607b8a0002a080f5c90027b4800e3d0cd0003c08008db0445b8801e0803127005d1c80161ec990006e0801f49002fbc80e408001a50356cc800403999c0020080074b00515c8838080fc9b0000fc8006c91ed80060110508001418fb000012081d0930004b4808824a704002c0cd766500000480360800ffd0bfb288034085970b00006080f8ca8670003a08046010017ac801808008f9001e84800e08009f76564708018037cc0000a08050830023f480060802ba30487e0802a08001e70078b4805c,
  0x82de1b00008c80c608022b7001048800408c945100003080120981fc005a0803b8902956880722dba0c009606b808006811b4980022080018512411c801ea7ab58005087e0680016051c24001808007090030e48092080a1e3000e68804004a868001e085836f00018c8060081950700024c80601150bc00b60801ee30372108226080064102daa480ec3fa77401180ccb0400e008241430000c4800a084df800e40800065080006b491c41003c1affb8006208002830084f480c01cd0cc02d0029464002810c6ec002c0805e850050a4806a08013f305b42880187ed728004e080657d0007ec803208011a1006508801e0882dc000608054f7014630803c0869b1b00005880d601e4a4000608003fd01e6c0802a0804a230087b480140800c311a34ac801608128110002b8802a0802fdd02ba648086b4dcd80004080083385d0108030469bf0018e082e95700005c81b4,
  0x541c8010408045f7005c80805808000d308000e336a6b100f20a7abc0012081dc6f000d788024035380007e080010d07ca9c80760820c4500040881c808229cd0007c880fe34e64c000608172b7001300800608016e50359e480300718240022acfe3003660a9c78b00000c823a080002f0c0b10804808f280002c25bf5800420803a5b0065d4800408073e70001ec801e0d8a20002a080518f000474804a0afeb800060c79ac001e08f0f35000050804808245750003e0800c0800a7b850d0881080a02e7d00000881243e37300018aa250000c8562190009a140b8c001e0800bc300f600802c11211800c6783dcc06120ec1e800581c64b800060805111005034805c082c5d50000648066bd39f8001023dfd800360806fa3000444801a0a89e800240a1fd8d000010800608089c300c01c80401713240008080185504f7b48028156c0c0080,
  0x71f6801de0800c915b953c808412c9840006b94dc8001402678000245fd248003c08018b3001340856a03a46c00b21466e800540317a000143264f8001208000e908003cb02b55d00b409f70400dc080039700bcac803e94f618002830d96800060806341002f348018080050300347480201a5b2c00041000047503904800e086ba9d00003880340800ffb001da080e008091030005e080b8100000d97a250800608008ef002214801a0f7ff000d2080232f01563480fa08227a5000c7880a408015bb001e7081bc8e62e803de26ba4400100878c4001ea76c40005a35e5240024080087101dd248008ab8a2c002a1cf5e00076057e4c0038080067909be6c8246080004f0346e88004081f7d7000f308006b95e2400180861fb1000084808a08d240f000060801e0800da3009654800c08054eb00ffe4806e0a478e30000108166049914004e,
  0x8100030016ec801a2f28d0000c0835821000308804608008692ac3cc819ac2dd5802b2080dc3f0002cc804208155d70016908082080081554f0fc801805cab4003c19b45c0042080152521c84080240801139032958800602d4740012136f380018249e580048100002f8d0228801a0a5fdc00580803fbf00105c81920800049080009711580101ee0816d330004648024081fefb000a64809a02ac78003c5e2b10004208002cf006aa4806808001f7064c9c805e3710a00038034cf00036080052701b13c800a148b90005c08000c794289881f2051ed400ccdaa70c00fa08002a501e94880602762e80048080006b0227b88026524ad40070081180d0004ec802a1790e80074080020b1e7390802a39d4ec023a080028d005cf880f40801b55064f20813236d83c0030c3b8d40002080975100bab880300213980046080128f178e848084080078b35765480b6,
  0xc6cc70006a08005990035ac806808031a909571c802e0800515003b108152051ae4019012467400fc0800fa10123cc81acd101a4042a0800b8921a5d880442489e0001640ee04001e0800cbb733b18800e175c4c002203c82800240800acf099f9080420825eeb00006c80bc0800b5d0224ec800c030cd4000606fa9000840801d3f05ebe880a822067800220800427955e5480540a69ec001a080153d005ab8806008008590200f88034080004f080007f31f9510062080856d001f0480640864bdf00003c803e08034f1001c8881d46776e002500801a69024c008012080098fc14f1c80180800a310c6c848006080003d080011b055aa10020080dc610002e082640821ed700009880ba02015c031e08057d10131d880ba0498c4000a0800cf103f720809c463728000c2506b0003008023ad046b908026080680901bbb4800c5e48cc003a080016708004250104e900362f5c1400120802b5501dbc88072,
  0x80064701a638806a02a4ec00500950a4004002c67c004e08089570015188030083cbb1000108802a1e05dc002a0801f9d006f0080320382e4005208002a5030f78803801c228002208000590a2b4c8042193d40005c0c2918002a05973401cc1d7654001e0b3ca0001213a64c00120801069001d888048082ae890005588440022df800300801c8d0075b883d0080997d000498802658045c002e08062a50103e080360801c091073948038ad9eb400400950fe900000c803008024a100198c803c4bbd9c0036100003b09dd40804a158f5c000a080024b08004c100ac990002060964001203ce3000240816fa50006c880060800a750068ec801c080181d05c28c8078037cd4008c080cd49000134801008006fb01440c809e28ec80000c0803b2305b7f8802208004d521372c804808559390000b48036084367b0003a88014145900005408000672313588024,
  0x40765c009c0806ee300094c80220800f430019808026086945700010c8078080cb990067c4814a034d3001d40801a5102b048801e0802485031394800409155400263007180024035cb0004008001af08001d300e851002a06e25c0054080072702df5480480804b0b00e31c800861ec4c001e3238780016051e64047610664002a608005d10058ac80521643d00006178ee40014066efc0016428970004e08000c77e7b548060080ba550046a4801a080a2c5004a608064133a5800900804d81006dc8800e159a84000a080109d000eb880422108ac0006080051b0146b8801e196dc400a254ab48002008040a301fe0880240af2d0000c0803cdd03b8888046080cf9d00015c806208a22e100002880221eebec006e328d7800040878a00236788fb400f008001eb0077cc857c080089f6bca7c80b422c384007008495cd0001a4803e,
  0x800097080019910e481000e646bc401de0800c5f005118819a0814a1d001a2c81ead5f66000080800b2d006490808e02abac043a4b5600002405a9b800420802bf900dbbc800647d17800280812ab700043880440808bd9004030808210c29c001808035b7000edc801a08001f300e73880040805e1301d760804203c45c003c080058119248c805a08019fd0014d080420803c7100150c807406598c008408079690028c48012097fbc1000028800c9a91800006080631702226480ac08077d50004ec808c0800c898ebb748028080363b016b8480e40a7c0401dc08061c700065c8100080017509b0dc821c0838ec03d20983169000018805a0802b69029814801408001b70b7cac806a080750700409880144afc80000630a28c00580507b4001a08dcd45000010800637d9e4001e5543a800940800e750025e08006077b2c00380bd704002a085c009000130801e08058b5022db4800c,
  0x83f7b1000078801e080003d09aa4c807a080083f04538881c00801e2f038ce883e002f8180016096851d000024800e0800a1f4482b0807ea03424007c08004a9009684800c080061703a41c807808001cf026034806603c40801920807fb50009b4802613c59800160812fd700101480f808014e31361fc801c0800de7038acc80680c6bcc000a30fb40006008000bf08001bb033901002601ecec0004bf8be4001e04fef000200801ad70b44d080602396f000180800fb500c2c08054717ec800ae0846cdb0000348060081cc0d000914801e080227f06974082c84c6ad0034a083ac6300004c8024080e4af0002a4801015254400120ab4b0007e10d6ac00f6080312108137880f8044b280028891c4800084e83380030756038003408031ff006270808c5b4e88002a080a5d30005cc8070080116301973480ae0800101080014b218899002408000676dba208038069af00058,
  0x43a10000808000fb039800804e019c3c009a0307b0005a30db54000c11f5d400aa08016bd002b30802410d8a801840372c0002a0812503000a8c800228b36800066988ac0016058e30003608013570154a480560803ae10120e880fc08032b70112a081ec2dd0b801440800727044a4084000588c0001e082029f0000e4803008917ed0000b4801e0806c1900ade8802003314800100801115005508803608001750286ec8030037f140078341cdc001e0800b1b03999080084e1480000c083797b0004d8800c0fa970007008000b30ddf7081582525c0000608032b30449d48004746fdc00607467cc007e08001df02dc30805a7b636c005a48d1b8003e08005ab08005d1006f35003a08029c3009ee8800c0803445016980801208000890bf964805a08000d30354a880320800dd34ca7ac80d2019820002a103c4c001237476800a0,
  0x877b0100010c802208890cf000090802a043224001408001af02e05480a00800a635a08ac803c080db110001a48026080062f011b308042028b34002e08003f1037b90801408006490a4a888012080015100b1ec80841ff70c034010461c027c0801f0d0487bc800608073df001548800e080040905b09c80180808cb1000f74803c08029650021a480422346b00006080079f3e9a5c8010a349f40050080703900067c801c084405300008480021380080030083bfdb0005188072020ccc004e6f5978013e083022700082c809011995c006c08001610484cc80d002d0e400060800c61150af880320800a8b00537480900819919001b5c8006080084103bf1880b808014e30c5358801e06f1740056080006b038d808058092e4cb000030800c08000c705f6e8804e0934eb500000c801208002dd178ab880988643880010080074b214218874408000e516cb6080381ca17000360804fa500031480600800053054c34803a,
  0x77714003a080215906c7508018080016f02f5e0804415fd18006c080b9a1001040801c0804ed10392b8802408008bd7f0a4080f60ce8740008aadea4014208004193b13c0826c26469802260818ac700120c802c5b9f9c000a08002dd080045500b431008a01f44c004824b124000e08e630017865be00015203b1ac007608005cb27867080c0155550000c08007db002e08801a0331e40012083606100038080064bb15c0036085b78d0000f8801639240c000c0800047080015d064c5d001e0d9a280014dbeaa000460800aab49cdf4800608d6c0d000018802c080024b6ee730801c0802c390057a8813808000a301c5d8807e08006473ab3fc81a6083f36500028080cc08000c504ff4880ee0f73d401e8039e5400e4737aa4009a0802267000fc080d20803dc1000d7481140773dc000e080862f00021881189602880012080026b815c04805a0801c2d016e90800e,
  0x801b3b04134080cc08028750e4b28803202f074005e89fb68001a0800119080033d028dbd000c0803d7b029b94804e08002a50c00a080181000059d3d1d080580800305016bc080080800f530189508090080025102c3b0804c08006491701a881380800fa700c82881980800fad001f38830225db3c000c0806f8500060480761c37100018b413e0003807795000cc083817f0001288012087f9cf00008c80700812bd1003a148050080071f01733c801208010b104a830805208fe6b3000024806002505c000e0800d03001bb0804e080329902cd4480303e29b402680800115607dac810408464bd0000bc801855961c000408334cf000204805c08018550031cc807e08000e91e16d0c022080277707da24800808005511b004c8006080373f0011508016080842300279c814a128a90000810000b3a93f60801e0cb2ac009a930ed000f8080ba65000280812013a5400334049218001808010a52316d8800202d13c0030,
  0x80175d0015d880080800257012da8800c044d700078041a2000ba68656400cc08008db1fa1ec8040081770d000c0c80020803d3f000f5080ca11de94002005584400b20801cb5042a98807a047efc018a08587d100009082000803bff0014f080a0025e9001b20c61ac03c60802273098c60800c0800a3d001c78801001a44800020822d41000b54808202b3e0001e128bbc004a08476590001f0803a08014450255cc800c08007270025a48012303120006608142370003e4800e081a13100060880040800b476f91508092a76f24000c041a64002a155aa000d008000a3080010f1be7c1026c0809bb70001b8800408002c50a6620801408036bb0015f880120833a2d00005c819c0801f9d0009e480cc080ab190003cc805a080474b00bfd080fc0800f6b0341e88302080043f0961cc801208385730006b080425b27c4002234e918000e080c6eb0070f480460801de1143b80811008005bf5dffe08190,
  0x1d1314000a2f4138004a0801e6d02546c8010080510b0002dc80080808c47000af4804c0f11f400fe0805a010003e082e2071fd4003a08089630002b8803602895c0048080229f0e3f4c803808023510021ac8036542c300108324500001623d0fc0186039288011a0863cc5000024803808006f70096a4800c080025900b20c801e08115eb00271080585d8460007a0800e8f002a4480300800493057824806608095570028008034d9d35801c208ce81900005480c0080137b13a1cc8026081a975000098800a07ec6c00260800b93003688801eb0e0b400584e4c5c0098081e3550001cc8262080050b00511880200801c450024f8800c038e90007201da5c00b409ea04004c08014330342fc81da0804c0f00b448818814ab6800040807303000900800ec29abc00180816bcd0003f4801606b928009c1c0110003008007cd2f1c3080141b27c80088,
  0x3dfdf400029da39000120824c1f00018480420805441020cf88370080341b018be881bc06d2f0001e04d28c00120808ac7007350807a087b311000194805808003fb003f0c803c0802c590144248020080044500476c800c083b6e70000bc806008023330049ac801601a9d00008081d0f300104080701c9c20008088cde000180a50ea100001080180800a39187600803c03a288004008100e10002e880986d9b98009025d7880040080159b048108801408121930001d0800a0804937002c04801a4196980018731a3801fc08002a12387a081ca115fb400467c75800072080025903ecdc85b208006df005f28806208002ab0230fc804802a2ec003a0800a3d45edf0800615068400123f9840000208085fd008c6c803601dff000840821029000208803ccae590000a1580c4000c080044300633c805008044510028cc801208001fd00ffa0807005fb80007a,
  0x726f8002e080249b001d34801e080050b0030f0804808005ad04d580800208259ab000254801c0b2944001444f0d4003a76c368000c08149a50031b0800e0800c91002d7c8022cea2d0000c09d0f800360800d1f066504800608012d101ad6080320824a4300008c805a0829eed0006688004197280008c085ae4b0000f880780457a800ee080181d00de0c80440800b23006914800408002c502c52c806e2d62f0006a080034701296c800c52f9740008080191513ec148046345dc8002a37209c00840800dd541b50c8026021800009408005f3007ff883d80800a3100bb68804e08011630053f48006115c80001a03b7bc00540b439400640800ce5025adc812c728d0c03a25f4fc0003208003e500c58c807e080bd350009e0804208037a3003d7c800a0802a010c1bd8804ad1afa4003008052ab0034fc801e08001fd34aa38802a27c0940042020e400016,
  0x4a1bfc0034080385702948480568b9ed0001c08142bb0007c8809c080091d0748208026133c64001c48f9cc00442757d400a008038050007a4801a3a9e200012080422300cf5c8168081964900055480de08002c59bf6b08010024630006c6ad478001e04ec5400aa4c7218001604707c002c573344003608009770056a8828c080008317cbe0800c039e88007408b93b7000020806603cf8c0462211070001616ee4c0012080587b00300080420b094c0038080403f0030c48058080106905f1fc804801cb6c00740864b2f0000648046080048100ebc880201a025800a6081de550018fc80060802653007d40802602cd04000a0641a0006c5830680002080059501cde4801c0535d400a808013f9007fa4808408002ef02f7248018127374004e080030502710880500804a4500f54881560e920c007208005cf26fc0886a8,
  0x8010a306a98c8050080232f06cd04800437c4dc00500813ba300052c807801a4d4000a0833ffb0000d8802450dc0000260810ff70001948042bc48300118080025708003a9006f0102cc082a997000d48859e08007c30282cc800608024af007320801208114490020ac8020092bf4003a0803dc9017238802090f7e800280801ae30009a8801e05cb2c00080801393040e4c800a08004bd00eb68805604cabc002808002ef01e86480920e9cf8002413b37000be0801f1b036bdc8120081432700093c800e03afa8003a1fded4003e088958001608008e901601480566de4d000cc02def801de080059303b79c807e0d8000008654e884000a0819fd3000120801a08391d30000c4805e097290006c042c48003e08004cd00415c808a0800c615755a882940801bd1001ae082c40806f80028137da8000c08005cf00ad70802a080637f000264802408000df020f7c8158,
  0x30268001608009895bf374802a0801a7d03d75880420800239036cb4801e24742800240a06b000747816a800480800a63004918807e098ee4023208021f105ec68800804856800040809af7000cc080140cec7800f0738e18008a20470c0034080349d0052ec80c00806bff0037d4801e0800295080035901c081000608000f112096c80180800d69043584806c01b6cc00240800d030caf1480900800b9900357c80420807663016c808020100001d25c4c080b41557980016c2a7bc0020080883d007394814a0a58380022080154101fa64802a09114000fe3a66c401260a993dd00000881ec08001010b77a081a801f830004e08b7a1500006c803820d434013608002d70b9058808c0809b930001c080728b58d400fa080009d02f0b880c6dad0cc006c0a131c001411e4ec0016080092f33fbd08066aa3784009c0dba5c000208110930012e8800a,
  0x82d43900008c805e62e2f0002408000a3017e0880a8175fc8002a06de84000c080889100456c812e0a1b9000d80f9b0001c00805beb019f80810e379ee4016a0a39d000282612400446043c6c001c5eb3e4012cba411c004e0800bcf1b8988800e1a23dc000a0807b1700a8a8801e080512500057c802c0803fcd031414801e0803ab703a85880220804a0f034eb4803805ec8400700fa104002030493400420801fe10009d0802827c420000e04fe8c0006080097163f3b8801e6e0c3c00105ff19c003279bfb8003c025b80004609c327900000c8008675284001e08004e193c4a881f6080269f000eac808659555005700a1ef0007c080124701aa78804228880400141b85b4008220e15800200e66a8007e0da524000408011ef032d24800284bba000101881c00044,
  0x8001df334654814a08246970007a8803008024050146788004080008902352080063b7834001a08857750000e080367e2f8c00160800d3d034008805c1153d000467937c4002a064a700012044bd400260800565010f40804617d234001e06be6800200ad7ca5000008803008002c5127ac88070080267b0609d8805a0706a400a2080012501380080240800ed101a298806e08001eb015ff480b20802b6d001458817c01a98005220824c17000bb4825e081d7fd00008080486c6dd0004005a270001e080a6030057cc807e68125800123fcd8c00387c6fe4000608012df004ee8804802ebe8000a080bb4b00314480240800a6f3ee044800201a338003c0800515012c50803422da48003c100bf000120800c9d1ef924802a081790500202880d204cb840026150928003406df80002408000e922a1488018082c68001e08012b9000f9c8080,
  0x1b25c00423af5f8009a080689f006bf4800e0802291006b6881600802c77000b8882a8999ec80076080a585000624800808005994a85448018660bbc014808024dd010dac805c022c3c00120a31c0004c01fe48000c080bee50048308020041770000c0555b8002e1edb2400540e98d4006008055ed005dfc803e820508000602e24c007e02ba90003a08484930000e4863e08004690e06008066080007f08000c505cbcd008208017e91ca7908020060b500018080d5650016c0808e118104000c01b17400140801709058ec480a808009c700ee0c8004518304003208013071035c8804ca22d3000c808000e31a5180801c0ff138001a0806d0f00cd34802208ce500018080014b8a40e080440800c2501bff8810c425d00000208003df004394803a3c4548000c2dfe1000a4081b34f000088803c177d1004de44b074026c,
  0x2da65c00b60350f0002e08058bd003174802c058094007e111160002208010a50024b4801a0354f8001e0820fdb000e9c80400621b400c2082d2db000178809a08001512b74b48066373068001202115c000c17232c004a6607e800661e9394060c38e72c01420805fd5006db0801e080f8b7000c6c800e079ad8000a085fa7900006c8012080025706552080320804cf100223c801008001cf0282fc8048020f9400180804ac3000ccc801e0807eeb0026a0802c1b284800340a4e200030083d00007808010250e18108038080059f00bde080b225161c0024c9566400500800e8702b1d4801e04e658003c0e26a0000408888fd0000d8802036d25800641412d0001a7cf8bc00304ac3bc00ba08484a3000358802e080631700a5b4806c027c84003c080415900231c807a08000434b228881fc08001cd361ad0819a,
  0x88fa400a218fac8001e037a1c01320248e80140568f48000c0816f51002bc08028080193109baf0801208318d70000848056099ee00036266fbc0040094f5ab00000c817408000b50275f4809c02a954004a16d900009c08002f508004a9006479000c01d5d00688086e593000060801e08004c11d175c801ed83a680008092d0f700003880424054040042b7a870000a08005bf00563480600805071021f0c808a080609d000ee8802c08056b101b0b0802a0308740006080089f029bd0801808a242b000040800a136ca4004e080009703b670807808001b70181e0800c02a43800440800503045a00806667cda400120800557601570804608025d900411c804208004ff005400800e08009a30050d4801e036548002a01fa6c04a273a9100098080e72f0008608030192080000c080374504f028800a0801d4106bd84814c54109c006a08166e10009d88156,
  0x41dcf0013e0d6854002a080159b0021c0807a0f7acc024608009eb0b224080e4081fb310004a88100080051b058f6880d24918a40002168b90008a2189d4000a08023830b0e3880180800be9051d98804e082061d0001a480183e973c0030080092f001f4480de082ae05000bd080ea0803e3300053480020800dd3003bd88016080313900ae54805c091984b00001c80229d0f50000e08005c901188480461f68a8003e0801a51003f0480b894100400ec080281300140c837605c058002603ac9400a208002ef04e5488066081dd370001ac8042080bd9d0053788004a47870000615ef94004a080dbb9000430801c080003b0a9d5880500863fb90000c8833c0802f5101f5a081c80801147001550809a080011b01088480062d67b0002408028db0dd838802a0ea05400200801c81008c7480040bc04c00240800151013b5480bc08030d70006dc800c080085f16757c800a08082f90005408042,
  0x800aa91efdb080260801c55016d7480166d8b58003812ecd8001e05102c003a082793d000b28802a08082610004ec80124f8180000608000b30405e48008504e1400161f4778001438f0b000780808621008620806a08016db01935c804e08006fb4af37080663113ac000c1416fc001a2afd18000616345c00280e50bc00a8080026503f81c80560800cb304b1c0804208004430e371c80ee080007125ef6083b60684bc0558528d0c002a08077cf0021d0802e690c24001459da04002a01af680004068f70004e0800f530043a4800608028bb004b48802a0805e1b0093e480180807d33001d64805a0800071080007f039f9100240800223052008802a08006170083ac801a1bf0a0002a12ef4400700801b41000bc481ac080068557e57c80ca0807a05001ec080064b546c0002039e900046080134f006edc80440800e21002324801e919d2000e8,
  0x80abdd00049c813609dff80008378b68015a11d24c04920801cb50096308036081897d0018e4803808002c50134e4801208007db002650801c08026b30d48c8800c0801a2d093480803809cc35d00001080340820d1100034880a8080067f08cb9880f208009890a68c4800c388b2c0010099c6c001e0815a55000300805c372b980030028fa8002a080783d00067c80300c7e4c0072081170d00395080b415e0f8003c0802d000700800a21009e108008080b7a900a880801e022784002a5821d0006008000ef15d01080300807a2700a4908024082a24b0001a8800608004cdac66c4804802a9dc0064151a3400c803556c0006080316d0068a8809c081432100227080ae047d940006622ad800420eae84001e080021d0446d88054093380001c080004f040d8880d8080058109f7c8803808016150038d884aa0800239080025900658503ea03110000520800d870b556c8066,
  0x8013eb04392c8116b1317003c6082a269000a0c82c4080028100a09c80a808654c0040080091d02856c8080abb53c0042898d18003c08071690059f080b80800373013200800c26c83801d605e21c000408004257fc9bc800208003a10c64d0800aa9a13c000c019bfc0020082204f0000c4804208008690620c08004080028100646880360377340006080007f070d40800608025ab08b7f4801e0800d0f537ca8808a3092340024080b005001224839608000d3080014b012091049a08018b900c56c803008014a1002464800c08009eb148624801e08910490000288076051bf4001a080621d0003f88076080406100069c803252f4380006d06cdc006011e954005e2a273000180801f99144c60801208039eb05b89c801408003fd0060f4802a0809a75000a40806a01e0fc00e608005d5004be0803409d698005c24db8000940800f590137b8803c3712200158085cef10000b08006,
  0xa4ffc0004080075700d86c802c100001dae566c8060084405f00020c805a33ed58000602f524001867f7e400360811d770022a0804e10002e301a32480180803ffd03e75c80e2057990001e08027b90422ac80260800209032df880280800e8f03424880601c96f8001466dc9001c0080ad6500a29080ce0800c410085e4832e334ae8024e0c42697000004803401e684006e088db770000688006080075101023480dc04347c002a08003cb0481e08014080ae9d000e78806c20b1600018083328d000430802e0311dc00500802e3f0100f4800408304430000fc8030289dc400c80800f59036b848024947524005e080f6050001f8804408ee663000050801208009f53f6b2c802a0a6108006432019000180800335308ac080066ed4bc003c02475c005ad7764800545e6fe0001a7113bc003c212974000c76839400ac08003fb03e6c48024,
  0x6255c008008006bb00dde4807c080854b0015fc8038080089b06b3fc8072084a98f000148801e08fbac003008001eb0800313035cb5001e3e2010002208023ef0022148032080f0ad0003388024080006d026200801808043c700125080904b365000600810189003af080e2081a25b000294805c080055711a584800a0a26600048027a5000720800be107385482f403efac001e08073c1000c48800e0c3164003c0800b9b043fc480422162f000b40802d4d000a4880b808001c900a54881140f35d004a408004550112088008080357b002dc880360afff4004e0800a9704cd90801e0800fb306701c803a080110b084120800c0b0b68001a08fa2c003c080014b0baab4800c38ce94008a080013900f850801008002579ed8d08008080d4c5003c8080342a95e802b808000a708000e305dc790084080032b016f20811609c1e401180a3fd400364665480018d98a3800740801ee3005cc080d2,
  0x1a712c005c080728f00ea3481f06b01fc002c07051400280b3694002651ef48001208015370039448070d91d240140080018d04db0480e84880f404c80869473000024801a0800cb9249830800a080166f0019bc807e03de0000120806997000ccc802c5d1a84006c06edac007802fe0400160808639002610801206273c001413ca54000a0483f0002001d35000584af4c00020080005303c200804e080eb5b000514801e0f06b800dc0800d813afa70805c0ce308000602292400544d56b400a8ce758400b80a342e700000c805405160c003e0d8860007208008bf020e84801808277cf000844806608002e700b2c08004080b93b0090488050cc9b48002e0801073002db4804e0800175027ea080148ac0e8010608004490038f4819e082f2ed0003f083600215d0031802f1c0005ab384f4003c,
  0x8012fd008400800608001df008c7c80240804f7b01e0cc817c0800e210028e48028081a5930008c48014025e1c000a0801357020bf88008039068001e8d84dc004201c088001e0801ebb0022ac800c080032b02191c8016080162503ad88809e35c6a4002208008bd001c68806e0fd784003a08d19dd00001880f0080dee3001db8803804ce88021c4af080016008007eb032dc0801408c37db000028802a0807807017954806c0804831005f3c80040e6afc002608073030043b882e650bd640036080006108001335913610020080023b00b0e080b2080016708006cd00e16d002009298c90000148094530a24001e228708000c0800ae5026e8080e0080f2a70002c0822e060e54004c10e33c001e04bdb0005a16c194004a047c3800d26f2284002a351530001c080afa3000498808a083425f0000b48084080e4a90003b4808a080020b283cc880200800df323e138800c1d57b000ee,
  0x8003d10198b0801008002b37b1a10809008000e301c170800608002c5085f5c807a08026b30099d08006080618b00029c80420808369004520803066e8c0002e08cbbc006608012c1001d8880900801bd902ca18814a080042d16a0ac834208015372d1260821c080078b130b48807a078b54003008007d33ef3bc80160813c91003d68800840176800ae0512a4003a6c4ff8001409aa600036d1be940042080105102bbb080a20584a4001208a3d75000028800a080010d080017f00f99d006e105e78002a0808ed300176c800c0952fc003a0800b57259ea8804e19620c008008005e7061804806608000fb077dd08028083617f0003c08032671c2c003c01a6bc0012080b8550002c080280800dfd07a73080b006e03000420801e4d0ff76c819008006418e9cd4808c723e54000a08088eb000b4080140800a613b670880360800b7b00f2ec806c5c341401fc085c18f0001a483663e67f00048,
  0xa57b000032a41dcc002a08046330007b880780dbf9800b207c9bc0008080217300080c80900804a45001ebc80040888d6b000114805c4c8e84036a04b330012211c50400361ba78000400800a8b073200803208179e3000b0c802e080005987da40807808062dd0182d080c20803067000764803a052ff800300801d7d0018a8800c080074b006ae0802a9ccc540026080041b5d3040818a02a6e40344025a4400047e4fbc00420800a81aa55788002080023301973c80101a4984001a08037f7007b4080544de3a800d6082f7ef00023481d60800029080002f0924410192087ae6f0001648058080024b09c6fc801e080082700bf7080f60801c810009e48042080033b0600c0800e490fcc00660877ed3000028800c080059f004640800602690c006a0808d0b0040e0807e082855300030c804e080adc3000d6881882c4db8018a080025f08a09c80e07ff8c400ac02d294000e,
  0x801d8700171c832cb699bc00040800649ba3774800c03bc7c0002051650009c038cf8000602323c000a8787a800123b13e4009e0b9528014e0928d400720802f7508be78801a0801115001ab480400800de70640748020080019155bacc801208007db4171a0803408008f907b6d88014081b343001e50809608024f7000ab4801c7b49ec00f2080035bb44d088184080021d298800806001d6400120,
]

theorem S0 : RSFrame.seg 52065018000000 52065018998362 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000014514514515115555554155155555154554515554515555155555555555555555555155545555555515555555555554544555555555155545155555555545545555115555555555555555555515555555555555555554145555555555555554555555555555555555554555555555545155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065017991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065018000000 52065019000000 52065018998362 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000014514514515115555554155155555154554515554515555155555555555555555555155545555555515555555555554544555555555155545155555555545545555115555555555555555555515555555555555555554145555555555555554555555555555555555554555555555545155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065018 * 1000000 ≤ n → n < 52065019 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065018000000 52065017991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065018 <= b) (hhi : b < 52065019) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065018 52065019 RSData.cov b hb hlo hhi
