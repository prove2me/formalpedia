-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999783
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:29.681905+00:00
-- url     : https://prove2.me/submissions/cb4acb1f-58ee-42b8-907f-ed8fc44c9af1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999783. Every even n in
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
  0x3c9ff0006eb550d40018087d64004c0476c400364a4540002c06b0d800460800d13001224802697b0d0007c080008308000e5088f39001eceda14004e09f0c000060803fad0170c48042080095f28e4b080301e4890005c247858001c0825fc90000608002084f5b3000284801c485cf4000c08003b300edb480d806a3ec00bc08066c50008e481060800f955498b8821c080623b000d2084a408001c90c6be880980826ad3000758801e11da6400220802737006c1880382a7358000ad52c1c00120801381003d808038083f50006a06afa40036030f300018110ca0008c049df8004c08010f30bd0f0803c08b05c1000048802c0824b0f0001a080180802f29027670801e0803d3f000724806c0826c1b0002e4802a0805c330021f8804e080015100add4801844047400040800551565f8c806802ce54005a0802d71000670804c7554d81610,
  0x8001b700d548804408007cd18418080f0317b60000c080039717f098806408000430a26c080aa09f50290000148034080cde500093c80147aae8c00460440d0003008000c701db508018db2640000e08004cf004f34809a045210005c080014b1fd438805a04a5cc00c4080745d019dac8068080480104a3d481c0081271500020483800fbabc00ae08002dd01b8b080fa080155f0753fc812090987c00126541380068287168003c0801499010670813c346b1800180800c07110a18801437486000061f9cf40016080061f003d68809008008331240388032d953d4000a1591b0005408000f108004eb036eb90020080116f0ae12880160823b85000eac8014080015b04a5dc800a0800c6d012b408020080100314fe00803003b0e0004208002b301450c8054031dd400240858b85000214802a08002a500d9a8803c41726006d865fb10000a0801c2d00d65c802a3537d8003c,
  0x3af24003c082c2870001fc80ca080143b00115880aecd773c001816521c002a08007b50264a8804e08000ad015a14800e0803581007f6080700393c0008ac40d1c007808004cd126b1c805c080e7f10009a48478080341900327c808626b3e80046d35264005a155c2800202033c800060838bbd0000dc801201bc280036080244d08165c80521418e800ba0455c4008a080048117514080e0080d939000380802a083c0df0001dc801e08df61b000010802e08005fb0800a1f002545003e0341780094081b9190000f0804ac77624001c05e3d4006c0418d4012c080274d007404808408002e7022c5c8006225de0000e080161300d0f4806408012fd0082a484c208d888017a04afdc0074080134301825c80600e6adc0036080011b0800191020d1100100800059080006107b751002008002c508003c7022991001e6dd37400a6411e88002a0241bc006e21e8280028,
  0xa1af40005818acb000240800edb008ec880060800c9d007314801810e9fc004208002cf00a2a880542d67e0001a0800dfd020d8c8046021a20003008024430b8d40805c028ac80018080930b003488804008005d101285880060801763000e94803808001a515674c80160804919000510802608000df075454808408083e900028c80fa25da4801f4480000280411ec03a0d1fc400b4081b52f0001a480123bca0000de08003354ac61c807808c97f900003c800e16cf78007e084e6df0000dc804808789c0070080279d00156c82060320c0033008111170011e0800a0814c9b002dfc80362f8020007a0689740060080428300a4ec801e0800aab971f30800a08756e900003c80120802db309ee68804208682f7000024802c032b4c002a0801615002be880481b06880006240154000409723f300000c8024312b4c0006388050000e0679c4000a080044f00cba0824e,
  0x140d700048080e045000880801c08001e70abc48801e080060d08a534808a046c98000e0837d0b0003dc80460806f4d000b7080081606c0007c1557d800063130bc009e0828b17000700801e05c03c00a2080009d2a4b80843255f14402ce080132d015d8081f40805f570138e880160299c400540f0fcc001e06a4880066115a940032081af8d00057880340f5a30002a48276c000e049180001608010f3336fe4808469633c00200800fa700127c80100801bef02493c805002f15c000c0800e4b00202c80160800281027af8806e0802c77010604800a080035f01bdf8804a080018d00a9fc80c408011810ccc9c80365ae7f0003c08126590001c8812e080f6ad000104801203abb8037e0800b516d31bc840e02288000e410686800165020bc000215b99800280383b8000c083b21900006080600800a970259e0800e08ae5c0042,
  0x703e0c0008080085f0076ac802a081bcef0005b080060350ec0042081d81f000100804208310090000648016080022d107c108006080c047000264800c08d50a300003c803203a3180016080a4b90031d480200ad44c001c080138700354c818608011a71a2a5882e40800acf02a370801208104ad000154803c04699c00120805fc500a6108010080205f002eb080120229a4003208034010071c8802e080164f00824480140808077002234805408173f300019c806c01fc840270081d0770009dc806a4bf0f0001408005993317d8807217e63c001e08001bb02a578800add9274001e0801357052638805a080732b00bf64806c1f8ec400063b1c000014026398012c08284d7000580844e080024b01505482340b6d0c006e081e7930006a0801c2269f8002408017d5000f60802008002a105c260808a7541b4003c08022b705771c801623b9c800020801591016edc80700804c670053c4801a,
  0x2bb3f8000c08001150483b0807608009fd01c1c48026080353301ee98805e0453b40012080006b080026b0309a9000e08033c1059c6c80120806065019468806a0aab36500000c80320729a000a22c13ac005e080eb3f0011a081ac080a475000e4882fe20f514041a01c42800501ca7f8000615b44c002852884c004208000650433c8800e0c47bc000a08008dd8407f8801a01f07c000a08006830d2d2080020802a550099bc80100801b2300483c805a0804bf1001db8804208027e3035334800e0810f5700044880840802f11012ca0802a0800fd352e304800c38b894004c0800f6b32c904803c082d78d000294801808006d90167dc83a80635c4033c176ab4021c0805903011de480b60ebac8001639629400b608018b31b479080ae0bcfb400100d96ec000807208c002892bfa40078208b84000802bc640030038e040006041018003a,
  0x3d7ee80010021498001a080177703e044800a0809575009ba08002080eab3000e8c806408001bb08002a1018dd540320b5490018c082637b0002688138ceb55801800a8c1ef000008801c080075779fa108012023fdc003c082ab35000b048048083071b00032480a20800d4f00a800801aba9b54003c027e84006c73cfcc00280808843000d4480140476b4004692e188001e068f7c0048164f7c0008388ef403c408081a700077482120800fad11a2f0802408005db00437880100a37b80038269a5800160803e0f0066b4803008003470f23dc807a0856831000068801c02a4e0001e080c433000294807208003053732c080a80692700038088d80004c1c8af80044083be2b0003e0819008002510465c08098133c90009a08000a30fbb8c8020080062f002ddc80820803a27000e888032052ea400160808447000a98801a33055c00220367b00044,
  0x80201107e3f0809e433a3c00300830b210002fc800a065760006622d1fc009604af88003608001cf01a6dc800805511401aa080035f15fb788042084e5ef00016c800a02fdc000320801f0d000fc480240850921000154801e094f48005e0e952c00780808aa300027c809c053afc001208019b1000b7080200800199068dd0804608008dd27eebc8018303d2c0074742dcc009a1d39e8056a75948c023a08038d700e3d08084080184d002b388032080203300d90c8042080448f01580080060800cf72531148030081663f0005ec800c080760f002f3c801808039fb004f94801608037f3003de080200800fa7023ba08084084f22f00036880969d634c0046082973d00006080383272b000160d91c400304eb5ec003c08003e549a30480120802485004ab880a40bb7c0004e0800fa3001964803406eb74003808004ff05434c81087d18b40190080b2f900126c82ea,
  0x80014b1a56a0801808687000843d9508013c6c1fb0004a080dc3900275c80307d2f54008208013910028988074080947b004810800a31956c0038acabe4000a0801ad70064f881080803e41001308802c0801421000dd086cc080260500ce08800a2fbe84001e083f11900004880080d02c800820801f39005f648078080928d0067d4804837ca7c004802451c004a44a310002211edf4003c08007cf1d85b4803e080244100164880400d273800683113f800f6080005920caa480849c348400540ba614002e3efa30003c08000350800259046c09013408080c900157080460ae2c4002a08001fd0b8fb08030085553500009080ae08037a9000714802aae5ca0002c08006470028e880600811f510024e88006080006502c3e48046080004fbc787080b408004810696188072080da090028d481bc080006b037ecc81a0074d3401c003cef400022e3ac8010c,
  0x828bc100008880462622cc005608287ff000ef080c414d04800fe8729fc03607dea0c04ba0806443015288800c0800b6f01b120803008009f5025980801a1193b4001cc644dc001e08003b310d9b880060800515004ecc801e49f23000a43a2538001219f51400482a3c5c000a080012503fd8080240800bb9052368802401d49000380800065028780802805efb0004a024f8c00e20800ae5240a688078070a580014080296f0033408018068890006002d1900040063090034e080078b54b7e4826a10116003840528d8000e0814c5f0027a480640800bcf0013a48030ac77cc000e2322b8001c0808fb7004bc0802a7352f4005608003b30445c080540801fbb07e7a8804c0800083080010702c101003208001eb013dbc808a080013300d208802408ef839000040801c9476e800080381f8003002169800062a0f4c0036,
  0x80051500622880080801e2f000c58801e219224001c0800bdd00e9f4800c080829300029480020800529003058801c08001670176108090396bd0002633983c00c00800125217a44800a068e5000323bed440012081d98d000ba8802a056854001c0817abf000144804208be3670000a8800c082642f0003c0800e6995b40058080a7d700045c801e080247900b98880c0100003d2f1be880360801d7b00b33480540800c6100df2c801a0808ec70019908046062a54002a08000ef0b8a10805a2b9ddc012608222e9000750802c0815c790002188586080a529001b24832608003fd009b20801e080349d000b0c801827746c00340803a4b00042c80060800061040b00800289f77c004ccbed1c011c083ea7f0001ac8012a603d8001249d404000a080bef9003870803808006df0062e080a60f9eac001402a1fc00280805c87026124803632b890005a0863a0d00017480262ca2f00024,
  0xfd0e000120801f910015cc803c08200290008ac801461ccf4007c0a8355b00000c804e080006508001910288a90032080794b00dc6c8016cf8a48002408024dd104730803606b9c40014060e5c013c084b74300003c804ab4a1f000f0ca0eb00178080026bca62008002082159f000484808440621401aa2db360035e2a6ef400420d9020002008182b1000320801c064d28000e080011b0800427022bad002a13ef28004008007ebd42968800c0813e770010e0801208003b90132fc806e09518d100002080708ceb0001d6080261502c2cc801c092b13b0000248006081bd01000450803006d1700012080c881000ec48020081af690000bc8010d2e3dc000e0801c130c01d0801608045ef01f5b4800e080a141000658802e043d34006e0802f270010f08112084cb3d0000e481760b8e80061e0803d3700046c802a080341b007a30806408002b30055c8804a0804541001f8480b208005cb06f0f080b4,
  0x602a4800320807d1d00544c801c0801cc900167480ae08024cd00207081e202ce9c00a008da3b9000024808c69cd540018c5a8cc0022081041b001b00802004214000180800a21008e108046080112d002cdc80c208000a30d058080120800b8d09419c800a08001af025a5880902bc18800300800049081408803808083350010a88034080001d080003db61931006e08729a300008c803a082641300006083ea059b1403208cea74003c30f7b40036088117b000038800408024df0020a0801a0806ee3000ca480a6085b6000184ba6500008020020000a0af86c000201f948005e1ab0ec002408011150434ac8062089c000016080006b025974801a0800f9503a6608072a6e93401b60802a2f000fd080300ce270001c0dada800a419747000160800761dc2b0482c00800a6300efb480420800b990481408028080013d717510803c080015b0800455029899002c1213a00040,
  0x61f41c048e0801ec10674f88012342ee40016788688001808000ad017e988012080009708001cf018c3d001408002932b31d480ba0709d800423f2e9400300801aff006974808e24b178006e1b7244001208001158103c880060cc93910000048040116f4c002a080074f003f1880140a4a16f0000108010868e90001404c79800180827cb5000548801017b8a80026080189b00197c80360739a001780804357025230820aa2950401c458618400b4764bb400d277487801e608228bb00007480400803b1b00045c802a1d6a48007ebf4b7c002050a1fc001e270670006605c75c00ee080f3730061688008034eb80022080009501c77c801a08038c90008c0805e09571cb00000c807808018a700a04480140874ce900002c8072080166902d4788022a30c44016402e30402a442ac14026a08012d1020ca0805c0346880010,
  0x348b1c001e21e7a8004a0802531002f2c802a080809500377080360813373000674807008006ad00434480120800107080061100daa1009c06508800086451780042295b14007e021b48000a080033504355480920235a000640807fcd0010688050baefc800dc08163750012c0812e1fe484010c08000c108001af036f9d058a05d8d80006080015100dcf480302a67f400240809949000c4c802208519fd0000c080600802f290ac680800e44d334002a033cb0001e8765d400940728c400300802b97047cac80620805b49019678802201aebc00240ace84001e0874dd70000c0809208cdc7500007c80280800989001f5c8032042398001c0800c5b11e9b0805c1eb588002e560d9c006e3370c0001c0803b45021c188074080e4c70050608088c1d3100080741bb000040b17c8005a08005db00de5481a4081b5570005f4806e1455b0026e,
  0x8537fc0012802e400072c92194001c080150b00288c8002080002f1b6820801c08022910227b880a808003b901f2d880420800871001b3c808a0801a35004c80801e7b8f94001408019db0008cc80580843c9f00030c808008027c101510c8048080cfb500166c8022080025f0347b8803009be9800300821e9300016880140801b6b000b908004126c7800ec0800097139070807c93754800740819c25000230822008002e30dffb08044080c9cb003b68804e8fd89c000a080004711785882120d3aa4028c8b9f2c003c05a1bc0002080245f011540805a080201d0f0fa48022a046e800141cd5a00048080096b0e4c50801808018b900e2a080c4165738000c080094300234080240785e8008c0801bd107d3e080520800e57083874800e080013300f6208076080017f064dc480a80f378c01b2050380011808004cf1cc0b082de074c2c0036774b7800520800065046ee48108,
  0x801003043b848020080b875000164800a045d38003c14b5f0000208001a50c842c8010d90fbc004a170078004c080025f0340808048080032b00a710803e080016f03e2b4801c0d788c001e059d00002003d3c0003c1dece800280811aa10008b880aa3ff48401020441e000ac0800d557fc548848c0628b00018080006502a00080c00800da3427680827e1b4a140052264a200018056eb0008c0800e57008a6880a01279c8003e48e82400040800f175a9b7c802602507800100800c830160c880063daf34000e11c2c0006a08001f700afbc8038084e9bf000244802808009250ccbdc80b620f9c0001e03c2a400060a21bcd000008804ca99aa000186103b0003247a10c007e0847d25000310801e08055670009dc80180803865051b0c83d80899d3300007c810c05f67c02f602aa7000600803275016f908006,
  0x8002b355de7483000802ff900768c825e07471801fe080014b017754810e088509f000120803207571c005419e4f4003a08001e7024ae080140801e130023c8804eb76aac004207bf880036039c1c0018a85fcc0012aad368002a080201b0303dc80ca0806ff70017d0800608052bb00864c803208008cb03df40805a080377503aebc8046080016706d380802034e940004e0e72d4002a592cd0001201f234000408039a1000954807e080026b00cdc8804832f95802600802719001a18807808b5ef1000028804e08001b7010d2c867e277090003a08909d10000cc801a08011e7039b38801e04940c0036046300006a08018ad00e2ec801e080673f000f908018028d400048080016f00d110800c08009850902e880125b9794000e08030cb005408808a08005290d3c7c8034886a04000621d950000c0809ebf0004f8801e080219700912c802a2768580006,
  0x1dcfc001ea172a8003a091bf7b0000248006023ad800f008005995c7e5880e020b37801c2735ea4000a4c9e90002a080025f0a2d5c80a838b94400920505e800340803eff01b30080b4a2889800da080c7630026cc83c00801ca3111cbc801e08002c501ac1880040523e0001a0e4fa4005208001f308002f50237a9002a175824010a09c920000408b44eb000048807a081de130001dc801e02412800360801709017f248060087dc0f000034802418cf7c000a080ba7f0001e08090080195b1aeb00806c080285108050880207c89e8000a09a3b0900000c80420800d87084f3080aa08000a708000bf361dfd00a00385a40012082924b000138801e084f87900027c801a080a40f001498805a060d7c00361c0b980052090b19f00003c80020801c2b0009a0805810e0f0002c2c52280004080801500201080d808003df006f60804269210c003c080002f99af5c8018,
  0x8003fb0087c0800e1e1394002a08000e5080028103e031001c471fd80050081b4d5001fe8801608d302100003c80020a181cd000008800608005ab08923c80702000005adb7dc815c08144c1002de480200876dfb0001048036a257e8004e080946d0001fc803089c5c40072080020908004190101c942b81537b8015c08013930234d0804c801bb8018001d23800c8132ad800040bd84000300800b990457e0803e0801e4d00133c801039980400925443a00148034a1001b0080017f590fd0c00808003c7006ce0801c17de28001e0800c89002724802008012b90016648048080153d00180480243680e4008423546c001e0800ffb0a7090805a02807c01a2080bb430034f8805c01c12000a6801dd40188092804700001481380807735006cbc8076232b480062080c773000f94800434a3040056098726700001080602cc65001000801369002850805c0803d7900f308802a,
  0x61c0800720800fa70019ec800c04cdc40030080666102501480e6080b5d50002b0805a080e0b90006c4807c0800d0112bc3480206fcab40184080266900078c803e05bfa0021a08162df000c3c806e0847f001de08001b100d854836608053db0144d8803e407c3c001c189e1c00080800ec300190c80fa01fcb000201404b000580806c31009a208038181a900004080a6f70036a8807413f0c00042080263b0aa08c8072082cb3300059880100808231004b78805408000c7311f1080360800065434b5c80325cc3c0000a08009fd3edf0c807e1500300128080149906b4e0802224da1c00260800c890d33d0802e032bec01c20808b09001470865ac180b40044bacb2c00782a9764000a080006702853080600970500036080281f00cda4800c080047f18453c800e030a300018080dd0f0003a0804608006490085748014082868700074c800c0b978f5000004800a,
  0x815c1f00175c801e383bf0043c081c93d000288800621ac8c06060800097103620801a4c1f5c00d60800cc7003d80801e080747b00570c80080d38c4001232269000241ed418000408001fd08d6c08002b34214000c14d4cc001c080005908000890766ed002c080403f025b7480360800137109318801e080254b08658480488f01c4001c08024b50982d4802caaffd40006085d8f50000408054b88e38001e080612d0009f4803a46c788003601a064002c08000891acefc801e2c6d38001646c1ac005a47c86801a4317f40003e03dc9c003a032370003208e2d2700001484da0f25880192020f2c01aa0802831000640800c08004b1701ff880640c0d200002080011b04819c801c02496c00389c0124001608286b100034880360805597004f8c802401d8bc001221d8f000240800e2f00b14880080800241071f788070,
  0x1e05940044024acc006c0800ab500848c804808000f166b17480040519240036080009508007e101a16102cc4378e800a65f4dbc00fc2cfe2c012c04fbcc003cd5ad94000608001a50166c8801e08006830fa524801a171f080018049e980016083443500021c805c6a9edc0012255d00003008003a10969a0802e0800b93002124800e1937f800600b3fef90000088288084dfed0001488588080e16100771880ca08012b902c7cc80ae080178d00a7e8800851716800069247c400180808509001264809c08aa6dd00001c802e2d3dc8002406fbd0001401e7a800160808bd9008dfc80067ac2500032085646d0000ec8010080011523349c8006080067900924080360800bf5039a14801e2ade48004e0826d290006e4801e0803bf506ccc0804808019a30ac230805a8aba540014080098f0273d480400804bd9024294803c44fc04005a1439e8003e,
  0x8015370018808052043d6400862284d000040800fad021a0880f60808f8d0046d480c210b268000c080b1050008c08012c09b2400880deb1c003808003f501007c80b801fd340008080118d2fda048084081da1900082c804e7200c800a86736a80120057308000c080a5290007d0800408034d30010388024a16580000c08000b501e13880080803167005758817e0805a2f0005ac803e25b1a0002e087554b00012c8122080004f3604c0801c4794180038080028706f6c8813601aa6c026a3a7238005c08023030544608030081bd0d00164082f40816405002398800a0801b3b00123c8066080539501fba8804e086c7310000548054317de400206601dc00b2234210013e1369ec002608002b3017de880060800f0d08e4748090028234002808f2a400360a49a00056080281301cccc80062aab3800300807267019888803c4b72700046,
  0x52bd8004e3eaa44004e382950002a08001c902565c80020d3fe800060d46e4002e021c900018c5be60006608041f902376c80080803367001754800a0da5b0008601c16c000a043d10008005609000160800c117fbd8c80500b56f40078a7db9c001c154cbc002c08002cf008c6c8024080227f00240480dc08005092179ec80a409556402f23eecc805c40804ce1002970800804940000304d7a60003c032ac8000a0801567032424800276ecd0000a1d1234005a08030fb01c7b8801a06964400061014880030080364d00f158805808004452b92d8805008006f7015bf8800408100b5000570804e0803ea10023c4806208007511e09108046080043f007134809e31b838004c260850001241bddc025a08026c9003b4880300805b4b0004b88006080319109280c802208027b90107588042080040f00969c8302,
  0x800065cf6f1880423286ec001807f41c00140800b99001514802e08003470099c080207fef800006085463b00013c800611a20800a00804d05007e48812008002e70067c8806e02ffd4024a0801517021eb8825223690401b008002bd00e88c83120804bad00d110804a050f0c00060800623003610800c4a7688000c0816bdf000880801c0d16e800020ceee4004208007eb0850c0801c0ae91800420a65fc001a0804903001e50803403de480006080019900f8f480780831b310000fc80920e5b08013008049ab005bf8802c691150005a049a9c01c008c1db900003c862a08019c7011fb880500b20885000008801e4034ec00341d5bb4000209b5c0001c196e78005c156d70003c3eb798001c080002f248e20800c0754f8001a03e81c0024084a10b000034806a083ddb9000078803e1addac005a100010d016ec8c0a0,
  0x1a3d9c0060477f0c031a08011d104d150807e0800e57639d54800456b494006804055c006a0351a800b008006b9016fa88064034800002a08016970ebdc4850a08023590019388002080130d00296c80309150ec001206ac70003c080050301164880220802f0b00360c802608024f5029ea8801c4c6e90003082b5100014256798000c0807eeb000730801c059ce800324e53240024080018d01be84802208008ad0ffb2880a4086d2d90000408016080fd6f0047dc801a080004f05e7e0800c080127d000e98806a0804b43009da48048070044010208044c90004e0801a080041b11bd44805a45876806b4732850016606ddf40002067ac00046080016701ad9c803c73dafc0026029e100006080033b90e2048030c5dafc00241000115063764801608015430033908032205a6c005a08ff17b00002880220817d7100090c801a0800013080011984d0010004,
  0x8002d7004f2c80600800f0d02907c80c20800e5919b9e8801c0800e2f0018f08002080204d00cefc800a081aff5001cc8804a1170640010081196b00036c804208024fb044e808026080a3a9007f54800602a59800d20818431000d1c803c1f9e640040048a8c01c409e1751000014802808bbb4002608009eb5b6f88806a41901c006e080010702c7e8808a080478700677c800c06fecc001c087071b000054800c08000430800083a62aed006e33a42000a0080044905b560800808024af0007108030080031d061f3080160a43ac00960afb780138080028165c62882e8064458006616551c0188080fe750002d480c4027e64010808010250d779c8062080074b001ea0802a087b23b000134805806507c01921419a8000208ea5c002406bb0c0030179edc00240801c99000dcc80c60809527000da880a008097eb00388880962ab424001a04947800043004500066,
  0x9492a4000617e808050403454000220801b31014de48006087810002a08047dd007c7480546668c400427419900048da8e6001ca080083301d2f480720800b11017488818c080061187bbd080460803b450015cc80ea08008050307b0802c19cbb80004087dbe1000030800c0274f8003609a7aab00000c800c0a17fc00200801f390a588c8016080e0b700028880540824adf000720802c086c38003c054410004e74d8440016082aea7000318801a01ceac011847367c00140802b9702bb7c8022080063d2a63788002080074f0ad1bc8024063f740016080027704350080120b6094003044ca9c00027da5c800e808477b900004880600800445008e38803c0800c8901809080ea15ee5c01703829e4000c272d8c030a047e500488081cb2300028080180801acf0574f0801077e6b0004a086b43500002c800608013270028f08022,
  0x15a224001e06d6e0004208096a90002ac8012cf3408003008001cd498e28803286c6e4001c04965c001834e54c00060464400074080037100501880120807ed30018dc805a199a0000520801d09000e1c8018041f1c003c0a526400060378d800ea9969b4002c0800fa3037c3c802a080022d08004930176f900100800df30019c8803c080035b00f0f08026080316100082c80162b1ad8004807ab68009c080031d07c77080a408000bf04f6b88412096a41100000c80620801c55000860807e08008210b963c82461eeb78003408006d300f9f0805008006530031f080e48c3a9800160cf03c0096080003d1ca790804808287a700012080360800eb10069548128080481300e9e48088332ebc005a03c1e000540800f0719d89880360ec244001823ed4c0038271f1c002e260310006e08224bd0000c480060800dcd4f0df88016086b4710000548074,
  0x7060f800024e1b8c001c6c3e4c0020081b61900026c803c08013570068748030271f4c00881827e4000e1c57a800600f63080036205c04006a081daeb00085880b00246f801a2080145912786c816ed80198049808002ef3a2d9880c6080f871001074802c9b11f400248cb564004c0800335009c9c80f60618780030084d63f000048801a103384001e080e7490007788006080d8f500035c801e08002f507a3f080280673e00020d2c1600058080152b006db0802608013ed02b634805406b5f4002827023400200800f7f067274801005166c004e069ed00020080079f00271080a808026dd003be082040803bcb0003b8809c080961f0006e08040653820001804ec300032080059900778c80340800577502e5480320802627036380850408076db006e088058080274d082968801e0cf54c003208039ef0526d880a0987f480006,
  0x801ee30010d880300802fdd001888801608017e90136bc81340802735003b9c80b208009250f74d081642246c800dc7ac610002c08001d30f7958803c087e1ed000080804008010c100a200804410000890503488012165b440072080b31d00059081de035f34008c0ef89400ae3e8fc0023404d818002e30fe340036d5537000661fac34000e124a18018c08015970010908016080067f018084804e0aed08004408005cb572cc0800a08015d703bae48038064dcc004e0802d43009760801c13acb8015603462c0084b99b44003209b0eab000010801cbbcd28005c080004f08000b509d1e10022080074504adb4828a0810133000d88846c080db7300087080140800557052d78801633cfb4006cb00cac005008001915f0e24803a08008830519908098080a3730006408040122f40000608ec5a500003c800e08002a506f2f88060084a3db000118801808415490003388040,
  0x80017508001a51689c100122909dc009808013df000e5c802e6ffed000980804d8d02c560801603cdbc000c08005ad29a4a4807e0802f5101f4a080200807aa5013a20835201d8ec00f20800dd5001df8803a180384004878c384001a08001371482a08018083c9890004f080400800e870145b080360809d3100122480980800edb370a84801e080281300ab98801c252720008c0803cc7000518829e12cbac019a0287780012080beb5001e64801e080107903fb3880a0080013900b838801e0801afb1e666c803c08023a700d9448032080006b03aa20801c080028708005b300d5a900567687e400044be43c0032046a9001ec08a603900002880fa0800eef0b4f3c80440c9e740106080015b0800419029e51002c080772101017880360847da90000bc80d6071580004e0800ef900585c806c8c5b6c004a0800137cae448802e09a9bc024e0e84800226037164002a08000676bd960804e02c3c4000e,
  0x8005650029b0802458a158004ec87af400120a737800349297600008080044308004c10050f1000a08002ef02dc6c807208031210019f88006080361100102c8014080023312320c801e85f2c8005a097fcc002a080f2f90001608088682230002a025d64004a04d07802bc080480b032df08440080096b5bc8d08034089a7c500001880260800871ce21848012c657c80022080813b005c7c802c37e51400e20c6e88007e022074000e09767fb000020801c0ac338006c080013d130dd0800e080585500ab8c802e08129430001688008100000d65850880180b30235000008801c0817e0033603846c001a058dc0005e080008b06159cc01e08001e703a5a8804408003b90071c0810801d890018c0b91b80288044378000a0800b4700798c806008002e3080034700bf4d004a08017b3015560800c1945d8002808005ab013e48800c08000df125be0805c186cc80094,
  0x801981000f4c8016080727f001ef080b64a817400520801eef000840800e081ae990002b4807e080269b000c88801c05ff1000c00801f4905f490800e080009d03017c803c03076c00722970c800d80620d800700f90d807102175e8000a080026502e6d48020084a21f00017c80cc0647b4001cce6c340014690a340028080473500068480980cbf409000004806a0800d1300f70880328b603c002a081a11f0002f080de14371c00420444d0000408d19800380bd80800280499f800480c0438001e0b01b40006080072702b1d080242480e8000809dd9a1000008812a0e469c002a0969f001ec08002b300c5b883960313ec03ae080037337d730806008078dd0096f0800e1716f4000601ae78004e0803119026d94801e01c990000408028df06d008802608106eb00206c807208013910042c8803a03a3d4001a,
  0xa03bb000460800fa702fcc4802a024750002408000290800191db1a8900060214a4001a080617900b1f8801875ffc80004032e50000e03239c00a808007b544d6448040588c9c00aa1edd300018080083f013220800c024d880058207af801a609013c032a065ba802620648fc00480801ad5003d5c802a033ed00030090e1150000308006080130700d824800e1173b8001e0f5984002808001c108001cf015a75009e080016707300080400800a6702dd808030080018d01b1e08020090f41100002080183b95900082448f8c0042080d2bf000be88026b5f5940070080438d00134480e002d1ac048c088705b00001c824a0808ad7000f90802a08001510276b48032595858003443ecf0000208003f5b16d64806408018e5000c0c80380801b83005654801c0800a9f001bfc809018da4c003e0850fb10001a0801c0a0b78001e0bcdfc0038,
  0x81180d000f808004080013908004250133c9001e67bfe4002a0803f7900c6a88038080076d0716d88028080004f254298800e08077cf000364807e08000e508003f101a1d10022154ecc000859b8a4003c417fc4011808089b9001adc801a0657e000720806b2300110c805a0b191ed00000882140891f5d000060803007be40002611a314003a080001108000350e700140f00c07e004aa02124c00a80844ced00003c80325416180018533048005804eb58002697813c0030029764000c16f0e400540338cc0006080018d009ec0801c0805f9500748880320801597000e8c800a080b31100033080029be934007c080cc2b0018cc80f0080187d070e0c8356086d127000068800c3db0d00048896060002e08145f90007ec80ce080121f01590880040832e000ce140c5c004c08028490057e48144080005302c7fc81200803517070a6481dc089dc4009c0b36d40042,
  0x80006715ea3c800c0a9944010208006f11ba87881ee3458a4001208032cb006b6882e2c38ee40078bde5840028085376700003c800c07adcc005a4e51780006029184001ac882e8001c0b61f0006663069c00620808b0d0055c0804c08010bb56d55880060800b290016ec8108080357b000a74802a0800a63024d38805a8cc6ac004a088ea6f0000d081f008001a50af0508048080392f002a008074167fa8001808009a90028e8802e0800d130022bc801e080052f67e690800c080035b007698801e080632f00119480080801d390011d48018080c433005174804c08003df0064448050063ecc0064080009508513480ce080023300dae0803008016450e51c080de4796fc00d603b8c801aa080098f3118a482e80801069047304802c053fe4001208bb35b0000288282080283d000b8481ce080336702d9c8802e080645d00030c804e08000470532e0800208007730128cc801c128d6c0032,
  0x3b0f880152080360500553480880802c77000dec801e08b1365000018801208292e5000c0c8012080003d0981c080a2080006b0f8934802a0a8b28001a0800dd36c04e4801e0800aed02cc6880460404ac011a0203e80426080008b019dc4801208215d1000198800208023c5004a1480060232a8005a08048a100107c800c05510c0088bbe99c00148f8dcc0052080011b01e0f08032082899f000b2c800408000830ae0cc80140805d6701490c804e0802f050010a0838e080006d0300cc803e081c94f0002c8808a05c91400100903ab900002480360801ac90bdf7880b4080116902cb8080380d35d0002408004250aaa08801e06abec005808c598d000084802a08cf04100004880080d6cd8005808000f108001cd12ee6900300800580074080159b09c980802e11c8bc001408000950a9aec8090081d5eb0002a4807212b5b800f0080006d080010f021e49012c08011390034408016080035f9ae0fc803c05ba0400b4,
  0x80015b188c0c82f8094dc7100000c800c08007c305eca480500800eb71894e4803601d738001c08009852eb750816e0e016c01080802eeb00b3dc8038080060d0030148016230c58000e080065300394c80220800f67001bd880482df348002c4b2fe0003a080871d0003b4801402429c001c08005ab00c60c8054080094900234c80b00800e9b05b57c824408001a507e9b4801e044700010e37e2f400260871f1d0001d880480813b2b00264880b221330c00140811aa10027ac804608009890021f0801a080032bad042c8036c7dab0018c06b7f802f40800ae7005f50805e01d52c0054102dd40098092914f000014806c08a7e9d00002c800a08008db085e908020080163300109080122e58a40040080652101194c809c5c7b7c008408120e900012c800c08005bf00a41c8012080028313c3b0807208001992aafec803c0d94dc004a0800ae530de80803c08a3c3d00003881da09234400ee,
  0x803437024a7c805208009f7017c40802608002f514ee5c802a2ad520001c1a3da80020034fb8003a080008942ba6c805c080554f0002d480120807e43000fc8801e03a96c00c604fdf000040807655000318801e080d0a30046d48032dadc38001e0804f1900fc7c8024081d4a300050c801808660c005a080280703310080c635e86400b2048a500038306f20004208000b30800107034b5d007604e450008c080ad05008cd8805408001cf04237083cc0b9698010808002870efe28805e0d4004012c166a4c0008535ebc0004afbb0400361e5b50000c0271c8003662ac540092af19c800520be554001201d4c0002608257a5000134801ec1f0a8004812bd58007666c3b40024c6876c0062080161901055080b22f1c3c008033130c00cc34f8d400a208013ff006070812c39705800ae,
  0x8006df5b1aa8802a76b3b4006008017f303e4b48014113aac00400800851274bcc80560a5094b000010804609082ed00002480204a252c001271bd60000408010210095e880380802f450035a880640452a0001a08005ad008ecc80b83ed1d400c00327e4002c11cf5c00a89c07e400760801a210a2eb880ea08795402ac74f04c042838150c016608004c15452e0802c46bc580010080412105bba8804a0803db5015a94804208040b7040d30803c4796180004080064d3046b0801e080a4ef00048c800e2e4ab80004477810009624b034007403fa7c00fc080a10f005a8c807806c37c003a08087cb000300800c080e84f001ab8802002fe480012080156502fd64801c0802f4d001314803608003130b4660806c3f1d58004e082c02300011480e608109e70002e08100080038f00daa086549678a800ba08009ad02100c804a01e3b00006,
  0x8000951c435080ca0eb2b4000203a8e800060806817003ebc80540d69940036101618002808bdb800600800593037698807408005c9071d40801e130b1400b23946e0002c0801b050cb528809c0264b0003c08006070035f880d808002f503b5e8817807447802126caad4035e080962f002ec8801446f090000c98b4d8000470d430005a08000ef0800119013945006007017c01680801d4b035ab4809c080062300ce7c80a208001fd01971080300d6470009e081195f001a6c800a08006fb0fb6a0800c0800f531c91e880502b9b98002a2225bc003c080086900561480100fdd1c00200800b2d01f93c800a0802089001e7880200922b8011408002b30ebb8080106c3a20014008005cb009ee080a8d76bf002560518c403b608003b900d8b8817e081266700039c805a08012bf04eac8805c5530100018189fe0002e08029c305c6dc8006,
  0xedeb8000262efac00780932d1900001c82100e4ebc04780800d13001b0c80da08040450079a0800a081b97300009c805a08005ab059568800893aa080004080035f0695408036080191b0979ec800c1669bc001e714300004a0800cb9264304804008001af00840c804256f23800600808a0b0082c8801e5a59c4001808007eb00408c801e144c0000180800035062310807a0807bfd0025948018087f20d00002c8028080358d01ea7480ce0805a3b003d40809008032f30007a0804205f30c004608001250782d0809805fc60001c01cdb8001408016e500370080a203c0c4003a6e1d3804aa038394014425f70400660a06e000203d8fa000827162140002257de8003ca7b7200006294244003a080029300bca0803608005d1002a2480fc3af1dc000e080189b0ca6a080340d0548006e0817d0b000154804e50000029be0e4c048,
  0x26902400544534b4001008a1a40024080109d014d24807e08bd5800148acd70002a04243400100807f61001a1c814c247bec001e080260500c41880dc01b7b00068080949f001d208120030820001c08003350430f880961e812400e608030ef0009b08112081a13100051c806852519400160800b15005af0805408001eb0438488024ac8d2000180b01f0009e0800293006994803a100000b08000259c5401018e40792c00ca08025010264308036c0b724006216496003ca1800013a53fccc17008018710251d48012065fa8000408718000240baca80002080023300e1dc800c0803bcb0022dc801e0803bd7003aa08058080359b00087080a80801a2f01e8a0805406fc78002402985001100881ae5000050806412d15800bc027430002415fb9800120800a8b0336ac801208024f5073f00800c33bba80028085c1290000d88120,
  0x801f67002668806c2f6d40001601d09400060800f6b01d4d8801e08b7f8b000054803801df2c00300802c7700637c802a080a1fb0011d8807808012d10044088030a606880028126ac800f6080025f0606cc80029e3d3800587152180024047ca000380800fb303dc7080cc080e4470074a882d6080009d02509482be08851000840809bc500024880a00802653100c3880180800edb03ac68800c12dfe0000e08002c50093048076042348004e1ec6fc002a080044f18529880f0089801d0000a88026020e0400220801625007d88801a080017b0b311480461d9868003e0800dd30049dc814279a958013408004fd0031d080580804e530005a0805a084a66300021c80360800097b24b80803641a714000c1b95f4005a083c277000078801801e0a800e00800293065318815416c05002fc2df1d8006a0a26ddd00000c80320802ec3011c80804808001bbc52c9080c6,
  0xab582c004a08001eb0800419009e39006c1f60d0000a24c96c005a08264a100025880860842e15000044804e0811f75000260805208001010162cc8024080095f00210c80b6080c221000aa8802a05f2ac004c083ac9d00047480080800e2f0031b4811808018e51be15482820803b2d003318801834939800b408001c1047e80805a3fb3ac006265ffd8004e0226dc00481e3184030a080cc8b00034881e8085fdfb0000e8800408057d30012908020081a900012081d9cb00009480a808015250e3ddc801c08049d303516c806608001eb00a0c8801408023a701bad0803469dd5800121fc9bc0018bb37dc001e602268002c49d3c000c008001d38339c0806c0264380006080033d006f4c801eb60360000a0583bc004a0807901000248806a17d62401860801a0500c4f884920c705c018608003f503bfb881beda938c001608001cd08f1c08002164dbc0012,
  0x465234022a421ac802160801db30042ac80d21837e8008e01ab8c00140818f05001924804601efa800601af0b80032c7b6a4000467698c006e0413e0007c305a7800b016b30800c412c78000540802a8b0829f880140802aeb00439080a00801af304e4b08092369bec004e0801f1b017150804c6219d800120800ce300174c806006db6c002a08008db063f60801217445c00380802cb30838dc801c0800503010b9c806008014a1021dbc801e0802c39035358800c08002595cb20080120800dcd001254801e3091e000320853017000214802e2992e0012013c6e003a80800fd10023d082dc98e608000e0f746c00181299ec000408007c3001ddc801a08a8fb30000d0804c081eebd000be882547287b00048080179f1d35c08046075a74000209a93f3000010805419bd78000408212d500060080080800fe91702f0803a,
  0x2078dc04f4080007f08001332bce4d000a4acf4000180800db7001530801a079414000408151ed000c2480140450f4002e7e7110005c08005cf0064b88006080e9d7000d648066080094f2006c08168080081565c6b080b8080026b50970080080239f0002e0807dbf00087c807e040de80042111354006e08079b10015b88022080179b00906c80080591740016080aa57001278800e08019ab0020848010040f2c01463ad450002a081e58d000094827c08021e5000a0c80dc0517440194080f88d0007b4803a080017b10e2d0802608006fd005554804608d052900004880ce05fb3c001008001f7037e248018080253d001e0c807208002771658588036080059501218c80380a2d1c008e03327002300800b4719ebf080e408009fd0305088028600fa8000208008331cfa84803601e418001c4239900042104a6c003c0805d19000e1c800608201350003a88030c3e0280066,
  0x7ad788000608004190377bc803c01bb8401569dac18040c8bb7b00014ce9878001008002ab1567088054080827b01404080060589ec000808a49dd00001c801c080028700c9cc8048076a04000208016330e372880220800a7f04dfc480386a2e5c00060800377016b9880ac08002c5377340801a1019ec000c080553d0013c4801e921e1800a00ecbf8005c0e684002da41a4bc0014359024003004a074005a88f0900072021f1c02d6080010d0526c08016080011900dfbc80060aeb8800480b326800300903369000048800208007790b827c801c09d887900000c803808006851c61548036269f0000c002cd8000ee0800e5d002eec816e3edcd8001208bb601000024805c03385c001e08003f52eb9d08004b8e61800240806fbb00666080440c941800480802c350241b88010024f180296152c6c00a0,
  0x8005150070a480320800269005f608090a0e04000a21589d4000c0801231001384809c08034af00313c80280cda04002a08000c5bf155880960616d401c48819ec01060802e1f00154880302fdeb8003c02acf0000c04a9b8004a080ae4d0003a4801e080161900afb880783b253800060800d85004594821c2a6104027408005ab06894c82360804db100478080060804d2f001ffc807202f570008e05c97c001e3d4d48000c080434f00cf60806c080cf07004c688008080042dae219880340800de51846b0800e0800c4100461c802208003d10068d080a208000650d0aac800e194630000601f2ac003c7ea93c0034504a5c0074080b3e10038d4801024f954001a060ce8001c0b2a100090100000d08000bf1ffa110168080003507eb4081e00800017080004318f0010062080183b002e7c803a0814b010004f8807a0802e7f06b77480400800853066ec480081ab0fc0066,
  0x8007d36368c480200800dd300158c805e08003730592388050081fce700008880a20800047412954802a021ef000520a3ca4009c04e7140186080065b0029b881b0080018502899880b005ba9800180800623004d3880120804c8d002d8c8030085d37900004480f40577140020495db400b4080046327fe3c808a080061102c1d080d21b41a400dc08004a30136d4827c412974002c980644000a0800b5d002bb0800208aeea1000094803608042970058a0800a0813fdb0006248054080420502c8d480de644f2800e002ed7800065191e400280854625000054801e0800e35388770804401e1e800581daee80026080047f0547fc81440828d0500073c82b8027f44009a84b3a0005c080bcb7008c98807811a338003c9cfdc0009644e96c000411a7bc002a0803cdd0066a8802c08e7ec900002080a66bae7c02c4080089f01176c8006080007108001a30cbb81001e,
  0xfcadc01c20d3df000600800b659ad710807072b67000440359f8000a0808dd300317480022c8a900012094a115000014800a080149f2ddf988014083770005a0802fdb005a148030081666d00079c81cc080129700753c836076cefc000c038e44001208000a302e638803004fa8800660b9d5400080ad944001808002415eb46480062f39b00112080644900063c8080038fe4031c08008bd00303c803c082647f00035480863b225000160814bb70002ac804e08030ef00049880620802c410182a4802805427c00020807ced0005b080480807dad001640803608061c900262c801e080ea4d0010a88088190ea800680a6525b0000088010088a2800381e20a800660800d2d002bcc81d20ea91801102546a8004608012c102f094807a0801f0f004a18816e0801f91000b84808e080cc9b003660830008000490800511034e610054080014b45bd7880560570640004,
  0x80015d08c9c4801401ccdc007208045770025188010242ef8002a31cfec001e08001c908002f90170b9004e64431c001e28000038b2400c01e39a224005a0802a9d0011d0802619d74400ba04f81000ee0805c7d00ba84821e49e718007c080019902eec080ae020cf40042080321707b5a085900820ed300034080606260800096080096b1e79ac800c0806b0501cffc80480802d710228dc8012147e18001c080144d085410802a08001610bd5c480120e3c28000c08dcc0000e034a8c001c08000c1019ddc80083b81fc00160805219001110808404bc78004211c7cc02d208002cf2aaa00806a5066ac010819b3cc001a0ff218005403c440007608001fd73c404813803db8403c2071f60000a1cb24c001a0803daf00bf68801272f88c00420800551d8e710805e61f824001e080061f006be88054080010f018390803e,
  0x80003d08000c72ef741000c08f8e3d000018800e026984005208004ff0c5148808452746000201d46e005fa06f72401780800e7d20808c81340802ba3000a54801e08009ef0168b8800c0803d3701f90080222f7b34001425e8a4001c342dec002a08035510004c880800a49080028cd39980008080b90300651880760800fef0027fc802408059e9000eac80300aca4c00620800337556f90800a398f6400361f9dd0001e88b1bc00180801093003f2480422f226000380800b3f1a437080040800a39177b28803c0ad970004a0801543098a5c802e41b5000038080076d6da830805a0a7d6401620cdc7803967cc28c043e296470004c0808609000df8802c43768000460803637004d04803c0a84d400200436fc003001b6740066080616f01b2b0800408039410622688006084059500003c80840800623013464800c08002e76abf248024,
  0x80b0cb00641c809c0800e096d0624803a08069b3000e70803c08003fb004f98800676e6e40018dba2b4000c0804289007074801808003b91952c4806008002cf126e6480b005d55c00180806421000304801808317c500004c8010081c54f00039c8026085c48004636f42c002008246130000c480d60362d0004213085400180648e4003e12a340002a0800f5b073954800a080127d03a428802a06b4fc004408143270009348006302f90007c08021b3009258806008012370faff8804a12c3640046080669b00433880660205d400e0cfa084019e081dfd1001ab0827612a2d401683767bc024008162110003f4806602145800cc0802ea5001eb080d80853c21000280800c0800233006bd8801006a698007208d7f030000248024085821d00006c80021613680004025a100018075f600006bbd574006025be940018080103f37f6ec8012,
  0x800a21289b6c805c76d6bc00a20974ec9000010807e080022d00b0fc8372061df0001601baa400129c75c0001435a27800042dc750002608042d3000a4c80300672dc001c0802db3000894808608004190800581003a61002a0801c3306dda480b208001910e3628807431ca0000040414180048054108012209e72c0022080279b000720805a2959ec001811a45c002a0e6fe800d2058bb4027623fef8026657a6cc000a093b28001e0f0e6400f208016f70354f8800c059000000c0802be70046b8802ecb4774001801be4c001206f82800320df1e4001c080009d080058101b60d0012696a38005c080185500104080120882da50000d4807c0800bf501b21c800c08008e90027548038080448f044e94801e08000a708001610245e100180803b7b000ad085ce01f1940332091cea5000010804008047870007b0801408005f311ed688006,
  0x80226700088c81b40804f9100099c818624009005c60803ba501171481f0080177b069414801a0800313033d10801c0804dcf004e18800e0805cbf00311c801e083c98b000080800c0805fb300ec7880280800869095148801a91303400581d35a4002007bc14000a08008a51267e0802aaad6cc00260786400040104f40002c1a47b800ca080082100533480140869d4000c041cb4000a08021c100a98080140800511015a8880780a780930000088094080281b02a6c0802a080305b01b72c806e0801a3500101080060801ec703c0448024080e045000ca481f20781a803640800b57009c908404043d08000c08002a5007f3080460802291002db4805461737c00360837a21000150801ebd7bfc00200800167080025105f0b5002208000fb0174f080143e03f8001c081c0fd00021080627462c40048080366d0033ac804e10c8400070080219702f6a080149cab88003008000891429188076,
  0x31cc000ae0807f150004cc80e805975402660813c7f0001a8800a080085d005ed48092a9b55000220800ae5166a1c801ea2aef00038080055d14bae080587c1f10001a0808a790004dc80780292f400ba08000fb268658809a080358f0012b48164082a61f00044c80e402d64c0034081ba870006cc802005c4c40010080854f0008048006080189b2732408026094cc400100e4d44007e13264800ea08c60df000084820c52193c02280d3844025208018d91885b88040080295d00aa588042023e5c003608025730ae978800206e4f4004e080006508000b310d9f900460868789000054804809f22b100000c801803f9b4005c0804a5d000adc805251bdc0002a080046929775c81027f39f80008080130d008b88801e0494bc00040801945001c7480bc52843400244df914002a189980001608006b901e84c803e03e458002e05c2ec002c,
  0x569e0800600802f7d0051188068080899b001d98800a660cfc03e40800c73274a3480b60b25a0003c06525800e4080042708fde0818a1df07c008c06349c00c6078fb800ba03a81c004c0812ac70019a4809e086ef650000e08048517e10009c6314d8005a06d89400180801ec5006314802e080511700ba18802a080011501682480240800b470ff54c800608000676d32308024080148d00bce8804ec19f2c00682c2f6c007e082aaed00080081062b299c02120d6e70003c87854802260800bb703d194815894ca9c003a08117f7000198805c10813002100814f5700013081004e2df0002c0860179000178804608011450034a480126ddaa8008c080fd0f0020308040080246b07a970803c0806d73008298808a9c4d04001e08001eb010c688038080127900db68800c2f0260004e080191500115c800a0800abd0673b08048352e6001d0,
  0x800115079e9880120b7b6c500000480420803a4b0027d0804608ac667000054802a080056500cb70801208006f7013b0c807e5ba7f0015008005d1cf6b10800802284000a217f174016c080202900687c80d2080ac5700018080360bec2c000e08020690011788048023e7800ba0bcc14010e080021d01b00883c409025ef000030800608000ef0ccccc8030080660100518480141a5fdc004004c47c003e03ecc00012080199700145c8028d8078c001a01a8a80018080057701e158800c080351d0024108004082e18025a080006b462d6483b406aba4002eb0205000064b14dc0018166b840032026690011e086965b00012c814a59376000680806a7b00da90803a0807a11008484801a04e9b80036078944001008000ef024c3c801808064a300066c807820d7d4006e090b200006150c8c00060801183014cc880120671140016,
  0x11418c001a0800851001ac8809c25f940003c130fd800463a5e1c0048080006505ee54807ecec970000c082b20b00007880ae828834011408a5b6900003c806e08040df001568802208011d105f40c80327a9690006423d8e8015c0994b001fa0825bc00960803a5100071083e2095373700002480f2080877f003bc88012080254f0282c4804208ed90b00002080520800295d5d6448050080353b01c8a4802a08001910202b8806c12e3f0001ec41b340004020ba40012092598003008015c52e0f6880024b85e400a002bcbc005c080295d0005cc80100858d4100021c80360805b7900a5608042080275f04cbe4801e32e560002c83bce801a2057bdc00ec08007b51e2074820808001612a201c820c6054bc0016080007f25e19880560876f5d00008c81f6080130d005c408012085742d0000b4803c0804e9103cb7c80267b8cf80052dda84c000e,
  0x443b280004071f10007a08015c5022264801c85bd74001402575c0066082308d0002f0801c02bf08006606f2dc00b016f06c00b20800dd54bfd38812208014bd00c944805e6b12b8013875fd0801b624261c0458080364d025054801244d538006408024fb0166b0803e02a8440046080b0cf0012a8800808004d51293f8800c08007f7518020805a080575f0042ec80400801b47000aec80fc0801319000c6c8012075390001e0801c8d029634800e1fcfb8003408019ab0201f080b0080366100d93080165f2704003808014590e72bc80540803637046d7480064da46000460801223007fec81102acc2c00cc05183c00126817b8045c0801cf9001280806007c1c00036080db1700056c801008006cd4479fc804e0823d4f000c48800c0800e21001980803003d3e000780622b0006c1c2d9800c8080f8dd0002a882c408001c1028340800a,
  0x8000611a364c807808005a74d127c80063b78700038049ac0000a08002e31336d48048548a3c006ecb20c00088100002913f890800e333c4c003a2cc220012239484c00400eb50c0050024164007659abd001e807490000342993b800204ae388016608012bf01b7d4805a08017630025988282080034700f87c80900bdbac0254723fa4005408061b50015c48006080037316682880280a5dc8002c0800427033f708004080029313afb8802a08487ed00035480682c8da400b408000df5c9c74802e080a7ab006fc0803238df14004c080011509e19c802602dec80070080039779786880500805a0d000c58809a080100f07b48c810203b04000c8080122900223080de080030103248c860a08010c1007da080020804f87000c2c802e02fa000020080024b072740801c2524f800243990c0003608061cd0147fc802008002570276dc804e,
  0x80a26b0053b4804c08bf14011a08009fd146b80845808017f500af3080280801a1705f880800208002a501249c801c044bd400840802ac500cec4802c6d6afc00460b7fa800b41f7b50036c080366b001d288018900b58006e08020e7001034800c08bc6c5000064801e08009890122c88036080199913bdb480120341380012081e38f00058c800a080033d55f410802c08015cd129908805e02738400360820dbf0007b080140801b4701b898801e08450d1000164800c075b7400ba08000d301a680803c01f1f800580412c8005608001c9052a8c800a08002d700b4a8804a07e424003608051250025d880a8080065509a8f882ca080004707cb1c807608005b302ce38803208010c108d04c808208836ab00006080621053ec003a080e34d0016c8802007b728001808119e1000908838a0800577011a1c8034ab14dc010208009d9003a98803008073c1005298800e08002570f8b6c806c09de799000014801c,
  0x80011b03dfc880c60800151017e44800e1f6550000403f2e800020803ec3003034803608027af0127b8804e3835ac002e0804cf1000ae080780800e5d0021f0802a08002510610bc80020963c8004e082882b00010480ac08028510009e480bc0807a1500067c808e1686300350094610002208007f7009804800e72095000b8080015102f0a080420801e2f04b75c80505e8f64039c088b7400e208002771c0e008036c7ef24004e080118327f588800c0806e03002e20803808aad000343adec800360801b91017b8c80140815c950022fc801e047b8800760802947000b4c8006025740005c08003ad018358804e0800281030a048150086341300020c815a08006fb02df78800c33f7800014080139d0069b88042084a24b0001c4801031b72c0032602650004e0808bff0008e480240be5c4001008008511662cc8026040700002e080010101434c802408647ab0000248008,
  0x8088ed001e9480b23641b8000808008714d5828803c08003a100c85080527046dc001a0802f0b06257880d601ac7c000808eb2a9000064803c0ecaf4004804445c00421c1b9000100801a03000db0803c0802ce301a1488164365e7000400806251021810809659fdb400440b016400c6080075709515084ea0803ad500b81480060803983001890800e9424e4002e8012880006080a46300102c80984033ac009608026dd000bb08154080017f6baf1882b8069b580074100006b0561b080060804087000b54800a08000df020c10c03c080c03b0025f880360c569400080807bf10094648028cddc04001201ef780020082568008a2f3c4400b20800a1f03a7708072080003d080018d114a15019a083e2f9000148803008002b305e71880040d94d0002c08089810019d8828208002a50771dc80723c74f000dc08005ada66ab88008080055d0249688138086d73900006882b0,
  0x4174ec00380807dbf00656c809c08131dd00085c80460829c1500025880625b0d6c003603995803ee080518901e3b483b60803e29001ab080700800f7f0bd150805a1e6324000e08014bd1865e080180800409004b7080640801885003438800c15801000da0844de90000d4809a08010c90014e8803e026eb4000a08003a1bb5978808a119dcc00320594a0003408000c1080013d03f1f900120800823481734801a08001f7024920801e08018a709ba348048080284901589c802a08a08730000408012080134f004dbc805e0802f410502e080080809ea100c1d080340807b010004c88068200d6800461f7a54000c12d5cc000c080052718f0848024080033b06e664800e07fc48021a504f9c0366216a380020085282500006880060806727000614802e08001b100ddd080120e819400de08006f10025b08132080022d08003f500bff501620ec0280014080147537f5e080760c1014000208291c70000d0805a,
  0x3c2ac002008017a500a2bc804608000490800089494761000e0a4e6c002423e3e4000a080bb9d0054d8802a1352ac004249dcd0002a0ba1440048029c7c0024279654002406303c00241aa4140084d0fcec004e080188f03f930803e06cc5c01740811fe3000364807e0e9ed00018456e20001e17b17400760807f15004608800c11646000780800281058410803008011a500183080240800551084d688014196120004001a46000a808013df000e10802c13e71800ee2cdaec0332080029500714882aa080481d00bc04803008012df14184c800e08003f14f3c1880a6b496b400e00800c11015c6480243248bc0054085e7b100014c801e0834105000770800a080a5fb003b7c80182f4aec012eccba500034036288004e51d3440008679c7c0010a1b0a4003c0f9ef400441dbe640010,
  0x77e360001e01f774001c6c0b4c008c023b7c0034080230302553c805a10000111fd418809e05585c01ce0805827024fa087da0843cb7000134801c0801bef000834801808007b51b1bb4801202dc60001a02c60c00480800b9900cf44802804068c001e08000bf035bb0803608080030127ec804402c3d40016080037704db50802408002e7013a8880140800a1f0c01c0803408015650839e8801e02766c0002b4b138001e08027ef0f2c6c80d6080cab5000d5080660801d3900a5b4808c080008b08002a119058d00ca06b2f8008c5045e000520807f3100027c802c0815cf1000e6c802e080d0e70001c8802401d100000803c850009c227128004c080de970010e0801451ef78002826e0f8002c08016eb00545080580800c25025020804294932c02ae0800d130815c084b608041090027ec8198134974003633d6e800820800829003f9c80080804a0f0087dc801c,
  0x49dae0003023710000040800be1229ff8800608939f50000248068045514002a08032c90005188022367d04014c080273702fbfc801e080576100749080160800dff10d2bc8020083d625000364803a0800e950bba70800c08001a5009798801408008c31364f0805a0803bb70035cc803a08000d303826880606cfa6800d40800ad914c80080340800061d6f698802619fe4c001c080134f0218c4801a08007cf23656080240812f97000de8807204dad4003a615240001208149e900378c8020518bfc004872eb3c009c08007e100d5d4814808003f11ea34483260800a39006938801c26e200010a0f15ec04429d94b80002081f7e10003d480726914800058034b90001208005ad0035ac8012080a207004248802008040bd01c04880700800cbb0425888002a9c6cc000a15cf900078081317b003060800e01d98c000488121400021311c80028080061f00d3f88044,
  0x8211b10001dc800c0803a150026748010d6d9f400020c9458000a08018b90d650c8048d4e68c0006085cd970001688078522588006601f6d4005c08021e900082c807c080040f15da9480320801d39003a5881082cf968002e080f12100519c80660991b000020801ca500246480ac08018d9024f6c80c6083d5d3000108822408001390470e0804e0316ac0042080321d0005c080a00e2f8000b4080005908001eb04b2e9048c08032b3000600808608109b700523c800a2c2ce0000c080d873002898801a0803ed704c61c8016023d78000817eb980048377ee8004e08000c74b0c448028b6a51c0048080146b0126548020080af430001c4807ca1fc94001a0800de7087ca08012190f7c00060800935003350801e0802b55007664803c080398301ad1c82e00ac59c0092052b98000c0812e4100070084fc6aab68005408803b900006080202fbd60005e2844e40002,
  0x8970dc005a8003d803ca0801dc5000f6c817608008330206188040025ab8009c0800e571c551080140266a80022080091d001d7c80c60800b2d0513d880080800a67003b48804806a018001e08035a100d37c805e30000034f680080ba08011a500ef4c811001d624010c7dbbe400367efe58000808008ad218ed8802a167e3c0042080092354a100802a080183701c6e4803c19d0bc004e08032d1012b38805a06df240034020dfc00d40801b41002e9480d008008210206c483620349d00160020670008c08000e35e9688801894467800248b9a20007608790c00022c57900016024a14003c08001190821ac802a080023900a1e88014080d24700101080720808b5d0090a4800608012534397e080220848223000264815023c0f4014698fb7000ee08006f196f864811c088e17d0000a4819808011e71bf79c832e0800b510a44f081d00807d8f0004308036,
  0x1cf074002a080425503efb8800e0964ac00a2080481d001f1880640dc5f00066080008b08002ab0a829500da822cb00046080004905265c80120800115020fa080140b10f0f00000880280851dc300010880146dec80002e080003b1089ccc186413f58017c0800757194da0805808010910247b0836e065c0c003435ba340008023104001e08007090308e0800a08028210a698c802604a680002e44e014009e0800e750064e88258110e28004c02c3a0003c5a12a800ba2dd4f4002608f157d000038803a0804409022ac4800e038cd80028100004fb31a38801808009f73a3a288096270f54000e060110001c0800407093eb88014022d30021c05c82801840800a85002190800e160834001c0e59d4001858dae4005a0800e270053b880a4080007fceb790803402a3780012760fec001403ea2c0004a0d04c005c,
  0x8001850134fc813608005b30262c880da2964ec00e294cc50001e0874da30000fc806c1e2eec003e08006790090a0822e08e011d00001c80a0138024006008007cfbca63c80140803f0d02d4cc800608163d900013080be081231f0000e4803c0801a1100f51c8042042d38010408518db00005080e808002f900630080440c25d800dc080079d04434080140801b7f01295881ec0800aed0040c080602f0c000052080007f080021d044bed015608001c110611080480807d3f000de080f6087da4f0000b480321ddad000301f7030006a03222c010809c1a4006e0805d170025f0814e1eb2ec00260805e2702906880480802615002618821402079000068219dc000e08011fb00f518805a084b3c00f008003b90065ec8126080046905cbb8805213304400300809b9500546c80c204d38000300801f9102bca080a208002bd3cf6d481980804879033acc805289d5e800127cef0c000c,
  0x80026901f64c800408117d10008dc803e01a5b8002808003b301678880b408558e50001e081260803d730277d4800e333e680034080146b000ff08104086f31300002880180d1ea8007808000b503cf5880f408019790066c0800e0c0b8d7000004826208e601500006081880a05727000010804c080023b00b658801e080074b00a80c802a4333080024081698d0028208032126e9c00600821f530000bc8060131564039c1077ac00363f8ae800100806073001bd880080c0db8004801b448009a080972b000a4480328b6700006a08345d100005480302a5fc40006a5c2400032080035f01b6148006196ab0004e08001f71cc19c8558080058f232abc802803465c001884ea8400120812e0b0002a0801a08006532bd78c802821defc0002081dd59000a288064080004708d810801e080064d34245c80325eff10009608260b90001cc80580adf4c0018080086900ebd48008,
  0x8036af00b14080bedb483c033608021a1000e8880f805e078001e071864001018bd9c0116082b1930000e08030080085975c380802a08031ed00c08c806a08000bf08003d101b859002a080010f19556480020800a7b00bb008052080e6ef000444807e0801433072060809008002932420408030080042d55ae20803e30202c001c08000fb03e64c800c0807f4b00dadc806e0802ba5021a28804e0e0ce4004e08001912fb7008210080016100e4a080485d593000e808022630154808192080016101b5c4806c080ff402d018fce402100802c23001554803e162ce8002a0b6ac4006a79a9a00030080038b0bf940800c0804e950129a8808a0abe7c002c0802eeb0026e4808a2f4298000c08008a50021b0807008000831222508026082437300031480a05ec70401a602868800301198a800e40810c19003f70800c08091f90009e8800c02de00009029f120003c346b080006,
  0xaeffd800f0031c6800442d4c7000ac0800a97003138801402d7d0002208006cd0fe73c80060806ca9019140809808016c30096708154080089b008418830c0801c45007d708002082bf6700029c804208000ad08002dd035a99008e1f46dc01320803dbb03c408811408001912602208014080215f1577d8807817a8c8004609a514500000c80560234b0004e07036c004c080a5f700600c80080825073000164801c0800257010374801431e14c0078023e9c000a165378009810001370253a8803a080009d1141bc815812941c020208008f9011bb081c8080263b014ac08014082a1e7000088803c08002f59fd7e0802408038cf000ed880460807f3900911480bc19aa5c00ba4cf12000f401e19801923403140008061324000a08018a70076b080180804357005b80801a0e0dac009608048ef004d608072024ab4000c5655dc00420808f2d000320802207cecc000e,
  0x240ec00d60800b1b2ed4008468cd497000ea080035900786c8044080472f00205c80280825ce1000abc80140800821017dac802e080160f060000803208003c700509c8042080a10f0007e8803aa34dfc00621b38200012103244001e08108d9001d8080360fbf9c001009a80c001e048528003802d0b8015a0801bd10365c4804a12b3000004096bd7b000018802008002e3007b98802a180000b3482148006081434b000128800c307b4000540b3c67f000008813e20a6c40010080bd9b00204c80661021b000a20802f4100d83c802a0806989005b3882cc080051b0f190083dc0800fbb004ed880d41a8ba00066b2b2d4000a0addc000202c5b80001008051f500d020802c0bf0a800040802d6500f600800e0800509af787c8034080179f01758c801aacb63800520800fd9004a948012080052900528080440800a6100621880ea65efe401e69ef9780070,
  0x8004a9007314800808058c102701480b408003590331c4807e08018d10542b080762717ac01740625bc00060404700048080076d01038080c808050d50003d080780803419061100803005c120002a1906b4000c18a354008a080179b02c260800c0803299064268802201b384001a08031390012d080120804e1d0007b4803a0801367000d98842c07806001740218b80002ccabd400122421b000be0800067249e4c801e081ceb50001688014081c2310012708022096ef40056080edfb0001408052033864006e080268f006c40801208013d905d50c80166d0e30006208149a700071c806608000e343a560800c080a1050020d880288d9d38001a03850400360802afb004e68801208007eb1de664806610d00800d04dcec8006208033c10430e48012219220003c08072cb000fe8803c330d7000180800c890f7ac081603e220001e00800d8d030cc0804a,
  0x8007b5003e808022034f2c005425d964000208116f50002308012dd304400f60891507000080814e0801b370016d480180800d1f54765c808a32f820000e3355fc007c4104b401be723d900012c6ed2c001c08030a900201c80081f13cc000ca887340166080cfa9000e40807a0800cfb003b9c823a09ad08026e0827c400a8080005904a4fc801206fa38000c22d85000184281c000e40583f800f0080044500ad88806258555c0022080555b00a47080140808f3f009cf8805a01f46c00123a5b5000527ad81c006069d5fc000209e978003a08000c508001f7019f1500260873b83000088802409161c500002080fa0801c55009d8c8024080391d0005dc804a0810349001ab0809c088dc1300002882b606995401f208007792f1438808a085c5f900003c80fc16068c00022704880024087730002a0aeab4001c,
  0x9e55c00072080038b0682bc81160808da7004a30801608024af002424802c08037f300127c8082080016108005ad00bf594270113838018cb057d0023432bde800e402d78001fe6edbc40002024c80003013bfa00030080119b00a1c08016084af9f00003c800208004cf099010801e080aee900595c800c16ff0c00600803167028fdc800a242b38006c08103ed003f30812e08f57e5000014800a08000971a2020801462a77800a80cc3b8009c0862cbf0000708148080958100e0a0814cc8e5c800601e33b800760800b11010bcc800608002833711f08036083589d0001d4802c0800dbd006ea48012068b780054080003d058000804008013bb029280802008002230e2f408154084d0cf000078812c08007270e31c080260800c5f04fea480f6080582d004c588076080e0b7000dbc835a080063d006978806608008e90230c4807a08004eb22e0f880724eb3ec005a0ccc100022097f7cb00000c8026,
  0x9cb88d00001480ca0800c95001548805c08000fb15730080960802f75000574805eb6035800380864225000248802408021950037a080340809d61001d588012c2649c0030080009d0557dc802a25c1a0002a4238f400140800eb9007b9480a80804e37000f64805e0595f8000608096a10022ec828a0816da700246880301cbe68004008009d900673880084c3f88001609f9cc003e08003cbdcb6e086e808017cb0272708006154e5400380800b4706de4c805408006cd030e8c800a08003a900ba788020020648000c08002690f5380800cb3dcf8003a62724c0002080094d01705080100b6c10008c08000b3074b58803008010f30017088010021018003616277400d4081dbf30018c4801e02ca38000408007e102d2a0800648ffe4003c080159100bff48020a68314003a0c0eb8000e080236b002adc8018022cac002e0800fa302280080500802159041c208010,
  0x8059f30021bc800a0808af5000480800c080016f01096880ae080e7df004e24802a0205f8002a08048a1016af480560a85a80022338ebc000610327800420800a63020b74804a859430002e08002870059f4804a090d9590000208226089bd190000fc802007699400360803c170067b8809c1fc43000f001ad1005160be60c00609ff4e400284ba76400420802c35001ad0807808003e500936080300835ff30000c0801208002dd007d64803c01fc5c00180800517010ecc8054080044503f9fc8074082066300061c806057d30c00460af0c800480800c31271d888020289b6800120961fc00d0026fac008a08000e508002a50484b10056086708d00004c80543aace4002e8ccc40006c02cb08007408024f709cc8081bc3b960801b00800bf50336988130081dd77000228835c08004251c5410802e096b94000e08008ef4fcb98801607e4140050,
  0x53964001e32a88800269937ac017a0801ebb048e388016080637d014eec8072ce79d8001a080d1570004c481fe01f10800960a0a17b00001480720800053080008b1fb60900a003391800060800455340d64802a2f575800d408000ad0216a08022111bf4000c08008bf01a70c8030080296f028e54800693ad88003c08002e747556080180821eab001050802a28eaec003608130eb0035d08006080064100279c80b60edae8028808000c10af438801c11a4b00006087bddf00008480541d7684007408002c500f274800454950400544502c40038080327700efcc8016a3e64800b6108acc05560800ddb001290800e07ab24001008000ef08006bb01c86d001806d9bc0056c6dda8004820b6d8000408020ff00f9c08030080074502b9208030950100000c08000df10dd788042080141b0c605480023db760000402173800240802f83007e90803e,
  0x4b7040024199424010e080933b010898816e40064c00400d96a400360800107080013916407100120800281376dc4801408001e702948c806c0828e05000254801664faa0004a26f2f40022081f04b0014e880240e2140006c08070750005b8800667e78c002a080026502122880980803d1b0034b880ba73a614001e089017f000098824a540c0c01d61eef9800040469e000a4368668003a1837ec002a03957000301000011080002b323bb1010e0800e2101d40c83ec035c2c00960805dc70003b0801c0833c9500010880240890c610000308078394aa000063ad37c0008106f84003019ba7c001c01b3cc005008008c3001c94800c161da400180800251080039701333d004203d540000457c408012c01d520006e14245c02041d29dc013808126190008548060081972f00142c802808005bf0b841c80aa42b188009a,
  0x4a20c00840677ec00040a9be4008c0804f07001d6c80600801c190b9a7482203f3ccc012208072d90198b8802e2a59c40008080029305f8b4801e0802ce1000650801c0800f4f002c888050080b173003bd881420800b111616ac80380800f5300130c83d805d59c017ea3417800241558b000540802b3d00fd38804e0c5e740062080062f003688803008041bd0353f880160817beb0003fc8020081f7cb000274801c76b3e4001808024c500089480600e72ac0002a64ef0005a08011ab072ddc817802f16c0056080010f01028080a0742ec0006c080c9df000558800c08001750c0ed0801a0803bd7003fd4804608003f10294f0805408946630000188062080041b080062b005325000c0800b9300997480040879b4002a080028300ed30806e080743f00044c80e4084f3cd00013c8016080058f0041a081b0080008b14d180809e080035b16a04484f6a373e8002a087f0c000208001b1058d008012,
  0x808c8f00027080c60800e3516eb7c803e080050301ef3880940215400026080006d10afa4805208032990025508084080081518cdc880f80800c77118888800601cdbc01a8080009708000bf668635002a0908b80018084b815000138803808024cb07f1f88004080e837000180801418a11800048580f0006683f9f400080800ae5047204807e29eef8004812b4980018082845900006881a4084f5002269cbc9400a85adc2c003e08038e1001648821a0817aef002b2c801e08054f7019ab8802a080189b001adc804e080d81100049880c008001cd0ecf88806c080800f011a60817475d1e80042087c6c001408068d100a21c804e6ca2d000640817a37002538808c17e6f0000c08006fb3b1b68801e08075d1003ebc801caa7f0c00f20803f41000820801e08005cb60110c803a08568030000308114080d5770084d88024080629501b3008072080015103216c8092080010108dab8802808023530b8f388002,
  0x802e07013eb4801a08001a501cf88801c08002f9089e5080420486cc007a0f7fa8004e082097b0007fc840808074e7001d7480221e08b803ba08204e90006b4800603cdf8001205e50c00020a53e0002e080203304a40c8078081669f0001a480b48eaf94000c0813fcd00033c802008073e70045ac80a080de1c00181eb55c00900800eef00b73c8024080037700732c80560803023009eb08060901370000a08e582300003c8018083ad9b00006c8014080274d000df48054080207701300c801646f050000e0805597000644804e081aac5001e68803c0800a31456620800673bc8c000a1e5880002408002a102c4188170a6f8f8001e08043e700424c80240553240028082f54f0002048002188a80001e42ec6c0054c0857c002808003e501062c80143c07040046080085d0734e8800609c8c40062080398b024d4881ec08008bf01577082e60818197000594811a,
  0x804a8100085480240761b400c0083c8d50005b480d6080404300e2b0801408002397235c882fe12986400d49dff34004c0ed1440074025534005408002bd831e9c809c086292d000034804e08000df0280a8802e0498240002080c1150002a880400800095080031d03dae9002408003d1109c80803c080035f81f1c880440800e8f01118080f60eadf400040800313009c84805a0848e80078080014b26d6d8813a446bcc01ba0800b11015000808c0805f6500279880060f0424001608000c5080016103d47100f808023030948408076080019101cf8c82640825e4300012c80620802185000b48827a08003c7003f24809608006ad0048188012255bac002a06fc90004404f3a8000a08121e100021c800237699000dec0f48400d208002870385d08040080098f001c50801a1c8e5c00040800107080013d017455016a08005fb7bfb60810808008f93ad230805402f3a8002408039eb00cfe0801202ccbc0010,
  0x8078dd0004f883381050980010076f38008c0cce00002e19c7dc001267f38000020800b1b0077cc804608041ef0127b080b409c35eb000018802408000d31a43c080321b9824005808001a5039edc80a20cbd180002551adc004608003cb008748800c08009550240c0800621357c003208001f300cad0801c0808e69006ca880540800f2502ac90801408004eb005f3880c42f5d40002a08001070b9a3c8066080366b00426080ba01a73c00020800f530287f88004080181d002160802c0824d610001d8800a080066502b6a48066080da59001158805c08006a10f30d0810208001e70116d4828004e3cc00fe108b9000a60802ff502081480840805683000774800849258c000a0800c1100b83880144abaf000168231dc009c0801c4b02496c80fc08059b100af14820004848400760861add000168800c080100f001e908006459684007289cf400050057aa0001e,
  0x81a9ed000a8c83f208018e5153448801208138b300043c800c0803b8904354480660d3ba000760801ecb00864c802c08006bb002584801008004c10800755003535000e01a120001cda5e7800240801a03048ba080060803121045e64801e027dc800241f6170009816fae0011834287003360806e030009cc809e08123df001fe88010083f2e3000048802c1b77f0004608011ef00492c801a6411b0007808006f100da6080340224e802340f58b0011401e52800025157740042491b6000420f11a4001e170d20002e088a0f100003c800e0804be9003ab8805408002e3087ac080a208410c004e080755f0074208036080cfef0001b48034111d4400684a494c00a2080063d00d40881420829c450009b480f2040eb002b852d1e000220a049400301a799c001208018d70065b880c808030c70012e8803a23eb9c003208008dd1534108064,
  0x800bb900156080380a0750001808d8dff000040803c0805e9f0009f8803cc883f000b49e9df80018080020983c068818408023b1027e708018080170904b30080060800c61073dac800e0ba2d80004b0985000024697a4002205ec0800d20802821000bdc82ea0802f09000af081d83adfa00024cba4c8004208041ab0027b4800e0800191010aa8800a01b92400321b6800003408004e11c63f880a40800dab0ca3d0802e08fdcc0134150e54034c0807b9b00054c803202461000100804b6d0432f0802c3e77580046061464000201bce80028425c28001801e498000c01fb30003e080931f00be1c806c080195b0027c48076028a7000b6093b45d000014814408025430009dc834c1a484c003ebbf28800340800455004a408032c9aed4005202b3f80014340bb000880803143040b00804e080357100063c800c,
  0x2f97801840800f29026ac081760800b1101720c80946a3b54001e076d1000562ddf04001608017cb00f25880120397a4000e01a2d8001c080abfb0005a08062d10e24000cc54874002a0881ae10000708172087eed1000024850c083af670003ec802204395000d401e0c8002204b41400141c921400128504c8001c0801a111bbac0803002a5a002900574c0002e080016f0f945c801e0800a57055cf8802608005c90079648024080c99d000e6c800a08000e90800175025b0100720be7640068607094003a100003d4501c8800808001512b3138801612f00c0012043458003e080815f00328c8040d684bc001a96557801080800a31002b8880c60309d4002a019f48063c29f0e00034032388003c583200001e08007cd03b16c804e0800599081b28803c081190500339080440582b80004080013d0800199048d210060,
  0x802eeb009648801e08004d5006bc4806608245dd000090801a08010af0036c48040080052f02886c81d0084dcf900032c805a08001b10112b8805a40a97401f816b57402820656e001500a7bc0013e5b4d94000a0823efd000450801e0829daf00072c800c0800e6b02d1a4802c08fcd79000034804602a4f800140db55000220802e37000c84804256eea80030080014b08005170121c900080800e7d0066088058097de80042118c1400060806c6500499880c0080035b05c3e88026080051100314c800468d1bc01aa0800053040bf080a40800b99013c4880101ea1b8000208029c300db94800a21c630000c0222a8001e08207bb00009c8024055884001808006cd1110e480440800c89002f848052020898010e080092532adec80d83fab24010808002e36053f4827e9f7a60002a0800e3b0175cc809c08004eb0e0c2c80120804d2900047080be0802ed300ce1c810430bee40072,
  0x81a82b000258800e0803d7b00353c8064080010708003df015bdd008a0805b4b0009f0801443a678000a0271ec003802cad4001605c7d8003c080011b03f840808c0805855000398800c0d913000240807bf10027f8802408005a700d00080b2080038b080044500b815003c760cec0062081aff50000a0807208000a3047894806016aa440186b0fd1001da0937540150043a4401da080db2500015882a601de64009605ecd0003408102590005b88042033054000e05db680022080056506042c801a080e35f0001f0800a0808dc500e964804e080002f39960080123713c400b438fff4003c01a07c00120236e8002a02f9040048083354100009c83d20805f350095108090180a5000380800d79485bc080482730100060596990002806d260001408005f3002d98801611d99c0072080017b01a9e8802c03bc500066ceeab40016,
  0x1632c00012282a2c00060938a5b000030803208016a9000f1c8028080d4e300066c801a0762680054286d00001008006dfcca7a080780806d61015ff0801402beb80006080457d02015c80162182b000b00849f8d0001d081f0034f500488080062b00a54080120829f71000b6c801c080048b046bcc80506bffe4000460164400060800a7f08007080080802b6d000c20800a366bc4006e021470032e022194002a0802527003a8080249be1280032119a2c00ae080178d08d3f88022081937b0022d4800c0384b40002083357b000098802a0802c9f000ebc80d60869139000198802a12e5440012143e2000560801f49000e2c806008017d5003bec80480800653a0621c801c05df0c00200880bf300004483dc08081af00021c800e734698010c081dc5f000e40803836a1b0002e080023914e404800811864c00163d837800f678fce403a2,
  0x2e1d24001805817c001208019c7037488803e0805297014f0c83e4082d1490008b4804211eeb000286bc160005a23333400425d3888002c303470002e080003b07092c80d205db10003c082bf6d00007880d208000c708001330b74bd003c08186e50001a4802a38a528001204b384005473eb3400aa9ccf6800a010c2a800c20800cb900d6e4802466006400220802c09018e2880064adbc40042080120d00d098804acc2e940040080565d0004a4805a080c7730019e0803cd979880014044f0000ba054224005e080055d00d1d0800c080039709913880a402f330003601acb400c0080004908000978e0b5d005e0805383002988817c01abf0033c0804bbb03b60880ee03f0fc0018028e6c000639d8c0009608044d70254f48032023b9001fe080481302c09c8220078e1c003008914ed00002480264e32980004,
  0x80102100582c80920c5d38002808002f9006af8800c08000953d64408014032168000c06968000520802a73052b548036178a70003e080010f04ca2c80fa08006071af400800206a91c013602019000240802519007038800c08005cb37497080020800503004264803c22521400420804d1b0004d08006cc897403f041996c0034080137b002e8c82f61c7f900060083930002e0d7f9400420801d530022b0808a557e44009605a39000aa080fe090003bc80220802659001128804802fc2800b408002d706e88080060802ba90020948026120cf80024080195b000b60802e0800d87031164801e0803761004c68804a0b8004003a0800185081cc08024051438002a08005950070bc80123e9e800018082243f000b108014193a38004608003c703bb5c80060bbb3000ce763a240150080041b27536c813e08006df02bee8803c080008901b2e0800a,
  0x801b830fd5ac8058bc9cac003603df80004808029d50007b08008080348b0232a08028080048110f53080a208002c501da84818c053a84003c63c05403900c555c01ce080910300360080c20a4384006008001cd010b7c804c01aff4002a08026350d281080140cb7b8002e01ee7c000227eea800a20801297062c2c801e4144280012da09bc003a01bff0002c074bb8004e267e24011a0800185080022d00cc69005808004cf018ee8800e080326303137c80240801421078014801c086a0d50000fc80380800cf7004f8480dc0801f4b05bd9480380801d9900fe9c808208009a39679e080621dc1a4009c03ff44001e0806c5f005d8880be2c84640014080c6eb00732486ea1144d0000408019ab0cdc6880140834f4500044080180801dc506cfb0803a1070ac001e0803e77001c2080120816375000bac80f2081b14b000118803a2ee8c400c0078f3c000c,
  0xa1ad0006608002390aa71c808208030b9001fe0807a089dae1000034823254793801aa080038b00524483f6439698001eb5bec4000e0303b0000a080047fb1daf480e64832f0013208000710800115036035001038000037427dc800c08034190005ac80320552b0004c21c858006e082f0230000bc80a208027c104fbc880040809cbf0003f080380e2ae0007008001e708002230757810014080017504feb88006553c940118080102b28932c801e08004bd00a560800209ee3e100001480120801d09003e988018979048008ad8232c00580800985a826dc81284d2ab4068e1427b800140800665005ed0801e08002e7049184803a080001d08003f50a0c8100540802531000f18804201a694002008019c70063a480421b5ab0009008beb0000601ce04004c175b84002c081c03d00016c810e0803307060578802a0812761000104805e08001d308002bd0148c9003c03963000180800095080017b1603e10002,
  0x4e96000056101ef400160808e8d001728803e08008c30042dc801803c4f40010c81e7c002c02503400360802e9d00c20880880f64f800060800065027b04804a0821d850005488040080009508003290b0689003c084fb43000030808a08001010175d4823c0801e25006b14802a0800823239ed0800655544c00160ddda800bc08007570f74e080e80843717000150801a080110b0fdf248004448b54005018fae40030080215f02da3c803a0802ff5033ba0808408194800fe080582b0012ec802e253c8000440ab53801f608216b90004ec838c139f9c01ba080014b00f780813a034dfc00c606e0800088af5db0002403fc18004e01bd7400441b2b64002208005c9036fc0801a0800aa9034bd4804801cbbc00a60800611005d30801410000ad08945880840800313015680800c0c73880010080f5030001388060083e5eb000048801e04bb4c000e,
  0x802897019f7880be080062b67fb9c800208025cd002428801c08005a700b04080120362c4000e0596800012072b3c001c080156b09c9cc801a08011d7001670801003b01000440801e3d05af8880a602d6b4001a01b698002208004e11670948006085a54d000168805403bfd0001408001bb1141888036080244106332c8004034254007e0800443006cd8808402337000bc0a0791d00000880dc080002908000b50bd001010a061d4405e00a089c005a4100e800208650d8001817bfe8001c08010870123f080447f70380034269a60008a0800bcb011904800825a9b400222eac280026a233ac007008010390ef82c805a0803f3b03f5588006348c3c006808006ad0548748070abbebc002608005cb040c708048083f263000200819608004a9011b5c8018046b6c00aa40729000421e484400f408004c70780cc862c0fc55c0046,
  0x8034690570b4802a0f4608007e08011630017ac817c080d577000b5480dc08007cd001cd480441397d4000651a828002e03492c002008072e30007c4803a1f08d800262e292c01804ffd5400e8027fb4000608007c30050a08008080011b07ff90800619203400220261c000f608070c70193a483f6080064d01030880fe286d140010080006108001e7045955002a080771b004b7880440809113002cf080160804c2d0005dc801208002d7007fe0804a04e014002e330030012808018e500caa0804c026e08008008002570217b8800603037400f60800e8f0d0390801e080340f00475480700800e59014bec80082ac8e4000a0801b9d05cdf0804e080011b29805c80b40818bef001f5c835c0a5acc000c08ccf31000014800408006fb0109d48030657a8c00120804dc902d69080c208004630056148100cae9b403c2069428001e0806c650096bc80700e8b6c010a,
  0xd1e2800521ebe1400b40ee23c006e0d1650001e080045d654f1480820800eb9002fd080622651b400ba1043c801f0080868001e01d394005a080006d08001510517990032080052900ab2c8004080098f04e7ec800808ea14300004c80d80861fff0000ac80229ec088000832d7280076074db4003c080067f011b2c804a080175d0dafb080ca0800e2f031fbc82c6082a2630000d080220800373010e84802a3119880014026a7002ca17830c03d00800b6f00b2d480680408ac004608026290751e08036131d3c000c0301ec0020080276b02460480421ef8f8002a81a40c000a080c1c30004b080126bf70c00180b586c000808005d10a1e3c80123daca8001e45728c001608001af0f4b0080305e086000f20d1b6401c022811401760837c070002508094080005903dc98804411bae0004609c5fbf00000c8054,
  0x691f4005e080012501cbf0800608388bb0000b4801e0802b4f04ada8800220bf1c00d008002cf01433480660805d470007988002053eac002eb3d828003c07d820007a0208cc000a080130d03259880660809f05001fec800e062b300040080244309b6708168080a0330002a08390064b00002402fb9800020802a55005d6480460815c730003a881ce080011926fe5c83120800097032a7880440800445005de0801e203f84001834fafc00120243b00034056898003e47d154005e080082700e6708048080139d243f60801408059f30003e88036080001f076eac802208005bf0677e8802408025810daa00806e08170bf00212c80540800c6d01daa4801e077840004c09dc68000e0804d9b00052c80ae595070003a080335f00bbbc84ee08010210017e0800c080768501016880220d7124002c02fc0c004c0303240002080008305dd9080280731400044,
  0x8023630deacc8010083284500014480b40872de50000248018266454017a6ee8a8033e1aaa5401720fdea800bc5538b0002440ede8005e080215f009564804208004430054488036bcb584007a081b0d7001a688094081c28f0000c080b6080191b000adc809a08000b508003cb0382e10026080876b00124481020c3410001608027c5001014803e0ab328000a9e91e4003608039290098e8800e08050fb01957480288ca51c00801836d400d2114ec8005e0801387003dd480141d4ea400d609b352100001880240800047047340801806633000382d4ea0035a2061dc01b60f488002c408a3f5d0000e88022084fda70000848006166578007e0804b4900372c8014080d06f00019c80a634a4180012084a54b00014480ec095d6ed00002c803a0800eef37a5688024aac88000b0080066507f1e08042124b3400360805a0d005710803008309370001d08012,
  0x80775f0048e881600ff7080078080872f0009d881b02319a8042606c144009608019cf102c30801a03de8c001e040e2000b43dbe18002a080ad8100a6ac80466fe058000c08000fbb39a00805408003fd0b10788020289ee800120800427033fd4805454e1d4000a08017bf04e978805c080028d041d80805408056750060e8800605d5540042060838001e1586140028080413f02978480260819e7700013080360805873000aac813608002bd5adf08804e08196ab000e4c809e1c1e40002e08107b700063c860231462000a2080033d0419fc8108aa978c00100813bd1000aec801a0800be9001388800a08026590025bc800e04cd98008208015410688a48060d8e94c00a808032a7001c74806e2dbe58001808020ed000cb8800a08000efb1c4bc800c0800281113d3c802418eb74000208009eb00961080840418880046037e54003c2910540008,
  0x4a920000c080c15b000d1880120800eb70014b480460869dfd0001688044d44ad001e4080561501d2c881fa0c16fc007e080223902dc9880a8080154105e5988052080036d00adc481044169cc00880447b4000202a8a8001c08097f7005af08002cd926400b408002f902d784800c1e820400400808d85002d54807e08021fb0012f080ba023604008008001a503ad2480163f1470002a21648c006230086800ca08e98c0012080035b0131a08108080009d092b5081bc147c180308080a59d00477881a40af7c00166259e240002081693f0007108054522328002a0802da101ea3c800c0800f0d47612c803a08000c1080010f337459000c0cf9f0008c08007bb00b2b8802e08042cb00450c800208059ed000988805e01ba74002c8b544c004608002a108003fb005e09007a790cac002808ae1c002a08009551a38e0806e080099b4f15fc80a032c58c0056,
  0xf80100020082b549000070800a19df0400802e93e400840805c1d005e5480a00825127000edc8042080028314dcf0806c0805db90027a8800c080033709e520803e080430f0003948034080139d018834807e16968003e05c66c000300b6260007c108078022409ed2001ce080ba61002efc8076045288000610043e700216c801e0802b3f0675f080200803367062b10801e080438d006d9c80120803ebd00fbf0800a09ce00500000c800e0819b3d000880807608006ad428cf4800808008410b9c5c8040088c1170000848060080ed590003cc80320464e0008e204b1c002a08007db012f30801a7d3bdc0144080dae90014e482bc8a3e94015008012fd00617480ec060a34006008006df01488480040800455008e1480720880dbb0000488032181b9400100498b40030168d4400b004078c00780802b33022c6c8040080111504ebac81ec305e5c004e08013430128708008,
  0x61a38001e0801c1315eb6c80480806f1f0016f4806c1bf77c00828e9500004e10ab440020055f4c00c60800779006ba8804e0800199017044802e079ce0006e0802a9d031384807c6abe94003e080049d43fa30808407031800061be864002402012c001008022a300819c808c080015d01214c801c08008e973d844807e75a3f800900801dd70008b880360814a01001dac80080f33f4001203f50800421702ac00040bc9c4000e0a01200006ad8ebc0018080e2d900013c8028b2ca7c011608697c300020880461288ec0104080305b0028b48306080008b586708842008e5cf3000028801c08000650800071039f9100186d7e2000560800a1f0109048018775ce400940805cd1004c2c8068080010f080013705c2e50004080247d02490c80060801c4b099678801208063eb00069c8014499e94007805b3cc001e08021c70022c0801c08000a308000bf0b7c79000c,
  0x9b03580078080013908001750790f9007e19866c001e0802e5b02fd30802a083b7fd0004ec80e6090f1000de08086e90007b4834e080556f001718827c05fa80002e0688bc000c0800e17201aec801a0800af3042538802e4b9bac00060800e6b001ef080480a6da00012203b2c0018021b1c003008032f300069c802a091968003c0807d8f000420803c12c9a800180246d8001eaf266c0024041e8c00360800e350a726880540802303025fe0800c0f0d38004408001c900a4808058068f10000e08020270030ec804e080188f003248801cc0e22001080800d5500411080b008002c50a2850808a08005ad0dee4480780555ac0172080136d1d7eb8800206ad9c001632038800305639e80014777950032e081cb07000504830022cb0c006602716800380cec98000a0b8d9400080805cc900ca84801608024cb00ead88020,
  0x80fd2b0002d080aa0202c40012080c019000c38805468a8b0000c08018370f9ef8802201e24c00840809c4d004e0c80cc082353d000084809208082b10005508054536b1800224d7b9400560809f7d001078807e08005574d2fc480220805afd004ed8809c080048b0283208188080af270027d082583ded600334083be49000678803808002a1080035b007e09000c05ccb000160800de5011d54801e1ad6480002293d7c004602602800cc06de60014408004c703cb2880c808069290191c8808a080069d2a66ec80340604ec0080c9fbe4001e5d74b0001808008c3704da0802ec5306400500804e8b0006f48096080ac9d0094e8800c08124b1002ce080240801a0316a16880a608057ef00620480384f58bc005e082752f0008a080e48dedd800380806989000f58820208813af00015c800608006cd038a788056080067f0df0cc80045edab4007a080020b008e3080a80a0ba00004,
  0x4aba8c00160800047080009d8a0f01000608036070255b480360804207000fd88024080017b175740804801b7b000180851e9f00018080320801835078844801809bc3bf00001c8022043f380078a45f68008436da100006080020922e69c811a0802ea50210f0803008033d30004b0803208001330916f4822608040f901f0e081940c46e800f00813613000b788040052998001e080a03900078c800e47ae80004c7dfad800360510e40048721dc4007403747400300823cab00039480040801229001fec806636435000fe0800c0b08dfc482ac01d1ec00120a27d8001e7e6f1c001c08215ad00057c801e673ae800cc080181d05f850801a08b388d000034802e0685800030060060014a21558c05a2474698000408070ff00fcc0801a08891c700004480185897cc0064080033d33ed5480fc0260ac003c08024bb0373d4805408006bb3a8cb48006,
  0x800f4300d3b4834808000fb20644c8246082d79f0000b88040080139d08bae88042080f54700579c800e098d68000a1f7cac002a53df90006c0802e03010fc8804a08001e7080028300f01d013c08023d500537c80060801e0111d36080420512340008038ec400460802fdd0063c0802001a680000a0c356400443c5df4007808070ed0005bc803408007d34fb0b48008020674004c08c510d00002480b00800b4701255c805e17fec801b601c74c003e256b20000413f9f800ba080bbed0045cc80566b1958017456729002bc099738000c2a66c0002c35f96800041c1ee0003e07aedc008802d0b4008c13aca4008a0891d770000b880a006cb58002c0801d0900c37080e2be9a1c00e60800503003d0082fa08c10400340800151080058f017f95003c16e42c00065dc42000064a721c00720802a6b02a0f08002,
  0x120b2806900801bd7011a18803036dab8003c0803925047700802008000df0ee4c0802e0801fd3019adc80a40800d1300a3948028ae70ec00560800d550e7c20800408013d900fe588014026c90004e080032b00babc803c061aa4001c08024050735b4801e0832731000078800e02513c001e0803bd10006108054765788002a890e5400c6150ef8000601c3e400945b3764000c281b8c00ce01ee60002a08001c106622c8060080fb4700023c801e038a1001240820293000078831e08000f1020e4480322f5e28002410daa00046219924000608021490007f880180800b2d04b0a88036080065300381c801a08001fd08002330783f9007e0805e9f0063748124081c231000084808009f2b5d00001480483567c400ca03fe1000140d127801a415c4a00076080061f015a5c800c08007bb0054e480180801381000fe4802c082c3cf00047c80762399e8007a,
  0x80128f00703c805e137238006e1e476c00883df8e40012af17a800205246c8003020c51800060a60e4005206763800680800c91959738802808005150506e880e003b7c8031213ac24001808038ff0021148672075d70000a73b714000c05c79c005c059ecc00240ac82c002212450000120803dc9010cd4800e082e177000a4080280859671000150801e09b27a300000c80ce0801ab9000b18801c08089090008a0800c08014e7001518802601f574002a100003d1804e8800a5645dc000c08001e7bfbe8480d41e9f94005e0800dab0fd938801a1ce25c000608033ad06d4488034076770002a097ad2d00000c803c812514001e09d128008a080217d006d5c800c44b5cc0044080050b008f6c810c0594fc00540f4d7c006c08003df3cc9e4802a0800b572aa6c8801eaf6c440132080474b0005288018,
  0x80028701b0b08042080235300ac3c80181704ec0006028bb0008a607d84001c159f3c002c18c3f40058147d7400a80221dc027e2c8c30011201ab140096080a6cf000540824217cb7c001827c2540018080864d00b53480ae080004708008cb039281008e0800779009c6c80320800359042b00809c0800df302aff881ec080cbd7000130803401c308003617d06c00240ad084500000c801408083d500333480420803dcf050578800a024a2c0018081117900060c801e08002592693e881980801741001668801a9fc94403fc0801aad035bf48048080017f08004fd020a45002a0243e80076080094d18888c80660800b030399f080061c13f400b4080999100024c801e4c80000066295a7c003c0832cf90000b480020b0a3800101ad108001a0f553400d008017e1010d9480240802afb0506dc800c0804c0f00a62c8012338dc000ba080041b48e94c8014,
  0x31db1800180f7d080042080144d017fe4801e0acc780028081cbc70002e8801a7961fc000a3b14b000f0100002530d3b080301247d002c6080ec210028cc85a40a65e4004e080028100ea60806c08002830551e8807e08056170018b480240800b9b001f2c801e081390d000708804a080074b55bfc4801c1a12dc0020811724004e1a276000763f1ac4004a08001c1acb6a08054ce9df8000c8931e0000408c928000e10220c00dc17ffc4004a0800dab75f3b081b40804f0700382880723cd884000808021c700580c8028bb4874014408052e501583484ce165060008608080ab00070480161250e800200827b950001d880788d58580012080432504d40480042be7bc000e020ef0002a08005b3003d5480342c247c00b4080227500636c81149511740066c487680030148518000e08036bb003ae480f6,
  0x80386f000e04801e081ca0b000150801408005cf6963588034080015d24e64080de080031d00fda4804208002f9004e00811a084b5c900021c80de1625d0056c0800b570670e8805222472400e40803d1b00468c803c0b5194007a080024b0193608088080046900a470800e080238f12d3fc804207f4f000c0804670001243ac44005452958c004c08073ab0003b4804a02e138002a44066c004208002a5103a60801c0889be50000488002080123109a0c4802a080969d006c10803408000ad08001b10564d9000808011d11fa03880108b5ca8002424ac50003808007cd007a80809a053f0400d8080161b04acf48342080094d218718802c080014b0212c080540a14b800e208004630af41c8002084cb6b00005080220802b550015b480ba080110b222d388192d1730c003e080024100cb6880be2f00dc002c6ca5bc001e082b0c9000158807c08073c10003f0801a03c7cc0066826e5000cc,
  0x80006d37cd2887e8080ceed0038c8801227f07c004c150f9c002001ec94003c260a340058533c94001808006a30027b4801a379fd000be33fcb40060350274001ab91f40001208001370800241029015000447c6640012080044f8c9b50800c0806139000e2880560800a2127a30c801836f6ec0102080045d005488805e2acad40102080ba0d006918806c080015106b760802c0800407006328802e0805633005fdc804e0370b00006080076d0075b4803c0808d91006bc4800e2254d00034080037700c918806e08001fd3fa174806c08135a90000c480420809fc70014b0849808001851a86a0805e033f0c033e08001a54ea2888012080514703266c801c61577400620848007000038802a04a68c000a081fef70001e080200801279003e2081480377d000120800d690020dc802a059268000e0804e3700e93c80240800685004eac80300841f3300007c801e08102bf0001288046,
  0x80022389968080820801147258c6c80f00800b2900369c828808000974d649c81dc08116fb000934800a08569ef0000c0802c0837f130000e88016080040f00e31c800e0800b99009860804e0893b0b000094804e55c73800f002163800a20366d400e2039000010e081dda10003b48056080d591000218806002e4c8007827d7d8006408011e700294081700800ce326b1608072080e90b0007cc807608079ab000870803c0800d1f23abb88054b2bdb0001a19cc4c008e80442000480605100086080279d00a64c820e0837f810003a881f20807beb00132c8056080128f00d8c88004084aea90000308008080152501b94080b40800503043238801e080cb4003c081007300024480400839755000084801208004815f47808012879bdc00180802d890012b4806e022f7000304618d0007608002e74393ec8002343c00000c0acd4df000008800409f4e0002a0800269201354802c0823a0d0003448196,
  0x2446f000b20800e7d0079a4809806b90c018692657001de080017f0439a4802651d1f8002e09ab8401803b5854018208003b900522880b20c279c00480d941c000e080d3eb00047880241b8170002219b78c0024081651f0004d4810a0800c91005b9081602388300008b54c800054892c88002e27360c00bc05a0bc011411359400220806ccb0006d8800c08000c7020580802c1025a8004e80381c008a0800607016508826402c4d000fa08016d300c69c82240800293013de480540867e11000094804e0800bdd0012d0801c08000590323e88018081653d0001088024080021d008e808026227df4009a08000f1011100805a84927c006e08558f50001d08006080d24700014c80ca080004f08000890440710080080043f00c790807c03709800a209a0bc00ae0800a39004878801a05f5e4000408093550008c48024080044536a6d4801a,
  0x800d55117840802a082d98b00006c80560823a670008c0807607302c026408010f301548c80200800607002854800c51af94004012839401b0138864002a082a75d0001808074080f0bf00018880b80c98b8032008001b101067880ee6721a40018080017f2c8aac800e0cc34000282ca5d0003c0854f190001c8800e80b2d4006c53620400047b4f8c00560800935017c5080180800503359fe0800608046c700085c80460823b15000438804408003fd0e2d00804c023bc8001803db48008c0800fef0012e0800a08004090252548002080075541142880961054dc00a8080035f03fc5c83240a097c002e521808003e427d54004608001eb0a37a0800801b23001c60812f310000e480560805cbf002de880400a8c48007e03525c00d4080014b08001670f01cd000a1cb4200026524e4c003408005bf2df9248086aef160005e0800cb50024fc804a,
  0x801e0b01fc8480be0205f8013a02d83c02a40808df50001a480140a06537000014805e04f7e80096080109119f224809208027b30428d8807c3ceeb0018c1365780138a7da080030080056500340880620807bb3002f3c8016080321700601880080236a8000a53dce4000c0808023003f84802a0803afd00e298805608001e7080028101dda5007c082fe550002c481100800133080085d00bef5003002c804000a0805e49000390801a07f964000a08008bd003a688020040d0801f282ca8c03120800337005080828e0800757051434801804f91c006c06c91c001c08001253f3ce4803224e6c0006a080074b046344806c0801ead000f6c802a08020270207c08018080349701b4b0800608016db05b7048024080038fd036bc8012039618006608037df002724800e1f88f00126042184000608018ad0e0af88082087fb550000fc8030080177b0bba64800608fa84f0000488024080018508003c701eba14030,
  0x8004d500afb0800c080060d5286188002084c529000034800a1785c0007e080059301823480021a8240003ca12d1800960803daf00193c803c0801e890134d480222a7c200180042de0005a1409dc000e0f4db0006608002ef0114648006d5a0e8000a0a062c002c074c8c004e08022310e47708024080025708003f501299900660803cf1002b8480640f8fac004a080486b000340801208322810003f48058080035f00981c80eaceb038001a08031b100085c805e0801a510074288074080d1b10017c080dc1971480284047c00022213f8bc00e40802e07004f0c806020bb340024042874004008000fb2a9b6480060808b0d0014a0800e0313dc00220cfc0000500807295000860810808013bb0053b0803491a058006c080d1d70006f0801a0695cc0034080701f00164480180839b2d00006c800e4ae858002ed3125c00d2032778010a,
  0x8409b700006c801a081215700013080240800cfb0011a880903d43780024080289f056fe080dc08005f303fa9880304a2458000c0801c2d025cb08110080032b005e30804616c1ac00c66cb178004e01c7ac00020a4d0800a808000e9071c38810808011a1001948801c08005771728c0838c084f13b000058809cad29f00022088629d00006c800e0803637003d70801008004c1040d70804aa1bc9403ea0800cbb1d9b48805460172000105a72c0004e08000c117ac248020080c1db00050c801e0a2279700000880040800167027720804a028b1c003a080c5410005288012080534b00032480600a1addd00000c806201e490000a024b04002a931c380036087815b0000248036080028d025ef0809e57434c00300808edb00838c81188d7f2c0092080fd6f0009408010080026b2b3860804a01d98c013c08008bf10e83480cc052cd4023a13795801d604dc8402b6,
  0x801db70bb82480780c54fc00d437507401620803aa5001d68807208d6133000034805a2d1010003a0800cf70064148012080016108002cf038fe900062b02fc000e0813f030001d0805e081280500027c80120301b0003e08001c11091b480ee08000bf0142f88104081f9b1000410805e7625c403bc4a54d40090376d8c000a080e68f004fc8809c19ccb0004a01dce4031c080410b00120c802a036e10002a0803c400620299a8001ec27b84004208012b5243de880240801b590020b0806c0801ad700a3b880481bc2c800360ffe8c0004082419300009c8026073b68000c08004cf06c410801c132978008a0800283008d3c802a080351d001b30800e08005f3080067f002ffd0028080078d01119c80ae09cf43900001881be081b40700200c80c608086b70056c0811a07fc7c03ac0821e2f00018c800608027530051188008152888006a08038d50021248150080010708003e50415150030,
  0x85885500009c8002076e880064080013d080015100c0f1005404e4c8007e0983ac00925835b80520033eb8037a25c1d4001608005cb0072188014080e1610026608030080d20d000200804e08002a50281cc800a067e30000c080e095001a8880248fb050004a6288bc010c0803ae5008dcc80260801f970328b88006039e3c003c080011501d3a4801c0813b8b002394801402ccd400120412d0005e0805f7b00183c80740800a75152a3480463f5ac0000c0806401008f58801a1e753400160322f80032080b30900229c832ecaadd8003604dab4001a080cae500074880b408016e1002d8080466ffc9c001e08008f548bdd8802408002771da150805c08001eb1fa138803408000f102e050806808000a301648081f89da57003d2080510d0195dc80ae080041b0c4ab080040802f81002568802a0a772400c002b83c00061c2eb800320bf7dc0040,
  0x80cfa9000d74803002b05c00de041e50000606bd6c0014134c54000a08000bf01594880780806e15000a68803e0d753c0046175110008608010c900253c804e08022a306384880ba0739ac001808000df013d1480520800b290065a080740fce18004e080a22900102480540813a59001174810008025cf0182dc80187d2f8c001208004a913f1a08050080aac50026c080a20bbd9bf000004822e08951b30000a085405a922000400868b09000120807a102f34001211e68800100989661000018803008051a700ec58803004e7c8006608000b302837480060800989008e5080680800089080009d8fc801011808044db000f90803e39a54c000a080006138de4080060df7dc0032023690003a0800b8d0566ac801e0851e45000060801e70953c004a0830f410000b08070a1aff00032082cc9b00096480400801f9904217480205cd71c0052080570b01bee8800c080076d7b9cf0808a,
  0x4c5ca80024032640010e081e29b00030c808a0800a63bff2b0802a0800be902a8dc800c08083d70056dc803c08017ff002964801208332d7000078800c08041930468308042023de401c20803f65002718800e08016250ef44480420802195004dd880a62fc544003807385c000408492610000fc80420800d8d73c80080087e029000a61266fc001e080175d00793881a408001eb00d1a0801a0800c0b2f0e548336089523f0000808016081affb000234800e0803109030038800c0800337015860802a56d38c001e0a3970002e08000b308001f31a349d0072080007108000978045110074174dd800162f89740050366794000a0245b8002a0820cc50003cc801a03b80000d20800f470033bc80340800bcb220b3c826408080030058bc801a09f478011a08002e30150f4801c03f234000e080043f1a911080d23fd444001c08004450102fc802a532bc0011008005b30264208010475e00002a,
  0x80075702f1308050db07f000a03d4a90001e080103f00ba9c802408003d70c8dfc801808018b30c852c800608004270059108012084f9c002411610c005a0802b130054908006ba113400200801a2d0219dc808208247c1000900828808045e301f770800209e4f4004c0800d0100420c805a0800c070161a0801409f3bdf000008800a08001a301cf14803855d594004e080bf71001858802408000e5020590805e094fb8500000c804e070f08005c7d330000a042474000480801ead018b7081d60802965030e2483a80ca8640016080023308004cf019369003c0802ae3002310802607c7cc00040802ee7080b2c80140804c610020fc8450c24a6400420a02500010080d597003570800e07181c00768671c8000607367400682ead3400640dc98c005a0b92b000081653a0002a0424cc000608238870002008070080dde90014a0809608016752fb5848036,
  0x80359b00195c807e080a291000ff0800c0802c59075a98804815bcb8008c08001cf016510806c0800acf07cac880c6080263500157c80fc0894211000044811a080081511c540800a080834d000444807e61b1b00030080191b000f30810418674800fc0801b830115d08130cb17b001ee080149f00b68c802a08023630008c0801c08011a1002808803c043bf0001a96ab8c000a23380800380923d8001221ad5c00c40800295005e5c800e080f9e90029b080340801655068178808408000170bbf20801a080c45700022c800a080233513e018800c08005272934c08018080817f000990801808024a1000720816265d8dc00e60801afb00167080e4080121d00a3e88040080003b08000c525b3a90054080fc950004208066bc898c001e2a9978003c0800469024720800e080254f015cc4829a05c8f00070024030008a34f65c001e0808747012de0808a082366f00011480020821e4d000118822e081a34b0014a4802e,
  0x8009c700955c801808002cf01b034809a580c2000081c90d0000a08009a300a71c806c07ea1400780803d1f008a2480362a6b280008093d780004048870000802b46000064578a4004805ad84004e080919d0004a8800c088a16300005080542a5d98006a080199904cb6c8002080008b47f1708028081567f0000c0807408006650b48c8810e0ae54403ae08001cd0141e0800ad7bdc4003c2cf31c006c1c9bb400200804a23004d6c8046080001310e87080021317f400601f67a4004c08078a100b40c80a4080a153007f24839c03f664008e08001df037bd88006080008b2ac54c8032081698d0001188022255e4c0012084be2f0003608008080025f5577b0800a08004e132bcd480480800c6d3b0fdc806608005812edb20800e0802dc5005044802801d124000608214a90003a88030348798001a080576101bb1480dc0eef8c00843b8fbc0144,
  0x8003f587933c80c6090a200014c3a7c80102082f45300006480182d3f7c0004047de400ae1e64e00002080199316807c808a0800d557a1ba882461cc004003a24658800c8039cf8007008014710093d88012080546d0002c4802a22a3a0004411090800ee0804e850003fc813a08001c9018aa8804c080157d0f5cd0802a08020330fa19480263c4790011a179c2c002e8f8f800014ae58b80084080044f096f50811260bfac02f408009a900560481680800265013b3c801208003b30342f080a40804f19004dc880300296a8000c0810f570001d080348fb848001a08000c52a5abc8018d50db4001c08003d1118284807a1973f80004021e10002c082d2a50001288034080025900621080560800a850055dc809008349400b2037f20045e04845401a808001c90085bc8240063b64000c4d90dc00502c93e4000c,
  0x80151f063630800808000b308002bd029a81002804bc90006608008710732b484140803ff100044482e802397c000808029f3012c14806606df30002a5df3ac004210000b3392b2880720385e40022080052f003f90800208001c10800685009a4d000a08000c70318a8801e08021b5000dd4805008002ef080038f01eba500901f5b3c00421004780030504b38009a0bb23c00a22e9020000e0b6ccc00c008002773acd84803c111674026408015c50637ac809c08690fd000044806a08002835f950880900802c9f008ce8801e0a248c00fe081cd1100142082d01ab3c000a80804d83038ef080520dda3c01340809e2700116c80a00803eb900db24804808744bb0000e4802408012bf0780e480141245c4000410ff5c002a2d2e38007e08433c000e01a2f000dc0211f800121fc4dc0024080a7450002c480387b09dc009008c95e100001c8082080d8670001988006,
  0x856431000068802a080735b00049c800a0800d5500fff08054080b1110014588006080636d00e5ec803c46314c003c080005904a574803e0800a3104b11081e0080040901d0f0826a22270c00c6080132700c1d0805208003ad004d948080080f96d002ac480640800af1280c2c802a3822f0001e08005a7068ed4800c02496c004e080124701dc408014065b580046080154908d39c806e08012b5003f70805208002ef0091d48024347c4c00380800dc7004384802eab10f8017a19e0e401d008002cf0079ac8136082701d0000a880f208170ef00128c80242f231c0022074988005008003d1038578814e07cfd4003206b18801c808005a7916958807c08037d500ed6080060802f5708ae7c8014579f14011e08002e30a25d080860818c01000eb48006080ae8f003f9880a223627c004e11ac38000a0807fb50004ec80840806f4d0013bc800808003cb021aac800c0802db3001eec801e08027370bd9688034,
  0x80a5cb005030800408000f146da18806e0801a7b0011cc800c08c155b00002c80d84b28dc01b60756280484085740100015080180f3a8000420b79fc0018080154109e4b4800e0bf35000dc05977800981bee58011e3940a4000e0800a6301ed308004270eb80036081580f00096c805a5252e8001e01cf74007408056f3000344800a1cdf70000e0618bc002a2a51a000580bb0b00032083fe0b00038c80d8587c24007013a3940078084971500003c824e03e0300012070f3c0024456cc40096c4974801ae163cd4019a080005307cf18805e1a4894000e0803d0300e2d080e8080116903366080324c1dd400060811fe3002170800408007c3230268804408000fb024920806a08009051a0c9480980800fbb1891248106080007f98fe50800608550310003548146080072700c5d8809a0ae74401d008fb840006,
  0x801af3002d14803a084fc0003c6c6408005c1362d000127c1dc40028080079f6d539c8060080056509cfe48050080036d00d184807808002330095bc803004ac44000a082dff10001388026a1fc0c00fc0802e3900b27c847406907400060802d6100c9a08064ada19800b40c8a30001442d4180040081095700022880320555d400167425d80072081309f0000fc805a080006506f96081bc080040700448881fa080f3670000ec806401e714005408005e704551c8026080397900e3f8800a08054d100e934802c0aab6c002e033bd00104080001f0efe4884c8085ddfd000088800a2d9474001401ae6c002e1e07800002080bf330019ac801608004a347ead080264e1904002e091068001a1472fc001e0542980028049b7800960857b9b0002f4803c081c4450009cc80c223b840000408066c500e5f8805a08012b5001c2c801a,
  0x4fb67c001252b2f80064110730006e0803941013d3c80fc6f0f2c024c4be444004208a0ffd00004080760e979c00c80f1e940070080011919f5cc80180804adb016974806803bd0400de08005db025708803a080319f00894c800c02d68400240478ec0032081fd2700019080360803437012704803608001eb12fd4880460800a1300b814804854d404014c080395b0059bc80100801d4b0126fc8018077634035a080017b03be20805408046130015a884ce31b5f40080042fc4001e2bfae0003c08303f5000098801c080136d060270801402f96800360800a8500de0480040f5bec007a22d620000a06f1bc004e080017508d0308014080121f0ce2588024034b800010080002b08000ef0724210020182f20002e08003a903534c80ea084f409000270801a08058a90014ec804808002951a075c800c08014cb04824480060819a9300071880180808c530003c88012,
  0x34c228001e080134f31092480c6482510005403666800885fb24800120cdac401080800a3100759c81500a1f1a900000c816e2b9f68017c56f2d0018a0812e1b001e0c80e082b184004e0800409003e80800c1f2ad80066080047f01b13c80425a804800300369f80066023cbc007608005db03ab0080381a701001720800cf7561d5c80d80813c5d0000b4801208001b1b0db58801429ecf000360804d510007f480060da87800340800407105db080681a6200007c71aca800480782580270080040f528048805a01ea7400c6080082100202882a62056d400ae028bf0001a08e143900001480180d05f40024080d09f00060480120598a0004c080091d00406880e4991c8000ba0800503007b548056081e9a900016080cc080094d003c98801e2bdd2c007203aad8002a0801549001b2c8022066150007a,
  0x800ac10020c4800e08025f9000a708010024c300012081be8f00015c809c42423c000c02aabc0122a722b802ce43845c011c080006d08003f5021e9d04442faa34004c081fae9000b0480b4836db400300800761003024806812da0c002e08002e374f5b08042586d4c000e0801c8d0129508042080606b00050c801c1f7ae4004e0810efb0002588018080012557c1f88042039684004e071bf800140800f5300b920802a0800aabcd247c8028046bcc002a080021d0800445013b49001e0800f4d000edc80140801ee30038ec80423506c0059808006cdd984b0800c05374800080866aa9000028804002d1c80182080280d000ab4805806dbfc000e032c18001063c4f8003e0800fe902d014801c0800a6f00282c82403a7a9c001a16d690000a08005c903690c800c080023b0f01448006153888001e080dfb70018cc802a080b53f009fd88080080038bac9d088018,
  0x178d3c00160800823008f708032051ff400f408000b51ab5b480f807753c00601a0abc007c08000e9044b2c80ec0b8ab403760803ab70512b8801474f8700028080132700252080080802cb304585080d208021f50027ac802e08094b500d470804817a0c000080801169003fd080460812f01003984801e0803aeb002e9880023947fc0070095fe5d0000248026090038012a044fdc004808001c144028c808a08044a50027c0826608002c50432d4808a47a0e0007c11e5d8000608000e50145148066028ad002d808013871dace0810e080393d00409c816008004a9006714805cc135c400602467c400160809463010260801a5e18cc00160800355187e00805c080be070002988030460c58015c24d8700004113d78000873c9b800040c95d00042080002b080002f057abd00264eb0c000162a330c00080877fdb00002c802a062c500022,
  0x800aab009ef0803c68f6d8014a0802e5700160481980ce8477000004815001ac3c00462cd588002a07b96c00780801c8d000ec4802c08043e1001154800a153a98001e838734003609417000a20f927c01fe058110028a0814ea500017c80161aed10003808002e701876080400e30a0003e9322840004199c8c00ec12f1cc005a7e72b0001808028df039e6080360800dd300119c80420800683002db0802e13d31c0072553a100036044e2c00aa710cb0018c2fb28800d83ce1e8000408aa501000060800c08005db085818806e080015d0d4954801c0803d9100042c801e08456290000a8801e8bdc1c000c080027702ccf4808a0801f51117810805c080030508ea0880c00802eb70088a880ee01f89c00c803fa34012a067b180174461310003286068c00400801d23005a2480180809d150071f48050,
  0x54c36003b002bd800024023618006c08025cf01366080240804729033b1880d608014bd35bdac813a080096b00dbe881020801ec70008fc8036031ce80028082a81500091880121b228c00120801aab0eb7d0804a0d3d840022169a5800540800469003810802008001390108d081e4080157d01606881f8080028d16f0c8807e08103c010e08016e5015ba080de01a16c00da080077301c210803c1b5bb8000c0801fbb150860802a142a5c004c0800455006d8c80240800dfd065274803201b998006008895c70000c881f6080285d0293f4826a08000c1013a888018080017b009e28800e0800d552932b4800c03569c0058080017501b7bc801a298900000a059ba40008082678300009480ee08010f302670081162b6ea40216288c38009608b3fb300001c800a0801d690040c8802a033ef40050a96cac001c091ada9000024807a08029a700350880101e9b28002c,
  0x8055790006208018089f4810000b08024cfb468001c0803c8500e6108026080028d080030102308d009608002dd9ad648802208026650059348042ac35f00062080136702f98480820800a99b1616881f4080009d080076d01ba410016080133712a764803c080a05b00021c80908e3d04006802401c036c044bfc012a88098000928c4d4c00100802a970052d480240800053080024b0f3c3d005038b10c0034d6944c011a5b0c08006e08012b30568dc80220818f49001b48805608058f9002bcc80420987880058080486d008b08806808017bf0013488030133828007cbc0f10010a08027ef00d714801e07e2c000480ce35000609743b0000c296eb800cc7ba6c0002244d6cc004806840c0036521400008a0800e2f04889482e4085e1890000ec806619a498000a08010af01d28c80120c4260004e1a53ec001262c16000ba2ad38c0006,
  0x1c868c00180800de70a565c80120563d8006c08052b1007270807008010a5035250805c0801499029a888264583b10013e085a6c002e02fef8007408005c955e7d0801008039e50103b0806c3bd6a801ec0807a1100d200819208000fb11da2c816808008e109690c80080802d6500d5d4805a01b8780070866958010e0805d950007148014080078d00464c802a080842300ad5080540808fad000538802a082a2cf00067c805e0801d631702f88014080071f2f84f080ea025fcc01f008001c9109944807408000a70a71d4814411630c0010080026b0077c4803008001b1080028d008ba5000608168cb0000c080440800347041af8801241d0ac002a08000fb08f2c08042c3337400400ac0c7500000c804ebab3a00090080628300948081ee1584a4016c080050900638481ca17d42800e808006c50029e880c60801237212ba4803c03e10c001e08007090025f8807a05fb94002808006cd03420c8002,
  0x81412900026c802a081881b0019e8802494b3e0004883009000a0ab897000540801619024af88038080f499000208801c5dbf40009208039af001ad480e2080751f000348823c087543d00002083e408083ed0006c8831009541800628b27fc000a04db20003c1ffab80014052a80001608002e3370fec803e970cb8007808006bb78167880460800185721fec803601bb10002a6562740030080a00d0006fc800c02e11c000c08573a30002f4803e0802513016b1080120217f400104ce3cc005c03820c0078081c28900008c8160080c4f100150c80a808020b9159fb4807a0802bf9017fe0808a441de4001c08005db0097bc807e1e40c801bc37e66001dc026b280090088736d0000f880460611c400385eb4dc00be0800d2b00135080060809efb004f74800202ba8000a8032a50003c07e928004008013bb015a98800e,
  0x8024df0be61c84f80800d8d179aa4800610d308009a0bf6ac016427fb1400e4378f2c007c080051707481480060804ffd01cfe0802a114e6400200800a319b699c80585deea400a8080024b3daa6c80360800cb313d2e0801e08020ab000d7480f0082f01100084c800c0802a2f008244801a08ab3e900002880d2080148d12a3f4801c08002ab30a5cc8032080f59900132880a04825f800320800b1b5cf1dc803608000fb08006cd00f18900b408001e7011780801c0800cc70524b880481a7c480002080646700b4d48024ccdcc4002807fb84003006f1d4000609e79000ae080aa95000e94800c0800d85037adc8020088078f00014c801c08bd63b00003c82280800b9928eb94852474cca4003408c0dc00180346a400080d114c006455596c00240fe0f4002a0f32a0003e080108700367c8006071e780028080490d000a08804a0801b91001de480ca0804b1302dea08092,
  0x8086170002f4801a08013d900c350802208008292e6344801a086af7f0001b88456080204d013eac837e08f7d35000010823a08019b519090c801e08025bd000c2080280bc19000120807db70006b4805a62f6e8003208133c700122c807808003df01fd3c801609c4f51000018804e0810c03000e1c80262486f0001c027f780066080003b054984801225d568000c080050900d6b0800e0800dcd6c40f4800a0816ba90019e0808a06027c000609c3c0007e0802d4900447c800e080b5802160800c9110132c83ac084403500009c800808009a90024a4809a6122a000600802d070010e0803208033cb0006f48016081b15b0003f080260800a97005cbc80160800e8700a6f8804e080077900fce480fc0b439c0002080015d0210808054080098500daf880ca0804f4900cfe4800e07269800b22a891c0060080743900024c802a6b4810003c0800e3b005988802c0800407071d208042080170900175c806c08006b904247c8090,
  0x568f800c22087fc00343c35ac0002594ec8002e35f8d40024029484001e08008e9075c48800e04fcdc006a108cd80032080dcbd0001b4802835225401a415d5e400180804a0f02f85c81da750fd80026127f3c002a0800e2f006d58804e0800761c55594802a08003e50d9ce881980800161a921a88352086627b00012c82068876a800220800e710067a4801a08004490bf03080040bc7a8002a08072d9000264801a0816811000640803a1988dc0018080191b0af59c80260e85d000480801a3f009140808808011d1009030813a60e0d4003c1ab67c00245e2164000402fc7c005a0e3040008008001cda0c940801e0842c7100008c800c0802c590020d4803a080056503ef5880020b798c0042241730000606e084003a036a50003c08534d300004880fc080052f3795008018115a7000540801a690c511880a2,
  0x80139f000e70807e1add2c004a080392505066080881e58b0004a85dddc000a1816c8002c0800b033dd8f081ae080ba41000f9c8030c6e6ac01100803e230009dc80120805189001810803c080016f0fbba88022086e30300006c8030023dcc001e95bba80024393b1000785ef50000cc3dd5680048bcf838004e76271400ce0800fa300ff2080062450b40024080071f004d6c80280800f6b0014dc8026d6693001aa08d843f00003480a8080035b00622c812c127c34015656c57803421dce04006a0800e9b0d9890801808005d5080062b00678100541140a8000c0800f5b009840801808009f5010f5080f60807901000e6480360864da5000198800c08000590e9ca0800e080004f080016706363500421dd0800034080183b01d028807e0803dbb00d01480f608019510052b0801e0adea4003608456d90000a8802a080049341f6f480841b6e040006080020903d7a08024,
  0x1f60bc0050081945700015480400310a4004e200bc8009e180000d5e1b5484e60803a67000c10826a41a7fc00060802e3f00ed7080a008271210006308084080052f013038801408012af008fc080340920d91000018804408002dd013ab0800a080164f049b9c801812dd7c00060803afd001e0080cc07e258005408026dd002040807a08002f9004e5c801808061c7004b0480362fcd500096a40a14002e080024b68e668801e03ede4001e0803cb5001ad0808c0805617000ae8816608131e3001e2480f601aca0005c02dde800341032c00020080118d012d00805e0800107037df482f008005511442a4812005deec001823450c00300728bc00dc080048103e2ec803e080f6890036a080d808457b1000110804008062fb00963080304d733000aa1b1a5c0444051c4400067d09a800162e845c00660832621000090801e066d5c001e2535d80024,
  0x1fe3c000e08000d35622e08036079a44007208345e3000070804289e894002e08003a900b3d0801a091966f00001480c6080103f047110800c28c9b8001c02712000060800337121d048006080035f017778801e080413b002cc4803608014330082e0800e0eb084001e419398001001b708016e12f804004a1ce39802ac0544a001b4080c76700046880da08005150065d480b20811fb30001e0818e0804d8100c5b4800c08087a1004114802a5184f800300801d690023c880360812497000b5c804c06ce1c000e090de800400805cdd00187881100808353002be880161b1e9c002a4daf48007808a66c90000188030080854f000b888006080af09000aec8084,
]

theorem S0 : RSFrame.seg 52999783000000 52999783997794 0x410504100110544154145114145145415555115555104145145100154145055144145041515555145145555145545545555155155555445555515545145541155544145555155555555145555555555555555555115555555555515555555555515555545555555155555555555545555555555555555555555554155555555555554555555555555545555555555555555555555555555555555555155555515555555555555555555555555555555555555155555555555555555555555555555555555555555155555555555555555155555555555555555555545555555555555555155555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555515555555555555555554555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999782991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52999783000000 52999784000000 52999783997794 0x410504100110544154145114145145415555115555104145145100154145055144145041515555145145555145545545555155155555445555515545145541155544145555155555555145555555555555555555115555555555515555555555515555545555555155555555555545555555555555555555555554155555555555554555555555555545555555555555555555555555555555555555155555515555555555555555555555555555555555555155555555555555555555555555555555555555555155555555555555555155555555555555555555545555555555555555155555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555515555555555555555554555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999783 * 1000000 ≤ n → n < 52999784 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999783000000 52999782991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999783 <= b) (hhi : b < 52999784) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999783 52999784 RSData.cov b hb hlo hhi
