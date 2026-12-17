-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065281
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:03.698976+00:00
-- url     : https://prove2.me/submissions/79d1f1d2-842b-4ff9-8f99-bf823baac29c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065281. Every even n in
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
  0x8000c708001af11a06100aa081047b0054d4800a0199c800448b5050002a0875a5b0000d4803c080023b016ebc816e16d70800162cf91c006c045a740018d1b8540210080122345096c801a08900000040800943291c48801408285530008f080943c0ca800181c2318004a08422770001dc8028134c340068089944063408001d30726b480021e620801500800f6b1d9b48801e0800709003bd48028111234000c0800db765c3f480cc028f2c00181800007080008b38c6350002087baa500002880780802263038978805408000a3015b90800a0813a41002b14803209119800045ed8b00050080026501b890801e05002c000a0800c07001d4080564e896c01482b0f74000c080091d860a3c800855e50c0120081aa29000adc800a28eee8002a080206503de248002044170001c192498001e08001010c5c64803208005d10eda1880880805d310004f895e8,
  0x80141b05d63c809e1a67080034080052f1e381080b0080d0cd001c7082320814ffb0008048012039eb8008c080085914ccb08058824ee0004a0898d4d00001c803a08002510c8208800e6b25ac0078080260b001294802e134d9000440802195000bf8803c0d297000781c258000404e3c0000c008024cd00dc808108080fc6500255081d0234e50012a258b04027e0c178000784fbc10002a3c1f7c00540801f0102a004800a31a280008a08050350047348006788ee000061a1e4c00780902940026080817d000598813c0de2a002000800b51005960801e2a67dc001208001e7018040806a080004904971c807e08004810087f080186a2b400090c210600038042910002808013f339d1a080361ef1440054a9b60c0014080349d0015bc828007b86400f8061c240118080017f024e64800e01a5280064,
  0x80ac5b000218801c0800151bb53f0804e08b9ab3000084803c48168c002a08027b900a1b880fc2a6330007e6720cc0110080023b01a3ec803a080169f28950082f0080051116bf208030062cc0033a05a5f40164279a34002a08046d5004690800c08004ff00789880ea0866f0100002c809a08293390006308020080727f007a9080940802a9d02ce088002019d140004439e9c00240800ed10fe01c806c08004b10e0e8c80060800d030a1610801801f140003207db6c0016218970001831ff80005a0d881c00207c58e400160572a0014c2ad85801000806d93000f7881040800419105a40820808003d10cf210808a080a97f003ce4816208d10750000188024118d1000680801ef70077c08178081d6b7000150811010b670008a08038e3016984805a0802a65006cf8802408009ad001e2080100800089071e80805a08148e700038480080801d4102d1e480960ca9d0002e,
  0x22160002408acf800880807e7d006b58801808d111f00004880263f8e34008e0842dff0001b08102081af5f00009c8050346a14008a0eb7a80046080257301c76480543ff0e400ea0800a85002370805008009eb0ee45084bc080065303266880480802629018868800a0800167012204806c08006552bd2d4800211fc780070080076d822bb8803c08006c50141c0800808019510073d0801c08000f11e8c28815c0ca2c0003c0800d2100478880020800b890083a4806408002e7015e64802c0a1e6c00220404a001280204b0001c0802e57001c3880300804f850230288008086053500018880420805afb00f00480220803b9b0062a080c20800287042d94820a45f65803660801ea1000a4c81da4d6b48006008199cf0000b8802e08029ed005ba4801408eccbf000014803c080007108000ef0e5fc50034780114006e080079f001e0880700808ad1012eb880060801efd04a13c804893fe1c00081ff34c002a,
  0x806a7b018e7c80060b9400001a08140650002a4802408000c1015eb4801c11e65c003c080191b001c8c8074a1a944000610d7e0000a1ea80c004a080028d005b58803c080006b089ec0828808007c900a510838a08c5d0d00001c800a08021f100df3880060800e7105543480747af0bc00e460525400d8081a1b9000cc4802e0801567141cc0808408045c7000a68800c080010100dce080180800301033ff080200b8d30001608006cd986fdc802408071950002ac810e08003f10e56e0803808002b308003ad01a4b100be21482400080c2084d00000480b20801c27004ec0801208010a3021324800c01d5ec001e080029512397880146d6fa0008e5792c400380803b7b017684801001a4fc002c080207d0080b4801084e5ec005408013df00465c80780b01b403b008a4db300004c8102080003d114680809608002a1016f1c800a0800755106bc0804408020ff0431d8805208006830af35c804e08005090b6778808c,
  0x8016e50d81c88014122470001808013eb053e0080167f103400c808076b7017f5c802808e65c001e354eb80036081085f0002048032080006b0293a8800608139db000244803c0800fb307b28c80c616c2380270080031301f0a8822e178874016608002870291f0800e0818467001484805a0800239019c008118080823100a4708026133774005408007e1002654800408008bf00483c802c0597c400701992fc001e080089b4d9ca0800687846c00a2927e1000440805b67000ed880280810127001c98800e08006498da8f4805a080026b1786888010081dee5000168804e0801a110ad31c820c08009a90058dc81de080d43b001248802a0d13c4007a080842500275083c609da1cf00001480660a7ca2b000008804c08008ad01ff208066276fb40054080011558d37cc044026af400340800f0b285c0c80303d35e400245cd7ec002a22bb400086080055d04516c8078081afa70000ac801c,
  0x824b6f0008b080486500e000be024b1c0030080821500147c800e0800e5d001b88812c0800191011110806a0800db70657cc801a741c280028080ce7d001848801a09a5c40030080106907733c8042080268307b1a080a81a1910001003cd50003c76ee28003601f1ac001e08007cf001f50800c085e255000228803209185c700002c803c08007c91e7bdc82560800a810e67f0803c0842643000048802408006a100e730800e02364400820ef730001a137b4c0036451790004c0800815063978800c01be40003e084d1e900007480300800acf05632480ae0b1da803ac0801ab1003c90811608064c1004b3480420806c5b005b00801002f220009619af04009008001b103264c800e4bafe8003c082a269000200804c03bb6800480bf56802069407ec005e0801f750041d080080801d4b06a40080a0080011b027240804808003a100b43080b68f803c0136,
  0x756b80028080010708003fd042589002613d62c000a092a780042616cbc0014080c0d70013e4800609e58970000108076080ed8b00042c800808006ad18487c80ae2ba1f8000408000e3250590800208035c3010f7c806c0fed7406300870efd0000c4818c08049d300c4dc80160b44b000660802b8d02ddec8026330298003c080009d08005c9026981005e080517102d0cc800e10000656b58b88028080332f0032b880243a75b00068213c400016080011b01926c8030080d8fb00054c80066e3268000819d978002e08000c501c71c800283f1f8001c0aec0000020806cf5000d0c800a08002dd1208b88018080329900961880264b99c4006c08017c90032b480e406dacc005a1f8ba8001e08cf16300001c800a04405800020800607019514811838ab9400de080708700022880c0085cc8900004881c8080173300106880b408007c31714208422232384003608042e30026308060,
  0x4bd6000360bbd32500000480100800125187584804208000132dc210806601d0940006087f7d7000048805a0b30f4002008d98c00040250740006304ad0002c0267f8004c0808d79010e00801e022704000865ceb4000a0823cfb000660804808000bf08001df03147100f01cc050014cd588b8002448b5f0001e0804d9502eed4807e72b0480022080183b000b64800e08000c50124b8806a68529c00c2094d19d000020802a33779c00720801c5500d52882340f0ec003000800481079f40805802dab000325dd85c002e080006d04b1b0804408009e304c77880caa4712c0018084c5430003e4802404809c004e6f89a0000c0800737009be880126781a400060800b6f0164e8808c02b04001da08001cf00d7a4803408079b7004cec80967b643802167c46dc006e0da470000a94d33401380800ab5046cbc804a,
  0x80047f09ad408024080f74f00016880b61c192c003008f11cf000064801e07ab700036080226701388c8006319d18003c08000350ca58080460801b3b000ec4802c0808c27000e0c80ee080217d02fdc081e008004cf016b0082d00803d19012ae0849a0806241000c94800c081f3a900019480480b07f40010080259f0035ac8018080075500bd8480084d683400280b5a640014081db09000e44803a08002a1005d48802001d4f800480c9aa8001c0849b7d000090806e0810e4d00012480a2240af0000a3838140024853e3c00260800c9100141880040800191071b20802a08000e30a92b4801208002e3007128802a092a78900000c803802f044009a080011b03f9f08038194d8000de081032b0008cc84a8080077300abb483ce796f48009a08fae400800800f5902420c80465e80a800180893aa50000d880380800b03853798801c0588c0003881ca7000647bf9480014,
  0x1916bc001e29ce580048081c41500099881920800ffd4c21fc80a00804c610083648036447ee80050169288004009fae8500001880620800c0700139c81420800455047b50831e04fc2c0032080012501117080dc0325c800200bc078003a08178610000b480360f5f88003608039af04fbe48024311f1c00ba08037750793b0800e095fe4002ec73f08001e30ff84007a081a945001918808e064194000e026db0002e08416350000e4805a080015b127fe0801403de6800240800359006ef080300839b2d0000b081b4080023902dbe880cc0800ec3018f90805608004072998dc805a0800199080039701d931001808001510dd00080180acd90005a08c2e6f00009480a808025cd069c1c84360800d1f05346080020879ca9000064800c0800257080035b00f305001eaf22f8001608000ef0574d48030083e96b0000e4801a080741b0022a880061ebce400760226b0004208001bb050db48006,
  0x800dcd11e7d080480801951063b40801808000a70f26d0802c055838000a08026d5081774809605398800840802849073a108012080727f0031a48044c7e7dc0052080023b2aff6080381d4f1000ea909b8c022219c868011a0818e03000a64824c0900fc100001c80100802e93001b2480c608003970377a081d61046ec0012045a1000340af8d800d808000b514da68805604b544004008008830123b480380b24d40010145bcc001e7b7140002c08001070487b8804c0800a75006090802a08002233b46fc801e0800097054fc080a80801d23032730801e0800ae700ec7c801e085326f0000788030080010f080031d015d990078173d7800067f34ac004e0821d91000180805604beb40360080f77900041c808a080033d03d4008036d4decc001c2a785400308bc8240018080300d0709bc800608000b508000e90bc3410084080035901ba6880142da3f0001c2038980032,
  0x802f57010ba8805008010c1080188804602b05c00620d970800ca08023f3000e4c8372080185500234080320801bf701e1c480120800c6d003fe8801e080223900670c801c08035170007ec80380ab32c00400800ac1002e5c834e209d48003608f3ac000679014000a80857c7d000090807e0807039019c2c80545c8d1c001a0579f8000c4d3c80001ea057e4000c71c43400783e9354003c6019e400100807c3700dcec800e09255800300802c8103a048800a368184002a08000f1783cc0834a0801609003a7c8028031134001a08001b71d5948805408000e90ef300801e080db1100040c80420800455003ac0802a0eb3c4007808332bd0000ac8030080290300105480e42366b400c4c58a4c002c083a46f0000ac80460803199091e788336036b64008608002772e6270805a080363100ad6c803c167ddc0010081b1c300012c8008177bd40022,
  0x63a44000e5c15c800520c4734006249229000dc02524800aa0b464c0082080010f08003f5013f2102d603b70c025808bf9e3000054801201d220006e08000e5080011b029745003a1086f000b431d5f801f81f3398003208005b3129554801c0d3aac002032f4d40018084c3930000d48040080044504f2fc805a09cbb8002420595000560c33c9d000004800604ffd8003a08007138952fc80020804255000640800c080037300a918807e0800d69074c3c80ba02a718002408000ef0226f08112080230b03a65c80bc0836fd900050c807e02e648052c08001fd08002590166810026443fa4006c08009070091c4800413c47c003c08931e5000024801202b8180048080024b0b31a8802a14aedc0074080150512253c801208057e500f59881083de238002a0807e0101531480221fc62000020800935003f34809a08082930067f8800e0be90830000048052,
  0x37df64001a08002a13ecf2080580624900246b2cdc400140803c6b00e224801812bddc003608005bf00ae208474081436300030880fc029b40001801f1f0002808002f58c16c0802c081928001c121dd000fe0805e490071bc80ee080067f27baa8800605198400e60809ab7000200802808002c503a290805a02e8cc002a0800c319ea5e8802608070ff000e2c808808011690057cc801209672f3000018800c080062b04e2d080aa4b9b9c0018085f507000074807808002cfb03674804c080035b092c9480d808002237d59ec803205d25000046dbaf800ea0e9e2c03ce74ac3803b808035d5004608801201c26c0026080006523c7888030ab4f8800067cd72c002405ff8c001208d9f5b00004080f0081a2db000160807808021e5000a708006092b479000044802408010930c083c8016019d10004e08000f113effc805a080019939486080308778c00006,
  0x11d92400021c6918001001a2f80060080260f000a688090080010700eb688018032958000216362400288927c40150080285b00c4a4821e10c14802dc08023f300a5b080ea298454002e157bc0001808139190007508066080434f001a7c800e0d01780040033a08007e1bf20400e608028970315e0803608022bd0455d4800c081456300062c80048cd3240018080030100555c801491730c005e0800293095f40805a01ad6c0030080a4210099fc801e0582f0002a3e49e40038d90754005a08024dd003dd8802e08000b30389ac80a40b80ac050208095b90013b080180e3d60003008004eb15dbc08044080013d0a32c8814808c808001a0c11a210000048148a885d400840800727002cdc80360801625007a10802a090aec00501cf0ac0016100650001e039bf400261c1128002a0803e6302a1948010,
  0x800dd3134958807a4c918400de080246b00e10880040fda4000060800683051f248044080ced7000d7c80fa3734e80024080007f024e70800e0818ceb00155c84d41a375c000a0769c800180800833006498801202f1fc005a035250001e080002b601b848018080d957000a2c803608401a7000138803c080188f019740807a0835c0900010481a409df6c00940235ec0066082ac7d0002d0800e0811239001c04800a08000d304ad6080140819507000e98806458455000603a089000120804b3102da5c801e11b53000561e502400184d1544000a57b760001e0275ac001e08003b938d9d88072086eea9000174802a0800f4f00903080246396d8005a080008b029ff4804e1b0ee8001a0815bfb000e2c80908b6f4c0324029494003003929c001608007610108f0808a0806ac100722480184188b40038086860900008c80ee0807e290002a0802a,
  0x801a0303c030806e0275b40060b98b440046064338004239653400fc0800ac104902c80d208008ad009a9880e60800359080064900854d024608b37000c408001f38eec4880180a25e8003c080b5af0020408050080035f06a6a08006080021d31324c801261ecd0005e1317540062080d1950054b08064d8e20800301cf69800360800ffb0035dc853008013af07afbc80460807b3b000c308032ba4dd40040055d7c000808004cd1662f4805208004b108abe880f00806c050042d881d608aea401d20800b15103128800e29b98400120800955547a48802808404650002b8800c2fcb80006208024af04382c801009974e300000c80062f1d5000800801f510121d080240801a230c2518800402c040004208011d705073c80383ca7a400720800503015c38803c6121d0002a061d8c00e4080028708003470187b50168080059900d09c8036148828004c0800a570027008084,
  0x800a610106cc803648c8b000340263b8004eb3d41400184bd77c001403556c04fe03801800e46c4b1000360800ec30023cc801601fed8001208000ef0e6c348024080037302334c80060a89c0001238acb4000208022210014a880e2080097701f4dc8072080251300225080e65b448c00640548dc001e080943f005b208060080009508aa20801458dba8003007c468003c08018ad0012e08028080018d01afd0809c080035b010a2880c2785e54003608001370406a8835808001330cb7a8801a0d45c400466b17f800141a90300028080166d001c80801229f66400120800047183738805c08003d1014d80811e03bacc01ee08b0c8f00003880c0080975b000ad8805a20584401368c00b802400812b800840408c0000847c1b0001803e60000460819fb10000cc800808079d5009aac801203ee400058,
  0x80e8010003fc80a819a9f400243eaeac004e10001190686e8800c08003f143de2080800801c0901f6a0803408002b3022de880080533c8006633172c00d0037b0c0006080016f08002a5019cb100426edf2401160c6a40008208008ef601b54802a0810d890029888032080658d00e50c800a08001df01e510808645bd2c02ca082004d000070808419b78800220800d2100141c802408031670025d48006033bd000780cb3400068772d500040080042d0209d080240802db5037158801866e9b8001e09294c01044e72a4004208009770022308118080044300900080f61e06cc036008082c7003a8c800e34ffe8000691f25c004c0801ad71c77e48080081a5a5000634804201baf000581e3ba0003cc2569800024f44f4001e080010f080017f0da1b9012a08053ff00816c8026080de5b000118801e08011a70144c48048024184008408670c3000074812c,
  0x3baeb4012a081af650010f8818808016a90017a8802252d7cc0020080082704559c803605d5c8002e0800c9527f3e480d20217c8000213105c005a08007132afc20800a080aba70011348006080002508000e320e8010036080a57700609c80667489c8045008002e316ff68801a4b28fc0022080ae9b0012f0803805eac00130080004360d0208084020e68005008001b703d978805209355ff00000c8014058564006c08252cb00008c800a08008bf016080801408010b10bc4588058080040901654880201a6be80022c2f70c00a408010fd003274805408636130000ec809c080048b08004eb0057d5005404270400c40800e17007efc81100ac90403841fc7b4013808045af0273ec803c080040f080068500574d00ca220de800180829b550002e8801403857000040800e59008cb880440805f110008c08022080078d08007cf002215004420bc1c01f2829d300144080b047000ff8802208277d90000e4800c,
  0x80ebc10050d08008a2bde0009671b90c00780d906c009608004ff00309882aa054e4c004e080024b0ce0b8807228545c00120801297059b2080420802cef002694800e2dacc0001205ad8400360800a3d02c1b0814e7819bc0330080283d001104804208015c1000a5080020806b870124248012290158000c091f0fb0000108034080199300466880143dd320003a09a6a6b00000c80261bf26000120807525002eac807e08002510800337029601000608019ed000e248144cc2ce4000a0804c4b01d2c880540800083026970810e083cf4d00005480140800f5b052a848106080001d080009d24fae101e808005510120508046080223102b404801e08039dd003618800e6da9140078077ddc02b839c82c0124080213500902481680800fb50104dc802a08000bf042c60801e0804b7702bc74803208002e3005a408012080045d193d54803a527928003c036b10001a0803635001d0c81440ef23c0024,
  0x859ce10000548042a507200018080013901965080060398c4004a08003e502d530803c0802fed004228804e0815263000a64826433c89c005a08002830b1380803a13653c004e080460900063080200806b950019f08004025bd8005a02ebfc00ae080008303ac9880020800151022f9c83721db070002e082c87300015c80740801d39001634807e08002d7008e308004188ec8000e0403dc00340804f19000b7c80542977d4005a08000ef080010f03df09000e064234003c0475e4004c08016d91cad3c801201aa780024080015d00c390809c3765a8006e01aca400c40802a01001554811a080025701476081be0801cc90009f4801025c29c002414cae4001801f5e4007408141d900062c80120801cf310d480803c08c3c8003408002771a81a08054097a2801e03cfb5801d020ebe800a608adc1d000024800811455c001208000c7080015b0bce590034,
  0x812e23002c7c80e6080015b080030102b0d1001608112550006cc802608110c9000238801e080026901001c801e240940004008003d70039c08264305cb8004a080007103625c800a039150001e084c8ef00018c801e05c3e800ec1c5880002e0800133080041900e7cd0062084c7b3000220807e020ec4029e1537c8006e0800101269a34805a03e24800d00803277044a7880f8080116f000fc880d00800b47425d78801408072110081408016255a440080081230d000bfc80f408011a50e38ec807a02c2580012082f29d00061480342d389400180801c450009fc8018a39c440008080013711f134803a08003fd235ae8800c095b50040a08002bd00bfec82a40805fc5000e4c80020801b7f011050805a985ffc0046278e50007487ba0801ce080189d0155cc803a08011e7000ee8804808001bb04a178806e0800223080022d00b2fd001c082cc1500048c807e080220f0014b8802c098dd8f0000208010359400004e,
  0x80023329223080180803cb5001380807a0806b7500191c8186064b8000c4082017100016880cc08803bf000060802c176138005a081452b0000d4802a08001f7019a0080d00818985000ae0812608016eb045e6481ec08006f1003bf481a409479b500000c815c7e9fe400d2636ee8001a0800c9100e93c800a031e90002c0802c09067828801208023090eff248022080033d009e1080420303cc00781000035080006b0b9155000e3cec00009002ac2000062ec94c001e5badb800721c97b400180803e110008e4803a08016a9001ef0800eb80afc010837ac3c00cc5ad43c04740806c6500046c8168080363b00cf34803c08002ef00dc94808875065400060804831006000807e05b0a4000808019db0026a4800608002b3008ee8802ea23dd4004e08005ad515bb0801485cfe8006a080001f080075709fcfd00ea054720000c080006b08000b3059f89002a08001af01ebc48084176f040018,
  0x80062301eb8c801c080007f080017f0276b500786d0fec00a40801bf706df3c812a01c35002f420cd78002008018b90061a8806c29911000240d69b8045008000e308005fb00fc69003608006bb02ddc48010080035b06564c8020081ef0d00076c802817bb3c005419fb6c001a08130910007d0800c0c7f78003a6248640008028814008805369400ec08001fd08002930362cd0018279554003a0801e8f01e6d88032c98af40058080023300fb7c80020517d0004c081fcaf0002888078281d7800020b3aec003a0800ac1033390801e0807dbf00020480fe089abc100006881fe0c04e130000048118080015d019e8480a20800dd5005178818e19ab1c0366055880001008096fd002be0802a09165c300003c802a08052450002e880240800b9b057750809c0802ff5001038801408006533641308042083afe70003d480822b270800320805d4f000974801e049c280018c477080004,
  0x80aca90062d080f004bc9000020805c89014204800a2ec84800382ae8d80028058cc80072080b31100114c806e080109d0081b8804c0860fc50001e0812c0f250804440800dc92cb9808024097b1ef000018800e0ca0fe10000048084037b640036266ae8004008005ad00d9c884520806d3900023c801866c28c0012080033d00e290800c0378f800160945a81000024801e0802b550b2b90802c5c27f8001e0801a35001b4c8024022774000a0804c730309c0803c0802aeb000d6880080a2cb80028080cf4d001f98804e43317c001e08001752df0f08014080844f0001b880764af784002c08151db000854806a085751d0000308114093dd1300001883d20838fbf0002f4815c080023b03b22c80aa080a2070007a8801808052ff0035c880180818e830017388018080003505382881360805b0f0129b480380883a4700007c804c023004002c08026ef000994803c0892b97000034801684a6980002,
  0x81d0710008788078035fa8000c076390000a080472f00468c801405f0b40046080002516474880c0081444100010880b60be93ad0000048234082187d00052c80e87480ec012c0821ca100074483060803215075de0813e08da74003c02b53c007a084a9c30000588058081bfd9000318800808026ad00b4c8801c08025b10327c0801a0843a51000124809008130b7000ecc8036080026bbf5100802a02c0d4001e080276b0d0310800404348800200825c800040801d3f026b2080b00a4740005853bcb0039c050ef8000873d638001e080013901c4bc803608019310115a08054080476f001498801808110d7002158804209efec004603dc38002c0806745023c60801c080094300331881e2088498900007481d408020770d424c81d808004cf015a44802a08003fd003cd880540800481006330800e8b2f5c003002284400186c0adc0010441b6400080800971005f5c8022,
  0x8032cf002a80826e630dec002608002bd01a2e8803a02102400ce0804f85005378801c08007db312b7080140aacccd0000088096ba2d5c000a0801273005298807a08014b10148b4815008040f700e8e4836a08000890ce3408014731858005e02ca54002a3e05f8000e0c9df4005e08000df05a0908066d6257c000e0802d0703c4e880540801fff03b1e08028080268f0034b08006024dbc00260806f11001df8801208003350800377012945000a080076d694ec0800c080587b00109880240530a0009008016c309264080240801471003258801e0801a8920ee2480380805d17002084805808007eb00420c8314081b90d001e14801802491c002208002390d1a00805408088670004f88104080f58300331084482b0bc0011a0804a7d0005648098052a7400460801e17000e7080060809f53006bdc80540a7051d00000c801a080e35f0003f88016643d7c000e08018710043a0802252c14c0006038df0002c,
  0x801d870156f0803e136c1c003c0e9764005e084dc69000060804a05a20c0096080b9ef00022081c81bee70005808001611e5b20801e080224b002fac800608c999500001880c00cba48008a0d164c005458d904000c08073e700c27c809e080006708000d36ef0f9001283c494000a281e500012080218500d5cc801a0752a800180802a9d0065c8807c908310008c171b680174ac9cf004360801933009b94800815f2d400540261bc001c08004c10d9b248006080006b029d488024697aa0001a08001a52f69bc8054080353b0007cc802e1800007c7981881700800647002bb880e208069e300adf4824801c3c4006602e10800160802d9d030d44801ac3a1380160081298300034880c008012fd3c8ad880240800af304ba808024080062b006df8800608001f308fc648062117f9800340800199148200803e04d02c0030083fb7700010480a820ee5c002a,
  0xa20ec8002a08298ff00026c8034116874002601f180004060a80004be73105c000c2e138c00dc08001d3080040f00dd05001e04a3580020085253d000248806008004fd005978800c96b0e0001608204bf0004bc8050080e63f0010fc803408068d102078480860837e00118080100f0e3430820c124ce8001c0844f090001e08002080042707724c802e0801d63001440801808080e10018f080260800c95009ed4801807acd40006c5c76800d203fdcc00400801f85023ae4801a1c5e3002820800e3b006d8482680800859161904802c08006070066dc81a20800647005640804e080207d019c5c803e045998000408067cd001da0800e080009725505c802436a174001008006fb597144800c1b87cc004408006790040c480040376740042080055d01fef0804a085be3500002c80580804f090006b4803e04caf00078080bdeb000340824408385d90006d8840a0c7b29b000004800a,
  0x1800011ac4d00802402c748015e080650b0006dc83760800e95007ad0800218727c001e08008cb063cb080ba17ec54005a2377280078080c37f00338880100820d59000138802c79dd40003448a3c8003e08007bb023194802e080277f000600802a1957bc004e7c5ff00072082bf2700008481e80805e7300894481a208017a5000e58817cc8bf60002808000ad0225308090021090001a068bf4004861fe7c0070080010f01032c800c259ecc00182e5a14004a08000e5080015105e5d100760800a851bacec81d6080011901772880665461dc01d808937c00800800e8753c194802e0c90c0000604fee400080cc24e100000480c0085ab40078080b93b00082480640800097097014806e080044501aed0811e0805215001194812e0804031001348802405ced00040080006b4730d0812c6513d800060836f8f00011480d208066410095e8804804b7f80008,
  0x81d1fd0000fc808c45aef4000a6405a80002080011502303c80d226db8000de8620ac0160080008908000a71700f5000e080226300ada88048080d5c700057882260586740026045040000a081c41d00084c8072080247901234880621d69740016080b659001008801a08404d700005c8042080002b080006b287fe10054080041b008308833a080bff30029ac80fe231548002808004d500fdf88020080a12f000fc88046080107902a6fc81025b030800740ce800006017da4000de0d766c00100800f311a24348006080075766a908806e01f114001c080030102d26480120800097059a60805a08021c70d3c5c82060912e00060586b2003ca080067922fcd480ce0800c1100389080640801d7509ed18804a081673f000124801008008ef001a0480440806ebd0012bc80048897ac000634a088000e0e13a4003031bf64003a1193b8001408f1ef1000040802e8f05a40072,
  0xbfd68d0000048028086dc91000054805608007c30584f08004080011539cf788098080864100020880a22537ec024c27e76400d60795f00608059e60000625f514000408017c9001f8c80241800b4002c08003290800709005255000608030ef003ce08088080005908000a30662110036080af6d00096c80120825c0006008004eb020280801a8d92840024088a5400820d0200000e0832e69000904807874515c0018246d6c00100808acd00042c806c0800fe9000f84801e0800dbd26f85080500807e35012eb0801608001b108001cf02c52d0060080e005000294800208014b1059e00809408027ef0013388116242b7c01541c2e7c000208001b15b1800800460c1c8006e080156700b944814864a61c00f20800269007f18813611e94400da0ac6dbf000008803c080010d08003f1047031002e094f74d00000c82a0180000db8124481ac026e24001001a1b4001a1b839800040800c9d5403c08036,
  0xafcadc002002fc9c00760800125013b308146af006c000a0deb1000560805cc90157fc81300801e17081bc4804e2507b800a2080708d000d8c81d40262440224080f12100107c800c080e4a900146c801c0af62c00084bb1d40052ace9f000140e16b8000c0800c7302ebb0800641fd9400820800d2100234080d2064e3c003e0825fbd0000a08016080145900105c806c045b6400840801feb0758048012080e1610002d0806e080f94f0002bc804608000250f57a8811608010850027a481cc7c98fc015808037010014fc804c08004090a2c0c80b0082148d0000a4810c080529700045c813814a77401aa080180700bf40800e080016f009e24801008008f508901c802a0801813001050815e080291105716c806008002cf006014801608001610182b88020080346d00e34880c008000fb080045d026a290004160140000c02389800486b4ca8001a0c7ca19000004802a97cbb00012,
  0x8000c70b5dc4800c08012b51b0654801e1458d80026080010f0149ec800408324d10008948012080b3e30090008084080298f000fd880561531b406a6cd1700001e08001013255cc803c08057af00be2c80301157c4001218a7280018d972c80038080229f0079e8800408005cf0532e0803815b050001e08470dd0003c480362e3be800340852c6900006080122c11440060113cac003808013af017e4c804e0800a8ba9cd30804c14d1c8000e080033708005ab007ead0100080446f04ffbc800c0800233006dec801203204000b63d9fdc00d20801e07076ed0815c08004a90035a880ac194a600170080909d01124081f808259d90000d083a207d1bc000a0801529013f688038cf25e8002408022b70178c0805e08001a50cbc1c80360e96b800061a055c005a08e518001a08003d1004444800a52bf900018080055d02d060802a080052f264fe4805008e0dc50000148058,
  0x5337c00660800a6304dbb080120800dbd02a7ec80500825dc005e0804f91000d50803c1865b80012080157f0f615c803004e5340032089c2bd000050805ed9ed1400180800fa102abdc800ed844c8008a201f5c00b41034fc00d637a58000080321d0005886d6c0002a0288b400d808007bb0130bc801abe43480006080ed59004eac801206cc980054080222b07237080f0080012508001910265f105bc08003d70116e8808409d7d000201f5890006412fbb8001e0c5e140026080319f024940800a080079f0433d4802a0203b800620806869013dd4801c08185cb0003fc800c080096bc1179c805c10b4840006080045d22da8080940800edb011e08801e080017501004480180fbba400060800b2d036d2080023238cc00160800ffb002430804841d1e00042080366d0007448032080077902ef18802a2ca5e400760755580096,
  0x80ebfd00413880e808001f710ca28855e0802921000d14800208061cd003598803608002d7008b34801c02cbbc0008082ea510006f481180805e9f004fec802a1360b000bc08001c901efc88016080055703359480140c3f4400e420fc74000a0802485019ed8803e065d8c001e080f563002f9080ba9d09940064080065b00278480d20804adb001230801408003290b3ff88042082d8d700016c803a0803f67009390801a096f15f00001c807e080275502b42080c6d8f3f400a8080555b0062d4803a08002e7080085f0070b10018080079d389220803805263000820832a4000608068590021608038a3dbd006f610a444003a02193000260800bb90ff89c801624f018002608019450047e480640848275000264800c2cb2e400660800a9f048ba080c808009ef0047f080e4241d780028080ed11000258803c08007c90fc300800e0802ac500ab44803c08064270056ec805e080a24700105080243d15380006,
  0x30615c002a0801d23001080800808010c9008c90801c1fc27800c608000e9033a5c800e02a130001008002390f48908014080016f02a4a8802e080238304110c80060bd42000c6080020b12decc801e1951f8008c32300000340809c2f001ba88020665b88000ccbbcc0014a0827c9d000c048378080832d007334847aa761980034080aa17003660801208000bf03af14804a08001cd00e6d8800a08004cf0073bc808c072adc0070080253d086f048024080a3e700c42c80260801a03005408802208030d700500480481111a400560804c33004ee880640808d9b005dc0804e5d55a4003e08052b1032f78805a91ace4003a539880007e072864001e08002410178088018aeb5f80050b3e7a800040e5530003c0822d110000a8808a08002e7024414803e08660eb0001e880468efdc4008a167628000c08002cf006cf0807a055984005eb96d0000a4,
  0x800017080011528ad910024080023941c7d880860807219001cf4819862dfac001e080778100b7b081c846aec0000a5a174c00a20801f0f0137b88018080066533da288030080015d02f028809e0801b2505b70c80040834fa900087c801287a77000660840abd00009c80240803d2d008034804e7d004000600805afb0009008030080025f0145e080080cd73001de0e2ee4031a08001852feba0802e0801f9704e18c8066082a84500016880080800655015f08801008004b10165d88006197b5c0014081f9f900017c800c080801d00068c806442437400ce01ad6800340800c25103bf08018c204000014080050992f0388004034c50005601b7b4005a09b61fd00001080e201c05c006608000a3133e60808008001cd137ae0808e0a245c0524085d79900004c802e08070390004e080680803e110097f080600b3f30007c08001e700a818804a086b84002a053e9000822c38ec006c,
  0x9bf7780014080100f10b590802a0802d1f00073c8028046efc001408846c004c1000047cc4674804401a9fc004808013ed00134c8036454148001001aa18001481c4a0005a0759a400340807e79017ea480b6080078d186e0880603346b8003009d6a801620800233015b0c81980911c8f000014815404554c000c080dc7b0002ac8092080010f080011b01de6100b80802a7300b1f0809e083639b0001cc804e337a18002a08221e300076c800a0800c41003ed08090080254f03159080e607247c01cc035ab400600801237013d1c80020268a8002e080e92d003f3c8054081a73b000ffc80060802e0100091880f0d0f3c801ee03fdb40294303adc00a2080008b4f9090801c08001a32b0c0880628b87c4007c0807cdb0039848074b6fa94002208006232c58908024248ad800ae081345d002a9c800e0345b000a0ca79100020080543502a1708040,
  0x800373157d3c8052c56130000608045af0214448026186dd800060804bf10011548030a15d3c0052080875b000378802c713750001608017bf08e314803e0800b99013d48807002e48800d8080009508000a701ace901080ed678053ca7bb7000a011cdf0000808041ef0009e08226080067900c62480aabafac00030141220009008002810800755006ac10018080033501663080040800b9b0055f880263d43fc00160800bcb158d908006b8ce6c002a083082d0000f0804a08026c9000e8c80ae45c34000d20510c4000a029f2800242fcac000720c1c5c00480800dcd0184d4809003198c012004721403ea218bc8006808037f300266880fa0973b4f00000c807801a9f40002119fe000121801340066080006d22c090802a061f04000c0800bdd70ae9c80060801f990032c8800a0800b9907605c808c13bfdc012a0800a7b0668888180,
  0xb5da2000180298f00006985ab4001e08007610028e880360802221002aec801008002a508002cf02634d00300809e2300027c806c0b942400120804c670009c080660801a1102612480a80801093002fc481c208002f51090e0802a080128f0015cc804e09d470036206f3d400362c3d80006604388c005a080017504060080781595f0000a08c1a5d00003c804e0801bc5007560807202befc008c08008cb111fbc802402341c014e080159700408080c0080024b007e008014a8a5c8002808013f92f4e888006080009d4a354480184e0c6c0026027700011a0a5d3c03ee0870f0003608005d10761ac801a0800c6d005d70804007461000183990600024080047f02be488012099fe4000608a36c3000018802a080013d60444c801808002b300c1a4804a11d11000060819c1f00088c8094080a2a9001ca480200f1fe4005ea93e60004202bf740044,
  0x309b4000c2595cc002c08029a7000fac800a08000e950e020805053eb4000040f34c800b008001390339e8807808047e1037828801e05866c00420800d870020f8800acd1d2400d20800059053d90804a03149c002811fe8c02a608129310045c081e60870a5100002480f22a9950001c184008003804442800061eb48c000c9add74006a0838500318c3dd4000120803701002a9c800e080224b016e8080600833d9f0001c08004080074b02d978805008028f700b558802802845800440f4c40003008005cf08009050027e100180811f3300017082280566e0006a6c3b1c000e0364300054080115900a808811a084673b00008c82d00294dc00460810159001c988012080048100a05c803c08004cd3cbed480180800dc90017c480622b92880016080059508739c805c080092511e9e4803a080436902568080480803b11000510829c048938000c,
  0x80013d4a9370805611ceb4002a08000710800097028371000408000df08002330e44990012808704005a083d57d0001b0807808012370015c080080801727016030803c08113270005c880760dfa7c004a080745d00096881e03b0228004808073f3000bc884e6c3167c003608055c90006108066081052300013c8010080011b4773cc8014080033b0977848058080007f0800665025975009c08002516b46b4801808002bd35fde480a208000c108003a905eec1004e08000ef01ee7c805408016e5003e048012082b180050081374b00359880360bc45c00060802e19000dc080280800989326a908018080b69b00aa40808a02ba7c0050369f1400be080d2fd00723080140801565003f58805812d0680086061cb4001e080b683004bd0802208000df080042d04467d0092192778005a09f184001001efb400120800b3f0d983080360801b4701c7c48006b50fc800962edc1c00c203516802a4088771b0001208018d7e9500006,
  0xaec1c00580559ec001201b108008608052ff00e2e4806a815658012c11f4f0001e080003507e8dc82ea08014331b8f80805e080188f0a82f48006080010d109d5880505e6f4800f008017950234c8820e0800c0b021cb481a408000950f0e4c801e0802a8301f60880143c6b30003c08106910001b880a254319401c2080062f06a390803008014e3008cf0801e08008e1146edc80ac2f373c0006025d70004a08030e501ffc48030100001f5514dc806c2c362c002e6b7288001a08002bd02e52c800a15d74000c008006cd04fd408110a27fa0006408199190005b88042080045d28c74c80180237840054080410b00107481dc1d6ca40270080ab010006d480480f9a24005e08026050054788074080c06500037080660625c4004c080827b000e04802a0801c8d162d0880120800bdd04c2cc800c02358c002a0803c53000e58804208b219f000054805a08b64010000308090,
  0x804bbb0007d0805a100004308000970d186d001208002a53db308803611c1a4080808000590984e48036082f5930003f08012080527300173480509087ec000a080007108000c70a8a9901a4494c10003e08041bf000d94800a0d0e00002a0800c5f0cbb14800e44b03000100802dc7000930803808000c5036b0080120806b5f00061c80062a67d000062ff33c004e08004bd00a9a880c0080028d00b608803016119800040803d6f008940802a70947c004e16ca70002a0800dd30cfec4804a13e60800fa080353b02acfc8002080031d0085708066080205f0e1b8483b410001e703beac84320dd5a800b8080180700b50880140c28c0001660f75c000208013450f9ad08064080acbd00169880480919c800060623f40012081288003608024c50b02a48020168bb40010081994b0014dc80180801051005304801208022750029888038080044901d738802808061c7007e488024080058f002be08062,
  0x6bfaf8003608366c700049484680800241084344c1cc08004d5604b9c80081cf80400a208001fdd8ac9081b401fd28002a3e6fac000808007c914acc48034081b4fd000384800e08012b9060ee0800608001510ae664800a08026ef008ac08048080504703ba308098080188f0d1e0080be505ecc01020800463229c8080120800b4700a974800808047cb0034b4800408017d520d444804232a9c0000208087350001f480040929f400620303b0006608026270fee94800408009ad00609c807a8d1b980028080d55f00043881222e70840154080017f080023b014dfd066808010af001d7480820804ea1000618802a4a1774003e0da55800189557a800520802bcd0087b4802a025f2000380849f190002508016080034700765c80c208000f102780080040800a310c7ba880380804d8d0009e88076028074000c08021490083c48012065e2000060809a4b0049ec8006082090f0006a8802c0802395008ff080c0,
  0x800815267f0082c4081e2d1000498804209ff3c00920ec770011818e8e001220809b45006e8c801c01b4d4003879e2ec0046b88f18004e3f6bc400140800dab001ba48070269e5c00620800e870025c0803c0c3ef8007e0800d81001274802a080075100eee8801e17992c00ae58e520000a885354001811253c000e08036bb02b4008028d9bc9000623c93bc00de02c69002440763980032080166906185c80d897271c00b8083c5a10000e483bc080326f0088c480be080015d0e0f7080b40803f9100a6c880ba0804d81001c2c802408007730132cc800208035dd0011688052080122b0302c4800e01b4d8002808025e10486788014080c9970017f0802a08073e7002b0c804608051350130b0810408001f703900880580800e57006918817408000b502b2f0805a08076c3000c6c802a080028d4a07488020119678008a08003a11cc2dc800c080675b00034c8042,
  0x800137baf1f4803c30653c002e125fb80026095bb8700001c800c1a1cbc002e2affa8000208008230e0b84801c080014b00d14c80080804627002c8c803608005170c016080100802cb7004200807e08011810ae324803208018072051608006bc6eac001608000df08000e30199c9001208023950061bc8002080187f02c4408012080089f14666c80a808012230018bc805208000b508000c1097f69005a080009d296094822e08041f900928885f08fe598000607d4dc00101ca46c008609a000004208000171840fc803a0800c912e32d880cc0fc6f00098402bc0000a029724001a08012c1005078800c0800305080031d0061a1001e0802629000ea4803a08004c70168f080020214f4008a08009a9001928800a08005658f837480300801fbb0cfa2c80180806c91000edc802a05f22000062eaf7c0054086f78b000024800803e3ec0094801ccc0020089afa90000948102080074f01e91080a8080221b0bfba08250,
  0x33a5000c81e38c000580740d0006e0818c890001948222019b100130072690002ac1b804000e08188c3000160802a0cdb04001c080154304cdac8020d994b400520801a7d070a1080060808a4f00776480320804aef01da40802a080413300071c8046051360005408009491311d880562f04a400160803be10034208128080158f06029082500235500018080056500d2c0806e085a8d100010c802e080059306e20880620ee604001e5e9b08002a02b73c0012080387d003eb08022081156f003564818e08001df7f0030803a12d05c002402fa3c002601c1c80012087fb0d00008c80dc109d34007a51c568003403dad0004e083ca51000264801e629778000208005c900d2c4805e080005908001c9030be90138080003508000c7075eb9022808000439e0118830c08017e1004e008434037778002e0c58740056061d50000c0a16480006,
  0x86757700004880240804a0f0034e080c60801ad5000b6480a20827c79000510827e130544004812403c005835b2b40020080178d059f8c800a7d520000180804261006390801a2c2fe4001e9112a00204080098907e42880de091814009c19b76400280803e23001dac80660800a810224e880a80800f5b59aeb88002a71bec012411c694006c05c88c00140800b9b84ce0c800c08d47c003a080009508001bb05b4a1003607f08c02c6bb7198001c4202d000380807bfd001e808126082dc8b000634812a0800527003660801208004eb01dd848054080b57900057c80308652cc006802430401a40845bcb00003481da083afeb0005d880660800a6f01ef6480283111540048029124004e66cba000c0080195b01c9e0803208002c500747480522a8b08001a080010726c30c8030080bf0b00025480284c58dc021e080015d6d4278813018e0b801a4,
  0xa5d100004427008000c03c090000e080aa95000cd4802e584628001208044d7001344802608002dd028118800a3e1264005c080006d03d19c804e02fda0003a1e5f7c005c19319c00a2120790006a09509cb00000c809c0800617019a7c81023748e000203ae5e0001e080298f01aa94810008008ad28637480660800b5d1db098803808005b3203a88807e08167cb000d1c80d0976ee40008080021d9322cc802a034cb801cc081387f0016b080805f735000ae08025bd0006c4811408016070027ec822808082d50047d480d85e70e4006408008231e0114800e39f60800ac52af10000e08c5e5700004c8024080fe750001ac80100e52cc002a0e6628004808b00b7000018803608002d70810e481d008000490d2644801c0823f530008ac808a08013d900fd5080665486ac000e0806bbd000638806c08064670097d0814202ceec005a05dc180018,
  0x810c4f00034c804e0800313c6124082101db8e0031808000df080017b040c910016080005302c7fc80025398c0002212600c0036080078d011af0802a080605f01761c803616b870002a0823a6500030c801856d66c00c206183800060ea76401fc080038f06707480120800d3f00d3e0801e0801091002db48014080022d2aedec805408001cf022d2c804e148c880564082258500017080700713d0004408027b90010a88034080026b1d75a080360802dd30006248024040c1400120815fd900037880302489e8000c08194bd0003f0803c080065500319880ce08006530d35c48006348fb0000404a98800e603e764019e08001cf3f9be0810e1fdbc4000c0af73c0040b913b4000614c220003008098f90015c0805a0312240042273b280020081dcb7001a188126081348d00027481c003903c0012a8eb9800260801c1300137c8016080025917e62085a8,
  0x802d65076e3080140800d8b0080488064080227f108600803c0800b1b18fc18802008002e30800469005e49000c079730003008000d30485f08030082403d000410803a1feccc001e03a140016a0238ac0072080041929a1b881aa0800185039b5c868a82b16000a8083336b0004d0800a0804903000534800869800c002a0209f800643b96d0001208055e70005dc802a080092b0142c8801402929000460830d97000114802a08050d5036870801a08052610002bc80180800f4d043174800a080042705a1088030080013300dc38806008c2393000018801808021fb000df8819287e67c001897b78c002c89d9f4001e0b4ca0002e080d1bd000774806e080d2830027e8830c0354b0002e08005930066cc80620800463012550804e08016af005a648004079e54001208e8f5b0000488050c44a88002808000b504e4c8802a40e54c001208008c300b1c081140804c1b00f37880560800949001c948288,
  0x94e8b900000c80960662e800b408019811106d0806e05eb74005a3d4f800010080012501a5e0803c33b05800a208009230092dc806c080033d352f8c803058332c007e0800cb9007590801803fe40005008000bf188420804020316000248c23380128ba836800101a6c88004e0800d691974fc80600229740008080042512e384801e1cc4c0001c03d428000808269bf000ff880a6080078d062b2c80140800c2500f45482bc08017e102ec2c800e04f0300034080006b080019906a0690068080980b009668802e02eeb400480320ac004e08005654fc590800808001e70fd420801808015d70ea9d080840800e87001ad8806a1704e4002c084a59d000164812a08025bd04f0c8826cab1e10003c08009e30b3c78809c097b60700002080e208022db002e4481625d5ec80096d8ca14001a080c1ff00083880543e983000100fcbd0003698f214002a,
  0x8035510004f080d2080025100c9c4801e0802069001a50819608029a701c05c8050082159f00008c805422c0ac020206eaa802ca0838aa700072c80420b3a00025a03990400120b820800fc075e9000160288cc0002b0dd00000a083d3cd00006c80600800067370e9c803ec12770001c0802e33020238803c03ed00004e0830a2b00006c8014080214f0e2424801e211c00000c089925d000028801206ada4002a08008a5af8110802ad291940154078aa4006c080134533c69c830e1f7080017808fe25d000030803808116f30021a0801c49abc80020615448009608542b10000448010080003d7f5c9c80300800acf304464804808155d50003fc8014080267b00d96c808a0db4f0009a080952700690c802a02e7280078080b015004e7880e60802659001e7480540c058690000048084080002b056e64800c02352401500800a6f0fbecc81ce08015c51e89088022,
  0x8033b90021d88284080031d052f7080060818f35000c7c80b416d414002808467110002f4807e03c4b0006e0639ac025c14dedc0068080399b0050248024494f54000a080005303b070807208004a31b52bc801a243b08004c08020270de300806c6a8b5801281f4e5800060355fc00940ff81c005a080316d000990803e080074f2e4d5c80160800ffd0cdcc88066081227b00042c803001d4240002080083f067ee8806c0c3ac000422dfaf40078098f7400160801741004ce0880009222cd0000208028080010740bf9080180800d8b37aa60800808003770491b0803408000fb12cee8803e6d1f0c0030180f7c0016186120002402c178008c080016f47cfc0801c08000e908001d30c2899000e45bc14000a0802af10030d880420825b1300060c80c213a8f0004c080011900ec8880840808911001590803201a734001208002833137c88042086aae7000194805a,
  0x183ab8006405295000901e8910008402a9180080080013901b17881ec04d7b0001608002f502a444801e2db35800480801bef0f8358808a7cdb8c006e091ea05000038802a3b358400040804e370081cc81140801e2f02688c802606648803360801edd000c3480040830ad30000cc801837cd7c000c08082330114fc802c0807ed3006344800c0801999001e64800a08053830344b880020804fb701154c809c03b17c00520800bf512f8b8801e08007eb02036480180800ac1003abc8018080b68300168c805408000b5095c94820606dc1801620800cb5004ea480580800a7b00384c800608008dd0229c880480810975000438800e35a524004c8b482c000c080039700da7c8002080071f009428801013d50802de0812e0b0008bc80300e0794003005f92400344f1694002a08005d50080d0805a06dc44001a3d43980070060e580006080413b0529748042,
  0x329a1000640683580014080044908005d5006221000c04ecb8008a0800161080019900b84d000a39c0600066080064d00732c805a0d3b60002008003b38d07a082700800cb902a10080700800d210385e080c00364e0001a0846c3100004c8022024eb8004208113390014048092726980012a0bdc3c001e18f09000146369c8004e080092f15c9bc80040819c1b0000cc800e07cc2800180802ed303974880640800053a09f5080d47aa748049c08f3d0005a08055b7001f74800808027370601dc803c1973bc00760805b4b019b18813ea2a68c014021679c005e6a27b000662f7474003c5ac57c001408019490025fc801806b144007063f7a400480801a4d004af480d21ea9e0008c0a9c11d000008801e080e9c000a037d58009c0800397004e008002064dfc001204b878004c0b1b4001dc080007f08006cd035f4902e8,
  0x800fa7074b088054080028737dd008036569964006008000ad080023b13977d00a80802ccf004bfc808402ac6c001208115630000d8806e02151400840844d7300045480420e33f0000c039fc800c431b1500114080a6cf0001f88300080044903eef8807e080486d027444804a08009ef001af880820800b2900e874806208006fb0061d0804e083fa6900028480a0088434004a04c3a00058100000b545010803c080374f0622c8801425391000a2212e94007e96dd500060083690009a6d2d14006e080004908000c197c901001e087759d0000948066080092b003638805293d3bc004201e1b000b4336df8005c5dd9f000940800bb900d69881460801d870007ac84e008257410004dc8016080103f08cd90803c6038b8005408004cd08004cf007dd1000608006fb1fb984802449956c00180801e8900d4f480180804c0100035480720802851008c588012080011b080027700e5ed00124bbcd00020,
  0x802275027ba0800802d25000100802e01008eb080420811abb00065481520801b7f000a4880ba5cb864015a10001335e2ea0808c0800af349b44880c0080009512dd6882fa2dcd4c003a0800aed01d820806209659fd000014803a084c79900004880d808001cd0cee9881ee049054002a28f6b8001809bd68007620f22c001e084c295000030802a4c10dc00060801d390078f08012019efc000c08002d708003f5005a3d006c080109102eb548006080177b00e73080740864e8012a081def100018c809208003b9006610824c0800be90199e88012ab24bc00780800fe906f98c800a08000351f149080ea73fc8c006e47b3600292042a8c00380801307006fc4808e08030a302ed1080e40827c6500010880140806869004580811a62e1fc006c08015970abbd480280801931076a7c800c100000b08001d335c3ad00180801c99002244805a19e8e800740801e2f004240802810d79000c20800e9b03c59c80e2,
  0x80220300837080600803ae1000870803e080041b0606ec801c080006d08000c50fea9d000e1c05e0005a04f28c002416970c023204260000da080077902cd1c802a0d08c8001c041640000c32adf800020c1a2c002e0250f8002c080020b080040700a4510058080042d0659408230168b2001000260a0022808308a10004b08044080103f0015e880161d47140014080c205002224809404c74c00aa090ec8010e0b90540090080090500a0e4804805fbc4003a0800ae5010578803e0800455033844806c02f3fc000c0802443000f44803a6eb1e800a2080029302ef14846a034400006a08752e300003c8014080e1ef00010480160800af100bf88800202c1ec006a100000d427200803c0800191069258800eb61454001c09cb08900000c800272037000222e3a34005a0814f45000108800209617c00a808b1b090000a48036231d58010c,
  0x88cfe90000548006a0bdb00012080650b000264800e0800d1f73f7908012c916fc00ae08001f34017b0801801f820008e0800ce33b615480320802af10008208058080538f003c90801806f780001408091850004b8809408000d3080011b0143710068d7f3e001080542f0008808002830435c0825457ba9801a208000e301d724827209df70000a08172750000cc803c0801c2d02d57c8014080479900037c80223e8ab8001a08028970030f480060800f590011f8800a1230540014080669b00305c8016080585502a4508110084f1530001f080600800aa906f13080280800083080011553b92100c80767f001240803cd101fff8800c6c60f00018241980001808001370177308008080064d1c4440803008114dd0003e080360801c1900508483b808266230001d482840801ac904c754802208000c1023838807e0810d81000e948032081c445000aa8807e7b946c00d008018eb006eac8020721aa4001c080143300c4d4802a,
  0x8077a70002a0803c0800a99019818806008000b3015c188018080e1e5000138800c080024157c1e0800601c0d400020843fbb000110800a0836bc500005480c82f790400760a050001385137500044080003d08000535c1cc900660803095017b0480d20800407ae5b18800a08008db471744803008000c10ae4d480307e55440024080025902af24802408128a1002454803208223d90011308052055fa4005c304f0403000801fe70077a4804e084b0c7000208800a0804a5d0328d480480812b350001bc806008006a3032784800c0820a11000294801e324ba0006808010fd000fb0808808110870003c080500c242000b808006ad4eb43082cc0c519800b805adc800929c6a6c00160802dd301570880241f2630003608002d7032a5480060320e8000e8112dc006a08170770020b880064d231400c208003350365f880460804fdb00c144814610268001365caf9c0008080b3810009148214,
  0x8107c3000ad4817a0800097595ce0800e0812af900047c810c080166900a68c810e08003770637b0801a0bc6fc004808054fd00049c81a86139bc00ba1ce0a8000e02d9a4011487df0c00d6031188009008000bf080033d0199c9028e080006108002ab147b1d003e08d92f5000020804c23fc5800200819033002228803c1093d0003c08004eb039608804e5df1c4008a03456800280749b8001a02ff2c004e2b06e801023477f4002808001e7014424804a08321550000e08010080003b063240811c080dcd30004e881540801a4d15af208092081068b000ab4806c080991f0008bc80700727a4004808000fb337fbc801a08001079e83c08136080004308001af0361ed002c080022320219c801c080080f0c67148012088fcdd00006080cc0800067080017f0287b9000215cd640078133d2c009605e97800cc080112d0b899083fc027bd801ec0e7e000012c38614005208002d70b84e8800c,
  0x61ba000700800047037200806e0808e0100025c80120c4d000094224d18001814ffb8000e0804eaf00056c80166406e0000208c10cd0000748016080107b04bb10822297ec6c0030080e0710002ac80360801e250aaca08198277b3002580800137080067f00ec4100ea13530c005603f5c00048080008b08001611f5911000c0800cc74653f8801e1d6cfc0022081a8ff000828806808025310164d8801e0800757008cfc81323099380024082415700016080600a6d60003405d108007e08000bf064eb4800c080373f0617c4801423c5e401de0806697001440808c3fddc800243345e0003c63fea800be0e1aec005a0b5cc80132080005304d81481b00806c5b0062c4803cc7a0f40032286d08011e0800a7f00186c83a20807c93008b68803e0805111039314801801dfcc000608023bf00172080843bab48005a0571dc000c08c32c001c,
  0x801319007280817a080179f0044bc8084080474d0013fc80d098d0cc000609697800c8381f2800700800f4d0242e8800c2c1d5000060803509001884800609f6a93000018802451a770003c16cd58001e0801c1902afe480180800977002424800e8e75700046080028d01256480722f9e800012080051504520481e808058ab0005bc800a0884e800c80877ced0000e8805e080029520cae480620815b77000b18801649c2cc00069938d00056080094f008d34800a0800ae50068d0800808034e1000c20801c08034a50007f8803008006cd1738c880fc0813fed0002d08008080408700cc4080a008006790c4f808180082204b00018083d208004270335f4801e0803c6b0009608020241d20000c1411b8000a02e1f400440c1467f00000480c60807051001ea080480222d0003c08043800422a1e8c00ac080005302a954803e0892b8d000040804c438738008c0353b00018,
  0x369740010099ff2500000c80060805e7301c908800c505a40000c10318800540800acf87b8808002081f9db0004c4804e0cd7e0002e08000970800223040c8d008087b3bc004e264788037c08002ab2dc690822e080188f001cd483ec08010252adaa48022031668005a08122ad0000cc803c08011c5004a64802c13c4ec004c0800f31003b1c8038080063d0568f48012899528000c080c8cf001c308012084eec00160800053073260800e4350c4000a080166f00909080180801ead0021008020065fc00024081d4af000118806c080075700646080400b9760005a089814f0000848110038ee40040080060d011fac829608147070015e081a24593e4003201ba480066022c540022081b14500013880440800185080048100eb61004604da9c001a053d2000044e5a78005c080007f1a8d60801c080657d012648809c080078d0027308048080387d070620809803f1d00318,
  0xd2c330002c7f0598015008148d5000238811208104a1000d7480b608000ad122de88126090495700001c800a08223150002b88006080011516a274807808005a761146c800e07de3000102b8bd000c80801a3501568081080801241007070841a0802a25020c3c80062be8500034083d5530003d880b0080015128941880160803925000744800c447fe40056025ef800160609b4000c0807019001224801e0800065786be880060802b8d001bb48014104824000ab49db0005c080076d27fc6880640800fad15e3708080080d6bd0046d0805e08004ff18300c8060099ba75000024803e08363370000c88022080132d32e65c80740800e570033f4807004926c00f808005cf08005c85020375180224080dd9b0041f0804e0800251030ecc805208004250f9e70803228000057255e4805808092ab000bac802a0806b2d00b1a8800e0802f8102473c800a1960c8000808009c7020168800c092b1000100806bbd0048308026,
  0x100002907bf84804a1584d0006c08004a918ce188012022754005e18b838062c80ecc00028081999100033080723d86840002080085141bfb88012207b0c000a0802c350074d080020b2a5c00d60804bbb027120800e080014bcd2694803c239fd40016080ca37002ee080a46272d8005408013f3000cb08022084e15700009c80080a939400302cfaa4001618000077f10708048080793f000c008012082643700012c802679ec50000c08024a1046118814e0896caf000024800e364240009a080025f12485480620802fa503338880ee0801529004d3480fe0a4e900588095c479000020809c1d98a80018080303b008068800a080076186a57c801e191778002a25533c0012065610003602e29c000c080c3d1001bfc801e080146b028ef080380800fbb00118080040ac488000e0f9f7c004c080006708000a7618aed003c0805215002ba4806228c68800ac,
  0x8000c508001af032b91000c080018512246880060805747000cec804608000c70250e08006080092501305c8032082ea330008f0803a02078400301b92ac002a072d98001a080325d01f1b4800a1398c0003c8e95d800480810d35000e88804e08074a7007cbc801ab880e800460801997006ce4802404626c004a08053150004008072080319f010bac804682a850000c04e408004e080a81d000174801e08005e70aae208032080ba53000fc480ae08161210006a0816ec38104009019538c00240a078c017808114eb000f5481f80e3e8c02fc0d036c000c2f8cc4007c0801763045b4c803e0801619001748805803c9a8009605cab40258080005902fe8c806e0887500052080055102504480260800d2b2a092080160804bd900e8bc80180d3c8c0006080094305c238805008049df0020f88012571d0c0006091928001e08005cb04823c80460800e4b1141e0807e,
  0x5844000500800e57001be0801208000c71466fc800608002e30800529004f910004c769c80012320eec00fe08041ef000bd88088080164f077e9880020815f85000d3c817e08001330204d880240805eb701bb7080361e1a4c00140c610400108d36b4000218c028003c6ae7400070080016704d160801e08019a900509480920800101535c0080d0140ee001f4080038f022c2880d20429c405403c33140006080963b00054880840832c00034080c0190001c880081580d8005a113a64000a080042700f000800c081129100391880260325b40016080065b05fd30808aa088f400120802be70120d8800c08002a5009ba0807278a16400061dd7b00030d0c95000140800e710011c88048023cf8000408bc50007e06a2fc001e0823f830001688062385d0c0036080017500977883ac0806023003bd0802a081ad1900138c807e08003f100e1008398,
  0x8176cb0000b8808808b3e9900007881d60482ec00ca08071ef0005b8820672d9cc012608017bf00110081b60815b4700322c809408043af02e3ec80360800df308580080601200c000120809e0b003384801e0f94e0007208005ad00294c801a01b838009a080015d9f89c480240800be903be8c8024071964006e8d04d8008a87ec3c00120802cff01fe50803008020e7006290822621395400c208005c908006a30028c1004636174c0006080055d009fa880920f3f94002e08e878003cc578d000621a99a4001e0a8a90004653a0cc003c08000e9016e0c805a0814b7900028882344b9ff00408ad8200000ea2e21c000436edfc00206afe5c002408029f303799c801e080099b002be88046080032b1923b4803c13ffec007a080440b0003e0806008b5a0003408010b1434748802c084220001e048efc0150080123100292c8202,
  0x80941300044080100a3f200032080125f02bb74844208006b943744881341b0a700024080215f0eff78800a2ea46c008003007c01f0078c9c0048080055d00486c804808000b30c395480aa0800851026ea08046080011b2e47fc8020097ebc004e082d629000ab8800606cb440016080007109d80080120803d4305a33c809808694b700010480185a9ab400120be178007808021590063b88034356d000024c36d38015c0800ed5004e00837402303801484238580054081f4ad000420800e082154b00058480a208000e908002bd0cc881001e080265904390480120800e3b0012e0812c083423100006880fc0800cf1019eb08120386a1000de083c41b0004c48028080007f0b46cc8026085aa99000058802e080037317e824804e0802d4d0420c080080267500034082071d0000a8802a080019951a14c801408170ff001f94804008000ad01ec84801e083a30002a08001bb01a78480120c9fa80038,
  0x84a9bd0001d4806201a098004c080037700eb8080f0051c6000662fc1b400080906bc0064080026b04e6b4802aa1f1a8000208016af010b34802abfb730001e0a9624009408021dd00a32c805a1532e800080801d4b014e88801223293c0070080011b0304bc80200801d090235348042cb3020004c0800815008808806c23f4f000660a0c1400e09473bc0046080060d1ca5388032080013746bd548084276014005a0841e8005208a9fc029603ff88002e0e5a4c003008061ff00050480568ae98004e008001518d6340800609bd2c000a0773a0002c08020b10027c8804c9052b0000203389c0016080023b018180804e388e84005a02b2f0000e166f1c007c0819f2500036c80241404e40078080298301b6e4802408000fb170d5480aa0802f6f00b5b8804008228d90008b880a874bab8005c,
  0x6aaac002008019cf01120480061217e000460800049080031d15b10d00720800cc717abd080a810d8e0001213c6bc005c0806c050002a4803a6400500026080045501a44c8660030b7401c20811bf1000500800a0801f0f001e3c801e08002e30087f080080822aed0012a08024229f28002408008dd00253080180d87a0003010c580006a071fc400720805d4f00b358805c2670100022024e04003c080036d03e61c800c086535f0001a48018080061f0af20c801e1c0710003008733090000908042020f4c008408038c901d4fc80860c783801a808e11b7000048800c08000fb03cc30802c09f890b000008810c08000c7080028104e30103b40801475262b188300081780d00049880380a9b58007c14c370000208000537236ac80180800f250665b4801e08011c3097fc0801c083e1e50000488080080002921b498803401aee00008080266f0133308048080240502d6808034080015d129b28801e,
  0xd2ecc004e08021c7006238807601a9dc003608012df003270804e01c704003201be30001208004812482048018145dec007808014b1000c5c809602638001200800305053bc081b05e91e001e624cb9c032206b3d0001e0253d4001a030e60007c08016b5020c588002053d94010008004c7010c5c80260800db702426880461794fc002a08003010bac48805c080167500328080340809ea100d0f88078052ba8001208001b717ee2480260ec518000c01cea0000c0800a7b00dad8804038dbb8000ecd53dc00c608105bb000be08022087afc900015c806008004a90159b480861000053c65170805e4cf3a4031a08003590e8160816e01a63c016e0800b6f7c6b88801208cfcc00288cdb04000c0800b7b002a5480300803ae1000bc4804e25aee000c2081767100025c80220800529003c48800c08070ff0003c0802007cc00000a,
  0x80d1e300026c8036089022900008080180800e0900151080a62133fc007e08000ef08001391404d9019e72ea2400140628b4001c0802dc70192fc8078080107b001c44811a02c6e800cc4fb03003c22b370c000a08000fb1ae9388090080b3930003a880bc0806c8f00098080460c8f94001e080038b080046301468900020801b2f169f3c802e0800d1f011148802004236800ac01b24000d2080eee100156c8038763aa4003608007cf6a22c0802e057fe400260807019000218803c481ee000be0800cfb018234811c06590c0006080595d002ea080240809fc10009088108844fa80004080202d05ee008060080281300684080de9eff3400c62230c805ac08003fd1267e0808c1aaa18001cbf79f00072db2ebc00128a15d8003e0801e01000cec800c08037d5000614802207ad90001e080125f0024fc80020802c77000910805e08009e3038064802632db0800a2,
  0x8004c7006688801673323c009608060bf002a30814408003df1beb688288080b25b006b28807a98688400240fbe6401840800d036f5f3481284f2f4c0078b441ec000608006230094488034037740002608058b50002e480c00e169400160806b800121a1f3c00440801c1300fadc804e40160000707625a0009e080066502363c80220bcb2000bc080e37d000ed8814208702400320f214000244bb2d8000c3fd9a0004e020dac0028080368b03d8cc802a080d5490001e08068080f1af002bf08154080c2e3000dc88240061ff802fc0812bad0017f0825e08002a10161d4802a048920008a08002950187cc80700800a3956931c8030241d64007208000b5025b7880420802f4d0902f480489de684005a0800e2700936080140805efd000d78802e080013d0800167232b25000608006d9209af08008159100001208003e50259f4805e080419300c420801a,
  0x8010b10033f08074139fe8011808002590d531880186fca08000e3b6344003cb17834001606e118000cad1db0002403ece80014080023b03da0080460350f4002a08007f7006ea080da15f0ac002e08004d511559080420f1cd402006975040556080036d46386080202f9c20000a08001af485454800801da3400166ed1b00026080328d001a0c8004080007f16ac3480841b3dec0042024f90005c4c2d28011a081264900022481b608026f5000728800a08233dd000534800808007cf00337c80160800df3337e18803e65d19c00060303400040080a5f700c84080e00800b93004c0080820801639010b24800208002410a0ca8808208a78c000272a4900034525f48001808035c30297a880200800409008ae8801e080300106d2f4801cc37b9c002a06c39001c4130d18004c082763d000510800e046abc00f6,
  0xe3e74000c5c7dbc008408000bf08002ef049e0d01fa080039706404081c61953e400120817e570000f082160800199035f6483c001e324001e0864a330000a8806e080e68f00014c8006080112d001f40803a08043070003cc802408042550006e4801409fba400245e9a5c000c08007f700325c8030091bc3f000014801c06384c006e1e76d800460980ac001a01bcb80004081be53000840804808000c708000df0c981100660e59a40002080035f559120809a0800cf1002394807808006fd027b1c80a4080121d001a8c801e0535d800280800ce5534a9880080806e7b000fc8804e1b403c01b0aa9074001c075264003208003a90b2e40808206009c00180800551012aa48024025b3c000208001615745408480083e219000340802e0859c210000fc80183f75e4006c08027ef011364806e08004ff06b8008036080337906eaec802e0dcb18000c50b320000608014750492248042,
  0x810a83000a0880cc080032b03384084b0080bc83000660802608010c910070c82c803066c000607b0a80006080035505fa848042057eb80030082ed050000d880063c0e34000e01be6000480800f0d082c3080d20de1fc003637ea4000a808000e5080040f05a79101004fad90001a0328cc00a68f025000180814c2d0000c08036080305500093c805c080adff00814c801208023c500d8f8805208000c73f285c802c088099300007c80363b9b9000a60800f5306a10480da4cee9000a8904340004e080050305d77c807e080099b0189f882f41309c0004843dd10002e5cf22c006003caa4001a0800977002260803608000296df85c80100803307007044808a083cd5d000540801a08084050001c4804e081b4fd000470800a04f11c007e088166b000060801e031df40038799fcc007e080135d1af1588036537ecc002436a0c4001c410094003c,
  0x488f4c00d20267480002080071f0037e4c030081a281001184802a01c400002e01cc140030080a18700d284803804d8e400041206b400200fdbc4001208038e1000ab8802e08004070800481008ff500aa080ef27005498802408653ef000230801e0832e3100006480120800f531b6b9081142b23c803829f51e400d80800d875a5f7c847008075fb000b9c809c54ab64002a0800f95020638803a032e7400361211e8003c0463b0001e1a7a74007e080071f004308803c61a940004a0800455018854801808ff9c002a0636c8001c0800449be81508002091dfc0058081dd6b000b64802c0801a89000a6c803aae7d1000120801ec5005e8c800204e868003c08040eb000730800c0803a800121f37cc0064329fc4000c0800e2f0455f48026041f78000c60c170004e080462701efdc800a08000830817e08098082a33b000070804c,
  0x15fb2c00062f7af0002a09fe64d000014806408006fd01188c800c080a4cb00042c803c293304002a4473f0001208073e7005a54805a6076680006080011b02cb2c80cc661e54004ebbb40804281ebc7804143cb78000901ea420006a0802e190006b48006080060d03858080ae0801a05001704805403c09c003044af84000c08003b302c07c804408387bf00026c802a0802cdb001c588010080016f0275588014092d20002408027ef00be18801058f81800180801fff0014b88092acfe0400160801aab001b488078080028300a5d8800819b0b80046080890b002c4c802a0800029110a188066080004308000a7060f8500a408b476f00001c8718080023300aecc814408002a100543c80240800f0d0019bc806e0802ce3000868802204b0cc001e120a38000c01d790005c2b64f8004c0518400006095b449000024800e1211f80054182470000a,
  0x80643900a68c804a336be0016e08009070a4ecc8040310d7c0020080aa6b003c1480967513b8003a046efc00481000025251ebc81c42d75ac003c18ec54011a0813bc10001a0845601f0fc00100806a75000474803601b2e800620807b3b000afc8064089115f00009c801a080065b0c0fe88004080e257001020805a04a25c000c01a60400300804739000ef480de080058f4638a880380221c80030c47ed80040080ef63002028807ad6cc3c006a0baae0001408000e31d666880464615a400660801e49002ca0802a08023c50047dc8050088664003a5b7cb8003c08001df2e170081920800aed1fee348032080022308003d1024909021c08000ef080013d0190c104c20808c5d002434802877e38c00660801ec70707a08072099276300002480060800757103ef0800e80f93c001803c1b40034d28f9400380801079001f7c8036989f60003608001a501dbf480cc,
  0x800b8900a1d0806008001b708003e50375f10162081b0d700011480ae0b57d000200280f0000a080130d0189fc805a0800595006a6880020c8d517000004807e0800ae5190dd880be5f3c1c007208022910036788128081d4170000e8800c65f0e00036034d2c002208001070800257027db1000208225b9000974800408020ed000c8480e008006cd0192f48006bdf608008a081b551000b448028080044f025be481a45c1d8c020003110c008a12da08003a0800ad92d01a4800ec1b148004e07c8ec0006166a60009608043bd0163348052082d7001160801a7d001924809a08060d900891080c60b8ac40162037da0020408047a5000ca88020c259d80016080035b03557480380800493005c6c8030110e4c00cc01a1ec00120ffe60004638db640180080065b1c5b648006080019901cdb880321fff04003008173d5002c5c800c0800b8900ebb480183c11ec0064,
  0x1814e000342fe608000208360e500007c801c18c48c003208027af00ec1880040809c67005fd08068080004703b180800a0a4e97100000c81380819c8d001194802008001cd01858c801c26ae94002a0800a9f002f1080069d002c0074080013300ebc4800608102fd000b90803c191d38002a2fa064000c08036bb01f42c8004a5cda40084499224015e049e8001fe08008e15c9fcc81a808001e7024924809e080afa3002e48807608011470151bc804a90821800220269f4006e3532d8003c08000d32f4b6080060806ddb00fcf4802e71d1f8020c080007f08003290d34e1004208008dd84cd6c803008025730d45cc8034025d64000c08014b70010d4800c28b2940032080189d165e808060a918c0002808011812917b0803e080048b01da64802e080115f00208880f008045a3035628816e082ee0d00005482d81f8f34000c080d2f10019f4801008000c504ccd4801e0741a80054,
  0x8007730a645880142b84600024908b4800780800043038f18811a887a04002e080042d005d18800e0808b2100239c80429280a8004208003010dc33c80d20fead0004602c9dc0024083f2db00030c8012080c18b00022880420813643001b8480360802e1f01e738800c080004f08000652e0591017c080581501ede8816008002390134b880380ce3c802220813a2d0004dc807e0803f91015298805a080631d004de4803c0bad9c013e02084001900803c970067e0804235093400960800ceb06d2308056041a8c000a29f8b000622fa3ac005e0800cbb02a2d080420801e0b00dc5c808608004e1003ee0800608391b700004480820801843001a708006080dee3001d7c80540820b91000144804a080069d774c3880344535a000aa080094343fc84804608000a761c80080ba49dd9c003629736000aa02155400466ae240007208000c504325482d23387b800ae76abb4037e,
  0x80bed900a0a4805a46b04801f2086b35d00003c81c408000bf7909f4801c08004930057e4811a08005b314cc408024103fc8004a080be210001fc800c080020b11672c800602594000ac3cb71800080805fa10110f8801e0924801000014808401b43c001e0802a5f073448800c63d9c0000408037750097f8807402825000220539640014080cf5500253480fa0802f830839d080601eced001021184dc000884c5ec013ea06be0019e708b4400ca08003df02799080b081bff000ae0809d3d000184801c081d4cb000204800608080210005108056080195b01f51c806c0808b07000b0c800608ccf4900004080280802cad000ed0804204f4dc013e28827000420800d4f009e1c81f4082b685000724801e08008f5002518804208301fd00040c808204eb4000300226e0008c304478003a023dfc002c112c1c01780801ab11c1b8c820a9f63d80138,
  0x801615024480800e7412d40088080035f00912c80ae0a0ae8014c01a860006437c008000c080020b022c8080122a59040014080051b0e5d6c801655786800b602e0b400300682840066081774f0004d0800a0803b5900450c806208024790531088016b2782c006808038650004648156086667900019080822f153401201a74d4031217113800081dc5a800780835cef000088809c080265301c87080040a7c5800120802b8d04d01c80a408214cf00028c82b204244801960805b010291e4800e20e49000100ffc30001e0801db315a89c8030080e72f000ef4802c7a7d64001c08034c90086c4800801f9ac002e0d3488001e5f78c400ec0800955015d4c803008021d706391c802a08715df00005080540800bb90019b8807208006230048d481ea0aa5b000960800083043e6c820a104370000820540000040e0d180096,
  0x1786cc002a9926b0001c0c85980030080068500d1888030080003519d14880c02d3318002a08002570f31a4801202a6c000c20223dc016e0800b99015860821c08088f3000208801209951a300001c800411c67c001408071cb0100dc801063c03c000613d898002410ffe00020080fe410006a08052080a06100098480120865a67000108804805ad6800120faf5c0030080597b01764c80120654600018083edd90005d0809608002d74c938c805c1aa82c00cc0800e3b06e48c800accf96000a2082b17d0000b4802a0800f170010f88048082514b00013880240800a6701d1f0800c022788004807837800900852ae300004880ce0cd27400420802327011af880ac89145001ce0800295080061f00b76d00380800185a2d12c804805791c001610000838f1a98805408022e10009c0806808005a700a9d082621b40d400fc090730f0000248032080063d00ec508028,
  0x8002c5045f3c807e0924d8000c0801cc9143e80804e080010d145ecc81dc083e5b500037c8220080f7630007ec812608127bd00012080e608001fd08008c300964500340815af30004bc800e0b27b000282d8a00005c08016db0015b8804e0801d99001274803c03868c02280801e010d8d9c815c0800c6d00553480185f5b44002e0801297003c6080540800269016068802a08006c5329a0c804408496250000f480640a2714000c04f5cc0030082b53b0001d4806008018df066bf4802c098b4c0420826424018c080006b3d654c806408046c904c314801a36d9900004080e917003f1880060806b39000bf4801e080087101f0e0800c33c6180014083bacd000520806408019b502b03880024678040468080032ba11acc801e080085d195b08800a99e9dc00a20800233030d508018c18780001854bf70001e08068ff00063c808a080045d0087008012080092b00f75c801e0800d0100d5608006080007f03defc8008,
  0xb4bcb8006e7ff8a4010201c5980034038c10001a080760f003f4c801808002ef01be5c800a0814bff001f08811a0f6fe4002c03bcb4007004185c003c08ac8ad00003c804417db2400240803aa500097c8004081c4a100039c803e07616000280800025080038f0fa7d1006256aea400520800af105b518840e04fd340068080011501675c801608006df00c090806c02f4a8007a026ddc0018080bea9000464804085e1a4002a08002f51c9680807e0803be1000b7c818e080ade7004648823adbd22c00de9ddac8001e080078b00646480460c8cd0004e309eac00860800ed100e1b8801e080276b0069a4805808008bf0621248050080737f003c148028088cc4500003c80c20ed3b800a608003292971ec81ec6a611c0020a7d2ec003008052bb00c9ac8078081f7ff0000f4800a545fa0001a034d5c0150613bac00060add400016,
  0x8015830011388028087d38000808017d5002938802a08002bd069e0c801208001c90103008028365bb000600807a1100081080183c594000960800a93010ddc809608001a32a9c1880125385cc003c04e35400081afb24002e01ae200030080011b01ec008056080bbc90014fc8046080716300268880060d54140024039d140014105be40040080052f01913481940800f470115cc83c6080443f003478803c47db200234081a6c9000998803434e27000300808ce30009f08042080059351632480240834c550000b480020800c73001fa0801049758000480a45b000a40800f25008708802208038350004a4801a0800b5d0016f080280800c0b01776081020800d6900984c80a20f10c8001e0804645001d7c804a0800463158a28804c08168d9000ab08090080022d00b490800c080189b018678802a3f6954006e09f0291000008806a0801625001074807a04330003c03059800034,
  0x80001d11d2a0805c080274d0011f8802a04f24c00ca08898000e61c43e401a20810b95001fb0804e0682a40002bee9b0003c081767d001958812008004070160a8832e08005ad00ed9c803808b6f830000148012080042d01c418800a0802c9f0055ec801a0801de1001520804008017e10164a0805a06f30c000e0cabd000ba0801979086e4c816cbc4d2c024c03f0fc000e03479000540ddfd8001e08005ab005eb480100804e1901cc44801808005c9004c748036080833f0049508008080030500686080120cc64c004061a64c0050bf3054002e3fc9c00014093518005a082a2ad0000bc809a080094f0133b080261a5964001e09af88003a2708ac001e08035e70007c8802a52af9400260804937002b1880ac14dc00002c0968d801a808003d702bab88494139930000c136e5800100cd7b800200800e3b40c7488270,
  0x829d89000d3c802e05cd90002a0db4d4003e1f1020003421dcc800440805917005ab0802808060bb01422080020801ce107bd0c800608085510018b080944f1f8800501eb0d80096301e7c00b8080044918eacc8164080015100f8ec800c592324000a78d638005a0389dc004e08069430201a8805c6e483001a214cde4005a2d4f08006608019970cfd8c804a0800481008888805a08425f50000ac813023ce4400c0080c71b008c648002031c0000c61f00040054120d8400300a1954006a08039a70716b880540dc830003232af7c004805f404014a08638e700005880dc2d93900030084f3a5000030800c3b7a980042080341900182480360803b2301cb78802ccb70b000900565d0014211316c016e080b62f000a50801e76f3a400020cecb0001e08cd74500004c801e0800ce30c4708804c,
  0x901438000c26e510008e0809815001a1c804e03d6c8003e132c1400dc08019cf001aac80da0807beb006bb0801c0800737002e68809801f418001c080004f0456f0801806ee80007e0800647005a3c8170527eb405400208ac00960a03880028348b5800e40800c251413608036080015d09a08c80180806f170065ac802408034e100e67c8032205c18002808042c5044da88014080052704fd60804201b044001c025f8c0092342d40001e5b2bbc00300eed6c00280800f53001854800208167050001f0802e08169fd00030c8072283bf0006015cb10002c081507f00191880280800fef34072880c808032e9000548803c080013d0283a08022140bec000e080bdd10004408070040860004233aa7c001e230460003617c874001e08004c7d3e798810209fb9bf00000c806c10064401f2099b28024608000a308000f15dd89d02f0,
  0x115d8c0004077a6c002c1a68e400d60800b4702f26880c608008f504d454800c02594400786352d400ce08000df60a46881306e2608017408036070796e080540800f6b00544880023b61f4001608001991b8238800c08184c7001230802c08014cb002a38800c039940003c448ec8003c08045a3004510804011db7000062c40fc00080800095d662f4801808016f900ef54802e070ab8001895155800300b830800624a33e4001003b244001a08001cf2549008028661a7000440808ac70017f88136087afbf0000548452bd9c68034c0a6c8000d20801229075b94801ad68e38004e0c90140016080095f26496080080644f00012087134d0000648004080006b3727d4801a08007b5005d70802201f0ec002c080497300064c800c0807fc900024480340816343001f8c80060801dd70059b8800608155290005f4800e08122890014e0800c,
  0x6c164004208000c7220498804008041090008b8800e0903740004080067f4c041c801e150e58006202d974000c080037300e834815008008713020fc81360803bd70004e082040800c6d0112f88114523d7000aa26ea4400700800be10016d48186080002b08003771700d1013808070570005408056bf2ad4001e481e58007808f2fab000028801c080364f040a70802c0801cb70ea838800c080386f029240806a080259f0030848078080cc61001be48002573e78007808223c3000068801e081244b002ffc800c0534dc005e0800f2501fb18809220b604003002782c003a08000130ef10080ae0801c2b0408cc81e80800fd9008dd4813e080085300d408819c0800655003120804e02162400187fe084000e0ae5c8001808073c10014d880240800281080035b0059c100160563c4009842fbd400d208010af01fe40831e080003b32c15cc09408000e5015c9c8042080061f11518880182997480002,
  0x8003010f00a8801e08001fd00a854801e02e740008a02da1400de0756f000120803a5b019adc80c60802065001bc0806eba01fc0004080009701ed74801210b73800300833061000108805408021f5111090815c08000df08001510699d900720800b3f0128dc803602ea2800e00802a97002b188060080217d0025288108019ad8001e0826b3f00028c821c0801e0700301480461bcd98000c08016ed072000802403b1780014080074b007f30803008044f90008b0800408031ed00049880060655d400960801223416bb0806e081e74000c0800b6501741c8028080c22f0008ac801e0800065080009d81a0b10044025d6800407cd538009c08005e764d490804208001eb0800241056de5019e05c430027004d91000b6080c0d700585482ac08061870008ec8132a35d48003a080115f00147c800c020a0c006040e2640014a2f6ac000a080001708001250b54a100b408015490d9d28808005fb780006,
  0x80004708001df0a6bf1014008000e908001f700f8910034080009708000d303595900625b3ab4002a08009550133d080300837b07000130803c080164f044998803c04ea000018084bf530000d0808a0ebce4006c03ec44029834e27c002a080085d00cba080380c7e700016081c1170000cc803c17a24c001e0800d81002070802008208c9000670802202c964001a08023f309c3c880d60804c5700174c80de78e5b001340ebec8036ababb74004208004250bfb50801a08000fb01c274804e36d46000420354c400420805e45004d1880ba0831bfb0007e480de0800d2d0060e88118d677d800063b4b1c000608000df04c92080302b0080009823f5d0001205e7440030035444014401cb7c010e084cfd5000238806c08002cf929cb0800a0800d210d689c802a1fe0d800244c7520001e08005651a82cc802606342800820810e1d00372c80860804e910024888028,
  0x51fe20013008052430084c08336084654002408445a900003c8008048124000479f86c00800929151000014835a231ac000040807c49000f18806e17c264000c5f5afc01365d4c6800140804a89004e10801e01e914000a0800251b4b6a08012080051101d21480a208652bd0000a88038958c88000a43c3bc001e0809f91000708802c080223900896080120802d7103f5e483fa080040707a6e8816a080550d0008748052099330005408024b5027438803808002cf005af8800637c094001608001f3043c80803c08037df04b828835c081dce1001430802808008cb054c0080560801f39000eb480460800529015be880061e617400560259900004080940100a78880f801ebf8006c25b5c000180802ea501795080060800e7500448480160637980008081442500359880644fce00008608155f500019c800408007cf002124813a2551a8022c0fca200168,
  0x277740006080ca090029e8801e0800aa9001ca4804e9314100008080a3e70004608012d974a40016204bd0001e02ea7c0054080797300eb44800e0a2e30005a08005db01940c81180800fad10ff8c800c082c4ad00021c805470b054002608002e305d920800c234d48016c089e05f000030805c080e84b001f18802808000710225d8803631dc1c0018093639700000c800c61e6e4000e07385800d839d5c8020803b088012e04246c041a0800a97001588800c9f08b000460801f91001e24800647c0e8008057f9c80010081a7850010f880140800ad94f63f08010080040908004fd007cb1000c09bcee7000018803208021dd00703480580860d2100021c810208027a70009c080602a6900001e080299b000624803604df88003e08003771f7354801c6fed240042080004908001190370e1006c01be5801280203980066151d8c005e571cb00068,
  0x8010030021f0804e080384b00591c8014cd2eb4002a334d080004080033d02ae70805a3fba84000c0800cc7035a84802a04a070002a01a97c002408002ef00963c800c2381f4006c0b0d24004e0803ca7000498801486288000be08047cb002eec8014ad7a5400c4080015100b4e481a00836dbb000424822e27aa9800180dc9b8002e081a95d00024c805a08006a3009c78803801f4f8000409ff000068019a30001e82021401ae0800c73036048811036c638007e05251c0016080058f00eaf081560800b15082b0c8042080089b0410a0802a542a8401a68e7a80013c0413e8019e08090250002dc8036052ce0003e0d4cec00041eac5c000e0800eb7005cc0800a02ad2c003e0ef8d0001214c584000c08001a519ab54801e246e180018ab9608019e4b79c406300813e7d00089c804c,
  0x8003f12ede54802855074c00a88a330c009808004c1c1cb5c86a8bd32b4002201cb180006080636d00273c8048081e8dd000384800820430400060a34b00006b7b114001e080005908000fb12180900720801181004624816c21defc001808c73c000801c82c003c15cc6400220630f0008a08004d503a824808a08ec3800440800949a7122080844e0cc8006432f910004e0f330c002a08001990b50e0800c0800bb9008b6880120806c970015548084080064d008e7480b0062a6400280807d59005004803608002cf0099008066080007123ee54807e9590e8002c3fd760045c690028026a0801d7500a57c800676c538004e08076f10023fc808873809c003c0402b4003c1ccd7c017608011d1001dc0816008000e9120f00801e08036b90089c4800602e158000808746510000e8800c080374f0377308016080099b871854802a,
  0x841903000524805e324f78003218b93c00a008158c30001d483bc080468d01627c8060081a94d0002ec80d887f9c4000c040dd4004e20dc58000401d730003c080a6910005588056081da9d000104802a0803cf7001288800c080013301d9e0806a251c64003c019cbc004a0800119a2dac08022179fdc005c083e30b00035c8016080018d04a1d8800c080f5830004808008084e0f10001108016083a51d00063c806c237c6c004e08004930c1e30800c260ce8001e9d4f6400480a3189900000c805a080cf550006d88072157a6402de080055d8091b8811e0803feb00b91c80860a1b95d00001080fa082a41f0007ec8006741e70025a0800dfd43768c80d6081402f000150815208043eb006bfc803a436908000e083a6f3000044804634c6b0001808000d3bdd200800c03fe580054077940000e08001b100ed34800c0b93d4000a0959e8005c0804111002140802a,
  0x800e8700567483f029911c00480b6b640018040e74002808009c701077c802a080006d16125080440804b13003d88800428458000960800755001e6c8044021f5c0030080768b00064480420800e57068528804c080ed650000f080300803c0d0005d0804a1b745400346fd3d4003008085510028a4800c08003739c6eac8036080359904f2f08104080059f21198883c00800a576779f8800408000c5103f80803e082ad0100092c8022105fc00002262b7c002808003df03b844805002dfdc00b803c7a4008a086a48002a08001cd524cdc80360817b850000d8803e43671400d00808e150008dc800c0800d2110feb480300847be500027c80420800175155550806c080042508f50880120800053080031d043fbd001808018e500093c8012080259702982080440865aeb000028805420d6700028080d0150083a08032644df400600801039004934800a79849800a2076e9c007408010f100122c8384,
  0x264cdc013c08058c1000a8c80bc0802f83000c64803608002f98320408048085a30100011081de081aebd000774807a31bf8000c43769c8004e085e3330001448090412254002a0801d230e75e8800e0800b4704d08c802a8175b800769da4b40354080083f2fd294800208014cb1488a08006080bbdb001ccc80103ede34004408023c501792c820a0803f67006b1880780212a8024c22847001600a3d70001208000c508000e5017695000c0809e330008dc803c08159130027e4806e971540001808059d10075108010083fd000421002fc000203de5800a0177af8000820d8980076db6fcc00140804c610005a4807208019fd177fe0815062a6800022083652f00066c800c63705c00a80809733000c0c817ad9eae001b0080002519cc80803c01e858003218cb0c0010080006108000b30334a5008c080510b000fa480708393ac00f879a4a40024,
  0x854bfb00017084f008006176dac10800c0327a8001ec0f954003272b618003c0800df31c0480804e0803191001bf4802e0801a210011e88036692afc001408008c300b7ec80f60ed4d80010080123105dc78800e08055e7006614801e08028070008f0807208050b700317c8028103f8c005ca1278c004e31d61800de02af9400542e882c0028321a5c01b2080101f001370800c07c358000a280f14007a03c4700070080008b06e130807808001cd249600803603867c00841d9dcc001e080112d06dfb08026035a4c00700800191010914838c0805189000bb4806408008ef265194800c080a3e5009f24803e175970024a05b3a4016408002f50546bc800408024430e613c802a08001eb08e1e880680b0138000a080264b1064c48012564750003208006830025f4803c02a5b4007e080026519f378800a90c2c4000e080312d04ec388066,
  0x8001cd03ef38809a08900f700006c8006080096b2418d880320889b5d0000f480420801367001720807c0888a8000e080042d007984802e1df6d000860847f830000ac80a004e59400e036f1c4026202a9600008086e7bb000050803c0800a6105c4b880220800e2f00b3f480725dddd0000619023c002479802400f80803509004dfc8478080132700798c809c02132400240b53d400320801d63000a48801e0e7724004e08c200004c0800089080011b07f3f9001a08013ff0200a4802e08006fd0d5a98803248628c00360800329010538800608003d1004c7c80360234d000420800a7f0260fc80040808d79000ccc80360806fd300190880660802ba3014c1c802008002092509e4805235779802308b0a18000a0800fa3027a448018045c24000633ee08001208001bb0375548006b0bae800206d2e78017e2d7284012c078fcc00f007977c0002,
  0x80396b0005ec80600801ab900b1d48006080585d01a810800408b64a30000a8808c082630300031080960bf884b0000048010080002f08001c1104b2d004a024470002e030624000e0813c8001c02f04000660800aed0168fc805a0833995000240801a2225cc00a81ec85c00ae2660e0003027010000a8082188f00013080845a5cf8005e2fccc4006e0802905013250804608336a9000894816208007db6021c080f6080074b5b25dc82484b6ca400b416e1dc009a23c98800de080044501c43480c60803f8b03e220811a0939aa100000c80140d8d04005ad72310000a080d8fb007efc80440adaa4002a22ffa0002408000e30ae1288040a04d4800720804fa900f5f4811c08007e100221c8238083f6d90001a4808c65f6e4000c080044f075424804e080c2e30001408004080089f69fb88804a080544900190c80820ccc60016834d7f0014608013d920ed84801e,
  0x81f13b000ac0802208003c72466cc800808049370029a480dc0801eef00396c808a080738500066083f209094ef00001c800c0800c0b2013a48016080238f002fb8800c02dea00014729658007808001a30143688018080025f2880f88022080c37100315c806608165b9001398806c080017bd4f370802a1d148c00120802f83064e188030080061766a5a880f008002930c00a880cc5b2f6000302b5900001a036d7c00cc08000ad0318648012080009705159081063642fc023a080072700d65080440801cb5002198801e1ab814008a0802c69006ae880160806c5f009d4480e00802fdd0872cc804e0800557006cb081d8080028308006d900a98101e8a329700042949acc00180806b230028f4800a12fb2800b6093fb7700003480041a567400660803ebf000f78800e0803d21002b4c800a0825d39000fd880320800eef05a72480280801835007e3c82400800493016404808430f48c0032021e4801fc21fa200152,
  0x4555d4000e0804fa50004f080ac08063b30003d8806208057470004ac84360800f251d57b880da08108110021f4808208000b303e430818c080033b05923882ee080157d00294c805414db7c006808006a3426334801008002e32e770c800e060d48002a081ae51000f1c801c022b240006d73a900020080029512557080280802fab01ffe080c8028690000c07d2e8000c06ef60000a0808b090001d480182a3dbc001408095e90035248022150870004847286000c850c150027a608424001408020e707ba1c80060800dd5003c5881320803fbf0005b4800a02cf100008080116308626080ba08020ed0053bc806408005b3002cdc80c20800191022ea082ac0218f802640284c0001c0805a5b011568803208006cd0033d4802eb74ba8002a6c7014001e08044fb0056b8800802bfa8001608018c7232d648012080820700bf58800608ea64007208a08950000d88014,
  0x80018d085500800c0800f2900a2a88048080a247002a18801e0800d0f200c1c80424e77b800061fef6c00c2033f0800181f5ff800480394d800126368440016080166900f64880420800a8102045480620803a630007f0802e080103d041fc4807208011a104e3f08006080087145519c807e080049d00e80880020820f6900022c82dc08068030016048546080003b080009d9d39a100f624f1e4003c08001191a8c048070a1a42c00424bdcf80006081568300018c80242463b4001e080015d00d3688012478c7400020819c390000a08034080022d02d138802a08003590239f4800602b0980032080062b9e31bc800a18e160005a080005944c334800e054c5000100801f0f0015908036081836500009c802c2c503c002801a13c000c081321f0001a4802a05acf0004808048ef018660800808001cf0e4350807625542c003608007b5c2da38800608012793b7504802a0801a7b011da88006,
  0x8011c5001620808008745670000e080060864a1d0000bc8060d94ca40040083386b0008c4800e77d59800120800e7d00463c803c3fbdbc001608003b3022350805605d2ec0088080013d0800259012c55001a0801a11009c408034463e1800060b17a400740e375c003a080052752cc508294081b1c300010881ca08004e103df04802a080271900106080480466d0016608fa3c00ba032d900018080040f00d320804e2a365400260811c03001d6880160b96f4007208000970347b8800804c67800422367640090398ccc007808000ef1063f4805a080063d0c3a10807e504824000a083c24d000480800c080032b005f28800c080028d00dcb08078d3c26000320803a1301a764806603a33003a2448b34056a08005151813e8805a59626c000a0800fb50179d08012704ebc002a02d168000c08293c50005408026080065b005744800a0252600030,
  0x44040008c0287380072080b3f9000ac4804802e964001203b810000a16ea8c0048040524002c0aab840036d0d8a800b808021dd0742c8801e080637f0004bc82188297840414080363700082c806021464c004803898c002208002b3c0b1f0805a17b4dc001a08022210021e8803a5ac7a40078080555100c50481a608031f702d6b88160080206503d66880120800cf701ff2c8086173998003a371484002a080009d3c5ac08050080399100736080220843b1f0000848002163708001630cedc00b0080009d080013905aefd002ab982c8002808086cf003c7880780821e93000078804e1ba34400e009649ab00002c80fc01a2c4045c0899db5000104809a080127d0011288018137a78002a903fe4002ac5a060008a2ff45400c0080080f01c7f4804e08000bf03d1d0801e080be5b0002948054080132d02a6cc806c2ec38c002a,
  0x8004cf02455880060803b1b008664809016817400248424b4004a08650170000d084fc03b2980038c42c2800580800b6f4b325880ae080032904b27c80080805d1900033480220803055003f188018185fe8000208000c7a2961c80304dd28400280800ae50131c480fc098274003e08002e385de90802aa59ba400220804e0b00be08801e8e5f0c004206c3d8006e58e2bc007c3e39ac0068091f94d00003480dc08010b10f4aac84ca172d080024273c20001e07f45c001c080038b26e074807802177400420838f6b0002e8803e080010d09176c80a00846eb900029480aa1bf1e8004e083a6a900040c80600b87a2d00000480280800a1301535480b041f4ec00ee080044305d180802408037f70020e8807e02862c00c608002691b4530800e1341a4003a080016f018f608078025e9001ce0503dc00020806f83007ff0801227352c0016,
  0x8074a7009548802202dc54007a080090701ea90804003add000ba0806c5b00315c80861e8f50001e9c7204006608349210000c8800a0800b0323d0fc803e080222b0017f8802e3ce70c01b20b2dd80042dacb1c00780804f09000314800a0a683000480801b3109c900808c080014b9e4e68818608e9065000064800c08007b5011c0c800a0801e3d179f70801e793be40074b8abe401a4019ef404a2081f6750003008012080020b0800277008c050012090b28000e0c13fbd0000048012080783d003fc8801008038050064f8806808000a30c8468800a08051f5001ddc800608038c500d6f8803e0800cbb460f3c803608006ad028b80803c08000d30aacd8801c084dae30003f080062ccf64002a08036b9035250805a084fb6700003c8048080458f007c5c80123199f802a203c274001208006df002ea0802a08004bd003194800a118c680014080089f002e108058080823f000c60800808008bf00ded0801c,
  0x80019108005510094bd00f69e9ce8002a0844d0100030c800203c710007e02343400480385cc00580458dc0056019c78008236e274004a080bf4d002ed08004080681101ef188024161460001e080c80300024c81640805b01012af480060862d71000190801c080e323000318806603a6ec006e567bb000de06215c011e823e780024080035f0d0dd0834205def401da712c38021c1086c00014080317300b618800c1fc88000361442e40060084d23f0000948102080172300c8b0806a0824e7100006c803808049e501079c80041b8904000c0670d40068101a4c006cb8f714006c0de6ac0012020e580064080175d20448080d808007db31ff5080960801ac900228c8012187f8000960801f7500705c80f88a337401d84f344c015e02751801361ad0b400de080015d010c50817c08089cf000ab88018,
  0x804c0101bcd4800a39f810002a091f8c00264ee4b0007c0f9828009647181c002003ab8c00060801f91008fc0805801d490000e083534006402b43400ba03e80801380800d03387f4880a40801d3f01598081da080046300485c801815df040066082fe490001f08042080183b00166c803622df20040c08230cf000078803c1fc890005c1a73e8004608001a37712dc804e05e290002c0800727002498802e080006d0800089457fa500cc229974000e5e9dd800dc080009d086c7080540314280038081333d000508802808006551a1078800c05cc100062085fecf0000f480420824df3000098806c080019908006f100c131001c080060700b29880a208097c30005348050024b54002e080012502a3d88054579b10008408004c716453884b8082fc7d0002c8806c3bfec002700800af30018208010080536300f3c0803c084afe3000168800c08010a3025fb0801e,
  0x1fa77c003c0b6dbc026408040f700197c8058b675ac0038080d6550028f4800a2638080020080e257001ec880ee02499c00d808095cf001b0c81d4080143b0343d480561cfb0800361612240012ba79a8004e5d784c035809636c008c8b96b400280800c8301cbb4803608f0611000048800e0ca5ac002a080595d0004e880040e133000480d9080009606b9040018080056590b46c80242b91ac003e030e2000d80f3770013268014400f00800595881434802e080652f001b308012082218f00011480382180ec001e080707900824080543c58a8003c14cf600010081228f00120080bc02acc8004208079cd009a7c8042080244d0015808114080004f23bec881e4addcf00132080158f00378c800e08000fb08001c1043c31001c6b4fd800300800a3d091488832c0802f4d0621a0815a080201d000edc804a0819e310008a880ba,
  0x70abc0004e083dfaf0003dc8018aa6b040028081c30d0009fc800c0800b47005f4c80240e4444002a0801115000cf0800208002ab005edc84f20800acf5a87c88148098d60100001882f01ff5b800cc02d10000280803bc3010a108044426658001e4124ec00160800c41004bc080120800ceb001d7c80d80ace18700000c800c0f4254000c02a324006e0809ba7009260800a01f05c006e2179700016393b4c00080850d1300002c800607dfd8002209ba68700000c801e0207480134080036d19b2c0805255b42c03f808034630070b48004080028745771c801208022670456008030712ce0002a08001f30078b4800208017270282e880100876099000108800e15b5dc00b4080041b04dc5c800c080618b00cd5480220800fb51f9ea8832a08010930e8914800c080013d2d1914801e0592e0000e0803d1b001e34802e087e09d0000788020072008005a01ce1400b4,
  0x80056517928c808063b71c00a213061806ae08076c30007dc810008006fb00d7f48024afe8f40038080141b2df1f480040800a7b001e84801e56ee00002408007bb003048801e1bb3f4003e08003a90205008084393368000403ba30002c097808003a0818aa3000654805408075910091bc801a068df8000a080090704a754804e0800d3f010398803808004d506bcc8805e08007090226bc803221381800ba97c3340028080005908000d3148075010a1b40900064080319f003138803002f1d801dc474a9003e2174f8401be04f930002208005c91d28cc8084084965700003c80121235a00036080da0f001f8c800c0800cc70021e48024080003d08000834b846d001208226610003f080200800a63426350806409049800bc0801a2d00ab70802401d758004e01f154004caf31dc002406159c0018080028d09e454800e2d45a000060c5194002a,
  0x180000dbbccb4807e08065a10005f0800c0c8458004e08058c70011bc8048093f340012158f38004608df0b500003c80180801b311769dc8042080089b22fe4880204a9608007601d7cc000e08001e707bb80809a208d7c0060080006d08000bf041215006c0800125234654802608f818900002880340800b9b1ff80080b0060da000b401b8f8021c1dcb00008808000950800397044f1102f603851c01ba08089950005d0800e08001f304d10480107595dc006208033a302b2d08058aa47e002602fc0e0002241667c002605d890001c07b34800061738bc001e0255f00032080554f0004b4801c080028d90774c800208089c300685080600808ff9008e30801c5beb28000e1f9d6c002e2c4f00007a4f67e40046080efc300348080901615e000440a5698003a0800089464a2480aa0805d6d00587080dc073c08002c27620000b2,
  0x800fb3001b7c8076d41e58003208043cf01857480300a40a4001608001fd22ae98800c08004c101bb108032cc6c5c004808003cb09328480822461c8001a0975a4002a36de5000ee03053400860802ae3027d1880b8424a58002c0801a2f00e8c0803008011a5285820804e01c0c4002a0810a83002530800a082cb1b0006cc824608002a561743080f09633f003d4279928005871743800540808861003c30808c051128000605fd3400b412bdbc001208036cd0025c0804805249000280311a0005c0bc9c8001c08014751d14b0800c08006ad0099788042080038f032304804a0800a1f023440800627b074002a186e6000480dc85000340801871176ec880e008013af00c0b880100f9dc8007e3820d4007a97469806d6c4b0cc010e11a2d000500800e1d00c3b0804c080260f029418802408004252ff3708032,
  0x80a11b000188802a028a7400302ac154031e0802ce301e1b881680ba338002aaaa5a4001008006ad21c2ac801403718400040800f9507e5948020080b7cb000ac480880825ac90001a480200b3d34001603dbd8004e08aa2d9000024823608003cb00bf8081ea0833de50003e480ba0794e80012080dea7000144800608000bf07477880a20800133080013702dce500981d841400ca080003bb0e80080f808001910858d0817803576000de080138706de8480080294a4001088aed4001408030010004dc806c0803a790023fc800c08214d3000ebc8036081dd8b0012508006083abbb0002a48012080c437000880804601fe6c003e038138001eaebc1400b8080419301e5ac83200624d4005aa8d4f800469c1794000e08009fd00c4d08064080982f0004f882940802e3f0656408314080027708005f300fde9000a48c204006e080156520357880401b68e800420800d1f1877ac8020,
  0x800d2b10da8880220803df3007944801808431330000fc800608034bb005b9880180804445000cd8801e08230f900105c80841505f400900886bf7000054801e714a980024087bf310000f0804a4bcbe4007e080006b4114008028024f9000e6229a84014a327c100382085dac000c02d30c00200802bbd00120480960808bf70039b880101afef8001e0800d8500e9dc804a080368b000d78801226ab2400126aa390009a2631240048080aa3900b9ac811c0802eb105fda4801608000650265988062081370f001a2480a60392b8007408006fb01b0d081ae091190500003c802a080119b082a40805a2ce7ac003045a8e4002a01ff0800080813705003188802801a83800c2023bb401ea0800b11665d6082b808008cb0eae7080fe08a6643000034802e0814059000168800ec348f400044b7e84003c3d6af4001e0802849000900800e1be854001e,
  0xdc01ac001a08000b52e4680802808191dd000510805c040a38002a080068519f25c802808141b90005ac802608003a903c2a8804e0508dc00044dcea40074cf3a0c001e7b24400072080e93300064c800c01deb4003a08006f700279080322f81e4003a05db8800d48eaf90000a0802665014f1c8014302404005a5f9ea00106081605500023480ea080011b04620080b03ed62001660803a5b0019a48038081a3f500010c802a081638b0004108018c596e000220989af9000024801808004d50055448096080008b02c3408008190a500016080051b4b1f1481700420a403a20805fcf00082081207e14600060080061107e3208024080092506cef8801c08001f301b96080423f486c0024080b9990004ec800e092da75000038804c08000fb00e6a08020080ba070013a0806a080095926655c8042440ad8005a2efefc00180800ad96536f480fe0237680120,
  0x800ce5006a3c80189bb9c4008a0343f0015408017e104d4188026d606c4001608000bf018510800c1de008000808006f7005de8803a596c4c00380800d551f86ac80820419a0002c09c861d00000880400800e6b0b8f0885d202170c001c08269ed00047480e40815ae70002ac804213926000121afa9c004e08000952198a0806208065ff0054f48036555170011a080006d05469480a6080b98300159080c8080e91700262080180802a6b005210800a080064d00c9fc805a0826779000108805a0800107080046902ef75004e0cbd7800020299bc000a0807b9b001bc0800ed11e84001e39ea58000c1229b0000c0800841062038802a044b1c00d608018351434d8800208011450056cc801c2c613c003e0807a05011f8080280c30f00110080215b01b3708232080017b037fec80140807877000614856e0688c80030205068007e0d47e4001a0810a8f0007e880b2,
  0x8009e30022d8803a01d4e400900807f31000d2c8032026ae0000c0802291006f288004080002b061200807a2ddc3c02640810e89000a94812a0800f0d085890803c715188002003e42800340803095010530806208103cd00028481c20807eeb00ee2880e2080082109627c82e4081bfb90010b4806402eee400180cca5c000c01f614001208013bb1a9598806664b0fc00420b899800020a1104008a1450a00004080082904ca58801a97005400160b8b480008098117d00002880f4083f5f900030080140ad372b000008813e098fddb00001c8076080107b005eb081940802773065fc884600827f9d0001388008878848005808004eb0170e880083927e800be083d9b50004bc80c00aed44003e06634001667c83b4000c01dea4001e0800029080002f284461001e080aae9001cec800808010f3336184801e1efe38009408004a301ed508032045ecc003c,
  0x80973300119c803a1f6308004e0e3364001808002bd01b48c807e08014b71ec3f081c42ad498001e1133cc00100800029078bac8056922f60001e1c090c000a47673000180811b310033608020080027794f8e0805a5fdebc00960bdb0000126f4bac02580493e40246082ee710000a08058b8b390002c0802263008698801604e75c000625b2a0002a03f42c00444a4674001e080006d08001c90bd179002a0805315002b64801c080030100d674801eaa7a800054081b3ef0002e88078080052900742881340813379003b80817e08036bb003d8c815c565254003c08017270270cc80200800119021b6c801e08060110094d8803a06e25c0060056b8c00680811b670047b480480803745016b2c80f40801a23000b3483c008000bf08002e70a8865003208006110ae008800406a050000237b674007886f96c008a08011e70111f8805203849c0056,
  0x2bafe4003c6ccfa4001c17145c001208002b3cb1ca88108080114714a948805c0800f31086ad0806a02e3ec000e0800a6300380080104b8ca000023fe0a400d201e508001004d808002008148e7000c58803c080028308e760805a215b9c0016080008908002691b85810074080128f0017c880a2080085f00bc0c81ea0800727120480804e03a92c00141457ec00700800e1d185a24806208172b700045881ec0238c001020a7654017408010930bfb6c813e3f41a800061254ac007c0395c400d8081317b00237c802404e3cc00e4ce72f4000c08112a5000744804e08000ef6ad3a08074b21188001e08045c7000ed480240a184c0040080074f0b625c80180800125080061f015f6d006844e2bc0016080067f0673c880060779ac002a080025100d398802a080099b39f4ec807e080247d000f78814c08008e1133c0083dc29f47801bc0286500032,
  0x37fb40016174a380020080010d1bdf188004080564b00090080600803413009e408014080cedd00014880ea11608c014a080089f03265081ea08002e312e82c818808030c700094c809008a053d00004c8006025ee0001e06a144001208046090022c08064a572a8011a0800851db0dbc80201576fc0010080280d0015b48006490f68009c08011e70023a082fa03111c0024080008b080011533c72d000656a4080008087518006a080008902a39c804208007c900e6d080ea08002d703531c828a13a6a800f6a6559c004e080002914bd808064080664701a3e8801a40d5fc005e01c338003e0800827004004805ea69e30000c0801b830390a880b6080d9a500164c809c223ec40078082376b00057480be08000c7131088800e0933dbf00001c803008113c00520804031012c1880980800e1700443880c408099cd002c10812008bb2af00003081aa080041b2688b4847a080031d095178803e,
  0x81ab8d0000ec80b4080fdb700349c8280081a597000ffc818c08001a33bfde4802a080059f0403b0803e080134f002d7480189be094001e080006113afa8800c0801b6b19d6b080dc0800eed0043f880aa2f16c402aa080063d01b390805c9f1c48003008005170048b8800a08080d70012248042140700006e09a8ea300001c80ca0267f0001402a3c800580801d69003378800e08002e7004d2c80100800de70b343c807212f858000699b334007208000c519b82880020ed04c001208023bf079780805a080009d080015b0c7565002a277ac80054042e30002a08090c50018ec804001d2d4009e081c5ad0007c0804208007090442fc800606cfb000280d3f2003500869ba5000040813608e33bd0000248032029a5000580800665169a40802608009f5019e34802a1c1420007008043ed04884080ba598d7c026408006179901ec800c08015830010d48032066a88004e1c889c003c,
  0x80065b01bb28802c03b8c0002a0206e4020e08002410c7bf081a646070c001208004550ebbe080281914f000cc1e754800a805a138006005986801bcb76b10012e03588400180801ab10df7848018081ce190004f4805a216580022805819000283f4b60001a16475c002808040bd002454801e080001d0800199084121001408eb980052c8163c0026085e94b000118805a4e07dc019c080946d0056c4801e095ca0006cc2e548002c080a3fd0049d0801034107000aa08424bd000424828cc1d73c02be080024b014088801402df8000360800089080044303aea5002a0804ccd02ef4080041a4558000e04a00c00702a3dd4000e855ee000cc08005d5002db880b804c128001e7d091c00020801c330013b880185e05f800521d75f400265c007800ac950a6000360800623b8dd8480c8,
  0x681d800da66eaa4005a08004810107208022080039702bc2c801405efcc001221e09000760800935047cac804e0800011080008338161902be080005908e404840a080504700bfd8808a0a4654001606124800143e04d00040080906d0006308042089c517000084802c0e744c0006080da0b00041880220bc1fc002c082665f0005a48046080006b08001252b47c100aa0800a930d5adc80165dbdc0001a080107b0296e48046080048bda5980802c02342800540800eef58d380801852367000100804ad5000510801e080026902aec481da082e47700024080d20309b4004e080013708001cd0bc701006808020e70017f080b40801613004618848410a7c0005a081520500021c805419308c01dc08089630001cc804e0d7450000c080052f082ca8803608d394006c0c27d5300000480120801733001810803a16db5c000208008e905b5b8816c0811e570035408008d23ef000282408a00024,
  0xea3a80026082cd8b0001c480fc4c5b6c0388164ba4007e08007f7196f68805408005f302c550847c2cb1780060b949080006394b340042080a27d00039880780801d8700bd3880340801e01059eb080504270f000340800c2584a4288018080443f002a18801a0806c7701ac2c801c08002dd01293c8008c75bb4002808000d34699d4801e080134908acf08062081503d00205c800a080094d001ed8803e651cc4000408001f300968480f6080026b08007e1006979006c0b7d50003e0801e2b000b2c8094080068301f07480380650740018da22f40024085c83100002c8046080071f01b048838a0802c0f00b9648242080f8770006a080840801a6b01c0e880b2bfc484000e06149800d20801ad5009b84805808143290000b480205f91c4001e0802dd3000b78807e22d93c000a071028006ebcde24001062fd0c005acd3308002c0819d8f001e7080786875c0007c,
  0x800581c1fe50802211dd4400381bcb6c00f004c36c00060802f4b005ed0803608066cd000df4802a155bd000221ccbb40024cd0d340044080f6ad00128c801008072fd000fcc8056080006508000897e0c710084a2b618002a6ed1ac005408013d90a663480220800c5b11725880140871db50001a0803008017f3006b80803c080147106c728801204f474002e080008b080048b01c9690044b35d0000e4080040f2ef2e8821c221500001c08008bd01f6388054471960010e0a415401aa089e69b00003082de05eda4015c119dec003a080021d01c5188060798e280030035ce8002a0800c9d1b054c80620756d0003a08219650000b4804408093ef001334802808058ab00a65c80187d6a9c00560a4ff8002a105f04008a0bb6000004080609d011ec8802a080512501ad848014b9f7a40060080389906c6c4809a0805383000468802c0270d00034,
  0x800409005ec08004083e1af00049880200800cc708cac880180a5718002802bb7800120811b0d00018c807eafc188014019b5f8000c08114d30026c0801c0800e27012f7880720802f11026fc4804408084cd0005148054080161906399481b4080002f080018d8137ed001e08001fd01a130800c08245e10000a880961cff8c013472912404601400dc012008014cb00462c800208002410114e0802a08012df00335c8016a73b200006080007108001510a6c5d000e03f0280088bd77e8005c0800f4302e1b08012684afc00040878899000084802c085518f00023c8018909ea4008a080051700408881b008009233ee7a8801640fdac019e0857f5f0002a0802c0800a67015028804803ff08018408000430800067038851004803b0a0002642bf24000c084642d00029c80720a21003000008804c080009d018fc080b409f5067000018806e0975c1f00001c83529a039800300801e25002bc8801e0676d40056,
  0x80085f001ce0807408c0f802cacb380400fc04651c007e080108500feb080b40800be9001b088054080027700e1e0808808002a102dff08002080201d0c9b54808e046170003608003f50e3a84801e080ecc9002358807a08001d304c004814235a6900030102570001e08002bd22e9e4801808010b11d4e0480a808001c91155b480420801a4d003810800c0804dfb00d818814414a8d0000e0800b1b05e6ac8060052264023e0815079000be883360800b513f447c802614b480007808f7613000010800490bdd80014080683f004220804201f79c00882933c40072025db800920836b8100025c80060800fd9005848803c08012230562c080640cc858006c0800025080009d0c07210002217d840052086a9ab0000a8801208001a5210ad4800202443002e608013d502edac810a074ef00016085d69d0000fc80987d8c34002219d6d00048080b6290003c0809e16195c0222,
  0x3852000d20801727003c6c800c09810c004808018b300ef1c80da0800313016c6080300ce740000c08000171775c88052080da3f00032480f6537be800900814bb1001ea8802008029110e5048800608016ed009614800a0821071000078804408000df047d50800c08001a32bea58803001a3a8004c0800b890eb68080b00801ea100622081a202886c02fc88bebc027651d898002a257554001003350400480865fbf000054803e081a99300014880d2ccdf0400ba0802c9f00082080040d9818003008002ef00abd880120815c6500021c8054080fd9f0053dc804e08017c9255e7080b06d4e7000820213b4000c1aa75c00300807ce50007ec8032141430000c054178005a080193324c19c800a06969000180815ddb0000c080e408230e90000a881100800a8b00ac4881bc080015d080030500f52100ac0800d8b0013388134a9a4a0000404c578002a0a4be4900000c8012,
  0x8001c900f95880a808058df000808805208003c70f24fc807e053b38000c0416100044080077902537880580824d3f000c18800c0804b4302f94080126cb01c002c11cd4c00c049b4e400ba0804b130052d080fc01bae8002e0806d99004b0c805c0802f050011e4802209f000006c093078006c0ba450003c08318b50007088078080038b183cd8803c546870001e0ca56c005a0800293187680801ec7194c048808018371c109c80ae080730d0016b8802408008210055f0804808000530800137968001003a0805789004efc805c080f7cf001c3c81020850aa9000050806c0800b230139188016238c1400320800df31e6838808208007cf004bb4803e0a72765000008801602510400e008800410000d48114831e6c0004036fe400060e7b40001802f4f0006808008bf00c2c0808202091c024c2ff2ec011c028cac0328521c7c0060087ac87000054801e,
  0x2619c004a080b7ef000338801e080201b00073c809483f994002408003290196d480840802807003b4c8062d05a00000408089810081a8809c047c400018080061709bc708122088517500002c818c165dac00b808004a30d14cc802625cfd8001608137c3002f04805019244c003a10885800960801639000b7c81b60801cb5194ee08510080538f0031808032081dae9000e0c808802b9bc001e6d69b0000e08018df03313c8060080382100364c801608036b90004f8804e0803e630536c4801808055fd00d1ac800608000ad08000ef06441100a48797d80024607a20011a02938400586a5c84011a3db1680026080452b009ac48012080006708001f7043a7900343cef1000020809f8f001e2c803c08026dd0a7ec480120805567000370803408005cb0051488008bde818001c08005c90103e082900802e5704ac0081f239485c006c68f4d4000a0830c470000f080d48929180138,
  0x80187f003594801e0800e35004440801e08008dd00f8f4804e08001b70f3b28805abf5f74001208030fb00285080080802b3f01bc80803c080019908001f302d9c9002404c9c000b80806791000e70801808019a3001320805aabb034005c0809a4b0062a4802e315c18002c04b70000281256d0000e0802ce104d984800403867c002a687768002608040b1047714802a080215b001e688028080046900e958802c080005304bd308036029ce40030020684005a3e3e100022080358f0048cc8024080ba1700030c80086f482c00de08c758900002881e025a008012c0801dc500190081e00463c0006c0801c8d008038829a08713c011408016b5001cac8012132e0800160800b03a52544802c0800287005a448004a326fc00420800871009708807202cd3c00240f324c004e0d2cf00012080094d004ac4804ad936e8001c370da00006080006708001990842350084,
  0x800c7704e068800a08c8741000024805422d7cc000808074a70009c4801c080494500a524800c14d4bc003c06ed0c003e426608001661f94400bc68d4e4002406513400223ccbb80014080011900fe20824a500c7c005408005270c054c817402058c0126a57830020a0821ab70004ec82664db450002408f6d8001c08dea1b000030802408041bf053a18805a25cbe400a408005810b5084802808051970008dc801a184b28002249ae8c002aa35cf000440818bcb002038800c024c7000360852f25000034804e08007b502b3d88012080016102254c80a8080037108b0e480424528f0008a3d36e400a00801ab903c1748038085ffc9000044803c1a47fc01380802d6500b374800a4da5d00072049824003608001b1050100806008001af1260c0846438e1d801ea080114706dc5c807a103d30004008212d5000ab0805a,
  0xbe1a0000240802327004308801e080038b0142bc80542be63c003c080009508000a3049add0008dbb6bc000c216d3c00c607e41800760803161003534800208011d10141288070bb5e5800140dafb002040803ebd001018857603c18400220808ff90001c8802a080017501d0dc80240800cf715c1ec805a0f2f580036025d7c000608007b50537f080480825c13000360800608001075476d4801e0800c6d006bb88014024e9000a208067310063ec80a098e374005c082357b000484805a215240000697cf4c004c08005bf022bfc8012721ba80060026a780164080010104397080b2080013d01cc5c80ec080413500b4ec84e6080413b00621880a809714450000288004080011baf1370805a40f47c003608001990107d0805a01d154004224b6b800420710ac005408e09d500006c801a08001675d1fd880220803341000f2480a408c73401740804417006cac804e,
  0x37c1dc010e5c838000cc0842c3100013880020d546c0028cac95c000823395c00040c7ddc00b689d6d0001808002090800241041ea100401061a0001a08001b700cb6c801e080083f0069d0800c0809bb70012e8805209e431500000c801e0806dc10006a8801408aa4eb0000b0801c084e73d000168837408056ad0024b082a6a358ec00be081df4d0001c8803e08cee4019808004a3004b2c8132bd48e800101f1da80018080011508001a30a5109001e08027af0931bc800c0801a6900f8348008080097712b944800409a28400140801aa7001ce480581b858c002c01cf7c003c37ae3c008808005c9003bc480d40800d8d44746480ee11b02000662d375c0032169ff0003042e0500252b3d1c403240800e4b128534807c08000fb014874803c088fb57000024807e50fbc8001a17f59c014e421578002008000c5034c88804e0b80ea300000480a6,
  0x800097143f4c804eca86f000960531fc001ec65e68000654e5a4001e0801cb70009c080689e92f0000c1bfb7800100800281093558800808000711a0fc881c60b354404f80800641088c8c809cab2c6400360800f17051c7880900803481019d888006088b9a300002480140800e950306d4805a08023e3005180803c0dd39800064162fc0018043604001008043eb00cf6c802ca23b0c007e0806a4b002558802a080467f003454800a0c4170005c080015103b228801c080010f073e0080ce100006704e1048004085a5ab0000cc800215357800360c5b1c00d21d62b80034084855f0001e0803008001cf00828080b4030eb8001e0ab91bd00000c80480691a40044038c3c009a27165001280802e790016c0800c083931f000488808207e48c03a408000e9018eec8058080034738e3d4800e03b950004c280a28031a0601340154,
  0x8030ef0056988120109d68000a0802e19000e6480ba081b92b001aa081500800fbb00b580815208018710575d4814a08091f9000b3880760cae54001e01cb60001203eed4005a0800b5d003cd882d061ce7801320805fd500414c801e080016f293ce8801a08048a1012b248022083476b0003908008130480002e2323d4004208113bd003c60801a081f49f000f64810802719c002408389c00340806713004c7480020cf6c8004608002cf0b1bc480081305bc00be045f3000448307e8007c08001190a797080380802069004a60800a081538b00164480a80c930c008608000c5c40bb08042080017508003e50379fd005a0803599004388816208098dd0028c48328080051702d47482c6080393d044548815c080139f0651e0802e08024f5008b5c80060e8008000e0801d1b004aa48006133850006c2ca688002e30bb4400360800259010fb08122080ab5b00be9c800408008db3c552c800c,
  0x1857d4002208000bf187c38807e01e11400060800175080020b00eb51006808002ab030620804c882a980012080db1100027c80501da07c003408000b3245c34803c0225240012080065b01074080180febb00062080a58b0038a480dc05805c0098045e9c00a81305c4012a03b64000fe1bc9640078ac85fc01600800d8b1d579481d4080188f002fc480de08280150001b0802c080e431006c68800a0ba99c001808067bd004a3480062dc438001a59adb4010c080014b1a97cc81320840e1d0001f880740808f1500107080400800a75818250805602c23c003a0850777000090806208cb029000014800c950494000c080e86900083c803a0800bfb0150a88080080004905a84880640802b4f0023a08032d17cac00722413d8025208966c0108024ca4004c09b40c0002080011508005b3018c690012093fea100002c802e080ef9b001038801407c5a0003c,
  0x2cfc40002093ab800420278a40016080033d00c46880500800a750021e880c60c874c005e28f8900008080035f0535c080123c2d3400480800377014f8c805208aae610000188032080032b050a5c806c0800029732a94803a08005b30107b8816a080042d22351c801c1e7b2401442cd204058408000e9080050b040f65007c0802e2d0020f4801a0802add006470807e1db76c00649487d4008c0800ffb04e50c802a0801d87007f40803a031efc0018080521b01da0c800808261fd00010c808a01b9b8001e0802b33003e6c8048080ba7f00028c801208063170004d8802a08005a7007acc809408023e300099c80440803ffd002b9480240801dc5003f6480400802519002f348048b108dc000e094dd97000010800408004bd2bb918800e1697b400242dbcbc00ea0800bb92f90f080a0080f7630016b081ac0800425010108803408013eb01e7b08030080068308421081b21c03dc04a44c175c0084,
  0x88f07100002c8010080035b01169480185e8f24000608004190f7e00800c4a3328006e0835d7f00024480040a59e4078eccfb68000c0633d0001608000d3082c1480260800071080010d0a9679400a03fcb40020478e94000c0801cf3002ccc800a443f5800120800aed01080c80560800a4900c838800aa27764000c08010af2d6b1c800c0800ffd009b048048080046300b18481020800b890043b08006080010d16dea4803c0800943004a94800cc995dc002ac6b340000c080081510afe88012140e140074080076d003194806a08015c5004a28801408036bb0473e0808a36d44400100808f3f00018c8042188748007408016390200808052080524b00152480028d101800a00800de50096d880feca50ac07eab882580008080461300735880160902ac0014080052706c344808857f24c00120835bed00027080180800083046e0080200806be1006140804c0c2da8001e,
  0x80ece700531c80060ce2980018080fa430007c8800e081b46900169c802408000970800409052065003c086753d000044801c08020650029dc80480800d037e39b4800e080089f10e95880ca3e969400f208040210052c0826408149b7000ba8801c4935c0015c0640c801d4114a20001a3923b4027413e8ac005c5c46f40046080059302d900807e080030501e474800c0801c3d0c94a480920800b1b002998801e080074b005c548010086ec4b000054800e08017b3000cb0800c080061100782880a234e85c01fc080ac3700021c80c02e9614006602a510000605f1540036089c58001e099f6c00b0029fa4009604489002ec083ad800140d1090005e25a2bc004882bb0400248512a4003205aa2800480806e7500030880cad406f4006e0808f2d000ad8812608241310000a4807e0807e4700a810800a09ab66700000c801406592c024c,
  0x80202d0c5538815c08011c30010e082942db1a8002a080c7d5003e0480562bf7f8007212be24001008002f9138f3c8060080f1fd001cec80380800d5500f94c8040080e455000c3c800e08003fb029348806408000610800283078ea1000603f6cc0008080562300197c800c188014000407d3c4004a0800095220990800c149b180054080240b0121d080f48e4c580024080010f03126083260802615000a0c80600950c7700001480ac080238f041cf48080080dbcd0023b480d2080009508000a30cb229010c0807d3b003e40822a3147f40060083f5ab0003a4803c08005b322319c8034080eb610010a48078080233304ff74801e0c9720003008044c900edc08006,
]

theorem S0 : RSFrame.seg 52065281000000 52065281997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100114110410514514414410104104014014110414014504514104504104410004514100400404010114404504510010410500104414010100100114014514514004500410514500110410504004114510114014514504514514514014515515515550505155114114554514144545555554555555514555514555554555555544554555555514555555515155555555515555555515555554555555555555555555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065280991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065281000000 52065282000000 52065281997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100114110410514514414410104104014014110414014504514104504104410004514100400404010114404504510010410500104414010100100114014514514004500410514500110410504004114510114014514504514514514014515515515550505155114114554514144545555554555555514555514555554555555544554555555514555555515155555555515555555515555554555555555555555555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065281 * 1000000 ≤ n → n < 52065282 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065281000000 52065280991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065281 <= b) (hhi : b < 52065282) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065281 52065282 RSData.cov b hb hlo hhi
