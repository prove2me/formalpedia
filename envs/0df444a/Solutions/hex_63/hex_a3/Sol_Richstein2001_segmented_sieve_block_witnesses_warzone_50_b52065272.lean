-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065272
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:26.96983+00:00
-- url     : https://prove2.me/submissions/1437a606-db3b-4e7a-8450-3e19b9e0a9e2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065272. Every even n in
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
  0x274f80005c0800139031b08817204d48400740810993003764803c08006bbb0390c800c138164010c49337400086f374c00280801cc901f3a4802008008a50071d480dc5e77fc003006ff8400484c280400320860d8006c0cdb7000229bb854009c080119b23b70480b00836b45000074804e0ad70806540941fcb000010802830cc6000660817dfb00180c804208000a714a2d0800e080322903dbc480d608151db0006488032080115f0010ac802803486c001e08505970000488036b7ae0c00060803bb70202e0803273651400180801eef00239c80242e08640022080375d001140803ea09e64001008008e904b924808c0800287008714800a08020ed0152e8800808029f304ed5880221c590c005a08033b90008108066025f140012025b00001209b58c000e080100304d8c0800a0800829822c84800608075a70001e0802619196c162e,
  0x800cc727c7b8801c081809b0001208008042c70003c08155030000c880640800bf502373080a408028ed0052e880100ddce800541c9e00003608508df0000fc800605d2b8006c08009f5343cb0800808002e70074e08076507cb400360804c730114488060b8b28800660850b9300003c8048080016115e2d48224adf76401f608000c501f6c880240808b93001e90801e08001af2bb4bc804ad40f60000a08020c5001a9480120801c8119bc48803e0800bcf0082548012080001f0962f8803c181e1001f208008cb03229c814e0892c83000090805c03e25800f408f49cd00003080aa0839b770001ac8022080463d01b8b8803e8ad73c001e09b860003608032e90006d4808808413dd000084801245f7800006080048100b93480180800d8124030c80c6080b3cb000348803e08072b3001684801208064c70010b8800a1a681400d208018df05e920800c5de02804b608028bb003654806e0803055000d008040,
  0x80317300252c8002083df51000088802408006b900c08080c6081c4b30003f48082039e70024630f174001204adc00038080008b2fe210804c0801247001c98806802cc980150463fe802e6976f2c00c008103ed0054cc804e080008302952080f8131e10005e098c04001e083ed650001f880cecdc1fc003408002bd00597c801444e3cc002a2622b8001212d5ac000a088b48f0000c0801e08031ff07c764801a08017f500d87080fc0fa078017e6bc73c006601abb000620801675014464801608005a70181e0804a0c69d400400800f4d0305c480300820c93000f3c803e021c1000ac080030107c3c88036083111700015c801a1860f8001821332800b406902004f2258074001008001b7166aac80123e5338000c080004908000e32dae61003e04b92c00460800239080042500f88900c80560780006080083f02fec482b809343c005a,
  0x37e9c012c08004e1008c64855a08005ad07fd7880721fc74403666eb1480036c004fc004202517800040801b3700ebb0801e4e1fbc0036323238001408079af001e408010092ee000600801ab10272a080082d8c90000608163d9000fd4802ed4c2c8000611dec4003c081482b00102c80081a0ad4002403247c004008028db0b18348006117780001e08294590000fc801e08093f70001988018b7c3d80036ad4d5c0024082b35700006c80cc25ca6400120803d1f0019c8805c0801c8d0037d080245798f80034080071f4b7800802a089577f000054807a0879895000088800a0800125770904801408000ef8bc204804608005f300d1d080120b199c006612690004d6080017f0c2494810e0805fe70053f88028080009508001250b06890020080091d1073788022080280d001e6c80660209b80018081447300013880240800f6b003660800808053990002f08022,
  0x2a376800fe57fa6403ba06fa580264080edd9002b408022080a49b00071480064a82f00008080025f00bda080282070900020080e0b7000130800608000e501525c809a048c9000060800ae703a5fc80480800cf70033b4802a08086c3002be0801a08000df08001c10143fd004022e654004e01c9b0000c169c6800080803941002f38810002a79800180800b7b0095e880029eb64c00640804a2300345c81327a1c780018080048129e728809208104bf00049c80a8080114700d12c808208259ff000060820008008f590646080d20800665004c04806402f5bc01e8080220f03ef7481c24861a001c80800463029e10805808005990c7aa0802603613c003405406c0030080bc99001644801208026f50022f8801e040d6400600806809012474801a080073700b6a88034081147f0002108002080d6af0069ac805408046010006dc802890fda400020e17d00036080164f2a9cdc8010,
  0x8c277c00068b8378005408060d900051080aeb4603c0216085cbd30000a880440285a00012ae43940060081d3890000c480102be954002c061a24000a080458f01d730801a0d640c009a08000350800089061c69019a0870a0f0000a4803605af5800349720c0006c0818c2b000d38803c0809c35002790807a0556cc00307f1fb400b408001615377ac827a08005bf2b0140832a080271900725480c6100000dbfcca080440803c85001418801072040800420874cfb00003c80200a6454002a080d0cd001b20800a080006b080029303a9d5002608002a566a9c0804208000890f8b6c803c0800ffd0143cc805a0800ce50129508036123b7400240800f0d0012a4801e0a8d60001808116b90013d0802a081f7c90010e4806aac3848011c080015102f39080d60890c400360d948800263cdb7400360808861000a40801e0768ec000608001150137188016b4546c002a,
  0x91bd800ec13615000284704c0011408001af05e12880480802069001ff8808008002a102b228801e0801505277dec80b4ad1574000a0800257128310809e0800745ac3d548048157fac0052080094327d0e08050b86ac000100dbc6000060803fd300153c802c08049df019c34800608006fb02c8908036414cec032208000970ade8081d41b1338001814824800260800eef14c8b480220f67c8000e0800a31001e9480103191f4001a08436d50001b880840802ba503742081a40801357004988837c0818a75000120802401f6080036056c64002408001b7080082300a80d000c08013f90bd68480020c3928006c1044700016080775900084c806c0800b8d010f8c801a0802335041fa8805e095d9c001a08059d10021c8801665cdcc004a080a83b006e4880640802209001d40803208108c700028c80300808df700873483c01d0e54013881c4c400ee7e33f00066,
  0x80223100d428800c08021f5000cf080ec07bd18005411d310005e0802e2d002a0c812e07550802ee080006b04e944800a028de800540acb6000a408030ef001e0880160805f95000ec48090080094f003e4c801e01cfb000382324e0000a08584b100003c800822fa84003c1ef56c00a6150948003008029ab079188800c46fec0008c65ba48005e080492b005de482a2321f3801982f77b8004088f9080086080207d149474805ab8e38802ee08002650089548028087114002093ddd40004908304008008006a12bc2348016263bc800120800e9501a2148032582df00006022b2c008e08df1800a8080033b009d68800c080005308000713e7d810012080064700246c80ae080013d32ca0080960800bb90c32dc804e0800d014e3b5881040720b001ba02d90c0134080089b008764805833591c000208046a9003520801c,
  0x80071f003ef88012163f7c002a0a226000b408bd97300002880400800191030618821c080143b030e40826a03351c006215213800a8025f88004630410401be0803e81030eb0805a0800a13084d9480580fdb84002008017b308ed2c803006969400660801633016480805415d6e800061b69ec00121b531800d008116b300016880080802d0700ab888010091a5800602a6e58009e1d61ec0040992ae4031e08041650050a080662c4b04009c08003370800665005ebd003208ac037000068803c11c0c00018029570000a0800581003c248020080063d3510dc80be0802a550014408126129aa40174095484010e10f3b000180801a8703c840805608002f908003b3019ce500584f3494002c2f4c4c008abade9800a208013693096c4803c08014e700340482e021f414002c0856cb90000948016032ec80086080010f015dac8022,
  0x33b10006c5eb078000837df68003408000a72ec5c0800e0801949006cf4802e0fcdc8002605ec9c0034084d1830000b4801408004556705d4805808002cf00b154802408099d700018c802603d7c80042121804008e080085f008958803608013ed00a6bc8008035a2c0084917a640010080042d0f3b4c801e0800175052e18804409635a700002080ca08200830000b4800e63be70003a08037a3002f64803e346d80005403624800160802a8b028adc83540bbfa403cc0837d1d00015c804208007bb007878803208001b1008a348030511624007e01e308004008039250004f88078cc53b80002d72db40054278efc004608003b90358808012141f2400c80800ed505fbac800617a4c0008202586c002a3785e800508243a8001204ff6400240801b31062ec480280732240006033900000e089fab10000bc8006,
  0xbf16f0001208008ef03ec34802a0d3ea80018479ad8000c0582f0000c1f5df800247cfb900020070210000a084b83f00003c83a40337b4002a080360500f34080182dc970000408065ff01af2880c6212fdc00080dc78c0004083a90700039c80483055a400120eb7700012081458d00030c805a08000b3d12ba8801201d454005c080060700ae74807008154ab000ccc801263fb2803781e5268018c08002cf0067b08068080078b0048e0803c080a74d000bd880245edae00064559cf8005408000e528c2908158a54940008a39aabc0066020aa0001e0b6d5c00420800029080003d072761000401c9c8005a074364006c08290ad000744805008013ff0e347c80521c06c800500802875001fa8805803e2380014107b100058080107300132080500a588000a005e44007940585f80004,
  0x8009592698c8805c14932000be039ffc002a080571f00057080080805aef000380800a0494dc005c2bab7c009608015050141c8805e02369401e6080058f01290081dc02177801541289a00018894c90003614f214001a086b0f90001f0801e05ebac0018a4b694020a0800445027bf0803402350800200800e8f17b2f8801e61d41c004c25946400d47450940060084273f00005c802e080024100b0d0807e08001cf05ce2c803ca4543400b4859c740002080001f1b8530821c080081589e61883361df75c000a080008b3455e88006020f1c00140802ecd000974808a770410023a09d4ec00f6029870000a0807e4100d164802408687d700021c806c0eef74002008002938a014c800a080085d094278801208001df008ff480720c834000442074e8003a2de8a4000e1319f8004e0800611009524805e,
  0x8b743c01260800fef00e190802408015910015188020109a08003a080018500fdd480020830bb3000070801001dd90007208005b310f47c806c024cfc000c0800e5700177c80aa01e878004616284c01023864180020403d98003408012c1001530803208010b1002c84800656d380002808664490000f080aa08447c0372c5eda800580808995000ca8802007248800105dfd080060029778007e080006b08000a305222500260645200088080da0f0017d08090080485500033080aa069cd400ae080139f0026008078563e3000fc08002330257f8800606935c005e1d06100038022ba000220af704000609cdb000121bc8dc00a20803c9700c468806643965c000c083386900075c80360800ad9154968807e080085119cb6c82a20801a2f0093c880463d3be401b20fc9c8002e0800355080041900a67500ec0801f6703791c802e,
  0x8001150a69d48020dac1f4002267efc0002608001c108002f90233ed00760802b4b000618800808005db206d98829a08001f31566dc800a0803941073650814608023450091b4805a08074a7003bb080be08000a703b7548020705cf4003c0819bb500032c80286ed12c001e0803847010fb0802a080016108001df09dc45001a0378e800040800a574643a081f4706838007c080189d009cc0802008000e908000fb03598101a20802ac50051e481ec08021af1279ec80360800da36a447880aec6051c001403df8400640803e0f00476481fecd8bd00038080296f002a40811e083964003c08005035009c4803ea123100006086464000c1627f4001806fbd4001c01b90c001426527400100802a4f00839480a40800f950065fc802a08020fb037de0803c08051710002d8801c080159b03bf70809808038d701cb40807208059b1027814840208083530035a8819e080010d243b4480280846d5900011480140e362c0034,
  0x80004f080005952164d004a0812c0002262a9840018080222501f29c801a44c998000402dbd00044aaca58007266a9fc00600800943006b6c80a2447a60004e4a03bc0166049038007e75e6dc00c20803c6b000718821408010fd0f6f90822a081297d0005e482707f24f400720e2d4800640ff990006c0800e7107ca8880120f204c003201de900046080024b0269c4801e0800db70d8bb880903a1f58003c08000b3080015104221100066a7e1400241c8ec4001a0c20d80048080c6b30001488058080349d002c88804e083f0fb000414805a08001b101ae08803ed3d1dc0046029e50001201cf74000e6a66d0002a31abfc00a60813c5d0000f0804e08385c1000264802c081082f00158c81420845f050000a880ec087e22d0000a080cc08002a50d5b18837608005c902117480120800d2b001998800c080401b003660803c02f0580012,
  0x466e2c000c08007c30c60748018080a87d0001dc80228d9048003808000830bea98809a08082bd002154802421cda40042209cb8006c08090b9000420800808005950043d0800a080d5f5000f3c80120811659000f188060080030526965881c220c3dc00266d4848006c86baf0004e3b0e24007c025b54001e231960008c0998c800ba0800b9b01b89c825ca10c7c029040b7fc004c024174001207ab80003e0802e01005204802808009352c88e4803608001a30485e88056d611d4001c032fac002608000f101bd28801833a9a800424e3734001805d67c002401a4dc005e03f63000cc08008e9001ed880fe08042d3003acc81d27704780038119d68004c080462500eb5081160c26a401f008006f16b0ba480c608d4d6d000018800801be68003c6052700052080002f0576cc80062500e00066,
  0x732e4004a080010108001330d27614006080011906c14c80346347f40002d1d4e8004608106c7000e1c8036080597b000f90801411d4e800280800abd001578808c08a49b7000020801e73546c00400801085062244801a2b6e50003c155828000c080154300e1a080040802cad03cd088008080bd0d0037d8803c08338750005b0800a14790c000608008051a6790803c561e2800200fb1f8003c080010708002cf059b0100183c75100100080283f023af0830008032b3001410821608e58404340561f4002e41eb60001e09b96400420800013080011517886100020802b9900068c801e08001a5023920803008001af012e8080340c8778000c0802afb0012008006080813b000c6c80200811449003cec8012118e1000365a7eac000a080133700ff90803204358c0088080179f0119f4804a0808f45000ba8805a082be790001fc80d20806ceb0035f081080806d99001ba0828c026d18034a,
  0x80ab4d00036481da08008bd8df8c0805a0fad74001608060bb000c608060080001f08001cfbfdba100c008000f1011160803c91e5e8002469876000420803c0104bdbc80e60802fe7001910809608021c70019c48216610868005208798af00012c8008135ae4004208003d10fe180801c080132d0252488020101ea80088bd2658006c0713a0000c080298705098880800824cef0009e8837e080254f02d0048006080055d0ae80080400800d8149c980803c964008003008000b5016e18806208031ed0011ec804073cdf4005a13ebd000260806065001b9480e808009d91fcd1c801e08106430053b880080808ebd008728800a06b36400201b2d7c00580802a0100b61c80024da040001037e9600002080016f1217a480be0802573000d20802a05e31400121510f8000c0804a870033f08026381314001c7aedf401320660480042022efc05160f616804c2,
  0x8045770014b08012b52d4c0034080006108009ad027595000e066cb8001e0800f7f0b4fec803415497401c2080a17d005640808c08007db7ddf98803a0800c11045e948002098cb0000c08030d700cdd8801c08002dd00aaa080d4080040f03c53882d6080279501d55481b0057b5c001e08fb100052a2e55c000602b140007e0806899003ccc80bc0e407c0010080051b0f861c80021a0c9800120af9dc000c44d1e400160800ed11f44c08084080152b002cb8806008003b30dc0c8803cac4b8000a408012cd0017d8838202f694005608378670004a88052080026508002a103e2ed000c03c45c006208000d3080015105c379001c08001b140d1f080020801a2f00afdc80c00ee75c001c1461e4009003b0940024080701f004f74813a0805e85009b38807c080040f01ddc08098039c10000408017bf01456880ba0d3fa4004408001c9012ca480de0800a6f0c12508160080a0fd00129080ce,
  0x5de54001008003a94e542480420804327007380803008007f76d4ee0804208063670017c4801a08162a30002d880100805e2b0018d8800c037dd000380800089159bc0804c082bcb7000648807eb084340386021e6000281ddf9000120800935029bbc80180970a290000248038026c8c001622f26002e4033128008e08002a100bcf4801a080098500219880349c0420009c08004494db7888006080922100696c80e008416a5000074805ea279e000480803263037e9080a40dd168005a0806f1f000824802a097f400012080142f002264800a08161690006d8838410f380012e08030c700116c80220b5e600056081ba870006a4803c183134000c01c8340042080038f1de7e0800408079c900b1d88066026acc00800809f8f007244802e957b70014408001b10ed768820a0801567011ba4800e08003730d308880404ff0f8003204d4ac001e0840e350000688084,
  0x27770003619db1c005a17e2d00024080621d00a5e8805e15a05c00360800445005b80805018a5a00034080116904912880861469cc0124080669700164480a808002950e51f480a21c011003fe01e3dc003020894c00e45dff1400be080454100c39081a40806d270005e8802c083b1490000d0806c1a80d8000408016f7002730800e080ac8b0001948048058ebc000c0810b250000f480160800557009a80803002c820002008017e90378e0805402c5e8007e080c029000164803c39974c00e474aa0c00304ec334000a080071f049188800c083dbef00015080960253a4002408016db01c9a480a42782e40132033050002e09f633f00000c80ea034320002008002810ca76081360803d9101b3b4802a083c0e5000060818e08001251afe3c82ee0805453002468804608002f90d7b2c80440805fe302359c8186089b4490000388060497c980012,
  0x801fff0386c0800621784c01140a4abc038e0277500014080444b0005f8801808034ff00087880780c67b8001e0807d0900414480e8080089f519dd4805402de34013a0802eb10008808084348208000a0938dc002aa9ccb0001201e38400860c06a0003086968000244aa3b800540a5290d0000108094027c180170080085d108fe880248e63c0001c08012c1004b488044132b80003408002b37ee838800c0800449031800802c080166d010228802e0801e6d0090fc80120802db500175880300804d05000bb8803c0803d9700357080b403ce8800e408001f71437608200080051b0037a0836a080f60d0005f48026080183b03b800802a6ee62400760f33c0004e08001c906dd1c808452f1c4005c04c28c0178080049d110904807246af700044080574d01b428806408003df04bcc080020800419056a4c804e043ca0001202b4e40036,
  0x801445083a44807866716c001008010210245048008082d55100014c800c04388c007824ee4c003a081c4450000a880660800167080022d03f08500263a0fa0000c080101f03e91880900800755012b18801027f0d8006208033c003608ae4850000b8803c02236000120ffa3c006608002655de050817a7e3074000a0800cbb006f188032080223900a94c832e08001c97a626882a60827d4f0000cc8006080078b00f5d0808c081c7d10004e88048081dfcb0000c8803c080f65b0045b0801210dee40070081c96d001be4800e1ca170004c0852b67000078820608008dd0142f480280f91a4003e08000e90800167014e6100a0080730d017520800c0800949001ae8802612eabc002208002090670c8801831a2c80056c5fb9c001c080092f2a0054803e0d0ca8001801b57800040800a99c34950804411e56800360884c730000f48004080037104ea7480b608b99b1000028803ca56b300048,
  0x24eb4001c09c117700000c806808670af0001b480120800b9b13dda08076080074f0025a4801e083d0c30000a880062f14140006080025101de2080080803aa90009d08028080666101494080320800a1f0158d4802e25ea8000ec2d1658000408015f7008fa080860802d4900064c805434fdfc0016080010f036540809205d85402a60802bfd03a010858208016cf1bffac800a08003291313b8800208004e1124e7c80120807e610003b0801608001bb108e3480120800acf0039c08068113e90004e0806a37009cf480347c58c400500802ff502acf4806a08025930534d8800c0835e0004808069970028b080120804cf10005dc80981f36840016080358d0006f080300802a4f00099080020800599024844800608164fb001360803a0800cf7362c648072080220f060198829408001b1068ee085a0080000d08002d72db8e100c008037a3068be0801823ba70000e0801d95065a34802a080277f01a30080280800989044190806287a19c000c,
  0xf0a30000c6e7a28037e08d453300001c80280801f7b0020dc805c084df0500006480840800e4b27442c8016082e6b10000c08006812694001e33d21800303801d800540800bf51e4050800608094e7000534801a3b13b0002222f3ec002c0801933001e5c81cc40323c004408007bb7eb29c8148080092b00b13c801804434c005c15b2cc001008058c1009dbc807808000a70e79b48116400b4002e00800943535c808056cb68e400280251ac00543dc98c001e08008db162de080540800fad0684d880742e9bd000d8080002f08000a734f3a101566372dc000c080061f090ea4804c16308c002a71b530001a08038990014448016080044f0057308012080637d00609c811a550ed8004428337003e406e22801da1ab1cc0016080120d000e888014089a40b0000a08034056508003c084f9a90000c080440cbc7800760de3fc0020,
  0x80ca4b0001bc8014080ca0100239c801e6a4900003c0802c3900a8888022080e257000b34805a0800d2d0340508078082307b0001208038046d30000a42678c001808005150bd96c813806992403c00807dad0056f4806e08000471045a08036080ff7f002a7c803a019bc000060800977006a8c80500a0bbc00060802b6f004388805401a9600028bc121002840a0da800f604a2c4000c080061103fcdc8030031da40018080a37b000554802e1bd368003c45b3a0001a08220c10014cc802808006236903cc80322b1f6800400229c80018272d78005a32c8d4004408024f500080c80344c0fec0020036d9c006006b404001208000e301e440804ccd294800320805f7700485c805e0802ab9003c488086088c8bd0000ac80e40fc6ac000c53e96c00a8081851b000c448190089900500003c80540801a6b002b8c803808053410007e48282,
  0x73ff980042080006507224c8020022f2400a208002e7004c30801e01db9c001608007eb007188801408029e9004a2080ee044fc40092080aa950001a082500800049080017f301ec101700802309006260803c3500780048080040f053278801c0801d6306c960803cb2cba800b00cce180022082d6b500008482e408002ab29db5c803444e4f4002c01a2dc0006080014b04abf0800a080006b0800199031bb500188b4874001e080040700bf708014613288001004e408008a0801a510fa2fc815011e5240198080283f00075c820a08008530031508006080060d04d904804a08e525f000010804e16c594003007bcdc00289148bc00c20816103000440809c08004c1027e98801e0c5b840022080018d080048101ed69000e080e3c500011c803c08024b50128d480965d59780084a495c001d4081143d000148805e080546102d75c800615fb1000cc15403800089ad4680022,
  0x8011a10019a480020805e75019d60804008029bf0007e0803e47dac400ac0802405029afc8042063258000c081f5b5000a5080620a5d6c004c2b34940030080195b00fbc48056042e18002a025cc4022808008c3061c3c82a40801d7b0e0604804a081f58f000638801c0804d27003ed0810808031a9018fc0802c0202e8037c080003549a610808c072808003a0801cf300d02c803c0805567000d44803c080004f3ad6c4800201bfd0000c530df8003a080001f0d63bc803c080055d96d23c800c02ef14000608005ad00bf5880380f52180046696c240038bd322400840800209274274801c14abf4000e112280003a08001c900a9a4801e080021d009e108098080057703d16080b4030da80082080059f00c9e4804e1e68b8020a0800de70f6a5c81c208001f307aa0081160803f5f0048f480660eb49800100800265011aa8802a080040f07944c80c8084965700014c8046,
  0x19143c00720a9d88001e0801b2f03a47c802408005ad010be48012116940000608032b3002acc800608008db02dac880661aaa8c001e08012b53b93a0802608005d100de94801c11220c00425ae328002c0802ec102dc408028075cf0002a080010f0b4a14804804e9cc00300802fb304293c80542604fc0036494e08001a081a9ab000364801c080267b005c3480481be66400084e1e4c004c0804751000354805007cd9c00900801349003094802a08001fd00c0a080a608001c1018b6480a408005170207d4805808010f1021b1c80060806965006b108066081a8a50008ac807a8a72100046082b35d00018c80a208000ef0781808018080143b0041708284736d9802324da87c028a080023301493080780800ed100572081f8097be95000010808403f368002817b4e80026084ce9d0000448010040f2c00060801843034620805008006a339f080800a02484c0084,
  0x121e4c001c0800265cbc2448066080041b007ae880440517c00012087351d0000ec811e08000b302aa2080f0992d00002c1ee40800d87f4758036c0777e0003008008050074c083fc080b48b005318800c0ec8100064081f9f9000078805c0803ec50046308010080005906f5108048080019100bb80801ec51444000c0805a2f02b68c80121513c80030080017b01d1188006082a19100057c8026021fd0002a080d187001da4804c08002f549479c804e41e24800720800409009a5c800c080010159483480060800727005640803051a7a0001e0800ed1002d9c802002b00c0022082acbb0000608024cc670800b608024bb000d9c827c080033b01e3bc80180800dfd00a4a480240800ec3001bac801e736c40001608002a5060b9480182e104c003c080092b0080948006080006708001f73add61001e080058f006c0c806e08002bd02cfd88058069a680704080030192bc9080d8167560000a,
  0x523d400780ded2c0032381a60002a086949300002c80b4db6e54000a2659b000180800463007e60802008024050024e0801208052bb0155848196080048b1b2eb080ea0496a400cc081e0d30019ec846207542000440800fa7001228803c01e1a0000c0802ccf035d08807c0800d69043d708002a5f94c0028021534001e063600000c080169f082cc88006553914000c0803a87001734802c0a88e4000402721c00060665b8002c80b30000780804f1903a510807808dff6900002080600e94a000300800527767600801e1d611c013608055ed000f18863c080012508002f5014d61015008013811db740806c081640500229880020807ba1000a94804e081de51000158803c3a3e10006cadeb9800180800dc7001c188040071b080050080305b00068880285223d8001a87140c000a0800053176490800e080694300ba8c802808020470051e4802c,
  0x802fcf000c14802ed3ea9800420800fef08e4ac803812dedc027a080838f0066f080b0afc2b00054080346d0166888184080038b01b00080c008005db024a808050080061f00a660807c080015d226248804a1d18e4023a080060d032ea0813208001850138348054026ec4001022f05c00060839f1f0004f880420853a400260ab518500000880225ecc44001a080317f00e7208010080017b080025705c041001829151000685b42c0000603653c00280808249000324803c0803b39009dd4802a06a6f8006c0800269080043f00e7c101e21b853c004e0a822000220802ccb00096c8002080ee630019b8810808136f90004e880ac1cb3300314cc4e98033003bde8001c08003b30471f0801e080017501a97c800c12bc34006e08cbfe7000040804e0e10a40034080363100093c801a01bf58001e9df1fc000408000ad080074f028a1d0078080014b00b76c81442fc42400cc,
  0x802db3000ddc804e0800043080059f08cc810040080083f26d600800e01caa4000aa11570005a08001a3050f4c815602de1000200916c5d0000108058080011b08001b1030481019408efb250000688238080173300b898808008003e502ca38832461cbe00210080031300bc80801685ebf4001e786eb8003208072f500280c80120801993005570800a12a1940012080546d000438801803ce5800422c8a94003608002d7005c88805081944800943a8c300014080a4c3004cd8801608005e70036b480083373dc002483b0ac01c870ed04025e080037304823880461a97e400840807663001434807e0803853072c7881b22608dc0058080058102b2b482480717ec004009a20c002a1a4ff00068bc482000100800053173b80803036f2a0003232728c00de2ab200000a080d50d000a8c800c0a7588d00000c805c08001e7012e8c802208005152eb2b880c2,
  0xc13513000004802e2166480014080169f01c6a0802edbd86c00260e81c80034158850001e081aa41000b34806c080296904de8c80500800c0b035dd4812c08003f528207480c4080824300345c80de0b4780002001ea4000420800bc3001e4c80d808ac09100003480300c361c002432d38c00041c79940012080055d798c18801808026650025c8804e03c23400021d0f48000a1e78cc00f0d44eac02760237180164080011508004630346c100340836df70002b880200801e8f00d0888042080010d08002cf01c305001c0800823071544815e993320023e0800949983b5c810408005170e174c8046080067f01f410809c0500b800aa0304040034080022d00c9cc801e0801b65038d60803234d7bc0084081969900022c803c08026c900c604805a189c5800fa080051520214c825a3135a0000607a6d400a8082ccd5000184801628a5c8002c3a42c00012,
  0xdaafc000c0800cf10388a4808c01fa14002e08027b300f49880180812503001ed880140803f3b000a30800aa7a204004408012af003b9c80546d46bc0030080092b1de60c804c06aecc00600827859000bac805608016a9164f68832e388d34035a497b08000608005b3008de4800201c1d80084089022f000020804e08041650210ac803603a898004c080001d7080008098027ad000880811c9b0006c0807a0816249000f14802208517fd000108800608006df3f1344804402cdf4004805bd9c0054081f10900010c805e325e00001a0c2bebb00000480362dc86000400842f3d000060807e035874002c080b92f00115c80960800139018ca0802a082eccd00043c802404b2e4001c063444007a19f70800b4041e100054080048b00e3c8807c08fe90f0000308002080102501750c807608289f90004e080c8080006d080008341927104e408029230217c8809e081bb0900022c8054,
  0x15207800060800089081884804808001cf1f1a1c83ae08002390174708012bd4e940034227c04001e4d9da8007abfdc44005a080015d01096080040b9f88026c04f840012c082df7100005880400800565005b3880023da50c001c7f34f400204dc74c005808017b9003f3c8030275a24008c1b713c006c089d63d00005c8016081188d0003c0801208028490049bc8006080014b29edd080127b818400300b19cc01440613a4006e0ea3e8060a08045f70017ac80a4091c70d00001c803008008cb001d2c80880801f39005664803808000650f298c80640807e55009c0c805a96a65000ae08274c006e0800557185408802e0800a970019a4801e080aa8300576080260da25400100807027000504803e0805273000ed880180800fbb00312880180295e80018080069d00fef880a80572d8001e080024103bd94800c102fdc003a08016b50f3390801e,
  0x803a5b001f68802020a938004208708b30000ec801810c964001e08051e3006a888052219a14048c249d8c00ec0800599283394802e07c308004808002dd00abd8800202e21400127e9130001203370c000c4c268c001e08031d50018b880d008006d91219988048080393d0005e8801aa67254001608003a9004128805a080de3d001eb4806e7e81c8033612650c000c1eb70400760801b050331c88012080c3ef0001a48020027ee4000a0bb4700030080018500fc30805419897800cc080029501a2b082402b3dd0002408b6c7d000078804a08000d30307cc81187098cc02420c9b60005a636a04003008070390038a480be08535d30000f0802c0f5998006a0800223042d7480360365e8002415dfb0004808018f5027de0803801de300018311bc0006a080446500150c805c0800b511841248154128e140002,
  0x8018f5000dcc8010080486b002544804e084a0270000a88006080073773bc548044080569b000ee480ee08011ef00ba18824c080023300b1f0822801e960002a034bcc039008009e30345fc80680c7f1eb00000480061085f0005e154af40066271848002c88f1b000120803d1f008aec801c080b729000654805014daac003a0805c4b000a808020a70e4000280649b00054104b080056080105100213480a216e698024c080160f001f40824608015c1000d9c800602943800480fb7e800120801b8300d6e48052133710003c08012b904f128802608e04c00460805d5500fa8080320821f53000e5c8040c851c40038098cd4003408000bf08002d7034ced003c0800b294f7bbc806c080283d04107c805a0800be90fa2c081fe8903c402343ecb74004e134ac0007221572400140801a23005414806a08001154af6a080080805cc300a8d0800408016bd001a288030,
  0x95aba000183e60d000240800751006c48803008014d536faf8807e0db5ac002608001eb00f58080a60802a55034d94803601ae9800800800841022ee88004112bc0004208001df0535d4809e080102b0b5100800c080326f02f2d8802a080045d04b634802e02d498001809376db000018804e180000bb5ba4480500800679041384804e0800eef08beb0802859f5e0000608005db012b3480920256700070080b053002f70803008010c100e1f080a4158408060c08000e504f730808a0800407007544826a0a38bfd000008800c06e2d0001808001c900a3a0802e08014b1001464800e019ce8000a01bd4400361892580048080692f000348803008c7c49000048806005c8980006305e44003c0839ac70004ec80847852d4001259e188000e03dc9c002e0802cad031a10802c0800b114c9bf880ee04babc006208003f133a47880160800b23019374800208017c9001c28805a,
  0x8009716d09a080780802665000c7080c4080490d000318800e019da4000a718b18002a0534e4002c98ae44000a560328006e08004e10044bc8060080051b0beb2c80ca0800c31184338801a09a61e900001c803638b1f800a00a816800847cf0e0013e3214bc006e022838000a0808215016014800c080af99001974800e1bc20000480800b890c779080c008000654ffbd0828c03178800d808002dd309468811008027c5009578800a0812f7700282c81ceb4f85800080800af3001d08800c0800107044f50800a080082902b35c80308b2024000c0800133080038b00e00500560819cb50002f8803c080006102af80801e080094900c88c80cc08864e500004480a608029a10009608026032164001ed3c64800be6be4c401c401eba4015c080223901d5e4802805b1f4046408d0e3700001c802808006171ad8c48006080055db36418801415758000180a2b1430000108058,
  0xcfc38008e08259c90000e480c608000ef0596a080020550c400120800529004f888052a96d4c01b8091364001e155db800280898eab000108809e0afc9400ee08018eb00e70081bc080e1fd0041588030080017b08002d701a47900080820efd0001a8809c021b2001200220a0002a629bc400a6080008b080010105dc01003208d2fc001e08003730c98608054080139f0403e8802e08003e50300fc801e08001c9132ea0806808003770046d081083673c0000a08007c9308cdc8084080033d0188948144085cfc30000548006081c8830000f0804a08075e5000724802408f717d000014806c080065508007370039a5001e080496d0102e0802a0262b40160347f3401e608000950429c0807a0800233081efc844a08009c73ed538806401ddf000067b1a7c001e25dbf8000e15abf400160baea0008c88e988000a08014e324df7480020a97b0013c080103f010bd8804a08084f700a9ac8042,
  0x800377010c74802c08015d7028c4c80220e5e0000120800397087b048050080a1b70022c4804805deec001008004d522127480780c60cc003e0a5320001e25349c009a08000ef2badf0813e438b34001a3f650000060558040036032e48007c03eeb000f0469350002403be0800f2081a07b001e1480480801b55001534801208041cb000550808a09be04057a5d7938000c08000bf080017b017d3100020800aed0bb514803c080015131dc8c804210f6d000580800191300300807e0800f2503b2bc809c74223c00720f9168002c09bc077000010800cd5ca28005419f8b000540824e7500042880a008011fb0045488006080fc0100089480627fa3980160080094f072cd8801a08066f500035c804608006fd00d36880aa0e509c026e063528001208055d90013ec801e70ca88008608013d9000be4804ea37de0002e4241ac003e,
  0xa2e230000408dce370000188104080064d3ee000801208b13c00468fd6300090033b1000060327e4002a06ca50001208001750277a480180802e7f03531c80180801d9f013b248006080d0330015c0805608003f103e2c48064080040901278c801e0826c530000f081047370f8000408000970eb68083d43c45c800c601ed9401f00804c5701e3e48126110160001e40f6bc0008080684500f1f4803c0828757000064804605aff00008034040001699aaac005a081a5a50001e080020801607031064801c0f9bdc00e001a42c00b224a9800080053980000a0800463073f8c802616376000c015b2600040083075b0002a080142d8788001210cb44006404f40400bc08015431982b480ca08001cf0135008684080006d3923588008080551b000298803608084f100ec14802a0800be102d308801c0d4e500002080684b00a2c48028,
  0x801fb5000e3c801801ca9c00108125bc003c0800db700267c80122bef4800381cfd0800240298a000ee29114406480804b1f00030c803c085c6a500003c8032083c64900011880040232b0006e080022300f91c8042a626b0001c080014b27faf8804808001a3177e88801e79c2b40008080b1dd0002fc80541ac79400780b4644000c08024d70bb0dc80240397c40090884f54005a0803e29000a308012189fbc0034090a2c1000024800e0805d5b000308802a1073cc01f20801d990137f080a00802221093ff0805c0800a7f008228802a3245d40058472674001ecca3f8005416a310006208014e3001624819204992800045497e000a20b28540014080044f15467c80a0084e9d100003c805c08de70700004c80b48e426c0336022318016e10000c5422444806c09f62c00220800c89192690803008000e508001d316c0b10080,
  0x80085d0026f4805017f34400900801079015b5c824608025430009e88568080015d022ab88192080187d00297c8032a265c000300800251649360802a01acd4001c59697c003608077cf001968801e024534006e112990005a0800e75002ccc800a08002830160c880660ac0a6b00000c804e25db20001205d69c005a26e3c800300806fd700c8588032080239501c79c802a08305530000508030142b5000040800d01001b1880380801c8d027098800a080862100abfc800c080138b1f3fec83f2080ba25000d48838208036e900044480560801ad5159268803c1415600022087bd0300015c80543f74ac0020080040700a64c801c0800373334a7c802001d14c00363b65d00040ae09f0004408006530800709002739000a03bd6c004a080266f0005e0801c022c0800f056a258003c080425b005430801e08024af00149480c603aea8001408000b50399e080661177ac0048,
  0x1b2cfc0016080008b08005a7027f61016808153fd00177080900800bfb057cf080060b8a4c001408e6cf5000014800c0803bad05b2dc80120830cfd000640804e027c74000a08000bf038f108078b10420005c0817d0b0003e8800c0a4585500001080ba0800a21030f7480063189b0001c0803b39006e888042080d08100042c80360801ec10026b880b404c4400044080ff71002fa880660802d4900086c857a0846e37000048804a33c11c0066208ca8000ad8f84c002002f9bc001e06d8c8004c080132d043410800c0804eaf0061f880023a44bc000c261034005408296150004ac80340800a9704ad6c805a7f0ff801260c207c001808000c70217d4803e2026000030080022306b4a080ba089b21500007c801208011ab007a1880420809f95009a7c80160805563012e58801e08541c0008080079d00228480700808939001af4804e080060d0be65080180800755003ba08066080058f009d2c8018,
  0x8030bf001aa880282db6880008080035f1dc3388040089140900004880383562b8002a469c3c00107aaf24000208001cf422980800c080232f002108802eb5356c00b60801db7000e608052080b83900b36480560838fbf0002b0800a080368b00fbac80480800949153114814a080074f00502880e4080026b56997081a6081e6710000dc84f004fa6400380802c09079c34805e1713d800560644ec001808004bd2aa154804208866ed000028802a450ea4001c0810dc500099c8030381a74003601c8c00006080a6ab0001bc80242ed9f400140800251007e3480c4080526d0003fc80200800c9d007d84801608a445f0000308036080038f020d0c802c7cc73c0034080025919c6ec80268208f8001e04c62400a8531fec001e082ea3300023080c009bf9000d83902e0007c08066010005e8816a0c2575900000480d003213c05d20800581003d30800a524e440038,
  0x702420001e080001d69920480d4081021300090480160800641003450807813b420001e03600c005012363401a4022e14014e0801387004c208302027bcc0264081e9d70000dc80cc26ff8c004e09786bd0000208016045b1c006c080115f105444804e4dae400018024f30004e0a0ecc001a023e40006a08498b5000114805a065418000808002f5013fe8801c08002d7080079f008bb1004e08000a7019a7c807e0800815003918802c01fc00000a2fcd0c0066278ee0008603667400040262a4007a0802ec3002a08801610aa3c0032080089f02b74880e20803aa900fa5c80901c9a4c049a0813e970009b0800c08015d70035f880340514b000ba0800de7001cd481580b4e6c00ae0802a6d018bb080e808007d3c5ac608048080d1d5003870803e0cd7cc00b208008830334b08038083e2b7000040802e09b10eb00000c813a081aadf000fd08054,
  0x80006d4844a08044631be800a0791928009c080051507b120808a14f4b400320813ef10004788048080287502e5088580080010108001bb0337c900201e2668004c201fc00098080299b0017308028080230b02c64080446bd4d8001670d6dc00267510c00030483da0003401c458008604e01c00cc08006a3655ad48142080262905bef0800e02287c004eba07180016076ddc00320808df500050880300800b932613e880a608224bd00041480365eb9f0000c14560800260806a7b002b3c806608001bb24c1c0804c08014210073c8802a086e2c02120800c0b01ff1083c0057e300198080027708003cb011801001e08018e5001ff4801895e3c4001c0803b03003dbc80120801d9912cac8802a080acaf000c54804e087ba19000078805008003b30057f8810603723c007e0800c8301e12080320800dcd00336480400805e730031a4804208005e701a20880020802e0302a454800a,
  0x80067f0028f0802a080026b0800277008a2d00243fffbc00060ac5a3900000880068dfa7c0048ad498c00100802b6f017a6c80f2036a88008408017a50014c0802808002f50800509005a9100561df9cc01860857745000038837e486cf4005224139800120804df900039c803c080276b06711c802a0801475052b788036081135700015c803201a0d8001608002c50c795c803208005d10feee8800408004e10306c080da08002f911020c80e4080136d00e86c82522bd6e00028106a1000060800a9f00e13c801208003d100ca20801e09660c001809ee0ed00000c803c0c11ac002a08016a9013f68801e08101bd00531c804208009a900e8f880121e0b1c001e0800acf002b38804a08093c7009df4816808c8a0b00003481560aae58000408002a10b1b1080180b3b80000606177c0038082e2050001e4828e08fe47900003880c408001a308001c1020a610030080b9ad000600801216eb1c000e09d8400010,
  0x802851000604807608002e70b1ff080962f45dc000c02dd5c005a0804dfb001ab8800c0803b53003b40811a080a6c10007d4826c6d556c011208001c11d7e70815e221be400b4019f2400d212d4d800be08003d708008dd003b95003e080002b06653080180802ed3001a208058052e30004280249400063a512000d80bc7f0006628806c000c080050b116424803608007f700c420804a01b44c006028093c0006066b00001c08002a10781388044b192c000043f0798001408044f904f55080ba0800cfb0098e4806408005f300a6a4802a080062300648080c6084331b00003c80660c33d802609f4598016c094530023a3501cc019a5092480010318eb8000e0ba31400cc080112d006ddc800408007cd0045cc806e08003050bb390802e08002f910a6dc801e0805e6901bc18804208005c90b2f1481260d1328001a3082c40042,
  0x1add804100802d070021988030060b78005a05b3b40016080079d0598f882e206ba8400a473e1f4004ed823e00018024a700004080010108001370a8619007a080006506f11cc01608229a30001f88042537d44001408257530001fc806a08016f900d668801208348d1000594806228b9a0000412d1e8001a0d2ab400180811c1d00052c802e04a53801ee08052c300446c829233e23801824cee2c03c64c6018005a0c776c004602bcf800080814db50006c8800616997c00460803f41055c2080060800f6b001f8c80120806d9901bc908024164a78002a0828bd300021c80129db3300036080300106218480020800043080005330350100420dfc3c0030080b39b0001b4803602aa10001c080085d001d88801e23157c0050081eac9000c1c801cbb779c000604ba38005433bcd0001e115f74005a080cf9b0042c08002,
  0x8004cf226d20800a05aa14000805c69c00d6090c8fb00003080ce0c61dc020e08002b308003130094f9000e0579dc000a0804dcf005ce88072075384000208000a302c84080a86df990003adbcf54000208003c700c77880e80800d1300ca988012639eac001e03c3a8001a080b713001f94802a102d4000183994100094080015d6bd378802008006f7002858800408003f53236a0800207399c00340801d6902382c801408cd32b00002c80a04af24400f00801f0f000f9c81c88ed094018205a778036a10ccec009610bee8011c080c3ef0016a0801c080036d02fe688036081a1010002648018080052708d86480060800101015240800605616c000e1cd788004c0800089052f808008085486f0001308006082bf21000764800a099f900038080006509362080c6080689900023c802a08036e3001900801c08c4b470000188020080032b00a7a880540800aab11eee0813c,
  0x800d211423dc810ed06880003c05124801a4080024101324083400813caf0000c0818208000a356a47c80060801cc9000ef0801c0805cc900415880140800d0f1e7730803a3de384005450d72c00140c1844500000480040cd1c4000e2dc758001e08100ab003b6c81aa0800d4f008ba880461a7ccc001e08000c5049230804242675c000808023f90b33fc802e0803c8502c220804849cf50004837fb0003080801525013090806a0800f17004a34801808ce86700005480361a778000480c2fd001be0800281039d64814861e00c02a208116b30003a0800c080594b0003c880280ff0180032088cf4002245ced0001808045ad000ea080560839e0b0000c4800a38fca0008405e5d80080080788b00108880060800eed00650c803a0d2df800140821857000290801e09047c003408001b708002e701260d00240800d8102808c811c24689c01b4080102b12c7448302,
  0x80ef930008dc802608019330e9968806408002510480c0809c08001c1077ce8802a08001cd2ef19481b20d9e7004200880a7300005081bc080262900578881080800a131400488004080013d08e9808024080021d0615d88036080e323000264803e0800175016510808a08047a50097b4801e08002f52dfd00802808001fd02c0d080060801459024594803c03fb040078080346900780c800c08045c7001464800c08015110213e4801a2ce3a8007e08029ed0014a48004080d9a9000cb4800c080249b020ea4800c403f74006e0a5068002e0800047080006d25482d000608048cd0220208090089b44f0000c0814408096fd006e58831e0d992c00361923900024118488023a0800c2f78bf048162128f10006e3ecf2c003c0800de528664c8012074848002a08054550181f4801c0981c8b00000c802a16da480008081257d000158802403b3600016785b2c0036053c8800265a2914000604e850002a,
  0x8000e347a738800c0844f5d000300805008001611ebce081e6037d840294072c0403f0080019108006bb0092b50054080035f0800407006a6500460c20280006080458f00090c80060800f4700e9408008080065b00e0f080760289ec001208027b909bb20800c08088cf007c3881040801b910343008058c6d230000e08006ad021ff480340806a690170f4805008022e1015b74808208006831d9928806c080a1ad00d530800c0803d43026ad8802c080ca73000220806a0801307005364802608008270031c08058080441700c21080260802a9d023e84800408020ed00ea3c806c08001c94832948186080007f0304088122100001f32b41480c608004d5897b18811249b174039808132b500043c80d0080009508000bf01b06d000e08070bb002e8880180800e57010d48803c081297f00053080220802b8d005b148020082652700047c805402642c000a080161b004a70806623bdc4002a08000c5317d90808c0801aff0bc938805208004a90bdd8c801a080007f080025905c3010078080582b000910805e,
  0x801b830308208004080f3410017b8815008000650962e88572080e83d002e4c801608029030017e8819201cb3c000208003b91e9800800a068a6c000616fda0001808035b70009f080420841d730003fc8048c9cc540002b448680004c78750003e09c6505000014808a081f1ab00130080be08006c528ce248042080072707a10080380802b27016030803a2609f4000e0806e7b000200807858a5f0001e08017271d129c800618b3f800de3e0c9c00486c6b84008e080050b025c208134080090701157885ac08ea60003656936c003407ba5c00084e492400160800359007170800808008230194808018080189b000a70801293b4bc0046517f20008408000f10f02e880d8541e48001e0818f2f000b1c80360651c000080880293000050803a17a24c001e080068584768080b6080353b00420480d6080146b325a5880320717f4006408014a10406748012,
  0x27dab8016a083794500035c8226b4e538003c01ee10003e0800377140624833a0810c79000c008036063b3400320808ed30001f0802a080329900400c8054080099b0071748006805b98004e080074f811ef4800c041264009c1f6f6c01de1db980000c08000538d655880840721e0001e41aaec000808005ab103fc480700800a7f064a7c803e67c948001e097628700001c805808066f5006354800c0800c5f00153c804e08097b7001db8805c08002690b7860805e0802467001404810a080132d00103082fe6587040084080808f0001ec800c5b94dc001a082850d000140800c1df07800581b082800c2080468d00128c8028080b07b00018c809e08008ef03c8d8803a080137b02f6ac800804f5340078080227f00073480a2080007108000e52444b1014a08d6bc0084074fe40006c9836800161244f40036066930003c08012b3001ed8808a0800167080088300bbed0002,
  0x802bcd001d1482c80849ed100029480aa08684f100002880947ccc50002a081c7d100012c806808006ad9205e48010067aac002a184608000c9c0ba00012082736b0001d4800808562df00006480821698d8000e09952c00a8078c8c000c08020ab000b2480580eb764007ac0098000be0820a250009e4814608002330a3868820a1894040210d2f06400301619d4014e0d0668004208002831e5574801e080098f0ee668800c38e7d000a802dde000246eb488008c0848a97000040810c0803023000b5880245624a0003e0802b69067afc80dc26ea9400200800bf50023848016080008907914080302a1920003c0807f8d0013688030146748002a08004eb00abfc80020805197000fd08042080bc41004e34807c7b59f40008080c697000a248006080cdd9000248801e08000710800925027dc500222a2748003c021ba0010a08b628500002c8082,
  0x8001e7021504802a0340f8000e0f53b4000a2718d800420800ceb23dbc4800c320e4400440839e75000064801ebe3d680028080049d0be7588062080cb03000904811808003d70075fc8020095291b000014833c02290400ae080020b030800801c0b5ab8001e12e3dc005a0801d1b044e08800c590dc0000804f330002205a1bc00120800edb011388802a08023350201b48060044d54003e04746802e003f8e8008c08011150153208130046380008a048d14005408134b70006b4801e08004c701423880140800eb10107e0802283760c00020800b1100fed880b427f010001e080075100445c807c269dcc044c1671ec0012067e40001c095bc8001208007c97f21bc80060800a7b00e41880180802eb1004668803208014b701835c80060801faf04bf888040080620900148880f2080c3bf00071c800c16160c003c18a8d40114,
  0x5e5480024084b2cf0000f08026080169f00469c803408809f500012c808608006b901ee90801208035b700362c8010083136d00017480360803ae500060080d836ee5001a603dacc008e19cdb8033e8f818400c0080bee7000f1c80a6080082778d3e0801e04679400440243dc0046081c037000210806e094e67b00002c80b815fa14007e08004810066d8824e02efb40018100003dc1d4d48034080029500653480440801d3f0231448058080549101818c802a080085929adf8802a086d4270000fc80420800061040bf080c802a62000ac0d6968001a069d9c000c0800c07181fdc801209c1f210000088024145cf000fa08083b1003564804e543b400470b1b3200052080238f0074f480020d27d800160819dff0023c48030060aec0032080082341a3b8803c072cd00064100698019a0372040088498ce40326080028109b4c880360800dff0016548028,
  0x80165511ac04804608011c3083ee080182bd9d000021379b4009608016690a7a80800c734828011e080f8b300014482e8b9882400aa07ae2800b278dd7c006c0811c0f0000e480de101850002006bc30025005ab1000fe22517c00224da0f000320833f5b00028c800c0802173048a0480100800ddb00d23c800c01fadc000817b8bc003c08004cd05bf04805e0804be5034e788014083392f00013080180801675019a60802a080108500238c800a01c63800180800d79048d68808a052854006e108878006c100000b91eec0c05a0801b6b0015f480dc1124ac002608093dd00fa18805e08009f5d1f37c805a099be801a408000a3238050815208012df00a03c801c080c0b5000a2c800c2856cc00480811f6f0000fc8030080100f3f0a5c82c64b92e00160080121d0043e080500c0100002a080030101c94c80187627cc00dc08006bb002d248006,
  0x3b849405e40802da10a23648072080042701c7e08028126b1000060800a6700a17c800808168bb000a84804608000c708004a90162a9004808018c7001d8880181743a8001862d438006008018430064f880e60801d3501a62c80b802874c00060343b000140235b800ba0801fe70addf4802a0807baf009f40800601aa44000a0800e6b0704a0802a02cfc400500822e83000154803c08048970022c4800a08005ad1d9ca0806808000ef080016107c5d101f0b6e3b000fe06074c00542165fc0546080056500e6c08040080317300bdc0803008035650221a080020e378c000a0802ec3002e38804408005f30094c0805808001cd04b090803603e04c00960e0568000c0809257001620800e0802627001e1c8010bd984c00a8026eec001e0809e810015a88002be3364004e082f2a500008881020dd5f400160402480012080018d02fae480b41988f4000c0800c73001e0c805c,
  0x80095f29b738803c2cadd000220396cc00140801fd3003394807c080015101209c80240b6124007406a0f40022ce5308000608007ed0030fc808c08085510006a4802808000df080013d032dfd00140802581001f7c80642830d4004e08052bb0044888068b4245800300fa988003a8343e400240791f40012080800b0003a88012321f54008a08009850c1ef0806e0a939c0004080058f0be89c80120800ce300f8e8871c08d950001605f5bc00200867b7d00007c80464462f800362a8e140002b1d258003c080723b00307080dc53ca780012360444001a39b9600028477a50007217ccac002a4557180008048668002a030f5c003c0822d1100035c800408566e1000084801a0800dff0746808022086a54000e460ca0009604651c01320ea4d00094140bf8007408283e5000080809a,
  0x8f17830000288066080cd81000344800a08001eb080026907ef490066050214009017daec007a0800abd00791880cc08b386d0000408588441d3000480805d95000620803a080022d014dfc800e9f451000281731c0008003bfc000f608132a1000a1c80160802897007788800c080ca55000450801e2b6ee400500801ead000f34803c7451b4001047aa5c0074751e2c0058220a0400060802a83061ea8803c09a200002a8290ec00900800107092724803611a420000e08000df05553480a01bcbc400de5e0de800362efcbc003603fc900008080260f044de0803450cbc8003c081a19b000240804208002bd14745c8078041acc00ba189768001e213f6c00f00528fc00080807d5300089c80100811ea3000ad485ca08030df013d58803c0800d555262008002508c84000a08333910000a8803e16e59c00240812f830002bc801e,
  0x807673017550801e094c97d0000248014084b353000034804e080041b003670805883478000021e9814004ec347e0002808000e3080038f0348f100d4080491f000ef881780800be9007488817408000f1072ab08110561290007608002572c5c2c801205efe0001a080083362a7c4800608001f319ae60806c04cf580084246bc000464357ec008c081b26b000154800c5dd30c01f008009a303db9c805405e76402408ce464006008005570059dc803029d9240044247afc0030080741500050c801808006c5004474801208004fd1bf76080040801073002ad880420893a2700003c800e08011a72065a881a4080da8d00047083940800c73082fc8804808003970b7a0880200b4788001c0801b4106fd8080322849b40016080025703f8d0804a20ccfc00100298440014032edc00e2025ad0026605e93c00280800d3f1b3174807e47b4b80036024714001a,
  0x80371b000e248022080017f08002a10135010008035fb000b20800b6500387c802a22ed3800120800223c07bb4800e088da8010208089db0001b4802a0814e43000b20800a080033b15c0e48030080025701d4548044157cdc00360800bdd0095688028096fa8900001880bc08004e11585d081200802b1300f7d081860875785000104803a0802bf30018308084034c38000c08014e7140bb080120805345002ae480120802c2f03439880060822b40036039ab0010e080ab0d00842480fe0800f0d11cbb880280800d8b13960882b4080026501a8008004150348002c034a2000a630000034b54e4c02a40ce000044934e680036080eb0700394c804e0802fcf0811f0808a0804f250114ec80d6080016f00cc308024081d7bb0001f8800604947c003c080199707c2fc818218cd60008a08009d900f1fc805415a36400be5db41802d008009050c5b38812e08020470e3474804c0800125c96fe480360ddda8003c,
  0x606fc00080be36c006ac4a43000660802ae302a15c80620c6ec0004c4836d8003807b278002a0800bfb0b864c8010089d0c001408b33c002e080010d09c840800e080a52b00a2dc80360811e870028a880820386f40060080078b1d196c80060972bf5000018801213b0cc0092080061100812081cc08003716d9de880d408006b9030b60813808038d500143080dc8f39e800440865add0002308082b8ed2c043214b878001a0803b7102a1ac802809a77c003208000f1013ba080300800dd3032600802e36dc140006080052f3b63e8801208058c100108c80060800269007248804e1b3dbc003803fca400960804135005ab0807008004812aa710806e0828b550001cc80220802659001a10809c0816789000528800814e10800060804c9300b51c8010080365900189c804808000c501527c801208006a103e7d880680802da9000c3880640801b59005d30804a08febfd00003483cc,
  0xba4e8003c080055d006ca080164d2704006e0800905160058804604bf3c005007312c00582973b4000eb42c20001208002770740a4803a083af3d0000d880f2080079f00691480a20800713005da0805a8b424c00e402a3dc000a05d930003e561acc013208011e7001190859a8949040088080259300252c80542ada040080040d6c001c0863c650000548048743ed400360911d0005408bbe350000a88014045a400016080169f054ccc801808017e9002d2480ba025530006e08263f3000154807c0800d13005acc804e080469d004e00801e0807cdb00b64c80260962d73000028801c374ac0005602395c0018080004307882c804632fad8003808001c90291c8802208008e1130d4c80660800a570e4e588054158550002c095d28000c08000a711fe40809a081de5100018c81042f8e640418ab2d84037a6ca1e00016,
  0x42901003f4080075500784880188e89a8002a0800493688314802001d834002407170400062816f0001e08020c500155c807c02c37c000603ae90006201ae0400520a1e3800380800293005ac88034080ce9900705080022c728c00360538a00048080978700ccb0800c0801f9d002048800a0800209042264802008550f700004c807e080058144d74880a208026ad000cac804e08001fd16f7d880f4080142f0a206080d20801d990070a480300816f1f002b14809c02265c002a08023b103a110815c652c98003c080076100222083907b2280006204af8c002a01fb58004015e958028e08004c103a7f48014930b9c000c7245d400160802b970016e08038140930001808000f1b76340801e07bae4003abe785000780f3660000e83319400b452e06400a879553c00480800a970022648006054f10006c,
  0x915b8f000020802808012290938d0805603427400401c509c00140586f400b20ac308001a08087c700f78481cc08079b7000ef480140802861007f3c804c0800301291b94809c0a2e04001201fa7000660802f7500102c802a7e0ed0000c08002570800463006d6900500809cfd0002688004a337d0006808072d70177408042c2a50c000c08029f301cfac807210e340004e08f019100001c80580800a970a41b482240812521002fa481300801e7101367483140804db10003ac80d059a7d401b86e22040024044284000a2303b8009c0e1f00002a1d27f4002645272000480800407004e5080c41ab188007a0816aff00062c801e07b3b800040800e7d0068d0806008003c70089d080200800871004fd080480801349002c808012b524f4001c078d5c0066080091d0763f880020800f0d3397c480a80800469089014800a89adb00084a1a078056c,
  0x30fcc0006008001a500900080780803b2d02dc90801a0813b2f00292c801cb1a50c00c837261c000c6c604c000cd028cc005808000e55a713480da0800107217b80802e080441700087c80b408ab04004e0355e000ba4d7ad4002c08417c003c0801a05000a94806c3b464c020826ffac003608000b308003b903b1d9013e02dedc03e451548400b608021dd150ce8800c089485300004080063e0b24000608031030677f8800a032c64000808023a701399480760802fe7025e18800c0800d1301188081a008244e70001c08096080490300127480220816af90001b080240801ab9043ba880021a7304008a257890002a080061f004844803a8647f8001e0800b5d00c3e4800e0b1610003a080026904b8ac803208050c90008488030080085f035998814e081c0c000608229005de08024df0010cc80840292e4001208041ab0003e8804008a9780014,
  0x8009ad021be48030080026b102a4c8028082c56300027c80260807f33000dc080460803191000a148002080064d00a7908102080503500044c812008000a7747f2c80a0080033b5169fc800602b6200044aa9fa8026208038ff00117c822208121e1000f3082ac0800259197838802a082bed30004bc804a080fdeb0016f08004029178001402d9e000340853e6d0002e8800879611800e4081d563000e60806408026ad001158800e2e706c002803f5f4005091ba340126180a40004026e74000f0033420001a0ca6b4001e080079d2edf30806aa238f4003c080164518411c810e024ac8002603baf4000c175864002416af6c000c082260d0000ac800c6cab2c015008002f901299483d80800469008b0c837e07246000340f1608002a16fc440030080dd5f0040ec800c0801381003fb4800c080701f00171c8036084dd790000a8800e8a6a1c00a6,
  0x80022d006f68806407cdd0000e0839a4f00018482260d585801d606cf0403d8080043f008f2c80482653cc0064067b2400e012514400306e8e74001c10000970708b4801408025d90018c4802a089f57b00002080100800095268b00805a0596c4007279a9b8001a03f17c000a01ea20000c081040900025880541fe8a0007e08028310ae81c82e8094524016808002bd0a65fc801a0800eb1002530800c0801cf9162c98801c080da5f000b408032082308d0003ac803c03a55c00120ef6c000660801bef00f76c81300223a403a86f88bc00b608040a903f83880161ec8c400360800071028a408002c95b1c000c080976f004a2c801e249a58000a08007cf0039848026072358001e02a01c000c0d581400120801b37000d7080180455e0002402be08000c080028101a3008010060c60005c2b44680036,
  0x80001f6605948084091b9c003e08190d3000418804005350800780800265386b0880200510b800180801e2b01a18880960597440280083377900026484c83c8a6c001457a0040004b0b44c001e08000358a600080560811cf5000184809c0800c1109b56c8022b1c078001a08026690abc14805e08000e9029a4880ae080f7630004bc804408002770c49dc80120801ec50023e0802e7ade94001a0809af70064f080be080033706bb5c80da87f560002a3e885c009a081c04500112882a80823e270008a8804c66297000440841baf000088804214a31c00780801aff000b5c84cc0535a400660801b23014c7080080d5640006006da80003c080b8070016e8807c0814f950003f0805a764dfc004e080003b132cc08014058228001608016750522cc8030b5181400a24813c8001e7317e4001208003710614b88020165728003004cfb80078,
  0x32595c005aac15f8000e08009a3499504801208008bf4b912880fa080019905a834804a08018a70685a0806ab1752401f4c111140036ccaf780030445108004c200700001e08034f100f114803ed1ec28015408002e79ae2a0811008023f30b2880800a090c9c003c080074b3a350c801a08007f7ac844080780800e95290c9081ba08008bd111b4c80500806ebf00085c82e819a164004e082793d000110801008000c51f28108054083c71b000498806008a67510000188002080001f09589480349b2ca4001e080655f003360801a0805d47000ae480163e88c00026275c9c005a17d5c002bca28b380114081000f00162080800811b0d0006a08096080026909259c806008863090000bc80820800ffd2695b0802a9141b400900ed14400da0804a6b005c1881fc100002b080003b415051008a072fe400329ea208003c0fb12000840d24880040084c7410000a88006,
  0x89000400840806d99001af4800823fb3401ba01f7e800b60800755032c9c81a208004ff06619880f0153588002c2e4390003a021234007e03e8800002082bd5d0007e4800a346278002c0abd70001c8624b8003263bf2c017a081b01f0002808322081825d00231c80427dbea8001e0a1e74005408001b700fb64803817723c004602f8080014080015b1241f0800604d81c0148080403101b5dc801a04096000b808009ef250470807458dd2800161d9034008004268c0036080031300cc50819839b5c0003a08aa30500009c807e6cddd0000e02d494004008058d500575480e40800259039d8c802a0a56d8000208002f9007b94801008026c900864c80ae08018eb001db880080800d3f002368800611bb9400ae088ca9700002081b4020ce8004235b94400600800641cb7ec481da0801d21061d408252,
  0x8006410077b482620800bb727ef4081560e352c00b0398f3c00340801849100f8c804e08006b90568b08020080d7db003b30809c080031300d148807808121d9000d58807008071ad005898825a08004190e2c4c80300805a290056cc8172080015d4e9990803e08011a707d6e4800a080004308000b319e961001e6ee47c00620339a000189ea35000a00800bc311d81080500800b03007d9080766acc2c003028bb1c00141f5464004803233c0034755bec006e080014b08acf8807cbfd4b00090bbee7000f229fa4401ccad6ab40014327cd40294455c3c0222080782b0177a08040bf03a00018046a70001a08000494f753c80100895a6b0000b4803208009c7517fe88034080399b0213f080260802a6d021494815c08c5940010097efc00240802e33012f0c8014020b0c001208078a10010288052080132d01656c80181f92b4000e22b8080082,
  0x3cb2b4001e265dd800840801931026f20801e080178d22eb9c80904e4dd402da084f0af00003081ac08004c70cfe388016080043f0307bc80300805a95000fe4804e08020ed005eb08170be9df0005a080a6d500a324800a09b80800780eb3f800380816b7d000308800618bdac00160d5f90000640137c000c080011900e5748068080137b0218d4803644eb10005408004450592e88118080199900424881b008005fb002e3882520a1c4c021c08003cb712824800c5a4d1c000e0837b010000e88006080020b08004b100ffdd001e049ca0001805d7d000600803b450421d0822635163c00664fc03800c8080025f04631880060804bbf03f8448010085b33100017480560302f0008a02839c005a0803631049fd880542a3d00001c08026150015188002084f83100004480820800f0d0b88c0804408000f1292a48800c04d56000781099f0004e7bcd0c0048,
  0xc92ec014e0812dcd000150826608030fd001a6c808a7ad910018a0ce58c000e1e44600060080011bc669e080a808002bd08005d1006371003001b0d0005e01a19c00065250a8000208139d50026ec80161fdb380042080022dd7d444801e08b6d79000078800e071fe40010037e240018082071700009c8342080044f004de8803e0829ad70000dc802a248578001620a9fc00301e6f3c0074080406d03473c807c24366c0564024e1c00200aad1c000a0802ddf0022508008080079d007d20800608008f90020a4804c08025d90602dc802c0800a310177ec800c1ff004000c096b74002a0800a576a4c60800a080089f002b14801a0800233050258803a085a4c010465ae4401960800c110163b08230080c101006430803a0818c49000174804408008f50b066c800a01c20000140800805134b88804608021a112f174800208045ef004aa880be08065390003548074,
  0x1a56d000ca01ae440012661db8002a0800407127944805601c7680126b8eb4401f608013ed0270c080060804a6b0015cc801808001670800517027955004a08001011f6db080040810ccd0050e880840800737530fa080780800d4f0215108030b95c500038d2b960001008134c30003008050022820002e08037610121ec8068bf9674001208004cd01e610801e48b91401ae52ad48002a01c07401080843ec10001748336223b4800200802327099ed8800603002c005e0809ba10006608038080266f00071081cea2c9d4029e08602db000078803004ab6800660800557301164805c081f7e10002148012080103d038810800a085ea630001a480200e093c000a2cff280006acc71c0018081c0ab0000cc802033b1c400300801d9f0219ec80ba0bff38019608052c9000f5480fe08018eb062ef0800c23804800d009cb88000e32cd040048,
  0x824b8100019883440803b1b0007a08030061c00003a08000ad01b60c802a36ca08006608007273b34b4812810ca5c000c08031090012dc8052080029313afa081943fc4a80234080159b215e70800611416400420800fe90160c0804603b7fc0050080184905131c8088ab67740012082f0f5000060802c080922f0006f8803410aee00006080078b1819ec800c57f36c001e0801003005ac080422bd9ac002c0803055012d4c80521b4ec0003608178cd0000fc8020092f54003609e828043809f9c8009c0802441078c8080de08020ed010cb4800c080235102f554807e362590005e080004f051a5c80120299d0004e08003290800511004e0d001208009a9277b908018099f600020080634100206080588cceb0004886f16000780600f00018080009d021540832008001c100ca0080f00800cc70048a080040800fef012a68809c3373200006080157f0b42f48092,
  0x8054df031a6480600b02bc003e08044f9000488806408040a9002b2080620800c07002bc480d8085617d0000bc80a60800709032fa0807803cc30000201f13c0058ced81c00020800dff0aaa588064080078d00b3d080740805cc90039c88172093ebd700000c80ce01fe88001c08086d70007b080d2b4f7ec005c9250ac013605fbc800543aed200056080063d02a3bc804243c970005a0800a850081c4806630f3b002323b34840078028b840042081f8c700007880c00293580056080088341677480fc025c4c012a0842a0000e10000535a337480060760b800045178f00050080018d00adf08138080006d02bb208366c819bc00240817245000ab4801608001252681a08006080032b013fbc8072100014b0ffd508030c340b000441716e800040803145037e00802a3e7a4400360809f050002408048080047f0456f0805406c8880090,
  0x8005290038a0800608001c9036f6c80500ea814018a080096b468960809008020690c8ac08024a3ef48003808031d5000e18805808070e5000318801203456c000eb492c80058080007fa9b55880260800a2102ea54804e03d780002a080033d08006ad008da50018173fec002408005d100e614817408058bd00a81486480800923682c34801c0811d4f0028d4808603c968001c080004f080017f04fec1001e08008530a10f480080ce9a4001e0678c8004208037a9004604802408021d701ef1480d208011150f1748805837f6c800540802047001830800608008050260dc80360800745002028802a7d5704004408934b70000348048cbb264000608050530228808022082ce870000cc807e5d96c000542f61180006080147501f2fc80cc080f9cd00239480548b46dc01a61000017080003d2b9d0101ec65caf800164db56c00780808f7100087c836208003b30b7fe8800c09cdf0003a0c8064000c,
  0xe6dc4001c0267b40036771330006202f07400d020c574000c0247bc0012034350000801a9e00028080b03f0047d08024910e7800360a108f300000c802a08026590017e8800e082b2710003c4801e301750007e0801105003124855c38543400de0800925740ac0805008010fd0061a08040082c8970001208086080050b2d15948012080772100041080404008f00030281c10007807d220005608ff06b00001c80187ed24c005a08004cf070eb080123baa240004029a9c0056080132d103c1880540562d000780819e91001de0803c1b0b1800900801a2d05f6a8804c080115f003f30801244d5ac00bc0d4b840046080036d0e1d98807a15b144001208000b3a8101080280800841cfe5e080681ec130008a6cb8840124084e34030008000971b717c819a04058001d8080008301bcf0801201ddb40006,
  0x800b8912f35c8040081494b0008c48006064cb0000808013af0236008052052fa40068080730d00072480240800a75288b8c8078080d51f0067f4801c0800c9d011f0480380801d23000c8c8040080029503291c80981065f400400734ac00ae3680a00042080073715236480860801e1700793080461dc6ac047407a40c005a0471d801380800e35043188800e725d740010049efc000e080002b4aebe0805e08008211566b480141a26fc00060805323000610802a080080f345904805803e61c007a0f8ea8001c08004c1021d80800e081068b000314811e22d65800b60802f4d008f5c805408af29700007c80100805c8900038480201a585c00660d1158008a08002e708004430062250138082c61b00007484c09eb61400122c454000aa0807a110055c4803408008e90be17c800e08000c70909c880180800335008f18804008003fd02dd3880840800ae7004c5080e00802a65030d30819e,
  0x80201b003adc800a537b10000e0c3734004253aa900012080037100662c800c0200d400420800269aabc70801c0800e95084318803e08007610064dc810e1245800280080018501ba8082fa0802c69002d54805c2269cc00123bb3f0002e0802987007dac802a069000012c05494800a408046b1026d208042080aaef000154802a08003f1007628806408013c30303c0803e080a06100061c80366b70b800540802a89003530800c0847b130003c88046080782b00075c801a08001f70800257008ae90018080027700de38803c080961f000310802808036e300eb20803c0239b8000e0803c6b00096480e8080972500021c80300a0940b00000c80180800de7004a1c803e080833300155080a808000490848e080b20802bcd047784817c080018d051e8c84a46f526c00ca08008dd00c0a8800c080042d0050d0808a44d05400c208007db068fc8807c22cbc0001416a218006008033d3000db8801c945ae00002,
  0x8000fb05e88080280804159005550807a08002cf00d0b4802e080adf30002a0802a0803dbb00ac448014977534002292bce0005a019a3400380ac4a4004e080c82900176080cc070ec8010606dd4c02a8080247900607480d6080008b0969c084160bb29db0000048024080010103fdcc800a18fb28001e3803c4002c05bbf4001802030c00ac0803ebf00533480c0083dc7900005480420803b45004e788042020d0c001a080176300b860801cd04988002a08000e34368cc802a0804997002280809821ca9000360807f87003e74800608182a500009880cc0800d13410ec0800a66ba24001408008f5258904804208001f708005ad0102810102276614015a034f380054080051501c0e0836202ff84000c08003770116d4800408317750000fc8042080015d060798806c0802d710052e081080801d69000d50809c17305801083fa7880150080079f1b4fc880602fc3880032,
  0x85db3f0002288062080bd1700070480700b970c001e08037ab000768807408431170000a080341ff6680012084ba8b00021c8012080ac8b00075080b608004bd0174bc80520898419000060808a214fbc0170099314011e0800be1001d7080ba08078ad00594c800208002930216b8806c08005cf151b20801c39cc7800020800dd50015a480040807bd3001df48036175410000e0800edb5fc2b48030a6679c0172080037704b6908054aeb0e804c40add20003008055d902f200803408044090062b88006080016191f26c8030080766300114c8014bc78bc005a36377000fc08006412b13a8807c8c8ce000bc08000c108000c5287489003c08031610825d080be092d84008c094cbaf000034801e8947a000160801df5008cc48036080147508f3e8803e7540f4000a080109100589880360607a4002429403c008c12f7dc000cb43224005a0385a0001e0891640012,
  0x3116800060803c7100185c801e01a0500018080483102f320803c37c4d800181007f800580805135001ab880c2080064700f64c80c4080a985004efc82ee080002510d6a0801268fd0c0038080635f00349c801e0801aa70121908004081fedf000c48803e0807f6d000adc800cab0a4c006608019790289788010637f68004408002091399408114080023900e37881b60800d87002f24831e08019a92471b08064080001108003fb2acd09002c08001bb080028102e5d1001002b8900036080073701aeec8042080007f0800565056f410012080023b03f744802ca8fd1c002e080215b111108808c0800f4708b9d08034030138004e2f478c00180801e07007e3c80660800593003090809e094b6401c808009d90060c4822809b4c400940db654000608001339699008018080017b1ec6f0802a08005cb038b44800c0f58ec000608001f3057e28800204987c004036c474007456af2c00160ae6c0000c,
  0x80036d009558806e0857ee700011c8064080c9d90049bc81680802f4502c27484e821ae4402be08002810724b8801e080468d000b0c801c080063d044cdc8012074070000e061c54005202f5b00012080040701a01c801220c9e80020080044306a688803a0800e9502e5cc802c023d4c001e080095924178080300874ab900002080460802a6d001ca4800834afe4005a0804b0d00d57080660eb414004208031a9001580800cce6b48003a080e87500186c800c5bd22c004e30c24000540804b650008b88096d2cb1c03142577f4003a1c5ab0001808074b900cea080327b61c400160768f0004e482a5404200820ac700131482400804717000bc48006092b08003c0800761005eb080200f527000303b96b00012080268106c5cc806a081019f0001c8800e0b75b4004608000c50a4af08020080090518fa10801e08001850cc70480188387740036,
  0x800283006b1480346f2a0c0050080155f0b6c7480ae08005db002848820408000bf143ed0822807e50001d20a3211500000c803e080026b008a208004172b78001a52612400180c5cfbb00000480460550f80012a57e840012080010708001391d4a21005c081fd03000098802e089e5c002408034d300087c804a080001f09449080040498780014080127326d580816606291c002a082a63d0004e080080804ce700311080520800b51004fa480326b8f18012c027ef00046248d3c080a2f4090000e1d89e4003c0804111008c54800a08529f7000138803008018fd024498802a13a46c00084ec22c003c0800c0b25f5a48010056b74002408002f5008cf4800e080189b001c88803408001cd034080804444837800401534c800849da3100042a53c3c001e080001d42bdf0804a0802485042b248018d61abc0064080121d002d6c800208006a30047e0807c,
  0x1000119013560805c0a0193b000008808e08036bb0225b48032080051110d2e880040809e1700e8e081d667ed840040080035f0b16e4812c080098500572480e62b2b300010082f1d30001b0800e05d52c001c083baef00003c804408003b36809e4820a080125f16e680830c0800a6f00a9d8805a0800c2f001694801608000b3080021d0266b9002408002a50ffe40802408095e900040880060f9eac006c0800623041664802a08003014ccd40800e0801d99000b44802806491400f0080804100270c800e0420c8005a098ee402d008073c900c04c814470cf7c000c08004fd0323448004194ea400722755c8001e0805323000624806008003e506641480360801f7b008190802408014b1006288802a0802eeb0026ac805417f6040114080d0330038f48084168f6c00980803e0f00ea34804606c4200090d4ba40007237f5540024080010d01389c803e0805f35000a7880b20802da900a32c81580800b2901cdec8024,
  0x8000712be33c806c0274bc00b6511eb800360626d400400801345004ecc8042168fa80038080e48f001928802202d90c00e6081a5930000f88112080610f00051c81ee0d45b8007e2b5b84002e080017509d560804a0800a21001e048010041bd400b01ebf2c005208029050045a880144f9d00001608004c101029c8032080310900a630814e080f66100147c80ae088251100004881ac0804bdd00172080fc0e5238007008000a73769f880062458ec00080c36bc005a04b8d8002e028d4c005679c930000a084892f00012c801ec748e0003c1887d80122080032b09833c8282426c2001b63601b4004e0802e1f034bc8800a0800e59004eb4800ca15e3c00140800fe9006194800a15da10000819ade000280800bf51c91d08006088a3a700006c80920802f57015860802208002ef2c82b48012043338002a0b62d40042,
  0x802881055d9880364c2754009c1de0ac000a0800059062250804e0800713003edc800e0800377549ec8800a1311fc0056082315f0000b8804821ac28008a08000df0c4b64800c028ba400cc94990c003c08027b300104c84c2108b380066080ab05000404801c05ee54007e0809b770003a8804808006bb00994880f84f4338017e0801ca30cacec8012034ed8003c0210f0007e08231b500024c8044080fd6d0022b4804e08013bb011ad0801808010e7001700800a8b434c001a08005c9094fe8801613c3d4000601b180005408006fb0027a880060803f7d025524803c32c3ac00740806217000644804c0a7c4c0018080016708001f3014845001e08023bf000f1880aa08032ad00115c801c08003370800469012c0d000c08003a100c3e481b80801e0700590c8060bd16cc02200c3e6400540c16d4001a08008f503b7c8803c080013770ea00808808030710013b080e608206f90002e480dc,
  0x230d400b2080001d07d8208054080031d0133c880fe0802e970906bc80660802d9d0a519080a0b9ea100002080020b009afc8058091c10100003c80544e407400240eaccc062c8c2774008e08add2500001881e21199bc0054080150b2ada2c800a080018d0b5a88801402e8d00004105828003c0e2fb00006472d940068da4c440024080465d00379c801608009772dc8a080c8530a70005208002f5018ec4800808090e9005bf48004080006d04203c8056080020b529a68807c080006b08003770f585100140802ec100630880120800371027284806a08009ef083790802c04ec6800c00806c3500ed8881960811a910014dc800c08000a3055f2c876824f3cc006e080cff10004b8802854aff8001e080552700cd5c8002057e680036058b640010091eafb00003c80260770200024080042d00425880100a46280002100003d4a5a6c80460801381005dd880060db534007a,
  0x800a39cce8ec801808005e754fcfc800c080176301a7fc802008077b9001bf4803a080cdc1002058801e08004e11c8f54801805dc0c00c20be3780100080440b005bf8803808c9ef9000028822eb5152400a6482820004408084af0002388060080582b000e4880226f0b640026081538f000de8824408001a5022b00805c08000e30800329064d3900fc080076d00385080e2083a2130001a480500800115080083301084d00660eb36000b404edd800a0080052f08006cd006139003275b29c001008d90c001a0800fa3007840803a10ac940042026da8001e080118d000fe480ba08019fd020dd8821625aa3c002c08003fdc590d4802a0803c290004c080540801d1b0054b88276148aec034c4c1514002a0606c0004a09ccbc00520805399020508802a03e3ac003e0804ded00069880280800049069a68801a080052901070c8018082ffbd00014c809a06e3d0003c080fb470001f8802c473900001e,
  0x8c9e7c005211ded000060805c3900047480260800827219f988004080a05b009b1080243a7cb800740915400040057cc0012e08045610009ec80a2719060035e080282103c72c80900801d7b001314808608022a3002308802808bf569000048809808008a5044c188004023b50001803720000600a6440001a03f1ac00102e0fa40002080277305904880660800047080028d0feaf500dc0805215014f04813208004cd30fc0080a2080f23b0001ec80b60872a7f0001d080300800137047a70800c08345f5000718801808006494c0fd880345fd0c000c20800d8d00533c81fc7fb15c003208003c70200e0801e57acf4015a0800595208a1082cc028a380022aff22400420821ecf00015080564057f400520806ae700e1c080300203a0005c080ee810002d88030082a08900048880182c8a680024080de41001a9080ae087663f00002c813c05f06400c8561bfc0004,
  0xb381d803b201ee1c001a080065500d540802408fc78000a0800755251dcc8044080e87900065c806a95a048001a080003d08000e34389c500723f05f0009a199224003e0800ab54315c0808e0215c4000c08001f300a47c802407416c00320209e000461dfed4003253d59000360805db9003d848046080013725ad48812c0803c970175e0812605190c015e0802441004dc880e2080fdc9004d0480ba5bf4a0004801af7001be080c3ef0007b4802a48b20000180800ed118a6d080ea0821fbf00019c802a08128dd0013d88070601428014c08078ad001b7081020b0eac029e656c700044080812f0005788022084eac300009c80380800d3f1ca00c80042530bc002608002a1133720806a0801ead0a883480840804bdf001c5c80b4b144dc00b622b470002408004eb019448800c08008e1002b7080be4d0a6c002a11b380012e0b90efb0000048198,
  0x1a89800060800223a9ccbc801a08000c703a9188094080016f2d8a00805c0802c410a7408805e0803a03000b1c80780b6ba40032080392501b2688084080085101a090801c03edd8001e0828c690005c4800e0441a0001e093604002a0a7f9000a6080038b0973748224081adc7000e8c821408000b3080014b09dced006e080392f000b68807605c91c00240801f9910d9c4808603c9f80070082919b00007880b4782c10015c0705d800a407d11001021b58b400360800373006f80801e08a201d00007480400adf4c003e189188003a0824d6d00006c801a080c997000160801e080069d00329c8024080021d3a109c800a05953800c6080738d001d7c8048080085f00819c80a4082d2c3000464806c3337e40024080bdbb007b4480f408023a7006ad48092826ca802520439c4001ca6d5ec008a080010101933880362755d4008a08028f7083838807208002bd00a1c48026,
  0x83e7cb0000fc803e08020270062988004067e000068681950003c049108002e08031b10172bc80e4080183504d55c80140f250c00300800a81005dd4807208003f5d379c88006867fa400043877a4008c086ad270000348064080010f3a9b248006080118d03cca880023c5a7c000c080467f000ebc805a0cf4d8003c080004704ade08042db5f74003c080007108001c91578a500ae08f0180028080135d002ce8801a080063d0071fc800c0846ccf00032c807e080257300341080060812e6b0002a4805803f6cc0002083ac430000b08006083cb3f00015480720800c5b00614081500805707000820816c11ea28002602cad4013c080040f3705fc809c08035bd010f7480aa08005e70050488012034064008408005f3044d34803a02fe0800069fd104001a0fea2800180812e23003c588016080045d018d4480268c57500040094049b000030803808003fb063e0083100807f3d00daa0803c,
  0x6061a402402feadc01b8a9c06400041274ac00c8080425b00089c80344e834c00140ef254004e1aba480096080008308000c70270f500040667a4005a602e20008c080848300cd48800a57af8c0050083f5ab0000f48052076710002c0630080070053a48014a082734300021c8138082a71b00093c81fa080008908bfc080363be934003c4f2794007e11c6e0003c0801d9f016a98801e02d97c00b40800dc9007fc480880801c8b018c0c80f06ad8a401580826dc0022037260001201db8c003c080006108ad2c803c1efc6c000e0800b7b47809080060800ffb3b7cac805e24ec28005001bf38006005237801600804177000af880d8080038f1bdc38843814350800363d275c0002c9381800b408076b5000d108024088125f00002880120800d4f00d1d480240806917002f0c80580afc5c02f4,
  0x804be900290c801008008150d604480021db460000c0fbb88000a0800359080041b005b8d00840801a87008e8c80449d02f4008a12a3900048080112d007180809c0853e3100014880de080079d3281ec82ca043e38019646f53c01160804cf101c3608016087b20300012c80bc080dc85000344808e08078970032a08008080ca69001bb080de0800eed0012ac80ee04c968003c080176304c740800c081222f002e6880120372b4001a65def0001e08004bd16e454800a0800bfb02e800806205276c004c0802717000e0480720800b8d02e140805c43f9580210080c4eb0004e8817a080006b052d8c80be08183cd0008e8802a080010110ac648024080450500033c816a5df81800e808c49db00004882e20804a8100a26c80c035e19400201fcc04001c068c6400061f8f900014080026900d6e8802e0a7fc40044843acc00120319c00096084a1fd0002bc800c08003ad0111748100,
  0x12a2b4000c0800175009e4c801a08013bb003ec880480e1988001c08003d1075c9080200e4d9000220779640006342060003280a124020a08002f50557c88048283028000a0800035248a84807214bb600020080153d0424a0804e0dfc9c0052080004308000e30dd221007202802c001e7b36c00012411eac0012787e18001e5095ec001415aff4001c042d4400060802ba5000db0802c0fbb1800040801f9700153080120801e49003e1c801808016ed0289bc8186bf3070025e0281f400b40807d03012ad4823405d84c00328d4ba000061861540076023e0800020e101400666212a80030261ad8005805d10800962e54440092484168000408021a103f510803608006df9b8dc4803011dce400320aa8c0000c0800df3032678808a08001f7c5c984800a082c75f000780803e,
  0x801337308d388018080e68f0018f8801804d1b8001008002e70083e8800e080092b00c2cc80223dfd2800b0b5bbf8005412d000004808175850000b08054dabc28000a1f0ac4000208002833db850802249c20c006e02ffb000188ec220004808015c10bd29080fc3135b80078996ec8004e08006d90077ec80dc08047bf01ac34802608117f700035880660800565005924803a08387650000488060051fd8009e08162a3002bcc81cc08001f7089a2480de08044a10334f88314410470005a08936c00067c949000105add10002c027b18000a0800c9d102324805408ba7c0008085cb01000064800a08000891fbaf8809e08000d303691c818a02b24800020800b57001cc4802808017c90060848036056f8801dc03d430021604a7ac02762b3f88002e080151700171c8032079208001008000350eb758803c34d640001e,
  0x8113510025b0801a0c697400127a3c7800163aa6dc001a27f7b800940800cf10ff030809c080017f08006230094390024080b3870013b0803e028acc00420800025060670803c08001e7a00508804013147801521f3b8c00640811c5d00099c821201fe280280167f88025a080010f02b234802a784c0000546c68c8001685e06c004ebeaa900038082839f0000e08022796194009807ad8c001836b39c00060805107000370808a085c8450000bc801e070f60004c08045f5004578808a2533bc005a08004bd00f240800c3807a8003012727800b4080013308002b30274e1001e094ca1d00000c8192bd4c80010e08000a718dbb481e055a6c4006c08000c70178ec800808009711daed480181f69fc003c0805a1f004b94803a06942003a808000a308000df03fbd10092d5eec40006080010702a3a080160801933008db4813e931bd800c8,
  0x254e2400960802a8900c868805404d1a000244573b8003609e18c04127816f80278195638002808051cb00a15880380843817000548800602e514001805e82c00065293f0000a083ea5b00024c801208001f7014868802a520dac001408001c105f54c826a035eb8011808000e308001c1019c69003e08098b100050c8042080fbe300011880345b4a9000480809fa300072080360302ac00ea0800907019fe0823ca6d66800d80801bef017818806c09898e7000020800a0800abd1ac1fc802027f40c002808007cf0031ec803e10e380004c0776b8010e40551c03da029998001212a924001e25b5f8004608009eb076bfc825a08004cd052e88801012d9c80026a39aec003411e11c000202a0e0000aafd43c012c07bb7c00b40806e1700357c801406758c0024036e9c000613d2700130,
  0x807dfb00223c800c100acc0084080011500d4d480be0807051000840812c19c7580398cfb1280034c8dc90002c08029d700072880402e528800200825b80024080098902cbf0800a01b954000e080011508005bf00e8c1001c280b48013e0800da31f86b480f24124d8003c607ab00024206d38000608194db00087480640800fa10a05cc8078080052913c2b4801e4953480036080095f2df8dc800203f548004817348800dc080013d0c813085e8c0c8a0012208089fb001c4c803a080028d4257a88006080042d01116c8050089dc4004c79a1b4013208023c9003c0080141c80b8000a0805c05002db4803002e764001a080059300eff0804c0828ccf000258806e318404000a080e851000168804a314c74004208c7e7d000050802a0804db10034f480160800fe900c1b0800e088364000c08026c90006a4801e0800f5900afa0802a0e7cdc000c,
  0x2281e800580801d750eafa88014080013d080018d00e0f100520f747c004808001f7ac1de4806e0804c57000ca0801c0804eb5000ac880a8ce5668009210d6bc018c0803929004f4c81de80d42001883919d001cca09d58001e0800e751eeed4800c448f140012080149f074f408068ba1310003008000ef018050801e08039fb0082c4807e0800e8f00833880e25c4e34008a0813e7d0013808188080240b000b3080060800f2503dbbc801e0fa7f8003a08005cb02c46c801a08002590825808040032d000018401e50012801c180004017b20000ec0cf84801ea1542fc01e008040b700ba0c800e08007ed014548806c080001d08000673e0c61006416ea68000c2823c000560f4ae4002807bdd40366830778011a08000a304c98c80140800dc9007db480165832f0001a0803d7b00079c8048041a8c00480800329022f7c80424348e8001e,
  0x6dff380012080115900186c803c08045bb03b12480860800e4b006a10802a0801369002e948006081970f0004108030080bb5b004eb08016032514003203e800000c0800455010078803c0801ce1003910801620dd74001a08023f30076708030080005908111080101643d0008608018eb003314807e0ee8f800120806e9300020c804810eb6c015ac81ea00098040d5002e208005cf05bb1c805e09ae9000080d26200028a1763000480ab48000140805a0d0029488006080864d002a4480222cd7080054080e72f004b60800620a23400fe0d00d800220808ad100275481160815a430000c8839c080269f0012b0805e09d377300000c80480800c7300120c806603bc88007a0800bf522f3dc80100803941029e8c800827cbec0064080072700615c800e20fdb0010c2a00a8021208001c901ec94804605f208008a6666b40014080042702746480a2,
  0x807e43000210800e0b9a75f0000048010035b5c001e6b8068001a037f3c003c0827601000064803656e300004604191c001a080033d3c53c080120a968401182bfcbc001e080127d024990801808001cf08006fb010c810038080166f0030d080b40802bcd082be880281ba578001a080503501216c8024c1a174004808003c700b704806a080003508000970883690048080b58d006f1882e243664405f61ee758000608016c3002684802808044f9014ba4800ec97c40005e0801c3d00b1fc802408002510b574c8042080dbc7000ca8802a03b8a400440801ecb0031c48004080078b015804801a44d5e0006c529918007801ae18004c2235c0003c08002a1222fa8800e080273700363480042f7c9c0008080139301df9c802208019cf0167d081940800e9504a5e880dc39d11001ce2130cc01520800119080014b020d1101b4086f2ad00013880f070201802880ee8d80030,
  0x800277765060801a0800bc300238c805a0b65a80016080a3fd00140480ce596b3002142930880014b44060000408008bf19e708801a08006f10cd654801e081f415000b688028065bf8000e05458400720baea800165c027400203bf1c401a2132b58050c8ee290001c0802135008e08805c0423a0000c1a7ed800a8169d48001c08083510003c0803608001eb059bbc8054d19bbc003c2a381c004a0803761022ea080dc08001a50628f8817c0800595198970803a08021400260800fad01e0d08022080014b00abe4801a09d697b000008809697640c000a0800133041d188074084987d0000708018080612d000d60800a08065a500a734803c19a9f400321b2170004c1d923800800b32a8001e0803e650007fc803408002c517a72c800e080eb610001488004080002f37a9d08062c13edc005209c13807460800a7503533c8046,
  0x21ff0002408008db1e1ba8802c0c5a50004e080476f00d93481927c0c100024080033b00b6a8801215871c000c08054b300206c80183806ec00221122a8000c080082308e9e080200b86600066080013703b014805e0800e3500547880745115b000720c519c700000480060823b8d000100800a080033d03b3f4801a08000a3051d88801c080374f000d8080320fb854009a842568003e0800a3d05a75480460807d3f0013e0802c4af87800880800779066b28800613ce3c000e11ef7000180801ddb01c2e0801e06c46400a0063c9c020c081c97500013c809c09523c009c2ae7bc029e08204910002a080e408032750033788008080008b1e1a688048080b9150085a88012086f24002a08074e700220080a8080416502cab0804608000250724d4800c0829ca1000084800808014cb0039bc821a0800c730151c8810ac7159c006a0801003002b2080cc07498800b4,
  0xf14d000060a4184006035ad74000895999c003408259870004d481220849fcd00005880127cd9fc0016080160730b95880066c107400084a37a40052080010d00ead8800c0801357004f80800608064f1003c548054152ff400c8080c09b00748c807003f21c000616ef90001e080015b0b97e4802c01ff94008a9508d8001c080009506063080849778c80350098eb8044a080f35b00106c800a0aa520001a428e54002e080022d0199b0801e08059f300209480f8081177d0002ec800a08047dd001d70801e232cbc001883dd5c00420c37200098cff170002808000ad08001b109f421006608004b104dba4811008011ef0034f4801207f910000a0802da100420c801a0f8e8800160822d6b0000b4802c0af4bc002e08001f30190c88090080649f000dc8805a080913300afa4814a27f840039c08333350000a880200801b55103948825c,
  0x2410f800140829321000500800c08015c10f9e0880940aa640000c7a3f88000202824c006a08000c108241080840ea25800f857c088017e32d29401fa0c0d5802ca133ec400a0080993b002e8c803008488c90003fc800e0800db7112b88804c080049d4f0b008078a6ee1000620816cc700092c800a08006070dafb8802c080348b035d20800c0800089073838800a0801b4705b1048012080dfb7000bd08012080521f0057e4803e08201970003d0805808034ff0396c08050022420000a0806e9500812480200829159000b14804c080079f3457d4802a08004e1016620807a0341bc001c2dd50c01b29e8c900438080183501e7608162b7eaf400700801a510f7fbc806208005d5030e18802208022f70a27448008081070f0026fc802808001bb050a3c802a0801159003300806c080030125f788803612ad4c001e08009359592808006045894006c74ba04002a080180701b468800c,
  0x801091001ddc806e077750002a080032b0069dc8052080059500da28800640ff44009808001d302db2c801208ea98015079ffe8061218d55c000a080006708000c1026101003e02e8c4000403b064003c080018500f1d4801a0848a91000050802808007cf1b6480801814e6b0001806ba6000360800985011c7c80b4019c2c001a080b3cb00b1b88016080004708001a30c8eed00720821c850000d88018080a4d1005d78802a0310ec00320807741001720803c08001c9051478803c080025f081d3080b408001370f80488028067908004a1389ec003605a32800660d276c00a20818c170003b884380221080178479ef8029008027c500ee58801c36117000602028f000540800359004c38802a0800cf103ed24804ec82fc80044948770002a3ea0dc001c080015d01dc7c8002081c4a70002c08070080011b080034700cea1002c3b94e800289cc8880048,
  0x59e5c028a08007b503b58882a02a6328011a08001150516c4802810047c00120f36c000080807507001450805808001eb1462808002084d7a90001cc800a058548002a08026cb00213c803e153ab8003a08003ad137a24803001d8bc00120802983014160802a08016750c2fc4803608013ff0017a080301e9480007e02cd3c001832925c00020802cb3007ab0808808009fd0b9640800c8d90a80032074fec004602d5e8004401d0b000520401c4003208084650046488172080232f000c54800c01c524001808060730022d480a4025de40016707118015e080c1190006ac828e08038c50046d082020800191615f3c804e24bc10000208233230012bc8208080017f00b13c803e03d000000a025be400124aea88000253d85400d2a7d22000060800a75036de480280800bcf04a7cc801e0835e09000078800259ee5c013c,
  0xe7d1402a06c0d1400a40807b8b0166dc801012165c004a103eb8000c1bcec0006404675800320801a69210ee48012050470000c0804ed10020a8801e045efc001824a1ec006c08040db000f74801e0800f430082b8807e0809bcf00491c80285d7cec00ce0a427850000108022080050b2407bc80920800b570bf588801808041e7000d58808e01997400aa080a2af0089a880300809a910080a8802e846504015e01c690047808000df030a8080144e62780024080010101cfd0801808008590049608040080065309efa0801a357274002a1e5438003c08037f700a960803a966bdc000c081f63300021c80200f819400ee080d4f9000438800c08029e30049e080802305a000520bf244007831e75c00480800a673b9cc4807408009eb03ebfc804e0cce38000c0808f2d000aa08058022890008c7b14180126164f3c0148,
  0x80025f008de880060f41240036081d4b900047080a03ba9300002080813b0001f4801e080480700587080400800455208a70813eba3954003001c6ec00180808d9b000234803c0800bf50020dc81400800419050af4803c08000f101863480220801c19011bb0811401aaa800120802077012ccc809e088970500011881480801f970694f880420801ad5049eb4800e26de9800425eae24000603c7580016a8b6ac0038044b640016080004303b6a081ac08002b3012b78854caef410012009be700012b90a8c005401c06c0012036e80005808009a902337080080800c91014ec0803c0800095590f688034080574d0100e080080b8f700004022278006608059e3021924800e080007f08000c5cae6a1000c08005ab00ad488004083cda90000c08042080010103d4dc80120800e7d0037f880381a4688018a4ba94400246fede401d408024f7000dec81c208763930001208186,
  0x4cd424006e030e20006008c9aa30000208018080016713243080940806d61007968802a0800de7009d2c807a0802443110cc080a0035580002c02a6680006080214f02107c80181d0e3c006008034af0008cc802208004c12145d882f0311e88013008006b92056c8805459040000022e8d94000a08031270016f880800800b51012c888046086f7c00600800493067ca4800e01ca80000c927a4800e4080026babbba0802808000650b72d0815e08e6edb00001c80100968dc004e08003050953888002080fe1d002f8c804c080010f047cac806e0600e0024609fc64000a0801c73065c40803c031368003c080014b080027707fb91001e08012530045fc805008058a3009224804806c9dc0036080ec4d000128804c08006550062a0800808005c9013210805808047890009608078082f69b0000f0804a08035bf001a24821002ad1c01de080004f08000b3032641011a08001070f19a480440d3414004e,
  0x8000e50acd00801c08002815a2e3880202fc5d8002808006f7004c68806e302b7c006604c4b0006405f388007445332000cc04541800c00800329080048b00902900100800175015d388054080047f049b00803c02e8a800120818739000f848056439768006a0801591161f6482b80800f530366b4833c06b5ec00ec0800ec35fc11480420800eed0051e08064c65fe8001226cbec005c080007f08002cf029f2d00300800ae5005c548046080152500a59080366867cc004e08002ef2aa1e8802a55e9cc01703d36b4000a048e4000500456a00054034f88003c085d72b00020080b823f0d0001a02b2ac007e74a0e0004ed6c774007801d4140022080395b0012308026080011b08004690157fd025c08196b100033c8042024e280246080076100adf482d0305d0c00060800d0f01a070806008000a71a5bf0800808000b308001d3037d01006c25af080016,
  0x7820e0000a08004cf57561c801e08064850004508050047cf0003c0800dc70237888108080263f0149a88034080123700d800801208058d30006e4805a52c008001227cfcc003208002690086608048084bb7100013080d009d8f00018040a400006080118d00d50c806c0801b3b001074801e08009050fb6a0802a0801981000d5c808a251028000208003291bbb4c8054a1095c02a602f14000705b3b60004220bb24000c083f9400300821497000474801208244000187dcb5000381ac56003e8080179b12f3f082dc02122800623d397c0028080095916476c801408bea99000094802208017c9004d288044021c500072084f07b00004c805e06c510000c9f36480014196e5000181d1e80007608018fd000abc801404d4bc00c408017ff04200c80200800c6d25c204804608006fb10b37880540801db30072308012082449900006c8026,
  0x80138101857080120336b4001a080010fca1d28800c08000972be940808a86401c00d608006b9017a00804808009ad0053d0804a0807d3f001c24803408003fb174594801202649000500829cf50003d0800c032848005208055d900075c800c0a47fc002c0680bc008234b78000f014a7e001ce0804b7700dee4803e01c948012c141d700370080013311faf08038bbfde0003c06c00800428189bc00040806553004584801808002a10c0eac80260805441014320801608005292a225c8050088a00b00001c80d2080628d0024508006088329900003480ca03a4d0002005c5f001a20836359000834803003c6b40018081051900123c80080fddcc00188a8c14000408000c503090c800608037f3000ee8804a48985c003464466400780800e5700111c81580b719400b208002230800269006ee9030e06f68c007603ebe001160699c4026a,
  0x9db37c003408020a10200048044c9627400043d81ec000e0779e0009650002400423a8df000ba0390bc008e6bfca0001e081b451000084811608009f50123b8808e3fa8e4003008013ed0606e480184467e400323191780018a223c8010608155830003fc81e802f82404ba080175d004068804808011ef0055c880020c9ca4002e027d6800140824ff100013080160646a40030080332f001cbc80425c6580003c19b91800aa0801fe7002d74800635e738001e27b5b4002a30fa28000a0801eef038f6480fc24443401d00d866401aa28bad800040800edb037b30802a812e14000e41ede0000a5bcac40056037be0001202724400342637fc00e63046e803160214bc013a01db18001008072a3000708807a0340ac0048223d44000a,
  0x663164000608019b50cecf8803c0800fd9010990800425b678000c0815163000390801808003ad09b760806001ae200024083e1c7000528801808003a1006d98800608001c101eb7c803c02772c0014080026900d444802a080815f00ce38800a04f41c004e01b0a80104cd2c10001c08011a11a40a88092080048100d3b4804c3235d4005a082344d00043882a6054a8c025208005990bfe0880323225c4000a16686000840ce0280330a43c88000208c569b00004480060ab5833000008803c10000c11f3450802a08010b100ce2c80c6080059f354310800a080028308004c700b28d001a0801ca30454a880240801edd0625c0807002802000320d92d4001e08008f50740c0806001fe80003c080386f015a58800cb9f690003008011a7009850806608776db000104801e0ec3d8001e4225fc0030080022308006df00caf5007e080341b000dd0800408128d50003d8805008306e9000098802a,
  0x2efe9c000c080e327000b7c809e0868daf00004080425b54fc001c05f18400300518c4002a08084110007b080140801163240868801e1d3f0c00820800e5d00ad2880b00804db1029b488082080153d002b148362080034702974080060d4fbc001c5d6054005c03efe4001c08016ed004c74809c0e62d40122080d5002b6081db7f000084802a08006553815d0801813206000440db87800660774f400060800125812cc0801207cbc4010e0800611004a8080840800907001e28804608002d7018c54801827875400240802333005a3c8080052f3c000401ed74002409474c003608b01eb00004880080809ebd00020880341000161307bc0808043f940003a0959f4005408069c101ec2480260804e0b0031888034080114503405080480431a0026c0805a9d00083884b007fbc801da16fa2c00ca0e20e0008caff2f8002a,
  0x80033d011604800808015f709176c800408006550cc03c80060dc14000080801cb5000b50801e0801c090014548036081792d001da8800a07fe0c00c0080049d0404dc808c08009a9008f6c81b64a1cb001b00801279004d5080a8100047f0357408010080098f001f2080200802ce901fd60800a080009d08001bb2903c5003067da84003202d0f80142084b02b00003c800803f0c4008808017d500bd84806808003e501799c805e35506801282ae96800d20804f0700262c81da080007f08002ab0288b1001603d6d400627930c0004c4aab8800840803e090010e0800c08986db000018804e0350ac00300f80c40096080100f36372082b4080840500039880ae0a969c01f208013810eb9a880c4349170006e080025924cbd4800408059e900084c800c0999dff00000c8024026ebc001e180004903831080b60800bdd1a210c803a0801fe70fc7b0804a279a6c029e60738000180800aa901a7f0801e,
  0x5831c001c08024d9091a7c800228da400010080004f03a3e0802a45236400304cb95400180801357000e6480080804207000d7c8016080015b09a980807e08000890466a480960800175093dc8806c082e51100018080489689d001b805b18002b004cce000ce25e1dc006414e47c00da080030100954880060800b0325af24800a080027704f72880d40283c0000c080c64f008df8807e095965500001c802e08033d30043b0810a0807b19015cd481121954f8008a08135c5001bb480260a20f8004e06bb6c00100a36440050080098f03f8d4801e0540e0001c08009357a803880380801a050477688090034df803dccebda0001208002e3049d1c803c05d6e400241991c4009e0809cc1003d0080300827ef50000a0809008037030026808154ab748800b00aba18004e0800c6d01568c803c0271fc002e080008311a79880126b2e3c03c0,
  0x33a8c000182e39b0000e6ae0c4003440683c00301a99340012c4de98004404fa0000ba286214007808162550001248010082351b0001a480e40569c40006083f8290002b8803c0802dd3005a90800603285c0084d3464c00140849bc00de153818030a08002a10808bc833c04a5ec00e608013f9005e60800a080009503fe1c809808011150016c4803c0801b4f08c95480880800b89695bbc8024080017b00c30c80321567e80022442cec003608000bf080016102ed2900a80864d7d000168801408005db0026c080220800e2101779c807e080023b0ef10080180800f47013350801a0807441016ae48040080033d021ccc80866e3db00024da571800360a4954000c28d96c0214080094300582c802a080926b000cd8803208011a700359c82a60215d80300080236301407880361399ac0006084e6c50000a08016080888500057c8044059ccc01f8,
  0x811a250001a4800c04548c002408012df0c131480242f5e84000608001df00cc6080a80943ff3000030812c51103800aa05746400640800fa100a95c81284d20340018928b4c00104a9b44000e0805ea50004a0804208225ad000164800456dec4000e0800c6d0e6c688034080009d99f8d0803012963000aa8a195400c4064a340372080015d00ba908284080011902e8e88036080134900df948046287d30006808021850024208192604db4002408236570002bc800a6b9220002a9c915c00061323c000720803ee100042c80d44bf89c00ba18fec0001c080103d2c1f1880200800a9f004da880581d8728000c2f6e8000660204b4009614a5b80048080568902d1c8806c2eafa0006e5bbc14018c314fec03a8aa363c004c0800e5d02b8cc8206148b580066084bd4008283bff80054,
  0x801591000ef480606fd5e4000208906950000c8801c08001f30b7780802408074e700a4e8800e08019b11988ec802ab87e28001e2f533c001608000b308002770443a100080315b000340803dab0271f881fa01dc4400524b69f00276080265900533480e4080067f1c679482760801159004ad0806603555c000e1854b8000a080094900636c80300229bc0026046ca80058080004f09caf8803608066950042e48096a863c0000208051c1001114807c08007610574d48068a15474000a0802203123c60801229142c0050066a9400960800649053b10802208000b501434c8026080a0390010a081020a24597000014806c080280d000584801e1fc2e800780800c2f04cb2880480802af1000e38822e10eb4401fe11b1f0001608000c5080045504e2650036089a480008081a8d90000b880640806c97000300818e0800eb906ad9c80a208001eb032c2080c40282d8005a080391d008cac8048,
  0x152aa8002ac6dc4400a80801613111f6c802608011833348e8823a08002ab1819c4828c042ffc00ec080241700362c811e047628001a156224001c080009d0d343480780851a6f000324804a08001fd05894880dc08000a70c6000804801cdd0001a02a224003c080009508003b301f8c5006c080036d0984648016080001d0e48408008080050b0107f0806a0802b6d005d9c8092a1b6e80030250a68000608044a100079c801c080e24300014480741b787c053e173c70004a0801edd000f44809c08068e100024480221ffda000d2a40fdc0062426c0801d408007ebd1fbf0820a0818f55000944800c01e92c001c74bdc4001404af6c000a0304b0002408175810000a8802c52a150001608002ab080037301394500381411940016080136d318b28806003a4e80048188c88000c01a760001a0801d1b00628c800a0802b970a6038807e08011050174248030,
  0x2b3ccc00100801e8f0568bc8018479184001e08004450a1aa8800c3bd3900038080001f0800779078dc10070080038b0056a0803e052834002208076df0004e080540801c2b083e38802408007510582308146307a2401ae95e2180326080081500e63c80040801a1700393c807e08000a72bc0c8801e08029110298ec8044361a5c000c42ae8c00be0802c770493e0803e1d1c34002a080022300bb10804608006f7003fcc80180801b73000cfc800e0800cf10d27b8807e43d23c004097d2ec007403623c006a8f61c000440805f09000ae882560d1a24001404c43c010c080874000c0803b030023dc80e619c5080072595b44002208008ef242640802c08006554d29b880463b21340044080006d0dcdfc804008253c700008480361127580054051e4000020801ac9002a4c80c67f54d00034080163321196880720800f4f00264c805608000bf04014881c0,
  0x800bfb0046748066134820026c0800ed15365b8816e0730b4008404550c0102080161302dfa080780284b0001608050b700b934800c0800dc71a2d9480120ddef80012080038b015e648044080a24d0010b48330080013901ae6c8060d1692400461509f00048080d3550020a0800c090d6800360808a23000bc4801a1e32d8003a082beef00042c804e080036d04bbb88072084bcbf00006c806844848400160800239080029501c6390036080013302804480320715d8007e446e8400b2039df80156080005908000a78c7a4502de57f1a0004c618ca800440800d8500bd40800a080232f017bd48002080005908a2788046107034003e080378d00892080760800aed055a64802a0840e0b00006080781d99700182024a9400de08773000cc0801369001498814a080009d7c4c24801c083fa3f0002f4804408017b3001dec800c7df3ec00a808002c5080039701d895006401aa540020,
  0x5bc5000b00802b6d0406f0839006fb5000a0369c30019a02b5dc0246321370000603eabc004e06afa80004080069d09dd408006080026500ed8480060cc4080006c4b4a40018080065b03df44800606036000866e2dbc025e08198170006688030087d5430000888048616318004602e89c0002025bf80010733b78003c084c19f0001808036080015b080028d014b45004e04d23800360813f2700159c806c1520f4003e04f9b8002808005d5004278803201e9a4031e0800493008c988238080006508000e92b969900123fad64005081e194004608012af000cd8800c100003b435030801416e4280052080ed110030e48140080a4210040948148080061f0166d4802a0804a6b004a40801a082f4d70001fc80c061c8940016080521f0025e0804e08006f103f444802c08012b52b68f480040445bc007808583690002f48002519af00142,
  0x8fcbff0000308018080003d08000710ac561004a0320a4000c080d20d00697c809c081c463000b54800a0800f170a0c08800e44036c003c0328240006081ac5d001e2880b808022b7001c3880184d74f8001e50a3cc00060800d8701fb60810408000ef36fe6881540800bcf0102f0816e24a4dc0018080136d036d1480181ac5bc002c08000b38c45b4801c73b2ac002c080249b000bec801208012730015c8808e080134f0249e48068101bb400520800025080002924a24900f22b222c04a20800f6b01f110808c08cd68002a080cbd100292c80160369a800080806539002008806601f37c004e08006fd0069a080ca0868c530000848044080092b0033f4815c08080f5002bc4807e09160b30000108036036334002a08006a105de308004080002508000951c5eb9403028f698003e66710c009a08c5f11000018800208003df007364802808002c5183bac801e5fe30800aa05ea24008e0806c290076688084,
  0x32c30000a028794002c080357b03630480125de140002470c8c8001e0d286c00480801b730b9d3480700fea3c01b00800e09005e2c851c01bc3c000601c30800680809ac300d348806c080061f12ef80808a197624002e020010000e0801a2302a22c808ea7f418002605a4f4001e0805a17000c50801026a2100006033cfc00201df26c0030a2628c0046081667b000e8880500806557001568800c0809f3b001dc080284427700020026a500064080298300ac6880c208001f3168c148018084ff40012080463900055080700800ab501cbf0801201d9ac00120808785003d3880200800c892add9880180800dff01fa48801c080356f002ac082f66892dc004e3a38e8003c08003ad0b7ec0804208d262f00005c804c0800599002a6c80f208004e108ac4080120801f970167ec80b406250c044e080123100757880020801e950007348082,
  0xb2684008408038c901450c8030089bdfb00004c80305e174400722601e001c008000a7046020827e0836fcb0002448430082bc7f00024c8042081dc5d0006c0804808001b1080055701ca7100480801b6514166080062ef6a4000e08002a5006118801608008c36f423c80e4080f4750019748002a1d800007808016cf0b2a308012091abe900003480a682c920006e1fae0c000415fa740002053378003c02c5c000040800b5100fa08802c0801c4501192080e208015c1000f5480140913f1100002c8004080157d01de14806c4fecb400660802d43002958813208d6531000024860695701800d2956e74000e083f875000038801c07fce0006e080017b00a3248094078ce400260a34445000010807816b260009a080170f0426848056525c40004c080021d1ffc388068086eb55000098800607baf4000a5faaf8004a0800a9f02172480040274a4002008001bb560d148006,
  0x1824900020105c70000c0802e93000e688010099ea7b000018803e080016193529c80964159100172087cb350000b4805408048a101305c8140123314013e0800b15b69c3880580800fa3020148806c062280012c08d1cb90000188014100003507970080243b5c880022129bc4003808e69210000448042256480001274f30c017408068870021ac803c080024b08c6a48040796cbc0146045dd000540825d030002d880a009acc800360460d4000cc4e294007a49dc30002a0801aff1b01c4804c540eac01020800e210db7208582a3281c001807ac04001a080003b047a08801801d64800b25993f400260583e8001e0800dc7001b348010115fd4002408003f50e52cc80b408002090c993c803c98fbd4002069997c005a08007550026e0801201f4b400720800ec30d4398809c080101f010360801c0801d9501aa48800e,
  0x80015106dd7080200800eb7006fb0800608005cb036b3c80181675cc0018d30f6c000a08019810297308020081177f000190804e5bf4540024086c77f00004480640845b9f000354801a2967b00018080763f00142080880800071080016f04c771002c0630c8001e080230300522480300e03cc003c2aaeec0196c27ac802640804f670075308008080173301a32080220895d2900006c80660802239024690843e080496d034ddc806c080038f02a44480d4080585d028bf480480800551012dac800c3e49f4001206297800ac0800be900ea90807227906c00020800713047b58801c0803623045a508002022c540052080136900c58880502ac5c800300800b57007d78801208821ab000034808871463c009e0801b550038d880300800577002b488054da56300028048720009c1f303801ce0398f40002080207d05d9c880720801a11018c1c80a2afa320001c05e2a8003c,
  0x800a970670748006687df8003c080c3e9001ce080140824b4700008880060801d63028ad4804c08001eb01782c80623957d000400801b3100fdb0803008030fb00f0f080960ac92c008a08009c700f3f082d6084e4090001448126081186d0045a885b4569b300048081b79f000c80804e15e08400160271c8000c080341b001020802a080e3fb0009fc803618000079e9820802a08015050c1494803c0800d3f03ca8c801e08009fd001f68806250d0bc002a03f340000c1a0be8000c0801183002b30807e08095f9000884800a0804d1b012480803e0804d6b000544800c080081507afec8040b63b74008608029f301ed60808a08006f72c3a44806608000350cfb80800a08062a5001b24808a080514900520882ca08c15f1000054809c02117401da628c3803c60800175934a7c802054f76400300800e8f00399480120820e2b0002d88048339758006c0805461033a60807c080085941662880080287f80034,
  0x8000a3080011966f00d00740859e3d000044801e01dc600592080092300a62c80501102c40030080004f47044c800a06b5c800020800269007864803a094950001a08054a9001f24801e0800e3b00160080040c8dd80032080023301024c816e10bf2801a40816bb9000110802e081485b001e3c80081d1344000a81a5300074502a1800762347ec00240800599002a0c8024080aae900018c802c31492c007c0a570c500000c801a080025f0e6678805e0e83bc003c01e174006608006490054a8849a080028700c6dc805804572c00c0077154003c080063d00348c803e080a7d7000950801008001910168f0801808002814f776080b0117b00000c5c24f800a24b90040396080b04b00014880300296a8000a08019ed14c4cc800808002b30092e4807c08014e7003b348024542754000e08ad221000068808a1040b40030081ed21000164803c31c33c0004,
  0x22c9000c0066d90029e04b684001a08208cf0005808006027f0400220800cb933669080505b8a70004c0803f5f021d388008d60b6800160804a1d039b0480540800397b7fd5c80380357a4004208195ef000be08058082b31900015080065a43ec00060804a0f004128800c2ce2c000aacfb9fc0274100017f047b448384080007101f464802a0801ca50a3b18801a033404007e08073570023d8801005a708001e03654c002c7d88ec0046080010fb1ffd881a402af9000d8080006d05ba4080262c3924000c08022e50229ac8048033f14006006fa940072080020b08002a101ef59000a0800abd0026dc8114191304002a18db48000c3aa100003819175000540816ed9000448802a23e454001e2a8e580064080aee3001b90801a0801181001004801e039b2000545a81c8001e13e1dc001e0d5b00005e,
  0x810fb50024e4863603fb40001e08005cf804a5c800e0800371025e28801e54aa3c00462413200090080e2d3000480803008001a51ef1e0800c5a3558004820e27800607d1f18006210607c0022032bb0000809aba00102080645d004ffc8048082d665000514805a0800f59001478800424213000064d04cc000c08079cd000264807a0800517363e08803602e42c00fc0deea4025c08003f10dc7ac80680800fd900121480e89e49cc05360800ffb05d1f0806a05da5c006211c528001e094ef400043c71c4003e0806f9d0020c8801e0eceac0004778254001a122d40000a08039a100090c8030a19cc400320800f951e62a88016080067f09336c800e517120002808697c300003080360b751c00380806bff000a9c800a08000d305e6e080420828de10007148050616db4005408025010015dc849c10562400b6,
  0x84816c002c0807243000d3c80300801ac90fe18c808a029c00006408021e5020298805c080006d08000b562188100182d9550001e0801b41005ad4812603b51801000811ae500067881460e266c01f8082402f0002548486080769f0002c0808a080166d081a4c8034080365900b5d48032ce5c6000840804e37000e488018061f28001633f48c002a080006d025488802a0802aeb00897c80060800bf505ff28801808002230f84188042080161b01acac80300245ac001eb593080024080982f0003f0803808944002740681d8006e620f54001e185d40005a0817dfd00088c80160802a4f0010e080b40322f8003e081fa5d00058480120826aeb0000c8800a080035b00567c80020a4cc000ee7c2d7400500802eb1001cfc80f40800a815441ac804a25eb48006a02073c005608d8abb0000288016028bfc00d208000351de488800cadd8a000440a1d3490000088016,
  0x4ca0e8008410000113cd980800c08087c70001f88044080beb70008208004d244280146080358f00337c804608007c3b25fc08266486ddc00ae34af98046e081da9d0001ac8024080260f00ff9480101f10ac002628adf8001008013af007fc880060801b730c32048038081ac470000dc80160d80c0002a08ef7400180801525000ad4809808003a104130c804624450000721b216c006801bf64000a2e3bd8003208025d900103c800a083f8710000c08078080743f00e070802008094a500d07081180800223009420802a146bd4004808012cd062d6c804408000b50cfa548024080485b00adb48052080006b0e2d888104080658f00050082fa0830a5d00004c8232036a68019a0c7ef401b408020b101458c8044082197900023c80360801acf1a31588010081758d000a0880027aeedc0016c69ca80012080033b02781c8048080220f025f14800609c8ebd00001880182252280006,
  0x8079b10004d0801c042a68000204f0ac001617d438002408002a112b100803646c284000808099f1000fec80580800dab01c9bc801808003b900e5bc80561132a8003604b77c001208004ff102158803a15c8f4007208029ab036ed0809608000e9734e748074080003508001f304444500160800101140d9080a28d200400060800b8d2c0880803eb8b95c00940800595078d5c80020800ce5134578800a08315d9000324802a0800a3103d890802427b3e8004408001e77543a08034805188002c0805b3d005da080300804799005980805a1bf50c02e04e0e34052408001f7080028102bc7d002e08002590bb7888008055fe8002401bf10008a0813ba3000d4c801caaf0dc00320801fe100c3a080c0080081500292080420916c350000348004d3b8ac0056104c180004080142f017b20803e92f42c002422810c003c08deb53000014807608c29e9000018801e080206507ff5c805a,
  0x800815150aac805a1081e8008208002774ae9ec83360802cff06bf58800e08021490008748012080259f0006c880481185380018080044500b9a880220a2960d00000c814c01c1a403100b3ab4002a1622b800140800eb94ed7c080400802fed0135c08014083dbc5000388800a03bb4400180800329293724802c0800083080017b02117d000c0d540c00043f7e0c002c080235301195c8006075578002a088ca3100010480d25d5480003416e7f800b4080e0b700027080bc02d7a800f4029fd002660805cc30099748130063b4c005013a6cc011408001a303fa9480ba01d31801140800509002e40804603a2b400448a7d2400661b36e000160aa524f00000c804e08200c30000788090a45608005a0804d330008648012080d825000de0806e020e24003a08001d308003e5018c91003608004ff1b609c802c0866a570000a486720800a97005068802a22711c0192,
  0x4b21f000180805261002340807438ff38000c080029308003df0251c1002237dfc4000608007f7ade710808a0932f400020800e350022d880120800abd0026bc80221def500014080078d0fd5f880a6cbb85400180803c2901998c83a414a524023e03b14802122b3c0400600202dc002e0802ccb0253c8804ead202c0096080035901fc808024080244301432880b40800dc9005bb0803208012790016b4804c0810aa50009248002080006503e6b080b40806673004d9880340800fb54f8600801a08001bb2b6c048034080044f25ebf48032080064903bf00803a026afc0002080032b08005170046b9000c117ef000360bda6400640a86fc00a208006cd01948880e602c59c012408132af00039c80de080875b00928881aa3c4d94008c0804ad50021348064080229f06da4c8078080020b00e0c482be08019ab0b8158801a39968c000690bab8001c080021d04e27080084fd8000012,
  0x800dbd37fd4c809608006a3031fe080900800bf50138c0802c3d55980778080236b0bc71881ac0800503049720800a181fd4002408026d500060c805609fa780028080371b021e88804e043dac003803493c0016080364f009c90800e08076db0004ac809408000e908002c504094500120881f1100007880440800df30518e080520800af309fa74800e080063d0276e080180825001000590802a0803aa9019c6c8090080485900667c800450a7a400ea084f3cd0002a0801e06a074009e0802987066a588106045264001a08f0ca9000038807e0801327031d74863c0801af30844f4803008000f101c12c804c080044940fa34817071290400a208052ab0180f8800620e5a400520800853004cc8804408b42fb0000a0807608011631a18c4804808003f10318e4803008f0f53000024801e0803a31014628800e35cd440046aa9820001e0800557023ebc80121000017152340803c080102b00fd98801e080d951001464800c08005c9d1d4748042,
  0x80d084000608000b5021528802a080259f030bc480721840b000240803cdd0008e880bc0800137017bd080101101f000620803bd7005dc4800608013bb00b3e080220f4c14001a5b688800240801867022220801c080b0e90015d8800808025f900ef3880182b47e8089808091c90097c88042022efc0032094ed00046080018515b10c8026082ef03000688801e054f7c0006105cd00006253a140034032afc00840800b8901808480140800b5d001814800a08024cb001b4880261be8f40100080030503d53c800608004b1003ae0801408a85990000888030037a380024081eff1000fd080101978b0003258bc34002e0800065036150806e158bb400043d17e40018080025102daec8002081e6b90002f8800a0815601000ec4803c0800a8b1ae3d480620800c4101a49880540802f41002de0801008000590def008042080045d1c3b24801208011391da10880600ef8680006,
  0x698778008605579c0046080025108005e700be810018044e50003c0800269286038802a080a4e10016bc804a074d70001e08096a10019548054019b1c004004ac1c005a78e5c800260803bb902e2ac808e6c6630015c08002e7357d98808c044b6000a00cd32003a2080326300297c82a00800dd3270d14801229e66800020802cff00d16c801207a71000128922940072aad718003a08008ef00bff4804a08019cf039e8080062581f4001e0647f8005a0803635002abc80eeb4a428005c3fc0500066abada4002808000ef21ec7c8038080006d0d9a2c80060802b9900be4880280801105003258800808011a50032388046081a9f9000ffc80320acb6c300000880c40800815133680809208c1ac01ea0801a2d00b8f883f608272930002dc81760800f590300b080661107ac0036ae6dd8003608026dd0ad224804623ce80003e08005c900649c8058,
  0x2692c8017a0800463009cfc80380801bef001114803c04376c002a080007f080055d01ed49001c080022d0b1ae08038080022308004190282b10046081c631000ad48044088f1cd0000bc805808000ad1b6a5c80de3c7650014608029d50064e4800608000e9042178802e0800061100009d02fae5000e0802afb0237e081a208002bd1927a4802ab077680044247dc000a26eefb40178081273300470481d60800029080008b7a3aa1005808035dd000bd081a608020b900bdec808207e720001208091ed0010d4808c01d85400060800b3f029168801008001910800265022d59000c035be0007a0c6f82300000480040b3f7c002408034ff000ef48050080090507b16c80a008277b50002dc8086089f90004008007ed01c770806ea49d8c001042e5d4021e12c5780012080510b00daa4803418612c009e0801b5515f4908054022d98025e0812dcf00065c80ca3cecb800800808bd5000aa88204024eb00022081f5d9000084802a,
  0x8040bd004f84800404254c006208004450420e0800c081d9e1000538801608053f500075c801e081f5e3000120816ecf5724018008025e100a644840208463d50003c080e0080017b1cbe0080400800239db3480800e0800eb100433c8016080143b223ab880680b1b5bf000008800c08160a90005f0800a17a1ec00b6081aa91000ad0801e01a3e4002a08011d709f940802e0800251c44f64801e01e528019e080003d22947c8042d74ee800c00800dbd12442880440815cb50006e0801e0801c09000d348018110cbc00129658900042080725501033c8004082c719000414809e04da58003c4bebf0002a0800923024c1c800a0a1e0800624b7ef4019e0817d0d000aa8807e080416b0012d481fe080015108004a300b3b1001664929c0006376ed80018080445102e848805008db1800b20804eb301d7cc800e080058100bfc8805a08001f300a5ac800a08002e70557a080300804e8b03a800808c1049a80250,
  0x800ffd27a61480260803eb900089080cc4aacf8007608004a3009aec80800237c4014e080078d01299081c40c1418031c1ec9900014080187103ea088028080420500c2888002082ddaf000094803403b6ac004408000e908002e70102750028080032b04584c8002080107b1726d0806c0814e2d0000e8805a2dbbb4012a0815265001d108044080022d02061880280278b80002461b1c00b203591000060a237a500000c801a037690001cd6dad8005c7fee000072080038b01fa8480d6b7cc90009c809d480062080157d24a40c82440843bb50002c4808c04a4dc034e081d8cf0004a880c0080153d13dcd8802808006fb141f18802c0800da31965b0803608005277cec3481a8085d1690002ac803c0800b2900144c8062093a8e5000028800c207200003408001df0122b880063a26cc00301c6974000c0800067080037306999d00a4042724012c084742f00034c811e080590300f7f88026,
  0x8010910cdca483f864dbdc001c0801ec10018b4804408006b900f5b48022032670009c08d3d80050080dc85000118801e08286f1000064802a372db800341c254000123c7e24009c0805f11000b1c81bc0803ba5026bd4803008000a7064e9c80264354c0001e080265900299c80f6022898002e,
]

theorem S0 : RSFrame.seg 52065272000000 52065272997766 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010404504000515515005154501155114514155515555555455555504115554140154555551555554155514455104545554545555554555555515555555555555555555555555155545155555555555555555555555555545555555505155515554555155555514555514554555555555555554555555154554555555515155554555555555555555555555515555515555554555555555555555554554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555515555555555555555555555555555555555555555555555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065271991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52065272000000 52065273000000 52065272997766 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010404504000515515005154501155114514155515555555455555504115554140154555551555554155514455104545554545555554555555515555555555555555555555555155545155555555555555555555555555545555555505155515554555155555514555514554555555555555554555555154554555555515155554555555555555555555555515555515555554555555555555555554554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555515555555555555555555555555555555555555555555555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065272 * 1000000 ≤ n → n < 52065273 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065272000000 52065271991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065272 <= b) (hhi : b < 52065273) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065272 52065273 RSData.cov b hb hlo hhi
