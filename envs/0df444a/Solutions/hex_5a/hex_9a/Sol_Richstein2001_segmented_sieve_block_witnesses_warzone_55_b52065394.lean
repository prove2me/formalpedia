-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065394
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:59.807854+00:00
-- url     : https://prove2.me/submissions/badc0947-6966-4770-84de-2ffcc77f4763

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065394. Every even n in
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
  0x81361300063c80020410000016092064001e08018130014b88092081001b00054480400ce2ec00240800fb3043d7c805c080251300071c801c0800185014484802a080078b01f608803e08021fb0e3cd48012031ee8009ac36a1400267a4b18007e43d96c002a080235901da8880120801f510d64e48010082b00100020480540955d4d00002480ba08096a7000cd880baadef44002608012970db4d886f4d60170006e080169f0358e4801e080232f000f388018094b28f000038800c0ac3100006080d77b003d04801c0801145000f24806e3489d000540b7010b00000880240f9b80002e082aa3d000054802c0f2cbc000c04e4e400480494a4006a057750000608006d900651c800e080871f002ac880b82f91d80008072da8002a08013df1e7e6480166945a8000608054350096b4800208103990002d8802e0804bd900089480060800989001fb080da036fa41602,
  0x65544002a0f40b0000203cb74001c08018b90896ac80480804db1001f148008082f15b000a3c80161196e80008d9dd9800589bb0380036080084100273c80260583900058080015b0b5b0080180b59b00012187eb4006e080110b089ad080d008000c7080011901eb11005c08002f57689c885fe4fa604009e0e3fc001140509180004277c50001a2ba7bc0016465c30006c080159b00b808807a0ae9ac00701d2aac007401f1ec002808005ad7655dc80184d1c540038d0db34000408008bd0047c480380802a1d005b8480ca1804200014080003d0ca5f8805208002810701dc8002430310005e072a2c003e080398b01439880160800dbd032c4c800608001910a66e0803203916c003c08277c10002d4802a036290006416e978020c08091f3001370807e062804057a08000950b57a0812cb437380042,
  0xf2da000963757e4007c2f7c84005430765c0002080042700acd0802808001c103fc0080541512180012713f1c04d008444050000348204d62d24002a0826779000428803c080007f4696c0803a05d1ec004a0800c918b8fe8802e080139d02432480206731ec003a8a7938004434ee2000402ccfa0001e0806b0f000e1c801230f0c0002a08028db0016148096034d40001abb75ac00164e6ba0007a08001fd00f92c80280200dc00141e9e5401020806cf50082f080520800b29671fac80020b0eb3d000008806408000290bda8081ca0221d40276080195b002200800a02d24c00a2080006508005c903f349003c0800dc704c5308096038de401020800e350021008236d0d59c0006080023b0b5fe880180806511000658800408053ff000f30808c992308003407b9f0003c0800b6f00a5a8801e498da400a807305c0024,
  0x44b8803e8080909b003048812e08005bf035eac822c06b0ac01322140e0001a08b04c007c1ca2bc003864b98c000a08328550002d0804e08042e3009b34800e08000e50335d8806408022670101708020080043f59dbf080040248e8000e0800c9500650c80120801835003598806c0805707002c508090122090007008004a300e310806008002398b4bb0801253835c0054082013500015c808c03566c01f208005b3906a7880900800e593ad918810204ea1c05ca0805123000a30801c03a158000c0800065080013728800100a40802795003cb8800c4b7ee000400800829004860801408051c1014a98803a0ac352d00000c8006b7b418001e081cabd00081c80240800223772e0c80300a5a09f00000c80120801f4b00339080180420c000060835ff30006548032080013d08003fd025a31004e08037d500533c800408000f108001070b5bcd000c080094d26715c806e0801e4f017f7880460800a85004fbc80aa0467c8009c,
  0x1bda8002e087a5c00e60800b47170dd080cc08298730000588246080099b032134821008238450000c48292080015100bb08808a0a614c000611029800060805ca700f8ac8012058e1800540803637073e90803008006c5103bf08078080002528320080360804e790048cc803801c73c0084570c5c000a4a7618001a08016b50b34dc802a08068ed001b80805418ff0800120a9fb400100394ec0038080fed7001594807804b7540036080ee7300203881d808005510035e88398080184d00a8e8829208009c706b8a481444b82ec00a29b0c280014080037700c6b0806c0fbfc80030069f2800163cad1c00060836d63000060804213818c004408006a1776954802a2de2000018174a7000240444b8002201da84000202e54000220808a6d0001ec80080801843001dfc80061a35a0006412db1800660480e40122,
  0x951fd400120800463461a4080d68058fc01160417b8002408043eb0003e0803c08022ed066b08803408000ef08006f1016bc1005a0b12c4002076c43c00164ebd60000e0a83d4000c06c9440082080050901d17880b602e294002a0800649004e08800a080a309001bfc81640d3fcc001c081e1ed00009c846e01fe18000c08005ad01986083f00528c00038265970000c0800239a8b2b8804601b9540044c356140054084be0500023c800609c2b0000ab45e14004208019310139c88006033b940032080013708004b1028d49003c08086870018108054097168000a081da400681ca1f4002e042cd8002641acac000c0800ed555e8cc805412246400181033ac003c08717830001348042080524300f6d0808e080a37b00344480122ab4f0000203208c000c0be3c4006c080b2400220d88280080,
  0x26d0540546cc931800e40801d63002a90805415a728001e258dec002a080172306a038806e177a1c000454a05c003e090124b000028805a07015c001e08005fb006dd880340800aa904b8a08044083007700057880542135f000903a27100006140af40022080b32d009fc0805c080080f93dbb8801202045c007c03ccb4001402422c0030080835700bfa480120802da90182c0802e53e0a4012008020110015248032d37ec000240b76f800420aaa7400d8080051bd3aeb4800c080009d36fd54800a08f8f80050028c480246bf40f4001c0856a0d0000548074141c1400840ea59c0198081d8690001c4818a08000650d7e80801e02aa8c00203700c4000411454c0078092a06d0000248038035d64006a5d4d280030080012500dc98823a0800dab0117e481562055a800c0080155f02d0d88032,
  0x8004e1146bb080a4082823d0006e881383a21580010080006708005c902eab9000c08005a71b8ac0801e08031610009cc800206e200009a080cce5000c848018080013d8853b480062dce10000e080380b00438480120800fbb1bafd080640b87b80080080051b2da808802a48029c00580c7764002a080006108005650379b10018080014b01b900809c0802ccb002c88800e084ea3d000184809408021f5043c2c804e080836f000438806e084b5c900006480280802e37044cdc802002edb400fa08037d5039a38811408001cd0dbd208452186074013c08023d508eecc80083d2a3c000a69756000a2080015d015e648002080026b0c4448804c0801343007ec0800208015410179e48090cb61a4019654cf9000bc04ab18005a02b6640016b733d800120893c410000fc803e08da7c5000028803c080082101dd80803408032b701a6888042080b0cf00c02480020808bf7003610809a080019984bacc802608007b50051d08076,
  0x80a387001518804e08000a703dd7c812e046c30005e080024103caec800625b4080036080282106aee48036b246d000380908fb900002080f03f3080007205540c000a0802755000b88800c0835ca700069080840801ead1738c880de721a4c026609e120000c0cd6b800760800347067914805c0800dfd0413fc8004611cac003808002bd05008c806481b1cc004e104bc802e4080130d02168080a608016af0028748038083d001000104800a083e9330002d08068080026b306aa081780800fd3004fb080e61c9364000403dc8c00080801c1906061480600857bc00240818805000484801c157e3c002a0809ab70004f88014080bf87001150809c01d3080028085778500007880661d6034000219b8a8006a300e94002c080553d0009f4804c0cb034004e200bc8003e0803ba503b4ac800c082be050003bc815c080063d53203c86544be8e4003a,
  0x60768007e028cbc00120801e011a3dd88020080aed10003e880700450a80026466324009608000df035cf0801808017e90015808028a0bb10000e96ccd400662dfc08005a3faf34000406ff240026080253d03ecc08046081019f00219c804e07db6800c0182f28000808008f50179f8804610db8c0018080187f0068ac8012699558004ec537e400020966e8001e08005d100d61c804e2318b0012c080037300bb58801e15368c041403a7e4022e080732b000998801c183c60005008001670125c080de01ca24000a080015100b3d08044087c0730000c880042a3de0008c04a69800100802f09000f78802a02370c00560a063e3000008804608003295cddec80248ae49c003c0582fc00060800407a67bb0804e0730ec000601edc8001401cd80022208049401b0731ad4003a,
  0x82b5550001c8804a08f149f000034814203291001bc0800a4901ae088008216f98002a080017b03e55480180800aed0346e4801e0ab7c41000008802a08000e50190b48030020a14000a080092300cd80801a0e93b400464916400062c858c4010c020d3c01947f58d401f0080017b00c594800208083ff001d4880105d2388001427f4d000060801d75001a8480400800f7f00a734808c05002c0060080065516f20481e6025760017a080032b12df6c81bc092c4400fc01f9e4002208f418002a201ad40036094848002c01a9200046080e33b000a7480780a17b400180993b40098080051700cc7c800a24b430001a08050ed00107c80160811f8900051080c0080153d00531080420800fa300369c8048080055d03ab6c80120801c2d0007f880022a14cc012a3e1840001e77a024026002d67403e80dff8c0006,
  0x80002fbb4db0802a0888753000044804e0803853003e808084080166f0bfdf8818657afdc0006b56be0001605f6f4003e616dd80028647b08001208030d7005ba480e01b3fec03600b567c016c11f604000c086e8f90000e4800604b7f8001e03e1fc0014081ab550000dc804001ed8c00e0509cec01cc08023c50ba5dc8078074cc4000c1fd574000287788000100802b6f07cda0805408017c9011c28801202c8bc002c080faab00370c8036080abdd0073d08046080ece7005184802a08001c1009ab080b4057cd8002c0831b950000d080960800269cbc8b4801e52f438003aa32f6c001408001a50160fc802e08178e7000e70809c08004c100931880fe088514500004c80ca087b8710000788276086c04019208042d30452e8806c081315700366080180803c11000750802c08008210145b880ba08002c500b4348088080078d3d0e3c800e080002f08000350c87890028,
  0x80629b00178c808403770c00be02a720001a08001f30f91dc805a3509080094080028714ac90800608077a7000234801402d304001eab9ee0000a08047e1030414801a43b0980004080215f006d50801a08149050002bc800c0801dc007e21041800a202a9a40018c862c4001c4fb4bc007a08002cf01fe8880e4069fe000663ea53c002408045050003d48354027d4c00a2080d67b0034a081f23848bc000c08005d123f95c8072080009708000b504ef810022080425b026c34806008031f70019a4804249bfa800ce08db44010c0817275000bc4816a054b50001608443870001d4802408037ab038ed480601e48fc00060ba450002a7d262c001e3ab6600044087d08900002880360800f29286124805e281610046e0800cf14db164801e08005ab007488805608035e7005d14802a08000ad0800185062189000a080226700297c8030080a1c500042c807a,
  0x802ea30006c0800690c7a4006c57f174000651c2d00048080042d080048b00a141003008011a7000f60801a0801855043f9c809c260264000434f95c000e080a69100017080100812eb10013508054080006d0fc048807a08000c714e72c842403555c01ca0ff068003408001b701d5b0800e0807d770032e480720801003006670801e1643cc00220801e2f00c510800c08a1a43000018800808183b300027880160801afb001bb480d21b16680024080026910b7b0808408001cf08001eb028cc90044037780006608056ff0203ec80ca08027c1096060809654bf7c006c08008830022bc803e092987b00002080060274fc003a86712000481d4cf0002602269c0006092b48001c0d38000008080052902e45080040800b2d0022c8809608076030009fc83b40a6709500000c84b008006070026dc80380800da30011cc800a081db1f000090802008016bd2801908016072cfc004808380e10002648008,
  0x214e6000080c98b00018498ee0000a0805e21000f24802608001eb00c2c0802e092161300002480200e572c00180828f030004ac80b202a4b0002a08038990653ac8008080d9450076e4801e082e19b0000b0809c08001850495b88016080127900bf0480541333d404200218f401220800029086ce08004080560b00bd48801408005ad97bb90804c68f08803360843d4500018c81320727c8001e0802ff90046ec801404d704000608feb8006c080f01f000e8080600800935122440800c3c2dc8007803f548003aa5d20c000c0800577aab6448068080c91900708480be08007512351a08008dbb290001014c910002408098cf00a6088036081365b003f3c802c0b691401e015d71401b0074f9c00948cfc7c02ae08002e70cd6008078b34df0020209378c00f808005fb0053fc800a0860413000078800e080aac50002ec80301d7ab400a6,
  0x800761002118807808039a10449b8810408704990000b082e0343a70002008006ad0d95d08064080357b056ce88116080bbc900014c8010080a76b0001d4802404e7140134c2c74c001e080f48b0064d0800a0808f590001bc80020800eb11919c88028080093511f058800c08001f742cd50802a03b9f4001e080c7e1000840804a3bb2d4005e080033b0086d0805c0fe828027c085ac0016208001672c783c8240080694300044c8028080096b02100c80126cdb1800320802cef01181c80360d8358014202748c002447a8c400300824ba700087c80f00fc834000e0800449b9f4d08042080215f04c1548034bf6ae400262034f80054a8a2100060080035503ea5080640804be502bb188018019db8001208003b9b0ac84806c08056ad00141c8284190724023809234a300003c809608001cf080033504c429000208046250015d480460808ac10009a881320801f0100441c832c0800fad02614c8016,
  0x80268f00c6d080060807ef1009ab48028068c6400a8cd5d2c009245b620004608002ef00df8c802a080013d080022307b841000e0f6afc000608002b30692a8800415ca5000268261cc003c0801885000f74801608010c90067e0801203932400480810f7500051c802c14c41c00240d8634005843c044008a0805b010079688012080d099000174800eab99f800c608418401b059fddc0198a64f1405fa493c48001608000a74a034c801a08007370054e8802e0204fc008a0801ea1000ee88006085344002c09b60c00100626ac000c02db7c0020ccc5fc000c1953dc00100d1de40012111f300006080031d007e6c8024456e4c0036080067f0140108114080833f000348804a0805ced0003ec829a5e510000de13e0940042065e400016027e34001e0801f9101b198803608007c33cc4bc8012,
  0x800eb70465c480067d3e60005e08025730014048050080010f0163ac804606ff4800020820cc30002e480040800f7f072bf48090a60bcc0020228cc40078080035906ad24801e08012bf02bca08012080139109d07c804808014b70ee4e4801c09b0c400060800233021d088018082973d0000a880361449cc04a40800617011364820a080028710dcd0801408033c1012a8880300801b37062d68800c0806f83000b308034adb27800a418122000240264c8001018ffd8001408002a12c46b0801c080010f08001670766690068080671300db088066080b5fd000f3481000800c11094b9c8030080316d000b1c8006039870001a080010f012d54801c080022302fa3c802c20daac004208009430109d8803c08003b90bf3f0801e0801541003e0c80780496f4002208125c900252080500809b9500038080a0080227f007ec0800808003f13ad950800a09f27c0026081f80d000c108022081685300228c880008000df0125fc804e,
  0x801d5d000ba0805608035bf0046c4800408002a10d4f648036c36e40003c080265900b3b8805a081e92f00138c80bc080727100957480700962b0900000c802a0807d39002298801a08b8d75000014808a08000fb1f40208004089e2d300001880f6082a4a300026480660800095025da080200234a0028c0800049038e3880c208000970d6544812c083bb0d00004c800c0dbb8c008208002e35095b0802010000712076d0801008002e70051f08108473ee000e60839bc02461f5c08001c0800b6f31fb3080240806d9300100880420801d9f0079bc8030080016f080035900b13d002a3ed450001208062a5011e5c803e149350002808004c7048ae0806e080535d0048d4807c02198400320805abb00a17881560801c4b004a74828c08058ab015d448092080254f00b000802e080028100a07480180813919000204800608000e9080047f0113b9000e6aec8c00b808019a901a3dc80603a6d4c00a422e0c4011808021b3084ffc81c2141120001a,
  0x18bd0c0014080565f001c848004109a34005615da60005806633000660704f4000208012b3105160803a080002b16524c80500800b03007864801608056e70053a0802a08001cd2c9c0480240800a7b0454d4800c0299f4016821e6c4006ea5a100001c192be8007220a44401f4097266900002c81a20800d01010b188014dc2a70005a08006470061cc80a8137b94002208046c900e41880180a8dc8011008010a50ae8a8805224f684018e777dd801a80800f43002e98801a021854002a03dd20002801b6900050080259d00083080580801a890b34c0808601e46400dcc2367c000e080038f0069e0800a08017f5000b6480480800b8902522480200a2d04003a080010108007bb016f09005c26ff3000be2c1f9c01700beab405ac08050030026748028083aa8f00060c80140fe21c002a08029ab03317080880800985087b408030,
  0x82c5690000c080c20800e4b0106848048100bbc007c0800d21003fb480c211a370000a05826c0002080100313fe98806608007c300e3a480d208094630026a881f6080193308700c807e080002f080044309bdc1026608001eb060de483766bb18800080201b80090700ce800063020d4002e49497000127251cc004208004c702a4f880203136e8001e080047f0b4bcc8036080058179d1e080280801feb0009f080aa08007451f7954804207f8280016080098f873fb480ce24d9d00010080876b0059d0803c9e5b48008a080250705e20c80260802e010014c883de0d1984001e3a2500004603483c0284086b18b0000f48252082ec03000ae88010022ab800140cd48001025de644006a31f4b80056080f8b30009f4804608004cf041610803c5473680008080758b0003c88010087a4b90000a8800608009eb141b7c803c0944bbf000024801808062830002c4800c,
  0x4a62400540808f1d003f4c804808004d5322b5c8028080478300855c819a08002095b9d2081b008000a3044240841217b3ec009235e058011a0800d8d00119c8052080569b0047a0804e080904f0016ec800c0839ac700068480180800ed5116a3c801e08003f58c628080200807fc3007e408028490a70001e080553d000c6c80080804751000b44807c080006d058794800604b2a00014694708005e08036b9005a9c8014082d2f50002cc804e080055742ba58802a08166990003dc80063aa678001608081530078b480bc47ad3c00820803a630012f0815e9abecc027a263dc0058e080155f29cb2c802608002a10163d88010080a463000798800c34a3a0003c080050304ce788014035c0000180803b71019a30804eb80094003a6cad40004a08a97f300002c801020ec5c000e08008ef085490805a0805179000f2c801008001a584885c806e0812f9b001f408004080004f05fda88036851afc0006,
  0x80f277000160805e0463a4002a583b3000305cd6f000ae67a244002a0822c550000c0802c01feb8019208001c1104e2480160806983000a08807454a09003ee08da3a700002481401de1fc003a045ae00048081d04d0003f080f00dbcf0001a08006cd32bbbc801804aecc01c00800445587ed480320800599024c08803a080ab1900ce048008080cbd500502c80b80754bc00ce084373500023880041fed5000200850aad0002f08004080136700c2b8808608e2dc0076080007f0485d08020080614b0012d0801c08018c10a651880aa08051c100265c802808001a30742d48348080071f0053ac848c0806bbd00042c8032119e48003a089cf83000084801e01a4a8000608018fd0180848054047b8c00120811a5f0001e08066278664006e080364f00177880060463f40036081aee700010080882878b0009208289ff00029c8024065a7c001e0ab1a80036,
  0x81e00b0007908030047210003a0542040072200fb8006c106e60004e0800cf100191480321efaa0000c0809f23007628804607493400081f165c003a0800449199ab8803e1339f400ee8afea00188080021d0dd3b0816c080254f008628829a0801cf9006cfc810e08018130125e880f204bdf4001c0801e0712e634800c080476f00066c808c173434002801b1a4000608227e3000d80806e080064101d89c803c089af4f00002c8072080872f000bc88006c2d3f4007e87394000040804207016128808c0802f45000860811208219650001ec80bc0824ec002a0806845004850805267ad0c001e01a190004e094b6c021e0801025006818839c08001250129408124080068559cdd8802c2ed72000045d9a3800064af0f400260802629018a4080168d04ec008618c5c8000a080009d024b7c809c08001c90800397008ed5004403df4c002a,
  0x16dfb8000c0804b13000a508048019c20001e025d1c0078080052704c56c80061cc7e8002410c620009c04de6800809738680252084971500003485380803a1501164c80020801e8f01a1d0803a2a108c00180800fad5de43c80122d025800027a32340048080473904235c801c1cbdd400600668c40024080018502eac480780aac0400180800a81005c7c800c15a4640026b5295000162b1b14005a0833b230000f0807224b85c001402fcbc000a18e1900056081b9c100026c800409684c00080815d1b0029e4800a01e4680020182378001e4252f4008a74de3800100dd988011408000610800161244801009e02000c011a838930021008008db01de30834008285c1000090800808114d30000e0806008029d70049a0800c0802d4d03969880160838bd90001bc80780808f71011b74803c051b340002,
  0x80009d035df4826a08038e300150884e408001fd1ab5308134080acd9002d08806608021d7007f6c803a081ea0d0003a8801e01ce2400020800b1b01dfd8801603df44000227d4c8004601e42c00ec08689c900008c80700801fb5000a2c801e0800e3b03f67880120800d3f3e16248032d164b0000c083a8610001a880243a17d0006a06891c00f0080161300348c802c2a776c00520802c170030c081740807c8b0020b8802a5f6d6c000e0644780006051c8c0024d32df4000a080006b08005cb027d8100e636af24001601a4d8003c08011a100c870801e4c338c00201247840132055ff0001c15dfc80072080059319ec3c804e4107a802063c667c00700800125019a64833e08005ad1797b0812c06fb0800300803565022ac88024080123100403080460813a690000e4808a7746900014037b98002a02050c00d208070ed01ba908004,
  0xab054009008082df0005948068261f4400f4080392f03b43c83cc08000fb040cd4803808021e9018754804e100708029408008bf01e290802a05f30c000a0807ef1000438803c080002f08001f70da9d1000cb0a3a8003c0742e000aa8183240048080a91b00d32480f408006bb48f96c800e167dc8006405e17000060800f0d0a5e9480684d1e5c00ca08000591093808044080afab0001e8802a0802f5103e764801c0814a6d0001148048080059f0056ac851e0805eb700cfe0801c0800a670b8ba8822e080f4550015cc801e0800089043cb08062080f37300019c800c08003ad010dec809a025740002c08056b10004e880820800c778346fc801881db6c0032080c9790002508024080071f2af68880488048c8002a08440c000c08016af0028948006080040f0048808016083b267000444804402821c0046251340004e04b57c0078080017f080023903369d00200800233118ce4807608011270010f8803e,
  0x84bb5f00024080084b9970001c080017f00abd8805a0835cd500014480180f3d44005a0800f250028208048084807d00015080540803c9702ee18806e82acfc0016c736200030105b4000240800683117dc8805a23da2c001ecf26e8004254c39c0002831c80009c2f24a80018040b08002e08004430041f4802c08187750000bc8060080010f0587a480e2080113900bee0806e08028670007c481d20816cc10001e080180823a31000e7080b408049d303b68880680800b031263e8861c08009890f1d408074383af800100cc4080006080420502808c800c0802543013a7c8008b0c00c00161149d80014100e7000100e6b500074080a60300740880180807a15000c98805401ceb00028080042508b80080801a4500003c7ec5480016081b833000d8c8014080a9310001b4807808092b9001304807e08020e70040a880423a8ae4007c90f564000c,
  0x18ae54004410aac400942aee1400b608001b708002ef01b381004e95fbb40142080028d01bea080980809d9700035080e202bb9c032a950358030606611400ce34bc50001c0802db300808880860800a8b00ad44800a080064d06aae88002080edf1000254802808003b3069d7480625cab00001c04fc6800c02a4998007a4cff94003c0f90bc00301d80c4004eaae6a000160a87c8700000c805008001c901f5ec80a8502ef400040913a4000e100006b199ea0801808001cdc1d150800614b954006a08006075e22d080800591100204082c6ab00065882580801c990cbeb881440800af3b33750802e0b85cc005a0aefc0005439976800260f67fc000a080015d034f088012bc349c000e0b847800ee027d44005c080de190007548288105be4000c1c624400240d7b94008e1af388000c,
  0x81bc73000a808014066b3800c0191ab800726cd60c00cc244ff4013c075f3c036e08007ed0e4a5880160801b4100f41480e602ee70006c0803b210083a880760803fd3005c94807a08000979edb98802e0800f5b0a2534800208fb4d300002880401454b8003c09ea0000e608146a100029c8022021690007208007510cd524800208000f10a88088024080443f0350c08054080458f0025d8808208000c508002bd035f05004208001bb0296d08050284bf00082080ca9d000834803614c88000a808000e908001371dea11007e03072c00205661d401da0c6bc00042068bb400d60257d00216067fbc02ea080a4c3000430816602c904005608050ed0004e8804808001af3fbd08801808004a301ee9880040800f1722a910806008049e7006150800e080050b00c7cc800c082c6ed00008c80120802cb7096998801608004cd00e8448138080678500570c80423b0328006e02d0340010,
  0x3ea3ec0010080900700120c802c093bcc0010080009d0240cc803208008bf2401a880400496c8004212726c0012c59970006811b90000160800551027b1c801446d29c0024080008b33e35c800437bccc002c080006b03fa948022080033b4458c0816a080c50900031c804e080152509fd7080a0080102b004c50807e08017d50c6c6c80561413280022081ed8500015c80d42041e401fe08003ad087c80807c0804465001a8881760d001c01ba17338801e20800449192a34801e0803eb90010d88034069e40003c08001cd007d58800e0805213015a64802a063bc800a8080176304b278800a99cb4c004a0800943008260801008075250015c0805408001b708002b3027379009c3af260002a08003b306f504804e0bcf10000202f8b4000a05d13800a47ae01001e4080013d048b888098080098f3e7d58805208030e5000774806c0800bb71b56348030080614b01bf84801e,
  0xd7ed9800240801b9d010630801c083576d000288801a080431f0177d4802208098b90049e080380b62d000ba080082702a364800457e0c4001a9b050000400809bc5000480802408000a3080010703a45900720800b6500782480620395f0001602a63c00a4082190b00010c8358441c9c0074a366dc001c059c1c002405b1ac0126080006d080024109a75901f808045490006788168452bc8013e080087195f664802c03e0540028580c7400080ad6d40010080018d1b117c803e08035bf009f38802a0d21e4006c08001e76a83bc801e08000a30800c080340800b1500f2b88012080500303753c800e08069b50087b88054113e90000a58b2dc0006080099b0044d0802604aa4400660813d83001c18806408004fd27e6d0800e35658405ac0800089105d2484240800e7d0012fc800c0800bf50046ec80480818215000324800608020b1002d008014080097703bb78803a0800a930017948038,
  0x1c6480012080184d06cd548012271d900016080010f00d14c80320803167000dc0801e0a8f34001c0757d4001e0825e49000210802491dfb8001e08021f1002cdc80142b025c0060080062f03ac3c80be300c78004a0319f4011e34fb480138080dccf000648824212db4403360800b99001a4882220801e2b00092c800a08007d349de20801404dcf8002a0a0db1b00001480220800bdd09df208006080027701ae8c804a0801fbb013940802208043eb00ad7c804a080009708003a1019d79003408448000240800755088c9880c00876a800320f613c00520818f25000210805098f110004c08001192c37d8804408026dd0022d08064040c0800d408009ef00ed808022a165a400e005d314000c08058a3013204872a25917000300857d0003c0801021006f488008327878002819e948002c080003b085a80805ea2bf4c003e08151750002088018,
  0x6d4ac0026146e4800060801357000c2c80240802e1901b1fc8052080039700d140803008003015d85e0805404ae38003208005170073ac807808070910019fc8006079018000a0801e4f18e1248044622304007208000711dbc88807601eb0401383a017c01880c3b6cd0000048240491c5402ca142a68004208005bf00bb94805e18ba1800629a2f340016135b88002c0352d000220801a3f1483ec80380804a0f01204c801033fbc4001403ba34004e60b188001222360c003608023950736d880e23a09bc001e116778009608008e900891c803635d930007e0801d35019884826403f60c05c0085ec730000ac8004080017fbbe5c4801a081a34b000310800608003b30bd22c806c2e2d84000a080038f007638800c133f80001e1721f401742082cc0084080016f079c2c804406acf4003c0805e85004cac801e,
  0x27d64001e2535e00022080058f1dd924802a03d248007a6e114c005a3b40a00028080518f00ad10800c100002b93fb888080080cfd1003e788064080947b00147083bc0802d49003fc88316087b4c00ea0213a800300b4078005a267c6c0032daea8000360273f4002409b56c300001480160806d7b001920804eba2c640002080023b016c00802a039ebc002ec6cff000140805fe3017278805e06de3c00c808390950000f4802e08003b3a8c78080660dcb6c007e66c528000208019fd017a5c8052133a70001e853fec001a0800b890cda60803401baf8003e1cfb1400de03530000100800419006720806c035ec806f01d971800186f1f38000e0804faf00500c80100804717011a9c80c2badfb800068a7534005208002d700bb08808a45acd400380ce20400ae098e580052,
  0x3df7800580800a67015c48810408014b101ccf0808e53439c007a07e6e0009ad2050401320806f11000dc880c80841d8006ca936a00028080432503975080301000083960ff0802a08017cb27693c801408204a700172c80484b75140064a7bb6c007e08001a3269b2080208ea0600396080082102d6a4803a0800017a863c080ec0800eef1977e8813208c2ad7000014816213c6c00058080025f1e7650800881b780001c136ae80126080017b1b00fc80120809e51000ca8804a0f7ed4009a0807e9d0007b080660801acf00558c8008609af40016080021d00eda8803008021130da4188032080b3770014bc8024080a56d003ecc800408063f500d884801402ee4401f606d1a003c802381000be080179f00234c8054080e32700048c809608081430009008060080c029002040802408052270282488014bded5000060800565398dac80120801c33105760800408004810076f8803e,
  0x80059308f1a8807214f9dc00fe8ac568000cb69a20002e08004d5321054807808209cf0001a480120807baf000270803208050930325848066046780005808670f10002108494252538003c0c26f00052080013d08002e70257dd0026080002f08001852a9f41006408012291c612880de08a5dd500005480140800d4f00443c8042080023ba35eb080600800709064df0801c0808a6d004a28803e8a5c240090080cfb30030a4801001ca1c02ea3d4488000c08013072e50b0800c087ee6b0000888010080050bc5041880120800d035597ac805a08002774211a0804a31970c000a080d70b003258804208001fd00eb2c8020080dd150006a4801c08516cd00014480fe0800883005840807e23049404ce08011472bec088096082df8f0000ec802208fc365000018802a1287240012035040003c08002dd08d52880608557f80054080085101a520800c03c468011658f54c002e0800c91001440800e08010c1000d94801e,
  0x80345508a95882d088b418001c1a8f80000616d84400080807a5f00286c80480a83ec00765e6f3800240800ffb022b6080420822cc006008015c10025bc80e608005172cab50824cb0843800160810f610004ec8030081fae30000e4802a384f78006c2f0340002405b36800420816bdf0010a48008080085900269c802807ea14007808025d90b1a2c803e085ec570000c881da08011d702a98c803c486fc40010080100f06b01c801e0800035080004f055aa1000c09958e7000018803208000fb01ab0c801005b584001e080e83d004f68802c143150005808002330800935007bc1006c0804b1f0008b8804a08023f30008ec8016026ec80018057c780018080892d0089888062081d1cb0005b4800a0b9190001808267770000c0807e0fcc9c002a0ba6900024033378000c08029d7011fd0800c58df2800a80803b1b0027d8804a1784d400408b11e4007e,
  0x107d5400620800bc300bbe8801808003fd15a508802a08004c700e0bc80120800acfc23200800607a2040006080035fd783e88010080016f08002e305ce6900186bbfc8006805046800660800de515421c830a08063c10019988038087cfbd00003880d60800199278ed4809206b1f8001209bac6d00001c801c2119d400ae057510000e05ceac002e539c5800247ba4d0020c8f86b802400806fa301a10880220800d8506672c810a0800175025940802208003a9031d4c80120a906800120c5c4c00441ffb04003c080160f0a76a4813c080078b036924811409faec002a0a0440035c514e6800100467e800500807f61000d58803c0801d210011b0804808011ab0805c0800c5c7d18007e0803afd0013e48052080762d000ac8803201e44c001c0804601007a4c8042084cb3d0001988054080004f1716c08014080e3e10003f880a00586f8003608000b50719dc81ca,
  0x803b2d002220803608065210104f4800e08000ad08002a5019f490064080a44d0018f0801e026acc00f0080c5d700093c80bc48dc1c004610f3b0006818cbe0001c08013eb056238800808021b500831880a02f5a580026a620c4002a0801e2b000de880228ffd9c005608001370787a8804008005952747b8808c080028707f730802234ee7c05f658d480007c08187f70024a8800c12bf1000326e9894008e0804e19023430808a0800cb94874ac811a080010d03a518800810a7e800120806f790014448084059bb4003a05d58800063b994c00962589c00014458b88007608000e908001e7047c9500260800fb302a620805a083063100080c80541810ac002408019a30340e4801c0801c190637bc800e080098f019d38803c019ab0000a089c66d000054801a08004bd00522880100802cad079f08808a02b26c04bc0800edb0053648162041598000e08049550004cc8058,
  0x8002e70118ec801802b374021209b625700001084d8080007f02d1808032080dd6f0007348052504768000e0808f8d00068c8006081260d0016308018c03ee0004645d80c0008080a9850098cc804c094ab5700000c8006080098f003960803c0800b8d049d28801e08387830002ac80300800b51004ddc805a08008c30d41a8805c06d9a000a8a80b5000e447867800f00805683017368803a1090ec025827524400ec0819499001714803608052090044008040d648800030080556300816080da083d9030002b481c6090ae0004e0800853005d0c802604e8a80054080221b02c21082380cb8e0022a0801ead017054806008096fd0079048016d2a3e00024080a4d100307880180800e4b0a07e880020808bf7001d2c804601c4e800a80e1a680044080563f0008c0800c0801b3b070a38801208002e3008b24805818c5dc000608005570049c880924a08e401f801fa8c000a,
  0x8041210535f080461f88dc003879a9bc001e080045d008668802e08147dd000114800e1ad7c0001608001f3571674804401cfb4001e0800d03387f50808808140f3001ec08564408228026a0802ccf0019a48030080008308002f901da9d006e08a7ec1000028803a08033b901e63c803257289000181bd66000240800fd900774880f0082c75300029880640800c89550fb080561f3724006c2e6ce4003a0800d3f0016f8802a080c88f003774801a42ff10000419fd580002080285d08f224803008243f70001b4804e0800101030728803008014d50047488046087482500006c802008008bf0f82dc803006c6bc00360804ea100a430801e77963c00ee080059f016878812608028f702958c800e02ec10000609db740054080319f0011ec802a02cd0800521527cc00561560c8007201b874008897fdac002008063050017848012614240002a8aed1400f4,
  0x42e2c006c08080a500022c800608013af003d48804608448f10001748036080cb0500039080084fc5400004080080500de78801a080004f4f892c80120802303001120801808623c30000d0803c0b69c8000c08261e30010a0803c08037d5000f68819006c858024023d9a800f2080b22d0010c480dc08021b50f4adc8056089b17100004080100800377c42360801a220754002a08000c709417880460800cf121c81c8002081b86500152880360800c9d008fb4801808016930030bc80f608032cb0005808040080011920bb0081340488780156083bee10006948034a77d8c015c083071b000444813e080051152deb08018080006b0beb60801408008efb86eb880220971ac00ce01da08006002609800d0d73838021e0801a3f001edc8036080887b0063d0801008000430627f0803c0800067364458802c61f2a00010080001d080001f555001005409aea8008c03b2c0002879aa30000608005c90097a4807a,
  0x8000ef0d24ac804c25b87c00020802c93000b3080300c7ab0001eace43c000a0800047080010d2437e105180800a81005f90845015bdd0005e327f0c000c0800c731700f48006080031d0609f08054c05fb80056080010d0256fc8036be40f000100800c9d0c8cd0800c07d29800321b9f1c0006022dc800640803e0500264080020f922c004608000e90a61d0802c0800f4301d78880c4044f70002004fa500078081c0910000e08028387210001e3c5a6c002a080074f08cc408006080124700b694805049a5340018bc0bf4009a01b3300054080045d00691880a807d2f8001e080368b0714e480180808dd900027c8018082385d00018c80ce412600008284ad7c003608006c5045f3084444aad080398080a26b00057880283d5f1800663f714c00784b363c006c08000c508001cd0281f50026081103b0000f88072611164000c,
  0x800f17001054802808093e50004ec8054032784001a1a5db0003a2a00fc0036080663100045080021cf6dc00360809e87005e00804c08be60f00001880ae0801b5900e274800605f400002c09c008005e47460c0020110e340042c8caf8000412e6a0005a080285b01dcdc806c0806fe901056c802013993c004080586c002a211380008408c64930000488050638c0800dc08001bb0800313008e21000c0459a806e017f4c8004e0803cd1023f9c805227b53800240801fff0146408104859a0800282498e800b40800bb795b5008054a97fe8001250ce74001a047800001e0803571068d04805a0601100010082863d00039080c808015832f4aa08064080009702d5e8800808023d500b0c8800607281400160800c0716cbf0808a08792d300015c80320800989004258800a080033b00ef34802a08222c1000690800208005e70985fc80c0,
  0x802d490056a48018080018d00e05480306ed814000c09a8f400960800dc70051d0809c177208015c082fbd50000e0802208007d300384c8020080154902710c801c08001330839c48080037604046c080067f002a84817a080115905c508804e29da5c000683bb30000622ac0400860801609005548800a0550a400e008005d101ff4c802405e69400c408002bd220ca4803e01fa08002e08017271c66bc8006050f10004208019cf11010c803c04fa4c002c08504c10000ac8028bd26f4002698c1e00076080157f001284805a0817a1f0012c0800803e95000240801d410007d88078080016100b828805812fca8009608094e700060c8026085f0ed000050802a0804e9b000484804297403800a6105abc000833b734003408008ad00453c805a080133701578080440800b7b0037a880c608010e7000eec803616e800016e01ea3c02589050ec03fc,
  0x1067400068099a97b000010802e02391c00240801613004ca48050080026900dcb480460a3f200020092b4c7000020803c0879681000038808a080174101a32480720855bf1000070801c080009508000a302350902120e416401b6080283f0565b88012086227b00002c807c09f88f900000c80a8080085d028bcc801e080004f153d80801208016db00321c8050081c1db0004ac809608eff00016080289705966480480800f0b00159c83cc080390101215c80240802947000ce4807818978c000c0aa40c001a02f858000a199794003c08114d300243c807a0197080030040708000c0801d99004240801605e76400420800c0b0182d0800e0800a2101aabc8058080214f0efb8c800e0823fc500053880580802755003678805603a24c00dc52014c01c20800de700ae9080c008001b70101d080a8081fc00042080062f493794800e06c860006a080149f02ed1c8014080f34100023c8024747ebc003c,
  0x719b3800b01be2e8003a080025961a7548042080abaf0019b0800608002b300821480180805b9700078c802601ee0800480fb8b8000408020330012f0801e08002230ebac4807806f81c043408013af1166a4801c03bf04001260d9200050080010708006ad00eb01005e28821c00260800649a74a48801c0e22c000440800985002798808408001510eadd080ee1f620c012e08001f316e33880d6082ba0300009c81220d97a8004208099af006af480e80251640056080a7ed00c178803408005db00d020809e0801a170bdd548070080014b03c6cc805a03327000da02dc5c0042336928005e080dc9300122483a40491240004086d12f000024814a082538d00013880300805abb00031880085444f800a208139310003ec800c299b1c002e080398b000690800e3d6204000608056f3000f28801208123d90001ac80040818a910010bc804202bab801bc081339100198082a0,
  0x805bf3000af480061332b80072823acc00f0080211302f44c8060080013315b54c8094025e9c001e080004f1f800080ba9b00ac00c008003cb102b4c80143039dc004e87b458005405e3a0007e03ca7c001e0835e01000088802a080028d55f58c80ea4dd5c0003c034df8003c156610001c0802c2f009bb88026080336700150482880800b89006cf4815a080052f0040c8804401f480001029fca0002c080a9eb0001a8807608032ed001d4c80e0081d43d0000ec800a1b466800ba080529d0339b48012080ca01000e7080ae08264d7000114808c0a036400581fbf6c00bc02628402140806d2b0007bc8258081268f0001a4802643ddd00006080014b08001eb0284e500be0800fb5002da8803c5fac900038381f80002a0275e400120814bf3000758801c0c2e5000b602c02401da0c2f30007808047b1001fc0806c0b028210000088070,
  0x1f589c03cc08018370011148150036dac0016080018d06a68080200c85c0001c089aa8007808087a101321880480800bdd0efb9881be020894000608000ef0800139017901000442e268000e1348b4002808070510070d4804e080005906d29080541f59d8004a080395b00714480160800649004d588002080977f00381480a008000ef0800239143fdd009209b4a00100080033bad32e0805a0802a890036e4818698bfe00008082fd4f000470800c136be800540d01f0005e11802c0348054414000c091c5c00260801319028f60801008003770b2a40806008000fb00e7008012063fcc005608019310105108082082f32f00090c801e081b6eb000210803e2c1cbc01ea0800d2155a0a081b00803cdd0006c0802601d344004e0800455019ee880421de7d4006c0608cc001008000c708001070b1dd5002c0231bc003c08012bf0038bc808261b348010208008210a48448008,
  0x7046c003a08005cf15aef0804e07ca94002a08000670f4b00805c0808fd50017f88024080001f0800029707e010054054188002a0800bb79c554c800a1d6c10000e08092c50022b480340802b310124bc80b42ac81c05ca08f780700003080080227e0034898dcd000ae0ceb3c002e08001f71103288008782cc800340800101954a20803c028cf8001e112614000208067310007b8800a9c2a6c003e473db800060a742c000c03f57400300db7cc002836c324000c20481c007814c6c40014032524009408cd84002a080003d080007f11e2d9000c08049ab002ac0805a01eedc0008080009d08002230b194d001c08270eb0000b4802602d6e8002808110b10004f8803c028830000c60a7e8001408010210c39b080de0816769002a7c804c0800f590811a4805a08000c106d368801e10160400981a6c9c007808010b100116c8294,
  0x2529c006e08008056adab081180800737007620800208a695700004c80241423ac00ba0198a000044d8ea80056074044009001c25c000404aea4000c01ce0c01be1667f0023208005990d92cc8128bb11bc004808003e50197e4805e080211300f150804a08029e30633a480fa0800347080042d00b719007e084773b0000fc80260800cbb001de0806a0c741c000608042e300324080e6093ab4001c08000c1013b0c80a201c78800380800c2f86ce28801c0800f9505b7d080e6048b3c0036076af8000c080059f573980800408000430b2ed8807808d6067000018804a032404002808004c72a201c801e080023308002950262f90320843aa8026209852c000808618c00727d1f100078083b2ed000380804c080017b048fa880cc080028d00a950819a04c3f40054bab6b400103548ac0092083868100055080400801933000f308008119960001e,
  0x11df6c005a0805bd500174080440309f801b625ad0400de7674b000700802b6f0499b0800640722c005a0804c4b000570800608043a50018e4801e02d2e800321fa174001e08002410abad8801c08008f929bd1080380689e00010042b4000540801163001398805c08002e72521a0800a0801d890060548068a2e87c00284754040092116ea802ac088872d000070827c0800d8126478881621485c4000a084d8fd00006080182251b0001e90911400020a18100030108a300010243630007208002dd7e1bcc80180291fc0056bb7170008e080040700eed4808041e2c401361909f80068052c48001208007e102e0548018080199300b4a48004080e2f3000e648054080236b098a84801e01fbd802fa08007730029c480860802ba30b33c8800c08008bf1be180800a088ccf500003c800c08057070011f480ba8497e0011a,
  0x8066010003fc803e2417300016084079b0001d48060080069d2ac54c801842a77c0090d40b8c007a0800095033f408070085fbdf0002a0801e8d92ac003c080016108002a50447fd00264cdf60001208015290568fc80fa033ca802700f41e80008080044f6d52688018071bb8006a4295dc02dc08005e70e556c822208001df00ee3880142d67d0000c04445800482e1e88002a080169300fc4c802808012711111d4801a08007450b0f9080160808c9900e5148030080017f08001d300fb7d0050161b4c000c0805921010d5480b208082d50027d8806601bd74008c0802719005ddc8102080c6230003208208080033502ed108026080178d001d6c8006618478001208051cb0225f4802a17af40003ca14088000408000e90f4bc0805a1f731c00b671822001180e3c1000485bcaa0005c08055c900888882b8073f7800fa080038f08005d1007b0d01ce080025f1f4058805a,
  0x224690015c08029e900a318801e0800ae7027bbc802408081c7007b7c80464862880006027744006e29e8a0011e08035dd01cdf4821e0801c27041d28804c084ae4b000330800c081732d000168802c08150df001460801c0801115021e8880121615d4013e24a3980194081e107000fe0801613452c00e008006b9174d9c802808020b1003aa481320801c4502568080e4084f5250001c880c05505d8004a080017b080033b00d3ad0016080060719048880780800f5300c5588008028c1800b4080510b01b730804808000e55bce80802203755400320331e80010080003d066cd8804401b8900010180810001e0803d1f003bf4800e2d4198001808279b500018880300e61b8005a080399503122c8198080074b3c2cb481e6088a81b00006885280d8f58001e0d801c000a115848003808004c7007af8800c08002f5007a90800a080735b00386480423901f8005c0813e8f000a00800a,
  0x33e2c003633fc0800241397e0003a11ace4003e084b3010002f0803a080016f080051b0175bd001e8acd80001e08115570025d4806201a180005a081297f0001cc800404b72c0038b4161c002adb3e00006408001910b0c288336097176900000c80362b8120007a098c9c003c09887c500001480480803071001174804ca14d1400e0082996b000634805208001f304ba988018739e78002008001990099e880c005e10800949b2710002637e1f4009c0829f57000304811202b578017401a7c0004a020f2c0012090a27900003880100800463056c588078024dc8005006c418007008001eb0ba798803208016e50ae7cc80d6081c08b00022880d208ac2df00002480ce0801ea10fb5b8818a02501402728d923000b408059450015b8800408000a7115ec08030080cc0d0071a08074020618001608003593093b48030083d6010001bc80ce,
  0xbf4d4000180800cb523b3d0805a0b8f1f10000048058080438b05427c8002126ba80016034aac005008004a3a2dd9c80108f00ac00cc086b60f00018c800e0809e27000368805a19fd44007c0809caf000c548038081739b0020fc805208006fb129fa880c8bd7928012608f76ff000044807608004bd1bf1808048080033d004ef0855a080017b08001b7021d3d007e080c6eb00014080161290540006080071300b0588068364be8000a081270d003bac80620802333004f60800c083f7cf000088800608344830004dc80820800869011a1880ec021a600010080246b000b40806c080162501d058802c237c50003a64fe24004a038eb8000408001c1080041b007e0100021758f4001c11ee84004a080548f00071080420800185080022307e29d006407661405960f93c8034008001c9a63038803e02f18c003408005158116748056080020961a698806408083b1007da0803608044bd0020dc801e0800b3f0040688032,
  0x8bfd7300003c802c20634401c808461ad0000dc827003601c00181e11cc048a08009712312e880a208002e3005ea4805a08000c105e6e0801a3a11ec00180802d1f006f8c8058992fdc002608007d3004700800608582c700002c800404569c000c06e154002a080091d00a38080260cd0b4001c080e4530032348036979770004805a900008c08005db02dd7880040802f57000a20801e135174001408d586500007c80b416316c005a1090600004080314505a048801a3ce26c005494b16c00240803a3100ed2c807c2ba484003c02316c003e120d58000a0529d400e408001df199d7c806608035d5000660808601aee4005202c3d001200809fb3004710804208033f103554482a808003cb0053e48036776d50003c25b028003408002e7c6363081ec036ac802f40800017135810802a08000df0800335033fcd002ca6ce740072,
  0x80730300118c80460800fd1003120800c3ee5a8017cd1699004aa0829f65000124802211ac1800489e05f8008008024f50025888070584c580030080003b18c858817c080817d002450804802f1a001786bffd00096080127900b4b4802a273b1000020802bfd00208c80303ad014004c08085ff00456c800613f428002c0249b000784156a000828f039400320807eb900045881ea02433c0386091b6ed000028812008309800ae76f49c003c043e74000a08036cd00081080a808001a5197760802c0e10b8001008012df00cdc880320802ed300350c8022080028310b9c081200801813001f80801e0800d4f70302c8008080092f0092cc80460800b29624fa880860ada8c00100800d1302126480860800b2300e4d0800a13d6c40092196978008a04357400464101d8003e0c1e1c0016080006708000c70610b1000c08009d9001d2880ba,
  0xb4c77c001c08027ef00099c809005cacc0096080116f000f30804e080122b02139c8092232b10006a2a5004000602cf10002a0802cff0008048006070fb0004a48c92c00240802e7901af0c800408032d10007d4806e0b0a7000280732c0002a08000b5080027715b42500ba0c67c8000c0800e1d02e62080241ff9f8001e08e93c500002480f6a28f10040a081bbc01e608ac20700007081f806ce20001008003370051008018d5a410000608010af1b18fc8042260ac00018071b50009608115eb0004a480300a7ba400320800dc9393b6080160c43d4002608011450062c8801607ce2400a408005f3071164805a0800d4f6b7b80800408000df08004d50470e9007a082161d00109c8006080021d08003a901187900be194de4002a5a0468003c08017f50027308006080135d012bf4805c025bd4003a02f1a8003c080098f005880800c070ff8003e,
  0x801fe1016e0c801a120130003a3de8f400b6019e700030115a900016080124700150c800602d168003008045ef0014e8801e01d334003608abb0b00003080ba10c6bc00de4c11c000bc3a2c68016e399c6401c208040db0210b8803a0804c1b00141c81920aaf10019e2069c401f80800bcb00351c8012162d80000e3f7fe400247945dc006408004690089948032082df65000230800c4f5a28004e08000290d1344800a08007db00a48880081bab28002e0800af101ed2c80180813c990006b4806605d8400026bff3a401060bda3800bc038c9000222dc81c000808087bb00085c8066115af002640989d80498053a98015402a7b0004a080229d00145480360800fef01067080100811d650009f0800804d00000300b1ee00016b0bf7400301aab94000e08000c108000e9012b690012,
  0x802eb7020eb08030080051b023010805c09d8cf9000008804e79d294007e08026c90120408060080033d8990008202080006d035424814016505c00a2091a7630000288118080079f00d18880840801af300db00807803141000441fe5c800280802ecd006978805c98e78000245204a80060a20cc800360814021003934800c08145c70000dc8028080059f015fcc804e080056504a98880243f1140002c09a73803842703e0004608068170009b483b60288b80010081bfb90017b88096080017f017514808c080fb17004034802ea258c80078080014b08001510c5aa900980229d80048087959b000098809408185cb000450801208221ef00030c8012024768003619644c001e1c3020001e081bf23000f9c802037b884004008b104009808e65b5000064801c5aeacc0006084ccaf000030803808000c508000e30406010018080b8190049f080640801a2f038aa8804e080002f11181c8024,
  0x8001f78300ac801208003e5517b30800c081e71b0006a8803829b14800780800a49005f78803a1203fc01f80ffc2405280800463057b4c82be6db318002c08006b9006a10802a0814fab00116c805a79a2480004080096b0c7680805008005090ba3a080100800025080006d56a54100180800329d90b908030080e4c700021080441f93e80012080254f001d8c801008002410a9f8c802601f4f8001e0497bc002a3f25b800180f56c8000a0807f3d00e1fc8024038c4c000e01c5a0000c232918005e0800d690020dc8014085e03f00003480180801c990044cc806631cb5800dc08001b708001cf0726f1008c08004d53fbfd88274b5e5d000020795f40012080065b01cfa8800c2e36f000b8080038f049c808080089a5bb000080801caf87c8012c080008908001371558b1003e178ebc012c08003d1008f3c82f8083de5b00024c80060801ff3007920803ca5c5880078080021d871d588024,
  0x62528400140823ec30011b4806a0800edb06bda883a408000e9012bb0820a1f0a84013206548800fa0800d3f056124807e0800ef9017418801a08466d3000064800c08037030012dc801c08006f10f32dc800208002e70800373012221004c080099b0d77d880d808006b90e1d388030bc5248002008008dd10ac68803601c9dc002809986400540801085007c44802008083ed00b12c80282cca9c00566317f8005a080480b00062c815608015d7005918802408098b1007570867815e98001683771b000222d01d4000608037010011a080d83f79b0001e799dac0014023654005808003b9008cc4803608018df0628b0801e057f540014080040702e60480160805b4b0017a0800608005f30088a4804a658c0000420800dff03596c80400801127007a64801808003a901218c800608016090150c0804a6b8b74000a0800e950a4e6880b494eed0001e36e13c000e404e480052,
  0x14a0cc000e08970df00005884a808004b100ccd8806c0817671001650800219cea400040800623004d7c80120802231000a20803c08001fd199c9880420806ee9000c84811c080796700c25c803a08dc4800324757d4004e340b88000c797a20001e083bfb30004248054080083f00745c8042080002f0800685079109018a056b740008081b03700034c801e080c8e3000bd881f6080035f00cd44803009ea34900000c80f289c488018408010a5015c60836e089f6c00162f5de8004408002dd1478f0800a121ac4002608013ed3574d0802408032a7000748805e0f9f84002a0803b8102dbb880540803761000bd080120800ec300ca5c80022d7658013c07aa30002c03b188010808014e330cd78802201d2140014080259d001ae480f60842e950000b08034080022d0621d880180804ce7019908804e25152c0092323e28000408653d5000030802a1d18f4004208009fd4a9b3880a2,
  0x8004e10800805004969002c08028df003df0806a08000fb3d698c8032137288001e03af1c002a08000670247e8c0340747000012080017500c6fc800c0b43e400066837a80066020ae40002393418001c0802c77004dd0801e080014b319f5c80203cffec009408098f500021c819e080119b00171083c003eeb001626fb7540014026cbc0046080279b015648800e080103f001b7c802a0802a6d005d2880300818c170000b88016daee84000e08137fb003ec0800a08048e500216c80240803eb90015fc82582f598c002c038f6c00060df87000541fbdb80022095ab400200803b9f061694807c080602f0130d4802c24f44c0096086c42d000128800601999400fc080023b08032c83600800481005374808a02ef700060080151f00f310809a2b2774003c2dfad4000257a9a00028080011b85d43080180801d99000ba0800202a3dc0004,
  0xb55d0000226b0b44003e359440005408024a102dbd880580800cb900a6088030081aaad001428804e3b2014006e080193300989080160807baf009e34803203c280003c12da680030948c38004001e2b802600820b5d0002f8804608001eb0115bc84d05c0c2c001c100002f17a3cc80a20803161021540804e081d8bd00012c8012080024b04f800811a080020906f66c80260801b4f0018808018080035f08004fd0073d100100268b000060cb3c40038b48f5c002808732610000b4802c08006bb003904815c8b83ac000c08000ef0359d48010065964008a04fdb800180800a2100c7c88026080006b03eddc810608000d308000ef01c681004243c7ac0032442d38000a08001cf00bc9480480c32940108081f6f90000cc804e080143b0364c88002091f2401c28fe04004ce084db51000194802e0c49c8000208407470001b4800623618800e208003130088448036,
  0x8421010004b0805c080aa8d0013e8804619fc14002a08004192481a880569af114007208001f31fed5880400803551033138804817fb380036080972b00f234886c9318a400120800ed1001870803c080df5b00023880420803d37005f74803ca4ddc4003608109e70001f0807006ab30001e325e2400500803d910381948036080033b0392988018da89a8005e1a991c0012058bd8004a0802507028cdc801c08029d70bb0d4802608011d702a080801612930c003208001d301a1b0800c080183b2473d8802e0800a310032dc801408030b90021ac80340801229001044803cbba2d4003c026094005a097ab0300001880500806db700033880160d05cc006e02b8200006080034708004490100cd005808418030004448014080043f00ac6480280800cf10048548036642600006e0805b01000d0483ac10112401740812d2d0018848230081619f000c0480b208002330096608104400418000c,
  0x824a250003fc80cc265be4004208135fd000c3080322effcc005208ac9b70000188024976980010a0802f05005a1c819008002a5013aac809e0800c5f00c65082f40a6f58007c08007612d7bf0800c832518002c0665c0008208016bd000b3480e6082a9000404ecab0017a08008e1005244806802bb5c000408005bf00d434802aba6990000c9c7e18000209ada4001c080028d008ed4811a08025130020b88014080020900b7a0802208004430159e480c206b728003ababa6c00620be22000280800191650190800208f243d000014800c154edc00dc080092f00d08c803e9ab20000040800f591b919880a208017b900c68480200d9e5c037808005170047cc80ea0807b0031c506a18012e12d09c001e02d560000a082d1fd00006c802a08e2a21000018803008004bd1921088008081bc43000208802201ef0c0038080098502326c8082,
  0x800cb50018fc8050bc518400a65ed148024e08038050021d4801c047e5c005c01b83c0054080da5f000fa48030080017b08001a500c555002abbf90000ee56c7e4004e08008a508b3f88012236a2401dc409ef400ccb28b540006b6918801c00805b970008588006211a340006080061101599080269b2eec000c09a57c004c0802a9d06b634802c05722c0076080060d0045f0801e38b1c400b039f1f40018020614001c085bddb00012c802a080244d0545288066071d9c00bc08011e7014f24826208027ef03f090803e08047cb0132ec802e0f2238002c098c7630000208046080064100ca2c8054080485b00069c80840800a970048e48012080007f27d8c0827808005cf00703080a21fb4fc005a0800e87090f2882624b051c008408027b900995480180ed3e4005611d2b00018043e80002208813050000248062088babd0000288046,
  0x80421f000d2481ba2e3bf0016a0c49fcf000004835ea6fb600026080026500dd6c802e094ba800ae1cbb040026080356f041e10800c080215f001708803a080c17900030c8162080970f00018080080805dc100121080460a0772b00000c80080931a1d000014803a0800dff0a7be080200837c5b0000a080301a06c000422782f400063faed001a297efe401f4080069d27a96c80f4047304003e0800b29002ce0861208002ef0e8c7c800a08d537f00001880062b9ca400240805c390038f48014080fb470049ac801e01a6300030088eb0000cbd9188001c080010f00db00803208000b5046db4801618de900014081fa110016a880280825c2b000438806648c9e400060800097019860802a080033b3348fc808a08004eb00c5b8800c0f9ba0001e0806e81019974806e448c48019208018f50e9b1c803a08022871374f0804a08103ed0001b480c408843430000b4807212cb70010e,
  0xb2ee400e608107fb0037f0813e0287a4003408040a3000384802cd05b3c0058d9d004000c0802d1f00114c806047214c011004251400160800c11018720803645db54002a080003d08006f103e3a100480800065080083f02e0510044080130d1c7618804608078bf000a14804e059820004208008f9013884803208009e306794880040835a1d000150800208110b10002e4801608000b308001610876c100a2080023901fb8480ce080020ba4c36080dc080694700025880680884d800ee4f8cb404b208012971e285881840255f0003808acc2b000020804c089574d000018801e080108501acc4801a298948001c0800305007aa0800e0800095080044905d86d006608002d700cbd8810001d6280030080092b00643880500814c390003f88022080335f0006b48060019914000295baf0001c0829f230009a88014295ff00154080019908001c9030c4900660801da505e77c800c0803373052cd480120801c3300fd20806e0992b40030,
  0x80249b00080480420348d8002408000b33e7f60801e080016708003e500c3b500621b0aa000be080032b27fe1c81880808ef7000bcc802a02ec0000c408012230af638800210001f309c5a480522d22500020089d58900007080d608182470001ec811a891b1000bc0800233692758829e08006a300a02c82160a0bf0007e64cbe4002a08005bf59bc8080020801b3b001b74803a080078b007c38800e080119b1260bc8036084464100038080840800e2f27d418800ab531dc0002081228d0048e080060f1834000a080763f0014408098a67a7000e80800fbb002340809209d26400f45f2f5c00200803a6304bfec806408172a90003e4802601f82002440826f0b0001088026ce75d4003004b7b401688b24ac030608016e1001190815cc808e8003408003710074d08006080efb30001d480061d6658005a081317b0003b4802408003050ca65c804a0805f99010da88088093918001e,
  0x6f7bc024808aa94d0000a480100361ec000208000a301e4608004080051503c73880300800c6d007a888066082a63d00009c80780802f7502b0a4800e022360006408003770082688074080927d000250801e0804417010934805e0801eef0026b880ce084d28100010c801c273fb4052874ebe4002a08013f91b1740801a080008b039bd480121c0c58000c0800d7912a750802201e6840012080970d000228801e08003b9cc0c248002080116f1c0118804623595c002c0803d1f0007ac8078080307d0010dc80eab2a60002aa08036ad0402fc801202cf28003808008e17b86c8806a0801d1b14fdb4801a08008f553845080400c2730000808308000580800f47336b70803e080110514b8bc80341dadec00380800aa9060824802a4245b8027402f1c0002c052318031c48aad000140485a8004e08199a500010c8028102b34006e4ecc40000608079b70064348004,
  0x545f80010be1838001e05c79c00724bd218001e01db4400ecd4e66c00cc13887400240704cc0012275440002e1120bc009c0800139080016104a7cd008a0800eed004e18803e0800a991772bc8082081d0ff001c9880c004c578001208002594c85c4801e05b068006202f0740022080df090001b0801a05c7ac009a08001d347cbf880120acecc00080c4a9c000a0800ed50445808090080420501e06080de2915ac004408011a100128c801601e390005a39771c007e080269b081240802a0815ac005a0800bcb007218814c211ee001e4080398b005da881760f59b4003411049c01460812445000938805208018491afab4803c0e5fa4000808005810b656c8016080048b0182a0805a04a4540006610aa0001855a7f00006080163306231c8032080085f0127c080603b0680001e080833300086c80b8,
  0x5f6bc0082080022301aaf0810a080307900793480580803afd005ed4803ead63f0009601dd740010084906900030c80620800aed016ac080f03d2c2000364abde4002870aba400240ae654007e089229f000060803808000e527f97082ec083d555000318808c08011c5004f00801e165f7c0040080013d00e79c80240801d3501787480182cdd7400120750a8000c080015b03b73080260800269396ebc80222d3f0001b80800c5b168e5080cc0710f8004607c19400060801271027960808a080263f02cd3c802631f60000cc080c1bd0045c8801c08023a70028b080aa0b669c000aac1ad8001e08001df00824480060800095071280802a08007eb031ca4803e0800a6100227080280275a0005008413e100004080c40803577000678811c0800fef00f10084680800d2b001e50803408004eb060c18800208026d50047bc80406039b4003c08006bb0350dc800c16cf74000e,
  0xf714c003c08009490030b48038db1b2c002a08013f9018668802a0e1fc40024080045500420480400800611002bbc815c12e07c002a0800dc9208da0808c080b7d30041388042116ffc012a024c3002e808011e700132081560800aed0089f4817c0c5dbd10000048072184ad800060f81dc000656860000304977200034080001f73ad48800e74c44c00180803d030055cc808e080074500c5d08002080e9690022ac807e08002f503be9080662d07e40070080b3110028d4806c086dea90001a4801e36abf00278080017f08003010166a1000a0800191018cb480381c747c000602f590001c06316800241db3500056c0ff04007c080370100174c83ba0800fd30aba38804408002655e53d0800405f298000816e6680012080028108b8948418080087123778c804208003d70268808074080015d1fb4b8801e0805d0500283c800a1c0908002a0f61ec00b0,
  0x445580010388788009e2d7b040382080280d025b4881f408000d3ccb3c080b80804429010350802416f1e8006208001cfc3052c816c0800cf7008ea4803208015cd0170d8801c080011b0ce8b08018080004f080044302f6a1005a08008bf029a3c800608002391be9a0800e08168dd000af480120800b5d014920800c7bcf5800420f3a84004e95f6980036085feaf0001fc8046080002908001151600510044200000b6b21c8807275343c00465cf298004e08d0fc003c1cd28c007a0813e1f000670830c323158001c080098f011be08618084075f000090808c0800d0f039d4880060801c810012dc802404785400301bd00c00100858cd3000084802a080004708001190b0a91001212b8a4005608024c503b3e080d0151d40003e0d904c00b80801b3b0be4f48002136af0000c060fc80096080042d011a4c801c0800a131d417480180802c0f014ff48042028e60004455a368006a,
  0x22f1c4008c08032cb00050c807c77b98c000207c5b0004808004eb06a5808024080057700383880540894b000d80389600040082001d0002a080622a605c000a0842edb000078808602183c004c0f468c0002385ee0000c09d40c100000880c4080006d02ae408014080b6e10048f88004080077926121080920800c9d0ac10c807c0800b5101c3bc80c8893b94001231ff40017219830c004808001d308002410236dd003810a41400d00811f89000624819a08000350457e8804c0804d510019b083f60803f7d0172d4804808002ef5826cc805a080020b038f408020791180004818d810003a08005990100ec809c08913c0020065734013e0800371007d488220023268002001af0800061c75640040080025901434c8006080394101a4f080021182c400100a51bc002c08242e70001248010080c14500027c806008b3a07000024806e08001a3199c288018,
  0x8090e9003e888054080003523acc080600800b7b073b00802c080201b00cb78806408001a3196b60800c0800e6b02d3a8801266bea40050082112700038c808a05b630005408c0ef500005880420801ba70145b480585bfb0c00f2080496d00a870807045429000060a5702700000c80361a6cb800060a36ebd00000c80320de3b8002413b2200010080009544160084460d340c0276204508013c0636f0002621f71c001608001850444a880020806c77003484800a080092f001c808002291cd4003ad5fb5800206952d8001212cfd4008e081b7db00046880120ea30c002a080094f04e5d0804e4658f4007e3d91580020082fad10007a88186080cd6700869c8028033e6400d401abdc003a0800139071340813404e3e8000a028ecc000608009ad54a8d8806230c0c4000a16fce000c817105000c408001eb0116288312,
  0x8054eb000674809c080594d008254801808016190520248010085462f00005480540800de51c1244809c6819b40026332b9000160800e75003024801405f164011e037aa0002a044c04014c1933b4029e080080f006d08820c08008ef06dbe0806a5f5e6c002c08e386700001c80365fe98800128d106c001e08023e3121da881064441a4006e08047bf004cc0801c08047290018d8800208010af2671ac801c08000250c563480660801343000d80809cb75d4800920800a9f002ec4803a172dd0026c921958004e300d7c001608008ad2c8dd0800cbb0ea800d20aa1e400180801f39086e1480ec0802b9900205c801003da040026080018d080025f04072100a2027704036a080050b02d58880da08003f103cc7c800608015c50087b880c00800a570025a880040a9c80009e348e54000c686cec0076020dc0008c022fe802c808126190000d88018,
  0x8000fb31638c8042208ef00038080019985cf0080b40df318003a08087470020ac803601bc48006e08005fb13ff3c80520821bc30003d881140800aab02229081e0022830058e08041ef001f44806002b3d4001a08003130086c080306eff200030029680003a04373401a00803d43000854805e2dc570006e70b16c00061521f800044b4b60000c080010d08001d310b559001408033070019a080300cf880006a76ee94004e0814435001e9080c8080092b229780801c08001f3008b388036080055d074184804a087a7e30001288036083d08500004c81541095e4023008046c9000464805a0794e00028bab910005605ab24007208401590001c084660802fe7000804802408004d535c28c801e084e1000321b9ab400dc080253101463480420804bbb0022b080721387bc001a01f0b8001e0813b290001cc802a080f11b00482880280806e95000918801a,
  0x80206306757c813002d9cc001e08001b1080030100aef100380801163095720810c08024c5001908806c0800a3d08c730806c08007db004728800208000b301421c8012066950001e1c8a9c0034080085f00f0b4802008021dd04c98480a2a4c39800280812707000138801408004c1320e30800a080d2bf00135c80440b78adf000004801606511800600800617018ee880720801c8b006ef4817614af9800d208138eb00266c801608001eb0173b8829c51ea10027a0802e01021bdc802a0800151080050901bb29002c216fd0005409e4c01000008810c0296d0011c0226a800a80803f3d0223d8806a082d4c70004d480140285440052bbed38002a67692c000808001f308001f703f6c5000401ae2c0026080102b10e6108058ca1ac0004808104b30007508024455b08002008053150014c88076051834005a080103f00f5e880062bb93c006208013070016b880c0080007108001d3049679001c080016718f0008006,
  0x8058df01b55c8042071a58000c0f5500000a08017331203cc80500802e0d032fb4803004f294001e0d60d000340800397003e588096a3f7dc009e06d360005e66596400a208000b3199da0806008e260008a0800c250012b48048080045501485c802616b83000ac043878001e0800d850062ac80300b661c000e08fda00372081c4a500041c801811e594002e053310000608001c905f94c802c081276d0026cc83961c3520021c0804b7700083880062d184400108992a40006096ff000620f737c00046d4cc4000205e9a0001c08115f90004f880480800bb70890888036bb4cf4007e080551b00057080120dbbf4001208008dd09c978800c0805a1f0161d0805a138b0400300826c9300012c801e072600008c95eb8801c009dcc801dc09c696700001080ae8872e4011208010c100e6708002,
  0x8009f7320028808a0a3171300000c801a344570001c08468dd000138801e0831edd0007748012023988005c08002ef21f64080d20809103000e2c8012080020900a528803a07b36c012e08002e3177a788018aa60980024080235902f710805e08607df0000848072080944f001a10805c080106901b788800c080fabd000940805a9f910406a6080035f07eb4080143739e8004008002a14305488054963b7000440802d65000cf88096081405d000dfc80d605d4b0003808011152751a080d605e8cc01761a7f580004080047f01a580802a032e2c0026025d60000c093985b000038805a08002a100c1cc804e08041f90471b8800a0806f610118a4800662fb68000c0800bcf001a40802a080049348ac5c80960848397000240805a080013d08001cf0114e5001e087103300003080b60c8fa4016e1588a803be453c6c01083d9cec0206080148d01e9b080161fd43c0002080049d0059c08012,
  0x805bfd025254801a0809e5100a4a8807810e87801d86665e800bc08009e303f170804c080f99d002538809e1b48ac002402cf14001008028d5000dbc80060820047000078801408011a502026080b808063d900bfd0801208000c50168fc802008007e119addc807c0805cdd006ffc80140efdec0106754860011c38fb8802a60c65a400f60802dc700083080a2080002908000c13bbe4d008e07ed500020080146f05c5908022080028d712df480783e5554003e29ac20000a083efef00003c80120800241017a78801808022670045788024027f900018665c40004403a958001e101e540016631cb0001241b20c004801e504000c084aa4005438b1f4006808037a301efec82a0080064700fa6c81a202c68803a42c8b40001e6bf7d400c60b901800100c76380042a96b3c00380800e170217648028080782500021c801e,
  0x212e38001e486c3c041c086054b00013480460388f800060800a6f5b3974801a0810ae9000698800608012d100b1448054cc90bc006c5983f400243dd4dc00700812271000834801e08030b90a318880080806a6900cad880ea02638c002e0984ee5000018802002127800344c0560004e02cb8c02c417c16c0146942d10003608004d5b43a6c80100803631008754800e0809c11000ec8806008059b1006d2880ee08133d9002664809c0801337009c9c807a080127300bcc0803a0c0cb4023a0809ea1000228809c0804c93036c608068080017f0595f08024080157d000fe8806a0800119031d94806808000fb019c34802e943338000809c973f0000088042082169100007480a6080028d00787880683ae65800180a7b18005a080102b003a04803c083457f00023c80160801253005cd0800e080098500640c803c097e5f700001c803c08021c703430c804e06f63800063d369c0040,
  0x805a670003d08126114f6400123ddd8000280805395004290805c025b2800700800493285e28801408001cf228590800408008e10356b880180805419005b088048080010d07471880426dd814002a08005c902f61080060958d1d00000c80502bc3b40022080fd0d000360806c080040fdbc1088134021be001860c5a3401ce0800a9903a9a880cc080136d04576080dc03cfa8003608000250800137ca2b7d000c08000953f26048036082559d00019880264d169400060800b6f0a4a208052081509b00128480020802da10007e88010877a28001e0802089000e048098080098f39682c802a08011f5001618832a7beedc00600bae840022753480001e0822a0900018c807e115e48000c36b73000080801d350071e08010080009d1a82008086080118d02e27480160c29e800669934d4000601fc50001808006a3086040802a080180700a2cc800608004a95b4460807224fcb40042,
  0x1776b4007a08025b1000f5080f401a44800c25e0b040096082393b0010d88004080013d23fc108050080203307e4d082a614120c000a1102b00162081731700009c80141c139c002208005570087c0801808000710800313047731000608091d9001d6480680d68ec000c080025703d01c80be08006c5018ae08086081b52f0001e481a808f8d7900002483b60800373080041b00e0a9004c0805135011dc0803c09dfc8000e28d80c008e08190970014d0801e0c7b9c002c0844e2d000094806402d24c016e0800c735073a880140d08b000ae084fb29000304807e081af690000f880720800fb300115c80061d5018006a08009c70039e480180ff7ec0032071800000408015250091088006080037711ba1c806e0800161063f70803008295010002f0801208131ed00071c801218138800602d8f7800881779d8014a080316d00065481ee0a608800400d4a48016a45a98401f2,
  0x1cd1c011c082cb1b00037481e4082b4a70000e48008080184901511c801e0801d1b08af98803c0823b6100014080b4080094f23412880e40802405000c50836c08019b502af88801c048d800030080012542fae080080800907c63230802a2add0c00300801a7b21f95c800408436df000114804e08004491ae1b88084080096b0ee41080120800ae501674c805a080094d132a68803208002a1dbf84480820800151080029504e3910018080008308000c50a9a41000602e6bc002603d148002a039314001e0766d80070080370100cb58801e184b54006cd9902c0086080700f0003f8859ebae0c4002a39d188000e0800c2f0173d4801805791c000a0813ad7001ea8802a35076c00720803e0f003870801479af780082080097734170c80f20801acf0222e080581cc2f000eac18d2c0050080da7100622c803a08000c118d5a880324b97cc002208002c5005a60801a1f3754006c0285f40028,
  0x8001670148f0807259f9a4005219f578002a0496a40038093434002203aa4000120801a11017afc807208005930a1418803c08334210000c0802689956c000a115b60005a0a0a4c010a0800c950026f880340800053080024b139c510036085b18700006c8038081e4d900049c808a15a940046e0b2dd40096085e36900009880340800f290bab7080446c9bc8001008000f10793088066081524700128480141a0a2c00280800e3b00369c8002089ea3b000020806a07f59c001a0801837001a98813e08009d9001714809c0801b2500167c80cc0c9857d0000048030080183500b93c800c1afc3c0052080079d07ffb0808a080147500282c806c567624001408005cf0ae7048064d332cc0030024834004208002e31580d0801811d900002a022524001208001a3023478800c6a9d70008a08a1d4007208ad6810000a8800608016eb026bbc82d6692640001e,
  0x804d83008c9480020415100024080010f020648803a01e894002a080003b0a26c08030080269f00a3e080380802a1d000710818008040db0284f0802a08038350054ec80220d8cd8006e0806253000854800a08022db000d3880122512ec002066ad2400280808ca7004e54807805a054007401fe8c02944941340148228d7400426d06e000081169b0001cd1314802e804a29801b2049ae4004608005a70051d88032080685d0004cc80240801d5d0165f4801c083145f0001ec8060080a24300017480486ba06c00b40803a5b03bd6c804e08008e916a2e080f002898000024c813c000c08008dd00860c803c08064490004fc803a08008c30043f880260885ec004208000ad02a3388040081949f00028881100800cf101254881e0081066d001298810801e5180022080013d02becc80020801a170009b081bc72aa0801da0803d97000914807008000c5080020905bc5d004a,
  0x800b293db474802408086cf001af480d4c85ffc00fa080024b0e5bc08026080035b00fd84804008001331d619c805670d848078050ccd8001608448150000e48006080059f0892508014080082719f478800a0800647002f7c802a0800907304080803c08005cf00d818800e080013705c0cc801e0800c410023b0802403f0e8003608045ad004e4480b808001152eff7480060801d7500fa8080f0080357b037f208018080002b213e10804868c9a0002007db60002808007eb025290803c08001676feec88014034eb000660c3fac00a608012bf0b2f98827e2c288c0174088668d00008c80340800d81003bac84520215d8000408000b3ac0ce080a8095b5000720800061080025f086cdd001a081f0d5000118804620aa4400181b33b4001208002ab00a4b880140800d3d003d70800a0979983000024800c04001400300808c3b0076bc8006080481d00a2788074c41390002e0a0a6400b6024a58000a,
  0x27f3540060c7b78c000208012fd160df0807c01e1980036080013d01308c83c2047c4801241a934000b00a23e000fc0203780028080041b00b748804e080058100296480600802d1d0036b481fa08107b700426880b801d748010402c530001e05f414001016272c006e9c3f38000a08d75c001208239590001208054dabde8003c0800083023040802608003fd08005ab00b0cd000a0e98e000020800a93003af4807604821001100800b150058f080600801981026d108022936f6c038a34060802cc08022030413e08028086449f00009080920325dc00720444c800040267c0001408099bf000748802a0805e310099d48012081fc990004a0800c10d99800520800c0704422c803c1414a4000c08003c705c9dc8018080285d021b1c80140813685001fac8006080007f080064701fc910036038f0c014a8decb00040080006108000711c59f10066,
  0x8019cf0121a48006079860003c08002cf5fdc78808a065cf4006e07d9c800040800185020bb0803e080158f000c7c800a0b08e000960a3014002c08025f7029f3c8046080011b010290800608001bb095cac801a0803f0b04961080480801db306dc00806a0d7f7c000caaeefc0014080283f0297d4807c08da0a500002480080801b6b03a3dc803403f954009608003011e0b70809608004cf009d14806824983c000c0343b4006406d1dc0050080031d028d848028427d0401e2224e40005a4347bc0010984804003876afec03c00800295008974835a0811fa50002c880c42b8fc0000608002cf5fd1d480561d8af800220801d3f002fc48006046a2800369dad9c00180806be1005afc8014081a6090001b4802842acbc005008024cb00772c80e208005a713eb40802c090ad17000038802208006550054b48026053b8800124906ac0040,
  0x800977c4ddc0802624f47c003a30fc0000800b5100005408006d300231880780803a5b00272881780800551020f8881ce0801337040ca480de0806e3b0086a080020c7c3c005a0801a2100ca28800602c3e4001e08000672eb62080120439fc0052080008b7fcd58801208007570a293c801e08007c30f8898801407bef0018a89cd0c0006080156521fb70808c0802291008ba880246322f0001e3f1b7c0108083bc4002a0802f410877d080a80802b310188e08322080326b08d7d482de0803e57001be0801805a490000c858e78001e057db400340806f7d0029c4802608005151c2578801c080004704b2708024080017f080052700b4a900181199e80038a0442800b214aeac0012080186700438080720800277067cbc80260801c2d05be708010228ff0004208000e901ec9c806208f9c8017a080009d055d0c816601b4f80212077da403f60801a2d000f388016,
  0x8079010024ac80100800a63162c0c80a80803e770004bc800608025bd0241e080020bcad40004283ca4009e27d59800c008020290007d8835802eab8015808018070023f8836c08004c129afe08016080008b0a4d24807a0802abb084400805e08105830001448032081b01f0010a080540bb048003c080017b0b77408016080161b001ecc80080801a2f0017ec806a0800c910b8a70806008034550260d0804e0804bb301875c8044a084e400460803b89005640800808036350076d080040800137011898801a08001af9c7edc806602eb58003a0800d4f11184c81ee0814c8d001aa880340d3f50000608005b3155bbc81b009fbf401a4080ce99005a8482fabf67a80018080167500f9a88032080028701636c80c00801b830fdd2c8034080434f00c75c803e080014b03f1f08006080069d13810c8054080602f00584c801208013430151188084080ed59000ad08012081000700073c802e080164f079530800214aba400122a503800c4,
  0xbed3002f2099d8c002a967968001408004a381b230803c08000a71c0c78844e08001f7080033d00c805002a0802681006a08803801ffb80034087fbfd000090805a0800c31001adc8074081ad490002cc8018080355102889480309a65dc000a08006f70462308048a70b80000c08564790000a880180b0b68004a080815900158c805229fd0000120942a6900000c808a0851cb9000348807a35ce7c008208069170035d0806008ca0370000308020080013d035930803a0286d4001a080006507a2e8805e0800125a45d7c804a04389800c025c708016e0801345090c04852004c7c4003cb3e6a4007e0abd08005608909c0046080148d02349080240808143003b888018024be800860800347200e84805e08168ad001530818e0800773003aac800c08014a109bf2c80060279b000520801b5901d22c803608000ad02010080c6080485500041480380801933018e24807208e3600042,
  0x80042d00f02c81da0809c670005c08228080006508000b323bdb100543a6dd80046a58b44001e0a83000068235250000a0a1ed0b00000c800c080f1e7000a8c80a401d0840004c6c534002a08167410014a0801808005c905e410807408043f9001838812c080012508001f30a8a71005808001cf00ad40800e0913c2700001c800a4606b00002080028d021bcc804c1c9314008a0800e5d00fa2080540389e8012008000c7094f9880fc080493d000480802662a14c0046080025748ae1881da0538bc03000802b9703e6dc814c0800f4d00167c804e08a2787000040801608006d96006cc80c8a63d2c0010337c140050080038f007b34800a032cd000540802519000d68801a3752e4001c080373f004cbc806808013c30bb804809c0808c990018bc80180806f11005f44800a5a92d0002009a3f000540806191002a3881260800bc30128848030045a2400167aa6f00048080027702da8080c8,
  0x52ddf00150080070910ca7080025698f4005808003fb097f2c805008083d500ea74800a0521e8001406fb80000a09a1dc0020080582b00ba9480640802c8706a1dc800c0800125046ac480300800751b241b4804e02355000bc080a31f00b6688004080025703051080a80801537044e8080300cd56000ae0803b390080dc809e08004c7002ff8811a080153d000d2481182b66d4000608009a9045918803e18000050800071c2f48d002a04680800ac08010790027f080da15afc4000a7429c80134048440001c08008bd2063e8802c09575000640800acf0094f8809c049dd000020806341011f6c804003377400320801709003658808808001b700f078810e080003b1707b482a82dd304001c08004432ba25c800c080844f001464800e1417600006081082f000334805a643160004e592dfc000a080078d076dd080723563f4008a237dc8002a0800607002ba48098,
  0x215fb4004e119018006c0800f950023b084bc080004f05cc3880280800119039be8802003ee4800340802fd10568808038080456101adb080160c04bc00b4050bec0050080015108001b108e745015c080137b308be480de0808eab006c38800680be9400040802a4f010b3c80120800fb505c2b080320801ce1017804800a01f608003c080003b08000e30a9ec1004ea6e53400064cfc0800aa536b4c006a3b097000485f2b600038080062302929080dc0800e8f20635881d00873bdd000038817809a876b000018801a080089f01526c802e7dfb68012c080098912f0c080a20801b23013df480c60813a690002d081b2080020904d26480d20a2393f00000880b80801a7b1b886880b4080f8cb0001b0801808001f75bf560806e0800191012614802e0800043080006b284a49001439f700002a07466c00160801df5000a8080140806f17006868804e0800293961a2c84c808005cb0066f4803c0420d40022080029308003ad0062110060,
  0x2ef30001002151000080806d990023c0801e0310e4014a0a6bf0300001080660800593c52d74800a0813969001050807408006650b22288064080443b027ba0803c080006708000df0435a90012080058f003e34800e0c9ad8009408000fb116e80806c2a7bd8001408003c7080049d00aa810208080036d10f410800225010c00842cb6940070080836f00cedc80242c174400904625ac0050083c8bf00010c80600800f0b040b8c828c0800b9300609c80d808000ad052c44807e0e5338006202387c01023eb390003c58419800582fb668001408001330825e0801608000a308000a707fc75401e16e3d8004e08032c90953c4800ca33b6c003e0be26800b2080007109a524828e0806209002d1881b60804751013a0480200a460c0006080187f1ec2b080302028b0000c081876100011880121ceb9c00522800003080004f7afc11002608001d3016e64803c08034ff000fec8028c4254c002c,
  0x6dcb800c6088f9c50000748006019b10001e033e9c002e0806b7500e178805430bbb00036079a1c013a08321550004308114322ac804b00413f8001e023bb4002e2a4530001413c778001076eaf8002c080077902b49080280862f0500006080122a093c003c036b7c00b0095974300001c80f0019d6c018ca663e4001c080025719052480080801af304c52c802a08004eb1f2f108034080049d00433880086c75880052080141b04046480426568500002086412d00016c803404164c00060801e4d020c8880f008080ab000528806c08000c1150000805a0802e9d0009cc805c0800161035264807c0c70a401320800d8b001ba8816808009232c1bb8807a081624f001e2c806005a28c000a0c14a000385775d000dc02029800da0800b99001c5480527968600038086bdf100019082ac0e36a8020e5844cc0026,
  0x80b9ef00048081c408080e7001898813008000ad0539e8809c080089f8fe6e0805008003a13358408022080eec100018c806808005db003d84801c10de5c00020800269007af0803a2fd30c0086025f7000180746c00028119790008604330400160442380008080009d05ad28803a08001b1096b0480020800565060430806a08005036991bc82160823edb000e708062080045d01651c80fa080073701fba8803e8f5154001c113244007a0803857000a1081fe0800b573ed16c818cb7e17c006a0b72580092499ae4001e0832b670006b88112081084000808005810056bc80668c024800420822af30010f480903d702c006a0400b0001205fa54007e438f90001e6086f4002608001c92a36e8800a02514c00d4753fbc00760805f470129c080780801025120870825408012fd3f6ec8805e082add5000174800c0812b570000fc801e8807280038,
  0x800b93008384810008480401081fd94c043a0800a57018b50800a0a592400ae080110b00a3e080240803517000528802c098cc000041ee5980036037fec007e08006a1011d308002c8125c00160800be10eb020803e0802173104d148022021ea00050080aa57000d408024082ecb70003b880589ea438003e111a6c005e080399500da10800e084f5c7000034805a254e40005a0800c0b001264818405a21c04e2029540005230f45c03e0081190b00311c800a307cc8001e08205c00060800011186000805005d3e000460807e2b0004ec80120800107061d70803e080775f00aec4802a5585e0000a1369bc000c0808ee70008048008bd9bd4002e6116580042739fa4003008009e32727cc803208003470c1400804820845000424eb90c0016080c6f1001440803208004cd00e9248148080254f09e55c808c08002f5028ec4839a,
  0x272f54003c08004eb00c9a48120080e9a1001c24803c08000830feaf48070af9ca4006c081098b0010ec812c036cfc000208015832da190807608c1d2d000024800201a860001c06a45800180800bb7002ef880c8b0acf8009c080b80f0066b0800a08093b3011034805a03877800d208000df08000fb4781050006a71258007849dd4803da080033500a5dc801608032b30059b880440803acd0092e080c61bfcdc001076a0940006043c3800840801fff01f1a0801a19ef4400d60ae48000440807be90002f8802a02a8cc006c02029c00de080004f09895080e407b548008a083d0c300016c80d809f3ec002408048190054c48022080c037008268802402cb50000c01f968002420ca30005c0b394800360800a997cd9448058d1163c001a08000e531677881680805989006e3880167b3324000c0801357000edc80480c0f840068,
  0x809c0100f7a080fc04a4e800ac08a330058e42ff9c002cbc7df4003c512a8c001608001f71e2418801408018eb0374b0800a03b2a4000e08002c500ac6080d209ad3c003a0800edb013338802608051a30011bc808e0460e0001e02388c011a08002b301d43080e619e85c00060800d2b01029880342db2b00060258db0002a0828099000b04800e6995c0006a08011ef143214803608000590800653038881003808001915676b0806602d55c0030081851700107c8064082ed530004ec830e038b0003e42690d8001e0801b3101bb74800a0800c41747708800e08009ef01d02c802805787c00240800265006e1c802a06cde0006e01b88c003ad896f0006018f21000240839feb00016880960682a4005a8d5a18002a086263b0001bc801e41dbb8000c080aca9000900800e782bf4002a080128f003070801c08002930800373006a390002,
  0x29db400ae08974f30000d881640803571020cc0804c0803bc306382885d2dbb6240030080029500c14c803403ce7c0012023e680056ccb96c000a080a4cb000498819a080105115830c804808cf88d0000148046c7837800362e0d7c00800d4254000a08006f703f0d8806e10975c00122d67e8001c0854b0b000030802a080028d0f5dfc80480804c1501c10480065212e0006e025a5c03ba080213500263083cc0800eef04feb8811e080009d47d8948014271a1400648380ec00440860b950000a4805e0801e2b000a6880060801df500399c80540800cbb00bdb4800c081ad4f000684801e0805d95000300804e03decc00920394c000460802d4d00143480480842b1d00003c806e02b95800520802be7041cac805c0800c4107d7ec80a005d6540042080024b0312188030080040701d658808c08080f500133080a208003b907ac24804e043a90002208028070174fc8056,
  0xc2470000c08045ad018ea8801e0801da502cf5c809c1dc944028ea17b0802860805345029fac803808186cb0006ac803007e764002e080022d017850802a0800f4f0d256480d20a9b78002001ad680058a80b880030041628004a0800dc9074d1c803a08006df026700800e01d53400fa0950d0006208023bf000bb48052080403f00a4288024080a9d9004740800e08d7b4002e01cf980014097ea000b40418e801ea20000178a7c4480c2080106906f7608492206884006a080008308000b346129900121d21ac0050080169f2ec414801e318f6800180897fc10000688078a17f08005208026150654e480c20801025128b60800a0814c590002dc801e3906f0000c08007ed0225d8802a925e240048028374000e080103f0106b8802ea0af94002c050bc4004619df2800362f6bbc0044080017b02c9fc804e08227b90000688082,
  0x839b540046080548f0062708026455f3c015008002dd0225ac814859f64c000c08038c904e86480d208264970000a88308080035f00665880b401efa000ee080346303105c80365b9f38001a0801517000f34800c051874005804ae2c01d0b53fcc0102080112d036cb880540804739003490804608020ef0060b48026bbd518010008003df019d88801444f5f00016080009509002480080801633000e6c802a0229c000b20777fc00aea83a8000380800e3b5cfa1080161c311c0030087b10900009c808408017bf01359c802a080618b00514883cc768150002c02bce800180826f8d0000f8806601b19400460800d55387a50803c0804b1f0007c881c8479d4801b8aee368001608051d300294c801e068d90001a36f2e400520800eb1327af880486ce958000819d2780058025de8014c19055000e8080071f35a3c08008,
  0x606f0010a08005c009a73ace801e81a94e8000a080030101380c8050261a7c008808009a949272c803840a58400040801eef00f18c803e08143450001408288c932300090080029500be308088080010f014b80800612f6540036295a58005a080b4c70003b4801a901220003a08000f1079c2c80440815e450002bc800a080badd000c30804a04115c005e080038b00e7c0801e080009503cb64808c0905953000034802e09c7b001ca02da9c01ba11824800440803079000680805a0d039c0436080254b003a20803eab205400120800025080013907ae41007808006a30624d0805408950870000388004080bb910004e08006080055709663c802408002ab41e1dc8026080080f30e7808088565350007e0800dab01046480304aab7c001a08038ff00c16080820808ed30001d48024080029308003a901b775006e036448005e047b2c000e0800407005020800c080079f0062988096,
  0x7e870004e08015f7003ad4805007691c000a080045d008ac08002086fe53000074802808011270fb4cc80aabba79800463263f4003c6a4c4c00aa01b4c00028438cf00026043e7c04aa08039830171d080280800c4119ad0081080800595024b10801408013ed02ade8816e3d98140060080050902b3f481360f03c000de080c49d0049a480ce0b9f38002e095bec300000c80a802ddec00489d3314003818b44c002202f3b800120800139080023301e81d0056080266f071ee880367d176c003405e0bc002c08c36e300001c80640eccc4004a0800655032c60828208001f700e044828e080033d008500805e27387c00140800dd36c1b9480f604e550001608004fd8be9e48018080531d000e1c80741d950c007c02559c001a080345703ee40800c01f358007604afc4001e0800745b28180800801f33000482ecde001a8,
  0x8008330085e080620800c5f0dfbbc80ba2a873800480802e2d01cc288426494f0c03ea0807b4f0007288012291d6c0058080017b0317f4800c816c3c0026080001d15ce80801c2693e8000c0800b7b023910802a08011ab1254fc807e0898fc3000060806e08045550069d4800413e81c000c082a1e700075c80240800af31b4a7c806e09fc40001c0e8518000c34c470004e081208b000f84802008000f10d30f4800ac69a800072080094f01422c803c0800c6d8e064480320800fbb07a14081c2080436901b08c809a165b58004808071ad01d5388002080118304f784801e243f58003a0804283001d4c80300963d1500000c80ec6c501403b402bec40100096104700000c80180801cf304b9fc807808000df0696e4800c0800c0b001df48074419bdc000c0800d130011d4800a026c5800c00f1d5800420800551019e24800c080025f005e2c80064ed050008c08063050081988004,
  0x801f670202a0856a08ad9b1000044806a08018b901a208801e08001e708004ff019d95006c0dda6c00140800a131e8a64803a0803b9b0062e880c80f8728007209f6740006082136b00098880360a90ac001e9ad0600018080079f01ea70806602e39c003a0c2cd000ba0805399003fe48012080037718b6e88002080283f001d54808a08223270001c080fa0844df100006c81e001c0ec04da98d0a8013208000a3984414804e08193a50000d8801a5f605c002870890c002602c0c8001c164c7000261af9bc0018361bec001208002b301a9f0804e06dd8c005a356aa0002a09a90c002a1b12b800160800443007914800e083d78d0005b080645ad3f8000e080f72d0004dc803c0804b07034ad480240800fd100aabc800409a9ec0042905ac0007a0800c1101924480120812c1f000268801e08002595f217480605bf04c0006080037709db208040,
  0x2353f80014080db170017f0801e080062b04c33480040800a97006474802608017770011808028032370007808002e3182f40801808007570111308008080008b08004b101e80100065660b400640818901000144814a08015c500f01880e632b3fc002408042dd00b614804c0805b0f0241bc80d2087c3a9000168806c0be3b0001a2d66d4005a08001e7092738800a080135d006954802c0df6fc001623ebf00084529308038c080010f510c7081860806b410003ac8012067d2000240818e870003288004080026900bbb0802a1c37ac00305c5b9c003840b9d4005e154d1000480230a0002c02fca800820800d13126bc480060808e7f00ac08810e08000c708001af03bde5007ad9b50800120800347055ab4809a59679000a4082e60f000338803408001390535208036081e940014072bd4005408009f5681ddc80fa08002813b4870800e0801c4f0b330c802869f1bc0032,
  0x5010000060800d8535bd1c80b408001cd1ae4c480180ea57c00720846693000198809008004a900e9888116080051b005c4481987ae624009008025e10261f480160800c9d012270801808015cd170280800e080048b080076d003695001c037e24006208003a107e038804c080092543353081dc0808ab3003778836048bfa802040800a3d00857080a0080b9f90002d0800c1d83f80048080020901fcf8802408020fb000d20803c0800cb90b63288008080151f007b688010080014b09262880182a1ab8003e080485b00035c803a09708b100001880860804cf1004bc4801c1a8254002c080105100ead480d60800139019710800c0c352800b606d78400160803cf70199e0802c824cc8016e080e14300223c82ec10f77c0030080026503555c80360b16d8002c830e3000522b81bc0012080092b71b93882e41cbe6000541a8dc8002408034c900083080880272a00116080179b0181c4811e,
  0x1301dc001408009a9161c3c8012080028708002a500a8d10004d3bd0800e40819f7b000d208068081147100137083420801cf3000e8c825203a32801aa080089f00d9dc80040cae3c002ace3c88004208006bb004c2c800c19cdf40008080059530fc14802a0800a8b0fbca8800a03ec64005a08f51b5000030802408021c101699880d808007550080288012025fd400486f57cc0072080086906bca08114035dd8005608016d300116c801e8cfff0001808009f51e1fa0801c60c2e80056080bab500034480464c0e300084082192f00025880688cd7b801de08001f708760c80382cb40c02d0974c0c03040800101064104803c0fb61c002023f9b4004c4aa474004acef420003008001670134c08052072c84002a0800f07002d48809e080700f000764804802b48400220a28e8001e0800065025cbc80020eb7080070080089f003738800c,
  0x6992c001e080038b00ca18800408012fd018ed080740424a8006a088af4000c0800ad900c084802402cacc000c088962100012c803e080ad5d000e8081020814be1003214808e0fc06000300800115010e00828408000b301ce88845a0826c270009548006aec2b800ba08007ed0fd5fc800e02b7d8002e0830bc5000a14803002e83c00200e270c000a080023b027c1880140805c2f000cd0803c080019100d5e8801c05fac0008408095bd00232880bc080160f0043c0804079ca400008080bef30003708078080040904aec080c012364000a008010732bc200817c102c58000a080024b08002c50075cd003008112f900021c8032081b983001c7080307055b0012c0d7288006a099786f0000248236240f68004040ed0800604f17a80030080396b001ea8801e033534000e089cf250000408066035e0400be0810e7f002478803005f2380044080005908003fb052b71000a,
  0x147abc0012080022d01de8080740800233b17ca88012080881b0006ac80100800a7f00690c8060080340108249480423000003ae367080141c7708009a0800329176cdc81d00312d403b80800d5501c50c8354045b7c006208069df001a6880180808f53000278800608001850145b48016080089b02d3f08024c894a8000e20674400520812d91000108801a14c1ac007201ec1000060ba9dc00120804f2d00038080dc24ad58009008000ad08004b102e7890014080346d06fe80802e0849ccf000084800608001910228788026080000b6c20a480301ae924002202800800380800dc9025288804606e5140014080df2b004d6c80580800cb900260480ce2129c800249faab0010e2053dc0172080016703edf08108080043f0044a0827e062a1c028808014e709b9248120502ccc003405a99c0012027dc8003c0801091001650801408009fd094aa8808808096e50013988032,
  0x804d1b0003cc8038031c04007c081972900069c803c080047f02dc0c801ad6024000580e1db000181450e0003e080240b00ab4c80228bd2e0009005160000380804813001ff080f0080032b065cf08016054114063e08020b10039b88052080066509c6e481200ddf94005a040890002a02ec5c005c01cc7c002a0804b770053f0807c3d7568000c080002b080006d06f901000c1276380012080147500a17c800804723c003c2f662c001005becc0018080215b0f50f480660801a05048120802c2caa5800d008ad8250000488012274494000847261c00180805c4d000a34802a08008690084b08012080280d003d24803a08000ef080015d014e3900540800d85006030803c082736b000b58804401f150000c08015c10a61d8803c080dbf7002ea080a811951000d015699000840db288005c1bc5f0000a15135c00140801c090b540c8088,
  0x84fe400840800f47007e84803ec2b1a8000621cab4000a0800c0b003138801e08005170623f4802c14fb1c00780800c9d00803c814a0803c6b0049a084b008733270001008004037998001808002b35e12c8801208021dd01cfd48084913d4c00b408012b926ff048042080273502d810808c080094963eed8807046fb180030083737900004880060808af100c32480364b3ea00054080006721d5a880800d3838004612b664000c0800b9900132c8116080031d0cf328800c09772a100001080160800a576703d4813208000fb0102c08014133be80016064c2c00140800d85001154804e08013450037288052081f2b50000cc810408000b5080010f08cf45002a0430e8000408000c50c6060820c0638c802ee0802fdb00605c81b608045bb0440c0804e7145ec00045192f4004e0803ca701b300802604da5c006a74742000140af9bcf000008805408022f7002f9080dc49f1280042,
  0x800b230023f0817e08017d50016ec82d2042370001008001b107adf0806c080022302620880aa0cf7fc0174080265300a3fc80c6040030000408000e5080013308e6c90024080060d6c13e0800c08006f10214f8801e08007cf00407480de0802ed3000750808c08018710d1888808208004a900579c80140804d51005894801208008db0102e8801608009d905ee6c803808402a30000448052041208004e080046908005cf003b1d0078091bfe100002480360de4b0001e594d5c003805587400ae2c57c8001cd3f590001e0801df503e10c80a202e8f000120854c3d00003c803e0801f0d0f287080ba7e20a40066086e37100005087c8076e40000a039e1c001224286800bc759df0000c2c58f8002a0340fc000c08024c5027b4480460801c2b0046808018baa5f0003e100004f0be604801c084e4930002048018465f0c000c092cba500000c80320445d0001c14a2b8004e,
  0x8a0040042080425503ac70802808000ad08002230319810014a11488001208073df001474805a0867f8d00008080580819f6d0000f0803c0800043080015b41269900020803afd06b9ec8012157bb0003c76df1800228005a400080f4264001c3a4904002c3acde4001e2f96d800040871d6b000030800c0815e0300043880b6082465500070c80120e981803a607fa4c009e28cca0005808002d73455d08026083fa9100045480421cde60000a08000c7144ad4801e383a30009605b344036c080d1690006cc828219bdc800080295180066b7149c003420c25c0014080076100d30c801c04a10c006e2f76080012190fb4003a080ac1b002790803208022db001a5c802853cd3c00b00800a75013d5480cc0c2df40036a480b8003c07f5a00034080253d0625f8800e182b4c008e0a5b40002c087e8f3000178818c,
  0x801d5d03d53c80320801855000920800408003cb004098800c080002b08001757c4c41000608025bd0072248036ac31e8002620cecc00a6093570007e03897c006e052ef80088080022378c91880686e4898001e0800b5d01ec14803608089cf001150849808021f50021e081aa08001cf0316dc800a01dbc8000c08008a5013620803c080094901c2a880ec0800e6b723770816e0389e4009a0800509107dc080661ee31c00143b89cc00400675540006080013300fb40800208023f30c122c8006080036d080049300ad3100fc08002330213b880280525a8000e0800da323b79c80640800dab01d5a4801808006f10368f48018080093512543c8080080349d00143c803408acf0100006c801208020ab064488800e2708d400ae085f0330001a080226c07d40078080096b009b1c857008001e708001f3024565002c8a9ca40006080145900132880cc08a42bb0000708028080008908001b71641c100f6080ec69000c0c82a808011d7000c5c8018,
  0x10441400ba7cedf0009c0557a800160886ec003ebaa070001e230abc002202cf7000f008001fd538350805401ee28004801abc800382ff738005408001df0529a080b40802d71000658807e0800e95055244808401c70c004624ac6800500808f1d00d20880dc9f30f000120801a9307937480200804a1d003064801608013670093008018080017f018810801e08007ebcc819c803c115b9c00ba080e35f00247881be0808951000e74807c027354053c080166f000f7c806009b9eb1000014803a1264680002085bb0100008c800a0d51b0000e080063d0215148010a1d8940068080202d0046cc804c066abc000815cc7400220913de500001880240800c5f051e70800c08002f5c74fe880c80484b8002827e4a80072080041b02e1dc8042080092362e530802a1b1a94003c08005e7653304803e08145450004b8801e2b142c0004,
  0x44f4c000260239fc0016080e1310004f8803804c4780186bc2154015c3b448400820809025000510802444d64800360811519001854800c1d5164007a080ce4d003ad0802e08001cd080030503c6850006080c1090001c8800e057fec0036371f20000c033da8007c0803c11023bb08090173af0051208616c300006480945eb54c0014088971d0000bc804602c310000e04e9a4004c065e4400181b49ec0006080003b76cbc0809810e4100018089a67f0000208004080300d002868803c050a60005a08006fbda4da4800e250c3000841b9e18006c08002c5bfebb0803a8ba8bc025a078e7800660803d850211fc8004474ad40006079848006c1d4ab0004408039b30033b8803a5bcdac000e08010a3029d6881240800265006b7082c408117130039d880020804efb0014bc8040084174004a4809d000f6,
  0x18c1c40120025cf4013208032cf0037c0832408006554f1b28800a08112eb0047dc803c10311c0032024aa8005857c3a8007808113950035e88144dae0200092440d2c0310064d7c005a08074dd01354880740808a8500f500805a090d94006c0800b650056e48042077f90001c059ce80074080258d02e150807c08026f5000b28800c08001f700c840800e081277900012480ae09f0dc5000008809608001255359348096080189b228310802e080017f689b4480600f2bec006006516c024802ebac005e08573ad0000488138d7d8b804f4144d10002a08035410030ac80340801d63001bfc8066080009708002b306c3d90014080b30900afc08030082e4210005e0802817fc70003802d5200018045310006008010b1005bf0801808068d1000380803a08088910026ac802a841338000251255400880801eef003ffc803e080139d052a68802e3891fc0006,
  0x1e2100098069140000a5b7afc000208046b100e888803408000e30d55408030072ea00024080098f003f78805408001eb0a6a10807e8d7c2c00200800053243ed4800a08005bf054f60803208071ef017ffc8076080098900a710802c080041b005a6880940ca8f001f4058e58000c08008271f9030805a0808a7900cb2c8046080060d011d30800c08214550002b8800817b7c8005808000fbbc8248802c28b8200118080215b0741f082ac08085f90100c8811a083acc037808010c1001dac803808992110000bc80100801c810246e480360800f590016388012085a1030002f480260806053011d2880160811ecd00117c8098042494001252d5a800460671940044039b5c00160acb18000c08907000da080191500185c80c40800d3f0059ac800208000e508001f71585110004172d580056080976f006d248036028c10000649bb14000c0808ee7001d6c8012080c5510003988072,
  0x82705f0003fc806608000ef02d060802a0818f9d000234801808b2e01000024805a01e6d800060806ff70107dc800602b4d0000c020088001e9ee674000208550cf0000f8807c08004630644408048080269f00ef108048029fa00060ce0a6000cc93ecb802c40801ec10adac0856408000efc98088801202ddbc001e0808fb70006d8800608044170006fc805a0802ce10018a8807801ef18007213ba2c002c080da7b000acc8012228e180030080e7d7002668802208021d712452480149e8b4c0006c09d70002a084016f00044c801805a7fc00542959840006348da8002242f564002427ee5c01d002ac1c00068266c000040545b800960806785013b84809208045770004a880280801ec50358c88590080260f035308808230a314001a580dc0006061aa8000e40830413000338800a226a040038a729540022,
  0x8e5a0900001080a802b9a001a40800d8102f61886b408004079e14d0809c0819ce5000158806a221d0c000208009c71ba5a080120827d4f0000dc801221aa08007840bb38000c534350001c08000e50b1678803c9f46e000246d474800060800e752a894c804e02ed70003616e1ec00247798140054080337f003e4c803c08024f70061148008080d20d0009ec803a0802333034f68802a05a834006ebe1248006c19e9d000340fe26800e408001af03a92080c216285406240c043b10000048204080246b0087148048050fe4001008002691d89ec800e08000ad02114080e8023010002408032a703c438801408000e3014500803c0802bf9008c78803c08100c10019f0800a0807dd5007cec802c82f96400060b42a8001c08083cb002be080248efa28000608003ad018aec80261d3540006008003df265000803a0800d3d05bbfc80240802ff9001a94800c,
  0x8004550800665003e5d0058080a8e50051cc80fe8677900216080045d00eb9c828008003ad080089f0051fd004a0717d0001608002a1080033b0137650018abea840024155a9c00180631d4000c68b8fc00205aa754000c0207dc000a08021130cf078803c08079690007e080ba03357c00147640bc00120800175bf7a6080100c9300007808010fd06e6d0801408001c9080028706a04902080800061049fc880a4080009d08000b5663831001816c360004c08b41b7000018800c080003b22c950807a0340340070080422900351c824e080011b02734084f2080214900ebdc801828c6dc000a0800c5f0c13f8803008061c7000a6880240800a1f97281080140372c8000a68259c00aa08005ab003560800427cfd8001e091a94002434680c00840803341000ce4802a08002a1012f1880120801885014604800808027ef0006ec801008007e15ec8fc80420803b7b00d7a0804408038d7001538804608001cd01448480ce,
  0x806ff50044f4800c7dfe8c00081971bc00e8080f6df00081c80ea080008b8af5d0805c0800427234e48818a08002ef080041900e25d0024175c8c00180816543000e34816e081651f0000f080780800083080016f267961000208045110159f4806008001d3094dd48010080016704fa1c800e01f1e00018080081503b7d080a20cb4d40064ada1bc000e140f18000ccf82d0000a0f2b5c00a808035650417b4810a01c1f8026a080010708005ab02a67d01f608003cb0ecc8881620800083080011508e05d01ec0800b5d00e13c800e3949c000060803c43022844802a04316000280800bf52998b0801e3b06ac00080800d13005ec4809003572c005808000472235fc816a0800a97001e2080060800c5f00800c800a0800281009d80802009e3c0000c080099b042e08800ab063f40030080ab9d0003e4801e080067f0074e8803008011d1002b988054080226310aa30809e08017cb08acc480fa080006d080079f027b410152080022d0091b480c0,
  0x21d6800508e1e5800580800e950517f8803c08b611d000030800c08004431958e88018080de59000108801209418e300000c802003b51c004c0a8f0c003c69201c00a208918b3000090804245d59c01aa083df5b0002e8817a219264000c080067f007b9c801808000e92fa0fc80660808acd002fd0806608017ff1698848026024338004008009490bb2a88068080cd3f006c5880343c2ee0044a080c3e30001d480061cad000050c7f460003008002ab3d4600802e080610f004a64804a08001f3008650800c6746d8002e080111509a704809e08015c50010608078d482b0005a4ed78c001808001f703edbc8010899124001e080060700549080501eff1000ea03c274012cb9081c004e1d8b9800520a113e100000c80200800b3f00827c8036080013900e3c8802e0800313be72d4804e1e8280027e155eb400760801a0508a3a8822a5151a40064,
  0x819d14003208011e70eb700803a0266c4001208aa2e700001880541a2140003c08063d90010c88114260760000c0805989003e58802c0956601000010807c0806887000f18823c0844f3b000140803cb326a800282ca498003c277e0000080803b450613d08048146c2000960c7f9c012608d3b802c4080504501c0a0803a0801aad03cc6c81260372600060080008b080042d0203a1006208d597f0000748016b5bd5000900800823007dd0801e04a9c400380800fb302321c81680808d0100071c800a080134f05fdc080200800377b27900800a65ab04001e080062b00f99080322974dc043e6fc4100054080230b002c68830c080485b007250801e5cd6c4004e05e498000a0808cab000dd4802a0bdb70006c1788d8001408009eb015b30805208004a9016cd4800c08001b104b7d480309822e40006080059f005f58800208193e1000fdc80300825d350008148016,
  0xbb7b50001208007270080f4803808d642900001c806c08069c5000404801c080083300ec0480081add7c007808275d10000f4800c14df5c00040800029080009d1e3595006c7cddcc000203ef50005408015110632f880ac08003011bdf5080481795e00038081be870000d0805e08107c300270c801a02090001740801fe10435f888101cf79800a008001c10d1298801408016930fdaf0802e080001f14940c802c0ed80c004e080f503002cc0801c080243d01696880669c8064001e0800713047a00804e4128b400b608002ef0112a88016080801d0004a480140796c4000477238c001e1421a0000e0d5efc008209c3c0003008000490f14a0805c0806bbf01f8e880d8084430f000068808408e18a10000508102507e6c021c08006bb0746b4839c0806fe9006214804c0800d21013dac808c087a4d900007480040bc334001208036530032a080a2080cd570003cc80120801a8703d9c8802a,
  0x80032b005370803604e7d4002608003c7007fb8801218626c001822c184004608017090016388080080002f1567e8804680bfd4000608009eb01f08080360806443000e04804401b65c0072052988003001b44800580800e4b001d88805a08020c300486c80f878ae0401ba0800277033180812c39f55800080809133004af8855208298d5000604800408acfc00920e23d8001808026c30020d8802208041ab0045b480560cd4f8002808005291e3a68803008000ef8d45d880d20453b4006e0801dd7000bd8802a080080f5f12ec801e05cf18005408012c1052540802a02ef0400fa79d268000208003f5006a9480100817bd90024b4803c080016f011a54803804dcbc0076cc468000e416dd4803aa383fcc00903b330c002aa0bbb0009611a6140132080021d558f20839a08012d10012548002bc703800220803d8500591c802a,
  0x222a8009002542800783c409800060800295603d8c805a0800071080007f02b3f90050081447f0004a8800408005fbd0b12080200805c6f000ee0802e0757ec01b816dce4003c9becf402e8170f2c02029c7128000e081673f00028c809c99edf40028080a9a300105c801a080020901df30800a3c447c00140800dff00299c804c08007ed023064801830ff3c00420800977013f3880f00808003009d0880140bf4a0008e09a18e300000c801a08015d70022d0801e406dcc00a6556b18008602ca9401aa2b42b80324036820014401a938001064f27800720d874400d208002a10f8e5080b408009a3af7268809ed7dd5400160802f27011d6080b40747780024109a10000c0802527000708806e080028308348c800a0802d490081d8803205e31c00460800125032f288032a8cbcc009a080015104a5e08012079bb400c6,
  0x444fd8005a9602dc021e080064774093880580815c0d002dd8804ec218340062c7c8f8001e8d06ac00360804c1500dbd08042019a0c007c080003b0630fc809808acfd300005c80060815b330003e8814e08fe1fb0000548036a0ec30004808075a70120c08036080771d016614800e08001cd02fdf88060c892e8001e19ebfc004608007eb0122d080320801183002374801853eb4c0028051aec004217c9e800fe07591c04a81f4e74004403eda4000404f11c00200800b110067c480600800527748934802879898400e0a9ef74029a081675d0002a8812612658400120805437001df880480807fc900c21880040512a00018100002532f970807e0c557400240800fa10d010480120800ffb000dc8801201c854005003eecc005e08019ed18b568803c08008c30f45f08030087be09000030810a0800af102831c81da080283d0029f88088,
  0xc96d1c001608ff8470000308036b9a114001e080014b08003a100b68901640435e000e2141edc00140807655000424803a200880002c0801b910088788082369e040026b5b6e8000401ffb00060c52bf00026080094300691c80281574c400060805cd1001de880144373c0004008614470000c0805c08193ff0001b8804602eaf4044608021fb06a1f080884d3460004808346cd0006f0802a083b1950005c4803608005d5003d508068080f977001c4080940304080414563130003605763c000e081b5e70005f8809c0cd6d0000a3f6b4c0020080aac0034c26f940002292c300036040acc001e326b78001608002cf02682c802c1af12c005a0829a070002f0806008012290075d080120800287c06a9c81383f8fcc001e080221b110f80800c099ab8002408736d9000160804858679003880816d77000a8080e4,
  0x84c7c9000408800e080b107003524807e08016b50737508066393064007608011a7001de8800e080de3b00010c8006120e500040071850001a0800065114f7480708d9a8c0030049efc009203006800420e4a8400122577b000040b62c8006c7c1eb00044083f4c700042880640979e000fcb52d6802b2080032b84cccc812e0800af100a13882100801c550031d8809669b4140004b943b400ae01e8b800b4080268f004d7081a60802983005f8c80341b75cc007e080013322692080600829591000120800e081fb650000748010097da7500000c80aa08030a90426b0803008008e902b19080060845be3000224800408001e70200f4804208011a501d8c880060a034400424305a8006206ac1c00420804945041980833a080050b002db48018019a0400360800b5d1ac8b080240807e4300277880440806c8f0011e081680800fd3137dd081d404dbe80156,
  0x800493003da4809e08004bd1c97008084022c180112080f0430013bc804e080a141003a38800c08019db0184e080da15b44c0070080193305ffc4847c07e7dc003c123f14002a081a80d00042880b80808b21011e38805c6423a0006c09d8b55000008802208001390c2fdc801e0c2f28000608012730085ec80fc08000bf01f0a4802a04bb1003e00804807000e50805ea57d34000696712800540800cbb0051c080360d2d14001a3054a0000a0aab8c0024081106b00015c8008081b9fd00182c804608013f922885880060814ee5001d1c808c1b08840046080033b007d8880861086bc002e0f1e30002c08023350530a880064537ac0066da9620008a0d27c4001e598310000a080223902c334802c0bc644008e57cd9805d808015cd3192c880480834b370000888280ae9a38001a08005dbac8d04801008032b70008f4801208013af1f50f08024,
  0x8006b95e86fc84c264074000201a2e80003a99a65c001808021e5007f5c80240816ed70018cc80200bf57c0040080135701d3ac80088817dc00240d21b400062fdef0003c7347f800181097180004080662901d7c0803c568008003208008c3062d748012080b4c1000140801808008f5019e5080a0087d3870000308102080338300b19c80c60800dd50d3a4080626b5cf4009c080397d04a03c80d008380d500005480c80808a4f001d5480fa080b1110004e0814c08017b30012b8819808009ef020398823a25f574001008004cd08005c9003d8d000208003590800427006041007608018c7036ad4807e0819cd3000828803250e8ac00a608001251770788008080a9930019a88100080833f00dc0880560802db301bbfc80540213ec00281abd1c00060807a0501024880a804f3980056038bc4000a082f0110004988044080043f08005570053b1008408000a308003ad03d3a9024a0fd41c000c080017f22b2ac8030,
  0x62cddc00040807d1d000354805408c3b690000248056081587100068080a60801645004d34801808022670a6ecc802a08004eb1d9430801e080384700120c802c08004a9003e0c805e505ce0002011ba20006408052db01e618800e26cf0c001003c5640260080edfb00100c8286080121d2da530842e4928bc00220800b1504ce308048080ec7b002760803e041984002808010793341ac800c13ef9c001a626858003c0a8e30002a080b8cd0016048010080048b00a3ec800608000d30185708054021258002c08000f106659080121be504001808010a5003e3c802208008dd03d1e880180807e6b009ac880749037a0000608bbf4f00002c80760e791800780803c1f007c68801e08000c7025974807e6144c000c00800cb300e4c08320080001f08000ef12278100300801549003a6080181939f0006438329800200828379000ae8806a06f414004802046c003805b24400e8,
  0xc803000425959f4001803079c0066080119b044a70800a08022750ced9c802c213a84000a08003a104c0b0809003bbb00086726374022608bde80530830c98005e2558ac001e6f9a20001e03c114002c080385701012c813c0aa55c00301e7adc000864c33c005e081aa55000108806801d968005208000430800047036ccd0078080002f080010791e7a5000208002814df7808058060090006201fb7400780f586400060816b1d000530800408020c304c008800ea802840034080098fc73df4801e30e958001e41fb8c001a068308001e0801655019424800c4fce4c001008e8cc002c084b8170003dc801208003a100bc9884bc080280301a9b0820403213800360802e7f000574833608001c908003d7010d910006080563f02588c80169f21480014143330000c0806601020318800408039af0370b080180b92200002,
  0x80486b0006f0807235eefc002a080017f00f88880f601f11c039208005bf21ea38801808a41df00003880e209b155900000c804e03fd3800bc0800af10d390080120808f3f0052ac804c08041f303dc44802c080ddf5000364800c0800acf012a34805808037ab0134dc801a0800d3f0015708046080170f084d44803c01e09c000e08096d300215080340801dd7037fc8805408348ef000540806e08009a90222748162591ca0002a083049300053c8040c4d55c00380727f4000a200d7800ae080501b021b7c804a081c93d0000e88016080028700783c800e090f7c300001080a009f75005d0041f70008c0802a25006148806a0800a13002e4480ba1e669000080f4640003a08000dfc2e50c800e086bf2300007080760cdcec0014085312b00003480120801393002af8800a08021a1005c1c803623ac7800d80de738001e7a6ebc012c080625f0020948002080013908004cd020dd100463947dc001a,
  0x80009d10bc84804808026650005dc80300800a2100444c801e55aef8000601ff44001e034aa0004a08001a50a366c800c689e6c002808004bd203dfc80b4d49acc003608088a50007508056080144d027bb4808e2b6ae800380803383003838800c09484000d203b36c01980497740136080017f07ce0081a08014400046081e70100072c801a0800bc39862008022194c640018045f6c009806d13c000a0a20a8001808003b90f3ca880a40802c87010ff080ca6c38c4037408002ab50cbdc81180800cb300141c801a080009d1ebd10800a080008b06dd1c802c06f56c009c418fac001c080cc23000bdc8006080110b000ee8802c08025810008b0804c0434280044080395b039d10825e0800955036afc81e0047704002e08003590104888036080041903c93c802c080269b07dd7c8058295374002608019db00209880fc08001f302bc00801e02bf34003a,
  0xa38c5400380fc4f40046021c780066080121d05403c804204ce4800b007f6180028082ec5b0001c88012066f54001e02afd8002a93593400360d0158013208005c900270c877c080013303b6b4800c08214970005d4801010e23400060802a5500cd08801a28ee84000c080c1010009bc800a01ca88008c080a913000f40803a09235e300003c80320802681003728801818a8980012165ba4002808d2adf00006c8032028760003a0800049080050305b5cd002a021eb80048080015d010d58806e1fef740012a2728800340803307004c2080ae0469a4001418000114d6d1cc00608162d100223080a808004a3003940804684e7540042200000708000592c8651001e0800eb708309480e022fad4029421748c05345b0bac004202b160004e080041b00cd34800a08085a30032d080240800071080013d086e6900360802c81006f248072066fd80042,
  0x80664d004eec801008001851b891c80260801c4f0065a8801ca5b9a0002c2426c80012080115f1c0c3480f0080e8af00451c803a1a685000624a2114004c3cd644018e0bdb3801560b51d400100805f6501cee480aa08128cf00011880f032403804b0080019101b6e880401259e800860811989001a24804c08006a100258c8012079e30004e35d2340048083b8450001148006d877e8002c1794a0004c81e268000c08030a30040b08036c1b0cc000e6c65780004b14e60006c3d303800b60884583000044800a8c1ac8006601fcbc004408090fd0053e4803a235c8000a20818ee900042c801208006a30086888066212d9c00380807267001154804813f9ac00168ba5e0007e02003400022ef5e0007008004bd01524080020804e1700110c801c628a1c002a01be700014060028000a,
  0x800aa9137e80800c08000e5044b38803c0800a63005cd080146d4cc8005408008ef03e2a080240b2778003a0fd65c00a208001150113a0803c069ca800140806b3900898080340e52d801740800449151650801408022e50e42a88024227cc0006c08015bb0029d880160807b170006cc80e00802ce3000ddc8130084153100005481d0034c640136080009744d930806208045d902d4c480a8080a543001afc81bc133e94004c083144500015c816a080134f1d5bc8804e165bbc001e080015b5d514080046e97a8002408016450034b0802c08002e300669880702d01c8006c08009430026a0809605d4140020b1f0ac0006081f25f00039880340802c59001980801e080003d08004c10b3035004208014b1024fc08024450228006c0803ec50007e083de023f94012e0f35d800c40800071022b00803008073610106e0805c080d1170077d8801e08002a50099d48016080009d05dd80818c08023290051788032,
  0x800c4101cc4480420b0e08001808cb591000048806613c7ac00200807d330032bc801c048d14019408007dba713d485b20801a230df25881143febf0001e74b504001608004cd053a488048021438001a119924002208008410268808006080158f00dac4808c1150fc00460803023000ab080ae1cbd2c0044285c1c008e1061d0008a04a22c006e0807187004060803608030fb000b5c80040836d79000054802a080001f19edf8801e5e56b400080802fa5011a7c8040080064703cb64802a3ec7480056080038b0ca6348078347024003a080385f001e4880364300140066a4c0d00006080730d00326480120811359004980803608009054382c480de08003d101744880120800c2f0cfb94805a0826dbf000180802608009ad0018c4803410002770091ec80d8026244009808007ed4c3a9c80e45110ac014e083ef8100058881a60806439005dc4804c734b140012,
  0x2aee8c00680cec54005a08002e700ba88804e2288fc00d86c8ee402081c90ec001a080514700b3c880f6081001500015484240940d400c80810ae900026c802208004fd01fb60802c080059f07ffb8802a2c252c00760800f0b359748800e04bb44002a0b38b2b0000088042080004908000610704a5002a08008f503aa80804808004e1179a70800a2ce68c00060d60b000500802e9d05fff0805e080305502a87c8012056190002a0228b4007e02c1000018256290000e125c7400a0037ca4027c5db25c00740808fb900094c82e608000bf2915b8808c0ce6b000c408006fb1833a8802a0801bf7000834804408001911854f4802e5de010004e080333500053481a6080a7570010788010080008b08000e92114e9000e33d15400060800a7f01a2c0801608ab6af00005480440fec5400e4081a1470000a480d2080074b004a20800c11a1e800722632cc0004,
  0x802d070091c88002649d3c00122bed00003a051ef4006608109990012c080800801b91001c40801e080036d034f4c80840800c31005d3480ae0b61a000060a46b4032208000470f6d50809e08226bd00080c802a080127d010b4081ea0802a83000e6480480802fb3001efc80424bc738001e080017b01638c801e1a982000e4080035904d77881800805c6f02b2a8817a0872e7700012c800208005ab00f2e08030b64040000a080b6e100738c80140a1dc4008a1f4a1000722ba7a4003a141c48000e0802db500334c810833dad4002208010a3002a48805611cd2c01e408009e3006f3c83c8977a34001603ece8001e3e3f4c004e03e3a0004a0abd04005a0800209008f18805808819a90000488146036a84008408016f90169f4802805c6340018069abc005a02cee0002c08029a7003e9880162800005468cb480e4080020b0f5634800c,
  0x3491400067506d801040801c5514a44080642dce8800560274ac00960979a00028143250001862c22003560823e2100007482bc0212c400922d2bd8005a0830c4700020c800603f958008e0833f85000204803c470814001e08067850012a880060800b5d007eb480b6d5b47000220921e2300002480a408008150028348006024c280030d92de8003a08043070005dc8012080011b012540812e2835ac003a276390006608005c9006e64804a0846e590000b0801c0afdb8000808171e5001fb8800a05472c014a1bc060022a02120c00be0800a9f006330829a080499700747c802007aaac008a6e91c800120f767c002e91384800f6080023b25407c8050080003508002bd15755d02640802c2300128c80ca088bca50000608012084b547000174801a1fc5f8000c069b90002a080024b080041b01161500104bc6cc002a,
  0x371fc00580800199030b4c809e087a4800180800745010178804608017410a12bc800608ba809000030807408000bf080074f01ef89004e0d06dc003a01d088003634d3f40062080ab4d001e3880240299c0026e0801f9711c4fc80fc08006d9496f148032080fcfb0002c8804e0806b11002f44802808003370238d4800e4c3400000a19dc9400568ed8c000e872b670004801aca000c8088f16700011080b8080df6900696080de0d8fcc0080082dfad0003448252c6898000880800e7500ee50805c0800c6100287880280a64280012080048b08ebb4803c080050900423c8020082c7d90003ac8018547b74006a080001f08001e743f1e9005a0800c9102f274806c18ed6c01a40dfc44012209f76d500001080f46a969800620809dc30002448070a8965400140538340030080075100655480587eb1b4009606be8000200800185999bc0803c08002ddd19458803a,
  0x60ead4001e0800853007ea0806a29ea64011c0803bf500983c81180800cb909510c8054080042500768c80361c19d00014c55078002e085fd370000cc806699660000960800bcf4c1904805413c76400120800829018a6880ce01ba8400180822b9d000b1480060803af3000a7081120743ac002408003fb08004630066b50090080636d001044805ccf8efc01a21add6802b408008150020c08036081b90d000524808275da100042085cd2b000054801a08000d316feb880ac080064101b9c08368080060d562d508028080006d0ac5608026989aac000a026c4000060800dff0281ac8002276d7000180800251160a0080180800a8504ab908004072cd800840803ee701674080443811780078176888004c08141b9001050800e0805fcf001094806a080235105e8c080360801c81012c6c800603670801040800d8d00184080ac08000c7021d6880440800fd3010be0832e080044f2dfe1c8050,
  0xfaadc003e0375e8001022f2a8000e08480250000c480521d2038005a038ae400a40a2e8400340812e9f003e9481b20b1f10000a08006470024848050085de570000448004080538f00168c805008023d5001b8c80420492100090401c5002d601f7e400460b42e80176a2454400900fb60c001c08010870022748018080492b0292148014,
]

theorem S0 : RSFrame.seg 52065394000000 52065394997614 0x410400000110500114110514144144455515555554515555114515554555555105555444515515501555514155555505555554114555115114555545555544155555554555555515554545555455554555555554114555554555555555515545554555504155515155555515555554505515554554555555555555555555555555515555555155555555555555555555554555555555555555515555555555545555555555555155555145555555555555545554555515555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555515115555555555555555555155555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065393991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52065394000000 52065395000000 52065394997614 0x410400000110500114110514144144455515555554515555114515554555555105555444515515501555514155555505555554114555115114555545555544155555554555555515554545555455554555555554114555554555555555515545554555504155515155555515555554505515554554555555555555555555555555515555555155555555555555555555554555555555555555515555555555545555555555555155555145555555555555545554555515555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555515115555555555555555555155555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065394 * 1000000 ≤ n → n < 52065395 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065394000000 52065393991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065394 <= b) (hhi : b < 52065395) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065394 52065395 RSData.cov b hb hlo hhi
