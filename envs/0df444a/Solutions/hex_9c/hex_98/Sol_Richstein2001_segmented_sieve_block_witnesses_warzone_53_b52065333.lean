-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065333
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:57:54.816869+00:00
-- url     : https://prove2.me/submissions/70aac708-5667-42a5-ae7f-62fde050f827

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065333. Every even n in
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
  0x3276c03e6080683b008df8800652273c005a4a84c8001c080ae71000450803204f774003408022ed0e5104801808862c0002080010d08001fd020211001c080041b080062f004399003604cdf40012085bd8002c9dc07000460801a1104e23480140654a4010e08000e32a3d40801e08320b300046c802406377c0094080184901194c8092083934d00043080400800c1101dbb0802402b518003873e5d801ea080010708003df023dfd0300b004fc02700801a9300498c80da08511e7000050809a080013d00dbfc801e0806e7500126080d808001752575b080080896a330000e0800408185950003188026384424000c2a260c005a580f0000420dcfc40010080489b0111e4800e08002572ba8c0809c08b6239000068805408183a9000da08046082c94b000624805608007c95bf70880180804a8f00069880a289d4c4001c0817fa500014480660800529d4ffd080724aff1c009e06e930160c,
  0x7c4c4c003c08003d70aabbc802c08036bb0009d480760806d7b000a5082f0080015d085150803a067d040018080565f001f148036082e3cd000900807a09f27d900001481240393e4018e3248f8001808091f1001118811855bc7801a401c50000f60249b4006e1ef2a8001c08020b9000c00806808039cd023db080060811d4d0000ec802e0803e57049c98804a06a8ac0024361c54020809ca8c001e0804a870269a0808a08044a500039c80aa08131ed000298802a0800fe91bf04c80362749780250080b28100052880da082abdb0003dc80220371a0000c0807a7d000318801a924eec003001b89c004208031d50291108060080cec9000f50800a0986ac00786813fc005c08009f51ac36c80240800283080099b00649d001608008ef001a4081c408003a100ecd881025a409c001c3fa74c002a03fb88003e0803a790014ec800a066528008a0802329001a7c8348,
  0x80064701755c801e08008f50055508014116b880052080f2b300075c804e08004cd4314a8801e0800ab500641480de0dec300002167a1c02a603a28003b2d4c85c01640411ec007808000290843a480a00a43c3d00000c800e0800971002a988016080006708003730714e5004808008ad0081fc807e0c4dd000500805a2900859080220804d650006b480c62a7560002a08009a9060e1c805a08046c7001bd88008080246b0e15788058080dea1003b2880140803ae10024d080180805b9700e140803c0a55d57000008801c4e39f0007a080089f03ae8c80283023c4002a025638005a0806227025614817008b1d401841b5a6c011c080076100dc84808a8fc11002740801025001c98807a084492f0000f48208080003b20dd7480200803c1f0689a4801e0a1e4d9000008804e0573f400520e6748000e0802bbd009bcc802280c47800384b7e3800e208011ab00581480320810d35004e508022,
  0x26d29800040c9b1000c208127010018dc8006080005908001d3168701000a0f10bc006208003c7097ee8801608facf9000054803c094431d00000c80804a55a4006a35217000380821da5001340801e08335ab0000ac800a1accd0004a0800089124ce48066504f10002808000b50f99c08050351920003a0806fe3015d8c805c0812fa3000cbc80cc08027b9000b14826a06b2280192087da0100012483d208013af1046c0802a0805e390077548012080f9fd000638804c08031b10338d080060a1844000e080035b00468880460902dc00d2080018d0fdc088018082db510003d8804e475374003c5ac1d4002a08003df4bcfc08024034128000c0358e0004808e793500003080144f61980034082740003012d6e0002a09237c0006080017f060900803232c1ac001c080093525cb24800c0801367012624804808005031b79448062155248000408022db0006f08042,
  0x1cdf940062080c99d002740809c10dbd8005208007bb00297c800808bd26500002c804608010a3018d38803e08018b3063344801e08054f7001090800a20f1fc00a8080279d0ab09c800c08001a500a26c8002b77cf000580803b230005a080ea080043f02325c8026079240060c08000a303f77880180801615009a788028082f3a10000a8801808001e705d2e880420804c67004b9c8036082e345000588801e9f9aec000c178eb4004808007c90024fc80207de3dc005a0865d0005801de8000120812e77000c6c80302d419400200800cc7005f1480223bf41800540805cc300cab08024818028003208015170070c4801015408c000c08005db09afa4806e0bcad0003c0fa8b8009c08a166b0000208036080b98300268c850a242420004808009552f8450801c3541c802c4080015108002e701df11011a08003d733e01c801e080011b080033d044fa1000c1466b8002408001c108001fd0218410014,
  0x9659af0000248008080386500166c805408010c10116cc800a0936c0f00001880300805df1006438807e0e994c004806138c0026068660018c173ac800300829b1500005882be06448402260437a00008080082930fc7080420243f40034980cc4005c0a19a4008208004550a4838801408d104b00004080a608005d500696c803234453000220800f29106df4804209f43800d80588780008089b3c9000038819808068690004d88124080010d1cee7080f20802ce9003f14800abba77800060800db702dce48018270ec4004208005b3029568803e1d826400e23d8f78005c59cea003160847b87000294813808018432452a481700885b1900008c800a0800c730042908012060fb4000637cc200038080e3690003708030080070904b89080540813e7d002ba88048080061f41954882bc08001250860a08042081723d0000b4800206bd080066020f740064,
  0x8009e30024cc805a519618000c080658f0233d08044080007f2ea248800435a42001f40800137283b688058917bf802b813c30800fe83738c00120802a6b01a4c880040ca65000680502a0000c16343802100804333002c0880223cf0e4002010f7540094c538ec001a08017cb0013b88016a43f1c00080801e890b51748052077e98000e0800445080044f0069bd04ce359ef000820800a63035cac803608017ff0faec0803e08031ff004cf4801e086753500002880160c5acc0062080006108000ad6707c900340352b0021e0b6b5400405283b400660821a4b000078800233cfbc002408021d7007984800a09700800245670000026080093561029480ca03d9e0005a080644f00117c80600e732400d4087659b00003480820a0e000066037eb4002687d258001cabd29000180841e37000180800608015970092f48048,
  0x80e93300020880340850dd100027080260800821a8cf8c801e01ca48000a0800119047cac8014080013d043d14801e0527b000520800cf10c8b7480da0800c2500282884380807277000a288396080035b4b369480180c0ca400280e108400200864f61000034801e29f560001c038e0800062385cc002a080bbf9005d48802a0803ae1001524803e33b9a800423e867c001c2644d4003c1ecb7c000208001190cd3c0801c0803a1501b258801a05ab9c0022080269b0448b080380800971001ca0801e62b0f40076080f3d10008b880480c80e8002408057b5002760800e09e734001c0c88bc00301b3744006608001bb17af60800833fb3000540800c41014428807e080d46300240481f82b337c006a08012d10ef358803c080008908001370548d100360815daf0000fc80600a19dc0036080275f007368804e080285b0d257c80960800acf001b908020150650006a,
  0x80a05b0070d080a808238e1000220800c090023100002880b803cee8013408017630182b080580800185073c808168080337f004fb0801404be38001e087cad50000648052099270700001880aa08088210058cc823808744070001a4808a08005573918f08362041e64000a085325d000048801456e9d00036080ea11002cd4804608bb3ed00004880ce080d4f90001b480181b762400360800329015620807003c0c0018e08a837d00004480460ef898004208009c79ddf1c802c08017ff00a15c8060080004f08ca0480101e2dfc007e083cdfd0001e081f80805d6500039082de03fe140208080e42b002d6c802cd2c844001e081ed1900017080660538b4002403c884001e0303400054080059301715880540abeb0002898cb2000140809463000278801608082d5001554804857ea8400800806155000244805e08039fb033d80805a034794008601d6c00052080a63d0002948032,
  0x81352b002700801a3fddbc027601f76000de080017f02371c80ac080fcb50002348192a2c0a802cc0801a8700415081f608002d700fa5c80200809ff5002f3c80280809f53000234801e0801279000fa8802c1a5d00004696d29c005008007610142b480160c4d880012080163901debc804801a1e4000208003df048110800c0800d8700c65880040d3350000e0804f7b0008b4800a0803d970004e0801e0a57b3300000c8096082c7190000a8801a086c14009c128354001e3da410023e0933c6100000c83422a2eb0001208523df0001a480360800011080040f337e0100140800ffb0701788030082ef5b000088804e0889b490000dc80ae080025713238080b2111f5401dc03bdec00ba3302500010080083f4177b080320813ba3000ba480280afe9c00260800029065410802e02679c0006113898003c080016f013470806c080048b04db38802c1a984000120812deb001d748096,
  0x5256dc00280806fcd000cfc801a08012bf042a40800a3c335400260812b81002ea080342d98580086cb89e40054811bac00460800827002ce880141b203000ccbbf76800169ab45c003808009fd0e7fa480ea0805e2b00074881020802b7b0007cc81fc100006b093e7c80321f3e9800723890cc01da0809a75004210800c048b98001c08001bb699cc0803644b4c400328aea50029e38952c009e851128004e080aef5000214800c83bae400220b0a00001e0800295011fac8090541d1c00c0087aaa900003c800c0803ff100045c8084dc11cc0078038274012071e1f40296080413f002cc8804e080015d01312480060800e3b001300805e85068c0098080094d03e54c80a008342f700072c80420839f430004b080080360400006080145903626c802e08002ef01fba880e411aff00096039a14000e0e51a80064,
  0x8021b50ced9c808003abdc004c07872c0038179f44003608dd975000010804c08ca6c1000078806c2b0f80006e081511900013c807e08063770050f8813008001b7109008824e0800119080011b07618d048c0800115080032b00f01d001e08003d7c805e8806a08307c700005480ba0801b4f094530804402583800160809931001adc807e08020ab030de080120807fb50002f4800c01f20c00026b86a0002e08002770c219c8042080018d00ad4080120336cc00020805f950005688012080406d00c26c802adb75a0000408006411a791880f205134c00160809a4f000cd8801208000ad0e3d3c80c008003c7080061f00404500321da98001660332ac004a08018a700c56080180804de102b8108052089ada100003c805c0a341400521127100300080011917bcb084260800aed007524809c08002590800611005dfd000e04675000604d1110000a804684003c08001bb00fe4c80b6080491f007ce88006706cfc0024,
  0x46650038a08006f7685c8c804408e67c001c0800029080050b15093d0014132784005208072c70028b08006027864004a08040670006d080160843b3500009c80260802881025f788082092d93300000c803e0800eb11ab5b881b40bf4f00002080341307e08c801e235d50001c18a6c80008182be80004a9a400009208098c90023248016080012500f2d08054080026b008538c050ac265800060544fc009a082388b001038804208e023300003c81c20801acf0dcaa080300800013100002540194108a20804df900037480060808fab007270801e0251e40040397f8c000606ad5800120a5af2f00000c803c0806cb3010ddc802408000490800259034f8d003e20f5a8000a08017ff001464800e0800c61039bd88018080458f000788800608006fd002e9c801ec96d60002205e98c004a08095e9001238801003b028002a08043eb02286c80301302e400180730bc00142efcdc001c,
  0x80428901d24480180800419006dd48092054e50009c194f1800b80a3b4800320800cb300c84482a4080312d0010ec82a6080684b001050800208017bf003a9c8004080017f01dab48056080833f001fd880180325a800060b87e1d000004807802b1d4001c47f49c001208022bd01d01080d408009591e8b18808822fdb802e8cb7b580026c2881400580325d4002c08338c00060806ebd00125880480824e33000118803010001af24b5d88034080029308007b5007351002008080db0017b0800c0828ecb000088800a080169300e16c8026080e7f1000c888024ad4550006074a730001c1abf980060abd66800ec08003ad009320803c0206c801ea50ce5c026c0800e710021a480360800b5105bab0800608018d7004064801c56c9dc003033dbb4008003ec3c004c08002ab00939c800e08003471c1938811a080127100268480a0bc91840068086e5130000948022,
  0x74e134002608004a30160d0807008000ad07d4f08020069f70004e0d702c00fa3a1ca004f8d46df00014dbd048000408003f10225c0804a08003354ee30c80a00800be132c82c8044080223104453480180802947000cf4801e0800e1d0267f880220428f40048083eb6d000384800e0800c0b0017a880dc0b2fb00008086b6ef000040800608052c300452c802e01d9b8000808013ff01be08802808001af013e188008094c78016601b6b4016402f39c008808000530ccb6480082fdd24003408105bb00065482120801147008908802a12ee1c004c08018d103defc80020806db700b6f88040a768380036019e54005c19184c004e171778002a0449e400b40a05de700001481c60803a13000b7081a008029750016d080940812c130001f88006080024104f1f48030080123100bcdc80140803599000be4800601b4e80016c7644c005405469c0018,
  0x80079f0400dc8016080080f010950805a8ada04002001aa3400240801ead0643c4802a7d7940004801ed90002808003cb042c60801a111c440016080074b003c008068061310001e406784002e089d4a100007880080801d3501e598802208033a1000b94800c08000e901268480120a61e80006184dc4002006ded4000a0804bad00124880300800a7b09fa68800e0800d85426dc4806408000b303a98c80300f236400b6197a6802940800463010ed0819c080265900af6880620800199010d6c80240813c25000e5480ac08044f9008fac8422b96ab000242b17f800360802eb703a6b4810808070a5005b94800c34ab6c001e01a138001c088ec00042383c4c000c08435650000b480124fdb8000180f75900006025674001850f25c0020080913d001d2c8094b16b7c002008140e900016c8082080025f262d28808a0d9d7c003c,
  0x59f718000c080060d0082b080060ec88c009808002e741882c805eaa1738001a080490d01a84c80c0080055701bd9c800a0a74f0002405248800180373c801740804307005a9080600800655062bb0802044f8f0004e4ac0a400349320ac003803e02c00e808053e9009bdc84be08015f701b1f0821c08001cd172a68802802404800120fc38400081a845c002a080510b0010a0800a16c2240002080035b083ea880280b5d58003c054a800038080017b022970801e49ff84000a0808f1d0003c0808c4657a800b408013c3012d40801e2c3a940016059478002602c2cc0048032234002a082a16f00030880a6080038b005424800c25626c006c46e204003e091d371000010800a08011a1004f8c808c10f90400124976e00072080050b00700c80720521a8058c0804a8900084080062841fc04dc,
  0x92cca4004cce36ac001e08037f3009c608038080283104b610822c027fd80144083862f0000908206c3022c00100804b0700809480060800907018468801208007450e45048006080582b000b58802005d868002a0802987004f6c80c034344403160800ddb005fe8805408000f10652808014081278b0001d8800608004cd080e54803c08f2eeb00001c804608000ef033b88801808182b100010880060805707009ec480086fb17c00420465b8004608cf7c0284140c2400060808065000fb8803c08006850a7ae080648c27e8005c083070d0000a0838208061c7013df4800c0800f4703573c802c0b3b94008a08013df004b3880120c81a4001652ebe8005001caa8001c080036d0964b080a4024c8803600800a8515f728800408bdcaf000060801221bb8c000c080b9dd00033c800c54632400240800301258744800e08024d7000638801007456800320a24db500001480be,
  0x35694006c81cb940044085f7cd00004c801e08001cf24e09880544563d00058083140f0005a080264530f4000c83930c005201d1d80012151a94001408015cd0049ac800a08016cf030f4880320807e9100161c80960b475800660803991009c74817e08004cf4f06e0815c06607802360803f3b00b744845a4c282800208914d800120511c400245ae87c002e1a6dc0006c065c28002608003291b920c8016080275309a8f080061fa2140024081afe300054c8032021b48000611f8b4005e8e2a50009208009a3066f1c81f80bbc0400403e0f7c001401c30c00285ee3b4002a08005816e7030800c080136d2dcb58800c0806697009ae08038084e0350002308028468de0006806bcf0011e080006508000a31ec42d01220c9b300036080a1c5009dfc8114517da4025008000652c9274800812e1ac000c,
  0x869f8000a01c71c00060802c57045978803c721680000e08001eb0800293016ba500240cddbc002a081d945001a188054814ee0002208000e365c7fc800e08594df00004080760dd52c004e0801f750007c881fe0801f9d07dcc480d22eda1800380802dd302b348806a08200b300047480ae19a7d800500a0558007821d16803941a34c000900be860006008000b301cb6080180323d00032080006108000a3b09d6500060c4cc00012081f2df00055c801e08003d1003d6080de080970f0002bc800a060bd00008082c23f000080801eca471c004c27e52c00082f102c002ed3f74000ba08076b5002d9c8044019dbc03fc0610dc0012796d78001e08112550010cc80400801b230013448024080042d084ef4802a0b5ad001fe0801acf12360c80e47780bc01980ffe9400200812ee700187480840e95e4004e080017f1709088052,
  0x8003a10128588006084a7010002ac808a087ee030000a8800608074ab0002648020081a2bd0001cc805e3afaa000ea08283df000144810808d5c40020097fac043608010870d75b0822805dcc0009008000ef0800167028da100200e5a6000180807243010b50808a080867d00cf4c802a4351b8002e29a1bc005008187ed0001cc80f010000e5055c1c801c08000110800397446515004a08c7cb10000208048080025783f6b0800418217800ba08001c101b75c805411346c005008037d5002564802402f9bc000608008bd13ad58801c73aac0002c0bd8d8001208026c300751c8034019d4c001a080185503708880ca080248500b7fc802614b628002a8277c4001c080009708000b504395d002c63230c01140800ae7027cd480c4958d7c00fe0800a97003c68860608002dd04d47c805408003715519a480b4080821500244c8064080015b010044800602b1880030097bd800660d73340002,
  0x714e88002408001cd080044902145100380800e9500fe8080060805f0900503c803c0801da50136dc8034082055500126c802a08ae82d0000c08018214890007208010210d11e48012085d53f000168801e4fa22c005008005cb5b94ec81f225d2d8008ebc56ec004e08175130018308006084c3bb00009c8006080892301114881920813f0d0006e4805a08013370bc5e0800c0800161011e3880440a2400001c08001ebb1b2c8800201e674004e060d88001c080137b3d2a50805c0808ee7000208800a08042cb02126480cc0888dd5000024807e080401b00087080a40751b800280800f0b004d888120080007109dc0883bc49024001380801ad703ceb080a2080673f00f5fc8058080353b001dc4800c1d1fe4007e034ba8001a4d6e24007202f33000360800925001a248088c23afc008408003fb01af0480482a302400ec08a5d3d0000448016087fa8700007880680800a81001808803c1c0b700004,
  0x8000ad08000c1019d350018c48504002c08561950001348052027ba0000e082dfbf0000a480100800097154f14802a080044f7186b080146e39d800ac15add0034867104000265551e4005208001b7064170803608027370b67cc805064679c008208505150000c08056080bea900014c804e27d388004cc56ee0001813c8f0001ebdf8c400f8080003505747c822608061c90019c882780814863000148800a01f8fc00020d76b000460251dc001a08001151d4890801c61ffc8006e3aa654002208281b70000d8807a0208f4017208016150075c081586425f0002802064000ba08db37300002480320b6618002e08000fb01881c80120800823002fb8801427eb4000040808951000738804208005815f50ec80420801ad513d7f0801a38d9ac0064080063d00416480c80dbb1402522c4100022e0801d7d01627c811a6ac7b0001c,
  0x85c7b400524fa9a0000608078dd0039e480660a852800060804f0900456c809608004c7027f9083720800ae702dec481ac02d38c0334bd9b3400360800059033000808008000e9018100809a0800029080085906cf5500120802fdb035a18801a1eb354002808004a3054834801e0cdf38003808003b30063c88004080097730e5b0801a080438d014084802417438c00162dda28002608010a5133e04803c026e6c004608825cb00007880320ab7ac00d608011ab011a7880260819acf000364800618a9f000060df6f400a808033f10011cc82a408018071a72ac84a6080057711e060807e2bdf14000a05ffd0009c08051a1001068803c2016600014080008907b368804601b51c002cd97f8c00120802443003d30800a081d2850000cc801e6b5920001a08071e10055c4809c13f65400a608003fd21b808800c08002dd01ab50806c0802605001ba8801808012cd163ab8807e,
  0x80032bb8b534802a08001b1080024b01671100300800355024c90800c08009ad20b90880360bcd9c0012081ff0d0000d88032089d5c0012081892900046080a80801b910101b0805ad9802c0088030e7c00c80801fb502aa3c8186053410001c14ce9800bc080010108003a902684101c6080006b0e4e6480f00d8d5c0036080c9370004c8802a080dbad005604800c080084100bc04810a08004b10096b8803c0801e6d0130908060080577d000dd0829408058b500063880240805f3b0044c080ccbdd2980004221520003c02d678001404ca00002e1c57740054080c75700249c801808006cd04917c804e026250006e0801b650a96b4801c08387b30000e481be080204700526080420800241023d5c8052035928002602bda401fe08006bb091ff0807c01ac5800380800593007a088028564348001e01da9c002a0804a8f03eda8809808003e5003d88806c080016108001af023c2100e488e118002a,
  0xad504000a08000c5d7ac4880200ac4b9300000880ae19163c004809d74cf000014808a09555800c00800281274688806c03851006304b2a50010208047fb00097480760fa1a0002a27009c004e094d70005a713514000c08000e502466c800e0802b1300df588022134394000c08001fd07c4348048c9b5d40084bd393c0090080024b08002b3012a8d000e1463a80028080738d006858800608017f307563c800683277000140800067080ca8c0a045d8a800320800101080013901c8d5000a4865d0001207653c003013437c00800391e4011208005c9005ad880061794b40020083ea8b00017c8040087c13f0000cc80324f71b8001c0803173001440809c08003e508ff58803c080025f08002f9008c110020080beb5000f50805208066d1000a5c80980804eaf00f92c83e208014cb00b44880380519e800dc0804a5d0419d0805a08500bf0002048038080c665006be48274,
  0x2f4740012080017b08001bb03ecd900121252e400424053e00018080325904f310808208011d700464480324e77d8050e08001070174cc80f00802f51053d3c8174ae15e4000801b00400280b86ec001417aadc007e0800a1f002d20805a2d7c34001608070c70016808020080004708554080660800107080050300ebc5001807c2940004094692f000024808a06bb98000c081c14d00015080120461f400860803d1f012ee080300cbd800070080018d00c5a081a408001bb07dbc8860e080248500affc803a25c2a801200809ce3000258801e08001917a790c80300a7f4c00320801cf300b8b88022bd552c002608004a3005cf8801cb5104000721b57cc00621e1108003613d4340006080010d080038f00dde1003c2b3e2800660812c25001f64801208014bd006838807c080264b0060c08008085ef63000110802e19a6c40042092f99b000030803c39e2c8009e,
  0xc63540020084ff4b00007c812c08882ad00002c80582a5e2c0116083c2fb0000888084080109d005aa0809a08005fb16f71c80720f87a80036080562f01469480960800b5d19ed50836e0800fad05f56480780800727006ff4825220a340000408000c708003f5031ab9003c0816b7d0000c08042c3e064004208002a5034a58807a080091d005e84805a084273d0000b080940811069000168802a08012bf00267c8006080113900649880322e468c000608010c900459880100803c35058638800e080015b2d9c8c800a126d6800120962dc06900b5b840038a931b4000a0800fb53e9d00801e08000e503246c807808009ad055d6483300804453000edc80086213f4000c7845ac000a080060717e3f8802c0800281d7312080060800c61001c04803608007b505a42880161c3d4c000e0272600072457ae4003608006cd0196d0803008003550169908022080119b006c24803c080010108001a5039b05000e08015f7001a088036,
  0x634f20005a0800a5700c77480320827f4d0001188066080cb3b00052c8046080008b08001fd1c8931003215f7cc00301a854c00367e064000d0082e8070007e08020099bb450000208028080040f1a30708050080092b003370808a01d2fc001e08007790036e080520803f0b000aec804a083a0c3000508803c21b1b000e20a0004d00000c843e080060d007cb0802c0f8518002ea43814003e080d513001300803cd135d8001208036bb02d974806608017c9048e78804c080013963b700802a080102b3eb764804a1408580006080ac0900599c800c081482b00010c80120800a8b00fb90802a08003ad010744802a066638000407e1e0041608004e10267748058080035f20ef44800809f1add000014808410d804000a080002f080007f059f2900e62b8254004201a0c8002e06d2fc000e334bb00018522ca0007e07f9ac005208005c9086880800e2700bc003a074df0008a,
  0x8107ef00053880122ecb4c00ea088360b0000d08040050130000c08013df012b888036040c8c002c1172d4000c61d88403700800167080033d00e485008409626402f4080b7050003e481c808006f101b204803686de1000060800bf50060e4801e080007108000fbd5016900081a0498002e049044006e855b00000608142870001848078093fa400304fbb2400120800c9d0c3280802a472a24006c0800a495010f4802a0800481003e00806001ffc000280801271154e30802a09a344002a080538703286880080800e350819e8800a085617d00003c80180aa36b900000c804a0802abb0066a080420805bb1000cc4804e0802669085f40803cad4d58001265ba6c00f00809eb300062c8018117c5c009a9b05e00002967f94005408ac0db00005c807c08011d10018e4832608008332fad90822608c7fc0132080b92f003fc0805a0863c7f00003c806cd7fa0c002a,
  0x91d10002022b0b0001e081b5c003a08000830c2b20805a02256c00c6080010f02ec20826607b94c02340ae35c00160807807000780804e02b44c0078028be4005661bbf8008a080075500d36481c85d062c0004080017b030c24803001de5c00181bc924000878866c0052951498004208003fb046dac80900952e9700000c801a0801a3f03a480833c08003f100f6c8800a0802cdb01173c801a080016708001eb0205c1001008010bb028320802c0c0e4800be0800b9b00216c807267747800f606080401020801ec508b18883a40b44f000420204a4002a18ad78002e01b8c40014a27034006408007b500303c801a566c780072150f3400ca0800577b20b60803c0800b9900d09880fc0801b6b026310824e0807db70009ac804e2438f800040804e1d0050d08014089909100009880280801a2311149880bc06fec0003c,
  0x831445000078800e04297c00be02fa60006e08025cd0021f4812a08001150800737015151008408003cb01864881aa0801d35016c7481c40802ccb08c65c819012a4c4020a08005ab157c0881865512ec0030064734001a08005f300479880520801b83007134800c080028101f9748014080051500a714800a34bf00002008003b90043c080360a6ef400163856f8004e331854002c0c7af11000004807e0226580034082407300087080260cd7479000004806608cefff000028801c08001f305bc80821e081a97500033480ac08000891668848056080f8e70003408078080052f003cb080ba0801609000e5c81621081a8001808140090014a8808a0870ad100008c821408000a326087480800802f05021124803a292788000208118b50020e4805e0d0ff8002c0801471001460804208008270623d4808801b684002c169eec001c08578ab00027c802a1143a8014608164ad0004c480820800ceb0717788084,
  0x8002ab2e49248022080303b0012188006080146f027dbc804e0800b9b002550805c073bb8029408000650dc690811209cf98d00000c814608033d301b58081180800f4f003b10800e0816f7f00016c802e08036310008e8801e5002bc00a80f45e40042080c133001368814008003fb08ebf880540802a130857e0805a08003476434fc80060801367003e60809009f340000408003770ad568804e080136900f7bc801e080002b080010d456961015e03d43c003a0827b290006f0803e29ded401720951f002780801877034960802808004cf2ead30801209d74c006808012b30e3b9480a0476ff40008080201d045dac8012bc270800582e5a38006601ef3c00261a94a0000a080089b1aa7148018044f64037a080692f0002488268270af800060804a030007148012658d880026a3a3a400300800f5318106c8084080d74d00026c800a038d600008080098f732650801e0f9a34008e,
  0x383a0003e29c4bc00f40800ddb007adc824c080118315696c8044080c5a700060480720809ef5000218805463ee9000467a6ff4000215bbc0007008000c703d3e0807a08022b7000e8c8054295fc400dc042da4012c065064002c080006d08879c802a0b4338007e08003fb003994801e084935500005080e4080032b012c388018090878001c08019fd001860808a08850a900006c808457e25c041a08012df03edf0809008001eb00eaf080928808ec0028031f7400d40cafd77000004802a0802e07001ac08006067a5c000c080327706500c8012ac2448002287b5d4001409e27c001c087ca7d000084802a080e93b00048080080802e6f01cf10800c022e880018242b78006004d228005a08008694549fc819e0a37f801b40800dbd07467080263bf05c002a9d38d000040800329004788800c0826dd70000f080a808000a303bd008002,
  0x62121001820800ec30a639c80340806a7501c44c82b80806d250014f4804a021fe0000ad64ff400480824a250008c4801808038ff025b6c80140800c0b5d2e048046036d38007808017f5005b3880420804c1503d6ec803c080246b04f974803c536e44004408002cf02462c8012080cd5b0001b880180845b1d000248802408020a10d1470803a080319101d25c8128080f4ed0008a4805e08004193652b0801408024df0083a881cc08001b100873080de080002b080021d616f5d000e085925100006880ba1e779c00cc185c8c001208006170c4498811409a760004c382b7800f008008273b7be88158080046303a14880220801ca30023f4801a081833b00068080241eeff8001c048c00001e059ba400080806da50008d48016088de8007a91d50400240831e410008fc8136080be27009ba0825808009c70f3cf0802608018d1008b3c804209026000187fa75000220803d33001a4c8002c4fca80004,
  0x8001cf01de20802c082ed2f0000e880226922bc00380620ec00460248e8002630070400120f5ed8001c08b6e0000e080c4d30002fc801e03fd88000c080025f01fab0800429c1a8001a0800e21030fdc80a80932b0900002c801208021490e0600801e029e3c00deb5c71802b8080025954c9b8849202837c00aeb5d90800584ec618003c351510002a080648d0013d4804e080008908000c712de01002cb9be88001c08d1b0005c20c2e8000a080043f008d9c802608000fb0e3bd8804657ec94004208000c11b991880b40801a7b0010208032080092b4d4614801063986400320585c800580802531006b28805c01c9f00022080078d002d6c800c07308c002a083c079000120806008001a508022080541720080012080a745008d548018c56784000649fae8000e081dc0b00064c80780800fad0381a48436080045d036a208048,
  0x800779057858800608001b71ea6d4808c04ae4c017ab1a48000fc08075d1019748805a0c9db4004012f7bc00020800c251b9130801c08fd03f0000188036082e73500009c800c051bac01f8080072731718482120814c2d0003808052a0376402de035f60003a410f34003e52b0b0013622be7c0018923f04001e0800a3d04447880201b5af80034080040f132c908032243ea4009408004ff006dec803e14ba7800786bf04800280801ac900b988802a4f9fbc007208015493195308050080021d0de73080ba04c804000a08005c9033828809e036df40028067f14001a0803b11006728831002bf380138100000db05d5884500816bd3001a58802a0800b5d097a04803c081f49f00021c800e02bfd0001217920c015a0800f1702c238800c0da340002c0802e970032a88010548b980032a96654002a08022bd0046108058,
  0x800abd21375883c40818841000090802a1eb9f4000e08086c5000ac080c44bd398021c0800ed500b88082940801f8506643880382860b80016080007105e0d4801208f868004e0346140006080015b0800329015c91005010f5d00006a4ad1c001e08006110070a8802808194c3000618801416a03000720b9204000608010733444a0802a080084101ddf4803c09656c011a5412a0015a8c82b4027608008592cb50080261aebac005e08857dd0000d8803e08010912705bc808208032770011888008153f08005a08013670115cc80120800e7101e9b0807c08001e75a79c880f8088c04500003882640d6120005e08066b500069c8054cfafd4002a021108001a08086090010cc80300800a931087ac804c04c6a4000808051e3011cfc80160651c000360802bbd00e244803c08044c902c3dc80200bbf6c0316080e80f0002d080260801e170b05dc80240cd1ec0022,
  0x5443801040809221001120802e0808357009dd4806c0802333000f84800208012790215c880300aa278016808304804ceb3aee4010205def801980268580052be21d4001808004c700f9b480120800a8503c1b0805c080085f0038c880126815ec000a0815fe90006c08024080016102dc1880840823c570000f0805a0859c6900003c800c09f2dc002408001b703387c809c080005305421c801e0bbcf8002c080d033000fb080480800059080011b072381000a04ea5c002c080161307003480d22ec0d000f008122ab0000d084066956640014080751f00172c806402feec003808000e3010bbc80163efe0800420805003001434801e0ffd6800020800049080010705b16d00f4080115f001a4c812008000e90337ec807a5dbb8800180d0c5800880800d01080a18806008001cd0a7f58803c0800aab1aaae08002080064900b17c80060801843001c10800c08009850018888070080158308749880b0,
  0x88271c0006080004314ccc0800a08001df023d5480020804283000c0881080253b80036080d4dd002284803c23824400060800ab5024e18801c080153d001a70800610c8b400c2119e600070084af4b000180809c08000d30c631880540800815021360801208019fd02cf1c803c057dd40006993d68000208013c326b18c805208041ef00051080b004525000c00870e29000050814a0800bb700ed1c803c080102100143c81b6507e98024a54420c009e080198100776880163f381c001a04b988001c08024fb010e90802a20324400620ab413b000008801677577c006c0800047049a9481b0100000d481df480129ccdb001320800f0b049adc80440800ce508cfa4804608013490136688056080044508004eb00351500340bd36c00da0ca9f000e80807d77000d20801440134800900801993000d788010080064d0ba79880fe7f2d5400420c5af80078637b5800d0,
  0x80c17b0002e0801c08000b31c94b88032084ed7b0002e4803405f73c00300262140032035bd8029245e8d400204c552c003008044bd00e20c80a608009f70606d880561e995c00d2080048b008818801e02614c003a066a68006608000c108000d335ab4d005c423064011e0a12f80014098c28f000020806090662000040807ba9007ae8801a080055d0cccec801008097f7002e2c802a0806ca9002070801e080062f05739c844403a8b400d208016cf204e8880267cdedc0024044014003c0ec2cc00e2080438b010458824c08003df00a62080a86e2cb0004a08004cd1a077c807808005110039a4807c1011cc0056086f511000038801c0803a2701a7f080260803847004eac80a218c560003a08009236b8974800e0800265008090802403cc58001e084eab50000dc802808040db001554807a09da1df00000881c20c77b401a2080137b0b2200821c128388003e,
  0x860fc00e450557400580803cdd001d4c80369a10e8000e024eec00040800f292402c4801a08002514d7710805e0801bc5129d5c803c08008ef0044dc805a35bab8000608041330005ac802c98307400160879e1d00010880b0080233300f5c880040800cf1059cd08012d8cd5c000208060530151488004080038f3888c0802008235c7000c80800421592800720829773000774807e195828008a3e77d4002a08001d33d6a7082b8961a4002880859b6d0001508222080004f080007109d11d0036100003b04530080aa0803bd7000bec80060800b47007ba0809008f1800018081be7b001550805808000ad2f21a0800203a3e400101ecbdc000e080003d05f1a08006067e7c000c045b3c00184e5efc0022080049d01ca2880200800ef9002828801284c49c007008014b10084e4802ca41874004e080029301691081360801ad500474c8098665af4040e121e38003c,
  0x50da800844c20f0008008005cf01e0d0802e080563f008a548024165114005a080490301801880f6af8cb4044608688870000e08006da13440016085d6ef0000a8804408008f902152080f43661980092081188d00017c80a20805209004250824008001fda967b0800a0806d2b0002dc804a0f6238000a08131150001ec804e08003f500dae8804e128bec0002080007f080015b092d39000c0800593562940801c535458000e3cd864003a08008bd7d4af8803c315000008c082e453000088807e1706140034080006509702c8104080011b01870480ae08011d71b956080282165d000180ca4a000c808006b92bfff080fa0872fdf000024801a084d695000038801208b2c310000a48052080172301fb60801e0801a89003f3c8044cbd1cc000a08000ad018cd8806e080d939004afc808208062db0004988044caec20009a8f07fc003008018c100983482249ba334044a08148ff0011908132,
  0x2605580048091ca800580800c070110b8805c3fec60018603b114013e080127105696880602f5cb8003c0800577005860805841d030000c2ea0280054080009d08001f70215d1000208002f93e623c80d0080e8750050c4801a084ebff000038804c01e78000123ef58c0032079688002a080ac4f0007e4800a08038570013b0803e2e04a40070080152502468481200858f810000548290297c1c047408070ed00997c81ce09a790003608060bb00728c807c0804e9b0002f48018193bfc001208009895232a8801412af7000780800025080028707dc8100123d423c000c0f2c24003608028df04a55880280804483051048803608009f705cb2c8048081e3b5000a8c80720800acf034de8801e0830b4d0002ac807812c684007801c8fc00380800e8f00e434810608000bf08d030800606cfb4004265cb80004e1595ac002008006d961a944801008024430050dc8066,
  0x141c18004a0801d6904317480c0080083f1a0b1c803008100b500136c81ec0801b37000dac810e088b0190000a08102059f8401060800b11052ad0805011431001ea0874afb0000b4807a080096b002498801617a2ac00900ea534000e08007cd76b340806a08123df00054c80cc2080a40032080025f00a3f0819008004ff03663080486f114000440800905009d488028080e3c9001c68801e100003b18f0fc802a207618002c0803401026180800a0800355135bc480660800139015ea0810e080052700300c80f22e7e60003005dd4001da080cf6d00013480ba1acdb801980808717000688802802719800021ae8ac000408007eb0193a48018436404006e0813589001d80801606fe640036080fb4d003df880307eb9e8011418c4e00092080028102f0a4806010dc5400b813cd640348080096b12063c81020f6a38003014a43800020805bf100046c807e,
  0x8029d7028e74800a08001c9447a50804e0a3cbc009c080130d00624c80ce080095f056360812008054c5000560800408028f70b4a0880300800377016ff880180800443005478803c0800fe90c4fb08018081ebf5000720807208043e700063c803c57ef1c002a081316f002f708024223e18001208003a90052a4801a080b39b0064308028080187f027180803623fc340032053810003608004cf0336a4818408065a5000fb4820c03a21c0094346f74001e3c1140000202d8a4003c08000c7080041b0247dd00585fd90c005a08002950179a0865408001a5080025705a40900080800529007238801803cc8800240832f3b000410801201bbbc000a080031d5df1f8801e08177d3001e24800e08030a304c7e0801008008a5012600800c032e380014136b4000280ec31000ea4d634c0038045cf40022080025900da58801a08258d90000dc8078083260500076c801e0801079012a4880360801139002fb4800a,
  0x7308e400420800dc90c69488006228bac00360801cb7004050801e08002090072e480540801ff303809480e05b5e2400420813f0d002ca880f40807091003420800c0866e2f0000d8801808042070010388078082c419000c1880862de10400fa89d40801dc080002b08000892e7271000c01ecf800300485480054080244d000970801008191ff001f50801e080586d0009cc80540801d23001344809608034ff000f60801ad4221c001e0819c450018d0800408c256100001881464fbb44019208004690d8bf880040842b770003908024532758000c12951000380346a000160412440050623be40078088ca2900008c801c52643400b47e1974007808003ad00b9ac803608001a314848881e20801a6b0a1104800629ba08007808a932d0000288174080003522fd0080a808d950021608006650b9914802e5c2d58001202ee6c0042080084110fc808062080051b387fc4824c,
  0x494d34002a08034d300074080400800067047dc08002065144007c97cc2c0072663ba003600813c7b001f208368422050005e082ed0500006c801e18000079a8018801a0806bef001bd4804c1340ac00303c2574000608001c10a7e20802608005113d56048012150b30007808032f30067c0801e3e4af4001c4b2de400860809bcf00a0c0803c080ccd100743880060804f7b027b44803601d8f0000a31d5a40020083ea6100055c802827dbe4018605bda0000e38d71c00be0243a802900803e110048b880120c7214001208001cf0a8ca0808208000111362e48020626edc000a08001f3094c3880260802345014dd4803095358400de0bb4e00034080ece7005778806c04db20006e08005f30046dc80de08030cb00d91880c607284401fe080091d14500080a2c3a5ac001c080283d00657c80186cd224001858cd04003c,
  0x800199009438804e08093a7001824805c080059900628c8052088b0000900802dc507f0e081d608002690f8a6481600820cdb000ce483f61155d800440854931000100803a08034450446c4802c02bdb4006c080e92d000394800a0572b80002960254001e63c848002e0a062c00202483cc004205a1e8000c83eeb0003a08011ef044cc4807827a53c001803cc84003c08002b302f304803e081507f0001a88078175108000408013492d45908096087bdc0098060c5c06ba08008e91d6d808024cbbbb8004c71fb200072081574f000594803802494401540800269317244800e080103f0017088034080007108001510b8921001e08000c506930c80200800565097cdc802e0800bc301c8788024080107301d4008080080094301250080660800a99001b8c801c250f2c005a1a2c68001a080089f078944800a119700003c087e2800668dbd3c00d4,
  0x8017b914f74c801608007f702f4a8849a3b3b54003a0821a0f0003c080500800133128ae0805401b2a8002810d5f80014117280001cac1b98001a10f73c000a08000b501f5008056080006b029adc80ba01fea0018608093970021d4800c08005ad00adcc8006080913d008ef080521c8d74001e03dd10003c6302b80014d7681000a808001af00f620808e08015f700f3fc8068080a577005b3c803a070c8000140274d80078080275304f988825e080b50d00043c800402b314000608258a3000b88805a077e4400d808004b100f00c80121080f000060800e1d0081fc805a29643004f20807e9b004644800ed57a300106080134f26514c802c0800c89001e5c80600cd85c001c27bed4000208011a70eaa1080900800347010670801c0801e3d0164e8806c40fec000020801fd3002f3c801e0800f4d005f80803c0b3338017e07be34008a,
  0x212dc00180dd40c003808002f90238ac80400f74c400a8080019901d7b4802a26aa8000cc0a8738001406e2c000180816bcb00179080941ea938002008001910164c88030037c58003c080aa150005f080183aa56000d8080031d007fd0819e1c2c34005408006ad0259fc800a1455a800f008067510033a8805408055a9000cf081640803e1d001b3882b80812763003298821a0ef7fc007e028878003c20f25000a202108400549a67ac00080800b6f23e66c803a48666000121b45e400020804be50098a8804808002a100d628801008004071304288072141924002608004ff174c38803408027b30189f081b6080da5d00396c801408042dd00184c8046048d5000121809cc003808021a1003bb480220800043072af881bc08000a308000e98685c1010a0804c0f004e74801611c880001208033250008c4805a559de8001a08013490bb64c8030,
  0x1d0fbc032aa09a20000a22f32c002408002a100b964800208017a5047a80800c0d2ab8000a0800833020e1480242e6b84002a08002b31ebe0880560802573001c3c8004084feaf0001748012080066503be2080260c91ac002ec45c18004a17cbe4000a08000ef080028d011cd10002080064d02cd94800a050898004a08450c002e0802f29009c18803c08028db00267081440805149003e88806008045a3023898802609cc7c00a0030894012c080023969161481dc0800115080032904ed65007e0587f0001608012af00350480e42277fc001e047400000c08015c1012c18802a080003d045a8c80b434319400140890d3d00002c80ea080a3af0001f081ba0800ae500605480ae0869c370000608044242e18003c08350830003e08046261a44001a1b0c200078081dea50009508016100003b49113c80140806b870005b4802a0b36e1500000884c608004438f1ad48030080204d0077ac806c,
  0x800dbd6624a8800c080309100192080120977c4004408000e908001a3125945001c08027550058bc800208b2b8002203fe34004e881cb8001208016f90413ac8008c50bc400240801a3500253c801c08004bd530c048006083aa8003208002c50a0ebc803c0216a4004008071f501c7048024080064d89c07c80020cad500034121c0800260803bad00d82c800c080746b000644801203f700035408007f7019808815ca94a2001d8080158f00c690829ca67d6800dc080007103ed00800208299170001dc802e8974e000182349f000380802a7300380080720803209009e8c8028171534007a0800a7b0d38e8805802d918003006e3e8003c0d9530002c05afb8000409cc9000420802ba500423c800e105d30002e080615700081c80360695e8002004431800180801525002e28803a080364d000a74805008016c3004dd484e41af9c40104,
  0x1d1d400820c5a00002608006f701093c80040808bf7000bc4801a084a58000c081b90d0009a0802a25b43c005a0266f80040084e6430000a8801417c3300004581c88003c0817fd1000150801e08039eb001ecc80a20801e1300453080080888a004b03982c0001c08003cb0072d880fe9b326c00ee080355102aed08344080b903003968802a08079f300661c80d0087f0bb0000cc802408567730000848030533454004208035a1004ed8800c080017f00f69080080800c9d1af3e0800c8bf71800040708c0004a080084100b1d48010c62d9c001a0800cb301ad38803a08039af01943480240326dc0036080207d0f6ed08002080413b03fd0480180800cc7004334801005f064003208000b31b13b881900835a1f000348802c080002506e80080dcb4f28800448650400100080e1ef005940817608006498c87fc86820800be905b0b08018080091d22f7a080740801b4100d2b88040,
  0x804c2d01f154801c080d0330008348014080079d002d8c80ae08034ff07bd78809a08009c700720c806813502c0010a96fbc000c07821c002615007000040802da107d9b8807a09437b300001c8036028858000608f3107000034805e0830c310007e08084081e90d0007f8807a4999340114910f84018aa121e8023a0812f050014f483ae080007f08000ad0d495902220800611010b6c8002080009508001d31088f10010081b145000270807a01b3dc002808000e301692c8012081ad17000978801a0425440028080ba7f00b21480120f89a00002083e1c70000bc806a094818004a78b434001208040bd001210808a08012af107cb4805201c8a8004203b3dc001ad2566000240818239000938801803a648006c080c02f000170803c092ba8f0000388052068d3c001a080002f10fb80832e0807a27001d7c8428086d9e100003481364f82e8011c0802a55002650807608032d101dcf48020,
  0x8023c5002bb0800e0230440076080cad9004a88806c86b89000020802e3900053c8036064f4000460802a13001a9480d808009355783ac81b80802c690044d480bea84b4801ee082965f00007c819608010f1047e50819e01a72400ce08004b10e25688136080094f00c51c806e4127b0002a08000c108005f3019a45002e0800fb30dcbc08054080517900064880560800e0900727c80061b8ae0004608023dd000c0c801a080028107832080040818247000dc88072039eac001a13400000121b354400340800a610015fc805a21bf4000c21712bc0424893814002a1eb5e0050c080074598b558803405f520002c080046300513880041f86c0003c080ae2b0019f88014081449d0004a0802a085a7c700002c802e2b5390001222b9cc002c60a844002808002233becec800208000ad080016f03a0a1004c0800029056478802608009eb01b25480420714980010087b8710001688002,
  0x803a6703149c801c08004bd08006a10030850116080025f006b388046080391d0008f480d208024a10267a880ec080077900b4e0844208001d3080023b0405fd01b208000ef08002410230a9004686d3cc009808fa31f000014801e0801b650023008052099903f00000c800c03ca740062d7f6800042080059f0303ac8046b78010000e04612400a80801d8700358480520891f4900006080d408009f7030518807c080006b080007f0471c100541d68380050330b78002809ca533000018801e02a0fc00661c62600026082a44004c1a727c000e080259301d9e0805a08033a100077c801208008dd001bf8801c0800fef0762308072080016f3a494c86c2c89bd8013808005d5040a68801e08067450012a480223708180032122b94007008002c51c77e480c0080092f03b49c80060445c8001804849800080802e010205a880040800565366ae08006090ed9100003c804e837918006e080219700520c802e08005db06ec408018,
  0x3f7744007208086cf0001e880be08010bb00e16c8134080043f03fefc817e08c44800f64ab71c008614ac200076080b98900045c8060026e2c02d208011fb073910801c0acea8003e080006b08000fb0354bd00941b7c5c00720d1250010208002cf019e9c804e080139d002d308086080080501849c802a08006fb06d210801e7f064c00420800815009f10802a0302cc00280803023000ffc817a080044f3e9a18800208257db0010c480600eee040096080406d00c7588034080041b0265208216046cec02de0806791001138816c080045500daa08008718310004e0808ddf0002a480061531180010080175d000e888008101f9801320885ee300005c8064080125f313a4c80440801d711b517480060c1aa8004208001fd0152bc80184931d4006a08159010002108030362af0005a094927f00000c801e08029470cfa208042031b0c001801e4bc001e080033703a8f08032,
  0x8004bd10aab8808495539000580801ddb00c8a0807a08cbbdf000074809608001c92e2e00800a08001a502313c8080080018502e61c808e023e50000204979c0094ac0d1c006e0803b7b05ccf8852e08045ad0025248034082ce45000a8c8224a0e6c4004208094e7008b58805808002a1038cb8800601bcfc002408000a7080015b1b1135008008a2bc007608018d7065568804a17397400460801583000af8804a02719c008809addc001e0783a8006e0805dfd000d6480420800c6d1f75e8806608072c70009048028080fa6d0006e4805603e860003c2f094800240801e17145720805e03987c003cb1363c000631e420002408001c1277d8880121af5bc001a08000890800427086981000408046e50041e88150080babf001a888006080a09d0039e4800c166fec00240916d400020811629000b18804608005570075e4801205260800725c9064000802f29c00b4,
  0x78730014e7d60c4017c08b80af00001c826a6524180034080006b080033b101341001ea06494005408010f1020424801804cc4400660800359aca520804a01e074009a07f248000853e6e800046199800060100000508000a3a473c100800f3bc0005e08216b300117c805a080198100255081fa080b0470001b48028cb95d4001e0800f590c49b080a2080021d01818c80260801d5d0159408048068bf0008426cf08003009432cf000028801c0ab750003c0801f0d000f18800605d33c00740801613000b5481665e3e7800680800ec33537388594080158f0021208012080175d000de48010080b5df003984807408006850078648028080b52d000294801420b82c005e09ca80004205e0ec006602bef000140800a3d0037a88048041b880006646c84007c080577d0006fc800608245c300124880620800bfb00c934801008033a300090c80060804c7903cd988050,
  0x3f7c38032608004ff06f79c80041b534c000e080305b01fc28806c0800599c40130800a08992b10000b480260a65e5f000010805272bf640090080274d0010ec80500939140012041b5800420803c3500c64c8052084c8410001e0801213d0ac019e080100f001740836c088348f000048804808003df04288880260803b81024224802a0800445034198801e27b26c00360801f9900a99080880800151395d00800208840e50000c4801008229510013bc80020801aff001f188040a66d58004a053bac01780801d23167904833808055ed010a148016350e08000e8a4c3c00188a1534003408000bf02d12c800c47b62c0002c10168003c0800be9002330805e0801feb00603c80fe0810f5b000268801203f30400223325b0000608153af000d5c802012f29c012a0827f350004b08294081c975000168800204b2cc0066080eedf0053188040080052f010188801a053ac400ba,
  0x8009430037bc800e0808f150007e88016081181f002184802a543d68003c0801181004350803201c9540016080024b009540808a0800089080010d12045d00660803dc9006120800627081c004408030d100e0e48040082777b00020482900800eb90f39ac86306a732400d80d7c0c000a4f1358002a0800d8b0025bc802a08002a51abb60802a080bb2700174c801e080014b08006cd015331001a0800e75007c24805408ba28300001c8028246b7c00141e3d6c001c0457ec00840801d870f5a6c805a610c0800128a804c00060811de50002b8800c21ffc0008c080251900d95880581bbd48003e080042701852480308c08cc007e097a349000020802209d35c008421e9f4004a08017f51a17c0800601d524004608000a3080016703ff49008a8d76a4007e1e7218003005ad3800080852cf30001b880520d115400083d97bc007008015290c252c819a01aa2001b4,
  0x8549f000341d0538005c08087c5005e7081a2080016701737c82ac0f126c006e080067f0d895883c43328b001ec080038b040e48800e171364000604fe70003a0c40d400420802e0d0013c8800e05c89400360204b00012065b9400186baa9c001c08000ef08001c90212950012080043f080520803e52469c002e4a7768000c45fc90006e240c5c000a0800649018d8080f20800409080059300b225004c080008b0553ec807a0803121001310829208001a303570c811002743400960800da30ddc20806408000df776c5880482e7e98000c080064101ef90802608078dd0005bc8228080061100bef481aa0815695001cc080129eec1c004608007d30615f0800605b49400300801931004d0480c8080a1410005d4801e12dc28000a08001cf01aed4802a0802b4b004ad080380804ee9001180805476a618005808112a900139880320d8cdc006433e22c000c,
  0x80008b0800581052d65002ca345f4003c08000e906cc9481d208000e91746c080200804bf100a880828c39754802ae6f9974002208016ed019d88801808008e909016880180823513000f488020080146b192ec880120802a2f09280c800a0558f000440273580072d0c82c000608010e7009d58800409429000ba080007f053c64800e0803ca7008ce0804c080010f0470b880860805dc700067480280a4a7f500000c80060803347019e6080260804ed1004424804808001d30150f480400e703c0366080684b002bc8800e0806857004274801e080c133000ee0802a080215f001cfc858c0800517151ecc804408003f1084cbc8054463ce4001c0800061080012522ca05003e080101f0038b08046080637100e19c80327f77a000600d5fa00040080010f03b0a08030112380003608005db08f6948030055ac400140871581000164801e08a01000c0b38cf000121adc4c003c0f1bac00063033c8003c,
  0xfebb400400802b55006b648078080011b065a9c80185b5c6c025e0813d2f0001b0801e7f2d2c0006d888f8000e044e340040bd5f04001a08006b913859880181fce880060579b68002e86dd8c00c61504e000a4382178004608164f5000ad4809c08037d500144c80b0b39c240006078988000c08002bd0df19080962c55a401ae080050b428d7882760416c4000c128a0c0038040b8c001e01d6c8003408010b12f6c7080da080c8dd0014b48252080be270013488046080280d0021e48018a72c14001e08001a30142e0809836b050000c0824dc300014880e2080013702becc802a080007f080025903bc41002c75fc580058080a9eb0002b88002080090722ef2c800414f37c00022ed99800406cc798001405ed000090112ae000fa08000df1ca9dc804a1c0c1800a8083c47b0001b880dc080348105ebf0810e,
  0x7209bc0136080035502010082300806b930150208006080ece700188c8052080008b02355080180800e7d010d408036080124100401480020b7bb000dc08001cf5ad54881d6080c55f0001cc817e0800aed09fb7080aa3360c40048080036d0235fc804023b74c000647b68000561171dc00529739b000060807b4f000bac803208020a10007c0800c01e5c8004e0804ccd008e04816864e43c045a08e09800140801693009b20806c081a0a10002f88028b6c358003c0e4fc0001e080011912e9048032876fe000220805dad0015248050047d8c00040801eef000cb480180a7a5401040800dfd0037c480100891e4d00002480062e5e1000a408217df000ff8805408003fd170c2081b02cbe80006008005170044c080660366bc008e080085f00271880b09122d800123f509c0064080ded700221480241c1124001210602001141133280386,
  0x6dba00052080055d005094802a4047480014483bc0000a1e69240012025fc803aa09ceb1500001480180807f3900058480280801f0d018864801e09239a7000018800e0e8cb400160f825000140969115000028802832f4d80014080078d1a9b90803a080835100165c821cc38b4403bc080011b0e0e64801e09f05000d0803a3000500e69300024082d2a1000658805e595a7c0020080385300055c806c097388b00002c80460870f690001388006080033d00825c80661ce030004ac0a2140268080b86700146480140802363082ba480280800071080013311e98d00200801b9d0b0df4804e080015d0637b88012080029358648c80469ec14800482eff68002a12c894006c41d2dc00e60800011528500c0d2080c3ef009de48004080204d00186c800e08029690011d88042080681700cb14809407a5ec00c608015290f1e00804408164e90017d880c48c57100242,
  0x2321000b8080006508001f707020100e4082496b00016880184cfe1800080800295058558802e080336b00522c80504ad1dc019208002ab036a8880760814c5900150c80480800a7b12de3c8014080980b00d3548046a6e25803fe0b62ac01ba4decc8002c621ee000240801d3f057608803c082edff00022080064408f400780800aab008f5c80460809b17003d68804e5e9adc0090080694900cc54801a080667d000a48808806814800720804e2b000eac801e1147c8000208000d30a661c802a08062dd00076081c81a24b00172080095f03f6fc800208004690193488034d908c000960bff4c000608026c90016c880a408037df014a40804e030aac002282ffe000801954a001ccd4b51800b408005db1c9aa081c40800641034e588072054d84011a08020ff1039c0806c08110e30006c88028080146f0040c8800e080009d021ac48016048f90000608003cb080045d00c06d0032,
  0x78c5c00ae0801ec5003388812c083381100016081500b6a4001d208377b30001a480ea0ea3780120082d1fd00085880f00803f8b0195d880740415c000ac08020890009d8803608003b30109ec801e236ac00012080079f0d995c801a77e7d8007ea1da3c002408013930015f4802a182870008e0801ef710a58c801a08022bd0b1f80801c0217f8006808002b3005d88801208002f501bb0c80fa0800eb701c7a0825a1029d4006c080001d08000974949a500a0085ad1f00012c80a208000714d34f08296080153d09140c800608026dd0006688016019df400d201bf480008070f58004e080089f0081bc816c6101c4004208011390089408048080008984e13080080810f73000160806a028074010e080176301f29080920272a40036080079f100fa080467e0984001e080157f008aa88086349124002e0803d9705fbb081f40800bb9001c288004080004306a50080b60800a99147f448012,
  0x1f0f7c000408000670800095028a35001e3d9d580006080251300245480800fefa40040c7140c003e1339f0012a53d0fc01820800b89001bb880220800191080026501b44500740801613001b7480ca63553800180800593006768802408001b71c99e080d43949d8000c01c4e0002223c85c0086939cb000f0080115f20a9b081742a65d801c6909dd402ee0566a000240b14f8004208030d1006edc80120800c950035d0805a0f77ac001439d4b4006a0824ab1000180800833c0d0011a02fa7c00185cb184004c0886a730000e48198a643f4012001e7440002145d00007004c1a0000e70e2a40036c163b8000c080118d089680801201e3dc00124c67380012022a3c001e019ce8000c08023f30026c080700800e4b0415e0800808013ed00d070805a0878fc001608012df007c50812e,
  0x8002ab0077ec803a08006cd01c24880549a2330002a081ade3000e7c827e08021f500178083ea0841b3d0000d48046b7fea000366499140068080038f008e248006080a033005158808202bc4400542a8ea4002a08008510a73e880060804d41000a14802a080032b1ebf5880243a05f00086057af4003a24ced0004a02758c004001bd4400ae02fac000420ad33400183a590c00300806cc7001dc48026078ce00010320340000e0800745004d8480100a94a8d00000c80f8073e0401d81d285400a40802af10018f480340803775002364800c5e51bc0006086111700003080d20800823002c04803815747400c4080028d02781c84a00298e4005a0800e574e6580800699418400282d41dc00480806dc3003a74808a0810ca9001680803e04aa34000a0800493004530801a0801aa700d8348018080a81d0001ac8028082560100018c8080,
  0x2433801e0089928100002880580800509017d7880061b0eac00500bcb64002208043b5004458800c0c24c00020019a800028049ad000140800f291cd138800618859c002a08007c30022d880580806f530012a880060814cfb00144c8036080075506f7808038ac11d0004e1eed1400e20800905033570803811bb40000476d4d8002c080003508000f12e92a1003c0ae373f00000880d00323e80050919e9800663d2d4c019608005ad00f810837405e6b8005218fad4009c08dd74017a099670300001880c0080018d075af880141ac390001808061c70126e080825b7b14001a08eb315000028803608003b9005224803c04c22c0024080058f0049ac80be08245dd000b40810202b104001a28995800c60800191016b448082082c38006c080143b00d020801435eeb800a808000b30acf7880a20800101153664801c350d240020,
  0xbdfb5c006c23e354000c1daf7c003608005d5002d88800c088e5000123dd354000433bcf4003802fdc4001808611c30000c48244080649f00315c803cae7b0c006211b1600048097cdc7000010802a080e2af00014c8030082a540096080006b080058f02101102ce71e5e402ac080213501473c80365cc31000020800d3f2e6cc4801e08006490800773003bb100180809e170072a0801808058bd000970804c0800599012528802c0800c730df400801e53ede4006a0802b99034410801e0800c250649a4811c06641c00160810f07000690803c1009c800304eee38008605b654001015423c0014051ddc00284734cc00c8093e96100001c80280802a830bb9d48060080116f02b92c80380319fc001295f86000060857d150000948006037f78005808003fd00559880ce3a354c00a8080cad90012bc805a09f889300000881060815b4100039c81fa,
  0x8bff18007c080524500054080600801a8901830080140801de100b828805a080080f01045c801008085a900102c80dec93e280026080621700026c80de8e48400294080720700035883721800017203ca4802e08001333e8a28805a4ef08400fe08038dd01ea4881020ec59400060a36a8002e59025c001a0800d030516088040083ae970004f8803223df44006a08000431088d0801e080395b003534809602afa8002a0f5ebc0020080189b19dfcc803a0801c33002820801e5846940030080031304491c807801e56400300802e79005c64801a0c8840004603969c0038082bf6d0001cc8066155a58001c4e084000b4082dc1f000078801e0800ce31406f48048022a1c000c0808f3f001e8481aa0f5fa001740512b8024c08002ef25116081c208672070000b48018080001f20e7c4806e08015290d4230803c64ea28003a08016a900126c800c46365c0014,
  0xdac64005442b244003808008a5003994803a0cf2b8002008e007d00002880460b4654003e0801fa511b76081000800161010e60801e229464006e0c599800884a9b6800120803e630345b480061549f8000c656a30000c089c2d50000188012080184300fce4802020aba4002a1b772000b808003f500b370809c08015c5001ed88006080268f02c40c80783cea2401260800071080008929f191001abe01a400d608ab703000030804a0800c4139b1f480360501d000940a7aa8005a20000053a0d348246080012513efd8803c02b17004e26ff584002e31ee10005603223c00601dbdfc00180801ead000964802e0800acf0424c88026080011501783c80420838669000058803603e104000c08002690517ac80ca1323f000c0065790009e153bec00760800757cb9d78803e0819f850004f480120ad0980012080a29100c6448006,
  0xd69bc003e081cbc50000f880120bf06c009605b8580066041d1c00820ffc78000808011810107a8800a087ade30000fc800c08002390d56fc80061101c0005008001b10173e080301a854000060805b01009d3c811808005ad023c3482580f350401c80801645017ebc84e008003d1006a7480ae08037f1027228800205bfdc00120763000052087812b0000e4807e080089b00b5e080500821019000140800ca2cd28001229dc040028038964000208000a308001a5087a71003008014bd01c610800a08018c711e4dc800e080bc2300022080d2060e6c0004080153d001b54804208663a10002108008080333507c2a0805a0801bf70a8634806c08008530d6c54804801eeb400109164ac0078080655300075c803ec3e5d8014208046d3002b148320080078b1c2bbc843e08080db00fe08804833e3980004080055731d0a0803608005d10cd0bc802a02f760005c0800371026018803a,
  0xf4920005a0800f4d00137480360b0ac0006eab044c00464bc0d800540802a4f0057f0803c0900fd50000188018080004f08aac8808c08004097aab50805a0800805080084100289d027c02221403f6080230b05e2388028369918000c0812e77001e308036046344005a04db5001a00800f1702b490804c083593b000078800c08009f5002fa08006080013d23462480682c8c54000c09c5e0b00001c800a056358007e08005995cf724803e080051b3a1620804e979a8c00726a916000100800133080025104d1c10026063cdc009608020270118888024080002940b20080580892b2d000090800c08c499300001884aa07b954028a19d410002275717c01aa0801b7f005478800e01e1340016019dd0000e04687c00101fc07400680800097296c8c802a401d7000220800e573005c4800e0800509012dd0805e01e69c007a080003b38cf8080880800017080004361edb10066,
  0x8053ff027444829cb1e06c0274080083f54b1cc80aa080a56d0070a881ce08018f5154c3c810208054df0236688054259990000a080021d12566480e4080025f0b0eec806c04a664000c080052907664480126181e000324bdb4c005a080019100f2f8804e024e54005a0e5c78005208018c10016448020089dbc001c080009712c924802a068658000c149c100104070598001c0803cf10012f080e647882c01d8080010d09d26c80180800db7172344801408003730e221483c006f53c007e07186002ec080061f1132688008031948009003c0f80010080040701b1988012118554001a080fb2d000d608010b34480002a088e241000024802608002c50074e0801c10000492446f8801a0d94b400060802bf3045ad88078080374f03ab88809a080438d00564c80127df520001e0800b9308493c8006370368000208016690010f4800c0800ec303efd480ee,
  0x80022d02900c8658082135b00072c8018080b0bf00831c80080881a8700008c801e08004190d1c90801608007c9091d04803804f57c0016081a1e300043880300800851032598804a04c67c005208006ad01137080145752e8000a08060650012b4800e0802303011c9880c00897be500002880840801421007130801ca09e48000c08000c108000d316abe100660978af300000c800608385ab0001688062081dbf30000ec805e08003b3004fc8804e06abe4006208003fd2111d880640802fb3004da0805008009e37c9580818a01f26c076e1265d00006086943100003c80720802b9704dca080620c2f3c0028a9020c001a080115f18d5b8801808007610240f8801c08001b76e84d0800c0f268800260404fc0004080a98b00015c808c0800ab5003a64809c4c7e1c001259fcf00028d85640003e05c134000456b41c000e044c6000060804807005434801e0809d3d000248804208001a506c73c8004,
  0xb2b2a4000a0809d9f00322880260888f7b00004480400800fe904b9cc80265b49b000821127f4000e08002f90ba2f080820803383003b948008682db40078a172a400240de41c005208001fd5114408030080b91b0004e08050080009d08001c10d4841003c08009552e926880de5f0e24001613f2600042080236b06b424804a08010e70343e8804e02b304008a38da48000c08007cf015e0080b4080083336d37881f2036c140430080006b081b64814c0801b23000bfc801c083694000e08011c5001e98800425a460002008003d70800455009a61003001a14000220986940020268124002e0803e2903af208102510eac00c00918cf700003c8054084137d00033c80542a4674000607d70000307b1320001e08043ed052be4806202ba20004e08004e101ddec80f40a8fbb500000c81ce08007ed0085808014080204d003118801e090a34001807111401c8,
  0x57ae9c007e030fc00030893ee0003c0806b9f0033d8809c0800c6132bb908116b7d04c001e0806f8500fd58802a0800b110030ec809a1a724000600801645008880806c080143b0f0c188014080877f002c8080940805afb0008e8805ad5e18401d00800199012f0485460809145000f5880ba08021b31277bc80120800ec3001f60802208028bd0007ec808013accc0012081016b000868802801978800500a4fac9000008800408010033ecb8080d246740c001a3594280024080384700626080820800469004aac803216a818001801c508004608006df529764806e08b42cf00002080040803a67017478800c0207c00030080017f0766e080423b2a34003ca8c90c007ad98d70001cab7ed80036022e24002a0807e050159d88054b133f0005408a16810000a880429605c401682e776c0678081091b001e24802408009070cf0e4801e080016103cd208032,
  0x8020650087a08018a8c850005808000a7019ec0801407b26800060801c2b0a696c804013ca3400260800a8500bcc08058080317f008fd080240806475002028800e052e64001e08007b5013850802e0805e73002a84809204e890011a0802203001a5c83a808002e704b5d48046080009d024de08072080011b080043f023365005a08221e30006a8804e1ad20400a4095bf40004396ef400560325d002fe0ca224009e8137e8009a365124001201a5e0000c568de8004808002dd535158806c041b2000260800abd195e9c805a4449e0000a082d9190001a480145976bc005a089e7df00005081b0080c3a7000a3080d284db44022cc48f6c01ee712288005a08003131e165480943d550400121be208003c08002ab006780803808058df01f3d0803668f2ac007802c734008808002f900696c803008004812f6a9c8080378fac0004,
  0x800c410030a080960801ecb00712c81b408000e3080036d05c785001e8e7a900020048850003c08001d300f938801208029f303aa8c804c0801079046d94801a0891e80016292c74002a16f5d80054041700001a35ea3c00a0080365900600c83e40285b40008080170900155c807808a654d000094807e08014590044f883a005a048004e08007570058d4803608029c301b180800e2a66f4006402b02c000c02b50c0080062aec0018080035b080044f00763d0012080015da91d70802808ade000b618f7ac002a0587e00088080abdd0002d0802a02f5ec0024080052900f60c80b002482c005e0b3688000202939c002a080133700110080a60801b05002034815801b46c00d0022704003235ed00019c6bb7e8001e0800ae509c8ac800c57f80400320a1959b000010805a0800e5d001afc832e04620001ec080013d0252d88104,
  0xc33580024081a3d10005508022080597b012c6c801833b94c00029d0468008e080485b000714802603e3f0000404d5c800baa1d54c04b219745002fa08057b5000dcc80a8045e74005a2a94b8003a08004ff003354800c082b36f000084804808001af3804e4801eca8ae000b008041f9008c0080040acba8001a081e7f700157c806635a48800d003a9f8005012a408001c08000ad015a8080020801b91002c9c801c04578c00660c2f880018081ca80060080010f017fe881ca08000b30d08dc81c8641abc00100803f67003714804e0805e13026838800c052350003208022db02a2748016022200002608cab9100006480040637bc00560829c7b000500835a04933401d804437c01620352680026134edc0066305bc0001c7dd7080030198a98003e0cb7940184080074f00468c8002,
  0x69bff80142241b0c011a0805efd00999080260807e710001cc803cc487f4002804a9ac005a0be66804382dbfb800321800007080002f5f990d001e080038b1f1558800c2731a00028448a10004457cbc8003a08007b555034481620877b0008008006f1083d10800c691f7800a808001b7080034702bef9003468aa80002009b0c000427280440046080006b1941f0802a1ec1ec000c080624b0067148062080037700f700805a08011a52c023c801e886c7000160800a97002c1c804e8dd578001473a860004e0802e850004c4802808007130c0684812008765010000e481d6029ff8017e083d15700029480c0081077700168c841a080222b059ec880660800e350b1e4c800e0809cd70064908072149b84001e08656b1000070805a0507640034080027704625480cc082df4000208039cd0022d8805408326530000d0801c23bdb8001408006fb004490800c,
  0x16db7c0070081267f00027c80b4080440b005814807a0807b37006620802808015f7101310805404c5a8005008013910038a88046080309500135c80e008e1240012bd9ef8002a01dadc0016080019108003cb01486900ba08013070aa49c8002047c60006c119b580004083071b0000c0801a08003010075bc8016082b600024aaabe800185e70e80050152768010e04226c0340080b11d0011dc811c0295ac02be080006d03a3b8807008001bb0bab28801201971c000c080064d0066b480bc080fc79005f8c803c08034d3087f14804008006a12c2e0c80060803daf00096080324f5c0400160800a7f001a10800cc0e3580012080022d38ca3c805a03daa0007a080b6e1000574806408266f50000848060c5b9bc001808025d908ff04804a08016a9000b208162087e3b3000074801202cfd8000403f3f0001e08009fd003564802625db5800840cb12000cc,
  0x8010bb07232c803c274394002a2dacb8032861b078004401ee60002a080bf0b006094804c0840fc00a408241ed0002fc800a080041900e148800c0800d3d08d2408006080002b08001b106ad4d00440801795002354802e0800a49010650808008363230000b08016080380b00858c80603adf7c00547154640068080068504aaa480180f7514016e087163f00002080c003f52000a013362000780dc05004a0080ec5d0039708042485a44003c2ae64400040814323000174804e1a2170000c0393a802d86481580028105f78000c0817f9f000de0803808053f502fcb08070080215900129080020ea54400581f88040032080445302cfc8803a516c24003c080a8d7000474801e0804f630002d0805c0dc598002e2d5ae400180800493018cb4801a080065347bef880480801369001b5880366451ac029e080009d0275a084520806695003b7480f0,
  0x8011d1004fa48012080074f012e408012029ff4001408004eb003d54801e2a7df8000a080003b080007f0d69d5401e087550500007880fe0800b6fa1835482f2080021d00b148804a03d90400120423b0002a2a7bf400b203b35800320802719003b9c801e01ac9800460801c27009f9c807808001d32d873c80125d5808003e08002ef08005d500768500940800241087d2c80200804327000adc84c21bd2700042080413f0133ac8018080843b0002fc802a908d28003408005ad0163808024080125f0534d8805a2065a4000608007f72a07688024080038b3c8f70807808000bf5049c0809008370b50001208270c9e7c0005408055f3002bc88020acc6b8009408082fd008fd080260820cbd0003ac8028080acbd00030c8026044438002e1f461c009208005c905084881ea23321400da0801307008cc0826e08003a101de5c8014082d2e100044c802a080094900cb68801008132f70001388078338c28004a,
  0x80048b00391c80360800a31074200808203147c003604983000140800fb514b7c880520800f0b063dbc8002081eeff0002c0846208004cf47794c80be580f80000e96cf4c002e080024b36e89880420806bbd000834800c0436ec004e943b30003c0800a9916ef18800e550084005e08000f1337c80802a08002c5052fbc81b02ac42c000c080075100795c80380808d370010cc801c080121f0049bc804808004cdbe0a648008081784b0003bc8052080f535003318802644bbd400c0080074f62c83480820802069009d08812e096437d00001c837c0800161b1c38481340805c470030a48016084b7e7000210801a08002bd3bb334801808001d323c81c8022080c7ff0012d8803e080214100715c801e02c0b0010c0804dc90005e8808408010c929fc70802a21eb14001401db94002808004c7033c6c805a025dd00074026a5800b43f424000c00800061087140804841da10025808025ab000700808e,
  0x142968005a080064100ae248044022294001008002a11451dc80140802ff5000be480760800d8b0051a88024080040f08db10824ecddcec002208008db00a65080307c7c70001407ac3800840800ad91a88e080f0070340008eb43414014008576d700005c80e2080002b08c46083900805a17010ec0803c08222a70000d880323944bc001c15d59c000e08004253fdeb080360801d09100724804c0bee6c0006080001d08002091da601008408001cf17689880260607fc008e1b4530001203a7dc0026080008946d4a081801021a0004e0802f6f00eccc8066a6373800609ab59802f20c408c00661770a8000608006650058d48002080074501bdd8802e080264b01c29c803c0930f0900000c802008004d5022f9c80ae1d8c78003a0800e1d0083dc804208018e5042330809212941c002408022ed014564801808018f50037cc807e0368a8031e06535c0048,
  0x800b296ce61082d08364f00008080b495000500804e08dcee300001c800608006bb00ad188088080022d080048b006889004e049fec0006352c20001a08011d106971c803019f69401720b69e8000c08006830022b080b6aedd0c0016dafd4800448608f0000c1a81d80030080080f2e58188024026db0008208032290150b481d604c88000d204b28c00160800be139cab08036060894002c30cf44000a08005bf0030d8805c080002f080007f05ef610040519a2000180800eb9352e908048080050b01c3e080020b837f100000480526b04d8003c08003b300aa40804208143270034bc828208014b707a44880fc4e27c0015c01abc801e808026d5012f9880640803b21000a50800208002410109ac8052028548003808000ef013ee8800c142ac00030080337f015220808208001c90a3df4800e04354000a80800469080048b0087d10042377e1c000a08011d704c9988048,
  0x25aa800b2081a4e30004a480480538a400200ed40c0048080035b06625c809a0863eb3000210801808023f30031e08012089f63500003c8048080178d057024805a080e56d0071b8802a1490dc0006688b48000c0809241004a40801e08196390001ec8002080064d025f00807808007130041308594024ed800c6080017f60efb4806c05329c000601bfe8004005a378003201efac002e02c238001e02327400c608023c900abf0800c77e7b80032061a3c00407425b4005a0811813000e408006080b3cb0002648038494c9c01fc08011c30074ac807e08025f9000b108018080042d05f3a0800c08009553b152880500800af1005168801608037a3000ccc8056064250000a0659f4003c0800761010b84806e0847b31000188801e019d44006420222400420800cb30b8e608006080169f141a2c800c085a4a500015c805c080059f00b5648136080015d43291881d4,
  0x801aad044e08802a082aa1500054c804e2c9c28003c0af5000008c44450044e080012522ceb482dc0c723c00482277e4004a079d0800660800035080004711c2f5005a08080410074688048019da8002a1d425400300200840034091d940056c07e20005aa2aef4000a0804945000bb88026080099b1430cc802801e93c000e6716e00034091e27100001880540295b0007202bd6400322eed58006c080037101adb080b80811237001980808601f59400160a32780030080004f0cde48801a0f51bc006c08240bf00028c808ad0c118003a2a933c01860802f4104075881b80b558f100000880c00803775033ec881fe081ca3b0001f4801601e27000780800d3f00e1c0806008140db003780802a08001b78922548098025a8401680bca62100000480a60800f3100a1a0807208101f500018c803e08a1645000080801cc38da80080,
  0x803f8b00a21480120819f75001720802a1eb23c0006080062f386b00801e95bef4001e080f859002048807808004fd400c2880ae041cd4002a080092b100c28814a02cfa40012080d10002e246e340002b542d0000a024dec00d40800935004dcc80b2a7fc1000e6d1419c02a60ac448000658e6bc0018080025f02905c802e08006cd0b3a0080182684d000200805903000550800a08000c539d014801203e1a800ae11bb5401140b8e9c01a0080033700bdac80540804423004db483ae3f15b00070080224b099b708020080510b00aed080041de338000e796dcc003008076c30010048022080029508006a1005cb9009c08000e3080014b02a3f1005408016af0373f8809c143610004808072d700030080380d2e300018081485b001960807e081d933001b04802ac31f90006c030178004c348ae000449f51b8003408edc850000308024,
  0x6166f000a001dbb000240801d2301c30880140808a230009e08100080009731b960827037920000321983dc00241bb2dc00169a372803e0080673f0005f880240803a1f05ae608036308fbc000408011ab0f3d14801a0a4f6af000008815c386cc000580fa9b000140801bef0068d8801608000a3080012504869d003c0800f4f00147c80320811389000160819c08000e908000fb13ac5900420804061006414802c1176bc004e080016f00b33080160810ec5004b9c803808023c900bcfc809608351800760801da70028bc81aab25b5801a4141a200126080006d080015d026ff501c2080010f0107d08054a62978003c0335d00098375440001808035330385d08054114da8000c080014ba6b7f0807e080010f011a1c80166a8af80014628d80004e090ab6f0000148048042adc00a208007f70034f0801e57d75c003a08007ed007fe080260634ac00341c0b840014,
  0x80039708003b9004aed001c0800a85741f248248155b0c017403436c030a029d4800440800359057f808016080023906621c802a1b33000008080c3850002b08012033af4009a08261f70004088074082a90100073080d2082c8b50000dc800408006f7003aec803c0907dd300005480060800b5192ec80800c08aa59f000018807e080699700195c800e0a02cc3000010806a0a5984001a080d50d0001a8802408001f3dbc400803639b8fc001802a964000c08001df0136dc801e0802f4b00703083c408039ef02a7988074080060d00b36081cc08000c105eb7880200800209564c98807808007131409f882c272381c002a3048000008083e2490000d08040091650006e036d7c0012100002f13f5b0801208019b1001ec4807e0fae70001c08003f502c6888030094f980048061f6800082bf6d8003a03e87400360800ae503b298802004136800240af87000160875fa100008481fa,
  0x800dd30cdd98808e080e70d0011dc80440804135034ae480340803b11006c5480305fe2540044025934013604c0c80048080833f00061880da080061f0037ac805484b82401cc08021c1000714813808004a91ef264809008001b100ec64803e18fda800288d4de8002608047dd001454808808199f300068480a4080166d2bf01c802a58a570003a0800a9f223014811008001cf019514804e08017a5003e2080220801a2f070614803208006ad0099c8801c080041b8ad68080680818fd700137080c408010af186e8881d6080366d00871480fa08007c33ef32881d0080052700806880301990a800fa124e6c001e092118004e27de54003c08000c1080010d26666500b6169238008e080d68500311480440962b4004808000b311e35480c4080016706ffcc806808013572078fc8006100f4000340800151080032905f71900020844aef000074800a588fc0000822b6d0004c0804efb009e58805c080019100d160814a,
  0x8068b1006564801a0e69f000228f616c007285f038001408004c7c2b18080101000013be482080480801069001b30806e080017508001f3021aad006602d568019608002a100e0dc824e2b8be000182f4c100198080048106130080160aec0c001e08002dd0069a8800208014e7040b2c80b808036bb0013448048080017f00a10480840800241080029502e525005a0838cfb00010880da17e3dc0030080c38300467c805230af2000500801acf124580801e080146b009ac4803a080092f01b090800c1350d80030082e83b0004f8802005eee80048155ee8015c17cd70055e038d14018011a4fc001602ff58002c2fdd10008808000c1080010739dc81008c08003290064288064080018d08001b111ac610036098d6c0006080044907c5d8804e2f274c0006080024102598080b00d6e200016080004908004630320ad002a0800a390310208054081737d000108803613e83400120800f0701b7388050,
  0x11d9b000340b8ba80008057a58000c080545f019540801e080035501f244806c080077308b9fc805409295400100800397702ccc8026b76158001008029a702c568802c080033708008e9005ce10028080024b069150802a16f65c00300b26d403ce080127d00380082c808002f91ca730801a080518f00f62c8012088ef79000038803c080016f039b60801008019b5003d80800608006f11b399c802008052c9001424800c0ad72c008a080bb1f0029a8804812faa80064d4feb000c60803e2300257481e808b7c2b000014804839a85c0030086b62d00006480300800871018f3480280800833009a8c800c03b40c000c09ef94009c080310904c62c803212200800e810fba8004a083920900013c81680f71cc020208009eb341a3080f0080384703465080cc02db88003801d7c8001682a76c009e080368f0012a0804208020fb00370480ae03c0800022083fe410000cc809c,
  0x80158f000f80800c6285b805dc07df5002460800151079cf4801208140fb000a008028080015d123db0803608008bf0583ec802c25d45c0010aeb57400320817843002128803008009eb1c4798801608203450001bc80361f4c10005408041bf0041888006746a0c001808016b504a16c802a08000c50cfb888030080281b0158288044076b1000780f7b2000a223cce4014204183801c203fdec0014492124004602aae00024080003b08c028c08a1f90d4000c60651c001203706800660800493004e0c803e274a800012081a9ab0001cc80fc0220fc00b2080078b51720083660800551002cc4804404d66c000a080011502a22880982019f80034577500009e08020270008d4802aa65c50003a08002f508005db009c5500120811b0d000918809808000e90f6068801e4ed52c0090080356f07e5148028080266900069c8414a1fb5c0002,
  0x8007ed007fb4805a0a3aecb000008807c054b700036022d7c006208000fb08001010143c1000c08004690262488030085d680040080062f002cb880c20c7e26500000480220800c8300138080120803b450008ac806808009f50290e4808a08006fb074438801c08002ef07044086f60829c45000a2c81dc3cd6ac000a08c857500001880147375a0004808083ff00a190800a08001b70507e4806e08001070800185011121000c0802615011ae8803008000a7080010f03db5900520804cf3000594801a0801279023fb0801602592c009e076ca800ac6841b00012081c637000234807a55cb98001e08009590074cc800408b1f4003208049e7001ff0803a08000b36887ac8008175bc40046080b93b000f00801e0f9bdc005402fe5c00aa0801e2b085f8880060802abb0acb34802208b652d000018803204e77c0024080004f3ec074808a0e21380060081d03b0005a88046080044900c5048074080024b02b82c8064080259f000654809e,
  0x80003d080025920dbd101be082590f000f0482523a88f00034080001708000491b4b1900260806e9500266c8034a2339c00f602659800480803f5f0230e880120c17640012080a6250033f080184a274000203cc4000148080bd1d000cf0802008018d70171d08166080c4eb00492c805601a7280052047acc00141bdeec003408001336f3f84804802b0a400e00b52dc001e08001670122d8800c9a25e0009a79ee0401ca30b8e8031c08002410164a0802a128bbc001408001a500e09c805408086390014cc800608007eb2d7df08090082635f000070800a08001f301389c8050080429700cb2c806a082a1e7000348803008082070003a880fc2870d000e403c798019a02c93c005e3acae8001e0813f270006b4803008009e3073e24805a1cc488001e057e7c006819825c00c622b43002282f2fc000040b956800420854de50001d4808c,
  0x6803d003cc080023b08002b300a819010e080028108002ef018fe502b821f77400566710c0001e1dd424002404586c0040ad7054002c0814927002da4800608002650096e8801e040b0400a607b390000c080875b000978807a0800be90d8f5c80240433b40012aa9018001e085553b0002b4806a66b8980074080118d00136080a0080033d138c60800e080093512bcd4801808001c108001cf04fe05004603c378001a0804879001ba4803a08000e30c5ca08026658d4400d005f61c008c08000fb022bf483ba0ef6980042035ac4029a08015250013908030021670009c01ce38000a0ad7cc002a08051c1005af080486d6ce0009c080102105c68880140800c2f20b880809a082393b000084802a1256e8004e0804c7302a1a4806e07cb800078030790003417ac18001201ec0c005a0a2e100084964a58000e0d8ac4005e,
  0x80246b00369c80442b15340028c6704400240ffe34002c080060700c784806477f8d400060eb80000240800049285ca8800220860c00580800ce3002724800c1e2cdc00c64c78e0001408000d308003010b6d2900040bff100024082fdc10007f8807a01cacc00061652c800162e809c00500803aa5008b248040081180d0004a4806808001f7035fb48024080384b0030c4852e080312d009ad8819e082663f0004b4801c0800137080047f00fef5000608006cd08006d3002a4900660800133080035f039b35003c0800db7034cec808c1b637c017a08000710443c881da29f30c002a080089f0267d08028080071301560080060801a3f01c8cc807232e1100006100001f6ab0e48014059e8400180833bc0010080103d029f04801e0818d0001208038a7030aec802408079c9000ccc803c04943400420802e8503bad880020825f4006608001af08142880400816a5f0000a8804208057010043148042,
  0x800a933ba820803a0800d2101992c805008004a9514e1c8142023178005a080034700f6fc80540803bcb005f9480720809275000b58801e080078b00204c804404791400725b52e0000a080058f08005db005f3500cc07818c01d6080373f0005f8836a529ddc00800801eef08645c80044e1554010808039fb059c34803808001f369c6bc80280800e090202bc801a0800dff488b188034080008912b58080420800989065ea48002d2ce18001e10000fb00f80c8082212e38000e080055d18034c801004a93400980800137068dac801009b92db00000c800c0c3294007a0809d310020e08030081c40001ccc19c8000c1a9190002a1a4fcc0026210110008209ca2c00a41b75640114080ac6100076c804e080944b00094083a63c05ac0368053abc000a080101f0693908024567a9800180803a1f041778818e2591fc0012080044399d6588022080afbb0002c48024,
  0x52557000023a253c001e0800a9f003890805a905ca4000a372198006e080156702194480b408001b163202c816c34bedc002c076b940024090c29d00003480400a64940066080321d06dce0803008001b701d6408032080363100425c809a08094e7000468801208003ad377454807a08020ef036250802e0800679005ae4809808027af0008fc808a080134f1204f0823208003f10308f4800c041844004208085a9001ad08308080215b08a4a08004126b58003cd73b2000ba814c5c0276080010f0e8b0080b0084c2dd0000a0804e08041ab006b2c80480806745000c94802a080017500b6e0801e03e72c003a080358f000a508122db4a5c007008011390e95bc802a0801c13000c78807e080033508005d1005065000278f08800f008090c50006288028080c2110003a880560800107afcafc805a02558802700808c810016d8801ec8d694001c06d7f4006608166850001c880741c77e00060,
  0xada46c00340286d400120814ee5001e78807aac89340058080013978549c8012081f0a30001b080420801a5102780480080800d3d0b0c8c8042088a05f00005882e6080210d0068c480f2080035f1c83e880ba0450f4000c45ca0400580609fc00060413a00030469f80009c0804b07003d9880a4080470f0017008150a509a00138053750022608906dd00003c801223a4800006080694f000414801a0800529003ac080a809cbf001720800da3008004814c08205090000dc811808ad7d100003c81b2081e3530014e08036080f7cf001e94800a08021f10007e0800225b304003412ae3c00060210d80048431b38003208004c128150480340801a17000dec8032071158002a081ab550000bc80180803bd105d5bc802a180dd0001c27e14800840808f83000c30840a43f8bc0334029b2c001a083a8790000a0801801e7700004710148003c,
  0x8004c1046398801e0ad82c0044821344004c3311940056658600002a082ce8d0008e48052080343702cc28807e080025713c82480c8087982f0001048124081df8900152480420800b1155aa908042545bec001208000470fe568805002fab800c00805035007bf881da0803dc100338c81d81b9d74015e080285d00129880ac080a1c500d830804208008f5258b1c801e08048f700051080240800ef92725c880300d8348002409abc0002008000ad080014b04da8100120800e57002b7c801e092d53700002080a00813301000120802c080ba290068c88088628b48001802b0f800da6597bc00220352b0010e080a80500264c81bc08003ad0063b4815631c770004a0804f2502ba1480401e2424004a08011050101788010116448000e4df56400a2080e5a3000178801c02a270008c3a797800a802b1380396a87c7c000608016eb00155081de29aec40008,
  0x8b9897000044802208012af17b698802a08190510003848072071310007404d8780052080139d055c8c80b6bc45680042264634032208042190011108030080cb870069f08008080221b0108408070080044f2ae9a0803e057e24034822cc040102d9f2100016080138b06210c80b00800c6d0160848066282e18004e083587300072480480807f6300bdc4800a0800061128a18803c08000653465c080720801d71002a3c801a080049d2ec3188004080010d0800419013f2100300327c000120806ac9000ec480660801f51030f3080480d02c000da08052bb005f0c801e0800a8b0018d081320801e17000f34801002d684006e0801069059ef0800408003df113748807806cb580078037248003c02b5f0002405446800780c9be8000608017411fa874803e0814dc70000b0807815862000a05626e00020080010720a6e081981cffd000600800f59011db080282785e0000c,
  0x917deb000018801e0861b7900024c80060800137012f00801289508c0014c2aeb401240800af303c7a48030434b2c000c08037ab00815480500ca8ac003a054de000c808a75c70000b084303350d0003608128cf0000cc800c080076d0568ec8002080083f39404880061c1384005a08005fb0025188010cb1c780030099bc9b000018808a08001a31bc98480c03fd88400a20809e530056d0808a036b4c000c08118c90015848134c257ec002e08959ef000060802a080161b03008480e6063ec000b8080183701ccb0808a08035ef021594800208000c108000c59a352900903cec48001e58187c0052a6b37800140800d551b67f0801e0e4e44008abbf2400112080229d02d354805a53cf8801e0080026b71d61884040800af3025b20802a080cc9b001bec8060080051baea4a480544faa5c0078055024006408000ef7e80f4800c019cec00062a5e68000e,
  0x8019450166ac80c00832d3d0003ec8502080006703f0a88038080d811006e7880480c0488004e0800067080011b06e62d002208000c502026880620cfb6c004235b900000c35b718001e87aeec00120801d8900da6880160822a0500012c803e087117f00002080880804f3f0007b08032c6043c00160af8c0000e08005cfd89bec8144b7fa1c008235b9c8003c0801733093de0804208001f700968480ba08079730007088048081068b0000d88006080995300105c800c02d4ec003c080005944ef4480320804609007dc880641b1e30002c0816249000448803a0811851001c2c80f608002e70101e88002880004001808002ab00ff7c8004036c0c0212064e2800480824b39000668812608004d50094cc80e40804e1d00040481fc11fbd4003e01c72000b2517ee400aa0805a7f0197f8801241a034000a0801fbb00c390804208061c700324c8030080169301e504802a08004bd0035588018,
  0x803413011edc81660679200030045d800030040f20002408000c71332188122080b3f9009b5c8060080333500e95c800c04a6e4005295d52800ae0932dc00b00832ae90001348012080042774b1c8800a0819df90006e480c04582bc0018997efc002a0b09a0005c08013df0542d8806609a88c001c07c734006e08389dd000238801c080035b00d6b0800e08003cb50e03c80580801343002ff4805a4fdd30003e37fa44000a08002ab5adec0800e08039a7004964802e08004070800493011d49001e116b1402deb5133001b00800445046cd081124e3fe400aa083565700015880d00345d8012e0814ec70000f480c4080031d05867480020800e5722e710800cb3fd8800280800bb70076388074100003d137720801e02fe04002a055130001608002a501248c80060802047007698808a0f89340068771c2c006a035a60001e105ef4005c,
  0x38c2ec01460806317000a28807c080020b080028305d721002c080012508007eb00e439000a08002ef00fd8c801a339580002e0e3db4004408024fb0b39cc802e08067c10168c0800801fb10001c491f8800180805c75011da88018080074f0d3698802a080d2a7000294804408081190002548016080006b08001610e2b31000e03c89c002e08277cf0000788078027588001e080b791000d5c80080f61240070080164f02b9bc8032081909f000118807610000f1175ca48020023f8c005806b124000e08041350023e0805808001c108005650130b102d88a43c001f60205bc0176098ab8009cd3991000366f65d400f4ba7d6401faccc05800360ebf34001808078970032a480100803d970057548042081d479001b18801e37bbdc00128983f8004204203c0066753ca8003e0803d910004548066080bb9700a790801c080009508001f304a9b9002607fa44003c13a8e40504,
  0x80059300b3f880040800af100dd108038723520009008028d9009140818c0468c801da10105c00400800f290065ac8006030fa800f60479f4004ac4eea800280862e2d00010880845c0c10015207102400e808035410025bc80140d154c006c08009e307715c804202d8f80064080428300fd50801204650c02c60800e9b010ca08012070db40016080c56f001e9080fc080cc8b004d8880900801c3300181880960805cd1018864811c08121eb00317c80b2080034741c850806e75577402ec083cfa30004a4802c080024b006c1c804204ece000520210fc001408005570159dc805e08006490338e8806c0803f41029a00800242afb4001005049c004a08142430003c8803a04f26c0026080568f009538809011a0880088195f78005014f848006408001cf03c4b0800c073c3801341f9a5000a2080279b09febc80d211862805f2,
  0x889a8b00010080d246f0340030d1ce34003009a52a3000014808a0808e7f0078f88222116b54015008000c70f0eec80b40448040052080044f5ef0c8802408004c10d767080a20a90ec001e0ba9f0006206e33c005e08000e90800427056791006608270130006e480120803023000ea0804408004a90050c88054080150512e0f082e0039b700086351dc400a605773800120802531006c6c802016621400c00805135016414805a023680003c080ac930012088010080122300544880b0134ca8002225163400963f16f800b607b37c004814e41400fa0802429006d98813208005519edbf480de0263b8020a0a25c401e81b6ebc009408001c908001fd0093b5002404541400142172ac00366d3460001e5201cc005208032d10030c0805008001eb08001f30087a10004045a6800c20b9e03f000004819e2972f800ac080015d080016f0631810014,
  0x1cfc803660a0d9fd00000c80140ad7c4002408378bf00052c800408000c7022d64806e02223800281dfa78005a08030d108b6bc8060350e740020513b3c000a08908b10000f080360800737944bbc804421c964006008197c90005ec8096081eb0013208009f7003164804225a0a80034082c9db0000c080123e879400120793f8002a0a13c4008c08008a50e1fdc8048c571f4023807f404015c080026b214bcc8246080004f08ed288108098b7f500001882e808061c90004c880d874d228000806a5f8000c08000b308000b5039f7100180800445012fa080061635ac005a0806e81000da08004080098f1023d88002080016f080045500cced002a0af040008a08002590d172c80480b7e0e5000004801c1c60740096080006d18cd3880201c51e800240806553009ad0803c080035b00729880280800a7b0076c88002086a07f0000dc801e063da800360800c611e0674801e,
  0x156680001e17092c003002171c00ac09f9e3500000c824e08112390002508576595f0c0006080e3c9001d48802e080090500d914800e0801f910ae08080420800d1306d8a481143bbb040012081b4af0000b08010081178b003b70804208004a913e624800c08043c702a27c801256b53000080800f430172c08066081bc7700008c800408123bf0037d4803808023b10b7aac8030080003508001750d052d0016232ad000780800355807000803c4af44800440c0100017e108c5400302d867c00660801d530551b8808008072770038d8800a59b59c000e100013d031ca880060c02a2500000480f4069f24000608000bf013248801e08002cf3174fc808408024170142bc813a2f34d0002808032b7004c20800e07f5c403ac0829d230000e48162092c88000c0800425014c70801a020f44001e08006a3002260800a08001670800709011545001433dc5401680800551004484800c0808a85000524800a,
  0x8359ed000804810a080860f0030b080127901fc01d816590c02540ed724027aac032000a8046530000608008830140348032235520006a08007453528cc80320844207000178803c043ab0003a080094d057174801e067080008a06299400440d714c002a0612b000ae81b8b4010c080064900813c80301254e4005c023a4c000c79b124004008127850002ac804a0803aa500ec788028080ad53001728806e20e37c0240081eea7000074832208056f300acf8827e082498b000ee4800408699fd0000548020b4edf40022080431f0116a08078080067f034b30801e2474f40032081292f001030803408008bd003318803214ab2c002a04465000a60815f790002c4801aa85470004c0773580030080050b259e48802a562c14000e09a0b800d8080137b0020088016080064144286c805c080055d104894802808151db0006fc8032,
  0x80031301312480160a1928001e080177703dd4c802a02c028004205013c00147c882c000c08086b30030ac8076081c94f000918800e02a1b4006650f840013008062fb000ba0802408006830059e8805a08004a92f18dc801808009710274bc8086040048007e0b294c000643d9e002560800133080021d02723500800ae254053408101ab0015ac80100800b7b0ec27480a4b39314000c080065541d7c4803608007b50026e080160800f5b2ab214803008020b90118748014098be4005e0800665007c50800c08000df015e588042c01584004404127c00100934c93000024807e08006d90197d0806605004c00120df20000a42c8ca8001e43f0f4006408000ef33566480e02339a4005e066e58007a03ce44005401ce2c0016080011503aa708026081dad7000dcc8006b4441800d60330fc0060062d9c00147e25c40130,
  0x5fc76000b6026b94006c080b95100071c8310087a15900005484aa080359b004b1880b4080002bdbd5008038082fa5b0006108108081095d0050808028080094f40cdd080789966c0002a05e86c00180825aa5000b948018080368f03f99c80140800c833906a480180898b4b00001c801e027688001c0800b03003fc0802605b58c00460807b1d001c08802c0807ce5000cb0802803ce40004408000b3080043f02f8790064080074b61797080800800cb303c590803c08cc38000c2fcba0009610d524005403907c009414223c00621b7a6001fe080582700823c858608043af0012d8801a080b23f00076c805e6dbb28003205fd1c009008004b107b51480183f64f4000a1c7160001ea97b2c0006080b6d7000a0880061977fc00060800161082c80804e080cd31000684800207c0600064027fd800141abdf001540802eb10025f8806808001cd0c7c788072,
  0xe356401320800ad90892f08366023a7c04060801997088e1880200800f0709c338805a08021590d63948004080160f071cac809c08001df0202748002d64320001208028070013c480780809f2300017c8016024d200012233a0c005a080085f0bec08800c082a7f7000150809c0821ce50003188050082b837000ae8802245aa1c004e080026929fb0880cc080006d080031d0434a1000808004c70e89d080121d4cdc005a5bc6880064080b0bf002a308002080006d029f3c813608001070c8100824e08005db0031f4852e020b780006149bcc0028b5c08c005408002bd043f748032203420007208ba51700001c80460804bf701fbf0806008000b51164f0806003e25000083348e0003a0876cc002a9e16180014080175d00fb30800607b26c0006227bb8001e03814c00040800b8900d4ac803c080377f000bdc8024080554f0023c48036080016f00d5a8802a01a964005a,
  0x162f50004c0802773012918807408030e5010430806c072c08000c08000c110a000800a080009d029cf4800608006832070608096086324d00003c80120802ba3002a90804a0801d9901f094807005d2c400240802273013614818ead9368000c8ac32000160801615016e9c801e2b50a80080080004f08003b3156e69003c01d9c000de068cfc006c08002ab34ae7c800a080c911000168802a030b6400243d6d4c00fe08329b7000080821006fc20046208046d5000bbc8028080928d000354800c15d05c001e65893800320e0794000408000ef08000f1230d3d000e080a11b007bd0802a081f50100016c801c0802965002afc807e5f515800eca9c3d0010223e3fc003408000e3010044805008013ed006f1c802e080050301c818803c08009f7004bf0805c080023900771880940800761099ed0801208020c3001ca4805a0802dd3008b0880240800b7b00a4708018080013904e60080ce02380400a8,
  0x80013d499730801e08003a102a53c8004080878f01095c80426e7948000c0802cb700069080360802513010df480122009a0001a080042d00605c805e08000b508007db021db1001202bfd4001e1cef30002a0813559003984803c081a533001e6c8012080059909ace0801208003cb003abc8092040018006a08017bf13f68c800c074cc4005a080059500a12880320801bd9014cec8046093627700001880a8080c6dd00016881e20a9ad4003408153e5000594814608066e300190082980801ea101bff080c808021730bbcc080044cdfe8005008008db007118803672c4e4000608010b11521a081860843d9f000034808e08021f100a5788018b48da8006208023a700778c801221a8e0002a04e0a400067cfe80004008016f7003900801e08004e10333b4806001bd74001ec6fb2801641cf300002e3ba6b400f811334400e217f55001f8274b0002360b23ac0012,
  0x8091c90004fc811e080052713b7f880de5e5ffc017c080ae2b0005a48006022168000c480f8000120800827127a84800422c68c004e11ed880072098edaf00000c804a08007d3002a40800a5a767401823f32f802ec0bb8900122081e9df0001fc80a8077b3c001c26b35c0020bd42dc00160276a80066032e5c00807f7794006a083a4410005e882f4080a93100237080c6080f3c100327c80320801499007720801c08002a104210880140800047080008b078641000c080a32b000ab88052080281f00075c80862df8c8000c080026b0078a080360263fc022208002cf0064f0836608037070004c4800a0c8910003e0800e750f90d480341ebde400120985380012a333ec0048084fd6f0000e4803808001850e0f2c804008037750026f480121a5e00022a298e1c01680842b810001348058080045d3af8fc8084a78404002c129764001e,
  0x5b1ec00220477a8003662a834025a176bd80358080452b00133880620acc34023e918fa800840800907008100801e080025f006f84800808003130800463014d45009c01a0ec002a080006b040fd8800a085fdc70000b4803c0800e350cac7480025573480028895188002a0801a1100abb4801e08001df011bf880245426d000329dd7940082080cc41003a98809604aed40008a75b6400de234010039a087c8af0000248026080439304cc7080180cc620000a08001c100b19c806803ba04001603921000c808001df080061f00c1c1002802be30017008934510000b081447ee1e8019c01ce9000aa0800b2d003074802e066120000c083714d0001988066083b9d10002648006034530004808020ed0b64608042080144d1282148054096411d00000c80029dd170004609de8b900000c80740800b2300832c80665518d00012080244d00ca1c81bc,
  0x800cf7012ba4811808019810fa194805c40b5b403ea0809f730097788052084834002407b9e40186097770002a513f6c03a8027ce4002aa7cad8002c08000c70bc500802408000f10737a8800442f3f000260873f1b000044808808229e10000cc80061e8178001e03783c0036141de0003ed0712c006c2f36ec0034080044302f97c80200974e5d00001c80480800b030073ac8004080144518fe94803808151a900061c828809f65c01d403ea440508096da4002a0800035080003d1204810008080041908fcb0807e091708b00002c800a0803eef0068a0800e08047c3007b74807e08015bb20c22880240801a690118008022080036d006bc48050091a38300003480040801db70015e48036083c49d0003d8801a59a9040016080056506ea788012550584000c08001192ec0d480320fe038000408088d300cae0803c080102520bcf880560800d552179c48004080030508003a100ec1d008c,
  0x8003a9060e38806a0dbdbc0012449e5000aa081bf37000374800a47ba8800200f3728001e01983400120809373004348802e08002cf00752480180b8b0c00326f2fa800160807ead011ea4800224009800580802221003a9880e6080159b2aef2c823a08022630a52f882020924cc002408005ad0544d48002020c9800240800577005ae080040b93280024059eb00014080078b002d8880a00fa0f800cc99a17001f202801402120800dbd10821880720803bd701dcbc8018080a04f001a248046080366d011838801e07695c0272080296f021b0880c4080004f080006b131dc10048083bb430003f080060803805000fcc80b61c284800b404f8d000181bda6000a81f7510000a08001cf00b994804808172d50000e48068080097100a28c807c08785dd0000e4800c64cb6c0030094af8b00000c80380801b4f04a8cc800a08d2a3f000018801a0805f7b011cb48018,
  0x801c99002ed08058080bb1f000f00801e08041650010a480840cda04002a04c3c8004a080065b004a848034a4a90c002a0b9868002a6d7ed400320665e0002e0801e010e3ae4800807defc00240803085043d0c851008100c3000f1482100d91e401242a29ac00660499c800420bd5940098080c3a70017d48016223e48000808002b3af8ae880ea0800dff001654800a449b8000360800427bf376c802c06fa1c007816093c00100686c400020832ef300048880180800fb30010d8807c89358000240d04e800080a5b0800280cc6a8000c05d540000608000bf08000e90ff5dd001e080191b005a78800c08006df6a4220801a06224c00a0076cec0392080b91d0014d88012038c5c003a0801a8700315080540813139001f98803c7f46700174080465d00574880bc0801d23000830814a4f952c01a2080187f13a1788068,
  0x8079ff01027c803c06155c004801c6c4003a2879d00270cbe230035c08000df01f958800a080acf7000894801e089f32f000018802408150f10004e0800602d33c00500802e850005248010080048b00c8dc800e21174800400337f8007e0804625001f448008b67bfc00480800ab500187c815c080092f00236c80280800f591e801c802a3cc240001a080ba550002bc805408018fd000e8c82520803599000f4080400803f6703f540803808002cf210e90802e080083f043dac80500800f2504f74480540f658c008e0812d2d0004b0807a0800ed1001354808a177e380046080949f00d32c802a1067e80638080018d0109e880280800ffd00103880d20f9fb4002c02016400040a956c0012036240001e080074b008cdc80261a4008000c03e62000160979ea300000c800c080c55f0007d480ea0803ec501522880140287e0000a080a70f0082ec800c0801de10018248002,
  0x800529672ee880248bcc2004bc0c5688006e3b63bc0048080485b038c24800408010730197f480321124f0003608185ff000454804e9fac18008e082195f00006c80f2080883d00ab98833a12c384001808006d90085148018080006505c034805001c2040066080079f0022d880180801b6b000bf88028408798009e08000ef066dfc800a0800e3b00109880120800199080068300e7550036080df730004c88036dbae9c00246c71c4022408000e36b019481922e2f6800b212d8cc0002a419a000b202b11c004e0800653167a60800808017f5005bd08048080020b53f200801c080157f0011b8807e080007108001190b13fd001e080becf000210801a08088ed000dac809a0800b57001ed880d2080838f008c1c800e8c77a8002a080008302b19c8022080013908002f505f8b100242022180012080de7d001c74807e080100f01a5c8806012a72800320e4ebc000403aeb4029c1eae14009c,
  0x327150005a01eaa4001e0800de51e52e0802408030fb005f2880020803401000544802a08014590014808040b9c1000018d32690000c1bb3580006080468d006324803c080009d08002dd0260ad01260803373035b0882f6080025916c3f4800a080134900865880140804cf300d7c0802806f990000208005a70299a4807c9d1ab400183b037c0032112a20013e962b84032a080004908001d3088db100189423a0003a080b48b0019bc800207e818000408008cb00462080540adb08004e25af1c00680f895401bc080ea4300190c80ae084a3a1000088802808002a50800347006409003e08000c5044bf4804c06b3dc00d2080118d0040b0809008001a50098708162080181300ac1480b60802d3b076160805e2490240018862ddc002a08010850014a0805408007cf094fc880500800d0f020b1880248262700090080f8b70016708010312bd0002a083cba100033c800208000fb0299a88028,
  0x89c40011c0800d810d08588016080059508b97480601c9c74000808009770085948006080010f0800277016a014004083fa3f000048804208016b501d2d4809603e358000657ee1401260805c4d002550801e08024f7016c2c80e4080022d020c648048055d7c000e87b44000360804f8102e7248082080095f002370808c0800685005e48805a08132eb0002b4844a08a5a3300005083240ac4f800ae0800a6309cf34800460bf340060d51974001a5995f00042080307d0015a4802808096d3007c74800c081188d0001bc8066080388f001038800608000b3278bd48012080015d0425e8809c08034d30016b0803001be100024080688700028880f61db1dc004440424c003408009a90025ec804a065b780040cd9de8001a6ac48c0004054f0c00420dd62800600849a8001a080037330f73c812609b18801aa081068b0008fc844a08053230010f0800418af08000c,
  0x84411d000434803c08123410000ec805808008270af20c801a082d8d70000b08070080004323a0f080080a2640001e080059500c0d480669a5088021a093876d00000c80aa50c89005e80800665140d20801e1a14cc0018083028d0004dc80580a511400c8081618f000274803408009251c05248012438a680030082cf80096080118105f94c80080420ac002237b52800240800013080002b270c01007208003011bb96480080801ef701c64c801208008f53a87b8800467e7e0005008022210158c0803a4e0cb400540991c5d00000c80240813f690005648012538fc8000c08006cd01f8608036061824007e08000a708fef8802a24eb740012080032b029040801217568c02361148500270081b65f0008b080160fc60c0030176184002408000bf0ef4b480720800bcf4238e8802a08000c70f945c8080082eb05000094802408032f30019fc8010080184300326480121aa198003c,
  0x267780032080139d11d9748012025700003c1325f8000a080265903f6548042b30bb000a808000ad08000df0b3821006c64d68800780969d8008c0800053264bc081de54417c003844a4240024080029500c92c801c080110b465174807808a7719000054800e080028d0819f8800a0800083080018d06f53500b608000b301de28801e053b9400820803167005f8880080231e802b89ffd1804080800287014c08801c08061c7001380800c02adc8001e04bb7c0012080023903aa8880180796380002161a94001e2ebc580040083bf590000a8803608003550cc1a48006080089f00c06080ea080024b10f61480023c1be8001008c5c8005a08000b303143480780804d9b00030c800c0802d6500090c800c4ac91c004a08c57e900004080340801a4d05449880ae0b57040038b2855400940800fd90010bc807e12e9280050295588001c43e4b00002,
  0x800e6b00625480220808bd900aa1080200805f3300109080c00800db700d01081500800c0b46883080fc22f088006608006c528bf4c824c0814c1100265c8004080064700900c80063852c000080306d00054a49068001c080443b027c90801499e008001c068610001808002e300e04080782f55f000081bc740000a2047d4000c08ca54002447a2040042080097100361880740a0d2005ac48a1a80138080010d021ff881f07f00f800080805e73004528803608003c7127db4802808447070001d4801a080238f0013e88052100004f91bb1c800c080103f00615c80304c755c004801ad6c00021f47e8000a18ee8c0036107328002ccd13500052080013307866c803008017bf27c6fc80660801b9d02a960806824b59000c0080035f4005108070043bf004560800443028e6c80aa4bed50002408008294207d880283923b80048,
  0x3d5ec009c08000ef080015d0103c5005208064a301b2b881b608006a10140dc813408036af000e1484240800ab50083ac803e41294000946dcae8002008011d7002a588046084a21f000384802ad3c7e8000808013f900fde8801e0800fd90b4424800418f75c006c8547cc009c0644dc0018487ee40014080d7bd002344803c27aa5400b20929a0000c08010390022c8806e0e0294007808000f1050aac800c080e44900207481024437e000c00816eaf000260801c047178002a0879ae10000248042a292700002681b7400280820b6900033c8002a558d800fa026274022208001f70074408188080326b04c39081360a518c023c22374400bed2fe700018ca07a00042d74a440042094548001e050e74001408001f300800c802a307420001c08001c93498d8800e035dbc00240800161080037705026d0130797db400c8,
  0xa322000ea0baf3ed0000048046d47840001808001254471b08050b794f0001c08002f905f118808c087e4450000a080407f93e00038caf6700034080025f011e08803c1f8570008403082800da0736c40030345314000453a894007eb15670002a08de30d000024804208033470041e880322d45d4018c037f04003c08011ef00137c81fe0c67e804e009e87130000088016a11444006c080022300d6a4804803df740030080f21b000174802a04a820002608004251c0654801603de48007e080131904223480487aaf54004408004490231a480700800c6d05241c804816cb8400380824ac900049c800c080005303d3e4801e0811461000fe080100812083001800801e0802cb3003e4c800e6a5f38002a08018670a0d548012239ff0003c080026b00b2b8800a109dc4005c08008336a2f0480c408237e50011948026081fdb90001888132,
  0x8002335d6138800e080045502ea0c80b20899a0f00007880cc4503c0000e05239c0006080091d00b1b88004323010000c080142f002c88803c080012508003d1025f81002c081878d000718807e0317a4003609694000c609173d3000034809604cee8006403a44000aa2f63bc077208001510103c8800c08281330000f08084080003b08000e504b55900480417d8003603126c0020080958f00ad5c802a0800fd302a4288046084e61d0000548026083bee1000280801603dd94000802bdcc00460800d4f1fcae880da5b103c00a003a5b40072080071f0080a0800208184490003c4801808004a30096bc807e080125f2803f0805a08079d500dc24804608002a107c2308044080356f00074883fc080008308000c1047111031211433400ac0800b11005f648086080017f0800265028359000429f520003608003df0041c480080803b0300c404801c08975400ba1169e8001208009711ed47c806208015830137908018,
  0xb41cac003008011e7469fe4805208074b90008e8805a08000f119f5b48002020450005a07b974002404576400de04d648009a08007c300375c80f8132c7c01ae4032a80042082ccd700006c82fa01fe0001b0052fe00044054f88003a0509040050080c005000ea4801e0801e95060a5880480a36d8010c1282e0001a0a2d9c000a080143b0011e8804e91eb1c00140800c3100cb9c8010080019109c69c80060800551005658808608000d308006cd01c24d001008018a701014c80501ff60c006001b1fc0462bda2c80010404a18008415eeb000e00802135000a30828e0800fa101e98c80520801867003b108054080179f007578803c85a3d0000608004a300de6c80120800281080050300ca21001808016cf0074108024100ed800320807f790001e4804c080076d029f1c8042080e053001068805408006d991ef008038062930000a0801ff304e96c8012,
  0x801b73040d648020822e8400580f96fc000608009fd0c1338806809c5707000008806001e0e800ae080033b0046e4802e4d7f3002b41e9f8802706f8168011e0808a5b0105cc8014080161900161c801608076330125b88002027fbc002208000df1818908020029ef000586e81a0000605c9dc001a080cea7000fa0805415c60800300aefe4f0000088012080035900f8d4817e034d880104080cc1900013080be0801a4d07d3048008080010f052ae480300800de70014d4803608054a90005f88052080103900b904808008076df00031c80244d6eb4001027d9bc0216588de00294083ec450003d8809c02d30000e6810d34002e1c26180098039a780046080060d06573c807a02a2f80010578f28000808889bd00006880340224700044080a0e5000ce880540801afb002920801e080048b00e9cc804e01ac9800d2acf864003c,
  0x80317f00081c808c0801115192674804c170ed400bc1949b4006008036d10365a480de0800c5b004970803a080082111d9cc80e62d76100022080044f01cca480120802e7f005d4880260acebc002231fcc80030083f30b00016880d2080041b00cfe48018080538f007e6c80060807dfb000258800c0aa3a000300801297440340805c0802cdb002f18803008034e1000a28801202824c0034080564d000474800e027e0000100801f7b001c20800c080406101af8880420a1ea1300000c801e8e43e8019a0800edb1ae24c835e146ec8010408024af07247080041297f8000608000430486fc802a052ab8006e0800c9d06733c80109619a4000e080006b080017b0ebf110010026d3000180800133308ac0802a081325b000f6c803c09d6dd300000c80ae08d6af9000018814a080002f08000592772cd018008a3f7900002480ba081d08f0018f0800e2399e400487944d4001208086170002c080420800d7984cd0c8004,
  0x20d9c00324ae268001c0809535004fe0807e0800241008ba480240800c5b0012b4802c466b34002444606c001e0800ce34f91c08004080141b023f58803c0800653004bc080a40801da5011c08802805aee8007408002770b26c08046080285b0bfd0c8272080f1a5002a70838a080006b06c8cc80400804c99000da48014080c98f000dcc800a2d2a00005a0814a350010ec80063f69c0001808001e74c40d0802c0800067080008314e0190052831d8c006c9d04dc012c378c6c004208018d702b9208036080040708008cb0049ed004208efae300003080600a4f10002a0801d890264b48014528824001e0800c6d001e98803a08008530b708480020801a89031780802e080394100048c80500ae37c001008000e50148a48006841098005008ebe8000408002c529f3d0808068743000e4089afb700002881f80818215000098840201d984000408023dd00720c8078c582840032081f6f90000e88022,
  0x8011a701848c802cccd47400debd3fd0003a08007f7006174801a1b542800281c5f18007e08012470020948020610d840096080049342d9f08106084d5f70001ec81ca6a9bd000584ecf0001b69b781c007208c02b300003082b40811e4b002768802208006c500c3fc802a06eeb000ae66f75c00380800e0900d0fc8078086c68b000154805810053c003e02b7c800122ec504002a08029e30319708096084d3c00a208000c7028f60801208003cb03ea1c805e05d300017627f74c00ae5aa058025e08011d1006614804c348bc400c608137e10005e880140802af10347f08016c346d4004208002ab019500800e1867fc00220935a000380db710000408013ed10c0c8803608045ef0003cc8060080b8af003834801a0c97b8007e081da2300132481562ceee003be080006703c6cc802a080913d002f108002083da2f0001348028,
  0x30ef50004008005b38a3870802a080008907ad0c801208b008002a080001d07a5ec8044420d6c003008090fd0018ec80a20800a7f178c7880103ec838004a08033d30005fc83ac080062f4c236c80f215f1280402080098f286c84802a02fe10001003c3f0000c08005cb0144d8802008000a308ddb88096080dd57004a448058080020b08004e100783d001808038d7011934801e0800409004890801a08002771c1b3c80460b40f000300800083080015b0a3dd1001a02b114001003087c00e002e18c00dc080277f09c78c80128a41a0000642f36c003e08003d700d868807609f38400428d72a800240800059391020802a0802bf3074034806e7cc8d0002e082c05d00006c81c82d174c00e00800281007394811e08009a90025c8815c0802e37002b50819a0800c5f0090bc80a8080619d000a3c801e2dded000be071b7400680ba844006a08002b303ec10801e080009d080011502aa450018,
  0x6a5e3c00640800ffb02a60c80540800c5f0c054c809608009556a17a8803808011150043588028cc9408039c6f28500284050c98001008006bb027828808a059cdc0042085dc3d0001b08078080723b000c008032020f240024aa9d040004092892f00000c8014080027747c33c803c28289c017e0807e41000c3081380801ba702eec0802608cadc001e086a3d9000028800c08007ed3240e0808405b7c800360805c0901257480882603ac00180198b4000c080009502970c803e0aa9fd900000880ba080068301db048042080089f001c6084f2080396b00a76c80f008006bb00cddc803aaf36f8003608004d5931e2480140800b110583e480760800dfd06f2e880b4080003b08006c5084e4100487268d000260966a81000014803637a218009a0801867006864804a234910004608025cf00660c805a08001991b56d08110095817100001080060802291002ddc8028020e2c003c080032b013ac48026,
  0x80201b00093c800c080368f06825c803847b9cc000c08003b92cc15c80480856efd000034807e253fa000400803a5100a620800897c150001e080ef2f00028c80248b82fc003608006bb1a1b60802e302f94001a08010c10a051080040800115080013d0118f9006802a3f8006a081119700117c801a08027b9008290802e07fc740032129e90019c84d158003e08000fb0593cc80be080021d0a74008032080044308d39481864338b002f20803277001884800602da20001205a774003296b28800b25dddc4002a031260001208000c709045c80201cb9140070b50fd40006080048b004470809e0800bcb1290ac80540283e4012c0800175080065301022d00b208003ad77dd5081d62f7f74008e080022d03295880781b8ce80150080107b036d988014080161900ed70803628c16c00160c26e8000808003cb1ebd5880660d9294006c3c785c0030,
  0x802cb30075a8800802ae08002a080b1a900017c800c08033f100054480100384fc0032080ab4d009ab880040803b21000ea080c8c9779000d80800185088660802467bce800d6080064700435c800208621cb000028809a0f080400260853bfd0000588034080035b1b7800802408001d33d5f1882d808000f1137648813808c8b3300002884380800101080033d01c0e90022079f8c0030080425b005f34805a10000490e35b0800c1dba8800300800151153e2880262f60d400340651840012027d80005c08011d1002368804275658c00f6a2da08000a1b641400300800e7513d1e4802420a72c000e7eda80002a08d27ab00002c8010080202d001b6c802c08000e902c8cc801c08001b708003df03576d006e0804d2f0300a0806a080226300c0848086048f40001063bee00426084915d0001a4804408082b10014cc801e0800a57001ff08070080013708001c10c61b101561a1f2403cc08150e3002b748030,
  0x861a9f0002408066080314b0028bc80180806f4d00d9d4801e5c0e98000c420630002a02712c022e08444190003c0807208040eb01794c801408280e700007c807ec19be8000c08000e3010c6080580802e39001590800e0804429000f2c80420800d214be51080160a041c002408002ef14769c803e08000fb166160801808488c90002b08024080018d028ac8803008007510161d880be6d94640068080354100178c815a01d238001a149ec4003007befc0132080357103eb1080c0080015d01b350800ac0addc0014021fac003c0800599140a1480124a8718008e08041f30012fc804e080018d16548080e0083b00300004083fa08026ad02b3a480981b710c000608004b100305080220800aab0436bc804e081444f0004b0802608003e508008210057a500280803f5f006804805a08000b301d220802a07d8d400ae080229f05d03081406409d0011201ff4401da08028df074e08815008100b50004f88048,
  0x800359012de080120389ac0032555178008448e450025c11fb0800440806c2b003470800a0fd7f4008c0804601003d2480e4080017f01c28c80400802ae30009cc803608723bb0000308168bd4320002a080025f0a47cc8008027ab400180808b1300fa0c80460800241007b008096029cf4009201bbf000a0080bb690001b080022761f400120801a8703051881e40800565003180823606036400be080a2790094c880ae08006a3cd958480080800a8123f884802859f04c000c174e4c02303c84dc0030080003d08002e304138500040804f7b001c44801408007d3039e0c809c1d978c00723bc76800b20809815000264805c080065309bc748022080642b011e08809610fc2c008c080071f091de48082095dde1000030800217d4b4001608080ad00042080086024d00066080a0f30089548070080068500852c8122a37ba0003c080043f008248804c8582700408,
  0x800071080017f0f9db1010a08001a302d88480ee05e5c000eaa2d3ec012e0936777000010802e0800edb00f47480261d1788003c08044590100d0804608009f5236c64806608001df1cc2a880980f8798000c08011a7002fb0801883f5600016080067f07209c80a844772c00420800a9f268b6080180419d00014178f4801ba080033b08005bf00837d006202db500318172fa002be0802c23006dac80060800b8db55968802e08154f10000e480180a32dcf00000c80206dbb2c003c08001c108002390a0c1d0028115b0c0260080d687007024804808000a308002dd01e26d00044212cc00180800a610154d4806608003e508b65080123cec4c0006577d40000608034f102493c808a22f260005602b5a400a608001eb4b8a48803c0800c4104af1080fc0b25a8000c080163d0a8c60809245a3e4014408001990160c480280a51e3100000c80ccd34b44030e0e6b90000c08011a10028e8801c,
  0x801cb5000884811a0b29f0001e08001cf01f0b4800a08008f9967980802408004b122c458802a0804ccd002f1c80540ff8dc000604c77000320802f0905d55c803a11b8d8000e080028701fb34804608023030010b0805632d394010608000b301a1a8801208910d90000fc805405c82c00c608057c5001fe0806e081d25d000dac801e08000970c21c88004080015119c68080444a3798011e0863ac0138080325900083481e25f6fa8030c01fbb000780800773003f8080640803a4b004968804408001a504ca90805a56881c002801faf4000c3ef46c001e145c98009e08071590096dc80c00802a5f02c3fc8064080109100975c80121360500020098a549000010800a0806cfd002e14805a1a69e8002a36e16c0038080011b01302480823373e0003208000c703cc44801c06afec002a5d5f700062080025f00b98480460464a0005c08001b7401cf8825c,
  0x8006831315b88028080e70d0011e8800e085f1f50000348066080064d055ea080282f34f0000608195a3000474807208002a5080033b036c61003209d34c00b212a0680008372878007c087036f0000908032080455300a21480240802f4b00080c8094083559900033c8002983d9800340801bd1005f1080960810189001b9c801291884004441491d8010e054594035a9b6658001e0800101080064d01b9cd006e0800d814b16d080782599a0003c7ca998000c0a885000340f97c800087ff348001c0d6ce0003226c924004e0821ed70002e0801608088910001a480501c591c001861595c003c080028101763c801e056e90007e08008dd02bd548016080008b01ffc8802008079cd000538807e080155f007ae480a208085d5001948800a01b8ac00600841ac50005348254080650b00b36c82620802acd01c6c880c22406c401ec04694c02340e2ab40060,
  0x80010ddb8e6480462471400012080655f001e6c8026080001112287080c008019450011b0800a080b6b1008d9c806c08889c004404b5a400541e856c0132080033b034ab0854c03e66800f40cc9f000ba08000df3363fc801a080dca90001b8808e08006d9003c9c8050b16f64001e1e467000060812deb0004cc802a0800d8b01897080040800161080017b15184900146d95a0004207af6c00d008004e13b1f6c802c080e32300064c800c080775d0011d480dc139794003c08006bb09960c80620800443007498802e13a7fc002a08000970b2908802a0826af100009c801a11f1e0000a08058c700042c8078080123100e964816a080049d02c858818ab32d0402ea13466002520802af10b9a5c82e223cc98001e09332b300001c802a08004cf380c78801008001c918c5b8800c081341d000150802019d210001c556368005a08014e301a55c801e08009ef11cc28801208063170010a48026,
  0x808f8d0091ec808c08007cd02fefc84320801147006070817401c31802c4082853d000620805408c3571000038803408070910013508042080002f3bb884804ac0fb1800041d61f0007e0820dbf000a2c801807098c001e080be9300040880200805e2d014348800a080d06f001b6c808008010f1001e4c80826bea70000609b75400129291c000060800d2d2f433c80540800f0b31df64802a080380b01fd58807e0800737067c14805008004a900b98c825058989c000c080166d00813c8006080008908000b501abf9000e44d7cc003a062a7800840805639002dc0802c14e22800160805ffb0060cc80960808803000ff0802c0841c7500033882da1cc7640366081acb70000d88056029d4c00642f48c4000c063c84001a0db8c8001808031b10029488006d2f904004806476c008408727850000f480660860f8002e0802ba308f034812008be043000054803617e1100002,
  0x80652f001c5080380800115162ee080849054e800166fd9a40066160aa000140801675000bd8802408003470b8f1080be08000fb021084800e080080500338880d20801fd30031dc800607e7e80012082dad300028480543e371401241e71dc00f003075c00a40802593001e3481621592c8003a08007db345b3480120800301037a1080545825880006080035f0e01e48020081da7d000f64802808004cf002f94806e0aab90043694830c01ee7fc8e800100800c830d3c08801a0ba47c001e1c271800280800f59002b08803286323c0022080031302c9a08054074f58002401daf000920c8c5c00f02d2a34002428fc6c003a081095b0003f0803808010b107e38080880802263000a50806817ae20001c080071f041ef8801a08129610032a480ac0199ec001e08001c108001df02742100660800443049d4c800802b5d4004e08612e5000148802e,
  0x800751b889cc8156,
]

theorem S0 : RSFrame.seg 52065333000000 52065333997954 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404414114504104544150455510545550414105104115514555551555504555155514115555515555555555545555544545555515555555545115555545144545555515554555155555555555115555555555555555555145555155554515554155545555155545555555455555555555545155555555555555555555545145555555555555555155555555555545555554555555555545555155555515555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555545555555555555555555555554555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065332991808 0x0 D0 7597 = true := by decide +kernel

theorem F : RSFrame.finOK 52065333000000 52065334000000 52065333997954 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404414114504104544150455510545550414105104115514555551555504555155514115555515555555555545555544545555515555555545115555545144545555515554555155555555555115555555555555555555145555155554515554155545555155545555555455555555555545155555555555555555555545145555555555555555155555555555545555554555555555545555155555515555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555155555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555545555555555555555555555554555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065333 * 1000000 ≤ n → n < 52065334 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065333000000 52065332991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065333 <= b) (hhi : b < 52065334) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065333 52065334 RSData.cov b hb hlo hhi
