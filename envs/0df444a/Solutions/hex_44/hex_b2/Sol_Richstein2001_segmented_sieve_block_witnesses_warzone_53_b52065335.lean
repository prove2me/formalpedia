-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065335
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:05.250198+00:00
-- url     : https://prove2.me/submissions/57dd5ede-03ca-4894-b515-8d65b2b47d9c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065335. Every even n in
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
  0x80065328b51480160825e23000060809c3a4418001e08059ff0029048002080d32b004aa8800c026950000408015b5018258801e0801e2509e544804a31f048001008009eb0bb218800c08000111fa400803c73fc0800ae08062dd000a44808608005c90144a0800a5b257c003e0b68f0003a03dadc020c082ef5500019c80c60dc028012a0486b405ba0ad5300040080042d6fd4d0801ac5537c000a034218001a080a81d0086ec8012080016f40cab080401cedb00032626fcc000a0804d29006d98802a05c19c000e0de2080046080682d00621c8084080085f00e1b480325b6c10003c18e138002208006f100ab6c8006080674500052880082bbc880018063a5800340819775000240801e087a8bb0000cc800e081f4bd00087880d21f3ab40006080a9370001d88022a2a554002008000970189d4800a019e60002c2884b81628,
  0x22240000a08099cd0001a480200e9f2c0024027aac00720802b4f0055c0800a08a84f100002481700800035080009d40937d000c14f9b40010b892fc000c10845c0032d16938000a01971c002608063e9008f78801e35b10c028e08010690233e080dc37c45800a804d328020001d6f80028080156705bdb88008a769a8003408071ad004950804e13fca4005a0800593909fc0800e04d57c006008079d50019b48106080629f00b508811a0800e270f17948068061e14002a08005ab02828080285a22b000480994200044218b580070080220300379881520804a6b00193c81560b68a8002a028a0c002e0800313080045d011059002a43b72c003c0263dc005c0b725e3000004801e0800b9b64484880040d1a3002720801da7001394815408011a70ff48c81400800265060c8c801c0802b6900072c807402c5cc01720800b23002520804a,
  0x47ac8000c080028302ce70803c0805bb1008f48807204b904003c0278d4014a210f380028081eb3900076881da08046d50028bc803c08279ef0002f4803806772c001e0805fe30005208090080003508001b7064581005408e0880034082301b0004508086080178d00b17c800a0800c41032e508020081b14b000410801208194bd0009bc800c080035b007544801c160a7c004ad1679800b21536b401b2080109d273d4081a4038e88024c0815db7000160808e33531c000e08001fd31d708810608001370f84e480140802a1d073e4c8136080067f15d038805a0677dc002632ce480028924768000e0801565000f94805a0a3ee800102702e801620801723007fec80d20800af100282080600253e0003e09d5bc00040800fd302946c808007539403580802683000ccc818008002b306653480504c054c000c08029e30515748046081ca1500088880500e10880024,
  0xd0829c01ec2a03ec04d408190c1000154800aaf5618001811a318007439f8f000280800be900c4e08030080300d000cc0800e0802d3b0447c4803c080010703862c801608000c7080011b0f4681002408002ab044d1880540d6d1000380800ce30074e080161fec24003025038c0020080028300fc14801008002330186e4800628b7c800a80804ed70148388026080010f292c3c804008001b12077bc801427e14400ea52b01000160800af30b71ec803c080160711a7ec80260b66e0000a01c7340060086874006c0800f4f00116482e20d98f0000e08653f30000448064080129700a5fc806e0800cb3005930806408004bd0044b881c20650ac028e0af248000e01e98c004c0527040056081047b00554880cc1384d0000c3e2c18000a0806f7d00443480bc080128f0032848006080328d0954a0803a030c0c005001df8c001208011c3006f688030,
  0xb66d60001408128a1003ff880fc08011fb0017c0807608006f7067cec8066082bad7000bb8809e022fcc00ba08063410200c88072094f2cf0000348060091447b00002c813e080648d000718806005c49800be34c2e400d40aef7400520b42100074080e5450035c882760800c5b01361c807008000bf03c294801808001df080045d01f32d00d8083d50d00012c8008080155f01c5bc80280800a5702469c80900816a890000fc800c61671c00780800a9f002d0c809008002e307db748018077ab400a2080009d03fa80806c3576a800060838cfb0001d48018773ed4003208061e10007e8807036f9a8003008001390800313010399001208012530431ac80a234da6000080803167006e50802a08024f7002564808ecfe2e000264989c40028cb3f1c001e18c078002a111b3400bac4e3c000685a1e10005a12a9040018443c9c003608008dd092620804c33c5880176,
  0x40de4002a08001b1082a90804c7a0868003e081a08d000974805e08039eb0024c0801e18660c008007405c000a08106af0003f080200800a4910d2f0811408028df041f788102041a0403360834b970001b8810e084f54300006481cc86a7a4002602739800220edb9400060804325024b88801e14cfc4001e080b4e5000f90800c080427d006c48802008014cb0018f881140800043041450800a2c6ed4009608002c50053d0800c080025f9a2b58800e080033d08003ad00cbed002208000a740f9088050080010faaebf8807805f4e800341d02e0004869c4500020163e7000d00f0990010e080283d0afeb4818e08010c9038d38808e1e1a940390080026b0317c481d4092b5c015c0998f4000e2d68c0003008001f301d4a08012084099900008c8018086590b0001948004b9ee240006cce2080038af4d08006c0803341010010801e08001fd080047f011175000a,
  0x800115045ee8816a14f41c00065ba4e80046063ec400cc080a43b0039fc80320800b9b089c0085e23be21c003437701c001208020c308cd9080180800107016c808062080156b0042a48054126ee40006a02a580016080350900e2748006208e90002408007cf0043c8803c08006530028b08012045384004e0800a75c8b950800e11f0a4001208f450008a0800b15002b34800a08006f75f1888802c02afb0004608839e900006c805608008277ea8388052080008b0511a4807e080003d0af9c8803208055510032cc80fa12132000240801f1b02e008800808007570920c88012080025f0078148328460344020c08012790020fc8028080387102fdcc802a083c2470003a880180831bfb0006d88054173d000030080c719001860806e027b8c016c08067850003cc81140801d6918fbdc802a082fa4100039081020801d090007bc800e094d8e100001080360e2e74006608000d339f058805a,
  0x38ae8023a08005bf3d777c81a8080a0ab00423c801809b209f00000c80441202b4005a080044f010c48803608059e900c12480c404eb4c008c789f74000a09a038005008002cf6393688064080010738b530801e080032b00b61c80020803b0001c0800aab04b168803c02e0e0005c080202d01175880100800305021bb880781481280032c9f3bc005208000fb02ab70800803a900004cbe9098002c08010914414f080a0194c1000aa080961f00682c800c080006d0276dc802208001f300d260802c08698c30000588036159b24019008251ff0000e481702a0d3c03ca11d61800e08ad9b8002401ff40005216eb4c0012080003b22b8e8800e08000c102195c804608025cd00abf08062110414003021f46c001208001bb01179880220809d97000174803c3f68c400060420c0002c74b74800a60801faf00ffcc80660802717000ff080b4,
  0x80008940d6ac800208017d5002408806609292c003a08006b900cd08801e0803ca7011e8c80f80808f6900024480120b6a28002e315f840012b02a2800744292b000343e2038003608004250889d48288067a7c0224023bcc00300bb880d000004803c08010bb05d6d48004269994004202b260005009638001000805e2d01ae80808a080bef90075b480c808023330c988c819608a593b000030801a04790c002202818800740ce150001e2e455400400800d1301f49480e63ab328021c48fd7001260c7a4ed00000480ee08001bb08002bd00c37900083aea28002e67ed44003808032a700772480460800bcf00b4008030082f54f00006080500d4b00000608001371ca924807208390f1000770802e0803aa50003e4808a08001d30920a0807a08003c700d90480b408010f3000e6c803a080037191b75080e408040eb008c28801e614cac01261a8080017c,
  0x262bc8003a1e0e9400020bcd20004c0d8b58002c08003fd08007570048710004050088009c08018130021f080380f5c80001816fb1000220edb7c010808004071f607481160801c2d000910841e765024001a0802e3300a5a0807808a4923000050803604465c005a0925ed9000010801e080062f0226fc804025824c003c0dd7b40362033028001008b998002c01a260001e080041b0f2a4c802808001c9071c348038080f689002d148064100001731c914808a08000250800101092c290048277ab80008087b7390000388034052800001208006a114dce4802002c3bc00160800a31097890801a0800b7b004bd4804005250c010a080044301323884c8025ac80084080074b0022f0807e080060d0ec284800a080009d04bf00800c3e86f800020aa444001008002690060cc80aa048ad0001c0804bcb0014b88048019b1800e008014b1039a28811e,
  0x1dfbf8009c0800b890019e0807805e6b0008a083b07700027c80326e5738000609372c100002c8046080d375007320805c080e95f0022d880b2227ebc019408097cd0020b4800c08047230018dc80d604b2b800ec0d8ac0009a021a74017c081574f0008cc806056fbfc006c08001b70f4e7481ae15546000c00800397017d6081e802147000760800347009aec803c02fc4c000208055fd001868807801abd8000639aeec00161f2fc00014080135d000b6880040800dab00dd70804a0804a0f000464801608000c708003ad0176110030080388f04de50815808002691a3e40802808009e3006b70800ca8c3d80026087222f00013c808815bc7c001833b85c01dc0808fab000554807e082ee5b0000b880e206462c011a02f46000380826d050010108090081282d00011080dc1aeab802c602d9bc004e0807861002ad08076082a7fd0002ac800608195bb0002288050,
  0x5b3008007201b984039c02e5b4000c08001a3016a7c801808000a3059f7c8006080335b0020e8803c0a84e0001408538550000588060052c88003c08005c9032780801e08031d500aa8c806c080132d0023a4804008058c700ac1480260800949599de08058019a70000e0803dc9057a24800a0f60c00038080927d0053f080d821b4e000c62140fc00962186c8001ebd406400a80807b5f007a44829e0800e271a7660821e1691cc022c08002392982b4810a08055d9001808801c0c36c0003c080a29b0062288008080007f059c188048026348001c204f90003c0805d130018d880088f4608004608643c001808002c5015f24801208001fd00e26880f89b6ee802520808c5300dd74807e0868273000068809a083ac5d00015c80322606e000583bc1300302080549d00094c803042e4ac00a60807169000300803808008db0151d080160358440006,
  0xd1724000420802fd102bb9c80140800ac11c3c348036080112728b7a880f00ee1a80108080166f009418832a042cbc016e08021dd0533f8802813c7b8002435e17000140835c530003e8802808112b1000f788014100008b08bc90800a066abc001e080001708000359bdc01001e05076c002a076fb000b4086416f0000a8805a08002e708fab4802a0b1f0000620bba5b9000004806a08033b902701881440800cfb016b6080c6489f540098214c3c004e088ccbf0000288214084d3b3000060813403bc6800660801ead0067cc820404aa64002e0800eb9074b98804a0800e4b0019c480280849f4900009c802c08023090f7d5c8184085976700003c8134bc9a1400660801e49001db0801204367c0064080358f01acc4807204f680002a023e8c001808052c900428480ba0801393006ee880800806b9300036880287c96680006080e6d500084c80ba0803037004d288056080d8ad00184c8022,
  0x80010d01a70c8002023138000a08025cf008a3c8066821f28006e08050530004ac80dc0822c850000fc81dc080178d05b0548064225ccc001e6394f800020800f590579ec80580fd8cc01a40801951043314817c080440b00c40481b6082ed390000f880660800833002bfc8018035dec007852ec04004c08029230005dc80c81a46f40018080e9950038e4800a02b6e0003001c6800044087bde10000c880900806faf000598802883b7e8006c02e050001408059f500c098802e313b6c0018080013d08880c80443557140450080dccf0049f4802e08015c50064c88012080044fc471fc807e0805d6d002a4880180b6c28012c08bd77900003080660ef66400080816af90002b4804c080108500435c80f00a39a40024080037302fcc480020801c81001730801c7351680044029a10014a08004e106f71c80d60800059033390810408090b9002cf8800c020ed00028,
  0x8109db000618800210200400120842481000280819c080013d82cc68802006e378002408007e1003d40800c080052f043d68804e2e87cc001c2266ec012e08000df03261882bc080247d006900801208009ef004134801e080010d08002930acfe100180cb670001a046a9c00ae01b92000420802e57005804804608002e70459f080bab407ec003808392d5000154803c7aa10c0076393888024e0802fb300a70c803412249c002008005955a89d480060bc8d8003c0800035044cc080461e3984000e59af58000a080080f1733048006091fa77000018804a0229f4026408f19403a808005150085fc800c089f19300004480ac0800b6f157044804208008230027d8801eb5836c0012080673f0012d880f61568c4005405a39c0014a5586c00cc3d6a2c011804056c00a28d5730001a080291102e39c80dc08031990004ec802c08093b3006bfc8010,
  0x801327005298801e0801d7d0008048084080ad6500020480140249bc000426a30c005a289260000c08080d7000d98805009b66800840800fd303ad60822e783c6400640800bb960ab6c800805cf140024247bdc004608005655f959880aa8a9c440054080165500554c80880807bfd00b484805608002f5006d60800a08006bb447f3c800808006176f4d148052080008b4b72d880a201aba400a208512e1000090817c01fbc804480820fa5001518801805dc18000e080047f01286c80400802135020964801208008bd2fbcc88044114430002e2438ac003017b674001a1d29600064c9301800900800d03002f28800208a2c5300007c807833ac7c00308ac9d4003008010b133b2248096080e0710012e8805203ff24004e39a0f8006801e7180024082f195000140804e08003d7012604816c29b44c010201dad802c00649780010,
  0x8009d90018f0806c08010852a9a688012081087d000d74807421da3c004e082a300138088452300008080d2085fcfb000044839608000c501ff10804c08338f9000858800c080001f080002916260140300818f5900066080060800869002b7480060800a1f28b7988008080003d0d6388802e18deb400500410d4005a3755a800600800649021a4880048cf700004e4918a40030080156703b394807ac1c8b000e80800089151140836c080b9dd00052880aa6672a4001608378e9000498800c057a5000081a2e400052080038b007f8c806204425800c6021f5c017426ae0c0286080004f056a48804882426800260803091039e84804201d138001c65f4c000480800167027db08008043a20003408276bf000468800e07dac40024091f54000664160800820800f67044dcc801201b36000383c29b000780803a4b0005c083ee0800101086ed481ce,
  0xf820c00060809fc70002208420019be0024c8ede780018080249b0015288058080030101bcd8814a10a87400660810033001ed8805a08005d51d238c801a080d3210021e08048080a7bf000eb08004080004708001cd04efd9002408003df005640800e0800a212c14b480280eb98c008a08007270207c08020080006b36cb008006084ab4f0001cc800401b6b4005408356db0000fc80c8080616f00772c817808013df02426481040801163024f8c803a08532f3000138801e08004810217d480e6080187d004ac0800a0812b7b0006fc806008003a1051e34803e08002c5008a7084d808001eb3b9340806243624c000a59476800240800d0f2a1c2080061ab29c003208c9097000050800a431e44000e08c38000ae0805eaf00bb4c802e0800e5d040b4880241c0980000ed93904002202b4a000180804e1d001cb0801a54df7c0016081c0fd0011d0804a21a42c004e0800c314382e082e26ba3140016,
  0x8012b3012b1c801a080392300fc08803408091f30002a0817a0c7704040401a14c01c6051cd8000c01e54000869b86f40036080c1790021288034080010d03252080ae080bb27002214801a080220900ca708024080016f0a9fd880340800bb716b7e0800c0809f73000228801a0ef2cc001601d958003208002a100fbb4803408000f124c24c801e0828fe7000420802603b48c020a66554001a2080be21000444802608107e70007308004080467901d688800e0fbadc00101635fc009034dbbc00240808b0900063c8036209ef8000661c884008aaaf808008c08001fd080033b033ee100e80594900008025180006c08006bb05610881ce273dfc00c6085480003c080049d0800503004a390016080047f0145d4802a6414a800300804b65004ba880087eb558000a080049311d834803008001cd0139ec80960942a800a28f7924001208036e9019c508032,
  0x800511a70fd0808c0802da1001fb881de612234024608370b10002d080080976699000020802284dcec0056080033d094270802401a4b8003c08029750034708024a281b8004814858800760801741289e84800e8de830005808023450334e080b608084610001b4837e0800ddb008768808221705c00f61c4e98008008023bf058e88802e0fa5fc007e09bfd000300914b9b000030802408031910006d8800e0804b1f00082c8010080116f001b0c80e0141d3402ee0800abd013fd0801c05bab80036080060d0032c4800608001611bfa80805408000d301efd880b41d39d0000801af2000660803401044b5480060880fab000028808404a080001008000610821a0800228ee0c0078080009d080019102240d0094035e8c000208013df014b4081180812ccb0000f0807a080066501c02481d808211030002348024084b67100003c801208000950de00080028b2a5400160804339054cf0802a,
  0x24acc00344c49f4001ebcd828007828a568002411cbb003740800ce501b2488048b68f180028080050905a0a88036cf64ec002a080060d0ad4a8801408008dd182e008034097dccb000018806e080189d13d2ac804c081d44900069c804a080a46900059080060800755002ce48082023580003208d3d4500001c80040805e070009e48092080055712b53080c40803a79037308801824ead8006608023270006cc804a080293f05fe18801c0a43a005780800d8d034790807eb7e00c0034909da4000eadc5d000580801bf70b9b8081a008000c70800115044a410034080015d06d038803008009fd007ba880320800cf126ac94803408013ff003354805001daec005a08e4bf900002880720b923c004008002a52f6f94804a112de0002808009f73f3a50804e7ba8cc00f0084c96300003c804e08006cd008dd8803c080429100048080500805f950259a08006080ab5b007c1c801008005cf495f8480d2,
  0x81ac29001c1080160ab487500000c800608000e308001af029659002612f5b4005208001eb080045d009d09004e08001853f3ce480320801d09027068804608028670bdabc801408004eb0097c4809a0801931001080801a087908d000044802808000c70800239027edd00600802b9901b714805a331068004208000f1644d6c800c829fd4006e15d4b0014208459b90001bc8330080356500189c802a027d3800d208004e11f6374803808a915700001c82a4081a2c00620806221016b28805a0803b11000554806c07538c002808006838c9a9c81680802d1f00d6ec8018092898100000c804e080103d007740800c3dfc08000e818dec004808dd2b5000014804e1229e0001008000a308000d327b94100120534540008082737d000514803c080120d001b1c80900808365008924801ca6e5f4003808006490030ec80040813b110001bc803806765400400800a3d22131c802408011a510da3c80020813a2d00057884e0165c9800cc083f7b70003508012,
  0x33528003e0801f7b03d90c80c6024df0022c0800b8d004938801e080055700fbc480141aa53c00543c4744002e171b70001a081a099000aac8028029304007402f684000a08534950000f0800808125c9002500802408009070356c88046080088309bd548306080005902952081320807efb000444818c259c5c0096057fa8002c5809a0001c08000f108002810179b900020bc7f4005a04b0b000244681d800342000003080006da94c8100269ec834001608003d10065288024080696b0087c0800254cd4c0028083964001408158930009ec801623d6a80092c18b2c002460e87c00060c5120005a020b3401f80dae3c04fe080641500380082880221f0003a027f3c003c08a8cfb000024800e3075b8000a08182c5000234801a08012b90d55e080780371f00004019f980012a34a6c006211f9c00018,
  0x80477d027768802686eaa400ac05c88c00c00801f9905286c808408007cd007e9c80923013580192084dcc002808095b70023f48038342224002219c1d000120804603009f24801e08004550159f0803c100049300c738802625ea6c00c0080045d0109b4805213a9b800482e4da8000603834c000808000c51e48148016441e70001230615c00ea080244100310880b614545c04aa081b57d0003c8802e08029e9001164800e0800f31007700816208044db00b2048042080d1d7000968804c080024101602080260893c3700002c803a080006d1deb60803eb741b4001028395c003208194e30003a0802204f80c00060800f072943f080a20800a39003c3c80a809717c002a0800655003d6880b6080052700335c804808005f388927c804609576000060800b2909d224808408092d501106480480800c07003234810e08020b10139e0801808001c101d9d080d40802f270013d881d8,
  0xa84d10004a080079f00499c808a0800607084418803a080059900b4cc80485f94fc002a08000e308002770219f10002080044f0054bc80a80807e4100d4cc804608023b1000990816408083b10066c880fc02b07002dc4404b802280a0024f000008804c3482d00030080151f02b470807e080008308002a1032a6d00180805cd100728480ae3b3c280050c3f098006a03158400720804465003ab080300fab900048080025f007320804e080a69100da3480c207ebc000040801ec700b148801a01e9ac0042080009d074e0080580800191080076d00bbb1003601b48c001a4084700004080284901b5b8806c08050fb0228308030ab40b0006e6e359c005ec2ee48006c039300000c08150610008b880f809675800183ba24800107d5668009808005a700f96887320a682c003a235620002404b6d8000208029870814fc801808073c10091c480040592bc002a,
  0x806a9300703083de08039010268cc8004040c5c0072a345980006080f2a7000f0c801a05f2a8000408038d50091e0806008000890ae06080ae0ba474003c08024df09f87c80260801885004b80803a08010c133309c802a4467d80236081d7550012a481e6040180003a0c30fc000c1c890c004a0335200028080614b002d3081500800133018ff0806008002391d3fd08026080021d85e1f48040a77a2c000208001b70a0ae0801c0800dff1932a88030080020b08002510513d9001e080202900189c80d4bde5b4001608133c70000d88014080629b0005308078027f20014a0302a40208080c9eb0007748026191ab000240b4dfb3000008813c02925001b8080480700040083122b85a4008208002f9080036d01e7f90008020098003c080016108001b10d3571000a03210c0006d3a070001808000bf4554008066080014b2e953c8018080082700f00c802c08007eda396b48052b84778015c,
  0x80281f044cc880040805989000bd08060023730000e08080210030f480720801675030dd080060801cf900172480220806f530008a0805408046f900508880b6102b2c002e1736d0000e415b4c001e11da18001e0af5340012bec4380048178a38002431b32000160800a812d4854801a08021950036808060080045d006940811832529003c60d8c0c02423b138000b84f9cb00048080018d00b580800e080a39f00050c804206502000760ccedc000608000d308001990527e900240848a87000360801a08002bd024644801604a040001e0806db700063c802089255c00f4080075102549480020806947002fa880220364bc013437244c00100961cd100000c8032080425304dd58800c0aa4b0006605ecc40042d298c001f60aa0dc00fe310fa8000604bdac000a5a80e800681039b8012608001af080037100908d0066,
  0x802273010c58805408a3a9b000020808808004bd004ad0801a080dc9d00019c801c024ccc006e022d78016e0800f25002914821608000c5080019102fcc1041a3d7074003a080511100142881400691180102045e4400180801d71008c6c801c080016108002330167c50002080af9f000218800a28248c001a0801ba70027e0804608023a7077cc4802a0546000080080060d0cc50080220800aa90137c4800c080024b85088480060826fc30001688002083801100061c80527843b0004a082e8cd0004b4800a342a68001808956ab000108805a60f2dc003c080005308223c808008002a1019064810c08000c7363d2c8020263be4003a5575e0005a1108a4006e084646b0000b0828c080048109814880c0211d280140080047f90989884f201b3ac00a0085bfb70001d4800c0801d41016ddc802a05c688001ad3303c000608008c30034288010052c3800182e94280090080a3ff0003188020,
  0xac14c007a0b46c800f6085441500006481b0cd68bc0064080bfcf00018c803e0804ce101e4488004080044f7bf5a08018080e8db001cb080241cf21800060c2f0400060801e890852f0800c08317ff0000a880300800829269c8880085484c800280805d17000408801a081911700163c8022360000002a08002f500899480b43d42bc006c080cb7100017480f205403804c608007eb004f44802a21f1c800a40800065080015d025ae1003435c5c800800896485000058800668bffc004c0800617003264803c0814d55002c4c803c6f9654004408001cd3033f480660a9e70000a038c3401200a4c1c005608276f70000d080240801b4103b3088012558b5c0018080073703a7cc805808035e705c9f480180804973039c84800e08000e3080068301fcb90028080118300dc68800644edc4004e083519b000180804408a5577000028805208000f1c77db4809201b79000660800463004b64804e,
  0x23d54c0060080072722e87c802008017c9000db480060380c0002201deec004456c23c00ac080035500ef7c800c080130700d3bc806208000b5080015106ea410010080955d00b2e083ec70ea4800e4397100000a08024cb0204cc801208000c50800377035aa900600e8188004401bc800012030a8400b807afdc000e0b55b0002e0801e8f00249c80260802b80016080207d000ccc802c04fc64001808000970c106480580800a4902b3a480e008a472500002c805e080753b0063788066036f9c0036973590004a1c211c004c8e35e4016e43e798001208281890003b4806e36d798003c080c221000b30800a0f74dc006e08020e303aba082520a1d6400e20804faf0347e8830271bc84006a788e20003008001a5009c00803e08184c900050c802e03a548000e099c94008a0801aad00be888012dc0834001c08003d105298c8018,
  0x8002f9cba3d880060801a3f02364c8014081482b0000f4802e080008902fad88062063a6c004208905d7000020807808044fb0178d0802e13152c04e208000d3080014b017c3100460800cf703b0ac80180807f790080dc804a0800ceb01dc00801e0800107012ae4801e081708700140880160a0d84500000c80560807fcd000f50801e0800cb300116c80643f143401f42f42840118085ba930001a480360800a630171188056080247f004e3481420275580006081a797001d048014080109d02f324801608027ef002328800c58ba80000208005171e6a34803c08057af00dd24803a08faf010000308012247aac0002285158007808042070009b885e2083761b000044800c0805a110008d480520801fe1034278805c0802f830005c08042094106500001480160802bcd0385b080300800815003cf08008080003d07df20807c080ea35001488806608000610306848018b25b1c02ae080ab07009ef08010851f100048082c94700012080244a65f80006,
  0x800a49003f90802a31887c004a08006d3007f88800608003550094b4800401ba8c002a025da000260240d4009a0824eef00012080928a3e84004c04c7f4000e082c51300056884d20814fe700015c806c08000c703d2848288080a0b50003b4803c080490d025074802c08016071b773c805a54a82800840803a2b067c70801001f3b000800b44700006080a5e3002f748040082d4e100059480920818fdf0005e08028551b500018080010f020520803e0800d8700193c8030082eebb00037c80b802841c015208000670b27f0804e0800e8f02284c801605962801800800551013068815e537964014a12779802e0047ce8004e080088311d3cc80320803c6b00cf9880a60804c55004194801a08015110635d880480591080082082461d00072c80c60771780026030e24000c0800be1001a2c802803ba2400140c371c00482ac5140006080364d0655c08004,
  0x1b2bc002808038c5002244819e4903c8010421215000a66ac7f400cc01a42401aa0841d9b0000d880e408016f926b950801a054d7c00060800ae5003c108036770f5c00520800013080078d0bb081000c0d822800200aba52b000008804e06dcfc00f630a720004073da60006e0805b250112cc803c080dbaf00190c801c0800a7b0049d480140a445c006635ee2000e408000952c5e98814405aef0049c08000e301ba68803c0491a00038070d50000a12af5c003c0856ad700003c80aa0804b6d0009b0805a08020ff069eec80280800cbb010644801e0800a9f00b8b0806813f640006a08001af0b690480144e3fa4000408005931b0a7480181000043758de480ba8cd078000637b7d4004e08007f7461f1080aa02406401062f78d000c20804f0700799c8012058be800064275bc000411fff4003003726c00a2,
  0x8029210261b8801208001332e3a44801c0802ccf00468c801808022e1011c94801214f77800b608013df01b13c801008005cb20f6ac800813a3140042080122b433c78800402676000c00358e00008077cb0000a0c5cac0072091cce3000048801e0413c400380887e9900001c80220800a318c5b78804e08001eb007b0c8002080010124f628800a3c1e9c001e080023308006bb00c439003c0800097079b008042080629b0027b4800e089e0870000e0800a08011f519ed74809c081395d0009e4800c444c9c0048080306700141c808ab1bc2800d40820b69000e90816647052c060e080035908005d1004ad9001e1b8974001c0c69540002c6b330000c0ed8f8000a08000491bf174802608d9afb000028801214dbcc0010174624004e027048001208000890800199019f1500e4249534014402b0ec001a81b8d00036080068300f70c807808002410067e480420800dc750fb308006,
  0xd1ea88002408045530019b0804e084328f0002ac803208026b301e2b0808206917400422c46780048081dba3001068806e0219bc00041dc3340036080073788873880144580c0001802033000ee080051501b9cc830e080006d0796b8801204abb400a8080510b00077c80640b2a7c00920691a8006a080003d052ecc80b6080289f00a2988094080052953f4308360901bf00008080079f00d000801e081ee95000074802e061f68000202c1dc001c0801bd10044f4802005c15c005e0801da5000b10807409339610000288072080468d00194c80064022980004080329f06231080069be68c004a081f8410001d0800408008210b42e8804a080058f003cac801e2c58b800426caab4000c0cddd4010c01c59c00960826cdd0005588032b8475c002a98c9c00238083fd0000208055270024f4801c636e34008c0e393c05e2,
  0x8023c50a46288032b5e1040082080006b031ce08368336830000a080d6c3005bbc805c28eb0c000630bdf8003c081f6270005008046080048b020904800c08001250800151039205003e080046304b520801ec98fa400d072b3f400140801b6b000f5c801c08006df0800859002f1d051208000c702a980804023c70000060801aa70009b4802c08001cd080025707a96d001e0802cef04bb60806a8ab514002c03ffbc009c97ad1c00363604900012021d7c000c081275b0006ac800a0287400002037594003c0804511013d74803c01eb24000608000b502d8c0801608419d500008480740800dfd0eac1c806a0803ba7010398805a21bd5400d89ac73401521c919002aa05150400e6080316d000d70812679be8c01e608077810004d8803408012c103e730803c08005ab598f38800807f418002a8be4b4001c09054c00200805c0f000284804c02a96c0096,
  0x802c350021f0808608172e50017a48042a4f4a0000a08031b100153c80720dd868001e080224b003594807e080ef630017108104080b5730008788004080bc6f0002a0802a08001255aba54832a0800f25016698818e0829cc0172093af5d000018800203640c007208000650383f0804608005cb00bdfc806e080060d0026a880120802fdb01300c805279aee0006247230c002e0800137114fc0807e08052db00aaac800e0804031003b18802808095390002b8800c08000c705a3c0803e0a56dc000c4c7b340022080044303ae18801e15ed5400561ae480023a0857f4100013c80ea3b3438011e27fb9400060800047122af08054b49be8003808009898dc8688106043dc4039e0800cf1002db080ea081437d000c34803c0d8f340010080081510d46c800c0825bcd000294801208003712885b880380e7f08000a080399b002034804208001eb0cf4e0802a08010a500447c805c08002331953f480a6,
  0x7fe92402cc080cee70034ac80360806241000800800c08045ef01c048801608712b100002480500809a6100028c801608005778c8b90806808008ef07e9e08018080062f018af0802e9d32fc0018099df8700000c8008081432700067c805e031ed800320800abd320c1480360800d2d03aca8800c03133000120d37bc005e0803341021c90800825e040000a52937400440804d3300115c801676405800080531c800ae0800e1d03e654806013511c016c4fe2c4005ca8ec540498065d4c0064356a9c01c4080c2a70024ec81740814c6300056c80644a337c000608006d919f500807a0838c9f00012480161f1ca000064c49c4001278a3b0002a082db650000b4800e0860c000580d8030003e16c37c00240307dc00040c41dc00360e4ee80036080c29f00048c80380250fc011201a178010a0df22c006a,
  0x801933029794811808000df24e12481a6487c700166080ab73002a8480260807f13000d48805e080011503cdec802603bd1000ee12b22c0036176c88003c080035558a130809e01bdf4003a0800db76d7f4080300800685cbb9e0803e3b64740030d899a4003c0919cc005e08313ed000270800608010930019bc80181063a40002844370001e0801d750d6474815a081306d0001e080bc033ea80522080337f001ae48192087e7d3000040801c5012280098d858e8009c7af8a00058080652f009690801e0807dbf00894c800208005db006770803c080069d8eded8801c01f5000054178b780024080019908002ab00d9b1000c080134f02aeb8800c080001f2c1a20802a94f26c003810fc34004608008ad0568b080020800b5d001ad4802e032430000c0814563000168807a06e72c00700b0a24007406782c0118080020b050ba483d208082430014b881c2,
  0x800f4f001f14818647d21001a608087850002fc800a07cef000a8080ca69000fc08038082255f0004d0822808001b1555500817a1369dc01f606126000301cb5400002080116900b75c801e0800049042b808064a5acf8000e0805cbf002cfc8058118a1c005a080074f11599880140803a510006d080a60707ac001a08002a5064b50800a080202700eff4801208009fd0069a8802a080444b04adfc811608276e30000e880e208001f306515481b8080024b3b429c811408012d103eefc805408003fd003a6480a6026ec800300284280110083a27900021880b4214be0004208012fd014014822e0802eb1046240801665c73c001e080095907582880181543380014026600001c212d7800f20d265c005a409af000464ef9fc000e020048005208001cd0331448048080b63900105c80ba01e4e001380805ced023eb0813e0805273000da4819208008270282308002,
  0x8247c10000c08050080097700bc6080f602ad34006a0800191023d6081341866f802a60803491011e7c82b008064670002c4805608003b9007d2080460807e9b00a464803808be71d00008c80580198cc000e055c18004c0814b1900024080380c83f0001808000c126db20802208002b30fda7c801e080015d03e820806250d76401360848bef0000f080f80800f0d00e2008010080006b02f1608068080a81d00053080220561b400300800dbd01359c803e080c371000fb0804803902000c40800773039918803c268c20004e0749c4007406431c01da08040670016b8827c026590026a03cddc004e0800841006040802a080481d0172e480100810cb700402c802409b90400184e105c000e0801ad5000cb8800a72e2ec004e02c26800ae835b540008027b44002e0802e79000540803e7a3c44001c08047170127d48066cde2400084089518f000018801e,
  0x8027d1001464808609b9e5d0000088090080ddf5000508807c05f3100048081523b0002a080e6080028708002ab00a33d008814d17400620885189000100807c02b308006e214d4402680800e1d001674834e0f39c00086080c6b3000f4c80d6596b98004e0c015c003e0813c870001f0803408001fd08003e5024469000e08001b701a2e48028066bdc001ec9006000200801e25000aa0800a01c50c00c801b4cc001e52d8c000c008048cd00bec0800a0807105003894802413ea2c00a46afc7c011a08b765f000098801e0805dd7007d2c81c608021f50020a08074080002b0b2d0882340800fb511537082bc087a4f1000198802408071f500039080720800241252fe4803c01dbec001a0806e75000d008004080a8c70064f8800c067f20000c08048f70093d8806e210694006c5e027c00701d43e4009e29100801540802441088d108002080c64f0010dc801c08003df048774802a,
  0x8005db016fec8062080c97d00019080d07b19b00392083efc300016c8010066a14002408030fb0094148014080109103313c803c06166c000a0805d5b002130803208011ab05abb481a843521c002a01add800b40800f3101c5c0803e0864009000074802408003d7120db4804808005cb0055dc801c080060700a9a4809608016af002b08800208008530023b4800408130910003e4808a080022301606880fc08002590281d080d80800af3350ac0804a3a3dfc001008004e1006fcc8008042ea400f40b8794010e09187801520804807011c9c805a0800257080052900afa100040803db500685880506304a800f427ae30036c332b0800081257f800a01250b8000208010af0c733c802e082ab1d00007880b408006fd017ca0802c08017270aba58806008009c7c87148803603176c009008005db0d630480c0080401b007d8c8046088ef000c6082b0850008dc801a225490002408089d1009f88800a,
  0x802e6f005aac80641144ec002c07e8fc000a18fd20001801cbf0005040933000fc08010870707f8808808000d3010d888098bf31f8001c0808bf700aaa0804808017330081908122709f0c0070080011510c17c801208cde770000488074087b66700002080ac08012c1370ed880800851a97000238807008006df0129a880540800e3b4aa54084ca072efc00780820e1b00008c8028080033d01a52c80120b1228007406e4a000400800abd00372080024aa4ac000a0b0748000e082fce90007b4803005cac40030080e5930001cc806608000492ab3608030080062f1e8fc080ee08a225700009c807408009f70979e4804208008bd00575880121d0f8c001023c19c0030080068300f174801ecddcb800140800ed500cbb0802e02db4c0086028f48002a02839c0196080e71f0016088032284bdc001c6f375c0006080472900846080421175c40084,
  0xa8fa20000e256204001c0800c61014d248062087cdd700002882fa08056ff002c4480704be9f400a4965e6c009a08000e5014f58803c03498000240a294800200800013080004353c9390064080025fcec7f080a80800e9b380a60810a14a2540028361d04022a0d8208011e08297d700035480360800fb303fa80802c08043f1006e18804e0805a170235b4804e082c9f50000d080160800c9d138c9c802a080092b001a70803e0bc0f0700000480dc080006d2a59948122081165100015880b201dd5400b0080041b0b5fe480d6080215b01b528808009fe9800ac0804b8501f2f0801e0803599008094813802b1340072020be0000e03108400480cf02c00960820a8900012880e40800a1f09d600800c2d7ad800100f868801c408003730c68c080ee08021c1077394805a080546102085080a808006410161a081d6081089500049480220802dc5035eb081ac329d0800ae08040eb03676c80b4,
  0x2a68c00d25a7e5800520800407010c8c804a080281f0023e081f004e300040208a476b0000b4822815102c0042450558001e5918f400025be848002a080370100eb1c80a808036ad00ef9c803c080626500b89c801818136c00121029b80052144ec4005008582290001dc802e0aac58000e080ca550013dc806c08000d30cb1a4803ad65ab000440808861000b98801808004431a00a880760801e71002364806ec1a7500004085a48100004880083998c8000602e96c00160800751003de0806e080c1810056cc8102080cf650013c080cc0801f7b0731788094080102b01c20082526973ec0350083295d00056c80c01b10cc023a0800f3103eb788004080017b2172c080140232b8002a030c8c00301ca134002208170410007208008080010f49cff08076080f4c00180801087015f6c800c08005cf05f5bc801e080009d27db60804a076b1c0016,
  0x808f15004470812e08029ab01033c818c03145400f00c3dcc00fc023b0400481c94fc017a7cbc80009408181970026b8810a03ffa40010080d19500012c80120803e63008d00805c0801cf3000e38802208005f30f315c8042080028300f78080480f1a10001a080c4f7001534805e080af7f003000805a08007c9008d3c806006786c003204581801144000002ce7ba4c02e080291100317480c60800dcd01bdf882bed02c6c01ec0803d910498e4800c080badd0015fc80383c4844000408003fb031ee4801a080000d3e800080480a27d0000c1ce1d8004e15f2e400a065f48404340830e41000674802208003f164a4308020021cb0001808002cf0320208004080a09900d128800808001c1190258803a080046300de54803608016690320b8806e08018d70430048012080946d001bf8803c050c30000408a37890000a880140807e7d008240804e0a29ec003a024270007a,
  0xc8bfec003c3ccedc0050cbd724002e080008b121740807a1967540066080315d033c80808862b83000b4086776500007880300803e570188b880e0021268000a0868afd000054801e5f08f80002080824300045480541f95ec001803702400300800377021c8c801667b69001a008008417a9c30809a080a5f70001bc8008c2cfa406c61a486000246858f800840805abb0006d08010080d4270010b0800c01abf8002ad2d02c0020080038b0763b4804c078d5c0012608c28008c0d3b500018080889100530080120550b4004008058270005f480541a08a4004a08000a70b512080340803d19000678805635c53c008e0c9b7001380800eb94aa7808018bf3d90003c0800bcf01df28800c03264000260edc1c00a2027290012c12293800c6cfa5ac0004096cd1100000c806c080538101bc9c810e,
  0x80013d08001bb06484900ea0a1715f00000c829c080e58500092c810c08c49c0252053d30006c080609d00178880200523d8001c196aa0003208004d50c4624800a0805f650011b8803e0c926c0006080006b086920801e080109300ff64802a04c190006663ee3402021c6c8000de08010035d34148032080159b002c60803c080029308002f9005619004803d378001e08d5b7100001c800c03804400226258c000420800dc90071dc801466df4c0036100008b13877880be0800161040e3c800c30ab9c002c08009e3001f3480a6c0e13000c608001f301d28c800c04a3940012080891b003918800208004c709806c80340800e273d1b4480084972e4000c082f1cb00019c8088080138100d104805604fbe8006001b8c8006c080092306a64080d808016e5118f3081a849f74000ec08461a5000128804e524fec03ca083686b00058882300aadd0b000008800a0802d8900d6148048,
  0x80007f16309880141c4ae000421848c4014e1a2800056a39c2dc0014039794000a0800a7b00b3d0809c080492b001c98800242aa14001c70deec00b60206b0005a1e6f1400068ebf5000180931a00012080084100292c80162895f000080800025062d408072080e72f0009a480d2374fc8003c080015102f54080400c2ac00042080002905f2d4808c0803bb700158c82b80bdd1c003c070c24001e0e7b800028080015d080059500f2d1004408001c1083c6882ee31294c004208066b90069f8801008121a5000d98802606acc400ac0ca29c0002084aecd000080801c08000a7080018d04c8d9004eb9702400382c2b4c00826a228801b80b6374900000880b2afc23c00320800047080033b07150100100472e000966ba8ac0006080cb63000be88018080089f1aaee880202d5c08002279da3c00240800925014244805a,
  0x80098f0029588026085b96d0001f482340800f0d24547c849c06dc440042080015b0a3db8800e08011d701379c808a041428006608558c002e030fc00066d476cc00300650f400360811bdf000498801a02cc2c001e0a90d8006412a110000c0801597269538811a9871ec001a0800283080047f005e11001e01ac0c000a08000b5039c608014080122b012b38800c109de000b208098b900021c80440820f4d00039480540221d400640800241008724804e148ea8003e02baec01cc080015b08003d701e955047c08004450068ec80161ea1700032c3ec2400b404b3440016080933d00832880a8080020950e9f880080800bb70034a8801e08001010283ac80580800329009a2c8002066ff800541bed400022080014b011e5c802408029870207cc80ea08000b308001eb027ea101bc080015d0653288032086774700003480940800ab540f70480480800529018dd4801a08007c30e22c88028,
  0x802aeb01193c8312080015b02bed080404c98900006077934001e01ab0800e0321148004c08011810011d0808008033670026f0808e080a6c1000c6c800808089c300043480060800259055198813008000c108003f102455900a20801d9f01eb7c805408001b10800209025ee500240487ec004404bddc0006080051500c130801e039dcc00284d3cf400321654a0001c03f7980024080d7270003608006080c635000a5c8024031074002a0816a8001a01d15c000608026c3009d8880102132e80048076698003066b1d8002a0306e404100fc89c01840801ac902f0948188116644026e080009705f100801a583874003408012df265d4c801207a1c00014100000b0800067a5c969008a034004000c0801ec700620c80360254800004080a9850001f8801e17f784002a080634301d448804e080139d044e8c801868828400e61f3a300064,
  0x8f43bd000024801a1d1dc00030072be0008808008bd00c81080c2080022d015b14805a048b08001808032f30697788058479028000e0803cf1005344802e52bfc0000c08013af003108800209c51400b808005cb0035dc803608443f50001f8805a08008e900222c80c098931c005401eb4c016a2c8c88007c0800dd30067e0822408000c74ed618800c08007d32744c0801e2475f4002e0800e7d061968805008001b700a988804608002772e46f480200807af900220c80420801ec1000b98803405a4b004d0080e96900011080c608006a12e7b9c802808000bf0813e4802c0800265069a94803a080443b000b28800208034d3013dcc800475470400ae19236000486ba150000e080018d01dda4803401e56400020e0d2800581ea938002a078dec002608113ef002c38807c080925700d8c08006080085d00d0d480321ad3d0001801b520002e02ad140068,
  0x3b4f30001e080083319191c800627a128000832d0c80034039d50010e3e934c000e23ee68001cd3caa000027dca7c007e080032b1c17e08040080015108005110103e100ce0eaac4003a8774d0005c08005770b9c08802818b6b8006c080025f01371080380c5c0000360ccfcdf000004801008005156d4ed4808a08010c101bde0803c0835ff5000048818cd3bb1002c60824f6500009481cc173a9c015e01b190003c081e7010002988040ba5c580002027ff4003027703c004c0815a5700129c809c080125f0bdad4802c080043f0e5964806644a5200004d05f7800da07237c000a080275f0042f0802ab4fedc00560a0e100004080016f13072880e603973c002e08002f53728a083b608001cd00ce2c80d624af08047cd814f00006080224f0192ec8016098328001e08010870275c4804e0805e2700b2808006,
  0x81095b000278804808f4f80030074bd8007805b448000402c7c0009c0800097019f9880320eff5400160811dad000258800c080042505c2e08030080028d014a00809e0801a1100f39483240812ea5001804845c02bc94000c080949f001e1480126a4e18005e01e93c000608001b108b8c08018080118d003c90800c080079f1b9b28803c08005e706fc00801a09a61bf000014801c07260c0020080490d0074cc800a0812e77000b40800c08002d7037e78805a044604009833f92c00be08009c7003168803c080038b02bb3080aa17711c017a0801a69000e68801c0806bef00c7b0803210d89401fe080029506fd1083fa0808cf300078c808408005db0219e480266184e8001617b86c0192080518f01c9c880300802afb0007f880080411280042082d78d00079c8040080003507dd9c804a080e4710010308058631320007201dc34004ed17a20001a08032e9000734802e,
  0x2be408002608000e90279948010080243d034704802a080010f1722a88012b8991400380801d870ff0a48022080195106b91080143d2c080034081284d0001e0800c1dbba8006608001c903a82480620fac880384080a8a9000d108118144fc0004808007b53708f0809203154c011208009ad006b88806008047b1006798804e08000fb09a974801a080166f1538c8808808071ad00151880120808c5300b544805401df0400141af4d4007e0800d8b5b7e88804208044f90034f48060080020b03729480cc0865c41000124804c088523100003c81d60800e175435f880340804c1b01c7708066080002f0bea0480d208002c5090960803275e69c04a40a646c008802502c000e4406f8000c083ce990001708040080ba7f0053d08048080091d002760803c08214c900007880800804c4b022a78800408056d502bfe0803808004cf00fbf0804c080073700c888802c080175d019a80806a027fe4001a0817df100188880a8,
  0x800c83003a3080ae080bf6b004f34802802c94c000cac29fc000c18840c001a082ef5b00020080540806c77008e2880660c112c001c080af9900069c802601fe28012a2e50b40104080a6cd001124833a13cf38036c08004cf0088e08048102e7000a8080002f04d5808032080019101976c8028135f24002a0a5108007844b248004208012bf002c64803804d7bc0010100004f1371e4800c01cd94000801a20c004806c4840006273b3000180800be9001880801e1013d4002808045a3002514806205d610024c1045a8003c0807dd5006ce0805e080095f006954807a0803517005450809c0800eed004ee8804e27a75c0264080283d0008d4821008010390319b4807e052b2800be08011810028bc803c08050d5000fe4809203e620008208002c5006504806e08054e9001540800a044994003cb424cc000c081f9e5000dec802a,
  0x8024bb01933c80706f7dc4001e0800427003e70803608000e37a535c80d49252d400e81e5cf400508c7fc40058080007107d334c0660804c07000450804808044d7026dc0801208052190002dc804e080003b0d5c00802c08022f701052880ba0cd42404bc11148400de080078babad0080f6096f15f000014803c086267100008c8028092053b00003c800c37d634005028ad040016080008b0d2888801208000532332d480306618540020080215b04be2c8060806354001e143ca8002840a02800061e81e400ae4c7b50001808b140006608016e5000d44802c0812b8100066480820b4fd8004839c768001e01ea14006c08012cd01c38c81ee080026503683881720800b9b01700481f20fba9002e408007ed549868802a080295d048b3c8048047a1c0046080095501d4d8801205a84c00c630d158000c0800e3b02991080060817dfb000144801a,
  0x8005a74ac90080de01f94c03181f09040100080008b06ee7480b608003df004738806c080067f0055f0807042c990000c0803167003b28801a0801b370010cc803a080e6cb00051081f4080055700c128831c080011901c29080080801d990a7f0080301cd72000160806d9300a0d480120bc610000e08136fd0004e4802e08007e103fc788012098d7d500000c8018d39734002a0b01f0001a080d6850003ac803ca75e2c00161dda3800242a51f0016a080d84d00213480dc0808f65005d0c802c08023dd0887e4801011db04006e02e9f000ee07de5c00720800e091dea108044080e2d90049488012538fb4007002d474000215e560006a0896f3d00005480c80816da700070c844408001990104b48076080002b080005906a8a900560805713027d9c80580801e2503828c80420e6598008408003a12d9ba08080023fe0016808004bd0ab290801008001cf032c10803001ecf00032,
  0x2aef0c005a080416b0006a0805a08003cb0234f48024080204700160c801e0b4518003008bef1b00009880780a8ce80012819c640030080226708caac8048026714001e0817fad00011880340197a0002608006230420a4800a08001190198c080200b8280000c0aab28004e1371d4000c580bd4001808017d51258248018043394002e22dbc8003c0b238007080fdbf0004208005fb063da4801a08000fb091d48800408002570f6b7081f802acc0004a081aa070016ac80240d57ac0054080bfd5001714800c0a141c004e08016e5006958801209f8bc0030080c293000614808e0800a6165e4888036080149f011d9c801a3678380052080006105a18c8014034c1c000c080590300540480040801511239cdc806e040b80001e080c45700014c800614bf4800460800edb07e21c800e05c51000040800dd50078a8801a080061701459c802a,
  0x85093f000128805a096a1c002a01d5600076080092fc2efa481d60aa36802e60800f31040bb481da01fed8008a9a63a4006008006cd00df448270080009502112c80200800a971c12348046163b7800063eebe4003c0832d850002948008411a3c0034080fdb700300c801e0800bdd0ab810806808806f900008080069a6fb4002208109d500189080260c2e4c001c080044f003e9480480800cb5014bbc80140bbcac007608000a304e5e880e6080020b00dbc4804e0803b7b000a60800608004192ea2cc800a198d800056080107309f434807c080009d02427c81aa080010d06c5e884c8082166b000ee882880803feb00ca38804216f1dc0032082cc0b000400803c4dcb18002e08005290c81848036080042d0054c0801e0801c7300342c801a082b1a50000b08004080021d083f88802c08004491f81d0806c0d1a88001801e158002228a364004a0818695000a908030558a70004e,
  0x800e2702466c800e080001d08001fd083711015c080365906f12881601bf858009008004bd012678802a0800e1d04db5c801e0ab79800a20808461000ad480500416bc010002b0bc006e0ae43ad000008807e80a6dc024c0bbb3c70000048166c02178020008008f5003ec8800c08011ef03a3d080060800a9f001b948034080076d0023c4800c08000a302651480560802cb70b7688800403d41000140800bb7001708803a0e3f4c004e0360d800b608265cd000464849c0801813144e1c80420c9f30005c0528280036080028d0164b4802208001b702413880b4270d20006608000650800593037c45009808058a3000a7c8048021dfc00f408001bb0800233062acd004a3057f8008272f7ec001201d3d0002a0801bbf00294c802008050ed00032c80220802141000f488020080543b0026988034080b6b300075080380810e2b000e80805208002b34b0654800e080015b03cf40808808002097633b080180800ec3014b80802c,
  0x8020fb011528801c080021d03eeb08020080051b01457080948a6b580174ac4ca000c80cd790003a52974c00ba02b93800360d1bbc005008001390800239012e8d01b64b3890013008067cd001ad08030086a300032080074b0ae65c802a0803aa900f718804c106620002c02aa180060027128000c0800883003170802e08067ab000d8c8018080e2430002f4804208008ad7c9ce080481fca70004e0838bc00de08091f10029b8819e030204007e0806d250003c0800e0805989028eac80c6abcb08000a080065b3574bc801e021888001a4ffdb40004c8843400d20888a800f21098bc003a21cc9000ce0806317022cfc80ba4e6e8002d409b268018c04b9c0004a081afa70000d480666ba6200030db2b00002a08009430e5a9c804e1f75f0007008000c708001b70e2d110020917ef0003a080017f117aec8078,
  0xae45b000540754280006335f3c055c08019fd00b16c801403cf64001ca4d9e40018081929b000d4480840e9604001e080010d01ad9080240c3d9800140227e0003608001af06a0c48040080189d08165480d2080074f02889080860802e0103b0bc811e0992e8003c08028d50c0750803c0800ddb07a0b8801a08008f5002464800609d50800820b70840168bf070c002c0801b3b0bb204805855131c0038080db25000b84802803990c003e08013f901ce80801850fdd0004e019c7c01020373700036080b5fd000b44812a080f04f000210806e0a565c015a0800bb700c2a0801e126ec4006e080098f54ab5880160800a570288fc80847e645c004e0800949016008803e08a154008e080760009c088f68033e080a3e5000244827450118c00140800125025c1c806a1beb980008d75cb8000c0812fd7000ce0803c,
  0x1a98802f0976a98037ed0537400160d01100012080042d00e2ec804a08007c3080082900227900341ad9f00042080959b008124805c0801b7f0020fc80120800ce3602750800a08005290b859c805c0800b5d19e0bc80520e8c800072080002b08000a3b40f5500ae08018b9001bc08060080010d07f680811008001b704f6a08046546384009e5f301800040800b65019b30801a1fb02c002e100001372d200819a03e26c0190080402100069c82669c07a0009c60f5080022080071370a43c825a8cfc30001c08008f501f398806610110c000c081405300084c80e6080467b002978802a08103e500070c803a0b8500004e080002b18d56c806602665800506e7598000c08167110001608082046464008008491d10001b4802a08552ef0000888024080609d00ba40807c08007eb03b1d8807408001f3059f6081561ba054000608003290599c880c401caa0004e1a3eec001a,
  0x80ddfb001178801c10c0b000b6320624001c080e1bb00084c80420800955013f98802a07a1fc005a16530000180800c25003bd0806c069798003c18dc80004eb5ea1401b60816c3900088880f02ecc08002008011810011f880401d6298003808002a50a55c880822e3ac400140801e07022de4856202d828005605b894001001dcf400303330e4002c082600900047c800a01f3e000500800cb5055e408060080061118aa80800c080754d000cf8804e082d6b500007480340801c2d001cd48008080207d0021948042418670004c0801f1b0245b8801e20000053fcce48002080c6dd0011c880d0084cce70000788002080098900322c80465e0428004e0804f7b0004ec82280808fb3001e2480bc080020b06b404803054fe8c001008010252fa5048036945a38000608004bd003f248006080139d0ae7e0800eab8c8400a8080029301675c8060080015b0283e4805e,
  0x801c2b000bb4800a807f18004e08000c708004cd01323d00080241e40058088319d00006c80021004c8004658bd44006e0801a690056e080dc080205103400880c20956cc021c04c1a404a208029a70358688014080006504c4008052045d5c000608009e32c805080143c9928000a576c84002408010510ed2048042080337f06b9b88036129cb40026096849900001080240802669000638800c080048156491080b415bbe800180310e8002e08008a54080e480500f2ecc012a0800101446bf8838008003df009b1880221547c40036080092b025b7880b00e5f48006a045d2c003001bc3c00320800fd113b16080c0080ef950063e0839608018c1147bb4800a0806689000ea0801401c56800ee08088210012848036082e62d00027080122c2adc0014023e940012080074f01360080120a1b7c005407d4f4001c08623a50001a4804809645c0002,
  0x62b38005a080065308007e10026ad00544be9c40014166c6c0010080975b000dd48012080178d00198080140238b8000a08004550093b4805c08010690197e48070080a05b00105c83540826c9300014480c23980800042080188f000b8c801c27444c006008002410e418c819201c3e0004e08006d909141c801a0802e3700dff081c024fe700102080089f003804817431056c003e32360800180993f8001e084951d0000a4802e0b832000260807b9b018944800c17141c00060805f9900b630801c08001cdcf3e28808c2fc8a0005a080031d082c9c811808a4a40014056fb4004208007e1b60e7080101e44700284082c42300090881f20802405001ec48190052dc4006c080c3ef00083480260748c0008809567000d8233700002c0803a510030c8804608020ab067fec809c08007370a797c815201c7c00022080010d0609548008065a7c0018,
  0x8006df0101d4804008005937f712481b808022730268dc80d6c83010008c025618006c0800aa90082a0800a09ee4404505fd984009c08028bb02088c806e45b488004859b858002a036964004e3bd0280012080071f3b89f48052080006108b9b0802a0800cb301bcb48062a619f8000c08082fd0002608010537b40000e0597740004083923b000114803c080300100144c807808347b7000054813808005b301cb9c820c01a14c0024080157d066404800c0821ca700095c8024705fd4002a080006503629080ee0804e370077ac81821c4a50039c08005d509d0d8811408033d301a470802208016eb1634348024080004308000fb0e0fdd0012020340000c08e74030000188042080164f04232480020d3420001c327cd8002c094383f000010815c080368b00f7d8802808021c102902880060800aa9133be4800608bc645000030802c0803cc700bd2880100800f6b4ced6880800cd3880058,
  0x2f2c3c002864a2a400560802e570019c0804c1a34a8001e0804ac50009848012080055d00ae48801a01b6f4008e0800edb1b70388044080606b003470802e08040db00051c8032080064106e71080101d79f0002a129564001e080019923bc80805c94d04800b8bf65980006022b24001808024bb0e7ef4801e08003b31aac608060b92c20004e3669fc018e0803661023438805208177b50014ac806c080006508006f102441500204ddcd400640be7dc018c2403e400320b30f8001e36ace400160801253002d00807234cc8c00fe7351a003160800eed0103d4814c0cac4c009a080f281002b38806c08001af013f50800832a14000120811fab0005e48010882b34001242c0d800500802a83009ea8801608007c30024e4800608028610b220080680800ed14e581080720f5eac00181aa23c00b48d2a7c004808002b3006a94803c,
  0x8000c504051084ba080043f019e2480300800337011ab4800eadefa0003408029c30870a880080800463017c68800a080125f0196748032080aee9000830802808097cd010020806008001af033060803c0802b1301ac58816808190bb0001f880022489fc0072627010003a08019db000b94815e65d3400070080074f355560803808bf10003002db30000408001c108a61880320801bef00342482e001afdc00d226e140001a0e6e6c018608007eb001c00801c21592800260804e1700049c801208008591e76a880040803d3f001e908186441054002a0804e5f0044d08038140c80000a080c91f00012c800202fba800700801f97004f68800604c6bc005c08071c90070c480120803b230029e0814a0801c99000dfc81260806557020cc080d80800fef01973085b808005a71425a080100f618000c0080026b00ae0080120800259080036d011bd50096080006d023550801e08055e7000b0480080801f9100077c8054,
  0x82eb3100054080020800acf03d49c80104a2284001808001f709e4cc80360c2580002051d4c0001c122538000e31a9bc000c0cbc240046082be050000a880d8082cf80026086ec2700004c800c080a987000dac802808e201900003c80200801ad50064c480f608113170009b880220dcc5c006005f9640188080041b144cf4818a08156bb0006308026080af7500016486046b4d14001a105368008208292c001e08023c9000af8802a0425f4000c0800d1f3040ec801a0a4363b0000088060080c4370004588088080277700061880085ca898000a0803eb9000a74800e08014bd057b38804608d0e400020868a13000068803c0801021005db0802808035330024c0800e0fa1b4000a081ada30001b0802408ca2d70000488056080303b000cbc805a0802c77004a3880cc092d451000010820417da180106080018d04cecc801e08014b107aa00806208008e956f414802a0689d8006c,
  0x8008e10727748122080413f009868802856b51800140850e4b0001d08010080032b0a4370802c20996800700920cb50000188068085df9100024880240693e00082080894d00156c80745c7ac4010258c21000060809053000a0c8024250f6c00280815dfd0000b481ca080191b0063f8802e0809d15009b1c803698a690001a08004bd02b66c8022bf974800ae01dc4c007408051110095a480de0800049034fa8806408000fb0800241037f51005008018b901eeb082e6023b5c00305cfcc400c608002690790c881b80412b8008e58ebac001e0800f2504a9708012028f5c005008006d3156dcc805404696c000c08000650800329085055000608ad40003406ffa80026080122b0023b4801208008bf001fe880540800493003f4080280800b8d007f5080020801fd3000e14800a363f18001e7b480c002c52d62403e429998c03960801951016c9081240670f800e4,
  0x80329f004b38802e080033d9a8e7c801208020110411a880e6029e1c0070080113900c51c819205ccb805ca0806dc3001e6c8068080ca9d00013c8072261710004c0800ed507d3288020080109d505c5880360889cc002448e0540040099dec000e0800f670110c880460800557080055d00414d00064a571000140800bdd05c1288090218fc8003c06ad900024038968001c1a90100066d6ec240072026be000ea0872233000144805c07ccfc011e655d88004a58d12c000a080116f0140d080b00800a990052d081123dca4c03ba3b75e8001408149b10010f080062f32cc007e080099b039d28802a0395d400300f8f84003c20d3d40046080138b00a4108048080972500030080a802ed1000c6100008933170480b0477d4c005a2159500028080119b4b7140800804ad100012080068303756480580428ac0108,
  0x303440018080245f00b3b480283677c4002a5c4f180036080634302040c803208494750000f8801808031270041688036081dca5000254803a080260508a6d880c88cf528000a08005cb05742c803e0800f2500128880d244dbfc000c0e5a14009c080074f01fc3482d06ea2bc00fc08002952a0d348228080d5c1005eac82ca09f1273000008802808015170ba7688024a744b0004e08012bf089c94800c2b98e400080637ac0016080028d00a38080060d6e8400180803ba500a8e4801a080094d003e308094440b68001e080007f032d6c8006132060003608679c00c20800e57023390801008427ab00021080ae08008231c458c80024728b00010080004910d790803608007d300230480d20802e7f03ae0080560800827735f1480904f2cec006a10d6a0003003e700009808c9b0001608032cf004e24801208005512d52808018080cce900129080128e87d40002,
  0x802719006b2c801c2baebc0012080061f07909880201344f80016081fd3f0001bc80020805747002a38801008001251a2ea8808608005bf16607c802e0800f7f37bae080480652b0000c0dd9b8000610485c006608007bb007f20807e080d73f00177c839208002770946c08070883e6000ce080cea700080c814a08023a70613f0843217d854002e0801ab103d590800808001670145608040080013708007eb011ca10050022940003c223b880024080006d080013310d801005a08425e900014c8016080083300762080480802f27004e3080960801afb0679ec800c08005510109ec8006080007f02bd4080260826bc70000d4801e080049d71c18880460800acf41a63c820c069f74017e6a36980474020d300210080290304aeb0801208000a7033cfc8032385e280054080058f0050e0801816bb90005a08000c501c7e4802e08049ab01cda0805608983c001808e5e0500001c800443b2f4001e0800359747780801a,
  0x6f0b400080805e69004c84810c0803401003ffc8026080017f010280800a081dff50001bc80782b361400e60800bfb001c90817408002f9006e7883ba263e1c01e6080025f222c98805a08007d306007c81420365d000c006ae30005009c6495000010801c2a5868002408003293dbab08050081d965001730803408089fb000258803c08000590e88f0800c7a6aa8001207adb4001e3d80d800260804e5f005684802e080009708000c101b751000e0256f4001e032e580024b6fe30009a18edb4000608002770c4050800808004cd025220805805feb000540302b80018080016f0133c880849f55b000840801dc50582d88038cc63680016080040912078c83e008030010004cc81320800ed10017a883b2082bced00027c800e01e6c800240800ce500fd00803065642000100872d9d000180800267befc001e080fc79000140815c0de278009c080808f004df0804e,
  0x8022390166a480681a8ad4002ad6bb200028080006b080018d03af510044081bb090014088064080146f088c808104082747300035880b408006a310b37082be0e569400f008006cd04a5ac82a6070f48002a0800cc702cffc800401d9f4003e04a8d00066080900700523c804c0ec2ec00020ae3f800729dbf74007c080641500207c803e080037112cb9080220873b400f05a2604001e08066eb00fb1080080813927000160800a07e474001a0807e67000838804c080031d0e4a80807201bd74000c0863a850000b48048055af4004e0800e2f002f5880200ab89803ac0804c2d0117c0800c2b339801ca08005ad0034cc81900273b40002080175d074cf080be080d6a500071480ea0800b1b001b6081381a8a10007208001eb08a81c80380806b2d006eb4803c080982f0014b4801208000bf014840807e1706bc000403f90c0002083f16d0000c88016080475100e244800c,
  0x800c0b0075d8801437f34000520819a1b00009c80ae01d04000380800bcf00aa908028080202902bf808006081a9810007bc80a84fc2b4005c081daf700008c802208198650005b882841933a001500802d3b001280800402ec6800069b6ab400120f586800060811eed0002c4801a08000971c0fa8802e08000c104a57480aa03234801bc01c42000ee4588bc019a035b7000420d4f74000623b64000100abae000840802eeb07c1e8803e080051708905c801c34866c00300801ca30bc55c8032080821f0017208210080041b036e8080ac0804ed70046c8803626d354001202f538008a08024df0007bc806e174a5800ac083029f00045080da0802add03efe482d40201b4024e080824900027880040800269005df080180805563002fa080062585940060080038f004d7c80800278d4004808041f300083c802209dc800006081b0a100042c8018,
  0x27bc1803c60819cd300178480b20800e7d2fdc18807e023964000ea1fa5000781bb380001008019510287a0803008002cf036000802a85ece400140b4b74000a80f0100072130bcc008608003d10ad180804e23efc400840804b250014d4802e08003f1aaaa80809208012b9000c8c804ccdb0cc00f28b31e003f40800a63001f388006080080f00666c800c08014e700a7c4803e0801b47008b18802e081ff0d0000b480fc0d62e403c008009f700ab9c80620804d59002bc0800c05996800100800e9b023a48800e6b3d04001c2f574c0012050970003227596c002818cf6c002010d074006608104bd001ed080060800a930d4f3c8066080036d3da5b8803608575b90000ec80760800fbb064f20803e081c20b0000ac80120807bf1000380805a080b263005d7c84020800463150cf8800a0802c5706f5ac802a0e5920004e08021f105cc1c801808068c5013c148096,
  0x8118270000d8806c28000032000005846e0140020801949009c74800c030f2c004e20574800100858c1f0000d8801e080026900804c800218c388001c0802ff5004a708036114d5c01ca0801d35001bd080300927b8f000010801e6e6d5c00400813fdb000c548062080006708001cd063471000480f98800080800a8100bed8800a08005cf002cac8014080018d080059500a6dd007672baf0001808008a5047b20803c0800f0d045ca880622997ac006413b50400ce0802605015440818a080b6ed00126c818603db6003300960c00228ae37b0008a0ff0fc00920801999006098809c50fc80004008001af016b00800e01d584001e0f5498000608007d31f747c80240bffcc00360803c35010198809c0833e4d0002308004046068000e1a3d5c0010080bed9002394803c08040b7011034800e0800709043cb8802e08037a903fc2480500de6dc007e092fe000164804bc021e,
  0x98767400580800e27021bac802008000831116ac804201f7c0002a0800eb70431cc802e08013ff036390800e0530cc000a0ffba000240800b9b07f6c8802a0c54cc004490c4e4007e080010d08001c901e9410072080235903fa9480a20800d8501515882ec0815d73002640806008000a30800199018001037a41d40c002e0800925040650803c0c37f800bc0800df300124080e20824e1100017480061201b000260800dbd012964800c08000ad0800185295965005a0800fe901646880a008025270164b8802005df0800640897f000741b1bc8009a0820d4004e0801a350016f8806c01aa00007494542800b4080529300d6908030080015d10981086b803c420002408020b900079880920be3cb9000004801c3ae7d4000c08080a500993c803c0c2dfc00180828e050002f4800607545000140ac0e8003c08014bd167b10806c080acaf0013a8804e07365400a2cab9c800a0,
  0x33e58009c0800c0705b0e0805428f8d80026082496b0005bc801608016970857408062084ac0f00011c8016038c1000620402c4007608000a308000e330be2100263b02fc07961ad9480008115b58004003376800305cd34800a408028670005b0801c080077301af288002080259f001ae4806c08225d7000ff48066c52990007208008bf00d6ac802a08023c9001bf880180800301289d688010080565f000bb8802a0808e750004148066080556700085880260801e8f000b84802808010bb00342c801a01b7a8006696e3bc00167bf420001e08036530004a480205183ec000445ef64001a1ca0180064080001d08cb20812608019332150dc82ac3bf1cc03ea0801dd700175880680801c3d05838880100800eb90014e8801a0800ddb001aa48054080166f2cd1b4807cc388d4005c8eb37c0162081b1630016188010151d28002a08004090109d4801e0802ba30018a88002,
  0x59c04001808006f70d3164801208002f585f05080020806037009a84800a08070f9000cd880a807342803ae080089f002fdc80f6080ab07004ec080120803c4300060c80ded610a00008031db000065074e400fa080155f329670802c08001a503c6f881920802fc30005b4807c3af044008c1505bc006c0262c4002808002f900cfcc80084a65b4002a1f18d8004c28452000d2084362b0000e48002080006d08001fd043289001686ae6400260462800012080040734e484800608215470002508042081e77900017c8016080017f0269a0804203b6f4003608003f11baa10865602329c016e08002d7c1e058801e0804aef004ed480161b8040003c0800059b928d880480e4c48003805c87801200801b05001f4880540800ed10ad32080461000007ca67ac80300800c913750b4803c080013703e2ec8012080005305bea8800e080a759004b94801c21062400120804273046c208024,
  0x8009a90d609c81080800b99090e6c82ec080b1bf00141c80a212fae0000e1f29ec003c0e56240052080130d0e56c8807a081b7130002ec8060071cd4001e8591c8001608003e50071ac80080808ddf00c3748022081905100190880a208011a70d278c80180803d3f02cab480c008174f70000b4806c0617f400566f034000460fdca401ac7e1d5c006008011d70027d4802e080011904a7c0800e0c2374008208009434ea56080960800b5118c8f481be0803d030211a8801c2d5340000205770400600809ba10001cc84b409aa9e500000c801a080001d08001910cc1a100481ef31000520802f57052674802408010af064794808c0d08f40016286da0000208024fb0008a48010080637f0066e480b4080002508001c10aed45003e33b4080024084e43100007080600800427080044900397101981db66000a808000470800059040ab1000a0de60c00ae12fea000a403d688008e08001a300d05c803c,
  0xbb10400142ff6a4000a678f30001e08025ab019ecc803808004b1208dfc800a0824a430000f0801e080009708006170349a50030048a2c000c0804c01003264804808025bd003fe4800623cca0001a212ef4004e080710500db70835e12809400d81013dc00085e50ac000c099500d00001480840b30bc010e021f38004c08007370fd440828a25f3fc0010036ec4003650d420004852035000120815a0d001f5c80780802113000a5c800208dcd3f00002880965db9d4000408022e50f660c801a082b03f000410815c1c1f08003608008a50066ec80ac98beb400d27b1170018e0808ee700066482ce0416b8004a07be2c003609af580004ae41d0001a37958c00882a0ccc00060800af13359a08026443e34003c08092e700022c80460800581286dd0807a080094d008cb48124080bdeb0004448198080031300c2c4808c,
  0x1631b0030ac4a2d4004e080157d02ef20800208013f9097b94800a083db3700016882a808036e30155688126397a14007e080cf370067708018080153d0d0400802247c58c0014084c3130001b4802810da5400560acd98003a0800503004884801413e9f4006a080469d023f8881be08083290003dc80fa2328180074045dd00028b79a8000680801d991614b080067d88a400048095d4003608018d91179f0805408009fd4b25c881020801a230051cc828e081eb5d000b288044080043f065de0803008009a32b40808076066ad4000612931800240800cfb0e484080725f3f7c0128080cac30026d481021ee1e8000608011c50018348024080064dbe7f6c808a080075701b5e080465ee1bc0338080235100753480a827e53401b00800e09483f34801008000bf08002d70c29050018691974001408005ab015afc80641dadd4000c157cbc004ec60900002a,
  0xa325d800ac0c4fe0003208bbf8700001480280f2c4c00620831a0f00012880e8b2ced800f803ce08003c080a37900083081b40eeed800920800859002a94801808007570042d481e6244f280216089c440006432830003a4c36bc00d80803103002a0c8008080c95f005efc80520858ed10002888014c998f0001e023ecc002e080008b080010705b9c90078080017b0800581012b89000808006070219888072081864300232c805201b330002c0807957006f08804009a818003c0802e250591c083cc0af278005a04ad0c011c0800529002f1482440edfcc002c08000b5096af4807e5064e000065436bc004016877400c008000ef2704d4800e0802203137938804e080065b58d65481840801e8f0043448002080ec0b000130804608005174fc4c48032618ca0003c08014b100df588030084f8950002f8814e081e8a50002c480ce01e7d0007c08036d10135a88044,
  0x2e9f2001d40225d8033250fee40064082a947000264801802b1040020080026b005ef4805813e9840008082625d0001f4802208064c7008388802c0800aa9001580802408011830251d8806c6b5660001c080028109d788800e080201d00e2c4802808005f3002d9c806e0c3020001c0802867000a688044379f600072083201500010c8024651ea4002802f634004e12e1a8001a01d19400ba1bce200054089c37100003880f0081e38b0003c880b236f8ac00085aace40012080062b1391c0802e080d387004c7483d40808c0b00186481542e409401440802db3003f9c8234080010101e3e481d659beb8001641a6fc00060b3c40002a08002e70606cc80240a296c008408005cb0ebf8c8014080076d0cb7dc802a1c6ca0003a44f3f4001406f004001608005ab00a42880020800241008b3c804c0800f173e801480440800c9d0e47e4801e,
  0xaa096400ea01ea2000060800dfd03f3248072080178d0a449080140800dab0010a880240801b25000b80802409f98b5000008806a187af400360812a01003be8801a27b1f4007204fd60002849c95000ce080cce9000154801c0804603000f0c80d4080006d15307480340801ec7000e048050080545f01f12c828c080003b064eb4802c2cf50c00c40d6c8c004408015050575b4807e369d300090259010012c38b77801f208019a314b0cc825c08001c9a50954803c080015101722c804e0801813008508803e088354005808004cd28ef54805a03bef800781723f80062077bb4000a080128f0021c08002027ecc003a04ef4800260be5ac002a08026b3086b28801237fd4400040f8ab40024083dccd00026481381acfac036e04aac800d6b49fe4001e10000257200008048080900d004cb080382d0500001208002e7004dcc805e,
  0x800175151c4480545cf6c4003e084c5050000c880480a9b3801a4080893900c4a084260802dd306ee6c802e0801d89055fc8802a0800713004d348066081bb1d0001c880061006bc006e1397f000b20dd3ac00e608007cd003a4081b008010fd0015e0801e0801a7d00ef24800a08000e5080014b14c671002a125acc001206e028006c08005170156c080062f451c001a0800e3506748080520800aab018234803087828c00122ca978003c0800bb901872080201749e0000a0800e2112ab24802c0803f790009d4800a08006fb003ba08044080056500d7a880a807046803400800aa900faf8804e048f6c002c08888d70000ec802205b290000c2ad3980012550f74006603b088003253000c014a0831cc300037080163d0d1c001476dbac001e080036dbb3900800a0866ef500002480f20715a800a00869b5d00010880ba0a75bc02480abc740388,
  0x64974000e742db000ee0800481080052700a46500120246300044080b947008cd8819601cf440086080044912d01080700804b59000e1082fa0d9aac02d20800d81001f5880400800959060fa8803220cd8c0024081560500064c805a0811c3b0001a8803ad2d44c004208bd0910000608014080077300645880400801edd108fa880421328dc001a080050304bc4080060545ec003408011c500336c800608020ff013d4080de08029bf00b3c4802c08046c9000b5c80360244c000422bd9740012631298002e080009712e43c808c1c824402bc080115f278514820a080496900601880b41b70b000c80800095021f2080180813c93000e30801e3fd15c0036083dfd3000218800c28343000360cbaf8500000482e0c062dc004a0800d032114f0801c0800257065e68803c2aec400002085e5c500007c80040f977400ea0802e6f000720801a15437c005408079f30008a48034,
  0x80316d0877948078c1c474005e3909f000085cc80000e20956340006080267b01bed08014083de430003288064080069d00c840800e46fc3400b8080357701b024811a0804f81002e80810408013810058a8854a08005db00b2ec803e0800b57858748800c01bb50004e44929c00280801c4505b194809808001910236e480300800d79009ed48004c1c8cc000e08007bb0bae908048080cff70003208064234fd8000e080a1c5000de480a00805c7d01ca1c800604ba50005a15938400a21875d8004408027b304e07080460800c2f0e4804800e080067f00b3c8805e026f94000c0801c9914607c800808043a5000494802808003cb69d68c803c05eaf400741351040018356dac00a65b50a801460807c310001cc80b40809d5b005294805a080cbd500019080400d09b0000e08086a700040c80ac08000894de11c800c01c56c0008080094f1b036480ea037f60006a,
  0x8095810002848010d4922c045008083ff01452c8006080722f0009908018080003508002690fefa100240813649000d0880187540c80060080010f0326e880ae08a2e6b000084805c5b646c00180813a03002f24800c0800281712154801e05cd50003abdd26c00180801ae306975c806005174400540806b2d013fa48042187bc000e0080010d08001b700e201002e0a5e1c0054d38b04005036e7f400160800035080013309cc31001a04ab64001e080064d1e1cc0805a03433c003c0986ff10000148064080010d010374803c026214001e08005ad0147a8800e04073c007808026690916348006080081503200080221451640030047ed4003818f70c00884a30f4000e08a81f30000408660080004908001330b810100c0080006509988081360ce5140098080489b0003148010088cd0100003c80c2080118d021a40800415f1c80018080024b080036d0188e9001a085c8c9000284800a080016f08f0408002,
  0x802441023524807608005cb5064f082d8106900002401a3c8000a080179b09d374809e0801529007118801c08034a50127508054033258003c08033470025b080a408005b345e2e8803c020f50002a0800065134df4801c080206900113480420801ad5000fc0800e080149f1d299c8004080fe4100018c801a05439801ce03fa0c0372070d4800940792c0000201b60400840807e5500468480ae0ead8800040de630001416fb08004601e0e401aa027978001a0800ac17c77a4802208001af013ad0801e098e8c011455d58c0038716b3c008e09c120008c08020c3000c38801008ca183000018803e02bad4006c081c3b500040480e80800f4d51d524803c08006790034bc800e08012df005330804c77620800140878f4d000050800c0cdcd800460883bc0014080038b00e93c82224f502000a60803c2900b244814001cf4c015c,
  0x2ab1c0024080006534599c803608011c502d978812e08050030004c480d60800a8bbef38080688654b00036080a0610020ec800c08067270029b4802808040670007a480300800a1f7af7cc80123b7798002003ca18020a091411900001c842a080005322f47080d408000e90739488006086d9e500002c80400808963000a448096154ad0004408008510c3c08800c0802e0d002810804c0300a8003818b5b80094083bb6d000180805a0800acf10c8fc802608009ef0d4080801c1621380002080024b055f648070169884011a258db000800802353000fd080160800301052eb4803207a320001274c3d40084080043f43e56c8046080c96b000468800e08012b500191c8016080080502e4a0802a08077e90049a4803008002d7005f6480020802e0704d36880160802ab90084cc801e0a218001e85ba210031c156348016408004e14c9f10801008033ad001770800210eacc002a08234f5000178804e,
  0x80112703b97080260804bf1000b0c800c080037717341480ae08092cb000f70816808000470844a0807221073401605f7f6c006c08008c3391f8c80b408784db000084809808533c30001cc80222bed6800780802fcf005d78801e08006d900a4f4802c0ce31400420800e5d44bb8080040802d9d006318801a01a62c0004160e84000c324024001208000e9ab2a0080180800955011f708026653a74000adb8c1000ea0a4ea2f00000c806c0800281012c9c805c08001b708002090243dd02ac0812c77000434824a08000ad098460838c08029ab00b408801c1800007a51b30808a114834001a080024107cca88018083248500047880be0801ad70197348050080078d001ea48022091e20d000018800c0802a1300afe0801248a3bc005c68b91c001c080b08d0002ac80300800f530035ac802c080132700ccf4809a0481e0004a0b7dac0012080094d1368e8800423fca000242d0f78001ea4ccac0030,
  0x80854b000c7c8016924150003619436400180e2aac001201d3d000361a80a4002c0805d3100029c80041bff0c001406599c010c080063d04329c8018ba699c0026bceb58006c19cd50001e080064102d62c8040080653900327c80120d17f000620823cab000f14807c08196c001e08001370830288026080692900037c81360800029080017f068ac100b64a4614002e080004308000e322102900260f6164006608003a9136be08118519a50019808004b10850808380344980004008001e7080027700a801003e08002cf02f65c8082074b80000808064a3000b5080401dc9d0001208083e9010d4c803c0ff564001408001610b3f9c803c224804003408017b9050664803803b20c0016498db00386080116903499c801e080239500a9188010080b33f004368805c0800029080013920a49100a0080033b39387080500800a21003110800c0834327000718801c37c2600078,
  0x2125e80052505f8c0018080058f16d6dc80060801db3066af88030417978000c080006530a5c08032b6e23400480800bcb00ed8c802a0801a7b0150f8809ab05fec003803ad7400781fd6bc00040800b5d004d4c801a0663e8001c08006a37f91708066b99f3400740800649051194800404aa0c005a0388800042080010d05dda480320d3ec8019208162170002ec807e200a68038e03eafc000608216230012f0803608002871fbcfc805608060ad006a2881e408003f102277080180835ec90000c080440800a49001b58803009e0fc7000008813808a4c3f000028806c0818629000290804c080032b2bc128806e29aefc0006080741b000b9080161090ec002a080060d0062d080ba055d34001e0800655007da0800e5a0a9c01d20800da303d4a080a22b02e4003e95aaa0005e0807207000e7c80780801db704e18c801e334f9804ac0800239074ba08102,
  0x8045310006a88140378b6802d00801efd000928807e0802e2d0a087c810e0593e0019e1e2d5c002801d8740044027d1c002215d1b8008c0608f00178080120d003840803208009f73c894480162f9190000808000352e6ee080340b4738001e081068d000534802ab3c868007205313c00360800bdd0039d8803004f6c8015808010bb02ab68840c6abb7000325c40040078082326900008c80040801b7f0581ac807e145578006c0ae900000c08005d50045d880029adadc00120256c0001c64cd8800363a6a7c006e04dfc000de08004c106f944819e29b5c800160977340012080dfa3000858803e349f5400300800305058724800a4247e800ae080010f0b9b8c8026080175d02daa08034dbdf680102086e1eb00012c8216080f859000b88824e01ee5c009a16ba08022a090a72b00001c8006,
  0x801127003d4480440771bc000602ad700042063e44005a2f5ee8008a0801871000f2c83366cb5e800ba883574000a08000b509033080120db834002a44f3b8000e1d64dc0040020f34007208002770c30488014169ed001c20808fad0005cc80a8082eebf00008c802208003cb82807881c808000977aee7880120801a031ec6cc81dcc6627400066ab1c000040800043080005963898900420823d4002012bb1c001c1a034c004805a894003c081ac4700162c8020080010d038bc4800a01e8a0004208022750ffa8c842808144130019fc80a6080047f01be40811639b2cc002808cacc00247f8fe40044080013909ffbc802a2c34a0007ebdd8640012080038b00418081060801393005c1c80320800f7f002f3080040383b80018025ba8003c0816ed9002220803608083d50061ec801e0800115370ba8808c2e4a200064,
  0x8034ff067ddc80ba08000830c3a50802a08bda85000054802a835998001e099e4c0060080001329f1e482c6087e6f10000a081380806d93001030800a03cabc01560806faf001830803608013070010bc802a080332b002df080024396f400120800a93001f188076080031d004cec809808015c12d148c800a08366e9000168830e08005770066f4806008139eb000404802a2c0038001e0805c87002684803a0804db10008288050043bb800f65104f403a01d8f8c001a0ad9bcb000008802a080013d012b9c804e080b3f90005488004080279b002640805c08004cd31e158811408023f30015e08064080247d001518800c04638000060fdd1c004208010c1003b70803c08012af01ec78800811a6b800580800b232f13188054080bfb90001b080443955d8001603030c007208008f901c3c8806070a628001e08005db0da7e480320804ec1004f58805a080352d000eb480460804c7f002cb8812c08002cf01e480801e,
  0x26ccdc00ea080c98f000c9080aa08000d302275c804c09840c00680aa24c002874046c00861723780034152370004208000ef0176c480260800d2b1898c08022080214f115e2480aa1431b800120341d40064080102b00594c8186080187d00537081e8092379f00002080de0804bb502199480460800013080017f13b9d900361c799400140917e3500002c804240000026f16dec0366454fc00040800f170014f4804208030230025c88012080060d0242dc801208005db0b25c080960801de10015cc81f40800acf060644831640e48000cc080013300fa9880141625c0000a0217d4000e08013811af050801e0537d40042022fd0001e092798100001c800409caf9900000c8048080003b0610bc804e08019cf0be7a0801e17367c00b008028c1017c0c821c8f7ea40126080002905aec080ae080f4df0056d4801e65495800160800e2700912c8012080b4b50021a88006082e30f0002048024,
  0x863c710000288016080e61b00027c803208011c30047c8806a5c07cc001a58120000a808a490001008001bb0135f0802a08082c00620873580028080040908006f100526900420c9e1c0108085c5f10001bc80fe080152b002f3885b603b7240030080045d01a3f4800c080364d020d848032080069d003c10803c0807a150013e880540f53f0002a0a65a4009a0802ff5043248801e0771fc00128b978800080800e5d2b2c5880364e4a24006a0e9c28018e080079d78397c802a9e18a8001e081a35300094c800c0822df900041c80460800fd30165d880c8b755a8001c2a576000087489d0001833b92000780801079000d90802e0831d0f00014480ce0808bbb0003b8802208b80c001a165dc0000a149fdc00d20800ab5c818e8815c08014d528d49080d40801e0b01860881e608039a7000e9c82ca117568006a0815c400ea08001a317e1a0801e,
  0x87c66d000038800a16bc54009c0802b3100483c800c0802b6d05d7148086080c9eb00396880240800bf5022ab080640fd45800a80802975001c38802008011050b484880180d1bd8006c08005c9003eb0803a7bdcd402be08002a100ccc0842c0803c71016a5880440cdea00004080564b000408800608016cf00129c801479ec5c000c1b632c0016082d5f90000608050080249b02024080a8080006d04dad080ea045c8c0072080bfd50087f8811808002519dbc188072174264000c1b639c009c0ab9b400080801d7d001b048018c2174c00120801d7b000af0800a0f021c00a4084d31d00005c80c40801669009a7483960803e810031e0821ecb355401800801a1117a70c810e0800aa900f4b8802219bad4000c085230d00003c800236566800243bc920001801bd70009608006110108f48082080136700ae00807802b7d0003e0b7cbc004608d2d090000188038,
  0x80238f05f80880240800305004b608018080493d01623080180801c270039008152080035b3aa23c81da89c9d8005e0812761001f148002354a58005801f2a8002408022630230d0801e080582b00044480140556b4008a0801e2b065a88801e0ab974000c0a4a4400100805f4701cd7c8032081e31d000460800a0802c8707cefc803c023c9400ea08003df003e40800e08655550000ac82500804705000ec483f61c22280042a4d60c0044082af4d000c5c800c20312c001e0800cb30147088034080014b0800239011d3100300fe3d0004a207904004e080214902a8c081cc0800151012648809e0806859016e7c80120bf2180034961c2000540805617007db88026080044900367c8024255e9c007c064344006208024dd0ab298801c04dbb000d408221a1000208818408009c702af0082ea5f0bfc00d204074800a661cfec00540946e2b00000c800e0220a80018,
  0x46370005a08010790cc8bc806612c3500034027438008008003ad0557c8806a08010391696d4800e0a8fe710000088012080013d08001b702326d00700800a9703c18c828a0809bdd0020e081368bf22400420819841000e70800608196f70001bc800e08020e3000d288006080032b00df64806a08001c1023208806c057e100020cb22d00076080c46f000e348086081e977000128803008281ab0001b8836406a050014a080864d0080dc800c0804813005f6480b60813d2f000908802a0800b2d009914803a08045c7001dd0801a05f2fc000654a1b000241392c800962b37d4000a08038d5000e8880c009be48f00001882465543dc00aa26de3800103c499800f808008cb006fc880280800c614654c880020800293087ba4807c33314400080855bcb00023c809608001f30231d08028080094d046e00803008b56000c27789dc00240800d1f01133c839a08b269900006082420800295270d6c803a,
  0x8000c107f9048036080139d3c2690819e395bf4013c08e75ab000024810234510802cc080010f01e1c08006080160f000af48010080292103aa34802a08762970000c08020068c000022080285d01bedc804a101608006c2569d0000402f6b80054a20720002a0802fcf008dcc800e080642b0082308022080156700a0a48024080397902532c8042b56260000c296718052408001af07fdc08082080068303893480685937bc0042080830b001a4880160802ba90b601c804a0802875000748801811d3c80028b9aeb8004a18e0bc004e083dd9f0001b88082081c48d0004ec83fe08001510800623018059000a08600190001bc8008057cc4004008002d7008154801408006d9012614800a080078d0b386880b42bd790001e0801541009b3480125f39700030080374504dfd0800e0800f07000f9480640801e6d000bc484b602d1e000627abbd4000608005d108006ad003a11005e0801fd30d54ec8002,
  0x843f400004080042d02d6a8804808009052a17288036019c8c0038080df40030c920bc000c08001cf08001d302ae550004b2f3ec002412b8bc005a49e030002a080cff7000bdc8014874c0c001c07065c0002080040f009e0880100800f431eeef8805414eef0006641b08c00060b3628006608065f3005ae480c808a03a30000ec849801a96c03a6080a7150017a08060080760f00066080064c48440006058548003e4e6c14007008000e307edbc800e0814f95000bf080400800bcf0093f0804808006f7426b40801a7df4ec0064080521b00d6748032080013d184de0801801b5b00010080026b03651080364bbea4001e08009a9006eb880380438c8000a080025922ff7480a8080ae4d00063c803808020e7020b2480900be078500000480480beb7c001c08015c10c50c480320805bf300edc8803c15cd6000a207d08c015c0800a7b01187c8174,
  0x2ccbc04aa0803b1b0007c0802805403000180804d81000e40802a59058c004e08015f702d7b08020080f65b001b50801219f9ac00600801e0b00796c8010080028308005090062c501503fc5dc00980f817c0010080011b03d2248060080166d00faa480380800175020044812010088c01b0041b7c01ae08000a37826708068080036d0dcca0814e0819edf0001d4801e0e905800ba08006ad0833f481ca0800e2701a740800615733c003c49595c00180824f5f0002248076080028706216080b4032b68001809d3377000018813401e620006a01c68c001808009f5039ccc805608459b90003508024080a3db000928805a085406d0002ec80180625cc004608010fd010c68802a080004308001671dbe25005a0800409013830803e65492c06c008005ad00940c801c18cec4008407c434000808009e300891480340800e4b001f2c80b6069cb0015c0848ce50000c880220801a7b00278480aa,
  0x80062f15d830800808006cd9dd080801e0800d130745fc80426a69c000300800955008060801008000e301bb4081086fb4300008088c7470000a0801e0affdc001c0800be1015ad4800e0800025b9e6d0808e01dbbc006247c8d0003c6362c801842e9050019808005813579008036d550c400380802fd10006c4802e4e457800320809221000364803c0804a41003dfc81b408000710800097604c45024c080116300422480d80232d4014a080018d080025f00bc290132039c9c004408000a3080042d0332cd006608098b9002e908070242a9000200856d3b000250801207804c000c285e2c00605244140022080002908006c50623710086b5c8ac010008185170006e481700800751193c2480a0081c2e50000cc802004f2ac00280987c8100000c802c080062b046444800c0f6a54002a080155f08a970802808005270dd34080120829db90004ec801e080082300d7a0806e08b10a700008c80280800cb307b44481d0,
  0x13ca78000c07e260007c08029e9035e68807e02139c018002aeac000e0804135029b10833a08001df080077300defd016e08003970048008008080009715f830802e08fa29d00002480180f0fe4003008003b3064104800e0847d6b00008880240807ed300e060804008005ab01ff20801a08069e301bd3c808404ab34008408017090010c480a60803661000690822808037a300084080b00802501072e60803608152e10001fc802a0dae6000c408026ef05f6b881ee5fab8c006c474ea400a85deb0c00fa0801a21026520800e01a44c005a0841c4d000170805e086226d00006c80660f56b800980803d2d012c588046080e1b50002f4805a2042580062080568f0011bc8282080184d0017b0801e3063f4006a958b00001e04a5bc000c10000a70866dc8072b2d77800a809e1a80336080013919845c81b80fce1401360800e0916353080f6080128f03b934801e08010870057a8803c,
  0x8076b5003958801c0800e9b00f6f0804a08003553d925c8034080026b083c1c84980c8d8404560c7f3800209f1388000a080206500a70480ba08008cb3818d08042080065b027654800e035590000602212c004c0850daf00030c803e0f3bf0000a080de3b0054fc8074080136901d17c807203aaf0000c021938000a08012d100318c800e08000650800095142f19002208001b10edccc803e099c98009c296ad0001e082791f0005b4800aa8cd20004e0803457001b24802009371f10000148210096724035e08000bf15cd68812608000957dc34c80600821713000a14804a083d253000058800414490000360800e7107eb64801a01c8a0000a0f510c005c0686140066080de9d0007488016894b6400140b076401660ae40801a00d8008002a02998c000c0802bfd0617b48060080038b3b7fbc80543f8bfc001608026c30007c8809c08000ef08001cf065131005c,
  0x801a2f000cac806406384c00180ababc003c03fdbc000c087237900003c8018195f2400600804b1f00210c805a0b470800083421880004080f1930002a0800601c974009609bce8006e0828f030000c4800a01e13800540803607048570801e0806899000684802a6d6080005a4bb37c002c2d1f84085e01a158000a0800d790113648008037bac001607ee2800502eb5f8001c080045502ead0805402caa800142e42c0006a0826f4b0000fc800c03e364003e16adb8001030000034e0198c02008003e50665a8800a041a3c00320809bcb00c080804808004eb0b42f080422182b40004080045d18bde4804e080007f30d7e88084080004714454080420800eb100e88c8020102fd4002808003a10115448026a61f60001e0c793ab000004800c0802f1100413c801606ee20009669c5dc001e0890b7b0000d88008,
  0x3c3e4000c08000f108001190404ad00301555d4001808040eb001854800cc0465c001a4c547800300800c3105fba8800c0802fdb0325a0805e8ebfe4005a08009076a4850801a16100c01b044ca5c024c0eb0dc044e019818007886815800986f5e180064080c575009e40801e0801e0b00669c8030080e449000144803c35e26c0062080115f09bbb880c00829b0f000638800c021b30001008001f7051bd0802c1f1888000a0807e43000c3c8008075dac000c37205c0010080161b15dd9480085bfc7c004c0db0e40056a28848001608963e900005480480938e7500000c802620356000580800ffd09d710808007d570011a049e44054608002814d4310810202059c002a5b52980036222b2c000a04c1b80078080023308004fd007d89001a08004192610ec8034044844003c0801bef00e28c802608023450274e88072,
  0x805d6d001e1080160809d0100ab54805002455400129502c00010080146f0e81a0800e1eb87c000a0806e17004170809008000e901965080b00800b8906a2d080700800bcb00f2d081bc0bd43802c408000c1080016f01ef310174080050904573880560b20ac000a082e499000078800e6e7dac001c0a086c000804c1bc001ed8e70800400803bad013f98804401e5c001ec08002f925595881d4080022d00c8c0802a06e77c0036081942f000200800c0800dab0774e8800cae7d30000a099d9e100000c807e0a8cc000c80804e1d00031080105cb3b0000e1b5adc000408021410412a480980c72140040679cbc000c30d2fc003c22ebc40018081397b0001d480720820bc9000648816408001a365f83081ae07f89c035c080025900f304815a2234b8018846d948006628772c001c0328bc00143a68dc006a080166d00a6c88096,
  0x43188000606bf1c001e081b7610013b0803608002c52d3aa480720a7ac000029d5bd4000a0800f29008868808608043e102b45c802e080020b0740408002c07d2c00ee080022d1564e080c808002e708007f7007f31007c08001df2910788176080ca4b00151480a00296340018080092f0025a4803c0647ac017c04d6b4000a08175db002028827248a664003c01e7b4002e01f5c000060802a6b0302dc803e602f08000cae76a0006c08088fd0006e8804608002b301de74837a29057802640806dc300038080180802ff90547f0808808003fd116f40800608431170000b4803c681a14001e2d16800044c1ad58008208007f7015a148036081f25f0003a8808c0819d590001d081ea080035900447c80b004699400100806c6700878480500c082400400800cb300810c80320804c990024c8801e080028d5735bc804c783bf400180a2a1400201eb7ac0012,
  0x1bf8400d25896f8006804b6e800100800fd30012d880860800047080004f04fc25002e080008b037cb0800208002dd080033702380d002820c5ec001e0864c0000c023c8800026973940120080215f001574806a3218d0001a08005cf81a10c806002132c0072080080f1a0968804c0811f890005a082b41350f801a2026a840020080751f00059c80421c35d000820263c40078080e1ad000414803e332fc0000a0803605000ec4800c1fc91400b0080118308e9fc80cc080003d080006704d83503ac1155fc0002a097c000062673ac00180801c1305ce24806002786c00161c13280008080018d080032903504900460800089080061f03bd6d001808002e3046c2c80120800d1f008d78803e68ffa4008201be880122080082300c5ec82ec3cc5dc00140800c7702f4bc80241cc6c4003608016d9006710801c08000a308003010dcb19003c0810573001e00804e08013d52c967c8006,
  0x13fd700236080010f00e1ac802401d4740076081452100021080660804c7303f6fc801824432c000e0801367008758803c080075101f1208016080d70b00555c8018080510d000594800c080163d0034bc801401f7d4003a061b90020a096a8c027008021e501932c8210d9625400140802b4b0008bc80120773300048080142f002720800608091330001b4801008014e70338ac80140650ec001e0801acf00103080ea0db61c006608001af131050808e0801349001f5c807a08010790014e08010080008308001370396c1002c020578002808042e3001ed88014080024b0174b08018080e22b00304081d808000fb0c23d0802c08013270031a880180366b8000408000e5285c00c0020856aa300019480d0080057704758c8042080279d004ff8803c040260013808006473534f0808608300df0002cc810808014cb014944849808212400dc081dfcb0016d480120801ea101d1188006380afc004a08027ef01a558802e,
  0x80438d00deb4804208000fb143358803c08004cd0d75b0800608050fb00b3c480021b4b20006a08006f7015a4480320800d850eb498807c08006b90058b0803e0c67c4000a080469d0332a0801407bd28004e023b1c0030080a0f10029548004080011b01a3f4804a080044316216080340804db30008e8806e7c6a8c005a08700370000288028a615f8002a080064d004d4c800208053b9000b80800608002d705eccc8046154b18002c08013f90039508010080357b0121b080c634e894002a08001df080040f008bb1002a0802fb300578480f8c95be4000408000c5016ac481bc0801f670661bc80020808cc500fa2880d20803e41001aa4801608014b1000d68809c0801afb0057c0801e19eb0400fc080018501467c81220807af5000208818a080009d0800511050995020c0842e63000124813c080cd0900444c8006081f66d00007880360819229000c9c8026080035b08005ab004ca1001e701554004c0800d21002d8480320800d8b0104f8807e08022630006ac80ee,
  0x800eef00339880820392ac000c2099dc002a08003a960cb58808408000671e46208008cfd3f0005202fc04003c1ec5dc0032080089f08e4b0805808002ab37e4e0801408007f70083388120022cb8009a080bd4100488480061fbbe80020027428002e0801f7500453c80423a9c68006c08001cd11c58080244050a8002a0c24fc0018080c4570043d48024080368f007a1c801408005cf866c6c82f8080024b018eac80e408001cf00bebc80384b07fc00d209e767300000880f402367000b67fbfd40046024d38005a048a44002c6688dc0006194d80007232a98c005804355400b408120f50002f4802a647130001228a5a4008089e504000a0801093005b688002086a0e70000ac806a1e80a0001a0f845c001208027c501fbb8803a08002dd08befc807208010e70901b080bc080019102982881aa080819d001b2c867c,
  0xa03b49000008806602c7a40190080002f07bf84808a02017800ba0ac2b4004e08031a9055908806c0201c00030549960001a0801bbf00485c80580802bbd0197dc803e0801c3d00bf8080284143f0001e080e3390005ac81ac1620a4012a100000b3c11588014080038f0db2e083ca080143b017afc80140804ac3008354801208008ef003bc0818c60bc780090388b08000c0806dc1008390800a0801d9f0af01480201653ac01b60800161056f90809a080062f0068348054d5e9640006038d480060080161501ee8880480800337336228802408007510105f0803c080446503592880380f23f800461a747400140800d2100617c805808015c510e42c80a2108a20003606b19c00060cee080092080a6e70003ac80f0234e0c051c082668f000164801eb36ed0000405b128002408000c129c2e0800c080085d003a98800c08002dd03e970807e08acd11000054806e,
  0x802e390005e8806208009f70019b4800a080944b007e90802a12d41c001e0800305093f00800624cd5c0032080109317eed0801e0866c67000134803408008e10048e48062080a27d0010788054bacf8000060fbc24003c08069d30096948028019d64001408065110002d48040080108714f3f480600800971004e3c802408001c100f624823a1e0dc80176080373f0062a4838808293a50000e4805c080038f14a854800a01e84000180800713282150802c0832f3b00005880249138b0007008066730002d080080802051079300801008000d311016080ea0803565031c748054082f04b00045c803808019c7003d4c80468983c8003e03127c004805b9340088086fe5700006c8020080042d047a7c801c1db1dc016a080ae05000a008096080020908002ab009cf500ea108d00014a0803bc3000d2483f00800265025acc804e082231500073080040801025001698801aac3dfc009a080003b0c4380c0060800edb0014648026,
  0xb8150009a2fb10400aa082c089000ab8834c080277f000b70801499a1c8001808087bb0027b88042a42d0c005206bdf0000c08016ed001908800208046d30288448072021370010618603c00c8080002f08f23c81b601c798017801bc7800b00800241007328803a01cc5c001a0b9770001c068b38002a0800c11007f5c805a0275d000420800223236874801e081d1c10008708116080094901330480660368f80022080368b031d7c8240082752f000bf4800e083cccd0004a880120802ce304a44c8016080481300f108803208bd91700007c80280802a9d0136ec80c802086c00f628fc58000a0800833067fd4806668f778000c10560000361a6484001e0845473000228803208009d904b97c802e082102900097881b6080003508001672dcedd02d8d3b4f4006c261a6c01e6080067f002a88803c09b7b9d00002080420839a4b000064814aba0d880070,
  0x8464390000bc802a080076d5a95c0804008003ad00b64080cc480b280008080008991a528801cc1a5e000540856fcb000288807804cd28000c082153f0009f0807e053bec0008c977bc000401f59c0012021d68000e08018b9056f24801043f31400780827c1700012c80020d0d780016080739f003d8c80120800c9d10db68807408021dd00ebd0804608024fb003a14800c270bdc001e0800de542e190805a08006791a14a480961cf6b0008608324c500007481f201c22002040802c0907f888833a087053b0000e4804e093424300001880d428dd20001c08002570581e880d408009eb0016c08004080011b6f8e6880982fda780054c24aa00046022374002c08018850193cc800c114a04005208018c714e5c080300800abd0760208012028e3c005ac21768003808006794ed9d8801cd02360000c1e3498003c2c1e70001e43809c0092,
  0x2b8b401e2753c40003007f720000a080148d00b9ac80620894445000028801e867eb40034087466f00009c800608007f71713d880783dd058003c388110000e080124101085c80104ac46c008c13a654001808047fb00c23c805a08000fb080010d0260190282651f8c0258080041b006d0c80a0ace24c003608144130001c8804208003a14b375c8072080142112f9f0814a08165010013bc82e80213b40056080042d01546080040846841000048805c0feb60001e07e94c000a08023090500708056080072700265c802a292cd00016080038b07382480120806b410003008012216894003c08010f3004ca48078aeb604000cd990bc000812307c005a0801d2100093880a2082d5db0000948042080f2bf0011f0800c8f1f380036080b91d0030148076032e20004808d064900003080e005333006c60418b40046080176300319880120807195002b5c8020,
  0x6386c00f0081a9950002448036582a4000183b4ad0008408709fd000028802a021cec003c080035900b72c800cc6f95c009a080e0f900015086a834b4200122058d6c0024a123c4001e080130d000e988028083cb930001f8800e026d5c0066080894d004ee0801c081f2770003a88044119ae0001e505604003008028db01d5b4802e08006c5476688803605d1bc002a0804f2d001ab8803c08003350809d0802c10a39800be8d563400800803215001f9c8076022a1000080800dd5001420800c080044900b608801c2a69900048080002b22dd00801853f490004e08028030a7e448026080009714ec188090058648004208041e7000dac801e0809ba7005b188004080018500d80080b43e28d8010a9e366c0130080055702784c81da08018c10e9790801a0801a2102656c805a0749f8002408041b70512c080781139b0009a08001b7107874824c,
  0x8069c101f0d480241449b4001a45d50800340800269128010800c184a280026be5e54004802b6b4003a0b692801dc08e32cd000010818a073ecc020043f31c0036080276d0d67f080160745a400ea080004f0d5bd0817c080378d0005d8815c0803e09025e208034080061700cdf8805609928c00480800ce5011fcc801008235bd0000e4801a1166f8001004daa80002084490500041c801c0734c40008080016f01575480de0801849007d00800408000a708001bb1257490024072ab0001e08003711cabec80a89b5b9c037203174000320800fad06016c803c01bf1c002208003012cdba080243e6958001818a00800620800fb30238f4801608014590061c880801544c8006c0800cbb00bfe0808e0804c5700a7ac804208003b9016140802001ea00005e080024108005950066cd008c1faa44006c04358c000c0c95e41000004807e0de440005a,
  0x8013ff07d298806808031ed00cb1882d608006790047248066080149f0036b080ea01af84002e79de200014079888001cd61940006e080051700a72c800a080d709000bd0800c02aaf800360800b47002ebc8030083c7f70006248116080009d08000ef04aec100540866bc9000188801c080002b080006b0c8521004406bfa8004003886800309b33e8010a1821dc021c0852d270000a48070080a943002db4804e080063d078810802c08013ed000b7880e40b5bd00028080006508005950279c100301e52e00104ac724801ba082392d000564803c080007f08001751d174500501888b40004081a759002064802408009f54a4e1c81e21c3da800de082868700032c801c1e618c005a081b11f000090805c0800a9901e41880049efa30000e080018d01b42480460835adf0000488030607278008408002d70273c080c8468e9002aa1947b400aa08000c7080015b2f3f99004c03b1f0003e085fe250000348010,
  0x801c810e3400801277aabc000202b1a80040080f755005f88800293bda4005a08002d700a960800a6d04ac0002080075500a778801e8a004c00163a8de0001aabc8cc014408a2dd300004485b818f44c00fc3d7f5c000a0800115155928802cc636b00042080119b0d1c2c808a08039250012b8813202ecc4003a080032b0ad820800653f0c40018080268300063c803e08007cf29622880120a1404002e0800a970d0ba8800c65103000a2063dec000821a4bc003a08003df0e7528801e0a8ae6700000c8006a02cc00080c96ac000a034d580002a080bb1f0001d4804e108ed0001a0800293039a6481540801a4d0066b4804a0801ac900092080160809de7005afc802c08002a152a0cc80100a034400d20800049168af880f604421400c0838aac006608007e1008820802c049b6802460804bf7006eb480e8080364d0236ac81aa,
  0x8004450066bc80180808ecf0004fc802429bb5c003008004071586bc800c036ed4001c080215b003f54802c08479bf0000d4801208010fd3451e8801c0805d5b003b40806e383f1401a40800df30055cc805e131520021e0802d43000bbc806c080a2290073f4804e080002f05b310803a7d8bb4006008496190000548054080017b1af18480c00801471002094804a0813205001dc080540377780006272434005a399ad8002808000a70623588096080161319326c8032080325d000ab8805e0271d400d20800b6f1aabe8802c08001bb0115c080120804d9b004984805e2feda0000e298edc00b8d6a964003c08002ab6d983c80440801bd9007bd485be0800c0711582880f008018c1004ad8800a0804eb300f4748110080103d03b0b4806c08097d900959c805e1d4c300024033a6800620bef840006080fbb7002fc8803c0804c0d00052080b806c6300018080079f00b28080b60800f5907bab4800a,
  0x800d4f0019e480a80800251022ef480b208002e3af794080f8080275306af70823e0938c1300000c811a0a58a00050036980001e15d234008a0800a7500e050802406dac80010080077900e9b88054080006724b22080241edf38004a0663d400420bfbc00042173b6c00c0c81d34002e0815a0001e1086fc007801fc8c002a760f20005008000592a74c0828808007db00347080160e45ac00aa0808ce3003a70800a08006c5003e1c80aa08001b1080023b00b6a9021a08008050021e484100803091000f1c8048550a3c0012081d5750002c0801e0a29bc000c038f2c003c36ec14000a0800b9b001c2080480800065041010803208054a9000824802e080769f000b10800208012b30c3e748034057a140030080637100adac802a0313b00276033f0c005a081097900231080080e9d40001213b29c002a08000c708000ef0785c90082080003b55ef248014,
  0x815a1f00012c8032081ce730000c8802212fd44008a080003d08000ef0b8e61007a080085156171c8022081f58f0004f880aa0884c3500002c805e080010f08005db0111a900f208085e10004f4801008015050345e480120bcc700066019884006208002336c0d6080460803c17025434803e0bc2280046080184d05a3fc8014161944005408708b500009480be0821b5f0009008074088436b0000288562080b7d300122480660801f4b03487880440c8e0000161b00e4008408329b700006c80021e9f28001208000b50187b48034080037102151c80060800a9f004dd0802c046b9802bc0800607dc1460803616878c00380801f97000d1c8030250144006a0802ec1002a90800e0801d7d06dbc4802e1aa34800180256c8004e48ee8c003208003e50fd228800c35bd500060081090300391082c203f99c002c78d87400520276f000de0800089080028115362500c604cab800201c1788002a,
  0x29a6c000e1e9c8000820805f330004a4801403685400ac04e084000208035a1002608801e0801349206ef4805208052db004698804e1c6134007e080179b003780802c02283802820bef1c00e208005ad0049208012133df40020080033b053494800c5a577c04540800ffd072d4482580801951001374802a0808ab50017b8800608000bf04ba5c800e0803b4500cf10804808006233a4380805a0367fc00281f8a440032080011b02f2a8807608010f302921480607699bc00020806e9500674880d049f03800200482d80028080008908001af10beb901d608070a500afdc8022033d08003842bc38004e05587c004608041ab000b10802c1687d8004612e3ac001a08002b300eaf8801e080acbd000ac480f006ac1c005e0802135000840805004c4e0056e080063d02f3c480c608007e100679880320802c23001b94807c03390c005604df30000a,
  0xc0c4800846885300080026bd001802aa510003a080032b005fdc802a0cfac8004e0f2f9400ae080850d001d708012080023b009f84801a080033d0052e880c40800035080042d053eb1007e0800293023fdc806208a8f0b00007082400804d8100119080b808311bf0004e0800c046a2800180804e910006a880540246f0000c080010d0b68c880140803229090650801827aa00003a3ade74000608002a102dd8081b0080002f080063d04b961000c023ef8009808007b5004be88060ce736800820800a6f130b3c8026081458b0014d880400802831002e088012083efbd00003c8012080022309ae0080360862bc006217fa7000040800e9b007548806c1cb870008c08211a9000098800c0809d150014c08040080001d0800455088441000c0807e410051188018072f18000808073210042f8804e0801fbb0047a483ac07edec013e020a18008c080141b10e9a080240e843800820802e3901f6a4803c,
  0x111c08001207826c03cc08001b100cc8c80dc0801f75029de480260830ebd0000c88064c5ae4000300b4ea0000662160c004a08001c95131c08082297384001825e6b401160800fd316ac6080de100001366de2c80163dca5800c60800e9500bb2c80740baf7400820800c617a52008066080002f3c4f74800208150f700013080a2087314011e080029510e690804a08008ad00b1ac801c6630e4001e0929b80038119de800607413b8006a0802ed300648c81ac0d310c004802966c007c0800e272cb374806e08099cd0026388082381054004e5021b8005008024f7000788808e1ee1e4001a080a44d001bf8824c08002570281c08046172d4c004a081562500206080340805f5d01426880da13e334009c5ebbec004608147410009c08078080b1790003f0803e080023900aba4808a083f68b00004080fa955cec00ce0801025005290807c,
  0x800d0f005390800a081041b000174805001de7c000aa93998004808007c917806880080802629001348803686975c004202fd5800168a9684003e080728f000e30801c080336b083ce880144bf9b00030108eb000280807e9d001bc0803c08001df29aaf8801a41ed3c00ea0800e6b4bbfc080520806e75000a8c8044080afd500019c82504ef96c022808467b900015c804208000e308000ef01962100542323f8003c08000590ea00080321a38040030160684013e019cc0003608044a100040c809c0802875000634838e080008b032400801e0802e2d001d64802a0393f00014087b5030000c8805407aae0001e08010c940ff64807e08040b70014788066080c8dd006b8c80b24f05d8001e1820f4000e026fe0007208320830004cc800a08009591f7538804a4ed99c001c08011c30033cc8032180000b518c18803408000f107f4d080e4081e58d000d988018080280300ad888008,
  0xa78dc000c081857d000134804c026604005008022db0087ac802808006c52e7a2480720803b11001968805c2f207000400804e1700489080680812413000220802e03caec00d408002773212fc801e081edd50006e0805e080001fb1681c802608001850198b8805a087ea7b000044808208001a502b0e082040802ec30004c880c24a18ec03720ea8b001a408002092115b8801e080087119ce1c80462e19a0001e5f8d1c000804ecc4004640add80014034360000a08008bd003a2c80b40800295633c6c806006dc5c00721dc700001a823ae4000459c85c00020811fd10029c0816e096ce7300001480300afabc000c46fd5c00220802d490009a88018060498000cbba3a000c608267530005ac806610000257c4e0884260802a6b0045e4806e080037702fb60847e08103c00027a0ce0003c0802ccb064448800a02cebc008a0602400038,
  0x8005270175788076086c9e500003c8018d7010c00e4080092f0aa4b481c40802da100266c800a08007eb33f1688056080010f02c3e480300fa23400423c3f280012087224b000164803412ffb40008080674500040c805a08046f90011c880289c694800c0d788d801020800b6f00840c832608011830017d8809c08001cd58487080e40bcc38002e08006830049ec805a2391a800905b6a28004212f9b4004a0805e7300d8a08006080033b1181ec800479bfb400320b18f8004e08004fd07b21483a6080008b086dc0801808015291cdf7080240d54980008080260f00c1188016188b8c00ae08030fd002e5080326031f400600541fc00be073650045e080033727c79c808802d1d40036166a580024081f867000090803e0ecf540016080035b07f9c880080825b370003e880043953700032080e91700596c801eb3cb10001c0210180026,
  0xc68d100078080052928da208022080075507d2a4803c2e9464008a08005fb011550810208f19c000207c8c80406da103c00a8080142f075d1480146615ac000408001b100d80c800e19e3e0006a08153a70001d480ae13a7f0007a03811c01300803e7700042c824c505b9c003802165c003608001cd080042d0091e9003008068110004d88022083298900054c80140803eef00109480064ea070001e08001c193038c801e08002090197f8808208004d506e0dc800e0a4ea8022c0320a0020a80511c0002b3cb88003008bfe8001c080035500a230812004a190005c410a28003c0800115477200800c01c37800420803cf1000a0c8024082b7ab000acc80420800269056608804e0804205000c7c8018089807500002c801220d5c80048080f35b0000f8801608005570fff2480380807d0900079480340800d010e28548002af2e30018a052464004a,
  0x6200c02e60800fd300d9b08290080003b099b908010022f5000260b4094001209416000521ee9f4004e0800251080026502c2e1004e0800347143154802a079770000eca5dfc00040866f6d00006c801408c51c00960c4c580048ac500800040800f5b01c4a080ce08001670410b4802805175c002008058f100d42c800a0f5160004808007c9009ed080260cbbbc3000004814201c500023608063c5000ba4854a080008308001fd026a010038065f9000160d9494002a1aa0f000080813aed00070080660804417014c14805a4d4880000a12aa1c002616196000340717480024034ad00050bdaab000280ef880008008020ef05df80807c08004a90159d8802601f504001689c2b000065a4d7c003e0800c41296cd880520828b0d0006e4802015b2fc0172080085905a0c08024080100f00e628800e0a1d5c0006,
  0xebe7400fa091c8002c634957c007c080295d03bc4c804a0e7508000c08000e908002f50a7cb100363c160400220802a01012d208018a9f35000441c2fc80018080762d00b70880540806871000a308022082153500113480740806c0501162c80160804dcf00070880a40809d3d0009508022aeaaf4028a08005815865b8806a2e51a4001407e05c006a08001af0eecc8803e080f3050002cc80700819b79001b8480d208015f7007728801e0809d27000c3c81b608017b3030d20838a6381e4001a202c48001e098d94000a100003539c5b88026081cb49000df4801e0f7d8000660c5516d000004801c080024100e1e480080751840070080552700431480620800617012c28801e100001d6b4acc800aa69c080008078ef80034080000d1ffe00800208018b30042ac802a0a3828003c08000bf01909080b208961cf0000e4802a03e8f8000803800800ee02d3fc0398,
  0x7aea1000920802c2f05ea5c80940802e9700069c8002080db1d005480800493661800a2080e12900542480620814cdd0022d0803608a72e500005c802a090d95100001080280801b9102a2a08026061cdc001001c044005a08000971d64c0801a6d5d04000a3393780134092d1db000010855004a910018603084c001a6581b000780812b3f0007c080100800469709da0803c080468b0003a8802c08f28d500001080ca08053f5002094801e08003c70c8a0080200800b7b02f8c08066080094d002354801c0806e9500024c8006080015d08001af00a8f100600800b470aa9d0806e180e8c00360dce58000a080024101e1d4800e190b08003408168c5000270801a100011b11aa94805a0802f45003818804673ddcc004e048000002ab4828c012c08015c531a4fc84144eaefc00c60298e0003008099f10003c0802001b1000066080091d041b0c80120801fbb002230801e08041b7016ba48030,
  0x2bddc002c08019ed000994800a08004c1014520804a365c6c002401a85400049bd27c009608c078100003081560800ae700497485fa337fb0018c08169990022388012080002521192c800e08001c93376a880300801697003548803003d2380036074ddc0048080348b000a1c809422b36c001203e0d0001e080146b278634806e4e707800180809b450002488006082d84003633aff0003a080091d37953c800808004250a254480180807703000dc480fa083b38002ca893b0001808009eb005060800c0ae049f000008800406f3c0000205952400482ac5bc002a0ee2b80010087f331000078808608005a70ffe3c809acf0f4803fe204a0403d608004430127b0801a088eaff00001c800c080f86500017c8012080016f08001cf03f1a100340808465000528802008003c703d6e8804e080a6f700044c800a0802b4b0008e88012080252707910480d2080017f022bc08078,
  0xf4f68005cb25a3000180802cff0991008004080039705cc588056080065306436c80280800b290ce4cc8002083dd2d000398802873f938002c08024d70a48f080063efc7400300801f6708c2248006c555b8007c0800ec312e0a08084080005908000c705c419000e082a8450006d4807e08003fb00d8408016167514004208029a1013f50807a5d88c400d6080121d18ae90800e0d5644003c179adc005e080020b099ae081b8080078d004cd0801605cb2c00140497fc05827ec2980090083f22f0001588078080595700bea880240800257174a00809438ee780024080075700789080cc08046a9001458800212fc44000457c7bc003634f68000620809a55006fa48028ca0b0c001208a4785000018800c080c86b000a50800210189c00f60800f470055c0804608016e502967c80980808c5300283c809a22f05000c80845c2300004080d0053d6000020806fcd008c6c8028,
  0x3cab4059e08052bb00a90880024b2044000c0587cc0024080069d04a6ec803602ead800b407c0f0003008079d50172f080161349f4000608001c90156d8808408002e30f17708008084ca21000080800a0807c1900fdbc8036040500008008001b716300081b0080033d0299e080700802fdb009840806c08003a1009e88802008005ad06cf388004023e2000540934c80030024798000ecbd9f406960807f610023f080160804c1b00144c8006080008b09a7e8805433771000201ae7b0009408005b3b437088044041780001e080044f08de14802808b0bc900003c8020082fecf00011c8058081059d0003848018080315d0046d480447051b4004608004fd00ccc0801e081a6c90000cc8042080888500ae0080d488754800300aeb180118080035f0a132880a40804327001480805804da30002017cc9001de08598f900003c8390081428100135c803008000e5582c6c8336,
  0x4fdfcc00e2081c79f001cf8820c123b2000841588580012080049300dfe4802201fcb000d205655c001215a068005a080808f003a5c801e0800593005c58801408008dd17cb90802a0806e8100077c806608009a9579e3080420b49ec021002b99c02f204c8180048024a3800a40531d0000c0c67280046824ed4001e0803ec505bef0806e080010f2ddf0c800a080101f3825c080540378a8002c085af7f000040805208004fd020e2c803e3c436000280807c6900723080307e5310003659801400d20801cb7001620800670e504004a0801ecb005cc08108302bf000521e8b74001408030d1070ef4804e08001f70221088010081116700013880247ccfe001ee2fcf8400580802b6d000594802a08000250b520080060800a8155800c804a7b5d2000120804a7d000674806408003130f048c807a0806bbd00718080e2080051100c684808c,
  0x8001073af3c0803c08011d7021538802a080095f038b1c802208002571171b0804a104bfc008205e87800540b877000140823a8f000068801c0800cfb03c8708036081c09f000c54809e085479d0000388046195d4400e608012413a5a30800a080042d12e664800206cb08004012c4c8003828800800b808ac0a90000a8826c08002e7023ec0800a051f8400c201b5d8001e0802ccb016244800a512e980254082db003acb1fc780020082a2590003e8801e080243d002fe4802a08016330012c8801c06f090002a0800ed1004f8c800c0800b03063e94801428d554002e08067130005a0803202e84c008a0ffea8000c02bcf000400800503005c70808621583c009a08003a9009930823606fbcc007e0803373000608809a04cd6400141f612c0004bd88d4005036109c00be049cf800260800bc3023b7c80d008038d50030548140,
  0x3b5c20002c03b668003608000c508000c708777d0046080028d020e50806c08000d30421f88032080184319524480be0800c9d26185883720802b6f006ef4822408008bf1304d480346b44a4002a0345f00038080039702120080540404a8000a082324b000c8480240800aa918798c80bc0800655003c74804008323bf0002f482a03b4abc0026036b180048615fe80024033fe000300800373004f40806a0808f1d0004a4804a080079d0a77588016080004703708c801408006cd0b24bc801208001d3009760800c0801181016c88804802b1480096275594004207ec6800e80800d01015888800c08335410008a080f008025cf008dc0808a021ad4003008002ab0c165c800201d2b8003c0811d83001130806c19bbd80060c706a8005a83f9ec005e08036e9000c4881a449740000e60877c404c009594e500002480960ff10800140961b0d0000208012080a187003db4807e,
  0x801115000cfc8050083ca5100004c80940807d5900bff4819208d840013e082159b0000b4806223218001a80800b5d0c3db08056080078d088ec4806408017270066b4808c084386b00028480700800e1701af7c808a0801247002eb080f208866c002a08001eb0a8d88800a02cdb4007e080198100b4a8800e0803e6501d00c80e2080202d01183880c2084861f00005c80100de3e4016a072a10000401c1e8005408008dd003360800e080753b01572480b40800aed0e843c806c5840e400f408278b300011483444874fc004e04e4280016080b28b009f24803c25f47c000206bc50001605da8c002c0801105001834800c0b44c400fa08014b1005dc080620802eb7000ae480cc14680c005a080007f08000a70768d10294037318010209812c7000014806c059c440004081834002a080df690002708036080151722791c800603a2a80024080085f09e610800e08580c90000a4800a,
  0x8008230262d4870e0800f590011288018c205f8001a080acf90009dc800a085228f0000c08018080040f013590802a0809535000a44800e0919231000020801608003df01890c8020101534000a0805a110059a08030080008b08004b101fa41002008b3197000080805a1d438c00160800043080006d394ce100504b1c000012053cbc0046080006b110e5080240800071024f48804a03c98c008e0800dd322c63880600801241000d98800e468194007c43149c00480810bd70004748018080c98f00024c803808002f92c4b748048045eec00463c32e8004808781e700019880141f4180003a08033350137c4841c75cacc00dc080ca09001cbc804a080085f02ebe881440802cdb01fd0081b6080008308000ad0f6b4500de02d8f80088083a3210001f8802a0a28640072080108500279080780809e8f00576080188f8350005c02078800120be41400240803fbf005914801e4e85d0002e176b8c0084,
  0xb4cc2c021c080115f026bf4822c0800d1f00c44480e04242f4004227a16000400800985725d608008080048b00c710809a0800e9b001fd4800e1b8900002808020c5001fb0802a08073c1000b0480140b674c005a080033d4a7b80804e0279c4001e080564d023788802e2ae67c0008080045d010804802409540400220802065012030808404240800b0080316d007af884000800295006c7884dc0291b0000a4b28440042080136d00229880302bec78006020d888009831c568000c0b0870000611ca8c0034080509f0122dc801e09ff600020655a20004608018d900156c804e028b180002080079fbc3714801c08268910001a4800235e1d8006615058c001c08042430005c480262915a80028080005911fb98800e19cfac00040806db1000354800e0baf58004e2365f40198080266f003d94820407e1b40058,
  0x8013190060e480bc0800c319f8b0c80040805f5700ba248018080093500234c80569f5b90001c080092b01a4a880020f8654003a080024b08004c1006b41005008002dd01cee080300800dd50062c08142081620700023480140801aa70022fc803a080008301b120802ac982d400381615b4010605ca30006c08015bb001fc8808c08044a100e4a082d0920bc0031646a4b40126031de8010244d4140012b344e00014080387d05501880169c46a4002c08004cd02d89c802e080160901b738800c185e80001408007d300bc1880a808720af000028801604eeac00080804fb7000ab480540c8ddc007c08002812687dc801e1931d0005c0800cb90045888004a8351000320800269058e8c8018027b5c00480803b1b00b98c803c03ed64004e08006bbc604e8829e496d7c016e08001cf4519e0800e080a41d005df480a09da0c4000c33131400300836b0b0001bc802c,
  0xbf650003c1fa278000c0801ec508b2e08072085bb0b00022c838402d58400183083fc0112087a429000060803008bec0006c11cc8800326a0aec000608043250090688022ccea9c002a94d9a0048803b6f0001c08000a7080017b0955f900024b9254004e222cc8013208017c900329c80b2080085310af708024069dc8000625d8a4004e080c2e300054080120805b0f00f0b48008c2e9b400042cc04c001a0fff70000a4009a4004204525800120805053002dcc803829222c005e0802911007e48803208003d707101480a6080ca9d00067880840800107399630803e65af4c00f60800e750027f880de4f6a3c03ba08021970637788324054910006408011590075488060083c7270004f8806c805a1000063ea264002a081997b0002d0803608002a500555c8006109488001828fc3800440804d95007520800a,
  0x8000f1080027701e8e900b608001cd0f8f8c8046052470000208002090e35f48004080041b021834807808019a3001ddc81ec080055707344c80da688048019c080092f4355d081bc642b28002c08000b5044320800408042290228d880147008b0006438f05800140800059276200804641847c0032080378d000e50803008006a143d050800c080013305d478802808b01e30000a8809c0803b7b000cf0801e080060d002b14801808004b101d97c801a,
]

theorem S0 : RSFrame.seg 52065335000000 52065335997784 0x410400000110500114000114100000414410014410104104100000154144055514555040554555155505555545441515514555515555145551414555505514515545510555115114455555540510515514554455144104154554555155554514545554115555554554515555515555554154514515505555554514114555515555554554554545015515545555555155154555555504554554555554115555554555555514455515555555555554555515545554515515555555555555415515554555555155515515545554554555555555555555515555555155105555555514555155555554515545554455555555555555555555555555515555555555555555515555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065334991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52065335000000 52065336000000 52065335997784 0x410400000110500114000114100000414410014410104104100000154144055514555040554555155505555545441515514555515555145551414555505514515545510555115114455555540510515514554455144104154554555155554514545554115555554554515555515555554154514515505555554514114555515555554554554545015515545555555155154555555504554554555554115555554555555514455515555555555554555515545554515515555555555555415515554555555155515515545554554555555555555555515555555155105555555514555155555554515545554455555555555555555555555555515555555555555555515555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065335 * 1000000 ≤ n → n < 52065336 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065335000000 52065334991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065335 <= b) (hhi : b < 52065336) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065335 52065336 RSData.cov b hb hlo hhi
