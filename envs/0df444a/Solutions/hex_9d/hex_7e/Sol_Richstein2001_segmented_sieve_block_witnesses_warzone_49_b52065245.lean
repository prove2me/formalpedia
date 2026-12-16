-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065245
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:26.213461+00:00
-- url     : https://prove2.me/submissions/444bc0b8-f057-49e2-9d71-4594a6791b02

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065245. Every even n in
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
  0x5f3a4008a08000a70c5780800a5b9a0400c80800e3507db64802808003e50482ac800c0802c9300b82c801a04934000660803c1100055c808a08008ef019d20801c027258002060d9e80072080a5d300754c80400573e4002c507cd40082057318001e9ef36400da259a18022808019b501c46882ce08005ab2935748002080083382fd08804807d7e800100831a800120809d2d005724803c0882240018039b64002a054e580032080003d08003b911021d003c08416400a60830df10002d08078080050901b4e080aa0800e17050e9c825208093b50002988006284c54001c3d974c0006132be80026080359904cd6c8066080ee0f000100801c083a1d7000408801a080252700158c80420810d27002630801c080d04f0011e8802a08000c7080051702594500260387080016080001f0a728c80ae08863090000308042051e4c001814c5a4001a0800a99008b289628,
  0xa1a340084080843b00023c80f60806817000280801608003fd08006df0069fd001a03896000102bf80000187bae900002085839d00015480460a53c0008c083a6430002088070912798001408edb9f000020842a13be0400600802e010085a480080822b4f000a7c8058082ec2b0007bc80a408021e50069a481a29a374001280806745019c108136080004307e8dc80146e91a4005a0801fe70009f8801608000e9018f9c8078d4d03c005008021af009a4c801c465c84004a080033b50dbe08030058ac0004e0a537c000c080366d002864804808e8e7100001c807608009f7002670805a08001f70073148036036ff00030b01bd0000810000ad10b08080640236b800843f4950010208000a369210c80cc0800e5900d08c82fc08009f501a59c8190033f0c010408016e10b330c822808006550250948052063f000006021a44001eb6803800608cd7380032,
  0x89a15c001803789c00120800fb5045e88801e0802335019a94802408005ad6c480c803208016d302465080700800035080004f22f0b1008c08002b3100018800a08005cf1f9adc801e08046450021488020080ad530001a8803a10002c001e0bcc28002a01c164000608044c9000828800208009e31302a48028080380504ddb4807808084e3001cd480da08065ff008ce0800a08166850002dc834e02ae100056080178d001aa480a0080263b0794648174820bb40192100a280014080b39b0032b080600800751658f1080dc08011a700f61880a8050448003805f7880060039b48003c134f20004608001b705c10c806208054550206f0800a080b119000774808c0b9a5c001008041cb0126fc80504a672c005a0807115014d10812a02c1fc005c0955acb00001c82580802b97005204807208184c90012d0800c336ff8001e04e944005a53de7800041ca04000180515d0000e,
  0x54b694003207e670002808007e11cdfa08048086cee3000030803c0c7e780036022d7c005a08066890002288038053198004c08001bb3e20b080143d709800a80800fd330896880a2080429d007a4480f4083cc95000144815838deb400a2080a9eb000ed88040a54f9800aa080058f74276c822c08033250038f48084080395b0063e48008023d3400be0800a9900250880200801c55001fe8805a08008ad00ba1c810008022f70035f480200801a3500debc80d208001c94a8a80804008001fd337b0080060834187000294806c080ece9000dbc80184a132401a01ec28c013c080cd630026dc805a080556700e28080d80804b6503b1f0800c73c128004208003350059dc80320800e2701495080243afc18005808010c1511de880080ccda8005a0803e0900229c854008004d543791481020801bd71b85308070086876b000210802c0801a51110df8810e2755b4009094b29c00240456440034,
  0x4e46b0000608ab277000024801484a844005808000b503ccfc80428de1a8004a09a5bc00708e21bc000e0a66cb7000008804201d284002e080008b903918812201c084001808172490010dc804008004d531053c803809643c00c4080018d080039700be8d002a08003c70342a8802436c030001808d5a002360c7dfc00d20803d37001750805208001991f064480721c0218001808011ef0012d8800293556c001e01c4a8002808000132c6988800e02497c001c08001bb035dfc80440e248c001c09a6d4001e0806da5000b28800c01bc60001208004093c6e4c80360801565271d10801e0800eed09cf3c80200801ee30022dc802e01a478001208036b90008dc800e71549800300800e35001d3880ac020a00003e080098900192480d01be99403f208000f119700080280803509043590802a05b47c0050075fc4005a024f58003a,
  0x4de54000c0806d0d00de148082d6fc20005608560a7000034803608031090251388034089c0bf000060801408007130372688010080260b0107e8800e080153d025cb48018082ec150000bc806607864000520806511001f14801458a684006c02a65c025221c518003c774c800082080c30100051c804e0800851020fa080560957ac00b8d0704c008a698f70010417b2b803ac0800061174f30803e9ffd04001c0b3fc40048081b39500042c802a01e5e800360836b710000cc803208019790afaa8807e03bcbc00060800bfb033860802a5515c40016124560002471aa98004e0808a770093fc806e04e760017e08007570e86d4810e08006d30aed0881d6080101f001e14803606bf5000541d555800220a88b7700000c8014080721700a964803c08044fb0007fc815408b4575000024807e08064430006c0817c08095f9003cb880f608084050008a480d6,
  0x81365b0000ec8022080082700ea00808452249800122d894c000c034f4400363e9490002408019cf007a58800c080810d003270800c080099b0d399880140804f7b000ef0807e085481d000334808402dfa4001608036e9000d80800808000e5021fd08076039b340012083ba4900012080720822f370000cc804801e5f4000608202d5000960808408036af0142988008080009708000ad01ba590040346518003001c4e80006081cd9300057c80020852b67000118805208053f3012f3c808002e61c00ac61e6b402e20807dd500034880360804d27010704802c08001cd03588480480802d89001bbc814a04691002940802ec1003d18816c0808baf0001b080083fcb60006608091bd0019cc8010081f2fb0000b4800206de50003a080fa7b0051cc801e75dc800008025730002e399d2c00560808477001e2880300801cb5000c888018d1e5c800120801d1b097a2c800408410b10000fc8038,
  0xa32a00007801eeb0003a0800647025434805608009ad0026908010c0d410019814e9e0001824baf000c008007450118b0800805f120001208001bb074a04805e080055d03ae00800e1a494400960800c6d247a78813c63ffc004fe083fa4500005481a4084e20b0000548026051d1000180807baf00058080180821649001330803408040a3013218802023e4f8000c08bdfe5000070800408004553990a8803808007db00df8880a87c6b98003447dea0001a0800bf504bf1480a857922c00282cdccc001408042cb007a14806009e8840010c3c59400a4085f3710000448022111a08008c080020b06cbe08064080041900766880ce08099f100da2c809c080a37b0058ac805e0800fa700b5c8803871f7c803360256c4044a140578003670fb04001062b1640048080088302190c802a0820d47000198801808010f1173118800608003a9080065300960d0014,
  0x80091d0c339c80980801b73009e5c801c080001f0dcc8c80140816c4300092c80d825415c0004080134f00ca1481f4d27f8404d80834c5d00008480b008006a30052548006080040f0076c0802a0800d85002014812c021d34000c05264c004c08002f9bc523c80140801a4d02240c8058266c64000c08002a53cb8ec802a080531501386080201cefe0001c0800c950c4938800204dbdc00b2080015d0840c0808006f7c000780801a871c3bd08022a4001c00360825aa7000f6080cc0800b93001a288032246154004c328404005a08011271187e8800c81b64000c008001d307af40804808007eb056c1080780800d3f0ea6c0808c0803b530011d880d00800445003df882280804c79015fd88302082f9e7000a54801c0804d65000c9c8020080236311282c803c0801349033ab4800a08015b500e8508042080085301fb6c8012080055711a79880981ceaa80012080489b01c8c480880c500400802968f40012,
  0x8032a700459c8012080281b005220805c1871f8007601be1c002c080448f00248c8012150a4000780800d69006c7080220200ac000e0800e2f0064d08018087a5f100004080c6081e0cb00008c801e05c73801cc8b3260009808053ab000590823808000e9028140811008740930000208066080c27b00037c80281bbc4c002c4a599400044b42240012080045560d38080180582300008a0f040001208047a500044c8018734c0c002e0557d00062046844007e0b627003ee080236b0d49f480481134e400780800305014afc801e0800c8308542881920836cf50002048042080057700de308062d77adc004008032e9001c8c800c0807d39000d8c813a080baaf002a40802406d8e80030080686b000248801e080263b06f36480460800a6100273080240805f65001c38801a0805b19000fc481661f4568004e05535c000e0800f6737d210801808000e905ace0800a,
  0x4e28d402a2272f60020807245000600b0130004408180d700128880160800d2d8378f482060800a9f033710802203c6e4007a0802ee708f61880be080127101077c801e0801c8d0148e0805609a93400be080d7450018d8805c02a5c0001208003fd0047cc801608000671c6410806204a2040016037e00009204f8640112d3a058008c091143100002080e2083a861000444801e102f60005008008cb45a900837e83407400a802f86400649f296400300800b9b0049ec8114a076f400a808016a900d44c80380a11dc0006080201d0150f8806c5d35c0001208002e708003b300b66d00780805fe700166c809a08000711ac928801e05a714001a0801a7d1a03d880302f6a280034b1d14000980805d6d0075b08064080122900cca8823a96b31c0132080008b04b1b0824808009d9012da080060800a61004a5480b82898b400020802e6f012e60802e,
  0xd6aac0002a08039ef02087480c857887c00ea080020b00a0b88340080008308000c7045679005a07d24400e00800cb5049cac805e0802c9303cdf88014080017b080095500b0f1001008007e1119490816230840c004850a7bc0066080062f4dc430808040e43000fa01cd7c00843193140050056fbc00300800fa316132c805a0800b7b06a7c080180f85100054080015b327ad88016080033708c94c803608254e900009081fe082254300090c83780808a5b001b848014041c54002a08054f70006e880a60829b69000834801408033f10012ac804e08001c1021e48809cc2ea60009408010e7001d58803201c84c0246125c98001208002bdb721d48016043188003c08000ad08003b909dd41004a355b5c002a406b68000a489aa4006e0cbbd800be080048138a48c800c080087106b5ec804208004e1005fd0800608057a1001a1c8042081f6250003c0804e5566ec00e608001eb0ab90881ba,
  0x801bd9000964806a0540a8004a24fa3c007808125db0004348010080c3b500039c807208000f1014f4080aa25c0dc0108081aaf10000a480124cf9280004159b700062080715f003f74803a0801e6d0be758800208000d319487c803a046c8000181cd79000061d1f3c000e080166f000a188018080118d002f7880a65f6b2c000601d6a000780d4490004e09f47400b0081848d00021485a475f66c00fe49b4d0004c08014330104b8801e0937c7100000c8006080015d366c908008080281f0006808016b0c8d4004a08036590688408088080438b001f5080b408002d70583c88014b85b20004208176b9000d84804608005fb00cd50803c0821b8001408007610fe5108016080df67002004805aa70730000c991e78004208029a1033a2c804e034908002a01b684003025c9a4002c156e140010080492b001ddc801a0801619013fb8801c,
  0x80042502e3c48064084db1900021c8012021a08003c080006d03b3a08048081ca7b001590800c0806bdb0005e880120801ab1030ffc802ac4410000a218459c009c2b15ec00142fd9c40604080229106ec1c81e8080011917666c800a08001d301fe908038305800001808003a100be70800a048aa4001a05a2d80010392cb800265d094c004612789000180f40e0000609bcfef00000c80ce6dae88003608010a3016eac805404c55c009caebeb400fadb51a8001e080221b03acbc804208034f10074e8804ec430bc002608001511c7f50802a0c9f4400a85de92c015408006656827ac80cc080013348ff54803008079a30005f484220803277004f8881240800f4f46fe0080020805c05005a7c8010080052f2dc06c80681c1974000608004810800607003701008a0d498c0040b7d3440026080018d016b20805209b154900000c809e06a0400012,
  0x3d935c0054080db3100015c803c0d308c015e09d868020e08002c50b80ec80660800ae54b5e20800c0805b1f026718801a88ed0c002a0803d73006740802a0237c4006c08006d30451cc802e5dce2800900800e87592368808058e1e8030c0805e0d00280080280800eb101d1f0802008004eb00a2b0801021267000060803023063d74807e01e07801d00800823d078a8805e0800557098c94839808016eb006de4804c39c7d4005614d868003a080138b001494800c12a494007a49772800160807dfb00405c80180810975003d5c80063be1d000082b4c800096d40144000a0818d150000c08012081297f0040ec8018081230d0000e48012025e480050327ef80028046c38005008000710220e8818601b7ac006a080156b242ec8803608bb6c0044245c8400900829b0900056c80060803c4f0045388012080c02f000a6c80100682ec0038,
  0x3f364001e1008580046080005304395c8296058180007608000fb013e3c8092080b791008450800c08022090020088018045d8800600800a971337d8801c082b297000ab0800e08013ff12a94c80ee028de8002a02748c00e62802e8000c08b90000880800a1f0026708012080aee9002eec80020430580004080d4ab002dc0805008052e50251608484080755f004128801e1de854000e22dd40004c0802ae30d0bd88032081284d000b54804008448990000e4801a0800d3d0334f081da9918c400fa08008c3002d48810e080020b0081cc802c5e9dbc000a07ad60002a08009a3008e4480320630380096081ccd900062c803006f22c001e0802c0f00142080723fafcc0060080006d02391480283b71ec002c11537c01240b316c014413845c0092080177700dea080d002f8800104083ab8500006880c60801e4f0048bc8046080006b1a6760801e,
  0x800679d56c04804e0eba98000608289670000a480240835b2500008c8036080101f002d88804c080305b007da0819408004eb020a88836008035bd00deb880600801b2300e3c8802e080040f312fcc80140804f91003c1480ac0ed8c400200801565005aac80601b650c000c669b24002e0859e2b0000a8801e0bbaf4004a01a528031e24782c0012366ab8004c09ed600086080300d06694c802208003a94e34b080440800dff00f1b880220801159063f54803c082ffbd0001ec809250327800281d9868000c08002d70051c0800c081cb8b0000d8801808023e30751c880240800257007770808ac401ac0030030cb4026a1b7db80282283c8c00082b061c002e23f418001a08000c50b296c800a0817a3b0000f080f237eb54000c08a50c500002c805808011a1074c1c816e080041b0248288246080291101ae148014080003d03fdcc805204c650002608000ef05855c8048,
  0x8068ed000d108006ae070400228eb36000065b5054004408003a122160c800a08003fb0bdb88805c080057708624083a608029230041f48050230dec004c0800097032dfc80260732b0006a1610dc0006082a7550002d0800e08d085f000074804c08054190038f4801e080016f233ca08084080195b107b9880b00d5398005226f3f400148547ec006408001f3bc66dc8014081abeb000794807c080052908006230036b5014a0802d1f0006f0809201b04400120805a1300650880420801aff0f398c80e20fc4e0028216ae5c03ea080018d08003050337c9000e08f984000a08018d90013c8802008001330232a880340800b65524b5080620801f990044fc802a080116900998880a805f07800400804273021c1880380855e8002808000bf03ed788008955238003c0800d0100430080340800de503e05881740b2bf000de0800db752b7d4805608000c71a2b38800a08008e1001cd4802008004cf0036948030,
  0x37c0800032080111501edac80040bb41c007201f29001860801a69000d7483dab7dd3000d2080071f70f1a4802eaccfb0000202b81c0016080072768b740801818000171f71f0804212f9b4002408002950d12a4803208016ed02c92080b205390400a206457800320826303000e74801208008f57b3b9080d254d2dc024608005b3002f8081120862b310000cc804408000e503afc480a808002ef0b94c48034dab314001a022978009c06d690002803696000da7873940034087057d00005481dc0800b5720d3d4813e12851000640802267003ee8801408011d1020e60800a080004f080024109b395003c493a64000c236d9c00540847f650002c4806c0802ba5000b94801e134c400020058d80010c0ca57800c80802f57000748801008075b500fc488068080006d023d38804608049df000c9c803ea5e3e0010c026cb8009e0d8374028e,
  0x3488c000a065b08000816ea5800220e8f740042080232700759080cc0800b1b01a20881224ab75c006a08011e732844080ea120474002aaa0088009008028c1014148834a08011ab22fe34801801e724003a080dbcb0045c080240814f8f000318802c08000d31215a0808208003b3005fac80020803b3900887881544ab4d0000eca6dbc00220822a8700027080449785d8003c176fb002100801a6b00245081f814f2000082080063d19e06c80240800c250ab45c8002080006708005650229710048080181d000fe0802808025e103a29080120848bb300003c80480802e0302bc5c80500bd64400704019f40044080152b0a366480580800283060d7480300800871455ba4805c7a2a9c002208163f1000df8820c59297000164b03fc010208000d30ec640810808000830210f0803e21b714003c080246700a634803a08031990049c8807e080071307acdc803e1ef4100028,
  0x80056502a900807808001f708003290119d100440800cb501be18800a08021a10dd61c803e08c9713000098828c8771a001e008002a1080079d0094e1045c08017b30451c881229df954000a0800c0b1945b080080805a4d00770080220811de50000cc80380810e47001dd4800404bc5400064a6e98000c08002cf007620807a0231c4003409292d100000c803208035e7004de0803a723a5c0038061c34007209d0d9b000008801e2a9b740060464e4c00360800833023d10801e08007db004e8c80060805a1f002a688004080035f0470a0802008000e3a34d20807608052db00240c8014911b3c008a0801bf70014c8806c0816aff002360804803d0900426080031301a08c826426a104009008064401aa473d280018080135d38b8e880100a39c8002c0484a0006408001df0cdcc880f0026c5800180825079000318808008004a900ff28801e4e370c000406ddac00420c24c00032,
  0x80368f002c60801c08003590239b8803e0b08c400467aefe0008a0226bc0168026d9c026c080321d0562f4804608fe98003c08013d506f120801e037b240024080008b08000ad184d1d006829d694008809fb66d00000c80f008027af010f5c808a45c858001e080064900246c801402747c002a13e01000300810edd000c10804e08012d1008f5c800c08009d908a0f4803408000f1080010f070675001a08001a3080028d02b661003c0800e7d001388800a20c04c003e080062b0024c880060822b9700028c808856cc34006e1fc420019008008f5445800845e20c20c0138c661fc00220716d0005c080d943000118806c571f00004c0800f67005628808a080004908001610c47c5004808072f5003e7c80420b8ec000e00800445095480804e0800c3100577c805a779090005a080a42100077c803001ccdc001e080411505b360801c138ca8001e0c49bc000e1effd00028,
  0x9cdc8004e08b557f000024800809d59401088fa0c400f607ca60005a080d513002f448034036054001214a5a000020822ce7000224800c06e024000408002b302b89c802a6f65580054034d40004208041b70007448048047e5c009c02654400541264ec010e62625004c4080b6ed0009b88006256ed400060648d0000a0812c49003abc80360801777001410800608002ab053a9c801e2ea958006006b7d8000e35a97c011401d7f4007c080061701899c805608000c10800101051c21008a080c83f000f74807e0800b2d001c10827008005d18e2590800608004551f44a4806a08007d30393f0803c8ce3f800020836c050000748010082af6b000054802a0475e0003008029a1003d8080b602eaa4002208094e1000f90800e080071f198ae48010769bb40072019dd0004a0801b59000fac80ac08006df6a1bbc82242f557c004e,
  0x364b000fe080018500da54800a080018d01170085240ec368001c0800c7352b180801a08040bd000524800c080202d0015a480040801ac9008c34809e05d2300070889470000e0800aab90facc8004577a1c001e08004072fc6d0807415e7e8001809f818d0000088052080042d0062dc801e33ef5800120800c0ba0014c800203701000b808158c30020a0803c080078b0884e8802a08000b3013e0c806c08631fd0001bc8024225abc003608001a3022c38803c047430000c08006530024188014078050012a099aec000617169000ba08003fd0431ac803c01c7dc005408012c106a95c80a808a8940006082d9770009c08038c167f0002808009ad3b8e00822208001b70787bc82c0080011508001f700ef3d0190019af40032088074f0000988024264e90005a080b0ed000e9c800a08010f10028c88026080005908ed54805232845800a40a4ef0004208001af4eb86c8112,
  0x5583400be080003d4fbff080480a2a20017a022ac402940800167205d6481d066fee400308eca2c000c1ea3f4000a34513800263a493c002a0808d0d003fb8804208097330005b48090034c64009a0bd5a000180248d000560940c1500001c8006080305b0035088028086d34f000198800605aa8c004e033a80001a08127c90013dc805407b65c00e2080003b2875e080f867e410012c080249b018fe882d01d013800ac080fc95000120839859b97000720800d130d9bec80340ac83c000e04cc58001e03eb5400302ab6840016080163d008c4080720800167160b6c8018702d8c00240808b5d00020480020316a000401e3d20003608006a100a61480240800029080038f09fcfd01021a14f800a80801093019de8820c25fb40004e47d9dc001c080bc5d000294801e08011d102067080140800347004498807c,
  0xa0188000120809e51000c0c8218080a1050002fc80ac2000007968124808001e13400f044d7f400540c42c400280895a7100009c802a0d5af8017ccf3e9001d4161ed80034080142f009d2080680802669006170804603a0a400540fa0ec000208013271f5cc8804259cb1c00d2093490001c0800a8b02278880cc080014b020be080320b9b663000004802e363f600090080004917f4c080200801087471c808010080169f0171608104080010f00d40881720802ce308efbc82060291b8009c214d9004003af53000aad37614006408032090212f48032023150000c03117800043df0b0004408000b30543b8811a0801e4900b09c803a08a0600078080128f18b490800c080254f01a028800e3a6b1c001e081f12d000200800402b39800a2088da870000248008822374001edb6e98006008091450002c880700802dc70b3178824e,
  0x85f7a0002002d920004808000a70d3cf0805e100001f8fe91480980275740076080015b05f4a880ec0ad06000064fc66c003c0cc16402160a93f0039c6e8a78025801a8280022080c7d500069c802a5dd53000126fbd540050080016f0132d4807008000530ad7848006080006794b9c080d408018b90efae880120521d4005e0c6a380006100002541bb6c800808018d1003d24802228f038000c0800f5300fcc0804e080010703ebec80d404472c0022051fa8003617cb44000c081248b0001bc805408012b3003c54802a0838380048c23ce800300802351007a58809615c4bc001802abc400120803dbb000eb880260800d3f7b88c480040d5f3c0006316de8003c0d02f0006e080042d035c3c801c05e26c003e05b720002808006490224708048080240b001200803e08000d30210dc801055968c0072,
  0x9c2c800034080069d18fee8806c0800c310170408068080300d001a5080a895a6a0005441213800c4080002930f1b0804477c3a8009a0723cc011a31d10003421a9a84012208017e90026d881d8080021d0311288098082f5130004b880765abf040036080015b174c008044042a88001e080208902611c80340860da500018c80060800a31b2702880de0800c5b03e4848080081b685000ab4802808000b589ad8c800e0e4a6000b2041094002a287ce800300809739000d088056123fac00106be07400080802abb02d1fc800608d9cbd000020807e0394b4004e08025cf08247880ba1ee6d402c20800c830014d0811c0861bcb000038817822105800d808001eb008c28803008004c70054488074080006b08000b5025451001c14dbe8008a0800aab0362f480e4080e77f00081c800c08000494f5bdc8002083c2ef000340801e08016b509b5ac805a0211f0001c08008210243d8803c,
  0xafe5800168a3b34001a080184909b348803a08000e5080024b04ca95003808002f5069f7c800a1d6520008a3a96440128a0501c007c0fcad40044080035b086f748070080c3170002648104084cf910000ac81780f732c035612c9b800160800be901542c801204b9a8006c080047f080051700cd51003c0869e09000078801e2f484c006c0206c4002c080038f06889c801e0800eb902b0d0801e07018c00a255673000f008019330db2b080ba0a373c0186081da0d00041080ea080048b003a4c802208003010d37288066080e8eb0017ac802a08055b100100880a80803e09004c688062d119d40106080891b0029b881d6080aa590002bc832402c62400220812fe50006c08024080013d2895a8803c1302000026ab8f44001220585000180802a550012a080ba36487c00c60800281060620806408003a102d138802a08008e9002c4c8030050a24002a08001e70429f08008,
  0x80d5c10003b8812c13a36000280820539000330807212947400600808a6d00f7a481b20806b93000248807e080095f025304802265701800180801ac9005568802a39b0f400240811a3d0001a481d4080025f042834841450cff4000c0800eb9002964800808017d500bb84803c08006df00ca0c80060800593007e80802a036484004e08009590f1390820e08025d9029a0c802c0801237001ffc8082040878000208c7b65000014803c08fdf4001c06f1ec0056080b68700030881140800611095fb0802204a85c00ce0309d00016080d43300027c8006a420380050d17ea8009c081c2a1000620804c080317f0018d8804470e9800010080005908000c703876100240a7f5800440917e2d000010818016771005140800649005088801243b444004a0812ccb0001d08004019cc8006808015f700483881ce0288a4007c08083ff00330c80020800ef9646540807c0804b07033b288008,
  0x4e1094009a08004cf00912081be4d870c00420802fb3001d6080a008007eb3bb6e082006d29e00196a162d40006152e68002c39a31000661d84cc001c0802531001884802a080055d04927880540801367000db080f608008bfa613dc80540804db3001e54807289da680018c0d8d8000817e828002231bb4c001e0802abb0355f88078a69878001a08255a100097481180800265080039700632500bc0804bb5000df48010080065505298c800804aa2c004e08000354eb60080780801253014a50803c080314303ee18806c16a24000420a0a0c0010bec1ac0102080061100b3b8805008007c30175d8800c2fb520000c69a6d8003008108cd000208807c0f489002a208016bd00580480de04d3f002080802309024360800c080006b09a5788014081bf2f00056080a21d4874000a0815a2100040880500d9e88003674de3c00164ac8b0002c,
  0x801a2d04bd7880640801e010007e080186bfc7000a208008f503bd5481400ae26c02200800aab007a6481327905d8013208006110b412c8032080010101478080280800d791729b0802003875000301dc3b0007686b89c002a0804fff000ff08044027cf8002a25ee8c00e408064a300ab3480ac03807c003e081d6f900056881181b5d18016a080931900032c801222c390005208004091b08ac801a1fb6e8003a080351700312c8024cd365c04b001fe54005002aca401de05d96000240321d8000c733200002c0813f5500030880062a90a4000c080010f0a4cbc80c6080083f014bb8801e04fccc00400800a6100f8648038080008303091c80340800577002c1c8122080012508001b10fe9e10016080c1bd00116481be0803dc1000a2880fc08001c9009b80801075366000020800d3d00d9e4805e081307f0004e080720800dc907eccc80021e1d380072,
  0x80368b03a634801038f8d400c24464a00144080042d225988811a0800a3109f0f4800413386c005008013ed00121c801871174c002808005ad1ab26c803c0803b9f003774801e080cd3f00019880a208000df080016103129d000e058658001e0801d5d11ba7480160803419004380800c83f50800a8080001f0abd3880360a700400720805e85029d48801e08022630008048020029e3c00760894b17000060803608017ff0d8e94801207797000d4080b0e1004078807e0800a7f0ed70c825e08004430081d081960aab2c010408028d903d3248124080406700041481e808092c3007c24806c58b65c000610c0400004456c4801740800f311b0b70800c0806b410006788030080768500e448804e0801025032ea4805c048404000c082a9850006d480281a0814007e080006b2f72a080c008001852470208104164f18000c08000e3080045d02f1810010080009d080048b024f61005a0802a7300216c805608016b517530082ac,
  0x80013708001fd028e01001e0824c050007a48018080063d0dc9a4801e08001b7b3af18800c0803119032340801e080130d00204c804e080020b0dc0f880d408007c329ef408102a3d1ac00840e00cc002e01baf800262696140016524d60004408011e70026c8800a1a1054001e0de2e8001a0811be70011ec806a08000590800067c36901000e0804dfb024ee4802e080207d0233e8807a08030ef02144c806c080015b01958c855208041210111688106080c731000c3c8038080015100adfc8052080058f032fb88012080028108002a500dd0500781d3544009023cc9401e608006fd1f38a8800c320ee000260c8dd4001808008e9029224801023d2640030080044f1074b4805a0801af305c7f0800e0809c110023d4800c080821500032c806c0800ceb12c0bc800a08011810054f08038081bfa10003a0803c080276b000b3880040800833863160822e22941c019409db4c026a06c8c801e0096c38002a023ac40018,
  0x801b2f007d50805a0872a4f0000dc80180803fe900e39c8022617c58008408001331a8b00803e080035f10e41c807608007bb10c8188018080139d1c9578805401adc0016208b8cc00bc0d1ca402d4228ccc018e0804255005bc081200800511b457808354032b48001601d73c001408000fb4da7fc804e226f8800160431dc002c0812a630004b480225f6b20005c08001074c91f880100800049080016f0a0c09005046b9280046cacc2c0030109e54000608000a30e7cf0801896798000901a7960001e080568d003dd4802408002d79ce28c801a0802d07023768807c5e9b300066666e9400200807faf0082f4804823330c00f608004d50eec28800ad3020c009612f048000c0801b3b098130804e080363700a62c81100802f0b07b0648402080047f0d69f08006d776a4001c03b4540102042b5800540800ddb4c5a208054b54508003c,
  0x801ecb05bdc8819608005d5002664806e442840001008002f50113a080c2616d14025e080006d08001b714a3210504080033d2a9ea880460800e590157ec8024080006108001912cd6fd0030084f9c00360800f6701dc8880140778f0000a0827c65000774801a080c5fb0001d8806408000c5bab280803e0800bf55bdb3c800ab6085000127e3d2c002415d20c002408091f3000384802002fb3c002e02c220000c03d42800141c3220009a0a653a300000c813e0800b990035d080440801ca500a4d880de0460ac011e01fa70002a28530c002c080139128429c807c036a8c0048122dfc007a088819500003882140800e3b2a906080f807b4900154080434f000dc88110049e280036080114702540c80340803a870004ec80200802ec3001fac804608c61ed00001880260806d310002bc800c08003f111d46480460801f39004368804408067ab0055f080580806b570056a0805a04a10c003e,
  0x800305004998801808007f700ae4880140338c0004e02208400fa08016a908d15080980803e57000e80801c47ad080044080018508001a3027ec1003c065428039a01b83400620801da7004ab0801207b5a40028668d6c00060ee8300014098798006c48a7900010080325d02f550801e0801843184bfc80ea08000df1c33208048082761d0003f0804408001b76dc7f8807e0841f29000074803c467624007c0813b6b0000fc800202ff68002408467b900005080160802f570280a481a6080c6a10026d880ee093ce401a4020934030206809000f63731d400a6080078d0068e8810805f8c8002011d668001c080074b055650806ec84674002492aa9c007c03e7b4008408008f940d90480320801d7100c058800a0800d690077c4800e080123126fab8804c0800d3d018ba0802008006d902d1a0802e3d49f400540801327002cf4800608024850032108104,
  0x9d41e40206081b6710007c082fa0803c9701c82c802808000a701bfe480365298f000120803e65002cdc802a1462f8001a16bd7c0138bd62d400760803aa506d7b880680aa1763000008803a3f72b40060059b5c01da06ab900060626cd0000e14a30400100802bcd01baa4800615c3a800e00800cc70011d8804208034bb00442c800408035bd00570c805a019c98003e085f0c001660a3200080080002f16bf2080fc080d655002b1882040805035022360839008007510046008034080015d08001cf00a99900200810b5b0008f8800644591c001c08006110042b48060082d86f0003cc802602e408000a5a7f2c001242c75000262a87ec00a0bd2364024e080015b2cd6b88052395184001838abf400380801e17001964803608005b306699880100b50680048085a6f50000a8800608003cb2a456c801a01e8a8024aa3f85402ee,
  0x807f84001a0273c800160800409003a5c8020087b96500011c815a08001c1015138809608201770001bc800c020ea4001e11b9080036080010f15cd14800e08012b50177d080040fa458012e0599bc011e08105430004b0800e144bcc00104b0e4c0012080189b002c70803e02f0e4008a08000714cf66080b80800ab5150a5085788b3280001208005b31ed3cc8054081120d0012a480040262bc0018058fec00200c906d9000004801c08005bf034d3480060881b800ba040314000e081c4410005d880281f1da8005609b91400c401fdc4009008004bd008e7480aa050dd001da09ef440024113d4c00060456c800580812785002d48806001cd28001e08045530055a480aa08005a700276880240eb5a000a86cfb50000608023bf0eb69c803a11c7f00024025ba80024055740005408001911178b88066,
  0x8003cb080040f009b9d01aa08002ab3630e081984b4990012008003ad3107908052080026b08002ef0134dd00240807eeb0085ec800e0397580010051a980050128d2800049de6600014082723f000c68801c0294000018080009708001cf066b110024080c29f0036d8806c08005db01ff5081220805dc70002fc81780830aa90000fc81d40800a970290dc80120a45b0002c080044f03ecc8802808012fd1427e8853a080bbc00260801a4d134818805a062ffc00223da85000060800407046f14c03e0801e71078a18801e0677fc008208005ad1efc7880020a251400360803df300251880349e0bb0000e08013af016b8c8010b73144002009abc4004608001eb0081a88002080033d36689c8126080af0900015880340803ec30004b080d408012c1006a58808a080006d08000ad055ab504140380bc009a08003fd00724881440807b55000f90801aa3f774002408000fbb3d53c8036080215b0014a8806606a57c00e8,
  0x80047f004a40800e0810be5005074804c1f3cec005a087680d000048800c081735f0003c0800c0819cd3000c78807e08001390115ec81ee0800de5001210817a08016db097b1c80cad20b5800a2721e6c002c08005650b0b248106082e1c50005a0800ed6c814001c0973d4001a4c3ca8000c0800a9f1efc80807692b32c0006079a28000601fa040066080134f02c6d080306704d000a208009eb8b980c829008011f5000fc4825c080068300813c81020800dbd1306508014080201d048c38802a062024005208053470151b0803c11bed8000e0b9e2f10000048004619a9400120af230000208a5493000074802a080d991007c5882ce03c75c00da3571b8002809b5c8000813f19800a0080118d004bd880380800c77001958806423fc7000440edd48003cc226700060080001d0fa8d08010048f900008080214100566080c4080049d14c6288032,
  0x8035bd00719080640802e250123a88042081013b0001a4805a0801d23008bb080180800d2b09f0c08012040cd4005066440c00ac08005fb12ac44800602aaf8003604cd94000e035ab0004c0834b23000408823405f5b0003e0800b11037b04805a0802b3f0951a0800a0c876c00b6a91020003a21d46400080bbbbc0016080045d016350800e01e2d4004e08003fd01b3e8800c08004a30070a08022080052702052c805408654e50001d4801a080004308000fb1292c100548c61c8001e1ac13400460801e49017a30803205bed40078080b4c1001a84801008853bb00002480423062e80152080728f000c7c803a0801cb700f3c080c8363ad000f00d165000f402da3800aa02d1ac005e162a68000c0800067080007f0675c10048080aa59009e1080ec0800c0b03e858814e080121d1c536c8116265ed002520f1d2c00ba0800c318e2ad8800c080da71004b208010,
  0x8000a3ced5888098a1d29800f01f578800483607a8001e0850e1300013c80887e381c000c09364b100000c8062085e003000050801ea688bc00ca08000591e08408200080121f009140804c08001df25c03880c808001f72990c8800a080014b080028302790d006604a7a8000813233800b4080061701144080a2080de830003f480e20801efd001c6881284aa86800040d3e600006083a12300006c802401ece4002c29c0540042029db0011201f95c018e0801475012490801c0812b1100016880c804e098001c01c7d0022a082f07d00055c8030080008b0800107027de500364497d0004006b250014a3a262400c8080610f0008248016080002506cc008014057d28012a066aec00c208011e722300080060803c890011ec8010717b4c00420800c7719c17080080800b57057a4080c03e6fc000a808002d7048bb080962e0484015a1f22700410,
  0x23db24000c0827ad50000ec80280801669062b8c801a081d19700038080342161c8006601b17402a60ea60002dc452b380444080068501a3408026838064000a2d9660006608005e700c08480324714f0001c080006b0d75f8800c0801529011ca0804a08084ef00379c80660800869287f80801208038c5013244804c08111fd00192c801a0800083080009506d3d1003a08003b9021474800e0800a8b00170080160801a6901f41c80320344b000a03f4c50004a083823d0003648064080202d01a9f4802c494e4c004e080224f00a46080900377c000b88a8d9000b6080e257000ab4800c03818c00821bd7280008081c45f000118801c080181309798080b605d584010ccba894017c0801e2f000fd482c235bf8001f808007db0044d0820a0800089088af4801e0fdd4000440800a67101ac88010082c8c7000858800808036530024c880420804c730308b480040803a270396b48012,
  0x803f0b00ea08802293507c001a0802bf9056300803413747800c603d47c001e08000a3044fd0800601e2dc003208002cf0077e0800a080659301040480086c692c013e175840032a4804f401c00808675001df48024648dd4005a46821000c81a672000f60800e7100814c812a081ef6b0002a08048061170009608053b900099c80124b7ec001b07a12a00014046078002877b668000e921424001c0969ecb00000c80020802cb3016e50804e08009d935eb74801205af50001e080022d0b5f5480d00f88740164cde79c04660801777027f60802c1876180030080405d003f58802408014710180e080400919e000e61e4b1c007008076df00180c803008029a700471c801208044d7015bd08054088218006e26bc1c005a081bd1b0008c880a608089cf00056480320800329149e4880340319e00044087dadf000028801e,
  0x884aa4001c08011f505dbf48006080003b0d5c30802a080151100daac802a0f6cd800bc080024b00d9d0803a080043f082f2c806608038c90004b0801808000b305a7e0830c083f2f3000138801a0802fed03cdfc803c080477d00436c800ad309c8002a0833df30002f480020802c690017f0801c30b8680060ce5b7800142a3310002432423801a2080244d014d9c80920602e001b0ae074000360800115080015b0da0bd00e2100003bdb5790813465f28800e2080037301194c802408006a10041dc80b645c01000a60896deb00006c80020800a9908dc208064d3baf800aa4c0324001241ae20000a5f7ce4000c5d71f400c012783c00380800e21355b64802402f1dc01c60815f3500135080f0214470002a08009f5d316ac811a2c1d6800600800d0f0112c8800e081de1300037481ea0805c39000798804e08002e30800685006b1d004a1716e801f008001b7016f088008,
  0x8189b300045c803e0514100042080035908005f30075bd003a0804577001458800e524ad4003a080042761c3f8801e080064115e3348072294a6800080f43880012080756b006d9c81c01bb67c044c0549dc00b808001c91471ec803c0d3bb4001e6b056800e4057f30022408655d30000e8800cc107f000160800e4b04938c80140803ed700875c800a9ffb8800080804465000c08803c0800347080040f0172a100b8100004753a0f080f806868000160802239052a7c8006080187708df18806e643ad4004805ebac0012c4c31800ae0800b150019c482ca0800115028798818c759a10002e26b524005a1469a000360801bbf0062948014b46244000403510c000608243a30007688012080033708003a900cb95001a0800269032ea0800c081628006408032ed001a40802008056b100b08080a080154004e263380c001e1fe440001630a95c0050,
  0x38694025808055b1000294801208000f1139ec0801a1c10e4006a20320801940877a7700011082340a57180004ac9f20001408004cd0218c88010080004908000d303ba49005a0801ecb00177c802c9a76ec005a0801777006d5880160800d2d0056dc80b42abe14009208002bd63f1a0805e0824e9500069c809608322c30002e8807808001150120d8805644537c00ae3f1f00010808001cf080028d02281100ba47587c000408046df00a5548024184014005a0a012800907b20580042081c69d0000e48006254bf8002a02502c005c0800ffb15ff148022052d8801da080285d000c2482a0080004f080079d046c5d001a0855f4900005080544c2ba800060806ec02aa08008db01ea38806e3c769c0012028b68009a76d45400c60808bff00f678804408004071c480080040807dcb0040c8805408108df000450804a080103d007d8480ca0800259820608800e0800577026dec8040,
  0x8009ef001d4c8012271db80018413b0800320d124c007003bba4002408000e908001af0239c50030319b0c0006be6aa0000e08014d52abd5c80f008021b303dc1c807e3885e800829d9f140036080187d0a73888054080004308001070610b100b608011f500182c8004046d9400f00804a6b003dec819408121c10006948372080eaf5000110807c01e8580060080808f0001f880360f770400020397d8004608004eb035d54801e0800355212a008044080108700c89880360800ae741e214802a47be88001210b5ec001008007cf01a55c800c08007db003444804824b31c00920801ea112a5b8800a0b54ac00980800557006284809a0802ce900edf080d8080035963ee8080500801df5013060828e0f962c002808000172e89e48012087cb350000908026080a12f00517c80044a02bc00624f86b8006408043a9004a70801205490c00a802511c00c808024430bdc5c80ac,
  0x801d7b051cd88038080007f080010f03c0c90054080087102bf00801ebeb3bc003a0410100044081341d000fc880540806449000da0804208005bf01f8c4802208064f700460880240800b2d0fc3f080d2080043f0077c480120804a870004088054080c4610008a0812e080b839000494813c0800f3100dc8c803e0800257052750801026c670004808000f10800107041be102be0a3614031e287c8801f44800002d44068c03608014cb0034cc80280802ec3003fe480060829f2f000618804ec53ea4002c562e64002a080236301525080361a75e40024038bac00180c1e34007cb25bf400fc03a1f4001a6d071800161370c400ce080095f066a6080180eda10004c08013271f40e8802c939500004cd587d8002008015f70297e8802a0800443007754812c10a68c04d4082762b00010c808408009d9001c8480340800b93001854804408004a30072c480b2634ed8003242af940034,
  0xb1d410000c256518002a0800a49044664802c08012710e6c9c802a26333800840804e850004f0821a08009894ce0b480b4084504300003c811c13ea4c0060080067f319304810c1f5ce402c008c75c001008006c500299480380876ab700007c802808002a50067a4800e0b3a5800060815c1900109c804008132cd003b9480a408002d7cbb4cc8028088c08100006c8006100009d0213a88060080a5df000468804a09878c005208006470023a08096019bcc0026081bfe50001d8802e08180e500024c80fe0579d00276080025704fe04830c08027350005bc8022313c08000c48b3d0001808018a7007140802c080004f080062b06fcb9000a080023b013cbc8024080030508c3048054032c4c00480a78c2700000c806008dd52b00003c805417ccc400f60804b59001680802c083cec3000188800408007cd1162e0803e231964004e082a1e700008880166fcc3c005a0803cbf00214880728d83640096,
  0x80319f00e1dc810825c03c00400f5ae400320801c131a2f6080040539e800a8084e4bb00007880960456b4003c08002e30800623007f450246dadd0800320d628c004638c6b800120847dad0000b480bc032c5c005e080024b03e0108002b189cc0004395a84010a3a9d90002279797c0078081dd4004802655c0020509d64004808092a1004d7481540801ebb01c9748128a56e3c00340801f9d00804c801a041788000c080050b05893080b21861bc006608002ef00b400804808006411cae508458080696b011a4080f4589638007204a994005a16cbc0000808083dd0027b0801e08002a1009664802829f004009003405c006e583328003c080112d002090801808000533c4400802a09a75400580800f530013d48024a0a004001e088a3d30000a8801a059ac4010c06fe9400a4029aac012a,
  0x1ffdc00460806ffd004b1880e00801ef7012488807e084df050000d4805e0806c67003ff0803c0785b8000c081198d0047a080380802029001310800c05d3980082291b04000c08001fd057264804e08013ed0065a0801e0800ae50066b480605f6d0c003e08001e70136288018080089f43d5e8804208043250421e4800408033a300efdc8042080026b5d33d8809e08064f100c95c802885d184009c6d6134009e08016690643d88142080138700ba3c8236080092b3fef088192065da4006cc446cc01fc01a664005a07401000ec08080150041188094080144d0d35f081042015c80028084e9c70001c8803c08021fb007380802602a74c001e1654180094081991300027080201bd5500018088404f0000208082080065b2f148c80182371140032343e280034080002908002872290210032a20fbc005404828c001e04fd6800d003de18008008080f50059388492,
  0x806f4003c08995dd000054800c088dc6d0000b4802050de5c004e25df5000460803a1500729c8062080402b0215e080dc09d784b000018800c0800d2b3543f0815e0ffbcc00182849bc00062ecef8001608004090138b4802a08024f50334f8801419a650008a19a98c00520800449003cd8806201cf9c00602d370c0072025570002e08000b502d1d485ca33dce0011a291ec401ca0d6268004e043394000411da74000c094d64000802744c0058081159d002db480260cad3000b409c0db9000008807c081c8350001b0801a14764c000c049bec00720800641002d80804c0334c8005a080269b00bacc80143af8f400309ac0e4000a08046f903598880980800d0f0034a880e8080e5450008588014080064900b0f080060801ba70121cc802e08006230c2748802611cf4403ea02e0e803b4080314b08ca808006,
  0x80275501ab5880be05df0c00149ff1dc00180827d4b0003448004080059f00b9948090080022d06ac8c809218fec800ae04873400ca0dff3800d80802beb01ba0884bc317cd0012808004cd085be0805408001e701bcc880a8be124800340804e4f00804080020801b0501c9ac8018080474b015de4802e01cef0003008002690b9b5080080d1ec0006408003c70061f8805c080008b080056501f6410048087770001e452704002208001eb28c290807406dd38007e345fbc000c1e1c240006081ca2100008880420803c35051f148004080247f001d948342060738003e05557402a60405500030080006108002570ea5b10018080042d01e94080065acc74001c0802353011fdc8050028a74002a080026900d0e880b8083f4f90003a88018080348b00091880380a0c71f000008806416c7700006772e3c003c080614b001af4802008008f54809d48066083358d0004a08022,
  0x8010c100105880660918c4f00001c801c0a7f0400de0cf708012808003b902d988805a01c4bc001c93a23c00600800dd50794f4807e08067270012c080e06e9300032416d85802f80801c2d0043988006080075500447c802408014e7058e6c800e058478009608017b922a87c801c27db6c00484282ec00060800191012048800c080036d51f240803208030df033f1c801e0800959005fe080060856d8b0002b4801eb5cfd800be4fd004010802568c000808168d100062c80360804087009fd080609728900066081672f0018a48166550b1800140801ee3036b50804e0800371018cec80340800c7300c15c8008838e94002a0893f610000c882bc080a1b70075308350352e50002808001b100cf00803233db4c00840801a21139ebc801822021c001208000b502324080ac08000490438d880540803497000540800c0801ecb003d68800e0883c8700005c80a60802af1002940808c,
  0xd0930002808000bf0800683017ac100180805beb02ba1080920f64dc00225ac2580014081c187000100803a76f68c001e0824877000bd082060813f610002bc82ec08012290166ec822aca74380030ab46180022080038b08003f500e5450086080048b004d78808408005bf072a6080a0d456200054080226300565880360abf9c002a16a508000805a268003c50035001440450f8006a7c83e4005c08012410054ec80220801b6501a6b8801808d558002431062000d822ddf0012e083f48b00016c8048046234003c0805855001024803008007ed05b954803c081458b003274806a08000b308006f101dca102a2aa263c023208008a500da88806e0800047080065305fb3500e208002776cbad8813a085c1a90000a4802208015050782a0800208015d70dd734801e08ad08f0000a0805e08a234001201ea80002008005ad18c1c08058061050006c0800e5700142880147647b0000c,
  0x2cc27c007e087246f000088800c08040a3001720800a080b3930001a480bc0a57f400180817eaf00009480241cbb5400160805f9900591080500800709412c10800c0808c89002f38801c080029504b3c0801e213aa4006e054bc8001e080048b023a64817202b548000e0c7b5c00060803a8702242080a208002e3629d1c804e080044f0800653008c01003a0801357007b24801812f7a4006210000531b6548800c156b80001608cd94f00008480569d7e480052019b8400440fe114017a0817849000a18819e08010e70726ec8678100003b1059ac80060804b2500e3b0804002b6500006232fec003608fb797000018803202d6c40010080e183006bf480060832cc900007880de01f1ac0002080789700023880280e5e1800240800ffd003ed0803e4a9b84001608047870023b880540801a7b000ae080ae0800377080039701c1f500020807c31000f40809a080694f00126c80243cc21c001a,
  0x58a4240012555b40003623199c022e08000df044f2880d81b7878003215659c002e0208f8001a0800a81012f5c80a808072170043f4801008028810007a4805684d348006c08001070a0760801008002d7010740804e0801997199eb4801a0800209080023900d0d100246107f8029e080076d0075b480f8080808d00055480100800e8f647a0c81b80942bc01c608010250047a0800660a0740038204044003607c9b8000c0800259074c20800c08050b701b848801e092954009c026e24002a08006a100cf80803c0803fcd0020f880960800427368ef480be080065506162080a21d6814002408007510ce8d4804a080618b022fc081845c72b8000c080605f00066080240951f2d000018814411ca30015c0808e510019c883ba16b9b401da1a75100002080251300097480308b6c54000c3b978c005801c86c0018080027703b9f48002252cd0004e,
  0x9eed2c012a0b9eb0000208000ef020d7c804e02ef90000408002a5615f78808a2d47ac000c0800d79023664806e08008cb00f9a080d808155f3002e908138092ec00094080003d080009d0d1cb901ca086423b00013c81aa0a3a887000010801c080576100277880481d6aa800180813e650001f88056badf1c00dc7b58ec00240896a330000b4801802ab1c004e92364000029645ac0054082bd400360800d01004fb8803a0800e75005f64802c32ad4c020441161c011814669400d40e05cc018c68baec005a1c319000160800bb700927c807808003b3005c1c801e08006ad0cc0d882b40800d21165250803c080b49500389880420803cd1001bc480180801c271477f480346333cc00360806a87001bf08072080107907934480440803ae1008ffc801c03468c003c083263f0000548042084c40b0000908054028998003c23547000b408000fb080013d0583090072,
  0x8047350028448006080e257000240801263bdb4000c08008e9081dec802c08002f9035f14805218319802240802813002140812c08003010e65588262386334006630595800263b39e400460800d3d253e00802cd72628004e082951900010480a008008ef59c004800e06e3b000043b61480036080fe5f0026f4811a0c6e8801860b382c018208001911dabc8804008082bd000408802408008510b8fb0800e081297f00016c80c60806d31006cc8800c8559b000283538e0047a0810ab70006cc80320800c73010fb8803408005510070e080205657e0004208477c700008c80180843a1d00010c804208012af005618807c08018711890f081080801de100d620807808698230001b0804a0801d21024cc4800c0bcd28f000004802e08002d700d278803c03f570004a054ba4010e080014b0293c08118080748d0067b0800608001d3b84cdc80b6080483d01c358801208010f300df0c80220b04300026,
  0x80013d08bc648028ac28f400147e065c006a08011a5009588800846b7b800401ae9f800e6037dcc0070095e21300000c8060082dac06604ca88c001e08000a309d4108038080011b5bb1a0807c0270a8000208025bd022d0c8028337074001208bc50000808001df06bda08016080003b080003d05daed405008018d900197c801e0800665006da880ac25a7c00038080082900aa50803c0598580016588e1c0080080079f008f0c803608ab57b00004080240c857800663b6e0c001001b3cc003202723800480815f7f000118801c08539630002a0800e24e58400480821e830001b480c6080105102648880c408002590166e082360aa6e4062a0aaf60002808002b3013530802403ea48008402b5c00030080ac390008a0800208004e10180c480706616a40008168a3c00160801183117e408002083273b0000a480720fbfa80046,
  0x802417006e188046080a897002934801808228a9000084807408122d100025c803c0800151027c748060cfed9400120808ba300798880ac080031d3c162082ae080074b62a05c800a037230000c76fd28001a08003fb013a8c800c0d48b4003c08017a50c7c7c80460800dfd17509880c828f118005e2ff61c0026080606b000e90809c084f1e9000058808408003f5be48d0807c33ff48002608002a50b9c9c80163e58c0001408055d90003f88030114f58004e0823c590000dc808e080001f1d3e8080840807151005e08817a080793900240c8138093ce8900002480140800b2902e274805e0804d650016b0800208019a303e60c802a08005f38809a8813608004eb0053f4832008003e51da914800a08001f7029b6881700d3a18013e88235c003408011450065f4802a080c5ef0006008002174ee4001e082889b0001c0800401a5c8002c080a99300016080a23d7b640154204abc001e9aa6880032,
  0xd0b68401dc547e2c0004080317f000ffc8002080006b14c2a080302ebb80000a080a8e5000624800c7e5d0c000e0814b19000338800c0804ec1001ae080120800dfd001954806a93b478003c0bf7f0001e09fa5c00c2080025f0088d0807c06c8e8000801ce58008e03a26c003c08000f10e79e4819810c7dc013a08000170aaa1082c436be1800e2040b6c006e08399f1000238807ca31430002608000f103ea1c80040803fcd0005ac80c81f9e2c002e080fd2b00087080120800097080013d01bbf5000608009430074a080140233a8002e080243d00972c808c053ffc01a208010bb47cc408060d8a080001a0800b8909982c80640802b13000c6c80aa08024d90036b080ae091ccc00062378c8003a2e83fc0002080514703395080400800641003030805636b294000c08042d300a7d4801e11e03000ee080061f009b64808a0514e003d4,
  0x80fa7b00048080600a3ec0007808076b5007fb0802a58d07c006e082e93f0006e08034b201b800620800773002b848028021e1c00120800371372000800e386cd4006608015cd002df880760800bb704467c802401fb3c0006438f180032080082726b91c804c081213f000dd4809e080055d233c6083a8110bf001660272c400060801b2f00e3e88002080fa6d0003d4806c085963500002c8018c1f2940274086c33500012c81565d39a800200a7e7800760801ca501812c802408016c3216354802c0199cc008a09e638001e08d6915000014803a08001b7018738801e0800557030d5c800e0aebb00028321de0000c089cf37000018801a0257ec00ca4014c0005c0d8a88006c0304f0001090dbf004f807c56000e03217a000cc0802519002638800608069e500212c80061cd090004e0c64ac005e08cf935000018805a,
  0x81598f001680800e0802ce9069ddc80604ca89c00481bd5f4008a0800da34da80080042838d8005a08002ef0294cc800608104ad00331880cc08927770000608014c3ebd800960802da900961c80b402ae0c002e021048006e080245f004b1480cc088eca500010c80d6081949f0003a8819a04639c00f40800371018a8c802a01a148004e0b5ecc00260801981172cd0805402ac28000a05028c01820800f4f13baf0800c238eb8017e02dc2400b0080037300727481dec610e0000c080005904945880129fc084004277d2a000a4383eb8003c0800463d8f8e080706c0fc0002c28f58800c608001af011234807e08212e90000e0813608002c50137ac819a08001df02644081300805c2f0008a0801a080b8a500032c800606116000360bf687d000004800a0826c810002a080560bc31401c20818233000130802205235c0020080020900f8d481f6,
  0x6fb04008405147400060800dd337d9588066080139d000c548032080079f01e098804608053fb00357c805a0802e57007998803c08001a308001cf0c6db1031e08001df0800577009f9d01d4080357700060c80180805da300147c8002080045d00d238807608035090019bc807a0cf2f8005409c802b000010804808002a10461e080a808003a916b3708040021d5000080229c000363710fc008a0800f6b05b9c080120800a6f136ab4800c4650940010020fc4002a080c091000a50803202d26c000c082029f000074803a100001d11fee0801208006c5c3f354806e061720006a0804c0100fa7480142393d400e24eab6000c6081c5df000d44801a04d86002f40800443087668837c0824d91000540832008000830fca00803a4bba5400180800481003eac801208016eb000be8803028bc4800200803055005f988010080060d0731e880540aa2b00012080491f00111c8012099f49b00001880060815d9d000894807e,
  0x10e85401ba47fd60024e080952d0002e48652086b200006080279b016b548026a0b20800289cc8e8003c0c99c0003269d7a40012292958006c0802b8d00c4a080100801a89000fc0800e08000e9094324802a08002c52890108004084a24b0004088024080052f01b300802a0a938c001a082ca89000358804ca664a0000e0808f83000f04801008001eb02472c80e64ca4b8003078a8b8004605a50400800d9774001c9e319c00060800139080084100cbb9026a0a0869100000c80140801a21002da483660804cfd0035e08042081252100041c8042080064700bee8801c296d60007e7aaf540014082e37b0000bc8034080040902538c81ce080015b023a4880480801f0d000cd88186080505300039c800e080d8110001c0800c08005950fd4a8801c08057a9002e508098080edf10017c08064080079d0b9208802c8975e0003c080b0e90067188024382a20001e04b6f400ac,
  0x151a3c01547d772c026608021350021888448080263f0875e880380327080036080026500c02c801c4c4664002008a6369000044804e2d0cc80024080035f060800805e8b788c001a080159b0083b08004085782f000198808486ca00003c01a20800c6a8320400480588240006040920004e08011270036b48002080d2b3000640800c02fb28001c080116900e0108026080b3c50006748070080385700ea9c8410080049d8d0a7c805210d28003de080311901ac7c808c0805e1300052c802408000a70c50b480a204cd60008e0806a4b0003b4801203b2e00008080010108001bb0ea4f100546c651800b2069ce40008053c840052081d75f000a50800e70c96c000a080d2c70064208008080511100d37080280800175080040903468100565217940066134ae800340ceee000300801a11141cc0804a0bf8ac0064080370701dd9c80420789600026,
  0x800c6d0061f8801e080043f023334800c080b2f900027c806c204fcc006e37091001c07c42b000360800097043d4c8008080128f010b4480ca080147104386080020801e0b00bbc4801870f24400220800e7500c8b880060800a5786dc6c805608010af0010308004147138005c08004eb0fce90801c087468002c5ccd2000c4080050b02f9e8813a085b64f000034801c0800ef90015cc80a413f514002e0869511000078800c03dad0001e07a5140258081800d0002dc8254d7252c0016026070005408002ef01bdf88008080900d000188804c082411f00012080ec1e1e0800220bc1cc0042080001d08008bf07ec01001a08001cf00850c803a0800c9d009d68802008000df012f9880160800dbd07ade4801a0cca28002e08007b5001d048206d80050005808003df167a6080020920db7000044803a08032a701033880205974580052114f0c0036080033b3892c8800ccfef4000c2,
  0x455808000c40df40001208003fba06734801e065220003c08074e10017e8804a1234c4006a0db60000140800a1f01e2f88004080110b4dd510801a0803a310173a480cc08137e700268c80362367b800400802db500c4f8801207704c0008878e0c00ba085cd2f000070803a080163d0039fc80263e2f1004623125140046a129200494153b6800884963f8000e0801993001f84801814d2bc003405d4440030081bfa7000714803e0800a99011648800a0800a49665544802a0802159099b70803017bbf00008080acab0007408052088fa7300003c801408002bd005974813e13f3d8001602edc40002041a9800280816c49001ed8806e3d74a4002e67ecc0000c080457d04ce788066181cec00440801a4d029f2c815c08117310004b480640800239008a54841008015cd000ac481083010e4003415c144001246c1b80030,
  0x811767000b10800e4e542c0088094cad300002480320ed4a0001e0801237064ae480540800b9b304e8c80463a94d000560800905002e3c80520802ff900096080447d5a6800060800fd1213c74804602f3400096053ba401980804603001efc8246c3ee38002c569200000c080e0710002a88004487f20039808034970112f0811802748000560801e2f06d45c803a08000c508001af032ee1001808286570006308008069820004e0800a6f1b91dc8168b571ac0004548f64001208003ad00acf8805006bcd8001208012cd01b824800a080033d006a50800201dd940004080185500d71c8006022218006e07c5c4006655d8f0011408000fb014498808408566ff00014081f87a09300130080df13001a7081ee2a596c00e208001912d65d0818053a510004e0802f2700344480c6080a7c9002088817601fad4006008223c3000bec800481f3cc004e,
  0x801645110ec88182051a0c008208001af1b2eb080720d62240014607c9c002a030d90000c08054a90095c8806a14a624001808012df008634804808027530010ec804e080279d0b7e28815008009d9038358835647b6c400c0c24bd400be51f840001a08b7fb5000014800407401c005417aabc006e8e79800072083a81100022480ee08001394a2a40800e0800b1102cb9c80180812a87000cf4820a72aba000ac038d4800da22af9c000c0808fab000194802805fdcc00120800dbd006c4880440802d3b001ac0805a080af6d000b6c8064084b71300015c820015f89c02bc02a8dc009e08027190076f0801058815000302b1df0000655cf5c003808ced0500007c80460801a4d002e388080038228003408000b3013f208114080045d01ba0881ec08000597cdca081640802875089d888036081fef70000a4807e0b1190006008004694f61b08040,
  0x5adae8001208002a10f984c813a0308c00178080015b20cc7081c888014001086c15f0007e137cf400140804db100041c80240803ec50094ac801e2a7ad8005a08007798607a484c20800b5100863080880808c5300ad40801805ed700006082af5b00009c8024039d8c000e08011c30030a0801808f3a81000010801608981400721226a0001a0800515005294803004d9440004080037100defc801408006cd0266e480ee0800335009240807808010250ca8f0819808019810026a0802ac8b5cc001448cefc001e4700180018065be8006a0e2f2c000e0802b6f005ae8804602c424000881a0dc019608002ef025c8081e6080001d08001a3079975008c01d94402080aa72400240800ae5b9076c807808020e700074480140800355080041b004755003068903c000a0b09b8005c08000c72cbf0080a20808ecf00ccdc80c008005cf00524c814a148ac800b8,
  0x9ba2eb000008809c13bf50000c9d086801380619e804b40811cf50015608066797b7400305c41ec00a2080050312cff080081f9b20019297668401e408005b3015864801809ec040066d6f998003e083ae8b0004e4802a0a8222300000880240dd860002a081444100025c801616d2e00030035040008008037010053c0801808045af001f30801c08000e90a1d78800808002e76e1428805803b0580002030854012404c254003c080011b08002ab0869f5002a080010f03198080140cab58009c080033b97eaa0846e08154b50010fc80b407c4e4021638fa50021c0804ad5000518800403b1900006080094f01104c807407363c00040822cc000e0800be101bb3880101000047502ea8803e0af424005e59a9000012a9e6cc00140244c4001c082f54f0000b4803c121e0c0048080016f03639c802407bccc002a,
  0x181d9c04cc083a00300021c8012084531300004880140fc4700004037608000c0800185026eb080780800a7b03564080cc11fc58000608024d700087c802c090429d00001c80667d016800a208004cd0058c480064dfe48002814239800362000f400bc09081b1000014805e0809c7f0046f8803c1b1440003253080c0090080b9ef00046c81120ecf88002a42924c000e4da398008215d65c006e167b18002e08006cd007b9c804408684cd00019c806608000df08001eb02f079003c047660002e0b601c00840ae26403e61885d00316082e7950000b4809e4565180112071c1c001a8d56b0001008a63000ba080006d3d2ffc80260817aef0010308022cf585c00062a0c0000243e434800440800623031eb0805ace6ad4000611c0f000720809221000434801e1b6d10002e080050900f5948056,
  0x2bce640028080051700b3f48024023d24000e1b856000120800fa11dd47c804818064c002408aa83100002c801e2036a8000c080025f67b29080580805d47012f60809c01d328001808183970000a88018103f980024d704c000980801393006d108018030fe001e40803ee1008cb8802a01db140384248cf4033626a9f0001208003c70d2a8c800808008bd6c206c805e0806d5d00a56080420801faf0062f4803c0d9bb400b40800fd9034e6c801e853d40000e07985c006608024b5011618802408021c7001450801e08026150006048054080122b005bc4805a080022d08004a9016139000629acd4002802dec400540802755001704809c0819b91000fb4806e80f7a000181e6890001808026f50164808034080094f4843388032080025100a474806cabd90401243ca884003e0805b2b001e5880760800b299b37b48008337d84002a08000c504ee08820a,
  0x47ef8000608006d904f56c800208004690421a880705368680048080a6f1008da88078080007f4558c880080956a80030080247903a598800408000530800067098be1007416d348003a3a494c002008003050149ec8022080986b008a00804a08003d7008bfc819c034d64010822272c00920361000004080004304e43880180b3988006608002a101926c80149405ac03ca8befc003660817fd10000b4801e08023350046c880080801549005eb880700800061080013d06c7c9002c2ae5f0003c0806d9900083880220cecc4002c08001150d7bc4800a01ad78000608002e3018084801aaeb3a8005409a2a0001019b3c000ba08000a70b700c80e60800b65200080800c0320f8001601dba40008587b0c005a1d42f8010608008ef637e0c840a22ab880262080026b2277e4803208005110b59708042b338ac004c0800815246a44800e0800c9d05a9288012,
  0x8191ad001030801008243f50000f0802a0803ba5000b4c806605d4b000440c1c4800a00801c8b021bb880241f4c4002d665ab64035a06696000ce0811a4d001c6c802e08016f904f9388108080110b0013c881560801b3b01e12c802a1368d80014081dad7000110803c083e8c7000458807e0b5844000c08b6285000014802a3792100006080a5e30006bc801e0835a530004a880ac0801f990348f080260801aab01eb148004080013905e64480082c09fc000a080d1e300403880440801e010fbad0800a027264000e08029650cef00803c0806b5f000e68801e0803e2300d27c801208003fb016b988012096308100001c800c19dffc001e0fefb0001e05030c0016121f9800620800053080010f0860ed006417030400da0800fd332c2a885ac80b8d000cc0199e800d68c499c00fe02bd300078034e8000481e17b000220803bcb00051c8018080503f000e1c805a,
  0x255a000060871db5000034802a17fd40000a08001df049b2480020800d79002a68806a5815a4001a0800f4f011c20801cd49f280050083d0b5000248802a01d974008a92a0200102080011908001f3080ad500163b0af0000208041ef000ae480180259dc006a0397c8009003f498002a080244d0056f480c608a0301000018803c08000fb02caf0807808009a91a4fc08038238ff0000a08009ad009b7c8026a5d51000064d287c011a08010a30066d0805e40dcf4008c186bb4009c04377400fad3d3d000bc055c280498044e8801b601ff240024042a84001eb8043800166ded2c003044f4fc000c03816c004a097b2df00002080420803a27000fdc80549e60fc0006d59238000a083e5e100003c801e1f25e800140dc0f0003c09bca8001c0800101610b00802a1ef294000e,
  0x331d400e608d44dd00008881421665b4015c0800bc322a45482300ece4c000a04d778001208005038caec4808002a4c4000c080b7c100017c803608007cf06e860804204e8a400180855f7b0000ec802e080e77f0011d0802608020e30006d4810e08013af016028820808210b300085880740800c41003350807c080015da61da880c012dd880002080031d00590c8046084528002411016000d8080151101ab50804a080fb170027dc8070ca4d24010441d19c01840974c2f00000c804208016d90b1d98804a11f1940046332e3800140808e51001e2080d20b8f04001e08003b33775c08004080087102c5988002197ce400a8b713dc001209fc400004080a6cf003bb88054643f50000ec84304008a27542001420805f990005ac804403f0ac004608016af000bb8807a0827b83000d4c80280800af100c12c814a1a0af003786b508002f0,
  0x800053038fd485e8086bad100013c805e0eb530003219ba9c002a086b9050000288168081a1d10003e8807c108870000e080c06500055480400804e790019bc80020800ae7003e9080180800f590d432080064cf26400100804e5f0005dc800c0862c4d00017480606c8c94000e07c780005208036b90075fc802c0b7c1c005202d5a00012080ede5000bac8018081452b00228c801e0800c7304e030800c0801cb701816880800a03180058863aa800260800a7f001b7481722495b8005c4d4c2000fa080078b0775ec82a0080103f01761c8198026dcc023a1997b80062022bc40088244cec00140239d4003a08221b7000738801208000670da6c480022d7e100084b53d3800060a4ac400400800125080025101ef0d00564c9af000480809aff000860803c17d538002ebf145c0032085c9b700012880be12bbd40014ccc5140040,
  0x77644002e03925800a22983bc000e30c27800060815aed00062c8030080033b7c0294807e57a310002808006d9012b4081aa185b14018e092b4fd000010812407b7c801ee44bfdc002201dfe800501390a800660804603000f6480dc080013902162480020802e1f001e408010079aa0002a0800529691374807a1a0ae8007e08002dd0084c4804608090af0006f0801e19650c00547f4034001a080926b004288807c08000a308001070e4b41006e094d0c028c094b18900000c803c97a79c00240802da103375c810234534800860800f4d0220e481c8080132d00257c806a08106450049688024080121f2373f081fe08044db00b43c803c08006cd065acc8008102e8c0018082021b00032c80120847cab0002088016041ea40014200a8c004e0846e8002208000650d5a74801a08003b9003c50801c0802a13000af8804a01f1b4002e08019510019388176,
  0xc00b9400320aad88004c080774b001410804e080047f013c74803008028c00180800397226b848072045660003c75b238000608341db00066c801808a9df9000024812c1e8514000c40e3cc002029320c00d20921c8002a309fa4003c15ce14029a317f6802e60800b650020f48012105c48010e08009f700c7ec80200801bc50021c480161b94e0008a0800c616b2854800c080404300cbc480380805a1f000604806c03bdc40022085437f00004880740800ec30011c080fa4e2ed4000e4256900064096bacd00001880840800a75005b2081d6068a04000a06936000080a1890006c019d98001c080025900e28081c80807fcf000bd08212081624f00235c8036080319103542080ba23ac7c0012083772900008881ea8868fc00060800b2301276880146754c0004621200400b62a8b1801421a913c00c8,
  0x6715a0003005f900002e08005290171e4829608024df07203880120816ab1000e4480963f5018003448c240001808032f30005d08014885ea8000608002a5041f8c807802a83c005403179c005e144648000e08003130097b480340803637001314801e08001af02c1a880560800bb919e6dc808208003fb02b5488096080028723759481881985bc0076080071f05e470818e6f6a34007e08005d10047d880b808034130005e880020802ccb00196480d20399400096154d0c01ba080490d000720806c0800595084eb880d48727a000a8080048b0167b0803a080d1d5002b74803c2368a4001e1e8058000c0800989030ed080c808009e3d8b300819208009a34781cc811804da0c0020670b64004608537cb0002a0801208001670140f4803808011a7001924807e0800bfb007090809c080015101722880660806dcd00093481920201580058083d52900004880020823a0b0007348004,
  0x80040900425480540542c40012160488000626ed340020083187f00085c80460801efd003de080ae08012d1052cbc81b620653803bc07e8e0012cb823080004080074f011dc0800c0804025017cb8801a0801e4f0d30548004086793700008480060804cf102e4a080e408060d9001b788002080015123bacc80ae048478009c01e280003a0800dfd029c64800c08016c3006d7481200800fbb2d23ac8054c9b07c00089521e4004898f59c00640802ae30008c4803e080085f02a568802e1fd84400023b4ba8001c52ef9000aa0801f0f07e46480c0080c4d30004b48076288ed0009007cd100096052b6c001a6590500036080da290002d4803a0c7530000608003d100c4748002080017508005d500ad21001e0de8b405f2538d40029428f5d8002008016b5006d1880100276780002080122b2d69348016080094302ee1880120800a9310518c8002,
  0x80092304eeb4804208634310001f0814e0813fed000984803609d158000c084d551000090800e080787700027480060802141001168801008002d7022e48806211aca400160bbf0801b81ac6d8021c08000f1022c90842608af5a100004480580801ddb018eac80363d47d8000e0803ec004818b8fc00040cc054001a514fa0009001c300001c0800e710726a880440259400022080260b00237c8072080528100b0e88060080028d09925880560801f5102d35c803a51dc08002c2e87a0000a08017c92aafec800c0d404c003019587c002a0803001020a00803c0818e4b000a38801438de60003a08009ef00b37c80120800c1100322880b608466d300012480c408010c10043d480420800293080050b00777100543bdac8004203453c00240806d990014dc800208000f1010d68800c075040000a0803d37006f3c8036251040007e08006b913dc04802408007d30079a4803c,
  0x58861c003c08004bd0351c480f408001a5008dfc80360806265000df8802c0801145005b3080280800fd900318080566449bc0492028e70004002fd30006608030d101b89480180800373035cac804246d67000080869e0000c0800773004738801208019fd00564480340800161220824801808008e10035c48006350040008a0804f7b00a49480620801bbf00863880c60800dd30023a483f608000ef07bcb08012181834003429ef2c002427fdec0002769aa80034028e30002410001f3036af88048080101f06fe2880ae041d540006080004f080006b35d81100182a1140004e08002ab04d604803008058df006234802a08028ed004230802402461801dc080a5110011f08018080009701c3c0805e5b394401560f63480092079e1400160bc748001a081d7730000ac805a082924b0002208004091858300001881a41414b001c408008690d0348801c19935000ce,
  0x207744002a08877cf00003080080d05e000241c1ed8002e8ee09c0042da581804ce0816033000a1481980f1854003e5994d0005408001f34aba0880120631c400a20802c930475608096202dcc00184bb17c009c408c14007c080a6df003054800e082d13700056880480ca8b8009c0803bd103f4d0800447bd88007857b238000e26b964002e8ebf000050060ee0009008000c501c640800a082902300009c8020080194901ccb48016083682d0000c08014080037700d198801604af3400680989740010080022301a94c801a379df800400ddb98000e08036e9002c6c8352080051b10642880920803aa500202c807208000ad216a0080e20800fb500456c816e08003b9019320805008001010350c080580807d09001dd0800c08001192eb918803208027d100148c80220800427070b3080500ee03001b40c92e800a47a42000006,
  0x8013d5007370803c68dad800420800617003c04802ebf0e38005002241800ba0801433001504805a0846a510001908220080150b1e3150808a8a42cc000204205800300301480066084050d0000ec8012080de0b0003b8808e08005111b82a480863982a0000a36d7dc009608027c1003ae08042086a6c30000248056080bea90073f0807645fb04001408013490027bc807e08001990320208006083d4b300033480300803103025f0480180806fd301556c8082080134512d1408020080025900a100807201ace4002a080035f0800853004589000a8595e4003612136801aa2a1aac026408044a101158c803e4587d0001008007bb184a7080500883a470000508028bd70e0020cc7cf5802d43146a0000e593e9c00d00810dcb0001a48014080144d0b05cc802a08021af0018f88006080491f014dbc80060de6d0004208001eb1ef4c480dc0800b5100873c80180800515031df48030,
  0x8000ad06e58c821c08004190080ac8104083a24700067c8030047d2c0066080153d06bf08806c081b9fb00010080be08012df28b33c802c08002dd1c625c8046bd5520003e08cb94100002c802e0803127072ee880de0800e2f05fea480448e349c0036080076d1f96e8800608006077d137480340805e070028a4804e08006ad02a28881e808001f7019b2880721913e400fa197ca00008080bdcd000370801602febc0030080187f03a3a480120801381000c608284080968f003298820e01bf540074080a8e5001f9c801c0488940002228268016e080a22300319c800a08006cd0c57d8802a111ec4003008e9a4005c08064f900affc807e080001f08d500825c0801b2f1a3478812e0801a350032cc800608018d1000be0803409633bd00001880301704a80018043398005408014e70024c08138023730000808026ef00ddc0802e08004c101437c804e08001f75eb5b8806c1b585004740817d4d0008e8805c,
  0x80051b05dbdc805a0800347059520802008011ef3f30a0800a05d774004a581d380066080009d01dc54800408009eb03957c80504acb84001035316c002002ba74000a08001b10673b080264acdc4003636c8f8002e1800007080001dcaf83d002008002c502f3d4802a457918001e080673f00088c806c02522c018c43395400520802a8b0c6c788014358e500256080a37900090c83cc08007450326f4800e080366d005210803008043570003b080a208008530074bc800608002090137e0800c080204d002d0880820800059080062b032275006e08647110000688030033158001c08000df03b550802c0fb3c80048034448003a0b99ac001e0834d35000048801e08584a500008480a208053e9000498804a0806109001a9c801e08000c708001b7187a99003408013df0012c0804e084084027208001c902f140801c0604f8005a16a85c005c0803e090008148024080613900c22480461208b801c2,
  0x80cf190003008116089bc6b00004480967bf0b802f80815d3700181881140802d4900201081e0d9293000140802eb100095880480fe1c801ae24cad4005a08008830057a8804a08198410000f4807e055e8800460811eed00012c802c13510c0010068e5c002c0ac3540028080f9fd0040a4801408005c9010a848006295d38002808060e9019b1880140803cb5017de0805e0595d400e6081fa33001508813e241234017896519c027608000ad08000c1019bc1000e025a24005208001eba5738080180800581017eb08098b78ea0012008039eb014a20809c080008309c09880420802b4b0360ec805e04ba980078b65f9800564e0854002a01d108001c08000a3080013d055141039008c944900006080a2030a2c006e080006708001a30e0c01001c611aa8005c080085d0456708028100740001a02515c003c08001a53d5ff4801843bd4c004608017e1001ed884c2,
  0x836f2b00028480b8940b5400080f8714005408008c300358c804c080d9eb00012c805c02c8fc003a194bc80068d43c38019e44a0dc006601c43000b40802d3b0683f8805a0815e9f0009ec8022081d9cb0004508054037998000c1300b0004a021064000a09ce5800240804df9033ea0802a080271900144c800642aec0004a1ae3f4002eba23d0000cb11458004a0f45f4000a04d4f000f80801a6b00aea0803a01988407ca026a08004008093c70092588056029c7400be080002f21cb10801808033cb030cc080380802ab90984b0802208005cf00b5d4802c080025901df2c8006080188500857880040801253281e20803e0806fe3000b9c806c188a4c002e083e2eb000510803808000e535a800801008010f30bc160800c0803a6702218880084b543800f00803923009da88028080010fd9357880c887a11800660807a5701289c8016,
  0x64668020a370584001a70e7300018080139100c860803407333800620801ad50030dc806a01c92000560af02400180802ecd0035bc803ca15e4c00040a30f6b00000c800808003fd00399480520800335074f108020095d09d0000108046080003b0eee9c801810ee04003808019ed02a3a4801208010fd1d3fc0808a0354bc008489a98c004206dee0002a080193101a7ac810e08016c300203080b808002a100cb4080120802f6f00051c8066080019101fa708068137000002e5a059402ac0832fc500039c81b223d38801360fd3d40002080015d080028d023339001808001cf1a625880061be00c00120801d21000f0880dc0800f7f059820821808107000ae0802a4f0012948010546624002c9e5cc40028080c4b70030cc800cce4594001e1038780032080d825001354801008047b10004ec801e08009a3036b28800208082150003dc801e09f92805e2,
  0x805827003478804c081802b001230806e16230400640e75c400ec41fe0401140800ad91d011480222e2108002603e644003c08007091163148030208ce40016080036d27d5d88008076f4800660c7e0f7000004804808069c1000404805a1c5538001c08002bd7a80208062026e9400b24c5e88001422acf0000643de6c00060ecd880016080078b004aac80489b3cc402e44669cc02200801b5500d5b480540802405001bb4804405f30c001208da6000a61e49140074080019100add48070081d63300183c802619d4800040041700002661f49c00e40800ed11830bc810c72ae6c0020a3c8ac00be08191ff00052880020e4f64003a036f60004a2c739400286cacd40008080016700b9a48024360d5400420800a490869608118080055115237082520802c2f018bac81e00304a402fa,
  0x80465d00bd78800c0800b3f1bf150809c3ce35800140800061043030800c080dd6f000ae8803008032f907253880909795080036047a34004690efa00078235890000e0867c4001e1a63a8009c093320002a08018fd008a3480045a45b4004e87a968013208001fd58cfa4841c0bd754005a0e4db8001807e71800c6091b1401860c9790005218000113e9754803c68bbb4006e03b228013608017e9002ebc800603af20004a080004f069a9c800408cdcc000e7e9d280088080189b24901880f08a0b280066080d2fb001af4803c08057470155f4801408020e307259c803608000b5036da08030088a1550001008024a2f4480022080a4e10055bc8008080010108ef948142084ed870002a0809c8fd7f8009012db78024608005d1010e0c8216081069f000570802c080096b01bde88042318244000c08006410c30dc802a,
  0x14f40000a22cf91c001e03bb80001e080370300066c806203ab80001e83d6ec000607d908002a0800b57006dc48082052da00108086c82f000090822a03c9440024080254f000754800a080595d00162080140802fb3000638800a080718700c504801a0800607225830802211510400368f100000020800b5163577c800414ec140026040bf8009402058002162c0d0c014a08000f1080018524c3c1031a87836c00240806f79004744804c08000a3455b148018284ebc003c081930900080480180818ac70005ac802c08004a904567c801e083fbc500004080660800713296914800402093400c0080062f00daac804e0800287404190801a1dd44c021c079d44001808008bdc9f514803c08033ad00dbd48054080095599b51c8084092c14035808001390aa1cc800ca12a4c005a080ba070023d0801e0a182c000614086800540802e39003420821c,
  0x1b82000060802d9d02bd548018080808f00020c809484b7840002080035f08003d700b7390060628a68002204692c00362d3798000608058a9012bf4801208000bf35be78803808bf003000058804203862c010e0803f0d000c288190084e1550002888186082234f0000e480720800c2f00c5b8800205abcc0090ca1cbc023a0800bc3001820829a01ce1c00ca01ec7800420805ddd00225c8024080010f0800223026e5d000e01f7300042080042d0721f4801805ba24000a0800a8505d5b8809c08f4f0001802be0000140804ed100105880460f7f74000c080002f08000e560ee75006c0812a7300015c800236e9a800120f8524001e05f308004020bb48001a0217ac001e9ffec8001e080fee9000134803c08573e300010c80de080011501a108802a0341a40034029c04005a080201100802880a408000a708000f10160a1003c0803109001f5880f40803ec300c48083c0,
  0x1ef42c001e384f30000e0470140006085d0ef000158806634abac001808121d500073c8030024f440006080078b2f5600803408007450c6b888090080008b031ba8849833a2480122080033700e98480a00800b3f1dd7ec8168856164008a0800b1102bce0802a186924001208001510ca90880d208155030011dc80865cdc280006035cec00b40800be1014314800a080022d0bec5080fe01db04000a573ea00002b90c74002208001bb33cd388056056494000a08006bb0aa6e88008046a98006610879c000429f85c000e0803941001738803ac932f4004a0804ee9000e30804e08000a3140054802408001a300c22c80060a5020004e0c275c0010074ea4001a316450029408005cb0d8e0880ae0801433006fec81f6080002b0936c08120080032b07f38080aa12df6c00222cb63801d430e1c001ac08004e101a9a88024,
  0x41ab7c00a80800185080027701322500f01fbfcc00427a30e8000897e428000c0801c2b18ef30809a0802e3f037f4481b804e85c003445bd0c00c8b76844000a398fa0003e0802a6504931c801e080201d022238803401f080003208013c300146c812608fd10002408000adba2c08801002794800140800fad02224080220801ddb004f5c800608004eb4760d0806e10c28c001e4627d8011a81d0fc0328080ace7000ce4821e08024f5000b38801607563c00389522ac000406cf9c0012080016103b4f08012080253107c3bc80303913d400140801f0f15150480340802cff02ae7c80780a15a4003c0801a5106e244800e0802f750109a8802e0c8dfc011a206c5801fa08002690bd63480f008016c320003c800c1a8eac0028080092f002db4803608000ad08bc8080540808fef00184880d47df23000280805dfd00aaa08054d125780036,
  0x544048006c0800a310613c0805e6098c4039842c36401741bb62c0012080578900257880343bbfe0009008007ed007a40805a01bcfc00720800685002cb8806e9069dc003c08038a7012814803c08a29c019803ccbc001c0801115002424803672f258000608030290148bc802008017f3004f4c80a808f846d00001c8010080585d021dec809c01c41c00f0080006b058c8c815808014e7220e64829e0803ea1002778804a22ea94007c08001153ededc806601d610001e023b5c00740c4e1400344dd5340296038998003a0a5e62500000c8020022e04001808054fd0011b4805408029230d5164815c08007c34f3a6c801c0802d070957e4800208174a10001b880760806fd70110dc80680802665006ab4806415672c016e01d148001408003a920a470800a08eefc03e40803979000cb4801e08001c98711b88078080130d087a38801a081c4150002448064,
  0x8011810206ac81f20802719002f288230021e78000a080025902055c802008014211976d480040800e5926dd1480060801003045330800e080467b0181f48022080089f001cb0805c08014d5005348803c08805490000a0802208002830819e4800e08014a1003440800408225d900019880fc08184c30009c0837e08020270018e480020274c0000a086755900012c80620be6580040025038015633d47c001e0800bcf007b00801408007bb00e6a8801e0802f05004bbc805a08007b504a2d880d00800167018018847c06491000a80801127003a00800a080148d0056dc800e080150500be10801e0240140010080dd1700159c80020802bfd0162108028035ca0002a081cf0f00123c80240685440146080020b01bcb8807e454e44001201eb4800400800b89009438803e0800d791fdb6c802208037a900139880020800359ca6214803c3652040096083bb4900005080be0802cef00576c802016d77c002e8d38280020,
  0x800c9d3e135c8052080059f2da9b08036080ecf50044dc801208000b5080031d019801002001de40001e0800e9518259c8028080083f002574802608042b5009b088016080019102f99480420835b27000528801e43af1c003608012290e5770805408003cb1f210881ee0800049085ccc810c0801633003d2c8224080958f000464845c08009713dfa0c800a0803a13000a20804e0800e71002b8c803e06e458001808146150001e880460802e790067a4801402342c002855fa94002401ed44002c0802b4f024524803408001f74fb4ec80721b30180026082b3190000c48052081ec3100013880743ba7900190080214f00d4d08054029c8800e0080be6f0003f88024ce42000046104e44003608012bf0021d8805608885c005e080015d08001af02d72100e601df4400be1ba6f800480297480018089af3f00004880686b3d08005208009d90016bc802a085635d0000308012585bc400e4093596d00000c8084,
  0x2c5a10004a0559dc00120815f53000238801c08007eb04ce00808c0800a750fda488172080144d05508c83ea0494700080111110003c08014e3006bf8806c033be0003c08005cf03fec8800c6fb530002a0801ec501666c809c06b4d400102299d40068080823f013c4c806a08022b7000c00806c085448b0000a8826c080159700c77080641534080014080b91d000c20802e0d47cc00240802c870061ec8038082684b0000dc80ae0800305108d70823a08d7cfb00003481f8142244001006b70c001423b04c00940801e4d001a9480060805e27008850802a08161710003fc80ea06013800360800727006804805a089f6850000188006080004304bf6c80060800a8100339080801c7a7000660556f403ba1ce1900022080038f588c5480680a1d1c001c080d28300012c803208001b11705c0801c03c288001808007c98ad1e8802a08019fd06645c806008017b30067d48008,
  0xbf91c000e1b110000484701b00090043790000c08006b9006d8880160328bc0128084c2dd000034800608260170000b08018080059f1152808018080ee7b001430801c03d6f800260800d2d04192c805a0495f8006608000ef1d423c80180804ded000a7c805a0f37e800240800bf5003520802208297e500026480240808dd900335480a2080107301305081100800617005dd080ba080a80b00454c800c7fcd3c00ee0800d810016f880264cdfa405b8081215d003a7c80460800edb4c4880800208001df03aa9c80040800805006d8c80560ac6d85000008803a080141b069e1c801e127b48000232410c000608130c10024b88034028b60005073210001060808a49000264804408011e70208e480ac05c82c005608072e300066880120f4cdc005a0802b3300083080600800125011b30801c0803b9b026e68803208017c901148c80422abad0001002b29000e40801bbf015d08806c,
  0x1b3b4003c080188504e804821c08000296d778482060393b0005408016b503f968815c08006f1213c7082080800295341700803e9cb7d400120b46e00018694c100028080096b9238e08018602010003c1f0ea8001a183d24004619ad78008c0828c3d00022080280800827600b108026075424001025ce9c00d20800257525f00804a08003a1011cfc803a0800065080007142538901a40802f05001d1080de08007e100acd4808008000b5048e2c8490941fac002a08000a70800337095881003c08014591199288020072f9800480d57e8003602e27c0018137624007008030d7012654806c080006b08004ff02759500500802f09007afc8006020c1800102f338800181952880092b31f4c000a085cbe500027080a84b2fa000083114b0000c0e15d8006c08058a9000460800c0546f800f00804a81037858802a0803c0d0146b480540801f3900437c8028,
  0x116f6800121f2fd4008a0468b001800800ddb56ee70821a0804307017f34803e08005d500332080100823c59000300801e0dabbc005a4dc3700078080476f0004e0806e090873700004c802a08ac6030000508018080157d03464080360801c2b00115480a2177370001c080059902e5a88054187d700024081ed19000b28800c1b5c10002a0f1df4004e44b560004a57b89c053208011810ccd688014080463903ddc0803a0803f67006aec809203435802940800c5f036a0080520807e4100030c808404c7dc00080260fc000a0800ceb6629708032080210d0190dc80280a6c5c001208002831a4d68801e1ea4dc000207b188008451a03000460800595082e548048080006d0f8fc4810a0800043cc3da080dc034788000e02adc400b80802cdb0022bc8084080ded10035ac802a080003d08001610471c100500800665002ae0801004f980001a080028300716c8010,
  0x803f4101ed988072094d49d00000c80140800aab004f94803002c314004608009f531005080080800cfb10a18080720800bf500365c80280805d0500ae84803002d66c00568bebc0002a08057b5004844802a040018004c080467b000c00801a671a04002401e9c400a0231e64000eb548d8001208001b175d7ec80480800469006f94801847fda40028080384b002b2c80182a4e2400080802a8b001784803c9bfadc003008077a70150ac804804c144024601e340019609b261b00000c812e0800481140cf8816c08000c1080018d02442101520800a9f01321c80461560f0000c08003f5080074b003919013e085e6ab0000e480260804eb5001db0800408054fd0003a8802c0accd0000cac4f18001208004eb0035b48028096ecd300000c803c080004f080059f0361bd00ce081001b000890803a080321d02706c821284d2e8012a93b64c001208000c5095ac0803605027400d808000e302520c800e,
  0x50a144000601a8b0003208038e30154dc803a0284e80060083854900013880a81add98005605905c003c0803e0f0037848016040c68002601e25400dc6103bc000e09d9537000008808e08010fd0018e4803612cb100036080001f16f1c480064e3df800606de34800061d9f34005c080cce500029c803a0423600134073b0800d8081af8d00008886b85c36280054087118f000030803e1f2494001e080051b01902880340803dc902bb90800c0801ad71849c88080080229f01b158808e080df370017dc802601c8d0009408008bd008c2880440807115003760802a1b8f1400280800a61004164802c0c2be4004207c6a0001808b38f10000b0802e08007570cf06c801e04c5180026082ac7d00007c80403df9ec003878fe6c00160804679027c9080722144ac00a86f879c05d08cc6ac01d4042b7c0156,
  0x80745d00333480421ddd10004e083c089000314800c0807dbd00298c8040080011b2cc5ec80200801d4b03e65c800c081f5b50002148012080025f014000804602f90400360756a803f0080240b011268801208000fb1382c4810e025968013a080023b19c9e480f608000bf0cd52883660b246c000c0899e2f00007c800a1f5ff0000c025ed8003804b118003008a202300005880040800371074520802a081f2950000fc8038080017f7c1bcc8036080035500ef30801e081a2a3000214810008002410928ec80302e80fc001e0800e5d0011e8802c080249b0ee540801eafde7c003c052654001603c8a001020873cc300009c80b608002e36d285080940802ba3000b28802a065f1c001206c5100048c3bdc001ac01b7780666080368b00ebb4803a0812d6100031880183fea78002403ddd000380895b15000040802ea3cf1400180803afd009d8c8038276ba40004,
  0x800aa914293882420805bf100f21480a2046fc0000414d3d80048820938006c080052f0197108024087b9eb000108836e08000d3080021d0299ed0076080035900744080080f8e1000060846da100010c806008041ab02317c801e08007450023c880b808001c131600880060777cc005a0800737068268803208009490058ac8028080154101bbac801e03a638000c0271b000d208013eb00350480141ad35c001c0834b4003c11c8bc0020726d64004ea864e800643d3dd000b60800061080006b2929f50114082fa8300005c82d43127740032084996f000070848a2c9e5c00123111a8002a2cbc14006008004e111fae480360804e8b01ecd880140de5900018026ae00072c035540010073a34002408001f301e54c8080080285d00638c8024027cdc00660580c0000a07a1840008081241300403c80400aff44000808024cd01c034806c,
  0x4e354005c08025f900151c801c08049e10084e4800c0213840006548c28001e022c44001a0208a8004e1c649c02767fad40018608007ed084e848064765654002a08009a30024d880060822f910005dc8026080091d00524080460800eb9082c74800c08005f301728c80360800059035550802434f008005408265c70009c080140801069004c78830c080422300dd8080043903d800202b239801fc08001df0348c0800c0800029289f388096080c59b00012c801e47acc000140803229000898800a203c1c001223aa200020050d2000300800527004ac0801608001bb008a0c81380800c8300453c839e29729800461b14640036080253d001b9080020887f1700007c8042112678010c0802be7008f1080980800757176420808e024bac002008022870284e480060986980022166c2c0018027a8c001a353c50017a083f1c300004480ca,
  0x4cefc00120800745013e78801212bc7c0002ada01000821d7a74006008255ef0000fc8042049e780210080149919189880740800be1949000801e08022f70021048024af24fc007e08001cd023c8080300800dd50192208354080464502d39881f21d7a9c00220450900014080296f0028a8801004633800480bb968000e080417b00ce3c8042088cdef0000c8800a4bce04002a579a5000300e5fb0002a080059f02dccc814008013d5049b44807008020ff16374c801a08000654c5ec8801ca334d0009c08148990020888104073c7000c402a19800d41aee80012aa2c45c009e0803ae50282108016077de400847f613400380ff5fc00460800283015b40801801e9f00024d34538007a080022301b65c830a0800d2100ccc0816408015d70335388006080013701b814801260b76800a208058f9000424803c08000c7019ce480a0,
  0x128584001e0801feb01d230815008002810460f0800c082169d00096881de04527c01b607ecf001e22269c4002a9bf3c8001210561c003c081ab810001548052c775c800b47a541001ca080283d009bb4808e08011ef0c312080508f42000046080521f0055d4802002267c005a076280007c07c69800360984840056d08610000c05ce18003c080007f08000a302dfa1001c080479900064880360800377009a14804249a56800e001be0801ce0800713005d4c82b20800851534428800a0803f59024e4c801e080102b5afd68804a0808a7700761c802a080033508003cb0062c10094080002b08003fd08d8b90054080df0006c1de2780030120af800360804e3d0006e4803c154a94004e08000c50124f88014945f70036032a7f0004c08000e31016e8802a084287b00051c80da156c10005a20ca4c009a081a8f90020e8806e3d5d540028,
  0x68ca004220b137402b8029f9c00820803b03003ca8800e0813f6d000194800c0802b3301705480280d910400360801583001998802a0800335072f2480120802acd01524080480800abd030ed0806c0ea2e800200800c25018d58800a080041b01494c8032080076d3bff608040080010108001b70784e10044080305b0024e8801e0801a110048ec802a665018007c080044300f9f0800208067bd006734800c08001eb016444803408009eb0327cc80e4080023308002b3008845001e08001fd286a888008080e0f90002f88084110110001003f45000424b942c0024080065b02d4ec801e08085cd005988842641b10400120372a800c608000b32e78148020080003d05e9ac80460801b25006180802a919a64005a081980b000228802406f150000e0220fc001608008e10055f8804a080035902851c80060800d21001af880060806d3f003ebc8078091834001e1e8750000c090d28003c080fae7003b80802a,
  0x8002e30056408012080031d0399fc80cc080031300be7480081f07fc001cd3947c000e0cfe200012080026b019fb480640800047046014805a0800f170421808026080040f00448c801608006b96a7fe8807208594b50001bc804a0800209080051b00e051002e0a3374005670ff5800ae08005ad021e5c810208007c9222208839055e74804d408198eb0006e0801c7801c8003c7d9430000608007572f2a1c801e081ec9b0000a8802608dc140010073b8400242caf54001a08001910be78080400814b190006008012cb5cbc003205f4c8002e16bdec0002080080f00fc5880040801525026010803c082388b00010880a80823f930006d8801e0800a8502231480560805d050023e0800408003e5003f1880422d5ea4005418ef0402900ba6ac00480803d73000604807c0825513000414803c08004fd08005a7005a5500080199f400100800139016cbc802c48e7a4002a1908100028,
  0x5dea000cc088de8000c080221b08c5508048080696b017760806605f5a4001a01d1a0004e034a740066080016f02dde880580e9208024e082532b00022c812408000710c0fe482f00829e97000284811408000f1456d9c8006096d20f000010803a35f25c00e604f2b0002a0ba64c005808038cf0672cc808a08b7fdf00007880f241ab6c00a808000250a279c801ed0fe08000a08000c702817c800210cab000282c832000260e3d6400040801e0b002cf480060800e1d008e8080180800e5d73f170803222c834002e080023b080036d00a411001802cb2000260816405000b6c802e080050901df28807e080451100f3e4807208051170004f880722be2ac009c82d61c01c8080009708001cd06975d057e0821d3f0009108028080011908002bd06b76100ae01a91c000808029a101eac48052080011508002870d93b100f0080d92500111080800804c67001370800a21099c0014028bec003a,
  0x213ac000409c6240014080029503d67c802e19c200001808a6ab7000090805c33449800464bc5ac0008081b70d00011c81502703ac000c02894c001c0806c050157bc805a080364f00046880660806a4b00f99c805008002cf01ce9480dc080026b080057701449d00020801b590b5eb0808e081ce590001ec824202b6900058080091d047220802a0804d83000a44804201e5880132080857b003c6c813e08004810033d880bc080097706c9d0828e0800025b6bb7c806a0a6a4000020809151000a34801e33920000420f6d94005e0249c0002a14cbec004a03ed880016080102b03654c802618da20004c0803c5b0046f8807e080657100030c80bc08042c50257bc802a25a8000246080360507102c829a080043f022040805201fcd400120802a4f04f1b8800c024ea0002008ed3ef0000208010068d00003cc61b4800902203c800200800f6700beb88064,
  0x80023b03b7cc816a3f1f90003a0800c0b06d1dc8014080595700d6c4802208022e500d5308018080045dd07b80800c10a928005a080002508bb3c814c0802ae303fdac8622441978001e08004c13e237480ce0803000006075f4c00f6080097127f5d8802803c348000c27f1e00032081d55d000a1c8042087079900003880341b0f3000720811489000dbc801408005d100ee3c8018080051139e744802a0801a2f0dc640806c08005e7011b88801008000c508002d702599900a80800af157ef288044088ebd7000050802a0821d790001e4803c61f9fc0052080078b038580803c074c88000e2982640034235f14000e080078d45267880280815fd3000768809e08004a301738c801c0801697001554810ec6e8c8008408001e714688080a20e091c03b0083cf7900064c817208f5a4300004880b60800aab0234748066080014b62edc080ac1828080092080b5730001cc810e0801d53038a68800c080059300fbf08042,
  0x41d4a403aa0811a5500082080ca03c54c02ae080bf870010f08016d3944c004a1bbff00004080220f00b328802c09bf0bf00001080241d93f80088080009508000b5234cd900320805e0700b7dc802e08004930e053880080800fd9111328800407f5600048080152b00489082660800dd30c658c8138023e4c0028023b2c00501c45e4005e080023b0074888006081402f00012c80b4080074b02e0a4806215b4b00534080044925e0b880ac64ab500024080be5d0022c8800608068d10003cc803206abc8003a0800137093f24800208267e3000200805e0a488c00600806193000e048008483ed4000c080327500046c804c0850e0d0000b480960213180030080321d001008809810925800cc05a3d000a80216e0001608004a300b3f480122470500098080795d0165e080060d753c000a08004bd653880802a0948fc00247a292c002a08447830000f08096,
  0x323000016080143301854c803601dc58004e080d655006dd4807e030d50003c37fea800202297c8000a0800d81043ddc802c0bcb94005a08226250000b881300811f39000798806650c97c036608000d30e3d00803e0806217012f1c8024312e240048081d95d00008c800c0cc674003c08008e9002da48024080033b029a748018082b1ad0002b4802801ea5c00560f70780028080213500808882d0080081545745881f49c72700028080b5ab00948080d402b5e800460d50fc002a080080f0051d8801448e990003a097dc4004a0c86c800ee31785c00060ff4e0007a08007130098e481da08001b108b0a88018cd3888002a0804a450134fc807009a9bc006e01b5180006b7d154006a0807b1700139880240816f000446fc7880006080006d0d732c802e0800067080010f0389a100ae0800eef01455c80420861000066,
  0x8055ed0006d880240809dc3004170801408014d5001648806a01f6a400920802af1001310800a08007db018d44803c0802fdd009c54802c1d32f40018085215f0001348046080011b080033b010fb1000c8911380066081d8910003e480ec3a23a400280804dd700035480207c28240018082f63500014c804e08000bf08000e504d529001c0800025080010d0e51a1005a0802395000dd48090080042719af94830008eb6c018e0800f4d1c2af0819c0808b5d00085881200713b801860805a950161ac8102075108003208e624001001b5340042665760007a02153c0006080094f0242e0809681e4f4000604112800240813aad0015e0801e06881c000c10f064000cc3e93c0094027f3c002a08004bd0042a8806c08006d90463e0800c2b867801340800e9b006f2081b608033ad06181482e20801ca303b170801008017630eead0800e0298cc001801e9a401000801c19002dcc8122,
  0x8000b30149c4800e082e5fd00038081aa08029c308ec24800a080047f95e72880a20800cb500138c8024057dd40072037c38007a0f815c005408408f50003ec80520809f3700034881265e68b401b22c38180048080010da1a56880180850ca50003688036080091d00310c811e080020b010350804208007d300a2e4805c2d694c00fa0800a750a66208048040d10018e024f4c0274088ee3700003c806236908800060264340012bc1c5800820801e71090c9c80020330500054080101f050228807008011ef0e39b880540808f53000420800604095c006c0bb0d40036021c300032083645100004c809408002dd0263f481b2080047f00682082160804fd9001a9c805e080a9df00ce8880300ee5480026080018d00ec24800405a86400060801b5902cce8807e060f8400146c7d6c002e08001251ad948808408022850563d0801e0e8b3c00060804be3039d988018,
  0x80562f00aa1c8042080246703c4f8800c08020fb00f2d0800e080352d00667c80469dc39800180a168800562e90c400460626a000c243679c0042238ac80060050078010c08004d50caec0803c08006530624d8801e885e4c003e12421000300804c7f0080b0800498c68800ba0807e2f003b1c800c0804fa500549c819a080224f001018830a13e6cc001a080a793002ea0801222a62400ba0800191009b98806a08006cd0333fc81700802405017984802408060d9006b9c800c08d6513000014801e028b6800160801a89012a8c805c288bcc003c080922f00ad3c80220802e93040ba880140804d8d022fd080340805053000618808620cddc021c6f531400600800199353be4807025c8b4003008001b703c6cc805a05d57000c608022210175a48014080121f015cbc80fc3f64340334080058f915ec4804e0862a0d000120804a081066100205c803486fba40024,
  0x8001010689088004681ea000200d9ee000ca080ae8b00192c800c0ea9540026168368001c08021e9000690804a1095bc004e0813d57000e80803a01ac3400124d81e800060800d1f007c44805a0801ea1013c3880425d6ccc0356074908013c0800059080007f382981015e06f784011808044d7012ad48008acb8ec005a0800779003c10829abc06bc009a080405d027be880023d52840004122214004208005a70efad8805c2fdfe0001008001d3b9340080b00801597025de08036080020b00fbb4800a08003d72b8c6080361f152c00060805db9004878800c0fab90000e06b9d4003608002a1005978802e08005150149dc801a0896fdf0000c8807c080001d1198808060080299b06c0c081980800283031770824e08030a300187c822c080132d008ab4837a11b9e8000a0803b5300a1348072182c10001a0802b3100448c8018422b54000c0be7440034,
  0x8be6cf00003c80320800443006388801e24bf44001608000c108001cf017c41000602a30c001e05c7a80002080007f3ad39c8172080229d0e4cf083480800ae784eb808120080064900dbc081b00709e0046206ad7c00066206d0001a0803ea100673c8024082874d00044c800a0800b03009d8080680801b6b00c4308006080384b03ddec801e064d480048080078d0254c8801208047fb00067c8052080032b0079508026080015b97b79c801206a8a00010509b8000122d588c0002080518f0103b8806465877000440804c0f000368800c0cbb70009608000c508002f50169e5003005c9bc003c374174036401cdf4002ca561ac006405748c0122080f637000a4080a615767403c201f010000a0a2242700000c806608000530800623048ab100560801b250165bc8012180000bc90140807c7803a80092479774004c4be1cc001e064d10000e08002d769502c8006,
  0x2af8bc004041847c002465cde4001e5f18e8002c08824000180800acf00895081180804adb02e560864208d009900002481025192e80032080033b02e484800a080031302a7e080aa1e57a4001e080080f430690807623535c00324a3800006c3f8ae8001808045e3000518801004f2d80066080004308003fb12323500620800d0f468cb8801e0809127000614806432b62c005c0801583000a648018080199703854c800608010c130b3308052081b00b000ccc8060094a7c0072080110b4c1388809202134c00063d2bc8002255a7cc025a8188a00018d28030064eaf591400060800c25001238801c5f5c5000020800bfb0045d48012096098009c20a5b00016081b5290013ec804a0810c190010d08028080d3a50002a08062080f0010002148082a01aa8000c080d3b100048080120398ac000608006fb00ee5080243ce5c8007e,
  0x3ef910008c0818ad90001d880360804d05029d2c80160805cc900bb8080140517480064221550000e0801e2f019bc480240803a4b026b9c805a0927dd700002880841b0b90002a6baf8c00060a753001840801df5003a68813808001fd0082c8801432c530006c08008bd055ec88036bff7f401660800bc30032a0801289b6440050080c301001724800c08002d7080092b00616d0046080010f0800209037489033c0801f9102a780806e29e3c4000a08263d7000f908018080007f0bf0a0c08c08109d50001e8801201e3ac0018080042d3d36e4807c08179ed0008dc80020800419008ea88072097394005401c2d4001e3086f0004213bb8c016c08007c9002a3c81e60800ec30505f8816e16c86c00a808202d5000594805008c06c001808000590b77cc802a087ea800540ab01000160800e750056f4800e1ceea8001c1a6610001a4853e400240c2a841000004803c,
  0x800053080008905fd190002144c4c003c2d5c5c00ae08001a5b496b0820808001330e004082a008009897a49008090061fe0039c0800af1004bd8802a080033b073e24806208130270033708034081d4ef000d98802c238810002808006f7005580803802c470000c08257db000aa8800a09867c000c08005f32dbc4c802608001b70800377022581002e08021f100252c8002210b60009602185400a808005814944dc800c58d284001212f83800065eb274002e20000030800029652c01003e082529b00063485920800b5d0082e0819208012c138778c801413c34c013e0806ff70016b880100288780026080042500ced4802a2cb148003c0801d950065208006091c1c004e0800e7502216880ca0802113005fdc801401b2240028080013d00da34800c04044c0002b74430000a0801855020fc480920800a7f072e488016043ac40150034014004208009d900e20882ca08128ff00015c8222,
  0xb07868001c95787002c6094e34f00002c820208028d500bb20822e0f80ac01c2080775f010a40814cb01f8800661dd91c0004080051b98181c802456799c004208000352fd7f8801408001192004e0800c0299380010104058000c019d7000260befe690000048042424540000a01fb0c00180801391025be4800cba8de4004a08027af05009080e405a9980070080312d03ebf88008029638004e08008a5d6c5f480dc080116913778480cc08006fd080071f0023f50080a30d74000c0c7cbe100000486ae039fe8002e08000a708262c800c0800599016c8c80300800cbb0024cc801208003a90c57c0803c08005931548d88098080035905f8e880360800c31052d9c8010055a64001e080645d00a410806808017cb0574008004b0a528004a222d04003a080077904d2b080480412e0002608fb9c00ea08000b5ac93c0805a086d47b0000a4804e6eebb00064,
  0x27f34070c0656ac0002080085d012040801008004c1007620801802e65000420d25dc00620b39c89000008805e065484000c08028bb00063c80260800935005878804202c264000c4b8bc400220331c800120800bcb0276548048558c9c00cc2deb4400421b8ef80026aa26f4001c08000ef8d660c800831a20c00b806b4e4011a080004f08000670d086100620615d400c6081b565000410807808677b30000a0808e08002690200f481522eac2000540802597017878800a0571ec028a1a4bb00112080260f0494f4823a08004fdc30dc8801847a1c80008080067900db388070092e92d00001880120857bfb0001a4802a080003b2f96a08026082e18100006480181a4d6c000608000c5016be88046100002f080010708433d0002045d280046052b54007a081278500063880060c3d340052081288002671d52c004e75d4f00084,
  0x80055d0bebe4801225431000f8080e3390003808054ab96f8008a16c27c003a084a50007e080015d08001fd0a7c65003c44f7240006994e900066080064108682c80260c20d8002217f2ec000811d68c003003f0340064080074f041b2c800c092c8bf00000c80240804a45005ebc805a0800ae51c71a8805002972800060293fc00d208036e30034d886d60396540044700b74009408005db003e1c802a0801aa707ae08801e0802e1900086480062d1f200050080585b00134080342cdcd800960800859062b74802a7b71e8002607957c000c0802ee70ae5d4801026d6b400320807f8d0014b0805e0804c0d009bc4812c0fe8140008407284000a08017b300d7288048091e1800320db43c00120801e6d0bde20800c608f6800304356e8006c08004d50426708052080064707326c8014080029500754480d6092d65500001880fe,
  0x92af0010a08000e308001df01a5e50282081a05f000118803a08004c70a1c7c80380801bbf0c109c8046020fe8001e16dc4c00420800d8d3cb0b8803c08178e70000f0800c0811d67000a38801ad4de3c032494687c007e07c1c0000a17ed7c002a077358001808000b3022098802408006fb127320800e08198d3000464800a080273700add080240800c2f022b78803c1367d0000e080e2d3000284810008004b104ec3c80180802d6502ebcc80ce0801297002a088070087b58001e0804f8700663c801e080006b1bcdb08006a1d6cc001a0d367000305c1670002e08008f9026bd4801e02809800b40802ce9024030803c2ac8e800241b8a9000c870dcc0018405bf0800b001b0680022080191b02778c801a080082313816080ac1c1bc8007a08037a902606c823218d29001b808051df036d4081f23bb72400486635e4000608001330510408016,
  0x80040f026950807603f624000c79f6d40050027a7c00065bdde0006601ed340148081569500171c800e892148000a01d10c0024080909b00222c800e37289000160300cc006808016452fbb5c839a08001f31728c080fe0439fc001204d6e0003a4b2cc40008082c29300065c800a0e5f68003c0800b2d008910803608059d1005de48078083a9c009c08000a32ca39c80b608019b502c6f083b82834a00062140c6c001208023f30007e8802a2438e4000c118a24000c080055700388c800a30b160001e01c20c00140a1fbc01ea08005e7069e58800e0800d4f0ba7c481ce03b8d001c00800af308c610801801e300000c1718b800380826ee10000c8805208000b308004450392ad000201a570003a080b0ed002a5480d4080162500271c807e080076145d8288040080082112a03880780800a99008118814010ca08001c,
  0x813b1f0006948016082961d000078803c0802cb701ac70806c08007db023e68833e05c45c004805bcac01ce1e11f000ca082dfa300009c802608006530a9f90802e5418e40006029b98004e031f2c004e01fef000080801d690014e080220a80b2300000c80600dc044000c080007f7edc2c803004be34001808009770b8adc809608000ef66f7088002cce2ac00280808c89000234800e08093190001a8806a1716540026036098002e3400a40074080336b00264480be0fd1e805720640f4001608011f50075a8801886fe68004e080009d08000b507c5fd00120e57b80012082c69900018c805012583c00040868f1b00009c8008ac268c0070b9baac00206f1ba4003a080040909fbe8801e080844f0024fc805c02afdc00a005f994030808003df05b9dc800c402ba4006c101a4400160834c3f0001f8801e9d305c006e,
  0x80585d001790829a089fe770000dc808e0303c0008a932c7c000e0233900022454f44000608000530800167230341003805dc5000460822dc500012c802a0800151080017b018ff1004e090453900003c802653e438001017b4280008b2fa78001c0673e000300bae40019e0806751004d7c801208011a1469920801e080e6b700030c800c029d0c0042080047f24ce288068080177b000c9881064465d4004e059490008c080c3d3000368804e0ec48c018a080a1e3000228805008009a900fc6881cc833cd00078080023b009720838c7d696801a2273d8c000c08004c706d05c8014033074000603be18005a1454b40034080090702cde4803e0801b37001d2080285c97f0000c0800d8b03b598800e0803d8500047c8054094ba8700001c80c6828a480052080edf700039c80ba1a2cb000322d60bc006008007eb00ed8c8030080b9e700082c809c,
  0x2b8d340028080802300126c800808019ab098a94800408000c108000e3015a45001e01b96000142a3178004ea72b04001e638360002a08076df0003bc8112085daa90001f8802a08001df0b14a48012080060d011bb0801a15637400128cd5c8008404265000220af2cc002a0800dbd0322088104062ed0000c04ec5801d40800b9301d6f081d8080001721498082a0080005908fdc082400800049080010713fec10068b002d0004e0bbc6c00a076a844003c0813fff0002048026080018d08001a301a9f1000a0800d558191ec800235c378002a0898a110000348018080e8a90001dc8046080a12f002808807e080144500a50c806008000b5048fe4802a12c3a8003c08003a9161d60808008011454065a080160859ad900026480ec080427300d99c80720802d650015f880e43abfb000360800dc90072bc801808007d3004ef4802250c9d000240807ba9007f3880b6100025104282480cc080082904f49c841a,
  0x8005ab0056e8835008096c1001fb8820a0800049080025f03692d00160805ebb003f18801e650094002c5ccf5c00b808004630a5054800620b758000624bebc00721f57080006088489900006c800608000c7031dd080b40f85980002080871d00e44c80707d2eb4001e0843487000198800604851c000e0806241000f40801846b0b0000608001d3036d64802888e24c0012081210f0001508030080023b064b90800c220638002a0810d6300107480320800e09003b20802802b7d0002408009230779e88072b05ddc00180803bc300d974802a0802753051ea0803c0857c1900007880502004b8002808a6d800180810a7b004d2880740807e05001ea0801811bb70003c080021d01cb98807c08007e10023408048138210004a08050ed00477483fc381cbc0004080d84d005bbc82a008002e708d39c8140084a0cb0003ac8096080003b6ddcb08004109cc8009613287c00bc,
  0x80062b5ede68808a14e4f401f4080cde500138480ba0801ad50063e88022087df6f000024801e0fb148007208d24c01be09ece51000008807e080d973005b24811408000a34bf884801c56c5140018847b8400780259d4004801afc40008080416501777c80120800a492f4dd88096080388f04f31c805e01e0300038082988b0000a08022019e54025e080031303c96080f208024c50019f482dc0802e0707aee48096080031d0048b88004080009d58eab0801a08010210023cc80b8081963d000594801808028070046bc801208009fd1108c880300800c951a8ba880b4a8567000d208167ad00095480a208006111b889880300a88e8003e08010a30179448004080100f03113480360805f27018d98800218c734001e73b748001208007db614494808214af90005001dc500036071cec00f6080017501850880720773d401840948cc0014080267b004a24809602384800e8,
  0xaff6c00180f0f1c009a080008304d98880020230d404f00813b6100176480240839e6900009c801e287d9000e00e3510011a1e076c0234036f2c003013355c00121216f0001c08001f7012558801406787000220805d19001f14802a0800623007608804408702b3000130806a0807dad004c14801e084200700042080ae0a3d94002022f2ec000a0853c9f0000308038082253b00014081720807a23005424826a5836980036aa4a1400a8101094010208d40b1000018807e0816bb9000174807202ba28000e053114003008003fb5b93ac806c8c476c00ae034a38012408014bd0017108078080327500a38080ba2528940036080036d43662080380ae97000720805917001ec480180856f4d00004c8048083386900008c803608053fb000860802802e4d0008689f5fc007201b7a00012267e9c00180eded402c2,
  0xcc93300074182ff801de5f8b3c0026067e800160080017f4b234080380805fcf0007908018060e20001e080bbdb000c5c805808001190333248078080b449000564801e9a2108003e9d909c008a080008308001330716d90028080201d00d90880360af134003c05a53400060a6ab8005408040a90014d08050134ff0005e07f59c0186080043f00424881ecc1449001ee2cf5b400062500a800a826aad8000c091a00001e02e874000c080121f00128c803c080130702d0ac801e06a86800c409170bb00003083ea0802eb100d854802a08000ad0150788042c725dc0014081fda500029c8006082147f00011080600800751005410801e0802231026c8c800c045f44000a34ee58001e264eac0012050a78004408000e50800137090581000c01b238003c7a12f000940aa448000208032b303140c803c0a91b40018,
  0x800dab04b768802408000df0adfd0803c08001076925c8801a0801ea103abc480a80800be9017aa4800a08003fd08005e700486100562558cc00b208033cb006b10823a0816ab1001d1c803c08001f3061c4483cc08078790005f4802c6c5d4c0036c4458800420803835022e1c803608003ad00fe78802408025010b90b0807808001eb00aa60800408152210004f8802608011f5198f348022080092b814578806008001370800493020aa9000808075d90055d88024c51b50021c08b13430000b880109dd8980020082234f001418808a0806871015644818a2f44b0009208e80970000148004dae0ec0006100003b052e18809e0802c77022b74807e01e40000880801b0518a650800c0800fb303523880266e68240064080108500cbac801208bbcf9000060802a0800061073cbc805a080028705746881e802945802b211c6fc005a0807d6300afd08024080009563e5d8801c08125990003f08012903864000c092e00900000c802a080013d0255608018,
  0x8018a70acb0080060800df318ecf48054073b0c027e0a57d0005e0a83da500000c802c081805300218c8046080013908003d7039e71000c0889197000078807808007ed0115f8801e2afc9c005a08000c537bd38801e3242f400e40800b6508d11480020421300016081059d0011f480960802b8d089178809c034920020c1ccb5802800c0e880014080046901c220802a0a1f3c0012080c731007c588058081656b002c8880320800d81306574801c08000594e5a9c800c0778bc0008080180701013c80062ce1980012080428500194c804208003cb0569c0807008000b5080022d03b2e100200800251539960813c07bd980054083983900030080c608019150010a4801408000ad1ad13c83004eb8240090080f9410005a48066071120001e0811c0f000c748012080e2c10011008046080279b0031448012251d9000120800b5d01175480cc0b1234003e081dabb000ec8804c08002818f4a8080800801d230441808064,
  0x800199008dc4824c0805f11000a7c81183985740042080a5e3000480801808015bb0297f0801208001cd02027480c608000a317a1e080380800269080047f01c6f10036058bf400280810a8f000a2c807402c48c0078c9fddc0010080020b01818c803c0800047080019905562d007a1b127000481014800096080006708003f50533e500645870f4008c080038f0d232c801206fad0007e9939a40060077a7c005841e62c00660803517000be881ac06fd4004e00805cbf001900830617957c00180801c9905d134800a113430004a080151f0dbecc801c92967c000c06a23c00380800c070f57748006023290001009b910005a0f3da4000c0802239055a04801a080238f00413080420f2b1c002e024810004a04df84000a6b1eb800ae03090c002004c61c001208136bd000188803c080334701f6908010080152900327080185154600090,
  0x8009d9002e7480382b552c00c008212c000408013d9044d9c80081e523c004808f1ca900004c803cd7f8cc00040803b9f0085ec805423c2d4002a04405800080802a1d0051f8806a046dc401ec08002ef0104dc800c08001b702cdb4801208089390033908020335ab000060802383003d1c80240bd00401ae08003130ea3c081460f463c045a08000490309008062080033d00df3c80123202a8000c083db5f000400800c162e18000477ade0006e4faf3c0040147ccc00ba0245700002080028d08005cb00d4e50028080300d0053ac80260801b4f0a08b080102008b0004a08040eb02a9d481ce0800335c7fe208048ce14f0000a039cfc00300800a9702bd0480260800737269090803408c2f800120817d23002784804808019b50265d4801e494aa8004e080004308000653d08fd0048034c74002c080a1b7000b2480bec3f0a800c208001eb00cfdc8114,
  0x7f651c002805430c0074a2c5ec003a3775e00032081929b00023c806613e7f0008a080686300028481249ef3f401400803a51008f0c800408004eb2de094805a037e18000e08475ab00004c8024080102b006334805a03484001202468800172084dbc018e0800d0f003e80804e4fd2b401960800f7f000fd8801208008f53f3dd48024555b1c00960800101080011900e9a101f40ed308002218228c000208003b900667080460808c0b0005f480620801e890e5ca0800a0873540002080131900c068803c082973700071080042a70f80056671584000608024290185b08028080804b004b00809808039010004d0807621a0d4008608ce20100003880ba080011b0646cc804608015050074b8805a0852d3900038480120800071080008b02b501011c9eeb68001c0804577000ff08096080036d00c684809e0803a1f00060881060800097212a3c8302b158780256080045504fa348018,
  0x33b1e4000801bd0c0030080100300431c801608000f10bf958801e025e6c005ca18f7c0094587f1c006017438400420205380086086dd810000bc81d2080094f08740881ee08003e501368480ac082860700030c806e0800b7b134b88805808013372ff988801a05308c00288c51ac00ce08003fd098008801c08000490c88808002080017b15de5c8028510b940066085cb37000120801e0a6c8c0026081ac35000118805e08010a5004794802608001bb01b5b0802808013f300198080320809bcf00055480820808f830007c8810a08009d902be7480de08030fd0007a8818a0d4ebc0050ae58340036082590f000c6880e808038350156a88030080166f185fb880a2048e040018080a3b7000a2c80e0c53a0401c608982750000188192073e84002c11a59c0052080a5dd00b388805c08baf0b00002080ac0803607007d58806e51a94c00c4080006108001d3025ddd002a081e22f0004508002,
  0x12ef1400100802beb000bc480f00801b05000d7483c2080063d0538b880a205e454001c109c44002a08001c196595880065f57ac00500801387328e4c80164623000030080033d07aca080180800565015210801a080048b02c62c817293fc1800c8080017b08001fd0112290090080092b0049b88030040fd800040801145421a40803008001b10124208128084b87700011080cc0803ec30556e8801e1f894c001c019bcc002a376ad0008008047c30018b0805e08049e100edfc80305c06c4004e08001f700fac880141d15f000a00dc7d0003c01a0b8046a08013ff01d68c81ba380000356ba70801a0844fc0042056bb8006a0801e4d000924800c6112a400240803fbf00fd2c809204b2c002d0090ae7500002080100250800030895aa0000c0603d80044080025100818080540b86b8002e13020c000c080045503096c806608016cf002c58802a,
  0x80138b00c404805414a1b4001c6c7af400020853cb30002c0804c01eac80036072e64003c2565b4004406f46c015608097a50059908054080cca7001648805408000e30121c080161aa69c000835936c004c0801343004fd480242a7f14013415a424064208bdfb3000098804c08002510ee3e0803008020ab0108c0802a21f9e4001e08002a503dd10801215b73c001e080131902df308018130020001e080faab000a44800c0344640056080cf9b000fa080541a5288008a8386fc014808004c10743c4800c02a414001e0801bd1001c80802618fc2c006608161e700012880300803d9700039880a08e13b80018d030080012080a355000b1c80bc080795d00067c803a0801a1707aa78806008001390195d881dc08002cf04e6b0803c083018100011880b896cb880050083dc8011eb93c6400a41363540004081a9510002348068,
  0x4b6b80016b583240042c79c3800022f0bac001e0e1488005a08017c90c0db4816083832c0218b4cdac02a4b420dc02ee115980001408025ab0727d880248baab0000408082450013c8805008010730086f88010cc2bf8002c0274900010080293f0c297080129611c402460803379002b20800205bbdc006608059e901ea108042080678100d19c80040800b032b5a8c806c08000e53be314800806acfc002809a0ec00200823a47000ff4800a28000036bd0d8c04408725f90001908018088392f000080806005ec400028080319f0031b080aa08003b382dda4810208312410001d8851604854400a803fd24002208013670129d881e00800be10049c8809808001bb055be8804c0806467004fb0803e0801163004514804e08009ad01dd088004080006103c75080260818eab0008b4801c514d34006c080b1730065ac80180804df9001524806c5094840014,
  0x3c9d7800300381380016086520d000054806208006d300f928807e0a0db4022608001af02dc0080e630b134009c025acc00129cae88002e019ee40038080775d010b64806c0800b470096ec803cb54e3400160806859013ef0800e08031d500a694804808312b900017c81fc85464c019e080276b0471f080660801b370ac5fc802608005d1007f188012080036d0f5f8c8022080002506db308126091d3bf0000248020081d36900008c8004080026984d4f4808c0d243400284527b4003202975000060801bd10043948064080003d0800061074875001401fb9400720800989001fd081669d548c003203f1c000840801bd90df41882020804729035ae481c8a5e25c00300c6c5400500802267088174809c032324018008004fd0176bc81b00803d6f001264809a0800455080051500ac39003e080943f0002e4801c2ff7fc003e100003d2575d8802808001b701ef788036080b23f000174801a,
  0x58480c0244334aac005408036110054e4802405fc040014083b717000124805808029ed000d8c80307cdb5c003203167800ca08019ed11c63480620802fcf07c6f0800c203e18002808fccb900001880e634c67c0030036c2c001608002e30216f080420800445018c0c802019f38400843ccca4003401fd6400ec08001d30316dc813e04efb80202090f0c00480812be90001d4801a08002d703bec08034080006708001b113ea09003e0b84b40196272e50008c08000e90800407047f1900280824f2900007882de080beb1004684807c0345b4001e08073e500e68880781e325800320809a2500719c807804a87c0010086cd5d000054800e0814441000188802208adec00200814d310003c4805a030b20004e299194001c08000890e86d481ec65b3a403ae080158f000c48801a080010708006ad01f9dd004602ce98004408031c301ba708064080013701eb888038,
  0xd7d9400a6080010d1acf1081400801fff001d3080460839ac0014235274005a0208b8004c4f1cd00428080055701f5208004026bf8000603864c00060378c0004e0800d0f005c4c803e1fad3800d0771a6801220c8a5f7000004816c0800191022d64801e06bb50004416f5f8003a09956400140bd5fc00460809037000600803e080161b0ce324803c0801e8900175c803608108d9001b20802808029e9051570801e02db64000e20a4e8004c089be0001a10870400785f4254002a0803dcf00191880600c2bb800184679c8039408004691350f0801e0b8d64000e02414800300801915002ff880167b9d5c0020080334101b1b4807e216dd000dc0804553024b588036a5447c005a082f29d000108801a080021d01339480160802b690032e88062184c64013eb5f68800521195a403ec,
  0x134db80228080058101d348801008050450190f880542e29c0005a08002dd0e229c8006080d8f5000600800204234c008a01cb580028080125337b7f8802a0802e19000d5c80ea080b4bf000f30801a08005ad3535f48030043f2400183c5eb4005a35c0480058912be8004a75610c000a08046f90020a080a808089110019b0801a08007f70143a4804c081bd2500033c825e080004f02e15880e60d2f8c000a01c638003208002e708004d5009de5009a0273f00146080047f008534808208080f5001a4080723214a400ec13f8bc02a64a0558004669c78c006e0836bc5000170800608008e102613480100802ce100a1048012512400002c0c8b2800be0805bc900de5480243a941c001408025cd000ff480be1ed140006e080444500e8c4802a0809809002e9080220833aed00014480180800eb700249c8050,
]

theorem S0 : RSFrame.seg 52065245000000 52065245998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414551450114511554115514151450414455555411545115455450555555455455514455514055551555555551414555550515455555551410555551555555555515555455555555551455515555555555551455555555551455454555555555555555555555555555555555551555515555515555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555515555555555555555555555555555555551555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065244991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065245000000 52065246000000 52065245998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414551450114511554115514151450414455555411545115455450555555455455514455514055551555555551414555550515455555551410555551555555555515555455555555551455515555555555551455555555551455454555555555555555555555555555555555551555515555515555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555515555555555555555555555555555555551555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065245 * 1000000 ≤ n → n < 52065246 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065245000000 52065244991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065245 <= b) (hhi : b < 52065246) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065245 52065246 RSData.cov b hb hlo hhi
