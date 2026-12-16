-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065212
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:29.088601+00:00
-- url     : https://prove2.me/submissions/ca472f88-70a2-4650-a933-09a9fa24b62a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065212. Every even n in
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
  0x8257230002108024080a7150001c880240724e00072b3ce44001a0a9c635000008806009f1780058119358000e08018eb00c23c807e5a68c00052023b2c0014080060d007774803a40b480004808017b3159c3080200809fdf003b9080840840e67000128803c19de7000040825d110005888018115f6800480fc4c800500800bf5004e38806a15fedc040a290ce002448c170800320c3b59b000004803008037df0215e4800a080405d00558081740841fe30000a8801a4555c4000c0801855000c8c8010080370100090c8006080009d080023904e1e1405606cafc000c078d7c000a12d188004408023950105408052052af400240800b29005f1c802a08000b5067980801e0804c57000474804a08000ef06f2908012080028702554c804608001c900e700801409f6580012080022d0e9df4803a08400310000c0804a08003370057ac803c08410b100013c80780797ec1526,
  0xa01a6700001480d05eaafc001e13f668007e0801f1b08abdc80260804531015c5083c6080016101d48c805208017f5093c6083a4080035501d078800c02dc40000408007f70c4488806008055ed0006a8800e06021400221f37580024080022314af90802a6ea0b40050100002f080006b0a4b6500128b84780052876144011c080501b00bbb480a0122f04009c08025f705bfa48030685f5c0038080230b005e0c80400802bf3000594802a080055107e54080300800d3f012420800c080001f08001250d8a69000201f8440058025bfc00481da9e400c6080092f24a518802a083591100039c809c0800071165324800c0af3d40012348c9000960800f0720226c800c081620700012c803608007b50e5e0080140456e800240803ebf0013108034480ac8000608002a10800337029635003608034bb02127080c808024b50b0420841a034004044a09cf68000408004b18af450800608182330000b4802a,
  0x83a8730001208096715c2c0008080183501ee9c8144240ddc00c60802419005b7080460665ac0012080556f02fb208072056fc4003008004eb4bcd74803c0260c400480803b2d02e3d4801897a184003c080edf5003294800cc8c10c00181014e400b0080013305a62c804e080107304ec38802e080366d00d89c8072080522700aae8800c08014bd046b9080267365dc00dc0807f43002d0c80780802b6d00a9d480021e9b7800542c159001bc09b038006a080f01f00051c800ebcdc280022080476f005d6c802a08ba77b00003080c80805d670002e0808a0803b8100130c81b0a373bc020e0898fbd0000f0806231c034002a08003df622118805e0800c3100777c806e3fcca000280800737163530804e23c424003808016bd009c3480e229a48000445de258004c081bd1b000120800c1c3c98001408623a70000a080280cb6100014604b68005a,
  0x814c750001a480a809000df00005480020b5018008e08019a900f1448006091440003c081507f0000a88150185ef800440889c530000208466080092501c11c803208027c50b02f080ae27d9e400420801b83000d908088029100003208004093369ec804c503f34001e02faa80048033f780048053358006001f608002a037644008408001df08003f1011e5d0024080024b3425c480a4180604006a08180a3002238803e7b4ba40006180760003c08074fb0066c88024080134900f5e080180808be10002b080161180140062080052f0059c080240809af700221882ca08a2a4049e27d558005e080023bcdece4801e5a4ad000080808cf30053e08024027a18001008029a100bd78800e08140110023ec802aa6f74800040a6440004a082e8b900067480460e38e0007a08008690b930c800a0802947001518806604023c004202d0a80054,
  0x296d2c000c0235dc002a0801ad50018d08064074898002a10000490871448042080004f846ed080260814699000ecc8036081dcc50013b8800a08005e7011514806e0dc76800285afa68004e16d3ac000e08023bf00e720805803fe700074cbb4d80112032694007e0801c09011208815808029d70046d8849227bf44011a08047bf016460801008058ab000b40800e08022910b753c800608003772f8438803408538af00009080200801f6701b3d0803036e590002408100ab0001a8800401fd4000300c4c20003c086a20b0000788020080013d065918804213b19400100a75a4001e0db1080068323c48007c080c2030033008024080044f18457880066d99d40030080abb90004bc8006096cc0003c0800359080064700a51901320c294c000608001a504b168803e1e881c004e190640000a08039410182f48012080463d020958801829b758004e,
  0x80135704d1b8800a02670c00120912300008080009d01a6c08016583644002c019d74000415a83c002a08007f7075120805a104d0c006c24ed3c000208006a3006b3080344fc938003008008e10054d8806201e7fc0070080037700585c800c0880a170000fc800c080010108002b304530d0008080024108002dd017bfd003402742c006c08f76c0006022878002c08012b505a08080945f7a0800c2080bc6f001bc4803c085784700010c82080800db711208c82c43fa74c0332080445301ebe0803a0883873000024803e08003c700749080120800251080040f011dad0004080201d012dbc80ba0807d53000cf0802c03170800520970441000024802c12c0bc0004080044500e78480021f3bb0003008012b305b73080ac0615480014617350015417a168002c0806719000c7080c44624c8007403b92000160813267000534808008012970328fc85c20805a9d02a4b0804a,
  0x8018a70018cc802a080000d08005d5176581001808004a30099f0804211d00c008004e224002a0877329000068813c4bf000004ed58d6c0060067ecc004e12b568008a08b081b00003c8032080004f08000df0c44f100480800449473c0080be08006a1cf48b4802a08002a5011250805a0800b9907454485f4080434f003ce4815008017e110ef24800608077ad0036d88018034248001ab91a7c00489c4f1c0082084e44f000090801206a20c006820d61c001201b8f80024129d300010080025709429080080801e2f03e660803c08012790094a880100593b8000c081564f001950802652adec000c0af3fc003608001cd07f2a08088080004308000fb3c9ab100bc0800407bddd4880640801c2d0c15908006095c05300000c8032080028d012a608076af5204002008002f9006fec80b2322d10006208005ab6ddddc803c07a6d403de08008bf00b4c883960801a2d00499c806009514c0012,
  0x8002dd06cd7880060340340030080219509fb2c80a2029cf80004080023317a180802c08001b70cd9b880120800db7055ba4803c2e96f40030cbae5c00608037dc033c1075240076080010f07ee2880320800bcf00b39c8012d7878000400800065080016f045c0100320f7d54003a01c638003208024bb11db54800c08051d30077d4805208010f104b1c88014d4236000b40804c2101f448832e7ff1dc0024080044f00f5948006083111b0000788018210a0800381a7548006408001390b202080fc0803091000b2880840566a001f8029cd0003608000e3013d64804408003df0800509009f750058077a6c0020ad6c5400300801343048de48016080007f0645008078cf52b0006e1d77fc00126d0af0008406966800120ed53c0138080011505413c810e025f58002a128d3400060605d80036081ad1900047c807e06dbb0005e,
  0x643d880014080010f08002e308fc3100700df4100030044f1001820873bb500003481a408019db001d5c842076d204003a02469000480802ec100498080183a3650000668dbf400f6083a66100016880201d8c280028c17aa8003c080161b003270804866dd40003857b930000a080001f0921e4802a080ba250069a88026080c22f00049c8016d1fcd00008080019908caa0801c0802c9f0066788020457b08005e095c94000e0804717003b90804808009f70eb280800a02457c002a73ae08002aa35024003c20cbbc005a0800a312e44488006042b94001e080004706ff90806e0800d210023b48160228dec002a0801d5309d020815e0800e4b0012448010080325d0005dc813ebb5318013808001af80a0488384b84d90007806ebe0000c08281e10002e8801402a6a000280d71f0002a28d6ac0062968c980060,
  0x8023f301c854812008019b50151a4831a032b88030c08039b300059080340810b8900010880240800449033360803c0800b99619ab8802008021410045b8801c081cf8d0002d080080aa0e00028080257304f3b0805a2bba8c0020523f640096080d643004e7080180c3b800094097169d0000188008203e880034080110b0121e080f80c19d0001263df0c001008009a3452c1c80627d8a78001c080179f14b1d0808a08000e508003e50363cd002c6ded9c009408a0fc001427b1a4000408001512513c4801a080010f0295b880460826b370001a480f007eb94017603f32002983ac11001fe543804003e8b0cb8016203da44004029955c00422ae7f00158aee54000700376e0001808639a9000150801a08229400285b935c0026080039756ab20800c0802ed3012368800c0802333004cd0800c08001f70078888004084ca1b00003080cc,
  0x80833f00078c805675ed70003408002d70163c880022ca28400a6790278005408012fd12c8d08164083ee8011a080667d00673482d0080071f01a64480040877a4001e0801915007a70804e29b16400f20801d350638b082ca2c0854000a03ce280020080013301f5b8800c084a5990000708058081f07f000f0080540800de704ed38800608004ff01a70c802c3df844000408040b700e19c800c080007f0800095155c35002a080015b77658080fc0800f4d0013088062083b5400343046ec0006080020b09a830804e0781bc00240984840038080a0e5002314800a0430f800b4080029503408080080802a73002390802e08003f5010e24800e01a8480034080017500b4f08018911ee000901f74c0000c2f9fb800808d91580028085cecd00004880cc08073610017408014707908000a0801763134a9c807488777c0006280a90012a6c8f340030,
  0x359f800040b3d0000184413f000b0080022302299080649c3a680018624d9800420802f0900320482ae080cd1f00048880282a8f28056c07da7000240839a790000f8802e4556dc001e0a6d10003e080f9fd002654800a05e8000012061c7400266bf63000280e97c0001a080018507e724801e027a700058081982b0004e08012080a4b900056480120884a37000108802008000530c4f18801c0806f65007b60807205e4c4008008085e100afb4804e0877c530001a0806a08002e703bebc806e080266f000c5084ec021f38004c08000e543a9408008045370001608006d30318e480aa0800bb739ab7080540800fd300114881a8393f1800182f7e58005a08011a10c879c803ca1bc8c0042080089b06bad88014080139d003370800c0a8e08005e080259f0030248086080013731dcf0801008000c7013ad0803c08002f5080033b012dc9001a080055d09932c8034,
  0x8540590000cc80b403f3b4007e038fa00092080059f009fec804e0254200046080429700048c80020807faf0047908016080933b0006e4802648ff08006c0809b2f007f00800405cda80030080175d147648802602485400360800a67007ea080421e54bc0036052370000c0651c8004e02f5c4005a0801a2d003d2880241f63400084080040f08004ff004629009010e038008808001a5563358800842eb78001809e8780006bc5cc4000c5ad5340022080107b0634e080620701b400de080526d0009a087626ef264002e0800f3100294080020800fa300173c8042ac21e800042baaf000bc219328005a0807af500367480160801de1008178803008000df08000e30aa119000c080008b080064901bde1002406dae8005a079254002c080359900830c8010ad5c44003c0809e870052a48002836350000c080070901797880a008001d353f8388008,
  0x17c95c002802d7d400502dde4c001220da280046080b8930012fc800c0800c9101077c802a07fb90010e081239d00014480300b7bdc001208024790006908030025bf0001808059750011a0803c0ef6e8007a284e4c00a607f5a8016808004bd00340880906db0480204080099b28ff5083d408027af0b0248812a080050918a314803808001cd3c7994801804718c0066065ba80004080001708001a31a0d010036114d44000e674f98000c08019fd01a060801208773770000ac802808026150224c4802618e660000a0884e1700012c80085be2fc000a080c34f000498801a08003df00b12c800408002f5253a048038080827b000ca48012807a48002ecc933c000e12db2000e208211bd000b64807408030d100138480fa0800a1f04a280825e17820c000208568a50000408448049710002a07fa1c00500800d85025abc801806f1540004,
  0x82170400ba08335e300062081b07ff6c000a20b6fd4004e1c62e0006c08055b70021688034080747b003a2080140801ba7010a18813607047c001e7451d00050b5a1d0005401bef8002e02db7c001208002571bcca8802408000f1080011b069fc1001e1ab9d40012605be0003ec868f4009a0817ed90001b082cc87a8f801a2081159d00057c8206706d6800641add8000ae08070c700138c803c191ae4004a089798100003880826d4f940002258af000040800ac10040688038080080f105248802a0802b4b00082c8042100003d489bc08004080438b00d038809608000c108001d3203a6d008408009490a932c8012207d2000b60226840042080022d03ef30801c08158350006a8806020914801340f8e1002b82304a0045c08113170003c8801e08024df000be4802425e8ec001e08007c9002878800ca9af3000580f3de00002,
  0x2609001080800e090252a080104575c00012277fec00560b7d3000460800c5f006654802a08002934eea308044081172f000518800603becc002e080010f128220803615cf6c0072080008904c0b0801809c42000240800c070117a88006070cd40006080006b0800313115bc1008a08018d90705cc803608009ad004bc08362080055100e464801608004fd04c1d0800e29173c006c5b9c84002808002ef0052d480080803263012b9c805a097ec800b401b3a002a6080585d0002cc800401a814004e08021410d40d080e4056e080042080151700969c80062a3e88000e8f45140046522f30000840d960003426b51800380800cb90b44d8801c0399f0004a0802ba30022ac806c70699401563966b800e80cf43800540800665033b4080c80701500172087fd3900017480602430fc00260800b1b0794c0801208001a3058ad48084,
  0x804eb3006850804208012df00be6480c0087f367000034808a0800409008228807c10566000b0053840000a19d73c04da080dd57000138800c080631d00066080680d81700042081399f0025fc808a0410d80094103bf0001408006c5003d1883400800eb120f388801a08009ad00595c801008007cd00483c804a101a40000a16fa34003608010e7043ec0801ec63bdc00020802cef043c00803a315f840008087d68900008c8034080caed0019d4802078d27c016e0d6e9803720800a75001d5c80c002055400101534d4000205599000ee082eb6d0003fc801e01ace8000e122c5c000a08003c700c438804a6a9d14000608910e7000098804c02b6b000120804bad005904803c04497c005a08010b10062a08078080062f1f4a90802a2bd2d4007a874f78020a40790c0040081f553000084809608459e90001f88020080038f18e18881bc,
  0x288588000608001a3050c1c8066080152512f240800808149b70002308012085860900002c8010024c2400140532f40004080029300624c802424f1740012080006123da50803c39ee68004401ad10005e080c7f90001bc821605b2d8007a0804223001234802208003b30072908050080ba0700371080280aa7c0007808aece3000090804207254c0044080403f00347c8022080036d327f0081ac0800493005ed88472080051776c554800c9d227c001808013d900aa1c8026080227303f290800c5fb1c8000a0352d40036304f3800020804a570003d4800a0811f89000780800208014d5046fcc800c08034630005ec80a8205d5c001608003770084d880061bbfac000e080035900c8c0804c073c0800360800595025194804208249f1000258804a10b4e4004c0822e7d000a8c80e6076840000449576800240bf6d00072082ba6900036c8032080020900db08803c,
  0x80215900642c8044080018d07e1c4801c080031d00d0d480de08007ed001d7080120800c0b00c60c8044080220900280c80240800f0d05713c802e048a80001827b97000561485d4003a3bf190003813e1c000600805abb00f50080041e2dd80032082db4000608020770269088030080cbb90087b880ae1f05c400240a8164000ad8b070001406fb98002206846c0032b147e0005208140090014f48032083a2b50001a88018080006d057608802e03ecac000608033a3021c00814a08005770148d4800260414800960bc33c00b408042550040dc8012080a0fd001f90803608d788700004480240807d5900376480184d1a6c0096080062f4504a0871808012b315e910800e08011053e07dc80c690a4780084053a4000426480340004100002f31c7f480260f2f48001c080161900d2f08032080375d0580fc8058080622700429c803e0800241dc1ae08004,
  0x8006cd005da8805008033fd0224f8801c080006525e06080e4054df8001808559c70000488060080568d00b92880080c7258003c080034700f560807c080017b009f7880c608183f50015cc8012020898001808000ad0358c8801e08003d7028a1c808a0800071317bf880260415c40006080116f00b2a0804206d11401a808232510012e481502ffdb405120f98d8005e0801e2f00237c8020031834003c03409c00243f1114001601c1a0005a08033cb00c174800c041e2c00066156480020081572d0007d8801205008c001808013f3372c6480d604ca28008c0e32f00022082b05500015c809641cac0003802c770000408016d9001638801e080302300108c80020a5838007821fda8008a0805c0b000db4803a0800377533c70803e01b34c00a22e78f0011e080025736b514864277e590006208013eb02fbac802208052c70004c8801e,
  0x8023290093588040080059f042e58804408041bf02fab080642cbae800a8080017f04a71881b281f9f400d0080015d00cb04801a69b5a001ea085a4270001ec81767cbca0012a083b6bf0003fc8054080178d000ffc80260547280058c1e91800140800035340d00807008079cd002fa0804408014bd007508800408001c90247b080180932a0003e124a44001808bda400120805d17004ed0803008020c30025d080cc080fbb70012b880222a93e400560842cf5000038810805d068008e080076d0084e4870a080fe050000f8802a3468bc0006a2c448001e56822c005a0800c7300444880220800623005acc806003465c00480b68d4001e0f406800241971000006080025112540c804e08018c70cd158800607787400a4178294001276e2600016080e3e10001bc80447ce8cc000a0dfae8003e08432bb0000ec8046092f10000c,
  0xfa53400840b341401fe0801d71005108801008001e706baa880e6080023303b894800a0800709008778806c23bbc0005c2fc12800340800eed006a2080a20f174c00182ef65c00180806d310056c4807408001b704888480d206f25000427a1ab400100801db70035ac804e11ea10000c08001750161e88030c0412800240800b115f9850801401a2880018080177b009ed8806a09850c300000c804e0800511002d4880380800b23015ea8804c08e48b10000608006080c83f001af4803208004a9079c70800408053150073f8809208000df02803c81660800c9d33280881bc4da3c0015008037c905d4e0805a29049c00140808f9f00019c809c073d8c0162080023304074881aa01bd94000ad148a000b008000ad0179808018064db000420857937000244802808079d500245480680820ab500046c800a01f7b8001a08000a3035df4802a0b2af00016178b9c0056,
  0x70b3f8007c0ba6c0067e0bab94017608006ad0021c8801001b378003e01fa74000c14417c001e080396b00d7688010106d28000e08204e900023c806a080004908000ef51187900120809b8d00096c8050080a0db002e0c807c0808dd90001bc801e0abc60000c0808d0100103880780321a8000808016d300bb78801e1996ac002a08001cf0471888004090870003c0b0c5800509e1c8800040806fbf004d108062080042d0037b48030042dac01a40800469005e1c81c20caa2003a8164b90001c08110410000d88060080001709ac08803e08f0d3d00001480160807b170003f080068883cc00f60b0148006808000c154204880702037a8004e0d1f04003c0978b400061cb0480006894504003cbde91c0020064b6400840800251009d84804e08091bd002f0080760805347004fec803609628800bc08ec90014a,
  0x80b8b7000ca080180b80900010ca5cf000240804879002538801e02577c00360800dcd0083a080240804c99015f4880140800ac1009f508004080a85f000768801a4776d4008a0801d0900aee08028080170f004710802a48e7e4003808080ad00620c80160803e05001020804e03f354003208009e3044f2080a211473c001e0800c9d0070a080161a35bc001408004d50800517008e05004002e1dc001808019ed0e12c4804e08000e305208080d2081bd79000b7c81ee080048b00470081b40241f800c20801f4900bc6c80be080015d0295f8808c0800bb708b28080300900e001ae0934ec002a08004cf00a1708038080006d08002d7025301002a0f142c00665face000180fe530006008105250008b080060826f21000ab4800c080a12f0005bc80525ec63800180832cc3000228800678dac40024080085903f53480120800bdd039180803e08041cb00213480c008026810b2dec802ad4b5d0003c,
  0x8910bb000074802ea85dd800b46100200008080d2fd001c3083c00b71f0001e025f3c0028080100300ee8c800c080bf8700171c801408030670004ac804c080e35f002634801e08099af0004b081ce043434007403058c008e0988500050080028d08c230801c08011a10018488014bda730000433f8e80062080009d032b5480041f044c00ae0800101080010f16e1e101323eeac40446131cf00130080013704b1b0806e09841c0012327670000a1909ec00263639d0007006ecd0002c08001eb066ba8805a08012b9031bf4813e080134f01374880100803fd30003d8809608010210011048024081018900197480180800aa901116c800c0e5ca4000c08030a3001e54802408092cb00054c80320806b93005978802a02a36400a81e022c004c080051b537d4480061559a0003e08003cb7eaebc801e4936e8005a022a0c01aa08000c18426e08780,
  0x820ce30002d4802a04c508001019903800680830a190003f8804c080f455000960800e03359c000410000670fb5ec801ab2f85800600801505001d38800401b78000061296fc001e08003ad09c798802a2b206c000c080074b4199f4807e0a5a5000143b53a800401ced08000809ea4a7000008800a080e4a9000144800c08007eb0430a480063ce2e0006c080296500f4f8803c0801c550051f080ae0800fa323e5fc803e11d41804d208001910b0994835c55bcf40048081a8d90002bc8054080092b0184648022083a6e1000060800c08107c3000168802a2788bc003204be30000c5896280010086239b000258803c720f600020080122300dee080060c0ef0d000004801004632c000610015800504815e800a816e628003410bb7000140800aa9bfb64880280802f0b065a18801e0800c6d04ef84805a0800c77012e588018197898004a,
  0x8006fb0020ec801208034af001d68801e08002c599e2f4805a02e13800600800a492eb24880ca08637d500003c800e039f8800364ac02400a6bb029000300800151677e50809608044c90040a480300801ba7000a8c8176080f017000158808a080044f018154802a08008539be37082a624722c002437159c000409808c900000c804e08001f7210a98803608008151b09b4802c0805d6700098c800408148ff000714801208010bb0034f8803c1e55500008cc7600005e6d8a8c021e0805747002bb880180801549026ee8807c0800581047ee08006080073701da6c80aa080015149a080828654381c0042163050003e20eb5c003a254400000208038dd00a60c806c29543c00fa503610011626c204037615ffd8001e080acf7001b84803005d59400060d1af00020023ff000760815a5100252c801a08009c7002630803c0800337046c7882b8019a780156,
  0x2641400169f64200050080079f02c840802801da30000e080a9d900180480c4219ce4004425f7e400420800be1016b408036080183500d6e4801e08017b900348880700588a8001221dfec0416aff858015a18d23c0050283fdc00300865b6f00010c801644bf9801800344280042080015b08003fb00e6ad001a0800409003e308048076e40001c08000e903b4488014080006d084b20800a08008c3473394808608000df1595c0801e01b5cc00249660a4001208068bd0011c8804203757c00600824463000a3c80b4080026902c1dc80040800241051abc80304efa740012080a1fb003a2080080865ec70000d08066063b3c000c081b6350002ec800608000a3080022303eae1004201c24c036a0800b110104e8803e080008908003df03cd0d0154080024b02a51c83d2080022d0078c08006079c8c00325111b0006c081a1d1000f3880060800dab00234480107d6a240050,
  0x91735b000018803c0849b49000270800662259c00022922a0001805b190002e02bfd40084081186d000bdc80ce1c68b0017e08011c50f4fec855a0801337000dc0802a08163c70002a4804e080f9b900041080301695700034080081500fca8803c080041b124170805008002390250d0807608028d5002ab4805a08002830d785080141ea448000a0803191000c248054080002b0d7e2c8002080af5d00800880d2d0c024006a0801e950011d0801e080052965d204800208005570c3970800601a674000a08e5f0001a0800233139b1c801e4e81a0003601e0ec003c8f06e401681674dc007c08096c100441c816a01d8a001a8080036d124c5080180801997031aa0804e1587cc006808026f500100c804c080800f00146482a0093050d00000c80600367d400e6080336701a21080284c0800004206f564002c080d867001a8c8018082169b00064c808e3578b80026,
  0x563fc400122db3a000360807597000234805a0804e9b019f80800c15cfd800122becb4002044722c004e1259780016080818900170480320800c9d0014d8804c080c8390003c0802c01ffa8009a19671c00420f8c100038080653f011440808208057a901953c816208027e300487880d803b8f801b2080bd8f0003c4820808466c03421b72f000ae0803079001b84802046025c003c087e2d50000448018080062f160b44809a0800bb906ee0880261ec9f400400801025001c448014080006b08001a30548550010504eac0012080a931000360800208036e9001b44804e01d50000180801741000fd080c6080015b00cd64803a87acb000fc92ecf801100800f470827788244080470f0014108008080017b227c2081480800e4b0e8a10803e0804a030021ac802a0801c7300854080060fbcbc00184b29bc00a8782b3400dc0801c4b001fa48012029da80018,
  0x8029f30044f484700ac27c00a6051810013e0800d5500399c811a080010102c4c080120977f4005008112210005248018086c14000a080fe5f002bc8803808000b32b3058800c4c80100018c51800005808013ff11301080803ea2b0004e0800de75b510c8022086845f000030802408001af00d938805a1b758400a40805149022a44806449e2ac006208005bf9e2be080480800685058310801c654078003e55ed0c00a0456a7401a0080016708006f701460d04ce361fc000a208006b91a037480045826e400121d9e50006c0839c1300061880a808eb44b0000188020080285d0ec97880700800ed54e9d3880144c6d60004208037a900856480100b945401040802e9d017c6c802208013070227108018206c40000c4a7cd800080a49907000008801608001b701c1348042080062b004218800e069d7c0018080024101a5648054081564d0003dc80525ebf300006,
  0x5285800604d8388001e080061709a79c803c08007c935f1bc8066080052700638880b209a357f00000c802a8bb2d0000e133dfc009aaa20200032087813900002c801008026c300a74c80240808341000b7c805008101110000dc8012080c36700031081560802beb00fe7480360306e800303b3f480012080401b00215c81bc082cc65000344843e07990000280c2f1000c008b7049000030801e958a040012349b3000080801f1b001240801008031c70061208054020088002c08061f10040a0805815117000140800a139d497880360c47cc001c55d4fc009c08004c7c01a1c80140801fd3004bec804c0a416c0006215ca0004e0801655027f6c807e081db7f0002888090bc296800d4080bbb100014080540800fa700f1d8803c080139d02fb608012080ccd1000124803a01b558007208006850c06cc803c0c0e34002409540c006e0808dad000d488076,
  0xb8da1800620800ceb8abe348034080006b080023b031c15006207c1c801560801c2d006364801ebaf6b000a2351514045608029690084e0819e12f58c002801bda4002a08004c7014dc0802c528728003a0800bf5034b9c8030080003d7a880cc00869b68c002a080074b0081108046080079f1476848030c78bdc004251594000246388c8003c080387106c480805a080bbc90099fc806c080031300b4fc807e080020b3581b880da030b3c00dc09a62c00200aa84c0012080048100bfd880580ca3c8000c08030fd0008a08012304bfc004a1c6ec8003c08000d32511d0805e08005cb00f96c800e0316a800100ebb4800062e80fc0072054468003210e14c000a03a0b000027975fc009a0a92d803ba084273f00005481e008001150104ac800c0ed5940036080154301d0a0806204082c0034081c4630009e48026,
  0x8011d10059408030080031d0962a08030038400004e080b6b10013a48006080090700385880d80800f67006e288086276db4001c081985f000b3483620807dcb00056080060800065078934806a3780c00008024cd0002408020270097e8801e080047f00610480dc0800c3103a3748006080009508001c107b049001e1b095400140805d6d00265c801e18e6d800b8083fa450000a880060525e4006e08008270491b081d4100bc801bc0804fb700143080060826beb00011c80167645f8002a0816763000edc800c08878f300006c800608003590058208014080031d080044500b7e9005e16974c00440800c07025e648034b01d7400900d949404ac0c9314000a08066eb00b94080440800935003b1880303c07a80016c5c90400786c560400024f8db8005a04ac1400d80837559000424800a08008414ccd40803608029e90d1eec804e13e738004e052224007208002ef019d8880a8,
  0x8771e000040808ecf00e3b88066080004f09d9ec800eae80f0004c0800a3d03a788802c080008b08002d7031341005208048470052bc8020088df6100001c809c0800623006404800c041dd40018674a7400243cdb740034080f06700449480aa0805413004dd88024132290002e08032cb006804801a06d100001e08065f3001e148096b38828004e08003f1005f9c80fa0a73e8028408000252d760081b0080055d030d60815c01bc28001e16fdcc000c0333a4000608000f104fbc8800a080024102745c800c080021d013fbc802408013672c82848054080080501358480f608000d3080028101c381000e080025708002a103f40d00460803eef025b18802a26e644003694f5a8000c080017b07170080680211f0001817f600009c0803e05000ff8801e080a2b300584c809606d4e000fa0800071080019908bee500260603e00106243cb4006c2a33e400aa01b628017a0800dab0054c4809a,
  0xc1ae44000e0803daf0010588030ae84280028080adf90015d88012262794000c08001e70f1d64800608394ed00027080a208001151adf9c803e08046e500ea508016cc1d1c001e08058c700031880503492f80010080026b00a398805a080641500549c815e0800a8b01c6d8820887403800e6ceab44009a08000bf02713880ec01d83001f20802a5503344c805e080b37d001a7080e41b93d8001e34218c005a0801a110f1e7880020800d21476c3c802e0808477001128801808009e3940698803871d878003608042850018448006422920011879b2700014043d1800240801f0f001ac08082082093f000c248012037f08007804126800140804159028b80808a080470f00efec80ee08027550005d084ec08014b10fc6d883120802947004a1c801e19012800300802da9014598801408018770e48b0801c69d908001808004ff99f5b8800e08013bb084f74809002ec940006,
  0x80014b080085d00c9e5000e08004e1064a4880163b01b400800801ad7003acc806a08000c7a8e118805a081a44f001e248060080309505094c800c7afd9c0078080017b9b8e0c800602e65000aa080c6cb00590c826e080529d00366080a83a96b000e604ca4402aa080893900eb50801408010730587c8804813c0e8005ac7fc64009405420400840800abd001f14802402acb4001ad75dd80088080001d08000e50c1cc9006208000a739823480469caff800d808144730010388018080b56f0096a880742867300028118da000382549f00048244c60007808033ad000cb0808e08b35bd000024803208004430046108072080071f01058c80d834bdc405460800a85003fb0802204046400a4aa5444001208006f1a332208028080db6b002df08066094e9c00301c94f40026080c029001448800494ea5000322a813400460835a3b000060801e70c44c0030,
  0x2550bc005208000e303258080240802e070533288122026d5c00961fdb4800408e9d58007e4f7ed4002a080107b002d78807a08022f70029e4808a4e6fb001446b85f8004c0800ab50d5930801208064a30132fc801e0baab000d810d1c00042085b4dd0001a480300af6bc0024080eacb000ccc813a07876000ea1f9b4c00a60612000248081ec910006d081c808017770b6ae0800c5c2b280004080e0b90015c080060807d5301629c802a4df2200048679ef0001e08020fb00075c801801b45c005608001f31e6b4880ba1336fc005e08007cf1032d880061174d4000e0803259002b6080a00fa9e0005404ba38003c08010000fe081ebc90000bc843803644c000c080c3cb0020cc807c08038d7004284803c02a57c0050067bd400cc06238400120800b4701a1d08004019ea8001e08011ef1aaa5c803c,
  0x805f65013518804808000592724a8804a0803ba70013e4805401bb24001625ca7000ae04890c004208007c3005d90801ed68fb400562ad61800900801c8100d9d8802e080001f0be9ec8050157d2c010e0810e8b000230814e0cddf4022473dca40382080429100ab188194090980001820d4700096c71af400065e92e8007c08003370544e0800e064994001c0800989097194802608000e902a980800401ad180008114ce800180808c8f001768800a08000e524033c804e081b145000fd880241cb3c0000c08005cf016968800e068e4c0022080125f05e6f8803c18000118a9f9080c00800209019410806608003a108003df00dbb5004402cf9c01900801b4f01f194803e081933f000260812c08023590019588474b11360000a04125c0006080003b259380801804a910008408000fb08002f901a179003c0800047080007106b191002401ee880026159c14000c,
  0x80295d0005fc80a63b7f90018e08060ad00079c80d20eeff002fa080073700574480220968b8000e0802303010c54805e742aa0003003bc40003e184c04008a080008335e990809a0801733001b54807e6b9b800050080db85000820803408000ef08001cf022f69000c08180bb0002a08054080223900bc588066080451101917c80a241239800800a04d800360809521000e0c803a0800167080065300d159003c09273b500003080da6c9d64000402d4a4007408000c11f4b04802208219fb0005888090b21328002412d500003008002f90985e0806209a9fc000c0800fd31ae0ac80fa17c0100012142c74004e0800e2f001fb080e0037bd002940800a670381688118afa3b80092069e6c017408069e5004b8c80ca0801f4b004068801e2ce0740006080044301b75080060818271000174801408013eb00172c800a0800071061b788044021bc0006c019c580070,
  0x8125e7002dc0800e0e3744005e08002e3140748804806f34800cc08001f302b2c0804a02d07400c408000351af184805a10d9d0001408014991d63a88028080fbf30001c8805c08001eb09efc080300802777000a60803c080417b0063f8809008673cd000068804659091c004437de1c00520bfdf0003c080009701fcc880d20804783004f8c8048080006b080011503345d00060803f7d001ab8823c14ca2002da02c16c00320802e1f000c6880d2082ba0500073c804c0ebbb4001408010512d73e4800a080230b0cbaf0803c02daf801a036a318007c08008050784e0808c6bc13800160212dc005008034af00427c804008002b31eaee4807e08016a9007bc0803c08004cf012a98804a8dc85c0010080102b031d1c802a037a4000de08002bd012bf4802c06f3ac013240d528001e04795c002e080183b00cf3080260812c490002fc8040080060d00270c803e5de7680096,
  0x21d4e80060080002b08005110e9a49001408001b7080067f01234100400822a71000e4080ae01ddb4000e03e9480084080064901534080580818cc5000090804e39bfac008c025b3400ee080015d140400801408ebb9d000058802e03e3c400ae0801ae30098a0805c08058f9005d98804608010390013ec812c13491c054008b018b00006c800e08081530020788004040e6000083a97b0000c02fd08000c0214a00096080130d038e9c80460a16b80006080f2b10041dc80bc08002390064ac80186b626c000a8be060000808003f12b2eb080ee01cf2c007208005a704d9d080600800a810af0b080a20ff30c0098080161500d36480e205c9e800920801307003d3c8018b992b400224968c0005c083e05f0003b8801c08013f3001b90801421ad08004c5f2b300090695850011605486c049e080bf87000aa8809408000df08008dd012de1002611555c006a,
  0x21b1800840803a4b049cf0802802f58000082cd3700070028410001408013d513f498801616aacc001e080002908005270c570100664a910c01e60d59a8000e080ce9900013c80fa0802fcf00058882880806e45006d98822e082fb4f000294802c083ecf9000134803608818dd00008881ea080044fc4c44c80200815aab000104805401f92400280801915034a4c802c0289f4000cda6c5400a82e27e4002807ac94000c08000e3028bcc804a03a760001c2de0e800ec6b4910002402e05800a012b98800740800a4900e920803c14bdd8001c0e2cb000686af7600076080003b08000e90466a5001e08010e713e6d8800e1d708c006a080032b03a098817653982401aa080204d017908828c1379d00032080090700520c802a082cd2300005880400814bff001758811c4a9380002e0ccc8400687c403c00125abdb00004,
  0x1c08c00260800c0b00cf0880160807dcb0007ec800653f1c00002d6228400b408000c504397c805408b866d00005c807e025a3000660d4eb403a008071830026ac800e724328000a7386e400441abcf40006081b9110005e080b80803bff0007b081220802cb3026dac81e6080016f032ba080e208038c5000984808012022c00280805cdd00d4f48020080099b001a9c802208000c5080014b0d0609005c080122b03c550802a68b4e4003008022730025e480344cbcb40060080044910c8b4801a08000bf08003ad056f01000a08000ef08eca4801a0824ac10011a8800a2728ec0012080348b06378080a25191a403d208010bb0023b8802c080002b080008b058c4103d24fcedc003c080119b04ef5c80180806ffd00520480281529ac008c25be8400280803aeb0004bc8036080dfb7005130803c08021c7076fc880541fe7b000025c01c4004618a7a000120801ca30023ac805a0806791005ce88038,
  0x8001b71f06988266bc548c0004080e16d00018c805c02488400120800043082fd8801c08029ab01be40801475bae8001605eaf4002a0803341000f188026468cbc000608006df0064c08054317368004602946c004808031ff00714c805a09c28800d20800a6303ebec81aa05037001d6c0911c01569500a800960801d75074d14801c08012fd000dd480128be3f0000c082e73f00034880260800b030f737c80223540180024080004f02e5008002020f440072080064700765880d60805d13001bcc81280810ca9002cb483a009cebbf00000c805c04ff340022080028d086520802008000e34a38a080360800ad9001844802e080042707ea68804808001f76d44d8801e02cae4008a08065710254b880480ab25800660802e7900c81c80ea08024fb066f48820a08003b90050dc800e0a5a48000613b26c00480802821005194801c0c51fc00620800dab01e200805e,
  0x57bc78001c08000dfaaf1c0802c08034bb041b588006080023304fc2480600800fa1345ee4804c080037302f2748050019f3c005a080044900b270803408001fd0ab7c880500245c80010074028006808064a3000548806c08007271497e080760976c2300002480682029cc00fc080991f00527c803608018fd00454081f8080011b03365082c4080166f009cb881420800ab514bb548008c6274400b801992c00060803c17002e68804a7913bc004c080092500387c801e0800e7d02b6b0801808002cf1a57a0801a08be75700001480d01e230400140d281400246b732c001008006df11484c80780800fa700486c80260800397080050b00458100a208008150141f480580e09f40056080b5a3000520813005238002ae08088ed00145481ea08014b11254f0801e072354001a066ee0002253ec8c0018080b40b000444802a08006a300b4788020080946700a508800a0802a2501eb34809e08004fd40c4788130,
  0x3f01f8001e08005d1042b0480500a498c00160800f4721b7c080b40803ec3019968805008016f70238888030080080f061fe8804608006c51e92ac808a08053fb01b28880a808096a100259882cc08032ad00a99080d64b9e04009c0800f31043adc8180080055701de448024080477d023f0480320b5940003c058988004e080114530323c8028093b6bb00000c804204df28004a04840c00580800a4900e9348008080035509d34c800c104564005a0800cf7157d68806c080fe630009a0807c2f7d380218081a8690009f88010084248b000288800608001153c5fdc80620800b5121a5688006080025953b564802423ca94009a08001a3080035f00954101fa080134303901c80700f213c00e608b29d30000208238080006108001bb091411007808000b308002b31253410054080006704ab388054067dd0002067bd30003c0800655606418802a08001cd01bc6480700806d27000ad480261ef0e800582542980090080024b273bb88038,
  0x802af102e3408046080881900020480a8080223904fc74803872fb9c039043ec34000c048dfc004e0894e000ee0803fcd004cec801a080006708005950231d1000a0802c8109587480d82cd954000e08021c10021508006080017500c4cc80ee08f4e290000188078080101f0020e880720801e4f034704805008003f50adc9c8046080531d01c6f8804e08407110000b480440e5e7c015a080042503729080082fcc2000280802581006e708006080009d08002d7017f7d00420801b9100c48080960802ff50734dc80084e088c004c0801bd90015e480605fc9c4006802e7240046080082303f8d0801a04d4ac04b608003a90c94f081ccae5f88000c0808065010ec0802408001510a1418802a0801183097f2c802c0800d81002b24801e0800a21b3daf0800a080136900a3a480420949f8006e1fb364001e02b16000400808699010e60803808003ad0cf67080723534c401200813db3000574801608011a5124920806c,
  0x6b74800140800aab04d72080100800071a8cd8080304099e0004e080346901ea14804857990c006208000c504367080540800907079028803c082b0ff0000b08010080036d0276f080182d8f40006004ec00001815429000e40800161028ba880a8273558000e080170f0057648022089c28009608005db0031bc801a037ee8001c08009431cefc0806608022db00072c801e0800d3f76b6d8807408006d3007f3080180800989005720804008000a3025e6080b4083f433000048814023b9d801d20881707000054803ca29384001e080013d016f208078be2c90006e3b7e6c007603a3c800960805245007bb48030080019900b34c806c080217d00474c8060080007107ddb480420801f510043808386080bd8b00058480120800e4b0183d0800c0642280042b76f64002208002dd5f0b5080201113b00042088b4f5000064800409a89c001808001150c1e3c800e0730e8000c,
  0xb0465500000880a60800bb9012da480204cacb4005201fb780096080017f080055d0093fd0060085764001e02aa8000180b5a70000608034a50005dc801208006110ba12080424b79bc004252d898034a07a7ac008a081a3090007308004081f67500076880780805723000288804e08127d30046d480300a2a44015e0e9d400334100000b08000292a45190048d13118000808004b1004da8807608004d59fc80480844a649c00087e0d84001608261b90009d880620807a5f001ef4800404bd44000204257800180800bf50188d880100800469080085f003b5900860803e23000d9480e2020da800541df4f0000e080269b002f24800609bbd8004cb4129000121499940056080f7ff0005208046bac68400ea0800a496d2f00808c04e6f8003c405d1000840865489000238864e053d44000c0811b550013c4805a0800c9d2d370080160598740006,
  0x5bf834002e080017501dcb88020701788006611b57400060319c0005208022250979d480564c6db00142b9508c03000800481169bcc8054085c2030000548002584540003a080671300036c80d4aa06d400401a8734001a0800c89001af080240462f8005205b074009208004cf0063208016019a6400260801d950555388004020be00044872be8001e0862cc0028042c84009e153350007c080008310e28881dc6acea000340800373053e0880260801367000ff48016080754d000f00804e080025148524482900868fb70000ec833092c96c00040847a530001d48014080069dc437fc800a4ecae0001a0817edb00044c80b24dae58000c1b61b0003e037f84000a085fb330002a080800258a0000c01cf1800348ac120002c4e31e8002e080013d01d724801e0fb670004e03a7f4003e,
  0x800c9100186c80de080091d1e2c888032025a6c00c6071d8800660802e1f000adc811a0a1d08014823e3f804ee09a8f4f00001c80103d2f6c00740262240040132684006e3cc1d8002e0804bf703216c806c0a87a4001a035dd00070080004308005d103c0f1003c08000f106e2088012023b5c001e021fd8002408069830114f0801a046d5c00040807e7300213c8032090aebb000010801277326c00baccd3580036081c43b0005a4801c11ff94000205b1b000060f9d3400c043268c00960801aff001d38830608432530004ac8006b446a000040800c8300a00880a808008f512922880080806ae70005c880040e59b00036080b705002154804a080142100185080480570a00094034098002408046130021908020081afc5000910830ac8442c01aa878988000614625c00080800dc90023cc80400801c8d016a7c805c,
  0xe09fc00304744b402160800f0d01230880700ea25803980800bb7024308801008009d902dac8800208000fb080017f0151650024080114701a3d480280810dff00027c801e08289f90004508002081a6ef001324801208085cd00a388805208005e7995afc80121192e0003c4d08980144080521f001aa0803809d3467000010800c02f788000a08009e300182480121814a000480f1ef000120919d4002c080a53b000194816e0800ad90022488100080080f0228788038080153d004678803a3e4eac003c1205dc01c8080a1e30001ec809008007f700488482121033d802080808d290001f880900363180038029e180016080055705e1dc803608009ef0029708008080207d0457c0806c0801f6713fda880185339680012499b7400060598e80066080024b01bc4c80a81439540004170ea4001e1e12d80044093ee0000a080010f08001b111cb15003c08000a3080011b0349a50030,
  0x8000f108002e301c6b100260810f0300459480160803c89019c0880080803263035f68800a08015bb00b5d4805a08000e3080020b0166e10018037590006008f7f6d000030802a0800059aea2cc802c080661d0002d480600805383006e3c803a08016d90080d080061651440008081478300070c804606a4e80056043f4c00fa3f1de80140a377c8020a05c51c02820a1d7b7000010802a2b624c00041113fc002a0800c5b0111c08018080813100693080367041fc000608015911277e880420807dad001b6c8084080a1b7001b0c81e608002e706c9c0800c080011500cbe880203a4098013c08001cd47c55080543cc6780020080521500065880ae08002ef62e82c80400800a2101929c801408006170062ec802e080732101561880200bf108001c08001f709a4d08018080022d080045d00fd81003c02e39800140800cf700bda080301d218000b80add3000d208002650424d4808a0804243000558804e0804f750003fc826c,
  0x15ae4800aa08d82c009c0800137d021cc803c0800e09008f0c80906aed54000407086c00660837f7f0000f080620944fc002808025f9000abc801808010f1000fcc80020803bc300114880b20a7d9c003808000c5c39ba480ae033cb8002a08024f5023624850a1a161001440804ecd0349a8820a08009fd016db4800a0802867005a00806c02f7a8002a01de5c0066465798001ac6b62c002208025130010b08024a73ce8000208004c703d07c80286cd5cc002a0804459004b60806c08006d3697968800ca64f7000660f714c009c0800c25004434802608000c102e8a0802213091400442ab87c00ccd4e42c004e0816d2f0002208016080187f0095f4801a080468b00500080223c2a3c002c452f8c00400286bc0146080384700044881aa08337df00010c81000826b630004ec8302073f0001fe080029302ad648004ca7a540006,
  0x8003c70048d4802808007cd83a9fc801a0800dcd1d8210805208005ab00872480a205275800180bffe8008406a950014c0aec06f000008809608035bf079a9c8510080046904562c80060800c11001b40803abee354001e11997000380810bb30001a08124080006d08000890309a900e608ee30d00001480300800fe901847c8022861c1800061262c4003243e238000c0802eb701fae080480801a6b001750805a080011b04556c80460801223001290800608000f1b2c854802008002870387ac804699f7c800bc0802e2500b6c08052080006b60c69c801208001f308002cf011989002a0b3c0402a0080810d00024c832018931c002a21f730001e08475ff0003dc80880d320c000e08004fd0134a88060064bb8009408011fb00948080b40800359108888807a0800199103984803608047710003588022094c97b00000c802c0c4db8d000004802e08009890912c080380803661016c30803a08000470d6eb480060f8af00024,
  0xb33ac000e08028bb000c20803aa7673c002a080083370f7288092080b8c100103c800407758c00740803cf10013648004cecb14001404523c001e08443f5000068800608440510001c4808e0803c43006630802a08034c900e1fc802a38d13800080d62e80042107b6400040802fc30007d4800c080010104e81c801a0808c5d00fe608046088eaa700003c8048025b3c0080080009503113c8028081117900021c82aca9d7fc03e40800aa971df5482640846469000054803e0c8770000408cfe800a49ce540003c0810f19000da880240800191055b80805e0cdc140002c24640001c08016eb000cd8803808002870f5eb8800c080002ba10e008018243890007608f0da5000024800808007eb045cf480460800bfb001f68805001a158000a49eef4000208009350121708010080013700f63080360812f0500015c80320800b29003c20801e080144d06152c80300800f470037dc8018,
  0xcdbc08008a623d4c000a100000708000c5db2d6100e608009c70035d4800a39684000440801c3d0369088088080bc03001db880680801e130078e880100cb2380006080076d0b5be480180804969001074803202cb8800360801b7f08acc480481e718400041dcd0c00540801e8900081c84080800bcf8f198481a608351190003d08174063698002403f3e0003a0801d35015bf480240aa31c02164ebc58004a082a5a10000bc805235c1c0006c196188000299f4040042089da6b0000a08046080279b06282c800808078850164fc8006076ad8004c08097cd0001e0800e6e7c0400280bbdac003c0800b570036e480440801cc9020584801e0800aa9001da88034080002b08000591eef71001a0803bad00dc64803c08037df007c4c809a0803fad000db08006203d840018887b440014292c0400f008002f503f7c4851a080020b03829880bc092084d0000408228092db0003a,
  0x689e8010402599000a8080be8b000380811e0805ced0007d48032c856600010080983b0021c0802008000df080011552b5810016080010f0a0c2c809608051c100583880260802abb001d5480760807cd5001ef0806e0800119d3c91c803c080adcb0002bc803c1eb0cc0096078ed803220a3d94005006175c0010080090727f3cc804201d55000920800347030674800a08002690272b8824808030b9005968802e08004552561c4801255ae9800720800517069e0481225bff00002eaab1c4005c0801093001acc8036080069d00998080e437ca1800c021da7800240816baf0027b0801c0802ec3014b388024224df00018043d4000200800a3100af00c004080d1d50009a88042080203300819c802a0800dd3054d20808c7dcbb80244083997300018080924fef6400d60318f0023c08009a90027288184080023b02c310812e750bcc002803e0f4009c83e2e40002,
  0x8000b508000c1059f7d003e0842b050000b080060800af30042a48022655500000e06c4240046092ef8007e0808fad007b5480060804a030077108054080033b0507d880920800ab593c3bc80520801b470031e0801208007cd001d4c80540a56840006cc1fc8001e0939e9100003c802c0806b5f002194802e65344800260801e2f00277c80100c2a0c006e01c3f0007c08ee35500001880fc08008f9002ee0832c2cfea8003c3c3970002a494dbc007e4935400216080217d05fd7482860800059080041b0542b9000c08023b10018908044080013d00d228807c04f7d000187bc840000234916c00220800851001cc8801e086f29900018c800e02776000a2a5a42400708df03c007e080055d02f400802c07b928001e0357940084031a440040c8610c01be0d3e5803760ccd440030061ca4005a080082103c768800210000e92e61fc8046,
  0x80037101776880068919bc000408360370000548036080091d0044b88084195d200110022340000606ee1c003608030fb018b48800a030d8c002a08a060000611f9040054c248640056080002506f680802808015f7005190803201f48c003a080189b000a68802408000df0800119090bd10218080030100802085f2080006d16ce6c8032080baaf001df8800c2ab780007208003132e79b4800a08011d10045a8802a08000e90227f4801e08001b700b65880020739dc003a128b8000360801169002e44801a081cd6f0000a080ee16aeec007408213c5000464800a02fbc8001a08018d70052e4802208006410049b0801e081ca510018848018052a04000c02261400200820e1900007c809608006bb76da20801e08006cd479e6c819208179e1000ec080f62b6844005e0800355020b08806c08009fd935ac080080814ea300037081c2082980700026c81b61a21c00202080033724b73c8078,
  0x80010d23ff00802801a130001e05580c00080a252400160801039004a88803c080099b041dc0803c0d36f8001808001f730508880420801d23000b04801498777c00040844da300045c8032019c00000608bc9a5000064801c08000d3043dac805c084804f0001cc802206e3400018080035500d650802a845d3c006603cb70023c02a42803a613baec004208083ed00046880140800a9f67690080120802b31008024808a19a398007c08014590135f0805a2c6d5400544626b4003e085b85f000028807608001070149dc805c03424c008e020a18017a08008510859448008080163d027ee480180804c0d031c9c8048288cec000a0800d3d022f20803003420000b608067cd0008e48058071b5c0024436a94004208004eb01cff88030086c2170000d8829008001e7018c08814208052ff00056480546cd9d400440801fe1054b2c824015586c007e,
  0x81f8fd0002f080184a3600000a12c8dc0050dacc840082080201b1022b8808c046cf0003c0800e350c4dc8801c080006d080007103e581002c08059170003f8806c58b950003c01dd2800d0ceae2801f46c007000ac08018370022c88062080020900f24480280800dc74cfeb4802a4a96d0003208dae4024408121210002dc81a608003d1048d4880b20800083080017b086ff500ba08016c31cab808006323ab40060084107700003c800c069b640032080018506459880482ad5380040252f180018819be8001a133dec002a02a85000180f704000180807ebb0001f0804002a150000205ba8c000a42c378001408012b500aa908060da2eb000360810ccd000b44803008075bb0003ec8150080028d09ced4834cade95c004e080017f0584d08044021838023a08001f700884c82460800139080018d01f389005e0324fc00389b9254001e,
  0xd12800000e06b6740052080289f000b40804e037044000c080b1b30080ac803002219400f2309e6803e20e9424004e080051b9e2608803806e5880010080de0b002da8804e080534700516c802408000e3047b5c80d84036ec0072111c60026c08047cb00dbc8800c15c7f0000a08000d32bd964802a0800d03130e188014120ee000280804e790257d0802008001fd010670801808006f10511a0800a08003774e0414805a08001d3403f6880b607871c00160894c000240416e80048b09b680012086eec00320800cf100112080226eb38c0002085c180078083bc0b0005a880247be2600012080abc1004994865e08020b9103680800201c4e400820800d2d09d698800c08018b90080a0803c5090e800322855440024042bb4005e0831cd5000480806209ececf000014800408008833b601c800608000e50fbfb880780456780044,
  0x24beb800cc0807e55007820861808296a7000170808a08009a30022dc80100921b4001a237e78000a080fc65001d9480184ae65c002a5b0ef0000c0814afb0001f8800c080149903ccc080120800fa300143480500805fd5000ddc807e080103900880080040747a8003c06e580006e0212ec00b202904000260801a7d20e09c80a0080102108fe148024036f3c007e77c13000264e59ec00520801e01000780800c87793800120802197007ddc8012170820001e080016f52cc5c800e08339f10001a880240824337000080804007e00001ca1e99ac05c80801091000fb480180801979019c2c80240800065031434c012080183b002f408036080009d080037108a81d016a080025f124f00805a0305e40036080335b00eb6080040803f7900da5880140800943002f90802e08005090102e480209ce6cc003a0805035000c60803c08040870028f8802c2879b0009c080038b00a918804c,
  0x80079d04257c802a08002510078188098085a7e70000f8801218a2c4002424f68c008250acd8004a8d5f3c002a540760002808000c7075930804408034e1002c68800608011590116748066146950003c081a465000118801c0c0f000038080150b00c1d0801c119d1800561b724c005e036210009806c740017a08ee94015a08024dd00253883ce88b0040226080157f001dd080560dbe6c0028080006502d45c816808005a700a074800c2bab74002c0804a89000e54803001a38c00060800455014e48803c08009ef02bdf08010080006708000e31e60f1000612fbc4001808003df23919c80320845d430000708108080179f015bc0800608012bf1656dc800a024960005408009fd0048d8801a0b33d400109bcd3c002a08002cf2388f080b60643c4000408034550056c4807a080107b0014c880dc1df010000201b9dc00780800f4302a52c8102,
  0x803d3f001aa0801808005bf006150805a0801faf02163c801a0801b2f000f38801e0800239009bcc807218b138001008002a551c8e883aa1ea18c002808011c31b645c80140811e9300027480ac0800dbd002c7c80540c6fe4001e08a9e1f0000c0808c080060d04b81880fc08001a314c030801e08025e1000dac80ac06081c00260846741000230815c124d98003c02fea000a20800be1008624803030a724006008003ad0216f48036715870005208000e50e9bec8012d9ec7800540800fb3589560803ea5e2e4002832e0bc00240803d73006144800c0800139024bf4802a08046d5000720800620bfd4000208002336acf1080940802581017a48814408007130085e08186080dbeb0003b484e6ba53e800d80802b3d0168a88012ab441c000208010a3002930807e103114001608350e10001c880449982c000180801c090bf4108018080132d003ce080280802c17008f108006080015d1fcd4c8024,
  0xcddc400025863580004080020b08e950803608ca9c00e60802f750035788052bc721c002a08011d7069060802a08000c508008410128350078080b31100117c800e202180007e0edc14002208001073387c0809c080028101f2788044033f8001f20803c1f014d5c81fe080008330d9a080ae0816ae300299c80127a5a6000460801c330a9404838a0801d4b1c3980803c0800a81070ab880900823cfb0010c880020812cd9001b2c800a0809deb000390809c0802821000f7880260800175071014804c0805ea50007ec80cc08698dd000054800c08001330447b4802c080138b000fa480060800449099b60802a21277c00dc0de0b403980800f5b000f4c801c0800cbb02ed4c80020d43a80006083bb7500029c80060807e67000830803c0801a2106fae8801e08003e5004b74806a068ad80162084366f00051c82ea099f70005aa5c36400221bcd98003208007db09aba4801e0202b80054025ed00088,
  0x4002280174030c40002e038b44000c0802acd0063e48030080277301f554808a08006c50a0c6880240804a7d00039080065aecf40018083d97b00009c801a080011b03a660803c080157f01bf588076cca92c02d208030a301844881d819f518000819485800780d66780022080010d3c1404802608005fb028dd8806408008f940b9f0803806eb60008e06147c001809026400ea9f660000320801e4d00915480880800dcd03c84c809cd569840032080015d414290809a03138c003808057c5007ae48018080010f080042d019b650028300aa401ac15b5f404020800f310013f080160800bf500459c805a0801b5501fd108012080113907569c80ec0807b8b00c9c480061de4a8001e0803e2904568c80280802aeb000dd4807208babe70000188078201588002608116ad00012481d208009492794388024080019138f730801a03a87c0076080064d002430800e0816bdf0009ac804c,
  0x801ec100f1c0806c081666d000c28802401dea0000cccbed80004080fca7001c80804a13ef04002e030ab000080af48000460801bd10011f4802a08015bb01a820805a0800191022d048042158ad8003c080035f04cd10801204f2e400aea933b0004e080032b345a4480660805219001d2880c008004d503085880eab5dba4010408000713b002c8276037340000c0874d730000288004080dc31004aa080f60bd63c000c46f2fc022ea27740006808003350da9b0801008016af0211b0806e080085f0030348012175c90001832f2a0006a762b1c00ce379a50008808005ad0956a08066080c3cb002f048014080047f03182c82a40807d77000d2c800c080087164f4c4802a08000c708001010133c9017a0840ae30001a480ae13b048008c0c5bf0003625bd0c000c095b563000014803c58f87c001801a62c004e08ad46b0000588042dab99c028e,
  0x800dfd006e18800c01c0c0003c01fec8008a080fc37001ea4806a080314b0356a0803208000ad0800119015dad009a08102bf00199880380800407089d3880b20800d3d0567e481560707b800ec080025f3bf15080fc29639801d40806ffd0057d0806c08017630b9a98802409056b9000010801008000c1080017b093d510084080169f0024a8801e0d1814001208013f31a59c8802c080049d3b3950819e0800d0f00efb4823e080061706ab18806c08003d112d2c0801e08006798dc96c80ea08002bd4c2e70801e08000e303d53c801a0801dc50008c080960453bc018a30798000fe080074b1407648072a87de00088043c5000a2083bea300003c802a080058f00655880380da438000608004630800529009945004c821cac001e40657800a406dd20005e45d944000604fe180008217088001e08015c12b5a9c80f002ff3c013208005ad00a3d8839a0802f4b015dec81a67a5018011a121dec014a,
  0x2d46800180fbe9800620804a0f01b454806605b6e800241c3df0014a081fe1d00164c80062ac490002422f178002208003130106a480060801de10015188096080013d2fc934806e080022308004c7010f9100a00800f6703edf0810214fd54016202a8b801e806e168002a0809cd9000e14802408016c302b094804819fdd4007608010730329408020080453100cd0080460800059043a1c800e080486b0251d88018080164f1217d880180b1304f00000880b209f5c400300827e530001d4802c080735b00a664809608002950099508010080cea70008108048080001308001850e2e01011008000bf020960811e0ab354003e08034a5001018807008021a1073188807edbfb04004208015c51a9f8881dc04e7f00190080015197c890802a08004190045e480060801ebb01d85080c8080038f003e0081ae194e8c0006080136916f3388032080222b0028e4800a3016e000600800029467ee0803601a6ac000e,
  0x80023300718880180800727001fc8800eb05c4c0016080009508000c102da21009c08062fb0007f8800809a5e8007e08043b500190c803c0809fe5000afc8036a56e08003408004bd004a10800c080fc7300028880c008d9a8003c08023dd00a68082104678e000de02115c001a21fc5000180802a8b002240807c1faf2801282c7a78021a3a16c4018208004a900e2c080063c2e6c0006080008b08002a10e2479000408017ff07e7e080262c158400340c363c00920d2b18004e06fed400429e32a800548a1a0000280802e9d051f30805a0801aad18b3c4802a0801feb059cb88014022d8000301689e0001605517c0084672e34000808000ad466b94803a0227e8008c08013d500173082200332d000a8be7940003cabbe6801681e86880134035f900048c2c180005e08007ed088efc80e608077a70113f88040,
  0x8146c5001f448006080df37000168804e08087a10002c480240327b400081574ec000c0801d87016dcc8046081853b000210809c08007bb061d28806608006bb004ecc801419c84c00b208123d90001e0801808001151951b0805067e5b00004054438007a080e61100042480d2088283100005081a208016db155c6480785f9ba4003208042f1001dc880f007dbd8043c080be5b000e408020080d27f0006808058cb031000840800f534582088024080310905f28080200f93400016080f7d30000e480622a0b90001c2f54b8006e14d304001808b326100002c80dc080008308000ef2d6ef5003608001fd01c2d880680802c81000698813e094c8f1000014828801e87400160268e0000e10b394000a236af000062a042c00480808a6d013674804208000fb5d315081940800edb0044c881ea53fc7c000c061a4c00720f7308007401f8d001980407000034,
  0x51228001a73a15c00a6081307f002e38804a057c64000422b534002002143c00be080146b032bb080b00804e9500e470802801a5e0004808013c303045080600f39f00020080004f08000e3328b1100525fef44006e093549f000010809635ac5c0148080098f0aad8481a655db58040c0b48d0000c0c3bb8000e080116904e2fc801e08002b30293c0800408023ad001968803805c8a8006c0802add00df90800c0ad89d7000008802208014e301b81c80b006218c0004080258d084a5c8036023c40001208019810013ec802c0802753002a7c800403d3bc005c080158315cf5c80ca05f0d000480804d2900e160801e040c8c009e080d8f50003c8808a08000c50274fc829208b3ee1000090802a0812a01000fb48002080cd57008b1880160813fb700066c8078d0970400ce08072d90082a0810e0c2704024c0800b93328e5c802813587c001829fa6c000c,
  0x8008bf054908800a15fdbc002a0399300068021920004c08036f70122e88018baa30800d208131630001ec80a20800065205350805008119050007d081ae080222101334480c008039790023f4804e0800683005b6880080baf9800d832ca8800100362b8007206f024003001a22c003208006530154d081140869a9f00006880e8080ce21002148807a62414c00ac08029ab00105c83a208006410e3118801464fba0004e0800049080067f041a05000a084a16700003080744e2e78001603429c00320800bfb005ca8803008015c1000c6880181857f8007e081c4bf0009f480ca0e3e68006e080036d6af84c8034080002f08000df0ca59d01a43577140222081ae9d000f1880140231a00024087bf8002208751d5000084800601d208001a915a3c001608746410001988062a5f58c00f0080121f00d6c4834810041400d0019c8c000608008ad0030188030,
  0x8340c9000048801a06250c008e080158f01a71884b60801a3500642c803808149a50001b480126b22f8002a08fb8400100802d43002634804408010f10010fc801e0800751004070802a4b481c003a0800be1008a788068076d080016080175d2955b480ce02a0d000a00802c35000870800e08071ef0034ac8018bb0d9c002408277f70000ec8004080a69900b454803c049704007a0800757003b388084099ad41000020801e0801aad00203c810c088775100003c8012080803f0006d88228080249b017d18820a08eb62500006c802406867c00024271d800180812bad001f58801e08db6c100001c809c41675c001808248c001252e580002e080199903fd8c8006054ac8003208003e513273c8006080386f001838802a0317bc003c08053f500a44481b65c5fd0024c25ca68002205e0140002080018d07c0f080222702ac0090ac10c4027e080b61b000730800c,
  0x21a758004e0802cff000f3c80c8080485b00445c8084086c3cd0000f4804c0800c255d69e48156080017b03b2e0800e08001a32b1a8c802810e9cc0024080468d02a06c805c08a12a9000074804e0800aa900fe38808e2f0d24001a033448004c0800b1b0056d0802c0602a8001647591400180395640026080d12d00025080de08002b317524c805a0818f2f000f8080c65f6c4402c20800db7002130803208008e1014f24816e086deef00007081da08029050616f480a21f7908006610f03400966532c00060080092b005d80800aae5bd400660d99e000440800f254b4b68800c080002f08001bb19b4010004080017f080037303a51900183639a8001e08f6f4000c08000e302504480620804f91001ab0802e080626500132c80300800ef90156fc8020080eef10003648054080244d063f648034080a3f10022ec805408887f5000024805a080546b0008b883c008026810041b88030080892700094880082564f80040,
  0x80629b000cb88018080314b00153880040802b3105df30801408005090061d8803c0813b1f0005b0801c082742d000348801801def8002401e96000f00e0880002008207a9000d408156080534500467c80f00800a75269bf4806030e6d400042ebe34003c0800923001b5480781d124c00240800355191004800808646610000f4800417fe8c0096080055100fd68800c0802b6d01a8e0836c0842fad000258801e0635c40002024898002a08025310d135c803a08000f12f9d00803e0d634c005e0aefa80098080035b041ed883f001e278004861956800160814e610000fc807a27d0e800040802aeb00bd0080387027d000d04399b000b6030dc40012080074f0058a08058080959b001d10800853e6a0002a0924140004cfd1c40006a6489800144800d0005405103800be0294540054c0ee7400ba0560d0033c,
  0x219c4007e08005fb09d3e8801c0800fa700da40801e080da7b0040a480600800a8100582c8054371eec005a0801475011dd880560803c1700167c807c040b0c02cc0b97c40096329a8002a008107a5001540805e4b108c0054080183524b7b481e208018550d1498805a08182210002e4801c082525300006c80060800aa90035a0801e05354400260385e800120803ec9001c0c80401470fc000608005930112388030316f380086080011901717c80a2080139d0062d880360395b4000408007f70054fc803c1ecda4005a098466d000018801205256c0036080009708000b3c8a1c90006030bc4004808104bf003c5480780802f7d08a9248014b8ce5c010647adc800180846db90001c8805a16602c0048067854004a255340006408005cb0529c880e408016db07b5d080c608003c7080048100d0d500180800d79020c0480680dadbc010802005401985b1abc037e,
  0x46cb340004291d740060080fef50001a4805007e98c001c080051703a9a48018082aa430003cc80061bca50000c0322f800120804db300b814802cbce84c0010080adc300081c801408424f30002d4809c25f46c00040802195010bb4801e818dd8001e080d04b002fc4805a11b3f8000c080505300d4d080080c7900007223cfd40006149ed0003c1b2468001608001371c27bc802a019f080020084e4010002d8806c11c0000030267fa000343db43800301155a80030080018d017c8880b008001070ed3588054c86a500156080b32d0035fc82924638600272080436904f8ec800a82c8a8001294a8bc0030b750ac000c064f2c003c234b94006e080098f90d79880600801d71004598800a080016108001eb01fa1d014608032b7018658801005b7e8000e0829ce1000124800608046c7002210803001ed30001e,
  0x22208003c44152000580802c23001e90811008006b90240d0801c1f8f7800140800fd100ddb080b2983eec004e0809ebd0085b080fc0800b0321e418804a080007f7cde9c8022100002574e4a080720800c2f001d04800c039ec4026601edb80202080004708002ef03ce650002b4f2b00060080026b0068b080580ac6e000360801bf70020648006080132d007728805a080038f2eae44803e08013910d08b8801808004931b69888028a80e2800722eaa3c003c08000e9049b548060080023b07ee1c82900841cd700015480ca080b9f9005ce880080803173008bd880300801f0f0069888046024fb4000211f5580018080028300b9a8806c799a600030aca800001c0803209003378802c2d2950008a080043f00399480340802a0100aa4c80200800b119b7dac8022031d70000e09570db00002c80a006d23c030208014e7010430822608019cf00294c8012080013900f5a08090080052901ed80801a,
  0xd58a7800c008000650800101239179004402303000a00806f2f0036308098080116301a0e0802a080eac5000994813c08006a30a9e2480020800581016670808a080504503211c809c0788e4054c2399d400160800047080004904aac100300b8ce000080802735007970802208f15a7000024801e080d9a90008d0807808019fd032ee08024062f8800ba2a50dc00780803b5f006a5c80680834a8700041c800a0800083080010f0277510006260004001a0821d3f000730800c081e31d000088803c080085104e68080240800ac195cb1881180801a2d0673c88360086d5950000488008080064908006df003779002a0d83ac00520802fd1015e40800e5f9c5c004003ea9c00123adb8000986d2b900010080006b3ee470830e080204d0081ec8036080035b079558804e080025f00848c80f62a946000240800a97001aa880580800e570fca988026088418500015480280800133080015b03276d00800804e37038024802216f7280080082b8830001188018,
  0x8002ef009cf080181869c0000c080051b16de38819a083a9af000604809a0800ce30039c080060801145031fec802a080011508002a504a0a1002a41a1d4006e08000ad080010d03319100240ecb5800043e93a00032080082100c73c806417db34000e116b580006053e5400362fb720002408169e1001c788064029d30000e67e4ac000408003f502ccdc80d208247af00013881385833c8006c08012c13c7e00800c080115f208098801415db40004c0815e59001338804a08011a5094e5c80100801229008a0c804e702d98018c0800a6302a0c08348afe0f0000809132ed000020802e0800e8f0c018c800c08006a1008c6480140800e570a34bc80280801c3d020ae4802a6ecca000320804e0b001984808408044290008e481080bd4b400060811ef30025e880060943a65000014807002559c00924d4ad8002208022db00c71480300823471000474804406dd8c0006066110007c,
  0x800ae5155620817a08091d900b284800a04d9b800c80801087010ec8804ec8e4440004080017b08001c103d0d5003808007e10058b4800434d0f4001e0807dad00045080b404eac8001a082139d000f94800a080284900a080800e51637c002e0800da300ef5880020b8574001e01c958002266eafc0008c30d3c010008008290204b48066075828001e0800cb9004a4c80200fd744003485022400188a5ab40024080b66f008f1c803c08045e304e5f480120fa470001a2dd0f4000c0c4cac0034080007f080059502fa9d008a695b68006c6d4d30005a08718010001bc800c080430f01244480180685d400388818dc002208002bd026ee08030080058f6c600080060802fed0172a4801e04a65800660800841002544801e0312900098080011b14b88084d40800f951427a8800c08001017de4c080043a7b980018083519b00004880720841b85000054811a,
  0x80058f0ab18c801808002e70fab84808408004ff006d7481709ba4ac0016080030103b790802001a93000a0085a9f7000090805c0800c11001b38804e06517c002e05cac000200800059080010704d3010012080ae71004bf4802e080049300498080b42cd4c801d608390c030c08039230049e480900803b5300211c800a08000830240608020206de000280802903003ed0801443cda80084080033700c4a0806c0223580004899580003c02626801620815dc005a08001af08002c5010a1100660800b1101b6fc80c2065fc0024c08114dd000368800a080005924f18c80120878fe50000f08072099cde900002480420450d8003c08008dd0f483080089f3c80005e14affc002404263c0042081f99f0000a880ce080062f00a0b4801c0804e670003b480388f33cc008214dc90001e0800a6700264c8056a4d878004001fe48000608022ed003e9480ea461d180224,
  0x2ac0c004803d80c006c06576c007408041e7001ebc801e080098949cae0800c080041b0670488018080039700431880400800239015b88802a0804f67000b04803e08190c1000ef880460800565065dfc80200800683005df4800a080277708a6788008086c571000128800c0800f5327cc40806cc5f72800d0056928020a0803a1f000ccc80fc03320401529ca31801600800067080026b0f8209002c0835b0d00008080068cc5ac001e08014a10029c88036081268900090480060800b2d001e408046080124100e24480e00b9d30d0000048018081102d0004b480a6080067f180fa8805c08019a30035c0800a0800be12434d48002068758000674bdcc000a216468001a08003b90046f4806a08003a1af1400801408018c70085e88526080035f0064a4805408080f5008c34801a09fba2d000010800c08002a100791880280802db30016f8801e0801f910007bc801e0801a3f00c990807a08c098900001c808e08276830000c0811c03afb8006a,
  0x1c908001408092d50056e0800493fd9800120347340014080019108b234800c01befc0022b63c10005601e91c007666cc78021e11e8d4013e40ea6000100800f67002ac080240f0f18001a6232ac040605d7c80144293850008a08000ef00f8f4800c020f7c004a07ce5000780830800042075b24000401ca64001e2ae2f8002a0800ce300c0e4800808038c900221c80180801b2f0022cc80060800a6fb1f21880460800985023d6c80320800a7502d15880540800ec3004b8080340802f41006e88804ed926cc0038c53ecc005a3ea3580004080161524bf1080303d5450004e1e5094002a16530000263c98b4001e02ecb8003408013af01aa9083560800bb90802e480040801655013014801e2903a0003808146990000b080120800dd351e24c817e0801ec7003090811c0a41f2500000882b6,
  0x8030cb06531080200adb3000243d7a380090080038b15e5e88010297bb8001e0894a7700009c806008015b5005c6480e008281cb000cc4803c080233300065c80060a8a580004080005908000bf0a26610060080095f0470a08206080bee5003c44802e3f5268002c01be2000660d63540022080025f0209708596081a2eb000194800a080c0130003f08056080004f20ca8c803a022c500024080009708001cf03a609000c08017e901d970805c081c8df001238801008055b10003788038080050b005df8800a08044db012954806c0220bc001e08003b3030ba0805008148d3001c40804e06674c0052a83c0000020291c4007808494c9000034807c01ec540162049e90009208003b9007c84802237efa8003208006790301648012080cbd7000320803c0817d2f00011882f8c3f25801ec080163909102080ec0ad701900000880421fbb2c0054080033708006ad004f850046080844100093080020800869023bcc8082,
  0x991ec004408019510014ec800a08b2c6100009080240801b6500f468804408008715975808024042118001079d1a8007208000c104161c800c0800161012f8480300669e402b405adfc01f64fa47800126ec97c0036080074b003f18805a060744000e08168ad0000b8806a0802fb302fd0c8006080f2a7000d9880360800ad956004c8036080015d0800199164eb1009c28ccf8003208005bf004a6c80120803c01003cd08096081d4d100109480be1dcd7800c00801d3904339880120477cc000c17024400082dba4400240836f5500052c805e28ebb8003e080599f00203c80063089f000580814539001b6080b60800b57082c948108082890d0001348244080578900054c800e08001f702f9c082aa080002f08001393548dd00086e6eac002a0801039005ed8800433d800005442bad8004a08013ff007f2480160800eed029aa88144081354d000150801408160f7000a8880e817c6b800b4,
  0x80ffd900012c801402a38c0048b6b3dc0024166f4c005a08024bb002df880a2d16564016c203d6c01d608064f9005620802408001b1032ed8802a11e3dc002e022428000e0800bb7001a6c808a0807e47006068805e08aeac010808029110015b483840800b03792fe480200800d2b002e54801808003b3011074802e08001f30ae76880260e3384003608045e3001820800c06b99800120ada04000a988b3000323c9a3c001c05a12c00da080089b010c40802e0724ec00f6080035b00b838800e0899140006081e2e300163081060932dc007e7204c8002a01fc5c004a10000292983608036080e20300032c804cd57ac400860800c4105821080de4a01dc01ba02622001b602e194003208058ff001270801e0801777021d7c82ca43348001147bab8800c628f844001e1292300034024d38001e,
  0xaf428000608002696c249c80360800641015d80800802389000945ae178013a164e3402d00fe67400063c2648001c093c90002a0806811000d5c803c065004001208008f500f900804809b550001414afc8001e08000890800257024acd012a152fb800180806475002958809c08045530023108002043094001e1c4d500082310254001408008cb082eec801e0fef3800280800c2f426468800829cc0800484e707800580800b4794de3880329ba4b40066080071f4cef2880700800c6101963884745e8e1000080801837015e00802a080315d05432c804808166a30015bc80240802a1300251c80300818b530009dc801608029c3002508801e148584001e08000975de670802c081189d0017088018024218002a03109c001217fdd000cc0a4f78002e0801b3b0090b4805a0819ad50013f8802a080276d0d32fc802008b869d000074801c,
  0x32c1f400180819e7700065c802a080079f086f38807221df640040080003d080013d29a595001402078c002208006fb155a488062ba9c94010c08013ed08d42c82de08009770019c080ee08017f5075abc805008012412fb55c8034080f82d00177c801e0800d010065a080080800c6d00e650800a25bf84004a08000e9080044f036069011e0800959001af48014080060d00ccec805a301010008403bf1801680c2738004e030944004007cd4c00720803d750119e8802a0808411003714816216da60013a6a15dc00d6084be750000c0829607cc64002e01fe7800a41735f0003608002a1008cec80100cf4ec00360e6928007e70455c000641f7300014080680300b108803c9ed3b0001608006f100a65c802a08000e307c1d080260807ded004564802e0801bef0305b8807e0819b970000fc81760801979008240824608024f50015f48028135d44003202f8000004,
  0x8030fb03bb08800604cf14002c08007ed00cfd4805e08005f3015348808c0800a8b023bd08028080d70b008460800610a37c002a080164502db40807a0dc81c00b408450df00004c8208083a18f0005948098036bd400e40803c5300070c803a080115904396880180807dd5001ae88018054e880078a82d1800140803b1102929080663fc6f4002a02759000100905953000030800c08012c1006c488018045f480014caa140003a080041b06060c8032048218005a5965ac001c1d7234002a080085d404268800c080006d5da53080440a364800460df1ac009e0800b470017c080a0574e00018002550001e83273700028034ce0003c048d08000c0808a35000bd083b6700d5400d6161268006014203800120da10c00023f5f50002410000d30295b880300802a1d001988805a61987c001608000fb015018800e,
  0x800685008f888056080079f0a7adc801257fbf80070030b280038080008b08000bf081359005a402f7c00ae08012b9001f8880940839d000fc0800d3d5de6588144bfdd500038080055109d4008024061058000c08026ef002720801ed95dc400281206e404b099c96c003e080082101d6488012080614b0012f480425b3c3000a61516bc00380801ef7062da4802801acac00a844a51c003804451c001c028ac4006042648c003e080137b0e213082b20804d8d000d0c802213a028001a080008308005cb01f9dd001e1925f8000c08044f900c6a0800a08313c00020205780012080da0f000c7c801c0844d4100012c8176080067f0059c08036ab0044001025f8240062c5b5d000640800ddb4faa4880380809103002a388052087e4c002c0801df9005bfc805a080015d068e8884140800bb7070460808808058ab0041108006039594004e,
  0x8051350005ac83560932e0003608024c50072bc81003bb25400cc0800107080033d00da7d004e023dc0006e04c39c007c095283d0000248036080207d14cb80802a24eba40036080006d049ec0801a22cf7c001c0800db7002604800608002e739eef8808a3aa9f400440811cb900017c802208038e100406880240808771001c208014081304500237880a8b21108018031e4d8001c69b4f0005a08021f104d1848020549f74007e04468000f4080138b00127880ec043040001e04b1fc000c0ff1f4010c0d266c00540aee6400f00800737093b7c80440802cdb096014801c0827c1f0009cc80a208006cd0f0528800c0803c5b013050804408001330193e8808232687400200e6b9c021a080c3d1003cf082340802531008aa880380819d170001b8800a080128f002364804e080970d00538880200328480048081d857000218801c08002a504ea2080440802965005c188028,
  0x805c7701f28880120b7fac00ca080044508005770053a1018c2ba358008c080013711965081c6323904001247bf80000e024064001e08002ef012878803049c4c8001e0801163003184802e0802d3b047190805a05db640042316cc8000609987c006c080062b14511c802001d63c008e081097f00046881101aa128009a0801d5d035f04804a07ba9000a6080293f02c12482ae02a6580028081e7af00013880ba10cd04004e7a02f800140851b650003a0802e0804a1d00a614806c1e135c0026080009d0800107031a61008208013f301a004801e080044901d2e08032d9876c00be0800d2b00a5008020024740004604eabc004e82db3801f21d93ac0032081f5b5000f1080060272bc009008011470057ec801608016bd01ccc88030b37e580090080e81b001368805c080172702ac40806008052ff001900803609552f300003481805bd6fc00c4,
  0x8008e10cde3c805008020e705654c804208000a716b730805a50662c000c300304000c080080f01d4c4803015ab94004e6af750001ea8001c00528b407000080800515003380800c0800f7f0340a880760800bdd0176dc80960dc65001820808e1f00ead480120be958001622119c00565658b0000c080094d06f5f88060080364d03dda8806608004cd0f60f480ac36912c01be133dd803d6080051509c0cc802c0807039009f2c801c080570101d1e480200dfab40030081f7ab0001ac80520abe58005a08004a30821ac808c26dbec0042080015101b6e8800c02cd10001c081951300034880720fcd5c0042080c72d0022b0800c076c98002008000e508000ef02a6c9004605fea4001e080887b000210805408014bd16cc9880b60806ee900175c80400f63e400c832cd0400220b01d8004a0818ead0001e4801608013070102d880e0463fb80018,
  0x8017cb000e348048080032b26148c81040807e4100b7dc80d2080326b022d9880100800053518358808c7e1580005219f6d4002a0800251086e68803008a1623000018812008001670251e8808408001f708d120803801a69001da0822e790000f483b4080013d1337248058096021d00000c80240857ce900011480146a8cbc000613eb380054023180002408036e900066881920887fb5000134800602f768006a173604001e081fe7900067880800802597000e68803a0801b41137f0480126e02e0002480f2f800140800a1f3e5d9080dc030a08003610233c001802fcdc002a2604d8006c0802a25010f50803c08086b3001ae880120801ca50f837c802a0800017100009522f68100b6032f24003a0801b3b021c60805c86a8980054180000bb00bc082860805e130005348402080044f1af310801212b3dc001808e9d400320857485000188806c48c6a00012026abc0004,
  0x857d150000dc800a0807fc9000960802c1c046800242ba840007208008530039348178080d64300021c80801cc87c0186080486d0003e082d60800af11d16c4818c13987c0034288ccc002a080048b00f0608006080010d1caafc803c0800f0d0658ec805c2b8854002eb7f7380042081878d00078c80360801a05038e08802c202b8000100803d6f00336080f608067850220448006156cd80026043f2400060ad9f000ee08169c0080080623b002774823e0800d01001938806207013c00be0800e2700130880064d247c007808344e3000054827812ec9c00dc11f2740032080049d0479f080360812ca3003424807e72d0a80072080eaeb00546480cc9bfb64003c08901bb00002c803608005fb07af98801c08007c901f770804841e3200002935b6c00f60800f071551d08022b7d08c0018080033700f7ec800c080e2ab0001a480aa163190008e,
  0x8c018007e08001f70fbf6c808a0892cab0000e8800cab3ca000a00800043080015b04bc61003caee71801ca0817b9900167c81a208006b900537080080801069015dc080160ce7fc004e08040b1005b38801808000ef08001911ea519001208006a10032dc802a080462701a55080260cec5c009008001d330725c803618cf8800225e2354000871a28c00460808e79000528804808001c100ece8805602bb34001016bc0c006804e11c000a0804f6d007908803e080010d04dc9c8070080ae4f00018c801208012410025f8800e204104002808003477957ec806c1b258c011a081228900042084d4082dbd500007882340802527029790800e085428f000034802408028ed00119c8012080406100ba8880108e9e48001a08004a90057ac801c02910c00260801a0310801080a8081d7a300062080103546000012081cc810006b48096082ebd9000090800c080044f0c9d68806808075a7000448801809e7380012,
  0x8fcf00007c0867de10001988044028e8000464f11b4000c0810d27000234805a2ca228008608335110007b480048565fc004808002517f7a0c8008080375d075524802a0805d950030a08054bb14c8001608000b3080013902268d000801b874004c0f3c9c0038080167514a7948046080015114e3088020080161b00cb1880460830bd50000cc8038d3786c010608006078a89a08170182a8000fc08007b500ac588090aedd38001239c8cc004c275d3c004869fd5c005404a4e4005642ccc801a40800095080042d04fd81021a07296c006604a880002028b8c0002a080285d001394801e080642b0029f0804215d9ac0094261234001a080096b0020f08018080006d1eb7a0804c08005ad00c9488006080175d05832c806608196bb001bf08060149850003cbf73480150740ef8006e08af43b00007481984b403c021c0305bc0006,
  0xd52700014040048005e095cbc300000c80328a09880018080035508003f101563900480d96a800ae53bf8401080db10c005202eb780038080082130f0e880ae0454cc001812772c001e02476000180800cf10347908006336064006a5c1090029408011e72d5358819408003b90047c0818a0802afb012b7c809c08010f30014c482300800eb71837ac80422d0c100006080046913f98480307cc11400245a1534004c050dfc0054080003d04a27480240808d9100021c800e082b14d00014880120233540012145870000a0800869006f54803208867170000c88046508854000208017c9054e68802e082090b0000848042a7c8980068080028308002a1016c7900360883b390000f480842441b4007cc6eff4034a235528001e04f22c00400392040038103f4c0052040cf8018808001cd008cf8821a0420fc0152,
  0x80006708000c1034fe1017a08000651347548198032b2c006e08001d36b3d20803084f2c00034064a28004a08070f90008b4802881b5d4004e0800b23005b98801a525b1400420802d710199a0802eb0c28c0110040dcc024a0800071080022d03fbd101c208079b700833480380802ff9009ebc800a627fd8002c0800fb30049f0800a0acc5c00240b65ec001a2526a0000c0801127003218801c080006104cb30803e87d67c00ca08000470800101136ec1000e0803a510125ec801e472018002e083547300033c80560dd4a000a20800bfb02546c807e297da0010008016ed019ce082c41d01180084158a900008080c1cd002900810c0800925005898807abfa9ac006a0ca56000143972f800707e4de800805454c802202c4e28006c12c00000360800eb90012e4802408005b30083f480020809cc1009fe880300808293000fc8801608053b900f9b48066,
  0x8029f301597880c60805d67001e6c805008029a10067cc8064080387d04b444800e0800373007df880126bc5c40004080811900312c8062080059308008dd002c49000a27a5cc04881f6f3400882714dc00ce1973180078080226701a0a88022080396b003204800208ee32d00005080120804bb5000c74802e08011a110d070805401bc180024080005902ad2080260806fcd01847c801c02f9f4003c0da19c00200818f590001fc821a100001d1d16908054089e9800260e52140006c36af000463b71d4006e080014b6c7328803c0800c5f00245080222a441c000679bb4000a2080074f02f364809e080028d01214081300800053917460818c0800133013ea882c008000a7080013902525900340800f074e35a08024c0550800180800935008148800e08244d300040c8036043f6000060442f4000c08011d111a094800a06736800200804d830005f880a202bb94000a0801a931548f08078,
  0x289294003a01c2f0016a0801349006db4801e797f80001208003f1067174802808018b3005604804e080081501c0508036080ecdd00060c8102080022d02850081880800dc70138508048090e575000020801e08476750000f48018080565f00583c807c01a64c03e057386c001c0802a1300132c806e4c73a800160801da7021d8c80320240e80028765d9800120333fc0038080074500ced480a00814d7900084c804201acd00018080014b0c1a408002087b31100008c800c0805e57022edc8100085698d00006c80544c70c400b00801393007f2480542ed6cc01c80822ce7000314823208000490cf300806e081d33b001b94801e2a4b58004e69e47c012c38500c006a01bba00018080179f086d90801806a740018e0804dfb0081c480be0800ec3003318800c08b20d500003080240803e29014148804808342850003488002080da3f0036dc806c907a540004021234007e,
  0x80075500853480362e75780090080027711ce78802a03ca64003c1e8a5c003a080025f0087488002080064d83acd48012041080016c0803857000eb8808a0802e010993cc83842a213c00140b8b1400302160140060092a62b000034801008035e700f3fc8014080d37b00777480ca0295f800020611440010099e1c006e739e98006c6944b0005a0803a0302a34c8046080539f023fd080cc3672180084080006d1024b081fe0800c6d258504807e08000c50470b88008bf7838003c4d2eb0007208017230275d480120801ec50266d8801e119af400300289dc00428f78a80024080098900c94080700800a31038ee080500800ed101e5c0804e28b194007809a23ed000014838e0338880044024eb000185a2de000880806859013b3080540866d9900004880c6080092f03d20c804808e644002a2b02d8001408004a9004db080c6,
  0x1eb93000480800355049220801e084070f00004c8040c0354c0054080e0170047348002030428006c31892000d222157c01c0082d9770007bc806e080001310c8e08298080015b080051b02a6f1008a08012b303a974800c08003fb0b7a8c801a08024cd004b508004439f38004a080247f00451480102006040074056e3c006608004932282e0808a0f887c007806d13c0004131b44000e0800971123ad8801e0c12ec01260803a87062bf0801c0815335000168809808073810064488006859d0c002a08001af1614f880780800d2b090f88808208377270004ec801e0800f5b005a78808a0800f67003d5c806608000a397bfa8829408023030577b080fc143268004e0d3554003cd17c8400180882c6f000054828e0804f670290288144080157d0053d0800208003a125546c804c6d77fc004e557808006864347800424a884c000c022d4400363ee4800006,
  0x8003b901f890802a0b6724001e080048b039a80800c08031db08e2a88002080083f001cf4801807aaf4008e08000490defa880362bbf3c00a411db7400040808c9f012b9480ba080811d001f08801401f4c0009650615c000a16ea80001a0801bef0170ec802208c0cd100004881d60800943008864839c049694002a0808d0d001ab0801e15452c006a826a40002a031c44004208038d7010cc88050087957900015880340252600014027448001e0802a5f0018ec8034151eb4007814577c000609e40930000188018445c08002402c8e0002408001a308320880361686b4002a08002bd058db8833c3082e0001e05916c001a08042f10034f08012021b3c00a20257480010080001f08002952b7d49004401dd20006a08002b3080030101374d00503905d4002819bbc4024c08005cb10332c803c02a7440024184374004a,
  0x33dfc80032080187100133c8006081e7010002a8801608005cf28707c8032080cce50033e8806c07cf6000340805293007c9880c808004279b7db8800a08600eb0000cc804e0801a4d0028c880440397f000c40819891000be881b608090e9001bfc8026230870008a09688c027acdcf680008446df800722af244004c08436510000b480b61fd4d001aa0802e7f000b24818008002ef08009ad00523d000c1a3d04001c080055d064524806e0819cb50004d0801c080010f01f60880301ddb2800900810003000108801208007eb4397ac801808c04ff00002480420801e070457e0800c0744d8005c0cbdb000640800abd35e6f880422da794013a0800b51084bf08456089cd40120137d5c0006036418013c1cae2000120816543000dbc80620800065111c2880160800f53367d648048080388f024a5c8068081d14300074c803c099694015a080650b003e4080080803a5b0007708010,
  0x2de4401aa2aa0280198081732d000d78802401b20000340803f41016d28803c01ffe000b603290c003a0800f7f05fdc080120a34040038080c433000d24801c09651c00080800af100166c81180800287017afc801e080050b178068800c020a600038080353302a4d08022080009501d0948042080245f02dd38801e040a1c000c08005db0b4744801808000fb08001250c531d00c6080003b15a0c88030083d735000078802012138800a26b0d4c037e080035f0057e8800408034e10074708014be8f88002402e1c000d608037d501f23c804e3d858800f808015650627388036080062f16be8c802e0800c61005040800c081178b00241880300800a7f056a488006080106915555c8036050fd00078a7592003260802a010010ac803a08004b10172208080095ce0001605ae1c007e56926800b0080010f00f788807c028b60006e08009592e583c81600800259068ed48126,
  0x48be4001808010f100bfbc80283795e4007401b3c40010a92354003036761400080a2ea4000a080138700f2d0800c0b43180038080055701da58802a03622c00760800a8504c8488024080073705f100801a08044f9000514801e01e230003a038f34005407d13c00308c28b4006c06521401dc0a93ac000a0bd570008665e45c0006080024b092e1881e40800b5d09d590806613770c035a080bd0d0009308018d8e220000808000e3074f90800a08002830db54c802608000c101b5b0801808006fd005540805208030bf002dfc800e0800115050a80800c74d448002a0b07a40016075948004a08002a500628c80280800065051c2480240800f5b11106c80620801fff0065d881ae08001b708003f101aeed00629db6380120080555b004c488018036158003c0801aad0008f0802e08007cd008c1c808c10d1c400524425780206,
  0x8016ed000a24801e080254f089158800a4459ec009e023998000608417eb0000bc80f60417a0000659052400228fcd30003c08000ef080034704dec9005408005650071d081a0080161b088690802e08003132b80548032ac391000b808001150696c080600800053134700806c0805cbd00cca88006b5a7b4055aa1fdf80030b149b80024080bb4f0016c0802a08000fb080010f0126c5004608006cd04272080440809b3500533880400817b5d000198805002c6a8004e021b7400dc14c634002629c1e80028021ac80036081efdf000a5c800608005cb00bb50809208565750000f480040819093000444802c0c8bb400b4075844001e081f79b000688802408075e50002e080340800b157654f88026080103d0cda0c80820e032800c275097403be080044501cae8852a0800515010cb4801608001e700adb8800634b0fc001808016070171fc80120843d8000808009ad0051b8804e,
  0xa0e55800360800a49026ff48008b379dc003008020e3000cec80d814042c00ea062d3801060800e09192bac80c8172ab4004002543400c81482ac008a08033410089d8801c02ac60012208011814afb3c80300800137018e2482aa083e9870003488084080a29b0092a08164080da5d000ba8801e080bc8f0007c48022085b3910000d880140800373007e5080060ef824000a0830c670003f0802a0800b113b0e5c800e45c02000604b74e00040340020001203c09c007e08003290705c08038085a9530001d0802e080015b03609c80140a108510000148256080013d00cba080a2080040f0a503c80804e05e4002e0803611000c00808c0805f95000d28805e1524fc047a080023b024468806c0800ab5003f6080660802f05001d64802401b06c0068c8c45c004e080179f156aa0806c080988100fed8800c82a17000248fdfc800160b35740014033e8c0018,
  0x8001990b0b4080540452d80066051c5c0216080c2ff00026082b01c1340003e0800151c04f3480040da2bc00560800b7b3195d080d808000c50272e081300800e6b007380817608005930650d4801017079c000605a8e800146820400016080cf9b000f9c8044071b4c004806018400281ed6d4001e0800293027a5080240801ea1014ad8802c082035d000070801e0800de70027a48046483cd8007e0801c9901d88c800c08006d3b97fe4802c0800be1001bdc814e0800a99001500802a019f1400e0080024b01d08484780806c7700150c800e0800c910369a0802408002e7007c48801e0223b4014e08018ad1266c0809c1836a8001408006df0106a08078080073700967080280800359007920800265fa04008210f428002608286870002ec8036080115947be20807601e564004e08112ed002118804802dac8000c0800d850063308078080020900bac0801208002330c312c8012,
  0x2a440007c02f20800261d7884000a6841f8006e0802f0b02279c8016080275f000a20803807b6b0000408000d3012078804e08002655fbddc8134671eac01e0862504001c08090c1000ad4804a0800259019178802a03070400540ce294005e0800d870325e08020081f7ff0001a0805e08017950033848006097cb6f00001880266195ec001c4259dc0008059554015408040eb00059480c8083743f000224808e03f5700284080010f32ed68805e039264000e080059500e810805810001f305f82080b40520f80002af6244001606bbf800060801db3149fc4812c08004bd03f1ec8068269d4c0196080138b0e9e088008081f697000a18801608071d100e934803c08004d501566c8018080836500023480b09eb4fc000c0800305221c7480700802da904505480300800f670e2efc8114137dcc0048080fa9700021c800203e4b0002808000438400008020,
  0x807f15001e9c805a114ac80062026ac404ba081d4ef0000908020080236300cc5080060802ae300490c802808089510008ac808a79f3e0000c08003130065b880300800fef06580880360dc4ac001a0802c09003ce8805208001af1613f48012080264b00ef40809c1b4d58003c080a21300027080120804d59005e2c80020804bdd000b78803a080052f0192cc8002080058f004d90804e0800a6f02d0ac815008001eb0800251009275018a903420006628d3dc003008001bb02e1dc8008048ddc00160800d2d0569588002a63ff4006008004eb2298a4803a328b000426028b54001831ad8400ce0e8dc8005408000f16b1c4080181564d0001e08031a900288480467325b800860c8b4c000c082b9090000ac80c408255410005dc804834613402dc0707ac00321d1d3000060349f4005451793c00180674cc000c0806ca901b10c80040802209006e948056,
  0x3f4f000f4083262f0000d880da0800f071331fc8052080079d04725081b80800d21356c80807e0805243001dd480060800089021ff8801e0808dd900295c804ec21b200174080009d4c9c2881620800b2d00da7480ac080068300bcac80fc080042500660c80600581dc0002be1fe0006439f648002603d27c0016080092f027f60809808011a701aed0804c0815343002f2880782dd848000c0800359080042700a231000e0800371264d4c8028081746b00098480120864d8d0000c080080683300094064c3800500828b0100006882580806cfd01cb2881e6080020902648c81de0800335006e70803c049998000c080026b080038f011e2100065da0d40014080d8550001548058080011b080017b08054500c2080065b0228c880469a64f400120806661022c68800e1a10d4004e082a0890001d0804c08049e1002688813a0b3c6c0102158ec0000a23319c000c080036d00504c8080c25bdc00ac02cd3c00c0,
  0x80000b1406f480500803ff100da84800408001e708001f702057500066a4a7800b408000ef0d0b6080540800287006b8880bc35b300000a08200e1000eac804ec5d2d0003009095d9000030817601efc400de0800b9b164858801ed818bc0396080060d00d7e082f45415b8011acbb13c0052032a60004e757e0c0008209d040016080128f008ef8800c03d230000608654400248ad0d4001ad624280034080443b0015c080783860700066080022d345924801e3365e800608a1d580008080033d14b9188010816a38000e6a50dc00361b331000b21103dc008a08009ad090bb880480820e1b000348809867ccd800ba838cfc011a0810187000cd0816c0914dd50000188024082c4950000f0805406298800b408416150002408090268b6000060800dc90165848050b6c9540004080123102685c810e0800e350015f08050,
  0x1fd58009008006df51ae188054249c900044342088007204601c01a20800281080029502c16101a417ebd8004e0bb74c00b667cf30005214628c004e74a0300014335588005a08000a70224ec80780225f400100808ac1004584800628b4f80080080c92f006d28801e0800f29002ffc80160386700014081fde30007b880b4022660000612389c003c24e17c001e081b70d000fa0800c0840f990000b880160800b2d0026f4806e032a8003b443ed28005a08002e71101c4801c080a9fd000e4c806e0800641021070807c580d88009ecb402c01ae08005bf265440800c082818007208001a5012a44803e080056507d8e880a0d560d80188080e1cb0014d8805205b4c4000e080121d00891880244a2a500022083df2d0001bc805a3f58380018080422f000d68803008000830dda1880260809c7f0028cc805a08028070023688016,
  0x8005650452888042080016700bf4c8014082d39100043c80420800e7d08b65880280800305011ec8805a3fd0ec005a029670006030183002fa21c60c015c080031d16452cc01e366bb80032033284001c0299f400240816735000234800e66ba680078142cb8009c020c2000760800043080044f03a9d501ca08503ad0000a080ac88ac580200080448f0119f88036053f44001608934490000f0803e08be1a700002c808e080315d0048d8801402dfd00040a6fad00014080d44b000b3880060dd12c0150c5768c008208001bb0b49d880261f120401ce08025010162b080cc0801003016ee8807e0813d1d003124800a02d7f8000c4a5350002a1ddcfc001208052090077e8800276e40c004c080984100dc1480680454e4012608004eb004a80804c1e56e80078ad9ec800540800b470f08d0825209f485d00000c80261a48200004,
  0x81002d00043c8010080028d08006c500a26d00aa089fe4b00002880821b0864025201dd60033008002390729c0804a08cbce300007c80ae08000c503b990801609d1ac0020081e731000a1c800a2050500014035cf8004e0681640090cb9e1c005a0807a11000e1880580310c800a845cd3800fc0808fab00144080b008002e706a420802e0800c110012cc801401b0c40004727f1400501214b400e80800067080059f02970d00500e610400b46421fc00460818f250000f0805408028f7003a388008286d680084a71bf000600800269080033702ac11027608080d70002e480ea080026b0150d080240801e49090da880120447f401f80723dc00061e522800229a6eb400c61e4218007808005cb026958803208001f302623c802871ee54005a080078d917580803c0806caf018678808c0804b130036b08028080002bb101208062a619ec001e5be9a00004,
  0x801b6b00c3c0841a2dfc84004ec4c2f000080802e190279e0805a0fce44002408092c3000704804c0801b23002a6c8020022e74001c08802a900003c80120866361000030804a0800c9527574480120318f80012022e2c00720217300268135d20000c080044303f8b880e03c8f6800240801327151d00806408000c105ce6880620801181006254801803de5c0024598f9c00180244e400102313e4000e022250010c0c75d802a0080011903fc1882760806d5d000534800c080020b4790f4800813482400300806d250021ac808a080159108f5d0803c07d8b8001e080101f19868c8088d7f8440024080429100210c8012080006103d080802c044338001c1f365000209cb090000616f75c0004046d7c00023ddac8004e081e4db0001848058080238307f29c800208041ab00bee880480859b9f0002988060080008908005ad020969019e,
  0xa53e800120808803000724802208008ad8ca2108006080064d00abb4801e0196c8000ea4a14c0024090f23700001c805208006bb510360803208bc7f1000014805a080038f406168808eda027402a608038050067208032081e58f000dac80967773b0004e020b3c0060080058f0038e4801c321a5c0042081ea6f000fa88056080366105c084800a02cb9800680800bb70712488024080030518b660800a2f08bc0384ce973c02300841c7500030480429d7f600022080346d003c2480060802fdb029a9080082de9800006080aceb0003dc80183266a4001e047638001008020ab0dd6b8806089dca8004a0800269026f44807c08000292f112c801802ebcc000208069c500047880b802188800cc080efad0001208030080159b07800080080800925001b708036471b8c003002d014012a08c87b5000030800e08012790ba26c80122161f000848939f80064,
  0x8013910011a0801a28d90c003403cf3c001e5f31d8004a38f44c0018055084005a01f970008406bd28014e1b5afc00060e7720002a080199701f77c800c19b1ec000e1a9eb800541b0ef0000c0a5b38004c08129730003c0821e0806e9f0022ac815402a8ac00f00804fbb01a37c84261becd000080221600030080220f001cc0801608002e326222480060800dab004008802c03851000060d61fc004808002dd0078dc801e0cdac80046080060702f97c80188a96cc01400b33540030080150b06d96c804e029360002208ce737000024800ec5edc000160f2724001e12f5e8002c080008b03f3808088a08ed00084080ca9d0008b882780a1d9bb000008800a12417c017c753fec01ea0801087098a1882c637444c0010ae5934006e0800137013ab08022083ca8d00048c801a,
  0x18dce0005a09f3e9500000c808c0a646c015608e978010c08002ab425df080380879a0000c08011c501740880220800923014e8c802c01d494002411c7bc0022080052f04242080243309a8003808006850089f8803c6bf17000b408005990340588106028404002008015b50028248058080040f02553c808002bcdc009004613c012601b0200054080021d078818801c03228000200806341007fc0801c080006508000b303ce8900200807b17008348804209179c00360846bb90000b880100f0a38003e0801ead001b448046019b9000780800071080015b191f4101681abe90004e08040670005ac824608004938790d882e8080071f0146288054032f10001a0810d1b0001ac802803498c004a08443b7000038804804c798001e080189b001e64801608024b50cf84082602dd480001808001610773f080120bda3c000a08004698833388026080050300bf548016,
  0x8119530016f880b6080057708006110032a500428284480078080063d053c18801808012bf0010d880060aa85400460804e2b000600802a093b3f100003c800808d7c1500001c80660800b5d811870800c8fd63800340804ce100153080380920e000400803f9100132081644b01b8065808012b90eb098805a32315400440800b2913e66480420806cc701323880161da984001808000a70193bc80120888403000048802408004093014a0800e5996140012050320000a0800139074cac801e0802e3f07b93080180803509002820809c08126ad0009d8803c08020c50e5fb0805008003cb0059b08036110d2c0010080264b00fe4c807a080013d815c30802e0aee9400502ff09c0010080061f2f1c84801e08000610800101165b29002c08047350030a0802808024f50743d0808c080008b380c788010080824900da28811c4d4ce001240800e571a1dc8806c08002dd0135c082e80603f0013e0805453000dd480020834f450000708028,
  0x80374f0009bc80460808f530004988092080a5c01f682555800c6080064900e394800c5bb3cc006e080112d005c38804e1e977c000a2db56800080808a77000968800475f510009c08005d50103f8803e0807ba90039bc800c0405d40076081a98f00043880360800c250090b4801808002ab0168cc80c008003a100783c806801fbc400d20806fd300a6a884fc07d190005a088dc9700003c80300240b4002403200401220801e3d009130801e707f2c00ae08008211f584880660891a1b00008c805485fc1c0010281c340032188800005a04018c0052027408007408004c104e640805205c544002c0800d8b0222bc80766b82d80006081dc210001ec800201af1800340b2560001a081039100041c809a0801bc500bc88813284e55c04564663f801380808f23004128800e08017cb07e814801c089ee090000cc80f00804465000c3c804e,
  0x8000e301ddd080540804b77000e68813204719401ba0802ec300f4508006180ad4000e7b20a800522ef08c001a01fdb000dc0801a170831a880180800233018e8880360800bcf05f9048050054214002e080307102fac0809617a39c00623173f0003c08029110037e88034adb230001ec43df4000808015170016848058080568d00a26c806c080119b04997480560803bcb005db081d4037f18010226ea4402a6a914e800100805afb00226880060800e95006fcc815844ba6c034606fff00002491ecc006c6e0854003a08000ef2727c0800e7498f4000a067cb00006081b5ef00030c80140801c270018748076221e500018088124d0000c0801e08005db00357c8014080080501aa1480f60859c8700007080101119f0007e0800377080043f01334501ee51881801e4322d7000c8081c92d00026080480800b2343a8f08096080b5ed0001548108,
  0x800c911b8084804801f89400300800409bad3ac804e20f030002a0a35440010047fdc00320800af10a4de8803402535000020800aed135dcc805a649d48003008099cb0002f8801208002ab336e3c802a080004f08000ad101081003c0775d80028080380b000bb880440280100066028514024608044d7006b7880e40800047052030800408cbe9100004880605f3598001824ee98006e4d677400d202b528003c16df600078080047f0800481004ed101c2080afcf000c74814408016c3001bac80660804c79000848804608001e7031e0c802a08013d50065288024080010d0800137091e310048080085f05e560803c0800d2b00b658804e0269c4003209e5015000008802e08006fd31d214803c080024107c4c48072094f5002dc0804253004f3881ca088778b00007c802808004c1004b24801e080077302bb78808c03fb800048080260f003e308034080385f000f1880b6082eaa70007c480040859a130002ac8002,
  0x80042d0a6a7c80481cf83c001241415000186ff1e0008615b53c00345dc6cc004a0800409060208804601c7c400360257a0006e2391f4034c080026900f714800c0810ed9000234808620a3e8004208000c11074048010080694900b52c803008017e9004ecc80b004407400305f3dbc001c220d1c006808e0437000034801eccf040004c2800003cc922880140803145001900808e01c8e400d408002a11eff94812608000ad045cd080ba0801cf90383bc81b4027204007208e7d003d80800dfd015780801a080026b13ced4801c080006d8df7bc801208035d5001d108032044764000a0a5ac800500802ee7004c18806c126800001808006f7002e7080120f382c00040800517463f44802614ae48002a0cbc0c005e080009dc7ae38807819dc880414144c30004403923800160802dd30098648014142a74003c,
  0x800083178ec0806608047350053ac806208002c53668b0807233db0400120800b7b22067880541f2280004208350f5000334800a08000f1086268806208002cf2db7dc802a08000170eda30807c080a82b0003788512080153700e05c819208061ff02719080540804723000548800a08205b100072c800207cd300028080010129838080140802ce900e5d88052047214001e0800f4700751880421223f40048bbd24400aa6fd7900046080009d08000b5529735000e8f7e9800104f16b8003208008f53c88cc807008087c5000444803092cbec005c0800527004c3c8258127d3c00ac5e9f1400360800d0f84a6f880ce080826f000d94802e08001af009d80809e0572fc000a29a03000360fae3c002a080038b03d170806e0ac4140120ae48140262570ab00206080450501a82480042a9b7c001a0de3c800182d6548001c1421a00002045634004c,
  0x5721e00040988c2000260804b3100f1f482500800a990016a4801a020900005208013ed00ecf480120805ae50005e8802c080065b02e3a0800c080008314fd2880120807ed30032bc808e08002bd00a99882a8af814802ec0ee560002aa41f0c0014080103f05b20480600801a03000ba480161ddc4800482b2d08001808dd0a5000018807402a7f000a0080014b093450804e02ce8c0038080bc4100059c802203bf40000808001a30590b080280e7ae00098079e70005856b0800030080ecc900036080e00800d3d007e20800610ef44007c0800bb9001a1c802001e34c00ba08001b702faf88048081c3b50003f8801c021de0001e0803c43000ec480ae08009c710ea3881020c08f4032c080098501898c81361d92800150080000d1960e0802c0800e3b00123880120815e3b001934802e080002905d2e88018080247d02b608804208e374008c18157400be,
  0x360bdc002605f428004008323590000d8805008039af03c3388030048238008a19acd40018031c64004c1ebf4c0002086d29d000118826e4e0f3c008c0d783c0042352b70000a080510b03696c80b408004ffa5224480060bf5380024080835700e2e080480804de10240f080080ee84000dc08000c1080017f057cd9015809ea63d00000881f00800469b90208805005471800301ea6e8000a08002bd080030100621d001e085381500004880d408003fd01c480815608013430020fc802e08001a504c008800c0801d7b0032a08002080114513726c805208002a56eee78800608003fb003bc480a40842a570003648072262d8002ac08000c71c36e881240437a0004a65b5a40064332bd400a20800e1d08a0c080cc080f11b0052388008b223080052089a25f000084805408150b90025ec803e08020ff0dcc30800a080050300c33c802668657000220e2e240078a1b98c00ce,
  0x80008908001eb09eff100a011db10001210d15400144f771c0060080518900624480180212cc005a080011567cde080e8080058f2bbf908030cc903001a008013f90019708010080012500fb70800654b9c4002620d30800040800a6700d9508080080031d0054b0803617dbb401ae02179800a408117d10005608142080033d6ff93c8002c11af80124255690019808002f508003ad00a1a1001a08002770065bc802e0ec07000504836d0003cc40688007e6773d4003ca89ecc00121468a00004118b48000205634400f6080006593519881360231cc00fc08012bf02276480a20800ab5cbe5c0806c080091d165618803eaca4dc004602fca0008608006c50205dc80600801b370011cc806c745a6c0052080045d007488801209fc3d500000c823c7a522c01c00661bc01220806bbf003c58804c0801f7504fc20805c55a2a8000a,
  0x81e5bf0000b4807225e6180030084cfb1000048801a08003771fb44c80b88e536c01a60806dcf0118e8818c08006c518a5b0801e3fde64000408051e3027ffc802c0840a1b0000748036080425b04a4888094080351701806080320801633000e7483722623d8014208000c501860c800608039b3007f08804e2dca14000608006230bb020801208045f500039c80ba493308002a08613c003e080521501e268801005edb8005602049400360800c7702b3c081003333c0003c090546d00001880080801ac90062a8800a080e63f0002c480741213fc0042547ca8004c0800d0300fd2080323c26d401ea080c1cd0036d8813a0803217042e9c80469dd448049808018350242e8804e0800af306dcd480240803d97000804800e0259280024080e45300059080728afdfc00180d372c000608011d1037b7080040805b2b0003a8805a081089500041480c837b0dc00fa67ce300020,
  0x805e5700045c80061fc8180032080154306e56480225132a0001ea2156c001208003a9004e00804408003471d17588004207c3000361dc6f400020803aeb023f00800a08000710387fc805a0800e3b00fac880500d577800700ddc88003cc7aac0003c080015b03bef880f86d274801a4392ab0002808033eb05244080300833edd000660801e0804adb01beac804808003a101da24801ea57b4800120897cc009008013f9006c2480200802897000b0c80580568a4004208001b10374a0808c03d828000408147a1000300800c0802cdb0016388038336e18007c0800c11064680801e02dbc4002408282130005dc80a20aef780030080115f01b9188014084975d000050806c08004d561fc18837e080933b00077c801608000c7080015d018d510026080138b0056148010082915900011480666b9dd8001808dcec5000018803c08002ab018450800e114c8c002208000df1f2bd0808a,
  0x80b70d00973081440fe79800105703a8006c081c47d00039080320817ae90005d4801c08003f5007a1c81100800c0b00772c8010038fdc0056080824f0089388060116d680030080153d00e008805e0a6adc000c080044f0169ec8126081a0cf001ed88056080011b5abecc811808024df000e7c824008001af08001f702592d00bc08033fd00b74c8004080004f0ebdc48042080e3ff0006d88156080064108006f1004c2d015c19b3e40002be6ae000540800d3f0028d880103054a8001815d698002c080611b01e3b0808e081474f0031ec802c0726440012932b5800460801c4f000d2c801208000bf018d088014080033700ffa08004080022d74d9188030081a1e30001c88002da4a5400ea08000490e2ca083e40757a8010808031030018b8825e080089f02c0bc80cc528224002a9fd120001e77bce400760361f80050207ab8001809cece900000880580804d65003318801208023f3000a5c8060,
  0x8f4bb0001c08005090274c8803c080085103a1408038080009d2986d0801008008dd6edab0806c08130190000d8801a28f25c004208041cb000520808a41f0bc006001ed2400421c96a80006080006102e2ac81c08a0fb4003e124e4002a00815e5100020081b6080024b0c781c808a080385f000e80803608275d50002b4817402677c002801ef540042080392300a39880780960780036081f8b90001448006080eea3000a5080262bac0c00520800b29510900802a0818011001c74804e0809dc3003ed0808003f2300052231f54001e0375f0000c080065b00cca8800c0803ec901ec00801408006bb4358a8805808043f100df68801208003479e39dc8012080094901abe0802c0800805015db8800c0802f5100ebd0801e05b30400400a2775b00000c80240800ec328eda480f008029e900057c80a86ef364004208001010353e8803c99234000cc08004d500eb9881ca08c2cc90000648072,
  0x93624000c0807bd3000ce480a20768f000ce0854c3d00009481fe08094010001e884ec0e7a000006047cbc001e081003f0009c8800a79ac0400600a602c00c80612ec00220801f9d0a1bb080240800fa30035e8802a1269b4002408002410455048024501e7c004e0808a190001f880060800943004b9c807810236c000e01ac5000760800137080018d01b9cd001405dcdc00400a3074004e080003508b20080260bfc5c005e080110504a028806005a43800ae0800409015b0480d808009d900cc2480200680540096048ec0006008006fd04f300822c3bc688044c0802807001990801026223000080800bcb00e0e08022021894003cb1e9f4007401f18c00220d72380008326068000c06dd900070084e96d000030804e026ab4001a08000e9012320801e1e5aa4002408a0d7700001c801c066654007a,
  0x95d4400544710c4003a08961ab000060802408820fd000138803c7675e0001e3c52d4003e080134f0c9158804e03feec002a080109100c4188064080625f014370801213461c006608003b300b7c08018080118d0088b080420804e400e008000c70800905014ced01267dab0000240c65d800e408e88dd0000108034080843b0001f8806008004c71431d8801e080187f0cdcbc801208000670d8dc88024219ae000120800e3b07f8e480b4080068300d98c800208327e50000b0856acb64ac003c085804004047436c00180930d9f00000c802a100006da7cc40804e6f2ab4002c08004d53badf4800a080026b007668804e0801505001eb4806608000e50d16d0805608018fd000c6480660800d0f033388800a0d59e40002029fc0000608010c900872c800a080137b000ea0806e1ee46400c015430c005206eee0005c08004cf1c5a8880e4080012508002e300cc21004c0800b894d51b8801e,
  0x778a0001e0800c25247b34800607283800188d5ee8008a03ec9c0004081e76f0000e4802608000715b4ec0800c0807f4300bb18801c088a10004403662800640800eed0b9460802c0c37e8001e0a3b9400240804ccd000f8c812a095370005408002870069a880e40f8e80019408026d5029b28803c05cf2000d663b4e405280804ce700381c803e0805afd00e948800408047290465608014039548001808512dd000068804815f928002808000b5123a68802c080014b33139080044952e800c28ae974002e08006ad0e07788066080107b0187a480843c5e2c00080800359058afc801e0800e8f0c12c88052084a740062ada1600022080011577616c802408027170006cc803208465c700005080ea05e2dc00fa08001cd00ba788044080017f0d172081ce2bc82c01b684ad1803720bf7ec002208026350128d0800c1788d8006e,
  0x801517135ce480740808003003104800a0800eef01d0e8801a080452b011c9c80168bc8180014080be7f000f80816803d390007e27f5bc006608003e52166c880361840c4002803daac034401f75c003008004d500b5fc808e08de6fd000078806c0803bf500eaf0807a08024d900125c81020b4fe801f80801d3f10049880480800599090208800a06d7dc003008008e1003e4c80127da3c000a401d548001c19fa40000c082b7ad00010880608210b80018080174102146881025adfa4004403794c001e04001000160b352c00020855fd90001c0801e080768b0004ac803a082a95f0000908038087d6a10000208018080019908001d30137f100280804c79000ae080b402905800320800c7300253c800c086e7c002e080867500bd6081800802875007f20834207cecc001a111b1800dc0c71700006080025f0a3ee48170136694003408022750013ec803e,
  0x5a680005208015f70f9d4480020804e80046139254007404ea7c000a080026b2f9bb0802408032cf0763f8806c29fcd00042827034000c080d2e9000744805a080224b0295e080260970ac01bc082282900028c82e2369db800640801459002df0800c4f27f8003c080003b0800425089101002a03b094004a080034701b4a8804c68ce8000549dd6e80036080079fcb72dc80ba08000b5080011b0566b9000e0829f17000bb4802a080183502579880d008014e31a2338804420d32001a89836d0007e080002f25e84c809812dc54000c17fcbc001c3733d40032199b7000e208005f300cfcc801405d914006ad4be9005cc08051e3025c28800408036e306c6308024071808007e4f395c00140233bc000401c13400020914e39000028805e11aad400140805b2b00eb34803a054f0000200817eff001840803ca854380022,
  0x94569000d208006f700c3e48012a750f8001e043ecc0044080089b001e7c802a1ee33000cc07aee8001e08003d77c7ffc80361f0b70005208033d301557c850a82eb28000c08001c900ba008008319750009a0802a6b00147c800e080059f014860800c292b880040bbfe78001408006a1a5ce20803c375ce80004083d7d100006080200801a1107e0e080344cdfe800060647dc004a08b028000c0800191080058f00d6010036432b6c001e080ece9001e3880482aa238002a10c5dc0084080034700574c821a07d568002a080220f00561c81fa08007db0025d08102080467f00358c80900806817000c4c801008216ef0004a4801e3fd4d0002a08018b904833c80a808048a1000d2c803808017c919423482883f090401020808eff000988801c08020770048f08018bac4e000060809faf003b34801408035710029ec802e077310005a081634300015c800e,
  0xe9658001e0807f870004a48008289c6c001c08001a368f484801208012af0028808048054330001808024d90159c080b408058bd0007388042080013702b05c80546b3f4c0080080177b00d454803a080006d0c7f3880200833be7000718801008028bb0150d8802008018eb003278805e081b6a1000c9c8036243270000e1f7dbc0034082ab9b00005480120a92d8005608bbac00820977ebd00001883060825d2f00024c81560800115030360824c08004ff038d48809e01afcc003c080015b852eec800c08586db00007c804e0b8a6000940406f800141dbf3000160b69f4006e08ebe8002a0800617013c9c804e0805e85000668800a1fe3fc0096080026b0d1da880440ee630005a314f44001e08018c101be20807c08004a304dc588026516a6c002808011ef0076d4801208005c902ea28803e0800b9b002abc80300bee2c000c60fd4c0090080524503101c8292,
  0x2292fc001a02c7e0002a08045ef0006bc809408034570553d4802a08003050081908084087404700004885be08002ab1e2e4480384e55ac002a01c6b8005a0809ab70003ec80880808f1500075c801402db2400280eaad4005c08035dd03eddc808ec575e800bc08000293910c0804880b370000a080006b14e0bc80ec9990c400481afd4c003408002d7007a7c80800846b170002bc8036080015b78f7a080101f11c0000e08022e10f59848010083a51d0005dc800208018b9015a00801c080017508001e70395590018080006b08000c74272a90044080127933f050805a08006d901c2a4802412a6340024557e4c000a459bb800da502f8400a203ae4001140b0b58049e080881b00113c805a08161a5000f58802a060f6400ba6da7e000540720f8005808002ab54e9b8803c01e5d0001e0800f7f1bd5fc802a0820c0900108080ba0800ed5030bc4800e044d100064,
  0x82cda1000b28803c0800e7d0026a0800c081609f00214880200802db3094238805808e4b8002a0803bd10194348008bbf51c0046020b98008021620800060bf68400c6080055d00c7f080c4080064d0a83488002029af400b40854e6300008c80340807d3f00582c8066080253d06598880bc188290000ca272280042080142100517c80ca080de77003900802a11d90c003208008f5058088805e21899400840800b6f001374801e083233b000438805c0804e35000a90801c0800083080016101fab9003c0221a000e40802fdb0011e880380818aa300056880180800dab341e28854a2078ac0134114acc00220801a7d171c48802c01dfe0003c080289700542880183d09b8001c080004703840080a808000df0905d0805008782510000d0802e097434000e0d7fd800040996f0001408003470251d8809624248c00d02a8064003c0800223031bb4800eb659e800fa,
  0xb353800c6080007f08000b3026c7d00662eb9900062087ad9d00003480400561fc003c08045f700ee7480320a58e9900001080c00803d8500061080f4070db8016a7a90cc004e9318c80034080364f00cb7080a808000590800239040f810018081bdc10007b0808007639000720801a8702a2bc807caee154003611a618035c080045d011b90801008003d7a516b0806e02afac002a080028108005b300b901001e027664004008cb8c00780800233007d1c80ba08002a500a32081040800a99016468800c08004bd0791c0801c2cf448002654772c001e08000e92f470082820804b770024f4805808411c10004a480545e0494001a08006073bc2f080ae093c2c005a035060003008001f300fa00800a080025f080027704185d00181a121c004e08006b90028e0801408049d300e3d88016080136d0040d4801a080eb3f0041c8809a609fcc01700806b5900415c8070335b8c04dc51997c000a,
  0x800e8f34c194801e03ba300074022a98000638b19c005406e4640004084481f0000fc80de036a50044608003a908008ef004655000a0608700042080a1fb0017dc804208002bd07b4f8803603927c001222fab80024281eb00078436c2000781fbdb0003c19e9a80006080026500ff84802c01e95c000606a11800ae08001f302f21c8162c2a23801ea3affec000253597000124ca8f4005808019ab004bb480323e7b78001c07c6e0001e0803857041694803e072628004013cde800421b2c04001208026530006c0807408002e700513880940801ec7002af08080080014b00d070803083cad00060029fb000dc33973800b40828b0d000ab080b0080098509169080a8080355102b4c081500801fbb02e0a080d801ed7001da408c1c0100080d2fd00012c803008009eb01716c802431b0cc0006,
  0x45868001828f40800e408995f50000508378080830b00a42081620fac3400120bb508002816078800a208000df028fa4802a058b300006080010100fa148050bece7c007c0823b3f000f84814a080296508abe880ea0838c770006e4807208b148d0000608098269810001e190ea4002e0800fbb0052f8800e08294850004e480a80800d2b001654802e021870003e080064708007cf002abd0004080079d04db14800e875f3000043a1e380024b0c6a00096022d7c00c208052b1000650821c080b327002018813e080085301d4d483fc08001a503163c80045d02c40054080685d007a04800c087afef00012c80180806b5f000624802c0800ce50455d4802e086c083000108802c0803469004fc0806a0808bd501302c80d8080116f05c274808408122c900081c800808007b50415dc8004400fd4001208008cb09e5c8803c080102b01e90080ce0800d1f0053748054080023907a18c800c08003df009884801c,
  0x53a44001e080092b04460080120390c40010029d3c002c3cc5840100096b70d00000c807a0808acd000b9084d808003a92edc40807a080215b00bf24802e080052f06ed308056019a2c003c035f24015ab0533800a4db5710009c0800029c33ae8805801dec8002a080f19300092480624507300016081d78900012c801e08518570003488098080bb1f000a8880480804ee90005088012c1b0ac000a08000610815d080060800cfb6d97c48006034818003808027a7069cf880d608025b1005874811c0800a810222ac81900ca7940156a86d080102080fc610009e4827c108ef40006080004f0800359070531003e0803ff100acfc804e0803d7b01e5c8800a027b64000c080021d0b301c80e602dee0003a089a6490000b4808624d1600030080954b00d9408006080bd41000164800c0800cc700337c80cc030f8c003a08222e90009f080620738d400e8191dcc001a,
  0x31afa00078080079f39d65080d2080187d1db05c80c608019cf0b56808086080031d009aac804e0b1c6bb00000884cc2fae40004a0800259440c84809c94541c007c080065b00653481640802d1f0024f480ae04ca4800405f2428001417f2300018080074f00c980801c08020b108833880660800fef030a2c807808002dd0f755480060800335009180800e0812bad0026bc801204de4000040ad26800e00351b800d608173a700039c808408004e102031c807e08000bf1aec0880300820e97000d08801a0801b7302063c80220803821000990801e0805ced004cd480788efb9c02f40803f7d03006c809e05f7a0002405208800340803ab7001ef08426080207703da348026080001f08006df079109000407b450001a071ffc00640800d03014514803008501400380801f0d004e0480121e7a60000606b4ec000a04d34000d20807a5f006744803824ae340046080def50052e08032,
  0x80b015000834811a62701802e4080562f00da50804808001df009be080401364a0001e821ebc008c080062f0039ec802a0c659800220804229000714801e076968001a07637c000a1d8e900012040134006808011f5001f1c8012080496d002f088004080016f4eee50800e0816763000ddc80608c885c002408030c70012ac801c0801df5002d6c80540389ac0048a3d04c003c02406c04ca0800ac1728990810ed954540036a5bc68003c0e1770001edb0c8c001e080ceed00015880b20db60c00427e95d0006608001b74fde2c80aa08007c3038450801891e2c00012080152b02b1bc800a08006f107f30880c001a5980024d4bd40002a09f882900000c800c0800d4f01032c80180a20ba900000c802a0801feb03c690806808011d100f200804c53716800303cc7f8004a08b113700002c804210459001081800007080002f330aa100a0,
  0x366a38002618c1e400ccd8b44c000a053190002c08000df031d78802a080243d00206c80040806e3b00fdec8038212f3c005a0368a800be080730d00021c803c080230b015e648030685c14000208001b101e460806c0807ced000268800a2120c4003808021970077cc80240802353002bac807208019b5002df8801c080166f04ffe0852e0e5fd4002001a6e4000a01ea500012080132d00b1b4801a08004e10ce63880300824403000178801c437c400032d07d3400720802573001b38800602ebbc000c0801a3f00091c806a080782b004f80830e09472b30000148090798b840018b13a04002e06b688004eae939c000608006c506561080360801837003f9c805a0344d000920bf3b4000c08009051b42ac801e0800ab501f0b8800a01c7dc0062080285b0020e08054075428002a04313c0466080370302f50880500d6da80046,
  0x8009a96f1a04803e08005d50026c0803c023bb800c6083493f00037c80d834c12c000a08001cf0222d880120804ab102f94c809c080043f48915c803608000a71abb90801e08028490e37848074a885e405b00819b730003b4812005d1d4000606276000aa0570ec008e08049e50078f0800e080505300037c8022bc7030001a04f33c006a08009f50236b8800208000bf4cab64802e2a3a980032080046901d05c80160804723021f4880680803cdf0033e880ae13473400400ac644007a080314509a88880280800107080014b0a1419000608686650000b4806e08000830c094080a20ba2ec024008006ad1c8dac81440801433017ac484560803635008cf8808e082ffe30001bc801833cfe4002a1097580002079e2c0006035428002a0397c400220800e5919a100801203a1f4003c0804b6501fefc805a01f05000320230ec00421b4c58002e1841340012,
  0x36511c00040800101095244805c080653f0003d4808e080ea5f001368806e08001c10622f48088247af40020ac7b3c0046080018dac71f0804851cc6003980814aef00383080240842f8006a01c08c03aa08001372858808052a7118c00360702f00024080006b080035f0ecb99002c0407b0005a0fa23400161594b0001231c38c002c0811cf500023c801201c750000c08037a30204e8804208002bd00b5b48066080040701bd28803077c9a800900800cb319a15880580801fd30072d880660bd6fc006c26997c015e080229f004fd880700205c8029c2b1240018008015110041c0828e0805fe70076648004080b0fb003c5480120c8d48000e0800b9376d2b4807e084406f0000a0800408180a9000e58801808048ef000408800c2f02b0006808005fb6902c0803a09965cb00002481400362840010081056700132c800c0862c7500003c802c0809da50001fc8040,
  0x80025706b4a0800608000fb06b14480040805b2b000c2480380807ebb00f4e48012080002f0602f884740815c8b0001d082e20801369000d84801201bf8800400822e7d0009788026bfac5c000a8a36a80120617568000e08029c3002234806a8bba980014080141b00c4f0800c080035f01394880589507780066080ce2f006e648012102c4800020800175080033b011b8500640803c110046148036ac76400036c446c4000c080236b0336e480143e22a40022080587b00141080720803feb038184803c0806c9701dbbc80667f97e8002a08005db01fb84801a080026508004bd010de100540800bf500c54880060ac14400b80b7dd40020080040700529c8154240c9c007e08016e50d315882760d5ad400e40d2aa400f621a5a804740800ef900441080060801d950037148002071900000c08111bf0002c88012080af2b003ae4804c080010d03c414805608033a3052e8080066da0740018,
  0x4eb690007896bfc0005208000e9020f1c808c912c7400360801ab901c0a880720bd6bc001e080163901d398802408013d9001a308046080007f080008306728500b017d824001608064670015a880262c61040066051280001e0800aab055b148064c1e7a400fc08005991fa7cc800e07fee800e837a4d800720acd1c001a048f80059806bd300048080f9fd0006c0802c0b3098003408000c508002930af50100aa081357d001694807c08001992476a4802408001910113dc800201e8a8004e08c54e90000148036080a60d002560809409c168001451d7b00046488e14001a08052c300059080a2084ba3f0001f4802a680618003a15cda4008402052c00020281a800ae0d42b400660805b3d01b2b08016082c99f00023480260801d7b000b18808ad90dd4005ea66c68002a08034f1000594800e0801d3900c898800602791c0036,
  0x800823009a2c8066280000308000a3be1e0100305bbd200006080016101905c801416a05c0082387348001808015b5008d48803c0800d8b00ccc08092080059f2a6f148058080110b021054821e08002f90129b0837001f53000960813b61000c24801208007090919808084080095f92f41880129253140014081afc500028c805a0f45e80060082016d00017880401f9a88007a0800e9b588cf4803a0800fa705949080b0100004381223080400e13f0001430d3a8005808004b111cda88050080009d02208880940801bf7000b1080020800e8f001a2c803c080035b2fce0c80dc199bb4005c08001b10139cc80a60804e1d033ca881265584ec00fc08000ad0800281019ddd000e02718800720c979c006c0ec20c0166080008b08a7b0827c089e9ed00001880a405a01000064da59c004e08005fb11f998801213996c00e80b703c00620ecbd0000a0801159000ec480180802173030c24800e,
  0x812ef50039ec837008001c1074b148036080273700067880e04104f8000a080142119449c805c0809bcb000d1c81a2c6e208003808008ef00afe8806a0286d4006e0a9e0bd000008800408000a312b550801a0803eb900485c803025f34c00240e85140084080094d02885c804e36b09000280735c0006616ec8400c208047dd0117508010080017b1dc3108026080107b1d8dd480040800ed500f3cc801275c588005c0204a0001e25e53c00a0147624002a7eefd0013a0f130404c8152fec0046080a7b10027c080bc0800373004bc8801608000c506189c805002be4c006408050a100051c802010e82c000408029ab0befbc8072080152911f568800c080e219000210809c08000e98158f880440896b0000a2f9cc4000c0834be50000b4802a031b3000380415c0000a0800a81006954800e0800f3124fbf0800a0939e0100000c808008267310000dc8058,
  0x9cb88c002604dfc000100803f37001b6080c20801381000e8c80220801f97000a38803c08031a90349208012080062b498d7480020a7b28002408200e10000b0807208280850005fc80069b0a80004802aad0015608085ff00050c820a0816ba90000b0802e080f269004e0c8008025a540042080025901b2c0801e03778c002408a2ba10000648076087570001a0d80ec02d016930400ba08001a301a1f880a0034ff8003608005d502ff64804a08909af000038808e0dd5a4003608000951f8fc0c03c09e5f2100001880aa033394005408137b90022dc8022109ff80006a37e2c005c27cdc400e485e19400b41eedc4007c0801c13081654801a026c48000a080692900050480668d5dd8008c080060d0032f08130080c895007b90804a080160f01fdbc80040800de744c784801e0b92c80074b80a90002808007d32cdd80802a08011e704e264802c,
  0x3d6f40010080023b00803480080806e4500a27c8046c3c2400018059cd0002408033eb000738803c082b69f000270800608000df0117fc80724217a000480803d33002df080fc083d6630000a880c008c5e25000048818008033cb0007c8803208017cb010c6c80060801ac901d4f8801808034f1004b58802217ef5c005601f62800420823e5700097c803a031a7000240f5bc8026608159c10004048262026268004e0806f85003444800e3f34c0004e080045500ea04800c13291c00940816c6300051c801ea486c800620801d09003ee4800a1783b000140d05e8006638e8ec005a0800665da115880fcd1a0d00036080560b0019c4802205ad8000800800035080013d068381004e019d74002e3662280012080396b005364803c4893b400e60246200082081048d0001bc80380801d95028b4c802e080031d16191080f00809cbf0041108234080a9fd00139882be,
  0x2882c0004db1d4c000e080078d0026f080760803e2300b70c802a1ca8b000b60806fe90054ac815a080567101563080a402bb080148b7f6480080080316d0457188054065e3000f4080db11000318800e0807bb3007ba4802e250e30004a0800b5705e684807e1f4f80009608043a500ae3483520801a23083bb0803c080148d001de8802c080006108000b50258e100840db6080004096330002a080c8270001a4803c121d1c0014080166d009754805e080131909336080600800ad9049f20811008063770013c08034083bf9500058880125b0e84001202a3f0003c08004070047b8800c080038b02d600819a43580c0156252aa0004005fd60002a09b7e4001408068c500844480280800959ab42e48026a606b80034429d20003296170c001c039ce400660800d870a4ad8801e0809bb700828c823003acdc04080ae994002411a0ac0024,
  0x14e38401e4d48a1c00b608000fb218768802e0805d0b008d5480140800b47020fe4802808041e7001f2c801e0800a9703748880020800b2335f22480340208bc00e605c45000040800641004608827008006d30067f880380802ff5004fb8808e0804e1900a4c481225d3f680036081cf9900016c8154080094f00cf8480f008008c30025d480780801727000f6c8050,
]

theorem S0 : RSFrame.seg 52065212000000 52065212997146 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500145440010111150015414111410004541451105541110410414004115455445510415554555550515451555555555555555115555555515555551555554555555155451555415555455555555555555554555555555455554455551555555551555555515555515555555555555555555551555555555555515551551555555555555455455555555515555555555555555554555551555555555555555555551555555551555515555555555555454555555555555555555554415554555555555555555455555555555555555455555555555555555555555555555555555551555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065211991808 0x0 D0 8056 = true := by decide +kernel

theorem F : RSFrame.finOK 52065212000000 52065213000000 52065212997146 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500145440010111150015414111410004541451105541110410414004115455445510415554555550515451555555555555555115555555515555551555554555555155451555415555455555555555555554555555555455554455551555555551555555515555515555555555555555555551555555555555515551551555555555555455455555555515555555555555555554555551555555555555555555551555555551555515555555555555454555555555555555555554415554555555555555555455555555555555555455555555555555555555555555555555555551555555515555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065212 * 1000000 ≤ n → n < 52065213 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065212000000 52065211991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065212 <= b) (hhi : b < 52065213) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065212 52065213 RSData.cov b hb hlo hhi
