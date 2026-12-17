-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065439
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:58.2545+00:00
-- url     : https://prove2.me/submissions/d90a2ffa-b33e-499b-8c7a-cf331157500f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065439. Every even n in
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
  0x801ddb00377881362c298c012202253801ba08013ff3c4e54832cd70644001c1583f40002080bb9d000170804e08ca81d00001c801e32c5d800120a6e14002a08006490515c080340820fbd000e288054094290001a080756b00055c80180801acf140b0c80640ca884003608028f7000588800606f9cc00480800043058d04800214f4e800a0020d1800120805bb100038480ea08000b308005110273c1017c080010d07ffb8816e2805dc04a408008e103e794805a091d90006632099c000a08007cd0103b0805c30b798002e037e6c00020802b55023cf880300800c890037a8801031750800900808eeb008ce8803612bc4c00120800757019c08801408003710cd1e080040803341001398801e01b894004e08003296d314080149a6aa8000a080092b07a3f4801e084bd19000378800808024b5016aa8801c08012d10207008084062e08000e08e7cc1632,
  0x80c577000188802e0639fc00d22e0338005a080caed0047f4802a08003350206a0803e0800805b41cf4810e080179b003bf881140800acf26ec608426080092302ec04801c080050903e09480500803f5f00080c801608001337eb370804e080083f122244800224a550000c0801cb702f708806a08001510115bc803608001070cd6f8801808189cb0000a880960800751173064804207288800420bc0ac00200801d89146074800a0800199080028d00fa21005c052f8800128e378c001c1a16fc0054080079f028d4c804208010f10187e08030047700001808001f70f0750808402d498001802c6b8004a081276d0001fc80e2080637f000840800e034e34007608008690cfdc8801e081c91f001554802c02548400b808548950002048060b3f61c00120827ef50006f0801a087eaaf000044801e08005d142aa20803c2df148000401f560000602ecec00c201b370007602f6ac024e,
  0x80033701b4ec80660325e000380800043080044f0617b1000a08010850013ec801408007b5027fc4803608005fb462338801203464c004e080260f024b08805408027370014e080644673b800180801a2300cdf880380800bcb07a938806a55bfcc001ec10bd80008d40a9800041d5e3000445e2338001602154c002a08088a5000e5880180800e57003f788024879a50006033e73000547567680044045be001480809bb7005910816207eb64026c0bc264500000482e8066ac400ac08074b700029480202f7364000c080089b00d23480460803c6b01624880300809f4300f4088048230fe8006e0809c230028e480580806be100ce64801e080063d02a270804808004437d9520806e08004fd01a35480360805761003ec880220cd914006208431c9000410814a053e94005222af2800085d095801fc080062300b5b080200802d0700c2b0801c081589f0008888038,
  0x175fd400b408000670b18dc80021830200052089197500008480120800a63004e18800c0801a2d08604080140805b01028da8801873fdc8002e05ab1c0186080081500eb80803c0e8db800320801615028f0c80ae0801159003dd880f6036a0400f408000c508000e33b1ead01c80d725c0026080064142a5c88006213614000408129e5002b1480200793dc001e080233301cd48809c080e95f000af081e0080183b0811f0818a19d7cc004208016f90322f8800203bb1c0060080015b08003d7011f25003c0802f4b0a8d648090851ee400a010cadc001e0803145001b608014113f480030080092f013f88800a0fbb44002a0803e2f00beb0805c08000fb08006a1012179013c7ad780007a2928bc002e080854f001b908014493408000406b400005008023030113e080d0080015101eb40806c080130d01366882a279702405e61f11180012080f137006144801402614c0070,
  0x8028210019f083700681f0021256953c00e4a1f45c0004373c44002a08063d9004a5880120801727000d74805a0800f5b0045f0803c3e6808018e080068501f504800403f72c005a08c8e0005ac0f41400320804c01000598801c1e0270003c944f280038a25ae8000cd49f90000a0800047048a448012080201b009798800e08104f90003648006077450004608052c300876c80180810b6100309c8080080044303e92c80160800c070225a88056080d2f10085c48160080507103078c809e090012300002081d2348264002608002ab08003f50076f1006a0bda2c026c08072250008148024167aa401d40856c210001c4807e0a136a70000088010308d480014080040703913080040804135002d18803c183ff000188be42000020bbcb3100000481480802c0f000f24807e08008db1ab950800e083a88900005c808408092a10019c4805e47f9100228080002506d920814a,
  0x212340002471e90000c0801231000da8800c080f425001e408030080023b089ce0800c08000a301e338808208001370494c480264c75180028080064900f8588024180004313a3a0801a01e69400760801b23009b4080080dc19000b4092b13b000028801c01e7b0001a17a86c001c737bbc006208000c1051c2080a008060bf0023a0803c6e0d4800180809793003258805003a3480028033b8800ec0803daf017e308142087f7cf000084836c09e0cbf00000c80380910d1f000044820207da60038a0807eeb00048c803208012cd035578801c08237d1000390801a71d9f4000a5b49b8000208007c3076a84802a0811b55003190800c080065b0068c8800a0c3edc000612892800c84d7da8002a0c16b7f00000480a2a9c3f0001c082bd29000738801a0c3a6d500000480547f2214001c08010e70102fc8158075554004e33f90800660800ae706cc74816e,
  0xd7c6e80294080076dc58c8080cc080d1ff0008b8801408015f702d740801c0800af1006948803208947570000a4801e121f78008808016190197b88054085daab000030803c0805171026ec88096080008908005ab04f495011408002f53e86d4802008008a502d8d4809054abd40012082993500016080161150d4000e057428004c0800061095d00801e0a17b4001a0801f0d009830800c2d61e800660242cc00360801727019ac080be0a9c1400140632d400364243f00060080753d002fb0808404e3b8021c04597000900801c13005bd08360080004308000833658f1000a08006d913aa54807802724c002a080107b0307c8806e0800a933e4dc4805408001510207148024080510b013f4c803a08024c5014fb88098129a5800040800017080020ba2df81000e083cb3300047c807075bbec0072505fe0003622a58c00fc09cfcc019403e5cc024a080574d006180804a093524007c,
  0x347f88015e0800eb900184c82f80800e0909a59c80f80814ac100013c803c080a9850011cc80280800aab00f90c8002551680009408418f100013880720800dab0038348002080251309ca7080600801ea1101cb0819c08002a500df08800609dc7c700000c802c07336400461a6ec800c8082853d0004a881860436c4001013c1ac000c08015cd0cf06c80501a56e40022080173301a19080543d3a580050080036d03053880060801f9d0014fc801c08021850bb674807a0d063000fa5ead2400360e2dd0003e080029338eba4802a080a561000160801608006650237b4829c0789d4024403f81c006016d13c002a4aaf60021e096b44004203eb6000360806f9d0068e4800c08011c305cd94800608005a72372b08016080314b0018e48006022d880002078dac0016023658006008d348008c08013910072d08070080006d08001cd0834f1019408023f90037a881f0,
  0x6963a800260804be5003b2c801e2e8c70002a1d88ec003603db70002e080074500c5f4800e0800859012158800c0800f6b00c8008036c82c7c00a80803139000e5480dc080012508001eb02040d0026021ac0031608000833e9acc8002080017b2fe870800a089f8f9000024803c03ddf4000c0803cdf061d94807208005d55f4048800207513400720802615003820805e08003295040e4804a223ed000a608011050e526c82c008003a10130dc83180817d4d0001dc804c38f9dc00620815589002438800631c90c00280802b8d0c63b48006080194901a310806e08001b70800251017c15002a0806b4100436080283631b0002064f970003c461a2800ae97c6e40060081ff990000d4802e08037a902346080840801025001c088012888f24003c08000e9013fec807208004c1c76b48807423bbd00028080116f0583e0800c091bd87000018816a08c42bf00001c80460800119010f0880181699980048,
  0x8020b900127880cc069bd0009c061368002a08005d53a931481f808012fd0026048056080028700a348806c1c3250006403442800722b4244005008001c104138c803a080804b005190816a0802ea500108481c20801a2f00bf3881000743b800ea094a85100000c80de08002cf037158830808005ad005578803625af9c004c021444006c0fcdec000c53111400140be5dc006c080385700073c801803517c001003fe34002a0f6540008c0c9ec80022044e5c010408028df001214803a08021b5001938822808012d1007c6880cc080bc23000300805c121a38002a0800b65374b6c800a025f20005018fa4000700cb0a000cc080681100d7e8800e35399c000c08002f91030cc801e0808ab3002258801230638c007e046ef8005a127bec0018080041b01078c806004e824000a08007db001f80810806c8d003cc,
  0x80008308000e50f4b71005e0807b77000984801ac95200005a0800329056f8c82a00800a9782cbd4812006dc6c00460800d3f24174080547398d8000c080114503dc80800e08190bb0000ec802408082df00025c81e6080001f08000490d70f100c00800101080015b00f8b1000a08003df1721c4807860f7a4000c02639400245b99ec0054022194018c102ad400bc30268c006ab095e000e41587d800022c64bc003c0800e5700638c802226ac48000c871a40005a08026290326048002317a88002a0800bdd189934809c0800c9d004664809008011fb00464c81660801c4b00567084583aa32002e00800595008520806e47534c00040801093193fec80080800b2d06ab74802809b2e7300000c8024ae1d4c002a12084000c80801f97002e90803008025bd06b2f0804808002390d64c080840843877000298800608001010393ec8018080471700278c80521201f80014319c700004,
  0x1fb90006208004cf007f94801e950fb0001c0808bd5001008814c08003a906c02080ea099a540012876de8002ecb9574000c01c05c000c0814fef00039c804811ea4c00800811d0d0003ec8016080038b0143a08014081092b0014f8807c10000c5059a0082ae01c67c0060030a3400dc10000611cc88483a26754f80012186d7400a407ffb400663dd630001c07a688007808000c50140e880300800bdd19f938800c080353300f750801a0800a21004804806a1832e8002c08000bf13e3508040824910000608004b106063c802408005cb347dfc80080800295008324801c080ae13005d848026252c080024080f93700340080540803f67000ad880721d03cc001202585000dc2ed62800bc7f02a002ca12b824020e080025f00921080ba0807cf7000b648006028050003c080e4f50018d88020080a397000d18800a0800107080015d01905d001a,
  0x806c8f00704c80280800089080009701b75d0014022d240094080003b5358548030080630500410480c8080041b061424828c08000a3080030501a965002cb2ed34006a01cb60000299718c00280801b2500c72c8026211880001c0801253050d18801e0800095046a34804a08621fd000068818c2817a000607bbde000b202933401a6080092b026a50806a2523e400184e794400740614a4017e06a45801403fabe80028082982d000d688030080038f011f58804e08021c1010164801e0802e0d04e00080560800337bdf784803608086b3000c388066133e04001c07d73c00603ce43c0068a539c404920802e1f004750803608013bb0157dc8012079ea0001c080391d02c748801813306800029d1b0c001210000c1015eb080c4080a82b000228800cc13770003608086ef004dc4800e0800c07001d18814e0800cbb590454805c081113500061c80a603b088000c,
  0x802a2f0006708018080161b0069e0802e01f8e400aa080326300071080185cf84003d0080a1870013e080aa0801b2f00086c805e2a86d00168080040f0066c080323abbe4001c2d26340012080001708002ab606c010050208060009c17cd08004e03710c0010127efc0036080135701830080060800aa901da3c800c145c44005034ff94002a08001b111daa8800a03462c007e630738001408016cf01c9f08036086774002403b6a401680e90ec0060d1e5f4060c2b7a5c00b2080f30b004dd080200802e8500bab080280800773b2aee080060801e13003864806649e46800540802bfd004c20801403d258004e91428400120804a1d018128801c0802dc70081c0802a08067bd00e4fc8018082666b0008dc80260595d00010080e1610048908128080416b000380801c080135d058f688006c865bc000608f9b7500003080680b47600036,
  0x5bb19c002e0812dcf00054080180d4a900048080138b002880800608004450174e4807a080199703de80804c080bce100022880420805c4b00072c80080810f510002d4811408004070800557007b6500c0021c8c01062ee060009e062cb40046080115f060888800e24976400280800af10048848026080394d000520800aa69d7c000850d64c000cc930f4001e080a913000658801c746850003008010852558108042080023b32f6c48116037ba0007608051970031ec804e0800685ccc73880200800aa9061058800c3edf8003ae03e45c02ee6c5e8800c405a3c0002cda249800180802eeb00180880e808000ad792228805a0800e271a886c803641ad3800320800fd10038d480109444cc000c6d569c002a083bf3b00004880600ae588009e0bbe45f000004802e0801307368a00801808911110000908024080002f0cf168806c08109e70001b0803c08009e35531288074,
  0x80100f0026bc809a090e60b000048800c0800209080020b05f7f1403608a18ed000054809808000650237bc80582a750c01d00208cc0156083899f00033885b81226c800d80801b91040918800a081ea430002c4801202c460009e08b48400040ce0c4004e22d700001208018f50308f4800808000d3030e8c801008008690121a4802408026ad0ec964803e0800c5f005638801208128150000dc800a080185513af1080541c5258001408018a701b020805e0526bc0006424338013e082c09b00087c80a802b50c004e08000e3080010103d8f1001e09da1f100000c801e080078b0c2b38801e0a091400420807c9300157880140800e271bfc508010031470003c0800ad99d5198803209a0a1f000014812c0802519007b5c80ca0801f9701a8088012062a0c00b40801e71000744800c08010bb15951c805608096d10001e8800a02c85c013808001f7012da48050b4d69c04384ef41c010e0983780066,
  0x1ed4c0078080164f1d5064802e080006d080059302cdd9005a080f69b000b34801a08000291163908004080c5db00019880380804d1b020a58800c081ab9d000880804e1861cc0018080016f1cb374802e0deaf8003211e8ec000cc1aef4001e3a6d2000481658900040188070004808006411fd100804a18e80c000a09a2a80230029e4802ca0801d4b00172484ce080002509fc8880102030b8006e05d514004c084516100021c8012080395b006c9080180801af30011a0800c478488006c080002b08002810a32910030ccebb000540b974800123b501400080a06f400160800e8f0437b8800606b94c0014080b3a50022b480221be1f0000250234c004001b0b40006080013700d6808006080280d0cbe44805c847834006a080125f11a708801a08075d1009a7c800a08446ef00006080740800f43021958800442f69000062b89b40044,
  0x809887000420803c91a3580018080017f1f1a18801a080acf1000fa4805208003730749a0800811af70002808006df0aa040800c080033700c558800808008bd2e469880221f4f340012080f2f90002d0802608008271cc634800a418fb0006008009895fd9f0805a08016e502c76c8044119a5c0034060e04000e0a4d087000010802204578c006c0803d9702367c800ecb4748005808005bf00850880320f8d8c0034cde00c00180800761088df4805001f7ec001008005c9005c34806e080258d021cb08054054398009a154854002a080010f032d608140095fe002ec0800ac1464ec880ce06f364055c080007f02268c811601eff8001039c708001e080a6f100a854803008003b300b91c80080864e4f00008c800c080abfd001d4480100800e1d044c34800e07d31800343e5ec00018080346d0047d080060800151080033d0155dd006e2c8df8006c0800f0d0022308006,
  0x3828c001451887c00220b6bf80006080019108001c900cbf5000e08003cb229ae0802a02617400040800509039084801808007db42699c809008005d13bbcec808408000c14a67b4801a081bda30011f880c60749a4011402644c06a20800727265d808156180c14000408000df01f35c800c08026cb06569480540800641002eec8026080580d0010c0806609269fd00001c800a5b9560001e0826c29000edc801a08005d10a57d0804008029e90090f0804e5c6094000808005cb0f4ed480660a7408000a08001bb05f7b4800c6a91ac003008024cd00561c8012080092f75cdf880480802d4901b6a8803c22d4c00008080006d0800377040f11005e082379b00009c8006080004916fd28801e0801acf0014dc8068080b1bf008024800a080024103f0d8800e0236fc001608001850800209009d810080139580001008000e302a66080680800fa303221080480800a4900320084740e3468000a08010912b1934853c03203c0076,
  0x23b00400160d050000120290f40086230d1000460830deb0001d4804a4f4810005202a15c004e080067f02505081be4f0d1402160a1e26d00000884480586c8015e11decc00183cb7c400160803d1b00df20806608000659a8a74808a08000594194c080080a59c6d000010802205b0bc005c0800d2d079684803c044924000a051288001808023d504ddd8801408016971664f0802a0800dff09859480040f510c0044cd489c007608000ef043f8080d20805ddd0012fc804e0ebec0000c08007cd007788808a0851863000204802008000d3080028701ecbd0028080089f0c510c802c57e60c000608000e3080016f084da100a808131e30002f0807e099c940222529c700118080f21b0001e0852a080f26900034c8078080207d07f844804c08bc1f70000248084080af6d001284802a2ae1d800b408043bd002dc08020cdc480000408004cd0069d88002143ee40040,
  0x8011a13d538880be08010c106ec94831a080018501b84880363b1d4c009c87311c0040080136d00251480420bb230000e08010bb4954b480465a6c1800200653d800b80801e13104f8881b2088392900013c800408e1d7b000024800c080747b00842480a8080044900f09c8024080131901a37c8002080e6cb000118803a056ebc00560801541093748806a027f24012e08b1680028080eb01003b5880b40801607009870801a67adec0042080d45900041880304f5058002a811c9c015a0e8170001e5b12ec0002080a5df000490841808001cf08003130241810050080091d0044208136081930f0000b4830008018850026dc80020343f0000408005d500ba7880360800e570a29b480380804bdf03220c80120826f0b000e988006086441b00002c801008079f700a5fc802c08001b706875c80fc0800aab021aac80ae08001cd10f970805e080205105187c800e173be8005808000a71b0cd880320e7284003c,
  0x361b400040801df5139f2c80720800c07062100803c08040210575888020d73548007c04f410002c08011d11475188042080089f00d144807608000fb732408801a06d42400820800805010470803e322594002a080016100a18080a030dd40018c14878801b201b4ac001608091510001f8800e08315f7000214807e0805d0b002680805e1f92fc0066a46f28003c08004632ed8808596080028d080034701974500044d288400320802fe7000638806c280f70001208003cb06d984801c539d840018043d1c00561a20280004084970900003081e8080ae4d005f00812408008ef02c9b88002141ee40018091a88900001c802e857868015808001194e97a8807e080944b00045480100828b0b0001a48080088f00900010c81ae080069d42fc00803c0804a3901b678809c0801ac90078308014573c38006403d6e0000e08363d1000044808e08004256cdba8818850f1f80198,
  0x800a4901aac88010080051b0a7e6885125739d4005208009f5002a308050723df0001629be0c0006080051100d8d8802406d050001e0805f5d02267480960a846800c6081de55000ccc80566db790000a3d5c6c000208083b90042b880340800515080e508020100020900d270802e348294003e08204a100021880d235386c0012080017533fa9080460814ee50001a4803608086390011e88074080cd9f0037f0801c0805fb3000468804808001c1058bd88030080014b296ce880060800c950045b480180801247003c54805aca1b0800141bd490000a0809af300048c80200802a5f04d74c80b208047a50036a88024080010f04b390802c28aba80192345a1c02c4266d2c041e09bd900048516f60002c0802a83000968803402e4a0004808033250024308048080006708000c748840100380804e5f000af0800409a938003208029ed04ed4c802e080577d005b68801208faa15000024805c,
  0x803aa500f6b0804c15d06800500802f6f06e6d8801e08212cf000074802403bc84002e0800595006c4880200800b2d0017f8805229d294003c02289c0012231e5800c808002ab010aa8802a08032a70009bc80d6a33cf8001e034fec000c080178d00344480d208002bd045c90802a46ed8c00020800b51004e58803c15a5a0000608006df3b16f48016080d7b1000fa8805c080076d026710805a08092150016048292048c180074023150000a080055700914480420805d130002b88060416568015c08001b70b7d2082c00800ffb0b672080b2080138106093c802c080576100f32c804e0801475003da88006083d7710001fc80361623b000100800e8f0feaf080240816a590002e880601c180800d40800b9b2028408066080b7c10009d4800a0800b6f001620801e0802813002ba4803008009070054cc8008082e42100008c802201a2500030080720701bab0809808032750047208180193e200204,
  0x8014b7030270800c0694380036080308503ae2480c60869cdd000060808c0f14d8001e0800ec300794c8046080006d408480805a0945d2100000c80124e33d80012080800f00231c802008024f7000eec8064586a4c00b60825dcf0000b080a00800a810063908012092a54006c08012b50011048014b4a7fc00340801b4f05fab4801e08066610002588086359b54001c08211f700008480960c1e780092b5abc4004c080152900ad7c82f432d69c027808482b10002ec800a238cb0002602ef7c003c080016f01a2ac800a13fd58002a05d36c00560800c250de5188054080317f008b9080a007899000e6081068d000404801e0805c0f000d58804210102400960ed90800e8080009788015880c208001f328a464807284334000220360b40024833db4000c6692ac00480b858400264ecdc006940814def0004988036378dbc000e,
  0x1b5754002a51b98800380800a1f4e17188012080b9b70052cc8018084f89500031c800a080038b16b5a08024081c1870000a880200330b800c6b6a334007e08202ff00013080a02356b003800800043080064d037ff1003c0807219015158800c03ad80000a1673640006047e20000e080067f19ceec801e06b6d8003a174c2400c00838d7300041480080f3dcc004610b288000219e3a400128a115000480847cef0000408030ad4260003a0800f4d03e19c809c0802c0f00b22c80060846831000078800c080b80f0026d080141c2b7800ac15777000fed90ba4018c076aec05a0030734019e0801093015c80803636d43c004c0802db5000534800e031960001008008f90276c0802c2d39880030080058100cf08803c08026d5086bf08028080011b12f840801e0800101016cec80180800c07002d54801208005fb00315080320af844002e,
  0x21d04003a0816cbb00021080321402f4009c0803ebf011e3c801c021d140302150268041208007c903d43480068097d8001408609d900028080b229d65400ec0801b05001f1c810066d17c001e02ccb8008acf108c008641fa38002404be20002a05b84c00300800869031784801e0a33c6b0000108036054d54002a080bdcd0001308006081c4bf000ba480ac7e6744003ed59130000401c1e8000c956cd0003008005db233fd080240ff678003608005e7014b4480600862b31000024801208003ad0387a8802a0801fb501aae484aa872d30003808001d3121ee080360804be900483480c4a1dd2c008001b76c01a208019ed0c8d4882eeb3de7c00a4080634f000724801c080e3c5003ec48008080032b11bdcc8012080099b002de88084076d9000040808357000738808c0800d3d197ab0805a3776540024080020b079fcc8034,
  0x801a4d01f5e48042183cd8002601d39c009a0809e1700040881886ef5e8048c08082850044f081380839f310000a080b8080735b012330807eb4da340030080030100cce4801e2cc088000602beb4006c191904001e1ebf8800a2d489bc005407f3a40006080031d17064080360a0b84002a4ffb000012080025705cd248002080015108001eb020009004e080013d02cb6c8018188ac400a20801cf3038f9880e2043d64002a0805afd00afb0809e01bea4014a08009a340042081480825300308080016107f6408004110f2800c2d27b640088080c6a100063c807a8e445000340260280032080cb59000364807608011ef309a08806c08000e50a84e081221985cc001e080041900d2e08042080269b01380480105ee9e400144b319c00dc08009c70032dc802a763c38009e69c1840016021960004888bb100056,
  0x89d5000580800841016200800c19b978002a08053630068048014080015b0165048376080373f001080827c197d48006c079bf0002401a6b8000608002ab15edcc803002a6cc000880fe6c000c0806c91000994801e09cf04f000008802a0802d1d07cab4805a198850000a07e834002c0484c4007e473458009008392b70001588006adc7d400061873100052080040f0920ac80020800347080055100dcd9006408248ff000d80859a6a346403f20800223222ea880280e3568001a08094b5000cdc8018080061107afcc803601aed80052080052f018a448024a25814002a08008530082688026113834002a0802975001b988042277574002a29ae500018148d2000120800dcd2188e4801c0879f030000b4803608006c50cb268804408015f7005a10802408036050021b88034100016752bde080180350d0004a01ba84000c06a66c0004,
  0x8c1ca9000048804208001af080024b0437c5001e2b2168008a3d7f6400489571bc00a40811940010a4e14c0002080037702b148800608013690072ac8006840370001008005cb120570803c22756800080813b6b00041880ac0791d0001808008db02e380809c080006b02bae8807a081589f00088c80ac0845ea10000548108080eed500072c806e0763700078080524b00052082aa08008bd00e0c48366080002f16ad00800208004a900cf64801e0800e1d028e4080340d6b180042081278b000294803c080003b04cbe4804a41cd880024080006708002dd16e681001c0808a49010b18802ccd517000960809a2500217c80a601edc8000228cabc003a2b3b0000b4080bfcf0052c8809c0805a670002a0800e08028df016a24803c2b6964005e08000f10353d0809c01f5a8002a064b5400aa0800b510203f080fa08001190e25cc8120045ef4016408016d9000ddc8024080006110d5c4801e,
  0x8037ab00229080100800119085410806605ef7400140800d691b3f1480280829c290002948020155dbc00060805db901bb6080340800cb301a92880f222cfdc003404442400c2080010f018988808287c57c007ab5bdf001840b5758011408000430f5e80806202f2ac004e019fa000544124d801542335b002fc123fc8017401c1b00016080020b01731c8014081ead300019c806608017f301129080124c58fc001208028bb0012e880cc08001eb0557b0800409228c100001880245f35e00038080a6f100901080720800a5707d164802eade530001e0c3294000208013370022f08006053d4c008e08002bd00ade880f8080020b00a01880780801d7b010358804008018e5008208800c01e3300056284a4c002a08019ed062b70808a08005ad1b7f4c80b204f608059c080011b178f60800a08019db0469a48006080076107a9408026b08fcc002e,
  0x70916402ea0807db7000b18800a0801c4f00b5a4800805b40c002e4a6d78001a080008b0c34c4802a08771000be7789d40012080a4ed003b108156047de4003ebe4798004e02c374014808000d308e404802c080022303a54c80900800a3d001eec800a32a630003e788bc402746ba69c027601e120007a0800137026ee4803a062ec800380803e87001598803c0806971008dd0806c08010f10024c8802e04062c003c78423c00060800bcf003eb881040801ad510def0802e02bfd40048080232f02867480ec022d0c0196080102b0031e080ba08008330431ac801404912400160c72a8000208118cf0002fc80300795c4001008002d7024bac804a081ec910000808070084273f00006080380846f25000050801808001f30a4f0081bca56008049c080002f08000351c19d1007a08000e34a0344801e080094d03c8208016080118307e5648006080072701b1f8802c,
  0x888778002e080018d00a17c81020859e9700004880c20bcecc01ae079ed8006c0802f5100159080140918e8002a0804e4f000614800c062f74000a028d88005a1c47e4002c08055670098cc801e021680001008376000149868a8000a0800f4d00b97c801a08131ed000190807211463400240805ced0002bc85c808002815f46b48048081209b00018c800673cfc80002080109d00530c8018040f940024a64b04012c08014b1009f7480d6895338004a08009ef12d204802208021f10501c0806e01b05c001e08088ed00df8880a808ab2bd0000c8801c080d27f000120806008000350800269130fe1004408518c5000178802408000a7077ff0800408001cd38ba888006532fec0032080017b00cef8807203a01c001c024b94001201a148002c2fb300001c080346300052880980673e8003c308b6000e80809ab70003f0828a08063170009948118,
  0x800b57013b3080144a37c800b23a7394006608003b300ebf8808a080016f01620c80d20803cbf000540808a080016100d7dc800218efc8002a08a8ebf00001c805471539c00525c54b8008c0806caf00f190802808003f501fc20801203dca4007e08002b309cd80808a033ad4007e080389900c4b0801a08000c708000f10a530540580801c2b023e8c806c2e935c000e0818805000518801c5e44600030211b00003208005f30042048054080038f014f4480880800a67005fdc800c055e6c0050080025903124c81c205754801ec207e90001e0b91940024083d24900008c800408a0c8d000024801806645c00180800b5d29e58480260804db3000398800c080013908003a9027c81004e08123bf000e74807208005110d3c0080ee08000b309137481b61a551803c00800337083658804e7fcf2c0014032824004c0569c4002c0803419002c8c802e08de685000018802c126c500024,
  0xdacc4c00120800bcb01bf9080300b1b70003208252a700008c8004080062f770d84802608690df000038800c0801583000da0802e080aa3900bc3481220800c91071200827a0801e2b0009cc80080805e85003cd480160803eb903bfd080500fa8d0001e3ab0ac00187aaf8c00601311dc001e069158001007168800620801f510009f4800a0803481005130804808064930012c080120801b65118dc486fe08019a90180208010080f67f00630080b00807393002260801808007b5146e10801808a6eb5000040800407def80006080326300825c8072302508004417e1c00252080075502674c801e0d9f60005819395000128465ac0014080016701a7ac801c0aa346700000c80140800fad003f948052080223900f1e08002671cbc00129a7608001c201180000c08017f31ac688803008002339ce74880c8080048b0e714884a80801ac903ec88800c0800dc7055ad0826008005dbba30b08040,
  0x8095e900017c82dc0805aa10004ac80a80800b9300c9048360080116907291480180b8b1470000048016080010710f0e08018a14450003653d4bc000c19ba2c00960806b750003c080024e8e04001c080009501e744803e08124690001e8800a080016115c0e4804208b42bd00003080900de2d000026343b4004ed15c3000162d621c01b6391488002008051c100153880a63c7d640036081fb7d00072080540801f9d00e868805a08023a702184c816a08006d901dab080587133400068080e8a90008b0806a1ac754001a08030710037b8804e035c54003a0a2828050a8f92ec00141d6834000c08007f7001e9480421fd780000a5a618c0002080341302a148804e22017400460801d5d0ebd40803808000650740f0805a319e74004e0f8f80005208001f70e145c8078036174035608696a1000040809c08b9c45000038800608045bb003d048004,
  0x8003a900d19080280add6000360a85dc0018085ffe7000174803008005ab0486fc801208005bf00aa40805c0804bdd000488804619bc8400c826dc3400528599f80032268a140058080411502178c807a0804f070029c080520825ebf000144800608008f503b1f08030080055d2a6450800c08069b50003488048080038f1ccf68804e080096b1cbb648374100bec00d808008bd0332fc8028080a37b009a7480a80801ecb03dd3480ea080463d000720804459fd0800220223ec0008162a54003c088bceb00001c803a0800be15b64b880200807a110045f8800a0803109019824803c08004e101bad4802a58f938008a45774c00420808b930002a080baa93cbc002428215c00081e365c002e54f5e800ae59610c0056080179f022df081c20885dc0004080006d0cfbc4803c08001a508001e7023de500ae081ed0008a08000ef05d3cc80020817f9f0026c880a6080cfef006a8c80d4,
  0xc4578000d80816e830000f080b40810259000ac8804e080121d00de84801a84de58005e0b849400140a6a8c007c080030106cb94801e080020b00798080022ea6fc00280c7404005409b8ec00244b0aec000e080387d0005e080463d6e6c003608018850016688026080fe750002bc815c0801ec70058c480e809278400c2080148d002dd0805a0801c3d09fdfc802208004e1188bc88096024d14001402b1fc00c408002bd010e24801e08001f700e640807e080085102f5bc81b609e388021824041800280803533001ea8801e08000b508001bb01bd45004a0800a7f0349d8801608060ad013d1c803608a54d5000090800e6487cc00103d940400da081c145000880821c13d09800300800c5b001388800a0292d4000c080064dc652748038845b9c024a168d68017c0628c0002e080011903a7dc80da08003cb1f519080d218967c00a20803e5700084880cc,
  0x2e1c94000c0801bd9004b84800875e044006c08000a3080015101dc2d0004a14aa400543b5c8c000208003a9081a8880040805b3d0003008024036df800026f889c00a26f5e10003ca0628800181cbae800a214549c00b8080138b046dc4801a0800a21286ae080ca080812f00fc0c801a080384b0005188016082514b00038480c601e060007a08030910004c48414a493b400640800fb30456fc8012080132700382880080800e35003bd8802a7b97f400c605868801201b44f801000801e2f02245880182fdcd80018087059d000048801e94fb6c002a080003d130db8803c08023e30815408018080044902aab0806e08057d300a9fc802e022e7800680816781000248803443dfa0000c08038ff005748800634cb0c006008019c707db8c80b008038cf0271b481ec0896d9700001c802e0306480018080229d03cfd8800c086a66900012080e4177048000c,
  0x801d75000ffc800208003370049f080060802f410260d4804e074638007208006cdb4665c801601b528000808054fd000598801c080021d6582908084080035f0923b880560800d4f4f7674800408010c9000f0c800c080160903d80c803c83871c000e0a2e19d00000880060800cf17b937c80460813c5d000990803008002a508005510127b1009c080074f062838802a091313700003c803e26cc7800120801acf0abd24806c080195105806488700800101cfbd4c8006048740005808007090659d08020080004f8ebc7080880db240005a082247b000e4c80020386480010032448004a08007bb0478e48034035ae4001803b28c00cc080043f010ca480020802ae3051e2080603959e00034080076d0189a880200847b8000a080009504359c804208182a50001e0809e177b6c0016048cd8006c08004eb0059a0816211553c00381cb88402320806bdb0061f8806c09c2d00086080074b00367c8514,
  0x6c47dc00540802e5b000edc80740802c57025514802e0808cdd0002108056080b8bd0007948028085cd8300003c8014282f1c001208001a520df88800c0803b590320f08016024b4c003e034c7800220807673001b248002084216d000320807808036e3014a50830c965cf803b4080413304db908220082e93f000090800208f7c400960800a1f0029808018bd4030007e081c6c70000a4802e083c4370005288018ae0f7800060800c73002ae480a20817bbd000678806008b866f000018806608002a5020ea4800c081f7db000aec800201e0d0003a080017b017e14805008023ef01acec807001fb0c002c080016f082f84804c080021d16596c802408002ab149a9c807a023630010e080016101ca2c80e211c8b006ec08035170013d88096080036d09f4ac8046080051102364080360800d3f067cbc80320a086c3000010801c02b33800060800f0d01a49c805008015652294ec803408001cf00f30c803008002810129fc8018,
  0xb8c6db000004804619f608003e0800a674bbf54803a21c948000608005db00c414800eba6fe000040b1798000c0808bff0018c0800e868fac0010083141d00078c80bc08000ef0b902482bc0952399000024814a080009d0800239028081004208085fd000f9c800203de28003608006c5305c24804e66c13001b0080275305de9082f40813e31000208800493b5e0000612cce40008261d0c002808167ad000dbc8042a8d890003cc00a6800806aa398010e8023f40024132a0c0052c74bb000360806e810004448068080010706844480d2081b6eb00011080d8080276d0014608040080202d001920800c14bc98000c093c163000030802a08043e703552c804a15aa98002a025e04026e08009556d0398810223ee0c030e081e2c9000128801008003b307981880680e2be800a208006d301a65480240f73dc0082080148d1a4168803c080008b08002411b8dc10012,
  0x8000e553014c8076080013d052488800604cbfc000e16829000964b83840006080048b0800761003389000a0b019c00140800e4b001eec804602e47000083919c000340800b3f00193880320e8cb400f6249a78016216f8d40078494f3c03760800709002418803c080062b008430801e03df2c0026080213500221883cad5fcfc001808011fb009924802001e31400040803dab0083c480480800b6f02c2a4801e081a0e700069080627768e400040922a4001e08246bf0000d880120af62c003e02cac80088040b4800682e305800dc080214f006a50809e080055d029f2c8018080b32d000b0c80580c030c00085e9444008201b4e001f2083b5c013a08003b30133888094080077302a8a0813a080116300232c801808cdf40070080007f0608c4808416a43c00a25edb50021201fa44004e08016b50404b08006,
  0xb3d1800660800dd3001b248060021c3c00aa08000a308000d30729e9002808000ef0155b8806e080010d080029509257d01422c9dd800b408038c90281d0806e91af9c003c1c067c007e24d840001603a41c002628aeb800341cc6e00086080202d013e748144081413d000c3481d22840b8002404db20005a08000e53bb104805c08db4c300003480120fa0f0009a0801e25050004801e01a2e000860cc8cb5000004817e080011b152fe880d42ce5b000780802c9f0181c0803412b98800ae88c02c0014bce74400100800a9700699c800603004800080801e89011d98800c080169f015680807608004e101905c80663162a80026489f1400b80b9ea400e606a9400196080021d0d5144837a08c41ef000020800c39ed88001c08038dd049b9080060808e6300081c80ba080035b4989f080c8080022d264bc081900f726000ea02577c0074,
  0x908e0b000024800c08bc7fb00003c80900a271400ec080649f00051480a2080014b010e4084740800407065f98801e081c7b1000134802e080005374f640805008104990019608006080060700296c801208417fb0000d0801608001eb057114c07806639c004e08008e92d04f880980826b85000178806008004a3021a488034080001f08001d30bd361003e02b42c02441f238400e45a1b8400120818841002850801e08000c7017994804e828e280018060288014603d10c04a82930c400860808d23002f00801c04c4e8002abfb80c0090080276d033744801a08000b50aaba080060b80c4001e039aa8001c08001bb01686080320801af300086c80060801d7b0007f0804608048590046ec8038b58a240012309bf000a208c966b000014803a08f49b700001881ee2aed9401000800a21356b44804203ba480026331dfc00760218400014b32658029208008ad0296ac8036,
  0x8004eb0176288008080084110d438802a083c8bf00004c808a0818e1d00010080242077a80130080715d0001f880380308c8000c1e31100072102ecc001c4540440042101b50001890960000420804b4902b104802c472474003408032090025148006080560b00519080b408122350039a880260803347046a9c82fe081ef3d00030080cc0c9c78003632bc8c0020080b37d0006bc805e0800c41001200804a3315d4008462b42c006a50e830011602032401ea0243f0028a1923d4005e0800959d8eac08008554510003c0805fcf00f20880281f7fe800180802593004938803211b05400240801b3102092c80040615cc0056080017f02ef1882ac08005a7004c008024a55758004608066d1000a14802a0800a6f001db8801202d74400d21a35b000b60803fad03b23c800a02007000140800a1f00af88804c165870001e,
  0x50f964002c679a3c002e08000972d075080562716b4000a0804601031d70800808004c72b528080c66d7194006408212d5000834800c080125f16f4dc802a081b8db0000c08014985838015008000a303d108827002385804e008005b33854a8802e09093c000c08039fb0393b48036021ac8002616d7a4003a080138129f7488020081b54d0000988010038c58004808010874f5858800c081609f0001b0801a08007f7008cec801808547f1000034803003799c00401e4b54007808003ad0d5924805a080074f004ff88146616afc000401eedc0024080016732f7e4803e0802543018b3080240803acd0065488034080069d0047408012080050b00acec800602d15000060802b4f00d944816208005cb10b84081da1c1acc01e20800805001ce882c40800bb70016c0811a1286bc001630a92000a808184c90000f0800201b164002a1e26d8004c08000c502bf208054,
  0xd373dc0014083cba100004c80280d335c002c045d9c0040080075700ba9c806208136db002da0803008023d5002b40800c08005a701010880c60a7f240034081c6a3000f3c809803d45c016608004c702041881ce4a1b1c000241baa800421c6aec003c030f34000a080147100b3888008080d567000478800402a9300038080120d0e4280802a08000c70e46c4814403b15c002403631c003a0800409007b188020080e5930005c8824c080026539a73080280840003000540801a11cdac0180080127317488480360347e0000a08006650056ac804e08000a31bbd90800e05006c00be080258d008928806c6beb00006208006fd006734829427034401b602f16800706f4ed8006c54f09000149648b8004009dfbb7000018804e7eacd4009004b66c00304eacec00480803f6702a72c8060100000b7977b48048094580d0000248024,
  0x8009ef002470815a0805d67020fc48510056eec007e08003fd2b3860800c0800ce33a0c9882ee080035b0e4b64c026035a2000d603e034001a5f14000028080008b01b3f080083dd1e00034151d28006228831400060802bfd003c8880064a1104000a0d92d8001e08541c004a08c15800061d49bc003c0800a7b02c36c803a0e5f80000208021fb000dfc8028080011510f5cc80020806f61009428800a080fc610006fc80120801ad500c5d0806202327c0016020d0000503684e00048024670005a27f5cc00060adfb0006608003352777848054094562100001c83a00800107bae8ec82d808005770087dc800c0811c77003644803c0ccf8c001c0352140012077f40012e080022312c7e48084081ee7700048480581ea08c000e0269500058080480700b820800801b2b0010c080007f075c18802a3d4c940018,
  0x8011d7351788801208219b500040c803401b29400540807993009c3c8092080800b0018a0842c08009350092a881500616d8015408007cfd86780802c08004ff74db68801c08002a5007e9080548fa55800322f3584000a0e4690004208ab89f00003c801469b7d40070081ab0100161480261552e80030326eb80036252284001608b80001b201dc240016091f50007801d88000500801543000aa08118080e4d30002d080a208044c903ccfc82c406b63400200338fc00a60800443004638801a097a8c0010080030534a5bc80020388000088081454900123083565a9764000c07bf64001e08001b7099b508022033714001e0801fa50096908014035e48005a3f9f6400de049f48005208002a56697748038974ca400100a5324006e0801b55004168801203d3b4001c0830f4000c5a68340032,
  0x80058f136efc80389622fc00466ca2a8002071b35804bc0800151014c9082be0ba7b15000004802239f4b00096038754000e0805e9f002488807e1093dc006670a3000102081569100072480040295d4003c080446f001adc8042037698002c08071e1000c20801068418000240cc6a800301f28280048082e9310005b880420808fd500030c800208004190074c08094251ef800368497bc0014080038f00a33c800a338a300038080010f08004a901b081002211586c06620800139633e48807c081f7e900048080480802d43000bd08054084e1430000a8802ccc341000944d44c8000e12c07400f40804eb300c9e4801808016090018548048094554001408001d301ea34809617ea500024080016f046f78800408004c70061208090080023908003a10216c1002c08012b50025e8800c19903000424e8f5400820802bbd0018d8801808001a308001b10bd9d90050,
  0x52f45400a027bfdc01ac01eb2400be08715970000308254089b4f500006882080800115050838805a58272c001408067ab00145c801c08002bd08004450095ad00b603eb7800900230d8003c01efe0004608412930002dc812208003c70386b0800a02127c000c080004308000970596dd003e080958f00fea880660de3a4001c0809d610002348006081ea0d000948801408001f30800449007331001008005ab22833080440803a3102c8888094080023b2b6560800c0805cf901be88805c0801bd7005d1086ea69a86400303af2d40088080026900627c8024a77a8c002441c274002a0802285005358803c080006d384cf08030080017f04fdd080261faa6400d208016f90009e080c403a248008685b29c00101ee55c001a08031a9016e68803408000e308005b302fb5100060802443008db4804a081dfc30002f081061d17ec01c80802ecd09a2cc801208002ef5e4790801803024000020db11c001c,
  0x1ab030004839d100010c01cbd804b2d91a2c000603b7f8001801f198000a2d914400240804adb00354c805413d3f40056036418001e08004b100ef6c800408100010003b48044210494003a01efa800b00800509009898800605af140106080040f00d4a0814043eee0002e0800fbb02046c800201d600007008063d90173a08044024338003603f08c001008efd3100003c8012024cd80024080402100eee08068037670004c2ff0280536d7fd0401bc08039e5000dc480760197580018cfed18008c0665200010080008304ce0080120824e8300008480980800d4f040b6480220996780030080006d03e298800c08009f723ef5080c212bd8c009a6ad3b800088dc9f8008236593400c8082729900008c800a0801cb70bdd8080200801a11006ac08060081280007c08003b904dd188062,
  0x3d6e80024080078d04db6080120805047012e9c800612a0f0001008000a70b0df0806e023644001208008210268708034080027700ef58801408014cb0ffb0080722a8a74000a0bd5e8003808018d70008f880d208003a101f4d4805a23b24000548f80d8000a0c5a8400360804b65006858802608000c1013e5c8322080211310819880e4081eafd0003c0808008000c10ac040805e080bc83000504803c08013430577a4804e3444f0000204160c00a208183bb000178801808239870000688036081090d0031dc802409a85c006008000650c09748010080b2ff00021c80120804e3d0033c080380c70f0009c030a4800360b00fc002e080120d001b3080b60829f6900037c8006029ff800fa08004490375fc800e04679800427e97cc0054027eb4006c05300c01080989d7b00001c8184080023b08006f10091d5013e0800407022830800808024b500062080100800f1701d4008038,
  0x80dd0f000534800e0b598800880801af300de18804808008f96270788086080026501c77480ee0fa740001a192c8c004c8f5e840062080028701fb70801c08006f1002148802c77692000d808028ed0019f0804e08001a3803aec8072c8033006b408001250692d880fc08009f506b990800408007c94b1ea8801e080016701ddb4805461f88400920801b3b000d00801008004fd02b7a080141856c80028161958000e17ee1c000a08204910000a8803008024af02f0e8800602e8cc000208001c913b7a8802208047e100129c8060a02fe400028bf94000704f89600024081cc4f0009d8808c02cd80003a08001cf0800443018f3d005090f98c00463280e005ca080002510b33cc11a069f48004e055e24001408010a3013eac8012a07b90004005bad000240814467001cc880de08023c500693c81920838d310004c88002037414000675078800a8,
  0x94cfc50000148048080af4f00548c802808016bd00ab6c80d8099434b000024801a5000002b11c76c03c082c941000058802408345650008c081fe0800043080009d07aecd013e0786380516080021d130d6c80348bfddc005c0674ec000a0800f530024a88080080020b0360f8800a16149c001a0647e000a60800e5d00107480088feb9400160800d3f0a64b880120e33c40008080071f02123c801608002cf08002e300e3e90014024df0007e8be68c0070136dac001e08008ef2ac1c88084080033b313d70802a080051115150c801808059f30023c48042080899b0008288018024b28002a082dc4700012c801201e9c0004208004490123e4806c1fc4dc01220802a1d00e5a083820801e0708a5348062084077b00003880d60800b4704edbc808c0808c390137b480e20800aed038a30805402731800300803a6d000618803208050c903abc4803008032e900b8ac802a08003fd1427b08084080010f080013d09b2e900b282800c0030,
  0x802eb7006f508328081f3b10015c0802a09cc57100000c805a08aecbb00001880cc0800edb198960807808050b7036f908330080060701be1080a806288000320490c4003408002f90d5abc807e08147d10009d88026080062b03ba4480720801f7502e7788064143dc00050080042d019160801647cc4c0068080a699000a7c8006336b680012781d5400300555640046080089b005d4880800801529057ec8804c72ed300008a81b2000c6080485502f0448012080bbb1000670807e0ef75c005408010e70021f4819008001d30302c484f80801c5504059c800c08006ad011f3480745540cc00602714b402e00800d1300594c80540809ac3001b8480120800eef024b70806211c6b40004080004909a08c8042af73a000660804b1f00039c80260527d8002a61d11c00300812d51003124807208004fd0af9d08042080201d00724c80481d8a2400240818840010083cead00009c8038,
  0x800db7165970807c0804fb70002e8802a0414240018d28c7c001a08000a70399e0805a06863c009a081881b000198805408018d70afd10800e0806cf5002644800c0800e2f002d2c806c0807b8b0150ac801008110c5001314804a08002cf5de1d0808e08108df00015c803008002570826bc802008000c108001af01888d001e4b3bc800a808103490008a880e8080348b000d6880b00803d7500e128876e08002dd0085b4800c08023ef00086c80120800ddb011b00804208001e704bf448004462dec0006080ae9b0003a8802a2f4e6400120808023000e70801e05c034002408028c1000dec8006028aa0003c148638005c080024100adb0803c0800577120e3880523f032400240809ff500846c801808a48e1000024801203a2a80062080d5370001cc8096080189d035188801c080d1d7000270803c312588002a0800df3006fcc80680806f7d00257c80120885f6f0001108058081159d001860801408182470003e88040aa88480014,
  0x800db702922c803c0801c4f142d048030129c24003c08013930e5434801e06dce00020087beb3000020802a05e5ac000402d1d4000e0823075000218806c02f350007c0812f490007388018257bf80038083d0570000b8802e0801d5302817c8048080e6b70006b48200bceb9402e8080052f08007370046f501c6080cee700411082100f4dd00020080024b009730800c0808b93001138808a67914400520801ecb00a7408024061f08003e0872af300003480240800623012d9c804215edb0004608009eb02ec2c8042080017f044520800208052ff0072f48048054b7400820800ac158ea98804ec4008c00601200cc00d208013870013f880200836cd9000208807c3748b0016e01d0c4005012884c003012fa0400c0080032900966480de0800599029818813206b3d4034c08053950010bc81e608512b9000090803c08042610004988050080f241001cd880160800827001cd4800e,
  0x805a2f000a38800e0b7824004c0330fc00ae03481800e46727800570181f200050080e4010059008012068ac4000c08191710003f4806004b89c0082082b00005c0800d790753c880220800e3502118c80063322c8002c108320006c04d9c800460802f570716f480080900ded000014807830affc00a808094a5002c8c80400856eb70000cc8008080690d003854800c080e95f005eac80480800e09017a8c80120498b0002a080284900217480222f3448007a08001a30123f48082da1600001808000d301d910805a02d0fc0014760ff40088080efe90001a4806e04382800b8080032b02977880aa080160f1223e4870e0815ae70000c8814408153a7000b20800a040404001413798400060800137126e9880640c20100018029e20009c028fc8000c084fa090001b0801e01c3bc0044080114701543c8004063cfc006c,
  0x168ac000240800a75001fb8800c080201b01a62080282252100062ce2174023a854af80106111aec00024db4c802ac0801f9901dd108108080004306962080586a7f70001808035bf005e808050022a200030ab0f80005808000bf040dd0815608006fb085ac480568abdc8000c050d20001c10ec18001e0aa46c000c8824440036031b48014a082893f00023480da080047f02c960804c080013d049fc880d827c588007e080011900f99c809e08000b5080050b0169610192080481301be54804608001d301f1d0814c0804a23004dd881ce357e5400400800c4141c12480aa0897c80052080e70d001554800208000fb08004a303a7c1005224b484006809566c00240827c7900013480a008072e3001bfc803c1e32c4003208005fb1925d881aa046f640046080033b1ae488801210347c003606a128000208008e10177ec8018080013d0b72848136,
  0x8007db4fcd108002081d59f0008e48066089080f00002080040f9048003e0800a971bf56c80b80e1114018e21a550005a2a341c0118080067f508a4c801a087e5e3000038804c038ca000120231240038080c70d00023c808808084ef00042c801830b0ac03a86ea024001e90f00003420f2c1c005608014e3001d90801c08011ef003eb880200721480088080044f422e08802c080002508001bb2152d1005808020ff0015c0801a060afc002e08002f5007950800e024fac00542f96b4000607db60009a08004eb844dac8056199f000004080d68500094880320800833321bb480240e1d9c00060800c410100c0805a063b6c00c604a0000076026f34005a17cfa0003206809c00120802597004778800c1c21400028a0e3300014080092b061cd8805a080022d01d4d48016080e34d0019f880240800083080009705fca1001408010fd021388809c,
  0x52c44009008002cf007a348072021c30019a080529d003f2c83ae087e809000080804e091d1400fc0801aa7000de48126254260007c080997d0003a8800c56247000060eb104004e08023c506b0e8803c080004f15873080a448ebd8000a4c3ecc0008035c3c000408012290069e4807e4920000096080121f1bcb64802a0757800006081cc7500072c805c0808eb10002bc80046f38ac00b028bdc4002808fed3100003c8014030ee400280800b1b97feb48138cdf854018657fab000500800083082a90803cd455e800340880dbb0000308032bace84007c930aec02fc1d8dbc026e080042d0223e080445875b8006c021700001e0800e2106994c8018a900fc001c0801a87008c94801eb5f6e00008080032907ab7080220854f1d00009c8056ba05e0003004c4c0000c0378980078080bfd50011088064,
  0x134dd4003c1a8544001808227fb000074802a08004ff0a091880b8081978007a080001d13c324809601a1080384080001f08000890c7101001c08007e1811ea8807e0800407062a9c82de0800ceb01859080f6081520b000b4480fa1c16d0001e0b02ec004a09e260001808030df0090d08064080009d151ab88012089a07500003c80500800b930bbea480520803335026100800608002c501e9b4803601f81800020800b99004334800408dfee3000024802acadd48003e060ee4001205f34800a80693c802d00801ce10b5d6885e621678c003c0800d8b036bc4800c08018eb011e2c802050c71c003a08031430017e8802c08059570037108046d8a50c006008040430006cc807a029dd00012080078b169f54804805b3ac004c095024700000c80560ae698000a221cac009c8d6d8c00660251a0002408001b1080041902dfd9001e08002a508003b3006205001a1dc758000a,
  0x4f95800105cfd48000e0805eb7001f248078067244010e0aa06000588a39f0015602d05400c608003f1073b1880120b0cdc002a2c880000205ea2c0002405a7e8002e0800455471b7c801e03f9600140a5d4e0006a1028f402ac080359b0074ac81ee08001a308002c50228c9000605a764000a080aa59000228804408001cf1210d080345495580026084096900011c805a08001af0800239012c89002a3f4e740006071638002821aea80062080eeab000464800c4c7df400843e9a4c0150bc785400fc0804c15000ab4801603f69000e602db4401ea0818bdd000ed0808a0489cc00726ba8e800120800101080037701104d003e08025430009c880460207e4047a01d538003c08098a7000b408036081023b0014f4800ea1ded8000a0800a8b131a6c803608d42c3000018805c08009f5352300801808000b30d1a50801e,
  0x4de98c001e080078b007968801276fc7400180800151015984807a080125f006e60803c54db6800a015ba480026030a2400240806899000ac4801e0a8117700000880a0a4c418005a08069890012cc80060801609000af88038093ca8300002880960787e4000c0808da700065c802a03a8d0003cb5a45800047054b0002a0801d410af104805c080363b0008cc834601fe7801bc080058f003240803808084110016d08018039ca0004609687c00120300f000663557c403b008622400900809f9100746c80120801b41069280801e20fef4005208ca8fd000060806c08011c31d57b8800808f2d01000038802a080055112ea94805e044328004e083af510000e4804e0800035415050808a03804c019a089b48b00003884080264580054080043f0e4fb08004080295d085d588068354a48001693d98c001a080098f01ec5880281c6c680020,
  0x81170d000c1c802a080730300b0d8803c0918e7300001080a00801ee30123f0804e0801ebb0035ac800c0a5984001e2edd60000c08008c31307e884ca080015111a4f4800c080d4830005bc800a0e36b80008035a98000c080161900bc60802a4a3ca4001c080336b00b90480320809949001330804c0802881004488801e0800e59001014801a0809d31001d08800408002c5005220821c087345f000048831a0f3c2c00a608009f7004fc8800c0822e650002d0802a255534000c0871cdb0000fc801a080007108001f3071a71001208021c100551c800408049730034148006080912700cfd8801408002590548908112082cd6d000114801e080052f76f0b0801a03ae5c002424d93c004018369c00365ccf280038082ad790007788048080005308c9d88028080298301aec8803e0805dc700281c80a00818d090000e481a40800eb70590ac83c208009591338d083b272ea0c0062315208002e128ebc000e0795500016,
  0x8000bf07b6e083a808009ef00169081a808005ab105fc080020ed01400be1eb1c0003c080010d0332b8803208010f1041f74800a08069f7008cd0801a08962bd0000648046080a651004a1080680812a87001c40803c04784800060212b400280808509000294803e0804d9b027c108120166610000a080adf5001be4801e437a60004e08c2ec0020080016103488c804602e248003082d298000c08000ad35fe808050080010d0464608004085529b000048806008003a9010e7880c64351ec02160804cf300402080f67b866402de082e3df0008c88076045204002c08003a901379c80420800281008cf0803a080100f04ed74800c01fdc4000e0fd9180088080006d47ce08806632cbbc00020801f850029788024030b6000221751ac00140800f9526d97480a80f4a5c01d485f4bc01bc080125300383c80a008099cd00a5cc80060803b89012d6880362eaa6c0038,
  0x814917000e6c813208ddd800b2c6eb440048080952d008ebc808c1326bc000a08019490818588008bb1588001e08396a300012480460801867004110804a04367c006c084524b0001f480fa437970002c08011a70026d880060804997036074800c080b17f0001ac8016135ac8008a04794c00660800c91012498811c47041005fa08046df0008a4804808010930363bc8138083143f00007c802801b324004808264370002dc8026081caa5000530808e05499c00560806011018da880041a9220000809efb4b000010803a080bd4f0002948044080015b072df48054073634000a0803055024618801408012cd0ecd508076080028100c594803202242000340803ee1014c88809c0801655060600801e080335b06396c802a1c40d0000e4ce70400be78c4980018080058f00d578805c0801ecb0b423080280802e6f0014a08018090b1d5000030805439cb8800ae05c61c02c6,
  0x2561a000720ee29c002a08000d3ccbc58802c0f4bd0002408012714163d8805214187c00b403ca7400a813d2ec00200800347c789bc809c3961fc001608002650125e880801da2d8007227877c00820bfa6001ca04f664010e08000df01eb9081840800af1296ef8808c080118d01d2d081441277c80294100e2000de08029030024d4801c088cc1b000024801e080139f01b570802408a6b3b000018802408001a3057ba0804217d324006c080762d003054801a596ad00006031b6400160856a5f0001c8804208001f3080042700caed000c0aeeac000cbdeae4001262ef8000780462300026d3da0400ba286c3000580c0f60006248ee3c00340808f230004448192089d900068080035500f800802a031c540322081392d000c4880420825c4b00036c801e08041e700376880560806dc3015f14822608af7d70000308032,
  0x81eb23000d3080d0957bd0002a0804723002d84807a081c6db000388801e1e6bd400a01764cc0030ac18bc001a0800d014e14188024080d141001510804e083cb7d0001648016872598000611e20c00325d8c480016080f7ff0000fc8048289584002608001c102c1108010035e50001a31443400600806b27011954803a0800c5f007ae8803602847c003c0808c9f00063c8012080005308000b513ec0100626829fc004c08003b9707e7483740800b7b0019cc808e08002ef024ea08098051a30002a142d9c038202a498008a09e19c000804455400040a1f9400300800067213504807808001f31ef744809e0804b43042560811a0800281009fc4800a0800bb707b048804e01f44c0036080066518c150801e08041cb00c5ac8026080038b0e5808803c080017f08002dd015131020a596b4c00107d4a14005a0809d3d00097881da08004a900bed48026082ddd50001b88004,
  0x211c200014213718002401ab70005a08004cf0141d48084a038a4000c0f53a4001c0815e3b001e3c804a08003b30155b0808803c000003c08030d70009d880180806521000b58803242afac002808032f901209c804409a24c003a01b918001e0800c4109612c800e0820b910003d0806a3929ac0030080134300522c802a74038800267a0d7c008201bb880056c20f6c00a8af1b8406b831cecc0044080ab4d0001548036084268b0000388060080002f080011b0888890082080a09d001194802a92e800009802155001320800a61d422a4812032330c002a06d358000a08002c50083f480183280ec000e1aebf8006a08759b90000e4802409c2ac000c026064001208005c91e23a08018080030102c85080b4081400b0004f8800608010bb004e0c800c2eb09c00200855fed00010c81b403d11c010401f9dc0552,
  0x140c9400300b6994003c080022308a1bc80540855a1100008480208d7004001208004e101bd888142080038f0205a48006080166f0026e8814c08000c7042ca0800c0800b9b009758803a080047f0037bc801a0d3fa0004608ccac003e027d58001c0810c4f000360801a0e032c0022020e98005a30fa140480080059f78a974817401cb6c010a0800eef000fb880040804f49000bd0800208001c94e1e64801e08006ad0071b0809c080024b03c3e8807062230800da2ed9840046081624f002418802c08013c3016000804208058f100097480b8cb19b4002c57ead40042023710003601db9c0100080011906780c803c946f14001406a4d4001208007e1758600800c085f4b30001e880284583b8004205fb2c007a080103f36e620806c0802c5704c56882e68d279c059608000a3080028109db11004c01be58003c080169f002340800e17db740082,
  0xcdc1ec00220800e1d00c72080421bef94000603a0b0002c08005510034b8801e08076690140ec800408015830577bc8024d9f9ec00020a6658001608011f506861c803e3959c0008808000b50395d080300807ead00def080362c83bc007e08004bd004cf880c2021a3c00482876a4004e08001fd07c8b8806c08003fdb06c60801820ec100054368c18002e0801e2f0ec2bc845011043c01f80ed384003e5cd6200058132b7001dc0800d8123e1f8806023f8580054323f3000220814495000894801a08001b10144e8800c0809c5f00dac0805a080035f235f3c8082080051501759880140807d3b0037a080d0080004308000952cf941001a0801f0d004dec8004080292302535c8002080500300500080340800a3101cff88048022a28007e0802fc302934c801808355c009e0801223004ae08462080d643002f2c81de100002ba6f56080bcdc0118007801b5a80046,
  0x1b373001180800a612f9400846e080051b0ed804828a08000c708003590802d1001c0970da3000018800801d0d8008eaa511c001a0800cb9002b18802e080669700252c8018080032b11741480141879f400060804f6302c578804c756a20000805bc100046a6c3ec00380804fbb0015bc802207ee100002087fe97000154800c08081df00203c8010080787900105c800e08096c1005a9881d402f7b00066080353b05b424822c0800359100cec850c0801543002fbc80d004b72c000608035810006d880180801d870024488066024504009e05a1d00016080eaad00030c803e0819dab000158803a5238fc001e901488000e1b244400b4094694007805ec240006094740300002880040809b350001b0802c08224bd000bd880222674440080080ed5b0033a480ac08000c70cecc4800804ea3401a4080020b08003df026f5d0226080007f0800191285ca900ea08013ed001d9484520804b6d0053c0804e,
  0x3dd6ac002a039d200038588590001c08872770001388006da2c14006053b3bc004e092842b000030802008003b932b270805a08021e9000e7480220804e4f001e18803214ea6c004c2ab4e4000e08008ad018580809a080062b003fcc800c08003ad0119f480680800047080004f037ae50094080005308001750379bd0066080047f0257d0801a0c4dec0072080021d05bc788010095448006605ed3400780802a4f00116482960801c2b076a30819609e28c0014d94374011807cd1c00cc080603700080483c008001fd09b4cc806e08363f7000058800a080285100a41c80540ccf6c000e08032b700130080120802345004bdc800a0803af3000708802608716ed000044801806be2400100805c090015fc80020884ff70000288058205d88004a080031300d2a4804804802c001020100c0044080a4ff00c0c4802a0801945001748805a0800d79054394803a987570005a080333500372c81a6,
  0xaa6371000008800601b31c00b8083fc31000174800608001850126f0822e04f35c017002213c003a08049e5001140805c160dc8003002a668002415aba0002408034e1000a28800a037794000c0802cb700966c801e0800097080035901ccb1014c518428004c08000890456008368081afa7001070807e0836e2d00004482680a1e4400d8080085108b7f480320a343000340e77c8021008042190007f8803008001cd5e8e58807a08088fd00094c800c0806a4001e0892c650000e0803c03f62800060816055000784800408096e500db8480420891d9f000030803c4fe1680020080156b04a30881060802b97016c8c80260f1900003abb7c34004a0253e800888eed68002c08013190011f0803c18507804f2034b14011a080028704ba00803a5022b400d82b4b4401409dc0f4001e4727200024080014b0b9bb8803c01e4600016,
  0x98665800420800de7001a048098080003b04a5e4c1606c90b400440962c0500001c808a0801ec500e1c880be0801bd900efc480660305a0005008061090046c0802e0800b65007f74803208bf4d100008080f60800277530ac4823e080013d080046300c5b900540963207000030803008004fd039f30800c1ca7d80060080244d001308800e01c604002a0806fd300081880062d628400ac0a807b100000c80120802c77001a4080e40803d3f003be8807a217384001c0800d8d00ab9c80e008972a100001c8006044a80002a021674001c2777c40024080279b0182dc8014083214900007480ba08000e5080033b0340d100462c06dc012231b8c0014e06990c000ec886180018080c2030086f880de454fb401d40bee7c00c40800c91001254804208006473d87f8803c0800b6f1a16f08008080386500f860809408019510015188032080854f00b1bc800a08003a1006cc0802a0f660c01b6289b000044,
  0xd69e000da080d3b100072480dc2728bc009c11771400022a3898003c08011c30017c08054029a28001e080051b36139480b801a304003808006df00755c801c0b6fdc00482800a400baa7f1c000c843ed10001254a2dc004608005031e6f0080020769e40054af2b2c001c0803dcf013dac8038080033d00577c81bc08826b700004482d6082237f0000e8849c0eab1000360803bb90007d4803804c06c000c08028bb000f14800a080644f000438803e42995c0046be5e4000020a24ac001003681c004e02748000ba080055d00a07480120803871042648804e0800be1022a4c800e0810079000130803c080377f000c28800a02ae6400068f059800187fd7d800120800abd2907cc8062080007f08000a31538810220080071f0264c0800e08000e3080024b036105005e0802ea3000f48804808000c508001cd1951c9006e40551401f82601bc006a,
  0x80312d0928988002080c4a5001f7c801208010bb48c170801e3641bc0072d6fc100088084fc0006008001bb57f00080fe0d80ac007c0801391002d9c802653c14000180800935003c70805e08009050976ec803c28cadc00203902ec00c01dc05c000a0800e6b001728800814d188003408493000ce09746c00880804bdf005cf480aa080004f080006782ca5100dc080013310159884140630f0006e2d437c00340cbfac00b6080058102c080806405e4b80074098f0fd000010808e08040f7000564804403994c011e082c875000570800ea8aedc0072080721900ce50801c0271c8001e17fcdc000e03bc6000300808321013900803008714010000a080840bd86800e8080008303b658802421228000fc08017f300e2f8801a022d240042080da23002a70800608002cf01a824804e438bf80028343ae803cc023dc00270,
  0x8003710906c08072080029504b3cc8008080585b019b048072081a1d3000d58802801f3980054082770000c019fc8003e03110c0034080028d00bb2c80800800fa352b604801206d8d0001808011d1001b208004080092b100308801a3769ac0054127174000ccf4e64003001f53400f40800419023a5482b43db9640252080179f0083f0810607757400bc0802209003b0c80a2ac9b580028197c880030080006bb18a48801409968df000010800c039148003a0227ac005673991800943760b0001488bce8004e080062fa976bc80163574e000780e73f0000601b20400140800f0703108480ac080020b04b99c8002080129700656080a608013f300456c82d60800b1b00217881b208015bb0178948070080110b00a5b483cc080f91100240c801202f41800147cc540000a08a10110000b480124b44b8000e080015b00babc806a,
  0x72de00074065ab800121a105c001608007619bcb98802c048eb000540800ae50019d8818a2f267400081142d4005a18d490006426572800320805b79000604803c562354000a080195b0b4438803608013d902445c8024082a3dd0000b480261a273800280c1398003e13d9540022082a5b3000be880441f868001849f2ce800260227b400c00805fc5003764823806ebec019a08001e700fad881ea1ed80c00b008001fd00774480180800f951bb8948036120f08004603e07c000c026ed40024080014b0795548030080c857003cfc80663e7f60003008007274394408014083ce4d000068800608120790005ec80721121f801aa0c4894022e0806f0d005248801208000ad0741bc8012d54ab0005e0801ead00f1d4801e080683b00265880240811093001ad08084056b08037e4efabc017a3c5a18009c,
  0x341bc000f65980dc02520999819000010803c37d7b8000a08008bd00be5c80fc08000c503f9e48032080024b0800277048f09000408002cf04eb4080422f15ac00d4085897300030481f27eb8f0001208138b30000c480a61074c000b40ab618000608026590777cc80502050e4001c64bad400320806427000670800c08006cd008ea88076080094d7e5d3c81e003297c004208000c70285d8805a08797ab00011480ba08000fb0be6e080c008071db003d208026798ac40036bcfd08001206503c0064154fd4004401a02c018a08016eb0098a08242c649ac0012a539580012080d4f500334c80347276440014080cbd700206c802a03ce900010080089f00f5d080246617b8000601df4c000801bbec001e08030e50053908096080194902537c861c08004cf0f282c808a080022d0bd5888054080008b08003cb0b9f11000670e504005a3084f00018,
  0x2c03404ca0800c410075e081060804d6b0005dc802c5e4e24000a07a598003c71c430007e080a27d00272480080899de700002c80281c035c0020080004703b18c801829c12c002e0800b8d15a60880840448800020080014b019cc0808828df7000c00802485004110814003751000600800dfd00989080061e0d4c001c0802e330017dc802608071ad003020804608001f308002a502817d00140802861003cdc802801e65400325e80f80040022a5800ae030e34000e339e8000a252ca6c009408990790000548140080364d000b8c810208001b1008cf08342080ee190006ec80280800cb5007434801803d104002485d3dc00360c754800387e9908007208007b5003c7c80100aba44001e0800a7f3b6fb88024080092f0023a08266082a2d70006dc800408003556bb74c801a080528100a4f8801008032b70272b880480231d80048869aa8002c,
  0x80eacb003728801e0ac59401087fc91c00cc544e1400be138048035cd74e800082248e1401260800a6100cf9080f20831a8100007c808a0800f3101ad98803a10208400266eae4800ac0800347bf9fa08036073efc01080f0c0c000239a3a000180812e1b001730801008009c70a9fb0803c0708780014080044f176830806408000470800067155749006e15e80c0064221d0c002ca047bc0054080051116a174800c02ae5400300800d13001dcc80400800b5776e87c815250edf802c8080008b05b2d880920800eb7005d7c819c5fe434003e0b81c000100f42600042843414001a08010af000e38802a08aa3c005208003714a00d0803008008f90d3890802a080079d0242dc8014080796700ca84800401d8d4000e080074504ceb08046bbb6e4005012a364002a88ea3000c40a1fb80026019ebc00f4,
  0x800b47001d00803a080640100d2b48008b0501c001e69bfc0000a133ac4000c8ee6e4004e08005b3004b48800643e78c00427d5a2800860ed98c007c0855fb5000084809c080016f012504800e08001fd080034701d5710034812bf8006808105e90002c8801c0800dc96d18e081e808052bb00dcf084780800709152460801e0800f47009f3c801203e1000008349db00120463f10001657fe7c0044080066500280c808e037e60010815f8d0004e08001cd13d34c80440800fa716207480280802987008ebc80020642e8003492a6f0003803db80001e080841301444c807ca0f284001a01d2b800663838c4002a0800053080017574e8b90042080b50d000794803c08009e3005fb480522ec1e8003e08194690000f4804e01d5c0007e154e2c002a080010f200170801c080028d87da28803ca2c0c0004208095b9003bf4806808011d104111c802a,
  0x7403800280800b29224808803646ebc40006082892d0000c08042080355101b6b48026198a900006080266901970c808208173750029a0801808054910056d08026080d2470016e4802a08004b10407b080280802e85021e40805615c6340066080bc99000988802a08030fd044dd4815a08002835817c0822a019c9c00f6080570b027280818a63b634027e080586d02981081b608009358427c4802808016d90068f4800c08055670041648018d471a4001431fa3c00224df700001408002a5009278801621e45400725e52280014131420002e080009d080035f05c79d003608000c7038e3880380800617002648807c05ab1000800980f000460802bfd000c248048080655f00ec3480740802285060874812a738f780018185208006686dd5c0024080244d059e5c806802cb9405861a46a802488151980006080993d0007b4800c080102b00184c804e080a3fd00bd088054,
  0x80043f0098b8801e0800623037524802408017bf022344804e080026908003fd013519005a18a0a4005008000c13a5244800a0896d000200800287021f70800a081eae50013ec800c08016252fc5bc8080093d15b000014804808001b10242b4842a0a968003920903c40016080001f08000616182710036080c07f0007a4800613e078007e0806d73002454801e080139f084a8080320802ecd000a648012080242902daa88070080650b0038b8803208017e9003a0c803c0803db5000e9c80720800c310b3098805a080315d005984815a0819e1d001ef0802001b5500006085e04000401ad3c00b40802bf9000624800c0801e4f01767c801e08002412c436080060801e710488dc801e08050770007f8800210000610ff2a4804c495b7c00780803ffd00135c804a080215f019ee8839601acfc012a2f2b4802c0080127d024598811408f004f0000108004466b4800b408005777e2e20802a0804eb3001e9c80080803631001ed480a64b56700014,
  0x4e6f0017c01aeb8002e4c09ec002a080006d093eb88050080326f01b0088004324d20004204257c001e08000493c88e0801206b37c00a4137b040652080000d213bd08068080050b006800805808adcdb0000308030085c0590000f08012081f3c002403b52c002c0800503002e1c801e080d6a5003cd080900801a6b01a0b0804e0800a9900896c805a08021490f0c8080280830eab000870800c01d14800380803023002f78808e0805e1b0027248026080006704d8408048080258d001c70805201d3ac00a8080acf700198c801e080009502418080de08001fd08006f700c21d001418856402561c881000f208002a5018584802a08012530010a883120670ac005a08a927f0000a0800c107488006a4689cc003e050cf8002201f71c0032b92a90002208010210011dc8042203b38004e0800119094fbc80421e754800d4d35f4000340824dcf00073880c0,
  0x280000395db8085220804289022b5480980803991001a8480121679c8003406ac80001e080006d0398f4801e031ab800309ef628001a03293c0018412414000c084a8bb00004480d20f981800120803c5300097c80580c20c4014a9c03600080d3e520002e0802f45002e14801a75161000a80800c890058408022030ce40138aa5f5c003c0807a690011c480081dece4000608004c70031288036080217305e8f480be02fd90005008018c70a015081ea08064c900c05480140811e2b001334802e1dd888010e08208cf0000cc80660800089626d30804a92645c00360803a63000710854c0806c310003888012080510700052480b21fca70000807a900001608003e500ee5c800e0fc9080046080036d780e34807e0fc21000d40800acf00ba28800c0a583b5000010802819ff20006230704c00a205b808008805a078000c,
  0x8001070880cc8072025688003c053650002e1eaa6400c20804d59014750834e628a54000ac314a0005a08000fb0ad91c8066078ba00074080fa7b00398880180b4f580012049a8400541d8ffc000419a8ec003e7cbf280064410eb00260080298f06bb1081aa09a7bc012c36fd9c009408046a9004d7c803c080178d2324dc8030080033d014424801205b5600018080266504587080420803ae1009b1c80481a0ff400501411e4007c4a4c240072080059900afe080064a48dc004e035718001e180000dd07afc800801dccc007604cec0006606246c001208001cf400950801e022284003c080c7bb00282c802c01a53c0048c5567c00f408000b301aa0c800212d1f8003a08001614bb994800ecdbf580010082e4cb00046880d4080013700f230803c08a1f71000028808208003cb0f2b5c817a,
  0x8015f7003354801808002690d557c8026080ddf50014e080120803e050024a4800c08050030073f48046128b380008080015d017f488046084583900003c8108244ee4024c61a84400565f12d8003408011691584c0813e080f2bf00014481d605427800ea4fd9d4009408000df080013919d6c5008408106c9000aec818c08084f7000624802a06a9c8003c08001a5051db080680cbba0004e080163d003c74802a2a2a50000a0800199080095900a435002408103990001a4803e02b16800060804253002a5c80604a641c001e0800c770e23308060af28f0018a0800ae75f16cc81ee70a5a000e8080ac4f006bd080200817c17001ab0801c080370702938880b6080452b00055c80e202dcd80240080015d00a96880320816223000164801e082a815000188803008001c10589288006022e4c00100202d40018080177700ad4c8086080092b00568080a608025d90dbbc480c008017a50103ec800c08010510061a48008,
  0x8000a30759cc800208005a70133f0804809b8400010107160003208010a30362cc801205d838000c080c68500028080400800089048c0080507f676000ba0800ddb0e9da4826e08011830031508038080020b05a560800408053b9000558802a01bb04008c080042d005c8480220804e19001b488284083420009c08dd18007095ab28002a08002e30bb764805a0800025079ec081920805135000354800e083688700058080040b8908001a7b33d400dc080011b42b9dc800e08000c52db330802a080028300c6bc808a4dca68007e49b97400601b91ac00105e69ec00360462c000ba2f6124011c0813a17001de480ea097b4000960800043083ddc804002b5b40042080013d45843080660586ec01220a8700050e1721340050185abc009a709bf000500826d25000130802262f22c0002080030508003fb007c590094080007f08001190999010012,
  0x19834c03a82723bc003a02df600038080059f00b8f08018080035503ba8080100800089079920800609a9a6500000c8014080010108001990795ad005a08513df0001a8814870c1b800080800287011dc880700816efd00292880560844e370002a480540801369001d5c801c080298f000744802a911e680024082277d000e70801e081a7f100156c8042080549d000750801e053a6c00300423b4007e083c3d30001c884d00ab388007c032e2000f0080003d08000e3040201017008006d90031a08084021de80028080044f23b0f8801808034a5015a088002083ae6500010480480800655b2e6ec81780806caf01107c80b00802c39002d4c800422107c002012238400280800511012714800e22a80000540312f8000c0800b233841408046080345700846c800254b89000ca04dd6c00bc5a1aec001c0239c400d418220403961835a800ac482640018c082ef870005e8802a,
  0x84c02d0001a8808808006790063488014075f2001080800593002e70838e0826b49000bc4808c0800ab514e6fc8058080010d0bdf9c800e0206500022054bf40048080229d000b7c802a0800167080059f00ab49007e05eee400aa18dbb800a608032b3031b0c801432227c001201d440006c080009736a178800408003971d9460801217d03c00500824e0900064482ce080000d23e3808018180002f2215b0804e031af4001a08000d308000ef05b58100160800043054e34800e081c495000088802e080015d01faf480b60813d8d00031080fa0f183c01400e68f4019c02c3dc001a03cd70000c0802e8001608014cb0013d480ba06844800e008714790000f8807e5a1fcc000a0800dbd11893880a208057b5003eac8006080f5cf003f18800c08000491519e08014024658000ad410fc003208016f914c800802a67034c002801e3cc0008080135d0684d4800c0800dab62450c83a8,
  0x8006b90025cc80460800bcb00220880542353800050080164f1527e081c608369d1000114804e0d9c3801ee12e1ec003a08fe0b30000188014af8940001e0802c9f00e624802e07dec8006008002f501af2880f01f5ca8001edb78e4006c080006108d90c803e0835d350002388054354f10003c8e6d38000408006a3027f3080440803c4f003e088004029940003608001a308002f90358bd00020801583002cb0805e0800d87641d54801e081e923000b2880aa080022d447d1c80ea081e7790000b0813c0800347066318862608062ff0004ac803c6655dc007e2cd658002801d92800060802b7b07f92c800c080387d00fd2c80068812c8005a287bec00500800209009a84800410eb3400b40825dcb000d7480503a9f9c003c080157f003bd4802e081b11f00024080560802e0703b92c804c1dc3c4000c0a4eb4300000c80060800737009dc880c20800abd87e73480060335080018,
  0x80626500058880ec4ec340005e21fb040008031a9c001c080214f01e00c80060817ae90001b080180dd700014008018d9150380816c08008dd001c3880600810e7f0002e88048080089b0072d88050080032b09b938812c0817627000aa0801c0800745007608804a082b6f30002ec802e080616f019278802c0388a0002823cb500048083588d000300800e08001a501f834805a080037700c050815609ae8df0000148064080003b08000ad2fc40d001e0801337003480801408c0c80040b979a802a6080cec900018c812e280330007e080033b005fb480581ea584034a0800d21017e30802a08034f1006b5c800678da500028081ce9d0009c0802a0800f0d0041dc805a080b053000258808a083856f00039c8002081a4c10000a080280800053824d3080e43fb388011a080006b080065b0231cd006e08001c90494a88048080538f00a948802a0a758400ea080d661002740808201ad6c02e40dda3400060ad2e15000008805a,
  0x808ef700a770801e08700e50000248018080ab1100894c8048080064100ad3480480820aa9000b34801a3426d00114a72e38002e08d57c0018080006b044f7c8018080ab4d0001ec802c08005f301f21480c408003f503fa1480020800fe90067e880460800f0b001be4809008088fd00027c802402709c003601bf1800080808a0b0004488208080307901483880200c39c802d4080c0b500036081042d1dc800f4080017b7a2170812e047d34002e0397380018080016f034218803808032d10367b8811a08202a50000ec80c6080058f0355e88022145914000e0801091125dc8803477ce50000c080867500046880142b8470003008005b3078af080280800bb73feee080c63382ec000c0801c130311dc80f219aea8000601d37400700804e0b02a4a48020080179f0532fc80fa08009a94365d88302080a3e500070c80100801cc004214c01000500800d2d002a10821c0d9c7800d0,
  0x8187cc00120820a55000ea0806e0abdcc000a1278300006320a840074866894007e528640002a0803b2300487c80160802c59000fc08054080e1e50004988090083a4bd000198800608011ef00ba9c83209315a403a808004cf01bb7481260800fa1074c3080460b4b9401e20801517004c408028080119b06bdf0800c080166d000a98800606f51c000c080a65d00029480020773900084080097102157880940802287010080800c042b2800420800dab03c21c800e0f4f18001e0801073005e64801c04353c00060c5cb800b0044a58009c080011908003f10200310028080007f08000a7045ba1000c08009c70d2e288024080004f2da20080848a6498003c4bca8000d40804723000358837808097d900147882100800e21004c288192080b2c3005dac800a08005c9004bf0803008003972efdd0802c0801fd30337788016080ae9b0017f48072090528002408000670c10808072d503240006,
  0x8021af016da480100801567001914800c026154003e0801f91000ca080280800455003ff0801460f448004e88c5ec002434480c0028080217d00363c804830e63402520800115068400816406ad38013008000d301d7a880ba08043b502448c8512085295b000040802206b9dc00481c64f4001a613d98001e08004a91fbf1c802808020b1000e4c80020802ba3002e28802ece7f6c00060800a6729e440800e0c185c002208047050011a080320385b4000613b4300040c2abd00012080161b00189c800e5ac9500058080016f08002e7038101003e6f4bec00ae08057d1000f3880de08ba7f900008c824c05f7a4018a0276c0009649ece402780800f670a8fdc80060804261003b388180b9334800040562b0006e080010701a9cc801e0802ccb03aad88034080715d008610801e02e0a4000c08017bf00096c809e02ff8000460801af303b4fc8018,
  0x1591700012080006d08000dfa4a7f5003a0b23f800062c5374000e0800bb768e490801855a86000a8083edd100023081840806e3b002a7880900801145000dc8804808000c70ccf1880320800277008bf480540805cc3000c34802a080d4150003e8802a080020bbb333c809603cf88000c01b0e0003a10899c0024080007f08001cf04f58500d8080e25b00071481e0080d67b0021e4819e08000e92984b880b008045ef03c538804e02ef0c000608016450584f080160800527003c3c82a854572c001e080067f0e77e88016080bdef0006b4802a0a73b80006080023901566c80180802e6f03252c804e085b8a9000060801a0800aab06846480060804a89002f20801803f1d0009008003130bde5081560802e93005ad481f80801b9108ba2c807c0821be100039c83cc02b0740012080e71f000840802005c18000061f9924000408009553732fc8008622d8c002a080194903dbc8800613243c019c9ada540098,
  0x8553ab00002c80a8039f4c001c0801bef179ae4804e08004a300a0b080063ff63c00f801c0c40088045da400a4bcf7ec042008032f3002fa482340dd4ac000c3919dc000a0e1918000806d5e800302e79080004157cb0001e88abd4003608002dd03922880540801c3d025140803c0801aab003f18806208000e5080013d06b86501fe3353d800be0800ae71ae88480a4053ecc00221efd8000380c81d0000608120770001f4801c0809e81000804800c01e4ec002a038be00020080038b19a360802ea298c400184f67ac002c6d7bf4002e16bae0005a0812bd50008c480062527e00054030a0800cecbec2401020802681011a8881ea08036f7004adc8006080035bab9288801a080288100175c806c03716c00220802cff0286f88012080061f03ec4c801801d724009c08008e903a8cc81020802b8d001c088284,
  0x269440003408311bf0000488024084b7910001b0861a0800ffd0fd2dc801e080179f000e60803608009ad00d7ec80cc0801a03022d9c8036080050b00b0f0802408008ef002078800a080aef500429c80060800a85088308806008000df080036d05af7900260908f7d00001c805e020400004808029bf0088508012080138b001c7480800812efb00283c819e4d01b000240800347010f188030080058f17e2c880480800043109b68801c080336b00d9e0803c548c280024080085366cd20808039e060003408005d5097038800608013f9001a7c80120800acf0016688050080149f1271a8804203de1c00360e94e8016008301fd00070883920803ee10004ac81de8793d801ca080003b08001d3044df5005808040b10174fc802a0800047036d808018039ab000680820975000580803c084c98005e0257ac0006080263f090fc0802008000a3039d00804808020b101bcd0801608030fd06f47480065fe6c8005c37048000a615eea400b0,
  0x18ee3c0040083ad8d0003e480180800b1b7dd8c4801a4ff43800f459a21000c808013ff2099e082280a7a10023a0800685006c04802e080006b1e0f00801e04716c001e08000671141f8c0180978e35000018803608002a105d0b48018042aec0014080a46300022480a6080018500c588806608002c528f44c80142dc634000a0800137080016103f0c1000c1453c800600802c35008b08804802aeb8002a08000f108002d7055675003e02f7e8000a0ade8c005a64e840000667dc340030080526d00057c80060800f470278b8801a282454007608733bd00010880180197b800740800bdd01e6708070083db590000f08032080e58500215c819c08147e3002ed4802a08000535ae640800808094e10080308052080136d2261ac806008007731ab83c81200812dd30007d4800608012b91d7f0080aa08002a5886dd4801c031aac003808003df006df4805273a820000e080025f2ee7c48006080095f00c0f8803c,
  0x8002390108b0805203c7ec000608000d3080014b0d6801000208027950015f4802a081a61d000aa880a2080ece70061ac800a1ae0b00038080011b3cdde0804008334130001208060080004708000950fea610432080249b04a34c82f60801381013e108096080280d001e7480e8c01adc002c91bdfc002a08ecfa1000028808208042830035ac80301b3f24002c0800107080013300dce50028080152900c6e48012563ad8000808011ab32916880dc6b9bb000140800b2901d2a880480c41a800940800313046e30800c080080f008ef8801408228950005f0800465d228001408004cf26932080060801c8d002f44806c08011d7004ea480d608008a50633f0808c0801e2f016108837807109802dc080ac09000d9080d2089734000a080159b000b8880120817afd000ec480f82e891401e623b5e8000a96158400420803e230578a0801208028bb06774c8066080023b165210805a0806b590137048062026cd80052080243d005f64802c,
  0x801fe1000c0083e4080232f040a28803c367140007823eb30008c35af38008803e5f8003208006f72dd304800c080d0bd001cdc809c2e90040042080b40b000530802408000d30e49088054081f15900068080d00800f5305ec2081e6400cd4008c0800eb9306af48082c0db48005c08487cd00014080960801fbb00b6bc80180ff034006a080003b04f4708008081e8bd0001008028126d5000482c15a00080085e7a100026082980ec1900128080041b005f60808208d06c00e0310b4c015c0961d5f000014802a1269b0003408003df080096b003af9001e0800b29050a848068020d9400040883ee70001448012460f500044588d78002810001a317a168802c080020900e50085d40806b5f00aba880ce080273701df74805201e3a8001e083543b00060c804e6624c0000255d29c0006244ab0000a08058df002d9c801e080003b0800269060d21002c0800665002f98806c,
  0x81f7ad001248810e0801d950ed42c8032080b1190001b8801608002392764148014086ca6700013c81ea25cc80001a0657a400280800595335c4c80020eefe800b4643d90000a080511700056480080957235000034806a01ae980056080004f4e6a24801814f3bc001c0802b6900402c807421bc2400640805f33019e548074080bc3300052c80cc082b94024004a314002e080006b029928801201a91c002408001392c9154801e0805347013890804e0802e7900656480b64b6f0802582f28b801b408000e91e5370806c617a48002c080d65d001a80811808054fd003b70806e080402500fe54803a0b9a000014595b28003416cf50001e082466b00009c80020800f59009b9080100258f00026044894000c03f32c003008018d701665480224ad678008408385c100030080140802d8902bc8880221552440020094c9b100001480340800ac100edcc80f6,
  0x800aedab28b88048032098001c3eb7a001040479c8003a27aaf40132082349d000240801e0233940006049bd8000e0c401b9000004805408024430371fc80360209f8004e07dec400c00800493009b9c80ee0801b41003cf0808608013192e5794808a62767000240ea638009665d43c00c408007f70be5cc81a0080094d0020e48076376e48002c08015d70cb4b0806a7e5b8c003c112b9c0002281fe001a24f8894019208029110009d8811c0667400030080077300c820803a044e4400362c6d000054080810d000df8802001ca480034080011b00cc30800208059ff00b704801c080b609006a5c80140801fe700089c806c08000830bdbb481d8080067f04f44c803c08004eb014094802a0837aad0000a880aa117494036c03e06c001208013df1051788036080c51d0004548012080309500b608802802ce9802ba080e98f0007dc8016,
  0x8000c508003d70131b5001e14e0880112c1a3dc0024080a52b0012fc820c102f2c00121938a0004c0a9578000c0800655003570804e07d04c000c4cd4840054080af3300413482d8081111700406481b60ed69800761138bc0054081564f000ffc80120800b570096008048020eb00038068300009a080677901ac1c800802acec005a0800cfb0478d8801c08067ab000270800605880c00420468c00072208734001a0807133000c088028078e88000c08045550006c0801202187c003e080147111afe08016080ca7f00039c80361f474801265deba40098bae39c001c080025f0067a4809c0801c3d066054804a08001011d71d880b408001f312512080ac0801b47004ab8840e08be1ab0000248228b309dc0006080028355ec90800e19b8fc0088083c22f0001a48090080247900093c8086088cb80006bd6ac400244c64a4001e,
  0xc6ed00000e08004cf43c094802e080afcf0008e8801807ca58002608038a700325c806608237c50001c080b8817a7003fc046ea803840233d002a00808461000e10805a08000290dd9dc800208006d9892fe8801208014e70139fc80180282c4001201a5a0000a0980ac0074019f24000408267790000cc80621a853800040801d090f2730803808001a50353e080120800ac10ee63c80060c4f300012080ab7300245c803009f0f330000148052080150b264a68803c081400900057081b809acab30000208096089128b000034806c080136d023f1481380806f7d002fec80ca08271c9000cd8801a0800a1f0079048066081e6e3001378803008002ef16d2588058093078006608002b3b7b4848002025b6801385f9c3801f8080009d08000df10d09900dc0800c2f066d20809c9edbb800060804d9500a2e4804808013691d241c802077b63c0040080286100084c807e0800be1227d9080e612c79c0060,
  0x4fd1c0008080016f080019101b8e5007002952c00140804a4500814c84060804db1000348804803727800080e5b28002a124f340024080017b08001e70b9615005e080002b0567608006080149f0013d480240800a210145d4801243987800261afedc00360e93f0009070cf3000ac08098b900025880840800f47000f30801408029c3041d0880240823b730002008040080007f188b808030080019908886080140800443003958805e08018d906c81c813a08017c906fc08806a0802077005b8c800e080359b06480886ee0256440006080a0d9000810800208007518873cc805a02db180048080103f005b4880640819e8b0002a0804259ac0c005a080001d0800251105829000208bc5990000648078536d94001e9425c8007601c22400200ca51c0022080098501fa588086100004733a9cc8024080016100d454801c25827c0048144fb400300ae06c0038080d45f0003f4808208bdd93000018800c,
  0x206640018080422f048ccc80060800a49087210801a3a95bc00121d8628002408001fd07849080ee08014a100381c807e3a3968019ace936c00241aa15400a808092ad00ef2c810e025d9001fc08011d10025088020176b88005808011ef00313880c615c12c0174069bf401740802f83013f2c811008032f90006dc801c229cec006608038e305e758802c0801d53009cb0800c8510d8005e073c74011c0804adb0046fc802a0801a2d1d62d080360801d69005f2c80820810213001020822408002d7035fc881200803e3300093880909ec27800b40802b990034f08042080050b15cf5c803404f5e400240800035080038f231ef5007e080079d00ba6081a002c1a000d6080089b007fa4803608006c5002d188024080071300468080123c97bc001208023a7001068806cd5a5600042080058f03ebec8026082a65b0002b080e29e30ac001e0800bc3007b9080060803167006d148024,
  0xbfd40001608001cf02df548014020e0c003603ab8000280800d21001ad080240e7648002c080be5b0002f080220ad2ec00aa08016f70f8b58801c080028d87c6c0802a06168c001a0ed658003408000b301b7b081805d549000060801253008214800808059e900115480040801e8901178480560800a679ea500807c0800329016548811a0800371006bdc801a0808ba3000820800a08009071edd04803c0478ec000208012df000e90803c080c2ff0064a882560800337024f54804a64af6800d008761410000a88102080429103a3a4828817624400aa404150001e0800065108d84800a0800821071d008038cd88b000dc34e16800ea0607a400de3dd17800141a8e2000660801eef0117a4801e1845c800060806d3f01e3dc800650000027bbf62c13608000b508000e96502150012491490018808018d7002560809c0807217001a688046080f48500038480e00c541c0028,
  0x8065f301517880400804799011568802608008db001f54803a080cd150004c8805a086e05100006c83021fde6002b603a8e4034801cf14000210cbe0001204f924007e0803ae1005fc0802e16d0f40072545700001a08026c9043edc80120801d5d0008c88052080384b002934807808009591a982c8012410e50005a08031d5000b34801208002cf0250f8801e7d9484000e0800fa1001e40811208004ff00759c800668d6f000320800dfd0fe104801c08001071679648060080295d043c8c80020800e4b001450801c0793c8004201c434005608000b3042fb8804008214510000d8800853e6b8003c0800d011a71c08172084859b000234801e08000472929e0800201ec74001803bdec0042381a48013c080281f028d70804a0800c25002f9c801e080127d2ffaa080780830aaf0006508018055580001e12641c01fe40b56803ae1a129c006c044b0c00ea,
  0x8f60c80094080008308003ad041be1018e0e5bd4002402db24002208031f700079880020319ac001cd1562c000c47b40400020800b1183dfa08012080013300e09c803408019810030b48038080042702f624806a0800493074910803029fbb000120292d4000e0bd550007e08007275e4b24800a0803fcd00a6e081da081005d002ab4801a080346303ec3880d008076b7013f98800208001af666854800c080abdd00835c8142081ddeb0000a8809608010af0d1afc8056254860001e08002c500d4bc826e0800517003468837a08004ff00b6fc805a0811ddd000160802a2c348c0090aae744005e09621f7000030803c080065300bd488006080017f09f774806e02bff0005e0803367004cd48080083fd0d0004c4804e08027b9002708800ac3fc24000c080146b04eda480f008004271274c4800c0800aed0095f480380832f210000c4801e0814e5d0003f8800a317d84003c1e23ac00f2080045d06e7088030,
  0x8092c3000e80804c029c880002080038b113b548090628a440024026e6c001e080008b04c7c0801c31072800140802267114ca0804c186dc800300801dc5001548800804044800940803299053b5080b652446402d00801c4b01282c80e4025eec00043abedc001e804e280014c978b0005808099950099c082e208245890001ec803c086055100018c801a08003d7009df080060800ed100c634804023ea6401620800065096300818805c170001e0840ad700015480040804b6d0005f4809c08033d30022ec801e0893280002825e0c003408004c11bdb8480146142640018253f34001e0ea09800180807080046082b36f000aec8012080016f023b68802601b8d4005208004c70133f8803c08064db000690850408024f700d6c880321c53ec007e0801e49168b18807874a92800d294eddc003c080f46300017c8034080187d08a03c80e6,
  0x34b678008c080006104b0808010080ecc90005a080261a65cc001e105878004c080011b08002a504aac1004e0829ec100039c804208003c70c3ae081d0b1538000520801e170103148012080018d0c8da8824e081b77b0000ec8024081a8cf0000bc803c02ae8c0042052718003a2f6c1c009808000b3080015b0240d500be08001853b9f8880241e57300002080014b12b1ec8010080015d00fb6480600800a8100453c8194080102b06b9ec8388080038f00d68c80120928b0001208292c00389f4ccc003006016400240813e31000214814208000f1023af0807a079b7c000a3708d80012080052f104eec8002105ec000060227d400de080218512f45880ea081f0690001ac80fa0801d87036cf08074668f78000c1b8630001008008e9004ad0802a081c891001554801e0800ceb09ab008036d8a2b4004a0298000046505efc001aaf4a4002da2cc3ac0206,
  0x80021d01ddf8800a9f917400081f46b40060045b5c0072080007f0205c0800c7d8b380040044b080018c73ba8000608aa2f7000024801a3173d8003a0850f1d0000e48002a6c34000c657f30400a6c46bd80054080004908000b30b76c10144080802300064880200801ce102243880d808017b3002288803c080167500839080723c58b4005a13bf98004e080640100045480300802fdb000514801208003cb003f38803694ff94000608000c102066080603fd16000ba0803605025c9c80040c3a5c00140809f8f00018480640805d790162cc801a080380b0067c0801611b734001208000839d03508030080017b0800329037e9101a4b2a44801260866f5500002481680800c25013b24804e08001250773d0803e080037100e0b4802a0806ef90004408162080906d0001fc82500800be908666480140952ec3000014808a21d5a0000c08023450013d8808408010fd0fd600800c08003fd00fd588028,
  0x8005772fa788802a05cf8c0012080890b0055008066080018502b36c802e0907a0d0000188084080015d080059f01f1d1000c0800dd334111882240642d000960800a8550db74812a08004c11570508018083a2130000c0803e0800a9908ac2c8010080352d01a34c8036080aca9001038801e081ecaf000624806e0d4b600024aada48001c024c60000e4c08ac003c080047f040ffc810019851c051e083225500007080100800059113970802492dee8000e210d9c000608003e5003ac08078088ffe10000508412080025766f63c808a0800ad90dc0c8808401cd10000c12e358000607c86c004e12d9b0002c081716d0004a8802e080067900926480320804859003d8880180809041000a48802a0800a6f005f0c801e0808ce9000bc880be08009256d2c6c808637bad000a24a342c0190052314011603202000780800b4700871081a803d1a0031e080266500f5dc80621c2020000c,
  0x8001990318c0806208006cd00220480ba029a38018008007f752b718803a2c89a4002a0800f250c30c0800808050e30003708016080112701ee7c800601cfc8003670aed400300259a40072080bef90058088012082f97500096c800808002bd0151e480040802bf3008e148090323a240042080229f0007388074080019127268082d01dace00246463424001c03528c000c08022a300071480fc08012bf189d5c8026085c9cf0000408012082cf5d000884801259b46800400806c770040f88012080175d00b8ec801e08018c109b89880a40802a650020f080880806a87003fc080300800c9d3806a08002080040f008ee480160bbef00084082a48700019880ea08000df01ce9c804a08019fd05edc080b406b6c8000c08000ad0c9340804e21ddbc00e8080063d0665f48038080507700817480a20deb6003ca085696b00009c80c80800a7f002b2480280faa7c001e01f4d0009e08011ef00aec4801e,
  0x5e2d9c0036082793d0001a0801808003970239f080060c92a4002808005990037a480080dde0400340805c47000444801e0803079000de080b008003f519708080a8081bd2b0013308084085cfc50000c8800a2ebef4000c0800e8700c6248014249634007e08006bb00b2188066061e7c003c043e7c00b20800223080052900a831038a0800067180234806e08000e9020ec0806c0803209012ab88376080115902f1b4802c03874c003a08006cd003ed080300801f4b03b7308104080103d007028800a24984c002a080023309cae0800eae4a54000608003d1019bb880700801da70045a880c80873680058995c28002a080003505afe480200807a9b0183dc8006438c5800123d30cc0004073044003008001990d63bc80860880e6d00002081fe06787404b0080011b0800133052aed003608001c907185881900806e930005b8800e5fe33c002801b4d40012080023b080025703c16900148d37400040,
  0x80bf0b00679c80642a39b40054027d5c005c0b8e44000425712400600478bc059c2bf78c001c0802527039ec480ba0821ca10007e0803608000d302496c804a3fbfe00052776b14003001e33c007413ed9c015a080040f33d680808a080c6dd004764809604bcc0016808fc10002008016db0426b0800660160c002a080078b00c130801208056ff0050b4801208001af0800377046f890054071260003c0807e7100a4c8804208984430000c48006080018500ef78804c08061c900a140803c2131f801088a6e2801d408366f7000330806c080481d008c2880d4080159b00371080a209a99c002801989c02b2a17dc80176080222500567480d681db00004808007450a7310806208131cb0003bc804e08002518ee950804608017410014dc802c080201100655c802208049690005888032080060d01ed1c804608003fb038778802c08024f7007460805a0639940030,
  0x800061030cf08002115294001622b8a000060800df3006f54800e082a3b5000728801c08001e705a300804e080c395000924806809c71c005e080142f0112c8805a0805c1d009bac80506bb97c001e0818415000788800405b7400030080223103c1e0804a9e34ac01320800dcd13e36880a808009d9158d888070080003d19e768801209b22eb00000c80a27383900012110214003c08004a907b9548038080018d012e3c8042d0b4c00082080023b4542b4803014424c000608028df001a70801a080106902326c80b20628c800720800d8d3cc564807a08000c50202a080a00811593004e6081521faf1401740950fc02da081309f0002a080ba0820cc300030c80142761040046082607d000528825a083b62700004c80646c1e240014081080500160c800a01c38000380b6a10005ac6dc64000c080125f0b92e4800a142cb00044106b08002408024190007608036,
  0x11041c00160802881012420801242f444000c097007d00000c8062081320001605b80c001a08016d3000c80805e6e520c0072080135701d520801802859000020c6b6c0046080474b005160801203f204000208005cb03cce8804650be840024080004941114482fa189e1000620800a3d00242c83460800fa10086a0830c71b7e8002c08926a70000d0800c0815fc5000968800a01e8c4003206f8e0000601ab94000a140dc00032082e1c50003d480360806b890003d08036080912700019c8016d4b188003208018d11bf904804e0800eb90033288006d9bb44001008761230001a4801802c37c003008016db24456c80440800b1b1b3c1c801208007092110f0805a080cb59002aa481a8080010101f8fc81be1efbf000540814cf500038880101fd5f8003e08027a7007e2c81ce083323300025084fe08041350108c4800408010f300174c800608001fd08003fb0070810078,
  0x8007c300f3e880ac2b6890007a08050ed001394800a08006df04d38880860809de7002024803608166370015d0803c7ef598000c1c216000185799d0010608bf3b300003c81f80800971004be4831208022030672f080aa080151f35fd2c80ac0790d400560800167080034702f7f9002a0935e8100001480d208005b3003200808445ecd800820506c40056180c0800480babf800ac3d5ba0000608008bd0a6704805008010b100815c80720849f87000070802e3663e4007a0806811001180801c1beb38002a080052907220480e40800c8900390c80360801ad50071408074319ad8002a05869c001840d0cc00580801a870404dc819a083d9b5000170804208002951953f4802e02d4500008084821100008083dc0801f4909c018828a17cd5c00fc55a0fc00462743500044080058f018358809008142810014f8800a08008db00a52480a40adbf400820842cf5000198800e,
  0x8016a900d5d4803c0800d692ecffc80160800047080004f040e790218080060703e138837608011390574148038085f303000064804608002ef01a22080540800493139b788024039d50006608005650070d4801408031390009dc81541aa9fc02aead990800069bf89c006c0a8404000a080023919b000800c08009ef00d6f880140850c23000040801c664ff8005680c4f40034080048101ea8c8054080112d001d34801406f1f4002408001010800511036845008e08055ed00f240809e0435bc0004094b9db00000c801e080109d005c40818c0800bb701cbd8830601fb3c0038096c94003c1f138c00120800a491a59d080c043265000700800347004b3080500809a7f004c30808a3939ec000c810f94006c0611fc001c24bde4002c08296c30001dc803008139eb0001f4801c12a8b4007419d2c4001c0801bbf007ee480080800d0f00265c802208198590010b0804e08001df0104948026,
  0x80acf1000384806801d2ac015a08007e108e62080a208008c3039084800c08006d301b81c803808007bb0084bc800c27458c000601b250001807f540003c0e6608001e5274c4000c08ca4c00427b967000300c569000280800b89001bc0825e0807f5b017a6c844ad0fd10018c08cad8007e08059bd02e6ec80380b3984000c0201f400062200a800225acce4003e0f59780022092244004a0282b0003008026530af550801808313b5000160803a080c27d0054b4800c080019108001eb02d93d000e08018df00117880241c7e30001008000b3014910803208002bd0109dc802208024a1003cd8801a0802417025f6c808208000d3124710810e08003cb005c9482ba08006df1807a0807ec44f54001c08001150f8c348044081061f00071c800a7befd0002c081897d0005a880304f836800b2080006107fa94801e7bec88005c0dba400012,
  0xd807400600803445002d6480a80b456c000a11425800020811a1d0037648012080011902455080720801ff30155fc801008877330000e4800c08007376fffcc801804c44c0014080745d01a15c805e0800e6b0045c0806e038b7c00460800233d4b99884e808142b50009c8807e0802b3d01331c839608bbe0002408005e707a5b880060800425097d9c801803847c00228d163800a208005150a286480b48e605c0014030a84000a08000b50bc4308080473ed00004080336b0006d8800c929df0001a8c1cac009408009a903360c802c037534001008241e10002f4802a080017508005090124090014083a51d000640805208001eb1956e481140554ac002abefaa002be0ae7ec004208005a710ae20821608019b10da97c800608df16b0000188090032478001481e1e0003a0800061383cf480d40da0e4002a0800eb1005930800408001670513188056080406701132c804c,
  0x80009701e5e880d2080018508001af02f575003c0213e4002a0b53f8000608244d300012c802a080363701045880304fbd98001472e5c001ec4f095801b00800233033088800a08f3a2d000054807ebff748000c69e0a0000262f1d400060800df303133080460800c61002cc4802a085943b000030802408013af02b1b8802a08015bb0d21a4800e0806ff7007f188046096b640072028f08000c080a6b5002df0800c09a25e500001880380802c2f0056a8802e29037c001804863c0014d7d92c0022080044fadd4b0820a080390102802c801a089ade7000028802a080f7d300164c801601f93800060800097227e14803002a7d4011a0333d80548080036d7aa80880309541d8003022a16800280800fef005e988002080554f00222480520800493253800803c081581d0000a880480800c9107a6b8800e07dd1c0096080f01f00589080824e1a34001a050288001e,
  0x34978001e080049300478c80a6051510007e303c2400720cb55000380800ffd0792a080360f82cc005402227400485d82040136080cd6700729081d4b67e5801b60805189004ac480320809da50002f880540800067080010f050cb1000408003b9009cd8802c0805c33029bf0809c0800577031b58804808006df2508c8803c0825e5f000190803c080abd7004fd8805a080011505308480120800043054bc08010798360010e0800233145224809e08601f90000f8818412624000660800abd14dfe4803e069d8800360827c5b000094809c1cf4ec0078080063d48e4f480f4080013d00faec803c3497640066080014b051e28809e071aa402a0a2af6c0046080b3930004b0803002cc1000b607077400040ecd3c00680975e3700002c801ec95b9000c4019cc80044080083314e6c0820ac6d27400e4080010d01378c81aa080add5000670804008000b5015990803c,
  0x1309f8005a0809da90003e484560ecb98024808222d700009880a0083832d00019882a6081d51b0000b480440800ab524d4bc800c1d405c005e0800d2b00c09080140800ceb42cbf880100800059038748805008000e308000e501c5e9004808004490194a88010080021d037c68801e0800305c0e10c802008018fd00526c800a3a46e800080801c2700383880c008057af0004888046080002507766480621c640800ae29ccfc023249da48003808003f5355fe8800a080011900e75481f4179d64010c08001af017e2c802a85cd70000c434598003861bec80016b3fb14005c0372ec008409ffbc003a026748033e021bb40118c0462c002608009850088908004080015d00ec28803004a778003205ccbc00ba0801723028630801e0bfe54015a3f88e001b20803d2100486480be0dbf00005a080051508006fb00609d00243a046400080800cf70632b4801e,
  0x5d5be4003c0d3034000ab6d4f8000e0804a8f00f40c804c02910c000e08783df0000588102b40fdc0034080292300defc80120807991000ac8805c080015101b500806407ce78006008006df007cc88056096164000a08011fb0012d8805402a0f00002081ee890014b4802808001913743948008143f14000a1db2780006080af75000cb480320a61131000008804e08000a708002bd08a95d00c4083f76100005481d008001f70400e4806a080080f86dc9080ea0995e810000248206038810008a08002cf010a8481e408000b5a68a5c80f2d78c300060b3c270001808002699c41008010125520002c03b3d80030080cdbb000698801c08012c1002fd0805433acf80006080074f0225248008080011b035ca4807002d744001239e05800180804613006bb8801408000ef270d1080a8080017b2b3b80801e0a54240090080621700031c803a28cfb00006095ebd300000c801e,
  0x2bb9c0036369af8002608e555f0000448028080552b00048c800808017e102416c80fcb0a86c000c97e28c001021daf4000208006170177e8803c08006df06575082e20811a4f000eec8598081365b0002048012080059fc645a8805a0bf5a4000e080226703af188028080041b004fc880140a39275000010805a07af14002e0816d27002d00807a08044a5000ddc80880801d4b016fa48054587bbc001e0800b890939d8807a08002930065fc801ea73e18001c080059506fff0803e082365700028c805e4d1378000c080014b00b9a0801208001bb079b3c801e063f000018153db0001a07bd0c000c083e8a900044c80161fb0d8001496cc50003c0800cc700aa68800c3998e0009a0f4584013208ed1e500004884bea70324039a080977f005a78802c04cd00002408016ed03f818803a0801e0b000fcc800e08001f300a0b8801003f798002408005db008040800e,
  0x80be15005d848002349dc80034a2ba3000140781d800280800acf019458801252935c003c02ac3c007821fa8c00241d8014001e0850ae50001f88036abac8c005a0800ddb12a5a8812270a2340070089122300005480300800a310031a480080c551c001208059bd010c908022080092f00390c803c080023908d86480f008003cb080044f0097bd004439513400fa080019104cf6881b2080003d0a0594805808411b50000848122225fa001b484e5f800140801df5054c108016080045d05ccc48062080aa95009ca080d6028d640188080094f001a8c80a008009a31518cc8050080857b0001b4809a66b0d0005005c75000161c0764001201e06000f001a6400054829a28009e185f7400c0056524008e08018710051c0821001faa0002a08000b301731c80540690fc002c086e19b00005c8024ca91ec00780406e40070,
  0x8007ed091808802e08000170cae5480683e6eb4000608003b30072b0800a08005d504a8bc808a08001b1080035500ca690002080008b08000f10737e50022028d400086080004f08002931cb61d0036b2a51800280859a2300004880069e33ac005007a41c001008009f70fd7f480184b702c005a080280300d60881be0805b0f00dbbc807e0820ba500023081b608017ff19a1d481cc0800e5908964c81a617ae8000b40817f51000b18802801b468000c06b79000060800449008a54800c080017f1022dc804a08085b700024881aa08015672fc09c8048084f13f00032c80ac50b95c0060086453100003c8020080077301285c800a080e66300658880240802353000c60801808049b500081080d2080b821004554802013f054005e05a63000360800e7d0cc00c817c024b1401aa04feb80444044ed0008408001f7010b38815c0808dc50018b08028080048b0cd14080720a3948300000c801e53b3200024080ac57005d48801e,
  0x84995b000094806a0800469016b48803e02ea6c0042080187f02c88880900807c73005e78832a080ce0b005aac800a055890001e1fdd0c0048080013d0313d4802c1df92400100800ffb03ce1c80140b59e4002e0b3da8001e080619d001af4807a0800665009008803a03816c00e00800d3d0094dc81cc154ca4006008001a304313480842da8e402ba1f9ff0001e08064490003ac8028080002b0887ac8068080155f000b3c80240800095048f9480220210a800cc080a7ed006cf0800c0826497000258806631335c00021c7828001e12397c001c0549e4005a1b2820005c022798001808018c1012968806ac10284000808004cdb559c48016a3ca8800628a3a94017e0801b550561488134081de15000b8081180800427007830800c080008b08001010e662905d001f69800240cd590002c080015d032ae88030080217d000a28800c028b80000c,
  0x39b2d0001e0807d8f00fdf480300801f7b15c9bc8030262754001e01e698002813c6680020080003d0a9f88800c0803c8900e390802808395ff000120801a080018d0a3664806602ada00018080158300e770800a08f09670000248056026930001c0822d8003c08002f5008a00809c40ab6801d0080a7930053f881d2066d2c019e08003e500d7b883cc080020b00843080a4192688000408008ad7041608092080030104a2ac800a0397f800381ca6d8000c0841a0000a080a6ff006984800608007d3049380800208004430392ec800cb4e9cc005a088eb0003a02ced40032560f680004080d7cb0033f0800e0804c9900c48480060f4d38005a89a8e400040819bb5000dec80e008044bf0007dc8012081e8ff0001b880f408013f905e4a0803258be7402bc0805aa1005a5480320a312000720800577080058f007e3500062f9d70020e2c651400a4,
  0xd2e4f403ca0805d310028b0800208006df89829480121891e80022ab341400140802aeb00488c801e04310000668b2c74004c0816a0b0005dc804e2b7700000248a184001c034284002c08001a301567480463eeda00044061738002208005d53c45e4801408001cf02ec1c801c02406c01d60800eb901ec98815006755801860f013c002e08017230477008006080062b0d094480200803a7901b55c80600801a23023a2c800a0804c0d000a20803ecbaa3400160801ca300be38803c045e4000061aff64003c08005d1715d4c802c08005e72b4edc803a080c293000690801808007bb0036c080420801f39004bb480900801dc500156c80061300b0002a0802acd00a77c835a032c5801b2c573f404ae0805617033b8880300800f43002e688014021ac000765313840014084c06f00004c8040027dec00080a1273d000014803a0800e350efd18802c,
  0x6175c00ba0ba470011e08005db09d49480180803275005cf4802003500c0004113cf400440802ddf00140c8010080069d2f034c8290083f22f0000d4802e080006b0215e8800c21f8a00002080d15d00019c801c0f96cc007a064430008286dc6c00c6080103d0269a080e608002e340c17481b414028c00b64800002d14daec2940800ab5034288813603dbe40062080153704091880040800e876a1820803c0800761219a988014afcf000042b730ec003c080043f0e9e6480b808107f9000b34801434040c0006066fe0001e0810d21002294801e0810b8b0043888016080004927f54c800c15bf7c0006187c08001419b290000a050d5400500561c400480803f59012b9c801c082f7400364314d800560801aa7067c1c80be0802fd10006608174081cbc5000438816a08001eb16208c82bc08154d900153c804208038b700e50880660852ce500003c80bc,
  0x6a5c400280a2f4d500000c806002f694000e080014b011b28805a024ecc003a08002ef2f5530812c080061104387881d60802b33000e9c81021720d8000a0801ead008b44805408003df8257a4803c099b3400e608062d500095881b0081da67000ea8822c066d50006c080010f084d688006080b56f0003248080022724001c182acc00203bf5e4008e08001c9129228803c08047e10018c0800e5b60840084080010f367d9c80129c36880078c6915800600800277064e0880100800013174378802a0800af30160148006082bd8000e02417c001c082293700102c80661a1318010e080030501ad84821208052730103b88016080724300fedc80124bca38011408121d50007b0806003c93001160b3c8c01380802717000e5c82ac277b1400460d9e30003e5426e4004608000c5080049d015e29000208014450027048016021528004a0803c4f00380c8090,
  0x22cd64001a08180950001a8805208f39f500003c800e080016f00a238800408009e300891080c008001bb3e69d0804e8ee56400b6080045511195880540804e0b00cd60806c059618018608068170147dc80b20800ed500fca880aa080185500116c810609d63800d4080074b05b5b0800a08b22bf0000248032080139303ee2880420c2614003c080114700c6ac804e091711b00004082500f67200066080085915864c800c5e890c008c0e103400be0800d011883588182ca61740018454324003a11bf8000241aed5800026aaa0400ee080041903508881c4080003531e890803a0b54c400062648d0006e18cadc0072043070006a1b8e2c01d6c3b6f001bc08014a1001aa8821408023e3002850804a024b74008a080af090022b8805808008ef01c0988062b7391c0004086c87b0001ec8012047bf8000e1b9ea4006406d2b40080,
  0x80142100c2648012082b1d70001e0806e0801dc500f44c801808007cd00d0cc8022088b22f000090800c13eb8800021aee6400766647e8003607782c00300801b25053ed48008080588d005474825008bea35000054827c30450c0146080283102f60880540a7f6000726ddca4006408bdc61000054810e038b68013e050e74004a09d858009c082ee0700055080181fb9a0004e0b699c00c61842c8001c08027b30012008024064ea8000eb641b400180a3edc00120289d80004080035b0225c0801208005ab0513b4800c0800335241194800804b704004e0801ae30f3f9880340802c590024f080c008df8f1000030803c0e9b0800e602287c02bc0806023010bcc83ec020d7c0024080da290002748040080156702a4ec800692b0c8004414dc8000241bcc5800105da4280038028ac8025008041bd0006d8801e,
  0x802ccf0063dc8142086177b0000a8810226205c009809616c02920802a010049b08006c3e70c0014080004351fcc4804208080a5001af8803c180000d080003578c2010060020440000c0807bef000cb8806a080083f03d0448066080044f0800551003c79033650a1bc006654a4d000140a3c61700000880780807973003428801e0800833001bdc80a008005fb016fec802408184f3000a14802ab56b6000485dd6b0001a080062300292c801e082f879000460801c08033a1001ae8806e08725f90000748048080b8190002bc808a5db39800280801b7f00de18800e0802a2500092c8006087c9ab0000d080360800a495c8a84852611e6f8000e02c99c007808023ef01943c81c268a4280120080017500b218809608170870000bc802e080014b067c20800c08016553017b8800e082fb0100019480be080089b0491d080aa58c724001c7ed05c003c08052130003e48060c695c4002c01e764002496fddc0004,
  0x8005c90c8b7480082b5944003a336a68000e08003c706f9c4808a0905b2700002880541d0a20000606bef40016080370706ded880080800f29021958800a08008a5009aec806c080b867001c74800658e0600014080175d004928804e080ad4500b9e4800a0800137036eb8801e0811f8700048c8042080009508003730d9d8900321f7d1c00060332d80004080af6d008fd08048d9ddc00098181f30008a080c301001acc867208082f9002378802a04a1a4002a0807eb900025080640800107b36268804408007cf001d20801e080360500b30c801c08007b5056d9c802c01af3c00ba0809f05002120801c08ac0910000188006025fec002477e85400260800eef3b84c8802e0822f0900011480600843d7b00021c8002648488003408010f3016c8080b02db0e0000ac2d24c004408024dd02ded480469c83280036080ceb700776480320b574b1000008800a0f7f8c004e080025f01add880b6,
  0x195110006a1c80e4002479ec6c001404d1d4007608039bb01c500800e03be2400240801d230a0edc80160802d07046410804a099ddc0090810b840006dab850007e0802135000f148034081704100126c8116080013d0222e080120202e400460850d05000030815e63629c0604082c22b00015c80240a5b1fd00000c800e0427b800be094fec00c022a7cc00621983c8006a418cd4001e08004b101561880125effbc0008177f640016080153d000c188014028db0005a266f8c001608020fb02469080140433e8002408000bf08002570960a1000476e978001a0800be101dac4804808018df105ac4801208019fd02b750800a0cb21400660891f0000208297730000948060080150504c48c80dc080007f1283c4807a080002f6dffa0833008336ef0007008376096badb00000c811605b2c801000800071080008906c1690024080035900b5208012,
  0x80016f0e96b8801215cb94000208005990111d080240800125093968800c0802eb7022a90800c04ffa8000a08340bd00072c8042080368b000f00804a86c6140006081dba30000a0802217709c006c05e314002041906c0018037db40028069864001a0803df30020b080040800d2d03d6688006793f8c007807cf4400600806c77000a1480660a2fc0001e080115900159c804808003a1008a54802408004a319ec54802a080001f0800025a8424900480cc7c8001e080109d002f0480ce0800c251cab108058080001d08002c53324c100483bd7b001563c611400d80803b21002a9c85f4088c3d70000cc805c0ade3c0012087c47d000070808a0aa4c400220800dc7004ed8800e080051105fc54802a2836d80022033654003203f6e000300806db7003040804c0800b110013f8804a02bd8c00c40800b2d0d0bb4801408012af00901c801e0d30d800100800bfb013458802c,
  0x1a8e50000a47805c006c08098f90007d48030c00b3400360800ef90bb428801408004ff04f6908004080151f001ff8801802b878009e08a124004608025810011d080660806c7300dca4802410e534000271a3680040080020900dd28803c1044c000080823471000650802e96983401fa081ee0069a6997ec0050434a940022080009708000a704efd900180800a1306b2f880b001a9380054080103900133080760801b050404348048080060d04074c800c04730400361a7ff0003e08002d7042b448028080666100b61c806c080065304f5fc80140486a4006a0802f4500aa7080143603b8000a080834d00867c803808061c70074cc8012080036d5cfde0800c08021dd000c08805a0804f2501138c80340800fd90010ec802619d6600028063e70005408038ff001d2880e402ad200488080dae7006e90802808002bd08008a500648105d26e8dec001c0885ea70000b48036,
  0x8008e9001f4080760f5f1c002a08016bd005280801e0860b8d0000b4809008291d9000264801a082bccf000230808259a90c00de08514db000090807a081e50b000664804e10000253a2e20c030080098980aac08064080004f164a18804808c2441000018800c08230750003f080140805b790008c88018080014b08004630180e900660800fa10849f480a00804d9b000a8c800c098fa1b00000c8122059b90004c0429a800fe08022a3002b6c808eb9b320068c08001e729ba0880521c371c000608006f12494c8803c087e89b00006080062210c400320800b150035b0802e403a94006208011ab0078d08022125c04001e1e24f000300800295007ad080026adbcc002a0802bf90005688022080419300060c8084049fd4004a03e7e80004081cf0003e02597c001801da04001c0801b830dc98c8006a98780004a07b9ec00160814e730000c08090080043f007b60802a16f9a4000e,
  0x80010108004eb0154990198080038b06dd5880260829db9000a04805acaf8e8001ecc661c002e080b9e700963080680801d71000d408042216bbc0028080122902748c800608000a708001e717cbe100200802291023ce0800c08558550001588030080007f08000c706485900240704200018082670002e02502c005c080074501b6ac802a080102100195880e2080026900a07480fec63ef80070080035f0084d88132061b84013e0802cb3033df880ce0800a39002024809408003370399b48026080160f008728801608b99770000248168d38d5c02ea08705310001a88024080c137000da0801e14557c0006080002f080007f29dc6900160fbfac0006080148d0019e0805c080092b1e2af8800c56bd9000de18c41c005e028b480006ad90ac00060817549000b408002021a7c0046082616b0001b0805a0263dc000808002f500634c80166978c00038083004900007082766d56ec039001f84c01c2,
  0x8010210027b481080800d69003a44801e080c2d5003f0080180805d3d0034b08020080079f7507908028080095fbf0940803001d9a000560a612c0016246a08000e080016f0313648082087e580014080526d02b940801808012d10017f0804008058bd000bd0833e16b65c014a16160003e40801fb51763d8807c0801e13012e40803c080d34300055880240809e5f000d8080660802fb30a602c803c08019330099fc805a25f0f8002c2aa07000b42bf178003c0801d35160610801005037000360801c3d00621c803613303800020801bc5003b9c804808007bb024d648058080157d000dd4800c541524004410336c0130080009d01d2748012071df000440800c9508b1c880580801bef0310c88006080f7910017c4803008013c302d59480088328f4003a025ba80092bdb48c00220846fe700006080720b253c016e08038650017a0802a080011908001510260ad03660877800354,
  0x804f85000c68801c294fc00024440e680006080082700531c801e05eb3000cc08525d1000048803c4f686000568d3fbc0022060ff0001e3d81740096b223d80038080a53b002bb881e40805e8b00201081bc0881d7300013880302a1368003035fa18001408faa1700001080060945f400400362ac002a259950005008015430052d0800a08029e301325480540802753001dac8008080f1b70052c4801c0800bf50b7d2c805c080037103574480d00bc46c00f210e2b0001c080003d05c2388086093bec00300800b5d0140ec804cc49f7400ba0471c0001a08000fb08001b10126c5020a0b40ef700000881662f2e840320080392f067bc4802a08070bb0017d880521fe2dc001a09ca40007808000ad08000e30b5e51003a08004eb016cbc806008043a9001f44802608a8e75000070801e0240dc004276be9000c4026328001a55ca6c0004,
  0x47ef80008087d55b00002880520d98fc003008001bb16b9e480140af21c003c1db58c00340800d85008eec802602b5200028080002b572d30805c08001df00abc8800c08003f502ea00800476dc2800380804b770003f8801c080c005000db0800c080df010001088042080003b14efec80b60d100800b40800e170063e0820a02207c00042bf2540084080026b08002f901d9ad019a0801087002af8807c08005e7057330820c9f4dd800fa01d1fc0050663ff4000a105a50003e32cabc000a080011b4b21c08054080092b0c8e6880560801c190586c48004b1e3dc000697b5580014080038f004ab080a2437adc01c808049df013e8c800a066d38001e08025cf015dbc801a23cac8004c01dc40009e080280300dff4801eabcb48025208038ff0020548052949500006008000350800053a97f41000c08046270017b8803c0800859030330802a080025f6227348032,
  0x25350c002013448c0208080df670041ac818e0802be707b998803c0892f001b0080f751000170801208008ad025f04803a0807907011328800e4c028c002281985800ce08004bd04c6c4801c05c694000cbe85640026041d80002e0662040050082a7ed000b0c801009493d10000248008782d4c00100620dc004a0802351001820808e080e8db0010ec80e6080b07b0012b880400bf8f800329768c4011e0800e3b00121880f608028df000654803037713c04380a079cd00000c809208010bb001028810e137ce40012929a08001c08099c70012c0801208005510035f4803c0238a4002c08004fd1bcd7c806408003cb1770cc80141250a40042080010d29ee6880220800b51050d3c805ca3678400120800233016fd8803001fe28006c0800137056f8080283d34100398082c61d000200837e08805f1000124802808007273e81c480127baa700084,
  0x801bc50009fc802c08012df08a844802a5b18f0004610872c001e1221180044080065b01228080f02cdb60016008006c588d2e08320082545f0000a080e808061ff001650830e161fec00040802cdb000c3c8056287000001c023778000c081cf37000090803208007eb096aac800419a8bc002a0802c87055b90805408003354ce978801a1d78740076085ed8001ebd093c005c0df4bc001e041de8014e16620c000e080159102584080d80e305000600802113003c50812656504c00cc080d92500496c8004080878f004a1c805c1be12c00040800d3f088b9c8074084529900041c80222249e80018080147532ad3880069bd684000c0803a03001fa4809608014b70080e8800e08027e30006dc848608144250002908096bee4240010085c91b000054802a061350003c0800251b38d28801e080c59b0006548018c7fb9c00121775e8005a,
  0x8001d3059080805808002810be230801e11081400080801505015d3c805a0800bcb0019108054083761b000068800c030130008808005db00d20080480816465000450804408001f309d918800a136e24014c1fdc8400120800abd096938803c54eb600046080116900120c80620bbe1000480f5140000a0abcfc00360802329014340803874cc50003c0806f610021e88046098ae4007a01cdd80010552b880032081f5d900022c8034080001f080004381287500d40805f0900dfcc80a87c96c402ca080467b008ba08010202ec002c00800ab5010c4080223c3dd4009634551000542d03d8005a080008b08000c701ef9d001a08004070046c081ea031e3c00660800ddb00ae608036a99e9c002456b65c002a01c6f8002a064cec001a0886587000050800408005cf0033d8805608578d50000dc800a08006f1033d3880fe08000d308002f50904cd0006080046901a2c08022,
  0x3096c031a08075a10198f88360526c88001608004fd014424801208006fb009798801a0ef02c012c049cc4004603b2b0006e08023b1010aec80120803941000e3080060800b152187ec800c10b9a4009a4e6a6800742c6870002259f88c001235f7d80024457ec00036080728f0002ac803877186c0004afa904002a080d5c1000b5880240fe4c00012080051703273c800c0802149038e14800e0805d7900044884ae560a6c0066069fc0046e9ed4ec00d445fefc000c0dacfc003403032400085d39ec006a681678000208005e702cac4802a,
]

theorem S0 : RSFrame.seg 52065439000000 52065439997194 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510104110100044554045100145144010515114005504051451100010444501004115451004155001104111544014104105104044011444014014104140445100504544054015015144504001540114441144540114011501144100414004011504155144000014040111115114154140455454555555504555045515545544515555555455554505555105555145551515545555544055154115555555504455115155554555545155455554514554555545555555555515555555545555155545155555555545155555551155155555555555155555555555555555555555555155555555545515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065438991808 0x0 D0 7630 = true := by decide +kernel

theorem F : RSFrame.finOK 52065439000000 52065440000000 52065439997194 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510104110100044554045100145144010515114005504051451100010444501004115451004155001104111544014104105104044011444014014104140445100504544054015015144504001540114441144540114011501144100414004011504155144000014040111115114154140455454555555504555045515545544515555555455554505555105555145551515545555544055154115555555504455115155554555545155455554514554555545555555555515555555545555155545155555555545155555551155155555555555155555555555555555555555555155555555545515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065439 * 1000000 ≤ n → n < 52065440 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065439000000 52065438991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065439 <= b) (hhi : b < 52065440) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065439 52065440 RSData.cov b hb hlo hhi
