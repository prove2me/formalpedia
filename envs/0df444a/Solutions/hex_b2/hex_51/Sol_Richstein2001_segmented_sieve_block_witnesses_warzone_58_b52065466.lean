-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065466
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:42.721626+00:00
-- url     : https://prove2.me/submissions/5b3a2849-6c0e-4b4b-8a21-241f9f76538b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065466. Every even n in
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
  0x1c32c8001ea0b26c002a09b8e8025c04abb0003008008f948843080966c77340038080804700238480160800a7b002c888026132484002864473c002a043b48001e080033b026e44800e080480b000d00805e08017b9024774806e08080a5000b98802215d404005c080032b05c1648006455f6000668c0da4003a2af8a000fe3f907c001c08001331b90fc823c080202901a7f4811203b19001b248518c01f24193f8021a26733c0020080d4dd004ed480480259dc0016080031d005a18800e4c51ac000c03463400220800dff0b60a080300800aed068d00807408003f50049d880060809de70009a48040080069d00ad1c80d8080235101bccc80060809e530004b080680801cc9001f0080180d5ad0000a0d84a4002008002e70c100c8018894fd4002eacfcb00036080015b30542480084107f4001008002b38b7844962e,
  0xaf094002203712800b008025b1000808800413e4e001dc053f08028608062510006cc806875c4640022384af800e010e218000a080926b000774800c081ad190007d4802407164c000e7bcb08019e0818cdf00113c80ae0a06a000780809a91000dd0807004cad00024231b580014474e60005208022e501ca1c80d81bec040356080187d0098e080161bbd3c005409e94c00b620c1a00054080249b010cb8805411a9b000285d1e000098080214f005e10807008018d11942b08030080124746f05080665d1cbc021808001f7019a448018099134006c08771970000dc816832c56c0034999bc400320eb99000060801da502cb54800408caab3000024800c08008c30068ac8012080390100066080300800be904fec080840cd69801740808ed30094b083e607c48c019c0800d8700e1548026a49e000024,
  0x801369006e6c80421361c8008a08005d510c7d4800a0465c000240887eff0000a8800c08001b10b5c2080c208003ad21ff4480c6082036b0000d080d8038ba0011a0ee03403221b85980188c10af8004e08019490077b4806c080010719495c80280800c9104b3fc802a0800e0901b600803c1383d80048080188f231138802608012473da9fc804c08049b5027534805a080022d00876080de0800ec3198e1c804a1132900076080018510f1f480ba04bf30005c087f211000028825245b344012605b8b801c20800a61251e3c827c2ea42c0036080015d08009ad00af6100c4030828006003dba80066080115f17b05c801a080f8ef0001788004081c97f000090805a1fadb40002447ad800543d4bd00010080049d21675080600800445a71cf080480a200000624d0a440004080139312f0cc8114080098f0630248144d10b44013a0805fd500fa30801002c2b00032,
  0x3016400180800529070834804c082d91d00072c83440803cd10058ac8544080049308006170052ed004a08178cd0002f0801c08002bd600c48804a08003f100dbbc80100306240012081605b003180804a53a53c000608001190142a080240801dc5001628800401cf50000e1cd44c00600452d40004080885100612c801a3bb678000c08035bf04c9a080fa08001a5179f94805a085fab50001688066a49db400080592cc0030a3ec7c00784e2f84007c072bf4000c5d2a24010a3d9028005a080020b04f4fc808e0802329020e98801a04f2c4038ecea0480158a6773800a2080038b22385c80460831d69000108808a0a78ec002a02aa20006203926c002e10344000a2080aca9001be481fe11ee00000c092218900001880500f7e28002aa6b0c4002e062b38002c0804bbb00074080065c7efc00d2087ed810000508012,
  0x75be80018080031300c2e8809cb847f0001803f3600014082598d000088806c08031b10009a080840800bb70130e880460799ec00060805d410012c0800c0800355036348806c5ceb30003008130eb001710801a0800449080adc80224997b8000c08001a30a9ce0802a10125c00120800647009d0880540339c000300800ce367de2080662e20e40108413c34002a6b4450001e0809851003624800e0806109000508800479aa30007a05693c010208002d706c5c8805439bbf0034602682c027802d22c00060802a010012388010083316900088880185530f802002a69f8014a0a246e3000014803c315394000a74605800120841b910000cc80020802acd09e4d080180800f4700e0e0808204538400061707f000900800029160d10806e12571c001008000531a106c804a08005a704ffa08022080ab01000c0c80a20800b29031f38800e,
  0x5f4744002008000c5045d1c80120816cc700058080ac28b1f80036568314001205cb3800120a41b400f208013810012b0801c0262c8007208001b100999c8024080c64f000294803c01cb24014a09312000f808068870004d08028345d2002d60800fef27c8f48222084d3cb0002d0801809054001020f8f9400380a40b40024080c8d5001f34805a080ffc7002410802408004fd210958801808008e9003fc880040816add002790809608153fd000114803208a2d4f000040801e08001370232dc800424d6d400020801d99000e98801c0809af30072c0805a080264b00651c80069378000066080003d09a77c806208028db08d430800cc1ef08012608243890011b4813205b01804bc080065b0272508240045b9000540800f4f0022b8804c047850000c08001199771d8803608040bd05a1748038080037308b7cc800a34e4c8003e18fc4c0028080042d0095f48012,
  0x801ec102635c8012062ea801f808009ad175808836603838c01b6d25ae0000a0a8eeb700000c804408030a302ce0c801e08a73e7000028805e1717bc0060080094f0021fc803015de6c003c0801a8700f894807e0800bcf4b2ef8800608000b509a68c80c608012cd0f2fa08048080051b00d4d0800808003b9022dc080102ddfe000a80b0010006208011151264fc802802565c004a42bde800100800557002e6880182e5738004e09a1c400260254900034a11e88001a714824001e2f5ee800780809cd7003c688040045c480030080018d225a38817a0843bf500008481680806ff500068482720536e0000608000e30b336c80d208002b3cf7970800a03f0fc003e08020e7046ae080ba083b9230000748018103654002a080028d066178803c553f3000640472080032019e2c00220800f17001200802c07a758001c0800b030bc43080c6,
  0x88c39b00002880540803aa9002590809a08015d7063edc80f24451d802160aed4c01ae08002f907e15080140198580150080003b3038d8801c08101bf0059d0803264799c0036080662900110080101a57a0000c092b08004a09205dd0000448004af974c003e086d7c3000050800416ebb8004e169f7400c60804289002580802ac67bb400080800b2d00d73c82a60358d0016230449c005881045c003008007f73e721c800c7beea4005a08008c31837b0803208b866d00001480123c27580070080006d1471988012024174021e071f48007608067e501d1cc80a20801bef0037c8821608148550001d4801ab8ad580034080010701c7d0800839c2e000345250d800a801cea8000e08000b5251374804208156bf0001b8802a2a46ac00a00ff264000c080332b073e3c800e1d0bc0002e08018a7003ccc804e4f62d8006e,
  0x8226b1000418805e0802a65001e6c801a091618f000038802e099354001e01f4a00036080085d00849c806023add4002a080771d0092a080243d58e8007807f7b8003219e46c00040801951054f0c801e1326c000020804fcf0088b4803c05938c0184029d840384ba213c00ba08006d30b76c08038381b900036080035f00638c800608019991ae888801008094b5003b8882a6080021d0186fc813825605c0002605b7800240800f29331b10802e08008cb001d9480080800cc700901c802a0a26df9000010805a08087a100b0448012358e580034084144d00009080080801cf90020208066612dac0036084ee8700012880360803c7101cae4807e0800641566d80804008001bb1e6c008014080353b000718801608013df0031a4803608006fb05afc08074bf0d58001206b2fc001608b5d0300001880560807faf0027c48040080269b06fc9c827608000c708001b1065251009c08003f100f2588050,
  0x801c2d0697f4801c0800e2f00405c80f608017f500dbc0803c082b50100013880a22719ec00540804ce100075c802622db1000420935f8900002c80280f479400ba080599f0077e880501b02080004080062b0038a080182537700038079d80008201e1ec01ce081420036631a4fc003c08000fb4853dc800208013d901eb38800608003fb0321948036515960002e080244300654c800e0471680024082e4fb0000e081500800a676010c080a8075010003a87201c003608007f70be1108056ca664c005208012bf00c240802a3f90b400260807e410075a08210080063d002a8081f2080919d005ca4801891da7c0010080328d07aba4801e1004d6b0003f080060542dc0006089f4d3000078804a0807c810163848216ae89f803728190ac003675bbe8002849e078000608001afbfe10480da556378005a080b0470090348070080d6a500012c800e,
  0x12699c0086080089b0259108112080aa4700168c800c0807ded000bc480300800d0f00450c80140806e150030dc8078080283f00748c80be3f90c0015e086bbe70000948148087e7f30000b4810478053c017252591800a405c14000280800aed0032d08044215078001208003290472ac80460807115009ee88086226d54004c059e5c00660f9528002a08007bb003924809e0809f730001888006080036d0b33148078080268f000754808e0804c9300b22081e008066b90010e0804ea8ebec000e08015670025d8805a080011b08001b100fa3500460800d21827c58808a049d7c00aa08007b58174008070062be00026080d93900139c804e0218f801bc08001910800257046e41033602534c003a08207ef000660801e080006508000df03ef4d001a08000ad08000c701d9b1009a08001b70800287011b150056080016f00e9f080041336c8002a0aa82c005a07f38001be08092f300a7e4800c66787c007814d44c000c,
  0x801c13007ea4804e0945b4d000020800a0802b8d0147cc807208013f900238881ca08025e10071d4822824bce4000c6a92c400ba08029f30115a880040b7f30000808c4bdd000020801003edc0002408da08006e258b24007608000bf08000e304e5110026080092b035494801e01fc48005e08000e525eb4c8072039f4800680813bb3002c18807075f858010801e55802900835d350000988096a904bc002e05e92000321000065165814808e121f2000b630efd4000408072d70099b48096231d80002070904000340736f8009801d57801501649c8028c1a67f000800801ca31380d08034080026b00feb8800208006fd0054348022080062f34f1408006080094f0059ac8026090a48003c05dc70008a0c0bd4000a10ed980102080004708000e35c3905002a08011ab0294f0810808005d1002ca080680807fed00bb9081080308000142,
  0x8000bf050334802608006a1021010800a081ed8d0000e4804808001510800199086ed500a208205ab0016688038794158004662376c01ee03955000340807393000af880ea080091d0eca0c80747fd8b40006095f600012a98d6c00d250cba801300b0e98005c47ce40010208067ab016934812c0800c6d00ed8c8064080137b0097bc8038080279d023fcc8088080078b4ae47c80b40517a4003808013690637f4800439c51c001a0801d09000ed8804603654c00c2081b77b000a48805e3466d404080800eed064e24804411e6fc001002f214001a08001857f2dd080940800713002838801e08214c001e084e99d00003080240800301037968802601c814002e080006b0f8c40800208005930080fc8052130cc801100733b800d0080480b016d88824008002f900f67880240805cbf0007b080180800c250dbd2080060e8524002c0800c7301292c80ba0ae5680006,
  0x8012fd014c84802e128568002c0918edf000010800a09dbdd500000c800e03be60002808027ef0017d080ae08029e304784480380b050c0186083a915000268808e17235c001e080008308000a712dc21002a12990c00266ae140000a41cbd4000205550800b408800d1000040804e01c64c007c0812337000114821608018d9005d008182080055103158c8094081b011000da481e8080020b01246c81e408000a306c41480320802159067c58804c080060dcc36c0806e06bc9c001808005d1015cf4802835f094000e0841191000098800608006232a8e0c804c08007b501101c802a08005170684908042080007f080011b103015000e08427cd0000d0804e0800209387d7c809aba37200206080a9eb008284813c08000ef212454801e6a7b2002900802cef0279808010080003b2f21a08008204dd0000a094d57700002480920812b990028a8804e085b0a500002c802408dbb8300001c804610efd8001a08085630001e4804c,
  0x80694701821c8008080812f01336c804e080074b373768813206dcfc019802cb6c025829ffb401a208006fb3a33b0801412edc8001c054c3000021d02cc00409ce3dc00542d5d9c000c05fc1c004e01cbf0001808005cf009ae0803e0800e7d02c3d48054088f24f0000bc80de08005d114e1008232068a54002a06955800b40803a6d0076e0800808349af00017080480db14000100259e000a4108328033a0a196400120802a250b19c0819a0800ae70016cc820e080496d0003f080ec0312b8000c080166f056500801008000ef18462080200e29a0003ad7f904000e0800d4f002410807608077d5000384802c080268100202c802208002870800337029689002a093fe4002c056c74000408030ef003654809c080027747be0c806e0800b5100344080400800f47012cc080380805413013270836408001cf023bc881400800c25795d788024080e0030028c0807e,
  0x80591b00120480040802e2d00579c80380803217001c54802a080023300fb90800c39fa8800b42869100012080ad0500094c80a03f56c400663f23a0001208123fb002f94800e048920002e080004308000e908a3550002322d8000a60805d6d008bbc80b00800443368c54810c0800529011c7c803803847c01da08011a101695880de082e9a9000574802208008512755f8801e0917ac0002caacd8008a08125e70002b482d60805afd00c11880124ee444001c10d844002a08014450025c8804e1713e4001808005ab00327c8056080cd3f0005f0814a0e908401060808ca7002970804e08030010009248018083565f0000cc808c08111b300234480040819481000b3480a208001390916e08072029814008c08af01b00004c8058130c5c00420800035080012505445100243e647802480804121000e4880400800dd30181088008081fe5b0002088094060ba000143c3c38000c080b983003b60808e,
  0x78030001e02de3400021071500010081394f0002d080129b7aa4003c088f5d30000548018a3935c004243cbc001620805c1d01c38c80b0118804000a08005fb08b548802008002950b6fa88642080014b08c4bc80a06593f4000c05589c00060800ed50659a0804e2a6dec005a08005d100eeb0814004ac5000362f95b400120803f9101bd00800a08000c508002770bb74d007a0802987005c68801002cd48000208015c5001aa4801208002ab02c1d0800c082a9e90003e88036419a0400461ff3e0001e08049e1002f4c8042363120003c08079a300f70880a20835b490003e4822e080006108003e50543a90054364aa000080800277069bf080603a3fd0003c190828003c2f8120002e08004c119632c802c08003010800653004b4d00540800623004154817e581688032a31e0b4019e175c98002c0802d4d001b20800608003fd3bc2c480180390740024,
  0x2b8b88000c0802acd0020a0803208002ef0232fc805a08042dd007ca880c4047f4001080863869000150800e0800e9b00182c800a10de80001890f8100066080078d05b17c811c16b52c00ae0800529002cf081fc080097708d2e881ce19cd4c02f60800fb3001310821a0800209036804802a08c5d97000078804e083cf2f0001bc80060803cdd025d40803808009a300df70802a07e0340070080009503bb74805008000a30dc4d4803c0801231010754806a08003f15070308080bb97f0001e0a4c84002e1828c8004208a96c004a1f370000362128c400183a4da400a006186c00bc11c90c03f60a6c4000721fcbac00600800829608f8c804c1d4a5c0054080704f005ea4800e080085903c4c0801008010e7209be08032242b7c00600804a0f01133c8046073b90007a0800eed0ae67c80120800e71024568801c0813391000120801403bd280004,
  0x42268002e080748d017b1480c808001af00febc8172080032b06649887c208003f5020b74809610b7680006161a0c0020092bb40012375758000c37bc40001008003ad0c216080180800b991804508026044a5c0018529a840004082923300008480540800ceb01353c803e0ebf88001029c598000c1df7f0000808012cd0028008016083834500024c803c7474ec00300800c77005ba4800e080074b497fe08012080658d0007fc8048082eaa100077c814408002cf05e424801e080069d6cc368805408017f301ea4080600800151c3b6008462bb2074036008003b900d3e480f0a95be4006a025c38002a0813d81000c3c804e0800f07016ff880081c21e800102a5e08001e0b4ffc0006033ea0004e0826beb00080480020800fa71c4e40801c091d76900001880a2080006d080025123931d0018080011b080016107f6ed0006080042d080059900769900260800e95001ae48004080288100eb74801e,
  0x802653007fcc801e08003713d6150807c080caed0007c8801a0807a9f00556c808e0800083080044f01f339006e080033d018934801202b8e80084080083304ff60806408009c79e2fc8802a080af57001d04804e08026ad0008e88036080050b01479c80060805e07001ef081040832f590003e8800a033fcc0044038ee40016080315d00fd208062052e4c000a08001af067698801a3278cc00300801e2b0080ec819208013670404b081ea0268bc063e0802ae3084400801607a7b400061e3d6800c0121b18003803e938000c0801085084940801c086fea1000048805c1922b0001208001b708001cd00e2ad000608053470020e0808208004b115a7f480320fe798000408042d3012030803204245400720873d8700003880100e542800487d8db8005c0a9a8000065d6fa4000a086b20006e170c2c0036083dac90002788034080060d040530801208005ad0035c480501d9cfc00d2,
  0x8015172b87588018025298004e0805ca700123480b835b94400360807cf7006780803e08096fb000bcc803c0806367000604801c026004001410666c002208092410039788006080033d018b7c802457d254002402e824003c134e44000e080a5df00021880889df5a8012c288cf0006206e32c000407620c083c66871c002225cf680008080064900f0e8800610955c00043f8514002008034f1000b7480240280dc005e0800281006ba0800e05f0a4002e082b519000c18800808146f50032d8801608073c10072b4804408002d706bc8c800cc10544001e0814b19000c70805e080188f000ad4805a57e0a00158d3efb000100804b850030f08078042f600038080003508005d1043b11004c3360a8000c23268000980a17b0023803e8e004940803c85000e08806a0de2c400122412c0006828f8100042,
  0x554f400381a502400045335d400240812ddf002ab48044080560f00038c802e08004e1022aa080060385ec000608001f3202e48801ecc0024000c0803c530008948002099e1f10000108088083bc7b0001e0807a392284007e0484100268052f20000808012310024b0805aaabfac002a025cb804fc0fde30006608003010e655c801a080135707ab3080600818451001570807213741c00540806d0d01d56c806008017770017bc80220801c81003a8080607914c000146eae68000a08007d39c3f3c8006080ea35003ca88032844f4c00301306f400480800f6718d48c80648035ec001804fc5c000e08017b90e8b5080480800095055880800603be84000408008bd21ce34800608001e701c02080fe0805b19000d1c879208002874bd9c0802ad56f5c00460800e7500552080260804efb00a414806a08001f308003b3029ac1000c0800869a6dad880661c6f44001a,
  0x800b47080838805c080b465000190804608002e301a3c480320800295017de080e8080115f48147080500802cff00b870801602badc001e0800277050aa8804e0814c6f0004448066080062f08a96080300800eed00108080c0080012500d5008068080038b0418d0801e0805d0b0008a4803408127390018248066082fba50005408084027078003208039bf000e548006080467f0005c8821a08029bf003dd486800909dc001e1ae7d800486ceee8001013e4f8004408000b50ae9e08010080067f06be80801e07e5c40042080002f156e408012080070902150480140800f25001ccc8048080010708001eb0aabf5002a0800e5d06503080160808bff0039fc807e581358000c03555000420801ebb0262a4800208003df019ca880401eea78000650cae4006c08142190001ec80fe08140dd00018880ba0803605000d9c82760851ce900005880a20962f41000014836608000e901614881920804c21007c54802e18b83800540800fa3004ad08006,
  0x91944f00002480b40801025002fac817c62bb2c001008015650222e48006080013d08004bd01c3e101fe10712400ae04231800140697a00042115f94009018ee7c00420ec108011a26f7c4011407ff7c0384091aaf100001c802a89f300003a0802f4500050480d2080044308007790061990002080193300922c80220818e87000360805608006bb16bee4c02808010c1000d5c80300649a4000e082f683000478802e2948f4003248510800ba0800853001d1480241e107c004608002bd7bc5a080a208010930146648050080011b053efc81e603b2700006080335b00b1348006063f88000a08027ef00c4a4806c03be2c002406bc1c003c080e789000ad4801e08004cd887a308018080ae9d000240802010000296298008048080ea5f003290800aba1584062008009ad029cd4801c62a42c004207a2e00018080063d5d9690803601e0cc007802a3540006,
  0x8089d1003f0c804401c95400281b5a3c050408009890054b483f0080092332a744800823d70c0016686c580002093461100003480600608b4003c197c2c00a2080035b0078c880ca97b8f40002081108700071080040803ae500226880320b6ca400340800119080075100e40d003c08022a30d866c80542ca84c0056080004308001fd11891100360801d23120d0c80180800b29023a2c800a1e39c000020420f400c601c69000480893c950000a081680837700198064760000a0d56b40006bdbe80001808006230064b0830e5ad4bc0378080274d07534c803608000c50182f8800c08044fb000ac080780806e9301ded0801ca887a8008408000470550b0806007dcd0001e080042503f264805a080097157c7e0801e08025810d79c480265098280018080d7fb0057888058080386f0133f8800c6f8d6000663ce4cc00367259b8001a0802f7508245c8004,
  0x23bc1000120802429110bfc80220959a49000018802c080226703dd3083ba08020ff00d39480ee06a0e0017c2283c801181262b800a8082429b000648801422ff0000ac08001e705bab8800e0800209276de48018082201b0008ec801e025420009c2c5b88000608395d1000064801c0800d4f0350c48006080373f007fc8803c08016ed0022e08080080139f3df0a080b2080091d0204cc80148244ac001814fbe4001208000d30e83c0802e080243d030ce482280803cc70300fc81bc080052926e11c8522095058001809cba4f000018803e080715100ded4804c0800779002cc480140e513c00401ac9dc00440801d3901da3480244fc7a400061bbd50008202435400740802db5001dec801eab30380030081e6d90003f880180802f57003ad8801c0875a00002082347f0004cc802408015d723ce4c80c0019d0c003c03c7e4001608001a3848f7080380820497000340808e,
  0x2b934002269cd38001e080134500bea480660801da50030c080300817a1d00012080d808007d3002910800e0305e4009004f37c007e438538019c080669500c6c080020800709399d1c803a1a4618002c08c570000a08072670006e4801a08451e7000398801e625cdc000c02e834007008e2e9700002481d6080014b080033d00bd590168129688035857a3c800480804a8103dbd88024080014b08001750170d100d4080215b0025588082722f7c00c20800c9d0410c0804010a340007e4607dc0038151ea4002a0800e35278c008016b1f7bc0042082f7310000f0800c080049d04de38803009a5d80026d66544002e080015189fa908042816d5c005c13aedc001e0808cad000ae8802e01b54c001e08008f9491160801e0800bcf15720c8074080120d00400c801222f3880084100b500042080076d01430c80700be2cc010e085d53f0000308050,
  0x8262610002f080485aa0a00034afe558000608009590f5e1480500801039046aa4803608003c7040160811404eb7800060800463006224805808017f3002acc80a80800133013a4c805020e84c00662be500062a07d014015c2ac8cc001602d7f8004e0803f6700372c802c1d3ca4000ac19ec0004e080031d4943dc80140821540016083febf00039080480800c830723c080140b18043000008801c0801a3f0019e0800c055bd80072703c5c00540fab840032080700f0040b8800a080063d02f34c8024080008908001250383dd011c28646c003a080335b01ca70801e7a56d40068080db310004ac803c30ba8c01500801c270aef74801c08065ff01929c8002080d7a1000eb080702fa0900042081b25700072c80020825e530005788028080007f060018800e0fc02c004c0804229007bfc8080080481303593c818c089868f0000ac821a080107b0085f880c63171e401d0,
  0x80059f06ca20800808055b70047508052024144000c0800e3b0048cc80380801af31923ec803c080bf890052cc800a08a94bd000018808403a2f0019a0416a401ba0800761002bf885ca02211c004a08fa70f0000408016080e44900297c801408047350018ec80360800b1b02ed0080280802ec3086370808c03212800100800617097f688002cb83340010080c065002d24801408013ed2788c4802a91b6080018080e537000f0880b4a252c0001ecafebc0004029d6c00140800e7d37a48c80c008071c9002ecc8012080023b08002cf0515f10010080172305f010808a0800af125ed2c800c080017b0bebe4801e08079cd00595880900800ab5038d7880149f3b6000d201f654005a7e5f7802040a0400002444fd680478080189d00289880120ce85c00420efd6000660801d1b009aec809e080fabd00026880040f5df0000608006df008ba480145001c400520809f230079688044,
  0x8f6e80026172144003c02b2ec0060080061f01e32c8016150d3801c40800c31004e8080100605a0000c08013af138918802c080014b01e670802e0c419400b60800fef0181e88046121314002020c6540040407ba4008c19885c00524633e00032b1c75400541bc43c009408483df00044480300801fa5000a1480680cb554900000480a60800115011df0800208aa59f00009480464fbba0001e080094dbf283c8092332f8000900800427b8b220802e04c8e4073e08045610297d8800c480570000608006530564b4805c631b34015c080538f033bbc8012080260b0ea230802e8ba334001e620b68003001c5a8000605eb54002cb2606c007e08000a701fa38804c1ef36000aa291c8c0028084300900017480361b0f90007a5e423c0012080259f00c308805ec7f37400240800f4d002f04802a,
  0x8003050490508026080017f080048b00c22d008a08015170034d080b89d22a00008044b70000a1696ec00c61455f000360802d6503fbac800801cd5c00460800f59366828808c0fecb00016082afd90001ec839c07da9c017c0e3a4c001e08031390499b88016296db4000e058d50003021b39000e80800059221100821cad09b8002608010871b11e4803c555274004e084ea310000c8800c08002d70102d0801e08233ab00013c80642714dc001e1a03d0001e0801cb50015848032029e30005a080eb3f0004dc807e0801d1b005bc081240800a57016968800c0805b970002a08044080094d004b28802a080035b3cbf8c807e080474d0044688046db0a8c0074b1cb740274080022d635b44800208059b1008488801e0800cb90465ec8040041f04002c08003f1011ee4808410249c005e080146f3161d0800e080050b00dcc4800a01dee0000c4719780528,
  0x8000b3080020901ed7500027ee320002a191ca4003a0800557052a58801219dea4002497f0140006080035504812080147005f800040812e69003870801a02185400c6588b50000a080599902da5c801408008db00b9748138080321d018d1c81c6060cd803200871771000038828e02ad6c011a340eb8004008000e309ee3880380800b650282f8809608016bd1d6c6c803408002ab39f00c800c080028d08004a300d4350038badd6c009408017e91059848018c84684005661a9c80016080139103fcb4800208002510800259055059002408094670002e080044b38e8008c0800ae50308c0801c0875280018080f2090014b8801a6dedf4005a080033d008b10806c5bb3b80282b6222c00180801079005374810008045f500560484c4080010d0172b4800a0801ec70a129880120807e790092c480180800d3d02b134801a080746b0016c0801e146dbc002a01f8b0001c020b680024,
  0x8009a9001834802e080080f188fe8806008008051b4cf8808c0802bf3007160806c08258f100026882c80840180086080177b0ececc80cc1cc99400340800e1701cd4c8024040f740050080197900a03c802a08006fd01e0d0802a02864c00220800191024a38800c08000b55d5700801808065a100abf08050047750018408bee41000018818e05071c000c081447300059c806c0bbc24009401c86c00c011e7ac002c0811557001564801e7c1c20006002ada0005a0806b5700bf2c804e08018a70013f08046080013908001cf05bb3d002aa10c70000c0adb68001e16611c003003807c006e66dbe000c008002570a0b208046c7ee6400aa4000002c7b4f0c7ae0827857000234800c088d1190000b4806e080189d0ff370801c071a18000e029d94005808235130008ac800e082554100017080300800a57002b908082091683300002480020801c130014988010080ef80012,
  0x8035dd020f1480420801c9903a988813609ba57d00000c84643c7c64003c053824024608004551ba18080180802063000a70801008001f7017130807408001eb00d5e881624b676c006a08000c1166e30802a01a0640012080745d0099488018080017f080033b0127f9007208202c30014348018080023907e65480020800a85085e70803a080d7ad004ddc80320802a73010af8807e0811e3d00199c80542fb8d4011408079af00082480840800061027de4801c08d4399000024801ea5dcb000b6170e6c003a080036d005850802a35f55c000ca1aa1401a008048190056e4825008001b1a06734840a2d2ed00022180edc002aba0888000808001fd08003b90085b9002408000b508002d70ac0a100040801f39002e08802c3e7140005803a4d0004821a80000080f1270004e06888400180c6e3d1000004801e080391d0006f880a009873f900001880f6080059f08006fb00278500b40808eaf007a7c807a0800a7506bc608066,
  0x49734015808038b7047bdc81b0d8dafc0252080a421000448800a081b16300159c80840e02a40014080006d080009743d745008a0801543150940802402ac68007227d334002208001250800293021db10002084effd00014c802808010210b385c8036091a1000540807fc30003a88012080005908004b1099265003c080c4cf00030c802605ab00004c0802dc700b6e8808c04a090001e0800a7b01333c8058057444011a08009590a78b0818608005d528efe4827c08002a1008afc8468080184300696c80140286c4007e3ce9f8002412a570000c0805aef001ad880ac084f0fd00018080087b81b0000c0802593009208802e0801b4702dc6c8008080144d015b84803c1842340018250bbc005a9bb490001c0802d9d075288807a27b92c002e08003f10044b8807808007270056e880780807ba900166880cc08b5300002080b051001714801c0865ad9000054802a080007f5cc700803808002f9638170802a,
  0x8039ef001c4c80942a6714057272382000b408bfa3d000068801c08006a11ee1c0807808054110003908042a6bdbc003208002090dc598804c0813451000cf0807e34c95c0012d989300048080103d00d020800e08003d10092fc809aab8fd000020de56c00180816eaf0002ec8006080010104e4d08004092f2ab000018806c0800dc93a9e3080120d46ac0044021a6c00a2173a40003008000c70d5860808822755002ea08c7dbd00001481482b88ac002a48cee801340802e19032830826e02a0e401bc0803ad5006f0c80380f86ec00360c6400003cda1ec8001c08018d7046cb08006080362301805480cc08018370099e4801408004190042ac8016081092b002e98806e083abef00038c804c081aa8f001fa4803208000b304ee80803608a721900007c801c080433304461c808c0801159001f34803c08003b304a8f480307e460401a20810e070006d8814c132a9001a2,
  0x38324001608000c723ac18808c0c131000f003e510011a0eff5c002e0981c0000e0c2618b000004807612d0f80074022e1000b401cf1800820802a73008904800e035798004604a5a400326a95e80064080035b599d30809e24cebc00406364d4001e01d7d800424f455c008409062400a2080074f05b21880c6080d12f00054c803e07cac0002871d390038c0a3178003a36c50400660800833154c388032310f340064c0dddc0044088f540198080fe09002c8c809a0800e7d06a98080740a4822b00000880be02cd9c002a0844e2d00034880303ce058001408033cb00d7c0809c08083b100512880ea1f4a34002a0803f65004ba0801808000e301bb90804608079cf0004d4804a01da500046943adc002a08003c7013bf08110103c1000821e633c00240800f6b0010bc802c,
  0x8005172689788124080103f513bd0806e0801de119efd4817a07ee00026a0800d1f0197d480d2080052f006508801808007510bdfc880100800067035da88006080d3430011048050034a3c00360800ffb002ae080640800d8d002718803634ebf4001208008e100a488803234f1fc00de080153d045068803408001912d53408018080082305bfb0801a080c31300036480580800c1100255c80300802e2d007d64803c080023900819c804808002931f542c806c3359dc0102080368b00577883740802b33004a0080341558f80050083745d000598804c08445370001e0809801bf1000c609ace4b0000148028080078b584274808a26154000680801ab1017950814808000c50800101013561000e08012b501af14801c031adc00de08f37000540efce80104080de3b0004a08046080c551000204800208028df002210800a06aa040026a42af0002e721a340032080227f0010f0812605517403040869c6b0000b48014,
  0x19a3c00163fbe6800307ca8f800a8080615700031880d4080440b0404c08034080377500073880140808867000350802a4a1a0c00ae19a680002a080030196eac48046cccea0004e080006d03068480a44f183c005808026b307d51483ae07fd700198470b800216080080f026f1c800e54c9e8000c6d65a0007608000a709e7548084080080500bc3480020801d350095788064080017f02ad208038080130705ef7080ac05e6c8003208047a50007e48012294e5000ac080201b0fb748806296a01c00060820e3300056880060802f4505ce7c801e149ba00070080092b11ba40800c080ca9f000768801a20fbac001e081b475000a2880b4080050b00c0d0803408003e5115ba880b63a2ee4001ea847c0003c67ea8800be355224000822b34400060800c9d004a30800c08004810706e88018027a58002829cf2800a815355802d8,
  0x807277002f04801a01e6100034026688002c0804ce100281080360841a6d0004e480063a89b8003c743c000042080059f29b33c801e9ab64000480805149002950800c08021d70009f8849004a0580210080094f352cf880680811ca5002948802e08c1a0b00003c80020891e370000588048367408004c08430000144fc6a80028080049304a5388020080352d0011388028ce725800d4c8405000249eb58800540382a000600822d690000a0808208002bd0c6cb4808608248b9000e90805e06936c000c080a651000294803608205ff000270806e08018c702872c80100eedf4002a08044c903960081040800407010d1880e2081f86100165c805a0800305016380800e080055d008b5481020802f0b00b720801e0801cb51bdf6481ec08024df012bcc80c445a40403920804be301cea0815008029bf004c0080100317a0008a080509f00222c800c06957c0012051e700026,
  0x1be130000808010fd0bfde080283300f0001e0295ec001806d76400320aae00001e4cd42c003c1a0f6c001e02f9f000de086071f00011c804207cb50001608050b70005c4800c080279b0095ac804e0820af10001b0836208343a900027484e608e4193000020803a67938c004401d8ac001e4c14c8000c08015d701405080286e76c0005c2b6598003406b0a0001208076550114b48050080024b251e7c802e2de280005c0817ea90009888022081f5230004bc801808041bd0006b4803608033eb009978804e08001750a4d6c80120808be1001368804aaa7c1400280a16c4002a08e2637000030801a0d79ec005e049500003230169c002206b088018c080051b2d1d408170081c1390001a080ca08004a9af157483300319d4006c0828c61000e34805a0802fe70461a080c01cdd60009003b04001bca8c5880072,
  0x811cc500030c805008006410cca9c809008004e1b2a5b4809c155eb4003a080642b00e508801419d360000a0801993010df48002052a0800fc7709f006d8081268b000fe0801267583c00100abb66100000c8054086177b0002348066081895f0013f8803624eafc019a0804fa9003848804808001cd40f80880160c3d44000201ad980004169bc0003e4de23400220800137d34d00805401c5d800060800463164a84804208078ad00b0b880540891421000120800e0f4784001608003290e6b688036080161516826480a80d4f4c0002080073701a0488046025cbc00060800773002580800c08037c9006e58808a08001b700cf6c8080064edc004808a36cf00006482ac0802e3902479c8348080107b00140c819e08af1ad0000208160192c6000ae08d307b000024804a8647100010069b70001e08112b7000444805a01c4a0003c0800e6b6801a880785314080024,
  0x8060df00a43880cc0801c2d00197080040dd3e8000209925d1000014846c083b01b00054c80020800c0b003268801c080109319fc50800c17f928001e08004bd009a2c801a2379b8008e03b63400e61227a0002a02dc04000a01fb7800120803661000a5c80200894eef0000c4800a08006790117008038080038b0a9d30801e03ce740028080808f00021c809026f0c4001e6059b8008a4cba8c00d48204bc001e0808461000290806c08000f1b28f8880302cc978000a0801327002ae4801e09ee08021e0800101017434801e0812371000d1081000800fbb01ab50801a02b1540136087812b000030837808dec6b000060822e080083303000c8126080827b002838800802d478000a53da440002080ad45006b50800a297384004e1e5ee000121d5fec0014080728f00355c808a0311c0000c0808ac100d7c8807c0800b15074a30802c0812125003c688052,
  0x8051b900078c801408015bb003c74800c08006653bf0e4806409dbcc000805494c00061d3bf000600801e2f0043f080460804a81037d1c800e7ddd28005408003ad0f3800804804da700018080f8f90005c0801e080114701a854800610004eb015e18802e080015100ea9c801814a234005a08b3fff000018803612afbc00961607a00038051f10000a080069d0cd5cc80d2395bf8015e9969a4024402739c00e001c77402a4080079f052fa4820408005cf09810c804a08011a7046db080180894a590000e080180804ded005990801206764c0034080d0ab00384c804e082a0a7000078800c0801aab0201f080422dd74c006064b834002c080416500a20480360813297000178803a199f74005a026ac000840800b5717e66880262c752c00ae0d033000300cdf90003a080009d080016126cba5006e08007e13cad2082e804e0b00154080240b00e74880b0,
  0x808b0700152080480800943244cf080100801fb5017070800c08002816dedf8801e0808db5000e04808c08020e701b40c8034556cbc009008002659dca648036080c2a700333080501346300006080aed10011a482e00804de100159c81522acd000006080083300383c80e801e924002a0801a11032970805a0800a6f0064d480442fbd2c0294080008901c4e4812c233d2c0058080013d029094801a142330001e080040f01222c804608004450800685007039002c08062a500daf0801e08008bd001ce4803419b48c000e080275f050b10802e0871f2300003c814a080f5210001e0800c080bfcf00a338805008024b505a368821a0802c1700099c820a08003550eca608032084be2f00007c800a01f7b800080800dc7008ae8802204f2fc00ea18354000742d0b7800b208000830a998c81a0080135700384480f4080024b00672c805640dae000600b0a2000fa077eec004e080003b3260d080b649a84c0058,
  0x6fedc00660803cdd00ad28800ccc1fe0003008001196e9580800808275b1000230803a194dfc00560800557004690800a06438c009c25f65c008a080048103afb0803e080047f006b6c808a080017f0800265020961007c08b86490000188330080d981001ff882dc080161b008250802a01d9f400c810f1ec008ed27fb001be08240e9000604808409331e700002c8006080006502ec40800c34a2880004080016f0c8520801402b888000a3e856c000e0803c4f00047880042c8740002a08208010003cc80300967c7100000c801205359800800804133006e98801e2a54440022093010b000018820608139d500017c801e0800be1007ee081f808001eb01c5b0815a0800e7100c59480d416913c010e0801c8d00201880165128ec0038036e840034080232903054c803e081be290005d8801c080007f094c80803c05ecf800600804483002028802c0801d230010f080345654e80134,
  0x80436900da948072080075701080080620806e81005834802824633c00085a58cc00660b405000520800071983a6c807403236c0052080ba41003de0801808001cd01a19080ec1db898005408033f1000a90803008004a3027df081422ae3ac006c0fd59c015c475d4c02966cc2f00064039438027e08007094ecadc80760199e000200ad0200096080015b010ff480280800dbd22f59c80020711e00016086c8650000248012080015d044a90804412c6b8003a726234007a08000a7080011b05faa1001608028d5006c6c805612b888000a4c731c00960804955026fb8800e08023c50035a480b4080273708f6bc80ba189c70000c081aa4d0000c880640800565152610809803e8c0019844cb9001ce08d1ac100001c802a0802b6f000b60804c080085d00ac08819a07a24c008418a30400ba06e30800ba0dc634000a2773500006,
  0x81770100027c806008014e70404f4802a125ef8004808019db00f048802a0800a6100645c8086271588014201fdc400f8080f0cb0000ec8040080683f00054c806208021e905f5a081c6080032b00c30c80aa434e40005408001192024f88036080010702196480a608006fd074520800c080329f004d58800203dd84003a8abb50008c180000dc04b58800421ab90004e080817d002d9c80420800107b57c70808c08002ab0382a8819008007b500b6b881a063cb9800300da918008a080045d08005150095ed00a8033f1402160806f17002978818c0f18d0000408008dd01e6488030080361100ddb8804a08001c902ae6c807676f51800ba08011830801b4801804de5c0044080138100ab2c80704fe84c0038080083f129d94801086d4d4007810ffbc00ea1e99d80138080011508002cf0125e900265653ac00ae080648d0002f0811a080af570061ac814e08001cf007ce080fe080c5fb00326c8100,
  0xac905f000008800c080014b54ff10803a080ae5900015c80020809d9700039880b210c77c000226db30004808015490155808052080c827008a54801e0823ff9000120801a0800ffb009934801608016cf0a3ec0807a17716400040805cf9004a94809601a8f8000c6009000048331b9000660821617000114801e08003df219a9880089e9a28000c03b6c0001c09098af000018800c080024b00d47080800802f4d004270826e08116f300462c82e20b3550004e08007f70491c4809627dc38002008002e708003f5006d2900601757d8006404884000e610f0b400d804bd64021c08103ed00083c80221308180048080001d107ef880142b0cf000460adfac0014080392f00157c804623cdf00014080103d006ce880700955f8006c080042505d1b08050b5685000f00800a21024e508162082294500068c823e08f70f900003080a408cea0500008880160316bc0030,
  0x1b1078001c080017b04cf20806004abe0003e08d69400300896e630000ec811a0a3b1000a8a796000004099776b000018801a086d08b0000c48022080002906498080302b3fe0001e080094301f11c8036336c78001e080b345001944803008002ab0acf8c8062026188024408000430478b0825a027a54002e153780002c08006490665788064178aa0017a03159c01760cd58001b41bfa0800480801de1023868800c08cc700014061258003008023590bc0f8802e080001113169480322a137800047351200062899cd40030daf294009c01cb0400a00807f3d014bd4812c0841ac50000cc810ea990500056291e54000a1df9700044b5a9d8018c080038bd014b08382080151f00777c80386637fc000402e9ec012e0a0f58005407f9d00048084ffaf0000a08184080188f0286f880c8,
  0x2ee9000180800c950036c08044080047f044d68800a0800e1d06f7d4801808023ad00372c803c20a74400060629d0001e04ddb4008a01f3e00042082399b00126c80443d624400760801df51ab5a8804e081987100213c80420801fff002ec88114080d3930001e0832c0800bcb0298b883004703380136945da4000e082b9a9000100800434a478004a0806c31005434801633f1c8001808001e70db8e8800c07a2b000201efc1000480b1820002289cab400fe1836e00006280f9c0024080032901eb74801002fae40012213828004205a0cc0018080065b0046bc802408003d10d5ef4802611db00001e08df36700002c8016080011908aa3880329e6cbc00248072e4004e0803191000a9080ac038ec8004a1c453c033c9ceb0c017e17391000540dbbb80380730688006a0800773121e0c800e,
  0x6ffe540190080e17100117c801838cf4c01022bd13001b84c8e200030080006d080007f0df641002405c8180040084e60700004880602d67f8001208007db025ac4803c080f8ab00081c80260a4bf0003408054710002e8800808001bb4da9b880780800dbd1083088022c15b1c0018080008308000bf09a7c500ae080c46f00832882540800a7b00b75080d8080052900404080f60801aa700eccc8450083601300029c804c1000029210714801e5b4460005cc066680034081a93f0020408006144b640072080ef71005430800e0e29f40016063fd8000c1e795000320800ac11c9acc803408046e50054fc80120800fe9027900808408002334128a880620800971003e14808202abd000503fda30001c085c155000078802c08369850001008006080535d011b0c80343014f400c868793400dc0bbdf4006c4caf0400660802a8b002ca0803c080013d0ed978804431e5200058,
  0x80e40100034c812056d4f4003c0815adf0001dc808208020ab0197a082d604b4d40188aeee940048080750700038c800a080124746ff80806c287238004a4114fc002e2190a8000208066d10034ac804205de5000240801b3706c0b8801026ae5800b6080066507b07c80d80800da372bb9c82a025ee3c018a0800883077f5880140800ffb07bfb0804613c86c0036081956b0011e88002081e5c000c9e5654001c080004308004e10dd43d002a01bed0000205b18c004008005a700a14c807403a1d4017a080092b002650824c5b0798017a080044f18bbb4806a080565f02487080360803ba70020348038aaf324009c0806403002e54807606e430002a0801069001d4c805a081725b001c98803c08000bf07daf0808405da68008c0808eff0006d0802804e4e0000202840c00d60800f590016b0800e085ea03000044821414802c008c468dc401f8,
  0x800065026f38805408006a30160a08022080008b02d06c800c0ace8cb00000c808c080069d0036bc806a08000ef05f2088194056c5002f808000f1080013308cc41023608103e50003348018080078b006df48018044a7c001093efdc007e145758003c08001f308002cf00c8a1002a10c8b4001e0823597000570802a07971c000e0800abd1d79e080c003dd6000701b93000024084e5ad00019880d2080031d02c8d48018116784006205c9e0004e08000ad052a3c801e08264f10001d88018156758006408001eb0625b0809802056000901cb200008e080759100021c80082545e4000c01eadc0012126428008408005150dddb0812408017d50fd4b883e4080026500af80801408019cf0037188010080139d008bc880740ecd10006c0213c80052284a24002a080a09d00df8080020800af300197c802208029d70130c8800c0800f070032a08044028238005e30d9a40020,
  0x800b650daa1c800c080067f030d0c80223ad7d8019e0c264c0210080039713095c85ac0800d790688d4803008003fb0d7f6480142ca7f40064da406c00080843d890001dc803c080024101083480540805e3100179c810608000b3015c7880e4080b495003bd08008584c60003a080004f043734801e08003291f6fb08050c0b650001e08053fb000de48006411e38003c1affb0009002c99000460800c2575d6d4803c0803509002b2c805a27f168003e11e9b4003c08001670191cc82caa7741003b208004cf0049d48122971738001c0801979013e30801e033a5c000c08480290000b480660801d4b0028b0800c0de9a8005608001a35b732c80120800d1301f468807c2360d0005c4d4728001e080020906496c803c11c47c004e1525a800460b63ac017a0800827066cd880b60b2ec4008865dfe4007404483c004ed9e95800c0,
  0x8000c1238ed8801e0411b400600801bd90023c480060a773000063f04bc0002080155f0c4a80804215dbec0018080484700363480160801a2d0811e0801e27ec04001ea9cd280036096bdc00325e9418002208036af001b9c80380274e4000ac9f390004808002ab01a4008002080134301ffe4807008209c300009c80080800a857b40f4800a08005cf007fc8802601db64003471634c000808170d5000154800a08256670001e0800c318f4800b608077c50001dc8036080de4d001370803c0806c91002318800a082401f00075c803c0acb2b300000c802a0804091015b5880a808000b30179e8819a080060d1c0114804208146e90000b080242196980046080441700201c8078081d7f1000e4c800c080401b00069c801e702468005c2629000060080031d016940801c0800a6100559880a230df2c000c1af634000808017d519972c8058080150500414c800e0803f5f040030801e,
  0x800eef05023480041691dc00560800e210b1d88804c0802be700c7b0800c3bd6180030a86678007a08043cf001f3c802408052450005e4802e08002f5703ce080300800067ab0780800c08564a30001f88038081159d00129880040800fb3038df0815c60c3480008081574f00048880821e99fc009008268190007a480240806e950039e4868608013df07d4b081620803c9700f1b48022080076101a178800c050910011090a450000a08065a10217ec801a232b2800540802ec1000b808034080349d002ef8802414d750006e0802543017494800c6a1adc001093f744000e04762000480803b2d005b70807601ec9c000606076800242ab850006c6cd3680024080023b11aff080ae080bff3000da48002080f88100251080060800295031d6c804e0801c2d004bb8806a089bbb10000cc817c2d5e6c005e0dae2000aa119c3c07807cf37c002808002cf0701948072,
  0x8007f76b875880f8080d1570026d880420801aab14656480c647f698006c080c6f10094c0805e07d39400320808e8d00392080f00619c0009a080420500630c8038081ab810000ac80d6080041b00bf10813a13e44c0094080ea8900021c804e08007ed2b3368800e26b6ac019803f05c00660800dab0279e082860801f4900db6c802a11d3c0020a08002bd00adc48012080c0d7003b88803ea01d64002e489ed0000208000a308004490173a5007c080313900e034801a1565800004095118001e09233c10000248032080b0cf000ff8801e3d549400601a2f0c001c479964003e0b411800900800a9305f9f880540801ff30012a085b804b970006c2cad58000c2f1100007e1e551c0036086a580006704014005e01b1b0004e08442ab00012c813a242240008a088cc8900007480300800ceb3ba9d4801c08005290343ec805408000c5066ec48098,
  0x199da8001602511c0062204068001c08005fb00b580802c085312b000058803a2b1fc400e402a81c0006082e343000120804e0510e400620800161017980804e0809bb1002264805a080038f014810805212fad4002c0800a1f0f60dc80760801c5516543880da39f72401026010f00246080ea4d0008fc814a08003710a11d0803a0801fff00ed3c806e08005ad00382081aa08006ad074fb4808a080e6d50010a8808208017090011ac80380800af30e7124805e082016d0000d8801e0801ead1968b480f08f59a40012080185502bdb880685ea6a80004081da5f00075080241482a8000e9a894400348c382c015609160800aa304444001008405400ae10324804622f07e400120811cb9002640800c08026f50102d88072080015105091c804804d63400260864b800480802ee701cb38800cb02940002a080166d05e6ac80600800083024f2c800a,
  0x92789c007608017411ced50804806cc6000148a1378001608010af0115ec80ec484d9c001c0801279001a4c8098080080f0082dc800a8f0958004e08063f5000444807e08012370614a080185bc7d0002a2decf4005008316930002448034080040701eeac805cb8626400182e0cb4009608036ad002f00824a1ea7c402121ab04800f02b2e18024c4d5d300046230e8c007a0803db500043080e40863e4b00003880822013240006292998001e9ffcb4002a080460900232880300804dd70002e8800c080011920dff080500351100016242d2400620236e0000a080bd9d009b6480360800dc70152a0800e080191b162184800a0dc710002c0801cf305712881fe1dda7c007e08007450066a0823a082e1230003648336080020b00be00801e3ec204000408000e9058a048012083d735000108802a119724007e08005656d96388050,
  0x806467001a30803a080121f0312cc8026080f7f10020b0800408019330015d88024080141b3315c0804a080d03d0001ac800a08009f50087d8801e8b9f8c003c588b7c000cbb5ffc0006080129700a8c080480818f6d000990802a063fcc00860808ab50002b0841e0806f6101086c838aaf71000020080e8eb00104080b8080101f05e050802c0801433092d98806408002d751be508050331bd00006225a6c00400d1424002c21d46c006c089bfc00482e76cc0052109260005402c0e80002080018508008a500a94d003c0800101080010d0684350004c75c6c0006080737f015108802c03d390004c08004fd009d08800c08006cd00cba08014080026b07c568809606affc000a743148007a07528c024c1c961c00e80802bbd0155648018080163d0a335c804a1ad45800460800fad07a22c80bc080016f080060700c29d04600809ff50029f4802c0351bc00180802f4d0004e48018,
  0x800f5b001e9880700ccfd801342448a002520805387019dcc840c0216cc002cd0dd7c0024080017f02b1a48006082cb310002c8801c3d560000080802113000eb0809a0800257325644802c0800b9b003bd480040f561c007ad92f0800581ae63800980807295009458807c0c033000c21eef54004c67c98c000c080033b1c479c802a178b7800480b46780044080f535000b5080160803991002d6c804208002410800443008ac1006c2f7318001804c578015c08053fb00078080260a33640084aa6dec057653f2400018080036d005590813208052ff00056c81fe1b2030009a08004250800871003f9d0012080049304fc68803c08003770178e080023746fc001208005f3003778803407dd30002408008ad31ef18800e08045ef00190c807608013eb001e008012b032ec0032080109300cec880181105b8002e09362400061814a00008,
  0x805fa100369c812e1b3428000c082abdb0003e0801e08681a100002c80180802fab00151c802205a8d0005c2dfd58004c08037a903ab60803608046c702553c80500801a51000914808208007c30120f0804273aba4014008008ef013024802202db880006298d1c005c08018c706b87c808e08012410177d8807e080002f04c37480180801b3100471c800801d534003c080153d01df2c8030080029305899481ba04c9e000200802089000ca08532185c34006e05e9600054a95c58000c0c7e200046c0d80c007207455000242e04280014080017b097900807c0800bcf29c058800e0824fdd0000c4800cb902e4003a089fa0002a0800e8f0dbf2480c808001373dab1c80520c9228002408015cd0737708020080159700cfd0806c42d2280160080057704bd988098035cd800ca04bccc002c08005811dcbc4803408008f500675c801890d4ac000e,
  0xf882c017c0802c0900058c83c409e3c9d00000c80244155b400020230a800341b99c0007808007cd0062d0801847dea00006080386f05736c8014081884007201eaa8002803ea7800029f1ce40012081413d0000b0805a93e96c001806f6ac002805a864003211aa28002e0835dfb00009c80549d2b94019a080474d002a40821c35b8280148080b2490007f881580801a05000b9880c60802f51003824820406a634000608005810082b8805e08009230032ac80420817035000198800608523c00ae080b005009f0080d8082335f0000f080480801eef0255c08024080d4f9000d088020080055d00791880120a40bc000c0299b4001c23ca54003e07271800224f55dc00c208001911a4380807c08086f50108488006311964005408004d504c9bc80480529ec003220f5a0001002db4000c60801a11003fb48570,
  0x80019916293086480805a17000540803e0801ff3008954800a24e31000382000005cab74080ccac37d80022080534700ec1c802a0800de504e75080ea080c655000e04800607fad0004408027c1002a88809004622800b41d70a0001c0869fc5000168800249be8c00420462e0004008044a1020ca0803c080503500d93880500800617012aa8801e08010bb00286c8052080121d0293b8807402990000a83932b002be080933d000974810e08003b905a5c8830a138edc00c201a480003a0800029091b548012d90758001a674c0c00280802231002e44805604a588001208622a90000ec802e36181800081ed5b801061aa954001808096c10010ec802a3957d8000874e408009a08180a900177c803805163400220801d870549608012080044937779c80128b9008002c0801e710abb0081aa1e84ac00b404bfbc00104203e400d8,
  0x66180003c5799d80008080a15300171880dc0800655082a40803808024af01693080de080d2a300049c81d8080020b11514c807e57c0180048080050b377508802a081f6250001d4800215d7800300088f573000080804e08009e3001c34806407632c005409855c0006080326f0008e8800c01a730000202441c0018020dc4000aa2fc780078047e0800021709e400ac5ae72400060334b000666d40ac035c08e071100001482dc080246700279480280801ef70efacc801208011c345e70080180d6050000e08004a300365c801e16fee8007c02d48000120825e110000b480ae36300000ba1534d401922e24980146080204d002dd480360424300006080037303a6dc80160800a610271c8801e1f728c000e08002230188e0801208043570003bc806a08004490033a8801a090bfc009408036b9002cdc80080803139003a3480d6,
  0x80025f3f54a880440801915001cf08004b07bb80024080008925fb60804ab5b82400060801223013640807008001b102c6a08036080e4a9000504807e0801a9300223880260800e21002a8c807e061190002211ab4c000675db60001e090bdf30000548030150564007a0802b2700ea708036100006108a454800a080004708001f7198e1100140800d810087b881a402d86000280805c770018f0818c0eefc801aa08012bf07452c808c080069d0035fc82ce0806c2b005fd081b2080085300200c808a0803ed701245880cc12faa00018080031309bf30808204f554000c631974004e0800125031db880489a0d58001471f0c0001c08000e3031608801a292e1400548657240072644578001c201cf000360800101080027701ccd500320802359030ec081208d8c000132082379b0012c48156080019908004e1017391003408004ff00b898803009d008003665db0400060800dcd0037508018,
  0x8024d90080408032021514004e0837dfb000040804e080ca550010cc804008002c5005c648290071d0400462da578012c080022308003f502b3e1000e1d85f400121c46e000125dae440052080eac700259880422b0fbc003e08017ff0841488036080028707b0048004080788b000edc804a0801931002c50801c08003b35c221880f80cb4c8022001ad480150080015d0800209058ff900ec05a2f0007e08001b10ee994814a0b392000c60801c9900ad44801628ea3800e66ec8dc00221ae998001e0800d2b02d894807408044650156bc80901c517c00540457240010080079d1cccd480e476c824000c0803383016074801808000e30a661480685dc1e400f608000a701ca808028080bbf9001470800e27fdfc043608028f70190c8828a947dac00640439a4004e080002f0965d0801808000ad042c008074080321d03d588802a0800dc91f2fd48018151754002e,
  0x8001e700c3a08070080018513b4808048080007f06777080363233940042080095f005400805604ff4c01b60824db10005688004080263f000a208012080009508001cf072205003002c4cc000c41fab4003e080018d0863d88010080031300493880de0338c4002a08001390dda78806c08003730cd8c0807a2e6dec006c0805e7500413c81a815edb40032080276b002a40809a064fa4000638cd0000420800761001fa4802a051fa800140800f2504fc00804c080dbcd000138801e0802a8900054c802a3cc198001e08f73c00980800b9918b8f4809c0802a55002204822c080024103138c806208023030013b8812c8b55c000fc08179830028d8802e08036610026ac8012080086981736880540352e00026134a5c00340d326c01680805921000dbc81b6080293f01923080200800ae70048b0800a080fc61004014800808035b700625c80540808ac7001424804e0a0e3ff000008804c4b207000d8,
  0x4c770000c16018805dc080158f1468808198080028107341080aa08de4190000148046080007102463080803ed0b0002401e0f8003c082b0bd0000b0807e0811e57000eec80640803b5905a7bc80260801fe102bea0809c08004d5008f0880282203c8000643b2dc00980389e400240802fd100138480041173cc0038034c84002408002f9024134803a14c6a000081e92900030080326b031bb0805a08012c1012e8c800608001cd0a07f08078b8f6c000063f6664001c080804b00e07c805c0560cc0022232e0001f40804955002d88800408075b900027080a408016090062c8802e2ad89c000e0fe3b000308a91700198080d141002cc0832a08801c006605f32001080801d7b00535080280801c27012540806c0197e8000601effc00182e5024000c231d2c0012080109d001a70805c02fe8800ba9163c402b2,
  0x812095002b1081660b777401205adb24001409da4400581ed194002c0803c0104aa5c801c0805e4500c954800e0800503038420802208009711f193480141c279c0066080002b080003b0be3e9000a0d58f4002008011ab4711c4804803517c00245ef27c000a029fb8004e2d1bb4000e08002cf07d7b0800a0811eff0000e4806203af48073208029650030f480160985965000018801408168f1000160800a080001d080032b0a58f5004a025c4800881269d80018080033d080069d007159003808004c101efb8802e0802b2700b96480029c4b28000a060c540080080023300a03c804608027ef002aa8802a08008230066b4814c9c8ddc002e2f2b0000120809ac30027fc805608069bb00c890803c0bee28002404dd5000164311e4001e08000a308003cb062b9900143188200006080667d0011b4804008523df00027c806c4bac44002a0802e7903c978802a249d2c0042,
  0x78b4c00180800355174ffc802ac44880001a0800e570cce84803c080264b0f8aac808ac9e0c0002ab22cbc006c0805179001f6c804808000c7d88d44830414982c00262ff99000b838fdc0000e758494000c080082304d1d4802a1f7cf800d801c23800480803383022da881b601ea0c004c5ec95c002c2503f4003489e89c0012080006d7674f080f00806791002cd080320283e400460801241400bc080140800e71005cc8803637c00c0042364658016806f808004203d3cc000613fd08005ab5348400280dbc54001805f10c0036080a0c900091880140800529021880800403dfc800380830ea50000b8802210000e3160a7c800608014b119d238805408001df65dff0809c0800977002ad8808408005ad020fd081ee58da3400040aa7cc000c2b1e5c0048080b27b0027cc838004362401aa,
  0x4b838000160e80bc000e08006df5ec168801e30aa6c000a08008f9c3cac8802c0802ccb03fa10805e0800bc30048fc80f2075d3001326e611c005402a494006a0800035046d70804e081c14b00044482840800529008a9480fc0805a1f00aeac8012080114725f870813e08001a503d7d4802808021f10007bc8020080045d00a9e4803c0da3bc000a08044db008cb8804e08006fb01a3c4801812614400360850c45000180800214909c000a2289180036080043f15564c8036080008b0bab70805a0810cd500234c801401b6040022080003b14e170809c02da080426080021d013b3c800808022f70026bc806a08681a70000d8800e283fc400063553a000040645d8004a08e5b79000034801c080042d156bac80f008001f71de49481fe15b0d000300801bd7038190800c314d18005c08000df08003e5028901004208115a90004fc81c608003d718d05080aa396014002aa906480022,
  0x8000df080011b01df890036080f2b3000c84801e08017b9052500802c08151cd000188800a0c4bcc002c08077590016cc80120800be145d7d8801e0cf88c001e02ba2001202ec820001e0732c4001e080cb3b0001d8804c02907000180803325001b60802010d7e00048a144f00174044a0800e4088de00046d7f0c40092176d10002a0800c8900170c855808063c001e3747d00064080038f01d958808cc28cf0002401b17800460808923000b4c807813b0e4000804eb54001008001cd00878480de08010a3005fa080722903ac000e0319a00004080429d025ae8800626b67400060800ce504f50080122ca74400120801ef7000f7880a2080130700d8b48024083910f00018c80240af1ac00067cb708001e080020b095cf4808c08007130134fc800a080be9f00771080300800b29010470800c08004452c0da880a808103450048d88014,
  0x800b518f1750803062caf0004e08010a5001e6c8066085604d00007880200800949cd1c1880a834cda8005808aa12f000018805008001f308aba8800a081ae670013bc802008000e904c4148022080fe9b0038d0800608006f111574c800c22a514004e224d90004408030670207088052029bbc06c6192588010a0325b40016080fa9d0003a8808402bbf0005608000a301a7d4805408023dd00104c801c080042d05c0f480562ee4480040080dae90001988066080382100059480d80913e4900003c802a080316100b4a88032024d34001e03d5c8001c0815fa3000a508026080603700f65c800618735800be1177ec000e08000a303c880801e080a0b70029748088080b8f90036548062150fd0006408007c3941c888002361d8c019608002cf4b4d5882280d17a801f20801c090008348372170fa00014b329b80076359094002c7fa41c009a0805f11023c40800c,
  0x8007c946a250807e362f7c001820d54c007225dd600066c2f31c00d4083df490000f480520582180054cb3760007a04935405704d04d400248566e4000408284ef00009c805608555250000b0801008000e3080015b0abf31004208005b300a1f480320813c970012e880300b46f800e80f27d8003c080010107062081860800329004e0c802a080743f000300801e03df440062080001f0e380081d4080023300686880520819fc1000bf4800208000b50163708006087b740072056840001005bda00072029514038c0b3e8400d21b670000041a54e80108083c6890000488032a3e8a400042809bc0060080079d64c8cc801a0802f51002458809a9129e4007e02ddf800084a3f3800d8080031d0134c880be08033a1000aec8036080080f007830804208003d716992c8048a8c7bc00080b407400040f1704005a,
  0x428d40144080813b0025f481ec0800c73308a64802e022f3800b609eabc002e08002f5030ff0803e28094c004075078c006c082afd70000cc8134a71b74001608003fd006708800608003f5152364800c01eb04006c01992c006e0803f91009bb08348029da000d80834d00006080024b008b24805e080933d0008b8800808012d10173a880a6080072765a03c800e081143d000130807601a52c004e08e5d9f00001880b40249c0017cd29a58001608a8e1100003c800c21921c000c152d8400560801d3f01964080702525a00120080004308001070f7da10126040c5c0008a7fa2c00d002c5ec002c24545c033469039c024e553838004e08039eb00133480120a2148000c08007b526279080d20800c11034cdc80060803b9f0073c0803434a4180012059bec00022a77900036144134000608001cd04cbf88004,
  0x742e000485d561000620cbfa400060806bff000440800a080486d02bc2c82a86edd940054080438b007ed480ac123edc001e171ba0004e0800841007eb4805a080023b3672308002156a94003604372000282072d0000e08004fd005224801008013d50b484c801a0803ae1000460803408027c100ac38800608021e900093c803c08092d700141c8234080452b000c0c80bc08d6753000014806454b8d401c2129eb8002a0776c400b60800b03061f88804e08000a708003d1080745000a080359b0040c8806c08000bf08001c91f02c100123785c4007e0801cb70013e0802c0802d650006288072040244007e068698005a05ec6400403d5bac01100805c4b00082c83d009f2f400263fb07800487b73e800ca04eb1c0024084a797000444801a0800d0301fa9880060373ac00400283a400360841f3f000090807a96ebdc00ac3536dc0128,
  0x66f934003a086e9ff000168800c0802a65006870803c334c680020864b4801720800709003a74813e152148000c08009ef0c20a084a0080f4750057a0813c32950800900801087003eb8800c56289000aa080109d0d1a4c815408042cb055a64801408013c30e1a3c804608003fd168b408002094f57500001c805a0b43f3f000008800a08008ef002f7c8032080189d0b4df0803c080202d007498806c080009d0319c0803002e6a000102bbcc0000e084a7850002248136080013d080018d00e6b901b808006d9002908808e137d2400c87e598c006408010932bd5a48008044fb400ac0800a756f4bcc80840f243c01c408044bd005a7480580df65c0002043ee80042124e7c00540800685007cb48042127348001c08011470087c0809803863002d0c5f71002460800251b097d48010080024b012ccc80060801cb500d2d88030218268001e0802e3305004c801a0813f3f001cd88064,
  0x80049d81609c80020804255002350808a1972b4012c9a6d5400221ae7a000140803c71006398802409addd300001080161a43fc002a02df90000c0801df5042be8801e41c1e400a408163c90000ac802a0800e4b0a0640800c080206300168880288d2a18003e198d1c003004714c00ba162b080088080015d026d48804203627c0012080637f0017d08090081640f000e708002454424001c06f90c07ce2b49b800200800b57417278801c1357e0002a1e243c006e0790d0000a080013902382c803803191c0022081ce890019f880440811695001ea0806608053f500b1a480c408000e9080026500f5f5004208002bd1709b8802608038d700121c80e4398384001c080151727adc4800208002e701236880340819913002130801a09bcb400102540ac002c080a7b100c25c80460800aa9002bf880061f22c400301e4c5c005a0800071024d08806e,
  0xa79b98003e1c6f240012219c68004c05634000800800a5700464080160800c6100441c80d21ffc50000e13fbf4008e1550b8006e08e714b000014800c0800a67294b5c80823acbc0018e0800107080020901f6e5024408001afa023b48044055e44009c56107c011e091aa000e6046ce4002a1157000006453dc4005e08a918005a08054e90004a4805aacb510003c2408e800e60f9b4400240800f47024b7480700800aed005a3c80120552c000542b7058004208c1d8f00005480c20802a1d001210804608001cf080026500a9450152033220000a0809bb700425480a40801cf300433c803605123801ae080159b00116480c2077d3800823b7e34001a08003298bf580811e081507300165c835008014991c19ec8076042978000c03aaa0001a08004816f574c80241ae8640064074fc4004e08893170000c080f6,
  0x8001bb0800907008731001408003d1059d98803c333ad0001008b65c700009080240f259800141ab360001208014b70039c4803c0802881001ea48042080add500068080043f7c38006c0800cb5041fa080501000017128e00805a0800b8900233c808a0801a510db4788036080036d00b884844a5618780028026778006808120830049888046267ccc00180819e4008c1875bc0070087e09700003c80440c28240042038ff802fe27bba4004888abd4002a08001fd080025700b689000e107c24002804ed4401e0080595700270c8002233818001608089db00053480060822a1b00027080e0080035502c110800c019a9800641b597000360800043080006736230500a40802f5700c494819006683402f00802851006f74800a080245f0025c88032b308fc001e080006d08005110325b9026890da58005a080726701055480145342ec00520801d3f04ad4880320804a87037544802e,
  0x8011e70035d080120251ac001e080118101db50803008004d5019cb0803801c8a00012c77e6c002a0800d01296818807e17578c00dc189d2c017c69a6cc020a1592d8006008034d300047880ac080647500a7d08036758a9c00bc080766f002d9481565ec3c002161a311c00fc30c53c0046123bd0000808001d3200380801e08f8c4002e0800f29329ce8803208000c1012e9c802e0820e5500007880121b9fb4000c0803835000654803610818000080259f000640d0ab800126814ec001e08031ff056298802a32dd74005a080027708002e30084c1001408a90bd000068801002a588008408018d71a10308318081cebf00084082760800df310cadc804e080078b010518800e0447ac00300800be100f59c803405b7c4003c08001b1127d6483f20801231001028801246a9fc00121e34d0001c0808ca70001f8803e27676c0016,
  0x80025100cb18800a0813d830005f4801e0810b610001f88042209874004a08027c1051ec08058074fd0000808002bd08cf00800408178490002e880240e0b50003e0801f0100624481debd4098018e0578e4010e08003d100f340802e085b33f00006c803001b6cc000607c818003608001b108002bd013bfd00204645f40022080944b000e28806638d6b400980800f2900ac5480fc080038f00772c80100803fad006aa4815e080033b005cf8805a092b6c00ae080643900fc2881aa197f6c02320802fc305f490810a082a16f00009480220897aa10000188002116e64000404bb4c000c08029d7000744801e18000053d0e78804808001c9032a488006081ae8d0018fc8068049f9c004e0307f000a06f6d50006c0800251024df8803c0802ba5001020815e0800d8100434c82700800fe9001e0480061c13380016080030500b16c80480d2444025e0800aed049680800c08004a30d8888800c,
  0x1cb90c00cc0801a8902d2dc80bc0eaf14004c080cfb30031d4801e08000df0591608038080c75700961080ba7e73f4033c08002a501004c802208000b301de808020089209300004080101a63a0005a02fc4c000209db441000008805a0feb7c01ec04a9e400360d9f10002a083426d00006480c053c2dc00d008016450065f4803642459000241d7b58000c08002a500549080de0241d40050080af9f0001ac803c08001f39152ec80040800b3f044a2480b408002d7068d84801a037cb8001c0807e91001f8082120800ce5703a2c805208e6ddd0000488392a08f74005e3e0c28003006e3e8005008004c10c569880640802b8d0020d08030926cd000601f821000c60804e5f0007ec806208030c7000aa0803c4b1838000408001070f8e208036081267f00087c801e30de18005a08010af09774c80660801f0d0047b8803c08009a9003480800e01f934001e,
  0x800d691075208002089c42b00002c8024613e1c005a05f0e00034133e180002080012500ca3c80421dcd5000062356b400580812dd30001d48020080041900915480dc3d27a400c80800977014714815a07492803320807e6700368c83e40800c890037ac8006737bc000280800ce5033630801808000c7012b40800e0a70240004148a1c00261899d00082535d7c004e5f67f0000e0609ac002408026ef0021a48016080075102832080547a6358003049d178005c2992a000060800139080015b18577d00280ec87400c00807bf100063c80ba0abff000609489900008030f40000a07ffa4004208ff205000018804a0464a400a22db330001c0801835000f18803804a6a800289bc688012608001f311058c80120800cfb0ec56880cc082eec1000570804e0800db70041c480780803707000cb4810ec0e2080012,
  0x829c2900008c80702d56c40080080d3690044fc800c24eeb4002a08091130105a0805e02a21c003e47f15800a80e83180010036a68001e0afdf4006e0cee60055008000df08004e10216c10170080020b015be0800608458c00101c04dc009c1a7174000e13672000184d2390004032e350001e0800b6f00da64801a4730c000181c1a50000a74fd6c005c77ce94013008011f50573e4800c08f214005a084198003041b0f800741397b002ec4cce48015e047f6c026e0bb7a000244c70e800140807a15002710801e080003b0800455074b6d0028081a4530012848116062a68000c0803b8900302080ee080a3790002f4802001d2f4006c08001c103c18480040836c4007e9405a8012c08013190136b0802a0bd45c003e0859275000100806a7bf0240056080022308002590528810010,
  0x50bfc005208006491ba3988036080022d0cd77c811a08034e10522d8800808001070352a8801693bebc0062082b4a700032882020800b9b00510c81a0080f7790002a480100c5c940012b807d000a808003011f716080186ff8d0007480b85800b208012293aeaa48326081157f001178804c08007cf001e00805c08051a70022b880160800fb50a1bec804a080138701c7d88010080122303751880120906ea70000248014081c6210002fc80820803bb90012788066493fec0026080399b002e00800c0b95d800360225f4002a1b2f3805e608000e50a21d4800e653bc0006417d82800f6080009d08005d50379750102301c98009c08058150026d08038058ca0003a08001b1616e5480540802fdb002bbc801a77d9100072733d8c002a08007b5001d9880460801f9d014c4c80080a3eec00124fe598000a0e219400360801ae309e418800608189bf000a148008080042d0a8af48048,
  0x80059f98f45480980800af101bd9c80108fe62c000e08006bb078b9880161542b40072080013900bc58801a25c504002808037f30322148086333f680060202888002e0800df31f49c4819e132f60003c08003a9030768804408b83cf00002080120806053000334806c0810d350002248048571cb4025c04803c0230192994013c08044c90322448138450c3c0002080008b060fb0800408001a508002dd03f5290002082646d00015480ae3614f800643a0320000608009850a9074802001ce340034080010d05ea1c804e0810ccd00495081b808000bf019ba080240811f870005d8805a080017b0800425013a0d0010080098f0720b48012080356f0004e080b00800a670329c0806608007510027c4846e1326c8019e0800dbd047e9c800408029a104b48c8044080002f08000a35aed1d0012071fc80024663ee0009a0804b3b002b44802444010c007208000ad080011b16b6010018080650b000b1080a2085b3d900015c8008,
  0x8000c51385bc801e08042b5026908801c34a700007e08106bd00152480080f9184008e0800e7100355880082282f8003a1032cc00c865d9ac02e20801639189100806a0802fa5016cd4803608ac4fb0000c080183415b00038069620000c0801d9900084880162137440006080267b00e610809839f9e0002a048a0c000a0800c6194bca8807408088030053f081120263dc015608004930800607005581027e029f6c01fe27cf98002e0805bc000274c9080034080046901a1c080563cfa54002a082c8ab0008c080b845b070003642258c000e0800de504fb8880d008003477c07b8800c0814077000d5081700800265a804d0806608110870003dc808404b28c006a0808329001518803608090430003cc81460800329030110816c08ee78002413407000140803db5030188800a08058ff00bbbc805c08048f7004364803408fbbe1000024816229cd300246,
  0x2edb10025008009ad00621081ac08050770016b8806c3c5c800004034848001a080013d27c16c808e080a71500082880420803d9d034af4800608022bd00a7e8805aa5c12c00ba1998300036080247905dc84801413da1400461e6a50001208032ed0011c4800808106930023b4803a086e6b70000488024065e20006e06d8d4003a080121d039ab08062082c98300094c813e080238f0b929080040803d85017aa8802a080002905d744803802ecac008a080253d0222108040081f541000db080444f6ac803660800be9006dc483f4a1c3940048083b94b000084807e08096d1008c28804a2ef7a4001008004fd0071ac80080e573c0022084ca4d00012080320808f8d00023c801232bec8002a08021b503f04c801cc5187c000eb9f8d000d602cf7c001408151a9002a4c813608001cf00d350809608037f10096548050080154114039c846c8685e4000e905d50007e,
  0x68950008e08528fb00012c803622d388004a08001fd1a7cec816e06f218010e080f8630022fc81da100007115a508800a08008dd3b307c804248c390000608059db0014648018080199700a68c802c0802b31028ae4801008007d3011ab4803802c3bc003408037df000abc800217f080001808002bd04cd30802e88d99400364339c8000e052934008e958ef0003c0802cb30084488422132c6401b608003fb229a9881ce08028bd00088c800a080388f0295388024082a5b3000090802a02f634002a0801b9101b2e8802a335dfc0008080096b1055148010238284009618cc7800c81ae2e8005e0800371019be4802a04ac88002c089d62d0000e0805208000950726b480a2080079d00bf58803c0800053080019903078100021fd3b400240830bff0001548040030d44003023343c0038200534002415a6cc0010186744019408287230007548102,
  0x892ccb000044801c080065b0db8c4803e01ae1800361fe1e400de08005e70056e081440a0778022c0834c2b000780803c08000651036c880141361e0005405df5800f4837ff000721a202c001428ad14000a0803509068a9080660800e8700d1dc808608000f12713a8804808215230003e8801c0801bd10234f0804802580000260800d87030b14800c0800595005974802a0808ce9002d38801e0f865c02320800e5d00e3e882f608000c52b0b448460080991f000a44800208011051c0cd8806008019b50687b8800a735654000c08159670003248020080b047005c848028db5274000608000df080023303f75100200bc210000a0ae69c000c12f63c002c03d94c0006082e1b90009e0808a08608c00421a84c8008401a90000160e56ec003c08334ed00006c851e08004c74e646080301eb2c00034026148004e085674002076409c0006,
  0x805551000c14808207cb6000380ecdb000180a11400024080137b098dc8809a0b62d400920806b270182e0801808043e10322f0801c080080f046b48806202330c014a0ba86002aa0805beb014c7c811605dca00192080701f00160480ee08006c501b8a0802c0707f8003a01bdec000209613000280800025c486c080446128d80006080479900a274804008003b308cdcc80a212f3d800060802ba5022344800e0800fb5001fc080646c8e38001a08003f106d31c80041fad54009cab435c014408000bf1b6d44823608009890c2bf080b80827d2d0002a08170080199900694080060800955017be48016155568001e0800dfd004e84805c0800d0f7e5fec803a0802a97031ce080183425d0006e3689fc00060803ff101e7a880160801bef000954806208003cb0bcf98823208010b1031df480b40800949028cd4811a080109d04c21880380858ebf000028802a208cfc000c,
  0x80af33000a2c803808016a918e4bc8012081f7d700011080646bb7b8002408000290d98c081620dfd1c0002080044f0132688022028a34033c08022f7000f6c81aa04fba8003e02d44c0012214fd8001e080109d003bfc80526b1c780002aaaa0c004808002ef02d0ec8022356e50000e0809c5f0002cc80e4035d7c001236af28004c5b683000380800bcf3bd800802a3a8794000c080926b001c7c80ba0329600036273a54001208008e9d91290800a0423fc0002080762d00050880a62e2804005a0801b7f0c988880080eca38001602cfc4003e0275c0003c08011d7032188802a080150b001b14802e02f1480008027788001e03ea7400240800161125114801808019a90028848006082fa9d0001d8807808009710eb178804e116f4400102bb5ac00d22f00e800c002a558000e168ac4003c,
  0x158c58000c080147100177080089484c0001e08001df9ddc8c80c40848929000174802408008059cf48c802c0803d8500610c8018080a0db0044bc802a080007108000e3229fe90040080152904b768808c08001cd430540804c0809c9d00043880e01d30680012080374f007c8480b408003f1003c7c813e080062b0ca8a082a60bcad4b00000484f808001cd45653c801c075144007e080014b69ed90803c9f42a8004e08000979dc46480203b712400280806251018f54801408493010002548012401c000016080006d071cac802c080028d156e6c8028080970f000234803608a26230000c08024080410b000fa880061604ac00320aeec80022081be15000bdc80360800a2114b87880260800359080044500786500041344b4007e0800ae526b8a88044080003d08002cf056a8101c60803263061f8c826a0800a67090ba0800808beead00007080101c497000180462c000f20804f67013d44801e080207d0065e0801e0800eed0881bc80120800883009640802e,
  0x101ce4003a43b66000680805e21003530805808001c100a02083a20804c990011dc81be0cbda0000c05237800400edac80038080028708005cf00e4e9000408061c70077708162080be2500018c804202572800ae11d4bc016a08003e50078c8801e07619c000c08001330ddc6c8070095922d000024806e086f68005808004c10064f8805008010c9001708803a08008db016c74802c0b518c00049808d4005a080a7d1000d50800c08000c105f5c8800e01f2a4000639715000368515ac001e082c135000568800a70dd54001e0800c9d003498804286dbac0672080002b17ba108032080096b00427c82140803f0b0102b48032080189b0126e0805a085eb0d00004c8066157420003c0819f25002258800608041ab017444801608000e36693308066577584002c1d8654002a080013705d598806c1308a0006a3dcaf4004ed47e10000c0910d710000188018,
  0x82c10b0001c480160683d000320801ecb00f9c4804808001855a34ac80c00802cff00083c808208002e300964880ce0e21440030080c347009734805e0d272000200800e95001ba0809608149b1002374809a08220000ba0efa6c0080081eeff000d1c810610f0800080080138b03ce8080160801327000c3c805003c3c4001c27f6e4007e08015c5035b80815e08005d500dd8c80c469411c02ac02ed340168088063f000054802006c9bc002a31e280003a02fa6c00201ad91400340800cf700384c800ec90a8800ac08320830004b080d402c0f8002418e300000ca6e208007c1805d000e40b2b180060db8ef8007a080070900ad5c81ae080003d080006b259ba900200470d8001c0800c5b01ffe0802c2832e80012082a0a70000f48006d8900800900813ecb0004488052080812f00039c8062080038b080055d00e3f100060843c090000748018,
  0x800e276c5054816c08350170001748002038470005a0551b40012799dd800160c969c00aa0532e80012bdfae4003408003fd0183fc8008612f14000a03226800960800cb900ea3c80560804bf7001ff08070080003529a81080022c6da4003c0925e400600bc1aff0000048016585a980036080089f1417bc80801fe25c00640801073567b94830008085f900191484380802309001f2c815c080b49500a1dc80145d1a14002a030070000c080074b0a49c880b4154e50001c067278005408000fb1c65f080ae080247d00350480b6080017f00cd2880040839c53000180800e08000ef5f726c802a9a01f0003c0801acf113258805208331930004bc800608019970eb4b8802c08125090007f0806603673c000404965c0002021e0800360815601000d04801e2f13b0001e4508cc00d202def0007603feac0150ae70ec03d4,
  0x1474600006080a4ed001c34800c0b76d400160807183007ef08008080050301ad408046080151f001dac8026027da8005a80e274002808000bf749eec8036d623180008080819b0007b8801c080076d14bef0802043e490002808025070086a080440801c8d000cf887b60800a81005f74817a080649f012cb880d8080010108001e7106c5900280807aa5013908803c0802acd01cbc0801a6f851c0064194ea4000608c6b800503f4fa8000a080033d00560480501ce5bc0022040e6000360802d430026f48002020b70001e08e3cc3000014801c1062e400320802b3300161880220ddfc400060deb5800547da2a0002a262ee40038082e34500062c80280800355017ebc802c39f9c4002e0844489000078800c342180005ac21e64001208004a901c5488066081306d0002f48026080205105f0f080ee080045d018b7c80200801d75090d1c8508080114700f1d4826c,
  0x574d4004408ee445000014801e08030b9001c70801e05e6dc00900d8124000602037800367c523c005a21d778003a08416ed00050481aa0c8ee0014c0805aa1002b48812a080044f0140f480420805dc1004e30804408031d5000b08804206010c00101204d4001e08000ad223038815e080c0f100727c811454f7f40264082a9f700010c8024221054005e19bd6801340800ac12396f0804608000e39ffaec800208001a3043be080164a7294000646ed080008519ef800060803b8900194c803c08018b300250c804018354c00ae100002b9b7ac880d208047fb0037ec803008000fb0bc55c803c0940e8100003c804a08063710014a884905fc4a8026c08014d5005f908058125e8000300800425005760800609f1bc000e0805e9f000e4880520803109049d0482120322d00028080001173afa0800c152fb800120738fc006c08006070eae648056,
  0x814ad90026e880180dcea800440829f930005608012082e15f00008c801e08026f5045ec0803c08027d10ee9a8808a08002bd08005d1008fa5000c01aaa400b20800883042588802a6ce1fc008a5197b0004840e0c0002a0800871041f1c805603af40002e32b5240006087bc3d00007880cc903cc0008a08014a1000e9480aa452af801c8083784100056880fa2f8ac4002a49728000722d4044000808689fb0000bc8078080026501b2fc80100825abf0001d4801e08018b9013a40801a080a745006884802e21129000360800083080030105a39d000808001af066304801c0876ad700003c802a2f9a48014a0800fd10a99bc822e080b6ef000ac881680814dc7002aa880020800277006d8480660850cf50000688054196e100018080030100acc0800c08005170eade880061c13e40016080068300db308020ba3d900208693ea002d608001c9007fbc806c08028ed00377480480800f4f007bfc800c,
  0x163048007c49faa000380800167080035b018a9100ae1d6984001c080c9eb000c6c80b680e430000a080a5770014048060b4f93c005c283f8401069a9b48006608004d501473c834208002a100b1d880380800fd1130e58806003c1b800d2231b44017e1f6de8001aaa44e4001e089ef770000b880a601d58c002608021f1000790805a08015cd040edc81c00800049032eec803203e918000a38877c00200825d93000494809408b9c2700003c802a080a207003588801e03057c00200cab63d0000048004080a3e10030e4800208013c3155e00803c6107d8001808014e30c9e6880120801f750055c481cc1ccd7c03c20802c59012248800408002090230108014080b7350026c8802e09455400420315d8003203607400b20802921005940802a080188f001f2c804a080ae8f001328822c080026b8f8e00800cc470b801d60800a3d1073d480060821c2b00017080ac,
  0x1720440002080b0870002a8806c0804307003aa0800408031c3001098807e0802635020b8c80e6104c90019208001334609c480fa0802dd302ed8880180801b7300130880545c50e000ce100002faacfec80467d91a800384fa5d80004080024b00b2808108087d55b0000308372080191b10101c80b40f6c84003e21c7b8001645e4b400300802a2f04ece4803c080276b004f2c806e09fdb8001e73f36c00960364a000121bde4c019e088100000604eafc0018306b6c00582f5af400661f7898034e034fbc012207faf80036080026905d134803a0802eeb000be8800c083825d0002108012d8e10c00020809d27001f58803608039fb01459c813208009eb018b188172080043f00e82c805a08005cf03fea0818008007b5003ea0811a080a0c005408023dd0010ec80680800fad0084dc805abd7780002a6587cc0034080048b1245248056,
  0x80ae05005c4c822a08106390049f083a8080008902c62081500800481175a80802e081715f00012c803c975b1c001802253c0062031e5800820801fff03275480660988969000018801408021dd06e9c0801c158e08002a1d92ec001818fc9c002408008dd0027cc80089c987400d208002570b9a688076031254003680b7100024145848004a0803b7b0006bc802808007db030aa4801a08005036b70108066088f8ab0001248066022dc8002401b35000580800665137940801e10af94005c032e4c000a080035900886880960f891c02e20c0f1800482d37c8003e13cfac0016c4359000e6097eec011e080064109d2d880ea027b4c027e03312800120804f630020e4806608002770c3548800a1e7674014a261a200002104764001c08007e1222bf48032080063d02e28080842c88880054049910000a,
  0x80f07700298482440804c57001674807e0831435000078804808081a700040880140577c0003008008f9011da080a008013ed126420800e9f2ccc000608001157596f88058024708003801df08000604036c002a0634180058080083f02b908804a08009254144dc805e080044f004ba8806e112f6400ca03496800c20265e40072285760027a0802c570b82b480140802c87000ebc826a04d030005e08032ad014874801a0800029080004309d6c100700800b657a7d208044163348017e08003a1190164819a0806f6101f3e8801c08025970388b080a2080156500162c8002080033b034e58801008027350121388044357f80002e0800581006ccc8006080049d0112388002101b7c0066180000dc8811880be0800a9f07cdac801804da5401b00390e4000c0808e79000b4c818203b9600090080060708006bb004d0100ac642618000e028724000c08118c7001aa4801e080971500e3f8803a,
  0x3651800060808bd9000c4c836a861b88053a08001cd128f7c80260800b899da6f8800c06b300000c080049d02c88880300802ff5000898803408002bd4cd520806c080161309fa3880205aeac8001c0289b0000208009a3002734800c0651c40028090fe40074025c9c00a83b73d4003601b04000580bd8d0000c08028f7024fa880020cb974007e2717a80052080099b4b294c801e0d2e58000208006ad2bccac80760801aff0344e8814a080096b00678c8336078468000801b688001c02efe000260804a6b000a0c800c080582b001fcc80c00269a4002e080009d0edd2080ccba5c88001a08523bb00004c80040801b3b00270c800c18554400080811e1b002e6c8012024680006c5f1c580096040b1c00700dde14003c080f44500012c8404080d09f0003748046080159b000c908020080052900a4b080be0802e9d001374802c,
  0x14c59800660800277080037301fb55001a08004ff0033b88034080004309dc80802a084bd870001bc8006086619f0001e0805a0800e27012e1c80f00800035051dec80024ccec8001208005a70040248016080b5fd00310880560800f17104da480100526ec00380801cb501f4b4807230ee28001c080052900dda0805c080189b00a148802e08015910f756c80360374a0052e42921c02be08111d3004d8880081a8a38005a0833c5900058c808abffed0001e268bf4002208013df1b9990804208008150b10b4801404210c00063a85c800240800d69189f70800c0801c3d008b18807808321910003088010080038f0af6c8805408008f500f4208012080008b01a7fc802c0efcbc00400800287045f3c80f024a29c002a997f50003297a57c000a08009a902acd8803208031450055dc803c097a5f90000148076082655b000270807e08003a10de654803c080085f192eac801419628c000a065dc00044,
  0x80243d0007b88058080732b000ac8803e0800455003bfc80fc37e7b40004080374900261c8036073c500048b846a000084739b000343dce18000608004c10139d480780813edd00369c802a080281b073ab8890c07488000243e0fb8000e0db6ac001008162d1000dec801e0d1040005a0800287320934800843d39c0034336d2c00a45bb05c0024377b54001223b5a00030080079f0a0780802208000e3036d8c803208017410079e880100803afd003048804e080f87100023480140802441000aac80243b4efc001808007f7277a6c801e08005811fbf408024080148d03cdd88010105e28000e0804e3d001a248006a040b0003c0eb988006c0b602000660800239006374801e08008e1008f9880641fc2f0005a09e99400e008006fb19accc825ec210a0024608002870063bc82ee0892a8018c08023a7024e2080720cada97000004800a,
  0x800137079d708032084fc5500028c80340806811000384805c08016db0182e4803c08079f300bb24800c205034002408027730535348078903ea4020a085353f00013081980800bdd01036083362ae8b4008a1f7f2001620205c400100853ddd00003c805408005a71896cc80064857d800443ca6c0001e08009890c2d74805a0f2ab00022080730d00336c80421143a8001404d66000ba080040701e56c803a033a98003008060ad0083b8801208a9459000054801841388c005a2a17d00042080e2af00062480600864db9000024800e648650006408155d5001ff8803c145ad000c80800eb92133e0849208004bd01f0e48036080085100425080ca080c455000804805008003b300caac825e0800293100d6080160baf0c000c08059e90226d48090080079f8b7a3c80140242740022080001f07f83080060220d4003208001850295a080ae08019510e0ce480160526380008,
  0x8009f7026a0c800c04ddfc004808007cd0038dc801e02ae70001802df60003e0800e0900debc8066080031d00cec8804c08001eb30c0c0806603d284002a1acfa0001e162abc00262add98000a080e0350040ec803c080908b010194801802d1440062025118001621420c003604cf8000185a8790003c066c4800120676ec00c8080085302132c80840800d6901208c801229b468001208044c900c82c8004c4e2f400960eec20001409f13dd0000088010065e0800060800c41005c0480a88ca06c0048d96fbc011c034dfc00be08003cb2907788156080003d07f5e484c2025a28013208000952eea5c801208026650009008014031b580006052c0c000c082d30b00008c80220811cc500105080360800fb509609c803e034f580004082ba09000a8080d8080189d2474d080200800277021b9080060702a4000a,
  0x2fd2e400340801cc906b8d480b608002a1038b88840020986800de05f8d400300811ff9001f14807401a96c00a00800be903828c80a8020d9c00120803b11008ac081220b82a4004808583400120808b0700e8a8803a4843a4007e10261800b408883000a4080017b00c358800a04bcb400145970ec00660800f1700316080e808008411db890801408019b100510880dc0801a510009f0805c080d94300030880821a4444001a42e0000016080159b000f2480e6029ae8028813f808000408000c108001cf0486910062080b49d0028048084095d5c016e080e1010001188028080015d08002d7037a29040408008bf007f10800a080017f07529480ae0800a976ceb80803c08001f300748880069872ac0018081e3b90007a4800208001390441988058080008308001d301f5d9007e08137d50003248054588114002410ebac002c0803ee700aabc8028d35bc4004e080035f027a38805a,
  0x2fd03c00360823a0d000180802408009c7040b7880800895905000068802208013f3001e9c8066b5aad8001e1da954003602cb8000c85d58f001ce1cac3c0102284d50016e0801ecb106fc48018084584b000274802a08006fd1dd85080040813589002bf880360816009000174802476be94001a599c0000340b3328000608016c3027f6c806001e6e401be0800d8102b39081060729cc026c1f4fd4010c08018d709a8e480680803bd10119d4803a80a810001ad0c91c002205d4c8003c7052a000bc139fe801f88a303800a60800f4300f744804a082cba300018880421834cc001e42e618003a08025f705d93c8056082b14d000728800a080075701c0a48032d8da80001208399070000448010080235309498c800e0804a5d043960800c25a10800820c43d4001e6264a80078083d0bb000288801208028df0c7c448134,
  0x8004090758a080f208069a3003914847202ce980030086f84100019880200a5de8003a097235100000c80069f7c3800080805435000718806a08037a30007a480200828cf70004c4810c080782b014c4c824e0801357001420803408259d900052880260800c9d00b78c8024ccce5400280a10ac0012080001708002690c4111000808004812b1f60808408009a911b34880420348f401a82701ec001e0800dff0099a8805637f06c002a081de6700098880ea06f35c008a161c6000e40805297000de880a201ff840010ab744c000c0800d7901d1b4810e08001b7080e80801801e9f0000608003cb0922d48002080472900124080c43dbb5801ee01fe2c016808010f300347c81d408006d9004b64804e080050b0135b8800408001cf15654080d217535c00420801f990116888006066c54002408345f70003848078080c0bb001be4801ec248b8002609a474002a0801ce10444088046,
  0x811677000158804671970c0036087cc19000060804e07b804001e0801517038ce880360804b0b00294c809c0806c6500ac448002081aeab000260800c080598900dee8800603e68400660813391000490802e0802011000d74804a04c9400024080266f0214d88006044dac000a68bdb801220230bc000408007d301b6b4804a0802c81035e2880461f527c001e080010d07c77083362ce7f403ba0801607018ed0800c082758f000258805008015970078288004080095f370170801a024e14004608001610134708084080c7cf006df880207418d8001e080746b00020c805a08237970012c8804e0802a5f01117c806099cd3c005e38280000300803b9f0032a080680806fcb000ef080060fb6e4002a06b090001c0a39080002081500d0002b48094d26edc008c137d740030080152b003cd48024020d4c0004080357d008de48092080e3290016a080901a93000070,
  0x80068501cd8c8126696fd0007639b82c00b60b33b03000008804e080166f000ba4805a0800469875618804016be28001e080109107cd3480e63940a0004e5ccbcc0138080d62d00188c80045af41400481188fc000c0bc52c001e0800cbb00d488800c04f530006008097d3000ff080900800c110036f0801e080014b08005cb0191ad0024093bac000808006a1008e24c018c0a924017a076598009a07250403fc0806bbf00024c80d2080019908002570283c900123e889c001a0808777000250805e022b6c00d208006490205b08074080399b000db8800a08043f1011304800c08030e5004164800801f11400422788e8007e080122302d154803608a9a0005a0259c4004c0800de5001644804a04e8800208080480b00da1080ec080055d077b28801c08029ab0007e0801e08004250243e4802008023ef01de348018080240b040d0c80f6080300d0011a881de081c71b001854837a,
  0x88b71b000048811c080ca55003d608028058d7002cc0805003011ba883060801aad004064803608011a505f7408034d834c80006070fbc004e080006d080015102a691009603f5dc004808c38bf00003c803c582b04004a080075503f808805e09224401760d1d4000600805d95002480800a26ab94000e080100f0059f08030080223107df5080460800c4102d56480c29b036000901fa140004808e2b000640804fdb000ac880da08023b1002014818023536c0060019ae4002808019db0044948002c608e000580807a27007d10800c080f409003a98806e0800bc3450b3c80642ecb2400a803bcc4001a04bc10004008001a5080025f03dad1018808008290033e080400550e0022e08007b5001f74806e08063f500026880fa08001e7a7a234830e04043800100800043ac31b88008138938000a0803445006a7480240801ba7081b34801435225c002e0805cf9002f588116,
  0x26248048a080170f0fce7c803c0801d6300d05c800c0818f370004a4801493cd0c00062967700048074900001c08000e303b658800e2a607c00840809ef90002548018080079d00a9dc800406afec0042100001d12a0f8800c08002b36e3f708104366398001223504c004c080154300375c80561801a0004e0802d9d00ab14804c0538140026080312d000620810e0b668c01487bfcb4002a08002dd0124e080802d53200246080055113f6e4843e080d7bd0063f88006080094904c8dc806a700ff8001e07f56c00260805a11010f308016025fbc00122539200018081dab300009081500800dfd0511508006080585b0038ac80302e23e400300800053080064703a855001e08006bb002e68800ecbd19c002208016d91cd5c8800c0803bcb001d10800e049114003c0804fb70196dc802e08019a9015720802008001b1122c60800a0813c2100195c800205f7280118,
  0x117a3803a4080c6dd000380800656302c00160e57b8000230a844003a080011b93c3308008080127d0069408028058a100024080559700067880366f19d40020080485900e18c807c02058c00360801cb7000c48801ac5fb9c00a89b54b400a60800ec3083598806802e208009c080259f000940805a3e8f940040080149f0cef64802432fd2400fe02cbb801f6082259100063c80680803b03000cf4807c4f96d4020608098a7002788846005c23800306e38f8001408000c112cf4080280800293032c708036080050b08008f900399d000208000a3080064d033a01000a08023f900e79c80541012140074406714001e082155d0001a0803608168e300047c800412e7e4000c0802e250012cc8026176a28003a08c94c0012080473903ba90804801c7a0013e0ed57c004a080187d0eea5080300804b590372d0807808000b50e4d40809aa156ec0392,
  0x77d99001c40810a33000bd8811488a26001cc0802a8900ca38803e0800463032dd4801208076210002d88022256644000c085a8d100006c8042080033b03dba880961ec24c00080444d4000c0802335004de48058080002b10803c801a08021f504b790804c0800115119658821c029f4002a248db3400c45252c4014ac0ed60022808004e10ebcb0801a0801ad5003644800a08003f501af28807a081177d001bbc8030213cf4006a080a4ff000ae08080020860001e02f95c008804ba2c000208001fd362810804e080146f002cb480063bf408000408004cd013aa080180800dcd0183908032019f9c00060802635001d00807c08000a301be5880320801e4902ca94805208008532a3300804402d058000c08000b308002650818210054153fb800660803ba702812c801c08011c505576480980800e2700166c80303de5fc0130666114012e8bcc8803b4040d00001c,
  0x47be9c00501209640168080671300100c818610c268001c0bec5000120b285400261fab60002e0f612c02c60800abd047b1881e00808911008a08804c0802fcf023fa0810408016f90039f8801c08169fd00126080a4036458012c08008cb005980801e08011a10032ec806a0801c4500105080d25ff814000c08006d33d2084802c55522c0108625cfc008402b0fc0058082202100027c8006083bfa70003188024030840003c31c24800121ef684001809c664300000c80386364fc002e0c067800380ccbc80022b9343c004208004fd24dbf0828208016a901a3ac83c6080102510ede0800216a74c00540b853400181ae28c002e080038b201ee8801a080ac5700071c8022080014b055170803c08007d3004bd8800e064c54003c0580dc0018081de6d0004dc802a080f4ed0011e0800a0323f40060260d54001e,
  0x91d80b000018800238ab6c008aa4edf0003c023228003602725c00109e4024006e0da690001603fa5c0054072b7c00081967cc004e08000672d8930c00c0840075000088804c0ccae000240802443016cc8802c0801b3b007540803c08016c301ead88010027468004a093a3400847321ac01920801a69002d98842014ed780024080b8bd000c20803008052db000d0080160805e6900f9e4801ea2fe58001e1219ec00120803119009eb88020019e98000a02eb54003c0822c5500069c80ce3987d0000408006a1152508815808038c900428880280801949042408800c080001108002cf15b6710014030818001808251e90007e880582286d800301e96780068029eb8009c08006d900b2c0808a0ad1ac000a3ec98800480815623000528801e0800281007f4480a828fb6c002a698c28002c8945300046,
  0x2029d4001e0801c3301e8e8808c095920004608006fb00227480d40edf4c062402929c005808017e9003744807e5b7418001408a5fe30000b0807c07aec8009e59b7440016080034708003f100ecd1000808011c3024d60802821a2f00014020cd800ac080751f008c70805a019cec00240800d1301b36c8020022fc4001c080d4f500363c802c073d3c000c02d7f4004c0acbfc00cc080010701da84800808255050004cc801e087a159000070801c08000291acd18810208058d502b074800609043d100001880c602669400120248880014080da0f00235080580614a00018080085dcd6830803c08001b713efa8807e02022c001e080001d804000805001f660007e0804e2b0005fc807c080476f03ab0c802a08017d501cae88096b2a82c00fc08bf76500002484c20820def0004b0800c02452800140b61100034080029308776882040891c0015c,
  0x800e213e83bc8006039d68005665d7cc0016080629f006e1080de7c0c5c001498ff9c004c36cfcc002c0cffdc00541199fc0028021b3400421f6a40001a080098f0d4b0c809a0801297007f38801e08005f300687c806e07d540003008963eb000020800c08023c501fbb8806c0800dc9017870803c074a9800060805aa30030f480ba2e62e800d854b7080018520e88004e08057a1000cc4826e03bee0055aa8cafc00180cd4e400400807d1d00338480620c32a800120817ab9000d6c800a08008590c48c080744fd518003a083cb0b0000848024080bcf3000a2c807208027550946c880600800a990029588092080891b0026cc80120bf6b000120a7c9c002814fe74000ca71a4400740803fdd00c30480042f382c00140b0804001c07937400140804d59000794801e4d599000b808057a90045008006,
  0x8029a103dd0080402c148000244116480038080cff1001168800a080096b06504c80364d5e48001a08003df0138a480a808070bb00cd3480100bbd4c0014080329f00e8f4802e08001858cbf20804e0801b9110c9ec80e62610e803ac08000e908000f11256a103080807163004c70815a1a4d740014106fac00046cec94002a08af4800180808413015af880242b52a000020c661c00b21331e8000803f8380034080c04700474080200803ee1005f808094080015d00e8f880ae9226a40038377b8400540804f870006d480041b6e7c002a080025f0800281008c290020082521d000818804808331af000478802408012371067b0805e0f31a400260475e8001e6084ec00de0802fed0024d080820800be108fc3480c805ecc40184080e5a5000114813e08000c729f74885580399d80002203bcc000a08000b508003130997510008160880002a9e21cc001c,
  0x80015d3fe634804a11e610002408005bf06885880184c8188001208006f100659c808a0fdca0000c0812f83000c88808203204c007a1a78f0008203eb140122080094f0b25f8804e02ba6c01060800a3d006660807471004801de0d266c03721232e800206db5480012082677900008c80ca0800907002e2080420801ab91aa384810a726328002e05643c004e080006723ecb080361d549400ec2f64ec001049af64002c01eb6c001808090af005fbc80060801105003dd88016080de3d00012c801e2550300008067ba00018080153713a9b081860b8a54000624d4f8002408024f7001ab080064907b40028080099b0b71748294080161b001d4c85160806a91000420806e0801b37001ec4803001d34400120800ed100134080102603a00038080037113c4f080720804dfb000cec807299a588006608002090a54c4804e,
  0x8021f1008d04801215dfd0009605e64c00ac084d0870000b48126080267b02cd60803c2be348001208038ff00e8a48050036c44002e08096310061c880d80690d802a808050a101b7e880127ee5f4006c080a29100094c805e0800c9d007e308006232fbc002c08198fd002104801808025ab003fc4801e0676c0002418c26800f008006474d5c48802202a084000c74016c00a408013930011ec84d40802ce102bcb48078a7c0ec001608004ff002d90803008001cd13a3d0801e08003ad01449c8012387e10000ccc4bd8002c4c0300007c019e18003e08011591604cc800403789c008c08406e700055480c4080119b001d4c8002080139102cc60802e080127d22ec248140080040f09538c80a008e04eb00002483f601dd78002a0394d4006e01f73800580800199a8b1d88014056a1000b208f65e100003c80d249bdf800c008020ed05f4188012,
  0xb6bdc80046d808f4004808000c101818c80140800c1100ee0c80120800241239200811a20fb84030603adc003f004c4600058088f0330000f0802008044db000fb080100501f00060088b153000030800608028bb05fe7480200804255000644800c0800dbd001bf4809a041d1800060800b5d13b02480063f3ea0004a080160f00e954800a3659b8019408007ed585b30800a055a1c0002872738007c070c8000268481dc015cb5c1ec001c0d9fec001806e25c009e1d0b780102a97aac000408da7950000548066080457d00420081fa16858c01ccbb0e54005c01b4dc0010080011908004c100df75009008000c52d2e8c80440805a5b00035c80d00804c7300059480200804a03001234804e090a58002e08000d30111cc808cb87444006a5bac7002f0d39bd000dc09459bb00001880383184a8000a5561ac0020,
  0x8149cf002b2c8074395b6c00f0080bf9300093486300806ae1003ac480122c21a8000a080305500a71c805a0800dbd03c5a0800c0803dc9001f38802405dcc0005c01d6c80138080465d002068808e39f66c00260852fc300007080420868e6f0002248022080037100cf488032a1d9dc0016846888002c08000fb328000806a080019900b76c80060855ef70001e0800c080813b000cd880440800313049e8080280803aeb002df0801801aa00003c080074b0068588150080026900d54881220808891000d0c8022239b2000080801aab0194f08010081f58f0001b08036080045d00afec811a084268900021081200803445001350840801d64000b4080022d00e65881620800ddb002b8c800c0800097834a8c800e08052c70003e0801c192d98001a08150f70000c4802a07fb20000491a0b8004221e88c0014080040f0fa834800a08009fd0ccb28800e5386cc004203b308008408003cb0157108024,
  0x7a684c000608337550000a0800408180170005b88014080c14500071080226624b4001e081531d001a10803c01c9c800a40805ed9001d3080e41400c800180803c3500218880820800e7d0046bc806c0e5b84006e0801981001d0080240d08080022027e04007a080507700b980816e075094003667f558021665412404c6080016701ba80800803425000960403ac002215870000083a5f70005e051894003c3ad85c003811d8fc00900807f6100f74c805e080991f00e9d08042080a11b00456c802408009e302bc8c802a080004308003a9049e9100260816e2b00044c801c019704002408009c759cd0c80180236ac00baa502a000360891705000024808608004fd0d27b8802e0a940400420800443008dd88008081497b001b98801e3d4a44004c080741b00a734805a080086922a070802a08022630008ac80aa9c4e38003608007270b4d548094,
  0x357364000a08039950008d0801e080d8910047ac804808868c020c5d548c012408003c7d3c584801e1b5328000c9ccdb000e412ee68006608002d709b7b4803e08000e9023440803a5a48fc000847b2ec00661505f00066aabf64003636732800640837f0005008003b9011930806608004e1021aac803a080277f017e50804a61aaec011e08009a30117c0821c08023b100253882aed541ec00a60800977914e20800c080057700292880600ad5f8000e08266d1000b4480fa3b7eb80056084075f0000c480040800dd30032ac800808004631ca584802a08062410007a0800601a21c01bc0804813000e548046080b50f006cf08048082641f0000c0803212504400d8058f3400180800623005c2c8010080db5500120c801e08003d102f760821c08005d1080062b006109040e232c4402000807bb30047cc804e08214c9000070800a0800b8917e70480240801f390152c48014,
  0x310ddc003eab696800581fb0d8003208000e3080011502c62d00220806c3501fe60808a2000003893244807208027730010c880961a264400500ad0cc00ba095ee13000028808eb24b8c00628c9df802160803d7b0003a4805a0dde5800d8080114500c7d884bc080d685000880806008003cb00d9c0800402f358005a08001f70800607009715000608008bd0032b8800208008dd00894480340800a210e4dd480840807d3b0001d48008080ad65000e5c807e0c76a800701ae84800180800c7310b07880780800b9300a21880e40f6ed0000c0800c911d2c088114080188f00429080b4080856f002238803c080074503345080302d17d0006e1a428c001608059f302e1588054064380006e39751c0024084b87700015481de08005ad004da08038053e9000063459f400ae0599d80010158cb804e20e3d14003a0801505003990800c082c0270000788020080020902ace8805a,
  0x786230001c024d98002a080023301b81c8018b026a40032237cd00004080150b009f78802a0865de300024c804208000250be5f080087ab90000160804091011ea4802a080246b0c528080b40801cb501b67880260d640c005e2b23f002d808016e117c620802a080993d00c34c8486026900003c08278d70000e8804645ec7c0080080018d0227a4801e0800a757fabc080122bb7ac001e08095e3003fa08016080050b2edb148012165f9000843b7a68004408000c1402980808233663c0018083ec930000fc80a804329c00140804adb005794804e080038b009028805230cec4002a080181d003b408084080493d020388802c09a084f00002080400800cb30017a08704082711f0000b8801e08112a90001fc800a02b9c8002a0800223010cd4804408002cf01e7b4802e08654d10000308018080f2b10007e0800638eaf400543ed324001a08001a508001df00b4890018081058f000ff8800a,
  0x1e35400200e7fec01025be05800f65bc18c000a031ff8000c0202b000860800b6f119a4482e20809efb007ea080640823ced0000d882301f45180046080254301bc848008074b1c00be080047f7b49e0801208002090294cc808c0806e290185cc800a0802b330072f080de0329c4005a080191b026ca0802c058dc800121e7e8c001624d008003c09fcc000600800053168000802ab5896c0044041f8c003a04977000920996ac005a08005db1288b8811814b6680018598ba8003c080010d0dce00803219a0fc00ea04221805c80828a570001388096059bec000c197bec006264f3300046c1c4340048080e84f000804800e0832d95000068802e0800c2f008db4802c10bac4000408017230a890c800c080031300897c802c02259400660800029080002fb6f30100460800e0900927c805008107e70015a48162,
  0x808ac7000dac804616404000300806d7b0028e0800c1a4bb8000e0801db70477dc8022080b46b003e8880380a5dd800220801e7100105c80360805cdd019248804408001a308005ad015041007208003f500b3b4803c0800a310b24fc804208001cf026020803c0800eb70096288076308bd400660800e2f2159d08018080006b063f00801206053400060802405001cb080661b489c004a04a2f00010023730070a0813ba30001b480e2c1e4c801320875e2f00015c80120800d85049fb0804e089f94002c08001df00bfec8012039218003c0800aab0720a0800a080033714b40480b408006b91573d4800c0872a4f00011480300800c611307c4800818d3b400460811f870000f08014080004704a1288030080025913a098801003304800380800493004cb8800c080235901db6080669e65cc007608012c10030d8800c08497810001b0804e8e2b1c002007fc340028088b9c013408a29af0000c48118,
  0x1bcf9c00c6d657b000020804a8f00328c80520802eb1003bb8802a08005db01707c805637e99800b4080753b00046081fcaeae18001a0685540054080079d7cdd7c8004080673f00072c80b60aa69800940800b3f39603080ba082c53100017481861613d00246215c64004a0837c430000708054224c68001e18a16c0018064ebc00280805d170004d48002c88bb8007808013911e55b88042080010f080033d05cfbd0072181790007e0e383c00180800607004ce48054080253d0007c48060080605f024ba4801c51dadc00b4080770500204c801e5a426000080815af3001a90801606ad34001a0800f470e825080240800907023158803c080008b3dee50800602bc640028080067f002c4c801e08019150cc498800ed20b5c005e08032a7000c008002081fe7f00008c80480803263000b5c808206bce8012c080189b0c38d08032237bcc04a40801e07003214830c,
  0x8080db000c808022080bea9001adc80321e6cc8001e687d7c006c849a0c002ab04950001c09bc827000018802a25f01400860b5bf0d000008801e080092301b0048016022a100030086342100003080840e959800b408001910178e080087e5cf0000a0fe73c001a02045800060c3c1c0046080078b004fb080ea51ad0400ae08009856fa980800202e2d4001c0819afb000ad4800608004cf04b55880240406500012080136d02613c806e48c410000c081846f000118800c8b7d4000d008002f500b5e080126f67a4004201e4980012024bac006208004fd0043d0808e0805c4b00090c8042055d1000240847c80026080137b0016b4808a0890f710001188090080397d023af88394080004f08003df0d98010032cb32fc0052080001f08006c50d5109001a080015b054c94800c01cd2c006608005278868e0802804c0b0006c355818001e,
  0x80079d0140a8802408010690a00a08016080041b01baa480300ac38c00202329c4002a0800727be4300800608002e302d42480400825e7300014480180802a1d001d7c8036273c18018618201c0480080028300e51481fe08003b3014bb080680801d5d00110080060840cc900004c807e081d37d0000c880a87f7a98004801b508002801cbd80002021c44002a0801cc900089080120805cbf00113c800a0af458001e021fb4000201c2f80090080152500e87880060802f7500753480d86fff7c0046080393d0748b080260800fa100262c805401fdcc0028080023b008694804408008150030d4803a4e3510001a0800503002d7c800674ce300012080048b003364800408063c500096c802008059b1000d0480064629b8000408009f70051f0800e08168c50010b4801878f75401a208000ef08005b3011d0102a60820c3f000cb4805c0800c6d18d97c853a2919e800640829f5d0005408020,
  0x8064ab024ea4805406a4d400065372f000460c16bc00360805999029778802043b2c80106080363700cf0c80fc1f8e1c0042080575f002490850008005cf0e4a7080ac0950c1f00001881501cec18000c022ce00036032ea4004a081b1f30018a0803603383c000a08020ef015d20807a0757fc00220800829047f88806e4cf28c0006080044f006700801c0800af30f118880260b7a8400340a25af700000c8038080e8e5003db4803c080010d1ad4b4802a447118001e08002650c7dbc8052083ead300013880a8080800f016878804405e1e00042082d1fd00074c813e0802f5702dee082a40808ce90111d88230038228010008010e700463881fa081aa4100161c805e0801c190132488078080b5e7007458804e03c3b400060800fd9216cf080180b07000032190c0c002409ac3c00421ffe70003a01eef40008057a6c000a080658f0013388068,
  0x79a1c000c080006d23643c80360893a510000188126080011b01113c80e618e5000160080022d00744083aa08007d3307624805e080007114ad508050028f70007ec053fc005e08004a9c41f288032080036d014d44802e080930b00064880fe38420c003c08062fb0006dc80420800d3d05a620804002b260003c08005cf5eab68808a05ace4004408050c9003e3c8070257f4c000c0c01a400122bd310002a4201d4001e04a76000080802627091190801eb6e4b40288080183b18d18c813002244c01e80801a210121c483060e7208003a02c28c00a8080015d080029502e7ad00020800c83011780802e080134f00b0ac802a0818f110000f0803008207e900021080321b03a40018087dabf000164803408096a7001e5480721c95f0001edb71c40060080159105e38c806008028490cf60c80361bc13800140800d850248c0801c073128005c3bd1d00096,
  0x26ec38000c01a700002608fd98b00001480cc3d33dc00060812a51001db081a40937d8005806f91800200953a80052219bf4004e080080f0aaa78807802dbb800020d840c0016ca7bf80026080025908a0c48084131534008a06be100094100000b0800059762169001e28332c00fc029c7c0132080163d0090f080ea61e9cc003e160c000180080074f01010081900244e001a00809f2f009460804e08653bd00005c8016178b480018080219702890880980800823016198803a08024bb002124802008256130000648048772ae4008408017b900226c815c08226b100010c80240801c19006c4480c00802ccf00094c80226decd800240800d3f02d1e0806608620830001d4802608006cd00773880281a96b800120801cb500162c800208398e700019082aa0836f4000c478194003808006530d0c3c801633dae800de081dd8b00168c8018,
  0x3709d4008c080509f004ffc8006080011b020a8080280801bf7004650803e6ca414001c08002d70233348036d49430004243c6140078080ca730022ec808c0801a03002ef480700bffdc002608001a550b1a880a8365458004c03297000bc080175d0055d880281cb5280012c83a0c0018535a94003207e790016c08002ab01b5e8801808027c5004e18808002e568014a0801c8101dac4801808096a90034ac86ee0800175080020b08c47900180817851001c68800212d4ec001008194c300021c80080803103002e64800602c758001e19bf4c00100801c090988148032124c88001e073ce400284a4f0c00140805a670012ac802208004c765922080084ae8d000702bf0b00036088884007e07477800b0082a7e10001b8801c08008c300e19082900802501084a7083829fed0c012e0808153000290802808aae0000e08001c10132d48016,
  0x8008210048a8800c75180000320b627c0024a09cc400040803bad00087c801e0800283007b30805a080b44300536480563fdff000ac08007370a69c8808c080195b1dd1c08568081a57f001b90801208010212c324480240807f8d000894800e02e468004c08001f7cd1bb08024080018d62da98803003f078003e1378b4006c513dcc001608013af0849a88038194c180028352668004a08009590da5248178081047b0001a48138080093500c6248038905a040006080366b04dfd8803c080e01d0003808054101ac80090514e280052080cdbb00018c801a0852a0000428006800240800251468930804a0811bc7000304804e0800101c0c9e080b2080146f005514813a1e48c8002208020270068dc801e0800a6f253e1880860881a2700016c8204b12df4038e04b738001408017b3020b30808e4e744c007a08001cf08002bd00bc61003c0804fcf0146d8812c08107cb0002508016,
  0xc97f8001401fbb00034081309f0023288396279c0c001808034c903c8dc801408064c9003de4802808472b5000054801e08263a1000be8809e080024149726c80467503f0005408061e1027dc8809e07b1e4002a56e49800a004669800740cffd0002a74135c012408148d300035480aa04b580030c3e0bd800360806c7d001cc4800c045e840004198414001e0851679000120806001f0e0002c080a64b000548803604b86c02400801181192e9c80f60800dc7008cf08012306e54001605da20006602765400480810661000b4c802c080614b00142c80160afc80002a0803d9700a0d48006068be00084080060d0155b880121c1acc010a2ae7e002160820a1100049481686949c40010740a24006c0801a510059ac80140804639000c8c806008000ef0532c480281098b4005a977d0001100814c39000fa08064,
  0x3c1b4000a0802da9042ca88050080830b0004a88010080002b1ea2a8809608002cf0077c4800c04ba5c000c08011c50b022c80060d42b00050080017f00f7d080840807f6d000ef880d20800a7b007034805a2075f0001c080fd99000708806608009f5023f34802a0800ffd0e3c28801e30bfdc00b008002f5007274809a060a08020601a23c04bc08156050026ec801e08007c953d2d8805e9d1814001a08054f70003b8802e0879b5f0000b48018080303b002d9c8096080017f08003130169810018181110000608000e947f4cc8078060c2400120802f0b0093f0802a1b930c004e080127905ebc08120080105100c3008008081ec3100035080160677640044080281b0d313c801e081a4b3001c00803c080035902e4d8804c0800167016290804e02da2c006e080229f0014d8809c0767c0008805f3d002c612a5c40064080452b006e1c80ae080007f0a5d8080a4080224f00432880de48fa0c0022,
  0x80127300200480c0259a3400060826941000078800e08011a100b69c80120827fc5000b78801c0260700054062cb800c608005c905b1c4815c0806b89004c2c805a6a3290010e083af8100029480ea1670a005760803ebd0160148002166190005404f19800540432e0001e08038c5001aec802808001c908001df00ea3d00020c665000228df20400740800eb72cea448054088f3e300001c80662909f0005408114710009e88030080082104b838801c9a94d00030096390005c091b28500002881020831a9b0001b481060800dd5084a0880e009af580004080026528cb00800c037938001e080790700459c8002a8e3980006080276d01ba648010093cf5500000c801e100001308000491db741006c080267b0062b88080494378009a0aa50f500000c83920806f7d00ba10840c080038f08005cf00c5290038080044906ac48800c0817edb002290808208029ab09fb4c800c08004bd0162e480a40abab40060,
  0x7f99cc00281540a40006080ed110001e0819e24540c004a0330700028080021d007d40802c04b29800280378180024080139302f07082540801e17004e68831c0800823069c30803c63cb58000e08034f1004f94808ac485680016028644003621051000721c8dd400440806a9300ab04800405cf64005a3ee1e800ba48572400184787dc00184aa7ec004a1dc8a000be08032f301299c800c088953d000114802c04043c008405f7bc0040080022d013aac80a80800d4f15b2d48056080059308e810801867888000240800b93031928802408002cf09dcd080c40805045001d8880f801c9e804d459963000a0092033d000030801a08018c70111ac8084080a93100052c801255f87000120881140006080307d000b00801208000ef056974800a080034700e6e880a8777798001e08a56470000b480020804b0d00a2888082,
  0x8024d900222c809e080006108000add2e15100361cf87400643445ec004208004ff04d4188002080020b06694c8010445554000608018fd02d588801410000b50193008064080e197007428803602a2dc000e08002c5032930810c081942f000348802c0800da300164080dc08008050063a8803c0804e790052508036293244002a06621000720f33b401ca50c88802500800167009d988036083af9700024c800e0802345001ab08058080138b001e0080620809725002cfc800618a690003a0e441400060803c710219f080a4080024b02c6488006080051521a54480226a37880020040d3802f408007eb05f2d082c8081970f0002a0800c0804ac5001368802c59017000220801733000d2c805c0802cdb002d2c80048af7d4000c080586d003534803c08007ed9b687480f8a3670c01e01253b4024657c1a0000c08624a10001488016080a2f70010ec8012b954b80030080018d00a1b8800e,
  0x80017f08001d301dae1007e0800b15005104801e081231f0002f880461523f4004808097eb00153c801401bc0400a0dad60c01d6acb0f800760805eb700731480de714450008a024324011c08027a700656c822e8ad52801d808006a30021d8819808007eb752748803e6ab1cc006a0841ef9000348803c066a8000780393f00014081a3f500039880c07e2878004607cdf4001e1165e00056060b3c00360245c8000a08025f7000c9c8030026fac00685592dc004201d74000180800de7004f70805808024af06cd20801a08007573a92a480f60844c09000040802201ef5400a4080b435004dfc80b208003ad04da3083203f65b0046e0803a0300232c80100818bcb00189c801208022e10189308002080024b0b8c7c800a081e7eb001158800e0800f952d772c801c100002f080003d1803fd0012080063d01f4a08062080016100c68c80040809a7500534c801422f2440190,
  0xa6fdac003208014d5038648800c080ee19001c308010080006702ab70804a4df3d4002408b9cff00006480360a06051000008800a064a7c00360802e6f005aa8802a0800bf501b8dc80c6080011508002770188e9032006a618007e0800c4144586480062abf200082085942b0000b4806808012fd00199c8004083d5fb0002ac80200806f11008624808e70f5180002090536d00001c800408001bb0301a4805008010f12b6474805e080076d1b2940801408001b70146788028080157f034c98801a73f684002e080091d00268880600f2328003c08046d3026700808621095c00ba080009701798080160804f8701bbdc8242081460f00253086180829eb1000320801c0ee7b8005008049b5000688805e080305b000e6480242dab9c003c080078b00c30c8042064a58000e0344fc003c080454903eb3c80340809cc1008f34803608003970049e080ae0800139053b8c801e100001d94ccc8800632a4d4002c08003fd0c8f2c8042,
  0x3e0284004e040060014a080bd71004c7c847408004eb064f648190080004908003e50f470500a8148bb400180800db7005994801a080b38100bd50801008000ad4c8f9080c8bc8460001008273890003c08012082bf27000174803e0801cb700fbe0804e08018b90026cc80ea05c450005a548e64002408016bd077be48016100003586a588809602dc6c00181cd19c00302bdf340060080005915bf7c80320802b4b005dc880340801609001a408098080074b00e39080060801d531730b4826206594001ee066afc002806e8ec00e409476400fc08078fb00071480260803121055a78802a7a7f04003a0801d71008ac081525f7e2401782ee594004e01adf0007e123c6c002c0e137400060262d00016080e73d00047480c2080058f28e700806408001cf024408803208122d100023c80187b5b0c009007177401863411c8026808036e303d638819e,
  0x8018490021b0801808050530004a0808407edb8001006079800f032ea8800b604f75c00340811a1d0001d4804e08057d1026c58803202d19400a0080035f32a57c819a08218690000708030080eea300631080ca0801ff302aaec81be0800251012da0806404e3d8000c4aad8000140fe2b8002a08020e3001bec80c0088844001c0f67a400320dbe3800520809faf00129c8018082965f0000fc8006080211300ae48800679e74400360800463080055d003991004a43977400b408c8a2900009482c20387f0002c257fc803180877377000118801208002dd7b4c048022080ae71000ba0802a1570a40092080016f0545d88004081f55300012080ba08047ed03c21c80f00ab5f40002080266f02e32880060800df328cf4c80d608007e1005bb0809c08000fb08001511cc429003c063a200038080922f004090801801ad40000608006a30021f4809c0800a931e1964801c080013d01686c80a4,
  0x414b0000a080189b00cabc800208e6580024a950d000040800d2b0018788012080bd1d0007bc800e08066890009b8802408007db00230080b210b504000e08002b308002e7007e81003a08009e30027248080a9f0e400ac0805afd01a784801408008dd0053d480a00230dc00ea08072110050e8818e1212ec004e080003d148840813808065f300029080600804751000a1080ba04ef7c00461f19d00030020af0001e11211c007e0800233045228801a08065570036bc8094080cdf100105c803008b898100003c8104080036d04cc8483ba08014e3000ac081f008002f90943e0803608038b70018fc80260800053b311288016080142f01b8ac8018082475d00033c801e080092b01749080242f30b800307266a8000c173a3000e408047390092588006080d2fd000144805c08002830303a4800c080214f0013fc809408001154130ac800e0b4cb8004e0a0aa4004c080006b080026907983d002a08004e10360608008,
  0x175b3c003c08016d3007df4804808010c90071ac802c0627ac001c146bd4003c035c1c00126d23d800200374a80060080bc23001258800a30882c001a0800c115b16b08010949350002c3abd18002e08021f107362c80ae041b2000302fb7400032080042502a49481060840bc500021083f808005ab02e36080640800b9302d0788020ba8d3800700b51880008080991f000ab880b40cd7000322033a5c006c16815c0002080010f068f2080460804bb500078c8036043e4800728c80bc007e86d8b8001a08022730066f4803c083018100064c801c08035e701a01c80aa0970b87000010808a080013d23887c800a13189800080b66ad5000008804208032c9005abc80400818f59001764807a08009d9a794a08028040a1000bcc4be38023e5de1b401a057d264006008000ef08001eb01972d005e0812eef0002a0801e8f9dfc043a,
  0xaf4cd4001008cbb3f00006c80627c7a10006059f5d000840487d8000c080132d004670802e13263c00ae080597b004698806c346d40016a099e1402c40807685019c1c819801ae9c00044df964002ab22be8004441563001f26b7484012c080010716b46c804e0f8e78001605283c001808002c5080035b00e7fd00120840d80006080010f01bf0c802a084027d0000788012080d3c9007bb480c00446c400b608000bf0852f8801c6254d0002a080029310b44480482b0e54007808012cd000d2c80080cf034002809e8ec000c08000df0298bc80120800191088560802a04296c000e0226d0002e195b94004e041dd8000c39eb2000063a4094003c08008e1479244803e080159b001ca0817e088cc410000248080059abc01320832ae900020081740800641011558843c08000ad17d4e080740209180076,
  0xa74b1000f8232a80000a026124006e08003f108007550066d1000a25623c000231b1a800780afa18000608001bb0aea1c806408044bd00039c8002083d4bf000550800408018d10295c8804a,
]

theorem S0 : RSFrame.seg 52065466000000 52065466997692 0x410400000110500114000114100000414410014410104104000000110004014114514001505415144505555504404554514555515555145551555545544554555544555555155155455155554554555545555555555145555555555555555555555555545555515555555555555545555555555555555555555555555555555555154555555555555555545555555155555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065465991808 0x0 D0 7607 = true := by decide +kernel

theorem F : RSFrame.finOK 52065466000000 52065467000000 52065466997692 0x410400000110500114000114100000414410014410104104000000110004014114514001505415144505555504404554514555515555145551555545544554555544555555155155455155554554555545555555555145555555555555555555555555545555515555555555555545555555555555555555555555555555555555154555555555555555545555555155555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065466 * 1000000 ≤ n → n < 52065467 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065466000000 52065465991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065466 <= b) (hhi : b < 52065467) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065466 52065467 RSData.cov b hb hlo hhi
