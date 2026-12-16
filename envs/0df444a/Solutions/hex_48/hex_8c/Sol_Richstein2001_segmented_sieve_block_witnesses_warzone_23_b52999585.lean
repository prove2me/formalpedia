-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999585
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:57.836643+00:00
-- url     : https://prove2.me/submissions/484a6b3b-2744-47e8-897c-a25f05be36b8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999585. Every even n in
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
  0x2ae8dc000408e142b000024805c0800517a4dea481c00803ec5006f8481d60802c69014530802408003ad079178802808003710ee30880120874a490001bc8050083358f00011c80fa03132000b00202c000160800c8907029c805a0807633006360802608024f500716c8018080285b017234804e08016e1015158800c3ed290000a08009051141d4806609147df000030803808007452977a08016b1a2cc003e0804dd701d6d880a80fbcf8033a330bf402a008018d700684c834203c27000740803cf70318f880521b85bc000c06be8c003004a5a400440800557531254806c08098dd0034fc805a3819e8002a080064701511c801c0802b690060e48024080023900da1c80540806fcb0045cc8056080457d000e3080063977a4002a0952f0005a08058150038e480460801eef0454b080020b963c00040261b4003211ab600006b9ef940010091659900003c80260800071d59fb89638,
  0x80065b017628801a0801d890802f4802a080066503b4708030080038f033dd080be0ca974016807da6c028e08020c309cc78802008022390874188004033f60000c866d4800201a0a08000cd25b10001e080156b027214817808127df00164480500802077004e34801e17eeb8030a0801e8f00e70c80380bcf03b000004801e86b47800540800251018dc080a630fd8c00ea080a3a90004e0800c0803901007f08801408019c70b19e08018080564b01ab10805413d218006026d268004209e264012608001cd20a71880c4d66f5000bc08014a1028fd8818608001a3051224816c085d4270002ac800c030e34003c82d6340026ccc8c8000a1e948c003c08055b7003f248060080146b22802480145ba29c002e080052f03e74880960822e13000b348030022b5400443e123c00a209683003b801c860000608001150281f48086080663b0015f88096,
  0x826f21000ab0805a080006525dc04804e083ffb50000c0801e2276f4008008523f700006480360800287005f98808208009490ce994801a080030190b960801608029a10029c48006026238009c08007ed194af0800e86d0ac00346bda14000e080044f08006ad003e91001098eef00090081065500153080381012600022080ab4003c0804f250030b48008080022d04f5d4800a080092bb89bc0802a080d687002c9480180800449316a4c80860800281070f70801217a214000a7ce40800d20813199001cd4807808011d70a691480a208002ef07db20817a497064005c0829ca100034481a2024bd0005a0492b400840801ec500252c840808005cb1ebae4801292c1c0001a03f16c008208001eb14a048802c080074f5bef70804e4ced8400487e5e5400248bce3400063ca3f000e20826293000384800cb9a75c007408427fd00056c802e024930002407b8b80048,
  0x80031312150c80cc0800065024e7c812008001cd00c42c80b408011454a5fec806cce87c40002085ab170002a8802a06d33c006cbcb844003c082b1210000dc80180805c7700043480f61e4e98001205c78c002208004a303d3808012080097704b564805406873c0008091eb7300001c83de08001bb3303b880a816d758012608021e9019ffc804e1f88b001ba0800097080026901d72500080854c25000094802e7a379000480801a112010c080120801039034bb4801e02046000389d46f0003009c51030000108064080044f003af881160d003400460d2e10002a080085100359480a80800c9d00abcc8066081a53f0017a0801a080077301b08c8022082410f000138801a01b6f4001663d0f80192019e54020008087b3008f9c81fe08024fb008e48846829d86800820800ceb06ce34800c565764001a08000bf88ff188004a6bc000038080187f002f3080183928a00028,
  0x80002508936480e408004430052d480f6080127903b838801826bf6800ba0e262c003614ecc80266073cf4002a1e213800820800371023214801a0800f4f186aa0803c0801f99002af8802a08014210031f48010b43c0c001a32188000042143080066800e44028a1d07b80238035f2800863e1ab400c00802c8100938c802e08008cb007440802a08006d300347480380800fd101939c805273147800c280e2d4005a0e6ea0005e0803eb902f514801e1f7208005c0808df5000b908300080016f020a50801e09b0a40024084bc1300025c8004080279d001ecc802a0217500002086a73b0000d4806031a1ac00040e46fc001a3b3bd000700800bc300429080a2362e5c009208000c7237de882146d57e001341351d8010804f4a8021402b800004e47d99c00480800ec30122ac806203b1b000a6,
  0x6b740003c071e880342080337300bb2481840801c09001c5c80080806bff000544801012920400440801ca51932f48016080151110b04880240a25d001380800e4b14286080fc37d9e8033208001fd0186c480120801c2d02242080340280980012080101f167fc48044070fb4002469ccbc0024080022d08004c701ca0d0004081aa530001bc802c16301c0016080059f0181508066080078b00942c804e0e3b980062bc39a4004608018c7000b5880ce081b0e300016c826a0ab2caf000008800a2540dc00802611dc0070080062f01635c80060800fa1002268806e1a687c00960d60c001aa4c1f9c001806de4c007e3829c0005401f688032e38c484008008003df1143ec803008008a5003ddc8052248358002008005a7059a588010047a48002402c250000e01cce4002a08001d300fe608058080033700bbb08072089ffa900006c80a8,
  0x8002770ef46c80240800869001b84802402202c000808085d30065bc801c22a4fc00680802ff50021f4809a0801d0900c108807e0841a71000504802c080112d1c5e2c801002e4ac000804972c01e603c9c80522080d5b900551c80c03a9c640018020a2c005a080100f08350080280802345028470803618972c00ec08033eb04e83c8070bee27c00a808029d500c00c80066ffed00086920cbc00100930a8900002480060800295116d18802aa8d74c007e0807e2b0001c8801a080108537c6c480a6080079d0f025880ea0801b65005814810208005cfc0e3d0800208025cd00074c801803878c00040815c4100090c80022a88d0002e0800e7507685484280800305045c44804e158788005a03472c000a080217302be008012080055162738480189ae7ec0006233520003ea1e3dc008808001df04cecc804a080b98d007d80804c0218580002080b3270007948012,
  0x800fd90bc1a88002080019905b2d480520b373001140800b57058d2880060803a03007974801e08002ef012b40801a0800f5b01c00c8090080e9d70002cc80120aec580006080ba170003a4804808006a1058f8480224eb4a80074063b0000f408012292a9408837e08177402ae08012470016c0801208037f700d4a48006084333f0000b080340b7a98004a3c37ac003a080017f080018d00be2100a8080003b080007110653100a210380c0006080038f00be80802451d278004498a9d0006c08004fdafa528800477e590002408004c7009498804a083f1f700020c802808000490e724c801a080c4f7001450801ea63e5c005a08030d100b68080466a287c0014059524002a0825efb00033884e008001a514877882d019a9d8000a0801c130019148018080f2ff0063cc809019848c000c080275f0156e4802a26d6d80098080179b202e6880ee2fe884001e080006ba52100804408a9a750000288052,
  0x9f1bdb0000088024080011b1a4920801c5734c8006c0800265018c90804802a0c0000c08008bd002da8802c100001f8b15908010080094d0236708006080172700585c802a080316103369080849c7758006c5e44f000a8080010f00f96083060805d4101308c81260af9c8016e11bc5c000e08005d51a0750804c1baab800aa0803139008d348090080098f01987c8064080017f30903c81f8ba95ac000602f100003e08000a704f394801807f90c00c65372c8004e0803ea104e32c80305d620c00600812a9900047c8006043300004608206270006cc802685b6b8004809020190000288078065518000408001cd152be080080215b0006acc5e44016a08001331399588226080040f080092f00387d02b205f898001e08002771cdcac801e0800083350340802c081f1410007e8808a3998140154080790700a0ec801e0f8f1001460bc81230000048006b492f80040,
  0x80001f167a6080269ca9ac004608236870000d880140dfea0000c08a638009a087355b0000e4803c080180705583c81824d168802a009171b700003881960802263018abc801a0806db1000f58808a0b033c003adb06f0000c080118100dde8813e3ab09c003014052c006e080090515a2a081ae511f74006e16bc880024104f2000a86e36f0022605c49c00080a6c840016084748f00004880081188980004080077300cdb080120800115080026500eb2d006e080009d039d70806a01e90c00b40856a4005404ef540050080489b0078bc80e40809d010053fc824428cb0c0090080a7230035c4801401d6740058ddd1bc008a6d7c70012c08006170800649002e69006808018550028b8801e0808285002eb4801c0a99ec00740805ca7008054807e10f3d0016808068d1000380810208043cf00505481860a52d010000108006c3b344001e,
  0x802ab900f3a880cc081c513001050800c793d8800aabd78bc000403396c004810d4fc002a08167cf000648802a108ce400320858c09000040800439acc80038623168001c070fb0002a0800293035c7c8024116d54004a5d44200072025aec001605f55000800283f000e2080a135000f6c82a608000c102a9c0803e22816400f406e61c009608002b3006510801808026f500228080f00801a7b00882081c2080044909a3d4803e4767e0004c0800c5f2b2ac881b2080abbb002614802801ade4002608007db002fc8806a21f114003e02681800180ac88110000088090445028000c0801d95174350800c50b1c8003c0d0640001613440c0026134a0800a80802c1700705880662346c4004608001b1009ae0824e0800223080025700b01501986d52cc0076081e5570001088014039f40005e080040f4e9e1c8012,
  0x818d3d0001ec80120800035088f5080c004aeb00006024234000e0800125215008803008023d5063338806a0808fc901185c801e694788001e022be40036080b40d0003f0801e3f383400c00b490c037a08bdc00436891474004e080004914b9c880720800f6700978c800e259348000406a9b000065d59dc005608033f100f9288030284d38014a08022850006ac80420805b01001000802a0826e4f000104803c2a6a34001e0800c4101a7e88016080055d035904800206a2c8004c16f350001e08008f5003ad480180801ad5000da4801802bca40024080683f01f0ec801a08001cd02dfc880f008026150008488028080007f02848880681a3168000608004810039948096041aa0012c0811461001a688408a8ec7803b4414470001c0800b6f008a18801408005271417f08004080017f0f20e8800891331800220981ea300000c80182bf92c001e,
  0x80011508001df011a3d00bcda65ac006a0821ca10013c88042080008b2d435c8042080110b003c00808604cb34004c0800529d5456c802c081d64d001b04809a0800cb3012c90814008014710c6ef080f02c78300462080068300328c805e08c878b000090802408000711f29a880bc4742b00090080123100121080a8080040900f1408034d01dd8000645cd1400423ddbf8002606f404004655bc90001217451c001408001b114b1bc8052d22400004e08005b304a04c80120d5240001a029a34001c053e5c008404ec24003608000e98482208048244f5006f203112c004c88887c00aa080e9b90007008006080124108267c80160800043091908801a080003b2803cc809c0816e7300182c80060804cf3000cd080360f0164004e080443b0027e8803001a3380040081cfe50008288024080005924d9208020079820005a08074ab011f24803a08063c50007088072,
  0xb2d18001275b4140054598f9c00240c5a55f00000480180803e0f014cd4801e080625301c928801006a578000ed9adec004e0cbe30001c0800595a01d78800208000ef19b5a4803a077a000072391f740114080819b004734845004bbac00020802231011bf081c60801f75184a04811404ee040032816bf8010008007e1084af88044931db0001608007d30ed7ec8032494c60003c02efb80046084f20500003c80480800b2d091b3c80240800565017c4c800208012d10049c0800c218b78000c0802905002db0801e091f38100001c80ae01bdb8004209760400c67dc548008e0801079002e74804e080002b0fd3b0808c08268ed000d58802a03e56402ca1dce7000b82800003a5ddc0c17a080033712096c82a80819ba3000104805a02f96800ac0804205027ed0803004f470008c085d8b100002880125a9f1c006a4ffc800096,
  0x15013c002e080068302569881341e74800078085066500007080040cb9e8005008025cd0078f8803aaa481c00e409d674007808008bd3c591c80b60825097000f50833616f39402f4080040703ba4480420806d9300e7288078080143b04e308800a08003370066fc80127c28d000800801efd00c0d0801e4b58340034080015d1c1ebcc02a3c24480102083291700027c807a01dc2000cc0ce818004008008ad0a0f9880380801a69048d58801008019ab0032b88012081ad5f001aac8056d62b6800720800649022d0c804c080683900678c800c0849627000294801e08002ab073668801408097930037f081360802fd1000b7c8582091c800126116f940032094a9000c63179d40016084f5430001f8815c0800283a4bda0800808057d302d370806c08028bd0e8b688072080035b027d64802a08395cf000040804608063b300591c8032055b10000608003df13c69480180800b1500a18c8006,
  0x82babd0003d080ac08029d50006a880080809c4900021881aa080215b007d9c8016082e44d000708801e1335e4002c6ce36c008a096d00000c0810f33000aa882b206dcac02260293b8003208005ab08007db003b8d000408005573b38bc802403984c00722a67e00002157f3400041cd274018208012b303b510802805334000aa0811ddd001aa481240800065048b4c809225f2800054080033d00a778802423f510001e08577bb0000d4812608002e305487880100800175080023b02548900360813db3000144809808074b1000b74802e06ff9000026e4acc005808033f10015cc80fc083330500006c80620803c5b002f80800a08027c1000654806ca49e5c01ce080470f000e88837a080add100062c801608008c3032e688060080136939187880489bb7e800e60803b810010cc802a08002950068488052080307100147c800e080121d028a9880460801feb056d84800e08012531d300080d809a01130000108006,
  0x8025bd000c90806001e210000808001196bc980802a1a67d400d808020e7054b1481c23ae23800b2085dc9d00027c801861e26400025ec520000a080f8b300360c802c08916f700007c809a089ff730000c08060325800004205ac0c003c0809c1100239480128f51a0009213b7f4005e080076100f90080660591cc00c805041c0040028644000c080827b00731480720282d800fe080944f0006ec81307bc90c00620846fe70002a880480803509001c5881320683fc002e327d98030608038dd0010ec8216828a8000206a76c00096080b0690009a4801eb33b780010080015b28c968802a08032ed02c9dc80569391d800e208006654c1a3c804a08045770004a08066cbcb54004803562c00120a65e0004e08003b300533c8052081e0e90001e080fe48a4b4000408e41c000e64a080001c391188005c,
  0x8010730081cc805a080007108001f7106b910006080cab50059648024080260b0254048018100003bc3f804805a080166d021f78808c0800b3f007f608270080032b00ab8080de0fd17403ae07b658014a398edc001e0800a814d2f188100038cb800b60a62d400040cb06400600812cd9000a1480542f517c004e055f20000802701000460800b1b1b498c802a8fd750000802fda0000a04554c004e08018d7003a5080061cdcdc0006b6d25800cc08002574533c080320c0cf400f6080108708b5b08070d6e0f001c208001c106b70c80060800a6f00660080200802b330006408064064a28002a5187e4001a7c0df00090082e97b00007084b0080682d0047b0820a08100fd003f8c8004610dac000ecd0058000c084c7f50001608028126690007408001c9082348805e08016cf08f49c80060835e0004e11a3fc000c084d33f00003c804e,
  0x80041904e4b080022ccb6c001808001a51129c4801e0ea7c000640806785002fe8800e083295f0001dc802e0800f7f134400801e080b9cb0004d4807856fed40050b4a55c00d6080062b002bf8815604ffec00e6039530005208dae2d00002480b043b7840034084af590001a4800c08150b5000dbc80381bb0e4007e1db7e000a8083e21b00011080300800ec31e43308078080d387004d8080300800d79017da0804c080ff0d001a28803c0ca5f000c209874401da100006726c888818c080704f0013408052080962f00102c806e066940001803ae70004008000f11ede9080600801bd9002550801ec92d84000608006d903be988032ba39d400fa08000c50ab63080cc0816cc100277882b82b7a78012e8a97fc0006c87740000c04bcf8008240000039784ac802c2b4b7c00240804205005c6c808208001910186008018052ef00014030f280022,
  0x800e7106005080b4046888008a08002a109c9f483ee053988001e0949903000024803828502c009c08000c72e20ac801e03879800ac08031270006c0803c08f8189000018801e0351cc001a09ed92700000880160804e3d001644802a08004fd08005cf0043c9003855fdc80034080002908000430f6181000c08015f71a36b880142b2ac00034080018d016ae8806e193aa400a00800b7b006f9c81340a51940042080308500103080224f5c0c002006388c001c080095f320e5c80f2068b30008a03616c002e08001250750c081283869f0003a0244ec004271593800182305f800662aa5840032934b680088dc048801800800ef90a0ea8809c080008b03ec1081b60813fcd0003e480d40800151020b34806c1727140042096e8270000208030423200004e0c547c022e63e2b800701be658021e083034d0001b480a03067bc007e,
  0x81618f002784800c080557900434480140801e4d00a294806cc49cac008803225c001a080f50b002f808054086aba70000b88088080322900070880e052ddc80154460560004a6cc37c006601ae00001e08018f501f25c8018044f2400ea0809d5b000f40806a01b0b400600693840030080589700a5cc805ac5272800022cd79c002a087a52500004080709cba6000326d5d04003c445b6405bc20c28c00120882547000078801e59390400a4080337f0006d480ea179c9000360421dc00be0803d85007c6880b41401c0008c080016101cfb8801e08008592227f4800a31c128003e019f9c004c0800409056bbc80806795340034325f8c00c0080006712eb4480120802a65038298801e02286c004808003b307a93480bc100003b048e2cc24c09280c003c0804e19000e84804608017f5095928812c3e61000038,
  0x8014a116002c805c080746b019cfc805847aaec00420d0ec0007e42e19c009e08098c300960880060802fa5000d6480640800a1f16b72c801a080649f014b008046081cf9100036c80260801c4b024e388016080118103aaf480120801c8d037ab88006d4b29c000208002ef040b28808e11271c01040cbd7400280800e6b086c348098080068516256c800a08000952521b08158080101f0025a0804205cffc059a1109780090080061100fbf880ac1c9a100006299ab4000268762000a601cb540042080074b008cd0800808000c50947c08120080006b02bc0080d208041b700bb94800c12937c006a08c2b00006084fbd10000e480320800101047b00800425fed8008c0801d69041360800a10f08c0024085ac43000054807e080000d080052718ac6900364d2554003008001f7015174815c08004451dc00480720848abb000120804208003cb00819c8138082cc8f00053482f4080061106c9fc80b4,
  0x80201105b5788018933eb8001411a9a0001e01b8d400240804a810004cc8024080010103109c8028027f9c003001f4ac002003756400b808001cd021f54808002ea24000a0503a0001ab5f9f4002208000a708001a50e50c9001408000b301774080105ef32000142b4fd802f40805f7700b5d08646080006b4ae5fc8018098706f00002480120801069002370803808000e50112c0802a08001af01eeec805403139c0072071da0002a6cc9c4000a89b4580072044ae4005a085a1f70000608006080012593c4d4800208006fb003950802808005090be980800664cbcc00860582f800160ce04c0068080739f0003448040080575f00987c802608000fb080026b059061009a080123107da9c801208003fb02d1988024080002f0800095287101002a0800a494a1744802a080dfd5003d0880b40810643000750800c090e5b7000018801e08013df0f5fc480603b1294057813cd740160,
  0x16a38c000a08003c795b398802a080015d11058c8002080c347002ed080880805cdd0088e0802612a3c400541995ac00243ea55400c01eb504002a084fba70000d0802e1000049aaccf4800e0800eb1002a388348080067f2ea638820809c20dd000018801a08008236705ec80dc080ed400200ae7cc03c4080031d008904808a0800c9d009f3080020805b970082e480240940e85000014801c0810b89003c6c805455be34001a1dacd0001612b7cc0078063dbc00f20691d000160a6398d00000c800e4197980022624b04002408026b30028ec807213ba38005008009f7045878804603d9bc001a01aac801567e3c04003c080503501be54801c08006d302855480ba087e2800564bbc8400dc1a52fc00980672ac03ac08000b30e2a94826012bc2c008e080010d01fce0811032a7c0002e89439c002a08001750921f0800c,
  0x9a3d8001e02c3fc000c02ee2c005a080546d001e7080dc06b1780014080654d01391081a2043c1400240874140056080d7b3000ce8802208b4b4100009c803e3c85e8005a18793c00d24cb80002d409e9b800060800c5f00279c8026346a00009aa4fa0c006008030a908aa7480560800fe90177e0804e28647400782128cc00f6085b9d30001e8802401b920002e0802ee7004ac48014411e8c001c0801e010b723480240802a4f032994801e0800cb30337e08056083674900008c801c20285400480860e5300021c80025306a800e203cf0c02000800053044aac814208000671531e082d8080518f0138d081c201a734001c080033b080041b00609d00240f0abc00ea068fe8007e1cf1ac002408000ad593a6c800c0800e5d08874c8014087f5bb00014c806c080246b05bb4480481b122c002a08491d100014880100800089029ec8806e,
  0xa3d7000065fcacc000e8c53a8005e5b4f940044365c2c011a0748f0006a080015d0800565022015003e0816c61000aa0802208004691b9eac80a4080b8f700124481ce080092f0fbc4883d20809da500bc448066413f4800d00800d3f13a4d88018100001f0994c8807e262c740048116214000205ed78005208008db001f8c8012c76f20012e03e80c003008026f5000b8c804208058c1000e20800418f9a8009e28c54400220845f950001c8802408461cb0000f0801217ac5400d27f561800725f2ac40006080024b0d6ae8804208018490250ec80146f6fd4005802946c0012045ee8010216cee4023a068be00212647dc40066080157f319f70801808001df008f80800a094503d00000c80780aa9c7100000c803808005c9999fbc8106080003b08000b525680101b0082e4ad00012080120f7d7c009802a8a4007202e3b80018,
  0x162a0000040ee2d80084d6a9700008080006b060da080e263486c00ea623808003601a91c002449ad0c00146581e4000a4f3f98000c08001c9080035b0111c1005c080144d007768801c0800b51002fd080200ac1f0000c3a8f98008205ba1c00440800c2f00829c80164071c00006089ac1b0000b4808c06b42c00180fb92c00ae083bb750000b0801001b9f0005008006fd015e9080360b441c00061fb518005e02280c0038080170f04720488620671880032081bda90003d480180801b2500790c80120b845000061dc434004c082656d000cb48006080025708002a501c2010002081dff500040480240805bfd0032a48066080025152b1d8803a080044f012384805c0800b1b0027ec803401afdc0042a28a90003803e5a000b201dab400205826ec00180bd83a7000004806a9b7c1800380e8558001c,
  0x139224004a0800b9b07385880520804625007cd4802c1a5d44000606cf8000180e9e90005e02c2bc000c080028d00efdc801a08005b31ac728805a0801ef700556483fa08085db0002a0805050000027b1ecec034080034700b0b880a808001f30124c880cc08005cb00ae90805608038c9002494846c080067f0f5c9480183a928400120890cb90000a8803e0828bfd0001fc8036091f5ff00001080460801df501ef0c800e0b93c80064ba7380004e0870c5d0001a480027454e0003c0807a27001778800a0963cc006c08081b30069b4804a07d9c800be7a19b40008090457f00004c808e07af400038b76010007c2490a8001a03a174008a080c3e90012d08072082093f00124c8060083e065000134804816c204010803cc74004608000351250408038080005356f1d0800a093abc00a2080fca70001c880300801c33008b38856612103c002e01cfb00038,
  0x6c0b8000a08000b502e52480080289e40046ace4380026080503f02a10c803c0806dcf0049ac804e0803dc901d06880100800fbb0764e88062ddf72c000a0800dc922c830800209b29e900001c80109978fc002607514001180801f1b020cd085063e805400be080e17f00031882c6081576d001b04802e08000b3026520807803a4d00062080006d0b18548064083440f000444805408013810271bc801e067a4000020806a8d00037c801e645080001c05ffb8001a080242900e2fc802a08e6c0000c085a38001c1036500018045fc0000e24a45c006608003fd27b9d8802a20077c008a01c07001fe32673402d40809c490042fc801208052ff001578809808fa06300005880cc083cf7f0001a081f852fff0021a04248c005408792fd00006c8036241488000c0800e270f40b0800c080025f21d78880d40abf700010240090008a,
  0x8001cd00add0800c080064102b3f8806008016250ec838800203eb9c004e080352d0098f8802a0845095000044801e01d37800280939d05000018804801a898002608cee3f00007c8058080032b72e37c804a080524501dff8815a080001d080045509dced04dc0ccc3403c648ab20001206c044000408000f10129fc8008080163d146b94801e059d08002a064984002408018d103916c80100801fd3033024800608125cb0001e0805a080632f000ce480540800b6f010b84800608003e53e7858802a0804a2301af94803c0801e710194ac81100804d6b0142ac802208003710800509006f79003208136db001ffc80520800043285f00803221e7ec001c05b104003e080036d026c78803408001fd01548080240795d8004a0817f9f000fac8822692920001008a840002c080120d00ff888010d89bb8002a0808e6900054c804e05e2180072081ec910002048042080e8510002d0804e023ae400cc08054a9027b948002,
  0xb74dc002808023b10b669480021c35b8004008106eb005b08801a0280b400306ae30400a085fb8403de229398006602781c001865dfcc000e0808785001820801e0809581000fa4801e0800977074218803602b0f4001c01a25c003c0bd11400140800e0900184c806403ee2c000208008f904b278801c1dc9a000803518600004080178d004968806608001bb01efe4802408042d3000474805c52b70c000c086dab3000094809a08007eb01f5c0807a081e7eb00017c80f4a4e71c037a08005950208d0833008005d5007d5081c608024af001254801e08ab58001808005c9007d58801409e22c7000010803408010690053e8803208004a9085cdc80a20f1760001604b06c00081ddfdc001c080144503285c803e6b6bd0001008008f5006510800e08040a900c764803c080033701d75c80b2080023b00ef88802a0828ced0006e4803c0285cc001e,
  0x8002e300b2bc8048099da400082e9a2400521628d0003c08001e700ade8817a0816c87000444804a85ced0000c0805999002f18802e080005902cfc4803208013c3000e38800c0831a75000740808a080326300a3fc8016bbf6800002324b44000a0e3d18004420f5a0002e0802b6f002b2c803208040f90012e080d208127f70009648090380a1c02a00844fc3000164821c15391c016e23b97800280807d0300a39880966ff5f40030082e4770000cc800c080365300aadc805008002a5011fe48142080059300ef7080e6080075705912c8030080408702033c8052080016f9a5120800808000e90218908058215b2000600804df9000ea08030080102b2b1940805a58863c0050080051117de0c80ca29fa780030b98a5800140800d790c6c7080463d167c004203d8c000500802d43009be080340803899002b988012080735b00b93480180807d8d003a4484b81b5bac006c,
  0xbb067b000004801e0800409007718805a08008ef01a9e480ee2e4508019a0a0d9c020e08006f7692688803c01dc70008447ecf8003c080033500753080e4084af950000a8802a0800133bc271c801e080135d019578800e0d7c740042080260b00278880580879f5d000108801a059df40102176ad0007e02a4dc032a0817dfd00010080340801b55007968800208510bf0000ec80ac080793f00c4bc800e04b9a0002202a2ac001e08450370002a083fe08045490004b4805817fcac003008036ad009984804804f5cc00120801c550d21e080782efef000620296240010038c1c00240842e8d00003c80e00809a130002fc802208000a708fdc0800e020a34001608000c508000e30f691900380802e9304e368800c086083b0001d0805a0a2f340078ada17c01320846e0d0000f88046081f4630004d480660800fb5001ef080e444a25806b40800e6b0058e08024080048b4b59888012,
  0xb4bb800020ae65c003412471c006c08008236ba69c809866163400580802fcf002a54803c05070c00067c4220007802a63000562721ac004609e928004e080026b3deffc801e08005ab005b20807808001b1038bb0800608064a30087fc802c081d0930002a4808808020b90041f48020082957f0001cc800a071688008001d27800101322b80078080226301fc38807208003a90c711c8014054f440082304f9800380371380090080134904d88880c4080123702ead0845e2153b4002810a7e4001e081546d0001988002080298301dc8c8012079d00027c08c87800c020ce4800340804681015c60806c080264b03b9e880080800823194fc880400800ef9006af880a80fba1801b80801ec50e1988800c0800b4700ce2080160801f85029604801207e4b000440aea8800b2281d6c001e0a85580056080243d01d864803c,
  0x8001372be7bc80244ef6fc0018084539500048c801e080094d927f00803819b37000341a2f98003019b558050621fb2c019808edfe300005c80fc080658d00214c802e3321d8006847a59800040800035595e60800c09bd48000c080006508000e53361b1006c08003cb004e4880780aca580050d6c1f8004085ed08000608003fb06660c8012081808b000408800e080614b000b3c801c080089b03689480201270040064114a5c003c0808131004584802a08224b90006308012b2d8d4006e4d617000347897f80056a708dc001e0839d07000320808e0802ba50007d4818815700401c80800c6128d23c831e10ad58007004ce78002a0800fa70d6f14804202edd0000e19816c00160800af1ad5ab8802c0803a6300b7d0801604e3cc0012080016720250080689b9db00016bba574001808092b9000ad4800608017ff062cb88060,
  0xb00440010084ae4b00006c806813df2c001ec700e8007208009a32c17dc802e080f8c9002e38803c08bb02700003080ae0800f9501722c83ae080356503a93884b01c3698006e0803d2100d13c801004a13c0018080009d08003a905c3f5004a04bf38007803a348007e06b71400040557f40036137328000c099a80004a080110b189d3480340d68e400200800e5d02180c805a70429000129e1b3c001c06a80c002a080042d126f60808c080068301dd0881441774c0037e08000a708000bf024db500727ba720002e13dbec001e0895c0500004880480800ce303a9f8807a0801837069cac8024054b2401ec0272cc00782f4d9c000c087428100005c806a08010c9000e28805a01f49400783a4514007208000530449408084c5e84800a85a54180024bd85e0001408016550091a88016080563f00290480026e6128000a,
  0x80184300093c80e608050b7002308839c08146990002b080f6091139100004480220800f674bfa2080360801ab10055a480500c3a6d5000004804c01b87c00aa14cf98001008c6a090000488008080009d6fc4b8803a08015bb111da4800e857a880028869c5800180e4648007e0800a6307d184805a0809e87000948801e09d52400240a76ac003e0800a3100cb788114083b455000070809a08142430000fc808008defb9000014804e0802a6b0c14c0800408003370055f8800c080250701afa082ca079f7404aa042dc8002014f7b8002473e970005808000e3034e008024054258001a0f45c4001808025f7002e6c801c080069d00789c806e080074f1ad1c0811e0807c67000e94802a21f930004a0806fbf008ddc801e174920001e0807f6300074c8064b25c2400141df9bc00820800287028d10809c08009f7086f8880020806c770004fc80460808bff0019f8801408005fbd51f408006,
  0x80429701dc88800c080043f936cf0800e084974d00016c801008000bf0f65f4c06201aab00040080630d0003308008080aa5d003ac0800c0802975002c7880600814e13001e68803408000fb4f47008030124e60010808048f7008730833206395c004008002ab007674800e080427d001ab080ba505b1c0024080029508d874807c0800935addbc480060800115990b10802c111068001e0800f170011cc802e08156bb00096080d476bab801200802fb30834c8806c6033a00034046ed8042e0808d0d002d8c8028080da8d00279c800c0800419006c9c802a088aa0003008002dd89d9c080080545b00036212164003c11b9ac00101d6424003602a9c0000e7f337c000408027a70fa1c480300801aff0f34bc800c0303fc0156082537b000468824c25c0e0010466303800765560a40026094fdbf000020805405cc78002a081967b0008cc801c080025900cd5c800c,
  0x80004308000e90b5fcd0012080122904a9f080b40859c5300030880401dd16800320800191678c04801e0af9b7f000008803a08105e3004efc800eaae8e800240fa8700004029118001a03f55c005e3522d802f40800dc701ce3082840803d800880d2438044a081217300087c800208117310008c0800a08011810022ec803e2a7df0000a03c57c005a08007bb050808804408005655231e08018083d361000250801204d294007008010a33d8534800e080026b0ba9b0801e02558c0010080031d106974801a341980001e5a1a2c0066026d28006ace9f34000608006a1180e88803c0d86600012142fec001e080003b0da1c080ba080422f009b94807a080a9850001b88166080010d2674bc80a405d1ac012c08003c700873480660800b933ce720808829a630031436ea5800c408ab2050000608012185c1c009e2d640000363c3f6400d6,
  0x45928002e08001390142bc803602d0900012cecc1c00b631eec000065efe340046081448500331880ea0800cb31d7d4480440802c39004364806c0802593001e1480829521d001a608000d308001f301b46d0066029348001008002ab187ab880360981e6b00000c80083175fc000c05dd240018085431f0001948004213da4002607ca60005808006df003d5080b40321480060639eb80108080188f000b8880c0080094d00511885ee080023b03f5c480140800779005fbc805a082345f000080807e028e8c003a08003358101b0808a035ebc004a080a04f000428800619a8ac00b208006cd009a08800c0800011080004f7ee461002c08011ef0094d8801825f958002a03dd24003613d278001c1f0920007a0ef2940058097f74002607aad0002a0296fc00420800b9b08a32880360d4194000608069970003e080360801391001ed48030,
  0x80055d04ec4c80240b96b2d000004807e0f2140001e0800ffd001a6c80060caa0800520801d210007ec8032025bd000640816e730006d8800c081e67d0007b080e60814953001e5c801007c524000c0800a3100225c807e0d5bd00002080109104ee448058a06e24002008006d3bac584806c0804d1b010de4809c08044590083748018081f0f30014e4804208016eb000b38800a04d964006c08025430014c480ba08139eb0020e8815808001990fbd2885ee08001b113013c8190080004708001b711e98d402a080018d017808802a0800fef0c987c80140d648c006a08000fb0800115348349003c029c700044a4ec5800340801fb5039e40801208032b700c324800e0801d87004300802a0802149003f1480421841d80012a441e4002e1256b8001407ec80002402e568000a0803e29000c6c804402df1c0060085c5f900010c801c033cb400660801b37006eb88012038724002a137b2006a4,
  0x1c7fec062a0800cbb873160813809c6bbb0000108046080071f020a3c803c0abf0c700000c805c02f7dc002808026dd0132fc8042080042504e2a0800c02a13800020807d030091ac8028088c49d00009c8038231e3c003008009051b53d4807011ad14004405654c008808c77ff000024803c08080f500063c803808686a100008c8036084ec430000b880040ad730000c044b38001208112c00960801675000f1880664301ac001e080048118f060804a759b24000a080009710e58880ae08000c104bdec8020080009d039314803a01fcf80018053628001e02c73c007a194c08000401d7c0000c8b2888001e630eac002008021c70fe1f4812408006df0ab6fc80140808f4b00023c8004080049d18c06c807e081c24f00199880180375d80018080095900a0388024080004f074910c07a027484074808000b51952f4800681ab00000e08025ab09a9948030,
  0x1e5c48000a3df4c400560a0798001001d058001a08024b508744c802208039a10136e0803863cc7000160508bc008c0807bef0091f4801c0816e070006548068020974003030ec54001208004fd08006170037a1003004e7c000601bf98000060800c910046dc80180800b235a108480580800bfb040adc800808054a9003fd4826e2d4c38070808003a1003d98803e04000c00040813fed0000cc8020080b6b3003afc801e08000834ca8d88046083c15100038480480800abd0dec6c8098083e011000094802233d788001a0807ed300176c803abc61600024080118d003e28800c0800067c70b00803e07750400240801e1708f93c802e028860001a080f421000104801e2f50300090080544900df108018083676f0000e0800a7ad80400ba08000e91cd4d88042086a70500003c803e080243d1005288088080151f02aa38800e082884900014c801e08006851b9230801e081523b000a4c81e0,
  0x80033b004a2c80360801ad70146488040080479900ec8880bc2718200054963f8800460884275000024808a080042702ac78807a659f54000a165c90006808035dd0295c080366838cc0012075fd0005408005cf0078f88006daae6c000c08a71290000d4805a05101000dc8f49d8014008a758055008004cd1d8d58801208044c9001734800e082ce8d000328804208b241b000064801208001bb1a2f90804008074e70020108002080ba2b00122c8046080006d07c62080381698b00022080292100165c801a0800a97192ff88018080009d1ec668804c083350b0002d0803e04219c00300802ea300b91480d60804dfb0083e881281434f8005e0800d79004a34801428d89c0036080109d0a66b880160801d9909b85c801408b7f770000648064083c03d00012c8258080002508000437512b5055e08000970800305021d81015c0431b8000208042b500038c8022085d2bd0001808002080a0330077748072080043f0d05888030,
  0x41af340004064cec00360804bbf00045080421ce09c00aa08000a30213c880460800cc70011648038a21e04003a23cb68007808021f50085c8818878e52800dc0bf670023005a8f003b20800b29049b9c804a107468004008000b502bc08805a14f8ec0042508e000012bb1d9c0062b16458000c0807295019900804208404590003bc805a080469d008d08804011554800143ac8a0009c24644800220802e5b003a8c8006355668002c14abc0004208010f30021748042080a59d000d28801c08000f10800337013801008c03a268002a15bf0c002e080692f000ca880ccbe58a0000812ab7002e20800d810e403481060810c8d0051c085520800a210102e480600bfe14005a06844800480801f1b0012a8802601cc64001817e7e4001e0801a7b040960805405e138004649d10c00420828aa70004088032,
  0x80a9df00165c807a20000079db9a0802e0801e490059c480840806511000dbc805a08108ad000468802a0801db3001584803608009fd0473e880360800cb3269994805a086defb000048826a08005ad1aa14482a60801ddb075ee881b0061788003c080184d007cb0811a075264001e0800259195c00802608001eb01cf3480360b57f1d00000880460c4e8400080d596400a22c9d98008a08008db01780c805a0800ef9032ba0800c1c15280024080026b1133c080181c1ed0001c080001f1763b8808401cfb000146eacc801ea080c62300041485240800b7b30cadc8022080048b025bd88006460e24001e080010d02490080a4036208003606ad3c002a080035900e998801208540cd00010c81920800133080018d1141d1000c0825e5300008880160202bc0014082b6930000a480060255580016080143b001b9c800829c2b400160587d000ba0800be1021b64809c0800623493dac802c08d9d40024,
  0xaee998032a5ecbdc013c08006414de8e4801805279400320279b800520800c9100795c801207f5600048124410002c0807ded001ad88042066b7400420800265110ad08016142ac4001a0800283143ad0800a080099b08475c801451506c007808007bb079e7c800408004d5186d74804e082dd490003c0804e080686901eabc800608492bf000288804e08041110004bc8230068b94006c339b54009add283001280801f51030d40840e0801ff30b865480ea2c06b000600800b2d09e4b08010080043f31d8b080322399ec002e0806c190006908048b869e0008008003df2f7ce0802a10a564003408001b703d17c803c082d4e1000a5c80240802b5500873c80a206a920000601d88c004808003fd1c44cc80120346e00032082a4c10000a480060a0390002808013df000ea080320de24400040374f4006608001336385f880021fff1c0028,
  0x1e91580010164e980042080041b005874805408000c529bf8c805a02f38800420803cf1002514807404903401a20810b9b0005588038062878003c08101230006a0802208012d103117c803208005a711fd988024080023b08002bd006971001002517000f008000c54ca8b080180800c7702bf8080aa081441300011c8096046100001c080311900e418801a08068ff000aac8100395a9c0036088f98000c177e10003c08008dd8ffa48803c0806f790005a0823a08019b11786bc803c0805bc90146f4816a6e43a002140826f801460807a5f008d7c800a08005774b877880367415f40056080bd5f00028080fa15bea40012080631d00592880506e8088002808009852d48188024040e90004203f1ec006208356d1000068802408005f3322ae0804e01a38c008a08c324b0000508004080036d08006c5006cd9003808006076820188162080a6f100124c8352555db000180dfe60002c,
  0x80248500689480c00ce9dc0050078e24013e08002cf7aeb4080180800a3d04fa30800ac615540002080325d0006c8803a03df140096124b180110080d40f001d98819e059dd40414675104002a87c200002e0889b2d0000b48012140e800038bbd9900010080018522713080026eec1c0064080040f01008c803c06d2fc004e0800035476850805a08004636f311480128f9fb8000601e4d4005a69f738002c0800a9770a1e0800a175efc000608002dd027f00801e049fbc007e0802f05073b188180080aec5005658802408033fd004380820012cf80007e02e9f4000603e368007e08d5deb000064812c08020630009c481d80a69a400960800209483b588080080010f02654882ca0801afb0a5a5480301dc45c004c4ec5ac003208141550000e8801008037df00bd78801210eb4c0042341f10001ec86214000e,
  0x3d54c8002a0821d55000594803c02f40c007e042780007e46e9cc000e08005f30156888022514bb4002a137010000620eaf400aa080454100055082c4080de830007188082080103f513d74810408008db00434c8100080062bc567848164025684016ca5d0bc004e08001990103e0801260d07400024fd038009402067000260801f9d000a34803c0df8ac0070080085f6de0848012080012502b1e8805a01e3e400922096500004080061705abe8801808048470017b880080800d0124ba088034277b000074107978009a08000ad05bbfc8174080de6d00630c82fc3113ec002448bdc4003c01a4ec010208d60af00004082405a3440018a6b4aec00123d12380030083e680018349938008a0366b4003eb96ed800523ab714004a8b89b0008430a13800e4080026539e0608082,
  0x8024a1021b0880780807895001da8805208002a14a1504809c080187f0028148012c6a488000e08c0ec002a0802581003d58801208006c50024ec802e08c5d71000018807e080368b01259480080805707000a0c80640350040156080336706fdf882c008028d9005f1880a2080af4f001f04800408089ff0094a4801a08013af008e58806444acf00048035940008c08013370919588012080388f02509483c00800e17002b3480462d55c80012193b0c008606e098006008003a189f818800a080220300480c8090083cf3b00054c80388d80b4002e05e9f80092152f8400163fa4b8004222f1940054082eebf00009c8020036d84001e0a3626f000010847a080183b10c46c80480246d4001608002590245a0800808001b7080040f02b8b10010082baa5000270805a7f1a2400140281740034080016701467c80260742a00004030ee800140cf4d0008208000f10ea4a48012,
  0xcf3d800140802e9d00056080100e3a00000208002e304ec8c8054080280d000d3c803a1630e0002008011a70022a080d23b71b4007c7f6fec03020802f51000800803609bc8400a80804c07003d54802808012cd15efdc802a0800fbb0244208014081c645001b28802a13502c00ae2eb718024408023d50be740800608001f3048144805637994800520e958c000608e96b30000188194097f30000a0800239006ad4807408001a345710c801046f77c0050080e19700328480728f60f00028080e1d10006c0807808018670048f08036350f9400780ac137900000c802a080188f00246080322f77dc000608017b300a730806408016d3001068829471f34000c0080cdd9007ec0800211e91c006c147ee400ba3dfbb000420831f4016608003cb0062a082060807faf00080c801c03939c003e080b947006fe080300802a9d010e8080d215452c0072,
  0x9fd9d700000c804803d80c0030bc124c00c008021f5000dec81fa08001910762a08030081c139000400804c0800fd9001488802408131dd0005a080200f6ce000640802d61004ea880ce08001d3268d2c80360801f7b0f42d08058080022302832080720f1ac4001e080006b08000c50465c100380ed490007008032f30092d0803e039fdc00b8310f8c048e6027e80094080035b16fec0803c08004c100e658803e080175d006c4c809447e77c006c12fad4001e0800fa301ac70802c01a668004605dc8400066bb020007a79b85c00a877383c02881a3fbc000a09807d9000018800c0807ed30148208014080013d080025f018bc9000a080df01000654803208013ff0534808012090276700001c804608007510b295080e00800e3b0d9310806608976cd00009480300231ec003a0800d85003cf0803008005a7003270807e02559c00ea080a46900054083e40802ba9007d88818c0e51a0000c,
  0x25188001e6099e4008608138a700053080cc080824f00447880120513c4000c080363500e42c82820357f8000a0782f4007e08015050df188803202923400340800ab5309834801450037400a0096039d00000c801e023ce8003808091c100ba9880060d9a3c00600800d87062d2c8034082640500078c811608000c108004b105c0a9003a1845b4004208060530022508006083d3d900030c8062080010f080044301c641006008002690ca900802e087370500003c824e03414800a20805999006a6c8034082059f0007148030080003d08002f90429cd0044032d34005e08dadbf000048836eca487c02e20801391009088801c3f7fe0000e044434001c0321cc00780606e4003c0800029080035f236875007a0215f0002a08031ff01141c802208005ab8d8328800c08009f503e58080447180880004081058f0016b0801e08050ef00057c801e4edf980020510e18001c0c3300001e,
  0xc546c00069a55700036080075700c93c8024080312702a3fc802a080a553001ba8806c2b029000020801b05001c34804621e58000120508140084080051100b25c804e080698300079880a208001bb1d3e2c804a081719d000220804e1ae18401000800fad001c7481c466ae7c03f68ee11000460801d1b082704802419986c005a20c448000202d0ac00586140f400140808a190003ac8004027b94007208409b7000180800e080148d06e57c80ee0332e8002c0c9cb000b201df6400a808637e10001a480300801021000fe4802060593c001c08075e500471c80967c1b98001a61af54003a023b5000203fb7d000d608001070fd4ac80ea72861000080800761028a00808e0a0dda300000c802012e1ec000408053ff01ec84803c41ba64018001dbbc04622969a0000808002870ea2b080a80802a650073008004,
  0x8001eb0dea2c800e080b807003f08802408003fb01c300800426b66800660801ce100ae2481340b9fcdf000004800c0800cb902c4d48070d0197c001406d86400120800a63007a80803c1000017cb1da8806c1b047000ae376e1c014808003c702100c83380803e630038ec824008001c1008624802208053ab01f47080060801c81002db4801e08013df001c98802c1493f0007c081f04b000e588006080103d00f6e4800608001eb08003d700d3e1002029cc60000c0801a2d005b5880f6110e04001c081865900051c802a0800989bbc29080180814ddd002e2080080b729000880810bf50006c080f2083d2fb0001548378080011508004c701b40d0028055b3c01280896101000044838a01ee3801440825feb000070801212f0140028084a2df00006c80240806295013fa4802a41bfe0002a14259c003c080047f004bcc8014080087100433c801c0800d810ec874803e0803e81063058802a08857650000748010080037303c6548084,
  0x803fad007e648016080269b00d710800e08017b303508c804803e1d40012087f4930000208016089c79700003c80ea44dd2007ee080036d0138a480040807973014f4c8048080015b079374800c082d41b00008480300802d43000bf4802c5f1a3400402de514004a0800a1f004028800c080a37300cef0802e0803ba500b7fc80020800d2105833080169b3d84000e0e8d1800340804511006ea0805408003fd073d288008081723d002048801c5aef10002605fc3c007c1993ec00320819033000608804e0800e9501142c801808075fb0025ac803c0d462c0036025a6800de0a7d640030312b8c02ac08028df0150c483d62a9708005407fdd0004a0fc1c40028423a14005a5532d8023026bb9800123727c4004608000c171ad688026836c2c000a0800101015408802a01a70c009041d3e4000e080317f000ae8800a0800257080029300a9450060,
  0x8036e9005f7080ded9896c025408010c900125c821c080017f3f148480400a7574004e080202701ac888026ad62cc03e80437c40026d71070000608ab9c1000034801c03711c0056027400002208108b30001448038963284001e08168490005b080220805ad300ea54801a080006d03bca8805a05d1dc003408002d705346c802a0dd6b80050023db800701129f80060258ac800f83192080040020f880026976594000a08007db1c342880e4080064d017df0815602d4ec02520806305000900817008f6e5900002080480803e23000a90808a080179b131a5c81f20a985800a8083b84b0001288016080229d012714800c0e0ebc001a080006508000df69245100460806e7b00c2948056080010f0179d880240805f110007d0803408721ab00004880240acc20019a31b2ec000c50b2ac0036025d48004c080224b12b3d0803659fc4c0044,
  0x800b150228d081020800e7506d6cc801008012b3001ddc802608010b119af608006089cf5b000094805e04162800240868e9700003080180800481008460800c082fbc70000a880060800611003b4c801408003d11b308c801c084ef8f0003e48078080227303cef480544e70bc000608083a700109880060800aa908b40480308bbc9c004e0800b47064f508008332d2000d62aebd400560802be7028688804096e05803b6080b7cb00a66c80120f89f8000a0803865000744802a080013d080019100e0d1002608047fb002134800438301c0006080004f08000c78731b1004e0804ac50118a480147d879c0016080ac0001e0817deb001c5c80125dd7a0016808002d708003130072910180080332f094f508006088bde700009c802008002e7934b94805e08031a9002e3880260805f2700932c800ca74c4400062717f800c60841b5500005c800c0804a6b00ace48046080062304fb78802001ad6800d8080bd590025e8801608000ad022c2c80de,
  0x806b9500405c8018080202d0029dc80120203a0003008a77bb0000c0803c08058ff000588800208007c901ca0c80543840bc004208030290019288012080e1b50033ac800c0b6f44005201a4a800380800ab5a07ac8803636ba5c002e08011a503180082780805b190005f083183c4de000642e3cc800840cb73000240802b3d0a1ce8803008653e90001388074084566d00008082702d32e0005a08001910602b48004080025f016554804208116dd000420801e0b2b840020ce8a74000c0800355080042d00bf85003a0809743004d58806608008e1019fec8026081439f0017c0802a08005e700307c80940800655159f3c80660864dd70001f8804208001df01c824801e08009592a0d388014234d9001da24aeac031e030160005266ad1c003008001bb071e44807808000e504185c803c0802051002724801e760818002a6c5a54004e444dc80068083cf79000418822ead21d400c6,
  0x1a724004e1a470800440805b49010210800c08003a1034058841208010af00797480060801f0d013878803c5bb0f000200800aed096f508022093fd65000024800e0805c0b003190802a01b47c002205b9080056200c2400521330680006082dbd500051c804a01d618002e1b4df400320800925003418848c31eaf000d208004190120a4800c080246700084480222f0f10001e42276c003808018ad04166c8028080199903a35c800608003c706bf588018080568d00f1c8804e080e68d003c0c80840542ac017a08005510121e081fe08002e7009a2c80020802d610072a080220858b4001808028970397d480aa08004d5025268803a39e34c00500813ab70001cc801e0810d27000938807c0aa8500032080011b015164809a08002cf0358f880a409be80300001080d0419790031a0814ca7000d3c8010080095f74aa2c804a08007eb02c61880460815bfb000abc805008834bb0000348004,
  0x6504080208080655f008b9880680803653000928813e08105bb003c6480a008008bf0fa44c800c0b89ec005608015b50064e8804608055790013bc81c208004cd008298800e0802e2d00d564800a0801069003948806204e37c0070080876b00ddac805c2eb8cc006c0800971251374808a08000ef00f46081481078b0004808e8000008082f809000770800405c3b80050080293f006938803a28e27c01ac080585502be0481a80725f401fa714b3800160853e09000294802a080139d10d0b8803c04fbc000120801e1712d554800e08009ad8c650080301f1ba00024089103100009882beb401040244080134300279c80020d99300028080004744a000802408061c7023e0880ba080146f04b5c4803c500b140014080215f015e5c80242a6fac003c0800ce3010c0c8046080058f003c7880c20800313075a848010080b4e300855c82b42e9054025008000f108003b90302c500683466ac0004,
  0x80137b1d80c88014bcc3f0000a01e8f4003208001c9070b5880100800e2f478308804e08001610364ec802403596400120482d0002603091c00040838c650000848030d784ac00140808cad0091e4806c0825a8700044c80f00803455082ab480280807925000dd4830618fae000ba026fac00080800d3f00200c8036081b27d0004f0800603a45c00360691e800ba08012d10a8074810e0802a130117e8848408cca0000608016d901e6cc80140800577069bcc806608018eb008560800a075b6400260803df3000c8080120800e3b002e9480280803fbf00660c8018b68bfc007a0801a3502ec1883dc9c0f3000620832a6100008c80040809463003c5480080839c130004dc804e080152b0c2a8880180800cc700ed88802e08000df08003a105a745000c08144e90001bc800624c3d8003801d318004c32fa00011c0801aa7004ac88088080033b08003ad0061f9001e02d7bc0260089c0c100002c805a,
  0x4270540082080059f083160819808030fd002970805008ff467000010801c394ab8004a0800b1101f244801008084cd000c6c80aa08fcd1b000050806c34e0c80010037ff8005008114df0002d88022080fbb1000804836c072e7c00060800335005190804a0802f41006afc8072b84bb8001e0800ed100119c80ea0dfc58003c08010a300a25082040804429044b288108081aa4d0000f880662a4f4c009a66d428001a043c1c000605b4780022080047f01155c801e08005c919ddd880069b8a34005a0800f6b050b688084080a4ef00beb080fc0809199000b88847cc97a00001608023a705e3a4803809c60f70000148004538104000e1c98400006080003b08001010d954d005e08982b1000108809c0513c0001408cbe8001c0800301012ea0802a483d14000e0bae90000608008bf0738f4801e0bc6c8008803ef58001e0800fef024e64802a08001df01567884f8,
  0x8000bfa69680802c7210a8002a0e9f840012031b70000408011e7001878803209680a700001c801e080f2f9002ee880248204c0004603516c003e0804bbb00200880c6d8c98c00340800419009bdc802a0800067044a908084080b3a5001c088236081432100053c80780827c9b0004c480340c51b40026080042500a34880525012c40014080121f1410748012086794f000028806cb3701000c00800c2f005d70802a0801f9d024574803a080008b6cadb8812608004270068ac80560804c1b0007d082e833c88000a60800d870106448018080062b063564809208084470059608034080044f00f7688096068b5c0024119124003808066b900073c80c40800bf5012a5c82700a85c4005401a5bc005608049e100c748801c03ed60008c080110b020a28804c08008511bf090802483d108000e898d9c00360801a050020e0807e0a27fc004808007136c58f4800c3e5aa4000c,
  0x15f4bc009c080033b01539c802032290c003a081a2a300070880321c45e4000402ba7c002c54638c002409bfd400e2080062b04369880e00fc83803d208139eb000b0c800a0860ec5000030839824a1e00016085c5cd00024c800e080031d012718809008225c50009c8800a080008b052a04801e080acd90004f8803c120090002408000f10d9ea8803c6f80d0000e094710d000034800a08026c30357c0803e08001a3053b04800401e8c40020080032b00517c8028080050302f5bc805a08016db0118c8806e2d9754005842fcb4005c27dc24001e0801127069938804608009ef012f0c800805e0fc00e808016550d2dd4802a08001a308001cf069f490116092fd3f0000148028aab89c000c080031d010a348048334e8400264facf8001c080c63500861081680800067080010d0d32c1005004f7e0003c07cd0800dedad01c01785b0d7c041608023330349f08028,
  0x89dcc00b601e21804680455c8002408000c1039500801e0800b030492ec801008028d50012248006080061701d35880480801c13122e0880b602736402ee0800a99029ec0801c08111a3000648800c01cd70005a080fc6100015c800e0802593025fa0806a0804847002934809208000df080013901ac99001e02f044001c63bd3c00b00800c91016c34801c0800aed00ca2c80ec08987d100002c801e0bb7080022080611b006f2480122950e0000c08001af01741880c801a788016808e97e900003881ea0800d8d00f1d4802a080016708002d705b3810006080006107ad3c81b8030944003ca7632c0004088c2e500002480960411480018080058f08007ed003cd9007808024df000858839241e924006a080055d05754080322f11b4000c08112b100141480040800851002124804483b21c00c4573aec000c01ea140080a032bc007e838dc800fa59235c0038080262900922c80b8,
  0x4137c024e08513110000b88174081522d000370801608000e53861e4801208fca0002a1be0ac00300740f4004e0800b1b073290806001e5d0001ea68174001808024c500063c803e0826ddf0002a8802a08045d90274e480604549840016100016f108498801e0817819002904800e08000c717bc70801c08007c9004cc8803c0800b9303b9a08078080068301557081fa080ae9b00716c8090080179506aa9c812c3018f4056e080a6d50001f88006081823500015c803cbfd2c4002a33ab30004e1bdefc005408b62c001408019fd001f94800601b21800161ded7c000e07cd500012cd117c003409415d700000c80140bddb400b20800f5b061458802a01c5e4002c082f4c00420834f73000278805e02f85c002457a2e400ce0b01f8003a082d25100009c816406e0cc00100808341000474805a88e9d800023089540028,
  0x26a7800e402d600005003b7a0008a080095907356480041ad00c000618427800780800053187e788072080257300351c80120810489000cc08008243470003c3bf678004e0810f6100020c8150081a6c90000d48060080aa59007e2c805e2a7500002408116a10024188072088971d00002480ec0819dff000fdc80288fbac4004e08007eb002bb08060080138b159f9080bc7ea7d800060b910ab000004808e08100a50000f0803e083814300005c81d401eab4000a08001e700a84880780801bef0a9218805a080018500d5fc8032080084101c57080ea0803d2d062c6c81d2085396300016880841368f0005a080260f0026dc812202e328000c076fa0000408002b3178488803c0831667000060802a08155fb0000b48062633bf8000a08002510ab8048020040934001c063b340032080124742e698802e087bf3100009c80e008009f5016f3c81860833eab0003508052083f1850001a4806c,
  0x8001d320c218812c02b520009a08000ad086e2c8006080003d08004190c8821000c7dd6a800420800871002d0c8054cd0a4c00080e63fc001e080009708001b70568110046081616500012c802603add8000a521c34002a080059500b8b0809e568e1c008e020c880048080006508001c1299e0903a80513a8000208096cb0006a480d608000a3080067f01954900c6080008b080029502979d0006311610003e0539bc00120800d85001490800a0811a5500020480aab096f800040800b4700144080209080000082081265900180c80060cc330000c05c29800600358c801ee032e5400f6081c44500025080240800295292a68805e08008235952b4807a0744280030045bf801daccae6403720d68a000040807d45000c48801874fe98004408005110235a08022c953ac0078080020902468480300f414c000c0822237000714801e080047f173808801a026a34005e,
  0xb1e218003002612800a00e842801f4099d425000020801208003c708004ff00f26d003a1645380006080364d01aa9c801e08000c1307200800614a0b40044080c81100022480060987a000240b18c8000a081c14b00021c8020080055100f55c8042507a4000220a6f40100000c8012070788030201b1fc04fecc3e980066080296f00058c8076080059902df60801a02e11400c440428c0054176b2c0012a8001800d423f93000060820a4d00017c80220809e17009720801e0800d1f004b8480383113d4000c03215c000a0801de108bd28809c080032916731080860819df3000454801e080353b006ea8803c196b700012096ab400ac08b818900006c81140800d8b0010ec837a080f50300210880d608009256e11ec800208007d3061ec8800a025c2c00260be0e8003a0301740002080078d006b5080d20800139014584820408002952e6bec8066,
  0x15e720003c08009c7b1abf8800a0801c2b0460a4803e080696b01daf8804e27593c00580fdb9c0002096a1800340806faf0031e080560ae704019207ec50008a080766f010f54856408001f74f7a048034dc989c0014080a6c100038c80663fc478004208000ad01c354800a08002ab017e80804e0800a6303f6fc800659fd48003808005db01fdd8807c097ad000bc080031d35012880be0389f4009c2907e4004a02e390001c08002e336742880200b460e500000880240b9a1000648193a800a20bf3c4003c185b14004e08000bf03d7d0800e080283d0043dc800c0892b2d000044806a080011538f0b8801408013df001d608084080df99005d88804e080208900170c80ac08014a10213e484ee080008301b60881300800175209da880920800d3d341e8480880800377017e44805a080095f00e88081401d5600000c0813f49000218803a13a6dc00681dc4d4001e,
  0x80055d02b88080703260a0003008002bd200040806608259e7000324810408042f100110c816e43c010046e0841fa100025c80228cf8b00014080025f00821880063625fc003c0907f4b00001c806c0252dc001c08019c70040ec804e080044f03fa688018086b1670000a8800608000b30588fc80782777f4001808023c9002b8c8078230bd400480804e2b00150c806c05d1d4003c5f53440024081397b000984802a068970003e088e0a50000ec801c08c244001404a72c005208044bf00081080740804847000a4880960804739006304808ec0a9e0078008000430e4de080ea081093d00026480080817b390025b480240731e4000c0299b40018080063d008eac801202847800121ff4b4001e0803f5f03f868801c06f150000208078bf0004248096026d40008a0800223036c14802e080001f08003372bb0f1005416099800540801ecb1276808026075b84002a,
  0x80013d1032c080782ecad000207cd990002a08001d302c6d480285351dc0008080198101c64c802208085a9001d28805a59169c00a86ca98c0032891eb0000c01f468003004a228005220a7a4000608017770f66a880660227c4001208000df0b8c68800e08021c70bb87c805a0805cd7001058804208002cf0090c4817e0897309000048847401f32002b496db28001010000d327e0e880124b2154005a19e780005604ef1c00360e1b38000a080166f002c04802a08017f3200d00803265c174002808002830094d480020814a1300047880a208001af013c34804c0a06a40032080ae8f002878801808096a70010a880400800df336118880320879e0b0000bc804808b9fc001c0800e7d045804801a080c25d0009988064a366b0015013a9700014677ca800780846a8f00011880ae45212c0036080031d01d270800c06df88000c,
  0x2914800060805b4b003c3c813808001511366ec8120080b8930001a4806e08059990065908054080002569761880a80804bad02598880600800f0700230880dc080214912bb8080060802e07044de480560800943100478805a0801a89031aec80cc215ddc0018980dac0142d029d8002ad18df40440080b0410035fc800a08004fd003a20802a081b2a70001ec80620803b45000a7880580818b59001128800613e954003008f5a470000248042086fb230000a880740800ed10142c082e0080002f08002393121810068bd31f000104ebf1000127c39d4003c08023ad03108c800e1303d80028086613d000048801e0803565000f6c806e08088eb0042d08010080017f0be110801e6c882c006e03d5f8000a08033b9022c7480745071e4002e03e3a000f8064b50015419e2e80018080c7ff0001f88096080035f00b6348092854f780090118768051c080c211001270804808004b10322608010,
  0xf2f800054082ba030000b8801c080098f007fe0806018c1e00036080fe63002ab4801a08088a500134080480800f6b0b509080be028104039208000e30123d0808a0e872c0006080010d04da5080720223f4001c04c194001231cd70002c080020b2b1428800c519c4002b01831e0001208001bb5c277c80540a70ac002c084a7530001b4800a09499801380800a21023d4880024b0c8c005801a874007a0512b0006c1c78480072058a2c0018080281b00b92c80100808bd500057c801eb955d8012c198270006217e0fc02e631c260001e08005a7590b5c80aa03203000d887cee0001205df7c00660401f0003078b410001609c2ac0036080082300a42880080801d530292d88066085ef0f00013c80ae8d320000340800841003b88801e080003b08001390f7a1d00261d4fb0008e01a7fc0036,
  0x800e4b02388c81560edbe801080801a8903a878801e099e30b00000c80380df444008a02cb18000c0e0ce0004e03aaec02200800985105ffc82f608041e70410c88012553cc40034081884100012c80268acd40004808000d3020350807c0299e8003208d50c700002c801c080887b00144c805c0816c4f0003a480a8022da4001c08007cd00326480140802ba301f4b48096080023b017228801c179bb0000e080051b0048048028080047f01374c801408785400245257dc006a0202e00068080f87b002d708022080e54b006fb480a8080059511ced4806c9d52f40126080b65700082881ac180000532c8c080820804d9b02be6c800e23a2e0003618d90c00e8064e9c05467d2788014ca03b4000060802911000c04800c4522fc000c0841e430001dc801c67ac64000e02a5b00022089325d00002480360801d9507c9808024085139b000048805c,
  0x80005305052c803c0ce22c008601e5d8002808001671cc0088036080314b00825c801408024b507241c801c509574000e080142f0092c080100800d030014a0801e0800115022ac4800e08560cb00005880a80a62169000008801c1c3a40003e210b14002a0801b2f00fd30801c02b78802b4080018d00cbf0804c066a080054041d30000e080015108005fb00aaa50090490d0c00b409b894012c3469f4027408009c7005fdc80626e24f801f60805e130004ec80480800a3d68a57c80080829f23000104801808001cf014374806a080296501d5388036087864001a094ab99000028803492409000061d7f0c00b408002a1044d0c80ae08006d37266008080144b000166080fbc5000264803e043aa800227e927c00a4080118d001d5c809008007f703ab5c81f0045714003608000498769c0811a09990c00383aeb84002857c45c0020a602bc004c,
  0x811ff90048648078080151700112c8084080f5cf000104800a104a00001808041b7007110803c08002570ef988801a6cb4d400220800a850025e0805a08001eb07833c80147226540204080277f021f5c806609ca6b300001081fc0800443024888803e08069f7018a6c80282776a400063b74e00042084cb40012206b680030228fa800140212f0007884a94000580ad4f0007208002ab0092c480f0080708d014a0c80420805b67000a08815808010bb002e58801c08062d5022560804e0800be9068424805a080558500525081c2448f74007896921c000e081c8a7000080806c080229f02267880cc0950f0001e02c174003c59c9a40028080637d00564c801a1b7718001e6ec74c000a08d2e800480803a31009e8880b0086174d0000b881381f6f580126080022301abf4805a08011a10d7318807c087268f000150800608013450190ec860c081e5470000fc8048,
  0xa0c170035c08befb7000028841a1e6554003c9cc14c008e093bcf7000030801421b108001c080909b005370801e08208e70000b480122959b0001e082343700081c809008016f903693c807a158360008a0248cc002a081ac33000f68803c0811a1f000380800a085b6c002c0803b7100fb448022aa47b0002a8ecc74001408616fd000194825c08090310011f481b810e07400fa046548017612b00c00ca094ba8012227dad40076065e0800140800ddb0012e08094073c08003e080a03f0002fc801e075e800046080018d02d96c803c08214e500051c805aaf3c68006c080102500d6b0802628dd74001808029d500550c8048080023300d75c80883a5f0c00121542f000200801813016b70805209b1f8500000c80660fc60001220800455099b5c82ee4934e0001008009850038408098140ab0002408082810023f8801e,
  0x8bb6d000580802a650007e0800208650c00dc082fdc70000e4801a08001c91d7130800a08003e50682a48012080032b203ad8800608004b1011e5c800e080049304fd50809608019c7000ae48090080465d006f5c803a08002bd398eb08048080050b25c2008012b450dc01ce01a1c0026408015250023e8800608004eb077664801e287a3000500800a310cf530836a0801319041e1480baca05a8006c08009234a81d0805042b4700048b4d840003005d0a0004275e8340018cf89cc0072080010f0232d8805806c2280032080085d9b6914802a080a3af000260805a055d2c007e0802717087e3080360800a810021ec80120218e0001c4a8d58006e0813c9700023c801608002ef0203a08030080004908001e710c50100c0080001f210480802c080474d0026f8803608000fb021d4c805a080b3f9000728804c70b3f0002c080846100e9d8808e08029870c222c800e080139f018d6080d033204000a8,
  0x8031f7000c3c806e0c795800ba0bab98f000004804208198d3000a00801202d2d4000408011fb001ca480140801f9700653c8042080184900fbf88004080e045001f20802a3326f4001208012c1155178800608014d5203304802a0801ae3058f98800c544a100012080023303c99c800e0800d21004670802808071cb0034e0809e55925c001e08004cd0056a8803a5f490c00126569d000060800b5d0032c48036081410d0001f88090201948005027ea0801b6077fec03280801ddb02accc823c8f20dc009a080c3250001b0800e080b4950032ec80220297f0007e08024dd00762c800e0811d4f004bf8801c080027708002dd034bc100aa080371b00cf1c805a327058005208006ad00339c80420807eb9007bf0801a3533e4003606d4f0007c0800acf2dbc2880300407b8000c0800b6504a700806e0800fa300155c82a00800dab00a72c806c08006850030648052b2da7800862845640006,
  0x803a310007b4800445312c001449f38400300800c9d0184fc805aacef68001e080163d1913ec805a08014cb001748803c080258d08bf108154046ed80068080985100a1988076196cbc0006080098901bd2080860804c1b0095fc82aa080004308000654aff4100500c27a006301eed40006a0208ec00320802fab086068800408076b7000c008002082ae0f00035c80227498080044078df00012080898100094c802a080eae5001ca88064086d18f0001b0801208eddc000c0b481c00300801d1b05760c801e0787f800320806cb30080fc808208008a508b650806c84f018003c080215b00daa0803206718c0042083157d0003b8800a0f933c00420800fef0010e080080801ec708f090809008019b1004550801e75991c0070080035b170fc480180801bf700a59c8096080001d3b5f988024d4d210001a080f0790008fc850408053e900354484ce01f088001c080011b01d8e08006,
  0x758c4c009806dbdc003a0804a87035b20800c02df78004a6f5abc036a08003d11372e080140545c801c8555368007608001a515aa9480440800071080019902f5e500a0084ecbb00003c80980ce6cc012a115530000c02791800260215d4000401d88c00620806ca1001ac080c41f9d58013833e208008a0804d5902ec14807e091d7e7000018800e08003a91b269c80ae0822955000340804c129f480066080285b0047048050080074f103d4480960893f00028080004f115bc080680e2570027a0800ed53f65f480ba08006110193f88032080692900070c80787cf1ec001c0a34c6b00000c801a628318015081ba3803ac080585b00045080d8123ea0006e0801e710c475c804008001a52ec11c800e081505f0013188082080046998c784804808003d12d6504807a080102b36e0608010080003d08000fb2ad201002c04d2b80024a4abe0005e08005d5002a248074,
  0x2dae40066028910009015b830055e0856d3100022480162958d80014080013d011f80801c08001e7011568802001f568000408007e1132f00807208043e7005364800e2a820000a25f1dcc025206a5080046080032b41e8cc805402292c001ed47e8800480d3b18002c0746c00034080008308000a703c7f9001e205fbc009003b364000608001f308005a700af51002a080267b04809c811008002ab1912cc809a0800493004db88038080085306d378807c088d9bf00006080200800e8f15df6080280804bcb00753080781d6be000ae0803d210020f4802c03db74002e080425b0342908198080890b0116a08078080006b08003df08da5100da080015d05a44c805208020110464e880200801543078f0881b40803ee7000c30805a0946ec0054080025f00f6fc802c08007e10020248054080010f08006cd00db05001e90c628007008005d1015b2880e60324a40036080051711b280808e0811ccf0003848030,
  0xd7af5c00cc0a32ec00883af0a40006081689d00114080360800fa3016dac80660800f53016c3880721227540144105aec016a0803a03069a78c21416ed200056893eac0024080065b00bbf4806a08064f9001338800c08002830c4440803008001d309bbe080264ae924023a08020e3001660801608008bdd9310480180aa8e4b00000c801a0800fd9007fd080d232aadc0136080099b00528080980801c330029b080881c134000560804e37000a7c803a8992e0002406db180020d410e80442080252700bff480307a9a0c007e080ec6f001d288024c34fb0000256072c002a0659a8000a081290700011480860803bcb008608802e1005fc0270c345b4000e5de920001e0802a8b007f24801c0807a2d0008ac814c0800a9302456c80120800277023e1080040662e8003c08000c79a0f50805a080003b0d635c804208022ed029928804403d8d0005a,
  0x800bf500a1dc801a059848001e091d4400363481300024081a22d0003f8800c0801d7101e910804e0d3a6c000a080fbc3005400804a08590d7000224804e08ad2c9000050806408002770d8c4880506eeee800540807835008cc08154080025f065ad880b409d3b0013a08016b502dfa4838a08a9c1b000038803008018b903ca8881ea416a240038174b24000a4da750000208997ab00006480280f38f400020aa5f9b0000088016080092f020ebc802c0cd2ac0160080403100560480122eba50002008000970334f0803401be88007ed740cc007435cf44004c100018527bc1c801e0806c5901ac7081b02376f001a00a022a30000108180080246700d49080a60234fc000c08083570004ec802c353e7c000a080011500d6e08012c8874c0026080159700221080e401ea4801380b1d2800d2080001d0957a481c60802029015378801adb51dc0030,
  0xaf1fe0001c857da8000e076f24004e0cba7000720800b8925722480d6557be0013208006f701f65c802c0809271003d6c87e0054b74000408018ad1081d480180b736c00020f3428001805b34800220802a2f04ffd4800c0ac20c000608000e5115e908048042840002008011c500db808012080ec69000944800c0801cc90015ac804e2f28e800240329e00016080028d22e53480a80801349229b0c80964a5788003e08010f1020a1c8004100c44008c0803b7b04c64c801c08016c3001c2c80080800e5948829480306ce324005a084e25100004081180800be100819081ce071f34039c250dac02d60880a6d0000f0802a0389c40020039fd4000608004b10bce3080180800199015340806c0d0f88000603be54000c22d15c0018080101f2de84c80460800b9b00a548801a1a40dc000a024540001408001bb040e988016,
  0x4b0600012080015b03413480140800b2900d9e480840828b7f00034c80a206e2b8001c0800a850027f08230080040f080050b004311004624da6400320806e890015808016081f2df0000fc8030080d433001e2480146b1d34002403841c0006080a88f00017881fe02c32400221bd2d8055e0806f4d00333c802474c0c400180801e8f00bd6c802a4bd1d0004a2e2d6c002a08001cd48483880780369e800220629040090118644002020b64c00480805ea500649c801c083ad1100030c802a0800de5006a98801e0f606c00240800cb3169e0c800c0cb46c00a2080158f000fa880b4080012508001911514d1000853264000660875840012119db0002a0b866e7000004800a08197b1000b28801408003590908c08066027db4000604b758004e0800f4f009644801e08f32e3000010805a0253ac000a0804a810005e88048286f68004e16314c003e,
  0x85b55f00010880da08145c90009ac807e0805e2b001b88801e092d85300002c8052080009708000c503121900180cb6b8003808026d50050788016081683d002124800208021dd029908808a023984001e034f8800b2080854f00297c802a0800d2d312fc080600803e0904b30080420811d25004d0480920f56180138080bb09003bf883ac0800281008e508048082da93000900801406d798003a0819b91000f6c80143bb61c004e08079c9004a6080540800e6b002e2880100803497047b0882a897eb680270124d08003a080dd1700072c8008824614000408003ad06006c805a03bdd80008031e5800067b2684001009b754001e080166f00e0708006d06efc0032080040901b5808034080060709766880f205eabc014e080138101a62882d2080016104255480340800335037df480660809e81000840801808006fd01b09080020823fb10008d4819008038cf002e2c802c0807e29004b5c8010080e66f0008ac802a,
  0x80092f01e53480020d253000d622b0fc0032020140001e2e79cc008e08725800720580ec0060080007f080025f13f68d00300808365003b7c807808007cf0befd480020e06500066086254b0001848096458e58015c0802417038540809a08869b3000054825e060090025804506001d62ba9bc000408364990000fc800eb22c70000ac7ddcc00780801fd30064d4802c0801a87058f9c807e080139100fb788006779a14001e08093f70019d08076080003b5db79c800808003fd00eefc81682d724c003a080b56f000390801aa4c9240004080059907de5c802a080035904f920809e080016100c8cc80185a52dc02f405c66c01f005fd6c00360a2cc000600f6300001a06b15c0018085494900002c80c46c12cc004a0800053148580816c0800e3501dfb8800c02d690001e080069dca470c8050080068301606c801e080059f157b8881a8,
  0x29a400016087a97d000054809806c1b4009a0802cdb0007b0802c0800a9f0554c8803c4a72e0001001e0c000205aa280003c080032b0f3908800c082467700125080601485d00040891ff0009208002dd12ff0480220804505025fc8801e080055108006fb003325002608052c301e1408258080092f08039080b40838dcb0006b8809008000a3080045d01668901aa080052f0799b480cc08002410d6dfc80580800617003b34803008026ef08ab4c807203c85800080800bc30087b8801c081ab8d0010e083540802c090018188014116cb0002e2800003bb011cc06ed3e8180010080079f0101e8801802a678003c0808f590129f0805401c57802d604ec9c002c6a28bc00480802225090d648078032144007280bb8000be051c5402660ad1b8001627ca740032044dc80036080069d00473c802a05fc08002801f158000c080317305c880802a0803a5b000984806c,
  0x803aa5005be08026097a6c00060800c41001f8880cc01a2d000160803e330029f482841dc3b4004208001af028ac8809008080f500a9e8826a085664b00029c82881fa0a4000a095e2000cc02ea28001e051204001209a4a2b000018801a0bd8cc0048080249b00dffc800c08057c500145c803a0800eef001ab88012b7a1ac0032080c149000a90809c080055700a2e880a020c6e8001a02498c005a0ecf90000a08015cd0ccb64801e08007459f7fe0806c08023f312cc788032080025f02d9f4800a080151f0040508020077c900076866004001848a104002a0617a0001807b510000c6a312802ca0e7c2405405d1df400563a3058001090da5800140804e35004f1080780808bd90109a0800a08003d1003cb4802c58138400103b1a8c0008080fe050001e4801e074398000608053db003b44807c0800c410056dc8002,
  0x80057703fc7c803c091864002e0800107017958801e0802af10568ec80200801e0701fdd480160805507006cf080560802cff0a508c8034080128f004e548182080089f005d88805a060a9c001e87cd4800466dcadc005a2966580074121be0018c64d9f8001c0800e7114cf70869601a3dc0006163de80002080025100bce480340aa01c0014500c14002e08005ad42781880660801c730135e4801e01aca000120b28cc000e080011500eea0809a056ae4001e08000df080028d093f9100b0080191b10907080400800dbd01ec90800c08008bf8a33d88062080df33002b9c805a7de540001608049030233ac80021cd1700052c74454006208000c508000f10121a9000c095d50002408003590d9e68806408015f7039a8080140801c1904d0088018b8eda800180a74e8001603c5640014481ffc00180821fc002208025cd005e508002080052724a5a48046,
  0xb9730000cca3f68001a57b65c00360801999001d48807008001bb08001eb04b28900f616dd84034808002f504106480cc0541a401e0080044501706480f63a1da800ae08002bdcbe11c80440800c95002b54803a0823f090005a0802c080524b0040a880400800065080006b027be9003e08d98a9000014803408000950bc16c801a0870d0001e5d641c003c07e4ac001808093b3007a24801208010bb0d2028802a086821f0000a4800608019b1005798808408006a10454c080520810933001494844008007d3014d34804804defc00520801cf916ed98800e78ecec0028080152b116ab4803208026dd06711880b408006f7003df08052080013d4b803480aa080b98d009cb880dc01d1000294105108002c901e80003c080137b0861088004243300001e5a1c8c005c089fcfb0000648016144ae0005a0800035066ec4808c14bb8c00ac12554401b63f03f00042092844d00000c81a0,
  0x80011bc188c880540800ce501f16080280800e592deeb080026f8fec0004080055d0095dc804a0803925036610801608000952132ac805a082955b0002d080860db0d4015a08000c70447f0800e0823fdb00032c80360b2309b000008803608014710cc874801008062a5004e3c8020085d2c004e3dd4e0007008005d50052808008080013d02c5f08096080fc5900182c82520800a75001e20852e923c0c003408000590800089073cbd004408000f104a86480182343640016020ef80030025758000608008ad20316c80b409779a900000c802008013df028064802808015c50245f4801208102790007b0800208b212d000014801c08004d501afdc805c906eec0094080358f000bdc802aa66800003c9751f8001208018e5003e04800e080263f0030c8801e0458d40028641cdc001e083639d000180804801ef300042601c74006e83d650003c109ac8003a080e8370004d4801808017a509102c8012,
  0x21b90007e0808a5f0012bc81fe084247b00014880d8caa5b800d0b685a8001422454001a40b027800a0080023929878880da02031400220801d710776408054059a78003c08200290001208032080022d0200b4802e08003130710a08056080708d01a284827a0804b1301f44080780c69900080082314700065081060800071080044f01f8cd0032bc456000961e943c003a0c5040004208004ff00d644802008058a9005a6481360800a81002c10805008049e500041080b20325ec0054081910b000114803e04bb780024080b01b00a0a080160b38a4001a210ec000ca0800ffb0546b4808c0270c400ca08022e500cf00803c08034370408188014367460004c08088eb004c0880021437dc004e080cf89001a088006080490d006d5483a014187c015e21e7e000e80800c0b04c05081aa0774fc001808098fb00071480360804d2f005520807808056890007508074,
  0x8020a106ff4881344a8ba0019c022c9800081fa048003a729ad400e00bc61401da082c13d0001f08246081be7b000ba480ac0803c170004bc801a090924f000038805e08016af27b754807e080035b0ab7e0802a83499c0012d7ca78000672fbac006808002c50547dc8016081f600020080357b0291e0800608042910018dc80280837dbf0002f4802a0800e7d03b790800218d7cc006c080055d00544c80940a815e700000c8498080005944976c80080deed4001c0349a4000c72a53c000c08562c0012aa68e000961111bc00021194d000726a4cd4005a081359b001b2880880804ded002fb8804e080b1f100069c804804efcc000e08016d90019c08054081cc130004188058087c85f00007880720800eed0022148008085216f00002c801208051a3002350804602441402840d0bf40060080008906eb54800a0800083080009d04fd59002610f5740036,
  0x800949002080825808006b902d7d08388a4064000aa080095f009d9c800608023330026208030080368b01d300804c305358000602ae7c003c0801bd700819c802cd7423c0054081497d0004e4807008009a90592a480080355dc00220801381020af0800c080834100217880440800107029c50802817244000060a49da500000c801e0b122800f03b617800ec08b20330000408010080029502fee0801808009fd075810809608012b900ad1c804e0455280060080082300f678830203949c0112496d40001208023ef001a7c80d208f95800200800eed0108c88034080718301ac1080380866cef0000a0806608003fd670c3480be08005fb0028088420aac7780014080091d2a6e50800c080663b0003e8800a080760f000e4c800e0800b1b002578804008628610000a88042bd52ec0008080895100e3ec80600a86f4000c080049d16682c80046a40ac002408000d3080037102fdb500c21b7a780190,
  0x80032b02f39482220ed9d800380806fd7000a28807808009f7045a888214080e8ed000150803c08027550010988002d8ca7c000a157c8000622445c4002a082c18900005880540800b2d01abc0806605201c008208000250800161367b3100121475dc005008006d3043fb4800415d6ec009608000e906a8188092080103d3854ec802a0801343072880801249af9c00fc0802fe700409c8076080015d3412f8803621cfe4001e0811401000390803e080028100c73c8018af3b2c00fc09e8f4043808004cf25f88c800a4b6a680030bda72800840801edd050dc0801403581800462e6fbc004ad151f800780800f4300401882521ce34c000a08003ad004e90801a08046df00047c80583ce60400840801da7025fa4802c0ea7b400524ccf98003e087d69300002c801c081b385000384801808002e70135fc80ba080082700eb5080120802ae3000a5c8050080dea10008e48066,
  0x81561f000220802e08001e700818480180a643d300000c804e026fe800080802dc7086378802a01ba6c001e08003f5012f98804e0fc64c001606f630002c08123e90003388012080543502170c83c6080521b005318813c08005db00ac508008080041b3e258080c608007551794f4801c82fe0c00140fd5dc001801c07c002e9499c8006608154c005a02aa08003c0808f3f00fc3080a20827adf00063c80e450a03c03560804325011ae8800a5b94dc0026a321a80006034f3c000c115d8c002a05c180001c0810ca30009d8802c6c6bb000ee08004a90071f480e4083844300012c81260801c73042c008182080067f0433b4804608003770fc3f080aa0301c4000c0802ce900a42c8010080550d00450c803608004b1038f88808402ff1000680de1a000280800c250023d0804a0784e4000a07eb8800500801b590012f8810608079cd00612c8090,
  0xa671c00260875be900002880642d4290001e026034001408007b526500c801e0801609000af0806417b8a8020008393bf000128804e1fd54c014208024df062748808c080067f08007cf00265100a04fc0b000480c47a0006874665000880303c0002c080819d000bc880104374d8001a1ec1ac001c0801807002c648042084df800240801ecb001ef080840cb178006e07340c005808204fb00120c803e0c958002643f113801140878a150000508082a1dc54004e081842b0007b080240800449013ed8803608277f70005f4800c0800f2500f47480804d161400d2084566500008080a608001bb08002bd00c14500267c7078004e0801ca500d4e4807c0d3ac4003c73df940054610914001a080065501160080be080125303c60c816e08000c5502c388138c4d898003e08390910000948094080175d0e7dd480421f22d002f4080b8d50091088044,
  0x1ef9c0000c080129710d8f88032149d1c00040864e4001a080175d093418805809505800fe081bd6f0006448060080243d0f0ea4804008ba04004201c5a8007e22c524000608002412f28308012108b4c007a0800a3d021728804001fae800240808fe10020d080d401d558003a080045d4a757c801e08019fd0242e880120ce3dc00aa080246b0219a0818672896c003408005d501b24c8296080042508005db006d41021008004cd27632080b20801fe700129c805c60895c010e0813e65002878804641dcb4000c08009ad0146ac803e382c580186384b8c001c1831bc004201b6000060a9e54000240802db508bc688030080b26d00154880a205e7f400440814dcd00010c80d20800a130035c88060769888003a0801a17004f44804e171a3800020be3b49000004819827cf04021a08022ed0051f08092052ba4004c08140d1000a148048,
  0xb92c5d00000481000773c4000602980800c60aa37c00bc342f4c0078080040900b89c802a0bc380000c08000b5065a888024035a20001821163000361ace9c00604df78c01840801855007584811608007d300faf081260800d5502e55c820e08bd4b500007881d0057c0800a065eab80008080063d00609880060814fef0000ac8028d36a34001e2d6060001e080077300377480660800755006f18804833f378022e0802b330034bc802a282ca8001a06b27c0028080465d00e36480141971bc003649c6c00096307cdc00122a3af0001c080008308000d3027649001e302694003208007cd5b86f8805a829d14000608002ef0e9a6880640800e9b0094508018030ae0007a0800be93e236c807c01dafc001a080008b01edc081262bcff40058081295b000fe4810a0806b75003cb0807e0eb70c060c0800cf10056bc802e,
  0x800ad9026d3c8008b05f6c000a10000434e7b308092442acc000489a69c004e6dc7e80062c6959c0064080092b01913480a4080195b00829c80460801ead005148800808003fd01e988805257a3bc000808008ad0073dc806608090730001a8801c0800977c6ba608008080010108001c913edf100c4020658048e08003ad9e5fac825060f36c011608003d7022f60809008000c108005a702b7c1005e12f2c40002081378d000a00800c080bb4f0013a8801e080014b080033d05f2ad000c084fd690000bc80120806e2901b6b0802e08002239b100c80249c8e4400260800f95034b80805808076630002d0807202424c0012470bc800500800e870360f880e80a52b8003808050a102e478803a1f185c00b608090230013d8807c020bb00600080006d04e1b081020818e29000204800208000530654c88016080263b00960c805a080007f08e3988014080001112fe0080241859f8000c01b7600028080003b0cb070803e,
  0xaa4b5c002a1f6b50002e16b62400f808292e100025c800c08001850346ac8030080019904ab4c801e08050c9000890800a08033c1021dbc80ba0816bfb0004f88078679d5802fc080016700b3008036a86c140048080058f004bc4842c1eed7c00be0800c110084f0805638090c003c082576300064c80100803d3700d20c805608051e30008c0801c0800089080015b054c79002a61191c003c08095bd000294803634a9d0001e0812125000324803608310b1000918800c5f217000d40249e80042080035500e06c80160801e4d02aaf8800c08001a50d2a20801a209b3400720352e80124080009d3dcec0814008006cd018d40807c08884ef000048828a0caa4e7000004839c080055d008294803408004e1007c5c804208006a13e58f0800808046a90029808034430c38003c4e37200096080004309180c80307ec8dc003269ecb000640ab828000e0271040066c14f000046,
  0x80fe570004b080d20804b3b000c6c80540800de707aeec80082cc30c00120811fa5000550803c080008b080073701bd2900a8168b4800a00800419017898875008000bf0800151025b490012022d04003e136ac8002209d77db00000c802c8792b400be08fcd000021c201400120ebb28007e080815f00037480d8080c17900049c8012080283f00a14880101214b80042080003508003f10949450012080007108003df059311001e080008b1ae41c80740801b231c493c80109ac734002c0800c1115ffd48006080cf79002eb88022059cac0012080020b0138008032247844001e28ebe007c629bac4002a08030a903d080800e080b62f002dd4800a043950007a3c1504005208012d10d3fc8806c080016105cb20800c080280d0014e880fc07dc70002c078ae8000408218890000908044080c4cf009b7880d208031db023384800441286c003817f17400660833f730001008006082cc5d0003ec8018,
  0x80955d00058c80300485740048080061700687480520808c7b004c808074080109100f8c8852c0806737000240803808004277eff70804c09039f1000018810808000590ad9e8802c080830b013f30803a0c37bc002c159694000a080059900ef70804e080004708000650c69fd0042080100300381081bc080279d0137888032501f5c00120800e5d00181080fa5425a400080590bc008208004eb08006170062890024db7380009c1e0438002010a218002a52660400422e8830029ebce7c4000e0804c99000998801c0800ad9006c60802a080480b0004a48030042bac005004dadc004e160df0002208011fb0ac35c80120800d01009eb886180801307176388809c08032a701c6e0805008006830827c0800c03aef800040806887000ea0809c0e053800500807e470042b8807208e535b00002c801e03b968001010008c30023288044080214f0bca80800a046fa4004a0d93a80094,
  0x545358003e03a13c005802e5540096035ac007701483a0005429e3b80022ca980c0006089a979000018806ecebad4001e33ba50000a080045d00c144800c08019b100e9ac800e7466f800040f9480000c080083f046c08804808001b796bb38800c08001df3a6d40800e044e9c002801c3bc002cb825d4008808016132c29a4803e0800e950fc35080480803e1d01ca60801c043ff800680800257080061f007b8900ba081a07d0003d4809a02847002ba1cfa3c00580809df100b4b4801208101c9002a78801a08074e70047248064080033d0048fc8036080426104458080600801bef001740826c08008330800905001c190112080006d577794805a08003a9013b90805a25c3d400d208dae79000018809004555800380800b7b0fcb68804008003350128588008080006b08005090729e9002a0c12219000004803001f2d4004009a23c001e209628008c2621b0007e,
  0x801b2f008aec82e897f6f403a8dd083400241a377c000ca3f23400100803929006c6c80548fbbe400301485fc003c0800067080012502466d001208165c7001c50801a08308a10006c48028080253100b574806208023f90038a88066080046303f4dc811e080022d0b09a08048a2807000200801f990fcf70801c0806a7b002c58803c02d360002408129fb003d088090190f080044080016728ac3080b4080004f05ed0880841b9980008208011c300d3748458b0c4a4003616b9e0034c085776300004880080802627003278802208016c3000d8c802c080836f00ed4c8016080a0210013b0801208000f11b6ef48006052ec0004a08095ad0012ec802a0800751061238803c0808a6d0033e08016045bc4002a080c59f001aa0806e08002952ffd44806a17bfb0000273bfac0016080157d023700801ece2e3c0074b2cd5c00a2045e0800de0801b4704592c80ba0689480028,
  0x49b6c4001808067c10159f4800a0803f7903021080180801e950121808074080215900bb2880ea08000c71bd52c803408015670bddd480a801a88c00b42d8de4013e0f7e1801b208509d700010c803a08000c55d36f0803e0800a670288648010087852700012c800e76ac48001c08352000080802af1000af08012b26e8c001e18a4900090080136900d2d0800a0374dc0012094db8004e46cc14007a080166d00192880dc0801645026bb0824204d86c007c03f3fc03a2095c3fd000030817a11801400800801fff002284802a0c6a48001c0862edb0000308014591778005408006ad00b7408028087cbc700003080320800e2702418480640427ec00382c28bc0016080006503ce88802c0302b00004177c1800680800dd300b3f8804c080110b01b060800e5fcd5c002a79b7f00064021168005008006830e8c1880a608002bd007b0c80a4,
  0x467430032a44232c00f80800a3947e3fc80ae0801931052370803003799000300802b13000550803647241400120270e000e40896a25000028801603810c0120121e84008608e5e0000408017d5022908801808072cd0090488020133c580090d1bb88005241e95c003e0a32861000008805ac1ec94002e08020e3054f1880662ea3c403f6073920007208091c10002dc80b057ff2c005e08054df0008a081fa44f7bc000a080041b028e48802c02758000181cefb0003a06813c005009509ad000014805e080002506a08081140800139016ff88036082a575000d74801e0800abd0d2d5080384a54c000a8080a6c100ac70800c080036d015ab8805a55e40c002a0808ed3005210804c0801bd901b3d88014092190f000010800c04521800e807da48021e0c1e87700000480ba07b778005e0800fb5104a8482de0f83000006,
  0x807525019b28802431f9a000e218711c00b6080010f0e4730817a8607040028080038b009c54803008009230020c4800e0801279054ad0800608044f900fefc8048083aa83000064802808017c90ca29c80620262400216080026b006fec801694387800560801ebb01d164803a0979f2900001880cc080170f06cab0803e2e15fc00120801b2301d4508012080136d010b1c80a20801b05001af8800677186c00040800b1b04eb04803801b28c009a080049304daf0801e05730c010e51cd3804082e61b8003214074c0054128e9400d608003f5097d7081140800f290094688032d5076c011a03d810004008331e500015081a4120618007208003a100be4480360800481115f68801a080e0d70006148006190628007e0802ddf0330a480360801d1b01d1d080180800cb55a49608022d3aa0c004e2169c000e408009f7607d58814a08006cd56823c8086080eb390018f88064,
  0x8102590000e880040803b89000420806c08000ef080035903bcb9007808003c7080052f005f2900f80804d5900152881000800bcf3e59f881aa0801ee30d13948282080b6630075f080081426c0001608092bf001fbc8084028854003608d17e30000608018080215b003f90802408013ed20ec38802020e47800d20800d03002594800c021ff40094bc3d24004a08001cf032d50803c0662c8034801e008004e81d30c003a08000b3069348802a0801181015e1c80c808375610000bc80280ee224003c0eca0c0038080063d11aa64801808002dd01687480ac405e040012be65300056020c540004080029301497c8062080092f002a58803a080595d005784840a0801073001a30801606e964000e23a80800226be5fc00605aa94401c20800c6d05f4c08002080095915467c8028080c109000294801e0802b6900d4d08014bc2438006c55abd000a608001c97bdd9482d65350980008,
  0x805047014ae8807c0800f072b0bf08026080093596418c80720804549000f4080ee0800641195594816a03fcb000ee1e7f1400020524f00040080009d043ef080d402bc2801a40802c17003ac0842c2ef7c800520e0754000e080019100a3d8800a080044552a0f4801e217998001e083f46f000054805408010a500381c800c1226040030080036d00735c80320801f39001a48804c0800269011a00800643c7f400080811e6f0025ac805a080bf000540801139030ed8801296251c007602ab5800181da01800f8080188502b77881da080386f00b4c4819809724400a60800dc9022cf880780802ba30058c88024080006b08000835d4831001228d52c014c085ca9500010c81c203f5b001620848b7d00010c803408001b1009bdc800208003a103f2808028513f3000480800e4b2234a0803204c1cc0024b1a5bc001e080ff070002a880040800827015750803c08005db01b1c88068,
  0x122884000c02c4bc001626ec50001a049c640018080b26d0001e4801230cfe80106080049307f8cc80a8080f38b0030cc80600b7bdc000e0814f470001308010123c3000689d8d0000780807e730003d081060313ec0074cf603400400800b5106963c8054294c840020415d5c004e080685d001ee8802e0329ac0026034cf00058080002b080003b239c410062082cc5700046c808e257e20053a0867240038080c4bb00412c804cd84104000e080f8b300116880d8903b4800d2083750b00035c804608000c520ce98816808000e32c7c48c00e08061c700494c8060046b04001e080021d04d0808016be36bc002614da48004808279cb0001e8801037a928003c08003290b3160802c082a839000698802a08678fb00002c802408007c9027f4c80120800133080028702b71900220826f41000084805a088fb0003c08012bf084bb88006080cd3f00054c8032,
  0x80325d0009b4802ad051f8001a366a3c001608005b3016b18807e080b1e5000144803c1ea7ac00783f25440066615fa800360801db300147c80383b897c0040d3848c001820204400020292480016355f8c00020b8fe8002e0809cd9000fb480362f28c0004a080819b00bad48016080000b0800355b4e1010026083f8530000a4803408007e1171e34800c1ad474003008002bd008cdc801e168168003c0800d8513c860804808005cf080af080840f46f800060a9524001e0855c000780800373192f3082a20800db70017bc81b4080004705d62480186c79bc00ae0806b27008d7880020802fab02b3048022795ff0003219d734038e080135d1eb430800608005d5068a9c80300800167011424801e08044ab0013f880980c05a80040024b880008020348004c08b921b000030802008000e378127080b226de04001e0800a81001b90803e,
  0x8005ab02d528802a8d8dcc00480819063001bb480120243f0002a080374900c7a48092be5488008208007bb5728bc803c0807ced000bf480c20b379800d0080511100736880024eb20c003a080149f0681c0801a173bcc00360802069001be080b20802047002814836808026d5007e9482c808000c708003d106cd5d015c080046300fe3480b00804bb5004d2c800a480930002c0417c800a608051c102c1e4802a08003fd00bfb880de08000f108001fd01a64d00140eb97c004e1094d8001e028e7400540bca8c002e080018508003350097690008080150b0d3a78804808002e303ccf8800a080092f018114800e063368002423e2e00016045804000c726e940054080be7f006a5c803e052cd8001e0801f9901732c83ea0801c8b0e6bd88222081adc7000134801e0a44c802ee080009d09d7d480462688000042661ddc0018064a040050374c9c0010090b25d0000548030,
  0x80366b052510803c08089db000428803010f478000406e9d000a8279d200104083b9d100029880346567f0028808017f30029a08002ad821c006c0812adf002924800c09e06c001c0b6bec0006080474b00040880140817e430007c080704f632000840803daf0077e88080080340f0389c8806c06410002f42fec58023e0a2a33b00000c80180803c0100ee4480b008079c9000fd480f608004e1034e20801e1f1704002e084b3b90000788066081fd7700084c803001caac00080800d69001444804001aea40024044784010408003a9043ba480a272d05801a217af3c0048080003d080023336f45d001e080076d50ee48800c3035700026083cb030001cc800a0800c410a8cf0800808009ef08722080422f671c0102b063d802b0343938031a62fc54013201e6e000040801a4d003dc8801a04de5400302df704000408571990001ec8012,
  0xc6744011603b7b8004008002c50af9c880300820c450003188078051f4800d8080006d105d98800c0803f910012c080905e0f200144080010d03a428809c0803f67054de080440801471019228801e08532790000ac80421b1b68003c01b6e00034025f0800a4080040f00fe50802408083e7014c088036084e9dd0001c480900a66c4000c2cf27c00a0082b055000654805008515d5000064800c081073f0037548222080091dd4dba882b81c98e80004d560900014069c38002e0818c230002f480c60801345002640808c080037115c6b8800c0800ce3004bb0809a080011b00d98c800c093ae3300003c804e08000f1124188802a080157f0093e4801408008710197e48016081a9a100018080a808008ef085110802a080095916763483860904a2f00001080fa0a482c004e3b1cc0006c080017f6bfc88801807c428003c080d2bf0005408014080106900195880581449a8006c13e7500020,
  0x8053ff000a6c806a0801b2f0017a08018080039700e0d0801e0eb89c006004df0400301147ec000808bfc350000148130080034700c44480540800c5b1566e4807808018772563bc82e85cd2f400ba6fecb8005c0805435000f50800a03e88c004e022020011a0819b7900021c801808002bd0610d48024080074b007224804a1a7e20001e0856a5f0000448024080cb290008d4805a8d3998002a21368c006c10778c005808039dd00420c801a08005295800d880608a5a98000408002950156f080ce08f2a7900001480ae0800a2103a058822e821a740060669ee4004c08007092dfb4c81ee08006c500bdb8809c08080ad008950804c08011fb06d5d880300800047080018505c3b9000293c7f4002a02e10000246a2a1800360877cc001c09f63c001e080b92f002d78802a059604003c34509c0012080009d08000ad0e9959002008003052906c881aa02845c01a8,
  0x800943b287f880f814f2a80034094ead7000030805a116f1c00f80805dc700ab0481360801169040ce0800c080018503ffd8800c0813f490011708054053358000e64282c00160801c8b007140800808222d70000b0803a08001150628a4800c0892af700006c800c02e1340026080011902b1c0808805487001500292b000181e78600032080025900b444802a08a830b0000288012080406702f0fc80ba1b1a5000602f9590058602679c00e003cd6c00f66a3e28001c083794f00006080240811ce3002028801e23a59400021bbf4800b81a6b08001a0941637000014803a0800dab0330c080184ff410004208006d31110cc807408083350008cc8012b3540000121d0f9c001208000fb027cc8808401b53000fa0802e850033cc8044080042506d744800c08000c1058034808208010bb0018d8803208002f916bc8c807c08000bf04bf6c8074040a240030,
  0x801f7b08742080200317e0000a36351c00da0b541800e80839cb300007880080802f0900fe08806608018d90008fc809407719c001e0805fcf0177d88024080337f000a80800e0801d7b01e274804c080049d075b0480300802861007af4803c08008e105da2c8060080149f0010bc80d210935000200800443036fb080480802ae30401c080ba08376010002fc80aca08b4c053614ea7800c4080026b317400802a025014003208467dd000058802803df380020081752b00081880180800a9906b51880540fa3600138080102106445080127e736c000c088b7c009a058e0000240afcc8006cd88ee0001a058c1c01d88a30cc00020803b710018688010080b249001278800607c6d400da0801f4900d438806408019ed1c03b08006138b04000c081ab8b000a14804a0802753005588818611c2c403ca080e53f00019880a40a726f9000010800c08047dd00570880e8,
  0x800e3500e28080243ba37800080804813000508800c222490005408013370035d88004080011b080092f010561001a06aef400840803dab016db4804e08006d3007f88801e08010870d6aa4808e08069e3002fd0800ca1c6b8008c6da5000048080b9b7006bf0815a181dac01ec08705eb00006c803c08005b32059ec803e0802d07007910803606125c002a04c4500018179e0000e402610804ba153594011a08010c907629080440800abd007b88801053e608001e080127d0016d4801a0800e7100fb9880284cb88800360f6474000603b910003810784000180800283052af080360b4cdc003c085727d00002c805208006790861788072080088321d3d480b408bab6f000024803805f80c0034103c74005c0f10fc001208e9441000058801608556e700008480140800239080028103a4d500f6080067f0043a8815c4fc9d0028e06385c02400387c4000a,
  0x8002a1d7058c803608008e13de480801a080aac5003584801e03da90000a0800065188b5c80e408007cd285a5c800e08000c1080024b01e17900ac080450500fcc0800e080041942c8fc80d208157a5000d008048180002f0776f080180810ba9000d4082d60801369196e8c837c080489b0003248002b045d800040802c9f0033f080420847f110004bc800608004b1031b00802c031b580076390144004408008c300e614801808294ef0000bc804204178000640802a6b0125e8806c199fe0001e08013d50070d480422350e0000815af10004208ac23100004481da08007ed006938801008095050049c880b062fb18001c05f6a0003e0b8954001803a86400240802c39003b3c802201f2d8002a0800115014f64803c0816f1b0003fc80c60815703000270802a080065b00e664802a0800061047d78806c08000e90800223039d51004a02d6dc00c408001611fc50c801808093dd00f1d483de49d7d801043bb7000040,
  0x8005bf0026f080361ad2fc00821a46c0001e02507400fc0801d7d0cbc64811613eee0028c083488f0000788158a7b28800964be6cc01da35c8880016127e9c006807d084003a04cd28002a080030100771c809c24075c00da69f23800b80800e1706e958806e1a20b4002a11cba80022147d5c001e02002800020802bfd0243c480160802ee7023b98803e08009ef33b49480221e3c18003c19d28000a403128803700c3738025a471fac00300c841401b053be7c0010083b91500021c800e0c0e98002481182000040806929012d38809015025800c063e958005403e19000380c7e2000a8080018d1a06b080a002b77000066d253400061fb82800140800f0701789080400800dcd0a3dd0804e080033703cfe4806212a0700064080f2b3000348801e,
  0x80134f00c954800e3a631801a2293d54016a8acbc0012a080bee7001c2c823602b780009c08000470dda2880220a613400380b886c100000480f408001bb080038b01a6dd001e08000c73540f080664fd3dc000e084a480024080026510964080c603377c001e081b18d000f58801e036b740016080269f1021b0802008027af00af108058c7a2e0003062f4c0000e156824001ca158240002080018505dc68800c08017f312149080460801ae302fd6c809c080240b00290481da9e4e28018608803c90000e480121b9b28001421a88001d8581730043408006a326dba880180969e8004e4aefb40046c8b0b00008080baa3000500801604f88400d20802e9d001ad0800808001cf0087a08018469090001208003d100c02c805a065698007806da98000a28a31c005608013492a74088024188860006a080649f0025bc800e,
  0xad5f64004c05427c0054080e92d00036c81d422d5ec00028cec78003c0800eb905489080360f6724002e026aa800681600d803580801efd11e5488044080108700aa2080d0080006b02ee00807a0801a2100560c81a20800dab30b44881b245df3c00d0080091d48d0d48008084134001298d6100022085710d0002048012037ed800c0302ad800622ec1ec001c0959e5f0000248036084c5cb00024080240805c0f000828802008022e1008408803c08342130001408018080159705af7081de088288500002480e608004cd36d9e8829208248e300012c80ae080023300661880da0808d410023e4804c4e53ac000e08000fb12b26080c4544a58000c01a40000900e63a000327e8834002411380c0022080155f154dd0808a022b9c0002080065322ce3880720804c6103e2fc80100800c4136d53c81da08005c991fc20805004658000a2080042d40d83c8064,
  0x80001f24d4a080300800eed001e008044093e3800340af5f002b41816e800640b44200026080015b0440d480360815bab00221880041c6e600060611d6000060d212c0090081e50b000174800e245ed8009a07dd6c001288af400002080357d0006d4802808000e9026b2c803008004490248c48156080175d064f20801e080006b0800397030955001a01f2b00064080055107fae8809284367400cc08004b100c95c86d61731c0001409e2b03000008800608079930013b4803c08ab440024b93ee4003c0802f81005c6c80700800d8b0072848030080006b080019108f91d001411fa9400289a688400480800047042ef48152074f680018075718001c039f0000780800cf704c7d080300b77500002080337304321480604f0f3400162592c0000c05bb1800660800841074f3480080d009c003a0800115304788806e0800167080021d038c5d0054,
  0x81b68500186c81aa08000350c78c081c801b0300048100004f042c60c012080074f049764802cd6670c008a22c3d0002a13e844001c08008050045cc800208009eb006b0080cc24c6c8000c080061700cdf081020805cc300110c80188adf24001e11bd20002e5dfe4c0174684d2c008c083f8dd00008c803a07fef0017c07fb680060080a1110033e8806a080afab0008ac802a24b61000500800c91483f70801257cd94000a0997c8004a028094010e02e9b80198085e47d0000b883660804fd9005b4c800a08002333a32d88030162d080020083d52b00008880480247880040574d28002407ed2000600592e001340bf5e801da15c754002e08003b908004fd00a21900ea0800aab0066fc803828786c00100801a9300939c802408010870910148054082b2a9000a74806e0c3998004e080a4ef0002fc8246a16c900058,
  0x80010d080050901bf15000a1c06080030080038f030588801a0e9c5400160800095080035b0c3bb9000801da28003611cfa400160800dc7003ea080787fc2f0001a0a30fc028e43b9e000303ca4800282084ef1f000344800a0801b4f03aba880060667ec005a01d268005408003cb02010080268fb2ac001611b0c8004208019ab0dc794803c080003508001fd440dcd00b6080089f015ee080060802513012de4806a0800251382140804a1766ec008808001f30695948054080110b0ce49c8002080683b0239b08040080378d001410807208009490921548006080098f05aa80807e08003f50534e480360808041005e68801e08001910f05ac806c08080ad011694807e080cfb30005e8801a0813507000cac80a672d788009e030db4000a08108c1002718805c129580002a7f79b4002811e80c004808003970fc8f48072080bc3b001e1881f4080003b0800851057c8101240804d050093a880680800a75003a88836a,
  0x803991001b6080561d9be4007e2bda6800167c02b40030092694000e0800f4d0e9a50801e0d522400e408007db00799c80580800071051edc81e20800cb3001c18802808ddb19000018803e0800f0b0034c48040086a42f0000e481560d3860003e8b8dfc00a8922da4000a08028ed015900801203e6f40038080bef9000f9480640800c890db414805631f448000c08000c502906080a211a91400721ca21801600800d8b06a518809e0460e4005e08003f522140080024bcd2400065c4a9000580800779102e40800208eff2300001486cc0800da321794c802844b77c005a1199a000d40800e7529a00880160800833003f248008045ecc0028ce5314001e04359000140d8668004e522ed4007007437c00f80800abd007fe480580800f0d002ba4800e032810001208006ad0022c4802208031c3002ce8809e08003cb2356848048,
  0x80811900060c803608026530b5200800c01c9f8004e17dc9c002008012530eca7c801c08025f700d9ec815e03971800488a5188025208485c009a0803bcb03b13080c20605b4006005e7e4010608004cd003de080620836c5f00013c800ac03a980018080a5a3000d68808a080004905abf4801e080049d08b5d8800c080055d2afab080e6080159700169c801631ba9800620801e3d0a7e248030030f5c002a0807dbf009c80812c08040b7001f2882da0803be301fcec808c02ffec0028080050300339c80b0487cfc021408008ad00639c8084080042d00789c800808037df0243ec8058080037317b2fc803208024f5005a688024080161915f010800408003b30692b880320cb2af700000482080801c4b00144c80c81ae4bc00fa08000e50664b0801404e0c80006080e25b005dec806408006ad32b05c802607f958001c080166f016e9082e84995c0007e08355b500012c800808087b300029c800a,
  0x11bc38000808000a718a1088042080044501496c80e237809000304453500014080dc51001dc880940688800080959f80000a080026909c954805408016b501ca4c801e080138b012258807a090389b00001c8132174e90001c080009702fc28804a08caec00e80801afb00ab6c80f818fd5400f608013570cd3a880ea0801fb500c5d4804c124e24003c0800851d370f480e00811ef30033c4819608c388000c080624b008d90801eca0c7400320800049185830804608019fd01539c800ec4130800b404d420022e1b8cfc003a080004708000c143cbf100149d46a8004002674800060773940030083d5fb00015c8056b61190004c084648018844190802581b5d98013208018c700235480040d45ec009c0800097080017f0211d500060803707002c28803c031950003808000670800185033c210028080079d11f850801208019b5006864800208060850002f8805e,
  0x801ebb004c28801e0cd71400360800f6701fca0806a025adc000807becc00c00800c6102c8dc804e08000e901ef2081fe0801567023d7c80283dc7f4003c0800265441d2c803008011ef0042cc8012084e7270001f8807e0801979001a9480fe08001070135e0c0460808fb300366c803202b9f0000a080280d005f04803c080587b0026dc80140360340040929574017402b56c03a808001b7030624804e14a3a8009c081f54700009080140800da3023fa8804009078cf000018806e795c1c003408a13e100003c80200802d07001174800665ae0800880817b87000978800ea376ec0006159e0000182a1490000601c03c0018080094338ac2c801e08003f100405880961b6dfc000608255430002e0809a08003292a6e34807407ef4401ae0800355015b88806c029010042208187ed0000dc803c08029bf0024a480768f06e800c208004a301b7b4804620ba280048,
  0x5a2a802340aff400060080164f001400809aad933400d2032da800aa2053ac001c3587c4005a0b9a480006149fac004808001d300a9ec8030398ed400a401fce4000a0cd3b00026080014b00fc9480460c2448000208005930a4abc80ba0800d030088c0805e70fe84006e0804c79000548801224fc34001e029518001c03a83000320c325c01543c006c001e08000b51d16a884e8080526d0003b880580891180050080023900c278808232e01400260860ac300011880340802be704e51080082cc0e0008a020804003611a3e000f001b980003a2a6ffc005a0800dff001518801e0809dc30006cc80b40800083040efc801e7782d8004a080024b0800251006c45009408002c50cf3e4801e080025983e0808002083339100032c8012563378003a04716c016a99d87001f2080060da277548252,
  0x6d4104002a0802f0b008980800408005290041b8800e08003d10199e48024087a540030080015d080076100e2fd00280800d2d0019d4802642cef80012080329900055480f40886f9b000024802a080116f00139880ae178efc00180826c8f00008480b40be284003808003290d89ec802408251dd00007480180800a970425ec808e0800a6f00564082a03ac38000aac6ee1c009c080076d0087ac8556080078b003d08800e0800409015bb4800a0800d79001cc88054080022300c4508014bf0b48006a08000590760bc80060804ccd0006a880260a84c4001c0802b31000d5c80300a2e940038115444005e1637b8005017f9d800180801cf3074ae880120809fb3001e8c80821739a000680f02f0008216d3640056081058f0051e08072adcc5400460802a13000bd08038080002b08000436e0f01005808010af024e1080c206436c00280800907b17fbc8146080f319000970808877a72001dc,
  0x827d630003bc802a08002772c33788058374598002c134b3000b40801bc5179f9881000800eb71f8228800e0820ac0012080015d359d288046465bf4000e0801f1b00e6e0805a20babc003a080356502c59881981985e800c80801597020eb8809602957c00040800ceb011e5c80b008000a354bcbc80941006d400240801c8d07ce5480960801ec1060e5880ba08004690688bc8102094b321000030807e04a3c400aa0800329009bc0801e1e3a4c0060082fecf000a64805ac364f0003008e959100001080de080010d01a57c803008008cb006584801631d7d8006204edac00be081ccd90006a8802a080015b0685ec806808303f50006bc80760801f91004ff88020740b28006a080015d1d16cc804a35d3d00046080105101d154807808071ad001aac806001b4a4041a74388002b4023f3800ac0801795002c4080ae0801087001a4c802c080006108008c302ed8d000a08008330208088092,
  0x82f903000204805608aa88001808009a90162288064080326b0092708012c1148400a20800257690dc8800603d38c000c0806ee900029480960800025173ce8815625e87c0116080019901bee0809a0298a4013401e5e4011e0811539003cd8809266aeec0064080683b0029648054080077386231482b408005159d3ab480220800af114dac8801208001910259d4806e0809da5000b08806c0808b0d011e9080180802c9f016b80800a0b888400900250a4003808006d9881af48096082398f0001f080b21ae61400020c1528027c07b430025010000295f295080500e6330003007bf700058063000003208001c1134c24803c08011d100674c80340dd2d403240803a670114248018080006507aafc802a95b41000540801d230008288056080064100620c801c0324fc006e080b0b10006f8802a098edd3000014806c033e2c004002363402e40803b8900ce3c8024,
  0xf5f1800060548fc003008006176e1f94801c0840b1f00003c80540826f8100018c806008042cb053dcc804a088d245000038801c08041ef0081f0806e0800b653f4a24807e08023630e09088084084776d000050814808001f75ad500802c0823f590000e880640806745002220802a0861fe50000fc80141a1004008a080048b006cb0800a08002f50154448014081a4c70001b480f608145ed000188808e08000fb08001c90605f500a401b1dc0010080011508002ef0184d500120801f390b4480802c21690800840833f5b000220801ecd673c00040800257011e1480a40801d6300b7a4804c089db0500006c80360801a3f00b7f0802608002510085fc81c002a444012c181b2401506b454c00d2081b9f70003a880241e4ce0002a080501b00d104801e080089b3158108186081f54006c56601c002c678fac003c080191502a3a4807e08047ed0056e08018080040901acb0815c032f680066029fe4006011632c00ac,
  0x1a43c009601be40010e59c61c00f008000b523706c82460800577550728807e0810639004734805640eb90001c03c1c8007e08058d300fccc800e08e30db000040801e10000298e454c8048025484003c0800aab02724480306a027c001221b0d801a8145f98010e02172c000e1bf6d0001e01b124001808009491270948082692e800182de24ec00101789a4027e0d0ee002c4080004f03b8a8803408387b30002708012024324002c9d46a4003608047bf0079d88072080737f00511c806a59e9b00002080060702993c8012080025f0c7b888060080018d03e1c8801001bcd800fc081750003c08000fb0162a8807a97ad64002807e2f4001830957c00500801d5d079ffc805e08150df0000d881b008056150005e880140800065030e008172650154056008008f901aaf480400b235c0042082bb1d0000788008,
  0x29f28000c080035b04ff80800e22cae4002a0800125012070801208009230080bc802e0803805023e50807201b12c0014080027704453c806a052a10013a080b875000314815408076b5006c3c8126080f2570008b8800249e4c4005e08007ed001ed880688d87f80016080015d03a0ec80260800ad92e7140804602820c003e0800dc711dcc8848408015430a94708008080050b8016e0800c07640800fa985404006608000d3094008804e0801229009b64803e0bde300088220da0000202be1c00b408471610002bc83005fbb1400521f83300014080017510ae7880188708380082071004004e08003a9623a78803e025b2c00100800e9b0202ec80140801df906a84c800a0387c00012151a340078312c9c002a0802db3068358800e13b5bc00104457dc0044113e0400220801e2b0fd7d0807e06aadc00320802f7d0023b08142,
  0x81bf2f00099c8054027a5c00360259500308080a0e500112080180819e670003508042081a70d0009348024080dc61004f2480120a0580002274b62c01700800c9d0c7ed482a605bc3000340801d351335a8801e080001308007f70d2ec5003c080059501bbac80f8033cf4001e080363b03cbd880d20800f4d018c6481120800c7705e20080080800dd502fd50804e084b4bb00034c802a46e1000004080166f01b6d8803c080110b000d8080ae083748100008480200803f3d00bcd480b80939e4700000c8080080bc4500133c804c0800a1f00474c814408000ef3c7b3c800c080013908a75c800608001df041910801801e30000aa02ac2c0064080009d080023b03de8500c60800aa9001ff8807808120f50001f88260080116f00be7880284e3798002c080036d08006df008b01003008009f700b7e0800c1611f8000604dbfc001c5f2d34005045866c00ba0807faf000a7083a808000590c2f60808a0223540022080e1f70026888078,
  0x2ae0400a80997ec0020080d943000fdc80220891d71000108824c0800773003960814a29f3dc00200a46ec01660807cf70084c080f21191dc009a2d9d3800a409e7e0022e1a94ec001610d958002408006070052508032080fe69005fd4801608005cb01a400800208032090008bc804e324e20001608082df00096c80f8080034718b8fc801c0801ab910a01c805408001eb254b7480420801433013620800e08000df08001072e0a3d004c0802cff01551c802c18ed7402760826189000158801075d8d800600801fd30b2fc88032496b74009a081d3cf001c508020182b30008273c4f4000cc89d54001a08000ef080011b0b1b61005208668770001a481b215c9e800121ad64c031890995c00be080003504cd588018080006702f2c8800e0800239236e048028080096b005ae4802a0800c070033d880300bfb68004e0801acf031efc80800800463016dbc801608000ef0991b08096,
  0xb0e0c01125547f0017c08000a7052868860401cb90000655c25400681276fc00160806fe30007f8800c0800f0b280cb08012080076d017c6480080308e4000a08002f900d218800208240fd0001cc80407e0d2c001803081c002c0c8a9af0000048016045210001e08032cf00078c802c080f12100173c80660800d550019f0802a0df664001c0991ec00200353e4004c01fa9400201504dc000c08e6a2500005c80421b1eb0004208008a500273481480816f9d0018cc82ae0800955a392a080341b4d880002099484002e080037300f7c8803ea076d4004eb47e800028d2153000a408003cb12c27883482816680132082d33d00029c8006081e761000bd8807c080007114a81080060ea39c0036185988005c080046300b2c0801604df4c005008002ab1c966c801c01f0a400180800ef90fb76c803c09f8f2b00000c8024,
  0x26d4000540f312800120daefc00d8032d140280081610300216c8006080002f81694880322263540082080079f009cf080500362f0000630a034003008006830347cc8042078a40007e08033a10713cc80644440e4001e080374f0369c080300800c5f0019e0807201a154001213a448003c080006707a760806608090af000684818e0818be30000c881c20800cb50a774c800a029d6004be23ebbc002e10f5180012080189d00852c809208000e58ac940802e08016f90025bc800c08024df0aab44801a0513c8004208032cb02575c80222a21900006080283100162c80062d17e800020ff02c008e081254b0001f8802c0801e8901724080702671e00044082a0e300026880045f8bf00006080134f01d85c80ae02a6780032080b4f700b0e4800a0800355006030802a181c8c002408721850001a480fe3675080088087bbed000168804a,
  0x800503080079f0040d9008a081683d0001ac822c166374000e0800293005e408082080177b04902c80a42a74a4003c29faec052eadd3a0000c080031301155880300804c9300218880280802c0f002028809008006070084d8801e08206950007a4806e55c0600016021b34007808012bf011a548026080024b0a8838802a080130d34733c80042ec53c008403e6ac00440801df50019f4800408000a74c167c800608014210185e88036a624140014031e7c0034080004f0609fc8054084aaaf000084804a080009d04798081e68f702c001608257f500106880840d8d80004e071ebc006e080016708002810167390084180500000a0800599005ed4861e08000670778b0806e2eee5c0004080026501620c80127861080018080080f7b6888806c084fefb000360801208000e308001c10835a5001e080018d040ec0805007616000040800d2b61dbf8800808007e10845d8802e0aa27400180801b910ae774809e,
  0x80b9150048848002080f605001108806c08006530037d080280800fad04410086d20800455007d94807e08002ab0800419018421002604b23c00fc081fe850006a48028763be4000e205eb000180800071325b80800608024190b3fcc801e027db8001c080181d0bb5008014021b48001c12fde0005c02e14800b42f888000d00803a13005be0800c0398880066094128700000c803c08096a100c35480928679a0001e080008b0a7ecc801e0800209080034700d6d900cc0800a9f00257082a42eab0804fe1ed224000208096a9001ec88012080696b014c3c8004080620900063c800c0800b479ed804801a0cc790004e414f5c00540812be3000274804608001a30171c0806c080006108b3f8802c080611300053080600802fd10903d0805e85896c007408197290010f4800c0832c5f0000ec80463f89e800440800581008200801c08009eb001f38801e035ae4017c0800989022d0c801e080055d0086788048,
  0x10001f30090d0801cc22518002618fb6c004269923800240803299037820805e08000c103495c802c06bc3c0090033334003a06565800020829b8100007c804e08001f7080023300e0390022081e4a30004a480360800f4d024dc8800e080009701fbf4800c0800c2f00310c800401db44003214cf3800720800ec30010b4802e080109d00cbb88258a211e80122808d8405ec0801f750009b48026138d7000460800a994baf74802613fc18002208006fb01233c8036082e4350001f8802c080823f010030801211d5b400220a7988008a835b84000808003370800427012afd00ae08023d500afd8800408000fb080056500e9a100602f1ea0001206162c0048081d5eb00149480320680f800120800e75013a5c8060080d0ab006d0c801e1136f8000c080127905c8f0805a48cfec0018bcbd7400360807151001c0080b808564bf00033080e4080220f011e68802089a9f8002e,
  0x8000b3031980808c81806800060800f4d027b74802eae510000f867249001440816999000518804e0483dc04e6080006b2d616080a808012b5056990800a0801597011d0c80061c78b00090080093500a35080300804faf004bf080483a2ba0005a07ce6c002408e8cc003c01fb240086080010101a9208156cbf024004c08039af061b0c808404ed140044080074b2224b4802a080143b003f38801c0675c0002c906b7800b2092ce0900000c8038080025927ec74805402c56c001201c0e8000a01a0040084082a20900069c802618cc20003a0815bef0000cc8018080026b1a3dfc808a08007c901fd88801207baec00840802b5500344480540812947000204805008001d300e20c802e0b94d8003e08111fd0003ec8028080004904544480e40800029143b7484da84fbd002d0043950005608001e700b1c480b4080871d00068c800a3ba828002c,
  0xb8eec000d2081012d00067480281f026c00060803847000cc080060e1294002002f37400480f523c004602b6980018080551b00547880020800a6102c77c802a0c955000100802ea30015f0801e3223bc001803cb9400443c1f7c0036aefd70004e0802383000a6c808e080392900112880f6063c540188080080f26cf84819c082e49900087c80e408003470363cc805c02f63c002413f31c001e019fa0005808028df003b708240080113901359081704ddfb000961109bc00b2296940003c1ff33800080806fa30013788006080139f0035e4802408003f103f8a4c0ea08020e7001e1080183ca5e0000608000c708000e901beb5001c0800c0b002a84801e20d7e0001201e7bc0008c75e2c00280804f3f000894805007ac6c0024080588d0031fc81d2089c10001808022a3006ba0807e28440c0002080043f075a608010,
  0x8019310075c08072b13b640048080134900c9cc8072080d04b0084d880540800dd3013d4080c206df8400122a10e8001607b6840032080082702b88880d0081210f000258839c02ab1002ca0b921400f0080041b08005f300669d003c0804bb30046748020555604005402c23c0006080105101d51080181e86e00078172a3000305e9a9000b4048db8001208000351ac5848084082ee67000554802e08003ad009ae080022f13a400040800f5b00144c800e08001c90588988018023798006c0801bbf05e51080ac4627680038085288009c080016f03ac70802208007d306063c80020802a2f04edb8803006e728007808008f50019e8803c024aa0001608001195fc97c80a8041bd400680f335c00780802b8d00e21c81180810e6500540c840408b6d59000064806403b8bc001408016d3013a24805e2a25800024082122700106880303f5148044c,
  0x61028002203072c003c08002570354fc809e080015b232a80809603abc4015c08002f5c0c88480c40400bc00c601c128001a08001d3bb9b8c81ce08014d5012cc884240645f00086086d921000034801008030590030fc807808003970570e480960803d0d05f98880080802a9d0072c8805a0803653045d54801e080a8a900155880ae15329c00060871fe10000408010080089f019020801205967c001e0800295009b4080c0080004308003351d244100364fa8d4000208000c1031e7080480868c00042082aa3900014c809c080150b035a7c8018080244103c4e4803c03d09c01680e805400544a3c8c00300496c4003c082e25300024481da080019101a91881da0c011df00000481ae0803a6700d0f88020080e2ab0002f88048093fc8000614ca3400100800a670df7f480068c85c00068081b64f0013d080be0dc8e4001a0259400016101bbc00140808db50002d48016,
  0x2d60500096dc900401380802a7300053c835ac92060000a0985a1900000c80ba080062f008bf8801e080d0c007e08153430001e0808c0802813003ea88004080332b00108080240800dd50135d880200800f4d135e68805808002396f088880326115ac002ab7aff0008e08043c700a0748006080ab730005288018080022300b59880509cc6e8000408020630ce49080480804e5300c30080300801bd119fc20801808001b706ff3080920802b7b02cb7c807c02454c002aafb00000320276340088080019904499480b60ab020001c08000e30800185062a49004a08165b900065c826208005d14f959081020802e3700072c84620819379000198809608009710625a4801a01f3d800b4083139d000a008066080115900aa6c80580802335001af4803c08013f900d0d4808608001b70d990080062144cc0012050db000100803ba701017080188c9280000202bda400460c3a500098080092f3e63c08024,
  0x13281403d65c6a480110080051502927882469680ec017808011a701b06c806604ae50004201e84c005a083af210001c88002083fb9300049c80160805c2f01c7b8802a3958d4004e1efc78001a022904004008475d50001ec803208b22000786da2100046080003b08001c925482d00060800259010938803e08000e501e4c4800408017091ff6a4801e0804483044a18806808003fd013d48803c0800e2746df9082d0,
]

theorem S0 : RSFrame.seg 52999585000000 52999585997366 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010411141010400541400554410454414001155150451054414414100004450414054010410411414114514515554015515110450550410514404145541410415500144400514150054545154015515450411510515554510114405400510554015115411544404140504515450410514414514555554550515510145454414055411514114555540510454110514555404554414114514514541510555550514115550515411415555555551555545545555455550511555551551555555511451555555555555554551555555555555550555555555555555555551555555555555555455415555555555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999584991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52999585000000 52999586000000 52999585997366 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010411141010400541400554410454414001155150451054414414100004450414054010410411414114514515554015515110450550410514404145541410415500144400514150054545154015515450411510515554510114405400510554015115411544404140504515450410514414514555554550515510145454414055411514114555540510454110514555404554414114514514541510555550514115550515411415555555551555545545555455550511555551551555555511451555555555555554551555555555555550555555555555555555551555555555555555455415555555555555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999585 * 1000000 ≤ n → n < 52999586 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999585000000 52999584991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999585 <= b) (hhi : b < 52999586) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999585 52999586 RSData.cov b hb hlo hhi
