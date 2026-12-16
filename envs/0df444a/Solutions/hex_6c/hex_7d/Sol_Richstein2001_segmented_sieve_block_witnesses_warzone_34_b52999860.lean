-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999860
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:26.875714+00:00
-- url     : https://prove2.me/submissions/b4f7b6b3-8d78-469c-bf17-5e6d1856c925

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999860. Every even n in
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
  0x80654d001c5c802608000a3035da080240804f870007b8802e08002ef080035500819d00120801fbb0221b8800c080015d01ab80806e0817c590002bc80281593840048276e1c004808580c001802da2c002a08001393048f0805a03fda4002c796fdc002e21211800545c2e600006ba318c000c083b8cd00039c801a01ef680010031188006208e744004c08007eb0049148006080179b0089408012023b5c004e1000005493e00809e08009a900300481780806f8300072c8140080038f0571b4810c08173ed00009c8182085fe67000058805224b184005a0802d49011b20801215c3e4000e0801ec5109660804c1d9628000c1911300002038e7c00121cfe580054080025101ae6080a0080020b01452080420ec004002c082f9e90000c4805810050c001ec78e58001a035144009608006476ad5a880060c13c400224724881638,
  0x11cb1800781c06b8005a051b8c03de0802ec100c518817a0800af13670ac803a01a5e0003208013df026674810c652434003e2676b801ec840070005a36052c005804167c000c0300cc009608009a9002da8803208014b1000d6c80280d56e4001249b1500066081b37f00084c80780ab9e4002a1003607003a80808a085ba2d0000848012116688003609597c002c2d31b4007e04499800040803c5b01698080020800c7300328c803a080028303e38880188eced8003008006490035e8800cd0dca000a80800b1b0447f0800e082b0cd00086c85f408534c700019c802e0827f2b00057080544f5d98000208000a736f77c80b80800dcd02c3ac801208093730008d0803e081adc100014c819e056b2800102182680036080035b4f4f9480501aabfc0004086712700009c80067566a8000c08004c7045ba0803c08000f1400e48801e,
  0x80a3490004ac80062577a0004608001fd710c3480a40804243004084811808013430028d4802c188b7c001208012cd0046a0800a0800097080033503609d003e08028d90081d0800c0767a8000607cf4c004e708530002208008210a44548092302278002408002a532362080820804b4900039c80b406b75400140a85e4006a8286d8001e4f5204068408007cf002a9c829a08149e10002408008080a5e30002908006086533900002c80400db8c400260bc3180036083391d00043c80460861973000060800847a430000608033a1016dcc80520800b032b8ae0803c0b1cd800143c5500000cce3b480060427b08007813f8e80010361d280032080005908001010e67a50018080e5210030bc800a1b0c3000065ce164001401a944002e08000470800061130561001e1a81dc000208003d116b620801e084483f00025480581a4a8c004a080222101b4a0803c,
  0x2ed298004a148a2c000a08b56370000308050303410002802d0600054080275f001f38802a13818c004e839a480006080039702496c801e194340002a259be4000e080020b08003ad022cd1005808001df00e520806008021950407a080601544a000742b3d380040080675b022ab880da2c146407bc9e95f4005861056c00621e7868000426c8b00008269300008e08005778a24fc803008b1c7f0000b4802016a35c0016138b280030274e180006091acd90000248048100001f07a4cc802c11b484002418473c0076080065502a270803c4179d8005c045ce000400e0ca00038080c70d002030807613df3403180800443352b5480a808914d7000024800c080103901719c802098f5ac005208000c754c4f880440800b5d3be880803c0e574801d80894a8025208008f500794480f00b57040014,
  0x242400026083621500061480120bb0d000406f357000180801f91015ba080204adee0001c41b458003e0800115080059901ee250052080a24d003d3880840801999004680803235824400421441780012080107b003c2c8048083156700035c800c0802e97004a8484da3361a80286080151f006d748140080004f08000c71bcc7d0046080020b080067f00d201000c0800bdd2d83e8801a79240c000422470c001aa2269800040807c8b00db90808a08000bf08000f1015d75009004989c006c0476dc002603815800160c7914001e08026ef07c7d0805c080e6d5000ce880600800043044818800c06a2e00034972978000e081bd2b00087480ba0e45f801ae080063d04e8c4812608013eb006d8081b8218870025808001c10ee4e0823408008dd0acda8800a080280300192c801e02116800060808f3f00408c802c080a4270028ac804e0800c25234718800cbc8df000a00800dc756d630800c,
  0x22a44000c04bd34001208000ad1f1f188004054db000c00a5f30008a66fad40044468c140012080793f0005b081ec08006a300f488837e0800061080010d11a7b50072080088304b3f8808825ed68001a08225b9000244803ac26ee0002a02691c008a45aab8001e0806caf003744800c082b4a700012c80860810c79000128818008161d7000f58813002f11800300800833118a2880540908b3b000030800808005f3009b208058058c50003c48a9680002080266900efb48010082dac100054c807e080bea90006d8802408029a1000a50803c0800101016ff880202547c800d8024548005208000a708001390effc5003c100a7c002a080148d08bbd8815e340e5c049808002571ec62c803c03b7c400b4080009d080014b0e67150016080003b092400805ac9893400982028c400dc080c0b500017480240809b170029dc8002593a080124080013d080015d1fb691004208000e301620c8006,
  0x1555e0005c051fe8000c1a1f70004082b9900024080e567005598800e88d0a4003c0802f4d0172cc8016080035b328458802a06d104005c1686bc00305edf9c004208038c50166d8804608003fb01aa0c801a08010211147b880420800d850b417c803410805400a8080010f20fb5c801808032c900fcb480320801319010d48801202b4fc000c080005302b87480780803199008d94805808006119a0b0c803e080015b012c708058080021d01188080b008053ab018260813208de1a300004c85321042c8004e080008b08000f1311e2d005a047fe800c00805ebb019a58800608004d55ec194802c45aba400aed23418000c08de1db000050800a08029ab006234801421866c003a0800287417600802a9a9c1400502a66c4005e0801139002910800e080d9b50047b480188b70e401d20716a000320801369011eac80840824151000ba4800408006475317748006080011b0333608026,
  0x1b0d58000a084c5a700024c80420801a1700cde08006080015b08005d501476d000e7a16280010080036d018b288014080020b030a70800a0800ffb00614481a40457a400c815e974000403e67c001408006f700598c81c60800445080044900c109008608034af00077c80660b7410004c080d1b1002058806c08050e3000480805606ea0400fa08137fb00042083d808005c900a890800c08002e70093a8801e2f77a4001e08005773449a0800808042d30419f0808408012af004bc8801c080863f0007b08038080035b0445a0804608002691bed0c800e08011fb0262d8801e08081430035e4803608028bd008f3080f6022e140054c709cc046c456a2c005001d92400220801bbf12dd40801e13c35c000208000ad023500808e080328d0013a48038157c5400420805ced01e8b080284e04e0001406e6a8001c0629400002a214840054032a040006c99c680022080221b0fd92c8372,
  0x8009ef0021a880c841bf280084160ee0001206ec240040082a7f700005480060800959004530800c08003f50064c8804e5a33e4000c08001f301046480620804ac500ad60802a08b91ad000014804e31f6d001da0826a3d000664800c021c34009ac86070001e080146b010fd4806001c08c005033adcc016e080089b0087c8801c0801529010200802002ddc0000a0800d4f011b5c806818d73c061e08037ab000aa0800402d3a800127e48b40006053508005011eaa80016080023b05876480360540f00024a3f9f8000e177b6c00d602ef2001320446f4004408042830007cc801c0804b25000bf4801e0800fa701f2c0803c5ffe3800360c6e34019408001338f315c801804204c00420800301081700805218e19c002c0af51c00820801d8705b500808609c0c40478080fd970009848014ca651c0132,
  0x800e1700eec880cc0800f4700ed008002080023b05b954839c0853bcd0000bc80484fc70c003401da3c003201b988004c0b9670002a08372c50007bc802a1ba3380048080174104dc58805a08003a101248c801e554fe8000608011c3008994800c0beb6c002601a4c8003c0831edf00014080e4086b5c9000038800406a2f0002608004bd15cdf4800a0c07b000a2b17c5c0078080c091000174804e0801d230837c0801402c768001606440400301b9dec008a098880100001880380336c800400ca368016e080080f0365648324080eea3001e6c81080802629002ff4805a0997e0009c049c38000208037610418ac801208020ab025340803c0800ffb18dac8800a082464003807c39c001e187df80012087df5900002c80421d4460003c0801feb004e6880040d9ce0001a04acbc027001db6c0066290a800004,
  0x84c080018080ac39000c38802a0800713072b7480720800f0d013460802a08001a507655c8048080522700046c803408020e3008b14800e28637800ba0bfd7c012c02728400c40850d40044080125f012d3481541b72240002080006502f7b080a20cc322b0000048016080007f08005ad052a41006c08030fd0133c88026080050900cf1c8040c9666c00381548ac003614a44001e608000a307939c83d62eef4800260351c400220852055000288806e080aed1002d2c807e080417b007ee0800408000b30213a880ce084919900008c802802fdb4002a7750680006080c8ed008424800608000610e580080cc04a028003602aa5c007a0a0718001e28d62c00a0080c7390034ec805aaf95480032b4c4c4011408000e91d142480040800a1f00921c806208012fd105e80800a080156b03150c80120814fad000168812c08066470015908044080ece900407883ba0800283011bcc802e,
  0x824445000090802c080268102e508801008185b10026b880422681f4000808b348b00007c800a0e2290007e024f9c000c0800551004ac48020415694000c08000b3248cb480720414e0017405a488037203132400461cdf88002464a4c00024080e0e30016388024080102b031bf08014080c1c30002a88084082cbf3000100802855cfb0002a08005950090fc8018080bbdb0071f4806808019c701e3a4804e093440025c0800c91006858809c0804e4f00a9b0809808006650cb7e080060808d4100d5a48016080019908001d3026599002c080da1500155080180e6f600010080082302cf4080440885f8007004a50800b40800cf106a4d0802c080a9bb009ce880e81799b803de08005db04b12c8002080083f02448880882c2fc80066085e20100021c800c098b35100000c806e03b3d8003c0287c0000c08033fd002b2880040804b6d017460803e080009708000e3023475002802934c0026,
  0x804d3300ba4480822d2f28003878fb680130043f6800ec05b36000580803f3705a6f0804a0814ced0000f480127c74c8003a08009e300462c80142cc26c00280804bdf008ed480c008023510099fc800e13103000120937371000034840212ff88021c08032a700379080100801763021330808aa4958c0050080512503b2848118081681d00252c806201ecf8003acc3a8c00540962aa900000c80060800b1b009a20809608026c3000a2c804a09016f9000020802a080c277003cac80460e5980000e5e7d14000a12a83000720800649003564806608029bf03102081762f16dc001601f06800860804025007a14805e08129d9000540807a118bf400ea0801073000d88846ed8802c00047a02d4009c08001bb07e624807e08001510a2ba08080a5c4a0003402581800080301180010080d98b000768800c080013327d710800e0800dc70013548022,
  0x76586400060800d3d1bc318805612e4d4007c03bb4400aa08001af01a41080f00800df30037108016080b47700189c803041903400840800a854284fc823c0801cf9000854808210000110d326080142ca2380016080155f0099e480420800e57029ec880306183a8009808000ef02dde880ca1b81fc01be0800bcf090d1880be080089b002bec803801a12c0012080359b0008c883007b0ae8000a081956b00021c80020b0480001c05674800800800af375b0a8802824b71800d808012474018f8801a0802b4f000794805e080e3570006a8802c11f000010e081217500022c813208019cf00ad8080d609246c0054026de4004208004b108c8688002080074b017ffc805e08011fb01477880367c029c0464244d8c00f608010f301dde8801009a651f000018800ed6a0cc00047d667c001208000ef101ee08054603648005a097d26300000c8030080047f94575c814c,
  0x12545c003011c77400480800f2905065c8072031f30007802df800520080135701eb4080140c2b28001608000df08001150141250032093e379000038800c1d99900028066660001817763000782736000038080010d01a9b0812a080374f002034813453929c000a9b24400090089f5f3000060808607f384001e317ff8000c0939400058080025909dfb0800c08000df29a4c881100805dad004298800a03675c001a08009d900229080ca0800481459f0c800e08005990b76e0807c080e7f1004b188036080006b19773c80f215b0680364080187102b410813404a8580046a781f4005c0aeecc008e0801b0500286880080800b1111940880843e795000ba080121f005f3c809468b77c005a0849343000120808406c4f8005427ec10006eb059fc007203ea1000de08020b1000f8c80180883099000164800a08026f50005d0804e,
  0x8028ed002980801608044db04f86c8030080102100552c807201c650002408003df01756880380802d4d014158800a099ce400121e22e0002a2358b40194067a8c022808091ed0011e4800c03c56c00280801d750509dc802a080e6b70050b88036080038b47a62480543d60a40008080055700341c805e17539804dc08001b78489008004042ee80032103ab40064080183b0010bc806602970000080800fad002c50801c08317e9000078809e9d2a840018594404002e092f52700003080180800c7700c540801ab90b34001e472270003608506d70000ac802a01bb90001c08006530047e8804808033350485b88012080064102487c804e080064d0406c8801802c9b800780b18e80018224718010e080009513a9c483308f3de4006011772c00120806fe900b9e88032082cbdf00016c802a0343a0001208004b101a2548040812064005c,
  0x80026b010960800a080302903588c80c60b61c001da080109d082194811608000d3021a6081e008ffe003ae222c64006a084ba250000f0806e0800371017fd480162c9568001a978a7c001e0800f43003ce8801e080111500997c8016080007108001070cb071000239783400600800449045334809a09b29800121453d40044040804006a277818007226c52c001e077e3800b4088e0d300003080740800c9500bc78801069a93800621f253c000a0806467007230801408000b501c9b8800408000250b4600802a7bab3c003050421c00080800071080008b813405049e08383a700040080240800cf70030888070055398001e02196c0044039a9c00226df1d0001a93ab64000a08051a70029e8802a080033d02de4c802a080014b110ca0802408000350447a880061655ac001408002b301c52c802e08007c333c228802a08023a700072c800c0803ff10009e4800e,
  0x80351d01118480c808002810800293006cd501f60803599017f58802a16eda4002405c7240020188d34001c2bdbbc0012081eba70002a0802002de6000b8080c4370063f083a8b00d6000c008021c104c9e081e010001a52e52a08002080156701a24c80064be8d00016084439b00009c801a058eb0007e0800a93328514800a0800dc7034fe0805408004c7370f98800e0a80c4000c08038c901ac2c80280800acf0ec6648054dd4cb4004a08009a900d4688124080010f02fc7081e808007c300d6a080066e61c405ac0800cbb003cdc8028378534001482e7cc00161527d80078019f38004e08001c949c35c80623e6d9800483bb988000407137000064e75b4003009a722700000c803820e3b400180800ed1003c7480040800a2101029c8026476f300040080024b00e49080243f33d800540ce8e00014382918001808089ff0149f88054,
  0x742fc00ca1d6328007e0801ec705b344801a40cd080010080013d2adc0880480801fe100073883c8080222100467881065d3ffc002a20cef800da08031ff0043dc803013315c001203c3a0008e3d57d40014081546f0002e4817e080008912bbe080124fb294005a08011a1103b7880680ab60f7000008808a082b3250005cc80600811c9b00034c802e081ad5f000a3880cc080a1ab007d1081460ec8b400362d8d880016080a897001a0480442cb264002230db000080080004914d20080c608a693f00001c83161663c8000608016f70029c4808cc52bec032a5580d0004c0803b59011aa8800c080391d02e1a08012080045d1d50ec8054080028d01a19c80567802f800ca083dfd3000324801a08002ef03cce080220804fff00a0d4804878addc00060800233010e00805caf38e801320614b4006008127df001ef4802e22c1580032088d7ab0000dc8028,
  0x836ea1000090803e080072757784481ea08000e3080033d03a981030c0209b800a858a088003e08016e5005b7c8066b751d0001e0800a81045f94801208001070183d0801608009c7031fd4805a0802ff900cff080020804a0f00bccc801e03cf70000608000fb1f2afc809a01b1b00150083d6190004b081fe0c696c0096081515100034880020808207000a8480166f65880032dce32c00640800fa10040d4805007f2bc001e0807db7016cd0803677c7ec00100801c2b07340480440b625400fc12ac2400cc082429b0000ac8024080808f00d59480466c7b78003022dcb8010454cb50014203f144009c51d8e400b608052db0021c88016080127900732c802608016db00509081380b46a00018127d9000480800dff029ea080640a2a08018e0800443136ed4805e0805071001bc0800c70c27800147ef580004e35484400ca0803901001cb0810a,
  0xad05d400020cc40000a6083db9d00006c808403977400120532680014080221b008560802401ff78004c08069df000780800847b7f0000a03f4d4003847ca9400be08000f10221d08404197a38001e082fd1d000164800c0b360c003a08011e704bba08032080744100b5c4808a080605f005d988054078e800528026db00022688b240024139fec000602893800444c43300034080001f08002772314c9003008002597e88688018080178d09a8d88012080457d00111c802a3140a000085d25f000700866b450001508042224fdc002a0812a5b000528803013f7280036050c7c002608000ad0616c0803a01cf8c001408044c90009d480a21504a001c602c34c013401b41c000a0b3ef80014046b70003c08031430285e8802e0a2c5400c80c13b1900000480a608021e903d800800802e0300010,
  0x1244e4002a422930000416a1780024080009d0346208206048e5c009c64594400280803707000b34805403e3ac04920815f97000180814421e538001208058c70155f4800e0b63fef000008802e20448c002a080008b14b1e88096b7b61c009e08002830222e0801804193000060800239038af48034c1206c001a144368006a0800d03003dbc802c080038b00b00c80540802a13000bfc801c0733d40068946ba4004c0801271000f3c804e08019ab04f4b88254080250709239080420800b51004c7c803c03b27c006c081e8bf000964800c08000b340066480460800067029a18801408005a702c150806c087b1e1000068800c0d3180006c080308500051880840339a000480981b000a008000c503b67080f008410fb0001b08008080045500e4208066080022d00805482564bbdd8021c313170007208004a909d5cc800e080244d0b5c90800c0800dc927ada8800a,
  0x8078dd00043c803c01decc0024080018d0172b4801e080549d0005f080120c9be2900000480181209c4001608003710065108042100001137422c80300800977b17cd48002089d6af00002880ae0b4364025eaffff001a40800d3f0c6fe8806608076f1005e1c804c177ad4000208002f501b80080940800517540978806864e05800104e2ef8002a080285b0008348002082da81000290801c020d78009608101a500030c8036ba60c000500800db700eaa080540375e8000a0800b9903f23480a408013ff0da294801c08011d10042cc8054080012500f06c8012084877f000108806e078fd4021408009e30119dc8402080f1210000f081584cb52000f608000f108002a101b815001c080315d005fac803608602e9000030800208090730022fc80040801feb0039cc803ccce1cc0092080063d00e8b8806c13c250016008630c5000090801808040b1001ce08002082a96b0009ec801c2a5e4400240803ab703765c802c,
  0x80025114163c828e080aa8100196882ac080af750002a0801a08cc8ff00005c8040080047f6cbd3c80984382240118ca9ee400060804d810003c0802008000e50dc48080de0f64240076080018d08004a300d129001a0cb5ae9000004800c30e56c00820801279041f2880d205526c002a46f530001a080ae6b000164803408074dd001a0480320516d0005a81a40c00400bfc7c00320802443000ab8803008001df00dfd8804e0800761004e3485624bc1f800660800ddb006f54805c0999640048055594007e0803fcd00a3e88016063474001a03c1e8000c080b2c3006ef0804008007cf0d0530802603ca0c00a013af7c004ebe6d8800440800773002c80813652c35c00e008006d907f27c80100802b1302be24800c08001f318bb2c800e0800251583d008046080050b0b097c805a12dbc0008a0f15fc003229e1f8012a08003010a1004845616d028000e,
  0xa1f5d4002404d544005a0803dc90084a8800c0abc60001e08009d90233dc802616b598008a0801d870051148022441a8001200802a130012c080a45015d8004c2f95e0000e0885f5500004c8054080246704ff64803c0802ce10876c4804608001752dad58809c02d360005608004fd036164800a0802921003a2080f03e97c000780804ce700cf3081b00ff39000080802c9300f320844a0806bdb0026ec8066366a000054b6b948005a08027770094f480180810d110017cc806a1ac76000bca1c7f8003430a2c00006080a97f00378c800e0d8cc800240800f9501351080300800cb50132508034080044527d2d880144b87a00034c029580074cf0e50002a08002cf00d994803c277a540076081d9ef0000d8800208066410096dc808e17a828010a51a0c4007e080305b006308802803aa8800183ffb58007e3ec0ac012c,
  0x74cb8002408005510fd6e080242e8678001e1102740026080ca39004fd080040ac308000674b7ac005c792e44007008009ef0032c4801211b5c0007a02206400f608000a308003290539e1004c080026b00ea78848e68491c003ca6e49c00524d6e50000c07d50800380801ac9006fb88034230520003c0804223050148803c2c553000120801fa506f1448048080038f080050b010e9d023a08012fd000fd8800c080002f08001190c0b110006082a7630005dc806e08145d9000488800a0800481009894802a0224a000500800be10673008006080fbf30002fc800c0227cc001208007ed0551088028080148d0fbb38804a07b524000c08005e7007da480f0081333d002d7c813c082884009eaadb68001e0802345004eec80280350c4012808d908100007c8258999394007e080031340c5e0810c4f6518032c0800089080016f092591000c4f857800420801e250d8d0c8010,
  0x505b4002a5164d0001043acd0007a08001cd75b944824408b512d00003c80a4067d1400728f6c0805ec02ae10003c08155fb0017b8800e3eec3c00240919e4001838713400480c0c74000a08006bb017ac0806801b230003602f79400e80801c13008d54801204c890000608001a50800397014cad00183ce7fc000e58b2d80024045fd0007008007616f27f0802c06ab38007e080079fcb8aa481360800059222bd0808408002dd007b1880060c4c2c00361f50300014080307900be58806c4ae430022e08f34db000044818c0802f4500124480d608ec50000202272c00040cf8c4008c02783c0190080042504c8cc80b00ac454026aa745d8009a080006d0a12148060722ea4001a08002230371f08012080042d0a1a64800c087e8f500005c80760dab080008080adf30017988040083734b0000488018,
  0x800119080020900e5ed00189c0954002408000c708001f308091d002086d794000a0804261000450801285643400660b5740007e08032b30058ec800e0801a3f1128b880fa0e47d4003c0800d0300213c80380803659006664800a0dca88002a08002e3080038b00684d001408c21c001c080103d38fdfc8018087eec900005480483ac494006e3f7a480042082072f0001548070080257303dc14801e2395f80014cfc26000880825900128082519f00034081e0080232702d58084d80806e89001e308006080399b0624e4800c40af1c0080082d4ff0004c48040631704000e08013ff005b708070080078bccbeb08012027dec0036d147200038080690d01373080180815f23000b008024805f28002279bfcc0048080015d080023902c125009008b330b00008480500801693056d2c803408002570388ec809e8e3a800018351b9000163141e400bc0c2d50d000004802408005db04492c80c0,
  0x3b580003808063b30140f080400801981004590800e07d644002215477000380b1740000a1ea98c005022f43c0028080f04300264c800e0802a8304802080a0028c20004408001a50095d88486084169900010c81f810fb6400700807fcf0012e48026071a500006088c58b00007480820800ed50040e0800c08000f108008e1013129004408009fd00a600807e0813129000124806a4b7350003e0aeba400120e0dd0009008062d50006d0801c9941b8003c0800101024b40802408004450eccb88084be25d000085c096000100987c000780800071029eb080180800f4f066d20802c080353b010c5880e8080019908003e500b689000610f20c004a0327c80210077db801ce08001f314777c802404879c00dc08549af00003c8002061e9800280800b2d98eae880668f12dc011c080157f001bdc83ea02ea90000a141dec009021ce040060,
  0x19f7040018d08e04001208002577dfbe08020093560001c2e36c801261d562c00141eda8c002808465f1000084800e0438580048029e2800a001ebb800480a6488000cc039300056081244f0001f4814ac5a2b0005e08037f70030b484e00433d400560806ca1000ea880ae3a07e4002a080021d308348803c2dde40008208006b902730c80ba080006508000ad2e5a69007878322800c26bad240076063e28002408008bd002d608032c11fe4000a08001672b09c8802a01b60c0054082734004202e608001408080e100b68080700802a8906a9e0808c6002a8006c0828dff000190812cd4d84801841e82b001a6080804b00026c81ae1d053800360800841002d248242080022d0085a8803408000b30dbd50802c0e71e800040291f00050c08ad0009c080669500096880220806085001044802a,
  0x8002a101326080020ba8d4001c080051721a92c8014070a8c018c02653c004649ae38000c0804bdf009d80801411f78801660be2b4002a5cc268000c080147501c32080320844deb0000d4801c01d2a4011c17c0fc024408005db0028d4803c0d9f2c04026b8de800080804c5500887880486a3768003c0373700016080addb0049bc80080800e950a2364801683af480042451764006e06831802020804f7b01d5a4808408001a5020d84800e343cc00048027d300076081b11f0000848024080064900d4ac8008054ae4001e763ff0007621195c004e9fba4800fc080004708003a9147b71016aa6a26400ee08000a307170080f2080d70b0001e4809c05f5340354660814001e0bef00003608008bdaa01748028080ea85002e44801208002a5014760804e0911d1500003c80f208006b9007d6081321651dc0064,
  0x6ae4b0001e080040948a224807201e1b0009c08007b5002e6882640574b0006e04bc8c002408011630037f4802a08000c502325880180c530800041db98000245b07880044080101f09b5d0805811a3000096080138b000d5c82d8083532d0000f4819c08000ad083a548188c1a6d401142900e400369d47f8004c080060d002e50800c04e8b8002aad8884000208000c5031e40801e08038e3000a0c80b408bd8c00a6282b7000c2080121f0b0434807cb386440020081c49500008c8022080178d002c7080c80803929004dc0803c0800f7f08e258801c080132d3b91f0802002bfd0009a1461b4010a0802d7100a97880280800b152ff6288096080177b02115c80300801cc900b01c80b6058c400114080003585eff8822613304400080813aed000c8c8216caa65000342ffa4800bc324170000a08012c1011784808008003fb02f56c817e,
  0x800b2300d7a4815462d96c01340e6fb4004602596800486f76080014080037301d6b0803a083632300021c80020801567073a6880582f122800680d64f80022080010f01641c801e04525800246a7a90005608002a50c7c7c80842fe3b4000c080b2f90007cc800a080022301cf50802c08080c9005b488028230ce8003c0b4ed000060360b400085e085c000a080004308005fb05a1210042080080f04050c803808014e322233480100815d7300030c800c080d513001e9c80d4110b6c024c08161690011b483d608002ab623598802c4d40d0009c072ce800220800aab03c234802a080fd190001e0807a0800cb90024ac8066a25e600018029a10002204db2c000808095b10001cc805808003d7024e0480ea2bd2f8002608053ef023ce4800c0813e7d00040c80461c9c680006080a459000a5c80062642d0000606acd4001e080042d0066a8803c,
  0x804253046820802a3633ec0028081ad59000234800261dbd8006a20565c019e08006a373a17884f208843590000b4800ecacef8002808008bd01c5a88008080151f0276e880127f4fcc001208007d3017b0080cc08023c9000818802a08007db00ef6c804c08009f70047f48098080462700590c804207f8b8002a08306610002bc800414cebc002601eca0004808042dd001df0807c08004eb003918800c0800b2d0ff780806808008f9022c7080400800bc3008550805401ca880002238c54007e0246f800120800f2500956c8072bf548000460815bed0002ac806c080006708001eb257e5d002c080033500c73480300596440006080cabb008c48802409457e3000010801e0800503014554803607fb380078ad3ea80048080007f08001f30d37990078075a58001e03f73c01740d9654035a08009c7046d20802a08012fd015a9c803c08ee1d100002c8034081c4390012b4802c547c6c0018,
  0x97309c00340b14740032189c380012029284001e082114900020880e40a0ee002140333d801d05b92280514083a069000090806c285c4800140e11d0001002721000142cd098005e080a2a9009c9c80b60805bb1010a80800404b288000608d867300002480060299a00002728b6c00126498f80012046ccc001e080a985009e78804805b478001608004d501c0a480020802635001148800690d864000431c5e40008953ee4050208001fd06a5f0801a080061f0800679004ead001e0800a754c2980803c08003ad014ac88120080028100a7788004080004908001670a9a41000605dd5c0090087421f0000e480060801bd704bbe8805c088f27f000050801e1d617c00360802135001d9880408df22800480805cc3025d28804e080284901b1748002044f4800d6579b34015c08000970c0d2c806c08026cb00675c80620800067080016f217449000c,
  0x5fa600012081ee4d000a74804208d228009008209750006788210932e98001e0800cfb00f56480200aae3400300a894400282e8c54003e1b1150003a08051a701d31c841411d7740008080565d000634800619aeb8006017ae78001808049d3002c18806a08000ad08001078426ad009c8131d401269a041001b61286dc00140800f7f001c64802431933c000408106eb000f248026080010f4df9e0800c08005e7041d0880e24e36cc006e08035d50125d8800a6f5bd400ae021108012e0800e8f01126c8036080fb7d0029b080727dd184008ed55a3000380260c0029eaa2ecc01d006987400124e424000344ee2980012087512d00006c8020c1e3c4001008012b9001644801e17b308007a080011b0b643480100803e2f0145448002080003b32b90080180800821063e50800a02874c00080c31e4006c,
  0x80146b0245e08106080b9cb00441c802a08000c5157c808056080236310214c803c0cc8bc000483ee540078090bff5000054800608001e701d44880081239b8005e08068ed019464805a56077800aa04b824002a080006d02c21080b2066c3c008408011a70053c4800612a90800c608006491dfb2c8002c596f800580e15e80036080076d002c94803e15e8f000c408006f1291648805c08189c1001010812c728c6804800800a7b0049b8834e0802d3b00940c803c080026b2fcaec801208007eb01d6c0800c7054b800220801229030474804ebe3f680006083f96d00015c8018042a140002080134520c228801804415800100a03f800aed5da4c00661e7350003c080001161b4f8c01e1189ec003c104d0c011603f53800be0827cd3000c84802407d964001a01f040005e080153d0175bc801a080174100ebf0801c1f3a28009c,
  0x2c2c88001608039dd03eed4801808013450186848060405a4400080800a8516ebd4802a5d5d28005808007c98ab41880d208007f7024c9c800c0808b0700d25480a805f22c0020080c4eb0006ec80220ebc98000208021410113b4805a0800257330680802a08012b5020dac80882d84b4000608003a900e9d0803208024d700108480300fac0c006cd9fdb4002a3fd16000beb9ada4003c080092f0261fc815008118db0000fc8084065e14008c08030cb0033048076080018506828086803c5380005801c4d00012080f8b70001d48036191c40001a0745e400060857b81000100806c813518004208007c907043c801e0800f47003838808e04a4fc0012086c17b0000d880860800f170016dc80520808f53000798802c0825fd90000e08022080035b0565d4802005eacc0006048670003a08670c003801b2a400be0800283080035f013231008a08000e32bfadc809e,
  0x80049d0609c080060f8de4009e157718000c080064da38da08090081e76f0002c080c4080080fdb8d18803609dae5100000c8018080101f15b3ac80060f8e50000e0bb7b400fa8c7c0000440800061046348807c04158000060801c8d03645c8032080094f100bd0805a48cca4003a0f1c080014080049300464080a2080008910230481ce07052002d01ea7c0010e080a2f70001e48100080cb99000774807a17fa70001625f43400244ec144000c080016f08002bd014515000cba40d401220af6ddf0000088102080068300779c801208001c10277a080060800067080024b04339d004c080203300ec7c8018080139d0d9d048038080337f006644803a08035dd03bc88807808002830101288006080207703fd5c80600a0794003c080078d00d32c80aa08006d902f2608022080013708004cd0274bd03e64d0510036c080336b0010e8804208000fb0192c4805804698c003c08051a100285c800c080386f0005f4809e,
  0x8004eb00c418812c08007e15ab90080040802d61001848801205592c0030080048b00a62c800e3c8f38003c08002771443e0809a261c24007e080079d002370801804fc8000020802e330673f480284bdaac01440804e170269ac80cc11f1cc00320802fab001f4880520800fd124d3bc8044082c3bf00018480be10d40000fc266628042608008330193a4812008077a701197c800e080014b029260801204eb3c000a039ac800486637380068080089f00b8a8802a195a640018080314b03aa8c803a08000d308001b7079a1100080800d0301e64080123f977c007c080026b00afec809c030bf4002004621c00541124240036083ea83000278804008e69090000188006b5b18c011a1e4a8800140800f7f11b7f0807894c640019008002231438e08086088cc930000448556080007109f58880480800977002c288032080078b161224802a081019f00022080b20800ec362193c807e,
  0x1a352803aea5e01400460801cb51696e080420829f930000b4802a080199310ab38801e08016ed02f9348032083d4b70000588034080281b003e408024080c7a50038b8800e02422c000a0800fe900b44880d21ae0d400440297a4000a15fca8003e05a39400d00244ec0008092159d000014804608012291cb8d080440818abb0021288048025918002a0803161000aac81ec1088ec0064080531500105c809e22cc180016aaa2f4004208001eb019ed8812e0dda8c039a0800e5d006618801a15c76400223f62d000740800ffb0737a88034080035fa72500800c149c5800f603780c00a2080844700bf8880082bfe58003608125c001e0800f0d0d6d0080060800a8103abc4803c019fb4003a21058800360800047080004906489d001e082661b000de08134081ec73000a78803c3e96800040080100f0102008056080099b3da9b48030080b2bd000fbc81ce,
  0xd243c00034049db8037e177b9401a4057c0c0044a6a0b40006053d8000180801051372af080660809ba70019ac8042080007106d600c06623a07c008808006bb033894801a4123d0002208040bd01614c800e03b5300088054a80001e0801e6d1a1dec801808101810043a48006056688001a08077f9001b8c8024080353b002d8c803a08013c30044588002167204003608005ab0059c880220807c93000264801a08004ff0323f0800a0800161064a048080068c9c000cbd5f540006080efc5000898801c054e40001408063050017a880182eed5800340803701013200800e08325c90004f4803416155c00020d2ce8002a080143b00112c81ae08001df045d6880860ed7dc000a380a48001a06b39c008208dbab100003080320adc5c000433c5f4009808010790011bc805803c0e4000e08002771b6418822e0800593003b9c8192,
  0x800c41004a70804e080d9d30007bc8012080201d08817080420809c230020f48078a0d48400aa994ad8000a09f72d500000c80320801c4f006050804008032ad0045f08050080d823000850800a0801867000dbc800630c03000aa0805d5500623c813215ba5800cc0278c00018080059319e430825208008e910737480580e0c7c0008080042d6fe2b480a25a1dd804240801e250a33e0801209db25f00000c8006080050900b790803cc896e8000e0803533046a9c802e0800851004f80802446ba68006605dd7402ee60fff0003e0802ba505351c8004080c45700027c80ae24f150009e080ac370011e4800a084e1570001e0801202a3cc00ec034eac00423e1520002235fb5c00380800e4b14251c803608000e3093c4080305ea320005a134b1c00100800427176e74801a0802069001168801ea9f96c004210713800040813f55000150803608034f100b6348032,
  0x8002f5021c6080c0080002b080021d79c3e100aa180ed4000a285168000808053b9002588800c0f75d0005408004e103a05880ea0800c4100af548220081fcdb000084806e022028002e41673c002a0899b80068081ad0500024880246f8dd0006c08004270276588034080005909867080300804ccd001e9080200800d21003890803c84e6a802dc445d6002689c4ef00018080004708000bf0e40610012080006102d92480e6721a5000461b132c00f808006a303f044803c080046905bab480900881c85000034800a02e308002a0801ec5069c3c806e8f9228001001d8f8014008002f900543880180815e3500012880760800aa900ebbc80381f015c0016030fc0004a080017f069524801e08014cb0b83f0800a08013270022bc80cc080037708003b3017ae5007e0317580392080545300db1c82e0a3f704004408074dd007bc4800a05455800068c331c003231bfb80004,
  0x80340f004604806c01bacc00a60806dc3005fb8819e0566f4006e0800257080046300e5f103f42dc2b800ea06405c00246fd2240038080102b02989c80520801e3d016758801a01e77c00540902d40030032b54002809183f100003c805408004096af53c80862aeb7800700800bb900a39880c8080397d01d03880d008020fb092f58800e080029304954480dc0801aad000b348008092162100001480360560c80024081a809000cd0804e02d38c0006080007f08001f704bf690042080698300d19c801280b9a0001005df00000e0800abd006fec80060801f49009278801e080605f002a7c81541ce92400084ea2ac0094080358d0030fc80b60676900060043ab0003c08000b3080026b02675900a6080079f00ba84801a0c52d8001e02b7b4000c08097b7000b84805808010f10766ec80020800c5b001850805295765400d20808a6d00049881d408020c3074e20804408009a35bf748801c,
  0x80283f045760806466c70800420800be9256dc4817c08022e10681448040081c20100035481e803b7f4018030e354008208004ff1baae88072080061700ab0c808601dbb801b608001f3017c14811808001376108b4801edd52c0002008000e304ac00800caad3f8004608a3c3900006c801a086c7bd0000c8805e08005db0cbff4800e4a9630001e0800d3f001d6c801028ef3c00c608002930452288042080055725959c8216a9e07801681aca1802d20a14d4001807a93c001009c69eb00000c800e0805a7f001fa880880a873800140800cbb47daa0804608001f7080031300960d00140806b0500ece4801c086c37f00009c800c3f8034000e08027b30b3f80800a080085d04677c806e0800125080050b0270710096126214007e1470b8001859bcb800660800ceb05268480223b3cb800782e6c0800684800c80142080041b0058d480a20800c8902f160803808096650056308042,
  0x1833fc000608006551eaaa0805c080346900153880280dd268001208005a701037480020800a8b0026308034080006508000bf05b2d90026757e7c004c6c3c3c001a362e1000fa08030fd06065480060800107027330801e2e86b400cc0801a211c8ef480a80807a2d0044948042455b0800b04ade78006a08008219b1b1c80080804e9b001e2c80181488c400123462500034080700f004a5883f008001e7008a4884500801525004398803608003f14bbed48002bf6b48009608001c901eadc802a08193f10000b8800a08a7e9d00006c80060e485800320810b83001fac802219ebd000080800617005c8080180803373000830803601be24000c08017bf0e9c3c802a08009710235188010080158f00a9f880560801d95000a04802e08003a13e96d080149f05d8003aa2f384005608082330159b880124bc97400b402e63c002a984aa800e2080008b08004930206350134086099d00002c80ae,
  0x8006b9a0ae20801808a942300009080bc01cb38004608001cd05490c800808031b100083c80040800c0b00e2d480920800751003f10800a228714004814cbd40050085174000a0801a5109b898810208002e3049224805c05d82c07060fa590008608001af180bec80060210c80004080015b01f890800c084a1850000a8801e96bc040036080003b0664b080020808d710015a480528df13800121f43ac005ad52af00078080c5770003c0800208007d3061ec4807025751400d80801993004f7480620ac6dbf000008801608003dfc9d1dc803636d110002c35a11800423d072c013c028dac00120829f710000a88006080189b00f15c8096080003b088e60801a08027d10068748018454c1c01b60c1e50007e2196f404620351b0019802452000220f0d44009c080368b07233c801e241218005408008bd00dc80801a4a7bb40010,
  0x284c6401b606a92000060800277013884801e080221b00a8a880a40402b000c009dd6a3000010809a01b54c028a11d548001e080653900104c805408497ad0003648088325d4c005c317dc4005e080082103f7e081149a9bd8000e08b06c0010080844f011f94803011d23400060800713127590802408011fb029bf8801e10b9cc00320800557004fd8808a0803599006dac80700800e3501c05c80020384d0002808007611547a080b02f7f40007e0823597000784823a15cf5000280800095024c00808008000f116910086ba1e856400400800c893181bc80240404c400623dac00000a0809e5300024c801413db94001208049e50137e0801c0800fb520dc4880423255e4001208049d3004a408008080020b1b503080404db3b000300810bf50002708024080b6090001c8803c0801297003e70801e0edd5c002a08004c74d9b80801e080071f2b35cc8012,
  0x64e1480046080090567550480081d2264008807620c001e0800ab5020dc0828a04b12401b00802be70049fc821c08004d51b466c819208015250049d080120f044c004e08fd70002802d4200048080076d055230802c3e16f8009a0819dd7000324813a08000bf078df0803a0803d9d008ebc801201ef48001408fd519000010800a114f240024080230b02b554803604df2800380802209000a88803c08012bf000e20801034f440003e020f5400640800f07007a7c80ba03d63801bc0292b000b445e7a800e408000a308000bf0a82a103a20800dc90f8fac803c0803d330033cc800804ff6c00485b0fcc00960faf780040080975b002ef88104081d3c30003b0801e0802d4302cb84807822b43400042356d4001a08f0d80060080073704887880821aa7d4010408002ef051acc80304eab940022080099b244d5880020c991450000048154,
  0x801f99071fa880160a7a5400140e2a5c000a080028774f160801a080009d080024b0b5fcd0106031b600020d437200042081a50100008c801803a81c000619ad200018045490003c5281a8004e02711c001e01db60002408055ed02315880cc08003ad106f0080dc082ef0f00085880200245a80036080020903a6dc806a0800b2305a4c8800e08083ff00406480180801bef0073348046dc3770005c0804d83000bd8801c080549d000600802a080016708001eb07908d017608004fd02dc4080de08013df00a2bc801c080038b3dd3ac805abec8480014039e5001d8080017f0cc9c0819a8d5fcc014e5620b0003818e200000a080026b8f93dc80c8080102109c07c808408624950001e4802a080235111ff00803008000e5080038b035ea102da0202d4001e08044510029d0801e080a6250006b4803027d83c006c38b8cc00327333a80018080c905008ac8801c04d49000a4,
  0x8019ed031c98803804af380004080059f0f8b208096080368f00a8b480c204357006c40803bf50007f88036d56abc001e020100001a058624007607266001bc4ce88800082953d8003a080138b000fcc800238ac20003a2a1bcc000c119004002c080499700926c80be01ae80000e08000c5b17a44802804a904000e02e9d8003c32c18000102c0460001e0828dad00006c803e0808a5b003f988076080e8e500033c80a401d6a4003008648490000dc80ee0806d4f0003a8803874e3b8002e0d8a2c0012080fabd0026b880d22c9d0c02ca08291d9000bd0807e0806a37008cc4802a90aec0009008005990541e080060e1a140050080ae2300a65480c01b81dc003c57384400d00d0674039608009eb03b6d080b408002d704fea88050081d1800060806ac1004d3c805a080060d015308801c0801ec501a4308014,
  0x804a57000de0804808015830b4c30806e0408940036080010f0800347012da90036025484000c01e6040166080215f063048800c0802d43000960800808099cb0088d08048080087111da0080b4105ba8006408002e3008610807802a4e0004e08017b3003d5c803e4d2df800160800e9b00429c801a08004a300a8c880100e5518008a080616f0009cc801e080070902f20880ec080357b001ee08052080ebfd0003fc800248b7b8000608006ad10206480ca52492800620d6e4c00040808d91000ad480300859d0700030c82ba08057af0111b8800c081b92b0000a08504bc7c3800242d9830002207976400a82a726c000838a9640082080010f040038803c51ccf00020080f4bd001870801c0828c4b000168806e0966040066080490303d670802e0806899000e9480180802923000edc80140a8e3c0058080033b0837fc803c08006a3a1ee24804a080092f0075e0801c7d6e680048,
  0x3a410023a08075f5010044803e08e89eb0000408030139ee00024080e24300033880365e2f5c000622306000062702e4002e1a9d48014008001390f5e88807c216e400038022790004620dbf4009008019150046ec80322f1ec0009a0800067028ca4800c024e6401b6080010108002ab04fd29034a08174e500015481a2083ef05000090823c0801669001b5880120655fc00240805e21001f0c8010080010f079eb4806608003130c74a0801a1039dc00247bd69c003a1d81d000da118dd400ac08338f900009c802008018d10a8754801c080004303d764800c02670c008cc65f540030081039f002a748016034770001e080013d0772bc805608032150004d8811a45490c0136243ca800b60255040334209dcc003008837910000248026080098f009718809a0800a9f002e7481fa080006b39c880804e080326b00083c80164c4c58006c,
  0x803ebf009e8880086664d8004e0803c29000974805e0800067080006d074d9100b04b1270006c691c780046080026bb991248236040760008a08023830038bc800610b38000162b49f4000e08002bd08002f90101c9001e9435d40030080018d7f337c80d008cc44b00003c801e521ac0004e08004cd0758ac802a08001eb5bd01080320805e8b002594819cbd384c01520752b001c2079d740112082164900022880e4080098f43e96080380800aa988981080340800aed03e5f88096080061f098a6c8014080288100e09c8036333db800760801d5d000c5480aa080076100dda88010adadc800c808000b531347880067fe8140078450fa4000435e20c0050388d9c005a08001b119abc08048af2170000a596ba4003c3d16ac00482f2cec008c0e04f4030c08009f5005cec810c080574d00344480185a294c007e5e7d60001e0800c8900d854811a,
  0x14110800180800aab00df3880120a0ea2900000c80424d8c50006837bda000be2533bc0006402528012e08645dd0001f4815c08071db00160c802e0312d8007e024cfc00a808009a9a6f92c8020084656d000104827608006c503b47081600800bb7003d50800608005cf01e6e48362080064147cc20802e1daa7400020801c19078b80803a0813e6500056480020487780052080599f00180c80060b56f8003c1b04e0000237988c00b2080031d6132a8802c167ae00030080013901034080580801a2f000c3080d2063d4400723d49580222080787900918c80200aa984000c7a3c8400220806869003dc8809808000e301c868801e0800cc76151848190b6f2ec006e08003130067c08064080013d0ce83880a808001a5080035f00c049014cd842d0020a4e0ba4002e034b600018081192f001b90801a0584a400d6a9ff50002a0b964c01c2,
  0x800a7b037f7880186c61d8002e2d0fb4003c72e4e4006e0800805160918800a2b929c00d4202cc40070080044901b2348072080555b0004688180084ef550000d88050080392300f098802e9b2d9400141f2a4c001e8b0ca8004808018b301560880be080078d1276a480a8791a3c00020807885000a28802a0885cdb0000bc800c0800bb70035b4801e08067bd001b50802e08000170aad0c80120828fc100051080140839c05000058802a0805597002684806c07a024007c080015d0e90c48056080bf0b003068800ca5f8c000840766b8001c0800e6b06e280806e08ab77900008c806602160800247092100066080969d0008fc80900801ebb000a0c806a5efa1000b40800cb9009678803208024d90007e481027a2d0005e208263150007dc80040800565009144800e20b5b800966b09b4001608056b100444080060804bb501a43c805401aeec0032dd41280010,
  0x800a5700682080283ec8b000562dda74000408114f5000954805a080a59d00058880900800449028518800c0803cbf000b70802c0801ff3002b18804c0802cdb002400803008000bf2d4c20803e7d3b0c009c08007730028648012c2ba18006aae8dcc001808001370112a4800e0808bf7001148801c0801a3f022dd080fc03b9880462042444000e0803d73024f888016080202900ec7c805c08017bf008c4481b40806a8d00026481382881ec0020080078b0302fc802a086485f000038800408134090000c080d40801025088748800c6dd780003a0a6fa400840800be920778c805629265800420c31dc00ba080079d00532080280800d0f0edf308014cafeb80022080109d0ed294800808004ff117364800a080058101308080260800ad9008e1c804e0807e0500bd688016dda5f4006e080185518fd3080780800e1d004420800c08162df0014f881e0809df8026e835e5402d002a2dc001a,
  0x1aa294003c08004eb00cbc4801422873c0096080299b0ad968802e080103f0023dc800808087dd0005cc804201a48800580283c800d2080385304b534803e047e8800060800aed1d572c80046b3a84003808004091cb2cc80120800e7102ac708018cf8800000c09154f5000038800a797d6c001e04d5c801260f420c00321c95c8025841a54800c41f8390008c080366d054938806a0837ead00038481b2200000b14a92080c6086415700013481aa0802f29021f808192080118d009ed4800a08023f301b918802c080254f02fef080227a66340068075fac001011e4f40006080013913839080420202ec000c080064917745c801209baf000180800f291491c0803017dd20003e08016cf0034fc801c08003770080c480f608018f5033e40800e7354ac030c0802b3d0007dc812061457c009a06e7d800960801b4100084c807e080422304b6908008,
  0x8018d901ce18815212236c002e080f8c9002268809203f4cc0072021800001e08035c30014cc802408004ff63452c808a080a5df0001a88012155914006601d548001c339b4000321d0e0c010235b5b800227b43a40002100006b05f21080644e370800180815d1b000138801a0801949050bac80068c7c3800ac080010d080045d039001005cdd5f58003a422eec00500ce67ab000004809c08026d5027b2482148ac47400140b822c000428587c001208000a7080013d340c81002a34005c007208029d50005b8805c0806db10039d0802a08009e359e48480060942aef0000108028083dd3f0002a0800617531400680808b09000fbc81cc08003fd35e2848662080142f001a38812a03d3ec000807a194004608006fb2d4698800e08008290093a4803408b9e03000054806223cef0006c0b2fe8000a08004ff0374c4803208046cf0015e0801c01ee280042,
  0xb413400120a51b80084080008b08000c701c30100100846f43000060802408001c10a87f88038941128005804bb8800200800f4f0347d8804eab7564006001d48c003008d1dc00280a6f13700000c806e089356f0000708030080092f06bad0802a09826400160679b00074080232f000d48804e0800e3b159f7484b60804b0d010d8083000800bc300238081c2080ae2b00104c8012082a301000488805e08828350000548030083abd7000174801208240d9000078808408020fb0008d0800c0800925359ad880120802db501695c8006565bd8004a019edc00644897a4000201c5c80060085ef7f0000288004333a2000180800be901eb70805c08008230ceb58801e0805ebb00035c80160801ead0012f08012643fd40050080065b00341c802a01ccd8011e02607c00ec0a6dfc000a080644300d710803808121a5002da08052080f7430017dc81aa080010733f498816e17efd403a2,
  0x80670301ba08802012f4e8007068fd78005408d9900018031f20003e01b2b400400804bb3020cdc80682c539c001608005b300b8088024080002f727c20806208000b328375c80fa08003a109457882be08d324028a08ec047000028807009be8c1000018803e0802597004e1483000eb27c00480804045008e54801e1213700088060360004a0800133065384801e0b7710001808354190005e080160e7b94003608045050003a880540802905055560800612acd400260804c7f013be8806a0800a21088c4480841f56e4000e08002bdd9a6908006080094d03ba74802a0807bb30044908012167bb4004e683bf000420800acf01c3dc8060ba1bd4019c080b8670081848510112aac01b0080303b024c848018036714006e0c1a08002e02c9ac0002188ba8001e08080e1000f7c8030892d6c003a08c8a89000018807456c9500012,
  0x80015b080023306bc8d0028085ed7d0000848008087d3f500006480ac0d32b400c60800745052f08803c0800463004920803c0800e9b0245b8831808003f5007758800208687bf0000948040080014b081a14803e907bf80112081961f0015fc80060821db7000168810440000020800049baee4d40301c2ee0002408000a3080015b0652890018080438d001048801e4e797c038e08bfe7f00003081460802c9f0087d4805e10fea8005608000ad05336c801c023d3c017a82b630003c080321d01aec8800c081c14d0008a080200805d470005608058080088309333080382c8fc0006601db3c002a600aa000460808a5b00285c805601a93800d60e3f4c00620894e5500002881560dbbd401b6080144d036e20822008000fb080015d0f8e2100360a2e8f500000c807403446c025e031d30000c08023dd0513f8801c08008a502f1c08062080023b025ebc81a44a5cb4004210f0100010080035517f430800c2000007abb7a88030,
  0x68824001c080b9e70008ac806c0dbef4000c080228506d704802608a3925000040800a21cd14009608001150f2400800c080003b1a27288048055218005c02caa000be0340740144081520300228c834443741c02a6080070901686880f60f2dec0016048d5000080800287080034700976100100800101080010f31ba81001201d8a4000808038b7042af4802a03e078000a1002e4002402c304000c4a77d40098435e5c004c02c24400200800e17089c2480e80804679012f6c82280802605022014805618b4b0004e08c9cad00005c803408494f50000b480480826c9300006c806c99d3ec01ca1efd9002da2467a4005c08000b508000c7013e5d00ea4b9530001c080014b058698800c085e7c90002a0803c0800161080085d00cca90086081fe470003ec800653009000b208005990ed56480020800af10029088012080076101316c8094080259f00f7bc801407ad14000c,
  0x800be161b78c824c0bc01c000c0391d4007a77a98000580802ce100069080de081103b0017dc800807dc6c002812e544000c0856b8b0001448044089e5cd00008c803026abbc0022080004308000f14e12f1000808008293a4120800c383398004e080a27d000cbc803c67294c00120801a7b22cbb0804c08055d9005478802c080095f5110608034082f5eb000078805008621f50000c8803c01dba00004046188008c080150515f88080188181b0002a08031610629e4801818749c006a08013f90b9988814458f350002c1e27680018450cf8000c080079d0e2b7080ae080d01500078480a2236bd000a24a8d0c019c576564008002d854003a0800cf70012c0808c080f1930024688036104ef403fc08044bf00838c814408000e901405c803c02d6bc000c700864001c080121f001b9c800c080017502880c80122e6f68004809cd38007a,
  0x4c76ac00e008daba900004c800a080101f2190188024080003508000c1204001061e01a4b4001408068bd007abc80a2b61c98002408000470ba9b080fc11523800cc04a78000181ce1f0008808003fb277ec0803ca087680038081651f0000c8806408057610004b0804e080246b037614803c0800cb300702c8072080166d0e92988024022170001a216d8400f0080013701ff9c8036460d500024087c6b7000098801c02a390005008002090ebbb0804c08011fb000cd88150080e1cb006288827e0b5fe402f40aee24009069aae400de2664580012080af2700029c802a03a6c0004c08000bf0d4e6880084304480004a09ef0001266051c004a0838d9500047880063a31e4001612d920002a080bf7100132c8044080bc6f00057480a68c1228001a1a6b1c0004325c14003c080074b00b1b481be1a28f8007c08005e70333908516,
  0x2397c016a0802479001490842c3c0bd8004c08001850800427010d41005a2b4cdc004208012b9000e58805408025130008a080060800d4f057cfc804e025ae800380846fc9000478801ec7871c000649190000180418d0001e0801dc5000ebc804808006d30107fc800a97cc5000780812b99000f0080fc0800083867138806208001c1820ab48004080aa170062c4804a08012cd0ed868801057fd680030080158f2cf11880480802ff50011b8804a1ff24400540805ddd00098c801e0503600042082e1230002248042080827b000c2881da1dbde401e620ec580018089d3f90000b8802e080218505315482480764cc02143d3d9400200800f6b0213948006d33a68007203c5e400120800fa12a5800801c27b92800e008000c106df78801635c844001a08008c3001bf8800a08c29bf00003c800c767214002a391b780060c30618008c08000950800277105e51009a,
  0x805b1f008b0c805e08014e7021a08806c0802ba9002d00800208059f500089c80460800083066b10804e0800e0905c01c80084ab78c00180a40bc007805759c0010041f4c00060801a2f07d86880140803b030030b08042225e8400540c0918f00000480a8080020b753394805a08010850bdbe0802a909a7c00be909150006c0800773014ce8809808f918011408007ed74d56080be22bf3c0008092b040028080021d51f4ec803e47f1f800fa08001f7007b0c85d20806d99003a7080540801d53000c9880121d28dc0070636e3400182973fc005c10003b31966e4800a0c5b98001e1e3804003214f75801240800f073a4e208042080038b00a074800241d688005e1039740072080314b001ed88068080bea9001948811408025f702e78080180804d2700ae708046021054001a9c60b000340abc48006c1e60f00054080122b00190880d2,
  0x6e5480016080002b080084105471500420800eb1397c688050080095f140ed8800a0804613002ae4804a0cfce0005808040210003f0851c0806c5b00061883f009fe58006097dd78001e4046dc00867b7ab0002a10507c0048080dfb7002ca48066342da00018087e6070000d0800a0c35f4007e082cd9b000360801404598800600e20b8000a080319f094ee4802a08214ed000210801ed9c02c00260c348800182ca39800120807bc70039ec803c08001392b1c0c801e08008dd0041c0805808569ef0000f080080810111000e00803c01ea48008405de800090080002509d1e080640800a2100a098801a0803d1b0534bc801e10c408004e08000d3074efc808e081af650011d0801e080b2a90004ec802608006d37aace880460261e4010a08000b5080031301b729028e2a5b64004c08013430080dc800e0800a3d01fd188060d07728004c054f6001ce1ebf4c03f8,
  0x8005ab036d248028080025100939c81c4080019903a9e4803a08b3d91000030806e095532f00001c80420800ffd02b790801c026cb8005a080f4630054cc806c0803b1b0496ec800eb163d0001208996c00882c1abc000e0607a000485abfb0007608002770e409c817a080007f52bb10808c0800083080018d022d0900d208fcc4f00001481dad4324000b40801c130078388162080fc9b0012bc809a1073a000140801db7003b6880100802a550061c880660bdbdc0036272ee000380893f00070156b1000260812931003e6c80040801003018b94804ed1f1600030026ac00012080052f00690c8020080026501f144805808005cf003abc800e0803623010b5082040b1b067000008849c03f4b0001eaac39400060800b8d3ee0f881d4060060001a1b1c9c00060801b830018a0803c080222b00ce08801208000fbab1834801c080052901d04c80141be8c4001c0b2d4c004a,
  0x8001070218408012106a7c000e0801999023600803a0802543000b0480980800bcb00e93c83e412350c008808019b502913c801ad18b70003c0807057018a88801c0801f7b0013208018085382100003080080801f5109326080283e20b000321b592c000c3286fc00240801c8d000fac8042080009513b2688022b20b3c000c0948540036080232900300083e40800ceb001ab882ba0ef79400180ab3dc00100776ac001e06d9c80002080080f008a3480940802a4f0598d480020816abd000c0880540815ffb001b2080d21a9d14000608010c104579080340800071061c68809c08037f7031e9080540804e5f03a578815c020c1000780809a4f0021c08012080011504869c802a83713800260832dfb00092c800a08015c50948d8803e1214d4004e0b45b00036120b5c000c080137b001354808a08000ad0a578882da098941f00000c825e08001df1cae68803c092bcad00003080aa,
  0x9bcc2300000882700adfa8044a09478c001c272f4c0018080524b002664800c03c024004e059a180006080080f037be4803208037f300270880d60802f4103b79c8014136acc000a0804a81003f60806054dce000fc01c6380018dcff38003608046a90207fc805a08001f3080028d008389001e080227f08382c806e080346901e74080246dbe980022080615b00153c80f60804393006fd88008065fc8002e0808f530006fc805c08024c5019334801288fa800060080513500044080460b2644003c0ba2f4003608010795a0390809009fcf000a808003f130be20810408002d750f528817e080afa30090cc82a0080062b21c2c482707e41dc003804daa4004602ab40009e080038b22e064801e0c879800120805cf90009ec8016080003b523bd880509a29e8002aa11f3400240801645117cf480366be3700012080588d00077c806624afa00010,
  0x80028d021b70804408000e90800233027269001c042cf0002c0742b8002e08041ef00054c800c080069d0c588c803208000bf66fda0805808006c5009ed0801490b30800160801fe101bfe4809608001eb028d70806608000bf02cf94805008064f100598c80be08006119a97888002080469d00e3a4801c01a22c00ce0801c2d0009d0822208030d1018e2481f272a97800488cd748002e085eed700012c804e08002ab03210080780811baf0007b0800c4fe228002008100ab0005f880b2267474000c080076d0034d482f00800b7b068cfc809609400030000108028acd520007808000ad08c0d0801a08005c91d89cc8022080063d283d5880421288740002080130d02075080760800e59021da4805c097f22700001c80a0507324000c0d107c007e1554780072109be4004e0212e8007e87267c002c024094006a08168d90010508020080011b081bf08052550d7c006e080240500b5f08024,
  0x484a40002a0d39ec006c08016f90c4f2c804e08035bd01ef18805c14b5400076080010f00fbc480b4083ecef000084804a0813cbb002ee8801608001bb08008c30083950006080fe1d0005a0804a0fe944003a08278cf000be88044075a30002a0834dad00020c84c208031d506998881680cf3c80016080848300044480020800e17001288801c05ad80003c081564d0003d880060800cf73cf804803c08022e10017c480721343a0000c0800bdd6b2de88036181efc002c10d7c4012a0800cbb00681080b6080e84f001b1480a20809b2700bb4080220806ca1004d7c803e451000001c0801e3d0016c8801a393004001002b6ec000c08018c70b1b04807e042ba000d2407f640002024ab800f00806fb50014c8800a0808963002b5c8012080013908002330157e1004217aeac024002e4dc000c080097721d6a480422739000074080048b004738804683e164046a075ed80094,
  0x800d2132c4b880520801c2d00345c802610ddf8022e31d18c01ae080008b5b3aa081bc08007cd0048788110080b8f70002788046080dbaf0006b48036080031d3ac290800e082e8f70004b4803a080006d08000c11a0041003c0803eb901b73880080415d8004622224c00480ba324001e080224f00366080080800251120310804808034130094c0803c833588000a08014cb232a1c80300803c5b00d4dc81be0804f85000d18832a0803103018c4c806c434f3c004e08017bf00dd908028080002b1b8dc080487c3d7000260815e450013c4803ac01590012e08049e7002ecc80121325b0007008007bb01077080de080c83f001b3c801404f5440024b1d73c003c186cc4004c08006110a517480245a8dcc0018080046925b51c800608002650c5c10804e0801db303c45c800c08003470800581006a2d013a8a0d5803dcd0527000de2c49cc004e23cec8000208067c1006ebc80300804be3007294803a,
  0x80cc0d00020480b619b4b80184521c1003264b7d24004208387a30002e0801c0800ae700220880660b6bec0036080a5a700045081d605ecdc0060a6f2c4003004fbd400100327cc000c0802e790267b4801813b15c00240802a1300120c803c0800a21029e1481086702cc007449474c0004081955900051c807424467c00760801a6b04636880320801c19001da4802808003a904263c8032da22b003de0ec6d401f608035650144d880fc080a6e70003f0808c08007d36472b8801e96e03c0010080bc990018cc803808070c7000274806408051a70004a48032047ce000360aac2c0078038c8c002e08003fb1c35a880ae0800047066ec4800e09bcb001e008001b1010d90801c080529700cfa8802a1d5b240008088ca0d00008c802210ddf000060800833777324801208dd31b00006080b408011a7010b18801e08016d90df89c800c04185c006e,
  0x20f20001601e51c001e0800e9b0140e88026dd65f400ac0804c670104348096329e08009202b534000c3ee924007eacee300052080017b0a72ec80080801b310a7dd4801682f7d00018080c8a1000ba0800e2fede40004085c5c006e0851e000300829209000500808a0227140040080077317f8d4804e04af1000260d7df4001e042898009a08012c101ce84800808001910ddd4c8016ce4378006076e7f801ee26402c0028080b5690008c485ac58b9cc00061ad7680008080079f1a93c8800c08000a70474a08066084564700004c80ba080d8bf0006a080280899f37000090800c0b3f88000808005b300aef880401276c8004e25245c00f208017c902549880b408008cb14dec080280804429007b90801e080012508007f700c87d003e2294480024080142105c030802828cda00072022b84005015c884001c,
  0x8055ed0002e880080804f49000a78803a0800c310355bc801407adbc00521dc928001e041ab400320811c3b003ef880180800ef9001678809a3891fc01740800af1008034806802e8a4006008001cf0800419012e6d01ea19084806800666b8001c01f0b00006786e1c002c08128d7000a1c800a02ea88000844f368000a08064f7002d3c800e05bfa800ae092ec4000408021e9000bac8038086ea6b000044802418376400580801f97017eec8002080d3a5001508811801f398003c080074b173e208036080003b09b1e480b60203c8006408008ef004740800808032e905ce308004080041b003a08801e08000491789a4800608004250052e0803c080dc49001218800c08070ab00e5b08018080220300216080561c4864007c01d094007408073e500e2f4809a0800fd3011e20800e7cdf5c001e08507830000e8809a03d9d406ec08010510020fc8022086b68002c,
  0x8000b3058e30805ad979ac002c13b89c003a0800bc30e34f080266cf0ac00340ca58401ca08000c7080010f01c8b902bc089be670000f0800803d52001c654c8dc02ee080a3c70023b8807e01c65c002c3b776c003c6f7e5c001017e0ec008402e5cc00a2ba3000002a08015d71f7d3c802c97ff3c002e05aa08005608015650011e4801c0a6d07100000c80860836b47000058802408009230047c08004057318001a181a2400240800481005b24801208011633ed6388012155d7400720800b8d558190800a07b414000808007c93b2364803414646c00d20805689003d20818e28357c001e0802fd1018d78805208022db02d60c81940c0bc8900000481900801a89002fdc8362080095f001e38801e0800df340b21480cc0811d1100020c800c080006506cb7480128b0dd800042c6340003e0ae8a4001008001fd08e9a48084260ba4005a,
  0x8007ed001f5c800c0eadbc007208000b319ff80800e4841b400240e79f40028080013d04416c80120801c990493f880420800853002a2480366750a80042080a9bb000b948050045694002a081f38500014080820802135018114801244a588001802e4b80012239f4c00260c9ed80006080848b0010948054085779900029c802e1ba1880050080ef9300323880040800f951a8d40800c0803e870072d88090422f2800300801c8b000fa880f8080042d08005db00570900cc2db02002a605893c002e08014210014b8802408018c715a5f0802c080402b03f9288052081cf4b00074480480801aab01203c8044080085982b28481988b9c7c02520d1a5800100a5be800060ed9e4000608145cf0004b080c83b1500000a2288dc00a8092c2f900000c807e8bba20000809b3900058080008b08004b1032fa1002c080bd9b0037a8803a5e3ac4000c080314b009cb48006,
  0x800c2f003b948018bf40cc006609286800aedd39c400020800851009178805a080163d0014b4801c0e5a94007a3fa4f80016183d74002408000bf08000e901b48d00380800e1d02383c8096080103f00734880580802cb70016c880080454480054080011b37003080060813ecb000c1c808408007610099148010034df400680a708c02a608041bd0026c081ae08000c707577480da05ef70022c09109800b008d4d9d0000288166030b64003c080077309021c8036081531d0001f8800c0802c9f0a6dd0800e0801145036f1480b4080159700275c80e2080083f242d488008080028108d718802e248f0400482a446400485aef7c0002134a3800120825b470000748030098a1c002a248000005208001cf08003e5007f5d00081269c400a6080019903420083e01f34c003f608052c900681480d60802c57006ca8805c0811f0001c0803bd100289880140800577164230800a,
  0x801a6b0304bc803608000353b190080e6080505303187c81f0080021d08005db011815005a087010f0001e080320d33c4001c080024114c8a4805c02be44000c29dbec00100cc1ec001836e34c00f0081374b00057c8060080127900ebec8060080017b10e234804a0801b37013e50802e08065b900204c80080802581002e0c81140ff3ec003c080a129003544801e081836500009880540802d4d02410082c80801a7b14dc9084280800d210077e080ba0802a1d0011a480540ba85b100000480100e21f4004202bf20004a08002cf014df480420bee38003408002a502ffa0801e080008b1036748026032de8001ed92d6c001e08009d905dca080580801163075930809205e0fc000416b6b40096075d98007808010b101d0e8800c08076b7000ff0800221946400960811c5d0000e0806c081a47f0000c880467dec2c05c60800dc940055080b8aa994000127a37e400686443540004,
  0x818587000194802a0e6a28001e08007cd00592480b859b2cc00ea08000df03fa68800c9d7f10003208013810020bc8028080063d02e914804408001df0351bc801e5bd10800780800abd00bd08808833af980012080057702417480320801e7102bdb0806c080013d015428803a0a1ff7900000c80cc02e5fc0014081b5650000ec801009d53c00a4051ab40610080474b0003cc806008009fd0104648030060dd4001a06107800369264ec0078944ffc0052031f38000804af9800287f3788005c08018eb23401080a251affc001c080002516ee648044c0f6640016051900006844c1b0003a08008c300219c805c080181301eb5c801808003b916c06481000801cf307f0a4803604f63801580b3cd9d000008835408024d70095508010107250002001def0005808005cf09ba00803c0800049032898804e080fd310001ec807e080092b15a3508042,
  0x893f4f000034800a08019cf005b3880d8090f6f900001880140c95200028080043f0281108014605fd8001006c4f8005c105b9000060285ac012626b3b8004c08017e1001f208024025b78000816ac48006a08006fb03789c80060b1d9800f60854bf90000b480140804a89010a2c801e07b1d8006608096fd001114813e082badb00023080a00629d002d214821c038e0800665356d9080020803a5102438c802e0800f6702c3d080080727600034976a58005a08000a30da7b4806c0802f57002f04800c080446f01622480b6028fd800e20805f1100138c802a03b0100044080a18d00e31880221803b400480809c9d00aecc8102021f9000387e5fc0004c64ed6800380642f8001e40a11400300971d4002e037740001208082310055448032080031d046bf8809409141005705c03d000327b2a7400d8,
  0x11bfd80004025140000608012fd0343748006056ce8001e08003a100a26c8030036e0400360806c6500312080601b05a0016a0865c40064080f5b70002948012080061f01e66082640705a800440272f000220806c050020f4820a08d9a800ae0800061237d5cc0a4080015daa842c803c2b09f4037c0804633001614800e0801b5918cff8800c0324100022022aac001817aa74006e5700e000060800bb7001a448036403ac800540800095080033b05ca41002808007370097508098080328d05174080ea0800301005da48070090bfe300003c802608a8e0b000040805e36014400080818595000cbc8034274bcc005608007f7005fe080ae37d75c00c40801981059b2c807e0e55000008d948f000b2b8796400c05fef8c005608e556d00002080b816dc7001860c7fd400bc834d0c03520800029332e08804808016b504c4588056,
  0x2364000e008002ab00ce00819e0801a6b0013e48234b37634024c087258100008c803a0800a1f0017d0800c080043f00ceb8806c08001f752e960805a029634001e086d7390000308006080396b00084c801e0803e63020cb880c808002a5011db881146cfbb0004e551c24002208008ef0f6990803c0800fbb107aa8809e101bac00220802a1300e7d8806e09bdc4019608000b3080032b0354310026b63f6c00221e18000024080121f48e53880541aab70003c023d78000202c10400e208008539786f081b808001c1009a6080040801dd703979880060923c9100003c802c08069d30090bc80a018627c001e08243af0006d88006081124f00102c802a080023b006828806e080629f001cb4801008869650000e4808c20ead400220801b6b0fbdc082300801ee310172082b802eeb0014a08079cd00067482521097c8002a1bb4ac000606e3480090080013d36c8f8803608000e308002b30595350042,
  0x209100062158b3c002a080013309740880341325d000620989140192066bc8015008a638020a082234f00064483180c4a715000004813e084b487000038806408042e30250e0800c575da80036081a42b0000e4800c0804df902448c80185f1e1c00065396e8000e08063c1000494804c080757700378c802a08006d3009c0080300ed4e000a265b0a40032080b0b1004d9880100802e7900e3b88074080dd0f000e50806aa48fbc000c0800c415dba5480622cefc0029408063f500d4a88232155a3c007a069bc000060338ec005e04d598009c0fb040019a451384001c0810963000354818255855001d4080b4650015c88016080427d03027c801a0f2eb80034080016f053a60800c08001e702adf8800e0805eaf0192dc800c0800d1f057a1c8064080067900837c80020824b3300009880a001def8001e080b26d002ba4808a08010850038b8803c,
  0x8028c100d638800c081c24f0009f080300807211000870803c080083f0052088018080115f046458801e048ce4001e080023327f9908012080b8750004a4802608006c5004a60802a0800b6f00533c801c08000290800035450a75001e09fa3800506a9988003608115d90017b4801c08967c000608043ed033a98803c215190006608008ef020364809001b9fc009c2be594005c080207d00a45c80ac080008301d0f480e0084274b00047c806455a8bc019a02abe000c00800d8707de6081c004aca0000c0800097080fe8801e093e04015c080062f01debc80140802921000e4480360809efb0043008052080735b0164c4815cad520c00742915a4003608175e5000290803a1919dc00da63cc68004c0803cdd02151080240801f0103e05880080801843180b18807c339cc0002a080031d01218c808c12f79400181d4f74003408016070d479c801208007cf143bc88020080175d00d2288034,
  0x81a66300012480220809a5500037880420ebc7400600800df3034b6c803c08061f100abb4810a080025108002690607e9003a1aab3400381b6b8400100800a3906507c805c05ef54019c080281b0dbbc482544654c401440b833c018656a578011408001672c23108058080002f1dc700802a0801367009f248036080228501c140828a08314f5000224804c550bcc000208007cf01b3d0801cc71028000c080050303ce4080081063f000220800dd30128c4800641f820002a0274bc001e2266b0001430b158004c0800359018ed08018080d247000ae080201f9c6000b4080025f00ec78809c5bd380001604640400301c5c3c00b606dd1802040d2380032408014e32d35788300db855800c008013f30045c88076080468d003084800e08038dd002050801c3bf328000c080015d0cb22080303ff000001e0807a6500071480061522080048,
  0x80413f0005b88008250018004208017b30020548010082fa4100017480560802089123478803c0805fbd004d30806427b2f800a47e5e60004608026cb00261c801e072ca800060803d6f0023dc805a08006ad012e588054587a9000a40b73e89000008823e0800139037044816405dc7c01a4080038b005674801608000f1019230803c0a4bc8000c080017b021f6080d808001150227d0816208002bd00678c80021bfc98006a080008937251c8032056450001e87e704004e08002e70058b88046080004f241c5c803c47d7bc0072080033b00711081400376d0007609540c0014080acd900062c807c01a94c00142f887c00dc0c46ec02f68f42180070080ddcf0001f882f408026f5083a90816208007cf00213c802c022dcc000a08009ada144e0802008005954650a08018080ba0d0009d0805808002f904104080080371900048080071f0039a080242fcc78001e,
  0x800a6300564c807a08b6e51000020801208000e30f15ec800c080ff8b00136c800408001d3080051100933d001ac34cd8003682bf8c008e080007108001671e8161003e047dd4044e04f81800720803235006264807a180000508000bfb0e1b1406c0cc698002e0593ac00180802cb3015f24802c08010f343148c80240ff2fc003408006c5009d44801e080044388ace880080813f270000e8800c0262a0001e0800a81621b8c8072080043f506b00802239e844005008000f108002ab06a03d00180800eef0ee4748016080864d00bac08014135868001c3fb3a000122345c4011a0819b91001788807e080092f004194802c08047510003a4828c100001f30351c8072845898002c08001390caf60803a08001c101efb48008080326f000b0c802208016f90013988074080b6290013d080e814c76000441c2f380190c37ed801e2080038f331f6c8052080022d018db08002993aac003604c120003c458b280010,
  0x8004a303eea4802c08075b9000ea4801e080dff3006cb880600803ae5002ff8807c08005775a4260807208002c52edd9c805608307df000070802201ee04000c08000c1454e6c805a080654b000f008078080038b005910801e08b24a50000b4803e0802335000ec8801027a39800180801b7f001db88008080aa4d0004d8803008000f1010ef88040c87f78001e120fe40062080024b733c78803003e75800ac2bb060014008048ef00a1e0820228335c001809c51c00de4d265001040803e410012e883d283425c00060240e8001e080082702ed448018080b48b007e1c8066080064112d40080a008001f3007440801808005ab155850802416c038001e086148300003c802009ebb4004c99dfd400060e59c80006078a14006608110d70026108050080229d06a0d0802a0829bff00007c802e03b100002a028224044a29245800620802ab90121cc80160802803036c18802a,
  0x1ffd4000440800abd0618f8806603512c01a29af398014c03b09000060800dfd03aebc80120800d3f0017e0804c0448f8003c08022730bb4d08006123c0c0002080109301d6c0801e0b9962f0000048016092f8800e4080efe9001e30804808020ff01b780802408007bb052d28802608388bb00045484509824e4001e0945eb900001080280800223452dc0801e11fdcc030808013eb1f363480be0800df30045488006083f23900009c8006110760001808071d1000e7080740801a6b003638803a08007450522fc804208144410024f0804487c17800120800fb3006464801c0800f07003b34807a0800a57001b588018581f68009c0801d3901f130803a08162400423992280062080103f006f94807625e3d80018080a855000ee880240800fd3001ef08054968a180008bf9158004cb73de000420a0d4c013e08049df0004e08008058d9006fc0a663930000088016,
  0x8018b90e1858816405b880004c09d788004e11efd4000208042b5002878808e044a2400aa28eab80156b1c11c001e8260300010080058111eb30802a031dac01920804b770046688038063628001208023b10ecf44800c08de03b000014801c0800455020d84807e0e11f80128082f5e100011882a008151e50036e881b62b4d640076d076d0003c08000ef023508803c1ed9e00038080df2b000bf08046080093587a4dc80c60828bbb0002e88030080097702e7e8804a0808021001de4806a080007f0ac170803c0808ab500034880300802b4f02ebd880380803d43000ae8803c6f245000180802da100bba080361fd17401aa8d89e000b8084ef0d000030803808000c701c0408070080029306d560803c08017bf0205f8801e09969c0086081f9a30004a0827a080543b0035f4804802c8bc001809b784007208129310001c8800ea56a94006ca4bce4036a,
  0x800241029bf4803a08071330006188020080215f01ae888012041e9c001617bf68003003112800080defe8004005cb68003208d05c000a08018a7001740806c0808c7b000d9880021a225c000a080222500435080260c7b8c0034080080f0d539c801e055b6000140806ae7005c68802e0beddc00a408936c001208080c9000f508046080017f0a878c82f60817279000ae881ea080275301c53c81c2217260002a0bb38c00440802f450a356480e21396800348037110002cd3ab1800187b4c28000a08007730045b480081cc85c003620dbc8001001c098000805daa8002a087d91d00008c805a0802c9f0017208028080021d017bb0800e08011690aec4c80400802f41025a6480240849e7700009c80061def20005ad94f7c00860803c0d013ea0804008083b90025e081920bb134006e0800b930271a0813e08019cf0026a481ae,
  0x89e72900002c801047fd0c0018190524001a0805723025258801e0e0374000ccc9e6c00dea83cc8003a080763d003cb4803c0fa01400ea0800be10040f883600804be5002298832601e344016c0824d2b0009fc80cc1ecccc0030080082300210c802642170000180800b3f179410807e080035b266b7c801e3ff518001607a184006e080207d073c3080340804f2d004e188014080009549b400803008000973891e0800c1150e80096082f64700004c8096096aaf7000010802408003b900d328802e0800acf006954800e0804a81000770804608075e500039c801a06a5b000280801db310296080240d1da800080813931001238805a34ed54005a08048e5011860802e08000e908001f304c83d001e0513a8005408007e11019a08128080003505467081ea080187f002e148204083fac70000b481d0081e02900030480180800a7f73075c8046080014b01702880480874380212080052f65426c80fc,
  0x76ed400520800c9500f6a88056080ca370045c480dede1f00001c0813df9000528802a1c233c00ce08ed38000c0801a2f00f64081240811db50002e8801a080128f1d7904800c02473400223799f8005a080119b3aeffc805081a8f400c4080013921c99c80de71bb9000de0801c330066248576080a387008fb88060080052701c788801e0821e930000fc801408005b30109c48042080075101df00801801a2d0000c08003010189988012b3afbc00042fae64003008024b50041dc80a80808495000774800e080386f002cc080c608000a3142b5c8048392edc001e1aa328003c0830109000170800608107ef00415c807c6d8444002a08077b900b35881aa03797400da980e700174084b3850002f8830a08011a500b9c480cc7d151c00200b93185000004800608003ad0bd1f080360a7644003a08028750010b0801a083b7a700028480720800115152e78801009b07c1000018800e,
  0xfee980224080170f00182080600811bc70000e0827caf2698005808004ff1fd6b88024576ff000fe0a739c002804568400240800fe90037d4801e0800977050e2080ec076f48005a5463d4003010000c70b6ffc80100b5524004a080049d2285c0801676b36c001208006bb064530809608004bd06a8cc81143e724c042c17e4dc00200804a23030f7480222e7040006808006d3002950802a01bacc001c08017b3238344800804831400340800a6f001cbc8008080026901250c8058474c9c019ac3e0980054080082100c3d0804e078cbc0046080062300787880de154f5c0020658e8c00060800a9f0022608004080cf89005538802608006a10b7ecc806c08030b90022c4814e08004090fb4d8819a0ab944029a08001eb067610828808044a1049ba080600801d9905756080220829b150005f4802a777e280018080015b0529f88018081b395000978800e,
  0x71ace4012c0623c400e6290638020e080002b96db2481ac029bfc000615c2f800060813c15000424801c080245f00141c800220e6d000340800cb30083e88014117760003c08010e70016d88030116a9800120801bc5001e74800c02739400a2089dde7000058808208022bd0031a481384fbd2c0326888268001c08004cf086730806e05ca1400a2084217f000050801c03010800180800c730a597880261c145c00540472dc001008001c97c48a480300898a730000248014080023300b9ec81320e999800761a07240080080179f07529c801608008db02dcf080120807e2f0007bc8036026e200026022e7400885727e4001437908400280880c2100006c800608002954b26408008ca2e30017e0c0ffc00542620bc010a0ab4b8004243b82c00a014ce2c004e08009f799688880f208019b10f3cdc8046,
  0x812e1b00088481020713a800340802f1101671081580fc10000600883ad3000140800a04d01c001e08016e1006bd08026081e04d0001e4801e080aa3b000ea880105d7d88003c0ef25000780800313612d2080a80592b0005a08010032f0964805a0c01f8007e080ad81000324818010000256e4dd4824008338ff00015c802a08005290117d88026080334700ea1480400802a55002de4806608068c5015fc0801a080ee0f00062c808208074ab00151881d00803001005c988060080cfb30006688040631968001405f380002408e92250000288016082ffab00006c80380802c930007b483c072de9400a601bdb00050905870005e0803eff00603c80022f2e700034a33ff80014037e2000060cb9031000004800c08034ff000b54806408046c70026ac809808000a708001fd06572d00e219b300031808005d5809df08062081929d000b5c800a08be07b00004880e018456800460804e9500255c8048,
  0x8051c1000d68804808d5c61000018800808607b500003880a60800dd500156c802c428dac004808071fb000544801221ec5000280944a000560816a77000d948004080033b00872480380800443b6a4c480040800e6b0015fc801e080119b01e498806e0817abf0000c4805a1276d800840803139001160802e0800e7102fc4c8264087763b00002480aa0853d2500026881b40801c130378008126080132d2db10c808020000053e2b1c8046080249b0fef88802c372950003c0806d27003008801c0803565006c608074070ce80036080003b13a734801e080161b23a6b080420823f400462e6c80005c081304b00282880b208001fd080031d01578d00ba062a30001a1f787c00660824c590000b0822c080f4210001c88050082c5fd0004e8802e08d734500008480aa184d480094082fa55000a20806031aee0007410c3a801261e2414028e0803a6d000710801c08069a30036d88078083ae770000788078082d707000258806e,
  0x800c0b1649a080149f12580016080079f00afd48032080510d033ae880700800167015048802c2a707000660801b7300a424801c080c27d004eb4805c0f4b640030c59e7c005a7683e0002e080374500621c80ba08000a7015f9080260d50740034059f4c00082c9dbc00ae08043370003b080ac080157d059208801408045f5013730802447aba80304084bc7d000060801ec26c04004e080f60b0038b8808005fbe800060801931007bc48006048fd00076102bdc0194ad8f9c00b459f92c02e208066f5000410808208006cd8d61d4800c01caf4001e080ce93002568801a044c5c002e01fb18004401f48000300f3ca001120801edd0030e4801a08189a1000a788234080024b24fb608010080624b0012c0805a080b087000fb480123879d800c008011ef07d3e881a608091030004fc812408034d30687fc834e081a6ef001428800e0809b6f000644803a,
  0x35f4e400d41872ec0024080008908000e505ba9d0028100004f0507fc80240803d2105a6e481ee0801039002c80818c0801025029318805a0277fc00e4081d6db0000f4808e5355f00014408ed8004c080e507001d1081883dca00000a08080bd00603c80242548d400720800c9d1c38c0800c0802bcd01a5f8829c080332b02cc50804608002330189cc800203352000a007b5a0002c080240b002138802a99e4a4000c284324004c0284ac0038097a9c036c080155f0e868481420800425222618816e302f1c00200801de1005f8c801e08005a7642b2080720511f40028085a5b70000cc802404e624003c9e2cbc003c08000472a024c80440800cbb005584806608010f3021b6080d08475c0018cc379f800a4091a20004209d6f4006c33544c0006083dff1000058808e080015b08001670d3555008c207b3c0142160140056a07ff2c0066,
  0x30036c00ba080006105b0e0803c622758000808324c500027880060800b5d29ef348030052de40046080d7ad0062a0800608000d308003df06489d00240803fad01ac7c8012080010f0b5fc8800604794c001419ba6c008e123d38004a0bcf24001808000bf37072c805a08003b944ed6080ca0c2e5c003e1ac71000d0080c2cf002490801e0802669002b5c801414be6400040800305036f0c801e066df8001e2126640120095f01100000c80e4080e705000a8c802608000b30800175129779004c06eb2003f808022e1005b90821c08015650ef3a8817408018df12145080065c2fac00d2258ce000a202c54c00220802ce3001218803602eb8400560803e770023c0801c08440630001988024080d65d000540802a080502902987480480800aed0056c4800829525c0004080079d3255cc807e0800251043e1880120801537013794800e08823c70001588064858840003e080d16b0006c481f0,
  0x80010d079c9480185268640028a049040042080bb69000270802a950664003e0804b49000680804602421c005008009ef001c24804608112a90002b88014b84d20004808001df08001f30902b10046081adf50004bc807403e594003a080e56d005778802c080811d00157080760802f81075a44813a031810009c32183800040823a71000b10801e080002908001513d3135009288d65001c208003b9006bbc816009f84c0560080e68d000db48006081cc4f000ec0803602eabc0010028efc003016a784000c0818ca10001ec80120800cc7003e88800808015bb008458805204ce8400300800ce31d2a04805a080010f01a6d0803e3162a4003a11346000320535ac0048c7ad2c002a216728000a0800727077e14802c02c48c0016080013728b900801834a910003ca2eb680050050318074408026ef00d6d0816edbd79c000408009a31e762c803c,
  0x808587013e30800e080a5c5000d24804001dc940006084b8030002288042080094f051a8c801e08623570000a8805608017b908b8948040025a4c00186e14ec00540a9374009208004cf00e9008022023b14002608003fd0903d0803c3c5348007208034e100504480940801b8304107c824208000b3beb518809608001a30564dc80340807dbd00c7a4802a08003f5012a80800608009fd02a684806c08000b508c04c8038080013701f8348036082102b0003408016141b1c000805438c00d2081f109000d608016037b54001209e6d0026c080ab4d0004288196b2a07c001857da4c0006080cab500231080360800925167c4c807208049b5000c008002084863b000044803002995c0088886704003c0a4ba4003209320910000108016080015b092c34801e08029a1001d8880200a554800480807e7d008eb882a608127130044ec8076080003d2970c08008080def500653082e622554c0008,
  0x31cf000d03c44100006109e84009008229c00f208010a354c020807608cebc04f20b6b5000740803bd70180e8806a08011d71dadbc8258080150b05706c80a208002b30c20a08032080d6ed00691c8012080003508001b7108219008402149000243d2418000c0800b995840308040080191b00171080381af900000a08006fb06dc2c8008246f2c000a0a1fe8004a0806b2d003af480c0138dcc000a03e16000680800cc77246d0802a35ee2c001208031b1000dd8804608004c10035dc805c1c7bcc00722a4c3000360800de50036bc805408003a1014cfc802498612c002a0800e27001b8080305b7960001003f900003c285a68004405da0000ca3bf1cc00300f77940014080187702ef9c804c0ea7ec001e25b63000140a0cd4f00000880a608016f9204e7c81341e996407080814615001ab480c60800313023ed88004,
  0x80169302ae8082bc0fd3f802160800dfd008f7c82ee0f6c00002a0845d6100005480143eeab40024080492b01df9c802a7d4028000a612e4c008408006f101e27c800e900f50007e08005c959d5a4801e119098001003cac80008080244d01f13880060811a1f00022c80420807b3500a5c8802801baf801020806ceb0002348084428c7c00800800f4f0039dc800c918cdc002804bec4005c0805e570008e4804e20b2a0001608055a90098f480128d92d0007a08012df00d76c800c0832b6900010c844a4d1a90039408c5f2700001880380800d8500684880040801a3f025830800e083f77f00005c8012190910000a061bfc00260807385004a308046080c34900015c800204a92000f4252f7800680800a7f003668800c0800bcb004c9080281eec400002080177700f164800a080245f0006a8802608009490e8e0480a209962800345624100050,
  0x14b1b000761b914400260800101080010d0122d900180801147038eb88028386538006c0800a7f007da0800e0801ac900be54804008003771375ec800c0800a97005424803e08d2900060080095f03f530807c0801b23097e18802a08004c11b0e64804208000c5080027702562100140dad68002aaf26f400340f0114036c080651100218480260800191080036d02e9a900480800d0f0862b880360802b690a7dbc80400800b57652c2c802c0294940024080222100091c80060805e2b0002f0803a080bdb30006e48056093dd000240802a73012dd88088080006108f778826c080067f3afde0801808149990000d081140e7568027008002950104a880040c11a000180821cfd0006f08002038a94003608135f5001d00800a0805abb000a74800e6d0e1000840800d8002205259c01580816c39001a748058aabe3c00120552000006067074010a0808f830021208016042564000808004690aeb148012,
  0x80886700b3708014088948004e08098fb00020c807608005cb0dcc808044d1960800600806f11000f88802e1c401c005408006fd04aba480420802c870013b0800e083fef90000c4801e080250700e27880120804e670040cc803008008e10c362c803a08001857af9a0804808023a7001d10804802244000260f75bc003c0800e4b06269c80ae655820008240100401ca080592101616880e409e0c0002808019fd006db0803208069b3003d7c81ae100059300537080a40800f0b002858804c0456f001da0801093567594820405c97c003c080042501d13c808c01f16c0022080004306abc080c60801253007a348006bf87580056087a3400220801a89001008802c080522703616080061b8ad400180d0694001248ee00001208003d102c864820e0375c00026063a9400122723b000844f8d88006a080048b149b5c81c2080024b307650848e08000b3029fd48012,
  0x7e034007e5dff3802d00808ec7000698805a08078d90002ec817a08052430004f0802802eaa0001e080804b0063e480420800017080035f24d261002c864a28000a080676f0173ac8008375d0c0040080020b0092ac803026535c006094713c00860800fa70237e880b46ef33000ac0803e4100ab488044bfa8f001e00b9cb0001c02a19800983a55d8000a08002cf01bad4802a0800ab547ac6080a808001330603f080382eca60043c080089b006a0880d408007cf0919008010027f60003008001cd02268080840813ea1001428800e08023b1076924801c08020270945e480240806c65001344807809a824000e4fd75000280e8680005c081fe610001588024213b80024408000ad080048b0433c9003e08004690a2d7c8016b3841000442c1b4800700800c89476c288008080011b30ee5880b2ab66840050083e70d0001048430080a463008d9c807e08005fb0051d88024,
  0x800d8b019ac8802a48aed4004c08244f1000114823008a412b00004c80e20800137012d3880380805ad300f3e88126555c5c00a8080358d009124822e0a726000460800fad10b2c4802c0801c4b069de480060800e59028910805208081a70019748044056b9400040801cb700374480901d5f5c004806237c001e080062321dd108030083540500057080de5f625c00261abe3803066569b400160802ff90020108038080112d003980803c080055159e6d8801c07d1f0000e080246b01d71c8052100003b480c90801a08000531b835c801c08003f1d4af2480f006ad3400180804d51000a4480060810159000198800e08032ed094e74801028bd2c00aea7a15000080c346000be0800f1701cee480cc080201d00393c808c08009f701c54c80b2080018502faf081ce0a2b5e900000c8038080091d008c14803c0ab374004e01c8500066083526100049c800c03133400100801d53001794817c,
  0x6eeaa801f2080b45b00179c80940850a3100030c80260a08e0002a08029c30005b4803a0ace480036444174000c08057ef001a948006080127d000d98803c080030100663080205834b0001c08014a10044e880c003feb80012427d7c003c908b5c006c03243c002a0e9610003c0800ad946b5b88014318a30004679ed5c0054080a69300b2448086080016f01477082324808dc02a61f6c80020a0806539003b4c800805929c005408005cf00638c80480840a5300041c80228e4be0005c080021d11582880400804337007a88803c08000c108003cb0234f10234032d18002c081a0e1000110802408002c5080e18802a08001fd02d2bc806662c978000616805c0028a7c10c000c209b4400260800c11008878812637172c0094080189d00cfe48014034e7c0012080079f037178802e53d774009608006d900cc00801e080033d006c248056,
  0x80025f26ac108190080002f202950807418f748000a20feec000e99a3e800d20800b4700923c801e08006df45eb7880960800745409d148418080055702ac9c805aba3a380066081190b00095480244a6de4001804e9240008081d41f00035c802a481b40002407fe58001608003fb0912e48026086edaf0001008048080f835000370805a59db5c00ca083b68009e180de4018608000a3083fe080520800449005c6480e4080011b986fac806c072bac00560d21d000b408008cb3dd4b88058651b88000808004810339c8801c08168ad0018f08006080187d08b20c80441c944400520800371031b18807809aaee3000018827e0802d4300afac80d80800b65015adc802408032e900160c8130080005903a04480680875091000044804630475800060800871002a9c806008001d3080044500c32500080800287005c0c8016080064908006a30025b1003c02674801ee5c395400a2c7aa380090,
  0xa33f000280806155007500800c08053f3018d08800e0f007c00a60809b51008e8080cc08000c71882f880da080078d322f8483fa94a340004e08007cf4be1848042080052f0a782080681be530000c08199f90003988034589bf0001e706164006c08044bd0097a4802a081a94d00094880da08019330047cc805801fca40318951ec4004e08000e30193f8805c0800f31015680800a081415b000384800e0806b0f00e350804e0fa9f4002a075b600018040610007c08015d7002f28805608043ed03715c80b41ce02c00489cd9ac028c080fe93001d3480de0802add0018c08008080260500e530800c0801ad518f398801e03246400600820411000eec805408295b7000b3c806a1c6560004408001c90b6528802208008f9001e24801279167000200a08e61000010804e0806ff50007e4808a0800175021dc080280801f9d00387080d408682d50000c880b4080072756de20803a768f6c01ee,
  0x1479280060490f8800160803fbf000744804a02e9b800040800d1f79ff2080f6081dbbb000aa481fe0805f57001fc8808c0802a0100c5208024080caed0016a88072084f72300016c80b808499af00048c826408000df05a3fc811008022ed008e7c80300a9b140030cd79fc0036080325900085080280652e000b05f96c00016023fdc003e080016708004250101c9000a080009d0170dc8020081c5df0003dc80ae6c975800b8080e1d10033d880d4076150004208080470008d48012760e38001003b9b800301aadf8001e5aa50c00242e614c0108085819500018c808cbfd3dc048a68359800c20806217001f1c80280801fbb002ba48072080006108001253171910026080247f01a414801e1bd1680076092767b000024803808d7e8100002c801c157dc40020080517900183481d41e5a4c007e070a50002a2517dc000408000a30d0fa4808c08152330006148036,
  0x800649080085d003251001c08015652e38d88006a6c644004a294698002a1a99ec0070080153d0989c48092239da00004bb111800260803ee70068ec80d6080254f0281a0801a08001fd0d710480640801f4b00639c81ac080037100783480062ca64001c042f3c0001ac7693c00841e2a1c001e08013d50c1778802a08012972045e480160954151000018801208009f500c414812e23a56800460800c6d077c1c81041d443c00d69f6f1800988505e8011808021950599e8800c08004cf0d4c7080a20800b6f00255c800e0801c45000dd08024986488006008000ef4e2bb880120802e7f0906ec807208efa0d000020801004320002a008000250e31c08180082be1f0000c0816225fbcc00fe4dcf000024080359b017fd880224910ac00b00800d87056a1480fabbb5a00002136e4c001e0800779c08d20805e1a801400860bfbe8004005de8801b8,
  0x810271001a1c81f208002dd763ef080a808004090287a0807208055b10051848020035134000a0cb418003208003970bc9548006142558016608001371f14b48390a7c75400200800e350062a480660801223001a00801c0800e6b4d6f88803c1059900074694108005208000df031b3c800808001cf0b9e648090059b1c010208030fb048e90804e08016b507541c80360801b6502781880100800bc31adcd880140803bf50004c0821403b8f8000c08000b50800251020701000c5470080050080999b0004188012080051b01b3c4803c085838500007c800a0804d33031ae8804408014e32d54b08070080158f001110809609ad4c0020080006595f80c80a637f1b801a61b4e7c001c0801d7d16380c81e00802593000a14800808032cf09201480280800233035d0c805608003770094d8817808000e902b368811a08005bf255ec4805c0800f6b0c2adc806093d0b400160804a030029a0808014b22002320a43e6900000c8116,
  0x848b530002a0800208000e3080018d039315000c0802fab005fec80120804801000e60806c080071f012b08801e08016bd01e9d4807c367a4c009e05b568002a05294c00e20804bcb0036c081d604716400720809b00174080015d08001f301580900f0080fc65000608802815bd1800ba13248c0002100002b61eca0804802069000be2ec38c008a085607100030080060f37bc006608000a7039738809056617800060273e400a808489fd00027c80380859a230000a4806008025b100b1bc80b20821b39000198809201e59c022608000ad06868881be0801085250e7c818608009070118a081980802f0b006e308042080563300182c803c0f5e3400220802363001a108020075fd000040db4c8005a977184001e091346b000048800e02e3dc008e3b2a40001208001c103fdbc802a07b7c8002608089c3000524805408016e50072bc81aa080280d03128080400800761003f008096,
  0x86d1ad00008c80220803599009bb8801a655fcc0048021be40006084808900012881c60800f0d04fbfc832cc0280c006a080a153003ed0802c64db480022080061100408c800c55c9a4003605e1100012080fe9b0015e4802602242000460801087001644804e08279ad0000d882cc08000650b43a0804e16b86c006c13feac004e0a2105100001080ac0800ce3011d78806e028c94003608132cd000470801001db50000c0f0378002609d3683000014800c01ac2c000a080005308001af0381c100bc667da8013808001bb00b25880ee080059f1954ec80ea08013ff08d7c8806e0808bd9001abc8166082240900048080020800577059374807c0800cb92dd31480b4089ada10000248066080215b0248108108241140001a08000c551edac80580800bb9a10754809012966c001a01cc180048080033b8ec9e8804008000c50cf228814abacb1c02ee0803c4f0014588006080c0d7000a8c804e,
  0x786e40042080155f17a1508084080050901f428806e28fc1c002a0801af3000d78800a04dbec00381df62400902c6b84002a8869a0008a0807a9b0011ec804e086c625000050803a0801bef00147c801a69f7b800420800fb50100f48012080490303a960807008016330030c080e408035d50022c8837e0879b401a4263a0c00e43bae34000e08002a10057508054434228002a0809bf900431c80d6081342d000228800808005150596688012080368f012214804812880c004e084b03b000118800a080061700aadc805a180000b080001d266881403275254c001808002dd059584809608005950a91c08036041ac4004808024af02e6e480121661e0002e0801a6900e5a4800608005f3018498802c025d600046d4e97400a410c6640060c6adb401f208006f1057518816893a8e8006a080100f04aa8480380914b4005e08136bd0000d8810e4bf8dc0020,
  0x82bfd3000c34805811867400ec0c581c700000482760808fc900069883120a8c94016213caf0001018bc10003cdb1308003c080013908006f700c781003604221c000608006a11568b88044080183b009e8080120803cf700f85c8046080031d0df2f0802a07305c007e08000290800265094381006008003d100714080380803577018830800a0803ba70698348012080027707498880060c2fdc00120800e1d16b468802608001393588c48004080817d0093fc80aa0800c915a1640803a080119b031df480060800aab014c40800208089ef000d3480520a5a08001e080397d01b96c805c119f8c00040802479062ae480200801ac90020448076080003b0800935044311018608001b1a4672480a208000ad08006110230a100320800d2100314c80e8080095f001e8483320800b9302a0f8805a33ad9c002a0800a7b00a40080100976e0000c080109302a5588054080fd550020a080b408000e30709f88024080002908001c12746b10108224e20009e0800b7b0028548028,
  0x1dbf8043201ff5c000608d811f00001880e008013ed006058800601db6c003608010a300cd10802808001f7074fa0803e285e24000a3b1a50003c07d6b80044080098900179080460239dc001a0803e33000490801c08a348000208003ad17649480a6a06d88003206a84c004e0800907006d78800690a24c00180c9f2f1000004806a595c38002c081ca7d000f20803c0801bd7000d7880a2080205f01e2e482320264c001f20b1d140318084709b000204805c084c8c70002fc8022080139102d810802c086bdc5000058803408058550191708026056c2c007e01f6b8006008104a1001cb88058c67788000c0dc3e0004a080bd61003cd480e2080a65d001b788008074188002402a7d000180c89c000d2080fda9000a7c801601f5300120c4fa700008082a5750000a080b805397000560803235016c248082350e80004a,
  0x8019930e1fd4800612e368004209220c00120800ffb00b84080340800053080006d1f29a9000e080eee10052ac800a1a57280074080009509ed4080823cc8dc00080d0d1400369cadc00024084490b00009880220e34e4005c0800f291ceb548030061c94012c0802285064f3480420800f250d21c0808e080058f05517c817a1e7470011c0800c11077fa88028d49208002608129b500143c800a0826fb300016880480800a6700c7688260080f8270004d882fa080655701e61c80f6153fc800480800089343e3880460801db700dc8c800808051cb01cd74802e08000a30317d0804e08015cd014e448002080011902d170c00a04326c0042466608003007c158009c08047dd00444080540808f23000738804a080934300347c8042080062b0a838080ae080850d00782c806a080007f01d9d08066081c53b00074480ae080048b008748804e08082610087e48006290880000e18787c02b00800d5507542c8036,
  0x813d8300012c82de080032b31c7d8800608b46d3000014803a08080cb000ee8802a0800d010089948012082ebeb0000c08104080a94300038880460ea8ac005a61aef8005c03e6c0016005b50001aa0802ee70093cc800c0806ca1000dd48174a762a4007e38fcd0000e0becc510000048024407d44001e584ab000ae123a9400cacc3de002126218a40042084a5690002f8805a08028070d4d14800c08100610000ec801e06d37000240800fd33c6e4880461af9f4009c0221ac001a08072e3005870808208010b1005ba480080802897001934803c0766b4001828b6f400a0080df13001c74813208015110a647082a025dcd001da0800aa905976c803608023dd030330802c080089b03d538801c0800139080021d027ba100080800bb9014150804208008db01ffdc801e080201d000ef0801c080042d00475880f01a3f280062080008b04ef348016982908001e080121f31884c80ec,
  0x697c4009619c2b8001e08be5f1000044805839d56c02f4053f1c02be37ce180030083b5d9000408813808002232c1ac8804401f280000c08bac3d00002880400859c230000d8800e1b3a6c00241c73bc00e4080bd5900728c801603c450009c080183b13c9c8800231b6c400300808bdb003214805a0800059076840805208361b70001ec8014285bd4000c080043f05bc94801223258801201ff5b8002a08322cf000074807e0b1ea8008e78945c003c0809b6f00102c80d406721c00ca08067ab005418803c08006d302b6e080da101eac00120800ed5011fa883d204af0c0022080074f015c6080380802669000670802208cc4e700008480200804f6d01bd0c801c084f3c006e374bb8004691fc5c0038080018d009e24802a01b5a800b80872aa90000a8800e039f2c004c053c34000e344f080034080009708000df0180610096,
  0x80004f080011907bbdd00260826849000ed8803008aef8f00005880600806695000c988018080152900828880c422593000681c7180001042fa2000060800b2d0235148014123b44003405c0f401880fa1b4009a080049d00b280807e08001fd0800853007a6500d208004a920ece080bc080f7f1000aa8801c090e70003c05d22801043ba5b0008e080e8e10053f4804403c17c001c092881300000c807a080108700cda080722e59ac006a071ef800fe1e8404013608000590800251144841003801e7d0006608088850098748028095b41f00000c809e080035f0098f8809a080025901cb6c807e206778003608000d301a7b4805403b964005008038570046c4822004614c02be20f2c8002c0800a93bce70080b8080025700a4d0800608007db00d92c8056030b080060466108000a6d932c0030080abbb00309c80f2063c4000161fa8d4000808005cb00c5e48018,
  0x8002ab02b560804e3a9efc009e04a3f800300803c8900f0388034080c133007bc081f808036530015f080141829480042080031d04d47c80180856d5f000124802e080004f0800599092a19002a08008dd0051b4807e14c988003e0802b3306fb6c800c3e1af401f2206cf001260ff914011e08002e30163c88078080075764d4a880203dbae8007e080319109e3bc802e0800773075fc080cc080003b08000590b7a09000601a67c004e0cac8000980801da7006af082ca080b7d1000b8c80160609f000da2cef4c008808008f500261c8018080044f137e2c8054080387100fd448030081e3530003fc80360801ddb025e788008081e6970014088042745db400640b01cc000e76d870021c08002bd1da8188102093f6df000014824c8f0044000a08156a9000468802008003470b70e880161dbdf4004e08000470800301065f41008608d6a0900004480040802d070191dc80a201b1980048080c4b700019882b2,
  0x38142c002c9882d400760478c8001219bf54002608003fb00a7988090046e9801200800e8f04b2a880ae0dfb640040080028d5890d480ea069b28006e080772d01295c800c0801343008b348046080018d0b4f488068082ee350000b8801008014b1011a4880180d6e1800ae01f56c003e0801c8b090eb0809c0af348006c8e4e600708798d70004008046090158d080120800c6d2f7aec80200801543331e94805208002875053f8802401e000006208002570800709005f75009c088936300001c80d808024f7001c8480160808ce3000c788012038f04001e080392500115880180800c07001a88809c0800065821d6080363373bc006005391c008a080063d07ff2080920202fc004e08023d503d660803a080009589b76480020806ebd0007e880160800869005c4c815008007271815b480201d5054003a080b26d0017e880ea08007cd14522480ae08000c5080061f0351790114080078b05a5108258,
  0x1ac8a4003c08009ef0067d480c008096d100087c80b404b20400600805c2f00672c81b2087842b0000f8804e16b76401600802755003204800808dfd23000064800a91a7a8007a0808ce900079c803a0cf8a0011c0801c45179f68800a08083410080f480a88130b400740801cb70086e48022080179f006b88801e08007eb003f3c81a45e8084002a080cdc10033c0801a08009eb02056c806408131c500021c837a168370002a0e0e6c010608cd3ff0000308032080082700d4d4800429400c00420800b23018300820c279c080042093f2c00300801e17003cd4800c0800d1f2588a480180811821001fb4804c01b90c01348a7ebc004e085de000282177d00066080044f25cd648084081fcc00246977c4000e0806f85000268801e04882c032e080011901cb008032358fc402da080017510bb58808408001d309b460800c082383f0001c8803e0829ac0010,
  0x87dce001b0b73b40010206e13c00060800137bb6830800208034e100418c802a0ae4b1b0000088042080085d48db64802215a0b00038081196f0006a0804c033d98004a0801b4116280c8042080007108007510355310006088f04000a0803f7d0013b080180803b230425a0805a32e6ec01220800841001f788238087645700004882a8514c180240511ad801c20800cb5058fcc802a0b30b0001c080a0b500040880420800761daee0c803c0811a1d000f2480240eb17c00081e5af4005208006c505ece08050081b4a30008c0800a080003d03d98c805009216f3000014800a01d6280054080012500e9d08018084de3d0000608002021aac002a080756b0052e8800a7c15440062086939700019080700472b000800800053057710802a084d33b00010c808a22ff88005a080c48700026c8004302b1400360800d81277080800201ca0c005a71f228006408004cf0df200805a,
  0x3561c0096080b82100084080065090c400c0d01094009e0284d8000a2c5efc012c080c72d00012c835c3b135c00180801da503bd648004731eec00060570f00054c20118003804ef08007e0691cc00520390d8017c0801ab90032e0802e08009c700282c828a0803b7b017630813608244f7000594802c021c1c000a0801f7500b50880320800a996594a4802a0b546000064200040064080008308001991593fd011c08018a7003eb480760800fe9003b588080083cd130002a8815c8bd1b000d8081003f00080080e21738ec000c080026b0069cc8050da74b4006608a8d8001c100002939e580801e17196c0024080a099005cac8002083941f00011880340801a7b000ab0801e11af3c001208192590000f080540800565262f988044080154900620081b00801d6300862080820806d9300156c8096036ff00068080058f03cd6082b6040f5c014a,
  0x941d0d00001881be0e3b3400183365fc039c08013930766e481c841458400fa08003ad11205080240c2f88001e1920e401440867639000024800e08006d3005998806002bb58008a080bcb9005e8480660720f8001c080016108001fd01fad100260275ec0066080064702ec7880465804dc0012080730301beb88036082941f0005048024080031d4ce8ac80140801d2101c034800a08039b304657880c00803fd300148880200817bd9000ea880300947980082424d7c0042080429d0075f0800c0800067080058106d9990080080fef3000c2880041541d0006c080568d001e78831e080401b00087c8066080055111e3b08020080394d049db0813208080ab00179c81da08ea48016807409801060800a3900b6f480382de95c008a3a3b980010080132d019518803c080003b132000807e45971400200836e3f00007c805a080010102a370801e8c6ffc002a08081df001480800608000c508d1948004,
  0x8005ab00611c80824cf7e803e60800ffd016004811408bf3a500001c80220805e4900558080420802cad0009e480608999dc00660aeb7000440ae7b80040105288017008004ff00c0b880280804dc9000378800273b1540046037158002c0b51b00138068920009408001bb0a6e48801e09bfa9f00000c807830765c0042cc67c80042080955f00560480260a292f1000008800c0800083042d6081bc0497980274941dc0028a0800a93012314803c083cb330001dc802a082bb590000e0802e080120d026cdc805494cfec001a0800f59007468802808011fb026598804a0801df90d1864805e044748003c08032d101c050801818b8e00030080001d14910081ca27124c0046065160000e080210d0dcb1c810c080010f7c36d4800806203c00668637b000b808008f90075608030812a00003c080003508000430c9d69408c08034910605508058ba32400054,
  0x80d369003c9c801a042ad800060805c3900f2bc80dc8229cc00720f6750039e080164f006fa481480b0904000208001c100af0080700800d85020520805a092dcc004e080004908008590368d1002c05696800605c50a8000409255000620801db3006a84804c080121d0802d4802a063600001e7fe48c0068084886500004c800a735de000420800a6300164480bc4e799400de0800455c27c988210158a5801421158b400086840f4000a7170600014621a1801e4080101f004050803008000830856b0801203d1c400661000011080003d3c3de1003c020c88009808382af0000688138d5ebb8012616864400a008e5553000024812808026dd00ec5c801c08032770006e4800c0c918c00740802f5100742c800a08008e1009420801e0800d0f001f2c80309745740020056b1c001e080045d1637f88072a9162400060801b73000d48810e,
  0x281ac80028081ad590000d8801a08002090283ac801c12ee1400660800047043350800c1f6c68022e021bc400c89906ec001608003d1bfda80815603c72c00543ea92400383ebc9c014e169320004208027b3082df4805a3d4b08022406c3200042bdb05c001e032da000420c7384000a0801aab00415880180801b2500efe880060b3cdc002c0368b4005a08006fd00520080520801d69097f2c80260801163001730801e08026c3001274806026a90400ea08023b10191c08090080341b0477a082440801229003ee8805a08400e10004d480560800851088678822c2b84200090080009d069fc0800608f2d40012081135900417080b6d6ba54003c54c1b4005812d23c0006080a10f00027080061a36ac000e01ce8800105ecff8002c082c69f000170802a0801a7d000eec80580800295080047f0158ad02c6c9fc40000a,
  0xcadb000420802e2d0a7f9c80340a8d2c0014081bcf5000f14801e0802ecd000c80801608002cf005c34825a01fe2005380800c11001950801808024190030008036276a2c001a0829c4700026080a8c09df0003008120d7000410802aa12c6c005249d6e800860890b1500002c805a08cf98000c175ca0000a16998c0048080094f00c12c802a0653e8004408006f103faa080a008002771b1da08044020e180082080132d09cb94820c09eefc00d601f6b002b80807ead0164a080cc08059ed01f27880d408340d30000a0807c40ad78002c042d90000601d8840010023c94008c08000136173e48058085fc81000174803202e6d8001e080ecc90001dc806608000ef03e170801e080e0f3005f8c810208011fb0015d0806008004ff0119f080460809feb0001bc802c0809ce300c6ec80d60802b9901e72080080776500070456630004e0808ee7000a8c800e,
  0x2225640012083bfed00016880a405c9500178b1576001700802149114a00820208026270a1de4806c0800c5f17c15480080805f7b001a3c80de08010850029688016045cfc00503715b4007e01d7b00042080332f006f14819608000c508001250122a10002066764004c0c2afc00680800eb904561c80600800ef91aadb480ea7a41a000700801c8100210080304f5ea0004808001371717508078080120d04dca0801405ee8800881dbfc800c808000f108001eb0ab429002208003a926ca2481200803ffd00051c807e08019b500121882f013878801840801a7d006c3081aa02604c00380801e0b02254c800a080003d0f5a78c09e1cb07c00160800ae50e3fd08048080033d82bde0801e030d440030080141b00387c8032093ee0000c04afc8001e01e8cc001203a4a8007008019a301f2d8813208005937fe9fc802c080d8fb00011c800a01bc4800025e11bc0012,
  0x394300034080855d00115880440801c3d0055c08042bc03140012080013907e96880463a7964004446274c012408007cd004f2c828808068110104dc81b2939b18000601ea3c000a08000ad080021d1e5f2900085f4f68007203f544003a080006d053ac0802608c0f1100002c8042080005908004cd028851004c0976f80170080a29b0001788178080007104f09881469d6c3c01240806343001a1c8056082179d000c98800a08082b100303c800e041108000aace2dc00300802f4100740480861baf78004608000f104aafc8012080015d0146288044080f42100136080de144a340106081240900175880ea0800c2558ac1c805c080015b11344c803a0800529009a08805c082a8b700032080de08d56c02be694688001c0802a6b02bcb080380800d034ccb4080160a01040026080c37f001ac880be086f6f7000084803e08078bf000410801c0814b19000468808c0800641205780800a083f5bd00027c8018,
  0x431100066081673f00107480600801df50589bc801408090250044848066024e3000e4080c3b5006dd8802208265f900048c805a08004e10070b0801e080f0e300027c80f80801bf70c26bc81fc2ed6dc001e1169d000320fc6ac000c08003a900554c825807928c02a6030cc80052080006108001fd0b8c1500063db138003e080273507ff6c803008461f30001fc802a0809f9500093880700cc3d8002a257214003008005290391a48042083fa270000c0817608020b90d55cc801608061c90006488008080076d0a9d98803408003d100c0f0801a08000ef01b184803a0803acd012018800208013f302db5480ac0800a750053dc82dc0413dc0032081c4950004f08006080010117230c804e0804c4b000e488048080082104a128800405f0d0001e080058f06e91c8024080007f0317f4803c02772c00aa0803607019000800408010c9001db88198081743700082882a8771ea8001008020ab001308800608e5fc000e,
  0x32b4c02bead757801da08421e500007c8010080060701b1d4805a080002b08000bf4acb81007a093f76900001c807608000e9040920802a29e9a4002452f14c0002080a1b7001900800408000ad08000ef0851590030379878001e0806c730073d4808ac87be8001e08148a900083480440800581025064804608004fd004758803c0b23800024675a38000608000c708002770ae81d0066080139100e5208026035a5c0040651f9c00d2158250010e3a85340054082d589000054803e190eb000180626800054cba238000c0800101048bc0808e0fde0c003808a5140078080bcd100a8bc805e08018f5024648808a11da8c014a08114710001e084580815bd1002f908046080035f078fcc806e080694f000b08800c08016eb0a877080545b9fe80010080166f002a48800e035d740048080d12d000d8480a0080080f00a35c8080092df3700002c802a0801b550a92b88054080011511ae008058,
  0x801d8700b4fc8284358544001038d564004208003978b2990803021789000ec0857ac7000038824408016330017d080c20801e9509f8a480342b62b40056080103f0059d8806474793001680800209012de080e0080008b08000c5154521004208019ab0a3f0c804608000c7080038f085891001e0ab9b4006203c8f00006080034700a3e4804e08889800c60800709007d3c8130080018d0266ac82701e009c001a080dd9b0007d8809a18309c0042080293f065af080446bd1d800300800a8b007418800c09fef000100286b000540a23a800020805e4900043c80725a11c0003440e228004e08134ef00144c800e080076100dae08030080003507ae40801e65a914001e080081536daf8805a63fd6c0076145518003e0806037001aa480d6080060d018f00801a08330c100080c812602548000780b417000900807c1b012d308010080cc59001ad080e45a73380182,
  0x8003b900b77880ea02d81c039001a1e4003608001fd00a4b8809208003e504872480300d0ef400fa08008710676e080060e99dc010a0f8c00001c0800e95009c4880b6392d94000a18f588009e0838fcb0003f480700800151274ee4804e02ef5000aa08c812300007c80480800acf51feb4802286cc8800540800029080010d057241011ca977f800e40801115352640802807afd0005c195968001607736400c8082a79d0003ec802801a76c01464bb4a0005809ef1000cc3c1698008c06a3c00124080015d0343388122081956b000be481b413df94013a1a07f800407896a8000c08cdc000120808a6d0001bc80320284c800cc01d4e0002a2277ec009408033eb033b4c803e169268019808008a57407c8800a272334007808514e500009c801473961c004e080161b06d010802a080025908002e7022b950010,
  0x184338004478dbb003ba08012b3039c9481000800c2f3780fc80140f92a400160292f800300800cfb011418803c144510013e0805413003894801e1ed51800060803cb5000ef4803c0803215000ccc8006080007108001611b0cd9004a081b9d700014c80100801da7012a5c80121a259000180800e57005ac080320800301a7a1f4802e080006d020e8080ae080143b003bf480780800fd90ebb84802a080611b02766080fe046bdc00520801ec7008ac0801e080005902ad8c801284f720004203eab40014080141b009ea4806c038efc01e604699000062d84dc003aa50f3000086c3e0000220db17400508ba35c01b60800b2d006fb0800c084b5dd0001a88012cdce5c001c036f24003c0800035080004f4720d5001843c40400a408005155d492481080f3ed401386fa26400ee081ff0003e08001b1129734800408014cb025eb4803c08000df0a518c807e,
  0x23198003a7117a4007208000470c98d0804a8eec64001608003c7005eb0801203c89400720801669009228803808000c52f5028809603377c01963cc3c003ec38feb80214080009d034bc080540803b5301cb1880780800bf50030d8800e080fc610001ac8018081a8090006ac8028080069d0074348012c2da0800020809e510005e4800a1501500062081e2bd00008c802a8601e80088080c3ad0001388014080374901e80080de6d9624012a080310905d090805c308a6800040801d3f03303080120c066c00620801bc50da9f880a208017270ec41c852e080058f01878881bc01ad70005a0fbf9c003a0209b80014080606500c9e0801c080267b002088802a0806341001734803e1690e8006a08000b505ff948018080327b00108c8024080850d00027c80020802e0104107880160806521002f64802002de54001012a0d4004ed172a0000608006790ab714804e,
  0x7a1cc000608107950000f08012080011905e224800630fea0002c0801777005128804c080045d011c7080e608016f7000ddc80061d6ac8002ab4ce0c003a0826f87000a50802001b47000821917b4001401ebfc00764ed51802160aa124013e157590003c080575f00bda8838a481c44000e0800d85101a6880305b4d980064512ac0000e109d2400640805b2b00062481643497d4001608005cb3cf5e880080800623002cd880660800503006904805a19da68009c848b6000904f1e00007e08023f90efcbc834208016e5019d80801c041208002c42b4700010080032b14bd1080500800481007f3080180800ec300df00801c080c6550002e88066034d1c0042067728003c10ef0000b6082874002e08003df07153880060828bb900020480120b0e980038080637d0018c880d2081593b00069480421145b000e4,
  0x5cf4c400240801381000f4c80280e6a24007408006a303ef24807e0803631065a4081540800419177258801408013910077b081da022bf40360309f0400b8080102100687c801457337400d808953b9000074809a08168c5000180803c08039230621188002080c3710041ec80040800137015e34800e1439e000346dcf3800184478b8002c08021d7097c90803a34ef54013e08000bf03b400800e08000b3080026b0185cd0010081997b001164805a3f5af000a40694480078067df8003a080119b024054801201ee400018085eefb000030805a0a3b0c00780807ea700213c80a808018130075e4801206a878002c0a11a0001606b0c4021208000e953e19080180818e210005208310046200003c0800b6f01c00881680802f4d0006788026080ebb700088480580800d812a507c80b00acf4c015008002570996ec801c0801bd1007efc806808002cf0800581008735001c13afc40090,
  0xad83800325b149400a608196ed002208836e0805f47003a4c80820809ac7000af880241ed1a0005c181028000c0802b3f068f30801008002f9016b3080f60856b1500005480680d090c00666d54e8000a08000e3029ff480125094f0002a080052f00684c807a0803215000a8880065f818c001e0816dbd0000e08054080024b00c4a8801008001b70095e880f009bd7800aa01d824006a0873e7f0001508134043c5801a20800b3f01e1a484bc23bddc005a0882a9900010880e6083a8e900007c800608173830010608024032ab8007c442ce000240801efd03dd58807e05a83400125d35e8002002c1c8005a08138010006a4803a02e7d0004801f2c0000e74ecc4007e080028314a1b8805e0baf0c005006624400360800a13aa8fa0800c080122b087a2881387e8cf8003c93412000480c41b0007e08188a500017c800c,
  0x8011fb0ad744805832c55c00020812f310004b8802e0238d4003c5561940014118154006c08009f72a03a4803c0801c8b0d4924806a0800067080015d048d09009008002f556bed88020080298f015e7880520ecf64001206f1800090036360007808007097e54308092066134006608037d502b88080340f69480128080078d02f1e8808e0800551043884835a08000fb02cad881568aec0403ea0800f47003768801a1e84bc0012080062305a160800a080011b08001eb065b75001a080144d03d4388054080a65d004e50800614929c003614d6b800340801aab004830800e080031d08005ad00dfe500063d1a08004eaeb8240096097ba210000208010080016f08004cf01d64100680337f000705613f0002c08018b900143880040802113002310801e08000e501a04c802c81b6240060080214100103482fa4750b801ba01ad0c0014168454002855275c001ac759b80028,
  0x80049d04538080521bed3c0002080a6f10084388060080402500813880ea080949700068c80300a4b84004e080052f003688808e1847ac001e080004f0d9290807808007cf008a008122052a54007e08024c5000bc084922b4f7400840801f0f14c6d4800c08084ef000944806018253c003c166b94003408002e70266c480544375bc0060080a9d900120c8012080035b06de90806e0803cdd02ee4c8034384dd4003c0812143000474802a080078b01adc08020038300006c159428002e18078c00360800e7d0151e080240297d8000e080149f006c74801012587400180783b40006080069d969de0801e08c4fc00ae080018d0295c8804e0804e190070bc803608060df000600809c0800115038b088104081082f00424082980801d870099f08092038a7c00188651ec00280c45b40054080064d5eb264800c6842dc013e0800ffb001830800e0800e595066a4800c,
  0x4c81ac000608009eb02407080360866b450000ec80060801115000ec8804c0807633001c2080084c6610001608037f10437c4808a0858643000030822a041e84017201dec80258080071f018bb880de080170f000d4480da10f8f800240805d47018f70807203b0b400ba14e83800ea080384b0409cc80162b51c8003c08000a308001cf01eae10036c4f71c004808002a502c31c802c0803c6506b18c803cce1884000a08019810d4e80801a6321bc001e0782300052794acc004201cc38000e5f7eb4000a03c0d8002a0800c0b0210548032080020b08f800824a080009505904c80aa0801cb709b8488304080224b001890800216db2400360820cc50003a08034170d18001e080f53500155480c00800af1002a9c80060800cf7084bd0809601b09c003c61050c000c080058f702bdc809e022978006a080c2cf0035c48008066a64006a080011908001f30212410020,
  0x8c746f000020808410000971cd9088100080001718a308809e0c536dd000004807c3dcfbc000803b6b4003a520fe0001a100dbc00d81bc0c400401f731c0182081649300020880940810b830052b080140800101087c2880a27344d4003a080210d052e3080202f9db0000458db68002603284c001c07560c005a08000bf080018d01bf31002c0eac98008a080eb3f000344808208118210011408114a756380164067c90010c08000f108002b3046699004e0812b570001a48210080e6bd00045c82360800c4100403080464ac66401580800b3f38837c807e080348b009ff880120bc60c008a08037f303bf60805a0808eff0041b480464f09200018080b4b500abf080440800f4d0358a8804c08026c3000b7081140af6c800620800bdd07aee4803a080020b8c7d5080020800c61005f74804ca9995c016208002bd08003b3010a71000208001c903626c809a03a968004208008e918921c802c,
  0x45d548005c080045d030040802267aacc010e0802777003ae080ba07cdf40038080a72900aa1480640807e3500099c804808126d7000d2c830c0802ea30546e483ae080157d01143080420802c77000834801805442c000608012cd015270804404c4d800c0041668005a0b485c00120801c27004e10807c08043a50214c880320800d550498dc803c096c2c000c0801b47008f2c80e408264a900019c804208014bd00f068802a080017b0f23b48018d3fbac006c56215c003412ad4c004e075a980026080a58b007904817e08000c11e6ab080bc055028000a0801a8700378c82d20800097080010d03c0810024080006b080049d03b609000c0b55e0004e039e6c0066080044f00a8e8805802ff28002c080142102b790800c4fa4280028202ab800120802a730017c48024080c65900060c81ee158c0000102aa32000e049f6a001a208000c70670d480360420f00008,
  0x802d1d05f190803209784c000ad83678002a04a00400245b93ec0054080650b0061d4804e3d1d7805c0080015d0158f8825009cd6801160800cb903e71480280802e1900246c806e7ce9a0000c08031b1014f48809408011150625e080022755fc000a0800a7f0ecad8805408021850115208002081515100053c8034080481d00767480260b547800640803ea1003de0803206e5b4000a08004250267788026106bf400160233700050087521b000050802a02d1b4001c0802f27002ae4809ea6afd800226d98b4001e080115f02c568810e0820af100009c86d4080155f006d4c81ec0826887000ca4805208011a1000cd880240808a770003c0805a84d08c00807b476c003408009fd4b06cc800e08069bb009878803a04da0c000c08003350100ec8026080361100bff0801e080006109d46c801608024cd00bcb880320802f0900679480220800755008d60803ed5c0140016,
  0x622494013808017950017dc80b40c4cec035c4dfdec00640801c270136a4808001a92400060800b8d00526080040801b3b022d88808008000d302e0b8807002a2b80002080b9cb004ff4804c084d07d00003c808a080017b080025900db190018082ad2b000b28800206227c008a1118c000060804e4f00b4f480a20801a6b176bf0800ab21b8c0054406f5c00260788d8005a08001c10800925008345027666e46805100823dcb000218802a080035f00b66c802808118ed0006cc805403fbf400260b96b00012163c1c00960800a99b368c080460bc28c001e0206e8000c080061f1411208050124b40002408001b108001cf0e2119000c080008b080010d0a92e10028094e3000140801253244e38803004ec980022067cbc0042080013901b3c0800202de24006c03d94c00fa62f5b00002080ac4f0001548072062ab8001008082b5011148800e380e4c002e,
  0x1e07c003a4cf78800800800e21001c4880a80805fc5006f288024031e80005a080031d015d6c80f4080458f002154805a081c43b001710803c6617e8012e080ec7b00071c808a08029d70015e880100823b150000a880ba0227f400507d35fc001c0800c5f0a3194801e089f23f00006080244934e8000e0803a63001ea4809a0800a49016ba8803e079fac0736100002b1f87e0803e0800e2f00d924802e0800c91008a1880424c6584000e0800fa71c2f988018171098003c7d7700001c080018d0800623011b9900120201cc001e080c881000138801a08000b3030c3480b2080183507aaf0801a0c1004007e146b60002217b734000608002cf120270805408046a9005fe8806e505c3c00ba08007db0030f880060de38c000a8a4e180044082a4f10006b0821c532df80100082f647000198805008008cb00adc8802233dfbc001808000c1070c5c809208001c120a5c0805e,
  0x80468b0242b8814a080ca0900930c82d8805ed4000c081a543001024800608311b3000050812a08022e1000a2c8038,
]

theorem S0 : RSFrame.seg 52999860000000 52999860997600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000014510000404414014510004504000010510500514404114100100014414110410104500414104500100514404014110500404410104400504510414014110004414004100500504410414114010404114414110410500504010114514504114054155555445555045155505105155505155551545540454145515545155455155145455551545155514105505454555541555514555554555555554555145455555555155555555545545551155555115555145555505545555105555555545515555555545145550555555555555555555155155555555555555555545555545555515555555555555555555555155555515555515555555555555555555555555555555155555555555555145155555555514555555545555515555555555555555545555555155555555555555155555555555555555555555554555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999859991808 0x0 D0 7651 = true := by decide +kernel

theorem F : RSFrame.finOK 52999860000000 52999861000000 52999860997600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000014510000404414014510004504000010510500514404114100100014414110410104500414104500100514404014110500404410104400504510414014110004414004100500504410414114010404114414110410500504010114514504114054155555445555045155505105155505155551545540454145515545155455155145455551545155514105505454555541555514555554555555554555145455555555155555555545545551155555115555145555505545555105555555545515555555545145550555555555555555555155155555555555555555545555545555515555555555555555555555155555515555515555555555555555555555555555555155555555555555145155555555514555555545555515555555555555555545555555155555555555555155555555555555555555555554555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999860 * 1000000 ≤ n → n < 52999861 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999860000000 52999859991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999860 <= b) (hhi : b < 52999861) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999860 52999861 RSData.cov b hb hlo hhi
