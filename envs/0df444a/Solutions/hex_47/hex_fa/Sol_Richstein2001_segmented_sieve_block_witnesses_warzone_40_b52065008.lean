-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065008
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:08.108081+00:00
-- url     : https://prove2.me/submissions/feadb78b-28a0-4878-a3a3-4c74e22dd9c3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065008. Every even n in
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
  0x1a6e9800063620f400264f4f00000c02c3a800300803749000f388022080e507002214802a0a8b70000608d228900003c804870f734000c07758c007e0803745014640802a1a2cbc001e414750003016977000120800cf10f5634801e0816f6100039080060800ac1087aec81261be6e800740803a6700bad08186928a2c034206322000d601f6a4036c080035b01b7bc80060284d00042386544001808169870000cc80080800239080031d01a8e500060439c0005408011a7007808802a080064703971c800a0800c6143a790805a080a52900086480a42296e4000c0803d1903ea9480288558f401020800c91050fb880501a5c88001008003df006ee8806008b827d0000788014080114744aca0805274ec14014608007cdced250802a08fe1bb0000148028517494003e08fd700012080060d1efa3c80225be5580042b04ce41636,
  0x8b4464003a0800611296fd08054080036d00d968806815783800f0196e38002a14d37c00041ffca4000608015430159f0802608c70e500002c804c080635f00426c80060800edb0765c080482be270005a080226700bbec8066265d10078608003f50a6a7c802608006f7059d3880040802e030024f0806208006fd08d70c801e08000590403d080ae0bdbf77000004803608057a9005428801ec857fc0016086fb270001e0800806a2b000160800f0d112b3c80500a92a400160800cbb00289880026de88c001c08023d503117c80085aeca4000a08000c10800397018ee9001e080fd19000a8c8068081c0c9001dbc80c408028bd05139c802a9855900098080b105001e2081080c5ff00124798df800840800239047ac08044734df8023a03d9b400662bb32802587ae70802dc080061f0198b0805e08003a90055a4800608002570258488036084e401000204803e13af600004,
  0x80006122ecf0800834be200006a85e24011e080008908000fb020d79006808009fd0c56d8803ab2cc8c0012af72b000e02d7810001008bbf005b208000e57b774c81e6541920005a0801db700ffcc80260238600010080017b95a00080540878e4d0000a880e608210eb0008cc802a0ef55800580809e230002b880380c5248003c080015d08001d305d9210018035bf000d80801c731aee4080421db394001e08044530007008006081bb4002208003fd01d6d080246798780020082cd190006388012080319900071c80340837b6700009c807a0801549005a688018080b9a1000598800c321fe000520807baf000c3c818c080035900edcc800e08484c9000478862a112ccc00360635f8000609437c00122be038002e062dfc003212695800424a05c4005408006fb002434806c134a14003403d92c000808062d5000efc8012081ca690003e8802a,
  0x3e17c401420800bb702a8b8856c0686e0008a134f0c0004c4530c00120ba0600002033d04002808005e7012c9c80140608d4001e08325db0000e8803a080059900e3048030080094912b57480320808ddf00019080180b6a400010080041925026080863252dc0010124224001e0800a810ea58880360800427003abc802c0f03740054474734002837db5c00b603f2300100080055d2195d0803e08bc08100004c803008000d30727f4807011106c0146080074567539886a60800ae500f12c8018080022d016c2c8014080fe9300014c80040810f690015e48092b92d08003a08016550bee8480b408012970062048080080235100687480040973d7d00000c8014080cbdd0005bc80f4080052f0039cc80363d87f800562171ec003608525d9000380801c0802291058cc8806e080050956822c8028984aa4002c4a32dc00049641f4000c0cdcbc005a,
  0xa170c002a0803a79036ff08024c3bcb800200800649087ed8801608069c100036c803008002f901244480120801f9d002d1880680824c59000068804e03e65c004608054df0003c0800e04771c00d012917400d4080085300d58c800a400c0804be096c53100002c805a26f1b8004608015c500eb2c80360800d01020820802608000df08c5dc80400800d790203f480542dd2e4000c0800fb5001dc4802608004816cdc188034080066503d4a080720f060c00a8b6886c00780a86fc00a2080260b0026b8806c080bd35002fa0801e043e2400320803a6300ec80802e0dfbb40006081c3af0004c88008636f3800580801f9702fc88802012f4d8001c080015d0d4ee0808013b560004643f074000c08001391f59b48030083737900006c80540803e29001f7480200807d75004d54801c08007b500246c803c215a6c003008023530e0f4c8032080141b00b18082620804a8f00639c8020,
  0x80b07d00afb48016064350001e08000f15fed34801e0800d8700583880ec0800f7f02fcc0802e08040f7000e04801a080170f0f0730801c01e4c800b40743d0001808000b302dde080bc08000ef0800119159119046c08085630003f0830e47f7ec0004080137b036f84800c080092b26721c803e08642250000b8805846039800a4080b65900026080a0080006d079f2080e6021094004c08017e1002e2c805c08027d10041ec809c08001b108002a10382cd000408098dd00b21480380803f3d0062b48016080392500acf880080800133055c88800c08061130075808040080040908005ab00ba01003608003f50056ac801a080019900fb20801c67cae800ce08008f9a6521480dc2bddcc00140264ec00707b609c015e083babb00005080b8acb4e003740803c85000b48807c080041b005940801a3b0e04002a142e6800480864d0f00003880a8080085906ecf88372080e4f500182c80100800bc30029dc802a082211b000f00800c0805a77000f188012,
  0x80015b352cd080c608016bd00216480340800e6b001464800e08007cf002e00803a080076d009c8480140bb5c4001608366d30000a88014475990008a06990401743d7cbc02a408012d103e97c80ea08004a940f098801e0800529211884808a2cc088001408028130104808042080023b007b448006c9daf001620805b1f0002b4802208017d5004ea880d40812afd0028c0807e0800869003c6480960800025224db8c0ae1f9fcc00049217d4002aa95060008608006550025fc803a0e74e0009e0804d9b00247c80643b480400200808d0100028c80660994b0900001080760803833000a7480e608052930036988102080166d002d8c846008000bf015aa4803c0f69b4006805c6240058183264002016103c008a3e75a8003a0802275040b3c80a4080a2f700403c803c08018c704c094800a03ef4000aa05e83400240362a400220973e0004e08244bd000eac8044,
  0xd359bc008808004c100314480c6299100006608623f3000024801a40000027212dac02873dd9000021197f4004c1c0f8c000ec9f668006a0258cc000208104cb0051e0800c0802755021ba88028036528001408013df0619f0808a153844000c080065b03bee4804208001070adae080a0b3b7a002d283ab6c002240f788001808295c1000d388086086b54001208003473f47d8816804b4d8000a1927ec00c203185002f81557000230ae44200040054a20000c0801d890b7a988048080021d8083f880140805b790164308010085b519000270812208007790541ac801607cec0004a080005902d704803c176c5c00a008009051125e480260481a8000605d11c00160800a67001770806201d53401c60823cb9000ae08080080002f051c208058163350000c1a1918003c08003354243208012081215d0006248296,
  0x828693000a0080220307a40060080562f032ab480020800a99001e08808a081ab4b00017c8018080952d00574c806c06c4f4010e07c540015c080f35900534881f61ad504039e0826a23000c2080e825e630008608c87af000034800a1febd000120978bdd00000c803e09854e5000010803c622058003c26f3200012246c44003a080123710a388808c145190008a7d5ccc00be08000b317d2a0805a082e3b100033c803c29f7240006080042d0084d8803c080161b000f30800808d07dd0000208034c9ec28005a080028301a58c80440ffe14004e08001191a59a08076080473500504c830208010af0130308088080e07100612085280812b7b0023d0800808000b304864080102af96000de0acf44001405db9c000a08003c732df4880985444c80012085139b0001048012080008908002a501be310042042604001c0800313133a64804e2f7fd8008c0800137037b408012,
  0x8001670156e4803c085d6590000b4807807eb94003e080119b01e5088030d6b988012a08033f1000f6c801e0196f8000c3ba060003c0803a670336a8804ea995b4001e2e773000660927aab00003c800208000971a6fc0823808067bd005550801e08002ab1cfee4808a5b8180052407b4e8009a0800a31127a94800201cc00005438118800040800c6d004710800c721c08001401ecd0013058617000062635a400141e5d34002a0b26b80030081d2850004888016c8badc01400800337819904800a776718007408001cd009b2080d208007cd18125c8192739e9800be04266c0062080e6cb00014880160800c9d0ec5a483360800f4f0ad2808264165768001808003a11697b880980800ffd0014c88036080f0d90002d480780803a0300203c800a080a3e50002e8800e09265c002802298c002a17d3d80002080214f014cfc8012,
  0x6b748001e247434000608002c541cb8080328ecafc00480806a87000244800a0800c890ec47885ca04d4e4002008000e9019b9480120c65800010080026508003b9006de100e0080139f004960804e080013301d90c8058080038f03fd14801484c9140006025be0002442a5b8000a442adc00c008006bb0286ec801e3935b800445f8e80003408010b11d3088801e08002dd080051700525d007e08007f70518a0805602e4ec004008001070982a48020086bb0d00008c81da0800359c8ef4084ec01df1801c80805c8700d408803601e5cc001c021054001a2115800018025790001c019848004e08000a72b053c8024080e3690010148018080f35f001b2480420800259607f80800608095210074048020089543d0000f48096080410904d4f8801e21976400fa081f891000b58801e0800161a23e6480120802cdb001428800c08040450071a080025155dc00300211e40058,
  0x801b4f0ac2c0803c08020ef00a12880f20802a13000a4c805e080856d00040880f20800ae506f34c8012080003d060da0802e080cedd000114806c08038d5020424800203bf7800a6080004908000e958e1d5002c098eac005408005d107189480103c1efc00780e59740072081087d004cc88092082beeb00046c800a080052f0046b08204080030140828880189e05c805b808014990897a8809808011e737f208808e18f954007a08016eb000a488012080170f008e04805a09de3d3000010802a05c85400103a5804000c0800cb500f5f4801e08f5693000018801401d440000c1e81c8007cb4f210001408005f309a868800c08001bb2340108018033bc0004208007f700535c800a08000a3023b68801205658c02184264fc005a08025b105b76080229a1cac01ce08008efbacfc08008049e10005e09471c001a0803c530667c0800467e5b800440225b00018080ed41000400801c,
  0x80118d004a40809208006d910f4ec805e0802f4501416080380802287001070800c0803b59028118800a08230990001a4801204d2e0000c08015290cbb3880502b3ce8001e7882dc000c3b5da40012b10530007c08033b901d6888056080325d04c8c48036080011903e66080120806ca90014cc8006080061f0081708018080028d6a5c80800644863c0010080828500564c8050abda54005a080051b01370080a650df0c000e0812365000b988022130d04000608001013a28b8805a9a1c4c0072080153d01fc50802a08017bf00cc9c805c080ff85000bb4803c0cbf2c014a0803b2d00a178804e082264300026c81f2121e280456080136900121c8084053e1c001812eedc006a0800025102660802a081759100063c80a808245830001a4803601e930001e0d04c40006b438b80018080343701f9688078080006b3b71688168080fb17004ab880260494b4002808181510006e4801e,
  0x80002f080008b2c5b79000c043950005cb94898007e19c18400f07e1774005430c2240060047374013e1f7518004008007790e3598800c3965a000549711a801b00838209000078803203bd44004e9d15a8001001bd98009008b632f000018805a08004492e30d4812601a8f80038080cc890001e880180800dbd0b1de881ba08009f7011c7c809226e76001080804ce100059080b208183a9001d3481880800683080070900326d01aa0800d1f4691c88030748a480004d586a0002604054c004e08048b9000c688034945cf0015208025190be144800a08000df0488e8800608e639b00006c8086098240000a08052c30125c4803c0bd594000208000c70374b080041353d800060813a99001fa481567be3700078048180010a02e33c003c6d52b4002408066e30080a480b21fad180114028fe0000e64ac8c0622,
  0x802fa500063080780800067080006b159ae100baabce940032080051b00935880300810c8100276880a66dae8c0132083b9f900034880e409873001820800985006ca480f6080007108000ad02cec1028212277c0042ba657800460800dbd00135c8038077ad4002e01d6a000a208009c7004f8c80240839e650002dc800c0800dfd0419c4800e08001b1080026b0189e100280800dff01143080b008003a9004d30807008058c10012908318080013d0f6ba080ce2f03140022080062300fd8080180800a3901d850801a08011830192d4803c0800b1b00f61c81180801ca51ca844801e08002cf0c0e888078176c28002c080161901cfd08042080010f05e70c806a0800bf500ccd8806808003e5c511188004080025168b5c0800c08178d50009d88014080071300cf80800a10caac009e34b29001120801d4b0aa31c824c6a6ddc00801610b4001608a9ff900007880620811f8d00025c809c080170913016c803008000ef012ae481ba2ca25800d8,
  0x80017f0301c480a20800527002db883460801115096c6c82b20802273000bb8800e080550d0015ec8054084d351000034800a0927300054a131d8002a4c2b1c004a323fe000c4080665b001b78804a05bdbc002e080007104e468800e02cd8c004008058d3001efc800210a4080024a9f9c0004808097510001f080160821a4b0001bc803c1f55ac00148adb5c0082087a851000060807201ce9c00566b791001000800049080015b036331004e082f47100033c80d408056d5019dfc8018080663100121480cc080046900a27483f60804229006b7881fe51374c00642e1b2c0014088b8c00100809e470019d480660801c33003c0080fc0cec880044080033d026480800408009ad003078805627239c005e0800043120150801231d0f4003e1708f00060080296f000b908040030ab0001e080c895002a3c808a0800d21017d60802a37bf84001808057af0005948006,
  0x80fc6100013080220409bc004e719850003208002690706ac803cb5bbd4001e0801fbb0069c880460802441097d4c800e5d40f000120822b2b000094800608002390800329018261002e08112210007d4800603d428002c052160003c0851f4d0000f880a0081755d000cd8802c06fcd00006083266f0000d4801e080023b008c988042080024113f4fc8018235a84007e080021d0fd13880be080094300288c824222532801740800a850045108018081b3a10001c080360804969020aa4800c0803a2b000e24807608000e308004cf03e9d1002c936e68001c0800199095c40827e0712c4027c045e3c00462f0040009608935e70000fc801408003cb143a44800a55555800240771f0002a08027b900d74c80021683c8003007388800467df7840048080606b0188dc801808018491ba80c80362ce1a000d228157401d43a4c4c0018080008302f0c4802608008bd015b38804e,
  0x833b450002ac80060828b7d0003308008081912d0002e080ac080f2bd000138801a08005a7114d24800401a3340018080279d087d2c80680d48ac006aa2d06800200800445023b18805a08000a704d33c801c03a7ac00720801a800480800b3f0126a880300800f5b1cb37880960805c0f00777c80ce0810c4f0001f0833008556d90000d0801e07dad40046080041900b448801e200c0400082405bc00480895215000044800415d7c400240e8554001a080074502c308801c08024c500d7d0802abaf054000c08248d50003548008080444b000974805208006790d88d080260800557022a9c80660802ea50007d8800c2a0b6000100800115011d00800c0212e8000643e4ec00ea0808acd00df38801208640e700003c8012080089b0e3040805408003711950188066080078d42986481a008023b101192c837c0800c77002cac82b21013d0007e080582d0109ec80840618b4000c11625c0092,
  0x1e57000420802e0700252c80720800bc32a61c8800270c48400580be6ec005c4ae0840028447654000208004eb6b0d388088caa4d80054086277f000030813e0806817000fb48084083dfff0000cc80c65b4280000eca8724003c42475400880800b9b3d566c8438048ef402660801aa708b66081fc081ab2d00169880500802a6d001378803408006d3003060800e0800ce50011ec80060858dff000068803c0800eed0044008036080442301c7e4801808006b900365c80344246ec000802bd9c00280803bb700162c803208014590e0a0880240806371017030805a08047710101fc800a0d864800ae20efec009c31701c01a05c2e74009c080008b02c9fc801c08000a708009ef0176950066080044314110880020802c69002c54802a08ccc006182393b0002408027530110088022097f681000024806808099af00d9ac80467ea1e8003603a38c003808005151956ec8028,
  0x395ac001e0800047080004903fe7100201800005d83790c08e0801d9900e43c818c0f5a54049e080006708000950c4c21004808008ef78231082580800125080027700f8a1004408106eb001298801e080a4ed0008d480042a4cbc001a080024b00c260804810000291349f080340d2d0800a819b9180002036dcc003a0808927013fe0806208000e508001d301df750016069bd000026b9aec007c08012af0221ac801a0801a2100100080060803c85044ad4801c767b5c004808009a90dfc14800839cd3c008208008bfc781c881040ff6500022649b6c006c0800cf1296b5c80e0080045500476c80b866b9c4003208002cf01d4e0808408092b90049e88004049230002408003e511d43883c820694801b00802b4f0014c881561a0924013e080096b0324108066085c5510002cc802a0805e750157108060072470003499c7c80006438e94000634e2d000361ec90c00186e25840042,
  0x14f13c001e0c7a2801220812dbb00011c80766b2308004415e210034208016cf0f523481a4a6f94c00e47e1634001e08018b90017c08046081435d000744801e7ee89800080808e010009f88072080033d04d08c801031f974002a0800f310024908036080230305964c800e0759e8000a8171340096057c18003608002651d2bfc800c05fe44000e081106b003628801608000e93c0fb4805a082e19b000078806e053a3400b808001f700c38480180802b6f00072c8066080353b057a8080c60800823039a74808c19bd6c00e803690c036682f140029c08001c900a5388150080328d0547d8801807b14800061eac54004c1a29bc001875519c001a0800655add3108072081c8d900047c801e01fff00040023df0001801eba00020080052f00a2e0805a0800b9906c1cc800a080393d000768803609657e500000c80b60801b6b084f80803a,
  0x803ec501c11082be0800b2d0ffbac8024112fa400ea6f3918015208015bb01115c805e0dfe7800120800233028d948008080029300aab480640808b57002904802a0a81f8007ab78ad40012080024b00a330801e032d64008821ce9400c20fc7a0000608003130094cc8048080122902425c805a08004939a7d10803a0800283005c6480a2228eb80068021628007608010c1001e0c802608015cd06667081a408001c10b9bb88054080acd9001420859211eb6c003008010250010ec80026b0fa80102b1de8c00240504bc00123ab39800c643682c003a080003d0800119342a0900486dcab80008629a68001608039290003fc801e081607f0001e0800c110688001440e0e0004c1101a8007e0841c950002dc80cc2dc09c001e080007f1200a8807208000530db4a4801408230cf0000bc82d00ce9240012020ff80034179f40001e,
  0x1a5e8001008011a701741880060800337074bbc801876746c00320803c35001e88800a4119e400320819d59001340809c08bb280012080118301a974800c295f7c00221a42b80012080ff8f0002f4804808ea0e5000024803808004453b5024800413014c0062929cc8007e08009e301828c803c13e2fc002e080a793003678801808013450195d8804a01b91c00fa0800be960a110806601b474023a08517c900003082040800047073398821008052eb0004f880b6080097712b2f48028288cb40026080051b276ee08048072970002a1b14cc000c0802291001ef48004231e94007e0490e000800c6fa0002a081d74100087480180cc94c0054080017bba7bdc801e28cb280010206ad800a266399c0062080219505ecd080a628ee4c013406196c0006080036d0541d0800a08001a508002f5055ddd003c025df4016408005d503c7648196,
  0x8004d5003c90811c6e576800303406480046080159b00236480ae080067f00d05081200805a13010170805a0800b892ee804825806792c002404fee4006e080214100afd8803c0be9f000420803ffd00103c8072080606b000e188190080da15000228817408032a70005a080180244b0006e08312bb000284800612ad18001c08002cf004e90802008018c7000eb0801808004811400e0804c082dfad000078801408050c9002620805208011fb009294807408008412768b480060243f805aa080a06100ba84809e4476c800300320c800362b4644002e224250000808007eb0288808090bb35e0001c08003137adbb88104737c60002a080075759edfc801009627c000e080141b069670801c02de8800840802b31003e70804e787cec00ae10447800500805c290023a8802e02592c0032091118012408025b105f850801e08279a100015c83fc0800eb90052a48542,
  0x874a3802da0591b40084080040f003c54806c07793400441f4b9c00b47967440006080042708009050045b9001c10001c105133080260800a13020fbc80281c875c00020802fdd0313f0804802570000040800097032ce8803e1a89ac001608004b100b25081b008047ed003c3084040840fed000058802a97e2cc002e08000dfaf88b88036a8542400e4081acef00015c83140806ee90028dc801608009855f6af0806005c6d0000e032d1c000c71710c004e07af20004230ed4c006608003d1011cb080160800175080063d016735007e08cf103000018800c0803d19035f70801e08204bf000ce4804402453c00700a1ff4003c08006ad10217480300816cc100020480c20800c0b004b7081c808000b5013c0080ba08162a900043c805e4e81f00126080215b00188480b60a18a800b40800167052f70801007521001d608006d300503c806c49f66400523b47c8006c,
  0x266dc013e08005cb6a275080f8080150504cdc080100892e0027e0863f770000a4803c080041b03a9dc80120800ffb001298803a0800a21009384811a08008db019e60802a08006f10ef5a4832001bdf4000a85df28003802def800360b00bc00460802d71006a508012080189b00102c802c045c4400540803c89004ba4802802643c006e081e461000100806a45eb5c005608001a5257d80801608b71c022e080201d0140288008100006d22e3e880e2d70dcc001a9a1f50000c082ddaf000698801e6cb2e400a20801ca50050f8800609c078f0000148030080025903af3c808e0800b294daf30803612261c009c0804807002cc4805c032a9400820806b59001290812e0800fb31c139c8148083fa690001d4820003644c00040800be909e6f48056485e10000602fa94009a0800ce502e9b080720805f47002fc4816e029190002c23beb8006608032cb005ec4805a,
  0x1ae80040e0801543107c64802002a28c0006022418002208001af52c83c806e196328004e08296c300006480300800d3f2e6f0c807c047d6c0006080067f04d988807e0803ff100243c804a0c27f8002a01ff04001802e54c0042c37b20008208d0cc002a0801b25000858803e0bd2155000004807e408cb000a01d3c10018e0804eb3002f1480480826ef100044c81c60800101062d4880b00882b17000028820a0800da30011ec82c8080380b0099e4800608001fd0125e8802a0802e970008648038080029308006ad009d3d00604e61ac009c0803cbf000e24802a08019b100771880280818eab0011288096072b340026080c27b000910805e08064ab004bfc802608001af0aab288016080576d00da648012581028000211c404002419a474001604a16000d208072f5001ecc8024b6f07c005434a8d4017a08001df080042700cfa90048080073701852880140806c7d0007a080fa,
  0x1e180000880f390005408001390a94c8805a03437c003605bbc802760f7054037ea8bd40026a31810c00cc08038b703adfc80f005d77c000a38f3a000140800185014518807c0d4f40002a576534004808035bd000e94805c04227400400a7e12b00000c800e3eab78001c0801a87121470800201f89400280800af39d278c800656ab70002a082a8b300012c804e0801f4909af808098080006d0210708118080017b0394e081a601f9ac0078089b48b0000448382080115f3cc120801808031b100e0d0813e08005cb02bc2c8026b13de80004549f60020430000034d9298800e4157240078039a04001c129f9c001abf0660001e12c6340004080010d530db4800215ba38003a08003e57d5bb480b00805e1301dbe48042080060d10e1c0807208008e1497f44802ea83d800054312ee802a808191dd0001588004,
  0x216b9404740813f25000dec807e066b5800060808885003b4c806e05bbd0006607f46c002408183a10001b4805a14d0380006080280d0199e48012080027708bf5880060f906401d80e4354000e080017f0bd500801e6a5f74009a023430001a151e5c002485cc1c000408011d104647c803004803c002408000b502f25c803e080074f002a58806658a7bc006608062170133908004080011502653880960c03840140531aac003c4ad5d400240800035080019140d72d0024062df4000a75eb800002042844001c031434007a06c53001f208021fb0c8f3c81a40800a57004bdc807608007130038e8811008001070120e8844208000430e0c7c80180806d730008648024415794003657759000300800359903f9080920800d1300126480100829de3000c3c800e080283f000e50800a08009a9027264801a01bf38006a0f0474002a,
  0x203340098463b6400183c5ffc002a0807edf000398801e0809f6d00017c801264fdc8001e08004e11566a48006cfb42000dc080b76d006f78805001f80800a614c1fc0066080affd0030f08080022e700246d038ac000a02aa500024039888002c0802ec1002b90800603129400220845fbb0004e080440800dff00156881080801bf70254f880760807d6300bb8c83da08001f701eab880f4080062f201900806008007d302964080660801d710007bc803008955c003c02553c003c57273c003c04c2240002786bf80052040e6c013e0804b31000438818008332ad00085880860828f1f00011c80be08003370db3008038084362b0000708006080040f013aec80360807187006908801c080022d0ac86080380851da90002f0800c081fd690002a88028d5b44800960199740050364a0c00180800455107b64807820453c0030036f640010,
  0x80202d050aa8803008089ff00b1a8806e07d0b4007608001d302f1008090019da0000608097eb0005ac805c2908c4001604b8d000120d81440054024eac01dc0803f8b000d34809608110690008c080760876c07000024807e09247f9000048808a56714400082e958c00660e4b4800343b6d00007208180ef0000fc80d81a919c034e075990005c11ff3800127c270c0030083a5470002a480160800065080008904f309002008c63b900003880600df3d8006a18bde400b0080116900445c8070080c8e30002f483f00806c550053ac80140830cf10004c4802a085a611000058804602f28c002adbc9a8001a08003f10316b4802a080026b006a708016092b8c00320362000004065da8005008077f90010a8807808242ab000f88801008a6ab7000018800e7326f4008864917c01feb173e0021c0804ed1001188819e03c0840018,
  0x8014e3004a908028080013301e480803c0bc238006e0800f0d020b0480c40800ffb0012fc80720f66c0005a021024004e080021d044fd0800c1164d8004401be5000100800a930015f08002085d53f00008c80a008001eb14ce2c8068871034009c0800f0702092c8084084f83b0000f4851006224c00ca08002570071e880de08026690019a4800608028130038a080020805eb7002684804663dcb00066080bfe30018cc80024871800024023618002a09d8f4008237f92000f6080083313079480200457cc0066064cb800640f31e0004208006f703188480ba080040f03dc38810402ff60002808008bf064890802c080006d105958801e0800acf07a1748258082f3e900032c81da08157e5000f3883723a17340024228f4400520800ce50052c880080b51f8003c061a80000c08025970006c8800a0810f3f00117c80120782d00030033e700054,
  0x80094302c990802e3c6504005008064670002bc8028b12ed4003c06e85c0048080024b017c1c801e749d60004e3e1e94006602db2800300808f9f00b0b8803c02b7a000180888300024080021d0a4cb88152586dd401b0080062f07fc4c817208203630003c08054080073700f2b88018d1a3180078294e280038080033700c518805e7a4bdc006608000490800097358681000e021064000608c2b450000288040a615c8001e08085b7000684815c08001070800161028225010a02b1f0011808000c508007e101e061007403398800a808007db2f54d880340800fad028b008006080144500918c803cd43e74000e0801d21005c20801201e07c008a080025923ba1882fad3bf5c0228080008b037cb4819e6a5d280046080952d00a20c80de96ee20000c1af9b8000c08001df08005770137710036044b2c005011888c005e08a7f80104021ce00048,
  0x8046c900d0e88022092c19900000c800602a378003e14b1740064327da400200801efd1481bc804c080026500ae9c802c0805f77003ea48096391288003009d3ff900000880345f36d0001e5a8cf4001e080c3cb0002b88024a7373001160af18c029408007510587a4828e080006b08000bf12550100a801adb0004008003293ed09080183e430000140808edb0001a8802a080044f1acbc4807c0654540038951adc001c7fff2c005a21669000180800115023400800c09325800080e10e8002808000957f44188006662b440042080468100919880361c5bdc00424a05f800600808ac70073c880843a8b4000ce0802d3b0024c480040422f40006080312d001dd08048080629b005a0080365c982c0012086e50001206c26400fc5e78d400261b7df8007608003f500638480480801c3d05d00c8002113fa8000c,
  0xcdca0001e080023900a09c805e093fd80008069848001202447c005e47b09800ce37c30400ea7901c801ce02d16c06a004bfb400680801a3f03bf5c800a0802d0701a9b8801a72833c003a08001334d5020801e08041f904731c80420806607007b60801a03dd2400668978e0001c0801ca5108768806203c05c0036080737f007c78801e080a4750003948066690130001c0800b7b0be5d880140800e590809b08046080438b002cac80120e95200012083c79f00051c80543476ac000801f34c005208012df001320804408016c310b1e8808e0800949001bcc803c092154001e045a680044080074575d000806c080283d0678f8804c080469d00f21082a811d440002e08000290808a4808c026e1c03d8047d1c01d208069490181c8802c080305b0008e0802e0808d910003fc80264251c800040656100038047b00000c,
  0x1e4a74001e94cf00001c874d28003c2ffb5000020800bb911597c805408000f10800565018f4500582f411400240800683002994805c083399500080c801c08022ed01518c80500281ec003408043cf001eb4800e0810127000d28803c081480f0000e08082042fb400060800097169d10801242bc7c0038080116324085c80baa230c800220801cf901833c80860800f071121a8800c0786e000e4461b8800827c79ac00c02f4b940030081b713000a44805a080049d0d4c408084080095f26e96880300803a6d02818880ec080152533fb0080e42016f8007808012af225248846626070c00600803cb500129c8366043230005a0922440006081b1010019508002080143b01355c800c0bef7e5000004804203287000220a3b22b00000c800e0805bd5003730802a1d84a40028080029504a754801e080003b516990800e0800f29046fe480060800a1f00e8a88034080016f06d2c080b0,
  0x80866300025880322eee74013608012b900d818842c08010930232b0806e04193c000c08016330d0b7480040951a5700000c801a08000e3b01800809011da6000063a52b4002a08004a9633c80803401e588004408011e7178eb080100801ae301917080180803eef042fc08002989abc002808000b30800151325ced002608028bd0018a0809c08000679df9d8809a10419c003e080dc9f000ae8829e080028700840c828e08005c9095ca0808c0891e2f000038802208001010e79e480320423a00028b5c830001e1496040044028b04001e0803b9f0036b0800408093ef0082f8800e08018e5002a4c80182b6e4c0046080094f024030801a0800f175d8b348066080d7b1000730800c08009230032f88030080323502bfe8803c08111ad0020808078c100700064080023b3759d880a4080032b3af88081c81accf0009a0e526c01200800e090015b481282a0cf403b207471800c801ec98007e,
  0x80acf1003964803cc63d04001208124790003e0800c13f0780100080017502848881701ddf28004008059bd0015d880060800ab5002e748020080d4270082b480b2083154f0002b8803208397af00013c80a608000f108002090289990038080748d0043a8802808000494661588050080546100aac8802a2db864004e146158003a049cd4005a080098f1fd7308032087cb7f0000348016080011502c4c0800e08017f300e67480128459800114080abf100669882760881fe500001c828e09a889d000010801c08000951502e88014974230000a0e1fb4000c08005034112f480120800281005be080b60801d7b01cde4803c4725bc000c27e4d400280812253002ba480720801c45000ab080487b11a0004ed92c24001a080033b177250800408000bf045c48802a080150b19a424807208614870000308012097f1b900000c805a08017230201a881bea7db8c0084080008b08000952c93cd01de08061cd00370881680801c2b0b1e288048,
  0x5cce44002a0800565005af0803c108d08000808008212e9c48800402a7e000121be34c0002575588001c08012fd0012c08018140c1000260801c810192c4800c1e05bc004608387370004e083662301b4004e083923b0000d88062080108500141481fc06bd6c00ce01c4e0027a30567c00ae1872f0003808037010021a080a254185c000408002bd1bc2dc80560330b8000a55530c0014c092d400180800e1d00158c801c0803325003b648002080970d003f8080101800600026080166f1086bc8052645ff000020800c3100254c808e08017ff003c908062080848b00a7d480e847d4140008b23fdc00d81ec5d4000401bd44001208019970474f0801e0801feb00e04c806e0397880220028428031208003d708005110087b5002602a8180006736f3c003c7fc42c00049e3dfc016a0801af3174b488036,
  0x804b400780800ffb0f03cc807e081aa37000b70803008002c503b9108014076ec8003c08002394482d0804c08111970020e880f0056aa8014c1ba4e000a80809caf0026b085b8080214100a5e0800c081352f001198801008293e90001688018392868000608001d31444d4800c1d058c00080811aa100427c802a02519000a26b573c005808037f102388c804e0800025399ae08054080059584dbd880180462d8002c0807ea7000c108028a5876000420800757043be4800608004630037b08018080254f03bca0804a30bcb4003a0803a2b002148808003d288005e08000f1012ccc8062038ba8000a12a9bc009012e94c003c0f4404003c291a14008008013450e6a7c806408005ad0036cc8042748e18009008001391eb538803008003cb0043f8804e08010f3056cf480380803bd10265b480fa08001c922cb78814610000659c3a4c848c216944001e0800959005ff88022,
  0x300f8007e0854c49000094801885cf7c0028181a1c0066252f60008608038410025cc801e108578030a0808acb0045b482060717c8000c0981a4d00002080160800c770089348012080c5ef000210802a0de6e400f016142400a40802c8103abdc80044641e4000826afac004e16f96001683f5770000a0800329080040f016075003e080012508002ab00dc010046b954c400c6080008302764880e00802e39002908806a0800985068f0480180b664c00c8080c7a500028480580800fd90071ac801e0800577015c488030048a680084166d40008022cdc0043c08026f5001188802408016d30a728080061135a400360802f57001008800e08003b301321c804c0b39f4000c08008a500c684800e079760003c2e1df80006080014b146fa4807608001eb5055308036022d7c0014152254002e080031d00a740802008002f52feb808004080187700172880ae,
  0x4bf6c0066082c05d000ac881a61b2e7c046608269a100033080020adee4001cca0b3c001e048f78000c18a380003e08481c300016480460802f110004c8802a0484d4004208000950db06081c4080028320b468806403975000740826f21000f588004080030102b260800c0805f6500b208800608017f300111c800c356064001a080080f5fa3d080542cd1a8003a083533500012c807a08024f70f26608070123000000e0801ff3086aac800c080c5db0001cc81a808013bb001b3c8506080062b0082f0800c8870d8001e036dfc002401f0fc005a472ee00004080008b0286388012080004f080051b036f2500260804b6d001778801e17927c00be080ed1f0008d080ba0320940024c4011c0008080b747001a0c807208342550004408060080003506458080a208001e7022ed4803a0816fa500202880ba050d3c009c35a96c026c0289c400225d1200002c,
  0x81ffff001400805808033fd0045f08078080229d00612080360975add00000c8032cca2d00024080071f002798800c048850001c080220f0c565881386beab80080080021d3c7a3880963038d40046098d30003c03b2080014037a90000459ede80030048918000c17a990001e08001a308001cd07f68d01020800bf5045150801206ae6c009c8bba7400240804417035cdc807208007b5015c78808a080033719767c8002036ef00312081e2f500062c8438080003b0623cc81fe083305f0006408004080055707c278802c08171430003e08070080151f000f0080124cbeac003c093a14001e999ac800061c2f9c007e0800dc7005460808003c9e000520812c2f0014dc8068080f2ef0006dc801e08174ef000790801c0800a3d0366a8800c0802d49016aa08078080127d06939080260824ef9000134801c0800623017e44801e0800c910a4f1080b6080031301c204801c0508d4006c,
  0x277c4008e0802d4304b510803208027ef002444809a0800665013ea8803e0801693049c6480ca0628c8002459922000360386c4007a0800ec30020c0822657fbc4002408033eb0012fc80024ac3680012176434002a0800071080010f03de71006408005d50067c880d208001b10923ac848668b48800fc56eec0006008005ad49d2808032c9eaac001808037a302533480120800f6b0881f881e0030ef8001608044f900e58c800c0714cc00180836ceb000174801404bafc004004350c0002b898c8008a0804283003454800c0806fbf0029148088080085f019e24803e08689000165ef104000812151400122a85f0007808c3200072026f8c0100080112700936c80fe6ca00004fe0830cd100010c801208002870064a0802808016a9024450802a0800fb3004a1c800608009a31ce4b0805c092608001e083c3b30002bc800c080155f03d9048012,
  0x9464bc00340809cf10077c4800e0803a4b0060e880465b605c004a080034700bb88804208008cb1a902c801e51d3d8006c0819aef00088080d89b971001ce4948b401ea0800557d4382084f4026dc8014a06355c0022284520007e08f364001a0e31d0001208003550264d4800a0801f8500b2f8801208021f5006414802c080025701edf4800a2eb1c8004e0627cc001a2d9638002802c2080048530c2800140800d1f0c62f080584a74200072bbe15c000c080928d000594802c38ed2c000c083d15700008c824c0803565000754802e298d40006c081f0f30000a8803c42411000080800a990e83a0801608026ad00233480c00800283080064100b28d0012082c20d0005708078080269f00f420804208000fb01ef0c81a006516401020804d9500549882582fac58003007bc28002808002dd034b4880480801d75005688815c080098914a2d08002,
  0x2a3728004008059030158588002080044f00a8448006be6bf800340a2180007408039230006388124082842f0004b0803234d564003a080011b08002930343f901441f00b007bc23a3a8000604a7b4009c0802ec300078c8014083e96b00004c80181794ec0024212a2c004e080151f000a8880160e4384002c080d7090006ac803408000ad04f2cc802a08000c708000e3071da90032080085d00da248006032fd8003c0800ae5013550802a0d30f4000425530c00780804ded001044803c08d9da1000024800e08007e1037ed0802a080010f023f3c80040801a51006a5c800808373db00055c84fe33d85801ea0800a9700b4b480c20a18ca1000010802802fbe00038198a70002208000fb01b96c807808006f70021cc80ea08000b502b878806603d02c003eaf57a0002801c170004208004fd00897c8002080004f0577d880040800095140340807808001150e76908030b756d0001a,
  0xa0f7400050022720024cb464b8048a03dbb4021808010f1001cfc803a98aab0003808054c5017c60800a1cac340012080a4d500c7688008080085f006d88801619656c0006127f20000e094cd8300002c80580a80fc00122c3b5000020a41dc001c400dac00060a38d8001208148a90000cc80f00269c40026025cd8000408017951a1cf08044a44148008a16ff1c001e08008ef00d8b8802a856034006c0d07b4000408071ef00eab4868c9faf9c009a08019cf0263888008080033510f8588006080033700848c801e080009d137020800463a0c800620801607016c24807608009d909be98800209c0040012080153d0022408042064ffc0030063cbc00640800b230987cc800c08051c100114c802408007c9008bec800801e6bc0018080baf1008b1c8028080003d0e4aec800c080125f00144c8008082bccf0003448042,
  0x8035d500081c80f608001bb0816d8804402996000ba517b2c00700805975000294805a08006a101a658800c100001f930f008048080035900cb10801e08000710800083024475005409d07400020804d0f0007588108080016108003a904e309005e0faa1c00141770bc005208008dd161250803002ccd0003608034bb01a28c802a038010002c246b08001607d67c00d2080093505b4288096080077905634c8008080068503b80c83e404dca4001203fc8000be080071302fff4801e26cf88000c08136db0002108042080001d080002f3d1ea54096080009528500080a80c78f000681fe7a0013e02dc94008a01c210011a0ac9cc0016128cd000326e3414003418c204001801cf2c001a7a25400028776790003c0b5e4800240800d3f005550808a080bc770003e480b402c8ec005408022a300c27c802646b2c0002808021e90999308018,
  0xc69a74004239a7880012082054500015c8066228be800fc0624c000e6081c8bf0002cc80a60596b802d2080062b00d5ac80400800727053cac803060e13c005a879db00056080f3c10030f48304245b44014c08018e500475c805808015c10211ec80540800043094d3480800bc5c4001c080052900a884802c3c2f5c004208005db0b187880342284b0002a032fc400060848fb90000f08078085980000e01a59c000a080341300303080381091e00126080824900492482b2032b1000400801c4b0017d08038094cc000280800611004410804a080044f01d30c8028093e38300000c80240517440012080577d0112e0800c035478000e1e86840004374e8c004496512c05340caed400d808005cb3bc744804808004c1138f44803c08c884000a2aa8780012b706cc001e027cd800020800f6708848c8058,
  0x80094f005fb88038065ba8002a0f48c40052088ce630000c0803c092da800bc080033b02c2d083a80803209001300820a08023090024a4812c0304e40018029c5400460247080008a6da9800880800ef900376880060a00bc008a15d3980032765e5400a0029c94007a080ffa9003b00802828d67000321119a4007c08001f7863de4802a0817e8b000f00804808007c3026970805c5bbc6800240800011080006baebc31001c0800fe9024768803608010f1002e5c801e3fb91006aa0801a2309dce480900804fa500dd14802408004fd0b801c800401a64c00b608001fd022d6080bab245e40016312b40002402f0880006ca197c001e080a3b7000e7080060800e7d2274b480140837d7d00035c802808103490030fc80cc0401c4001408004e113ddec802e0806253000690800208021a10019ac80160319e0000e0726a4002a0801849041e108022,
  0xcd5df0014e2ac69c00621ec85000644ef13800b60803833006724805a023ee80120080042d07d07880040481e001040b271801de080531500044483321a1f5800ae0dfe4c0004081034f001254804a07474000700804a0f041e2080080800b2301cbd0802a5491cc0010063984001808001f3cf50dc802c0800199026314806408001c129accc80420802a7300ae48806203436c001c080413f0003fc80360800bcb008e2080a40837e310002388046080854b00333c80386118c4014805d42c01b8081d07b000b9c80c41dce5c00320ef71000ba0800a635d1004822008002b3876d5c807422da0400ae0802e2d095468804c080c293000a20802408000470fd3688246422724000808042430017d48072052f2800a608010e70083f48020019a740012073a7800580803b2d06bfb880ae0800f4d4d9ae4810e29b5c00008080011508001eb07a1710004,
  0x2b15d000180804be900c9a0807008000a70936c080140806a2b009b7880b408003594c739080342e840801aa08090e90009fc8330080b639003c6c80d20800641014d90805008021d70c36b0801890a5a0003c07d818001604dcc4003c0587dc005403d4c4002c1b807400421b038000062a128c0036b6ec580060080cbdd000118803a080501b000abc80a21021b0000205e0fc02a6023b40006c0f3f28004608123400480815f2300021c805c08049b500266c80660db028001013a178005082f9d8003a033d2c00740c75340010508494057208136b100065880186ddd98001608000f121c03c8032afee480036024bd400460904d1700003080180804337001ec08036086efed0000e48048027da400300802c5701ecfc802a08001eb1d6670801208009078a41048116080045d08004ff0071c1003608046c902ae0c8072,
  0x3006c0012a798c80042c18ef4001aa9bb80002409bd9800361a1b3c0042ab8948000c36d010002a0802c930484b48046080006b100170806e289f94002888a1240012627c000008080a63d00019080ae08637bb00005c8028080029317339481da0800b650314d083600800a9300657082c608082b100badc8094080010107220480440801933007354800402b44c00260801709078640802a08efb4000c0e532400220829101000ab0803808123e90036e08046164f34006e080009d032df880300803e2304e2d8801608006bb00f51c801a0e96d8003c0800dc93ea580806c0800bb7005f18815008014b10011388036883004001e08009eb0034608064ac5c48000c6c6d80009e610ec4003c330e2c00e80bcfac01bc650124001e01d5080090094a8ef000018802008053ab00dc78807c08000c1071af08036080b0b10058a4801a,
  0x4cf14000605d690002080d13000161b0924000635af1800320455d40004080033d01f83c8030080010f0223bc804e080259d04c47080b0386e300058184c2002000642a000040800cb300e7a8800208038e10008fc808a0800047080004fb9ffc14060080c8f9002980802e0800b2d013c2c80c614d1c8001a14d2e40132181000001e1c17a400fa3aa07000bc01b84801fe1fdcd4010e08000e9033740818a080067f03471c8024989814003e1e0208002a080010d080021d045cad000ac1c2000006084739f00009c801a08163db000340804c08003290134e8800208003fd080050900cc8d000c08002dd230d14803003571c002e08024f70120308066080032b11d12c80120800007567f60c048080013d2179b0834801d4c0023c080018d04c1c88100b1eb680056bd470c00be0808d850095a0804a1258c402020e1a0801460f925c0010,
  0x83508d000074800a2940d8002a74be6c00320800301011d40809008002c508004fd0070a1031802e090008206543c003208001c11f4fc880180815eb700216884ce027b2c009408032f30012cc802a0803b89053c40802c0800df317ce2880225cfe44000c02e35c005408010af02202c8002080032b012b608052080235300330c80260800823003f70808426c2e8001c08001a508001f705ae11001408008215e9fe880040800e4b00a98080440801a170017d8801c08000f101be4080b60804b65002a8c80100820bab00048c807206873000d40a8645d00000881a408018e500232080820802bfd00c84c8008204e8400460800059080011507af410044080010f08002330bd219000a082b3730000b48036033738000e08015110026bc824608196f7000cd08102081458b000184816008001b700f294812ecf40d001c00802f8307e45080b40b97a8002c40ee90001c08edd63000018803008068c5000258802c084cb050001c0805e080022d08008dd0089f50054,
  0x3330f000140dcbf8000619c78c004e10cee0004c10a05800c80800c5f0024c88040080025f2f23c880bc02698001cc0e341802000801a4d011b7880e8080183b00c6188012080092f03be8c8006619b1800360802a250006e4803c685764000604aa18003243b464005a080151f00236080c4080023b080065300871902d008003df0f57488008080efdb00489880a8057f58009408001c9021c308006080033d0bd47480080800ae701d31480464ab548007ab59d74001e080109300b188803c08af139000020803608022f704db9c804060dfd4003e08346ff000728805e08006c50c19d4842608001bb01ca7080e442a818002008006835b2638800a08004b1004ca480020800515025150800601f12c0078a17d6c005a0323e0001e08273ef0000ac80ae6bd0f80028336d3801141faa30003804e4a0002820e170002c035ab80036,
  0x80467b00148c80b2085e87d000030803614abc400260805f7700b5b880120801b9d02873c802e0800d0f00a6088026080f847000cac80880809d9f003c9c803c0803703000b34804a0800e7504a4b080100806d990045f080ec04626800540806c9b000a10802e080041b17a15c8024080263b00f4ec808040cfdc0054080020b00ced4804201d02000dc078af8000c080450500fa5080440819c130001e8804001bfd804100888c2d000038800c08637030000b080065d6c0400160825a8003e76ad1c00060802867013c908034d2b418000c043b900018081eee30007e08060080bee50004e0815203346c0328080107301566c8176089520700004080428d8e84000a6f6288006e08005e701534c803a098958f000018803617ffdc0020025744004c087639300012c800e0448a8005e08005f3018744812e0e9a2001a80a28100038080002f0da7a0803c08015d700b158801c,
  0xa650c000647a9c0002408040610113b8801416dfb00012b1832c006c08001670406b480ea08003f106da80803c08035bd00ce08802e0801271000fb48120080011b024864800c081b227001464804e0fe868013808017950a561880540800a990098a080c608009eb75dfec80601ebba4016e61e678046808001750383e880080800f7f138788803c0801c8d0ff820803a088aeb300008480a40801afb002114801208050d50067c080220805f95001efc800e01d3e0001e0800469007c94805a027af0000c0802c0f064c5880d00950580002080018503e404801e0800049042d88802805737800d20cf33c0062027a40000a08005770c6894800e082043d000770801008000590800097038551000e0cc55e10000048042080325900b030811e0802af100a0bc81c20801cb5006ed08018027c6000ba08000e54402d483da08001e7007aa880046226b0006eb0e15c003008012231f6bf4813808000430b17e480d8,
  0x8072cb00269c80b8080210d12aa4c81c808001cd08003e50300e5016408012c11aa96480b4080699701165c80040800b570036e480260801f670010d8808408002090b8e50802e0801bf70a7cc4803e2df998002823eff80038d6bba8008e08046cf0220ec800e080069d39ac40802808a8d0004414c708004c08006d9033930801e07394402d20243b0023e080118d02b1648080094a6c006a1b52e00024bdefb80044080085f01ebf0808e0803edb000864803206fd30009c080003b04ca1880a008005e7026a488008080092500933881ea088d94019a0801a7b0efbc080460802d7102d804800608011d70179e8805008003f500dcd8805e08000f1038544800c08003a1080056500da35003e028fa8007808c010f000038802808000c5012828809c08000530e214080e60bd46c039c086f29900013c8174037fe40042053ed0001675ba24003003267c00020818e5900034080460800eb9002b7480b4,
  0x81b4d9000334801e0cd9880022760fbc00680846cdb00019480f071ad6c014208000df01284082c0080021d1fb140806a821c3400e408009890255848098084a0e90000dc81ea0800b6f00f5a0800214e684002a0833d810003b88042d6dd64009410cddc00a4b545f4001012f564005408001f75bb90c815e0800283013f7080a2985b2c001801acec000c7cd8640018aa07dc0004cdd094005a0800c5b0032b88024080017501a5b080780223200186388dc40068021914000a080266900ad1082b40a16f802aa8c2cbc0014328b8c004e0800a93016490800a02709c008002926400522213e800125e974c000e020f68004802d878001c0800a570d8e7080980800d850016c0800408019b105632880380800655098c98801c08003f104b7b0802a625fa4001408040a900bdd4800605c0a80036,
  0x802e25001c20800e0801d89058f3c801208017c918c760802452f9d80054234550000607483c00040800611047ebc803e1281e000041937580048719b9800d20805777000a14815e0932697000028801e4de16c01621fca68031c080098500a23080c60800c5f0beaac805008000d302de3c800c255134007608000470393c0802a0d6a4c005c086333700004c80ca0803ec9004aa08044019c780024b5f6f0009a0325ec004808021f5012894818e082daf7000290804c080098f002e388006d0617c000e08000b310b1d08036080060d007604810608012370a60f8822408028bb000bb080300b27f001bc0801ea10038a8836a01eb1c0014086baf70001e4802a0817861000d4880168f17d4004e25f080001e085395700021c81b6020f28000c0806a7b015cc0800e049bac000a1596f0002c9885e8007e08064a300932c801c08003a908003cb0114250008,
  0x870c99000134815c08001c9011a1c81740801499031ba481b00801a4d00583c8178da2974008a02568000067f9a6400921f6d50005a080083317c4ec81de3ba360003e080010702623c8022039660001e0800c410497c48038019e7400300800a93002cd480d608ab6e3000018802001ab880040080022d047bc8802a08004fd008b74801e45a8a8002c080ef9b000a40806c1d87c8003c08009eb03dc30800a059cdc0042087be6900004884da1712f4042608002ab0939a880145d80b0000a08000c705583c800c09e85c00620800251040540801e2c8a24004262f000001808005fb181b50804c0807a57009a988002054934002a19e9a0006648ca84001e094b6800246397f000400800e2711a4508018080006508000e5035e2100020806a8d004894801e080c23f0038e0800c0800a97002f18800612a21c000c081173700305c806c0800f7f0024748016,
  0x8000a31b16f080280800a970f4bc0809c0893d2500004880123c20f4001e080003d4b36488048258eb8003c2fdea00042080085d2bb024800c75ae0c002a084dba9000030800e063b9c00060b59d8004e0a6f6c003a08055070216d8800225da7c001c02bb9c001206c9480054090930002a0800b9b088e84805408093010023ac808408026ad00e8bc800c04b414005a08002bd697ce080c008001d3042420829a113f6400549f510c004e062658008c122db0049004191001040812445000578803408038c902c4008030098ee000127cabd4004201ba98001a0829fff0003d480520c9c60001aa6b9640016084830d0003c0802a341ae4000208077710011c8804208017e900cddc8052080010f24bac08002394ce4002808001b1080028304cecd00440802cb70704bc800620d0f800849aa65000480800655005740801e,
  0x29f2000040575b8000c080015d209d0080440806065000ff8807e15db4c001808030cb0008548016057360001a0807d75000b54802a5f4fb8004208000c5080016f01aac501240800b5d56313c80c608002cf0213c08138080035f94cd7080482af9c0006273a21c01300801733000ad4804a05da780028090fa9b000018800ea1d2bc000cb858cc00541550d4032408066cd0040b4804e121a3801c60864e730002348012024b28007408021f50358a080361660dc00460820dbb0003a880bc081b15b00131080ae2d07dc001c0800e2101ac64805609e4b8b000010806a4eb55c006e07598000a608000950800455047cad007809298e300003c80e40801b8308cf34809808026dd00a4ec80a003788404d6028ba00010080007107e6c0800e02dbfc005a067f90001e224bfc00361387e80028080e4af000108803c0800dd5650a00803208002a119d5948006,
  0x5e5054009203ab40012002438000783221f00588080386f001880805408001333b56a8800a0a0ad9900000c800608007b500c1c880666ba774004e080b5000060ab03b500000c807e0800ed501b0a8802608cd1cb000074802e080658d0101a0803008913d30000c0808a8a3f54002008dc13500001c80120800c0b169658801e08039bb002ecc802203caf800121d3c94006c08013d52d8fac8008c6cd7c008801a3f4001a0800611002cd8804608003ad0c0e0480500800d4f009c2c825c08004250515348012080e6570001b080440800095080048103e6990004080047f00c96080e6384a24005808081af0054fc800c564264000e083aebf000650804c06ed78007e72f024001402c7a403ca84882001ce43f8cc001428edb4000c1f042c002409f154b00001480300801f1b0106248046345ed0007819cce000020f341c031608031210051908008,
  0x85d1000300a395000320e0ecc00761b210000ea08031c7063a2c81341ff184013c081191b0032348156307e6000620801307002414803c03eb0402a40869c37000054818c31ff74001408004fd0a01cc8004080046300786c8072b5677000740803ee1005a88809a0802bcd0a3614800e0800d8511f978800c0e162000b41e4058001e08005570076b48042080198100eb288048080088319aa6880420d60e40064080037104a81480ea08000fb0149e880060800493034944802c0456a4009ccf64ac00f4083814f00069c8236bb191802b869504800a008000d308006cd0246790038080065500fde88012081ee11001384802a7e5a4000640802c87006f18803608003734f710c80fe0805a1f003b50801049893000300804ecd006690803e08ffb400c4075a44002002534c007808008f90201a4801e13a7a0005808002a5008430808a01c71c003c,
  0x10b7b8000609646c060c6695fc005207383000323fbfb40078c1434400a0082e45300081c809208100a5001f18801e03a264005a081a53d0000c880760817d400320812509000178801008032f3009648804208979c0002080040704acb0806625573c00109830dc003e08025070008d88058529518000c05b440003008024b503e760802615613c000c0800fb54edb448082c02628006e08469d900008c80222ae08800060803995000d5c8012080008b01d95880480d7c58019887d788038a08008f5063ad484020800cf701b99080264d377c001e08001b7080025700cce9001608006fb0061bc811008048ef000b5c8030126434001822ab8400420800f67024568804e08027e3009764802a2bf318005a0899bb700006480040e39940012080079fb8b6a88038081495f00086880a08f5518000c08062270020d08080084eb170000d08010,
  0x7674f0002408039410066a880320802b31004a74803008054eb0009348010080628d01998c8006080010f0673688066080018501cca4807e0372f0000cd15f38003008126410002e8800601b3cc00720895b630000a8803c080116301d1908006080122903cc2480060800a9f72dff880080608a8000a080630d0032ac802a043f800018039450001808025e1000de0801e01ed2c001801aa0c0092041810003408005cb08009ef0027d900b4080018d080028d041dc1021e131c9c033433c4a400120a9038002604918c005408025bd00e4ec8006041c38007ebdad8c0024080092f0090ec803a0805623000840803c0806997002d18807e02b7c400ce6ae7300082080065b00d494813e08002dd01a0d0802a08bdd4500003c806e0800029080035b067e81000c080f463000568809c09f550001e0ce95c0004278acc007e1181d00006086dc5500006c801472bd940072,
  0x8043930006c0808a08001eb037a6481da7380a800ec080c41f0006e080b84dea1000260801d4100122c801e0f91e80030089c1db000028808e02bc44003207bb08002a19ac74005a0c6ec0016c04ef18005a2f4e7c00140806f3d0022dc80360e872000a26bd74c045603911000040804e170043c880ea08006f702eb24802a080317f002a0080380801eef005e108034080385f03c6d880300807721000f78801208005e735cea480841fae14001e080025966e5e0800279b8ec00340ec97c007e3000005b49ee8802a0803653008b44808c0203fc00060c8480007008000590c7ce080020805fbd003664810e08011690015808006087fa65000034874a13e460006027c0e0004e72f76c002211e8c0001a0c5bcff000004800c080178d00143c8072232c70007210d1a4005e3c7b90003c08004d5533268805a5caedc002a,
  0x80069d010294800c038d74008a107578000c08127c90002808064080035b0225d880b49c63f0002c43f688000601dc2c004e18a2d00024095f6800120800c83016fdc82ce1dcce801b008b91bb00004881a62b9114005809fbd7900000c8050080188501ab54802e0801d350245d080028ea83c001208006cd18e7f880fc08000b5020d50801215f164002a08003cb018448801238ca1400a2305c50016604878c00a49f7bdc000a084d3210002b88020080041925bec880a602f454003008000d307acf4807a02b4a80016217b3c002a082ca6d000648803205d53c0028080ef71000ef4805608b268001c2203b00032080d40f00183483900800b2319047480b2180000b607338811020276800160800c916a319480240801615001f7480c008000e301f11c8098083cf07000314802408002f530441480ac0801bd707cd9480080f629c009a,
  0xac5680000a03b03400320e8f48001808037f1001138802a0269e4004808334ed00004c801099867c005a0f2e20006012ed60006c1de488000652464c013a080224f0008c8836c08038d50012b0801608088930001a4802a080d2c7000bd08038146b40000c080653f000758810c0809b3500ed90808c08f5c3b000038803c080285d000580800a0802c390127a48006096de0000808002770dd75080580800101011ee080aa0883ab90001548028080fe4d000a1480080801afb001afc804608784bb00012080060801ba70047c4803808021b30245cc800a039d5000bc080357b00102880c4122850021cc08658001e080102b01976480080325340096080041b080047f00e861000620ead4005208010e7048d508020080dcc7001d5080480883abb0000208060080763f010220807c41f2c801b6081f6270003cc8042211f9801440800ad90425d080260222a4000417562c002c,
  0x807f4b00048c8038073ec4000c1fc6cc002435a6a4000c080188f0c3e74803c08006fb01f8c4800a080004f7e57c0817a08008c30896f480cc08086d7001b84806e0825bcd000548821c080046300506080a00276600212515b4c00dc067284003008b287900003c803c08000df028a64820a02713800b0081ca53000158800c0b46e00004081fca30006d8804207083c00360800f171df598804a063d24001671f8680078029748005a086fc6d00003c803202dfa0002831b8700014133dc80046474d5c00203fd28c001c08000e50ee9bc80184b0edc00fe0801877001958802e0801aa700171c804269b658004a0800e57031e2c833c08017330018148148083f9d90005dc808006fbd400100802ec100063c8030080018d04971c8008080014b108614805a08743b100002880a04b3138003c0800ef902544080cc128058024008108eb0041288194,
  0x82d65f0000cc80420800e75241608806008000171e1c98803208579fd000064811808000590af794802608005a700489880040800259080061f007a41005c0800c833ae4e8801c08009c70bf370803c080075702b8788030080017502398880a4a414f0035250732400564f042000dc0800047080038f04a0890314080009504508080e20800d0f008ff480380449e4003625d1200060030b6000160800f5b00b1cc80300845b510000b480080bfef40016bb3cf80014080080f003e30801208000b535ce948004080b32d003984804212e88000747855b8007c080362301506080864f1d2c00a00805d4f002334845c08007c90104f4802a0802a6d01d6288044da75c0003c080455300ccf8805208001c900e93480f208000e501a6c081fc62f59800080caee8001008006fd00b3e88024080006b042bd080a208008695b41b4812812c4540028080cc410031a480140800665029c14802a278ad00048801ca00016,
  0x7590cc005008018df00418c808a385208002e080166d007644815c0801d9f002a2481b0c6e9640132020c10001405eb28053208078770006cc802c08190fd0001b480400800097080031d0254350002078f2800640800137129120801808001751eb49080380de0800066080036d00454480245524c4006008001f70796b4800a080052f9f28f880080800061080074b02aea9001e08053c000c081caff0000c480b4081a9c90019ac801208b50a50000688082313944001a080187d000f70800a0805209012e348020084f44012011930c0028080121f1f938c800e080316d04f130800a080015b0287ac8038038b8400520a5528017a080bb6d00057c816a08018b3000c808004080049d01f2d88054052830007808002a11d1c60801a63f9ec0204080ef1b0008fc8174081f37300151481aa0803b81001868801ec4637c001008540b90000548006080002f4b9600806608010a30046a480084307ec001c,
  0x80727f00098485a85606e400822fd960003e0446a400161f5738000818d47800426edcbc00661187f800160803b2303d8cc81040810d3f003064803c35faec00d80801a4d0c485c80240805ebb00041c80100805d5b002724803208001390aef10801c081048d005a48801408e6d310000108090a5b510004666f45c00382c4194000c0800859015914801202fc48002808010af0037f880a208fbec0012174180005408005dbd1da98801a08026150010e481ec08012b93e833482bcc36b94003c080049312c924802606ca30004c08001f70513188036080348b0026f4802408022630f27fc804a35cbf0036c17c0f800640802a83012e70801408013df006a7880189177c8003c0a5940000602b2740058080b76d000c2480b40f7fa4001401fcf400340801f1b078da480ba080564d0119b8800c080041901bf008002088e6eb0000448010,
  0x2f5480024082b64b000bc08010083c4f70002a0803c01ce18057626b47c000801efdc000a0701e800264df5dc0028080026905cb74806808148f3000404800a08040210006d8800c08000ad048d808068039010003612941c008482159c00cc087d7c01080235e401b6539378003c43ae90000406da28005002f0d8006a3b2d4c006c0800a8b3ea5c4802a021048008408002dd08b8008188cb9830027c0800c07005e8881a808019511a7be8809c0800067049e30800c15a3c8000808000d3052918803408001f374b7a0803c080013d08001910467e9002008003c7003c98800a55e75c0324080273701641c800e080215f01ea108048080317304a320800a08016eb007d04805608024f500c9e0801e080cfef00035c800a08002e703c4b080200806f2f01a050801008003a902b1d08032808cdc00062fccc0009408000712dd3c8802a08000f102096480a8,
  0x26e2001e6080569b00177c83cc4d6afc002653c2f0003c0248680024033bf0003a0e0274000cb6b4340012165fc000500d826000240272a800240803f790168b0803055c630004608988d3000084806c08005cf0032dc80800412fc007208001070135e880e8081d72b000588821808071330013d8823208003fb2a612c80da71cd700046071fac000e08061f101386880580801b6b01e46881e0080040907bdf881fe05b704000c10be1c000e058798004c1808100026080172700290c800c080f9b9001cb4804c0804c0d000bf4801e084e691000078800e0811851002074800a08002f5008bc8801e1a81ac004408bd0ad00001c80d208abe0008a7c5844008e08124b100015081b8080526d004f008078294df0004816da80006006cd4000340801a230385f88164080018d010d3080ba0cb75f1000004808203a6680008,
  0x80010d08001fd149ca5008e68769000140243c80094064aa0006ccf5f2800360800ec306fb4c8048ad0184000e06f9b000400801e7100dd10801e0745ec0006092249d00004880a408017f30077e0805a0840b2b00007c80ba0800fa70029a880040c5730001408142610006e8800c7d1790005408338950000e88034080024b8ae3a080e408001c103136880b664c2ec001e080067f027fb0805e0801e8f003bf48024024e64036e2a3fb0034c082d88006c0800d1301cf2081b808016bd002ad0801c36fdc8002c0807ded000ee0800a0800c3100150c808c080215b000ebc803c0812ed70016dc80346de564004208016d9292a70804e0800209185cac801e080031d00ffa8802c2d9fa0000ca418780028080092305d108801a09c188d000014802208001df08004fd01218100080447b000582100c000084dc69000a2067da40040080085913edbc808a080adcb004d28803c,
  0x803f91001590825a03814c00160800df3788c70804a0adc74000408082150120e480bc0800c0b010b1c8052369618012c08001911634a083445d0b68001027b9e80042082a09500092480140800de7034c4c801e08013eb005b9080180348e000720801f0d04c7ec8004080546b00611480308582ac00020800a1fc53ef080423b8a3c0016627960001403d5b800b272d16400380801b6b016b2c821a0801a870154b0816e080038f729dec80aa0805ae50185c0800a10668c003c0990b4000e6be6280046814dac005009e75c005810af7c005c0e902c004c0a401ab00000c805c080030500a8ac80544f894400760800dd300102080127bd11c0044d025bc009608021b30058288022080078d465e94805008016f70029fc8096019dc8011a0801115000fa48118080095f0195e481aa0800089080009708a481013a082580b00014c840208000c708008a5013719001e,
  0x195318003e025c0c01e6080029302b0c080de019b5c004c19a79c00180809fb3000174800c080022300969c803801d4ac00220a47f0003087b610002013fe10000408273c50002e8802408005d512fd80803008002cf044760801a3d822400342557ec00440801d9500142c80a6083146500081080d201bb94002403906c001e3587e8005c01d2d0002a080b8bd0003648076082075900075081a408006a308c2c882d2080436904ca6c800601ca9800a8811558045008017e9031688800a0812b7b00342c8006082e5a30001088024080010d8850c0808a080023308008f9006445007e08011fb0e9670800c080002908000354c042900483089b800203678f80036d6a99c004c0ae7740008080f79f0009f4803c9b10dc000a919a5800021521bc006a3c4830001455ddb8001c094b30000e080128f006064810004e6fc0282,
  0x800125010f08800608175730008ac80540800d3d19e83480240800607034314802c17ce94001e01cc88009c0221f0045a080006505a02481260801ebb000930803c168648001a03068c001008007f70026ac80181b0fb4000e081002d001378803c22c5800042086be7300016c803a082ff8000225a90c00720e152000961133bc036c080521f00f754801c080737f00090c80ba082a6cd000150802c07f588003a0a5f3c007820000054e8514805405d75c009208009070770d8801608b2c6f00002480020572f800c60bcf6c0010087437b000024814c0805fc50002bc80220800065a285b0801a080307900481c80161c839000561c0e8c002a0800d4f002530800408039950028988018022bd8005408164e900015083080800a1310a020830613252400ba08005e704bda080041d8578006c08000e91626008018089e94500003080da06d234000a,
  0x4c8c80006025774004086715c00260f4250001c080051705200880a4c1349000e467cfa802860857e990000e4830838a5fc026a582ce80192080037700685480181e94cc0048080149911d3ac80120800fd300b6b080105294d0001808003b90733e080189c0ed0004e080044f008a0c8012081cf6900033080240815623002538801e6eb7dc001224b02800961a28e4003208001071dd068803433b9700018080685d0053a080381e6ad0007c0800623a4f6b880860f30dc045408006110894cc8030098579700000c80420800e71092be0804a22d50c0040080009708001334a598d03861fa0c0005e0800907054e4c809808000e50800529029aa5008208007eb02dc30805a080007f08000e973f8fd00260800107011e3080220800281050c648044850da400123eff2000100800371006b40801852b4b0002c06b4f8003a08008590286a4803208043570006e08004,
  0x88f92f000114800c080006508001d30afbcd003c5513c400620800bdd0056c0807c09c5401000018803801e358019e0adcfc0030080089f1070848474080012508002510454fd01de0a57980048023e38002a08005bf12c4148096080044f004de8801208097d9002c4c8072080007f08002a5028201004e080020b0081e4802ab1a6b0001808303bf000060802a01bef4002028762c000a08190f3000b88805008000fb08001af01d579001c0b0d60000c0800e956bd67880444dc9c0002a080a8c700019c801e080387d0004d0802a08aeb3b00001c800404c04401aa404b8001820800b6f00cd64803a08003050377b8800c08129dd0002d0802c9c6a18004c0804109001e008068080eb070003d080d008045130064b080960506ac010a08062ff003ad0814e080972b00ea0c80a205f31000421893cc008cbc5ffc002808016cf1c472480b697c478001c080020b08003b30324610002082e337000214801001bb64001a,
  0x802921000c64805a49c660009c22d2280060136b68000c0804bcb001d3080105c5110001a0809f91008c44809c080221b00067c80340804681000594806009e5a401860802851002a908158043ae000784b7f100010024ff00074314308004e83240c009c080891b002434804808120df00053c83f0080411100567480880a818c0030055704006e080023302ac5880fa0801f0d0d3b3c800c09b45bb00000c806e23abb00004080efc30001f88038080095900be188058083ad8004208008f9004494800e0800ac108a7b8801008003f100427880540800cc7001560806c0800985002b98803208024170781f480e4301d8c02be7cdda004300800841021e40801454b3d8001008003371182d8808c08861c70000e0806433cd08000232bd74000a0800175044e80801e0800bc300b52c805c188f5c00c0078b9c0004084de9900009c804ac80810002e,
  0x1ee190005c080281b0227688028080016f0f34f88084065520031e0801b2f02405480120aa100001a0800623034474802459e3cc00364c91d800120be82c00640a2c8e500000c801e08128e10009908152080cea700283c80400800ae70075cc823608008cb3624a0828c08015c105da38808c080043f0800445008651000c080edfb00021880540851b59000130807204154c002e0800d8d027c308014080c09b001dc88018995eb8000a530754001208000170d4b208012080378d02f4b48138080010d080015107af1d005a0870b8b000078802608074e101b76c802e2af9f00068025f60000608148e70007f480b40424240046189f60002408001330b49d8804e2404bc002a0405d800140806343002a808066086721f0001dc80e20430b0014c1ca728015402175002760448a4001808009ef00465c800e4b441800400822ecd0003188030a84ff8005c080571f0006a08006,
  0x80856d009a9c821c0801697238ebc802208085e10100c88032932a8c0010080002b08000e31bbebd000e01f418001208002e301b11c8006080300d00729880ca31be4c002a03f4e000020802f81004a2c80f4080982f00018c80361ba248003c08022250074d08056085079b00011c8028cb556c001e08001151d4948803c04a820005a080173317bb84813a08012710021b882800800df3640e18823008186d9001ca88030a5c2d80040080008986239880180801b6503e86880140800dbd0064608034080416b00043880800808d5f00081880520804c55008fac82d23f487000780805567001c0080c61725dc001808009a9003e14806042241c001604702800080804165001658805a0807de90018c48016080008b080017517a0d9002408000e90b70608024a4818800069dfa1c0066076b00001e11337c005a08006df0783f0800c09570f3000018807e31f6140002080739300482880a80801b6b109f28801c,
  0x35718000608000e50363cc8026220430002e94ffbc005a5060a0002a7a2fec000208717800060800a933229c4802a087913b0000288040080010f04e0d88012236ab4002a0c615000260800907ce67d48088356514010a674a40009c0ca5f801980803d73027478801008001377136b884700801f75079d38807602cebc0042081005d000588808a08021b50168cc80441a2b74001608024df0b0820805c2fec78006a0870d6500003c81700801241060ebc8036080063d69a13880100808047010638800c01d1f0002a16188c0002080743f00038880640800a670071d08036080878f00611480fc7d2d64000221c788002a0c861400240807a110094ac80a2080a745000da8802806cf7800300f5898003c08020b10627008048082e3030000908002083a4a70004dc804c0802911002454804e0809409000408818204060c025216441002be,
  0x6376400180da8640082234bd0001e58aba4004a0808a4900dd00802e0800ad90051b4805a0800a8bc6aef080060800d0116ffa48054080223100d704801403077c01300871b750000fc80301c6efc00d21fe0f000669d77fc00380806b2700220c816012375c012e08013f9003298817e05a87c00ba04bac8005009186b10000288106135ce40254080a6d5000524800abb9980000226e77400280801f9d00102c8032080b1bf003688804008002bd061068c0080e9218000c0243a00022081b8930001748002080010708001b70b4ed9002a080d2e90001b4802e0ffc18000c7b1fb00072044d2400ce0806f9d00037080f40800097048d088032b4928c00280385bc00180965c5900000c801894d99403a405221c00c60803571000ec081fe0be488100000480840837b9b000094820e0809faf001860802a080004f048f9c80020800ffb1aae388040,
  0x20be7800060802077000d5c801e080002b080014b0bcac1406e08260400046031d400360b5dd0003c08003010ab4f88018084d0fb0000a8805a08c993d000084802a080044fca1f40803008018b3092460801a0800ed10c5c6c80ba080015d07eb9880040800d4f007bf080060ba87c001208002bd02b500807e080006105e50c804808006830946748044b269940022080277f000eb8805a0807507000504808a08000e94f5ba0802a080254b00b634807808000e5013b8480060b169002cc04f82801900806c6701ad1880f8080177b0015c8804ea4c5540130080092b3abb1c8012627a98005a0810b9b000edc80126eae1002300800071080019113bb910264307c7800160806caf01e1148030080017f0c075c801a08055fd00050880340807f6300a3208008120ef0005a0422bc00160800e27019f508014080006b5ff7f880a8031b6802340844acb0000708028087a80000c08000e50779b8803008005570f86588002,
  0x80550d00c5e880c0080065b0035e8800269aedc00520803139000d8080365283b4002c084237f00004c801c0e397c0840080c76700059480480809733001aac80360834f57000888805008a08800220be83c00440800b57b1c31c800c5110c4002a0827b99000590804c08000d30fe08880262b103c001e05ad1000340800067028a288008080f56b002ae88066080034708003b30049ad400408020fb023754804404168c002a0801237001f5880fa09afca100000c805405a5f4000e0801511003c10801008005e71a91308048080004f08002d717fe8100e03ee2400028080102b00e9d080322f2174002408002230c95a480ee08030fd0022c880b60802dd3003b9c84e00800a850837748234081611d0031048012543fd0003c044048001c0800c5b627a80800c08005c9007a58800c036450008c501218000a08355c003208000a315f34081021810b40004080d17d00228c800608043b5025c388090,
  0x17ecc4001e0875de50000a0830a080184d006954808c0802ff500b6fc80f4048a2c02c651e0c001a208bf7400300d4964002405853c006016a3dc003208027d10016d080340800a639802c8800c182730006008017e1000c308012077d9c003c08007c901bc3c80ae034cc8006208006cd00341c802a085430b00016080120af514001e080036d0f1400800c092ea8004262f8c40006080019104b6388096081fa5f00040c8136186fc0006e046f3401fe0800eb1009368832431a320014204275c00980800493010bd48010080749b000954809c0800115012b9480260b7cf8004207009c0004081a4ad00020480140804723021af4801c2991cc00440801b3b000f3480220908d27000030800c09d0b8d0000188062026be4004608000bf3a25e8808c08013bb0f3950804208004c700541c80460800d21007e00806e095a940022019860009c,
  0x16ee1800420803103002a4c801e0802c69006148802808001250dcb78804a2a919c010810f55c03de0800d8779ccd880a89ecfc800900ec6380076080012508001b7012aa5000230db380004080572301713080480804ffd00096080300208800054023e080012080006d13b4ec8072080036d08003ad0141f100186ccae0006805321000700801633019e30805008004d54de150802e0802f5105f154802608001c1009aa880060e4664001808e629d00002c80101adf54005608001b700866080460800065093c9c8654083b13500021c82944dd7bc0140080013d00e2048016080259700d78880420800dab04fd34801a07cea0006c080021d0068c8801c080007108002ef0654f1000235338400100800bf50fcf84802a08089b30018d880020230e4000c080135d00e5dc801e080c203000d008058081a0990000908014233788001c0800d0107bcf0800205155c0010040a34003c071b44005c,
  0x8074ab00c99080480802eb1000840805012dd200034080020b00ea18803c080011b051b40808a01f8cc032016b13c00fc080606b002744805a0802a2f0043408022546bac000c08007ed00981c8032080010104d3008034080008905a1c880840245d00008080042d32ae80802877eb300008080045d092720807808000b3153bf080a885eb600010081a5c30008408018083c7bb0000908002ab679c008a0353c80064108630008c0800815007f1880ac080003d080069d07b841037a08437e1000064807025d21400140803ea1001654800c08008a50c01cc801c080167501599c80200808fad0098b4802810f2e400ce081f8ad000578844e0800151179b2c8032080539f00aa088042143d340034029d9c00140801f85090cf4801c09c96c00240420fc0032080052703a9f08030080070902e69080580a5b4000261e2e84002e0388f800540815443002370800e4134ec0006,
  0x35d18000e0801085038f9c80180804645005804803608016e10010a0807e08030ef01a0d4823a080032b1bf4f08088080529700042080ba080dcd300119480620807d75000358804822e77800046a3d10006e6946540006614f1800be0800d2b04bc6c800e080555100157085da0800be90173c4802008064f90047e4800a12f8e8001a027fc4001c08002650091d48054d5ebec004e21eb98002003758800fc0800907007ae082100230c0001c08018c1019b18801208007730a2834801811fc7c00ba026dc000660800e2f69b96480800249a4000a082d6b9000060803c08013bb005ad8803c080110b000db0800c08002f901cbd8802a0828927000b9480260300e8005a02e48c018004927400be08069df00e3e883140663e0004e08000e3788e1c80180800ce3022a6c8004131c34001a0801ce1001aa8801c0801d710afda0801e02973c007a080007f01e6108010,
  0x80002913ee20801e0807f6100433c801e3b5e68004823cd3800420919a6700001480c00803dc9000ddc806a0d56c000c80804c9300059085862de2ec01c40a1834001008006d30039e4801206e658000e0d641400060349f0000658c7a4001c01c7f4005c67ee9c009c0801f4b00f58c80fc08008e90ac22c803c4d4b14001c08000b568b6a480180c972c00a808002931266e480c80cc4701000004800642d4180018081ce19000218803c1e8c30002e0ca254001e080058f007e48803c080157f24ac80805a08634c005a080bd3500022886ce0800f170128a4802a0b5599700000880700801c3d02dc78804e08008ef01682480320800b0301bce8800c08006d31a62708040080016f019a1080d408125470002088022080044f003f9c8078081437b00054c801a22e7a00022080015b010fbc8006080042d95aab0801808310e100006080120c5b2c00020809e27006c888010,
  0x202164008008001df3a189c8052258d2000b6135d7c001c08006cd0145148026080033702425080060800aed00ddbc802208008cb0020a0808c080163d0049d8811e08015cd112dac848e0a24900108082cc650003a0802e0800a97369b4c80800800737db493480480800b232468b48028082c7550000b4814a03e49000905830b0003808001eb08002f901f7c10012080238f006314802859b56c002c0808da700070c806a0800ac10acc20802a08281f50001a4801408019fd0142e48030080c28f001204808e080064784b2c8802a0800517ab191480260889291000028804008029ab03a698800e52bd6c005e08006a309561084d608002930a846c8162075dc000f608076db0007948184019dc4004a1222b80034080085108ab70803c080089b05aa6880ce0bf93c001c1c7754001816782c00120ee4d0005a080c9bf000294805003a4e4005e08000ad08000e35477a1003208002590800595013fcd002e080011b011b208020,
  0x800d13008c6c80122f0aa0006402d3a80026c07bdc00ee08e5e1f000030848c08000670773b8800c084c2eb000180801e080095500429c80440804121001c94801220e978007002b8d8005c0800fd3007400801208010b111140c803c0cb75c005208000a7128340805008007cd018fa081f02826c000c608079f7000dbc805a7434000060b90f4000380800481012f70805a0802b7b00292c804e080083fbb4780802401ee68000a08002dd00e9f48056080739f0087c88028080068308ad68803e78f0d4005a08003019c53f8804e091583b00001484240c61ec000c08017e11442ac802608002dd0291d0803a08ac14100009c8014080489b0006348018080009d0ebb5c80347ed5cc00780809e0b00c3cc802608072b300754080520800b930229a4832008038050423f480421f21d800b203684c00600a7b77f00000c801a0800b6f1aa680800c10a968001c8acff0006c08032a7006df8802a,
  0x1c32c00120859b000500800065080021d063c71003c0663b805f47eb090031869f680001e942afc005808003ad63e814803208000b50418d0803a0802c2f003e1c801e08072e3016f808026098e1c005409baec00162401e000540ce868007a35e1d4000a08092ab002850800e0805633012a9c80040875853000054802a08043c70116e880140f34d00090080595d013f7080b227069c00240806b57000444801808041f904fe6c801e080070927cac8800608fb5d9000024801e08004a90445b0818008005b30b7690808c0adc4802500800a750050e881c81a0dd8004aca183c004c1ae3d4004e0801a03000a808002080096b07f4a480343d1cdc001a0808f5300056082bc08002cf03e6b881dc080759d00f2f08006052bac001c08028490012cc802c8243a400b20800c770048308066b34b7c0008080c365004c7c80781b862c0028081057f00012c8068,
  0xa1e20900000c802a080028d151d70801a080022dba74e480280823d400080800f6707cc64805208000a30161e8803208002c50114f481240da60400f0080b27b00023483000800577002b5c81e00a5ce4002a08002d70122b88014080025908004e10111d1000608009770194a48004036264007a080a9850001e880b40800269008f0080060e00ec00a804ec44000408016f9004adc808a08002f547e758801422f420005a087e14f000154812008016a900a8a480228387580012080689f0003fc80080801ac901c94c80ac080004920ae04c05c63af64002e08029bf043b18848c0a9530002408b0bf700001882de082021b000aac80060800655180aa0807210eafc0028409fa4008cc2f554003a08003fb0bf5e080bc2c9c68002808085d500028880420240e4004a08001fd139040800c080443b01f3d8800a0800551014f648020155fb400482c59f401360800a97981d0880180801763000f18802a,
  0x802d9d004d7c804e180c180030080d0ff0003a8807e4009a4001a080f871000c0881540801093001770830e94aa1c01d80800647005754820408001df08002bd01cc15000802f4940052080029500d368810401a4a0001608099bf0004bc8030536a9c002c0c13840078098da400120803335011768801011ba88006e08003d712bd348004080011909420c806208001d305b9a0800a08050fb01dde480480815c190002048008080130d000ba480187026ec00360804bbb0012d0802a08002dd08005fb0078dd003a5c47c800780204d801a4509e5000fe091a84026808003f5013f5c801e080265301d928802a080157f00189c800e08012410016188054386890009608004692e84f48040773e44002608000fb334a78802a32000c01a47579dc0060088a8ed000044821c0a7e3c000a080c56f000cf0803c09287fb000018803e08008f90d65c48052086d48002008b47e7000038803a,
  0x8792650000fc8012082310d0000d880420804cfd01fa4c80d278db9000ce0803cdf000b74803c080078d1166bc8178080038b011cc48012221148007e08059db0022bc802c043924007801bc04002a134b10001208014210194b4808202734800360804c9300c204818608006b9095670808a08046df00bff480440801795004bf4800c45874c0076080107b0010508038a48820008808050290086108036080cd9700020480509238040220187134001a287110056a0837c630000dc8016080457700063080120800abd01a25c804a020ab8000a0818e4500024c8006080004f1465688014a5235000300800cbb028c7080960804c0d00067480888fef1400065a39a8002008007f710211880a8081a4dd0000c8804087ec5800420b65bc001820a3fc001408afbc005a03ec08011443b160002808002f9022bf0800e0828135000ca4801c185acc003c,
  0x80013936f86c81fc15c5640042068dd8000801a878004c093a20003210b494005a080027700c458802202bb0c008a0509100018080015b077d008038088035700005080300805afb00043083cc0801fb500089881e40801c73002310801877142000540294d8005a080e43b00162c80740845d1900046c802401d98c005a080cd670053e080067eac340012081c93d0009d080220800ffd21bf64804e213db00066158f34000233c380005808024b50aa1308008082cf7b000140813608101bd00021c809808008711e4804807003462c00140800e7502e534803c088211500002c805a080632f006f108010206070002c09ded230000088058080042708005a7005aa9000c082b01f0001b0800808069e30133a082460804e9b01006480ba0290e004801c9ca00028080ada1001530806201a6e400300800557013b948028082425f00066c8018053934000c0800dfd05ccac803c,
  0x80202d000d4880181667a8004e0800f531e121480244e9ba4001608000674bcaf88014167e70000c029ac800dc03f72000066d4814000208033b9052c1080360800a6f47864c801e04f11800780e6e7800540824d750005b080060326b4000a080013d080026b08a451002cbb5b38007802639801440800347011020804842d2700088b52840008c08023630afb688052606fb4006c0800097297cb4813e080097707a5b0801e08020ed00d524802427516c0038080243d0543bc8046080335b02b890817a0c4d6404bc35f28c0014082cf59000424802208004490049c8800e08122d100263c80180273ec004208130990025188064024fc0001a664ad4004c080065300b16c8032086bf000780800f590fb720803408000c51c52e8803e07847c007808012d13df7a4806c4cbe2400acb1f09c00543cc0cc00600807dd50002dc8038,
  0x80191500110880040800bb90029d08014023288003a25f704005a08008a517580080140ea1d8001e0708d4007e29a2e0005409d0921000008800c0303a0000a08010f30064ec801a204478001208000a7072eec80881a136c0380080070900682481800d22fc006064600400de080033b992068801c080556303435080540988bf9000018807417b060000c080ace7000188803a08018370bc214807a0801d41016460804661d99400140804b3b0007b4801c0800061080007f02b23d0032080315d068fb08076080010708001a301a93500600801a0301140c8038020fe400a802166400c436efdc0008056aec001e0800059043c3080940805da90094988044080249b11c66080400b5320006002bfe000c00454200558a80db003ba61dcc4001e08001bb0090c0800cb01a38006808001fd1dcee880100818f490003a8808c083efc3000260801c0ccdc80008,
  0x455300040080071f0e74b0800c080012524529880180801f7b000b88801208043b5002dfc800608038dd0006a8802c086347900004080a80800017080006d5267f1000a080010728ba2c80480a45bc01c22bbeb8023608001a300c0c4811e05c52002ae080076d028514805e080017500b5988060067db8002c1cbcb00006024cac00280d6e0c004808020a100fad480302fc8bc004a08052b100031080220800eb713908c8084080409102cc0480200a1bc400481ef1ac001e0800a93022f2880be97f62c00180800dff09e754800e05efd00058080102100834080620c3e5c0006040e10000a01bad400c2080433701d84880460801fd3056c4c806608008293750008852080cb1700111c804e08067df010bc080f030306000020800a9702e25c804ea38dc000be08019810008c4803e0800fb3001568802808df18000eb1ffc4001e0d7fe00012080cde70080548012,
  0x802d1f000748802a0c5daa700000480221ade40005602027c006a080741b0030c0801208032b7002e148036286530000c080b39b0001c8805a14e4040024080448f0526d4806e1be540010e35e2ec001c02283c002a821bf8000c05b200002a026ab400320bfc380022172c8c001a4c5a10003a08000e5079d94815e08042dd017ba0803c080029302b208804e05f744006c08048070031f48174080909d002a1c859408001fd04b22480427f5c200022aeaeb4009085b2ac00980800e57001754800a0488e8006009ae4800140805c51000910809a90eb2c00060800167034530807806a4a0000808023351129f080a0028dd00050080033b593dd0802e080649301041c80140800b2d4dfd5c803c73edb4000a5b3da0001208acff100005480de080110512708080ba08009590a4484803c08148fd000a1480a4080357d001a84801e,
  0x800d8d12e3dc800208002dd02e55080660f2aac016e7b3568019e2fd16c0096080164f297820801c08013d502ea588024091260005ca31c6802f208199390012e480260416f800ac080021d0800251061b610062905fbc0114068eb4009a0ea180000808b902f00005080280801e71106620803008031ff01adc08006b76e94001a080215f014c8080040803d7b00094880540342f0010801c740022e4f2dec0116041fd8009c080009708000b3049f01001203374c002a08049df0058b8801c0541b001a603615401a808008cb036f6c80f0080314b009b9481dc083fbd500041c802e5ee840003608000f10ed564801a08014e714f1e08004080661d000378804e0802e3f00d0748008774dcc000c08017f3059464802a08109db00040080100934e0008004526000cc080152500be188214474660020c03209800cc080303b00077081360800d69001cbc81d6,
  0x90e280026080198109148c80a60bd180005408004fd002fb8803c030360004408000ef40dc3881fe4acb94000a080a2b3000ac8800c080002b080004f196cb10038142c40000632cf1400043c014400020807c9300093880280336a800020830e6900028c837215dd50009c2f99780034278af000a8080006708001994cd101003c06ad88000ec5929c001c2ce92c002a08006a10d3260801869fdb0007257e904002409b00400429ada00043eb1966c0014326914004e0f0ec0002a08007550380a480160d2240001a27b074000c0801e9500094c805a0800e8f038cc0808208002e30325148048080281b000774801a08036370004b880400802e8500a5a8812808134050007288028080a6ff000b5881ec150180001202fe8c000208169d3000208803008007cf00a418800c08013ff0747208004113c280044cb9d7000ee,
  0x8261fd000090807e08028070070ec80060826eaf000858801405fce0001c080002b080006b0d5109003208016070034fc804e12a598000a080008308b254801e08002a57aa0a8806c100002905ee008020080023b497140807c08000530677b880305482c8003e080121d00c67485a6020120028c19d2f80020080089b038c08801c08030d100333080660233f400960801db7002568806208d6cb500001c8136043e4800200575d800300b4d18001223e484002826091c002abd888000140810b5b002308802403de100028080002f08002591389c1002408006c51bc5b8800e080e0e3000a7c800a0f9918005c37eb5000a008002935e06508168080e02d000780800c06688800026c2c9c013608006bb003288840a100a9c026855cc140056080e1bb000118804602c31c00120364080014080352d0004f080063967c400280807e6b007bb4809e08b1a80070,
  0x80184d00d0e48052080004703d3b08020080116f08a2b081aa1a47dc0016081dca50013b080627259740004091fbc0038163c54002a4a9b60003408000a7055c38801e080132700d734808008030fb0044fc80b40807e9d00053c824c08004cf01ff948130024e0402fa08000b50278e8801a025544000a0695a0000c080824300118880740800071080035f05c7a1000c08007c3003db88022080316706765c80182a84e4003e08019990051b880b408002f90230f0801e081460f00017c8054030244002e080332b004bf0805a08005c900cf6c80080801085003a7c8022aac208009c5821500056080b0870008ec812c07e9a405ee080265901ab10801c08011d700949880180803f91000498806211d0d4008a081d01100073080282ff1c00050023960005a0472ac00780802063016db4800a08007730243d8801205a4d40024345ce4004a080018d0800527019dd9014e0d42a4001e,
  0x137fc4005a08008f9025d40800601c3bc000e0804bad0004788010080001d473898805a08021e50009fc80964fb82800a204a9ac02c40952acd00000c80d41c3144004e08002f900e2d880221c9284003c0678240096080135d0016e082361edeec015601b788031664bc0c00020813ba3000178803a08006d3a48e548012080055d0033c0805698e5140012080a0ab000350802a6c8e94004624aa700042080017b07b96c8050081a0ff001bbc8016181440003c1742280224b95780001e2f9a2c000c0802353000ecc80280800095117f3c802a0802a550011b880540807e79006ba0800c08021b5000bb8802a36e7cc00c604d508002a1f227c0050a4f65c06a6449598001408065110005808004025338002c03c76000580801b23110df0803208008bf07de2480280800e1d0596648054080092b0038dc801e0800071091908c0c2,
  0xbeafc00121d5df0008e0ac554900000c8056080156700cc388012080463900915480462aa2a8007a0800883038af4827008023a700127c81d408003c700601480307c2004000c422824001c10aacc0072019ae8002c7adc5000100233d0004a1c4744000a0800c2f002ef880180b53c80060cf9b28001808002a1a9b10880a2080018519fb6c802c4117f400523c06180002dbbe0c0100080625f0010ec805435652c001208009d90dfae881023d4b7400320b35f0030c0802c9f00c548809008018d10a42488046080fbb1000504801e08021e90015f08212080144d00f1e480fc081cf85000124805e04e52800183f5ad800424fe93c000c08004cf04e8048026082ef0f0003e080161a72dc00149d9144009008299c900007c80640b3bd40012080b73500030080da922ffc00660801fff078f80803a08009a9010cd4800c,
  0x81569500011c81fe08000c108001e703cd2900460804f7b00158480240800bcf0b979c8002080220f005e10801e08228c7000154804e0936b8000a120e64007a08063c50022108054080202700245880420800905008ad4813608058df0009d8811c12f6e000640800f0b00ed7880420810d9300021c800e08002330febe8806401fb9000180805b3d01650080540804bd900088882f606528401fc0800dbd16224c800c0801d89187d4c8044080892d005e34807208010910535308034121338005a08086c5009e1c807e08010690513d8813e1b8694001ac5e4f8000a080060729d74480ce0800d8d0a4a888012080386500c3448010080300d017f64802c034b2c0072059de80070080a993002868819856062800080805c0f00c2388012080060d0310848016080102b003a98809e7baea400280316d400020801e130d6fd88030080d9ff005948803c0805579001120816c520668006c08018b305b3b0805c1900d80282,
  0x80df4b0058d4804e0dd9e8003c08097d30017a0801a087304008a019918006a080058fb7adc480180801b310204248014080314b0231d4806c10ab6c00040d6a9400b408009d9043d4c803008002ef3768e48002949480007c080014b080018d00d39900140800b514253e088a60801d99021efc800c45bbe4000a080f5b10040c8804413e760002e080e7e90000fc805608023590009b8801c6ee860006e083d14003c084e9dd0002cc801e08002a508004810188b1003408001fd36ac088024120660001e0802903018d448014019ec4001e0800b930125c080180605f0001213927c000c4d471c009a038b20001a1fb25c008a080293f003ec8805808004bd002f5880e008002a108003d1009249016621f684018c080110b002c34800c08008f900396c800e0804333000cb08022080111505559c806002e76400aa9cbe78009001d158015a16be4c02581ddce40008,
  0x8003010b32a480c80803119094304801c784e9c003808528c70000a48018025e1c000408016d906600c800808002e700d4bc80460800b9b73093880202ba558003069282800300802e57070528807206a55c008408033b90004dc830a08023c90c3be8801408003fd00680080a2ab50e402b80cf814028201ba2800240a84000034146dd8002a0801e1300e784801e08006bb005ad88008080f503002a588004080024b030c908060080165500fff080120814543002d24801836dcbc0020064364004c1cd9dc003c0a0794001e082008d0000f0802a57fb4c015e0841ed50002c0801604b2f4003208017ff002810804208009fd8f35f480220829ef30001c88300080cef50004f8801a686894042608000d3080023b02b68900120801051023e3c8040080fe8f0029dc800c0d45a4008c77d6c400a09a3c5c00b04cd3e4004e0819d8f0000b88048080011524a658800a,
  0x800a6f005ebc803c3d08b4001456dcbc000c08102ad00491c802e0803a7900cb70807a02aa84001655f4d0002624929c004202fb600016081affb00099c80020b17300058080fd0f004b008020080007f080038f020b410012019a8c0022080b37d0003a88006088085700003c808006611c002a0ee4080046432a74000e080151f000a90801008009e309e430803c039198001e0567fc004e26aba003360800925887b7485a004b2940012052410000c47f74800320801aad0a83a480667438d8002a01bb14001e3b4358003c08000ef0380c0805a086ee0700002c803a1000035080005304c699006e080a8c1000644802810436400142143cc004226bdc000229b6ed40044080338300fbcc801c0800df30048548060080022308005cf01317d002c080cc9b00478480fa038d90021208005270e04bc802a080033d5ad4f88052080003d0a7ed48030,
  0xd24664005a08946cf000028801c10ba50009003c5d0000c08033fd0006a8801acde86c000401b00c0024080089f23de94803c06093c00720572b80008027788002a11393c001c05c24400ce08648370001a0814408009f721585882c8080079f00487880e4080006708001c103d081040242ff0c00360800119080017b0a96b1001a0800313019574800605ec70006a080062f04d6ac801208027350118088078080618b009408800c0b5ef0002008029e9080fb0802a08005db004edc802e0866a00050080003d080010d23b7c1002801ac70004a08002e71012fc802849713c005a0800d79231828808c08162df000a40805eb289240002080040700488080300802ecd005120802a080040f011e7c81021c820800f61b28fc006c0830a9900022c8648081c6690001cc801e080e40b0002a8810608001b7009e6480120904980012038fc400481b149400840802db3000ef480b4,
  0x84411d00006080081f7b10003a037e0c0086033b50001075bdf00020c47a70009408014a10bb12880680805633005d888082093464d00000c804208045d90111308032080139f003154851607436003b4799598002ebc9b44001209326eb000018800208079070008e48082025950000601fb6c000e080332b000778805808001cd05c178802408000e3031770800e09423d500001c801c0800805618f3c804404f0ac001603aea8003008000e904987880900801aad0031c88020060998002e08002932928cc8014087f8c002828000055a6c3c80360db078000608001df08001f706372d003e0800151080062b019ac100702abd60003c080010128e7c8800608008e1044a0c81e20802bf9010508872c080e90b0001c080060cd19c00360198f8001608ddec000c11898c00b00802b7b00dacc8018c5baa400280dbf5400021913e000105dcf000032,
  0x32d8800ea08018d9007b64844a080085d008a2082ce08841c003c0804f850004d48006080073700d080808608000c119d434808e0810a0f0007088020024218009408002ef07adf0820c1a007800580801c8b0016388032080061f00755c801c08000c567229480489ef57400200fc7340042156148000c02ede0001232ec04003a08084af0004f88018d2724800b4023310006e0802fb300dbd4800625aa98000a08000f1080013901284d003608003cb0800859004ba90012080307900459c80f06a8bdc0018656a3c0044cc6d4c03c001cb34001c0800b290447b481ceb7b4180012071124000808009c700590c80c412f2c4002c081d49100007c801608037a300f618800e0800191080048b00a18d009a080160905b57880b4b4768001a60c793401da30a7800036285764001004baa4001e08069e30022c8802c0870feb00002080100801c450045c08030,
  0x801acf003a6c80120800a812ebe68808a0989240018ccbc3c01c0089ce8d00003c82060800c61095cf88024188570002808032a701c800801a080017b048044800a0800a3d004038803e0bcd92d00000480a608001e722bed0803808002e70daf8083ac0913380038080015d028bb8801208024d900e00c805e0802b6d0022f880380800eb90069e8801e0780d40034081ab2d0001a48012b3dea0001e3cc57c005007549403120802e25000c2081080802615000c508004080139f004b18802408007b50771c0801e14b9bc0096080009d080011b03b1d90164080205f014f30808a0805ebb0013e48088485fc4002c08005cb01a294801c08000ad080010d5b890d00721420680012080105100c2dc800c19d13c001a05f70800a2061eec006608015112a153880760b1f54004e959430003634c05c0012403e60001a08037610013cc808219d5f8002a0801139016b8480180801e2f000984800e,
  0x22dfac001805e3a4000e0800125087a60802e08030d7000ffc820008001510e01dc80761327c80074080281300a270806a2766cc001e08003295fc3a0800e6af514001c08002a5035244801408023f900d514802a57f7f0002808003fb3201008032080f40300011c804c04de2c00080805abb02a11c805208002ab02427080080964c0001808033670008b080522f819400080808dd9000554804c0fd83c003836c2a400241e001400581798bc00780800b11021eac81581ffbac010c08023d5006b94805c080d08500032c808a0802afb041618808e025434019a08096e500767880ca02ecec00d81e1734000c0802ba3022104847a03be38003c080125f006fc0801a0802cdb08f65c800608000c7080037701ec8100184f0b10002ec23544000808022db00e78c802a76bfb00082080004705ad5c81ca93f458000a207c24001808007bb00816c8014,
  0x800dd5572e08806008001af045ee8810e05a744000803cbb40004037074001e08214bb00058880300800d2d0022388014080013d019a00808206aaf40020a4aa0400060802a130ba7308034925068005c09990810000108024080f0e30063f8802a080143b00966480520800d3d262d10804e0973740008080153d001a24800687e758003c0809cbb0004a080062e700c005802652c0194069a24038a080079f16ec68824a01cb84004e0b1e8800fc083100001a0800cbb008b9c8016080803f000de080a82aec70000808035dd030bc08018055430004e080921500feec802213ed50002680466400582e5edc0122455e700022734604001a080f001000cf8800c0690e00010080006723ebc080b0080047f008d20803a08018d102f154801e0830181000150802008008510022d080461406dc01f81d4a2c03da1dcd40000a,
  0x801bf701af608070b14a40000c080007117bd2880300806f7d00070880780ba888002c08001011b0b00802e08034910005648008080119b0020a48006b47d68001c08022db12e190803e080e0d500505c8058080586f01ebdc808c210a4c00300801c3d000b2c805e08005e710041080601718d00002080051b015f7480420805a0d007ef881860803c35000734808208008db00fdf880b6027d1c02e6035fa0033e609dc401f602da380042080044f005ab4800203bdb000100b9970003659ed94008008004d503a0fc80723439000064a2148800380804f6d01da8880340800167072d20800218df4c00103f4e54002001f82c000608009f5022b108052100001119cb84804a086138004c080103f064320801822d07000180800685002340808601d24c002a080004f08001f7035861002275714c02ea08010250017f88186a157a402b6136bf0018c,
  0x8028030ce31080b40800fd35c17c88030057168000c08524510000f080a208207bb0005ac805608027730b1ca08048100020b062c50804e02e3fc00480ea574003c9f2234006408721f700003c811ab6a81000080780a000340ba7080012080009508000a7121ac500020a9c10006c45224801a80803a030012d887e803d5c8001e08533dd00005c805a01a0a800400803517000eb88024293160000c0d7e380030b8d538002004c5b8002239a14c0026050878001203014c000c225c5c001c0800097176a24805008001c13964e480280883ec006e08001a508001f3020a0900120800fef0017bc804c080016f02d144801a0801e8f029d88802208014e3003c6c80300801bef09a2fc804e080b2d3001c98802c08005db1cc45082b008000f1080024b00f031000c055c9800ec0404c0007242ceb40006a1851000540803b11001e98802808006a1162c4884dc,
  0x50f3004b608015bb0f00dc816608009590d07b8802a08004551d586c803608078ad0006a8804e05736c001408023ad017ce48028685f44003007344c0026a170080040036a980030080157f004128806801e8a8001cd63890006e0800b8d0018ac804608044090097388042c5883c000e3e07c800580841980032080686b00440c80120af5b0002a05d7b4000a081fc27000078800e01b61c003a080ff0d000228807801efa80014082327f000160803009cb8000280801a17000a5080de156d44015e08008bf030938808808000350598c8873a08000b532aa0c802e0808021005538806e08004cd0102748054080094f005dbc8072080016100c59080120969f57000014804e08000df138130800c5428d80028080029554e1d8804a07f3cc00220836d3300021080360800d2100597c80320802ccb0311e0800608034af061b8c800a08000c7080011508fb81000c080173323fe38803c,
  0x818b9f0003a8800c01b210008c0ceb5800160351b403980800fa71aab14819602ead0003c08002e7cdcd588038080029534ba2880060802cb7003afc803c236cd4005e14fad800c8080038b0357f8803ab878d4004e081e6b900007880ae0278640050080016f080019107d16502880800e6b002564801c08ad2c000c080040704f194806c1502ac0002047bf0002a0803577000934801008000d3af701c808a0811299005058800692b05c00061c089000f8084c52b000040804c08153d10004088422171d7c000606fda8001e09aec400fa08003df00d57880483eb728001e086a9c000808042290058dc804c08008bf020de4801283bd7000120590c4002c3154f400720800fbb3de9508046033bdc000e08003c700a6e880060bac025000004805a0af0b8000608c007700007480420801c8d087b1880760800aed03c81c81400800b9bb23544807e,
  0x809d3d00e424803008000df4dfa6c802607fac8011206cd7400da08006231109e0810227fecc0028080103d00651c81dcacf04c011e08017f3084be8803e02bec401de0803ea1005820803e08114c10002fc800a080158f0c3750802a03d434000808001b71c23c4807608000e307440081680809cbf0022b081c40659380012146b1c0016080a3b70051d8802ab67654001808017cb00897c801e08075bb005b9880200800a63018038805a092bc5f000014814208000e910f7a080480808eab0003f0801a0806c83008d0480ae08041f3009d0081681d6570004601f314033807d044003c080055705cb6c8048114ff4001808016af01604c80a001c0ec00f60a89300090bd879000067f4acc0084080025f08003df02417500080800373009ed4802a069f0800c008004eb89c2e880880800f4d05b8d8800208003e501384c80c4193e9c00360802b99017c10809c080277f00ca988078,
  0x37fb78003608c9f4006008000b50800257033e9500480acc74003006ae9c00781edf8c002a0800815bb5a088002024f34003a0802d49005280803010d0a0012801cc9001a2080006103540c80f87dce7c017ec205e0003c080015d0d9038820a0807e47000c9c8068056e84003408006b9006cfc81760805dd3001010804008130d9000390804a0802a730020ec801232093800640800161542a9080360800bc31296e480d20802a4f00072080bc080273700e6a8802a080799300c6ec800a081b42b00120080269e3ef400de8ba618003c0802029021b80811434325803161f197c00ae0303f00060080006b14c67080260842821000044803c2215040042d5579800220d01040020080177b00ea4c80120800b990070608028080051b009f30801a08fbb400540805d0b00ee9c804008004a98144ac809e17b53800b20977be900000c810a08200270002c080ee,
  0x9987c00fc75f3e4046a08060d900bbc0800a2acc3c0002080591b02a5788028024ac8001e08002f90bf27480263b49b0006c7a5fa8000a7169ac006c449dfc0048080027703609c8282080649300040880b00806b05006d58804cb9ca00000e0ada1c00540833d9100007c806608255130000d0808a0800c73344c44801c49d5a40012737700000646cfd4006c091002f000024800c053ba4002cbfbb44000608008bf00506080f46e0778001a409634007808053470004e484140800b15005e0c801001f62c00860691c0000a08002951270ec800608000e306ab60808a080b047001a9481c47fbc0400ea082148d000a1080d8080103d006500802e0ebe9c00860a4c6cd000008806a08021c70496ec802006fefc007e0802e39000698801e0fef44000a084c48000c031ce000141ea07800b4080a673000190801c,
  0x6d54c00cc1f8c34016c080046302237481a00800b99013c3480060801a0300104080a201e044015602eb70004c2da2a8001e3e9b4400187d07fc003caf3cec0014080038b013444800606752004ce022b8c0034080048b0074648066081be5d0006f0804e080d73f0005f4801e115fc8001208050770003fc8080080073700b174808403ff5c01fe0800fa7013e70801239e62c005e01d6100012136cbc000c11085c009c0809efb00135c8014084024d0000448022d526d0000218eecc004618000070800059d7f88100420801997001eb480f00fd23c004a6f7b5800cc0802b1300751080d8080036d009ac080a808036110010d0803408008ad00a158803c33a05000720391140050080487900086c80340800269080030103681d006c3349a4007e2a0c3000680f5d8000820800833263ab48042582cd800320487cc00c4,
  0x387ebc00a008003fb003d2c812c0545c400260834ab9000268800a0858ca300015c80740819a4d00032c807601a2e000383a13f0000c064118002208006a10810848056098467b0000288004080e663002e2080320ab7b400820800305017028827c080055d4bd200829c08004eb0136888072023624006c08011831d25048142080010100dfc88050345d88001e080c8dd000a7c80d828fde400f60801003001970802408001a308001f700f7a900160800a99007dac803008001250116ac800c6b576400060eb4b800021163540058080275f029cdc80b6047a68000a0a68240138080e4e9000114822254b9d003060802ccf0010ec803802ce54007e080121d005b588006d6888c0028b534340002364b68003a08002510077c4802a08005bf1080f080625ce93c0028042e64003c08100f100567c8036080031d004cc8801a08000c508004cf01480d00160800ec322eb28809e,
  0x800971012094804008125650004d4807e0846fcf00018080c60814a2b0001bc80482bb8040012084fa090000c0832608013bb05389482f2080092f7918b0821808009d90479608036080017f28bcbc80160801de101df588008080013d01ad68800a08009fd6dec2480200806d2700197c805a0801df90018d080302b8a70002408050ed007208804c021ff0003804cb80003a080963d001014805a08009a94b66d8802008002411b0238800407d6d0003c140298004e08072cb00234c806014b26c00189bc4fc00423f5aa80020087398002a1f1fb400761abc38014a080010719b23481340bf2cc0370b98974000e080442301f19081ccb0c23800f008002ef0b575880a2049cd400080f877c000c1f27c400062f0da00016081857d00108c8092d70dd000060ba664007c0800049080011b042ffd00423f1668003201b19c004e185cf8004e,
  0xb6b4b0002e01d5a40008770e24001202c380003a080f21b000b64819208001bb03658880180c772800120f8f1c003808006a106a6348034080017506ffcc82de11bd0003600f40c000240990f800301073a8004e080006531d04480be08000130f61808012348aec000e03e2c00106080595d0027b4802c08002230187b480460800a93002790800c0805c0b0037c8805008006ad323f488054080a40f000170819808004d53de4c08076080179b00c8dc801e0808d0d00a9388012063c0c003c08011810992c480202358d400280801a4d04d5bc806608026f5027c60867a0831667000064801e08006833a14708018036a40003c0811767000818808a91edb4001608001fd03de18808a01ef84001e08000ad0800167014b99004206e004004a0f4ca0004218ccbc000c080502902b714801813c264004eb60318004808a2680082080743f007a7c8014,
  0x806c2b0002e880121f863c005a080c011002850808608000ef0800293012b5d004210888001e008174c50008c0809a080037100732c805016411400e4053bf400767d33b80078052a580012954204009c0800fa10011048006080e695002b20809e752734009608084130142788004086f983000030801e08000a34b99b48030080e8370007bc8062133d90000a0248dc00060803469012a5080c8080d6550001a080e406bc1800b40800af13a1450840e085557f0000dc801ca2c56400380f34f4004cb4e4fc00fc080483d004c44801e0801d89096720803e100001d339f1cc00427fd1400180802329001f8c809808013d5001c4c801c0802051029a0c800c0800727002c94800804b704002a0280e800461a1cfc00aa2039c800e2c6f1ec003c080116f00102c800c080ed2f00129c80120800f0703ea30800e3ac22c00280c555c0168d6f62c01b2,
  0x281e800080810097001678800608004c700447481cc08e2ded00006c80661448580044080096b0128c0800608000df0800137073bed002e08023c508c7a8800c0800139407c408008080059f0307f08066773ac4006c0696a400cc08005510235cc801207d15002040b3eb19000008810e0209b400d61e7b000200080092f0043008022080229f00662480020800a9f1d4688804008030c702d1f88024080001d08001eb68f97100182ac3c0003001cc2000ba080055700597c813804610401d4080d2a70001bc814c080b573007184803c05c7c4003c08006c508c014801248d9b800228c7c54003c0808cf30031a480d296472800243b8380013aa2ea6400b211a37800ea91fc5c003008006f7003bf4800208040db00e35080185716c0002a0fffdc001823672c001210352800120800373009b1480a208035bd0005b0805a08046c701071482e6025ef000e4,
  0x2056c00ee08bf0800183fa0f800c008001670a468880e027999801000800b89389298805a5f9d8401ac1bce24001c0801ce1001a0480126c5a000020080b46b00a64080121b20d4000604b4d0001e0811d770003a481da080387d0071e0844e0868d5500012c80e4092921d0000248024080006702b13480266dae18000c268d30000408000a36254b880b40800061079920802a029bbc004874202c007a0458380046158154010a12f4a8002208045f500042c806829617c00182a3a0c000a080031309bdf0801a154d8c000410df94005695c678002a2869b400a208064db003a308028080016708001bb00a381004408209690006b880a2083e8790004e482da080020900d50083b408009eb0a88b8800e080017b04724c81681dca44002408005bfd977048028083d07500003c807a86a3200010080017f047700807205d834002a,
  0x20544003c080150b001194809e080e5670003b880840821b4b0001408030097bd95000020808e0815ad9000b7c803c0800355080055d00945d003610bf60001e084b7e700011480f00804b490072e4825e080c88f0026e8800208000fb05c0cc80060210c800161aaa2c003c06938400204e1814003c26404c012c06831400a608000c7075ac8805452c1100398053f6000060697b40082080006b0de6f0800ea754bc001208041bd0529908022b3460c002c4c4684005401978400c409dd27b00000c8032080091d1290e08006685d5400cca21dd400e208000ef12ebc881d00eb358016c080009d138840c0208f7b00005e080079f01959c802c03158c00640800233017694800c5ae4240122833bd8007c0800683009ff0802a08000c702e11c802a08002a50f6d9880140805cbf000b008096083395300016c80a60803923000be8812e2e9a8c003c,
  0x80302900dfb4804e080157f0012f880a20804bf7019afc800a0800a810135c080186ad370003808073c10003e08216287bdc02580800b9300241c8010035784004e70c6980044103100001e457324002208003df0b6280c0540800aed0d60c880020385cc00302f23540078128bdc00187dcbcc0030146d4c003a0801e4f0eef8080fcb8e31801bc08005993794d0801a02f65c00ac01b32400020ed280000a0804b650006e480a4080d181000394801076260c01e0086798b00023480f0080555b002ed4804208003f500f960800e08006c500c95c80601bcd1c0046024888008608082df00023c8018080033701249c800c0804fbb000c94803a085de23000030832c0801a2f0a1f68801893e2580030021238016e080b3e1001ab480dc024f0c01fa100001d7625c0801008000c708001df02e0e1002a081534900015c80260803daf00cf808012080051b0038448070,
  0x8025b100155480260817437000d4081e00805aa900038080460c34bc003c080f65b00068480420801aab004a2880680805e7301d138811408013ed004400802e08f4e4002a080191b001f508024508d5800020801fb50047cc803632f9f8005e0801eef00885c8072080033b01fc3880120419c4001e172c08003e0800de51540848066080a4ff004f30801c2131c8001228eaec005c29cbcc00ac179574002429555400fc080102b005364807e0295c803a40800f0b2dcee08016068244006608056e7005e088114080692f000b4080680229300042032e4c0034080422f00e1e480422b7d0000140826f810001288024080da510029f080d013ce9002360800a310b369c80ae0802fdd00db0880e2c356c400ae085939f000048801408017d5001120803c08029ed00099880160b3ea4007e080149902f94083fc080135d007698801203c234002c08026c9000dc4800c,
  0x800443080045d0127a5000604bff000660823ec3000c5480080800425004fc4800a080017b0bf2208050080025111ff8080040800095551448801e05a354004e08134bf003ba080120801a030770c480662ab370000c4f654800d208064c9010d9480240802e850026ac808408008510ab27c80080800f5b012ee4803a08007bb17bc20804808002a50a3a7080200904f11000010804c08033a3078c78800e13a0d4006ccdf564008a8245f000427105f4010c080138b000f0c807a0804091021620860408010a30084d880f6080007f024c84812e0800c310161f0808808059f5004bc080240e8728000808008ef09ce38801608009430bc1cc804eaba3e0003e0cccd400123bfc00000a24549c0008aee41c002a08003ad03b3d88006d8b2340016080032b004830801e08004270085d4803c0803127005fdc804e080002f0800047485a0100605ec74000140d1978021c7316e003e40ccbc80046,
  0x39a52000540734c800a6080676f00c36c803c080844f0015fc80483fad7c0018080ce8f00435c800825459c004e0800c6d003c2880820802e5b03e01c822a080004f0800239032391000408028750056e880865df274001c0811501000a8c803002379c00500847c8700007c831c1868040324077ae4002008015052396b480b4080017b07af44801601a1f0001406882800060284b400062f34d0002e0816c4f0008ac80080c9304001808299e90000a480460828715000318805c6618d00036c9407c00dc0810b13001fbc8032031ef800a0043ba800c823d518003c083d71d000160800403bb08003c080007106ace08006080006d073cd4802008b32ab00001480300ae4e4005e0bb158001a6aee3c000a08001b702343080240800d690334f8800608333bb00012c804a08007ed65b6b881d4077fe003a8505e5002dc0bfe78005e,
  0x800709002cc4803c08072170004ec804aa2949001fe16621c0006080013d0531888118080080f003a9881ee081e8c004e734480001c08015cd073de8802a08004d50116948042a09c50002c0a2d38d000008808e43d754001e161040001a080002bd10fec80f408007c984a14c80081197bc011a0801f39008ba0812084e920000a6067bc0012aae6c800e40800257163da0805a5d1c14012c3302f4009208069d3006470804c708438000e24e8f40012080009d08000e51889d9003c0800209021c2080160803ae10630548092080004997ef50802a08007d300ab4c806408055b102fa8480420801d75000f30800e09e48c0052080181d07e6908072080aed1001314812e0f7d5003a20800d3d14a974822e082670010634ab5c0026063058004059e608006001d6b8002c422420003a0803eef05420480080800151072df4800a0812839001c088014,
  0x800c730012b08010080045d4a2710802a08afebb00003c802a0800c91027eb8800c552e1000f608019db096fb4837e0801003005ad88008023368006c01d7e00030091d36700004080a298290c0036080c36500013080ae080351d000f448006080191b02b8888060082f7b300011880460738fc006e50e60000e402bad8001608002ef228d8c80a475856c00240804ec101444c80463d3dd00044057b3800cc0802e1f008cb0800a08004e110cf44801e32088000240803be301dce8809008064c10011e8813e0819517001644811a08000ef0238f88044080357d0248608036080268104dfcc83c00805e07001e1c809c04fb14002212dae8005a0808131002e748092081ec7f0000a08034587238000c01dfa00018080c9bf000150801a7fae0c001202a38800a8083adf50002f882d40815ec5000420801a08083cb000334800408b995900005480ba080006d94de50804e76d5d4000c,
  0x80009d04e3a880da1b06940010080ec2900204c804a18a04000162ce71c004e020298001402b010012408055d90003d8802c082f443000350800c084016f0002a8803c08075eb0024e080160804555000444801e0808785000288801208012cd001194821208005b315095080dc0800025080006b094ae9002c08024cd004ca0806405ea28010a19312403fc88732c01622bd2b8000a08010f31d988c80080804ee900148480063173a8002808008bf009648801e02526c00b00370c400e40800a850267748048086104002e04a44800cc080041909a6208030524d0000143fd8e8004ccde3c0002c36fc88001c072ab00030213870000c080021d320b68800e05845400d60800071080008302163101be080038f08004eb00799500460924e43000048812601fcbc00de08017cb1211a080200801d210acfa08082080009508001f7043dad00622e623800640249f00020,
  0x33b7d800d2080037100c33c8020080010f019754806020ad24011405ce9c0306080251900478082340801741002ea880dc0818581001020800c16dbc8006c0800f535b33508006080004308005db04964540360800119ad66b8806c20d1e00032080246700fbcc8096080065b04f6f08136083514d0000b4801e3e3f28002a02b0ec001a0814f810018a080700800107138a8080543bad98001e0802f4100053480324ab37800100803f5f04030880b61f5ea40028080158300d86c802a787ae8001209ff01900000c80aa08493a5000250804c08018e5002dd8810408e836f000010802808085a5000660802404f5a800f00801a0501147881283e6cc80244081a8a3001860804e4e218401409925f4003c0c4335f000004812607c0c0010c0802ff9000528802a08013bb043194800608469e500004880560367c400060800d8d001a9080281764c00032080599902c3bc803001c1d4006a,
  0x8012292f2fc08012129f6401061166700012080847700060c84e206914801020800b47015d9c8090080014b080024b00ce3d0046080032925fab880420801ebb000e4c800e088229d0000e880060349040022da78b800680a07f85000008813c0627c000722dc93c00c803f62c00340803ba700486c8110080ba070045f480600aa84c00ba08073570033108012082c14300041c801c08009ad8a55d480189215c4007e0418980086080178d014d7c800a445e1800da0800283080062300e5b5012001ed84005208006470181b080300208500012080374f041d6c82180219ec01de084494d000060813208a001b00008481800801aab000b948038080015b08001cf04a0bd00701437b4000808009430211fc80160811f890000f0803e088317300003480100802e1900393c80aa080c27d006580800408e9a4100001880963b679c00662b7e8000bc080a075005ae8801e0812f4f000ecc801208119ed0003988028,
  0x8006bb0048d0800a08657470000b4801e080004392b9e0801404832800180801e0b03ffc8803c0801807004370805808001eb009ae0800c06a8a800780aed6801b608003d1080045500f1bd034a0f8338000608002bd0f11e4802208003df08007db0040690068081dcb70000b8824a01ff8c00c83a5734013e081f093000508803a080236b1005cc801e08017e112e418803608c6a6d000024802caebca400060801ab1000d8880d8081c5dd0009388058c86b68002a25c614004e0ca7e8003609599bb00000c800608009590017d0801408009a902c7e8804c08007ed0522908062080032b07fab481981069f401de0804e19000f6081040317a8002a1bd76c0148080309500062480c80f609400045f73240030080e2ff000a1480fc0893ac0092080fe9500536080be08a599b000084804208001c1080042700d261001e080144d004404801407bddc0004316a34000c08000650daa848002050a68000c,
  0x346ec80036080763d01819c801c0800551007044801808000ad02f25c800e080229f0f852880180800fb3052a4885ec080e68f0007e0800c0800115080011913fe49006808008ef00c628809408000a30800277042c9100080800067080028d06a901006c01c70800160803b2d036aec8012080050320e1b880c0080006b78c19880800802d7100fad8801e0a0a6c00047fd4b4002a081831f0000c08024044958000e08000c5311ac4804cd33e8400320804e3d003b60801608003f5036aa4803892b84400d20d59e000225fe5e400083ce68c0004080a12f000174801808195d1001104807e08009891a341880620801933010ec480069db0380024082bd2900008080120810979000694802a08001c1008a5882680800053293e98829c01fc0000c005a280026a0801d390398bc8016080e80005c19a2d8004cab5f10000c0854a19000078806c08064a300f840805a0800cfb15233481080801511059ff48002044fa80024,
  0x42694009a0800185413ee08014080011b187e58804c080044309cea0806609433dd000024803c08911e10000cc8434081f62700072482f21d769000240800c9500f4f88086059d5c001614abd0001e0800b2d0fd7f480121f35f000320804b4900b7148010089c99d0000fc801403bc140006080121f007e88805a0800f4d0026b480eaaf1ff00066474f8c000a08016bd25cfb0806c08014e7001db8800204b71c004e050af8006a08011272f5e8480920800b89002c6083a6985eb4004e08004e10c50e880140a369cf000010805848d3200032025e7c001809dd74001808303af0005bc80600800a63021c04800a08007c3050838810a52f81400465d80b803d4080071310d9c08022082bad10000cc80300805a9d006da480200801459181e64807e08007db005d20801cb17fc8001e066fcc003208000fb01fa9880220804283057324802a1296900026087f5c0006,
  0x80097703c590803c0800d1f01cc4880360bbb940048060eb40034078da4004208002a517505080240788280030020268003003e9b8002648a52c00060ab89000c4100013d0d987880140800c0b0017c080a008010e70735008012080118d002cdc800e0c5740002801cdd000142a215800fc0817e4500071080d8c733a00048a4f390017433c9880498067a4802c4081154f001d30800a51969c00980802f1100373c801c080489701d97c802a02d1e0002a085e23d000054800c0389940012858390002a8847540026095750002a0801c3d02cd5c812c07415c003608004cf1f5008800408006f102feb0804e082a0bf0001a48002090310003a080d0ff000744805a08011c500cfa880540810003001da08030080058f25cf80802401cb48000e0db8d400160809a130098708008080038f0058a08064059f280062,
  0x800d79002e2c802a08013810104e8806601c8b40038423ed401240800a3d01317c80800866b45000104800a8430f0003606af740026085119f000128804c0804229003d808188039e9000720800fbb002cbc814817439c00420800de5149c58800cb522a00002080bfad000bfc807e929920008e080e1f70008ac80680826c53000af480e28fba100200080035f024370812a025cec0032080082302ae68801c0800db701c44080929e8b8c005a0514a800a6080003b0800043051edd000c080cd250024248152080082180e8a08130a8378000ae08487e100036c81b008000fb020b5c80201e0cc40016080a9c1002a18807425f03000360228740018080065504fbf4802408005ad0902e4800a0800dfd00a8a880180650e800ce4c643c0028080bae30018cc801a0bb7d800180800e09011038801c080164501bfc081280804729011db08070050cd0046e080072700231c8302,
  0x5b6c4012679a2f0009402c088002602e574027644c810000418ffa8006e0edb3c007e080006708000950b3ff1002a2f489c0028080010108001c903710500ae0808db500da1080a86c3de0001a0800c5b05c644800a08368d10001f88060668ce8001e03f6e40030099940f00000c801a0822c802c2080042d0046ec81d60fa318000611f4a40048a5da74001cbf9604005c28ccf4003008000c1018ac480160802bf9002700808a0800e7d00297c80ccb8ce8400360485b80024084fd0b000060804465fa9800122474e4001208005fb380750801e044e7c002a2059400058439050006008005c940c23082300800c893e4610818417f53800560805ea50009a483f60800257037ed08198086cad50000a0800408000e33342d880cc0dc200001e0e61fc00420800c2500234080243b94a8000808069e300af888016,
  0x2ca6c00020da030001e0803a1500be248090064c34000c288764000c080023900a15c804810e8b400103b1a140030a1cab4005aaeeee00014080024b6ff088808212086400547f43dc0020da995c007e1f45f0001e08009894aa7cc800a08000670df980800e0804df9018134806a0d11f0000208084050002cc81ea294918022e080064d0a2e7c804a08412f700003880280800185014658800608000fb130f74800c08028310bd86482400810c9f00066c83ea2db400003208002e30062d4800a0800d8b0013388008126bd8001e6845a400363c05b0002e2a357c00500807b8b00320c803c0800c415f678c8022080169300eb088032134efc00a013074c00620800851141a908036762f2c0010080065500b7fc80541149fc012210001eb055cd88132080031d00a384801c7f9c7400063749d0000808048ef00ce808042,
  0x80067f009f8880180808e510003088006085b30d0001cc801c0213b400725de7c0021224370c031e08025b1078be0805208000b5035f7c8002058c88001c247f80000226898400120816723001b28800a080025f00e16c800c080011b09d5cc802c0c77e4000a099cc0001e667a3400360675a80314080004f03877081623b084c0114086a84300008c8004a8261c0018080ab01003d5c800602f64000141a7118005886a018002a080793f000edc80720801999000b7080383e0840009602ed5400ba0800e4b7453608124080c1c30003d8800c080008308003d70231c10006a5d50c004e03c6a8001a0800d2b03d36480a05dc084001852512c00de08016e50bd67880362e75a400080b9d387000004807810e64c001e099b30009c905e280034080007108001b7079b3101383a2d8002ba0803bd703d8ec844ecaf950001e,
  0x80029504f38084b0826fe00002082431300038c801c08009f50219e4802c0802b4b00391480120800223016168802422f7600084,
]

theorem S0 : RSFrame.seg 52065008000000 52065008998084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004514504014554540155514155544544555555015555545555545115555105555555155544545145555555555545555545555155545555555555555555555555155555144555555555555555555555155555555555555155545545555515145555555555515555551555555555555555555555555555555555555555555555555555555555555555515555555555545555555555555545555555555555545555555555555545555555555555555545555555555155551555554555555555555555555555555555155555155555555555554555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065007991808 0x0 D0 7554 = true := by decide +kernel

theorem F : RSFrame.finOK 52065008000000 52065009000000 52065008998084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004514504014554540155514155544544555555015555545555545115555105555555155544545145555555555545555545555155545555555555555555555555155555144555555555555555555555155555555555555155545545555515145555555555515555551555555555555555555555555555555555555555555555555555555555555555515555555555545555555555555545555555555555545555555555555545555555555555555545555555555155551555554555555555555555555555555555155555155555555555554555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065008 * 1000000 ≤ n → n < 52065009 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065008000000 52065007991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065008 <= b) (hhi : b < 52065009) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065008 52065009 RSData.cov b hb hlo hhi
