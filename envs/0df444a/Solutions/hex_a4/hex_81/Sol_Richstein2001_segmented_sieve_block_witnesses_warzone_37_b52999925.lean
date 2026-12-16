-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999925
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:56.38268+00:00
-- url     : https://prove2.me/submissions/c037fb23-c41c-4b3c-aedc-720824a6e0d0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999925. Every even n in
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
  0x2df65000760ee25400662df1f8001408f14b7000010804cc8aca800b60804223003b6c8012080675b0045888034db1c20005608006f700d9c4803401e12c006c055b9c001a0b8340001c0800821312a08801a08006fb014944806411951401a608005cb03afc080043454c8002408045ad009510807208014b708c0ac807e442410012046fe30016a11b034050e08510c50000608042080a4ad002c4c8002ca36d80034d08b70002c0803dab008ca8800a4e4f14002c0465ec001c0806cc7001e3c8008080024b0800713009fd5003c0800e27012404800408016bd06ecdc80020417e00064477468001a08003590099d4802a08045d9003b90806008001df007d9080600805bb1000890803c0a0e62700000880105695c8004812fa6800440800d0302bca0800a08002d700641480184452840006c18db0001e5f77ec00780800bb700d14c9636,
  0x8472310000988022ba0ec4001281b640004408003d7004238800698459c0076080247d0006c08020080055d013e808058080023901695080b0080e657003f5080c408021d700265880900800175080022d01a029069205df34002801b774005408001250251c48038a4cc5c00360800fad003cd0804caaf6b801220802add0790cc801c0800e1d00132c804a08029bf0052d8805a084f651000094802a080075517cf60801208003f1c1ff64802e0803b71000660800c0800d81040a88800c0811e91001290803225ad2c00100238bc004a65ff480016c40e0c0056080009d080044303d18100520efbbc00020213880012080080f023d7c80a2080ceb7000d30801e313264004e080478300bc38806c079540001809bd7db00001080100801139413d908054d69758000e02d73c068204618800f808136c7000bd880120800d8d0078dc810610be88003012dc98001e0800f5b01aa54800e,
  0x847995000214800c2000005c353b48022504d5000b405c268004e088fc0b0000e480788ced4c01e20903acb0000588112080032900f96c849208190a3001d708020080af1300041080f0080001f080004307661100303f8e900072080a745000b9c80520800b8d027d9881d45e728000080800151056f90800a45360c00189cd7dc002418c75c00020807e35001fa0803c0dcb88006008000891a7de88004085a35300006080443f1a38000a080042d00b43c809e0803277004888806a11e4ac005065d094003601c6e800164b96b4002010c6e400967187f000d208018fd001654801e08006410dcdb080065f90a403b809b76c04dcd9ac5c00285896bc002c0c061c00461ffde8002a0f0ce4001808000c78f44d48080080017f0b4a6c80820af68000320805f95002dd4800c4e5684001c0813a6b002de4808c081f58900038c8006,
  0x814b390008f0805e56570406da1fe4c0002808002410800313023071000614ac24003208002f90070008036084f571000184804c05e0d4004208001150db8e8801a0864d7d00006480460801a7b00a488808008f21800520802615016bfc81fe080015d01d9e8802c036dc0000608001190141a4802808000ad2132ac804a080007f0800137148191001208182e1000a04804e080008b047630802208020ef07baa4801e080cfc50014d080306aa670000c5039e800540bc79000200821bc5000f5080b4a5d598001e0800a6f00238c808404bd7c0060026bf4002a090749100005085d4080362301a0e88002080909d0009bc8018080fb2f0031048088080235307a85c8024a2bc6400140802405016e7c801c08000e501a7b4803e0800e21015220800402521800360852c9f000054803e080b659000eb0804e0802e7f0879ac80460806155004e188014255be000060ba4c81000004807208051c1007bd080820800e870159548050,
  0x95090800240813705000160806004a960003a50ef5c00240806989000324807e4bc04800320994f4003654e12800160940e0d00003c806608c760009c08029a7002f88801a080008b3c3b6c802e08087bb00589880125a516c001a81e000001007ba20003208002d723ce0480cc0803c85000fd4830a08002e3005fd083a80857331000180802a0800329021f848012c3c9d800600808b1300145880ce0807c19012764807005226c001e0270900014080a7b9000248801c080175d2a8370803e080a5fb0081a480420800a310199d08082215cf4002c06daa4001e08501c1000038802a0237c40012d0ac60000604edac004c03831c00b4083d499000054803c9477240008080010d08d844805a0800ac106eea8801665d75c0104080321507315c80181687540052b67e700036080062f060b04807408006fd005a14808a0800a9902c9c8809c,
  0x193c6800b602312c000a08000c70800283017fe90012328f44005cdbe0d400904c702405fe080044500579080c8041060004614343c000e0802b55000b98801c080011b06f900801e6c50ac0098b84e840100080b8070003cc803e04c0b8000a0801e070754a4800c023ed4000c080353300f504802c18e9ec000a978cd80036030834005c04e37400ae08008331631788072041a1c0082080b179000600805605a9a401240827cbb0003fc801e08145630000f080121eb49c002c08179fb00025c800675cd4800641aa780000e117914038a3ea43005100836b00010080022351e3708014062048001608007d306d3d480140801471265a3c809425a1fc00540801147001dac803608790af00004880180805f650010f880121497cc0002c41900002e0800161046fd4809c0801993000c54805a08000ef04ca288008,
  0x834a6500005080642a190800180c8298002c148f4000281115d0008c08008dd0211b8818c01d0c00030029c60002a03526c00302f0504001624e40000ec0975b801f288ce64016008000a7080023b015fcd005a080199701ee108008085a1df000040803c0800fb302219880480554d8003c07f940002a849cdc000c97f3540028085f55700006c801a05b450000a24d9d4001401f6e40166081799b000558803603c7ec01fa028e98004013a4d800122072f4001e0221280014253be0007c08005fb009378806c08009552a1f50817408000b308000f1606259006c0800c91024510846a2af824003c0800971118a248024299dc4001e35b280004203719c00a608004eb014190801e08018b90e26bc8020bbcf5400461a5038000608077e1018924801a04eb0800060972477000014803a,
  0x6e5ca403bc069f4c00c606efc000280eb950001e6f519c000608000c508002d70d3d5900141b7d0000720801cb700b294801e0801e71000b20802a0800fd103b3ec800a0802ecd057e88802408005db048f30803e03f49c003a0800bcb00c6c0804e080b66f006714803e05a118007008000b308000c103e3b904ac08003b901f07080100803cf7017f10806008016d301b2108014080d8ad002e188004085e84f000060802401b468000e1e76c400420806b2d000b688034cefc10002a11535c002608e99570000108094080289f0035e881520800c5b002b4c81c6080a135001a88803867f3e80048404098005808003a11461488018061f68002002486800780802e370118b8807e055d84001828153c0006a66b70007008000fb08002a107593100140802b3105f19880be08018070140c48078daa144001e080095f00cd20817a3e817c0096080028d08005990133810144d74dc80074,
  0x80236b01506c805002e90c001608000590726f080e4d971a801da080030524e55c8002080017b08002a1010e1100420ab694005a08006b9143548800c0b23c0000a08001b100f324802608010c9003b60801201be5c0066080316700d3908046080079f0893648134025b640048458a1c017e08018e504635080bc080cb630020a880188986580028080062300e77881b80804eaf000598803603a15c0054080003d0bb3e48070b8c2e4001e0800557006df880264ad0a4009c080228501719480420804dfb00083080ee08027770b121c80c63d60f800e4d512600020080089f07e4a0804e0eeec4001e04c138016008003290fd9f8802604db7c01440807dbd0135ac80c4534b7c00ea6d6bd80056561aac008818d8e40012080676f0064688002325bd4009c092dd710000148022080035901bf4880e008ba4801ba08001eb166ee480a4b9dd84007c,
  0x2746000367869340046712608001e08003fd011f34805066a90c0004adb20c000646ccc800720802a6d091d4c800c08011c5001494802408001d33040bc80080f69ec0088083e8bb000084804208014d509c9f080980801ee30f72e080340800aa90094f880500801369005e58804c08002f5005a00804e08017c90014c4802a08297b50000f080080801bef0c3700802208295430001d480243af52400d23d1550001e0253bc002408002e3024864805a1fb708001a222acc007c856a1c000e08027d1007390800a080015b00d31480364ea7d0015e109b7401549341f40006024de00036080370102daec8032082179d0000d0805a0208fc02560800095233f70806608018c1000aec80ec277ab401ec16dc4400b80e709c0018316a4c000c08003d71383b480d4aa6d0400a80800b1500f85c800408145d9000edc806c080b885003fcc8024,
  0x1ba6f8001247c304001802244c0044080016f012b44804c0e2c44002408008bf03054c80320b5c987000008801804e328002e080156b0096fc801a0804b590027888070080091d03fd98805c84e380002e0800841047f0480362736a8003008016250c9cd8801a044f8c0042696f20009c08014bd0faf7880ee08004a909ecc4807e131b5000360fabfc003c08000c50fba84801808034d3001ddc80027594880024080020b0086b0803028ee30051008000e307c9d080d80801f91057d0081c0200280001e080004f24b2d480246f173400141d98c400100811cb3000fb4800c0800a932b2b34809c5dc7a4000e0224f8000a080062f71034c80b61127f8005e089af87000084804a2f975800783af538001c04d2b0004a080792500293c813e022fc00084084efd100008880c40800ed1002a30823c080075701f52880b4080029308005930087710318,
  0x9629000a0080073706a530801a37760c0048b56bf4003a080002f080008b5a52f901ce2cd18c001a14ea08006abd5c640024080001708002dd2b785d00e6080029501cc008058090b34900003080fe06a8bc005a0800c951bce60817408009ef00699880b431e49000220800c2f1f0ddc8036080926b00cf6080124d18f4002c08003d1027c44802ec3c198000858ab28000a0801471143e1480143c412c02523809f803341a45d000267359c401ea080017f063e70802c080037104d108803a0453fc000608de29500001880024e8234000aaea9200096084570700003c80902190fc000e080008b03cf5880100804fbb0023b8809c080039704dee0800e0804efb003d94800a6756f000240801d390333d8801e080810500936c806208004c105a18880540812cd9001a8081200ab2c000f0080025103bf6081201896e002ca288e3c03a008065c502394c802a,
  0x161880009c08490150000a880902883d80014081e19900020082320807a57009b64801402b64c003a25a10002de081b817000dcc800608034a5000c28800a0829b4b0006e48018080028301f494803806fd64002e02254800447122200016080041b487fd48038080303b0028b48004080155f0094bc805657c29002da080564b00120c821208003cb0085e88064080080f1ef0f080440801127005038800c07a9900004080191b02d7c8801401fb20004e0c7154000a030ab00006095cc40072d7694000441d585800360e55a400a6b86500020c0803aa5000dd8805a08c346d00004c807218d9700028082df8f0003008006080316103f774804a0876bcd000020800601f3e400100800fa302d03c807a08044d7003f40801208000f100f8d480120b89b800100a36c8005a082d2db0002648072080795d000540801e08023c500393c81a09d276c014a,
  0x804d27002b14800608037f70009908030b25e7000023b3014002280f5c8002a504a74003602cce8001e0807dbf00081c80a8080007f02975480329f0e78003c0800e1701c40080340800a570e60b88024080004faaf55080200811645004070800a0f65c400140f27940030087b0a10000648136080728f000348803c0801b73001d1080780808d410001e08098080051102725082ec35a31800180800907006be8806e08000e9080023b03917d003c592454003615d88800820820aa90004bc8036080071300b1d8804802c6e8003208000fb08002770c593d00181d4d9403de0381680016108d44001408f4181000064808e1f2468005008006d322329880b406f62000be88e5ac00080824ee90002bc800a03da400012a10604001a35073800460800dcd003aa48146080138107b250822e775cdc0052aba590002c08002692928f8800a01d0dc0072,
  0x1d0040044ce20fc005e7aa258006e08005b30c8704801c39a9ec0012034f80003c080107b001158803e19edf400788f85640016080603701f41080120800a8b13a76c801e140e5000304352100008025a60010808006cd018910807848e5a001ba9fde9c033e08006550037708010062610003608244f70007ec82ea08032750043d0805408079670010d8809a08008c304782c803c7830b4000c08001076eb734800c08004eb0216848044083cec30000648028080268f0006548078080205f03d3ec800e04a528008a326b7c006008001a508001cf00bb25002208003a90646b0806e0801b2f013324801c080305b001b6c800c099984005608001a300bc788016376e3c00360800989003120802c08015c500c4588072d1037400d208018550081808240080022d07360085ca080096b38d8e480040802669001e548054080335f0035c4803606c7b00044080159b000c088076,
  0xec8e0004209bb2c00020ae548000608343bd0000ec8070be73dc00180802197007cbc80120d318800b408d5d0005a01d4b4003e053ec004c00801e0b104dc080180800f2900bf10802408000a3080015b056479005c0809c2300911080a8d0d2c000280817035000e10801208031270041f480200807f15008aac8078080023b0099348066168470004820ad40018a07aafc00f208002cf4102a8800408001c90800265054fc1009683996400540800607003324800e08015f7001070801e081875d0000f4801c04c914000e08115b1001c40809a0800fad0f284481940ca1f5b000004837c08027c102b644802606fe20006a080b855003594804808003a92860a4803c0801f7b00dc8c803c080038b0e838c808a1c0758003206de140016a75008001401bd0000e449677803301983080024067390003017fad000240419c800587a0478001e,
  0x800f290026ec84e408017950068dc80080800d7954d9248024080a7e30001b4802a08000b501c3408012080029305500c806008335b900021480c4a342ec00de08031730030188006080b1b9001884801a3060c8002e080035512d89c801409cab37000014801246e8f00016080041b0139d4804e0800e574206d88068082fb3d0000688046080944b0002c4801e0801f7502ee3080d408002c500cf98800420bce000180218d0002a0406a4001e5d5fa00018080006704d190800608019a3013b0c806c2de3dc000c08005991cd274828a0800dab01eda0866c080011929f4b880780828363000238800c0801cf90323c080040807a8004a080173303bbac807008025010019148032039da0001c143ec8001808061f10015a880123f788400360844e810000d8804e7ebf040006088b6070000c0807e4f2da400380b9654002a08017bf037e80801008003a105f2208036080285b0adf1c801e1763e8000c,
  0x808e8d0018f0800e08148fd000a9c800c1f0acc005257ed18002008004a9010808801c020280000c07afb80024123ea0004406cc6800400eb968000c5a6000000e0d6b2c00100801393000f548152081ec9b0000e0800a0a27d4067e08d0937000030825e08001eb024b94800e04043800103360a8001e06b904000c080010f02073c80b0080263f0052ac800a0800cf1037bf080360801b47000f6c80440802ed3001aa4801e080692f0159a080120836dd900031c802419826c001e01ae480042080150b00b5cc80040882ed9000054807e1000007080002ba9b871000208008210234d4803c04016c005a0800fd30070c08048560f30004208064430034948016080016f3c19808014025e38002408001f700f8b080220800c61052b6c8042067d28009808313550004d8801e0808be1001964805a1efd48005a022c7c005405140c007661b1e001d6,
  0x801421004d70805601f5ac00040383ac00060808851000d508006080061f1f926c800813f8ec002e0800d4f69f1c8801e0802f7d04fc8c804206fc4800660800e2f19f5cc80060800185113e2080a412b378015a080dc9f0045cc8056080045d64ed8880a808001a500b4888210080003b33605880ac0800f530b31908350080fb7d00235081b0080024100d49080be0913a400067fccc80002080b0cb0077ec809a7771b0004e0822bbf000084803003654c0036080050304c098802623ec4c000a080c9530008b880120802149000a8c800c081c8af0001148026080041b0deda080c0080043f0042208084042008000408021d7000f30801409333800221c8204004208000ad10ede0809608004b100bd6c803e0e1c58010c08028970092a081fa05548c0184100002521ce34802408000b308003b90664bd04768b46b000188b19000012609af40042027788000c0808477005b4080b8,
  0x139c44001408462050000348022c698e8005c080181d004c4080a008011c3030c00802a0865c510000848006080092b032220809608082b1009cb480420800da30106b0806c09577802d0022f6802a801d7380006027064004208004191af7f8800604dd14005e6348f00038040060003408047a50034c880026bd88c006c1e532c0006271d30005e08000c1014ae4817008004bd07cde4805e0822b4700019880440800053080016f030f11007001de5000320800067080006d04a65d000a04b2e800360805171039bc480aa053c48007e44e004000a0802c23000a6880140465e0006a08091c100378c80b60e01e0017201a54403c20800d03016fe88004082eb4300033080f042f8d0000c080006708dd388008080aee90001d8822691980c001408233fb0004ac807e01b578007c01b540001408016a9003ce880165f247c00b66c13000088,
  0x8043250270fc801a0d106000b4262c58000c08006071683a0800a6e2f74003c7b85bc005a0846345000060802a080021d01f9d480367eae60000c08000e3017868801e197184006e087063d000050817e2344740044489e8c0172080059f080064d003f49028e08003ad05cab48186080e80100012080540803c5300181880022eb9a400120b6fb000f60800d2d0042dc81cc15008400260804e6703d34080100a8d200050d3d080001608004e1315b64803608004a3055a5880082e37d8003008000bf08000fb06a3d90004080106902dbd0801808003b3017940800e08039ef001724802e080071306c58880360800cbb00309c80c6200df0000e22b55401bcb911c4009c0e67c400420800bdd10798080281df1f0003e0800e3507cdb480780800161075ac482380800137067e6c8104080017b076b4c80520816b7d002358801a0806fe900023c800a0875e83000060807808000471fcad08006,
  0x89a2400427f67a00002084a8c70000f480240304b4000a080048b063fc0803221161c00ae7b6980030a8a96840020082800d000bbc804c3679d4002c900dfc001016134c003808000890869b4807c080020b04bc0c8014d0a2cc038a0801f9701ffa88060080028d05228880820800449d90c748050080067906f554802208016250222f080d8080102b0018608012080c325000984806e1551a00016081b4690003fc805c0be394005a08009ef001b88800a8fd6240012080007102b2f0802603147400460849b49000138800c080001f080002f378661000c085c899000108807ecdbaec000e0801d3f00b0f08048088b38d0000e0810e070334025208039950039a08154080004f07ac28800c0800751083d608134142718010802bc5800e40800f311802e0803008000e57c14808022080181320c4b4802404953c00900806d9301d8a480560801ea10b0b188060d2ad68000a,
  0x8ab09d000068804e0801ca5002adc80940805197015edc800e0219c8002408031ed0043d0800a01f0a4004801d0ac00020865cff00003880060803ec3001fcc800a21e41800120c6d74001a0352d0004c1db0c800120801475006d44800e3f25d800dc18618001aa5aa9a40038a5bc540012107bb80084073ab000a0048e10000e080260500433483480386d400360809a910013488010149f28000605421c003c0800f5302ed1c80422869500018080035504eae080bc08004a9071ac880c644134400b80c2154008c56a28c0024080017508b90c803a080931f00118880144743d0003402a0a8001403016000b408000979f52b8803a32cfac001805d18c01a408133e70007a4818608059f5000a8081fe1f4bec012c086638b0001bc80085c2204004008069c50027b4801a04ac180022,
  0x8fb1f5000010801258fbec003c081090300132480de2aa108044408043b5006c508036896a1400040807e610006e4803024be2c003c080e5450076d4806c0213b4001a11e6b8010c08000ad07f3e08042080348105eb84802a08056ad003d6880622c896c01da0806c2b000cb08028081f7ad000300803c32e2d8007a08004cf0707cc804002f034009807015c000c08042890004e48034080161501b72c8006ac3ed8005c0252a0003a08005f301881c804ab51608001c080359900ada08006099f50100000c803e0800d810050c880180c8a5800104e25c8000c08009a9032850803c27c8280060200298000e08000e900f5fc800605ac7000dc1b1cf8004871ab880260359a8801f0096eb800ea2700fc03b6269c18005e48e154002001e97c0040072fe4005c35f76400460800b6f07bc788068,
  0x800edb100a9480ba25f218004a0a4b240190080075701c6bc83c20800b5d02fef0802808025b10160208060022560007a08010a3001fb48016532380006008005952cb8c080200812dd3000980801c08188830001688032ac15340096080042d319f488040081825d0000a88012969a8c002a080c56f002640801a62b54c0070292f2c009602298000a2080050300fa2c82b80808b0700d764800205bc88000c08001b102f87080360800d870a220c82be198548029e0800095080011914319d00020b9af8001e01c67c0010080df5b001b0c80200800683045de48034265dac00300802f7502b3a480cc08000c501f5e48026080161b0074c08042a44e14005439e9fc006408003a100a8548026080166f017c008016080f1150017dc800c08321c500018c802608108170001708060d84f7000820c1c74006e080170002806cd800078089104300003081a008003a9a70e108030,
  0x80050b0ccccc80480fa464011a080220f00ab488006020ae4000806aa2400060533b000060801e25004de480724885c000040802203043848800e7cb5fc001e087ff0f000020800c0802e9300ef78804e0811be1002af480ba10cdf8002a080bc33001d248052080454901fd40802017770000b8080051b0036f08138237c6000c8080ab5b000af08180088610001c0800f7f00f3d8802669fdfc006408026cb10208482465843e802cc0801223019a60804c03ee98003602685c013a088c0e9000068803a08000110e4e1c8032080038b33e5f08066080067f0c19548048064bbc002e9b4fd8009e0c693400de117e2000d0080058f002b8080d401bd78003408000950c4a10802a0819865001ddc803c080074f00554480a40804f49004ab4800a392e68005a08086870007d4802408223d900008481dca926bc0126080006b080009d0404d900720801b6b000f7c8004,
  0x803805019ae08010027180004a025c7c000a13900800360c36e4003c081590100266480a803e3dc000c072b04005c08017f3000d94806c01df0c0034080010d03d9ec807208000130800167378511043208073e7000d148024a28de4003829b4e400be3c91f8001a8a8fa40030080477d000bfc80a208303070001408366187e64000c08013910067e480160803c97000750801408058c1002f48806a0800305080058f00fdd5001e08002951641a880ae080f67900167480ae0b9c40002a0fb2d4007a13ad2800120801d6910787c804008020e700183c80080ce6b400120800b998d63a0803a080015108002e30501e500240803f67028e3c8014123b8c00760804fa90030f0807820f2e00048082d6fb000150802c2cd6b80142080b8270031ec80542b93bc05dc023ebc00ae063d6800204ff5880058c879d8008c08013bb0bd550801e01fda400ac,
  0x80014b2545188106080f3d70000fc80d208008ad00424880020800bfb001bf4802e2978b8005408005ab0a248080080847935000070800c08008c3059758803008004cd6c5378801e39b1dc004608016bd000f9080fc21f078006006cf4801760800e270014e4803c0806d5d0055c480c411196c03ba08021b507ae088194b970100018064840004c0d0068001408000f1080010d341601000408000a3080015d06be09001e080a24001e080103f00108080063c18fc005c01bddc004e0800061140a2080460482ac015e0841a2b000038803c0800b8900b660800c0800c6d002008804e6f15c400040800097085b0c80662e0a8800260800a93002fcc80120801997006ec88016b44aac00020802b6d002e28805e05b884005c0800f5300251c81d408310b10000ac848408099d700132c80241a778c00144959940070080082306d02c802613b118001c399b400038d78f300018,
  0x797c34001208003df006930806c08015c101c9088078080067f1ddcd8806208021dd0a54dc80160924780018a258f8001208001cd0a22dc817a080092b0bd6f081d05a6e3001840801105480a68806e080d1ff000364803a08005d1004998801e0800463008d54802608776c900007081aa08140990017b4812c18d96c0064362304005402f3ac00020b2ed0004080b170002408212d500007880aa5325640012034f100064053bc800147d4f20011a0800ae7006c3480580800c6d070e0c85420800a97bc44488024080009d0800151253c31000a0a6be4000e9ab700002801ca10001a08340ed000244808205dc78002a080a80b003f3c800c0206c4005002db0c002ea830900050271af000040800067080020b0290e9009c0801d87000c30804855b8a00024abf0d8003c89ffa00066080021d02a33c80320801163315010801822eb800024,
  0x6d4848009605e36400100777fc008a056208003001b8280026082bb070005cc800c01fb94012a08014d501704083020803ae102575c8016080038fbb8a5081ac1a54d801120e003400122337f0011a9c0864000c096bab500000c80440805d1700794c801e08002770211a080e80801da70f5fd081cab56b7c001c0800829029b4480780542f4000e080033708f288801e080013300e50c801c5951f40026776168007208005a704e20c801c08044ad01acdc8014080166f000af48558128054001821e9740072019f3000040643080008512f980048080263b00065880480842349000068801c46a400001a9dbf8c00d85cf5fc00460852cf3000090802408004bd0244c8802a0801aff05333480421a6e5001640800e714e4018800a080cb1700066c800e0d551800060811179000184801e080582b0231d080d810888000d6,
  0x8009493e862c80a8080150b00b0c4802402f1540032082b8470004e8804c01bf30003208280990000dc81602658fc01701cc51400660e1a40002e084054000e1a58f80034080048b967f2080960834df900006c80080e70ec00286fadf4001e01a778003e08f5dc002208322b5000648802ad7760c0018188a0c003c09bdb3d00000c801808001bb02318480b40800935af1a0c80420d464000e062f800011e082d7250003cc84220800823007b80803c334888001208000bf0800119245a2d003a08012290017d080363368c4003838a854000a02dd80003c2664a800c20804bb3007e4c82ee1a1c6800be0800aab681aa48020080002f0800049bc572d001808003b902c0b4800a1b88f8004a08006b9410d8c801e080b939000d88801047a168004809292800660800a6302e04480300800bf5037c4480120806a3d000c18800c08048190012c08044,
  0x800a75046be8806a08340c900018c8018385fbc0060080277f035cac80620406c0000c08196610011c8801e080364d001a24802e78a410000251ccbc004c44a6cc00480800301060b1c802008005090123c4802a2f03b000280bb200003808151b50007d0800a080a1fb00bf7c81e04b0744046e080096b055b6080560802969019fdc80ee071e38001eca4814009608032b30833d0800e080015d010e1c8034081427f0000cc803208008db03456880361507b40070080017f01098c8008080f269002fb4803c0617bc00480d6de4005a086fb000e408035c30447b88036300b2c00300937921000014802a05ee38002a08037c9000a848076465d3800021556a4001e4585b8002e11bd0400aa0801b9d016648800a02978400480d62fc0008080071fb3340480123ee60005a0080024b009f4080220f3d44001a08069f70007e88052,
  0x80043f0295a4817008021b300079c81ba5924a0021e04aa44000a080097101b57080120577740026080008303f9208004084d1b50001f88056089770f00002c80400e477400b608003b9006440c02e0803b4500227480bc08024f700358c80040805aa300162c80c8080606b0009f480840800b1105d1dc80226ee5a800029df594000a080332b002670813e3ab96c009260dcf000f09b62d0015a0805e8b003a5c809e0dee8000600805a3b002a408022c82e6c002c08000532abdbc80465dcee800f2082e1ff0003dc8072084795100013081aa08116fb00034c80a016275c001e045000008c0efd3800220803941016434802c0ce2c400280392ac008c080150507892c81cc080013301ad0c803c03435c00ec1cf0c400880807b3700207c80061708e00030080023b21b2808020274ac00598080810d00f9908020055a900090080317f0021b080b4,
  0x83fb57000374801064c3d400fc080002f05cae4800c01b8f4002008226f1000854804e08026290249d08138c13420006a0840b3d00021c80080800a6f00eb9c805411d68c013889ec4c041e080074b00da88800e080c31300047c801c080191503744c80180821bcf0001748012080015189bb00802a02a63c00a8042cb403bc9e309c001608494770000788014582eb000a20c508c001c083b84b00003c800c029dcc00b647de50003c08099910062a8802e054c54001408000fb15bfe4801615e0b80026113a8c0018082460500095c8040080815900257480021b032800460815c8b00029480660802cff06b310801e08001070a3cec808a08003350056408080080062b0359c080640b8728004a0801f910084dc813c080676f010d7c81c80803cbf0030cc818230e198000a06156c000218c640000ccea3b8004c27795000ea0802e5b04014c8024,
  0xae7bc007e02604000181399b0000c036be80006100006d2477dc8014080055708a4e4801c0800f0d0036e4802a080be15000ac8805a0802dc508361c8108080fd51002ba4808029d854000c08014710a48548006251e30003c1d8418002208005ab06801c801225095000268e669c000c08027b9009d6480a635b440018c08021c7002b6880c6085fc6b0002348042080159110c33880060ef3040006a4f880006e0803ec500547480660342f8004208110870035cc8006677d88003c080227f02bdf080780800e1d009220803c039a28004225f4540186080102b003db8808e04a0dc000608044d700057081ce0800b2901dc7c8350080a7fb00047c81540800cc700e37c800e08084230008b0802a08033830011ec80724dd1d800f4080121d0154b080480801fbb0eee0080143eaf88001c0848671000120802008006a3015f20807e080468d03b86c80820513600002,
  0x191628001467a230001e086eaf700002c806a08193f10012c0812003fa800042080046918650480180800fa700228c8068080052927f4f4804608004bd0292b080740815b4100060880643db0c0006e0801c810cc4dc813203d78000960803c1701f9fc849c08003470043ec8012080040900577880140801de1004250804203b084002208004cd08c0588092249f4401d8080005908002a506dd1d002c2ff294006a03ec880066080004704e32480e40821d0f00012c8036080a4c5006c78801806400800020206fc00480816a770000ac80c608020ff0538b880400805ced008f88800e56a97c002208004cf015ee880240808fb70008d08068690ec00078dcc51000c4080037737a4a8806e1b9f7403e401dd0401c2080028d08abe0800408016d90041588006d9a6c400120813fbd00073880060801a051d47bc80200958cbf000014804808021850161e483a008002570ea114801819398c0030,
  0x8010730021ac801e45a948003c100005905fa508012080158300f4048082852dc800140802501002860805a1e70cc00880802c6904701c80e4080068500255c8032085295b0000b0802408001991fa39880840876c5b0000a0800408255a90001f8800e080a05700edac801edc35400060080045515620084de376dc40216058578004e0ec58c00203241e40006b4f190006c084854d0002988004021f900006080321501c374801a162250004eba241400a228b490002e08a8f40054080c317000fcc8042080267b00061880300a8a0800060804043039bf4800623b950004a080181307409c80ba0802419016198801808038a7024d48818c08003f500a460803c21f63801a80802803003b2881a008026c3079e2883f008033410043288064080018d06b550801a08583400063038b00022376b0c00300801d890018b4800876bd1c0016da4870000c,
  0x8013ed009bc084d423eaa8000cb08600001603e04c001e08a1ec90000188012123c84003208006d9055870808201a8ec0066080025f035040802a081fad500011480300a284c0014521dac00640824a51000504801e0800b51007c20801408027170015888058027ee80044480000208000837cf28140342f0f580200080062f00285880c608002394f51dc80220805a0d002c5880544f4820004a080246700169c804608002c504c800800c0800949001848801801b43800023b71940058080090700a7348066080051500c468800c037ce0000808005770172f08016080e4f5006a74807811346c01b00811d310011ac840e08b0080038150118001e0800de700316c802408005650800641004e650096098678005a0d7504003a08000c508003d102c37100067cc95c02821784a000a2081b00b000e94801408106550004ac801608092e7001098806e9f434c00040a227c0020,
  0x2d3f70004008000b506ca50801e0806cb300033c80380c628c004625186800125e40dc001e0800529002fb8803c08002830beb00800c080009508000ad0ac789008c42b17000f40800e170d975880bc54593000062f02b4001802011400520912f0022208004b1005244803e3dcc900016080204d0c630c800e26bd680006080015102c8c4809c2000005db1234801c08380b10002ac804201ced80290020788031601d93400cc080006d080079f0323950014080315d0691c4803684a790000a080048b00b034806808006c520959480780800b1b002434801c0800047213dec802608010c10191f8801808004b17ef77880840802a730017808004080062b1bf588807a022d6c01082bf30c005a321ec0002e08001df008214807a0d0670000a08002f9785f1c801e0801fe1003720805a0800115045ef480120800e6b028b188080080eb31001da88016080111501c1c480840afe8400aa,
  0x8434c90000708004081c03d000e58800c08174c50019b0804210db8c001e080002f09ebb0808c081930f000118807c08003f1004f20800664a1cc003208a252f000050800c049a18000604ca74004853e6fc007c01da3c00da080014b01a410801e080011b010b64820e291fd8022208029e900126c815c080061f00d014806e0810523001ee080160febd4002608046450004a8804e083643d00008c81364c31a0029c0277a8000c235370000a0f2ae4002608099d700281080781b4a800004080011b0fc348801208006c5291594800e0804289009188801c080370301e600803203484c001c0803a31000fb4803628765800080833bb10000b88060046c4800341377c00008080195b10ecb0809a3f12fc001a0802be70155d88216b79244016808003296c7f84808208035b700568880980801acf004958841805cc280060080025f082f68812225a4dc002a,
  0x8006a3024b948032319958002a2adaa4005208002e32a6f60800e0bf1d40052080032b00a6e0803c02938800300982baf000018805408007f7343b608032080077900691c80100801d7b0018e4802a024f18000ca5b2b000c008d34db000030810405cdb8000a08005c90066b4853008010850011ec813603bc28008406fa800038dcf19000220291b4003008a024002608004b10064a0801e0805beb01cf8480dc0800b51067fd48008094b68d00003480a2071228006408002cf0101d0800808001fd00d30080429a329400240800419cd1e64802a05bee0000c0802543005df8801008006534fd05880660584f400060802a890826b0801e08008bf0ae1d4801419a1dc007e080146f007b50804e08071cb00527c80de0807aa500029885383b7b580170080031364fa18802201deec00483f2d9c000608006cd1224d8808cbaf310007608000b3022d6480aa,
  0x3a5f440028c6ac44006c26df54000208004a30079a0800a0803d73005b7480d2132a38016e082a74900048c82666178c000960858a0b00007c8016080493d02086880ec08742e500005080129151e401302d45cc0008080dc27000424806c0850c6900031c801605a9d800080802a1d014eb8809a0800cf7001f1480601e8904002a083f4310001e080f808009ad00427081c203c9640006090ca00006081a7e5000b5480a0081e6d9000d5c805a08001a303a020805428cf6800066d4a0c004e20c07000b6080011500dcb4801e03518803d89aa8180240183008003a02f7cc007803ff6c00603800003c03ea480060801bef02cda8800c0803901004e3080209d9510001c23c11800260800ce30021ac808e096cf000c00800e7507acd080e408ad25b00001880480800fe909f55880300301f80006095604000208018ad03e8288046,
  0x3cbea401204bfce400140906cfd000014803c33ff040012059048003c080b5ff0007c08096090574900001c81920800185017930805e0dbb7c00301e687c041008079cd00c14c808a0800443d7d3e080280800287058a70800c0801147088cf8802a38a894001806935400c2080490d01e590801c0818a490025f880140275b0010c0813c21002208803e470cfc0036649310006408058270275b8802401b6c0000c04fba8001eb88ffc004e203730015c08072190003a8801a273434003cb91e6c001c0fab2400740c77d930000048016080002b08001c113c0e1006c08003a100bef88002080b747002cec804808004e10418648042bf4e300114032e5801c008005110131b8802a0aade0500000c81460800355004da880665bdf44001c080044901f19480140801c331689c4804e051260016e0863cbb0000a4811e080baa1005c58802a08000e30265148014,
  0x6da2c01f0774c9c007e080efdb000210801a077ccc004877b63c005208014e3004248801a03657400ae0821c6d000728800a7f71cc00f00a7885b00000c82c602f9a8010c080002f2730c080261608640034038304002408003ad08003d101b9fd005602c2d8006c08005db05f9c08024722a58000c0a05a00018080042534441080880808eeb001fe0801e0825caf0000b4804abff9300184c3d66802be08022db02accc800608019b10486c0801209459c000e2fb600001e0868a55000124803cb1cb9c00120801ae30008988036456a9400220803029001188804a0807d5300fcc4806403180c03900803c2900fa748180c8c19c00ea0810480020080046300a62880120a6064000608013f30ea9688018bfe498002a0800c6100b18c809c0965c4d0000148028080006d09888c801e08003e5008bb08008080940900076080de0806e290029a48034,
  0x8005170f938080f008001bb00b0e081a871049000f60f6c8400ae08027a7023d78801802ad9800320dd654000c080006b080055d07966d001604cbf0006201fff400ee0822f370007b080540808ba90052c88008647e18001c08028c10d4ca080aa080ff1d000e6c801e08002a5078b308034080187f03c7f880aa0801625004de4800c081b487001394802e080062f09cba0802408017770256c88074060590007808203b300064080b2099e31f0000248212082b8f10005a8805a0817cdd0000ec807e08013af039ce88088080325d0017e8804a080041901be4485fa080103d005630801008006fb07d550800c85eb2800300805f5d025d28804e0800137318e4c800e08008db6fd8a0802e02163c002a219d5000540800c2f02e1b880420805a2f00b2d4805a0800821026430800c0805b97002b388044080092501a270800a0801d4b08a5ac80302b6e6c00020800da3001838803c038680000a080003d0e8224801208009fd002ce8800e,
  0x20df00120028d100006080a9870007d4805a080144d0c82b0800e080bb5b000bbc804808005a708009230029cd004808001eb0511b480b4080044318193c81b0264a0c015a0e3f5800bc0802417001a00800c01fb58001608004630c96cc80120814e13002aa8802c214f4000960840ccf00007c80640800373080061f006b4d003c02d7a4005608005111ebba880a00800107080045d0101590048081c1390001f882c604f6fc01660800241b6580080540801795002208806008057c500caf8808c089f80001c0801231105198800222f75400340818e33000f6c802603a7f00082058494001408000354af18c800a2fc010004e0801b250360b48020080022d7e2354801e08007cd874808801c0800115604200805606344c01d408001df01a3d4805a3d34f801140680f0002e08005510260f4801e062a7800ce0830c1100008c804813af8c0088080d7210004bc80020800593223148800a08041350003848032,
  0xc75764000408000ad11d09c80aa080004308002690367d10162080c839003c94800c041dbc0028080013906bd0c802c080091d1d0a5c800a1d3b38002a08002ef0132cc80180801ec109c5ac80302f1b34005002a35c003c0806f9d00be948034087a440068076a24000a65c1300018b1eca0001208013570077c4810e0358e0005404423802c409558f9000030804e087127b0000b4808403ba0c03a275a1b80042080227500b4cc80566fc158001e0877753000074807c0874dbb00006c8240080083f0037d480080800517011084802405867c0036892ca0002440c808004008038990029e8803e082c03900045480040807019007974802c0817ed900013c800c08019cf09727c8060080004303c424808a080dde7001f30801008001b134b870800606c53400320800c614b0640805a374d940016a5b6a000f808000d302963082760800d2d029a7c8066d01a980184,
  0x2ac6800046dce60001a0fc6740028080060d025254805601bb30003a1aa8940020043ebc004046047c004a082440300006880640801229002d608014080222b00fec8800c0800fd3003da082700d4500024a05505c003608009e37ed20080180805da30147f080140811fff0003f880280801163004a2881285930c802080806f110006a881280800e6b0028b8803608125cb000124802404483c0090088056d000164806a0821cd1001200803c0414180006081264900201c80e408187750000cc803801e0040006028d48001e0805aa3001c0c800c0804a230008b4803a0800dab0a52d080780b56800030024d2000240800125023c8880380805293006d8880220755f4005615d58807bc02f800001608020b100087c806608001e70485b88024137f40002a28eec400b4cf444c003c08012c10a73ac80080508fc0012080c7670042588006,
  0x80eb61002788800a10000474b9eac8012080003b166fe0804a08001b708001f700ba45001c080031d0a21d48044083608f0002ec807208161a1002108803a081f2e50014dc80de084a3c30000a8801a08013f930dec4804808003591ac71480840dac440078725fcc010608b326100003082881117e0001a48392c002a0803c850005c8803a0807efb00078c80c27f6be0001c0800b7b0e143880860800425004534807c8c23ec000e0a0b14d00000880b20800065023fdc808c0c6c14039c0804e8501b794800a0803aa9006480805a0545ac000e01a990000a08016eb006c6c806812b584000608084af0029c0804206d1d40004dd0bec00208fc30c005803fc9c016403911c00d60800f53009ed0826c0803925001588815a0b56ec0042625d40001e08000ef01a784801408059f30156948064078a1400cc080ba2900039c802c0801b410c7ec4806608003fd00a4d8807608002591b00fc8302,
  0xcc2b8006202331400660804919047068826a01a6cc001608017c90280c880120807c93000594802a19fe60003e080676f000d9480a2228820001e0800cb300f9348010080023b080025f010a7d00141cda7c005a08002e309896880c00239f8003008006fb00485880400800977021e88800809c698032203881400cc0804357004b9c806816447c001608964c100006080260800b7b03b26c80420800bcb0077f0800605fbfc003c4ace4c0040080195b01f1c480561593a0000a11f4fc0024041244000c025014004e080003d080044313a5b1007822cc200014088f09b000028802808003df4b63d88054080013d080017b00f90101f2080005303ce6480d806c0b4011002a10c00640800425c3b784803e96477800120896b1500008c834c08000a301b84c832a08006071c2558800e1e2ce400180819afb002504806008043c7001d14801802c794000a04f4580008,
  0xb3811c0008080665b00350c8058080214f000d2c80c0080010f4e9a4480a85394b4007a9eae3001a8ce3a00005008ef54500002080885effb0015e08004092258bc80ae083e0bd000158827a080599f01fd1c814c0802923002d8c80480800de704a06c80460800161395d90801a1b2d3400060803b39014a7080301a465000c4035f2800ea075b6400b408008bd1d9fc4801408024fb00064c8034080187f0c468c80da08001a51ff7a88124080017508001f3013f21001401da9800d8ac18b8021408001df3a46a08012080032901e74483901b5de40050080025f39ad5c8010080002f133104801e0800bf509066080320803209011f1480060800dbd132e30801808c0c7700004080480808cab0059b0801c7eb8680074097314f000010809c022498000c081ca1500184081723ab59400380800a6100bf8c8054080ab9d000e2c803a080120d027330801208029a1010e24803808106390002cc801020fbd4005a,
  0x80006508000e33361b1005a0800815044e8c80140802bbd00241c802a08001b11153a0800a792804003ca1f34c011a08018b30a7e20801a08000a3080014b06259d009c08086ef00308c80d00801b8307974c82c6080222101b158800c08029a709587080100800ceb003b1080500800067080009d03d6d10022080e48f002f0480720801273006b8881740800985003a20801e081e19900189c801426ff5c001608006d302163080200800119010d30805e080052f0c0eac801e08004a3005148815e080109301374480363c40f001c001aa9000149fb438000a0805ae501c41c80120777f000ec08026d5009818800a10b9b4003808000537daf6480f0081c3390001cc804e190598029a08000fb04cd5c81326dfa600210080539f002740800c08013d5184d68801c022110004808003fd0a2c60803637c344002c03ae2c0004080911300036c801254d530004e08038e305cd6c804202f430011c794d88000602ccd4001c,
  0x395d6c030808000a722130c80040800ae72d67ec8062080621d001e38802808002410117a880500858eef000038800608003df0298fc8018355dfc006a08041f9000588802c08152f3002660800c0810799000178808808007c904c518802608023dd0006ec800a0802a25001008806601e654001e092e5000e0a53d3001a2139eb40080080006526e634820207360800a815ade8000c08001675eb66080e408117a90001c8800c08000df08001c1014ac1005a01c1940044080065b0116e4803a08002f51c2e1080260804b8500218c800c08019a9000dac800c029864001203b650004e0801505001c2480180801a930015648028081505f00195c806e0804a41000c9880942f6f70003c100003b7c783880360846bc500006c83e4083d0b50001a48050081ca690000dc825c0814a1300048c80080807885001bd4802406bac40042115930007619bb040008088cfc003a08030df00270080560f43340022,
  0x8036ad020724803627fde00026081758d00010c80a604dd18002c09a3557000010801c080002925c6c88014d3b6700040022ef00024080016f176448801e08008210e9cdc800e0b66b0006a080007109a77c803e05a5e0006408001cf169908800808b501900002880489018080102c9df4c046e08030bf00b8a883bea9d9ac001a080245f024938805e080bea900054c8014150c640006084480d000128800a081093300024c8020080783d00062c80a00802f11006c8480301bee5c00c00800641003b4c802c217774000a38e9f800420800ef90ebe9c80120800d2d4d4e108020080006b4127b080763535bc002a0801105001ef0803601b45c002c083013700043c80360807ced000ec08060080017b00bd80803c08053fb030308808408001f70113008030530ea0002a080332b00058c804608000b514ab408014080060d00b4288016081432900023480c00863947000054801a451ac802f2,
  0x80159707338c800608003a9017a4880cc9008a000d26ffad4001edd49c0001e3092f4001e47f5080086af772c038824167400aa08001010119c880160803eef028bfc809004e54c0024080d01f0002dc801e082bce50001f880500a8093f0000088312080c3ad009c048022080071f003600804208000671ae8fc80200806ef900dce48028080033bc83e5c804209823f500001880900e24b8002403270000684265b0006609444bd00002c808257fde000680817d2b0001d0802e1eaac40006a0d4a8002c0812be90004d080100801a11018150803204919c001203deb800fa0802681000b348024080120d0658d480da0eb2b8000c0223600028800c1000060807b2b0095c4803c08013f30a4b8c803008736bb000144803c08002650cd50c8036080684d00049887a05748b800cc0300b00004080067f054168801aadffb4002e08026c90088c88006,
  0x80080f01d93c803405f49c003608024f500c4b0801808006ad42c1e08068591490000c01b8f8001008009a9023208803c6fe4600062081ba010003c480107930d4005407b38400060c0018002659f9540006080191504d0b0812610000670596a48300421f9400040f41ac0248080065b0cac7c80961c13e00006949a2c002e0803b1b02e3388096080025f0a7184802a0682f800304052b8002a1259dc003208003fb02642080a2068da4004c16989c0080080055707a26c800a81d4d000180801c55001d40801408001a302f318803a080000d830d2480984df23c00820804ac300321080e408003770119b881e2080095501df448138080635f00649480f01f8d0c0078080642b001484807c08256c016208004092f9358806e08014450366c4801608003df03042080320800137ab602c804218d558005a0d56c4000c33244c0034,
  0x80927500be7c803691efa00042aadd3c002209e38800300721c8000e4f6bc400120dbbf8001009f2e630000188096cda73c003608001c9080048b00cb41035008136b1000320826e08007730020ac80840d6b8400c80804fa50004fc80280332dc00060800115080020b01d97100540801127006738803c05a7b00150080130700b13080c618a32c00fc0800d2d2e1cc480260a4fc00060080ab07001f008006032564000a0818bad0001e0803e0af10c004208007cd086260802a080214f079d9c801c022ecc002c0821a67000c7c801008003291fe534802a082ec03000168801408001611bd1e0801842f11000d22b6c9c0040913e240056080033b006260828e0bc20110000048306b59aa80016080049d94d094805a5583a800320800cb909b2dc801c0800b890c16d4804e231ae00044080565d00d92880902f37b801c896f5080172080063d0025748050,
  0x2cca000d80800f5901f77080e60802cb700dbec84620800859676220800a0e70b4006c0801bd1117eac80441ad2b4001008334f90002348006081653d0007808044080c0190020788024080170f1a4350802898826000080800cc710d7108010cf3570004a5216e4000a08001d301e3d88024a8bf40003c0815065000288805c08078590031108198082ee000a6080dff3000c84808c0802ce10418dc804c0800337bb301481100808e7900083c807e08030a900240880160274d4004e084c71500030080380806c29003010801c04933800840800175027a50800e081744f0007dc81b40813b8b0005f480121a4af8000816fb98004e08db4f300005c804008bbfc300006c821c080059f00c93c844c2e1eb4001205d688005208004fd0139ec801e07f18800300809ca30074b8800e080eacb00056c8024082f4d70001cc801c0838963000084800e3268d0007602682c00aa06fc700102,
  0x77448006c080a187009a20803c080568300b418803e33eb7c004e08017410d19308034080006b06a428804404e46000c00800071118d20814e0ea60c005a08003f1007fb08030273c30003c0807dbd000dc8806608085630020dc81e6080103f2cdc60806e080b52d006c5c801c0801c810ea1bc800608000830768008062450b2c00e208002ef0e7648805408000e9031050812e08004ff0046c4802e35f3b800c0080022d0bf2c882b408061910002b0808a75a6c4002409c35c00243528dc0036081b77b000260805a20cd4c01188c700c012e080059300ad20801e0812c1f0001f4805a0800fd9012e308064026c2800300800067102c1880e0024b18000ca34e100006a1282c0046080046930eaa8801e028f8c002a0802479047e08802408002ab08d780800e0838b730003bc80a20800d3f0183a080a808005bf0359f0804c80ee48000e08b0fe10000bc81720806ca1000d0881ec,
  0xd7acd000e8080042d430740840e0803161005154801e08074150009d8812c08007d30717f080c2035b7c007608093c7000ea0800628a6340086086fab7000098803011d7a8005808044ab00334880863550240198080fe930038cc801e248380001608008ef01c6d4800808005e708e10c804008243f700024c802c0803ba50021c4809008006ad01790c80420849b130000688046080d1e30032f4801a080207d04761880220eb55400540a4479500000c802408708ad000054800c08003ad99d6bc808c024914002a093c5c1000010803c1987d800428a74a40052081c6450000f080020417140028080035b09de0c812ecdcf0000420800407039634847e08001c18cd480801e020a6c000c080a02100681c8048080383501350c806233e678015606328c02340806ceb002b6c80462660b8003c080159b1104c080320800d810095b480060947b000402214900006175c740006,
  0x80006d0d11f0801e08002a500b70c801494226c007008008c30343d4801e08065210089708008086c60d000140800a08089b3000b04802a08008e900913880020800119345aac803a2fbaa000c8085db0007604419c001e08019c7168258805411e5000128080069d00947080120db0dc008208013ff00d93880200acc880046246a4400c008042b500207c806208006a1006e7880ac0370e000300800ec30047408008080157f006cb08016068de4003e0800c7300473882440804bb303498081dc08241801e404d40002941e7ea80012080046302414480780aebdc00f80394ac001831f38400f68820b800340800cbb0f5af0802c080b6ed000bf8802e08323f900012c8014080015d2b2154803a02a000000c080010194c938802c08068030021b0800a2a0e34004e19fda00002081e8a500025480181c28a400d201c43800d213b574002a,
  0x802f27001f84801803725c009a08022390106b080b4767658000c4c4fd0001808018350018c080140800517013c588028082d2800b618031c004001b2f4003c08005ab513d8c81280808fb90045c480820edd50020008004d50039508562080c54700021c80680800223080048b007a0d001c2c8cbc003e0801d5d029b48803625234c001808124910012a480120803023025be8801e08002833061dc80a0080093532beb48020bfa6ac00dc3f345c001201f950002a081def10012b4801208001b1080020b05b7e900188c899800f005daf800c6176e8c0024080038f0520a48036080170f0af9088096081adf5001224802005173c001208259e7000508803c08010fd021e208030080496900104080225d5f7c00902ae1fc01b81472d40204dc6cb402620818c97000720822a08018c115742c806a088ff8001a60e62c002a080085f16a110800a080024108003d70064bd00c6,
  0x80028306bfa082f4085e18005a0ff63c004a4516d0000635275c00968545780028080099b01534880500dd2880004080018508004a301ddc1000c080078b0028c8800cbc6c7000140800ce300351880240463a0001694ae440054080188f0ae6cc8026886780001e08049e70063f4807e080af8b0072b8804008201950003188008ca947800220e1b940056080f293000a28801608005cb7eafd480200fe0e4001208155b9000f88802a0800265b01a4c8096081a07d0001488180085d4801bc0f9a40008208020b901473c817c525cdc0444082ce15000a54803a08010250300a88008132ba80004080427d0009f0801e28ed7400060801da5045948803c080083309dad0802a0812ea700017480b00800a49d1dee48034dcb7d40012080026900879080d85dac8000443c70d8008a08001df0544ac80760ed528007e080f2bf000894800e7b6b200006,
  0x800a61035bb082b2080033d017cdc814a0802c090b9898800e06670c0010080079f00468c803ea9f780004c075d0800364a4f6c00320992d80084036e300058080156701a6a0802622c61c00a2085d50000a1df34c000207bbf800040cd95000b4081ae270001c88002080002b077164804e0acd380072d05524011808024cb00d29c80f20803847027b308030080065300f7708006096fd403700800bb9004f2c834a01c610004008024d7000f908008085e33300004080060227b400288f91cc002408041cb00042c806808003b301024c80702e046400f00800ae7018dbc803008000f1071fdc80c206d10800520800d8b70fc8c801e09d021f00001880f80808acd0110d880300886f03000028800c18eae000160807967000204805a82b30000720820b69000804800e08008ef00e800803a08049ab001464800e080760f000e50805a17c78c050e,
  0x1bb0b401980800e1d001204802418c28c0004080042d0af47c801202fb98000c0802f410381f08012a565f4000e08082c7000950804008000bf0871b0804208015c50023348024080020901d5ec801808001330376ec807e0800101149268806254548c0048080025f006694800a08035b7008f7080844a22a8002a0a70340054080dc93000eac800e080006708000e50271d1006420d55800245781c0009c495a08027208028ed09950c838e096438013a01c81401e430c324003857e5fc003608001cf08005650081710022080181d000da480440804d1b00071c80180cd5ac000a351a2000600804f7500db60804815d5900012096c6c008c08001a3aab52c801e04dd28000c45f40000060800595025aec80a20800d8b007d50804801bca0004c08000b301f5d880380807dbf00ca188046080582b00144c801a080092f759f68804e063f140276b031700250,
  0x808ab3005cec828e08000d30800407059a590138080018d02672880fa16632c000815be0c00109ecc3400e40800fa70c513c80241e5694002a139e30003e37564c00240818c0700040480460820a010001808006adabdc001a08fd40008a080b819003b44800c0ba07c005a0804d9b0006e080160810dff002cdc812ed5da0804b008001c904dea8803a0807d75008d3c80320801e2b0f4ee0805a8473f40034073b6c001e08000c508002870c18d900180800335080038f007de9001e09c42c005c6a096400de02d00803340759000006093d4400367858c8001e3e741400320e358800160800083049a9480380801b47000bcc802208006ad0133688024080004908d540802a08003595afc54800608006fd01bde0803c2e4c28005c0800dd3001f908058080011b03d080800608021f502d86480120e9130010a080337f07c2c484620801ecb00557880f00633080126,
  0x83b2610006c880880801039001158803208bb64001609a83cf00001880389e0e18000408080d7009e108042087909d0000e4807208002770105d880300802a130d90f882c009dda80006080243d01f5f4806c07b91400705c5314003c08000c70ffbf4804e080009724051080480800ed50cada081d645815c0004057f0c003001a37c000244bb08002206decc002005995c0030059594005a0805281003d7080de0804d8100107c8022080477d0008d0808a0801aad08c0c4800c43f014000e05b8e8002201b4d4007a029a5000580800551021900804e0552e400e00faa9c002408012cd03299c81120800119011ec8810e589be404500814bff0003548054ad29d400080800d8d322c2480764bac68001a0800a9706ac1c8030080039700ae2c804608020470336d8801208001671dc43c80f2616e500010082a70000c0816e07001068804a,
  0x800925307d1481aa08030d70633d080760401ac00140803e23029b0c8016b18730002a082b0f1000114800c04bd74001208006a310b420801e1051ec002008016a9185dac807c080163d001efc80c0a06734000c083882500008480c630ec8800120804ee9005a0c802a0386d0001e221b2c005426bdf4007e0800a210ab9f0809eb81cec002403ba64000678866000b803585000900810c4b001d7082d608004690110ac82b8086729700003c804a0800709003aa08012080351d001354801e080465d0478408024080016101ebf88010225888000e08051b90081ac801625f170000202fb6c007e080820700025080280801885005040806805fc5001d89fb3400078080015d0a2390801409719800060ab3ec001e0804b7703eda08070080c9890001808026080011b01fbbc803602b618011408000a308001af04b0a100cc080017f3008d8831023056801a0,
  0x801645001bbc80820801de1185bc8802c0800239115c70801c462b58002a04122c005a1500f0001808001510212408002193ebc001208019c7004bf88016080052f11457c80480803f3d021ec48024080189d012b34807444b6ac001801b1dc006a09b795d00001880143d510000a0081a5510000c08018120c900024080038b004938807808031f7001ed8803c1786e0005008000d33e05c08072080201b00115c8070080e02d000fb4804e08001372a1860805a05a89400f6023ac000d804227004940215d800120800c070263548070081ed85000e7c80020447e0002808004ff0a6dd0802c06c23800360a5ecc00601fcab4008821b07c001260ddb8005a0504840030080ca7500030c802c080abc100104c8006080cf6d007b20809a67ed7401be08007ed00965080cc08011c31b5c4880a80802c9f03f9b8816e0800b290016dc81ce08002dd00a8708126,
  0x2327a800100801ca30031c880382a5e1800180c491800f05cd718009a0801091008ea480185a9e1c006c08002f500a2e4803208000df0800607010a690016291f84001a92b2b8007008030c7021e58804a0511f4011e1985e8018e081110b0002b484120802fcf098e68805008070a5019168801e08193e700035c8166080f25f0009f080c00804459018150803e080264b05414c8012080fc4f0001908040234ed0000808223c3000160805201a2ec0026080011501165080120807eb9002e548016039f60001e080040f00fcb4802008000b5080013d01c8d500246e0cbc002208027b9068a7880ba23b11c00321800005724c0080f0080004363f1a0800c1eecc8005208197c9000234807419189c004608006110026708012080352d005d24810408045ef0351f4809a0821d4900015080c806830002ee08092ad000e3c84980800175080017b06b1dd008e081c883000348808c0800067b782c0801c1286b8003e,
  0x8098a7000bdc80f808000c5ddeb048004813bf4001e0726600150091c80002a080444b03954c803c064ee4002a0671a00026080076127f9bc804ea07a5805f4080017f015ad08102080e615001fac80060803ed7000680802aa032dc00040800c5b3a872c80c202eee000460800209caeb7c80020803d9d001c70801c08004e121d5d8803c5d6660002a0800ac1122c94801408007c3002224800a080062b1376d0802602095c005e37c0980030080121f0d888880cc3bb4d00008824fc00012145564000a08082df000438806c088290001e0819fb1000ef4802c08013670124048076613050003e080041b085ea480100800f4d112674801808859c007e2ae808016808e0909000018832613412c0280067a9400a41cd4a400109bfa840080080121d16624c80285c3c34009608c40e1000018809e080002f080006d0ba61d0004080a3fd00093c800e,
  0x80509f005b94802e05bde800c808147b30001d8806008016e100f698804e080045d05b09c80d82c8f9c012c0e926c00040800985002eec802a052f98002672ed440012080019903a2c880043816f00024080346d01fba88002323dbc020a08fcfeb000010812c080424300054881f008012971d0bc880180812e0b0001388068084973300006880227a5c2c00e40404ac026002effc00041b5cf401ce0803c6b000a0880180811ccf001cf8801a63fa340042250d00001808008ef0aca508094d0f6f8006e08006170036bc80280806b1101578c800c545c6400b033d984013809001c02fa08027af0049a0801e253a44006a5cc97000440800a6f002138800a08002c502cacc802a08040eb04cc20802a41cb7400320b71b801c202fda400a859c11c008e08003fb02aca8804e0800107080031d00e04d003e080018d0148608042d983940004,
  0x548610001a02eb94005808089ef00ed54802c0872a990000a480e40800a9f011bfc81d80800151034eb4805c090ea4003c44d37c00220807ed3001f088020080e4a900011880120806c05002d348010080101f4f4964801a05ab90009408002f91d734880c89afd98040c08055850011a080360800305034ee48018080a27d001d04802a7f18b000800827ae1000a3080103fd890023c01c6d80046080163901b3b480a8037d64003e0800f7f50e9c0802a024b1400640803b8900071480141f961c005808053db002cc48018948c24001a08164c30002f88064080e7d70001e0800e0809cc1000afc8022080045d018cc0801401d6a80160080017fc0091881ec080015b06d980802a0801f010068ac800615d1a0002a08008690029dc806e0872e450000d080060806e93006f148016080060d05011880bc080011b01dbc0801610edd400305f477400a408025d900559c800c0800ef9002fa48120,
  0x2285a00018352ad0029609644c006408019b1000ce4801408029ed01dbdc80185c428c004656365800ec023f0000160800557033d8c808a130ec0002a08003350fd7c4801a0a31f5b000008801e080033b19b50c807c118a04001a08000ef0da650800c10a15800940286b0005c08002f901358880520483cc003055233c007a0819d8f0000e0814803b1f0014008011ab00dd9081120ac55400d8305124004e0821a79000120801a0813ea1002f0c86a0080051b005334800208137290002688010a77258001e08006071a2e84801a04f7f800240833025000050804e08076210006ec8042085e9a500007080280800e0923c22080ba74de340002143e280048080043f007168803c080060d0030a08006784ccc004e0800f4f0017f8802e0ffffc001a1c67680126083cabd00014c803a080006d08000a30277f901880802db3011c98803c0804645036aa08028,
  0x89e77f000074800a1255b000325a799400040800dc9004be480a40801633001b7480760e9430000e06f4040030115a5c004c03c2340048bf98d400c0c1cac400f208069b30002388186080074b04c74486ae080aa57000b80801208069490031ac804608002d71aa750806c04e408005061cda8000a08da67500003c8014081be11000104801c0805f3b000534800e080a34900ce98807008296800960801a0303990c8056080a3f1000410800a2d62ac008465a51c002608012af000c088096547f04003a033eb80014080134f013960802474654800047cb39000320803dab00122c805e037cb0000c05ab58004e0c2afc002a1f066800240800d210050a08018080337902d9f0802c0804577036f58800a08088ed004f1480b408000e902d7a4802a027a3800780d216800b60810079000b6c843e083f41b000070801008819190000908078,
  0x80d939000364802269e760000c080e4cd003a9880360800d816b94cc80540805387011eec8056083f6a7000088807e0804067007bd4800c1455c4002e080504500cee8816808019310be8d880fe023fcc000a1d37480038034138007206242c0078060d3c0082080068502ddb080260983a810000148048465fa4003a08001c107206080e008007ed0117208100082c6c5000960805a080150501db1480300949ff300002481a04e04b40036686920009c10d6d800c408132cd0001e080c2081e0310000948256651330002408003d162209880200800e951540288018025178006408020e3002730801a08000f114eed4801c080dcbd0019ec803e3218d800fa08005510096b4827808010030f4b2c8012080043f086d80804008004193ae00082c403409800b00806e89000b78800a0806ac900033c801e4ef708003e08001c1080044500b57d00220a25e8001a083d8610003d4800c02a89c000c,
  0x809a9d001a0c800c02d9dc007c1119cc00560285f8005a080bd6700473c806cbac29c00520800089023a48802608a07c00064603d0000a08008211967dc8048163b54002008221bd00100c80880877fef0000548042110bc8001e080194902ca3c80743ec20405220279100018080152900fe2080180c8570000c0801d39000f9880c408000b505235081340800ac108100880d8083e309000538802e08026f505c634801e080d9790005a08036d2b6c4001808031db003c8480200846f3f00008c800a0804bcb027ab0805a182ff401c40800335544bac800a08a5d01000060801208059b10069b480a82c82e4005a07f278000c08008270277e0805008174d3000140809008003a9d205e080760806f0d019b84809808003ad02551482569e1dc8022408002cf08003cb00aff1003a080026b098304801e080b9dd0049e080180807039000450800808228830000a080e8080061f1fb330805606d25c0060,
  0x8038e3000bdc806c080cb030008ac801e09fb28022808005c90800611003e8902f608021f101f7d4803a9a336800200b2b88001808000710213c8805408012bf007540802a082a91f00008c8004d49f34006c080045508a68480d4080e85100163c81c80800acf7e019481de0801fb500526880141ae93000180800017080002b82f84100066c6dcc005408065ff005464800a0810d270000d8808a08004c70942b48018081975f00057c8012080015100e850801e08013ed000ef4805607f978013008011f50022c88026b569cc003089677c008e080156b290b80808c06e938004e08011450c78ec805a0b0a88014e0801d870008f4815c080443f0004ec80721cf32000c608723403da08004490075a080340800af306d99880140d6f10002a08003f1004064803a0c5e68006ca271700158405440006a08028d508ac84801e03639000020801d75003e6c806608007d309dea080520800d794dc88c8044,
  0x8009430051d8801208002c5005c1c804e080fa9d000108802a3dcf5c002c18c124026206e56800a8080be8b000a9880ba8538e4035c0832e1900056c80880801e1302d264802c04d39c005e080e20300097880149f3370000a08001b7183a14804e680c400012080311900a05c804a094fb800645c8740018608001c10100ec803008010af070ecc8014080013301c5d48066442b20003a080026902baac801408181d5000424802a0800355004310804eaaa42400ee080358d0019f8848240e65c00160801cc9004458801e100015b087c54800807f82c001208017f3002968801807439800280800ad93bea5880323e41f401e608b3580208081acfb000d98800c080088301368080440bf108002208002bd111bac8012080012501d6708002056e84001c26b92c004e01cae8009808000c506924880c008033cb04b74880100803f0d01bcd880260800b1507c3dc8040,
  0x8229670001fc802a51fd9000280849fa3000120803208083d5003c2c801e080018d4aac80803c080024108002ef009639002e0800fb51b6534808a080022300c8888054085dff5000030805c1ef8a800402c524800201accc800586232f8001e08a24c0018080017f03f45c802409b034003e08007c30199d880be020a6c002001f26400a0080028108003df00e88d01a00802b310006c48006080179b036cb0808aab67cc000a0509b80008054ad80022094bf0300000c8060080022d00adac826008002593c43b4810e090a58037208029c301e53c807808032170841ac80f405040c000662e53000300ed570000c01f6f800e40802267001fb0801828440000200838c9f0000408012080531500386c803008020fb0e6834801808001e7009cc4803c0ae79c0040826d1c00240802a6501d9dc803208018b90144c8801003ce88000ed07d94013e99a2700064,
  0x80044333176880340978300018082c9710001208006023c6400240815c402780803f4100382480060803e77040f30807c9f40f800f008005fb01d7a880b0081bee70000e880060800b2304241c800a04753800560805cc3001f548004041bec0122057f40049608003771a9ae4802008027af000d0c80463324a8003e0800de500235c8034094bfc9000024800e08e8d2700006880520802e2d0012848068080b041000a34800408001af03315c802a08017a5002418805a5e37c400f2081dd9b00026082e225b0ac00b20889eb70000d8803c0801bf70036c08024067cf8003c0801cb5004080801a08042e30153748034244b3c00083436f40030063b6c009a0801f990009c0802a08000e9189f3c800e058850004c035e9801320801003001194800ebdff58009601d6d4011808022850009cc806804de4c016008005f300c8648026081669f000980834c0801a7b1fbd988212,
  0x8883800a0080176306df388068081d1590008d88010080004908000bf114a69000c021960002001cc6000460803cdd001d64821808004271fd8948156080020b080033d00bac9010e0899f3b000074808e08001a30800305027e410042080037100882c801e08b38000fc0c9768008c1d3a5000782e4380014a06c974017a085c27f000028808e09e7fc00124f0128004a08473e90001dc80040800125d3a42480180800c2f00174c803c080279d010ecc804eadad68000c0801981031bc080201661800060080006d0490c08046533a54000e9147e800a6080035b023ab48102080004f0c913880560800a490015d48196080004720481080f8080298700070080700800101548b2081d0176780000a08072cd00042c8060080017b2abebc80140ff014000c080014b0800419011235002e080056500e49080242922a801aa080580f00864c81a60858f6900015880840807a57000a6080d808037a901333080de080044503fecc801e,
  0x8002e7012840801808005958fc3d0806e082d69d000394812c08000c103284c8006080003b08001750d58910040080671f002730800604914c007a080024100991080960ef3a4009408000bf11e5cc800e080002b0b0c60804c08003f1dc1a1880128a8de4002a08000df028d708036588abc007208001b1135a8080180801d21001fb080380f8060007c08042910122b880d852a95800389dc2580184080c3d10006c0804408004cd20960881600800f4700193880aa08000e3080085d016755000a08002a1d4ed7081b802aca002a008e064700002080dc03dd5800420af35c001230cc00000204dfe4008e0b1d20009208000f101ea24801e0842aa500038080461df7e4007e08003df216798804408003132c4b3080300804fcf01171080400727b0001e08007db01062c801e0896f11000048802c7f024000d21165c402f4080030108005cf004b7500d00827587000dbc8020044f2c002204df7000d4,
  0x80909d004830804a080404501243c8022080463d00385880780800649017ec8804808005d10136c8803c060720000e080040703739c803a093090005c0f9bf800286622c802840800c8900148082ac08001f715ced884a442bc60000a080018d0b74bc804a11e9a8003a0800d2101781480240800db70020ac80424f4e9800080800a63014548800a036804002a080163d09d680805608024d7000eec80041c601400121a7d980032a2d97c001208043eb007c60802a0800305008abc803a08059f3023b68802a01b0fc001a2a34300006035684009c081b4ff0001cc800481843c009c0806bdb003f0c800c180d8c00020800295080033d009af10064080652f000468804e080006b080015b02fed5003008004a301190480a806fffc0200b6119c046e03c4400010062520003c1a443800180800469886d5880180801bc500a96880480808c89000348801e082facd000384801e,
  0x4f2e40014a9cebc000a4e385800368f6d840044080356f009394801c23324400cc2ca3fc007a08001cf010750802820ece000186e763000062bc5fc004e0800b9b0029288026080017531d06c8090064aa4000608002a5009010803c1c6808001808002b3008468802402b2a0000a080037301a7fc8030081f23500036c800ea7ca50015c080007f19df4880760802fed01374c805403a1ac002008038e104481c8006c4d4e8012c080148d00d2a083de5fabcc044a82769000525119a40026080dea70025a0803416d988002a087439b00008480060804807023598803632f5ec002a0aabf800420f06cc001208011450091b08038080015b063dc0802803f9f0008c1d3b58002401e2300070080120d001470800c0800137078d08804206a55400261658380078191ee8001615543c001e,
  0x802605005fa8804e08019a300206c804e566420002e24513c000608003712a4d88800c0807fcf0002a08060080239504c260802008002950adf2080161a3bd4001e08003f50b10d8808c0b9c20006608963e900002c801c080efe1006354802a08004490099d88026080642700029c804e080092f018ce0800401d5080080cde0e800940806cf50002d0803003171003a20c81b4001835ee8400600d2a5c052201f188005c080c91100016080a024ed60001407a938000a23da1400081a89b4000a081d3f50003008008025030001208002b304eacc801e08008bf005750807eca913c001c08528e9000084803208112910001d8807e0e4e24002a0802911054a88809618a574005e10000111ce84080240803995001518802008000ad08002e3087099003c0813019001ac080dc0826ba90000a881280dead802d408737bd000090801a080169f002b4c844e05e740004e,
  0x8faa15000018800256903c000a0800649a65900800808002d7074c30800408000c17fcab8803c0840bcb00021080140801387001b88802a0800841250354805408072e30077a48024080055101e344807c1d6f4c00020800ce300c23880cc08075890002b0803a126a2c001405429c00285e64ac0026080041b011918806c08021af01dde0803408013eb03cd98803e08cfbc00a6080048b0050708318080002907bc0082ca0e45640248080064901547c810605ac3000320805e1300625c80ca080115f2fd018801204e3cc000c080071f43550480740801ec502a6bc800ad057e00032080017b19ca84802a08448eb0002f88018a6a3a8000408002a50119d080320816b3b001714802a9502b8001c080457d01fd408042080059f2b089c801e0800565003600805601a7d40084080137b02a53c81c803679c00180806a406340804a8f002db4808608034c9007a18801c0804b0b000c6080e41dd3780020,
  0xba75c01c201d44800020fd81c004e0847b45000118801809fdbb500000880460801d3902af5480ba29b8780054080026b30c09080120847b0700009c800208006490cf568800602a92c003006e504005a080047fa511d880400a2c48000802e838003c0722e000780809d3d00019080a82c25a0027a01de14045e080127d0038908028080149f188760800808321c50000d080180800ae554f2608030081eae50017c080120821c950009dc801e92d260000c080008908001070cfc39001c08415490000908090080157f000bd0807a087e43900002c805a05e6a8002e08009f50097a480300800a3d0bfae480de080042d0485d0800808001bb132d40801e204c44000a0803173021c9080320807219009acc801680142000140a07a8010c080006508000c7036ea1001a022d54012c0802f810021c481ea0471c0019e08025f904ff1485ac082102900021c804402c294000a040e30003c,
  0x80011503e07080087bb0c0004e080052f0e24b481f24138c0004c080091d00af08806e080187f0bef0480220820c7d00064880500802aeb001328800ac541a4002003cf8c02d0080040900669480be33ca98003c06f18000680800ce5002750801c14bc380042350a9c002408006ad9421ec81f80808c2700141c810a080064dbe2a88805a08046c701bd1c80786ba0dc004c8d327c00480800029b22c54803c080801d002154807a080015d014f9082ac0802b55016168800408368470001b080080721000012080c4eb000754802e083361d000480801a0800139019b7c808e0a6110000c03b778002c354f40009ab378dc006cbbef54002c0872cc0012531cf8004296088c009c0be1ae7000004813e08024850062008442080010101b4ec80120801d9901fe7880540805df1000450801e0803d19000624803608013f90015d88042088d64006008001d302e914812c,
  0x18b148007e0802bfd00bc1c80ce08125650001608418057e70004e04275c011a080008b049fe08074815c38003644e05400100801de1000b94801e0803d790217b0802a08003b329cafc8026357bb000280805f27001f80800cc6310800860c9f0970000048280080045d2ccd0c808a08003fb01630880021945f400ea080118d01495080400800d870c5310801408033c10092d8801608169cf002fdc8044cd476400300804c6100bf5480180800f310017a480243e6494003a0abe88009609c36c00b408006f746191c80060800bf500ef588060083748000e31d21c011e068f100050090b50006c026128016049054800027e5b9c014208000df01f5308224080bdef000f9880280806809019998804801c8d8007e080ebfd00236480a2082d6a300022880302502d802e40830d1f000140800c7b53f800120819d1700150480460800bc30455888054,
  0x1dd0c0066080003d13830080083c6fb0016c08077ad006768805c038a200112a149e40056089c90001008007cf1486b0801202f40c001802b68c004802eecc001a617308003c258fa00028717a500014080157f0069c8801e6b6f0c007608004b1080c4080d2080dc390009b480e6083fc8300017080be1977b40018080122b038de4800208000e304f1e0809a01fe6c00200801ee300125c8028080e0530014dc805c53830c05340802e57023e54806c082a2b100007c8012080b6d7003d408004070248003815fe7800400804609030a6880ba023f64002043d9b4000a08001c905ad8080c6080249b003354802a0801505000ae0804e087a3bf00003c8048085568d000054803e301b58002e080025761092c8096a598d001bc080016f026f5880560835d7f00017c8030080033d004c948016035ac0000208d3e1f00002c804206a9580040,
  0x8101870003cc80744744240034087021d000174801a084ff4b00007080a00830a2b0005d08054080052f0b7558804201b894000c1c6c2c003c0801ce10007bc800e2f78c8001e09e0740012080521f0004a880760800f0d05940c80180800bc3170fc480900a9d54b00000c800e08019a30d8e20801e08186430016fc8192080680015c2575a804f2c03c8c00281d19e4000c02c31c001421da2c002208016450132f0811c2982e800c40800eef434b508038081ce0007c476928007e08002650308048012124398001808208cf0000a880302079480014080024100d1b08052080675b002f648020081afcf0001dc80048c775c005425dcac004808005570ff7a4801444011400126bc62000280800b5102e05080480802e2d096540804256124c01e2081286b000298805209111f9000024802696c4280480731eb800582390e80006,
  0x8f56a1000028806ca4d7a00034080138700f9d8801e3da69401100e8e8c000a080040900c1c8806e4cd8ac001008000e508001fd01af950014a48c3400100818df10000fc806e178e08004e0801eef01626480d807432c024608004bd00b3b08022081b77b00008480082f45bc0028037fbc000c080062f06d41c8060b062ec001e08074b1000438800c50c28000600800377064d4080060804b4300426c80062e1e68003e210514036408000e9080016f06a73500f2239a8000a008023e3004bc080142410880064023fd0000605ce74001a080a9fd00233080244b6068005ebd039c00e60800b9926b040806c041f18001c06d650000c08004192ad69880980800313004ce8801008001910fb388804809e8303000018801e0958bfd00000c806c08023a7001f2c81520800ffb264e80825c0876d800260ca60c01f6080046324e430838c7bfef80022,
  0x801f010024f0801408001cf7a1da880040800053080006d1f97a100480a287000360801619044d848018080013908001eb00f3e5005c0805e5700064480ea08008e1003ec8805a0acd74008208004a92f7e108050080474b014c90815005f39000240800e9b342998800c118b500016080035f080047f00932500060800fad001ab8809090b718002607c5bc003a2fb1880048221f88001208001cd08005ab00c3b500900800989249d44841a080175d0137d0841412c0d800568ea03c000608000670cf710801e0800bb702f33c800c080022d053434801c0374c4003e080694f0008d880060f464c0034774ffc00500800727012c64804e0dbd78001608045c700dfd48018125f0401320801349020058805c080010f1241e080284e027000620804393001234801e02e81000400800dbd08d2d0800e051344001e32e3e800040854a2100003080a808002ab2fce20801441e67802e808fe62900003882b8,
  0x8019990152708036046df4005408006d31095cc80860631d000249e6e18002808005d53b59f8805c344a40001e08000ef6439948016080006102f9e8808a080062300f0b4800c8c25240020080013703266c801008003291a5d4c806608002a1008a008098080a4c3005930826addcef4007810195c02e291520801920802975002104804e080058f002f08802a039554001c9e60c4002a0803a87002178803c419a30001e19e384004208064db0007b0805404a1180042080141b007eb4814a080008b08000e91b09f1005008000f1016b10817402505800485adc48003a5882ac001e156eb8000c08001e702721080060b4fcc000c7db3ec0030081f00d0000cc8002080201d003fe8801e0811603000a64807c02165400ae223b78009c080642b002e8080443097e8000c0800e176561e083c0483160027068de80003408007450444a880e4,
  0x8033b900229c801608c20cf0000488030227ec80050080f68900011880040802d0701416080260800d4f00e78c8028080045d4e94bc816e080026b2bef7880f2080561700080c801c0801f0f14fed4814050b82c013c280c2c009202c510003697a29c00580806553018d7480ec3b8e3400cc0804603000614816e0832699000218800c080033d09db708022307cec001a08004810be3e8807c0800c0b04b180801202445c007e080023b00bbe080180b6610002408aad3d0000188018080e63f00010880268872dc02524019a80492981254001008137c50001a4801e082457d000528803c080b71d00537080a20837d950005948042694c08000e059234000a0800f29008658803208210050002148010139e84001a0800493215420801c0808785002fe880060800773060ccc803c082834b00060c80205b318c00ac094614000608001f703ec408020080009d08000a701b581000c080f4ed000928801c,
  0x80b867000698810620001c002a08013930123d8801208064f70133bc801208002b308005c900c421001e0858d1700018c81e06d4e14001a1210d0006007d2d00016a286c400320650200060080ab0b003b2080a208282e50003ac807c080146f0028bc806808a1fc002258ad30000816b70000a208ac4b100002c812c0803f7d003e8c825608052b1003a9880a49315d0019820b640001c080204700d9f880260801ce10068e4804608015831a901080368aa2840030185cf400c60836d690002b8808617ade402040533fc00c408010a507770c80085688640046080006508003fd07f32100085ea6f0004608002e309773480120476a00018080006708001d3036b71002a0801e2b0e15c480ec131794002208003cb0165c0801819f530000255038400940806f1f00af2c805608026cb057b0880c406ba3001ec2c66e80236082946d0003dc80041d31e40008,
  0x81e6b80036a5e76c00207ff49c00280801a3f000bac805a08005e708006cd00553900860ea29c004608008ad0240c0809231af0c00640800b2d007f8c80500800137020c44809408031ed030fcc805c0ae8b4004c080008902c40c80020cd8680150c919e800fa0935f40020080dded00071c803408008150092dc82960c8830034e0801d95100c348058080683b00c4bc8024181a7c00540fe87400240800fe908f7cc8054213fb4005457573c00f20acebcd00000881b60803209072ee48012080097701fa18801808013271a8648802809e63b3000018804e040d4c00120802a4f011c888008082efaf000098807e080095f2bdb54800402b55400740ccc5ef000004800a0800259016ed88018097322d000018805c327850001608001cd0b3bec80660800269156f4880cc081302b002640800e7e146c00700801a89023184803008021f5034284800c080059329286c813e080007f08001c1093f910344,
  0x8059570007ec8002080644f02051880641d7690002408001f300bb0880de0236c400d2116bc8024e07f3240006080173300f100800a0821da50004bc802a0808c8f00778880360801567003c0c806c0802e5b02ab94801408032f300070c801e080006b055df0806a08017f3001cec80aaadc06800343715e0000e080078d9e812c84ec080b3cb000164807825ff3c0042080ca9f000578802808011c51483688068080e61d0001788018091518100003880460800ffb000f6c80420844959000288803003cd0800aa08008bd4ab78481963c3378005a08058d300c44480320802f810119608220085b2310000608078080481900057080080803cf1000aa0801c080008b239508806008004630336d8806008003ad01a748836e6405340034080021d01cd7c804a0800d870031f0804c10000250e224880b61ece5c00c4080004708000fb06c60d00204935040030056ce400cc0800355021364829a08000530d43a88018080118d0303e88010,
  0x8001913f4d1c80140aff4c001c080d64300011480380800b9b34d98c800601f6b8003a29454c00de0840c6100013880141238f00024080017501119880040806053009f008062a98944002a07c298042a080391d02ced480c0082ad1f000054801e087558001205e9d40026080121d036c28802e080014b013be483920800cc7006f08826edbb3ac00441ad904000c080120d066f1c805205d5b80020080914f00e2d880066c46340096080005908000b33e05310028080000b08006171a4001002c08084650003c8808a080099b003e74803a080062b00f1e081680a4010000c025c98000202c1f4000409bbbc004acdebd80024085a53f000070801e0ab01c000a080300d00060080020802b6d014adc806c08043eb00397c80cc01e0c4004e1ab990036408004cd0053b881460810dc50002ec806008c505700008c801e0800047054e20801e123be40016080031300c678810e,
  0xdf9a4002a08011ab006cc0812c080015d127938800c093ad950000308038080606b00332081aa080d837003064814e0632d000e012439000120800b5702adb48016080082900b8e0800c12910800240800a1f0e790080360b8b9c001815bfdc00060802a9d00067880366fa3a4001e08032ad026a90801808002e3101e8081525e400c004e0854c00298637e900026080089f3f9f44802a08013bb003190805808476e10003c0802a08751c00a80836a5d0000b4808a080023b019cc880e6081357d000f4480a60804e8b014df0801408174fb002b58801e8d2234003608003e5878aa08010c96f00037e081abc300141c8104080d1d50003dc80cabdc10800f2080025f28519c8006166ec8001614cf1c006e081c4dd000730807208036d1002dd480d608009c79b72a080b63f8d4c003408001370f58a4804808008050062dc802c9c5bfc01440d4b3c01cc2f558400c0,
  0x80089bac62f0803c02e068006c1490a0002001e6e0002208004c701fe0c801a0817ce7001a68801c08002336648f080420815ad9000204805a08006a303af688024c311d000180800013330c00803c175fc80044446500006ca64c0800463301bc00ae080010105ff4080240800029057288826c082f5910000a0817208010731b0e0481920800b8d04bb58800608001cf08002a501203d00240800be100143480b008520f900008c808a3d3d50000c58527800220803eff001b54803205419000220f5a5401fa02cc4801c60803b5900090c803e0833a0d0001908016080049d08004a90090fd002a1f3050001408002d70055b8801808b838000c0802ba30012208048991f3000484cd440009a4e91bc002a0800ed5105108808008011c300aef88522710e7c0060ab92cc00242dff5c007c028344002a080007f059a608036080067f0ef2d4803815bd140058,
  0x80045d31b4f8803c08006d302e6b0811a08290d700012c82a822cb94002803c1a400ea031878006e045494001c167a840014080f1ed0014fc801e614410001008552f5000150801808000c11837e080060d25f4001a080023300fce080061ea064004e080089f1e7948801e082e11d0000948046080085f0048908018030b4000384acc3000224963d400620d3ec80022080063d00417c8008081490f0017248028080c9410011c4818812540406de0806085025f8881680800c1100213880120920ac3000014804e0837c8000a080044508004ff00a1c5000208013eb00e0b080280875a0008c203a28000a2969f4002a05fe200048cad7900068080006d0800119a69581001608003470085d4804808001f301413c801e0995d15000018806252eff4007808017ff001c34801e081aa910002a8801e080004313c324800404d8bc002608add800d00e94a8003c,
  0x8009c7005e84819c080d96f000c6c83020bc9300058164e8000505de320002808017e90056d080321b6a1c002829b5fc009c84b094001408043b500acdc804e0800b1b014360806a0812c470018cc801a031e08000a08266a50004d480440d59c400480801b3b04d50480a60587a0013a4a5bc4002208000c7017da8802a080139f00111c800c2500a40026080045d0d72d0800402e4e800440801f0101df2082a608002930d7e24844a0802bbd002480805a0804ad500b854802a08032f90004d8803608009550129d4801008003f52599148054acdacc007408006ad00adfc80183ec0a4004008002ef01f5e48084025fbc006e0801a2d00a528800a08006c50023dc80542a07bc004e08001150d7430807e19ffa4000c082c7e300029480620806f17000368807c08002ab09426081dc0a3d4801ea080006d0261fc80ce81e758004e037894004c080101f001044801e,
  0x8006230161408020024680002808003d708ff70803e4c24dc00300800445a1b5bc8028a2024c00a20f1ec000920802f11022684819230ebe800300800d2d00f2d882226d0c84004e0805873001c18801cc79200000c01fc080032132db40058080046900c5948018080050b4b06848060080085f0075e480660815dbd0007388050024058001c08001bb01af4080aa0801b0501b5bc807008279a100006c801e0815d000b69638240108362a64024a06dd40004201ae8c00260801f5101a5d08046088e2af000114802008027530006a48022c111600062080b8d5000494806096e7440072080044f05a3c88058081ea3900007885160801f67000714800229b0480030093218000a080151700ce948006676a28004a69d8bc001e08034ff001c58804203f71c0042080055dd6d9c0805a08022310030c4801c093d3fb000024804217b6b00032,
  0x11ae30003004abf000ac080106946a838816a9ae2e4049808d37090000148090025da4003c0825fbd0005ec800a4d81580024200000d2aef4080e0080ddab00610081ea0801307001cec8006080356f001c208026121c6c002e080019132b458801a0800fd1021df4803a08000a3071af0800c0800b1b001d88803608003fb538944802441b3740030080861700aa7c80060808321007b788014095a9070000108024020828004602ad8c0084080582b00a25480621b84100004080166f2c4a088056031204001204d5d8000a0800a310034a480c00bb9a40020063ecc005208001f301c3808036290934000c164cac0008029fbc001608016cf0a9ec080f008002094e98a0830c08005db224778803e05786c0096022720008201a27400620800059088fb883b8351a680020056e18002808111470004088018236e08000e08004c10052cc80a6,
  0x3152403fc0d1de402dc08004497d111480aa0612d000060806d3900154480180802ea3001c9c8060080340f00138480ae0c5a98001e7ccb640052055518001224bd0c000c08006a13e76548054080138700183c80480d634400a8080c39d00323480180801237000ef480080544fc005a08005d11c0520803a09bd24003208427ff0001788024057d4000960806ef900046c821c0802f75002cb4838e15c6c0013a080051100ad148010b4a02c0062080144d01eb08806408018f51835a08014085654300008880849a42d000d25889bc00f61e046000520800ad900168c80480800239028b24808608003fd12aa60800a09c69fd00000c801e604830002a086bf5900003c8014052ea400280fb9dc009602230800620cacac0046083988003817070800400c2d180006080004f0800083051d45000808008e96988e4805208001c10800653009e890134,
  0x8016e5008cf4801a09e4b00018080fb8f0005c0803a08001fd076494812c55f6a4000c08045490004a480200806a75000ca48082474b280012080312d000ccc800c6e721c004a38b7980010047f88000e0800eb903e1a48040087baa9000024800c080061101bc6c803c0723fc00440805e2d000db4800c081683d0000d4803c027a0c0102168a6000605dc0e000ea02570c02e20a7828028835bb38001e0836a0d00004c805e080013700f48080121b59f4002a296a1800420969fc005c1edf840076c4eea0003e080049d0295f48034080043f2fc43c8056d8dcf00078080236b001ba0803c067588002263d3a400f2080e747000a408004080665b000b28802c0806845012e208010080008b080038f0258c100420800943087fcc80d8080036d00990c801208002951373e8805c05dc50000a883ac4003008000df37bda4809647bb9000de,
  0x814a2b0002a88004019fb0006c080016f03d0c8808c080166f000ac0803c32f3180006d53b9c002a080d3690001b8804812195800fc0890ac10000e08036030c0400540835fad00081480c60800137531740803608006d3434c8c8028446d24017608058ab02d5f880e82b9788003008000470e2cf88060431ce801ac08004090c4cd08592ae64bc00208545e4006c092e0c00068aa47800360812fe90037ac8060d7c75c00c608032590535f0803a029b44001e080db85005820805a0a36740054503ae40056080092b00593880160803901017454808402343c006e08096fd001af8804208038c9000b548082488a00000e05e16c006a069c30001e019f8c0036080652101b798801a08037f1001cac80360660880046080018d60114c806008001e70497dc802c082306500075483640800a1f0029ac809e2d65e00168124fd003d6,
  0x800e5d56447480b4080022d20423481ac0bda34021408724a500003c831a1b1e70001e0800fe9048c44801e08c0b3f00008880240243b0000408004bd0054188044082cb0100016080240803d4301e238800408000fb03b4f080660b439c00ec08011450029cc80960801f0d02af80802808004193d419080303ace30001a08fe3c003608ef7000700800869098850800c09d289d000018802008003c7052b38807c0800cc702c700802c080c395001768809c092e91b00001080fa080102b34babc8018080a24700552c872608005f31521008006058a04016e0800e8f010b1880500b0db2f00000880123abbe4000c080011b02e6ac801208bd5950000688016dad38400740a2404002208005955d90c0806008000c507170080a40801ab10022588012080c42d0001ac803008184f30021348046080051131bca8802008001cd0ea0c88048d846a800ba8d782c002a08036b90050908006080247d02a8cc805a021950000c,
  0xf06e8012408007450031b080aa080102101e8fc810605e8f001fa5a25ac01f097215c00140801fe10020fc801c159ffc006204af38007008007eb0e0b08807a0800e1704459480c601ec68003408002230800623006e710018080035502fd60802403d7b80018032418002c83701000d8242ba0000a02bbe400204897ac00d20efd0800400806899001e18805408000f108001330b1481001a0800d8d00697480a8080327700059c80a0080275307d22c85100800119205bb4804a0202b8002aa308bc002818cad40030cfb43c01560800e87207558803269856c0024963764008a228428000608010f300e41c800a08000c712472880601263a80086be36b40018080118d45f104807c08003fd05e47c808c14d064007e0801b3b00c5b0814e080052f7812b4802608003df1ae5c8800a03078c00180804a8900237c8044080033b0afa6c8058,
  0xbbac040026080da15000a0080360802a6506c3bc80220801fff007e3080a4080074f002d88803a0803599004254804e0907bed000048805674c98c040cb6556c00e0081cc2500086c802e0800e571f8df881e2096618100002c80c6cb27a80004080920300b940801214ceec0006091207f000030805408002f9020bc8805a05055c0050080010d08001af04e04d00e408035e7030e6c80180983f5b00001c8046087cb2f0001508006080015108001c903807d008c0a278fd0000148034080187d0176f480560802327002908802a0af24400161e6dc80044090482700005080c02ddc1005441dc83800120800a3d03c84c80ae08005d5db6ee8800601cb84004808000ad08000fb3b07cd000c0811c0300462c8002087d100004080c6130006a8801408001af08002ef00872101002d74a0011c08007cd027388806036cc2800b20582fc011008085f900746c807e08006ad0655b8802a0282dc008e0380580014aac9f000cc,
  0x8005d501011880360810ff7000d4c8034ccc81c002c1c835c0028080016100d86c80cc357b3400b4999354010a8d23f802c858ab3800c60801a1706e3c480240804919000b94808008084a90001dc803a0800a810019508002104b4c0060080134904403c802414ff4400720803cdf00044081f67ebe2c0026080a6250041f8800408001b7080065500990100a808001cd4ea2f0804a08039af00ab6480d803bf74001808043c70033ec804008115a90001bc800e088caa100002080160800c110028d4821c0800133080030100be7503d212cb28002022f0e8000abfb05c002c23ef7c00061288a0007c0803c1f00c3d88018080a2af0027a880380809509001a988136d99974000c0800c9500308480b60aeb9b9000008801e08003ad0121f4803009a68150000148102080468b005428805208008f5002ea480e40800071588744801408048070061348028080701f005b5c807a08386000c00d24a0000a,
  0x8075e50038908028080095f015ae0800c08011a54117c8808c08001b16b3030801008001af12b8508042083f553000054800608015b511148080780805efd006f90800c08002095ef9c8805c13dd4000301a91a001d455e9e8001c760f80000c0801f3910d8f88020080a91b000178804c0801e71000750800c080269f044868805410c170000e0802c6907d92c806a0676e0006256ede40064082b3c000c080017500ed9c809c08029a7000b0480140832ab500026c80460800139032af0801e080004f0d3f2c803c08000490340bc805a0fa488000808042dd03c0588028081c1cf0000d8807e093d2c004209b02801b844e418009a63a9a403120800599016440800e22f78c004216396000160801bd90255cc80380f5b240018b4d39c01d4656a1c01260805a29011de080f60be6f400e804854c001e08025cd008118808c06b110001c7b60d80080,
  0x80102500429080140cff58007629c1b40002080931f000848800c080228503ec20817208c91c02c4080189d06d61480c0080ffd900039c800208003ad70d630800408000e557649880860ab544003a0801357310b788050039508001e0800035080010fd7512d002a025028006c0825b290000a0805e080027707752c801208004a300de00803c0803581056e98801a080022d05281c80d208007db07943081260801a4d003ff481660ca0f800e00a28f801023bbacc00a608014a10024d880d808032770004c881165eedb4031c080199304c344800647c6e800240ae0600072087b7b1000054804208003c74dd7f8804e080281b00a944800202be08002208008290bd624801408008dd001f248022080623b00d42880020800b1501a644801208013870371c0802a373d5400280800ae715d254808cdd23f400360295d80010080219500241880180e4e28010a98402c03660dc3e8021c,
  0x80b91d0001348010091dc4f00002480501368a4003cb171d4001803b264007e0802f1101bb7880220808c89000894800c0803c0d003b4c8078034a1c003e08001f70205a08064149d48005a76428c007a1800500096080e76100410c800a1f55d0001404e3c8015c08005930390b085d0080279d0248b0803008009c7001d30801008020ed0608d080c60897ec5000084807ebbe378001a171764000438d30c00180800191063cfc800608a83910000908006025dc4001e0800175051948804a0838cc001008006792e905c805a0807d1d0033c08036080a9850017c480920257f00028073fe0003808025310fd57080522c520c002a705708000e03085c002a3079d8001e080063d003ee480365dc56001da08008150309a48024022ce40130080144500ebec807202f8e0001e080002b071454800c080338301f43482120802ccb000d58804c,
  0x32824001008013af0096848006080003b080031d28530100600800c7300b04081ec023ad80014080071f0020c0801e08169f1002d5c804e0800c41009178800c1333d000840800709cf1288842a08b3b6f0000b48008a23aac0034162b64001208072cb001ae880985da408001202df4400160c4c9800124923cc0006d4b0f80042080025f1804d4802694fcd800480800115080016f02055900ac08006174e333080080d2320003008003013abc8080ea119e840030080493d0029a4804e08129070005b0809a0906fc006e080344500d3a0809c0803ebf012b7882dc04c130009a08005570078548042080015103310880aa080062b0111ac801608290bf0006a8801e01dc64001448266c004202ef30007e0801e49095d6480880800377011904832c19cc040214230cf4009c080a00100a3d4800e0402b0001208012b506893c80282d7644000c0800dd301cf8c802c,
  0x85284f00008480f0080247900611480320a47b850000088090080215b0022e880482a464800121681b400880801e2f02b68c80326cc530016c08004a90800653003e2900440361f000a2596cec000c08009590044bc8040080018508004fd0198cd0024080909d000414804404279400a0080112d0022a4825e562788014608019db03e8f480120817041002b18806ca6b440013e080156500115480162500f800720800283d2f954806c080a07900e49c80060b6c70000e4cbcd4000a4e4f200048080003d3f303081d008001eb1c10f0801e1682ec004208398e300013080a8081b433000860822e082fe5100008c80540dd5ac004c3ae33c0030080010d02fb1480de0801fd30a0cf882fa08017ff0056348024176c64001e080146b297c30807208038c900ae3c811008063770082fc808805e77c020006a1b4000605dcb0000cabc868002208003c71489d4800e8522480036,
  0x860d8700012080140812235001d4880d648486c00421bc978008c0801b91004370800a9b4ad4007e08015170184208068211250000608005c9003b7480160c16f8003808107530003c880ae13f99403be08043e1000c30808a076adc045880ed3c00540804549006f44801c0802221000f0c8012337728006c080010d08003050498310018088bc0007e0800313043d4c80180826f0f000084801e080871f000b2880620800bdd003a8480640800679002d3c80260800fb3014600801006f120003808007f70b03b080180800ffd4a9a40800408001b100e658800609eb9b100000c801a08045f50015b8801c5f214000b008045ef002c2080120c1bb310000048058081023d000384813a6cdb680004095c2fb0000308018078ba0005a080147100161480600800a6300345c802003802c004e3ac450002a08cb7c016c0815f6b001e84822e035f2802880801b9d003f48802008002a503bab8802e,
  0x1f56c0006080074f0bf7f080381000017779de0803408021e5016608805c4f6fc00022080001d080009d0930cd005a025758000c08000ad051450808a3d623c008c1799fc003c9b1c7400be08000710b4bd0854602f154039008033f10018248014046654000c0c208c0034050274002608239c5000790801608039eb0084848006155a18003c069b40000e0800f7f0eaf04802408009a3a7a2ec800c5625ec001e081c7b70017d8805a1562b400160816c39001308803c08005d509e2b0808605a3bc007c4d451c005c0c91240006081fc330003e8812a063a5c000e43259800060808af500281c807c0423fc00268fdba804560810c1f00062c82d40800713103c5c80440817d7300092c805808012df00729c8012082e4530000d8802a0808e8d011d3c808a01a9d0003608120b3002f6480083b9e6c00780801fe70328348018724ef4000a,
  0x606a2c003e08145450033e0805808004c7006e108050080064d02b2b080e20a0014700000c80fe080fe27002c90800a07e68401ce0800359080037301a5e101340803f37001828805e0820c950001148330b84ed400720804b0d0003a8813201b7bc00027f1cf00018080009708000a7018aa10028049d7000d8080076d37c2608008039f70001608028f70175d48008073abc00060805f470211a8804e0800e3b059bfc80120803983012278805a0767b4001e080058f0085488004087f22b000030804e080b6ef000c5480020801421003b90801e08004c100fe84805a057e00000a8149ec01400804e5302a5cc80e40800cf100e8cc82760d80f8040ed7ae9c008a0801ef70008c880481a4848004608a90d900003c8078080044f004d1c801e27dbc0004a0803b39006dfc8042081413d0002088046080015b10de5c80023f1b8800160800827005ea4809008001077c1f7c800c08034190563c4805408003a116674c8018,
  0x80010108002a5088d5900023bc50c00460814ec700370880301570080008943ce8001e0800c95006c5c80460800089052f8080e404e64804762fdf1400f4081fc09000bc481b60800449019f68810a0807d5900091481360834180090080187100d848802408085d3002b50800205d2b4002a029be8002ad4d19c000a048690007e03ef1c002c9e6594007e08000674959808046080002b08000610e739d00200800455024dfc801c4d8b54005a080018d76ca28800e08009438a4994806a0801d71020d78807a08009770bfdd480060810e490001e880a613b5c4002615754002e62fbdac008c080159b00349c809a38eff800f2aba34c00b430d694013e08000c7080012501c82101c8094a527000010801c0800be10131e8806601fc2c00080800ef90018f4812c08002a500b26c800673049800701368480018040158001274cc94001e12f9780006,
  0x8003550df02080140802d8900c9b8800a08002e302c2a4800e3a1d28006a08000d30800233051edd008c12e0bc000a0800035063678819a45fc2c01fc0853e3100014481a008005b300e78c840c08039e50456b48014983a6400303b0bc4000c08006cd003d04809a080095f002310801ed51c14008c08008e90029b48010080430f005d84802c0808f2d003434803a0802593016dd0802a08038b702661c800654beb00012072c84003c794814008c080bf5f00209c8070c9bc4c005c6ff1cc00e20a2180049401af6801f282e07c005a04084000040800943026988801a25c7d4004020f4240078c7d4fc0030036c54003c080213501fc5c803e0800d55146fc080820803f0d01a9c4803e0835fa50007c08004080064100d2d8806608086750003848008565664004606b370002c0800185dd33788070080059500496880244a14b0001e0c795c0066,
  0x800f170da2a08022785124005408006bb205824800cabdc2c000e964a00001e02c7740006083bc11000398807208127d30013f4809008122d10003ec802e080380500925880f0b1205800ba2ac894011010f36c00d078747c02c00800a39004ce4801e01db88000408042cb003d80802008003a10268408040080032908fdc080249dd5c8000c08006a1004f20814c02b83804240dd5800062090e9c0028080026b0350dc806008044830075b48006080385f001b6080066c9684001808007e100219c8014082eb130008e4800608033eb07fc108070074eb0005018dd30001e03e8240052080153716a5508056080353300319c8016212178000821900800de93304401cc10d1fc00140aad4c017e08557870001b08054080247d059e6880ce040f9400360295c0004008090c10015c0801208063170014dc800e08011ab058f008010,
  0x803f41002ec080240800a672bc4a88108080b0870018e88034080000b080044f25f80100b4575e680086080653f0007f4803a08032e9045318803c080443f01ce60803e08001df18e38482e20805e4502326081e008a1b37000020806c034148046801d068002a0aacbc000a085b93d0000f0802c73fc48003c08003d100df408028086fd3f00015080360d5d7400060805cf90003a8801e12a20c00180801fd3024654802491a0ac00240801445001194805a080ba61000168807282731c001208011a133dbc0803208c3b4003c0800fe905a724800a9f79b000081016c00046080002908000df085df50068023a9400be080063d041d1881800dc458004a0377cc02b00800eb7010af481ca0800c9d02782081ceb625c402a00b8fe4001099f9fc005a080043f12c150801a03887c0028a95aa40042037a28005a623f7c00263cbd6800280800b7b00b238805c,
  0x1866e400621bfd48000a080e431003dd4801402e54c001e6ab2f000580800053174e4080203ebd800084048a28021a080063db0897483800806ee3001264801e052748002a080094d044df4809a01ed80004a0805fb30009448024080526d00089c802e0801faf000e88804a01d8b4003c0291f4000a07a20800300ba588007408000d3094c60801e080125f3936d4804c080d82f000cfc80241f908c006208001010215008024080065302f218802808072d70032588042080059308007130037150032080004303c280c148083dfdf000270803e0802209000ab48040065844000608020290099488012080803f00b3dc800e08002e31c3c7880a608026530188c480181841ac035a02f5f8023070afa803240800d2b0dcfd080460808c99001e0c80180800241b7a86c801808964c000808069a300049c8022191af0000e0803c0d0097648010827a24000e0ab368003c,
  0x800a6f07399c800c4c3bc400e208013c3004e788254080137b005cb08112a65f6c01b874141c017e0bb62001bc0805a4d02ed28812c08865eb0000308026080025109ae1c803c01ff0c006475a0ec0026cf5648002a07af9c0016080040908008f50043c9004a179f3c00065c990800880800e2701f8d880a2080c8ef005cac80202a07fc0022080fb17000c0080360c40bc0062080017b03f43080f408c388700001880e441592000500802beb035780806c08001e76a57e8812c080801500041082940800335208d4883a214003c003402f754004208008bd0f4608800e0661cc006a0806209010938803608040b10291248084021414000e080002f099e48803408000ad7bd3b0803c2460a800180807033006eb8802608001a308002bd00ad8d00483048d400e208003cb00d63880e4080007f0efa0080f6080436901f7c4801a08000650c8d20804808003777b7bd08048080b8f70025c0800a,
  0x2d810001a085e2c03480c2acab00000480ea75506800ba08010bb001ea480c406f3e4000e0468e0009a0805d550008c4803e080616f000e30809a0808c0b005a84800e044560003a08004ff24ac5c800c44d27c0032500330000a94452c000c06044401203d8e0400b60800373033bd8804c0800a7f251ac0800c2f6dd800ba1791e4002a08005cf0041a08036080041911a2dc800816ecdc015608019a3002158836c322c60017a080023b00d184808408003fd0a82b48016101e0800143e4970003008008ad006950802a04f9c40070080033d03cfe480183fd794001808000e30800377052c2d00e602849000480800d1f003440800a3c2b2c001206cac800c0080026ba72ff88044074c000058b073900012081667b000144802a888ee8005a080187100e664800cc6a2fc00ce0324d0002802aea000b6,
  0x1f634001b604b38c04b08675e4032a0803fdd001a2080a8082cc9b000050803a43e03c00242e5bac0036194fe8001e09514990000248006080235300b1608012026334004e080002f08003f10ec2210014077a88006cb526e0000408053e90052688044080082994a390801c0814329000b28803c04602000501f384000100802e8502b1a0802c5cd2d800960800269056a1c80040801ad50a32fc816a080033d9d3ac084600800ab500330080c60801c0904200c803808030370071bc802a4f4cf0005408014bd09c548801e037c84000608018850026c0807c0800335009a0880bc080134f01a29081844e0f4800120801d71008b8c80320809f610002c080540802eeb0030f8801c082eec10001e0806c08004690310c880780811ec9001998803c0804601006de0814007fa20001e01cbdc00222aa4a000320803853016dd4800a5ad4e800bc1ee150006c6d15b80004,
  0x80025114a37c801e0978d870000108010080ee0f0002d0802602441c00960bbb6800b40c989000460827e990007a4807a0428b0007030a950001204086c001808011ab294024804e08001370800335014ac100424946dc001e0806989000300802c023428003a08003e517e1ac806e0800b2d85ae5880520dea1400060837d8f000048802a02f904000e080358f014068828e035e340070080006b0bd9848440082fb8100005c800a08002234d4858802401a6a000608543a0021c0800d810641b8809808039a10072f8807e08af06300004c8024035e4c00100c3bf4002a080621d01308080420800481005c04804a08005d5487a98802808012cd03529880080806f3d0059d8800a0801a6900263480185af4d4003608025cf057df880140800cc705a2b0804808033ad005e6080945a4cf8001e26c37c002c4468f4000c08000d30359d4806c0c0d72f000004808805cf7c0092,
  0x257c8000408005a700c7208054080062b02cdd8803c0b76000002651b8c0010080283109bf64806808000e303283c800670a300002a0a606c001e05939000e4080229f001e288070068d18008008002e30800377017bd900eeb7473400200ad5fc05da05bf0800240d61d0001a08000590800287117a9d0072025f48001c02aa20006208005810f7a44805e080097115e9a0800e08000e308001370d386500363fb9f800100801231003d08800c212fa0007208008ef020ab4809e0801bc500670080880859e3d000150802a08000970260ac80aa08018e500dd18800a080be9f00a35c802c081dad10004b480108f96ac00080800a9702261c808808018a709972c80600801c331baf448002085ae5700015880b21e65f400904418ac003008014590234e4800818860c00040800ef90015b48014066214002404a63c003054b7ac009008e19c500003480a8080443f035ffc86a8,
  0x80527300c9cc80141820540054122e1c00820806bbd000240805608018d9012584803a08003377627e0801e67af4c000c01fe3c002a9c84a80014684c700042c9bf3c00100801dd7030d5c801403aaec003a02f970006008000ef0800139074c1101220801b5915497c82b8080add500280480462c7ff0001a08004e10d717c80a80800335005d14802a07cc18001e080026b12ed648388081a65f0002348006062ca0006687c024000608072e3000318800640a5d4002408008150062ac806808092ab0002fc803a080151f0036f080240800db758a478801a0802653018e148046080073701dc88801401f94000060809f95005a648034535bb405f008034910390f480420897080016080162500fa8c80085234b4003608010030e65c080c4080008b9d35a8806608c2bc0020080732b00037c80c42362a4008608041ef00252880c408018490f42f0803c080d6610029288038,
  0x808d79001974801208066b901495880420800e2f0024e4801406f94c002e08014e70eed70801208002930282fc802008cda7100007c80780803f5f0021f4804c080360500dee4801e080004f080008bc42139000208002a1015de4801c08010692a12b4800c080124700482480120806f8f0040b0800ca96308013814cfb8006c0801e49001b908030067110003037473000920346c4004e0a25ceb000010809c08012710018b8819c080011506fea0800808045a3043bb080880801085013980802402b188001808009350026b880aa0a651c001c09e3c4003c0847f8f0002648050243b8401e0ab0ea402461cd468000608004eb034d14802208000e905137880302953f8006c21f7500014080348b043dc881f2137e04017ec3205800320800595dda11c8004080123701adcc80500759ec004617c790001e15cb1c00a8080141b007a6480140801ad7012acc8082080014b080017b029d190012,
  0x3fd5a000c602bde4014a38dd4000820800265059cc48002071a28006008057ef000668804604662c000208000c143c508801608002a5008b8c8054ae7efc001a0ea76000300803c850026008064084b743000048800208000f108001df088f1d00820808021005a30806008008833385b081d6080bcd100017c8640080023b0101948210080538f000804801e14e42800320805ad3001bf48004a920fc000808059ff000b54800c0806c29000544801608327e300004880620806b39009e6c800a08384d300009080081de840006602644c0042082160500007080100800af3004b90801e615504001e25e9a800141306d0006a0800305071124801208d68f1000048801805b1e80038024598003c0861ceb00022080480801337001450803a0802573000ad4804a0801f390c3ff8809608021e5035734812c057fec055808009490037dc80580e0964011008021d70f80d481da081cab3000110800a,
  0x8123d90001e080323552dc01ea080007112e058803603510c00360801e4f04d5b0805a04ce84002004b9c4007008018b9000cb4803823519c003c08000dfdb0a0c80420ef4b0000408426070001f8802a08007c9002f9480120381f0001403e8e80018634e28004e080204d0255bc814e08005ab02a3c082c008105e9000a40829e200acc005605fa08008202112c0062080044f00e41081b008000a3101570800a080109300bc048036048870003601bb1c001e09e9c4d0000188014189d60006a09b40c008402ff1c000e08010af28cb888042282454008a0542f000b8080008312a1a0807a03ea5c004c1c8dec002601eab800360bf3f4300000480580b73cc0090029a9c010208001fd0209e882c43ad7c003500802b8d01ee2080040800305080035b0064990002083ed49000044800ac24a80000e08002f50d99848042,
  0x80473900a54880780323b800543b54a00044120a48008aa0bbfc007e3f5398000a08030710199a48038039bd4003c05fd5c005e08002e346f89080300ed630003e350aa40058080003b08001c1162d8d004401e53c0304197244006208008690d9850800a087095700012c805c3921340016080789500058880780834c5500022880243fe1c00048085ba4d00003080f60800727003aa481140f34d4000e2491000040043980001a080160f00329c801e3085f0001e08174370015bc82687524e4004208003294cd88081a60804dcf003af4804666a3980048080163d003f1880ce023b04001c080335f00048c8006ceda0800322e7054004e0800a8b12065880280810a7b000b5881860802ed3084dd480f8080002f08001c9281e65008a5b18e8002401d23000c44aba28020008003e5016888801208053ff03316c8162d7a2200100,
  0x8009fd9514ac8012080026501e370800a0800709007fbc805a087a9170000788018087f3cf000048800e0dc93c002e83e1a0003c0801e17003dc880ce08001a30188e480fa080154303f5e880d4283e5000b22c21940356080586d02932080a642e6f4002a1175400032046f24004608021f50010b08024092191f000018802a0c19bc00a20800ddb1b51f0807808013190015008014080015b023d38808405c39000b8080011500f420800608021af03786c80ec34b304003408005bf0f015c800672610800180801a870426d880381761b801e0080ab07003088808210104c007e080028708e39880140a3780008a08f895900001c810c08136f100164480fe080033d03caa8819e080026b08003d100d4d500ba26e588004201a6e4001e080006d3a0a98802a08f25c300001c8264080092b046ffc800405945400180b3994006601af28005a66d0a400260801e2b0212388088,
  0x4de38000e060e9c00429997b8002440ae60004e891f1c007e08711d700015883d6180000721e88c80660822a870001b083de080067f00a65c801a08011ef001ee0800c04f768004e82220c002a2aed88007216fd84007e083143f0002a8803003c568000605e0640046080055d117480800e080003b1f92c48016080015b0125e88012080038b3e56448020098274f00001480660268e8001c080055701ae50801408037ab0005c8803c98adf0000a080e16100378c800e1460000046027cfc008c0b1244007c611bbc049408001cd02a274801e080006d07e400808208000e9080014b0e0c05003c080109d50dd2c80200348bc004e08006a304b488800c02339000580758a0001445bd98004811930800300805afb0128188016083cdc00ba080049307f42880020800dbd11821c80120803d33001a00801e313174008ed99338007a,
  0x800c610136c080242deaf8006630d054048c0819517000184851c0369dc003a08002098d5ce88012ad16e400060800373080055100775900246e6a90002ab482ec0006639c30000274381c00460801387009600801e080003d0800059413bed00620801727037900800a08025010730a480320889fab000058801808505790002d880340806c83000750807808002dd075f008042263a54009e0bc6c00028835dd000ba2efa34000ea96ba0007e5efdd400cc0255f4002eb33d3001e60800b3f02817c81765f4fc803fa45aa64011453016c004245c8580092078604001808002570459c48004250bb4001822b2ac00140800b23177d94802e08002338abd488014080006d02f560801008013ed026940801e0803b8100141c801a080009d08005cb024d11005e034c44000e080c21100210880660805c3300427c800a068cb8004408009230ab3708064,
  0x8011c504650080aa091683300001483fc08012af010bbc82ce206f58014c1641800012075a9c00042dd26c001211b6b0003608027c50e922c8044c8f13400660800481007e7080360804193027b2c80060b490a50000088042025274002208001150324f080120a8e64003003f62400966b508000844f1478008a064dac0036023ce80026030fc4001e17dcb0007608017ff0b8e8480f0c5f90405820801f990bee6081b60ec574009286d7f000240803055001748800c0aa470000a0548dc000608007db04ac7080c20803fcd001a3c8078080229f00593c802e0801241011040800e8f70c4008a25e590002a0800a4941180c800a080c4bb0001c88002050c84005a03d3700010080fb930000f080180857cd9000060806206001c008e086058d00024080180804339003db0800c0802e0d012b888008332cf80054,
  0x67924005818f9cc007eb27688002c175dc002e68f56a40008080d9910006748544080133703fda4804802de7c002a10e5b8008c1464e00024a63858000408023d500891080080c3880003a080467f0004ec800c0804b070025ec8024170934009208028670024e88024038a4000540eed980030c0d4180052080079d14ebcc80740558d400120835cfb0000e8800c08003e50aa4108028024ea000120541ec0042080085daae0f880e60e1034007e68c590010603c68402d2080211303be0081980802cef00115082ce0800bb900684c80482d3abc003e060098001008001cf0336a88012080010196a524802408004450053f4800e5af080000a3fb24400240805435024084806e080854b00030880060809f4300dda4809a080240b01ba3880ce0803079000604801c080454900078c806810cc2400a00253d40012,
  0x800e87005f78801801ee18002e06e49c00260feb1000460a96ec000c055e9c000e6b18b000880800119029040810808001bb021270801e080554f00039c801a7df8c0001c2d92e8002a080363704941c800208002f9041fb0804608000bf08000e513ce8500960f54a80014080006b08001e7324e91000c086c83900003880d80265e8012a2b92e40086080f6df000b3881cc63ec7000380b2ba000160f201c002a040aa00008191bd0007c1f504800600800eb701588880c0354e28009c081f277000de0813a0806f8f00415c80240c43e75000004839c08217130004cc808e080f7550052b080145a2798004c08614390000f08032c22234005a09b398001608017a505d09c8024080004907d09480b40343ec0002080153d05633880044d8dd000cc6404b8008c08000fb19dc20810008023bf001e6080600800679ca0da080020544f4000c,
  0x8002c50063488032b7fb5400600800071080034713e82d004008037f1024204808036019400f6080025f052438804c0866d7900003080080831cdf0001c0803a080211300fec480a41934ec001c0801b2319b36c8276085554f000360805c08011c502b8c882a41d7ea0037a021124003608004090ddd8080040800a7f002088803e07088c00160b02b000420802d9d001a3480c2080db850023a880300800089c810b8800a08016d31f51448012053d30005c769b98007205a784002e0809a13000258800e392ec4004609dd7000141663d800b8891798002c1b32e00048083066b0003b08010080079d069ff080120f66b4005c0811f7500222481f80d7ddc001c7ddfb40006c10c20001e081f0b50000cc807e080096b4c6188806e5bf48400dc0801f910029c480320800bc32621f0821a08018df000c548008080023902829483b84835940116080786100415080b4,
  0x803b9f006c4c80d20805281004ca0806008001a5126560801608000a308003ad046cd50056cdd8a8000a0801a930c3abc802c173704000c248f2c000a08003b900aad08006080088394aa0c8032094840000a0807faf0071ac80080805e0d000644805ebb06e00020aa1760004211218c003c0cf54400720870beb000040804e6bcd5c003c08009775aceec80783f543400a20801dd700de28801e0800757002584801e0804451006d008040195a80004804f0b0002a0a83840012168348009008010910037088060080006d080010d55426902be028ee4023c08008336974e48018080276d00086c8036137768002408e93ff00004080240812ec500161880360593ec007c0800aa9007e248048080092b36a584828a855af0004e080285b0006bc80163e84e80062771e0c0042080028701d3e08028080016f08004ff02721100142bfc1800e80244c800544414b0003c,
  0x8633c0234021c44003c08ed557000034802408623cf00013480120806c770185f8804c08033670052e08024080bbf70001c88008359638003c08053990008f0800a08009fd64ff7480f008040210058ec803c0811aa100186c809c09c1b9300000c8156588900002c01df480018163da800480764080190225a3800e4a28700003e0801e7103c1cc814e0808baf0001f8800e0b9624005411d8ec000c1d2f0c0286100000b080003d875a0141100814323000da080340800db701e138802c080299b014de0809a074334008a0822b4f00052880442876b0000c08050b70010b8806608032ad002b04806608016d301b020800a08000830c84fc803c032814006009094b100003c800829a9d4008e08000b51208b880020801ecb004604801e3075e8001c01a6d000480e1ae000c00800e87044d60816e085dbc500012c82fa080021d048810802408016af007338852208030e50006848020,
  0x8f3c7f0000148018025e5c002e0800503051e2880320804bad004dbc805a0845a250000a0805408016c30c335880a6080922f00bff481a60803437000c2080c02bf120023e3f378c00024a0ce00198cec030002e06c99c003608073c90003d8800e08002b304003480be0807f150024f0803c0817d970004c880f2080188500278c821a08052c30027c0801208000bf080011b01abbd0066096b70001409d0e99000008801644d5640006080d3c90004b08014452b58003a01dae40174080221b000834806c064cec0146090f5fb00003881da080218506a15480e806cda4007a0723b00012081341d0006f4804e08010390a097080280811659001380806608003d7095a248018080808f00048c80741b538c001e080011915aea0805e0827d63000594806c080033b00669c810a0803e33001c28813c08019c700414080500800727002ae0805e080024bd9aa248110080016100dcb4814e01f3680096080cd57000324817c,
  0x8011d10090608012080007108000e53accd5005002b0f40028080010102553c80ba1e86e800780802a1d0012d8802c7ba1f0005a32347c011a6f6b9800ae080326f000a7c80d607c0e000560800c0b0029b4814e11b068002488b750006808b4c1300004080040801fd30202688038080d261000bc880220870f51000024800c2f99c4003c0801669141f3c80f80935e3f00002c8142634080048e08002f9232904801e08205930016588012a2d0ac00220800e27001d4080062cd5c4009c08007ed00612c806e08f8ddd000020813e096f1c01de080023b0800335040b790138080337900a698804eb3a114003e99b4a00052081e7eb0001448024bd6b0400144e49f4003009055c000a301428005008007d39923a880420804633046124805808012bf01634480320800101072da082da03117c025808000df042e4c80245651f4005a0edcc0003203efcc000c,
  0x32e1400380800b4712f7b480b202d948005403fba000203d232000b808ea3890000308002080007108004c707f4cd011a083b135000058804226c3e400660563d8005213fdac003e080062f05247880120802113000fa480101d753400a277ad80003c08000a3562bd880f0082d533000bb880260285d4000c080010d08002c502803d01de08e9f6900001880fc0800419080043f004a11012c0803d4300f70881e201a83c016608011e701fe78802608003590a4f54800c3b22d400360806a37000c28801e0805cc9002084805808008830140f48002024ad800100805003002d7880cc0859cfb000150802c032b48007208191ad00073c815c493c3400161128900006080d1d7001c74807808019511e143480ba08000710460e0815e3c9bd402e2080094fcaca20822808022850010108094207eb8004897dc88003005a6a8000608013eb17cd3c80500851d2d00002c80040e03f40012,
  0x54874007e0800241006fb88004022230000608065f30236f4806602b42800240801253004ad08018c9d6e000a8081196f0000f08050025a300016081762700044480c6076ae800dabad74400ca0eae7000b6080615501063480f60800ae7001828809a4d604c00020800ce559ebe0804c082993500007880f034fa58000e080119b001d548058c6ed9c00f60800241044f108128080016783afa08252085fda30002a480ba0a40bdb000008805e0806f53002304800c0809cbb003804805a08002774518c0803c07ed38000c083faff00021080620800a490029cc80483fbf4400060cca900010084350700015080180834ed70003008092655084004601a730007e0800e0926bca4804e3fa248005608070a5006d84804008296870001ec80320814281000268850e080440b002c9480320803551016fb8800c0ea3500288442a8000100845aed000060800c6eabb80036,
  0x43141800200802753000668801e0b606c00181c29d400b2600d68002a01fe6c0006051b5800ae15e31c00380800d55002c24804e0bb900000a1faf94002a0c85c800ae1733340062bc0888059808004b100361881280800d8503a9a88016080029508002ab00f87d0024391af40002080023903868080280808c5d00069080c203c1fc007e08001c9010810803a0837cbb00063c803e0800185018740805841cd9000540800419006408800208008ad0131bc80220923a000380801c81119b708028080118d005ee080a808b86c1000090800208004a3005f6c801e5972b0001208061ff000874802a0804fa500254880301700c80066080cb09000cd484ba0838f801700219c8003416353000d213ab740038080005308a91c80660812e9f0022708208080017b012780808c058468004e0ab7fc0048021ed400660810df5000f70801e,
  0x28479c0428080050300391480ac08010510159fc802c08070ed0066f4805a06e27000100511b0000802dd40005a8f6bf401ba2e88e8001280067c006c37bc84001e0439e0005c080a3f100441880760800493080051500792d000e080380b037a208060419ba00058081dda70002108014af5c680034080033d141ea0808c25b27800128b7b4c0034080069d03483c80201e7cfc0084080668b00370c80100809c2300459c806e080376104c978806c080166f030a60804808006f70c7790801862ae60003ab4294c00da08005db004628808a0f5d94069008122f90003c481da0800305008090813c16279800140f0650000c0800a3d004fd88036080059517524c802e080da8d0040b0801e080598900c7ec801861a82c001202880000600761400018134d30000848ad00000a26210400120804f090038e8804a7c3994002e,
  0x6bf1c005a1e589801c455003000e408002950187b8801208033a30077fc8022080028300c600805aa2450c00920824d0700063880100802441001488801213b264004e1a8038000c08003fd003f9080500c1eb000120800611002bac804019b3b4003813bba4001608103a3003990800c0300a8001a8f393c007c09bfc3100000c804e0800d2d47dc30808a058ee4001438ab44008e04ace801be079ea4040c228eac017c080078d0978d4806a0b47f8003008034c900799880d80800f0d001578802c6b2f30000408000c70800119030e29003808005fb010858800406ae3000140800265077c48804e08059b300dc6480340802b4f0006b4801208004fd41028080c20801c73024d64803a08983a10000a88026258c1c000a080259f0181c8800e0801a4d011374803004141400643fce64003e4e6e3801028b914400283744e402b8,
  0x800ed524c9e480080801feb00316c804012c87c002a11a04800c608000e96c41c480ba08219eb000c18800e08091ed000fac85500802ddf000a5c801a08026ad008cf880340800373315240828408025cf103dc880220800dab0048cc803808345650001e4807e03f1d8002a3afb44004266bf90007e080122b000e2c802e0598f8008a2c990400183bb4640006ab7608006808007450063e8801e0802e3f046f6c8088080038f009b7c80b6145780004e06d47400a6025d8800c608043cf003ce480600804c99001d94806e02af50005e080062b00d26c80320813711000470816608005bf00549c81560800bdd04f608805c2226e0003008000e520e240840e080062f01fa2c80400226ec00380802e2d00071c80ae0868e150000b88006080076d02ca4c8052038ef80006c2541c01140a8162d00000c80b0080127d0017d480c020233c00280800dc90036cc8048080a8d70005ac8024,
  0x889cef000078804408007cf06b470802208029e3043f74801a080f5f9006238800601d3d4003008a152100007c80d0080134f00c2c480084a2b5c000c1bad8c001802c924000608099cb0047688036080102509da548090244304000c5ad3040018080afbb00b344800621c578006c2f70d0001008006d301d2508026d6d0fc003a080336b0011d0800240ac44001c08000891e3cb480720819900054025bd800ea0815a570002648096080098900586880bcd2c850001871e5a00004021a38005c0815349001ae080a2080090500211481fe09733630000208354238f580010081e92500070880484a4438006c4b1d1000200801a23003410802a0813b6b000c5c801013cfa40008082c03f00046c80e808b599d00003c801408009070196cc8094081096700159c80020803e0500656880fa24525c004808009f704aa6c809e0c2998001e194bdc0028,
  0x802cef0375c080062a8574052e,
]

theorem S0 : RSFrame.seg 52999925000000 52999925997796 0x410410000114514114500114504000414510414510504104100000114404110404104100514104100004514400410414110514404104000010410514104510010504104014514514410404514410504514104410404104104410000010404510514514400010504004514500104104104110414514500410010410504010410514000114510404114500104114410014504104104004110414114510400000414104514514114514514504510500514114514115515415554515555545555545111555555555555555545515555555555555555555544555555115545555555555555545555551555555555555555555155555555555505555555555555555555555555555555555555545555545145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999924991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52999925000000 52999926000000 52999925997796 0x410410000114514114500114504000414510414510504104100000114404110404104100514104100004514400410414110514404104000010410514104510010504104014514514410404514410504514104410404104104410000010404510514514400010504004514500104104104110414514500410010410504010410514000114510404114500104114410014504104104004110414114510400000414104514514114514514504510500514114514115515415554515555545555545111555555555555555545515555555555555555555544555555115545555555555555545555551555555555555555555155555555555505555555555555555555555555555555555555545555545145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999925 * 1000000 ≤ n → n < 52999926 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999925000000 52999924991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999925 <= b) (hhi : b < 52999926) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999925 52999926 RSData.cov b hb hlo hhi
