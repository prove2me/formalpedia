-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065431
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:15.446823+00:00
-- url     : https://prove2.me/submissions/fe847e91-53fe-4684-9c14-55253e235a01

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065431. Every even n in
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
  0x2a29a0003c080134909280880420800fb500bd3c800e0b5d5bf000008803c047e70001232599c004008002e30056c4802c0801d4b002b64800c082ef0300015480220804b650004c8801408173d70011b080400800b15093db0803c01d29800ce3671cc006a0800649083b08811a0842dc006e083d55f00006880520802fd1000a74822a0800853198da083d0080063d24de00800808013d900cd3080c408000ef032d188036080020b01527c8132080e6ef004848803ea8ce2400362e5eb0005eab1e0c003e020fa8002a02287c001e02b9d8004e082577d0004c4803608012230223a080400800493004fe0800e4a76ac002a0800241049c10807c05e188002c99b620001008000c708001c1088981000c397f380036080207d1361ac804a470e880022080017b00ecac802a08001670800185018d5100080896991000040806c08098bf0002f8800c080006708001a302ef31001e088dfc50000f480522cc370163c,
  0x82a17b0005d0807208001af69273c805c0803d21030724805a08017b90045a080220802d0700f35480020805a7f015658809a0806d7f000d74801e165a98007808011fb0177188026080f1ed003484804e7bfa70059408001cd02af88802e0801cb50089ac815008003fd1338b4806c0800101080013302b35d0074338fbc0010080434f01a3c4801819f644000877ea8c009c0800d3d00f3ec80e808028bd036bdc80e6080ff65000758803a327f24001e080a099001b48809808008a59f17f88034083d687000210804208002e7420ffc8006640020001222be340008215c14004e08030d7025f1083a608000e90100ec807e08001a5024ca8803e5b723c001606a7a000060feff400181094ac002008104e70004cc8012080075502a980807e2601a4006408019a900a3ec84aa080203300be68805c09e35000240800347010dd8801c0e5590003608000b30206948032087ead30001608024080076d07a408807c,
  0x490c280034028b00004808024c500135080381a4a00009608000d30800107017a35002a08013ed02ba80802a407b9c002e0800841009ab08212085bec000c5e11bc004c07fe6c0054080006d2de51480020800d550019708082080b309009c0c8056080016f080036d0375a1002208011a1002e8c80ea21958800144a3b6002284c71b00058080445102eaa0822a081631b002adc800a3a693800420d9164000c0800ad906255c8068050aac00180200b400b816983c018e080065506a27080d608006b99a5d1480c22791a000540ab690900000880d865e9e80064107b80001aa34df4003a0801d5d013458803c0800c730057608026080468d0008848004080099b03d8cc80182dd074005a6f6978002a08086a7003e1c827e0a5f8a900000883a209c1dc005208004c74ef930800e2dccbc002e080188f055ed8801e0806265017fac806608002570065d08060,
  0x8000bf12ba888022020394007e736068006c080169700aec080200e4e80005803c810000692c43c004e2198b80008080003b101eb8801208002510858ac8070085025b00003c813a0a8aa0023808000a308003130b079103b4080327b0044e8800e080501b00040c80360805b3d013e40800c0800ce300b97880cc08050350013f080060ffadc001e08000c55ea6c8803c1372700066080383500070c806c08006df002bfc800a08001f7021f48804a040c6c000a080038f03f870803008045610005d080060800ae5069684807e08001a3042c7880260804945000d4c80be08000ef08002ab01d341015e1c85fc00b208001df1447e081ee0802ac50bb994802e080047f5a71e8809821ce48000a081473d0001d48020230c8c00fa0800a937e873080960800dbd004944819a0eb75002200800bb9019110809292d6ac0054080c293000a6c8028083abf700069c80b408008cb00246c803c54561c000208ae3000b4,
  0x80030500ad80801e0274cc00340808dad002934800605e290000c08000832a328880662dc00c00189c030c006002eca40006838650003e033884002e081d6f3000498803e080351d000eec80fa0804333000438801e08040bd040ac4801408196e1000104808e0815f430000a880120808ba90003fc80cc080122907299c815c0801af30032f4800204c790014a080052f0da074820408056f3000d3480ea0800089045ac0806008008590a7a80802245b6c400c6051e70000c0806c290125288018170718004a3778e4001c019794001e08007731ba9e080f208016932734848034032a9c004402417c01204119dc036a0808be10003788006081177f0007bc80f0201624004850a5f40020578584008808063e9017e4480b601d6c000820800397005b4480323164a800ba4bebe4017e0ef3580050080139f0211d8800a080582b000dd4806e,
  0x8dd680018464b08006088c5d8004a3364ac00460801e3d017a1880484f17a801f403ee40001c08002dd056fe880363d7dfc000c606d5c00320a0de0009a3f416402cc03682400220800d870a87b0806e06aa8c004c08098b900261c800e0837657000080802a08222910000dc800a01a83800621c204c00100816240026080102b1eddd8801003f708012608006b93769ec816e08001af151ce080ea066a2c001e08064f1000450802a08001a3039c84814608000a3cc079081540dd568002a081d13b00114c801a76e98000a21bf65c003608977e70000d0803037e890012086baf00492742f0c004e080012506c710801669648c000c08005ab015dd4802a0801da700e298800623bf2c00020255c8001e0ae4f4004c0d38fc0014020e4c0046082bc3d0006c0808c0800b935222388054,
  0x80434f0048388016080004908000c108433d023c0804b490017cc81960800c890313c88282080184d00099c807a08eb585000040808a080161b00562c801609a50000240800233012258803204230400040c30fc005c0654740006d46a9800180801db700d648801804abd800182e7a380030036218007cb869e0000808038e3012650802e08000bf08001c1059cdd00ce08093b500419881b408095390002d080620800a4913c2a48022064458001abf6a7400520805705000690801803c2a0000e294b2404020800e4b001c008018080097700c3b0801808002d700e36080760818cc5001d4c80143ed08c006c3e45bc000c0ba784003a0835cc50000a8807230f384003804454c001e1a1c08000a0ca44c000c0800ab500daac80440487cc00100a4089f00000c80383184cc000408004d5080060d0033e5002c080006108000950489dd012608002810b0f08803076fc280040,
  0x9c55002ee0802209002434804c644de40078080085f0eb53c81762a9980005e1a066400f23698e0001205a7cc00220813bd1003708803e08001612da1bc829e080d48300024080ce04d9cc00160d9038005601e0ac000a0993a80006080f1e70001ec802603c520005a07c8a4004c613614007e3623e8013a90551c00460806e2900bf88802c0800a1f51e2c08052028cec00360800c83023790811462e0680158092998009a080097104e0e48008d534dc000c9d1b64013608335ab000150807404a61800600800233018f088064080219500282085d208b1a73000074800a255138000605544c00320805a3b006608801c08001df07434080601a4c00012008036d10006c0807e0800d13004e54801a0800773002e10801208009490d175c80a6088d367000060800208008bd0019b4801e08001011f05e08004082d0a90001088068,
  0x8094630008508042c011140010080088307f9a480120804bb5002118800cac7f1001680c2c4000bc081351d0000e88010060d9800261ba19c003a0810873001158808a08000f110164c808c020ce400c002fa1c020a1e6de800340803c650036c0802c16ac480010081b52f0001f88060058f980072082bbd900024c806c080ad450004d4802408001bb008ab4802c08008cb0084dc802e067b90009c325c680054208e9004b699ba54005008005950fc64c80060492c8002aae86a4003a0801bd10011d0802608001a30ee9848034080106903b664803209f21801b0061088010c08001a57a2b0081923c05c4005001c814000603b0f0000a068b74004a1000017982a98800a029454006009f1ddf00000c802a0800b7b005fa0802008004fd00c86080100819699000300802c0807393003668800629781400660800737032b908180,
  0x80011508001a502e285000c40361400d8275ebc04aa080010f06c690802a3ae54c003202d0880018080017b046f88800a35d3cc020a04b78001ec52c8d800b408002e303d5c0801a08006d301ad4480360c6c20001001f380000208007278d8a4c809608004490151d080121a6b6c00425134a80006ad857c003c03d5f400280804f4900038480bc1dbae4008209c3a800386f9b98003c59c69000f408001b701bb28800608000172f2644801a08019b50cd8e88018080cc43004648809a2d11f4048e081c41500161880107c6a28000209a96c006408108ad003d44803242deb80136080044f506d6c80a208001396d7328803c08013ed005a9080ec08002a13f47d88030bb6da8005a080085f00e044800465847c00b43c8754010408026ad06443c805a0d43f80094034ad000c8100003d06ba808252080081500b0fc8036,
  0x54cecc07560504800028112350008a080073710b68481100805ba3000b8c803c01f99400ee08007db0078788012813e4c003caaee6c0002083013f0003e8801608322f7000234802408020a10035f48048080063d1b2f4c803602a5b8001e08007b5001d64800865e48400120502580030126de8006a0402240056080004308004250d70c9005e74a74400e4251bd4006e661508008a0755bc025808010a502515c82020a896000780823f1d000090800e080085300337480de2b10d8011a153f1400a20800e8f0032e081d40800b470024588078506a98001002cbf8000c0801ad502c7908012cb92a4000c21f5ac000e080013d08008050106490042080457f00a424801c080a24004208006cd0038e8800e07cda4002208bf55700004880060806c91012954805a66f2b8009c082a8f9000a208008080273700c9d080880801279001200802a,
  0x8089fb000234802a1d5f20000e080254f00390480400800e8706828c815c0e54ac02120800f9500705880f00802c77009218804604ad6c000c080595d000d448156080160700d4b880420803a3100182480d4033cbc002a08003d7009418800408009591309b0802c3646b800300805347006dd880220969fc02720800239328b108148080d20d003900806814b210002a083426b000184804e080010f080011503134100241daf98006434b99000a2087688f00012c804e08000892895f0800208079cd0012ac81e00350fc00160800d2d01f26080140802d1d02e4f880b2080163d18ba3c805a08107770005a081b2080048b010bd4805a080811d0147888042da6e84002a59ce30001e021f2c00640800fbb02ae4c800608ad200050067580003408007c900421880180801db30044b88006061314000c08003010127ec8024080118305e734805a0802291002658802a0802395000fb4800c0224f40098,
  0x8c55130000208048080028d08008270064f100360819c810000a4800a0aec3000080800f4d073b80802e1fb98400b41a475c006e0800b5d047960802808017ff005f70801e09cf24000e2ca578008208004d5005a248026080008b08002e3103b29001c080491f041610806e40d00c00060d3628000a0802a9708ae648054c945cc00aa039a48003c080025f0800407007241001812ecf0004e04e03400186fa934001208231d900076081960611f402dcacecfc004802d2c403662ebba001f2080259d03000c802a0800527003c488020296798001e0800cb536727480ea0800b1b0145488018080144d007528801c08020ff05e0b080200801dd700b0508030081d5630016d0800427a488003c080184d000bd0800e0a808c002a0800fe90015e0809608002a154f40c81020f367000544d9cc8016008000e9080013d051ee900f808003050586a880b4080401b02e490807608b018300003c8048,
  0x1bc900020038830004e08aa1c000a1356600008477610002a08001a3028684800c08342350000ec807e08022bd077b788040b54ec80018080326b008898800e36672400be0800ab574196081e60597fc003608001cf3d8ac8808424fa20002c0811ecd00051880227a733c000610edc8000e3d2074001e08002930fed20800c025c78001212d0c400123550c0001608048f70019d4802008001b1a1095c80606c442c002a07bec0003008010af000e6080280806fbb000a50800e9a743400280a2204001e080033b024d98801a08001d34db3f4801ed31968028c0804a03016f20815c0801591233d18802008034a5001228846c080215908db108024081774f000258808c080017f0140f0802a114d04004eb2cb4000729a6784002e08000c1080010702b98100a4080274d0057c8802e101f94000e081f400030b6e1200060,
  0x801c2d001b5c80ba035c3000428d7c64001208037df018bf88016080025708002bd00b2d5000c1e7944000c0c96b4001208016970015a880960ae8dc00b6082c7f50002b080880802fab04e0c08062080333508da6481f0080ad5f00273c84227f905800160a99ec008005688400d01d624400540905ac000e01fad800100834b310000488008084248003a76b4d4004a0a9fd0002808004c104bcc0804404ee18005802974800086d9a78005e080008b01e684803c08107fb0011c4806209ec0000043a6368003c0800bb9003d80805408015650d04e880060800ef9016cd48078022d340014080005303888480780f6704001001aacc01b20816d3300044080180801e49001c10800a0dfac4000e080006d6c83e0800c178b68000408000a378cfc080021efcbc005e08001df0a4400807208028d900414c812204a00805a4,
  0x35d5ac002a080174104de20803808716cf00005080464a022c003608001fd0a7a18808005a9c8004e0804ac3001c34801e5498e000a832b5700268080092b86d54080360804253000bac803c08007cf038fdc800e080943f001dc0807008004c7099ba0806c04b468001208001a30c4fa4802a0800eef108b7084340727a801a8080003d0a1d78800804deb8003a0dc7640048100012502a8dc80140804ccd033374802a0800199025528802a08051110085e480d00801fa5001854802476d85c0014081520b00065c8028185d0c000e75a3e800100800e210c6828805408000e901af108002080df2b00046c8030028d24001008004d501077c80020803517040ad88028120f4800b4080cf0700609080a20801b55064a7c855a080013d080033d00f8f9001c0800083080064d03b4c10036adb224000e08006bb0998a8804872d378002809c97800a8080093500400881c40800047069a00805a01ca5c00e4,
  0x78c4b0017c08002a50bf8a88036b2bb840078081136500014c809c07b71c007809a9f4000a3d8fc0000203a19c0052081e22f0001388006080177b0035c4800e0800acf01f610806c0800509162358804e0814f3b0000ec813008092c3011c6482b8081bfa7000234805607bd0000285e4130005a0800b4700333c81c81dc2d4039052b984002a0803e81004a288042029ff400142a4d2400520801a3f0401b88014606280000c674b18005a08010e7026dec80240800851016d3c806c09cad3700001c8036084949b0000988048080d033000ce88054080055d230770800a0a99a40002128978002808004eb00fd9880320800265011a1c80ae0800c9d0ed3588012dbe84c000a080005308001674e12f100e408003ad0344b8801e1000017268a7c808608376610000808006080028101282c806c0805cc300b53481da65ac28026a25b7b40180ba288400ae08018d7054e788022,
  0x800935200218808a0804339013114808e0806c83007128806c0647d000d22e055400200810b2f00092c815a080536303364880060816d3900011480128f6d1800140802921016360801c020b980062080040700eda48028080067902f304804a08006fb37fd00801c0801da5000bb880140801f9109c9a0801201afec002ea02de0004477c5a8001c52e3600122044ffc00fa080a11100052882b208103270004ec82489e5f9c006a0801aff000960808a0800089080011937d9c50020080033d30703c80cc0802b7b000524809002735c00d208002dd01481081960249e400b40800bdd0074c4801a08122d50014c88034080c895001080802609d0921000014804001be940042543030001e082154b000294800e080119b0017a88012507a4c004e0800971010a6880ac08000df080010708f641009263a814000c08000c10f8d7c808a0b3090001808001bbc7954080067473c401680800371026464800a,
  0x25e7400040836f7d000174801a09139000285e08c000560ee8a401ea08003f10675c08026080790700e3ec81aa080004908001eb030da1032a0800ffd016a248042056428003a083f9890001ec803608004190039488012ca3014000c02bb84001a0811527000b7880040346b0001e55719c002608276fb0000c880169294cc00d818f234001408001b700d1bc800a086067f000150802a4e09e4013419949c022608022670017b880020811b21000d0c803408412e100050480260800dfd0d72d0807808007271ce9e080040b79d8002c02f840002a048bfc000c080422f0059bc806c01f93c009401ebdc00847136940428080019908002cf048d4d021a080009504e438800608002a5046ac48086081b671000bf0801e0803f0b01a09c801c03a58400360800b93008850800e0f6d54000c08001fd0c1d2c801c097100500000c801e08020c5003ee8800261f60c0066,
  0x11b3d4007e06589800fe08001df0f181c800408000891994c48006389cb800322af40c000a5417a00020085f9cb0000a080ae354d0c001c199df4029a576f18002c03eb000006384b84007e0803001002638801c0822cfd0002408032080013d00cebc805a0d0ad800520806011000e9481c20dcf8000320628e4017a290cd80370080881f003eb88038083aa8f0000e8800ccaabc0003c080d8d7000208800c08018eb01b1d0802a02a85c0018266df400520aac580014080009708003df03f161000c08021d70346a8800c080468d009370800408025b10031f8800c219210004a20b5f4005ac7c3b8001008000e501e8e880720832bc00f8030d240010140c34000c080062300b07c808a08004090a3a88801e080d27f0047ac803e04f3d0001e74714c00360b2b58007e1bef2c00b8080e16100023481b8,
  0x80116f00f1fc800a02f71800060800e2702262c801e272460006001dee0005608c1f400a0068fc4001e036588008c08039fb000460802808000f123e0b0811c1634480114080483d0034308058024f000344080e0d7000e68831c080007114c1c081440801fb5174048800e13d9fc001e08001bb00e2a08028086d69f0001b080aa02fca4002a08001fd00c5f8802208040f700dbb4800850a9ac00120c12500046080015d06615c80cc080c6eb0002c4804e08004c7267c9080062ed81400ec081612300023c807e08005570d3e50803c388538001e0802755005b048082080ae05004e488098b5491800640801069457ce0800ccfceb8000e100000dccff94800c080123700b82480dc08003b379854c805a026fe806ba0809bbd0007a48024080063d002b4480020803419000c08805203b3ac001a0800713003e5080481000011080006bbd9ac10036080793f000f04807e0828b2f0003e8803a,
  0x5ac4c00060800683cf12a080640800095080036d0252d9019e10ef0c01be0800aed002260808408013670029988088080074519981880e07b7178032808034f1001518808623707c00180849cb500040480340d2c6c0020083d0fd0000d48024080060d008a9480a00800fef120b7c802408000df16472480380804045005b5480281b14940014093496b00001480400b139c0072080004f59059880960807f790003cc803245b21800220803d2100087c803208003c708005bf00bd410034080e77f0036788014080899500c3d080541572b8004668751c0024080144502cba4800e080305b00065880d60ab402900000c80c6080d3fd003a208044080096b02ff4883720800a4900916483f09da71c0048080035f0068ec801c8165c4002a447168001802a1c800180801cf91445e8805608002bd049544801060e604002008b9940076b7ab6000c80801edd031ab080127af46400060806a8d001a608012,
  0x3b8c000641be2c800120800b03335dcc802606c728007808001df390aa880340809f77007c5081344832f801ce0c7a3c0208d9f734005a06c61800847597e00032019abc002808002cf00582c80a801a9c400441ba634003c0801183006694804e01d0c000360800427007bc4838a080033b123c4080168496e400c6054228002406b7c00078043770004e080f3c100036c8002089a8a9000070801e080399500187c80100ab4140032142990004033c030007e082df8f00012c81682284a40192a03b00022e0800b470615e4800e0802359022868801c08007cd0093f08020a3aa10002208000c130bebc805a51e32800200800233019d48803697265c00220917133000018801a08d571f00002c80180221e4003c0c00c87000004805a0808fb3001858807e0520cc00301db2d4002e0800ce540f320801a,
  0x80392f0157e08050b248c000180811fff000170807003df5000b00c733000040823ffb0010c880545b42e0001e080c03100066c805011cffc002ad0b7900220060e1001fa046ab402e208025f9002f6880540844f00046080074500312c80025fc3c000100809a550001e0804e4ef60c001e465b58000c3a971000c892716000b8027ed0000e08901b700002c800a4ad6000014080025100e828801014a5b8003c080042576bb40801201d97c00200803ff1004c1c82a6080085f054e5081d214cd24003833e8f40126081a5cd0021b0801092ff7000242a3348002a14fe8c002a08092e7003ae080300800cf10165c080500802831006460842a0fb9c400564cb160003608071c3013c34801e0802e790051f880160286a400142682ac00160974faf00001880242e6050002409ba1f90000188014,
  0x81d07b00021c800c69531c00c8500b34000a9c589800c008014e301e5b880240e6cd000200804d2f0130d0801c080621700025880183c7c08001406646000240800955019e38804608007ed0cdbcc810e271050001286754c0014080b6ef0009dc8066c79318001cb5ede0001e08105e3000354803e0813bbf000848807008034e10180488024080045508d48080060a7c34006e754ca80028080021d008fb88026ce3b0c001c080083f01656c802c0805b19022c3c805a080285d019a488042080164f001324803c01d59c01260800977055f90821ccae3b8032407e250010608010c145f024802a08000e9037dd0805adb1f2c0038080125302cedc80cc0805411008474803c06f434017805fc7c00420801183014da8803c08013f3066270801205ad74000808373510003d4801208007ed0033288042080baaf0013cc801c0800dff029fac803c0803d850046448042,
  0x8004eb00b7a880362b7c4c008a0802b33007f088002080f6cb00112c801e0800d03039ea8805801f7e800a201dcc4006c38d7a4003e080594b00416080120804db100044c8040083bfdb00024c809c18cdec000e08010b10060f8801c01e270025e086bdbb00002483600802f0b03f024831e08009eb09cf18817a080f341001c2c800e794828000c084469f00007080180801f01028e2080100800293049440801401977800103a3e78005c0800017080038f2887c1002808018e503f9f0802a0800853063d7480620aba6b1000008802a5835ec005808177dd0001bc8032615830002a080033500815c803a080222b0536b8802a08097d9001adc80e61f0418005a0389a40018071234000c04126c00960a456001d407f94802b80912c8030a09244cf0000248056080d9eb0007e880400736c80012033f54003c122e74000c0800b234859c4801a65a3a00016,
  0x1bce40026052310003c080690100d538802e080007f0ebdc4806806d7bc001608006c5002ca0800651eba400b4088d9a100003c80e6081cde700032081ba080038f0a7cf480ce5ddb10000a0226d40002682b58000408002b3023b508032086fbe10000a480ea080050908219880066c026c00be470eb002302e84f001b608227e300013c8100119cc4003609b359500001880ba0ffbc40024330bdc00060801445036e70803601d4e400142fbc7c005808018131673ac800608086090006608018085600f000090803808000fb075e00802e080cc2b000bdc80449a2ac40058c13914002c56ead400900df7e4025c22be94013208002bd08003290259390014b6ac50007008006a116ebd080a41857c8003c0800af15d299080900817fb30001f082040276680096080043f6bda848006080064900a73080de111ac400940800347008d548012,
  0x615f7c00161e0078000208014450435c4802e080015d1095a88056133a2c0036938950000c080bf89002648809630df5400160308a0005008002091415808168c4f250003a08001bb0344048062831fc80022080267b002c1c806e1741d8000a0800e270f6ffc809c08047e1013aac806e0810fd90000d080fa428a3c05c01d6fb40054030fec002802dbdc000615f2e8001e0800f5b0029f4803e081f69d000100801e123adc003c080041b005a2c8028081d9530000fc80020a155ff00000880360908ab700001c8082026fb800600800859ca8a38802c0800e8700391080a00806db10058508014070bf8005e82c8cc00e406912c015208085f900bba0810608030df010194805a08156250001e080e00802a8302d620806008001bb84242085aa0800175080091d00ae9d004803485400026cb70800180806e81000c98804653e854005c08016af0012348004,
  0x80091d023508811008178a30019a880780f828802c20800e5910a874805421888c0060080014b03f69c803208007578e6228803004046800280801ead001968802a08718670000b48090080076d001df4851008000e3085d0480500249140046769b48003e01c474005208024b5023f88801e0800829004674805008037f700545c80280daab4004a0442e8000c080289f0266608012096e5400160800bcf12a6b08260830dd0009c02b1a8001c5420a0000893c1f000160946d4000861252400040806f9b00fbdc802c1199840016a2d1b800727583c4001a2bd8100018108040001212cfac0030b8ccfc00120809733001af88040080c0ef0027a88014080044f0088d0814895baa004c208001cf394ddc82b806c51c0014c7724c000a0802e7f0410d080120800fd900831c80020abb8b900000880d004e738001a,
  0x8005c943ea6880a20847b07000054803e680468000a080269f01227c80867e43a800906c000800847a2ac0010e089764038801ae5c031abadee0002a28964c005e01e8d000204d873000040830413000828806008010732bba388080122ff8006a08006652ce6a4803208016071a9090804c74119800023c985400340812f970023ac8030080158f01875c80320800c5b8c33a8800a646254003c08119990000e480202bf3840004080435700105c801a01e04000365992240036b33c7804ce04507c02a4084cf390000fc80061245480030080015d054b58800208019ed004edc8012080281f0064d08028080092f02c9a081040801d3f001fa8801c08088eb0001e080120801cb500140480480801b4f0422ac802608044170012a0802e04d70c00120800b939f13e080b0304d8000843769780034083f1210001b080b0081254b001f308004,
  0x8089110002e4800c0800b1b00158c80a60806023026b68805607e01c0030081090d00031c800a0e12b800d408003e501096086ac080025f00dc9880300879d8006650289c00c62af3f0000e08001af080035f00ce75002e157098001408002d7022150800c0800a3d0687c8804c08033a1015840800e080229100241c803c01cd1400ca0600a8001e0802b2700b81480500800859017bfc801c080a37b0093cc8002080006715088080280803e8703ddd0804a081127f000a9c80183cc6f400882f7ec4000e0802b4b036dc0804e0e900c00c05f10dc01e609ec48005e11c85c0246084b1000068e8ce4001e08b7aa5000078806e052fe401d80800f4f0bd9b48326077a500006080f70f002734804c080445300111c8068115e64005408098e30005a4802208057d30009f0800c080020901c968806e0810f7b002ad4802e080c18d000b40801231926c00140805fe300fed48016,
  0x802a13000f3c803005133c000cd6ac04000e08001e701cb98808808638a1000168802a08039eb00360c801404f28c00ac080365903aca48012080013d113e80801e0361bc00323934a000b4127738009401b5d0000c08bffe7000018803c0900c0007a272ecc00c40800ab50059c4811a080018d03a1d0803008020e7005af08080097b50015a08185d100041486c8083722f0001f48028080cbff0001a4805a161fe8000e080b53f0001fc800419bc9c005604a9d8001008008bd1e70f8802c021c200018a54a50000c0814c39000758805ab74bac0058082d41b0003e480381f900400062652c80084082f6830003d080840b73f800880800ae7484f68800c0330c000800b8240001c080628301195880182135e8000248ed3400303ca89400420801f670009d0814a14668c001003c66c001208001a50109088026,
  0x7ae60800980801c8d005d6881a20d37ac01b629689800f60eb6bc00261641500012363b0c005a0803541000de880281fa568000c092756b000030800808002f5080065500a7810046080075101c584808c0373ac01ae0800089d63f8082ac29f23800367d7f24000e1219a0004617c1840056080030508005b3005909001e080b49d00263c800a080e639000a988014062ab00084080151f002a5880940234c00036086f32500002480560a3a68046008019db0458e8805c1daf10002a25b91400b408001610ec884800a080004916ed20803202f61400460800185080074500d351003808244d3000e00801008022a3003420804e080060d01f4c480c802ca8c00d2ac72d0027c0800239041738806008590d1000068801008000fb1dc56880200801df90e1218800a0a6b2400240fc9840038080283f024ddc800a7e8c2800064c9f8c0048080690d0027fc8030,
  0x490fc003a25d3a00038020050001c0802a83023268808c08113cf0009a080a05cf2e000260a06f400121b38b0002a46fe740016085aa330001508020082112b0004908018080006108002951bf041000c0806073006ab8807c0800e9b1bd4d0801e08028d905528480f608021410038b880120199bc00480800d55001af4801408a19110000dc805e0800065095df0804458025800ee08001395522c481860800fad00d98082b20807f1300189c830208a4a801020c8914000401c1ac00268636c000520814e730003cc802408006556e38d4800e0801bbf0763e8801208008ad071ad48036d176680012080010f036634801e080c64f00017880120800ed506d754800a080037102e9508086d00a14007c51666c004a068378002e080134900278480ae058a400014080277f000698804c8d8e8000246fd818006e997c7c01a2d5a3380164080058fc4f6f08034,
  0x80d04b000760805808565c90000f0801808000e5011880800e0effb4003608019150adc08801c08003fd080ac0805a0803eb9000d5c8096979e6000180800db716839080d20335dc002c080118d04ae9480a6027f4801bc081f891000330803808003f5010a80806409c4f8033008000ad08001c102fd7904f4123a300046080253d01191c8032bc1080000c08dab8001c039c30001804c20000140f62080006080011b063c348048029cd400340801e2500399c8006522798002008000e90386a8803c0803d73021f70806ccab4280006080d2bf005e0c803a1ba458001a08024f500637c8082140b80002ad194e4004a099da8014a0824ac90002148088080011b04b12c8110080f35b003d9c800a0801b7f05bbc0802a2a6b1c001a081421f0016a880120800a5700691c80ac08082cf00029480ea08003e501f4b8801a062da405e0510bdc006e083acdb0000f88042,
  0x80024158bc6c802a082f501000348803e01c8ac004c077a0c001e1540f800020806ebd00161c801608a528001e09652ad00000c803e5c2a8000ee118c2c003226ec40006a080d5490004a480c0080b2630003fc83e00804a1d0007fc826e08cbd7d000030803808024d707882080a208001c90098cc8034946e3c00420801d351a2e30812e089734001008064ab001a64802477f0dc00060a91a00062080b79500022c802408051c004220afd0002a69280c00421000011d297e8808808000710ad3888006231504005a08013f90028c880025a950c0052068d00001808003590bd7508036170f040038080069d033f4c804208083d7000a108384023a3803f608014d509b4348042028c7800ea23cc5c00180800269031b0480600800bcf00770c80400806d0f00273c800c0e37fc001808f08bf000024800e080fbc30001308064316e780014,
  0x80245f087af480420805c5102864080186285500046080475100444c803c7d4b7c001a08028d900264880660810b5f001e1c804ca4ea9400540800fb300c69c82ae0802d71005530811a080187123030c815601ca30029a080107900335c80044f4e8c002a0800083080022d044101001a08000e503661480482d9b54013e080011505b040804607c68c000250ba30001008066c50015f0802a080477d0421bc808608002e31c5f50801c021378005608a2ec00040a108ff00000c800808182390006f4800a08003fb310920805a083ea3700003c805a080169700caf8801808402c50000a8806c0f1290001e08255a100015c800608011a70042d880480802f27071b388014848c300016062c34009e08004a9049a98811808009fd88a928847c08141b900056081a4be5d280082a4c0dc001a08005ad0080e080be08003b3131ed48012080016125de80800208013270030f4801208011690122a8802e0a0a040078,
  0xd7260000636f934000408001750b4f9c8042080bbed0056b880780531d8000208044bd007a14802e08013ed008508803608005db00fef480062ffe8000240802fb3000f18804208001190488dc805a080001d1ab800800c080010f030468806608005cb34f4348096080004308005a703bf71007e0803aa9000b7c8144c0a26c00d25cafd8003855917801d8880a2801860848f40014292eec00160802fab0005b88026080427300046c8006939a10007ec5a9bc003086e184004808019510df7fc8024080652f0161d4807608004ebd895d0800c049bd8000e080059f0050a4805404c98401120801c1900363080c60806751003cb480028e37c0017e31a3dc013208004d50032a0826409502803b4078870003c0a093800440e9bd0000c08017e1000988801c080015b08005b30154e100060800107010e54801a187d60003a129264005c073b040018,
  0x8027ef051750803e0806dcf00082480540801d0907b044805408003a103504480120834f8d000140800405194800062a939c0066080015d08003df03ada100140803d7b008d2880581d72e80354c23fa0018808fb4d3000010801e0801d21000fec804ebf2af8006405ddb001b060c030007e0843aff0001a4805028d714003c1405dc001c08039010069548042ce9b800038081a2f300055080160801ec102b6d48008504e5c004e061688004c08007b535e860802408006f10339788014080446502ef9080f408000530bb248801a08007f7630de480669ba9980030081f037001108803c525350006605ab5c00120219800030cfec60002e08005b306006c806e0806c8f00524880240808dd9002da0801208009d932f06c80180800599080adc810c9aac7c01940801625002dac84e608010a3173840800c08001f7028028805408001df0c8180804e3a80dc022808018c701d804805a,
  0xb91d4007e0800cc70a9600801201ad5c00dc084191d00006c81b0080015b01101c830c08008bf003cb4801e080076113dfd0838c0800b8907272880660515cc005a0a92b80016afc9bc00782e7874004808036af0012b480620271d80006080b9cb0009048018082e89500069480822c6ef800501e6d2800460800c419258cc803c29a45c004208000b32f040080420801ff3000714800e08005f30800829002f21002209242bb000024805c0808ee70023bc800601a15800be080018d0281f480080800c2f375194802808377e30001748036096560d00003080b01a13b0005408050d500b04880ba08001150c0e3c802a1309c001a2094f4bb00002480c8136d540258a4ddf402da080023b08002bd0095e90020a7447800667f08ac001e080321701b8c080466244d4003e08243370000b8805e0801da5019dc4800c08070bb000474804e08575e300022880a408035e7001000801c081e29b000e88800c,
  0x800f4d47e8fc800c083ceef00026480200801f49001d6c80121b953000283cd320004e080051b68130c80320810213000e60850e080221b01140c80d808008cb01a694808c5b0f7c01cc080181d0742d480360803d370029288014026d70003a0802e1f0192b480c0080036d08004ff005545010e080009d080010703a441001a5ff29400ae0557500030080006d0f7ab0800c085fc9f000038801e3c9d34000a08003fd0081a880080800ce327bdf8800a036fe40038086f8a700002c80340818e870000b480bc08055a900848c832e05b84800320800fa136cc8c80c0080795d001f0c80880801979008124806c0fc5dc025a08000970800455062639000a0bf0f4001408021a100c7c48030086b903000034828604af70005a0278c400080804357002ffc80a250da88003c02a5900018039d400078034cd0002808002dd007200810a03993400100800097017afc80307bb9dc001408221d1000a848024,
  0x8002f509c3608012697bb4004a0803ec50112b88024815fe001ba0805a67000e4c805c0801aad00509c803a0800373169e0080541ec43800260801b31093f6480e208010e70bb278803c0808b5700153083da08eb81d00002c8006080313900695080160811ef3001a64801e0800511005b08800808013df0193e8803408003590f81f080120801d530479dc818016c35c001e48b1f000140801763000ae8803c0812fe50002f0804208058f1010504853e08fe25d000030801a080108701d8c48016080524b008f708008057c400018080094f027bb0801e0c10de5000004800c081066d00055c80b203db7800f0100d2800480c25f80030080002f080003b059599007e5488a40042080b0050015788060082c97d0009d880201009e8005a04868c017a08070e5003160812a0802d6101b4bc806008026d5007ee480080881f59000044800c043c840024098ecc000c0839feb000194806a08c7f0005008031c702c1b08052,
  0x5d2070000e20e0c4001c4a1924001e0807c8b002760800c01a0280012080159b0041dc807808002d70a81ec803e1af73800463069e4003c08004191bfcb4801a0801d3f079580801808004a900f49080dc06dd88003008051d3000e8880a808006171fb5b881040dcae001740a043800522459ac0116498ce800040823d0d000ae08096080006108001cd02a2f50006167bc80176023b3400b4112a5c01a8bc69c4006e08005770034888024091005f000020821075a400001c0806f170014288026080019900979c801608000610b30108018080008b02412080cc02ac78010e1c1c94009c0800d6955eabc8060080157f05a294801408006ad3c224c808e0800b57889830810408005f30442d8806a08008ef11124c801e08083650077b8805008158b10003888010073b48011606590c0250081b5d7000b1c803828623400360838465000310803c081b0b3001318804c,
  0x804963029d188056083f03b00013c809c1b9e3c000a080040915f900800c080534100dd28809e09d6b1b000014800c042c8c002a94ff40008a02f87c0030034684011238e2d805a8080b27b000448818c08051970010c080180800cf103af908066080094f0b488c800608039dd0053488012080004f03789480065f1038001c08010f31908308002be090400042900ac005a080157d014d9080540822913000be8809c080006d08001070e48110014507ad801563882a4001c0804b40066080b54b000348800c08032b300684080380801951170fb080040e48e8001208010390010a4803ca40b8c003008002dd0109d4805c095fec030c0380cc0016284310045c046b48001e93ec7c00060801e130027908044081ba7f000d18800a09ab44100000c80de12bc2800540316b000320344b4002a033d8800343032d0001a89620c0046,
  0x80f8dd005a188116080007108001a3073bed000a080110502b848801e080013d1f7d9c800267c0e8004c051270006c06fe5801820815edb000bb4832e356868022208005d502becc800808001eb0453ec805808000fb033c84800c081d8690001ec80c601b7b00098058180003a0806697003ffc80fc0800eb742f0fc801408005b33bf084800606d760008408211f70002a8800c0397400024082183f0000f8801008001eb012e28802c40000027035d0c066ac475c00642225f400c208007b5339ec880420800259009664807c0fcb94000e082e445000a90808e080ab5b0053ac809008005a704d5a4816e08000e9080010105f2090120080b1790007388438080ae9d0002b88038104d3800580a8e2800120802a650318e4803e123ad8000a08000673568748048080d84d00039c8042080017f3bb32080541ca8c800907baa28009208a0c40018148c34002408004a94a120c801c08030d70005ac8006,
  0x8036f705341881b802ccc8004e08000e319dd7c834818a90c0040080bd4f000aec80060804ccd0010e080680802683001fd0803a0800e9505307c801a080141b000e78800c067f70000413dc58003808061870002a8801808255070000f8803a0804ed702e58480061e6d6800ae08436510001d4832c080055d006f8c801ea3f2f800220800c6d0034ec801808011390464948006062f58006e044efc00340800be106525c8120080313901023c80029583f000f0117470029e03332401bc08007730e94fc802c080dee300016c804808034630127648012080d9a5000170807842d1600006081678900133c8004267b1c000e08001a519baf0801604229401ca08f330022808007eb01a6e080a60ba7d400500800c2f431c1480120a38369000010802808121d90027c0807208055390296f4800275da9800240800577003f70805208021dd000a74803e080251903fb5080429510640022,
  0xb0914c004203d12000040c2dd8007a0800a990541c480d6080027700b328800c16aee0034a6ca74401d20803c850190988038080502900044880940245d0003e0802d4900f52c801e0a68e8004280869400040808413004cd48086082d00001e70fb8c002a08003d70d0d90800c181ce80030100008b02ad7880160802c2f003b648030080108700326481741e3834005622dd080132080008b0800679020dc500c425eb94003c08889c000c080060d00dbb480780aa7b5300000c8096080181d01f8c0815e15302c00be0804531007ab880021174e400247fb73c00180801b4f01a4ac80ba08000c701c8b880045d6b10003c0801609273f188006080aa3500111c803c080136902394c80121a87d00036053d9c005084007c0190084178b00042c800c08636df00002480ce080075702a850800a0803c89018d4480080bbb2c004826690c00ca,
  0x800ae500bb8080482398b00014080289f0931a8807844c3080012080854f000244803448ec04002616e400002208030bf002964801e08000c708002f5036481000e17fe040034080004f4883ac805408010a504704c8006c054180078080227f002aa88228083a459000048828a26452400646d074c00120802eb10018d880080a90633000008802a081908b00062c801e08046b1002cd8801e5bff5400640801faf01aff4810208002ef00af20811a1a3d6c0180093471100000c800e0800c83004990807c08000e508000f1012f19001e080010d00ecac80087a9b6c001c0cf414000601d0280126080036d00753c80680844fc002408048070075ac800c0801e7102e7fc809404674c003208045ad005f8080100800067080006b18ee21001a0287e400304d095c00960800ed100d5a0801848a610000c0800709441c58803001f20800d2080a76b001dd4800608006cd0cfec8803c080201b0092508036,
  0x80a3ff0026a480340800b4702628c8180080b9510002c480f0062f9400e41582d401020803bf5000b4083d80817acd001c50803252910c003608017c900db40800409b5f47000018800249bb5c001e210b18005a679a14002810b11400745a27c400dc0800c0b001644800804325c007871c5ac000c0811cff00026c805401e29c012020158c003a993720006e029b6c01124717e0008a07e7740038085ae1100005c801e0b1fa0014a08012c1412fdc803408000c1016cec80c81adde400165dc3a800c0061398001401b140005827d11000080800175014c808084080150500555880840299b00094080026b09400881f408005d500286080c0081d765000ca080040828ec500082880500822237000338804c080144d03c72080c20536140132060278026a05446c001c44d57c008c08035dd001d9c800a,
  0x17dbc4015227770803c00802ccf017348822e0805441008174803a08000e9080023b0dd6b90090960a38000808294970007588034080547101a6408006095ea400020243b0000a01feb4001e06bb20001e08007277d90c4803e08256ab0002488006082c56700010c807c01c6bc002a2e9b30001e0807fcd0004d48072080565f009990805a080d2e30002ac80181d8bb4002a08000c10d6458800806149800d801cd98013007b618005602b51c005e2800003d7bff08224080013d38484884aa080056500ac2480280801ee30008dc80440800cc7033aac802470d89c000426bd04006270889800a81543180016080008b029b44800c4de5fc0012349590009609c50400fcace81c002008017cb000c1480060807c1900e2408036142c6c002e0800f4720497880c0cf664800480628c80030081f8590004c8800c24c870000e,
  0x166c5c002c081ea010003ec800c0803ab7028334800a10d80800b408044170004b0805a08005c949b36c85b40800e75170f84807ca2a284000e0803e87000a6080160800a9902277c804411af2c00360d0280001c08037df06e6b8801e1952940008080138700183480460801343000db080cc080015103427880427aff4c001e08015110012a880540cf2d00008080094f3a7e608012dc1e9400521543980098040d68003c08006111472f0803a081afcf0000b480481aafb40078080660101a3ac8092080244d005968806a63093c000e077348001008009710c4c6880240804bf700e880807208019c70b871c80360800065031110800ed8c4f4002e08000bf0963d8806e029114008e08000490d3a4080a40808ac10014188148098568004808005152bd9e8800659559c0002090698003008023a713062880b202aec4001a0829ba90000d0801208a74790000748070,
  0x8046c700130c808e08111eb00016880b608007c31047d480240800355082a74800402091c002a239e0800180e212800564d12ec00460801069001500802c08002dd00867880180753b8001e080040967c82c802e08002f90065a080180800107080017510bff100025e2314004e08be500064aa35380006080dd9b001764800e11e1e0001008040000a208016eb05d354803e08227a70002c08106a1fa8400c205ab3000826c9d5c000e08017d504d2d080a6082421d00045c804a091b1000dc0277c8003242be940084080c77f00019c819819303c01662800005a0bff08054adbb48001e5fff940356081594d000700809a0800eb10a3ac4803808005db085604800408233230005ac80060827bb3000558807a080188f002bfc8078084764b0003d4801e5d770800460807075000d5c803608008150c1ad080365425ec001408005a700448c80c0080655301093c8130,
  0x803023053400822208512b300015c8216032a9000ce094592700001c80ba2dfe80004e086e6400640b019c0006165a50002a080763f0005dc804a0820aa9000278806a0448a40086c11f680024044c00005808006cd011a9080c0022bf0021c0c0288002c080071f004340804e0805683010864804208cea000d2080a0010041fc8078080009d08001191d41e500660800355080038f018c4100343653e800420803be1000bc48056a0d42801180222d8000808003d708004ff0051f902e08cdd9801d011117801600802f1100de18800e4cdc1400466abd20000208006cd0a571c80360801e8f001010801c0800ae7002c58803e067634000a691b1800300813c7f000fa8801208015c1014d8480120800265008f40805c02078800fa396d2c013a0803c53016d60820e080509f001cd480cc0813ccd00054c802616e62000de080248500fc8c81144d3e4c01d4,
  0x80003b08001012370010030080006519d2e08024080e1bf001ae8800e08002230244e48052080477d0068e8801e0db0b400260800d01111b5080340b8f6800540806421024300800c0800bb90e008881f208150b5000114801a08013af019f10803c08007db2053188046112014005404f2e4016a0b5a90030602368c003608009710023a88018188948001220f7ec000a89ab7000f208044f90052cc80520ad058001408024bb07dbc080460800335041394801411435c002e08016550020d0800c615e8800120800617864c3c80360212e800aa3cfbfc00781729ac0004082fe0f00005480740836455000094810208014bd014ef08198960aa00004080035903b56880540803469001290803608000f10800199072fcd0042080042d07650080480801b73076e30801e311c1c003008000530b445c8024c819e40026084504300004080104118a0001e0bbaac002a0bc4300048,
  0x80102b40a370801401ccd8001e01accc002a0800ceb055b6880944525b00252246924005c08089ff00040c806008c71b700001480480beb74000602664800cc0ee1c0000a03d86c00302622e4004a6463280028080863f0006d881081061b80002024ff4006c43285402a008000c50ea07482940638e4004892f0d4001066300c000e0ae74800281a6c5800d80800bdd024dc8802a08c754300003c802008006d9c2f734803a66fe40006c080265902e0c8800c0800551036ab080180804ac50043e0800e0803277022a3c80220800407c1e0c08152080120d08276c82fa081c693000c9880ba0820eb700007c803c34721c012c143d1c00042e58dc001208004090a9998801e346d7c0018080305500356481be08005d504ec508046061a9400080800a13001fdc805e125b6800489d0248009611edf4001e,
  0x46790c0022025458000c022380000c0802a2f007038802a033b34003c085d18b00009c80140800ab5114214802408082850009c4805202e188003c0a95f0000c03f7f800aa0d9fac0006080a8c7004c188072047c8c001ebfe448006a0800f95066c9c805c08000e301edcc80a802775400de1a93e0002a020e940012515ca801ae08001fd0826bc802402931c0054769b6c00420551580114080187d003bd082d803f4c0004e05422c01200805b4900185c815a0800805520bf0802c0a9328000a09299ad00000c807e08107a100091880ba0800d1f00605480d20814fab0031b08002080cbb30003148010080079f005784803608018130759608032026fb4002408003730637fc80f4080029501899c80440800067080089f031aed003008003b3004994806404737c006e08000e30106008060092e4000580800833035eb0821c082793d00013882f4,
  0x800db70294e0802e288c3c0050385d24003c04487c00840eb174004608000e93c83888012368cc40012038d9000365c0f340020083659b000044801e06a77805080800b9b003378806094dc580098121178005208173f3000174804e01a83802c0058e9800c408017bf054f60801808063d90038d0806c080ba07002c288008d4177800164c2924001e0e3220002408001a508001df03c9490006b797140026312940001e0800e3b0455cc808408211b70002ec807e08003df4e70008030037b200048080107b0ac0d0803a04d64c002a667f38002a078ccc0050080157f001064800a108e4000da080b10500026c812003e3a401360803f79009d2081881cb97000040800293248e3880541c24e000e6081510f0008e4857a0806c8f002760800e0be66c00120815263002a2080280420f0004808017230014408032,
  0x8010fd00c8108068080c88d0003e0802a080025f011134801e0803847079630801c08002650e9ce8801808003a101d3e8804204e6cc0042083f3970000608036080b3c5000174802408018c726a6b480ae073dd00092080011b02089c80ba08024fb0033688148033a98023c066fd0003a729b94003e08000490800139212141009a08082b100f24c8012022818000c080045d95679080bc786b68001c080005930be2080fc736c08026408001c102d660803c067d58001a818e04000cac6dbc011406b7bc00460800fb538c4488048082cbcf00034880bc2dd0a00018ad1f7000160800cf1008a6c80cc843fcc00320804451004318807e6465640346080a26b0004808042b23ecc00320411e8003c04a12000521cbc540020080368b000934800608017091569d0807802794000360ae02c00ee0826ac70008e881940bf8d00042080018d017ee48036,
  0x801813008bd8803408009893a44f0807a3660d400240811c5d00015480f408004e14ac8a480b4080109100294c8090083454000e0800c890031a88066080033b5e5eec801c0802ff901b984808008001672ffb3480123ef7a00078080023b117fd08040080159b002d3082301869500118203ca000da08069d30170d48316205f800008167c5000240803df3024538804208d3ceb0000148012084c8000d608002e7008904802ac49080000608002c5012da480260801fa5001468800a0819c390015b480187eddc4003008059170229d480262eebc800a62e326c001405e74400241b1d54004eaa782003fc03c00801420a5474005008074dd0061e4800c3507340028ca3df400140800b0307c094801c080139d005514801e080019908001d303e1c1006c0844a910000a88018298c9800920b5f64020451bca4010e08009719e4af0805e01d19c0042,
  0x800053107608802e06e2bc002a081e17b0001088020031ce800600a1248000c0668b0000608006c50061b4804805896c005208005ad012ab080480800061080007f5a4261001a638d64007c080015109195c802c050cd4004208002410ac77880d6019cd4014a0803b8901fe1880200804a870014c8800a872814004a040c70003008061c700071080301fc7f0003a03b73c00380f3bfc003623fa20009a08002bd06cc5482b43f136400104b864c00140800b5d03dd74804e0805f090035e0803408000537913288026080296f0683d4801e638410009c067ad8008a08803bf00001c80060803941001778802a1b397400340d4f4c00020800c95011d98809c080001f1ad1a08030048ac0006a01eaec0126025aa002042c35c801b20806b5f0017b4804602416800780818c4900085881c898f62800302a4d280008,
  0x24dd400620649d8000a08009eb00747c801802945400a8b578bc006c08002f9171b64805408002330c34a480069cde48004808127b7002d488042d39ac4003c08009f506b1cc801e08012cd0d54e08024386bf80042080703900030c808a0800c6d0219c0805605b2dc006008024b5000ba4836a080a76b00030080ae26196c026413e0fc00b6080b579000ad081ea083bd7300009c80d8082df250000cc80020800e3500a8e8800a08022e50129e4801e03b53800260d2bb400e2a7599800500a28ee90000088030588508004c08001a50a0c50801408033a306e858800c0802141130330800c08073e70070d880060c994c0022080eaeb0022688164035780004020000030800083d8b401003831013000420808be10015bc808a080281b01313880ee0838a8f00029481e806bd4c00d215cff800706a6a5805760809d9700024c801414502400220c5070005c,
  0x2e369c007208071ef00f79080842cf918002e0803bcb004a4c801e0b0e500026081432100091480a09dd97c00061beef80032719e1c0004031d4c00960800125227e2080200812ae7003f2081f208007370053ec80fc0800e2f13450c8016024a380032080398b000af4808a34922001ae0b043c0018051f6c00380801003157a0c800a08073df00de30806202986c000c41d4e400a8094917100002c804c08001991876a4800e0801ddb0df6f08016083633b00012c800c275afc003c080121d16437c80a808002dd8be9e4802a080018d0ce7f0808408b2d800ae019c14029008216b300007c819e0801b9101b790806ac316a402ae08000df08002f5021ca10210080023300b0c080422ef8bc00040802cb70927cc800609858c9000018802608d7de9000044806408062ad00057c80d20804c57000ed0801a080090703ff44800a080629b0018a8800e518bc400485b53040058,
  0x113b28000601bca400060805fe7016940804608000e5080019101863d003ed760c802bc088d7d30000c080260836fef0001f48400080046904bf0c80e608ee58001c08003133a25d08012080110b0fe5ec801e061170001e080001d413bec80121eb07000560845a750003dc800608010f30aaa2880720802b4f0008a48022b808f0002008015cd0eb0f080127ddea4002808051d302756480321d6fa80132a20df4005e081646b0000a8803c08032e9003f608104179138013c2af1e0030208009f700de7c801808095e900038c802a21aa48007c08000b308001a308e3e1020c080f521000fe881d208002d701ddb4804e2b6398001e0ce4e40026080244301b1c0803a08001e700a044801e080092385041080060800c07001b84805496e6f4000e1b57400046080036d08003df00638500f204237000420801a35013484807c0805a95001044802608000ad080023306ebd9004e56c35401d8129e940254,
  0x8017e904ed0c82083b87ac02000800cb900484c82560823f93000b70815208581f50000648016080138b14418080320c5944003420136c000608021e506d3088062033154000c3714140034204a440024080276d0012e4806e08000a70377c08010024ba0000e17a464004c0800a8b08aa8c801208000613b04d8806008016e516e6188020066418001c0596d000020eb49c013e87a15001ce08054610002bc81fe2f10e801da08004cd092efc8378079f34003408510bf0000cc8018080028700d5e48018080e0f300048c801417fc740010043be4005a0209d000c804ea000004a4eba8000c28482000060812a4f000a1480122941b0007e04368c00e40801fd30009cc8098169d5c004008019db0245648002080031d2379b880a208000b508002a506f1fd0106080014b0591a8815c080166f05cf1080d408014bd0b658880040235800014,
  0x28ea0007c6b863800320801af31b5b24805e02eb48001a0806c2900183480be086d1a1000048800c080015100ac80800e0ca6cc001c0824d870001d48020022dec00d0080c7f900015c8074080016f048de480107a74a40060080087117e3148032bce3a000460800c7311f97c80d208002dd0211b080664ef03c07280807d530002d48036085c9fb000178802a1f9ba4000402c07c001e59d270000e08046b10079fc802a068560001608000b30800757013b85000808001b703677c800aa1d510000c088ed53000048802a0800fe91fa82c8008080545500f6d48046080e54b001db8810408000bf0149008064458448004208001b1079d948020066454001e08080d7015b08800c0801085001be08132080ba65000214803c080246b037ef480340801343190014807a0b09791000008801003ca3800660eca54006e08008bf9d1b6081540800f7f640ed8801808010af027a988054165d20004a,
  0xe3c00000408c98f9000018806687fc6c003c08011a707fcec807a1441400082080222b009294802608001a300ee708052080250100ba9c801e04ae5000602bbdb0000e081937b000554808e081125d00130880500802e930424d8802208081bb0001d4800208002a1009a10803a08006ad07cfa4800c576624008402ac0c010a01980802e0080033d00898885880800bdd1042f88030080003b08007e10452890074083e95d0001d08004b51bc8000e2284e40006080b0fb009640807c080133700538880080801b55005708801ed8449c00160807087001650801e05ddbc00085ee55c00222328c0001a08022390010f48052a88ef800020803dbb017894804201e8200018080132d00781080600800617010db080b4033ba8046e0757b4002e0801c4b07a490804a2999b4001e0323000040080003506b88080b6142cc4002808009d95cc84480144ab49c019e,
  0x108294003e0800ae5009508804610710c00060800b3f0023a0805a0800fb3195fb4814c080756b00522482dcbd655c0072080098f003da8800a7cdb74011405d51c0038136a3c0022080026b08002a501156900060800a7f13095c805a080061fb36f28803608008e103d56c801208004455a5da880245e9ef0000c683d780078080139f00142881ca080039724620c80041d63dc002467482c001e310c0800ae0804739000e948146ad7b20000a08024cd0085bc80060fb10000600809f6d0074408014080045d0dee6880180800f31002cc8801208001fd08005cb00ff4500c06f977c007e086649100002880160988d4003c0932da300000c802602e5b80004080017b1b4170808c0803f5905639880ea0c799c051a080262700105080b0353d1000cc18e668001208003d701e134801608097430002e88008085a3fd00008880643ad55000380330200018082c3090000b08138,
  0x1c2e8003408002a50a5b40806e019ec400be4032d800a414842000400df92002fc0801115065c78815a08004b10dbfcc823401986c000c080094900999c80120800c5f8871f0804208027ef00069c801805fb74001a0b26cb9000008802456cce000ee092401b00002480260da8b80022087becf00006c8042080d7fb000ff080fc0e8d5800383540380028b341980002642ea4003408dee4d000024801a05c078004c0204c0005608000ef086a7480b808895c0050081f3b1000814815a13623001b80312e0002a26275c001e1104b0005808007db084c60805032410000369fa2ec00240800985009fec802a0830bb100006884c20801bc500f85c800402a024003c083c71b00036c80320800f53001d5080040800d0f0030d8801802d28800480800119080025f017929003808eac9b0000288004847a70001a0800b471090dc8034,
  0x8028810062cc80d64dff28008a0800bb709045c85e4176a8c006a080473502af48804409ce900016081a95300159c8008d8774400420800209284bd0802e419ae400420807b9b0013b0800e08035d5002a8c807c0800fa70d830c819a4bd718003cd66490000a03ea9c002ab259a8001208c08ab00009c8054038634002a09b50650000188006032ab4002c03ae7c00124576c000101a21a0002008000c1401960804608001074ca8ec802c080101f0012c4854c0800665002e548288092ecc003c08195830004648034080009d02538c802a080838f00612080200800fd100c020801846a950001008540c1000030806c089d18015c03cf0000205c5c40002e1484340006acc1e800240807b350011d0801e37e81c005a08009c7010860801208018a704a2bc800e0978e000460809a4f00051c8042080263f0005d080067ab284000e,
  0x500a000020d1af4004e0800409202c408084086ba8001e93de94003a41cd780080230b5800180818683000b988010081a62f001218836c44a360007208003b306933c800c1b92ac002c02af7c001201b0c80060080042dcd3658803c08034bb002e70801e0800e1d003824800c046d84000a04936800140801b2f0073a0800a080e6bd0024cc80860800977463000800a0800bf57ed26c8012057d3800380801b9d004e3880a0080051503a1288086019dcc01b60e79a00462080177b1c4f74804608bc161000030808a08016d308118c80ea6f469800080872895000178801c08031a9002b2080300800527018540800208005c900a42480a003375c004e08025f70074a080b402c8980032082484002a0816ef1000140801602d5f401c414221c004e09e79d50000108084080035b0215788004363360005c0621880064178c200026,
  0x80c8390061d4808a080022d0cf1688050138458001e0802dd308cf84804c0451ec001e080e5750027a88084080197905a780800c0800a21025fc883f2086a14001008000ef041a548014082bf81000af480400405fc001e0800c0736888080663e2314004e081d8430000a8800c08107690009008014063a28003008003d700ca7880421625a4003c03df4c000410998c0030080013d08002ef069d5d008c08037c9013de4859a0800233008218802e08006797cade4800e080e017000470807c080337900a6088002080568f005a8c800409f55c500000c800e080315d005210806ac52884001808045ef03a0148006080006708005e706042100540805461000d08802008c90f5000028839a0809ef5000bc480380800427076d8c80189d09c400525e4dc000683c8270000a08028ed01eb34800c08e938700003c800c08139eb0001ec80120800139080044f01add9002c02a8900010082b8370000f081f2138744029a0801c33075b28818c,
  0x8013f9008a4c8048080269b0349dc80041921a401147626e400122715c00534516858003208ec14f00001c80c65fb778006c8be07002da08159e30001a4802013060c00062264500010041a90003008021490014d080620804f7b003f34801e1be9500058084a00f00012080d26c8ab4000e0c37a000164f3f7400300802bf901bcfc8012bdd35000a40fce7800040801ea10811e0810eac0f7400480800d2d2fe824805c080bab500047c80420bc2880006080102b001a148216064d0001b02d87a000c0022ea00016596cac003841341c001c0c49ec002a45b2080084080094f003150806e023cfc001608008e9204408824e03168400cc08003e50067cc8054039b3c002a08002e30192b880580801543001b48801e559b9c001208003015addb8804864bd08005a1b4224000c,
  0x897a4d00002c800a01c170001a080085d19936c800c081f2050001b480424fa14000240801369006668800a6d1ed400ec3116a4009a0cc61800120ba2dc004e13837800140803c11009f108030055790006408009f70a44a880863a4eb4001c0c8e74002a29c6d0003c4b1db801740bb23000300801d5d000810849208008051ae67480080800ffb02dadc803c0837e610003ac803c0803d1f02563480300800fef03b5fc800c0803cd100058c80180803259002f84804e080a6b500018880e40804dc90010408040bb9140001a083aa4001808005f3084c8c804c0801e4f0219e481e095a4d4003c0803e09001734801808002f9432e64806e0800529004280806c080899b0005d880423e99cc00040800cb900132c802a08004550e0e6880320810187005b64806008021f50676c4801e0801079028708800c0bfad000280800a1f059400801a2b4b7c000c08076b5000c448048,
  0x33eac000208004ff0291d0801e87959c006677414800460807243014994804408064f700026c8034086d3a900006c80660956400012082c13d0001148006080293f0204f08060080015103acb080180856a35000060817409517800e00dd398003c080ac4f0095808094176e680038083af690000588016042dec017408007b5107ab4816808017b30012cc8038091da6700003480180800ad9002794802808002952e6ee481f20800503015630806e09410dd000014805a11b660003cc2e77800702b6668020a080585b0006b480f6080024179bbe8802cd87910002215feac001a4ffd7800300800287b2fb68801208004eb003bec80180800db72398fc8046425b68002c080580f010660805a080b1bf00385c817204a6b800660247d4000c4ed3d400560800eed011fd8800608a9bd9000044801e0801bbf12145080d808011a7007e40822e0801979038f748262080e1bb00312081be,
  0x80246700c4a0802a1ffe7c0010136cbc0018bca2c4005607049000040813b1d003648806c0804819003c30801a90881c009008005150146ec800a08002091399c880fc080019913ef9080080ac4c0007801baf0000c080115f0042e88024c7f1f000b8b7d98001a40801ce1019d5880183aee58007a08005d557d0dc804e08000c12bcc1881060800a1300317480862e79e000580800a57024ff08462080b7a90004a4804a080366b007a9880161dcb4400540803ff100e55c80ba081cb3b0004b080480faf8000d203ec7c0014070dd4005a08009c703a6008084082296300006880300802b6f000b48806608068ef00f36480040822f9d00069c802410596c001a0302c8001e0875be900015480540807357000c4c828e0b507802a008001cd1013c88328047a48002a08001cf303b1c8008080025903f31c8022187ad000561130240016c4ba080012,
  0x8000ad0762d881f4080551b01ceb082a407fb1800f21032f4000a08149d5002670808408004fd113328801a080215b000f34801808023bf01fc1c80a20800fb320ae80820414bb08001e080011b0189d4806401c4940032080006708001eb04b551002208016c30870fc800e0801a7d073fd0813c080440b032fb8803c06a5c000060199ec0072085a76900003080064ec74400bc080035505da3c8010080552b007e6c807408001913cd82c801c4ae53c00509ed31400780b81557000004805e08008e9007d40801a01b28c003405867400844d8914000c080831b00cb1c800608000290800277082849005a08549550000b480841972d4001e08001910cb10080080824b00028080064d35cbe0800c01972803960236f400aa06ff680030080038b618e98804c2c7570006008004eb01e0f084fe18ea9c00321fd39000180359c0009c08049190068f8800c2c82100048,
  0xd5bfc4001e146748001e080007f456fb480b6090faf5000010804208001cd39b10482260804db30003008338090d2bb00001080820800a7fdbe8748014080146f0026a4801e0801fe1015038803a1881840078080b6e1001194806c09c4bc0282169158002c0801b65001f7080427a2d440040080137b0037bc804e08147650005d08062896e6c006417889c003218000057d7400802220b914001a08005f33378b8805a080e66300044c80401a301c01760800167033d4880720800ce50024ac802a0800b03086890808a080280301a33c80300800161080044901b1850066080307d0015b084303bcf700036491afc005c080a5e900a21c80dcbf5a7c003c662754005008007e1006f7c800a0832cb1000168809620e374001408000673777748016080025f07e64880027afec4001c857364001e597510003208079b70004fc80660800101107c2080722bf8ec007c27dc5c0096,
  0x285e800060737b4009a080017f0436c8820c08006072ee3e0807053ea400038a2e09000340227280014060c4000462fa78c003008004d500e934801e0cbd18000c6a5f000008239a1000beb8c0a400786bc664007a127f90000a2dec34003c02a9e4006608a2ad90000a8801a080091d00f6f48252080205102f96081484b3450018208006650d05048052080a76f004038806e08a126300008c80280800047080089b034b85404a0782c8001c1bd8f00008022e20024425b31800c2020edc019816a89c006a5f9a90005a04071c002a02bcc8000c0264f000441be5b8001cda4ff0007408016a9014798802e083e6b300003c803e05b970003008003710d95d0801c5ad51800840800107052ad080020836b710003148064080044906f36c802601ef28003a080560b0007148048,
  0x4f8f6c00500809b270080fc80ac6c0b6400ec08015bb131a9481500794440040082c2c00484b86c4006e0800a979e888882980f6948022a080877100124c81d2088b900008042580002a08731bf00007c80100803bc30052bc80660b55c000080361f000761a13cc0054a19d6c000c0d9914003c7d41bc00440802a2500472480280801639000ad48056042458000a255264008c04bb6c0006037e700030080078d15959080642a74880024080180700246080180800e2700add0801a04fafc005208002e73ae19880de2ba42402c6470c50006c0801981001ce8819e080e0e30064c4834208a64210000988126acc61c011408017a5159e0c800407aa24008408064f100036c803003468c001e08000891ac6b8801e080049301143c804e88fe0000140a908800040ce1f00018125e200014,
  0x8067190059d8802205099400500800ae501ca2c81a808025130028d48204d325dc01861e798000c66324e4008a0800035240ae0801e081e8870000b4802c683dac00300800db700188c801e080009508004fd0318110012080013723c7c4801236281800360802fb3002564801008002510ba024805008108eb002c8c813809ead9f00001480b2080050b00ea18808c0ed4d0000a07c08c005a080d7a1002e08807e0212f4006e080010f00ff70854a080098902388c82a2180008000c11f1400010080001f0dff20801240b45c003209ff94f0000088040084638d0001988030034a58006247f744005a080018517b7c080229674dc004e02c6a000188e49d0002c1a9e280010bae508003808005bf4b2c38800a0801bef01188c806607cde8002a46317c006e01e238003a080438b001c2c809c636174005a0801afb0c94088086080b92f000b6c801c,
  0x1e3974001802a05c007808073610018d4800a0801b651729f8805008008ad0033e8801c08005950fdb60800e3e3d4c04fe05efb800160806ef900372c853c080990d00047c802807db8c0024080035b1496dc800804249c000a08000ad080010702506900146debc0005e08015910057b480140801d210032cc802a080245f0042c880100862f9900016880140800b4700244080a008000df08002d701ab81008a08231cd0007a4802a0e95980008024a5800220d9ca4000c0802da90141e480bc0829ed50008cc8046080045508004cf005b9900300800b5700d18880900806fa3000558805008000470e91b88028023808009e0274940034080258d005a0c80140c63c7f000004801c080010108004cd03d05d002008077e9001b648024080c9eb0002bc800a0e93b8006c1617c000600805d0b00030080b408002e303cdc88018901e1800d201dbec00cc08204970003cc825a08394e7000068805e084d3210002c4807208164ed0020e88008,
  0x3f0e404ec0806f9b00ae54800208250eb000cb0801806e1a0002a86a8e4004808001612c69d480ac0808c1d0014f4801a08022e1024c708022081825f0007ec80240387fc002a08001f7007770802a03e334001408003ad0fccbc800a081473d001c80801e098d28b00000c801a08001a3021bb08036054b0c004c08061c900918c806e1c61500018080001175e800801018bfa0007a8c5204002e0603300002559024005208277f7000f48800c312c30001a02ee64025c08002b34b8ff483ba1146f000de0800265302fdc80140800371004394801815af34000a08004d5006dc8803c147090008a98fab403126217f8004a024854002a08266890001f0803c0802d6101b17880247c80d000360808e7500034c801e08045610008c88028080011b035c888008024398002eb6c8ec002a03a728001808005774ecfa880065a34440008,
  0x8ab00d00008080100802e9d009ea08038080158f011c90804608134830002ac80300392f4008c4950f4000608b06a7000020802a6c9ea4003a087d6930001088020080d721000b6880580800509018198802a0abb94000c081c045000144800c29826c001207a28000380800c5b00bbf08006088754d00011c8004081593b0025ec81400800511006b8480060800a7f029b1080ae08004eb004b1c803c960f3401383f4c4c02700801ae30267ac848c10f7b4009c080f9310003ec813e080009d13048080300800cfb013e2080d2080045d01dccc8046080018d08f7f08012265f4400141154d4001801a5e4003a25bc00001203828c00362caf30000c0315780006080015b04b12c800c03873c006092fa84002a12eee000189b26b0001a041bf4003a08053ef0040c8800c0944d0003c0be848006834328803a20807973002bb4801c,
  0x1f7034005c085ad6300005c808208001010c6f7880620800599065af48028088d11900003c803008065210002348054078ffc000c0800cc70f699c808005e6e400420818595000d9080060804f3f006bb4801886b6e4005e0801fff030dc8805a08372a90007a4801ea8baa80038080ebd50009e880fc123220012a12c5ac01d0081db6f00014c804e030e3003d26a301c01ba053fe800120590940018080e22b000b1c80380804705000a948070080023b00db24802c0800e6b01460c801c067224001e080004906085880380677380004549090007408077030001e880340800013080010d14a001003c0e8d280032080028d0145b480700f1c2c00061029d80002080095f0ba43c80a808017cb060d54800c08008e900673480223c5ad800860800dd501f484808837b2dc0260bd440c01c80809ebd001034800c04cd9c054aa7c4f000ba08fb49d00003c803e,
  0x74d834003608006cd0028808048080062301c4d080e60802b1300175c807809106401980d45b401082ee784010e084ad80010052de80024080032b0c3cf0813e4fa91c005c25ecbc001c08031c7001f5c80060802b3102d3788002080644f00114480840aa4f4001008017b30b9fac805a08092d7003af8803c080692f0068a08038090906f000010802e1a9d0c000e080aa6b00545881d208149a50010a482c00883dd900001c81b4085418500012c809e0e02f0019e100001f0c54ac805808000c10140dc804801a28c000608006b90090188024080068500a620801442e2d8001238c8ac00580b87f400124e4e0000380800139080013d00f011001202117c00c608000fb0f0aa0803a0ab5c4001e0800bcb0f1a70801a0ba5fc00a60800a810fc5d0803208ae6c02ec080050305fe44802c0689cc0078ca1b7c02b0098e2c01f808000bf09378c809c,
  0x1c9d000460e90ac0156085e8f1000288824019e5e8001e080163d0871ec80cc0800061041e4480440800b7b04252c800c08009c703fca4800a8541f000600800139010410800e438fec004c17fdb4003e08001510ecc208054081fd4100117880180a0f1eb00000880040800f175e674080440802cb703077881080866d45000088816e15a8c400ee08012c1030f9080ce080018d080029308ca050012045eb000820800305080032900789d002a6cc6480018080046300f4c88006080095900eba48032080210d13bea8805808029690244688044a9d080057608001af02faac809608036e9019738808e387624002a087e3e3000138800c080009707fc2080240800503043968805a2028e4006208090310002608090080040900a1008034084bd1900019880e63c13dc007c14859c005408006f701ff8c80060c4f2000180816e4100021080500805029005990803a2402ac003e77e060012c080b03f0046b8808e,
  0x8105e3000f788008032a88001e080025100d51c8010a4f4b4000605edd0005a222aa4007819ac1c005417e5fc001a080008b048850800a080029506606c812608061ff0003f0803008000bf1098f0805a080003d04c34480321fbd5800160802e01001ddc8012080075109826880b008001f70481a88040019e480032046444000c02212400640b56ec0102079080034e08787870000e48036080470f0021a8802005d5d801c22da09c031c08000e531a5ec801e0800067608c40800c0da3e8002008006d3012128802208009fd18f2dc80680802e9d03e5f4806c08002dd00cf1c80cc2ccf14006c0807eb9000494800c08004cd003c4480060800ed500cff8800408005810052e0806c080097108f9e8805a0eb32c002a08010930a9080802c08013f903ee78801811e35800640806785003c90806e04cef4012a0800fef29d60081da038c1c018e0d57300030,
  0xc1f180010080a141000468800608002f5036f9c800e080ce4d001600807c0368880020080052700f3e88012101e94000608009ad017b58804e0804307005d7480880800ab501d24480360800d85009a808008083a643000410800c04a888006008009a300759880ea08003010055e481c20801669008a408156091ebc03b40c020a100000482040824f3d000a9c800a0801025000f30801808070c700192080960800e1d11ab64801a08013ff002d80800c080908b00ec688028080179f00124880181c00680042080061101a52c802a0a82d00042127b0c008c2234ec0022d5c7b0004208000fb044064803e080011b1fd330804e08028c10113848028080083f3ed2ac809c01bdec0054083bc7d000444807e08141b9000c78801a08016d3000ab480840801e2f00284c80c0082d54043208002a1012b18800446d04000065fd4d40074081c2250001b4805e0804a890065d0803808028bb00106080f60805eb70155cc8136,
  0x77ce300022a0269c003c0802273012654801e30f258002c2307a00024080092f0024e882ca0a7dd4006a24fc300626092b9c002e080c3d3008f88808606244c001c0b688c005a0daf70000e08002f9007dcc801e08012c140e158804601b0b4001806ab3c0018080017b080025703a89d002408021130fd044801a0818a430002b0801008004a32a21f08030774c300006080032b1c13c4806ca5df44007443fb4c00240805a5b002fd4800607c7900040080022d8d6870803c07a8380060082b583000168800e0800dfd013244809c0cf5e4001e0802e1f003ea880347da8400080390bc0003408005d13cb23880240801e710621f08432064e0c035a0800e5d0075a880f009409800e608001f3019fb480662a7780001004c920003608011a5018dd4801a0802e9301c5408004507ac8000208086a7006b0c80040800a97002e8c8032,
  0x80c28f00291c8024493dc4006848c9c400041157dc0038a205140028080ea7100168c8006080093570260080a20810f69002784800c080009d08003a101eabd004a0800a130031708004d3b6d8008c08e565b000010804c28cba8001408001c93f4870808e171e340152099f5002e6609564003008001b71c58dc800241cbc0001803d370004201f1bc001c023e4400380801613002c0c801c083f74300006c8050220234001c0839faf00021c804a69fc40004c10f428006e20d26c029810173c019a0878547000098810216ba3c0060039d7c00041d7b340006080e8eb0006f080600801ca517eb308006395e2c000819e37c00169e6178000c4d7cf000080801b0516a12080640817375001ba8803008046cf000e58803801b0b80024037780007608146290000e480061caa18003608eeb3700006c8056,
  0x1596900008658720002a083058100006480b8032afc00ae06b7c002ee2070fc006e5b8d7800520805f650034bc80721d940000080802419000790801e08019cf00bc7480967300b8004802aa2800222b917c01c808091bd0003cc802c08000a308001a306ed15003cdb95ec000c08370670000dc80b201d38800c82c5b38000a0b3f04000608006799000788032083ce4b0000ac810046b66c0018067f140044081c6310002ec800608002391b130080100801079021c6080240b7a98002c08003730a57c0800609ca8f70000148036054cf8002810f18801860804a4500aee480fe3cb33002f208005fb010a1c800608083b100d6808014172cd8012408002bd222270802c0ae936d0000088012080314501de54805808001eb07d85c803208000c1cdf780800c0800de5002df8801208046030183448078081b82f000244805a08005a700e9208012080b8d50024448448,
  0x1571200024211b08009003e4e800c402f9d0005c0800edb102368801e0e09840004080134300d46480bc080072700325c80342af8ac00ba080007fa00e60809e061d44000a080019106b73080ea081451300011480da10f748049608003470a137c801e4321e00014080074f0466d880422a8ec400588a12fc000e08013812d7b0880281c3e48000608006fd10ac4c804a08000290800185593079005a08060cd00dcac802a0801ca30791f0800608004c766529c8016065a4800260834640072080240b0007b8800a12b25c00d2265590014414cb0801f41785a001081e4ed002bc54b0e80026595ccc00340800ae7001f44800808013f9001f7c801c080312d0246cc802a0800859004a88801208596110002f480541229dc003e11780000300800071080008342cb210048080395b023770824008002a1617150800a0802bfd064d34800c08108c1000144817a,
  0xbfa60001a0804a7d000854800408004630800745004fbd00840801faf05ef14803008002e70133d4801e51de000020080014b00ae4080402b3bc001380804be3025e9080a405693800540962125000020802227093c00440800f6b001b94804e080121f00152880cc01b46004bc0a79f3500000880220b9acc007e08003df40fd28802408093110058208044038cc800d2081ecb300187c8126080059556b9a88010c3c1c80024665a0000060823f5d00012c8072056610004a119494000c0827deb00006480643a96d4002a0802821005718804208011630234b4800e0800089080009d2fb0a900a6080028301035c803235af28006625fdb400a008065fb00d8cc8036b1f780004208b7fd100003c802608007550025f0866a0800043080004f1043ad002c069e8400280f10d4001e08030790954a88036c5b31400420278e8001808007eb2019d8800e07552c001e0802a1d008c8080f0,
  0x801445024f78806e0800185080023306e72d01260bf6f0037eccaedc004e08026650f8ea8802204cf1400240800c2f3bed048050aee32c00120b22ed3000008800a08021dd0079748002080013d0318d080280558c0000c08001df9119b880480800f7f026508809686d7d400441b4f8403664ba3280030a804a8005208110b100234c801e37cf6800fc0800a991306e08018c9cff0009008006f7007b3080080800371007300809a08011d7006ef4806009c75c002a034d5800260800fb50017fc80de34fdb0008a1917d400b416754c0004153cfc0060024234006c3804fc0006080b5870004688044081089500160080580801003003390802008018130e54f080a80800101151e408076080013308003a10235bd040a0816b1f0001c082a408004193ca4b8802a08017a5003da4800208005cf0e9c60800a1a8e3c0002081f6ab0001288010080007f0b9e38803c08080ff011fd08048,
  0x800f070043bc800c0806217000ef48042080038b7a90d080560801ec50013cc805808008c304bad4801475accc002463995c006405c9640036080096b00d23080d808001190800373023d01005a0a3e41700000c80961913a000241b91c8001408030d700685080245f5898000c1cf99000960800b3f00c17c8006082d941000058804609579c007e08001df0fd29080b4080de97000ee8802c0205700124146658010408002e74d0f8081a808031f70006f082ae08005cf404bc481b018d924005a0800b511870c080160a748400bc0815fcb0000d4800608006fd003e50800408022750031c88024130bc0001e080b91b00123c80020804609001180800408143e10003a880540800edb024330801e0800cf10083dc802a0800c2505e740802a080e5670001448008080125f0e8bac804806122c004208017b3003c5881c6357e640114081044500357c80fe6b7c280028160c680042080035f02a7bc8006,
  0xd493dc0002a233b00040cf1410000208002cf0122b4807608002331cd0a0800217ae6c00228a4db8004a9558c40046080188f0044588002065a7c00f4360c9c0240034044000808123eb0005548052060e2800860803865042db4814a08069c1005e2881c00374e8009208003ad5629b48004a4c7cc003c16b59400140823f6f000cd4808ea1da50002c08005bf05d7d8806608000d308007f701a64503700800c5b01458c800811d284002e080078b00fae08012080c99d0004a4803e08667c100008080120e81240066cb23d001f208001c902347c801e044f30004614d39c00c00697ec000e1da418004636657c001e080ef6b000a80801e4770240002081141f001cc0802208b73ad00002480180802d1f01a73c80babfd408010a0339dc034c08085a900059480aa160408021608043f10416b480160ad700005a,
  0x95ed4c00181000011901e3c80a40879f1b0000a480420801c130081e08022592854000608756bf0001b0806603da0400200803e2300847c805208002f925d9a080180802ab90a191080f20538f4000408214cf00006c80260804b6500215880166e270400260800565062600830c038b1807600803c2906a06880620891f400521127400044080021d080032900a80900220800269080048100f025000267a470001eabe51c00042eee1c0006080050b1804e0803610ef8400200800265007ef480167bd9380002080007103a70c80040801d6902beb4801808000a7a2f18c806611c340001808011fb0d1430800ea6a8ac0070080022d090edc8164080d811000334815408000c7ab0b1c803e0b1b061000008804809f028021a080009701adb482000818af7001bd48022080017b029520801e09bc7c005a080018522b210806e58817c009a0392a0010a0800a9f04ab0c8046080006b094b008036,
  0xcc424001ed42690002808004c7733f80818c1fcb78006c0913a1300003080246eff58001e0801039000e34804a0800bb70088d88016086dab30002048024080534b00585c80861902380036080011b079f0c8114c17f2c004202ba20002a0800c610059fc803408001af0c810c80549e36dc005008010a30030bc80040d4d6c010e080055715ac088002041b84001208012c10c96508096080d459000704800c027afc006a082c1a700007880020803605051e5c80d808000b501847c80700dc2e403920810079003ec0813c08005cb07e4c88072bc1c8404283e2d9c004c433a4c00080c277830000048010080058f152eec803e08079c9000370805e0201cc001208be90006e080481d03b6d48006080cca300045880a24c3e5c0016080737f0003d8800208024bb00962c80120909225000010800a544a7c0042047ad800720a6704000208006474691b0800a,
  0x813e1f000820801208003e50043ac800c02ed7400220416a00006080002f0800043064105002c080346901fc94803a080ca690021d88024080004f0621c0802a08000bf7bc21c803612708000e4080063d0288a8801a01b9c40124019adc00f20801e4f0a913881e002f7f80016080079f0e2044801e097dd00072080060d027a2c810808002bd506cf4809c080031d0217a4810801a634010a0379a00016080055124bf94802c0800f4f017c5c80820800b8913d988801e08079f70082a480a46914e400b821596401040824db70009a4802e0800aed401100801e08004a908004e1005a6d002008016e509160480ea68761000420fa1540004027b04000e9f63c8003409d620006e080ac9d0059ec80180800199020c44809405165401e808000c1289b14845a08009430c1c3880ce0802add00d354800a08001e706fe2880020a186c002808002f5bdcbdc806603b778007e02d21c0008,
  0x762500016080085f0374348014b73bd40088080056511bdac803c16d4b40042080159b071b5080f883f260000c0885d69000038801c0800b294d1ff0805a2e2ce40012022d58008c08002ef6d6fa0814208063e9000b64866e0800e71009c80800c134318001e0f0dfc004008006c5af46048012752ec800980d218800043ed5d0003e06b954000408182c9000594800608028070567c0804e63627c00180806e33000c0c80060802b99091638806e024d34001e0802abb002dd08036080068533df548132851f00009a0800185049164801a0808eff000bc88004097d70002608026dd001a2c803a0806f79000450800208001a567096c8004082a4ed000cb48014080067f01505c800608006f100e0b0801e0a427c003a577da00296080175d0037b481740802ce3025cfc84c2080040f0060688030080cd5b007168803408778000363b030400060800de5018df88014,
  0x8026ef0dfe1880061765a4000208003cb0052a880360800b2d0028c4804208001e701c8b880c0084309300023880dc758a90001e080215903d2cc801a0800bc30041c0800c0fec18001e080017baf823c806408006ad401b2c80620a74a003e2080032900858c833608003d700c69080c6080363b0032c480062edd780002035534004e046b280070080038f01baf8806c019bc0002a087ce3d00012c80321b63b8005e08005c900377480180843efd000114807a3a8248008a2a006400360800035080024120d279009c1535f000480803335000aa08036087128d00019480cc1a0084003608015d7001d30801cb2351800180800095150408811c08006650e03b0833007b05002a4080033b0056b8808a51987c005082efac000408019ab16c8b48042042ca8003824c788003608025d900073c804608024bb001080802c081861f0005d8809c116e1000521221cc006e,
  0x80056500b830805434f2680060080229d0fdeb8834e2cb594001801def400420800233080043f0131090042055a8c000c02fa640016080163d2031f08056080161900143c803608070bb0091d8801c080b4170013208044080aed10002a880ca0800a815702dc804401a7d4004669069000c02ae190014608d0c9300001c80820800d3d017a60819203537c000c398acc003008004250547a480b4080223113d2ec80189c2574002c029adc010034169400aa0a210001540802bfd002658824c8b49400002041dc40060090805500001480480803cd103376c8030368ecc001e0800b1102f9908016077364006208008e10717a080120833a730003148006537df000a01d2c50039e3dc96c004808062d7008adc802e080131900d8d88006424fa40008081da5f000ed4806a01c3c8002a08090df00021c808408070cf00e724813e080189b012480800c,
  0x83a3a30000d8801a14f32400160803419002f58800c0801273000f60801a0800a9900daa4802e59e9b0001e080011508002d70122ad004e08013570e9028806208089db0002bc80b20802bbd05e110802408005570031f8805a0ab649b00000c8030081cdad0000cc80260802ccb00c1488078080062b013da8801807a5d8007e0b8b8c001254b648004008230d10011b8833c080353b072c9080e00812f010006b082e00802c41047130826a9c2ae4001419c8a40042080089f001ab0801801f6c0001008006fb021720804e01a7b40006912e88000c08cfa00078080005908001390e3c11001e080043f00c06c80a83d0014001a080ca070001d080420800fad00c45480282714c400aa080016f0e7428800c0805135002890801c080065332e128808c080cb8700212080847e221800060801247003f44801eacd53000220800e350061d4800808000a308002bd01edad002a0a9dfad000008802e080035f13edbc805008004a907bd3c801e,
  0x506750003a08015c1007b0c804408114490039ac80d60800ffd001668805c08008c3026f30803a08011a10be6ec80060800f950016b08086029524003008020ef02d35c802a081167700107080c63a4f6c00be0ad4a802ac1958d001aa0800449be8174846e080025104b720804208010a5001be4804a28bbd8004e0800d03002384802e0811f4b001d70800e0801843158eb4808a3da4a00022080260500222c805a08049ab0133688092080894500346c8018080058f0716a4803a037fe000082fb1b0001c080038b08c2c88032403ab400184bc58c00060800c770022b8800408005290083d0805c043838000a08027b904d55c80a40827a2700050c80d60800035080008b17db11003e041f2c005a0b3140001c080103d01b168803e0806781000344806c08017630021948030220c7c0094080006d08001df1cf4ad02de423e50042c0803cf10060b8812008c723700009880240927df900001080040800679a271b88018,
  0x80406705578880080830d3f00011880ae2e442c005e019cb004500815be10003f080ba080100347b0ec80680800cf70023ec803c0803fcd023284800608e14b7000058811e0802bf3087f6c800808b839700007480343c2c3400320800481061ed0803c0800acf002258807c0803c710015608108080071f0072f0807a08037070205348004084c8ef00036c80060801bc5000e58807485c1e00030081cfbd000080816e0805381001e4c800a08000950800107058471000637d64c000e0803f670027688072069e2c009c0806d3f01ff6c80060801c09178f40801e080111504df6c800a0804f4900f0f08014a2f1e8000c080087101edf0817e080078b03e9dc80d81d5f74043208036370008a082d60298ec0030081eff1000c9c80180ac62c004491cd3c001c082cf5d000bac8014c26bb4005a0801951000bf8802404f18000ba0800089079fcc801804f4bc000608000c784e770803c09ff88005e1148dc0026,
  0x80025f0631f08082080327501dc7c804e08001bb08003ad0280b1000c6fcf48005082a488005ec55a04001a0800851004fd8805e0b3724002c054be400280803145014214801e047da800540800c1107b300800c09fd3800569eec9c0012081cafb0003388018082d391000688800608000a322846c801816ae64003c03bdd4002a0854949000160801ea117540006080455502da28812a09aee4000e0a27d6b000008816019de980254080103f001cc082a664564c014408143690000bc808a0800a991c8e78801e13540c001607ee7000a879de2000481810b000960820b5d0001d4800809318fd0000148022080043f1e4170801e3d8ce4000e0803d1b0003b8803c085cdd90000408024081053d0007b880040805aef001530801a08005d57ee444802201f638010e08056b100051c8156149d3002700800af301701080560907cc00120800f47001a008004,
  0x8b0af801fc08bfc33000030803c0802f4d0083e8801401a510006c0800287204bf88120080024100a238820e0800a811062cc80e001f3e400a66eb6b000322d0a540004080fe410006e4805a0800b1507ee10804a080386f001aec8016080094f0445b080080583a0001c0800049080016f416389000c080222b0492908042080e4f5000b9480202ed68c0076095d6000200889a0008208001fd01e47480540800971005e44808035781402768fd39802d60805a4d006814809014f05c003a0802b4b02c5388008080006d03b0a880660800f310629bc8012080139d000bc8800c0761b0000a042c84007217a1f8002c716b60004608183650001bc8042434cd000a8080ef9f000cc0803008001371a7a20800c5f87b800de0800b6f12d674801a8a79d800040814651002790809008000df03f9f0803c021f180104080493d017a5082b60beb6c02880800fb50012fc8212,
  0x80097700a7ec8040769bb400060806b41021708808408000e308003470972c10036db861c0012080629b002370803008003d75f66d08120080011b17f01080fc028668003e080015d01e7f4802e33f0c000540801051001818800808030ef0006b880360810c030006d48072082f4cd000a188064085511100003080e608008291a1ac4833001e79c000a02d9f0001a099d591000014805850a00c0066080013d00bb8080181273b0007401b6e800d00806c8f000378803c080855d014a308032020f840022080cc41000228809e06370400220cd998004e16260c00f01226ac0056020600004613aa6c0036421f3801c45b6b80003c08003010106888088080043f008fe880cc01bea000920985aeb000014800c136e44009c6a61cc000c080220f000a64800436653400180800c5b23bc74805a54cd08005a0823de500086481b8080062bd8140c816e,
  0x8005294137b8802e08001cdc91fbc803002dd8c003c03db9c00aa13df60010808021c10014b08048080074f004c0080cc0803eef00a1c8820a035fd400f05026fc00220800b8d00471080180800a49303c00802aaaa4ec0018029f4c00060800aed181d70800c08001cf0ecc8880e4080004908000b54da211005427493800540836a250000c0801a0bb3b7900000480b457e80401720da94000d2d2c27c00080840a410000c4803a0800013533478801e0ba0cc01b08ffd840002060628005a02c99c007e080087188a4288048b0ba98004603072c00d40825fcf00013482a60819201000bf881560801e490d32f48126233e40002e0800a1300bdb4802497352400960c16b000440804855001198800a11bc44001e09ea6d9000018801808025f903e2988002134ec401000802f6f04cdc480620eef6000cc0803e3300b45881c20804177010f9480d8,
  0x816897000c0c801803bd5400f008003550ed084801a0800e2700314080100804e850014a080681bcc7001c208018fd06282480220820dbf0000d8800c08000433e8d70806c08026c301ad18803208004cf00d7ec800677b3580004086e0f900012080721f61dc01be053540002e080046301545c803c520b5400240b8ca4005008005db069dac80643bca5402b20800bb906be688008080032b1663788048059b28000411a8d0006c08376ed0000d88012086844005c0896fb50000c4819c07ab4401ca022a3001429cb4b4000e02e550000a0801cb7000a748006a7271000240800a810d2d9880140bea0000727f91d4003c08004cd08be1480043ad7e4003c08000a3034a04800e0800a6f035eb8808428f100009c093e4ed000028808208008f900a4c482a20dce80000a080055709ab0c802c080a27900019c802a08011d70503c080c602365c0006,
  0x8001c903f5a8807c1fe9900062083e84f000064805208005270298c8804408001510b4aa0803008009a30d5a008054082fb0100024880700800b4709bda88006080006702f3dc805c18b38c00700809041000f8484b006fc9c006208b95fd000070804802722000184e0f500036080152526ece4802a19187000062a24ac01c001c68c01a40839ee300023480780fd1f400fc08ad9b100003c8014080f071000f8c809a08018eb0129d8803c0e3820004e09623400141f4e7c000c0b74b7b000004800608002690249c8800a08002f9005c94808615eff800760806c2b00ce34802ad24848008c08003f5091c40803c0823575000a888042302d5c012c080385303e56c842c080406700099481080800b6500307480d2db1160000c02d8f8004005a5e80090080029308006b9006b2900a8063a380012053874000e80190800280801885001f0880307759980072,
  0x805afd011f9080160960c4f00000c800e0ac45ef00000880540803bb70383c08088059a3000020806d7300035c80480e953c000662a1900010151e300030080392300cab0806008021c70cb4f0800c045c18000e0809247001c7c8060083487100008c801806b5040024080b37700bfa4804666f28800320800283210f34822e1f686802be0f2c2402b0080068308c16c80c00814e13003714805028c4cc0028080019101683c8026080021d12d00080363d789c000c040bec001e08009c72d28c080043856c8009008026b306ff4880300804393000bb8803e080221b001894801e080226705290080165ba0ac00360802cb3017e3880a2080006d541e9c806c088131d00006c8168b2fadc014018cb8401b402e3d400060801a2f1d341880e009c9080096196bec001e199be0016602b86c02240802aeb0aec0480d6080033700e8e0801217abf4001a,
  0x8042290118808036080118d005574800c03d32c000e08004c700aa60802e080683f000c9c800e0818a87000da8805a0819229000394806a025560006008085870001e080303552c000e019180001c00802f7500ac80802605aa0c00a224d1f004324ade0c003a0802e1903100880448a6d300012080094d00e71c802808068b100264c80320801e71000788800c08023c901c160801c080326f00064880920811255000314800a13761000240800dc717086880c608013870585b4807a080002b08000e996e4e9003a081b6dd001c8c800208031db06cc50804804fd6000a208009072e357c803a08001af08002f9043399002613d954003c080016108003c70119a5003a216210003c4cc3f800de080134500198c80cc08005bf0494f4803008039a1001044880a08000a73f01b0802c7978e8002212245400380b9c3c0060080587300152c800a080079d010950809808056b1005260800627fd0c003c47fa4c0036,
  0x80059902ac8480b60800ffd0040b880240800611064a00801e08be6670000148012080d99100016080368008dc008a0818ba70000a080b20801d6300c6e4804a6fd198000ad72e2400027fd570005e0800935121d0480504ffb04009a0802f4b00df8080b4080041b0b47388254292630005411efa8001c70fe900030d976d001869c996c01c40800fd90d5a0c80340802329001b9c800c081e7eb0000fc802602c2d0009695af8c00601da88c00183ab78400280801b6500deb48012080001d3cbf4080200801a8900ce0080e80800053291cf0801a056cd40054b1a33400e20800db700f2d080c8b810000036080e653005bac803a0728a0002a49b17400260aec8000d240402405700841963000584800408142b50035c4810a1b4fa0004e0cbfb4007e2e15180040080ab19006f78800c910fb000060805ba3000dd48012,
  0x5c05ec059c080a6250041148004080065500dc5c806008008ef2edb8c800c069444003e2c7ad8006c08005cb3902f0802e07cb9c003c20147400420800d79005da8803608cac0d00006c801a0800be104ec5880a60742d4001e08020290011d080180814c8d001da0801203fb940024080546b0359c48002cb48500052080064100d26c803201fd18006a5a0414004808000df038e8c804805e7dc00484229dc0024080035581e37c8066066150001a0804429007c94801e08c3fd900002080c409cf4c3000018803c08002e300dfe08092080a20700e45c80be0800d8d00c300806608010250579fc80662000007ce3928802614809c003421e30400a401efbc04c60800f590259e0804e0802b7b0069fc80200803e63017e1c80160805ffb00fbe88006080157f01224c8006081614500024080080800bcb00383080460823657000aec811408219a1000c24818c08000bf061c44815008007db00387c8048,
  0x8004c1097850800a0800bcf00969c807408004550038b480100c0dec001808013370046a4800203d22000641a281800cc082e25b00054080a41e0178000601f87c0004080018d1a220c80240a506c003808004270f885480280802d1d0589448002080a5e900d23880120e29dc00b46439e40018080011b0800805013dcd002467906c000c0d7e5400160b745000681ca74001e6080d1e300388c81d408006111071a48384080a795001a3c800a10bcf0000c080043f011b388006080c0130016bc802608ec25b0000408006082e9a90001c4806093673c00820801a9302e590800c1d4d38007ea3461c00602ee8c4003808003b900484480a20800eb113a0f8810208198d30000dc80040800bcb009e7c807e08007c3024ea08012080222500084c800608001e721d470800648ea54005c1295d4004c08001fd38c18480180836cd9000084806208005cf01f22080a205b1840070,
  0x2daf10010c065568000c0800e2f06e340830216aa4c02e208050d500eb2881600800097080026902f83900f0544758003803fa7800100efef8004a080958f00191c801602956800020cdff4006a092c1000060d9a04009208009891cde00804e13fb1c001601e8e8000e1344ec00c408000477c662c80360339d8000e0808153000cf480400800821088efc8050a389f4001c0805c6f000fb48008081767d0015d480d608082bd00199880c635549407c80805cbf000324800c081685b0000e480080b324c001670ad48000e089003100007c808808735f100008480080467a40006b09a400028080670300165080061ba884000e3052580070091938009808193f1001d788034062310000e3c3fbc007e6ed9c8000608010fd006acc805e08001c1012030804a0801e2b00325c80060802b13000c70802408006f1012f98800c,
  0x800f4d049f68801a0804eb500eb6c802208418000480d3b3000180800e7160c6c080ce08200f90006f48372080c8ed00184080100800259008460802a0b50a400860839f1300004081480800cb900ccf0818608229450002ac800608011a53c8358806ed5920c00340800c8907a45480323018d0001c080754d0017b880de081d6f30000b4802a08001a5080026b008f5901ce08003972c7da480320815ed1000878802e08009e300a5b4800e08005ad046150804608007c900d794801a14573000120bc8dc00480811a910002e4800a0803121007ff880e40866c710000608374080016f04e488800c082aef3000160806c06cb48006469a74000983d4930003c7727080096091fa7f00001c80300801c1300725c80a856b3b401c6160f50005442c858003228de64000408011f511c3ac803893efe40024049834000a3e4c3000363afc44008490d8b4008c0307b4002a,
  0x45b90002e0cce4c00a40804c21037444804808005270800565003a0d00540e79d4024c02387c003a08021e90aeee8801e054f24000ec8c29002ce138534005a080038b07b5a080060803cdf0009fc8006081b08900019880060ac6d4008c08006df002f44801c081be350018e480360800209008dc081b60800f31001dc480a20800e75001ad08008080c7e10098808078085829700023080360d7054004e0800373c4a3a8813c08020b10057f0800208006a1b14c0c8046032280023c080014b080029301db59027c081627d0003508042084f7530000ac802808012b902837480560339500054080269b0c6608803c080883700061080042e39f8000e085d6b3000034803a0800df303cca880124fa52c003c130f14006003135c001e080020b009e4080180241b0002c021f6801020800e9500d3f48078080033d004b64807c0f10bc00121d11f8002a02c81400305fdef4007e,
  0x80016f08001750157e1001a080135708b1b4807c08051df00045c801e0b30e8004e080007107761c80240e0bec00607a7da400a804592400440815503000794804e08001bb08004cd009be100340804a03004b78802c08000c7012da0801208041bf00cf8c8016813c30000627fc5400c81ded54001c2dafbc001e080002f0800047558001007e080037701ef6c803c08014e7001e0c801e0d79d00396080259f00347484742f34b400f608013eb094d108014080328d028c2880061725ec007e05c12000302359c00052080f0d900120c803c084883b0000b4801846de5c000e0810c8003c0522a0000605dc9400dc080d7ad001974800e080015b22ff0080420975c4003a0803ebd0025c8807e080f1150002dc8038080082112d80480400bd6fc001a210628003c081447f00031080a80800d0300586080d008002813e7d808188052250003cbc8f480010083f580014,
  0x809505002e34804e080002f080003b2ed129003a2bf38c00420812b110000c080380804819014c3080904c75d0003030f67004ec0800185a05ce883fc089653b000080801208080c900592480220e19480024180000747b5308072080051700fd2c8060080003b0691a4804a9c6d4800184a228800340a8c00001208000fb21f6fc801e0c37e0002008005bf5b702080040a63980056081396f001234801608005ab120780807e121284007a08009a32c94d0800a08000ef01e1a4803008002ab02085c803e0c0b20000401cc08005a081000f0003e48030080068500c1a480800801d710083cc802a0802fa5007e7080580801609102480802a080024b0382ec804208023f300088880200807aa10003e881066e2aac030e080694300f74082e8a83f7000340af938002a46d07c001402869400a8080a8c1000f148004058044007e1d99580032080047f9cbef48036080890b002ab88064,
  0x8041e7000404835e271188025807927800241cbf60001e08005fb0052448008082c77100010c8040080082706cf54803ed86908002808003cb77e398809c1194f0004411a778003419afa000aa0a8df4003c59329c0036080016102996880100d40580030b59bd800204da968003a1dec2c0038586c840042080683f00118080540801fb5040a08804645d88400720800a8500325880d417534000720809acf00fed480ea33e218076c080009d0800119022411000c0802ecd066468802c01fac0009c0880ee1000118801e0800e8700c724800408360d70002dc808c080d393003194802e5d255000121cdd0c000eaf61900010297e700024027078000621537c000c29010c01520654a00012084605d0000348054080cea50005fc8058080007f0800083049aad001408dc837000064801608005990054f080120806c65002c4c814c,
  0x24358802c608006fd011b848090080394d001e4c800408244f3000bc4801a15bdb000580a1be00006080ab0b002a0c800c0801e8f00099c803e846800006a08006a100624c80024b8b88002a08058550033d48012080877700311080cc080fbb100045880a0080ef2f0001c880120801c550ec04c801208015250d7730800208000ad01e4cc8006188d80007208004eb186344804e0800bcf0d660080a820a830009c0aeb98000a8b611c003672b4a8007208095bd00950480f6069be801b86c15f8037620052c001208003df032418800804ddc8001c0801b3103e8208002080017b3c687480cc0d08ac009ccfa10c00400813a3f000cb4805a081231f0001988092100e6400be051e28003226078c010264dd10002408001670800463029679000408043f100180081b809e4b61000010804008b11000b6072994001c08164650010d48026080f5db0047e08066,
  0xc6c838003a08e805500003c80780ee23c006e0804dd70004d8803015fb68003c08045310104c0803608d38c00061b4a980016b24ea4003e087dffb00002080300800151080057700d0c100183dbfb000280800de701ee40800808011a7402070800c0e1088001c08000c7080059303ea6100aa0dd60c000c0802e01001564804c5bd1b4008c08021b5000f8c810e08050290016a880e4048fa0029ad09d2c027003c19c008e080002b28c8f0800e080357d027814800a080019100db0080381cb5b0008e080efad0001bc80200362d40028080010d05c0f480e00800dd300eec4808408000d3023d5c805a0801eef01eb688030230d28000a129cb4000c190f14000c080e189000e7c801208014333b3760802a083681500078c80420364c80038308bb8003a086a5400aacdfd30008e4b72e40042080014b096e1080fc08098800a8036b280438,
  0x91d84500003c810202164800906d1e68003c071cd00006808b9c02700800265185b74813408010930d4bfc800a080bf5d000e88800e130edc003c601d44003008027c1000b848052080161b208fb081fa0822b890003ac80c02edfd4006001a654024626309001a4085d18000c3416f0000c08002d7057ec8801008019310074b8803608001f70800355012655000601c3e000368a6084000801de7c000c05e084002e4de770000c08008150b3a488084361a70004208000b326cdfc800c0800dff16c2e4810208205450000f0801808000255165408068083fe9f0000b080280802ce30164a08128039ef0007c0842e8019e0800577116b2c8066080012508001510142510594073f98001a0ce03c004205c6f000046e8f680072094e9c004e080119b0041288008035618007e086d4990000a480300fc53c004e086f600084,
  0x800f3100507c804805034c003c0309cc0024080153d0af7948012080007f01d058815008007e17807c881260803ab700072c821c08001df00b4fc8024adefec0008080f21b0003f4805804b3fc016203133800ea0894dd700002480740855b5300002c801c3bb92c001a51b6e0000c08001990b07e8801205c3bc0054080305b001ab4801c0802f81023d84800808016690045ac80183999bc0024028c9c00fcbec8640016080051b3034988056c2de4400c40802e6f0012b4801803cbc40038d6a31400c60a1358d00000881ec08346670000e080ba080159100e6b4801e080cf890001908054bffa38002256baac003c039dd4007a081827b0011f881d4080b43500079080880503a0023001a5c0001c045d980006aa0304002005c56c00120800cb583b118802208007c9a8ccfc8020084c84100016480400803eb9025c8c80600b4abc0024,
  0x3e2dd000620803e23001fac807003e2ec001208080ab007c088048080f01d0052f880806bf85803160870a8100002480ce08003df0f3ad0802833e5e0001e080f0430002348050471fa4003601bfc80052080040f035fac805c0817e970005a480700800b571b3684804e080010f41760080120802a5509450c801e557b20001408018eb06a1a880ca6fd56c004e080005908002dd032f29001ea7b584024c08032ad0444fc807a0800aed005c8080a80201d000a2b020ac00641c677c0032080016f1b83c0801c0801727000c7880020800f251ac9bc80e8080489b0028bc805601c70800480800a814737b88234081cf69000a308130080006b08001d304d5b100b4071f880038388888001c0879b1d000060801a0949840004080023302283c80440b633c0016618e7000140d8278001e08046010153d4800a080100f378a38807408006f1001ff080b808174c5000120821e08105cd0005a4801c,
  0x80028306898c804608015170042f0800c0800dfd007fc880ae081454900015c800c1dbf8c000e081aac500012880360800577004d8c800c4ec15400460800949009fd8803e10271c002896d77c002408003050de2048018080015100f7d48008106bd4002208352e50000c080120cf6b400060800233043bf080486e64000002080102500ec1480060802d0700197080661a30ec043608054c500943881760243dc017a827dc801ce080365900517481201fd114002254e838000608005270486fc80024bb82800700800851006a088006091f1fd00003c80020800d2d01f448800c08212000761d3ab4003ec498c8000a0805aef0003b48012081c8f5000c008012077de40090080ac610012e4801e0800025080003d942d81004208001bb02916c803665505000500801d3f0045d080d6389f9400560802047008e18829a05747c019210b74000460805e9f0003e48012,
  0x800b1105b4ac802603fc4000f0462520003c0bdf2800240813c7b000ee0800a3af89c008c080b68300028c8016319548002a0808641003414816e08517df0000d882c00b4c4bd000008851a0800017162d8c80480800eb1001eb4800c400b6c001a053618007c0800c071019d0801208af0c002c0247b400100800b8d005244802608016c31ed988800a0ea9e40068d5f02c002411111c004608a904b0000308018080022d0c054080300801df501716080020800c83024a24800a0800e17001c6880200f5d580022080109d4d9f648032082b9370009a080041035a80044081104d0005f0809019b170001208019971484a480242b4b1c00545ffdbc016e08012790160c0870e085474300011c805a08019790012508040084157500045080060801fbb16c0bc80d21a8bc00038ac3690001601c4c4000c09528a300000c80ae0800a6f019350804201c5540008,
  0x49d7400760fced0008c0198f800842e9b700004080015108003fb02110900b4d833c0001a064acc00400801b83002304807808006ad010ecc80861bddf0004c08023a70364f8814401cbf0051c08006b900967880f008001b714d408802c081725b00080080120862447000094803021410c0012059e28003603bcec008e088a0c100003080260fb524000c0f7ce4001009888c002a061c6800c80d2f0800f608001b70438c4801604281000500617b0008243e5f40036080004708001390d8b4140380800097027790803a12b60400d208dbb801440801ebb0c24f0844a080c307000bf4828a53dba8000a05b914000e08008211182688004080038b074d90802c5032480024bcd2f0002e08222d3000204801804ecfc0042239b200092080314b02948c801e080087104a740801e01dbdc00300397cc004c,
  0x81700b001ae88092242044000c080078d003c8c81080801f0d0021c4812008f0f6700002c83e833b34c015e0800fbb0014c0802803c2100012080089f002bd4801e060db0001208253db000894802a5a7b4800e0019ad800100818af3000528800804fa1801e0080043f0080a880040800067080015b06bca100600828fe7000660801403d708000a167d9c002a424410002c0801591006148802e080371b00099c80840800593020a84800608027190012d880ce08016bd00a18c807208005ab022b888034080227f000960800e73e04400b808f13f30000548072082183f000510802008009d9004370806003c3700070080235300297084400cedb0013ed2400c00660c9ba800b8081503d002988805024fbd80012084032d000194801603ccd8004261cfec00442b4d340036080048b238790802e01d034000673baf800a80812e690001c8800208022910017bc803c,
  0x800bc300a0cc80528ed598001a08003fd006d9c80049113f4007208000a75710c8805c0800e7d00541082920800fbb00156c80d47dda0c00f037eb3c025808013ed276c94820239fc9000da0be8dc007e08167890004c0801608005cf038bbc800203d7f0002e0807fcf00deb480189f3dec009c08045a300048c800e027230001c02fe680044891d10001ed099e400180801183009d04802e03df08004a08aca3b00005c801c01ff2c00a2081a1730015a8810e02496c030c337c740002080b0ed0002e0809608003df00ce3c80120800a810023b080ac080158300b4a8801a080a6ff006e8c80220540c0022a8a43e4023a083c0df0002d880460802fc30080f4802a08013f9170ef880c8036b78009a5c4f0c00240800d8d002f1c802a8e9ff80002080092f47ebdc80040805c05000c54800e0800fd30105d0801e08124b100020c805a19c0600064,
  0x8247090006fc82d808282b3000064803a0848e6f0000c08014c12ba8001009f5c1d000018800e080a8e500205480461ad27002d208005290b089c80343be08c003208092870002e080280d3410000c01f368008a080065b29730c80320800359025700800c08001cd08003f1009e3900420855f4500008c800a081c4a50002d080680803259000580801008000e5cd7b20800e105c94004c40a7540030080059f262464811c4f25bc0076031c680014080366d012700800a080095518bb2c80481daa5c01ac22057401a80802ecd00101480a83e75340398080c6f1004f7c802a08001672726608018080286709d8d0803c044348001e08182ed0000a4805208228c7001338805a080030194efe480f20485c0006a019fbc00141bcb44000c0feeac00223db6d8006c08006831b2df080600805827000330802408013af009ac880080aab580042080daf50003c480161fe8e8003e,
  0x4bf3d800bc08a0301000020801e0f5e7c005208006a1117c00809245b6a4008256146801ac01df800060080babf0004408046081c14d00020480c8401f9c003a54c030000208045e3004304804204bfc800160f441c00140805f270002cc800c68f6ec002e080226701f860805c08059e901b24880060801da500722c800c0807d77000334804e8b41280090080009d8099a8803408038e30008a082a209f3ec02f408021c1000df4804c081d7cb000474806c08002e715bff48002081c48d000140801c334ab8007a08008e100611c8016080084151d9f8803e08108c1001754805462e6c40060087215d00002c80300802eb10009d4817a8bd530001c083baf70002288020033ec80034085ce01000270801e4fe9b40134085e2f7000104801e080022d93cbf0800c088c18007631b5dc002c080046901252c806a08001670d14c0806e0800f0b00512c80760c562802ca,
  0x1b71ac005008000e3080011901cabd05560800b570072d8814c0803d1b00bd40800604cb2c0010058a940024912c9c000e0805fd50006b0804c0807121000e888018c03a38001e63d05c00420ad958003608050e3003b34804a080061121b888800a080ec4d0002dc812c32aef4000c080044908005d10049d5001208001c100b88080a209089400301035e400061867b0003c081a6e70000a88036080035f007434804a0800151ae09c8800a080475d03f0b4801e047a78001a08043ed000764802a34b980003c1132a8009a03434400727e1a100032080652f000c64800c080045d09ac0481ba08003b304d400802a04d484001a096f75700002880540801003015790824a081e2d1000834800c01f104042c62cd0c00260800bb9415b80804008032cf0021008096d0362c001a080096b63bf2080425214ec0046bc0e50009e0800047977d3480100800239ac833c816e,
  0x800aa900692c80b8080e615006d14823ca63394001e196bf80076a7451c002c0800065080020b1703b5001001ecfc00382ce1a4001008001b10d6ca48044084f07f000254800c0800985019ce4806408004d508190c8120080035903750c800e080eb3f00011084800805cc90012d0802e89117400320801ecb16cf108016028164001a0805f5d008690802a080d9d3003b2480180801c4f00cca480280800e71105cb4807817454c01dc08074e1000c1c820a080065b016e8080e410f0b8000c080836f0018a08076c6bfc4004e08000a7080024b17f119001a0803a150057f480100801f97055794801208021e904faa0802408001df184878809002bed8002a095664001e073668008a080543b004f1480380800cfb0242ec805a08011474b7c708006022ed4000c39232c005844e65c000c0485ac00385831b4004041b2e4000608001bb080060d00ab79000c0802e19020df08054c4e3d800d2,
  0x8b4890000a08003f1007a1c800c08afb370000248042d167c00018273a5000803368f000f002323000045e8bb800bc084f90100013081720809af700023480aa0803b9f0035f880100801a2f0249d88038056ac800880712c8005c939620043e02ba540180080096b1db984800a08004b1053490801403e368005a0801d8700fe54800a08001255b896080420723cc00481f25ac001e3dc110001e08acca900003c800c080109d04e5c480422b2a0800b008005b3038b88800604458400040880729000054807e080013301e8e8802c080430f00403080046d903800146426800178440e50005a53798401e0bb140c000e040f000006080467b00a2ec810c080068500429c802a0803a1f001998801808afe1d00001880960487d4003c080064100a2b480140800ed1006c0480be01daf0005422e2b800d808016750253088056,
  0x28d01c00025279c0005a0800a8b0d019c8016080170908ee60807a0828fdb0000d480f60800b5101798083d2022ffc00fa080410901a5f880361e4fbc002a0644b8000e08001b70e0944802e0803533001830810a0781cc0348019a8c000426e5fc0090021f2400480b1d14002a0a0e0000780813649000db08024118ff8000611111400600801145329934800208026d50180b8801201d72c0058080afcf008e14800e0800683005ba8803a08016190032648002080036d11add080700802b3f012d50803209398c005a026108004662b83c01c829d02400aa03f3b801a808007090021188014489050002e2e8894013a087d503000020801c05956802ee02129400d477f1740060080c86b00422c80580800be104838480de08000d304e138804a0d9c64000609f448008a7c04ec00180804e0b00fa548012,
  0x42eec00640801b05061a3483085ff9a401e6080e30012408011f504084880440817fdd000c80803c01e2a800460812adb000294800823f8cc00ea0800115020818800a080b62f001044803c0349d4002a080245f02f688805a08015671e1e0c806808021950bb7b4807008002514716fc8002d521500106082a755000084800e08035650051e880d6080127900105c80060800b6500c6f0805a0ee80c005a08000f108005ad030a09009608000a31336a48252082a9850000d88048036828028e080831b00036c803e139930001208013d901d3b4802e08020ef00f1b080080bdc8000420804819020d1c805208001a5549408802c080016101f10080ea08103cd00146c804608019a30b7ae080f2085127b00008c8046931110016a0808bfd0044bc80f608e283b000010805e080185515a5fc81a0056eac0022086cb2d00003080140803d03003d28801c1684b000140800a6100dd188028080018d1164a880504ccb88003a,
  0x2ba4a803240806191005670802696f02c002a0412f00040229d70005a08033ad00c05480f60800ef9003b70803c0800fef018288802c833780002a0800ed5106e2c800c1f44d4003c045314004e08379f3000500803c082936300093880120669c4004208001bb0384208012080cabb003ba4805a08001f70474b8801008031610069a8805a0806ee90026c4803e0cafa8019c6c438000c6080052701377c8188060524017a08002d7005230850e4e93cc000ea6053800040800101ce5dd0800808000670704e0800408164fb0000a8801201f44c004e0801d23014f288086c04d840004071d24002c0801ec5000d9c80605930a400240800829002674806008008cb04a1dc801c08001df8abd8480484abcbc00500800a93218edc8034080491900b1b4803824bf0c01a80806d4f006174821e08003291bef38800408001a500a6b0800608000d31083cc80240804b4900f7bc8044,
  0x800923223ce0800e3f7a9c001e0ad938001601f0a40050b1f7c4000a08236f3000078801e3f294c000c08067030195fc8048083a0b500006c80080800f25002234803a0d20000084080119b27241880120804a89003d2c802c8cb844002244341800060314f400420811d4d0018d8804a09934400646f5de401285a2c240136061cb000a4b73808000408019930528c0802a08515e700030c80540800edb02de34802c081d4af000dc480460829d350000608092b86bdc02b274bdd801363f46bc0038d958140034c9e7b400b00e6ee40016080013d016c3880300ad9b801260800af18531348110d5063400222700a8000201b88c00281eb7fc003e0c9c0800300802cb3000f28804e0b0bcc00167eea0000aa0800a31056b1c82c8597fe4006e0935d79000040812a462fe4014a,
  0x80059f00b92880ea3dc59c0006035598000c08003c704d880807a2b7a34001e4e7990005408000e3080010f01cb99020803217804500800029a62eb8801247412c0026d76b8800ae080cdf700192483220800335026a188042082f2df0000b4803208000292e9f00803c02fe18000c01f730009608010b1001804802e0bfb380018c28ed8002a172ac400680c06331000004800608065ad00cae880040803571000a8080141c37a8007014629800260c188c0040080008924c6cc8008b2c474004e2f450000220f108c0026c38cf0007202eb8c004e0800c733f7c908034086a97f000048801274243400c80800f4d0ce3148696082d01100054882a0138058002208003fd0058bc803602374800062ea1fc00180804b3b0013bc801a0800f6b013d1880220c9084003c080127100cd5c801808034450018cc80020f677800dc,
  0x21d28003a1100ac0042253770048e0801c2b0013dc801c0ea56400441b996400042ccc94004208005650bb0f880026af69c00061d7e4800220c906c000c227b8c0018083ec75000204801e0951285000030805a9e56a400180800fd10027b4804408d40b9000014803c02bd2c00780800f9549352c80661b659000760675fc0062babea00318080351703fd90800a564c6c0018da13fc001206814800962aacd4006c080d58b00263481880816f1b00010c828208007cf003cd08090080031d05f15081ec34bea8001c080161508484080184bbbb0003c081b3fb0006d88008a0b33800180802aeb002bb8802202163c00184de17c001a0a289000161f5cfc001e690168000c080002f08000ef27f81100480550e000300800047080006707eb41003c0c1758004e08000df0726b4802008007eb03a744803a,
  0x14275400ca080468b015900823c08051470016d88024080008903dc40807e04f33c00c6080b915001a788184080072764eab080a8204de002f008068bd000280812408015c503bf5880a20900b400060801f9109d5a8800802c51800060800469004334801e265730003c082033b000358802207673400201433a4007cd7442c001a88f3d8004e0813b6b0011fc80160802ea502076080320800a75018b14807c06564c004e08181810002e883961115340020083792b00046c806c08005091588e48028080d2a300030c824204d690003443be5800c60806745003564801a080006709a4f8802e080064d00b2d4808c2e598c003c6ed2140048754624002e01a490000e0813d0b0032e48106063c780014080fb3f005d408024666db800220805e3900d6d4800e08021b300324880049c60f0006e12a8bc02040805e75004ebc80a208004c70059388360,
  0x1addec00300800c91009f0c801a06f7d8002e08017ff01de44803caa121c01d408020470034ec824208023d501b87880be080300d0004ec8068cf51bc000408016b5001f5c807a080c17b000190800c08016090044c88064080e55700099080f8080274d005b4080d20f7c9c009085de9c000a080083f1ec2b8803c0a26f00014080ace1000148803608120c00160c5fd002c60805179039cc480220595e0002608000f108003590151fd000c080017f0bf204810c08014990020dc8192cc00c0012006d2000150080008b123420837e073224003201d0000012319bc4001203b61800662bc5dc005e073350001863d200001802a090000808005a7c844c080a00800a3100f7808020239cc000d2080536302656c80c00801c130111f4803c4fecc4001208001d3020680802415e038002a857b7c0064081966100012c801e080d2c70005a08026,
  0x8311e9000048803209c9c400167a11f8003608018430471cc801408006b900c2d480780800d8d00257c80600805209000454807e08002a50084088046080028104c11c80020a443800121d545c006c668a9400ae6442c000c608026051084ac831e020d8800040d2510002a08210c70000e481c808000fba6a07c83180830ebf00006c8012340968003c082cc050003c0800c080031d0229c8800608590d100027c8002080050b1ed8688012081889f000f94800a28c4a0001e5f27ac001408012733708948004081e9c700096c80ce23e0b8004c11fac0001a067fac00166620a0003e08000c101b37480d208040430077c080f008976cf00002081360800709025b6c817608001c916f7a8800a08012970531b4802a08005030479a080325fef9c003c080b201006964802a0816b410012508106080143b0de7d480bc01e9a40148080063d19fa64810217c62800ce080a22f0022ac8028,
  0x8005d500fc7c803608199550000b881264020bc053e0811f51001110804a0802b13000bbc838a31b8d800100341e8001e0801a7b090f24802c0801ae314778480220b0bb0001e080039704112480420ceeb0002c0a952b5000008800cd7adc00064080ff2b000438802a0eafb4000808bd11b000014801c04407c000e01f240004607ccbc008a08001df07986080541b65b8001a08033a302df64805208001b71d5b60801a0605e4014e08001eb4847d0804208003fd728124804218ee98001a080042d00a38480660800b2d002ba8800a08009f70073d48026181d4800720b10dc00280805b1f00060c8054214bcc016e01be10019824a08001ce080c5d70071dc838a08000ad08007130199b1003e18e9b4000c08097d900104c803a0809e2700028880200800611088e888012346754001208008a50071c0808e08013af0020f480421bc8a000322b17d40022,
  0x81debd0002a8806467c140000c0d933800ba081381f002934800e032fa8001c025da0006e0816e5b0006f4802a047c5000100a3230008675d7b4002808003fb00dbfc803c08579cb000204807a53c5880054080024bc2b8e08004080266f0753d8800808009fda6317880660800047340f0480de0806845022780803a080065b003e04805a0868db900004880320806295000284805808001bb1493948258044c64053408005fb01e0848008057e5400360947c7f0000108004080483d00088880480801a7d001338802608014710073c480461320c000020805c5100071c801c0800bb702d2dc825a08001610800419016031000a052cec002c9114d400120f9a400012080024b03244c8004080036d11640c804a0804283000700804c080c5c300415880084dec78007e080090704c9fc80ac08168d10003fc80080801c1903314c8028080051705246480140c3bfc001008019491bf5f4804495e34c0048,
  0x80012501f798805a0850abb00006481fc080043f0047dc81da039678002a027d5c000e1604a8001e02be4c006005e6f40046087ba000444e4e2800240800fa10556d080100c9e7000380800151051e008094086bd970000a8802c082672b00008080106c0f60000c04aad8000c0803659004ad0800cb10ca80086080b0c00060800829024d008028086370300003085180800e3500b08081d2028f2c01ee083c9eb000100802e08023f9003edc800605647800360800dab00804c808a083b1590006788008080006d080007f0257390078080321d01bf5880340803a79009cf080260804483017df480b2036000000e17e234001e0801e6d0211a88010081a0a70002b880500803029086de880160800685022efc8048080038b01b45c803e080158308e4b0801c0802507001008805a080bfb9000fe480202eb17c0010083008300012c8066061b1800a2080021d0097ec855403074c0192,
  0xe90f002680481200012019ddc003c5ffd24000e0803d6f03bd8880640834f43000060800608000c1022be48050080018502864c809a3cf840007a1902ac00040801e2f003234808408001c1034bfc80120800a9302fbf880c02ab59800cc080a00003008001e7355aa0803e085d3010001648030080016fcb194c8030080285d003ebc806644c378000a081104d0012248074080049d185c3c802808002b30668c4c5cc069b8c0136083bd890000a88030080009d05c8c8807a080138b0a1ddc80461377d80032099f1400940282e40008081a94500136c802e093a1b5000030803808036bb002800801e0805b67011fe4805a080124101ecd080a008010252b15b080360800f7f0f8e74800e080082300fd88805408006ad36bb60802e08004c71894148002100002f234740802208008c30071f4801e0804831000fc0804a0800dd50010dc8088c5a534005a1707a8006c0e5350017410822803f8,
  0x81e359000d1480426abc18002c3c3c1000480808c27000be083a006a9e0004a0804937002cbc80760c08a0006e14eccc0028119d9c000e2d3238000a89dbac0006080019100ddb8806e952a540004080c23f00123c8078087113500005480180bd17400ae4e2d18007e08052e501f6ec81860801f7b02b8f0800c20e9c80044096a9000249add5800a80801c4b00396880302eee3800540800fb3149450847e0e1fe400e4062f6400480ef01c004e080501b025c2080120646a4001840b7ec00060800bdd4fdd0080b408021dd023d4880620845b63000044800c080048b01eba4801c0802ed300231c807a0803b5901abd0804809f700000c087068004204bd3401380800df300372480f69edb780108c7fb5800460800eb70127748032080060d63944880120806f8300143c80280813bbf0000b482a00ad3c400f2,
  0x5dbe20003008000430e490082941edf68000c0998400050080197900b3608018080289704075080101fa4f000780800ae500492081080874d1d000030839e083692900058c802a08006c50bd7c0800614aa4c007c044604007a083d28011208045af00174c800c0e42dc00206c601c00240902b5700004c8054b6b36c00060833ebf0000b08018051ca00076080007f08002d716bbc5003056853c000e080072747ad18801208046390083cc8012c869b000400796500206c6e684028808001e700a964804201a4d0005808007ed7e5e20801e087f885000144805a08005b351f03080247c3038002a0606e4005a0801f39009420808408022f7009f4880320800cbb0188b4831e08005d50093f88034080224f05c4f0801208c75cb00003c8020b2426c00300800f53197e7c805a7b2438000c08006fb5b094080a0080a597005d0080783c3f90001e08004092732948024,
  0x29604001808000b3171654806c08455930000b4802a080416b03f8d080300801af30fbe5080720801b6504866c80120dee58004208012c1019eb4809807c02400160805dc701f3f8801a0c361400340800bb700210c802608014a10c052080820251f4007a33164800ac0800455005430817004cdb0001ca6bc18000202bdcc003c027cf40046080006d10b5d080725a050400560262a00112144b34010803086400849838d4002608023bf05514880185a57280192080499700a3e4800a0801bef030ff08086080327b0004cc805e0252780098088ad510000588010400f3801f20b154c016a08001cf0650e080fa0802b4f00e9ac807a080118309a6e8806625a72c004e2266f00016080110b00fa44802cd84d2c00062f36c0007c58d3e8007208010c10635ac806608013ed034ae8801e08012d105477480060828c690002d08078,
  0x8005a712c13880506b6e4800b2080026b00bf7c806608001913de4c880a25f80ec008006c9f4000a59d60000a2080749b0001ec81a0080addb0081c4813e251300001608a72bb00003c803c08623a50000b48084080673f00075c806c033dec000c105924000208000650800095052fa100e2080031d005a3c801e08001af1cf3e08002080183b0689a481920939d05000038805e08182e100141c802c0802b3d055ed48028ca0b3c00020810957000110806a08005e708efbc804a08010c10042888058024618005608126ad000b8481e608015b50118c0802e1f13dc00181a148c00360801087004ea880245e0e00006c083dc79000498805a0801ead001f44803c4fcd7c009608000fb034d70801a021c2c00960a877001600805713014cd081708b483001785b2ba0028a2d68d400240802a5f078f1480182e774c001e048a18001c25092000a80801777025ad08012,
  0x80060d4de170807e08019b5001aac802c4bf3ec00481ded74006a080543b000ca8802006f3f801fc080003510482081025873f4013a0801915037ef8801c0800463005af0800808043e1008c20801808da30000a08109670002348044244d0c0034214254003e0f0d3000409e69d0012c43c968006e0dd9d4011a080043f03671884420b9b2c008413cf74000608001a5481170800c04eb88000e030e3c00100800c5b0b4a14800e504a40009a0808f9f0003e480b6080038f19e6a0809008006fd05a400806c080244d121d3880a00800397125e98808c3d46b000161f128c001a0800c5f00f37080780807d53000280803a081e29b0001d4803c080065500f0cc8072542a3000b408002bdd0bbb8806c08023450298b08098080277300164081f0500b20014c84cc680126080cfef0008ec8036083d3990002908048080051122da80805a0acae40052,
  0x2b4180136080101f00c48c803002b50c00540804faf00bd6c8050432e1400401e59f4000661ac5800aac8635c00360817317000218800a788f7c005c213c3400b401b36400340812ff5001fd4808408004bd009b7c802604a00801a2027aec0068080f60b0043ac807608016eb003798831201d97c003e08003b900b10880300806791004f48800c0801837002710801ea7c90c004008474f100018c8014082f1d300073c807e082edb9000550809008050d502239082bc0396d800ec0800bfb007ee080040801c1304b5e8808a08062a500d6bc81403760dc002e1737d800180b179800600800b23001a28800e7633b4000c083620b000044800408b706d0000548036,
]

theorem S0 : RSFrame.seg 52065431000000 52065431997872 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510441441454010551404551051451451541555450451150550414055555455555554514555551551451555455555551451455455551555554515455555545455554551555555555555555555555455455555554555544555555551555555555555555455555555545555555555555554555555455555555555555555555555555555555555555551555555555514555555555555455554555555515555551555555555555555551554555555555555555551555555555555555455555551555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555554555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065430991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52065431000000 52065432000000 52065431997872 0x410400000110500114000114100000414410014410104104000000110004010004104000504005041004510441441454010551404551051451451541555450451150550414055555455555554514555551551451555455555551451455455551555554515455555545455554551555555555555555555555455455555554555544555555551555555555555555455555555545555555555555554555555455555555555555555555555555555555555555551555555555514555555555555455554555555515555551555555555555555551554555555555555555551555555555555555455555551555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555554555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065431 * 1000000 ≤ n → n < 52065432 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065431000000 52065430991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065431 <= b) (hhi : b < 52065432) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065431 52065432 RSData.cov b hb hlo hhi
