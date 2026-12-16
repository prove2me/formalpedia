-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065151
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:55.957062+00:00
-- url     : https://prove2.me/submissions/11693836-b649-4a0d-907f-7bfb13cfaf70

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065151. Every even n in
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
  0x805e2d01e794804808cff7f000044800c08029e3070ffc804608002a10da89880a408853df0000708046080420500377480fc0801d1b101ae4802c080155f01d00c80240800b1b04cedc805a035bd8004608107cb0006548008022264001899777400127e006800401ef498001e081843f00026480920801625007f5880126a76e4001e0800b290b4d58800a080059505a4bc8092106f1001f008000c5080025f106cb1004a0752fc0018091004022608003cb1b480082000802e190154008174163cb8000c080201b03e50080180858b0003c080038b005d3880460800bdd002dcc803802314c00900819ee50002a48022080007f06e1a8800c1283a0007808024cd0e46f0807e41a03c00020804c79000b30802e08244330003b480245d42fc001e0cb3d00006080086903f4bc800209df0000460801ab90014048006417ee8005c0473b000c605d11c00240e8fcc1632,
  0x80022301c94080161118dc0060080946d000dd480fe08002f94d1c3880ea32d074011e08d5673000018802c06a190009a53c6c4001e08008a504ed808066080467f002b2c8024080089b00aadc812c081681d0003fc806c08011a72410d480c802e0840016080003b03c78080328685bc00a8aa5ea4009c08093ef0002148286b824c800120802ba9000bc480065cb5d8001a080ab0100141480160804dc90080588062080075115154480540800b8903df8480880808eff0001a4808a08044bf000c1880e008016c3001628802804f96801d608aa7f70000bc80c416497c002a080017508001c900fa510008080222102a140805aa17694000a71df480002080181d005384806c31042c001608aed000c8ad7be0010618f744038420b4f401b60800151117ba0801291b204001a0803401000478801208099490034cc802e1e664800f009ff78002008000e9080013701eb69401e,
  0x80057700887480260548080054019c60003c0693f8001c02c43000a80800017080033d3b24a1000c3ac338003c08008e1119610807a080224b000f34802e0a7d00001808469730003f080a808004a97cf98080980800de56d82f080d20800f7f00c61c806a08001eb46da4880140eaf10002258968c0102080dcb5000e2880240804eb3007560800208009e3008e9480222586780006080015d00efc4805a0804d65002058801408010f300113080340801da702ad6880200804f09002d58802e6ab8dc008a0b3f2800360801345088bb48044082dfc00d22308c000ee37aa240048080106902439c84f4040ea400040802c2f007bb48026d1b16800340959d000261f41a4001c03eba4005008077f900084480ae09717b7000010806c0803fbf00057881ce8fe9c4005203e56800240810f690000f080140d8748001cbb49d000560890a40102,
  0x13a3f00036080353b000b74802e08031730018a8800e3040240018066e5c000c08276fb000284804c080062b07a72483b00804393020aac80fa0800bfb0043c8803c1097400044080006502999880240815fd3001c1080060801139013d0c80640206c400e40800eb7013c14801a080004327e12080526471840090080072700485480680a4bc4026208043690006a880e601fec4003c0801b6b0010848082109080000e08008db029e34800cb753fc0036080062b00452080220402fc0042080b68300154880380803941009ff8802e605cac000c080160f0291b480261c6858002804d5f8029611decc02560fb7c0002a0805b4901dd84800221dcd8000665b3b4008401b55c0012510a9000521571dc000608003f518e280800c0efda8005008004c702bd188234b9426002c40cb60800127e7d5400400fcb040030,
  0x58df401d00822acf000a1c80ee057798000c16b0f0009c08146030008e8806e36c284007808008274717c4825208005d14145088196114cfc0002080026503c3f880240800139080058100cef1005408001cf0454d880061bf9ac002e08006f1a59d208018ad517000420fe16c00180c3a74000c0801bbf01b0e480180800565002ff4801a081b49d000280800c0800959077e5880b208000c101e474802a080854b007890805608350450001dc804c88e3cc010408052730050d480ee0800b471e17b885340806601001e60801a0802ff90061e4805e080183505a930803222f76c00420800011291f5880660280f4000ad2dfc8006c080161300ed30808ca82c08002a9d0b44005808032f9016404800e080356f006d288036089412100004c80660801c810119e0803a0801ec700720c811a0801c73000bb8800e0c3cec00ea080654d0002c8801e020974001e1200d00036080637d005a5c802a,
  0x8078590016e481ae277338040405a9a00240117d6000541bf7e800063d567c0078080452b025744803ad5c3d80042092eec00140803cd100096480400801d750009b480247b3bac002a080352d00bb80806828af3000c408006f7030c78801e08001cf1f4b2c8054050fc400440a66ac002e081c6df000ae080380820c530013d0804e02686c002a080011512b000805808022630db99080440802e1f0709b880d00800a570ff198816208f300d000054809c08002f516fb54801e08055ed000b70801e0804813022c44806808022e50006c4854c41b06c00040834e29000054800608001cfd5a4b88054605bb0002a0441fc000e04fbe0001670fddc003602b9c8006e08006c500ca8480940803ed7002acc8002082bb9b000880805a08016bd022c0c80c6477bc0009608025bd003f14801c0800d3f689124802002bacc0042072f980090ca9b28012a,
  0x2267c001e08053150025b8801c080004fa0e9c08072099b7c00060b1030000208030d1046fcc80a608017e10010808386408454019e080148d01dea8801c158d0000060800d2d012c6c802a080016f018ba0801e0803023000c6c80180554040090080017f08002a500c3250014bfc6b400180801ad7003c74802e630d20001e080378d002c648038081553f00100c83d20845857000110800a0802c81052af4802408006df0fc39c800c0800199425d9c802a080fdeb000588803e08379730000d4809a0803f0b0022f8800e1cbb740016553d700030080008b01e9f0800808014e302882080462dd584003c080b76d0052bc801208018a723c4788032081af65001ebc800a0867a1700024080240800d8d001128804e08005fb041ea4802a03a0380012052fd4007816f89c003e0dc50800dc08000e503d74080564ad3640076032aa8000c081fcdb0002d0801808112ed0002a0809c082021b0001688032,
  0x803db5001a5c803c046a5c000c080cf9d004dbc8004080058f31c1ac8012080109d012bd08050cf2050006c080811d001d38806639c28c00760801ce10014a080c608003fb0068ac80ec080d99f0015ac803c0801de10461bc810c080077901fe0c808c2959f40096d882a80132b85df403ea0800f530018b0800c080329f08a1588034a912500026672d9c000a08454d5000090806c08000ef010f68805c08051a300d400808e961f8c01b2080980b000880801603a5fc003208013f3199790800a4ca6940054080ecf500204c80300800c6104f20c805605d268002808063c5005ad8801e08008e9003d14800c08001e703d11c800e0800d8500155880880800ce5003b88804a358fc4000a0f8c1000780adf4000061d86d400684087840342088134d000160803601c34c00a0080b393000954800c02b20c0060080259f01638c8020414b9c0066ae1e70004e,
  0x3f26b800020808909007aec801e193a78003a0807703001dc480183a83cc004e080b8bd003df8802a080010f0a74fc806cb1e01c003214cd080046100004faf37ac80980828c690000ac8622a10f88007408006410c81e0800c089e7b50000e8802804eca8002a074a0c0036a5b3b800ba08009ef0091448096b7bef8003602e9ec01f48c2b04000609c37990000088012080875b002b7c800a08000c101cb00800808035d5047db0802222cbfc001408002a10097fc806a0802e5704c5908008096adfd0000208028027c30008c0e4ed800186b835800c40811767001f808084080622100bfb8808c08048550006e08082147d8c02dc0fe07c0026299fc801ba08364e5000084801a0841d0002408556800c408074dd005fa080a408008f997766882e020000037a89d881440800419168630800e081534300126480401b4b9c002008038b70018d48054,
  0x14372000302303c0008e0800a6f07a844801a04d630001011bf50003008004810462f0807a080138700248c802206b2f80006ce823c005608012d1325a00804e1f609c001009731c500000c801a0a84d000580800e597451a0807aae9d040028080004308001b72656ed000e3adb0000580224d000d2ad312400260801bf70163a080cc080b0870026f8822208036310013c484e60213c8003c67a8c000a82892d00010080fc4f00039080180e35e0000c08001c1012018801e080035b04014c802408002a510f734805a08002c50078f0805401cb780024080496301b4e0800e0bad91b0000048012088c600052ab026400120800f290151c880080b9578003a08b914300009c801a0800b032564e0801c0800e090024788030119bf8000808148c30020d8804603b46c00a2112c6800c641a3e4001809795c004802e2240042,
  0x800b03002a1880ec08266f900086084923477d402881bd57400280800fd3041ff4808402e3a4005a0800f95287be0800608002dd0ba2ac808a080004f02fe80807e08002f917fed48054080016f11f21480500806511000254800a08032cf00055880960805b250002dc803208005d10115888010304c9800122d7524001204c770001808565c900030080e0079fc000660803eff0025e4803c0800f29002ef4806408089ef0002948020057bcc003409b46c00aec52b30002a080028708005d500bbbd001e02fb200018086762d0001b080181d55c000025b28cc002808003e532e1dc8008080276b051a3c80c005fb04000a0342d80102029c94022808002834e6b64876499737c00283c69fc00241c845c00020804ec103c5f080540835a1d0000988012153e6c00240c264400283b703c001a43d1880022080cf65000b648042061e300008,
  0x104720000c79cf48003008038a7001828808808028f70006d88014054950000a080b387002e4480065a6f9000321585c400660800287089660801c0800b3f004f3880360a4282100000c81d027d144038a08000ad451a18808a5050c40078226d9c000604e668002e0800acf18aadc8024080085300cabc805408012cd05f73c807e08003c708004b1004a1100180800e1d0090c0806c6b0ce8009e35bd6c019e080214107475081480863be900006080a804cd10003c08e5a8003002f7a8005492b2f00048257b800006305ebc003208000e508a8908198452ce0028c080015d269e6880486fd2a80038098a28000c8358100030b42a50000491e6a8007a080187d0099dc800a08000fb3129c080320817071000ff4802402a814005e7b9678001807bdf80038633d8800100800d030a4178801e08005d13b07cc8012,
  0x8004ebcf325c801239e9c8002a5478a4006420d72c00b6080b1bf0086308058026fa001560805a01009cb484fa08086c5012a0080a0086406d0000c0800c0800df3003f48803608004b1268a6480a40eacdc0016d41408005408000a3044fa08080080def10021e080c001cae000240800af1003958802a134e9c00f60823de50004e8803636e9cc011a14a4a8003a098ff400084940e400280806023002364800c08018a7014d2480383bd2bc00060800a9901dcf08094080b311000a38801e0800fd100e58c8020080ddab000494804208013df25b0e880540800aab80eac080280bfd300042084246700012c8066080013900cde08368082b3e70000708208081607f000e40807808005b300c57080d8080001108000c58797e1008a0804aef042cb4801e40b03001625e94f401201c16dc004408008830ed464804808009ef002044800c031144004e0810fa30005008012099ba4001e,
  0x800281007b3c80140e67a4011808002e301ac6480120808e69001020806c0234d8003203613c001203e3c0003405c32800127eb22c001e08245ff000108800e080042703eb6c800a0863ec90000d8800c080036d096d50804208ad02100003c806832cda401965ca3f001b8197e4000f008001eb08002c500fbe102ac080055120396880c643ee5c0124d01c1c000642bc8800140c1e80000c0800ec300ccf8806408597d30000608060038ee0007e0800233763014800608002d7016698800c0817dfd0000c08050a507a000340291d801e015ceb801be19819c005a20ee28002816591800de08114d30000fc800c03b2bc019e08ee780078080835700d008807408002dd2347d08072080ab7300079c8088d7c6040024080010102d74480260a00d53000008802a080082932e9fc81f202561000a097ec900032057d940018,
  0x8067cd00072080120553d400144bf3d400483ae424002e587718002a2cd9cc00961622b800181a674800127ac424001e08039950020b8802608018e501a0cc803a0801613002178808c080040f00fa4080ea2d17cc014227f618009e4da15401cc266a5400a208087cb0001b0836008000bf0800359044731002470d808009208357c001eb4e0380018080326f000ce8806008002a501e9388030080a49b00b858801613077c00a2080062b0197e88168d0408800267268840022498fd8001410f760002e07f0bc002c095794005443d5340064080438d036cfc803e045880005402d26803c00251f800d80fc238004608001f71364c48068043fac0064c52f5c00380c32e400160803c65044088817c1891f0021a0801c2700936c800e08022e501b46080301e7cc00052,
  0x8064090061e48036080017f0ee5f8801e080020ba8e71c80182e3bf400160a974000aa081027900058c803608001b7021c80819850b850000a0927c0f00000c8060399aec00420803a6d012528848e080089b038284818601e5f0021a080250100096c800c08001f3007fbc802a08027c503e310801201d93400a20802a250a48388014080035905ca208024080029502a428804210deb400061bb9a8000a08000d309863480725b413000963f6e4c00300800071080010d0a932d001e08292e1000d0880140801d4b0246e0803c0804e17002e288012570bfc003a0801b2300b430803805b520002208002cfdad24c806608000ad28b450802a1bdb9c01200d4454003e4e5bc000b408001910324c886e2080bc8f00054c81040801345073aec805408029bf000784805a0815d9d000ad0800c7037a800300a6616500000880d6081acad0001d4802408005151a853c800e080006d080010f1fa8e9000abf8464005a,
  0x8001fd0269c480dedc0aa000080d44d0005a07ec74000a08021e50266b8824e0800059a6ba9c85ec086c4c00440829543000c14807e25ae10001608000e9046f148012032880001808006070e61f080060800137a61394800e080046300b5d8803c067450003002df5000ac020598000c0801f510007e0803808081a7000f5080045edce8001a08004a907b1248012080468d002470807808116bf0000e0809a4c7454002601a4a0002a70ec04002e0801a51007a1080720804a410045b48044080170929ec6c805808006550067ec824002055c00f60807edf000348800c0c3990000253c074004c080038f0086c4806808000df0850e4806a7772700306080619d014acc8276100001dd82478805008001e70202588018080691700047880100800fa10068e8804208002bd11b854803cb1ce34001e18fab000e60800bcf00d6c4803006cb0c0042080032b19b940807e,
  0x80abf5002374800a2edac00032c902cc005e08007e102c3a080661a466c002404fe84001808552400e409f11a900000c804e08016bd02bdb8800802ec880070080043f080060d008a490032080ef4d0002bc80de6c0898005a0800fb301933c80b40800859012824807811a88400060800e2733f19080464633ec0018080092f02c91c80b4080008920057480240800a7b015e4c80b4cb5f2c007e08000d301fc8083de1145640456aa92c8001a08008410854448012080d1ff0014c080e2082098f000e0480060683d0001e086c3170001a48012080cb9f006ab080560dc8740036332b18000c1e406000364ec674001208060110002b0801e34abf40052081159d002e50803808001b104ee808018027050000608111d300049c80a8028cfc00a008008232c0604805a0ee500001a2be494002e039f30001408004d5004768803a024b04003c,
  0x80010d01d000805e0800d85001bb4802401a064000e080fe69000620801c76d47800c6019704007a080d577003728802a1ce0ac00760560b8008a080243d002e148050adb624001608e0f800120801bd902222480480801ec711a774805a080bc5d0001e0800c1299d800660800293c484a480420800eef0011588294080003515423082ee04cd4c00620844b0d00035080040805f3500feb88096049e24009e8ea80000b8080067900b5508006080197900f294800815eb340040081131d0002ac803e080ba170001a8804e08627590001fc807e423b20020402a608012ad8033c00aa08fdd000b208003df004e8480080805b970003a4800c45257c001c080154100bb2c80240802a13023454802c0b2c7c005e572bb000c00800d870073b0818218000174b5b04810e16bd90032408011ef14c99880542c138000409bd30000243fb1a80032,
  0xe326800f60320040024080003571d27c801a08325c900041080cc0802cff001a9880be0800e3b0a7334800e0db140036008031f70646008312b90074004c0800fd10048fc8030292884001478ad44001002ed34001a080bcf3003488801c0498f0010e0228240006080002f076248810e080c4910005c4800c080266f004d1c802a080008913cf80805a080a585000264806c038ff400620800b032d8830800c08015cd0014c8800c0819963000100810c08000250fb3888054ca6ec0001204df64005006397c001c4648bc00f09184bc002601e838001e080002508003a90f173d0004081ad710000cc8002080142f0d08b08024080061f0042b880548dbba00490022d400140223640001c0800e75012c78801e0800a1f62ecec800e080038b08003e5015ad100300970c6f000010802a08004c10d1e54806408fe707000054803803f674005a01a8100282115c0c0006,
  0x8005db0039548036080f137001980801e6e856c000608001c90148f88060089c6dd000048803c080069d00930080140801529003b7880601147e8006c081fe850001c080de080f667001edc80fa43f35000140804d2f004df88442080085f016ddc802a080010f1bfa508048080284900d800801801b6f0001403c608007c0800593a433d080741506e800ae8bfbac004c02f7e40068caf31c01361964e800300800a7501ab0880303af308008408002777a13908008b97dc0005e1357d4005c08019db00c6bc805a451e6800224d61b401a6c519f802e845054802380b8818005c0813f2700137080100808245013fb0803e5890240006087e313000178811408021950016c0802ed9920c0026082ae6b00018880047cbab00030080565f016530808c08069f7008c78801c2080e000060800449c174cc802608009d90028a8810c02cb50000c,
  0x10798001800800aa9003f8081140804c4b0077d8807c0800071083be080309d9200002a8555f4010e08001d37f7670806c080006b081078802406747000180f3e40009203e0d4001003db24004202794800020e470c000a08010c9001320801431fb3800880800107564228802c08046250008f0801c081b5f9000e88803604ca340036028740002a08249950000b4800c31e144009c080078d06f6cc802a080008b087bb880021f43bc0010080183503630c80a20e7720001e080531d00b9dc805a0800611c819f080260ac45c002803594c005608b5781000038801c06efd0000636d49400200804c0700319c80dc04527c014a08007b53c0ca881ce110f04029628345000a808039fb061c40812c278758011408002ab082f40800c0810c1f002dc8804603e2ec0014080222b00292c8130080041b02d9fc803c0806a2b00075c8018,
  0x6cb300028080028707eb40803e080984100797c8090024164001e0801b31007ca88018080103f0049788078080059fc3884880240800907037580800608045610011e480520801b9100bfd0802a0800be10bd504806e0545e001a80512d0000cbbb9a800d2080058100515480021f3a30000c0803c0d0124d8805e08245bf000c24800e0803853000620802e0a3bf9700000c80362617080008297bd8002a0811f330003ec8030211de401f201b1f00658080495501cf808024080c18d000d388006b7c81c002c080814300031c8006087218000605495c00040805e0d0019ec804209afb00002080005908002951a740d00b4058e5c002e08244450005e880140c8840004c29a348003c08011d70417908018080004f0750008068084502f0000d0808a01ebcc0064b34f84006e9c1738003c080015101cc00800a08012bf046cbc8036064680001a080353300418c8366,
  0x804e05010624801e515b18002408024cd011290800a5326d400780806dcf018da4802a080403f0271c8801208005770800745002a55000e0801229001688803c081d13b00068081ba0802d43091c1480300809ded0001748032a7d03800583a0bd806fe0cb0fc008205f98800260800089146e6c806008107d100383c8004115554006008001b7047b74801e165168003c589050000e0391dc00241693b40022062c880032ba6e8c0004022df4007806c06c003c522f6c009c0800e27010e6c80c202d998000c08029e901b740803a093a74d00000c8002080becf0052d8801820879800840801763000cd0801c08006fb009d38803608007c9006d8c801a0702b8016008113ab000f7882fa08006bb01e1d4848008009eb0f690c804a0299b000281da72000020365ec00360341b000360810e8b000f3480420804a890034c080104108200008,
  0x80ca01000124805e0800f590144a8800c0800c8303a3e0801e08028750042cc8044080011909f6f480700800185143ebc804804211400020979180010169d880078080a5fb00034880140801dc5000d7080300a0086300001080100801979016b908014646b980024080c51d0008c08022513dd4007808000ad01ae2c8062545198000603e494002a02226800120803e630207ac80ae0285b80042080181d001174817424980c006608075f5000530831e080189b001cac84140abadc008a09d5b1d000008800a080d3eb000a748006080075700442880a201bf6c003608006c5003ca88006080609d0068c4800c01ee7c000608002099df15880420568a4005608001bb00e998805e2baae4003c77fe8c002c552764001608124cf000690803c08003976cd06880269681dc000407824c002408145450002dc802403be44004409b704012408017e1000a5c8008,
  0xf2340000e080016108002b3022bad00246a394c00420806da501c92880240804115032690808e081fd4b0003b4823603d7d800dc0800a9919b8d0824e593d2c0282080059f39e4508274053fb8004a39890c001008013d5000c54805408004e100a32c80482a57e4001a08015832d50c88028d3cf98000e08556fd0000348012025708000c0803a87009e00805414a058002a0274ac000a080391d0013b0803604398c00620800d030235c080ac058c9800240800371048c60802a0802e93003e34806248ec98001c39bfd00068531800002408009890043488010946278008a052c2c007e09e061100001880f00805921027378807e0806d250005c4801e08014a10129f0801e0ac75c500000c80246c05ac002a07edf800c00800cb50367f882c07b560800ac080001d08002a11188c100981324d0001e099597f00001c802e0b11f8034208028db00651c8200,
  0x8015911473f0800c4bd4e8005a0810ae900051c802a08008510c71d0801e019b6c003008062410017c4806c03591c00bc080234500070486b202f5e00032080018514456c8006022ff0000c087cdd70000c880b8080292103fe888050049ec8003a0277bc006c080057702d12c801e080052f09d80080480800071221a90c02a08011a500204c80540802cb7002d24804808010c100648c80b408473a70000b4806c08003590540cc803e08042f10447c880540eaf80004601a5bc00141b7d0c0018115d5c00043a83b4000209c9d000461d088c00bc750c3400060b5480002e0810c5b0006e4801e080013308002230425e9003c0803d8500639082b8464100037e08000fb40e2ac83060801fd305ec08805c080088327b14080160800083489bc4805008013af0011fc801c08001b706093c800208114eb004048801e2a23ec00340e8b6c006e0879373000038802e080040904fefc804e,
  0x800e7100621c8050048c5c00ac081125d000e1c844a973878002408002774da9c08038080025900e3f0800a080007f08001af0272350032080038b24cbc8821a0196ec02000803637001664801c08005d1005c4c80980830b3b00009480120ab698500000880168b06bc00620807af901002880121faa7c001c081370b0002dc801e0802b690058508050325810002402420800120802c41000524800a080069d4bae30800608089d10004d480360541f80062080136d385c34803606b398001e0366f40028080006508002ab04d91d003c12cd74004a02237000a2049ffc02160801eef0cb9c0825c019d58001408022bd0009e08034080d7ad00115880140800527017c50801c0800db701e6d8803c08090b900192080660801cf900ff3c8014080d4f9008804826a155d68000608018c1004e2c80540814467002054802e080332f01bb8880060874edf00012c802008010b1083aec802809d9bff00000c801a02e5880034,
  0x802beb0015a8800e09532cb00001c801c09ea0c00140804f07002cec805e435060014082432000100ec7c000de08095b700063c806208013450445c0800403ceb80024082b5130000f0801e9ec9c4008a08057a900162082dc0832999000078810408034c90542e0804e080244301f1ec80181008bc0240026c2c020a0bd10000120812761000d7c800a08037d5019d28804a08018b9000be4803a08000a7019140804a1843dc010cb45d54002a08658bb0000c0800e08038d500b8e4800a275430003808009ef0b9c60800a08024cb01f41c80d8081708d0005dc80c61ca3d0005c103ee800b83e3d18030808001195da4a880d008148e7000a3881f88d0ca8003808058a901007880520817fd10013ec8008b90224004208023c9001060804c08000c70153d88014081d7bb000aa0801e034c24003005714c001e0803611024ed8800603d0c4005a0800d8d012f58803a,
  0x80751f00dbec80120814549000508831208000c101a23c80100940d4005c080016700ab1c8012080091d079928800408000fb00fd8080a805fd9000660801ec50354fc80120318c0001e19356c000c08000df033d2c8074094604100001480ae0801e1300795880f605b48c008a0803c850007d8810e080008b04554480ea0800269013c788058080050302884880361a18ac00240800e7d00b8ec801e0800047042a68805a08002b3100d4c801802850c000e086c1810000b880b82ef96802e40804f190134608060059a2000c408000a30800443024df900140800f31007e5080280800043080017f0580e100181db35000060a8c540012a86fc000f6080228700806480240800f95054edc805417d29400d208006f7049bc08024138a680018080026b080048100772900c808027190006e8800a036c9c0054ba71ac0008088427d000154800a080023908002c5054d09003c47f9a000080812ca300197080ca05d8f40012,
  0x80040700db6080b43d54c8002007676800060800af1001aec80240804b0d0021f480225b2c60004a0802dc70141ac803a080086900ac08800808076db004898801e0be0933000004801003dca4011c080856d000dcc8568082c35900069c804808013450028ec802643c708003008000e5017138806608004a3029744803a083028d000078808c080071f0aa5f0802a08013c302c5648190080004709138c80b40802e2d070434801e0800167013d2880321452a4000c1b3374004e02b3a00012878da4005ed36d40000608001a30276b480020800bc3002ed08006080684500208c8036955928000a133cd4007e080044500d69880140801c3d053f008018080010d27811080ac08010e701162880140802cb7005ed0809c080023b024fb8800a08088030066e4804a08002d7093af081e613048401ae021b8802300805e0d000848805e9f6054002609549c10000208006080da7b000bfc805e0801a210aeaf88026,
  0x392da8003c08002650a749080bc08038cf0086c8806608209ff00008c80280800e57004254805c159c7400fa146c100110080e545007010807801df0000720800ceb25f45c80a207f14801180c514800e0081b181001768806408a9efd00006080a80800b473b4990801e1bdfd4001a0800469131fe0806609b127f00001480de08010af01c0b882380801b590053e8819844c29800060801a93001524803227cd2800120800aed0b33fc80105b434c023a0261f0009c1e75d800060862fef00003c80080801ae3005e84800c0800d8d0018ec8066080013d010828803c08164110003e08010080425b0051c08270150c600008036d30001810c720001e08272fb00020c809a0916b00020080006d03f43080340800097034818808c08010a500673080be080ff5b005a848186080b07b00553880560803ec30008b48108080368f001d84803a08428800a83f3d9801b208002d715332c80b2,
  0x19439c000c0803ba7000ddc801e08013871323a08010080365300078080fc1ba038001408039a7014c20803a667e84000c080457d0063cc803c4464cc004e18e340004e080467900048c8048080d7210030fc823cc06efc031808010850137448394219fe4000c080179b1d1ef480660800bfb113a60801808003d108007d3005bb100360e93c4006608010f30011888026044d14008e01e750000e2ae2e4001e0800b93031cd880f40801ab9001c508014661888000c080877f000310802222863c008c08011f50791ec811408002232e802c80d03cf93c001208019ab007a58806208053e900985481800245b4010e03c0f800a808162c7002cd8803a20a93c02ee0800bc300538880aa0804a6b00b014814e8ab0b8001e1615a400126edd6800441bac70007008000ef025530806808000497dd2c0800a08037c900060c80240800455069c6c80260342c800e8,
  0x802813000e78811a084e2d500008c831e08007270507c880c0038b5800040c4620003c08217c1000108801e08075a1003864804e08017410057f0801e019fd4001e8ef03800020896ec011803210c008c05426c0486080881b003400800a02004c000208000111355a8802e080e3e100012c800c019ecc001e080029501ae08801e080014b08002c500dbfd007a168bc8006a02001c00bc185c8c00b40800d3d002ac4800403bd3c00b60912e350000208118087ccc100003080c208004fd012adc80e8080082101854c80020806e170157888010085058d0000a8803808001398eb3e880280802acd0022688030d4d8b8000808004a90f43a8801608720e3000144803007c4ac03f2080017f0800335021b3901fe080036d0672dc8004080a98b002fdc8006080a86d0018d8800c08035c3009ed080420821bd500018c80ce1ab330000a080033706faec819408001b1055d6c8048080025103f8cc804608085cd0007f88002,
  0x801d87002a04804c080d3a50005648066081273f0002a0800c152898001a0802141019154803a08002a5014ee0801e197a24001e0802e1f05d7f8807a0800a31002bfc801e080009518b75880c0a95f9800c0080e0b7003038805e0ef16c0036080213505bcb0806202029c00ae47675000123d094c001208223ed000118805e1554cc000808020890007f4831608013bb151dd0820a082c69f00005480a408001c901779481b40804c8d001104817008028bd003604801c080000d3505d480960814075000bb8806e080065b04e854802208be8a900001880260800dfd0455b4801c0800355008bec800e79559800060978049000014800a08045e304d508808c0801a110aedd0807608003e508004810063fd00320a12a00022284f1c0008b78464008e082b6fd0000908152080017b06ddbc8048784d240150a8e03c029a083fb77000038804c080189b033bd0803231bf140004091c7400363e95980050,
  0x20d90800060876b2300004c802a0800fd122e0e8816202aa9c005819f02c00f8080337902e96480e4085ca4300010c805e0800dbd00bbb0808002ebd00028558480014c08007cf0626f881d4080dded000dc0803408016750026588146080026b02c20c803c0de98c00160544980020080727f0069f8809408012730021c080cc08387670004088006080467f0018248002045238000a082694d000b3480960858c0900010880e40803e1d01ac7080121b2214002a0800313327648801e2d012c002008461cb00007c800a0a759800267d6324001608000df080024b0e217100382c666002aa11f2ec0348080018d08002ef04275d006208001fd00e8288004080048b004110800608021af0037bc80481a2764001847a15c000801b08c00520274500062081f7d50000d4807801ff6400120801c8b00c5f880363f8dac004002f214004a8afc0801020803f9100058c82e8,
  0x8001b700c2b88008080020b07c178808e5d8304008c0801c4f098f0c80fc080e4310007c4827c0800ae70093bc8046080002ba7adc8803009e0d51000018800c08001c100ee20801e09504c000e08006f70c8d888036513bfc002e08010790f0d80803c072ca8003603bfdc0036080033502abd0800c36ef880072080486d032ebc80d20800293080051b013c51004202870400060806c65001e00803630201c001a08004e198f4e08066287f84002a08499bd00004080100808bbb0001e08054080fc410017888684253ef0006605a0540030cd6d7c00240800313048e64805608015bb0026b0801e02053c00300a199c00060800acf00ed68803c020b10002a080102b4c007c8046080247f036c908120080cb170005d0800e08058bd00566c80300801271000c1c800c034a840048080c92f00046480ea080120d033cb8800c179300001c082d07900013880484a90e8001e3760a400f2,
  0x4bed2c0016080060d57aa1080444e308800341166a000540829a910000a8810808239870003a8821808001e708002a101494900720805f2700b42c80064924b8002a08004450bc41c801808194400a00800049475b9c801208239e900012081202635e0001808011fb0344d08054019db8005008071f5001be8800c08008a501e7d080fc080010712ba588076080010f08001c9067b9d003e576290004c08012df006438800c371b80003c0800b111037b880181c33080410026e28045a080a2c5002514808c080f0e300055c80040800dcd001ca480380821857000a04802808006f7010e54805c1d725c000a26743800080802ba5001378802e14235c001808f3cfb000054801a08001bbda8dc8802802bb1800183714a8005c080d855000af080460800923002f94801403affc001c080571f002e14800608001a5080076100b3e900b00879b3d0000c880fc080014b022000807e371e8401da1b5dd002bc,
  0x80030147a69880b4080010701cab0807e0e6fb40022080108546ee108008080833f0007c08382080092b0189fc804a0806427000d78807804dd380148068958001203c7bc003e0803fad005ab880160808563002ed48068083a24d0003448066033a40028e080075500391480cca0bddc0034275de400660801e3d06ab1880f88e6228000c0802ae309fa9080820801a8910302c8006080098f0204c0803c0803ca70005e8806607146c00720b3598017a080011b0a1ebc8032acaec0007608002e31192d4803e080067f00b18880be6bec1400f202df680042195d8400042c6274000e08006d30024b08004080134f0907f8800c0800b5101af108158080150b062f00817201e98400900800191044bd4801e0800407007d40802601b094002a08000a3397ca0805a221894001608097a5004440806e0802719007aec812a08138cd0010508008080002b059600846003c3c00002,
  0x52d5ec002611a338026409aa50027008006a1003df0836660a1840028d7e17c0048080a59d00459c801232472000860804e2b003cc4806c0800e6b0010f4802a047c38000a0553bc0026080b051000de8804e32c1a400ca06a158005c080061f173d20804c09201c30000188024080003dbda800803c041b380006083618d0000b4805a08001c911d348800e080b33f00083c801c08024f7021edc801a0817acd000c408048080158f02477081b0cb627001cc082daa900013880200800133d88f7880281fe1c803de0800a934a1edc80e60801b65000da0817808004cd965910805a8b0344008a2b43b8000608032f3034524804a0535b800480801223045808801246c93c000a130680000e4fad2c00a60803119001c38801a08029c304af6c806a0b6a300078080004f08001af030661007a0800869029f1480a25aa268005e08019b50eae04801410bba40006,
  0x806f170015b480380858fab0001cc80587ecf9c007e2effc8004208011470a44fc801e08004250137b8806c7b29a001040818e8f0013a88010080109309a75880185533f8001a082b5b500016c800619c918003619235c000a08012413e035880440848007000440800c176e180010080011b080018515d5d9004e100e240050080047f009bfc802808001cd00f324804802cf4c002c02005c007c08006830042fc809c29ba4c007e10e708003608056ad00749480c20800d8d00edc886c424bfd000780804739011d008026db2b4c008e5db448002a625a7c0050040834000c2b6a8c00060801f39009880803a019e3c000208008152da208802808001019de3d8808c080038f35e120801c0801f990171a8805c08051b901fbd08022080092500ab0c802c0806df700829c807e08057610004e8801c431a60006608213010004a480140f4e8c001c084b86f0000cc8048,
  0x80803f00d7f880244373f004d80800b6f0ec94082220801709016f2c80d808000c508001f71b0a450014080b633007b34800c98e58c000608001b7008380804008043f100060080420807bef000d2c803801f954005e08641cf000030805c049d1800720870ac30000a4805a01f60000720dd354000403efc400560801b0500399880240c8fe0000450f0e8002a0803cb501da9c8002080047f0212c08052080020b0087e4804e08005fb020e80814c08001cd00884881302b9db80104100004fa20e8082e01107c000da0f091c00ba03f6b801560abe8c005401f5dc01f80801e0110f5c48052310a10000c080045d00931880080800ec301e57880041aa48000380800ab50014f080160816a8900153c801e08029d5000858804e080363b0004ec802a157428007e08000e902ce44800608016c300297080da0801ca3001da481b408002ab36cfb482840806593014bfc836c0b7a6c90000048010,
  0x8000e31a6ad880b065e8580018045748000a080021d0879b4803e080c2d500038880f40a2480009c0800a7f2d5b988162460ddc00b01429240018081bc130001348006083e05f00015880761cce5400a8091884005c08003b30046f480be08077ef000c7880300800ef90b6e68804a08004690167e48012028160001208050030170fc809a0736c800680881779000058801847190800e81c114802d60e516403a20800b5d003b88806e087e665000104801e6199f00046080262901c764800e01c4480006080026b3a44a4809023140400040b25cc00380802eb7003d6c801e09c368000a17badc00361200d8000608064850016d4800e0805567002f00805e080143b002574801a01f330004c080002508002dd0bbf69003202102c003c070144002208000e903d39880f63f50f40008710054000608064030004308084081fd990002088048,
  0x5528c00e411e444008208002ef19ba2080120812ce5000294801808006b9041124802603064000e208007735d4584807e080cd31000300804a05068c01360f0600005a2e94f4004a08001330393088042080247d08eb9480163fa188007808000b5080037706d2190044066eb0002246854c006c084c5a700021c800208016e10044b081500800a1f032e308216029854008e0241c800b408004cd0145e0802c08002230ed358801609a344002c08001cf78a304834e19c0580076037df4006008075b9009cb48012080002b080052f09ac0900600800e5919bb88803818d59800ee080202d00528c8092080de3d0055b881420800a39007404800208008230ec2a0801608004fd05c04c801a08000c50800355038a41005a08040bd027c7c801c04f1f400c2080109300fd10807824c2e0005a080238f11630c814208007b5020e088012080c4870001ec800c03146400601ef744005008047b100490c8502,
  0x42860009a080716900222c8006080001d07a76080b6024074007e08000e9419518805e0657e400a8a1d36c0242038908001008017b901bd388014089db97000020803a083304300005480500801327012a6480943488ac002a02d7b000140806e89001078807e03b504009608003e50095c081f808339e90007f0802a0d354c006a080008308003ad01e259006c080bc1d000cf080502645f0014202b58401ce0270f0004408000bf29b558802a841fcc004c6c3b4c002a398c5800aa080348101390c8012080351d0004708082234bac000c0b1d8c000c08001df008c0480020801979008be880b4024fd001ae0800233080057700f0fd008a07c44000d817b89000509c4250006003de70016c8ec51800febfce9c00060319d00096080004908001df03c14d000a5d3210000608003d7048bf480560800c111a7818815c080754d0003e080ba,
  0x807ba900165081bc061c080020080366b001298808e0a3e54001a22e74800100837e590003a8807438f0e0000a080028778bb44815c080007f02ebcc816e08032e9002088804a24b3fc00061eeac8003cab776000103f1ec0006252764400180f0904003c0800cb90018ac80e2081bce300075080660800c4102cb8c8008080f7eb0038b480460815ac30004c880680800949019108817e0339e4033c08d1d4300006c813e0800089080030102758900020803f5903418c800c0868f4b0000d481000801d0900558c8086080ce93005bc08006080539f00150480120227f0003c03c908007008116950004388026a562e400540800679010d0c804c080010f0ced5480060853d53000060800e20f26c0006080363b00078880b80803145004c08801a08004a300b1d4804208002dd125c50802a133acc007008002a501374c80361219b0003e0800dc7060ff482b6286578024008005d12088488014,
  0xace3c000c2db6940062080efdb0001888010080443b005fe881e6080188f000d5c8008080139323105c805e08039cd00180082d8082c4190000508028080003505be008050080b3a5000be080660d2d3c002e3ab888000636dbb4005414c214009608015cd1476788078c60d38000208002ab0201ac8052030e400006649be401dc080028703205c819008007090038c48012090eb80024080266f00e13080068a4e6c0068062b84000608002dd0a34d88012342dac00280801a4d00090c801a0801cf3009aa08036db01f4009c08050470003dc83fc081452b00055c816208000890bb280816645081c0012170730004a0b65fc002e10dd600002080232f01912c80480d0b1c0010080269b02f4e4805408032cf06099c806c080022d00ecf48030084c19f0000cc8006080062bab1b00800e0b74d6100000480222938e002f6be998401e40800469054714801e,
  0x46281c0018082a13f0000fc8020082e8cb0002fc80c6080220910f58081f079092000de080002f08f30481ac01ee2c012c399e840088020cdc001210cb0000ba080067f042a14802c40882c019802d0640166095658000208006fd8c76ac8054044fec00462cf400001e08020c500d02c80120853acd00006080080841b7b00023080220800f4d0022a4803c0966987000024803201d09001780800269025080809808df9c700007080480217c000640802a6b01e22882cc08017ff0c76a0804e01cf6c008208024d9019740803601b7bc000c0800cb301409480420803761000d988020236fc8001c61ecc0005a08014e3003b4c8020a35c0400340800943087d8c801407c1fc00580809a9d00b28c80c0082380f00006c815e080321d01a6b082a608b8e4f00004c80c077b114004608001f30800581009109001a08155c3000104800401977c0036080074f037890801e,
  0x2440c004c0807f1300033c80c60804165000af880080800061080010d07a5a9005209dd3400200849d7b00032c84a2025e90001808006791098008044080127142ca8880169acbb400140251b4003029a17c006a080096b01d61080247025e8008603bd1400280c0bdc00ae08001cf075bd0805a13b41400020802f1100e91880ae083f9730002548024101d5c0136113388000808001eb4cf85880ee08026cb0025bc80c808002931113f482e60800047051a2080423a179c00ba0899181000048810a081e0c50018ec808a080099b0d0b4081ae1180ec000205f6e0003008006c5d3e400802474d5780022b770bc00b4080326300077480a208001d3691c98800c08043a50045f0800203a4fc007608003df00e040803008002c55efce080480803e0f002130800c1d9e6800ea08001f70553448020341714000a209e500062080cfd10053bc800c082124d0001f4801c,
  0x8000f10800313050681007e28800401240436d4001e543300003210228c005a1085d802e60800175036f54803c080366d01f71c81100815b470000a480186c1f0400a2080d979000b9080220a5cfc004a02ed18002e0350c400364a3cd0000208005ad0172b4819eb2d9b00004060f48001e080021d087234805001e914001606b3a0001e01c944001222c5c0009608208e700165c816a08000df080013930bec1021008035c308012080a6032f940042080cc9b002df08314023b880018099a18000608a8bb900002c806a080006d024a08801a080103f006d248004448044004407f66c002808059ed02409c80300585fc00840800d4f02cdb48042080074505c7188014083660b0000d0811a0e6794001c080e545001d34801e08343f9000048808616ed6c005a7e2768003ad071cc00540801f010045b481144c0d4c029c,
  0x89e0c001e08007cd44a1a880227440cc000e4137f8001e080012508001eb0341cd007eda4a10002e0801ab903101480180800137080023b00d5e500060957480054136e30000c080c0b5001338804804db38000c6572d000380800493005b4080180817d110002908046080109d001b84803208019db0488e080d6081a9bf001b9c80cc38eddc0192080057738eea8808c0d68a003de0d7c24001e08005954da15880a6081325b0008ac81a608ad70006408001010127f8801e080f48b001bcc802601dec000161def74009e672c580018d288d8001c08031c7008fd0800c080943f0012d88024080042504a5b080322bb2a4004ec49b50007eb022d400060804ecd0013888022036054001208037ab00462080202be0e00088d739d0001e16685400480945b40024080010f5ece6c8020355b740070080169329dad4811608039af015a908138,
  0x8075f5001f048046080013d0216608078080c3e9004a10806678b33400f02ad68c006e084d0810000388028080368f0135a880020196fc008806d0ec002c45a7ec003616a000004c2167380044088cf930000e080c408000f1080013905e60901080457980098080108507aea8802e0808369000834802008024790008bc816e08015d705522082c82b2c300018080028d08006fd0080a100e0cccb6000520864f5100003c802c080b915000284802267ef60002a08018d900a62c803217aa480048a14a1800882c8158005c67093000941c6e780110081494b0004d88078080044f06632880480816057000d88801008000e52bfa5880a208003d7008dcc8008080474d00169c80160819841000348806c0642f0002c05c97805145ba430003c08aab0f0000a88080080035514d36880ac01b24000bc080817d00093880665d027400460826a8f00051080120801b55009b6480a4,
  0x8035ef0005bc80100423cc00b0cd67d4010e0ce27002dc031e080204080060d0055d080c4025e480008272bd8001c08008410030c080360816d170000cc80188e02b4000608000a304b768807209b4e4000e081382300026880d00802a890035e8800808007b50124b880a6080303b0073ec80420800025080081507ce49001408a315f000050803c080110b021688819c08551150000c080de080f0430019ec805a0801949002af0804a08073e50030448004b4f5ac007e6c3648001408431810001f080d60804a87042a5c82d2223ac0007c080268305c448800e01b5b4004e080006503f25080d60816e5b0002f480e0023fa40064c115d40018110ab4001a01eb4800829275dc00aa040d2000820816405000174802a03c8e80008446b18000a0698c4003e1183e8006621634c051608112f90003508028a73220000608005cf241d648014,
  0x804e37004cb88022073944008c02b33c00727be6d8012603b884021057b87c027a1b9d68004202f97c000c0800ec354a65c80065e5c000024064c68002c04e9a0006a938f4c003c080010f02a9848012d5867000244ec648006e08030710088e4805a1a070802d41c85d0000201fc7c0058099e85f0000248002629c98000a3075e4007e06bf5800080800b290cc0e8802a05c4f4009012d78c00280972d8100000c803c0800dd300ab6c801e0802e3700a4a08050080065b6a768081b417374802e2080806500c8348038612854013c08007571e01a4803e08000b34aa850800c08000c101e038801008000c70800269015e2900020800089080010d022bf5002e0800101189eb88036846bf4002408058f900a68c805a903870000c0800c0b0037c880c624d37401d05c4c7c0016080373f0571808038031f100012,
  0x801a89198f748040080dc9f003a7480360800a750027008008050d7000220800101080016f00fbdd00d202ad98002408005818b68c0805c0c15b80012d6c34c001e096d9e900002880042df060006008006ad016260808c080040f0195c8801e08017f500484480960800397a7cf60809008336230005c08198022d9000dc02d91801aa0802b2707767c84fa0800607147250802808028c10aa7c0804802469000120811519000174808007ad64001206549800160588540012080003d04363880a407f150001e08009711f15648064080046934e9fc80120800b9b03fb8880b40800515007bc080080fb4d000420802e9300183480760800ed5015e40803c12a128002637e394005a28980801bc0801145003950801ed43074000a080001d0be20080600800bb920f9408018047eb0002441d1380012080095f02625c800c099f84004e1cc6b0007e0fbc940056,
  0xbb183000760802275009804803c0801d1b007f5c807e1cf170005a1bd9a4000e456700004e080004905a2e48016190518003248d66c01a40805f350005bc80582dc51c04dc080df7300016c81eababd30007e08007bbbbe57c800c080160f2239d4802023cbb4005405c974000c080002508cec480122468f8001823b5c8001208000a708000d310e1cd000a7f1250003e371b7c007e0d36d8002a0906397000014805e06aa88003603411c001e080074b00b58080720800a3104f3d480148ddbbc001caa751c002c0aea7c006a0808c6f011df0802a0800059080008902e8550092cd9298010e0801fe1015c648628080044f04f28481020889cf30000d8800c1be01000180800d2100a0e080560812c490002d48012081714d0000d08010087a8970000308048046320003208000c501db3c805808006df189e7c802a08018772032f88084080124727c4b08002,
  0xc2bcb0007e08000670800419043fbd00180a2e64000608000c114377880a80723d800d22d897c027201c60000d60800a13038dcc812604ba080206080175d00283c80b23f02b80038b0e6a8000602bf3400182b87e40100a864d400026dbe780070080162516f3f880360801445001c1480c0087658f0001a4803e022720000608213cb000944804008006f70b547c8098080038b0b13d4808808007eb00396c8030082c797000114821e08001a5a3f13881de080036d0070ec800e08015bb00f6a080a008004cf032e208030dc0140004408055c901aac8802a51877c00181f226c001208003c7008b90808408740f50000588204c8528002da080082706e244818e245170000c080214f00435880160999cc0030401064004e08073c90143d080180807b370063c0804808075fb000330803210f21c000408001a302172c801488120400600801b7f001b5c8096,
  0x51006c009608b7295000018805c0803cdd0039708022214a7c0002080006708000b51532190018081c98d000bf8807605a6fc002608022f700910082fa080094d001f6c8042468d8800ea083ffe900004c84c62458f800300800eed03f828800c2ebb1000240883fc5000078804a0800a6778b534812608729800402622d8001e08014750050348012080043f008fe8803c084eb7d0000f08026080040f00a2ac803c08000df08003f5044bf500360800805004f0080281777b00104541e9800a008063770134288062080044528364c80640889f7700003c8008080151100d0f4806a080990d00b7a8821208059e900065c832e0800f25002628822a0800b1108635c80c031a6ec000608005bf2dda48800408cdab10000308068080783d0019408040121440000608013810031bc8054080684d000a44802a8332c8001e3d8edc0062454568015c0800dfd0cc38080362fb57c00420800be10097908018081a07d0009e08028,
  0x8023590b5ec0800c31f998001e0800d130080ac802c036f2c007606b35800485139a8000608001d305715c803202a6e8003c43f3f0007004d910015c08015832969b88192092a55300000c800254661000060803275005104800c75aa2c002a3d06b8001008013430d9d28805008011a701335880342c523000060a690bf00000c8050080e22d00014c800c080460100409c80700d068c001245c3d8001408009499d8aa0806678e1bc002e0c481801c23a838404107f3e1c000c1dd92c001e0819b2f00014080be02da14000c080539f02330480560801d4103ad8080727868cc00d042a824017a029f580180080010708002a5046069000608091990004bc8038841acc003c080035f00514c80100841e7300021c802a203d6000920801f97001744803413aa9c006e0801d1b001798800c1c8e600012080020bb9b0548034,
  0x99b41c004e080037308003d10111f901c8062f1801ae0804bb500033c80e00806ae701445c8058d1c9dc001e0809ea10002d08192707f1c00aa9faf580172084d4350000cc8044080032b00a8ac80b4d8dd6c00520800c07067860807422847800f60807fc300179c80403f9cfc002a0800e270041288018421de8001e4d6b5c00b008080d70010cc806608049370040a080580801d95146c70821001ecf000660884e150000b480b60820cdb000328800c03c1c000fa034bb4002c47d10c0006080143b03c8c880dc080e609003f3080080800095155f60801008000c108002a504b1810042080265901c56c803008036610799bc805a0800a7b0069d8809209bb34028217c1400072080292301d93c8036080285100a5d080a00800bc3006210806696747c003e08103e500024885e608004a3025cbc805008025cf002dec802e0345600006083597d0000cc803c080c9df0004a4802c085099b00002c8082,
  0x8082490009e8801c080023919380080240800e3507c068800c08009850104a08014082d2a10000c880360800373075304800a08116f30000d88008080064d004258801e0389ec001608001af0c0480803602cc6400749d044400ea0855c97000278802202604c004408002a503d75c80b8082383300068480ec5717b40054045c34013608003d1d0b03080141da9b80100037fc8006808c2ebd000068806008007f7247318805e080020b068f0480260820683000fd0849c08000e586aeb8800235e9ac00240da804003a080041b02fa18805a09eacc00420c7d40004208001675f4d448032080ad5f0016a88118034a58004e0802653003fcc803e080025f6f9550812c080004f08004c10c0969010e039cc400340815b77002d0c803208002a500e7b0804c0800af156fd78802c08001250a9720800c0804a8100ace8801008018eb03f9a8807801b5580036080606500045c804402852c0052080015d01abe0806e,
  0x8004cf004314801e08013df057e588020080e2d90006e8806408149ef000a208008082207b0004d0801e0805ad3001334808e1f7988001a281e64002a08007cd0967f080dc080023b9f796880062937240024a86a44001a0803607006a90807067e150001e081b4e700036c801a08c137b000020809608024d9008f3c805208002a11882b083180564600156aef1440024080546b0168b480080801ac90c93348100080027700ed0c80320802011003118802816ebe8002408004cda90560806808006410498d0800a0800fa716cfbc8014080273702d07c800a1727400068da3cf0000c119ba8002a080049d0113d481ea09023cd000030816e0819639000774804a0808cf301024080060804a23016f7c8042080061701b110801e0801f91020b94808a0805003001a20802416bbf8007c0800449b870a085426a63fc0066080e3690007d0801808043bd0007a0802808006ad002730802c084a2ff000058802e11c25c0032,
  0x80048b01dc9c810808007cf011384800a7824600032080274d014d64808a08143450008988012081309f00316480a65b01b8006202266c000a080321d090de0806c04387800d45649a0004e091b87300001480660802f09003b7881360a6ac403f008006ad34be9481c201b468002608011d7010e748010affa4c001e08019cf07c5c08074248e480022082bbe500008480561582b8000c096d5f3000010804217ad0c006608027a700e600801e05d0340004080078b134f7c801e0805dad022080804208001c9080055d0132cd0050080169f11c90c800408ea2fb00005480060801475094db8800808014710017d8803c9ff2c0007e12b05c007e4d1ef800183e090802d00ec2a8000a08005990034a48036310818001e0800119092814806e080059f002e6080b403f98800a6080c8a10011f4803c4bb6ac025e39082803200805f090002f8806c0800355375ee0805e,
  0x8020b1085df480080323bc00a608001cf01dac0811627985c00dc02670c000c0800a8b173ab480120816e0700222080384d65f0002a08000b508005bf03aafd002219e1380018080019903ded8801a0d5e7400181d89c4004c3e7fe401080800ac1054834800601b63000780842bc50002a0801e080006108002a50292bd02a21cbf20039a382fd4002a891d380020023698001c080142f003120800808007b501b350800a0800409509c7c806808bc3400120801b730048e88046081d2cf00132c80500904e401b00804193001b74818602309000e48883e80082094e30900000c801a080010d013f7080100801597001350802425e6a8000c080636d01995080300800e3b020df080482af3c00084080283101603881a408b71000ba0801a890087b480da0844687000098826207a6c40048078b7c0030080067f109d94802c080015b153af4808808000e358d9348014,
  0xa3c98c001e08003a12a1938804a0c4e4c001c3a302c0054080055d00bbec815048da64015e0922480090088cd730000f881484e418804f27c2e1c0038078224001e080d6a50037888036389dc4000c0251fc00820f00f000080800065078f808022080cee3002cdc80140816769000a5480060803b1b02cca8807e0dcbc4001e0e5730004608002b35ae1fc800e2ad6d8002a08001c166416c805a081ad130019a080300709c0002233ac44003e080ca37000800807859a53000e267e8640044080862100706480722232e000d0a925400030159420001e2a5eec00500238dc003415de0c002021015400100b74ec002c080018d010e1c80460cdab8016a0802975000f1c83420b560000cc080160f01bcc8800a581eec007e080020b0baa98809808009776fc548801608018c700f54c8030,
  0x84517900012c800c076914002a08b4083000030801a09a40c003413d30400320800377005f90827608002695268c48228081d86f000634819808003e501544c802e644658000c053430005a048abc007808000f1012c3c800c0800ceb020a548006088dee70000d8807a0257ec005e0b0b6800ea01cf14001a01f510000a1e3c24000675ae90003e080774b001dfc82400805215001714804608227fb000c7880026e26340036080002f080028d25df39000a019cd40012080010701c6208038080044f01109080224bab0c003c09255c00c608006491ee538806e080b43d001bbc80220800fef0036a8804208005fb014244803c056c34022a0803b23001348831e02f73402500803929000594809202c7b800223fb87400240cc81c003211d20800046e01c00038034030000a08005d5005064800c02fe44001a08002ef199a908046,
  0x800d8d1a9d9c807a08018d10fce688054268bb0001c13dce8007e50484c0014081acc001e020d38000c08008ad002e4081560ffb8400f049af3c028808321d3000104803a9d227000060800191080021d05bc45001a080078b10789080703c0f30007401bce8002e0356f400ba1092a8001828bfa8004248b5d40266142e88023e08005ab0c7fa4801408007f70128fc804c080008308001150332650036080032901b270807e08a14b50000548012080236b00c51080780801e4d001e60801a51588400040801979245c94805a08006850023d0807ec66534002408002690405fcc08c023b0c00d8080188f00959c8034080025948263480601eeff4003e080089b0188808028b1d9b0005ad2f30c002a08097f70017b880140800d13058400800c080011b0c12b8816e0d89640066030ec00006081a0a70003f480820e62b000a20ecbbc0078,
  0xc193000f008001af08006f100ebf1001c0803f5f00c1f880aa1ed84c004c085ace5000204800608118fd000780816808016f90b8fb080146d50880078180a88001c081110b0017a0802008005fb02bca08052337f4400c6080045d76d8b0802a08010f10f303c80600800e1d3b4aec825e08006b90242a0804402e23800300800067080010f1015a9000a02cd6c003c0800dc9005eec801808032ad0272ac809e080031d007cc08058019d70009608002bd0317f4802603bdc800280806e17003af880aa5291a40016180000db85a3880b408001cf9c64e0803204b014003407484402966473d8004e0960ebf00001c801269be780022681264000e0b0b78022201ad94000408000e3057b6483a84531ec000807846c00284ee4b40084098f92b00000c80185c210400de87ead8002c498c8000244f44580028044ef80138080163902c1a880f6,
  0x802309044478800c3feb200002080850900c9ec809c08039bf00167c80160800107015888800e0802abb00f2ec8012080026b0319a8800a08048ef000a2c801e0802a2f000e58804e2f7e34002008007271b748c802a08c733d000038802e0802e930009248102349b78002408006a10086d0801408018b9020d98801e6b7d0c03ba08023dd001a088252485b0400342782bc017a53e638008c0b5be0000c44a6280010313788007a0243ac005297887000680821c6d00008080100804f7b0308a0803008006494e4b008048080001f08000290c47d10008097e20004c0932eab00001880a2080135700300c80960800409070f0880660802dc50011ac800832f384005808263ff00006c801408041f900908c809ca782ac07060803bff0021608038080d88f006e308010080565d0021f080500804d9b02ddd0802e0b052c002a080906d000d80808ccca65800060800d1f0116a48052678f180014,
  0x98490003c8932f8020c275d40015408002efbed418804e08021dd0c9fb48038080023ba098dc802203574803680800a67001558803c080230b00508080b8080004f0a2870820008005ad0a7b70808205328c003e031a900024050918000c6c0e30001e1db9c40082b4af5000844801f8001e0800fad02dbdc801a37ae180082080022d07370480140861ec00d65ccbe000304eb4c0003630fdec01440800305aa48c4831a74630800f60b19d400be0800d3d0225f0800c0800011128a1880d201b684003e08008bd10d938803a0802ccf007a94800e0801d870b94f8800608028db08abec8058080079d053244807a080de0b001bf880a802dd580298060558000c08002a101d52080180802d3b071c10801a051ca400d236447801c808011a500b888800a08002f901d6dc8044080267b06a83480f6086980023808018d9007770818c,
  0x885b8005a0801d951291ac80520810a7100015080d40246b807ec1d7a70006c0807d59000668804612618c002008d1be500001c801e01a3f0000c089c9e900003880422955a400580883ed5000054800c080220f12d3ec80120803325026328809608002773b0d84802c080007f0800089035a45004201ed40002208001b70800241069505000808000e314c8dc8048081297d00043c800608191e10000d080160803d7901b59480200e4d6c007007914c0042080004f33c48080020801c130bcaa48030806b3c005208020c50831788030080024b012b88846208000a30377dc801408016e1001264856a080064169ae28805208056f301f554800c08006a10276548050083be8d00005c801634f4700036335064002a0e1c300012224db40038080993d00774480286d887c000e08004a30043f0800601d4f4005801f50c0002080089f0a73b0803608008db645eb480361638f8003a0800067080009d06d68d005a,
  0x475bc001a08002e78120e0804e0801c8d011354802e2c9fb80038036b78010603881400020ad978035230002400060b128800080801d6900f96880be0800fd11b35348014080299b004274802a0800397067bb0805808009ef012b40801824def00020082a95f0003108006080028700a424802a0802a970ccd708016088771b0000fc801a08065fb00dbb080043fe2c80026100002fca378c801e08004b1099580806c0802f4100ac588012080029313bde4806008001910135f480400583d400e66d9648001e080fc6d0029748018080142f2514a4802a08009850059a880042be450002008001a30613f0801e0800bcf00295480300b0cec00487e33bc000406e61c003202cc7801200821035000278804e1b7b8c001c0800a1f002eec80020802327004c40801c081877500022880543b83e0006e0c0c7c00ca01c9b000240416b8002a36b01c0026,
  0x99b580018118cc80024754fb0001807afa000020803835009b2c8076080019104c23080300838b6f0000f0802c080003508000e51bb7e9003008028df015ed8801e023dec0030080033d005d5c801e081dbf30001408052303204001a080005916427881c208001f7080035b02e00d047802148c026c0bf61400fc0800d210072ac80060800b9b2004b8806c48a04000520bea64002614e0f0000a0807d4d005c64802a080d5b50049988018080b5ab0001c8808a080062f0241748050080289f006094801008072a301059c804a080092b001e7080280809ce30004808008082ab0300037080480800751d406e0802e080891100057c809c089050900009c80ea24370803a408002dd005b908048a974e000520ce8d4004a13d3a8004808002f56c0818807c08308030007e080ae080031300b13c833608000a30e09e880c608ced4000601e48000301ebbe00020096bed70000208018080157f01ea30802e,
  0x8009d94d2c208030080006d021480812008000b53af14080f2080033b09a4fc805808000d309687c81620800529276a0881a40625e000140812f01000b38855c0803b8100abc08038080224f04c450802a1da1ac00160800ad90aad308012080157f06593480442966d40030080531d000c8c80164f7fb800140801613009a10808408098290001e8809c08008bd00197080360cfa4c0012080008909d3a0803008008412261c08004080024107c728801e082f5550008c4801a9193480018080071f045a58801608097eb002124807e43f530003e0815cb90007ac806c08058550022c4800c029b4c00e4080214904c07c802839f954008cd14bec005e1a9928001e080f7ff0006e480360c6f30078e129934002e0801169001b488098020a5800281164a8003e0801f51004eec8016080320900111080305c343000380806d73006800804001ed80007e080055101428c8014080021d1b21d4800a,
  0x81348d0001048040081dff300015c802c083946700014c8036080044900cdc0800a08003d70165248030080aa83000384805c9724ac001208dcde9000050804608027c10092f480080822f9f0001ac804008002f90069e4801e08239590000a8805acf48e400060800107080016702abb9019e080035f65558480da08003d1135998802a08013930011d4802e086a30d00004880020800a1f001a2c813eb74088013608185b70009fc82540807243000fd48378158c44001e080254f0575d8801608000fb08001c90c038500060800cb30a62c080840800b8d001ea88008080060700386880161aa9fc001208289cf000258808009a4d8007e0803f8b00092c803c08007092110e4800629a3380016075b4c002416dc4c000e9bfb58017a019d0c002808052b1000a14801e08000ad0513d8801e08032d1011f948020055b1c004e175cf0000a08001b7b62e0c801e08001a3146220803c04297800624dea0c00160803215019a28800c,
  0x8317ab00004880060cfb7c000e0800ce302e840802408059e30093e880d8080062f4043688136080440b001d4c808c08001df08005b3010b1d003c80645c001c0ef9dc00060821e4d0006a880420804b07000384808a2aa9b0004a03709400ee1800005080000746e0010152080072701916c8090080008b08003a10a81fd05020800fd1013cf8801a0f3dcc008208000530800167384f01000c01c57800aa107254001214ee70002a0803a6d01ed2480308895dc003c05371400400c7944001208000e547fe208048080258d0033f0801e0802ae3013794800608275c5000078801e02664c001e0802c2f0013b0800c061c68008408008057a21708006080157d000e4c80080533bc0016080d6c3001518804807543800ec08005ad01408082c24ed2540248080191500112c83ae0800ac1ceca70802a087df5900002c801e0813373004180800a72d43400600800a7f19c05c80420800dff12e748805404b480003e,
  0x84cb8c000a080023342d0b0800c2373d8002644c38400580800f2901760482de08000f10153a0801c08005510bcd18800208068ff001a4480520802113001ec0802645b6e4000c067864028eb7dac002b61a3c640048081a45300014480360cc228009008039b30008b880420807e7900fbac800c0800e27002724802aafa41800aa080017b1c094c80127ff6700028080008b08001fd02c88100320800e5766a364800a042d38003c16e270005408001c90f6a9881a0155e78003c1b067001a8080035b048ae080141bd8b80018043f88001e0801951001dfc800c0800125013b1480287370940020068a1c00c60811a4f000208805208008e1056364801415f41c01c82b7174043e080e1c1004cc0802e02709c002029551c00160803497003fa8803c0aec0000300829acd00006080240800257046d88801e08003fd00705c800e064d00004c,
  0x80095501448480126824a000141309e8005a08003cb0448cc80be08173ed00115881d60bb72401c07bb46c019208000ef080043f0110590018080026500619880740804483004a6080d029bb0002e8080065506e2b0800208022ed01d53c808a08011e70032f8801208004630ec75c8036206878001008010e7088ab8806e08186b3000244800c9b3dbc001e080e0530041a880340801639011910801404a7e8004602954400f02047bc019a0297c800e208000530800095891e1d004471bdcc0006080013701c910802e030c3c000e1ea838004e080b795001e4c800a1de2180014080042d01226080c40d4dd800aa06c9740174572d9402ec080164f0183b4805008100c10009f4806017a20c000408070ff005b4480a208002950641b8805402dc900012031dac001404a6a4004c0800e9500c6b48048080022d5d12cc8108080463d006984807208001011518488002,
  0x8003f546ad0c80020804ea10013e8802a1ccbc4001208007d324db40801c08003b93eafa880020801d1b006364803c0801d7d000afc801c029e8c00a81d28b400ea080c7bb0007b0801a08042830013e4802808046cf0032f4801e18d290003e03758c003a0800a57001c80818008025ab000d80812e1baf3c0006123d8800b20800049080007f146dfd00ce433b9801a81b99d8000e0800949002ac4802e064890004801dc40000e08058ab00082c800a880170002c0800283246b0882e021c288001a196acc0078258d0c002808039eb01451480440800d2b0074ec848c0809da900025c806602d4a80012085970500007480120803a2b04669080220239dc001208023b1007f38805a0e826c003cb075c4001a080023b1906a8804009a1179000018801401a8a0001c080bb3d0008e8805008001df08001fd0114b90028080028100e538803608016db0028a480ae0800e872340f08036,
  0x8051f70017c480360800b7b02529080380802983000c40802e080025708006a100b9dd0048080035900a434803e0800cf143112880d201a074009a080006708000a70bdc01004a050804006a3c6b8800020803cdf0034e480042cae64001e02217000060583a4002a029610001e2ef0bc000c2fea64013407ee0c010693e988006e08079010001fc80240800b1b009704804e0800e09075ed881800817fad0005a883b808baad500001880900800f174cddd8802408058df0003908026087893100004c80240f0124002a1f5b08001c020130009008017f5019a7080060216cc000e081a33b000dd8808e08015170076bc802c055da40034080016f02835c8008227f9c00520800a970a5258815c0292e000200800abd00172080540800bfb1dd818800a080526d00078c8014460fcc028001bad404e805d1c400360c9980001008026f50122a0809e0280e40034,
  0x80052f0b44288022080357b0008c4802443e8dc001808011c530aadc80600801c3d004fbc801a08011810248388012cfa5dc00180800b9b02699c8012085340001608042970004a480247b2d9c006e1e4ed000a6058d1c0026080058f015028800a27d17c004e054b28000c0805dfd000990809808025430017e080b8080011b024b70808c39b038036a08203cf0001d48002036e000004080b047000648803e0919a350000148028152124000e02e7500208080004708000971af1010108080725501bf908002082fa7d00017c800c0a216400060801079005f68816c90b430003e0352e400040800d0f005ebc800e0803a8700187080240a9ebdd000008802e080206901c08c80b408317ed00008480e60802e070423588030c27cf8002e08004bd007a64801e0800955112080809c081e2800aa08417eb00057480b20806023021e708056083264d00079c84380e43d401e008059450045bc804c,
  0x802f8300073881b60369b400c0385b5404a43d1c34008a478650001e08006f198178c800c1bd9bc003001fbe400020802a25052df8802a20f05c005e0829cff0001f8801417d26000060807051011e6c80360cec180054080244d00b800801e08151cd00106480302ec9940036085078003c0c338000c408002f514eb78819a0ec464017e0801fbb004a28806c1c377000080e1020001e0ddf7400540800f4d33900480121714480084079ab000340807d3f00ea18801e2f1e34006e08003fd0038508024080653f006fb880040800c7300de00807e3b1dd4001418e9bc0018040d2c003c03a48c001857b4ec0022633fc0004202649c000208001eb05fac8803c049ac00040080f9fd0039c080ba68075402240a0c34033a35427002420b965b700000481360802f270013e0805c,
  0x8dbf98001e08013d9001834806a06f6a8019a092f98300001480909adf0c020408009d9001edc808a42e33800460800acf026574804208002dd005658804412fc80001608015910072e4804e025398000608001fd080027704e23500060e17e000127bf15c003e0800a6f4d63008076081c1db000774800c08082cf00678c80cc0809e4700b154800c0804c7f012444800c036bc4006e0e4358002804dfb802cc080118d001d308180028790022e080291101f5f48192080a6f7008b30801e0800fad0172e48046080002f1fa2c8800c0800101c82050801208084e3002d848060080096b24b334800608002cf3d6320c030080135700114080067eae84000e080157f1baf8880528616e4001a08004c70094c0801e01afcc00b2080009d01f3e0803c081e6e3000918806e0902d40144044b34003a028f50001e1d381400326759d0005872ac800050080be7500292080c4,
  0x80006b2ea5b480280831b0b0000548014081dc9b000b3c80220800061025c80802408038d70004f8801a080033d1d7254805a080071f041e30812a08009e30069fc800c0800af10035f4801e0800a577ff60880aa03247c015c0801e010008a481ae0803d1b002340800608006cd01dae480740802285003c34804c08004d502583c803c0800b514a9c6483e60808bf70010d08034080154100b928808a080061f00732c802c08008e1018c8c801c08003b927b67c800c0872bc5000054802a080cbdd0050b88018085a88001807d9580026080062f00ef748018035d94003cdb1b4c00820806ebd00d3208024d88cb8006c15f780001403291800180800a93002848809c088b68b000070803c3743c80036117b0c008a08017f5203a28842c08c3f17000020800a05333400f00802cad004af4800c080041b0bcfac8020080249b036194800c0f397c001c080319f00051c80420800199015d80800c05f02800121a2e9c0056,
  0x8039fb001cc8809c0802d6102ba1080a408661970000e88042056dac0040080064909f744801402f5c4004c1c151400c2080035b006460804008003df5414a080c60b2fd400200804603000cec80de2b389802ec3c0d8000320810f030007fc80101b765c0182080013d08001670488d9044a08041f30074fc80420802eeb01c4e0800c080175d0a5208801c0815e21000db080203470b0005e085059700009c8014080007f03788c8010050ab400960801517002760801e0805d0b0008ac801e08001eb609708805c2531b000640800241103818805a0805d6d0011dc8098527d34029e02830800b074f888002a03a2a4004c1c8e1c002008000c534c04c800a02e428000c9b6490008a080065b008cdc805401e72c00fe0800683002728823e91287c036808002dd02b52c805a08253610001488004080654d0042f0801408038c5000a58804006fee800120800049277c5c8044,
  0x11a660005a068b5c00080877791000034800a0800dcd019bd880420f8754005a08012c1043bf08002080268301a6e480341147ec01520801d69047540800a021f0c006c0893fa100009c80325b693000e80c1b60003e44ba54014ab5a470029403a80800128d7214001c043e0c007283c5080014682300001608001fd177ad4802403cce4001e2fda50004e044cc40020019ce4005a7baac00058080161900153080200806ae70050f080b804b4200074b8cb58000a08008bd00e7cc851e027ad8002a3847fc002a01be80000408001cd0800443022159000c328b600030143a00009c080006b02278882ae0387d4000a0e6a78000201a27c001e08050ed002528802e080e3ff0019748002110dc8001c080024b019380801e080ef95001ddc804a0447b0000c080023308003f1006f0900b8,
  0x39426c000808006ad006c04804208150610001c0800a0800b1111250c8002087f093000028805209f21c0012080026b574fe08020032020000c080bbdb007a98808808002ef0149888020080116300194880c61f4b7c000a4554480096551acc011c080370300190c802804944c00bc080ae23007f9c807e080089f08008f5001bb100b40806409005c9884f635de4c006808019790052fc80f67b3aa000820800dc761271480380779e400406a9614001838d3840006080048b00c930801a416434007608003fd1ed71080da1b0a6c001208000835d2858804c082c1c70004e08050086ff9b000080801e0801639010994807611065800300677280008080025f10415881d81548480086080247900ce9c8178080041900459c8116080944f000c50819c0800161126a388230080088302019880cc08004ff005420819808285c5000970803c08016eb008bb8802e0805f350002c480600800ed5008d3c801e,
  0x5addb800082a4718000a0e591400540c88a4000808002d700628480160800be9001bf08132d5495c007208001eb029d18838604927c03000804b07004d0c801008005cf002acc809c04d25c001a08000b3080034703e711002a080b1f500050c8006080092f001850811e0803fbf0004bc805002ba44003c0803e810008e4803608aa31700007080040803c53036be8811a081a9a7000bac80124dabd00002080029300661480a008002f97f8d8c802c097afc000a08000b517d60080b4080035b0e7b28803c050520002a0800d2d017cdc801e0800dbd017f70802a080280d0008c4803c08008f5369bf4803203b360001008008bd004d40807408093dd001c88809408007c9753090805008003d103c2f08066083514d0001e4825c2432c4045008032f30019a482760801433004680801e080821f0003cc802006352c000608162df0000c88036080af5d000754805e033570001e086f84100006c8020081a11f0002448040,
  0x804451005d84801e080247901185080120802e1f00591c805497a66400d208003050341a080f202dbb4007e0812a2d0044c084147056c800d80823b8d000de8802a0b7c4c003a08000b30800167132ea1001e080037721c12c80680e087c00360800a63022b388040086e171000048801e8edf1c001abc4b68002808004a97f5d68801802296801f201a5a401c2080010f08002f502ed11010e28035c004e1661b8000236c1e4000c07a26c002ea3d52000420326dc000e08002e70fa40080dc0836b8002c08001fd671f50801c0800107023b68801224d464000e165cb8017801d92803da081e8d500011c800602b3180036080c9bf0013e48078080fa510029fc801eb5fb500024087028009a03369c006c01d37c004e0800fef059c4080147a451800a808107ef0057e8802a080287500265c80e80800df3044db4804e080015d00a2a88078,
  0x80030500ed70808e0800d13008a0c800c0800bc31a3b448042b32b7800541d40f0001489b648007e080556300c08c805a03eb5802ac080ce8f0009e0801208003e5003e6c807601c3b0001e02d624001e0800755a93368801822dd180002080e4190001dc8036080580d00fcc880100a41a800421201ec003c0802b5500468c80360800ae5072d508024082bcb7000ac8806805d78800060802359000d3480948b5b4c00380c041c04e00839cb300040c803402645402f66741e00010080019104a7c0800c3a8d38006e0856f4b0000dc8030d242bc000c080d369002e7c8076c984d8005a0862c2f0001448036080067f00c9a8801e0808159003a44800802cb3c00400800f07008a2480e646ba30004e303014008208003f5134eb0800c8be6780026885cc4002808144ad00203480f05a66b4008008004091302a4810e08058c7000aa0800a,
  0x28da40244086266900009c801e0802ccb003dc8800e0800fa1012ca4811861a844038a08008c300ce28802a080279d044e448002080020908007cf00a901001e07ca6c00420400c00024080569b02e918804c080099bda84a082c403e6580068ca6e28005208053ff00525c80a808002831de77c801a085a13d0002208048080062fc667908036305cd4001e6b20e8001e08bad67000034801e08231530000b080d81be6800054040dd8000608086e901124c80160800dc903c2a080265fb0f4004e02dd7800280800fd1002c5880540800067055ec0800c08480430001c88032a1f54c00300801d87160474804608014b701576880f808678430000c885c208002b30056dc800808024c5018134801e019808007819c9a8001c080020906d830802c0806a37000bc880040747f00090768f30003212e03c020832369400740803d2100142c803402ca2400621df488003c,
  0x5a7414010c08010f103465c8020b2954c00305d4e0400780818a7b00193c803008028bd002e6c802a08038a701a360803c081c00300011880760809f230015e4800e09124e9000020800a2f15f40026322e4000304368a00054082a4800280800359005cb880243d8ea0000209f9c2700001480a07eb79c00840da544002608014d50011f880762cb56c00200f3a0c010833d0e400b204dfe8015e02530c00120806e3b00e6c880040813b6d000180801e080ba17003cfc806e0805245002a6881c606006c00ce67ce40018ccf03c80334080021d146040805a08003df021ffc8018088059f000024803c0758f4000e08008215759a8808236b9f4000e080007108006fb03acd900283094c8001201c5fc0018022dac0056080771b011288801865c43800ae01ea7c0072034cb8002a0811ccb000964801e41013800ae,
  0x8006d3007e688054d26170000a05919c006e080863f000380801e0801d7d1acd6480900801db300ce6c80d80808c390008cc804019c53c00360800827019368802a04335c001e080019908e9f8808c0800f0b0648e080be11958c01ca51f8f0000a0806f9d00177c807808003050b6b4480380edc2c002a080204704e688808e087772900006c80442bb7cc00481d2364006c11524c00580809c6700023480540802a4f0477e480200aabac006a01c4d000a8080005908000ad047341001808068690007b080121bd884006e0806a8d0003708012081375100010c818c0800a310140bc80a6080ad65000438829c08057050008508004150fa800140800071080010f106221000a0a659c00240813a2d0006e4809001f2cc015c225a7400e40801c3306f8f480ce3bea78000a039aa4022ecf9c1800f8080e629001108804e037174000c1c046c001c09494ef00000c80e0,
  0x803fad0050648018080064191e21c800e03240800180f20d80030bb4c980004080b4bf000de0800e0801c45000fac800c08041b7000fdc8022080326f035988802608079910004f4800a17d0d8000c080090700699080a4019d7800340800647034440800c0800061080023b0628f90002081573d000d64801c023bbc0066080012566dc2081f4080062f00312882923ac83c0098080010709515c801c83853c001202d348005a080ca4b000294800801e8bc001824db74000620d238000408015050c570080260807b55001d9c800a14b0e00050080247f000a0080820775740008080457f000e44806608000b509736081360bc19c0134060a6c01da0f55e800762a428400360465c000180800c0b01ad30802a45a1640030080366b0665dc802a086c60d000078806608006d9019eb4806208025e100075880c042656800280800bdd0022f883b616e9940012,
  0x8071ad00130c8022080da7d0006c080380804d29000490805805c52000480800b11040a708018080052f002ca08002a1b634008227bc5800e01e2bb800c408019450078f080840800281ae79f8808c0801ee3001190803a0542f4003c08000df0218f4885a072df000220d8c2400140802d3b002e2480600801ae3012e8c8018080166d0481c480300800eed0015a4802a080059f0043408016287cf40008080128f011f54802808150a300141c802a087e4d90000608036424dc4004236f5d000380800419014f00800c0a01781000008800a057ffc000c080044300914480621bca580094372b700008080002f26e040802ec46944008608014b1001dc8806602989c00040801c0900c4748054cf927c00664595700126269bec02249a546c004e080028300cb2080780800125017a70803a024984008608008bf318d9081b4080438d0388c8829615557c01cc,
  0x390fc00660800a990056a0803c945168000608001a3080026b047b450008083d62d00025480c40801877006eac800e085718000a08dc54001e0e0c58002003fe08000c080029304bac0801c5f0c58001e084f6c00962b9260001208013d913a4e4805a08004e108f7d8802408004b100ee8080068873040044080064d002df480160801d410d1c4080081eeb90007e0e5ad4001008001cf08004c702259d05d20800e170216b083ea13ab84000a096849f000018804e0808dad00021c800c87d37400200d86dc005a0804e2b00166080040807ef1006138801a01cd7400426c0160000a08004d50d3eb48066080009d028a40805c0814f15000ad880400bc92800380752a8001e08f4d4000408012af000e64803e08485b10004888004080006108000b545747100300802141000f30800807292000520800c618ece2480200802d43057e0c8004080300d008574800c08003730203dc802c,
  0x3b4000009c027c480032022bc4007c28dfc4005a0809133000318803204e614006608018d9001ca88004080b5af006d80803808013df1650b0804c8d5838000208001cf0c260c801008002e70345b48020080010f01f66c800a0801bd1041a00802a080059f00cc6c803831fb7400d80809ebd00e6a48148083fff50004a481ec2c7114038c0a06fc000609da0000b40806a6700300880c408001eb687c908116080b9b7003b2c80762620c800145f40b0001e2f0abc00708d48e400025a64d000360802077029564803c08001a300925c8070286af4000c09d3b5500000c800c08006bb00323480141a35840078d1e8ec009c0800427030afc8034161eec002008077b900058480180803c010202fc8052035430006cb37dc803560800d2d055ffc84bc0a537c00428ba8d0001808000c51847c080121b2abc00707295f400a8,
  0x81415b000cf480280800e752d9474800c077dfc00060334c8000e0800805149f5c803608015bb1b208080400800a49085b00803c08004a3012948800c08012fd00fbd08032103afc000402c244001808006ad00222c852a0800773007e8082880800167080038f00cdd1003a08433c001e080051100564080300800985019f2080240805c7d0005588012080013302ef5c801e0bbb18002a04deec0024080001f32d8f4806c0876bf700006c80380ca4240060080235300445c8004030b1c00601af52c002a06271800205a6e38000a08038b70181a48038424e4c005e0800ac1a38bb880060803ae1000b048026076820002a0800eb1029414803c080033b59b33480300800db700c58c80220802c350221d0811401a5980104581f80028c0f0f780428080fca7000188803634dffc0028784374001808006d3004b0c800c06d4f4001808130270023c480680801aab007414800a,
  0xd72f80050080115f41b748801c058da0001a08ec7c0010080033d6e86ec801808fcc40050081173700014c801e0b30c00006080260b01dd44803405730c00c80801d750058f48246172cf001c008031f7004d708020082179f000110807c083317300022882762122d4000e080006d080016f2402b100120fa4ec00dc91eccc02480bfe040006020918002208000e501152c803001fa94000c0804bf7020f4c8074080173301221480640202ec008408045550161c4801e08128cb002fe8801408000e5080010703482100120800aed04ee44809a08089f5002dd8802c05a8f0001e07d3a40022083354700009080de6cf60c00f808291d900028480420fb240002a08001af0266748106083561b00006082d808001e7b35ab081744321a8005a0862ea50001e481c80973c2700001c806008008290864c4805816269c0024ab63540018102c54002a03ee980026,
  0x80004f0331c8c02403ad40000201b2cc0094be24a4003c08001cf00bb4480c6973770009213e48400360800abd3bba8080100800da37e2ee0806003dc20016a080013d061aa481e00835f050000d483361f17e0015008001a5038e0080660800bc3002ad48006080023b167398802e080039700b37c80721eb088002a08001cd5d54e4801e06079800081f1a9800220804fdb005bd4801e3dc0080024080007f0bda80816a08004c700521c80900800713006ebc811421b4d400460802593001248800c0802ea501e54080120f3bc4002a08000890f0cd88006080854b00ed0c80325bed58008e080008b08000ad05d625017c01fedc00a27e6680004c080149f00af6880ae05c42400060800a9f005b8080541574880062084509500017c837c01dfac001a30fff80070080119b009fd880020ece7c030408003557b6ec48012d175e8002a2aa17c0006,
  0x4c76d400360800e4b0cfda8800408003fb0287a080442f4d880058949428002a041e74005408599ab0001bc804e080660102385080380800f67000ee080f40822b2b000108810a0804f8103383c813208000d324e38082680801949000a5080500d2af001c6080042503a98c801208227ff000a208008080032908004cf010e5100fa084ca8300012c8072102018003236c66400d00806e3b015e4c80140800449017c5480601ea0c4002805549400480806791000834808c0800a97008fd4803c849694007008016c300888c80628c82c800a0081723900052880120afb0c0066080079d63c5b88008b35898006002e6b8016601acf4011628a780023a02803c01ce143990002a462f7c0006080033d08539080ee0800a7f02927480b408001c10166ec80cc080037301d0ac80b00964fc002a08011fb0b2e8080280e9430000c085dee10000a88030080745d0002588018,
  0x8028f7001948806a01ed74000e49d4f8001c080055773c8008008029890000a0800623002e5c800e34c3c0004e4a16040160083064d0002648102080a23100d3e082c00818e6300052082c405dde8006a08005651968b480781f44b401741be2d400620fb138000c030c5000180803821006f208060080289f000fa0810e080158302e4b4809a451bf0001e080031d0c0e94800801cba4005208097b700b2e0802c4d6eb800100801c8d0d6cc880300800c836be9388042080247d00081c809c0af0ec018e085616b0002b0811403ccb800be0800bc3001d34808c43cdec006618000132338b8800c2394b000f60c2e7d700000484600801127058a04800608018670af638807e08002411e6b94806608010c906d890804e0800a57001554802a080059908d42080380318500006184a440118080913d000d14802608001c10105288016650604001208002770143888002,
  0x8014710048fc80240ac104008c157c6c003a1a1a3800bc08019330027b080d08ce1d007f8080f2650001808054033858000c080050312984080300719a0005c2637b8001e080034701055c803c08089c30002cc8030354dfc00120801a2f00145080360811e9100014c80060819c81000488800a080041b00918c800803ba14002e08000e303c108802608029a7010d2c80760805db90201c080260c9c14004806fe8c003608004bd0108f880360819d8f001f9c800c08026290007e48012454870002410ed18002e0c8424006207b5c8007c0800d2b08c9d080080447a0005808025970768f08086080ac3900892480a088218c029c7afbac03600504ac003c0843abf000314805e080857b000588801a0804a6b0198bc80900bb27b90000048022080055d0073e08074497318001008021c709ff788012ba267c005a039b400084022cf80008,
  0xd575c006c08000132c336482940801ad713347c8168881904002cbefc0c005808004cd01241481e208032a7002b588130080164f026da8800c080281b001590811008046810013f08006080011500e3cc809c3aa15c007e5c0d50001c084c32b000048801803e38800140806fcd00404080fc04c7f8000a086788f00006c804e080312700193880080841dc10002a8803a0603fc005008008cb0e759c80ac68dc9c002011921c000616e65000101e07b00026080c45500605c820a0800d870056f0800a0b2cec05ae4a4aa000040b7f7800483182e8005a082f13100027c8038080085307e0a4800ad0e990003e0800ac10e902c80067a0e5800284374d8001a0ae334002e084a7c500007880aa0961cc014282f4d00006080a0210036fc802a03d3b00032080027700e09c80160b83e0001e08002ef02eadc801e0564d80006,
  0x5c5c400464c2888002a080018d2beb34801e080146b15fa6880123a158c000c08121b7000474802a0eb9980024080055126bc50806608004fd218a548194098bddf00001c800407002c003601e858001e1cbad4006e091bb000460800f1701c194806c0800469021714817c03721c032a080689900dfc080466e3d540054038a2400140803c65001c648060081ec310007e4803a01f71000ea0324e40080072efc003608011f5009a708004080383506a63880420802cad05d20480300632640020080747b000a0c80760801dc50e497880780800aed01c2488026043c4c0016081418300165080ba05cf4c0018081c343000ccc806e692270001676c644001208008bdbac4e0801e3116640008a7964400a2c74170002e7f485c00d20805b3d000330808c07950800341781d0000c0801cb700349880320815a990002748028,
  0x80071f0185ec806408002332b488c80023463d8000c0800c2f003230801e08003b9080d34800aab4800004a080043f766d0c805208000bf03cd9880f008025cd045b28801408035b700334082760a16bc030a08d3c002a20800cf7005404804c1ccbb40024080008315b67c80320801c090016188088083aa9f00007880021bdcfc001c0b3de4000c16dd9c00120ccab000e61f5004001603e0e8003c080011501bfc080b008e27dd00002080c40801615004818800808149f30001d8802401dc00001e1f286c003c0535c4007c518cc400240455f4007407e67c001e0df1080756080024b4069ac8012074e280012080069d0bba74800a08007eda8cea080189cce10002663086c00340dfdc4005a5d65b80026080033b058f84802ac8bf280028081a5ed001638803008000e508001b703b359015e08067df000974802a0801a230093688042,
  0x8001b1038d0c801a0803e2300b9908024080195b004f288060080af09006608801ca65ed0008c01e2980100080076101645880f8019918004809dac8003a08000a7038c9480440801e710065cc80780800049148ebc80660801fbb039400802e6ab804003c356064001813cd34000608001cd009270809824fa4000a0080006d0f8e8083323b0054032a13736800369f2a1c001605e230008c087ffe100005880460819907001a34801208001eb173b38803c0800e5d54b670803c08001f300dc3880480457c800300516180020142e98002e0800fa702144480140800101080013902e9b500ac08006f7002b14806c59c52c0044b28b8402643ab754029e0809505002d78802a08004e1035d0c808408017b3000dbc801e64263000143952280022080b8850001448038787a5c0184080064901806c80080e0524003a0806703000a088144268f800026,
  0x14a2b000be08003df1376dc8048080743f0021cc805008007553058e4800a03bd90000637db74000e0802a01069b3880220800b1b04236c811a08006074632f080b408001df0b074881340800ceb739480808e1fae140008019f8400600804c1503395c8064080019101173c80c8080940101021c80ae09506e3000020805a05d58c05e208018a70024288004080637f011e20803c0801835001b18802c0801fa50f823080300801b2f0d4030802209d081300000c80500803f3b008864800a082970500058880124de1340026080374f023078801c081544f0002708038038e60004c084ecc500007880d408042970252e081cc08c2ac7000048806c0800463a7391080b43033d80020080015d071ca880460800de710983c80200ae3ec00220e2ae8002008003012526288012080707900043480340800b0323b3ec84e08484e4016208003d7003e288008080993d008f48800c02b540001236068c00a8080017f01d3d48004,
  0x8b840f0000a880140800581015eb0800a080139303eb44805c06adec0064080092f003e94802a1cebb80044084940001810db9000240a76980022068034000808024f5002c84808408009eb2db8dc805410f91c0106b82d3800f8080476f001028800409aa4000c8046010030008003372ac830800a0594fc0026080486b00059080402f30700024080b69b0060a880fe0800b9b00672481ec08001af01fc048012080224b00a93080dc08b197100004880620800047080025f32b66d001608002e70af90880060800139279c9c80360829233000bd0807a088318b000044801002169c004a21a3780064375d80007e9cc3cc001808003fd00efdc8036080092300bfe88038081c62d0009c880640800dff0198308242053a1c0442027f480038487598007e124dec001e534200004008006a3110e80800e08001df00f2a48010bb1ea4003c08008698f376c800e,
  0x1fddd000360d3c24002476c60400462d2df0000c08002d708007d30051d9005606583c000608001b1024aa0801008002bd4077c0801e11385c0020721724004608079f30007c8806c0809a8b000d2081a6080bd5f002c4481de08004810162d880142880700658727f800032080121d096fac801004b56400140802c9300051480220800d2d0021908062030e9c00160f47a0002c0ff44800060809355002b54806c0806d5d00023c800a03d890001a11eae4000624421000880800137103b0080020d955c0006062b700046023964001a080430f0152b08036046ef400040807dad0184a4803208004090668d8800c080006b1ab4c0809408e60800ce082688700007c80cc0baa675000004826a2ce7f00076080078b3e331c803801e5cc01ae0805c51003d0880060803bd10196a480d20800c899835c8808c08090c1007210839a08001bb0c978c8042,
  0x864360000223cbfc00040801fe1001a4c809608007556f8b688042080060d0061bc804874e05c00300803f0b03e6ac802aa4f520007808016d300e37080240838f800420a3e95d00000c80b4080024b093a2c806e197a2000120a117c002e0d4d6000360800047077ff480de5e66c801280e1d48002203e16c00120800eef0718808006aaa54c0024086ca270000fc8054080051101b6b4804808001671a8704809071d00c004a08ccc000249b6ee80018117e78009a47604c004208012d1029b50804a0ec9cc00c008047dd001a0c802208000170800283535999058408041090066d081cc48ae18005a080017500dc1480aa13dd50001602b74c00d208002230708c0805003b320001608290650001d4801a890bc0000c08113ab000818802a0800557057ee480060803c9702622880040d08c0002408043e700043880f8847ac8000c,
  0x8045af0053e0809a08015b52026ec80e407b354002c08c3deb000044801e080074f0129108178080250100a6e0801208a84c007a892da80070851b08006e027044004c4e0294007a080b50d008d40803c9862780070080142f000df8805c082cf35000a9080f40800083208f68815e0e3c5401440520f401fe0b3258005a51deec003434c80c0090033bc400180569940066062fd0001808002dd076560816a06679c00160800db70016e080b00801381004040800c0801307008ea88004032b20005605772400040801d1b00504c805a6e01d8005631e9bc000408051a1000b1c8024215fac003008551470001ec80180803cdd0006e4804464666c03660800ec31b05f882dc08d27e500002080fc080a3550059f8808a08016f7038894800a080035f00af80800c0815f6b000b58802617b10c001c0800137265c14802a080006108001eb19413100d8,
  0x808f3f0001a480360800b8d28c740801299df5c003817043400720f51c80034b5b5a0001245a2e4005a0581e8005a0808e750011048020080955d0012148054080be5b00046c81300808c0b00027c82a808000a308002830235fd0094080011b02e11c800c0800be1005e1480260800aa9555550805a08005570f5474801e08002ef08e1c08016080067f03b004802a029ac00012083e1e50003248038080658f00b6a48052080036d01015880900ceb380042052fbc02c0087d44d00002c802e020aa800540451e0006208003cb008eac804e080003d09d580800c403088005208014b102c3c480380803a270003d4805ab51da0002277a75c001464fd8c004008005d50ca8cc811a080002f4ef48080de08182ed00048c801408885c00060801e2502ecf080c0080359907f6708016073b9c005009e824007672de18036e0c4ae4011817bb0c00a203f7c80134,
  0x14d5e00006156d84016e0801f390353688022080e98f00234c8032abb1d000a608015cd00c5948014038504016808020ff02ec8481200802159000b0c803405616c00a2210d20019208005c9019734835a08058d5002ef880d41b3620001c08005bf0a1b6880300317b8003008027d1008808800208054b3002404802a244450004c0803cdf02380880e608095f9007ebc8042080325d021128800a14081400aa01e7400010b6c6a0003e0806a87003a9c82383856bc016a08010910132208070080ea1100678080142a318800240800af3003610802a0800a9f00248c804c0800b1100291c805608011c501bab8839608016eb17ec048012080060d308068801c08201790012908024082bf2100055880126703d4003c2e54a400300817f09001b6c803c0834f2d00012c80c01f3fbc016a0800b475eada080901cde4000c40cd1e800fe080026902017c824608001990322308082,
  0x8018ad0053a08024080c92f006dc8802c080009d0313408004093a749000018803008122f9000708858408008e100635080cab6c2440026080d3b1000df0802e0e59a4001a0e1ee000300808cb100e800803a11de4c0276080166f138c60800e14353c007634dbc8007ad1b70c001c170cac005a0808df70080b8802608108f50005b4801e3ebcf0000c082a0d30007e8808a0b8bdc003a08007e1009d50806e080100f0a4e04802e080159719c90882b86d16b8009ecdd64400420b4a58003a08021a1001e24806e080788300cb38806c5e8d000126875c0c0252080028711e0d080100801079009f308140100004790a6d0813e341fb4001c03c834008482ceb4000c08004a900447c8036b047b0003c0813c0f00178880140804e850007f0823e08025e101a3dc813e0800199074748805c080058100dba08010080127d002ac080240802089001cf880120800971006954801a,
  0x8005d102f7ec809a091d4004160800c07014924800a08006830ccd80809e0344b4007e0809a130031e88042163b2c001208146f50002e0800a0801e6d0a98fc801a256d78004c08236ed0003c08068080013308002bd06a85100100800dc72be9908030075e70000c09d788001e081068d003084800c0809b9f0001ec808a08025cf0a5ff080c20802d3b00a544801208018b90038d880a61d8a0400c208009eb921cb881a201e99c00720e9370005608002932f22f482340800eed0856948292080119b003f18826c4d17c000a0080021d035100802015e6c0001c0923b800b4247860001a0815b7700160480a284fe1800160801b8300093c800cdb66fc001a08000c708000f11307910028021660005a7f4e8c0044088ab8f00007c8064194fac00c00b3f4c00440bffa6700000480100236ac0006080098f020c888086602bfc0054080665b005bfc80063a53e80004,
  0x9eaf610000088040410aa8005001f7a80024035ef0008e087d98100003c802c2f4dac005a081d41f000178808a06038c00102397e4003c08003e502ce74800208afe80016098645d00000c801409eeb40012087ce130000a0807808031d50014508046083ed110000b4802a05a9f0005008147e3000430802e1cb51c00426685b000ec086a85900002883e8080006707a3288318080059f003af8800c080121d00162080ec0c5a0800647b87c00020327c8000c00804789022d0080365644ac000c08005b3aed54480544102b4005a08cb591000020808ada76bc003409e0f4001e08000c1080015b0287b9002c0800b8d0ffb308018080055177d320800c20987800220820063000084801802c42400080802d43012fac80220800029330c00803008018370361e080aa03e02c006a023ce800aa08001e708003b900f0950036080ca07001bc881725e8dec0170,
  0x80006b64964480420cba18001e080b24900162c8032ab84b8016c08001671359008060080754d004bc0810403cf38003a342084013408005950c2ca4801e08001bb009e20801c086eb970001388002082264300139c801c0a97e7d00000c8006082560008001d860001c08018d70038b8808a080160900435c805ada3a60000e0800a49004d848024080011b02f79482bc03c23401141bf87c009608004b10075f080181c83c0020001f7c000c00856e4900004080dc034b7800c6080098501ac3480b601c85000ee06b27400e6096a49700002880044717e00006068c04003c08043ed030ffc800e4669c00036028dcc0006080015d00c028801c02ab10000808122b300050080540829e09000098802208007cf06b8a4802c1778ec02da080370302143882580808119002b0883260c5fb3f000004802401e07c0004094dc4000c0af9740026,
  0x8020ff0008dc802a080398b0028b0801208004cf0228fc805a080279d005598814a08000a702748c80840800a130bdc84805a083b94b0000d882ac1800007ab14d0800c0816c3700025880021326f400840805d550002fc802e080554f0022b0800808003a9005f2080420800aed00349c802e0800029059100815615c9fc00aa08008db044f0080f6077e64024a08002ab008280806c160488003e7fff84001c080035b005754807e214a2800328eee6c001e09bd28001808003df003ba8806a0800e0902baf4804a0805aa1009d408030088ea0002a0997c4000a08006df01342880b601a5b4001208019970080788024080139f001ca080240800af3040bb8808a080011b08001b704bfc5001ebe5bd8000c05ba50003c08865e100008880066298dc001c9255e40032080ed8b002a10800c01e3e800720ff254019e04e848019c080079d23da2081ca01d78c00181a290c0010,
  0x64d6e800ba9e7b9401bc080012502408481a40cea840014080236300280480060800eef0138a0801c145e18006208001f302dab480cc03f014004e0b01100058080024b155b8080480806e17003d508020080ad650020f080460803c8500363c801208016970d9e0080260800cf10016e4803c0737e40028081320b00030c811008050b700121c8240080042713cad480baa5e278009c0b2520020a08002f90273ac8274080069d0c1494800c0803929000bac80060adb80009c080030135e0388012a41b9400089208c400520801499019c50806c0800a7500c918802a0234cc0006080035b07ef4880960800d554b6a8c8014080a76f000824802e0361380026080071303f78480420662f800343dd0100012080044905d72c80ba08015430114a88038043148023e7f323c0006080001f08002090b34c1405c380f9800784fca3800600800eed002bd8815617e0e40034,
  0x7bbbc03c00815d1b00115480300800be9012cd480640857ae10000fc803801e4dc002a08000e56e45b080280d0f20001e080008b2cfed4801803189c00300c5d2400240800059114264804208001e70078a880080800c31010d48802a08096e5009e44802e080130d01051880180802429116c88805642c55c00360800a85093e00800401b228017435acf0000c0844d470000d880fc0803f6500090080bc0805227010d9880b40800e5700f5e081e60801183000d6c818a080943f001ec081281ad0d0002e0981e400800803edb0003f4810e083af150000e881d86857e800180800f0d47bb188036080044f981114803e080094900679080060d3fcc00e4080092f8731fc801608134510004b080080558e000400823b4900042080ba0802e07008454802020b03400460800065094f2080180811cc5001a70808053ba30011eb24574032c101a940072dbb6980082080042500417c8036,
  0x8006cd288f54818c0802be7002c4c8018a2147c009e073a3000ca0806943000dbc8038080230301e80c831e084f0d90000d0813c08001190545e880142e691000048e5348001408002ab01264080040800a4901f4e8804e0801da7076a348020080143b0019e4806452086c004410d614014a080386f008d6880b8bef2180392198c2c005e08000ad285a088030080f3d10034f8803608501c100011480300801c8d001ca4800208be880058030a68003801aa0800826052a40074081e1370000ac8280080179b000cb4819403ebcc0010081e29b000da4800829419400660b5fa80006080826100760c801c08002dd0164c48002080293f0075808072080160907daa4800408261cd00009c802a08005a70ba540807a1bb0ec000a149598005a081381d00171c80200805999001994808208033ad000e4080da08036e9019dcc804e08002e30056908090cd07f0010c0800989003e88812e,
  0x8000b3080015b1bd5e5000608006c5011370802413f78800140834255000080802e07209c00a4038b4c004e08002a508002cf007541001072e220008c918f38000a6e4cb40048530cdc001402948c03f60ed130001004899000180800083077a00809e1f1674001008001a505e0d48018082f76d000084801a080491f00a040800a07cd3400060800c9d0037e0804e1c3f140066080015b019b4880d80801933148368805c094d4c9000010814208022db0022d4806208020c50068788246022c6c015c086a1050000f480f6080289700a77880780812f490001e88018082153f0001888010080fcb500532880600803ba5001ed880542a6270001889f700002a2295540090080b23f0002f4800c080096b00c0e480fe08003f11e621880b41d1c50004004a43000780da0a00038083421d000770800a9b649c001208262610000a880ce1aa53c00780ab3ac004c,
  0x800805003ba4803a08002a1972840800e0306940054022e04005420684c002e7a1c480002bbebe40030667774003408003292433e480fc08025bd0047dc80d48c332403b208001c9018c18800808324a900014880a001c1e800c802a118013808054910284d88048080024b037138800c080219700fe90803608054530004dc8010c5a65400081b00a400100803d0d022644807e870948013e0b1b1c017002cac4000c08006d31caa2c803a080015d080017f0f7531001e1e82140020048af4000a08001e70171008042a4e17c004a081da19001a98803432a18000d20806719004e3c808004934c004c4e7a7c00503c7d5c00460496c8007413837000b48c36a804c00800239028b1880660993bc100000c800808128dd00166c822601e1e0004e0836ee100006c801a807850004e080076d0036bc8024080022d28a90c80b8,
  0x80c15b0019ec80e6080a757006aa080400804b59034560801a0800c6d4544d48072080b17f00018880d28b5b2c02be19e5f8002e6ba0e4035026e87400043d3d04004e08089d1004998800c08007092bd7908006033c9c0020bbc3e4005208280010000c0822408011830134988016080402100dcd4800c0835d8f00006c801acdf000001809f3aad000010811208000c563a80c801e080aac5000330802a0807db70015cc800e0801ab9000d00801008002a507d0a0802c01bbc8001c08004cf004110809e0fd73c00820800fa70719d081b00908100062309cec00540e58ac0012487120003c0800833001c5880300800595018628810c08009550760b08156080f18d0010a480440d0514004602b7100086035c54020e0800449004728819408bd049000020808a0802b6d000f648142080a6e7004068801208004cd6e823c8026080aefd006c8880280814665000888802c32fd10001e,
  0x1226ec01420290b80020080658d004aa88012080649f001ff480160800dd5636d6880480a6218005a068b44000608000e304819880020801529037054804c08009a9152d0c809004c17c0038513d340046080246b04d88080480801ab101d970800870cca0004c08037450004088018bc9658001e082a0b500042c8036080010d08001f70124b1002a08004fd5e23cc80440815d8500010c80f004cc6400fa080057707e9c082cc0360b8008415df6001d408043b500254882da0800337099d4480064f74a8003001ad18001e08002e773935c80265b9910000a0913a5300003c80180846cc007814061c0014918c4c000a08002b30074a080c6267174000c080341b07275c801a08010f10012e88040911e0800561e9c7c000c027cec0028080655f00758480206cbcfc000a080004f08001330cab61009e03865400ac0801dc5005ebc80264e52c0006a,
  0xb337c00440807ded00d35480400800655003f9c80d2a8de18004a047a14003408032ed02dec48098083937900004c805247e158004e080071f0996fc802a8992080092080546d00a92481ea0802c93005cd08306080021d1198a48402a698c000320630ec0064080f8c9005d0c8050080010f08003b30388250018081b623000094803a3ea810001a15b0fc00060802a89000530807238feac0006320c20001c0803a87000858803208037a9000c4c800a0b4270000808006110092e08084038a5800340800c5b002e50802c784b6800840d3bd000d6080044f0085748008080164f1cc01c8010080ea85000174805c340fe4003a0f7b78014c08017b3063fb0837873628001241055b80086084e1c1000034819e07f8d00006115d0c002ec1879800540806a8d0002a080503c4e40001c02f3e80012080310900155480c60807d8f001a58815e,
  0x8027c10ad5788012080041903f3a4803423ae1c00480800293008bd4800e65fa7000b4080671f0039c885e60803bcb000444803e04ed4000ac0800083066c18801e1b38f4009e080025f5fe330802808000a302ec20808403fa08006607f1dc003802312c003a900198012c05d0f0003646557c002a02ff1000122b863c001a0801d410012b880342a03f0001e0802c2f0344f4809806ca4c001e08ae1df000088801c01b3f0002c0802c9f001178801001d8080008080063d0317a880fc2868b00226080020b0fbf7c81e208082c7000260842008008a50034a080dc08b876f000048803c067d70005640bc5c00780333dc007c0a294db00000c80243fe8d40006080055145e9588014606ee000529e19e4003e08017e1000f808012082bae9000bfc80840826d290001b48046d22988003608116f300024c804208006d90086b88012,
  0x216c000382097d0003a070b3c00b60800cfb003a908166045b4c008008001df671a4c80409664a40068080161900446c80780804e7900b51c80160800ce5001608802a65d51c0002080201d00ade080d238acbc001c080002f46ca7c8006c9e3280066163d34001e0829917000a508110a053d0004c080804100eb688048080095500205880083234c8006604cfcc001e08000a307b25080fa0809725001644815e480ee000b4080048b2799f88048c0a34800705dc138002c8b61b000ea08c96e300001c80ee08001670800517009d8102e4864b380166080013d00b2bc800c080011508001af035f350048080266f0026048014d9f0040078080051b121604808808001bb02472c80ea080003b080011b0e200900b408003730505e0800808a5493000050800c18c3b8004808b1df1000058811208070c300363c80923c57a0001c032418012823c0c800060436940012,
  0x80029500555c8002080006da42b58801c08003a900738080c008007cfdae80080a8080a22f0006f0800e1411dc008e038aa8008c0800dff07c960808a5485ac00a2397a680042092cd4003604a098014a05203c0204080eaf500076c800a189228003e31d93c00880800a853be4c48018cdffbc001e0801f010b2e90803008020ef001590802a05d81c01d4080586d00aadc814424b7cc035696376000280809517000210801a02540c0072080403103a8c880360802e5b000734802e08b89000060800a7f5e34ac8044083f5cb0000ac801608d16ef00003080683c2c20002808060d900045080a4254b18001008009710a2df881285402f8001e08011fb04619c805e0857b630002a0800606f03c00d839669c0020080116f003b8481a20e4de00096080103d2d666c8468080014b0298bc808c080b1e500575c800c9e1c7c001801a4ac0022,
  0x7d5b000201047d00046123d7400080630f400060ae84af000008804017d678000e080151f003b2c803c087ab6900007c800a08fb80011a7b0ce4006208002f50176c8800c116710003a0807e29008ba4801a03e3f8000c0801b050050508030186a10004c0800df3054d9880a403a850001808002874fcdc08028080017501737081b8027e80023a08141550019ac800a847c0800020c7bd400ee08006f70a555880de0f0ef4019e08000bf08003e504e1e101d60879040006080808f013d1880a00800199030a08803808018a7000c5880546395b000100289b0000e11df4400220854d09000030803208c249b00001c800a08335350000d880c808015b50037588004033a80005a08009e313a274800807bdcc007c0803a2702a3548024069d5c002c79e46400543ddec40022410628012c1803600308080020b080068300f891000a,
  0x81167d001710801e08016db16bdec80540800727020d548036080055708baa0800c080003524fd68802408016d3001680801e08002dd00dd048014080411100f53c800c079244001078770400061081680014093430009c08004090059d8804e0686fc023e0804625000660800c081a981000a388102080040f00eb2c801203f2a0001808008f5015b10803856b58000040233b800d20802cdb0b472c8114080006535e4f483ae0802b4f0560d0804801e6c0000e4e7e0400360807c8b013978806c934d60001e0802ce300a064800caef4cc01020800d210fda9880182ff25800ba080076100382c801608011d7020268800608027b9004644802c7dd3c4003422f98c00d20800c1102f35880380600b8003408004430043b0803e08222d300014c801c7b3c540020023374012608062ad0078d080827aa98404bc07d49c03960803095001908801a26119c0022,
  0x8002ab0c318880240800b1102b0c0801c08026b3082008801a08029bf005f24807208016a9000e90801008042430003f0805a09354c00901c662c002a8c1e28001e01f6bc0014b2c744003008f7c4002a4251d001ea080166900558c80a4080051716172c803c0378ec05865aa89000b608210490000dc801e06f608000c081731100025080940374880054080017b08002ef0241e100500810cb70001c08042080085f218f548030080137b00479c801e09b155b000020804204043c0036080032b04dab0800c080b8130095388004336870008a370e0c002a651b58005a08132830000cc801e0800a5700cb888030085dcad0000488030710a48002c047da000960b91b71000004804e08000f1019e6882fa0a29740504295924003c080312d008414802e3cbe380024080013706dec08002061d24001c0800f7f011e2c80484c1f64007e03bbf80024,
  0x2b77e4000c080d51f00645c8042085c08000c080039708d900802c081b4a3000508805e484b0c002412a6d4001a080015b01d8d08004082a52f000558806c08000fb317d30805610ae84013008021b3000d74846a08002770086f0800a16f644000c081d5b700054c804208000c10b7c00806c080236305a108801e023574002c73b26c002a08109030001c080640809f05001038803614aa5c00500a0054000a080a5d3001f98800c080c9eb006540801e08002e3552954809e08000b32a6fb8804808025430017488030080305b005dc88046313164001a50a4a80010a3fea8010408001a30126b081fc062aa8007e0804723046ddc80621fa0a800480802c87000b088022080041b023994808cbad06c004814242c00ee080036d080056500c661005a1e77f4038a08002f90a1f888006100001f097374801201d05800326047b40024080031d080035901c7a5003611e4b00024,
  0x2d87cc00180802e93000f9c806608598db00010880086a1de8000ad42bcc00324497e0024c080061f00f7a883180800b1b0028188028080280d001218803c080be6f00165080380af2a0002e1f0e6c001e1930c8002406c480004808004ff3142b0801e7bae9c001a2baa800042080e56d0001648196081c4ab0000f080e408005577cba08802403dbc0003c1fd5f8007208089db0048cc807e080259303175880b00800a1f0169b8801e6dc7fc0016bfc0a0002403e4d80042080413500b58c803c08054350165fc800e08013d9052240803445706800260800a21008f6c800a3ab9d8004a0d5ed400f6086bfcf00003883d00802f7d01453880500803ec300078880183573580016080083f56d2f4803c2d297c001408007570040c4803008001252b5c74808e2c6640013a0802a55003784806c0f22cc03900803bf50009d48006081093d0002f8800a,
  0x801c8b0138bc805acc3ee0005a0801e3d00786480401248e4005a068c580032080295d00059c8006080e791001ec8801c0801877001fb08096080419301a3ac802c0607e4007808000fb080062f01df0d001208922ff00011880360808d410009ac813608006f10779a0849a0a96cc00a2080c997003cf880401a071801b001b2880008057958003c4c28c0000a08001cf009f6c8092082598d0006e88018273ec80006080352d05680c80465775c0003204fc640030039eb4002a033038007861dd58006a05d0fc004a0834d0009402d40800240251a00072080002f080064908961d007e080006d0bd0008048080000baba950808004c2d001260457e4021008005e700f35c82d025759c000a574590000e2405440078080b2c300025c8012060be00064081d945000c48801e4f30a4002413f6740006cf1e480072,
  0x3065e800180357a8001402e150006402af180014081de19000080802a08002c5005674806a080010702b458800cc01ec001b808021dd001670831e08005a70050b482520800edb003310821c01d2a80022080476f000a74802a0800b9b0032a0801256efbc007e20bb00000e0800eed00ca3c802208012310089a0804408023dd02ebf8802802f41800500802d49000a28809a095903b00000c8072080001f280170800e08004e100b7a4801c8f091c0062401fa8000c080a987009e20803c042568000c082d1c9000070803a08005bf0567fc800c08022e1007674802a0808b13001e30800e0800a67cc8b9c8046061a88006e3ea37c02f8080e08f0002dc80cc0809e8100018c85244c099c0016080092b0c8190800e0ba6f400760801223010578804803c378007e08001154ea50c8008084dc750001948036164420001e080bdd1005cfc800a081acfb000330803c08112ed0014e88062,
  0x800067080008903f77500082be43c0046080024b1092d880120800241021e94801e0800463370c08808c60a4f000c6062044001608051f7001d88802a1efdbc010a080023308beb0802e01edec04fa01a42001e62161940144080319f0005d4802408051a70009448012058fa0002803ad70001a0846ad100028c800a0801619015618804a087a2db000184801c0805e9f00030c80c808003c70800551009ac5006608027a701d0e080102daf800054025308001204a5ec001203f690001808015c10068a08024080017b8969e880320801df900272c80046020f4001e0800095028cb08014080092b01b3b8804693180c032c0800eef04033c814835400c004208b433d00003082760800e9b00c9fc820408001fd0481ec801414f4d400464b87d800360804a5d000c2480020e2a1800360ea854000a08004c71590188008082853500012880a80979b0f000028813e0808c1d000214800a,
  0x80180705d6008074080004f0ddd3880dc02562002b404985800dc08002572b194080141cc1f8001e080091d04717c81ce08553ff000340809a02c1540122a85338006408007c900240081c24fbe64005423781c00989aca6c001c080075101e5c4800c2591dc003624aa5800ce0c131c000a6426a8007408003370055f0801c020598019e1ea5fc005606f29000700800c0b0a5e10815c02c778002c087a0e7000040801c081e77f00007880180802e1905dd08806008045f5004b78801e080243d09c234806e080015d49b100801252b884000c072b8c012607437800180801247003ce8803608016a90a5c4c844e08007570087c080141902680024044ed000a289089c003402ecbc001e0801ec50ecbc880620b9134300000480f60803191013cd880be0803d210010bc80f20800737003458801e0811be7000154800a08000ad08000f139a7890072,
  0x802e85001e34800a0800ed1000f18801a080038b04bcf4804c0803d37030624801e080059f02fee0828e143694006208006f105e3c087320aaf74004e080037108006070092c1000a08046df0010148042bfce3800020800b3f0036ec80220837559000060803008029d5000d8080141440f80048554788001e11113c00126040d8001e08005116794e48010080eec00143273a4000c08040df02678c809608000fb013f6080300813b8b001fc0801608009550fd5fc801e0804021008868801e0801d7b0e15dc8026051bb000880800059028bc080240804f750084a8803001e888007208018c100816c80c80804dcf0004dc843810690c034e0c05680066080775900a6cc805a0801df501740880cc0800e090cc500803a059b740042061ab800241b5f4000325e49a400040803b7b0012cc80060197b800f6090b9a300003c803008008330051fc80140807bef00045480340800065078b7c8036,
  0x8369c000a058230000c20bf9800b607b574008243fed800081f8da803f6509fa40088080048b00506482660804193001fd0802808038ff0004e08006a05ec4000e080eef10008a8803c0800d0f148c40804c080018500bce88012080128f001794802a02dc30007208001b108001e70801e50018083aef100005480500803c6b004acc805e08024cb0045c0802635b22c009a08016930c90c0803832e5b000400198900092080008b08000b5085265405808002f999c87c80144abbdc004886491c003001bcac025e08033410512c882ee0cf5b4001004acf4006c08000c107122c81ee963118022c0800425008d608036080193301173c8062437ab0003c0359a800160801b6503be8c8012084ec470000788036080018d00a314804a0800281875f18801e0801e4d000c8c80060800d1300dea0806408002333cc5b8805a08079cf00125480b0225c7c00ac5c7b040038,
  0x803d8500d590803008001af00da70805c0819ab7000548800c08002b31d75208012a96da400420804c7300033880340d5570003c7953d800866d2d84020485f69c00120314e0002a0542a4007605592000482800003af85708194080959f000cb88046484224005408000c7080045501434d00e6165f28004008010bb0bdd6880c6080020b0ae9fc802a0801ebb008538801a0800cb900317c802a08638002dc080927d00cc2881500aa7b8001008d31800a808a7fc3000048804e0800aa9123324806e080bb43002440801c0809b930004c880060801c130059ac802608002390ab910806003b3500082080058f04f6d480f00802069029c94808607db00001208041ab036614801c4f8a74000609befcf000018808c2c3780000408038dd00bf5880020828463000b548016080319f03f288808a0800b89027d44820645ce480052084549f0000b4801e080524b0007f880d401ade0007e,
  0x646d8013201b1ac003c02e9dc000a08002a521c618806c080f7eb0007b08038087421f0001a081148761580034637e9000ec1b9ff8000a0bc0c4002a08c190003e100dbc0096081618f000aa880ee080005908000b50651e50078033edc004e08000250800493075241010808046430034b080d40511d8002208003f13a95fc832a42c330000601a0c40038080445100508c8072abff10004e0886dc006608000e3d6a368800608010f3062bc48028080042d00cd14804a08009fd0976d8801e0803aeb00c19c8006336cb000222eebdc00062657a0008c020a08007808011d707929884da06710c002809078c0030080aa1700d14c808a07632000200d49e000220801b370061ec8008043874000a08389a100076880c00820a3b001188811c08d0a4700004080a202033c014847c5bc0240080d981000114801e038a300030,
  0x8002f5004dd08156080dd170071f4801a08001af080064100847100180800455330580803008390d30000a0802a307fcc01aa1779580072080743f00050c80ba0837e000480b333003c0080011b5a7030801ea12e44002205e110001208001670362c4801e08062fb000390803c08035bf0071b8804e18647400cc6ed66c0018b691cc0006021b2800bc0343d000702770b000e60850629000034808a0c72b0001609e68d500000c803005226c0008598cc400480807e910002d4810008093b30001ec801a06b29000ba0804fa900f154802a0228b8000a080051101a1b4802a08001f303288080ec0ef5d80016080aea700084c812c080ec6f00557480840835c7700041486a80871d7f0000548006080220f0e0dc0804a1ea714005e080c09b0053108032080033d39f3bc802a0235e8003c07f540001008000711f8ba0802008936f5000020803a15fa2c004a,
  0x8000f1079fd080940c7f68002a080037302c69480ce08002576c31a88018cc91e800100800aed002f58800e0800eb91162f48088203dfc002608009f5003c10801808a28a1000080815408413801823356b400ea044b00000c08006fd02b5c880227aba7c002c5b643c015021257c0034080079d1e774c800c080068300a854800c080cb53001f4480140835531000704805e0c3270001818cc00000202e8dc0046026a90010808008f900ac208006080028d00a8b48690080d315001494802432b554002c082ea5f0000d480240801069021f3480281f836c00fe080112d00490080426235cc00480587bc00941836fc0048084278d00039c80440929677000014802208018f5000b8880440a486000d014d0c000201cff00000608076b7000c048010080398300048c803034d7b400389c0d04005e08802f30000a8807408000f137606080e8,
  0x1ab140030080355100081c8030080011588cfd48032080179f075878800401d0d0002406e5c80018080023900820880060885ab90000b4805405318400540f4be4000e8710600006080f9b90016848042090130004c20a37800a81c05a800cc1480b00096080df550033fc80566f422800e8080e4e90055c8804a08003a114f2ac802e080015d010338808c080da0f0015e08064080041b00e808802021995800a808023c90024b8812cc83390043008003a1004350806247f2ac00040800c110074dc80060800599025698804a0802b7b01a3cc80d0080251911973c80304567bc003e644968001c080035f107f70805c0812d51003ce88046022464004e25c830001e1683fc010e036768002a216e040056064ee8004808005d505a4d8808408cfda3000020825e0808f7100058480cab759d0006c08020ef000af88056080055d00d60c801e,
  0x81f5d90000908026163364002e350d7800324056bc000a080230b018db0801a20c77400be0da2e0004e08006171f27bc808409d0ea900000c80c208005b3107e48800a08004e100381c800c2148b400140a42cc002205bf20006c89b57801b01ca538007e0800233080095f0066e5059a0805ca700172880a41f7870000a5e335c005608001f300da9080060803a2b001054805a051a90003c08013ed00d958805a08d94cf00001480720555e0006408c326f000018801e08003050e7bdc803208001c924c0688054024830001008059e3002610803611e53c000e02432800768a48b4000e0801ebb0007a0801c01fb18001a0804549005b0c803408003cb00542480fe0804bbb0182508028045cc0033e08211b100096480a80804b65010b7480280800d8516fc44802608000250930f88018b100b8061281dcfc0022080307d01f5c0801463ec08008e,
  0x5b4040086080cfc5007bb8806a08009f700e34c80440808b5d001d148510080157f0012c48144080b7050014d480120803bf5034df080160800905cfb514801e0805aa9022f988048080dbad000b28804208000df0c6da480320c55d000f4080016f0336d88180711eb8000c1bdd700044081d3cf0009b8802a0800a75003a34803a0802a6d0253e0802090e6600078a0da70004603f5340020085680d00005c80124aab000046080065500300c8050080061105927c80400371340006044fe800020804c010092d4800c0800cb904ac0c809a08008710aaf5880603138a80014100001134e23080b2080032900af74803804b8bc018a63f438038662f6840468150b140048080387d0004f4804eabc1a00030100009dcf4540805808000e9030990800608101230001bc80240801d2300495c8014080606b000d848028080b9d10004ec8048b14974000817c6a4003a08009597aa9f08060,
  0x8abba800048865c00006080032b3a2c24803612f678000c08000ad2df4b0804a077684000a0636d8009e082521d000184804e080008bbe40b0812a08009eb02db34809237c4d8033c089ae49000040800c0813af30012f8801ebeaac400460801021107220801a08002230094ac8004a8eb44006c08004cd062c04802a02db2800240800745043170807a08001150f961c803a080038b00976880f0087036f00016883861f22a4003007123c000c021ed4001c0827877000ec480260e03e00064080061700feb8801e080044f28623c809c0321fc00501b1c0c0004435a5c006008903400e619ecb000046d7da800140802c9f020140801809b27000100802ea30ae27080360263ac0006080033b0046f882a80fe0a8008e05814c003008000e935d12c8018139b3c003830bb0400420801597011ba8804e12874c0034,
  0x80486d005ad480e8080013908005fb011db500504b3d7c00120800abd429cb0801808115e7002d80800adbac8c003c7295640014080221b00a324808a0204b803720c047f70000048282088c7c5000130831e080359900089c8052400530001208000530b1c0c80140a5cec0046080169f167ec880060806e750013bc80200818f4900017c80540e45540028081f93d000234802c31064c005e1f9d4000080801ab9002170800a0800133027984801407ef0400160816d75000768806008015cd04e0a880180cbe380026080032b02a0bc801e081d6330007d08028080006708000831a4781001e086c1ff00003c80b4080001f365c04c03208001a51b55a8804008003550800557009af900780812cdf00019880361400c400b4100c2c00900421d400ba0808f1d00402082be080058fd251cc81ac0804b850004dc80661234000154080770300c19881020800347095d54803808025930ab244804e2a13780048080a2f7004a788078,
  0x8009e3008eb0801a0800f95006c1c804608026b3066e10800e08013430449ec80beadd948007a1beb6c01480a41e4017408f6c4006208009ad0043d880245e1540005808004551a2530804423412800d604ae1400784781c4008053d26c013c30810c00b6720ad8016201dc8c027c081b8cb001f548012080071338162880040658e00048080003d417ab0807e87ed6c00664807080012080722f00021c804a4324f000360da6fc00f6db1ce8001c080014b01218082d6176a54000c0806b950005dc80440800a939fcddc802e080097700547880140c5c900012af303c003a80428800800ddf38033a9acf14018008363230001bc80ea080028d031a7080300802363000870800e080013d0d7f7480100808fe100d6ec801408005cb0c027480827c8378000808004190cd6d8802208026290f43148030081e2e3000a8c8008,
  0xa1369b00000882da08103c01fa08005bf0147d0801c0800b994582c8802a37afdc000e08009552ed8e880600800ae7011918801208002a5014f24801008002c52c2e9c804408137f50002d4812c082d47b00005c820e0800d3f00784880a4080672700142080120801421001504807c91230c00320801a870242e0810e08003fd004edc800402b86c003608003d7266df08008080006108004ff05a641001e080c81100049c80700930217000024802402c9640054201684002a0887eff000120800e29678c000414360401ac08167390019dc82e20800be9064220801008643c1000180803c08000d33e4a988012b0b2b40006080226312088880b0080010f080073701496900e41a79500454080157d13be888020065df800a808008c3167588806c080bb9d000260800a0800ab5a155fc80200907e8b000014802848a7c4005421b6ac000e3acbf800540801843000d9080280801a7b0ba240803023712000480312f00060,
  0x8004930d48dc808e08002410c0fc0804408625af00002880480800a390015f8801e0801f850332e4806613282000ae0442fc0048080468100062c800430d61401a00801327075ea486661eaba000ae069f1c0060080a5df006b3c801036b5a400300810be5000d4480327be060003a0800e6b0022ec805a106788000808024df010ac880be08000f108001af02486500020809521001b08800a31be4c002c09259c006008007c9005834800c093e44000a0860d00060081e1000728df65400d20801835002388819a027e2c001203b33000460800c0b293d6c80b60806647006938803a0802dc70209f480fc229cd4022e24c93000fc0800397c26aa88122080010d016dbc804808a37ab0000348004513f3c00020961b800280827aa9000168806c38aff001561453d4000e2bc47800247cb320002a0275b4001e208990000c,
  0xb964a4017411746c0006080982f0004108004080201d0063788060080061f0c2358803617a8c40006020850003602e224000e08023f3001e08800c0800dd504fb50802808010b1003fc080021c01a4001c080007f4603d4803c08e62ab00003c80140a98bc0016098118008002c3f8003c08034450026c080e4080946d001ca8823e05d15c034803912c01a4080051704889482a0080074b0117e4806e080e189000d88802e08000a7080021d0632f5000e081c8f50017f0801008d090000e08035dd000f1c800608009770020a8801208067df000754800a08016d3000b1080140877e4b0000688024702860003004804000884282b00024898d88000808011a101a198812a0807f1901011c8014,
]

theorem S0 : RSFrame.seg 52065151000000 52065151997942 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400415451110114555514550514555545415551555551555514551451555555551555554555555555555555555555551555551555555555555555555555554555555555555555555555555455555555555555555555555554515555555555555555555555555555555555555555555555555555555555555455555455555555555555555515555555555555555515555555555555555555555555555555555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065150991808 0x0 D0 7536 = true := by decide +kernel

theorem F : RSFrame.finOK 52065151000000 52065152000000 52065151997942 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400415451110114555514550514555545415551555551555514551451555555551555554555555555555555555555551555551555555555555555555555554555555555555555555555555455555555555555555555555554515555555555555555555555555555555555555555555555555555555555555455555455555555555555555515555555555555555515555555555555555555555555555555555555555555515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065151 * 1000000 ≤ n → n < 52065152 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065151000000 52065150991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065151 <= b) (hhi : b < 52065152) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065151 52065152 RSData.cov b hb hlo hhi
