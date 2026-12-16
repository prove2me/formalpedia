-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999943
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:39.188864+00:00
-- url     : https://prove2.me/submissions/9c297b08-a7d6-4b93-96d9-3e10ba32676d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999943. Every even n in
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
  0x808fab0125f4805409e7e400722260f8003c08000b5047010800808025ab001b808028080004705faf0800808008510021e0800a056f94002022289c0084080030100de2c802e0800eb718a1e880b408000353f360080020a6b1c0076080134306717080327b6604002a080006d027da88034080509f01749080c8080055d15e7e084801e32e000c60817fb3000d1c80344795ec0074080683f00076c802808031d500495c805408043b5033d44801e40a070001a080ab890017fc801c7a877c00560de6b800060801f9d001004803ab73588003c0800f5940bcc0802a08000a30800199066fe5006cbcf9c4009808005a7067174807c080a673002ed4800e98641000480800b7b3baec0801c0465180002080056501d27c8058084df2f0003e4801808017b9002cf4802608002411c39788004081a33b000bd08006067e6c00320b4be00022080e80700096c804e047880008c0ea59815f8,
  0x801ec10635b88008080259f005e7880240305300022080037131416c811a118ae800300805d410002b880486372a8015806b338005a077c6c00160802875007968802c08005650a4a40803c1621e8007e050a8c01080fba44029e080b735000300803c08000df5d1158804a081889f00187c80ac08029a7002904800c08075eb01b84c80800e8cc4000c0819883001534801c0803afd0044ac8008080abfd00a68480040c807c000808000df095d44802a0473a8001e08087dd001f34800a35dfa80002022214013008027a7036d14801408377c300004480180800337011a64804608005d500cae082ea08092c3003ecc83e208000b308004070145f9001a06448400222268f0000808000e30a6900804808207000300815ae7001270801c31fff80074080016108004bd00ea51001208193db0024ac802e0801b370017108002075ddc001c1dceec005c78646400400800a49956d2480b4,
  0x80018d009c00802a0abda400300804d1b00c99c801e0821d150006f0803e03d9c40054080709101b61c80100816d75000aec803008024790063fc8012080bbb1009678831e08002410bde94801e82851000b00800b57041dd0822008001bb078f9080063e3b1400180801d71002a3c80481390d400e60804789013e98806c14524000a2080e3d100017c8016080f79d0008d0823602fefc008e5320c800200357680066046a840162080743f004a18809c0b1040019e08002a104fe04800a59a5d000240c4cc8005404068000240800d81116fb8801808000e90222a880024f8bd4000a1b85500120080689f0122d0802406115801800800b470028f88110042ab800ee080663100905481ee35d01000344e0738001408000670247008028080685d00033080606c68d000480800347013020800c08000a7023a48809eca9b34004c081ddeb0004bc8006,
  0x71459c001ed2bbd800040606f000540b0988004e200cc4002c60fc1400420806a7b006e50806408003ad2848f8804408001eb014e00808e080894d001f2c8044039e74020404687c00be0916e3100001880145bd110002e08001eb08003b30084e500121e1530002c0803fbf000c388028035f580008034238005408019ed008ef0832e08037ab0006e480fe080c325000148804e08020c3001504800a080c109006108802a58bbf4002408014e326736c803c0fbf1c00020feab000ac080079d006e5880560800ce504871c8480cd2ae4000a0b4348008608069e3000e8480540807d450008bc805204d94000140808a0b000668800a01a7fc002a080094f01e7508006519e1c0078080405d000a748036889218001a08006fb024db48004080010d01c38c8012c90888000e2e6e3400d20800e6b003c08803c02ced0001e0c36dc003a,
  0x80353b006378802608013df005b7c802808018fd0787bc80e024b75c010203caa8009416a94000360800265062a6c8008208e34004208699fd0000408064095616f000018802a080157f0c644480260804e79000f88803c08e0fb300002080dc080cbc3001c38835c0809f050002b082bc080089b00cf4880060c7e5400240800199013f74805a08000a3080025104dfd1000208051df00334c808a08187ab0000c8801e080085d007c2480180aaecc004c0804ed1010af4801808006110312b4803208a4cff000040802408000e9137a68801e0800dc9008e6c801ed20280002808020510008708018202e00004402e6d8003c080128f005b0080e208000fb02031c816a0801d7b04a4e88052080327700324c800c0800b8d016b5480783e231401080800679033264802a71bc68007a0800125011674812c080683b0040ac807e08000ef05879083ba80dd0c00340800b2302a45c80c603a6c80030044fe8003c4d7e70000e,
  0x80028d0471c08144080bc990026b880f208024af003a34805204e8d0001a0804a8f008cfc802e08025310043e08158045bb0001e01b44c00b4080025101e28c819605f5e000c605fa0c0048081337300264c804e31a0e800200800fef00aec8803a5962ec011a08005bfd78e0081200865de30000c0803e02eb740018081cec00040803775003204801e20a2700008080001f22b140803479a9b80002080078d0367e4801216dcb0002a71224c00b208001fd00727881861ff97403f2a9b1e8002408007cf016cc0803c080049d0043b88010081fe130012d8809e30da84002e02b710002007765000160a95e4002417ccc400740800ae731fd0c801008000890472d481f20800fd31269f0816e0803ba5034704800e0817c2f000268802a080211306d8bc805e0800f2911f74880240803e2f0005a0800808010fd0017b080d608010932bc02c804408006cd549e4480ca,
  0xa19c4001e09c44b900001880180cc4c800180805e5701162880260801bd900233c8046080298709402080de3f828c00c608002dd1396388018073c380038053ea8002a01e0940042254a2000cc080017f0c4cd8801211f7ec001e0803c170228f880040800241121c208024dc831800020b9a5a100000480120844437000370807808001bb1c9d0080900802b69004360857c93d4a800360801369000b8c804699c3f0001208032c901244480360800b51022260802601af44001e085b0210000988012080061100274c810208070270002908066031934004608011f5468d6880200886519000158805208024cb00a86c801811d87c009808000a308003c70a2b8501a2986cd00054063f180006080f599005814802a4e31f8002a614fac00120f717000d21000013a44ad480320801e4f022cb880460800cc730e79c81100807e550005bc80ee080003b080006b0a53c1007a0800653013bf48106,
  0x801cf3000b1c800608006a11284488006080dbf7000474804e115aa0000248b354002208000c78813e8807208003132bf17c807a08009ef0ded00800a0644c4002014d7e4006a14b848003282db940286280c680212b73fc4007c06128401740848ded00021c806c080025908004c1018dd541f4435004001820cd04006a04d220008608003f501111c807608175d5000168800e0800a61020164802408645a100008c80040800b5703f7bc802c0c0ae690000048016042a680030155cb800cc08227a500054080420802a97056724802a0849a65000078804e080e2c900096c804808001b1080069d00ff3d002a0277380020081cd15000098801008004450174a880904a6c28004408047050371208114037fe8034c0803865017220807a0c4d0c0366080654d00382080586057f0006c08043bd0136c88002080244d1182148088083460d00015c803c0800bf515e7fc805a088dd3f0000488042,
  0x930757000018815208000e903c81481e605265802e00800bcb02aa68804208000bf1cdbbc800e0411e800ee08001f317a8dc8006082bf670000c0805a01e9fc003e08133330003708046080541301c0d48062083ac57000040802287e994002a7b4b18000e0800277009dc4809a07df88002608007c9133184801608008db14d36080262924e4009408061c900200480182718cc0074084e1430001248016051e2802e808009770098e8809e080146f00155c803a56b3c800960806ccb00c2c4806c11b1f4003c08011d704b894800e08001190228108048080025f35da008028080183721cf90801a080001d080023b0a067d0012080aaab004748802a0800593901384801808018670298ac80a8080161301261c840e08000fb0572d8802808002230423d881380801139049fc8814c080044304f1b081440805d5b015b6881c80804f63000a88804c0800b9b6ffea080180800757034b90807208042e30021cc800e629c30000c037c280022,
  0x83b9f90000e8802808005b3022f98801e0878fc500009c801e0800c95139bc08036063144002a08005ad59340080320be5159000004804e1e8300003405e78800240802653082230804e080838f0039fc8018264b640038c7783c0006081399f000878806008453950002f880160820b970001d48044082750f0005b4803a061aa00144080889300da8882e208034a5027984804eab883800385c49b8001e037f940022311f8800362d4794003209f39f1000008827449f11001a40ad0e8002002829800280c48a8007a612dac0022199f80003c0800a7b0067c8801808030790005b88014090bd0700001080c62376ac0012080028d05c00080060eff140006081c97f0000c88004083591100006080387c30d0003c0800ab50176d8801609c27c004408000ad38c17480ee080204d037638806605553c003e8a77e000a80801a7b006130816c,
  0x10d9040044081317100205c802a6b9620001e10b6bc0010080112d0d00d4801e316398008008004490048c88010038d480008076cb80030251c78003403459000240808e8d0003a880180801c19029508818e080b53f001414843c08507f50000cc83f20803f370052a0803008468a1000040802808000ad068130809c1c97e8002a07f83c004a0510d000044a9418000613857c00060806da5003ed0802608001bb01333c80040a18440026080b2ff001810801e08314690006a48066080016704d108805a080684b00025480100800481211b24800c082004d00021c80120800b99011a18800e0803c8500c6ec808801b9e4000608898d90000c0803008162c500066080d40805d79000f58803c080224b0061c081b408000a701b19880500800287510298823a0d3f04000408002e31ded648594062c9400aa08003df039ec0801608002f5005b44801445678400400807151003bac8032,
  0x802479026778803206b864004608005e70cfeb880541a5980004e0814fad00090c80240807c1900135c802a080252702dbb880540800611003c60803c07e9180056608b64019e080296905bfc0803a499a4c00240b532c003e080959f005578801c767310001e01e57c008401d7540008369b84008e08130690005a08032025b3400220800a3100b628805401cfb0000c080206300070880080801da703b5588004028560003c0801b5504d5c8807e2b55c401a0560ad4000a05a37800f603fe9400c0080eec100026480240800cb5009ad480920807c490010c0807e07ea54041e083938f000108821206789400600800829006914800a08012731be4f080027ba504001c080016101c674802a0800bb919f680804408025130040d8800c66fc2000c4081449500019880ae0800f0d02f1e48026080908b003c50804808007db0062e0801e08005651769cc8034,
  0x10ba9400ae23bcf005b00c34b0008c08000978e1ae8821a082a42b00009c80ae093708007a0800c8901b8e480120802e850044f0803a0ebd34001403db940028105c0c00720800833002be0801e1274ac00441770bc00100816811000a2c8074125c0c000619eb7800b8080010d02380880320894ddd00002c800a0800469003ae0807808152650017d080ce08070e500f2bc8034080004966594c8212080239504f108801c080001f0800053a223d1006208028df00476c81680580f403300251cc008808022e105da5c80500f3c14000a0800595006978807808db36b00007880020801a2d001db4804e08071ad01524880961865b4001c08003df0899c4800c3553a4004808098090001ec805c1d369c000a01e810003008000950399f080240800679027eb8803c080006508000b5249b11015e080024108004090129c502b80804369004d0c800608005d5008188801607d45400780322ec0012,
  0x8007d30071c0806c998968001008086c3001638801a08011c30153ec807608001e70c7a288176082ac25000224807008014bd0081cc811cd1bedc019008001251d15ac80560328a800b808000b519dce880741fdc80003008091610001a0818c07fbc8007c08000531cc3b08008080002905c800806602dd6c001292e550001808001390211a0804c01a298000208004ff017984800a0801e89001e3080065f2284003e080443b000f28802a0220b4007010a4e40008082b66100005c81ba08020ab0686d0819808008419a1c40800c080016108001eb01606904b605e9d4008a0b91a8000c059970002c0fe9c8002e08f5f4500003c8120080a0d9007c14802c0f563c003c08218e3000074803093452c00040801fa502b20c8038089d38100008c80460800abd02f5f8802a1b66fc003e080188505d2188024080067900253080220808e75006ec48032080025106ff58803681d30c0048,
  0x1f0788002a285f3c000208005570c6a0083e404871803e408492a30000d080220803235001d04802a080103f0017e8800e0cadde5000004801805617400ca073488000e0803df3005b2480a00801e3d009f5480780767ac0012506d1800560801253088bec80220807e9d0157c88006080015b1c4e14801a08134d70013e8802e01a874001e084193f0003c08012ba34740096080085100b4308042080120d00f15c800802032400e2080035f0107b8806e08027c100292480d8136a5c00040804f630053c48042080090509f9008036080c1ff00063c801e0802d9d04b498802455f4700006d18224010e080028702f508800808016f70029c881b4679950011c08002591646788016080006d08000a70ba1bd005a13fd58008c0904c0000a080452b0010a480b4104244000c0800a610f31d4809c080038b004f148126080026b1df05880b6909f8c001269ee7800060484b40066,
  0x3549b8005409b061f000020803a043d340048080036d6b6e74801808089950067bc80140202dc002408058270100248010b37d740002090ca17000038801c080014b080025103d861000c08135b3000b58801223f7e4003608001a37167d881b61b732c0092080795d001ee88024821da006f008000df080015b018881003c08046c900485880280800871c6b08880440800a992a9650802813ec60006e08038ff00b0d480100ae17400540800409014db4803808000670e977c804c0800925012bc4807a0800115a0e3408016035e14000e040cd80042af3ed400a6080006b080007f08bd5900181d692800422cfc7c001e080254b0c6228800208000c506b9e48046080076d1e02b8804208006df01488c801edb7368003e0d2c1c002a8dfb68003008004490b80d88018020608000408000ad080018d0c888100ba08016bd0f74dc802c2fda040108139e2c0028080142f0503048030080736101d31c804e,
  0xbbbc48002a0802987002874802422f434013a0802309001dc880721acc9c000a0800ed504eb40800e08039e500081480600806f4d00dd448106476f58005a0805e3100047480180552540006cd48f8000c0802c41075a50804e0810a6f001a0481681f721401880369a4006008033eb000e0c800a08001190b5c80809c077c8800e00800cb564d578813008016e50010f881ac08017e9057350805215375c017408001b115ff2481448f679c001a145e2800040d308000020801675040aec808e0800955001b60801a42a114002a08005ad1913d8807c08007132310608056830324004002a5dc000608004090133088014043a80005a12a91c003c53d0f40036080429701ff48804221217c00fa39b9d0004421bb4800c00800a7b14e3a881d802296801160800049071a5c835a0eed38019c0801e95001fe0805c08361250006088030,
  0x8ba20b0000448010080013d0c01d480185187e400b013f9ac00480a92dc006608088670007c080180594b0005219ee3400b6867d0000dc08008bf002da880b008392db0002d880184f4c48000a08013af011fdc8014b2b25c00060800d8100535080b431f6b800340203a0000e034b4400040294e4000e2417e000780a0a545000010802e080008b0a4e7480202746c40022143af00056080009d04ce1481380867d9300005c818c0801f0f11bbdc82fa0811eed003188829808001a5040818800608003ad0657fc807208004e1014c28800608007d300abcc800c16eef40012856b000026081ad190004048004391ecc004408001bb01174c80460845697000168805a082248100021c800e080363b002498801e9297ac00360801faf0133a0802e2e9b9c0054080079f8cf784820c0bbca6b00000481b01297cc005a07e290004c08131150004388048,
  0x4e05c004e0800b15023cf0802e0800acf4b654c80380836c230006048058080ede5001b54800e07b0b800881000013080004f2ec159001a080147100690480580801a3500582c803c08143d70012cc80140868f5700016480480808c17000214800a08017ff004da08006ab2a84027008007ed0089ac82601e3eb40262038cd000d4049538001edb37fc01360883e49000060803208069c100937480189e5a8c010e205e50001001a250002408051a1000bb8800808011c30017d8800601ed24001caee07c008a0816a0b0001e080180800b1b04bb70800608bb3c00141654f400120b75d80034080051501b3f080a83bb92001ec080a43b00034880ae15867c00780f07ec05d008003733cc9e480260508700004856e18000e080c6a100343c8016380000372a4c08044082a03d0001d88006080c9d900034480100802b130ac38c802c302074008a627520002a,
  0x801c1902d6288028039228006e090f04004c024d1400f828230401cc0800287007164803e0800a310bed60801808011632853b0800c6cbee800400a5b280092080049d1bdeec81800832c890005ec833c0832c7d0001648016080018d0871b0804208050ef0006cc81100800b65006d84804e08000df0119908064053d18000c181ad0003e0800eed002d7c801e03dfd8007e07e644000a08000d3197e68806690597c0030026214001e08001619661808012643bfc003cc8073c003cb962ec01d04ed894003a0b1648002a080048b00e55c807e08104ed0001f880181059a80050053108000c2522600078075e50004e1f6c7c00a003548402960801c2b007fd8843e080083f00a8ac8136080033701af4080026e47fc006414ccf40066082b1e30003a8801a0804f6703bdbc803a0805395006f008078068eb00002,
  0x89d54c000861d71c0022100001108000f15c8531009c0803b7b000618800c08003b300aa40803e6f3f7c004012ce64001408010c93d464480181fb104001614664000500801c3d000a60801e0688dc00240872bc001e06f4a000360803491004ffc80d8080133704379c800a08000430d8270807a0fd754004e0804c1b00442080ee081e0a9000cfc805c0800509076a0c80787ba08400160838d61000150804413d0f8000c07e7300048ddc6c0003a08062e900dadc80840b14ec002401b954002a43879801860b1e94003e08174a9000d6086c008082bd0004a080660805d95001084801854041c001008004ff041a0c8036080022d12fe88801807a2c8002a080b3cb0001748008080478901054c80300800869004ccc802a0ff4d0000a02f5ec001e99cc000030080024b00ae608008080474b000890800c08002c502ca888004088e24100003080a4,
  0x80350903d304800c08008bd1319e4804c080e32700065480180800e75009fcc803808002dd8ee2d4801c0800a13002664802a0802f7d001a40800e0bf23c00040a179c008410296c0018080015b0562448026208358002a080068300bb3c805e15469800480805a950037c880201f41e80244080033b18ca5080620c775400e86d1bec000664245000ce102ae400d03e799c03e0080db8f000ee480460c13f800c80800dc70022a8805e08071ad00032480860a5250000a64a274002a11da08000e0806f610005e4806601eaa00030310580005e0800175080032b00be75000c080156500548480564f8d0000540803cdd00045880360330d4007e0800a7b0ae310801008011c315dbf0806e19b70c00b21000071389fd0821c8b1778002a03a8cc00b418000112a1d7c860809d0fc0042080a4ad0065688016080019900a68c801a09afb80022,
  0x99a75f00000c803c245994001820a6cc00441ed084000c0811b8100073480160802ea30016c880cc0803f3b0032408086080046913bf5c802817763c0012249b400030080bb270004e0802a0800445077d6c803055a0f4001a08fba8005e07ad6c01e2080055762fcc88474080010d0118f082c4cc834800040801993002400801a0924f4004208000b501e518801209d93bf00001c804c0a0614000608005818a85808024021c78002a88ebc40006144c7800140445100034080058f1a49d88054020fa0000e0802dd30045ac8136080076d164148801e0800ec30065dc80720800137220608800c0800da35777a0803808003e50068b0804e35bf1c0066365c1800366a51dc088e0800a49422c808046081e4f3000e04803008003470080648078d095cc003e0a2088003608189b30014bc802408005bf01b8bc805e18000074e97f8800c0351600002,
  0x8001252e45e884b008006070a71c880282c5c380012087a9e700009c803c08227cf000084803008f6e1500003c80120b73d8001e0800257105c3c802411181c00720ab5d0006804fe8000160a304400060802dc5006018800cad3610000208004430497ec807613dac0001208000479ca6bc8044d4cdd40096056cf8000a07dcac0092080045d3d2190808a1490bc00580801d5d00083480a408004c700a7fc80307ea06c00ee08003551e96788050080074f00a25880480800c418aa388807608000710d677c80a20d74a8002a163a0404e2080ab71000350806008003773200f0800c0800b2d028c1880300803871001c4880120802af102e394805e03ca0800a80800827023d48805c08d469f000070801e063184008a080074b00230080300800aab59fe60800c08e855f000028808a07978c00480bed5c00700801ad500462c800c080b8eb0001bc802408001c1013434806c,
  0x8061f1024c1881642b6a90001608000e90800101456fb5003e080101f007948807634d604005008003b3007594801e1fb260000408019ed001038806e080095500a24c80184c3634000c092edef0000148078080003d08005d10a7e55012002e034002a037eb0002204a4e4006008015d704716c810408363f700017c808a08147910000d084444e833800122e437400280805b0100638480200801ecb000d0c800a0801fbb14dfc08084090ee39000018801e080325d0485c4804408008f5016e2c801c0805d3101bf84800c080028300594c80900c4fd400242a95f400500801ea1000974800405627400960bb5d8002c7c4350006a46061400120811c3b0009788008080130d1dec7880a22a8c14008212d140004e080692f020cc480140847dad0001f4809a1e77e8000e080655300943c8028080341300636c803e15f0e0000a0800097080009d02781d00621745d80072081f2a90000bc81ce,
  0x1d2f8001e08664430001d480320800827006cf8805a0802fed047d5c80a6080004f04acb88078cda208000e0577cc001e7dcff0000409b4a1b000018806e08001d363811c807e0a957000580800eb9061b60808c0839d8006a081e121000144807e08002a108003a900abd9052479eaf0001e080110501700c801c8ad38c007e08000bf08000f10eaf01002cc364b8005e265adc007813d4e4003e08003d102428080060866c67000154800a7c6e60006244fd8c004c080062b0809f48042080bcd5000780805c080f5c9000b7880fc080178d01cc70802230c33c011c272bc400600257d400ca5efb00004e08017330033e4800e081e3cd00015881ae081f229000e1c809608002f500d14080304cad60002c0a4bb4f000008801e0808be100577c8012085948001e08e3f4003a08185cb00034880c8aa994800b208000ef060534820c1c68a401ae04a850003c,
  0xa8d0c001c650ba4003e080130700448080ea0f1f4c004c0804ce1001ecc80080806c7d00b83c808a0800a9f00faf0812c081cd830010b880ac1eccc0000c5132e8001809691800140800607006bf0802408006bb008b5880102b1e98002c080110b0028d08064081fe1d0009188042a8a76400f22cd22000dca008a8008a08000d3b9b11c821008003e5009e6483600852421000324815614d498003203748c004c09e73c0048080122b0469bc803e080a0d9001a8080600800d692d8d4080360804111000d1c801e080010d065fc8803a097d43900000c8024080015d21acd480a408154d90018a4803c0e62fc0006199bd000400809d27005010807e01b36c004a080022d2e2f80800c68d02800180a9d3800360385dc00ee0801a5101653082f60826111000274807208101bf0000e08240080136d010fa0800c14e9e8003a696b64007a08026690055a08004,
  0xfc7bc004241fa900062089a6b100001c800608142db001120800c080032908b718801e080159b000bcc804608008050a1400804e080006103ae0c805a031890000629cf7c005457e46c004808000e508005ad028e9d00720234a8009e0800827023fcc808451fd7c0028080c3e9003a7480081b235c00100809f9500663c800e0afd08005a080069d005d7c801e02dad80316355b3c00740803b45014c3c848c08435e500010c8046080020b017400800205fd8c00222334d8008698375c002e1634d000362ebcfc002a09eb5000800802ec1000a70800606234401960800a63c3a72880420810409002d3c80360800617002b38800e37e61c002a08a3b77000028804e0800f3100230c80286c92f4003208024cb031c4880ca77e2b4010427469c005e0802141001e3080d2080c01900024c807e08002d73ca05083b6080013327c7fc803c08006fb059ccc80cc,
  0x81b4af0000a080220c3a2c00260801871001d5080420801b3100529c80220801e2b14ec988024080029503120080c01cae80001209ba6c004a396d8800a80800251080035500e6c9002a87f4fc0156cd62c800821db2cc001245fcf000629234ac000a0800b5d4134a8808c08005930091a0853405f00800d008003cb035c28803c080015d2387a08054080009707b558c05608055970101e4803a2eb528002401e0900062083ac6300004480100800dbd001a9480204a7a54005e08040a30072308038082004700118080220802a6d0111cc80da081a95d000968807e08094e700047c80ca82822800b60803541003ff48046da2b0001140ef23800200377f80058495bb8001e13d4fc003608306c100024080240802fb301c7e88036183da4003808001b15706948016997f50007209920405960807781009220806c0803ad5006c5880160296dc0054,
  0x8014a103c6088040081c07900040880560a18b401bc10636c02641780cc03f49643ec004e10000c5175278805a0814687000a1480080800bdd06fc1480040816c6100078c80420801c73002cb8805a088733d00002480240804973002cdc809c08096a10007448032082fc0f00028080181a85d000780f0f20004c8bc7e8008008078970152f8808808000a303c4088014047bf00036031ab4003408e044000e080b8670010a0800a0854b3f0002c48006036d80015c029238005408016ed0a0f20800c02464800086e0318002a0908e7700003480069603980072080259f0197a480100801bd901ee4c822e26467804581191f800184a0578003a08022e10bb62c801408018c100398c8012080060d3c01b880123074b40016055cf8003e0804f49036fbc805a08015c12eb758806c08013df0e61408172030e1c011c080005303e78c800a4616100038,
  0x6d66d80046080003b178a1c801a082e2190000688012080008908000bf359c0d00d016641c000c07d124020a0801733008a7880620800137080017500ba45002e08004fd0be8a8802a7f16c400500db77c02ec1cae8c00060800035059c108378080588d000de080b6080321d000704807215415000340b66e80002034c54006c080623b0017848030080050905406480060800cbb009b20809c080011900fa78801e08027530016e4802a90e108001e080a6bb0009dc80c00502dc002807aafc005a08a9c4900004880140ba5b0002e9e154c001e07de38002c08000350a5f40804e08001c90800301014ced00480800d874623c480100800db700efc4800208002090cd8d0803a082148d000564802004fd3c002e0800a9f4d58608056080b0cf0002a4807e080127905da48801e0e106400306318a4004c0938a3100002480260ba3c800e2cbd804005408b788f000054805083992c002a,
  0x46a37000729b2764033208008530d08c880c4080027707836080aa8d505c00221165380074080631701972080162d8afc009608045ad000bb8800e082439d000844800402d3e4000208002d73e13e0804e0803bc302553480ca356970015c8f3f2802160802fdb0008c4802001f57400120803e41005608803c08009554876d08076a25bd4000229ec00000c0451d8003c08000e904cd908018afeac000340800c412936288036080409100c90c80061456e0000814b730003c0808f450045c880100801ab1002598804205dbc4003c06ba6c002c0853dfb000094808808100c300468c80f2084a7c50000d0804c027e280188080020900d138803408006f7003f60800c08002e7031a28808c02287000369e900c022208004c183dc8082a408003d7110e6880ea08002512e79dc8032080fff100040080907f15600096080e23d002cfc800608089ff0079888018,
  0x805d0b00ba68852c0931e002e8080eae5000d5081820800593326b048006080001108001e71eb901000a080065520c4fc80200804f8100163c802e08000e50105f0802a6ee9d400080968a40022083119f0000d880e4080103d023460800cbba83800980800d69134b4880580800c1101b1c8801a20172400a208a2fa100005080c008024af00a8b0828820206000400f34e0000e081a7af00036480464e6378006608000c50a6914815214f37802c21cb24c0056080006508006f7024069003a82af040018ada7ec000201f790004c07ae6800d2360024002008028df0007ac802a81ade0004008af43f0000608092083cffd00007480040800a81008cc4807e3000003b068b8801808001bb7b6d388050077d6802020210b400de0802029001ae88036580f44000e080ce2f007220801208009f5004dbc805e0806a8700b100804418a9d801d41044b0001e080074b0194ec8172,
  0x65f7000ce080044301c4fc801008bd64d00003c802a099ea0001482f048008408009430063d0801202ccbc003008010e70366dc8004b2ebc4015e08039b3000ec880400c634801800806251002ad880660800b0300dc2c801201a268001a0392e4000a08004e1013530800e0800313255a4c80b4085dd0100018480762cad800008080062b08006470030d100e223504400123ec4780344080007f08001bb215001019e08128e100169c80c001db3402d605331800180801ec716a4088018080064100b8a88034080025705a4b080540800ddb004b4880360802c77008f648050a1941c0004080de3d0002f4802a0800e172f8440800e07414c00340800175080031300b34d00860a3fb21000010805a0801d9f00340c803a080f50b00493880a20503dc0018092326f000024800c03bc7c00540810e4d000984802c027b740040c18f3c002a0858e25000198800e08003711213ac801e1992b0000c,
  0x80618b001cbc80060f71b80026080067f2bd314801e08016e50440f08100020d90011003bc90016853a2000030089ada100002085e802c0b0008208c340900003c803c0512ac003e083fbc50000888006087669d000034800a0261a8007204209c0008080524300080c80a00800d87024414802a080017f6761d0801e2041a4001a08128a50003408004a15f380006080008901ad0c800c56e26c000e08029d502be388012019edc00285b706400381e9ba400a68f83f8001e080130708a75c80ba97aec80230080926b00020880040800dff001890803008001d3035790800c08017b3002a48803c08006412301c0815e08001070c6274801808012d1003b0c8046359f280042254334004e08009f70506e881ce203f4c01ee2bbcd000400804f0900057080140a20980046025d4c0014084430f00005c802a03a780008208173ff0010bc8126,
  0x107ed0041a0816e07000244821a0801f010043c8808c52115000100800b2d0eb2f0801a080024b008d048028080380b02324480020801fd30b2108800601b06400601129dc000406915c004208001f3012990801e11e344003019113c005c0804bb50108bc802219ae980042081e39b0001d4803008006fd02e25480240fe82c0038087d3830000ac802e08004b14c8600801408005b31ca9a880be1e6dec003e080016f08b360817408004eb029968802e064cbc002a0803be3009b8880442218c001ea080b633001734861a080040f0d6648803c08ec25b00004080344dce6800120fb1cc000608502db0001988054080002919860080b608033ad0007348024023e4c001863d75c008a4b23f80034080033500a560805ad317cc013216ab98000c0a75b00012080631d000ce4802642d700000a1e28a4002c6a459c003009c8e170000148058,
  0x800e75000f808042081bd3f00034c806a0800d6911f5088036229fbc002c08007eb43f354807e080059900e0a88060185e48000c024c1000060801393006c4c8078080066500ded480d20a519cf000010800a080368b06f294802a08000610f688880c003745800387059980024051b50005e0df4dc01c40803199094fac80220818c710016c8801808083290009a88084515e5003ba084920100009c821c0932f4006808001a398737c800a04d10000fe080139f017bac80420800067123280800a319bcc000e02baf000100800883010e908084772e78006c067470001a083491500005c804e0b8580000a1bf54c0044081b40700060480120804df90092c0803602445400c0923c4400240be8ac002206f408000642999c00260802543002c30803608a233d00004480c634d668005a085fa3500026c800c08003ad00568c81de0615300230,
  0x8250b100006c801a6c1628008e08001df08005a70116c501101464d400d20800161b016388058080012508001a502c6b9001e215fdc001a08023dd01df488048113618004009c74af000018806c1ab11002720e44fc039a080014b2f974880c6080240b000bc48018025f1400081fb3640012057bf8007e0825e010010b480540841197000184801812a5c40012080107b0b59f080180801d350042a0802e962904002c076d6c000405e8b4009802308c00341957a400c608002b305dc00803628322400060835f95000078805c08032ed0004708030080acf100019080781f6a80000a080534b0043bc802a0800c830224b88008020558005a080035b01d95c80d208005fb00c8f080dc080098f0048a881ec081d49b00042084700801a4d0121c0807e19798c002202af00006e08302f900082c804c0a8ef40062441518000a0802a2f001584800c080076142c8ac800e,
  0x8001c1008bbc806608003b901d2e080cc0811d53000138808a081a23d00014480c6080038b03d9c880020804c1b000bfc804e08005cb04b89880300800fd10264e8800a08319a50006fc80e00220dc003c08225eb0000748006080092b07e0b0800c0802a8904f0888022080050300a8b480380cdb040052080127d030ba0839808f6aff00001082dc08000470535b880d8080096b002e1880360f45dc0022735858003208002e3c4d744800c060b44005826100c009014fcdc001208001f32eb8288012080019908e01480140802ec100a14480042cbc8c002a080151133b340801402010800820803167010b5480ba080addb000d2082062ba374000a940380002a080047f30942c801290340800140802e07001660805408009431a9b58859208119ad00072c81140806fcd001944801a08004557dce188054082293d0000b080362bc264001e2c0fc8001608006fb01872c803e89fd4000461a1a2c0084,
  0x221e00046d6140c00380cbad1700000480040801e010024b4802008260170009c48034080e46d00132c801a0800355035440800a08008f500465c805a1141c8001ec5e74c00868c9410004cb67b5800189c88980056059794023206d5d8018e034f84032e0806ae701f32080740800d851278288004080003505097080600804109005130802a0800047d1cacc811047bc1c0076043170000e080569b0016b48024080095903b72c809006a4e4005a01f238004e019f4c00467ba0500048679b6000544107d8003c01f8c000388b2d7000060c19e400720800053100a608010080ba0d0099c080c8080903b000550801808005e702c980809ca28c0800544f58600148106e30025a0802e5b00070c808808006b9b91cfc80540801ec109b5d480c2054c20007c07b708006e08079ff0007fc819c06d44c0054,
  0x7c14100036081202b001574801208002ab00d120803c0801a230036f8804e080c5a100026c8004089154008a08035990514b0800c080038f76b408803204c034004008002cf08009550064bd002c08000a369b08c806a08013450023b880420801e6d003e34801a0248b000d008005d5020f70832c080501b0031d884568593b4006c1dd484008e080314300ab18805408047cb01d37080080801dd7083500801608029030b7a8c80123c47d0002008039cd008ab080f425e9a8004216a0ac00121133a00038b202b0002201fb2400149b1ecc0006080307900cc088072ada35c002e038208000c0320a0002c0e712800d60803577001a4c803e081273900032080822874cc00b608029e9008090801c080088300ebc880fc08007bb36c4808288080178d05dcf0822a0800257c0795481e60451f0012c60c3680012027004002e0800065039f1880060800aa9001af48026,
  0x14ed1c00b40803eff0006548120c55e6c028a08326b70003c8801e0803631000f94804033bc040276047fd00008334be0009a12fec40024087508b0001a480aa08073e5009830823e03b76c00421000029b29cb0809e0802acd000ed4802e10000597ac9888008080eb5b00018880061f6e5c003608001511509d080240811557001ef880ae077e7c0010080075706e5d4802a08c1109000078800e0c97d19000004801209f64ab000008805808071150009d8807a08015b5006b0c804e080470503f598803403cc9005781080800114226e5800160807f1900f38480ae05bdd00026086f44002e301f680042080207d0ae6cc80060e9778001408002cf3a1290806c086911500003880a0092598900001880b433b130000c0812f9b002c88801205a234005a08001b74b0300800608010a5002f34806c274e9c007e080058f6a2360801e0800fa70054b4802a079ef00050,
  0x800b5725b8408020080099b018d008024672928001615ffcc01e8102f1c0018081267d002edc80e401a8240054080094f0022f48088081567f00012c8018be4b2c001a021278001c08026ef000bd080360512f4006003a1dc007805a69c001a1b38e0006061396000040804333000678801e0800af32abf1c806e7de3400078080cea7001eb08010080004f080072702f2b101761201ac00ba08024d901cd9081fca959a8030e08013d905fadc800c5a7994007008419ed0002f4802c080040703fc2c802e08002650147f0800816570000580804061002c1080021b2e94004e080316702e9f080661d2864024c080f96d00265c801608a40cb0000608048112110002c0f618800340804859000a50801e080099b00ede4802a080109d26bd4080440801ac9006068801c08010730fb280801e080004f08007bb04131d00143068ec00520b6c880084026c10004e,
  0x551f40011c080385700224880221cb5f401a008bf6401da0805cdd000b50827c083b4b9000178802e4bb874006608065390008108012319c140090095fb6300000c8018080a6df0014ac8020080005902bbc4800a080035f4b4d58805a08001a3018984802a082239f000660806c080299b0008e8801e08136fd002634804e4b0b70000208000df03a9e4802a08001eb02cf088034208e9001520c3f3ab00000481c20802f0b00c8988066327c5c004c8964e4003c080052f01539c805a080006d076098800c02f8e000080837700070062970005c08b2e4d0000688006080b8f9008bc4804e0224b0004c094833f000018805408000fbb0c130807e08053ab00045c803049305c003e8089580040b1e6b8006e16de0c00040800e95008184808402046c0252419208003208317dd00005c806a0801f7501d7f0801408143210029088072086140b00013483e2080176304c9e08030,
  0x8000bf08002e70402490026027974004e3e48b000221cf77c002605e4e000103da4c0007a0bfeb40004080049d1289c4802608008bd00b7f8812a03305402ac02a2dc0240080144d09612c8044065ce4006401a2bc001808006fb008f6482ea0800e9b03e638800c1df7e00054080035b00b488804208006b90022c480480621a4004808066730011cc8018d5f3dc00224990e0008a62073c0008080024b03020c80226c21d80008081143d0039588022080d939000e648018080009508000e501f08d00b610ba58015616138c001608000351098f0804402912801ba8e56b400800802b27000aac8096080689900f7b8806a2007b40014194a3400d6080c51b007ce08060070c2000360802b4f0011ac80080814ea50011e48022081436f002160802c08000fb0b0db880a0080033d00b7a8820c04a270000c080283109659880102af468003c,
  0x52d1400040990a5d0000248042080008308003350902b9003c080025f069ff080360802ff500080480322844e0000a0800d790014c4803808ed2d100001480160806bff009450801e081b03b00011480320828e050000b08030cd6c70005208007eb525b0480b60884c8f0000e080f40893b8019a0800745006974800a0800fb301aa3086367b25ec000e08005bf43c07880122474bc00463b66b800186067980012331d340014bd4c94007608005f33628b08098042e20001002964000380803e1d061d90802e030714005c51e0bc007012831c0018637b540002080085103266880460800089024f54806814112401f80800c1102c02c8018080f8d10009f4802a08000fb02189880100800cb548d48880b6088776100002c8016080071f002d608056189124001609a151d000018803008056710007f88066024e7c0024080147101767c802008068ed004114800a080002f04f3808054,
  0x8000f101769c80360806fd3004bd0802e08004070439a48036510768000ea63a6c002e08010870631b0806203f25c0118080099b00ec1c801e6268e0009e0800a31557954802208000b508000bf0982e10018080159b271c508024c115c800bc08087a9000dd0802435f888002408008ef0062e08090b3174000fa0804d65000bac84460808c27007840808e086eaa90000e480f6193cc800f80ed17800163eb9bc015208007eb309338807c0800223030a8080de0801de1004adc801e01a118005008050350008f88006081069f00026c80180a8e2c00040809df10011f48084080532300ed6c80143f3a040022059c70002411aa08003e08184f9001d3c803008004a300cd6480722f4238005a080078b0041748090080f93b001c1c80280800971002994806e08644e900008880e208001c900c93c8170080e005003fec815002d434046c080094f0049d4800e0800fd30034f08018527bc00066,
  0x800071371cb080480807e2b001ea0802210916400320801b7f0045c8803a0801e4902e22480420735c0003e22e6740048080144d00a79c81fe0803085011908808201db44002a4beca0002608018c700236c802408101f9000124806602a080003c080050b0369e88022080002b0d404c805a89e290006805e3400660080019926c78080160801bd708f814806e080556f002ba88052456cb40024087c2a100003c800e0806d25001550800a29c40c00300801951008b8c803e0855800022072804003c08016c3000ccc806608ada770000788002080016102b204808443bcd4001e11b330009a33be140054029e5c0030269544014c0807e29010c54804e39d3c0000a080be5b007ddc803c59a4d400680800fa308741c8024305d04038404fbdc02e808151270001ac818acdd910001e0800b2300e99480240ba5ac001e080006d059d90801a,
  0x2dd780042060574001235e810006c082757d0005c880122e36fc002a08001b1026d408052084a8c0038071a4c007e0800d03321d9080401ca850001a59887c00064834100030107410013808010c10267a08022663684007e47a72000d2069a8c00020801271206c0880a65a3aec001a2df098003a3ba2c40012080006144e9e081880802b690371308016081ad5900009c803208003e50499008024087f709000028801e0a44d4001e080042d03fac08012080095900505c805e2dfae00050083d60100034080480802419014cf08064099168010a080543b0024f480ac0800527073c5c85fa1608a80056080303b000724802e056d00002c081d3db001a48800a0a266c004a06d40000161662e4003c099e50f00000c80080eddcc007e0806d39001c30800a08008cb02a3cc806603d590001e0800a5713a9348062,
  0x8007371daf18803068323800ea082f0a50000cc829036626c021a05c400002008da40001c08207a90000a8800c080008b04731080a821d62000380802a5f00c3b080a614139c004e0803dab0004c8804812abd8003c080491f03e1c08008080234501bd70809c09f88f900000881000802bf90029b8813a08034f1002a7c804e080a3090041188096080179500227c8066080a3a9001af0805e04140c00420808ec700027080da03137c02880804d05019654824c8274ac000c080074b56926c804608102df0000f08002820394000c0802011001b4c80044c329c000e080091d3221f0801c08001610800371010c9900320301c400160801e4d004338806c08017a500627080a8080040907b60080aa0c6491d00000480a608007d3258f60804208000e501665c800e0801733002fc080d202152c005e080099b018a20819e0b694c01ce0800fd100217883f008089950005e88012080338308f21480081099cc001e,
  0x8004072f386080401c54e0011408003472cbc68822a080025908004b100c6050016080059301aec8802008006d352dd0880600310a8002e1bf7a400ce08003b9019b4080c608020c30010248028200000b1a1c3c802a080189d00b1308002080002f1176a4806c61d3d40070c337ec000208268c1001030805a02861c00420800059080050906b789013608035bf00074480e604696003a2039184008208008bd01204880080b5468006402c0400024d0a4780068080277300f0988118d6bfd8010a080259302d20c80100a1694001e082c0800140800161016c6080400fa9200170085c46b00008080100804285042a208014089e63b000098802203c5340020381b7400e408028db003a3c802808001f700735c801e080194901aca0800c03b118004408007e10800859001dc100769a61f4001402b96c01440b509400dc31c9a40026b71be001b01045c0001c,
  0xc383a400362239a800600480f800dc080007f08003df0342610170742e40018a08006b90205ec805a089116f0000d883860808015007f0c81b4043ecc002a02f4300008080040941ef6080ac080020b11d94880080e31e8007c0c81c000361769dc001a054d6000040800b2d548478801e4672a4001a6ed148003ca8f5b0004c2017c8003e0860a4b0000bc80f6080151f0ab23081ce08003730237bc8064080356f000b7c80260800049080020904dd810022085e6f9000204803c08001bb4ec534806c0807c670095c4803608036e907c080801a07123c001605946000263fc604001613def800a8080710501c9f88068080003d08001a521a97901a208005293b0fac8204bc6fdc02820800653010e788020080044300bcc8803a50060400180818f400085b814c00240821db700032c80180800b1b002aac80940800841384bf48270cd2a140014ab36a4001e,
  0x80e7f10017ec801c080015b075654800686cf28004209d7040132080038f08003fd00e971004808000a3065e20805a08007ed07011c876a087b18004604fe0c010e0801e2f014af080260ad80c0028071b14003208000830469908018085bc7b000100800c02f518002e08003addb8c4c80b6082124d000160800a0804cf100c09c801e4bb0100024190788003c080dfa30018f0809808022670158608046080110b386f1c806284e330001008092b9007770809eb742dc000a29f2e0003e0297a400300fbe040066037288001e1833d4006408955c00240800517006aa480140802b1308b1b480040801b830ae15c8006080006b02931080126af2cc00a40800bdd071b94800c080747b0006ac80c40a530c001e0800cc7024c48803202bc640048094a9df00003481021789f0004008137c5000570800837e5e0000aba312c002a08074e7000228801a,
  0x727950017008693a90000708072516cdc001e08000a308000e901fab101c00816307001590800808061c700034080162fdc6c00141a49ec0054080b22d00041c83120800e8f0064a080701e93c000e60801051001834801c03a2b40012081a26f00235880240802f11085830800808026d503cf40802e6610a400a409348401366923700092c77d1c001608000c50b3a60800c080229d002778802408005ad017280806808011c50d5f10808e38ae040168892b6c005608093b500368880360500d4003c105e440010080033b28844480fc01c7f400020906080094080074b00b9708030085e300048039900002008001bb2d0c40807208009efd2ad2c81440802f4b003b2c81b0019f0400ae0800871021bc882b8080020b2930688022020f04000e098fc8004e56b97c004695dc6000300228c0005c080013d094d1880120800b0303211c8024,
  0x288818001609b3c400c608000950800139076981020a03e15400b60c6b0001dea8f75c012e0809941001508804608003470117b48032080045d0d9fe880180800b29007c18803c3f44f0024a08002c508002ef009da500ce041e600084161158000a08006df05c84480de231df80038080f87100011880040800a7b070890801a20213c0052080554f0011b88042080032b0056ac8038082809d0000d4813009be5c032c65edd40040145b9c0042081ed21000168805c2fe7b0000c08003c73f164880180899c830000b8800402a3c0001a28bbb4006008161e70000ec804c169af4002a0c5be000260806da50002bc81cc08077d5002094823456fa0c010804c83c006008004cd02bf748008080202700e1ac815a08002c500f48080b6081286b0000dc802a097340003c08050a1024718801c2e5810008c023a28002210ba1400720ae27000c0,
  0x8001af08002d7054051005e080040902cf94c0021880f000b80800d8b19b480800c744bb80008105b3800460800ae70062f480200803ae500c56c8004036dd400b45fa684003c08051e3010614803827d88c0040080167500429c800e03d9e8002808000c105563880480800175080038b0499f90102065d54001821171c016808001fd0800335009fe5005c0802c4106ba4c800a0804e67006498807808005110031f88056023a14034201bb180132024914000c13ab04003a07708800721ef6fc00781a0fc4001a08018a7079f9080040801eef181f68807408002090fe420807608007cd5fe23c80680f4ad4000c06a3ac02ac0800511145dcc811408172b70000a48018031d240046080001f353730805a64af94001e3505e000060a0b0c00180800e4b00a29c807802d45c00027f6750001601adcc0012080863f0018608012080cc4d002afc8002,
  0x800977008408809408c430002a08005d10c015c80144838d4002a0800ac1009ee0805a44e744009608013af009a00833c080e9b90002f880182bbd4800820800a9900291c801e0261780008088ebe50000b8803a08003f10132cc809e0800d550528f881b032d7780372080041b0051dc800a080003b07ce00802a47abac00240804c0d00693c8012080022d00a740801408005d103f6288024081f625000290802e08bf74005408000bf020574801808023d50062948090081990d0000fc80420800b473b5ab880380a2ae2b00000880181bf928004608015172ca7448078080be8b00024c801e4da060008c0436b80016081022900030c805a05926800320220c40054c1011400dc08014e703545480e4080006d080011585971d00500809b5100091c802e08001f7a6722080560805dd302089c802e42d8a80140080044900b6a8853408007ed02cb9081a215b4cc006208061f100161880101a1f78002c,
  0x8412f7000198807e0cce34055e080014b04bc00806c082dcb50004f8801e037c5c0026080052f04646080525f2d1c006e0952423000020802e2cbe84001a081f3850001f0803c08020c5006188801c0800aa9d0e96080020832459000094800660d790004e083a4d100011c8024021b3c010c02d8c4000608000b308002cf017899010e441ec4003e080055d004e7081920833c5900029c80480b6ccc007c080044507cc8c80f2080240b000fa0815c1adbf80022d7aeac006e080071f0172e8801c08024fb016ad08002021c2c002e0518d0007206f594029a76baf801880849ed1000208800a08000a35a7a1c805c0800c2f2c6504803406bc1c000610d17800980570380106080d837000dbc80900800a8105a0e481920801a1102cbc880081251c800340801565004290800e05a8bc0012550df0002e0801a69009d8c8002080361105b4f08054cbd2c800d8,
  0x800611494edc802a4d8b70002e080064d06c71480120806a69010b90801808052a500066080d225a5ec00120805713000d9880980800bcf0d3b98803a04688400360801f670d75088014081b1330001a080941d5668004e0807e7d00765c80483aeaec003829191c003408061930003fc80301a105400420b39d0001208005cb008de48078080013705d72c80020876beb00012880580bf14800242b8fc000480800209080022d01b5d1000e078ea401a8080d42f00018c81b20800b9300be60806c080049d003bd883ba080005303227c805e1378f800240800e8f192f90802c080002b1887688006080b39b000fec8012021268002e097887300000c800c0830aaf00099c8050c61a74000c0807897001804802412154400161b2268003608001e70800371020695007808016c3003fe4806c08031270137dc802441d6fc004a080955d0002d8800a02786401c808199630007148050080017f061aa4802e,
  0x132f8001de04d49c0032080020b02ab60803a0800905016bfc80e40811593001104805a070d1000244e89b804e6039714004808009d907335c803210ddf8006405d2a000209cc4a0001e15109c005a08e80bb000010804881d5e0003a08003ad00e6ac80120815841000bb880080802add000ba880160bd81c00980803229022b7c80340809f7d00270c80140895a3b00002c806a138558006e169acc02da0802e9d00b47880180cb988002408284db0000f08002080097706199480b20800095142e18801208538550000cc800e081695b0003f8802e0d9074000e080501d00233080240805fc50150e8802a080fceb0002e4811a01af800288080010f080017b03b291031801ab40007e295ccc004801b274001614d94800060802dd3060f6c80b406e5ec00060800d3d0033a88062083fb0f00054480160896b8006c08000b56294c0806c3b15280002,
  0x8002f505b2fc80c208041bf0247108072079ec4001008001b101d19c800e07db3000109ce490004e47738401aa0ac140014608a02f10000ac81aa0d02a0006408001250144d88098080a2bb006e48821460834000c857e4100108080103909c7608028080078d036870800208030bf0479b4800408003f1114c548014d1882c00220869551000228802408013ff0081908008080015d080090500da01003008019150047e0807808078e5017390804009ec100044185878026a080a5fb0054ec803a02dc6000660802b5500909c8102080325d000cf0807e11c28c00183c2eec0018dca48405880803e09020fac8036096f48001a646c7c002e08025cd04456880140800985a5e200800a09cce4003804a6140022025a2800088b4498002a71414c00240803bc30003d48018c5014c000613cbd000482dd7c0000608b1c430000a4829a,
  0x800cb500119c849c080085d28ebf480ce080133701dca880c603d46c000a13f938001a060cc40004080008315429c80267c62d000040846ce70004988090080ba2b001278804837516800120804c79006f6c82168f9b0800aa04ab940076080d60300124880262ec774005e08019ed0046808032266b8400660ad4b0006c08bd84100008881ba080e197003d5c804208007c9d3ba80802608000fb080038f01675d00340800607002f1c806c08106af00393c808c0824151000d7c80401db194006c4305e4000e04403801128ab34c02540ea20c02ca080205100d988806a028d7c015208001cf023cb0803a0802f09081aec80080863bab00002c807801d7640006085a9001661dbe3c001e080c179003018802408005d100ad4080b627973c00ca080050900bc40804e478d9400260802f11000a8880480805c750020a880283000003080006586c4c9001e0802a9d0cdf1481a4,
  0x4347780002955d44003a08007270283e0811007a3000118080c06d007350807201b0cc0038080624101070c808432f6fc01d208061cd008fd0813810000116df920801808f7b130000308008080016f2ef8a080240811a250015c88006a3290400780805135019f1c8024080a03f004d6c801c01a6ac000e56e04000244ccd780006260504007808028d9006c2c80582a48e40008080024100bc0c802819088400c02149ec009e0842779000050834808028490006e083600802069000c2080d25ac75400360266900018080139d000b60801292f8240022081595b001c0880300801583015078807803d81800a208011f50890c48042080a577000d208036080b5790010ec80120800851001ad0806e080013311a0ec803a0803bb701fa408026d73b64002208018eb0590d080265f170c00220b4120005a075ec400f0080032900f3cc80bac315180026,
  0x8033c10034ec802a103128003208149f300035c803a0802479030c608132080a76500299482c429001c04a60816d170003f8801c09ed900018125580001a4a77fc001209e4073000008801808122f90017c880101e20e8006e0835a9700022c8004c1941c00b002f714001e3c0c98001e080d5fb000d3c80660800c25007d50802811c100003c080472f000ac88098080980b000718801c0801733013ce0802c02a808000a0a4124008a0804fb70095a080d8126db0034893b760002408593c30000a881b83376280036304eac0178080045d3d2c2481a002cd4400300800b8d00686c802208000fb08002510447a9003e08039910043548042080c1c3004f888004080154901a3a080386d0d30002a100a8c003c0803a6703d24c807008069b50027cc80120801a691ff3e080146d1d88004e09c964003a024e88000c080030100dc50821c08053ab00d8188300,
  0xd74c40622102390000235080c000a08000b309e328803c21a0800032081ca8d00084480120801c4b01236880b2080b0bf000b34802009bdbcb000014802a46bb00002e080118d00861c80c0080405d01755c800c53e7640002080120d0026c88004080c0130009008122088864004683f97000380854dc3000040804203e594002837611c002a0823c2d0011e8803808009710047a8800a0800fb50214d4800c080005308000a302e11d000808016b5138914875a02f14800082d1fd80010b21e380042087672900003c80300800eef0a30a4804808002ef35477480020800f5959aaf0802808002770c4d4080320e31dc00e208001070340c88002080030500832c803402ca3c0014057e0c004208005bf4168008036080803f0051d48132c4511000100800c5f4cc3b0801e085bd590000548012200000b2b56f080420801645000ad4800208000e542321880040802a8b00072080381a969000b2,
  0x8000d308004bd0138610062165b0c000406d9ec00080be367100000480160801597010ff8802608009a901225483e4025bec00e8080123108828480c808011c505e36c81385a660401ba2e3980005a7ad9e4004e01bf90009802f200004c15ed480002082e04000c3b5f6c0006081147f0026c080768b749c00183102e4007e504ca80024080008908000e502952100a808080c900531080740800b6511100880c0080161b08ea088084039a6000580800c61308c70802c0801979007d18874e08003cb0431dc80360804639001470800e9f024400160908e800ae086cd9d00002480b6080015141f500801e08062650210348066bd9718001e08050b7021af4801e759c80000a1e67ec003c08004d500426c803e080c6a1000c28802205663400020800e57023b90804014ccd0007e080071305256c800e081563d0004288010416bf800020800175028ef48210,
  0x813adb002e3c8040296bec011a080148d0685b083020801f9702083c800c04139c004c8ad494001a6e2978000604c57c0012080080502b978802e08001c91b573c80384e38ec008a083b70500008881ec0802b3306112082c8080098902907080e46278e8006c0802011007ef0800601a5bc002c09166c00465ec2000074056ff8001815d568005edab734005027de3400642f594400140800685010abc803463dcbc005013e67c001074bbfc02a609fa269000018804a080d3fd0001e480480806ee9010f1c8120080c1db00028c81ae422ce8002015f0f803c64073ec003608422710001d08040025110000c0b79a800721fc37400060a7d78007a07c8ec0028126534003205560000427f4114002801b6b4004208176cb001878805a0800b9b4344cc80540801609049d4c8036,
  0x824a250000a880a808005e7561198806208004cf057b9c80d605db58003017a408003c2c4c000012080040f027d2c805408025310049bc80262609a8003a08002d701b45c807a080083f0e3a8080700355e00014080103902b9b8801650c8a4001201c698000803e3c80082080003b08002bd20c7cd0098a19264029208000a701a04080140800a850020f8801e0800f7f03e8dc808408a297f00007c808a08003a9c80b40807606b1b400d4d621e4021c0c13040228b1481c0010080357b000d2c802a10e870000c09b4a8000c083e66300018080240807897000618804e08042f1001a3480560802cb7007390800401c2a800720807f6d0002ac800608001b105e6f8801a08208210000a480be080152500bbc883ba55c4ac001a08000b3080020b01fba1001208098a700b7a48030074f5400460804c93000a508078442320005008009f56cac00802208023330038dc8042099048004a,
  0x800b9307e3b08054808148005a080281f02135c800ab5650000060800c5b7efb94817c04f18c007c08f9d4f00002480380d2e74007c0809acf002a0c80d208061c7009738804aaa789c001808308b100089c806c08000350ee19cc0521456980008082975900039880520a214c100000c8044080025f08002a104e4e501ae910e6004aa08006d90f59f48006244140000e08b361100005c808a0802bfd0a8d10804215a38400220801931001ea8801a01a704001e080015d28931880840849ccf000370801648452400060800ac1004ba8802072e9f800c6830b04002208091f90004088104080023b006a008010184320003e081af690019dc8016080205f01e5e8803e0800821002854804670be70001aa3bfec008423a4f400b40800a7f006d7c8186080016105a98080f6080018500a64c816c0802e5b00066c8032271958038a08023e3000824809c08007c900443c8010b1ab0c002a,
  0x243408005408006fd00daa080020878b6b00008c80225e4d48004415e330000608001eb08003f101beb5004c08000c501ddb4800e0a59ff100001081da1fe5d4032a08023330043e880ca2b788c003643d868004a08045ad00046480ac080694f007254805608016f91ffdb0803a0805a9d000ccc80183a8c240030080029307fbfc805008015110030d481de08112990003f081b008042cb0040b08044dc2bf8002a01c1240066c9d41800520aa54400120800e9b003b40804e08006f1a1697c80320c47c000180804dcf007150801c08032cb000c78805631483404f60800a8505cc4080b42553d800240801b7f01d4f08038080296f0037a0800c0418180016081b6a900162c809682fc50001a74764c00180957ec0042036538001208018710378048072080008908002571801c1006409ad4c100001882b409c67cb000010810008000651b7470802c08000f1080030503d1d9000405eb900020,
  0x800eb7122268806e0222ec004029c31c00ba080ad65001698803608d084006c08037f1001dc4804a04a4b00378247d2001ba1018ec017008284c30007048010080afbb002d24807a08025310535e88040084afb10001c88006080010f0105548072080388f0388c88266080b8bd00073c80be19584000021a1314003608008f90429b08040adc5b0002a035c64000208017f30d9408800a31b4a4000808036530045ec8072085b50002405967800281eba18000c0800d1f016ec0800812d8b000120b5e5c010041253c00060a0500006208024cb008aec816c037524006c0749dc007808007c9b08a4c823a1c5138001408031c7000500802808003a10fde30802c08003d10869d8806c0293800058080045d004fb080860803235004f64806a0800295027e7080c008002ab1757d08278082d4e1000b80806a3295ec0032080771b0013d88040,
  0x800dcd007a10802c104be8000c19f84000041f3278003608004b101ca1c8048546684008608000d3026f30802a08003f10049348396080034708005090124f1000c051fb800480800da30023d881000353e8000208001a301000480460807fed000708800c0888d5f000060801202c664000c38b6740012080016101590080483869d00030909750001e080080f93033c804a080146f035cc08186080dccf0006ac8046083608f0000a88060081eeef000078806202734c002e080da77000c48824e0f1b7403c00800265021c04804c08002874379ac8036081fc630002888042113fdc0036026148007e0805cd701e924800208001a5b0568880d20fdd3c003a0800095108f6080021fe7f4002e08005cfb3b2c0800608001f708002570164dd002c154034005e0800c89359a6080084c0db000460804c070005dc801e317b08002017cdc800100a8468000c0802c570690f0806c,
  0x804c33011400802a080187105ad5c806c08015110afe54801a08001af08002e301016100ba080044f8fdcd4832e0815ddb0001b0808608f648d000044801e0801b910038a8800a089ea170000e4802c3c5b1c009c09efbc006414790c000e09d7000012080062b821b94805e0805cdd0011a0801a348dac003608055f300308080220802ddf00050480a2181848005a0801ecb00693c80f808004b1007bec805a08043e70006a081a8106b900218080dbb90010a080060878a5700002c80b237dfd0005c01a9f8002e0812d870001a480180800481004af480060804445001fe080022693ec002886724c006e5290f000d0099ed0011c8717a80166080052700daf480500559cc004e0822981000230818a2b338c00f00954d2d000024801408055790003dc8030080082100dd5c801ebfeeb8000a18a2e4004208006df056700802c0ac9243000008842c1166b0007c080446f009e288054,
  0x49839803fc09a82d700001080b487e0680004899e80000608006df002b44800608012b900412880cc080007fb265f080060390e4005002d26c001c080358f00059480180802a010019a4802a1977180038041fc80004080220f000930801e08008ad25b21c806c080376100720c807e08029d70022e0801e09e574000e0803b81003d78801c080335f04623080180828b2f000060801e080010d4da72c800e05546800b80f8ec8001a0803dab00b60c8028d8d89c004808003d10c293480840f5034004208019ed0227e880fe055f340058214404006808083210003748072784318000a080d03300206481b808004cd0a8c7c80dc2f886c00c2081773b000bd8816036da2803bc080795d008b60801e08011a5006af4806408001fd009d448008082d16f000214800608c15b9000040802e0800869005ab480d2080002508000677ac4c100665ccd3c007402095c0018500ecc002e,
  0x80246b0111188014080063d74e900807016c1a0000806c6d0005e21c9b400de08009a301e1f8827cda8c20000e0b16dc000a08148a30003f08006511b0c00323000002080003bc901a9400408012df001f98801a08a668d0000648054080c4f1000ddc80be0800de70499e08050080157f001100803601d674000a0800061054a8080d4080249b00eee8803c685f600004080510d01339880864c84c400b820748c003e095210d000020825201f9e4022c068f0401020800f53001020805c4fd368006c08003cb068050800a01caf4006c0801df900684c80b6081205b001ef8807801f0e801ba70d664002c9359d40004080dc7b002fdc801e081593b001bd8800608002dd00c45c805630ea40000604153c001603ba180042236994000e105358018c080004f4323708022acb2f400060286800084082457d00061880320a2f5230000148216,
  0x8001a5080035500953900967fe8ec00220800095080037302abb90086393a84001608aa20003c0814ebb00070880ea081073f0002f4801429c3440078b21a2c005a0800a8100bfc882ac080a529000d108070080048104515080de0800907001c14802408049e70056dc8038080ac4500034c802e053ac00030080565d0008a0802459c7d8006c0bb14000200c5c00001e0801837237e84802806f174007408000e502056c80189be07c013008000a780469c811c080862f0007c482f408d35c0018149e3c000a082146f000d088168029c58004474a7c000540313b8000408085f9008010803608031430025ec806c033c0c0002382028005a1e1c0400de0806a69000878818670217c012a08035ef002dd8801a1000049049754804c2e98240006151da0002a112374001e719790003e01f3cc004c17532c01a40802777001fa480c6,
  0x800b9b0a0104808a0800b5d025e3080060800425045474808a080063d3d4610800c1adcd8001a052abc00046dd874001808063c1002d6c800630cfc0003653076c005c08152e100017c805a08042e302e88880281a01a800180800949074d7880ea0d8e34004a0800d69008a80836487ecb800180803e77000918803c0801e6d01ed50808c0800427980cf8818c080275305dca08366089cf3d0000dc807098c964000c080614b001a94801e08005a7032ca08024085f98001e080046900f4ec8036084cadd00003080061bcbdc00d408014e300101c80600894f970000ac80107853dc000660ff90002c04a828002e080038b11e20c808001a4ac01b456004c011402871c00e41ca3dc0068080029500d834801e080078b0034b880520a8bd0d00000c800e080080f00cec880820d64f400b4035cac008c08016e101a1ec80ac080033708003e501a00500a8080785300494481e2,
  0x80018d10568080f4081626b002d18813a080cd25000c8c802a04a29001480800acf04be408042080b281000594801a072d58001e080004308000f120da65001c08003f508005e7008acd00200800fe913be74802a080049d11c4808106144744001a08003fb005140803a5f7c54000c9803dc0054080100f0013bc80800805bc90252ac802a6cf57800a8080189d048d4880d0a9e0480030024858002c0826645000130800c825c2800ea08017ff00499c80c401b36c00181ef264002a08000172396288054080aca9000630808601b37c00ea0801ab100707085ca080a55300068c802208df8cb00001880240806dcf0008d0803c0800c89006618801a08130cf0010f4800a100008906351080020801885060afc80100803c350008dc803e02cc90001602279402060824ac90007a8808a081abeb0000a4801e08bd9b300003880a645fa5c002404c554003c0800097274c8c800834a12c002a6994e8000a,
  0x92a771000018802a08016d9001614801208004c157978080060819b790001ec800c082d41b0000b48018023b8c002601ce20000a11595c00140800aed009034808a080ab9d004790809a03057c008614ea30006426e4e8003e4c331c00220802b4b000df8805608fef810000148016080481d023bb080121ac73c00021c4b5800640808e8d012600826c08001c902426883fc0a883000b20800e211ea5b4807808003b9008bec808c08008e9b4ef9c80120807f63001120803c0b9608001e8ffbcc00160648c00026146044005e0803a51003078809e08149590028dc8046080095560f45080360361d4001e100b4800cc0800239039570803e08fd2c00160801d7d01cff880840c96000038080316d0160d080160813af30017f4801208003d1013ec0803608008c301ab2c807e0bbb4800b6035d4c0166080151100a6e0801e59fde400f0080361101953c8302,
  0x385f780354080013917c5f08004174588001808993a1000048802403f51000080833ceb000680801608083dd0081e48038080e7550074cc802208017d50011a08018881310002a0800071427d7c8030218d84066e080022dcf75e0809c08005fb29240880520804ed100039c80125a58200002981a3c007e37592000543ce6a800341462b00008082840008e080177b128094800808001910800617019ebd000a0800409026580803c0800a310186a8805a0b07e4005a191b20002ab5959c002608000890c550080b22464a40054200f4c004208008a5058e30801201d5a4000e7800b001140801fbb07f9a880840806d31016d0087da0826ab90003ac80040807b2b00084c801e0800161049ff880f62d06cc005c6820fc003a08008e1006090800808018b901186080063b5f94005816efb4006c0800b1b42a02c80180801fe10fd56c80061e98d0000c,
  0x33e600018080187f0136d080ca080435705429481ac48120400a00800f2500395480120801085001860808a0e2a94009608007db001ce081aa080046900a19483a80800455003354803008005a7002a24806805883400f6023260003c0805213000508801ea873dc001608001370164408018082a5f900027080bc0800133080021d00c549011e0800f4300f7a4801408027b3000ac4803c021f7c00340800b3f0596648002080a5f700257080124156f400280800a9300a8fc805019c0e40156881750004208004070800565009b45001008005cb061d7c8054080023b04de8c8020080100f02d67c80220800fbb002640807408005510cd8e88028295ab8000e08002cf102344809c6b2d44001c7d6814003e08022e500280080280800649b1e310806c95bc38006e0806f7d000b24802408033fd0004cc8024b8cc840004082191300066c80ec080025f00a0b48142672a68005c083e3dd000350805a1298bc0072,
  0x580e8000c0804025000e8080160523d4003834ab8400761b2028007a229e1c001209f260004c08002831a7888805a080263b020e7482700332f4043e1c8708015209bc0c001c081432700378c80540ceeec00120801df916e7b080020360bc0006080016f08003b3022d81001801bdd0003c08448070001a8800a050bd400d208002bd03f7e080800817d4700016080d008000430800059079681003c1de638001408014e307a260803408008dd001cf880380be1d8004225f8bc004208001cd080059300dc0100464f26e4011a080004f29484080d4439a7800100826a8f000078806e030214000c0800e5d0035ec857008001eb07e904805a080541100647080102852d000180802e9d0365a0804250c454002a081c6450003188008c4b7880022708e9400780801dc51b90fc800e11de48008e05afb400260800b2907c9008006861d9c00ea,
  0x825429000f7880180878ef30000a883020801d4100406c80720801025004f908024080aaef0006e8807e0802905009bb4806408009a9001e3c805408043270047ac801e08012b918c0c080060802f4b00074480860800199690428804217f35401f802e3f4021a080206903ab00801a1f411c00220800ef900c8888012080004923b824800208035c30065608006080179b0023ec8016dbed1800485fbe4800300800373006e288036027324006c080008b1cf4acc09c0801a3f000c84802008003fd00a924824c0800dd345c3d480d8023f2c01de29bc6800c62752a4000cc26c4c00120802d1f000a508018080016108002e3050b81003822b370013ea7a334028e1c4c68012a08008ad03d5cc801e08000d308004e10254b9002c082e663000770800408337a9000048805c1408700004080c89300394880182ad27800020800955b86d5c803a08001a50743a0802a073dac015291c958003408011390dd7c08014,
  0x6372840044a807e400a0080443b043f74800208094c300f6e0801c08002931481288060083207500004880502319880054080f60b0045e0802a080211300314c801c08356db00006c801e01b1c80048c65598008c080008b024d10805208003fd0b9dcc80ec080033500fe0c81f01495bc024c224bd400021d42d800180805701003f588064080c49d003300801a0800bc3001dbc806c7071d4000c080e7dd0003148006080a7fb001310800a0ceff400660811117000ab0828828a0a003b4080003d0d687880020594ac001608078850019088006080145900129c80240d2f9c001417716c00220803a1f000768802008054a90014c880180801271007838805e3cde0c003ed174a0003c08bb47500002880d20250e400787db0cc001208006df0034f0809c0e1868004208068d700c094804e08083d50114988060d41bc8005a0446e4008208017090056a0818c,
  0xbff38002808006ad018888803c5793300066080006b0682bc804a08000a31ba1f080040804bf103664880500805111000ab880ac08049b5020c7080720a2ec400660295e0004a080134501196c82880822b11000074815069ba5c027c08058ab003524808808005150202ec8012259050005aca131c003621795000a80800011396c00c06c084cee5000108803e0800a9709103c80eead6850002c2b57d800640800f29001a10803008082df007e9080a80800a21004200800e05af5c003a0800815005550801e1fb2c40018082fb0f00048c807e0801d530007f88032080024b0284748126080013d00c808801c084ad190001208024080006d08000b59cc109000e06fa6c001e08084cd006880801035d960001e03cef4001a522370008808005fb66e5e084e008097d300bee0802c08718df00006881ba082d8e900009c806e0cd4080010642a0800145721500046080e521000e4c821c,
  0x1c8d0000a3000240006080de3d002f70805408059db005508800e080a421003d3c80100f9714001801b05400c008038c9001104803c0a1cb4b00000c8060037794002a0336f00006786a74001414bbf400546a1b4c004603e59800120800a759ce49c802a0202500098080045d099740800406c1680056080136d0018dc817abf741800de080009508007c3020b9d02ee01d0800060080014b306c40803a03a68c006808680c03c6080122300ad5080160802fab056004800808066d100082c80042d750c000602022000ea0801247001c44800c0806a0701344c8008080d20d00027480100259bc00420800049080013742a5010018a04310002c08002ab0a2538800c080095f007ca08010122640004810fcb0004e06eba40012080009705cf1080180802ba50420c0805a0800eb1017574807a6d6198001c10000294954e0801208022bd014b2c8002,
  0x53cb8000e08043b5039f64802802dccc000c0e103c00185ed04c003c3613a400260815e510001108016050f1c0006080008325eb5880960803037005154806e080029500c7108004029118003211c5dc000608000bf06e61880180800dc7005518802e0a8264003e08fa20b000010803a30654c001e08004cf03b10080120344dc008c26d08c084008005270a69b481180802db30ac1ac804e01a9880032081960f001094800608007f7001da88024064b400022069f84002408004a302dec48018080794b00044480060806fa3001428800e534d0c000a043ba80026081adc70000ec8028080125f0b4d2c8012080052f036588808c080015b367090801c0800a630806b8800c08012710014a0800e08001fd0800281051afd00940800971048a1480c812447400120ba8d8013ecb18a4016e287dd0006008057e5000cd082ee4e2bf4039c080364d000aac8036,
  0x4ec70007208021e5000a1c8124bf8d4c004a5da6f000ca084bbab00003c8012083db9d0000a8802ccdebe0003c080144500170880120800b1b28542480820c82800062080049d004034801810e4540078081023b00248c801c08001cf0f3cb4802c08007ed003e0c809408019790171cc806608008e9008e988054087a78500003081e654ae3c00e409bfb2100000c843e08003f1061b6080200efba0000c08000ef0179c8801e085df050000ec801e080130d004630800a080521500b424806c2ecf5c002603fdd800ea309a4c004e08003fb02168880546cfbc0004e080ba53001bc48010033b7c0146b6ebc8003c100003b46f880800405d7f8005c081c40005a233c140018082c7550000c4802e0801ff3136c80802608001e708f18c805e08002b317c8f880140802861000890800a09aa0400b00473540270c1200401726aa14802f00958d80028,
  0x808eeb008638800c057b80000c0802c350256888012081039900073c806605229800282b8fd801149e5200005008008cb0128e0800a0a9f74001808037f7000eac802608082b5000710808208073f300033c811408002a5794b14803e080085f36c4788054080560f019580811808008f50d3890800e08056d50014a480063e2a780006081056b000424801c08003cb995e5c8266084d0b10003b88060082741500021880041b4a10028808002b3122dc0817408378fd000498803e881a34007e325960012c0925b0f000028803653e4e4002e080002b17afc08014080179b095f388004080014b018d50805408066890024d8804a05749c008402cd04007ed0403000a80337000004080049323cfe8803808111d3000ad8803c6825b0001072291000900801a690008d08018080006b35fe208224272338006c5a3f800196081c5c7000444819a080055102a6a08010080075101d1008008,
  0x800a8b19f99c83161103a000aa0613b4007808002ef0343b48058080108700117c801a01a3c8005a0800f5900a4cc804e080033739ef08803ac5862c0020ad5e040016080581500184880120802b990042b480380803f5f00c9c48006054ba80010080d2830033188014535160003a05307c00360800335067c8080240801b5506f6488002080fc01000fdc808a082aa9100026080660800a3905b2d48174080044f0090bc80468ed5e0012e0b50c405a00804429006c04801c120c0c00120803f67030d68800c08376790000908008051040003a10a604000e02a5b0004c0532680054080012500eeb0800808000590452e080280800ae7596af0800c045dc8002a04085400c80801727025664804208000895e9070800a080006d04a2a480081c7e1c000408003f527fad4800c01ed14008c080a9a3000164804004c9d4005a237d8006560800013080028d4382e5001e,
  0x804483000db080080800a7b6f5ea080120807a0f0001dc80040f525c001e0800527003e28807ec9aca400424c00f8005006ad08007c0802e33087360801808014e7000f90804e08016bd007e5480b6050a68005214574c024e0235e800b4463600001c081c4a100013880140800fd33130608042080576100406c800a1ca238000208017e1014c44808212c000000c083bd4f0005e880060b844c00b422988400782f2e6c024e080549d0036e88196c12eac01d408677470000cc8008368a44001208008bd021ee080780b6630007c0800ae50072188002059aa4003c0b104c001c0800b9302748c807e42b178002c08093d7000590800a0299c4006c08d1b0300003c802a08006a30079b0801411b888000a080363b00252c805603cef8003c01ea3000ae08019b507fc94825008000c108000e548c15d006c0809bb7001d1c80269e219002b2,
  0x804d0f028538802e1fb7740018080015100f9548018a2846c000e9f848005926c2dcc002a086ad8019e0801eef00090c809e080031db3ccb0801e0254ec005acabd60003008003c701e8c0806c60152800e20352d4006e08022750046b880780804067002048806a0fbf0400488386d40002081468d000130807e01e794000a17052000020801bbf0132d4803402a5c40006080009d8c7cd8802a80db4c013e07933800800804fa501757880f0049738011e6a152c02a6080022d080060700f6f1004e081cfdb0010a480e60347d8000a06a3ec000e023d0800a8080354101c448813610959c026082a17c0022080b6a5001cc8802cdb53000022080040f326904807a0803805004bf8800408032c900d14080320809f6d00052480222e1ec80062082f65d000424802a080ba2b00020080a208016550ac22c80c609288670000108460,
  0x2702e00040080017b02f160849a080072791131481ce080059500f890806402c1a80114948720002a082abdb00024c801e0803cd100cbd0800c6a90f800066c4bfc006c080108507e3e4801e08168d9000678803e9e690c001e080024b0721a0800c3c89180016080385303a74c803008002bd03288c80385f7f34004802e0540064080e6e300396c806208141070003108022390654001402f284003a0800089079d10800208545ff000374801008034bb000bac80860800751007960804e08bfef700001480169d37280012363e04002a080883700f720817a14706c00180c2c3400a8080373f00a46480740815cad000ebc8160081ee0900021c803ec6639800f60653fc00d80806bef001624803a0801d4b0114488062080008b08001d301f8c5014871c1e4003812557c0030080b9e7002f2c8058083d47b00030c801e080115f039738804e0800f5904b2dc80065023800014,
  0x8058a3009c30802c08005c9003b18807e49e944005808000e502b0ec800c0801247001434802408012b5089364802007df54018c0849c1f00009481c65a6c1800080800f4d21ac28804eb755940018080d3b100097c804c0800419006c248018080092f004dac80840800b9b00257480260800265013550804808004eb488740807c1a12b8005401bba00030081c9c9000b40805c08005a78746888210200d28023408001b147f480805885b1b000e6be22140294171724002e085050100018080420969bc700000c8080020c3c002e0800b993587a0802a08c334004e08003ad0ce1908072080019161538480020821f73000d78804603216c004221f8b8000eb817040006080a83b0037f08052034674007e080221b000d50800e9e10d40046085dd67000048806603891c00300d8bc400b40cba54016e0801ad5008ec8801427ed10001e080092b237b24802a,
  0x804d1b005a6080b62c9a1c006a08048e5002b20804a080268f04e40c842c09110c0006100001358ed58800a080642b000b4c801e9273d8000e080011b08001fd10fcb5003401f314001e111978007e080259f018f2480860802f410040f0804e0800509007564804c08013f3000c5480420a603800261b5bb40052081b65f0001f880721a9a24000c080020b06848480500fabf400dc27971400ae3d0a580044080a0df00ef90803402620800c808138a700092880b20642b4021208010f1001210802886136000421460640002080003d08001eb14f0790136083154d0005dc8054080bc83000abc801e226368002c080041b1a56f081561a96a4009007d20c003a0800329037bf08098128200025c08000e5068478801401e4a00054080253d06c718801c080010d0918c080302cc2e0002c0801565012d28809c02e51000a608037df01ce848222080003b2709c08018,
  0xc916d1000004802e080011b08001af0e9ec900a8364e18002406372000020811b5500024480a04a633400080487ac0016148f20004a042ac400280c84540008080bb9700065c803a325ed8004e9644c40018089187d000024803c81af8c0066838c08004252fbfc003e9f9568006453ce2001e808007553ea350827a47ae940456acec90000641f154000e08019b10105f8800608f3073000014800a080044f005208803e07ba24007808002ef05af048012080348b01b4b8801c08003b90065a0802c267808001c0800337026610803608007d31d133c808052876400527f8300007e0804289001cd480780f47f4002c080a7ed00047c804c64b48c002a023df00012085969f00003c80140f9b3c001c0e88e400ec08002a102e654809c0934f4700001480fa08581801b20828e2f00036480a80803095012d1c80fa,
  0x7b30d40060aa531c003c08006a113e4b480100c207c00a470023400461f0218007222bccc000609b71800146056200028080112d029eb080600800a1f00549080143e6518001054274800260c69fbb00000480660800c917b70f0802808004eb42a8608188082e349000970822e08013ff383114801ecc36e8032a0803e05000eec830007e52400700802ce9000ec4801202f2e0001a06e6e4000a0800f172a1e488006051cfc005a12b6280012d0b444003604cae8006e0db4c4004c57a1f4001a080033b0058608004080782b0004f8802a08000a303366c8002382b8000a84080d0000c08079c90033c8800a0883c95000054801a08078fb0074f080f60808687003334809a08027b30025b0809608011f5012e0485a208002653e42c080ea1e764c00280980e7b00000c801ed9e420002c08009a9004e8880100801b2f005bc8804a,
  0x20000050800049b224b1001408418cd0001b8801e080005908001330634ad002a0802983054968800a0800f4f05181c807408014b7103f34800a08047170008588032081e817000314804c677afc003c080025f091bfc801438018c0022455ef800360801d690009fc803e0800059080008902a3410036080307901b9c4855208004934628f0812c7740e8001c08dba000541398a8002008002f90273288054081a05f0004d08072352e8c002808001b701d19c8002434cd800584b0fd800840be1a0014619279c00360800b2d0357f8800a080019901d07c802408019b1000d5c80cc0a0044100000c80140d42f40022080e3230024a8802c2cce9000240a835b5000008805e08005991078ec8098129b2c0012090938001c1cd9a001927946dc0690080156b01b0cc806e08089db0007c0801609330c0006a11cd8004a0b8b85900000480100800a8500774c80864b134800100808a6d00a0c88002,
  0x34d0400420801a7d0025c8801209912c005002b7e4001e0806d2500d3288034080026508a7808050062360013c0800a3100403880186dc3f80096751eb4000e08f858b000010802a08007db001f7c80180587740054026c9c027664e27803f403b1f000fc08017ff001728801e044424000c8dd73400260f01d8013e08009c703929c80d20800e75036bc8801c08078e500f300801a080031d0800455004ab500581fed74000203f05800ea23294c002e080e14f000828804e08027d10073d480502b6d74001615be80002c028dc8007c0c62100024080392f002fb88054080033b1461c08012080066500594c807a08289f9000c3882440803037012120800c0866e8001a08009d903d5a48054080269b00124480b8083fd3f00006c82ea080150b052e8883700668b800180804f4900f8b88038080072700e57880100801db7046a2880081e1a480034,
  0x80417b03532480b4080094d011fd480a60800a3900d15881647caa2002983dc230001401f3280034080253d00276080360802d3b001dac8006080222101de988044080bc450003e0801e08d67c00be080018d07858880680e9b7802e6082c845000234801a11c3a800180876c310000f880280806c8f000b588042080fda90007bc808ad176c0002a0805f650068c4806808017b301870c803092fd1401a208001c905791881d00803fcd01d8788078317528005e080135d000c54802a08001910470b8800c08001b745e040801e0805bb102a56481b80805a3b0007f4801653e4e8003616c46400143351340004080016f21321c80440800dff1902bc807c03b85c0092190e380190059628042c0801d4100d5f080680800a13003be080241224b8002a0bb33c00480806c7300577480820800a8b0051f080a8080003d0556e0804a080068304d114801c12aa6400140800a3d04f49c8100,
  0x80183b00d8608024060168000c0ce040005c705a480030080469d00089880480800d2b05dff881f0086bcd500013882a008a2c7f00007880fe08009ad003704806c09b92c02b0054dbc0072039420001e11b47c0060080008308005b3056d9d001216e6c00038023a70004e0800b6501f27c800c08cde7700004c80460929d0006808004b100cac080de082946700071c801c0808f830014ac80020802327000848801608000976122c4806208001b108004eb01b14900c60800d870ecb0485a40fa3740042074e80003c01a35800c21c5164002a53a6d000cc081610b002d988022d4352c002408002230c9e3480b00927c9100001c80c62c1e20001608009fd13dc6480560cee28001c0805227001ad080140812dcd0000f8801808000652bcf888012080edf7000154800a19a280001e0941c400180801345064ee480080800a63025e5c801608009f7006ee8802608010871868e48078,
  0x801c27001d30821008150a70001f0800a8f88b4004807d9940036080157f009e40803ca0c4e8008408008231da9c08084080fbc30040088168295368000225e82c001e082941f0000e8803a081f1a700015c806e0827680064106dd0001408220ed00014881747cfc00006a08007270b1b3480aa54d058019008054fd0025088080081e8b3000538806a02307c004210ad60000814ed500006cb9f9c009608016f700762880040e3a90001a0ab5b400dcc01434000e080118136b2b8804018ccd802e408004450800455005541008808004810214b0844c083c3cb00017880060810ad70003a48094b47d34002662b768007030b6e800d40800805004090802404cb080012082a34d000a4c8060080018d1eebcc801e0c3bc8004608003cb0e6a54801a10c2c8003a0801c13018fe4800c254784003c080035900dfd48072aeff000030,
  0x12a50c003c0396fc003216cf880054081c06d0000e0806408001c9035f288080080153d007808806403333000f80800f0d0042e0803a080a141000a5c801408008710b041c8016080033b55e588803009e4ad5000018802c08029c3002fe0804808440a10000708178080433900ae60802c080006508004bd02f90901087b37280246080077300ed1c80cc968284000608096c10005c8817e080366b005db4800808013271cc21c8052089507d0000188032084244500046c8042080124100269080dc2edd48007801d2380006114f3c004e047e2000249a9d5800780800c0702f3b88002072e0c009608016d90011088076220e54002a080007f8b5c188020035ee803c0021668001c08022030a758080440803bc300a5388024080877f007750800408005d1bef068802066f1e80084080112d17b720800a948f3c008a0800047882228801211b9ec004208062a501f410803627dc2c001a,
  0x800655460e28814e04d034000c1c4f94000c080254f0016a480fc08159cb0002f4800e0dd55800ca10000710558fc806e2fcf38003409dfe0003e080035b0338a48030c2e6fc00826dc5c0006c0803e090018d8811c08006d90064d0818c08041770003e88202081249100195c80a4080156b01f78c81749fd0e4001c3b415c00320428a8011e080184d00108c811c08002b300b444801e080098f002f38801608023a701889480620800d85025c18809657ef6c002a080f2090010188046080ff9d00029480620801369001738803408150910000f080300801675059d90805408006c506802880480800511156a6880500825b13000ba8801c399f0000200704c0000456116800540800b5100ac50803004e1b0003c3eafa8006e1f9ba400700800151020b8c806c08028bd000ec4800208f024100002080343369a8008c080fccd0003a0832e089424034e080e2190073088042,
  0x835d89000178801c25a940009001fb600012081b14900053482f0080955700023c800405133c0032080303b017fb0800a081b4070009e480f2087f92d0001188288036328024a08001b102ae4c801e08008ad132af8803208002ab04ecd4800408009a34fdde480200800371023c6c800c08041f30098fc80420801a05009df080ae7db04c00e40821be10012d4802a080287500f5188034080055710689080241d7798001e0800b9b003e1c8032080673100200880180632d800360801ca3001654804603de6000d80822dcf000330802401f7e8007a08055670176d4801c080312d00083480123a9068005c02a3a0001608021d7011ebc805c01f03c008823a9240096080143b2b6b0080980802bbd001b5080781bd42005aa0334ec0050080902300aaa4804e0883467000050801e080050909e7148028080007f08001eb31c9150062156500009a0804021000c0c801e080009702c9d080029325f4005a,
  0x801b3b03609c811c084cfe100019c843e0524180048250b0800b22cdbac0014083cf670000dc80360b39800042081f74004e88e760000a08000ad08003fb08e62d000c0800059080010702cf4d0002080189b016ab08010ad1db000241c0ed8008c6a9ed0002e03f444011008024df0b2f948106080008301d058803625e6fc011a229bd80090080d8a100010880260b4904002e0a0a40001a0806aa300055480280db30c0558081123900018c8030080295d001d4c802c080c3d100038c80960802a97004468803a043c440050aa3b7c001e08015370072988048080746b003f288006090f69f000014809608000b58673b0807615b94c005608fde80018080035f05d088800601f904004259d05800cc080065b02926080220920640060291cb4003808001d308003c700f605001e08683f50000508048a85320000608001e73cb18c802a0801c331414008084,
  0x8005fb1a84a08056080163300ccec80be0800713035b3880082517b8001e67966c001e0800d2d74a4d0805a0c7b940004cce07c0048080b7290043a480b44204bc015c08007cd178adc8032091e20005a08d67400280834cfd0006fc803208042c50009b880b2080005303bfc4802a0806a37000a80803edaa0740180177fec02bc0359ac0006080014b058680806265f1f40084080042d05b42480ea6ceae0023a0805c0501a08c80600c4e1c00d808034e1024f7c80760801dd7008eb08066080035500e13c806c08073e70010d480840802cb705a99c803220000050800067a8a0010028511e900018080114514b08080a80800b7b12b9d080206043d00022080017f0235bc80180803be30013a4805a082a7fd0009a880b4080326b00fba0806208036af0063ec81120805f800540800d790021f08020638e9000220800ce3001e9c803208157a5000268807c01c710005a08e340100006c80c0,
  0x86004700005480380c845c0004072c6c001e85488000140800b3f00b3f8801c08008595adf2080127373c40078087f7cf00006c80180224640032bdf928017203273c00380874ce10001c480160800481016c3881ee087cec03f6083a1870000b08004082de110001f8804808013ff01b9488024486ed00030268290002c080220302a3f8800ab99b74000c08003b300fc0c801a0727180012128ac4002e0800dd300127880cc0803b1b001aa080d408034690119188130080026901747880180bda9800144393c000242a1bf80006080020b00b02c803a6e5c38009210a68c0078960874024c0806efb007a2c801c521a0c00360802831000a0880360d5c84000603657000903053d00066080de5b00012c81100800a671ce574806a080065b0d1610810a7dab6c030a0800be90037988048262908001a08007f71ab9548022,
  0x81833d00244080fa232c7404b808d6ccd00004c80705d38c4000e2170600040080095f22dfa0806804c6f000060eeb1c000403c0fc0020080079f02a3ec80360801279372370828c080016702c538802008101f9005308803408050fb015f3080860bc073d000004802a081645d002710801804a50000b8084690001808000a73af860800c080da1d00361880c623fd6c0006080e7cd0026d0800e046484001210bfd0005808001852172c080680817b390008b08012561d640048c8e0e4035408004bd2093548168088487500002c800456d594001404fa44007e080018500fec8802808210df0000a880060800151042b1c800c91bd8c0078865764003073a2bc01b8372db400d242c5c002ce054054000c05fb2c00480806367026e7480380802a7302474c80040803029083f4c80d20800b890e4d20808a08011e7004434800808013af0015d48004,
  0x28aea8005808005fb03f7088272021ba4003c08f0b4000c0971bb7000014802208f93a7000030801e0277bc002402ebe400080889cf300001c800a310de8001808005ad06dc98809678b3f4001a022d98000c08000b308000bf2aa8a1001c1878a8005c7e5bd00022099d8c00b0080048100e894809a080011501d0e8803808001c15ffca8807601a97c00c845fdfc0286080538f001b6080ce080210d0010f48018082094700098c803c08089c30040dc82220800281b6c128805a0802dd300085c80220807a69009360807e27c1bc0048083a13b0000fc800c080068301a4cc801e080004304e180803c6147a8003008000c70188b88012080dc0d00120c8012cf94e0001a11ee44006a08002510281b8802c0803079007100803a1d4aa4013408014bd0013248022b242e0003c0800a81087d6880aa0827be300005c80280801ca3006a1480080800283013f94800a0800329010e608170,
  0x85283500032c84e4115224002629c8d8002a1a593c00460801f7b08dc4880502bdc48001c01a670002408002950aace88008080380b0103a880463b958c003809a0af500001c800aab1518005c075e90001c033528000c08c64000120805a0100e1848014911ad40040483c0c00202321bc00760802c9f002988814c080051b06b3b080f0080468b000850852648a8fc00326d7b60001008003730079808006837aec00625f1af00010080076d007a7080420803ee7006f9c80b454f12c0152a65700004207c594000c080833500076c80160828b17000df880300831e41000078800e10235c0004310c5c009808725a5000104800c1a7a9c00060828e000708a4080003208cb54017e08005b30085e0801e080984100d80c806e08acf80088094696500001880f0081eb7d000a08832a08000c53254ac8236,
  0x807f1300087080da139054070008007b5015cfc8080080618b00058480100802ac50a175480060be5f0003e718b8c000c080245f00164c805e149940005c08030550075088004080008b91a1008014080665b001a98803a0615b400120825667000b40803201dfec004e1546c0000a080652f01428c800c0806d3f002cc48002080046903ac30801e08014450e1bd48060080004906538480ae07bbc800a62968d4003e0800e270014f0846208138cd000b5c83840807ded00194c800a2895900008077b0000160802a1309f9cc80420482d0005c38f01800484976d80016081c4a700024c809008058b5006d14807264f2480026069b540016219ae00024081f3b100031880061e29ac001208000c1080016f09a1890026d0c424003426ba9400062032380066427b9c000808009fd7ff804802413c844001cd0b00c01740348cc0374,
  0x3c74cc000438d504001206a1b8006c0800fb53c6360803008111e5004e00802008005810053c080fa37b144000808018670d769c80100801e6d00ff9c80a401d1bc003c080d2610001dc804c1a6f4c00242278ec00e40823f6f0000cc809809561400a825af74026237f8f000320807aed00ff1c802a0800fbb07c17880d2202de4002a0800eef0013c0801609a8c7300000c80360800af300df38800206adec008a4013b00010787a10002408025430650b880da15d9c4024a1979a0000802b510006c0a05c8001e080130700f3d48064113154000c0801127033924802a08011ef1850b88038359378004809c573f000008802808001b1080051501468900f003c13800d8085e073000108802a08015bb010fa48068ad9bdc003a080469d01c3508008080005908004eb02bc0100360800239265474803a08011e7003c6080481b72f00072080d60300081c80de,
  0x8003771ad30080268aacb400b81a220c0024b6a594005a072678003e05bbf4000608000b51433c08040080089f050f4080481bfe700012080283d00e10c802a09ae18018c01b12003ae08002d7006ad4844a0eec50005009e11000520289a4000809cf96f000014804e08003052abe40800602c98c005a08033350060808024a342d8004808131150002d8800c25559000123075940034a6896c00620845f9b000040802402067800049d58d00020cf8290000a08fa3c000604b2d000080822c61000080805e0800aed08f13c80120259e000900801f4902d480802c0626a800780804643005098806a08a08d1000024804e5511180218083fc970002188010b6c988011609010e100002c823a08012af0a613882b00afc0800205520680076048abc0026121d00000a080097120ce1481c4,
  0xb4b144003c08095e900044c800a08015b505efb086128ee8dc03c017892c001a85b998000a25c0ec00025b0a60000c0861a1b000268801c08026d50770708014081762d000178802a06f37c001c080121f0027e4806c0567fc004a02f5f0002808058a90029a08014065168004e1dcaac004208003a100597880480809080082080059f09da94803202c920000a080486b0003fc804a53d788001208010a510d14c800604d6a80024080dc39001700801c0285d8007e084441f000504801a080335b020038801e03a90c01b4080075703b31c833208001f34c8550826e20c664000c0ea9e4000804432c003c080287500a03c802a080007f048f4080960cd024001608021af00820881160800ae7030f64802a08018b91f17f8807c0800047036630806012c9900044b4eca80034197640001808005a7061bf080480802cff0b0b8080c0,
  0x8a21af0000588382080160f127cbc80c608001f3080040901da790038080007f8e7cc8800608015250159648046080276b000780803008000971173608006080100f4b207c802408007554ea50c8062042b180022068c34001e08003ad0193c8802410000172aec4080b6080455300071c8054080c56b000134801c08209dd00024c808008009071cff0c809003afb40028081cdf3001344812208002b3046540803c9ddaf800c6025dcc022e08003fb5721a081ba06db6c001e192090000c08012470011e880cc08000b304938080ea6c0cfc031407b50c00d6038aa8001825b4680020096f2800340a3500000801f0900004080296f001e18806009cf1800088c68b80082aa7c3c001803921c003e0810c670025188012080042700e93c805a0805471011230807e0811f33000c4c800c08011a50236cc802a0800eed09fb98803c080017500e23080420800dbd008a04803c0800161146f14800c,
  0xba5d0001a0815d9d000c04800a08000a303c4f8801a0805ddd00026c803c0800b650af60480d61ca370000e0802cdb001264802a080433300b1808040080001708002c50f240100300803d1f000c608062062e6c003617d830007e08075d90006f48294080017f0177dc8052bea5380008bce418005826b0c800725379fc001208000e30800233018061014c025528002e30d0bc005406bebc002a08016b5000f90805a91235400322fd148003c080052f0800623005ea100040858aa50000a880ae8c40fc003808166e1000d6480dc1917cc006008007372f85e481f804d55c00ba0801dc505c1908080326f50000608002b312650c805a08f6157000010804009891000380800b6f111800807c0f3888001e0800c310017c4801e44fe50000c0ec538006e02ba6c0010080add1000e4c80440808dc50001fc8066050de800540809e47000380811e081a8690016448296,
  0x8003350692c0800c08063e9001bf8800a0809127002e2c809809d7a400d208000df01ad4082a4080083301390881a66e3e1c000a08009c71749188002080052f2bf18c801c080013d01ea8c800c0b03340012104be0006608000fb0c8ae4804e0c78a8003c08010bb007440803261f90400580292a40042080023302431880443492e0002e0807d59000d74807408000ef031bd48024c4131400661990e8002808000e91a2668801403f490005a04c0c403f008267ef0000dc808e080130d0335a0803e0800fd10ad864803c1f2fc4002e080012503273080020822aa70005ec800a195a980024035df000841d29c8011610001070147ac83b21131480018080009d08002090f32e9001e080010dcf24b48098153a4c004608000672a1e30801e080143307bcb4800e080690d002ee880360800305677cb4800a0800cb50f4f0880480827c2b00007881d03ce45800300438f8031c,
  0x80296504a0a880063924d4003a0800581019338803c08003b300a0808048026070008c080016f044e5880580805e3900c1f8800e36053c0052088c9f30000a8802c0802ee70059908154afb9a801821aebd4004c39579c0018419eec00d203034801ac08043af03a5e080a8080042500389080724e9adc037e094678b00001080106612300006082885f000bf4801808d0c9f0000548080390b8c004e145f28000a825ec4003c125d540012c18a38000208008330136b48016080061103aa888008858338003408004ff049fe0807405dc0800f0080595d008d58843208002d7067e34802e0800e1d125ce8803c080018d08002410580e10006080357b04625480120804a8f0093f080e408005cf0183a8800225111c00100802485000c24802a1000007598cb08036a7b6a400ec0809aeb0011e4804e0802329002db080a0080151f0391b08200c607f000167c5f0c0092,
  0x229a440054021bcc009a08088ed000228804808537770000a8812608017770186cc8042080e6f3000fa880561474f4008e0800335075f608030080001f080004f1a1a81003e080014b010ae4845408087c70004ec82a6080067905a9f080180801ab117e4a0803c0fc58800740afd8000540800b23004708801c080006502b3e080207062e0003c080205f015ae8804c080546d000450808c0829ed500006880040711f0000c34a53800140e1dd000069e5a84009051376c00540801b051ffe1c818621e750002e40c9a4001e080298f00e0b880424c5234002668496800420326b4005e82bdc803380800fe92a494881b40be35000b008003972c3290811492e168000a080795700765c80120805ad30005d080061435440078c2f88c001405401401cc088abb100002480f02f95bc00904d471400c809df8400041bdeb40002,
  0x533d6000263db4b40006021218002e1246d4004810b624003c0800db70b8fa480260801dc503cb6880300803ea1000608804c080427d008e208068081a1f10016f080fc1bf788000c08001cf2b1f00801e08031ed000b748078201a7c02e608004ff00628880140800059080006706c8210010080017f98ea4080080326300078ae36400054080089f468758810201d074012c2aeb1c001c0800b57235644800c085ff8900003c80782dc8dc003c080024b03744c81880822f490000c481480800b230230dc8084080062f12b8a48006080df2b0016b0801e03657c052408592400ba03b49800a8316ef800040800abd017a00804808848650000908018182640006607fecc00503ce54c005a0800be9004e208016084e8d700036c8012167010000808749e700004080060803cdf0192dc8004080006d0728648096310f80007a080139311c3e4802869a71c002c,
  0x42c8780064080089f316a108024080045d6230b880260800cb500163c800c08011e715962c80840804d050010dc8034080019103854480ce080028d349388804096208801345773f00006814f240010080a511000c2480720cf960002c12c83800601690a8002a08263b90002e480400bf04c00a8c6e844011447c2d4041608001f30117d0807849eaa00112080767300033c8110080187f0354bc805a080c9bf000f28803c0804109020b708028080074f0cf4e0801808000a7193590800e090764100001c81680800dfd271a2c80040802da900246c80c81e945400160817e33001bc0800e0800251080033b014b3d002e0802065101e088060080013900e26880201f96780028068a48005c082e53d000440800a082c26f000684809608000a308004e1026881001e0800fd900581480aa08246cd0002f0801c511ed800fc2223c0051e0801c3d003c7c818408ccac0014080e80100199c803408001e700e5148006,
  0x801f7b02d62c80ca0802e5b00b01083e4080a24d0001c8805008003cb03e54880060670b4007608a15330000308002080033b005f448054080035b02c2e48066cb8bf8001e022de4003005ee64004c01b99c003637d388003877c4b800f6080bde3000c1c80160808281000b10806c1977d8000c08000bf15af20809e08006f7090e5c82321be280003e035e640022080033b005ac0805c1f6af8005451faa0003c0800d4f02a6588022080d4dd000e04804a0800d850024d08076080614b00029480f252bf4001b0b3e0600108080e5cf002930800a74fa3c003c080035fc07134802a08000c508002dd05faf1006606155400d208010c10a2480807a647614002415895c003a08016eb0014d080061ca4b40050080041b28057c80a608002830c46f8805acb523c015c080f751003d44832049be2c006a032cb800a80d183800483e1d980050,
  0x14d214000c08097eb0008ec80460800a8b05710880066136ec007808002f9070d7c80060edc90003808399bf0000a0801c080083f003be8800e084d183000044804c048654002008001bb0bd9ac80042cb6740006b66160004401be780018080630d0034d8803c550ed0002808077c500036080080f5c30008a2f27b401f809c9c4014a285cc800acbe93e00018084a5d50002708078080007105bf80802a1578cc00262ec420008e080c34700137482001ba7fc02940804e67015fdc817e0804819005a608038080058f1ecad0801e2f4f2c00040800649010e84800608000a70cf120800c0801a23004f688002081c5e90006c48028032a2400181592dc005409bed4000805c47c008419d51c000a88ba50005a37a124001e08004270217808074405058008e0b7174009808145f90013b4801c062c6401b8,
  0x825e5f00006c81d008a5a0100001c8036088cb2b0000b880280800a6101d32880e6105ebc006408002bd007c44802408005b3055a7c8024080024b00c69c80080806e93000674801c08167270001a4802608286eb000830806608010254bf1f48036053c980060d24d08008487c79000c08512f0016c2ee558035c148d800040080167500ab0080ba08008f5034ca4814608071fb006700805414184800060802f8100a0fc800441d834000c080f763000834802a831e8800de08000f1010d9480140800ad900596c801011a59400d208203630000f08018080002b091200804a01a5ac002a847f88003c080139f27a42080400801a350aae208042253dac002053c8e40010500acc0024180000708000834d148d000608615b300016881222d193c002a08108950001d083a00800d0f038130801208005cb00408c852408031b102a824805e3eaee800325c8dcc0070080b4170043448014,
  0x80158f001ef48058080fac002c0800f170022cc80180744ac001808aa3b3000034806403b88c001e085b93d000270802a1c830c006c020214001203a7a0000808039dd0211f0808e0a40c4006208236710000d080d602115c002a080fef50003308038080080f0051408034029f88004848cf7800b408026c90026a0801a08007f71b35b480761d28c0037a3b8a5c03ba0439e8001235681c00180801aad0026a48006080006508002ab025f59003408020c30c76b0805a50004c005c139f7c000a142bf0000ed4dc4c00061081d8002e0800d8d5907cc804a080020908006b901068900d80c9b080046064adc008008039a107138c801808272c5000134804809b1ac0028dbfbc4000608025bd08cfa0801808005ab003a50803608000b54b9144802a08009490647d080662b763400480b6f0400cc102bf4013854fb640414,
  0x18c57800100800301006d3880800c2ab8001608000ef08002a104b92500d40803373001bd4806a08000f103c2a0802c080136d00b908801608fe069000024802408003a9d032fc8014080092f7561c480184a1784010e080259710e86081020aef4403467451d0005c042148006446509000600800ed10c49b0801808015670fc2a08020be3d6000760803b9b001074803e08011d113b69880120b6f9c002e16ce7801a008037a90203d8800a4d62a4002c082b43900005c80340800943002c4c80e62fac38005e9f8d84011613f2100030080586d001f90802808041350052808062080043f3eddb480341d23ec002a5e410000d4080933d002b78804008023bf01c938801808a71ef000018800c3477300104a1c398043e029824027408003b9003d74801e131928000e1697bc000608bae2f00004080480432100004953568000608001a521fda48020,
  0x8082f1001978804801e7280192051ddc00c60800fd3090c88828894e3c8001208001330132d480040810c4f00015c803c0802b3d0041f480d208012af083fd080300801d5d016710804a356dc40010080416b004fec800e0803c4f0094008022204ffc000e0800493011320800608176d5000fd48022221bb000a80803637001e008186080098900a26c80c608003b383fad884aa0808423001a6480140c1100100000480120800e090193e8800408003f500cfc0800e080066502f03c803682bf08000a080013904c3a48098080110b00c074802e08160c9000168803608000c108001bb1bf1750072080b11f000198821e08028db0566bc80460809113007f80802007d0c000a20807fb500065c809633877000120830df7000724802e290d30007a080205f0008d4802a1aa7a800705d64680054ce6b80018c4b442801be97ea64004008479650001bc8024080224b00a8fc802c04501c009a258c780038,
  0xca277000585a7bc00002080a56d005ad4800a01ed68004e0800599014424804e1f551000f622bd44016e0d85b8006c048150004a17db9c00289082d4006208006a30048f88226080061f002724800e0d49c0003609b8640010575a3c00382a3ba4000c0800161012f4c805a08027b90019e881142f0f900138c4a4a001a80808d5f00027081a0080396b02a670814e02a90c003001eeac0024080455501878c805008046270128bc802a0800cb30021e880280add1800620828b7f00097c808202a480003c08f46c7000018802a844a0400080df67c009a080023b08003f10081f1003e86565400060804de1000a7880645eb1e00080210ee0001008001a300db00808608d254014e9afcf8005c081060100086080fa500c7c019e0804d0500081080380800089080024104c301005408000c7080045501941900220793a40026,
  0x801c4f0ea6c8802808014b1000ca8800819f68801144065b000240801ab9022628803008eee800ac0a50f00032268d9c005a0811ce9001a18804608004250088a480860817015000e8080f4083de3d000228809038dd980066bb52dc00380dee540034138aec00f00806caf01e054861a01d140000408018fd000c78800e0355040034089484003c5a0bc4009c6f48fc00d20807c690010e0800801c810000675b6b4006008005d5032d34801c080404504a37c805008120170003c4801608000a708002770a140100324f1a8c005a0465c8003445c48000aa045d6401140807baf00a0c4802e50ddc802720c8a1400540800511065e94806090e23c003404f9a4007a1a050000280801445000bd080120371dc00f80ef4ac01621063e8030cb94d4000a00451800006080028d0ada0c8002,
  0x26581002280807f5b000580800408001df08004a30076c90036088679100011480600930cc007eaea1d0001e0800d2b00252c806e0f4b98007e08000430638bc8082080025148b68880020451fc001603ae180018d60a5800c008010911dbde8802c08008ef0673008114081b57d000118803a08020890011f4810a6b3110047a547a2c00820800a4902df788048080035508007e1004e79000c0801edd0015308036080350900296480569d5b3800b208001fd0795848044073294005201fc6800aa4f633c00580c312c005c1f051c003044bcf4002a37e1d800280800c3100424880620800f4700b0a480222481c0001408062830011c880e2080026b124224801833d3a40150133fbc0050080226300097480a0380f04003c0800a9300740480a40806c6500650c83e201b42001aa081061f00018c8054670cbc007a08028d9060a90800c0803899001eb88030,
  0x80146b00cbf4800808007374621248028358a4c000608125c9000378807e03666c045e04d29002e69b2c14004a080243d06799080b408006df20c25880363d0b4c002e080036d26a1808020080005906e3c0806408013f902983880c8084274b0003988004082a109000c60803008006d90292808020d633c0000a02dfe40030082344d0000cc803001fcd4002a0806839003c488074087bcef000070801e0801d7d01b88480180800b1500176c800c0811db500061c80041869cc000c080266902ec5c800e080263f0029f0801008002a502f2b0819808690b3000120803c120f1801e20801d3903a91c8082b57ca0005008002bd8a91c08048080775d00fe30816e05446c027002f6b4031208001a502bb70801008038470373508026c8d1cc00107e2004002008001f308001fd00850d00520b44e0001e07f7ac001210c20000080802f4b003170805208172f10006cc803c0b52840002,
  0x461200010021a800026025f7c00c601efc8007008004271d6b38802a0800a9f18f7448018d33f4400725f9fa000fc08238eb0011e88182080006b08000e3261e0d001c08174a10000cc801e34ddf0000e0801d990583ac807e592a38004c3218400006024054003e2b95b80034024cf00008021bc0000608030e5005c9c808e50bc9800200885f80034080002f0987f0801208001c9080037101761d003806ac3c00400820843000b64806008010fd0519e4803208051c1004aa880b808000470400f8815c080019103edf082e4080089b083e2880480800061080026b1104590042080468d00254c816e0818efb0009c880240802da1048490801608cbe1b00002480380cc785700000482aa60216000e640f89400f40800dbd00a2cc800e0804505033850802808000c702340080020800af37c47dc80128de6c800040802ba900f090805c0880fb90000388060097cea300002880b81800007715308805a,
  0x71fb4002208626ed0000d8805623fd9400d6080220302b9b0844c216278001c139d40007262ac84001408007eb00925c80540ecbf4011e5bef30003008020770839708026067a0c00520840a3b0003008044752a380040163c3800060801445000b04800208a072d000058800ac07104003e0802159022b58800a01a8d40056080082300b158800c0802fab001480811808000a3019a1084400804a5d00163080780800095d0246083220801f1b000aec81e00845473000054804889fd840008becbbc0034094456b00000c8018080093506b13c80020800e71446420800a0800955dcbf54807a070c1800248906f0001008122390005d0805a0800b5d003fe4802c08001330e7524801e0801acf00c8388090107c48000a14f8a40044112394003602c0c001080800199101c30808e0800cb300128480e00800ef937fcb4853a081507f0006a0800c081aa5b0003888054,
  0x8000ad080056501856100460dcf8c00fc080017508002f905b71d034a02549800a608131570001a4800c086570100002480020802813010060801801bd30001023dbd000360802a650103a4803e5cf46800040803413001320803857fa30000a9b427c0002087824700008880e808003fb1e0df880120805047000c0c80260803833010d38800c0c8180001608173d50001bc805a519f60024008001750866a08282081f7410000e48012080007108000efb1b689000c041e20009c08a427b0000a88002080119b07f24c8048b079140010096f75300000c802a080023b016da080e60549ac001e080ea7d000e38803c07d5a00030080006108001195c4941001e08001610149a480480802359000fdc803a080003d05448082b221abfc00204e57dc001c03e49c004a0800f67014f90803008010510cd91080180812b99000580801e0857d670000ac80060801337310df8803051f32800363bb9340030080a12f0084948030,
  0x1f22c005a0e57c000062d01640004081925f000e1c801a09d8980054080fed700029080600cf4f00114080022d00e008813e232024027607478000fa080135d02298c803e0413b0000a0a4825500000c804202ff58000c080121f013e6084ee0841fbd00005c805a08002390893b0801008447010002d0804e11b7ac000c14597400140800125080014b10d4350030299d1400184b01e400780826e010009bc800a08219050000c0804e117984004e263118002091f2f801180801d71000d98802608007370047fc83c0081e26b0001ac805201a3880018080064703d908801e080114700ba6c80180852a930001bc80020801fb5021b38800402838000560644ec005814096400200802a97000a6480480804903000f1c801e03839803827788b400180db06c0012080074f044dc0801ac648bc005410ee3c029e083796d0001388044,
  0x8000e31ec274803049fa6c0006ba42c8003601d4440016bde610002680626c002212936001500805dd7000c0082b8485c70004202aef40008c9a12c00061b7310002e08008db0209f48002080154903ef50801e055fe4000c08014b700376c80a04bfe1c00080800df3005c5480962618c0000c08002771b25488060481c28002a0839e400e408d3a7d00008c801e08039a7008b1080b2080032b2981c481646dfec4002403dc84008a08002591694d880780800bcf016588802a0800e6b000f8c80181dec8400820819dff000090815c0800cc704072880f05813e8015c0802fd10021c080fe08000fb02159c826208000531f0f80801201ea5c0026080da8d000b9080300294d00048a8d5e0008208005930b4ec4802a082425f0001088002080044f00529c800409390b700000c805c08011ef022394803005006c001011fcdc0008,
  0x8000bf057c2880ca08012b3081f9c8036080d2470009a880a408001b1792040807208029ed00128c80c6080a715000410809608000592b87ac801c0806ca100039c807e05a7b000060800d010596dc805a0801a690483f0803c20b18800d4080035b07eb50801e08121af000bfc800a0801a210036c0806e1862cc00dc08001b7080026501a275009c080eb9d0001bc8006066d68001a080295d0757248016081caff0004f88056799fc40022080011900f3d8801e080146f00f2c481d60a05100322083a07300062480fe08001cd079a50813c022d2800a8080013925dec88062080314300b1bc800a3c3ed000320b2994002a260ed8004e0800035105d248070082f59100080480206166640028080071f03d95c8012089c26f000048801408ea3eb000040800a0803b1103b37c806208982af000028801208002ab008dd4819001f6a4006003755400320803d7500518080305623a000640802359000d6885103a33080002,
  0x78d140024b4908400720800ce50061b0801445bf48002401f0a00036080428500cd24801c08003ad0403bc8032082b6800dc08016cf000d20808a080811d000b64800e064a3000c4080191b04e43884740582c00024083b3650000488134028b500274080074f11e9c880b63b891c00124a7fb80012c2e684000c9d9dec001e080183713d8a0805e080fceb0017f4804208013872fa4e0801202d62400ea08023090011e8802602b354003408018f5097224801a080017b086c008034080120d001428804a08000df028bc4805a65a5b005280801f99004000800a0813a690000e4806e91147000b22d6924000cba89c4006058e15c0012080089f03b25080060801357010f44801801f104002a0c1f20004e0802c7700d8fc802c08000830800089065e2540f60257c0017208025810137ac802a08108c70001688002213b14005a0800e7d05da108024,
  0x8016a9042504800c6829ec0048080394d0006b48026080016102fe10804c40d83801dc080bb9700598080fa080068301c5e48078336e9401b8080591b005fd480225f3e98008665476400460828f0000c08001a3032568803201a60c0010080014b08001b1172c45002c080afa3001bac8058080130d04a79c80080801acf001ff4808208003d70152e8803c0203a0001208000e301cb3c8050080374500a3648052cecc28007a08019a300d67c801c0800b9900c68480020805437000a58802e261fe40006080059f0173a080c208100970000f480180a1aac043608004a906360085f404b858002c036dc00004080074b150378800808ff18d000028802207a46c003c08008cb005e2c8056d988c0002a04b83c001208000a7080a98800408005114e3fc0802658228c001c08051c100279c806c1921ec00020a5820001e1acc3c000a200c10000e022c4c001c,
  0x6e538c0006085e68100003080066b655c00500800d2d036b8c80180e16bc00ae08008c375cec8800a080100309c6cc81da0800305004d1082280800dc700ba0082ae107d7c007c080110b00621c808c08ed9c00300be47370000048024477f94000608001191a89a0802208000c5080026b027cb5002a60196800d408006fb005da08012080a9130080d480220800b51b71cf8802c6e22a000400801fa500dce0803008ca00008008016930e4d0081420800dcd52623c804808004a931409480560410c0001006ae60004a32c6bc03ae08002dd041c308054149428000408001cd642d808054080357d066438813408498b9000050805a129a9403781256e40010080047f04092c800808013c301b964801005a17400206e8b74000c0800f170502cc80100b5ee400245aa50c004eddf46000fc080065b008748801408000c702420080ee08000a702d78c802408027c1009b7c800c,
  0x8003e50e9c7880340800c0706dc808024026aa8007e080ce0b005934808c081e99100039480240800f3167cb0480522a445800020a40e40018033e9c022833d3e4033608085e10007488058080160f00c73880aa0800101357ba4802a080276d025f1081aa080061100a4bc80063d853000282000007ac6bc0800608014bd018f24803015c93c00062723b800140e4260001c0a06080042080170f00744c800c0803afd000c6c8002080013d01de288030049868003a33cbdc008408028810103748018a9d664008a0800ae54928b88042333e9400fc088c5c007852ee64000e0802149000760806c125ee800d20833c0b00016c84e0107df4001217f6c00006080465d016dec803a080413300f6c08012080092f002094800c0800a81005d54801e15e358003ec9c76c003a727fc8004e081753d0000b48156083e3b30001b08146090e3c100004c8154,
  0x3a338004208004e100438c800608002b3554fe8803c08008db3aab20804408025cd000838800c08a66ff00004080108f412001680803e11000690809808016e5008120801e76cb6400c0080071f13762c802458170400340802b7b03354c81380800a6f022e9c8008cb53c4002e091188007a082243f00067c8136480be802ac1e9d2002ba0805d4700491c80120801183052198802859ecc8000e04ff3c0022080315d016518800c1b1d4000120ab06c000e0d210000ba0800af30025c4802e080002b227d308014081fed100062880424cacd4006c0805d3d00e93c809c0809c9d00040c809c08018a7009254805208096cb000498802a08020e301e5f4815c080035504568483d2a825c8000202f18c005a2ba2300010080004f08007c90480f1006e20efac0088080c4eb0043ec80bc0fcee4008808a541b00006c80d20da898006e08063f5011c4481180361ec0002,
  0xd759b8000a0826333000354827e03707805da087a467000054801879b5340008080c181002ef48028083a31b000294800e19c808005441abb0000a085579f00027c800c09c66c004a080b40b001570800a05640c007201aaa8000655ccbc001e03de90000e0c42ec0018082fdcb00009480b4080076100d75c80340896bed00006c801208006df03b4f0808a08019a3002454802c0800e71007de48012080280d003260804c08002870cf078800621362400a822ac64000c4cf1ac001808355990001d4802415b124004408006851e859c800a2373c000740e2168002419661000420f58ac02b608013af00372081d40816ed9000e588308080116300108882140803be10012c0802008000b5125500802a03f9ac0058080004323d89480600894c8d00006c800651f69000500801cc9000a90805a082f14f00005c8006093a30000c080031d0405988028,
  0x8427bd00058c80de09b98002a008000ef18a04080ea029d1c018608b071900002080100c93c000060802cdb00288c804e045888003e082b945000244802a2a0de8003c331bb0003a29dc540096080055724531080180a2780000808209000a82c92a00034081cab70000a8820601c78c003a5a34680048072d08003033c678000e084c483000034803c77a1540076066cd80174080715d0002a080840804859000588847c02aca0001c3e2a8800788e8438006c8441a00066080009d0211ec80800812dc10007f4802e9fd758003c08000b3025a40802c234c280024790be000240ef76800466cedb4001e2d87f0001e0831b6b0003848014080d0ff00049c80300874e40066100002f0a550080121d287c005a0ce82800ac0805323007e90805c08006170145b8808e0d6be400da,
  0x8c798d000064808a08000f11b3d1080540700180030080037703b998805408084650038c08072237e5c001e08001cd00b8a08090080004710bc80800a0b1c840210ac1a8401520ad0d800480af9d801020820a190001b480340800a390ac7c4800c0805e0d000f6c800c08109990015e4801ab965b800340803ebd000ae0801208136c7003ad480320867979000028808a025de400f625413800103777d8009e0f2074041e08002332eecc081d4080003b1c6d58801210000299a77e4801a2fd4c00022082e61f0005ac805a069eb8025a080045540b3d4801608043b50012d8800817388800040800eef0016b0804421cea8001ecbbb44006a0e91a8005619d6e4003c0b9d8670000048064080037367728c800e094482d0000108034951d98002c1866b0001e0800281008ecc8012080160f021cb0802e08000530800509041e45000e05e05801f00800265017ce8803e,
  0x8001331bd11080200803325001c7080340800c95482898803059cec80002080010f0db89c803a08855d70000f0803c0800c410207d880aa0800029080006d16c09d013835808400b208000fb5fefb0803e08c57c000a0802add018f00800213327c000a01efd80012080003b669e94806e2f8868007e035a44005e1f9b3002eab1562c013808007270e699c81d40bac7c001e0800ddb20c198807edcdd94001c2c85b400a2081e67d0013508006080040f00d41c80121385a0001a0800ce337b1cc803a08000430b50c8802077856800422772d4006471f37c00303d8d2c005608005570634a08010080001735520080bc08010bb0d28d882020822c5500009c8060080026b03204c80d808024b50eee9c824c94325400a8081952b00021c803c0c27cc000802311c0142080300d0014a080cc08017b30345d880d8146298002c9590800024955e98005a,
  0x800fef40acf4805408111a30004d480140eec8400581547dc001e06520800020b8c87900000480428b0f60035a01dbfc022854df1c0120cf055c01fe0812b6b0003a0806408268c100031880020800c7306c73c801e0802a13054808801626efec006602e1a0005008000bf0800305016d81000a08847c008a080047f003d38806e08495c10000ac807e080049d0060808070085e8830001e0801e2d7cec003e0eb0e8000a0811cc5000324800c080040712e55c800608006cd004a108084082d2db000198800c91b6900014080a98700cc98801c028650001246aeec00a21c7ec800060805d6d007ca4801e080535d000d808066080037785992c803608013ed0b9d78808c054070002eae37ec000e17f8a8004009037ff00001880480800dc7082a288030080004fcae2b88146107f54049c06ac8c004a257990001608464810000b480620800f070011008028,
  0x811ed8003004d4d800361379f400780800ceb003474800205a9e8003007d4b8001c073320001e02306400080802ec10018d4805ea74e88004808029c309ce88802466af80002066eec0001cbcf2c801b2083c90700009480060d761800460e2c5c00322d50780022080085d596f4c801208000490aa040805008e8e0001010000d306918080b00590e0011208014a1010df480ba08016ed241398806c08000c5015870804202becc00020800f470060b885d4113b80003e22e6a400a80cfacc001e08001f308002d702d689005a08057e5000724808408009a900b0b48018080058f008014800426f67c00020801625037a80803c024028001c722490003e080007103319c801c11ec1400aa080038b0ebeb8801c07dcd0005a0800da30086c480d4303314001e1441e80028080030503fb5880c6080065300da34803c,
  0xcd3a80088082169d00118880020a1eb400c60802197046268804808001b7568bc8804e0802b7b0008748096080006508002c509f461000a25afc4001a28b188003601b5840022080a4f3008d78805a08012af193ddc81ac08140750005b480fa0800295007f0880500211d8018a05d74403fc08185ef0013a4802c0ba29c002a0800869009b50805a08009350067ac80301e74ec00520e6118000208200470004ac801204d210001c083143b00022880fc091c8000c008003a1005100801e027b94001a1be510005a08000ad0d775c8016317a9000b6264d7c00280a96ec003208078250003d080300803c17031ab0805ac2fe0c001e08533a70001408048080172723dfb08012023c44002a082fc090001a8801c0806863011d008020080811d0001c08028133590001203573c00da0807219000908806608046d3006644851c080603700284c80ea08019970031c08184,
  0x8006cd0085c880380858db700006880180803b9f01944882d608024430009bc80223c0318000c042cc0000c5eac8800425ba19c00020af460001e7f29340054080025708002b301166d00961c7b70004008040a3000db0803208031d506363480340800e2701fbe48020062834002a1d8cd00018565a8000f6023644004c0c786c003e080028704228080520c5e140080084867300007c80960812f77001070802808001a5080025708a1e1009e082465f000dac803a080143319fc50801e50d51c048c080f44b005ff482c403d374000e4de498001008001c9048a08804a080009501cdec81260819093000638800603386c0004048c5400180805bc90067a4805c3986bc000a080ab890058688008055b380034081ac1d000ab080b00800083023690803a080267b0011048020416644001c08048010350048020080102b001144800a08485090000f0800e0805f570124c4804e,
  0x9238c02e0080051508a6fc8092089436900005080caa22a6c00080927ac003052b98c002847dd14000e080d811000560831e0801e4d014bcc8112dc59c00038024310000a0832ae90004748020088c78900007c801208007cd00a2f88046081337300083480660800bf5003a80803e080f0d900019c80820811bdf002a00801208003f1020ebc808a6e7558000e41e294003603a4c0004608004252d6294805408002870546e4831e625c50041008021af002f30801c08012b5001038804253c0ac001208011f500ea90802608004c10c68cc80360801b91006848806008001df08002c502d0290034080175d003630801408023a7121b688012080008b0f5884803408094670053dc802408011150023f4804ab649e0001c08001330c2268800e16cb04004e27fcd000e206abcc00de01d5b0015e08139c9002abc81d8940824028a080057700fc10806a08016a9003d5c8014080051100446c8046,
  0x2e62d8003e1e859400420280a801ec498c7000300b2bd00070081fc330000f0803c08006110031388002080069d0839d4800a05f3a0006e62e37c002e0804c1b001848800202ac74001c0c5c7c00320801c2d00c9f880ae314d44000a0800427005418801a080033706bf2c802e08000b304879880060800b6576e954803608004193cec10804223204401560802e0000608148a30011ac8038080683b00545c83820800cfb23c160805008020e704be00800a0841d3100015c80b408006cd003ccc80142877a4006608003c704bc5084ba2efc4400362b0dd0001808000b508003cb026b81000217279c0012080139f02aba8806aac613400661deae8005002820800480836e650001e8803c1ddb50001c08566050000788008197b5800100b06e80038020b4800180801ad5004778809a62ee2400e6080031d00eb588124080e419000b408026,
  0x80017f08003ad015ac90002489bbc001801cb040010080591b0004748068023bfc006008000e30525bc802879ab4401860800c7700caf880de0800f0d002754815e025d600006080207d003e54804026e53c0042080d7fb0002108024080018500cd68803c080abd700105080386b882002100800241156740817e2b7064004e0800c25380ad880ae0800097080016f1d463d000808016250165bc80644aae340030083cde50000cc8038257e3c00cc08002f5344cec81ce08016bd008570809a080090502bbe48038083504b0002bc800c227f1400663569a801360e56ec00420c3708000c080c9bf000c60800808001f7080052700ded1000c0801a35007fb8800a0cb9f4000c038cf4002c060ae4002233a53000780804bb3002a0080020801f1b13cf84809608013452aa1b0806a08000e31c02b486f80f54a4008a08001753f36b8801e080260f0c3c7c801e080023b069380800a142e9c0012,
  0x800dc700326c800a08006b927718880741334300048020da000540801edd02903881c83ae2380640080003dd5fc78809005e2a8001a24796c00120e3590000a0800269009804800e08000c50f6c808088165090007808049b5000480800c080055d3f99188054059f40002c6ffe98005415c4c0000c69ec4800d2080a7590001e480a8087be4002855b51c004e0800649031f38811a05244c00246441fc00782af474003c08004fd002f048002044f20005205709c0042068e08005604251400961bf3e0000402eb480234080c27d00021080b40800a990060a8800209c82c00786cd09c00b808006a106765c821201e680005a06c4fc007808001bb00b7a48036085a13d0000d082d0080b6090007f0800a3eae4c006c107304001208140db000fc080540800e27003a688042b748fc001e,
  0x80004308002f524f3d9003c08099f100ee2080180800b8d03d9b08018080026b08007db007501004a,
]

theorem S0 : RSFrame.seg 52999943000000 52999943997424 0x410400000110500514400514510510514510114510114514514514554554555114555154504115514515515555545544115555115515555555555555555455155555554555555555554155554554115555554555555554555545555155555554555555555555555545555555555545515555514555145555555555155555555555514154555555555555555515555555155555155555555544155555555115555155555555515455115545505555555555555555515555554545555545555555555555515555545555545554555154555555555555554554155555555555555555555155555555155545554555555515515555555555544555555555555555555554555155555555555555555555515455555555555555554555555545555555515555555555555555551555555555554554555555545555555515515545555555555555515555545555555555555515155555515555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999942991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52999943000000 52999944000000 52999943997424 0x410400000110500514400514510510514510114510114514514514554554555114555154504115514515515555545544115555115515555555555555555455155555554555555555554155554554115555554555555554555545555155555554555555555555555545555555555545515555514555145555555555155555555555514154555555555555555515555555155555155555555544155555555115555155555555515455115545505555555555555555515555554545555545555555555555515555545555545554555154555555555555554554155555555555555555555155555555155545554555555515515555555555544555555555555555555554555155555555555555555555515455555555555555554555555545555555515555555555555555551555555555554554555555545555555515515545555555555555515555545555555555555515155555515555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999943 * 1000000 ≤ n → n < 52999944 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999943000000 52999942991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999943 <= b) (hhi : b < 52999944) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999943 52999944 RSData.cov b hb hlo hhi
