-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065165
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:11.455376+00:00
-- url     : https://prove2.me/submissions/5d92ab79-3cf4-4b96-994e-1d0302e39c9a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065165. Every even n in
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
  0x5d5b2c004a0800097033e60803408001f37ad9d8802a030e34000206e0e0001c01c0f80002c292cc004c080599f002d3c806c08016c303d044800e080332b0251d8805808a538b0000788036697d4c002c04814c003c1b96c400be080283d0006f0802a080115900783c803608001a5027f908060080374f00483080f80800137a66f008016080068300d85480180801223006e9482c6c1380804560800137232664802e1626f000020847d2300007c8012213c98003c080121f031150812602cb6c000a080049d0f14d0804a08014d5000d3c802e08002a5098fa080240805a0d017ef8803c08426190001e080320de9a40022080006d0ac608804e08005fb0092dc80060800b8d012090807e0801951073f44803608001b10338e8801805ce9800083f9ff8007c879ff0001e0ca8cc0008087fd770000ac80300800949009394809478f7ec000e067280005a5fb90c162a,
  0x801d1b02211480a20805f7b00107880160802ec100129c80440800bc3001dfc806c0817e4f000b5480ca08350800ec080514701bb00800a17430c0020640fb4001c080877f002e5c806008c510d0000548018053d6c01d65842a80016080045d0282e481c4080863900029c806408000531fe8c4815c080129706093c81e8082633300067480c00800b6f02191c80760805e690021d880b0bf3108006c0810505005990805a080128f0482bc80100806a0700ca748002903ff8001806c56800220801d390e730c80020802e0d000aa0802a08003f1030be48016080030523b1a080620800ffd1f369c8084ccc514002402722c019c0801091007cbc8084080105104e7d4814608075a1006680800a0800223020094805a023c5800686ac148000408000fb5831a085de0804285026494810813f07c003615ccf8006408886a5000060801a0801253003cec801003a67400aa354d78001c09f3000006,
  0x80d483000aec80300be6d4001e08002c50277f8808a6002ac006e08067cd0002a880ea0804a45003d34807e1047f80076083e75f00009c8084080034701e654806c08000b504c254802a046c0800680ea188011e08003f1086754803c0802719000a8c80b40806265002274802a0802a65000c78803c1dde70007e080241901a97c800e1ad15800ca80858400320801a2f031ae0813248577401244a3cac008001e26c008e49cff80006080079d0067a4802a1b613800120821f7d000444804808000b512a944807207a9a000140826f650001e880400803023038028800e0e9f6c00dc08222c1000e1c8066080198102adf88140080e7530009e8803608009f700f89c802e03ce7000145ffd88005808678c10000a881ca08004450435bc81ea080156b0040b08008972bc0004c080249b0007688014080036d015f80801c09c16800380814ce7000518802e18c18c01a0,
  0x8016f900ea9c803c0800e2f030534803608003fd03a1b8803c08000e30f9c00848808167270024b080f408133730000d88002081aac50002e48046162d0800320802573003f34802a0800bf503f940800a080e8af00306c80262603e0003601aa44002435168c007204349801c603bfac01080800065c5e68c800808483c500006480280800ae71a7174802608061c900d780806a08018850106748014080063d0351dc807208092470033a0802a0800095ad7154804608000c5125ac0800c08c610d000048801408007cf008a80800a081336300116480b40816bd30000cc801e080247f040068814008004250f077880d21148e403c6080431f0013b88060080993b00123880061d5aec004608000e502db4080fc0800161080019903790901be08ef00300001c81b00801b91138bd480280800aa9247494803c08001df080037302af6d000c0802ec3000e7c804e3b3670000e0849c5b000434806a0801d95009d80804a79a3fc002808041e70003e4802408420f100003c8018,
  0x32f39c000408002411e93b4800808029e30141a480760800427080042d00cfc100200800ac1010b80800404702800060813b95001464800e092eee7000010801e0801945003404803008028610d28b4802a08001010277a08058072450006e021b3c00481f1b7c00881d5a4c0050613a8c00280800a6703195c808a0ee4700018105f0000200e644000042e2e28001a08095e30001c4804c08000bf08001b102cc0500c8a96f64001c0803029001e84824046a55c049a4f831000de0af4bc00cc2971dc0192b736f800124c4264006458d4e4000608002c501a100805a3bff6400240800833009114802c0e803c0040080075156bb3c800c0824d7b00021c80120aa79000b60347ec00040373740006034ad00002080230900297481cc080634300294c80b006d0fc01240802209000744808458f6bc0092567e000052,
  0x8059b1000af081540281b8033c080026b07c05080e6832724002a68cb3000160803401002214803e398e1800220802e1f00060c80020800259080032b00aa0100a832c6b000220812083002b44804e0807597000c30804acb10940006081085f000730801605d06c009c0804c1b000e34808619bc4001c80806c73005b70801008000c108001d30c5a9100e008474f1000430836608001afbd78bc80ae01b24800dc080179f0021908060609f300018080010108001a502d481001208009f7099534807208033410005b8809212343c00d6080032b0051a8804e080026b005fac80020a512450000088072080006708491c800a0d0230002a080074f040d1c80662d495000020805afb00069480120369f80016b84e1400120801df5050b38804208027730171cc801408003cb82bb14801608003a12873a080f208312c50004cc81180801feb00984c8032145798001e080018508003290167bd01720761b800a204df340680,
  0xa4110004208977db00004c808a0802dd3000518802a08045f504645480720427a0001603735c008a08005770064e0800e206d44000a04287000140a2aecd000008802e08161f90002c4801e0801a051a7bd0806e0831e1700004c8042080e76b005cf0803c08007d3065c788018080038f00c658800a4fa7e4016a11170000040800d690012788056087a4970000dc805ad6305801a201c98c037208028f705efb081ca080b5e7002e3c800608005d50033b08010080005908000e31a3971002a0801a6901193480f8080085d03613c802a075c58001c0751200048081306d0017108008080006708000ad037dc10016080006b060534801e1ea7880048025ae8002c4695700046067a94009208134270004c080be0806859003bac82582246ac002c21d42c003608002a508003cb020bf100240b57c80066082e8cb00017c8016080006d18ce10803e34e04c00040be524001a1112980114,
  0x6bf10000c08004a311ee488050035b78005a0823f4002402478400fa080011b0800259092659000c08bee5f000090803e08cdec1000074803608003470c2eb88100081656500169882840822cc90003e0812408a37dd00007881ee0871587000074805a039bf8005a080035f1333cc801e082711300008880580553680014031340000a08001a53bf6f4801a080188f003ff880ac080b11f000d20801808001f308003f50075f100723bd6b401aa080016700e6b88006080007108000a31b114d00020a46680024081d50f0007a080420712240078080e77f00198480f00546f40006031d8000b2021c6c0006c48870005408173c9000558805408000351e63c0815c08017b3026ef880320477ac00120800751037880802815651000980e0600003a08006230158dc806803f58c00069a8af000660896851000064801c17ed3400988094f400480801549001b348028080b2fd00063c8056,
  0x183b7c0006037cb000240806e2901eac8808a0811cb900054c8092080be210002908040103a70003808984000540800a8b404a2880f007a188002408013df057830807608004490d8a8c806008006c553d09c80a408064c9001d54802e08014d508dd20800608001c908002d7015cb5004e0dee2800663d71fc0042080b8130001688002b306ec001c082c52d00030c801407531400b40801e4900242c80b80802849000b64803606b280007e1affdc037e080ba0700073881e653f01c01fa08003a1011be880480800e6b198418809c08051a100680080400800239507d8080560802b2700589480280804973000d148002080028d9aad80800c1e4c5800880829a07000a0880e0082bd750001488028080059f08005f3006bb900da09653c003019356400460837ea3000378805408000b5021000803208023d5001f8480760800581005eb080260b402c017e01a4780048c9ce88012203517c0082,
  0x15d284002a14f76000780809acf002790803808208c7000140816caf6a580032085dbe100020c80a8082939f00072482b20287b0001c0801ca30017e88032080141b00c134800a080025f08002cf0085210096080580d00029480201920d400120800e2f003d90803408e4b090000188006081f5b500009c803c252534004a0801e25079210807681ad1c050a0800035055b90802601b7ac008203384000200802c93002080805a080452b00376480acd1d654000608003f5009d68800e083489700027480060801dd710a84080240a114fb000008806c664ba0001008001f309db0080060806b2d004df4803c08001df0774b48140169b8c00120f7168003a08000b5059b148030080035500d46480680804bad000e2c816e080029500b9f8801e0807d3f0004f4805e4b4da000480d2db00096081458d0000fc8302104260028e080481301c6cc80160808447002c88801e9192540014080c43300283c801c,
  0xa51fd400360615c0001e09691dd00000c800879000400160800823006078803ca67b50005c633068005401aed000107eb13000ae76c254000c08092bf000474800c080112d04026c800c08000710c057c809638cb800030180000d53d4e0809e08008e90036ec81e40800b93200e1480c218dbf801800802fdb00c6f882fe080403f0006e480fe01cfa0012a1f5b1c000c0fbdfc009c08003f10121d480420801c550011e8801a04fcf4000a0c85500014080003b085f488018d3b1d8001c029e2000120536c4007221c82800380d9fa800360800d1301d42c801274d6e80006080009508002510b5c2500160804d51014fa0802a08c3025000024803e085d9a10001108040082bae9000090803c039708000201aedc0070080062b0071f480f60af30800380801c9900438881aa828304003c502bd402820800d3f001f48800a,
  0xc9c390011008004c10037d0806408002e700d15880420800aab02892c805421c4a4000808e616700001480360803e09008f60806a935a6c000ea21b7000401bc990021601f6ec026c0bf26c0046080147102bfe081041d3338022e08007cd01642c804003486c00320801b730eea08802419da700004a17a38001e0800d2b00537c8006625d40003e1307440024a53c94008e02ca6000f00800b8d003480800c08111290007988020138e98004607c6740036080055d00fab0804201a58c0032044ed8029a080074f035d2c8630081c7cf00119c8004080293f00bdcc802c08046cf036a0c803c0399bc004c08065b90079d4800248d3c0004e753134001e08000c701278880c4080002511baa080507b6f40004c0803c850236b8802abc976c003c080048144a8c4802608054c50039d0800ab87f7c000c08099310026f4809c,
  0xcb9280060080be5b00040880600b8c68020c1cad200178c0fb70001e0811d3500012c805008005fb00689c80400800fad001524800e08025730059c8802208010af16dea4803c0801931010cec801206dd58004a080b20100032c80543a856c002202cd7800420e03f400480800071050eec800c271524002a107d78001204de44001a0af6c0004c04327800e463252000201c50e00102080016108001850f685502f8080195101f26c802a08026cb0e0e388018090bf4d000048806803cdb8004808000fb78d648806c080473500077082a40a4f58024e659bfc002276d448000c0720f0003801d24000220801a930080dc8062dbf1d800240311900046076734004209dce000a808006117f0c508098d6a4e0016c074958000c080058f0a7fd08044080082100360880d6080155f2cbe0c80800800bfb0063748046,
  0x80002508000ef1bae6900360803f91000e6c8006085093f000050803a06102c020c0237a40016080139d0dd178801a080146f00cfbc800a080c767000690801e0803071000f3c804408025cf0f027480100800d8d128e7480cc080ad05001a1c809c08001392d1b2480fe83d68001060811f7d003ad481a608003dfc6f308803008464270002088064028500002668267c000a08000f1129a20801a5f11fc00d60800c113315c082c00800bcf021ec0813e08007b5004aec81b608007cd00de98800608c2dc007608009070019208008080050b005410800408021f10e83088132da30f4002a985770003e080478302df748028095898f0000248054080014b296c7c803c08011ab0028ec80189cf03c0048050874005a0800eed003b70800e19c2a4002493431c027c8a2cbc00ae0839f01000248812608070f900020c80720613480010ac2a0800ae082a859000c5480660801c4506d20080d2080267b037ee48072,
  0x800f250651c0800e0800b5740a49480460cef88007a10673c000617ced80076084149500032480600e954400080842389000314801c08013f93a131c802c081ed0f0016cc804008001fd00708c807e66fc30033e2dbe5400d8024fa400120800bfb023e0082a0080002b08001370d28c100ae080b3e300971c80e418283401c246eef8001c0686a0001451d538003408004a31d5cb0800c77ea5800b0080de0b0047688082024aa4000e08070a5002c18801c19e480001e08428450000848066082136b0004f8800e0bcb1c000a0806c5b0002b88024051f00003c0841d97000048818c08000131eaf5080e48aa6f8003609cad40020cd4314002280140802ae044324008a01c468001054d8a8002a0843aff000294808a08002ef25e840802a92609400860800db7507b6081366818dc02ea08007eb005d20802203f2c4001a,
  0x800e8700c4a0806048eae0000a3b2914000e2d80f0006a08000fb080016109b58d000c330ec400140805747000df4800a0800137026ad880140808fb7005de0805208005095ef1c4804e0589e0000c08001df00e148802c5419f0005a08000e507663c80f429be84027c08008bf18c29480c247c498002808031670015d88032109a740172089e19b0000c082fa08000f1080017f05582500266e5c0000c415bda8001808ae5b30000188080080e25b000a28800c35f6500016080644f00324c8024da799c00320800209015c98801208029830007ac805a0aa08000163b676c004a192d4000641aafd8003c18048001829668ec0282080044306fe4880060806bff000bbc802a0800425080044f01164900b2373a94012204ea9002a4076e78019a081c66900056c801c10000254c311c801eaa6580001a080013d01ae6c800c0bcad40016080043f00ed188024,
  0x83e2370001688014080bb2d006ef0803a08011a70117e4803c080918500162c80e0082d1f700052c806a2f0f100002080033768c57c8064080038b00e22c80020800089058300800a0800cfb01707c803808034d300c64c802e08004fd01aca0855a08002f500bc6c802865274c035a08001670e1048806c60ab300018080169f24b220806202a3bc00640a31e1500000c8012080172300375080080801279000da080700800ce5065f408026080de9d0005bc806a08005f30085e0800e15bbcc007e743be80022a78224004a0805e690008f080100d46d000020b20ac000c080335f0007cc80060c2e78001603807c001e04830000180f9db00024721c0801200f2bc8008c08002092218308004083ca25000048806008011e70f5ce880740800107080041901708100100815079002ee0886608001010134fc80640804e2b004074804803b45400020801aab0d023880942ae5b000300803c0d000c308068,
  0x2da140008026e9c0003c0d1f6800a6d840740096080269b0553b0803607a0f40068084cb6500011c801e08216af0012588058080166900c378803e0800bf56c2a0482580805245003e3c81b4785a84004224165000740802c39051d888036020f8400300a8d24002801f794001a2e878800340802b3f01c8908032080082101659480dc08000e9080012503d285030e0804a89023d58800c080e3c9000760802877d4b0003c1eec5800380801e0b0732f8800a08021e50006cc801407fd3c00ee0830493000090806e0803cbf000e8c801e0854a570000688034080006b051810800c0803d0301b6a88206194a4c02320800b110014b8806e536e9c0196080058f4f4940802a2118e40014080002b06ea64801c0804f8501e42c800208f8627000028805e080010128ce8480260890e83000080802e080188f0014ac80660800049035958806c028080000e01b8e4006c1b58b4000a,
  0xa08e1800122e313c00780993a4003c46f3ac001e03b1a00190801240002608289cf00068c802a080003d11e9a081de0801639000cfc816420bcac009456b1c4006e080a7e30014a8804695ca2400660ed3c000140801a17004318805e68781c005008096fb007afc806008035410072ac80ee0801319189120803018000250f2940805c68bfd8001e08023b10b38ac805a080a63d000a8880e80653e800fe080349d005534804c22f41c000e0800133059d9880282b3c0802fa083f1850003fc803e0800bb9001d08824003113800361d5b7400b2080e0f90054d8819a03ef44000c07b884004c0d6d3400180800d03302d6c80b40800167080d9c805008020ff0026548070080159100aefc8014080626500bb84803c01eee4001c08106c90005ac802008bb6f10000448054080d04f00018480700802923000924805a897d080012714dbc03ea,
  0x8089cf000ac481ce080026512b0b0832408f8e8002208003d11e8c1c80d4056a2c007039e04c00069294f0009c0920b53000018801208102790002dc8042028a100068067d00004608ebfd500002480120800107011670800e08058ab00034c803a080025704a1c0801a080037300a3c48028080062f00c09c80d8913eb400c205e43801da082882b000074803443d9ac001e080f0e9000150809e274d9c004c0d2c3c000e03ae40019810955000661592d4002408739af0000ec80340800d2d0081248078080009501faf4804808b5e9d000024803209d5b8b000010824c0b2868010608023ef04bf248024080015d06201c802a08005ab00f2d0802a0819639002514800c08004a904830c8090080671300611481227037e00016080037302d47480b408005bf00b7fc804e08011c33ebf50807e029d3c03a808010031a12c480084b4d2c000a2bed8000020800355278ddc802a,
  0x8025bd00108c80260801b3b04f970801c7af538000c08009ef0b2d40803ea0816c0046081359b0000d883260801f7b0011d480060801bd900ea20800608004e11c3b44803a0800599b0a4e0804203f81c0024080079f14a65480182a32dc000e080165500b0f8800c037c3000361daeb4009649da88001c08005ad99f420804e08000b34073c4808c080046908004b10054c50004ca34dc004e0807edf000978800202abb400e4080007113da34806a08006bb43903881b21ad104004806320c00280fda1c019e080a4570012a884086096180018080538f006558803805dd1800306668c8001002a6a8000608002f57283dc8032b0e70800ae28636400282d05c400326c45b800544e6f50002a081e05b00044c8034080a3f1004f14802a8407800012080dbf7007fd4803808032a70009d482040804643041c7481860c4a48002e0828fcf000bf48008,
  0x19aae000fc08479bf00006880e401f0a0003c7259c800100806faf0042d8803c05a570000c67f908014a080155f0013ec8054080685d0002c4801408eb18f00005c8096271a3800060802a9d00b4648036089b10003a0c735c018c08008e900312c826478585c00de1535a00098081aa2900167080040838c2700037880360800e1d25440c817a08000a3080015104684901bc0801f99005a9080260801ce1025c6480120d016000480813d510011b0803a086c56f00003c80023c473801485d43c80014ba9e60001e080d58b0001f4801808032cf0008ec801e080e16100071880760893b0b0000248032080648d00a478802a431a4c00060824781000a78809476bde0003e096529b000014803a08000b3a82bb080c8080e8070003e0846e080ae5900a15c80100809b9f0001bc80247ea32c001401bf7c001808005651362ac800402f784001e0818103001980806202993c0070,
  0x835c7700048c8006041a78002c080052907498080600706c0002a0800371007b94813c22740c021c080003d068f04829404b954002a0801163016bc0802a080017b03defc80aa080019103f418800601dd140016b54be0000e080038f0e68248144081456300031c80060216500012080685900030480b40bf62c0012603b00008408015c1081968803008013f9009088800a37062c000e1181c8006408000b50e8ce082f402587800840f4f500258100001721990080b4098f8800202822f8003c08448af0001608012ca3864002a08091c100e738807c13cdd0001444d718000c08007b5406910803a080100f01c61480aa0ee378019e0fdef400c4080230b00935481c470696c00a0856ca400201248ec008a0800419488bb880220808717002acc807e0800f43045c1880180bae88001408018fd00185080040800c5b25cba880a4,
  0x34883c059a28cd20000a08002950cf8f4800608009d904914080c00800053152ac0800e038bac00360808f4b0003b88042cdf5ac0004083adab0006e4801e08698990002108024080663b0024a8801e0dfbfc0044081bd79000d54803024b92c00820800527102c0082e20808ca70031a4802a0800fad001c98801208013af33548480149b141c0010085a64000e387460009c08175a30021888004080042506e9a080060800a7501335c802c080028701a41c804c2161a400420776a00032081947d000974805e0802737004f8081e80801c99001210822c2708b80212085302700007480244b6164003621fc80001808001f362b670801e08059bd01b8fc803a481b60001808007c90057f080060800029080003b08d75d00660b50c8008c08017cb012580806c08011d100813880b40803635078640812401b588000203097c0018081426300016c804660bce801145872b00096,
  0x8001eb7812608038074e30000a0820c63000eac888408ceb37000074804e0760580024080295d047030801802804000240805c6f001138800a039e4c0002a126600016206784003c080357b000444802a0800665055458801208000f101f86c80fc08003b9009f0c801806a16400380802ce10028cc809c04d65c000a080024bc28da0803008e380000e080364f006184800a8d01b001520dc21c0282080013d0192b884cc08020110233708014080176302d3988058080020904ab38803206167c004628acb800360800ac103471c802a08032a7016668800e58ee9c00160279c0003c06f3d8001208fb2c001e0bd528001e0c591c00e60800be91a93608016080006502f6ac8062b59f300016080195103474c800e0869263000148803a39d16400201606e400360834b3100038880ea0816e170003bc80100505ec0002cc6f50013e,
  0x8862af000140801c0907ced000018803208000df0b238480360b05db90000088196b8baec00a2080415901015880200803ec5001d988012080a2470027ec800a029c70001e31a6640036200748003808005db23b5b880300803ebf029db880a601fcec0072080048b1b4fc8810408038570048e0818c8809a801d421c920017408001190b244884020800a1f6e099c80220710100006080042700585c80e4081b5930000848018093e2cb00000c80380974ec00180800f0b00cfd4801005e8fc001a0833aa30000b880100800a212228888050272978001c0811221000cc0807e08023030006b48018080068301500c800608022b700cc7880120ca2cc002439576c00060c4a70003c1677a8004e0801dc505280c8020080327700d1d4803603757000d60851a5b000084806c08012cd007a94801e01f5900014080da510004d880ae8da7ec00820800107055c988006100001108000ef3dac35004e,
  0xae0a1c001c08802c0086cb5538005eda4aec002c02e864001c193ee400300965c4002408069650017dc80140802225004a14807e04768000340794b8044a08000a7228d8c840e11bde8000e04c5d4000c177fc4004c17811c001841205c00aa57e038006408009fd6cce7080140805d47020108803c0b597000040800af106d1e8800208001df1b45a48040080146f0365dc811c0801b050008748034080009d02c9ac800e0802d4300161880048339a00060080026b08003b302376100385eebb0003602ffb4004c080015d016c74803e080689900b0f0800c080183b000ba8806c57884001420809ff500dddc843e03ffc002601985000006080187f000b2480f45cbca4004802c1b4000cd72fd4007e161f280014246640001808047990097708070065910001a0800059080009d04bc9500181827bc0006,
  0x33e0a800c40842a4b0000608014080a3a5001ee8804004b79800080800a57001b58800a080152b0016bc805408069f700165c803c08005098a24fc801e055f08001a089ad6300008c80040805957000714802c1cc57c002e17398800d8083b3f9000528800208073c100299c801608000fb080013d2e55290024080020b00db60803003c480001a042cbc005a08010931d7e48804e08086d70018bc80700802e9700284482c095eab405860801f010028b0801a0adc0c0028be6cec0048082dcef0000b4802c080398b0118c480220801d1b044ee0803e19210c001e080044301b698801e32d7dc001e0336d0003608008f900980c800a08bc7b30000308062111c4c004608016af002a60815e0850cc002e08065f30002b880020365ec00166d0548000875825800300384f8001602f88c000808a101100001c802808003c700e28c80b6d382900028080af990001e08002,
  0xcd60c00ea080011b012e0080640807a7d0089e880840800b2900177080180802cb3063000803007f860000c0527280008083fcd1000098801608042f10021548014080068501ad2c80dc08002d700858c8042097c98005c080038f08251080e8080130d002e2084382b347000140802519000928808a080122b006c1c80e2100c5000380806dc10024808012462c5c00b2080010f0800119068089000e0ab37c004e76e5c0004801f7b001a201de14003806fb84007c08016b5001494802a0800269331590802c080143b00c518800c020e40001c02aac8002c05ef70000608143cb0013e4803410b42c0044bb20640046080001d08000951e89e9403e080042d0800449004a9d004e7695b000100884787000030801a081ee1d00008c802aa10ff8010209e01a3000014805408011a700201481e40aacf400de146ec800081aea180174080010702d64082e608024bb0012b480e6,
  0xf9ac0001034bc6000749e2e880030611dc80262019e0c02a84ed33c032e5612e800440800989a5abe0807808003e5246cb0806c1cfbf8001e086578f0000748018029ecc0012053b8800160800d8b001ac4800818000058beb44803601a920005e0800125080094300cfb5006605b8d8004423279000481a98c000647a3a780020082aa2d000838801675bf64001e08006c506e0708018080004f080008903f12100027c12e4002208003592acca8809e0800c8900ed04806c080281303a53480c66ffa78002e14de6401581871fc0660a780b4000c089da9b00004c802830a35c006c080285b054aec803c0a6374000c080010d0bd57c808008c328900008c8036c86dd0009037699000041647a80024ad0640002c0a72b8000a080003d0800083066385011a0800bc348ff60806008124970009608048081b4fd000150803e,
  0x8099f100085880420781ec003608002e700d69880540800233080025701125104040d6ee803f482ed20005c08001a500f218806008a10a50000288018080023302bf88804e1d938c0006080279d02d850801008014e30830108036080134307edd4800c1000011a3aebc8032188d28001c0800a7b01ddf080541d914800a80801d2100ebc8802c08005810a3180806a086ed970001a480143bd1ac0046025968005c3529c0003a08bca400c2080399b0023a88064080323501ff8080720711e40006080580d0119d08030111f30005008055e7014770801001dc70005009d3d7f00001082140803cf100043881bc14e410026c0801e6d002048805808009590c2c8881fe080078d00305480320800047080006d03302900120802851001b94802a080f35f000130804c09f168001828c72800060b4ef40024075cb40032080087101b190805a7ff96400420205a8004009f918002c,
  0x24ea08000a080016f080082300cd5d004a0800d8d38a34080de0800cb5074e64808e0514f803800441b80016080030104e3cc8002020548002408007cd677390800604b50c001c08034ff000bc480620800da3001978800408000ef0124e080420800223016b848036080035b15db3080a808002bd0070e08014080549d0006888066085507f0000748006043b20048008001bb814d2081c8370630002a0b6e540012080368b01379880784e14f80052041244002002e4cc00ee0800047080007f6da71900189e4318001e083f6850002048036080f38b000390800201a2ac020a080c6a9000a88801604a1cc00960800fad024a20801808019cf0068d0801808005e780c1c0805608009253f827c802e0800175059598802c0800821007ea08022133d9400140800fb50b194c8010a373c4003c462aec005c080074b01cbc4802a09e381b00001080fa02786400204877fc002e10e3c0006c,
  0x5a411000080810181004880800c08014b109a6a880160804c670054cc8024180000dd07ab4803630454800d808007cd03d9c8800c080007f2f3ac08092302cfc00180800359080055700cc5d00f00801d7500316c80dc46b264017c08058a300050c80109ba894001e782880005c160cd8002a0800151052fb4803ac53a0000620810d270000ec80040fe5a4002008e7b33000034815a7650c000ae2a756c04a6977e78001e080d17100047c80060816d2f000910803673e06401020804c0f00b660806a08102290012cc803e0584300046080c98900021c8050743c2c004005a02400261229a8004204864c01540802dd300c3cc8246080015b440ca08002080110500a4e480340801b41000e7c801209f93000140f5878001e643f6c0010080332500456c8186080010103b6408438202d10005603165400060803a15002be8800a032eec000e,
  0x8046f9001c4480149aa84c001e08009230033a080040803f6501f4588050080109106ed68804c0307e000980803e1d000b90800a4cbe7c00200802173000fac80101844c4003e083543b00050080a812cdf000460e5c5c0006082748b00085880b41452f00360086dbc1000030808c0800281014cc881240800c0b06ced0811a08035a1000804800808024bb0018c4808a29a8f800c4080289f008af0806206469401f6080004f080011503000100603e0940009ecbbad4003608174e50016e8800c0802197006c8080220802e57000c3c80140a528400248802dc00ee034dd000b6081c1350004ac82ee1be128001008000fb0b7408804e080229f0065dc8032080bfdd0052288096080008b039c1c801812773c00880800bdd4e55148018080049315519c800208007792bb668806473a2e00008082bcb7000310802a08024f50048f4801c755784029c08022a3006a7c83183ed83c0046,
  0x801bc5019e6880a80800493009ba88048c6fc58007204456c01060801da712de7880900c8ef800c80bead800720829a97000394800c08042cb0563ec80180800da3020344801e08675001e6080a3010008d480480802351000d04804808214cd00007c801e7d8e3800cc080121f00d370819612009c006e080025f066e488022674b2c002009e174000a080051b777450804e0800ed108b17c805409916a500002480061799a00002080038f3f06c4800a28000039246b88030100001fd615f88068254668000608001e70a51fc85160800511080096b002da100fc30183800880800427253428809008005ad249d08803008039bb007c388012080011508008210115ed002a3265e0003608010030656c480bc083b74700007c806a0801445004ba88074080291103d300802801b270002c080b413000f08801610b4a4007808000f101be7c81f4080023b023b7c80189ef47c004018adf400aa08002392560f08046,
  0x80027700639c80aa08000252a8000808203195c040ec7c9e000180815d0000c080015d01ce188044080c3a7000b50801e080224f02cb9c8066080016f08002b3025b39003c08018b3006410806a0820c1b0001a480fe080010703f740800a08001df367404801a080055d0051b88112080011b08001330a41cd00380801f5101861480c6080215f01850880780801e130017d8802a08003d10078dc808208001e700b6d08068194d400010189de0001255ec0c003c0805eb700045c84ca08016a9000a10803c47753800100800095178e78808c0625c00052080034708ebb480445d0a34008206ba300018176220004e0800d6915a6a481ec2151fc009208031190064788028151f080020080136d002a88800686788c00460801cc905c5208036092dfc00060801543002ad8809c45c510009c5c8fc8009006bdd800a41aa7f0007028d07000c00801e8f0182108008080018508002bd0267a10054,
  0x80139f00c6dc802e261ed000180c29a0002608003f110113480280463d401101a42fc00066b19b8009a08005ab0c9c3c805608005d50053c880220805dfd029ba4801223ae100020080814300df908082080013d031884806c08007270594fc80fc0817a0100024c801e080c91f00024080206315800028023f70000e1154ec007c08047a500036c8026355930001c022368002c0406c000300801eef008a20803c0814cc90000c881200210c801260801c8d00113c84200800335005c5c801e3824e0002e080e91700060c80900b11bc00600301d401224a3c20001c08003e5052cf8808c605ff000280800f0d1c0740801a08031270022f4800a080016f11cf58806808018770343a880ee0800557006b94801e08005c902a3f08002cd3bbc003a08393e3000168806e0803cd10004c48036080057709f7f080580803db502676080381c23b0001608004097b2dfc8258,
  0x29daec0062080bd0d000188803c0c451000280800757002640802a0801d95003e1c80c207f0d80006080d12d000514800c367c1c0076080017b05f98881100805fa1000358804e0804ecd00233c80120828135000ce880340b5ef000fc1031e80032080033b01790c8042080023b08ec30804c0800e750164288026ccbd4c03ca0800c07082c9880b08d34a8020408012fd1ce5f08060081574900037080183568a00012c4ae54006447550c00ba0800c41006480809c08004ff011778801e0884c61000144807e080001f66e8b0800c76837801860816237000354800c08001f301ed2c806815b974000c0800a9f028ce480221028880074066440001e08018e500fba4801e08126f700066880400ce4d8001a08daf63000014805e08019ab001f08804227621c073408183f50011fc8046080016f0fff60800eb389fc007c087ffd300002480320dc0d8001c0951f00002,
  0x4c170000c40c9c8000c08028d9005220802a02d17400120802335004db8803c08001612fd330809602ab940038492d6400240800565017cbc801e08000c108000ef0f0fd1010c0804bad00b53882b408001c9007e50806a6ed3cc007a08074b100ccf880ca080050315f18c8050080074f016bc483d0080668b015144801e074b08000c080049372ebe0801e080337900525c80625fc120002a088a08300001c81186010a4001a080022d095cf8802808072cb017838801e35ef140036080aa1700243080089d6660004608006ad00ae24806ec7238800361fcce4005a0255e800f45c6e500086096e0c00060802291004fa880460347640002d8a928016c080786d000e70801e2333ac006c07bf3c00de08011470074a082240802ff900c338811e08002f984930c82ae080048bb10a008040082abff00018080660801e130007bc800e0800cc703be88807c5cc460002a,
  0x5e560006e760afc002a01f730000c080b58d007ec8803c2808e0002208000c71767b4805c08000a304381480186c9b9c001e08017e909e1e880600803517011eb880220560dc0276073f68017c08298df000250805e07b06c002c1d6fa400340800757547c2c808a080d5b5000840805a0a883df00000c8044080045d47226480640801db30637a4801e0800c5b1b378080262a0f340028080667d00480c800e087f9490000688030185b28002a08205ab000d5480420eaf70000c0803209011dc88048060a58002a08e2aa700001c809656aef800ae0800f6748130c82be0ec450061808000d301b3a0801606ff2400320800557854f50801208001bb01a2fc80165d528000fc0800cb305947880120807d53008cc48030080013301110c805016d26c000401a22c003608f850000c59bb18004408018f5000d9080641b5fb8001a08022b7058ff48022,
  0x80002f08fe4480cc08002b300f2f4831a080036d00a9c0801008ce20001a20c36c00180817a1f001dfc80420801a4d00c418800c08000e521a720806c08004c1529dd8812c08006bb00e6f0819004e57001940800d3d01211880b40800b0300164080060800d2100832c8034080fe090002dc801a03e8a800460d2e3400242a521400a845ab9c0042080008b080021d0410d10144080425b00d6c880aa08ce15500003480601ceacc0018b29c6400060ae62fd000008807008000650291a880780805a110071e88090080933b000c18840e0800eb70a482c822808004bd00a47c806c08008510097d4803e2370c800ae041d1c001e080264b025f10802a0969e4f00001480461dca9000260820b97000304800410b62400060800d0f0041d0802c08e10800d20a5e6c002a0803f0d006ac080e40355180034279330004aba902c00540800cb301982c8006080038b0045b8801668130c03de,
  0x80012508003350104e900020814fad0000ac802805c73c0036080642100ea48809208113390001e48004080023b0800305009b7d007408002e71244fc8006080150b003d18804008000490800059036ac90060080003b05bd88804808007e1009b8881c20a2654033602de28001a0872f2f000154802a3c2c8000247006a80172080364f046f4480840800265080046300b5a5000e4bb6f0003c1a2b5800360945d7b00003482320800047573bb8806808040eb002cf880f675cde400ca08002a500e958c0306babe80036175b84004a0a60f41000008807e08527ff0000f480300810e7f0012bc8010080052f1854cc80420837a090002e880861f5f7400400245ac004408060f5003aac817a088ad210000b0801e080204d09e56481322686700148625500031e0802a7302c8bc800c0803277004bcc8030080224f0043bc802044b66c00460dd8800020080015d1f73c0800a08006a3047a9c806808a6dc007c08000c108002930bc095006c,
  0xf3c1800200d3918001e080e61d000544800a081b9e30016c8803c3195000038080004708001371b7f11005e08009770040bc803608000970800115163a59005a080013d103224802408068d1002afc801842456c00780374940078046584003e0800f67012f20819e08052c9000a94816e102e08010c0805149008d308050079d50004c0806899003198806c53c8e0003e02e35401fc8688240230d2fb14004c21bd84001e22c578001a03476c0082019740004209d4f400a40800b5d0df2f4804c09e99400020c49480024020c9000042043a8002a145044002c01cc6c007008013d900326480780a3f5c001e0800043080005925431101520803217000d1c81d808287a7000b7c824e0303e0004e9f283c009c0801de10a97ec81620816b1700080880160e0c04001e08005039ffba0804e080c0370051e4828a814ff00004,
  0x8001a308001af012ab100140800061048f288576080368b04c964800a0803325028398802a12ffe40002221cf0003c10dcc800960383d400222f2fc800360800a8500a8b4801e080006533de60805a2094e40006813de000981ebd10003a09177c0014080095901e19c800a703b000018083616d0001b0806c08000350d19e88008080782500071881c6080157d0b8374820a13237800368ccb8c0074356854005e17a888001a4a29f4000608050450097b8803a080189d0008f480f608000df08008ad013cf90068084688007e0801b73000844811408033cb00f9c480720862879000040824008000710341c080344ecc4800560801b470015ec800a0800209012be880183b5f08006c1158f000261186dc002e080cbd1002b38803008005515515c880c801fc78018617899404980807057000524801e08001cd16bb008004082c8970005b8803c08011d7004680803c,
  0x80b6630003c88034080004f080009731188100180fd350001e08002f91debfcc01492d82400400804705037fbc801e0a185000020822b1f0002fc801815b6bc002e08003a93bb3e0803c112a2800780800ed10945a8803c5541c0000608004492bcb54809e2a9178007c08007d3002e8080080dfb10005409e463d000008804c08001df05e0b080020828ca5000134801c08244f10001a480720d81b001b208bf39900009482ee1464d000820b7864000c080538301a2d48020086c317000044802e0800f5b002298803808040450016d880366c18ec00f008239270000f480ba08170ff0004b8815008204e90002a8806446ed80008409fbaab000018801e92f664004e080018508001e700df21003e0800de70432ac801c0bf874004e301b30005608005ad00416c8132758b40000408001d384dba8808c08238e10004a080be081a5ed0004a481440ede94000e0f260000100805ebb000f608018,
  0x812659000238801208141ad001a2480527fa220003204e17c0114326b94004608000ef08001330a2be900120fdf8c002a0a85700020080a69900bb9081b4080188f000d6883ce032e0402a00800b15114bcc80040801d0900eebc804801df4c00628dd0f00040298ef0000808027b90030208030080205f00f380804268c8dc003a111f780006037284003c0803ec905b1dc80600803cd100aa7c8072080008308000ef0421e1005450b0c800380800ddb08a5f8803408001b72374e08080083419f0002208022082eeef0000cc801e484b60004238a1ec003608013490018f08020080033d01def08148080100303696080ce080083313bf5c808408039fb02123c801e080041b00dac085fa210214011a029cf8006c080062303c6408064080059f002d7880300800335139f6880c0080072700ca088030044a78002a08023630337d4800c1e0b4c000608016390aaac0801e080929900105c800e,
  0x6f55400124a954000820804b2500093c8048032ba4003608157450000c0801808279dd000090801878e4600290080d0c10001c08096051f6400ae0df208043e08002cf328e7c80ea4f7848001601b0cc00180806b8700027c80780801ab1001494802abac2280030080026591b138801847d0a8001408032ed00c13080240802cef007978800408008dd070a40801208002ab11c8bc80620792c800ac0801dd706ae0080fe0332cc004e6ed418003408001df01fb008012087622b000054802a0b9d7801b8028d0801aa30cfdc001c08446d500036c8006ad2f80000e08000c708001190302a50034080017b019f14c41a08001512c9e088062034cb400d6084cc9f00004880d80801537013638805c0809f7d001a90801c02a258018203250c002204f8f0005c598058000c2fcc20001c0800139056748801224000c001e08037a900bc2880b0,
  0x80095f00609c800e090350002e08111ad000594800e08104e7000268801e06bf0c00420214280024082dd150000b080d8052c6000165a55d4003805a674009a1000089082a10837208175490001748008080275f00b53c84420297a8008408005bf00e13080fe08000ad1bcea480060808fe100074880120894d5100002c80420468e0003c0835d710000b8801008000b54db008801a0802f270030d480120800fef003670804c46573800320803a6d0077b480220804c55007bf080020803b1b04c1e480480f77840012080476f0041c8800c080004f1117608084080667d00059880046a3ef00002240c34000a0800d550243d880140807033001db0801c0db7f8002c080f8b3000100800a08683b300002480b667c48000240801169017ae8807802145800781b9158043c081c4770008a08014c06418006c08013c31413e0800a0bada4000c099dec003804a34400f0,
  0x71ecc000a01afa0004a9904340036082863d000b6081020818d8b000154800c01e3f40024073d140064044b8c003caddffc004808432df00003c805c01dcfc0034080eb850001bc806c08062650058a480067df05800e60806557016e648126080028102357081c0080028311175084bc0803f910017588078080e7c500529881f28dc44400307eddc4000e081c4ab000098808408009d90022c0802e7e5964004e080259f0276d8803804c6b800188914e800060875b1700004c8024092af4003008001cf080043f009b85005a55a840003603a05400100852d5900036c800e1f2328003008021c101dfd882342fa890010c053208001a080028105a98c800a907c500270080044f00363081b00819a930006f081f20206f4004e2f7c90003e1279dc002a08003c708003df0050610004065d78001e05a7d4001a0800355057838805e,
  0x8ee3b5000024806e03cc3800ee0800df35f8b2480360800209026100c07e080411500882c818e0802dd303de088034067980000c0800fef116f28801a08012b900934c802a080065b00ffa080582d777000900803a2b004b908032080446f000bb483d0080069d01e80480d4099afe9000014801c080115916853480320487180070371ce800180cb8c800ce080045d01b6d4805a29178800364fe004006008043a9025c4c80640d929c00f00800b5d1853948044157c4c0070080002f604c44817c025abc0036319b580042080025f0086248058080083f001cbc800c080015b03017480626272d8002e3e51dc001a020eb8001c820e90008602d7240016505ff800240844cf90002d085ca085239f0000cc80b608038c5000790801002a210000293514400de08149b100067080640809b35002808801208006fd0080c480084512bc000c03e3e40084,
  0xc62ed000fa094b16500000c829417c34c0122080003d08002a508e45101500e8ff0001206ed8c006c0803275047cfc801e0801dc504bd488048796f78001004cea8002008002b304d5a880161096d4000808054f7004204805832244c006e080040900bde080721a0e6c000a080108706e418812c08009050070b080808e319000ac0800dff3db3d8802ac184bc004208005a74d95e0804a080214f003b448006170480000416b2b8003808000710eb3e88070170a180042170c1c075208021f1022900808408006a101e4a88012045ab4001c0803d6f00fbf4800e08008e10c62808022080118d3cc09c805c080158f0159dc805e0804f670086e8801837cab80038080344500b1b8802e02664c005c01b64400427b6ad000420b62040028690624005008001df03530c803a080017f0ebc68802008002e301ae88804c052cb000de08021b301dfdc8078,
  0x8000df010b7c805a086ffe9000170824a2b99a4002006fd340006080268300275080066cb834002808202fd0008048056080205100def8807640feb40048081304b00030c806608000e9012240804e08002e7080067f006f5500cc0835bdb00051c82ae06919000460221dc000e85af080040080007108001c9050239000299208c000a70a0d000020aa954004c10000ad0a72d4805a1594e000740800b9900e2d884c809110801a40805551000c208018020230002e130f5c00140862baf00004480281a7a4400320a875800344a01f00036080145900cb4c80120809f95000c00801e174924002a080566b020c7080aa0bb7cc00220c4ae8000e0216ac005a08008ef001fa880940801b2f0010e0800c08066b900562880143bd8e00058080366101d3d080124f968c000208010f3010a6880ca080fad9002b2c806c1d345401da08000ef08001b1010d59020c,
  0x8002d702e33c801e0385580076397cd40026080062b005780801208032ad02d01c800c03fa340064080808d000dd480aa0800d691b1a4880d601be64005608018b90fa1908082180000d1ca82c801e08030910690f08080a1489000220b1a5c009208043c7003a1880a20801ecb006ff480520820c4500024080d80802d3b0740d082fc811c2800066b3464000a03607800860ca0e19000004808a50048801ea08c58c00a417e964001e080a88f005c00802e42444c004a2d04f00102083f6e500023c815c08008f904df6c800a080008901af4080267c852400460391f80006080080f1fc65c807e0479a000540811da700010880c6080031300a9a4809608000c7080010d4e5101003e08005cb00cdc48010080009508000c101c585006808027530040f480220263100024079938008c0496d0007809f50001080affd001780800fd924c000806c08009350065588002,
  0xa8ae1c005202d91800420800b4701f8cc802c080276b059aa4834e0813e8f00059080220808e73005c4c80f6080a64b0015c0801adb6904001c080d27f00179480021c7b700022084344100017480243532ec00061d5a880020163b38003a242dcc00e40940d7900000c849e08000e5010e008054032868003008006850282488014080028d02a59080460e777400920800e1d00b660805406c15800340800101033390807208170d50019ec800e4e8bf0004808108170006808060080033500c940801c080029500ee38804a085614300018480340aa3c4000e7dfb30004c08023c50107888060080143b2f43d88198087d53d000048801402c54000528acbf40018080226301196481e80472e40124165c84002c092a333000034808408018d11d9f5c801e08004491526d880ca08000c70281ac81fa08280f9000130819663cbf4004e0800c1108d228806c08007732b3b30800e,
  0x803bb704be60810c080004325c878834e17e3a4005408000ad08000b30188f501320602a0001a080022303ed14802a0808ddf000a5880c0080063d03c548808a08004eb019c34803001ca84001e080045d005848800a32d714000e0800ce54cc1a88018047d08000608000c75d44bc80ee09b3a0006c08092c500025880088c0af800360f7c3c000c087eb7700005c8010022e84002c088d41500004c800607ed100048080047f01cee0807e0821bad000674847806c2c40104720be40016080110b118800800808035a100199080060acf340052472d400090080069d007b60805603576400b40812c250006048046080021d3ef58080440315b800168143a4006e031010023e02322c0056080035503ad68807c027b1000300352b000060803b9f00570c805027a66c00cc080398b003e2c807024648c00b018680c00e401b68c000c,
  0x6cdd4c00fc0841635000054813e1b0dc8001e07cf74000e0800e2112ab20800408044530066d881462e94e400ae10000354708d0807207b2d4001e080019109b21080820800ce500a32c805c08004a902792c802801dd24004e42c288002a09d832100000c809208a9d0f00005080b4475bf8002222ece4008a080205f085f5080c808043eb0004a0820408000df0277a8837e080a15300946c80ac080179f003b94801808010bb00e01c8042526a10001e0800a9f040b6c800601e34800ae0800dd30018e48026020f60005805cfd0000e0819b230000f4800408006d906068480200829f1100017c80160801b2500132080140800679008f0880842850d0003c08013df038ff8807608000b50227c4800c0800089675c6c807e08905800aa06e01400700985d4003c95a6540210080899500263480300801ad501d6ac800c080139d152bec80320809221000190801c0807fb5000288805c,
  0x2fba8000c0801e0701f57080b8080022d039c00801a15d05400940a23540188080055d130e7c80300c950c030008034c9003a34807622609802780c456800461df4fc001408008290c0c4c800a080011543251080265b918c001612d608004e08004c700324c800608001bb08002e702e471000808cde000700801fa5007c80802c080139d00d478804c05b710008007ecb0007601c944026408029110037ec800c08007cd028224802608257b10000988006080257301870c806a08004d5026bf880867b836c02f21a779800027c94ec001808001df00c994802888dc1c00205751ac00040800407141594804a9d4c68005408005ad003d608024024cc8000c08008270f80c080340802225001bd8805608014750050d4816008003fb00b3c480da0806ceb001078805a12dbd40108080fd6f0009f48034716124008008079a30002cc80c40278ac01ec,
  0x8003350a542880040e3d600036082cb1b000a2c800c3600cc00b008121b1001874803c027cf402b6250c98004208003b969954c80a80801ae302148c834a0800be90313d0803a2f1c2400860809815000250805a08012df0436e4803008210f100035c800a0800025061b48802a08000710e8524805c68e9cc000a2f809800180868801000048803c05a600004a092f35300001c8042080051ba560888192052abc040608078fb0010688014080335b007670800408000971261988008884ab8000a080014b08003df01149d0002024820004631f9140074584314001c08105490001d48038174c44017a02f0b00364080207d001c9880140800443003ca0801c0800a972815f88002080006d024e14801808009c70ed14c8030081345d0000f4800a041b80004e086209f0000b48012080ff2f0033c0803e080319100157c8034b9f97c004e08002a1286a40801803cb700012080652f001c448032,
  0x70b2800640347a0006e080ca250029e4800a1c9b300006063984003602c95800bc080836f012080802408000d301c1f880360800d2d00118480529c54a800240800595006ea0800204898c002e08006ad009480807e080089f9f867c8018019f5c0060081d449001134815e0801b6b0148d88010048af80050394298000a04860c001e529518000e24472400280354fc00086bf66c002e08011fb02f790802405ce98000808011151b92f8806608009f70025ac8190052464026a0869b80186937cd402e208075a70155b88012090245b0000248014029f8c002a080161900732880962bf12400a809073c0054080172301f574805a27f890000a0801517001ddc802008000b324414480180c9d84001e0800dfd008cb080180800293bfd3e080060801d5d0016648042034f70005e6a22c40002a47ef00054,
  0x80076d02952080424ad45c00360a8150000208004e103c77c80120806c1900231880241a08000004af2ca8000648915c00a24efa9800ae05d414003c33030c004408011e7001f1c80de0800107079330802e080006108fdcc80fc0800a97086784845808100730006148114b0f2fc0048080078d16e3bc8010080a2b3001e9c800e1f4318002404a4b0000a0800a6f00471c808408045bb005ab4807208078850007b0808cacc1d8001e06e38c009a080474d0153a880140695e0004c08007ed32e81880448a7d8000ac0829bff000c18804e0802fab03d614801208005ab0594488072081096700027c80180805cd7020b44802a217500002a101e7400b008527f300007c8040080023306b694809208ec4801120d20e4024001dab405840801b9d0014b4800a2aab4800121ad0fc00421770c00038080011b02dcd0803c080595d0129588018,
  0x80268f01ab14801818ccb400f60cddb8004a08008f927cea480340800821005b8c8056063b50048c3af37803be08603ad00009c81b82205ac001c0800de515dd1c8002080f7550002508028080003d080067904ed2100122a5db4006899824c00121fdc480052c0369c003008001b708002cf00906d0006632ad8003217d8bc0016080061108d4c88020080236b00a808800a0800d8103f9848048065f94006e080038f00d858803050bfd800700263e80044060f200042033e44004602f01000420800b3f0b78c4811408009c700173482c0080c9af000c8c80402f2824003e08020b10459e8805808004a30438d8801e36024c002a08001fd0182b880263df2f4002e14e50000ce081095b00010480725f8d80000606494c00a80800ec30c823c80c4395e74006e0800337149e4080dc0eb4e800c208006fb3836ec809a04f8900078,
  0x80008b02e5b88072375ae400420800755007300c00c16f59800ca0803bb9002214823a0802d430305a085b8085980f000030800208007f7073b04808e089bb0002008001a3016510801808003470276e08028030450001a080025908003f500a33d006a30c7f8007a050b9c006c13f13c003a08041ab0004f8802a0a5b04002c5dcc14005e0803ad50644a0802008000fb1a446080960800aa908e2ec8046080a309001f68800e080465d0004e48010650b44010e080098f03a89080c84cc700058e0805c4b01f03c80121e9c4002980803e33002130802c033818001605f6f4000e551b70000413ac2800380826ad3000ad8802e1e5514007a77f0a800ba03d10c00040a8aae500000c80c0080048b37a82c805408000b50ed8ac8006245a78001839b56800180492480038080062f8d30f88024822e6000280802f8305fb508096080974300fa5c8018,
  0x89d8c100004480640800d2d00195c8126082009f000090802a0a24d400421a78b800480805d0b00028880300800455178ab880129171540066086552500025880440803daf0327508010080ee81000ab080069d0cec0066080108500199880380800047080018538589900064f92f40054080e5210003bc80240800581005f44805a04aa08015c080503500814086060800dd52e7234819e0303f800100803f370023b8803c08002bd0452a080500800e8f01dbc0808a01e46c0034080066500db6c800630ee68001e2e2a5c0050080c1e10026d480ac080102523cc7c800c79d43c0038080184d00404c800a6cb8f8000e9e1cec00060526c000407ae440001208057af001d048042550f38004808015970e305880a4080002906fec0803008001a512cc20c0d0080297503cb4080d4080035f26d3b8800a0810b830001bc8044087209d00010480160565b0004e052a9400c6080959f0015a88020,
  0x1ac8e8009a0336fc000c08012df009834800808089810067b4800c0811905000a6c802e0801163002058806202432c01e64d5a18019e084b3b9000074802e080017b824e8080420369840018503d3c005a13baf8002c3403c000d85db270004c024108001208001c1080062f010bcd0036090018000608035330085bc8024080101f00df7480180803925003ec4802008009070027ec80ea7a55b001e0080028d012910800408000891e7d88803203597400405b5f9c000c176244000608005c970788080f2080062b010c4c80fa288e28033e080138118088c801008001390800373017e2d002a08004b124349880184517e800ba0a170c004e040a2800020800f6b02fd14801e17fe58000408001eb00ea90800608003cb21591c80788e9824005a0800b3f00ca808066126504004208018772424f0800608007f79e6ae48054cc8a3c003e6be400004e,
  0xc6b600094ab2ce80098096c58001cceeef00050081a6ab000170800c080014b39f9b8805a4bca6c00480803cd10009a48006046bf8002a08004a9009344800a04cfe000080f4190009c2d18b8002e08006d303447c8014028e7400120806221000d308018080469d004540813c08101a5000138800638469c001e080009534fe00801a09c601900001480acbce62c001a0800f070016c08046080001f17153480d409c489700001482e63501c000f20803df300358c80ea8717780174080008927736080960800e4b722f54816c0802bbd000b4c8006080058f02247080200358f0002817df00003005b4a0005008052db032000802a2bcb1c001c080c7f90006548186128bf80050080401b05a0c8806693158c000a08005f3054c4880242da620005a08082df0027fc803808002c50052b480be82380000ea0813c7f0002f4804a087a9170000888510,
  0x1268600030019840005a081224d00089c808408108df0008bc8046d816f8001e52aed400301501ec0014086c57b00007c821c060904002a08015f710505880dc2991300032081b08b000284808208020e300ac3880544a41e0001e16aa9c003c02760c0006080049d004aa0801a080535d008c8c80b208002c500c1c880c0080cdf70002588138080040908004270081a9044c4ed780003408000f11a5308802c080b015005840800c0802fed005ac8801e5793ec000a048a08005a081f58900012c81564ad7f80002bce8d400720ad8d0002a080007f05e81c8004153bac001a08010690ae880801265ec7c000c0801349000ba4807822090c01c038898c00f6100032b0113b8802408123eb000d208014080164f1572288054081531d0030d0803c4f9eb8002e0804fd90077c481ca080c8e700399882e008014cb12df38804408b165f000020807008012232be9c080b0,
  0x8011a529b8e880063c2b1c00a608009853de9608002bb8ed4002e080016f009fc0802c0806695000298802814761800140285d000120805a2f00035c805e09e970002c04da380028331e7800200802273002468801208001cd0b9714801008009f7001674801a26e5d000180801df500d100800a08004270106ec8096080048b007740801e0800409023754801ec9c4380008154ec8013e0800b6511ce0c82ca020ae802c4084648f0000e0810c02ee7800180759a800ba6809ac000c281184000c08009a3010164804408005fb5015bc801008013ed001974805a0800b1b01a088803e03427400040c4dac00121df6700006080028302240480ba08208850011108018067e000006080269f0013d480ea1bdda0001e080025f0644dc80020a8520000c0804307005d68809c05071000045f41f8014a08001378555dc805608004250072288114,
  0x802ba300626c801e08227dd0002e08006020e3c00640805c75004bfc811408006111949ac8008082ae5300022c80780809bbd000d9c801e0291680022101f640092080328d06fa00806a095ae8300000c8140080406d00068c8006080546d004ba080120800eb100160c801608004630375f080de364ddc001208676270000f08020082430005a15f15400be080223109de008476080026b04e0f4802e08260d7000078827001a80800120b46b4001e41bdb8005604f6cc00280528e400681befbc002a0bc0380006d7dcdc00fa07db6800980361480010082a4870000a88018064ab8005034860800a20832e7500016c80060ae6c800040833161000120807e212e74001408018d7001f7c80820807277016788838c01a2a0001e0800c317c71ac850e0d89180048080a5fb004398804238eadc002a8da26000500658c00024,
  0x8001330800233079421005808000d30168f0805a5a88a400300800097080042d040a050266080f9610017b08312b5f634039c11e0fc01c25b5710002e080f95f0002dc801403f61c003ca8d4bc002a080118d0b77a0800a89ee3c0014097da79000014800a0803bad053f70802c10001fd02f908802e080011500eb148008081a30f0002b480040802359001aac8012080025700c120805408000df60b47880240806c550089d0804a08005d500f524801c47f3dc006c172e2400c80805cbf00116c80760801c810024308126c57e0401dc0853e090001848084123a54016c0800b6f0036548042419bc8004e080050940f2e480320800517023498803c05f65000701b7a1000260808e75000bb4804202200003ac080222100136880bad2648c002c50428c001e0964fe9000020800a08002a10cd524804403fc5c00100819c3900087c800c1610ac00801bc98c00161f0fe00062,
  0x80b95100287480328557c00028080c66500531080380809041000f8080d808005b30e3cb0810238008400b452873402dc050cbc0328086cb030000548050080463d002474804c0800d2148354c80384712ec00040804b7703fa1480300802f05001074803e1dc9b0002805508000900215a0000e080042d00662c80e80fd9ec001e08026c304cde8801a080b25b001e148034082439d0009e480960dee70004e08005d1009894809808002cf0f7b8c80ca3949b0002401e438000c0800f07002730806c12bad8003208000ad05210c80721f4cb000b808007610388e081820800593020dec829e2569e001b2080411100045481141bf8d400f60800b6f005cf88052048f540020050cfc001cc03e0400325d1d48004203d00c0028034d04001e080690d001698802a0800083080009501c85500627e40400028286cb00018080d169006e408050,
  0x876fd5000020803648c53c005e08001b7011da8807411ae50001608a3cf300003c8008083fcb50001fc803408003710d0aac801e8382900044042c28000c0845a25000370800405a0d8006c0800313044f1080aa0828ced00016c80d2295988004c080092500e520802a132d74003c98c1b40080030844005a1566a000400803edb003d2080021c5614001002bd7c006e070ee000180801f0f009f7080a00796500312084545d00030c83180301bc001a080015b0db248802202fd6c000c036294002c0813b6b0009448042026b30004c10000172e5b5880c6266d24007821dac4005408023dd0485f480a81562c400800bee34001e08051230003c8802a20031400180846f25000134801802dc14005a0800a63a1a200810808062ff001ab080420887ed10000348006032a200028b79c90001e6a98b40018,
  0x803c5302a2a0801230ff8400a4071d340064025464004ebbd130003208008ad00745c8028080109d0011c480a82fe98c00b46d0b3c002c01e75400940f737400382af62c0022081643f000d50800c08176d50015a8801acabdcc05aa05b95000260800d2b018d4c804608002ab036b88806e083bedf000134802808015370019d4802a080096b0018d8800e0928b4004003200400500a62c400160802fc300c99080300801f75008fd0804a0800821a42a14801608003d15395b0802c08003b35cc10880640806fe3000210812c0f433800682e7108000a084c1390001ec805609097c9000038803c18e230000c25d1b800120803af300103c813c60a44c0132a2ae18003e08238e500025480280804b6500147c80020800a61cdfef88042080044f00d91c802813167c00aa0800607086420802a0800c835b8acc807e080102b09e83081a80800aa900d38084d0,
  0x80063d0082788262080023b1130dc81220801f510015e0800c0800161072f2880c6044aac0004084ca690001d480060803aeb007008807a0806ffd016dfc80460916c8004408070910006e0807202b88c00120806d610009f8801608014d5014a84808a01cf3800385c9cf8007c0fac5000480800059046ce0803808e5135000050804008010e702787080d201d33400140801ac90024ec80640803929023e2c80320abd1c5000008801004d5080066277cbc00e608032b3000d40851011dc20020408008836c3c88802e0e61cc004a8e3318009c0800089080064d01fe51002203329400360800a6f1241408056059ad4001cb649cc004406bfe4014acea7c000040804f0701d7d8803c0801fbb0b58c0800608107d100387c801e080000d2c0cb880120807af9002b2c80421b4cb0003803cbe0002204b44400960800e750d6d70803c08018ad069ee880300cee08003c,
  0x809b3500c8908070080017f117bd0805a20a9fc002c0bae5e3000004800603e4380018080043f01977880700803a1f00a2a8804a18fe9c010c0800355010e84800c08072ef0004a480065bef7800360b9694009e0802ce900e9b081aa080667300118c80040c3d44002a08002dd00594080680801f49002ab080a0080422904b21080840801e1309922881260802aeb014fc4843e0800455088c20805a081de150000b4800201c1780042080d459000274808e0800a21045678802604a6fc00220801d53003cd8803001d088001208009432340fc80980845a6900008c8052083ce21000660804408005a7020b48800ac5457c00140931fc00480810327000d0480ee080003b18d710802a897da4023602c030000a080071f002a24802c17444c003406e84400920801b2f004ad88018082249b000088804250b7fc0078080276b000cbc800a0800061201480804e1d322c00923ef240036c,
  0x80016f037e6080981e27d0001c27c6a80102080c4eb000954800c080095f1734b480aaa32ed800726a8e6c045003edc400780809a25005c74801608001a3b363e8800c1c9b90003208092410083bc801e01aa70009408005b3024018805c11d710004c080017f00fa38807e08006fb6252fc80c8080d23b00013c811e0800bcb4ac4f08158080e683000100809a358f4400684515a4001e0367c00016080013908005ab01025500242050440030081ed310006fc8002b0844800580233880036030204002a08042b50569b8806008004432b5c78801e08001a558bbdc8044080666100047c8018600b14003a0f7710034a0e0914023211a618005057927800240800175023870813808000613bde0081000800af30c2400806e080b713005f2c80a0080006503723c802a080075515a3b0803201ed840016080015d148500802407bbe8009c08009fd9964808008,
  0x352ac40078080c1cd0009fc832c39c0bc0180da809403ae040ab0001201bf5c002a01c4f8003408002f5009990809e0f9ed4000a08000711667a0800e0800cbb00182c802e1c3338002a7c9f74005a063120002608002a500c3dc809a0801ab9040fe0809608001dfaa613c802c0800757006854800608017bf00b2d0800a0800f5322869c8042080ef710017e8806c080001f09a7a0803c24133800cc086b59100003080f8080051701e0a08124080132d0067f8814c080020b016340804c08026270070f8805acb0304001408006ad07736c81840800293056eec80aa098c811000010804002bb3001041435d8001c0802063005730803e07fb9402a608006fb002968807c0801a7b0279f0800e0249ec0010782d9c009c0800c91013f7480180800107080033d067d4d00ba253a2800260f58dc0064080d28300608480a40493640024031e4c003c0fac84008e,
  0x800065080007f03c9610054080020b0156d880a808021e9003438811002d1d8000a0801b91007efc80262171c80030080002b08000c539a9190294b487a0021a080561501cb3c81820273b8003a080728f00072c8006c40308005602ac9400880800e87004a4c802008001d309e53c8034082e97b000084800802ec7c00420800b570049f081623424cc0010b13dec00540800cb900183c80320800925008180802808aaae900003080080800c770e97a0801c0800e7d00fc788018080267b00175880380358780054091fd1100002080ac0800b1517d5e880ec055190001646ca64028227e64001e00800047080011b03d08100300804a8900072080206790a0015a080043f1050cc80080802737002c14800a5bd1a80150094a280032080098f00236c802809c64dd00000c801a080227f007a80801e080f04f001dec80120800c410113608004080067903cd0880026272fc00063943d8006c0831117000070805e,
  0x2028401320802afb0080908228080181305bea083b408022ed0da918802a1b682c000408006d31ff8cc809c08cd0c004808018ad1403048012080063d0e925080144ae9a8009482fce0016408015910019488172cb21ac00080bd5d7b0000048010080007104916480060d2378002c81d7200004091f6800781b07f8006c218e5000440826ee10000888024084ac110000408006080035f01106c80b8080004908000fb559a7d001208000ef0ed1e0809c08012531bf67880c20741dc009c09b04401ce0802327000910807c0800edb0023e8813408015832bb8f08172094bccd00002480f2425638004c0806ac100393080840801cf3004f08804e6192fc0066080055d01d5208020081387f000620807c092118000e0800c1171b964804808288c10006748082052ed8003210211c00a608054610038b8802646d044019c04a1b4004e080047f01135880540c3d800030,
  0x78488c0094080028d325284809c080871d01521c8002022e98008408943690000b0806c0807835008318806c08002779ffd40800c0800107238d18800a080121f01d40c81a408268910003fc81fe08000650c23d0800c02182800fc0802ff500054080380805147000f50812608010c1016a24810c2318ac0188082e77100023c800abfe3c800121000017859b24c0440f99d400180f70c400580803ed7033744801408451e700007c80520800223080062b00fb71000801ace0004e0800199182aa481c00802bfd000954817608064c7000308802810bf48006604c6d4014071c9b401ea01ec48001224371400920653e0006a2ea19c0014026d7401c008965950000cc804e0515b800140800eb102c1a0804601ed5c0012047250001a05f5ac006c13e254001608adc80056252074000a020e6800864fc13c001087891c005c,
  0x80068507c104803c05214c004271dc4800140806ef3000410803c081dacb0005c8801c79d5e000b0193240009028e3a0012c0818197001c1882520804a2301f86480060800b1500155880221fe4a400c00810c8d00057c820c08032b7003a648090080328d020f2480c40b445c00200801c1300323c808205d570004a0804739012cac80101b8a3c0096080eb010000f08036698f04002429d18c017403822c000661a3b8001408015b503ba208022083aa2d0000cc804ec25740002615e65c004c01f2cc0006044d9000e00803bc302b8508040080033702bf50801a022f0c005a63d8580088646518000c0800049434a008026081d8e50006f4801c144e04020c1046bc01480479640458080708d000e0c81d8080b999000b1c800e0b125d7000008802208002234e52a480026195b0003a1cc92c000c0267e40014,
  0x80009502a2f48228d6d2ec006c0804115026f6480020802197007c88802a080d85500065c80880844ced0002f480420804c1500153081020801fe10008048026080002f08000c70aab41001c4c41a80020080109158176880be08001eb01a964800e08032cb001930804609c2c1900000c808002392c008e567948013a0b1dac0456191fd8005a02dfac005208006b90020d0800c5d05b8003e01eb0c004608009890068d08056081228d00035c802a08058ff01a9908174084375f0003b88010080e81b003c78808685aeb4002e08000130ec4008036080364d008f048054080022d00789c80060edde00036743bd4000e57a77802640800095023210804c081428b000168802608011050f7354800a26bbd8009c2d4320008c220d78003a6c4b9c047a0801cb51d1660800e106894005a0800b8900b470800a080043f00429c805a0802ae302c298800608004e110af1c80020800679304cd88022,
  0x1c8180018dbf918006202cf54008803dc8c002a08000c1035160800c17146800260800617018074808e080283f007e6080d2080a82b00105c801208003f10c8898803608000df040dc483800840e1300006483e852ea2c0002228868003c08932000103d620000c2544cfc004e1b86e00078080004908003370381d1000a083f48b0001a4800c080025919df9480d4af1014000608502550000508058080071f06d9e08096080084104614c80780805297000ccc802cbaa1ec0034080094f00669c8006113118006c07ed200098158290035a6bc7c40004080013908001a50be73500240800257080026901380d0006080051500342080260806781001844802a3913c000040800b990059b8803c0800a137b3e4080240800f4d1ec528800616074c001808000e5035f048008052cdc002831947c000608a2e2300009080060804f2500d95c80080809ce30024ec80701b3e040018,
  0x232b0005c2db668009a08006cd002574805408001b107d0ac801e0803feb00216081b6080b74700021c80361c3758005008006230044c8801808151cd0004488006081222f003334802e084cce70000f080b40801ec7073de881980800a21029d4882580823fc50000a881b03a6c6801a6084edb700032c80881c4de400140801e2f005abc8004081652900234c8008080017500a49c803c080143300148c80a8080023b4e9aac8040080108511d6e480300274d400140814a4f0011448046080006506c570800808027a7001ee0800c08c7e01000028803c0800b93022010808403b828008a029a7c001835507c0082103a40007801f2f000a806fc000104c5e8c8054c01de60002e080063d0183848030080124148ab3c80c008d805b0000248018080370300b4e4801e080059302683880480552a8002c0800dcd183230804e0804e05000f4c80480b7a24003c026bf4012c021514002e,
  0x80003b03f5a080e603b9e4065418c3d4002208001610474a882662ba53c000a0fd9c80006097b26500000c802a01bdc8000e0812a5b0043dc8006080006b02c600801e0806317000d34800c70577c003008006550136dc801c0800cb50d82dc80a227e7f0005408133f7000768804e08015670024848006080077912ca80803c08002f94c35a8800e08002f50242ec80640800419080065b004ddd0056294a8800fcb0248000760804a8101152c81ee0800329008998801c0806ff1009d80803608011d1011fdc80380804801024eb4803a15ce100042082740d00006c835a051fd8003e080170f0022948090080085f001cf480420f41f8004c0800841246e40804e080c8b7001494805c080006b02e96480180813c69002fa4802e080015b080017b00aaa101fe080006119fe2480440215b4023a206ff800060805e75001384817a0833f7300009880160a71e400560800e6b0023f08048246b00001c08000a708002950603d9000c,
  0x8006f71c8474805608006a10032008004080263f07e9a88030080015108001b10146e9001e04fcbc0006080080f2087708020a65950001cc07de800a40616f00030035ed0002a71981c00300800097080023901e71d005e080151f1c47c08006080006d080015b09ae85002024481c001c92258400b608071db00071080120df91c001e0a87f00072080071366571480540804db3005ac480420341e000962e5d04023408031610028948546795c4000040904ffb000018803008029ab0061f8807203e664001a0376400070080f25f0052e080ce0bd4a650000048036c8a77800b20803b89000744804416153c0010080035f06141c80360cdb6000482f9c70003e0aa0d40010080283104c6ec800c084de9900029480200801fa5002a6480120db448005a08000a7059164803c39673c0004080215b063a2c804e080009d08001f710dd7900a8080098f34aaa8818601b7740036,
  0x9ac4280078084e55300025882fc08086f5003820802e0c498c0044083db5f00016c800c08002b3040ccc801e0800be9001fb88004029520001e02550c00320800ac1021b00800608176b300035c809a080033501f140810408001b10085a880d20801ab9000c5c804202ca10008e0b889c004e09d0f8014c081559300044080525321340012d59348000c0433200018235fb0000608007c34098e480360363d8017636ea6401f205b928021c0817add0002308300080728f0009d0805231806c003c08004492c4da4800e08540cd000038807208002a505b04c804208dd70003611e6ac00040809a9d002ba4803c444dec00060ce6b8007a022c7c000a1000061093030807a080a295002ffc80c40d4e5c0048080017f053fac80a8080bb0900039c800e080055100527880340800a750ce1f080860800bfb1e48a480dc080016f28d9ac84381d765403a8,
  0x8198eb0002048018080686300045c80120804ab1001518803eb5f71400480aa3bc00c608a9d4b000020800a1c3fec00120800935061a58803008b1ccd0000188054080178d0bf8e08020080013301b3208010080001f080004f16f081010426e82800120637ac000a41fac002f4c20fb8001a9b71fc0018329764000404872c00143923140052080110b04902083662d04ec002a05c100021c034e780014081a23d0001a08012cc72d40012044938002204d6f400621a92300040100110003808000c1080034701b261000408078830022c8809e053b040120080017f0527ec803656b3d000125cef24007e0405700048214e4000640801a6b12abd8814a080319f008dcc80e00805da30072ac80940820a3b00072c80300807f5b000e4c8086083c2110002b0811435c39801420800b57047a9c80420802dd3012ea080020802e97009434800a,
  0x8009710185f4804416a7140034099b9c100000c80140226ac003008018b301a7bc802405926400c4080babf004eb4802608071510008f8801209108d3000014801e0800c5b30c1b8803653af14001e01f930015c080944b004418810c08007cd029220802674dfac016008001a301b9cc8050087ba400de0801ec508433881ea08024dd0686948152080002f273440803a08006110098348020080103904c2ac8012cf4d0800a20801e2501ee24828c5d93cc000601dd00000c08000a30e07188012080037394c02c803c08025ab0d2dbc805a0878acf0000488132544c74003608a98d10000488036622b3c00022b38f80012080055d1e0394804e035458007682695c00fe2824d0002408086c500632880102052a8003c0801acf106f50815c0801b31024588809c080a7c9000660806e02dfec00ba072e3001c8080078b004600808a12f13402dc01bc4c0094,
  0x800d8100fcc08086b8929400280d61040042100002b0542a0803076f0800066795e040006026e0800260803dcf01f664805a0807b2b0101388054080c181003e008136080017500cfcc83e063cf440022030030001808016330061e0803008000c102c100807808009d90022b0805063c130006608abac10000448030028c94002a0800a310f26f08024130558002261350c000208007c307eee0838a082989d00067c80cc0800c912dc764800a0829a910002a0802c08040b10376a88004082678b0009c080080800dc7165850800408039bb00db18807e2155d4006c49c92c007e080277f0f7b18805602c81c00121b77f800360bfb7c006408020b100e91c800c08003592668a480260669100046034f8c01020800133082aa0822e0807169001c74830c08009e300492c82520895a05000018804e01ac34001208023f9026b088054080c6850004e0800828e3d00022,
  0x8019ed0021c08068080024b02d01080223afd34003e080095906905080be5eae5c0324080005303dcec802c0820c8f0000ac80ca080022d0fa50084740804e3d001158802c01d440003008003770051a0812c08009430253d8800a5aae0c006c70d49c005c32bed4000602486800182d3f680024080014b03d460804c08052ff009618800e08502ed00019c802a08002ab0133a88040080bf8d0060a88012080151f00f84c8006080046902d4f880360a469400380800281021c34802a48fa5800121d97040064080f13700086480b0be72ac0036080156b021140815408029d701de38807a08436130002e482fa08000f1041950827403b718033808019c701dae880360801a0302e844800408100b50008c4801e080cb17001128802a8c9c64001a08000ad08005bf0407e1004e080085d072a6c80060801183006c2880100800af310a838801e6d4b74003208003fda37398802808002f92a1278804801ab38000c,
  0x697ba4044802f10c000e0800d6901acf8803a08007d30040448062322300004001e18000c8080014b0791b0804208023f90563248112080d211002a78802c0800af303af108006037b3400100804bdd000834801814c33400bc080006702732c8016593e50002c06d298002e250614001e01e900002c49b0980060080035f0784488028082c9ad000138801a2f75ec00306e43340024080e80f003694809a0800c310250988020d1684800486d98c8002822dfb8005c203770001e2443dc011e056dd8005c0802a55008f80859e080042d54afec80020802d430415c080a608192a7000144818c080001d0a863c808008002ab01456c808208009711d8278801a030b2c000a08012d10178b0818c084798000e0800c41009e3c801e08028d90089e08004080229f0939a8801421f730001208ff18d0000148012027b98002a080541300aa8c800a,
  0x1bd54013206ae4000a208013f3000c1c80221205b80090080ba17002fb880060802c6901407c80441c9a5c0030171d94011a082dfad0000d08034051948001e551094002c03a454000a2eeea0007e081989100174c80680800251b3431c814241c850019a081196b003e4480760a3d7000360804963000f6c80c09e8fec001201eae00006080118d009c2480e60803cb500b6688046080427304032c843a08125ad0024b880de2aa9dc000a080cd970004f880126d3c74004a08017f5001000801879cb5000603f497000121868e400280800be1002cf4802a080166f002028804a0f290c009c081ab1300022c81b60805029008cb0803c5cfa6800340954f00072495ef4003c46ee0400200801e4d1744cc804e0800c895d79b8803c080a2d100b080811232fc34003c3b24c400e40801979003da480e42e9c740038,
  0x801ad50070a4809e08c88d30000388052080e75300144c80380c36f400160804fbb004ea880445296d0004e080127d001ed4801e035558005a0815d25000434802402f1ec00d208149c500050883f608169fd000b8480c0080312d003c1480162d43e0004803ec700056038d74009a080406d00777080064dc66400320373c000300801d5d002f208034047388008c0a96a0003c02f558013008012b900121880b008001b700c1e88126b0d47c0088080214f08c7e4800c0801d8902d78c8014063224001c0802cef0a4b8c8012651e70000e08014cb030e5c802e080028d0e581880860800ae706f814806a08009eb00163880b40d78b000e6222d3402320b8ec00188080098906dd90801c08030a3075378801e080011b08001b10184d5006608126590006f0802a0971179000024801a0800b578308d881e005de08025008473f900004880203cf17800060806c77001b1c800c,
  0x30d38003250679400343a3f14005022b61c00540800239011f9c813208055a90297d0820808022630580e082c0adf7e0002e0906e4009008000290d3704803e09fc68000408012710235208036080101f00f93c800c3586bc00320827473000ed880900800c77003448803a03342c007e10000bf1d5e78801a61787c001c081027d000e1c80200bc45c013c0809efb0016bc816a0815583000bf08034a4ba880014080a5cb0016a080040804549000e5880020805df10019dc8064d5d554006e08014991125b080be189f0c0072080036d0074d080300801f4b084630810a0bea803000004827008003ad00406c806402a1ec01b6142c38000c08116f50019b0802a0ad40c00ae08000df126840802002990000720e5054009603157000040801fb5062d7880b408000f1011b80801e08002ab012c0c80a408172450016fc804e01d56000ca082bd6b0001bc800c,
  0xa849b800a02927280252080109d032724800e081aad300047880d802afb800640800f0b05ff70803603cbc40098080085f013f4c808a0800049051d00802a93efa4008e080076d103c50802abae1b4004a043a3800e8080004f08000b51e0e89008a08033830594e4803608012df03ff7880140805cf9007ab0800cbbf7f80058080254f00292880140801ea103734080fc2d54c8002408005db08480080ee08001cd0ccfcc86063f3c4801740a089000121fe4ec001408031db001c34801208104ad0001c0800409b9dfd000018800238d9dc002e249bb8001e5d8a5400080812cf70000ec80041f5ccc002a05457000c603873c001404523c00300802089005dac802a081bd450001d8804e41882c00546eeedc00182085bc004803104c0124080313900708c801a019858008406a0400094080acbd000468813a0c4c0400be,
  0x28c6980026080047f0036d4802a081ed8d0002a8801c0828ca50002408006081280b0000cc800605467800200933e0d000038807e3b759c000a0800ef93abd98801e080e58500125480f008000b507163482cc8a133401d2080015b02670083a2c27edc006812cd5400d8081417d00134c800a9cc5e8007a176b040012080229f003a7080a0080159b00fe1080022395f400100800373045b34804a127c88003017d47800040299100024080003508001c91c0bd90030080283d02b5d88018080093519939880080800065027e4880a8025ac800420cf694006406687c00382c054c001e01b08000d2029edc00040803b5300072c80380806bdb00409c80042896bc009c25f1ac000e0a61005000008805426c9200132032864019816c03c01ae08024170c9210804e081152700111c802608003f1062fc8800a8cbdac007e080033b1741388128,
  0x801d890025f4805208001cf2bafe8805c04cd20000c026af800a00801979026388802408026290007808030080023b027a20805c08000a703c0c8808a2d9604002a080016f14f00080540800161080046301508900189bd0b80048156f5800700800239120a08807e313464002c07dad4004e080025f019bb880460800fa70051cc85c05120ec00f608a49e10000b08220080120d0054f0813408016090242488030080269b0053a8801808003fd0971988012130114000a5f3ca00098c54a30003a0809d55001644800c4e2ebc00060315480018080075701306880080800359007dc880042a54f0001813e1e0000e08002ab008324802888347c000c04f89c00741b991400540801e2f02642c81c0080026b21452484700800d130b5d6c828c20b3a4002c0817e15001d2c8006b9c3f0007c0800047069e58806e08006fb0af2148018d6609c005e09ea90006c,
  0x17c5ec00422a777000c8080730d00332080640663d8005a08016191d6b8c800c080172300f1a4814404adcc010a02b430000c157a78001c020ee00026270994001608006230116e880e610000291e094c814229b6680074080feb3000d1081b408000e315b268833808364ab00044880160cb3f40002080007f14e018802e080277f0096848032113c38004c080217d000810803808002cf115c60808404dba80010080dc9d000ee880aa0813fb700046c8214080391d0068c480320805e0d0021e88030080013318f0088004080010f1ae2908014082ef87000a58808e0a34bfb00000c801e080016f02ca30802608027e300068c80340fe994015c040644041c04a33c004c4d81f40098080153d00c1cc808a08002c501f4f0801c0468180018080042d018be8803c0818c7f001e3080060f8e5c00604e1df40014052cb40006080019102d5508036080118d0288ec8054,
  0xaca4c0306803358003801edd8001608010af001eb4803e0800bc300575080160800f4d1aa114802408000a708000fb32795500080804787000344804808004eb06859c801e080fb75000320800c0319d800300835df70002a8800c0b19d000de08016150016848060080b0cb002044805eb1f0180144080009d035310816e289e9c003625dbc800380804219004bf8802e0845a670000b4805c0bcaea9000004801e0801a7d0897988012028dd4001c093a7400320801b65000e1880480801511003bd8801e02bebc00040800b7b0025d4801a08009491f504081ce0835b2100023c84628482a000180801e4d0024508010080044997d730803808029ed075260802a042adc002401dcec00420802cff001e808028222b7000f60800d13005fdc800c6d416c00380801d53001894802e1580a0002c43dd080072080017b02ddc4803a08001b1abf270804a0802e9d025e748018043934007c,
  0x2fb1400120f52b000561880ec024a082d48b0002708060080065bc87d508054823e1800600800a3101ace8802c0801a3f004910808a08056e7000ecc8082ca10b8000c08002411d8fe0808ad12fbc00141265fc00520800fe908e8c0801212c00c003e0804ee9030be080640800f4f0394c881f8b2d9e8005412a440002608000fb54e69c8034080069d076a948078084720900024c801a08003c7009278803c12adf000dc0803cdd0224588024985d1005f408032b7000df8801e080159108baac803808000df01d7748012d5d7a8000a08041ef0045b4801a0800a3d0024d08036087d94b000044800c120014000a080f75500172880320800ffd00149c803a085090900018080500800397017fe0800a085ba4b0002c48008080115f00602c802819b75c00686b3a44001208010f307c8288048080ada100044880e40803d2d041a208094080334705c7d880a408009f500787082b00e1090007e,
  0x1b86a000121869240048044fdc0020088904004c0544d400a20801fff00a110815603597c0116ab17080048080683f00107880060802af100175c802a0802c3904e5c88052080213500108c803222d000003c0805bf300360880b80802b6d00c798822a3e8cc400c60800277037bb880ae8b688c015a080000d119fb881920834baf0004d4804208207a9001380800c0582780014080d661001f408004ae7a58002c16cd60009605938c014e0800eb90230e881a0db3568002e159f9c00260804b490087d0800a1483ec00261c9a30004008022e1000db0805a4e287400f627ebb000262eac2c0450082df250005cc804807b20c009c08011270077ec800a0aa6b8003602fd6c00240800355787a9480323d4f500082080009d020634802a080010f08001eb058699004805bf080006022ca400320559880022,
  0xd7ae8c0006080063d58db588034bf01f000020800fa700af1c809a0d5bb8000e0b6bb400282d2cdc0056022820007e3f4aec002e071c28008c0800e593c6d1080ea0808b5d005f0c80ba42371802520980b40022050f40001a08024410d029480720663b8002e07620c004e106950004808000670341a08012030e4c0110070f4c004e06a0c000300800481008a208082080019101d844803c13fac4003008031990008c48002266b000034034488001e7b31d4001208000b502857880360e628c006023a12c00b40804c5500693c805a0807e4300ba90807808004fd0a8c00800e09fa0c003a08000290c10b0803c08000ef0459d880ec3b686000a00820ce300072084a008002510800419018aa100d806e3f0006a080c3830006e4808049b47c0012080122b17a598800a121d940062a376200040,
  0x87d58b000048803c0801feb0143408008b7cf700076080147102088c80127b16e0003208024d701c63c803408047830492b480662fc688002608767f30000dc8372028df801ce47fc8c003a08095270001c8804e080f3590012fc807a1f2508001c080002f976800801e0800c0711a594811008025f7006f948084050554008808001af08004090092f500121dcd7800200804c61000b1880164c470c006208001eb024298801cd3260000540800f5b00e50880300802c69034878801232cc3400061249380032086184900014c80180801af3049aa4804c08000c10937d4801e760da000d21d4f3c001208007510024788024080028101e810811c08065a5003fc882742800003080009d7dd2f1000c08032f906a128801a08078d30038b4806a0a305000922e2fac0076398700021e1d142400ee514cc8012e09b84e500001480349b883c000cc85b84003881390401bc,
  0x80017b0cc510803e081cf150002cc804e0802c5700101880840805b2b016db0800a0801b73004cec8030080004f0b20d4801e05f280002030464000240800e71006c0882a00801069007a08846c08024050db360821e08018f50125ec802e080d27f0001688012159d2c001446383400181f2364008e080050301bc3080060808405001d4c803c08002d701dd6c802a08003ad04b82880a8100000b08000433d9cf9001e01c7dc00360800dcd008b2080302d0d80002409c648003808007790548188006080010dc9456480c0080561500046c80240d8c7c01723dd73000aa080083303640480160800b2d05aff0812e4b730c01d4082869d000154826a023ab800accb5b60001e0846f3f00003c804e08000a302ee1880541879e000142419a800127ca9840046080044f059808802c0a9a3000400800a9f00315080f2080ae9d00251c804057177c000e02c77000240e5d180118,
  0xb63ff000701827f00060bcc130001803fb40003808093e5007cd0803408011811224d88134667700004008236ed000180827802011002200bd63003183f6f60002c0fac4800120800e4b001444801e08fd380010080008308002f5032149003c090f60700003080e60800239080050b0069bd0016362658001808332170000a8801e08029050909cc80120978feb000018805c2f2e10005a0898bdb000074802408007610133e4809a02cca000380818749000230808a08123d900237481da0a1e5800701279f8015e057de40046044d00023008000d3080019918842101fc0803373006858800c081e7eb0016b080140801ca50053f8809a7f383c0078b8b0cc002a08004439959d08020080da9f000250801c082ec090005288002032aac00160808cad005d18800608007db009aec801804040400bc08369c10002ec80240800b9b118a2c80968e95a000900801073034f008058,
  0x806dc10004ac80220803335000ae08008219a3000040800b9373261880380800089020558834801a2e8001208585af00002c8046569688000c1579800018080009508001bb0dfcb1001208001af08003b301dd85003c080fb930001d4803e0200c800540c31f0001e3c34cc006431037400aa041e180172080227f10659c80920aaad000722b39f4001001c11c0014080189d0d378c80122d4b2000100af44000780801e2b001410808c29fc680438080b2fd00065881f808000c10b84f880464106c4000c08afe40006a18f38000c08009ef976590800c081263b002bf8801216f4340002179d7000288a6c000042066d8c000c081578700041480de09ddc13000018800808040450026a880f602138c009a08000170cf678805c01c64000060801afb0c0d64803a0800d3d05cdc0800c0802d1f02d8e8801e0800cc70c5cc4806808006a139b6e48006,
  0x8bcb2c0052081192f004740803c0802ba90281b8802c141f5000540804f81006b9880062ff02400c4080110b001194802c08007bb07f30c8036081fa0300043080b8225a8000487a1e70002604c8f4001e24fbc8001c08000e38d027083744b0ec800883304c8017c08001854eee40801208147a100100c8066080763d0009b080180916d71000020801c096507f000018805c080017f0896b0804208004a354c4dc8030470ddc003608072250075a0804808001b7013310801c035bf800d20800fef0571bc80201d248402200800097160b6c8018077334005008009f5006b0c800c0dcdbc00100801acf0cc6b480d208003b9019668807a0445cc00580810217000a14802008008f50dae3c8016c0e2f80038080244d008c7884b4080450500042080cc0802f6f01e0a8816e2207640014080144d01109c80120800d01244de0803025634000460800199443ff480022df7900006,
  0x27c5f001541bbf580018d8a3080002083fcc00d20811c03000410811a0804511004e2c804c08121eb000954803c08018f500dadc80360800bcb001f20800c08042f100085880269dc46c001c0801d9500a1048012080009d080023301692100ba0801727001ddc8060035b74005a2832780030080155f0014b88020080fd99000118801c540d2000180804819002910802a3fc20400740800125932204802a0801cc90111e080b4080011b04a068807e080153d01fa2480661e2b700090080067903df108514080010f060e88800608001a30800503017a8500aa3a58180046082731d000c6c801e08003a91f95008030080563f019ce08042081bb9f0011f4801a0800d8b08a908801808002cf080036d015869001c75a680004e08b08b700003c801808003a10823448216071478001a0808b090008a480720362f00036080eb630023548006336db800223cdd94005608f751100003880b4080619300a7e0801019f680000e,
  0x2269800260803941015004802a57a2b8001008024a1008cb8805a0c64d4003808024fb000b6c807208214ed0001008016047784004808024f507eef4805c0800d2d02baec80309c53a400820d01e80044054e200016080fb4700093c80120832abb0000f080a40a12b21000008807c08017ff0c38d080fc080decd002238864408e658b000010810208019a30013b4804802bf1c0162098df8000a038db4000208000a3039260805211f82c00240800f2926c5ec803208005f30090d0802233ed3c0026030d40001e080b939008d7c800a0800137462990807208052c900350480121cb5e800140801bbf00a040802808601d300027080082c70e000d20800d790017d4800c080377503cee4801c08001cf28a0dc800e13fa3000040800eb1059028800e081290700019c80ee08016390022b080900808db5000210801e33bb8c0012080d397001c5080f87d60e002da0829ec10001a4800e,
  0x8029bf001ab4802e4e5028002c0800283092c00806416303800080c0d78007c062730001e076644006c0800eb7006d5c80020a3c21900000880a00800a3108e3f880426f07d4016a3bcc8002e01bf54000200807685000280823408001e723cd68806c050740026e080006d08000c50df82500240806553001a7c800e08000a71484008022109734000202db18002837c3c8006e082b60d00008c80360800d03006620801c0821adb00019880c60c6d2c0048c1f4ac00120804963001338800e2ad7b4000a46bc780024107070002a0803fdd02391c805a08d5d2d000048806c08001a308005d500cd5100143a8608003408002b307efc080d4082dbcb00029884f019f5a8001408da30001e080b72900013480722eafb0002808004c1083be080c00804bdd005d6082fc2936680016080185512b04c802c080022d3b8a2c80ae1d7b78003c0a24300004,
  0x80092b014f2080060804fcf00aa2c80240541dc006438a6e4000e032f680040022d88022a02c9cc05da08009050023a0801812bfd0003c081ab43000e28805608e3af100001480840804d290027dc80c41348d4003c096767500000c800c0802e7f0156e4802c1063fc000408040a30017c4803203cb08000c08002dd0093d0802a0800e1d26e154804608002ab04c4d0801401d3d8007e080041bbcc34480160800dc709a560802c1002b8003c08003e50da470801c198678001a080045504930c80880801d9f00cf848054b2d2a4006e08f99000e8030840004e46c794000e0775b8008a0805da90037b4820a1260e002040800c3100224881fe2f575401fe08004cd206ea08082080fae70030e48006d62e700018acb360003208012970715cc8004080028701a844802a1c00e00042082738b00038480021a2d4800a6023c4c002c,
  0x9d480f000018815608007bb14b89c8054081a7ad000e7c801a0901a0001e0802cdb00e0ec802808177b30001a4802c463f0400409d1e5c02f40ab06a900000c803c08477a9000054831e080032b080058f0046e100fc18d12800360800b5104a78480541e1c74008a0803841008ac080328432bc00483509a40006081298300044080221cd0ac00265a39d00048122da0002408006fd045458803c08055e701f3a0801e083cfe90003bc801e080549d010ee880400803b59001218805c080022d188d10803076cd500084a42fe800060c31f404000800f170584dc836c105edc0044080166f001ea4800ad8f46800180801c8b001a888020020638006c08005cf056800804c082bef5000228802c0800cf764c3908078410a200046031f44002a10a4c000321d6d1c000a87f2b8003c080059304ca7080140dd3480030021428007608000b5021264809e,
  0x84dc5f000220803a427854000248e4e80030080159b00b9c880840820627000200829262a9e401fe08002570578a08186080018d20ac24810e0801bbf001c98803608000e901b66c800e5ffab0000c01d038001e09afc4001845b77c003002705c00060800ec31fec4080a008006c5006300800608185270000e480380800bb700d46c80307a413c006008000e3023d04803c08036cd00130c80242f1bec003a080008b233cd0800ecae1b4002a0800b511012408022023c7c012e0804aed0038e0809a08001851070dc805608018490062c0803a36f41400560803c5b009ee08448080023b03651082005345b0000c08004cf008c48800a223284001e08022a301b5b880540da88000ce0833acf00007480300804bdf00059c8024a0109c00182a0d84000a08029f30042a880380802d430062c8800c080429d000af08084758b5800348a06000024080061f04f03880a8,
  0x8007ed002dfc8078d1c394003808079a300028c83a6082ae0f000888800c080049d008bb0803c0801e3d051b58804408000254aa670800a0800529066354800e08004ff2c89c08024081ccb10000f88022979bb400a80804c1b000654806c080023901e3e4803e0800035080017b0b5091008e0800515003eac805a3b10c000120820cc3000294809e01b4a000180800b03002b3080420800edb0443b4802e4f54b00402080090730fe9480500825dbd0007948054080a2f70005a480241fc08400460800eb7027150802608000c5064fcc806608f458002208001e7cdba448026030de802f8220ae800e4080038b019050804813a7c000740239a8001608000fb0ebf1480c205ee38003012be58002a2c318c001808002f5399c74800a323190002408001eb9ce268800e322c9400540800c31001f6c80ca08033cb00d7d0823a34557c001408007ebcd25cc8010947ba4001e082f94b000528805c,
  0x66cfc400180ecca400e2080251300bce8804e089e8c0240080006708000df229af50012082059f000a68856c0803143004b5080360369c4006a3000003b8817080626c542c0004082169100059480d208000b301fd4080267c2af4004e038f7800540802867070550800a478464003e08017b9086de0801c0800cc700349880260f607c000a1bcdf8003c080e219005190802c32afb8000a081357d0000fc80260c8e58003a0c033c004413d344002a0803b030028288022080c89300726c802408003df00774c81a63774d000a271b8a400040803d4302c76c801802d39c007a080055d0098c081c212d5ec023a0e9a380004080017bb229c0802a08015411dd6848002060e1800580620e80008060ff80064220e60000c08002a5080069d007789001808017d501c42881260801cb50021cc823601fbe0006c653248001e08118cf001664804c,
  0x8001b7388be48054080570700bab480ce0800e590bbea080a0080020902fa60c0900802d4901a340801adbc55c0034380000371fffc801e08aca93000078800c0ab330001e0eb8e400320310d000480818d730014e080d6d3f08c007a04e98000300afba0004808000950340d0804e5f15140070080025100c6848188080340f0117ac86a201fcc0007808015c11360f08048080049d72afc0803408017e90028688012be13f4003c0f858c001e079b00000608006cd0d728c800e0fa948001602f244001a08002ab052918801608003a92b13348048080110b00174c804215a33800b608095b70003dc80640812fa3002e5c800c08017cb0021b48014114e2400900ba85c00220773a0003c0800aab0c2838806208002d71b48748016425808000608fd84003208006170061e880c0080149f004c188046080af7f00038480c00278040024080b0b10003e4805c,
  0xa4524001606714000aa041d64007e0801ec70d2cb080700800083089670803c08003770874388230080064d0f70a8818a41514c004208007cf0d8ae0800e03e6e4001208297670005208094080010d045ee881e29c97fc00342a2c1c003c08000ef0800269041215001ad6b6e0005a01cb4c0022080214f00eb68840e5832b4004208001cf022bd880541cb36000021a5aec0054080d0a30081f4804808000430c5ecc80541f2374002808005d1506ea4802c027a6c008408006fb01ea3c80665b24c0000a08016250244bc8008080fe950015a480b41df6b40034080020978066c803209e99f10000088250367e18002c0801ec10080b080a6d2fabc001408030bf0006c4800a0802bbd0a50a880564785ec014e081223900072080329dec7c00a6716d3000c0080098f00333082e208036610050dc804a331d68004204397c001e0808ed3000938803a,
  0x209274001a0800e71012ae8826a2a49ac037e0a0a11f000008801208001c9048ae480049bda44001208000431627f88002073b44003c34bab4000a2fae8800540803f8b011eb08078080015d080044f02112100d855e21000ea098808100000c8302301648001008001070719288018080115f4efee88074170c20001208013c300617c80166347700024080078d217b18800e0ccdc4000408000ef08003470143950096189648003e04298c02280befc403520886ca70000a880fc523b30001e08006d9329c648008042e5c003a08330410002d080120397d400a403466c00fc5d3f5c00120804d1b000aa8802e08005bf00b13c8006721ce000360e612400420801343010bf0801a17ca640096184b10002808001c9008e80803008037d503b1608024080050901cb78801a08003c702687c80961939a800ea08004073a07ec80820805029004620801a,
  0x800083080024b02188900380d2f58009a078c240038081302b0008448022080dded000e4080bc096d34500002880a0080016f00f16880c808001bb037b6886c40738f00056084bf850003048028877efc005c083ef450001f4800c0802635008f148064081358900048c80480a236c00420806c83002328800e0800c9100122c80240800e9b0083a4804e08273970009f8800a080046301491c809208eeb000220800fa10015b4807808030290027e4800e08023ef034240803c870f58003a06cf8400fe080001d08f218800489a93000060297b4001e711048048c02e2f0001408001f300b8b8805acc2174007c09dd0400800803ed70097cc80840823e2700025c820808642d300002481e20589400036080045d3b390c8022080a0db000450802a08006f700933c8008368a640006080107b4063608010080011ba63e00801808000c708001671e97b1000c0812671003b88801e4603d4004a0800a210310188046,
  0x807e24001e080128f3d9438809a08008ef001a9481ee063a2800de13de54014e08000c1080014b0c1d71003cbf842800146f71f000580801c450024c0803e0492f4004c081ce970003fc802008010f3001f84801e22dd100010087b70005a44dcb4009817080400c6094df0b00002080100800419087d80809c08487ed00007881e804bc8803300802e97006cf88010054d08005a0800dd519cc748012190da0000c08212b3000348802a01c7c40012080b1790040b0801e08bef0300003c805408001a50154a480061779600044080065b002df88004bf385000a897a7c0006808028ed02d2908030395b3001ba019f440140078184007808114b900241c80a6080a9870023a0806208061c9000b5c8064080a2070009e4803e1b02d8001e0811fab0000dc802a0820ec3000c8880280331380048080009703ad888086077ec4000408001b1af8ccc801e,
  0x8010f3041f8880540801efd0e6010813a0801b47058c24833a08003df02869881a00800dab097ac880060802197000ab4801c094af4002c08011390ccd34801c080122301bfe4804a0800cbb002e0080060800407003944803a0800d1f055980802402284800240801a2d0a20308090080143b006b10800e059b940022080132d003bd081680fe160015008001f7020a008110080083f016c60804601e30c000208211b1000070806618d384001851e20c002a8cd200005808000b3605c1080860800b6f002d3480760800d0f024f1882d80869b6b000068814e08002ddcbe6a481700f96640016080008345e400803808000fb17f8d080340806ef9005b6880020808a2300539c808408b0e790000a4806a0876da100007880200add55b000008805208016f70025148012080157d0015c0800cdb71e8000801f6d8002408493c100017082ee9a9fdc019008081c7000bdc80060c3a08003c022ef00036080150500c48c8098,
  0x801525005d488032082c3db0000dc801c083f75d00006c811087e77c00049cd50c0012026b20008a03d4dc01343c179c014e0801021015dc8805a08005770182c4802a0800971032100813a033d84011e0802b6d0cd1d0802c539f6800420800fbb00298c804e8cea180574045c30003608030d1002244801439b92c001c080025908004c100648d0032080ecbf000140801e1d63fc00300c0fd2f00000480840800b030141f4801c08000b508000bf02183500480231cc0008080033d0cd54c803c575894000c0800167034e7c801201acf000340825a830008e8807a0803a4b0009d4802a0803daf022360814a6606c4008a080f55100569880b208029a100120c8020080715900308c80060801d3f0961e8801608007270043bc802a3aed6800a2080079d004ee480b037157c019e08099cd0008f8800a080ceed005c04806c094f23700000c803c080058107dd2480300318e4009e0a744890000088178,
  0x8009ad13d8bc800208006792cfba8800a626bec0056044ae800ac0821eb90014708012087f2d100003c800c0815ddf002424801e1fb4c80042057fb403260c96e80004080004f08000e964b961000605103c0024081b3a10001a480020c11f80048565f48007202b8ac00cc0808d910015c482800803085051e7c801e036c0000303913e00050138d00001c85fed8002a08019b104ccd48026456ba8003408024d9008ac0813808006418457f081dc0801039002f4880162487cc004e0800581238710800e04d6bc00243dd914000aae3408000e06e18c002e080b9470010208038080aac90003d080be080fd51004a7c822402e6340078b6635c013e7a06c002d408021b3001188801808caa8000e183a84002a0810bd7000218802e1b4a7c0002063c98003008093110031d88018080ee490013b88058080309107fde880a8,
  0x67860033c0803c6b0088088060080023b0d6e18802a60264c001e0801a4d1126c8800e032f44000a0d0c680014080028d007280801002ca60013a080694300103480a008011a5005d54800804a8ac0078401e6c001c028a6401160804dfb007708800a080148d00285c800608006a1217c68800808008dd013dd8801e0800647005c5c802e08002e3006780801408020fb00789880cc09c74002260815601000bac809e30f5480154080378d018510804e4e855c001a08518a50000408012080026b04cc9c80a0ca608c00e60a6c1eb00001080765f76fc00da2813300072080c24b0006ac80660803feb05ddc0811208168c5000e34806008002570076bc805008046d5024ee4800a1303c80018080b5d500298880d87b10f80194080045d004be0813808cec7100005082ca02909c000a604458007408001bb023aa080180800d6985a690801008001d300e79080180801ebb001260808a,
  0xfa59000200804f2501f8b0802a4dd6ac005a082bc03000b0882561fc05c022e0801619001ec0802008002cf008c00801213385c000a1260a8006808001eb12b40880420c50fc00180576dc0046411d9800329df0ac00060802ccb0027e88006081cc0d000094805a02c2e8002201c9ec0078080259700090c8018038dcc025808a472b00006c80620415f0000c08000970689f8803c0801b4100a06080120f1bbc00641856640116251078009a1143b40002db64d0007e20533c0004a109040024080dbf700029480f801eb3c01960805135013db8805a5d1adc0008218adc004208008db0022a08070608c40002608001eb30d4a4802a4993a0003608005c9035a048010c46cec003c08038dd00201c8050080005319f67c801e08002dd02b340807221913c000403149400b60800727005bb881e4,
  0x8000533e0a10805208011d10225cc804e524eb0003e10000ad5a70fc80040800481159bdc80500b0ce4008408006b908006f7003ebd003c0800d3f0420f4802a08042dd001e0880a6b81094025202cc88014c4855f0007808000df03fe008004080214101e1f880560fc25c004c080243d0085d4800e080015b18ccf880300800fbb1ec51880700802afb007098804e022e9c00061cbcf000480805dd30010e080140802f4b001108803a03cc3c03f208000c502732080de0800e576c201480901791dc00362bc378000c08011a50d5d40805264e594000c098a7e900000c8096db06480036794afc002a0801ff30750a880b4086b50001e0d5174000201c1f000280800493003120801408024df0464a8803c08008bd00850080700800101080018504662142e408002a1028c28804607e924008a09af08003211138c0060305324002e738858000803df28004c,
  0x80002b181efc80e0c6e14c0018085c6bf000094803a08006a10e31c0813808004eb152a3081d65259dc002e0800d3f009f788110091a78500002880223f1ecc003c93e66400867d9ea001d808000530800233176f110008077b60000a10224c00ae3a47f0002404e2e80054aa6ac000140801d710424d8802a08001af22db7c830c0808fb900836c80e40800a3d0993bc807e080283f001e5881e608000bf080017f11c2850012080024b0065f880580807a93002238801408014b72a076080160800f5300141c80120803d19000870807808000e9055aa0805a10ff2c00780801675001374802c19937c0004080008938e6ec8072080134301c5d8803c08011150060008122656f8c0010cc04a40006080056508b1d08042511134028e24087000304d0370002620a814001c080035b1cc6bc805a08002f96383b8804a6ca8640042080134f36f04081960d73f4030c081755d0005c48026,
  0x8021b502f6d880ea08003370057748372081d61d0002b08004144648002c080006b04b3d08016096144002608131b30005a8801c4cdc4000300831e1f000660802c08001f700ad0882d60800a6100290c82be0825d39000460802208018e5002994800e1204000016046a640068080044905240c801862574400541e9c8c002e0806ebd00021080968e8f24002419bd8c0042080a001001428800c080afd5009cc08048088daf7000030806c08053f50014b8803cada36003320aa794014e4490a00008094cf0f0000108034075c18002c03deb0001601dcf400140800595023d5c805e118b00037a0c24f400f42add1c000602c0580006080b41700353480020801fbb0037a88064ba30c000061045ec0032080116336acf0801e78db5c00b426c6fc00060808d9b0039e0800a0801a2d0105b48038080042d00d4e4804e0801bc5036200802e,
  0x8014bd000be480a8085af9d00017c80cc0e7fbc00cc95fecc01b4229e3c0026083753d000088800aba05640060080169f03327c802008002410061e4817e08001250138d880a80800d8b00c468800e0480ac00760f4a7000f8118960009a08000e3065de481b808f39c01a20800db70859c88014083227300059081183ad820000808073930003708138081fc490000e080c008151190002e0800405ec98000e05ac6400b208000e9085548805a080df5b00021c801e3fd248001408004eb01a680800408001cf023ce8803c100500000e080047f00f79c80e808052ab002f1c806e08b603900002880e8b59308013e0803071003cb483f008072ef00174c802a0803df3006c488080080037100f968802e08c5bc004a0800c610029488010080074f9b392880361c6014002c037c3c00580800067197544804830e574004408726c000c080986b002894806c0f73dc0012,
  0x80ede30028dc809008a633700003480580804dfb005784800801becc000ca95eec001608407c50004e08024080012575a698800c1b2280002a08032d101e75c80780807be9012a1480240802abb007e54803e0803703004318801c0a1f40029608005150122ec80c6023ed8003a08d8a5b0000548014080180700d9f48018070d24008808046df041004809c080139d08789480540800577525da4801808021e50a032c804808bb757000024800e08097a5002ef08070080001723e47081e00800ed50863d081ec7f8588012008002570496388002080e8a900553480107cf6a400025b2890001c2ff8f80050080003b04fb88801ebaa564006411be24028208002098f895081ca094cbe700002c802aac52d8002804558800320801dd7046334808e0800f4f004668800c08007f7002d608030080035901320080621c2b2c007808121af001f5480cc06b0fc004e09cf62b000008802a0f1244006c,
  0x80713300166c801c15e55c000604dd18000e3f38e4002e030150005608003370ad9bc80220819d8f0006c0804e08003df13127480240800d810037bc800c60291c0002115dc000d2082fccb0003c480760d7190013805964000441dd14800483a52a8002e424a7c01be0416500030345f10003c0800151109238806c081d3f50003208012080019900b7a481d2528048046e0809373001d94801e4299c0001429f258001620c844006608340e1000060801298cd6c000e12bda0001c7fa8980074464140004808179e3002b7080300880c33000170800408003f101a7d880120425040054030d14004a094e8800040804897021f608026558c14028e158348002e08034af083e148048080003b074e2c80020801e490e48d8803c28b1f0019e12f2ec0222020bf003420803b1100073c8084,
  0x80bd1d00058c8004080013314531480380a139c007060e9dc001a6d3720009a08009853aa5ec8020024724028e03e7700022d53c24004e185b50003608008db08247c80243aa19c00080ba9b910000048082080bd670003d8813208164e900194483da080064d007c10804008003a90ca0b080147bf658004c080002f080009d06e73100320801445006c348094b13c24005608337550007e8803a18e694003832636c006a3861600068080111500e99080640491580066305c64009635acf0001408013c30112d880a208000e91ce5548012080001f09a100806c2196280016d87764017a08003051abd58803808f0c91000038807c05f6a000ecb9a658004e02044401f6081d1310000c085780807163005c90800a081ab8d000174802401dde4003208000ad041c30801c20722800601311780012424d640032080187d1fe2908012,
  0x89770007c080abb9001908809213984c000c080028341afdc800a08002395fdd68801408005cf00b2c0800a82404c004801ef24008414f4cc00620880e790000d0800c569f68005e080227501896c803c0837f3d0003cc805a02475000483aee400002080052f002fcc826a0911680082088c5c001849df1c00a42f35cc05640800a9f034f7c800a08000c70800119087d510096080201d066bf48072080003b0800191046e01000201c7a40024149bdc0094080006563a6d480062e1e8000b0080031d0be1e08048080771b000290801c0801d6900b838804408031ff00dff080160800773218874806e32502800ca09a5b2900000c80ec38338400ea0605d8000a4e4344018c08057c500096c80ae6f9900004e08000d301b06c81d6c6d1f803821ca6dc00362a8c8800d4100000db754e0807801bb300012080397d00072480109cf6240020,
  0x787e7000fc0802e19000a288154080004337f5f0822808009f50020a080f212a39400103a6ca4003019d2ec00d4080631d002d8c80b4080033b16bc14814a01c7c8017a01b1cc0016037b1800260323440070345b34002002cf2c001202e1f80076084be630003cc801e08007d30132c0801a38da5400360800d5500196080700800083914c40800c02a61800201defa8001003d0680072080360700386480420800469ac72e0801840d7f001b81406c0011e0814f530021fc80960801aab179c8880180800cb90615d8801a080003d181604c03a080a039004e00804a08016c3001f1c84da0a71e7f000008800a07752c001a0801a6903b290801c024588001801fea8003008003c701b738801e08000654fbb04808413cb0c0014080296f004bbc81020800355080036d00ae39011a0e0c44003c080abfb00663480166d986000c6be24ec0092,
  0x8000d3080011556daad00a2184790001c0808acd0001f880020801003002dc48010080164500f6cc8072080008b01e270803608006658b7a0c802a080042d0a0410806894f820005e082b937000b3482000800e71223cc480f44b24e4027c08121570007bc812c08e733500003c8054080bbf9001a34818608147830003a880ba0722f4004a0803c850008f08004089f3590000a8807408196f7000440802204d3f40002052e68001208a1a2b00005c80c0080259f001c0c8030080817f00236c8006080dca9002458804e05458c001e080010f0915d0803c092f08001e08011d7003754801008000c5080026503dca50126176cd000d40801b59000c38801e0ee204033c0ace74005a0500e00030080a69100b90080be0800fa731761c8030bef5fc00180802aeb02a2f48060be4f1c00e601e8f800a00800eb7035b9880060800e4b003edc80083239fc004203b158001608007cd00e0c4800c02ebfc001a,
  0x80130701b0f080140802a65075c6881a201b774009e4b2ba8014208000b503b934806809935c0042080028308002a10136f1001c0981d8006016fc98006e2bcf1c01440800a3d0040dc826e0801ef7001338817602c9b4008a0801f7505ad2880522cd08400a8ca31ac0008080d01500076c801c66e5740018038bd4008c0802c5700106c800c0801ac9000914805e080189b002520803c02cd48000c080011b379fb0805a0fe0c4008a4d0dd8002c0395b00076021ad40018080060d2f3de4801806f3fc002008079cf00bd4c80e408018d1004544809608002570437f08246078d34004608000a7649a8880aa09c2cef00001485f20805a130011a0800208300bf0009f4804661d13000260eb9e4002a1bf8b000042d0af8007eb2bcb4001208009718971388024490080003c08e0497000018802c080a32b0020b08010663e70000e,
  0x741f4c005a09f3fbd000008815a080006508000c708adbd0072db9d20002608073bd009b8c8028044214004a0dca3000220251f4000e01d750004c0973c800cc082e771000120801208287f5000384805a080009508004c706d3f900320800d030792d4807808016a91e68ec81681d0bdc0474bb5b0c00280800827334adc801801d82c004a08001bb1df968800a080002b585414807a080023b73e92080a008272e30001e08008080279b0008308004080f0470007388084080a421000840809e0821497000ee482be680b880076083765500057c805605b970002a02fc240046080067fafec9080369ed864002c080bed9000af48046204b400054197f88001a01cf2400222cefe0012e1800035122e7c83fc82ce4400fa13393800e008003ad20d65880040610500030088ef0001e080141b0175d4803e04e418001e080603700281c800a08e3eed000018803c,
  0x1eed6c004a08009a3a4ae0880b8084d92f00004881082ba298013208001c1011154807403d0e4001e08e9a000603fe9e0008408000290e3798801c0808be10005a080140af168003a4287240092054e60015ab81604038408002651d4ffc80f8cca8d400340806949008a0c800c6f216c0098080170f000cd4808a09aa9830000108030080021d08002cf0077b100161f026c00ba08015650028b081f808003fd03bb808080080033b030e80800a08016d907b1748012080980500874880320800599cb7c648024080e22b00205480308c6cb4000608024a1003fb0800c081d11d0001188018508388003c0800dfd008ff0801c08000532dee08807a0833dc300038c803a082ddf90006f08038080166f000c208630080bcd50077008006080107b012e2c808805e05c002c12bef4000a080083f03c55880180806a8d000d38804ebd42b400360818f350000c08038080002f05b4f0805e08139f10002348134,
  0x801f1b009a68801408022a3000760805a0800a8105e86480964e74c000300806b110016a0866ad4e01400aa0800cb33f48b8801e080016f009d9c801e38254000400801f0f003e408020080090516d50080582ef830002a05add400301d74d4002aa4dfa8006c08003550572d0807e069e7c000608051b9000708803608219bb00033c80420243d8005019fc58008208003973c7f44804ad20ac0003a0bc70c001a080042704f3b88078081eef9000338800a080a6930030e4808401d5ec009e08249f10001108084497b18025608005f300825c80903eda7400aa059008018408000899d58a080b60244e4000a22bea000060407c4006008041f905703c80f803f31c02e001f2cc001a090d01b0000108042080008908000ef03c3d5007002ce8c0002080007f030cb8801c080391d02d090801a08001cf08004cd009d25002e0818c5b0018c0802608318050000a4801c,
  0x800b23001dac811c080009702f02c816e15ef4804aa98f91400e80806601005cdc8006080558500ba1880500c7948001608008adab456c80921aecb80046080008b023a54816208001f7020ad880122009f40012080040902f400801a080033b049274802801b35400080f33140006080f941000260802408013ed1d95788010b16b88003002e128003e05021c0028080036d004e8480eaa61f28000e08017f30653b480a0ae7e24000ecaf880004e0ceb6c012a3290d004c4059c78006a026a3c000608016f91070e88050082d0e9000118805e0e5cd4000e0800059099b90808e06921c000c08019790023048012080813b007ff8806e03a534013819f3dc015472efc4000808034f1011e0480b885a75400080800e59020eb48058162e3400183d4a6c00120210f0005613060c002a0802f7507e4f08004,
  0x400dcc003a0f6fa80014080227f000e2080165b4bec000608000e907a9b88008069f380016080023b007224800c720e4c005c081bf230009a4806a080065512fe58805a08003fb1688ac800e0809e1700704881320800dd50711c48064080020b00d41c800c0806209002bec801e0806403000678801a0805f110016b4801e34a9a800220805395000a448026080e15900011881a202a894004805463c005a080015b080045d0266110672149cf400c608010c100d140806008004eb0cc900800e080b747001904802208003350a9aa080380809167011050806608013f917618c8004091e8400b00800ddb65532480300fa754001e88d720000c08000a7016af8809608123dd00071c80180803e63002ec4800445f8040002080003d05cc60800401be58001a49d4140084bd43fc003a0807e9d000438804a080abf10017a480400aab62f00000c804a080086900ff808034081c4510002b880800403d800a6,
  0x803d0300527080180809bf90001c0804c050cb8003008000a708001cd020659001e080744100786c8048080bd190051e48024080011b01b15c80208f7bbc02a40d509c035c020f2400be0801525002b6883ec091f60000a080501d00048c8006245a00001a196fdc001c08007c007a0d8a60000a0eeecc0006080006d032280800801bfb00022084ca4100006c800808007d302047c8070080017b00f9cc8026080924700055080185fd2c000360b0d8c005a0808ff90004a08040082b7750000608002082bf690009ac801001ea8c000c081ed15001494801a08006d306e2f0802ea4b8540068b8949c022008013bb106a6480b608006f102a72881c60800c5f2a942c801e0801ab118e790850c080103f390328800c08036f70009a0800608005a700796480220801f9701c17080083d6a8000160804613000e1c80980820cbd0001248010080059901188c80620800061080006d0a81c100040806bef006048803e,
  0x8003a903c8fc80161ec9a8000808002c5091f2880a801aa58000a08033a100053480500ea64400f4074a3c00b608179e1000f808564080d0690055e881da08011d7002e3c806a7399b0004e0d712400060a3de800fe080059506d37c800602398000c00813589000a0080280802a65094e3080c810b3a000220348cc004a08007f724c7a8800408002952039408014080f4c3000308802e080041b1b0f0c803e659140006608004cf01d15c8034080008901ce8480540a79ac000e09bf0f1000008800a69cf9c006c083ed070000b4807208002f91687c8818c08058b50014a081ec09b68ad00001880e40560400332605eac00640800515080057700348d01fa37f4e0000a0253440044080061727b53480a8080366b01516c801806f74c000a0800463004f50801a095403d000014805a08002930800581011be9000a08002c500adac80200317e4008e131838000e311efc0006,
  0x81e8a500009c81105388f4009a08017b9025560864a080ae4900276481804c961c002e0800047040110802a080080f0a3c1480180ab69c0042080002b08000c708329900120800c83454af4802c0bd80df000004807608bb00004e0800e590cf7bc800e0805bf1002fd8807e08033790034dc800408060cd00033c80080e563c0004080042d73bffc801a08003f1016058803a79af3400180800b030144cc81f223f370000226b85c000c5de27c005a08004b1006760801e1aa3440078087a4f10001648042080e4f50007d08046557b5c04ce080135d147198826a0d3974007a0801cf9001400803c08000f1080022306f479001884e4080028080405d00e8388014374020000437438800060802d1d0062948032024028005408018d7004ac080040a34e80056080d34002e02d630001e08017e9007bcc802c5112bc001608005574708b0802608029e3000c8c802e398448001a,
  0x8096cb0008f080040804e2b0010c880ba0804879000dbc80360800a81005e9880420411240018080325d000cb481fa0800557005f2080300800cb3001d00801608016f9001a348014056e04000a031ab8001a4e54bc001e07e658003c210bb00016a3527c003c3b3fdc001e821a3000300800a217d55f0803c0802c170144d880440809feb000a308010080b9d10001508096080240b10e9fc80e40800b8d097d1c80c0082b177000114804a084dae3000038814e0801c8b059f94811a9d02a80446021e0c01da2116a800100e67d8000c180000508000619e1301004a082137900023c8030301a14001c01fb6c001208006c502abd0803c082590f000318800265ee7400460807a7d00151880260801da5014f548034138ef40044289e74000608000e9019160802e080df33000744806e0800883082e38802a5de7bc00480c4e4c005e0b1678002a080153d0166d480c0,
  0x939aa8002290747c000608016d304f6f88012080012538da8c803c080014b080022d01f885003c0b400c00800801fe1006a7c8012430090003408254bf00007880203dd4c800d0080004f08a6d8801e0803a15033c0c800e0f1430006a08002f56c440480181b09e4001a732b9800160818fc1000174803e08002a508002ef0081d1007808946bb00002080e457a67800282a184800ba08155570008f4806008084f1007a7c817c129a7c046808003ad2569f481de08007ed004830803e10ab3c0034080242910929c801208001eb2a82c880060803901025bb4803e025a80003408021a100424880bc036920012002cae0009c833be8002e1600bc0066080279500720080060803e2f000bac800c0b4294001808163db00069c801833231c003808017e1012de480060800925014500800c10c4c8002e08005ad0d821c80606990cc02ba07e75804f2233a1c0042,
  0x80215b096d44803008fe5f300003c803e08006790025e8803a0850d4000e0803b23047f3880300800377005638804e080042501938480666a2a30002805526000265a6be400481b38bc002a0800dc9078bb08010080023309d170801e080010715ea3c806c08005fb08bbcc817408114f50030fc819208001190d9a7081ac0828a090000c880f4080da5d005b5080b008010e7003110801608002652e8d14836e0e9b88001c08001a50a1850802c0800c6d007b68809c080179f0de74080520800dff00be1480080800a850622cc807808052610003ec800a2ed3b8002a08000535dd464800e08030b900ec78803a08019b10d530c80d20818afd001200801eac6464000c0801633000f24803601d34000aa30df3c009c0800761059314813207279000400819b7d000510802c0747b8002a080336b0863e480a0080024b04572c80360565f80122323b7c007e065b5805da069b4c00480edc9c000e,
  0x9c60c00320803b5f0018a080a20800c0b0035cc811e080004f08003cb0a64a1006808001fd0750b080580700e002fa5c05a4003608b5c0002a02ddd4002c0803b2d0017ec807615a81800480641e8002608260950001b4801e3c5710004808182e1000700841862109000a207b894000803f01c00060801367000fb0800a0579840020081227b002c748028080175d0035ac8002081278500132880120f696400180800c83001ba480120812ca300017080ee0814fad00047480200501c400060cbfd80174080021d080045d017841017ea966bc01e808008bd02399c8012088d300040080007f16eed080c02a86d0000e38f08c002a08007c30424a080582afff000aa080011b00f5a48042d0b3c800300803a510455c88028635f28002001f49802fe0800de7006fcc81ac176f2c00180605d400123bca4000400816d2f002c40804e,
  0x36e26c000c081772b0006dc80e40a866400520800c950283c8803c0801c8100cd20806209b6b4004208000650443c8822006fdf800a8087a771000168801e09fdbc00146d9c3c004608000fb10df8880183a0b4800261442bc000c02176c00a801a1dc001c03ba9c000e079d20024008002ef08006d900596100cc0803b59001138802e080127900704480d21524a8003e0800f0d002d5c801e08002570233b0807608022f706b1fc805c08397b700061480521b454800a449424000060927849000034801808e8fd300001c80700801f97038b44806208004270905208004c40f0800560800c25003a64809a045e2800846765f0004e05322c026008000e3015004801e039c38003408005db0437d080060490ec00ba08872c300009080360360fc0078106d34001e0801feb000c7880204998c8005e080102100cc6c8062085c2db000188800a,
  0x8026270056cc800a08004d51c9530808c080134301aba880fa081cbaf001a0480e609e6d800340807d77000e7080129ff9fc00180812e8700303c80c26d2968002401c4f0001c31915803a208a3b5f00002480b6080a55300059881f82810d8000408080f5000270804e08004bd6dc554802009a1f4d00001c817a08001af055dc08076080854b0014f480ce1422b8006a0811f63000294801e08006470047b880660801f7b027fe4800855535c0040083f77f0001748008080a5610018a4803c0809da50033ec817e081744f00037880240801ee3010680801e080058f0cfc24804465e5d4000c033694003a0336f000720801505041bd4802008012b501018c80ee08cd30024c0fd368015e04b1cc00ae0805b7900058083640823f80048080007f08001eb173a49003c08205bd000570807808030ef032f408006080046901e564800c4b912c001a080065b0c5ae8801e080041b00692c80700808a1901179c8098,
  0x51492c002608734bd000118804808059030048b88064066420017401a59801040800a750a0e7083c4020ec800ec28847000721c6a14000c080115900213480360800727063fb8800408031c30086a080180807211001e3080601ea650000c08044d701b37880480806fcd003a0880020525a4001c037c2c002a0490c8002c163ae00034995fe8003c08045130030c080c603d86c00fc0800685217cbc803e05c5c0003a08013bb006a2c80200e5c1c002a2f1ff800600802e25004fd88118080006108001750444a9007a0800fad004004804e08008c30159c880220803afd000414816e2dcfa80306462d5c02a808059bd0010b48004080079f020d54802008002a50ba34c800a08003b900aaa080a80801ad506f7b080140803001002588800c080683f002210802241927400260800bfb006dc08178221490008c3e2fa8001608003f501827c80026565880012,
  0xf6d38000c0800049217260800c063f48000608000e5080015b02ee3d00320800edb0156588054111850000608026ef000d0c80820800067080031d04812100620a7c3c04660801e0701ee708008078940052808003c7062770800a0a3e40b00000c8006084b51d0002108050a6777000063d3964001c080363100474c804eb0937000080824cfb000440805a08395e30000bc802809a02c00020cf5f8002a1e39a400160800fa10082f880360319ec0072ba4bd8005a0800463007ac480380835b9f000044801608020630e1258802a08007273c0edc803001ef3c000c02fbbc0020019f4c000a0e28a80008080f155000d88800c082011d0003d080364eeac40064066f24008c491b1c00425006800004080b213002478805414a3300002080d66100019c802408000715359e4801e03cc58004804140800481acb780252150d0c0040,
  0x8006650041c4800e084c91300005880040800a310082b08066089034000e0bbc180006080229f01380480ae30d5a00144065fa8027c08505cf0003a0852808005c9017b7080780801fd3008720800a100001d080003b0cfaed00361790a00044843b18005eb09b8c000808aabf70000c4803a08000ad080016f04549900180802c9f000f488008080298f000f3880120459ac0046080078b0128b88054080139d0027c0808c32c618003003b5e8001c08050fb000c30800c04531800060800b9319f3bc803e02ff300004250ba800120801273048834800808004ff006f04800c83e9e4019608005b3091950843e08017c9003bdc8302080065b0060d080780801499012d0080180819e31000d1080064b3b54006c04d21c0010080657100024c8054080af4300285c80f20800fd952f540800a04aa0c001a0800cf11b9568800c0801a93007820801c1d9b38003e77cc2c002a2e83e80010,
  0x8313130009e48638080010f0d0214805a0800ffb00eb0080a00800089503340802c1b57b8009a4eacbc002a08008f5001fe0802a1904640012080037311050880141708400072080385f004744809c3a8f2c001c085375b0001748006080327b0091e0802c1101580034b05fe0003c9734e800b615d5d400064ce430005e080020b24f20480446e93e4004608000b51b6de0801e08749b300003c8008080083f006c0480482c93cc000406c6e4047a03793801f80802905073608802c080173322a440802808000951fff50800602643c006c080574701ffd480320802419001da88096080618700131c80280800f7f0121448060080d70b00168c80020803d73040b288078080134f00be288012163114000c2f902c00040800af101389c801a080004f034d00801e08009fd0ba89c80360475e80060080077901d9988022,
]

theorem S0 : RSFrame.seg 52065165000000 52065165997846 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004004114000111115115150001545500104554144155101145440100505104055514551445415554544501055555145414555555510555154505514555455154511555505514555555555555555554555555515555555555555515555545555555545555554505555555555155555555515555554555555555554555555554555555554555545555555555555555515545555555555555555555555555555555555545515555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065164991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52065165000000 52065166000000 52065165997846 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004004114000111115115150001545500104554144155101145440100505104055514551445415554544501055555145414555555510555154505514555455154511555505514555555555555555554555555515555555555555515555545555555545555554505555555555155555555515555554555555555554555555554555555554555545555555555555555515545555555555555555555555555555555555545515555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065165 * 1000000 ≤ n → n < 52065166 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065165000000 52065164991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065165 <= b) (hhi : b < 52065166) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065165 52065166 RSData.cov b hb hlo hhi
