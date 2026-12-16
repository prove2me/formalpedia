-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999822
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:03.964512+00:00
-- url     : https://prove2.me/submissions/07239f7d-e1df-4c0d-b288-9a48ad27f4d8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999822. Every even n in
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
  0x93dd43000024806c0800c9d002d6c80022af3f8000602fd8c00e8080112700bcc480625e0538008e0805c4d0045848050081b5690008ec802a0804285000748808803f8b8001e080063d010b6c806e03bc9000480800eed00b6e08046081bb69000594801411726c003009ecb4003c080007108001c1043f1d002a7c2580001008134270029a0805008554002fa18c43c03340803023000b7c802603f338000608006a304b5d4801c08137050028d4805644d0c8005e08021c101c284800208307c70000688036954f64002e083154f000a20801e0809ff5003294805a039510000e080120d3612c48066080006d03f45880046adac0001206dfd4003001a0f400200804a57003adc800a02aee8005001ddc8001003f888001a18f764003a080005308004c10c58810014081548b0000b88012080205f0145b480160959880014b2e6a0007e08630c50001949476,
  0x313e8001c080618b007fe0806c096438002a09f44400300802a550bb65c8002086db0004208745610000948054080c99d00019480100b163c001a0801a7b077a5080c4080008b08004fd031129006608002ef0056c48242080ae9d00cb988054077590004e08023c90014cc808a0a406000c00292a0000608027d101ffe4807c08015b50011f4805c775ffc00ea085c100108024d0001cc0365e800123574ec00120dc2600014083fce30000888046080708d003474800e0606100052642b4c006008002bd03a7648054d644cc005a08027170983d0800e67cd2400480ebb0400040674dc00300800c0b13968c80440802abb00701c81080802f11000e84838e582858001a0201ac002208006fb00afb080ba084dcb100003c802608089ef0029308036080010d080013d00d67d0034080170f00159c803008017231e7254805c080222104756481fc0804e950193ec8084,
  0xba9615000004803abfde7001580267200180080043f0c15e080c40802615003cd8808c080127103cf80806008008cb0733c0800c0804d3300116880c6080013908002cf09ce15000c04bcd4001c080a2470005dc804e08000492a8070802c0ac598012c02ea80026a0411f4009408003df008e14802a0800161aa0910801e039684004865e86c001e0803347029718802a080038b26cd248006179aa8008a0a632db00000c803c0811a230002f481b20800a211330e8805a501724005808000c5243984802a44ad2000629a4c1400161f81b0006204f574003a03f258003e08711d900006480c6026090000456503800380844ae9000058804612de8400145b56ec005a084c7000821975ec00187e55ec004e143ac000c80800b030e849082b01a115000181498e00044152228008e0536dc004e080025f03e3a080a4,
  0x1d6300012080507101c94c80581608b40008080044500d61c804608353930000c0805c0800ac126ced88046080122302fd3c80203f0c0400481ef92c009c08024290089448034080067f09d1f4807a08037d50027e8800a465a2c002443191c0012080184d00bc58803e081cbaf0002e48052080098f3271f8806004b85800200630380016080011b012ce480e634a900002e2019b400180800907006624803c080079f00f8048390081403500017482220ddce800549625b00012b59fec000204a45800180801d5d00360880a608018d9010f44801a08056710178b880642da050001e05d69c004a0801145015980805aab0a9c0024265a840064061d64004e0e48a00014080170f0085288078020a980004adaf0000140aab480006629e84003c0a348c00402d080400380806c190174a48084080772d00beb4800c,
  0x3e39340470201ebc01d40800fd346cdec802e100001f080003584dec100123dfc2c001e0807fed000ea0805009f7c0002e0aba8c003e091b680064080061f0113a08030064740000606bf040008bb8b440046050b98004408002ef17507080520df35c00b60800abd011000801808e1d5b000010807e0845c2300004c8150041474008a04eaa00246c159440282876610002408048f7001028802a0bf20c000a08003b9040920802a08001850f8d0c80ba98d19800664138a4003c283ee4002c06a6f40028092454001e36a8f000360804a8f02141480864d7bf8001c080092301d4c0802a080110b001b5480b4176db4003033930c00c208472f10000e0802802aab000060804b6500182480260804429001a7881080800e210675c8804c18d59000320a63dc05aa86c4a8006e080179f000cf48006,
  0x80007f0b7588803820564801120f192c001a080403103688080120b36fc0036274db001505057f00016221c1c004403f90400160800c770078f0802a08003a101e63c803208043690099b8807802f588002e0824209000204800e7d4af0004808089c3000ac0802e0b35ec00480803a1f00054c801e0800259011c288038080013908001bb11142900280806b0f0204d8802c080004924148080660808f3f00027480220803139002730800e0800185012ca480160800bb901900883f60800a39008f04807a02eec8003004e9b800280802635093b8882c003fe380058178d88005c0c14f0002808000f1762360806c1d620800bc1d40100036075fc4002e0373f8005608030c700de2c80100801d1b001eb48044081b96500023c8016080a43b0019c880540701a000860e92840040573a740008335324000c0b9576b000004809c080011908001f70296550088,
  0xb9750000c2d1348004606f4bc0006080023b080042d0267010014080030151dcb88082080008b08005c9044a85003601f0c800fe08035510008b4815008029e900089c801815dae40010028d4c0006080024b015f90809808001d3cc9c4084a22794d4001e08001af08004250165c100240802861000828807434495000485a7c0000422f1e7400360a3f90003408017331acec8809636123c003608000e308001670686d1001a08062ff0011fc8006080685d0007d08078941ce0001c08276bf000408803c08671e900003080b45ebe5800060802e0100690c806008102df000564803e0a64800016d3ecfc00380800ad9241594802208001a500912080240800f2903ed788026d51f6c000c0800283838dbc8046086f785000078811001f258001c04c59000300817f4b00075080201551d0007c080d58b003948836259905c0202c634b00018100002b080004f16038100740809c110047c88028,
  0x7cf0a800240807e6b001a20802408ccd01000028803008050ed0050a8802203003c00a20800aed2c5b3080381133c0026a0835ae900007481784f9344002408e793500003c801e109b18000c27e9a000060801acf02a7a4800e124ee8003c0803d3f02204080283d2e70001408000830b2a78803408008a500a02080140802e9d0042088054065f30001608349af0008348012080011b02f040809c080016f080019901b0d90008080bc5d006a88803008b89850000288030101368000408004cf2a9a50801208003590588cc800c02292c000808191b90000dc8052059f4004380800aab00a53080920348ac0022081c92d0017b8806608d236d0000548012022338007e081623500144c8002080891b00aa7880360804ac50211f4809a08003ad0137588038027a7800100800293183af880660800fa7003ccc805c080b1050051648018080015d021454804808000df070274800a080025906a770801e9712740002,
  0x4f5e8002a080042d020fe4808401beec004e0806695000aa081b60802c69000a3480960803cc701674880400797880066080024b08002e7007d4d00f80805bb1000ea48138080062b01ef74800a3e4d08003208049e500aeac801c3d7f1c003e08141b9001070802e0a85ac0102077550005c8a95a800161173b4000201e8680006052bac003a0800649004a28800c080580f0002d080a80bd0c0025e081992700018c82400ceacc008a08664ed000030800e3da4c400962d2138005a0801a2f01ce2c828008010210134c4800608003010a6488806e0c56b6f000004801e22c8d00024080ed79000968801c0803f79036e10800c0c49f8001a080159b03460c803c082853d00008c80520800f0d02b5d8805c0d3f7000be08000a301c13480060b49d80032080001f080008b2afddd003c080799100260c803608015830eb660809c080307900197880780836d430002f881de080010f1f1c9480aa,
  0x29d594000e08005810031a08006080033708009230045dd0010080042572a5248062080348100f4908048081d1c10000a0801687a29c00a8080009d0a4ed48062082b5490003a081ba080007107c52482e404d954000c080092f00572c800c0543ac002e080017508001850d1179000c08000ad04398080200800b930019408028104b5000c808067ab002aa0808a08232c70009ac800a1e3f18000611f8ec002a0873c0f0000788020082f425000248803c4323a0009c0824e0b00006880d202cfd400fc1fef8c001c56dc8400f0032994000e8a0248003a0800a3d03ecc480860800c5b021f2882740b2dd00198080009505898080e00800f59022e408046081f29b0017f4803001b89400260800d130bc8188012080b8c7003efc80de080039700a348800a0cd2e4001208051cb000510800e08169d300163c802814a4d400660dd68802e4080006108002090a1b1100b206d7dc0006080010d08001cf01cb010014,
  0x80050b003ad88034078510009c29ede80044bd62f00004080f7eb0005e8800608039230008f4800e0279e0005808000170e23b080200801cb700157080420825037000b8c8090080073702921c803cca875400063b856800040800233022200801408021350216c8801c080015d00ae6080080800d0f03433080b45c4908007208000df08002ab0e9b6d006c080079d002d8c803027a69c0072342db801066c147c01860800d032856f0807e080028d3727748098080269f0586e4801e5e7a9800a2080568f0008bc80a808069b3001264804cc78c5400ec08039fb01063480f4080007f01d55c81f86c9f84003804963c002a0cb4080034080059f0035a0804402e92800541c76f00022082ed0500006c804a08006650035388058086358001443e2c0014a08016d9000f8c803a080cb87002da8808408032f90267f080aa6685b4025026c54400660801cf303bcd0805a,
  0x80016f07b334801808071e100064c80a20800595083c48803402c3a000600809da5000ba080361cd2ec006208d1023000050801608047ed00278480021b824000241264e8000a0805e210014dc82c601cf48000c08006f1013f4080c031d2c0000608001017a95048022081b89f000450804e051da4011608007d30fb1f881bc08001b1c9af3081180849dfb000180802608019cf03112c80463d7fb8001a07f6dc0028080025911c21480020804b590015e0802a7dc81c00100802d710589748018080010d010d94808491860c0032080279d006b9080be01eb64001253c850005c08001070bc918809a080092f00eebc81dc1fadf4009c08000830435bc801c080023b0800407010885000e080fabd00034080600800fd9474e80801008001e702ee6081200802ae30007e0802a080017b6317ac80360be9200014080060d0027b8800c08002090107208004416778005408005ab00369082e40341780018,
  0x364e48002a08140650000b480301ddbc4002408018771daffc801e0b4d50001a0604b4000a1f579800500800d0335c758801e04e3f4000a080007f08001eb097f690012080ac0900393c80422b5e7000a8080004903f7e080666eda2c001e080a0ab00319880060c8e740014106a6c014a05479000460800067080020b1b38ad0062d7d2c000362f0dec01c2042a70026808000a308004cf02700102360821cbb000184816e0800bfb20d5c8800408008712b99508012079584002a77d708001204311c00240801a6919fa4c801a25b35800100807ba9004308804a0800745005c8480906494b4000ad53f30000c080071f0037c8807a08009a30338a48012035980006408017b3000ca880180800be900382880ec9c6530005808008292ae700804a080383301993c8166db83a0019e080b0530011f4810e01a26801e00438d8008008042f10517288066,
  0x2d0464001608243cd000a50807808003b3098ee08050080c6590008c0800c080bbf90013a88010080146f004cc8800c528870003c02a1980198644c5800062b8b34000e03bb60005a12bc0c03ac098bff900002482e83e9ab4018e7b15880004080002b08000fb08e0e10024080013d1fef7880320801c810699c48016276108001e0319bc00028a4408008a0801a6b02dee48048c6508c004e0301e800120803ec9001cfc80040986d7900000c80140800685002ce4801c01e0fc0032080032902aae88010080655f001f38800e080201b006f648016080035b2430f0804a06c754007e01e8e000400804b25009de080c22693a4003c08003370091cc802808005933a31ac801a080242900dae080700813f99003c0080e008000df5f0e4083de5a5f24010e7d4cc8003a14b314000808dcf7f0000148192080016741c9c08136022fbc0002080771d0165b08004,
  0x80c38006004cb0801a269024c00422639700114080024109661880120722dc013808003cb00a8fc810e029ce8001408003590084d0801808d9e0006c0801e2b000c988060080028708005150077a90004080041b170a0080445b12d80078080013308002a5012a4901981af0a802da54839400684a23ac000c0eeba400244e343c004008002dd2cff9480124e807000560599e4001e03abf80034082b7cf000780802a22e564001444935c00a64430e8001808005170ee30880bc0686500154080cca30014288018084d68000e0a226c005eabb0a0004408025ab0016588384080c3c7000230800a08001cf012174800826d9c4003608d5f170000408012080088300c3148016ce9490000603d4ac00d207fd40005a051d5c0006039d800030083350f00012080242456e8002a0800ae700c7ec8044,
  0x4b45c0036080042d360ae080020446ec0022080b173005b0880ba0809241007c74802a03b5500060080085900fab080060810b61003864801204a7600102328c1400080ec3fc00220d738800440800125536600804608029a701082480682f26e4006a0800af102ffd0809e0800a8b0ce2b4803401bc9c006809e9b400300807a05000f1c80065d215000063289b400b2b8a280009e080011b1abfe480840802b3f00682c8016080004f43d97085c608246a1000dcc800614d668002e08018d108bd7c801208002931b1cf8801ac9aa5c002a08022e1034990801608003b907b90c808c023f5c002e0cda70000c0d76b8001e080003b041514806c08019ab00939c80c8080165500a1fc800c080048100bc0c80126a0528003408002ef37f05080a20330fc000c08025970033e4801e080a9d90010c880420483b400480809aeb008bbc80600863ac0056,
  0x1f24e802e20800b11001da480306112640052b166f0003806380000480800029095bf0808208001af010fa480781559dc00680825c2d0000d4801c08006a10035f480201c35440012a86ef0003408001d308005e700d159012cc490b0005a08000618544e4807808028130500c4802603f92000b44d44e8001010c6c80020053cc8009408016b5065f708066026f3401b8058e94004627247801d430540001be081880500016c801e08013c30074788004080060d005040808c08c548004008015250112f8806604d73c00d807b69c002c08129310000d4800608283c90000c8800a081546d001f2c80aa0803fd302ab2081ce08003cb008d94802e5d2fb8000cb8d850000c082f075000a08807ab848ac00122bb9a00064bd3e28008008001f701d1c880760800f5300144c848e08001cf08002230102d100180800c5b2d68e0801e053ecc004c,
  0x5a298009a03f45c013292d1b0035c6844b8006c048f200012070b5c001c026ab4010e0835111000108805c08001330800407040f110072080058f00b564800a08023290030d8800e04d5dc000c1cd1bc00400801fb504e03c80180800e212d5b5c80181dcd0c00d8080de5b0001d4802a082f6830001e0805c1fac0800780804a5d013078802808006f100889880126fe9c40014404b9c003c080f017004024809a080006b1c70d0808a2ac33c031e080021d080032b00aaa10026713c44005408005ab00fc0480a858e7c40034039f0c006c344bbc014a083e78f0006188048080ec21001398805c080783d000440808a66a8c4003a08001010108d880300800c0700b2f8803c08004a902b920806008000f108001af01236100440801db7045028806008508f9000068806608005cb31063c805808106070003248098a38af40036022ac0001e2bc544012a0409b0023c,
  0x80276b0011c4806804f60c01b00800b9302d71c804e080014b571f90800c086c161000028801c0802051000900800c080009d0c5148803008004cd004fc880fc080fb7d0000f08020080035f00f790804e38e3fc00a003fffc00309eb14c004a080006d307880800c080058135246880468edafc00322081980022082cb010003e4800c080374505913c805009f9d4002819a2bc00480884ff700008480060809b59003c30801895cca0003c06e1a8002a080a27900018c8018260bbc003e11ac3800040808a2300132080060800065038f04803ca4408400180795e4006c029bd4017408000ef04d91c80120214c800300800061325fc8804a43e43400360546e8007c851f700132080146b046bb4802a08003a17985888180d27d88000e08058ff000664802408000fb08001cf02fe65000609181a500002880040225c0004a0e514400600806fbf000e2c80d2,
  0x450c98001e12832c05100801bd10009ec80fc2ac04400162e40e80096081c9ab000114800808045bb00082c807e08193ff0000b0800608002dd080044300700d0046082c8510000d8803c080a09900ae0080120807cd501224c8030069b04005401f8cc006c089b3f30000e480063d92f0001a085016500007480823edc18002404551000140818ead000fc8805408001190122e0800401cd2800183fac68001a08004ff0843ec801608c40f300007880480803119012fd8803802fe48003c0267b000a008016db0172b0802a080051b009aec800e080035b036ee0820e08193790021fc808608010fd00171880a0086dfbd000138808a0f2a24002406fbdc00200804fa50054c48028080017f1470e4c0140800c5b00f154801e30a318001c0886165000030805c0801c1905633882fa08b6eb500004480c0474bec005e0800d8d173208801e0800e27001d34804208003590fe2f8801e080004908002c50e1f0d0078,
  0x8003d1923ba08030080283d00c2c080540803e6500fab8800608001f7019844806a0227880014080ef9b006a708024af41280078080269f0032c881800801763000e78823e08002ef60ad94802a08058d5000bb8805408010c11996e0800614cdb400140803c4303de14803c08005ab0486d480a008030d107e234800e08019490009e8802203c98401105e49e40112080047f0063f080062bdd9c000208075910002c080de0d856c00c654ae3801d25fd57c00540a7a24009e1bd4b0000a23940c0084080fa7b00314480780800611051d44825e080074f4cd5c8800202b9e40018d940240036088e0430000b880640802fed0057c0806e2c9abc00161344a8008a0803367000804802a34cbf0000266c634002a118b88003a02199c002608000831655a880640c8730000284958c00601161dc006a080c3e30027a8802c081309f000700809c,
  0xc479e000360833d9f00007c80120809037000230800408001bb2ba3e8801a6ed32c00dc07452c009e080224b001a208108081131d0051d0809608002e300ac34812a027c9000260b22d40006065648002eb9148c009608000590aa910800e03c88c001208056230018d0804e12bdbc002211d330001210dcac00020801faf1340f88036080013313f244802e0800125034fe08036082acad000504803608a8869000018812e4b3d6c00eed49fd004e00805777000c3080080801c81003b80808e422c64006c08006cd0137c4800c05d3cc00aa2031e000040800959002e088038d2b5b8007c0edcf0005008006a10104b0804c080011b080025f05a439003c080067915270080120802419000a5c801e080031d02a1e0800c12be98000208007bb002be4801e0800b29024bc880061ca2f4006008001190800125027f45004e0c27a000600522e0001003ea0000b0,
  0x358c0c003408823c00120808ecf00ac80806e080069d21a5d480280323ac00a2080011b08001af04ec91002008001eb0a0a30804608002411bc414801e080067f058c68834e05553c006c0abe040020ad09e4000cad341c003a0800e5d1b2cb8803219669400120800241059840800c01a2e8000c08000a7062c90808a1e29a4001803e0b4007e0803d0300163080e8080008b042f0083c210661c004004f44c003801f85c004009ba2af00000c80060eb20000360889c59000024800e034d18003c13030000300d0660005210e09c02fa17b398007e08003730f5d0c804a0a77a8700000880060808c5d0010cc80040ce28c004eaf3f680008080896300084880400800d790023e8802c080201b05ec60800c082d139000b6880f01f8d58001c08003cb02013080140800313013118800c0803c85000b90800c176068000a1e65940452,
  0xed66c00140800fd9148844802401a1ac008401a914009a0804dd700048080f60808fb70003fc80080804d1b006034801e0a3c1f10000088004046740007a08052450228348022080774b00103880382a0868004036fe5802d20801e7100e52480ea350fe001aa0800bb9003e6c804608009a39edcc080260840ee50001948054a181740016552960000e158d1400a6100006b0800089049fc90054080e851000570803e08004072aa6fc8046080017b00b568801233f9cc0054026fc4000631d3d0003808001bb02adc08022080002509021c8024bf028c006008003a108901c800c08006d395415c80ce0846ad1000040829416940800ae3e32240034080011b38eddc804e08003135f17088042080089f0115148114301fbc01d02ffa2c003403fe1c0036d243c800ba077c0400023fb0e0003a091bcf100003c8014080356f0038cc802207df40001a,
  0x73632000140df7f80036083575900041c809404fd1c005c04f17401cc080026b008f0480d80802231037fa48042080010d04d16080923d165c003a080759d0150a8809012b568000670a0dc000e08013f90153408064081053d00013880120801d99000dd4800808044a1010ec48006080c4a5003a588036afc1ec0048080043f006e8c80fa025f08013a253664004e080019100b2b8801e08252a7000f4c800a0ca9980014080f01f0056c080641cb828005c07b7c001000477c001980804be500075083ae08003d702ef2c804a08022730033a0800655e40c0034253f2c0032068348003a307884005c04eed4004e08011f500e380801853c8d000a8080067f03d00080c008b2d21000080800408014b70185b8806808010af007ee880340812605000e40801a0801a210116d4801208000fb0c49d88006080311906e3a4802408001cd080061f0083cd002808005650a6644800c,
  0x8ed580038080a3a9002e78804c0a24800008089611b0000b0804825dfe0002208003731a06dc82640290f402a20800607003a108178080085101e1e0808c081045d004b28803a08560350000cc807a0803d2d012520817e08a054001e080078b088cc8800601e33c002c08e53bb00001c800631f018000a2852dc003808a2ec003a01b180001a42a5dc002e027630001808131b30000c0801a08004a9039e8480060808b090002808054080016fd6032880300ba898011e1060d4010a025b6800b2b2286402040863ca700006c80de08023ef01d10080c8d402100036c87484005490d08400100808e910012b4800e080443b0006208018080079d013f70801008223cd00009080021ced3c001c08000c7021dbc80141c813c00ac1000035b11d7c80680833f5b00004c81e402a9e4007e08000b508000ef0229810014080021d0178d8804e05a044002e,
  0x4f30800480a89780038c429b80004080010d026a00804808001c104587080060821de7000564804a08003712c58b080a00a0d1000920801bf700ca1c819809c843f00001c80fc080130d00977c832e588e58004408000ad0800199024b2100960800277080049d01bcdd004c550ecc000c080328d000834802a2e7f100092061da4002e08001bb2083b0800e4a71cc007e08155d70000e8803a37a22c0024c26ae4001a0800cbb020498804c0c1c50002c081c51300062880222cab4c00f60d9728000809ce565000008801c0800d8d0369c0827008026c30007e080c20a15c4007c080017b57873c80e40800727009bdc81b20800c0700afa8805430763000060849b1300005c802e0800025080004f073399009604572c0098084d31d00012480a21b0538002408019b106824080ac037ae8001e132774004407b944002a104210004810fc400006a25c9c0016,
  0x258504028808005ab17e14c8006bb38f0000c0804d650075a8806c0764a00054080061f37ad188012080010d0137f4802c01a6fc003007210c001c080cd31000bf480aa2fcab0000c04c168001e0806e7b0010848100905994000e06d4600016080a58b00c6b480148103f4000a0db79800c80571d8006c0812be90012d0806c08004096d5538804808017cb00a4f880b408001c100c9808066080015d4224ac802e08003711821a8802c0800871279400804e038b0c000c451da40072b055e8007288ec4c06a2081520300064080520252b4001408088d30006d4801608020ab000e28805a04839c001208000bf024ff08002080154300f7c4801c08000c10767c480c6050118000857987800a209e2261000014803406fda40060024084001a08a41a7000058800408150b9000270800c0805c8700589880980800a63004928807601b8dc005a,
  0x8006550709e0820603441400340adb74002c06146c00240802b4f0084bc80782bcd5c0022033b28003808023b1054998801205204c004209580000040800fad001e1880200800fe900a11880180804eb3000b388028083eb1f0000a880960803c3500881480d808a052f00003c803208008bd0043a880580ba7f800543be4a0005a0801159035a3c8084081d393001ca480240800959236d2480da14361802e806c51804180800d3f001d888012080022d09c9cc803208419e30003e08004237168002a080dd57002ebc802c080419300fa54800ca86a9c000a0800bcb25e18080900846601000360801a610684009a080a7450015a88012080116900153c8042080124102cdf080380de320002825bbd00074080161900af28801e39b35400ea01a668004240755400cc0800e9537088c80220ff1c8001e080d67b000354800624357000260804813001634837c,
  0x740a20000a201744001e080025f0fb73080382aef6000784f9330003c08032e90213c880520e2464002a0811ca70003008008080b5af000370800434e94800306a1ce8003208099950003dc800601feb8006a080c917002fc4804a0234d0000c080393d0759b8801208052c300c49c8078051c4400220805ced0006c08066080332b000fcc8012080015d0ae1b0805608013190d013c83f62cbb280292080046900eb1480a281c510004408005510a08e880182aed28000616d10400780805d5b00d264807009ce42500000c800608005b315ee50803e0800eb92bf00c8034080247d004884803e2c1bb00094108ac800120b7354001e0802947002508800e080007108002ab08e9fd002e83de70005c0807a9b00227880420801fb502905c802e08003290157c8803208069f7000c64803006605c003070bfd400042cdffc0102100005914daf881e008002dd1768c883b4,
  0x1fe9e4005a145cb0002a090b4c004e08052450185a0806603fb7c007e0801b252163a8803608001b708001c900ba6d0014a8c044006ab9f91000321cf37c008201abf8009e384574008e080120d00843081700801a05005450812408002330440e880080800fa3020138802461fa90001208001f3018ebc801608008ef01c8608266469304002808000b508003590803c500e00618ac00a8080008970e914828838b1e400340215340018080a3fd000d8c8006a58ac00012080003d225d1480060800e6b007b90801408001cf032678803a1d279400140851bc004e080008b080026902c331000408001a3060f78803c081efc10001508050080205100115080d80c8d20001c027738002c737b10008e0d740c003808003fd02d6a481ea0b847002000800101080017509df7100524506e40006080007f08002b30c60c103860be5ac00ca0802197002e208062092ca97000044801e,
  0x80014b08005cf01c779002a623cbc00c0774064010e0801e4f0067b88118d0e2b8010a0807d45000e74802204e21001522ffe940006b867c000480a2cb00022a113840038444ddc022e025d60004803061000521b87fc0026970d60002a3a39cc00100800bc3002eec805a080327700076880cec58afc001c080da71000e64800c0801c4b010ac48042080708d002c8880120805413025c14802a0289b0001e0804e4f007044804e08042cb002cb8803c5de7c000380801ead00adb08064396948008c095388d00001081b60800e1703b0cc813e08c73ab00002881da129d94004224ce30003c08000fb080013d03149900580801273000d388048080050384feb8803c0d70a00048080003d03e010801e44d744005a0800b99210ae0802a080560f0023ac800e08394210000b0800601b8fc005408010c100359c801619cad000180804a5d045c60804e,
  0x3050a400040874a4004801d61c005412777c001e87b6a0003e0800167156134806c060f1c004c0faefc001a080020939cb008016080122300162c80023067700004244068005a080314b001adc80fc26f5d40198027444002cce2bdc0042a5fe30009611151400be080092b0fb3b8807408ab8000240c6c28007609ca05900000c80384e9a4c016808024850007648018050cd400160859f570000f080480256e00024080078d11998880c8080127100981880460803d7901745480a45625440058da172c005c26869c00480804a1d000bfc80d0081037f0001d4824608009ef096bd08102080215b03372c81920800d3d1276f8801ebce77c001a606aa80022a62d74000e08023d5008d58802229457c00080807b4f008ad480840804021012694802e080018d080035f013c21001a080280d00b5ac801c08006cd70de5c8026,
  0x800f6b072a4c801208058ab010d48800c0800cf100f6e08040116ee000440813df9000248808414bc10007208824db00007c803c03fcac000c08199910002bc802808003fd0300fc80320767c8003c244c30004008019330017d0804416dcd800480802c590024c8801808007cd1c3bb880de1c82d4005a089e2ab000028823203d9ec00ba0322e0002408c141100001881ac080549d00ee40804e0808fb3000d8482a004d99c001c058aac0044275fb40042bcd1a0001c1bbbf800a8080631d009a38800e08013ed2bf8c4803a0373c80044080008b25418080580800ae53d7df0800c08004ff644718806608133c300032481a002003c010043760402e40800287091e34804607a38800548caed000386b21c0002497efc800781c5548006c0801b6b003650805e080d23b00578480020856a41000310805e081125d0030cc801e082f48f000108806e,
  0x593ac001e053538008a88bf540006d24bd80050a64d28002e08a32bb00008480364bf060001aa6bf5c0088cc4fd40012080089f43fa2880200309080016732084001e082accd00009080480805fd50006c08026865b44001008013d9000b64801813139400020cfc20003a0800463102e048012089cc1d0000788098190a4800700830803000138803809675a5000028805408025ab001660802812fd50002411d7f80012bc787c002a0800ed1002df0808c3bb528003a84bea4002a0804813000e10846e080468d00053480542bd8bc000e08024a100e6308100746730006e0bd3f4010608002cf083748802a080026901e204802a08013c30e55c080a8080107901afd0803c08018e5021f788002083349700004c80180c92d1300000480662c08a80012080161905aa848016022308004e0a2475300000c806e095382f000010802a,
  0x8007551c2e7c82e80801517072144801a081c14d0006c880120812f2b001c3c803adc81b0008c0800c5b0340a8800a0800607025e5480269f884800a6080120d00117c80182c910c003e0966e000280804dfb0011d0824273759c001e8eb0b00066080055700440c8012101ce000ea21844c004c0808d7100167480e603381800a07841e8000e08006d39f0cd4803a5396e80014080031d08007730064f1002808001f70a3b6080a4080290306c578813c08007b50286e0827e927ca4000a08102bf0022508002081f7e900125c80221dce08008a08003b905affc80440800b6f04e4e4802808ad75300003c8086060a10002808027ef017b80809c1aca4800c80800d4f00b888812a082a80b0005948068020624000c02e54c005407f13c000a29d0c0009008014b70016e080b6116744001004707c00660801181178ff88038159b480504080006d080017b2404d10016,
  0x30456c033e5acaa8003408004cd007fb0802008031210032b0804002a6300068086fbc9000080801208011ab00238c802a195a88000a080c3a7007a7c8026ae52b8007602e6d4001a080010d056408800a08278a50003e48074046154003c28df5c003c139e1c0034050f1c00f80c18a40030080153d109bec807020187c001208020b905bf2080d80337b000087814e0003008002cf08007550080c1045a09fc0c00f80804f63006c04822c8bf71c000e084116b000058800621f4fc001e080037701e5e08070cb4a80000e086d94b00007480060801feb0510b8802808a8eb9000078801e14418c0012032fe8004801e7f800300800dfd05f5f88014080676f010750801e0be84c016e0800469006f0880580800ce30819d880127fc86c003608274a50009a880144a6ab00018080e4a9000ee081060800eef04a13c820a80f940002a,
  0x80009d05cf8880840834f870000f0806e487b64000a07cce0000c0801b6b01a14880060229ec001e5d75c00042148cd400b40dea8c001e08030e501f21880260f0ae400060801393073ac08054080cd490005a880346e97300068080093501682084b008049e70003808240076a00005e0fff0c0006080446504ee88802608038dd016a5c80340802add001614800808012cd00608c80340802fb3080cf4800608005812cc4008054080e3230005888014080035b005750801c0515e8001a0bfe1df000004800a080005303fe10805a08012fd01f3a4802401ca940006080047f709ba8803c080036d09a65080320800f4d5e6d0c801c080026508004b101b7bd0020080006d028a3c8046080059f035ef8805a10000613e7114802004a15c00960806a2b00489881f67ef45c010492ec24002e0d216800360f854400061f7ca0006202e84400a02dae54002c080094d73c8bc8148,
  0x1c378800480800a3100259880060801391007cec805408009550177248062080050929d9a0812071a02000be08003b3005c9480cc080aa950031bc80440803ba50670cc80a20806fbb0004c080e4080268100e108801c0802b33002940805489d108004a060724007c080059985e81c812c02276401ca08018e50a2ee08022204f3c00060800e59061cb0800cd4edb800380800b4711daa8809c031570004c0803a1504b0788008080170904287880160800a9911b3a48008232e1c0096080103d009800854c08100c1000818801808007c301d7f8807e080d8fb00059c804013ab5c00242353bc0036143d7800668de1cc004802b2240008080ae8b00044c801608007d3028dd080081ed52000f40817b7f001b1880500800bfb01cb2880180a0025d000008805e3da844000602d060003c87bcb8002a084a72f0003fc803c08000950800269031c2d005a5ed05800320805c29002b0c8076,
  0xd2aa8001e0800cb502f9b4801630ff60006e50a3140064080736100041480241179fc008c3091340070652be4017a0804ab100a758813a33565c00181f25b4002808008db001c8c802c0800e1d00363480160806a8d01a370803008057e5011610800c0800d8703f1f880380806a87000578805a08008ef002e5482bc08246bf0000b48036056070001a381a6c000c4b37940042080010f00df00800a080280703237c805408023c5006a74803c1e314400060813847001bc080ec08001374d264880b40807c31003080841408005110128f8802a08016551162b480280800b1b3667bc801408006fb0058fc80220801ec50a1778805408028bb0044a0802c0802f1101070880160809397005fac80080925ac006c07ab8400580868f4b000024800e080010d080044300fd59003408002391f44008044531fc80010089d37500001880cc2436c000120801c8106cffc8014080120d0014b4809a08006170054c0806c,
  0x1aa24001403017c001cb725a4003e080d247001a3080060800acf0bdca4800a08001b7131eb08072050fc40054067614002a0d1970008a080079d0049bc808c45979c02460804531000de8802236f8ac0090d7c7cc001e0562f8000c08020e3000f00802a0800649079b3c801e0832a950002708024097f4fb00001880561467dc00e47df23400ee0800b6f0046c882240807fcd0002f0803620b34c000a08003b9011cd080060806d3f01d7b480420811b81000180806c199ae800800800f31306088800a08001e78d1b0c802c977b6c0072080074b00f458809c0800b1b0e37e083600874e9f000020800404186800440800053256250800a02c13c00260529d00022b45d3c00080800e7d04d65c801c03c71400f6b46f780062080326b0005cc8010021834000e637ac8000a0800aed0014c4803cb6fc34001208558df0000788020,
  0x8001cf08001f7075571004208001192e8bdc811602ed20001e080c91f0001dc804c03a46400ba0e7a680134080756b0038f080060837d030003448046080c773003e28807e01c5840020a733bc000a08d0727000018800808019b50034588004080299b0b7d508018076bc000421ea50c004e314a6002d8b2b7900022080317f0013a4838c08197770014d4801e115c48006c08157a9000a0080188349700004080027708005d500bf5900240809ce300018080140801181002fc880540803c01002bf0804608000b301ddfc80a2080457d018420801e0800cbb2a033c80780800f1713545c813e160128000e0803e4100046c800c08005b300dd0c80040299ac001e08001fd181a40805006e420004208014710077cc804609567eb00003080560800dc7002b34802808009e304167c808a08004c1010500802008002f901acc080d20801949000a6482e896188c012085abb401141d5184000603aa780046,
  0x80252703a078811285ef3c025a0800251007210805808001af7fce008384492408000601dae4000808017f300b2f4804e08001f706eb408030092f3550000208022080279b0ef8148038221204000408001510d84bc8006187c38002408105a10003f08012050c340008154a8c007c08001b1080037301ce9d003208029ed0316c08006601f9400660808a490044788046080009709fe64802a09e32800c209151c003c3d83ac007ead25d0010808000fb17488081d20803c4302c52c802c23762c03c608e44800d2080044f080050b00b615002408016f905a104807631cce0000c0800cb302dca88048081ed15000af8804439c970001c9263880006080064704bcfc80420832e7f0008e88026b3eed40052080009d83c688806c9cb8e000020801ec5046ba4804608001a30791d0806608000df054a8c80202f22ec005e08036cd000c48802a080003b1cc1048032054b500040,
  0x61688001008009f5b3323880a88268a800a20802047018eac804a08005cb03e690809c2049280244044070003c338448009601e6540030080078b003a74801420b22c0006b469b80046186c84009e3d17d0006c03b9480054112550000a17016c00e008016e100b54c80b826ddbc002008146c5000afc81e60820d710008c0800a080d60f0006cc80302fb4f4001e082aaaf0001b080180810c4f00126080500847a830000408102089fe400f0028f3c02fa08003a1013a18809c033670005408121b10000e8805221464400120800397097440806c0800f07005a788012080260b010f5c8006080011508001c90294a9003008000a701c78880062393dc003e055870003062d71000ac080cea5002238803e0400dc003a0800527a2ded8801e080b3810012fc800e08044a10007108060387070000408138ef000f488030080034701c5188110,
  0x8053ab002f98813e08004bd73fa9c804c02a00c003608001e7007f68800c08010af02ef5080361a535c002a080017504d8508030080026b198870803805bbe0002e08007cf0041dc804a0801a7d009df0805808903cd0000c08006080116f0035648090198a8c005a377ca0007a0803401006de48012080072700f4e882b80497d8002e546444000e09b3f0d000020800408ee001000018802008004b1234c58801e08a18af0000a480c6081ba4b000110819201cd3c0046608520001a080586d00a76c8070033714002a0800425043908805a0800aab018d2c804e035e68012c081741d000270805a0c61bc01c4080bc330022e4800a0800be90060c08042087607300003c800808006a126036c8084080346d01c96c804074583c00a4082e3ff00025c81560802ba500055080e8074160002646cb5c00940808cc5003b6481be0805ed9000790807e18bbf4000408005090694bc80868c07a00024,
  0x800a8b001b3c806606a788017606084400b808016c300f63c802008032290046e4800408007f7012ccc805608059450066b8803c0877dfb000080809408005150a70888080080e8010012e881f677bf5c000608008050467a0800208175f9001d74805e0801e13027de08014086be610001e8800608003f106fa54807c04fcec007e080008b3b5128805004b118003019f058009c063a40005a606394007803ca7c0004534534003208022a300d2d082040800e710071688082081d95d000e1c80429f6d20001e0f1644000c08045110508ec8026040600001ccaf1b8008408012af0558c0812c08000c7016ff880148893c000341343580044080082306a0908064025d2800ae12974401fa03888800300804e9b000ba880280ba70800060829d0700036c801808045d9002394800e0817dfd0001f080960809faf004c4c805208010bb001260809cd57cf801d0,
  0x1ba640001eb2318400425086000078081690f00029080c4081aa290007f8803201a39c022008071510002dc815e2b32b8018c0803923000410805a2948fc005223fb9800b608b67c700009480580348540056080349d002d7080286e5ce0000c0801367018588801203471c0036025488001a45ef8c00640800f7f009e7c802003343c003a85d7d80042080013706933c8036080028710f668800603cbdc006e08fec89000010802203d32c003c080143b06dfbc807a0804bcb0125c082880d189002c2080483100e72480500800a93001aec8082090288028408ba82100008080180802159002690801001b1b0001a0c7e2c002e0800e6b004920802602743c00040800b2901de2c804208006fd004f988036080006b05202c801e528ba0002008019a316b860800a4c3794005008016190103b480760404400008040790008e,
  0x3e15cc0390be74ac001c081902100009c8084080154903162c80241f683c00962acf60000c080179500376880320800071028f048006080c59f001e88801608118db00099c8014080025f0343b48048080068300f2b480a0080166f0896dc800c080b705000d148068be18dc000408020e70372fc80120812037003de0802a080094f0e39648008080eb6100058c802879721400140800e8703dd24800a08000430c3690800c0815c650001088030305b38002a0c2ebc000209b5293000020807c080061f088b188038286138009c080460301d24080460882fc00b60800dc9001438842408001a3150a8081b017be60002408000d30800a6f010f6900c804bfc80064057a8000142707b8000a0800107030b4c800c02af3c00380800df317bf54805408035d5006244804c1f97c4001a0811bc300041880040800653002c40807e0801b41042e7c806008003fb0ca74c80368445a8001e088afa1000084800e,
  0x802ddf001df48150062b8c026ac268080044080009508000c711396100220804561000d8c801808004a9005b8c802c0802d490110cc800a0801253001b00807403eb28000a08032ed0036fc809c0b559c002c080364d00441480ea0950401000020801208015251ac5ac800c96155c004802ba74000406225c00b0080264b00da6c8018209b0c0006087260d0000b080b808005655421c080d810b09002ae2f9f540202080032b00495080320904cc003609322000240898a2f0000f8805417beb00028724c2000500802d1d00070080220891e2300009c801208000b3080028d12478900fe242be4002e1ee4c0000e0907e4300002c8088024c0c00020802e5b00085080340c2fb8004a0801d9f028ae4800a08097d300a200802a132d7400a8082df4003c08005db31fbe4801e576f7800867d4b44002408a5b400be1623d801040dc010028e,
  0x7f30c0070080222107074c80da08046a9001ab0805a08d7640022080059508006fb00349900600221b800201eb6f8002a052dbc001003ac74002a080263f008bb0803c0806929000708806603941400780801bd704217480420800c414e7728800e06358c0076314250003c0804c93000ac880e03aad38003a077dcc00306a200c01b801fcfc003408110e1000c0c808414a1ec0008432fd40034523b6c01d67cd660042a25d244004403a24400a00806a870028ec801808001853480e48002082e015000070802208007270806dc806850906c001e0800061d1a500803c0229780048081155700047880240809e53003f70800a0807bc70008ac80a2080281301dc88806c08023c5010680801eb0a5f40002092fb63000040802808ed5ef00003080960800fa700825c800c080fe630050f481b6426240008c9841180096080204d003fec8010,
  0x5c55802ac0828b7d0000b080dc080344500892883ec5665c0004299ea1400040800649003504803e3db5f80046075ef40086080a421001c608018080008308000bf02e1b1002e901b8400062b3158001e0800257028104800e08001af057eb0801e7c75fc008a080099b00a660801e080162511458c800a02be90006c0802e79065b08806608015410462b48042080259d009018800c03a89000140800f4f004448800a082293d001284808c136fb40046080018d009150801e0c2b8c040a0806e1500b5a08180080d1ff00052082640800043675688800c080051b00f4c0801e11449c001e1b3c280016080038b01140c8006080153d032eb0801e0a6824003e0336e8001008004fd00ea78800c21a3e0003008008ef0032408020080189b00140080520e84dc003065861400da1fc14801444303c0001c0800337a24c98803e6bbe7c00104ffaac0014,
  0x80179b1f548080420801b590b73cc80260800e7d327770806a0cf6b40096080033700bbb0801e5c3bbc001e080025f021bb88198021be8001a091709d00003480600807f6100e3ec80240803d4300085c804608000c701dc40801205295c0066084b70000e084f54300019c80220800cbb011130802a080a3510038f4813e0805e6900606081ce189e94027008002870880748062083d3f70000e08058080010702e770801408213a30000c8801e0802543000eec8052080009701b7688056086f9350000ac8006601970000607d014006c0823b0f0003dc801808034d30008cc803c080136919a704802408df6d500001c80364bccd0001c0c1ae8002c08009432bb9e0807e023a6400220805f95001aa080546ccb8800140800e1d258bf080366b4fdc003c080236300182c805a52dc98000a1f44b400023bc1e000220801e4f039b94802042e21c0022080033d080051b006cd9000e0801cc900745c802a,
  0x843f0700015c80a808000f105a5dc805a0801dc50e43908026080178d0025b4812c0e012c002e080023b08004a900ebb100080800f2907e260802a0806c6500cd7c803008187b700103480c46aed8c00c8080026b0319dc806a01ae80002608046df002b3c801c080014bc0a1ac802602e610000a03d79401380823e670000b48026080d721000560800a0815edb0002dc80720805c51006858835c0d301000f603ef7400482780e400120801e2f007ed0807c080035f29cc58802409f450000c08011a7000f788032d091fc000a2ea7c000260801d390050cc803408039b300369c80b6341c20028208003a91074f4806a08000e5349ba880020801445071164807e312f080004bb62c0002608003fd0f157c80b40800167054b3c803c08ec24003456cf4c000c1f10040006081b383000258801808031d50988f88030076e48004e6a719c000810243c00a208003d10946888004,
  0x369ef8011a080007f03f3d480101ccbb4007e080166f17c9e8801a080019901e85c801808014a123806c80720909cb500002080b808001cf0163b080de54a5fc007e0800c7300949881620801b230615cc80740de314017e080a1c3001170805a0809737001584803208002cf0191c88048027d4800120803e2900c9bc8012080dc93001360800c759fc8002408001b10e6c008070080044f00cc608194081ee170001d8818c08008291331208022bddb3c002408270c1000ec4800236bd5000c4080e68d000a68807a0801d71003b74801c0800fe90011f4802a08001e70108d880080800c2f001918803608017c9090be4807629d7e001d4080195b12eb38800e0802ce3000cec801008000e348066c805c1433540072401fe000a021a26001220a19740190080023320253c81c202a2b8004a083d66d0000d480401bc5ac0002080009d70c0a08012080038b015f64803a080beb700778880146174200016,
  0x4c380006052884000622a59bc01060218d002a230276401e614d9200006080cb9f00076c8022080071f10f050804e08007f7039174800c0807d450004a4806208006df00dfa8801e153904003034f4a4017208039eb0029b880da24b32c002208015f70189608002080ac5b0004048078080094fdd4d7c807c8796e4002c5c4e0c0010030bf400720801ad70653e8800208002a14312cc804e080008b0800161080ab900a80801ac9037ac8801e080055d66f27480460800fad033ae0802a08004fd08006b90038c5009c08001af01478480fc0800b8911f5bc822a0800281020d0881140669e0000c080ca9f001e08800a080a4ad00231c802abdca20003c08005d5028068806208004491e140c8052080b9630002408036080244d01380c80fe0811ca500342880d0363af8001861bdf80042080201b070c74803017bdc4002008009a3043db4801e080486b0248d88034dd81400014087a180030,
  0x8011e70032f480060800dd30d6158805008002e7015d78801e6bd2a406ba5a719800a00843649000078800e080329f00fdb480040f680400aa032c20004c26e3380014c8cde0003c1cbef8002e07deec001e0800115317e5080140800acf1471e8800c05a8f0008e14115c001402537c003a04e348003c080842500b3a0800808001a508002650118f100a00800b93133ad0803e08030df0056ec8010080042d006cb4806008002f9582864801208bd44900003080240801597001c3880062b257c003c080b37d0083c481e008001f70419ac80bc24c04c02f802c4cc021e0800dc903dca08028689730000e3ba50c00280802239002c64809c080672700032480060af32000020c3d3c001e4f4960001c08001396fc7c880aa1781bc006c4a9044002a03b3f8001608189dd0002ac8008080249b04f31c803008350990000948004048ffc0042,
  0x8000f1080017f027705001c9d46dc002c151f64003a263ce8006c716a90000c080038b048eb8807208006412acd5c81040714a402fe227130029c080015d08007e100bc79003602935c00300351ec002a0533780016083e2c70002dc806c080028100a74c806631f788005408022db006d8080fc080be25002f58802008001f70113d8801001be280048cbad68000c080095900288080241835e8000627570c000e080007108000a707c5d1000c080148d02e018801201a86c005a08000957014e080900802659007000806602bb8c00a07bb544023ab9808003ce089d1c01960732180012098eae500000c803202c570001628c02c0006080184d058278802008003d100b908802e04f35c00060800df318045080866a7d1c007e08412e100009880be279f54002603d2800012080003b051964801e080011b084ee0800c0804efb000508800a,
  0x26dfc001e0800a75004350806e0b0e24001c080fc4100390c80486351e400060800a3915900080020803d0d00b3448010080032b00999c800c44d2ac011c08023b100769c8102032d580010081b4a5000588800c021930005a080094f10dde48008087d06500004c80065bf78000c4060b58004408da9bf000070803c080350903b9d880a008fdc7900001880ba1ed9a400540834fc000c08eeb5300003c82d00803f6702556c802603ee780036020924005a48f548002ad9b8b4003a0655b000300801bd7000c3080480801aa700d7408002274334002e0800f4710446080f23faff401b4a52f3400600ccaa4014608063770139e880480800cb50981b8800c08000e92c32a080369cd10c00fc080c8ef0005b48016080139f025470809204e644002208013af15f1c880ce0803d1b000c5c80d20343d800b408b2799000080800402e1880026,
  0x80010d013d1c801408007cf03325c801e07e338002a334fac002824c3b4006c08025190032dc80b60800f4f00bd70803a089857500003c80c8080160f0015a480d608003c70184e08164025198012408002772f8590802a073b9c00ea2d8238000208003d700eac4803c0802ccb04ec64803c08008bf370e4c8036083cba1000128802202d1ec003c08022f7000ccc8014053e7c00040f1ecc00a20801d7b003c1880080311d800be01c6d4010a080e92d00095880e80805fe7021d688014080002f0800511056181003c080028701d12880ea080052939455c814a080fb3f000ee082209e9a6000200da660007c522d68000e1d82a400040825ac9000174802608005519b5e38802808039a100e538800c080406d034b90801208019a904464c801408004cd03a034800c0756ec002867cb6c004208006a305e788805404e270023cbbbbc80240080880300075881b067bed80016,
  0x7083800360c6b6c003a08294bf000078800e213ab4003c32c20c00360803b1b039ea8800c23cd500028080011b0aaa00802a081895f001e8480060800133034e6080060902dc000618d5a8000233b14c003408000fb1c6e9c802c08062ff00061c8010080a69300036c806c2ef83c004408aa6c300008c831608038d7011aa8801408024dd004150838e08003b94f0254806e08468df0000c880a87cdc4800100a2f7800060801d8902969480360804dcf00da10808013789000dc08007d301ac8880303e6688000e24c2fc00186677b40036080002b08002090a9341000a0da9c4003c02688c007408227fb00121c805205aac800720af05c001a080baf100055080c6081fbfb0005ec800a2ccb500002250a6c00580205d400060d1fd00032908c0c00d833de5c001e27416000a808001fd080024100cd3103846a06280016,
  0x8008a5523dac802c0800b2d0547dc800608244b70000a0814a1560bc004e08017e909d39081b0dbab500432086347900013c80ea1f1218006408040f70556b0807a08004a907617480280db4d4001e080023305b770805a080376104626c808408007091a481c801e080014b13411880120807895016b0c801e08001f30a36388012080b2c300122480240b541c006c081518d0000fc803e03258800120808e150004fc803008002831165ac801808002870062a4801202af2000100801795000e40800e08027ef078e548016080058f004d288030030be800240822e370007508036080009511f06480300b8fec003c0c2e5c001225d178002c080064d00275080580ec22000cc48da5800060bdf9c0096080060700375080b4463bd800d4087880002e38997c014c02239402ce080006102cc108326083fc670000d4805eae088800061126d4000e0801e49007b40803c,
  0xa049f00064080254f09adb8801208355450003e4808a080004304ffb0802009b39000340800f9506a99880301f7f88006208d9dbf000014802208340250000c08060080001f08000533a9f810090080010f20f220801408082450002c880600803afd01ae28806c08000490b3de081060803cdf0006548324081c98d00009c83483d95cc00080801ee305492c8006309e600018080141b04093080640f286800020802a1d0119b48004080a40f000174801a0f6cb800240800ed159146080301dfa40005401f588006a08f33a1000024800604fd88004408017a5000df0801008005570a4c70803807a960002208000171e822c80320d8788001e0803a4b00ab8c800cb9c24c003a0806781002af080060805585011034801a080144d06fc70803001bf100132080098f4b7234809616a480003c037a18000403000000480edf3000621a72fc00040826fb90000848002080267b00c2e0802e,
  0x391b38011201ef54008650d96800ca08001331b7434827e0b7088000c0801edd036a10803a448a6400a204ee58000c08002bd192b4080260800d6901007c803a08230b1000180803c053e6800ae0a872c003c2851bc00020cc070000608008f500a3fc80700800653c5c9c48020930674000608cfdf900002880b2081ed6d0005ac80206cd34c0034080004f08000b54ce57d00784a2524009c08000ef02cf1c803627d06800320db4c4001c0f639c008c080079fc755248034080016101b6b48138081c8a7000804800e162d1000222b93bc00380801f0d00091c8024020e3c00b2087ba6f00015080b608016e50fd7bc80b8265074003c0e661c03480803bcb00126c839208004a902fa688042080062358520c80065c64b8001e08014590046548022532c38000e401fec001209321ff000028800408c5b0004208047fb000d5c800e,
  0x800e9b07994080103118e0002651c17c0046080006b1172e880261312e40012030aa800100808c0b0090a8800e0377fc00480800a9f00259480ac305fdc001e080151f000c48805c2b3ac000360804625001774801808000b3080043f05ba9d00a80801aad00094c80ea086447b000080804608002e723b854801e060b2800080800955060aa8806605488400041802c400920816bfb0008b0803c0a8b680076080366101cd94801a84719800ae0816f1300020c822e080006508000891421210096180000508000c57e11d50408080230300bc6c8016080010708005ab01627900302344f8000607002c00740801421051fd480306a1da4001611f9e800360c83c4003809d16c000608761f3000050804008004a300dcb08008072160000c0806265000448800a080517900090c800608001bb0f3408801e10d93400360814c9b001ec0805408010a5002ef8800208004bd0e22ac8048087869100010c804e,
  0x800fef0219248002080021d08002ef018f8100400800dbd024f00812c099c18007a5e595c007208000fb02a07081da080201d0433c4802a0238480040067248001808002d71519c8800c08000610b7c0080201c43c0000a0801cf30beb3c803c7c13640014080042712902c80160800d1f0046208044082662d0000888016020ed4000642d920008c08000df02dc58802ad613ec000a1bf5a0003e03a0cc007e08002773c908880cc231550002e08011f50030fc8464084ca3500007480c40b168400cc08071cb0040a480ae0800647037170803e0808db5009b8c80460800be1a138f8802c080013d03cad080103e175000320e0d44005a0806d7f01a5b880e4571fd000a0084c9000140aaa46f0000088078075e38000c0801741000e6080162d3b1c004808040f902787c8012922a4000020c64fc003a0800337006468842c080244d00285082ca080146f06a56c800e,
  0x80134f000f84804408007730d780c800a0823fdb0000788030080127102728880200e0df8000c197ec0000a0800f1727663c808c099f25500001c802a080033d04dfc0800409c92cb000018801e82f61400a2080010f2114e8805034cc180034081bae5001c508096080953500498c80c808011ab055ed480d892225c01ba0803dc1000ff0805c080146f026678833649964c003c0817807001cc4805a08000c10d240080423244ac00b202da08000c1a5e00004e2d492c00064d020800180807321000e5880e00849af500005880880813429000ee880565882bc005e158c70000208025ab02a74c804008001eb03a17c80120806e17004788801408d316500002080b408176e30021c8805a50491c0064086364001e08043ed003f0080120ac22400181accc4005a1846f800bc086932300008081960800d550096fc81e208070750072b080c04507f000340803c5b000be88012,
  0x8a7645000050802808014a10d386080660801433001e848066080071314029881940804bad00efe080a20803b7b0349f4802a08021e9001238802e08064270010bc8098042fa4001c08004190073bc80240b8d7c003248b99801bc0cf82001300800abd16fb0080242aade8002c0800647002de080a89d9270003665de9c00103bd42c007a02cb30004c0889080068080af990012f8804e01ad74010803c4e4004e080136d01ad2080100b15400066080e8db0005648036080020b080043f01f759001208012730510848006080017501e378808c0800425006dc080040ed9a8000c080b58d000ba0803603b25c003c0800e2f00d794801e08001390231008060080002f08002694cb841013477d38800d8080055726b9d882b80337a8016e366e240034565a1c00302f001c00180800ae514e5cc804e162b880024080260f00060080180c5c7000060812eef0002ac8018,
  0x8037a9012c848008155c84003c69cbd4004e06fca0002e080004f27c60c8006b8fb78008c072ce000302c4e0000460818ebd0005ac80560898d83000038805414dfa0002a08bb1400180c118c000608000ef289e708034080014bb977688032ddd8840012080070946442080f0080058f007e4080ee33515400720801675002a00806e0867a2100005c8058084ee4100003c803c08000490d16dc8044080b4bf000484801046983c006004c19400140f7a4400fc080037701201483be08000a7073668802c0e4aa0001c08011c327442880066022d4000608023090060f080602be9900068033dc0001c0800c730f0ee8807404a96000780800445010d90807208090b900a8ec812a0224e80152061234012c0f8c9c003408004cd4c971c800c217c2c001e1929c0001e036a14001a30fb3000d208064c900f63480de,
  0x80020b01cd908030080364f00065080466747b400320800d81032ce0802a0817267000dac806c08011c3002f548084d5884c00182b15e4007e08001cf08003f500adc101c204039405d0aa7e74005a080ed65000128800661d9bc006046dd7c00187599f4001c080022d37d04c800608062db000af8801e38c66400360800a7f0c618080023e2e9400400800665139cec8006c8f8500062084d363000184806a0803853001128801e08001850e835c801405e6f4000a080badd0047a080a208011810029f4802c0c4fff900000480462288e800080800529031618802a6b426c00942e8a8c001a02043800481680c8001c0801af300ae90805a077a6c003e08000250947008028132450007a095edc006ad0aa180018099b94d000018805ad67e7401925dca2001f8415110039018000077cb690801201fddc0032081fe3d0001788022,
  0x80d7110049ec80080e12bc001e0801c330193c081060807d0900110480243be1640020080011918f7548022022b48001808000490a9c0880b0080006d1b9f98800408005fb005a9080200930d0003a51e1b400cc068db401e00886d4300002480260576e8001c0801a351803c0824808292330002b080a008789cd000090804409a26800284902780012080083f01fd34806e0929a8004c0858cab0003008060080183703804080260f2f14000c05e1b40004080357d003fcc80360801b41006af880500801d7b008a888024080096b105f808018039650001e499cb4001815c1dc01007f22dc01500801f49009324819856aa8c012e080653f000db880cc08018c7001e20822c09b32800361150a40002a327a8000a0297fc0020080290309258480280d1d0c00120600900018080013900f420800608560a500003c80263398a8000c,
  0x8013ff03f444806c0801471004a048020080016f063d6c800408028ed0049bc802408459a3000474803e0800ffb0336508024080038f025c78800c293fb000340206b800d8080263f00a158801a080260b000c34802e6dada8000e0800595080071f00289500b40cd8f401fc08004b1005c4c8320080357100649c801008017c912471c80860800a31003fe0803a04ff74000e08016690198b0806a0d4ea4001808009eb0023f4808608003f10346408090080055d17d7a08034768af80038080374f0039f880180878457000058804270c6b40016029f58002a06eb8c003ca206b4003816781c002806eb2c000808006cd937cb4800a0da32800423e5f74009e1ba8e8001c03354000361b27840302cbfdb0024401db9800420802af100855c80080803e8105344c802a17fa20008e525c8400320800a8b009da08168024bf0003c080139333ab388046,
  0x800d01004f5c80180800049290c7c804e080004313470080020c6c64f000004800a16e1980030023b680078080283d025a588044080018501be30800608008dd224a0481180813c3900018c80261c12d8008a0800f0d0634fc820a0812acd0000e080100282c000540811b310004f8800c183d80002c080d3550001288016080028105a30c80a2050bf802220800de5007a3480060802507000a9881ee081a47f0011d480180470e40120080071301e0148048080103f01b1b4800a080be79002658800c083998f0002a08006080015b0b985c80141cdaf400b808038a70180e480061bc15000260801795004b4480340800fb300300c82780800b5d015de48034057b7c0024681b7c000208023a700468880a2a0507400d808002cf03677c8030086831b0000a48022080006d080009d41ae4100240801159013368801a08001070237f4801e162418002e080044f083acc80540a8d9bf00000c80780809c3500192c80e6a8aa38024a,
  0x804cf300fbf0800c08002d70c0d28803a1dbefc0036080fadf001758803e63fd64007208046b1000bf880429dbd9401a809b6ac0236081f1d7001208800635fd7c000a3d7d18003008007790229c8801808002b3044f28803e024ed4001c098b61100000c80060800eef001218807e08046d300093c846442c79c000408092bf004d048030080003d080034717d0cd00120800c9d0385f8803608028bb0008dc800c080833f00062480300803091006dbc804408001a303c17c803c080420502e874800c62b8ac002409607c002832bf8c00320273a0001808023ad010df080342b2eb8005a0211d40186080028126a8e880740800a85003b60803008000a308bf4080042b9a2800a805fc58002a080134500c3e48030080044501692c80323619100048082956f0007c080f00800a9702cfe085020800dab00d8fc808c03616c001e08025930008f8801c080398b0003f0801e01c5b40024,
  0x31eb400cc04a61c005608009ad0044f0800a2a0dec0002063bc800348e72b0000801a2c000c626c324002808008158a243c801e0800ffb113fb8800cd1a8d00068080031308eac080040804813009108800629db4c00180801675000c84807a0812dd50001b88084080035f01b28080a80a4e7000fc03a0b8006a8f40b4006e08438710002c8802a05ee5c00040800aab3f10bc800608004cd00c8a08014080b633002a588048080045d0bbac880283fba1800080834c8016208030fd00a60c81d40810fb50005548208035d240006082439d000480803c083f2710000a8801820818800240800977002070800c0803173022d58807a08032290008e4821408006ad04aa3c8158086254b000164803408000d301f73480200f26cc00280800e9b01772480060288d8000e080881f0005ec801c8be0fc002a02d60000023e5894005a3ef0c800cc,
  0xb10960009c080089b4869a88086080079f04b2b48030080060d0352fc805a48335800760800d69017f3480141ca444008a05002000d699cd44008a080010d08232080c698d41400920805c09001cf080a8024e600078091d5000305d9a30000408a174f0000a8800e1df50c002a080023301e6b88072082b909000094804608002a100e3e880ce080cbd100017c80e804fb54003e08003470064408178080010f00e010807210952400e6cb40a0006a08003d11a8164803ca5ff3c001801e3e40260081bc3b00166480700801a2f09567c805623dae8000a08dd31b00003c800c0816a1500285c8056080092b059300804208002a5080033b021f65003a854ef80020a7cae80006080005908007cd03e405003c0364fc004608000d304ce78823c0800061d7e1c0802a04bfc400060820fcf0000a08016080087101c2cc80f208095810035b0806a08762170000b483b00ce9740004,
  0x80057701cadc80560801079386120801e080207d003f34806c08103a300019480161775a00054021ee8019e08003df0ac1f481e008004b11a0db4807ab13578005a080510d0007e48028080d8ad000a8c801e218ce8005001ac9800128a44840082080032901de808020680240000a0800fad00f03c803e05aef00048080025102cf208088080248509b7308066080eb3f001d94806c080006107fddc825254127800420c966c002608079930002c880101999f8006e082758f00010c8004080553d004bfc802c0804bf1009d7c802808004810051248020030cc400541e2d94000c0804799000e9c801e080017f0ba6d080960800623004dbc80481614dc000c0807fc9010f64802e08192130001e0803c08005db021e5880080e14b800b405b37001da08004c100300480ca08ba14b00001882c4080f23b0007e0800c7068d8002cdb4810005a08003ad00872c80180314bc0016,
  0x80d4e3000514800ca93afc00e20354900066080395b000a148048080009d080020b022285000c081cb3b0004148086048110002208287450002dc81f20a552801ac68315001240800cc702e51880089928d8002e0813c150006e480d808010a51275b48050108e84003a0800e2700547880140d7db0000424e80800061e759c004a188068008e080658f00035480240471e400260422780060a5792800a608000a304f52480aa42245800a008d85b700007880a408000b3657af0804e79127c022859ce0c03c608002ef00561880164bd92c00661a8c2000540805ae500a9f880380800db76bcf788004b75dc0005ac7e42c00061eee800056236fcc000a0800a939c5f40800c0801b83165e2880060d062c006e0809f43001b40803c080041900f428806a080006508002930d7e2d001208c9bb100009080440800fbb0f1fb8801c08012b51858508042,
  0x80195103eea4805c96025c00342f226c0032076058007808c58800060803991002ef4810e08002f53f4f30800a17abc4005c0e0734000a92ad50005a813144011402ab640056bd5af801ea082234f00017481fe080100302fef8801e0801fe70034a48044115dec00100800101080023b1047cd00060801bd11fa5c8800e5c824c001e020ed00004ccdf980042044634007a0bfdb0006c0805e8b000278824008005f3088e5880a604d79c000c1c536c00500817f51001124808a0804c550376408018555850016c08009a90255d8815e268a9c004204e4e800ba122f8c000408003b307d88c802c036e8c005274fb80007866201000140802c8109ddc8802a13da7c006408003f501329c80b60800fad57f1a080960ac804001c0808893000c0c802a77b5d800248b3da000a80b96d00002,
  0x800acf021dd88018080138b00cab8801802c198000c080e1fd00011080e20800ceb0052bc8032080009503f188808a0be13e900000480e813f7f4000e080247f00473880121b21bc004208003d108008cb003dc100cc08948a7000038801c08002f9039d5080204f4e10003008016bd00efb0805e0800fd128419c8042080064d00d6b0806e0b4b54003a080024b0095408098080035510f6308046080102b027aec80f008021f106093c809858a7340124081f52300033c82a8a5c4e40004239bbc004ad676c0007e0800e5d00827c8034080924700021c80126771a800200803f3d05cff880300801aff000998804c07128000a4082659900030880b41a2e7000180b152000a6080063d00d92c801e02c4780078080b2fd000f1880560800269ce975c816cdbddc400de3acb1800fc080110500999080500800515047cf0809608069e5010d3c8168023b6c0034333324012808000c514b93c8028,
  0x107afc003208001f30b176080341c00c800020844641000074801cbc12dc00480ba8f400420802875028ed88014080020b080041b008d4100180801b9100adf0803a080026900aa4c804804e63c001e082c1a700027080540800c770436c88098080264b000898809408123eb0010508176501a0c040241f3e0007e08e5c6f00005c8040069edc00c2a009a000600800f47028a2080100836c2b00030080900803f91007560800c08003d1004d58801857dba8004401aed000160802beb0749c4801408002650840f4801e974080001c03bc28001a08112210028f4804808001eb00b504800408953fb00009c806c6eeb9c011403b0f4001808007b5015fb480323683980048030ba80028082c8c30001f8806206f3a40046080438b02d138807e4dc45401fe7fd940004202dd44014a01aef801200482b800b4d398000222791e44001a,
  0x800a3dd7b1dc809c73fcbc011c08030cb0565248310024b4c005c117c2c003008000ef08002e3021c4d000a08002a50114c0805c6ecff800480801f9906b3988060025718009a06782400060832e750004f880420801ec50018e480120ed570005c564868033403195003600837f0003e08039eb02321c803608000430bd8d880300adab8004602159400121664580048080d42f0001988032cf17a4001208002d70208a0800c080b54b001eb8804e081c2830004c480520803161000558804e09172ad00003c8062080a9b1000dd8801e0801a21007e8c800a089a1bd0000488018080cef5002c58806002b7e8005408009fd02fdc0805c0800c0b0da3f8801c4707f0008a0800115044fac8224020534015005c52400f00231dc01c003300c014c04db6400b808056e7006aec803e0b09f0003408012cd0040f880200800d3d0045f880d80802363018e48800a,
  0x802ddf000c448016667ef00038354c200298080254f075ab0800c0800377016cf8804408003c798e790800c5a285800120216a400b208000bf0db3308008020a20000a76d6ac00420804e170009a880060877ca50000b4802c08023590018a480a608010b1037ed8809608005cf055d34801e2937900072080159b000b1c843432afdc008a08015b50019d080420802eb70103cc804c08036e900c1d4806c0804df900036c817c3624c40042aa34a0001208e5e1f00001c801e08000b30154c0802803b4f00038080013324b90080840848e7d0000c880046bf6d00030080044386dc30805009cb99700001080e2066b9400961000053d4dc00803c080089f0048d8803805cca80006a914740022080a11b00b8f880c608316fd00044480060d7f10000c08003c70143e88084080025f080031302ca9100bc080010d14fca8800a0804c67002e2c808017a71c000c080365300b02c80540800b894af56c8064,
  0x53372400bc357cd4000a27d7d000203d01b00076082499700017480324e310000c0080281b0a0d8081d40801ef7001be880ba0678bc006682ec68005ac5bebc0040081a23d00093c801408221590000d4800408017271b0b04800204943000be0745a4000c0800a1faa9b2c800608823000544909c802880c9888027008004cf01d14880560802b550245cc80360467e00046080116f080f9481e03491ac00680ae6340018c2f2c400280800bcb1e03248056080103d01043880460803c7100293480180800d0f06467480aa08052eb0009f8801044c80800360800d2d058794802601f090002a05f5e4000608157b7000290801808001df032060800a22a7b4000c37eb7c006813ef64001849b0d4002a08037f302faa080360800301080034700661500ba750d4002740884f770001388092083276b00070c80720ec150008a,
  0x31b3c04b8080011500e5cc801e089df8007008008ef2c8b4880540800c6d00f7b0804a08002b300aad480460807633004b30800c08003b3005988800201f06400120802f2702dd708016080fb4d0000e4801a08001079ba890801661b80400620896aab000040800a3243cc00180800a6fbe01ac80740801b31000ae4800c0800e5900256c8034197ebc0062d15790007008005e700ae90802658f6c402aa08022bd001f50804408005bf065f1881d40801675001ba08022080015b080025701392d000c5ff46c00680800dff03b6e4801803ced400120800eb70119e0800a0800445bb26b4804e5ebcf0000608015b5036f54812839d8ac00760800509003d98800613320c006c08014a1002064807e04c1e8007408019b50016a0808203011400da080064725c798829208000f1029bbc806c0a8733500000c8038084b0890000748040080185500156c803608a81000b003af3000640800607007e788006,
  0x7b0cf80082995ed40050079e1c000a6b070000600803259000540803808000e5dc84d08070080014b0800209021b71003808001250a6e80800a0801a2d039e1c80240802ff500e19c80080800bcf00137c80643efc64003c08000610800233027595005a080517900ac2080da0838a1f0000dc80c01a590c00ca082830d0004c8809e0801a6b003fdc80a202be8802b002161800e60810187000184814a0806bbd016f888006080189d0145cc800c08624970000dc803a0801639001c80800c08009f70025f880126c52d4002a1f3fb0007207113c0024080007f08003d1024a2d00320ac4e00030080207d0b3000804605da1400380801e490047b4800608150e9000488809419c2f00006082200300006c801208001bbc93d20804208313bd00008480020fa078015608306e900022c81961adb40000208003fd0308cc80a062e5e4002c1ac654007cbed4cc001e0800257064e908032080015d1b7cdc8034,
  0x8016930027e48258080bfd500390c804a560750005805f0a0000208032b700b314801c12c99c001808003a10088748018201e3400021b3dc0001201d0fc005e08235850002a0814641090c032a028c0000180800b23004e10800c08173ed0002988018062e180060080052f00ad188064100001f2ffa008050b2cb20001004e0c0001e07202400120800133396720805c09df5800a00800f4d004c68830c080001d08000290aa551000e040a3c00280805917003594803008011a700507c8002080010109400080c608356f90008a480063530c8000408003050b65e080025f254c003a0804eb302e4e8812cbcc43000ce08014cb0baddc804884119c000a0801b7f0b685080200801fd3001e10801e18ef6c001602e6380038080069d002f0880a801be0800700803457064b188386080514700228481564b8b3000820800dd502534480440801af301d2b48006,
  0x80083f4b0924800812392c0046080029500fdf8801e08013d50030b480780801cf90e8df481140800989001c74808c02266c00ae080028306c3d0802808000c71fb360802a01e924002a0800949135eb8800809233800347a73c00026081172f0001cc803a0803ed702b6808024080251300091880120802221012b34805608011a113716880040802ccb004f20803c03dae800420800f6b0178ec80c8771a7c00ea080031308060082bea7ac2c00100800fb551606c80a808004a903702c803e0935a800c62e04e4024028028c00960e3ce00004d31688003c0801543000ae080200856bf9000320809608030e500157c803470728c00440801b41062d0480040bbd7c001e136ec000069dddfc0012080023b55f2f0800c08022850009d880b608008e9004ff480280e47bc003c080017f15144c802a036090004e080026900a8b4804899881400241b392401d4,
  0x802867042bdc80a2720600001409b488000c2a0a4000060bb904b000004806a0800db7051060817a0809319000b94814c051574002808d55e70000848036080e681003f788024051d50008c082b307000868808a0a066c000c05c89c00180ebdbc00480800e4b017a5c8046062ac00120080b52d00018080540553f8042208037a9006cd48046057fa8000243a6ec001614a018005008009a3001da8802e0801a93002a6c800827959c00180800883022094805808000df080048b016a1d00260801d530009a0800425912800560803ab70257848084077204010c7d21dc005608004490432208184080036d44ffb8800c58bf00002c081ce610007d880a20806cfd001b948004080b89300096c801808a9d7d00008480607beba400780817d2b00054c819a08018fd00f238843e080139f0c8564801e0800581010bd08016087b83f0000e48096080003508002b32c90b900024634840010,
  0x811813000dc881ee02e6f4001608000e503a1a08012025a640008080029318347c80220392e80194080243d000c4080ea0c3394002a2f520800584e7c68001a080016700c73c80720801381004210802a08004b14e56e4801e0800265008440801e0809395001804801c080051100372c80260803cdf0023008034576f18007eb3a924001e08013af00f72080020800241009cf48144086294700002c8042080e2bb000370801e080220f000fdc803a08025ab0434a0817c01bab8023e181f44000c08006bb32010c80120806a9101b15080500809e2d00ee10802e080096b25d6dc839c125bd4007808010c9004a7c8002080029302ea488018082a08000688c5bc001e089db0000a2cacb4006e08036d107612080060802c77000a3c80040401c4004a05a6280004067b300026080526d00b3ec80180ab22400120800a497c12f08076080bd95001374829608015c5277b28815a,
  0x62f3000160868cb90000cc80500616b4003004c01c001c1f8a74008c471634003c086010f0000dc80160470700026080004917e8148018080051b0071248012080033d0161f0803c0801795003fc880241b821000280800aed046d4082480803dab00353083fc07b878009c380000290e000c0fa0f30cc007a1f33a8004608006f70dab7480360dd460000608073e50003fc804e0801b25091068800208004e152574c800423d0e4000e080022300b6b080ca0812efb00102c801e08003970c28808048080007f0e379080025f0f44001805144c0006914b9000b80800281010d40803c08406a30003a880cc08079390115b080ce3909ac0006ba00f8000a036b9400365dac08003e1ce5bc00cc0800c6d011d5c801801e47c008e0802501000e888048d240f80020be2f880076080044f08005b30048b50062081cc1b00039882980233880108,
  0x811c23004198802225158c007a0801979003b008094080259d00073881ca08001af0294648322024c00032a080e2cd001044803272581800120837ac003a1e7e30000c0885d5d000078800e08c4ddb00002c800a08000d30284b8800879ba78001c085b60003c70ae68002c14d190004e080268100104c80060803173009c98800c080020b05ff50c036834b9c008a08003d73fc71080060814f8f0000d4803c01b8fc000a291768000c67aca0002a064b0c001e08010f10019b080449022e8009a11901c060c08004c7005a54802008393e90000f4804e09b2e9f000020802408000c70800101013839002a625a0c008a03245000d6080028d01a364804208038d704fd4080020800259009a4c803408001013cda64c042081183d001dd08050080187f007090800a0804c21004a64801a046f18001286792c00242d8324002a08003a159a3588004080432500dfe08008,
  0x753d2803780907c1500002880822cd954005a66729000500800853478e70805409f3477000008802881889800122c6f1c00120849ccf0000f081b20800f4300265481260800f53004340801e042094004203df00004005e08000920807b8b0096f48018816904000608007737d6920806408043a9010a58800608084910047f4804e0801ee3002f70802a08077410028148068932f54002204933800503b4ad800362dadbc002a9c37280004080acaf001f20801808001cd04779080a808002570538e080c60800443007a6484b0080076d01e27c818054f1a400020800e75001f708042080042700a03c805e08002f908007c90082b1000e465a1c00a20802359010090800a0800fa3003cb4802008005db003644802a0824ee900012880280801ca30027a880080a7a6800120803ca7004aec80721dd8c000544f5a5800642a35100024080035901ce188014080b0530002208054,
  0x597cc00140801b830020e4800c07e70400300800e1d00c314806c09977c000c0801a690101bc817a16ba60003408010c92f5a58808c05f5a0000c113c98004c0801583003f9080680e0660006004a8a0005e08000891cb7d480060800a93046b48809808000715c01e8802a1c6dec002a0672400022080085337c16480540800c41002d0c800c08363d100014480360800e6b0ac3b0800e0808bd900a724801002189400d808000e503a254820608014a1007dd882e00f7638001a0af90c003a0800aa9007d70804406f06800280730c800140800287009830800c64c708004283c89c002a0800a8b00578080284506f0000c090978003808028310034e8802e0499a401dab1ad880098032b18003408001b1477000805a08098c30012248014083b7110002d480160cf6d8001a0800e176e873c8016217c38004804fc980008,
  0x83dea700004880180b3ef8018c04509000fe0c466400cc09b42fd00001c8222080144d1a2588819c08000d308000fb4fbd21001812339000123564cc002010837c00060809bcf0026c0803402d9a8002004ce68007c080cc4d003720807a080143b12d9dc819c070494000c0800469263124802c70af8400040803c3502ba7c804e0800119352aa0802a0347040272046d68018c08003ad158810801c4aaa98004201f2e4003808068d100043c80300cbbe4005807434c0044080ed110016cc80160808f23004560805c0804393001628803001b4b800522be504014a25a1f0009608327d7000594801a39bf50002407a34800060800683066ae4805a080062b037f78804633eb2c0030092c95900000c807e06be80009c19e858019808030710140e88282035c64002008005a7019cb4803a450ba000020800a81635f2c801c,
  0x383bc0002a08000651d201c8286080074f01b4e0802676099c00525756700018080416b00204080903c0ea0000e0801051111e8c805a080004f2458d0802e080178d001584800e025ee8005808001250186788014080649f001900801c08036b9000588800c08001a30310b080de0bfa24005c08003b963a43c807208004eb04013882e808112690002d88250082235b0006788024080316d00a320804e0801ab1026e5c802a6b1750000c14b2a800c01186c8005a0811b21002dfc804e01bd98003e080296909fdb4812a08017230019f8805c08004a90034c0802857cc30005408003e50a1958804810e078002a0b4324004402671400160874093000030802008390050000708030050b7000280324c000140817e8003a0802ba90ca56c8062238fa0001008029a7012b40803008016d30526e080bc0c848800483122c801b401dc10007a0eb8340022,
  0x157628000408036e90004e0802008002ab007ee0801c08096650011b8802aa73244007208009a301cbf08080aa3fb0004c08018fd12fdf8801808002231289e8808a09699c031a080017f0c39e080460801f671540a4801242d59000260800f5300d5d4803c093e4bd00001480be0c459000440a6d7801ea080fdeb00138c815e08008511284e8806601ae64004816e04c001c4bbff4003c0802ba30074048020108fac000a035178005a3dbb6400143ab4c400481a809402ec30db5400d80800fd1009924805c033e3c000c01f72c002e080062b028518800c200000308001bb4b0001403eacff9c003a7bb3d0019408397db000538819ec63ba4008408000610444448076082cba3000af8802a080013d040704805a0830dff0000f080620800e75001a6c814e080002b08000831db891000637671c000e0802e25000dd880300805a2f0002a8804608000b508001193917dd003e,
  0x721a6400020806a9300afa8802a08a787900001c8004086ddc3000024800608005db161a608006080051139d53c800c080038f07365c80200800305009bcc80460801f1b001cb080141953b8001e30298c0054058b8c002257a020001e08351d700033c808a08002e716d3708014080348b00a348812c08007db2070b082ca033bcc012608094690073908072083f0c10001848070080008b08001f305e0d50150080035f02010c8048080556701974c803c7eca1400145fb9540046200310002608011f52ddad480460800a9703ed78803001eaf8005408009ef0710d0803001b990000e0bf5ac006c080189b00cbec801c08000e50c849c805c0801d21021614802e08001cfa2bb50802c08006230df888802808010e747c298804e080037301cdf48054bff55c004e0800a7f001bd880620558340046075918004a089d81100002c80d6080003d06c3d880740801c3d09e41081c80800aa9004100808a08008f5089dac8042,
  0x245130007201a6f4000624f54000da05fa44019c2448fc03f608039bf005298801a0b9564001608014b10106688044080007f6ffe00805e080013d03549c804e0fbd480014080487900088080b40b2a3b50000088082b3cb1400ba080092f0fa620802c0832def0001e8804c091725f000030803e879c7c009a0800347281a00802c9aee180018083d4090003c88060064648007c0801607028bc0814a099d1400084c4dd400588a56f400b6057d000028080151f000ff0800e09b8cc004e0963b80012057cec002a5ebb8000060809467002a6480460813faf00277880066af8cc005408007c30331d4804805b914008024f3d4009c1e7a840108158194021c080094d047fec847e09b5c9b00001880480815175002aa8800c080077328818080060809feb000ef4800608242bd000288804a13929400647877ac00c0,
  0x3d67800d2335134040c082c9f50009cc80aa1870e8002210bdbc002a080023900f270802608010f300149c805208008e102afc0801a09c92a9000014801276d4f80024080747b000fe080180800d8b0024b08024134c080004080018d07836080540eb728011008001010800449037659000608007c300cc4c808e091e19b00003080840804729002718803008099950005888038061718007c08010af09bb20802a291804007e0803bf5026250801e416d9c00da95bf6000fc08000f139f8788658080151701cd888090080097700ea48802c111b00003c08001c10392f88028084684700004880060800c89016fa4803c0805f11004a7c800608000c10944e880440c51a000a802aa3000361b79f400040d29fc0024080103d0c731480187f7214000e071678001c080001108000531b30f10002080198100146c801e080154124c230802863a200004e0800329028f1480360804e050139f88024,
  0xc2dd5001d008000f1015af080580240c0012c0812c6b0003788002ae7afc004e0898f95000068806c0a1950001608005030097bc8062081f555000280803008009ef0044e0802a0278e400b403767c000c1006dc00ac0e370c002c02c794001e080013d06e3e080340800e5d5b64b88090080a033006e588030d964280288080031d012d688008080260f005f3880182b1a98000c0803e33003730803a03e214006c0802851015edc82dc1cf8e40050852f34004e080051b16be3080a008548db0000f080f80804b0d014260802284075c001408002510065bc80164ebd1800360800ab50f23ac805622ddd00046080715d001bfc800e080183702fa98805404e2e000300805d47019640801202267c002e1590c0008a2be714002a08179830003d880600800af30cba4880c601b26400fc080026503c3fc817ad78320001a0d21dc008a,
  0x801acf005748800e0f3c3400460800347024ab0801e01cc74001a882b200006080332500e43480780800779018074801810003a9006f348010ac982400140e61a4004e08009d9016cd0805403542800100800a49062e38808408001fd022b0080e608005fb0071d4809a080006b0800355033c010024082d5e7000168807808001a50de828804408005b30074c0802408014330048888036080cdd9001ad484b008001eb01460c818008000972051cc80823fc5580008c2d968001c080091d10a520802ad8084c00021990a800b49e10a000c00800827c93f20802808046a9029850801e20e404000e07494800040a443000061e6e3400840801b370c2c048036080023babcf30805a0804f6d0033fc804a6c45b8013c0988b0012253446c01d20805149001ab88036086d505000024801294b37800420800cc7017e7480aa080010709dd6080b803a710001207335c001e,
  0x82dd730007bc8018cc950400060c8e3800360801feb0061ec801808001c90082ec8096080551b003b70807208001eb03a3d48056080009701cee080b80821ca100045081224e437c0292c7cc98000e16faa4003c086924002e0800359030408801801a8080012365694003c0da2a4003c080224f003e04804407afbc004e080972b0001d0807e0c6f3eb0000048004080c9e300375c8042042378000608016f70f2f1c810402858c005e080001708003010e2cf9003c08918f1000060801802a570002c4ed2b800709cef5800360a9eb6500000c802a08004550119b880120806aa3006bac803c3bf994003e080006708002e302f261000c0c5d88005207dcac005608004c100fa7880a0081b15b0007f8822e97ac4c002c080102b00cdc4801207e2200004086a9cf0001f8808c6dd00000b2081cfd30001bc8462325218009c08000ad0cf8a0802c01ab480028,
  0x812017001534800a08018d700459080200800a312bd0b0802808fd60006c08157a9000138803c087d3bf00003080440805f27000578803a02a9fc002a080023b069780802a08076c3001f4480122a9888009e0c501a300000480d608009f5027de0812808000890f065080160800751048e0480841e2cac004e080a231001e0080860fa2ec01c80800c6d060ff483240c01371000004809408000e90134f480120801ba7002fd080200800cb900169080460315b4005c3919dc001e3f5270007c0336480018050d180002080002f07b5548024061abc00185e1df40010080042d020904801808bdd91000054803008018b90067a4802a341bc800b00800c5b00359880844be300005808044f9008d9080140800059280618804e1a2f2400421a85980036080159100ded480160800209007710808408002410064f88048056778002408010254436d0806602ff3400500800443055cc48058,
  0x5f8e4006a085eaa5000060806801c8b000180fe620001008000b5498000802008003f1ab0f4080460af1f4000c080beb700188480203b0654002208049e70005b8801e360f54000203572801c08fbb18024e080f2a700443c801608006f19cbdf080320fd5d4000c024d9400a809d4cc000a08004930654f0818e0800083080016f101ac500c402adec00b4dcae5c006c0824c3b00039c8014080510b0155ec800a0800cb3083970805601e28c002aaf979000a801b4c000220800685002a8480c00802da90244a48014448da4001c3aee4c000201dca8001c26fee000c863dd30004e08e97c5000064807201b43001d202c13c012e2085d0004c0801343004188801e080275f0046ec8042096933f00001880261737dc004e082271100127080fa19503c00320801529007198826a080296f0a50a4807e080909b0002d88012,
  0x801aa7088b70801605c16c004208001370290408020051500008e1dd45c028804c62c00f66c03d8007a07dbf4014269a17000b60800ae5001da480640ffc9c0024b5ded40014362eb4002a112a6800121d188400180801bd700dc2480362006f8001e2687bc003632fbf0004c080a8a90007c88086080040908005cb00ac0d004c041cc400d8075edc0044080bb9700590c801c2e0fa401a608027b301ac38806608022b7000a0481c008048a100ce3480de08000c146077080260378f400940803085000f3c8062080035b004f48828008282f70000a880b608b024003c031a74001cc33954007e08004cd04ecc0804408044450014f8801c0800065333600800c0800985002fe8802a08061c9009d2c80920801e3d03593080540808ac10001d880240800dbd2cc680805a08127250035fc800473860c00060800af103d158800e08000c519135c8054,
  0x82b325000774802a08016a9102c78808a08002bd0086dc800c08000e904716c809e0ded600048080034702b9308016089dcc0008068894007c0904ec006c27591c00ba222990000e08183c00704492d400ec0800161080088300ce55006471c85c003208057a901cb10800c08010f110bd48805818c6a80020d7f308008406128001b40808357001338803011c1a800600a1cb800780224880062088c5d50000ac80160804e2b030918802601c1a400120808d9b002468806408000b599ba60801232e014002408060d900147c8194080156b2604dc82b208239710002788036cc65a400c00804c2d000efc8022080068505e698800c080c81d0009608018080004f0800185056611006208007e10046c480ee08000535077b081ecb65488001a1b1dec00044905cc00021138a8003c08010bb0012408010080002f971b20802a082b9bd000bc48014081138900181c805a,
  0x1e2c7400b808002a50056dc809c08000c7080062b0184d5001e07b31800360f348c00260805b2b00ca4080300800e4b048ee0803a1a8aac001a08100ab0000f88168081063900470881265cd18400280802303043d0480547cded4004e3281880248409b0801b608cabc000c171884007c08913150000fc80720804e950052c8803c0801ca3005a6080320267ac00460802eb1031cb0802a080366d001fd480a40809cbb00050c80060807ead0034e8800406c780007abecef4003a5a844800060808a4f003144801e2bf590012604aacc0078825f9c01c40802e7f083dec8022024d6800080800e7d001208803008000d308003df02d849000409027000ce080013d080046301b18500a2051730012a05463c02de05342000240805cf90014c8801224ada4004801faa400a8080032b00979c80240218ec000a091818004221924c006c,
  0x80015102caf08164080b8d50001d8804808aa3ef00002880a8184948032a08000d308001250198dd01080802285000754801c0787bc000e0803b59003e908010062f700036850284006c080541100bed480300800061045aec801e187950003e08602cb00029c807808ac3f1000044801e0805beb00339880840838927000080823e049134005a080041b0578d0803608000df0204b48026020b4800286020e800480c3828000c0817b4f00102080120813b8b0010148012080195b01dad88036082e75900027c800e08002410c3e5080b408012b9033d4882200800923a644488200080341b000bd8804e0800be9007e1c803c22906c000a080028d01b90080f008000ef08004270443a1004408003add8ab58803c084da0700032080760800dd55c685c801e21a7580032080119b00772c800c0806b9f0032148028080016707e7d4819a080ac4f00039880340270f0001e922c4400140800a570018348012080020b0da4588046080800b006aa48050,
  0x58f90008e0801f7500ef4c81f808012fd01b624804e080be6f0001388084081bd6f00012080328d0394004c09c7d4008a0800a6f0034b080cc0800727004ba880a20843e3700018c804a08002ef00d220804204bebc00a608003974b1d108288080022313320080200807f150006408018080125f00c47080060810c1900274c808409edac0046089a90001eb1b39400020800527004c70804e7710c4000608013691f6da8805213d90401260305b802943cb0700194028b38000c08001a51053b0804ecbc66c00220806df7002010805a555f84000c448dac002408001eb07ce0c8008080eb090003bc80360812cf70007c080d008005cb0596a080a80b0f10016a08000ad3c422c8052080184d00346880081050b8002a08001a32489bc8048080092500eb9c801c3b145c0012080019108002bd00bdd90008080b8130011d880700308b8002c0800cb3010e4080286615f00030,
  0x803419090af8801404ac80004c26cdd800082cdbd8003a2aff6c0050080023b53aa0c811a0800067144c70801c02ccb80062081284d00013c800c024cac00340808df500332480ec7856d4015608009a92c5510800a08b19cb00003c800c080de5900060c84ac1459b4000a0800aa901e6d8802c080035f5ca160807605fd8400148b6ba400162759a0002008006c54f3fa080be080cb6500150c800608000a308af48802a183a740008080016105a76c80280800a13001a0480665255e800125f06f4001e080006d3afea8800e081b7db000cc4804c0800269014514805404821c00c61bc0f00032031fdc001c0817f4b0001a480b616d8b8002e39e844024e045d700054080f595000c68801208086a700319c8004080021d006bf4807e08005b300690080200ae5c0001008002a5008be0804a0803afd002dbc804e0800b570334f08028442e600008,
  0x8000fb06f910803608086a500137c802a0800713166790803a1806240038080187d00325c80423714f8000a08079b10011ac80321176b0000409699cf000018805408072fd003b40801e078aa4012e306c3800c405c3a000b6038b5400160805eb702740880b40800335007ce0826c08032f900a828802eb7a23c005407b414001210d46000080e8c10002a08001750287fc80a21d8c7800600800b5d006428806608104390018d480700805ca70004448062058168000a080fb2d00081c8062080015b08002ab0372d1004e2529bc0052dc5a5001b219dbf4005808002bd26313c8104082ab5f00013480820809b9300c870808a0811f51002a6c804445898c002a08004437ef5e0801c0815e450001f8809808018eb1096188048080163d1f6588826461192001660782f4000808000f10800527038cfd00040813a6b001224801e9123c0005a2a1fec00260800071065840804c,
  0x808bbb00241c801ccf08c40006080051134531880060751bc003c2bdbd4001a08018d702dbe0806408003d71a5608803609c139300000c802c17e3fc00160fc0a8003e024d84000a05497800260800f0d0218548066080143301384081140800101062608808e0800e9501d04c80800803413001ba48054099b2c001008dabf300002480180801b91036c6c80c0080061195670c8042080509f0007808032073384037c080233501fe0c80660e31a8001a07d834001e08015c5001298800a08047c3017ebc80a8080063d224bbc80f6080094d0af548807e080b5af0008ac800e08035c302d6808010080b173003de0802a080007102918480984b4ce40018080dcbd0076e480220800233006588808c02ecd000b40d8278008a0801a930388c48028080002f09566480980800133080020903e03d031208161b30012d0804639ab5401b808005510316f4801676f5480012080417700615c806e1de2b8003c,
  0xc97ec0060080010f080041b015f3d000e01c7980048080eb31000388800a080015d0243cc806e08020b9000908801e039acc008208051890003a8801e1013c4006c2da2cc00ec2a890c01d2080ce2f000468804e0800af175a14c80122e0f6800541cf230004e08000890c3e1c80ce559568000c0800e5d00a78080340803d1f0011b8803c082b72f0000608002034c6400181a8904001820c0a40010080210d00a464802c08028c1001b8c80e80801391003bf484f205ea10002c2072d8009c66968000ca0f561c000206f938002e080332b003e1c80026f3c0800167a052c000641faf00044047f780034080001f67d220802608142e10015ec807e0597f8000408009fd00459080722ae12400560801c0909e080802a08089ef0028b48048be4e540174bd698c0060084f66f00006481ea13cc20037408008db010f78810e,
  0xbda2ec0012080b2a9000ee080760801aab0534e480266f00980046887604014008003ad0148e4802231fab80026080aa5700017c8036576da0010c08079c9000378805008027ef0005d8801608023f3026f6480141fda340030126adc00ca0bc3a0001450f518010824cf8800f408003f5929ac0803c0a51080020080e639000ab8804c0892b00030100004f161e50805608002f91222dc807c0c5334012c18ea2401dc08007e103a8c4805a08005ab0077f8801c08002810800409009f9100300815c310000f0800c03f9d8002625132c00fc08018df007ba480121800005080006d5cf5d10118080089f00df20800c0800355004548804e08011d1008e44809e0815f9b0000b0818008b5d00166043134002c0820bbd000494803c080af990008b48028022ecc00d8081f66d0008ac8014093f9403dc02274c0098082688d00017c801c172764000225c4980052,
  0x13c7b0005a0312ec004e080044f0dd860804614832c0008080013301666c803c08002330085e48018afbe6c007e3ff0a00006080bf4d00131c805808002cf020d8480020bfde0005a1d848c00dc0803ad5000e1c831401dce40016080031d2472608006020f1c006e080016f015568800c08001e722dc20801c080010749ddd8802003864800465bf2e4003208005db00b008803a080ebdf000834810e08000e30227b880260801f7500acb4801e4ae1e0000c1ac458001208078a1000374800c6e5a3c009a6d0098002408881090000f08008056f8000c4082434d000df8801a0572ec002803fe1c00802c2894004808005150270c4801e080350900a078800c3bafd0003008e67000641ed54800cc0800665075c30807809dfe000503a88c00042d9a594000a080023900e44882e80800985009ca8820c1588c0007e,
  0x5b364005e0bba70014c080e47100093880ea080163d000d9480580e529c001a034ea0001008000b501dd00804e031b0c001a30f5900070040830013403d6480006080045500766c801802d3f40052080241708a31880de0801085073b3c80f2080035503f11880d60801003154f4482720809635007658819801e9b8001c080d18700249080260cc023d00000480520b748000c804cf90001208b684002a0800f170bcea8803a0802e3701884c8042d024800012080319900dcec80200816501001f24801208000ad01dae880600fffb80010080065b06838880b40800eb10133b0800e0ba3f2100000480160806511003c7880fc0e271001a408118fd0013c881e00800e5d02c11882dcb80d7000420809395005fdc805c08096310007b4801608004a900346880680cd558001e088dbc002e97aee000320806253009ecc805e080116f00d74080140804b0b01d4f88054,
  0x8137a1001404800608044090028c8801208006410134648006081d351000378803c08027770046808006082c6810000b4800c080c1c3004c44808c0cc5695000004801c147b3401043c4f4c009429bfd4000c0dc974000e08b929f000068812a08007cd380de480c819444400b2080242900aaa0805a020f940168085d05300003c835028c3c4006408011a50c7e548002081627d001810801c0801b550105d880a427d3700006dad5740004080adf3007d7c80420803ec500ca98803c16c7a000148de908004808000357506e88018081b3ad000328800601a8c4001e0800f0b3d207080a808000492cc960833408003fd0093188024080017b06aa1080120811b81000264802039b44c0004080136d00c0cc802c081816d0014a4812a080031d0074b88180112098006c0800a810066c080440800f5900b518802223d63c00120802203053b5080380800d2d0330a081001999e0018e080201d0e1ee4800c,
  0xc6934003c0292e400128e2dd0001c080152916f75880c0047ce8009005d25803c8082f8a900006881b60a1f54001608001f72a13b0802003ca9000880801391232bc080660802605008eec80060830289000198807428fd00003c05fb8800be783dd4000e0de2900024080279d0009b880300a34f8900000880a81bd3e8000c0632200010080f86f000e408032196c3c0022084ae4b000318801e08001b7445be4803e0801ca50022a0800409a4e39000018805a080881900b7b4801a0802a1d004750805427ec38002202e704005a5a9b1000da16428400cc088bc1500001c812a023970027e081663f00017c8216080205100f148806c101830002a0800061030be480100800d3f002364801e080005318d08080020800373011f5c803a0800199080051101f7e9000808001c908003a100dfd9009a287124000208000b308001335455c1001208031430036d4801c086ffcd00003c8018,
  0x71268027613b2ac0032120cf800400eae2800680802eb70138e8802e0800d0329814c80900812341000b9480e408001b10d221c8002027e80000c066bc8000408001c9009ae0803808018e5001490801208069c50002ec801c080007f0800107225e350050080b5ff0002bc80465efd58002616936c0042080161b00a2b880183247a8005224165c003008a12c003243e500007008001af017ca0811c08003f11b0028820e0cf0e4002c151da4005408063e90003648046080006708001070dc2c100660800191065e148284778a3c011e3632100002080011b021974802825e2940012654bb8000e0802beb00223c8054251b1c002201f710000808000e505d3e0802a0802263004654808808031f7000b1c80900800ae502340c801e08000e9024de0800843567000120801ab102b474800401f2b400b6088818900012880420804e3d018fc4807c080080f4d8a7c8008,
  0x86f8210000c4802a53fd98001c080151f02fe80800203a30c000474346c00180800fb500ed8480600803d9700270c803825ea0c00460e95680114080083f03af20801407bb38004669bbbc005c080026b00b044803c01fabc008a080006708003010656f900f40801b83096d8080d2080abdd0021e480721afe680354d64250000c09c58800800b8358001821633800183fb81800041942b00168080003d0800161151e01005c3192380042080c3ef001e14804803e27c0052368910000e240eec00960315f8001e3b2ea400040806b9500a68c80420800167080051500d68100480c7bf00084080bcb9001788803e943a2400f6080042506ce8080e40abc9ff000008808808067190061988032081cc310012ec801c023e8c02b213bd6801be0e3824001810290400160800b1103f2d080080800463220cc0807608066d100d23c8036,
  0x8000a703def0800228618400163b56800056a4261c002214a8d0006e081c4510005848028080269f000e1c808c080164f00a5ec80b2091f47d00001882960839d5100013480460800d2d0023708038080074f099ac0805a0800cf106bc9c801608045ad011e20800c0b4dc8003608652c002415f804001e6a9308001a08002e3181b2c80ea2160d00004d38eb8007204fb24002a0837ffd0000908006080483d0016bc805c25447c01720804c0d00100881b801f71800f0080823300062882a60800251080027701d77d0022080040f05e87880301358880006024d8c00560672d000061ec40400120800859009140800403c8b8004201e204000c538554000e080af6d000d0080100800259009060803c0807441000ca880503dede800fa0801d2300765c809008004bd00678c80380838d9500006480820815d130003c0836e0404a40042091fd49000020826a,
  0x3bcdfc003609dd1000980805f770175608006098d8c0078080478900d0fc81ce4904480042087910500011c802a08009d900d07080040800097080039706dc3900500b186770000088172080185500237c812c080854f000414813a080931f007ef880be0822f9d001104802c08034bb0010ac801c20abac006608004eb5bfb00801e9d50240056489628000a8d9dbc00180800191040b6c8024080098501a8448018080115928d0f480300801f1b00443480e00fcd0c01da508888007c080b5870054908044081b4870000c8802a815b54003a0800095034bc08008299e3000a09f8eb0005608032ed00c25c8292080017508001cf00eee1007408004fd007b888078081110b0000e8806401c380001808b0a67000030806608009f501a4fc801a08003fd0453d0800402fd4800d2080f42b0006b4802412a50c0030080268300a67480a22f3028003e2b5b840024083fa8b000044828e2aa6a80094,
  0x800989002ff082b80fb840039c082529b0009e880220800059031dc480060808f150001c8800608011153eb89c8006083648b0005a080781f70700084080020b013e1880080801f750013d8800a0815205000384800808001190156ac800c08000b30b460480040801c8d09e33480420800acf55ec90803c08000a304fd58802a69498c00380875d9f00013c802808011d100cdbc80500811f6f0001b4808e084089d000078804a13c18c020253ea70000e0bf1ab9000004800c779dc4007e290a40001ccfb448005001edd80052329de400ea074670033805cc80012408007370036d8806269718c00420804e8b0259f080220802ce1000774800c080035b72aa4c80027cb9d00010080045508004a3003db1002a13ab14005008004cd113b0480e80807e400140807183000f44803091cb3400360800071321758802208017a50026f480200b8de40048024f1401660f61f8004e,
  0x25a6b4003c0800f47342bbc808a30ac7800160dfbe4000c6d77b4005027494c0042681640000a105aa4002c0828ae300047c803a08427df000120802408011c3001878800e08834fd00002c808e07c4a0006008036b902e0e080a404d12801c854a44800283450a8004a080019908003f101a23d00108aa14c004447fe5400100841575000114803208010690b8198806a0800a99099534804a080422300719081c2085b1c01ea080060d008dd8817abf9cc4003c0815bfb002484801e086de4100003080065196b400ba0b1ed0001e20f34c001a080041bd4a6208048080899b0047f0804808005113626c08172080c461002994804e08218ed0006c080bc01cb880096080385300382c800c080238300de64801635b75800300295f800140804ea1000d3080122ed86c00220803eb90019388038080771b000fc880160802011000a2c803c188cf40092,
  0xfa0a0001608002dd02055c801405a5fc007ec7f0f0002208005cb16431c800808006ad1544ec805e080049d0049808014083719300017880242be0d0001c0a6278004808011270019c88080080067f00965880062fa50c007e036c400064080664d001ba880080806661000bc880060801979000d94816e080739301298081f608090730001bc84560800f5b2c97a8804e2b5714002c797e4c0024082112d00080c802803aaac005c080432700077c804e0800397021fe880127e2b9400480782bc003623c8880004080580d0002a080380801279000d90800408012b3007f688014080017f2b5dc0802a08f3a4001e098990001608056330005f4803c0801e250bc7e48012080055108008830037c9003008006ad0526f880180529f8009c092ca000560808d23007264808a080259d00272080ee0800905026b74814a135c9002d808105d900094082d00c4e20000a0800a9f0162b4802c,
  0x8097a5000810800e0800be90265dc80540800083080057701e8ed0034080006d08003b3026335010a083e44300019084e60800fd9000e54803c0998ec006a026a480030080039723cda8800c025620005c08346cd000538802e08011a1006c9c803e0800bdd006e5080a00800355335e5080020800b29050ffc8076080121d1298a0804e0800089080059902fa3d00020803085051e00802ababb4c002e0801633008190800e03c844007608017b9018b288012225ad400420430e0000e16d0fc00820814c75001980802c0874125000128801e59d9ec000a080341b000648804e0800c83001644802a08075910004c8802ac7aa6c000e01c7f8002202a20400327df450008204089c033c080002516632c8020546b3c0184080454102f2ec80089b07a4002401d57c008a0803feb049fa0803a0800047080015b985225037e08059e90075f080ce679c9c0004720c6c001a1000017632d38803427b8b00008,
  0x801a7b085c148066202da00650080637d004e408078080913d0022f0801e080491f0116b4802e08992b100004880320807243000c048010050c1c003e041a9800a0080003b138d6880080801ba7000f28802808b1703000078800e15f9c4002e07eea00012080067900ac8c8024080a55b00138c80143ea0dc003a08021e9000978810291fe24001e0800623009b28803003e8680092078f4c009c081f691000ab4806c0805ca70002d48064685ecc01c20800419015cd880ea08000e900f624805c05202403e20807f31007728812c0800959d5b070801808002ab080032b005ee1002a0801cf3000bac8008b3b864000c33e074006c0800aab006b848006080018d01c040802a081245b001ff480221bac98000808010e70033c880ba08002f901535c80160800949025d28802c0539600024080095f0061588082c960e40036034d88007201c044000e0945680198080d51f001dd88004,
  0x8301fd0008948020080178d006e8c804e0806bef00659880ac08001f3714e4080d2d92bdc004a5fa09800244237400036091307b000044800605ebc80040087b280128068128034c075ae00132046dac00021199f8001008000890261488078100ed800380819a47000278802e080061f3b7cfc80b6080903b001ed080669fda74001c080132700831c803c0a3bcc01e608027c50269b8804a081641700059c802a0804ed100350080106167a0002c01d06800ea0804fbb00e15c801008001b7023c4c808a02688000bc110c3800ea388d2c00241f6ef40096080291100104080180c1270001c0875a5b0001388002080300d003e3c806c081f25b000304807608003372b8bd0808c1abcd8005468609000360800623019e34809a9a5630000c083f77f000048803008017c905c4a880381966480010070a280078080067f002bf88006,
  0x800c31002b2c806e080075100bb28809c039c10012608043cf000634840c087d81f00012c8014084284100015480726ae92000045cb6c800380847b13000058800608009ef00277480160800883c0a650801e08017f5006b3480300800955383a2480c60805a3b009258806e0268e4008e080025700e5b080180802653002a60804218b3ac0020432c14002e0806e150005408054160338000608008690c68c4812c03c53400020800b7b001c7080300802773003df080400842efb000150803e024b84004c08000530a3ee4817a01a028002008004cd00912880e8080feb30051d88014083958d0006b084fc08001af0ef778800208073c90045ec80302caf4400100843967000054800608003f52de80880628f39bc00fa08007c30032d0800e0485d4000aaad720002a0800e4b1eed54805a0897c99000048806201b7040082080179f175dd0800840a7400084080341902741880644167f0007e,
  0xd0374001e021018003c08055ed000ae080080800aa985fff0804c27c7f8000c08005150032a0807a5dcac4001e08303a30000d0808e0c9894015c03c894007e08aa0530000608074080041b0046b881080487b8000c08082f9001e50804086f6700050080981500125080184c0f00014a89d2b4000608001335be56080b202ee24000c2dc39c0072080094f349200803c1a9e98001808003cb08004ff003d99003203416c000a084688b000060849808012d1022b908090028e9000143af4180052081a6bf00075c80380839ee30002e4801e080eb390001b88028086da8000208156a90014ec807e080d2e90004a8803c0800233011c90802802370000060ac7bff00000c80380800463c6bd948052080056500cba080986b93f0004209ef697000014803a428a4800381789e8000608005f30d7a8c801c08009ad0073a480601627740062461380008e,
  0x2e645000064f1554001e086740f00018880a60800f5300423c8032ca37780024082e62d000230800a08105e9000474802c0801885071ac4803081d384000acd80f000060803455005f9480500d3fb4001e8964e800720803c4f000404800a080e749003c9080087b97600012080170904f07c80dc0877aa700018c803c0800125176154800e0c4850045c080f863001058812c90572000720e951c008a0800259764a588018080046900fb7880469cf7bc003601b240000208018a7003d0480040cd3ec0096080149f0142c88024080017514ba40800ca0747800d80caf68006808000f1080031d077f990262020b440024122bbc00068a69f0000676ea44004a599bd000060c5b0c00220fb16001e6080045500713481e838546c002e080282100121880ec0c9ef001b601e55c002a08086090064f08030080021d035290802e,
  0x1c6038003208006531fbbfc80c626aa88003408004eb09bfa08012bf7294002a0820c11000078805c6d95d00006073e3400840b95dc001608af3000300800e4b001d10804e08011d700b334803208013d90e6cf0800c08375e50002a8800408046250063f0801811a9000020083c737000140809a080091d008e2c801e08006fd1aed108006080008b04d79c807205cca00608cfc9d0002808002a1063c0080840810e1f00025880260b8a5c01d80803071000654800804a354004601c1a0005c0817bcf000e38801808000c104fac88024080080f11aa308052080564b0003b4801e080025f3b7b7080066be8e4003e08035ef008138800ca605d0004808006df0548608010039300001e08044ab04fc2c8050128be4001c08003a900bf1c802a0814a01001e78804e6fed6c0162080160f08b00880c6081cec70003fc83fc080003d082bcc817a080044360c6c0801438a8f80054,
  0x802b4f000e20804e245cd40052080035f029be0800c572fb8005408005296e2320800e086bac002819af1c000208046d5047e3080360825129000c4c803608eb469000068801208002dd7c930480040804efb001c448036187ec0000c5c0aa80020080078b0490b8833428000039ec100c2ba2c57a4002255e16800320800f67000f74801203af400060080091d01a600809008042830249e081684298b0001e08009ad002204802e0710b80006d2bf6400420800dcd02d708801206b8d400180805e4501281c80120800f5b0a8570801e0800a85021f8480bc084e3c001601dd3000626e7bbc00483b89f400ac094afad00000c825408ba14002ac43b280444080a577000220800608017f315eaac8010078d74001a0d52000052062a3c00020802acd005a9880601dcc4800d214b0cc004e05e478000a0804bd900c30c8066,
  0x8088ed004c108052a4d9cc00c0080027708003fb01ecb500e402bfd401ce080084100a608816a0211cc041e0801edd0080b8802a03825c00200800ce301763c806ccab5fc000c08003370176d4800c0814b330007f480a0c795cc001a08006ad006dd8801c05ab100032c55f0c000408076b7007dac8030ae6a14002604f298000c0806ac100046080840804e67009d88802a351dac003008166bd000184807e174038006a04d1e400120c2250005009f9d000280803a2b0057c0801a08012b5174304807c0800b1500d2fc800c085dbcf00006c80ec08665d1000064804051acec002608075a7000268801c0d7be000185d4a7000ce05493407980802d43015e6c8040080011b08002c5019bfd00020805b3d001ea08004067218002408061ff006db0800808e1bf500004080222bfa1c000608005fb008a90801a1617bc00280fbdb4000608007611a49608020,
  0x74e39801d408025bd026f4080d408014d52685b880520824629000174805c081d06b0001fc801e0801af3034b80800a32d29400244388ac002c3661dc0024080017b0d717c800c2d4264000c0800bcf005e1c804e145c480034080352d0038708012080337901c2e480260550a0000a080006b0b12c4801e08006530d647080020860fa700021480880801511034a04811a0800167077ad881c40801bef1dbfc081320801f9d00262c8144080399b015cbc835408004ff2b74a4808218fd98000e0807f1300278c8040080062f5e179c805a083a8bf0003788002080721100ca64802208031b1002bb0803608013ff0bb944802008042c500a0ac804c5a9f24009608000710800151055aa1000cc89c28004234167c0050081db25000d1c800c404e1c000a080006b08005bf04c1590014080266f0180b080702f5a7000240a0548005401d340006c08001b119ad4880780795180018080037108f6e8801a9de8ec0012,
  0x8014a1000da8813c308040005012bba00084079ef800be821fdc00e408035e7016a94813a051ce0015a080280300972c803c2238b400140809bdd0042a48094080015d35511c80980800b2300e89480460f1428000e3c1b5c0006985300010c2e0d28003c08009d94e0ab080b4399e8800980801d7d03f458808e0804be3001014801408006490e91f4806001a164003440f70400bc08019a91ab3c48108080474b00d24c80e8046e6c011c05b2a40046447990001e6e64cc001a080dda10002e0801e1f795c000a0800bb7004ad080120800935008de4806c080042d09e6c480de08005c9002868816a0800241024ac4804208003d7040d8080120c78ac5000004803435a6240104084425b00008c800a0801307075dc8810468da30023a080091d014f3c80460775b0003e08033fd03103c802805c67c00020800049040a00800a1f39ec0042,
  0x6f402800720242cc00640a828f900000c83a208000716d71d88030056a78022e08002ef031efc80846b2d34005001ed54000a0821eb900051080380b90c0003c0802a97001918801e08003970800655004c4d001e62f7b0000656c12c000610b9b8006cdde420007e0807e61000364800404364400aa0847b61000418802408005cb0740c0806c9b1238001205f884002a085bca300007080ac08081430067c8801808001c1080026507a449000202b69c004805969c003a3e4720003e08014b70025348076080076d0056b8814c5b85e00028078bd000aa0803865010f948030083fdbb0000dc825608e883b0000308050080041b1e571080be91bb4c004a080023307c00080302cc4a0001601aa6c0002060bb00010080059514ca30800e122af40004b1840c0038a6b1c4001012d02c00cc08080030016a48044082161d000cd480a2,
  0x8de37900001c800c080462500fdfc8052124e6003fe04951c00ea27bbf0002806750000d80800223008fd0804e61f80c004e08000b3080015103676900021e905c0060080275f00eabc801008004e10252e4805408004630fce1c802c0804c55009034802a1906a000640800e2f03175881080802b31000918800c100001708000c1339a5100300802bf30007b080b0059390001008647bf0000f08026080022300b0fc803c0a108400160805e2100a32080bc032c6800340800a9947bbc082ba08090370001e483d0080004f080024104569d004408313ed0005d480280accbc0062075490000c08003d1481828800c0c8060002408006850c6598802808420f7000258801e08009c700ee5c80780a599c002c0cc3cdf00000480040800fd100a86c8036081658900033081347df52800407d3f58000e946f7c000431f2e4000808023ef032f3c80466b893800500b54c80058b874d80020,
  0x8002cf29560880bc3216a0000c6bcf38008a08038470044e48126082af6b0000b88286080ae710018e48048080019108002f506c5350104080185507ca7480fa080007f379830802008219130002b0801202397400586dfe9c0038080033d25b964803a0802d1f055008803213ecd4017408007ed003bd4802e8bad30007a080028102a4b4802e080189d0b7d20801e0813c69000a5c80380802a4f0011fc801c2299d4004408006cd19bacc800a10003f503a3e08068080c1bd0026908076085d709000114808a53ceb004e00800e8f018630808411d078005c080005382c31080760872c4300003c802605e288001802a72800240803d1b04a3e08006555cd4004008002ef0914f480020893e53000050802a08168df00136c807030b61c0018080d65d00801c80241bea24009202c380001e0800fbb017da480340644dc0038413134007c18d2e4003208024fb091810801202579c0288,
  0x800bcf39ac80802408003a90144d880440800943270850802807ec60003c1fae980050332e28002208190bb00255c81469b7ed8002e08005c91b6864804208003d10236b8808609cc5e900001c80300806db700023c800608013df00baa08066032bf4001e0301880072080247d033fac820e05fc58004a045a9402f408008c30076848040080016f093d2c8024032ab4005008016db00c47c80b20805c09000d5080240802b27038238803608466cd000114802c080ab71002714804e08298c3000c088034080269b0e00408024080152b1bb5f880963ae26400ce1705d000f6082773f0006f4808e2aa48800382a132800240957d0003c01bad8000a08017e900377480140816ae30000ac80280811a13001d94807208000ad08000b502092901080803d91000648804e0801b4f005eec807268f23800301b84780006080127130efac802a0805b010084a88002080283d04c28c803a023dc000b4,
  0x80460300044c816202e030009c080026b14a988800a080908b00468c80a8044a3c000c0803f4006e08005cf0069a080040802b4f06cbb8801408052bb0271708028080047f007860801889c1900036089c64001a2753f0004608013d90042fc807e45ee38004a0801ea102a3d4800a4a6ca000060bda5c0024110d3c001808002a101611c801208008ef02c478807e08046df04de5c8018a1e704002418f444006e08eb0800480d8a18002a080518f0028948046020c58001ac9ea34004c0802d1d00f7d4806c08134b7000444800208006cd327cd0804601b66c00180815c650000cc80060802b8d001bd8802c709a30002808021b30028e080b606aaa4001cda3afc0050056b34036a0454c802a808010c900b1688012023ce4005e08613a90000a8802c0800df3051f80805e0800f2902a714802a0851d6700003080560803afd00094c8022,
  0x36c8400140405f400100801e4d0c1ee4805a080002b08000536b1c79004e080069d141b7c807401c2340024148bc4000a0800599128b08801201e1bc007a0800d4f0023f0803408ac60300004880b44b4e000062080403f002044802210d5f800240801c4f0020d0804408021c10469e880f0097c58028623be84058801e30c003608002f51389c0801202a75c0014b31f04005a311740000c080a5e3001e88801c1859d0001e126b04000604fcc8002a088cc0b00003c800e02afc8000a02c01c00140f99ec00100f03fc001e080015b00c120800c0800c41140358800602d09c0074082aa3900097c80960293980028100908000e01c27400489e08cc000437665c00680803acd000454800c024acc0084081ba51000d5480060804adb020df880fa083157d0000e4802a080006108000bf91bea100e0517ba004b6,
  0x80034701b394814401e4e4007040410c001a08083e7002350801808023dd01cba080a60e921400500800049080021d059a75001c01b02400e6080099b00535082e6a8b2a4002aacd9d0002008164a100029080e2061d6400f008003fb073f8c81080801181004b5480440800bb900250c80120805e490050f08064059628001208011c50aa9648024080496900d794803608000c508001010145b1002c033728000c0f75e0004003bca0001a20fc3c004e0804f6300739080480805e0700d04080b40731f80040080052f606018807a080028d08004ff010ff501ba980d30005c080d6870001e880540803a5101cd30805e080a6c1006bf480120800b1100861080306ed87000500805e13016610808408003f5015338802a0800a9700207480580800095b0d984805008007f7109924807808020330196048066950708008e8e6bcc020622dae0021c1b20c8000608bbced0000348040081069f000a74800c,
  0x1e67c802ae0a2cc40030cab394002e0801537001230808006cb90000c03956800760802f1100b4fc802a3ac278007208006790106a4806008024cd02364c8216081495f000228806e080245f0011cc80460e80e0006e080425303a664804605338800fe087b52900009480b26254580066038094007a030c9800100800a9fc638888002080093504783480240478cc006a2311c800a40802b6f024e308010085e08100009080f02034f0008c0842895000068800a1cb1bc000653d4c8008a08011ef011e5c802c080074ba38cc4808a0800397048f5880480825dcf0007d8800c0802eb701da5081c80802c09055460827a08c04c003c081afbf0008c480060801bc51e0708802a0847dc50002ac810ec69a68002051d598001808001af05c678802aa1c5fc002808001f749247480c00809113001a64806c0800a61004efc80680802e85003a64803a052f9800ce,
  0x8029050015308062089598100004c80f02f628401ce083112f0002b0837608006fb8ba7cc80b6136688003402e5f000120800d1f2fc64c80440800a13315ed4801cce1a2c00380800089080013d01abfd002e0254400072d16b8c00c22dc898000a080035f10c77c800c08e1ac005c0800b51012e74806034dc5c00340800049c743f480362c142000920800bf5504a9c801c0e142c005c080122900175c805222c788002608040f900959c801c0e2d34033e080337300b2d8804008001919e5e488182080e9d70025c4802e0803071009c48803608066b9000f6c803803b26c004c0807e2b0024cc80320800bcf118690800c44516800460d8c3c005c085b77d0001e48112080009503eeb08014a39f28005a05c14c0064080187f00771c804a3f0a880076025fbc0030028d64002a08003299154388050125228003a8b9914001a080e73d0016f08064,
  0x2367c003e0808f69000fb0803408003370229c880c25600e400362115e800780802395010078803005e3a800b408002ef08003b3006d6100fa0d63bc0012080220f00e02880780802ff900f918802c0578c000108aa4a0002a16004400c27cc2880024080006b4d350083480803b7b007f3081e408008513df398807e08025d9001f2c802608001250b91a080ae08000e30515d4801608978bb00001880180f34c800500bafc8005e1000053174444800c19f5fc007214e890003e6451f400a21111d000d8080e0b90023608040186120009208c0ec001608000430359d080129ca31400360800e2f001f80801e91fb6c004430dedc000c08005fb23048c800608279a10002c8819008002cf030618805ac4e09c001e01c9c800322f12d400280e01e4003c0437f4001ab06848002e0801a8900236480720800dbd57ea78803c,
  0x80089b045c2c801c080ba65003c0c801e0be4b8006602f63401bc0893d8500006c80724adde0001e6ba234005cbc00d4001c05bb0c000e1997c800120801d4b016d148040222564011c0805b19000c6480e241db58022a01db84008e0be1b8003003cc78001a0e9a04004008327bb000504802c383f8c000cbcd6f400280614dc00123247b00020055c1000420800083080010d1b1c65006c04481c00641f203c001a14208800220801e2b02cf64804a0e79e0006a21dc14009808000d301ca0c803605ff90009608004e100e21c807c79e954018604c080000c080183b13fb78809e8f176c00100ee164006c08000c7080036d0886a5020a08009d9d2fa20825e08000e32ccacc804a1368b00042080d01f006554803c080005308001a33958dd00ae080e13100023880240800a311423f080760801e2f007b9c800c,
  0xa3605c0032080006d08002bd06b141031c4821a80086088e645000034807c0850a400840800d8b046164800808004550051948096080c9370001c0801c0800b9361cf38802c0583f000100800683015f90802c0800bf5029b7880cc0805e9f0175a0805408000890365188186080009d30d85c806a01a50800ec051ac0007c08001bb078e28800238feb4000a026f700018022500000602969400124f21b000420800cc70a5d2c80500f9374019e0801d7b00461084423f720c000c080230b059e5c801804b54c001e112d880018080534b0031c880203c8728005a080df33000adc800c0800a7f15a3b4800608dca000167896b400180814c1100098480aa1a177002200801df5007a10802a080510d001be480620efca800660818bf3000f64800c0bef3e900000480100f3bf400020283700004080015d01a9b8801208003771680e4800c092ed40128,
  0xa9b60c001202238000a20800f0d02915480020833e510004288012a68154006c0808acd006644801e08169a50014008054080285d008578800a080702701f0bc800e080d7cb0008088022080092f0096548002080149f004c6080ee087bb1700015c8014080c86b00082480e20801da50183d8803810003fd0f1058805841ad68000c0502e0010409db88002231e09c000c080c17b0025bc80020804fbb0005d8807e01f6dc00185389f400e4080023907c7a481a208002e3006e4080a4080335f04034880163173ac001e080181d15579080600aec900050080042d049b1080180bce00004208032ed000794805e0398400108080006b08002510fbeb1002c6621580052040fd4002601b8480024084a23f000220804c08000a70220c8806808013d5000bc880100807bc700b148800609c66c00fe1e41b001005f46f000e4081452b0008b8807a02e39c004808001af008c6c8010,
  0x8009490a4b34803c02f7d4000a080944f0018008056093584b000014800408043e102ca6c80cc61007400020801999001e50800c0d4fd8002408441ef0001308006081d7fd000124800a08539410000308012100009d0af89c802408021350009e48018c6df8c001a080101f0097a0819e080049d00473c838a080247d0134f081d8080206915a860801e080db850001a4808a140970003608004ff06276c80c613a8f8000808003d101b06880421e165400fa082cc8d000bd080381a7020001e08001370946c480043325740008080dee300047c8034080144d1d2fec807407efa40022080071f098b68804e0800a8501770c80603a128c0002080391d065c9880ac08020ab08ce8081100834b83000160801801f910000c067688000a1b13a400260804643000598803433e550011c0390380022021f24007809815a700002480c8305c4402aa08007c91c7a008368080048125e6708046,
  0x80003b05927c802a0800449021dc080421e807400482e2b9c0028080025f35037c803e338b60005a0800fd90184f48016080064706d500802608004cf010744800a080062b0029a080246c99d8005403f9f0008a080052900899480f014b5cc033208056d50003c880340800269622f50836803ed20001e08013ed00172c802a0813e77000430806a080dc5100056480080804c0700032c8064080d4270005ac80200351c4002a1182500024080043f1c09d8802a080018d08001eb0d67a5005808021f10042e4801403bd04000a0806d31001f98801408038c9009260807008004194ebc4080800801d21001dc08004510b880008080035b68558880de0804f67002b04800a2d0b2800245e8150004a0806139014d7481d808a759300005482720ae53802ec08002dd0088b0801808002bd2fcfa0802009019bf000020802e45d314001879d70c007402b28c002a086513d000058805a1d2bd4000c,
  0x17cedc001c11fe5c02d841017c00342102f40006080002f08000df0547f900d80800281c269b8809c96357000320dee2c000408bac7700009c8006080263f01d9e8801e08005a703ff8480200800a630a86bc80c408009fd15d3ec802a02d9600198082a0d3000390828a081b87500022480066dfbb0001801d620004655821c006029f5740012597330009e5d5c3c001e081628001c08002c51fb000806e3d0c1c00060ae8e270000088042272d4c002209d4700030189c9000020800e35010d54801c61abbc00500808587007e74806008002cf0700c484f2080173310589082ac08090310028588048b67358007008502bb00028880140806c73000e808082083555b0004d4800c0801ab11fbc0c800e0215180022278334001408053f30003dc8010726eac000602feb000420825c2b0003fc803c08033b9000a8c80120ab1b0003e,
  0x916acc002811fea40116078928009a08002411ae11c80de0396d800f004f87800fe0805d1900583c805e1b081000b6080a65d00023c80040802911000894802c066524008e080047f003708803208039e501adbc816c04d4b400385216fc003a5c3058000c080db43003090800e0803f5f0016348042a08370001808154ab000da080780800e75045890803c08000ad05e4688040080157f0c4008824e080050b03863c82a6132c700016080001f1396bc80060800be93286c8807418fe30000a0de81c004a0829e750004788004283c80007a083468700043c801806025400781980440022090bb800380800f25001ee88034080bd9d008d90801e080099b057c9c80c0542eec001408046790009a4807017a74400246ca8cc01020802e25000e40800c038748000c03abf0001aab55e4007c36c72c001a08137510002f0807e,
  0x8002510a10e0802a4a8664000c08036cd00103480f4080305500cb048176080018508001c903b02101c008008f500762080962e8024021e08178610023188288080280300f988800a080040f8e4f04800c08544b700027c80420b6658000e291f040028080028304b2dc803e3f14b0007611b0ec00061d4348002401c530004a02c15c003609b51000100800d551fd5508014080b587000178801608046c005a08006c5002b98801817731800cc08017a5001f20800208004cf0d91fc802a69105800300359f8008a08008590078748034027ccc0048080096b04ca34833e2cabe00120080508301d0608040080179f25a8208012080025949f824807a0801021007b38807c0515700002080158f003fd4801208095810002188042048b8c00780d3cc4000a0800e17219de0805429c538002c080030108003cb0161e1012a080ff1d0022ec80c8087aa1d000154805208049d30003188062,
  0x802429079650802008006b91119b0802849f3800030064b6000a209f5340006082caa90002d0805c08006ad002258809c080c6cb006fa081d2080220f0efc4c82b808000fb2ad9ec81a603e6800028557d30002608010a300206c8048175a540010080e9ef0001d4802408002954b0d7480620216980012080003b6c34dc8028020454000c0450fc002408020e30c62c4804801d844004a029290001e08000fb080023b11714d00d008003b91bf2ac8048080586d00d26c80aa08038e1004f3080ea08006f100e57c820a02e018013e08005c902a9dc84000807a9f00168c801e08083cb00165080500800bf50018d0800a08007eb0044f48012035958001e0805c2f02e2fc800c04380c003208001913c2840800c4343a800780779c8007e5bef6400040800ffb1e2c64803808000c196df0c801c6dcb840006080161505a48080362d455400060804c8d004488804e0800fd10010ec8026,
  0x124ca00046052e0c0032082b6db00029080580801139002d00808c080024b00be788082042c0c0152080265303b44080a2a3852c006c080ff8b00019c8040034074001e08127bd002dd88024080f937003960805a0dc0440002140ca8004001ad4800547f23c0000e080052f01f174800c041df4002e080082116a2b0804804b42000620cf904001201ef58002e8bf02c001808b194003601bcc0005c13877800a80885631000088801008011d700cac88098080b7ef002198801c0822e8300051080d808003b90201008038356c9006c008025ab002ef0805a080084105b664800c0800cb5027f4c80040801a7b17b224801a08026350160a8800a09b85c0002080031d806b10804c8a3b88004208045490164348018085acd700015c80fe1d70980058082d6a3000ac8803e08021c700b854801608012b53936f0802615cb54003a0801639034ad080c0,
  0x80013d1a6eb880b4080004908003e50345810016080050b4610dc803c08082c7001d3480440801f850037dc80581c71240036080014b01af2880261358e4001c04b24c00066dff98001a53bcf4000c7af894004e9cacc00070021360008a08177dd00111c811a5571a802c4080f87700069081e23eb754006c023884005e080c4870009a8809e06c07c001e0800dd320bb40800605762c0064080067f3e2eb4805a046998006802bcd8003008013270033b8801e03bb3c003002ca5c002408009f50101a480187407bc0052084e9190000f0803008000e5080018d07e751001a0800c9502ca14801208038a70005d8808408b2d0001208054d10018bc80ee080076dc18090803608000710482ac805a08085d5007fb081760801f39000cac831004f65c000c080823f00a464800e3e0e100028080150b0ef22080482a111000306f3750005c0e62a8000c,
  0x2b65c0234080090754078c821eb7027802d42f22f0000e13c79c0052081381f001d1080140801543000d4880480b4f880006080006d0ce09c80460803ebd000d808024080042703088880302f5338003846afd800360801f9101ff6c80647015140008080366b004dbc80160827a730000d88008080010f2ea8d8800c089048b0000b0801208002ef4a73ec8016082255f000180808c080040f018ce8805a0807b77000404800a02d4e0005a6d7e7400b6083329f00008080a0087fe110000c0808603e5cc000c051e8c0048081a9f90000ac808801ebdc002a080020b10fba8806cda8a10015808021b50274a08492080183718c7e4808404dd2c00b4080ce21001574804e8afa300046085a3fb000084804208037f1000c6080660800ddb02ff9480120360f0006608017b900137480c008527cf0000fc801a08000e908001a51046f1001605e95c0032080181d098da080043c5fe80038,
  0x3fdc50004a1abf0c000a080010d042c7880020708a4009c0801795002ecc806408029d50106bc805a080004f08002bd1ade710026080abc50052f480180806ac90003dc800a72e6a00024055128003c7e98a0000eacf52c0030080018d0197e4803c0803d7b002b0c808208002f57a52d880e0b4dbb800402dc34800380a5928054c08011c3000fa0819e0863b6b00020c80060802fdd0006b8801c1699e0000c917d7800360829d7700093c806eb0a640002e0800a490407f4802c08a2f190000a48040080621d0093b4800208001b7008c78804808005cb011bb8801208004c102937480346f6edc00140803091000e14800a0200700024080188f01d4d88066080077329eb5480720800943abf6188008052da80034c2cc4000063a8b94000c08002c5006ec480381569ac000a08021c70020e8801808063c1000978800c581df000c2080024100d4d480d608003970800611006c6100a2,
  0x31bb4000c08005ad0655d48030080151700279c800208951000161a7d5c00069f6168005a08000ef0883ec8008024e7400340800ae70752c4804a4d7868000a12f414003c08082810001bc804a0e8c48002404e53000400809b9500033080ec272d98019034f15801f4080f79100149080765f3ed4002609b3980066168e6c001c03ed3c0108084fcd30001d481c256754000147232480094080094f0027308024080b91d001308800e6b9804001e0802f4d000b308024405f68000a099e27100000c80b69484780004066c0000060800557005244804a0a43e0005a0a86a4002208a4e55000048803e08013ff14100481de0827be300063080c806046003f40d4e6800c242a8dc000a0937e0005464285800021bdd5c001818d13c007c01f4ac001408001af0233bc800a,
  0xce86000403097200012179f0400661fa070003605880c002008001eb01ce94801c02220c00183a09ec001a34b838000408017f50a722080300800ce54a97008008079fd0000a08001f3080024b025435010e07974000480426300030080045d0090308078085373500012080744fd8d804e004f898001608001753d518c801804485c0036083a5cd000150805a080307d005a0c805a6e8998016e080673f009b34803e08e9159000050804608050fb0017348012080077335ee0080020800aab017b4c8012ab531800340800cbb013dd080020800e6b0ad09c803a726348001202ea64000c1b4af4002a061488000616f35c00b6080299b00c170800a0804c730021fc8026026030000c0801145066e18803c01d6000096054bb401860825c810000c8809408bbc630000608098080138701fbd082440800a3d04a26880fe78784c0010,
  0x866b5c0038037bc4001e08005d100a2b88064532770002cc406e8001c15a0e00018080002b0800371199cb1004a020d4c001e08003b32880a080a203131c01b60aaf9003f4080010f06f2e880208c3b18006c08037a9002170801c080085f007a2880861e5b6c002e0800c251e4410804208006493307a48080080092502441c801040e1a4000c08a264002011b9c40016a4395800a83d801800480800a39009d3880182b02d8000c0805cd100384080c6080006508001a30a4dfd002c08208cf0011d48012080098590300880160802ff50458648044b50ff400040801253002eec8044085b5850000f4809c056044005268e368003008088d30002b88084080f8c90000f08008080078b00256080ea08008db10006c81860800d2100e6c0827408003df7735f880625a71a40234080955d00112c8060080bfdd00083c800c082f640018080010f82d90c803608387b5000458800c,
  0x800fb31662fc802a05e5c0001ab94a9c008a10000671a17a8800c08002e3769ee0804808121eb0004308012080028d01a64480de08017e90211f080f60294ec006a06d35005220800d7907b9b480a208000131a4d988002080f1550006ac80ac0801b6b1d411480327b1e6800060e455c000a0fcdc8002a372d7400d8080298702b02c8038282a7c00120e16b000100810a3300021080780800283010f208042100c8c00080765a4001e08060ad023b1080a8080016108004b1023781000c080127d0010488034b3df00000e0802c57009d548006081e4a300009880be089970d0000e480bc08237ef00019480ac08080db0032f4818c397ca402121fda1000d208758e9000064803a0801619004a58801a080f2db000e6c82b00845d6100036c802608006a3091e88804003d4b8006808013f30028d8800a03624c000c0801933001fa4800e0802b330039408018080103f0043f080c0080121f0823708016,
  0x4024b0001a2be5b40048080020b76b43481ce52fbb00204080c49100045880a65eaa6c00720ef1a8008c1edc400066080058f0b615c82340800d1f002ce480ae5c5d30002808077a70047a0804802cf10000c1d14f8005a48d1ac009c08011a500554480060801525063b4080920800685010acc803c080fd6d00247c800403f8c400240801163394a04800e08013f902fa6880280baf78001e0ba77400140800ceb00ffec800a0800dfd0041d080360801f9100423c810808008234d58e480de08083d70040f880a80863fb90000a8826403cc600008daed300030080006d06f13080b2bc4624000c08016451fbb348032483eb000840acf429000008808401e34000b808013ed02ee30801a08003d70157dc801008ad2c004e08000e30580e0801a0848b41000034803608032c9001640801095d360005608000432bf21480124853b00054be8008000a,
  0x14285001080800bc30036e081fe0800337014144808a082385d0002908028080013302e440801204e4440018b8164c00380afb7c00d60812e6b0044d0802c08003f17ad8388034080014b080021d0130b100505009b000302827900052080eab3000294801808152a500252c80600802e250099fc800e0800257d567a0800608005fb79f32480280800b9900155480fc052374000208370c70001a880402b19b8000616194c001e01bfc0001eb7531c00121091a0004808000290e2ad0804e02982c0012080ced70002d0812c08004930b5068806608037df02eb5481ca09323800d608041ab0003e483ce23f3b0009c08037ab0021c8802e08043f900102c8012080030500b95880020857a5700026c80280881a1900003c80080ac6e4000a080016708003cb0118e100c808019ab001c30802808000b53b5500800e081debd000124801c20c4fc001e08000c508000e337e6f10032100003d6a331c80820800593246648800c,
  0x25b45801bc17af8002e02862c0029c0809409000188812c08001af08003730087d1000a08358c000e0803daf00e800800c08746d70000388010080c28f000258802a0800377268e9c808a08008531d952080306b6a000024383058004448aa50003a0800d0f03f78c806e0811d65000320801c09205800b00ac0d8005808004c1004ea88006083ddb100006c80c00be1f4000c12606c0002080014b033f50804c08002e308002f900aed9002c01c90000120b412403b208028d500e3e880060460ec01b8b76ecc012a0801a93071ec8801404198000c6080025700b1bc80301304e4002e1a5968004208bb3c000e642ba8001c083cce3000060804408bf8800ca04c17c002a01fa70003807af80000ad5deb4000e0ca5b000400802e33003870804822614000200832d550002008100080033701080080b602e8ec02b2,
  0x24777c003c080c2a70001448006080af750019f880500806e45013958804c08005f31481d0801a08000bf080057702a29d001c080074f023c7c8078081700b00009c802408211af000aec804aa0c2e800040bfeb000c8080003d080011b08fb01001e370db400487cbde4002e08005cf01f24880260800815003b2c8090081331f00091c801608000b30249c0801a58602400820b5e7800120826e5700048c8048080276b0006cc83d8081f37300053481e008061f1005ed4818003a86c00180800133023034801e08003f51b55c88024080588d00b490800208000290771dc805a1095c8003012fe680006b7be040006080010f0c8000803c08012d102c3a880ac08001d31c6c50800c0803dc903ca08803808001fd569b1880040800f430287a0801a05968c0054d71244004608001df03dd5880141174900024274c78003463fc600050bad340004835c1b0001215170c000c080894d013f0c807e,
  0x800acf02debc807608001250b8f388008087572b0000f8804002e78800421131e400060b2e78002c080422f00061080ca3078fc0026080017b045cd0807e0393c4048408000e35fb374801e080006108007080a83da280002c165d48001008011ef2ac55880780803acd004e18801e07944c000208003e5080085f00561900b208d0753000054803e080003b04e868802a08004a900fe0c8052080011501bc008008040ed000100842700048080007108000df05514100320336bc000a085102b000258806e0802add00080c804002f07c0062080153d1143b8801e40893401c2080021d08002f500bac9000a080013708004550120cd0038080ae4f000ea4801608003fd0082c880320800a6700e63c803c0e6bcc005e11a5a0003008127d3000240800c0836eb30002b88072080dcf90001448018080426101b32481be085c69b00003880480800529a8f3b8846e0807e2b000c048064aaa00c00061405c8003c862c20002a,
  0x8055a90075dc801208009e3119ea080460804bdd000ec4808c08001070d1c2c8052080067f080074f002c59000805cf080018076448007e334ce4000a16be58024e08040a900736480ae01df500024080037132cdc8805e0801d3f00444c801211af7800800800f2500e3088046062dcc004408007ed073dcc8010b708ac00080800f0b0206b48012da2b40001c18ecb8000e35020c00a808006bb02f56c801e553660001e354814002208017f3006de0801408002ab01635880640802e57052050801e0800aed06027c825408000c108001d30708dd000a81a1280054080051101f89081bc06112802c033aaf8011a01a30c0012645d000058027ab0007808018430389a080540800b89016308806e0e9c0c003608002d7009af0800a2acc24001a08010250029a88054da0180009a087b9a9000024801a19121800884efeb800ae71b47c002c,
  0x803a2b000fc48022080022308002f500aa7100620424dc040e08006cd002690822849a20001c20800d0300283c8040d088f400540b25b40018080044f3178bc801e074e08000226824c002e08013450129a8803608000b34a7bf480240d6e0c0012b5dbb000060e3ed4001422aadc00a608001757534b080140803e090058e880346f20a00014080033b31e758801c080094fa74cc080180800a752b1f708014beb90800427bc2bc00180c3d86d00000480f002156c005e080063d10b3d88006080070908ea04814010a3d400c40d8414000c0804a7d01a6648078093666900000c8020a91c54000a0802ecd0152b881ee0805a9500118c8232082991b000078805c08004d500847080342fed28004418f1c0001c0d4aa800b401ad600224da0798000a080ac6100501c806825352c000aad2ce00012ac3974003608000716025508026,
  0x32f6c4005a03c3d8003e08001e7074fcc801e20b57000300800337175cd0805208a918d00003c80080c8f5400240805c2f003734804e080012522d7288084021350022202a0bc003ab528280020080056508005e7002a090034080116f0469508026083a87300017c805208116030044408006afe6540036037cc80092174efc00420993a000581205d000e40800e8731f308806808002f55e0dd880460970a9700000c830c2412fc002607b148004e409214001212d6d800044188600042080002b367a1c805a0800fa30f109880ec08000f123ce10801e08b1e9b00007481e0097e7c00cc0801c99007de4802e080943f0086a0801e081212b000234801a0b1850004657957c0018035184001a080006d0a21c081f80574700022086f7c000c08008e9095a24800e0800fd3248188802808001bb01de68801216745400060268f80032,
  0x3f687c04c80f8874006c0670d4001e08051e3000ff080020c0c64003008001a54848ec8012080028100db6880066a685c00040bc40c002c080d29d001654801e080022d4c7da08048080079d003ad080180c9b20001e0800b231d459c8018408ebc000a036360007a718f3400460800be90112e0801a229f34007c35304c01d60802db3008828808a2b2c4c0028080335f022f8c80600800233009dd480ec06cd9c01322734180030080add100014880340800d8d011ee0803638db1c00bc0801d7b0014ec8016096570005684793401da0c20300018080095f2389008004651d98003008000bf175458800c08000df018480802008011a1008bc080b808183070010b0803608118a30002dc8014085f4430000ac80240298cc00e801bf6c00200803aa901c10c8052d335c0018601b834005a08001b7017880804e08036d1007eb482f4,
  0x60ca2c006210a31800de0863de700002c808a80e0880012080191500100480340802a2507bb9480306e0f6400368db64000a80dab5000060801a3f028f5c801808001392aeba4802a08003f50355e080260d31a4003c08052a5002d7c804e0800bfb018100805e080392500107480240800a6f0220ec80628f535800fc0940c001f808058a90032b0805a080229d001a6c800418cce400422e1bb000ae080051100612c806e0802c2f010a38820a08005ab291f44801c08067df0005f4802a052b48003001be88003e0800137623e64800c080012508001cd011a4d00661f695800dc0800223093fc080180846f0007208037f102aaec801e08061b500e070800c0802d4d00166880361a157c000e03ad50002a10669c00100800af3002cc4805408079d900042c800608014d508cd48802608001eb080063d00d60d000c03c2bc007c0611dc016808004d501248c81f84ca9f4012c,
  0x4cedc003c080002f1177cc8018cbd41c003c0802a01000b0c805e0800ad90279a8803c080187102ca008038019e50004c08003351dbde880b45a2670025808016c32e3560801e03698400a82dec1c0098035ffc001e080016100d1d880360333dc001808012af1d11b48022080028701e0d880320801b4f00ea4480843148240018081a561001084804608005150800727003c610038080bc03001490810808076db00ec6082bc08009eb020d48802c05fc90003a08009e3011cc4805c02f56400240b33fc002a0805da30190788028080136d0405d8802a3eda74006208000950704e0803c0811f63000b1880040ae2a000300da580005c5964e8012a080c1970019448362080134501f21080407f2cf0004e082239f0001a4803e14cd5800281bb4d8000c104010001e080092300252c8026730858005808001c90cfeb880140800b6f0146908096080a76b001a2c807c,
  0x61021c037651eeb00002080546b0124dc8012032938003609419c500001c8004080122b04b4bc805a1d1c000006097e8a900000c8018080025727df1480788af594006e01faa8001041f59800629ad354008408001af145d7480249c14a4003001f0b400520800e270bacc08026080d6bd003cc48016080657d0016f88096080071f00cb34820608013f90c85d0819c080b657005d48800208879c0030086f1ff0000dc801608001a369d1e88042081c73500039c809c15998400ea047f2803ea0805b3d000f3c801208008410672c08050080450500146080060800b1b03ddd4802485ebd4003628a9200006,
]

theorem S0 : RSFrame.seg 52999822000000 52999822998050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100101555410414555504554455554504515555555555555555554555551555555554555514115555455551555555555555415455555555514555455455555555515555515555554555551555555555555555555555554555555515555555555555515555555555555515555555555515555555555555555555555555555555555555555455555554555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555455555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999821991808 0x0 D0 8561 = true := by decide +kernel

theorem F : RSFrame.finOK 52999822000000 52999823000000 52999822998050 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100101555410414555504554455554504515555555555555555554555551555555554555514115555455551555555555555415455555555514555455455555555515555515555554555551555555555555555555555554555555515555555555555515555555555555515555555555515555555555555555555555555555555555555555455555554555455555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555455555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999822 * 1000000 ≤ n → n < 52999823 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999822000000 52999821991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999822 <= b) (hhi : b < 52999823) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999822 52999823 RSData.cov b hb hlo hhi
