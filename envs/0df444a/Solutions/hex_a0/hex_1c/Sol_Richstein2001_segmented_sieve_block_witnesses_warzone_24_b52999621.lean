-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999621
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:40.093605+00:00
-- url     : https://prove2.me/submissions/4d9bf62e-19c8-4547-b414-de494f9e76e5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999621. Every even n in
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
  0x8a0840020d4827c0016080a40f000bd08012034ac4007a0bf488003a0e3664003808027530d2c2c80644c812c005c0b460400160800c312543b8804e08000a713d904800c080008b080025f019b0d004e080020b049cc8800e08082cf012254802e085fad30001e080a40809f3b00059880883b422800960914f3700003c809ebacb2000240800d2b0014f88006080040f5001f480042fa09c000673af2800da080615700ac24840608001c100e7a88392080cc2b00065c802408cc0c000c0801fff1424a48022080063d0140108120080e8e5003e708020080038f21c3b0802825d5200012080187f00153c80020805c470116c88028099f39f000018801e08000d308000ef017c1d0092026db800540854e00004081bb590001f880180800de500172880020800dd54537cc80b402efc4003c0987e0700001c801e100003545f47880123a80c4001c173d2400440614b400520e17801604,
  0x82eec10000c4805e0802e250093c080800224c00028080052f012ed080080803a150445608078081ad230006d0804808004430038e0800408005e7006df8803214e07c001e0d99d8001c1371000014080b43d002318804c0800259399fc0804808004d502f2b0800c080028301f7b880a20811a550001448060080017f0537b4828a080006109a8808034070b78008408000c18a26d08024070e18007a56d304005208002ef0336f081f8080010d09c8408306324594006c08abc4003c03aa34008cd156dc00460800095080018d1782c10014080403f0005c8800434d2b0000e0800cf100509c800a080013d05022080a40a9d9e5000008807802c3380048080c7bd00164880720b9e2f100000480180805e4501a924803008000e3019474800408013f3016bcc80680803af300884c807e22e7d001085b9f40036009c10004ba082dd3300008480200800dab25ce4c806a036588001812b6e80006,
  0x801d7100b330803a314b7400020800841170e8880a808010910070a8800a0fe04c002c08146f50000bc829803c36c00ea0800e1d184b4884f802bb1800ec21d130003c080007fb021d8802a20368c009c0805209000a348004087b1390000e4802a08004a9098f1080141d672800106580380014080089f12cfa08076dc94c4002462f0c40024080a9130001a4807a0801da50355308010080177702007080561e3c940006102db800548f3710000604874c001e080fd97000118805408000fb00e8c080060815a0d00049c800a08011a10094208048151a100026182be4001e0903e1900002880781684d80066658e8c00840ca46c007e065e2800b408740d70000a08076080988700678c873e0806f0d000eb8803803eba800460b0c94001e1277400024080d23b006d68803c080280306e7008018446550000eb0a0bc009c,
  0x800c0b003af880740803d9700d3d0836008039af00c77082d00803afd047a70806a083b26700051c803c080045d20820c800e037e6800e42371c000220c197400061f8330002a10074c004e28a280004e0811fcf00059480500800edb00bccc806a020730006c159a380060098028000c080015b057e408026083b01700005c80523effd00048083f71b0000c0803808aea250000b0807c080ad5d001968803e02f71400d8376fcc0198080042d027b2c86ee08013d9086b20801a08003f5007cac80540857240010080371b01b36c802a08004c11e1ef0802a08007cf00207c800237ed480010080006502ed8880300d4a1800022ff8b40016080188f01336880060566ac003c08007eb13edd4800e2cb1c8001007b918003e083a71d00035c80780576ac00460802fdb09f5108054080014b0de3d88024091e60004a080d6e100285480420ecd38000c,
  0x80031d8dfc0c808c03721c013e0800ed1003c38820a080013708001a5012e6d00ac71af540006080485b025c8081a6080074b0059ec8078085ba3f0000648264081e33b000c4c815c08002ab059dbc80040e1b640036779970000c812fb800309a4c88000c6999c0002a080011500f2ac8002080079d101428800a74757c003c18993c000e081b619000a408006080038f00bef480a03ffa4400860800e4b02769881da0800b99016b44825e03fb980150080078b0032f8800a0801b5500327c801816730400361d9fb8000608029110c5424800e05b88000640801df500a2d880141da490003a08009430141cc80780bab94000e4a49b0000a0800595384aa480ae080e2f300012080240a0278002c080afcf0034008040457380005a7e35dc00020804d950096b880a654ff24002a0862e25000138803c0804f2d0172b0800c25f278001e8effd40012,
  0x39e1b4000e14c3c00042080004f0800161043c05054405bc14004eb73c480012164afc003c0804e3700042c804a024da8000608006fb00485c8018118184003a02d528001408002b30126b0801c080089b00619880b6082e3c100062c801608000f1025140803c08000430800083d7074900380805fe3003938801e0802abb0009448018034dec001c08018d90017ac802a02622000320c6c4400340800335005a54800e084fa1b000158802a02af94000a5a6270002a08004272e08b4800208001fd0116f881f2930254006a0bb9800086081f6eb0000c4805a080018d05c14082880596f0015408011c50016f881c408000df08918080ee0812143000c6c8126a26f1800080387880028647838002a080087102642480120801f97001f80803c776ce8001e08192b3000dec802608003592bfe8080180801d750020b0807604d28c003008009fd01692c801408006f7002ddc8028,
  0x7b79dc001030780c00120be200000c080d9d30061f8800e0801fd301466c801202afb8004c08008bf0cc75080e00ee3d000120faeec005462e8ec005e2b27c8000e075fdc000c0807b19001034802208034d3071c10805063829000100800125080043f039ab10054036eb800389d2068003c0800095112f00800654f9340046037cf802480827d370000b8829e080f0430017048344080028d010a5481a226dc90003268bbbc00060800f4329c960802208008f5004b0c8078082634b00006c801408a4765000074801004fbe4001a0800fe900f4108016080020b0e463c80660779b8000e2f0ad40036080107b2940d08034080092f010a588014081241b000160807c3b64a8005408013f301e300800608003d75bc5cc8032036710003444aa98002c2281f0007ec78544031050dc0c005a0800c9d036c0080305f706000a2,
  0x8cb03500001480180805da90012ec809a431aa8005408023f312cf90871a4d85b40002583fd80012027b3c001e080013301c77880460a026c0020081c83d0010b4807658f20000441737380042080e07b0001848006080059902a328801c0e9010000c080373f003138802a04800c001e0812f130016c880206d23c80040289ba8002a08008dd024324817c0800a9f02425c801c0954a5300000c800e08016db0037a880ba1a9e7c0036081ce650001a880160801f4900132c801e16e060003808000d30edc10800a0800c07054c5480300593f4004ac10d78000c08040b7002810809c20780800941352d00092080110b1c7f24805a022b0800580e428805d00d630802ca0a778400380800529003a0c80340fc504001a026f38003602f36c0066721750000408000e513e01880184afa1800081f92f80072,
  0x828d35000058807e081a5610000d4801c0808ac70046a480ba080022d0074a0801a0344e4003008117710020748256080002b080015116f621017a0b7a1400140801d69001bc48082509940004243014c002c0800eef29ed1480480474140012080be07006bb0801803da00002a2238ec005808003010105fc800803e83c000c08009070390d480f0d9ea9c006c0c637c0288080986f004424801e08da30011201c1f40024479634005cc742b4000c0807f3900298c8010080a5d90008948006080c7bb0006a8801a57aabc00c008054e9001b4c806414898c05660ac5e0002e18ec640018094172700000c80e65593d8001008024850016088098058ec8005208c8d0b0000548056bbe6580012080018d04cae480361ddcc80010080065500c5b8807a080038f004a24800a080004708003a106ecd100e008072a3004ed0816609e304900000c8006137778003e,
  0x3ca08000c95e6b000660820f23000c2480d80802e790035648054086afe100006c8008080153d34411c803a0800089080028d110a49000c0801981070cb080184c95c0004e08060bb004d7c8026080045d0300e8809a09005550000548056094a11f000028803c08002810dc000801223a044006a120eb80030137f28004808040b100169880b0039d78050e0800a1301de44819408077c5000b6c801801a44c0028084a6d10003cc806c5bc41c004a080187d0fc47880400800bcb365a18802008008ad050e8880640800011080004734bc01006208017b9003dfc805edc4b800056034f8400ac6b4b94002008024a10031cc8096b7d1900012d2f2bc002a08014d50066e880820802ce907bce480301de764000c5f97fc001e6fb820025e0805ced0007a480d2080004f05da80808615dcc4001e08000a701dc98805a0805df100172c80520801369001920813e0871e810001748096080269f0247388038,
  0x80226300203885d6083a2e90001ac80de08073df003aa0807650c0ac003c209334004811e5b4001403ad7400307c53dc006a0803ec90086d080060816cbb000b1c803808020b109aa248046080014b13db9880f88c7c5800a2029cd400480bb9340010ce685c001e08046790439388018082187d000198804e0800bb9006a2c80780800e8f2180f4803e080298f007b50806a080027708f184800602ebf0000e06954400160800d0f2f18b880500800f472ec9a880fc5bb130002808008a501bea080247a2a28014a080013703315c801e0ce238000e5281b401860803dc900e2a083a80800a610988908306312a64000a18f21000080564a0002808035a103dd1080846fe598004e048abc004401d7440004080067f01b624804e08002dd0aaa00805a1f49c4002608030df02930080340802653007698800808003594ffe88802408003470086c0807c,
  0x805fc500051480b408002c5138e2c803a557688003608072710033248020048c0402a403f35400da08002330c6b00805a080017f1e81dc8106080008b080061701c5c100a20852840222080013904d8f881da143e74005c08027370a572480460801df900a44080b417aa68006ec13fac004e080122916fbe08030080006d080018d020a8100180838c770000d0801c205b180066080085302118c802408022db04d184800811c7c40006a2f8180024049160003608059f3006d848178033c8401da08004d50567f0802c080021d00f7d880060810c5b0002a480247c8ea4000c0803383004c0c8030084c385000244807008130cf001074802609ac4000480818c650016f080d0ce3b50006808003fb0fca4080286ba1b0001a0262b4001203422800240231500010095f1001c408038d700f098803c090c7030000108006420bd4005e040ab8009c6d3d700014,
  0x416b4003005e2bc003008007c300e09c821a080050928af888284080d6af000580801202515c002a5c59d8002e081f13900011480720800e871e1a88801202900400f201cc40000a61e5c40012080018d79ee88802c036a30015c080042d88d04882dc080249b036640800630721c00040800a9303a824804a04a9d800102002c800320800bcf003af4800a080022326e9808068447cb000280804255001ce0802aba7c8c002a1dc8f8000c1012e000120804f91013014808082f1a40172080155f004c68835608016af10ce6480b8471d2c001e2c46c000ae2f505c00a85ced4c015e08005b3250af8803008000ef02b6b880b408ff4af0000108016080047f00e1b4804e0c08b800149b9f20003663cfc4004e0801529021db8800a08044db00056480262dd26800641000017744930807a080160f01723c80360801e07004d908006,
  0x80064d007a8c80b2081152d00106880c8080015108001cd012689009a4e1fa400aa081034f0013a080400800e8f044be082de0818b6500041c824a1bbf10000e080f40d000404816e0f5c3801860b0efc008e0cb4300018070980002c080113909a4d880ea0804a81003fc48010080392300057c804808082bd0007bc801e029b08003c0803f3b00d2f080141000047abdad88034080013700f8a080023c8434009a07f6f8005608006bb00218c80424c0ec8002208081af00060c805a080009750d30080ae07635c014c71e77400d0080025f0216fc81820807d8f0014f882ee080cc8b001654817208058df0014b8801a57f97c0016137538000638a5dc0032080429d000f0880ea0570d400ba08003470292908034cd74180026080147500137c802802aad40054080babf003eac80fc050bd40018b4b244004845bc94001e02481000de2d31bc005c,
  0x80063d0024348042020b90005808001af050e208006a7e3a4002a080050b0b3c408030379860002008065ff02026080580e46f000383c4c000046b8368c001a020e40003608e91df00004c801c0802dc501232480080806ccb00152c800a02faa8001897d47800120824cb300026480060800119016c68801a0800e590c70648082046620006808028d9063130808822cb0004340800049142508800a080501b00030c85fa08000bf039030800c0801fe70014e8802a274e540008029a94000c080f38f0017ec806a0b75e8001e084c9c000c080a10b002c948020077c8c00280e334c0012065520001a0801d1b0241dc802a0801327025fa880660805ddd0039c4803c126d0c001e2d6458001e0801c2b1d6e84803a0802911009d08804a054df4000a08191b9000240801a380d74008e028a10009c417a380002084722d000104800c,
  0x80dbc7000168800e02a9740028a7cd24000e080c70700031080060804625001f348028080a7fb000ffc809208011150261108018968e60009408168e30001f8800608037df00b79c803c01d3640020026ee4001e080028d0a412880b21035b40024080f0710004a48104059924005805ac2400fc04c56c00f00b238c00362333700018080128f3ed8a0806e04f66c000c08067030020fc801202381800600800071144368802215846c003e0806e03003118804e3ede2c0078080220300235c801e080035f0b44008048058490000a01ea44003009e4b1700000c80260ab4f0001252174c0006051080005464b488000403a7d00062080009508001610386e5000a0802159000bb880a2080098f004f5c86ec035014004008556870000e4803608113b70008d08002d78acc007e05c53000126884ec0006d06e400036,
  0x803ee1002da88048cb983804fea218b4002608009ef0076708012080cdf1005f7480520800a1f2876e8808c0866719000230802808006230079e080020346cc005223cec8004a1831b4002e27ce58006808039e505f338802202106c0008198214001e08cc0800540778c000420a0e74001208acc85000038806613246400187ced24000a08022bd007ba8801e843fe40054a5795c000e080c4b7000c3880280801d3900e478802a50d324002408000a308001f303aee5008c0800425a1a3ec8096131a2800900800f4f014cc8805402fbd0005205b3ec00020807cd50166d8800a08002695273f48014040b7c0006080d559000ce0800c08008bd003f98805a0969ebf000014813808007f7004a8480b408010bb0cda2c81d87a6ed4001207c638000808000c7051dd88004084e01f0000308018082a8b700006080920801231037ffc80cc03f9a404c6,
  0x6ac76800b40817d0d00017080ac139728003e0804609000434802a0807e05000958800408040bd000420801e1d56ec0056321f880022080389900ad04812802f2cc0076081317b0002b8839608004190800577004d1d000c781b5403a4080188f000bbc806020761400222b4958000608006c5045f24806e08007510118008028080074510f950800c08000f1043ea8803008001cd02a3788078080002f0c22688032aa9a74004e08292e1000308803c08028210265f0809c08081b300a538804008006fd0269b880020802e3302b4e48028085fc150000b4802c694c3c000608193450000a080b2080137b006ad4802a261858001809475800080808ee70018f8800c081de8d0002b0803a0804897003d8c80140bbf3400e20804a03000e7080e0080008b7e7bd0803a0d992c019e04b1800032135f8c0030080074f0132ec802a47e14800120808d29003074803002803c0054084e91d0000ac812a,
  0x80017b0893c4806006a5fc006e0825bfb0001d880402029680174080001f08001f32852d1003e080018d080099b009c75000a2b8c00001a0c9cdc0060080138b041404805808013af03beec80b001e92c005a35ef1800de0283ac0124021654009e14223800e4080312d052f40807c01b6a803542591a000ec28101800281e27d8003603072c002405d174003030f33c004811ed4c0002057cd0004808112270005c0804e93d04c007e080240502f3088034080019108002570684c10008080a649002d1081da04a4f400280800b8d0028bc807408077ad0007fc8064136d1c00a4080646700796480ee080279501768881860800a7b01011c80084d43a40088080015b01620c80d8087fd3900003c81bc1a5b0c00360800e09002958824e087d6e700004c8048071cb400340dc4640026080a4210001b8805e70097400a43ab1ac001e,
  0xfafd000108f09d00054100013305209880560803dc10180c4807c08004ff5fe5b4801e080bf930004f880501bc988004c02fa3002340819421000a0880180802665001188806802d718000c0df9f000245902b800180825bcd000268830c08350870005e0843e0801a7b0021ac803002165c003408003d100738c80320800551005ac880040800af3009b1080300800059080036d029a3100840800a4904a508802c8035f0007e0c908c000a0800d690870608006080042d0265d4805001b88c00400a69440032081cfa300061080640800c6d765468802408001850a8fc080f8029830002e080017503fa2c800e080065b003ec8800a080032b00a344803c080322900063c80060838f510000c08032080082913e49c80460800cb90558f0800e080091d8909ec80ac08028c107191c801e08000e303336080c808019cf000d70834808000df08bd80800a08000c102f5bc800c0a7b35900000c80060800b5d00253880480800025080007f377d790012,
  0x1bcf000120701ac0030080f74f004c8c800601fec00026080599900077c804608f4873000048801a786f74002e0800053173b98801e4dc7fc005003542c001c0a0ecc700000c80080800bc329efdc8118080007f08000fb29b13500f208029050031a083d6080316d008b44810a02e5e0007c0800517479d78804e0806fd300c18c806208003e512c1b8801c08005ab789ff08014b8d63800460a2e04700000c811a14e30800c89a3508001e0801ead0018c4802a080179f079c1880240800191198b8080be08074b70067ec801814021400380802acd0075ac809c0809007005a4c80b2081eeef0001f880260e29dc0084063cd40066020b1800c4080010d01c7a080da080207d131fbc8004038d5402f4a6628401f408012c1001ebc80ae296ee8000a0534cc001e020e3800080800f07605d38801c250860009048a68000786ac9b0001e23a5c40002,
  0x80017f00c300802a0800acf0044c4810a0800fd30076d8809a080138b000c9c805c081c0910001dc801c0800097080025101f8fd000201f39000581326c00008080c839000230805207c2e4003202cfc80076540b64003e080082100dc4080c401bdf8000c08002930758a0805008000ef08002a502030105da08079b100a4ac800c0803cdd01ae8c80660806c97002e988038207ae8002808027ef004b4880ba084aa5f000144800e08027770008a8807e0808c9f0007cc81900800419006abc8078192a5c0092080010708001af03c209001c093d59d0000308018bb06800032080037320d4b4800c1762e4005a08017f300d030802831e600004e0800755007e9c8014070fb4001c0800e0901ce6c80860803dab003d8880f445d9b0019408161a1000188805808000ad026d1880c00800e6b00184880c82f47b802e20802063077984801e70235800180ff1d8012cd5aea0026a080016101da34800a0802e37000af880b4,
  0x8029e3000ef88034106d10001208112eb0003e4806609cf600018021ab0005408b9e490000188006037ddc0006080b2690022508050096f700022080172302049c81c4036d940078080035f005e4c80540813edd0001b4806007e82400400f179400240800359702f9c8002080b8eb0020e080ca6a710c024e08827c900007080e408176b300056881ea08003e50acf2c80380801ef7006e54800c0800c5f07c90c80046a8a2c003208013670048a0802e080485b0007bc810201efc00066080312d0184d480aa080068301e46080960806c73017444801c77922c0048081167700290480260806371000560809c0800e0903e01880226a5bf4006002d204003826834c007c054a2c0248080f04f002ccc805e080006b02c9d0803e080056500d394854c0806e8100b4dc80040800a638f5c74803604843800b40800445023b80801e0b55b4004a2c7530002e0801583028b24802a,
  0x5890d000540801127001678801227109c001c100e3c001808000e31858a4801e08130270002a080060cf1d40012080014b5e1010800612075c009c08007db1b9dec81a60808a0b0003e0804e080014b015b4480de0802b3f059e88812408006532b5cc0807e08005b3628824812e080064700258881ba0ad2ec008c035b3c00580aea8c001e044df000d8080b46700144080f60c8124000e080de9d001558801e39ae44002a0800611006928801c080076d038910800e0870ac01140800f070a51fc80e203d96802901663b800360dbf94002e95628000260804fcf004ea4802a080019100e7e080540f12f8001c080adcb001500806c1891380462038e5c00060815b57001ea8800c153240000208000c70138a4804208012bf002db88082027ad4002c458a5c004e080060d002bc08012081736b0000ac800a08023c90083e880141772200054,
  0x2baf001502fcf900010022950056a08015b5000dd4806287b5880090080184306387880c4080f1550001b0804a0804919000fa4801c832764003e080468000c587d10003a080183b0391a4803c06fec400080cbbc400180e9a8c00060800737004d08801c08001f71ba6808036080159100a38c804e0f3f4800200dad0800161bcda4000e0807f4b000470802e41688c017c0ca40c009604e35000c408007e115b6e8805c0800c7302a29080120800f7f00a76c805e0811ae5000450800e08261fd00007480463d9a880068080ddf50009f880124111e400360822979000188859a080010d075f4c8066027218005edd8f2c00360800a491c956080540801d9907f248802404bb10002a10c14c0090acc8cc00c81bb8640148080fabd000e948002080ea7d0004288054080015d1bee108100080388f0034b0803008111830008d08080,
  0x80a5530011f4801a107008004c08059b1000f308056c337dc003608005d1008d98805e093ce4000c0803e57000ce480c60801529015fa880600937f8042008001cf008a48c0320cfe2c005a0800fbb2d0320800a456474003e081001500155080300d3e50001c080011901a178805c19d840003608860401e4080e46d00015c8066080003d4815c080a40801afb002398808808000a702857880140bf2c000ae0801a69000934801807190c002a080040f0064a0803008002510399808034081ccb10001688036057cb400440849d9300013c807e080067f00c6588048080032904b898800a0b9ba400660a054800621edffc001802fd2c000a080307d0010b0800804db600006023a1c00360800d8b07ee0880ee72ebec004408019cf01d23c801608002ab010ab8803c0b05e0001408019990b26d8801c4032c0006608000ad08000c70e3db50102134f1001d0,
  0x8004cd0059ec803a080011b080013711aff1000208000950800337029465002a082f55500077880580810001000708802a035e8c003c080028d00bf4c80300800313004c2c80120a3428003208322570003ec80340800047080007f0e0de50050247e94000408011690021cc80060f8a48000e0801bc512c86c804e080d11700284080a0080008b022e00804422fdf800341034d000600790b00014080013d080026b01bec9000a51981c00c0080236b0a3674806806c5bc01980802ed30a1d9485802c3ea4002a080292302bec0803c0822b9700010880120e7414008607e578005e11f9c4000e375340004250cb6c002e08008bd0026a080120806ee300024c800208146b90000f88028080005902a1f880440603e001180a8b70018828fee000d03ef400001e08bdc4000c9c7314001805fa24001a080162501005880ee037ca4001a08003371f7e8880360f00440028,
  0x800ec300467883903e534800760880a4002a536dd8004218e52c000608007450085088024080293f021390803e08006d9254e04800c280a74000a03f0a8003808001850d04a880460800083080019102880d00020813cc90021c8802a08005f30d4b1c80100821c0100021c805c08004690063bc80105d2c6400060a083000180800b15001b6080560800dcd11ac7c805e17f9e802d60803e4100219c8132046668014408000b308000c12b122104043091a8000c0804135000e8080180598900016abc00c00260ad57d3000008807e1c2d5400400806d93000264801804bb4c00320828487000658801008007c92edd48802006060800544f42400024588338006608007cdb4aa74801e0800f67029e70801604a814007e16087800b4080130d001c20858408010c1023c988058080083f06db78833c08000e30556b0801a03545c004c110f1c002a080074b0b7f308026,
  0x820dbb000f34804c08c1db900009c8018caf2e4009804eebc0012080238f003d00800672449c001207a870000c3d76a800100806fa300106880140800f0b00a19080042340a800c6080065b033aec80320824995000fe880843f87d000220425ac0024024bc400803894dc00760864ee900007883fc08001150c21008104080004908000672884a9019002aeb802e201f61400a20806e7b0004b0805408173d5001f088014080006102f00080120d3d3c0012541988002a08015b5002af4805a4ee6b0002408083b90001e880400800d87677dd8804208000b507fe8480480800da3197544807808002f500657c80202aa73c0006080097106e3f880060812d6f0000f4802409acd6b0000148054080049d006574815403c0fc0158074d0401ec73c0940012878798008e08008831f3b3c803008042430047c480fe08005d51b29b0804ccf2e680006080023b0442748092,
  0x801c7301436080a0087052f000060800e0808f59000acc80600802be701234482100b5c3c00d8021a7c002ed7b3980006077c7c003c0802a8b00864c800ccf1ac4009e081eab10006408040080307104c5c0802c036908000476e5a000060832a670003cc804206ce7000cc08003df0a1508802c05ca2001860836ac30000c484442025440046c972c000120219b4006e0f5cc0000a08019c7096864803808045490009ac807055cd64009e0803e1100b7a0817e26c514005c6dc28c00340800fad44472c8024080b45b00666c800231f8e8001c080016108002410d36810054a65858003808041cb000c588022082a45100045c801e03cd3800380505280036069d940076328e6000066bf784004208003a10075f08074080074f60d0d8806c080134f000c508124080103f11c808818608002817dfb2c8270080033501412481a001facc0120,
  0x801fa50009088018080234500065880121ab42c008e034cf8002a0e9184013ad92cd000820815ef900143481a6058340000c5ce628001c08045af0011d080020801ee30012148010081469900162c803e08006c51fd1508054a898d800122535ec003a082481d0000f080a80802bfd0045c0808408010af0034f8800208019510c4264805a3e2280003002eae000660800cbb1fa74481321369700234080025f02259881c80800c730172e8803c08003b9009680800a0800c5f01a934808408028df069e4c803c08001b70a39bc802a091637500001880120816c910021fc8012080545f032490805404213800c808227d500006881d40808ce300aeb0817e08005d516023c804208000650d5150803e08017b30437ec8040080086901044c801802633400660810f5b0017e880140803edb039c10802808001cd372a80802a08061790005948096100003b09ea00809c4093f8012e786824021a08015b500637880ec,
  0x46c58002a3e6f9c003008011f519b0048030037cfc0024080035905312c803c91f06c000608000591600a8803408000c50800329030241000203c2a400d0080d9810005f48008080020901061c8118038acc01220800e75001ec8836a0800f2530282c806e36cb9800b20801e7103c714803c01a154000808004b13fd2ac804eb87560003608094a50110b48024073a9c00161743000032080059f00d69c8004091c14004a0bde00003c0807b1d00191880280801c450030a880200861c2d0000c8803408056b1000810802423f3b80084080005303354080e4080e29d00022882a008009070036d885ac01caa0000c082d3230000a8804208000df080038f033a2d000201f4c0000c0b13b6d000008800678a30c001e080008b08001df0f2c61002a086461f0000a480420800f4f138da880180801369005d288030081d8550002a8801c2103c000ce5367d4006a080006508001fd04eb11003c0803e2300f0788008,
  0x3a58c00046081d74100009c80083b5afc00420800be100d420802247aabc0032080036d006f88807008020330109f8800e080194900316c80243c2b9c00a0052b6c00260fca28007e355c940034059c7c003e20c918019c5af09002fc090b68023249848c01d608000e3470798801e60b33c00180801d7b000dc480100be6a400bc06b63c00160801a35002418801808018eb013b48805a027aa400620a2a7000520802e79001c8c801208136790000d8809c080505300057080140800a49001e8880240800f6b008bc0800445802800a4080169f06cef08028080028322d460849e080c4b700018c800804b6440006080172302aae8800a0e9364009008056ad00051c80024341b0005a0800269080036d0072ad011208071e1007d8880d8080e25b001db880f60800be101629c800805ecac00d2043dd80016080001f08002410794dd010805a6fc0092,
  0x804d8d000e60800408088030013f8809008001d308005ab00db19005401c9b0009608820d30000248020030394005e08001a30a78988042080f1a50018b480c62e816801c808001074291c881a412c9c0034e08077ef00081c800602ec98000208000bf063a54800cc3424c002e080004708000fb033ae100140800083029018802a124f5400120282800018080737f005950804e02e26400342a5b2c005027cc440022089b9b9000018801a4085a4001e06c2a800240813f07000d70810295800400b40802e070125ec81960803841004bd880620331b4004e08012c112ac78800a08000bf0511bc805008017ff00a8ac819c0800dd30109a4831402ee8c012a08009770164d08048081fb310003c0804403d2f8001608075e500a08c802a997968002681e05c008a043bb8007209cf5c002a71faa0009a0804bd900aee480201701c4001c080189b0063b4801a,
  0x22e3ec000c0801345024f44801e077ae800100800257024b58800c05d18001380b29b000120a8b8b700000c80b40b1f540006080795d01651880240800265110e50808008010a5085f30860c058ef8026a080199700181c80520803b1b0634208018056cd00018082de110000c08024080008b08000df36c0d9001e1997dc003c06687c001a0ed850000c0802d43006028802e0e5c1400180804f67000864800208028d901071880060824575000334804808003f100847c80760800e4b45e8e0804e080a88f00b49c8048b6df3c000208007eb0f1f10802e4ef7bc005c04a114010208005c9296f788070080048b0defa88078290dd801da0c53c4004e1572a800380800119014788844807bd9802a2d3d87c002405409400060800281066ee0801e85c92400180800935c41e6c8022390570000c08018e50323e8802a77edac006e0800b290150c880e4,
  0x80011b0bf22081766fb7140352053e500014080013d2b4f48801e051d1c000a04900800140529d000940800b510024a8805a0809b2f0020648002453dd0007c080d1ff0009a880380802a2f00503882880800e09004898810e04571c00700803a79005724805638eeb00004113d78006c08027170bb4d080d4068e7800a8d7d488002e072384003e0800a81047680801608030850044c4804208011590e6c108036061a04003c088a14f00002480c6020b20008c0351880118481458000c330c00002406f768000277d74c001e4542c8003408003f583bfb080f208000b305ce4c820808113db0002ac801e0800829022b6080621682d4022c080002f0b2d9483020800ffb1020408010080969d010da080389b8070000c033488000a15b12400300800a6f035b7480322caec0001c080160f0b25d88054080060711c5e080aa,
  0x800a49089c20818c0800a931dd728820e05a3b4042c04494c002602b1d80070180918006608002c5051bf4805481347400900e8df400602cc67c001e080397901bc7880602e8c4800140a376d1000010809c091258001208027af002644806a08003fb56e200801e0b5d340008080a0990005ec804c0801aad027474803e08033a10006e080188c99900096064edc013e081ee1b001628808a16a4a400b208003a901e6f0801e03d29c032008092030018448016583608000e0804285002fa48012dc7ca80028080026b08003e50194e900984ccf78003c0802dc700437080e205fd8400480699e4004e080337f08d180831403ada800b4099a01700001080047811b80078d68a38003c0259800030080017f320820805c021bc800522c196c007246e120008608152030019fc8024a6c88c0004205a7c0012,
  0x51f0200004136a5800f6d103ac009008000ef028b848048080023301c734806005f85c01ce080738d00156081280811fc900061080cc08039ef010fe8801e1ba5ec0028409bcc00b40813b89001fbc8134022c7c00760800bcb004cb0800c080062b05d4088008b37b180064080024135a3c080720fb3dc009608081b3000b108020652490005a08001af110f9c802286ff58000c0259e00012080122b01a454801a04bef800060800f07003f5c83d60805585001530847c080060d0078288034081bfd300009080080800359004f60801608289cf0000e4800c0808c0b001044800e0816307002200801608003e501acac807a0801d9502cd2080760851a5700030c808408001a308002f901956d008a080089f0019c8809ea0b92c004603de30000c0800cf779ccc8805c0855c7300004080160800e870096848044080021d00b3e4801608002953bee60800e06892400220804645044a008008080276b031b508048,
  0x811ed90007e8802a01be3c006a080044f07a85080d40802e250006c8819c172e30025808016e1001320801e54e07c0036080223900f9a8802c11c4e000166f482400740e7cac001e0802e3901e91080126e591c001608046b1001e00801e4c917c000e2577380078080040f01bcb8800602c9840154080033d0cbafc800208000df0800277078201004802b2d000c408000ef14e128803c0809e5300285080a2080032b416754818833d1d4007608000b301d61080da1795940462bf5418000c089745300002080ba08c7cb7000014802acab9280052080015d00f714803c07497c001e0800edb01bd80802608007b505c1f4803a08000352709c08044298e580004189e100084907638000808041ab00123880280806f850002e8802a043df4009208016eb003bb0819807f1e0009008008a53a5800801208058970002e480580801843000f2480ba1f80a8002c,
  0x81246d0013408034080091d007f38802cc74b00002208f1a6b0000248014081c3af0018bc801c080033b099624800e0802ec301eac08004080b31d0022c880020c1bc400ac082aa570008f4801a081bd990003c8807c137af0002402b578007e081979b0008c4803c091bfc00500b597c000a1c6a400006080166d002ea4802a08006cd2cd7e080e608baf1f00005c824409c599500000c80022f6158004c0802a9700fa50806808013d50828e083c608002571ab60c8342080014b00df10800626d52c00840800f0b00af9480280800f4f00a9a48060080003b074fdc801408e58c004608006b900a878800c08014b1015ea0800e05d7c400280804483000e1c8012080008b6e991080240800b6f002fb8802a08de64000202bff0001c08011470016f880440800cb5101dd0805208012bf2486dc80c008019ab000c9c802a08001cf0095e8800673125c01b60a98c002f40809f770006a8807e0221640002,
  0x4e36a8000c01fec000020820d0100102480300301dc000a34a6b8004208bebfb000024802008116db0027ec802a0800abd11cf3080300412d0002a039cac005a34ad6806720800dcd002a14826a22781000cc0817a53000908807c0f4e000048080098f009e70800c081aeab0002888006080376102651480660801ba701d8808012098c985000024800c10c9bc007808c52b700003c800834729c001e78cbf8000a085194d0002ac8036060d680012db0dbc0014080b50d000ba4801608012af211410802a0803ec5025d7c80781b60cc00060800aa93cfb40801e0805bf301a2d48030ce772c006608000ad08003f1024f1900480334080026080109307b37c80d654a23000082560400010ab20a0002a77e32c00120802ee7001b7880420c1fbc00261443b8002a0800b6f055f24800a08008e9030c30860e696dac00100b7ffc007a,
  0x8003cb0f2400807e126894012208008c31250c08012080746b000c748024080122901e674801c03feac00f2029ee804ba29925c00360806d99006a98800e04228c007806f8440064080503f0043ec802a080cabb0018f0801e0883b6f000024803808001a300a9c4801e20000058ecf8880a20800313024e2480281f833c0012354b7000a408055a90062d880b804ced800fe08060cd00a0ac8070081980b000a2c800e02cae0004203b1bc000608021dd0038908028080151700690080800803e8100b000807c709728008c1eb2d0022686451c04da08016f9000bd0806c08006d94e922880b0081a07b0001588016081250500038480120805189001368805437134000446c81f800120801e710094cc801608009fd331b4880080802987001738802e02ada400ce21aca00030035d8000ba080033b10e65c806a0800d8703667880864198c4000a0a24c80060,
  0x9cd14001e0800f4f0016e0807e09003c0006172848002c02ae00000a02ecbc0074080ff5b003dcc8028080090560a89c81a608004bd52ae7886e8080b32700016880140801efd000eb080125dde0400480803775000bcc801209f105f000008802e080803f004464809c1921d401040857587000064804e08319090000e08042048e14000408000a704e51c800e0803c4f0008f8800a080006b08000df0356f5001e042258000c08072e3002af0803006951000260800f4d294154800450f664004410fae4003417cf040042044778002002805805440800161017ca0826a01ae74000276a81800166ee28400029954b800580efef800320a2fac001208038410631a080ac286c38005c0800a93042cd08006471d3c008a080114702eb50800a65e254000c080003d616f5c808c08057050341d480480802f09073eac804c0801a69005a248042,
  0x840e0b00008c80180a40fc00305816e4003a080f0350001e08018081fa47001110805a05cfdc000608001a501fd108012033eac0050035ecc00601202e400120800905004408802e10a034007a2d5398006c080026b0548e0801801b470002a08013af08e9b4800a0806a750006d8808a0200dc001e2c5e78000c08000a708000f11228e10056080024b0090c480700800df3008ed480620801337011b708028027600002c081f3eb0008d8801808005e700f4188010aa1588001e080018d00a8b484980850a8f00003c81200802905001f7482840e8034004e080017501515881ae2e5dec00180d902c00080806cfd0028e4800a08013bb09f19880020800a9f28c4d48060773abc0004507984001a08009eb00d5e880040401d0002603a15400425f2780005a12af7c006409b451900000c803208166e10023e0800c080a105009ad88052080224f017b148024,
  0x80643901c45880f2080194900833c805811e89c00121fae800024080112d000d0880303bfaa80066080aac90082ec80120801343011ce8801410e740004c08001af058488803c08078ad000450807a4acb9400ac080249b0064d483180801357015b7c80e0082775b00040c825024d2540102994b30000e4861e4003c4bdbdc000a1cda48002a08480f10002348038089fe1d000064807207df8000e273aba4001e0800abd06a680800296b9bc00c60802b3f0061308018088e400054128f48000408021f5000b10800808008f5043d00800c02af38007e0801f67017bb4804c06c0b4002608006bb0046a8801e08046e5000c1480100bbdc4000e02da900030080016f03b15080342ba80801140ab960010e083a90100054c8104080102502068c801e19d3c0064c0800a8158072880260800527004d8c800c08003710097f480a2023900004e,
  0x808f4b000660802c080aa59000c98803c08079d9015710813c3ebff80048a96668005c080050902147082b0114270021e3f7dec01ec0800c0b077e1c80460800d2112669080185a80a000500801f97001e40802e23ebcc00740807b350002bc832e0800761003ae0800e080011b01300c800a1154d0000c2e0608003008008411d84e8803c0e9880001a080232906662c80060800f950440c0805836c570005ac8a954003658f710000c08000950efc28809e0800ef9008f6c80340801e8900438c800e100020b00c778800a02d444001a0973f0001208c8a6d00001c80706847ec003008480a100006c806c7bc4ec000e08059d10094a8809608056ff006cf4816608018a700630082a808d8f0007e02b27c011a0800419b6e18082e22cd0d4001edab58000180805d9500be90802a080011b0f95b4801c0802275001f8c804208000a708001e70474c1007e02a09c0006,
  0x4d99e8011c172ab000060809a4b0005e4806a100003d041af0801e08013eb2790fc8014081daf7000104804808048f70489dc80be080010f08003b90503a1025a0800d3f15866c800a06181800061c6fec00500800dd51ad5ec805421989c02264847280026080263b0f1b8c808262deb8000c080034706b8b080ba0846e8f00012c807808003e5029b4480f0080128f07326c80500a1d3cd00001480e4080059900625480ac2494ec009608004550268e08044283d08002aa7d2e400360bb2280006b28824001ea4dc10008e080025f016b548132183a5000aa08004bd00c73c82824587380214080c2210014d080800803d7b00041080221dca84009208ddd2f000028801608031f7004644808a315b2800540800599d7ef808030081a43d000ba0804208006d952944c80ae7bf9c0001a1a834c0018a546c400e40812c010001f4801814d02c001e24ba880004,
  0x8001cd114e5880020800bcb001e8c804e0819499000148804608004e1427cbc807e5313f0001208004c701d8d480f208c45bb0000588172115a040452080033da27e20804819f1500048080007f0927408058069db0007e042aec003e0800de7020d288054082e6e50000b0801c22f338003e08012d100241c801027135c0014296abc002a080035f850b2080d80220d0000408d9d800305c5698002a926c34012008001c908004fd013f7500e008007db0061cc8004582c540048080089f003534817c0a5ab40304741a74001a0800065057608801e080396b002114800a0800577033bb8801e08006df17d0e480180800905132774802608023270830e0805e36440401400800977001f9c805a62bcd0030c44007801a208006fb0033848012a92450005c53ca0800120801f9100c36480040800647006eac80440f113c000a581370001201bef40072,
  0x296cc008a08004a939d2808016080112d212d9c8080ac9004002208001bb08004690092d1001808019ed002a60800e0800e715f2b7480b4093deed00001c802808001eb00a164801208045f50006188002088ae4700005c801e0376e800600801a890a6a48807008590d700007880180806139015c7880440b5690005214394c001e1856d000d8499bc006903d9aa001a608006df854824800610508800100800239007818800e080006746767480360817b7f0009e0800c08a5e1b000058801c08066c5001a70807a38102c0004040adc00060801cc91336f880860800265005e3c8066080011b65fbd08070430650007408012fd000e98807805f2280004080058f0037b08020b344900042083bee10000648028dcc29c00660737100044080461301af68816808006fda735288174080e4a900067080240802753041878802e07f4340068213314002e0800cfb00d74080180805f330088b0803c,
  0x39a200006080085d004e0c80080831d400f60457880018167338002a080bfa10003d4800a08000b308005770279c1002c080023b006508807c08084130051f0804208001d3256bfc803c08003ad009cfc801e0840d8700046880240806917001d108030083e513000090810a08908c00120802da100146880ac080004908003371f3201005a01ea740008080244d02bc9484740800a7b09f29c80e421efe4000a08035710006188012080045513b09c807a0809ded00032081d40ed2f8004c05ef20003c08017e106598880ae080ba5f000324803208d1c2d000038805209054c01b802ee6400a80c02a2500000480221e63c0001e6a9f2c001208000470367e0800c4ceeb8002a08052ab01731c8050080906d00031c832408054e9031c0c802e79ed5000120a21cf900000c802a08031610948d8815001f9c8001205ce14003808009e30c03bc801808006cd0b40a483160800e8f0256c8800c080585d002df0803e,
  0x426bc003a0802417000eb880780809301000228801e0819c1f0008dc802a080348b002418803008ce28500004880181782a8002a7b0d740078080085122d0c480261ecda80034080017b018b4081b61c76dc0206080443f00386883880f5658015c0c3300008cab681800120fbc84004e6741b800400b8c08003816db8800460ddf64003832a824006a06b8c80014080a3e7000640808e081d65d0000cc801a090310002878cea000b03efd400018080173302093080280801723000cc080022800005ac9514801608008e10adfd080aa084a3c00103555cc0048088477300003c80960800c61209d608008178c10001008008f9212c10800e0ad53c00ca08868000de28dae4047c080017b019d8480705df03c00c0086405b000264801a0a8bd800e803dc6800140b0440006a9f48840006,
  0x55f98008c08019a90041c081b408165b50000d8823059bc4800be0806779001cec836808002c507600c823e080007f0de2708012080008b01a0648002c3c0e8001c1a34900020155930005e11d2c4000208000e5018dd0c00c0801b2f000ad880120802e19002fbc800a1e690000022baaec0046082f6150001b08002089420d00004c80940802f7509099c80201eecfc003a080977f0007b080b4080151700acc8804208000890db74480360800a7500eb6880386078c800ac7fb57000ea084443d00048c8164099a42500001480b20216300020065f900052a26774009c080480b00093c809208018d900151085fa080080f156e5c802802f40c000e08001bb01f3f0801e061f04000a043680003c080c3cb001998806801bc08005a08034af00290c802414969c0004080854b0017c480300417e4000c0803d7b000d74801208b0380002080092f093194806c,
  0x8007cf0a09cc80de08021c100a400804e0803d2d03162480a8080050b0036748372080d6ed002dd0810643104c00e0080894d00058480240800a3900430c80f0081d00f001484838a055d48005802b3f8001808001c100d8d88030080808d01060880142cfec0000a080023302ed4c80540801a1102db1c803c0802b97000cb480141a01ac001208a202300004080060832dc002243ca700060080028d6fa0b0800c08038e30151f8804407a390007c080158f03553880e4080002f84f7b0809821f22001c008002e300e2e082000687a002461622d402ac0802263001534800c514834001622fab800440804325040e7080481ba2a0004c01db0800180811fa5000138802409a2300002080917b00044c802a0be058000a53dd44000c0802683054c0c8006080f1d50003c080366f4f5c00180815155000114804a08057610005b0803c022558006c429dc00034,
  0x8007ed150b70807e150abc001a0e56a00022d6017c004408cddc001e080010d012ad8801c080006109c360808a02b70400060800b23134dc0806c08002e3031bd880620802417002b0c80220881caf000120804e0247a400200300a4004608007cf09fbb8802608000b505b3fc802408004c17a0d44803c08003010e6c8480060816bd3002de08118080190007408014b700192881560800bcb00a10c803c02801c03f404d0c4030c0802bf90044dc806c09aa71300000c8026080eacb006b80800c17b618002e08008272e6e9c802408003051aec2c802c080125f001da48018080167501c2c4806c0805903004204801c080025700d65c801809da340066034e30000608011c31d400c806656f178001a0800a9f002fcc80060a7d38000a066a8c00620babc000660803517007da4803c0800713002674801c7f79640026ddcf4800780a3b880036144ae40030,
  0x8046a9002328801410000c704b500809a080122b0ce3948030d38fb4005ac35bf8006c080010f01da6080440815ce50006f880ea02714c0156080014b8f0018802e11b58400266ae6b000a20a9c5400b4028b0401c208002a101ea00828e0802b3f03ed5c80580801eef0bfc4c80f8080024b0214e4804608017cb000bb8806c0800e170025e080368cda74007e082110300058880600800e870866b8800e0800cb50030148070080044f00a3d4800c070914001208022670007808018080136d0307b08090080015b024990801e260f64001413f2ac00d6083d999000060801a08445c90000c480b403a5440022082e61f0002408024080687101d958801e08596e3000054800608273a9000cf0804408000e308006490292b9008808010790262f8802c0800de7005e408174080101f0a7618812a081aec90000fc82ea02af7000f40800ae70bad6880240dba80000659648400bc0bc0a400ee9c996000a8,
  0xaca80005a02c164004e4ebb7000c402038800ae080233500195c801a08023e300e758803c0812f13001ee08030081598f00124080a03a0b0004c458be080052080368b00087c803808064150002e4801c69762c005a08004c1081258801ecfedb400240249840008025e440012c9004000a008021d7034080808c08019a300138881fe03abc40072221128007c24e1f0000c08001a50800305011d7900720804e3501431c8054081d98d0001448036bbe480001a08556af00012480660800be100b180801804bc10001c0807b3b00c5b880121c578c002627aa7800ca8a9fe4002c8fbc340112080017f050d78806e23fdc4005456713401de08017c90bb3c880f81c9048011e089b2c02a208003351d2d18804035cc88000c0b2710003c08020b1000dc8804a0801e8904c97c802a0866f55000190801e080155f027ed48046,
  0x9e4d6c002e0800d1301312881b20800dc700ced481140801df903b43481ae08659950000f080200819f850016708048090080001e02a9bc001002de4c0012a82100003e0801d0901b45480780f698c01f80f0e14021004a584004808004a97c7bfc800608034a5001c4880be0803b9b0015cc808c21cf8c00525aa47000666288e4000e0825d81000298800c08018df0309d0800c03a678001008215590012d880060800ffb02366480780801aa701527c802420edc4005c0800fad01aac4822620ed7000484918e000540800bf5084258800c080ea850005a0822a69d88c02d416e00c000c080dcd50003fc802a0a71d8007e080474b00033c80b60808a770045b080a0080ba55002fd0800858fc40006041ba000022672894003639a470005a082401900027c80440b7c64004e1384280048080014b04dff8805e08305fb0008948056,
  0x7e2a98002a0599740048080432701a1dc80dc081e7970000fc80806404d40184081228f000e4c81fe080022d06d3f8814c080433900085081fc080babf004f3880321d8cc400769b9d18011008009a30023788004051de0003608001d3080068500a0a5001a08460330002c080d6823a7c0036080110b5414b8809208013ff00677c802a08022a3001a90800c1bab68009602171c00d208000e9b21908815632cedc007c0801e07000aec80f208010210dafc080e83d3350003c06d66800240803c110069908024080154900988880b00822225000e38800c08215cb000110804e05bfcc0058052cd40380080518f00041c806c0804bbb0022b4807601cf2000ae8f50ec001e0c3f480024579180004808008bf007290801e0bbfa4000208009ad004730800608370c700026c8048080157d01ac6c800602e858004008003350053588030080a229000528803e0800e272511dc800c,
  0x275ec004617b560000c08055fd000588800802e29800be08000b329a23481760706d00136483b4c00180acd1c000c16fd6400f0080151100bff4805001fd9c00a05eca0401c402854401f02997b4010408090fd0017cc802201fea8000201f96c00a60800b291dbcf8800801da680024030c800022c67be4005c0278bc002208004a30663c0804a08006f10fc424804c1d40e40024080308500a9ec804a080022d08002590241b90042080753b0005b480e408005ab02084c82f2081a91500046881dc1c855000162234f4004a08037f30203308058080047f4fd8e0802a0800af300dc2c81bc080005333a074803202db500034080088306e20880a80800a97001ae88036041c7c0044083ca990000dc80a008001f3007c74800e421678000a080230300066c801404eea4006c08045e30015c4804608002410566b880620804a030003d4801e,
  0x8001cd04db98802646d39c00240809ebd001994804626e27800860fad8c00100801003006564800e2b8d40001e02a514004208012c1059500812c0209f800f01a09480006080860f00466480227ac988000e08425bf00005c831c03441c01164bb9d8000a08004a300324c800608001df025b788038051a78001808005513c04788022080dcd30001d480240741cc00069d7220011608009eb0e07d480100804945000504806e0ede48007c0801acf0ff48081a408000530800089ab94c901ecac82a000ba033d7400a46be5ec00ea1f9a30002410000e30355a8809002d3c800ea60f584031808008f52cb86480222ccbe0003c08476bd0000d8804809c0180012081ce7f001344801e0919c03000018800e202b04008808001012827d48042094f81f000018802683cfa4000a04d0e8008008006ad00c9b8801c080099b0612308002,
  0x87acb8002808129310001f88042080017b352fa480424d1c90001a080169701f8ec800a183cd800020802e330012a4800a0308d00024080008908000bf6ca1b9010808001c1045ac880aa080040f01806481b0080295d0005e482ee91e3e802701b5318000a08000fb11bbcc804208001d308006c500c9310044bac6b8000621445c003403eae40072695fd0001803ff60000e02bb8c003476cdf4004402e294012c08001070de394800a080253d005418804e080002908001151169950050746cec0046080038f01536080e01eaf600094080028100ad588030080366d033c4880a4080013708005db01927100060809ac70039bc807608004cd2a9348801e068a5404445180c400e63a847800122cba84007030a494002a080413b005c10800c037548001e0c9474030c09939c001a08005f30905b080400804c9900b610808a080020b3168cc806e080134337e860801c,
  0x8b21e0003208001fd0090dc802a0948ac30000288046781374002ad9c788008a08001cd01451480e4b58294007e7874d00014025f180112081a82b00048c8014082a4d300065c816008000df08000ef0ba1bd00a4081e2ef00029c80940ba1a400440336bc0130020d8403b008009890132748042100000bc41500801811f0b0016202cdd4005808015c500e8bc801455d2dc00460803c4f000708803008011a1023448800c01f95000140809d97004e9880c02fed6800a60808e63012edc803c4330ec004818504c008a1513e001ce0800293054c54800808095b7003cc48004db5b2c001279a0b8000808005030055888004b684d0006c146478000c080002f080021d1f59c14152080016101421c80820247980540026e38002c24d840002a0806c9b0004c4801802eeac0012186bc80016080077318932480aa0853d1100014880a8,
  0x680d0400ee08962802540800ab5012a30816208003ad00d75c802a0802dd30685b8802e08002f50f51548044080013d01c36c808208000c503f09081aa01b00c004e080013d02e9e0805a081112900018c800802a724000a080063d012b88800218d43c0064072c3c00920462e8000c08000bf08001a30413c100b20800edb3d8a2c800c0876f8b0000b4800e0810ca900339880600e2ce800e4c0fe2000d6080095f025e24809202ad70040630930c00f008003a109573c805c0800e4b011d8c804008002dd2ab96480120800833034428801e11415c002058dce400303495d400641b71040032cc668000241fbf88002a60384400de0800175014c98810c080e90b0002d0806c038208005c0800d0f002f80811808499001b8087cadb0000a08054080074b059d88809408036cd00075080480800137080017504e78100442ef288002a080008935523483b4025b74002e,
  0xd826400841ec80405f00807e2b000e3c803c08073bd00110c802808c5573000054801408136210001c48054085c41f00004c80160802e6f0b0fb8801e0a38540002084845b0001d8808a08075b500051480040801f670027cc8008224cbc000a0803f3700175880d803c228002a03d464004403274c00180800c3100e6a48094dc4a9c00143ab52400180801e2f00535480880800083022a4c8048dce534004e0800c8300d2f0811048ccb0010208042e30020e4805808016d300ab9c80c001a3c4003c07d67c00d20800049080025f222541053c080732b01d038803408012b500d32080120801faf012354802c080020902ba54800608007550340a880186a7f78001c080060732283080626c9a94001208065ff001a98804c420030000806a460000608176d50017e48046080eac70001388032080af43000b14802808008e99cc5dc802c4178a40046092f10001ea1213402f0,
  0x80114500c0fc801a080ada1006ee0802808002f5029190801e0380ac006c049d3400147420c400a00c8a2401522796100046021a5c00320aac8000185cdd10003c01bda8008a08001df176134801c311c940014080035900b66c8016044a18001a0803dab033f64802ec909d801f40800f31003dc0800a037efc00540801d7b002994800c08018d921fd2c802008006f7004a0c806608420550004a083e208017d500108c809808072d7000884802a0801727001438801e8a347c0016080166f0010b0801e08053f50002f4806008004cf0c1b9c80200802ccf051cbc804e080d53500020882be0801ec701654c801e0800f430787a080280bb770001a08002590280ac804008002bd0052a4804e1c6b00001e07119c002a6807f00002c8566c000a097fd5f0000188006080031dc81dec8224826534000c080207705308480ae080264b00abb0804c080029300ab188192,
  0x1b9340024080089b236344810208036b9007ea0808e082b4ab00006c819e08001f72a3a68831209edcf900000c80a4080100f03976c8028080038f0766a480a208003ad008b3881c208001cf0cfbac801208002e700d6e0800e02345c003008060ad001cac805208000df080061f016a4100126eadd400c0080fbe3000444811016a0fc00040806fcd002424800201c25000ae02edd400ae1dc7b80054080085f00e1b080160809bcf0074c481bc0800125080016f01770d01c41903fc00a2081658900116080be15aa34010a65e4f0017e0af5b4008008018eb00370c814e2c3cb8000838e16800840803d75000760802408529750003088048080021d4d58c8805887fcd8006607605c007a0800d790448a8804c08007bb167d00800c18000074d5a58804a63da9c002449807c0118056874001208198f5000e58807207c7dc009608000c175d1e8821e500d4c04b408157c3000bc48078,
  0x58e4800240800cb5053520800c0807a690009a880d8080025103f858800208006173d7e9480a868e0c40036080059f08008ad003579001234cd440018081294300022480180802ae3020a8c80221a3d90004808000a305e680804a08018e51498548064028134000e03eae8006a087fb1700006c800c080046308201480260801d390010308004c1ebb8006e0802507077d4c8066097884d000020814a0800f673f31fc805a04734804920800ed500147482f20804e4f005850800e082fb8d000184801e080247d024e68800a5f210400300803fad015e648002080116f01970080100801843029ee0807808005e78f8230800e028454000c080443f0024ec801c04cb54003c753bac000c08045c70015fc80ec0805dc1002a94804808061c900182c803081b4c400340671ac008a1718d0001e100009d1496dc807ab4ce80001e0255f40076bc31a800321cfda400b8159e34002c,
  0xa48d400240fde6c00a808002a10afa0480069ab48000241ebbf800540801b650169508024080004908001513c26e9006c08a8af100003081ce06f9b4003e0800b8d008878814a080438d003364804c08a6d890000cc81460808ad700832080301aadc000a8290bd005dc080229d04611880180818da50001d8802e23f58c001e0802417004fb08036080114710b084800e08002410843f88004080036d0134a080087099f00072071e4c000a0800e9508b5a880060800107014f648048080058f5702dc80780800ad9006b648024080800300051c80360800a3d0019f8806c0800cf70396c08018081c2dd00009080300807f15000f9080a808f16000f285363c000a08002bd0d8828801e2089bc00422339880084080a9bb0001e0800830215000060841ccf00007c80220814813000840805a0dbb1c000e0805a770017f080064ad034005408003979170d485da08002810ef8f8826a0585540006,
  0x800c7700372880540801c8b00b4e0806a02871c0044080267b0006ec801603d60802120800301009754804808004eb03ccec80160802275031248812208003e50dae3c81e4080266f01364482302b0e3400040808c39001014803c080005908000c509de0d002a262ab8004e966eac008c0813b29003b14802e02ec680038080048119b3f881261da38c007c66249c002a3e84a0006e33c424001008006110060cc800e080841100dcb880d008002f9015fd8803e87ddd4005e12ec70001a06eaf401005049fc0018037314004e7144500020386b9000cc081e923000338801e0800a49001ea4800c0803e0900058c8486080040701883880480803cd10004d880049718e00012aa7ad400260c0490004006d590004a028bdc00289a48ec003c04e2c40054080c93700366c800806e294001803f424004609c1e0001e,
  0xb257800360800067080043f025435004a08049030067d8807008000ef08001b70a9c09009c080004908000b51d7271013408024d91064d88034080064102c6a0858208012c115bd3c800e07a200001208019330045dc806408004c1d0bc6c8042090f30000c253398001e086a4e30001a48014080b0e100026c800c08038a700960480460802d4300a7108050070690001e0800199028cf4813e08007edb341888022083e74006e0fc4a8019002c23800f80800e170ccd48824a08025ab06f09c801e080089f0108188006094183b00000c800e0804b13000430800610783c00b219e180002a459ec4001a080015d024dd8808e036f0c0092080160f069178807008008e90019c8824c0800071080008b1d544100900800a855b66e0801e4037dc00628c12200058084325f0001b0804a06c62c00300800191016f1c80220806d270003d88086080085900b9a4800c080789700206c80a20b7710019622aff4008c080959b00065c80a2,
  0x80095514b13480720ae4680026080060722d24c82a60803119001a8081ce08301db00058c802808031a9003ffc80d2c52830007272cd5c00080cc4dc000a0802c87066f48800c108870000e0237ac00a0080062b4d505c805c59e69c00700244440032080017f553b9880160820bc010806cb7c002a082b71700007882000d79c8015408216b3000240804e08004fd03e544800e081ead3000478801ec77e1c00360afae0002e02b74c001a080ac39000410818a0bbe9c000ea60e200054113b8805ec0350a00042080123701341c809c01f20c002a08112390014d080020b577400060806871000c8080184a999000a804b200001cbbbe58004a0800989021874801c080044f2608148050080c2050003f4807613fdd0002a0800bcf0020ac811008b45dd000044801821af3c0048081d1c000a080f79f0008e88090,
  0x802af1008c18824a05498400261f7eb80010080010109cbe8807408000df08002330390d1006408003cb29ede8805a08005114ee97c8078487164016a01aad0002808000fb461340802609c223b000014805e08044230049c8807416cb500012080032900890c80280802c350afdc4837408218e30001dc8006080352d001358801608001d313941c804a0b6a680064080704f0107a081d40810489004cf8812e88600401f00800f670103ec803208005650098a880120e49ac00040806f1f011fc480380800a610072f480180498dc00060801c4f000bc0807008159670001e0808a0808bbb0071dc807eaf2ed000d2080064100599481140812be90020948086614a28008a08004e1030b4480241898e4018c086c7310000c4803a08006fb10b1b0800809b000008e04197c00b6080010d080060d019c290126080034724ffec800608000e901e7a08036bdbf7400281800007291384c0180800509003204800608006df0060488096,
  0x932d18065621be34003008005d516679c801006e1fc004e08027b901fad080f00818cdf001110800c59d61800080801da500b588800a10c91400ec40d90c00100b78ac0008082abdb00091c8016b0604000540800df304186880180802f27026988805601a42c001802b39c000c08c3a0900004480725f75b00046047eec000c087b19100003c80789cff5400140802cef00418c800408000e55c046c80a40800095378e84800a057270002408010f1004cc88108063c7801e2083fb9500017c803603e8e8000a08013df00a4f480c6080048b022158809c032fd000c00823a310004b0801408007b5007d7881240804d1b001b60837a080004f080030503aea50006070520002e05334c000608c16eb000078801e080003b12a14c8050080698900026c809a0803533029a48802c0803eff008d10800601ac3c004608017bf128448800e485c540088083c9070000fc80aa,
  0x801f49006ee880a40800709242060810603321c004a080268f012b8080160804f070020948014080010d034e7c801c08008c3019f2c80540805dad0005c4804208c1819000018800c08001d30112b0801808010732d13808092080360701958c80220805d1300f0188014890bf0005a080003d08003a90b9c9d0010080142f000fb480080800bcf001afc81b008011f50c13f4813008019a90012b4806208010a5004018805829a108003608136e5001c2c80aa1a9ea800cc0828fe700008084f808085a900145080820800277bab454802a43a5c80012088148b00003c803208001c1196a90802a08040bd02e864801013512c0014430d9c00460211c80054080018509cde080060802653000aa4803ccfa5b400720800283537768802408058b5027b10802408003730200288054080030109f3c080c80804f3f0120108016048fe40002a3e3800070080013700c7e080060803103007d64809005b1ac005608003fb01f92881da0807ce5005a4c805e,
  0x27519800042afae0001e16e834003207f7c000d8080011b080029500ee3100100800a9376f3b080447169380052080300d01a1cc8032aa80a0000408255a10001f88038080038b20562880a6080d4f900012c803e6a9420003a0808baf00092480320800641065c98826e01ccec005c0804a23015a64831604ddd80068ac0d08004608006fd00311480680bbe6a300000481140826fc005206dbf000a80801f850852c080480800e873b99d080e00a02700010080025f16323080080800ce30064c080820801cb708591480ae33222000060801543000d14801a0803121019a20800a01b53400120801e8f0020e8802a080337901da84800e0a3427500000880781ed4c800364e0a7c066a05d01800360801d4b18105c8036104c100002c4e38c001e5a7970005e046f4400c8598b6400460565380032549eb400180801e6d00680c802e,
  0x63210017011d050021008000d306dc708060aa633000a6080207d0074f4804e080486b006bb8806e08105f5002d4c805a03d318002202e2b400320210d0002e40ec84001408004a3071bf48042080332f01698880820800185583e0c804208005039105008048080f6ad00117080300801d5309abf0804808037f1002b808224019e8801a808017f5004ff882c408011ef03df208132426ccc006643a670001808001f369b700800e080b5a300014c808208011d70971a0802a08007b50032dc8014070fe4006603b2480006082a13700023c808e083d8ef0000f08026027bcc001808001cf08001f700b09d004208e7f0009609b76400ea17563000a00816efd000210844c341668003a309f6c00800b45ec001e0800ed1005558800a08004931a05ec8056080153d013ec880462cfbec008c0478cc00100804c33002cc480aa1a941001c60604bc000e,
  0x1aa45800be639e64001e081969900063080481000011080002917fe81003e080047f0152b480345b061401260273f00048080019112444083c8b7a330003c06d1a80024152710004006d7d0003808004eb018c8081900800e592b58a0804e080012537a0f4803c08001cf828c6c80320800acf41378880120806ebd0160e4800a1d6550002c08ae0b900003880420808b91008e9482d4080108500278482c00808405003634808414d8cc00be1967e8004a08008510c383c801c08020c305be54801e0b48a0010e08000e540749c800808008a50f5b7c80700855add0000fc801208004fd11481080140a5b6800400800281050fe880621b87d4006c08005fb00dfac80540800059048434802e0801bc50601f8800c080018d054d50803c08026270009a8806008043c70006a8801e250f2c003c10227c003808003f511224c805a8bce8003120806dc3007e2c817a04cd08004c081b5d70005708030,
  0x8007f715c09880720801951097ba48030080049304b6348048278e84004e080267b005728801208e197700001480ee083300b00004880188bc908001202f36400260800655032798805e069fe40062083a3730000c880160a653c00925e0258002a080056505be64801c0800e750dcd6480720afa58013208094a500105c82040833ded00024c807208004eb032b988072d5a68c0002080224f0146b08018081259f000740800c080913d00a52880540802c1700070080228249f4002009e051100001480581f194c007a0800edb0032c8804608019c7004f74803e05f8d001c82ea74002520e6e1c008809366ff00000c81b829af1c000c0800d0f13022c801601b7680056080007105cc2c805a080346d048c58801e48024400240d4bdc0036269d6800480800709003368800ab62ca4001208002a10974408018080029302e4d080bac596c4002a0800c25074b088080,
  0x3fcc6c008402af540060080f70f003fb480de08000b308002230622510008080065301910080700805761005fa0801e07af9400aa076cf002f2187bcc0062164df8000613e164001608009253d0770805a0800db7010374803e0800a39024e80802a8268bc001208003e5034c2881020802c3500080c809608b9e800c01ac1c802f408028f7000bf0806a42549c00180805c3300aa34801a080092f5cc188801206bc2c0046080b01b00b4a8809c080142f00279080a285ec2400bc080159100e564800a08167b30001808048372b70006808032630012e0801e08038e1008cec81f2575200002e0b441400a20804339030de08126080766900471c804e032b38017a080042700a44c800c2c2a9400080801a2d00175c8034321abc00022618900024119c98000a08008533ea8dc84ec12aee400140807e7d0013c480ca36d20000326ca8dc0012,
  0x21cb88021001ebb80066036a8c007e0800edb076cb0805616891c001007f29c00202a700400108279c4016e231a08033c12e3700008080060d43ec20805a0856be1000244800a0800dab003d688008081001b00063880362d4d7400420800a814f3ce8800602debc001c11685c00382013740090163664006a080197913f170801e094aa5100000c8020081581d00184c801808ac1c00120e1a6000061d7bec006045a58c0006080368f021368800a080bbc9000654800e198788005408002510530308322081f33f0000b481e80808acb0033348244050a0c00e60221680034080012505e92080140812341000ed8801e080242901043c80664b3b90008408029e900dfa880100807f3300ca08803e030134008e080007f0800095327c9100321f22e4001c08057010002dc8062084a33b000410800c08000c508004a3051509004e08287c90000648064,
  0x2ed95401da09c37002c202c72400a208008dd00e268801208bd34000c08067c10167c4803608006df0604e0801e401a6c0060080040f05b914807208000431b6300801a080003d080007f15200d001808027ef00d6cc801e082c8510004a0801c01c9980008080b1070041c8803004bfe800040207f0000808016b50190a0800a03ae6c003c0800d2b434d9c8018081ed3f00089480e0082f7df00004c805a31c6f0004c65f02802ae05c38c04c20800a49068d3881aa19cce400be080759700c6a880240800043080005927b82100020a4ee400120801613063ad8800c0801e0b01b460801008001e7031980800c080ad3f000168804e08131dd0002c48068080094300997c80dc0801693000bdc80320804bad02a92080340800dbd569fb88012080109107a874800c11615400180e46fc0014080002907eca48016080007102adc880120f0e34003eddebb80180082252b0012c880a6080166f2fe7ac811a,
  0x8000ef0202bc80061d87880032080a4e1000dfc800a0800bb70559b085cc1e3bf800dc0828c3700018080121ecdbc0012080010f0800295013a89002c01cf60002e1e03fc000e0801b47001a9880363804ec005e080067907434081520824f2b00006480040805da900162c807404f6dc00300800089080026505ec95012654df0000160d251c002408002cf1e099c805014f53c0016100003507d940806e08009ad15d3848160082257700009c801a080010702ae90800409ad2800740800905a46500803c0801b4f002878812608012c1006724800a081d1770008b88012080fb3f0000fc80742423fc00fa0800dfd00355881e64695fc001a080278003008002770a5d588072039d8400480852651000164801c0a7ed6b00000c804408001fd585304800a0801ebb003480803c437628002a080271700093c801e0a69f8006615f174002c51aafc0496082d4f9000138808c08118c90001308006,
  0x8093dd0075f4800c02198c002e028f50002a0805c75010ecc802408010a506aa94800c57948c001e08001f3008340806e0800a493c5c448076080963d00a7b880ce0801b23180794802e08002c58b5d80808608000b3080078d01522500a063f4a4006e7ee5a8001e1a5e7c0030080467903d384809c085bd4001046755c0006663bb80096080142100dd0480860342a0058808050530144b080e86486c00012117eac001e0802f0b03eee0802a0711540030080007f023334800c080044300a0a480202fd31400240802d490286f480460800025080002f67c5010054a57998001a027434001e3ec8a8004863c4e8002e316b6c005a08305810001988024021600006c080100f0038e882be08002f56bf2bc80240801d870133bc8002080005308003cb0adda1003c080112d0542988034360480002c0807fb50158788052080003d08000bf08d32500020800ed100da808012080022d895e048004,
  0x8025cd002f94800c080236300f57c80309b80d4002c398a3400180801feb002564837c08000ad04bec4802038dff4002e08014cb24555080200801f910c30508022066c84003c026e2c00ba7ac2e000840ddf88002a496a340038b84ee4001c080067f00306c80181de52400240701940050080166f0284e4809a0800a9f00a47082ea0ad1640142080044925c3f8808a0804549000d2c802c22c6fc00340ab2f4001a085328b00023080283109200044080055d0cb46880041de7d000440800115016aa88016081d80f00008480620807939000208809633064400161f0800026c14baa800060234a400040800dd50013bc801e023448003808069b50004e880060806fcd00246480605943f4004608001af00843080541d98f80072082317f00006c812e080033701f5b8861608004190049ec801808014b10072b4800819210c000c,
  0x80004f1159888030080254b07dbb8804e080094d006e84800a0806c83000a38800c08002cf057030808008004bd6683b08036063914000a080d247000150802a08118810006e480060804031034530804e482f04006834e0ac005a06d2b0060408008f5002298801408049df0030e081fe8d3dac001c0800dc70462e4804a080002f0c4dc8807e0801f9d000fdc803c08011831259bc80a00880d1100003c800e0803a1500d568800a0802d4d001a1c80a4c542e4000a4f84f800022c5f24000403a0a4000608000651755c080080800233006cb080e275fbdc00120801afb033df8800608003f50745ec80ea0800e355f9dd8834e7aa2940006066fc0004a0cabbc0006ccf760006008321550000a0802a080137b00980c80fa08002a500a6f8803803d23803ea0b723c01a8080016725f0d480260ac69f5000008801e1fab64003c08001cf0129c4808a080006b08002d70b10d1003408000ad158c888012,
  0x4fe38c00a6080038b00ec88801a0801bf713999480308b4a4c002a080075101a0e0803c080027700aca880040804b070017a0801a309ea40030080026bd90144800606dac0002e033fcc003c022d1c004801b8f400140800049091634803c13ddf4002e032ee000de093d89f00003c82be04ce1801e8080051701394880f00800b6f8d6f58819e108764000608053470082f08094080001d08001df878c8900020f5b5400ac08231d30011ac8032080ec51001538801c080074513a97080120805fe7000bc480b41511c40132080082706c720802645bc2c00162cf868000e038b04001832054c001c08021c70032dc800e080157f2507f8800a08007e1001df4802c080061f014f2c800436c17400b608001150d7ff8813608004c1003edc8594081d02300167481e8080ee1900026c803a8d1830011ac2af240026088790d0000b08016027ccc009e08001f30073488018,
  0x8008715665b0800c0801c330028c8801405d6b000360800b030117ac806008065b900295480300808e8d0011cc80a207774000361ba09c00ba08016190125208280cbc0a00066176a8400260800269006068806c085774b0001d08004080033506499880240820f9300012080cc08001bb00f408801e145464001e0c8f10003c10b3d8000c08005a7075f0080440800bfb001c2881b4080160f001e90837274555400d2080007f060018801808051d3000738800e9e3a44001e08001b7038600801008004bd2023208018080d4ab005010801a0800f6b06365c801008032ed0043448068080089b6afa5c804ea31e10008ece6c1c008a23d3c003903622e000380800529007670801e1eb234005e080abbb002d48805608015d7106db480180734a4005aaa00080046080219503425481e81397fc001c0ddd24002c080c1e700118c800608008f50027b08048a015600006,
  0x818cfb0001f8803608f058d00002480ae020be0002a080427d04f83c80300800bb90285cc80144efbe4003c080032b0592e4801c08005c92f6c6480440e16ec00880802173110fac80309fbcdc01220f14f804f612804c0224088112100008c804627ed180048546d68008a1a93ac0020081e2d1000574802a0802eeb001120811409dfa8010c080003d03d7a0803c027f48000663765c000e0db8c0000408002650364f8801208006d9015b94800805a05c0066120bd8008a089fde100002c802408087710036dc81901043dc027c0801b6502628c80bc084167d00022c800a0800d2d03ceb8800e081d50d0014d4803a080041b515a1881a4080000d34c1a08428b8a690004c0801945005a78802a2978dc001408065ff0130cc80300802ae3000dfc802a71b5580028782b680038080820900d89880360661f4000a08137350004f88048b78e980054,
  0x801169007bac809008295c100005c8004221304002a794a00000241c30c033c05279c005467a10404720800b51227a788002b1451400b4662cfc003a08059e300508880120800c5b005b2c8014082d81d0003ac8048b26814001c0801633185d6c801808533c3000054806026e56c000c080051103630c8002080044355e868804c6e78a0005ca1e29800780800dd5012038806a08000c109d0748006080079d005718806208003ad51ba7c80300ff67c0016743c88000603f9cc000c214d64002a4a64300008080d8f5001900806c08136c9002b188034066e40003e0802e2d00092c8082080354100234081dc0800373216d2880aca3467002c603b09c02584759b400a80808a77001bec8006423a7800040801bef00333080d20801e0103171c80e60800119089720804008277f70007e0801a027e44003608029a107a90080760800e7d0c08648036,
  0x8020650119e08004080021d0e89f88012acc9ec00440856add000064802808001f3008a0c80620803b7101db4880dc779e20000c08007578dbd78802a01a3f400080810fd900017c809a080259d0041108018585e40005a059f34003c08d32dd00006c8024080022d007e6c806ca16f04003808168ad0004b4804c08001cd017f4c8024080221b00a5b4800e0812c1f000658801c0800b651c75b0800616512c00060800373007f388006685d1c008403324c00420800139031c20801408104390042e88022084a39500036c801a0801ab1058b80808e08034ff028d3481020800ae70026a080f2089b96300008c83d6080b7910006f08056080035f3f878c80520800097387480801e0800167080025101c7650032919ba0002269422400240803509022ac4808415cc84001e78d230000c0809ba100d4b880780806b950012188062b966b400482a8714003a08006d900fe4080320804db3000314801602bfb0001a,
  0x80042d0cc5708068080081513340080160857fc700024c8014081c201000224802e0287d0000e0801cf303b804809a08007ed145e00802c08001c108002950421b900100800089951048801a08009ad060e0c8004080425500036c80540802b4b0910ec80020866691000160803a4cb36c001a0802f8300063880a2619aa4000c08011f500376c802e04e6c00074080d5c100012880460803b9f0019a48254082c4ad0002e482702a7c3403c699bd080058080467b0032e8801808003fd0134b8801a08008710245e48022080005308003011495e100060808b57003aa4800c080020b08002a100747d00120802581029208805c01c5200084080377f004d988064051e70010a092d940060673394009a2056c8003608011a100dfec800808001df04ec1480220671e8001808034e101bb8880480800515166ae8808403ff00003008016cf00db608068029ff0004e080035b0efa64801e0a341803ae02a6f402e80800833012a648156,
  0x81589f00090c800eaa642000180800b5d352bb080a0080005338c910802408007b50080b880600811a73002d18803c080153d000bd08062667a5c002804d73c000255e33800720800c2f00674c80160800061080021d1074a9003203ebac0018b0069c004c08c7fdf00003c808c08148a3000154801c081f2bf00014481043d03f40700080035f29d114800e0800137019018803a08008591e633c803c01b2340006080006704bed080a20bc034003c08001cf02970c800e0b2812d000008808208065390010bc803808c183500008c802a08075b5004210802808014d511d900800808001b7009dd080820801ad50bca0c803c08026810060cc802a0c65a00050080263b003380801e083fe51000494801608252cb0001988014137750003c08063b3001898809007deb8002e097c2ff00000c801821993c00920800fb3002de88046080224f0008c482c0080130d0a586c843008002ab01d8448192263b98000627c834001e,
  0x1fb0b80052112e3c001208001c91c0f508038134000004843eb30001e13d6fc004e081b77b0000e8802e08079390031a48036c436b0028a0c8e73d0000048046259d70001a081fe610001b48010da3cac001413a45c00041d9a9c0038080e61100399480c0082563f000f5c82fa52c0b8048408001bb09e340804e22350c000e0801349004648802404d540000a080586d016dac8002080a59700066880520800089080028d0bcf1d001209e520000c02e1b800440815ba5000140804e036cbc00161b0cd800e0bf8a4800720804bbb000914800615d5e8000408000e9080010f01a3410006048e34006008477470001a4804a0803c71045ee0801c4adc18008a0801d7b0010a48144128dfc078e08038e10062508024092f2e300003880220944c400207b940400160440280044080222100091080340c07980056088260d0001348010,
  0xcf2e4001c02753400aa35562801ae080144d2095d481b6099cf0004a09ae14001025fe54007a081fff30005f8801271771c003002452400041943f403e01bdf4c015002a7c400d0279f2400245b05b4000805e42c0048080c853000184802e16db6800320806c83013b8c80340804ad500132c80486e219400380805395000424802a2f1c68003c080018d35b30080a206ec0c002e7b33600026096f94006a08000650a2fc080445e6a1801920bdd24001008003d70766ec811a0b1fc0004e082b0cd0000b4804e080040f01ba38805c08023ef001e5080b4080085f1102888430080043f3d6d88801e13ca64006e200d1000340800dd5001c3880560802029003fd4805801b114006001bcfc0006080001312912080180806d99000d508032080364d04774c8018081014001608002390800427009331005c,
  0x11edd40010080009504df6480800809815000c34801c0800aed001b6c80261d54e0018a1a3f3403084264ac0042044948007808001a503c86880a608002510282e480801aef1c002e087bc31000060817c0801d2100617881301cf0c80018b2d1d80038d11b9800240800a8100fe20804008007d306396080ae0221c4004408c0cd10000148048080377500988c80521b29280042289614000e0820ab50010d880100864ef5000078804401d6c000ba0a601c058c08009a300294c81ee080a9430024888004080098f070290804e189534003e01b368001c3c8700000208001b700d43c803c5ac244001c0879ad700012c80020801f7b000d1880280751f80024592890003679f524002606f748004e08005090bb82c80d6da5d700084081280b0003d8804408000ad0371208012c12244001808045bb0018648022092d780092,
  0x46710001e9af20c001e0812f170000d88008028868001009afc1d000018801e0804a81004fbc800c02f9f40014688c4c001640b7e0003008370970003c080c608042c50004d4801808000a75247cc801e175308001e1f58dc004e08006d90055508014020cd80012019e640040080c39d005db4801e27a57800420a58e3f00000c80200801b230079cc80340e7a1400260af2d0001601aafc004e12b9e8001e0792fc003c080002f08001cd09450d002608161b3001118800408002d7007c20807e0a84a4004a08005b30447d0835a08005ab056fcc84da08011a7050638801054f288001e0802ee701ee7c80060744c0009201c124001601f2300074080177700d0d880220953af900000c80b407f944003e0802fdd0013a0800a933984007e080077900537080c8100000b0800061c76dc10034041da800203c590800766201e40074,
  0x803f65016b3080b008004a902eaf0806422ab68040208011a701d154801808021f10007ec8020084ed7b000244801614fec8000203d3f400ae0803e650028a8801e08005170357c4802a0310d8002808001bb0597188002abe63c005a91f630001208182890001cc802a0804ce70010a8804e0805f27000514801c08011590cbf4c804a147d3001c028a19002beb686ec001e08072e3000be8800808008710129f8801e084511f00008c800c08003a926af64802e080033767ec1880b0080975b000728805a0b875c00600802a8b00931c800a69d1100120114570005c080055704f2b88028899478000e77f02c0024756df4000c15f3a400100391a40042080a7ed000888803c080011901a4308008080002935960080120872d8d00006480b80f9c0c00e0084951d0002a480cc1ad2bc027c7458bc019e08001e7103960833c0800f29583d38803608150f700010c8046,
  0x8079b100058c802a35f5180012080059347638c802a0800b51059e6080347eaa2800240800f430062708002989f9c012a08000d3721a2880265f14fc01da4d15380070251208002694df3c004e9abb9000940814ccf00055881fa0868e6f0000c480a608046d500322880140f08c00018242f30001c01f8a8002a080a3e5007bb480680800b03001e44805e2cc3b80024080008b0800335084b1100060800049080060d038f1d007408037f303b95c803c080059f0b7a34834c08026cb02972481b81b9c740012133d48001210e53c008e08001fd080040f00f73900600388f8000e0292c40064080059913557c806008018a71a24c48020110d8c001e0582c80018a822e8013c080041b007710821c08420f1000258806e080033d004e5c805208000594d4be8802021bc38009611c53c0054080004303a93c802801ab1400cc3ecd5400300800ed5001fa48066,
  0x82834500032c804208e8e83000068854a080af7500264c811408003f1005214800c08004a30a0794801e0803dab000438800c0feca0000c08001c108001f30ca489002c26bb1000220247ec001408855c00480806f0d0005cc801c04c44c0056094455900001080160800083080076d0202ed008641ca2800360816f13001184800c85334c000409e187700000c800e080a22f00b0b080542218b8000a0800e95001ddc80c6080022d95a8588044080110502816080d60800e750d1b5c813409bf3c000c1cd294000c08063670220cc801808115570002cc80163f3900007a968ccc0066089767f000040828e080029308d6a4805e0921c9d0000188012b9274c005401c5cc002c08004c1d1869c819208019490a88e080ac085ba8012e0ac81c009c03b3e4001c080346d0133ec802a0818eb7000258806690bb14004ea3ee4001620805c0b00453c80d82a5b5c022e08015830072f08002,
  0x80df5b00049c80460803c85040f3880081a2628002808004a3ca4208801407a3b000a007fa10004247f514002c5443b4003602ec8800101193e8007e3d23e4001208060bf001818800801d5d800040802da1017910802c08003fb065318800a0809e950017f481f40807bd3000f0484f60804d8300057081860821bb30000e4802a080900700339080500485300054055688005408ab00000c0f471800048bb7e0002608017330fd3c4801e044c1800280801127005b98809e08016cf00292c8028083ddef0001a4804a11b6580040b3d8e800380fd7a80060594ef800460e676c001e08074890051908020080a5a7000a90803c0202a800960548ec004608001bb008d00807a3021ac007816f16c006a0801d39013e4880500800683005528800a08001c108001f703ca8d003c080058f57f42c804a080059520b898804c080187f0f13b082d2,
  0x802029005338809c080399b002230805408007f7066a788010080275500130880200806f53002968801e0801307023bcc800c080046300af0c80240828cbb0003a4807e0802b6900487080360800577080069d00577504a20800b65013140823a08008ad21291c809036b61c000e084fe950001d0806a080132d38373c801401ab7c00041db5fc0014033844002a080281b00d4b08004080748002008002f900ee48803c08001a516ab7080720464d4004006e214001e08024cd040410801e082ada3000ad480d80814485002034800e677eb800a601dae400147656a40042080022d2300508046143f3402660800b03028a0880300800653019e28804608012df000e0480240802fcf051f3c81b203acc001140805c0f0049b8823476097000de20f6e4004011a23400326f8ad0001624df74006e0802ab9000fc8805e03548400680804b49007fc480521d6e38006c027c00003e,
  0x8054df00f4248022087cc3f000030804e080026505ff7c806e0b2468002a8b8974000a08000bf08000c127ff31005608223d900071c801e0616e8003a08002b31c1994805003d454000a084af050000c0804a884cec02b80801229198bb484780ee794021e885110002e0800305547f2c800805a644008e080a7c9002058800c3025b0001e082f81f0007a480420800c07279e70802c1cc9e8001009a15800c0d650d8002c8ca56000060800883004cf4804e080085f048fe88072809c54002401d6fc003408041ef032dfc800e080edf50001e8807c080013d08002c507ef310042080c8a1000a2c803008099e50001bc803208004a301ad6880ba0a005401060800edb04bac8859a080051b018504813e8244d800aa080582700ab34801e06ca28003c113470006408017270014e8809c081f9db000bd0800c0511080014088e43f0000508040030b7000360cd284000e,
  0x80a76f000ae88022150a74001a0655a00006055a8c0004080247f004d4c80060804729021fc080780739b0000c081484f000288801403199001180800bc3007fe0850c080251300122880ae080038b098384817203f588004a0805fc50044b480583b2c5c00440319c40034080018d0528b4802c1175b400540dfb64002a080005303f9808028080006b08001190cff31006609b569500000c8042a3f320001e100001db340e4808607c798009c73bb2000a008001bb08003ad0296a1000c14e4e8000e080c92f00037c8004283d640024080035b004b2480aa080e29d000478804609363f3000024809c1142ac0050286d9c007608003e500d128803e0270ec01ec07a2dc025608de28041c080623b00094080940801ca50126d8800c0e418000383b25b0003602e40c0034080e77f001344805a0fbc58002c080463d00b71080ca0800f2901926c8014,
  0x80284900493880020803edb0004c4805e077208003808009d900174880163e778c0006080099b01ca40800c08000b37daca8800e080f78100016c809a15b4780192cfa38c035008d8007000034822c085aebd0000fc8290d6c93c001e27416000280f087000080802a8903d280800a01c4c4002a082e4b300007880c82f66d80016080003d45867c800208193fd001f58801e0805dad002bf48064080019103d0bc801a080124101202080769edd8c004a080296f001420802808003d70060f08006052adc001a028090000a2a28d400724ad348001e01dc940024083a213000414802c080269f04fcc4809c1a9df40036032cd8034e9e2cc400ae026c20043808059e30004f080e2080947b005ae480126c9fd80078080dcb7001b4880444597f00018080034712c0e080be08058a90025148036a78128006e0496dc00225c91780020,
  0xb41f14001e292da000240804a57008268800608d651d0000248012127c9800a80800ddb0164b8801209aaef300000c8018085af9d00009c8078080317f014a6c807a0800257007060801c08008f9080d7880c847acf8010c080004f1ee1008002080043f00c4dc808a0806f9d01a608834608009d900f32480380614bc02560800a211e87c08264080f2b9005478801a0629e4001e09024bd00002880160800c9d024ef4800c31da0c00060801ead001f68807a0805cf9005bfc8006afd94800220802db5017d0c800208b6d0006c0803b3904df788016538fbc0054080384700a0ec80026cfd40002aa52be40238083c62f0001a48372250248000208027370012c4804e08027b901c078803c67a900006c100009d0e21f880a80803c110005988150d00948023a9600f400ae09bd90f000008801e0398d4003408007ed018dbc802c0805f6502392c80040830929000534800c08007130656948012,
  0x801d3f002284809410000a70ad8a480660800ad9c62ca0815010a4c0001e080188508e5b48104499d0c001605aa5000140810d110001b88004083fa000688bbe900018080080f005c20805a0802cff0b18e4801e067870007ed19bcc0042d6ccd000100828b170004b080140806b57004ad8807280c0fc001e0800377050e58804c3af2f000b408001b103487880960800053072204806e080009d037b408058080d4e100075080ea080e159002a0c80c608011810b26b0803e08073c1000c6482a6821b580198266ac80324db84500132080020b08008f5008fed004620c280002a0852fc300003c8072085b8eb000048801408013070089e080300747400016080094300eafc801215ca50009e1633fc00341226c40024099b34002408005990228fc801e13b300004e08003f594e69c80a803f0fc000e080260b002108807e08005a70320148052cb6598001e,
  0x8010a32374a4805ab18a00000c3b79a8003c0aaf7000d2080e363000f24800c08003b304e7d4800e66ff38002a081b0b900213480b20806c35009d2080320846bc500019c80220b70a8007449b530000a08004eb008d9c801e377400001e0800d3f0233dc806002a2f4001808a6d71000024805056cd5c002e4bd0c8004a0800ad9353e6c80720800c3100c520807e741934024a8fac300018080285d0143a0815e029ad4004212c7a00006c4d3bc02f2068d9000261c1f540066086cebd00009882d0195968002e08087bb000384801208004cf2741e8801803b3e80024bdb7c00048080062f6dbc30803c1017d8000856cb18000c4f74500072080067f008e84803a283a58002a0235d4003c081943b00165c84b0080205f101e44801a0381f801bc0801df900392080300802c87001700806c08afd53000028802a,
  0xb9e58007c0564300006080303701f8b480a461c154008a200ff8007c0852e9d00003080d209288f700000c80420800dfd0028c881682529480044081aeab0003108090080715f01619080b4084261900015880ba17b33c01f8082227d001154804c382f2c001a080723b0002388210080100f001b3881e630676400280800e575e9be4801a0887757000088804c08004cd02e3b08008080430f0205608022080075500939c806008309c50000e480c0080118d0124bc80540862e4f00006c80360d0e1800480816147000168800c0803b2d0227a08078cc1cb00110080509f0040d080407e4e30003608002ab00ebd4806e0801607016a788046bdb61c004213f878001e24b76c003e080004708000e9807a0100360924b9500004480460dee2800420800971d8a2848008120ff4004018d2cc009c082337d000dec831a0821cc100030882be06f10401e008002ab08007eb00721d00060b5f400046,
  0x816d17002b14803e0802113002d5080a0080024b00e97080fe03eaec00b20a3ef000320883540066b45ea000880ebb9000a2080080f533844807e081dee5000630801808114bb0002a0808008092990105e0805408213850005a88010082e0d900043881923fea9c047008005176e0df480181087b40012672c80001e6b63a4003a0803e1d0005d0802a080016108001910c10d5003c0802f110a026c80205bcf7c00100800b7b00720c800208adfb70000a0800c10000e903f298802a75f04c012008024430026bc803003f14c001c088aeab00009c811c0805003004004815c080293f0064b480220e3e0800300813db300067880382d63e800160bea64002a08083d5008808801208003730e4c3c806e311f78008e021b1c0044080049d0045c480fa9a7f400104094f1f500002882160801459004c6481c0080015d0800295091e0d004241f0e8001a08006fb028f7c8100080003d080004739b19d0026,
  0x801c0900a168801808046c7000f58801c8fd7e0003201feac0010207c84001e4be820002401b438001a0800d032119fc801858cbd4002218c5d00054088968005c0800cc7001190803601c5a400161e19c80054080052f038d30801a07745c0054027974004e080033d080035b0119090256080006d51ce9480e608052c7036ce0822803b3500156080011b3f395c809a799cb0017c0280a8000c081fae9001220808a217c9c006a08165bf0002e880e408003359df23080847da108001a0804dd70259f4801e0f30e8000c0805afd002d20800a05e65c0006590ac000b408006bb0023b8800c0dfd400018085016b0001b08032081a02900019c809408033b9001c8c80f88e6ebc018408000b301d76c82f0262fdc01da5b4788000608006a10a387c816c0800a990b5974802408003d1005d84802008015c5315dc4800a7b82c80006,
  0x8004bd053268803c1a46f0002a74d72c00840c546c003c45dfec000c1ab14c00062f7768000208015650014cc8012082eb000349c1608012008002e7080035b01b289022e3bbd1c03da080134f004c788058543e58001a06e7a4002e3c3eb800620800bb701e1fc8012080002b080010716e4f100b208000bf6063e4801a080134933e948801e0710cc00460885ea9000090802c0805cd101848880cc080efb300010080120263a400700801df5044eec8012d82ef800a40bfe3000820e55cc00060800053a9c6808020253f4000d004c4a0000247fa44002a02e77800247a3f00001208006f70035b480a60800593c002d08036036744015608013932fb9f881700802635000608827c080c385000f2083ac0801e71001458805a1f2d44000608005bf2cd198808a08013df01bffc803208014332af290800a080011500ed3c80660802abb089df08014,
  0x8238690004f48066058ac8002e0802a2f00378c801e08000ad07fe90802028aed0001e1b12d4003a0806079001fe08026080419301a6fc803c0808e730002a480340801fbb0182f480020903cdf000010804813bce000542df518002408013df001ff08006080399100f08c801801d00c00420818199000190802a0800355025924802a0c3e6800240826095000140800c080fbc5000568801e080016101f79c80302c900c001e08019fd0f8b10800c0813b79000d7881000808245000288802a080254f0b59148018080032b08004070074c50060080507700065480860807f6d003aa8801c04afd0003256fbb401aa080b755004cd8819208000fb0800377025f95403c09455c0120080028d005a4481b00ef59c00ae3ed260013208013370664cc803093824c00402b7e44000608097d3004b30804a080019908002650a6c050016080baf1000210805a01f38c0038293a74003409866400240801f910058ec805a,
  0x587a8000a0870f4b00006c8030081f8a3000fb4819a0800edb1c958085be16957c003a0802d610116d0804224a614002699acc0001e11d73c0052ba7e60000812a150001e081f6250000748076d091e800084bec78005e08005f3ab5f64801a08532d500003880180b3089f000008803a08003fb1f6ecc8020086cf0d0000d4812a0801ef707431080120800463020b8c802c0896bfb0000ac809c29f564002808012d103e424801ea37bb0006691d91c005008016e10094348046080007f080015d0b57e94048b6d048002608009550165948084100b04001c080aaef000d5c82a202bac800040800a67003bd080069f8cf4003c08047a5008bbc814a0802dc50304688438080246b0030d8804408028ed052240804203fcbc00f6080065b5b20b0807c0812f7700010880fc10c020000e080050300d58c801e0801645000bf8804008021a10006a8800e3d4e6c0012027ad8002a,
  0xb068000120801bbf0020b4802a08040f9001fb8803abdc6b400f20b063001bc44d278006c10af200006043f040016c33c78008c0872b1b000050807209c77c00a6080110b23cb20800c153378003c080743f0003f0802aa0581c00740805bd5010234820201f170008c0811a5500122880220801b6505408480140fc58c02325c5ff8003008006ad09f07883de147c5400249e768400080827e410001c4800608172030006988006059f3c00100817edb000924804e0802a250aa520805a1def8c001e5e995000506821b0001e0800fb500a45c80340800871025d6480bc14c02400180800a9f003b84804e080154300e58880180809efb000238802206926400020401f00022080a5a300036c808c0801cf9001484802edab218000e64710400ba0f34a8005256f88c003808004e107953480040816103001cec8032,
  0x1bd7000de0d898c00ee2f728803202b8b9801da27ab94002e080555b0094c881e208002e301b0448040040eb40006080614b000ac88030265d280038080028700a538800acc156c002c080018d022804800c1ee8e40072080006b03d240805a0820c95000a84805a0b0438002208000c70131f4802408077f300054c80240801b0506212480ae3be7b80024080722f0005a08030065580000220051c02ca080d6af0025d882ec0803835064950800c08d21a300001880860803bad0092448004080049300780c80380306040168080045d014ef4806a080ed410012f0804e08016391259c480140616f4000a0801b9d002268805c08002812dd64080240804897001798800c0806085007be080a608008ef03fb7c804808000a3080015d028c4500660ccd68000812f0980004cea1e000440a9c78009416701002641da79801f26c49a4006c0801505003e3480b6,
  0x80118d07ea448080723e9c0030080a10b00742c84b008009d9157bec805e08070630002b880e4037890007a080540d00374c802e08000ef496b008012244b9c009232ed98004e0300f4000608008cb006f10805ad8e92c006401d5440006080460300172880063b2644001e08206650012c080360801b8310c6148026080856d0024088048080014b04fb88802e0800a8b025ecc80e0061f540046077bb0036c08006b97eb5f880080800dcd01427880fa01eb1c0362080503500425080a608006df09810c807208003290898808044080017b00b2b8801c11bd4000a808018d71417b08048036420002608032090007348004080018d021ef4800808008e900887c808e0a17600002080049d51c7248018080737f00f7ac805a08046cf00e938800c07ac60001c08003052b9cc8801a30734c0072152d100036075254000603c1780048114338000a080033d00477c8062,
  0x5c07c007e0800167080026906f60101880807f31000b908012080713300c05c8084053714001e0718b802c8dd1888003c459d8000120ecf040062072208003408016b5002a30813403872800c008005ad038338803a087be6b0000fc80f0080114700c36c80e00802a9700c73c80a6080473902548880b4080004703e28080e011a7c0000c0804ed70037d88012080235300f944800a08016c3001530801208000f102a8dc802612b300001607803c002608a9e800280a27c800a208000b308007db01a70d0168bf499c01940800d872bcd3c8432080c2050004a88196080159100153c804e08086e90134108042080431f0265448002080a1e30001b8801208e5229000034800c4c645400540a5cf4000a08050ed0003f080724390ec00fc1b0c24000c080298702b20c801a39f33800100e2b180014080410b001ba0803c4f5ce80040157e48000e075a24019c,
  0x8004690210b08042080120d008a5c8004039dbc006208f4a00052080070903ede480444f3a2c0076b608c80090081c9ab001b78824e01c474014a021b0804d408003fd01a45080e8080016f080037303e701402a086c0790001148008080025902281480062cf890004008784ff00003080240816e83000108800e08139270000f48088080010d080040f017365002a088338002c0800f29215510803a45e61c00140800c410017248012080fe750005508004089c745000018806008e48f500007880300971b7b0000188024a8a140008a0801f97001ecc80482e4a9c00ea080024101549882a00801d87003e5880bc08178d50017b0800a029814002a08296ed00007880020833547000274802a0817f5f001e10801004ddf000440802cb3000ae88042047b3c0030080083302922482c8082310100009c80e689b5b8001e04c2f400040ac8fc003608beb370000a8800208bad0f00002c800a087a3950001208012,
  0x8b88c01fe373528027c2fffb000280801a350046e0801e029e44009e4379d800280228d800240f86d0005c080078b1403988058080269f011568807408002f90055c081e0080247903f500802408001d3080038b0126890004037950008a080286100063c802a10002d7035478807e08000e9410ab4808cac727c0028080016100ff3c8084085f30300008480141e06ac000a080e1c10003608014910a1801ba82188c00380800d4f2339bc800c08012d1007f64809408397690003fc8054080090721648c805468d0cc051e2bf178013c080022d3d0170803802daa00030033580005256b134003e08000950a82e0804208160c90002ec8004027624002439287400245b17fc004a08003b9006a70801801ad80001c08095b9001248803c08000c508002e70c8af100120811a13003b1c80840800481080059500998500c808002f9081e8480160292680042080057793723c801a,
  0xaf584009c0800593035bec806e036dd000341faf8800e408000f1080033b01eb41009e29c8fc000a08008297aead0802008006fb02d410802828faa000200320200012080011b03571480540844fdd000034805879c374005a22e9f0002608e99bd0000648028436aac011c08007130db70c806c056e1c02a60800551007be880e40fd3d000d20800f251a100480d81296c400040801d6300438c801e588168002c0800209067e408034080013d08002650166c9001a080095902e61c801c083257b000594803e0800139011d508252143b1c001019b48c001e02fc10008c0800fe92c0f38808e080073708b8cc801e03210000c008031c3082f8080ba080098f005c1c811c06693403100803b9f0028bc8086080422303c268800c082753f0002f0800a08000592ec73480563d90f0001e0d7834005e0800aab001548802410f7700030084aea9000030803c0800b8d002ec880aa,
  0x80095f0304a8801c126900001a03a4ec00040805a1f0179dc805c0802e9d0893b4802808015d703f4bc802c4f0f84005a06bc500012080580d00082c80102b57d4015625ddc0002c08de46f000058803c077990004c080006708000a75c18b9003c8f106000a40877b1b0000b8806c0843e010004408066095b24000408002ef00c30c807e40ef9002e405e928016edae454017208356ad000168800857927800169ca914006c08002cf71d95480240806427001e9c8018080564d0008dc801e08173ed000ae0819a08000bf6dc214805241bf68001825bdf8001808748b1000138807208cdcc003208002dd06c1a0807008000c701854080260eb02400160915fcd0000188012080b5ff000e1c80440800d3d0039948072607918001207427c007808000c792ae54815608002bd32864880f01ce59802920801e3d0097748060080011903987c802c090947b00003480ac,
  0x10b62400060801d9905e3e0800e01b6a4004801ab9400227935f0001e09b78400120824ef900009080440b795800d60800c6d04f8fc815e089d72f000020812c080014b011d988270087ea8002e0800a85003b34805608026831064e08030be600000400808333000d808078080076d002e50802408003131493b881b00800ad9001e78808c080025908002830432b1000c2d36c8003c08008e96f79408034069fd8001e01c464000809866c0016082819b0002a080a802d090000608010e701de74801a0b33b0006a080165502d1a480de08004cd0084c080bc406bb804ae080263f01005c800e085202d0002b080a20d32140006080005944480080120804ccd01a87c805208015c11fe258800e0800b6f0088dc804c30a764000c0808675007164804e08007371619d081347f923801120350f401640ba32cd0000048054120ed4001c0804c010042cc802c0800ed10015448006,
  0x29b7d0000e0800fad0ed44c816c08000f10113f4818608003c70a4d908056308fe4007008002ab06d34480de309df8000214f3a400100804b430069b48020081892900029c801c08000c5080033502b23d007a081069f000928800a3d3b0c002a0805135020d9080385e38a00030087e371000080800c19a0c8009a7ea71c056006861400ae0a9d38001e080116900778c800696c0d0007c080016f080044f00cbb90068076f78001608000c77b73d4800e08000430454408030082cff50002e0803a080032b76cdac8036080c4eb0004808014080c575001bb8807c08000113e3b2080d41598980048b319e80064080025900756080303d5900003c0801fb502f6e880980897465000038803c080164f0d316080340803a1f002d4880127f809c003202f3b00078070f0000880800257085fb0806008019ed03e97080500822bef0000d08078083ceb10004a081205916a00190083cabd0000c081aa,
  0x3ccd9c003c1bc0dc0010061a7c006608677ad000078802004ef68003c0801c13001760803c08051a1004408801e021904001001e714002a080047f00421883c8080cdd900033882e6081394f002f1c813e0808015000660803c0765a8020a08028130c7fec80540ce5d400140802f0b000af4802408f38b1000014802a47964800120804cf100094c80e4080d6bd0002748042080042d5bfe688012922c04001e087d141000058801c706b60002608005110311fc807c0222fc0044080089b04991c800c081400b001364801e46ed000028069ed0017a08068090015cc802c08131150000d480640802a2500ba0c801201ccf800502b00280034180000b25b2108008081a95700166080340800d8b022fc880b403063000c6080666100024c80200808eab00214c806c0f89a402a408071c90004a4802c08009770e878c8088037bb402480803457006e44802408006476f39dc806a,
  0x8001b7021c6c80f808001b1019ebc80a2080040f0f980080180801f0f05edb080100274500042045ccc00680808f3f004244817808001391d0394807808000b30a887c867ea0f080003e0801af316c25c803008006d900e51c806c06485c001c0308ac00360e2638003008a8b80014080035b4c52208034080037701e558804408009050136f080540800b89051e088036080002b08001f36205dd00543e3d140016085fd5f0000d8804208062db000a14800c08421cf00015c8008033ff40090c45c7c00820296e8000e081467b00031481c623013002f60a1914001c035cac00500e874400180810cd5000164808a029d880054a3efe0001c26bab802000802aeb095c4880fa09686400aa08008cb048b60808203a8e40044132a3c003410000496488c48012080c2e3002d488020085c87f0001e8805a0ba304001c08210f10001bc804e08122c9003fc08002,
  0x5247e800283a1628007808021c714abb8805006ac48001c9e6cd0002008022f70427708022080210d004914801abd2798001c8d5700005608005e71b2b9c8046080446f011268801a080031d128eb480d6bbf7b800cc080035b1ce450805601be240004080064d004c14802c0815fa100020c804619dcb800d2080392500045c8122088a10f000110868209741c001e08018fd00b97080500883c5100007080283c8fa00002051964002a08004cd02667880063bdc040004082e3a9000264806c0800233041f6480200346f40010b3d804001a4dd4b800100250080002033434000c0818f25001afc8004cf1bb400b608027a7002a088028080076d11dac8801408859e50000a080d0080018d1ff50080600801a7d116f40801e05856c001e08017771096c8804415b240003a7d9844001208016bd000c48803e6760c4001c08040430003b48060,
  0x32090001f231988c02920805e210061f88098080135d000da8804c080013301cb908018028200001208011fb0114cc803c13a0c4009e080585b02ed9882401a5738012c16e230004c08001df03946880a802b24800027b6ac4001c08006b9015bdc80780804b250017c4801808027c500249c80020276e8000608008dd034c24800a0804813016a58809006d57800380801003001c48807014233800aa01d7ac01200814b010002e4812a1b0e70017c0325d800600800047080024b05a36902400838497000488801208038c90021dc8004073224002608003f500776080fa08010c90b6d3c801e0800511004bf0801e080a651000ce4805a08214970003c0805a0810c87000744804e088da7b0000908068028de0000a0814731000b348038208bbc00220800a490017b8814a2299ec01e204288000f4084d9e100031880f60800a7f271c2c81ac08001af080032b01d05d020a0803ee100dc40809c,
  0x8000c108000fb017ab1005e0c9834001e08002410800655008dd9005408038e10576f0805a080687100045c80bc080041b0639d481bc080017f057a548036086596b000080805e061f1400d2080073700c72080260801fa5005dac804604cba8008668038404c80800b1100ab44804608073bd0004e080240486d8006208009ad0360f480661180a800040aaac000f62d36e4001a0801c2b0757608040088725900006080a837b570002619b374007030b70c007a081370002e02d6cc00e6217ca801900801d7b00b47880020c64cc0048080103f2200dc801c5424cc00320800e870011988132080980b00a3dc83cc03f37c02560800f2900f9308032b58244003405fc940020390acc0052080da0f000c6080680800edb20e910806608189a10002bc801c080006d0fda948006160980000602a864000cd9c914002a0803457002e38804209144f900003c80c2,
  0x82939f00006c801e08006070cfbb8800e60fc4c00d813b88c001c080108745dfa4800c08001f302a45c804a084c9800180800ab53e4a888010089208000c080093500c3f0802c02ab0800a80c47080030091e3800180a7c18003c1a35400010081ebe70001e080620ebe94002e065a00002c080c86b003308801e058eac002e0801c81000b70808002e430000c0c3908007e080019102bbec80ae2071600330466f4000d008127850016e0805c0831aa50000c8848c0d373000540a8658002231dcac001208000490972c080303f43e00018080305b002250800c080065300ac3880120801e4f00135c804205b110002008000b50153108046040e84000c08016cf0009cc802a080195103a4e8801243ab2c001a22ebe000422a4e4c004055074c00140837de900005c80249f028c001008003133c24cc800e,
  0x800025177d38827c089a54d000060807403b768004864df68001008019990101e8800208e91e5000014800c08012b300262c805a081466b0000f8802a1037740018028ad4007e125de8008810ef78011008002f502057880be0802cb702dc5480020801993006008808a9e837c004c062cf4001817e1f404b883d40c0022083ba8f0000488164080039700f050806408001f700f708805a0800a990674948078bcec74006e08fd04f0000288052360ffc00061a50c8001a0851c7300007c807808002f9026fb480120801c8d00815080280aa22000140f46e80012a65bbc000a080064122470080621ed09c00ba23f138013c08001f324b67080da0800a7f00386c8028085c80300009c803c08002650b7474801e0803ea100ea18805422995001f202da8c051602c460006209d79c0040080f79f001314806e01dbc0001208004b13f46f480ac,
  0xc8e98c0012080051101d8e081380c327000601c0890010805f8e0005608b4fa30000648306433b8800cc19db9000109746700024080001d138468800e08a9c4000a19b7080012080cd1500066c802a0800dcd21a1408108080042d00a8908014080037100bac88004080007f08000f1040501006046a7c0000c0804fbb0053e8801e5b287c0002081db1f001618803a04167c001873a5a4000e094798002208011d702ccdc81e80825fb100042482bc08012d103447c803602457000e0083739700077080040800d81122bf88026080011b13ce14800c0ab44c003a0db6f0004408010af022868801e1ccb1c008202db88005a08012fd0020c48078080472f004d64802a080064902841083d208014b71e306c80387b6c64007826719c000aae53880024080a079002df0802a080154109065480260800ad901351080d6080015b08002b301f70500e6082e83b0001788040,
  0x8717830001e0820c0b1ba80006084b51d00010480040bb5fc003808fd2c00220e0040008c0800557489578807208000df060a3c80340801c9900102c8078082089f00030c80c246235800600801c33002648806c082070008208202810000fc80e0335044000c029d2c004e10a198000a5f13cc002a0eded0000808107d1000da0802e373164001808002a101671c820a08004bd1d8d4082840800bf50537088354109550010808000a3d59e808042046d84005462d97c00d008008bd009b7c801aa15280004008000c11683008006080821f0023ac808604ed5800462b29e4001e0800d010089a080208bf16000100810a6f0012c0803008176890020a0803c0806fb5001c38800c3e3190002c02ccd80018083eaaf0005d8804602e74c0096080386500063080a20800191080069d008ebd00020350c80246081435d0002cc80ba3e5fa80022,
  0x8009fd001ca480660800eb9004320819803aad0005608035a10024dc80420800397007f40804c033d38000e0800d3d75debc804023934c004a145c28002a080421f000364807608025e1067968800c08005ab04872080543de198000208138c7000f8c8030080006d8961ac8060060c440006037c580046080873500d9bc806e080004908004e1048761000c0821d5b0000f88024080011b01088080840800c8301425880940831b47000990800c0801433006d388186080065540a0c48176045bc0048c08027b301a04882020803dc9007c8c8014080246b00c04c80240800257080042d00bb7d0082080134918ba308006080b52d001974801a080055105d110801e0800cb500c9a4801c0507cc000c0815ba10026348014080e16d0002e4802a8d1388001208000c1025c4c80180849c5d00007c802e080026b0151f880200801bd10069b88052080562302028c80540801df900e91c80420800b290675a8801410000496e3f8080ee43f08c00b401df7c040e,
  0x8002a10800761006ded024c0805e1b009a8c8192082e97500007880c60800de700240c802a080310900052880860c305d3000004801c080af27002754800808035e700071c805a0801a05000e60802aad45a40066081b65500034080960201a4004c08091990042548020087cdc004e2175a0001e404674001c85626c002008047fb00150480480c7054003402bf2c003c08005a700450c800810fb04000c080134919c5148226080033b01e3a8811608bbd4038e08005c9005ac0826c86ca38003c0804c7f000650802e080011500dd3480844a26bc005008430550001cc8016080051746b9c0804e080737f001554801208072d9002100806ed3094c0034080036d01737c806e08032cf00316080180800647004c3080060800a9f0a48e4800408978ad0000e48128080139100779c800a3ac48800180800cb50045a8803803e1e8000408003a90146d08044080011b08001f3012239004810238802f274ae1c0414,
  0x80244d00064480960801aad032b5880307bba3800d608005f30235bc8162109548036008010b1020ce881c8082bd6b0000d8802a083ddf300003c805a08001a359c40080ea0966d6900000c821205af680010c9c138005c043750001e08010bb07a674800c080010d3d5cc4801802d4f4001e09be39500001080160800191014604808a0714f000b6c035b4001e063178005e083a2a7000144804e736ad0003c06faf8004408ef30033c1525d801ea0845787000054800613f45800240800509679710803c0884c2f000078800e02bf4c009610cc30010008006f714163080300808eab0012f080740803299022078802e0801e3d00ab54801e02b6b0005001ab30007c082245d00049880b408000fb050df0819e1a88cc005a08001eb0660008014080f2db000358800608001f701975c804c08017bf000bf480020800977036910801e0804723005b84806c0d4cec01cc,
  0xb26440003c0801d1b000a388026b760c40004094654900000c8038059114000a080cfef003750804808014e72ce4a0800c08000c50416888090080dd69000e58803e0804087020d148082080038f0098588036080750700bea4803601d2b0000c0ddfb8003e07836401a20805dd7003138801210fc4400240d989c00600811a55004074801408d086b0000148012080014b01d00080420801147002144802e364f20006e080022300a24481260805aa1012b1885b80422a8000c080148d0032f08022080ed8b000fe4804221acc80020084cd1b000068803c0801505056d7080460800a81dddf3c803e080a4d1001e98801c0801d75003030806e35af2c00be371898001e04022400120800c89227568809e08047b103625c807c0334bc003e08004eb02dab8805ed9a5ec003c0800fd10d52ac802c09c364001c08002e7057d14801208003a100a620801808000a708002ef0280b100140204c8005a,
  0x8012cd063958802208001f301adb4801e488388002a0557ac005a0806dc3003ff08054084b8800023b2c0c001c082ee400780829eed00024c803c0800137080015100caed000c0800dc9002724801e08014b102c3d0801e5406b4000e0ed6f8022e04db1c00be0802e0d00066080b008008e100e78081e4080015b08002c5016459001202a51c008a0800d81410b8082940800ae50ea7f8803e0b836c011208f7d80060080016102eba8803202473400120f61f00010080120d001dd0802408001cf08004e100b56900aa6ef8ac006408003970c4914806c08001eb0266ac804a78c380007e4607fc009c3ecfd401f851c2e40036612070001008b2300002b724ec0052366dc80078b75aa8007a08034e1018e6c80060800581010dd8801c0cff00003809d7ff5000010801c53e21800140801d21002890829440e9e802760801e170007dc81ae,
  0xb2d5fc007822e194007c0807a2700068480c8080cbd700032c818a02d588004e083787d000654805a1b9d380008567fc800180809ca30022e8801608006df01eb34800e080044f0276e080180802cad0006b0802e08d6f8100005480d20800a81001e3081f8080a7b900498081380802bf30045f082c4cfdc380030080475d0008e8805a080049d0753b480140837a6b0003ac8036085ec9d0000e08006080065b0334b480944a616c004a080014b0b4328804e08014e701543c80484b9e2c004c08024b500c66c8050a121d4000a03b2200020173fe000402aa7a00072381bc4017c08006d90118c48106062d18009608010bb0030fc80320809995004fd8815c03239001742d6ec80012090307f00003480042f2224003009a704017024a4bc02a00712dc01560814905003650801601c11c002408000bf080015b026afd0008093ae3300002c8006080085f00dfa08054,
  0x802d9d0b921c802203c6c0051e24686c02bc0800e9b4e615c801236f46800d4080468d001b40803a50cd84002408000c1027edc80181e555c002a08001cd00b58080120eba7c001a0a38f8003c3a157000a208024170daad481200428cc00366d67c0008a08016391863ac800a08086f50008e8801808058ab00136880081eff9800300809c35001d388004bc03100006080006b08006470266c500a8042dbc007e0800fa300565880420801b2300f384803201c430008a0800239013e74822c57bc7c01ca0802f4b005f30802a71d5bc002e034800000c0800b031e9018807e080fa3f00219c8266a134a003a20df38400107e85a4006e0809ba7000220800c080035f08005e700a9890012092995500002c8010080fd1900240c804e3dd568003c9a2e10003008005177091d0800e08010f334bb6c80040a55ac0002080098f062e5880160801a2f003e4c805c,
  0x232e1800860b2bac011e081468d0005a08080080045d02c5a080042dcf78005a7ed5fc00480810edd00015c809e080ef27000a888028092f5800fc027f3000e0d93f7001ae7a1c0c017608005270055b88012b4a1cc000429975400380206fc002a306e18006c080881f00050080721116440004336cfc000e1356b8007e0229f4003617f7100082036d2c03960800061080043f06e8210186088aa3f00003c80080b94ee300000480ca0257100054090fe4300001880b028c058000c67c150000c08001d30e7ff8802e080151f16533c800c0d8e34003c125f64006e032b70002808000bf50dba0808008003fb05f1e080dc42f1f8000e08005d50071a480183bd23c001e01e9e0005402666800060f73ac000608079d500c3e0801808002dd047f5080ac0801df901d178803c0800133030660806e,
  0x157f8400a201c8c80064970110007407f9d8000a194f7c026c08006d3ae6364815a08038350455b880063e817c00c8ae4174001608000970984c0800c080044518c4f8804a02d874002a080185504c7c0802a080013304016c81ae02811000ba02b2fc006808093b30008e4812408002bd084c0c80c8080faed000134808a080ad5d009f208076749f6400080805dfd006c1c80161feca801040800ffb00acd080760804b65008874800608005175c3e0884b8323b28000a0851a33000174808a1af2200032081c58300017c80a008002a14c575c80861864f00042080083f016634801e0db010003a05ba9400180800b3f004a7c80660800061055ec0801a0816ff9000104803c0800cb96ed2b48018080071f009aac8090d7796400240802a8302ad0480ee3211e000480800977003270802c0803fd3000d288040080065300da58801a0827ccb00014c800608098050002788088,
  0xd13b400542bc77400ba0801271000fe081185d1950011a045204011a08202c70000a8809801b518011808248f5000a088068082661b0000f880060222d400220800907013458800208017b302f7ec80b40a436c000aa3b8580068480fc800d80867bcd0000c8817e8c8f2c00660b3b8001943fe58800ac08009a9678900802603f964006a080094d00a0e080320802333003a2480460811b81002bb08042025a1c002608009232160e0803c08454800220801b83001c2c80320805e2100070083a008000533f8040824808001191deb50800408010e70d5648801e023bd4001a0800f6b004ec8812c082a3df0002e080ee081cce70000e480084697cc009408001e708004190109d501940eb72c003a1266f0002016bad0001208003fd080043f0037dd003605d5e0000a1e7dc40060074e1400540804159027b048006080bd9d000258801e4d18f40140,
  0x1ac1401aa080095f4b79408064085188002a08017230075248006080d76b0004088084163050000c07dec800780800281c52578839862e8f8010201ac84005ea91ce8005434f7d0001e080551b000c3c802aa57da000500dfac0001c080006b85db68815e0801d63119e4c80885f1984002c07c39c00280d691400142ab2e4000a082b6930001388014b8a21000525add040008080156b00c2b48010080029302748c807e0dec60008a0bf754003c0802f29000594803808055a90007fc8028c7a4e401b80803bad00470c80640801e4f000f9c800e0805c7d0034c0803608000df010a9c8024080fc7900490480fc05201c00283af32c00081d556400400809f8f006b04809c3f43440084080022d202d1c82640528540050482f8c0048029174004c08dd8d900003c800c0800df35fb25480f6506ca00032,
  0x800337363a58809481ec40034a0623cc0166080001d1931a0802a0800db70177b4801204906802640801db30041a080c20275bc00fa080036d40c36881bc08071510104d0801a07634c001e0457c000180d3df0005408046a902b508800a0801505171b048014080078d1133448016080009d0800161060f01001a080051b54cd24806c080483d001d14802e999df80006085c9350000b480264160c000360807fed003e5c801615994800260801d7b000e54801e08b3cb1000020803428063801f808044f90009488048046c08006c079da001ee08070e5000524824a08008cb010d70802a21cc6c00b40809d3100990c80327d9fb000300a0fcb3000010801e0804d650048648064080300d086cc480140fc1e4006a08000710aef90804a2cbb5c00dc14657400a40528ac00be080a4cb001e60802a95a324001a26aa48001e063664007801ffcc00cc,
  0x31abb801300a0308004e801f9c00485318f40012080058f08d2e882782090f8020e093cfc016a080010d0800151023a29007008132f7000288801460d490002e08000b5034ee4805609e29ff000008800a0c0edc00e408013570654cc81ca08000530a96788030080074b0e5708805202e824001808002570091ec801e0802a550d9818801408010a501ba4080125ddef4003c090cc5700001c801c100008b396084809008416b900051c802c08012290b213c80d20a2d1003ae0800dd505c6fc80120803277015af080222c39ac0066082b41500084080720a8e7c000612357002481b254002f22093ac00248d2a6c001832fc0400260803a130044988064080885100069080182fd2a00054153558002a080425b02d5dc801208000e902ca00801406f9680004080005334c35080080803d0d0058c080940803e8700d6f88038081818003c0624700024,
  0x80137b00a9d4807808bcbdb00006c80260801d4b106030802a2256440016080013d0114f080145dbf78000608001a3039a1c80ae0556a0004c08014e7000ca88026081b7c7000254802434816c00220801c5504d190800e080015b0800283045ff5000a01c08000247584a8005408134ff003f90801408006d30213f8809c080438b0035508042080034708bb4c800a0801ca300082880380840f3f0003e8805e07bb640024099174001e7a0d7800d4080089b002540800c0338f8001e0802c81000b148006080025fdc32a0802a9aac8c009c0939c4021c0aa07404c834b794001608041f902d06080080801e49001570803408003d7011c588030053fb800240806713000e408006080f863000414809c556e3c001412fd0400181668ac005a080690100b710808aadb514001c08001d300e13c801e0810799000f788012088ea9b00006c800208e6c000402127c0002c,
  0xb8330004e0801d230d7224802a08011830b1bc0800a080481d000bf480aa080064d008cc8801c0800fef0b06a08002029644000a1223e800080800eed001b88805206b79c00120804165015750803e08006f1006284801c08010b1003564808c08042cb01454c8010080bff300039c80c604717800420800053080023b062e750014080f463000ed4805208001194f6398800206d8ec009408002f51b9f54809e08003a108c9008060080004f7e6740800619a6cc0090091dec02b29b23d000300a26d002d603e84c01a4bd17a400f6055b10001008000291e5370801812f420002c0c39c80022aa004c00080800115080011910fd9d001c845124001e080221b081f00800609c7bc0014b7d8140040080015101e864803e01f3100046a84ddc010808007db027e4c801408260c007c1b90fc000e0801d9f006548803a04eb4c00e45fa87c06a8,
  0x80392500059880480812365003938801802ec580108882cb80046096143b00000c80f6a0341002521d14bc006e0804cf3000ef0801c1046b803b4080a3f100423080de057d8c00fc07016400020adfa8b000008806a5d7f14000e089d6c1000038806c0804ffd01ab908024080b9ef001958801e080582d0002b4802408243050000c4801208014a1003d6080420453a4000c8990a4002258ecc0000ea2f914004208001910b7260806c08004c7013a0880120210d40034249f9c007466cd0c000c087cd9b000154800408011d700d2e4806e080017f01581880822cd93c00c60202c802121bc38c001e0afa9800060c58fc00460caf5000367b1f4401fa0811791000830801e08002e715afc4803cab2a8c000a0804aef017d48801a085f61100002c80941319dc0026080096b50500080e4a375a8002e0a7364700000c8416,
  0x8145b700037880020995bc003c08aa6400060800f6b0049c0800a04482c00360261c00042086093d00003c801808001b1167fdc80906870e400180a5c52300000c8044080128f06a66c8076080010d03223880062672340008083de4300023c8012080f7bd000c588034a5af20000ca9e55800304ac95800120818569000834800c74ae7c003808019150ebc9c805a08000f108001010109d9002208007270dffa4801208020ef000d2080c60e2e5400360a03f800660800e350275dc80320f5e5803be08094a500084c80023d4ba8004608003f502325c8030080727f006e7c800c33215400305006ac0326abbea8002a07d1f4000a08043f900bd60802a08012d10016ec817a08012b9006f1880bc054220000608252df0000ec804202e13000d6080004f5ff7fc800608535210000788002065ddc006a0b4e40005401a3b800120802d65014ab4803e,
  0x1ea9e800460802e7f017d0c80b668f8d0006608001af44c714808a0801d63003d9081b6040c6c003408000d303096c800810a05c002803a284001a4bbb780120c403e8001e080538300f98c803a080009702104880900800c610339188006080036d00425480a2081f07f0001c880240800d87144de0800c0801fbb02b72880720805ca700032481040f4fcc0492080036d108c88800a08013430031d48038543e54005e085f8e70000d880060806e89003b4c80120819495000c48804224a9bc000ed19f38001e08036310089ec80180378dc0016a7b83000305b70d0000608ce1a7000024800e08006170096e880100823f63000fd8802408009d900792081627080e4002008001a5011fbc8004571a1c00143e0b24004608054d100d0e0803608003b3cf735c81d0117ba4003408018f50018e4873a0800335004be8800626a5d4002a0813a41002c78800a0800dbd0028a4801e,
  0x8089b90089f880120804d5900120480600803607009584800a0802abb001ec0829c090c38001c08001c902e9508018081e90d000420804a089703300003480240800e59007bec801001b9cc0008085b84100011c805e064908001403e2f0006a080043f08004bd0058bd002408092f30002f480902097b400aa08004250bfba080f624db7401b40b976c031e07b330006e2b2b5c00185e20ac001e080b2150029788010069c78000e97dc5c002e0a0590003202157400100804c99003384801a0803263003bd880580800065027648800c081392d00069080540f6df8038004f3a8007c39c81000900800f7f4ae830805c121088001663d76400560802d9d046660805a0bbf9c00160805aa1017700800c080348b00b7a880060891e9b0000cc802c08091f3001d2c802e3b87b80086083959b00007485440c6d2c000c080063d00399c80025a53d80018,
  0xed05c00180378940064080062f4af24480a808000c50157d4808609d0a000880800a67002a30809e0cc71c0090080c371006d6487744f3d3c005a086a8310000c8809a080028300735c803208110d7001880803c0d04c8002202e8cc000208002d7069dc080160801ba700b04c80060800943025758800e3ba0d4002e08003c706f1b0801e053934000608001b7082ff8807e0804d6b026994803e08002a10613d0801008013c300783080421028ac00901ecdec002c0817b0f00205c800c0803d330004f4801c10fa4c004e0806887000258808408005cf02c1c0809c080135d000e2881100804ea100c8788072109e9400d088a1540032080003d78b30085b6a04bbc00120326d00008035020001e0806fcb00044c805203d9800074085a707000268801e08168fd001364800c080195b00373c80341a4894003c366fcc009c0818f6b0018fc800c114f54006e,
  0x80022308005cf012265000e0528980076080013906dee48032080b867000b98801c01d1f0003e98e6dc0042080bd19002cf0800c08000296a42a8805a32a08c00b210c320000208187ed0001048052080089b00220880c610000e5086de4802608004bd3ec1e080180800ed10020f08070080b5af001d7081a403bbf802de081a77d001f948460562bb40020bd7bbc006c0c7dc350000048036080215907f8b8802808006550048488014183d30000c82e6b8002808026dd00352880560798ec001201bce8002208010c10011ac8006083868d000048800e031dcc005a01ac38003a06d614002c0802fdd00186480ae08044ad04c9d080040ca8a80038089e7800220aa29ff00000c80b4084cbef0000548096080159100b100800203536c0076080031d0afdd080260802eb707858c800c60ca04003a08011f501e8e8801e08000533a38248018087e16900009c80242aabfc0008,
  0x8006df095138806c080808d00113080840801b2300170880e40831d6f0000a0800a0800ef902ec5c8002080137b19e3e880060800551008fa48022080041b080043f005539000c11232000ba08006470a97f4806809032c00c4081208b0008ac80120233d0007e0882e401ac0818dcd0000ec82a60db7900054080619300068883308dd538003408001f300ac20806c08006c5007a5880260806e7500bf9c807008001af080087100b3c5005008030a30025e4801c211cec000c0803b7b03b31c80784d9ff4000c08001f700a824c00c08004c1081a14805a08051e3011a18803829cbd80012080c89300022c800608011d10ffea8801c6bd30000d408019c70097a880220800fbb011cdc8090080028d00b57480420b0f70009648206403380a2b9c001c0801fa5002544806e080023906dc4080f00802e0700136083fa080154908e2e4802c0f4e04000c09b313700001c800a080044904600880860805f9500052c8016100000d7251f0801e,
  0xfa02c01a00802aeb01fdfc80240800f3100172c80940801b41016e9c836208d8b0f0000408082080048105d5f48038087763b0000c48036045be000100811cdb0039c080420800623262884805c024e2c0088080289f01d43c807e09feb8010a1a543c001808001e701f444803c951df4000a373f68001422b100001e3b2d84004602f538003830efa8016c1736100056080006d08000b520231d000a080010d0a2f30807a54d4240028080002b084a748024080139f00f8c48278146b1c008201a6d0017a0817fb3001134828a0d0498002e536a5400ae1f4010010a150c8c004c6ca05c000c0805227000d448012080c5a70006188020,
]

theorem S0 : RSFrame.seg 52999621000000 52999621997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104000015515501145505151140105155114154555145554511145550540515145154105441454415055550504555140115114045515104145105505154515115555400551555114150545504101155415505155441155114540055114154515145554415155510144551405145541545115155154504545554505014504105514115155500145154555155154545155554145554445555155555514044555545105555455155555555544555555515155555555545555545505555555555555555545155555155555555555555551515555555555555555555555555555555555154555555555555545551555555155555555554515545555115555555555555555555555555555555555554555155555555555555555555555555555555555555555555555555555555545555115555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999620991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52999621000000 52999622000000 52999621997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104000015515501145505151140105155114154555145554511145550540515145154105441454415055550504555140115114045515104145105505154515115555400551555114150545504101155415505155441155114540055114154515145554415155510144551405145541545115155154504545554505014504105514115155500145154555155154545155554145554445555155555514044555545105555455155555555544555555515155555555545555545505555555555555555545155555155555555555555551515555555555555555555555555555555555154555555555555545551555555155555555554515545555115555555555555555555555555555555555554555155555555555555555555555555555555555555555555555555555555545555115555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999621 * 1000000 ≤ n → n < 52999622 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999621000000 52999620991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999621 <= b) (hhi : b < 52999622) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999621 52999622 RSData.cov b hb hlo hhi
