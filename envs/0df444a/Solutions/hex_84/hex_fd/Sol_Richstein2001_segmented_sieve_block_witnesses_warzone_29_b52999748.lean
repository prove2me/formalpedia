-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999748
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:07.082994+00:00
-- url     : https://prove2.me/submissions/c511e910-bca7-4abb-b1b9-8d53201187e7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999748. Every even n in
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
  0x801b9d006f3c80ba047220000c073818006c0348f0001233b3c400ba081392d000648800808005db2cd3688010a8d4580002080035f0124e48048081e257000be4803c08002951ac6fc804608036af00063080260e752c00340815aed002ed48066080019908004a3013f51007e44de6400da08909df0000e0809a141bf400421b8508004244a11400187d073c000c080058f19df3480500803feb0313e4803a100007f041928834e760a1c043e1675b000325b52d400180800905002ec48004080534b02da44803820281400220712200024080f941002ef8802444859000200800e57026ab08042080678500151c80040805123019a04800608003fb0ad568803c157e000002080077301912c801896f7040024080026508004cd012d7d001c5e137c004203091800080804e2b002f48808808000e5aeaf08807a0e1c4400043bf28c0032080368b0011489628,
  0x498c0005c0800aed003c28803408003f529d2a0800205a97c014e5fdd80001e04adcc001e03157800200804ffd0013d8801e0760840028080004308000d307335d00f00800755060a2c81fe0ced60041a08052a5001af48014080013d278ecc800c02359c00120800277021728803008ddb8002237419c003008077590002948048080919d00b754816a041c6000a8080017f014090800a08014590050c4800808000954782a480300800647016f7c8040081d965000c248050381a3c00640a2e1c000c080081501875c806c08023350251dc805c0de17c007e08002cf0a1e0080ac0800a990ce1d8800808011054e9968803c145be0002a0800a7b00155c80160800757029fa0802c0363b8008e0838ec003e679af000161c3a4c008c08039bb002d2c8046145fe00050080112d003a408216080036d255bbc85460802c93006418806008012fd001078804002a16800ba,
  0x143d20001801d810006401d8c800180800097027108805a081df1d00008480500806df7004dfc8058081125d00533483900801a11001e0c815c08a95c100003c80180800fef114cb4804a080150b0015c8803616f0240012084cf5700039880e408000d302ba80804c1b87d8001a080065b0dac8c8096080009d03f7288030024fe8003608004cd00334c8060080023b01c9cc80d20285e800060c716c0096081594d0000e0800606f7ac00a29d9f10000a0802bc0002080080f0074f8809c5cc380007008001b10e1ea0807e080013d00c1ec80540800071080008b21669d002008782150000ec80101a4a8c02d8080082900419c823a087028500009880183a29c800a61c1b5c001e0a8b4000ec0800233043df8807e080316d0609dc803c0800b0301eba4804808004fd0180a480fc5855a4001c08005b3008514804448f56c00049018b4001e080018d00c0d880062ec674004e,
  0x80629b000ac08048349a90019002481001e8215e4000402507400006021c0c00020800ddb189e30800a080ac2700021c80020809fb3000878805a78883400fc0806e330002a4809a01ec480072084b94003e9a2f98012608006cd003b848402314bb800580801fd30355388006089de65000024800603a44000140804a870039b8809008004d50415d88052033e64009008016cf07b954801a08013f9002300802808000bf9abc3080141c36a8001e068ca4004608019a304e840801208a3a8d000084812c4607dc018c080586f01c46481be080c4eb0005f0801c0800449492cd8801807fed8006e08004bd011c848016080032b011dc08060080026b011580804e70c14c0140081de790001948136cb8758029402f5500020afdb1000a20535cc003008046d5002774805a06ee8800400800ce30c7848801e4e0e64005007ca6c001e,
  0x28fb000020810a6f00413c802a082be7900024880e41f2d90059a0c1c90f0000048010083567d0007bc80720b08f8000e0800e3b00536c800608035ef002a108022080016104dd2480489a8a44000c0801115001df48038097a2f900002c80340800e1d002c4c80f008016eb03ed3c80f208003b90800449005ff90016082e48f0006e4801e080143b0136e08012a5510c002408002b30755dc800266bed0007005739000200801b83104e90804e08b921b00001c80ba235900002a08005bf03460c80700800ed120346c845c080035901b21c806048d02c024e480ef800d2080179b011b64805828e1d4001a08036e30164f0804808003cb08004c10083e1004e273854000608012cd001b988010080d8a10054d88026077d8c00160801cc904cfe08080080151f14c360800c080023b8888088022080b8190040bc803208005297788e0801802f930003c82e208011e0806e9f002fac8018080c8e3001e6c8006080022d08448080e0,
  0x801871114db8801808002690545788012080079d04e3f4801e2d9da8001272e794000408093e500024c8006664aa001800803d3f013260802408016db0957d880360803e87000864801e01c050006c1e9498004e02d4bc0056025bd0002828ecc0003008029f30154e08146080114506e4d480340807087001fa4802a08002bd03d968813808170e10006d882ac10000670f3c3084bc080001d080008b0abd394002080bbb10007fc80120800d3f112c90801e0800125060a7c80220800bdd0043b0801a7b87ac003c080357b00094c803a973cb001042deed8001608000ad02a15c8044080250704f2c480100800db700386480bc0c010400660838fbf000770804c08002ab007f0880140807d4d007c108030080a3550023b0800608b7aa300004c80461427e8000e0d11f40088080e6ef0001ec800e0816e430001f0800602774c007c4021ec007a0802be7000f28802a0807f6300208c8118080539f001a648132,
  0x1d3afc000608001e70598b080787bfd200006374d2400063fcbb800120804541000954802a080040f0087f0800c01bd08000c8ad62000781b2c10005a0800049612c0c82a208058d300030880426aa924001039bebc000c08022bd0019ec803e08024fb007e80808208529c006c08325c900096c809ed56d58001608078250111cc808acf7128002c1cdd7000f42a1b4800020a125d300001480120f5cc00082026e8c000e080010f080011b02cb6100160809355001e84801204d3d0003008009a9035250803202c704016c788b8c054e08042cb036428805a4dc6cc002a0800833002e70804c0997c800120f8c040078291aa400920802bfd016ac081687bddf00028d9b8a0002c0323f800180dac680028836a180024082e75d00030080380b8e50001808004a9003560800418d5d80038,
  0x6bd39000240808a850001f8801e080238302bd64807e080044f014cd0819a08004bd26a0d484b409d285900000c809081f47400181246ec00060800da300b4d8800c080118104b000812e083e32100007c80d248640000100d20600020b1f620003008011c3056240806447bb1801b80803ae5006878802a03e594001e0800aa91e7a08808a6e9b84002a08002ab67d090802208023e3006624804acde6980018080095f2c2648802408001330423408016080420501253480a20811f510001b080320805ebb00e7bc8006080018504fbe0802a086ab9d0000648094083e31b00008480de0800493003c788030080059926182880660802089118a6480e0080010f9d370c8186080a9fd00035080e40800ce30a20b8804e08004a9010bbc803a080163301705880de03a0d4003c9aa93400f2080534b010dc083b4080288106123880040803901014d30802c08092c5000298800c0801d7d1c39a08046080010d086fc48096080051b0658388066,
  0xa582500030080202700081080180806ee30075008006082f01b000aec802001b54400281800005080003579e30d0012bbadc0003607d61c00240810159000eac804808003a102ec5c800c07f2fc00507e81f4000a0871365000090801a0800e27017fcc805e08001a502c34080c01b09c000780804043007230800629ad7400c80800301198a84800a08012c100f1e0803e083adb70002b480d202e300026a0aa2e4005a04b1b800280800137096708803e072d7c048008bd1b100001c81c2085468003a08193fd00015c802a0800ad984a4a0800681027c003208001a5055910801c02f02800180800011338dd8801e086f7f9000114800299cfe8000a080123101341c805a191e8000423e943c00980c07ac005a4780a8002e20793c0002080033707c538803c03fd400016020fac001208caf0000c08003e5006618801a080159133d2d4800a,
  0x80360700be74801808045ef0471cc8008c61d6c002204126800ba0802dc5044a0c80326ab0800004080142f01dfb8806e08046810005a4803603d6f0000608004a9383c148046080022d08a258804e0802e2d00a2cc80200801d89000bec8012c059d800480804c990106e8807e5173040052039948000c080116908cd30801e080fb2f001074803208007d308008530025f1000408016250cd15880320802a5500322c802a0253f00022080043f003d74801e089ec59000030802c080343700ce3880cc08000431edb8080481b1b70000a4f6d1c002c08de84000c08054fd0003ac80b48a1dbc004e7ce89805f408003a100ae80818c080041b070a688022080d7db00474c802ada4ed00062046f0400b403d9ac004606a69800126c0b4c00542e893c0038080a649002e7c80040bfa84007e08626800320813bc100010480660b819800e408006cd00c9e08028,
  0xb25d000120802f6f00057480063a6940001e8dc1640036034808001e0555ac0064929bec001e0803d370003d880d208009056a059c801a02f780000c044818001e08007f700698c805436e3bc000a08004810047708008068ea0001c020c8800320805683000b2c81180800139085ee4878e404af8014e0814801000b94807412f68c00044e4dac00140b062c00900800a6f1f172c801c0805d4100218480121366c800240800d856dad0080140c3f88000a0800e7d004be4803808017f500a834803c080153715e99c804628eab0004e0629f4006e32cd38005a3d0dbc0034080a175005d84801207126800180a6cf800201e9ea80024080b3cb001220804608002b32b0674804a1438c0006a0800259188bd480120301c8000c0802573000a5081a604ef64019608004430275588002082293300010486ac,
  0x22d01c002c0800c6d009b4480761a5b780002337cc4007e0c573801f203002c000c02bc64003a635058000c06171000182a9840000e08237c002809b31bb00000c80242f7f84001808020b9038ae480380800685002914829201e4c80212080166f0b6a648052081a30900018080360801df501a19c802412a134002c134fec0028159e64005a0805c7502db7081d6142cdc012608021e50024088264080e747000cb0800a0802875002e148006080011b080013d02f0d1000808ce215000080806493cbe8009016a0280008cfcf380004282780002c083abef00005880dc0801d69034fb0800601bb04001e080004708001911cb4c900a80433f80008022cb800360c052400065a4150000c3d36a800c6081ab4f0001f4810c08021c10089dc83cc0bc55c03f685a7300018080050b027360801adb0ebc001e,
  0x929fef00002483ae08000bf0800191022a89000c97c2c00354039e5800a8964968003208017a5007cac800c080040f02441c80100800dff001cd4808a0801e011721e8801a08001330f41e4805a080071f31ab3080422b5dcc006409af740008080654d0004348084080f4630022c4804007314c002c080028d02d0ac802a058de0001208018d900e53c801e8b4740002a080011912981480a8080295d037cfc803c26d974000a682fb0007a08759a1000064804815c2540030080207d0015a4801e04b190000408013d5007db8804a0804111002284802a0800ffb0449808054086f6800064c77dc008a0f8cf80034080024b15b2b080260217c4001e65ee28000ab0b79401b8262114046e030ed800ba0807cdb004c4c80160800161903a08802608001c101c4ec802808012730028d4800c0698ac001e36ba7800c61575cc000e0800f31018f70803a,
  0x806dcd0005a880460802b8d00615c80b436048c003208004690494b08046028cec00265d68a800180802597006868801808000bf08001eb104159009a0800119020c3480060800a3143300880d2080f02f0001bc80b627b528010c08002c50057f080487f5c60004a08b36fb00004c80880800cb90015cc80120806869006a08808c08e3f9b000040805ec5c244001a08000c5020590801e37730c008e080138b0b3e98800ca49ee00056080042d00cac48024083cbc00f6080001d08001f329810102ee0807303000dac807c359fdc02120872fa30000588058b41a2800ba39e814006808040a901dabc80b21369b00012080be2100069c802a043ff80050080b963000a288070d86078001a0805a5b0084f4804802b00c000a0800061127aa080120c5d54004a133748001213bdac00fc0815cf1000e8c803c0c56ae70000048046085df97000108801403ea20007605346c0120,
  0xb1f1bc004a08010a3015e0880160800d0307a274805408008c300348c8018080b9d10035f4802a0808ba9005190801405453800041275c0007404f4480078228698004608007c30587dc806c080018d00a37480aa060ad0020a0800a3100240480ac0812815000b94810a0876c8b00013082680804df9001920801427a8b8000405c8b00048184f20002a08148df000b1c80320805d1900d748802e518c1c0002021a48001606177c00060430b0003e08004d501084c805801d6340128041594014e0414180014080011b015dd0800a080109105c3048086087546f000130800a08076f1000a44803c0800c5fa1289c8008062e6c013608476d100016881c408000d306346083f408002dd04b0488062080283f00be6c8006080100f0204c8807e042724005408c1cf100004c80062721e80036b5024c0034080002597ed5c8008042544002208066eb001a108014,
  0x801367000bb0801c080047f0070c8800808001c90800481023ed900e41ede20000434318800da084de9d00035c81860802203001bf880ae0801d9901c6cc805812786c003c0ee31400560811239000958802a0800c770060f4808e0809a4f002d4880bc053c0001263cf95c01aa0800053080079d0489e101802fc6600030080357d002b00800a08145430001d480060a2ba0002a1921d4001ebc49900002789c5c001008008db020a848036080305b0042c0804e085291500012c80d2a69c80002008004c7077fc0803408001c1080024100b3b900320805491010ab480460fb3b8005a9d29540012080076109b9d0800c090d03b000018801a08063e900049c80040800083080013d47fe7500261652f0003a4d565c00800802db5007f34854c03f56c014408dc24d00001c83060c8b30004608001a59c1a7c808a47f130009008000350ddf70800606dca400480801df90eb68c80020805273001690800a,
  0x8000430800053045301003208632c004e0815515000e0080dc08e88fd00001884ca0d155400100b6a840008080144d0e87bc803a38e050005c080359b03cce8803c0801e13061660800cc0d44800240804369003980803007d36000f416aa48004408003df017570803c08133e7003ef8800a08348530000b4802c0802b97001b5c80be757d70012606d55400480d07640018080b747000e64802408000c5066fe481d00800805468664802401a3740228166a2c0394080038b031c148128080f8b300040c803a098ea1d000018802abc6724006e261c08004210589c0022088b225000060800e0806b4101639c804008002f5004f2c807e0807b9b000798803c7450b0003c3309180018080dbf70001f880120803b1100459c806e0800b8904c978803408002692778c080140803d9d0081688034b97a5000ea08008830082a4811a16f698007208001190b91fc802c2b652c007e,
  0x3330c032608b120001808165650002908016080a855003fb4809608001a3080042d023a49012849b53803f43c5e2000120c4a7c0078c982a4000208025f7000808807008ce963000048800608004fd112efc803e020660001c64fc08001808009fd0790988014556390004608026c901911c80380800065410a64807808008c3008da48108082e0bb00019c806008daf4000408009f7063084800e025450003c080134506852880340800f6b002df08048080006d10fbc08008045f100078080cb590001408112095278900002481d038270c004c793a1c001247604000c00f78c000a40802ba50c2008837008028610194e8801a4c103c00400834fab0002dc8204792e64003815d4d40102a5e2e800040eac60006608175eb0002c480320800ab50074f08058080296f041e80801e0d88dc001e061cf80014087b02b000020802a0800c730180148046,
  0x23745000500af3f0001c17605800205d8408004c0f30c0004e027744012e20a148014406a6c001180801df5042870831a0823b4900007480220568c80002080ec0b0004ac805a0800a9f05d5e0812c08071d100ab08806a08001b102a684808c23c38c002a994478001c0800493650c70801e06cd2c00020801bef006190801c080044f1fa56880180260b80072034ca40038096bb3500002c80063e0ff8003411bfe0001e080f5cf00162c8060080050305f2d480e6067f8802d608050c900a0cc8450080022d05e3dc820e13d79000120803cdf002cf4801468488c001202dc80001e05e48400040ab8ac001a08039cd01010880521dffdc001eced2e8006208003ad0586c480220800cfb00e5e08008230bd00088037800000ec81014001c1ee13c001e0de2100048350b20005a,
  0x69462400100800cbb003ffc80800804db1001dd4803420423400b606c62801868f476c010ca3dcac000e080d12d0003f8805a08171b900160c80f404041c0146080194505baf080060800959093db480220ae5a0000808006fb003b5080600805c6f0073d080403e6df0004e0801c2d00119480780815daf0001a482524a81a000e008079f70016a0800a080006d180ec48020030e4400040803d0d0011ac805008008530cc11c8036075808009a08067e50003b4813e083b63b000348830208011d102420c80040c732c0044081ff8d0000d480100805c7d00e3f48014d81dcc004c90fda4003808007ed03050c80460ce928023a08004e102100c806e08001c105327880160fa67400020d4ac800940800b570028b08006026c4c012c0804f7b012594819a082c13d000628804208303c100019480901e910c00960800bdd0046488016080091dd73cdc8020083eef70000448016,
  0x81d9b700042080060801fe11424ac804e08001a30eb6c8805a0801697091bb481be0c8e28005a081c4330005fc800c0800d7900f35c801c5f8eb400560807a2d000e188040080112d018828805c8120e0005a068b3c001808453a100022c8028080bc8f0018e48018080157d00101480a4076cf400160a9ba80078080bbb10023e880b008002650218188066064b14004e208eb002d40857a730000a882ca080521b003a148036080b0150004c8801408003fd040a00803a05d2dc006809566c001008004070a17fc8084082be6b000c0c804201f650000201c96c0018059e6400221183c8001a20fbb401a20801645274ce0818c080230308917880ce080102b00980c8042795838002abca424000c755534001822d81c00460800f43002c40800e0e584c003c080089f002174803c080152903cb5c8172356c7001b02e3b3000241aa3d8000e,
  0x3cfeb4003a0c14d0004e08007ed06042c802087aec400460801639012408803e081f3810000d4804e064c3001a408000e5096758810c4ce990002a1d7cfc00028c21d80052541d0400421dd99000020801e8f001244801e886370001c623568001e3d83e4004e0256e0001e08001610800239029485003606b988005c08035bf008d80805a0806a4b0009d4802e2f6f70006608004a9a367648024082fd2f00098481880608ec011804f434003e0801b55001ba0818c119b28004c080092f0e58f0802609d6640024044774003408006a1032154803c08000350f4434808402739c00020802983000d9080a00801ee3000990819a080160700316c84de08000ad07404080c00a2540003c0800e090c70988008078668002a080958900131c800c82375c007c6c576c000208001510184708036082135b0006748004b3b2b4001e,
  0x800b578e05e0805401e358008208005154eab6c8074394a0c0034080035f006d74800e1d15380024071c0000220ba4ec00380800f170fe8e4801813c7a4002e0cbac00084a44978000608003fd00e51480de08004274fbe108050080ce8f00037080940b35080228234d080188ac5038003c080013d307a308010080c7cf000270809c08011d7016038801808c238d000018802465c880007402d9880012096094000a180000762706084320833bdd00015c80260f28f0005ec16e3c002c080ea5f002e9c80360800833005890805808000df0800293023281003208016f9001e148036574970006a0444e4002a0800f59003258801432c42000760826b3700047480540d0f2c00447d67c40120c85a8c026408079c9000fec80a6268e90000608150650003e480180805d79024264800c082728d00012c802608213fd00007080828e970400a4,
  0x800cc74cacac81f2080077900fd5080b685a1c400180989bc00f0335d5c001c200d2400240aa740900000c8032081d36b0005b0800a0800905181a348050055d74002a0680380250065b3800203888b804a261a88c00260800335004d78802a0a30fc004008006b90040a4800e08433df0000388010035118008a08087c70069fc80020800bb94704d0800408033cb00b208802001efc8001e080352d033e1480400807c310051248044080108500278c80340b5e2400360801aa70062d0800e6468dc000c081ffe100120480ea0c9638002204896c00120972c00096080065b51363c80c27bf35000b88d1e600032187f64002208012bf0686e8803e089d7c00be0808131015600805a2430cc001a0800b7b01f0b880fc08044ad000b2081860802303010ba4810e08062d500b818811e21cf0c00840f0ec4000c08001f301d19c839e,
  0x800fa10c831c800cd6d184002a08013272087a0801239fabc00020e31c8002433b29000fc08000ad037a7880dc0800c910012c0803208006a33d41a48292146718014608a4a2b000034801c0b495400562c23e80106091104000c02688c010a1800007b3a1d0800c083b9b30000c88054077350002e02aa4401520a2790001e38ca64000a086590b00018081b0080499701e5a08030081341d000240800e024e540028068d3c00600733ec00e0084c7c001208000c108000d30ecdb1003c3413180018063fe8000608004270f742c807812c58c0004080a6cf00108c81aca98d4c000a1ae8a8002a08095b1008d6c8044080b5a3000ed4802e2987a0001a080177b053fe48348082ac6b000284819808138a70038d4801c08000d3080035904239d006e080002b0800053409ef9002808004d5818c8880120858195000324805c093a1c002201ce4800ba,
  0x500c800142080022d02042480e48fa624027e5c21480060ddcdf803c00e5a68016c085603500006080063f204c0014b13704005444e96400180837fa30001e4802468deec002202098800201ab808000a0f1c2c003c384684000e0da4a000900835ff300058080280801f97035fd0800c0800bf500aea880120800e1d0014f4801208114dd001ef080fc0817c95001e188050080254f00cb688082080010d09015c81020800053080008b09b911004e07637400860801db7170b2881d4080246707f760800408114c10001f880185693b800062fa74400120240780014080c0bb0009508016201fe4001a0801d9f002710803a081459d000cb4807808025ab000c24800e08004630082d0844202625c000608000ad02c3a0805a1909d4004a0800cb5010d48800c0800dff00a58080040829fe90000d88042163b0c001a080015d35df40800a08002c5007cec8030,
  0x800139071d188044080114520c000802e2b1604014008070e50144f483d8477184000a6571200002048db40036080220f000cb0802808011590124e08014080028d084da8800a35727c0042080040f0454208084be06c8002a10a58c003608018df0449e8807406481001123a5ce401104ab2bc00ae0807ded00e87081f2060704002a410a880022153d8c0032606e5000180800a75008f80803a97ba44001e0802fdd008f70806c08007c919dce8800e098e9c02d0080d94f0036a4827cc8de2c00060a43aaf000008805e0800f250497ac80601a49540036043d10002008002c582933080041f10e800080e0e880006082102900023c80061a43e000d208002230126a4806a5379d8000c08029030132f0800c080014b415878805a08006830ffd74801808023c5007a4c8002080205f0063b0808ea2d1c4007e5563f8005c,
  0x88da490000f480280800a85003564808c08eefaf000034801e0800161bbbb00807c2ea058001a080026908003fb00aebd00e20800f4d02b770804e08053ff001adc803e080094f03c338803a04d7b400500802ae30006dc80580f33cc0008085899f00016c80aecd8a28007879ad5801860801915034b4481320c1ad8011a0d32ac002208006d9009090802606335c001c154bcc00c20804801001738801e080b70d000d048118082f5bb0000548012a0e228000208001f7080064900d3ad001210c0f00198180b00002213ce6c002408000530800185093955005a0800095080017f3a32c100261639cc011e0800a9f132a38800811444800ba0802ee7001c64801004386c0054152fdc0036080a4ff000180800c08000c114b7b880246446a0003c0803dc901867880961bfef402964265500250082cc5d0007b08080080025902491080580800d69357f0080120800907005844801a2c45c80010,
  0xb975800e410a1a001ec08003a90df1d88016080244101ca64803008031450983dc80443c6bcc000a0802f4500d9e0800601a33400620815fd3000e9081243ff1f800b4c812a005e4080051b517c18802808002ef028ae88012080dd53004344800c0801a2f04fdf4801aa8fc6800420fd574009a1ec6600014080b5ed0042f8803602822c00100800d2b1662e4812808058d30246a48130080049d014f7c803208063d9005548800c080101f2ff6c08034080011908002230476e9002a0a5a5c0012049e600008080366d004790804e0801697008a048018c55de4004202d580001808067bd0100108028080003b079b00807825dc7000665184cc00745909d40036304d300574034b4800e00801675010aa8805e0800c9109a29c800608001a502c5808018a0bb70009c080050b013ba88074080025f275330800a0821e6f000b7c8036d054b0000e08000c102d9f48078,
  0x4e42400285c9b8c001a08003d10047508018085940005e08005b308e2548012080149f03246081220377e4005a0800d1f2497a880166490d401c40800b93508634813e02cbe800d8080d4c5001358807c080309102e5f080140984f8001611787c010404c9cc00782b378c00f602c21800049192f00014056828001c0805e21000ab0801e56fb2c004e08021970f5a788054080771b00b550801a08002c5056cd4803ab786b8006e0a8db40040080023b00cffc807a08029ed038348807c2a8b80000608000e30800107053b2d003608001190800125039139000c39db900012099f30100000c8042085d77b0000a8801406c6e00424080069d00880881ca6c98740006129ce800e8080017b009678800cb9ed70007e0e046c003e0e36980040578ef8006c08006d350958080ba0bc184004a080d4e7000188804881cc680060,
  0x80bd0d002b2c801208003f50556988024080545f023ee08020087aa950000a080462f691c010208004fd0ae210805a0d1c94001eb4b6a0000c0801afb0026e8800e165194005808033830022bc80122b1da8000801cc48007212b53c002a08024430eb79080d80803085000aa082ca36ac940198080002b080015d106c0d024008024190398cc828002b95c00320da6c800040aec30001e049e540008d9cc7c00580cd83c00200b5dec001807604c000a08002b3008910801887b6400024080848b0003a8800603c0b4001846c1f4003204c3780006080b53f000974812c0ef59c01e4080109101a55c818c01f20c001e5469d8008408007c9002f70801408028610282b880703b1fa8001a080646700071c805a08000ef1153a080d0080157f0bf94083200801f91100a0081420805035003e948008021f4400341f3bb40008,
  0x8061790002f08060063b900006080279505c11c80ae08005ad0040588004080007103fae08078560f7001280800be10045e0809c080195b0f84b880ea4cabc4000a0802e9d036e40805a01f6d40006030180001a0802d1f00062c80b2080bafd000228804a086f6010000ac826401a5ac0126021bc001622d5f5c000a08002a5422ad8801a76e214003401aa54000e0802eb70218f080a00800f31003f908090080387100051080180801c4f02e9208078082b193000090804e2561c4000208455990000b08024080a76f000a1880dc09306f3000030809008068090008d08074d9a9f800ac08023330a0410803608003d11523dc8026080692901f11880640e7e70008acbbe84009808017e901c1bc802e262110009015b610006c252ee8014c08000df080020b11668101aa7ea6f4018a5911c8008008060bb000f28818608004bd01b38c80a2055198017808e97c10000188006,
  0x403f800036083c0670001d48056080057717d8d884ce4f624403f0080cb17004c2480160800925b01e40800208009072cfb7c801602d27000180804b2500396080b408027c50ab2888014200290000a0b8854002a05665800080806f17000aa8802a020bac005828bad4001408002331907748022154728001e122a84000c28bc5400240855fc00b40a9efc003e0800eb70012c8803408002ab58410080180a077000c25f7c8c004c080033506d1ac8060080092f03ebec801808233b3000c24802a080002912543080d420be680028080575f01cc088048090a31d00001884b8080076d03def880160800a75447eac80aa08009c7019198801c0801ce1001440801a0810c4f0017bc80b40803a67034c6c8010218c040030080652f00d6bc8044082a1450000dc80dc0800cb5170d54815c6ffd8c005c2ac8bc0052080c1bd0034508008080202d015040812003ef000018,
  0x80008b080062301d6dd000206aa50002e023c7c003e041de80070081685b0005b8802a0804a87009f0c800608004ffda5f9880a208134470007d48030081494b0038f4805001eeec003a0801073006a2080020802905000f64809a08044f90058388038d412c80070080160f120348804e080009d08000c790342d00b408003df0c9aa4805a048c60002c31014800280804445002748838c0811b550000e084c60225b4009608271010000a8800e08008ef00d36c80060806c650092008006c60bec00120803f79002870805256c12400620805db900582880220800ae500597c8008808e64005a080189b0416e0800408008bf001a88801812b6b8002a0d38240018c84ce40042080031d030de080725613e400380802f5102998c802801b24c00145a00dc001e080490d037898800408019510029d08062061c6c0042080b22d0003688018088df010000f8801c04c0e000de0800d8574be9c8012,
  0x801a7d005544808008004a3019d5c8246080273506f77880962880f40106080f8270009908024648d6800622d0c64000c0802e3700bf548016346a4000f88abbf00052080383501250481ce1ab23000900801f6700123081d608008414bb4bc81960800ad903c738801a320474005808000ef03f834802c080745d00c9648012101ff80036080406700281c800a2ccaa8002c08132970002e0803c4eb458004203eaac002e080009d0721c8803e081391900010c80b40815e1b000a6c801c0801c2701cb9c804802ace4002a082bf01000c48802402bd4000cc08000b3080025f040d8900ec01eb9001080800aab020d40801e0813679002bc480101858bc02de1e4b98028e0866e6b0000ec829408023f9015fec802208006173fed60804808000610cc930803032e6b0001464b2f8001c080002f08000658c9f110048080078d0051c0802408002d7056bc8805c0204400022cd49040024,
  0x8007b517ec5c800804aac4001e08000b301b008801cb86d40003ed267840016080029308005e7009649001e0807441000c8480320804b590019a8806408a76b9000030817008007db013ab080541836f802040b0ea0000408002693f8f888030081133b0000d8806608001250ca64480380789ec009655d390024c0803d33008038800a1952dc0032080e9a10001c0800a080013d02c10c807e0697500008080135d01ad208064047d4800060345fc002a1fc368002036068803a8080058f232028802e01f6ec000608000b31f1d00801e6125c400020484c00070080047f07b8a0800608032a70017ac80de023ef8001a0860e4002a08009a3021430803a0800851b1e064816e080001f12ccc08140080fe41005a4082801707c000180251d0003c0805fc5005c88801e09ddd1b00000c80a2080326f02de8880501908e8000a066954002c080022d30b674801c,
  0x7beb4401be080654d0007308040104790004408006bb0820a882bc269eb0000c08002b308005a70055f9001808008f5004098805615742c001e08007510040c0805816cd100014080164f1f3c488082080328d08ba3480420355e0005008000832fd440810e08031450092ec80ac5c7f24000e08003ad4f927080a63c201c011c080122b0be81c82040bec1c01021c972000420800b6f00bbdc803c08001f30db3dc804c08029f3003354801208007130204a8806002c418008c080017b080017f013b71001c083839f000738803c0461a000600800c3157cae08018596a300006080139100258c800c1d5b3c00500701d400d60800b11027180805608053fb0004c48144d21a0c01cc98bd1c00080dd4a40064080004908000890b7b05011403240c024608001cf1ec7388048080a18700028881a0815f4800540802cb3037b50801e01f4bc00be6a0c3800141992100046,
  0x8011a7003800803a080017b08003370348b5002a080d1770003a8800808013910103d88030047558002e04a5a400900228fc005408070f9000aec802008014e3005a74809c6db85c02e6080025f19482081c80828c8b00027080ae0809e3b000534801209e070003e0205cc0024080e5a3001514802e08001f75447d08008080125f000e20800a08000ef361344800c080035502ed048038080087101e334816c020a2401580807b3b0002d4803c0804a57035474811ed4f8f8002c0801ecb00097081b01dfe7000360cd46c004c0346d40012125c88000e080139f023164804e0802ac502d91082fa0802395028c9c80120801951001b58805e080574d01c164800608004cd047310810408028f7001798804848878800060802d3b004dd4805e080005912c7b0801e247bcc00566b4c580010148a58005a145f4400680800c0708b9048040020d9c00303ec6dc005a080ab4d000a508072,
  0x802e03000d1c803ac175e002100800905034440803c08000ad08001eb0416b9034801c18800480ecf580038080009702a2c8804808021b500093880940801a4d0d0500801a08000ef021524807e080059500f5f080120801f75007604801008018ad00222c804e1efe70005c0804db101f178804e081a8f70002cc803c08482c0042080027708004cd005fe100060800f0d013f54807e08007130f6ba880300803a13010af88024080871f001eb08198080b467000340815403dbd80014080035b09cb90803c7a86a8002e080bdd1001b54801810d28c00f82e5be400dc081880b00012c80147746ec00b8085a17f00006c82a62b90e001f20802209060dec805c384f4c00700b655c0018081427500014480060807705000be8800edc019c00640800f7f00677480140800f59000f1c805408e4cbf000074805a08dbc0000c0810e710004288234081485b000a4082d401f8a80044086262f0000508022080178d004d048026,
  0x80993d0004508044081214300041880424079d4000c26f6ec007c0800f5b0028d4803c18714c0032086a080018080043f291d48802e02192400120804b0d00a06880a216fadc024c38ffac01dc1e1afc0054080321501022c803c080080f201344800c081c8fd0009bc80046d0aac000c0813b3d000384803604c890006808001df58dde080b4456e780046081b7c1000ffc800e0800f292dd7b08028081517f0000c080080805ae50009b0803008000590bf57080240a4a77d000008804cb03b5000de08008bf00602481be0800137325468821608001cf0246dc815608013ff00b7a0800408009a9004068806608041ef00b2d4801808130b700107480120800ab516c18880200b347330000088040081f49300037880980801421001bf881120804c0f0342e480f608c0c53000078805c2a7c00001608004d512d47c80140801b4f0017e4805a0804025008438807c080004919f200800601fadc001a0800cb950f8c08036,
  0x8f808003e08121e100057480ae0821475000b00804616d40c000c64260c008c08172330002bc806601aa380064081a1c5000090800c11cd7801dc08006c50069a0821a52a6dc002a08033f1046488805a08005b31f917c80447905ac002a08148df000e38800c0c9850002a08af94b0000a480940bfcc400a218ba3005760f7254001a080025905099080046d06f800120f4bb4004412a3e4001e01d0e0000601ca44001e9760d80024083c649000190807608011a103c4d482be080009d06ce58804409b735700002080d808004eb00ee308096080220300667c80121db0600030065e000004080010f077b9880140800623069bf0803008009550051708066080296f0510c4802e08092bf00ead8803c0800fb300c030805c0fea58001c081631b0005a0800c0ca9c8054c08013c30052b0801408004a900b828802e06564c000e651d700010,
  0x832da3000180801a0800083080010720e5f5002a080137b000d188016129b9400360bce2000021000035786284804808000e3458c2c808a080092b242c788048091198006458de2000aa08001eb62eb9481560801af300c3e08022025fec0048080039700486c804e084c45d000030804a10e00400c4080622100305482340800a9700195c81f20800a49d103588012081439f00017480501f44d400340800209049aac80023478480012080269f01921c800c0804cfd003c7c8030080132d02e9b4805e08005939f0900846e080f86f000354801a0806ccb000770804608000e9040be48014080247d004ebc80ae08000e34850208048080030102f71080340801b4f014da8803802e8e8000408005bf0ef9d080020808243001214803c1014ec001c0800d1f05981480440887ef5000104801e2a1138003c082b7b7000c80800a080040f0a7d3c804a13704800d650a93c01a608000e50915a080d008000a7080032901a941020c0800373476ea88028,
  0x26a1a8006a0801f4b074ff481d008028d902d3c4801008005db0903e48008080a06100389c802802ccc40054080079f08240480060800dff01d64080480800be9025710800872e7e00084b9ceb8001cd2b2e0002c08014e3071fa880880800a7b0096188098023578039008015c51e14088052209e7403f208ccbe7000020801008000250800335197d0100c60813d57000264807408025d907c21c802406011c004e043978001008000892057e8807231080c000c080a9130001a480180244a40012080045535221880c80800a2104188880480800bcb0090b88004080009501ec90807a08220910005b4802217fda8001a08004bd0ce48c80120440800004080116f001f98802408024cd0cc090802a080061f0092f48234044544010a080032b97b26081060801ec70083dc80020821445000070806c080ecdd0010a8800a0804d6b000324803c08005290442ec805c0800d550060c4818a08c854f000060812e080009d080010101b1ad0022,
  0x80334005c0dab94003ca17c5c001e0f3a780010080020903ee68805a051fcc01bc0c26c40026080b9ad000400800a0800c5f2ac504805a4add68002a08006bb05a5c4806e0a5b3800180848c25000088802408008511be0508096080060d35765c826210d52000746e5618019c08028f706b28081b608002bd721dac801e080005917a8b8805c0821e59001060800c03d8e8006cda16b00006035f2c002202e7a0006208008bd028ec4808408080a5011b7c802880079c0024079e54000604adf000862f1f8c014208004630079e080e03faee00094085a0a300010880446e3b1000280804d8d000d2080200c892000064288b400220875889000030800c0800dc9096fa881f4d69010045c1572c8005220bb8400300800a5702171480186c8b74001a02bf70002205541c00e60802753005420803c,
  0x80d4b10024b4803e08002230117108094080415900736880540801d7d0b66a0803222994c001209238b3000028800c01cb80003c6144380024089b40000c0801b3b0570f88036038c2c00720828297000c88802e0802479006b64801a0800185080025f06f7e9000c0803b7b000890820a08005773d89ec814a0499d80562a0fc5c002a127b30001a0378ac001e022d8000280800eb1007cb080361b3b4c000e0800ae529b35880161ab65c00120809fc7001668805a09c1bfd00000c801a080169711051080280d2de0007201f85400c2081746b0001e8802408384a7000130803c0813f490000e8804c230d60001a0361b400040810ad70001ec801e08000670372d880140800a9300454080cc09b7b8002e080006b02b13481b27e089802320d794c0206080067f00231881540819ad5000090800c058638008c1572a000461490c4000c080019105c85c803c,
  0x8071d100061c80100800409009fcc80380801183017ac4800a2b79d0000608027770394a480120807ced00570080600801499003cc080780673b0003808006fd0060e08552883bf402820800a3901167880580805ebb000288802a0a89fc00080748e4001608000a302d5e880440800c1105e550804208038c90064f480040ef964002a0b2d7000060806439004c2c80180a33ec00061bdb1800020815349000284803463ef7c0030080440b008f7c804e08001e700e6a08002080038f03bd4c803a0800cf704c158803008807bf0000488024d5abc00006080025705204480620802345024610800a0800eb7035bd48060080032b08005170047350036088134d000030801a2450b4000408025bd02f5a4801808273730000cc80020b36c0006002a580008e422ea401740bf334060065ab94017a0801c4f052f388048080bfcf000168800208050a10084f480160809ca3001308808a080416b0085748024,
  0x8b05fc000808177df00266c800c080322905131c801c02976c002004f1240010080009d01a7fc804aaa2780007c1448b8006002f988000e080665b0199fc807c080133700207c825a080adf9000700807e08003a1156b84801c0672cc00020292e8003a12ecdc002422d7540060080359b043ecc802a08000b5039d088020033808006408059b300f99080246c7848003224da740136080187d0057a88008080363500662880481a69680016273174025a080076d014dc8826a080683f001ccc812008005bf003b248078a4c504007208033d3001a50801c08023ef0058c8803c031bc0002017b48000580e4c9000b421cd08006608009a9230784807208004e10139f8800e08000e3080010f423a3d00520bf23800ba08000b508002410a1d9d000e1b37e80342082cec30007fc8090558bbc000a17fd30003008c37000360b0ed40008,
  0x80005908001a516ff75002cd827bc009460ca5c002c080da3f0001e4809a08001f700f8888036c02ebc001208040f7029838804e0801e130f5b1480023f63f8015c24da00009a0800313055374807e08090310005d080360c3f240332080087100730082da080006b08000a3248665002608007b5021b0080d801cdb0000a15b13c0026409030002e080184d014274807a0613a000040800665086b38807204d4fc003e32e358005e02708400260800d810028d0806603f29c00040846cc003c08189cb0019ec801e08000c10800191019c9900663606b4002a544ed80044d3ae00001cd1c4180068296758006a044b44006e713578002e0809cbb001764803609a9800156081e83300030c80a40800c95001cdc808a4e9338008e08093b500de8480082fc9b401680cc97d100000481ba0481c803f8024478001c08012b50010208006,
  0x81e58f0009c080244c97280048082b58300007880200800095080019908ba49000ac8b5b4001a0807faf006be0802a08006c50070e48022208a8800b00802b31006748800a08029bf0b0cac803008001a3056544801e08003cb019638800c0351600014348fc800700248e800f0038aa8000c08a120000621c294020008ed29b00003480d27d6e900244cb42e801b6080013d080056501467d0014080040900440c802a08001150191808034037458002c08636d9000040800c0801843044b88800c0844ca700007080e20848f910002ac80c80800c1100192482aa980e68001e2380d40026030d600004080ba29005d18804808001370800305024679005402d4e000360800241080026b0145ed009c0805047000d4482304744dc00ccb12cd4013e080214901e398801208007c901ed6481ec06d18c00a20804adb0003f8801c080274d018e70801408047ed003ae880160804555000d2c80060809f950001b0801e,
  0x80002f1c370c80cc09142f500001c8018080a05b000d4c811a08007c90da9308036080028308005fb006ee5001c080684d0005048002022918000408001a5198720800c08007130165a880de08068e100215483da04a91801aa08002f900787c80060807759000a2880183136d8019e15aea40124a039bc002c0813ad7000a1c80063debe0004062d4e0003c080112700f3d8804e09defcd00000c803008040b7001cd48012032d180108084075d000198803204f6e400a6081ddd10001c880180277f8007408029ed00595080341215d800c60568d40024080541300a0ec805092cbe4001c0800ce5003a4480a808094690003fc812e031af001b008001c901d9b08220080c8a1002790802402f9280014077fe000820800833039474806e2777000186426c6400f608050e3007238804611aabc000c1376c400660801529002a188032080049300c02c803008233290008ec800a,
  0x576b803ccdb9910007801e5e001b40812b57001d88801e08056ff014e74807208005150a6188800e100024000a08006a30112f8800e093359700001c801c080048b06d68c801887b8a400a8968ba4006c074b4401b24e6b68002412b470010e0800cf709950c80ca08016e10053a0802a618f2400143bbd140004080204d0038dc8032561e48006408ef0f500003080c2063d34007008045770369cc805a1d7438003801d588002a06cbcc002e876c78000602433c00260965ba5000020802a080032b316cdc800406d82402042ac5dc00140800f2900337482200853f05000084800e2fc91802c209a4c4000627eaa801c2080e61d006c24802608010931eb5a880c0080463d013148804ead458c000601bfb0007e025144000408015d703fb7c8072022ed8003211509c00160801633162f488056,
  0x82395f000dd080462e17e403e603cda80012081027d0033a4808e08006496587588020080abdd007a18801e080c7bd0002b481f207f978004e080049d029aa4800401f6d400723cef70001a32df94001e4523200030080682d000580808a0804bb503c5b48064080013904e8048198a13a8400c804a33c000c08610b10000dc803408000df0a9914801e080032900ff48802608001df013f4c803a08fd8cb00004882a22490a4000a0801efd001cb0802606cd7c00d2080009d08004fd049a2100340817a5300013880b41f1310005008010390595308058813300002008018f50061c0801c01d8080054304f2000e625459c004608011690010f8806c0a09500122080109100b3cc81740ba514009a3eed7000f027bc7000c80800329238120800414a318003c03222000840575b800380e4368001608030fd0449f4806208070870008488048,
  0x80048b0270fc808a9bb548000602ef8c005a080031329cc58819a70cfac0048080030570dd5c8022115500002c5e17e80046033dbc001e03c8a0006008003d72a79e0803027e040000601d514002c080fc4f0002748012080d4e1001748803c080050b02cec08004080481d00fdc880120813045000c2480b4ae43d4001e0802e1f058590808401b528004e02a98401e208000e50202788234ca592000420814c750000f4807c0806dc100348c81c201afa000e60807393000d5480600801d4b05a0a4804c0802c570148d4804a0802c9f00a8c8803674894c00280b42ac0060a2bb1400c63560a00170080891b00028080220806d4f0003e480440800151053e848058080008908001912399ad00e00800ceb141a6c8046cbbcc8005408bb30007408022850009b8801e081b4ff0000a48030071bfc0066080005310ae40801008000470385e080020800aed0a5aac8066,
  0xa20b2f000008801c08004a9005fa0800c26cb08000c08002e3080031d024391008c0803cf1052538804e08ef46700004c80dc08007bb227514806e0803701009b1880580810753002c8880320800a75001c8480781bd58c007608005953492d883801d2288003008014bd0c81c88006086987b0001c4802e080a8d70003f0805402182800b43581a001dc0800185015028822e725d140042582928005208004fd003b4c801e043698004e08069890004448002080599f0012e880460805e0d0003fc803c0819c9300111c802a039f900146087768d00019c80160802ee7014898800279c864000c0ac85c003a065088003c0ca050003c0801c45018fa8806208002b301b83c815c0855f4500004482280806e030010cc82be08092870009508070130ad000180801f5100ed6080180d521000060809eb300405c80060344280032071adc0010080628d00461481161d0ca8007c050c10002a,
  0x80025703991c81f808044a1008c9c81720800449009630802c080026b03684880c6096658b000014801601ae80002601b29c001608001390800257041c290002080047f0dce2c8102084a7530001008012080d4270001548118080191b0afd34800c220bfc0006083f5330003188024080259f000fc0800608055b1004bb4805403606c01ee0820af500011081740801a17004448800c08004c129735080fc0805a130149f88064021d50001808004fd0aaf4080d40e9cc8009009c7d3d000008827408016eb00ca50800609ec41500000c80422ffb8000080801ab1007bd0802e0d4d0c0042080002508000355c54d100120805dc10127748056a10d40004604b054025485df74002e53c370006c0805e1b00b1d8828e2e8aa4004e0286e0000808043270188f080722c30fc010c0800853015fcc803208022bd08ef3080dc3beea800140a4fb000d60800d137d1894818202a760003003ca400054,
  0x3473700012080169309045c801e0800c2f03ac508086050f0c004608252df0004c880545978d0003c048798000c02bb60004e086e32100006c8024088f8f30000fc80ba08013670264a8801418f1a000300770c00016080035907e48c8080087204d000034817e03cac80002082274b0001c480642ccb5c003c07d07c01c40800f9503059c806c090f92700004c8240402ecc00c408069170008c4826c482fb4002e0426a80026115acc0034082a0fb00074480020801b4100a48080100802803000ae0803208030290005a4802208010f102638880560daa1c0042080010d080015d07a759005ed79ff4013a0a3e375000008824a0800a8b0239f4804808323c300092480cc080c88f0007a48146443f90005e08027a70007ec804a06adc0008408032e9000988805204b1bc008a080148d001e0081980e6f100078d961a0000e6c32cc0150080359b000a7c8060,
  0x1a7ac0016080107346a5088056081275b001da4801e04de10002a13e19c004602283000440a031800c00811a5500426880be08027e3003804818836a784007e1bcbe001e417e728012808004c10036088072080468d000344828c5e046400c8080327701d20c801c0e9eec001402a22c00340c441c0018052fa4000c0807ef7000474801211e3f800b608006550f341c802808024a100594c80120800f430033788066063aec00261221500078080143b0128208010038a0000240801855017ef881c4080ace1007cd080f03644b0004e037f64031e0800f59001f88808212beec008c18893c00160804b8500e1f0804808396a9000060800807fd50001c0821c61000888802a0e040c024e0800047127168817e0bc2ec002001b22c00040801feb03c3b480142f71f40028ca95fc000e08004fd046f3080a0,
  0x1bfb100078080023943b60080060800f950011c48072075c30002028715000900800ffb4d3bf0807072c450004808307670000c080de080b49d0002f4800608173ff000ac8840404c01000a205d99401cc048774002c0803a6d00155c805e080015d625f8080781a00d000240800a8b088728801a089b57f00006481740818fc1000ca4803408005d1211584801207ede0005c2f7698001c2aeeb0002a02f49c00860349f000a2080605f00051480d2089f5b700002880340800199021000801208a444002003715c01fe06e060006a0a475cb00000c807825d304000c08016450059c4804409b9b1500001c800a0836e99000048802008008a500638882bc08124b10006908026080b791005f5c806a06c8d001b82e3220001c7bc4f800e40800b1103a3e080120800fad010e8480ea0801f99000b2880140873fd50000408118080161b0064b0810201e9240014,
  0x801ecb0009f4801c10ac9400421c974000560800dbd001a4480b40801b0509793480a00801e6d000b9480080d4984001008654fb000024800e0800097035960833a01fadc05287d72ac00f60805123004230800e32ef3400488f483c00160802881004488800c0800251020880801a0809da50001f4803a08000d301b5e880320805441005ac480240802d43002504803601fc40002a0edf1c002a0fc53800340800281c4fe30801aadb09c007026d69c000208196b1000658802808c351d000018805ac749f4001a39f620000c08001331de178800601e8ec004c083f34003c08003fb0cbf048060080006548ab0c809801b3ac034e72dd2001ce080158f0148fc82820801727010100800c47ac8800640800dc7001aa08062085774b000044801002afcc002c067bac000c18f76400105fd354000c12fc54003e083779f0002488094,
  0x8000c125833c805001cd8400761fdc58009c08bd3af00003081e60814ec700059480fe080f367004e0880480800335c26bb8801e0810d1b000ab4800c0803c1701aa6480280800a7b420ce480420807e73002f70800217474c001c03dfec00aa0801fb50103c0834208f8bbb00002c805a0a1ee802b808006a13f3b9880061383340024080094d2b602480040888840024cb83ec001420c54c002803c6540048d16e5c000c080469d024c548006080062b01321880e608223f9000334804005787c0042080ac9d0014288008080e6630024c880400be278034a080024b5387b481f022248c000c0800b1541fa6c8062080060d0da5e880be08069c501962c8084080038f1d975482d80eff240012080049d2ed54080221b66e400303cffb4002c082ea400d6085061b0001988050598168000c0527600004297768003c0296a0000e025bc40024,
  0x2eb380009408001df056b08803c08002810122a0809e4de244000a08047a50025b0800208112eb00062c800a0814a130003488062024634003c080de4f00034c802808010a30691ec80a402b49c002e08007610041b8802a08015f702897480260d83b800660ce0cc005e226f200150d5b8800030024c60003607710c00480b850c001a148070000a081d36b0000b4801e08006a1012de080c0029be0001e080df870024b48014080485900f28c80420885a5300003880480ac28800461d0b14002608002dd1394b08024aac938004204919c02ce080d7db008328807e080095f133be482720800313080037300552903105ade4800560800509005e4c802849c8fc006e080096b005e10802a034234000c10627c011e0801345015798800c0800f31103b90801208107ab003b4c80443cd13c001e11d09800220800581064e6c801a0b58d0002e,
  0x858d4025202ea080052080023b01e0b4805a0449d000202b4570016608000ad0b124c80304b7554002a0803be3007e9080142ef4c8007808036af00fcf88018080149914d578800449542000060800b1b02115c803c0801d3f000f0c80420808a5b007c388020448a780012022664008e08182150001c8809e083712d0001f48012080745d0013a8811e16494c003c08004d549b7d4806e0801c19002488804608000c50173c480ea080564b0294488278b5d5d8032e0801e89001014801201fae8006e080803f003b6c802865cf4c005608010f3143900803408004c7006888808020133800060d518400400804b3b02133c800e87fc500102045754004e54929000040896461000018808008051a700188880ac0b0bb000c0080067f00d3b0808c08089db0010e8802e080048b08889c805a742728000e080027710e52480040800c61001f5c84b211c24002a0,
  0x80bfad00379080dc08003cb11344880080801aad001478805408025430039408006025454003c670dcc002a653488001c08006cd0d197080140800281096b6880161802c4001206be68000c0800359006a20805003910000060817b850006d4807e08008ad001e9880288b2df80008080015101799880480e44b800460620dc015c080025f0f6aec839008003b30340d48006080052900778880140406f0006c08003e5037ec8803408008c314cc10811c0806fe3001d6881d20800e710116ac80480820a550000e480440805125024824802a7165280006099844002a0f69c800120800f430428d4800c3335ec00223ad9b8002c02c9b000b8080009d08000c72447410042080abfd00233480380809e3b00622c804208013ed00ef3880180809aeb00a71880602f99780036080cd3d00133480366c8800001e080fd6f00014c8004111fe4000c0800cbb16f70481700802f81049f6c83cc,
  0x8010af02790481007caf4c003e09f0687000008806401ce00006208016a9009434800a3e6d180174080077300fcc0805652700c03607c0e8c031c080e5a5001b3c8006080050b017af080420810fb5000c6c80d208000497c4b388020080211309f548804e1302a400660800aa9003bc08006678e24001608050770014288026080c9d9000b448048081c1bd000c448040032dcc000608000dfd19520801808002a129d3f0802c08031d500272880d80801b250786088018081994b001c18800c08008f59d6a20807c0801b590739c8801e09db9c00180800f07050d54802a08008dd0eb57880900800175144e2880c60841ec012008000bf09e8a48002028448079c0800aed143340801808005d50050708012022a3400021cb1e8001e02bd7400301d739400663fcb00001e51a59400360804409000508800a120b9400380805c0b0031dc800a08000fb0165c08006080f2650004748002,
  0x80286106189c806e055e0803301a507804680224d8001e08019c70012dc806a05c7a800420238ec004a0802a73000760801e08001fd080022d00a905000408011c54b482480242ba0f4007e116028007e7f998c0020080570700946c801208983ab000028800a0802db30004ec800e62dcb800040800017080004355770100240801fa500ec8880d208044c9007a4c803c1692240018bde07c006e08000a71a615080160800cf1023eec802a0788d000068424240006ca1bf80008307bf8001c0803037006bd080120800c2f0025148060089b7401b2350b2800cc49367005a6a948640006144c58004008004930122e880720c69fc00060810a030015d8807a0800d2d6120c48022020970000608003fb17d14480e002b59400280800de705daec8092080279b0160d0801c08004eb003df8803c01aee0002408023b1011598802608ed04100002c8084,
  0x8003590201308030bb5e70005a08000a72c4ccc823c03ba040460080388f00267c8102c71400004e080037798b50c801223214000a405ba980006032d640036081852700038081a20802b31000e4c802c1bff74002808007cf0c10ec80140814e0900142c804c080204d01a2d4800208082df000650804eb1fd3c0004080187700d52480322108480040080020b0293b88002081b36b00143c801c08003d1080048b00660d000c239ed4001204125000020800dbd20db2c830c080007f02371c8018080109d001954818c01e85c0364d620e400182c5fbc00840807267014d9c801ad8ecf800040805b4900b9708024081fefb000528803008000a30a819880cc77b95000664f64f400c807ecdc004c2180f4003ec7108000280800f5b1f4970804e1c947c00020896b350000d080483b1e0000361179ec0016080b71d00a848804e080075500381c803c,
  0x8043e70005f881e405d6c001380801e71004890813208000ad0835a4809e080071f08c650800c0801741010658801e09ca5df00001480180801a93001a5c803a0628c8001a04c91c00281dd5f400020232300012080a8d70009ac804214c138000408021fb0bc400801a215f440010de02c4002626d1600042bfd9440004081173700024c808c08b58b900001c80280816e830001148056080006104964080ea0bee2c006408002f597d88c805a0879f910000908600081385f0035d0801808006df0fb34080201f4f0000340800329007488800808003e50131788084080009d038780803a0805d7900029481ac0c565400a008021130485c481380623f400020800371005800801e0cc7b40060080069d2b1e24800c0807f6300a12c801201ee48002205d39c00320800a210031a08012082bd4d00006480302ce31c003c083816b0002a48036064ef8002a027224000a,
  0xd3ca00017246aafc003c23cf6400260800815103fd880a80806ff50015c8804c0555300078080078b02ec80803808430c3000410801c08000c5a71528804808001e70151f880620200a400423dff000022080747b00027c8054080048b059b5c801a0a95e0013008012bf001c80802a24bc7c00ae0800853003f3080c8080b3ed0002c080de08007f7059c2c85d6065d0800060acf6c0058080030503903c80d24eef28001808174fb0020e8804e080006d08001159a6105002a04ff08001235f6c400481e0174002010963c006a04a790003208017f5012f5c808208b1739000078801e0801d63025bfc801408017c90055b4800447ef5c0006058a7000620858bc003408005d503e88c80080ee27c005a026ec00018150bf0005808017630014a0805c0259a8004622edd4001e086928300006081b601fd4c01da080008b12a440811c,
  0x8996df000018800c080065503a89080322b18e4000c0800a572d016c804208031390020f0800c0888c09000028804e0309ec000c06a0040016080023bae118882460801a170015b4815c08003054689fc8354025974004408011e7005f74801e08ee24f000038801202ac74001805a7cc010e0802a6d03ba98804202eff4000a080010f0583e0800804d570000a16c284007e080002512f300806203c57401f01c932c0042182c880050babf780046154134000e09767b9000010807c0803275002b68803808324d1000718800416cb60007a2bc84401260801c73035ba08040080141b000f6080320dd51c00480804c3300548c81a808001e7079bcc8072d26ac80030080ae4d003f4880020803fe902618c801e0801dc500149881000c1ba8005c197260040808030b908581080ac080021d007818801e08006d914d7d48024080122b19044c80660800a39001ae88014,
  0x8010c904a2b8803c8e3ff0007008040b1000cf0800808a27b70000a080160a8f37b00000c80e40800a67041e7481ee08001e707a33080c6080151f0877f4812403cd8c004412dabc00ac080f88d0007d4815c0b174400960801237002c28803808070ff000a5880b896dc38002a08010a500360c801a3c37f0005401f5e8002e023c9400260803a2704708080a008004092322c0816a01ce1c000c080094f17cdec808a08014a13677c0801e0804dd70011e480360803f3b056678803c080051b0069e0802e6850ec005c04eba4003c08018c70011b48082080095502f6d0803c080aee500037883c2080059951bf8c837e01e0e80016080037103a2b4801e08004ff042db080262a56a4002e08001330b8b18803608002390168fc803608114c500075080321fac9c001c0801fbb022164801e0503e8002a203d3c02f40806a0700773480240800f0b0117e48012080044500657080020207640022,
  0x80004f0eb4108030080006708001750ac3b100b60802a830008848276a36ee801ea0a91dc004a01efd0000ad627a4003608047c30003f0801813f500003008107db0010e0803c0804d650051188090093ab15000018805a11e9bc00183bb524001408561c00a62909d00024023988000e0f718c001e0c4c30006025c8d0001208001b704f51482081334c4013207b948007204065c000e08004cf179f98802408002ef18e8d0804c06b628001205f1b4001a080dc0d00088080dc081d2030000a885880c58080032082001d0006448006080048b0031d8800a08004a900af1480200291f4004803ae040006abaa68001c031860003202c55400280a488e500000c804203ba78036c6aee1000080800ae5009a0080060801471003d4c801808001d33c577c8024080044f003a9c808808001e70113648012067f680020,
  0x5a05000ca080de9d0002348024093101500000c801808049730007ec803c08007bb4b401480e4019f1400f8081aff500016482da0818d7500090080140a1ca802d408001b70b2950803808223910001c08006084fea300004c8006097d971000028801e155e64000a0801c4f002d7880784d8398004e69638400020801ab90028788030151028005e080023b0076ec80a80800c0b027b6480020803a6d00482880340e2fb000188e9140007e080024100c30c8050080063d069ddc80461d95080008033028003025df7800540803d1b00ae80804e082c77d0005cc80060806f850066e880240bdf5000b8a904a0029a0804879000e7c800808000ef080013300f765005a080468b01cee8811a080b2b700b704819e02dbd8007c08082cf00024080240836595000048806e080297500a00c81382fffbc010276ba7800040807c1900ac20803c0802cb301e10880140802b3d000580804602568c0012,
  0x80074b004c2084b6080101f069fb480a2b18f70002409d7e80092080032b005e3c803005047c000c0800d4f018bd480fa5ae4d80150081fc490000788032628dec002a30eec0001208e8dc005808012b900270c8038080076d0056bc80120ca25800480801ef7000b7880240809805008c0080580819acf000390802cb06438009608019ab165eec80422d1bb8000c059650005411b02800120d772c0046080206300646881100814cf5000908800a086424003c5a9144003808023c9003fac805e0800d87020400800e08931b700004c8028027d8c0068069164012c0261f405d4165e940006080334100778880860805bf30002fc80060800bcf349d60801e034e04003c08500c001608005956b7fc0802aa20114009e08009f5003310800c080064d0882f8801008003f560e118801890d8d8003047251800b60800aab0019248006,
  0xc7218003c0800049080009706b6710044104738007c080fa07002610807e08013d50985a4802a129c60002608009051d791c808411a454000c08042d3008bac803408008bd0627248032080096b002818801e7ad5440022080074f018e28801e0808a77009a8c803c027cfc005c080160f00305c819e0de980017a129d6c01f21c54a80186080187721acb48294082dd3f00008c801c0801b7303147c800c0884ca700012c8002084f9e70000e0802e01b5f4000c989a54009608000c11a6580801e08000473dbc24803002346c0006080189d1b1488803cac4ee00054789d98001a08008ad2c921c801c071c1c001a42e90800ac080fb8f0021c0800c080048b004398802a08011c505574c800e0802419006698801e080031d00499480240808c7b00063480e2080002508001010de5d100cc080065b03a6c8801208008a500324c807408001190205048010cbf85c00c807046c005424ba14006a,
  0x946ecf00000c80ae08037030031508264080040f0c5328806208007b502f9448004080268f0031a481d60803acd001f30803094b470001808089b900020080420427fc0034c6cd440014b4365c004e28ed30007c080015109589881d0080a55b0005d8802e080b07b003bdc805024ad54004014d81c010a5651d8001854894800280822c430000a8809210ef7c018008052c700433c802a0800209556bd0804612878400481016f401160803d3f0186c880160422c4001a504d2800280801db301711880d209c11fb00000c80020803f67006310801e640b7c000a08002c50549c0802a01e864004e08006173bd3f08030080154100105080d40801795138a5884080805cbf0003b881f608020fb0013d48134a9dc6c002a411890008208003b91219ec80241e2274001808003fd03cfcc8026082b01f00012880480de848001008002dd10d628803c0804409004560803c,
  0x82b6df0001dc804608003b31a20808050080afcf007f6081d207bf8400ea08006a3003e288096099bbff00000c8030052f1400020f63e800180825f3d000098804004b40804380800dd502563880424b333c00600800b1100323480440800727175eac80600800e090991cc805a837cb8008e0800ef9026cdc80a208003a120d6d8805670190c000601b7a0001808009552ca7f080040699180050041068000c81ef9000122004d40006080c2bd0020c080c0286cc001c6080aa8d000534819a080044f08004d500d001006008003f5073640802808001cd013bf0800e025d54003c080d43b0062a4806a6597a8014a08004b108004ff005d0d000e01eba8000608001fd8865bc803008040430005d4802808002cf03c84c803808019150024dc81860801b470014608132338a4c01e00aaa8c005e080c9110009c0801e81ec7c0012080022d05e6e0801a08009ad0e938c80b8084da1f0001748048,
  0x80c005006de480101eae54001e117de00056022f24002a0800be10b4d6083c00800469003460801008008591da780806681018c002684185800a60800551006bdc8024080001f08000e56a514502c40883b6d000054803e080026b3a7a508016a131fc003e080038004c08003b908499080441217c8003c080038b0434b0807c267e5800d4080353b0060b080100f771000c6080130d00c5ac800608038650014e880388e78a800160d3bcc003041b6bc000e09c620001e48d43c022e08008f501f23882b208000f1044294830c0907ee500003480ac01ebdc00920800565a03d90804008097430003f0801a0801ec7041bf480221ef0a8001808002f938a918800608465d1000264800608000df5c9c7080780c486000bc04f4c8002808053e9003438805408028310396f0802414a1c80024080a27900066080608cfbe00012035c04002c0806ac100cadc800c,
  0x11cb08004a58b0f400220617a00014037eb8002a080048b03eb54807251d400000c04cbf80142080220f006d1481a62ee26802b602b59c0002220c1800547268000006036164005862b8540002080fbc3000140804008000ad08001250351c1001a08634400280801537114fcc8032087ed800dc01c7a00044069688009641ade401d20b93880008035038001c0c9180009807ca30001c080134f0090d880c80800f0b0b1878800458c6800036082fe610006fc810e0800905003f188018090709500001881c8244458030caaac600020080010708001850c5c61001234243c0004d2546c00bc080004f05f47480460815e0b0000f08032081bc91000adc800a037fc8005a087a9c90000b4803e0807f190062d880240804a6b004540807e0802ab908bb448018071e3c02401ad4940088a69e9c0044,
  0x6f240012808061ff00217080b20807e71006f9c8018080079f0085bc864819f8fc0048080048b05e20c803808003b907711c800c080b99900026c8012bbdfb000060802f6f003de480360810ca9000538800a830e7400429a2a800014022a080028080107b598248805608000a37d1dc480780fdfac00640800287080085100740500c8054b14005401e2b4004008171b9000174804208027b9014dd88012288f9c0078080c46100264c801e1149a800200801c33024908801c30a9e0003208007b501650484b608000df08000f10400f104a20836f8900054c803808211930001cc800406b19c00060800097080022d0271c900c208004e101c7a4805e080013d34e678800e080009708000ad1c6a2d00dc0800ddb001c448002083fa730000b0804608002515a9fe4800e080078d2eaf78800a0802e390019ec800208424c10000508018082ee6700010080060824b1b0009c4801c0801f97045d5c80064459b0003008004270eb0b080080800985b7b2408004,
  0x80435700872c803c0802bfd00601c80580829b6300012c801208001fd01c230803854770000120800b6f42dffc80520e3d1800180f028800480800059192288803c0800a57002d008030080cd810004e08104080011908001a5085a19000c08063ef008980807205c974000a08108eb000f18800608034d301eb7c80320856e01000118800a2f027400024c730000a6080d393004bfc800208030d101abd0807605fde400420800b7b006e40803603803401320800493759f3081b608010c919392c82120801c2b0144e08340080094f00dda0806808066d100065080040800bdd8ee558808a0806c3500d8cc80480803d3f00078c802a76e0f0002cabf0c8003c08149d50002c080420aafbc002e083a3030005a0801401fb080046491c7c00c84a13340012080036d06b348800c080139f13c9a0801e0b6c7401080e3da400ee0b21b8004e01e384003e08190f7000c20805235076c001e,
  0x8004cf005bc48006092b0000300249e00102080007f08004fd065d4d00a208015970a38f880ee080049d04d4548054080070900c54c803205c9f0000a3309fc001e0800eed0218a0808c080116f006b18807c08029a10007b0803202774c001e2c0cb0004c0800de700c858801e0884577000024804e09ae00007e0806b2d00174c800e080083383124880ca050f340090080ddab00011481e20d543003ac0801d7116c12881ca08120f50014e4800a08015830272d0800e0805dd301765c80e408003e5049624800a0805117000e88805401f530003c053388005008011c509dfe88010080a40f004e48802a08004d515216c80780822cc90000cc809808003fd00589c800608005bf01ba58800408002e70084908044c51478009c5bcb70007217d6dc000a0801ab9011a18801e542f94007e2cad20001408024bb005ea880ca0811015001cd4805c2ba2ac007611d3c0003208008c3368ef48750,
  0x800445006e1880060807381008cb48094080803f00447c80ba36e8800024080007f08002ab09913900200805125008068800c0806df7001760801c100002b1960c880120800281006504800e1268c80024080010d0d11a0809001b200007234fd0c0018b2f36c0048222efc036408006838b629c832a1e81c0010208000fb05a30c80d21859e800140dc0f0003408003298829d8805c0804ce100b750801ec79c6c003a2e7d600032181eac001e08000ef049100801208003d1174724800c11c33c00f02d65bc00600805ba3000d4c8036080135d024308807004beb800260803d430004fc801c411414005a08004554eab608066080011505c75480260815fcb000ed8802a0802735001d3c80120a98d000520800d4f003e7c803e080045d031490805408004c7173ed8803408094010001e086240801979019b4880420800fa70050ac80681272ac001208039290141e0804808007f71dacd08042,
  0x88e6c00482673fc0294080368b07478481e038994c003e186070001c080003b0fcaf88008084877f00006880780805ffb003388802a081be690000dc807601a6b8002c117f80001e089fceb0000c4800607619800a0080629b001728802c16af60006c080e1ef006dd8801808013f30040e8849c0803a15022da0803008022ed0e040080080894373000050800a1ad45c00443a912c0096080e7df0003b88036a90fdc000c1c5b840004100008b02f25c803c0807c3100042c800e08005e70148b880a617bc14012e080183b06c3e080640805747000ca8800e72d204001211f63800283b93e8002601cdcc0012080385f0010d88028080b587000378804a20b184013601d9b800f004dbf8006c080038f00c7b080f80800de500d06085aa3bc3f400180816eaf00042c8002080017b66908880100800c61071e0880300800f31168e28800e0802c0f0833cc802a,
  0x8113ad002058802a08006790800841002d550032080072701fb70818401dbc8036604dbd4004a080062f002768807e08001cf0800281028ba5000a08000bf0281b8803208351130001cc801e080055d01d2b880402086380024055b90001808002771dbe00807e02e2fc019a0800065080008307459100d602ee0c0050080f8ff00182c807c08ee35500002480e60801d6306e0c080540215c8003408004cf016b908014080070902e62880040b3e80003808008ad001af08006080031d00535c80c61a32e80192080163900d17483b40802d65000aac802208064090003a880b4080013d012b40812c080010f010188826c08006a30515f0801c080020b049ae8805008012b301e0c88082029a54005a43d28000208ac4c0003c0802cef00b318801208006b913202c800c154ccc001c168474000804cf240004080eb6f000aec80300800151082d348026029d700010080012554cb70800612438c0126080055101129880ea,
  0x8010910031ec802a1d4f0000a808005172d9150805c08019510010888034083ac57000330829c1095e80160080397d06d78881642c597000ea0801da707432c807808049e700bf5c801c0800ae5454b84800637b528005c08001371174708082080007f1d20a4801e0491100080adaf100370080010708001af0328b1001a067fb4001008630a300021c8002080018d00dad880100811e99002838801808b9e73000018808a0800d2b0ddcac803e0851fbf000388802e080207d0f863480240863d8b00006c8044080214f0064e4808aa038b8005207f854013408000e501e58c83340b160c00260dec58002a08000c108001bb01f14500b208000353d7d00807e080102b0022bc800803dc540052886e30001408088510001e8800a0c13bc00c805a9bc014a089c5000ee6ce25c0140080390100ef3c80340303e4001e0805aa300d35080500561100004cb32f800a40f2c00001c,
  0x801ea106d098805017ff780186087b6c048c08142870009dc817a08023ef03fe808120770d4000100800293160b6080120806ff700569480200806901001dcc80820805c80024073b90001e02529c00362e75f8001408002b302b720801e08011fb2cf38c80580800b1504ff44802a9aa220001e67b5dc0014373ce400100893bdb0000b4804a05e5b8002e73080c00a40817e8b0000f4801c08029ed00123c803c0800dc913e75c806208009fd001db080120bae67d0000048006099d00000a0cf534005a8fe0c800b00800cbb4bbc4882bc080094d02292080663eb02c0048a22d84006e0800f4f006578810808000710e1e688330080143b000d18807c02f7c000ba1480ec001808052ab020e5c805408001a50b79fc8038085c1c007008002f90a8174800e08002bd08005fb007c19002411e540006608075070059cc8012da7f5000461aedac0078,
  0x473a2c000608006df0852b8803c080064d0145d080c60801915004b2c80c0087584009a0809aeb000930815e080006b0544b480b80805281000da48024126954002a0abe28006c030b700050080f82d0003d080107a4930008008b11910000b080f608003d163e434802808003ad1fc80c80740806c6700eaa4800a488b98057808013ff000ba88036080121d1ecf8c802a08ce773000028808408002c500c0208094080033b0f7a588048081b4ff0012a880202759f8003608121d50008a48034d3370400a808035ef015fe48188037ab400782c9f0c00161434780014185d1000160801b7304f9bc80121c82a0001a0578fc0004079b840048daaabc011408004b10221dc80668a6ea0005c08002332eb9e880ee20a5ac0066572040000e08020e700d8348018080391d00047c80580d6c2c002a0c91500026204a0400520800089080044f0496810024,
  0x8000e5047e74801408c51c00946a0404000899c0dc0028080121f00891c807a08550cf000178804c080ce8f000240821eabb0e400e41c398400c0080451103140c804602a3f0000c08048e5004458800826dec8002237e2ac004e080254b01dbf8803c080083f1ecc908002082a7430002ec807608009f5cf4bc0805076786001cc0800d1f145ff8823004adb8000c5568d0000a25ee0400420805387000618800c0800301005160803e13f1cc008a0810061002050836c035498008408028610d3090807c386a4800d2081047b001d648054081a9a100009c8066081077d0001e080261f835c00360c15c800100ab7380002091c15900001480b80aba40b00000c8006028b18019e1eee2c006e024a3000d208014e3010a6c805e6787500278032aa0004008003b908004cd00552100c6080e2bb0052ec803808328a500029c8052a60e000026,
  0x8aa7950000b48050080004303c76c80720801253000d40807802abf000b808a0ddb000060801a0814ad300019c8096081afe300010080180cbab0002a08007cf01f52c808208006d90a0cf8816a083833b00004c80100808ce900a74c80420800b93006c00805401dd780186080033d008c1c813870f31400de074ca0029a58eccc014408002ab0256a4805c0561c4002e08007b502cf1080620c84abf0000048078080fda90004648018080e4530005cc805a6cd16800163e160c003808006df0850fc8030136edc00a608019db1af970808607f6cc0036080095900297880a80800089161278816608032ad003ce48042240648008c0800241dba1c0815c0804e530004b880c4080049d08b5008032082da4300099480ae08005ad008ec0804e1cf5ac002808006bb02bc14805a0f97e000480802d710021f0807408079af001258800c100002f44a430800a0800259080068500b9dd001808062fb0226bc81e836859c0340,
  0x8a8ffd00002880660801d35000914801260ae280028080119b3104e8803208104990000dc83820803bb70196b0803258384400606f1084001e08000d3024c10800408000c1347c28805058c9b800221411ec0062080022d326cc080ac08000b508004810600d9009e457fcc02b61f65c0002608010a3026fec801c090fa1500003c8066080944b00c0f080206c89900042080052f0922fc800a1200480008291ef800a208098f5000d848030c58e7c00604e040c007c03a0ec04f808000c51bd79480480800101089424801a098818000408a41d100003080320803daf03d1a4809c0803c1f013e4c807c05d6b4002605b810001208022a3004d0c8006080e8a50003a080645a1b48006e02818c004e0800f5b00f8e082ec10001c900c91880eaa26564001a080323500104080180d50d000060800773238d2c800408036bb0057b4800e0c7760007c080006d10b6188012,
  0x80010f01501880c601c7c401dc0961ccb00001c81b4081342d00099c8018080bdeb00612c801408000d3080035f08f68d001008008ef05d084800c021b7c000609b5200024080030501ce18807e02252400020811a3d000c38802808010f3120fa8804e0800137042c84800e08013d5001330806a4f941c006e027ce000305a044000a20803581001b1c80b44b17fc0166083fe801a601f8ec016c02f55c000808001cd05500c8034080bb9d00053480b019517c02260800017080012512de0100a4038cd8002e119784000c0805eb7006d2c80920800ac10fe9e0807ccfe8c8003c49a1f00008080013702fda0802208847c00741b803c0022082ab8d0003908054036d980126112a34005617567000fc080090715b378805e081632500039c80260801c130dae10800661db4c003c08127b7000c4c8006080ada5000b00818a08008bd00488480180e2e840062,
  0xe86b000ba86508c005008440d70000a480100800175080050900a17d0044080e23d005774800408015f700140480420a98d8001813d3580020080020b0105288022114e7c001a4f370001005ae100002609853400182ca46c004845feb4003a0800cfb00888080500551600012080958900143c80364d6f300024906cf8001808003d7080043f007019030c08057d3017240800407d7d806fe0801b591572f480220802ed3002658803008004a31065a8800c0579000030c040e000540800c0b011e98800e080684b011554802e080071f0040808012557d2400200800c2f089ce4801e0800067078920802e080064105337c80300808c470003cc80020847f0300046080340807b55002298807a9c619c0012dc28200046092f9400089622c4005ec17298001a080019905977c809454b82c0326081cde90000e082e80e1f70002a228364000a,
  0x80340f00077481be08002830800373018ad90018066668003a195c0c001e0db6480012080014b1b768c801408084f701609480340804799004044801a034660004c130098004e0800aa90027cc804e080006d2867708008080020b01a980807c06fb280048023c2800381911f800a808005d1007fb880f608000d301a0d4817a31b788053e080159713d604800808003350317148006167cc000460800c410018e48036050bc8005026efe8004c0800f43003f30800608021350008048032080430f0054208108021dd0001e0803e290281fc801002f4fc001208003d7117630800c08435470002b88018c3b988005a0801733014814800c3dee4c000c035ff4001202cc4000020803c01002d04804e0803b590064a0800c14aef800e40806a8700e740826a06085400fa181c3800027850b40208080013d0151bc833608000c10351a880200801ab10999688004,
  0x1289280020080083f002e2880069a6de40004080413500192c801e55111800320832c3300004c80e80815703000d74800e0800511074fd880880764b80162088a107000054803e288db800540819f51000790804208a31570000dc805806693c000e08043eb01532080520800de5509bec802610a2300076083c78b000654804a0257900388c37aa0000c080064d042888800c08000c1080033502a691003e031fcc0006080dc490032c880b4274c000106ac64c40492080008908000fb0d65910048080a2b300b640801a0800b2d04ff24800408c921500008480260810e0700081880060827f5900076480069c9ee000a6080037157d44c800e0800c410027f8803018fc8800700b66b8000e08071e100103c800a080a099000e2880020821b9f00008c800a080999b005370804808006d30d0aa082400800c5f00612080e6b7322c002208009d9029f108032080f3410003bc8156054280024041e600032e,
  0x203bb4000608000b30bee888012027c9400340802a8b000654802a0800b3f40f87882404294c801800807e9d00be388044d79e70005408087350137088094080007f08001f717af61005c08011590e622880ee09042c00080810a75001784800a8d89e80020080004f0a5788803c1babd000420800abd16b094800c08000a30a8ebc803c08050c9002e548166407a300158315460007e08003590154848034080ed65000b7c805a55714800140254e0001e25df8c002a08008e10051d0808a08035ef0133948066093f025000010830c080735701b20880280803a2b000a0880060e89d4001e0800c73001c80800c1665480078035778001408000d33bdcb080400800c2500135080500800761033bf081fe080161900f574847208008ad001d70800c080001f216e2880440800b1b333190801263d454003408001e706e70c8060026dfc003e081a7050015b8805401ec4000e283aa2c005a,
  0x19b27c00780800065d51914802665d638011e0686340018080c8a100015c80c80817e39001eec81b42ea3f4008c080648d00041c80c00802ce101214c80a002aabc01da0800e5d49e438800608000c7080014b0d1fc5006608004cd020280807e087b3400ce0802f81000e1880420800509043684805e10de3800241da7e0028e3314dc0012128160000818457000220826dcb000354802c08c78b9000044801e08098fb0008f881140819009000110803a169a4c001a08042190007788022080a699002e7480268dcfe8003c3ac1e0005203855c00b40805957002de480b63785a801aa10cfac012608423a9000058806008004191dc0188012ba400c000a080468d02e530800c1d4318000c0295200030046140012008008cb880f808056080085d09259c81fc0b178c016e1a5b00010e08001cf080025107a91d00140801df901f0b48046080b4670002108146,
  0x80021d08002dd011ae500a208009a300328880300820155000168802a08004bd0107048042080028308002e3014131001a335e0c0028924eac009cc6e81400200284a4009c57ae14000c08000c5021a34801610ef18011001c708000a46a34c00380804ffd00071c805a08254bf000aa080580221d00176082022100022481cc08000711c8bc481100e857c01187cdf64012608002f90095d080a208008230116348122080145904076880480800fb3000e78802808000e9080011b011599009e058a5c00480a735c002e0809bbd000600803c0713e8003e08000df035854805a09e1880012055bc400340803d7b012ad480d408f2d6700001c82562c39b802060382e4009609123750000408040119dc00098080630500049080d8c07f60005404313800300810661001678802e080010d0574d4803c080150537974c80480817a3b00218480324ca3b00004081442500022881c2,
  0x800053059b38807e08003a10ed6b480ce08000e907b3408298080008341b71080260800c7701829c803a0800c5b026f7080200808eaf000290804817708000940842f1900049880842397f0004a0cd813f000004800608030790062f080240810b9b000898807208004c10122ec805808008e906ecc4807e1161780098081247500011880c608006d903658c8018341ef400ca08028c1002538842008029bf025c38805c08049df01a3e0800a080009d080022d0a19f5001e0804ea1032e5080260806caf0003ac80b811645400e008003716e8cac8084080316700175c80a0ac0bfc00a20812c010017b88006080035f0c91a4803eddc980000c0800e1d745e3880281906f8003c8be3600042956c7c0038080675b019aec801c080518900207c80f2080164500911080960842e5700047c802208143630038a08018080159701f2f0806601ce0c0068080085f05fd14808208003a10a55d08048080217300294080da2ae74401ce084c3bb0000508262,
  0x833f89000370807208000ad053564807c08019990553ec81a612d88802940803f3b0006e08048d0dff0004c08008f93019c880f047c988000c0800757111c00803232e3e4000a08001fd08003590303190002083b3f90001e4802a08001af0197f080408dcf9000140807f33005bd88034080044904bd20805a0ca7c40048048984005c09172c00a80a1d04011e03e47800f6083215f000054802c08011590464d48126105c3800600485d8032408000c503670080d0080001108002333f20a1000c0ba04800f2419f1402520800359004cc0801625a904001808002dd01488c803208000ad4e80008058079290001203071400140b5f54002a3333b000643aa628000c0801529001cb080180822c210004e080e608000890304c480160800d0f0075a8819a0c7c04003a02280000360820497000354802608001cf076d1880ac082aa9d0000908188080080f003e608004,
  0x1c2ec00e208051b9019cc882e408002cf00fc108036083cda500013c80343ca22400360800cf707e210803808000434b90a0800a080003508009fd049a4d001a538b58002a0c0de4001e08006bb054e388060aa0b48004c0efbb0001808021350ca20080480800047080016103633100780a4880006608002bd0054fc8042be0bf00020080016f02cfb08072097636b00002c82680812983000ce4815e0b2e8005d40808d37011628805604238c0006044d2000400c1e600002084dd670002bc801203d9180010080f86f00013880240800f4705f910803c0851ba100016880020800a97d5c394804223f63000040803143051e5880380804d5100bcd8807801a438002e02d48c0014080580d00799c8006080033771441880340802263005a30803051b85000c00817035000bd0802005c2f00024080127d212b1882ac0801345036a3081f005a0f0002a314d240024061f2c0002,
  0x876d40070080078b10f02c80e0a08d0c0102a15538004c080010f080011b1121d1000ea46da40016b357880054080d5ef00060080200807b1d002440801608006d310c9d4805a5c0160003008004070a8480804ad1d0d401c80800049073154853e0f4da0006008d64ab0000608018080169700213080500801e3d095770806a08003f11c629c80060867c61000030802c080119b0b66a8800a08013452520cc801403c994002208002f9019f088032080ce4001208003732465308214576d9800b60e8c84004c089c5f300003c802c7814a4016601f4400012080135d0230dc80367b1a700006080189b0038f48062064a60001808018e50107908042068c84021408614e90000b4809889d04c016091511402940832f2f00059480ba080c88d0001688044057590000c080023300b6a8800a080032b08003d700ee5d002c0800e21002adc803006226c004c85524c002c,
  0x805747030b04803008001cd3f08048030080067f007b3c80b60959c0009608039830082dc826a080f38f0001c0805a08004bd01802c802a080341b001388800416b0f000ba0801525101454800209237800160801ab100422480420808119000ac8800c080fc970014d0804208098a70038c48066080153717ade080724c785c0126514770013808004a3011580809e100017b07e40c81ce08001c10295b8822e080269b0580b48028570c6c002053924c0084057a9c0042046750003c0ab262f000008806a1b4e0c001413000c0102b96098004827aa98003010c82800460815fa3000e7c807a0245f8006a08082cf003174801e08006df0092b8800e08000e5153604802e080103d388740802a0f96cc030c1fd2bc0024a21c2c010a08000a7080055701857900c408001c908002410964b10068080cfa9002020815408018430073f880aa08721270000bc8190080199302ae4c8008080586f0010248024,
  0x26f300010080014b059f10803e080476f0014ec8012080161300ee70800408f38c5000048808c0800ed5089b108028080139f006d20803c19e5b80024028320001216d1e4007a08000bf02ed38807008005c900d00880260800c9d630344805a41ba1801ae2b9bfc01d67fe9a0007c6288180086bf99a40064080271900078c840aa4cd8000160802ce102445c804e080017b04c00880b6099404500001c801008091d90013748008080398b017a0480180808837001094802e31c350002092f2700034409f3800127366bc001406f0a4003c0801ab900968c803c080033d37201c806c24c5b4004c05016c001a0800e6b006e78811a17356c00a6086cf370000a882ae0801b83018c4481a20800043080004705a3a900060800a7f003ec480140eda3c011a080913d00de80802a080aa35000acc80241bb51c00060800373016a988004080243d09f810804808019b5047040802a,
  0xae0cdb000008801008001a378cb28803608003732a4fec802a08009490056888030080002f08000c7081409402608000833cec5480480810ec50002cc806608229790000d083760800dcd004ca481b8088056d000104848a139aa000740a4ab61000008801603951c002a08015411a1408802008001b117e3b88018080143b277f488004737c400002301bac00062eb1700046029d2400b40800e3b001284804e080016717aea080145b7a68000a0803dc1000b9480a408017f307a084802808002810f5a9c8026080033b080072700550100220806dc101dbbc8042080015b18751880020825b5b0001dc808208003710c77108038034040007c084154300004880120800cb901a0f484d0c9ce24000a08006a31416f0801a08000a7259b4c800ca3e13400580249fc001a08004c101ebc0802e080002b0a09ec8032080062302260082b0080031d0fc7e080680804b85001550802e080735700117c8006080007f209d48800e742f24002a0800107080016f18e6390054,
  0x2ece8401400801d1b09be548010cd0cbc001e09ad5800120a965c015808021410ac0c480f60800fa31376c883243a7c60012c08275f3000098821a080115f01ca34809e081b4730002d8803c08015290537208016061cec0030273ec4002c04ba54002a0deb18005e03d7dc001808019c7002b8c801e022200001401d0f8000a0806811009804807e080047f00d0688002073f64005208006df01b420804208011a5001f4480ba080582b01783881769b933c00407ac6ac0008081ab4300008c802208005031dd8888018266aa800660816b1d0016bc845807134402380804aef00164481f425b8a4001c0560dc001a080b13100bfd880300800be138ed68800a2c5f14000c136ac4000608219a10001e080500800b1b0779c080160371c4005ac4d760004208006d301b14480143f55f401140800e35668a1c800a08043eb0062288080,
  0x8111e9001ed8806249c84c000a085a0310000308012180024005a0800cf75d3b58814c0801459003fa080600808c27005f6080461cb3b400186d79c40006788f88000203145c0016178cc8001e08027b90e628c8030067f5c001203b29800d408000c136e84080361cc9dc00040829acd00039c80069906c00060047400005cd3df1800e20729e4000c08006553fd7ac80aa08053ef015ab88070124e4801c209800403f824bb24002a02fe90003c080011508004a301b8c9000a08000b501550480200905e400700339e40128080311902cf9c803c0800ce50045ec805e49fec00018080f8810024f080de08228830010a4800801c3240072020b6000460806d5d000fcc80300238d4008008016251bcf8c8006236c68000a0372b4007408068d700141480520801867006e88801402da6000300800a8b4fb8c0805e,
  0x71fd8000409044950000308026080078b008c3c804603766800781892280018082f5150001388008190408003017abd8003c0810237000f50807c096fd801442a5a9000188691c0005c08009eb01070880180a7318001e46ba4c005e080004704a82080080804b6d00e2908016080107909f29480c608001f3019938808c0800b65344e00817e02561402ae08027b300f448806a083108b0006e4824e081a6050000988078080e5930069988012031c24006c0805e85005b7c800408028d90790ec801408108cd001c4c805e13ffe000500805135005440800c02faf80046aa8584004801dff40006080b43500018080787b4dd00024485ec800b408023d50515a081400801db3024be0806a0811cb9003b4c80200a4a14000a56d25801223e059c025e51e098036005b0d800601ab868000a08126ef000594803846c9940046,
  0x35df94000a08244d5000390804e2a579c000c0801b59000aec80020300080022082860300093c80061c6098008aa47ef40056063008019ebfab140012080c4730003e8804608018ad04aa9c802ccf6454031e081958007e0d1bfc007e100570001033ced0009602565c004a08243f7001030803c08091ed003a18805e088b9c004a5aa558003430f3c000180211500042080035501026c803c080bfe1000804800e35d308007e08aabf700005c80905f44c4027c34a5ac000a08561e300027080124f34c401320bc41800780800035053c5880d20800aa90019748132029730018c081c7030009d8802a08038c90744cc80ce08021e502c3c88088080021d0800251018649014a08494f500005480500ea3a4001808095f9000a1c800c2435ec0036273d9000120805b6701108c835e080013d0dcbf081e8244f600024,
  0x1d04c001808005e703ce6480140800d875deb3c8012028ed0003c0c5ee80012081badb00008c801206d8700016080006108009d9027ccd0030080015107b384802a7977f0001402a00800580803e23004f6880360f0ad4008408003732530bc80ae197b6802960800c0b0233d4842408001b706defc800808001cd08002a103fd1d00f60ea9c8000422f1d000549568c80048b5de38002c08001eb0d4c208004080e39f001cf88006358b5400b408001850800337013f4500028be7a0001c0231a80036081fab70000fc800c047db400c208008294ebda08022080b91d00015c801a1e9388000608004a90800757003e2d007808018b32044fc81aa8b6b68003c080223903c0a0800408015170015a880c602094c00440809b1700071c803c080228500152c812c291224036a080a4ad00e5e081b614ea6400120379b00030092be2d00003080560b05ac001c02f8bc0014,
  0x45c54006c08097c300c09c802c0bee02d000004825806c88c000c0826beb0001948666082863d0000b880300807d09003ae880360804fd90094c4802e080576d00a5f0806c0800a310253f8800c080203302b7a080a854165000140a2a5cd000008803c0804f910119f0804c08014710137888018095b68000c0806f3d001b30802a0801345124704800208017e10908c8804c08002d70358e08036080045d071c34803608037a30026b8802c0312700042acbcbc001608000b51d9700805c0208d8002e6183b4000608015cd0120608012080064dc21114802050045c0028080013301adcc80aa0800fef01b6b8802208000593b9f0480144932f400ac14f24400500411a4008e100001174b728801e03c72c0254b1626c056808018a7008a6c816408563630001c48034080013d016404801808dccc0062080050b00e680800a0803d97000a5c807ac63e6800246369b0003008082610002f08052,
  0x80003508000430d33ed008c080f5830005b48036080082100c668805a08000950bcefc803c08080030002d480a053388c00420816cc1002c88802c080d823000770819608001bb080afc80022af2c0000c080d567000268803c21b2f0006020e4f0003a08050d500f504805c0800251bd66048084087c7d500005c806008000e30800581016f0d00780803b2300516480249f0c34007e0985a804c816a9d8000a7d0a6c001452b4f40004080f7310005f48066d0e828009e080079d002df482bc08002ef00663c800623bf380024080286702bb608030080009509f540801a080c91f004c3c800a080016f020388802408000ef017070801408280010004888094080a17d00cae08018403c50007e08cda51000054800c50e77c006801ac24001c08001d308002cf00fb3500503dca24000c105b14011e0800b93019320805c0802149000db8801c08003770080708002cbb30c002a0801723183fe8801008010e7057af8801e,
  0x3538800440808da70027d0823a0f820c00340805ebb00ddc480cc50c424000c4f5e34003e599e1800b208000491031dc81c4080650b000e2c814208cf18d00001881942d82900100514650006008174290000f0802608098f90020ec800c0e52a4001e08024fb0050f0807608013870774e480a402192c00481f22d4000a1d89f8001a0800ad9b30bb4803a080ab0b000930803608001c1016b5480621e0a00003a19a574001a11c6480024080f44b003110801208377150001648070080359906a7ac803c01b2c400f0080056506c87c83aa0ff520000a0805083000bc4801a01c44801307990f80426081520b000b0480140800cf700283c803057a4ec002e08000fb080023901def9000801b4d8001008044bf003ee88050083bd5b000068800608007d3157dd480cc1167bc0022083a8f1000450804e0e49e4001205c19000021cb04c0028,
  0x80378d0006cc8018051ef4002410a3c4000e01b578005e0bd9cc0060080e8010000fc801e080006508000670439510114080a141008b3880200714380060080022dd85d08859208000c7094d94801e0800013080003bab2299005a0801981079d7c80ae0801a350460f88054080007103d650802408195ef00022880243bb0200074080021d05714880480fc4e8000a080793f00020480022362d00022154674000209df58006408002ab06270080260254d40022081bd6f000090815c0800259961ab88050082a63d0000c881740ac01000de072e24050a080368f005c6081fe08007f728b6f48004ce09c400060dbff0002604d75c007e08236d500017880280c1a2800020802947009934800a025da0000c086ec4b00004880488c6418003c385c8000180800fef002cd0800e08003770065748094080017501737c801807589400180809995000174804a0995c80070,
  0x800371016a4c806208022e50228e8827c06ef300156025fe4004808070cf0027ac80300800bfb08df0480300893199000074801608005f30168788018080026500d698807e5089bc001817baf40026115480015608018b919d90c81e0080177700179c80dc082fc4b00015c8008080260f0812bc80340800239041844804a0801ba7000c10807ea40af4001c2762c40032080008903c24880460806c31017eec804808006f141561480443b76ec000a080008b08001c110b001003c1258c801e60808cc50007a480d2080010f08007b500d78902d208258c002808021b302a77480021d2960001c080092b030048800202dc340012081a579000140801c188d1802c0082a6530008f882b837cfe800180b6108000c3a03f000063610b40004080311909233480060800397014550802618ca9400400c5ff400202dd10c00d2080002f08000e5073481003a71c46c004e036c90005a,
  0x8006fd0089ac81522b94f801181f096803e66f9b2c00400823833000c9c8024037e9c0044083314b0000a480106e0afc000e047ec0002808022ed000ab08024a35d0800aa52bacc0012025a500010085b7bf00027080200800119206ed080040800191046c68800e0812ec50040948066080015d3444a0800408006bba4a8e88018425d4800180815e21000e28800601fd3400060d2a200036ad6d5400720a51b0003806a82000b40807415004c4882580894e8900003880280812c710006d8800c080006d058f208002080022d01002480640802203006024808475d7dc0308080042501d95c839a0b1c180050057a180016aa394c007e7bf840002660ec2c000a03786000240d2b280012080c17900117c800c18329400080807621000874803415909c00260805e2b004598804e0800f5b001e6480a00800da348b3048018,
  0x22789800023cc8fc00120800b11ab7ff0804c0794b80072080157f01302c805a080023b013440800c0f04c8002c0809b1d000650802a0800655014a148016688890002a46bd8c004a0801381007168805208038cf077b14813408779b70000f4819e0812b990008e0847408001f3080062b009429001008001070df5d8800675642c003007a124003c097554100000c80325222b001b6088c45300006480b2080013d047880803c08001250114a8c07e080079d02b07480060bf400003e0c4bedf00000480340810753004a948038080a9bb000154801e0801319040ab0803c080743f0079b8800a2b9fbc00440a6b1400600511fc000a080058f0ddb9880741410e0002208013df0ecfac803808163f1000bcc801e0800295388c90800a651f6c00300800955002304803c087b29900015c8146262bc80028089fb8000608056ad000654805441b8b4001e03e68800900800f250014b880f6,
  0x800a132231a8802e0be16400120800c95008328808008013df224228804638ebcc003012a35c001e187890000c73c9680066063bc40012080061701fd88824c7475100174053e08000c08330430003908020babd10000a01db44001a0264f80012090d23d00001c802845b9940002080026501a630802808001cf02bd4080ae9dbf9c003208003138842008010080092f850b6080623a2a6c044e0803fcd0025808014020d280012173f8c00180238f4004e080222b002698813008005a703ae48805057530800282671c80068083229700008880ae058e7c01a218a6c8015211188400b8080015b080026b02f3ad00201564b400400800d8b001adc80360800313088cf880244fcaa0001805b230006c08007cd0035e8802c0801df900aac0810c1ac3e800f810362801ec0801475001820805201f92c0012,
  0x4e564000e080289f002f18804249ac5c005a08016db070600801012a020005c0ad668001e08195010022b480580802dc505076c80180e424c003c081d5e500017480320f9bb0000406c018001a08012d1049dbc800a0feb20000e12595c002e5ea328007e08000e9615e7c83a408006470109c4806413a42404560804115014b50805008001b1009130807e195a040060316e7c00cc0800c5f0017cc801008002e700570c802408001d301c9bc803c09405c0068030a1c001e08021a1010e10803c0808f2d00f728801e0801d351447848018084273d00040c8010151bcc0036081267f0046e0806034b4e000122fa9b400080802c090008d4803c0806b410002bc801c08002d7080063d00b37d003c0bcc34001a0803259003f1080240872a910000c8801c5dff300078089b03f000060800c36c3d800260a31b402ee0239e000ae0996f402d6,
  0x7f0f80104028af000de08b7f1f0000a48012080180701c57080a289306c002a4ca1b8015402f31000267c4bb40096218468002e2463cc015e1157c001f008d5a003145d95180042355b7c008208031a90240f080180800e7501800080383ec57000045c2c080012100001152899c802abaca50001e090c3c1000024800209d270003a0a69c9900000c8062080258d03996880c008496cd0003c8809c0800083127c6080b81e21f000c00803dc1001dd0806e09b404003011a6bc002a071aa0009408004ff0089288020dae6d8006a08388fd0000b4805a0800259038c70800208000fb07f5f480be3d67d00026baa93c003a14409000780800a5715dd4081f40800d035f3a5884061f2b1c015801bfa4004ea8890000660817a7d0001c4800c080078b0085c480280712bc000608006df1820408036,
  0xa5dea8001210932c0086031fa8000c4833a0005a07adbc0042032cf8000401afa000322a38ec000408583f70000548054a4760c004208003011fe738804a84b744006602cea8020408089230055a081440a6f489000008801008005c900b1a8800e0807dfb0004fc8040080103f0015fc803c08000f13e3dcc80380800071080010706a9f5010c098604018e08129e3001040800c080134f3678e88076080571300030c80127cbe28005c080cbc3004a60801e393974009a4d63100078080059f2653808012080019907997480600fe00400aa0802287020168805408001c108003cb00e621004c0420a801b00800053080067f0333d902702eb4f8004ec02eec0008080059900e1dc802808000f10453e4803008029a70035c4800e080028d3093d080ee16fb84000c01c6140038049a9c0036080ae9b000380804208010a50034048072080aa950035c88078b4e9d80058,
  0x3cebdc006c0802309002444805a6e782000040274680020080689f00b8e880600801e9509e8b8804e06fd9400042eae2c0074096acc00900803cf7017f2c80120803833000e38800408002e78b5fc0803263e26c00f004c7cc001835a74c00f640df6001c0089ecef00006080aa0821ca700043c81fe3201700120027fb0000c080013343b7a8809c19ee000052095c04006e5c0a80000a08001c908005d10080ad00aa082168005a3a03cc004008003a900e364801a1e86b0005809d50000de0763a4002c06cf14002808002813d5e4c8060080202d001644801e0fbd60001e08000fb0800185015235003208000c103430080b80805dc10015f0803608001cd00b934802008003710279d4807643aad8000e080121d000f9480ca0a53a8022e08010fd4fdc1c8084085da2700027c82ae0800305005c0880be08002d71e3ffc818834b2d4012a,
  0x21e88006e290764001e0809167000200800c266278000a081545d00057c80120800f7f012f30804208033eb00131480028615c8003008006fb0627e8801e4f8afc011e1242f0000e129514000c4c6774002208063770004f88024080001f080011909f331004a080bdcd001e4c83c44edfec02e40cb6fc0174080575f000adc809a0ff750000808004c10203808028c5a570001e08006a100f024800c081a0a10000e4803002cc3400261588300016080015da1de4c807a0801f990116f08004c0a0c8005c10c1b000520804d1b0003cc8002019ef800040802275096360800628b21c0068074314007e251f08003a08005930034148032078350018694fb9400e2203b2001da08007f712ae8481ec061fa4021670a44800fc0575d0005a08009f7001734803c3fd0a400144c11d40058080bb61000c9c8020,
  0x8000f10ee5788018154ba8001e0802a5505a6e48014080314b02131c801609fbf8b00001880120801db301fb5480080800665002a94801e080070900b6f880362e0ae40022867d68005408020b10fc090808a080086904c2fc8020081216d0004ac804e08010bb0f64a0808e086471100005480380f299c007c08007ed07fe6c84bc080030500a2b4808a07fd700048bbfa4000240801b37149f88800e02925402d4080125f000cb480f0080161310beac80a20816ceb001950803604b54c001a0edfd0000c087103f000038801e0800425038d64806c080975b00076c801cd8e4b4002008306fd00015480280806c91006aa480140802849000bcc80120801b23007630801808003d7060280800c2ebc080030082242d0007e8805a09e054003c22e22c026e0800acf130e008326befa3c009a0801229096180804e080359b000594823a08090e90024308014080015d0ae278801e08070a500343c804c0811255004a0480ae,
  0x1ba470003c812c58025249d1cc03b63bea18006003df78009408001bb0b68808030548ee000141509c800944c83f0001e07071c002027649c000c08b4b2d000044800a02bb180044080035b2baf20825c0802395000d388014080064973d9c0806008107a1000a00800a0800bfb002db4804e082d5950002708024027d38001408002390800265022761002e080aec5000654802c0ee18c003a080021d10a8f88002054f14008208013f9035550801a319f3400d00807e2b007884800208009550032c8800c4756c0008211ace40026080191b0022108034072468001408015d70067a0827c085acef000088805408054110010c082461d9c5c004020a2ac00720801c2b0684308048083b4770000c08032080fabb00020c802e1cb600008a74ee3c00ae39423000b00800dfd001c3082dc08000590787a880340800175133e308078049c200024,
  0x9d01b800143894e0007808003f1003b5080340e3118000608171610000b480120807dd500eec8801e0812cf7000a74801e2977e0004a1a4664000608006cd00a0c0807808097a5000250800a08000710c1e0c8036081112b0001b0801a02d6dc001807aa7c007e082e8710001f0802e64e51c003c0802629001f448038084211b00049c800a230c5800204cbdd8003408007eb025050822208004690ed7748336080a52b0033c08236080a32100483480846126dc003a3c7608002c164200008486b298003c0802dd3008c80800a080aaef00075c803208000c114c0c880120800355004534806c08000c50b98fc80046fc9fc006c080011508001c105718d001226d6a8001408005c90127a0802a04532c001e08030fb0023308016020b44001a0804bb3021890801c080110b068148800e0839bbd00004c81ce9bdd00001e185d14005a04c67000782662a00118,
  0x28cc68002401f95000128462ac001a080130700aef8802e906474005c2cfe64006c0823b2500006480be66fb70007a0805e490006ac80760f285001ac080147527ce0884f803bd5802bec1b8b4003408013ff001224803828ac4400040804be9014874803608031270155a080ba0800d0333c864801808064210004a4801a9d8358000408007558715c0800c0800aa900b928800c08003cb5fa0908014080009516b02880665f73a4001808001f30267f4800c0cf92c00f40802881009bc4805a08073c90013c8800e0216940028080429d003e34801e080f42b0065d0800e01ed94007608198fd002238801e2637fc006e075850010c0803c010159a8816208079f700d56c80a20a6830068009de100004069288006298e61c001c01a034003c083450b0005f4801e080067926d8e8801e0801ba70f09e4800e0802f4d009bc0803a0c950400a2,
  0x80059506f254801c057e04001e0800bb962679080204743b0002a08621af00005c807e3302c0003408009430ff648804e0808441009aec805408007ed002fac807408005d51118a48082bcec3800e60801f91000b5480fc0692fc001c95a45c0066080018503cde0803c080017508003a1013099000610713c003808024cb0007048078a9b84400d09c99e403b665f690001e6cf3dc000c0828697000914800a08ecf8000e08015bb063364804608001fd0d4fa0807a08126590000dc814a0808785000c08805808005fb0b71c88050603938000a400d04006608016a9280de8802608008ad001e04806408014cb0260f480321a8c7000160801afb0b45dc80140836799000104812a0800eb900db18800608008330028bc803c081635b00204c80620329c00016080008901bf3c801295fd900060081eab1000270800c081365b000348807a026b1c0088073d6400245ef47c005a,
  0x80002f080006b06cc95032208518ad0000a882c001f6d80016080ac7f000a8c801e080003b080045d13f831001e080025f428cf4800ec477980046080474b022e6c801e08ccd61000030807808002a5014e80801a0806bdb000e9c800a08023f302a2888032436bec00b4080491f004a74802a1facc8001c08011a1368ee0802a08008230076148020117d6400241066ac00841a3bfc002a08002330090b88042080008301d984809a08004490525f0816e080291100083480fc080119b000d74807e0804b8500eee0812202186c00e20800595aa899880c613995c0020066cdc0094021cfc0056083a5dd0001888060080a64b0004a8807c08000c1013d40802c080800f014f08803c0802821000d3080de08006d90043b4803a028740004223c5ec001414fa7c002a08000fb5e72c080340946f8018808022750382d8801208010bb002f0c808e08008055b1c5880ce080004708005ad06683d004008000b58889e480260294e002ee,
  0x80e323000784804608006d302c11880360f8004002ab7e17800c6022c5c01740c444c036e629ea800b2080030506bea4806208a680003c13d0d8001601cd04005a08053630064c8801264e3240024080116f0015b4800edb42200018064b50000c6af688001e05fedc000a08010a5001d5880380800283047ba8816c080008b08000ad022bc1026c0801567022708815408099290036c081020e01fc00b608008e106cfb0803c02373800300800b9b0c3bc880e40800067044110801608071fb00020480241eb0ac002a08015970a0668803e0800709004cfc808a08006fd0ecab8808203f2dc0030996ef400481479cc0002081895f0001a0808208b898100009c81380805fe70028d480f0080417700d08c80149306dc003608080ff001fe88066770bdc005402734c0006264a58001e026ee4001e08000b516d000804e08097b10006948054,
  0x596b800421988dc0012085689d00003080c82800007225b80806613a9a4001e0801a3500bb18803c04930000902b8020000a08029a100563480560b9660005a146ad40028088f14001808006c501d0dc809004ce84002a0ba258002c8e9d2000ea10d31400e2080062b031a288050039598004c080028103aef08230043db0051c24d168004c182e20004808b83000320844c450001cc80700816bb9001bcc801e0804f810307b080c8081caff000080801008001390214208014031a98000609a0e4000a08199190011b8804208005e700a71c805a06fae00008d542700018ce5b2000940800e591ebfb880b602b66c00a01bed54002608000594346808048080085d001f70801008085e1001a108024081140b002bf880140801bd7028d60800a0800fa30082d4807eb49e70004a08011d102996c816c080351d00048c8050,
  0x801b47002bf881880800a8b012cc880180811539000f9880d21403cc006a2862c0004e03af14002aa9ffb00080083391f00007081ce08029050bd86c845008044290020748010080e9950001a4801e08002d7055668802a2775b400120832c3b0003c0800c08142370012a8803e60dce4001c05c3f4001e08017d51e57d8801e08001df771c548056021370001e08054fd004004802803df5c0020080079f0071fc820208400000563eae2c00220804db300ad10800631f7040048080403103a3bc805a565440005a0a482c00201639b40004116c940056a4577800100824c53000348802a08003cb005e2c806c0800a9f0bfc34809608186130005a080c8059dd0037c9dd508001a08000ef01d584800a1152f000600800b8d2a60f08032080048100b9cc804c087bf4005408001eb080062f00c45d001e0800c730035d080e00800dab3f3e9080607ff270007c,
  0x800aed007d0080dc028cf8013a024ea404f008030a9076c5c80180a00ffb00000c812e364118007228072c00040801e71003c54805018655c004e15f2c00046080285d04a2a48002776210012c0804e9b001e0880760804b0b03348c804808055a900bed48006080005308003df02e891000e08194e90000a48042239d10000a0800d790068dc805c999d64000a2438d0003c09b98800980624e800ac08414d9000330809e080220f0282c481b413d94c02360800727057c40813008023330ad6a0836008008ef007fe0801208003f14e8d24804a03c628008a080df370029fc806008575b9000214801e03d3a8001008005290ad1a88006080de4f0005dc8014175fac001e0800c25007aa8800a0801d2100b61c800c080a9a3000234800808016f9189d7c808206be68002a0800755037d4c80620827023000190801c0812c4900385880020802cb3004ccc800c080392f0003f48160080599f000dec8072,
  0x82acad000d0081de04614c011008076b7000304801e080045d0a2fb8802e08004d5004e848030080da230070d4800ec3727002621dab9400845cf484000e4df578000614fb24004608024d702d5708198117c600152082624300088480281712f4004409498330000348016147378004e1ae92c005004624c00340800ffb27aac4800205425000064e92e40016880d88004e080b683000354823438a5ac001208007bb2724f0801e0804937000ce4804408005cf01f0ac805a2cd6b8005a08002810ced2c80ba590570009002a8b000180801d690056c0800c08100a3002258801e0d1fd4000a08004bd00fcd8809e0802029000a4c80820800119022668801a4d638400280816ae30000cc800208024bb04d7b0805e089736d0000fc809c080f38b00111c80f0080002515cb4c800e0802e190007a0806a0804ac30003fc8008080031d6df3cc80606c0184007e,
  0x3a53c000c0c1e6c003c08002d7034bfc815608003f50072f08038080057702618081ea08002516cf09c82e808114010003e4802a080263b016f68800ec2e22c018a100011b80a1f880120676ec001e08023590074b880328e3ec4000c215f6c0060051434001008015bb0034a4803c102b0400380800c9d00f49c801e084d8750001b8805a080475d0117c480220800c5b3406808078177bd0001408006f100698880c613e89c00960802fcf069310802a08007cf0aa7ec8198112904013605d3c0008c080205f16d8a8824c08005fb11d23083c40809cd90010988038471698000a05247c002c04e35c0010031ca400323ca7080018585128001c1b2040003c125148001e028c8c000c1837a400300800c73112e9c800c08092d700039c800602e95000de0cfdbc000c080011901338c802609253dd000010801e08016d31aba2c820a,
  0x12abf40004080023b03180c804206be080038080172701109886f41f6a1000aa30bc240004086082d00015c802c08021f1006dac800608024410037108018098240007008000c7065e20809e02c7d4007808000c503d7bc800c0808d9b007ba48006080486d003070805808074b1000de0801a08021490411ac80460802ba5011be080060803a4b005244802a0829e970000c08024080105103a93880cc08007730f3960801a0676ac0016049980002a080556f00aca480380806c2b014524805e080838f00fc00806e08054e90006948100080011b3d3cec80f2080016f015a40802232c51402540e32c401da0896f5300002081200800fb30011e0805a08008dd017b8482d008027550083e480340800647080079d00261d004e0803413012e88803008000a308002ef055b190036080035b02b44c800e0820c2f000f20800608041b70004948010cff3b4002c0818fc001c08006d302fcdc8012195b40000c767958005c0801871028ab08022,
  0x4630c8000608013eb00425480120f92880068029288008e08097eb00185480780dc64401343b0ce4010e05d3e8013608935a5000024818209c78800c46cc6c0002c080049d03b9f880e2080823f006e4c809608038a7053fb88068c23818001e081eac9000274801608018d7060cc0802c01c2f802f208042e3005ae4801e080201101a178801a0804135031e1c802e08004a30b56f880146999700004b1c25800180fc678002c0800083070a00804c080138700265880e098e6880214080050b099a8080ec0377a802889b0588007c081e335001620810a0bdaec100000480607c7bf40010080bac1003b4c8036081f0f30000c080380814a6d00037080160823cfb00018c800208e701f0000208030087453d000040806a08084f70022a480aa0801fb5015d5880880bb9f8007e080832d005c94801e080163d03b010804e08005bf00c324803e08014e7000fc8800c08040db001a208006,
  0x5b4f50001208012530646948066083ab850006408046080074b5ae04c8008104aa4005e080097700f0d8801a46d09c000c031024000aa86588004a6c0e0c00420802513021d9080120801c130032248004aa8f44001e08028c10032e880026b71fc004056658c01ee294908035408004cf00508082e20260bc001c08004a924ffcc8012080007f09dfe0802a07a88c000c4934f400080808cc50023b4805843bd44001e0800a3d0a9c98803c0800fa7002e8080b0080008908001150301a1000a0802417002a248012080a4b9000f488030080006704675880181862b8004a08bf9bf00004c809a0801b2505001080660803307000a44801208007e10284a0805667cb14002208035dd036db081dc0438e8002a080351700193c80ea08005f3005630809626455c02983264fc01da03e0400014d7945800600693c80048083bc330002f8801608002330db00c802a,
  0x7fd58c001208006c501c1b880142f1470007226fa0400ee08018f5034710800c097bd8000608025d9002c7c8002080004398b86880360801ec50067b480b808040bd02fbbc805a17e33800020800779033d4c803014ac4c02400c93edd0000048498dce0ec00ae08039eb000f388010080024b043e18800e2c01f400040801d870bfea4805a08210b300057080062b3d04001ecbaf1800260817fad0000c4801c080002f080015d081b6500020800b7b0043c080580808c1d0022b0809008017950128d080180801d7b003b408018080f2ed001a7080807d86100022329cc4002425e93c0014034c2400c6c4e8b000ae062bcc002808057ef006ef4800808000890d78348040080015b08004b1032c65001e09343802e208008db035eec803c080016708002590298bd015c08003d701c76481ce0e60b8003e0de49c006ac8dd6802580f1068003c0b5ef00032411f7c001e,
  0x802287035424811a0ce7d80032082edb90000ac86d61d119800082452280064295890000609d11b500000c800c04b03c00322fc6c8005e08885400144c349c00ea084ec35000170800c080118d0042b8801e0923599000014801e2000005d2eda0c0163fd29c0024b5524c008c584d2c007005d444000808008bd30916c80c008002cf00689c814403482c0094556584022e080401b021318808c0801a21008200808a0bd65c003c0a129c000a080015b00f8a08038085a4090001d0802808014b705eaa0800615965400660800b1b54cc788066052a0401025dac6801fed45a34029464092c006e0e7328006008000e508001991e3e4900041b0e10002008aaa790000d0801e080008b08003f50a489d00602e381c0034080d7b100063c80020804fa9009f68801818b728002e0806ae1000bdc801a208028003a08032cf0137dc800c,
  0x8c5ac8009a08097cd00078c800608000615e82888036085377700006c8050080ca4b00055c811e0298b0015c042b28000208014cb01084c807008a85330000248044080122b0029cc803602d26000420806a9100472c805813953c005408023330214d4804e08e1c9d000078802c08141d30001f08030080594b000b5080460800f430ce39480b02cde0c00720800a9f0689e080fa080259300384c834a08b83cf00003883f026b918003a14517c00180808a77000954801208003550047d0803805e780002a030f5c00402db09400960803e23000480800803bb10002e02904c00380b339c004602d3a800082f9af8002a18c1fc000408051a102a5648038ca279c00460551d00012023724004e08021a1002df080680266e000820a1777700000c804a03cef8002e0802b270318248044d4741c003c04984c00160b6700017a,
  0xcf1f94009a08035a10011108014080044303c09880e808067cd0033d8801a03ea4401360bce08008a24a404009008a5f40114098617b00002480380800281a7df34809004c64c002a0834df90004d880160e457c001403cd94000c08012b30011d4803a0800dcd00103880380809f6d000ae880400779b8001408019b1001fc0803c14b1d8008808bde3500001883440310d0004c080325d0174a883b0081f381000478803c08001991a6140803608004a301cd9c800c0803c110176ec801c080dc9f00018c805a5b44900002080048b0846ac8096080006b0452e080820266c4000c080ded700075c80122ed6a000e008003a101366080040801723000c188048080483d00a1b880360bc6940006c1d6d0001e08060110007bc80500800a610e124480340800a8b0192b4805c0803eff04637c8024080136701230480460801fb50029408048086078b000150808c08156230003b8802e0800c0b006e4c83c2,
  0x804f91007614800608000a302899880a80804c0100b7a8803c1849b000501094f00010080010f047490803c0801b7f019db8807e10a3f40092080008903e0f880160815bbd0002dc811603db80003a0800107080055d0281ad0048bfb83c005c56eedc001e080041b01a1e8802408a12c700004080420aa60c00be080016f080028101a9410026081b91900011c80668ccd6803de030314005ab6a56800400287e800140800ac10020b0801608002f90fa35c806c08088210007a4803628746000d2dcdba400b608004492331d080dc01cc080102d781940182080094d00c1d0800608006a323d76c802417eb5c003473142400ba080035b01332080029432d4003408008dd626acc804445bb5400820807e410009d880840801e890344a080080601d00064080160901ab0884b04fff380020080011920e058802e09a7ef500000c8032081d4cb0002d8804802f468008a,
  0xdbbea4001a087bf31000140807653c37c00b60bd7b8006408007511438e0801e080651101395c805a081199b00159080129d30a4004a0817b670005088006086701300010c806a0a56a80302d1e6f4003c1a61dc000a1397b8002c0804a8f0003508046061ca400a20800283009420834a080042500519481d201eb2801bc3c57f0003c08018b3004008800846124800220800dfd3057cc80260693680012080016101f70c802a0509e0002808000250800049091471401a1fc15c005279042800960800c5b633c24804a0812a5b0009c8801e22d18c00cc08210670001c4802e4ebe680024831e40000e080317300059c81860800a39007b0880c608002c5016114804c080038b01422c807e3ce56800301aa558004408000950273d0803c0800373013df8830c0805705012980835a924db4001608018c7012a20801208016db002a9c800c6929040030,
  0x801c3d0012c0800e08042c5000ea4804c0845bbf00003c802c0804e530159bc81086981140324089e5c90000bc813205b7c801b0080224f000c08815c1231600040080d60f0003608008080758b000230805a080028300b4dc804090ab24004208528d9000078805408019810012f080300817819001dd0806c080014b0125e88120112cc8007a0899cc00163edd68003008217b700025880781d5a88000208120d30002b4808e0800713013f98800e01a87c00a005d2c4000c051cfc00a8075264010801a5140020080017500cfa480a00f7c8c003008002d70135848038083bb8b00005c802a0848f4100041080a2339d040028080ff9d000aec81fa08001cf08002ab017309011a080197909264482be08161690008a8813601c9a4014c17d8540006082cfd1000208800a08000df080052703da7d0008609a6c000a0810f7b001cb080323bf24c002a080040797ad38800c0564200016,
  0x37230c00901eec4c00a40803e09001384803a0640c800188a3468006c7815c00092081b383000454800c084600100008c801eacacd800c082a9f8015c08014b70203f0805e0302f400243891cc001e081d201001b30800c080013d07aec88002081d131001514808a056060009c0b36f800640800b7b04abe08072080b9cb00015c80240804ec1001014803c0c0a2c00484e83c40026026ce001da3b6e6400b2080c70d000708814a0823d1f0012848084080363102ff3480240801c8100e97c801412b404026408fdc6d000014815c0801391001afc802a08000c7080020b01c9a9000a38a8c4004808096d300509480440800b4700a03c80a801be24009a08030c7018e58800c08003d100a860807808011390039f0800e08dd0f500002c810e0800e7517e138808808018d90060d880b40802d650009c0806206e3b40156080438b0112708022080015101734c80180800fa3001ecc804e,
  0x8016e100187480ae01d40801360804639031cbc803801b8140036081b9d70002f0847e10ab140068a1950400220805125005340802a062ff40050082fe5b000524804c080032b00605480120a047000500800b5d03cd908126377c8c00a20800ad9003560807605031c003001c41c003c653e5c008a0800623029778809608000650e92d4805c081abeb00161c8046080001f267f7880440801c8b0022f080100eed10008a0812599001ac480e40846f6100012c800808681a700016c803609fc3800660801145030824818408013eb00153c8002080135d0016c080b44b9bd8001c08001f3034b60801412a9d80016080056502e26c802c043d5400460290e8008408000491627e083680802141001870822258db84013837e95c00040800a8b027ffc80320801231033f7080be08020e3003d8c8068091483900003480360814aa900120880460811d3b00134480080802f570008d4807c,
  0x1a2a0005e0e5df4000e4a3fd8015a0b4864014a321b4001741aad38019841698801b001eca8010808025d9000c18819e08728f90001d480ce082060b0000e0801e0801855014df4801804ddc400220355b000024379140018081917100064480700801d990c36cc80020cd1c8001c0800a63c937e0800802731000480800581003d40805a08019b1040664801208003a9037c88807008024850119b882488e74f803a60f2244001a507e080010026ef80090128508005a080a8c7007644802c29542c003408000e901217480500800cf18d38e4801608001f7008bc880380e2a3800040800c6111f400812008001a501d4c0812e32113c011e0800397071808802408558eb0001208024080229f005898800e08031d500055c80101c0ee4005c0801d750007ac8030081cb070000dc804808882d3000034808408017c90104e4807205a428002a,
  0x80013904bcfc80320800a850030b880ea08003d10745fc800a08120a9002040800808000ad698390801e08009a91d84a4803a08000290e07008042085bf3f000114800603f1b0004a62cb4c008a080014b018578806ab6d594000208018d905da708022086ea4004a08005d103071885500800445529ea88216080064109921c811408049c000659fa78001a25b5fc001e020af80004d756200006061a1c004e08018b9007a8880500803e81000a88807208131cb000904804803cee40012080098f002740803c280598002e920f940228080021d0e2464828408031db00c3d480100802b970016bc803208003fb08005ad0045b1000a08e83c0044b973340046080d181000f1881220b82d39000004819c0800241006edc81ca58767800a20800d3f0ed6d4800c0801039221824808a0800c5b087e38805801c4b8003e27e674001e080399502300080463a6a4c0048024dbc0002,
  0x801271004b2c8064b447640006028b7800120cec1c00020801979000c20800a080391d00059480445053e4006aa81e900156080101f05454c806824797c0030038cbc005a344ba0001608292e100023480fe08729800ca081bfa70012fc8174d22d6c032a080ae2300aae881144328400020085c6e1000280802a0292640156ad6c800012090f0190000448024c48cc4002e0801369000eb8805008003a1007888803009b91800169fd77c000e0270500022070a0400320a1968007e0523ac005a122f1800c408000970800239020f710006d969bc001e080008308002830a5169004a0825b850000a4804602ede80194b26f0000b4080032b180e78825084bc280188430c180256080089f0d0764807208015b502869880440802abb003170803c080199300bb48800c08022090007c0803a08000f107167c8026277180003a,
  0x801b310ee34c803608002830ac2e8806c1870900028439680000820dbf0000c025828000c08003370502c0802a1422bc001246cee800c0151b5804ec08001fd0101b0813008006490c89d0804a14852c000a0816dbd0003d88014080034701c640801c0911b800200801da500146880a8247318002a08004bd7dec8480760801df90585488152080df1f0007fc80066f06380012080b32d00046c8076142e18004406a9d00018080006520d2c080300800509013a6080460801a23002a6c80480803c1100147c800808058bd02aecc80160804937001ea88008080007106e668800408055fd016c5080060804603001b6c804e08000a3267b2880d4087be0017a080007108000ad06f075005208005932c37d884c401e2800084080222b002e48804e40accc000a080bf710002588036080035908006df00602500a80803c2900579c81380816aff00093c80a408017230024dc802807d784000c193c8c0008,
  0x379a8001c08000470987f080c6080090776904480200266d400163614e800380e9db8003c0800065133850802a08001c9021e0c80340dea74001207d310002a0801127264114802c0802e3900301c80460800071020958800611073c002c080046949c81480ca080955d000780800c9d5888000c08019490030f0800808001910b17408024080fbe30003388016d8c5ac002a08036070016c88006085101900023480f608002a10b0e80804a080340f0079fc80640800c410056648072c9e4c0003c06f738003854510801ba080035f006cfc80a809f668100000c859a080008b03cf6080380801f7501e67080043b00e8000208040db0245d4801e088e680064038ca00090080023b08005c9007ec100020802135015acc800408003b310e2ac803804711c003c01e80c005e084a585000030803608643c003e055b680034080062b02c040801a08020e300919480041be9c40038,
  0x80013903df7c800442a7040024080094fac22f4801e0804bf102a0a8806c10cc800038080025700973080040a5fd8002a21d4dc003e04be68002803fd38002a02a93c00602ff5bc03c808259df000074827c01efa4002e022dd00036087189100009c802c09d440900001c80700800e8f38bc74801803b814007e1e546000029d43b4002e08003d10a4f4080422d7974002c2194fc007e0800347a7e208800a08009f500179480ea08031db00060080ce08009f7144a8480ea54757000160810f6900012c800c080202d003b34800c0805a4d018534801a0804111015e00801e251c8c001608015050012d8803c0800851003c608012080051718c324803053816400740800b4000a080039700b2e0800625e48c0020080156b056684801c08024b503f08480180801b730050048036080012508001b70b3281001a0801ca50008bc80220c07080822080013d0800329022c2d000e,
  0x5610a4005208ce080074081f8cd0008c0804608000e5078e4c800e080b40d000268806008052c900aca881365819ac0050080071f001f7c8250080006508001af0e32a50044080392300206c8028040254017408000831da4a480140b1b8c0094080875900074480080430b40036081ed630003e0801608000b35ab724831a08015bb000c4081ce4e0e44000a080015b012930805c15c3280016080854f0155dc80320447e800040800049062dc0803208002770062ec809a1849c80014080065b024b008010080006d039ae0803ea4aa4c000c498f8c00b2082f8a30006188086374bf4022608019a9000c9080120804d05000444804430d2ac000408076210005ac8032b538e800d8023ed803d80804bf7004d788090021a88004c08008ad004020808a082fb0f0000548012087597300007880140800ce5140000802a093694006c083637900049c80300800b2d0a682c8046080bbdb003cd88002,
  0x8001d31aa20c81060bfe80004208002870d88dc80d4080268f03d144803cc3dbec01482cc0ac00a20800577071e08801e08445cd0000b4805a080207d02f0588048081dcd5000dc8809e0a1fa4f0000148016080020b84aaa0810402dcc8002a086dd9f00002c801c33d044003c080c01300372c826c0807e55000214808462b5f40094ddb17c00e601c240000a05493c017c3a430c0030d123c4002203c8d0003208041bf001334806c1114ac036c05638c00045a11340002979270006a0800029080020b1ae8fd003601b810004e0a0128f00000c8098080615700bec4801c08004c7007464801e0800313006750804e10fd4c00140940fc002802f54400980800d8b03074c80340804d2702b794803c080ada1000e94801a0d1ee801560805a2f01177c808808599ad00009c807a0a9ee8010c080007f067710801e080023b08004cf00b2750078216c24002c,
  0x34a2ec0090080015d046464809e1cab70002e08002c5021b7c802a2100c00002080468b0007dc80e408099bf0006a484620832953000110803a01a16c001202d6d8006868e568007008318eb0001388056081b56500044c8016538a10015e55699c002e080016f015fa88002080425b042ff4803a0238800066038694000808069b500027480a6080296f037ea8801a08007570110e480342fb35c004e081073f0001e080260800175016324831c080351d0128948036080018523f8b08048080326f02a8a080800802acd000620832a82e52c00ba020bb80004311c100068406900002a39b35c001e097670003a08006b90023ac804e09d26000781a35b000320807b3b000d0c8028080006d26613c801808005bf08005d1002f65006092be54008438888400621bdf00010c42a698002c0800f6b007310808a03693400648100240014,
  0x8006a30e19e8844e08b86c0002494bb8003a0510cc002a08faa77000060803246108c006c08001fd016544800c083f3d90005d480d00800ad901c764802604052000a2cb36e40118091021b00003c805c0800d79001ef4800c080686b002174803a14e278004208011ef32a0248020030a34001c08002570236ac802c081bbd70004fc8184,
]

theorem S0 : RSFrame.seg 52999748000000 52999748998856 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014001555510400555505555100554551445455451455451515555554555555455555555514551514554415515555515515514555550515515555555555555555511551555514555555555554555555554555555515555555515555555454554515555515554554555555515555554554555515555554555545515555550550555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999747991808 0x0 D0 7615 = true := by decide +kernel

theorem F : RSFrame.finOK 52999748000000 52999749000000 52999748998856 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014001555510400555505555100554551445455451455451515555554555555455555555514551514554415515555515515514555550515515555555555555555511551555514555555555554555555554555555515555555515555555454554515555515554554555555515555554554555515555554555545515555550550555555555554555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999748 * 1000000 ≤ n → n < 52999749 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999748000000 52999747991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999748 <= b) (hhi : b < 52999749) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999748 52999749 RSData.cov b hb hlo hhi
