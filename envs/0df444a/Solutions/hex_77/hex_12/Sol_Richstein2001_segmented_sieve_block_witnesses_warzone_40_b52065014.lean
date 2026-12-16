-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065014
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:39.901501+00:00
-- url     : https://prove2.me/submissions/2dd5218d-bbf5-4277-8306-96d6b4358e2c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065014. Every even n in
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
  0x80059308364480b40936b290000148064109b54008c080029502c5c48022081fd3f0008108014141e1800280813f6d00184880501f848800e4080014b09767080060808eab0050a4800642db9800401d1d680024080415901f4108060800d9000a2071c34004e080009d5ba4f080d408350770000e8815014bdc805b86eef5800881587a8003c05595000240803635010908801e08003b3014c4c8008058edc00060492d0001608005fbb7c834802008013190011cc801e08027b3000728804c08c9fe9000030800c497118005c080041b083660806a04344c005a071f88002c862100008a06101c000a0802cb3001d88805008070cf0004d880220800841003a7480560800397041ed8800a0807b1d000834800c0a6eac300000c8024080fd31000e0480608cb05c00243b49e4002a08000ef08001391f5fa900120b573400668047f800441e23001604,
  0x80032b1a022480160801a21000ea08096080dfab006f9c80508826bc00640622bc007408215c900088480400801391222da480140835acb000844800a08021410083e8802c04b59000280222000006080155f08919c804e0442080044080058f002d5082f2080007108000a7be101d000831d73400840345c40064412a4c000822b13400420e8dd8000a0802b4b01029c8056080e2750062a8805e0221340018080103d00390c804e080ae5900cb7080143dad380040041bf80044080365900a90080240220180028b798e801c80800137012a08811c0803b03003be08072080b48b00174480b20800b7b0016f880500803ad50286188048083b6030001e883300d325801120b72040012037c80008cd04968002808004a3249618804e08001390160d4802a08013f90026e88014044c00005833165000f0080ac4f002e508068080bf6b0001a080b20800a1f1ae35c8140,
  0x824575000120801e08000ad080013304758d001841070c002408020ff0013d480180800bb70557f4801e0806ceb0006c0808c08007cf07be38800a0827877000bc480243a0f4400320806781000508810e06103c004801a2fc0016063810002608007bb006acc80340950f4000803b70400220801b470ecd188078024f48004a080a7b9006fc480ca08051b902eb3080200800529003a30812c08004430131188624081e8cb0013d080d80801fb501cca080700814953000300803220fa1400160893ea500003080920800097029f2c801e080006702c830800c05b318000a080321503c81c8024080013d03caec8006b76e10006e026b940010080c8d50007bc805a085f2000440a10d800460dd214001808173ff000d14804e080003d0800083048301001e01971c0200082ed3900007c8010080871d002e748086110728004608016330610d480e46e86ec01ce0c3198024008000d3019ff8800e,
  0x8e7a500048080004711b48080e408103490036c882146b87d001947224380042080291100751c803608007ed00a01881fe0801849002e34822e049e20001208000e9030afc801c629a8400180800653020424801208000674cfef08036360f6c00540800709004d648048080377500df5c800c04b66c015c08141af0001a480360800acf1a109080440bae080016080013900f0fc804e080015b08001eb020ac100201d5f00002e08000bf02781c8032080c88f0008c08018080a60d000a90803008017d50754f0804e2fc45c00220270f0003208283df0001fc80120807aed001228811ea2cc3c01400804ce70009d482520275f803221bcffc0044084df6f000274803008139150017fc8076083eca500009080b608018b9014e4c80f0084f1e900010480160808f230001988030081cfdb000258801e080029507abd4801e080143b00618080867684c400ae02f168003407a0d000780801247074f408030,
  0x805921026c0c80ca0833e1b0005a080120800d2d01ec5480a2080025729f928807a08001990211b480a0081d04d0000cc8024084009f000054800ea5bda0000a11b59c004e08028f7007710800e08003fb07028c8028093149500000c8024089634002c06e59c015408003a1ac38b4801818e394000601c800006e081b647000a0480820800ae5abf5a0800629a57c001208009495130f080360819e1d0002f48002388e80002e045114004406d7ec00105d92ac0026bce8b0003cc83cd8002e08178250001bc802a9a7dd80030081b671001e48841474a780021820fc3002269c1644000c326964003c0869d0d00003c802a0800dab001320802a0806e7b015d448024080016101cd04800208007d301238080240800f5b0012c880660b5f04000cbe0d3c002809917970000248042083880007a0aed6c00160849a3b000060802608015c5000e248102,
  0x800a990400b080480842eb70000608002087563b00002c802408001d33352ac803421c68400aa02a1a8008a0802db504c1bc81420815eb300174081020571d4030e0803bcb02c5a0801c019a28003e08048e502bd14800609ade0006a0803037086304800e08005ab015f10804256fce4003608000e308003fd00ff81001808011d1172d30802e08017ff001ddc805a0834baf0000c0809004d160011a054dd4019a086c87b00008882b2080406d0011a4806c080078d009f7c8120035f5c000a081ffab000708802a15288c0012080033d86e89080c00800f07001170802a1144a4002408017e901d6dc8054032a2401f808000df0341c4804a080f1e7000238801e08021fb001ce4807e02a9100028086f83f0001208060083cad900066080b408001f712f258802c04f2a0001e0803f5f01fc9c80060804ed70017c8807601ac04001a0808b930002688106080091d00ae9c8104080472f0008d483fc0885d83000104815c,
  0x8040610014c88034080085308e2c08192027da4000e01e380000608016af0c2b8480227f2390004208005950059948006080101f0d03e08014080035971eeb880460800d8700c954804402701c001008f40c00381c69ac01240fdc5c008c0358c402d065c6b402d606ed6800360c0824022e08000a708003f101bda1003a0800b1b00939c80480800443009f24806608028db002f10801e08003e500624c800837d5ac00281c947c001e030318001e08043ed006b9480326f5888003c080565f00bc20802208003ad7f85ac803634b810000207d654000c0800397005774802a2cd380002220c6f4008414b6bc001e0803b800ea08003f5339d44812644e75802f40392d0006e0805cd700c67480cc29a1b40004d2d3bc000269061000060801e13020ddc800c0800e8f083654806a0202f8004a0802629001bac803a,
  0x5552f4000c0814c9b00111c801e984540003c08318b5000078804808006d31b259880b404a8b00096080c49100039c80f2080004308001f30378410006098afcf000014807008001b10fbcf4802a080042509630080720d2024034a0835605000118801c0800935135810800e9347a401ae0f31c8037a31aa8c00603c6b8c007008006f70e4da480260804aed008128802e08001f7022014801208002d751c918800c0800e2700f4e08056729d54001208004810587908034058368003202b4e401260800199810698801c0800e5734b9c0801408086a50025888030082da090000c8801c034380001a080045d0760c4802e553c500198080ddc500024080240801c8105e57886a4c3bcb00054081bcf50003888004083844700018080200800b3f0014c08018091670006a08006ad00e6ac800e1510a0000c383a38004e191abc000c080092b317dc4806c54119c002205f5f80008,
  0xd364802a6306b740048080298703a09c80b2081d8690001f88006065724000c080010f0350ac806cccf624006637c260002a061d4c00020f4d48004ebc05dc002a08001eb5d1978805e35bee4000e3445c000120801df90c7eac80280f89940048080003572546c80604580f4018608001cd01da3080720801bbf000aec80020881c9d000038800a080058105fc648018080930b00027c8020080549d025b5c801834813c00040bdbc400380ca16eb00000480240800611004fc48076080071301a9588086081563d0033ac80d2080509f01c208800a01d784011418b79c00d2082fe51000558812e080529d00053c83dc0804cf30131c4803608666c700013880740800827010ed081aa08010f3165ac4804208002094a5768800c080011b3b0e40805a080c4eb0013ac800c1111540022081b635000ed0804217aaec0024041514005408001d368b77c802c0a768c0028,
  0x80e2ff00043c801008000e502becc81b0080009708003ad03708d000c0309cc002a0800277135ae0826a0800dc90c8f0480920800af3b2fd08800a0ea1a4000c9a3d64002c080033dc52a5480245a83a4003608b570005a0800463857734801811b34c006643e680001e0806ae10044fc800c08007c301cff480fa080033b0184c880440800e6b0a433081ae0d643402640817df10003b4813e06f9f0000c08225850000a8806e0801f4903cd4c804e08019a302af8080400498000038080585b0025308046574af401562e327802ae12b6a400be0800281b7a080800e09b410500001c801208001cd26c8c080221a2b84001406367c002e0deaf8001408005ad005870805808002bd011fa0801a28eaf4003008006ad71ec3c806a080086993a0c88054135ff000380800b6517b0a0800a04097400380868c7d00007c807e0801e6d0f7b20807008005b30426c0801445a0280318,
  0x9667e80058080055d3f7bd8806608006df22095c8048082e9270002dc80440816d750026d4805a0813e9100154080160800133025eb4808a080079f005a0080860b43dc004c2be684001e2146200044080344500659880f40855f39000030805608057a902b8948334081ef3d0006e480600e2d04003c2915dc003208066eb01a50080420b2da400e40801115001a0c8066080266f0b90c883040800dbd0052e0807a0833a750000ec80aea02eb0000c05e9e8003a120d740048ace48c000e417068001c7ba86000060804f8101e4448060905ff401ac884e34003009cb3d10000148012080049d00a6e8804808004a90303b880fa0800f29065d2480022f5bd0008ab1153400a821a13c001033c2f400420800493036a3880c6226fbc00fe8a652003b808037a3000c90804e59e884001e080ba530009a88060080034700ca3880506771e80036,
  0x8000496b0a6080180255f0000608006c506873c800208225770000a0801608019b5060264800608011d7001368801a0801ab100da8c80429b2d50001e08000df0922fc8012adfbd000606bcf5000d00f01b0009608013490364a4825a118f1001020800f4300217480b20805e0701aec883920800257170924801034cfec007808000e9015aa48020207c4c002e0800259080037303244900860806157000914803c6f10c4006c08013ed0310c48022080041b194118802408002d702139080d2080060da36a4c80443a3a5c009a080b813002010800808002f501ec8080041c4358001825bee800740856d0700026080424b0974005808007bb24791480d8074454015e02b6400012080c11500034c80f60808d37001ab08114038db801480a81680056080085913915c825c01b2f4017037eb3c00129360b0002e0803805002b74801a76610000040801d230103c88038,
  0x820cff0008e880720800463010c1480060807fc3002328802a13ac94006c01d5ec007a080e22b00023880301a0ba8000a7ce2dc00843a13f4006c02ebe400de080006511f8f8803e06bcb4002e1ab26000265b0c7c000605e978007201cb44002210000833e2e60810e08004c119fddc828a03a270029436d3b802e208009eb002d6480220800df30141008030080024b025560803e299c14001067d61c00e0080727100218c80420229c00058152790000e9c1dfc001c08003350189fc8050212bf4001c080036d00f6b4801a01dff000280800b47003d20805a15c15c000e1ce6d0004018db30008c094888026e0802113007014817c15cf8c00a6080023905bba8848804dfa800480830d3f000a1880ca03e0f4005a08002a1102b70806e2a716c003c082fdcb00009480400867dcb000024801e,
  0x80771d007324801608002dd0e080880120f7be40020080012503e83c800a08001af2ab8e080660803497020964800608051170193c8800c080d8fb0004b080180801bc5004440806e080c99700012480280801d53001c4480320802d1f0703d08054080310300302880545adc600084413cf800420a7fbc005a08007610046a080f00801acf14bf4082d40802cad006828805a0808bbb00758480720802b3d003600807e3a5d440044080f6530004548028080006b061e24802023339c0054080aa950091c4808408046c7001504805808029bf032cc4800e0804307041a7080fc080259d051b7880760801c8d01de8c803208006a300a678805a080045d0a1354808424c5140030035b7c0078080267b001124815669d2b0007e080132d02d58c80300800a393f547c800408010f3010f5c800c3242340012080039708006f1007111000c02e39800a80240d801100445a8041808000b3080049d0340990078080dbaf001f38806037bfd80048,
  0x295464001e789b28002a08001b70382ec801e027af8000c08197c900009080420800b93117bdc8062027a78002a0832f9f0000dc803c0816145001d9c80be099de00174080f1d5000e5884ac0800e7d008d20831008003f5348180803008012c102fee0802c082d56f000068802208002e300da1c801e499de800320a0084002e0693d800bc243410003c21c86800061fa1a40070d5f714001e0800071161250800e0d511c001e0358280024080817d015d10804e080cc430003bc805acf4d80002e085b50d00024c800608064090114188018080035503c4f8801a080026500bdc4800a0803e630005a0801e080013901494c80b6a39f2800b4091fc11000010802a059d2c002e0800035045ba0803c0e116800360ad394021256b7680030080275500a4f880c00800757004598808a08032f30009f481cc088387f000024806e08002f512e450828c0800469037ae8822a,
  0x8002511fd290813e3cf01c0318bbcccc004e080263b011758803c02a470005e0804ac301e93c801e0802719072c788002052d6c000a080010708001a50278a1008c20a6380006080363b000e24800a08249f100016880d204dae4000eaf4cd800460800083032ff48018535eb40024082f3bd0005ac800e1352d800280800de5001cc8800608017b9000d14802408000c7080048b01ad9d002a08b4463000030807e080009708001390361bd006002f31c02e4d2127c062a02dd28004e04dbfc00a85529dc00340204cc003c08000e3080013d2167a5004459abd4004008025ab0050f480200806ca100032c8042084cf730000a0801201fffc00220497e8001a02a0340016080045505b338802a08009ef00273c803c02274c001a08039ef037e0880280801a3f0446e88006080a76f0001bc801e08014450690c0804a0be369b0000048010080148d001adc802c6f7b8c005a0840f450000808016,
  0x8086b700ae5880c00800595002af8801c08004eb003900801e08055c9000e0480060fbf8800420821e6f0001a4807a0800a61029b40804c04cea800f2080079d006824802a0f6fd0004608003df9166748030091541100003c815c08001af00960c80320800b5d009de880341e5a00004a0800e71608ee4807e20f170001e085ffc00b40433dc00960800bc3097360810292deb4000a080c395000138800c0803373006f9080fc0800515016d88800c08005117c82a0806008082f90001e0800e089b76d000044806406df8c01eeda41a001d80801349033bd080144a04e80070081fe13000cd882c44ad120008a08078d3001c7480320e4a8800100801f670039488038a1d6c800281303f8002a1e72b4001414777c00c408019b106666c80fc0a9efc000e090479d0000108018080051b00bb00800658894c001e0807fc9000658807e0800013592c3480d02c71a40296,
  0x6b068c040e0c19a8005480deb0000408086c300f2e880360800971002ab4804e0801bd90265208030019800004208012fd0073d4803808000837e29e480340800151051c54803c01a99400120800b479da6e8803e6e8ec4002e22a490011c09fb029000008801c7f2240001e03546c0014034864002832de94006c08014210ce9ac80a408012af001934808a0b06f800d608020e702d90c80cc04b78c006e080329901a2188048d56d580046087af470000b4803201e898004605a5dc008a0802ec300d6c880aa082a28f00014c81aa08001bb08001df04da510330080310903abb0804808074e10004008034d071a8001a08010b108d73480401b1434003608169870005888024086b39f00003080065c36040036061b7800180801885026148804805c7d8003e01b8bc0028080fb750001d483322dde5801ea0850b9300012c804a08002f504bda08054,
  0x80017f0cd0ec801808000e908002d702a625001e080011b6d8930800e1582840012080156b00d610803408001a30b3388802a080263b0175ec800e08b96ab000088802801f698009008004937ab7588012080010106bcc4807208001d3013800801808001af0095d08096bcf964000e148bf8002e0819eb3001a34803221650800700800a316961f8820c081215d001970837618fbdc004a09ad107000010801823c72000061288f400060800ce544cac8802808004e100340884b8675a180084080224b09b8c08016021dec002a0854bb7000240806e08019db08ed44800a0800db7008f10801808003fd65b860801e5e913400369bc928002422b090000605daa40038080a075000ab4802a08008db0018e08042869ec4007e08004fd1563e0803c080c8d5000c6880461d07fc001e418920000649fc8c000801c1d4002a08009d909bd708052080e6e90046d48062036f88020a,
  0x2d4834000a0801273006af8801416ab40009a0b3eec0014081f54100121c8066080da5d001c488028190ed8017a080112701785c832c08001cd098d14802a0800c4100e0a8800c09f890003a08001bb080028304d8a50020377464006c0801b8300163480341f9c7403605c309400fc080038f005e74813a3008500022414f3c001a37230800240807ba1002b70802208205b500018c800e080177b009fd0802408008e90199e8802408598c7000140807008002bd10dee0805a164fc40120080014b168ec4800c080786d0002c4800208128a50028108018218de0000c08217bb0003988004422a000008c95ed0002408405ad0000688048080035f08003c7014759004e08041e700bb24807248de08002e080349108952c8140032c9c031c0811f6300015c803c0804fcf00045c860e085b71d0001f0802459e86800180804f490094b8802406dc9000280800047080009736bfa1000c0800acf0713588066,
  0x80020914e3088036081878d000eac804e1ba47000080801f91003980808a080681101f274800a28e5b8003208000fb074fbc80d6080202d074e9880300803637000ac88050080013902aaa880580402d8002c64b440019c0800d79041a4881d008018b909fec880b4046c00002a080065300599c80220801bd7005688800608004cd0647948090083a4bd000624801808058270009b4805c070a44000a0802983024540801209a121b00000c803802521c0072042208048c524a10000c08003a11a631880a62c586c00680802225050fd4807c08007eb0127a480541de38c00121000029880f68813e080022d0095f482b41483cc001619d2680002085dde70000bc801c054aa4000c08021f500078c80140804b0b002c44801c04ed74007a080121d008f0080722c8d5400160b62b000800846cf10004d0802a50fdac000a051b58002a080587b00d28480200801da502347c803c,
  0x4ce8c007808023b1003944800c19e32c002a0d5bc800644fcf800054030528003c0a61a0003c264138000e0812c6b00016c80700e0b44009218fcb800d02e31e801ce3e8974004e080102b006ab0800e1dbb1c007e0c5a680060080b5af006e4880120800fd11eb40480b408005a702264c80be08004eb4921b0829027e5d001360805f09000eac80c0086d9e500003c802054d76c003008000c5183224802222d2e0002408018e500bce8800201ce8c0028020484000208000ef0ad0808096064cc4006c019c540006080166d060a1080100b1c300044073e680012148d2c000c08010bb0041bc80d04b6aa400fc01d06401040802be7004a2c83460800f0d04a6a08068024d3001e03d645000e2b847b4008a0800125081288809816578800820800af316d94c808007ec4c0016,
  0x83342100007880aa0801e1713f754800a080546d00eb5080188f71800006080015b07577480140504ec00120c8fd80070360d080014081c145000820828e080611300596c859208008e10dff2080204a6fe000160801d35003864801e36178800140800455018050800608005cb27c284803697bf3800820bda2c002608096fd000278801609843c009c8b338c00089aaa14001e18cc68004608042b5000d8c805001dc9c014e031b9001220800509039ee4804c0a33bfd00000c801a080118347ca40809ccd9f88009408543d100012081f80e63d0022e0de7ec0248660f2c004208000c1064f00802208011ab01260c802c1ec13c001808039bf0351bc805210000e305f43080300266d0000c09f9ff9000018802c080064d0e06c08010080001f08000fb09c4e100300807d530150c0808067994001260800ce31280ec8256191bc800fc080011508001330327910056,
  0x8001192ae1c0813222dc34001e0801a5100222080260800ab5666f4c804204b8300082080277305448c80566f72e0017808001d30825f0823a08005571a78048192080170f031d28828208073e700246c800e195548002e0501e4001a08003770040d880160801525021054802608183b3001630804ec6df1c0006053308001821ce1800360c7774001208010af0fd318805a09cc5b3000014803c100064d00457480de081fa690003a0801008000c702e9808038495050005408011ab2b3f288010080457f00ab78804a0809f7d000f9480460829011000468802001ede8012008026ef02184882080800049051438800c08001bb038b80812601bf5400ec036c7c01da78f1a8012a08001b7594d8c80b01669cc000452392c001208002a108002ab016f0900140801a69000fa08012210964001013f8b4008a0c0ee8006e03588400e2506b6800380800e090016d88010,
  0x8115010007288022081002d001e548024031cd400ae095cf0100003080620800a7b007db4803a089d4800860800e9b444f3480d00814db50000b4800c3713ac034e6ef74801380cfdc800140800199038ea080220dc28400bc08005b3098efc805a01a4b00178080058f29430081140ba52800740bbfd0005a08105bb00017c8030080399b003814801e8e78a00010080358f001380801e933cfc000e08077cf000718800a084f309000054801a02822000820814e1b00180c801808091610071f480980d1b64001808007d302e49c8586085afad0000c0800e080b20100af84805208001b106588080080800cb5042fd080060a973c00221616a0003805c1d00070080090505f190800e216e24005408002e70354f480162729a000860a5fa40012080d2a700017080160800e27002e748032094f3e90000208028080413500e550805408000bf02a6a880483938e8006c,
  0x800641002cd8803008005b300cb7880060b55ec00063b06f000fa047b4400780800fa731e26480a41904140028097989900000c800e082d4c7000158800a6a23b4000e41cf7800a61ab9d401fa0deba8006c39025000fc0800151080019100f3c900181e2b5800969d84f400160800df345a470801e0690b400080800137076b64800a0a1730002408201770005888086080f0ad000a3481b40875ffb000084806230b6b000767a1cb4003604a6b800e00809f6100cfe880dc5360a000ea080050b01b45c80020800779033218805e080664d000f6c81b008024dd01a34c8048089a63d00005481fa080370100a1d8801e0217c400a208000df0c3a28805408012fd01574080820800d6901a60480f6080023b04a1f0800e0803bff044a7c801208044db0012d08058d81da000aa080391d02452c827647d1a0009010000493f2800809611c11c0096518ae80018,
  0x25284013a09bd385000008801e080364f004b5c803a0836451000078802608019990146bc806608e37e3000050809438ce68004a080b69b004dfc801001da3c001e0e4b28000e0846d3b00019480422f1c580004188610006e0801afb0a6034801c0bdd44015e0887d6f0000a0800c08591dd000188800ab545a40006080862f009fa8803208128e10000f4807002e37400261faaf80478080b2a9000cd884bc08500f30000308008045320000c08032f300731880180800241080025900b2590016088dc4000c0817d11000c3c801a02402000280800c6d0e34f0800e09c664000a081bae5000120802008001f30a2ce080120b5a24004c01a13c001e3369d800360801871007adc805602527000600806c7d0019908004080001327e3e8c01808007c9008718808008001750c71788036127c64001208000e3027328803c02ce30004c566d18001e08b84ad00009c834a,
  0x6bc0540196081e413000ff0801e3b4e9400301da7bc005408003d700e46c80ec021d64002e08000432076188030080263b063738800808012cd001928806610088c00160801a7b00b370800e08003f106c3d480720b2db000c4080327b00cac8803c07545000380800dcd0064608040081611d000120800603567c014408011630033b48254019a44010008008ef007224801e080ceed0076988020080599f002168804e01e3d4022008028670018fc80ec080206300094c8082609a50001ec161640018080055d0110f480800800d6909be0c801e080090700446880120800be90039bc807208312eb0002c0807808205af000470804c7e0d38001e080028d026a848012080149f00efb8803e0801d6301ccb4809a0800fd93aa3588030019e7800240809e47001800807e094e6bd00000c837406b2dc004c080800b00168c81a003f8a401bc05c9fc00c40800a49002094803008001f7009bac803c,
  0x80045d018ab8803c08009eba2abe0802a035ce40088080004f0800139101bd500da080033b064228804c1c041000269e78b4000a01af7000cea90e1c00240c56bc031e09bf30006ad25ed40018080025906d58480da7065e800283d44d8007a2111d400280812be3000114809e0800d2d003368803408005cb002640802408037f100271880600804b7702056880720d8c6c00965723e800182535480056085c2db00004c81a8084402300009c80ce080774b0011208028081458b000ed08066080032b02dd5c800c022c4400085ef72c002802423400500457cc005e084450900009080140808d5b008f18807e2ee9c400e402a3940016080006102e248800c488c400030081d66b0001e0808608003a910fc5482080801327033b34801236e2e0002410af2800660818a9d00111c826c0801d750021d48228080283f000acc803a08011830020d0804a,
  0x801f8500075080060802e3301aa54800208025ab0583c0802408029bf004f78808808000d30592c8807e080238303be5c81743c677400240800565165ffc810a0802ac5000cb8814a081e2410001e4808a082562d000080808e0d2714002c06cb2c00040802ccb005d3c816403649c01260800ef90ad9f080a20800b931615c481200801a3f04c00c81020807a5900183880160f0e040060080f8ef00018c805c21de8c00a001a7fc00260828a09000148802e0801a4d00093c801e019fe0000e02a78400660801bd10024b88046701a84002a169c6800480801fff0476b88042080015b05391c80180b268c00240fae24037e0800647004950808a02fa3c0056187070007208006fb00504480cabde7d801b2080480b000f1c818a3d272001500801e8906de0080e003a240003c08e1e350000588012080084106bfe4801840f44400100802b31018aec8036037b780008,
  0x256ba800fe08002bd005e0480de0800bf5008830819018e3d000da081fda50008b481d20293e80066080001d080010738bfbd031e07f650000c0800617006a68802c03376000049b53f80032784e0400e8080153703f87c80e6042ba800122928ac003432024400a201c5d8002a0a60ec001a2ec340003037c0a0001608003471e0744800201f3f0002a086db49000124802e08000ef115080817008011150010a0811808009a30042f0820a08002391006bc80627798a8008e0817daf0024cc807a037598000c05ddf0008a0800b111c795c801608006d31c191081dc08b63ef000028823e0aba44000871a3ac001c08008c30ac92c803008028750ae9e48068185a94004e080052f0591c8802201df0400240801933006b1c800c049d3400320802da90018a0800c0800a39080ed881500800065080010184357902080801ab9000bb883148430b00010,
  0x16864000b408015412df758803031ed4800221963440050080010f011d1c807630b538039008011c52fa1c8803864f35801540864f0021e08010f339838480360575c801000801871000f78806c496f500002080050940d51c8004080121f001044809208021e90017c08018054610015c26b8c8001605d36c000889f284006a9171a800604f8c78001e74a3b400680823ecf0001b480660be91001120bbc5c02c425476c0318080413300299480603c936c000e053a0800423b9944003a0800821035880802a0872a7b0000b480904c3e9c009e8cdcd000480800dfd0c13c080cc082e49900035880b44f0640000a0800a8102b35c808c9abc04002208399730002108042080183b06441c80200803275029504803c034f940054080ce8f007cf48012085dac3000038800c080160912563080ae08014a101a8e48046,
  0x80df09000c1880200840c2d0000988018022138004608000ad08000c103a6bd0024065ed4001a904f7000540800f3112ae3880ee080010f01223480aa081ecaf0009288256080794b007404800e08006d9002e70801e0803e8700b9cc80060800107080017503d47900040800277011b8080540800097080013d108199006e0c394a1000004802810ff14001e249d50007e40a94c0012080100f00549080aa0800be9387a54801c08080ab00d5fc8036082b48000e0246640028080e6ef00063c802c69b6cc008a026480005872da100182080035f08003fb00ac2501fc3ae6b4061a338f20006405f1a8000e08c6ec005208007f7004a8880320800f07015dc48028093864001e080020b19aa788050100000db0f60880040800dc9074880800e2c2d2c003408002a10404ac802608003f1c0d0d080226ebe24000c02bb3c000e526258006608007db2cafc4801c0ae48c002477cbd40056,
  0x96d600156089f6c70000648030028a5400100800dff0163a4804e080030100544880660455ac0018520d34006ebe2a00000608001e73f23cc80d0333c2400120ff4b00018080000d080005927b4010050451a60002223954400242061fc000e096bd80004080a7ab001b90801e08ae67900008480b00800a61001c0481a808807a90000fc82120480e0017202685c004808001d300d824801208068590006788038075d5800660809a1b0026d480fa094db8002c0800175080019903d781016c5c7cd80156368a6c00368492d0002602e06c001e08002930055b880348dd9e00012080033d07908c801a08079a3003de88018080f52100087880580801543002aa8801808001df0431888014080654b001af08010b35fb000681cc760004c08007c903c34880442a3800004c084e8800ba080070924ea3c81d010001250a270c80ae7ba7480388,
  0x48148000167e20f400b00860c3d00013480664829980018bb5ed8008809c018008c08001b79434f080160807c81011d0c80563036c8002e10524c003c8411040042aee8e000c835bd30002a080246b00a4d480522ce3f8001e0801d5d03a82480260804bbb000a3080e80315c002d81817b0014a08015c500121c81c0080090506eab48072080089f00c2e88012080df4b0001d4801a0d8bc0001e6d83a4000c08132eb0001f4800a0806ccb000618804408008dd007c9081722ab97c000c0800943001be4800c0922bc0032052c58003c08009ef097a20809c0801d9f0021b880103818b801083eda68037a025cb401aa08004a9003650803a0807a1b00063c80620863f55000118810e34e7ac015c1f81c4000c082634b00008c80221a31480090080016f016578804201ab2c0012027900001e02769c0092,
  0x2b6644001a025aa8000a080ba55001af4800e6dde58001c92be000002080566b000f5c803025b194001e084e30d0002208024cb26480088080c3cb00301880965c0034001a080070900e21882d00800329561d78816c08022e5037a70805608046d301d1dc847e08023b105ef3880d408798af000020801e0803577000734800a345c9000481ab2000024a13bc8006c08002b3077ca080180801e3d029610801a0805a850072bc802227f88800060800503319524806e08007eb055cf080be33a9d4000e533ea80088216b8800060c182401e8081201d0021c4801c080013d7849d48014085c51900024480c608a595500002080720810edd0007c480ba080076d073688800c7fc6f00046080cc4d001464813e451d5801ce09ac2c0062047218007851e1280034080165517985082ac45a068007201dd8400480883f1500003c801408012af04af74801e,
  0x800f2508700c80020801d5d07be30808208001b1052ecc80a456ba8401b45bcee400260832a9d00007080520801da7009ccc800e0801675015df080100a7c100050080a10f00433082bc0802159007788812e3ec83c01ceb3992000780860989000110801c666c480030241a580120ab544800360735e40002082be73000a588072088a84004628b9d80018aa9b9800060804aed0006848042029ad800442fe73000d8084cf6f0000408052080263b02466c80141beaf4007c0800c110e0994804ec6cf6000440802d4d03ac28803412eeb000320805c6f009f5c802836288c001e1000007c4c080806c082c31b000438846a0c970c0360082ed0500005c810008087a90007bc800e24882800280801f49053328801a0d541c001c0810f330011dc804808004490131dc8026c3e32000281d32500074074cf8000408000e30ca9208042,
  0x495854001e080214f004b28805e0802e3900270c802610bef00010080003b198e10816490cf080792080003504906480240a06640034080109d04d364800c080074f8bd60480020809ac30078f88004080010783b5f0805a08010af05a96c80ba08827270000a8801408000df01c400801c080030539f70880080760e8003a08038c9003d8c8060080002509c54c8012080120d001320804408027b3002288805404e3d0009008dea1f0000108034080161504b61880360800665006024800e23a56000220802777008d9c802a0800883062d48801a08006d900d8a484f80807669000af481060800e75075318808a3e9afc002a081c7630000908068080052f006ca082dc089816d000028811203648c001a080030100a9108046080385f0006548008080078d115f34803603fb48004c0800aab00c4b08018080006708002f512bf410020080f7bb000200800408385730001f88048080015b01123880120801115014e44800e0226e8002e083ae4d00009c803c,
  0x138918004e08001eb03ae0c800219acf8007c03d0800006081c67f0002948032080023b080024b0273d10232244d040020081ae9d00095c802e0339f0001e05bd4c00440ed4fc00240807b1d00ed34801c02373c00020800aab01c7d8804608003fb00afd4802408006a30942b4801e4993c801387ea6680006152c1c0006080040f0d425080245e5ee80078ac1b380030080062f0180a8800229bc4c0058080c4eb0037bc800608cfe8003208009a30022dc809c080d27f0002e482887f940c04c6080085d049020814075a3a0003c0e8c88008e0801543007734804e080048102f0d08002080545300182c801e3d29500028142b60002a02a444008a08010792cfa7880200801241113468800a08006d301d544805401f9ec002a080296f000708804420d860005a3d85cc00780db0a4002a0baa180022024b7c0038,
  0x2b83c009c08009f500260480560800409014d98805e2ac44400062c001000a2080463901b72c82301d506c001eb9ce30003a08d324003e08010f10031c0822c08256bd00013881f408000530800251086201002a08e1db500001480040804bad0198e48080036674001c0a5dd4005a082668002c080d4ab000860800408008f9952cf8807a0802ac500995c810208053f5002de082621d97e4002009679400dcac88340030080089b164f94801e08007270d57f880240801a6911d240802604d5f40076083ad0300043880180804e05022ab88080085142500026880460810217001ddc807408040670004548022082474b000420805a14c4240026080161b0a5820800c0a4888000610d594003601eb5000ac08004d503f1088068080048b005638801e08002e3066e0c802a04f2680022c0351c0332169a3000120801ff3004114840803430c00a20807b5f0002c88010,
  0x80013345a448800a0800397011184800c0802479002874809232dc08002a2bb04c0046080010d0174a88020082458900006880a20800abd00ee54822608009c70021a88362082480f000d0c800c0802597000c5c804c138bf400140652e4002e090480002608002330ecffc8028248c4c003e08015d703bd88805e0752f400fc08006655133e480140800b115fdb2480940fc294000e081dee5000338809408000e50230a080660801c4b000d14803801bafc00240801c730064e4800a0809ebf002808803015f2580038080097134f598802808002330337f88036023d24027ec58a000034a18bd801c418fd7003580cf4e000080802b69006790800a43d2ec000208031c7007468803a0800a6f02e7c480240808e910045e4801e9a98c0004a080919d007e7482260800a97727e60803e081ef170000dc802a03355000100804613002010800e0800e8f0157e4802a0804d590004008022,
  0x800a6300d97080466e13b403360803707025188806201b4240024083c9e3000124802a17c0c80018083b5af000658801808000970f9cf88022080087100d824801208000c14f00b080260335d4006431076402840819c55001034808e022e180032093b49d00001c80b4080041b1bb27c80107a24ac013a1d084802b6024f9c003c052cbc0054361df4002608000431158a0802201b2ac00a408002cf080044300578d0118cb1b940036080175d000f188026be14dc00180434fc00940802921050004800c0832575000414804408005cf0c07fc801e08045f701656880ee0803029001c5c812008005d17a142c82f4080a0c9000204800e3f9ae800d2080696b0022b480160dfbd8011a65e0bc01ac101e54003008024a1000934807226cba8001e08151750003a480120800dc7002e18802a0800bcf139564805a0803299004810812408010f3000dc880eab1615c003e,
  0x32d18005012b878003c0800e950cded0801c0702d800480800da3002538801a08015bb30bb6c801001b5f401620801391000b7080e6050a04055c08000c10800371079a7d00e608007cd8995408030080089b006b2080040803979012d38805a0801615002e8c802a10f350000e7ca8cc00c4c3f35400b0080009d071a5c805e08027c104be708008080006b65fc80808830f510003808013bb027d00802e093d1af00003c802a049050005079a93000a808002f905d3e08250080405d0066c080024f871c00120a7636500000880126094c4003a080040f33ff00800c08005110800761003e59005002af0806b20804cf101436480360811861001ae8808c0802da101eca0802810000111e3870800e1a42cc0058082214d000bf4800c08018ad002d9c801a04b5980016080026b080049d0062ad0012080015b03dfc880060801c55186ccc803c08016af004a64800e0800e21003a288024081a1970001c08036180ff40072,
  0x117ef4004a19b28000280336f000200800623464a108030b612300048080092f6ef500858c08002cf0f8868812602e9a400ae0802b4f03e7c08042024534000e08005a78a85a0800c48870800300801a89026ab880540f268000c0cc77000060067fc0010c08025b101864880500800529056c18800408001fd146e80803e080038f00d3b4803a0803f8b0003f0802a0a974c00600804ccd0093e4808a0841039000108802c021790003c28f0e8001e0806fe30046948096080008b01fa3080ba0800fd1001604804203d19803fc0496c00022084825d000114807e08003774bed0080420800ce500120c80c60813b1100021081bc0805e49023aa8800208006ad029f748022080009d01d6d0807a4b330401180812f170003fc80ea09360b1000018801a62645c00903367040054080028101cf6c803c081b66d001ec4800a03a290002c0800b116d9028800a0805dad009e94801e,
  0x807cf7000768805c080040f00ade0800608001990ace0480641e2e2c006808005d1007f54802e0800115080026b097c2102ca08005b325d2a481aa90ac68008c084bc3d0000a08052080201115f294802a0800d2d003e888026070604004608000c184b370802008045af0020f0808808000170fb040807a765a64003c080067955cad4803008004097c0894801602ab28005a04620c01a4080927d0001bc815608000711805a0805613a59c00180800737030914801208047a50019608084ab1298004231c52c0012111b90004002e830001208026ef000bf4803202f4b8002a6f019c01ce09e91800d0025e7800b6167104002e0800e2100627080260803a4b0047e48022080023901a280808094958000f0104aa000b208001cd041e14801a08e4e1d000038804c080137b1b41d080180800029071f40806e08000ad08000c502ed8d000402b3ec0014022e7c000408050d50308ac800c,
  0x802813011dcc82820802267000768801201eeac001a01e290005a081b6d10002ec8006080020b007630801008000290800445079d1100260ab794001e0800dff02f768802e09774c018c069a8c02b40802ec100749c80061ae060009603418c0004080b56900048c80421df2f8002c080202d025a90804655aacc004808012b3177804802c06334c000c0801c27002e5480d099c444003641f358003e087208b00005c806008006650086ec8018104a5c00100800f29006144807a080658f000c68807e080c101001b8c80541b0c04036c0731b4047808002410085bc80080ce4140070080069dc3f8dc80140820a19000094801608284db0000d88024080058f0119408014101698011a0598cc00662808b800280860d030000a8805a0800025080020b0d635d00068a33d8001e08001250a010480720800df3176148807266534c002a0a857000080804a81004d208004,
  0x80398303030c802c080a49b0056e48012080021d00b2c0801831e5f000b4080018d013fa882700801fb50543c8800408017e1007ec0806008000a3246c0080180275d0004e0902ef500003c803008003050c4cec802a080006b6d0380802a08023e30063fc804e0804d650199b0818e0800757001eac8244080026b00978c802a08000c54416788144080004f080007170b8d1003683a0b400740c8705d0000048036530ff00006190d9c00880804b43010fa4803209cd10001c08057b5000498807432f510001c080010105cda8802601bdb4005869b5ec00182631cc001a314fa800e204f6d40056080022300e67882ee08064f700ffdc841408007bb001d54804608006d3004db8802c0209c0005e080083300f75c8056080031381c278800a08000290f2ff4803859980c001005ab7c0012080e6bd0066908066020a6c00260802635035d58802408015830781f080040aa38800d415748001ba,
  0x8016f7001a7c804a08001f704d888823e0d986c002a048cd8001293d3440002080a3090021208054080012500dcd8800603f3a400160804e37003a80800c14df1800a84352b800023bddfc00240ab69400900800bdd9585d4804249c16800a808010f14529d8800c0802e330454c080ca02e4f400f60aefc0021201a1040054108334007608016cf02c9e8801e08000b5c24084800c0819ec50003b48020080411500046480a815469c00ee14a07800960800a970957cc807a08002cf007df880660803a5101918c801e0800577006e608018080013901ea708048024860003a158c4c0072080856f0012788042080008309543c807a19843001981c4de0025c88942800120802221025a948032026020002a08027e3015a64801019b6cc01940816d3300028480841275a4018c0803f41015cac8048053614003a08002654d0ee08012,
  0x82e9c900009881b0080036d08b1c881860a1d4fb00001480461b3d20008028c5e0001e08022750064ac805202904000140f1388007c021ba00032872cbc003623e2b000b8080dde700192080b00806c83000d008052081b72d0012fc800e05f6c0000a08024bb0405fc8042726d9800140800161021980805e34e00c00f0a06bcc00a844906401a008003770140ec81060801af30c2cb881b01d59c802640803bff00d9e080262093e4000a02e74000ec0b3668002245a08c0008282cc4004e0649a800485d75c800b408002bd2fd500801608050c90171e480a8991524003202116000480800e5d38fc308010081dacb00021080b6043abc004610ab08006204d96c001e2fa06800404cc608011a08077b9000ffc827e08006ad049f88800a023fac009e083f62f0004d8801e08027350107d48028,
  0x80002f5d73f880020801f0d000fdc805208103e50059d08024091be0100001880660803b9b0008ac803e080206300506080100333c000780800e1d02bef0802a08001a50345e48002232b88002804b5b800123287640036cd9e78001a0800b5700ddcc80160800f67003f78800c0800137066660800604356c0002023170002e0802e5b063f3c811445fef403120801e3d0ac0f881104570580034080cff10008a080620275d4001c08091f3001284802c0849fe100027481ae3032d003d20699540008329bdc00040efba4005091ea04003604e56800180800059252a188028080358f0009a8808c19c7500028028980009e080016f048904806c080099b01b964802e080010701dc70806008225d70000f082340800af115a908817c0249700088080003d0b54a0802612646c002a080013708003f50413c10058080009d01d9d0801810ec60009c54961800c8,
  0x155b3000160804285000a44804208018d704c20080f2025e04005404e9dc00f6097899700002880401701a80116080144d0036a4812408089810001ec80240802d430010a4804a08006fd2820b8802e0800e35038c34806805ba4401b408020b10482c48014080109d00a1cc8022080202d0feec8806c0551a0000604a994005ca480e400180800c830e407c845a084583b0002888054080a80b00027080123eabac003604950000720806283006d4480740803cbf05be34800640d2d802ec8d5df0000e0802ddf00074c80120800257356470803c08001e7013268802a1abf3c00ac08039eb04c4f4801a244f28005a282364000a246d500018080004303b94080420801bd900164480180803e290632948008086bd7100013c801c0806ffd00830480a40331b4003024094c026a0800c614c3bc8832408007730056008090080187f01cd60800a083d45900006c80420811bc70039d88018,
  0x802cad001054801c08841790000cc80180824a5b0006e4803c234aa400922989f0002a080a6b500015480e808044db0114fc801a0806a670028d880360571c4002a108a58003608008230097248016080038b6fb3a080140dce88008a0805aa30013b480a007101c02006cbbb4019c09c2dc001a0fa2e8000408017cb1cc5308002081c8350000d4803c0c0f27d00000480ea0871e13000020800c0805cd10012e880ae0801543000fc480642c1c3c02243ec26c001009abfc00180809b51003d44802a0800b23664728801e0265ec000e080011b08002cf01562100060800935006f94804c0803607000a14810e0c62a000f0080003d0d0d4081ce0802cdb016764805c0800ae501af14818a083b9bd0000a880500801fa501a37880903193a8003008003a93272d880dc0800449254400805c1743f80184081c50b0012c080120801b31002c348032081d1cb00027880340800241007cb0802c14dd580024,
  0x800745001fa4806c2b7e8c001e41c370003608021d7002e74808c1d3b24004c3685d40038083055100025c80409648b400540f195c006e0800d3d001ca080060800f7f0032e482026bdc90004408003b3007058801e07978400040dfbcc007408009ad35b81c803408011c500984c8008035cb400d20800025097400803a4c7094002c0814a4f00055c80280800223080023b02a8c500600327cc04ac0811be100063480102a2e5c000208001d3a2d0b880280800823007ae880060800d130056948024103fbc002464cb84000cbc2f740062080070929a0e080489ad9b000160844ec03f83d1a4400720800a9969f6b0801e0b95303000004807808007cf024ca480720d75c000660317cc000a0805c2f000d20804a40c42c0010476f1c00540467ac00262d542800d00800025088c9880f00800ed501ed98836602790c008c,
  0x10000617afe54800c08c7dbd00002c80940826bc700047480f2a34ba0001e03e914003a32c850002608025e1078e8c8042081d55d0016a080220800829025ee480200fad0c001c02d32400740801345243e548132430468011ad6bc640460051b64005c14e14400123c2308005a0802af100140c80240803acd05094480160808ecf0001e0804e08001b704182c81a40800fb50848c48078080008308002dd026c7d00540eb3ec0096080ff0700019880060800db7004f2c80480803d6f000a8c802c0807f790001fc80a60803bd1001ba8800c1a5b60000c0807f5b0083e880300800d21005298802608ceef7000014802a2d79e8002a01c6f40046080025f0164288018080505301f548800c0aa460002048c3e0003403d398001208051710006e48020080b93900ab7482160236f804c88eb118000c256540001c0884580012080049d02745c80961d7018005a,
  0x1000043291d48803001bc28001c8bcb3005dc080009501dcb881ee028a440058080022d00d6a4800c08021b504fd048044080098f022d84806621be40000a0800c9509d08c801e089565100003080b004c310004608002d76187bc803c03cb7c000e86ce10003a08116ab0000cc8014081381d00025c801e080657d0008c8801e080008305149480dc08000df08002bd0446ad003208005a700fbc0800c72a028001808001c100fc98801e01ab54003c0855c970002ec80600d5de4001c0802ea300b5d480b421faec012c15d1940060082573f000e7c80060f9840000808005270209b08030080033b0072b080a0082d9190000f081380800dd5007320812c080092f00a4e880140802ab9001120809648631400660815d49000308806c080232900b21081540804c79000a0883f811ff7800283f406800380574a8001c0800c25136740800804d710004e0800617003f2c8016080028d45e1d88032,
  0x80653f0087e0800a0800301006444805002d374002e08042970350d0800806d840003c080889100168880300a5488002a5db30c008a0800a61008200801e0800bfb3be994800c2b6624001016fc5c007e080006708000ad025e3101ca08075f5000584824602669001ea5a43d4024e080003570c00080300801e130124a08024081853b00213880642ccb5000360804d51005b1480d447f81c0042080035b182f68801635aeac000c081348d00018c808058bc74000a095760001e080d1e30049ec8012040ec0005459c5c80036080ebd50014f4800e024550001c06ee38000ed6a0cc0010610314003008000ad3696b4802a0824703000168801e08001c916559480620800eb1001618805e0d62840012033e28009e8986ac002a02ad78010c08013bb057ba0802a20d56400320802ecd0095d8800c0801aad000bb08028080030100b340805c,
  0x657b240040080a04f00ce648018085cdad000234800208136c900109080040800fef00982880723fc80400c20801669002d2083b808152bf002910803c08002bd00ad58801a091389700001480b20800025060a20800208801590001048004359424000801dc8c008a08010bb03a430804e587a2c00dc128dfc008602a7300030080195b000eb080fc0b19d890000088138080041b006b388012087350d0001c4800608035410006088028672d6800180d5078001e0803551001efc800c28b12c0012080007f031620800278c374002e08000f10c15c0803208010b100132480a86757f4002e906630005a14d27c004e08050b700156084260915cc03a808047b10071348012080e29d000120800c080087135a2288098039458001c08008050754e08030a7a3c000500243e0007c08000f101f4b880065dda34000e080be2100080080121ea21c011a08000710538288024,
  0xa918400b80fe27400ba083032b000450800c08002c5033c4880320880bdf0001048018080259d063a04800a08006df0d1670800e022834001e08011ef00c5d8807e08955a900002c804034bbac005c4ca3ec000c0800517002d7c80520800a9f00229885bacd5dfc00de0c31d801600802051003108800e080ce7b00069480640f4644001a0801b25007ca0804e460a84002e0c2148004a080008b080019901c4ed400a37e6c0002612abec0004080035b00768c801e10000139388b0803008012d100cbd0805a08090c100c4448014503f6c002808025f900e9f480560801af3013388809c08001af08001c100e6c1001c3e644800603d69980002083f2470001cc80b20800053c49920800e080048104fba480121c016000fca3db28007e0800fa10022f4815a0e10d8001805e2d800a4080035b068680800a5c352c024c0800e170afc4480260807aa100074880040800b23072780809e,
  0xa121d0004e03c5dc004e2b2f48007a2b1074002808004d50183e4801e08003b30165a8802a58296c007e01a898009c06489001d68e7e4c055e080cd570030f88138080028310b9b88028d55868008c12845000120806f8f0004cc80280cd704000c100002b080013706983500120800043080031d051fc100604cc5000026081a81b00010c802433ae3400040a4904004e08026350f0e88801e028dac003220e928000c0802fdb000c7080301ca390003408001e7db28c880060800053080026b02b95d002402967c00d20801fbb03639080360809dc30012548006080009d08001610709f900a408000c1419270802e0800e950fef04801ea458180062082bef100031480a808024cb06343480f408014590bd2c486ea35aa38012029d378003278e0a4002801d27400380802a8302c75c800608008232eaf7880040805197004d70800e08000ad0800443028cdd001025f0140050,
  0x59e3ac003c0c002c0120080042d0047a480820807e430003c0807808009076a9410837a08001a3080022d09f7cd01ba18ecb8008c1af7500178112aa00066067e6c00ea08ea4000140802b8d002fc8806013a498006c14cd8000040a9818001e080063d609114800c04eb64004e456c1800140800313012620802e38b8e4003e01eb68003a084b4c00060800a85003198800e17ed84003cb9a554005a54c4c00064287bc8008c0e9aa00006191c6c00187d0e94005a07d750078c0198e8017a080025103788c8054439b14002a13671800100800313010338802a08021130014ac800208020ef06eb10800402d888004a080139300ca24804c080468d0018cc80360861e85000150801e1c7acc003216877000420800959016ffc802408198e50000c4800a034f500014080042d0a0fb8801c,
  0x88aa1500001c81e6080031d080032b00aa39032408013f900580083ac04e2880030087ba37000168801e091d37900003c800e080fc79000130802208009250454a4800c0801b2f005514801803d7dc004a02fd1000480ba2c0003408003fb004e18801e5f4d74006c10cd04000c08381d90000e480381fce140024090c14007202e010000c08041bf03c2088022083080300020480120800eb70560d0802a551f1c00540851553000054801a0804a0f00f1a08024d1738800dc0800fd3028e60803c6e9bc8005408006656e82c081c804cb30008406e05803bc08003c70b803080be0800821562ac480b607b4580052080d65d0006fc8264080022301d60480120829f2f000be8800208002ef004c0c804278bf9000120448940018bfcb6c003410302c00240800107174abc800875abec00164290f0002605420c000c32aa3c00120260380036,
  0x80004708000a3095721001c029748014008a1b4f000028803a09a4c400ec01c79c02b00801f1b005484827e080002b08000a7063881005238079c00d43d563400ba080079d00ab4080460813d330000b480481cad9c0006080015b080056500e5f9000609e8eaf00000c806008007278dc534801e08001750101d080020808d5b0087c4801608110c30037208026080a88f00101c801c0805d470044ac81b8080b9ad00035c806c0819dab000344800608024c50006e880b4236da0013c080cf6500016884940800acf003880806c0e06780004080c4010007208078080058f036e10803c080de6d0077b880241db05000023c6de4001008021e901958480fe08346c30002f0800a08013c334e21c80068ce6b0003804bc400058024930000808000d30b108080480807bc70004f08070370e900008083150d0007008064088a13f000048800c08006a1010920805a58abbc005408000c701ffd48032056060005479086800d2,
  0x7b9cc401080a5c340036083ff5f0002488004040f50002608050ef032ce480280800043080018505049d0002081640f002590801008029bf000630812208013870187e4805e1b555000c6080c51d000474800e023c4800540ddb00003626b4cc00be99eb0802ba080238f0eeebc84fe048668002abff11c000408002f901734c803802777c003a0a78980024080015b08001cf12e8e1003c0eb1880056c5a2ec001e08019fd1723c080040800089046d2880361616640038c81b9c00b2080dc3900283880200800d85001198807c080009708000d30377410002080f1e70037b48058080031d0144e48024080187d000a2c806c08008719e5be4802a0804ccd0011288030080019100eb088008080f9710006b8802a40cf4c00160a4e080096042624004409279ff00002c802e01d898005608000ad03e45c802808000b31fcd4c801808037a90005f4800c024d74001e080004905f2f8805c,
  0x7e57c0090c459fc008c1bb404005804b33c00304dbaac006c618e64000c0a0e24000c080068385b33c80784a451c000808032ed01372c801209cf70005a0807cd5000dc48004080388f006d4480301bbbec00a81c2f5402360311680414257ed0000a686634001e080061f5faf60802a01f6bc00449a5124009601b6c8000c082d1c9000500804001e4800018081fc99000150805437f7e80012085283500003c80447994cc007208149b10000e880fa0c366c000802a094002208084130083708018080098f058860801e08bfcdb000054806002a324003c08051470007d4801208027e3015fa88084080260500210080800800137d04000812a08002b303e36480cc084048700054c802408960e900003c86260801115137080803a8108040006095d000050466ca00036080094f00a0ac802e0800083080010f3e3f890002,
  0x80099b10e06c801a0af87c50000088004780120008c081e47500108880100800af3003a08805402b74000022da99c0076b971b0003c0804b4303f9488024088290002403c8e8000c1cdbb0013e08512c900003c81b22642f0001205ebbc00ee08008e1001b30809e023d1c000a0800a85005580800c081315d000348802632de7400420800ae528fb988346080c8f9001dac81142e4e2c01a60804adb000d4880460807835000294802608040b70029c08060080016f06d70080180800779005bd080181cd1a00060080028100c6a0803c08010850013a88022080008308000a702138500380643b4000a03c42000ae05fe44001ad252f0000a0800233024dbc800c080036d00792c80860800e9523a5188006594c6402aa1a3b68006c01e960002a2ad74c00140d2eb4002a0800fbb052cd0823a092bf2d000034803608007db0466708096080cbe900020c8070,
  0x9d474f000010804012243001c40ee0a8000608023950fe344800c0800053072cac80286e13e40060086bad10000fc80b608197690014c8805247d5dc000602d7980002080161b05369c804608011c50052f8806c3c147000de0800f951f101c81a4081ba0f0001a4812c08dfdab00003c82de7d187800b80814e8b000c78800e09cac4009c089a0730000348010080035b0fe99480140871ac00100801ac901278c801408032150073b4800c0801e95000d248016080238f00bca08054080004309178880140800eef01baf0801808019790636e0809c08020e30013e880220800edb0bc5a480b041b86400344d1264006c097167100002480060d3038000634aae4008010b05c0090069db400b2805f980242045224018c28de7c044802682c000265c6680046087dc650000e4802608008bf0082a0801e02993c01305181240044cf6f4c0010,
  0x7d7348001e080127d009e1c800eb77790004e08055a900880480e8050394003e08055f30007b880580829e3f0009a8802610ef8c02a622ada000ae08010a31288ac808219ad0000922dda2400520800f31000f7880180800b1b04b828805a0814a40018db79ec001a041d100036081d6f900011c829a0800745023fb081f84da1600040037f2000300800445007f80808423cf88000608001eb013584800c0326f400180648540006080028d01e1688018080178d00d3f881da08067e500a89c8126080831b001a88801208001191f86b480320ae6a0001e08009a30049fc803a03a530003808000610800251033bc1000a096534005008182e100202c802e145d70001423df9800ee080b70d000e7c80720447d800aa177c14031c085ce2b00018c80de08000ef0b3100800202cc3c011a746ac80078024308009001e0e800b4,
  0x80003504da30804808004a9003360813e08000df0f78b4816a944f900012080476f00107c80644c296c005c089c3c01b00829fe90000f4804c08020e3000bf480146167140004080314b0036cc80380800841078d348198080af9f00031483120803497002b408018082e06f000070801007311000e40808225000378800808070ab006388801c080101f003c608006083e04500006c803608004bd024708802a08057b5000f3c800203bff0001c08005c920e6088264080049d0ed8d082f608045130046b4804039d5cc001e0312d800aa080130d002e84807e187dd803000ae548000a0806c7700045c801e081631f000918800659d834001405cbc4006a0800a39d76040807a0802f29001cc48034080030501aeec804e7cbd68000c08c8b9700003080180804e0b000480801408001bb08001c9063bd9005a0801d87016e748100a1094c0060090529f00003c804403c23c0066080732b00785081cc03cac80288,
  0x40ea3c0052081a95d00195080980800a2107f40082ce08005f300f4ec82d204ce40017a0eafc4005a080119b0134488016629ba4000c0806c7d000234802451cda4004a08000e3019b2880069b50dc00163810c000b014006000a6080a60d000da480360806ee30048d88006080667d0007a4812247d87800361b6a7c006408005a701338c8018080032927534c8080080f8ef004aec80c0080130700e1ac801208001610115d0801c0827d2d000498801e6777540024080c59b000354801ecb93e8000808015651188388028080122b09bad8808402ea7000bc080b53f00030881b646e0ec014803513c05003b741c005e0826eaf0005408020080a387000e8080065763f4000a08060df001c20803c08001a30800337018ee9001448544000360802fed057c44801c0800223008cc4806e0803b2d019f408016041b5c00060230280002080405d004ff480ac025aac007e,
  0x2d6fac003a0800283005a30823c04439801d4080006d036e508034252d3800240800239c97d4080485f6610005018e3f0001204c9b4000c0800517006b14801c0801a2f03465c81029f8ec80018454e480012064bcc005a0806947003390802c2b13d8003a247ddc001a02c450002a02f8b40004080083300744c801a080003508001390fc581001c08de235000048800202303c00724f5460020201b5c403f202ea08000c08002d708004eb0105e1002a03d96c000a0800a850b3568818c080032906dfe0801e9923c400920817573001580818c0663280066086ddab00007c800a1e262800121d4444008c08021fb01313c800c215704001e0800aab013d4880a0032dd8003c08003132aa2c080481ca3100060080061f509f10804a0c7ec40010959afc006e0806e3b000fa08040036360003287eb1c0054,
  0x3151c0022497f100066467094003e0803835039898801c080652f0004b08228670920024c08001c1008b3880360801a69017484802c10ea6c00100800773001f8c809e6a74c8001032d5b800f20498a4003c56a11c00180805a95000454802e0800053080016106d921000e0804eb3007d5c80281ee274002408025010298ec83020801ad7012778812c080037300d7f08046084017100021c802c0802db5001064803c080b7950001b4803a01ecc0029008016e50144e0804008103a3000c6080240a6cc8002c080b85500ab80800c029f48007c08004450039f0801808018c10a29c0801a080186714546c819c11a954002c20cc8c008a080675100b2d88088109518011008008150184e8803004f3280028080014b03cdc880600800067621a0880360808bfd006b64803e0809b1d0024e083520808b910001a480440800ad9003bfc8046023598003c08002f9005430803c0247f8001a,
  0x8001a501a4e48054080f1d5001b548006080092f2738e8801a080138700418c803408093e5005d9c808018919c00700293dc01b808004cd00c53c8034080025900b8a480500765dc003c450f340130080014b0370d4803822f33c001ec10c700010080058f1284f080cc0813f69000fa88018081d06b000ee88018095e5df000018804808f28ab00001880b002dc58003018a438004808016ed044188802a0803bf5060d1c807608082fd00061883fe20f4c402ec080026908002dd0161ad008007aa64003c08085d3001e7c809a0802531000e5880660a4e7400300820c7700009c80b00800d2100ce9c800a080f1a50003d8802c083934f000040803a084a1710001a48036502c20001a0804681001a2c8054168e5c0030bdc92c00882135ac001a2200a0004208001396c8a7c80044d694c0078aae08c00083577b4003c0800407008b0c808e3c9b4000b44ee0880032,
  0x801e2f09dce080660404ac0048265e840008427f0c000a0800a9f0e7ae0807a08025d9008fa4801015a9ec0024071a9c045208001d3075760835a08091ed010864803408019fd0390e4801e08000c108000e57f0879001802e8a8007201a49c009004ad240012488af0004e3cfbdc0006080464500b3588006080023300ce04801e08007c3020d00805a552684003c080006708000ad0f882d002a080006108000710613810002083b0c0028080328d0010ec80268226e000a2087eee300001c80040b0d3c001a0855999000220800a0f0c2400600800acf049a348002042308001e08006492e988c803008003971444ac80360b8b80009a28f50c001e0800a21420d508078024420000c08009d901f6f8800e080033b004cfc802e0805a7f007ad080322315cc00720823e810000f88004084a3ff000240802a080146b000e4c804e080016700a89080aa081692b00065c85980e50ec0018,
  0x39b238003c0801d4100279080960800f4d004dc4801813caac0014ae9af400520e96b8007e36f7a4013a048158003022971802b25b393c03220807cd5000ab08006a3ee7c003e083b1fd000058807e080059556b6048022080125f0189a8804e08001cd1c99a4801487328c0058080082900b424802051c0ac000a080010d080040f03e58101260805fb3005304803601a71800c2085138f0001b480120801a6b0dd360803c04ac1800280804be90155b880320802ce900599c80040801e0707f89c803808003ad03eb848090082650d00013c817a0800dcd005d3881c808052ff0007b8821c08006c50800757003da10318080b71d000230804608000b3063c54802c0bd326b000004800a0816a6b00013880240946b00036c494f40018080006b02427c80369c1f6800080801241003cc88046080177b00729c8026836fc0007c0a83480020214ac8009c0805b250005f0800c04f688004c,
  0x80044f201220800408141b9000978805641d85c00280b832c0018080060703a6d4816a08000fb016198800c4dd940004608002b30457bc803c5210dc002608000c70770b081c22b48dc003008008db02473c800c0804859000d84803408020470221c4806608001b700f84080240804255001e78804e08028d902472c80360800071080017b0617d100480800eb7042de0808c033f2805b2022d3c00d861e28c002e0804a7d0278b8809601eda400060cf1200050080090703c28080b21f6cd4002a08081c7007698804a08004cd007de4800a082fd490000608062a19c0c000a0808e910005b8804e08004b10ff38480720800599bd2e68806c1656f000200816987000c108078088340000a08255a100006c80060801faf08c820802c19c858005e080594d00084c802a0df36800b6af559c00e202fd480002080015d00dc6480300834b910001e4804c08022250756e480360800511002e20803c,
  0x805d190196d0803a08014b1016134804819ab5c001a35d3080052081180d00279c80bc59076400461b27f0002c08081bb002b58806401c29001dc0800647139fd8807e021f040004682b9c012c04748400481b489c025288d7d801fa2f5e7c00160677e800320c87dc00060a6d08002806b598008614131400be08005770623a0817a080042500486c80140800a8500152c801208027a700dd20800c08001370b1aa88090080112d0779a880b2080016707ee1c801a031b1000b8084dae30002a080500800059044c80803ac0e694004e08001a379d9d08006080046301143c809201b9400034081e31300049880c008b5391000018804a08012c100158c8036c7dd9803d204147400e40889ad900001c8046020a6001dc03ec480060080107912ebe88016080025103e394800c0803e7701e3e48078080261500336c807e080281301f428802c,
  0x8024430061e480c01827dc00a20801b650602d88076081dba3000dbc8030080553901172484c40a98bc005e080042703643880140802f7d00e39080cc25d13800540801d7d00421080100803c35052950802a08012730209f4801e08001f34061408072113394004a080184d0da2b88010080e9330069d8803208094970002b480044cee7c00f608001993350108062080007109c5e4804e0800053035110805208012af0045848032135ff800480808ecf00302880be02172c0036d55a9001d005e0900448073a4000240800233026f2880300800dc7019818800c24fa8000609f09c0000e209abc000601cf480046082acad0000b4806806bc8c001c8ffa2400f208057010049608234026498002e0962f8900000c803809764ad00001480ae0901900004ae0e580042081d3050000cc804208001075a4380803008012411b9420801e6a3a9400323173800018,
  0x800b990069948016b2cd88006e9bf04400b403847c009a08000e9035e5080980805e750006e083f0080bfd5001840806a0807861007af480b0080036d0800641006bbd0064080013301629c800e080076d052928802408000e3097d60808e0814dbf00066c80de080224b00937880300651180078100025100c52880bc0f424000040800b5d00bc88802603803c0046080043f09ebe0801e098eab500000c80380a33ac0118080d2bf004794802c256564000a04a058003209098c002e19ff0806304ee5c8006e044294002e0800a135e04408038080582b00d330802408000bf07a5a880ae080c7f90003dc804ecc64300052080183b0081fc8014d73594007e0430580004080017f070ec080ba0807441000fb4801e0800b99013dd0800e080642100a13c805408024fb0405a4800c1a1a1c001601b6d800780800191018348801e0812739001164807e08009d9006ba0803ec3206c021c,
  0xc335800360584cc00420801d5d0d5ed8821c180000db47cc082860a3fbc00b40800c5f0d75d480c686d240003c0800cb3300fd8809605349c00200805a67002374804008090370020ac8002081e3cd001388807c360660000805efd0000c2eaf080006080748d00051480040804261022af4805a1c23300006080010f00d8cc801e080018d1af838803208002c501e85c80962f96a8005e096e940018080d9f70019bc812808000c10b65ac8046080152530d53080380822f8b0000a080b408512990000c880cc6babe000424499a4005439886400ee080b39300169881ac08001eb0d9a80820a1da3f40136517800010a0b770290000048028080038bae804c80aa0806601015da8801624d1640066080037132c190800c109c980060080dc93000348806e044c3c002a0537f801c0083fce9000168809e08040430038448052044b38000c080029508005db006b71006e,
  0x807bfd007c34803a0cc9900006112b84009208111fd000160805826745000300800bfb0244508048080668b01fd4080060c92c4002a2db220005403550800420800853007bfc8032086fb0000a08614030000b480860800425004750804c0807883000258800808f4b8002e0803a1f0039fc80260806ff5000620801c080044f010338802a5a81e4008a02b5c00002080106901046c805801dde4001ebb3d7000780801c2d000d20801207e12c0014080127309cb24804c02fdfc001e080158f015b408014080546b000608820208005db00264c82b80800c5b422cf480264c649800520800e3b0010d480122a3db00020d5f1d0006a1a0e14000ece0de00040080486b0043e08060081f325000360813ac020cc02261931a000b408000fb042fd880325118ec000c1e58fc001e01a2c000180801de1025c90801c0216180038,
  0x8086b300077882c408003d710cc70800608004bd04a6e4801e458398001628000077491cc802a28fb78006c0801f49000e1081d003e090001e0800c8300dbf4800a0802c9f0afa40802c080004308004a903b0a9006407e7e0009001b000001a1d7ea4005e0df050006282247c03900807115004264800a04d4d8009208290ad00005c8004881cf4003c08025cf0a30748030080036d31a574804818aa94004e0863a9f00016880360800223032364815812ba1401ce081af1700019081d808009a900dc80800201c57c008a16a668001208118510015f4800a08018e502cb50801e43eb940002080075700a27080600fdc1000c07ef9500016082cc030002dc80420bb500001e0c74c4006e0811eed003b088028080773500217880180807d33005ef880123bfde4001e1886e800480801efd02fef8841c080279501334082c406b9c8010207f60c0018,
  0x800059080011b53559500160809095000b40805a0807d09002814803c02d47400302a264c002004f754001e3523e800520526a400c0464bbc00ae058ab80006080eb81000114803217175800b408098dd0002e0806408007e10b94a88060080103f015978813408000250d31b0805e10000433e91b482cc258cdc000a114d68004a0802267077444801c0800061080015d02ccf50242632618005409d39000968edc0c000c08722650000d4801e0800067af57f0802e255ef4000c5e2fe40066080033500a7108050082fdc10002b0800a083f1b700033c80b408062e90065ac80302b93d400620800419245db080ee0800949b8182c821e0d3a68000c08046c900eda0804208006bb011da480d6080213500fb1080d2081001b00015c83d4068c840006080022d00819880820800b2900413480c03aab74001809b9dc0030070e0c005a0838465000630802008002b300dc10803c,
  0x8026d50993748054080e4cd00496c800c0816c43001acc800c09afb400282760cc00da080059500aa508022082542900105c8006080079f00c8a08026081997f00010c80040816fc002a01d4a800240800469114f90803c0800aab4a332883321915b40046080020b030258813a080834d0082348052449e50002c0888e830000588006081ed1300025c804c08174d3000924800824772402d00867927000034816c0800c412f6064805633c280004c0597a8003207a264000664dc780018080016101a828801c59e4100006080187703db9c80066bd5b800540a6ad0002c931298002873b25800240fdaa0003c08000df03fc18802c082f5070002b0806a08001b70570b482e408013d90276bc814a023ae0009ca45be8004c7aa7b0002a0808cdd0002ac80d80c6bf4021608000a7080028301a6a101c40802ee70090f880180b4278000c023d700012,
  0x80078d604334800a081458d00106880020803ee700e7d4802a234620002e064794001208009050ab6608042080430f03b87480bc01a65c002e26a978042816655800120800be9001cac80120464500070080bc6f003ed080720800529064f74803693eac0005c01c4a801d40241a0007e0801979028a5c80a857142c00120805f7b016d5080280800241607f208030080026937df4080a208055670099fc803e0800c113de4008028080022d24cdb080b4081df45000498803c0966f000080806b59007e40805871d4b0002a1f5c0c001e01c980003215719c004608409690002d0800e08001af07b89c801c080c7c1006594801a020588005408001c93d1b60800a5c89d400b003fc94004c080a7ed0013448014065c6c0064080015b062e8c8234080b2c7004ee48158aaad5402ec3aa0ac01580800ce3029bcc802e088ad730000788002080ce93000124800c,
  0x801247000f6c803c0801d2101032c8006080062b027b28801408059570045b08012080c7d5007b64800a03f28800ce11a99400fa02368800c687e91c039e0800047597d40840c080321d020ef880060a7274004e037200000e04100c000a03fd5000480800d1f77d8408044080a81d00414880582142d8000c4f98f0001e12b994002608003d19d0648806408000a7080036d02e0e100aa080b50f0002bc8046080033502f9408014027ad8002a0e7db4005a08012b9026e70803a053fac00267137d0000670d134000a51747000f035703000ce0bcc3c0256080038f021df880c2a80344002808725f90000248050081407500019c80700aaebb500000c801409334c009408004e1080076d00500500240801df900933c8014080eedf00518c802e086836f000138822a082aea70003a480cc01f47400ee080130d3426f080fe03593c007c080397904e4d48188,
  0x8107470002ac801a080325907c270800c35ba38001eb4341c00300c1a9c00401ae29c00480837d8f00014480540815ffb00023480380f9c4c001c031eb4017a048eb800320812bd100215c802803168c001406b06c0096080351d030200800a16029c0066080017f223ce080bc08008bf00a7a8800c080028118c610802408a087300009880fa42684c023a5ee060019208001f703807c80080b3fcc0016040380028a08028f7004e5c8022084b8770001988044038b60002acf854c0030b8019c0024810adc000a080015101e7b080140800ed500774880a209525400124df5000064080058100c2b8802a05aa8c001208f4c00140080970f002ec0801e08018d100def480c44d046c00d80800c0b867504811c08e616100002c807e02573800cc0806f8f00d10080040801951099078802c080092316a2a0802a0a531c0028,
  0x84d3110002b880569cb33c0066049990001e03beb4002a960b8000c48990b8000c21a560006c0801fe1049818808c0800a7b167bf0803008373370001f08010d90b30003601e6b401be0752c80120219c08017208218e300008482e440ee0c0280092c6b90000248170080020b00a154801c08025ab05106c800608002512a5778803608002590dba44800c45a3bc001e0803067005d48802c062e60004c03be98001408001df07f760805e08001f7545ae4800e1e1c88000438ba400002068e9c00280493440006165120001e08002f9046cbc80800800a970018d4800a672c900086080181d00909480c60800c3101cfe8804016b46800360ad184000e080637f003eb0806619f63401e02adccc04a20803701001fe0805c03830800160800595002a9c800886c20402e608004a900e160803808021f104cdb08016,
  0x473fc00240803d37009bbc8022044790001e0801ba71162748054126dd400660802da900192080960800cb308fd9c8006080006b028a2880500807967008458800a080350901b42c800e026d880046080013d0a932c8038103f4c00222f8c38024e87baec022c080017513f68c8108019e3c0342080033b0219f0800c01cf98006c2da920000c08024d70f73c8802c359b1000760803f4100bc4c801a080016f13cd308006080020b159a84800407c17c005005b04c00d608005270151508044080009d08002230be9d9001e350c8c00720800c8900bc38801008008510506b88014049e80001e3f14d4002a0800ab504e0d080640800fef1f31e88044982e20008a1d689403de080044f13663080cc11619800d041e3f8001e08003fd08004c100641500140807e6700a3ac800a06c2a0000c08001390c8b08802a17a1a4002c081de190004cc804001ef84002a,
  0x937e00110080006d08001076f1301000a1c0a34000c033a8c003c0edaec004808003770360b4c006081bc430003c0800e084892f0000a480060801ec7033ec8803a976f74003618c618000808016690f0668811808006f10029b8844a0efe8c03cc863db400c608016eb1551c080200801c99006680800c104ae800480b53c99000008801c5eec6000660808bff00d9ec803208000c108000f102d251001e1e0554003608000e52df658800c0803daf011ad0802808002dd020ee08048808cb000081cf0c0005a0e809400840808f8d00061c809c080020bb25cc48018051ddc0024084f51900004c80220d1df000f0080706300f8d0845c085b0cd0000a881a40800fb310df708002020ecc001608148990021008002081a2c900013c801e080985100e540804601a0640074452234005403eac400185cde8401e618f6e8003011385800d20801837002c8c8024,
  0x2816c00d812fdb4013008012c104a1e48038080089b001a84805e1adcc0006008104bd001500800e08b16b300001c80280b022c003608182390019f880380800a7f05fa3880e211043c002408000c52272d480900804a0f003ec4830283066800240800c0700b2c081080800fd9009d7080dc080006d5529a881dc0800c8349ad4081980b24f000040801e7101492880dabb815400040800185017c94801a028ac8005802bc98001e047934000e0803a1302e57080764fe96c005a0801f0f002fd080022d2dc4004e3ff9d0001e2c37ec012402d62401100800dff00fa4c827405ebe4002608050d5000c08801e262a14002808001a50160bc802008042610005ec803408010732dcedc809608002f50e62c881d008705eb000088824008008270032f8804608016a90010bc8026080035b08004cd006ca100120533a4009608001c1009dd08004b91c78002c0910d250000108028,
  0xe728c001008061b501b1748002080214101bad0801c7db3f8004808007c3037c08800e031dfc002208001c10094c8803c0802add007770806808019970078408016143a2401140800b99008cdc80204c10cc008a4df918022e076a44007208000830ebe9880be0800c0700876c804211ce6800560801ce1015ecc83780801afb1bb9d48016080098fa8c990800601f89c00200f02740058d4ad14001e080357b074ec8803e080280d03016480464567b0005c40385800dc0d902000120300b400122a1ea80008158138004c0824ac1000f30801808a6c0000c0803fbf0020588230080043f0606f881740800dab0014e08046021e34001e0804729002fe8803c084d2c1000060800608000bf08001190db30d0050d60f0c00d808032f90024bc81de180078001206875400300980ec900000c805008002f907a54c800a0d8930005c08001cf03e918804e,
  0x800061138384801eca5d08001407d090006608000f1017104801c100002f476f7c814608004a9006f20805e0809c650001d4801208000e302c4c080441241a8003c25b740016e0801505047e54805e080141b00631882662fe1a401ce08003295c1bc0802e2c7dec0008080c28f00145480340397ec004e081db1f00015080060800427004af4806c11946c0032080327b00293880160336cc004e08001f3080061701254100b40810fb5000918800608afcc0018080008b080013912045d00140d2ee4001c080ef1b002454800c051a74000c0800dab0855248006080009739828080080d74700052089f63100003c800c0801ec7017cac804e0824d31000078801e9bd96c000ed3c6c000060822f090005b4825201b83003ba0802195028fac8070080061f00576c8020080067902effc80460800223080033d007d71006c080125f018b2880980806d39007a388052063414007e53b30800720e181c0008,
  0x4659c001a080030126a9b88024493390009a0801eef03d16480321e4b0800344f2450005404b408002408013bb001680808408001390103c8805c081314d0014c081306cb22003a2082883500026482a8082808b00037480960800ffb009f20802a080055d005ce4801691c3e000480837e7d000270805403a8a800202b6cb8000c080247f0590f08096318c44003cabcc040010ab402c007a0499a80030080092f01dc7880480800ab501c2c8804e08356d70000c480481fb4cc0004c1971c001a08039b30561808052b6db94008a08005ab0093a880180800493004878801e1241f400620279680028030f7800742e38a0012c08010b101253880c001ffb8016c0800a6100657082b234db5c005a2459b800cc0800059058b00822a080f80b003bd4812c080035f14a05c801608000bf2d3e2880380ff2f80028d9b138002a,
  0x166afc005a080008b2240c0805213110c006008000c1d42a34803e0800a970217a080464ea1c4004e05a9a80014080014b02d2f081000809a91000ed080246297d8073414c02000040800a811159988018080071f007188801408003ad18d600802a044c9c0028083c78d00009c805614dc500030bcbe1000b808020fb0379e0809c07c87800200809d2d000f28800c080009701b770803a080023308002f901fb6d00120a7c280086990c2c0064080038b0392f480260a43a8002a08353e30003448024080393d059e3c81262c2e10024c0843e850000c8835a0806b9501fcb4804c06a80c00620b2358001c080008b0685b0806808011a1001a0080041b7d88002a0801723002814802008932c00160802ed3002958801808002513090d8802a68480400180800d8d00a38c807801acdc006e10194800100801b2f138be88084080058f020a90805c0804229000ce88076,
  0x80017b03f40880aa080059f02d67c800c080785900bee48010058434003805d244006c0801e49082ffc82b88f59fc027008016390248cc80300801241071624824c2b1fcc008e0668a0003e08008bd00821c815c080095989f47c8036031f00001008015cd003de0800e0806c5f001dcc80220826527000180800608001fd01fe5480a80802969019f2c800c080101f00f51c801809b5dc700000c802a080285d005c5880183cd48800080801ad50128d880ca1921140012084f83d000030801e0802911000d2c8012087410b0000f0801e080332f0201fc80fe031d18000608005bf0036ec804e04acf00034080abd3000bb8845e08011a50a028c807208065ad003878837692964c00320804fd900ad78809c08000a701d0c0800a51564c002c080114701f0ac801e6f3a48009c0800d69001ca0801c0af78800420800a394cd814802a0aa3700018080683f01dbe0800e0ac244000491e2340044,
  0x801181001438802e1a1054001425d05c0022085ec030000c0801a05273c0004080121d002484806c0825fe5000294800e080758b001790801c080009d6d4268805c0803c3500076080100800b8d822300808608001b7008c74802207d9d00024079188004295c52c000808013ff001fb4801e1bdf58043c080079d004fe084ca0817eff000314804c0801369009f8480780891b3500006c80080d612c0030564b5400222142900042080075101da2480fc08006c5007284800262cbd0001e7afcbc003608117710001e8800408019b1006a208026070b5c000408024dd0069e4800e0950caf0000108028044fa0000c080092302b638801e12492c00261ffc4000180ad2d0008e0745d4000608001eb380ec8804e0805dc1004d648002080051500fed8800408022ed000840800e08aabed0000bc8130080074b0e63dc8062080094d05cf8080767c32cc00980801c09002a448046,
  0x8515e70000d4800a080040f00ada08012134ea4005a0209880008080153d033d8880a0080159b01a2988012080163300642c834201c5f00020080068503be90803a080578901574480080800fad020bfc800a0800d85003f48802a080328d01cf8c8030233c64001208006fd73002080180800067024a5080080801cf903c3208066081de850002b4803a08007450e77208098080541301607083de054af4004e19d8180012080018d028eac80160800119080068301abf9003204829c001208002e700ac008016083fbed00012c8048aaf73c006c0802e850008ac801e0800aa930b5b0807298b65c001808010fd0053f4800c0e9124000c40ee34001209cd38000e04c37c007e087ea93000050808e080065b003edc80421efb7000020d3f54023a08018c7138e688334080ebc100087080cc0806f9d01c578811608002d70ee97c819601d04000143930f8009a0802bf30028a4804208097cd0002a0802c,
  0x8005a708bfc080040d591800120900d8900003c803602680800903b38980036037f4400f8019ab400ea08001b702edf8819608048e50006548090081365b000ccc81701b73cc001c04a7cc01b8129ea40030123a64000a08094e100279080ae0fe45401320801ea103f5d0800e0803217004724802803764400020223a00058080077943ee10802408001010e899880c8080044f17b7a880fc08035e7065ae080dc08007bb004b788014080098916c10081b01a0b60029aac717400840800209027394802298226000320d2a94003a0349c8006603ed6c0038080702700080c801eac3eb000220800a85027dec80320b705ef000008801c4a8ef000de10ae5c0012080b82d005a90801a0823a0d000cf4802208007510fe8688026294cbc0300070f7c0282080013d2a8258801ea9a3bc0064080001d080036d0e21950030085fdd70000e48038,
  0x9f208003c08001df05ec108048026840002815a1d0002c2f10c800060802f45003b2480ae08011ab1150f080be280bfc00c208080d70131b080cc029ca8006c68d440008408068570006f882760805a29016d54814a3eec18031226d6d4000a0e5c800084a79b080030494ef80020080107352ba4880360800f43021b6c804c08004c101836c8050084a85b00008c8028084fef100030c80320800185025a8080166cf39c000654d9c8002408048a100bd00801802a630009c08009ad003498801a7d853400460806da5000618804a080060d0057648042246bc000c62ab464024608011470c6bd8817408033eb00f340807008004cf1b0f60803c08155f30002e8803003607800060988ba300000c804808019c700576c811a0801cc90f64388062028e7402c4080ae590009f4803c25c8dc0016080006789dd9880140845aed000320802224ca8c000e,
  0x8025d90018b080041cf9680032083349700007480242be09400a006c4bc00ea080034707b43881f24a73cc0218080109300a5f4800a082b9a5000540804204e6e4009c088ed210000b4800e04635800100809e33000348806201f544000a0800d87012b70804802f3a0003201f66c00d208007eb01a0688154080038f3fd1d081ee0800e2100fe148012192a10001608001a5080052f00d5b500780800b9b22a3c480683b63cc0060081cf0100090480cc024ea4002208155c3000228805c8954f000061df3e400044e18fc001808024a1001524800608009f50564608350080071f002500804e080314b002224805a08011d73f8590803a386964001454340c007208013bb1a6230816608000c502b5fc807a08005fb29c4b0800aa099a4034802786400d80801d3901446c803c0800d8128c584800208466390000a0800a0800af10b52fc801814613c0006080fc4f000c308044,
  0x856a3d000054807a080164f0060b88016081f9210005f480022a3e98002808001d308002ef03295900080d2c68007e10715c000608004ff212920806405c3b80024080009508001016aaa9100480a6380002605080c0058080754d000264803808038d5002c54807e0800b6522bb6880ccaa1880005408000bf06ce7880100804787017b688044080091d0083f08024944168002a080061711cbdc808a7f708000600800df3296ec081d4708fe8042c080130701ff4081a879cd10001810f14000140337a8001008010fd43ab688014080089b00fdd0800a02f664004208010c10064c8804408020b106eb7080d6a18374001e0335880012d1d4a4001208000c10c2e80801e0804be500e304807407c94c0018084e6af000394801034983c010808094970024fc80380800b5d4274b4801e046090014435903800c408001af008c40820c9310a800b80800a63c740588044,
  0xae88f4000a115140006208008e9009344800402a99c005a0801025004a40800e0534c400040cfa8c00080810d1100166c800a08012df0012488012080521f015f6c801a080032b879ca080a04c9da0002608049970248d48118088fc4d0000fc80920805123001e4080b4026558044ed8dd1c00200834f4016808050ef001c1c8228084524001c0805fd5023e5c803c0812b230001bc8006080dd7d000a20803c080275500f1c8805008006d90183b880042961000026080051501750c80520805dd7000930806c023b68008c080006d0669e080340808fc90011e880120803b81048954803c080103f05501480500a7594003c10000b5ac98c480ac0969e4005a0808edb0016388240b7b928000208002513790c480584340dc001a632b90001c084a16d0000488012080079d005eec821c08021e50470f48012086638b0000488042080468b00ee8c802c3b60fc000c1d4fac001c,
  0x18029400020800b3f0996b0803c08002b308003a10129590016133164005a08001cf080037100f649007407291000d6501f24000809ddd25000014822e08445800dc0800eb702ad808074081f6ab000928805e08018f502cf64800c29690400a2aae08000ec0803d370448e8823e08005d13aa274807406734c0018942df40034139cd400ba080496301fba88054093384900003080080d1680008e080142f00b6ac807e14d318003204cfcc0036271928000a23219400f861693400060d70680042037c04003a08005ad0d23f08056622a840052125ac0004a01d50c013c080037300774c812e4980f80174080004908001c912d151007201f954004208140090018f884fe150cc400520801d71007ab880ae08003f5004674800c084d1cb00003c808c0808a19002ddc80220805bb1009c78802404dfd0000808000c501fc4080220808acb001ee48014,
  0x5f33e8003e0473ec001e08008830028a081b608049b5003fbc8022465b1000420805eaf00257480020ad6d800041d5fe0008a0800481005bbc825a66a3b8016e01f78401442d250c01c017751c001208012c10186f080180323a0000808024b5015850800608011d7325ed4804608228650003a88098080002f06e1b8803405dae000380800305051670802a08000c508000ef06b7ed001c9449c4015008002c515b8bc809208000671832608016057c0c0030080068500e1b4803c0800065080015b039e7d013a0803145000e08805e1169ac01ec080006708000fba0779d03ec0800bc3004a8480724f20f8000408540b9000270801e080a30100dd6480de09a09b1000018801203882c0074080fb470013dc8006080015d37b100801c083f31f00004880320800a674dadfc8046080e3570002b880060802acd00b154802c56e04c000a080013d088560818602712c00140b88f400060813cbb0001608046,
  0x8008154bf3d0844e4b4b3c005a081e83b0001e0806e2793f400540982ebd00001c816e8dbbc0001202486c0040028374007e08001750ab1e0803e9c1954007c8e788c00240801ab100099c8012184140000e08066d100095c804e080092b5c5238800408003f5007e008042dab1dc00544b3e7c0014080028301d75c80ee068e50004478d8b8003008003df1251f88196080210d003054819e046380015008001b101f56082e808007f71b9d5081ce0800a7f0016bc800e081645d000838807e08020630074cc803408064a300141c802008093ef0014a4800a5e9920001ad5f64c004e305150000608046df00a95480f007234c0036040e28006408000f1096ab0802a14a924000e0804159006940804e14480c00b208002c5170ac080f20f56d40058080023304239c8068080c9410002b480e208040b10057a8801435737000940818fd70002b88078,
  0xb5260004210089c0036216a50003808000e55abe0081020800d3f00dc2481f0baba24001a08077a700057880d09278e800061a4c9c002c19ee440066024bf800900801ac900c90880880839e2100052880780876bfd00016880844860f000f01f317003a2210c8400060804c0d000e40804808010e7024f908014147f080018080aa830003b88010031a8800201e569800120800955002774800a6cf840003263ffc400180817d71000344800608269390000a08004080149f000af8864e3dba14002008013ff005e9c800c6ff71c000c161b0400a802b42400580800745155c34802003e014008a08a6ddb0000288036080011b036b54800a0959b8007e036e34004e3920a0000c0805abb0071e880080824065000098800403c75000504366d000a808391d300050080722bca6c00ae08000c1080042702aec10168,
  0x200000797ad3880721eec840004455784003e080064900cd00805808003a10623708018965b200030214bc0004e0800fb300518480660830391000258809004c6c800301f7e98001a3c424c002a0b9e10001808202c1000160805a080a3a90008cc803a9b3208003c9f0a8000da08060df0073b480e821fec404ce080280d005b20803e0804c7f00185c806a08001e702931081fe08000e903276c802007d2c4002a1a048000182d6610005408066800060800ceb11725c8036080166d00c9b0800c081e58d000148805401a410004c08028bb00f5b880a40cf0500046020034004808ef15b00003c804e08002b352e9a880141b3bb000180800dcd00f680808a0800e2107bfd4802a77054800240ab010000c08005650c82a8803c01aa4000760de00c0074080164f02f35c82ee08001df0a66f080ea0802d1d005b6c801808008590144dc8016,
  0x80161b002074802a0801693000dc0806c2490980022080820700348c800801fd74001208055f300101080604ce7f001180800ae5005e80807208040f901332c810ec81a80003206aa24007203fb78001c08005ad08430080328e6174000a04c5180062082d1750007dc80160803f0b00589880140a75d0000a080b6290013ec801e080148d02526081d601f84c00d62e6308001808837c700010880320809af7004364807e0804a1d00c65880300e7b48008204586400560807115003d888034b66ac0003c58b1c800803221080054080c6dd000c2081666b394c009e08023bf007838802a0804bdf004d6c80520801867023760804e3208d4007808029e301d5748032030f7000e435d41802a4080ac7f001da080180802683007110806e0d53bc01d8080eabb00012c804808045c701035c80d40f8e3c007e23e5b00156080dd0f00034c804e,
  0x4dd444001e080016102ac3080080800edb67c000804808038d7008b9080421ecdcc00c0080018d4ff6b48220083704500009c80500c2bc401ea04117800aa081a7af0001c4804e502d38004640e024007404bf44002208024f7003e708110080043f00a030803c141b78002e084eabd00021c800c0963ac500000c80982cd32c009a0800449005a6081b208001cd00f7ac80e442200c00e80883659000054806eb787b8003ccdf570001635328c0072af494000f2080f9fd0007e4808208004bd038b088200080a70f0002688192080333500e584801e0800d550021c8803c558380001c135a6800de0affa4000608006fb00f78080122da4f400720800047040a5880746f50b000f666e14c0226080768b0001f880f808098a7004418800a081d30b00015c80062723b800fc0803a51012ed08008080307902494080160809f370008348066080258103e868801a,
  0x80035500c130802a080020929e9b4809c080210d00f6a48034080092b2a8b148092080051501d27880400801aff070848807802b878008a080f4a900056480ea080037700c9c08056080003d115b5c800c080040703336480480800f5b50805486dc08770b300003c80a208041ab0011108038080c8dd003b808018310e50001e04b274002440b2cc002e0498300014080067f0311a88036c6afdc009a08002ef0075788012080003d08000f113db5d0002080156705c980800c08091c9008af8811408006f7286f4080120fafe4008808393e300005480120bc17800140801b250296c080780801b55003b508064080048101156880080802a8b000578808a080089f0106c480643d3cd4002c080035b00ae7c800a0802dc502619080080bf36000122c640400400802309005664800c04f71c00b0082d977000244803408005ad099c54803e081174f0005208064d37568000e0802027000b44800c0803eb9039544804e0335c8005e,
  0x80082331f35080301900500096052224000e080470503e31880360805f3b00234480460801ca3002e50806809e560001631037400860c43e8005408001c10212c0815421196802880e4a9803e04346380028082d81d0008288038080258d000ba8803c080402b0058d0805e021c84009208877cf0000b0805e080352d0009fc805c08036310348ac803c080016108001fd0186ed0022081618f000180804a0801d3500680c807608000f106ae00803c0800ffb09d1e88002080d83700664c804e042bf8000408002dd00882080440801669001ca88292080a07900c684806875868401320807853010400807c084d16700004880183ce2c8002a37d82c003ca79694000ec38ff000d00800b23005d3080e4080a00d0001688258034f08026a080e86900291c803201a260002a1ac5840072080a29b0078f8803c0804423013250800a08163c70002f4801252903800140804783018c1080f0,
  0xff654006202ca40055c08000710800233108769000c083caa3000570800c9901c8002608018fd0018dc8012063da800522e2d5c001208000e90135608054111af8010408094c300e5f080ee3a2c24019a7d37e000c00f3e60002e080ecdd001284806e078ed8005a0804c0d0024f4801c080c757005cac802408000c108006d90188c5001a08019b11a504080160d7c4c002a080003d92a9c0809603ef34017c0806139007bc4806a083fe0500007880840800fe9001740806008119ad002400802035b9c0007c0802a6d00292880080800db717726880060ab95c00a018420c005010666c015608249950003208112080c6970016ec81d60801c131bfb30809608020110f3e8480f40800bfb15ecc480b0933b24025e08000bf0c52608052080239500d74c800c080505300162c80420b09a000262accbc003ccc22f400223d0ea80110085b283000148804c29b9e00048,
  0xefed0000662647c02980810cd5002fc4812e0828c6d00036880180357f800181abb0800420802ec1000a248016426828008012717801365ac84c0042080074f0068588018096c18002c080032908004190066710078025a60009408000f129fa18800c15c0600030080001d080062307a581003008072b300eca080cc05dbe8032c019c7000d8080028300de80804608002dd02376c80504abe7402ac04fb7c007202036800960800047162d3480720801d23003938800a080268f024f9c800602338800200800823034c88801c4469d0003c03b2f8003c60558000ae08000171316948002058720002e093c2e900003c80985ee094001008011fb04d2d4801808341f300027c800c080094d0a07ac80060212a00008081ab3300061080040800f0700ab48802a08000df01c86c803608007bb001e48805407cf200012080003d07e414801e08186790003c0801e,
  0x8070a50020a480520800655131f88803008cea9700001880142c70a000160809f61000864801478a574002e59a6f0003e0801795042764801608002cf12be68801210074c003e0802f270062d8808a0d5e74012a080153d0fc30082d2080d19900140c802e0802851029700808c08760800180a81c4700000880e2080015d3aef8480f20f6d1000c00803401011090806009be953000010800c0800cf7026d6882ee3cf9ec003406e84400921357d0000a0802a1d00822c801817dfe4000c0816a5f0027fc802c08005090330bc802206d728004e080006d080008b022525003c08007db0e658c800203644000602ed78000180800209025090804608005c903a74c800c08000952fd59480240806209000b04802608000ad01a1988022082c52d0000e48074080060703868c8004d9a9dc001e08000e908002a506bf29014c0cc05001a40a7887500000881de080a2c500564c8012135588004e088bcc000e,
  0x2b56f0002408014e72d7ab8800203a5d4001208cad9900002080780810753000250802a0800eed079f0480960823a89000230806608013ff009af4826e0801a3f1f2708800ea137d40006080035b0069208042092726d000014800c082ce9700093480060800f595b6e88802a08051a3015004808e0544680038271fd800c4084d753000030810a08001f300ab0480de0800101033d4082c408081430097b8803a9ffaa4000cd64f340030b32cbc001e080006b08001eb050d3100482f8c80007808001cd08caf082ba06783400781188bc0178040adc0008390dac005a03f4e8000c0c0c20001c917868001ec2cf4c0078082d7c700041480d88d68f40002019e38008a40042400220807ef1006b10801408043e1005ff8800c02791000280801085004f208030080008908001b1354001004208001912eea5c8278289a240342080235305d358809a080079f010f4480a4,
  0xbd90a80038080326f006e188022a67c1c005008000e305cfd4800601e3f801960804f87015b1c81c40803d85001e5c80822d1cb0021218d73c01f60800a1300210080303d632000020802983002a64801eb2d0600018042e3001420805b97001a0480780808893000474814c0802417007b2c80c4aaf52c005a08382c90000488002080002f08003372fd1cd00042fa39c0032080010d080016f0103590028082349d000468804e0813a3f0033248006045780001e080549d0017dc809008001670eb59c805008007cd225b0c80fa0800e350525f08032080e575000944806a4cf728007424ca3001de13f914014c0802af10175f4800a08003ad21cf1880e0080b17300c36880a0029268038a0e3a3c00c60807267014e08803808023b1014698801e2d7b64003c90c29c00880800ae700a41c80420b60d0004825d3a00026080d5ef003f3480dc08000bf08000fb08b705000e94af000058,
  0x815677002510802208098f50090cc80381ab334005a080298701bce882020802cb30b625c811608007e10800905002469001e9eac64002270eac8001405aa30001c619b18002608b775d00008c806614d4000030081f9d90000a08040080ab7300036080c6081462900045c80d20801ead04bbd080e608137b900130c8316080022308002e30390490032080e540016100001f08000a32b88b90050445ac8000a0808f7100213c809c0812c250004ec803c08305fb00012c804e08019c71b133880f6080169700b5bc8062acfb28000c080ca37002f60803008015f7002cc0802a08005290062bc80060805eb70059608094080153700a2d880140944500270084c3d90000b080a208005cf00d84c805a0828e11000088842c08013c3004360801208244990006f48046080002508000430629d10072862a340078d3fb9c001208b8189000048802457fc30001a06eda400220812491000138807208011470047ac8024080006d080026b1b7a95000e080ab7100a3f080c4,
  0x8031a901999080d2082745d0006bc827003e6b4028204f8c8009c0807d59001c708022026a3c00780800f95089ff48006088b5d90000f0800e0800cb5003b3c8082107af00054080183b14a2b88018083d8af000198802a0800049080008b03fd8d008a08017770021908024045ac8001e0827d390002f480020969c15000028800a087c49f00012c803202aad00028080277f00e2e08050080214f0008c0800a080041b00c1d4803c080002f5a3a5c803608008dd006348803608003fd00435c80b608002570441b081440812c530030388072080888500349c800a0833d000780800e1d58f800801e080d943000aa48020080768b00e36c8016393408000c0825e01000240803c080700f0065288012080332b01a3f48024026a6c006e14ab8000a60800a632e06a480ba08002770cc9c08206bc69bc009c04ae7c00880800a85aeebec80da67907801609ce4d8003c3d428000661b8d240006080098900a5a8808c,
  0x83140f00066c845e151e98006406873000601c4f10000608043e701457480ea3d1b50005a081ef1700066c807206aed800026d7d44002403271c0084083ba9d00043480fc63b00c01120800cb5004ea880062652fc0056080341b0034d0800a0801cc9000834800208148d5002e88800c0811bc90000e0806c0801693004d48802a635fe4003c58c024001c0803a4b0029ac8038080080f3a168481ce081943b000e3884da0805029005eac80fc0dcc64003a049e4800600802afb002da88066038b44000c08035ef05334c800201d8f00004080038f009ac88048a0ad48006c08065a101f440810a0800c5f006f9480823e17980042080a5c1003354807a01baf0007010000a303c27080561800007d5f9bc805208006836c4680800211a7b4000a20560800420800a1300990c80440a777c005e02982000420800cf11e077481100801183014d5cc1b6,
  0x8017cb0ecd60805c0b4b48003c1ddc70012c080266f000838800c0801c810fdc40802208005ad61fa4c8024059ebc001408173ff0003f4801008001bb080051b011cc5000e080013d08003cb034b51002e3d5e64000c08014e7000ad4801205d40801e808018c70538d8802408001a508cde08030080283d01e74081d8080008908000c105e9b102524c18ec02d20802113008bd881ea0801ea10008ac800e08018770107a8801c0806c35003ea0803809b21000280802543000a208006046314004a080157f02f140803408006070431e88002738b5c0064080405d00edcc801208031c70741a8800874ca2800280810a71000468801a0801fa50046c4801e4a15a8005e08001b100a02c8038080f2230015dc801c0804e9b017b14808c036d64003c04b8cc007e08049970166d880040800151080e20803c1ac74800b601c30c00c6821e30004808113330000e0802e50ed9400c60665b8006e028f5401b4,
  0x82c7290001f0803408031db056808801e12a134005408046a90029dc802c0f5864007006cccc005612b9c0000a091596700003c80500281a4003016febc00cc30c92c00164e1c08005009d6693000008806c099049b00001080241091480022054d5c007e0a92a8000c08002810753f0809008004fd070f508470080a1fb002f3080960814bb100017c80e809479bb00000c80b4080151100345c8042a4953800060a953c000e0803f590188c080541daf08002808713f5000048830804376800340800a7b0548d080180e47e0002401cdb800500fd0e8000c08005cb2747608084080be8d008038801c08000df080092f01296100140800827001c58803c08000b508006b901e041003c0800aab001948801c7d8c5000080800595004c0080400d8a80008008001910543808004054ac800500c1558002209269cb00000c844c08087170056bc805a08039b30189588034,
  0x8004c71d1dac803601e5d8002e0806f7d00047480080801c73096034807008074fb002a6c80bc0800b150b8c64801e08000ef6570c8803c080123700e2c0800408001e708002ab031579008008006492636f880a208017c9024d3c802e0800239038268800c08085a3000780803ed4d68c001e049558006a080026b050d248056419cd804d80802c17039018809e02dd9400421a1518000a08006fd0032c4810e08009eb00a098803e080a5f70007e48078724fac0048080065b018514800c462394004208020c50a2fd08052248a3c003e0800a6345a3108010022290005a080325d05f49c80681d6fa400e2393ca800f008000175d7a28808c08004550398f0802a023d04001008008f50bf544802a080521f035a488048080145908254880bc0801c45004c40807660fd140186080068337fa8881a6026674033c029e9c00880bfc4c002c08007d3040b5c8004080134300417c80e6c82b58012c,
  0xb167800380805e7501997880229ac254007a2859e0001217fcbc0076081219f0002d08054178ea801160922c403a231b2d80028081e6b9000ee8802408015490a1ca080140805689006ea8809a077d84005608bcbc100006883b208035650006e481340800c830166dc802e494e50001803c0c000060d0efc0006055a58000e0800581065f9c801e0800a39004e50801808001f3078c2081020c524c00160801b7f14a39080c60300840044a05b5c0016080029501a8b0804e66069c000e081365b0004a88006085430b000044800a0800c7701e648800c9ff9c0000c6c3e880026074b6c0034124d9400088de104009408011a520e70482b80809ac004401ab7c009c379444002222354803480da0b800260859d9d0002e4806c0802ce3074404800c080022d080023908b04d00ca083735500064880260803ec9000f8c803c,
  0x801ead020fc48008080170f07e3048006587210004008168f1001470805008109b70002b081fc080279500070882ee0807d1d005a3c802a03f1f8001a080366b025694800629aaa8003a08005b31caf04805c080043f06ce3c8400087bcc7000024803803469c00280800065034ee48068080008343a3d480820801d75003df880066a62cc0018085c4a700006c805438fe2c00141c990c00600804e1d001294805e08003d73fb460801a10bc14022207e358004e080394101fea4808e2a8e5000780800a57003f008018254f70004808000535de1c0804401f3e800480473d80094483c00007e080180717934c8068035a8c023e08002ef00f4f882060800337077f74821c0818307001fcc801823ac1400280801639003eac80381ca96c001c080004306afd4800c08004cd0103ec803ca19b2c001e08021c7025080801808000354d90d08006080116902ae04807808008050053ac8066,
  0x8017f50a4ae480f808016af02deec801608002c564a04080664bde0c009c08095b100ef4c802c080adff000db4805a084347b000170804c0800c310360d880900800a310036488068080236b000b78806408377870002a08056080aaab00384483a817b04c023a18b2d001682d46a000045f785800a4080328d00329080a0080e9510038d0802405b0080024080001124ea0080201fdb40000a0802c3500231c800210ca0800c638c984004cacd484002c081320500034c807608353350003c08026588e0c00048ccfac003208006bb13c328813c02349000a408073e7001808811808003c74dbab88140081041b000818801c0801ad5130560806c080041b0a3398801810b5b800de0801b55000894839e08001c9015d6080960cd6f4000a0815a510001e080681468d001963e090400080800761002c5c801e2e1488000c08067e50085c080040401e8008a0ac0a4000c,
  0x276ca0000620bad400302af32c00060800d03001358802e0cc36c001201bc180002081fae30007e4801c01e60c00d4080028d00c10c800c08003cb003a7c801c4a11a400800298e4000604575801cc08101270007b086e008005775422908022080fd2b0001bc80e00800b1b002a64804608018d9095dc0802a8851ec000608025810fdf20803202a8b4002208018fd001fc88036099babb000024802c08a136900005c802e080001f074d78806608007cf04f704805008000ef080014b0184ad00342a31d400320800355035d20804c0855d800140801e8900076080366289c4005824e7e4002a080015b080019101f111006608017cb02e5848038022b8c00fc0a85ec006a3434b802a808014b7007588804827c158016c08001eb0e59b081be1d8d8c00e427e06c00ac08014b102457c800e08000fb032cd8807e8e150c00400802a6b02c07c8006082b2490000f0802a,
  0x80777100367c802858ce84001e08000c50ce4c0803c4483c800cc0801169005e5080066bd3b400140bc77b70000048036080683f0005b0807c0899aeb000048803236664c000cd269a4005a0a1ba4300000880ba16f1fc001e08002770311c881360806f3d000fb481a608c20002a408008830119e8803c08000c701c8c0807e08000d30112a4804402318c0010035424003840e38c0042020fa8003c0802333020ad0802a02c2e4010c087e0e30000b48048080003d126564800808030a3001414801e0800089080047f0318f9000a0800fa30039e4800208024050082108048146ec0005a02ba44004004112400ce2a5bf00006080023b02240c803408000b511cf3482467663b002841959f800be080008908001df0d8c9d00de0831a770002d081f8080e8310018c08012080029300aa0480a20801e49005bf880500a935b70000088024095fb0006c0800f6b004bb8801004b4f8008c,
  0x8bea801be0803d0d05d514800408014e30e47bc803e04c2980154bf42d0051c0d4bc8001408080db005e908006080024001e0802975004138807c094a91900003080ce08003a102f5dc801e0bb4f800120807a1501194480160806073016068803c080aa3500027080960d18740074048ddc003a084be75000228802408015bb154c2080180801069082b308042080630d00291c800e080a9eb000530802a041a64009a08005bf141d68800e02711c0024080443f001a5c800abf05b0000808005e708006ad003741000608047ed0004e4802a0800551004f60807608009350130bc81920800dbd043e9080080673c000b40df1a8004208001a30ed254801c080ab05003234804812984c002408004a388c5848020080062f003bd480a0080008308000ef539b2d004e0801a6904099880bc08365c30002b08610084ff850000f081680800595a6a040800c1101a8009c08021b502d090800660a16400502d5fe4003c,
  0x80035b03b16c85720f6d3001d208009058695bc805002933c0042117998003c05a7d0002202c784003808229eb0001cc801e08000350800043075941001e08017f5000974804821ead400520816f1b000210808a0800d2b013d4c80380809aff00055c8004081f49900008480300800ceb14d354802aa3581000a231935c00420d2348009608020b100cabc80661572300056ad60140018080027700c86c807608008dbc60b88812e0922b4022605b0200638081bcef0005308028264a20000622430400080801bd717ab54800a08007512c7570801a0801ebb00316c8064080050950bac4803643d5f8006808021c700797880120823ced000604803c048ae4001e0e0560002818d3500014024c980012089814f00001c8066080b4bf0056188046080074f0033548008ba718c001e088825f0000e0800a09475cf00000c803e90443000120bf773b000004800a,
  0x81e2c90007d4805a503eb0000608004eb2448fc806c08129070000fc80180802f51005c4c80260800b2d4b5d70801608001070efacc808c0866a4015c01f7fc008a080243d00fca080460852f8100015c807a03f1600058029730004811d1e0002a080ee0900368480060800b9b1e7e008048080b82b0022b080306cc1500072945d740026080215f01ebe0803a204114009008002a12c8194805c0767e40024a46dac04c2087638000c059fb000520cb16c0012080050b007a58800e805324007c06cb94004a064040010e080259d00ab4c80100e43840002080637101c7008004083e37100004880320802b330085f48028082790b00006c8030258e9400123195c0000e07db640022080015b018120806608001ebdbcb9480ea0801387004140809c0800137054b2880c017b188000808955ff00002880363de7c4009a08045770156188042,
  0x12cd1c007c9ca494000e0801709002560807801aff0000622cfdc001e0805507005d0880182b4578002e0800d81328eb480961b5430000e08037c90026cc806c0801cf9120d5482320970f800120800da30024cc873a045b00003408002334917d880420800bb707cd7c802a08044450021c0800c08004c70066488066080061701dcc4801ed0a5e0001a122f8c00581ac40c000c080022d1ab8b480080c7174002e0800251963798806e4b55e400720802cef002db8801e0800397007534801e049d0000180806b3900af70800a0be9d400203abc1c003c08004fd08005930048ed003a08259e700009080600809da9002550820c08036590015c883ea0419cc030007ca84003a4ac8b000023069f4004e0800aa900a87080a008001bb043170800834d080000445b23800085fae380028080035b0095888048080022d040938800c08b92a90000308096,
  0x801a6b054690810a01d89c00661233b0008403f2a800d81bada800421c5ecc000608011a54139a8801c0806a750023d080e6080227f00082482aa080118103d59083d4bc0ea8000c08dec9b000010802808000a737c6e0800c08286b70005e8802608026c90017b4802e08001bb1f3e60801e08028070d2204804208318890001208044080121d01005880060826305000124813c0806f0d0002dc80420801d89007710808c0810b25000668801c081337900180080060823f8d0004a48086080134303cf88800c0bd0100016c9a40400380800ce55d84ac8048081a0e100071c80520802a6d005100829608001af00868c83ee0a02a800123dd0dc006008002b3016dc4801a080079f0053208124190428000c41928000260800ed500ae44801c080112d0050dc8032041f78003c8af7a0001c08017cb10d658802a08c3ac00c6080420700a878800c0804d410011d0800c09b180d000018806244dd4c0090,
  0x8006df1c4418806218e09c00240800c4105c8fc8096080a693001570809c08001a504f768803a21decc005408025d900075c8164083604d00004c816e2cd0e800aebff2e4004c0800be9001884800608000ad503a488002061204006406f384000655ec000020080093506af40801e2b3aa400640801bd716254c802a0800af1003798800c08006490049b0808c0800c31002758801c080240b00b1008092080094d00518c800a467b08003608016b50256ec80aa01a81801680802ce300f32880c002dce8003a08003350800425009d2d002608010f32068b8804e080fc3700101c80220370f80012080035f02259c809003141c00f6080092500250881c21c587c00de080010f04ffc8835408322e1000900802c08388390000e8803c154010000c080002f32cdc8c01c0800133034aa0800c087618002ca6f2100064080a65100022880629423dc000a0861c21000030807e082a16f0000848072,
  0x19292800460801ca50084fc800c08002dd066ec480360803127000888803e08036af0432ec83645808fc007a0238700040080edd7002430800601df4c00081642dc004625a2c8001805f3b800da10895c010803e744010c0800ad901380c806e0800a6f2e2740810007f5c0004a020ee400520b02f8001808002810061c8809c08002cf195ea080aa080247900081480a8339c5c00a80800af1006a0480d20f4538007024d0f800ce0cdd9c00a6100004f08000ef035c410024086bd0700007880080643a8005e08083210001ec803202909801603580c8013e1737240174080010d08001cf01ad5500240800139167844800e4412c0002408099bf0006b88048714fc8000a01dafc00200b9ee4006004cd7400d00800c73001614804208005b30f4d708092080586f00206c803a0800071080024b059f2900380800f6702579880360a579c039a,
  0x800a7b02980880321bd9e40082080004705f100801e0801d7d08687480020801b550568c081b60803d21016c0c823208930b9000030822a0800259018ff4802e0818d9d0000c08030621ae0002688f2340028076ee4004a2049b0005e08001c10857f4801e080023302d9a8801e4fc434003631ec300066569c7c000e24c838001e05f43400465c54a001e2803f54013608005ad1aa810800c0815b8008415b25000cc08070570002b8803c3b8e00002c034928001c08001f701b99080541828c80018080694f0016388024047af000bc85d12800123e5814003a13404000b008081890036e08012831e84008a6391d800ae080163d00478c820e02b110015228dc0c01d25320980008045778004605f2d4003e01b61000060800db70021348016080364f024e58808c087638500008080b4,
  0x80044501cce8803a08022670290dc802612cb1800e408002f91b2b7083600b54b00136080214f00246c80200bedbc0018463e7400460738a80014080d50d0002c0800408ed13700001880921a6ca40054142b9400101b5c6400981476d40082024e2800180816af90012d88018080017500e9888078080042d007c9880cc08019cf000930829c0e2f1800040274b0001a6d009c00702c8c5c00e40801c130e6c1c8432080157d00bf70804e0808d0b003b348042080076d0335708050c14330000402ed28003208200c300022480160801b7f000fd8801a06f4640040521ae4004a0c95500022081c8df000114802a04af2800324736bc005401bd7c00180800de5012364802a031a0800460800f31002bec80260803a87041810820408871802ac08086750002b08010164250001811b560001201d31c002a,
  0x8028c10005d0800c1b3228000604554c004a0803e110090088094080025914e17080620800641005d34814209e66410000188050916f78004699b5bc007402224c01f00801eef007a4c804e0800ed53ceb9881fa01ad2c01424bbd60000e021dfc005a082cc030004f0813c080008321fe58806c0e8ec00078080011501d6d0804a08002f9038e1c8034062acc00121145d0001a1504f4002a080c893001568806610f91c0078085186900007c80460801357011ca082600805d6d02a260801c19c48802ea2e235c001c0ff1bc004e080a4d5001a40804a080ddab0003448006080025904d8a080905800002c57656c082080e28700015c8032087de1b00005880c4080003b04a5b0801203093c000e2514b0006008014e3007070807c7111f800bc0800d8b0029e084428426dc000e08002e3029500805e0805c05008b14802408000c701812c801a019f780018,
  0x311fa8004e038b6c003a851aa800c203c13c0070087fec1000174803208003550087208040081a7f5000c60819a080011908005bf021bcd037608017e123748080323ab20c008a09ae08003c080018d00afd0808e081edf90001ec80240800d21011364800208002dd217fa8804208017770ce5ac80a0080021d08006df0078fd006e1107e80070349d88005a1f674c00d202a7b000e60800757043594803a0800a1f060e10801a08150b900010c80ba06ab08013608002771b55bc800c08000df01e1ec8024080406d012e7c800e08001b700cb80809408001af08002cf01d449000ea83494006401e0fc00069482e8002c13e790025c08000611a860881a6080207708c2e480e8412eb40170083260b00085c800c08008a500d2c4800601adb8005409bdd0007608152bf000564803208054710141408040081e4db000fc0801e88911c00241a8ac4003e082b105000340807002b6e000a8,
  0x8024df0022e08038056630001208000c513dc14800c05f2e4002808003fb4534a480aa0800e9b05447080f408027e3000ee881b868cb880058034f38038492dc00010285041c003c080014b080042703672d00fc080028701149c801296f7f8002c9ca1f00040080032b0185d080022a038c003c0800c4100260c80125b5e9000708126d0009e8641e4005e5c25a80038080021d0e9848804624c7ec0020080998500094c805a0800a6f02a4b880a2080785300437c80060922180024234ad00030080417702681080780841c650001c080dc4a875800140800b65193ba0828808ae0f7000050819c4ba87800320a4c140034524934007208000b3170bf88014080c77f0004c08040080345504c140800609c399f00000c80a2081b6d30004b0804808007573a79a08030080422f028c80800c080026b0160c8800603104401222465c800280800083080009d0887290068,
  0x316ae0006a0800fbb01352480c6279d80013a08031ed00c4e480063e59000024054418000a0803e0f059c3480140a3b8c00240800c2503cdfc805456184400302fce64001639ff0000360807a2d0007ec8024080abdd008f7c806031c98c01f8080022d491ba4833c08032090024fc803208003f51d0bc0800a0800cb50020f48008a49584001c080247d0006b4803e491e480018060578001c080223900a980848601f5540090024654000808383450000c4806008007d34ae9dc801e080092b003d7880600800943002608802875388800620d6684005819e90c00021a32c00012100001f16e0a48012401eb80006080044900eaac809002f894007808016a9004b948006035c30000615836c0058060eac000e0a691e500000880340801d99001470802408002d7011c88800e080161b05ca4c805a0800dff00191881120fb4cc00ba,
  0x8004d500370080520ae834036e080c4f7000c8084bc081db57000218806c080052f76cc3080480800e2f0041e0800c9c3988006a01feb4001e0841a6100016880020800b232546a480c608000f1a740b8803608006b90039348022ba208800062465dc00067a9d60006c44bff800180801a7b000c18806c0818f6b000b408020456700005808000ad080024b078ff100180826261000360805a0c43bc003208afb530000688454051d2000a2096c2c100000c8108080157d04227c82700762e40012080b573000528806e080038f0d82fc800a0800115080014b0c20890014080033506a090804e3c7d24001e080170f0619d8800c080023903b6008082693cb40072080d4dd0002b880420818b35000564801e056bf800200803be1013528800608008bd1ee0b480cc17142400422e631000ba0800be155318c801e089d14b000040805a08f4cdf00005c801c37347c004e0cbfe8012e09d0ac02be,
  0x1ca68c004604a4f0004e08030a3000a2c8012080068500da70800809a16000a20215fc00340800bb902391c801e0e9b08005008003a90ee658804c100078d018900800c0800ec302fe688014080374f01d740800a080080505c1fc808a5602f8009c0804e170130e080ce03a17402b0080148d3442bc8018080008b08000a703f2f500060242b802520800a93001c148302147c800148080174101d3d08008bf6f600004a85568002a05a1ec001ab490100018426f20007e070b34001671b8480050080058fae8c4880100bef08000e631ccc00460804e0b002f70801e08001df0287048042316dd000062bc3bc0026a887f800e41b431000040800d8d32da3880540805e310003008020019b4000ac08151c30003188026063b3c00040833aa30000cc801808013671449e4805a08003a10bbbf080140803b030154a8806a080029503bfac801a,
  0x80044f1704c0804208001070800373018985004e080040905c0a080d4080025f482f3880a2080076d0025fc800a0801ad70185a080a81dca900044086229700015880240838b8d000200802e0800191080035902b495003c7c8e7c00500966040040657bac002c0695a4002a082451b0000a080a805d73000b406108805ce080038f0800511009775003c0811b37003c84801a0801e7114d52080580dc710015808009251e770080c4080409100b6b880200800737009448801c08007d3017100803608058d300342c8044080aa590002e4800405091c005601c318003a080b215000534801a08006a3002390801e080d6430006ec803c02131c00720801e07001268802408008ad1579f08028080076d89448080545ecff800062c2bcc001208004c100646880020509e400a6080127300106880a40804c55000590873e080038f00590c80de08000e5080010f2a99c90022080215b0364bc804e080a9130001f880140803a0302c350800a08001c904c8cc8020,
  0xb45fd4003a08083b9015630801e08007cf006234804403f67c003c0803a630432bc800a395dc0002a084086100030c81d60873bbb000140853408045f502bac880460801fd300168c801e67113000b4cfa1b800480800059080056507f9990038753fc8002a02f614003a08024f70628e080440804783003de8802808005270058f8800c080013700ba90806c081672f000378808c080010703398080188c6e3000be08020ff000b648014020aa4004608000430997e08012084db7300021c80da08001c9523a18808408005ad008d408052080035b07bbdc802a7a548800300800773005268807e9a53540096080038f005ac08050029a20031005670002f611795c00180803659003b2c80060805a670094e88004080a43b00b430805a242e5c00ea05bb78000208025bd005b54801208173570001a08040080c98f00036080b0255a400054082247b0008a880580fccd800300643680024,
  0x802b310457b480460800e950033f080060800c73001af480f805ee04009c08011d100e46480180803c65000fac802208002390113b880f6094594300002480480806a6700e754810e08005db02085080440807ce50003f8801668db340008081275b00034c8088080004f06cb6480920802831011af880120c0c2c00100800bcb0077f480060424c8001408009c70df8e08030b0984002160837c7500018481ae080110b44fc58800c080be79004860805a01f53c0024085bc5b00003c8152080018509878080c40803ae506e5f8815c4b0e40009e080061f017b24807203cb20008a080672700b03c8100cf7e9c01a048b4f4002e080102b0046508086893fbc000608113b70015b8805e08044a104733480080676b400120d5598001c1db350002a01c674003c08144ad000294806e08001df022e9880f00252380112085d0f10000cc80060800ceb004f388032490dcc002219bab00026,
  0x803d3f001a7c80020800a93720a008028080058f159bd0801a0876b31000134802a08516dd00011880120511b4000a08008331384b08014407048007e082898100038c8012082b8800302e2ae800361e3c94001008000a706273c80620803a3100171880c4db8b500086080aee900072480166bb54805be080138102e4dc802a0821e6f00022880320b73f0f00000480940802f050013ec804e080017f2bddc08056124b4c00120801ca500aab0801208003b300a3ac804e1147f00016080073713d364802c803444001e080009d08001af05c1b10028080003b080006d0a43a1005408161470000a8809808039bf002e18802ac55ab4003c08005dbb76afc801e0802c87069740800608224e9000a7c80480326cc000408626630001bc800e082e96d000100809c17e978006c08004930c2710801c9407280002080059501447c803c753b8c002e08005d1002fa0836857b6b0009a04d214008c08004c10444c480b4,
  0x800c0700ccb08094099fecb000018814c083d71d00005081187ab3e0011c081c5e9000088800a9612540060320514004a0800bdd9713c080100ac6200008080003508000ad064df100465f583c000e609dd800700800f1714797880380600b800525878bc00620d1a10004e08005ab00529c874e0804e19006468800e08072a3007bec800a082330b000408802a085224001801c194000e0802a2f00159880120882e9b00006480460a3818002c0da62000280805eb7000c90801432da8800285329680026080032900b2c4807608007c301b4e080a4087c3800300801609006668801062de88003e030e44001e0800d790ee2a080044746d80032080149f011654802202d99000543414780672071c0401f20800065a7b200802a18c4d4002057101c00a608000ef2b8ae0802008070c3006fa080b4080595d0017d880300800e3b004448800a,
  0x80023b01ba50800e08066950012ec80120800463032e10808a080753d00065c802a0b9938003612adfc003c0f5b3c0102080193302e4208012100003b2e4e9c800c0800de7013c3c801609c160b00001880060800cc700918c80cc080083301641c805a3bad20001e0803bf5069c24800e0e55f80004080011b0393c0801a082c15300005c805408006f108007790023ed00700259d401341cb854002e080028d064d4080ba04f94401ca032738017e0805cd100ce4c80ce9aaf60016c080183700169880cc080015d084a50802c0800647133298801009c689b00001880aa0cfbec005e08077ef01657880b06bae4800a23211e4008a0816bcd00119080280557a0001a082dde50000f4804c0ab1bc000c050f9400c8080474b00770c804c082dc550000e4806e080056501e4a88082080acd9001ddc80747c3e8c038208000df080013d1ea9f9004e0819de1001554800c0c29dc003cbf25cc0026,
  0x809d310001c08006196f1c0004085058d00015c80420395b800140805e8b001780800608005cb010bec800a080007f08000c504f3e1001408c48a30000888030080018d8087688024082cb330003d0807ea1cdec02e20802ee7000fb081d80800aab00402080ec0802ddf000758803408002d700936080a8080becf0011d082d22421bc00fc0800305023e54805809e4b4000802597c004620ce98003c0800593231450804851fd200062081280b00175c801e089af390000a0807609fda400b4081118300071480aa0801ab90014f8800408004a30ea93080440800a3d002f08801e080db25001cac8028081561f00189c801ec3c4e0009e2f24e4003641cb780076080015b04d79c80326bb3b80048131b5801660211ec012608000df7467008074080094300507880ee02d27c00de0809feb001680800208002bd01729480640803ee100c41480f608180af0007388278092c899000028816607e09c010e,
  0x25f300028080022315a2c0802608001eb08001fd02e1750040b019fc0026022858007c0800b5160bf70803c04df28006c7dd72000780801231274d70801a08014b700af24811e0800971017b8080080c605000289d3da00138271dd0014a080025138927481f808000df080010f019dc500ea080098f0047e880380800371014368803c43fb50009c5b5ef8004602adbc001e08002ef080030100fbd1000e0800425080055700833d00060807a2d000358802408158c3000500800c0787e8002e0801ecb0c4df48078080080500231c815e0803d21002ae0801008009a30ef9408302080de6d000ac4801e0802581006380801e0cd0a77000004804e0bce7801f0422aa800901d92380014821a80002a08379870000448220058344002a01e8e8002602827400167de1a000620f767c0046020370001a3573640100053e44002a01b22800660801d7d0022bc809e,
  0xa804180004080103f001980803e0800d0f00175c801e7edee8002a08000e30283e480100800fd90b3f7c810aa2dcc0026804dfd0016a251f4401d208005950078d88108083f04100046881228c37c400e808025d900ccfc80121412d0003c0800c9d08d0d8802a08010bb3f88d4802c126944001808ace2b0000ac802a47d6380036080022d010604800a0801fff092418816a02d51400dc0801d710fb52c80500b58c400ae6800002826f70c19008532d500006081680e1270001a080576d009c7c80488ff20c00b4082b001000afc81560da9c800581e970800420804fa901482c80d208007551a26e080ba02ee6c011408044db01d2a4802006470c001c080003b1cbe3480020ab51df000008800a82d34c003c080006b0800137020f7d001a18524801500802615000f888216594fbc006604dad00076080e3ff00045c81ee51de2801740802f6f00854080d8,
  0x8002953fd2c880045d6b10002009dccdd00001080b8237f6000365fb944000808006410024048040082c70b0000e480c80802e3f001d848198089bb4001208000714051008040080011b5daf808006080130d3fe4cc800e0d28680004080136d0106b080500801021001f7080166e2cec002a0800355010350802608014cb000bcc807c288b1c0108080013910e24c8066088b2c10000f0803008002bd5b6bf08002083311b000604803c5bf39c0016080037100cb88803208004cd014df480285089ec009608015970011b880c00240a80536180000b3d7af4801e04ee000010080139f069de0800603adf40018bdf7ec003801ca0c00400805e4500101480380805fa1014bf480520800d2d0064e0801a01bed4007e331f10002e2cc07c018602d43800bc22d270000608030e50017b480a80c2c4db0000048082081b5d7000150809e080ba2b0009c480280800f0700cef4800e,
  0x4328400c232e6300046080078b55743c80545e3c8c00ce91ad800022082b909000354800208018d9004e08804c080b2b70005a08014037bb800c0080045d0609e8810011044803382eb3b8000c08000a7080025710e131001c1100e800140803c3500059080160801d53053874801e05fc88000e09f9ec000c08011a502fd14801e0803c5b055c58800a080006b02cfc480f0080017f00bff480200802f0502503c81ec080a355000814819630ed0001fe15b364000c080059909be5c80203c9d2400220800f67001038801423fbc0007e080375d00baac804c08011810067d48014020a94003c2504cc010208045ad006a28817808050fb00379880b0068a38003a0cd58400aa08493f100011080180800d5501f4c0804e08006fd00adfc8022080048b0092a0804e03c894007408085ff00095c80166335d0004803b76006a4080011b1690a8804e13b8840012,
  0x19f5d8019a0800053080010194164500a208007cd02d7308004080055706f5e880360399b4001402aa4c00fa080098f0123c0801a05146c05a60828f6100014080120d38a400480800989010234800c0800ef90260cc8046a2fee8002a080023900cffc8030032e2c003c6e70cc00060800f170a7b50803629831400060801a7d0074e880661c33ec00180800257005fac806e5115a000820800d2b0460ec806808003ad045734802aa776c8001c0803a87003300809008002dd09ab60803e26d634004c0800b1b04059c80dea87fb0012c082bd050001c8807408391c30001f0811e080708d009054819401ec7c0004080eb01000444808010c28c000c08000df0e605c808e08042cb001050807211999400320801da50014088016491cf400c20800757ce4bd8800a0804ccd025cbc80ea0624900348080016f0aaac080200802f4d095d80800c01d48800c6080006b025f948004,
  0xb4134c00945e593c017c08024d900166480707a1da4002a01d2f80014ba886000300391c00054086197b000058800a0a2c39f00000c80620801bc50da8c080280800d8514e3b0801abc999c0010080336b003b1c80ea,
]

theorem S0 : RSFrame.seg 52065014000000 52065014997074 0x410400000110500114000114100000414410055450104115050011510015410004145441505445010414510000411404411110414500050410410500555400050140511415014510510115541554114541555410015455515515451414554455555555555055554555555555514515554555454555514511555555555555555555555555551555555555555555555555555555555555555555555555555555555511555555554555555555455555555555555555555555555555555555555555555555555515555555555555555555551514555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555554551555555555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065013991808 0x0 D0 7560 = true := by decide +kernel

theorem F : RSFrame.finOK 52065014000000 52065015000000 52065014997074 0x410400000110500114000114100000414410055450104115050011510015410004145441505445010414510000411404411110414500050410410500555400050140511415014510510115541554114541555410015455515515451414554455555555555055554555555555514515554555454555514511555555555555555555555555551555555555555555555555555555555555555555555555555555555511555555554555555555455555555555555555555555555555555555555555555555555515555555555555555555551514555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555554551555555555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065014 * 1000000 ≤ n → n < 52065015 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065014000000 52065013991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065014 <= b) (hhi : b < 52065015) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065014 52065015 RSData.cov b hb hlo hhi
