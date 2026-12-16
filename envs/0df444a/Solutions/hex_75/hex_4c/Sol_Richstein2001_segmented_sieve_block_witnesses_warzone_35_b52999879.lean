-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999879
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:21.394122+00:00
-- url     : https://prove2.me/submissions/d7ed1fde-5a8f-4970-9a0b-c9aa1642ed4d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999879. Every even n in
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
  0x1386e400cc0a2f9c003c0cb49c006c08000c106255c807a0800f5b0021f8801280500c0034080545300069c801e08009ef0248408044081e3350003e8803c080507700c940805e01f434003c0862c4d000054801e0800043125850821008039ef009690801208031ed0072248012082a3b500013880541faac0001208003b94e2a3c801208002a13b7078803e55b284001c08071db012fe48038037864007e087fe970000c88028267e880072080121d00537c82040800a7b008124811a08083a70008b8821c080900d0003f080381a7640001e0a8e3c00360800059926a9880060800a2100dd6c80a635d6c0009208036110014b480229f1908001a08030790026d48084083e65300031c802aa0554800060800a1379606c80780b5d24002839f2c40062080049302d8188052080341301d754802008df9400520f01500008080c179008da08016080188f00d1dc80ae093a7a70000189610,
  0x8097a500d23481e6088218300011880e4080224b003040805e0800607005994802a08046a90129f08006080360700099c80180801511001a4c80600801ea10d4f94808c047f2c0052081436900013880740585d0013ca5b958000e02758c001808037df00250c8058a9e2dc000e080c3d1000680804c08004930034f8804e0805047003594817401f5cc000c1ad77400c83bc16401ba3ebb1802b23e082c007e178e780026cc2ce40018083fe2900055480120808bfd0007a8801e0ddfa40064081d5eb000654812c08017230059c48002075458000c087dac50000b080120802f81000bec801c04fac4006c08007cd03e2a480140800e9b00515c8064080073700b214803808008ef012cf4801e0809b170002008058080302300057080b60256f400120800115015c40808a080018d02b8a482160800139010d8083f018b0200096082de4004808012310073fc80040803f6700c324803c,
  0x84906300021c813a02dce001bc080075701ad2882ac081d297001a50815a080102b0025a4813a06c788006a08003718909c4801408024dd00ab5c80c4080560f004dac800601b288003608009a3019644801ea705b0003610767c001e080045d165d388002080044905062c800c080150b0049f480340800bf504c59c800676dce8006e13ae34005208005db00d06880f208018a7004acc80ba540ce0008e48e544001e08114d30022c88044080d70b00028081440475a800180812cf7000cb883c008009850339e88052d0f6ec01e008032590012fc803c08030df00c8dc8002081d8910004788046031adc0062297cc800300800481010b68804608167ad0006b480242b3a4c0032080077900c6808108080041905ae90804c0c5e0801ac080a2f7002180805a8313bc001007536c003e080188f064af0801625d454003270fbe0003c30909800880517080362,
  0x69d140032155b4800dc095465d000030800e5076f4036a080155f0015c08056080062b1086f48042080025f009730801208025f700c304800a080017500aa88805a080018d40b354801a08002571c5a9080283a1b200014080ff2b005f0880100825abf000648805008071fb0005d8805e17e16402ac08010bb45f23483c0086fbcf0000848026080571f001b588048082200300068880160800a2100606c804254fa3800200b36f800245735b0002a0cc95c000a0930a8002c08059e3005530804e082619d000a24801c090edf100003c804a0808bd90002d880d20801d87001ebc80823f86400014087ca9500005880960800ce30a7834806a10ee8802fa080491900057c808c02854c007612c5a00036082c5a300009c802c06b14400060a136d3000010801c080016fb44db8801a027fa4000c0915dc00ae08e810001210a5ac00062d23c000042c72880012,
  0x80011b01911c8086082142d00016082c208254350000cc802c080036d06e87c80280804393016ee4801a85e2000022487fa4002008005f300404c801c0817f9f0000cc80140891da100003480360801d89008e708030080051b0e303080fc08010a30015c8803c49d8a0002e0800c771d86a480060801f01110a4880ba08000a708000d31222bd0012610020005a37188c002004abb400286b94b400020800409033218804c080025f31aa008068080307100fcb08024080163901392880be8628e401e0080358d0084b482720ec9f800d60800851002b2c803c23001c000c20d30c00720800241080026b054f19002c080912700151080c40fe238037e3214d4000e0800edb001570803c025678002a082545f0000ec800a3d6fb000aa080a6df0008b4806c1c8e5c00120800175011a8080124f445c002e5bd7000008871bb0000c09d3d79000008802e036f9c0008ad0abc0010,
  0x6d9ac80118162b880002080560b00aba4800a10266000842d41e8001a080279500149c80c01000017080004f2aabd5006cc7bc7400881a60f40306080052918a6b08072af580400240800dfd1625f480320fd0a000060802d49013b4c8076080283f00082880140ab4400084205f28000a080037302c334800e0429e80004080394d0063008008174df000a2a8adfc003a080011b1f1508802c10a1e0003a08040430090e4841a080363700b3e880f60a97b5f00000c82cc08017bf00119c812a080a33100a920808a1000047080007109b0dd00861fab40001808039af00e5d0804c2baf8800380802a65004d08803001cc58004c08000fb11f2508038084ad910000a08030080b61b000a408016080164507029c803e133a3800240939b000180803d6f0015a08070080830b0009c0809e0265cc000a0800d871020908060942e7002be0fb0f401f408039910083548130,
  0x4b2c400865c51c800c408127df000db082ee5ae994001a0cc1a0002a01ebe4001e08003a10dc09080d017d9f000441d17d800f408018ad00270080a208001150187bc80c60800f1719db508078080003b06204080380837b0002a2826340018beb1b400181911ec001e393160001808f7d000be083b60300027c8026080017b00bf68819c0929275000030803001b21000e40800a1f00e4a880cc080025916bff0800208005cf00c7cc80126127d800102a5fe801740800745115bc08158124b10007e697e7c0078080061700373c801208002bd00ad00843e080dea1002b5480ba08004fd0126b0801e080024167d914801c10314c0006080055700a290805a080bb4f0001448018081a97b0001bc8078080183701233c803619ee1000a208001cd02dd1480da020608002427b1d000700801c99006f9080360344340108080033d1b82a480e6,
  0x805c4b01845080322de29c000c080033d04cd3c80100800b65001734803002bc4400203bb3ac003c5d706400a8c3d60c006a080a5fb0001f88060115b48011c0d330004de8454cc002603baf800240fba700076061f8c00300802263012ffc801e0cf378009e080413300aedc80c408f210b00002480064107a8001208001a502322c800e15ea980042080477d0043048004081ca3b001d64804405c7c4002a8418100060063df0001808096d300e14080ca080601102a9e4804e080013d08004690396f100d80809c9d00c1e08104080540d00477881080800ab501845881d80802da900b8f880ba1b8a3c001ea011a800aec08c340222080138100250880980807807000628800a3d0bfc00020849d6b000380805408039b305f638816c7e2a00009e0800a7f28d174802a0804549000b508006080013702170c8006080103904664880040800281136e908006,
  0x85a13d000090803801e32000160804d4101f1c480b601ded8000a080055d058f44804208000b30800617031831003e082aa40078080004905462c804c089810d000024805ac2ea880060080274d00c16880380847880040bdd7280014080023b0138208040080fb0f0007208002080007118a81c801608001f3a9e3f08014733bc800ca11082c00f608138eb0001688014080358d0258a08040195de00162083f86900027c80780881f5900006c80842804c403f00800a8500237c801e0aaa180002080151101859c8018808b5c0012082b1bd0000d080e4249898003c0800679130330801208a16e100005c801608007c3149a608008c1da50002208002dd005a6c80200c500c00ee080405d02aff0801a080187d05b55c80a01a93f400a4545d74004641f08801e089470800620800425031d44800c21f26c00300801aa7072fec801813016c0024083e640052,
  0xc3528000c0800ddb119250801e01bffc00780821c310007ec801a0800c11006250801608005090b54648048b26df4001a08001d304e140803c0800d3d0a0268806653c12c00160800265a112d08002080025709f854801c146244005c086c82d00013c80dca9140c0050080316100202480e48dfcbc000608146290002b080b4080694900ac8881920814c23000154854608001af03ae5880760952fbf000024806e0808047001790803408007dbc905b8800208218ed0001dc8046925368000608027ef017934800c0800529004e0c80f01093d4000e080191b0389388046c4317c002623aca0003a68f0c400ae08001d3068bb081460803e5700fc1c801c08009e30c7f8c800e08007790d3730801e2d8f7400a808264e500044c8028081ce890001a4801231abb000965ffafc02ea03bb900312080a24d00134c80340800a9f0160d4801a37907000ba3605d4006c0801ec70499dc80ca,
  0x85354b00017080100806a2b014c70801e08000fb0734ac80da117580004612e8d4000614134800320800511002eb48052080085900cc60800e2dffc40030082ce15000194800a08000e908001510a08910042bb49ac00920800b898d2128822e0fb6ec001008085eb00153c8674080055d60e6a4800493684c003226eee8001c242a60003c1bbec8004208001cf00b76c807e046188008c0804c1b002ed0800a08000bf08001df016fed004e086373300012080300836f55000780803018d3e0001e04e0e4001a15d75000180802c23007180800c01ffb8004e1919bc000a08116fb000498803603ab54002440362c002a08929d10000f0802a0540cc0030080327b013164800e0321a000be314d840062080315d006160801208007cf007184802a08002bd080050900c0c9010c0800029136050845602e11c030e0800191011e588052093703300000c805a0947d4f0000308024,
  0x80033d004720802e021174000c08006790029ac806238cd68002a8336ec0028080085f02bc5c8038035a040054080274d00fcd48012035278001e7079fc0084373d8401480b5d4c02240ccf8c000a1f1658023c08002bd0118a0815440cf6800365e8d74001224c948003208011a500317c808a080026b00b81080640243d800c680562c0014080061f034fb4804c081fe3d00036c804408081530016f4804e08001a525a648802a0800b5721abd4806c2a4edc000c1e3824001608085b7000e5880620805639007a84806c08000470ee19c80040805b67000cb48012080009d0183c0805008105190022a0801c08000c5021e58849408009f530a64080c008009ad022cc081d4080867d002128809c944560000408135a9000768801408033fd0206b080a80248600004080099b07fbd8801208022e511f6dc800208050b7001330801008023e3023af0801204254c006e,
  0x80133700aa3c812608024cb050d10811e08006c53ce2a4806859413c002e080055d03a188803e080059902c17c800c5e06ac001e263ff8003608004eb00eb6c819e0a2c0b10000108028080023303edc0801e020fac004e06718800140d6240000a136cbc00260934a0001008196f7000e408104081b38900012880760801bf7063b7c808419866c003208086f50133a0859201d4fc00848dfda400ba661440002008002dd00500080040800647017e98806c080b54b0004e08006c202ec007e0801e130759d8803208008bf0090d480a8084830d000074802a08351e90001108024038c9800480801343000e7880b20801693002454800e01d668001e0807e6100028c8022080187f021d08802c071d200010080003b061740804a0808c0b0086d4806caf675c000c0800e2f037e7c802803f7bc00d808070f900b3dc80aa08006a30028d8801608bc0b900003c8002361da8000c,
  0x6fc9c00120802d7100082880240800ef9003d5080ba080189d03a404802608058c1003f10810c080136d353478801208057ef001794801a080061100ae40801c07ab08003c08001e733b7f0800c03eef8001a083f53b0004c4807c3070d4000e0800b8d002c3080c00801981000d70819208004b11d14dc80ac1e3b94022a08011a12690e0816e02e9e402566a1c5800420ef004002a08002590a2300814ada8cd40012bf61180072652644005c08007273ed754800a0b7738004a080009508000fb9c212d00aecbfc480010579f48000608001a50087e480cea65fe00054080f827002a6880400800db7001218802c0800dab017ea080600804b0703176080062966a400642b7cdc001808110c300488480060808f45005250802623e2ac000c080180701d86480426dc4c8005a08020110a756c8094080025f0272ac834e01b0f000a408185d10005a8809c01f33000ba,
  0x80011908001bb020971001424f8f800100804c3301b0488020085988d0000288198047828019e08117df0001c482080221ac00200803cdd0166e4809407bc84001a0804783002bf080162869140048080062f00d47c80b008008f53cd2f4807c0a236c005aa2a81800da0800eb7001e64800cc5bcac002e01c0e0006609908400020804f81005a70801c114b5800ae03993c001e080048169ccc080540808aa300088881c2080315d03f68481ce08003cb02d4388050082996f000b6880540275f0003601e2240046082c8450000d880200800059030bd8802a080004f39421c800c4d909c001210c918002e1a15c400b00810e710001dc8448081de810007bc802602aaf00042091abc001007c1dc006208005c90f21c8804608015b500161480aa0803605002108803417106000260817f5f00013c804c077d54001e0222000014250fe800be,
  0xad605c003a080010f1ab188806c080015d1e0f008020082735b0001c0803a0801a11003bc48026082608700020080360809e2300097c801e310468002e0803835000eac802a0814bd3000d9880a4081b979001ba0812a79b6cc015e2e825003761154dc00980801505000eec802a03f4a0002a0801f990094b480280e2f8c001e080045502eb00800889ac70002a1f73ec010c0800aa9394d7c802a08008693bf85080720800517012b34800c0817d2f00189c801e028fc800200800bdd001a488030080b8c70008488090054068000408068ff013530807408038ff016f28804e56078c0052080091d0040988044080f779000380801c10cdb802661b500c002e0800c7300bd608032100002b967bac809a08029e30a8858811c0a9ff000a6080046900435c80620800cf706c4408250181020003c08ffe810000188038d839e800a2084e5f90000c4802805ca9c003c723aec001e,
  0x58dec004c080033517da7480064517d0001e08001d301737c80140802abb07e61c80c0081bb0900010c822e02cc90024440b7f803c019de080174080038b01f74080800800223182a40802211b734006804106c001e08003df00a790809a32a48c001e802380001a08008cb00a73c802accd37800040800e9b60ed308008080440b0008e0802408003011c15188004080006d08001910508b10014083fc800485cda18004e081cb7300023c801008005c913f53c8002080023bb05838801e02d3d4000c081a22d000aac80460803c5b0058f8802a08008512f7aa4815e0800aa9001ee8807c08003b30e15708126050544001a0829b55000110807ea326c40108081087d0001b480480800af312b434821444b1ac02fa2907a80014095b7d700001080220801645008d3c800e08003fd041b10808a085ffb700008c802a0817d470002688082053fc4000208007eb01d900804c082c0d5000168800e,
  0x80023300f79881be083797300005c807801fc6c00f4540564020402168404d408067ab00d46480320226c000364ed30400040800419007c5c80202c3d340018260fe4000605b9d0000ad886c4003c094314000806653c00640800e4b003c9c801a7c94380018080010f027778801c0f4650002008026350639d0804c0800755001f08800c0800083031920808c08028f700efd8809608008e100445c80521afd4800080800a3d103da880540800a810f584080f60800dcd3f7834824c08045af00a81c83fc01b66402c20fbdc0001a0353cc000a080156b07bd68800c08daaa1000060801219ec54000c080163929298c80440801459015bbc807001f92c0062080051b0066f880400803bf5002e388042138d8c001802cea40006034008002c08030fb0043a0801e081d66b0002ec8036080012503a1488052080005908b34480440800a851cc144803c,
  0x2680c001b408257800120800139078aec8068080134f001b4c801c08010af000fb4800c080092b21264c801e080250100eaa8800c08000d30174c080140800e4b1ad3e8802e04cf2c005a0802135068da8803c0804bf702f0d08050080d40f0009b0805208e5d9b00005480a80819c2500120c80ae1ff9e000144a138800363c836c007e4673300024080258d015928801e450ac4003c2bef1c00660810651000508810e08030e5001834835e01f9b003e6077d4c001c171b64000e2737d0003a08089f50081848008206354001608012fd015a20802602ecfc004e03f488002232430c000c1072d400069cd47000180805a1f0055e0804e080015d08002bd00cded00060800f5900484880203aeff80022171ef4010809a749f00000c8018080107300240c801a08005ab082d80800a01d43c007a08007090030e8801e0805e2d001004803c08002a10094ac808e,
  0x800fb31a6b58806c080166d005b10801c0800017080003b78fe89004a0801eef0879dc806a08002e30b71b080f008002ab007ad0818808046f900f62080de08004eb1de25c83dc080835d003a4481be080008b08002bd0b3171005429c5d80016080047f0192cc802c0801ac90040048040080009d0975e48006351e88005a08002b306054c80682f45bc000627b7e800ae08058df0050bc80584d7f9c002a368f88003e1fcc8400e20801bc506db7880260840f630004fc820a18a808006403336000720803e570186fc83ba17e6c8008c08020ab019150802217b4c4000c2b4d9c00ae03bc5800502c528800280800359294e5880020808d0b005cbc8048048b6c0012030250014207cf2c00500800287a9b3dc80420800c07732c98804814e62800e4c61b1000042abcb80084042b40001208038e1011304807e11826000201de660044e080e0f900183c8002,
  0x801b9d001490801c816198008c081acdd0001c080120315ec004607f170007208009c70178ec807408024d704f81c80b209dce001d60801dd7000c5c80420807b1900047080ea0c7ba402c80812193000654800e1840f0004c5a99480062081fdb9000d4c8016080020900cfa88080022f280028080364d003378815002116800ae01da8401040aa9d4004607588800389860a800180801ba7000818800602e54c000a828438001e0808cad0120e4800622ac4000020801517001364810c03a23c011a247bf0005c08000b502db0882f8b0fad8009c0a1c700108080018500e70080800803e41031400803a08108eb0048e48026059cc0007c0806db1003348802048363800ba0a6c0c010e0e82380078332368001608005cb0385148038bdc6040010080738d000984805608007e10ee66080b2814614001a,
  0x8003972e6010804008000c101bf9082f408002570e9bf8802c092ebaf00001081180804a1d003ae080c208c350b00001c800c05aebc003a3e9af00336276d1402220800b65001860801e0807057000a8c805402fbec001406e9a4001e0801e8f00555880a802e5e8000608019a906fd54800c081666d0017fc8016cb77c80002094a44000a080f0cb0008a0808608001f323a86c801e0a9c48003c0811e9900076080dcbac91800d809f1d1100001880620800e8f0077bc800a08005ab00e9a08012080a22f0070bc809608013c3002df0800e05d97401d40816d290000bc805204f398042801b5c800343286b000500874345000190800402ac7800120966e400b00c0a5400f40807e43014a9c8006081b8770003908038080152b2d96e0803a081853b000f24801a05d9b8001808b989100006880e40807d3900dfc0800408003c701c03880540800119080022301f41101bc0911dc900001881c4,
  0x274c400a26893e000b4080606b001f1884ce1287ac000a0801b2f104f28804e143c94001a3debf800240801a89002cb08004080322901eeb880a40800b5d0354208010108cc0001e0a727a100000c8026049fd8000c0447e000820abeac004408653bd00002c80280803775004764805a02d270001e0800425004ecc804e1688e800120833b4d0007d48042811c50007808002e301f6e0802602413c060c08004c71988548012080003508001af043d390004906f9000240258d8000c08014e3005730801804878000bc0804a81003e38803c08017bf03a4908064080024b526e4880b4cdaa60002a0db6fc0050117ee4001c080089b0066cc804408034af005104803a100f9800ae08062dd000b94800808046e5002404801608001cf0281a08008080016108002090315b10028080005947694080800801615023fc0803c0800061080006564da09002808f2eaf000018803608e12dd000054803e,
  0x61cfb00036080306701191c804a06dbd000ba080653f01634c809a08011ef001128807a0308cc01ae08007450053e88134080f50007c24aa58003c05cf40006ca36218006ed0a5ac00ee080010d09b0d080de083e6f5000294806804dbe4005e0802b3300d99880540816bd30020408030229020001408075a100a3e880c00845aed000388805a0801835006bd480100395c400382d5dc40036388648004093bdd8007401a9e0003408000e50a2be880cc08001674b26a080500816c39000100815ada8fa403a408bf0400820800397171c008080080085f9c3b00802a61d5840046080026900936080202a13a0005a080d6d900010c801c5beabc0026a84288012008004071e974881e4195ba00006055efc00660febc80008080290307206880100801777005ce8804208db45500003c80e40c6774000603ef40000e,
  0x7cfea8000626019c005c02aca4000a79f08000125028b40072080064900940880780219780036080028d0266ac801408059e300061c80100801a89000b1c801a080035939242080a20800119080013d01cabd00f00846a3f000214815c0805c3300170c804e0ad4f91000008801604743c006e0800b8d004f60800c19662801a412e740040c522228004208029a7005e5c80060800191284628801e07abd4003e0801b730093a0803408000d30b7948801e162a1400aa085689f0003288042028ba4001c092e2c000c080154102b944804802d15c00243bbe540054c8622c002a08002a12ee9c080502d2d200006082393b0001cc801686533800bc080dff30005f080b8080002b08004190c8d0102520800a9f1bcbc4800e08014e710b5c080060809e3b0077a480240e54e401a206d548012258c75c00840809d15000454801c0bf604007a688f700010,
  0x80ef630008c880240bacb0029a01d9a4037e1ab64000160c7bb40032047950005808001391cb780808608003d7009a3481360805d31003198817c90bc5000700d2150000607425c009608000ef011e68801e26055c0002b4fa58001c08003ad7645808014cc30f80052082d4b7000324807a0a4b40002808083290002108042080038b4a3b5c805008011e700125c804608006d326214080cc080332501d6e8808a089368f0000e4818626c088012c080300100f7b081be1bf61400784d8c84002a08010c9001310802815efa000b6090274300004c804e080762d002788800a0800e3b1f101c805025669c01600808c99001ee4810a08051f7037d30802234548c00aa08007270026688088cce1a800aa0824ed5000274801e080097701ac38803478f690026c0808fb700093880780800e8f0026488082080008901f02c80320803c35003ac080a008009fd00f0008054,
  0x80033508003d10108dd003a082598d0000d880c00800283210798804e08001a30ffc9c80d8154524007e08032b70920a0801a080020b0ba964803008c61a500004c801608002410668a080180801511038c108080080062f37fbb0801e6540ac00120800a210023f080522b02cc000c11775c00920801d350014f0806c08056ad003d2880660802a2f0069dc808a0456f8005e0800e9b003abc80de080931100210083020804c93000a7c801cd958f40038bca68c001e0808b1300a448800c0fa000003606757400ae4df9f801260dd9ec03c63bf3e0001e0f9364000c7a81cc001e48e7700028129a80004e0800a3d0b81c4803c0668f4001e0800805263f10801808000e3a57200803e76439c001008002a105213480180a2f6ed00000c8042b6e1d0005a637c5c000808009f71e8d3480640800827002ba4801a08003290163708006080152b007634811816d9c4003e,
  0x428e8000c08008f5705ff080120c0ce4000608026590942c080200800b03068b008040080080f002e8081020804f6d0051fc8318080198100ecac8014b8abfc001e2c1ce8004e0804229002264802e6ccb70003608415930000548026080c8a1000b68803403b310001a0377a4000c0daa3400120800083080009504d6e1001608003cb1483a48002bf05f000fa0800067022e24806e140ae003000801d1b003f20823e08132650002c48062080c23f000a60804c01a718000e08ba8c014a0675c8002e080c0310012b4811008d3285000064804e1111c00082080037100552c801e08056150064808038034430002208001fd01194c80aa0247d800040628b0006c03e238006c02f64000c00800a6100e4c081e2080025106ee8480100c32c400ea08004c1015168800222fff40010080da59002f94808a0259500078081bf8b001f20830e08055f3003fac8054,
  0x80017b1be130801e08001c1080035b00a8fd000e080044f0f9638800a1cc9a4007e08025b10057a8812e1a7334003a080d549001428822e08047cb020d2480180803ae500381c804408009fd003f5c80f4080023346617c8018611d0c000e080007144d370802a5034dc0006080034701ccf0803099ae1000220f1b84008408011d100161482c008000c50158a482140814f3b00083480f80800199014ca4811408046cf0033c48012080022371fea0818c180000d20340880042f71800026080b9ad00215c808e2f386800b4080006d0f6570809e08028db02f3b480ee08008e9612cd880480800df31c10888008089d5a10000388022293874001208000df012b1080020802011050fe48012080161901236880040803ebd001620805a083c98b0004bc80ae060ab00002ce723c005a0800137080038f0476a9001203b7440010080078b002e14801a4c3060003408005990714d8853096827800b20801c3d03a3748032b36bd00004,
  0x80003b080008b0c018d00020e7760000416fc0800c208000e902659c8042025ed00010080568d01f290802c0801223001648800a90495c019a0800acf00205082ee08125d7002f8c80720800d030037908010029610004808000bf3db8a0805a04347c006c080097100398480201c5ee400460800e95004998837408c860001c1fb34800021634fc0054080130700b26480460801faf0d6d708074053f38000a2243c400a8080fabd005cdc805a08013370021f080300800ab5013830803c053b38002c18068000ae01e7ac000401c47c0080080b69b0018c4817e08008a50058e081320237b4020008013bb004f248022024d68000e06083c0006080002b08006fb065d710030180490007e1c57e400480845bc900042481bc08000c102014c81d408b392d0000348120350fd4003a0da130000e08053ab001ea4800a080028d0d94a0809c08172630005e8800c,
  0x80042d08004c7006b41001a08026cb0185cc800cdc4b64000c336a24001208058f9001c4880b204d064003c06c6840072081045d0004c8805008006a1d2e968811418f7d000e808003f5018060800e080aa3b0001ac808a08004c113249080a608057a900044480387dfd7c0012293b7000a20c9a9c00f40800191012e7c818208002d704aaa080f6052864000408068ef001f748042080121d00e808803c163d7000300e6a9001a0080221b008210840c08ab0df000078807208024bb046b0c800e10f358003c37fb8000342adfc80054206310006210856c001e142f100028080127100d4a08060533520003295fef4007e1d20000076bf265c002a0aa040002c0818380034080006b08002510456010068268fd000400c5cd000780e034000500807f390069e080540883acb00003880d209b34bb00001c80ac739eb4006c,
  0x143cf800fa77b944042623a828001a08000ef052e2c80300837dbd000394804201a380001008001d33a4ee0800c24406800260805f95003a0c800c489b3c0012080002f0800509066441000a4c49c400200838ed500016c80e20806947001668803201f214047e089b471000018800e0814aad0002b480600802ba307e83c800a09592800ea080838f0009b4800808fac6d00001480cc079774001008025cf002364801408006cd00689c80120775900034085da21000258802ca0ff9000c6081b9110005e4800c08003c7203a7c801e08016eb00a6f0800a02fdfc000608000c510761080b6098fd40118080093500315c82401be8bc03f6104ef8025808078610004f88024080230b084870808c0d7498001002be18003608000e908000fb6b9cc5002c116a94003c10f22c0012081d0ff000118802a4c852c0006089ffe9000088805a080240b0016fc800c080067f05891c8016,
  0x2c2784000c080071fddc0cc8064080019106120c809ea7323001ba0801183000d74809e080f0bf004d80801c080251302f658801a0867b7d0001ac80040800a67102aec808c0b5e2c000a23e7a000547b3768000c080ec4d0007e0801a06890c002a043fe8000c8aad800022080af1300062480b6080fe2f000eb0807c08005e70298c880bc409ba0013e08c78fb00006480520207c0006c07ed38001e080288104fa4c801e022dd0003c061c38007a037b4c003c1648cc01f60803941006960803c080244104f27880f60800059080012505ed9500c2080017501bc2880821696d40056080078b0049e88046080068301926c805a0822645000e888014080006108000e303d9a1006620e68400a60e48280312080035f016a6480506cfddc000a2322f0002ca4f428003c069160000c08005fb080458805e06a65c0038080179b0201ac80464bc7b0005c,
  0x800347007260803608013ed001aac806c080c1010095dc80924d1698000a080071301f3bc802a060630000208068110022cc80960800fa758c5e0801e0813c930000c480dc082902300006c8008080095f8c14b4800a080038f15f4c880de4c707c00080804879001bbc8016080004f06c870802a080061f3662ac801e080085f1f5e408086032d1c00829c6db000a4035c3800d202918c008402e15c040e02bf6000960810765004d8c82740e685c000c080364d000c9c800809a8440018082d11f00016c808208000f1080025903135100180800ceb01e300801402823800d81e64e8002e08005d17754348054080085d94cca480363aea9800140800557002b30801608001f300819c800c08041150154bc805a0765a800da9bf12c00700800e9501293c809201d3e0002808002770c4a70801e080749b01aeec800206d1f000760941f4007e0a5a380422060dac006c,
  0x3d18e000440369f8001001c84800b603b6b4002214b908004a073de400280288b4009008000f109bc04803e0842c310000e880040bf4c0004a080cdf1000dc482940802291002e6c8604088e24d000024802411625c002008001c161ccf4801e071638000a0b5734000205fba0004808003a101aa508004080181d0366a88056220a84003a080021d1b9738804809f7f800180800f4f06c3488002056fcc000408115f900018c805008006418386fc80120801df900659880300368a800540823ced0003b0800402d28800b4080341b0039608066080112d33a82480200555ec00301f0504001c08004c700a134800e3c18e0003008001f7b46040803a082865d0002348020080017f00a1cc817e165e700044088e0b10000288160080024145bfe8809e062c8c036a08763bb0000488018082c3e30009188014080032b0800371017621006011e16002e0,
  0x80138b03bf9480320d06e804800800b570014c880460800067063f9c800c0a0062900000c800c09174c003208028df0085788006a87744002a080026b2cd778800a08552d30001bc80240801da719d94c803e08035bd005500807008001f70800377011821006288d9d4000a080032901e528800c08004bdbf9c108030059970002608006a300db048010080614b004c448008048d540016080d27f0043c8806c080080f00d410804804ee4000680d0ab00006081a98100023c80720800bb7015100801608222df0008ac80545c54c400300800eef003594802608000e50750808090080756b00106081140807f61000c08839008000f104aed8802a0800e8f05e264801c0893a51000024800c1016f400540800a1301823480540800061254b7480bc202024024408040df000474800c0801db706675c801407e12400e20e982000d820f3d00026baaa3c008808074e7000324801a080246b0183a0809a059d840006,
  0x1a82600074080281300662880585216b800020613fc000a1435b000a40814bf1000148801008008e9006708801202e62c02be080077314e06880080801d71084fc88058b671c80044080f3670045a0801e167a64005208008dd05b680802c08016bd0a5ce88036080121f0011a4807808046f900329c804c0800443039f54801a064a0000120ae314000c06b8b4000a0800841075990804e97aebc006618d2d806420800251514e0c809c033474000e085d9470000b080a857a4e0000c08192470026f88016024e04003ccb8014003602b9c800320801ad5000854805a140ea000040803b5f002c28802008001cf00f2388058136b78002a080259f006294800e08718ed000128800abf82e4002a1f1c1000140802ba5016be8800c0907b99000010803c0fbd28001208155d5000424804e0807d750060f8805a16b614003605b17804de,
  0x80836f00259480040ca2fc008a631a88001e080c6a10010bc80f0080016706f0fc825408015250085948046080153d01f1e88006080048b005b14804e0ba42000a808008a51a9190813e0800fe902469c821c080f40d003e0481bc2bf824003e08118bb0016b880d2080963b000ca4801008579fb00003c80140801877266f9c801808006c50094e480a8031624002e049e60001408000a331e1a88018080135700989880122226bc001608ffc5f0000188014080326f07b5b0801208007b50789c48028100013d03429c800e082e11d00034080100803c6b0050a0805008020c5002f8080521e2fac001a03b9c8016c0c62700326080092f00914c800c090ef89000014800a08013bb024b58803c2dcc60001808003470052b08018bb5780004a08008832d66f480062734a00006035e9c003c0ed4c4002e080009d3fcf00806e08039410010548078080041b962f44848a0832b93000060802003ede00040,
  0x8015431abd58804a0ba517b00000480100800ed100938480120800bfb822e70803216147c001c083818300012c80020869a510000d082b8060fa000d6080220914793c8006295e180002096c440048d911f401de08010c9000f788102080089b005c7c812802950c002408db6c002ad62c380042081e72d0000a480407dd03c00085c725400a00899f400a8bf76b400480895bd90000b480480803d210108cc80620800557098da08004098c157000018812c08497c50001808026066614005201b63001b808028210012e081b6080025f040bac835a796d0000a2082bebb000b6c809401f0a400500801f9100556480900848d570001fc80760802ea30010f8801457ac400016081bb950004148012081aeab000090805c4484a8004c0acda000480ae63000380803835015ce08048285cd0009408004194b0e58802a81f2f4000c08052090003b48044,
  0x8006419062888066619884003c0800185026e5c8032080274d001a80806c080028786d848803c08004a308004a90099d1002a08087c7000964803620d890015a37509c022a080049d120d2884bc080028d00fb90811aacbc7c00280803ab705fc0480f00801999016df4801a080e00300026880040805f9500813080140808fb90011388034080c473001740808a08003470720e48024081c6df00072c802044445400341b44940006912090005c0b1e68000c044920004c080035b03133880a210962c000e080017529a8f880043ab960003e08035770365248066025bc8003a1729ec00440800e570068548048080236302498c819808f5a9700001c811e062760004208043e70006cc816a0805c09014c48800a050f94002408006f701319480ae1f2db0002414515802360a6a84001ec372e000d607f0a4008cd4ce6c0234042884000a082d697000060800c,
  0x8b40c80010082af130001c880cc1e126003680713300468071680013c45460800020b633c00160287b8003e0815ae10026a4801c0801db3013974800608036e3007218800c6ab30000140ae128001e0debd4000a0811ae50003488090080006103fbe8803662439c000c08002830549848014080909d00035c80460800a810f6450801208055d9000534808613cf0000060801ea1041ccc806608041f9000578803cb4c67000160810a6f00045c8012504f600050080f01700334080644f3ff80050080556f000f2884600801445003318827e15181c00103d7dfc00b00800067169ff480280800241080031d02a685024c25602c000c08016cf0e2644800e2e7b0000ea755f0c00360802c77002a40801e06049c001208036f700bea0800429b0980018080232f00481880181a5578008c89c2600034080006502b3f880540286500054,
  0x59b2c00324e96e0009c08010690d2a78800a18afec002aa0038000c69a8ef40066785058001a1f34e400460805fe3019ae8804a087afe300005c8102082c66f000550801612171c00065d19f8000208037c900445c80128634500022080251303d6d480963fae00006c08005db00b74882005141c80064166320002a08017d500144c80780816a750007d4801804d784002a080040f003f48801e0801d9f06b6ac807208011f527679883380800fa763a468829a0804bb500250c801c080931f0084cc80084af34400340e93dc00020800e71002ce0804604cf5c00780800655125664806e08013d5000d28805a064e2c000a08011e7073e00801e080cb8700039c807e08000591bda2880024f43b4000a399e100008021ca000a208002ef080050b00a4d500760800745019f50802608027ef00299c80041bf114005a0239e800b60337040012,
  0x8044db00695c806c4d6e4c00160805917012e708014081ab430001d8801e1596d401000859b2500003c80480801459189b34801a09d387f00000882461d89540004027e640132cdaaf000a8080009504566080421942d40030080e8190011f480260831a4b000050803608007db0c3d4c800a0825dcf00051080240ae1c8001204f9a4000221854000ac048f18004208009d9485b2c8036080002f080044509a939004e08128a50014dc80122cd318000c13bd2000848f40480024020130003c19dd7800d2080334700cb04801a01fe800042080f121004b8c803a0801619000dc8800c15c5700084043f98008c09c010003a50f1cc003601fad000aa08005573797ec8096036d70004006f7500048080022d00c8a080780801d891153508134118aa80114050ba000fa0d37f40056090c400270145de001ae,
  0x80017b00de94807608003a9037260803c3c6df80048545cb8001e45423c001e2927a0005c85e99800460b33c400062c49f000360419ac000608026ef0014e8806802dd18001c081714f002a30802c0804b8500225880120b71e4002a089ad2d000040804c2d5028002c0a5b31700001082581715e0020eab2e4402c6083a387000118803a3058bc018603c94800960804fff00ca8c800e08063f500c8b080780800ce3012f4080163e6c1c005602d758007204baf400a803554c001608395d1000558800ea8656c0018080310900050c802e080012502b560801402cff8002e0837c7f00015c805a02b6080060029478012613d8a4002c082fab50005ec8010080478700044480120829f2f00018080800802069002f808090080826101732080a8080438d0021d08196082d3d30005f48068097994006008028d908467c8240,
  0x46fe40006c3226b8002408002f501dea0804808000f102107080520806c7d0025148012080018dca4298804e0800059080013908b82500c808007b50145f481900c6c2406548e66d400c008c514002c081c8af00010c800608000b308287080b808200dd000d8080300876d8d000060800c08000ef01fc6880080eae18000618fd640024080046302a6a480100811e990007bc800e080a82b000b488004080e327002e20801e4ea11c001462c0cc001601e0f000d4189a28012429862001160afc84008a08000d31414a080ae080e4f5007114800608005ad01d5d882b20800745109eec8450080028d017744800a09bca000083f8890002a08080ad008f7480220801c2700abd8805acfafa40054148bfc0048083608500048c8024080151706ab6c800c1245cc0002081d6bf00149880580aea68000ccd752000449afa98008281a674002a0803703006d80801a,
  0x961fd4004202c5f800327b949c001c5a482400d8081e0b300026480982e32a400220800c075029c8803cb28fc000800801e1319e1c08010456c6000420800773173604801808047ed04341c805ccded6c0030945cd4001808ee3400ca113970003c080b393008f88800e080bac10096bc8072081cc8b000bf8802401fa50007808003b385e220804c05c77805423aeea40028080040900936c80fe080269b06807880f40800a493cd3b0800c1ed908008c080463d01e6e080280800239435d50800c08005c900c9788030080bbed000168807a0d6f1c001208058d3003e80804e080197900f19c800a080161b0364b080062f6f64002c4d33740010083ce5f00066c8044080d4810009948318080450500050c80b81225ec000c42fdec00367e402000420800061080009595039500506ccc44002802466c01164000002bcd77cc016080003b047694804a,
  0x80746b00c7e880580800463004878805c086253f000040805a038eac0018081890100091c807801e70c003408093c700056480020800377012f8080120805347008f5c800c0800fb554fcc480c00620b4000a45af5000080ae4a003000802615000be08004080095f005148823008182b10002988114076930009a5c000400060800265080052f0098d10096a0a8d400540849fc00ea080919d0004f880ce080023302c86481300800fa30f31148020080008b0e801c80543fa24400420806dcd000640801608ffdc0012080004f08000c5039d51007a081e977001214800a0800d130035588008554a8800dc0d836000300800eb938dcc080247155180120081774f000108803e052ff4013e080366100e5c081f23ccecc00120806f7d000b38856a059804001c8ebdd4001e0801139275d9080060801d4b02931c80200801f39179a948040028404002608021fb000d18800a082920300006c8024,
  0x841a1300016c8108080f7eb00022482440802653006ec4807e0804ea10030d8801808019a302c028800c08002815ee4808008039d7000185271400136086d3c015608005150400f8808c080540d037b708018080a9d9007e20805a0a9a2c001e05431000040802f0904ab38801a083d9f1000304800408005cb8d25bc80320802b4f0049b8837208e29e700001c82e20800883006e20800a08006a30e7bac8030080d15900486c80e010a95c004e35afb0002408007c910fb3880220809a75000a5c807403e84c0006082b0e500043080580843d63000060800608007c3008904800e080d1410063b8803a8293bc0018c53ea4000608018771fcae880aa08018130139ac80940801af3013104800e0867d930000d080064d2cb4005e71080800260800313008aac800a090c1800de0800c952886848192080103d180af8812608000ad08003b30672cd02ca024a0800c62ef7ac0002189ba8003a6c4fbc000e,
  0x800c5b21f3d88060080349105a5b880c208040f90176bc813c1ac3ac00b60802881017fc080a0168000001405a028004637f08c0026080297501ab00818a1e4eb40080093be7d000014815609f44000ac080013901a208805a080bf87002574811c5a0d6400ac0b3f4c005a518790005a0802fed005c1c819a0802b4b03f2788274080006d05aba080d4740f180018780c9800280840fff000318801e080017f04b84c8038080c3d1005564801e0808df7000f508064026958002a039f3c002608003e502a14880040800a3d0452a0804408ee98001e080215f13ffac80c015ec54010808b972f00007c8114080045dd25ffc82ee0802db5002c68803a08003df07ccec800c0807f4b000c24801e0800251286980803602244c0048080020b0260348048c393b40014029a740046085dff5000240801e080aa3900c1748020a4e57c00280813c9900024c80601f3f74002c,
  0x8000bf08004eb01dd61000204bab4003c6b24fc001204d380000666a93c001806b254003c578cd4002a4ccef8005e242b14010e08cc007000060804e029d0c00f20806ae70085a080760993c5d00000c801208001f3a223d0803e50ad3c004608002a508003b3014b090062080d96d001e8c803091277c000608004632006d880781b602800242ae360001806029000400801a231f27b08068c2b76000160803541057d4480740800ec300ba7c817a08007d3003f388282b5f3c400fa08003d7062ca0813a08123650001e4801cd5b1cc000c080010f080038b00decd001267fc38001e0801ac9002acc803e080bc4100728081320efe3401a8211734005403f8dc0036db63a80098102f88002408028bd0026c0803a080312d054ef4809802b5d4001c08059d10210b4803208004fd005600814e08003c70610a480020806ee30024a081620800cf74be534809a,
  0x8001e702152880ba080494500483c8008038f44000a08000b38e8ae0803e0808c390033d480067e0928001ca51020001a0cc94c001e0e3ff000240800a75002828800c08014590cfb90804e082805700080c80b41abc9c00ea08113570001488258080576d0052d88088080043f02eab880140801ee3001a908004080a91b002b68801254690c00440811e930004c4801c08055fd0007d480066d3bd800382447a800e4080ba25000ee080881eddd003da08009ad01480c8048375c2c006a0803e6300136880d2080016101ce9c8002080003d08000670538910052080f7bd00090c8044d52d5c009008004451c31548076647298001448547000e28ce7c4001a08012df000c6880040f1fb000320802113003fec80966911e0004c072d380024205440012c08020fb05c8c8800c06321000560556b4009c0800ce50a0b1480b2122b98063c080006b0fa4d08078,
  0x80229f023da8802607db64004c080033500fbdc8002085ac0007c080e243000c18801808188830000a88020991768001c04a3a0002472fdc8004408038e3000670800a08008510075b480244e6084002031c2d400225d8790001808095b700024080de2f2d1c002a046dd00042080178d001fd480de9aa970024e08000c708006df0126c501a80804511000a4480e64a5528000a92c5a400420800199d05de0802c084054f000088806a080036d04b3fc813a1000067168b00828e592ae400664d50a80028080086905773880080cad68002e08291f10000fc8072d64148001a08029e90043b48022271b000006080044f04784480080800b990204ac800a080092b0123f08002080878500070c80c49d1e4401100800503003c4c835e08028db010c088134731c00001e4a88ec001c080748d002454808a3000003b273b88024032a900012c7ee4c038a,
  0x880527000034802a0803f91003890804e0c7ba05000004802e080af33000a68805037e63801c0d93548008c08042d3027a0081e6083d7c300020c81da08006cd557d8080344fa20800f60281f4024e15a270003409c8280050a021d8000c05c7d00012081acb700047c800a083ed110001988006080017f00dbfc801847015400080bb6ac002a01b818000c04288000228f9214005402b3bc002a08003593936c080547453080068080d4f50013b88052173f34000e08000e908001bb01fbb900700804e9100034880ea08346eb00068480c808a4d1900001c814e0800755065208803e080136d007e04800a08001af1c7e388020080729b000718838a0f325c009a080157f0077708170080030502779080fc0ad1f800104db518002a084176500012c80c005b224000c080c2050019448030220a34005c04f2ac009646f7c800940807ef1000240800c,
  0x20272800380e27d800a808019cf02c198800a08019db012324800208000c526ffe0804c0800b573ad0b8824808007e1018c58805808000e306dc3880060736ec001e08003ad01c500800608001b13f998480260802f83000a18804609d8a7700000c8044087d13700006481240840def00015c80f80816d3500116c800c08006f70d6514802408da365000034803408003474fbb0480982bd044008a03c9b000220804f8700d314802ca61bf4002202c130002408023030053b880324013740036081ba070001488016080c0d9005f948726497d60002c207b08002420ec40004c167448001e0800a81002094800c99c1ec0008026c8c00cc50adcc003a0804423007b78801a48d00c007008009f700855c80bc1337bc004808059750077ec8064080015d0800185031bb5006608023830006a88006080032900f06c8050080b1d3005d8c809a0e8f98006e864c1c001e086d100006,
  0x815f9b002e34802a963980000a08001e70078b480300800c2506975c80f20e7f680028058cc80096080040902aabc80200bd134017826435400b00801c09004f3c80cc080306707b1f4804c0800d0f0073bc801808002dd0233dc802c1c54b4005a086630005a080041b005044809605615003b818a860026c080028707caa8801008155f500052880267d3d3400b421d0dc00040308dc001a080f9710008f88004080253d0333f08030080044f03a890804a10000253cc59c80881bbf34002a07e0d800127e9a8c002ccb4524008208001a5037b78804401e670004e02326c00944dab1c005c08033a30059248058135a14000602d97800ce947b040106080037315e4f0805606fd9400dc080316700993c816a08000a7080017f2ebe19003a5c310c00720800b8d00306080a2080028d21aac4810e080006dca98c083202cbd000004,
  0x800edb002c4080fc01b73802c6c748cc0018af6d8400246dca2c0016080040933d9f8807a8d4cf40012028400001c4940580018080470f00eaa8804a080856d00a96c805e118308023a08000c103534c829a08019ed0080a0802c75c93800248af800002e08000a78a210c805608159950011a880904387b800420890893000064800a08001df7e8c408012080fa210026c4800208004a901c0e88096082e88f00008c80661cca60004602ef8c026408000b5080017f02c90500140ab1b400368489f800781a36f80060089498d000088807e0804273033be4803a080085d008da88002080668b011774800a080005908000610b2201003e0261940012082b29d0006e080ee02627400180d4b1401a608005770033988352080079f067e9c808c781624001c0806c19000a2c8080032d5c005e0803aa9000a38800808008dd01685880122cae84009a0812253000330800e,
  0x803dcf00050c8022080041b004950801a080051b003e3c804208019b1002eb8803a0803ae500162c83301e897c03d80805243002d84800e0823833000068800a22c56c000208046c702578080280800d87001fb080240801c1901a568805004dbe80090083dea900006880248742e000ae08024cb00fc5c800a08045a3000f308044b46218004c080121d255570803c07bd38002c0802eb7000680807e5a1de40070024c8400180803335002484819405836401929dc67800ea08e8253000044802e086f7c9000078801801a6b80044080c7ff002140800608005ad0adaec80780495ec05466d27b800420800c7700730c803c096874000408008f900a194802c08003cb1cccac801002cafc00420801169003e28801e07d1fc001e420e40001e8be99c001205d9600006057504003c0800f25234624802a10d8f8000c077850002a2b727400ae,
  0x8081af000304806c080f3410014848228020ffc00360c6a58000a180a4400b608011a5427868808a080015d014bb480220801e6d02b800807e08007ed00627c804208013ed0094808044080d7b3000418810c082fa55000960805402b69800960800f4702a744803602e1a0021808071630048b0821a1170e4000608b19cb000030805c3d7548000a080443f042a2c80140826cdd0000dc801c08001c186d4d4802c080521b0012ec803ad277880054088756b00003082c408002d70299588188885c6801e613022c002a0801867002818803c086f77b000020809604a38400420207d000340800f170de468800e03f88c009c03c0dc008418c1b4000cd73054002818f7bc001a12c5f00082080e54500585c80da79b988000c08009a31ab580805808027ef033ed0802c081292f0001e88012080d393001bbc802a176000001c042c480030222198001a,
  0x8000b5080020909f4610018040ff00004160c08001a08ac5c0088249c0c02660800f4f0028a8840606e5440200080e35100184c805277da68001408c980001008019c704eae0803223ff6c0060080181301431480100800f43054c548072080091d004e18802c08016d3078c20803c089df2d0000588004980a600012080003b48420c800208233a1000628801c5f7300003608000c708001670239f5008a6af98000483ca8300026080af4f00034c801e146ea8001e080015107804c80a023487c00260b61200078080020b013510800408000e5012948826001ff7802505b4928039c55a25000740c2d6800105c785800080b58e800ac26322000120800aab0fff9c805408001bb00b304801a080a52b002aa081a4314258000c0800083026d4080042d0a98001a04ab640016080017b08002e7015b89002409dd70000c080153d00df988086,
  0x8005e700a8d0800a024474000208000c70313a8801608108cd0003b480a2092148001a03fc640040033bf4007e0820761000078807209579c00600b2aac0032aa1770020808001a500f1e080c2080227f00a33c80460800089025f5080f804486000ac08014450bde5881580b0668006008002390129688040080cce9000d3880a4080052f01cbd080b408d8c1f000058820428132000ac02dbb8002a6e202c00441359d4001e0800bc30050f0804823c1e0001008001c900e340800602253c003253fb90007c08139f10000d8801814e8d8000651348c0048080038b04a40c82c66d2e00020208008db002c348056dc6a90007007f11000303d68f000c8175480003c0800fa12b23988004080027700a200800e060574000c232864004e08002b35cd0b0808e080efe9000fb4808408002a50110f4804208024430143888074,
  0x7ee10000852cba001b071dac0016093cc0002ae0800bfb00240480d0097f9a100000c801e08003fd019b4880428971a4001a027830002208068090018b4800e080026900fc50802408000c737f1c8803a02d98400020800edb104a708040087688f00009080aa08010033413d4802e080019912dec080f608005a7008afc801408002cf00dd2c8040155244004e0801c9902a2d0803008000c70ef5b08012081052300489c807a0a2328005802713800cc1a2a10003092fc7000ea0807a110059dc80aa2a8378000408009c7056dc080020bd0ec004e0814ebb00062080ae02666c0394031c44001414906c002802dda40002c189a0005205bf7400600dad6c001a411bd8003a42e48400265374880058038e3800920800e35081f5c82388082240218080329f00475c8070aec0cc005c2222ec0006,
  0x2c27001f6553584014c2b35dc006c08004eb0099d480180800a85001cdc816204df0000640816f9f002118801a575adc009c080008b06df24837808001cd00868c800608006c50916f0801208034f1000524803c2929cc003a08056830012c08012afd604001e0801eef031c2080360df614001208000ad080010f35a75100120e370c006055ed740072080016724cfd8803202077c0028080048b00671480060805aa9001398804a083576d0004848082080580f000ed0807219194c002012931c0040285d1401040800e3b042d34804c051da4007e080046300e3d081343eb768038e080042702424c80749169ac002808007cf04164c80240800407107ebc80620810b950029388034080089b22b3c080500808e63008f20801ca49aa80024080098962c3a0800e082cedf00007480540811507000124813c0800e95022b84810a080017b11c750805a035d5c00240800fb30019b48052,
  0x807dbd006cf080920803ebd000514802220ddf8018e0800b8900a4cc821477085c02c4080d0a300291c80ba0808a4100b20880b6080bf39002ddc801604557000240c577800380800e09172dd880b8105138019208000e961dba48012168d80000e0801e07006e54802406abac0096080074f02d3d08042077b94007e080011b2549508052080015103f8ac80020b55f8008808001cf01231880200532d8002e04e23400aa028b980124080037100438080e009e3c003788eab10003408b687f0000188014a9c24000881340700030080f5f9000750803e02afbc03be080d9250011e8801eba015c001a08039b30004b8800a0840ba9000054803c080179b006e7c809208004c7008e58804e080099b0417f4800ad4bed8003e141eb400400804be9002124802c67a12c000c0801a7b009cf4801c0800db700728480de32386800ae08088850005f480fe,
  0x801e0b03c078804e02f06400060800e8f181fe08090024a8000d401e57801e0083249d0000c8800a5c3dfc004e081f480054c7d4c002a80800185369a90805808001333906c0800c0802a1300082880780201780074b2dc50018a08004a3028944814c172b1c004c08001bb00b9dc801808019ab0014ac80685c4974004c0800cb30540cc8008080cfef000a248028080ca75002bec800c080098f0c56c4801819818c002a080024ba4f71880680803d43046778801c1b4830005608187d900281c80b40804b77001a9c801e0802029011d2080420256dc00d2083b66f000238843209691402fa08168130000a080280adbb0004808566e10000c080260802e330190dc8018080ce15007e4c8010046d340072080e071000fc0800608004d5003ad48030036414001e5f28a8015e19a92c000c0577c4005208011ab000f60809208083530140548046080031dd769708060,
  0x8ac5f700003082040340f8015c13e8700002080049d01d1dc801806de94002802a1ec002c0800119080011b012095002a080003d077d80804803655000d808001df3f48408036a2e2640028084d2c004401f004001c238be400b6086b4a700011880220802947006ce480120bc910007e08001f3080024100afd5000208007b525b6b0801217bdb4003408009779e8554803e08026ad003c3880e80b107801aa0800d2d2a204c8278080038f17de9c80ba08005d5131420849e08de65b000014801c04faf40024080222b00f84c80060335b8000c404580001a79000c0054080041b080074f003cbd003c0800f0d0013f4801c259dc400440264d400040807e2b0035f4800c080ab890009fc801a01ca48008a088ceeb0000ac801ea23b3801426ac674000c0811f59003bf4807e0206d000202c62d0003608007270daddc80c4080118d3b013c802c0800611005464802e,
  0x801a2301093080300811e3d00037081c20806db700341c81fe08d60e1000050806608039290013e48042138ca000160800f6b044dcc804e081140b002808800e080b6630044cc800a1f1868000608009d901125c801810cf740002548b5800100829a6b000078801e080017500eb8c804803a74c00c00802c81003654801201c668003008058d50018d880a803a248015808005ad08005b300684903c008002ef00ad08807608000ad053124808608005e7098780804608002e7183c84806816cdfc000a0e7ab000180800e57001aa0802a090dd05000024802c03cb5c001813a35c000a080028d123a508024929ce8001808b5180024816450000c1063c8003c082533d00096080540807f19001f9880742426b0004e08ecba500002c804c080094d00903c806c08003370c1cd4803c123ad4007402d85400220805f63000ea08038080040f004d90816c0310c803264c676c002e,
  0x82e02b00048c800201ee60002203bfdc000e0974c0002202b3ec004e0803f41041fa0803c08088030052f8803010000ad015cd8800e0217cc0048080035f00997c80b80800a971c653c80180bb4dc00aa384548046208007cd017a6481a808012cd009aa4801e94f398000e081e0530004dc801608000ad03c270800e6659b4000402016c0008082661b0006f480b42bd37400820814da30000f080e402ce68004a0803e2300293c804c3afa1c01ee7e4ee0004c0917ce30000188032080064738b6948016080189d02c448805408333fd0000908096080501d00584480422e626000a80800b039388b0804a0e659c003003b98400520803925062838803008000ad014988800808030d101c468805279c5fc005c08015cd00244c8408080022d030bcc80b408008db0069bc803ab661c000080800257b4ded08064080863f000ca8808c0800f4701a810808208002511067c4803e,
  0x5b0540002a085bf0700013480063888e0004c080035f80ecf8804ab786fc047a0801697002140826a0800e87002f14829e080016f0114f080ba06e52c000e05416000160800fe9004d64802408467b100012c80900800d81030b1c8018089151d000024801802f76c002008002d7007c1c809a08046c70060a8800e080285b071fb480120800d4f02a4b88016d30f740026092900001e2121a4003c10483400120219b8007008003c7063ee882303235e803d6080022d080032b00b67d000608014330144908056080496d0029848342080019108001e704d001002a080059311f47c802808006790821048008344f9c000408000591058648014080116f014c248010095441100000c803e080006b8126808004080077906edd880c608000e3857d24801e0829339000b70801e2537ac00660800517005da881b2049cf400723545200100080933d006a2080480eb7d003320850ee100004c800ad2b6b8005a,
  0x800e2f002030802a11e5ec006c0800aa900399480d60800ec313144880440874fab00013081aaa3b6c403840803cdf000754805e08012bf001b4880140f9530003c080028338ffd8823aaaee140042dad16000280b5a70005cb5de480022080988100fabc800808025bd00998c806c081000700094c800a08004250895f8801208101f5004bcc8050b6706400466dd53800240252c0004e08000d3085a4c802a03c3900030c5e890000c14c178007208035ef066ec4804808005ad00477c808408000a71e7074850a04435802c608000b50e73f4803426cebc003208020c5012d7080060803fd3001f548090081340900043c801208367570000e080c40803ed70319688084080094301dd308036080b8f9000174803008003d705c34c80380800ce50a7a0480423e5cf000429f8abc0036080026504b6a0802e3e41bc00ae08000c108008ad012f190030080004f080018d0f1c39001208013df00111c8032,
  0x80161900a828802e080676f01bc9c800e0800df3002450802808001fd08002dd011401004401b6f8007e080022d018124812c01c774007e01c978023aa8c61c003a08000c70c5dc08006080170f08dbc48018080049d025bcc802a0801247008af0801257ed6c00b4080159704350c8048080080500ad1c819e20000038eb148800e080025700ca3c80309f13ac00400800f31016f2c8240080009d1927ec816a02207800dc4107f0029c080fc9b000398800c080f35900010080100800199036ea080680810b61000350803c23f038003c907060004e0800223021aac801c08107cb00039c803c64230c00ce09303800183626180022838c14000c066ce4004a080236b001c28800c165d0000820807b1d008d548174080c8b700039c80b471fb5c018c080d20d001ac4807e3bc8f8000808000fb43788880100878b800143d18400034080f8a1003138801208040f90003cc8002,
  0x80166d0025d4803022acdc000630f558000c08003a12d591080ae64247400240ebbcc002c124174002404fb8c001208009eb0147e88010105bb8007e1c34dc00cc08005a701d274813e113838028a0800ab500273484c00a692c00200d30f4006c08003f101ed4c801e3e4050003c0235b8000a08a8e7d00009c801e047e68000c1f95f00002081f7b70005cc802e0800779b066d0805408006a32333e88042080013912957c804a03457000b40291b800660d1dac00ea09ebf71000008810633b6ac0044080b2a9004fdc8010801cb400300803a5100540c801a0d58c000e80d485000c83f3fe00022080186704053c80cc025cbc00382895a40136b85c78014a0822ac300006c8248035384000a3a94d00090080006b088a70800608008ad0188dc80e00261dc007e080025f12ef388060,
  0x12af50027208004a9d4892481260423a000420803a1500152c80c0080e09f00074c800a08000c71dc4d8801208d144003240ab00000a080038f9a6d34803049c404000e080170f1c80d0807e710b1c001e080215f0b1d88800c1e91a0000a080366b008cdc801e08000710489908048174cc0004802061000360c468c002a080085303bb5080a808002230172e0800e0801c990451948010303b6400360837b9b0001c8801a0e492c002a045dd00610209fd00030080028702fa30806e05648c0070080085104afdc8062020b7000040b242800060512340002077dc8002a02531c002e394d88000208008bd002cd48024080024b0129d4801e87f8e0005e167e8c006287faa00016315f3c004e08159e300034880202f01c8001c08002810b8ce0804408632330001d88090417f88004608068c500051c800c,
  0x801003187314811408007510021cc818c08008bf00c06c800e180728007c6e7cc0024e4adf5c009a77b89000a808004550c882080141bdca8004e02054c02320800aed0027d8808672c31c000614e7e0004e08001a50109ac801877f194001204321000a80206e0007c0819ff7002208801a08006c5005324806a0eade00050080007f02fb00805e080230b001344802a03c0f0002008037f700bc908138086636b00004080a6080011b1005cc80540804bf70017dc80741b943c0166083f85f0000a8822208003e55ffcf480060281b800140d1ce00040080f863000120800810cc300042022a140016080157f019320803e0800b034829748034080219500123c813213df58006e082f447000154803a530808002c09427001ba08018df0010bc801a0a1f6800e4a30b8000480810729001db08040089d14b000030824e08006490031548082,
  0x80a86d000758800a270ccc001e0800dd30332e8800e110fd400220527e803c20800eed005a6481180801e2500119480d21c23c0004408000e9080034708cae9000603dde400821337e8003c0a1f10003802bfc000301a28a0028603830400f001fd94003603331800d40800b2900a1e0800a13e8040018024d5c0008080049d26b1fc801c0803be3013fec8002ccba1000660ff304005408017a5009d0c80540aa98c00060800ae5004b58805a0929cc007ed01e78003aa3f5cc003808026150073c4848a091c80003208004eb005c6c800c0808c5d000ca480468d7158003008004fd009858803e03cfd40006080219704aff0811208006470048548062047518000a01ed5c005c2da31c001c080005308000ef2b64ad008020c24c002e0800b23403de88044080019101ad40806402d94800660800065080066502baf500cc,
  0x8016eb007190802a05d994000a080094988fe78803035dac80066080207d0070bc805401edbc001a08042c5001180808e4daa2c018608001eb00a3688074660a7000160800f5b07704c8032ced2e0004e080e8a9001e4c802e03e53800ae103a7c00fc0c5f94002008005a702d0748060200e0c000c080296f01390c810e0803599003020807c0d555804d60814fad0001248042378a1800720500540052080003d11db70801e61fdc4006244dd70001c080008308000e501fab9002a0801183025c4480b6080019903cba880c4080025f0c7290801e0800d69001914802c08024b50057a4804c0801247002a6c8030525d740084080028100bc34802008001f3080022d0221e500760811e870000f080c8087e2950000a080041fa95800920a0ce400340800cb5180abc802a08053db000d6880322910c4003c2de6ec0018081a6ff0000ac80e82164d400620804f910171988048,
  0x8b883700005480300801877016e548008081165100016c804c080062b025b9c803c665d540042142698003e09bb2400ac080c91f00341480260800e0903050880e8ccefb8007e6bbf5c000894501c002a08006f100d77880540808bdb00a790818406a758005604292c001025f95c006e0602600094a0fb7800960812f770025d480440800d1f3e0f4481420800065084900808c413dc8001c03273000124ef8ac0014080286100fe8c80ea4881b0001604170c0242081642f00232081c008003d1063ba0821c153c1800720835adf00039c801813f94400141b8a7c001e080d837000670803602800c003a08001cf03f1b0803202bffc00160315c0000603786c006e01ad5800064605a4009c024374003a023d6001ce1f118400f20800685267920803008000e94ee44080d288ab1c0396,
  0x80003504d834802201e7b0001808012790015c080080caa30002204265400080804369001cb48024aaa1e4004201dff0002803b7c0001401aaf8000a46716c003075f69c00a802d1a4003233ed700004080ceb70011e88026889c54005a67254802641853e0007c08021dd003bb8832c08002bd08002e70073f1001e080550d00c4f4803a0837751000060801408007f7087658801608057af0012fc802c080015b0a915c80360992180034080002f080026b0754e10018080130d0223b0801e8951640030080514701125c803008e40df00003c8054080134f0b922c813e0800b7b01317080242d5da8001a198a0400100808ec70001a4805a1fc2000014293a38004e2ffbb401e60802d89003c10806008000ad0ae0b081180800089080055d04b781014c2d2b2804e0046a7800122c70ec001e0801b2519dbe8800a0801633001014800c08009234fb1a48048,
  0x800d2b088fe0800e08004b1080074f00307500220800035080006106f601002aa5ecf400b608006a10149c0802808018df04f050803e0802051126be4827008abb40046083ab250001c886121467cc003208001bb4e9b80803048f3a000160814011000aa48006080025f020388801a0458ec00a6080314b001068802a21d77c005a080078d007ce08032080267b0005cc800c08027a7000bd4805408cc54006a300e28001415adc00060080085dad638080549f6638005808001f70248b8803e1cbbd4002e1b41d0003e08009710090ac8042080aac900017080720802669004264809c08010e700296c8010081c891000b1c808c080474b0008cc8028057834001e080011535a090802608001070201bc801002ccdc00a20288c0003c08055a9007ff880c608004b1026a9c800e08d998d0000208454085c059000258823c085cb8100008081060d118402de788e18001608000d304ceb4800849058c0024,
  0x800529040d40802a0803ec30005dc821ebe91900318080cd9f004480807c08014b1093b888072080553d00032480420803c850346e080b617dbe400821648b001ac082a5750001888150080005904dc0880100903a8003608003ad00969c80180801b4f00444c802a08001b1080027700fac900542e8900003c875568005a08004270083dc800e0812afd001178800c4ae660002a080700f018f7c80640801763001344807e08002d7010b788038080e747006ff8807c0800a1f00fae0802c215b48003408017770011a0821608002f50cbe5c815e3a4fd8019c1eb040008008be709000040801e08bced900001c84260800397005de8802a0801ec102b004801608007ed65827880081530c8002ed6ef3c000608007270a194080145837a8008a0800647154184803c071294000c080246b01b2d4803625eef80054080008308001330cb0e1001c08025930044e88048080051b0034988120080069d011238801808005ad00fd388024,
  0x802a6b0118988042083e23700005480260f2048001602d504006e080d463003dd0804e0800ac104fe2c84fe08000e5158308810c70d8e0000c080566b018678800edc85cc003a0411d8014ac19614002608000bf023f78802808cd48002adc1eec003201f5b0002824b4c0003008142610001e080960800511040efc803c0801ff303483c82780bb0ac002408013810113a48010080006708002690a9be50014431834006008001a5250f1c803a080050b006dc880508cc6c8005408024bb04c84082500cd9e002ee080658d0123b4806e0abad3d00000880ba024004001c08023d508333480020800d8110a4c88046080085f019e9c80c001f70400bc1a377c009003182c00c608002ef0366b8801c080cd1f0002d08062aa46ac006605a640001609cbf400500ce7f4000608169a5000148804608000e58ece24804808018e5000ec48014080006708229480b2,
  0xc23c4004808008f50be284800e03df10002a6e599c001eb8d620029e0803f8b00533483f0080279d003fcc80362da4e8002a080b9dd0041ac80080256b400481f3c640072080023b1f2880801e01d9e4002a25963000ac0800653026f28828808001b7561be8800e1562b4002e08003476a4190800e0242b40006c0ccb80016080026b0e64848002081c9ab0000e880100471a8002c02aec0001227de5c00422a9d1800040800b1100e37080420809e0b00033c8024080008b08000e5035b5d001e09b104b000018801a0800029080005908992d0012080b7130038f0801008000950800409018b71001a0803c1f006d2480a2080013901d0c880060807d45007cdc8060080184308127480960802e5b0092608060127460003008053e901d980800c080a0f100a2f8800c0803cbf00143080a8591a0000de650ca400580614f4006c0db4140014080c1ff001cb48124085bf210001a48012,
  0x8002570a5bd4805e080016f08002a5088de9000c51cde000140800a8100363880700bd918036e4cff04010e0800aa90073a080cc61c978014e100003b12408c80420800751006ca880240800355057c6080360806b3900081c806e080011529afc88012080015b14dcac807008005e70a0c2c803c566664002c0227140018062254012a19fc80004e6f5e7400981337740058add3e400026e6e00001e0806fe300085c800c0800859001d3c800a0809a55007188805a1b0114000c080094900239480a408004934c86ec80720801d99000da0805208001df080024b00fcfd004281fdf805180809d5b000d18803a08040910025148066080125f001098802c697010000c08c9be3000028801613cefc00380a156400100712ec000e0800a39001dc0803c083357b000098824a080384b0660cc8198080bc1d0020ac803808004e100fe5c80246c83b4003c998264000408054d1008f1c8018,
  0x4867bc0188066c3403fc05dddc000a082490b0008d080443aef88001208067ab02164c80041fb0540096080004f080014b0e325100120291fc000c080010704f1f4817026ef54002a22e1a000548d4e58000c080091d013420803a08085d300041480d808017ff22a16c801208002cf08004450086b9004e080136d3a5c3c8102046f3800720801bd9001df481ac080305b04af9c81f20803dab053cf880424d30a4001c0800373005184804ecdb540027e02bc3400246376fc004e0718600102216754001c080462700ba2480360922f80096ad4c3c004ec497d0000c0801843039018800c0800d4f349440800608005152f3ba4802c084e7210000348186084c7d10000d0805455e3880034080963d008ac0802a4a418c001a0800d2d00113882801584d80038035a3801da1f73e400640228cc008408018670038048032541d200036,
  0x80a82b00581c800c33188c001602edb8001a06f22c000408052c30010bc802008012b50373cc801808400ff0000c4800c09202c0058d62264001e0836fef00040880540265b000d80800cfb003ba0801e08003fb0a317c80602a168c009c0814fe7000e4c8008080887b00064481d8026afc004e0806ee300033080021fd434007809bf2f900001480287919f4006e0800259054010808e29c604036263c01002863b9db40024080266f01df4c801e80ca0000a4b3fca8002e08004253d011c808a08032770036a8800208002a56f304c805202a5a000380815155000170800c1ba9b80004080070986fcd0801213df04002a08005110b5db88014178bb0000408015050ae5b8802c03e4700048080020b02ee8080c408036f700061881400801511002008805208005d502c904815e0217b80070080076d0261a880360800a8500167480920803c1700374880ee,
  0x83cfc001c608032a7001704803c039aa4003c9026dc019e317da800ea08000bf08008bd0175bd0020636c140060080010108001510151e5000408011fb00a1ac804e0b1ed00038080326f002060805a97087c009608078ad00224080787fb8f00270244d5000480800d21003260809a08087a1000fcc80b615af400096080064105f03c8046cdac58003c08002f5210ed080b4731ec8003e0800425003f94802e0804025002b5083f208003350090bc8132080c811000968803a0809127005f4c807a0803edb0027e080be1b3fcc0006080ef2f00016880360580ec001e47f190000608092a10007bc80780800239232ddc81980810b7d00039c804a02b3f0000a08563170000fc803e08064db0005e0806a080448f00d05c80620800685007268801802d86801180933180026080044301776480520801b65022d8880320800e9b003dc4814a2ba8c00384426b6801d80801369006948800e,
  0x800c410168cc80321b29f8000a080026b022a0480446c2e4c0028c2c25c00200801949001c3c804608002f90be5c0801a2c339c00fa0c18a800660802ed300f30c807a0800bcb079678806608046df0003448126080654d001c40837c1899a800620c732400fa08001f7080033500e7310048080003d03de008020080157f2cbac080240591f8000408102fd0003f0800c0689880024089850005c080109d44c228800655487c02f21db8a800b008046d5001fe8803608005ad025064807015614400061c51b0008c080143b0e4fe88034c924f0005a080538702ee8480242e28dc005408004a300b21480800800cf70105f480529549d8015e083c49d000094805a202b68014808011a501b828806208010734b53e4801008586a3000174807408111fb0006a480b47e827c00b80800083080067f023ebd004e08000e503aab8807aa40e5400241ffd74002804653c006e,
  0x801319204c5480a2080007111f23880aa079784004634a05800440812b6b00205080fc08017e90011088046031e0c0032080006718cba880180809c1100026880120801bc50008e48030080015d1bdf648070087c76900002480a20805461000750801e08489400bc38dc9401fc0801ac902888480b408020e3001be4809e08000a301b3208006080123100232c80940816997000204822208116ab0000d880d4080098f17ad408190c1a52000a80800eed00a6b080e00800fb30026f0802802a0c0003e0800853158bc4807e08032ed001ec88034080319f01eae080020802335006afc8064c3b91c003013ab4400560805e2102c248800c0802063000cd080ee0802c8100569480424cffb0003808161a5002c6082700800029080041b13064102d04e1820003008072b30010c08028080059f50d87080240800bdd001f98801e080f70f000114807808020c50dcee481380800b5d00558c80a26c511801b656313c00a40e4dac001c,
  0x8053ab002a8080460800d010839648020080371b00061c8016080025708b098800805ba780012030994000a080109d012840802008000ad069b0080e801cd70008c0802b4f02a53881c608168ef0007a482a80803ba5008b84813032694c020a04bc78018c080aa390013b080bc048458005e0800481229cbc8038086d18f000094804803e74c00168f2530001e080068500a314801413d75c00062ca3a0003668728c001004baec000e03f89800a8080019908002c50334290022080082700806480260717680066088d22d000074801008019ab0008ac803e080bd9d002690802a084f9e700004c810e08021e90281808268114450005c08003ada70e58804e0817821000104800a0808329000348800e0803b5f00040c80066586a00012080031306f2bc800408003fb0f723c80120803ebd03bf10803608012af158ff4804a0808ec7001b5085863e7cb4005008232e700094480be1c29180006,
  0x2736b400142d793c010c0837ccf000054802a080001124e958801a084bfc00120801ec7183ec0806a07710c0122082f40d00047880780806317000658800428fc50003608000ef018b9480564354a80006087c9c1000094804608000b30bac00803c0800481066d38801408044530060a080540a1f4f1000008801613248c000c01a13c001e0802033028a58804841f26800965e0d64005408009d902f52c805a4f5960066e0bf4ac001201b4600096a1b72c0010080023900b0dc802a09a380007a0801669080aa48016084bca7000060801e084d5c00360801aad19009880180802e3301bd988066080015105f5bc80260809da90090d080760800dc90bb9a4802a01e090003213c4e4009625e3a000342bc8d8003c104f40009c164b08004401a8000024080dd87001b28801e33efec002804eb94003208009250325b88024,
  0x3e778c00240a98e400140800ed1004d44803408056e70033fc801a0800a750050688064080028100b82080061218b40030573cb4000c100001d0800053cd0e55001a080187100822881060802cdb01466480f83177ac0018547dcc002804c10400060ff5a0001237d9f4000e2dfa6000482f5750000408cc7eb000018804a08002a100799c8150080904100189481d208114710003308542080e1c000c0800b9b0dab54801608012c118b8f8803630f72c001808010c10144cc8024080959b0035f4802a252e7000c2022ef4000a08001911d4ee8800e0815c19002fcc802aa9ae480048080042520ff48808208010af05ad8c8012080007f2386b0800e08006d301550c80e4041824002808103e1000144803c080d50d0004d4800203c38000a64314e400aad7d520000a08000890694ec84b808162d100010c828e080ada10036408058080003d05db10804e9cf5940024,
  0x80003d08000a320766d0002080223900110880480276e8016808006d303348880100802cad0067f8803c0801d350020a0800c08007d30057a8800e0811b6300025480540b56dc002a4ad170001c186378010408112610001308052080002b658e0c80b6091f0bf0000208064080092303ab78808c02240000581cb330006e074504012c08009a300346c801c0801d89004ecc81e2101c6000220820ec9000c0c81a0080035508008e900580d03520800065080009d028a29003c080004308001df4a71810020080033b0796408006133f54005a0800c5f26a280805e14889c00020499c00012080f5170014cc80060875b00034275da800123c0e340024144294000e03916000520802345039e0480f0080d2890006cc80180df4f4006c037cec0020020f8400e408001a501248482760800f2500256081aa7e227c0340030d2c00500616ac00580811c5d000114801e08006410141c08006,
  0x991d2c002e080018d2184008012080040f01f074801e0804fcf007ce080360815b470008dc8062080059500ee70810c0800a21001728801a0800139019aec81c60d4b6802de759fc401d408007b505be14802a0803517013760806a0810e1f0007748020098fbc0028080011900dd7c804808002ef025074801a1ff3b8015a1e14f400140d0514002e10ba80002a05baac0030645b04005a046de8014008148df00020880780e7158001e080204700de1c800c322b04002e08002ab0800599009109002a0812ca3003624803c142fbc001e0805db9002a30808608015c104b4fc802e080002b08001fd155a190096067df40044082d6f1000094809c08ac5d900001c85bc08001b70090e4803c080550700050480420824d75000a38801402ba00000a0800407006f3c80de080010f01563080200805f7702ae30800c05553800e202b7dc001e0800853003f488018080034704a9b88018080052900b898810e,
  0x8016af000cac8004080fb4d000a2c80367fc6f800c60800277044304804a081d23f0005f881680806fbf0199b881aa08047170477d482503a9c8c0042081af690000c080140801159041918801608000ef04fefc8018a0ac34001a080f485000e38801882d01800ae08a26c002e1760a0005009d40000280802851009990801202352c0024080d687004c5c802403e0f4008a080006b03cc7881a43a5d2000020f54940018080738d0067548052080169703ce88803c07779000020800c110499cc844e1d847001f40a15a13000008803a0802a010019ec801499eb2400060800bc300eaa0808e7c86fc00e00f2edc005408006fd3d2ca4800a080015d01a958809c080246b048f90806e080860f001d8c80104d18f401e808039cd0009d4800a080302300075080140801bd7001138800c080019101b0d0805a080503500085c800a080c86b00025880141d1dc0003a080014b0185348038,
  0x8006fd0094d8805e02db6401f84f7dfc001208018d900aa2880320928281000014802a0842da30000d0801c080393d01d628802a0800083024ccc8002100001f321020800a08009a302805c800801fa6c00300805197012ee480160801871004f508062080751f00026c804013a0f4000608638ed0001e0803008002a1288000807e09b5d400724ed020000e6021a4005a0800557003d7080ca0c627c003c0358bc00f8886a9c01603ccccc0194095e6c021c148ea40016080041b014f2880140800c730096a08018100006b890650807c08022db0008288020080139f34dd988126103fcc00d2080059900b5d8802e0805beb001af4806603636000263b905c000a0800065080006b025801004e69d92c0050083862f00007c82c808007270254f4806803e00c002408004cf072e84806408002ef008994800cc3da4c008a08005030e17f8803c080010701e690802a08000a70edb1c8020,
  0x8072e300069080260806c83000ee48040b5c68c003008000a303ee2c82420800089460a80812c03147800240804d950009a08028057930003208002e72c02ac803c080aa8100074c803a04a340004e080096b0891fc8030080092f0369548326080434f0044c882ec08000bf08001e71c176100120b34fc004e14b1a0003e05747c00780a740400160805579006138802a080098908cc7c8050080003d0660a480360804d29000a8880280802c17017478802a080030108003a902027501b2080156b007a20804e3e959c00b40839db70004ac807812b2c4003485d73c007e01ccc800126ffe4c00147bc22c001601b3f0000808051b9012880803402794800501e70580684080077900553080b80800c3100540080300806ac1003660803008005db005c40800e07c2740006080f679003b18801001a868004a0f235c0064083664002a080018508005e7009c19005a0880c210000b4800e,
  0x80029508005cb0065910030080235111d2f08028a9e060003e0842467000064801208001eb00ae40817e92daec035608007550cbdc8803c08005cf093d6080be01bcfc0030080d7d100027c80781057bc0008a3f9e400462e42f80230080030165a478803c080402b001360801c0803f8b037ae880c00801247243d088116178eec0010080f071005f4c80060b2890002c08234b30010d88028906798001a080013700b8c480040800a8b9232ec806208001b102eda881d408016b5000a0080de08000c522639c800a08000c70a76d080380801b2f0254c08126038d04001e87bdb800be0205a40050910d14027c08a5c9b00004c80de0201e8000417fbe00012195b3400966c5910000c0801529005cb8807e08009eb1e3ffc809806e6b4015408048cd02aad4809805e10c001008000df08002f5015d75001e089204d000078801e0eb71c0086033b90000608006a1982e5c800a,
  0x8000fb08001250a4341003e0a742c00300803c5b006184805408007735ced8c80ee080213500726081760800b1b0091cc82b841747c009608002cf0186c88094992070000c0806737014a78802a08135e90006848020a9990c004e0bed78001631af7c001404ceac001e0473c8001c0801087002be0801408149050006f880880800137080030106f709003c0805b000420863b6f000054800e02e6700006080dd9b0032e4814e81f018034e085d93b00009c804a3cb6d8000c080078d13e160803c0800f53018538800a1bd08c003c080ace1004e8484945eb74c00062a0ef8000a0803c290004448054080046901ed2c802004466c000aaad9180054080119b03f3f0808c08020ab003758803c080871d003a6080720c5caa5000004802806b4fc0002080264b0019e8802808003df0f58c8801a090587d0000148072080e0d7004fc08006080069d053fd4803408006a1004d7c803cd218cc0062,
  0x7737900020560650003a080253d048024803c70dcc400120802ec3000d2080480800e1d013410806eb5c154001e081f6ff00021880160485dc001e0868b00074167d0801d8080f8b300211880020800a3926e5d481964f396800f2ae4e64015608dde8001e12ca940010080818900155480180806db100c7a4803003516c0116080024b2292a080d603a8e4002c08698470001e4803644e51000460307d400061bb6e8005408414e500009080c8082f7310000e0831c055c98001a02863400223944d0038408f31090000188156080012502d8348032031948000c0800d3f43f480800a01b6b40038131114002e0317a0005608005091328748046080e6ef001ab88062080186711f4d480060800bfb003478807208874f900001c802a080fa6d0030208048d6acf000521ccdf40042080597b01303880549918000360,
  0x812341000a34805208000971960e0803ca1af18003608028db01adcc80ec077ccc002202a720004e08003fd0093fc8014081fba700014c807008011830ebcd4809e0203c0000a083260f0007a481c8032acc048208f0d800240823207000850800c0303b8001c0802395003a80801e0883cc900005480180fad0400a2099630001a080bed9009394804e080059f020b00804071358000240ccaf80054092d90001a1fd58400220801e8f000768802a080160f00b13c803803030400cc08012b903d4ec8030081ee1d0000bc82c4080bf3300233c8046087ff9d000168802a08015c100360c80480802ce10199bc802c278354011e4a63d001b205437c000c2d76fc0046080011908001670cbc290044086cdaf000040807008010b10014a080980819a3f00031081060800d8b00c38480f60803af3008b38816a3df5ec000c0806b95005ca4800637d84000be0803fad000b7c802a,
  0x1c824008c16884400c005db24003408007378e5e34804231ca7000380aaa40005408021a10b48d880d8080de9d0009288108862618025001d9e8003625851c000e54e9f0005eda831400060ee8a800245a9d200018080098516b090800208012b30038a480a00800653008c64826a08023a7132e5883561bf824002e0816d2f002010803c0800ad904ac58803808018c1016fb8801009f67800083d55f8000606016400dc112d64001a05e4c000040801c451db548804a0d484c003408000a308001e70798250072170dd8005627b08c002a1169c8010643b9cc0056081a995001d6080c007b3a002fa8b1e64008a088bfe1000098800a143b5c00b4080082701de44800808004c100afb4825245d6d80078081c36900009880420786a40034080091d0028d4809608020ff014520803c0800a6769c2288092,
  0x5d7440096086dc0d000108802008000c5080036d022859004608006cd00bff48206080003b08003d70441d1037c27bc58003209e9bc0052080283f00981080260f931c00160b7498009e021a34001e3800002af6d38c03a040d3400480807de9000474800ca4e44c002a03d9b000680a78c0002e42c56400fe05ff08012c05dcb000340800a6100d548800c08003f100d590800c0b04a8003008003e508004cd00d999006008099850001f8806e0805fd5003e14800c0687a40322080008307dd60803eb6e21c049808024fb00b9b4803c35753c001608033eb0005d08006081b1010001d4805ad32e70002c0cc208001e08003b372445c80160792900042080090555350c800e08184c9002810800405aee800d203060c000610003cb00469880180faf38002414a480001417e298008210ecfc004444e3e4003a08075b500f2588012,
  0x80b3e10007bc8116130a4800a6080044f50781c806c080035b0081fc800836e00c000ac757e000080801fbb00175080fc0800f470179a8800acc6bf4003c0818af700092480260e9b4000427212ac001c081bb5d0003e4801e0803dab008a18811a0bbc14004a0800aa9003080804c086208f0000488044043fa0008e080179f001884802408022db0065048014080006d04d9cc80c00bf21c01aa080016100c10081f808023e3000bb0814a0801307001ec4803a08001c108002f900a0c900180800815247f68803c41a2a000300ce700000c0b20f80050138248001c0805c0f006cf080140801c4f0009f88006085a12b00004c807c08077d5000a44801218eac0005add83bc00540801511001a34803208016d3041300800405a76800381c65e80028082a1370002888072b3eaf40236080033701b8488012779a8c01b618288800a00800be1003f48800e05516c0004,
  0xb73c000012080011501956c8048081c9330002648024080004903959482240800f0b105c148010080085f0165b4837a080bc23000448804c02a0300170080e87900049080ae2b1fa4006408001bb08003b902ca55003002f36400260807aa5001c60803c080552700ea288016080d23b0004ec80360431d0009c0800089bad038800e0800709133d44801c080011b238a94805a0800d81083df0802a1a6b8c001809666c002a65713800360800bcf009a8c80140807d9f0068cc808808004fd00b0f480f220df10008208037a900537c8008082905700049c800a08013eb011058800c08002cf093c30804e080010f2ecee48324324d2c00080f7e34003096ca94013608000df08005c9026f71000e08005510032a4802e0507a802100800083029b68826c08009a94481c080226135cc00323bdd48000a082ce970000548050080023b00c6ec804c0a3a01f00000c801e15687000920801c73023f0c8114087119d0001548118,
  0x10004fd005f10805403ad88000240e5bc001208003c71196e0804e30dd7400cc04009400240807cf7014f3c806608021e900f5188088166068000e1eb47400349efdb40054080015d08006ad00bb2d0068080f69b0018a4801e080bd5f000250800c0250e8003c08005ab080068300568100125117cc004cab735c0060080037303ef0480180f9234002c0e6a940024060b3c00aea8c568013608278db000444838a0800199080023b055d5900f60db60c00440289e4003a08001333aa9d0801408065ad001b0880045afe4000140b414c7000008802408002f500e1508090029b900018084f7a7000380805208248d1000bf4803e08009c7006b60800c08001a500ba58804e080b46b00421c8006080042503952081420800551022074803208003e505a898801853bbe800067e3e5c007801f4b4004008053990015fc806811ecdc002208e5480008080158f00e3f880f4,
  0x80013d080033b01dbe1000c167718004a37c29402740804e170037bc81f4080175d00108480060816af9001a38800c080042d0ddcc080187de390004c080083305881880b4080db6b005cd0800e08be969000074800a0421e0001a4a5bdc002a02c5e80010080008b0d14d88240099c1800c61a9274002609b960003a49275c001a080010f08002930c75290004081f2dd0000908240080037738df30800603a85400c89f725c00180d184c003a0800e21602550808033e870012408056ff00d008800c081d0ff000990800e2c4bb400060b593a1000008801e0800b47006a0c800408085a901068c80f208012972c77c08030123be0005429550801d80802e1f000828800803c5980624080018504ec70804c080002908001df06a429005a080014b5588048008082c3db000a4c800a17f7c0000c0810b5f000348803c3475b000300990f00078080030114dae0801a01bd6c005e,
  0x21210005408406310003a880d210176c00140628fc001e0e53a0001c08016a900f0788030080a83b0009188014081889f0001608048090e437000050802808001c10eda80803c08003fd01add880a4063f40008808013490397b0816a08016f904db4c823832993400fe0c2e100018080004f204440803c19761800f0080335b0883b8800408018f50341a0803c23bc6800aa080025f08003fd01d23d033c08011590085fc8054080e831002e0c802208002dd01d0d0802408002090866888026d03ea4004608009e3009d5080120800fa300120c802c04ed64006a0800175016bc080140294280040080276d02e6688026080260f000b5c804e0801fa502323080582aea000168080042715fff08002080017f0a2c74801c0817aeb0000e4802c0847f93000034801c08002f9007314805416ba140038a30a8400462970c0010808122750019b080c6245e44014a0802d890576f080380800eef02cc6080a0,
  0x303f800180894f802a076a188004610ba44006c083c4c0018080618b0278ac805044b7bc002e0802065003be88282cee10400f0080078b046e24829c0802359032fec803617972000300844815000500800a0b7cb4002a08001c12d3738800c080521902ec80801e08909c100002480440800071050254801008053410033fc80140805d31000b5c804c080606b00053480ce0801c2b028dc08018145c70004e01e29c02bc0800c9500a38c802a08001670bd8e880d85ddba8006e08004e101e85c809012f1dc0060020224008a5e961800280a5198001e08021f100e7fc80060802bf9042ab080425562fc004e0e69d000140801f490926d8800c0800107018bf08004b9a85801f4080fa13000c40818c085cbbd000028812622a2c400be0801c4f01dd608032080da290001948166193d70006e08012c1059e1c813c080463d02c5448174080006b3e42ac8012,
  0x91cdeb00002480361ba7a000260803b23000dfc80180204d4004c080395b00111c80e6579040003608006230046e480c60803f0b020c1880a801f79801f20801069013d5c81da0803e050070a080160803a13001adc801802933400420801feb000900801808532f3000330800c3763380048085bb97000048803c029670033e080102b00112c801017a93c001eb97a9800020804f67010b1c802a0800a674a4280804e568dbc00581a3bec002c03a954002808070ab00051c800c080127900705c802c08196b70001c4804808008bf4fe23c850808085a300033c80060800be9094290800e080b03f0005d48028081d31100009c803c08021fb00a314800c3195fc00f208027ef005d108060083efc9000070800c08015d70747e880280801f39001518800e80e7bc0004080d5c700771c8060080073700f4a4800e04ec8800541a6cc000840800949001b3880ea080540d01abfc803408002a1039b34804a,
  0x2852c001e0772f000640801d69002598802408008f9007380800660f174003884eb6c007808116ab0002bc80360801b550025288196024f5403f60e96d0005407531800180c70c800380800059090cc88018082e2190001e880160260c400bcb00b0c006a08012730079208018535bf00002080154907402480280800a3d91da54800e080a6ab001c00809008005d59fc2e08132284b940096022bb0001004e03000380800295010f40800c0806f2f0003f8804e47b8dc007608000e30904e0801a0de3ec001e080109100e9b08060080017b04ec5080582b9ec003a2080098906ef4c82f428a88c00420588900026372d94009a0802a9d07fdd0806e66cfa4000608e1d8001e084c82b00011c801801a684001e024380002e8a8fdc000e08005a7033ae880349d64a00012080092f15b9ac81a0080fe7b002f9c8118,
  0x800b23015cc080320804e2b031de4800427939c003808005fb005ce4800a062d90006c01ca5800a2065964002a086945700012082820828cc3000b948054405c6c002c0a183c007008003b301a72480b050d55c00120807faf010228801e05921c001e1ee000007c4319e8006e08003058bf36481982d7364044a080c3bf000148804612873c0068080692f0096948034085decf000174801a080121f2f0210803a09498130000248006086fd8b00003080240800e3b008778805a0800977006b1c8026050218006408850270001208066152bec000c0829de300054c809208022f7041c38800a11ef8c0006195cd8006e08005110b20b480909440cc01b408015651e9b0482060802e970065a88016080010fa8f72c80f608003df028230800c03c5880024080f1ed001290800e080006d080078b02b2050048119444011e080103f00949881f401c70000340803029000d6880e6,
  0x8001cd080075100c93d002a08007550af32080260439640006037828002404a600001c0800199022bd8806e081b27d00199c803608006f702408083a01712400018080023b0d323080082b9100001099cf60003e08029e302885c80c6080052f00305880f401e2700066580f4400320800097d95f40807e084f1c00360801169006f8882b804d28801f2158684001601dbc800484d3268003c0803b39000750805083df70000a08051cb02685c800602925000b609d7b6300001480b4080191b12ac6481980f8be40034081093300189c803e01e1a8005a0800b2d391954822e08002ab03e378808401cb5000122697c4000a0d37e80054080473900c57080180aa100001e080059302c1cc81640ffcac01f28a43b801a2082908300030c800c103224009c08e01e90000248014080128f115c84800a0617e8007e0800a9948e4248006,
  0xe98ec0024080103d001284801e2401f8003c09d350005008005270813d080a20b0bac0048085ca19000034806408005cf0192b480560805fcf013858801608001a3080042700c87d00c8063134011e080044901d850806805da6002b8091a50f000010801008d57000180800829454c208024085436d0000d88044036cb0007008021850270f08086081534300068c801608219eb0008e880c60fc7a400cc0829b630000fc81861b81d801100800557009c288198080b2f900ace8801240fa9c0046080009501f428802c687df000060806983000424800a08013693a9350802a080015d0a7c6480aa5687c800700932b8009608054400c60fdb90026a080017b48c02480180803f3b02a4bc802c080b4c100476c801e080102b050eb8801808008211d0bb88118023ad8024c189fc0001e03fad40068a41c64006c080035908005c900db65000c02f764000a3c4950019e,
  0x55b8e800602c13d800cc08003350dec00802a080722f00054c842c0808ebd001bcc80260803a1f00318880721b53bc000608022e5002698806663d09c00760574e000b60800d1f61e3d4808a08003290136a0801214180c000a4f4bc8001a0211cc003007666400060d4ea800240205c00010098b20004e0800fe9016c8c801a20a5b0009a0800dff0057fc80143a013c00be0800e5708fe68800e08476c00e8080017b222a7482ea1a1b480058021eb8002a08002a5006414802a0800b9b23f5e0809616b48c00ba08006cd1a3ac0806e08698e70000f4814e080052f021d38808c08211df000970803008013430574908054080014b00c54880c616b2e4021a16e5b80014266ec0005438bb28000a0800c7393d50c800808000df080051b02b8bd003008026c9000d3481f20801e070400d0802a08006ad00328c80dc082f51300065480a8084b1d50002dc8024,
  0x4069c003405d42c024e8cb3280132077894023e082e73f00010880da0803e6300115480c416eccc00180801f7b009dec807e103f200018080254b00e8b080060800b3f03303c8036097b5cd0000188056082893f00012480060800a7f023a4080040800aed085428801a03463c00ee080175d099eb8806647e41c001a08004eb00336880180802d070005a880221d5df400ec196214007e01f720005e08010f10028bc81aabd80d0005008000e912769081e41b130800e00816ec5001aa883e22b773c003e107338002e0832fc50009248018080151700176480560800409030430802a1c3fc4002808003778f6f3480a808151db0000b48044080004309e4648072080158f00c310801e16c444008e080907300bbc8806008000530630d8802a08008db14511c809e08010e7001748800c08025bd001f3080b2088fff300003c838c23f73400420710900006137aa40016,
  0x8000c13a7fdc8012608a48000c080098903cb40802a080468b02df54803c0800449109df4802488e444003c080405d002f34801825d3040002a7fc800030080752500926080120819cb50000dc801821ccd4001c0572f4000608012b9025758806008007c3045288801207e834000608002c5025ba8802a0225240062053a8000f667574c039c08eeec002e08004eb102300850008131b3000100802e0800043080015b086395001e7719d8000c13f2f000063eb1340092469de0002e0803ea100281480365d820800063130bc00080801b91103f34802a81666800520819a4d0003b48020d3fa2400100804a8f0005dc805a081f3e50000f08014080013703cf28801c080139309e8508018d802a0000608035e7002a8480249e0e5c004a1338b8001e0806713000614808808001a50a728c8006080fde500096080120805dd700999c804203cf180026,
  0x1acd000a80800623198de0800c080013d0618488048089a9a9000018801408008e104cb708024026b880084c90c80004c0810811001c088002038a7c001e09dfa800460800f59037adc80121d3478000e081c70b00117480701e03e4002414f424001408008a50270c48040b5be940036080103d028f2080142320e8015a080109d1ba1dc814a4097100450b53e9002f008009230315b0803c081b09d001a18800c08020e3116c20802401d138002e08056ad006954800602ed10000e08100e1000e6c804008002ef765774800c080786d00387c800e08002a11469e0804c023b68005a080016f080051b025ced003099984c002c083058f000304804208096c1003218804608007db206754802a063df8000e0802a6d00055c805a09e3dc300000880b40801aa705c00083420872dab00002c82dc01e424039c0800f4d254c44801e02fb10001008000350800167163f51003e08caec001c,
  0xb133c002608003df005d88800a08049df0094148018052674000208000133cf6808064080008b03a4e8804e0801b590da604817456570403b6491528000475b640000cc0e56800020a001c006a0824499000150801aa5b8f40006080580f001630800a0800c77002274806c08021c10064448006080189b0011888060080dfab00034880140847dfd000190806c0801c13002bd880be080019900fffc80180800f6b00255c801a026f68007e08133010000f4805a080033b2e124880424fc66c00cc08017d508425480d2298d9800a658634400140fe3bc0052084d6e7000330843a08025430028048342080006d0894e8805e3e7f8400563a1db0001008000c7080028107e3f10056080073776735c80821f824000080646f0005e080040709c87c8048078414000e08053450036b880400800071080058f0449290012080002b07577480141070d4002808001c127234c80c802a38c0016,
  0x9d15d4004e0b2ab8001a0800251009244801c0801051109c74801e055ad001100530f0004c626ad8017008013d9006a78805a0805c7d00088c8052080042d0565e0801481b9d8001e0998cc00ae653de0001c0eae88003c08010f1003090800629a60c006887bce4000c084643900005c81c0178c8c0228a1103c037409a38400360801c450b3098801c08000fb0c62a0808a080080f00786c80020800277012b38800a09eafc0032085bcf1000050802a02f8cc008808002e3080039701080d014c080359b00305c80700801b4f0bf13c800c08001910800761011b1500300804789000354804402b82c003c56ea14005a091116900002880543737600058082c26f00015080fcca51380012ce78c400380820f83000fc48018751ab4001e08516b3000338830c08018df00ad608244d75db800260800935004114801e083a35100005080ac081e637000be88012,
  0x9549310000308042080457700b76c80d20804aef0148c8801a080a83b00a804801005f76c0036301d88004e17facc004209636cd000018801e25152c003e0dee90005808001fd009ae0801e0801fff004c1480020805afb000e60801e0801ecb004c54805208177e900204080c608000bf061044800c08024f500bed4804e28e600011a95a4ec001408997ab00004481b60f48f8021608006d906ebb481f20800f4d10377880600800d8b0eb448817402288000044ce858001e08297830000cc809208001c90b89e880cc032a8000300261a000340803a2b015ee8803c080002f1bf0c0804208109db000294803c080100300d944801e0837fa3000078800c08036e30119708078080005308005bf02be0100140801c191bf8a880d8aa0c18000a0b691c0078025a3400240800aab3ba5f48132080164f00a848810257182404444ba01400e0042574000608000e90240e0801e0935fe30000148028,
  0x5d40400180546ac00ca08011a7000e8880d201d664008cd7f12c000c0624340136080042d00370880320ae83c0186080739f003e18817e0dac7c003808004eb389a148034057e9400c643eb58001808001750738d8808c9419800010080007106f36080660812b7b00018c80420840aa7000210802a6fa98c001e03e58000680801357000bb080babcb1b400640812c25000294803208001c1030a70817e08001c90a0464801e08000c75822b88152080114700dc64801c09c00c002c0d89d4000a0337b0002a1fc80c0054119574004a081943b000400800c27c698001e1a8c94004e0984e83000010805808009fd0027608030082d079000600802423161800b408003c74abbf08350080035b01601081fe0801b0502940480a20822645000970802219a3f4002438a99c0042080472300456080200808b93012ee0800c846578001c,
  0x83ff5f00015080c80801835003bc080c00373c000040800e7101528880ec0c3320001c0803e77000af880320807de90002748016080011b162768801e0817a4003c02a954005c0805323000f94801e0344b001200806641001c708184080005904e4388038080016100e2e880e408022ed00149080de16171c0010080055d011544803c17c334003208006fd238fe8803a080103f001fd4806879bf34000a07bf600050426740001660978c0018080114511591480660d3f6800500800b6541c46886d80800b3f04a158808408008f90054408046080586f0022d48026080085301215880160807655002a54803608008bd0ed450801add19d4009008000112bc98480280800c3124a4948036030b4000120fb1e40018130f44004e783090008a0809a750007bc801e080007f02ee00807a08101110037ac801c08000c7080011532da5d000c08003a100f7d4809c0800f31026fc4801a4c8a70005a,
  0x8007bbb04158801c2d29d000ba66675c0092292e9800b80802cdb0035b8803803bcd8009c081a7850008c08046080025f0177b480a408057010250dc805408026b3007924817408000a308000ad05396d02be080751f000da0822e6769fc000c080012500d4d4802e1530f0000608002e31a3f1c800e080007f08002f508b419002e080006508000ad05b8550024037dac00480801cb5008e2c8012081ca8d0002d080a80801ec500b4c0803c0815161002a18809216738400364a7b1802ca0808ec700160c808409a004002e040ec0000c051ca8001a755a04000453d714003e0802849000a30802208001fd00d8248048080004308000676a325500540212f4001808016d3015bc480b408e4dc01e601a4300102080207700e814818208000e908000fb439e99004201a2c400240808ddf000a6480828de5c8007808048190026e88030024168000e048064006a35fcb800b001e23801e4,
  0x600648000603861c000e0936d270000108082080147100207c80180a1f1c003c080051107baec800c1184c40020115144001202159800fa080254b0026ac801e086e641000078803c08004071a3c40811ac9e97c02cc615c7c016c080144d234a44802608828b3000050800a04db5c000e080154300106080422114d4000c080004303babc80b20801a6902f3a0805014ff000012081fccd000ca48046038790001e09cec4d00000c806e08021950021688004034410010e4fcd34038626fb780046a3a484000808008f90122748006080036d0067a0801608021f102f724811656df68002e09bfc400145d6b7400280831c5d0002ac800e8aac58001e08005cb0267bc80ca8a0a9800680800a6701b8a881ea179afc00f0024534003808011c300583480be0801a6b02c44880a20801639001404801294bc900032086eeeb0000648072,
  0xbf3dc80012080215b07a74c801c42420c0078083bc2d0000cc80980942f630000148016734190002a22f824005a45a878001e157e0c003c37c98c00f86bd584019c08102790050ac81400801d7d057f7480e20804f630016088002277ea4001208004450de9e0800423d46800c60800823004044815c041eec01700ddd7c00a0080011902846482dc083f03b0001a48002080118d00668880101c6638004208040db0400bc80140ad1ac004208044a10010b880120800dbd002fd480360a77cd5000008801619bb0400063bc5e0002608018fd00628c803c080017b00ac3c813c423c0c00367b4188030826fa68014e0800fbb4fb51c807409565400be0804273000c188024797ca00078080006b080024b03f9310026856a540024c1f564004273fe380030026b7800ca1cdd9c0086595468003001e0f80340,
  0x3144f0004202c484004e2af5700084081a66300025880e4080009508002e701dd01003c080061f008a788060080944f00fc18801e1656e4004208003a901f8d8802a0800d698391248020080010700dbbc8064081f5550006b48026064e20006008022b7018c2085020800d2b007b84816802c664006c0ec904002c081563d000a4c8124641f9400d808002cf0279848020110204000c2fcd2c0094080028700bd0c80aa26e190005202e62c00aa080122b035b78807e0807f43002044801804b8e40004041124000c7e615c004e080014b019950802008005f34939f0801247df64002894145400140a73cc00060da168001201c16c004c080107938612480ce2c7e90041a030c4401622358b8013008008210ac81880201ec42800060523b4003c0265840004080b48b004584803006623400a811a60c0002,
  0x892ad800285998680002950264002e080716900af688018080238f0007388012455e5c008a0802b330006f0806e2043040018081c62d000b6c85561c4a18001e20c7b400740801609007084805a042dc0004203109c0004092fe9500000c806e1392e8007e02b714001805de5c00404015d40084080143b0fc33c80181a6e8c0012b30df000021dbbc400b41f993c00181e820c01f804b20c004603e5c80030080076d03a278801e080102b074964806e029a40008a1471e400640459b4001e0807e2f0015a88048914cb800d20489cc007a0802e7f00a880803c0810873000158800c0804fa9004670801e02fc54009a08000a3017b808048d28610000802a2e00004080bd1d0005b88066087fead000024807e08001cd08003590219310054080063d0165d8801290501c001e09cc7f5000018800c,
  0xc2e5000444aed18001e72994400640842c8f00030c808455110c000811e504004808001c949ca7480420232e8002a16b37c00180e774c00a00800199014844807e0f9ee8005008000dfb61d18808ac3cde400700800025080003b508b25002c02f17c001c3330fc0026080056500b9c8805a08274a5000064813039af2c00e00802ddf008fcc80525208f0000e04bf940024026c8c000c0800a9f323ef4819610c3980360a9018801e8277dd8007208005770057a48024399c5c0034080017b08002f50127ed0002336220001c080015d0f77b880069579fc002408007b5002f4c80560815a51000398800c0c3c70000a77b3ec00bc02fecc000a0801b47137310809808021fb000e008012080068501552c801c080adcb0012e4801a2816b0002408004816fcdb8802a1dc9ec006a08003d1daf4008140282880000c,
  0x8b3755000030800e15e4bc00423192b0001cc3bad8000208a8b4000a08017a50010208018080078d00d290803206cfc40006081a9f90001008042080052900e27c800c67284400281c6404000207ff1000a67471740080080af990074ec80dc0800f2501d8ec81820804393005108801808022210b649880520800abd00198c805a082b0ab000780800208137e700013c8316080077900fbd0802402eae8004a770a34005a04604000d0100001f07d820821eb4d094003a080017b4704f0800e08db38b0000348036020728007e686644004c076d04003c0800035639714803008b65c700009c8036082cff50008d080080800043044c00801c0811b310001c880f6080013302249480d208002f9588df8813a046c3400180834de900016c8084135764004e44351000485cede0006a04ecb4002607c6c00178b8e6f000b41560d8024c,
  0x80008b1a2fe080621684040070086fb5700009c80060800125c0e310800231765400161bbdc0001e424d94003c01a8a4002408005cf3b793c801e05ce68016208008710721a480724933200032701324002208038530057d8806002080804ca0267d4007c0812d2d0001d4810e48b4900048080c7fd0021c08050604fa0008208017c92b3dc4808c6ab6d4003408030850020dc802408001cd0144cc807408013f30023bc80100805f270005dc80080805fe700027480ac080097100d854803c080188f00a26c803eb7c8f0000c15e9c8001805d488000433d86001a447f3580006135cb40014251914002a0800493021430801e2f10ac007825eb440070080134501080c801a060cd0009c1879880036080044f0164ec80480824fbb0000648004020d9c00b0137a7c02e6093228100001883680abd780064,
  0x3a8b80058b035f8006e211e14004002d2c4006c9930540066080454102c298801271343c009e0801bf7051a28807c0800935003960828a96dfdc02d011120c001c04c4dc0012080e1fd00015080061b7a7c0030080546d0044dc800608024b5000678803608001df08003c701abed000209c315f000008804003f8e8000c08267530000f080c8080006114e24080584a0a300024d3fb1800384817c8008e51678c00480805723000abc80cc0802e0100168c803808018c11265e4803c220e2c0004027da4001479cfdc007208000e501b4e8803a283d7c01d00b90bd7000004800a08019ed010dd08014080127305bd68813216db7c058e0801421000c8880e40800a7b597b808018080002f0a3f3080182970a000160802329002c4c80180acbb2f00000c804e0800313012768800c080161b018cf0805004e130001c08044170241c88008032b180004,
  0x95489c002a02bf48002808003736b9dd88008123f080070032118005008005990800833002a59006c021580001e07a8c4000606fc28015c4d39800318080010d010d30837e081aec9000eb4810e08038d701f058807008030cb00ade880e40805c05020f10800c0801fa5005a78800c1e61e000146887c8000a05e7dc006c0800e270419c48084080629b013fd4802402985c00200804919000eec8004080872f000e048008083a3c300032c807008002a50aaf9481082c547c002a0803c4f00d02080440801039001cd880060801231001564806a15d03800a86f5a780104080164521de208054cd920801ec08003df284e6084de0801bd70777cc806c08007b502e0bc800c0cf3b4003ccb18940068080affd0049dc804008083d70002c4803e0800443008890801203e98c000c0800a67001f0480643ee37400960800e17036600803208b66400180800c5b4341ec8042,
  0x1aff6000840800c5f005a288016080130702ea4c863806fb54001c198c54003e23c3d8002249701c000e4504d80046080062b00ec64800808013ed009574801e4f4110000a0e417400800802ccb0005d48048080021d00dfac8066106f60003408005110047888074305390009620051c003408086a500906c8002230f9800d60800b6f00e67c801e080069d0786f0808c02f3680010081d8a90007c8800e08000d314fad48052080d26100223880181ec8e8001410ef40006c0ed39800100842a5700028881260823d8300015c86a40811fe300029c813602bf6800249b05800054080417704ad18801a08018d1002384811408001191bae14803a0809b77000b58802408153af0000c080206afb80006408004270b3bc8802008003c7386338800c0803e77028720804c0801f51003b888008506e88001008021b3000a688032756c4c001008048070353048044,
  0x8004d50031f480ac08007c901ac7c800601e3480012020d24000e178468002a1af38c0012066310008e08054a90003e4802c0dc0ac00229f5fe80008080023b02ed388004080006508001c12f1d81001408040df05b408809605d6ac004c080139f0fc774802a0800727010d40804ea8a23c0200080f077000284820a08009eb031c1084b6ddd844007c089b18300006c80240800185011b5c80360800ae500766880120801df50574d4803c083fa6d0003e48038080432700af6c802847291400020800e3b0156f88078bf6828001601f83c0024080045d052374800c03663c001ea109a00044080386f0004488016080b8a5001cd48012d49f280024080012597b9c0804e08034450026dc800c080477d003474806207acf8000a2e21d40042080757700027080020801a870e522c80221eed4801520eef9c00a2224b000004037f08001e44cdcc006e,
  0x811e3d000c2c802407d90c007c0800f7f00168c801a0800655004e6880d004a1d80044080013d0668f080522e8f6c01a0122ddc01720803631001728805608001e7085a2c823403797c00401c9c2c00bc08001f3409f0c803a1488a800061a99340006080195b007170803208032f9031c548016080292102ab4080083c5a50001e0415dc008e0a5228003808020fb01e5088052080025f26af84835465481c002a080124101b078817c06823000d0080046919899081d40801da5000bb880080800b2312fc6880100801a4d002e0880120ae2ac001a08003fd05fe00800c34a828001e084d9a1000154800c08012d10486a4804e0800fa1006c98801c08004d500b1c080180433b00006041f04002c0c80a40058080007108000ef08c51500aa08b058d00002887001183f8001a09e014008801cbb40062080082900a7208010080ff4d000600801813f7d00032,
  0x80035b0800641006079002cc8a770003c228d18004e08032d100143c804608002cf059d3080443171b8011208006c501cadc80c80b92f403fa0800779001e0080bc08075a700306880066fc35c0064080085100c084803c080238f0007148006144e7000020812a730006bc80060800067080008302956100a208074fb000ab48096516cb0000c0425f80076080585d000f3c802ac4d3e8013408007730055f0819c08dd4bf0000488048080177704b9a880682583f8002208005cf016b54801208071cb01b7b0804ac8b37c00600807d4d00303480043cb364000617bb7800080800ad90082d8809008020770009b881d808008f533fdf88054080249b02d900839208003fd09031481aa4e9b68000c4c135000a0080026bcdb270800e20bd74006a080003508001cd46a641005a0800a1f022ca4803208029bf01a518800a0800161080033500c42d009002d57c001a080095f3785c0809a08006650024b48038080f17500042480a8,
  0x806a3d008674805207c2c0001a0801a2f0737fc80182dd74400760801f75008d908078080021d032a00800c112488000225acfc008a0800c770746f0802e0802ce901f50c804802484c00b42ad10400ea0800be9002c28800e080139f17da9c80420ebe980030081740700044880d8afeba802700a211803848a62b00016301674003008105e900144c806c08005cb03a32c804a37473800280d6398000e080020b01743480100808b0900302481e6b8524000aa64355c000a0802ba90c59b8803c080009508001670475e1000e08006d90023fc8004743dcc00eac03108001a0800fd9048b3c80820800649004a708126080166d0020c480b00801b73001b4c802a0270100034080043f049488808c03f1d00058080582d000780801208000b502a39c801a01f8080040068fb80110081565b001c48808e0801073432f54805aaffab8006c81b0a0015c,
  0x800313161304801e65cc2800cc083f04700012081080b57d000fe080009d04832c80fc0b2f7c006003bd4401900802afb005f64846a0274e8000a0801b050259a4802a080b3cb00120080380802605047e70804c3c95e800420d86e4001406773c002806ce1c001e080fc6d0021c0800808162d900067080f4080356f00d7b8801433056000c001be600036080163900581c800a302ee000560803d6f0013ac807c08004cd00342c8042080332f0006d88068b756f800dc080062f05a3308060b06cd0004e8e683c008c0813feb0008b48028080609d00cd4480024cdfa80022112854000208005ab2bf160800c054dd800100302e800cc08022b7009390805c08000b31045a8800604289c005a0800ae7102fe884e40801085012a50817a080042719097480144bcf44009a0800071059b80800e04b674001e03e488008408004070074e0801e,
  0x802d9d006f30803c080006705fda8801acac184008e04db980188081c283000b98824408000470880b0804e0800b890de9cc80140f8d04004608003351cf980808c029798004008002e7008fb881e6080022d0df5fc8152080179f00f908801e03227c00066b621000369a2134002a08004bd0eafb080780823f99000280801cd0c7b8003e08000b5a2fb0c806408033a1000f3c80500346fc000a080a699004dd080140800c953829a8805204dafc007e08009efd414c8800e1563f40016080a7c90002408090080fe930007e080ce346d0c06ca13f9b0005c9449c80006080075700922c8022ce3d78002408035710592e0806e08103910002448192080d099002ce08012080396b00062c80120794180028290868003c0800eb10783f0800c080254f0b443880540803457007770803008000670c7d10804201d1e40050080858701573c801608007613517e080260ae50c0070,
  0x80002f08002831ea2a90176080094d00863c804008001af08004d500a1c50014026d4400f6280d08004c080002908000830c300100a214a86400d40819f2100018480e408004bd0055e4804e057a30001c19e37800d404c8b000544cfb28004e080727f000c14803008035b705e45c803413e8640012cdafa000120c1b84008408da5a300003c8032021d9000160806b0500e6ac803c080024108002b300696d0060080265300261c8078080019101194c805025575406e208007c9bded1880263a378c007c02c964002408028db069ef480180a24a5900000c8062602728000c0262c00066366ea4003a0801d21041b8080665f4ffc0038118334001235272000f408039ef05590880245d33f000420afa94001e08048970054f080120827e410001d4808001a93c009a04da1800b408000c1205c5080320800cc700302c803c080618b0045ac80120909b000a0,
  0x80534100787080480800043080055708b421000a50373c002c08007550cf0ec8036024c88000cbe5af0005a0803ec502ff6c8028080005908002e30ac0bd003608000e9080035b013d41001a08000b3068f74802a0800c411a09f8808e08008dd1ccd7c80620800b93001cb8802e083a3ff000624800c0801139000fb48030080041b056364824808388af00007c82286870140010023fdc002c0805c87000dc48036080071f00e54080b82d1350007808051970025e0809c0513a8001a080c42d0004fc80060e26580066c99d640042c58268003608005db005144801e5345f001684545e0009408003774aab288138086a4800a8096258004a0a0fe4000a036810007e03c4ec00120867300002092fb95000014804e0d83d00054155e8800460816c910000e480840f9fe400803a9694001c08399970005dc80180252e400600250bc02b40809355006d648076,
  0x8087cb00339880f4cdb000000808d0a05000050809a6df1c4005408466e100048c807208020b90222f0806687cb4c0042080091d001c208012084eac90003cc8002080052f0328e8807806b28800047c83c000429c831c002606f070000408012d10149588032080156b0013cc80c008000a311d694805e0800a211539d881220801d21000e148042081b775000680840c080165509e4a880623797d4002e08000a308001250d56a9004239de9c00540800bb70013a4801e080038f012360801a08039dd02ca4c80222a31080078080385f000c1880600815bdb0008e8802c0802239011ae08012080215b12edac801e0469000006080351d000544800a493aa0002a200904003e08003b30787f0813602b74c0030080010d201804800c08010a500cdec802608013870015e080f015130000d62b074c01b24ea1f0000a080531500066c81c2083d5bb000408838a2cccf400381aca5c0012,
  0x13d128002e08018b301d1cc807e0800e7d03099081b8179de000f037174000b2080063d00dd34830824f4c4007c08004811c7b4481aa0804adb00138080a433e4f800580800259dbe3b88032376edc002a08953fb00007080421ade14001e1741900070080411500393080906b259000127bdfd40026080774b010d60801c162e28001a407a8c008a0805b4b0018e080700800905007d40806e343bac020872873c004405c2dc00120800277a25dc8806c43d71000100c62d0001a10b38c00040800f7f29a474805008185e10005bc80768f46d8024e080374f0019c480c006340404744b57dc00541d6534000a0803cf7002088802a3cb52c001e08000ef080021d074299000c08024cb0af980802a0800a751b831c8032d423e800223545c400360df7e8001a0c6ed4008e0bc77800d20df6ec009e,
  0x183a7800040ad13000f208d48e5000014802808160250003fc80e608bab00016172f44001e080443b004818808c081ae31000e30801cb33aa8000c0800191231780800810000133c5b90803608009fd001a0c80ea035170000c08099910003e880ca085c74300009c8012867ae0003642303c00ae0e5428005408003970169b0814a055d04000694641001140803c1f02c6b8803801c5e8007208003a901d3b48060080189b0048bc81fc08006530122ac8158051ebc0208080374904ecfc807a0800abd0842088118097f161000018811c1f640000226653c400142b79b4003c082e3a5000374801c39042c00200802225000b7480460800277017b08801222160400261989e8009007f4a8000a129e1c006e080004f0320f8801e34b724000c080042508005150062a5004c4323e4003c10000656bc9ac80a4093a3c0022b75b6800e0,
  0xc5b500000208001b1058c3c800a0801b550027d8803c0d40d000180590400014022f4800ea0805e2b00575c8022080004f539a008080080003b080006527bf0100187f91b00040081d11d000630802408004ff7d51e8806207bd3c0010211e3c0054067f2c01200800097025d6481ee3351a000d00802f0b00144080c01545c002ac080bcd5000fd8803c0844d850003f0800c08000b308e968801e080038b00882c803e08230e90006a0802a0a870400828f38f800087bebb8009608004ff0209d4801e7d7830001e022274006408004fd0b580c8014025f64008a08d4f00054b107e800540df9c0001831c870003c0813f2b0000f8801c08002e3122fa080183aa3d000260abb5c0060080032b058cac80f408010f3003a2c800808061930026d4805209ded8037808228c700043880a4080a83700149080605e817000be0350ac02de,
  0x2de1800a80802ce10008488414061bd00012586054000a8f42e800780d9b780008080288100a6b8801e16bfac001e4a2540003402fa780066026574000e0800ab50a2bf0802e02f93400260802a8b000568801c0800f9504dc10806c5799d8001e08006fb2cac248014080101f39b5f4800c04568c004e08914710000208048080000d1e8c508070080013303b250821e154eac07120801e6d0457b0805a0a9fbe100000c8024134f3400de09d4d1b00001880563247940006080b01500176080040804e370008b8805685eff4005404d564000c080179b00521c805e038f7000240800d55013e48800c1bcd50005a08018370807cc801e0804d6500e3a0802617668c001808003cb05f02c8004081092b0027e480200801d630029cc80120800e7d006e988010080030519aa48810a0800d03026b2483ea10000477118b08210026750013808bef9700002081f0,
  0x9852d8022e080018500ae0c81a60800c8900a280822e0378f4004064047c00060817e570003188014174a10001e490cf4004229a730002e01af040068080394101b95c801201cd200030080009d14aa00801c080002f080037118022900322e90e400520f21c0004e080036d29ff9481380800b47013a4c803c0800281202704800e14b5a0003092a8c0000608b917d00003480460817f51001b488236083209300058481cc3ab93c006208045d900236081ce0830d610008cc81de08007790e9e38806c080371b00069081226095140030080a3fd00037c8024081b4f100077c8012080026909fbe080100828a8d000c00800e08bea8300002c8010080004f2bedec802c91a61400420822ca50002c8804644b80c00ba08001c103dd58800602691c003c01c584000203afa0001c080062f089aa8809808006bb30026880880800bb90080b880f603af14009e0801c8b001ac0812c,
  0x2fb1b800080800a213450f88058100c68003e080048b01255c80220801181001758806c08000650b57a0808408072d70006a8801808053e901630880209e031800ca0800e3b7099a4803e080a3c7002d8880880800443080044900d8190048080042708004a9006709000c0800d8b0028e080060800f4d091a64802c08006f1014584831c0800c77005b2c8206d9c23800b40800fb300583080ea620bdc03220b5c08006e45eca400540812f2b0020ec80461d2cc8003608012b9000d2c8008023d5c003c080844f0034e4800a334aa000120805cbd00036c8006366810001208016bd034eb48078080217d00f9b4802608022e103e170801c0805a1f014e98805a2e94ac00d20dc38000200206c0000a07ee64002057a0ac001227819800465bfaf4003c10000c72592fc805408000f1080050903b1fd01280924703000014801208039a7000638804008003a91333f88050083228007e080715f00b0d48232,
  0x80038b010078801c0867e110000f0802608003ad10df54804c08001a30c186c80307519ec005608007bb0126e081d2d9395c04ac0802fe70027c481920805ea5004340800c080051b0c86488018055a08005e080020b0800565010c450006297e700018080006b5d018080124c47e40036080ee630003f0801a08003df0281cc801cbde04c0068927e0c015c082b171000d0c8004086396d0001ec803645de48005a089e23d000084801e5336b8004808000a30193988080080127d002ee8800c06dc90003002efd0005202a684006208013570176f8806a7b057c007e05be780002080004f080023309d62500820800c2f0046b08096080035f005b8c81c408030d100097c80d0d382c4016a0800565006e08848c08058bd0161308138080049d0163a0800a080009508006d301ffa5009006915c0060081b36b000b0480680801b25036d3480120b5cb8000c07e8200036080025101a354803c2b873c0022,
  0x806a75000750802a23c2ec00480800239063dd480de111a50001802cb80010e12498c0122031d60000c848618003442c060001408010b1102d48801e08002dd041fcc806c080887b0056cc80c0080349700077c801616fde8002c0800bfb0492e0802a080793f0096dc803cb57b240016082abdd00049880060a53540054a0157401b808006b9009a94822e0801d95063ad88022080112d060dd4804a08005fb051cd0800a7d6a24003608009710074d080965e475401e208007550020e084c0bc5020000e098764001e07aca8001c08000e30567908008146680004019dd0000060826ddf000474804e08005ad0585d8800e90da14000a0fb8c8002a04cecc002c1a378c009c081f6f900031c80b8080204701392c803208000d3080038f03c2f1006408082b10023588018080036d1953d880bc08001a5523a0080c606a17400280966bd100000c800e,
  0x1d8f34001208009c70da2d08034bf6e980062197d1c00060800989007c18800a080871d002784807e081770d0000d88036080007f08001fd02190d0048202bb4002c0801a7b00190c805a0813b6b000160802e08006cd0cdf8c8012080161b261d20801e53a57c001a081e9000421de5d4005e027f9001d40a4ef8001208000a3080016f045bdd015e269f080430080072748a998829c0802717082c30807808006850b91e080e4024e18001087ad28000687e40c003608535210003008014080042700ef988004afcbf000180802345000720802014b8e000a608000d302e284807a08314c30000e080a008c22000920805a170004548052082ff6b000078803e08055f30013048016d51e3000140581f800880e1f78000208001a501a5dc80480801d9f020a64801e2612c800d20803821008c44811233df2001b80355d00310080015d0fd35080147095f8004c,
  0x53de0000c0804fff000d5880644064400024194b0800140801d390042b08010089d16f000030801809b8800018090ad71000030801e0801229023964801e2d38e8001e01d6c400600282240006080550d007d7080080e83400034080041908004a3005a1900186dd1d80042168e1c00742eb88c001c080025100adc4803614cdd800300800053044d188068b20208001ca6c050004408007c96b5cd880dc3417f0007208009fd00a8b4804408016d30015d48058080354100120c800e080017f70cac8805408257a5000070800419ff38001e0223140030063d4402780810b79001a5c802aacd968052e0799b4003a0811923002268801e08000890dca4c801a512168009c080051b04597080700800f1712c51080060905f2f0000248042082caa90000c0808a080425500dc2c803c08004c7176f94808a08106550014a0803c0800059092ec8801808004eb0032e88032,
  0x70eb8801a408093c7001980805c18bcc8001204b784002408107e70000f4804208021dd004c5880c604db940028416bd4001e08017e900bdc0801a3d39c40022226d5800240803865012600800e080a4230016dc8076080153718544880080820a2900065880340803f0d000780802655b10c0034080247f03fd2c8020080007f080052f03074d004e08003a1006b308028080003b512160803e080139d00f3148148580494015e08162df000a788118035c28016224a80c017a0805b870003f0837808001f3014a0080180830aaf0003308008090dc3f00004080240b6c40d00000880ae0803623015b5c8010031df4002a08004a92c341880128989440032199ee0000a0800ffb0028d480321b93b8004c0652b000080800043544600801e032234004802f7340046253ba8005008008a519d428820425e4000144080f9b90012288096084fdc056a05aed8012c,
  0x801ef7021d68801276b60c002401cadc003603ed30005608002ab00a13c80460800eb7049ed88012082a631000204800c08050450036cc802698c5f0007024ea3000ba030e94000cb0aabc003008234610006cc81ec5117f40044080013908003a900d035008e08ebc8d00001881b8628828003a081f3250004ec802c2cda64000a0800a9f01ddd8801e048354007e08000c734cec080260d2c2c005e0802c87001ea881b0b35c980356082b98100094481ce080026500aeb0800c4adb7800660b5b2c0022404d78002408098dd0064e08090080235100cc00805a0b532c00421f27f8002c0827b330000708018083c3550002c0806c08019c70023c8800ac2d8dc01040804e5f0249dc805808003a90040a48056080088302899080c408045bb004308802c05cdb0001c08014a100cf1880500f2b780070180000bc6349880623019c4004c080033d022a04859a,
  0x84432900012c800c0ab5ac003216e0500076080007f1fd57480180ff4bc002c08041bd054d04800c080015108001a5015be500720801567004de080060800e59076084807c082ee070002dc80062d13b00008080285b005c0080160802ec3000a1480a83b54c40002033680000c081672700033880460f1a94001e08515e70002a0800c08004fd322cf88164080014b00dfc080966c79c4029402c36c0124095904003e0800a610019488046a59924010a0800ef941025880a00801df5002328800e08019310033648010084de8d0001a4813408003130647ec821408002e300c33c805a08096cb0005288008080a759009488800a1cdab40006080017b0179e880181464d8005a0823597000b64805c08140e90011bc802a38f708003a08000df0aa514802cbe264402760800b9b0222d082340800c11003f8881800801ee302e508810e6e09cc013e90ddf00016080399b0089dc80065079d80048,
  0x801999102cf0800c08005c98d568883c80802195009e98802a04b2cc002a08042e30551808018bb80b0002208002a1080037101c825001203d338005008013df026bd8804e2c5d3c0100080017f03d224802c080008308000e30366350082b5c530006808008f903ff8080840800be948b2b880640800355080052f006031005a3594fc001218772800020804faf0045dc801003c12c009e18cd78002408005ad4a4b9080b8080134f2703c0805a080007108004e1030c0d003c08032cf000a5c807202f070005a25185c004810d87400f6021480005c62600800706876d807b20801885003a6480c6187418004e088ad210000dc8028,
]

theorem S0 : RSFrame.seg 52999879000000 52999879999084 0x410410400110510514114114114100414414414414514104104000110114014014104104504504004004514510400404414110114104100010410510504504410110100114014114510414504510514504500510414004104500400010014404504514510010110104414414100100104114414514114400410414514110411505501154555555055115145155555515555455155545155554515155551555555555555545555154555155545555545554555505545555555555555545554555155555555555555555555555555555155555555455555555555555555155555555554555155555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999878991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52999879000000 52999880000000 52999879999084 0x410410400110510514114114114100414414414414514104104000110114014014104104504504004004514510400404414110114104100010410510504504410110100114014114510414504510514504500510414004104500400010014404504514510010110104414414100100104114414514114400410414514110411505501154555555055115145155555515555455155545155554515155551555555555555545555154555155545555545554555505545555555555555545554555155555555555555555555555555555155555555455555555555555555155555555554555155555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999879 * 1000000 ≤ n → n < 52999880 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999879000000 52999878991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999879 <= b) (hhi : b < 52999880) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999879 52999880 RSData.cov b hb hlo hhi
