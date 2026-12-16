-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999648
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:33.465273+00:00
-- url     : https://prove2.me/submissions/49a38613-6a72-45c5-99a1-ce84b5132b72

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999648. Every even n in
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
  0x854bdb00019c8064084b7750000fc8006080006508000e31111b1005c2b71e8005208002d7005904808a7bc720001401e9f800160801df900084c80620849669000128803042ab58002a03ff74002422e3d400a0038cf4005c0ca10c00760801eef038ef88018422988000c0be0e000081dd97000600865cf900017080660800a57038e6480ea08008cb5a3bf087ec0801549009098802e0435fc000c0866a1f00003c801e062868007a097c38100001c802a0800c73169a6080060801c2b033ff4803c1dfc2c00162923b00038958b8000221b906c002a0ced18005a0586a4001a08004550dcf00802808001df00e97080b6852cd400060b2e28000c2480600052080090722d6c4801e0803e63001ec0800c33cf78005408054a901ed8080680804c8d00e5d0800a08000ef06e73c80080805705016abc80042d5034003608649210001389610,
  0x810c33001310803c08000971cbda880046a5750001808000bfa298a08192558e1c00660800ad9028710804208029d5052f5c803c08001af01c86c8002caf670001613edec00c008049e50014c480384a93a40028080009d22b1a4802c08030df06b5348006081be1b0003208112461d5401f2081d0110000a883300824a33000138807a0800cb541657c820208000e5080014b31824100e408075fb001458809808028bb066ed8802808002ab6c55f8802c02462000521940c400200863d190000c4800a08052db0004f880420807f79005214806e85b878001808014cb0018b88046080011b080023b02c46d00420810c6700013880f00802d4300844880200875d810000288016080568d02400c8002d5e0c80030029198001e01b16c000c7dd3ac005a080018d04ab908094080102116b91880560800529027c4484f2466dc801f00415c8009809dcb8003a6772bc0036080045512d0c8806c080008b603b1080b6,
  0x1078e4001e4cd668007e284204004829568403ee080110b0839108002055d5c001602886000200800239008e60811808000290800373091cb100260810c1900119c838e0803c97001848801a121f1c003c0ea25c008e080038bbc3f408096080015b01ea8c804a0805a5b005600803a3c767400080807e0500143c800c113414002e02b6c8003c3746d000140805cdd001628800608019a90115348018092e94001008baa5500008480320801f91000928802e1bd1f402fa03a12800ce08015bb1ebb2481f80b2ccc025e08035510024b080b4080bf5f004bf8807e080914500574c809a0854185000048800c0839a00002081f5b500014c800a080014b00d00880060812b81003bdc803c6a6dac00020803fe905ec4080305d6820008493b9f80030080059302fd38803c08001e76c8f80802a080468b001964803c0c2d44001e08000b5080015b149e49007c0800a7f7312808038,
  0x7f1b8003608035dd002d6c80aa08001154c3fb882bc08148fd000150800608026c901ef9c8158080b6630018d481060808ad70008e880fc37d19000060bce140098040f9c003c09b193d00001480de080755f000520801e084acf500004c8006080163308c15880a0080bdbb000df8801e08020c506420c8122080b25b001378800c1a3380004037bf0000ce080135d04ab64801e030cc80094068a00006602448c0002387b5000240801dc50bcc9880521c9bfc02fa341d3000e4dd9a78017a1df3c400186bd33c0008022844001e0ab158008a0fabac007209742000de02d194001e0459b800fa2ae49c027c677d0c006e134b60001c086c70d0000a88020080229d038e28800c372e50000c080112d04872880040815ba10001b080a203348c0036547b00003808019ed0ad89080720800821001d84803c,
  0x9916b900000c803e04f5700022080647500fe1c805408000df08001fd025945000c0806b930127a4800608000e508ac00804e08025730112a480740a6e4c01e6080095506ac7080300afcf0000412ae7800b047b2b8023e081ef6b0013d4801e080465d01b6f0800802576000466fd68c00120a1d3000064f119c0054080122b006e1c8024080033524e28c80142a2944000a0802d3b0636a880120800af101922480120296d0010203ede40042080020b03c1f8829c0c781000104d8650007a080d9b500026c805a08038d50478d880a20800239076fc482ce0806317000348806828cfe8016602148c000c08011c5001efc802c080179b016acc8022080f2bd00028880980814275000c9880f00c3298007e02b73c001608002338a0f00805a080008908002e702112d0006080357701c140800643836c001a024400004e46e4c40024080103f00115c8006083dfb70000508004,
  0x71c24800460ee98c017c08010fd00111480ae0c0098003408006b97060b0804460495800240808f2d0004c0802208001a300a2cc802a08321190001c8808047ebf80058081769300061880020800dd301832c8042080e70d003b308010080cf6d006d50806c08054df0076c88012080017f12fc3c801e02d16800bc164aa000ac0800371d245d88390080012500d6c8804401a360004008048cd000360801e080115f269d5480627e91a0007e087428100003480ac08012fd3c6b948012081a771000228801a584dac001e1b2f680004080335b00117080067be31c00384480cc001214e73000dc01f908000c0800097591b40800e0893ec005a0800bb9001370818cabd49801f214e1a4031208267c700061080041ce4c8007e0cde54001208002930bd34880741b39400022083bedf0005c48002080309500939880040804a7d000330801a08738c0058,
  0x7a714000640800eb10014b8802a02f93401f4080dcd50001c4810c082c2c0110b5450c001c15feac00080857f5f0001048022080456100d8a880780949c750000188024032640002a0da52c000608001910304e0805c0801183003a4881081e14f800ba03235c004608002ab0b4438806c0800277056340805c0800cbb1acbd880be080003d0800059147e7d001e08001d3080042500be51006c0800359019ab8807208087c7002844818808009e31bb6a4810208002ef02e10080100800e75283ce08024080004f05cd18801891c248001401cdc000487bcaf0001e08000490800053d7cced009a08008210627c080ba0a349400a208003df47ff58811008036e3001988809c079270052206da5400040224f4000e01ad68001e08059e3002764806a0229c80072081b257000d2c802433713400609c1494001803a04400366847b0007808000e90f0fc0803c5665c80038,
  0x80064967db7080160616d4008a0e1db000324b4f3c00160873c0000e0834c3f000044802201d1600050029140002a08005e70161fc80d608072a300d1408032080071f00b60c804e0805897002240814a06c55403340816f9d0000fc82ae08dae8019c0800aed0019508030080dd15001410802c2a7ce8002e08005d54e16ec805a075e28002a2e4424003c026dcc000e08019ab000e00806008034a50440c080480237700046081097900135c82103de4740008025b8c0016080594b006a688020080229f04a8e8802808001e70989e8801a0803419000704809a272b5000080841fcf000140800c15431800602cfc480064027ae0001e0806343002c948024a35b34008c8863ac018a0806217001ad0808c3e010801603b81e801040806d93002030811a042d94001e08236ed00022080a80705d0002a080181322cd44801e,
  0x47cbb0042c080079f002c58824608006ada14fb4802613e2c0007c080003b03d578803e40be0c004208019a9000e38800408005f30096c0801810ad9000381ac4200006517cdc005a0800773005d20801204091c000408023e30e2c8c8012080df73005190826c080028d011fa880b805c2c8001208a9b40032080154320f840802a080230b0aae7c802202cc28000e080cbe9000eb4800c081487900012480180803d1f00e8348052080003d08002a508dae10084080060d0c112880140238f000660800e4b015364815a08001010800137017d91005c035258004808008bd0ccf58824c08059d10012b081021970e4026a0e424800460831f0d0000548018029cf40066080085d044010804463bd6800760809b3500038481b0080081502e80c806008ab1c01080accd400020800f5b006b6880220b7984007806ee2c00980803e2f025f6c804e08054e900d508802aa754cc0012,
  0xf553800060bbe3c000c08008270040ec80785645dc00021000059173fb0803c080095904c958803a080c9df000474802a1bc450003808179bf002660800408003b3003cd880262b5034002a080df5b005468804e080010708b894800a080ef7100025880c60805fd502a3e48036080036d0053108530996830005808169a5000e40800e0800a6f001994800c0a493c00d6080a0db0064e080de04482c00087e2fec032a07744000100799e0001e0800059080029316a8ed009e0800955016f188010080175d026ce8801a1efe8c004c239f4c00260803b710046d08040890730006e108f8c001008615a70000fc80026d64b000b21b64d400ba08ce75900001880444444d0001e9d8cf4001c08001af00d5fc817a74ce98014a127fec0050227b9c0070087f3c00440800cb3001ec4801608021b30014a0802008009ad001ee080120801c330015a48046,
  0x804d05001c80802c0a842800120800b8d021d54803408000ad088c4481380873e400180805fe70152f480ba0801633000b88800e10a4c4000c0800295080035f00b5550276080026908005510079b900580836aff0004f881940800fb307d150822e4568fc013ecbf108001e08005030078a4811e08004fd3255c0807e02754c006804a80c002208187af000c908006086bde500006c803208066d100a0c0800a08002950a34348036089c4000ec08087f70009988064080087109b520800808041cb0187d08024081a99f001e68800a080f58d000414809c08008e100c80480360800071080076d02241100180655200020503360001e064e5c000415258c001a0803c650432b880100801d531a3538804814e488013e080009705ea4c865c0d0fdc001e08003cb3799a8805e08230d100069c80980801c730074ec801c08108c10000fc8014078cdc002a0804faf00218880780816b9b002108812a8d4a1c00080845c470000648016,
  0x804e05000318801a080079f422dc48004a4d81c00320d6ef8002805749800aa0847735000284800c080f1af00518c80a0083b39f00008481bc080094d008634828e08015290f0c18803e0813481000df4800aaf1da8003208204e900007c8022080134f08b590802a0801231011d3c804408006df002e3c800a78afe0007a2b591c003cd0d55400a208012df001030803c0a7c6800b208000710d4c4c808c20572400300c4f353000004800c0836ec900044c801e05b798007029b038001a0806ebf001a148016080dff100016880c808bb217000028807202fa4c01d40232b4023a3647d8026e081209b0012e4801203bd48017c2e31c00030080307d03ff208004080037305cbc8805a186804008a08002a50469508080080014ba7c0b080548740580030080e5370003c880100802ab903a87880206e2d7800160d40f400060803ec9051cf08060d15b300018,
  0x8040b7000730802a044c2c002410657c00100a45d400500800dff00632c8046080080f00226881dc080074b020e908298047ac0006c0688c800387b0a78003c080010d034d8080d808144410000b0802e08006bb006aa48030081473d0006fc811408063c1009c24815e0801349040370804008bf3d500003080d808063d90039008008540a30001208012b903e2c48054a1b8f400540f996400d8493fdc01fc080258d05e6a48084020c1c0132080493d0009d8809808003df00c39880e41a4190010e0be94c0058082f5bb00006c80481000059080006113ac7d002c0800dd3006484809004acec00400d07c4005a0802975005ad880062d2c3400740800c770022e481020b3890019c080696b0008b880c2080015b089c6c8162a11f10015608184c7001bec827040bb840010080043f010b9c8018080beb500a824802a08006470a7940803c08000530c0be8801e608d6c002a,
  0x811c5d00015c802ccee6840012080d211005398800c03adf000d043a0d002ca089925d0000248038be6b1c00780880771000104801c9747cc000e025fd8000c4066d0000604f0c4001804deb400280801d5d07bb7c80cc0801541002b7481e008083290002048168080319f00aa3481ec2c15dc00022cfd200028be9ad0007a55e92c0078352cc400061280e00004080a3db008a788006aaa384005c38f01400de080044f08a71880240804a030014f080183a9ea0001e080280d00550c801c087a1d300009c8122080062f0115288136082a209000bac80c60278d00152081315700039480240859ccb0000c48036080143300738880ba080184900167c800a080448300d7d0803808013f3003ca080163cd8e4005c79bf6400ba042ab80316295914013808000fb0173c4804481199c004008282b30004a481022719e00008,
  0xb1e74016267528000060230d40004080049d06d20c8006080143b0016e0802008009770029e0800401c30800180801a3500b9588042080a4c500048c805408008e900561c805c0800d0306ec44804012ffcc0018dbe8ec002a080464300c3008126080189d017fc4806c081f1270014f4803e087ce000100801aa7001a40800c7c2a08001e901824002a08078bf000dc8801410133000465a467400308f40cc0062084915d0001408016080bcff00206480203c58cc002e080036d085188808c5916e0036a16aa9c002601a440001c08021970018d8806602fd0c007a6bb73800d008005cb002e9884fecf6c3c000e01af30004008016eb00a3b0801408013810016b880409473b80056080592100040c801e0801b2500ec00801008017e10125a080361ee334001e0800a6701be88800ec45cc400100917f400062d63300036,
  0x31ce30000c038598001a080001308000a72f899d008e1360f8008a0800241009f24828e169758014423e590006608005d51239b4800c2ccc4c00500802ff50054648006080013708003d70272c100284404f000140550e800280800167024d98806e8b94540004094ca400740802e2d01a6548022736c38006e87515c037602d4e000c2a0bcec004608028c100b9d08008080032956ea008058080040f038070801a080166d15616c80060803847021a70801e082af4d000064800c080ced7007d6c800a05bd580012080835700030c801ec30348019a080048108122c801201f5d000220f267c001a136ee8008408011d10950b082d00b3ab001f232db5c000a306cd80006080037301db2c804e0805f65004cb08012049944002c077a5c002e08011690ca87880620800f29001f24803408003e50849cc805a08012c10c0a0880865dd55c0414,
  0x29b0b00048080009708001b101d101000e02b7fc00400823a1d00018c803223fc0000103e57a0001808281330001b080060a2c8d100000c802433309c0036083bfd7000390803c080015101cff880180805f5700067880020824c0500079480f42b241401166c34d0000c08010c90052e8801c068820002a08004fd3b3ba4800625008000a81131f00036080c0290014348032081ef13000560809401e168001408236f3000550804008007eb201f30801808060ad000ba0805408086d1009a6880120801b250050dc800e0800a990026c88054080d67b0088308004080020b025188806c26acf0005408080e10027488024080006d234600800c88a628007e08017b30c741c802402271c00301c7fac0024046ecc01aa09af0800900a64b8010808080ad0001f8808008000c508e238819222873400fc080959b00359c80281c38b40018590dfc001808090530056dc801e,
  0x33f7cc0010461cf40012074ca0002003ee600024080127d008ae880120c96bc50000048010080652f008bd480900800fd1001e0c802a08000c70800359083d610068022310052c080074f121f98811a0788ac0008090044007008001d311d8ac8030224c04000e594f58002e61da6c00c225aea8000a0e6904005c080007133ad6c806a0dc578002c025840006c1a64380010053e38017c080021dccdf10817e718824003601ec18006e08009f7005aac801c8b4664003e2e1758007e0483dc007c081cce50002dc808c335c44002494350400220800a7b001740801a6e25940294080685d01c3cc80780809a9d00292c8064080229d0f6cfc800c08024bb008ae4804e080ae9b00304880b44f0470000e08000c76c0c74804e0253e8002821316800505b4f4801aa080722f002174843e0249680004,
  0x80ffc70005f0801e08000d3080014b3a5585002a081a26f000b60800c5de528008a08352df00005c801001d124001a23102000a808001f32dbff0800a0800c250074dc80600800c890047648050080d4150009f480840800af18828548070080033b15c98480240273b40126080005304d9a081a4080015b01b70880bc081eb390000a080760818e8700141c80920800d0f022ff080243078e800722551cc006008002cf037a3c805401b1240064082a42b0008dc80423ddf100062080624b00ff5c800a1f891800840804cf3021ed0803c04c9c8009e1fb52400cc05a59c0486326c4801120800b23004c5c806070137c0008080062f003814801e02d038007c0803fd303e61080020801a21057c14809c2be5bc0028083835900012c803008020ef105ec480420800f47478fe0801e3bb59c00360832f9f0000a880660800043078a14804e0803bd700207080140800e7503d70881c8080092b02741881da,
  0xaf8df800440804dfb000d7081265bc7a4015413e654006cc636cc005a1000313012450804208016ed1d7f24801402161c00280803dc100042c801eb5c12800360973fa10000248092020308000a08010a525962c8086206738004608302bf0000fc8584026b5400b80801169000d74803c0800d8110337480960801855002ca0800208006111205d4800c080013900eb0c801c080044306d9d4807a1c54d8001608031db00051c802c080a3010015bc80060800c07001e888010080033508003fd009a39003e8e787c0024053f740046177fd800f2073b0400dc0800bdd09e03480840804c4b002e1480600800ae7001f5c800c0805c4b0013ec81e8081387d00040c830408efbc0020080002f1124ec803c0809185002374802e02e2f0000207ddac00460802b4b0014a0810e080080f012b4c80e4080005936b19c810a0756f800400801c8d000918802c0803d2d000ad0802e080d48d0004d48002,
  0x808c9f0034c08040080007110ddc0816208000c5032de482cc1bbd440048034e7c00300884a79000034804801e1cc04b00800f6b0c95cc80120c0020002208022870ccd74806c08033f10004748036080091d001ed8801e08008710a9e3c801808004eb30c66c80020801319045a888012c52e640010080576d00c174800808011fb1364a4805a08019990cc86081480485d00068080082971fa80801008000d3072f608012041cdc0024b46a7400140803745004d848058146dfc00c60801813053250825a188c0c00420f34e800be10eabc0018026784000c08005275abeec803802b19c00b208005815d51c08042082f04500042c83da0b24f8012a0713c40002219e90013e17a94c002a08000430e3c60800c08026ef0006f8801208018fd0237948028080050900b2d4806603c9180042026b2c008c08015d70fec14801e0801f010d6b10804609f3faf00000c8036,
  0x8001cf0800623008da5012a08d0e3700001880b401f50002ca088b3790000248020080114500f68c84ae5b82d00020d623500018080004708003290606a10022b90e4400060802c39011190800c0232f800260800d8d00271c80060820e9700116080ba039724003a08170e90007c8800e40ec04002870e2c4002608002813e4e00802808386c30000f0809e4bfd54004808007090521d480525cb7400002d9197400c44eb40c0020625114004c08007c300ab6c803819d56400f6080e8ed000280805808f7ccd000030811a08100b700288c8032080047f61cbc880180806b2300062880ea08104090016fc80720806f11011330801e08006c5091c84809431d54404c8aa241c00620a29981000008804204876c00060800bfb0056c88010080103f00acf8800c080004f080007f2817910024038e98003e08531730000648046100001108000ef333d81000217008c002a0800f4d3105f88076080085900a1dc803e,
  0x8193fd000108802a08003d70050dc80024800002a2314ec10e07058c00301e6374003602174800040e5f50000c080006109454880aa080b44300161c80ee0801f910010c881744c3920005a08082850023dc80540806f4d00249c80144dc6a4000608000950201708018021220009008022db004000800a08278d700041481b8082cfa7000094800a080008b080035906487903e408016bd004620801a04766c000416c8b4018204e02001c008007db00af2080025669a40034039204000253dc50009003701000240805fb30007e880821053fc007e2fbea80002095ee400520394200060159d2000085039f000220800949278b74805608001c92c18608006180f14004008012df0b1744800208560ff00005080d008169fd000150801e08002ef00d8b4800201a9f0001808009ef1b970080f0d7dc20003a070434002a080c635000d0880ce,
  0xdb8b500048080001d1f3140801404475800240ccf10003408006830216188030080048b00430881f20800b9b2b5e4c80064e1e1806cc080010d080032907cc81002619413400a2083a0d50000d080040800869002fe8800208006bb00418c80180809f7300099480a8080c6910025cc8012035fc000340b8008004e080081500576c803e08005cf00e5c080d0080a56d0001e0803c080006d027fd880121ac8bc0042080024b0093008006080309100210c80209e3074002e01b1c80126080cca7008f64812208001370a83e8803c0c7db00052601adc004a080a58b0026188078c2cea8002436eae000b205bd04029c08007450aa834801e0afbb8007c03b61000a40801e71010bb883cc0844329000370802808000b547d060801401d038000a080150504a934809e0555e8001095038800ae7a460c003c136ac4002a029d6000c20805d6d00202c8022,
  0x1d29280076140afc003ebd8cb000de0801169000cdc8060088868b00001c808478bbe400a80481c402fe081c30f0000c08158080931100043080cc08002bdd2f698802403ffd0007c083e6e100040880081328380018080189d012a28802e1ebcac000e08001cd5f9f80804e08346e70002d4802843fdac00243b6c4c00180eae04003008001a3010554800e39b0e0004008005034e73e0800c080024b061c38801208003a1003ec4810a0806fcd00047080120c58ac02b80297ec02d6a245100180037a30012c08011e70014d880409f3c78009827b098000a080b569002ba4800608001f72c2068803e1f5fd4003a08076f1001068803c080002f06540080020804e85020974801c91404c00320800175729f208028082dd270000f080ae080074b00228c80560818f80012080bafd000704802208002f901476080661543a400300801e2500ea8480d2,
  0x624218011e08011811674fc805c080016f00fd1c80304573c400d68ccd4800f608001e728f6a48156094080012e080dd9b003b5c80544b4a8400820800355018a68802007dac8004e08002c50477ec80c408013270046d4820608127a300111880a80800eb1009f888012080101f015a4c809a080010d019620804808189290010508060080170901a4f08048080ee4900108080627c9ebc0046080085100b4f080a4bea908012c08001a303cc1081e60a706c001c0800119ba519c801e1166d0009608068bd00bdfc806008031d504fa6480cc05a51c0032080a8a9000188802e034be4004201add8002008020ed044c68801c1790d0005008008bf018790803001b37000dc08007510e140882ee083eec00720800cf7001548802a080083f00bd3c8044d49534002a0800b5d006cf8800408000e908002bd02bce100720800a6100302480602607cc00ea080015b786be880a80fe4480050,
  0x804307000594802a5bb9f00026082538d00046c801008001514bc8ac80380271340022080005309c870802c0d5aa8011e08c90400680800a495d9944803a080017b040128803008041770005b8800e0827e5300061480a804bcbc00b40800049080045d0dab9d00d60eb0f8009208002b304971480120384b00072081a9450000f4804e080475103be708028080055d2ca2408008080443b0295708084082ae39000a2880b251f0b4003e774818023408077d50048208040293d60021208015c107bcbc801e0800f5900a300806a062ae4003802ef7c001c113934000c080026b0902f4804808023a70daa9c807805181c01560800cf1001740802c080041b0125c8826e080098500d5fc813405ea0c00ea0809ac30001d0803c081e50b0006e8805208028f70d0a6480181fbc0c00021461800016231a7400381bda840006034da800240b72f0009a1399d40122,
  0x8003f1a63be48056080006d192ca080040802e3902f0888038080017f08004cd012c89006411d8a004a0080112d01f7e0831e037e740058107f6400c00efa9c002606bcf80024b444e00022bcc3dc00020874e5d0000288022080075700333c804a080001f2fe640807c0800f5b09a9388006b451fc0018133794001a080e717001328808e3bd33c00720801549000d38801aad2924007602cd780024080004308000d31ae6b10006cf7fec00180801807000cfc801e032ce8001a080052f00975480720888861000020803a0800443028fd4800c080183b00366c801e0e266800601897c8001808188950000a8800608032c903fbc480c831d1d4002a081339100036880120817aa30010f48054080d7cb000134813605b2000038021f70006401dad80116080518f00a7b48060789c7401ea06e35804b00801a6b000b58800801fe3800066a1bc40004,
  0x804c15023bec80022138b0009a0808f23008eec802c043ba400c4080c15b005afc80449a4684000c0800443c01c24803608016ed01c63080401901d000f2039004006a080179b0245b880143f8770005a086fb630001f4801808006fb1fb4ac804e080026501373080302f32d000b405c738004608033830013ec80c604ccb000320804e1d0048ec800cbafcac000a07062000506d40c00004083178d0000a8804a96aa0c025c14151c0014037a9c01b49e99dc003e0806947018ce08022080d9eb0002c4809203941800ea0800ed106676c818041708c02dc08000e908003df0191cd0084080393d0086448064054264000c12113400080804357006fd4802aad5be00004080014b5cb3f8800c08002f500ca8080364a73e4004e0803437001938801e0800061034c2c801a63e28800b834633800fc08013070049e0806e063514001c,
  0x520818003608001c90156fc8086963f50003c1776c8006408000f108004690189f10050080043f062690842a01fe5401be0803bcb04d7e0801c08023d5034f38808a080d8cd00567c808442bbec006cc0411c00025e7cb0001e0be33c007808009d905f6b48058080286100272480264c1428002801e0a8002a0203dc005c080260f012acc802a059fa8003a0801a3f002f64802a0806a7b0009f080180f43e0003c08008db0478f880900801f5114f958807e08004b100fbdc801808003df007f5c80120c3ca800481566a800244ef420008c2446d8002a22962400dc27decc0032020eb80066080dff1006adc801c081cd150001a48012080081507a1308084080028300c918814c0806b27008f9082c2cdfefc02cc0801e130017bc80040647ac00360807b55000600800289b24c004208026cb035cc881ea04608c0048080079f0cc8ac8060,
  0x80092f70f2e8823208003770f671481fa08018d90118f0824c45cf58000a07773c000208018ad00118080180a1eaf7000010803c080034716d4c8801c049aa0002a230d3c00060800ac131e0c0802057160001a408010b14a07f880460800bdd01385480260447a00078080814300c2b08034080026b087408801e06dd34001e080019901f4108060080125f026550802a0802e2d000e4c8032080074b02244880460800043080059f03de3d002a0801e9500919880bc037640047eae83dc006c080043f009144802a080472f0011588048080162503e538802408006531536c0806009bb80009619d40c00420801e2b003cf0802c472298004e0802d61043a14802a0800c73910b0880940d3260001453246800b208003730d625480720809f77000270801a163c9400520800493b2c0f880140c85d000600801c13002b9080241116e8003a0800e87578f348066080031370207880600801fe10814988090,
  0x806fe900c110804c08006d304357880420319140014b533fc002e080055100933083ea08d3f5100006c8006240b10001e082588f000774802c0800335006db48066027c7000f00c9e90011e08352c005a471120008408000bf0a4748803c257fa000de07185c01da08007ebb0cf10801e09c0b3700000c804a0800a810711a0802e08125d1000c3c8014080a17500d85c8090d5b0bc0042037a68000c084207f0000a08066c05b94002e0800db7006408801402513000cc6d3ee800480a6a8150000088262080223101fee482720800d6917c78080dc1dff8800c2045824001c031fd400300800c0b06b88c80269918e000520cc3e402480800ffb00f78480a6513f600012a9a33400b408036bb00a1c4801408002a100aebc800604b2e000765f4384004408002690123f4801c0800dff732fb4800201fbd000a0080a231005af080d4,
  0x8003050faa9c80060adc7800e408001191a294080661eb57c02e88e7ffc005e2f1ee8003c031950000c080268f0008e8802608000970f59bc801039ca5c00420807105006f18801408004eb241e4080300807885000a60812616a43400304d3d3400580a368c0020081205f0001cc800414d6fc005003fbcc0040080af9f0009cc80780a52ac00680801591028b7483001291ac002808001a300bff4849a0444b80060080150b1301a8805a38c92c004c0f747c003608099ad0022e0807208002090e295c800e099620002e15573c00360e917800200801dc5006058801e178de4005a036fe8002e0802681038d9c803608001fd08002950070e1000615c444000c01c37400386ff244004208018d1004a98801e18704c0028080084101b75c80541530e400183f25a4003c01ce54003008012af09e64c803e,
  0x80279b03fff480a2159eb000160806b0f00b94c8030036f9c003608003c700d06880120801bef007e6c803807a0ec002a15e5f0003c34b908004e080759100057480160800527002c10800208005db00667c8046080599f0109208060110460005402cc880008080038b03f95880521f074c00060be818002c03752001660800655002814804a022fc0002203a08c043ab5e118015ca38290006408380800920803a2b007fac806a0802911008f7080320800cb3002044802a0819a8900081880660249d4017a5a9bd8000c443f8000dc090ff5d000018800608005650157d4802a0800c2500ded880140e3ec00024023eb8004c1efba00012080031d24ab54803808008530f70b4805e080013300fdb0801e060f9c00d21f6410010a08005952eb2148496049a1000480803d3703d9208030169b000084080234500bb688032,
  0x807703007548800e086573700007c8088051c54009c080328d01bfe480180f41f40006080121f00ee988026080052f07f8c4801ebfbdc00070283f20003c01afb8002c08004cd072230800a08045c703696c8054afd39400b408141d300024c805435e35c01920800c95003360809238138c001284251800a208000e91628bc80480844b57000074800a05133000060800a7f3b4c84805a08c76db00003082be0800d2b0088a4839036bde400d808016c300944480140820c2f00007c80729a42b8001e90e2fc00429bf1e8000c0801ead04e70080180b3e10000a1064340042081a42b001158804a3e5e140004080149900522c80200800a3900501480cc3119e400460800a2100c6a8806e1c5ea4003a02f9580132055314006608000d31f6968830e0802e070041d48024080992900d1fc83b80d7ba4004a0800ae7247db0815c84f7e80042,
  0x136f8c013a66ce00007e080026b117e0c808a07a15001e6080118314602480d244bb80002eaa328c000c080def500024c8006080064707ce00805401fd28000c0a374000800800a211de2408012081c1710006f4809a08020ff01270880060800e590075e48018080425b009714807e047a90001e08005ab07c2cc817c080d0400f071429c037211d23800ee08000b3080025101da9d004e82fd4000cc0802afb008d48808408002570b4360800e037d140078c4314400340800851005334805c2a619400660806673000d588100080e6ad0027d8804e0aa492100000c800608000c506030080080800acf050990809c08025310e09d8800a080035b026e14803e080636d004628800a08002b30f2db4808a23400000660800c6132b2fc809e08002e31fc20880841f919002160bf88402f45b09dc022e0802405026d8080101147e0000808004cf08006a30033d1002e08248d500009c8006,
  0x80144d1116fc8038108524001808055a90053b480300555bc0016083428900019880ba241404007208000b3080016f109fe100a8c0861000622b5494001202975800b82fa8e801f4080018d033df080420821005000fbc8066080864d00118080040806c910004f88024029c700002080032b02b32480700862b9d00005480920802ea506fc9882ee08023f30540c480360607600064871128007216f02c0018080b43d001b9c8152384fa000480805cd1001750801008000e508004430199510002057e2c002250eba8002408115f90001e080b40cb0e8003e9a7a9403acd3baec000208002770327a0803c069548006008001f30ca7d88054080ae6b001f00802e0801c4f000924801817e6ec004236beb0004809a0e0001e299f7c019826be84020041066c0102080c6cb0068b0801c0800a5706c978807208004b100311480085cefcc0028,
  0x60590001808116db0001c08006080210d038d4c800a0c44a00336080170f07424481380803835006a148392023fe000224928f4001aa6872800541fb280001608084cd00f3548008080c1330006bc806037499c00242a33c4003a1a8608004208047830006fc80360801f75003a688026080109315cdcc80300809a5500085480529b06b800e002a8f80088039828003e0803d370010ac80966e921000d80d1260004802fad001f8173f20006a90789c000c08006d900c0cc8006080fadf003f78800e080059f04cdfc803008012d103325c8016080007f113c40805008095170033a080ee06741c002a01d4900020284e10004008033fd00d470815e08005b30072ac84963562c801c8cbcbf8000e080150b0037548030082973d0008d4802208005ab006c78801808001190588a8801408058bd00ee6080a608007090026c4803c9a557c003c,
  0x801fb5000e60803c0808ba3000e388156080107b0debbc81504595bc01f608022b707a490800e093c440024083d2af0000dc80ee08df76f00003080660be1040050bf34340016080febd000408809808006c502d238828008006479cbfb8801855a8c800203e8708001c08000df04440080063090b40050199e7c006a0803e87004380800e080177b002a5c809c16402c00de04ec1000460806079003bac803808aa9c5000044805e61fea800ec080425500ade081ccd0378801ce6ebdc40086080260f0009e08010cbe0800032080102100e704803c5fc65c007208090730041c080b4087cb6100009882560622740078080011b09a3d480020800d2102f49880240823cfb0007d08004080137b0c07c880380813fff000118801c080031d96abc0806006d500008c0533a800cc050b300046081623700032480860535b800700800ad900ee38801208011c501e81c8062,
  0x4f0b30005a0800301005ebc81e208012730133a880580691f801be615fa400d00514bc00260800251bb8c80805e08003a90c01148498ba8844006608011a10ce1188006080955d00267c803e08062d50152c080185e8a10001208013c30023e4802408003f155c34c808408003fd004844802a80d8f800420809d5500016c80060801763004148800a081b6a10002dc80260206d800c6080524502d5b480ac02004c001a08000d307414080be08008530645cc8092030ce000a804085000520800347032a2480ec081147f00337c81da064ea0003a10bb1c0188080281f007624808a1275980184080007fc35280802a072f3c005a087e943000048803c5223000078160050000202950c003a180000dd8154880b606205400463efd6000067bc5dc00360801c9909e358804e080082102b88480027d5e580042c94eec00b80fd7c4001a,
  0x831b6b00054c80360801b3b003c60809c7f64e80038086deaf00002880641a4c300018080058136828080125b473c00921424a8017e0814f570001a48048081e2090009cc802a0c8598001e080244000e080052f024200801022e5a0000608003fb008afc803008026c900d6bc80e00809d97009d0c806401ffbc0074054a6c001e0864680010080033b00ab48804208b3cff00003c8032261740004e2e4af40070080bfdd003a5c806e0802d6103d4c881ea081bdc015e03621802e60800b2d007d4c806c03d0a400260813e650008c8802408b17730000208018c66ef000ac0803a790082c881b2080152525aa748042081b257001e5080184c030000464fe5c4004e0469f8003c0849b530002a08030080034705eb00805a0489540032080008b0d428880760abae8d00000c802a16b138001e0f0a8c0020082bde90000d481ce0807bfd0004708040,
  0x1fbfc038c081173b0011a48052396bb8000801f778000a080c27b0018fc807e08058ff00b268802015af18009454f210002c407a28003007028803dc080029502406080c804b9d00024020b8800461f87d4001a052b98004e0800d85043004807017127c002008029c3010124800a08812e7000138801e08096c10095dc800c27f06c000808008e90a8a6c807e41e1f8000a0b1204001e069fd8002c08010930012b080784f0b80026a080156703212c8136080079f00b0408008060eb000223a137c008c0492d40016080022d04f9f8804a080d7a1000fa4803c08525c0022be8198005c199ee0001c875e68000c0802239005f70809c08143fb000168800808004450ec768800404f800001a0801ea11617ac809a034608001a080039701bee480360800641009fb88534094270004c1d6f280036,
  0x8001eb26aab080180805e690062a08006080229f021cfc801a0802e9703b0608028094110002a147dbc000c0490a4007420a0bc000a49315800aa0254a40096082f935000a78823abcc62c006c080247d0d19cc8034510414005a0d2f00000e08002870950e480880bc28c029c03c5fc02b808241730001c4812c17f8fc004605d468003c080570b00b490801e0809ba70004d4800608005ab02bdb8804ece5a4c005a080016701b768805c094e80021a081328f000cfc80240951bd300000c800808001c1dd725c804c0f851400480800313870ec48008080004708000efbf03b50018950a34004c080032b00d434800e080476f045d88801c080361100852080200fdd60004cd8bad800380801145004378801c08246dd000c60802a040bcc00080468940016bc0fd0006e0809ba10007ac8054080748d005b64802e0804e19000330806e080a5e300277c80a0,
  0x800b2d00847c849258d4880166478cec00e403a50c004e08004a304c818808408000890430808032459c6400640801a871eb43c803008663bf00008480680803bcb000d6c808202fca0003c08038a705c95880386e5bf8002a080166f00161c805a08018b3006e50800ca97a08002408626630000d08088081f9f9000540803601a5d4000233fef0002a0de41c0082c1e408007a0825d350004b4801001b33c00cc280ddc0062a5dc180012080065501d164809003a51c007e1f38f800e8080052925a17880d82e744800fe1046b4037208030010008a8802e02cb8c001e1455f0005a0804445000384805033f25c00462800005b01b10c01208122ad0028448002080017b016aa88096080023bcb4d6480de2b17200138080b8b70001d080b208000bf0800301023755015e080108700173080120815db70009c481080803ec300317c80040803a6d000b4c8042,
  0x52d09c003c080292100154480cc081186100013480c408002950226ec801a0802669000d1880100800b654ddd988036080183709c474801e4df9d0000650733c005add08b000080800be90017008052083316900021c806c08006c50cd0ec802c1ec1c4008a08002090c7d08800408041f9001e9080320ebebc001008370930004ec800e080008b080042d0227b1002e0b86140036911778001808c244f0000188038080c881000368820e080004f0edf6c805a1b325800d253019c02340800ec30920c48218b03f2402a60cc2b00048080015108001f709d3a1001c080f563003d08801408005290650c080223047f400380801f0f039074803c080571301a4748018d40cd4002808015412ab454808008516fb0002e48004080f44b001ca480365234a0001e0f036c000c0263f40050081c28f000244803a080501b00235880b413e150004208001331165bc80440800869020dac80a27bab8000d2,
  0x167a54006c0bb554020061e2e4059e0809f950003f080420800eb9010ecc808405e1640002088600005208001c145060c810e0801feb0225c0806e04015c000608006cd003548801808026270993c8806008047c3001c48803412c90000060885c3d0000248038080048b02bea4800607b188001c08004d5039cc08084ddae280048080025901bf48802608005bf003f5c802a2109e8003a0801f4b13a844802c080993100712480a604173001020801fff006abc81e20803c85003688819e565a2402f8080008938561480441bd57c009c0804d5101a80c802807ac34007e08007091401308024080689f0007f8804408001af0321208064088b21f0000488050080010f080016f029819007034f3c8002a0804e8b001d1c80f63e74f80018021468001408161a1000340801e0833e1b0008a4803c080136704338480ee0800301426d508008042be0026808091001be9b0c440378,
  0x40c9400e441977c004e08002cf2666e080160800fb55076fc807208038c900def0801208059b101749c802a08116bf003a3880a80800bcb00aa8880081c05980040511ae8008a0800cb906f15c81b844dc040028080060707311c8006081e44f0000d8803208008db2d1b7c800a080109304fc20800e09ef5400a202dc40002401bff8001e080034700c56c800426e53c005608000534af7688028080d033000ca881200800d0314afa8843e08017a500159c82e26db8880002267ddc0022080ab07002a90803e08000710365248012080224b086890804c5666580032562f4c00420802ff901abd0804e02bc34001839aa0c003408ca2a300002480a4110ee400661ccf7800480826f8f000bf880344a11b000e00807a0f006dd080427b78c4007e065bd00016760ddc00021219a0000415e68800540801159001dd0801e080f68900117c8048,
  0x309b4009c08074e70023dc800c08000fb05ee2480780f026400080803ad5000a3c800408009fd003b34800e17bd20002407562802d01819b8006c080009d01c0a080063a7084001608002092117b8805c08020c5019e50803a08031f707b3548036080703901afd080e4b021e8001e080020b21b2ec8030052cec0084065ae40038084cd5f000254828011124c00a4080035f00a72c803a0f95880090128bc8001accbf3c00660ac4c800880800053080019108eb19002c1b50f001f218883c009a0a8ca8003c080013d02442080060ce52c002a29cc4000840800713550cc8803c080052f00bac08036598f140014063eec006636af60001e0815113000d8480700800083030bdc800c0800ab5001c2c80260311e000a608003351cedec80a412d98400e208006b90078d8812209fe6c0298046f2c025402f45c0054,
  0x81b2c50000bc808a08013d901c2c88054080a1a5000430801c094e8d3000018806c0800af10023a08032137f54000cdd7c2c003c0824a1900013c801608000bf08001f301bf010356088c2e700002c802408019810453ec801008003016b916c804e080c0ef00723080180ae8a000141ae31800120705bc0022034dd0002c664358001808014e700198880c603983c005a080227f0ca648801e0845ed50002e480041f2f6c001e08006790040c88006080151702781c805a0805189011aa88014086d98b0000a080a8086c06500017080522e50cc00ea01d3b8000e51c95c001e117940000619c48c004208045110025308198081c3af000880807eb985ec007e0800dd3103768803c08000c753d4f0802808000670800151247d4101b804f1f0021402aac8003e08a77910000bc801012adf4001480f2b400ea02e930020208018550021b4804802ac9c002c08009d90216ac8028,
  0x349bc00b00815c13000cd48006088f89700011080060808cb100760c800a0827bbf000690804a0800c83306ddc807603a4700038080102109dc408010035be0007e01a07c00c622cf3800ae265bb4004e08024dd023460828208029a105a33c826a128bf8001408078dd0006e080580800377505530811c08042c5000d58800608083cb010ce480e80803d9d04d6ac817608010f305521080060802911010cfc802a080b07d0003b0801c0ec928000e080c7fd00046c803608000430800053103d9100185d2ae0005a22716400605e744c0004080b93b00018c80060805a1100838880200800c89022ee88036891ae4003c0209b40018104b9400a0080946d00678c810808026530006fc82f404317c03a408003e50081c4800a8d261000120c477c00240800be1001f44801a1af95000400800b032370f0800803c680002405f698002408001eb01f9308006080346d00768480fc,
  0x800283080031d01f27100300800e1704b6b0801013f050000602484c00540800067114264803018b994006e0819621001820800611f0a400640539040132081b54d0001c8841408008c35dfa80802a08016f70347c480e608001df0800347031a61003c0800d21116a98806c086b53d000110802808000e303a14080ba022584020c0800185041e6c80ac08168430004ec802a0800e8f0d79e8801a08062fb00a19c8066093b48000465118000320801c990035448030035b54000a0801231038778812e01c7cc000408029a70bd444800e0800d8d002098804608002e3567a4480920800a612517e8805208003a907c68c81020800c2501a91081567faea400660802e970011288032080a0df00572c805a61e740007816363000120800d1f003b24822e0801e250bd11081da0804ecd02ceb48048080a4ed0004dc8028061e24001e04cb000038080016fcb15b0824676ee0c003a0800cb90011d0800801f2800022,
  0x53598000e0801a890008748004871d7c006e0adcf800040800397003e70800c124308000ebb1ecc001e0808a4f000ac080221fe4d4015608081b30005108116423a1c02a60e5f88006c0800071025600803c240448000408000fb08006ad0139810030080066500bd60800c0800e1d0473e8804208ef14005008b8423000044805a08f9f5f00001080820800aab0aa544800e0800337248c3080b20a0cbc0002223618004285c9540010112b9c00b008002a5033cd480162000007386a18801e2ccebc002408032c90028748042082379b0001b0807e0f2cc400fc05064c009e080021d0800829008841024ccbd0c8014a08123eb00055480180800a493394f4802e1f7058000608002f50800463011f05006c082519f00084c805a080711500051080aa0802e1f03a5f481b608009e3004510801c3d8af80068080baf1000f988034080016700fe40801208000490eab1c8012080c9370009d88014,
  0x882cdc00340ebe6c00141261ac00240800dff026c4480ae1f8cc801202bc3480072080181d09721c81cc3e12c400600380f40198b26a0401500806601019b24801a080d8250025588036080073713a834801008002650100a4800e080c997006ce080243581a800360c36dad000004800608038a701342080d2080da40016616dd0003e08216310014ec80dc05c00401e8080336b0020d4821a0801349257448802ccd3880003a08001af0a32e480560216e000480815c7d000730801e081f51f0007e480229eae7000360991b6900000c8042100006b11f520803008011050aa700807462760800f608003290095448288080131900fe1480ca080c43300097880300cf1f8003c080472900d830800808044bd007c6080822cb35c003001a154019499e14c017a7aa26002560365dc005408002a5008acc80068589c0007a080018d1cf91c800a,
  0x800b7b097c808014080fff1000c88801e0365e40028081a16b00162c801a08004ff3e6408805a087a83900017c80120c13c0003c0806c2b016298802208038d500095480a8080364d000ce4817689df38024a0802f5700675c8020084732300003480600802e6f0006d483f408004a30ad82c803608c44ed00006080fe027f7c000a18000133d4c108140080029347975080361e26cc002a291790003611618c000a080025f1f40d080663bbe24001203cde0000608018df00b5ec80060800d0f0017e8802c08008c3004f3080046f7c380054ccf3000110c1eaa000c40804577000528820c08c3ce3000040822c024f18038c02063000240804be901ad5880280833535000048801e080421904067480b04cc7140016028cb00024249fd80020080065307eba8805208016e10070ec80960899c53000018803206e3cc003033fbe400e872254400060856d71000048803e,
  0xbb35800c4080009d583590800e08010031e5894802e0334c80008022568002208159cb001f7480240803199078b9480b0080036d32789c819e080002b0800463091e8100060531dc073e080089b003d88802a0804e530022c4801608008330ccbe880601e097800185108b80026099af3b000014806407f56c00120800a81001a1080240808a49000408800808135f50011c8800a08007510692f4801e47617800c0d7b458001208008a522ef54802a08039ef00921080322ebe74001208015b5008ca8801208003470cc0ec801c024aec000c10548c004e044838001808018130010088096099f9e500000c8032838228006c2aaa80006c5f4b9800e208214cd0004bc805403423c029a04dd4800c615aa4c00e60800ac10051b082fa080159b0192c48010186924003c08026ad02286c807867634400140800647017aac807c77769c009c08003f1279bc480ae,
  0x23d60c005408002230c408c807418646c003a0893a9d00004882d2098341900001c8042046280045603c42400728ab0f0001c08467800200b2348008821acc80002089446900005c801008040210018fc805a0587100054034ea8002405826000188651d0002a01ccd4000e080004904700080520bc5d4002a08013df081fa880060802ecd02df0c805c08018c101ecbc805a08006490e5e70802808000c50b5a408068273370015485210800aa080d16b0007048144029c74058831aa2c007c08006b987fcfc800c088aaab00003c80122c5de8009603b51400181be9c40032083cb150001a8801208008db00c92c8072089fcbf000020803a0806caf00c72c801207e978001808002e3017028808a0803a5101e5ac800c080e71f001f44805408032b3051bf48072372de00014080c6cd00177880480680c8002403c6e00054,
  0x65f7c0012080018d009d98800cb54910002608270e90001348010081864000e0800481008e78802408001fd007a60800a0809f910013a4812608052270009c08554081f585000e088060ae3b3800040803637000bd0805a080198101191c8008080009d026ee48046080003b4ef48080200f52c0001608001390236c4802408013d9025314808601d6c0005e08008e100aa04804a080045d047030800650081c001808030fb05108c803a0801d9f0e5ec0801e0809a8b0017ac8026080051b095368807e03e68c00be5448c00104080018d054388807eb1b494023a8cfca803ca04ffec00620801d391be2f0800a06423c001e08009350029a0804a080204706f40c800a08002b3007758801a7c168c0022051d80009e081ab0900175c80b216ec6000a204a8bc000e080061702098080040d34b8002a08185f50007bc806268012000f60f65d4005a08012410025c0800a,
  0x1fb6cc001e670230007a053d2c003a01f8a80018adbcc8026c08071e100ff808052080044501374c80c6087ed0018808000a30caac080721005bc000408009850075b480067443a80002080139d01f57c803c08011c500574480f44afc1c0014080739f009304802e100004937b36080a40800e17001438801801a4b8005408001330536c08016cd671c00120800e6b05355080660ce49c000e824cf8003408000c10628e0803c0801cf3001d88802a3b760c003c8df954006008068c500cce48060080d9a5005c34807eba28e000c00801efd0058e0803e080bcf300817c80280800655015ccc801208031c30049508080aa677003781866800312ba1354010e0803d7303d340800a0802ea3001ddc800608026650014a0803e285c7c00581a0784008a080055d7e1ce0804a214c6c00780801c8d00232c8006080307d03de70804019cef00012,
  0x505100150080289700569080280800b5d0196e080aa69dd2c000a730398003008048470220c88068080c56f000548821031242801740816a5f000e00808816fb90002a57696c006608002f5080031d032491007484df4800d201f00c004208013f9006740800a098cf40024091330900003c80d4037ef4000ad8514800240284a000960854c401da080c50900018080f0080d27f000a208024080064d20665880c005d7c80014280000560b99080040213480044080008b9233e0802808001a52bcfb0816a0242ec007c08ad587000024801e027e8800ec0803e87004090810808003b30486e082e6098a6c0062082723900013080826cdbfc0002080169f02df28802a080c07f0002ec80461db638008001ce5800dc0289b000b408055e7003408803c0800ce38fe7108170134830004c086ed59000048808041ab98011aa42dbc007c,
  0x800dc701d3a880e80824d69000c48801a0800649075c44821408030a300a4c4813a106c78014a0803e0f054ea4801206a88000100800ffb080a60800e0822cc10001fc801c0801ec1001d4c8012094ff800180353e8004401e7d0002210aba400360802b4f001380806e08048970082e480a208029bf00136080dc080f9cd000168830e06bec400a8080037703c8fc808e0801e2508e7a080380800527475d3080040863931000048804e080374f00380480aa080221b00cb4880de080152b02b84480c008125090005248082080c0d7006348802408026cb099750818e01db24004c080c99d001a1c801208001f77256b880b4195d500060c0f330005408018df098d188024080010d092940803e08007c3003034800408010af07cd4c800e23ba60000a0bbbcc005c080a0f100161c801808002d710298c807e2744a800e408040eb00382080342a97980030090274300004881b2080035903925c81420800137016d108050,
  0x8062ad0004108048086d57300008082ce0846db900003c804a01b430033008e519900005080303eebb0004208001af46ceac8004c31dac004a08003d1aa561080300801de1020cb08052080663b00057c806c04e714000c0800139080017b02e62d01200825f1500012c807a0866a730000588070080997d0001c8803c0802c2f0041d0804e080003d080038b062e8d001e0806a370055388008031df8006c0800f6b003d30804208030d706a77482eea74bb000f6081143d00341c80220804d590025e0803008004632000408002139904001c0706ec0024a95e64000608003c700dad0809608023ad028fec803008577990001d480a20801e3d1006e0801208038c9017d3c8038081136b00070c802808024b5005394805008001370800239018b0d022208000e5041c4881364420d4005408004cf042e048014080bae300013c80160800b3f006f90803c0853777000078800e8b7344001c08000b5080079d016dc5001408010c90202cc811408003c7011dec80708e84ec006e,
  0x80010f012bd0800808119cb0001008034080fe63001db88038080033711fbe880be1db9ec005a080078d00b56883500819dff000098818c080048b0047c081a87e48f0002a6402e400149e2604000407ba440038080092302964480040808587005d24801e05e668001208013bb01161c806608003350519488044253cc000460800f3100750c80a8080013701ba44800c0801297003dec80260808477000a008054080676f0045b880c43f255000c80800259006f408078c764b000cc0802cb3000998820e08016f901773c834208002b30483a881b20800e950690c4804601af280048080457f024d38806e0802861097cac80280802e97078f3c801e080127122fdd0802c0804ed700b76880040801675006ab0802a3be7dc000e0392e0002201ead4003808039fb000e2c80122b4cf800460322a400320800107d955688010080b2bd0076088074080020b050270805e08047ed0004a480600820bab0003248182,
  0x5b2b0007006d470011c3574b800120820c8f00007c806008008330234648246080258d00642883240800dff01bb00803a0e745c0012464ad8002c08001af049b70806008006d90039d080761a9ff4000c08000bf07f74c8012080198100b7d88018024ca8001419d9b000a266094400061b6e800096084ed4b000104803412414c00660801a51006060801208005170142ec800c0561fc004208027a7000d2080e605fb7c012c080253d0a2904808e0800137220da0801201a9640048080036d008d0c800c0a1c1b500000c80362edfe800b00dcaf8003a03225c0006bbb85801fa080055127c57481cc08004eb2244b481200800cfb4c5fe480b602fcf000225e9644000e026c90001008001bb04ee108068045e80006493ceb801460802db501121c80ae0d703000d805d0a000362012e4000c0801337003d9c8046,
  0x8003e5169f388032032c2400420800dfd06365080760809d6100c93c8042082a71b0000c0845e08ca92500001c802a08017e9199a30805a09deec0018080486d00037c80100707ac000e06841000060daa2c005e030e880014669ee0005208001150800119010af500c60801e4f003a50808408000c772c2e88008080146b002038802408005d1024fd0802203a1f400fc0807663009ccc800237a030000a0542dc0008080017f08004d500f5b500480fb77400ca0802f8100dab883788463a8025a0800617732254801cb27f4c003808be0970000348046080026526e7d0805003bb1000d228ee7400900800e6b09bf84801c080364f002bd4801432972c004e154d9000064d5da4002201dd000018080da7d000570807808007510e54a080384e9b500018990ec001846f8718003c06c0c0009e265b64002a0a33900016059cdc001a,
  0x2d1400052080a69100843c80120801999069d98804e0215f40048080a141002c4c8068080451102e82c80420800617007be88016caf26c00c60807faf007440800e022d2c012a080bb910012908032080071305200c8034080a603004a94806008018eb04ecb4801e080055d00ac0881f4164ae000120802635000694803612337000282a114000380800b23092fb0801e07c3540048055c9400163f16f8006e1899f4004c8247e400720800a81121c80818808000c187c650807625811403000803263010284802c080422f0073f481902549340186080006504c500807208ddc1d0000248054091a1c009209539000540254a800240800281014da0800c08047b1033388807803a6d8000c3bb940001c080149f018df8804a108a040058081004900060c806234b20000940814441001788801a19147c003c66b2940006082b6b10000a08004,
  0x800049540de481c008006fd51fd2c833035502c00f69d4ce800300806c65000288801a0802da901531c806a0801e8f0025808050152f2000302db780000413e8e8003803af1800400529f80002080cf5f007b74801e08004810052e8803608005ad00991480460841f950001b0801e4f8a7400140803f410003dc80d8db3844000418b964002008037ab007abc8096080552700ea38810e01c9e401b005b38400601b032c04aa0b88b800a2088c42b0000c48046080003b080006b136db9001801cf38003c0821a2b000540806608000e31613048008080040900859480220851193000060800c085d3110000d88078080010105ddc8800605eb3c006601ca40003c0805219003ac880c008032f30010c88036140964002a0804bb3000708804e0828a1100017480a208013ed00bec8802008071c9007df880420208c4006008017b301622c80280814a35002d54809e1bcfb8006c,
  0x8040a9033ef48308080204d000e5c800c0808a6d0003d48052081f3a90006008132080003b0800293089c65011c095c84004c083d65b00009c80680800c2f002e1c801e0804db3000c408012080384b000adc800a081a53f00034880300803b5304f428802a0933b8300003c8032080019102b5708048080157f000da080c614738c001608bff800143e6800007827ac100010080038b01b51080020c2f9c00e4081ba400340890bcb00003c807a8da1d803400800da3053148801402bae00010af7d00001e0809f7d00120c806e083761b0001b88070080139f14a1c881640800a9708ac40818a0f98ac007a08013ff0348888126080016101018c81260800419004b2080340288780030080016fc9f7c8801408029a1000c50808223c8ec000c0ace9c006008209290006cc800e143cf8000a082dae7000b1c8042457c200096080023b1c929c8044080268f00109c8016080015d01fa4080b608000ad03c82c8210,
  0x805ca700099c803e08098bf000830800c2fc458006008002e7152ea8807263f34c00d60962d19000018822a08f08c003c08011a501b8fc8012096fc803b4133b5000160801d7503215481680800737073e9c804e2dd12800ce13f294001c10001150278dc80420800469008640801a0800dfd14a6c4806a7100e8005c05a980006a080128f00473480661d0a6000028f55c40016080015d080043f00f57100540a9c38000e080349d0006ac80128c4358001608019a30010ec801208006cd004e4882482310c800120801da7027064803cad06b40058080161901e5dc8050080056505c0e480189f529400280804d9b0082ec8072477ac800380242f8001c0800133080038f028d110050083d9f90000d080163b27dc000e081e7af0007e8804c080058102fe50807e09210fd00003c80b608016330022e8801008016f7001c38803c080007f02fb50808c080b48b000bd880be08009fd0022148108,
  0x806209002250800c0804c990006a8804408004fd0217108046d599b4001e899148008008002a100647880540801e6d0013a080a09f252003f808016cf1da79083ea0809c5f0008ec8028080080f0089f48006080121d344580801e080075100339c8036080e609001638806008003f500bc58805008040a3000608809c798ac000460806e3b000cfc801e0800d2d1b95e88030222a3800505cdb4800100c56b800480801fff00232880540201600038081abff000410801857da80000a080109101e5c4800e14653000720a0fe40066b12c6000b208154f100044480ec21016c00d808292c30000ac826808002a500dfd48596230758003c01aa4000160800c310025a4806008007cf00c0cc802408001b71f107c801863b37c000c08018a70aa8d4800295e6c000760f2f1c000c08068e1007c14800808004b117e42c801808003ad008f9c801e024ec0004008001f749ca40802a,
  0x801c81001650800e08192590015c480a8083abef00008c805e3ac608004a0800257018bd4800a026c40007a4a7cac003408006d900213c80621f18a001d8080013d622bf0848e0830dc30000d4802a08006119e8b8080581ffd70003c3ecc580020080051701ddf8801e2787c400de084f6430000e0805a509f0c002e080028d019650801e08048590019d4800c083058f0000b4804a081d31100018880a608000830358a4800c08e20c002601f018002213056c0102080b309006330802637236400121825c000dc0bf808025834ff380452309afc01320800e350019f08094065bc8002c08000c72d6050804e1fcc3c0018025d5c0064054d8c000e08006552f25e0808208218b10000e48036081ca5100015080020f90140082080357b010e18801236309c0084828e34009c08d428100003c80020803775035bc080241e2a880004,
  0x806b9501a0d880be0825e23000084805c2cec640136081097f0044e8809608000670800373030e1d00bc080477d0154048070098724003658eca803a814ae88000e10e0f4001e08008bd022f9080220ca89c001808012b306996c80260800ffd00311080121ae7fc00de08014cb01991080662302fc001c0802273017b74803e082c0bd000250801608d713500006c800e0ec5580028082cd190000d8805008001370cb28880460575dc002003a80401602d654c001a0b29b80498b4f9580046086dd570000cc80aa0801aff19dcf88018080065b0038388004080010f022f508080030e30006c087c285000058807c0525c0004434c808001c080004935e20080020803497005b54807c0803aeb001884800608001f31f5c4880143405d000180800d87039d60802808002090369f082d805d1a000520bf6dc0008088685b00002c80060819fd30003e080042b0f380024,
  0x45fc14008402adf400780810c3d00187c801c0804109005ea480780cef1c000c05082c0030080024101db2c801a11b22000240800097024fe8806c295d800060080268100c3408006080356f030694805825bf9c018c080156b173424801a0800aed001858806c08013df0ccbe0800c082425d0004a8802259958c001e055f68003e080648500c36480300723ec00244bf454003c8636bc012c082396b0000bc80360803e6500927880100812e77001398811c031ed0002e53ca84005a08006f1113e8081c80800107a7ad5080024c3ec4002a867548004208f7e71000014805abfac20001603e75400028a9a9000180800191083c00805a081e2290000948064053f94001408dde4001e080039736fbe0805a080064d007f7c801e1561d000960800d0f03e23c80420807b190014808148080011bdae230803803e780002408003290516e88108,
  0x8006b9008148802a08289990000fc806008070cf011ae48230080439301f70c822008000a308001670f432d00e42b149c00560805cbf0107e081300808843000240805c0804c570014088024076ac000184e617000220800de505c484802a0801b3707870880480801c45001788808c18efb0002a05135c004202285801ae08002bd015fcc8096080106900fc3080980800cb300734080280802a970043b0806e02363c002a5c1640019805165003822018f4000c998b5c000c118284008c01f5ec0058080020b0104f4802a08000531a8bc0801e7d0acc004a1ac090001811ac400204080150b0261f880220a02c8500000c82360800fa7143108806ac079ec00120810715000930802002803000060800fb5002864809a08014e703e010800630708c0018080098f007be4801410a26400f008094630001c480225db47803720805ced0041dc8020081842700122c803c,
  0x8007ed68cab88136080050b02c2a480200803d030026448010080360700275480060800e7d00c57080bc080628300c3888010087bdb500010881c208001e7080023300824501382e2e9400260801877010d48809608047e100fdf4801808048070079c4800c3c8be40036080062b0090c880340802ea5007e9080625233b401c6080061101b0608140080263f0006a080dc269ce800020889c630000c4803608532990000688006080079f746b5480060800b0306ffe0804e08152b700074c8022081d071000c0081020800577004f74800cbf8f440026080103d1fa158803404a2b0002a7b909c00ec0801da5004a74814e348948022208001333eb50c803208b4c00090080006714246080a60ed15c0036080130701b048814a39fb7c014408003a900d1dc80925cd56800540805507007a0080060806557002e2480b46239e400360800577008ce0807e0b3b940006089d48f00002880220802b6d00081c809e1594b80028,
  0x8006cd182990801e08005fb2bf72c808a080020b975e00802a034cf400e208006d9004ed8800601a3dc002408027d1004fec803e08575330000f8801e025b44006a0803ebd000d6880b6c949c400ee256140005c1727080514021de000aacef6e400dc0832c050000b48050080082711fbfc8070796ca4003e16cf78002897c21800320bfe1c000608023c50049e8804008017770184f8801a080cfb300283c804e1e24f8001e080045d0796b4804c132474011408043b50470f4805a08008dd16c4e8800c40c5000024080003d07c368801a3189dc00c6bc0768023237a63404c86817ec00900809f7300090c8032080009501c180800c080038b007c18802408013eb000fa080584080900006aee60400380cd58c0022080033700b370804a080346d009af4802a207ad8000a080028351ed84804409eb54007808bd9c002a,
  0x17b35400960800f0d001460809a0800a672aa014800c462b3400720800377104e50801808079ab000840802a3c8a84005c087bec002408278810000c483ee0b8cb0027008000ad08003f10659d100360805a7f0200f4819822b294013409d53400a00b9f3400060800dc70db1208032080071f69e9a4807c748df40038080a2070009a4803008089ef007fb4803c41f5fc007e0800dab013fc0800a3d4dcc0002080595700e128807210a92400420800f6b011bc0800c19c628001008040b10003d8803608030cb002afc809c500e8c013804851c0350140e6400ca10000df348b40800c080030106070880780800cb508a37880d20202a401b608001a500c64880f00542b8000c0800bcb002130801a0800293029954805e1fd0400002080775d002ee4801e04558000420801ac90399a4801e05a64000162d494400ce0801e4d03479880160806221004bb4803e,
  0x8001cf00c828832c080004905bee084fe130b14006c0801d410a8b44800a4405f8007e08346c0024080035b0330cc803008007c306db6c8020071da4008248df5000148c610800540800175080032b048701000496b988007203d9d4004e0a7d78005424fe70004208009fd030354802041d4cc000a08066eb01a8c88008080046900fa78800c247eb0004c0806fe30009a8802a07236c004e0575b8002c3ad5d000ba080187f10436c8130c90e040006259830000604ccbc003c080377f00060c800e506290005425e218002851bf2800620800b65b8e37c85320801feb0c8910803608083290001d480120800101104940809604f80c00e6085100500035880e8080003508003f5058c09001a083f5d10000648046080279d01de988002080109d00614c8006080883d0001d8804040ab98000c0803ba5002c7080740bab0800a801f6780006,
  0x6ff60c000608030ef000f00802005dec00010081962b000120802008003b900406080121be7dc002a08022a30587c8804608021850065f4802a080130d002ad880260802cff02103480368a0790001e0809299001e4480040800265064a7c80cc03aeb4006e08012d103a298801c0fdf2000120b984400480811f8d0005dc808a0802ec300cb5881da11e59c03e40fef3402e808000b301f08c80060800751019d40802a080194910fa7c807a081437b000238804e080050301ad4c80540800823002c14802e50f6b800320801d3908645c800c0806f530010ac80124f652800363e3bc4006a0800abd094278803c08000f1053700802c08bc56300006880040804b4300daa080200800cb5006c208046080006108001f303a94500327d3110005e02016c001208041b702e050809e0800d5509644c805a0803923009560801808033730020f080c417b6c80044083aa00016059de40008037f840016,
  0x46f4400062e0770000c0800257105e58803204a32c004229add0000608026ad092ee48028080005308000df06e1e5000808139670010c4806c1cddec000a119838002008005cb01fd08803c2f68c00042694ce4000a2d6fd800060800f07131e5c80b43427bc005608ad08f00002880520803cb503cd8c809208002f90092c081ba0817b910001a482ba5185e800102658d8002c0cc9a0006a502c2c0056080137b00fbe0801c0802197010c088006348ef40140080156b1a146c805e0800c5b4ee6a0802caaa3b800640390c00044081357d003368804809fec290000088034aa72400060080755f000780802a19d4cc0056065c8000cc023df802e20800c9d091eec803c092403900001480220802383007c98805a28a274039e57645801740800e17467e70800c0802fab001d9880040508b0007e0800fd108c0948096b471b8001e,
  0x915750003808019b10228808018080d033005b70806c227f3800060a5e5c00a60800133080028702f161003c0812095000138803608040b7000e9481d6080d685000b30828608000e30144cc81ac0801ec1060514807e08014d5000c708016080835300747c800c0835a530002dc80d2084f6b500004880120800713008d54803608001c9080067900fdf900120801c0905d7d4804208000670370b08002080296902c4d4801c081546f0001ec800e0801b4700963880820800a850056ac801208002e70ba090804a08011e722859c802e08000890259e0815808042190052708004b45c28003608013ed0040a4803808013450d25248052080034708007550052f901b208000a70320548006080004904116880160803f5f0003b480aa09c808000c08005fb0292a0804608044bf00591c8080043c0400c408017ff00974480aa062c680004094ae630000308014080701f00666880101027080042baad040014c2ad3c005803b79c027608000f1017fa0827e08011d1001e1483c4,
  0x80071f0af7a8803a0803a150007a48002080149f002120800c080ba0d00a0b8801e080074b23e5d4801013d5a4000666e820003004d400000808000710848508078086b00000c0aaa9df000008800a080116f00f51c800c36dbb40060080cc23005eec8008080133702f624800a08004c10800647003d09002c0800293009980803c021038001208011390056cc83360a082ef00000881c008012df002d7880c00822ca50003a8800808566810002a8801606c9cc000823fc6c002a0c1078000603cf5c00160801d87175b6080205ad9a0051001b5c000102f4660004a08049550026ec805e201e1000085df340001c0801247213dc88006080470f004cd48080095071900001c80280801777002bec801208008e100f168803c05f73000309b7ff000d20802a1d05793c8090080665b001e9c801a08015bb000ea8807e032da400ba1f88a800be0856f7b00003c802a080016f08003050430690084,
  0xa6904c000409499ef00000c8018080085d0025d48014c18bd4002a0800623005c008028022cb0006008000f11afe50801e0808fad000c6c80c80800f7f00d08480520803cdd00fd80800c080509f0280688044082bc030000e0807e02c62c0066080e61d0006688274080099b0126f0802c0b24c800340a9e30009239ca2401f20801ac9005e4881ea0b13540018080015b0196d480320c2f00002808272a70005108044081b1ff0007a881b0a977880066242ca401540802051000d2c80140801a170d77c4802221cbe8001808008290236588026323e940012080013318b608802a0802b69005b548012081981900017080360406f40064273c84000c0954fb700000c804e0800d2d65875880241c9320007815a8300060080d8cd005e508114038dd8044013e8f8000a0e53ec007808039af012dd4835c181cc4000c08012fd0239ec809a084d9e10000c08074,
  0x341f1c00240806697004fa48092b5a450004808392690000e08064828288000c080adf9000a808030082afd700006080ba6d5324003c0811bd50000fc8092068950000a10851c04220800d810032d8809408000fb0800551023731001e0827ba70003fc804e5fc6280038b13f88001e0465040012ab1628003006ee88001e02006c00360800e590015a0800617b2040054080b2f9008054802213f4280042b028b4006208002ab0054a08034366048009c08002bd007800812208003b9778bac80fc08004bd016784801c0801fbb0104dc808017acbc0042080037300a408802878fee8000e080f193000be48034080023304c7ac800ead6ed8001c48276000a20802ab902693482720892f5700002884ae0db7bc002c045224005208056e7017ee0801e080de2900018c80d80427d4008a0fa260001808000530800265036091002008002ef005350801e,
  0x80035f5378b0808a0800ce300132480280e7dec002008002dd0b37ac80520edd980012080001f9d2edc80e605fff8038e3ef3f4021e0800a7b46ea00804c0837891000078800208006df026e04801008007f7d7f73c804808053db00b70c80986ffe2c002e1a596801fe080214f024ccc81820a11b8005a080c6cb00895c8006080146b14dea8801808009d9001a08803a058dac002405b5fc00320804423005d38804c08084ef001c808018281f70002a08005a758a28c80323ec21800b41613900016087d76b0000248066081177f000a08808008007dbc8058880703ef478000e05434c02da080040f0ca938800e080052707912480060800a4994d8a0805e5121cc009802dc7c008a08001a3080024b085b2101c0080006752eea083200804d270004608018253df0003a0803ec300834c8014080038f00e65c806008233c002a080002908001bb504c4100820acb8400080f42c40028,
  0x801d5302f4c8806c0818ae10007d08072080025901a56483dc34239c010201d5b0000882af80007207ea64004c023b14003e08002bd08002d7011dc900540cbce0001c080058f18c528800608000c108000d303885d001a08001b10266988042080a079003304801cb6490c013a05df380076080242909b67c80083de214000631d1d00030081a705000110804e08010e7059ccc812aaffce001fa88180400280367d40044254534000c080276b000a6c800a08000a7015c1880540800223d467c0803c080187d005e08806608006b91734b480180a0bb4000608013df20db408020134f8000281f5d5000b611efb4012609bc1803fc06358000ba081e75700097c80305a4b44000c99e41400100b034c001e080001d1808588030080059532cb6880240808b0001808000710760e080060801feb0ced3c801e3f931800080802221006d18803c,
  0x80006d080010d047f91000408023c5003ca8809c0b2e3000360a63e3300000c84e01b911401b80804a810017a4800a29f880015008012cd06c42080740809023003a8880be07dafc0038080ecf500224c805a080005304a768801808020650f8b5880243a4260017216c0ec00260837f4f0000b0801815e680001c4e3f18003201c3540034083c8bf00018c802a0801d231004b88044080003d0c24e0807008001a5010140803801d65000a024fbd0056408000d3025878800ebe09e4001801c4fc0034080044f04e2dc808a080006b02a480800e0c8b64000c0800301022edc8004080024b01ef0c8024080183b0389f4804a0800065146a5880e2080adc30001d4800848dc0c0030636ab400667da77800421881c402f2080163300ba00801428e9b8002a04415c000408002efc62fac800214d958004008001750800209024469003c04cc8000ae04b1d4000e,
  0x8002a5cfcd5484d808044a100a65c80180317640014483d5400460f5f10001a08001d3055a5c805a0801ebb0008a8800408002c51e81c080080800c950064f0804e09c134001002427c006e08a14710000888004080014b08005c901c951004adc8e3c00a008002870800529005875003208031db000aa8807608004450968ac80020800295278e28800a7da1ec0032923930004c080011b0489d880860f85040034a7489400600cc18c004e0801093108b5881087b57d80080080024b0132b880780803f59000578800a080010d080026901ad9d00c62e08a801be080107b0011b48012070ce80526080033d13e1ec803208c66800720804f85000e14802803be8c00140807ded0044a4801e080626500fe0080640800293ac51f8800e15560c0052072858002c66e9e00004080069d002fb8801e0801645010074800e0817f4b002a4080580284100036080088301ae2c80120801ef70028808008,
  0x8024790823a4800811117c003a080001d17d3d88044512500006008027b30046c080101c21e000200800edb2a3260801c0841bc9000168803625497c00920fc1e8005a0810df50002e48028087df1100003c8084081a3d10012e480600f42fc0282085493500007885fa080047f7051d4801808008530027cc800e1d3fc8002208100c10007ec8038af645c002261011000969afa64007a030f50001c0803ed7054a08802003d3180024080220f136c308004080050b0071b8801a01e17c008a08003e50eeee080220ee83c006608046790009908008130dc0001e08041e7020704804e745388000c0803be302e6f0801e029ecc002a080011508001af00fa41000608064c1001bbc805a080132d02be808052033f3c00060801d950d167080ec08001c1113b8880dc0800eed6744c08026060094003002b73c008406d10c0046d90b0000bc093f5802e2,
  0xddfa480024061f20001808001910800277057571003e0955e43000014802a5daa6000120bf7ac008a08001c104e1e88054080090584a480801e0801f0f0dfae484d85d228c008c08006fb0576948042080490d000cc880c41dfaf0005a16449c000e08000fb019a208040034e6000140837e410000e8809474883000260bcd6cd000004805e08025f9036888807a084566b00005c80ae08000b508001f7054929007031d4180018080109101b8588042080a5d3001734805c12646c00708b850400380801d09033374800a080074b5d52c8803c080135d00c3f08044080011b0216b88034607b600012080167500126c80a40801445249d6483d6047e68006c08050450108908096b002a4005008023f300109c8048080013908002dd02625501f808007b500202c81140eb8bc00060df75000160800d0f02b4ac808a58197000f00802f45000690803617676c000895cf1400880802ec1005664809c,
  0x98dce400500800aed8d485c809a08001c1080080f00a0f9004215057c008a07ce90004a8b29f400345208cc006807d404007e08291f10000b8847e08001cd00d014817a02e9f8015c51c8400098080787700deb0808e207d140018082b8970000cc80320804be9027e60802801ecf0008601da1c0006081dfcb000d8880068753ec003c2b4cd4003608035bf0075b8800c083b0170000508078080010701d600801e0800503016c9c801c080ae4d001f8c8020026e6c008e0b0b50001e706644008c080b4650001dc80281a2e0c04340fa0c40096087ac390000688124060f90000ca27a58000884e15800700e20c800260dcfb400b4041a64001e30a1d8000c08a620001e29f1a400120800925003340809408b92b1000048817c79fd2000049ae58800a833538801680aa5c800a8,
  0x800dd542f21080a803e8e000b008692390000808004145f68031208181250001bc82fc08001f300a5f4802408026830dffc4804014ff04003017f6c400121b6a500020080009708000ef0194b1001e0800737080ad4800408d2c4001a0c195800400801a2101c4b880360804e3d001b84802c069c2c000602a62800bedb167400b609826001080808a77000bf0805e08000d3080011b1049ad006006f384001e08001390e827880c808001fd0941a880e208014a101854c80200c02c0d00000480120226a0005a62c26c002a080159b001d488594082e42700005080287494600030cb43c0000208039af02a2248070080037101f68c803e08e56f9000020804c08122750001688018b609e80144080442901497080feb96a8c00340830ac0056080079f0dac00807c0909d800540800a6f03e9a0801a27e1dc000408003f10908f480507df15c001608000c71d1348801e,
  0x1499a8005203954c00c6080076d83ee7880842464500030080033b04419080480380a0000866a250005803d0e000544c4a48012c0804cf30089a0801a0883dd900008c803009e65c0096b42ea00016080016706ac5c800e08017d5005378814408316a9000170804848c4c00030080451300da60803c080194908e4a88034096780000e243a3402c417be14030c0871af100009480c608008c3002eb8801202a04c000a080002f080004f05c401001e51b3ac001a1644d0001c29e998000c076ec0004e0801f010009548056036f5800220801795005ff48044080031315181480780805eb7001f54805a98eb0800820800241012c3c802a080205f0124b08026081196f00058c8022a178a000600806ee3000d2080c20803481002dac8120100003b08000e5054c35000a0845e9f00004881229ab0ec007e03e1b80006080a91b001e048028080033b03d044801e,
  0x800761015ef087a804a4c0003c081082f001068800e080137b2e5a34803c2b3084006a08073df001fe0800c0802ab901fcf8802a08002cf0730d4804e06c9480006127a04001e056bb0001e08003fd007674808c078164002a0805f350007a88004020220002408000e5080013701c9090062c1ca54003c038764001e1201a0000c0800d03001ce8805e021b7c00307c83e4003808037ab005a5c802a3d89980022080dda100027c801e037248004a0f7b44000408014cb2e4184803c07be04003223e91000e2033444006608180490001e0801403c0c801ec08003b9058be0817208001a500c3fc84a608008bf06049080122c833c000402ab040024080100f197274800208001e7080051100d62900c60801d530051a4801c08000bf013d348020081a23d00080c8016080085d24f528802608015c501285480a008003f100b43c802609d80c9000010804808080f5010ae0800c,
  0x80013d18bf108080034b70008a98968c018a389fb80062053f0c001c080f2db000bc4800c0802e370038f4807a08001c90ba28080060ac03c002812a70403200d084c00660808bff00633880cc31138000240be7f80004080b4c7004d1080540800c89012ac8800c0d8f9000200327700048082dc01000160801c08000b30800233028249002a070434001a044660005443d40800280801e6d038e9880120a6c4400fc312ec400ea1e298803ae0801a2f0a026c808408fbee700002480620800301049d90801603f27c002608016e5204d8880040800cf7008670804a08587bf000044803c0801ec500e6748004486b1c000c08041b70019a4808a0806187011f708048080909b000d8080320805a1700c3f48018100006131a3b480240a8a6400d6082591f0000d8801a08fbac010e03b3c8000a102dd4002c084c5c0072b2640800e4,
  0xacc58801185f8f98002607f844000a080e2bb004e78801401bfb000d8a2ea800012161f54008e0802e7f08604080120887c5b00002480121df9e8005a030d2c002a08017e9000ed080e481751801020800191842bd48002080bef3000460801e16916c00280387fc00500800dbd37df5c801208001150455f080906d3810004207687402080b253c00ba080acab001cc8811405b68000720c73ec00921100f80034080008b17d03081fe0a8024004e370398024802c0c8001008006110035e8800e08004e101d78c80060817b4f0006e0805a040b64001809d1bc00240afdfc00ea280a200010080042d0cfa80802614e6f4005208019cf004290805c100000d08000c5af6259400a0804f6d020b448026020fa80078080268f0a1f68802a9279ac03700800fef096c24806c0801387002274801e03f8400048,
  0x37050004414c8d8000419026000b60804645004d8c8036082640b000f088046096d1c1000024802c080184d01604c801008002a10112d48018094f3db00000c81e80801f4b00538480d6080022302d918809c08006f703eb2081d008008c30150808028de0450006207fe94000a0800dc71340b88032081a65f00046c800a34f92004f84ddcf0002c0800b1b0b2a7880600800c1195a508802208af33f0000248084da85cc0048080013d1294d4801a025c58000c069050002a063b4400760810b9b0000f0800e0bcc0c000a4da540004e087b3550000248038b5f96c00840347ec000408000e9019e0c805008f954010208001611a5580800645ea4c0064d4ccc4008408084af00353480aa0801f99003c5080a008000353c69f080620800ef90053cc8090853f6c000a08008711ba908803e080c24d000acc80280965c4008c08aab3d000034854a08006fb017a60805c,
  0x13b788004202ae14002801b48c00420800a1f0017708036210d1400441a678c0012081c30f0001b880160557f400260526c00004080b1790028088018080001f08000bf359299003e081d2cf00026c800a0802eb1000708801208063f5000f9c80ea0801091024000806002dcc000147768a80036400ba401020801367007648801c08002e7516b108024080179b1fe9a88012787aac00788db9ac010243c830008c08085e1000208800c03d46000520802821002afc8006080041b086b50805a27e46c004a08079d9008e28800408007cf02286080382d86f000045315e8005406684000060227c4010802c7b4045e08030d702663880d0167a780086080098500ec7480300800083080014b04874d00166a90b0003e0816fa500043480541cbeec0010082dd0d00096c800e15eab0000408407870003a8803c0800083080057703ebb10026d2b2fc000a,
  0x98e15300000c828a080835100049080c408008230419288006193d9400140cbfbc00180801c4502447c80240921a4000605a7300048bfa620003a0800685cba2648350080150b07412c80be6cdfb0002407fd5800240803d19014dc0800e0800b032b9a14802407786c005411a1cc001e020fc8005802b758002a080025f01422c807e038298002a1f067400e6437ab8025076c63800180800241021d3881ee54421c011a08073030085d88006080a3010001cc80be080003508421080180802afb000540808c08000e9080010f058019004263c6bc003c08003fd1de354803a080e22d000be8802c0800e2113fae08088080028700f57080662f24ac005008a645900008c80820808f2d0010e0805c03197800100800db70070388054080008b080040f02a7e1002a025f5c00500d295c00780340f4004008027e301814480ae080034703ac2081b809373005c4,
  0xa1748001408000a308000c50b0771000a2e43ac002001cf9c00be0800aa908e1a081520817b870003d4809a08023b10a666880e626ff74002809fb86b00000c815e0800199009c10809608097c30001dc8060080083f0056a4802208005fb0048c0800e08017ff0030f48016080103f01d8088078ba5dd8001208000e301afdc80180801a8903b4e4807e0aeca800c20d7fcc015c093d0950000148502a09d28004802d9a800440cf920003a08004a30083f480080802593004954800608002cf1067f0801046e150013808001a508001b704ecc100326ce8840228cce6cc002401c64c00361cb1480022081bc4007ebd4f08001208002f560f27c8078080eacb000594803e08003fd00fab880220801f4905f364803c8ac1ec000e080059f034430801608001f30338ac80c60254580030039648000c0ccf00001e08173ed0003e4807808167cf0001d4816ec829f801da,
  0x807ebb000310800a16f2cc001e5d780000020417440012020ab800c40801f1b08865080260802c2f001c54804608042f10007388092080be27001654829e3d6ed8001a0801b91000dc4804008015670053dc800608022ed06ee6880b433aa1000c6080bb5b0009b48170080011533b594810e08006a173f6b88022343fbc001a080bfb9000f50801c0d330800020800f470a7c24802a203c600066080259d001eac802e08002410071e88032260da4000a08000c7043440800e08000c501a5dc807e2d2c380226066954000e08af2ef000040801cdd45b800249498c0007408015290d09b881de0da34c01160821187000cd083ca08002ab0086c4806835c7c4001e08003ad006dd080460800dbd2487e480260800fa1014788801002b488006e021b6c0004080502902d7748084216ec400325c978800880805d4f008c28805a08003e500693c807804167c001e,
  0x8e6fbd00006080500800313020b4080ea08096a700064c81440801a03078ae4810c080071f099e9481f40647bc0012179740002803baf0003601c83c00420803acd02af0080e0020cc00166080036d3987e4801426e42c0096ad516001c008000490aaee08060080009d42ed60800e08053fb00086c801808012d10016c4802e09f198001415d81000b408324fd0000e8801008002b309d338803608014a100825c804808018f506cf0c802a09aab5700001881f2080025909b58c80e601fb58002202b614006803416c007208062e90002f083f008001b148035080cc0809ac30013e880040801c1900ac508098021020000c5f0458004808026830092088082031e24004208002cf341250800e0802e0701a32c808a08000a789e88080c00dd0000268021570001885d700003608002e708003d700d285002a029f4000785208f000120cd20c001e082c94b0005708050,
  0x1eccc001226658000840801393008478802c02c9e00118053010000c08000c5039dc8807a0800425109c04805a1751f0015008004494a9ab0806a0922c0b00002480127ccd28008008006ad0034588034080003b0800059051f31006c01aa18003e149c7400341b4f4400080457fc00a80801e3d008e94803c080017b1160fc808408024b501b40c80460802141001668835408000c5754b60801808105cd0058b08002080078d00643c80a002b23c0174121a040254372fac007c034e2400060800ab52f07a8803808032ed000ba8805410ab40000607a2cc009a080008303c300802c0207b80030080a2c5005de8801c080737f000f90804208013eb00a56c804208002831065a880d408001d37612a081500807aa10056c0813008016d306c720807a080023900c12481e41000059578634803603fc18000808009439bfed8804008ecba5000048808c05a01000be0809b51000234805a,
  0x81e731000b28800c36a1d000c6080006508000970bff950020059edc007c0804d050003cc804808006fd0608c4803ece97e0005808034370006908030080022d5497b0806e0dbd7c000c119a2c003408056e7000354805a080015d971280803e0802047075884809a0800097038bb0820a3ca53c0096080431f018150801406317800d0080c7c1000498859a080099b0043d4806c08009e30e7c0c8002100002f0e0d88805201b2ac001e069e2800440800a99071170800c080033708dd18805408002d7294a70801e0800db74fb704806a379f8000120258cc00121cf36800082da46800d80a26ba7000008800a080135d27957c801208217d90009c0801407ccd8002a5fc194004c084245b0000b4800e48bfb0001e080006b080006d3dfe5d000a0636c0001a0a303400660791c0002408057a1002ab880d80800b2344eca8814e08012470017f4848298435800a20800a1300e9bc80a0,
  0x86306800764db80c0038cb4a0400d6080092b0198608062080018d042824807808006bb4c6fe4804611e8600012417edc002a0423d8002a0800ab52d76ec80060800869051048801a082cea500012480102c3274003605fe68003808000bf017ea8800c0267800364a76958000c08003d100b520803808003fd017c308004374d1800240801b410011a081b8a7fc50024011321000d0080335b025f508038080f7810001608028080763d000390800c0800fb5296328800c080121d0409e0803c0802f75043db881380a414800f60800dfd02e3ec800214c6f8002a08044170015d480240800ae514cc74801e8ab8d00028080001f705c60800e080161b04f3cc806a0802e3300e79080360b150402d840ca84038a08034910065c0814410aff80010093d98006e094e87300001c801019bb4c000e409880002a080028d01b5bc801e080033d4cabd08034,
  0x800089025bd880369c807c0018050c04007822bbdc00c61763d00012080476f009924805a08000f108002f9042c79000e4e7a5c008e03c600003634857c002c080b0cb009824800a131808004808d4e690000188086080416b007b2c80c4210b04006c080055d04bc0c802408ba6400180800259007824808a0801253062ca0814c07a0c802862450ac0294366ef4001a0809ba7001160803608022e500158c800a080ca7f00012080180d08f0002a08183b9001a64804a0e3978002205d63c0032080083f006460801e0612bc001601fdb8000e0801e2f019e64804c094e40b00000c8030080022d4bc294800208022bd000a60806008004d56ab62080540801d4b0007b880a608202fd000e4c800c0800a21006174800608004cd068d7881f40801c090f34a080160801cf9004ac4802008079730093c480c61b18b800cc08099cb004610826203e46c008008001bb98cf148372,
  0x242cdc00a43ebb44004e0800515009da0809c08013d91dafb8807e30ceb403b2080e1770034f883ae092a819000024800808009352abc8c806c080025f010274802e08003a90816d8801a073514000403c89400420801271045d08803608192bb00078c806202d1a800e2023c4c000ec13cb8001608005997281cc800e0801b6b002e708004100002bb2ec4880600807063000a388072080011902340c804862ff9400260801b65000e988012080149f026c8c807208006790118c0807840af9002040800a751669588414080033b00736082040689480066080013d07544c80660800a61003f808012875e0c001008005a79c22bc802c0800dab0612f480280800871012dd4809c08007ed001df4801e1ecba00024062268002c08010bb01ac808070b3be6000b44aeae80002080b1a900028c800a080003b159720800208009ef2c77dc8012080599f00ced8806a136e540036399d980048,
  0x801fff011ae480260842ead0001c080600800e9500128080641e7f6800aa0857c55000034808208000c105a7e08018046e30020a080298301217480b4080082902682c8158380b2400060817cf300291880480819f43000868804c68b4d0006808015b5001f00804c10000110800053343ae9004808026ef00967883ba0c6c840114081378d000294802c08001eb06436c803c6bdf5c007e08005170185b08012ad819c002a08003b3007f58800c0802e1f002de080601528a0007c08021f102b9988014313400002e8ee894034808277ed00009c80180800b3f3d533c8030080949f007ecc80020800eed031a80808e08095b70085ec806008002812bbd44802608046b10031b8800a52a0dc001a04e910005409f11e9000008801847dc38006c5fd520001808056ff000670802408004cf0c7448801802c0180012080177b0e636c801008011c50027e4808c0bc684006001cd3c00360800d550014308016,
  0x38000026f5590c00abf877c0098b0cccc002e080041b0037e080b0943d00013207c90c0106ddead000b022429000700809da5003b1080202d35500016026274019a080016f59d650801c0800e59001c08800c6e3820010a0804be90019b4802a479a9800c659f9fc012a0803bc30004f880200801d7b03252880b2080c89300578480140814329000544806a0800ceb009bb880a84b3828008c07a81000de063f4401720802011074fd0801208008c317e8848002819f0800a6080038f00b96480142412ec0030021424001e07551800d80802f4d000908811802815800620846f25000094800ac6ac8000600800089208bc080d80801885009f3080300800821b335b0821c0800095044f8880ec161ba001ec0800f5901a6a8800419554001f40de0e80018080154104d848801601b51c001407dfb40028080001f0800059849a2d003c,
  0xeff780072082745d0000d481180800d69008ed481201f6224011c7ee7a4004011577c003802516c014e08006071a4cc0803e08004eb00440c806408009a90030fc823c04d7bc007e035768001e08249850005bc80060805747010340801804e0d0011e046e0c00360be1e8004a3388b4002e0a927800a20800119073cbc814019adac012c08001c114e5ec80280842e090001a4802a05d25800d208022db001ddc8002d238300012080038f01c54c800675d4e000528a6114003c08067130004ec802a584a90001408047710044388066570f5c03ac0836b45000084800608b9701000078806e13f5c4003a080a23100028880722b644c009808132af0003f480360ead1801da080040f3d693c8154070e0c002406d7c401821e0f20000627a04c00de0800a3d0056f88010080020b22aa48803c5affc00020,
  0x800b5106ed0c80080810753002bf480280956043000024803c033a8c0006080007160480080680805c4d011510825808043e1000b80865a0804e2b00137c80a0080086900219c803608004691b3060802a085349500012c802c0cbca81000004802201e81000200800fbb03949080180804fbb02084080040a73880042121ee400420800bb900a7d0800c3d3668001e3882e400440801ff300e0ec80340800049460d04800608ac7b700006080383f4b500004076c68007a08026270107d4801608048cd0015a8810a27e474011a09bc80027a08052eb0053dc801a0801a690dc11881d401fdf00312034cac00b408007570624c480301fd29c000a080015d04a7f080083feda00012098d040016081dd9b0000f080480800b8d2d6b40803c0272580074080047f0891a080281b72f0000608029ab0077ac803644a3a800240800af3048870807e0801e2f104d0c827008012c1088524800e,
  0xa29fc00380817e7f0001548070080284900e30480320254200042080963100032c8048a66c9c006c080132720879c806408007cd05ddd4805a08000b517d5e880240d3b9000b40800a1f0188888038080658d016dc880c64cb0ec001e1fb9d0004601cf1400f60802eeb00be08802cb098000004518c88004203822c000eb6f128001208396a300049c802a0802f510042a080fab4504c031208002b30301f88032a02844001808062d500238480600800e270282ec800a0801c4f007b60801e0441e400020899e0004818b1500184080382100043880f205303c03405d26ac00d2082d689000180801a081962b000f14800a0800481071598801408024b5002350803a080136d00174c80140dfa14000a08013d500e3a08098080035b004c9080340273d800740801a930df120806008004c705dfa08012abb6a4003c54203c000626e47800ca,
  0x813dbf00020480060803c6b021450800204930400160807079004b608020080489702a92080d608d7e91000054800e0800335004a98800a02195400122f3820001e0800463006144808c0860b570000dc80163c9a2000487319d00128095d800244080046923f5c8806608007bb00d3148066904860000608004ffc2d2c480ea080001f080004909048100f60800b7b0241bc84a00261ac0010080083f25d0dc800e080009d08006df0181890012080296f004a54801e081393f001fa8804c080155f010f2080500806c7d001880801e08f3eab00003480460800a21005808802421c09000c808004e1027520809a0e78dc01880fa0640036962f9000540800419028b28807208024d700c17c80060804285000fe880220803341013eb4806602d018001808001f307e228807e303b64000603057000260801b251e018480a608e4f130000188078059d780134080328d004b2083720805bf10005fc8076404d3000de,
  0x8019db14e7b88036113c040014020554001e08083690022e88046113b440006075e40004a0801a0302468c8004080aa71001c74805427cf24022808123fb0018e485a80810337001ab4800a0800ae500295880f82805c8002a02b13c0048a9db9c009c08285df0002bc800a0800d81018a388066080009708006c5030c9d0062062ea8001c080341b0103e08018080021d067a10803208047a50040fc8010065ae4001a03c658006a0fcef4005a40b0f000020806a91000a34803c0800f4345b49480240800119080059902ca95000608008bd039560806c0805fe3008338801c0803aeb040470808a08bf1400ec062bdc01620801a05016e2085f40802239106078800a077fdc00120800da30eed408050080019908001b704042100541db0e8002e0e9ebc007808017230094d480b6080033d0296c080c6080002b077efc8028080233502a7ec80480800679029c64801a0801b550057a0801008000294c3f808012,
  0x80055d1e1f7c800a08229810000f08030084e03b00009080e011b450001c080d685005028804401fa30003408071950006188012089444d000054806008007db012774810408112eb0015ac81689a772c0166080028108002bd011ac100f01b2b20001406215800840806fa300cb508018080020901520080a008608bd0000c0804a9c0c64007e7e6bb0001608017ff060c0c801404e46c0016080832d006030809604efb4000808016d31a8aec82820805d4f0117d081745f1938000a08021b30068f4804208019ab0b5d10800cbac79800840809b170006f080f60803d85001e3c80d408014a1001f3480e405f38400048eb504007808001bb0800593019dc5009cb3103c004a082993500013081da04f1d400b41f18ac0016080597b02e6f8802008008a5010808808a081d785000244803a06d6e0002a0812ee7001be4800c08134050001bc80484415ac0018687804000608567df0000488060,
  0x802eb100178480ac080032b0195248186021dc8001e0820f270008c4806c05463c001863c8940014080060d186a548012844228004c0ab240001417dc58002a1186cc00280802db308477480200800611849f44807802ad04000a1e57f000260800ce3002c74800a101c1000b6080161500331c805208000a30c7d4080140803577002c78803602d5fc000c08005db7a8424800c08004d508008bd00334d005a160c28004e08017bf099fac81840499ec017c025c5402340800b5d0097c480120807e2b0028a080b40800e75001d38833c0626c0000a0800aedc590648054042dbc0012080018d08001910535210018849b10007406d268002a08011271e64f4806008acf40022084f74d0000308006085b48f0000cc80660801c3d0007f8800c08000e508001c10b6401002408070c7000318803c0fd140000205ff8c0022080160f0e7b88804204455c02a001bb7c0008,
  0x806fbf00131c810e08004636ec3a880220801241006444803808327e5000434806008026ad041f3c8072b2b07000307eab700024080c641000338800c0801981000cd08034080017b080023b00d579003e023534005a0802965002df8801c1ebc40001a887d5c002ec93930007e08180ef0006548044080082931b13c859208000a72afac880c60817eaf00033c80562a2390000608007e101ab4c801008001f75ef524804a080031315b6b0801008046df00087080180802329000cc0801a08d20c00a8080dc0d003af4804608004ff004ad0807a15dc04003001c76c000a082beb9000b88800e655f3c00840800db70127cc805a0647900010b73db000d40802bbd000818803aabb3dc00441c1944002a08007cd2b9328800c0801f49007b40803a0800067255b34802c4f8b140024098bb21000014805808be1c9000054813a0800e6b35f248802a340f9c00a60800b9b008778807208002950441cc859c,
  0x808dd9001364802e080503f0186908002080005302ec84800a5a3f480012081890d00069c80d4080016f3bec3c806c0802bcd00097c80280800cbb041c4c809008015112394b4815ecc2ea8047e08093d7008cf480080838d2f0002bc80580803a63005544800635fee0000608016f900c3b4815c08f37990000548006137bb000320846e4f000284818c082602d0009c4801c0805c0f000edc802a080058f007f08800203a96400b208000471627e080081409500018080f9a30016a0804e1688fc001e1a5658005e3fa47c005a08029d70020b880aa08055ed00b60c8024080b27b000a6480ae9885e0001cb334d80050858f98006408001c96a530080ce0800a9f511eec808e17c8980026081124f00065c804608000ef080028109b67103e408004697f6c3882601df9a8000c08083b101661080600800d852875308028080001f0fb040802c6d1b280078080122b0021b8800a08007370045fc8018080035f08006d9004f2d0038,
  0x323b400cc06bffc035e0800cb500ac80819403b438006c08048f7003280804e059a74000a03c87000120873f1300005480840800fd3010914805408002dd0345cc818c18cc0c00140440fc00780c0184009a0ca06800780800dc9349a28804e0ab7bc001a02be3800481a1b48003a1c64f400b6042ec8002a080c047007054801e21fd28002e0800a8112252c80180800a570860348050dd45bc001e0e1110001ebe3bac00640800bcb00776482063b4160030c1ab738026a08007d3001f348034088b80500003c80200cc88c00100802fed05277c80140817c8f00011c808e08003a11c78988008080024b0101d8814a19db7c0048080072700490c801605a4c8009c0800329350a90806608021b504e62480480807d4500e154803008003fb0252248012080010f04e81080420801e8f0323dc80260d6d200024bc66380036,
  0xb5ddfc03120800cf1001578807e45a614002608019a900bb608006080b62900726480060372080034080094f4342e0800c1b44e8006008018850ae0d8803201ed84017e0c79f800601c9ab8000e080032907e85c818605254000c6080058f16fc24827004e31c009a081ca7b001aa080200800bb70cf3a0801205bc94000a080023300aa588006080ce9900165c80420822a89000bb8808a2ff4e4007208007130268208080080098f1e06e082a0087f0750000e08012084b03b0000dc80340d99bc002ad9578000540448980090a4d4c8001e0800463052b9c80920a01780136163aac001e08003e501d2b0801e08001250862d4803e0802669014c08800ab4ede4005c64802c01560806b41015580808808010e7004bf0804808005510f4c20823a73083c00300813bdf00029480262b54c0003c276e1800526d3a1c0030078ffc0038,
  0x80018d314afc804408000a327b68c80040675e40026638eb8003c085909b000050801c08097eb00079880920811b810000f4804e0809c350004e8801c02fd0000143eaff8001e08007570038548070080079f078a5c8020135974000a080004f080017503f739003608035b70020dc8032277e5800040538b000080812e7700028080f408dcf3300001880140803d330010f0800a086d61b0001d4804406c394001208000251b2a10803c08011630c1b88800a08000d38062a480260e8dd8007e037594055e7331e000406146a000060800043082164806808882b300002c808e6b3838001408003970ffe808288083bbbd0000d0809c0a725801860850c930000348060081799b000134800a08003f10f22c88006080131901962c801e241710002a08025cf00cec480145c78d400a008000a3164c04803c0d14cc00de08002bd11bda0801a16a8dc00287cb4ec003c0803f3b000bf4806c,
  0x8338e900005480360da550004a080ade7002b7c80420bf0f800b808046790026b8809228fe2c04aa144a90020a08006fd005f0c803c133b64001002e98c00360800841005718809c100001d6b8e60803216815400d2aad368000a08013370173f480660eb8d8003008000a308002930c9f190014080055d11783080520b6c04002a080ab4d0051a8803074e81800020800347006404801e08678470001a8806a08000e301b2c4801e080022d00d908801e278db400442281540034080017b08001a50faadd001e080002f08000ad140be1000c05fa48005a0800f59029afc803806a94c00e21d6220002408009a9013e488072080074f10488c8018080033b1834448024080946d00036c804e0249600062082c68300008c805808a5c7900006c80360800065080009d08c7c1006c0314e800540cdec0000604b1a4000c949d34012e08071ef00034082d40635b805be080051b02fe14800c,
  0x3c86400120816e830000a8800c0af1100008391a60002a0e8b2c00060800097037a00810202cbf40040adbc440002035b780004078ed0001a033344009a0df1b800240e19c0000e119cec001608710330000788036080815300224480620800a6f001c5880280800f950053588050083a64b00012880823f266400a87f0a1c000e080574d00bbe880100800cfb1a67d8804808013af0012d880268566b4001c08006d301cc5c8014183494014208054a90053e881b00ad8f805940232800036080094f053ff4800e28505800960800dfd0033748028045084001e0e28c0001a08119a50003ec801e9d7630002829988000060aa4240090081a85d00027c801a0800277006860800c7fbb08004e08002a50a247c800408035990004448072843a8000560800bfb0022cc808a0655c00034110298001e,
  0x8007d32f7820801002df0000ae0800b7b1e7dac804e08006476a50a8805a08001c9994c8c802a080775d01b60080bc398108003a11d5dc00128c06d0000c080e575000708804805ae580006080080f08008f90025750002067e0800281ff33800080803e0903ef18800a083cbcb000054800c26b4340084c956ac006c080030502f79c80e0080009d040ef4835272b26801c8080163d0426a88104663f500270080032b0242b08022a2639c004a080277f000fb8802e251b44000e08126410005608012080f0c500229c8082080028dbc2c08802a361c74003c080080500941480142f0ad4005873878c0002080a04f000350800a08004810782dc802008009ad001a3c8004137f64005a0814699000840800e0800c73009d04806007a20c005407037c001c0288fc017c03145c002a05d848010072acc803b608000c1104ef4839a080017f00ddb88036,
  0x8001993e4f2480a808325c000c05e014002401f254000c0801a8903602480263626d80004035a300030081c6870002d0802a13953c00ba080062f053f5883c20801cb500116c83104dbd94008008052c7001a748058080004708000e57849d5000208007370d9630800a08000e30254dc803e08006b90025008004080357d000558811442585000b408006830258488026080d70b007ec4800a080030508920880241c344000060800dfd07992c8018080130700f15c800c080b0ed000564805c07b49c003008014a1003cdc8052080033716da30800c02d3d8002c0800125080025703fdc1006608024dd0ba55481683170cc00f00800a850059ec805e080148d23176880fe08009850137bc80461e378005040801de105b0c8801e0811939000ccc8080080cc4d0004c48040081267f00051c805008013f32c3d2c815c083550d00004c801e0800bb9031898802408004d52fb46080109813c0001e035094000808018b90016b4802a,
  0x830b8f00008c80c60f4700001e080228702e63c800602b4180010080091d0026e88036277434000608003f1004920800c0e2db8005a0800293080039700ba250026080f6cb0002f8810608526c06f008008db01c65c80d80a020c009c0c58140008070b04000608005c9004dd8805e0826239000f6c807a080025719b5688046c9f0cc001e0801a2f0010e0802008231c50001a0808a08003a10283ac807c080011b915774800604c42800080800ffd20bca880543b18b0000c08005810e0cc88076080811d0067a480200810843000ebc800603d7c0003c0800463009cb8806407bc00005c07fb08019808002a5bdf538812c08008f5001cc080c005c9c001740800083064b28800a747ce400ec05ad84014a0d400801da1a540c00900801273006ecc801e0827fe3000068800c020f30007001f6b0006c080c719005c58801216fee40014503aec0040,
  0x803afd018db080e6086fab50000a480ba842ff000be080385f0004bc80fe3d805801a292492402a808002930800581005e4d0108080bc330069bc804c5f3c6400663b8dd0005c0800ddb062ab8809aba1cbc003e0803daf00269880040800aab014a60804e07ac1c002a8af330005a0800ac10a87bc800e080006d08000bf0b07e1008e08003b301e5dc808004d6e4000405e4940014151d840012080007f0800133430491000409c468001808002930538c880668f334c00448ae02c00be08002cf00ffa880aa203584002404811c000a613818001e0307a40056080049d0b94b080040801acf000a0880380f075802e8232528050e08033a100a5cc800e0c1450003a08002bd21b6dc80e40938c40002082ce6d00005080666ff0740010aa8794001a094db0001c080094d08f92880320800c250ae5e4801c04ff74007a0bb498004e,
  0x3dc438016e0810655000704801c080030517fb14802a08007c3005b20812c0b320802a2080552700226c80660802c9f0b6828804002ca7800620f4fb4001c08002690f891c803c080031d49e954808408003550066848020080cfef00019c8004080d535000ad48092052b1000220802b8d00818480320f594800e808000e5080016f018d0901c20801253004a4c802c080438b01434480220800265009dc880180802ae3000df8809202a59c007208025810740c080760809e8f000e4c8030081cdc500060c800c080e6e9000ce48026023d50002e1446fc00301cc4ac010e08000f115f94881b804ab18009421eb20037a1b772c00ae0800d4f0429b080d8080d8ad00082081da53a80c002e08004430da9d08018080067950586080180814ea30002108086081d7ad00182c80a8047be4006c0e730400040800ef9008e1480840964d6100000c80061fed20001e0801b5910386c801208066eb0030008018,
  0x802d49004cb0801a30c89c0006080083f0023f0801e080127d003df4800a08001e755ed80808008002a50800565006381009a01f77c006001e4a40060b8b8f402ae08019490789b083840741080072080021d08003730163ad039601f718001008003ad01a5f88014080030100d33080240802d61004478800a080089f8314148006084be80026167c7400160801145089df0808c0ffc08000a0806ff1001464802a080089b01683080488a56a000c28254fc0010086d92100002480140b6ac4000608c398004e61a68c000a0813633001668803c080163301e8a08054676ab8006278e63c00040804f81007d048050d94b6400e208064c100b568800c0320d000020800727148684803a193b78003001c9f80096080e4f500021c80b4080ede30004ec8002080187d211fc080341a47c800cc09ffc000960803cdf000a74801a080010d080017f06b06103662247040126,
  0x8006d3005a74803408008a509da6480060803b23029838800c0800fd31a9010808c084d407000038802e1f2a2c01280800de70050a4813ccf7b3c028208000b502097080f247f6ec004001bad400201cb22c000a082f27b000ac880d2080037300d674800808a03a900004c816c080d397004f5c827c080010d0c18248096080491f000468804a15c01400122396f0004820b5e00012b214d40016082c5cf000150800202dc8c000a080283f00aff88044039ef0004208227b900007c80de0223d000404a0c1000c8080a9fd00b7a0809a080149f000c0c801a253a4800880801979013d58805a075d8c000208000ad080050902179101d808005510231c084dc0801b59023db880360805a67009304801295a038002208125990004bc8012080bafd00033080240808ba30002b880ec1ea250002e0802d4d0016bc805a080064dc559e0805c171ce8002e18f8ac000e0802141011ed08010,
  0xbec1500586080094f0030e480e6100048012c080029308006a30097c100600800b99411800802e6372e400620800371036da0802e080cf0b000fe480240aa964001e04c20000a80800a57119490802a0806fe90075cc804a0a7848000a0ee86c000c0800805010c5c8062249f9800e80760980054080aceb00042080e60e012c00460b43d800ec08026150007d0803a08002f9010a94802a566f58003e080016100a714804c08058f900090c80d405dc64001c0800d0111cf3480a208023ef00087080080a7ba000220800eb100390c809208079f700f1a8802e022be400f8030cbc00d80800dc700190482fa0801c2719e35880a04c6a580018687ca8020c0a52c002ac0803455005218800c0802aeb002fb0801808105850002208010080c7fd0001808006080b567000f3c80c032a7d400120810f73002670801e08000a708001bb069c6d002008009e3009bfc80120800445072b50802a,
  0x8306c10002f8806c08ef84b0000108298080cd930008a0805608003770fe7ec811e0807ba900040882608a230800780802fb30025488076080085f2f32bc80980cddcc002e05c9d0002a6385440012220ab8003202807c0046023448001e0731c4006e080013d18b830802808019b504d040807208024b500276c803054cf5400320801e0706a1a8803a08001bb05352c80fc0800fa705ea4c800c089ef65000024806208027370046f0807c3222a8004a01e044000608003df0054688024080008307a1708052082923300027c8062080786d0002a8830009c2469000008816ed947f400be080122b00ff90800808003a13eea208030080136d0512c0807008001330179a081200816145000d20801e0fc51c004408b287d00001c800408019971e138c80bc9b3a5c0004080207d0010bc80264dfb28000a080075500302480060800223038d4880cc0814111000b10803008000530800151050af100320802a970064dc804e,
  0x8001af010300804697bf0c005010101401f20801df5058cf080a00800c0726b83080a20bbc8c009812d1cc013e08004d508dec080e408042dd00093881440a13ee700001080220801091137994800e02ad30000a08019ab0045848006087df210000308066080351701a43c80e009ec5c006a08000434175d0801208263150005948018080050b059f94805c08349cf00010c80404350b4003608002951ee5f8806208034e100076c801e08c15b9000028809408008e915c6f0806605b6440096081045d001248853676763c002208031f70847c8808608000e9080033d015f5d003a2fadc8003e17ed6c0114080013301e7b4802a0b98700034080474b00118880c0080047f968058807808006fb0c10f8804403a6d000a602d144003e02a0580078063da80016080187f0d62fc8006062a0000020800251017a34801e08082b5003d40808220db04000c0940d5500000c81d60847e8100012880a8,
  0x816381000a40803408016f71f06f880fe08000f1080041b0408ad00b208000c701cd5881ca080009501d3e48070882dbc006c08008db003ad4804e0800095493530804802670000120801223003054801a34a318006c080ca550004d08012098e11300001480342a5cdc0006080064900844880740801f75001370801e0516ac0058080096bbf1234804204a760005a08002bd01218c800e08025ab001cd08064b2ef4800060803c970020ac803e080006d07c4c080ca1c86540006080013d08001eb0aa2e1002003d220000c0801ac9000ad880603e187800640800c618ace40825a08c93490000148208ab005404400818c010012dc8070085764000c08521230000548006080010d1fbd98801a03ece4002208003f1031080802a0800a1300300c800e0a3e9c1000010807e080763300625c80c60801d4b007dd88006027c5c000608001b104123080162bb93c002a080366b00fbd080300897f8d000030801e0805bfd0005c480aa,
  0x804c8d010a88801e083e81300024c802c080496300299c80a6035088009608043ed00489c806850ee74000a01bd68016e08007bb11a354801a11cd080012055954000a05c7f0004808002a12d5fa0820a0620f4025a60a28800305625f800300800409548eb8801892aaa802080800371009f78801a08007c30ec89c80ae08009ad007538803024f638005a080051b00ab1c801e5b77680016352224006208042550205d88010080a5c1000dc88014080232f00d280805e26d1a4009e0800c25136708823e0800e4b11f9648012756978003c1942b000980398c0003c0807d33005ae8804604274400ce0808ec70119e0804608000ef08e4f4800e0804b77000f088004101af00002767104003431f6a400061113d800b4080b46700b0d080e08de470009408e1f53000078844c0802b69005d70807808006650b5d608004080d5c70023e8802c,
  0x80069d00641480440808747000af4801e08001910299a8808408005ad08008cb002ad1017208001d3080030100e13d005a0c5f5800300800f7f5b5af8802c0813711000c20801c1bf82800a208006bb4add4480140501ec0082080016f1c83188062080010708001a509cf7d003c0800a4902ff6c80180b734c001201e838004e0e51b4000a081449d0035e8803e17ba2c00a808001b7017b24800c08126050005cc80060c07b8000a21369c0018080922f00087c8032080fdc9000160819208106d90027a480420800455005078800c3277a0005a0d4e9402d608001cd0800337011481036a081340900023480080e7fa400ca080022300a54880506fa7780034082e0750003008032042364007c07836c000c08000c10192e48078083a23d0005dc80320801f1b0d6b28803a951a2c023608196d3000788800694d2ac005e08000590ebad0804483d4b8002a8bebb4001006b27400020996edd0000108034,
  0x161020005803933000860802c810457dc838e0800d790196f881520855ee300008c801c082c93300039c8002090b0070000288052080094d0112a480060809cbb0012a8801415da300016080026b08003fb010465003c080139d0095c480660292e0002608007130225c4805a0362e000c68ed13401e40804c330007a480c60800de50e0c4080c832609000540a7d453000008808801cea8000e08008db5d593c8004286e6c0068790d4400e208004b1006fc0825a1058ec021608004430079a080182af590007008002874760d0802608016d3006bb480889875f4005408005bf016ac480660801709004380804a0803899023f5c801c08096ef001b9c80560819a4d000358802e0801ad706acbc8090035724018808011a527f344800a3a2f78005c381fb0002a08001c100980c804ec6ff4000fc036fb8001c05ecb0008a08004cd07f134827001ca4c02c437038c006c,
  0x8051a10299c88112287c1c001235838000a80800dc9049110806208008dd0019548048d9dec4003c080075701f52c889a08281710002f0801608015c5003234803808019510a8bec8022045ff0003608437450001d48054080015d080022301499500260819a3b001810800adb2e8c004e0801d870183c08068080014b00b35080fc08006cd080080500231900100ade08000c08005bf0053408032080faab0003bc80100841ba50002dc800c080005303f00c804408067790065bc800408020fb00c0248060cfbb5c00b40802ae3010d1c81a6c2236003400801bc5000ae080480802135029910801a0800b3f003e6c80180818dcd0021a4801208047350003f8802a16e19c0010080af2b00099c800808000b5080044304096d01060800e27014e38803c0818569000f0081c4c56af800fc0adf80010e01c94c00420808dad003ca0803a981f54002a0b76d800540803661003b70804e0803a150448bc80420794d000506d84100048,
  0x8e4f000101f5db0000c0800d2b002a48804208362d500039c80200806c8f00134c80340800cb9005994808c0800a7f55d51c80ac08000a709df1480180800133035dfc801e0801acf003c90801a616ab4001e315140000a1bdee4006010e5dc00180835891000234804408028d9037ad4801e6cf2480058080e753003f48802023c2e8002a08d3c8700001c802e034f0800840802afb016f50801edb1d1c004816e0b4009e0e70f8005208bc7a100006c80180806785017dfc80ae7720380084080abf5000b7081e0080042d20e6508284036668050e2c141400da080014b080062f010569000c080107b019a20804637980c00069a0bd8003605a594001208011594511b8805c0800e573e0780801c2f6fe800020803e090003f48042019f400028085abb7000030800202f0bc00160b8440003008003df341520803e080b57300279480304ffd6c001e,
  0x80175d016cc0804c47af480030bebcd800060a5dbc000e8226e00042080018d08005990191e5002407d1ac00960802185020f488018080a937003a2880f408015f70120308084080049d8082a88030080098902ab5880140802d6501b2808060080002f06724080a0104b8000425dbd0c01143cf1a40002159df00012c68234001c159e64000208000e31c45d08030041090008e62c064002c226fcc05fad711b801ae080300100c5c4801a192b48002854f85800d403e4a00046081ec47000ad480c6080009d0c253880480800115049cf880920dc15c001e080080f8cae48800423a8d0001a12cb1400180621140106082e32d0000608008080247d006eb080100809c2b00c930804208014e311d0cc8056080058f003d40800a114144003c080016f022254800e13d25800720800d850031348262080062f959e50824e1b1b0404f2,
  0x62d55c011805c0ac000eb4ab880028053118000c08007517fafd0802028c090002a085e3690000348018080094f0030748036080281301484080780ff110005872bbe0005a080127901ffa4800e9a0f90000aadd1a400080800bcf00f7dc808a21f3b800163c3384019a084406300014882da1a171401b8081458b00137c805a083d84f000220800a774324004492449c006c025bec03249cec240012080972b009b00800a08077c5006c84801208018e5189be8805c2fc15000403d63b00006080341905b7ac800e08f93f100005880460800779010efc802c5bb21400660e6ed8001c0803775002280802474e098003c08003ad07d04080ec938a28014e173b5c00060210c000360802bbd0872ac8018081d4a30004d4803e08005a70786b880961db0b400d008002b33d67ac8432094b9fd00001881ca0802b4b0b2f0c8012,
  0x833b1d000758805a3def140154080267b03dd4c806e0801633000c808310080077300f720846e026ea4006e100a7800066f595c002e080416b0003c0800c0800b930053b88002163e0400ae08093b30038c8804c0a4c10002425b40800200c1798003c0802f750056b080120803413016e7c800a08006f1d5b62880260cf17c000c0cef54001c0897ab9000054809c0a56b4001a0809fa300023080ac08007eb002208805608067bd00034c80907a472400961a33e00034196b48010a083aa5100067c81360826cdd00043880fc08007cf15fb4080c0080001708000c72a2f4100d8080229d0059108008080082102f78085320819f9d001a9480020801aab00485880660641ec00060816cdf002740806008015831109808006080481d027614801209ce343000010809070ce50002e0805f95000c2480388037c400104da2c4006e08009c72f6b8880580800223040a5880c008020ed007ff8804a,
  0xa73e0003c08bbe890000588012a5f5b400660804409033f08837c089ac004fe08000973a1cdc815c4d9d240002080b69b000268801063ef88002a02a15c005009a1f13000014802a0dece000460800a57004a948008081405d00152c803608001c9048c0880064a14c4001c081678900087c802a21c00000328631ac003450514c0020a7f384004e18dda8000c080f56b00074080180acdb0002a1cc424000c0808eaf001a1480700360fc001e0800a7b718cf88348080042705ce0880324dcf0c00180800b470027d48090175eec023a08059750024d0812c2d5e28020e0891d870000248020083317300008c80120abc9d90000088016080015b307974801e080033710a31080120b822400321c7e18001008005030453188036025b3c015854376c001c095a24000c2d39240014265dbc002e080949f0013088020,
  0x802ab90103bc8038a8d33c00348a19d401b844753c001808277930008e4809a269dd8007e1672bc020408f0ac000208021c1003730805808002511836c080507b746000720809b1d000254805a08006f732d128804608001a302d39c845c240504003c080158f07c524802608089f5012400805e0800815004dac8020234fdc0090b40964000a0814c1d002cd080180800f430013208024080206908f7d8807a08001a3667e3480d21570c0004e0841ff900021480480800fd30a82b4801e02c8a8005a4a25a400300829c2d0004cc80b44ff1ec001808013df2d7aec80106cdb0c01a6080008b02b340802a15c4c4004803d3dc00820801f9d0a063880c80de62800420801ef700fd84801806464c00640801f490232ec801a08002c5013628800c1f8e000048080016701447080280800db7002220800608005933857ac8018818394003608017a5037008802c,
  0x8009ad4ab3e0803640acc400263b8fa8003608060730006d480e4cc2aec00e208027e301b6f0800219c01c001802474c001801d144005e082b981000450800808043e7004600802808000430964b080aa0801da511c7a48046569eb00080044870001808750f100002082c40804a230177c8800c0800d5504af008042bd37040034085495500030c810e0c3d98000e0803103030bbc801807de3c004c4a0c3400180d77b400200801ead000ba4808a08e52b900007080b4080187106e0f883884066c8003804794800c006948800165dd80c002a080044f00c408803007e8e800420802047004c44807e080031d0800a3d004b4900120801dd70307748128080c28f00049481ae052668029008008330885f880060801c33009ca480462ac9c000146e165800400ad328001e08009fd91d94c806c61a064006208014590049c080580854ccd0000908036,
  0x2bf020002a080223104da9c800608002cf1d05808018080cb9f00021080e40800f3102c088800c126630003202b9640066080f367004ac080a80800ddb0511f0825e08004934da52c801808002936f8be4801c0808bbb002f1c803c080050336b7e4803007a70c00360ed6d8009c5bcbf001c40804f6300f20880180272780010080041b0044e8800c0801b3b009de08024b50cc8005a080519702a54c800e080091d0024e8809cd8fc100150984d90001c0f3588033021d938001abfa1c400120862f99000080800a08017bf20e68c801e080446f0003908026080009702650c800a07f71000180800e9b0086a081860805aa902132481fad4cf6000900810c9f00148080ba08005650e7914803015b72c0006075fa0006440ee2800d202f3ac003808003b9cbc4c48048080f06b00643480120800b651e5230803408054c5002b68813808015b5156a68828e50b344001e,
  0xb65f4002808011fb00eeec8018460074000e080cac9001a388058080002f0a11a8804a0800a7b0cba64805437d0a4000414457c002601bd28005202fc7c00020800577081b8080040829611000318801a0806c8300f9d480362562f800041e6b700008081ded30001408012033dfc00421f1db8002e084fccf00003c80266fd2b0002a2af27400580800259007a0482120800727003f388340080095f009df8800808032150149a88034080c433007710803208221c000a080001708001a5254299000e77dd0c00a605db10003008006d30f5970800e01a524006a82092000b00d06c000a6024b94001408000890ace0480700206f400b00806f9d00830c80d8080817f00c3d4807e7d2c6001440588580112d4256c001a037e80000a080201100b76c806008000b302f814801204b37801d60800a1f016c84812c07b07c0052,
  0x802ba30459848026080026bad9578810e40acec000a0820d0100022881260f21e401e803963400120800515005858801e048c5c0042080e7550035d880540e4fd0049c080020b04c4888122025c7c00241f7e3c002e0800ad90575d0802a490104000c19d7240032080298703bcc08006081468700051480640d4c4c00a428a7d400900997cc00104059b4002434d2bc001e08005170187e080300a7a0000ea77484c000c9dba740014038a340018080047f006f74804808002bd4f35bc80d6080336b000d8080080297b0041808116770003c083780803c0d03c030802a080444b001d4c800201ff580042080395b00cd9c8018630d0c002a180ef00006080251302380c80160801241002c58806e0821cd3000814801c080067f00cf6c802a0ae090007e5093c400b007106c001c032db4001408099fb0048ac8048,
  0x8aeec30000b88114080010d021550805e0801ad70324fc82ea021b0000062f15b40058080170f05322c803c063ef4003e0800f0d01bfb0802208029c301b66c803c08034450009b4801e08065a1000a0880d2080052700a164800208001670241d080a80672e0003c081088b004598800a1b8cf4012604240800fc08003b9048090800e035e54011208006fd611970802a08000bf0cbfdc804410f4d400122976b000280800305a7c10081ee41913403e8078dec001e739e78008c080078b0c1000801208151190012a4801008d15c00060810edd0005108032080285d0007ac80ae080354100067080420824e0b0009048024080017b080027700b3ed00043485c400180219cc009204883800d80222b8004608003a1017a848068085557f0000bc800a0c20b8003808031f70012988036081194001c08003fb00bf94803c0800959024a8c802001b58400b2100008b0216488012,
  0x80074b01c67480fe482ed8008aa649bc004608083e90011b883a801c5a805b8a88868003e08026f50368cc8004080007116aa54802c080021d058604809608d463f000070802a0800137080040f03e21d001e11906000180a19d750000108006952b3400460faab8000e5a62b400220800cf701336880020589dc008a08149f300086080120800b8d0162ec800a0889c80026c8d8e4001608006cd142cb0806e0aa53c002a59adc0000c080074b00cc6880040800a4909426080020925040016109c50000801e6e0003401ecd80042630c0c01ee08014e7000ff8806601ac5400be080040901719083800800527008750804608001e7080092f00846d002a083c1ff000090802408001d308004430094390006080391d001c2c80080e4efc00240803b210353b480180802e9300145480120804e0500181080300815a510006b0802a8e718c00340802b1300e12480f0083472100015c815e,
  0x804561004ea0800a93882c00a80800ed5007b0c800c21cc24003e09bb880040080271704f368801a1e7fac004e08a1a8000c08017b3001580809008015d70071e0803401ace800fe09e22400ea08000a7041e2880ac05ac30001808007e1b80c20808c0df628007608002b37f3b84805c034a8400721e7f0002800e4000012c080031d006a988024080059f011820803208054e90011b481620b1a08f000008819e08c8d3500004481ba10000fb03e74880ec496c9000721b7ffc002221037800060455dc003c080305901149c80300800d550068dc803e080654d001d088030080d44b0007b8807823429800468c6fdc003e0821500088060cc0002c08007bb11ad18803c08004a3029b90800abe9df40050459bfc000602b070001c080154907ad1880181a2e48001421c5200084080ea350005f88060100001d765bd88082,
  0x7223c80024080004716538080ba030c940022043728003e0813429000334802822581c00661647f000fc2c551802d62ba0ac027e097ddbb00001081aa094144001c09f8dc006e2027c8001e072f1400707d58b400ec08001a301f8c48022026970004408001eb044b58806a08000e5037df4807229f430000205d2cc00120802fd1005b888006081316f0001e48028080382100cd2c8090da268c003c08100f100240c80085da264002a080230b000b30804c029c28000c08001cf08001f702b981003205e024000401b9fc0044088d39500011c801ead4d9000dc100003b6e218881ec2715c00216bb34f400189af8b400f6090592900001882000805315029f1881c0080247f0b1e8880600bfbc800381eaac8008e04c80c008009301c003608030710011c0801e080040911d1b4800a08416390002708008,
  0x8004eb006778834634ba5c000e3800500030aa98f000060801db7082f0c80400800fb50024b4804408269390001048016080221b006ed080b0356e90008e080be0700012c800e080067f00a0488024456d700408058f6000ac08002b308002e300c049002c0800b150514d0801661236c002001cf6c010e085e56b0000e8800a354bc4005608054fd0016d880040800371004320802a03ec0400180800fb305cb2c80963d8930000c08175f90007088030029868005605e95400280803d0301e024834808096a900113480cedd94b000526ba1440012080094d065ec8835c0e0bf000760806a2b015a8c8014080d2b3000fac80c02e5bbc003404b90c000608045c70030788036080079d00231c8050561674005808002d707f0bc80fe548bf0001805012000060800517b1c2d480300bf05c00161fbd68001402296000241e48580048,
  0x80016f08004ff0224ed001016b2940018080246700ca7480f008005290067a48042080125f010800806e08001df355c1c802e01ef780012080a3d500bbd480782a63e4000cdb6ce4006c08a8c4005c0247840070029e5c00ec0adc2c0412080051509cf90802a0831ab900081c801e01fda000080aa7d0000c08090170006388028080a729003108802021dd48047a0807af900debc80041c1964003608009a90703808002080038f77be4c80666815900012c9b65c001c6cc53400c00828cc9000d5c80320851f25000230800a0801915003e1c800208002ab007c58801c180000b68e020805c0804159000908804c0801a93005e5084a008118bb000170801c08017d51ab1e880320800233124e2c8048ce7974002e817cf8005a080792b010134800c080446501f194801e974a00000c08617750000488008306178000c08029ab078ec080160803c2900968480240800679a16bd4807a,
  0x984f800460818af300054c803e021e300070051150015205ddf4012608002770abc8080f4080316d00406880143bb5b0007c080005308000591337e9000c08032150064e0801e2121b4001a0f0b90002244727c001e08033250009f082d608d414003e0800a39002ae8801208001d3080026500ae75000a03ea3000080802e7f00080080e208090530127ec800808002cf01c01c829208ad68001208000c7080010f0484d5000c032b2c00320801169001658805e080242900beec8008080312d0008a480060945b67000010807008004ff0fab90800e90c38c004c08027af02eeb4811604895001ba08009f746ad0c8140ba944c003c468c640028c2633400180817e4300207c80180800871107c1c80380c68aab00000481c2204ac000cc081c70300009880220806779007e84803216a680008809d1d0000c0800c2f03c7f8801808000ef0e3958809c080023308007c9009c91006e478ed40030,
  0x8000a70467ac800804e2ec003a139e30000201bc1400160800295080d0080381c05700054080762d003178813c0a875001ca0a868c020208001afb9254881e2080089f03856c829a08000ad0a4f6080481b7fd000129b65f4002808052ab00d8cc81160806d310049f080c0081bb510005f0803c080b141001fb8802208006c500ab3c80180800e870fa8cc80a208ca00004e08008333a7a6c801ecd4ce80018123df8002a08005bf00a2cc802689b9880058bde86800720800d810114e48104066c8c00220801a2d0033a88032080631d0009dc803609d553100000880ca110b4400ba111a200186753dd4034a0800971125b0080b40803f3b00330881b4080386f04c11080741ef9f8003a080ddcf0035dc801a11d9a000182d92b0003408006a1009fa8802c470cf00046647124003605c44800480803fcd00c768803808000890475188030,
  0x7971006de0878a3100003c800c031d7c001208001a30144d8801408008335827d08036b7e66c00240816ef10000dc801ecdeec0005227bde4001403c0f40048080159700a7fc80180802fed003ac48024aee59c0004080130d0fc4ec800c080008308001673edfb50072080004704d65880380b6ff8000c0802419018d608016,
]

theorem S0 : RSFrame.seg 52999648000000 52999648997932 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014010514410514514514514515515505554515555554555554555555105555554515555555555554155545155555555555555545555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999647991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52999648000000 52999649000000 52999648997932 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014010514410514514514514515515505554515555554555554555555105555554515555555555554155545155555555555555545555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999648 * 1000000 ≤ n → n < 52999649 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999648000000 52999647991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999648 <= b) (hhi : b < 52999649) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999648 52999649 RSData.cov b hb hlo hhi
