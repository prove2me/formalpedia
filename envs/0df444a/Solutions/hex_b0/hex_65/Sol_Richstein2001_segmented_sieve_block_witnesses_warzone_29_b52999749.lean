-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999749
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:12.411203+00:00
-- url     : https://prove2.me/submissions/3d635993-4627-4f50-ab4a-9f3de2ff799d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999749. Every even n in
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
  0xa30105000008800608008230064e4804c08ab983000024804a0728f002a015eff000940800d137b2ec882d00807a57010ea881509a4358006008003b93204d8800e080a44d004db4802408007c30180ec8022145f20004208009a90084e480c609b7f0007254b01c000608000b308008590161a10020080063d1cd4a080120801a110caa1480180801693007e1c802808702c700006c802a3483a800080832fc500014880780668d800b20801b250072248176ce0a58036008000c108006fb0132f90016080004f0ccccc85900311cc00300777bc00160800bb7037a4080062437a4002c6d7084001c0800713008a2480060801ce11394b88006083d80d0000848006440e80001408018d7001108801c0802947009d20803c01b0780050080118d006598800413da00001a080cf9d00022c807008b86c0002494bb8003a0510cc002a08faa77000060803246108c006c08001fd0165449636,
  0xb9214005c0276dc001608001a5011d30801216335c004e9d6bf000480c3f0005c608086c50001c4802408006a31960fc800401a124001808090df00285c802608046b104922880120801da515254c805a081217300199080ae08076c3004c4c82a60816abd002468807605d81c0020080006d080008b041dd5000a3a3d880066086ebc002608760c3000050801808002ef199ee0801264edcc006a0801db7016668805a0800779020c94800204a8d0003608cf67d0000348022090e4000660882ea30000b48030081bd25000204801e24fd08000c23d0c0028208003370255b4840e102de000aa1c0444008e116b500060056610001e030e3400de08006651b0828805a08083510150cc800e18c578006c01d230000a032304003e0800fa700764080302cc420002a08006b904c54480121cdfc8000a080fc4007a08000e508006070144e1015c,
  0x80002909e3288026080549d001c3480580800841830154803e09934000c0023ec000101270e0000e080007103fb3c803a0800355093990806e0800ef901537481660806caf001f9881940800773006c408228075610007c2e3cc8000e08000ad08505480460486f0000c080dda1000a68801408197c900029080dc08020a10247688092081fbe50016e4812a08005db3a422080d40803a310022d880640800c83004830802c7e5a88001008011d70119b8818001e1c80006031ac4000c08218b1000ad4806ec60aa8007e03874c0006082f0770000b0803608019ab03d394800a080007f086430805c82403801e408000ad5a9bd0818e0800c7700b3cc821412a47c004a02d008001e0c66b2f0000048004702b4c002a053d00000e0bd4b3f000004838a08939710000b0803009faf0500001080280387600008080d0e70010908012080085f0316e48004080483d000864802a25881000ae,
  0x2a7800032080d2bf000eb4803c08001b108002a107d415004204702005280800ceb0162d083780837d270002608006654994002a2d89800004080b6d70014e8802403c6900020025450000a4fe7440002352da800300adb31d00000880461629b4003225e578001008022f70de58880020274fc002808003710277a4800208002a50054d08034c28338001e080141b0bc72480360edf00001401de88011236b9dc001e08000431182d880301a66e8000c0d620000020800c830020fc8042770fd8003408016e101b09080302840100266080146f001174805805c6040114b7fbf400180800bf5009b7c833e02c66000c0581fe00022099689500002480480812f5b00378c805405a54c00180811ba5001bfc804a0800b99016be0808275999c01880800fe91e98a4804c08001fd00b0f480080882b1700002c807283c3000064,
  0x80083f027ccc802a43f0e0001e080103923376c8050080a985004e148016080a03f005f588006ae4854002008004eb65a9348052060b880014080224f003080802209251400602bea8c0006075210024cdc558800b408028f70080d0800208003050083a4800401da84001e02110800f00802b3d028e4880440854cc10002c0800604736c0018080066504eb3c804c0a24ec00328625c8001e13147c000c33e884008a02d9a00430080006d08000953933c100e4080199704c18882341237500048080010702820080ce05116c001c0803eef002244802010723c000a0801c19001608800808020890010e880540800c311e0fe0806c22d64800129c835c00060800a998091b8801e0805d17015bec801e08001fd08008710086e100720804a810073cc800c08028c106db14800c4bbec4002a1e1048001c4cc8000026080043f098e048172080112d01581080a8,
  0x79b9900014d52c0800940622800002082bf4009a369108013a0307840016080316101e168801413df80001e04a68c003608008e901157880120824001000bd4801e048778012415c4b0009c080011b3950588018080026b00e65880061c9ecc005002cca4003408026650091bc809e08088cf0150b8801806f7b80036080b98300761c83cc080096bc9e1a481f60802351000b28800617126400240d06140006ad3568004a082a4fd0003f48012080051702a8c0804808001670c5dd080606392f0015c0240f8011a100964003a08002095d7170807808011a7021360801408000fb14d93880460800bcb2a9fe480860cdee0000a083ff8b00009c806c080368f00074480660801337014358805008137350007e881200801877001dd88490080f2bf00400880020811989000e748040087a8090000cc8006080021d0092b8800819b39800c4080128f0024008006,
  0x803143018da88096080c0bb00238c80b208bf17300001880a40800f5b0752f0800c0805df1021c9880300800283021bf8802e5e5654002008003cb029194808a080e8a900036880520801ce100fe4c828a0802197072f1080ee1adc2400361b079800440814e9d000140852002100000020804337012f1480042909ac001a040b400046082d35f000b3480860204380018398d880078080059f041098808e0800115027bac8056080b1dd00c440805e0800d21005c3480fe8e3bc80016030ffc001e080004910176080300802027008c408024027228002c082570f00062081680800841001d90805e0556740026080073764e038802808000bf095e9880360e0c1c0030080430f004a1c8092191c38009a080cb09001ac482423ca4b0002a0805b0101c40c8028080012501d454832a54a278012e65812c007c08005030647c480aa0801693004af0803408001010eb39880140800209c33ca08028,
  0x36220000a9b1ffc000e205270000a0809463000d44807a0816c9100020880781a8948009008010210077688772080164530b04c814006d2f400a215ebf0001e03b03c001c080004f03fad480120901347000048800e0800647145a6c80060814549002f90800a0805585000fcc801aa801e8001c01cad0001e080655f00bfc48012043cb0006201f4cc00160800773005460802608002331086f4800a081851b0000c080200802479001180814414e02800460803067008934803c02840400120806fe9001f50804808007eb00aa4081b2080114706303485d43b130c000c3b64e4000607b870000e08b649d00005c801608006ad018be8804e4a55cc0012080157f2ee258804e083f469000084809267272800640cb580009c226848005c3d0b10000c08010fd0f0428802408029d70bfbd0800a9921540018080e56700681c8072045d980020,
  0xc4f1c006a081adf5000168800c08bd70007494bfc8004608016a91ae3bc802c68ed0c00fa05a270003808003e5011720805e080b417001d7c8422080006b08004cf04af6100e8aaa270006e2c20fc00c4095485900000c8056080109d02a680801008003f103d86080a4a50e7800962bb56c008808000836ba6fc800808076db000a34804608007c3011ac080720c8e2c004e03084000620803ee7011d04802808003df00735c801a08020470029488094080100f0043b080060db4ec003608007cf00c588802a08006f11e2874802c08000650420dc80b401cde40598080001d08000a30df5fd018e0a49955000008801608a800500003c809608004c70268e0800e0802e6f00a8c480287048d4004e080015b0800209010ae9001208003ad01d7cc802a0810c4b000ba080620844f71000064801c080b46b0011c4807e4b7db800080a5e4f700000880160805c39022eb48008020bf4006cb2a3a4000a080281f006db08068,
  0x80290300064483180820af100026c8172080018d69564080480802405023d30808c0800d55123a48827c08f6e00028840750002008002e3939d10805808010fd112b60801801e990001e0864169000024800214dfd0003603a754002808007d300ee8c808408099290047f48008b5cb64000a43ab68003c0800d8b001b9080722b7d3c01280800175009e2480c03e275400520a2798002408038050463508060080654d01e3f080369d9524009cc22dac000808051f503143c842608020ab08671080402d64b000d406abf801f60814e7b0003e4803e8699e00010080005908002570bdd810012080997d0071c4803808004a302c1d48028056664007208006a110c5a880203469a800280800b575fd8b8805008007799ed658800c080010d011f90810c080078b03fc788030080340100baa88042a765140060080003b08000c7139aad000206ca1000340897e17000018808a95214c005c,
  0x1bf5a003660839ccd0003cc80b60906595000058800a0800199752604803808013d90032b4801e080002f08002a10756e900481cc948000a0801c190014f480ce08017ff15ddd880100800871027e88810e081d4ef0003b480141ce494002e08001eb1ff4288014081f2fb000280805408003e50b9cc88012085d34100002c8076080c311001f6880aa17f084000c080ee7b00011c8052080002b34e31882ea136244002a0800649ba30708046080020b03006c800808129dd003f5c83700800fa11060bc820a30f900002a0887ba50000548006041460000e0978d400a817dba4002a080008302f5608012094a9c001608002a5008910806e1e0d9c014e080457700d698800202060c0018089f0c001c01cfec007e02019000e6058dd400160c8d4800e408018c70023d080200894c03000050801808015d70c1180803a081242d00018c806c0801eef01a25c806e08026f50158d880760207cc008c,
  0x80303702d81c813a080546d018c10810e049e14011e0c6a68006e08023c504bbfc800408245390002348002029ab00118080002f08000ad0534010006080026b080033d007fbd000e08041e700063880a805ac98010e0801fa500091c84260826ecd0000e0800a06bf0400243be23c00aa07ed10004004e810002c0800fa113dbb88034085fecf0000f0800c30fd3800a2080158301bda48024080046902754c808a08b398007a08001af04621c82280808d8500c7cc8078081cfdf00019c80be0800607011ad8802a6fd14c000e080251904aa9880a6080010f03f11480561ebea00028080201b000c3080140f2af8005e0bf46c0006100035b00c8a080780f7530008471d28800083e456800120807bd300184480700825c6d00065482c61a5b5800ca09417c00060800949b6f71880c80bab98001e4b2a2c00b40805093000d6c8034080103f0016bc805408194db0001bc8102,
  0x80230b0088c0800c1d80e8001208069bb012544802408031c3007054802287f0a8004e08005033e3244805a08003a161a9b880201eb968002e1ab9bc007209c0780008080c7bb0001b880a87459b800d205fd6400240385c400dc032acc015eca9dc801bc0667f000c404c12800380805617000988801c040440003c6dd8f8000c01ae50001e080004f08000e934b625007a05dc80027c941b1800e826518800fe4ad4e4002e080005902a4e0800c22d868001208001fd03780c80500533a400b808005bf0066fc801a6032e0003c0800c834d154880160824d0d00023480d408024f70197a481a20866f07000030822408003a90953a88004081735f000300801a12acdc003c30e5e400d2080011901289080160805213021a7480480831ab900006c801e1d14980026b12dec000ab1c198007e0a7222b00000c803c,
  0x262c800a2b106b401c80800427013b54803808038ff00923c8046033b88002c083108b000100804608018c10137c480c2080d5ef000d90803005d25000460800a7b006edc80c00800b7b07c83c80f608011ab340b78802a02862c00b60a465b1000008802a1c8b9c000a25c05000c2291efc0022ca765800920817ef900016480ea08028c1006d30823208046c7004dc482900800053120f34801e14771000180879613000040808899aa70002654839c0036080094f0052e8803a1b10d4005c3eca8c0058080008b08000f109e035000e08000710bec0080100801e130010e0807a038e6c001c0816add00030c821208053e9002710803c0800773006e7880280803e230064c880320803c6500d73c80400806901000d748072080004938ac00803c0800e7100c708803e08008ef023e9c807023c16c00380c886c007c0e1c3c01b6080015b23638880e60598e4029285f4b80194,
  0x9b3c40004408020290ed3f88006082869d00050c809608025cf005180802a031c0400a821c3bc000a0c2658006e091fe4006a05d01800cc03e880001a01a36c012a240258068c080083311ad6080180862300028039ba00042080246b0038c480180804f7b000b6480560806857000d00802e080040f5012dc8018b4a7ac002008000d3080022d02a0bd403c0dce4c000c9f267400060800067243938801608012bf00c2c4802c0800529012ba48018080028d08407c806421212400360800a85016590801208000c70233ac80180822f990000e480240800679013efc8012080283f0188708060080035b004f5080381877c000300800449118e20801808002cf46475080d8080024b015f8080c0c88c00011a42ed4c0042080e8370006c8808810b04801a07b36080186083559100076c812608008210b13208046080025902e79480060803e870223088030060f7800c0,
  0x80217d000e30815a0802135009594820614a7f000585e8c60001202df54002c0bea8e70000048034063d8c0212055a9800760804193007104805c081a17700011c80180821f730001848016080007f0de198806e08000c7080025f092d7500c60804b65023150800c08251ff0000c880220801e17057bf4801a034b2001da0222c4002e0800d3d001950800c080009524f438801a0802d490046fc8010080156700516c800e9c5a2800160b3de4007a021e7800589d285801740a9ef00048080094900324080ea0806403002a3c821c079a34005008000c70148b480822f26b001a40fac68027817a598001c08253f3000360806002ef2000bc062d38002a081d747000aac800a0800a3d005d00801408061790003f8801817c798001008042c5011b38807408a7a00090080189d004180800408001610b2218801a735724001c08000a31e9444804808025bd02ca54801e,
  0x583f0003408031c300e9e88012080253d0018b480b408085fd0003b48018080012503e67c80061800003080006bb00001007e0801fe100f8c4804e738348005a080c8f90080c4803c03615c0012080031300e8f88012080102102ad2c80560816e5b000878800405bbc0000e080b49d0006c4801609a406d000018801a13b62c007c08202bb0000fc8072091751100001880c00845a2500043882ca080163d00294c83026ad7b001086a6b40005ab5ec8c0046080039702c280801e080cd1500015c80de0801d63000ca880c80409e8003c479c80001688299c00380821e830000948118065604001a08011a70aa980803a0b7ce4005a067e78002601cafc002a02dc88004c0809f770089a0800eaf5bd4003007b99400b2080045502664080140d9ca8011e081355900045c801e083deef0002a080b450af18008a03acd4001e301f08000822431800e4,
  0x840f13000154803008065a10014d480ca70b31800620800fb514836480840351c4081a0803c8904687880147bcef0001e080e5370002fc801c08d3c2b0000248020081120d00014c807c080152501ad8480067c5a680018591678000c066210000c0b38380008080041b003fe88066080903100ed8c8048081e24100007c8006080f8770006e08028080501d016350805402a978001e275cdc0006080003b08000470d8361002c08525d1000068804c4eb01000b64237dc003008005c902059481980e3a5c009c0801fd300a96c81e02635b400b2997f9802d8080581500057882520800ae7008a4c804e076a180064080102b003360802a08003f105d03c8012080024b0104b880120800097617664804e08000a707baf8802423a660000608002ef01629c8002081695b0000b0802e08006a1a6e3cc80426852f000120b57c400741eebcc001003072c0044081b181000d3c8006,
  0xbe12b80048088119f00003882b80863f800f428fb00002c023fd800400805d0500d1e880d8c7cf9800d419a5f0000a8feddc002a0af788001a08079d900b53c801e31fa1800240323f000048ec488007408000e30800241072ac10040085af9d0000c0802017b600001604b75c000208008f5041e908154080092f42595882420bccbc01185e3614001208271a9000a50800e04bf9400be06b538001e04a63400300802a9d0017c4808008053ff0229fc837e0804ac300cca0807c097642300001881740824ca90003c0800c0812fd700055880268e13a400161f57b0002601cf0c0004496b0c004a081400b0006088016d32ffc007a0800b1b0077a8800c0812515001250804008004ff6b5c50801434cc28001008000c769ff48805409186000200bd560003608007bb1a07ec808a0800cb3012a6080466f52a40044,
  0x801ab900ed3c80060bb6e0000e02e63c002e45f1f8000608028d50029c4801e08d78a3000060800e080c59500485c80f406936c003c080055700843c800621fc480084080038b004bf0803008075fb0085b0802c01caf8000a0800db7182544801e08003fd00b62884d0259ac800221000011bd14dc8050091e5c00462521f80068080986f0003f8801c0800df3002c10800e07eae400248e50bc00c02c3c3c0094687fcc00300803c71006ce4802433b07c00060800139042f9080e008000a30251f08004941b68008672a78c00ca0800065080011b152f89004e08f270d000054815694f380006008000a708000c701fa410008080402b018af08006035d44000a0800a9700261080560644ec00780803f3b011a94801c0801b7f0ca374803801e8ec000a080b573005da8803c080265908e8c081a00804ed1000c80834608011c52123c48042054930001a86446c002a,
  0x80010108003a90283c100180303500064096dc800ce0800a3d0059ec81a20e9f88017608416390001c4806c14f7bc0012080051b2601808034080d98b007788800c080001f080002524c0010014081e38012a46d9940066080458f0015a880121d35bc003e08005110c4bc8837201e98c01ea08002a102b0e0801e0801da501a814800608f958000808005d10151e880aeb1ee9400060800aab0030e0805a0816fa500028c808e4ebd3000a403d5f800042101800038080185500e5d0802806c3c00036371db40006025ea8001a7792640016080079d1d53c880301623a8011620a8d4004008044ab00086481500664bc007a6a547802a64745bc044408060ad02559480c608007b5013f2880103688f80044453a4000340822573000138801e083f1450001ec804401c8bc005a2719a000a8150a90003408000d3080031305b309001e,
  0x8017270d71e4817408005151eb28c805608017410548a88012a395ec005408055b7009224801608004c700d950805008019fd000cb0807e080181300422c801cb4597c000c0c4f2c000808101f9005944800a080028d1f5000805c0955783000028823e080733d000b4c82d8083a2f10001e4805a080156b0060c8802e234bac001a080004708007d3040f7900b208000e5080021d142dad002a15df20000e085fa4d000134800401fca40078080e5070017948012080011b781248809008000d306c37880b0080007f400e98803608002410574e4801e08015c50b06c0805a08010a30534a4808a0800c07105f988084d724f00010409c50005a080009704cdc4801e0807859010fe08026080b4e3000184829a856ae0001008013690a44c080ae08000e3012fb4806808136e500013c80a0080079f004ee4806e080419302cf788034c81810008408000df212928802408067310183c080180800a630036f0808a08002cf463c1480de03a2c0005c0dad380024,
  0x95f880006c0e31a8002c082d4af0002f08028185d00004809ea900018d4e8c0002408001df08003cb009bb900060800761108e34801e0801763006f908066080c7e100072c802a039ed00056080050b021124801832b04c042a080004f08000e316fda1000808190630000b0850a0825bf50001dc8036080ce99000170802e0800a7f002c34800e0e9498001e57d55c004c08001df013d6480788206440024081969700011480080bc851f00000480280818d690001748006080017f2c62e08006110ff40036085cab50001f8800c08011e7009c908048080066502afc0806201eba4002a080062f036278801e0800ae7bd526480242380c4001608d02c1000078800214db840070080c4a5009054803807d3fc00848dc26c035e080233502c16080c8080813b0044f080042d5718007208009ad015e3481400802807000fa4808a0cb390001203e3840052080032901fc98811a0c5eec021c,
  0x82330b0000cc802a0b06b8006008000b50a1748806602e8cc00660814ae9000c0080bc553e680066081647100014c86b8091a0f50000248062100df80070082f94b000138805a04098c00260801223007958800a080b61b0053dc8038085585500002c8070173c34008c080099b003214800c264c4400100884a7500006c802408016751e71dc800e08005fb10bd30802a01bf9400162d0b100014069b78006a024c240018080042506beec801a2015500010149850044008009053dd4d0838402f12800e4028dc000a8024d3000c4080100312eb38801ec8955c001207a5c800120800fb52f15ac800c0575c4003208002d772854880760dd5a4000808000e908001d3029ce5006a08001cf009648800e0817cad0000c4800a08006070675d8801e05cf04005c08c6cc001209fe2ab0000108090055f10003008000f105681080040402a80024,
  0x83a54700009c806e0490b8000457054000060872b090000cc80ae08131950000d8815e080e7fb00089c800603fef0000a0801de10f3b348032027ef80012053edc0096340ee8003a080006713a04c800c9ba3e4001e0800b2322230080504f6120001e2f3aa4000a6eca90006608000c705718c80ea0809ef50061b080380820b1f00010080cc1db768006a08047fb0262ec83c808e07c0076041208006e03fdf400ea3dc0d8033c06c1300016ce5d7c004e6217080014080010d02d20080125828fc005e08010f31256a080324c0a5c00400ba1ec001a0800c7310dbe8802e0800097059b8c801208029a10034c880d41488e0004e2d9ddc004c01ba2c00b008002f546882c801e08008ef007030801608049b5006a44809c0807b55016c5c802008085f9006dc4803c08875c00cc0800821004dfc8022080017b6522a88036,
  0x80055d010d10800e080006b048afc80280801a870008f4807852ed2c001a080008901bda0824cb6a1880006080051500faac802e080002b069d208012080113901365c80720826b3f0007c8805c082e3a30000e080420800dcd1cc4ec80120807be90008f8805227737400de32bcf800d85fe0f800243a9c20045c08004b10433c88032080007f08000b310340d009a0803d3f001650806e0800a850f6ed4804c1e5244001403c3d4003a01ea800020058ac0019802f4b0009a08011ef0444cc82129d3678001201adc400660819759001d988096022cdc00300811c3b001d9c803a1603380002039f440004339e3400426e3958002a0688d4002408044d7006894801e08002950356a08014081e67d0018688106080006d0349a480181342ec000e1000053cba0e0806605ca94012c054b8c0244080e43100012c803c080179b0558fc8020080b0ed001064846c,
  0x8001eb0825e080e21b8e5c008008106c7000194806a08021410025388038632b4800d208017cb0e912c82b8080038f0c5f448288491314006a02dea00006a4bbcc004e08003d701bf48800c57f8a000660d5ef400120801a69156f30805c0aaa01b0000088030d2692800040815eb30003f08044b193080102082ec8b0008d4800c0561a4003a5e09980018197bc8001804081800241d3c7001e61dd51c004408434c001608351430000f080440220b800401c3638001e08ab1c008c081276100086c803a080001f080058118e70101380817fdd001710847c080035f6e61f880a002a288002008003fd004ce88016080064903d7c480900c615c00562eeca000640802d8902ebd880080801e250019488016081cd830001ec80140800e71718c0480301ae3cc000c0af5bc000a02fbf8000608003a101647c803056ac540066,
  0x85999500018c806817476400b402c194008e03b6700042350dcc000e12b050002408111790023c88120080448300d4d8801e1bf194000402f07c0044080025108005fb006a7d002a0801ae31a1278801008012290059b88024ac0ce000261a7334001c080043f1bcf9c801207e73800200802ba50598588076080836900045c80140565940028080139f3d7c7c80560800a97d3a40881300835b1b0000d8801e5f32d4005a0203e8001a0800301038fbc83100800241c2a684801a08009ad073c70823e0802f830793a4808c080ac7f0007f480180db7e4016e0855261000310814208000950800617030805012202b2c8008e080bdcd005ff4808a0800e71002058809e04ec1c001009bae5b00000c80600800301040e8480366c5df0002c08002c5005f9880060ed694007602eda0000c0800b999d0a28807808067c10007c88056080172300fadc81860827e8d000820808e68e7040092,
  0xbca15c00660315480012080068501e2ac802a0c59d0003641cd54001e78dc38001403a9600006021d94001e085b2d3000038800a7b65f4004208007f72b54808032080022300b504809601c750003c058408001c08033eb006e40804a0845af90000f4819005d4d40012080092300b65880e40b96a000361671840380537d7c01c60a58880222be8fe4010a080944b00df308042085bc4000c082223d0000bc801605ac78003803ec38003608001bb0149a480040802dc50488948014080166902a34c805a5d5068002a08026cb01b56c805a08007c300d840801c0801efd030ac88018089da8008a269a6c004a080007f0bacd08024080751f001e28800408009fd0629a0802c0a50f27000008803469f5a0003c08001070c25388492cc61a403980800841058ad4801209dbbb90000108004d9192800021f4be40040,
  0x8045d9000fc0801419e098000408018f51c8cf0804a0dfaa4002a080079d12b2e8801c08002231cb4b080120800679003534800809d19c0022080193101cc98809c080016f15cb408050a1b2a00004080008b094578806608065ff00240c808c0e30fc00cc0800cbb1082bc803408021b50c4284826c08be86d00001481b008266b30000ac80be48ba00002a03822c0078081d43d0000cc801801c5cc02ae62015000060866cb900010480a2080008b02ab60807602e19401168f99a800400643f800020806887000fa4808201ca40005602a7240046080002b08000352b3429006808028210e4f2880100cfbe8002c08002ef068a408060080001f08000d32e36010004140238005408030d701407080780800f4f002be080545ca8b8004e1a1c9c00c80807e350002e4807608002c5181da080560803f910012bc80600cc3bc058e020b88023a0837d6300005c80fc0805b8701cea4801c,
  0x806695005a24801a01ecd000280585c00018080dff10005108072a2f03c0014080279b004bf480c408026350a06bc80300827e9500006c800c0943d40012362160005a07ed8c003006e0dc003c080134903698480720801549009bd0804408053ef02105881a2080195b003624803602ca1804280805a170004e8806a60759c000608000e50d1358800205d514001c080058f007b0c8030081370b00048c800e08649870001d0802846d10000265b8b3c001c080010f08002f5010c15005408002e301968c801e0f65e8005608048e5003f1480062fbae0001217ab44000c28090c007208003c700b0c0800412efe8008408001331e513080ea0800fb5000f8483b60807603000df08046082368d000dec800e8b985800480280e8034e08005d12cebec8274080380b004374801417fa4c004006fdd40026086bad30001408016081c06d001b3c800c083cb6b000084801e,
  0x5c13d400420817a01000428807e0801931002c1480223bbc680018080552b004428802a23118c0032080823f000df080725c51e4000c02f6d4001608016190049388006080503f00126c802c0363d4011e08139eb0001c880180812931000b2880260805f09000884803a0804bdd018738807408003b90072d0818a07ebc400d80801a230734ac81f201eeb80200080a8d70017c88004080010700d8c080c2080132d0061048030125c14008417c9fc002808356db00075c818848278c006a0800257013ce0801482e4e80012080846100388c80041929840026387700001e08081b30009c48082080028d012840800c0800ce5006b88808a1fd04c0044080319f04154c816e1dfb7004b0057290001060b850006c37ccc8001e080b0fb002e1480720800409026d78807e08001af027b9480509205fc019e08007e12812a0801e08002510cf5b4801206b080005e,
  0x4ae980072cf20340062086a5000b23ff624017408028bb0383048066076698003608006a10043d4804a02187800520804243004494801a03bd80005a0ae2a4000a167178002627d93400880800fa10016ec8038ba0b4400582d9804003c032b7400060804fb701fb788068039cb8009005b148001c0800641b9cfd08032080023910c64c82460829e8b000220801c080163d000bb8804e038154003c080071f064e6c8032cda0b000220801a05010efc80201aa64c00040808e7500084c800e0976b8006c2693f000660804bdf0012dc80760801aa7004d58800e513a840004042c9c005a081ae0300012080f608023f30f5bd4804e080011501cab8808a0275c400300280a4007e1d7d6800180f901801563a1a24023c11359c00e808072e3006ccc800e0ff2980036029e0c03c0,
  0x20e5c0006080006708000bf02ce6900263195f4000a19459800121a20d4001e080826f0038b8801e0b9fdc00c6090ae000ba08006d30079448056080fd510005008022047ea4004208057b5033108804415c6d0004c0800259498e8880720833ddf000084812e08062e90007a8806c0800071661100805a0801619086104801605262000bc0270b8017e080074b88e1a4804a02cb58000404b630006e08008f589f504818a1450200026033e3c001208036bb00769081a84ff7a000aa080927d000a6c80a8bf1f94005a08e6e8003a08000e5c29c34804808067910015cc802a08000670b043080c60879e0b00003c800e084018d0001d881bc0800ddb15c9b0835408025cf003ef88022080018d054e04802490d74c004ea05cc001040818c010005088070080000d7078f88176046bc400100802d610182f48012040338000208013df01250c803a0805e73000750800c,
  0x385dc004c080e7890012cc800e0802c17001d0880521deac4001e0850a9500013880786ff9d8005a0800551024a448012cba510001a0b7614009c56026c002208001a525d40080666f453c0098080074b00d48481b001e92c0012080b1730045808286080006708000b303387d027227f0d0004608000fb020a0c809e02b2f800c601d09c006606f9b0000a0805a1300a0a48008080043f8242cc8046080008908001df05d84100a81424d0000201f39c00040806f3d00048c803809f0ead000014801608140110001f880b40800f0d00a9e080442ff2d8004e03f76c00220800067360ca8807e13890c000e08080ff00a2a08262b0448c021e19e7a0000414d708000e080322900bd14808a08000f10a6b08801e3fa00c005e080016f03d71081640b9cf8015c0809b45004f90801e04f34c00700803b2d000744801208089f5001ad080063197040018,
  0x2522c005a08056ad0003f8800c080038fa9d98080543981880034080232f00b4f0800e080294700391480d6859cc800540802291016b00800847c890005408092d7000f08805aa54d5400a803976c02aa187e300006283d0400de0823f63000e28826c08007c304081081380fba20024a070fbc002608009710ac900803c08037a900a198802a08010a5000dfc808e0800101012588802a0843d210004a480080236d400c6080030100a988802a6935ec000a0812c8f0000c08078026eb00044036a88008e08006a34fbccc803008000df02c22c804e080403f015e108024b756e800684caa98000a080004f08000d316f1c500660800397085f98853077f198007e08000c708000df0589cd01000800f0b00201c81b8107714007c05d0cc000e08041ef00a9a880180259e8004c080e9ef0006f0800e09c6c4005a069a40000a0800abd08d3cc8012a28028003e,
  0x8021950a6694819c081c27f00009c814001dbcc0136080035b35ec20800608001f303935480720800f6709f09080062bd424001a08004c708005d5003d71005427b548005e1e9d74001a7d64f801600976f8000e08089d10003748082296778002651ae94022e0806bbf0027b082da0e32ec00080803e0f004a44800a115a8800143c8bf000f60bfbb85000004801e092b880006080040931af9c801c081fd2700138c800c080d34b00012c804a054598002e08000e90212648030091feb7000024801e08075e50054c080b00c536001a409eee5500000881b40801273314bb0803c082e28b0008e8800c9221a0002408002511b0168803e080a87d0038a480043a5e0400081b025c00840814dc01860800b990f3cb0818a038d6c01c808012c10609cc81080801c55019ddc802c02b3940010080f01f00129c80a208002d7010a408008080406d001eb080480845193000320802a,
  0x8010af094284801e3dad0000240800d13007f38801e08002d71811dc8042080060d003f48804a080016f26511480100d4bd40032116de0028c6e4b8802cc08154b5000110803c0f17a8009c080615b000580801002b7a0001e080043f006b1c801e054d080032031d44007208005a778f560801008000a30eda80801e080018508001a30113dd005c098644004c08007bb0024fc805a0bf1c0005008122c9000860804208006df1a35ac800a08319cd0006d880800802a8b0135f8801008abed500001880a205cd3c00f8080161302b42480820800283005f7080f00812ab70001b082de14410c000a08001370b28008020075dc0001008055a90005a081c40900c8039408007c9ceded080f60360e400140803581002714803c08005650b1ebc802808243af00027c802c0800dc90241f4800433e34c0002794cb0005408028f7075038801e0323cc0004081d86d000cb4807864011c0008,
  0x800269006d20807e08001610ebcd480260334a8006001e658002a080259f0b3c548012080002f080041b1c72a10090080009d01a3c0804c130ae800020800071775984882801fdcc004c080129700603c806e08021970039e080300805047002b008066513fbc00461a584800380800049080013304b899000a0a6cd4000e08120a900012880765129ac001e08003f1162ae08008080092b4b6c708036080201101ddf480240780dc002a0803b2d000478800a20154c0074080149900b9ec8010080020908004a301bb1d004e49b5d000600802a55003a508098080468100082080820808ad1011544814020984c02f208004d50e5e78823646030c0036d716e0001210b994008408009052156cc8054080729b001d2c8006026b0001321b9c5c010808089ff0001e4801c080044f25ad0c805608b331d0000388054487d0000460803b9f00d644805608005ad298408802408004cd0cce80801008032290005a08012,
  0x8005db0420cc8108080b71d0021cc8014080039742bd44803612e5480034080003d065b80804a5caff4003a0578e804200801ec701453880b0cddee80046080a27d000684804e146bb0001a12f4ac0016024db0004a946f94025e0801d6302530080720817795000724800a0801a110016c8800803c068012a0ff47400320824feb00014080540da0a80028856c98003602f5a400380801e170035ec80760aa58000b00d39600010884d00006002f9400020a95200001c0876180002086890b00002c808808003134fadfc820a080008908000e302292102a608002ef0677948414046644002a0804c070014b880060814a01000dd480020802047000818807e063a94002a08013d51d3828802216026c000eb21af8000c068b000028109050000208244450001b4804c080138b00114c80380b27ec00047ab11c001e,
  0xccf1cc000a082d341000498803005f98800669d6be400d41feaf4045413e8c4015e2132e00124039888001a0828ac000a1ff590001216b1a400240804ccd037464803808065ad001d74800a81c3600048035fd0003208032b7000bd4802e0800029080011b059551014604562c0018080092b2575ac804c4084bc004e39eca000e60285c400a60800d210116b880a4080138b040340800a08011d7003bf4801208002bd71ad68802008000530bf6688006080675b01936c80e806093c001e0487b000080800025080003b2239610048298c900166299ae4017c0801d7b1b03f483700a122e700000c819a08005f300f2988052080006d0d10c480a2137970000c08003378515f88018208db800180801279012bb8801203e3dc00f282cab0000c378ff8001236e36c002806cb7c0038080238f00064c80b40803b45059b4c8070,
  0xfc480005a080a07900d9d4804a047c68000a023b74002a2e9fb0002c08b5e8009601f7e4013608655b700012080b00800cb300178080940542e8000808285a70001b882dc0e3e1001de080a715002184823a4dc6a000140e3878004008042830005e8805608000f108002dd03387500181586e4004e08001519aa8408076080a09d000384803616b918001e080d82300282c801402ce040022887dc0009008004eb0c60608074469ac8003441c0d0008408000c508000c714c389000803f81800220801a7b013c14801a08000a30a21c0805a05053c00ae08073610002b0819008002ab008c108146081235b00071c810e080100f2eaa6883344bb40000a8082283b001050806e197bf4002a07aa80000a080064700297c80848b9ddc005c1064e401bc0801b550551ec80c4100002b72105c801e0800e8f3f4a1080260800443021454801201ae00002a,
  0x801f7b0076ec801e080b633001bd88068d925c80010043db80012080099b0b93dc801208001fd00d20080300275a00054a95b88003c080adcb000180806c080069d01a658800e355e04002e0829dd90000f080480800ed1012ae0809c0812f71001c3881c41d93e002089e9850005a08073e700288c801e0800241033ae08068c9de50000608016450022c480127572200016100004751e9c4803e08025f9006058802a0800d8b0621648058780bc4001a08025810e8a00805208002e3004f74807a03525800e403e260048c030ed8005e08000a7aba0ec80061443c00024080d1bd00034880023e45ec000a0802141000ba0801a08006cd07395480b8081282d0004a48056083b747000070800a08124b500071480540826ca1000534802a244b0000d80800db7001770804a0296a4010808414c0202022e7800503f04e800340809ac30020a0808a1c01f40006,
  0x80071f010c8080320801ee300091c80780af3e400c608000c134256082f808421000d422c80800100800c8304b2e880d403994000f012a660036a0807d7700c9b480080eb804001c080057712c7bc8050080091d07e91480480855a1500016480e8287844000e03032800060b97c19000004800402891400140aae9400160800125731f40803c080008b549f48802608c62ed000044802e08029a10200a08018ae5550007808000c101848080360801885009d8c81fa08479510000e0802e149724009c104ba4003e08054df000bf080a80800313007940815618f3a402c413b79400360258200030080244d03ae40801617b7c400241f0a0400480807e7100138c800608018c1009030806602b8cc008c83ce94002a2125a800d2080024b008414802808003fdd918d480500a9d240012027ec000660801a2d02941c814a0818fd70002e081f6,
  0x8003470091cc81240806bbf00075c802c3a355c0010bb880400aa0815db1000680807e08098cf00076c800a080008b02be30802c197c18009a082c2df0007a480560b1f88017a5235a400a2080300d09fe0080300803a5b04922080103d5480001a0800bf548da2c804c086933100012c8086080883700029883a808024fb02d0288018032788006a0241bc00320afaf000284cc7a0003c0807673000258802a080082703401480420856d3b00003080d20abd93b00000c82b40273940048115b6400281a907c006e080015b00d8f8813202272400de837ef800460800821026afc801e9ee260004408095e30002188016b57afc002008000c108000ef02965500ca217068004408032d1073a30802e03bd0c000c03942c000e0800761004c00809408005d1011ce88024081c4330000908042082c6f900005480186e14d400480807d75001cd4804e159bd00018,
  0x8b00b00078c76aa0000e44b324002801d16c01b801aec40018080d2b3000acc807ccd1364006608015f7004d7080187bbee00368080007f0800577030891022008f01000300800233080030500b0d1000208b00c000608000df48f62080aca59ca8014a58e05400060807721002b088048061a58005c080045d003a6080060806caf0012dc804645e5c8007a0510a4002a0801ca30028408042090dcab000034801602ba7000bc8058380208080183b0adaa880360942d5d00000c82a00800a610022bc80240801a3f01566c803204e430004e13cd8400363c0728001c081cd290000f080080800ae7006da0800c08001af04d008804e02ddf400546d5aac03b40b273c00480f24340118096cebf0000248062084c880046080b60900198c801208a5173000018802a0800257007a1c810ea5b568001e0800a990fe40c803003bd8400a4,
  0x802ba9005f1c800808004c70155748016210288011c0800ed508b000801ed0289c000a08000e3069630800c10f518001815dab8000808148a3003538807e0801d5300e294807e0920689000020802808001e700bb50804e0822765000bdc8002080227f014830807c08008a500a27880141c76f001da1bc8fc0204533dac029418eb840048062e6c013008003a106ff24801e0804b430318c08060080066552008080bc2d24880070080a175001ba8801808003b90087d8800608a7cd500003c806608021f10b0fa0801208000b5080011930b31d00303c7494005c128b6c003c08001910528dc802808005650035ac808a0800e9b16a9e88018aad768002409587730000308002080061708d734802208047dd037818802c0800e7d02155080040829b87000af8804808022a300b958805a3c20f4008c180964006a08bba81000078801202c1e4003e0890f67000028803a085f6ad00009c80065385a80024,
  0x800f5334eec4804e080006d036c008008080386f0127f0803c03248805340808e7f00551082620800373088ecc8006643ec00090080230302b0e0806609579b10000248008080cf4d000134801258c4600016080e629000f24800c6598140012081e7af0000a88050080214f05837880060816f9d0000d4802808c1e29000054803e0800d0100514080360800b3f4a52748022171270000208045ad000e248058254ba40054080438b003b048024147a2c002c0800c31001384803008092e700134c800a08000d30b892080364c215c002caa9564000c0bc444001e080060d00d0e8803408011630033608026080890900a064805a082c7290000a08058080050332157080782a5700002046c9400054080042d005a58802e1401540036080a2af000270805637931c012c08008410448f4826227a8a80332080422901450c8262080051505ac608054081b91f000468800c7bcde0008c0800b2d09d0e8800a,
  0x824d3100008c816808182c9000244821a0800d0f1ec39080b0080586d0112f080a80800e9b00616080340811f89003b5880600800101602d1880f01c1268003c08022030b18a08008080062f06af30800a080089b008acc801e681300004203e0c400f6080015b89a5d080140537c8004601da9c001208000fb080010707ada9001a0802f4d00334c801047db6400201cf0b4003c1d2d2c0012080238f03888880900a3fa8004008650990000d880680800223012118807608016f900245480f208000d3080026b046499053e171c9c008c0802be7011a5c80220800239019b30801405e7d8004615ca2c003c29733c0006080028300eb08806008007c9bb096880020814def000a5480881b5fdc000e0800cb3422f7880f60b94ff300000480cc08020b9004dec802a252fd0006001ef50001e080015b018c0480345022b40012080013300fac8808ab87f1c0054080019906d5848012b628a80036,
  0x802acd00068c80a2da9cd80048025d380006083c44002808019db02af848038097c940024080010d0109dc803608023ef01f958808803b9e801d60b550400a20c10880006080044f65c86c802460e1c4013eb9270800c0080bd350036588004644a0000500800a75004460802e03f6b40078221f940006080028d0bfa1881ac01ef70036c080bbf9000c2880580ff40800d203567c00600809c970008dc800c080228700ae9c80120806e17004938800e084bb5f000094800c082f5c9000284809a108a20003c080079d00c1388006770d9c00720809037012f18800613cd64003608002ab22d040805c68cba800460d16640030228ec4001ab86678001c080059500d5f0805008fb591000010810e083175100013481363192a8002608007376d5704801208001e7026a5880520204cc000208007cd00da9081420803b1b000d1480ec,
  0x813c210017b4802208001f7b237588054080ed2f00273080f608008c30037d481da5a23d000321c252c001202d6680034087240004e08072c7002b5c80a80800f95049d348038086f32500012480307379bc00de08145e70003f8800a08076c006e083b4df0006f8800a0cd4dc001e08008e11342f88056080083f046a3c80ee080052f00330081140822bf70001f880440800e8f00287080120801ca501a2348046080035598ce20804a1684b400420805f990016a8805408012af010ee0803c0800b9b2a07788006270ed400ae4800002c000dcc00a080089f18e1e4800e3b6c500088080078d0678c080263ba97c005208009d900345081f208004cf0078fc81e2187bc800420816bf10002bc80581b6abc009692a8b804aa080cbe90068f4800851a43c004608010af1432c8802a0801b55006ec4800208008db05048080060a5014003c100001327b974c05808031430090b48036537de0001a,
  0xc91260001808091d900027080240800e3507c1288102080279501aa0c809208005272c75c0803c08000970e91b8804008502970001088048080f0f7000258800c080038f00bca0800601f4f400b4211dc4000201c13800121adc1c013814cfe400e40800257082114817ebf2c50008402815800240830cad000180802c080078d0108c880e808011d1013f98833c060c6002180ebb500088039ba0003808004270320f080180811b21000100801e0c742c00222be480000608004630076bc8008025bbc002843745400081af32400820800611118500808608018370c1e8c80ea08009ef0178a08016080481d02952c80ae044e3800262048d4007e95b33001080809ea10055c0817a09543401ce01ac50008808012d113ba2080180801b590032d08042080189b19859480020800463004c1881de1b02dc0006080042da3182080060801e9505229c802c,
  0x5e2ec00040210e4003e0808551000758804e08016d901f09480c4289e2400181ad6cc000c0807169000294802a0800509087dc8800c0dbcf0001e08101bd0015e480421288b00048026880002608b2339000064801c0800f3100762c805a08010691be6b880a408002ab01960080a008349a30000c0808408010a501e6d880d217814c00380801b73178234813608004cda83a6880f80817cdb0026c8819e08211c10002cc81ea0808861004b18800c080022300fba0801a080017f00c8b480ae334330006c0800185073c78805808247f1000528808408000a30252008048080033b08817080540f5a480006080bcd1001ecc8134080359b00c334801c2e8f9c00360802a01007bf0802602e42400420386e0023408012b9006238827c08387bf000080805e0a4e04d00000c80120802803009420802a05658c0006080010f08003fd011dc1014040d540002a20c68c00340805cdd009774800c14d8340006,
  0x48d68001a0a91bc008e080083f0026e8802008002e700a018802a080473900308c806a0804b4901da6080720800dab00447c80060801349051450805c767878004608029a10006fc8098051d6c007e08000c7014000800a026a84009e0800833002bf081da05fc1400d008002a108fa8481620f229801a425ee70001808000a3717060815017808000541cb01800f21886d4008a033ce0003c029f4800880a1e6800a42f1a30000c54b25800760eeb3c00540b43b4002402d1bc00141a252c010e0d7608000c08008270bc840804e080045d00518c8006bb3c28000654dcc4003c0800f07426e2c800470e36c000e080214101c19080160bd8940032068f6000ca2926a403f8a3c6fc000c0800377080047f009efd004801fcf4001208002650b167081d40269c802460800a499e71cc8018,
  0x80011b0517dc80300808105000794803c0800d3f090b8c80664c9f8800840801f7500089080d201dd4c02c223c7d8017a080215f00b334800c1c6704002a01da18001e20ba940038080096b599a2c80f408057b501a19c82824485f0001808017d5001080803c3c77b800022cde2c005a08003290109f080540800e5d0086c880720800db70272b48006afd9c8005408002ef00701080c035f1b000300ff0b00042080011505ed8c802e08071fb003390802a0802ba303086480ce04c06000e808003770301b0806c116bf800740885e2f0000b080be0943f7700000c80380815c79001edc802a08013451d9db0800c0800737011e888078080006b023d3880040800aab004980827c080ca69001d28805a08010fd001aac801a08023a7134a2080be3d95b4012608016f90043c881147e9c3000aa080019100eb6481ba09e7dc50000188128d3cca8000c08019a9019780801821c310001c,
  0x800d030051d08150080092b37b2908012102cc400766fe460007a082538b0004fc826e08003470150f0822203e544002a0835c9300010880068dbbec0002080121d0016a88040613068000e080413f0007c48070d6ccd4006c5bd244003e08089f5000988803c0249a0003408003d7177768832c084c9130002e080cc04b21800f60804fff00038c800a080051b919278808a080e2cd000114801208011a70017708048080044503bd008062080625100394480460494d0007a08005270b62f480d804223c0070075a44005008004bd0b8f9c834c080024108003a102145d001208000a3025e30800208013bb0076c4800408005cf0d4ff4802a0b31f0001e023d84003e0803c0d010948801608059db0026048356ba43600070080006b04920080840800d0f0013c88078080058114b3088060081008d000108806608001fd58af34819203205800120807c07002a6c80260800a3900cf88800c080002f080017521ee91002a,
  0x4c8f20005808000e9013dd0804880e3200008080b6db000230800c1aba3800764db76400480800af10641648030080058f0041dc803c080cc2b00012c800c08018550b6214809208003d70a1d6880425222e404180ae60c02ea080b9390001a080100800aa9037380801a01b01c0036090b8830000208024080b26d005528801c09dc200074d4c1080022083f5b300018c8006026118001e087fc210000fc80128cfad8000611feec0006080002b06db30804a08081c70011ec800c08001fd00f53c802208030e500bc4081ca0804289000d54812008019ed13faec8070671dfc00060a470000f608168490000fc81be12126802140800eb101bc30802a080606b003024804e245580003208051df00262c80460800d00042074c9402303cc02c001e080b5e7000470801608024d703b0c4804e08199450000a8800cdc23f000447a22e800243c1b400018,
  0x80346301f1e480a80806c590113d480060c1ac8002e29ec44004e0809a13002b5081467cd0cc03fc15d9dc02d608016f91f90a08048057e30001e889994005a01e16000167a97b4000608004fd037668800e08035bf00ac24801c081a9510007ec800602d4c800420801607007974802c0801949003314800a0800e951c81c880a4080d567001cf08028080001f080007f072c01005a08004814b59ac802a10765800060800c25198da4803c0800cb508c3ac800c0a7262f00000c804208482b10000a8800c08017a5000b4080540800167560a78801a15b47c002a01a210006a029bec00a20800125064c08802c08004d5017ae084ccab67c80032095be4020e08003b900df08802008001d303f778801c0807771000210801808008cb0076e0803008007510e1f008044080051b120e38800a080ef9b000684804808002810177b4809808181a9000b84802a080009d01f2b080600e4c500082080204710bef480b6,
  0x20c80004e080065b006bbc800a8420100066081b9730000fc814c06457c0120d17b5c00dc08013f90271bc81640800c95105f4480160801421003480805a080187f1302cc80620802903001c288004080042d08400080080800185795130803a08002ab09fcfc81ce5e57e0037e080011953bfa480d808e756900003c801423413c00960803f79006860803a02cf94001414ce6c000c0e6014000a08025070786188068067498006c081755d000610801ea63604000a078420005ad5f0b40062080017508003fb02eec9002a06b4ec02f40800a8b27ff1c81cc2dccfc001a08001610800445030da1406c0803379002f18801c142710000c0800a39126318802008016d90790288030083b7f500017880160800d0f0092ac8042041c580008021de800481967480016db8064001208054d1000d98801808006d3022bd8801aab188c008a0773c000a002e380012e,
  0x21f64002802f7e40024080008b08000b51bd17d002c0802fc300061c86cca3ed0400101d87c4000c08001df3a04f480060b176800564930fc006a082578001208000a71ff56c8050068be400221da900010208002d708190c820c08047e1000ddc804e085e9df000088804e08038c50252c48040995d84003c0274ec001201e3900030080134f00f4b080140800e2f3cc32880540610a0002801b7500008080003b08000891b1101001e0808e1f00bf6c803a0815aa5000690802a080243d00e214805a08ab779000018804208039cd003ec4818c0802573101fdc801808018eb0068dc843a2558c80046080840501629c801404d2c4003606dd4800ba080b0fb00143c8022080224f02cc1080120392340008080016f08002810908e500520224b8012208007e100a33c8010123aec002c0820e4002873f52400209746ec004c080ffef001824802c086eb4004e,
  0x8009f705a564800208361d500005880526c0954004a037ea0011a0b4f8c02d006ccdc022e3f4790000403e0e8000c0803d21017cd0800e080d7a7000e5c802e39c408007e080b8a5007d64800e08025f70187c08054082ca5300033880482db7980210a235f800106a8888008c08ac8bf0000b0808808018fd001860803e05579c0016080002f0800107b5fcc9000602978400c60739e0002a01f6440036c274e000360801ac901c1ac800c3c7a94002683f0b000c4082549900076880860406e400100e5fd4007e04cc200036231a740030446034003862dcc400040cf5ac0048106374012608176d7000480805c6709a8006c7b149000960800cbb6b077c8040080585500084c80125335e0000c06c58800ba08029f304154480a4028f1c00c606874000300bf4e00006,
  0x8005d50079b884ce08001c100b02c803a2ba838000c080001108002510ff0010018050df0004e050d540066080044500ca68804e08000e9010b9c800208021c10056788024021e800052084856b00015c80300803cb50044ac80b6081304b001eb08028080e567002340804e034404004a08016e1094810804618075c0050100003d1c852480900802a8900d9c48042080033505cfc080041e6fa8002a0801ab10abc0c803c0810b5b000924801e0800e7100a23080de080160f031cec8026080096b1924b8803c080f2ff000b90804608b546300003c80540800137316e6c80c6080336704a7f08138080064d0972008524082354500066880a8a0f9b8023208002234eedb48002080033d0a3a00800a32ffac00320f6f8800420802ba90296b4802e0801f51002088806008080a500c6488020082d5a70004e88012080819b00c1fc801203226000600630e000760808fc900183c800627e1a8003c0803c4305cf10802008012b3001310800a,
  0x3a3a400180804d3301583480260f3b8000060a9594007808110870012048018081f7e10000d48024080112d011ffc808e080094d001d108012d738d400740649f400060ae6c8002a080b2fd00025480121dff60005a09bb13b000014817e0801b9d000f30801e08002f911ff648014080052f394904803a08022e10552a8800e0802cb700b7bc80120da678006cc704c0003601c9fc0058159894003e0b0d6803101368180122080204700327480780800bb7098ad480225702d0006e08004bd1663248096032878004c0801bf70025b0808c0801b470018c88066130aec000c07699c000a020a6000060800061121df4804a7a87c0001c01e9d8002633a12c00a6082090300051080260800199077a2c81d409fc0400e401efd4009a040c800012100734001e845760007208016ed09390c803008002e702904c80da,
  0x800cb5009f3c803c07604400120804b65005c70802405f9e8008408000c70800151052f8100901c842000ce08007f70098e480160800ed52bf6f8805c0801327001a2080060816a09000244803a080033501d3a0801408036f7012d58809008016cf15eb88816e0800e95021b2c864c08050ed0029f4802008079cd004fb48046aeb6e8003202a254000a0800355009ae0801e14619c017a0f91500020a970b0001241b874000a5a5d4800440800b2d09a21080240b08b6300000880240800551004060803c02b4a8003aa74ccc004808003a90d1484801e08001a311c9e880180800fa763a458807e2902d40002091eb8003a120534000e08ba99d000098806a0a6e3c003e18cb38006a080078d0075fc83ba6cea90033008079ab001410800208034010015a4800a08ba880002116f140066080392500d9b880428d6c4c000c080b659001f9c800608058d30004a08052,
  0x580ac400a274c508003c080105102d900804401a048006c41a6e0003402719801100800a93003f28803a311784002a0802e9300261080380803cd1000460804608013df020184807203c7b001dc0382480016123dd4004e08002690a4970805c0801c4b0235588012068b3c00540804d1b001544804e0807cdb00043080061559a400404175c402a0080009d08000ef2a8d3d034e0806efb009678800816ef88001808318e50000b8800c080032b20e5d08028080312708d8408042085431f00003c800e02bc6000460800481029f348008080088300baac800a080737f006150814a0b235c000808155c30007948016080ed55001e60801a1a71ac00420784780120080103f0350f883a80b09a800b4044f900022080125f0f144c802405121c0006080034762d378801aa29cac012a0803b4500219080e01386d0000a080137b04ef9c80262578d00022,
  0x8021c714b774804e080008b080029301c541028241c8fc002ebebae0000c08005d50c9eb88030029478012608035e70242f480c80f5f740004080354100e8a4801a080729b00187080101fdd30005008021e5016f308066080005933451c81360800e35001a2882f42722b000420566040008ad46dc0016150150003c08012af006dc8806e080ebb700529c808a4275b801140a312000460635f40072080004308001752a45f101320f3ccc00b00a9b2c0144080ba2b004c648114a489240042023de8001cb3ec80005c080013900f2f88058080030101711880c80809bbd00e57881080801fff0007d880101b6e880006082802b000dbc80300800137080035b00bc9500620800f0b018e98806408001070800115124da10018080003d3742b0807401a2e800460800425431afc826c01a89c001e08000df088bf880785c9018000a081bb8100021c804e0801625014bf88038080df7300047880ee,
  0x802f4b0006e480260801bf70ceb18803408002ef0180c0809e03d594004247f38000160bc5d400120addf00212080815f009b5482260d8840006008020b904e3008008080002905ae90800c0800923003158801804b448002208005cf0126848002c00820004c08001614bf258806e087631500006480cc1e01ac01f223989003c007a09000281f5c6000242652a80018035dd8001a479fbc0010080043f0139748036080086903ab1880662d72240030080013708001610176950006080166d1324b0806c19f78800380808ebd0002988322082c78f0006cc802a0802065085170805c0804f490004b880060840440004080230b0271d4804e080040f08006cd003bb9002635af3400044041e400ba080056509f060802a206cc40044088d875000104801611a4380014b3bd90004618c7ec000808001334a07a4816802b804004008001a5053b148014,
  0x8004c701621480060805b1f000d4080b2081d8f900039c800297f618000408008a500a650804a080b5ff002e84804c7de8cc00c208005d102522080ca086111700014480e436759c005c6452cc009608004e10286a0842a08088f300909c802008c164000a08052ab0131888042080028d0190d4802c11ba14002808019810502ec803804555c003c039a7c0046aec9d8000c0800ec30f61808020080044f080058f006c41007e0800d3d0d41ec80d23d70e000e8080002908000590c36910104081330f002be8812007391800f43997e0015c0801d5d0ce29880140e95c00072080d5f500056c80760804b3b009db0802a080b17f0002ac8032080099b03792880403a90c8000e16b71c000c088819500007c801c347d9c00080314d400580800dab0c870c805401e144004208006f703fea08324080c4eb0025388030080098f015d3880fe56f06c002461cbdc003635fe18000a,
  0x802fd10041d8800608084110012ac8036081b5510015b0801e080058f0036d4800a0800b5701d760809008000e503c540801408006c500479880a60816237000204848c02b524002c0cc89c02500ec7b400140882ccd00005c8006030ea800280800017080009d1d6a79005022fbc8002a0800d811dba0c805a0965211000010807e080128f004b4c80520800511142cb0802a0801a7d000984801408271a900014c8046080a6d500022880a84d4888008c080161504100080340c25080026d5ba74001208013af007d38800c080024108004a900b591001201e01c001e0800a85004990802a44e59400165d6db0001e03273c0096641d48000808216b90005c880340806139001050809c08001c900a548805c08002ab08002c5006fe1005214eaf4015e08004bd00ef008288083de1d00023080300801d6300991080221b1c5c00600810dcb003fcc803c08003f1c57c84c0540800101055be48114180cfc00cc06f87c00b0,
  0x49cf74002608003a115eee881b634f5bc006408009ef004614820c0800355024d64801c08007d30036fc800c080063d080079d003e7d003c29535c001808044bd00ca2c807208007db033e1080480817d1900018080360f177c000608dcd8002608073610006c4800a45f22800381c0978000a0a6da7500000c8032463c400108026e10015a08084250151a480060800061150e108032417dc4001c0ff77400560800761102b98807008042610173b8801201c4dc00060802c7700094880320200d400b47068d4007e080121f030a7080520803d2d0005048012dd137800620813a2d003c3481f80397fc01a208064930040b08080084b9ad000110833a0800161115d4c81040802897013f0c80280801855002b148006080a82b000168802603fb4400340806745001a04802a08003295c34908024080059315dea8801a0a63b400360804aed00a918804803d3d800dc08000c50e9700802c,
  0xa0cb40030081df4d0010b480ba0888e7900003880480820fcf00093881a2099f3c026415d43400c00804945009f6c812e1074b000b208001e7068d84806c080549d00c59480260800949bd61a88010080123700e388805608005b30183948030080202700d784801008ccef500005480061ce030003c080006b08000c102b549003208003cb0161fc805204d6d0002606a2ac008a080cc61007f90804c0582d8003c0bd4e000140ba4a800540800e1d0ceff0801608000e573125c8098081fb3d0001248526080008b080033d0d3ab9006205465c00a2080116303b560805233108c002a080d8fb0002e880240818c230001e0808603434c027c097d24005a01b878001c080118d11c2b0801e081b40700024c806008013ed0203ac80060800b65776c58804e035a9c0074080e6cb00072480965a753800040803139000570800c3ae558001e0807b77001b6c801208003c7038ef8807a0800cb3012afc8040,
  0x7b296c00300808fef001054807638a660006608010a3097f2c801e086a093000078805008184f3000c0880a808007bb03d898806602bcdc00a875bd44000a135a08007a440f5c009a0265b0022a02e47402641aa87401360804be3000f78801e084c98d00012c80029cc8a800dc080d7bd001dd0801e082522f0000e480240a37b2900000c80140c9ce7d0000048022080150b00a4a080842a8da8004a0477c4000408d534012e4aeba0006c0800125010f7880b42b83e001c84f6f9003e8024fc000a2080097107263c800e1119e000220800eed61052480ae0f60c0000202e394004c01ce6c001e1ae758005401a94000389fc3b0002810c200008008ab0001d2080329909078c806e080161900e18080b40806dc30002d8802209c5b0500000c803208002ab0800445006eb10084d68058003408004ff0045008002,
  0x2dfd0c002a09a9900028081ffa5000600803c080023b030be8803e0810a33001afc801c08148e7000804801208003d1d0af70800801a02000220800101078e1c800838c3a400220907977000018808007e1d800780866a93000218801207d6a4001865e2f40148080050b01a334823c0e259400040802383005d3c807e080052701b16880086e92780114083d84300008080700410a0005c5e6138001c0db51000487af16000b6082b7210005bc802e102c7801d00800a3d7fbce880460801c8d012ec480560803d0d001180802a1993f4003a0846da100007880360805cbd00c87c810a5fcaf8009a378fe4001a21a7500084be0c48021a0aba2c025a080011958fe208030080033b318080800a080093537c92c801208001b101c1b880c808a08802020f6c6c00200800e5d0260b480a008028bb000aec8036080bfcf0013c881e008016750083e8800e,
  0x817195002db080360801349000c4c807007029c010e7d74680050070f5800700801d3907eee880260802b130005b48012080067f004dd8803c08004ff0767e0800608305c300019480720258b00034080040f971f58803c080023b080072700be5100de40e924005645d6a800600d8fe8001e08f154900001c80104000740012ba988800a40814b85002f60802808000834d3f70820408000ad323118823c025fd0033408000e5080048b043ff900500274e8003c080160900587082200e5170001e485fac00080808ddf00a0cc80060a49680060542bd8001c080188508c7c080086651700004080065513ea688054080195b17aa8080060866d27000114803208046df0005b080a6100002fb674d480020801237000c40800a1f452c009e0803979002530815408000f10611e88224080025f007d80807001f86000cc080568006204012c00e20800133080024b019081011409cb2803da,
  0x85cd1800cc08028d5001cf080de5bb02c00f003ab44003a65fb2000080800125040f10800a080050b080062f00585d003e08006470448c08016080092502b6d4808c080ba55009adc805808002c50e1cfc805a737e98006c080005304fec08174b0683800481a11f800720806305000a2c84e80c01b40024527f74001608006fb0254a0802a0db5dc00440cbbe7f00000480060804ee9005d3880b80906eb90000188056080080508172480fa080016f012c1880aa5c484400460807d750001c88068080170f0061d8808a0803c5300ccec805a1000011080003b4893b100be4660a400500f15a40172080094f001d10800c0bb93800961d13e400300810799003bc48068143dc4003a0800025080018d7003f9031408031a9086f60801808005c9002dd08018ccd7c0002a0a95ec0040080247f001494813a08008510172a88334081a5e700039080060800b2906e37c801803dd04005a9071a00038,
  0x2406f8009a47e5cc028a0e1dd0000a08051710180e4809e20942000160804e79001074802c085ebf10000c480463a3230001a080a5610008b4804008043a501ad6c802008badc70000648076085cd8b000030806e08052eb0158a4814e0800841004c0880ec0801d7b00652080400dae20002408000f1047aa88020bfdb7800520800665004884802a0ac6e0001402eeb800d86d5308002244283c01d0080402101cc6c80160801279005f2880960e013c00127539a8000e0b3884001008a323d0000e4805c86a77c003c47e1cc0136415230031a08018eb0010e4800608068d7000cd080341bbbf80006080059301338c803e080169f06b120817e082f513000aa4814c0326fc0154080044f00ef7c802c080bed900074c80060802225067b4080466cf60c00085a086c00240800fbb001b34804608004a3071cd0803c022cc80140100001708001010d0f294168,
  0x936f2500001880028e4cfc0022af6ec000c2398c8c017411473403a20801e8f01b670802893c9c000020a41d400300800a21b9b32482260803db5002df0802a081d9dd000594804416ba8401da0a4000000408000df53d168805a0804d1b0046bc8024385bfc00420fab1800660809073002ba4802a0802353000f18801208010f30599dc8056080eb5b00503880040800923794b80804e0801c55095754803e01ecb8001e04060c0010080079d00cfb4801e072210000c11ee78000c080be6f007aa0808a081165d00030c80a41434d4012a08067c10217b0817a035b7400fc08039dd00168c8050080186704611480a223e9a00010080002f314700802cda92e800640cb5e000a8080753d00129080f202144c00f48f1a5c010821395403b6080277f009a18801e08045ef000d048028095f1c003802900c0016053ca00014,
  0x8001df0b3b08805408025bd03a680820601b4f400ac0805111035d84806e08005cfa547c080a608001eb08002ab00c1ed002a080a97f00aaa0800c0800a756aeaf88024636e4000ba02ab1c007477a7040184188ba400aa10d6f8007e3505cc007608004cd1da120803e03cb0c006a0b6df0013eb770440006080112d0021a880f604af4c000c081854d001344800208000e56c3bc080120800b93011bdc8046080028d010230802433dbd8003e080017508006ad015acd030c080121d007364814e08a1ec7000018816e0800f5300120c80306172d4002a0819303000e88808a080016700ab0c80320800c9d014290806008056ad0298d080240853b250000c8800a0802573000ec48030125184008608200ef000658805a05b15c00580619a40068025eac00ba080083303b7e080e408001eb01d488808282f4dc00607f866c00540bc49c000c08004c1076674800e214c4800b8,
  0x80020b080030502f08900f60801b4100b87482bebcedd00002080187d0148048006080550d021340804024c5400014080380b002128804e0814b3300040c8012080094900453880340837013000150834a0854fc013e925760007008000f10dc980803c08001e708003e500adb9001a08002bd9eb8448034081b469000534807e0803f7902211080a408075eb00021880d00800d8d00c46880620801d9511ef248028080267b000d8c801a082955b0001c08030246be00124080108500df688086080116f02a6a4807808058f9010ce480040800359033eac809e080003d08000471a385900f4080035b04833080960811de50007ec81fa0802903040c9081c030fc9000fe05e594001601c6c800600e1d98004a5e95a400104428fc00c60801583003708802402c7600006080b501001374803208279d700023080701624b000e60800aed0090ac80c03f93ec001807d7ac009c929c24001c08067bd00492c802a08003fb0af7708054,
  0x80244106a8b48488138e740060080170f018e74801c0af47c00120804a2300465080320803e1d0108748046081143d0001e0800cbb7508001202a8dc00440864d2700007c802e080234505acc0803601bd44004a08ce40009c0801fa500347880343a7be00002193b2c003a88f518000c08029ed000b10800224099400467b28800006ac5ef4001409ad32f000014801e0e94d0000409c1fd700001880500819ee90021588186083c64300068c814e034a4000b04696600012d985fc0030080024b00934480040783540038d60ccc004e08147190009e88432080008b0af2148030c0acc40028080003b080035b05e43500180ba1140018084a3a70000cc809020bca4005008228070002748010aa9ae4009208513df00017080a6081b7bb0005dc80360800851432a68803c1df82000300309c00026082bd7d000064801c08223bd0005348042,
  0x3ae9900068178fa000420803b2d008da4801e08012410b3f6080e403c3080016866244000208009070031488028080392500c2e8805abea9f400300800eb100560482465ff538010e080015b08003d100c47500ba08004bd2368c8801a0800bdda10b4c80fa304ec0008008019150028c083b8080026b00b1f0807e02475c006e080607301515880540801565003590809008005fb004bb0803c080622100d328802a080560b009fc4800a0800059030cf080021b44ec00660800b9302998080421d0c2c001e5035c0001e080051b522a9c801c22287c001438996c003c0804789002834801808019cf000cf48060bc7fac0016322530002c041738002e9c43d4000e224240004e0800b4700de74804e45e81800220802429000aa4806c08005cf0079bc80020801e710026c88096082db2300019481121c3668003cb096a000200800c5b3e6de0803002e7000442,
  0x35dec039a08000653778c8800208122ab00232c80280931eeb000024809205ecf0002a08006fb008a348028080045d1cd52c801876068c003033783c001a0800f95008998802208004c14276148044080065501f75c804e1358e0005a213f1c001017454c00b0080005303974c80ac080229f004974807a0493a0003a0808a4f005184801a0800815001d1880105ca708006c080004708001e711ac01006008000b5018540807408000618c3528801e080585b00040480367a8070007e080296f0109048010080118100594c84140803661048534833e08009a301beb080180844c0007e52a46400420818ac700014081060800a3d59a7ec8042208710000c08051f500a1b880321a381c00fc08004b1029014800c01feec001c080156b0290dc80ba869bf8000c08000fb018f6080140805491000a7880160218ac002408009e32040fc8006080fb4d00010880080803e0f056b48801008000650ed1c8800c,
  0xa5e24004e25bc40014e04641c02880826fb9000c6c817a0b3b2002c608006070d0c1c80d6081320b0009488008080014b0646b88036087ffe500004480ba177988003408028f700d59080061fbbc40086083732700068880160889edf0000848042080013d014f28802608057d30022848052080319f01b288805c1848200046081888d00072c8008080062b00805c800c1fc594003aa8739800200800b3f0019d8813e080545500637481c6080619100d530856a080690d0107ac803240f1c8004608012fd100cd48036080017f01c8008006080008918e304804a0a606000300837bd3000100801e08001eb00bce4800ab71f50003808002dd1e5e40800a4a9664005008258a3000094801e2a169000b40334d80004080049d57af20801263edcc00a457571c00300451f400121c9b70000c08090e90003b88028415f6800f6c6a25404be03b9600042,
  0x72f3000180801bc5002f40805a01ed7400200bfc54001208000c70c86a880280800191560b38800c5433c0004e02685c007821bc4c0044080015b033cd4804608003f125cce080300311400038029cb0001808492cb0002208022082de2f0000cc800c088269700006c801ed9768800780800bb700a15880240800dfd003ed080bc0801b9106ed88801660e2bc020c90a144011e080594b00b83883740802605007e50801c08001b72946a880387c7f98000408002a501344080a2080473500089480a408008590ff50c82200e3754003c744a44000c080283d00e2bc805455a4fc005408774fd00005480140c9c637000004801608005c904dc40801a73c724003a08000b5080037306f70900020ba554001e08004a319db88802a01eefc001c0800d0f1fb51c800e0802fdd000fb0800a0801c8b000a2c800e02c300000c6b59b801020800985001d5c8034080006708000970350350050,
  0x800ec32a81cc808ad19ee00018080064700d71080020838cc000408013ff01d10c801e08018d1044478803814ae18000a080023b041d9c803008020b100222c800c382dac00e6404ae0001c08186a3000e5886b046daf800182ead08008201b75c013871cb2c00aea358580008080020b049e98800a08008331068fc8002a4c920004e0804357004da48024080553d01420c80f60808015000e90806a08008ef01fb6c80081170940028080811d002004800e0800d8100400080163f6a8c007e0af398006e0803983000adc8052a2fc48007e08039bb0737f4800c080b201009f24800cc1533c00080805fbd001ff4805a04b5780046082d96700047480360803325000c90803008005b30446708008024e000066212534000a08001c902cee0806c08000df0b49d8800e310fb4006c0800517131804870e0801c3300132880280801241001308802a080302303744c8012,
  0x80161b00d40480080800fad0badc48028080154113e35480e00ee564001008000950ac29c80360875c43000030800e654c4c004c08010790017dc8008080314b024d7c80165307c00006080045507cf74800c06fe4c00140b1adc008a0801fb50864208004080576100163880620d9bdc000a08000df632d00803c08017cb001e48807e08002c55138c480862d818000c60227cc003443e96c004208002811001b8800c59a8d00030038430000e104774009408006170039e4800c08001f31017cc800cb3250c00422c0538002a08016e1012fe480420804ecd027e4080241af5c800f0abd9f800c208002772b12dc84aa0801f7500df40805209cfa2900000c8060080013975d62c8090080019105bbfc8024080233300ba54806e08018c700c1e8803c34ca60003408032d1000be8802408016b50021f0800e08001c90426048076080136700895880080502d800480800f431f1af8800a,
  0x800295012bd08036080013926cf04801a0802db30367f080420801b9d00b854807808016e500180481a41eca040028853f74018c08082df00803480bc080007f08001f303383d007c1b999c0314a6e26c02c8080183b0236dc80140827cad000164801c09efac002602dec8002217df84004e4eb628002c08032ed00200080361580bc00049fab6c00080611d400e80953f400fc080285b003aec800e029fa8000c08012af021980803408021b5001308809cb8dd60004288959c004a080169f004e2880420801529001364805469370c004c62538c00060cffa8003c0803b5f009d80819a082966f00006480ee1fa01001221e497c01326c52a805400a24a5900000880100800425889c3880720800f6b0193bc801808004d57f9a1c805608004ff0aa648800a083ebf90000e4804a0800e5909cbc0805a080062bbb0654808a08005ab025058804024e928004e,
  0x802c81005b30801607cbb4001461ba34001e08008f900a5a0804608005ab0052bc8012086ff2500003080c2b728f4010c2d5c1c01d64630e800f0081052300147880301804b806ba8ee07c000a0800e87040ce08036085f14001e560c580062382f24001003cc0c003c260184000e080020908002bd027e010034324a98004a042224003c0800db7007174800a093f657000018800c5e10a000080ac070001e0b536c000408835c001e193230002008012470010d080100800257b2cf508008080103f0663e080fa05dd740212080bf6b001738823a9c748400e86bcfc400c004b57c03d408062dd00142480100dcd7c002a0c93d800b4047400005008010790019a08016080028d07401c803e124b0800041ccb30001a928e9400180801c19003e9c807208002f533101880120822ccf00062c803a,
  0x800ce54346f8812408000a308001b11233c100260801db719909c80b4080017b08004a300f6f5008208028df020328812208005030bc5fc82f80802f6f001554802c08134bf0000ec80100b6c4c0036080158321fd5080c6080232900683480262612680054085325d00007080d20263bc003a08001c90347b880200800265109228800a0829615000b6480a4cc658400d2cf9e18016c06f84001c208003a100ae3c80141134d4002aa22d400018080715101be508010b5f7d000bc083b6dd0000f8804c04ffe0000c0dba38006e080007f02303c800401dbd40042080a5e9008160802c0bdab8018408009073102008230089553900002080be05816400020800b3f002b6080040804a57001128800eae7c9c002e08013271e282082a215d00c004208007cfa8cfe880280f00d8000204e9bc002a086b10002802fd60000673a784000c080399b002f948012080064707a1788014,
  0x2c484000e08001b1080075100cfa10010080955f000b408044da204802b69375e401520d004800ae9e386c007c69881400567bd2c8026208001254c581c8030080d397000c3c80bc0a1cd400d04beacc018217a988001c0511b0004e0802203000744803008c8887000024800e7d7cb80024081c2a10001d08070080013907daf0800208222d70001dc808a08114dd001e28800c86b1c0001e1806d4003a080079d006f90806208019b10020b4803424561c00f00800fa7560c34838c1107a4025208005fb0c4cd88034a660e00030039f00001e0e9f640006080919d002718807208003731ef684810a0f6dc0004229a8b400126e4ce80028080469d0022088006080091d0042b4802a08029e90127c8803e10e4e400420a946800a260d9ac000a0805ad3000c3080120822829000a2c803602088000a208004e1005acc801a,
  0x80003508003e514ab0100060812e7700295c8016919f380014571ca000280802287020df08066080ab9d000d8c80600800b9304caac800608027b301e948803038b938006608003710044dc80060800ddb001680811a080108502d234810a1714a80462079f540004109284000e080220904573081b008b335f0000508120080cc590003b0816e0811081000efc80540803991000de480280806971007b9c801a080137b002528806a144a74001e0800c5b24808880320807e670002bc80589b3a54002c06c56c000a080002908000c705ebd90024090e54500003080240224880036080112d00642c8002b43868002806dc6800360800ae534c884805a080186722a0b8805a08224b90003cc801e0800aab003fa880126713ac0008083bc2d00044c803a080020b4394108018080d9450013e080840ebc68001e0807ca300770480240537b4001e34e5b80014798fb0005237e78c001e091110008a,
  0xd49338004e080260b0008bc802e1234b000060800125080035f00d23d000808006fb0329b480661068c800b208012df08103c8162081cc51000e408290080649f0003e080044d90580008084f580066080f8ef005a7c81b4080680301b5f482fa080052921f2a080020683a4008e03b340001a08000d3047cfc8012071dc8000a3fa26c000201a45000e8062b80009e0848bb300008c800407c44c004e0826b7f000ba0801a080565d00115c8048068ac4000408000f1080017f14e2b5004a080501b00034080a205e18c006408002e353189480200814ad300029c809408004631d68d48012d37f880056080026909958c802408008ad0b37a4803601c418003a080610f0117e4803808f4a9f00001c80c0314534012a08002a505d45081ee01e97c011e14d588021808002b3045548806c209510031e085ff7700024480c609b948003c088402900013080100803871000ed08008,
  0xa617c00060bc508002a080244d002d3c8032d3aef0007201dd64001c0801a03000894819a080016108001a3021b810088080181302bbf0837402c46800340800107016ce0800673a58c0020478fe4001c08000ef3238a4802008005810becc4801c08036cd004d1c805008012b900152c8048080055100731c808a0802f7d0154a080400802c3501b7e08152082f0ed0004f4801c42264c003208003b9005320801c0812b7b0004988068080af2b00060882740800065080008303b011006c08218390000a880020801cb70025e4801e19124800760801c2d0c924c802031969c0034081c62d00147c8056080048b00b588801020e4580036d1082c02bea96b90009008004c1080055100aef1005606a1bc00180b108c0036080033b004d38800c08005fb080c50804e080802100dd3c80ccbe3b8c00ba080222b06798880465e7ed400fe2c3ba000282ca21000240f5dd8001e08004090500048002,
  0x8845ff00003080b001a11000280806997005520802c0800f0b00342880588dfb5800200803d3f0013e88010222be8006e091d28700001c805408002650152bc800a080808f00036080b601f9e4006402495400560809397003d40805a0801a6b000d84818008001df00eb2480d017b8cc003c05781c00142831fc0006080143b37dbc0800408249d3000df8802404545000240cb1a8017a0847231000114800c033294035a080015184f5e8801208c693100003c80300806cb3002a2481460801f4b00468880360802b8d0036f48016022ec00020040e800042a0001c044255270800840800a7500c7b0800e44e874003608068d1000d5880060863f9b00004c803c082daf30005e4804cc21f3c001e021b1000320805d1700051480522e813800200e15a8003c195bb0005a08007792acd9c80ee2703c00272080040fae75ec813009dd0400b4,
  0x8016f703fd84806445951c000c42b3dc00140b5cac001c1ce5f4005c0891d71000064800c04792400461d2308002601b9a4000c2a670400a8080480101a32480540331c4002e0803c29003480801207b774001e080b4130025208092a484e40022080067f00d7b8807801a1d80048044b38002a08038d501d97c805013320400121c5160001808024d7003e50801008003df00b8b0808c0b8ee8004803d4a8002e0800b2d008184807ac0b36800ae080957500b89480a6080166906e7308030080715d0002108086043eec021408001cf051f6c806c0800b650017f4802605ffc8002a084685500005c8148080373f0015cc81080800a7b6021b480e46aa8d40042080665b003d08800e0c7e7400106f1974006e080c6cb00682080ba0808a770001fc801e0811cf5000170803c08009eb021058805a0800dc70668cc80ea08008510051b08310,
  0x6ff600006080969d00051c801a11d0a0004809933ed000010821aab6ef4011a08349bb0006a8804e0812f4f000384803e99c5b0004e0c801400160401b8006e08127fd00041c802a0822c430000f8801005ef38001209c36c000c08265f900021c80660237f002d20800d130200a4805a09d4cbb000008802e08000c505b98c81ce08002ab0517e0805615eda40036bdcdb8004e2412c4003a080eadf00118880b08baf48000608020b90032148046531240000e28d26c0096093ba800180800f310569a8802408002e308004eb015c8100be130314008c080079f0024dc803a074c8801e607f704000e08008e901ee508028081997b0000c080425c778c000e0800f470515608034080326b037cc8800e08047b10004ac806608a28210000508030080059f3512308004080a207001f3880601fca28021835970805aa0813c910028d4805608003fd02dde88012,
  0x8009ad00d858812a0735e40038080ba790083bc8028081d30b0002ac803c0805c4b00299481560800e6b006720824207af2c001008032a700f6fc80180801307037c2c800c0804dc90005648002050bf0002a08000a705f5ac80121078a80048b103e8008208beff9000024801208012971f50c0804808006790088b0800e4c2874001e0301b800f0305948029e080086901068c802c080345700506c801608028bd0e98088050080e453000358800a0803ffd00444c8078a3a2bc0030080147100da6480d208000ef4bce7080ec48ad68007c08025b10009c081380ae21000da4c795c00f008001eb03b44c807003f47400240ae63c0008088155300005c807c080b1f1004f2c80208a6d840076084eac30000608066434afc001a0805585022ba0802801d970006e080006d0e8954849276c69000180801ead01cd208010362f40005406ffa80198080079f09b1d88024,
  0x90dc3800180819d9b0012188038188d280034080064d080067f00282100080e1f5000661dcffc002a0805d4f00205080b208007db0e3afc804e059d300030081a0830002708066464934000e082dcf500069880120812d250029e4808e16ccc8004a6495bc033408010b1002eec8096128dc0003e0801e130261ec801e08003c7007d78803004f5f8006a08039eb0005ac801a0800c3106df60800c080880300081880662e1aac005a480fe800ae08191dd000a4c803608011fb0d7cc0800a0802273002e74801208067370037c8809e080321701cce4806a080269b008ad882520f717c007a0550a0000a1a1fe4000803a2c400643013740018080179f0bd9b4803810468400360654b800100fc31800501640d8002a0800edb001cac8180c4e73401780696cc00200883be500007c802408005d1011854800407116c004808274c01d6,
  0x180938002e0804aed000bdc81e20807121004ad880040800617051600803006d020001408001990666f88028027828005a7caf94003c0806c5f005d3c802408964070000fc80360a231800f0080018500cc1880485464f800601800007d5bad8800e081e03b000c5c805a080a05700ca88805e081dcc500167483ec087caf300004480249988b4003408003a9d4a954801885341c000665d678001408022f700172080b808928db00003080360807cd5002484800606c49800540802f45081ff080180800e5d088b608080080036d4de9a0801808569e700013080102082300012a2180c0024080553d00bfac803c388be400140a3ec404cc06330c001e081a07b000810800c0802f29000a688008105998008474c080005404ede800280823081000498801e02e32c001a200000da333488154a047f0036e0801837145eac804c08014e71a4f2480060801343008af08024,
  0x7a502c002405d954004e080051b005ec8805c022220000612d69400cc0801271003cac8046080183700c09081f21a984400300803a1301f6bc8044080037700a09480060800d87001d98806c08066e3008540802408089810006c8816862a508016e07403c01fc080142f14c8bc80201ee9cc004e08031db0075e8801ed1749c009408068b100099c80140801b2f1137bc8040081cc310003b4801e05c7f00024083388002a13f1c4000c1035b4000809c58c001e469c3000c008000e52f2990811408009d9c1a7c880362e4ef4013c08018b3072024821c080052f1ce774804e0802683017df0800c326b08003e0b90440124040aac045e08000e50800373061079000a0801eef0b7114801401da7c002a082975f000058805408024dd0bf380800408006650165d8802a08048a10076bc801a0803307071930801c08098bf0002e88056080836f00145481020837d0900005880f0,
  0x80099b53c23880240802f4b02838080360800fa314c06480060801fe1000be8800c081330002008000c7080026b067a5100640800b3f2908c88138099c42f000018800e43c8340018144d34005208032cb0139c880d8080013d022d58812208533a7000244809402bb3c02de1785d00016081d33b00039c803c08002dd01ebc48008027c44000c066b9c011e33ce58012e10da04004e0a1270005e08076df000444803608002e3471f78800208371d700008c80221f6140003c08136f1000108808c4070f000060809535001504800c080067f87db2c811805868c002004b20c016c08000bf1b470480363a6278000208006ad018aac80220800bc3046c50800e031c34033008001cd5f9f8c81da48df600286080068302fc3480d40829299000e7480280fe9ac00120802a4f005fb880180800043109bd8803c0801e13147330801e0601d400d8081ca470001ec809808005d123a6a4801c,
  0x80025115846080780800295d4f190803808001c100a0008040080b393000a80800e1f0c64001808024af02d5fc80300800d1312ae948036080b2a9005a58808a080359900730c808a08008ad0251c08396314ecc0022080244d0019b0800208001fd5e058c801c0810693000234800c08046df01152c80ae0808ce9000f608056088393300004c858808009ef00a5dc8016080009d046d58800202e87c000406a434004a90d868001c08000e501f0e0809608002ef7fa81480ae306cd8004a080bfa100076480360800577002f78803a0800eb90cfc248002035920001608cc1e70000248006096ac8002a08005fb9fe6048032080f485004070801088575000180632a000a2081f13b00075c801a0801f7b042478823aa42d24001c080074f002e74800e0803ea1004c6080a017e920004e0815e1b002e2c805a3c13b0002c0a5d1800d0db9dc8027e098722b00001480480801da5002e0c80340fcbc4004e,
  0x80247d012178803a0800c07005c048012023fa0019208015bb277494806e068960031e0bd07403eacc8c3000781bfe20006c0263180040082c20f0002888008212638000c264a6000461d967c001a08002efbf40a080ee0f4d7c000e0800ed1027478802a020504000408015d7115d048036080011504b720800892bf3000040800065080017506a84900140a6460004c599ef8007208003f52f4834803c080061f014f4c806e4fedf0003a092d6c004817e9440006053700001e0802ac506a20c802a176f7000060825c3900035480540804ec10085448006055fb0006008005e70076b082cab9441401fe08000b501986082461e34bc01bc03d40400860809fc10005b08034081c71b000618805408023630006c080268a665c00280229bc001408001b1173b4c80063fe39000182cc0c000660810585000e84800a,
  0x8004e100e434801e447848004008153c5000318800e080089b001e5c804808001257954dc805e0801ad70098708038042a4001540800035d4d5288258080035905d048814401f560008a03236401c40826b63000d94814e08094b50004988066080223912c38480b60af0d0004808004a3098920804008000491435e0806e08024d700515c80523ec2e00054080065302a8b88008080152b0572a8805a0800a6f2623dc802a08038e3000a6080040800f67011ec8801e6cd62c0020080024111551c80d208004c711cdf8823e08005a702fa248032049918008a0642dc003a08000df0289b081b2139c6c027408003ad20c81480b00864bfb0000448004217c14009e080033b037820800a08019990062ac802c2d69ec004e058bc800acbe8240002c02d4180046c22bb4001a080413f007a68800408000a70c4b60801ada754400220800f2941c3e88002080bd6100017c8022d0eba00014,
  0x838ad00014456538003c3cf170009c08008e1003f58802a9d63cc002a080d5490043f080780801e170462208150b59480021c02ad580004080091d061ec0800c0800be1040b18804208004cd12896480300aa34c03d45c1724002208004e10c868881f412c9500028a01fa0006c080f5510009d8800208062210003dc802e06a878004a315dfc005808000e902952c8050029b1c007663a2a8000c080003d26f70080662bfb6c00080810007004ccc80700808a490077948014056104000a2bc2d800121d3c4c001434d03c005e08005f30030008050083f16d0002e080401345e00020065fe0000a080032b58df04805a33af6800720585cc001a0800bc30206c08064080281f0043f880a802ad0800180807f3d003d088006081e5b30002dc80320800e3b00d46880540805083003e20804608001eb00a7ac80600800a4900c3548020,
  0x1a943c00086e16c4024a08002412b3f50810a080bfe1006e54809c080043f0079f4808208001f3b18a00800c08059450182e8839e0366340042080444b0010d880060802d610086248018b32d540040087b09b000024820a080327508095880b4080052fc7209080300a335000560801615012e2c80420ae6a000180806c3100029080060858f4001e7d3bd8008a080136701df0c80342af8640036180c000044080016701040880300807255002dc880cc080275f0b0d8080220802eeb0032ac8036081a94d00015080740d1b1800220809f2f000e7c801e30c01800660803e2901301484e60227d0015639acec004860419400c608035b7009ee8800e080068500511c8018bbbf4c002e08001390337e080a80655b0003201a17c007609c54001d61305ec000a080062318c9008018090c8fb000030801408010910201b880cc733e700036080074b011cfc800a,
  0x82605d000094801e080877f00dc6080720900ba100002c80300827bc0016080047f0310508092267554021608188090000e0807008007130429c0802618b00c0012080002b08002ab38f3b100d6080050b080d8481760e91e8002208237370008c480068f38c8000e0876f8700012480160874e5d00006080080855fb50000708028037a40000608025e101281c80de08002bd009678807a08090170001e4801e0800de7022f58800a0961c1700002480380813531001564836a0801f510acfb080da11d7940076cc7e90004808001df029f40801e08300400185ab604019e0801163002b6880724a2b8400380817a370000f48004196d1c0056764bd00006080cca300115c818a080024b1240b080140a7b6c9000008800c08005f301211080d0047f10019a1413ac002a08055a90002a8800a080170f00bff4805408072c700024c805a08016330016688032080c6a10016dc80060858f870000c88036080135d00155c8064,
  0x800065080008b09af150014080085909934c802208044d70009008048080210d0d59308026091a9b500001c800608054490203d8801c035ee0001203eb5c009e080009508000c706bd8100280abf3000020bda9c008e080dd7d0001b0800c080092b02812880ce376d740130081507f00018c810e0316e000180802cb30013508096080083f01f584805008172990006dc803608051a10003f880dc4b9fc00060080077301aa00850602f97400120800d8d7479b080060800c5b0021c4802e080f0cb0008b880180801615000df880240291f0000e0801999005914800c114b4400c61cf27000060800d01019864800608006fb003908801c0800af1011ca080aa5e18e4000a86cb68006e0800da300ec24804c085c47d00009c8074080775d00bf5480125f975800220803e81005d24812e5a69b8000a05790c01c818818402124184300036814f1c00a6080b8390001688084a50750001a,
  0x80496d014dd8808c080019974cd7081d808bec0004a080fb1b000184802410000436b443c801e0800b99003b388054080050b01d98080104c26600036080062b002fdc801e0800e3b1180988018076698004a08004fd2abe04800ad202a0003804ba90006008006537236b080c6080018d0143a4811e080564d03190882d20671ec00e408d7fdb000074800601baf00196080a39f0031ec80681db6640096080285d000fb8804c1b16b00054121ea8003207485400040c738c001a0f83d8002208028c100090c801a080085f316c7080280801d6918282080600800665d796a0803006d68000b60803aa50006f48058081589f00033c802a08020ff013bf0802c0820bf1000148801008018e5002aa8801e111b4c002a04d628002025a308003c0fc970007608006531358dc8062080003d08000890affa100a826339002027da9fc019a080e3390001d8824c027880018a,
  0xe68380006080ebc00081fbe5c0016080013d00df2080a84ca9d00074937e88001005a9d80078080009d04378880264ebd8c0042048b080018c1767800100804f09002b68801a19a294000a0cb7f00158397b4000be065e7401681573ec03b08a39ec010608004a9166638800c080321d018ff0807a0801387003374811e08013af006cc08008b8151000220eabac000c5de1b4002408096fb00029480303d90bc00200801ecb00a7e48018434ef40010279534002a0544c80032d6204c00d208f8045000040802a0808ba3000a54805808010250c5cac803e2000c0009408743b100004880bc08043330065e082b608008f900600c848c0802501000d8c801a0348b8004e0830b870000f48048084403f000074801208244150000b8800a0800ce503d68c802a045990001a1dd8b4000a08027d10f85988030,
  0x8000651b1e2c80ba080043f93e51880460e57040002aa9d68000c0b8820001c08023530080b88024131220000201d6140280047694003ca651440032080002f1eba4080ac4fe61800785214d80014687830013202fb24029a08002411827c880a0080012501c78881b208236a700022c80be080005308002a50ab04900b6081177f000154800a0801b2f001158801208114010002dc8024195e64000e02a6500018080017f0adda0804608f4d45000054803c0802fdd0077ac803208003370a1528804614de0400028762f800e208026d50400ec800208003c703cb608046200000b5872d480267e876800b80f12d80012080148d000c9c80620725b0007c08009ef3bede880a408c22a300007087e42de058000e080266900064480fc07c76c0054080267b006b3c800608cf43f000020803004c0c00028080f787001b90802a25cc1400420804505001ab88018,
  0x801ac90907ec8008029dec00e42d7ad40034080018d00af8c82e426776c01a808003e50249fc810e080001308000533187e100c808000fb0175f0812aa1628c00200800a31002494807638de10005a08067e501c0bc804808007b5002b74805608083a7010720809008000d3015880806a0802d4d0371f480620802c57066578805e0ae56400424d2ab80024a285e0001ab31014000c041f5c022e08011830105b88084099bc95000010800a0804b13017eec80663146d00038080059f0461e081060836e9900024c803803add4000408030d7068a84816e080e7df001b0081fe7d9dcc020a5237d00078729c00000e1323140004080bf9300636c806808058f1000764801c06bea40008333fdc00100e63940050080d9eb006e2c809a083e60f00021080563a0aec003008d6ec005804d634017008009ef004b5c823e0800a31015738802008049690117f8801e,
  0x8090fd0011a0804442092800a08d178800c60807b35008694800215e5780034d84da000741ab65800362906d4015608001390128208010149880003c1b9c48003ca2a710008ab33694000608037f7000990800e15c8fc00e2080388f0102f0802610869402b806ae940016c3ab18003c63c6300012083aeb900024c801e978f30003602e9d40002802ae000240800971c8e58880a20c514c0016080125f00e838806254db9400be2f3688026408727730000608018080018d63d2f0800e791d5c007045dcd401860804243009b5880680802b4f000f68800a08021dd008f048020080023b007b3481080802f0900dd4480b20881e5d0000308026148f0c00ac0801147143fdc807408003f104c7cc81240800089080025917de6500c20800853002b58802426dc70004e2132a4002808005d50267cc800e4c57d8000a,
  0x80657d01e1e08014317068000c080940100c860809601a8cc00300e1ba40040080078d004854803005004c00320482300102db3cec009a080f20f00094880f00800e7d08d25881b805ac280172027a2c03d208004630357c0806c08002390800283009d090008083db29000088800a08002a547be248020080323502aa6c8022656040003c080022d4e66188018080b647006228807478e5300010080006b505410806e080028119fdd4802a0801aa70121a08046087b340002056890003c47ff0800880800d3f168d9880029a74ac00760802635005988803e080606500322480280800527013bfc8096080260b000ae080f82a48b002f2080c8f90005348008080546d0006dc8016080e84f0036f080240800061072a3880260a324400100801aad00c654817c0801c5500086c845c165cc4003002f0540010093f21100000c8068080128f000df48016080d7a1001770800c242a78003c,
  0x8009c75ff964836620cdc003fc098f08b00001880500801ca3004618802a205cfc002e02e338006c08005db1a652080240800e4b032fb880260200cc00165cf2e0001a8fd16c00960800049044480801e0805f6500a154803a088ee49000030800e43a81c00100838d400381e44b4000608415f30000c8804808005f300b308804c08025bd0230d0801808000c7080023902d9c10092462734001601d1f0004a07f22c006c06733c001208069e5003f20800a08021410256d480b66752600240296e60000c0812b6900011886580af2d8001408007e10476908018080e4af0007408046030ec4010e01c0f8003e08007b50032b4804608057d102eef0802a080316d00822c800208000fba8845880100803fcd030d68804408011051327f0802a0848a2500008c80a06e4dbc002a08a991f0000188060081855f000ee8803e080307d00ef24801208003ad031dc8802a08000b5080010701ff55000a,
  0x8002771310dc80d4081bc5500133c803a7f017000e670925c00ac230e8c0012085f29f000168800e080283d000a0c80640813bd100015c803208003df01cc40805e080483103a73480542a477c0074080062f0f914c804c0824c530000cc80180aa2a4004207a118001a31d3b4005842df44001803674400480d968c000e0404d8001e029f74003c080020b1be2f485500773ac00a484a49c000cd7d904000a15b8e0009c08027730921a8804a08444430000d4819e0803cb501568880cc0fe2000046080247900744c804826577c00061a2638000c9b8a40002006cb80003a0305dc0050081196f0021bc80060801ce1009860807c0917491000018807408344c30000808028080259700e370801e0800125059acc803608003a99d8a688006080098f032a0c800e0800ceb0015a080c63c7f6c00224f0890005018a99000b2,
  0x870a510001ac8034080061103663c8014080221b0095248070090418300002480381f1204002420ece400580a3e84012008009fd034ddc80080800151032b8480240bc71f9000004800a08012470a77c080cc081ce010002b8805c08a05b300005080aed9133c00300a24c4076008008230032dc804a0800c95021560808808002dd0800529006f91001408023ad0024b8801c080007f01e8d0803205f29c000a08013811b7338802a080597b003f8480120804c8d005400800c0802bf3000528804a08001e70340dc80120801f7b04d3b080700801f0d1823d08014080080f00276880221766ac0018080059f0106d480020800a9f2b7630807215fcdc00480803ec901192c8018c7f5d4006a08004ff01bbe880200808ad1004be8808e0abc3ab00000c801808101230001bc802a08000e92215c880720800dc70015fc80ea0807957000420801e080083310758c813a14fcb001987293400558080401b0069b0800c087081d000118800408069e30010508042,
  0x800c313ff8e4800a080a6df0004e080200809f2f006220803402f68800140800cf1045850804e0800679003bec8052080019108001f70a0fb1004e6f129c00cc0800ed11bbd0c8012081bdf100118880260804ab10011bc800c039b5400a808005cb0b89348046080052f00403880ea0abf0fd00000c80427a77e000321dfccc00a8163594046665bf20015208058d5014f5c817408002ab00d40c801008000e503af5cc05ad715400054c3ed48006c2271c0001aca255c0028076824000208000c5021278808e159f0c000c0800049094ddc80680802a6b006bec800a123c60001a29bbdc003c0c400c001e080dea700162880a865cdf800a813a2180322080e15900051c82a809c2cc00e2080024b15534081566f62c4000e081886b00032880220817fd10005f4801801f3bc002604d82800be0802fed0103ec803e215440006a06fa740014,
  0x80f121001ff8802468dc900092b25af4023a08026690080c8804606f4d400600800c110fc594800e080127328e170805401b6280022d3a3940030a4c004000803184c0036024ff8009c080132700b890804608002c5080044900a375005001e63400dc278acc000e0863bab000170801608032f300f234809208148fd002a8080521df81401c20801349001c6880da0807a65011c74836a042ed0006008396970002d0800208031ed001654801c28d034004e1d359801ce0800b7b15dd1c800808000e5d01edc805a0805c09001d08805408009a30019308024294338004c0e4e70006c72be080026337fac007c080971500c084818c0807225000ec4803608005cb131c108008096e0df00002080340800101012fa880324a5964005aa59820005e080edd900087c800c06318c0536080004f08000c709cca100d2031f6c009a0801b7f01b1c880480800515002f588062,
  0x8015f71c2b88801e080c491000aa4807a0801b9d0a82388030c036980076080083306516c801e11517000c8080f200766d68dec0050082121500039480c60ff658000a661b6c006626a1c8001e080332f033714801208078610071588014553900001673e24c000602b368001e08396a900030c800c05214c003208010e7173390802a080031d08e39c80ba0804f3f01709881922fdb4400340802f7500081c80305ef4640032a2669800160801867047c1c80421173a8001e030e1c002c164ecc0022078f90001a08016d30044a48042024fb8007008008db001ed88006080472f023ea4805401e32400f6080299b0011b880180a3608001208027b3000834802c08128e30002a480a6080326b004ec085841bf35800240801e131b23908082080ff2f000d44802abe039800540340b0005008019ab0497b080060800aa9002f448016,
  0x2c664004ac2f960001e08032cb02636c804001eb34000c0802ce9008fac80020801e8f0a9ca88058080285d099138802608000b504b76480100ac32c01140800089080050301d7cd037a080025f0a28508250081770d0008d080260852c6900006480d6230aa8004a5d84c400060806439000328809638431c00720d48d8005e10e6fc000608000ad633180801801b690001263b49c004e080201d096090805006e6f000246ba2c80046081870700045c8060086b95d00003c8002332c180070081f7cb000138840a194ef403a6081dad70000d8802008012d1403d08803c08a949500002080600800e75452ea080340800551008e68801e08033f100ad64807877751c00240801f9d063444805c08001eb011b848016080038f082920801209bc94002c080274d004ebc80720810a0300038080360c78081000004801e08013d9005eb8803c08026050329e0803405b57800421395840066,
  0x19e210001a0801979002f1480c4631efc0128d7ab2c003c080a9430049ac80d2080033d8d6418805eb358b4000608006c51f20c080480800bdd00501080f2083f62f0000d481202bc48c00460800599122d00801408002e303bc7880a01bfdf8001208111e5003624802a88e12000380e56300028ac3620003c0800259083ad8806e1e5894043853b0940064280be401b208018a7018bb0806a08004c70fb5ec8002080406100057880d055b588000c0556e000020818c7d0000f4801c3bef5c00360b6808004208cff0b00003c80ae080004f0897a88024045c9000120348cc003c0800d8d00429c803e54b8e8000a0848ce300003c8050080031323e484801c08011830095dc804830611400120800d793a1e3880960817eb5000594801a026e28002408001df111f70804e6fcfc4004605a5b800061eb64c0018531b04000c,
  0x69ed0004e2d9114005a38e14000144ad1e8001e081affb0002e4800a080041903b358811c4480f0003c0734f80010327918003c08005b328f500802008003b341aec0805a480c94003c0800295080091d007035002a08023a700554080c408006b9007f0881400800b03001b5885ca5ba53c00488f2ef4000608dfefb00002880340839a6f000060802408024af01edc8802a0800a814fc374800e1bd88800900800fef0ae238802a0802719002044805e2d3468000e0e768c00640803229006084802c08168f1000c5c8168080899b0004f4801608007db6d6980804208004ff309594800c0805dc1001e0c801e0349f8000c024750003609e1b40002bb7ce0000c1b73e803901ac7e801fca7f7f0001202547c005a2806680012080002b154aac80320809c49002570801002cfd0007808000c5071580806c0800655005778801e18420c001e,
  0x9a9c4010c0e4ad4008c023f1400160801b370156788014629f5000160410c4004a03b2d0005e082194001408008f50aaecc8052532a58001208000a7080028d08adbd001a0fcb9001ce14030c0298ddbd1c0018c873cc00488fe74c00183c1bfc0014ac3a5c00a8080c2d5008bdc801e259f6000d0080010d4bca8081f2031dc402ee08000472df840800608030670009b4803275c19000120afdcc000a0804d0f0010c8801a0803b11000dc48034746d3c00022400e800a808020110a6a18800c08000c7080013303a0d1004c08001df0993a8801408098090009d0807e083ee400726c91f0001e08533bf00011c806a08001c1105c6082fc050c78009c0915051000010803c0803bad065998803023e8c8001608007bb9093b4810a14f4880184157bf000cc2c9cb800440804937019e108016557604005a,
  0x80a5dd0080c4801809834d900000c800c0801387023f3480680d724c00f6082f065000188806c7c3a000010083ee0009c0800f4f005dd880121dfa3c007a0801c330169d080280806b41006fc08024080024b9566b88032080b0e900c8b48048080013305414c801008003f10b3d9c800c08004255e9ee480360d3ce000307c7700002a5a7a4c0014023dbc033c0800cb31dcb0c83cc08032b301da1c802e08001fd06aab880c00d5f180026080170f003f5c8012c952d80004080037700ada080300800083142bc080020800239006b74800a080051b224028805a1d39dc01ca0800259008f208028100008907aa30801208017f30039b480320262d80082bb458c003c0a751bf00000c804208011ef014da8815008002413a76b8814c08007cd1f95b080300847d37000410808e080095f02b95c80080809247000604805e0800e710fba4880540800607019b608188080074b001f908166080169703231c802408001f308001fd016dc50044,
  0x123274018c04940c0004080018509df14800804441c0058080009d94458c80483e1f8400540b6964002408097eb0050648050080025701e4c480ca0801c990031c880a208c821900006c802c089be3f000044801e080005908001015fb0114018080029500a580800a08007d3625e248032081028f004408805203441c000e08000710c669881ba080017b173f7c80c80800e1700a94c807832585c03dc08006f700213c838059b96400100809b59000ec4801e08078dd0003c08066082c2c006e08001853f67288006091f84005a19ca9800161c7ab400020806e290034d8801008015110040f8800e07541c00460800083043c2080660801d3500168c80366c9fd8001808021e9000d688024080098590d110802089d550003a4e23dc00140802fa50066ac808808005cb08d3cc80ce0805345000a7881fe0801f9900553c81b008000f108001cf01292d024008005d104c8bc828008039fb00465c803808021af0060348040,
  0xc7ebc018008003a90ea134800a08000df040bd8800e080d4e7000634803a08000a702f5f8802c353150008a080007f080071f031ec5000a08c1db90000188006080082704a2748060081210f00024c803c055bb4001a0803581082c30800a01c9440048022104004808006ad2f2c1480361320f000683d88c0019208002cf08dd7c800a0800125080016f0102a9008a461a6c00a80800241080026506b1fd004e080199701ea08828e080580d0012b4836808491d50001e4806008045af00175c800c44b6ac00100800cb3003c6c805c0bd22c0040080058f00849c813a0716a800b8080095907b378811608004490107d4800a05647800120802983054d14804a0844acb000070804808004a9063700805808009ad017eb080bc0803db50008488030206518007205dbe4001208003350e579080162f8eb40024092904700000c8002140668006604357c01f6080949f009b408090080016f080025f0aa16102580804f81029550822a,
  0x80b9b700122c80580800eb7007524803808002a500f94480dc45fcb400a212bc4000320818cfb0007e4801604b810010408001a302207880060792dc00c002cccc00482b786c0048080011901e4cc80880650f400c0636bdc03d4080b79500031c811e0844f270004f8800c4ca13000260801ad512a094801e0800335047308802e080044305e914814020a0140012079238001217ec4c009a08005093ba9f080240800139067368803008cb1ef000018805c0802e25009dd080dc08006530c64f8802a08011a700f90c80b411316c0188080404501904c803a0ab67800ec14372000cc08001150b30a880ac0800067080009504e6f101aada1e34007808063c5003e1c80144ca4dc004e03e7c8002e08000b551b0648092889208001c4331d0002008008bd17cf5080040800907007818808c088c00b000070806008110bd00221084740837b9b0005c880640803b39027ba0804a,
  0x80018501b524801608000252553008062027dc4001e08018eb273200804808012d100d9d080a270363c004e080430f01f630806c0800edb0071a881a83b386801e808002d70a895880fc08893e300002083f029be40000a12bed40002b0732800940801d1b002580806c080015116b79880205c6c78001c0f2eb00006081174f0028ec804e08283370009a880483f3198004e445cd40050059f6c00640801fb50011f4809208105bb0001d08046080026903b33480140915d40042080058f0180e8801008009fd017958805408000bf08000f1060b71001e0801f8500870c8162085c3bd00003081ee135c64000608014cb003418807823c5e800c40800119018e10803c080099b00af388224071e10001605c2140068951b0c006a0800233275b20805408002394ea938820a0801aa7000ec48002080336b0004a08058027330000e5647c40006082118001e08003fd003a848018,
  0x8001cf9296b880c0098f9f1000018807a0269fc0028080476f01992c802617292802e608022210087cc8236080107b035c5082e80800a751e386080cc02bfa800240807efb001300813e20e40c001e0a486f900000880840800cb5006ec080060813ceb00053c803a0c0840000c08047cb00f708800c12b2b0002a080177b00174c801e080033b025e00803c0db4380006782bd4000c0a4f2f300000c801e40c1e80048080636d000888802602870c00b20801f1b0a4538810210f8cc01be13fdc80022080fdb70002dc83c608131b30013f88054080ebdf00021080960800eb926b4dc802a080050b02b4d0808c0864135000028807c0c41a0000608002ef02871c80500a2e9b300001480040800b7b00f444807806c114002c0801391004c4c80701ee6640054385dac009c080061700434480200f1dd4003002d424000a0282300008081f9f90000e0801e0802383004fe4803c,
  0x438600018084c02100039080200808cad0001f08004034b180014080058f06730081080720d0000c08012470017c880b806a5a802f077b11803be55287c010a08322ed000338803a200ff400500824de100016c80d208083570001c0802a100004f2059c4802808274d5000dec802c2fe7740034072f9c008405754c0008082b20b00035c800a08106390000f0809001c6500078c94260003208001c13805ac80100815a1f00189c8014087c1c0030080a07500064c8022080a2310006f0804e0800a75126eac801e08006790037c88338080cd57000218817808005c9017c2880a409ce3590000108178171ba000b40d45f8014c0800dc70034a0803007e680008e0800a3d0055d480060e500800d448cfb0001c07486800140801c99018b90800408002f917038880080835d8f0002a88018080040909da68802202031c0014c7b9d400460802359006150800c,
  0x8000ad0fe9a080420817a1d0000e4800c3764dc0012164820000c1300380030080021d07015882ae082bc7500020c8316068ca0003c6ab85800060800ae50445d4804402627c002a08038e105b7c0803a02bbfc000c75cbdc00a2080969d000330811ad698fc0014080ec7b0006ec802403a46c00120824139000248801e02d55c0016053ac0003e02e02400dc0802ddf000ef4801a0800fbb00504880180a7218000a08589970001d485ac6b748c0120239c64017a3e18b80008080ee63001d68800a080169f00231c801444647c0018080005914e21480660802c3901f3408022094dac000287eb780090302a38001e0201640018108cbc004209000800301857e8000c02eeb0008808000e9089ee0803e0815a0f000d2480160801fe10f4cf8800e080344500077c800c080091d00490c801cc2da5c0096,
  0x1d728800b01210b802b66303cc03e027914c000a080006712adb88036080010f011c04805a01c3c80008080098900a7d8801601a93400743402740124080038f01731c80482fdf0c00d20800f6709bf588056081f2d700035c80847c91fc00580801c2d00f7bc8012bd0ff000020804ffd03118c8030760bac00362e83a0005a08000712b68ec801e085e8eb000110802841f8e0001208011d11d130c802608012bf012b3080cc08021fb01248884bc0801387001d2080d80405b00076080433901cb848002080049d1e5780801c080051541c83880d2080064d00386480aeba51d8010a08011c50380ec8064080158f000bac80145f3024005a046c10002e0800a810e70fc8042080025708002810098d1002040523000127f2e8400460800017d1394080bc0804ed1023558802a0800d6900ae4c80820804541006270800e06cc44000a5fcc400006101544002a,
  0x84a53100004c819e080aa83008c6882d004cd08011a03403c001c8fda74000601be700038106900000a0800af33268bc801e08032b7017af0801a083841f000154804608001371d1ff0804a080038f005e848094080042d00414c800644ef68006008015250035b88014080a00100074080060803707020e7c80820800dbd00e0108174b00d48004208c83e900002480c8344cb400ac08110810003fc805c0800be10016f480be6b3d78007808028070101e881c4080013d4e763084140caac800060803463000c7c801808093730035448004080047f0048248038080b70d0011b48060080036d00478c800a080204d020e8080240800139dbcf1880b40828745000870804e0b8a34003e0801607254158801e1dbce400a2087c4ad00003881de074f04000803d93400900804645016a5c806046ac8c0022081e6610004f880266c9634000a05a7f8004e27129c000203ad680058,
  0x80268107e66081a008005774d3c2080c008004a907ec20808408054370003c880340801dc50c8e5080420800335080044f011a6d004a08c0a8011408001a5028eb08058040500000c2fccb80012080109105cd9c801e6f18d8002c08003132344f0802abf380c004e3d09c0004608001cf022e24801e3136c8006601b27c004a3a5e7800ca5c763c004e08002a114da6883b008008210049d880b4080353300eb6081ae03c60c00c82e57cc001c080020b00dd7c800c0234fc0236080681700b5d8800a080149f011fc4800c08352c008002b6dc00640801537001f1480740801b2501621c805a37659800607598d8001e114c34001e2ebfd000460800425dc94ac803c36a68c003608004cf165b408044242788000c64e620005808141ad00033080429c0f3c002a08001336dfb7880fe0806a7b0152bc81b46de354006c0782c4008c,
  0x80094d00c87c801e08003a10083d0803c080003508000a304ca290060038688000201e10401ae08001b70e7108801208023ad00609c80240206c40062064aa800100807f150002b8802c08030df004bd0808801c380019a08029c306b87c806a080006711cf5880080f6488004c05f9d0001e0b973c012c01f86c025808002239aeabc823a01a358000ece73dc00060205700022080009d08003d103471d000c0815719001efc800e2310e8001808009855c58b8801608004e10bb76480540800089039da48060028fbc0012080006b080062f05ba71005c0806fd700a748805a080019942970c809c0800b03002d14804e0d51d0004808025190143c0800408001fd036f4881400804ab1003308808208013f90022a4801404a6e400060800397471d00803002eb20004cd4134800ce08145b700346c810e0767f002e2182b4c021611e120003a08011a501c2b4804808007db39cef4801e,
  0x2b3b0801cc081d203000e10804a081dacb0000c4802806f90c0006080092f60c660809804343000fa25f2cc004207030801d65cc89c01fe080094900d6f0809a08001331818b4801408957df00007c801c080040f00936c80f01189ec00020808a4f00356880d25faefc000a02baa000440800abd67f868802808035090217c8801e19800c0054576924003c0d3b9c00563f73c0001c02f298006eaf26dc0294080448f00c9c480de0802b6d0593f8801c081d80f000b70803808007cf0075e080c40800757067db8804e08007090459e480021c6628006408705070000f0801e080154101d1b4800e080f367001418808a080e4d300013c83960f4a3801d4043b10007245058c000c090e54002808017330047dc800608067e501cf98803c086e1190001e08018153b70006c3ad4180002086f7f900004c809c240a040016072ed000d2,
  0x800fa31e27cc80020802029000bd88012a35a6c008a080135d0df840802808ceb000120810e770008c4803c08264f100057c80ea08004a906a08080660806db70005ac800e6120c802dc633da000fa08000c112ea6c8044152414004008012710092c48030481b240068027094003c0801537013b94805a08003d1246ef8808a080285b09dbbc800a08004d51b23a0802406a1b800484220e8000c080c23f0003f0800c0903d950000188078080831b000be88030a53a08000c089b99b000030800639e52c005408005d100750c81680844c3f0004bc80bc080454100061c829208051c10004b0802c08026350114e880e40806467000ad08048080036d0987e080c6a13854000a08378ef000180800608039ef073a0481ee0800fef3b2c88807edd7eb4016c08abac00080800493003ee4803007069c0004aabac4002008122f900108480640800eb100d8b48012d55be0007e97236c003e,
  0x1c064005a1634200100d9cb6001d6063f5c007008005ad007c7480182a6294003208000b308000f112d001005e0d21d40006039798008a08008bd03b544828208069010019e080804cbca000d80ad15001320801d3f008464804296b6080022028644005a080143b32ac9080321ee6cc00420809b170002f8800c08005db1bdf30800a0800c6d10f47c80a20819c3900010880180a17a8003e5bd524001c1d07fc000e080139f00a238806c0801c2b000820801e080356500049c806c080249b00a4d4834e081bf79001250804e020dc4000a262e00006c0807ba90025f8803e08777290001ac80e208009ef00d69880983afc78037808637190001d8813208065ad007bbc803a540450001e08007ed04b4448006937b48003e1269d4007c052c2c001e080b93b00079880380286b800280800d13031998801e08003b30800581009b6500ae13cf200012,
  0x80055709a0d881f2716fcc005a3265c00010040fe000147e5ea8001221eee400280803ff1000dbc800c086801b00011480623181d802bc98feb000421798ec000624eee000ba0499bc000e07e9b0001808026530008e0813208085d300085480f408001af055c2c82be08116a5000ac881ec113c40001a08020470bae0c80180952da700001c804227d708001606b634001e080015b01e2d0803e8fef0c0030c33df4004607ff08002c084dbdf0000b0800604edcc002808002931e4e0c8048080046303105c8056080529d001148801e0805cd701cea4807e08025e10027a08060080003b065720808495895800060800287a9cb5c80f40800d8700108c802410c02c00862dc790000c08001d3a5b0d88114081c6c7000230801e080536300251c801803aae4011e120a9800aa0373ac01ba46c320005008649e50001008096,
  0x8021e9026f7080804d1e90000c080025138f6f8801208033a30015ec800c5cd9c40036083d3f30005b080460800ef90021cc8038080003506acfc800a081447f00078082a279844c0036080c9370002b081f808046df0020e080940802429008b3880080c46b800286f84a8000602e38c007427f8bc00340a82e5f00000c80088e961c001c0520140084080085dd5582c809e084f6430001f0840801c1600004676938001803ed48001e080115f2d3e4c801a08001af5141f88046080e90b001ca4807208005170a5738805c0804ce7005b9080f46e51580272080041970b7dc80220406800126081849f0011ac80a413e3ac002a408848001e0809cbb000734802219d38800a42a5c90000c0804aed000db8801c08008db05d78080961af184009608044d70252a8834a0801369004b348120086016300005c801cb8eda4008a11a8b800140800ac1002a208084,
  0x8020e7024200806c080358d007198804e39723401960800e3b0013e081200800853005160801202fea4002c08017bf021ff4805408150fd00244c8006080560b001190802e02637c005c0cd9dc047ed475a0003ed013cc0018080004f13dc148118a186a400b4067b3c000208000e3080018d0c11d900462bb36c001e0807b1d0004b08078aa9a6000500800209017d4080dc0807a4b008868807a0800acf00e2c4801204e610004e7eff1c0084047d74001c080a06100018c8174085814d00003c80f20800511025e98811e17bf1400ba080150b24b59880180811c030005b8806e083dc550000ac801008003df00b28c80140cdf8cf00000480240b728c021009b284008e08007090567c08224080bc9900117880220f24840206080316d000988808e080004303b9dc800cb7ba5400aa0d8820000a09e934006c080b5ab00027c806208000290b815081420802f0504bffc804e,
  0xb7c1bc00fe0800419136018805e08214ed001404801e0d4730000c0813e8f000498803c08000b3080033504824100ce08004eb05de448034038cf4006c080bef9004fec80fc047dfc019a0e5e6800b208004b116cb3c803e080bac10005d880480807a93004be880185c3098008e1c479c002c08001f7083fb48060080036d01502c807c54585c038414c154001a080013d080032b0183d100700800cf73dd9d08152822314000c114b5c004c36e22c0032080033500d3a8800c0805209012200806c0802be70027b88022d8837c00b006a5dc00a20ba7c000b802e29000c208024dd008474805e03e790002413834800320801e8f06bbe48016080124700421880200801145003718801e080025f00608c805a080295d016fd88102080153d2d148c834008739630001d4808a08003b30334508084369d3800840800a1f001f2081500801693050dc0800290dccc0012083afe7000668800c,
  0x801b83000b5c818a01e3f00006233f7c004e0803a79000a9880300801181002058804e080074500282c800601c260002608066eb01579c800a0808215003e408008038db00018080201b08060080f60800bb96d090c800408026b3001d1c813e08024cb00093080140802f110022b880782895f8003403a170011c0804831001bc8848008000df08006470108390096d6e94400128ebb78000a08001e716edd4801804ea8c000229d64000580554d00008022880000a0552e400300aa52c0002083e3a7000578801c0888835000150814008006830627b0821408043eb00043880120801c3d046c2c801e080020b080025900e8c9001a261974009c08001b1021d5480b20801159004f68803e0801e2f00251c80360e1970004e080e79100030480e2080424303663080ce1c26c40058be15ec001208000830585c081263a602c01fa0819bb500140080543e279800046c72900006,
  0x809f8f00d5c880400800347005388801408000a7064b7080040201780024022200003608050a103bfdc801208001a301a6d0808a08059e900323480aa08000b501aa98830408002690fe1008008080c27b000ad080a0128f1000360805e1b01950c8062223580007c08081b3003d08815c0800bc30aeb7082d6080d0bd00294c80380223fc0024b104040064080079f05ae4c80320f8d400052080bb6100630c8080082bac900008c802208002950134b8800e080112d04447c80060802e5b006070803c080aabf005be88028080016708002dd060829007e0800043091b5480540f627c0072191820015e0805b2b00050c80f00808b130006648022032100002a08005930457bc80a4080095f00228480ca0804ed1004dd080aa0800119013ed4801e08002ab0337c0802a0452ec006c080202d005a148120083e6e10000ec80e808007b501c9bc80ae858318004ebfe344006008015c5000b948032d09e2800180a6b28002a,
  0x7e3e40009804711003a6086c6d1000144803c1f91640048030c3c00d2080332b0271c882642a1e9000080fbcc00030462aa000060805cbd013804805e08030d7027d38801a14a6c40136080042710f2788132082199700030c8072167df0001408073e5011a388042080563f000974801e0917f8000c1ddf50001c0809bcf002238802c08019fd04c8a0802408003a103f1d88066080085f0cebdc80647811f40026244b68001e08007e100349480160801837002eb081c4080071308e798852e080010f08001150652fd00161cc200005a080e789001d64809e080055d02dcd080300800071359510804008055510003f08012081b97f001cd4803e0818afd0002b081b6157f34000a080022d15a3b080125ad29c000e080042d025b50807608004c1073adc8014080024b0149248004080028d36a22480cc08012970032ac80248198340024080bd8b0003fc800c080152b062acc80140800d1306e3cc802a,
  0x182f30004608072d7019224803e08098870004a8801e2746f400300811f5900211480240801ead08a454800c276f8c0052080476f0061388042080522700348c810e33f468007408008f5010ca081e6033f040030161cbc000408183b3000a74802a081b74b001e18801808005c90174d88056033d3404e601ff3000ca0800a9905aec480140804bdd009614803a08011150010808006086fd4900017480a809203af0000248014080d09f0008b48064aaee9c000208313150000708010084068d0000f0804808006dfc18a80804803aa100024080198117b308803c040290002658a8840022080150500b0a0802608059990003ac801617308800064ffa1c00360958b00066080013302a0b48116080285d002948801608002330a73ac809e081ed210008508082035fdc00140a5044002e0868ac50000a88054042c600012063d44002c0800d03004954804c0800bcf31a0c48066,
  0x801fbb001a10804e080002b08000ad35b2cd001e080732b00133880080802b7b08f938801008166370000d880360c533400ae23220000480511500006394d4c006608009890022c8802a0800d3f028aac8014080195b01c5f48022067b18000c08000710800517081241011c08000e30128d8802e084684000c02a5c4002059530c00460803b81002a488060021e58003e2f5b2c00486e777c006408016bd002eec801808063f50002ac814c204ff401800815dd900011c80580d962c000c0893383000054803c080132d005a54805408011050014c4801a0800e870be310804e0806e9f000df480e8080141b1da054821008016f900449483aa262ff00036080099b00201480040ab3feb00000c800e08061b501c0a0801c08000c708001f30136c900809a3ac8000a0801337018384802a08000a308000f1022741000214e4140106847e9000680806ef900502080d8080040702f870801008002b30179d081f20802113012f54800e,
  0x5a78c0000c070fc800720806989000c9c80720800f4d023ee080060803d9d02cea480360816a89000be8824e080074533e594800c06e7dc000608000592815b880160841db500009c80302c9a0c0018357954003608000ef080013713f201003e03460c00160800a6f001a288014094c1000a00aa79004c43979a801cc0815df70005d08024080026900b59880240889ec90000c0802c85dd680006023e64001eb9aca0009a0405fc0018080107937d244801e048c00003008000e9080013301a5e10062084227100049480460800fa100a2f080180800b9bb0952082ae0802beb034c0c807e0800089414298807e0806c1900c8b481c29a91d80264081065500058080160ff864007e08000d308001eb03a9f9006c0802f2704f080802408012c110b858801e88329c00248d11ac003c22d5bc001408006fd00463c824c2fbfcc001e08012711b30408046104dcc00383a6ef4003a,
  0x5d3d4004c081676300015c802c080e61d0060bc80069b05900004aea6f80056ab4484001896f0d4001e0803eff001f1080c01818d0004e080043f005f9c810c0816ae30000b4803617f730002c0861d03000088808201baec00060807ead000e58804a0800ffb003bbc80903676f4014809e46c014c079ccc024a092297700001880020978f19000014801c08000c50311ac802a0405d8019a093a1c007821235c0018085f7f7000164804c0800b230d3fa480e44a75dc01dc0800d3d036d248100080139f006c8480f8080d5c100097c806009c2e4001c08022630620c4800c0800599587a0c8030080001d0c3534802608001156bf710800a087f3c000e5371c0006c1935b8002a0499c4004c0800b6f04f9d4822408005ab29b354825808000a708005b301ceed018a2b46d000ba3d88c4000202ca88012607184c005a7434b8001c,
  0x80024b055fec80927f3058004008017770598c880740800cf702789080160cfe7c000e08008cb0040a88040021168007808067ab0024d881dc080002f08004c70877c103e808001eb019a1081ac021178006008016cf004f588064080543b01821080a2080002fa6b8dc80360804a230092a08038ca3c30001c0800455015678803e053084005e0999000044084b0d100029880e4084e26500005080963a71a4000408082d500033c80320a45bed00000880100fccd8000c08a4bc7000060801e08012794514dc801408004490cb03c800a080008308002bd01b5b900980804e4f02966880100800bc30e6b6880b4080003d04245082be0825e400628a9fd005d004b8300010080039700add0803808013ff00154080040800dc91bbec8804a095556900001c800408000f1080025f020a85005c0236fc002e0801933020d78802a29f19c00244be61c002408029d7042684805a01c350004e2ec65c000808003590799b4800c,
  0x80af570002c0802e020a3c00144435fc0028080110b002424800e588410008e080704f000e6481aa0802f83004ce08018087727300015085ee1aeddc002408091c900b81480140888d3f00007c8006080ac61007a98809c08001c120cba0800c08005e708a32880240800aa96d69408028080166d0177308038080aa81001e80800608062e9001b1c80c60c4b8800a208014d5060cd4801c15861c0024080b4e500303c8062082c11100062080280800fad0180f080023cd24c00220a22e8003c08000650752d08024080015b1df3b881763f3854004c0800373080049d0085bd01640531c401f621c21000382100a0008408020fb0186c880e408005c9080074b002e1103760800c0b03b244818208248270000a0801c0800e71014298800c0849ccf0000f0800c0802bfd006318802004d3d8001829f9380004080010d71f1c08032081c1350000d4804e01c0c00036100c4c00942759640006080568d003ae08072,
  0xa389000e6080006535e09480540802be700eb6c805803021c005608ee65d000020800c08029ed01b698802808003cb07357880441372d0001008000e50604b0801297974c005010e77c004c080070900269486b408004c72b51d480300803023001ee4805c08000e905d9a4801e0f78080030080e88000c081fc27000100804c080442300c378801255d6340020135ed400345bf2b4001e449520004808003d10061b080140807735012b68808807b7c800de233db40026076cf00046083fa2b0001a480ae0804f6d004698801a01fa5400a208000c508000ef01ae7103720806ae1000a04804c0a46dc014008016c300481c84000801a4d038bd4802cb76bfc000401d4240066611a18000608000590e1384803c027d4400262098b80082a5eafc00140d840c0018100006b071dac802a4bb078002e08032cf000bf4800e08f45000a8,
  0x81833d00048c80060c5b80004208020ef0cb2ec800618e25000300804f4900fbd0812eda2fdc0022080208900eeb080c8080d37b001960808a2ab5240288080038f0168dc8450085cd2500021480041173b4002a02ae4000020800d0f00122c805803a944001826afb400060802c69036150800c091c3bd000018808c08005d50067a08088086351700003080ba08078dd012c84800e080d1d5001480801008f3f41000060804462bd480064080319f0009908066080188f004d4c8024080080f06651c802a28a3b8001e0bb35c005c3f18ac00786e1f4c00220800dff029880800c0811fe3002e688002080028105d1048034081c9c700014480a8080835d00032480123f44b8009085fa880012083e2eb000054834e08205570002e882a817a6580048040628000c08000df09a070801e069bbc0028080122900a1c4806e08098a70042e88052080353b008d3c805a080067f00d7108240,
  0x8156bf0002f88052080023b1691ac828a080015100cce0814208012cd000e64829a08005770048a8806c5549d00050021a1000100806e33001bf080140801aab1d02488022bf961c004808002e710f644803008018770086ac808c0f005c005e224be00074080069d5d03e880c408008ef00729081ac08015f71c40c8800c08001251b46c080420802ce1014ce4800459ba1c0024080004308002d705ad5d0020081ae8d0000c480d00800af31d4714808c0b9924010898be140312c0a6c0008a08004cf74c81c81bc02e20400840800aa9073bec804071664c00060b1d20001e3368c400426e38e0002a,
]

theorem S0 : RSFrame.seg 52999749000000 52999749997424 0x410400000110500114001155100000455410454410554504001051150055050414514000504444010044510410401414010110015540001011410540544410410100141055414511410044500410154550541450015405140411400411444410514511114010154115415415550114554514515154000510414410145154450505004155455514055441504550551454514055151454551544454410110500454155550554454515415114501511450055455154541450011504555545555400451545554414401150150555454555515040455410551551454454511155515551555415451555551455455415554551455451555555155555515555551555555455455555555555555555455454555555451555555555554555451555555555555555555555555555555555555555555551555555555555555555555555551551555555555555555555551555555555555455555555555515555555555555515555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999748991808 0x0 D0 7580 = true := by decide +kernel

theorem F : RSFrame.finOK 52999749000000 52999750000000 52999749997424 0x410400000110500114001155100000455410454410554504001051150055050414514000504444010044510410401414010110015540001011410540544410410100141055414511410044500410154550541450015405140411400411444410514511114010154115415415550114554514515154000510414410145154450505004155455514055441504550551454514055151454551544454410110500454155550554454515415114501511450055455154541450011504555545555400451545554414401150150555454555515040455410551551454454511155515551555415451555551455455415554551455451555555155555515555551555555455455555555555555555455454555555451555555555554555451555555555555555555555555555555555555555555551555555555555555555555555551551555555555555555555551555555555555455555555555515555555555555515555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999749 * 1000000 ≤ n → n < 52999750 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999749000000 52999748991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999749 <= b) (hhi : b < 52999750) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999749 52999750 RSData.cov b hb hlo hhi
