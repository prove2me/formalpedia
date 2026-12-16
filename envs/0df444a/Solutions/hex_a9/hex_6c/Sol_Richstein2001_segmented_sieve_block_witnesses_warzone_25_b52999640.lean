-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999640
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:43.978808+00:00
-- url     : https://prove2.me/submissions/e9cc21e4-d3f4-429c-8efd-49b20c8c7832

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999640. Every even n in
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
  0x801cb5004464806c0e613c001e535fc8000849fb8800ea089be1900002c80760800dbd2c674880120800f590015cc819208052ff005700802a08030df03e664800e071230006603b344001c3744cc0162845fe80396080003b080006710e30d02840804fff00cb5480ba080a8c10019a0800c088fd6b000058804646bdd40038484b6400640801ae3010b3c803eb16ae800ae086f30d00002c801245bba8001c0800eb7035070804e0808f4b000594802008029d5006b44801c081500100045c800e0801e2f0011e0800a0222fc003c08011c331e57c8014097f3c00060812175000220801e77ec34002a146090002808055f30030c0800c280000376afb8c07e08001eb2d9bac8066ac4d600026080aa71002434801e0803ba500843880480801d1b14d18880360fc2cc006a08001c10800371011b990026b562dc001819c99400160801f3909a7a0802c08000e903a7488060080b9b7001cb89628,
  0x3d90800064fdd3c01ee08e151b00004080040801a87135ca88038255568001209c2b400240808963001e04801008017770a23248026080064d007ff0806c032b1800dc4a0e2000361dcf3400560801df906e1b8801608092210008c4806c080055700e7cc80d20805323012660801222eb9400fe0800509283a00810e0800acf001544804e0806dcf00480881803373d806f036251800040800bcb4b5ca0801808004fd005010806e06f90400100803d21007284800661ab9800080800295034ec88034080218512c69080300800191043ef0801e08395b30001bc804204a1300012080bb5b0001d480560870a9b0000408022080820900d6d4801208225d7001158800c080481d0449408026048454001808223e70000948076356208000608225e5000c0c800617ea40000608001bbc46e5480441319d4005e13d3100038080f6df0011008018080295d0099508046aa60dc000c,
  0x822acf000504804401f234001c0800de72919fc8090080fdeb003474803808007619c293c800a0800097647280802a0800133043fbc80620aef5800220800ae70b667c808408329530002dc801203ed48005c04dd400058b03550001208000c115dbb48062080187d00107881bc08004450184f081480497a001800800a1311a7e083da08001bb015d4c815c14786c00e20800be1022590800808005ab0b30e0806406de18003e0426d40058bc0de400061e1ce0002a0800ce502f27480081b0a8400220802a6b006fd88020100009d1909188004080033d0cc87080920806ee300131c8042052fa8008e08004cf0080f4805609af00007801bfb0003c08001334ca228802a0f413c003c080535d00625c8078080908b00053c817208279b5000078802c08508db0003a085080801f510095d080380800283496820802e080141b0481148030080808f000c848008084b34900006480b20932700024,
  0x1a840005805181000200ec9b0002a08baa4001008002e334899c806c0802195001e548002080cdc1007a80802a08099530072bc80d20800e590081b8823a0808ebd00466c8198080090501113483427f8da0003c080454900966881bca4b1b0005214724c000806a604006608186b300163080280c7560001208005cb9cb94c806008034e10389ac80787984140012691ed8001e080397d073fbc804804a0040018024bac001808007e14f230c804807737c009e04f550001c033a680018080fbe9000a688054784020007e0b93dc0134085ff47000094802e06e5e00018cc4ad0004408015431b2b78810208030fd08cac4807205044000340809bbd003d08800e080015b2aa3f4804c0802f8100293480621713e004ec794be80288040628001c3212400048022fb00032091b2c50000148022024ac80012,
  0x80061f068e7480da968be801e60df23400c404b4d401d40410ac008a08003f5005b688066083044f00005481f42c372c0070156084001202ca0000020801c4f01df5c807c02aec4001a0b7ad0006a2acccc006e3354a00034080006515e8f88060080074f0031f88066080028188b60c803208002cf0050788090080003d0af0a8802e27188400aa080152b002378817e081106b0029c4800822388c00de1aba5000880ee1a0009008002a5038100801a60deec025211133803e8080025708002bd0387d9006216cfc400221d6c10001a9539cc003608000e3015a1080540801efd0794f8800403cc000006080201d008eec802a080b4b50001e0805a08006cd52a9048048086ebb7000084806051a22400c00800d210321548002084951f000188804c08004456dea808020146cc00012080658f00bc74803408030a9003264804e0bf5f8002c,
  0x286980020ae17a8001c0802531032b8080a2084f5c70001a48084a0b03c002a0802e7f01e2a081d408cfe804c201e7bc006e0800c41083ab8803c080002f08001cd1621a100120801541006c0480164dc79000200800a13003370801e04e83c00b21c1f1000180561000096408c3c0062080246b00407080580ac260002a10d214002464c8540032032f2000720803ed7000d048030080696b00256c8012349a980010022e180056026cb4003c31720c005410405c009c080124129bf1c81800d7af401f20806191001690844a07dec400ae584c00001008040f90088e0800e08519970002ec801c01b3840042059ef800180ba198007e08017bf2851bc802a01f42800e6085710d00006480fc01e5a400300803a1f019514800408046b100ef3480420d90f8002608299cf000a2480040801813016f748084,
  0x81e29b000114803809240400f614c44000d209bdd4002808000b301f554804403013c016e06d0b8016c08000d308004cd0143d101040800b93066778802a080481d00224c800a066c60008a3975540042081000100256880b4057f60000e2cfb24004623c2c8001a01ea3400420801d89158ec0802208044d703ab54803256ad48005ea897bc001e0800b6f05d1e0802401c698001408006f70038b0800a0800f250caf74801810b78c005c5eadbc006c0800233080062f00e1350034254b4400c0028f2c0308080015b32b03c828608004ff200fb88014080be5d000ad0804202e1e40082081a371001ab8805c05a89000f008e69c300001080c02b559000100815f350013b080e608a7219000064801c08166af0010ec804a052f8800120802b9702c54c80280800bc39bbf2c80544122840054029994001a080014b06a7e08018080b04b000fd080dc,
  0x8005e7011e0880c608017230274bc8498041e2c001802ef440044157f340018084449d000044803cccfb9c0018080e8a90003448042021058000a77454c00120800c410016e080120336e4005a0800185376158808aca8e94000e0809d15000188800cae6f4000120802239003acc80ba0801981000da880c09fd0a8000c1f8850009c04d0d804f608008e1009e4c80480363e4021e0801bd7002660800608027730028c48036080028d0125c8800a30bcdc001e08031b10007c8803e0800fad023d7c8030083ea830000748094636b7c000e0eaea8000a36210c0012080642b004c8080320aa60c0048032ef4002e08001bb015270801e080065509cd7480080801a4d00406c8034080c289000dd48030077fac002408cc22300006c816208002690800685006cf100ae08030bf002ebc8038430cb40006082ef3f00035880280802e5b000c188008b369c8011e,
  0x820761000618803c0840f130002d0805c2c2b38007601a70c00e4080024104b33c801e0806109000e5880720cd224005a0803f7d027a508030081267d002490801e1005cc009664b4c8000230847c001208101ed004c40800c653908005a0801df902e7cc805a0803299033340802a08041930025dc81b408003d10bf7fc8014080178d0c8834803004142c01c80f0b8c050408016e501fd3c802a080009d4f9390807624e2ec002c10474c003c0802c41003dfc806a3bfd000020080085d0adfc0803a02f5ec002a0800985010e78804eb740ec0048080005908000710c7a4d0080080bb4f00356c804001e3b400420cea780024080080500b280807e08029050228e4800c25a0f4004808258a30000fc806017ebfc006201f268002e0470940050a7a1b4004c080fb3f0006548008020bdc0070320154012001e4d400a46baab40232,
  0x5ccb000400801b2f003510804408016bd28f9e8803078381800b2294b1c000e0800e9b01005880167d9ebc008c080047f01748c806a0800bb905415083ec08038710024e8809a184cbc006838c6e4000c08004e11bc9dc800a0802c8702635880260800df3001c94804e08004d507594080700800c5f00ca20803c01b768034a0bbce400465494380042079f2c0036080354102f9e8801a08e0e4000408859c001a081d3cf00011880040cd260002608036e900091480660b7841f000008801c08001c10f7a10805a1408a400c6080110b04e1b0815e0802d43002d8c80121eedb00072b7cebc017408205ab00013c8222081fd3f0000a080b8526290005a0808eab01158c803c0801541031ee48026035078031c08008ef02f040800242e53c0084082089d0000a48012081393f001bd080400221d0008c0802653000ec880060b67ec00040800527002d84807e,
  0x1e88e400480804bcb001784801c08002cf0ec6f4801e68eb780018080024b080038f0320b900200ad87f7000008807c0801aa700111080660807b9b000564804808000c10139ec806c08022870212648008d6eb5c005408077cf00dcc481908e1e8c027808005a72c2cf482761cd0f80226024744013e7320c000080800035773170800497d8c8000ec9fadc00340800281196284806c0807a1b0007148002688378001e0803217013dbc800a0232f80008080eeab003968801808076db00042880962876140076113be0001e02e89c005c080d48d0004e480060801c731390a080643b1678005c08150df00046080181799b0004001b87000a4080018d0102c881362279ac043e885e40014408000fb01b88880080801a8700156880460800a7f02ee3c800e086146900008081aa08001eb0bccb480722563d8004609b4e4003c080386f00359480aad3fbb00060,
  0x11436c004208000e968b33880260416ec001c080044f0d677c8020083b24300028480120241d0000a080164f29c3f480a405acc40058080258100098480de080294700862880b408000f11c680084b002e260010e0cf29400300417540060080094d00786c80b41652ac005c0d44f40016080877700d69880020b5a140012064bb0002e13797c00663920880002383674008807d9ac000e080076d41dbc8800601abcc00b402111c011a0800f470dca50801c080b569001218810408069a3000ad08310065f1001c831ef0001760802a970016b480640800679621c9c801406c5cc0094080099b06444c8032080213500dd1880161b3b6400e4080001d08001752e9885002008001af15aa84800c0bb5fbb000004805808004c10a2ffc804208004a900982880200816f3900110880520808f15000444801edb44b8006c021660001e0687cc0044,
  0x8003550239c4803208472f1000140803612ddb4000a080010708001b10122410068080160f00599081800800a8514297082d62069ec023e03f078000c561e10001e080118d1181ac802c08011a70014a4801e080d34b000a608004618a38006c0804159007080800e115e1c000602f8780072080019944a794804c08000e90800167020f1d002a01b798001a06538c0052080341b000870802abc81c400c001a6040056d9873000900aeb90003021509000100800a7f00ee50804808000c1096f00801e0b2d0400980814e8b00197c805208008cb1eef7080b008070bb019e1080b40807bc7003cc8827608322ed00058c84007501a400244097dc001201fc500018080220901e06080441c8ba8000c080132d17ce008094080143b0026e88018080017f08001d302e63900502d8e18008808006cd94252881040802ce306851080300a33f0003608055510002d48016093dc0300001880ae,
  0x8028db0139ac802a0211e800d00a5168000274a314031c0800fa749083c82b8080210d00edfc8026080038f077480802a097904008847aa2c002c0800445006244802408bb169000014803a080f95f003fa880a408007794c0dc08136080049d00402c803802db24004c080082900ec64801e08008e17440908086080003d08000436d88cd004c0800137080023b0eb6d501b8058e74001e0801c2d1815408006080247908f05c8046080307106e6b8805a082883b000a1480088b75c40042930a60001c0804c73000378800c08d03000804dd8f0016603b754012c082100d00030c82d8094e2a100003480e80800d010061bc801208000f10d5fa880680800683004378806a08017d5003abc8126080116f034c9882245904700004080021d0084488018184ab8000c08003df008340803603fa74000e0801c2b000ba8802407bf1000540800b1b00a798800c0800239012a7080220802b9700e52c80080ac3e4001c,
  0x800623af6be482be081cc00024080079fb2b4f880660800dab5d843c80360807a930078c0827c09fdf8026c0804ea101ddd0803a080671900051c8068040a14001c08016090bf61c801e07645800085384d8002a080085103974c80182cbccc001e08090af00021880220804e3501a19c80560801b650018e8809408009eb0057f0803808000ad124be080ac434ec8002c0a511370000108024124198005a080094d00b8c4803601bce8003008021dd025d38801205ff1400300801f670012c4807e45669800287dd85801221c212400d61ddd38005a08118cf00033c81a40800427004224810a04bea801c2080246b005c0c818c08235f30003ac8070067be4001a08001390654b880469ff264004a0800bcb0018f8801ebc476c00ac08001bb74f334802487d3a4006289a9f800280800445b5a32880660805bfd000fb480140800409cb43dc802208006bb044760801a,
  0x8001d32d35d8802e53394c00fe080061f01d320876c08024b5010a2880440803bb70094c0804608009d900189c800204cc3000d00811fc9000690800c08016b50077e880060811d110001ec80240fe3f40014255c8c00220ca0c800180800ce3003b5880200f2ea8005a080051100a7d480dc9024240054080116900a674800e1d6c18000c082a80b000080803ad6821c000c02d804000e08000a30325b8804208002f90615ac80120880d000883242a001741ac68800de04505400200804df903e7d483fc080025773c8bc813208000e503e4e0819e6ca58c000a1ce8d000260ac19c0076080113902d078800eb56a2c003002cd7c000a081181f00253880325aada4000a080521f00e730805002b45000280812e77000de080a8080055d0dc9b0803e0802a5f04c15c802e8cdd98000c08448b70001e0800811717000fa0ae66c01b0,
  0xbb35d800a203a16400301445ac00485ad5cc00da0d3a0000300579e000a00857a0006c0b5d2800741633600010080011919758080143ba998004e0807c4901058c80f60800e9b1c7bd0808a0808509003ac4802e08000e9069f60805608002c56fd51c80540815ce5002d04826e080763f005cd0838405ce68006e21297400ac0751a4003ca2bf1c002a08423a90002b8813e0800f0700620480620800337076d688072408d0c0030144c74001208006472eb080801e02240c004805280400063416480022224bd4000c0804bb50088d4801a0800cb5004ee880700287e8002a09d5540008080026b0db47c81420896cfb00003080320216f4000656fae0002a081bcad0000f4803403306c001a08041090522b0800c08010790100a8801c08001b1940f20802c04c0e80076080285d0079d480240800355007674800e,
  0x8000833bec0080040e7348003c0c9d80000608009050034448032080222b03e8f0801c08002a122f24880840ad430012e080438d000964800a080518f002ca0802a0b337c0012080276d001908821e080c34900970c80b20806859008d7880f00258d800e483112003f2081916b001fcc802808002a507b69c80a20803cdd00a3c8807e06d0140014c046ac00160281b8001408001330d1ab0800adabe84003c08000e30864fc8002080035b03be608048080084103ce90801205c10400480804357040ae48022080074504fbd881ce4a7b1c000809d6f4007e077950000408000b30800199334249005003279800f008055b1000a48802e080116f00291c81b8093d5af000034801e0803a63010de0801c080da77001e18800608000834a3e448182080dc9900033880120802f7d0005e48034bded6c0068080de29001e4482b605d690000808003771a57c080700dafa000300819b17001e00800c,
  0x8007730a8a20808a0f6dd4018836b74402140800f0b004df4821eb5d608007e03abc400588e3f74000e29eb1000acb2246800141fe71000120801c4b016dec8094080010124075c805008208d90004c481480869b4100002480541d787c004e080017f080035b01b3f1003e0800d21006c04803c080159b0df5dc8058cdcecc0012080bdb3004518800e080011901d5e48016080161b0cf840800e0809a130006c48018082cd91000214809608051490267088030024ab800c0cf2f48001008a26350000a8802c0807e01000dd0808e3b1324001e080254f000a988008080016101d068801c0800047080023b04551100500800fad3ffc50804825a6e005c431b3f8011a02362c004e03372800e2447c84001808041210320c4800e0bc8780046022c44007805342400120816763000168800e08062fb0023748010080071f00d8cc8054032c4c0014080202d0011748006,
  0x80008b08000b303d091000ccb12c8000ab78d3c0026624c88004808019b50008a8804e08000f1080035b0159dd00661b952000602818a0008e01ae14000c081ea0100024c803e5d8a5000fa0802669003ccc80260a70b00058080028d8898c080080808ed3001b5081a808010c10043208020091ea0027a5e08fc011c01b44c0046080043f07f068801a081a96b000704801608000612045b88018a78f0800ba7e11ac011c0523c403420c4aa80016080018d01782c802c4fdaf4002e0cd0c80018080c4c9001458800e04f85c001e08f346d000040800a64fc7400c2082a3bb0000f880960bad94005a080040f048ae8803a023c94008a67cbc0008c02c37801f60801ec50079a480c6080c1e70001b080326a49840024080229f0b6ccc8082080000d15f00080300801b650016208006080363700d86c804a0801a2d0029008070089158b0000608060,
  0x8a5dc00e4081d581000d8c8008082a81500035c82a60800a7f0022288354080410b00b540800c08730db000038802e0828ccd00015c805608039e500c0e082680800ed1145d70812e676d9c0010102a7400186e7714000808003b30a459c800a08000c50186008002088b74b0000ec8088023bec000e0487d00006330b8c00040921b40042045f180024d41e100006086db6500003c80c8c4c91c010c081f54100042c84d00444bc001608000df0178508042020acc0048265fd4000c05fcdc002408069650062f4803204296800240815bbd0000b0804c2403d80110c50348026e39255c00c6271ad000322d79840016082d1c90003608050040a00001008145bd0001e0807207d994006c080290300bd848002081212b00092080300800cf70025c0800694dbdc000c084d90500008c81080591f40054080155f01be44802a,
  0x80035f43139480240803f5f006054802c0800e57003454802e0ec9a000147ca7b800281115e8000c686df0003e6d2064005e0804819000498803601d514000608080f50166e0802408380b100004880724d28cc003e16a0a800a002c718000c4e8a6000620803fcd0006a48136080030501545081d05fc5f0048c0800959004bf8804008004270507d8802a037ddc009e08034d30010d88042080062f68143c802e08005b3031ea880140ac2200028087538f0000308006080047f009b6481b60800e2f020088805033d95800060804787000ee4803608012b3295f00802e4fe474001e08029bf008388801208029a7002214803808009ad0019cc80400800bcf005dcc804808004c7042c548036080010d00e0b8800e0809a61000304801001f38c00325d6c980010061ba800261a9ffc000c3edb6c000a696420003c12457800903288a8007e,
  0x83ef470000bc801e0b73e800541fe6d00084080095512dbf8805a26ed140052c3e73000320805a1f013a5481ce063c50004e08047ed00074c810c080009d08001fd082bcd004808007f70183b4804208008590cb9e8800c1c40d0001808003b912c420806e0808fc9002144804c0401dc017c09286d700001481440887fbb0000c482740802683007e2480f6080f1a500547881320802029001254801a080003d0cff8080160cf1ec00081c997c00360ab49e1000008802403d810002202241c00f80be10c00100816f9d00039c80142a81bc005e5f2338002a08c71b30000248012077be0008a080065500f03c80d4389174012c0800fad00bb7c81aa08081af002a2882ca080169f000c04822808001eb00e974807e080082101e8988004030a50007e02e3ec00960a0de8005412aa400030444720001e08033790014348006780c78004a080037104123c8034,
  0x3057a0000a0aa1cc00265e5200000a02166c000c08002e7b1dd34804e08009c703ed1880c2403d0c003c08000670ed6448010080892300042c812854a75c028e0801fa504d15081781f29c00008061cd000060855b0d000194803c0803277000934808e08000650800097028d7100a8080039711e44080c021534000021140c4002e5fd9600020080021d008de080ae0831dc00880802033092d248104080010f1a0b948058081400b000174812e080028701aea08022080033b08003730067a500260546d000300800283b5de70808403bb8800481561180012d82cd4007608027af000bb88188b4972800280801003073f3880ce0803bd102702c80642286cc007e08d468f00001884e09c17b8001e07e2c4001a08029ab01121880180aaa680016bc00f4000e0801567000fe080161199dc004a0221e0004604d844004e0800059080055d0540190002,
  0x80067f5153c4805a082001d0000f0801408003b3015a188052080218500f90c80480800fbb02eecc803c0800b5d3911348126458d3002fa0eb6a4002a095c5c900001881e8081be350000c8801e2b375c001e5bce800022080025708003b301c0a500500816b170001e480360391f00042121034020e08000e908001af01a311002c0800acf002978802408000130800047813df10070080013d02b3b081ec22d5980050080715f0039988024254bd0000c2a1f2800604f9058002808009050020288006082549300080480180800e7502d98481682a5c7c003c1eacd400fe1ca768000c0800e5900575083003401900082080074b003dec82540801807000df480780800683004384800a102720001801c0500008b77d2000661a2d74006408009490580bc814075314c00c47c3aac01440727bc00060803daf0006f080840800be9002058808c081692b0005f0805a08121a50008fc801e,
  0x1af34001e04fd70003e2e77dc007694ebb800500aa198007c178a70000c0800bf5600df8803808050a10305988034084081300012080300800c89014dc08048080086900afb0804423edf8001e08022db12fc8c827a0803a67002ce8826c08003971f5520801c435708035c0b6470006003f410014e5b581c003c0805a0d003a2c80240aefe4003801b7cc0004080392f00d6a4802c87550c00122973e0003c080017508001e7021279005a0a3f340082051450001e080927d008dcc80080803ff10207d48042d2502000600805fe700046082280801147001ed080e8126fc001500806d7f002760828408043390344488012163e040010031ecc0006030378006808001c9073c1880fc583400000a1b1d7c001408025bd0130c4803c1f6c9c01f224507800b4080040f2f7a00804008001674c7b80800808010c130d4508046,
  0x1c8d280024052f1000240489b8001608039dd005394809e04ccc0000408008217d4ca88018080016f0112088158b2b6580058080c491000348800c080039701a730802a0ddc94043e0826875000b40805c0a94c80006080100f0143e4800c08bb11d000014806c0801349018464802a01ed48001208000ad08000bf0270f50006080068510fcd8800420bb00001e080e93b00186c806019406401260c7c9800ce0800829004ec4841a08066d100990880060803e4100125c80160dfb90001e0806341001e9c801208039b3019b908018080002f1328a0803208006d90063bc805415a21404d406a0fc001032625c00140802ac5001bbc8028025a94002a080065b009180804e080058f3234e48002080023b08002810237a10030066f80005e08017b30f6b04801a08016130018b0808226f4e40020080215900287c8052029b380018152bf8006619e09c001e16a0d00012,
  0x7bf38001821df48004008014e7013ed880247936200006076fbc001486f824008a08174010017f8802a263944001cbe548c005a080023b95bd28807a05630c010e08014b700501880600dea580142080121d2ea03480e607f7a800a8296f0803420800d2d0753ac801c83501400660816dc5000120810a04496c001816b7cc009c0801b37003c64803a080a3d5001170807208000df014ea4801a8c88f8009a080085d0c431480140800cb300a82c807008023350023ac804e03fb40000ca23b2800a43582e0004c0800e57006a98803008344f3000138800608017f3008c348078522fcc004a0812515001bc880d80a7668006a08001d30a92b4800603991800d229b314005a1457d0010855aca0012202a25c00221ca0b8000c08001a3662c40803008007eb003ae082c0059de000ee080009d46170c8026,
  0x167e740036082bccf000c1880fe01a42c0076794820003c08001eb08001f7046c09007202625c0122080b58d00740082c408027d105550882d008042d3000a8881000800d2d002b08800c09bdc0001808006f72012d081f40803979001fa880180c7618003404ab50000e0548540024080085f35de3c802a317b78003c08000b3016d20804e08041f3008f0c801e08008290068d880280800139080018d00e359001408011ef03d27080160d077c00301bf594003208023950b9d20800a5e7f0400120a8468002a08000b30f9c548054c3d26c004e196e30002a02567403fc08001cf03755484680811d7700045c801e0801169000fd8803c080035b00f300803208534c00160800af101cef0800e080214f082f7c80160c0be800860831d8d0005cc80601b65fc001cad7a44008c16b61c002a02d2a8003c080281f000dc0801208005e700ecec80060daf50003c,
  0x25cf8004e08036f700cef4800e0808285000220805a396d4c005a93c118009c1340c0003601df140072675e900034202f38000e08000a303b7ac80b20800a21006138804e17dedc0126083cb510004208104080bedb0001588004080c5750044108020360dd0000c0800a130f5cd880420dae4c003c0805e8b0098fc80a2023e88008208000c108000f1031255005c0bcbe4006a0802149001ff880b00800ac1001c88801c08004d50049b0806008036610019b0810a139b5c04ae47e4a000980f6bf0001c109b4800380d9868006a081be9900042c804208006c5016e90800c8b1dd8003808a153f000088805aca7fd400cc3a052c000cb625ac002e082296f0006188086080185500d60c8012c0c38800640805e570056708008080001f080003d12e2610084072ab8000a08058a90013d4801a0802d9d002fb080221e36b40006c01b000006,
  0xb5be5b00000880fc080028105edc0800408055070010f8801450d650000c69ea8800540801c991145b08012080f07900254c8046080022d006660806c080058108008830028c900d20860b9500003c80260804fa5003fb881c6ce019c0008360c0400583d454400900572340420080017b44ad14812e08162a90002308004080f30b00067880442555c000420808995000314811e2c0b8000260817317000b44800a082cc15000360807e3a6404004208003fd003ea08044080010d01b3b8800a0814ef70002f480060809c5f000378804a4128a4003a09e9d000aa080046909313480120a082fb0000088046090204100002480500bfac40118080b6e1004fbc802005567c000c09f094006608005b30461088054681a90015a9da9c400d2098ef8060c080002b06dfe0805612071c000c08009a90087dc8016080031306d110807e0eae640018080052f66735c80920800eb91454e08004,
  0x8799a900003882020801a93001c7480ae0801a35000a38808c08014330090e080127af74c001c0801367000c54803608139f10004f8807a210c44003008023ef0ec584802a0800355059a5080121acd5c00300801fd30da2648052080033b0aa17880260959c89000014801e0801c3d00cbc0802a02ebd400280a7cf4036c080ada500b67c803208000df08002ab0614210084080b6ef002198802a15d544003008003d701c4e4801606ff48000604a88c002006bd64003008002810124c4803c08ae81d0000ac811e08003b903ece8822e55d24402041fe96c001a0803ca70004008010080025f0108608014080aa5d001108805210c6a4001a202720007e08ae99500001c8010bd629400260451a800480800f595915c8803c0801dd7050c30809408000650800083124d890284080b173006d408208080011502163080140800eed009cc8802e0800853b2205480140800d215246a4801e06e5b80064080010f01c08080a4,
  0x311ed800220a428c003008020a100abb480600806f8f007ee4801e08036bb00f19880020801cb70178cc80308cd7c400780804d9500040c800c1ba184001208055a90005988096063adc010007e15c00f6080041928acd0815808005770e9540800608026650035fc8070080544902b914818c07e0fc0194073e440412094a329000030801416d12800120801d690397848028055224001e08028d9091e48800603c78c00189683ac00120bdee80044697ff00084baa108000a080024108002cf00846d000808010fd00104c80d208002e70d74e0804608e23c00382e120400420802627009ce08016561aec00502fcfd4002e17ed88003637d244000c6f891c00061beb08006e080028358bb1480ca08006f12f2ff885a608016b5000a2c80024db5e800160ae534000608000fb0c10b080424055ac0038081d89100049c8072,
  0x13f5b0004e0b231c000cae4c64003c155cfc00160822da70000a8800c08002d71218c080120794c4003c40b0540066381a980008915f68000a08005931f92b4801e13ad18008a07289400440800d2d0012f48064080f859003f54801809cc5404e29612a00012be9c7c002899735c006208000df08001c90179d90040080110b02b4e88042080062b07751480240217d400ec02380c01201838a401cc0800443af17cc8018224cf4001e08002390201008056080580f000e5c802404244c001e080016703ab5080060800aabc57b1480520801499001aa080029274f400406aee7c00fe0800463003620808837afd00090971c700008247160000a0801cf90d6f74803e081125500025083ae118f94020e35cc580018080028d02daf8808a0800a310088ec830c0202d400060802f6f078510801a0800c89003b8c8042,
  0x801a69177f5c805436be04000408094a5000594801e08003010261c08026427bec004808005272020e4806c01defc0016084efdd000060801aa1053400100800fa1003b948054080551b0008f48014035b6400480814a17002bac8012050788002a08044650006f4801808025e10050748004080160701079480f20801855001ce881a2080357700069c8266059708047a01eeb400ae0801f0f08a2a88016ca2ad40012204e880008080006111a788801605304c00200826d6100014c8010080003b479b2c800e081d8f90000b080e20830c290001a480540801f670082ec801a080027709f0b08076080019900f7ec800608005d128aaa88012080d591006e9480200800dd3001a1480180800d1f0ed13c8324072d34012a0a9f3801d00801aab0044a88252629c6c002208002c5239820802a080061f913164808c0824a870011148010ce47bc00325e687000ee080006111cc34803c08154b50000e480b6,
  0x14e228004c1a322000541f6fc80084bcc190003c08020b10034f88078819f4800de0800f3106b3ac86361162e0002052dea00040c0732000320c2901d000004800459c94c008a080006d08006b902346100440803901015c68800c08004cd017980803a047cf4000e24e17000ba08028d9000e0c800a08032e900112880069f8e8c00140818f9b000574807e24858800cc08b56450000208054049da8005a085d46d00002c800a087dae9000090800c0800133309a08800201a50c001608002e7006858801408017b314a2c080c4381738005a081114000208011c324998081000800edb001980801a080059f045dac809074c63c00ba67f918051a080085f0260ac822e0e00b8005422a280000c1315080032748fb40046080010d56a8e880142082500040146af0000c083415100016880663a21bc000808000e31154cc8018,
  0x21124005a08005db01c390815c102628002208000a307d2a4800c056f1c007e08057e5000f00800e6bbc8401a4080699700d22c8168085339900016c80100800355833fc4808c0800f0d001d748054372a3c004e06ba50001c08000591216c8802a08001b10e061c8024069ffc0072386bc8002608013d900ba04805e08046a9009e10801e119c1c008a080346d0054c08012080193300099c8050080038f0074cc803a0800239029778807e080026b0729e4803807798400040e657400182c63f4002a081cd1b0013b080540878bfb0000a887760804bad0087a4802244caa8000e08427df00007480a6037110002a08006490041648008080023b00a55c80b408006b9061d548010479994006c080008330ecdc801a08003b97316488028b18388004a360cec000608084ef000f98800408005f34223a0803e094b7c001e0ee078004ea10a8c0138081189d000f4c8072,
  0x1cb8801da051fbc000602064800cc08003f50c7b8080460802921002e4480ba01e78000783ac9b0006808021b50025c080280800c8908e470822a08077e100031482f8031e54003c08002cf34f25480240800a578c0cdc80240f5ab40018403a7c005408017cb002cac804202e3f80092048404002a08029a7000670800a575ff4002aaeedd8005408000350e36408056080226300199480d209fdf00072b3eb6400a00a406d300000c803e08005573b6050801808013810057a080ba081d8bd000e7480de0801c19001030800a8582dc005a08046250060d882000a48cdd000008813058b108002408013df083e80801e0806fe90009cc804208002814c374080780ca53000ae02903401260801a5103ddb880aa08004810057648028080dd6f00015c81100994845000014809a0ef250003806784000487d4550003008000d301513081200803143005d508066,
  0x8153350007a08028081989100027080740801723115be8802a080563f000e5480880805b3d0005c48024082080100045c8026c1a4b0001c0251e802760973ec004801e9fc02060816171001270806408000251910b8800c080a6c900c81080600800305180a5080380800e57001b208012a9fce401ec080412100208c827408005d141c1e480f808002ab006bbc80223467e800689e4308000405c010003c0802d3b00103880080b8e98000c0800a9f092230805a03733c0010080cc5900015c800c1b7efc0050080078b29255c80844c846c001c080b6090029f48020399e7401964f6ba8032c0aba400016080794b0003cc801e08012fd0014b880083abbc8002805110800200818d450000f8802e080019914bb3c800c0807385002364806c04314c00d808061e100390c800e09dea0002e08001f31fb48c80680cac8450000048130081b70d0002048020081167700322c807e,
  0x80748900b0d080240800fa7007578804206a374001e0812f8f000bb8807228d514001208009850339c0801e080094f26709c803001b42c020c08013bb06822482581361d400400804955016efc809c3ebc5c006808006d31188448016082795f000168803ec4f2dc00100bf214000c08000fb0323ac801408059750282448076080512501a0a0805408087590001c88020080007f08002a110d9d90024080094304321080041b6888009220b46c003a0800161050c70806010daf0005678e59c001e08107cb000c08801c0801feb0042f0807a3919e4000407bd8c00b41399ec001a08d4605000028827a04cc2c001a0807d4d0007d085d0084e3e30000b080481ca5c0000a08a534002602d920005e42ee4400201df93c001208000950b3440801e2d9214001e0804643002548801c0357f0012c080014b1c13588012080012503e91c8006080002f0909a88014,
  0x80beb5008f8c803c0840f0300007480ac081bacd001d4c81340911bc009008012d105d51480ee08002f936e8e0811008017270107808058080c773000e10853628cda4000608004cf0200a88046100fa400140371cc002a08017b9002e70801c047568000c0800061036900805a02c2ec005c0bfda35000004800a080353300228080300800959251d6080240801ad50014e8802a080244100b3c4803e085e6bb000128800c02afb00006080050308148480b408000ad14ccec800cdd710c00520808465002c408090080220f001ce080060800bb9060774818e03837800600800209013558804295ae2c012a102ea0029c06b2880066030d6c001e17006001b0ad5b4000040800199017bf8803e18372400aea1cba001f80806917018d90802a0805f47000b2c801608005950092708096414654001ec3ca9800240276c000020800b230103c48034100c440042,
  0x806401004448807c0800745341220801a4897ac000a08000d308002e303478900140dfed0007610ee1c002a08a570002a115704000208025cf003088800446e0f0002011c6f00016028df40042b79ea0007a085651f00006480220898269000048801a080076d06df24804808f8215000034804e080079f00944881cc07afd00036080033d017e74800e082bc09000098802e370a1c00080802c090005248070b19bf400ae0ff1800096075b040002a50cd000400371700056080011b08001e70c8655003c080025908c0b481c61380600038074b300040080855100edf08006080560b02e4dc80c8080032b0ea704812a08023f301adc08024080226701bca8804e0d2d44002008175f30004cc81120819f330003d8805008010511334d880225ad20c0050081e77900050c8094080b047000564802c080ec4d0000f4802401fa2c003caa37dc000a0804e9b004ce08026,
  0xa6fd54003040288c004c08022250021548060028524000e0829f710004a8803408001b78bfa10803002541001100803ec302585080a808152ff000160800a0804e9100044480560800b2300146080280c087000721996bc000e0800305033170813c084491b000198857e080222b0008548100462864002a28ec48004437eec0000a05d69c000e01b5f00046c0bbd4000e93e6c8001e08001155aceec8024080cb17003e148024080051103e5e4819c08034d3005fac807a0825a47000110804ca6885800208581d800284894680048337cf80008074fc800120ae8e4008408008150800829002da500280800a850045fc801a08148a30001588036080227300889c801c080008916c1dc8018038f940026092188004e0801867140b548028080338304e96c83560866f19000040801e0962a4029408001b1008c6c83c0525334002e080006b0627008014,
  0x14a3c002d231183c002a08000e503495880040801b5904dc40809001d520054616d1b400020800e6b046b70809008013df00c5b0808808039af002d6080600baae000904d6580001a59ab8c0048500d44003aa1ad38002602843c000c080df3d0040c4801220d1c0007208016cf003adc814aae6aa8004201cf4c0040130e3c000cb37024003801bddc005a08df61b000028812c0800653002cb080160218c4008c080118d001a8480de08011a500d2d08004080385706f5e8800c08004cd057b70805c0827adb0007188204080337300ddf08034054df8006ecf371c00406bb7c400060800599587a0080320849207000064803a0802b330bf02880c20800dab03f8e4826a0800095043f3081a80ee08002ae0df2640016039a6800200804bd90173f880240803e1d00091080460803c6b0420548072342000003c080144519b858806e,
  0x81dc1b0011f8801cc0f270003208193db00013480280200c4002a0b2188000c669750001e06798c001a457c000006080598901eb24802408107f900010480220800dcd47fe3880900800cb3024918805a081a12300035480381c601c0022119ca0006e08001c126a39480100804289019824822a0800f6700c19080703196b00002080fb2f000214800c0802429004e4c8064af7fdc000e0d4c30007008006a30ad7f080c207034c03c002de5c00b24cd388003c55c290009808027950014c08030080219702a220801201f57c005e080028700fd80801808032590066f08036d1ab94003001db1400da9e1f50002429b928003a03d56c01320800233360750800257d924006c081e19900043c8016080017513d14880260806b390039dc8028080015b00e334801a1d2e68001202bcc4000a5f9460001297c6ec001e,
  0x5ae9400560803ffd00c4d0802808081050002a0800632a45c000608016e102e9c8803e08030bf0372ac80b40264c400640bb2b400241fb87c000e08003e50c68d880060800f3102d28c80ae080164f1978908010080125f0f8a90801e08001e70099e4800ec7cda8002a080370306bf5c82f40f46b4007c6ad1e4021202b240002e3d3f74003e0801e710815188030080265300fe3881a497e14001240806997002e388146096b0fb00001c802a409868001c085b06f0002a080065c7174005a0804e3d00bb2080060c7614002a08017ff2640c080260a346c002a0841c410000e080102d27000036a8d59c000620e9680014080074f02a320806a06d97400a4080015b00b12c814e0801a23001ed8801e080486b0098ac801a0d8b68005a0807267016c0480540828b250003a48016080848b0018f0803c02eea8016445493003840809f9500abb882d0,
  0x802303009cb4801e0cd60800920804e2b0009dc804004134c000e081d1c5000bf8802e080051b022c5c801e083d679000480805a080075550772c81580800fd900415c80a653b2f0003208001b10141bc8450080232900077c8024cb522c002e660768008a98c54400569290a8002808008db575bf880200cfaa800123b111c00a65a6288003608006df0394ec802ab6aa0800483246d80014685450011808001eb025740820027c5c0004044274000060818b570009b4802408001bb077664801e033450005015941000540800bc301f0a880dc080f377003210804e080014b3c4f448272080035f7d34508016118d3400329b1c20003c0800355006608800a19c404033e33eb18002a0866d57000034800aaf0710008c080220f0022a88058136c08011c0a0e5002c20300fc000e53ab300022081259f000cfc8018,
  0x800dff3e5308800e080279b001624800608000bf08001370144810040080179f000c0080060801dd7002c9480361726c8009c080050930351080a808186d1000900803e0801b4104950480723ccfe0004c08098cf00187880600fa84800500bfab8005a08032f300213481720a63b0001e081072900038482a606b0b80042058d1c0056080078b00462880480e187800a68d3594033e080006d08000710535010024798668001036d00800cc080009508a3008072080013308004c10217a5002038b7ec007c5ffe4400260800af3008878803c0276e00034049fc800120814a350010bc801a08002412726e0801e08003fd0929fc80540800ce502848c803438363400ce08098870001b881200b792800d6038dfc01b008079d5001ecc80da2f38d8003a080022d021084800205710002320a248c009c080e0450046148008988c54003c18521c00600803079012bcc8004,
  0xc0fdd005501735b000060803e5700998480866012b80010080b69b0002588002080406102677c80100a5f9c001808008296ba3e4800c04bf0c000608001af2e464080300800137077ca0802a0808c990003848030b56524000c08003cb0070448026421ec800fc08001cd7f11b080e40803f37035bb880dc0803d37006d5080482ccf40001e0802c0900119480901ecb94008a08012d100f8d0801a080023321869c80488a4cc400dc0802f8100083480144d93ec006608008510034a080060804a410011fc804203c110002247fde4000208002dd0132b88012047d9400243676fc0076080735b000db08062080570100125c80ac080042d04484481920c933000680801843001be082c80825c81000690814c27bc7801200800a850031d881de05c25c0006515d30004a069ee40052080071300520880b60803e0900a2dc802a029468002208001a30434ac8006,
  0x8109e70001a8800656661400ae080028302552080186b7230000a080006d080013d03471d001a0800d2d01304880660801021000f6480b811402400380208dc0054080080500485c8012afa390004844a86000220800a9f5a08dc80781d958c006e082b8830000d0805a2a15740192082374300039881441366f001d4080cc4d0046d8835a080247d005d34800a09f600003c2d6798006608001c9080064d009dd500020800b8d0998a8805402d610002e33a4ac004e08005d502215880020824209000c7c8010082490700021c8032b526b000040803f3b05128880180805f3300bd788032080224f000e848028080082346b984805a0803f79000c90801e0805d1900a4ac802a33c660001254df2c007e374340009e026b6c004e2800005d1cc9880529a5c0c0024af3e0c005407fd0400300802bfd0005dc802a084e0b900006080d803015000360a5a1af00000c807a,
  0x802c6903f35c801e25d288002e0804c99000a1480083349fc0006080067926842080300800bf5003880807808000c708000df0aadd1001ca14528029c0802e9d0134e082da080026b08003d7025df501d6080202906d5408168d975f001c8080022d08004e1013161005808b7d0003808097cd00044080840801273000cf8803008055790014a8800408da9ef00003080140dbe7800160826cdd000b6480060801e710924f0801212f414000c080105117aad48050080031301d6148070d4af8400301bb91c000e0800167061768803c5a56c0002e082e4d500038480c0080327503e6f481380752ac013e0800d136ad778803c2b39800480080004708001510352810038bc0c50006408d064300007880d208023f308271c808c1e97f4005401fb8c009c039c4c000c0887be70000f4802808001b7075294803008006df079c5c80b408003e508005c9004e0d0002a41e78008a087156d000064803608003b300fe78801079f7e80008,
  0x801fe70007d080280492000018084de5d000150805008007e1022fd08006024a540048084767700023c8048083abbb00068c806a08011451a88308002083a3870004cc802e01acd0002a45decc0098080485b011df4801008001af0188f4801a08031ed013be8800aaa952c00966087a800081f86680010041328030e08003ad1565bc80cc071114005a0ad5a00010080097100a500802a0869431000024801a65bca800c0080411501407883a62a2b5c005a0803b71007938813226bd940012080037102475080060800e170027e480c808b771300001c809008066d100b7bc8042080131900953080540c1168004208000df080058f017efd0018080124700a534805e0826d050003a8802a080022308002330092c50072082b1bd0004e080500801ec5084ac0808207b6e40036049b30000c0800c5f3659288042080038f00f03c800808001b7060704808894cd0400060800065080007109ea4900b41183200086,
  0x806697002e2c807a3536f0006a080b6d7005c04801449a9fc01e402cd240008081b7cd00008c802a074a2800520a4220d00000c802c79d42c000c0803fad0007e4801e081f10f000c08803c080760f01b76080be080017b200f1c8036090f95d0000188042080059f0276b481380804bb50006b480fc0813b110000e481ee080020b00bf3081f0080010f054270800e2eb5fc001808afb85000044803a027ab000320800a49054d1c80b808002f52d6924800e080002b09d1e0809c052b280114089a8000fc080f529000338800c080a9d900047080100a9a1000320809575010dec800a1e90d8002c08002d7a12280803a099bac004e08023ad0d8270800c095d1800320800089080017b13816d00b2081ffab0000f0812246191400b40804ecd0030d4810e086812f00011881a8100fc8001a09646e10000148058080008bd633d48018cd79c4000806ef3c001c08001a3009fe48540080954b00780c8026,
  0x800f5b016998803008002f9080045d011fb9004208031c70009cc802a1528e0004808004cf00b5b080f613079400c8053dc4006408025f9029cc4806ea01ab0000402602800140caf00002a08023510163f4801c99c69c00087ffb340012080174105abc08048d66ff00118080098f0061808032080ac63006c5c819c02b1f401560206b8034e032fdc004a08016bd008068801c135d50007e0800edb01d58c806e0b0288000ccbe8a0004e04717c0040080586d0003e4805a08003d14ec8d080083800002be963cc09008ae22d00002080180f9e30005208005cb0050dc805403bd54001408000650659448012082602d000088815c2fe220007808000a3154a50826208039e500a9ec81080ed4440018a4ad2c003e01f8b000307470b0007208017cb0018d4825e0802a13052cd080b41bc818004008022030b8fc8809c996a500066,
  0x807e2900ffe4809c7642a40048080666101d9ac8036c46ce0015c080024b0b5728824083aeb8006061b07802400b79a800ea05439c005608037df000f2880282000005ae59888020b19f3800300807d4500020880e4023cb00042080033d043e1480046b6e74002c0820c8f0001b4800c0b774c00100801e950e44bc805c158854000a080543700085880260a88cc008a080051736e4b8807e080083f0c61cc809a080955700d2a8800c2d9f6001940e9a58004e2ad0ac02640800557003544803a068520002401dc58001808007bb013638802a0809ef900150c803608a1c0b000018800c080002985abb080324c9154003c18e05c000c08002f5120064817408135e900415484b00821229000184800a0b9f4000f00820ab50007e080180800acf1931d080900803e650416108026080122b016544801c02c49c005a0867480048080100300d1888018,
  0x800ddb0038e480400fe0f4004208003f50503a080423b3d8400c603c8d0025a080a4ad00df6c803c08001330200b4801e3733a80028d166e80086228a54005a080044f0138888016630b64002609302000280802065004950806008006650b1e1080360804729009dd4812802893c0028063ef400f8080e07b0003c4805817037c0030080017b080022d023665000689db880006080465d0321cc802c9527ec00421de070005801b9600086100006109634c847407026400300b5c8400226431580006431cdc00300e53d400c8a366fc01f6080002b08000e997de2100080803c4f004e10802a133bd4001602673000245ccb98002a6c87fc00447a359c00a25e94a800160802f7d0094a4804205e398000219e2540012080016730ea108052080cc8b000b7c806808017d5007c7c818008059bd0073048004,
  0x8001614b8d008048080147508937080260c007990000048136d4cbf800ba02abc401c20802627007d40801a0f047c00400985c7d00000c8002029e78001219066400523d1940004e0d3f5c009291688000040232c8000e08013c30c3e8c804e03ee400022080041b007a3481200801c3d1dcde482f408002d76e3b14807e080012501390880b408325c9000090804a322e440010082c14006e0801e4902006080120801d09007874800c080029301d3d480180808b9100450480060801fb5025748814a03098c0046080001354367883a8080299b000618809e0804c73001b4c801e0800449643600800a08814ab000054800c0800be1001eb4801e0630d8002c71bf400004080092502ba28804a08086410049c4804808028df002c8c80b80827a37000ad48006063408004a080354100089c80a210000c70f334084da0801efd01906c802a160a3800280acfc8001202759400b0,
  0x801bd901bee4807208013450064b880100ec718004e3776f400960e3970015e0804ac302f5cc842a5e6b60003e0803bf500d0fc805208170ab001080801e0800ce541217c80140804f25000f1c807e08006652af3e080780548b0009608000a3031054801e03a65800101662d80006080026b030624804e080274d027c0080380933c63000010810c081e991000be8803c0b9d00008c6377f8000608005037badb480160a677000bc0804ded00966881b40807c31005c70827008006a30c6e7080aa080b8390031fc800c08099bf004c54805208004cd00a0e0800608006a10c4794803664aa4800141766c0000a08043af00f9e480380807033001724801e08002ab0de68080524c6224011c0800593007f0c83780803c65006014801208003fb003c50803a0f4374000c0806947000294808c158e34000a04c428011a08156fb001ddc8006080de0b006d088042bd7cec006e7d0c18001c,
  0x800649010b3083fc0c85c80002082be1f00020c801008334f9000084800285859000165e656c00480800af312adac800e080013d13c718807008006f7002058802c08113590001a0801ea4c9bc00060803f67038e7880d208045f701417c80ac0484440002080010d010b688094ca2d5000620801b23002e54803a0800295007ab8823c08001cf05e88080a82179900028046f2000540827a550002e8801458c5d00066512864001c080d68700084c801a6fb948007e08014cb002b24801808006492bac6c848c46244c0042bd0b30001647c64c003e08211190000e8808e0800377014a6c805404521c003815ddec00d00800455690d8c800c080103f003fcc803008027b30057cc804e1132800026073d2c003408029750032648090080014b667b84800e0800557002dd0800c080042d0048f8802808006df0095888054888780016240e75c00badaeab800e6,
  0x8069b3001508801e056d94008e0800d01016260800c0a5f1800a808021c1137388805a080001f95586c803e530f1800e40ce2c000c06c8e4000700cbfa002ae080a7bf00489480cc080cb65003c2c801e080078dac2230800a08120d30003b4804e0800af109c600803c16fde800c0dd8278001409618f1000020803a080335b018474804e081bb1d0000f0802a7f85f4003c0800fd90a806c803c0efc34003c01ec9c01e208115270008b0821c080e6750006e880240527b0003025a390000a08009550e751c8024689fdc00380800751002d6480823312600050080074f015e00800408001670cf798808a0811651003b0480127b534000120800a6101aeec8090080aa4700024c80840800053080008b03f33d01020802c09082710835c087188000a18a38c0002130ae0007c5f4978005408000ef024c0080380c8590006008005770167f0801c080187f00c94880e4,
  0x9c1bc006c2d522c00fc0800823003cb482341ce96c00080800955094c3480be08007cf002da88192114c6c001e0800017080004fa67a79002c08009ef014110801807fa20002408017d50015888024080f791000a70803adaace4010a0bad7800d613038c01d6adbff00042a08b140046080018d0769e0800e08047390272d480343e47bc003820abfc002a080165500993880d808016e10360e88004086ff8f0000608030080007108000830648c100081cdcb00066b3a8e400760802fdd008bf880c8c85f1805aa080352d02d8c4800e238a08001c080022d008340802608290830008148034433c44000e02b190003008003d717ec70802808032e900084080140639b8004eb9a014001c12e1cc001e05d91801c40ae380016870373000280261600048080058100b07080840800ffb08b09880060739ec002a0c51d80038,
  0x17e97800e292b914016e080007f092a18801222af040056486c080022051f9c003608061e1009a68802604593400d2192148001c07faa0000c08003ad12d8d880080845bad00014880100803995010c68805408001e700a9508090081439f003450815e08008151288ac80e2903b10003e09974cb000014804601c548002c538a500042080061f003fac8046073e600030080916700774080200802c69003e80809a0805fc5005a84836e4a7850010c01e528008c04484000307f0a6001f8080061706b810803a904d04000e081085f0015a080220eac24001e0802027011ca08006080109d06d944801a4278e00030061f400070a046a0004e082857100041480f208001a5010ae0815c080103d007bc8807e03e32400640801de1059d8480180a03cab00000c8048080016f00e13c800e0800b9900b8b880247a6840005e0819cdb000aec809c,
  0xd6b8400b4082f94b00075c8006080452b0024488002080084102d62c801e080043f038608807c080020b00c8108018086dc000144beca800dc0800a970cd7a0801ab2a38c051c08001a3080022301334d002e0800d0f025908802c082c83d000440808e0803ea10134c481e6a05d980120020208000e089434900002c808434e31c00049837cc00185c4c3c002008000b5080010d03df0d0036032c90007208000a70952e4800a0296b80042028bb4003203265000b4080353b0051f8802e771dbc004e01a0d00062080253100d0ac801e65bb700016080071f002f04800c08b45ed00006c804e034050002008011e7014d10803c080690d0007e8807e02ecfc00fc0800e9b01bbb4807808006650b1eb4819c103be400ea64df880380273d880150024a18008a10000c5b798bc80220f4a7000300800ceb01a6d0801e0b877c0012088ed590000308014,
  0x90b70c0020be4894004e08007450063e8802e5da86c006e0809bb10014e081000800e8f00366081580802dd3001cf08094080017514c388800808056d50030988028085cfcf000078804a0800455006b14815a36fba0001808010fd307830808a08001a505dd8c8042076158000e18044c002a082939f000508801260d324001c0a4c04003601b5a0002c175058007c9ebf500116080232909f4fc8072210f400234c7e8080306020bf4001c13e78c00185aa4dc00080854f95000214802ea5b178005c0b824000d60223d401b2080017b014f3080f60804c99002e3480042f3bbc00c00d71cc0020080049311824c801c046a64000c080028712756c801e0800f950018f0804801dee00044ade138008a47118400ac08008530a93a4803c11ba1c001437c0fc004e08010f3004d308070080259f065070805a,
  0x8020c300102c806e7c402000222f33c4001808003772f274c8048080af130001a480300801105000e3480c209ec505000008840e0804cfd00283c803ccb8234001c080170927d944802408007f770b1448026080033d2215b8821408007cf002b508074089a721000028803a0800607013a648020080022d08007cd00814d008202a3f000a40800d6900d6e881800801f0f00ed28800c385630000408030010007988018080032b0666a8804808002659736c8801e08011ef001a04800c4dad44003c08003ad08b47c807e080504702cee0800c082d86f000ac8802c080083f0f2470805a0644b4002eb3baa0019e080006d73650c8312080004f08001070f7f81000c08000c1090dc8805c08000b329b27080060800d87042734807608032ed00079880d4167150011802fee000620830df100037c805207e1080002080552b00319481720800a9900c450804e08005810286a4802a9a536000503800002080003b906ae3402a091c9e700001c805ac0f1b80022,
  0x2291800d60811c7700014480262684f00016843b34002a0b58f000260c3ca77000004816610b37800440b3410017e09cb1c01523a35d001ae08006830075cc8050080032b033ab480dc080156700d55482c69e65d00078c930e0000608001df1b48dc803a080013901f32080300803b5900780080e008003711bfec0803a23f25c00205305cc008208002cf008628800623e164003e084d3cb000400801008007db00ace080203470600070080189d002c40821008017a50010e0803602e6ec027c08b2aad00003c807a3e1ba8002408000bf1e68008066a5c8b4004015b694001e080124100fa08800e02677400221000017800aa8814c1f6880008218768c003608007b544a9f0803608000e305e6d481f40800bb900e9ec80120800107027038801e0802c39023e248030083a640048065edc003614fc00008208006d306ddc48060,
  0x1d528003a0805f27003f3c82000d2e1400ee06ddb80168090759900001880ba6ae75c0200042464001e0800c5f10a9c8802808001192ff32880aa08016eb00319c80c6080085f01cb0881680801f51000b98800ab3532c008408000a3272964800e080c1c3007f4080c408011150f8fe8803c084273d0003c0804a08000e31fdfbc80180801241005b2480400800cfb00a7ac80020802b6f0022188010083911f00025880023e96cc001612f648008a1376f40012080055d109d708456080eb0900146481da0800c071d98b080620801b91017fa4800c043234003a36b7c0000cad062800ce0803c0d02786c802a08002ef00b9088142113ea4010a080b3a500bae0801c08000952d5e08800e0e60ec0028063c0c00b608083cb005ed08094105ac800aa13b3f400880806da501e3b4802c02147c0030126fc4001808088ed0034fc805eb215e0007a080136724d72c8012,
  0x2018400c8080035b00a0dc825c0800f67023ae4863c03143400120806629000c18800e0802e3f00057480967cfe40002a082a3070001e4800410038c000e080042701f268804664d0940006237f90000e0846f6300016480100807d8f000e94800204d170001803e2c000880800d2b84a710803e14b0fc003a08004cf00a8c080260503a4002809267c0014080026501990c8006080027700d4b0804c0af848005a0800aab020d3c803c13ecb4007a75f09801b60a6e6401e025ed24003408002cf013df4802a080416500bbb084701713d000c0081cc030003b08028080033d008be080500800655003a0080340823959000228802c08026590010c0811e1574640014064aec00128d3868004c08f8af5000060801e09006c00140846d4700022c800a1339f80024136c20001e0fac5c0012080169f009f00804e08000b53f195c800e,
  0x8000294a4688805266b52c01b00f6eac00ba080a4ad0008708014054e4800b408019c70742c0807008008bf064ce0802004a6e000062005e40058080a4e100015c80200800047105b6c803c8ecd44004e08000c702311080100800815d74bd0800622707c0014080085f00328c804859933c00580805c1d000a8c80323ea4b8001e080006b86d74c801e08034810029e08166081403300033c807a080013901496081f20603ac003c01fc1c000a08092b9001e30803c080015b01744880960823ec015e0801ab1001d50828608005cf00426c81be08032e90925b88070665388007a081023d0003f4801008011c30b967c80a8080033b0219fc800c08002a500a6a4801e0801de110365080200802b3100089080420806053012134801008038e101635c806e02b8b000100805c0b003b10800e080098f0bc59c802e0800f2500a578800808016f7007778800480cb80001a0805dc1007a2c8006080041b005d40806a,
  0x85c72b00004880207507d8001c08001070610e0804a79817c0006d2d7c00028080281305d0f080020813b2b0000dc801802d224001c01f944004e082177500142880aa21a37c017e0800abd05e2a8815e08019a902316480fa037e780134945700000408419d5000228806008001d3225c1880c208009e3003c7c81e610a33800e40802a5500292081da2304f4007608002f96bf58080020817c15001124800c089b54006a0803cf1001950802a07695c002408007cd1b492c80420800233006930801a0bd754001c08021490051b4808402961c004a029398004c08002d701c6b081d631f81c00a85e6ea4016221c1f001ea0276fc001e080003d098a00803c2a8388001483e7e0002e080d7fb00036c80422290800006080071f0addcc8044080568f0004f484c008046790006e480442a082400100830a5d000054803608000a7ac57c88008,
  0x84a5f7000190806c09831800480803cb50007a88028080025f007f088098039b080012080653900215c8030080044f1e358c80600804c07034b94806a4b9e70024e080030508cb7c806c036dc4000a0802bf900d5a8800c080074f05ae10808008002a512f55082988ee48001be080136d0015dc802e080044f006af8813e080426100096c80065afa20000208019a300f1f480360800a99003af0808a0805c0f0230fc801e0801c550104e081001cd0a000600994e000440800bcb197f98803a0801981006edc806c0616ec008c11ebf4001002661c001a0501e0027a08006bb69f054816e08001eb08008f50078f100200805abb00f89080a008008a50d88d0800808038d7000500808414e5e8002408021b505173080060802da1050c3c80540f425c00ba08882dd0000688478080059f0047e880380801025003e6880b4435ac0002808197c9000810806008006fd01e690802c150f5800120816033000644802e,
  0x800a31039c548036322c6801be0800b5d040094821608ef3b10000408420082af1900008080280802f090043b0800c18f49800300800eb1208218802a6258cc005c80420c002a1a4f88003c0803dbb02f2a08010080644300b04080cc048b88001208075b9000774805a080061108006530026d1000229d9dc0082064c38003608003717a496c801a080035500833880220801af30008c48014d35dcc000a0808fab0002288042cadf34003ca39284005008016db003614801810edb4002e08000170cc00080540809da500f918802a0829cf500099c803c01cb24005001d45c011203d458048c309ff0002c0819e890005088340050bc800240800ce312d77080120802f81000b64803e39c970000a080094f01377c800c08006d908786480aa01f990004e08011c53bde2c802a08057b5001880802802691000980803e41016f0080642a25980012080007f03a7048062,
  0x57a6e00204080008302a4f8804808004bd006108805016de88001802a0680024082a9010005f080289ac0e0000c03c2e80008080502903d388806c289d20001807c5d00066082a185000d7c801809dc64002a084e6c50000a0801801e9d000400c441000360803edb003e7c80b4705234006ec788c0001c084c105000348800e080493d0105bc8018080a0c90013fc8084080279500b11c800c0ab854008a080051158dd888028b6ee780096022ca4019e080006b080010f052471030208000fb020504809a08001df029b6882489474e800f005975800586a9cf8005006cfe80084094a619000010804c03bce8002a08036bb001b6c8014080045d0064648064081805500012c8036080404305c6b88024a3b9c000147ecfe80028080002f080017f62a139008c0800eb90d151080040800ec30188e880262f987c00828381b8000808197e10001b8803a,
  0x800067029d48805a024e9400aa08166190001c08076080098f15db6c80260803a7900098880340800b57016aa081c40806f83000a8881cc080002b14580081760803cc700f0d4816c0804451010d1c83805e160c00040819eb30015fc809c0801051001584800e474b6000280804045000bd0801a08003590092b4809c0800c31026464801208003e515080080160801f990040bc80120d641000080263e0001e1ac32c00280802b4b0075e4801202163000420802cef0082748008065dbc003a080004f08000e30333d900f80802d71002c7881b401b2d000180a14600272080f68900379480d6149070000e8f72fc01320800fd9136a908268080674501cf80801a08021c10731cc804008003c7012a8c8056082347f000320800403f5580014082012b0000b08010080f79f0002d0803008062fb00039080380a3000001c2ceb4800f8080c4550012e8801608000713e71ec80560802c09022f00823202ae7c02be,
  0xca4a2d000004800414ac0c001a080a24d0020608048080023b2d523080a802aa0000a2084c90d000064812608009432718508006080017f2e1b8483e2080142f0059a080800801d4b14e0a080340802b31000888804408036e901159082f808010a508ab40802451d878001e30081c002a78a938000c0887f9d00009080260800e35002b84802808001e702f88c80a4a3ccf4006082d714002209e40a300001881020e832c004208002cf00a860807408042430005f8801213c6dc00420af210007e08a394001e08001e7630de88040028d5800202833b8001c08c3ec300006081c4a679f800b80e3b3802040800065035520802601ae34012c4a4acc00ea0801e4d006868826204ff44009208008bf29c24080240809311001088802e39b7b4001e08085d30001e0800e0800e71025ad480220800d8b234c00800208166690000dc804608004810cb61080300817f830005708024,
  0x4e464001008000470a2bac802a080370300073880600449880054150390001292c82c00ea080191b003f78804e2a87fc009224ef4800d208005ad2a83bc8028080340f00324c8018027744003c3dbb6400f0080b3110012cc807809999c03b40802e0d0065f481160801c09001d1880480802b6d000d4880ea594664006a080069d8b3440806e0ec8c400180c161c01960878e800200829927000068804804e3880022b85b94001a261f40001260ba2c00580800a2100300c804e0800e27001bf08084080013301966880307c1e68011c08005950027d0813e0941b9b00001482460800397024cf880a00573a800241e9ae000ec4f4d08023e856ee400c010719c005a080188f00502880080807f3d00a0488064b1bdc0005a08001a331463480ae0800a8b1d90d0803082a550007a08005b3045f04805205a7c8000e,
  0x68e8c00b001b43c004008021af00177c80320807303002d80807e0f746c01500a81dc01bc080029301a9e4802a0800035053ae88004080457f00db3080540808b07000738801a0850d4900004c800408024b50281ac8024080003d08002f9060f8501b20801d0900cc80812c93b51801600801fe703a6388054084d8fd00024080061ee04c000e2aa5b8002217430c000c10872c002005b12400fc08004bd8340ec806cbd94dc01a403c34401b608103c300165880720c0eec5000004802e02dca80030084e0c700013880780802d1d00724880422b2cb400180801d3f065de4804201c3b00060080646701743080840800ddb09b0b8807a0805435000844801c3e9cdc000c23ae1c02480849cdb000044826408002a502a40480400800859011a0c80300801c330f665480260862b310000a08070b81c40000808092d5001450800a5dd82400c201a668013e080047f004f348048,
  0x84956d00008c801c0811e8700063c80180917b7b0000248012080013900d890800208100a500532c801e080ac39000710801e09ca9c001610747800620859d0b0000c480420800e35097c00816c082e1810000d88012080e0710004ec8018080035f030fcc806208000d3acd650804608006170046ec803c08000a30a0c2c80141392ac00600801ac9000a5480ae0a9168003408004c1780ba0805005e7c0002803a7d0006e02d2ec00ee06e298001e031b0c00380308740072080098503ecc88034080232f002640803809691000a21d2d14004c080159111ad4480b6034f58016008000295c1fa882b408384430003a08040080011908001af045661005608008232c93b48046042ee8005411bf80007801c05000d408010af014f788022133ca40054080ae0500015c8014082ece500056c802e1cd0e8006c080001d08bda0818e21f32c011208056d5000ba080380800257d6b1908016,
  0x80d0c1002f7c8018080065b064d4c806c086140500003c800c06e82c004208009d900ec88818808021dd020af8828868f84800c0210ef802e21a3bfc006a08079d9000420801e080a7930016ec803608057e5000d3880720839ab1000084801e080008b06aae88002081d8a5000e6c803a03672000d4080863f00f81880d008005f30f68e8804e080033b9656f4800e267860001c025188004e278cc4009e026470000a081da7d00096c8066080c3650004b080200803f3702a230801c080023305bab8805a08005650dd43c800e0813df9000458806a08637cf0001a48036c7b1c8000e0928cc011a083f8dd000118800a1a4ce4001e080006b1042f880720800727096ffc805a08591c500003080e0080a6cd0006b080780800c73117c808010081b9110016e0806c2641c8002408003e51c4c4081b02bc320012208023f30047a4822006ce7c006e08002a5005a80804c0805deb0162d882b20802e33004fec8104,
  0x8009850452cc80900840ee900016c80720810a8f0002208048c8d7f000a88c2480020408030d70031188204085930001c08162490000a880900800ad900265881a008459a300003880d20800be9008164800c08007276077b480040800281039354801e8bb1f80018080a6030001f880180718c800080fcaa8000c0802f0b001fd08034080051b00343880060800eed02010c8050cf0a94001c429ef4006005bd64001a01b530005eca8dbc00440801eef00377c803a089840500007880840e4f9000060504fc001808010c1002ba4805abdd860005a080229f077454808a1c60380138258c18005008033d303c6288208083a48005604c60c00fa08005cbc7597880e008006bb08d328804e08104bf0001048046081c6930011d080da0802fdd00055c8018022abc0016080062b01062080140800925001d7880063339ac00040800599029664801a0800959735230803a,
  0x91660f000020801806f1f0000c19c2c800180801633003038808406ee6001d40800a7b009e6880e2080b5010001d48074788c8c0048081946900043c800c03739c002e0802185014b688012178fbc00a408046c7007c9480520d67e8000808019c70a33e8801c0807d09000c3080080801cb705312080040803c650098b8800c0a4e800062080da9f00758c803a3124c8005a0803821000ce4811a080018573b660809e08000b322ec148270bb8c5c00780805617000df481f00805a9500279c80025027f0001e08042e3000a9c801e080276d000868803a080027701b51c80443732f402fe01da00014008006fba2868080040ca7e800d80801e49004cf8801201cdc400960afcc8000c0800af10f70e0809208000ef03500c80be0802beb0c0e40804e03fd8c01b249984001c011a6c0002a08005774ef9cc800c0454a400088c965400167a8068001a,
  0x8018b30143dc8096080101f31bdc88084176880003c080107302b818806c080069d005970802a08003595886e4801e0800551004920807891e150003ebb0324001c032604001e353040003e08006fb02e484808a772db00066080321d001f9c81b482eec40024080649f006354809c0800097192c24801408005c90049ac80e808177df00045c800808003554faac4800a080006508001a5398be1039008154002ba034184002a697d08000c5121e0001201dabc001c0800949001e3c801e0803a670421f880e00843097000148805a0812f77000764809a3008a0005c08042c500156880585c58480090184de80006080006709a974806e01ea30003602af64007e08007790087b88004032ac0004e0a9164008a942ab0003c0806e7b003e8880b621bd440058126f0c00f61de530043208004cd4ecf54807e05d7b00014080121d02db088054,
  0x800d2b317acc80263c7a78004c0801d87042120804e176544002010ebb40024080815f004754809a2ffd4800560427ac02500801aab00bc7c802a080017516e22880680604b803760800cf7189ef480380801aff00215c806608197330004908120080147500f41080faa58ebc0032db8af8000a080f69b002274802608006ad266fa8800418a530001a01f72c000c08002a500ce5480343462540014096fb8300002c801002de0401860bfc28003e08002bd00727480360c70000088052170004e5fa234000c08040f90017348036066330000e10553c000c08016b500e1dc8012080ce65000fe880100805107000378805a080011905ddec80c608907210000a8815c2a1b6001080951255000030801e01fa64033878385c01620804f670009a080820811e1500086480381df84c000c0c2b3c001602593800022bad8c00b8,
  0x8a2f470000a88038080db8008e609ccc00aa023788013c0827d6d000060800c0800e9b0025f8803c0803c430020d0800c94e078001208010af005514800209c6e67000010806017a3d000d20800a1f41db0c8108057e7404900801a8703f084802a084ff9d000318801a1cc984000c3df16c00b8182fac007e0800301069e10805415e088004247c8a4004443d0d4006425983c006e0804729003f688060080c85700051880040800251049410800205f38400b423954c003419d0dc007408046b10014e480d60801edd0b695880840801e8f000de0808c0a9b3800180803701002ca880422d8c9c00040802e7f000b34831a080397901440881a4033cb000fa02057400a8080185503f0fc802008091d90009dc8102026f9800ae08023ad002674803a19c6f800560803a0300229480dc08021d7000bac8036080042d673a88800c08041350005708006,
  0x806ca1002ea48138080772d000ad4801a08e2db7000010802408000df08004e101c0b90030037108008a5a7bac01129073500126080cee30014c4815e0800cb300e0788018094237b000038800c0804e1702bd6080b80800ad9002b50801823c4c000300807aa50049208008052090002453f068004601dd0c018008039af01d94c80cc08175e10001d482ee0801c09001f08802a080359902867480b008020b9053df48012080f445002470800619e8fc006c0800e4b0da6b480a80804c7f0227a480720800a610db6b8801008004270424c8800c080acf9008b208062080011569008c84542f865c003c08161230002c4800c20fdb400320801f7504970080040802b690030d880321f6c6400e20276f0013a089de7300004c80180800c6d4752bc800a08007c9002448801402b21000520800be10d00d4800209c5adb000008805808c86e900007880d2080183500774c80680892cb3000044809c080a0e5000c9480222881080078,
  0x811a950017e0802e7cfddc00900803631003414800608000ad08001151bd339004a07516c00be080010d080018d030c4900380341a800a6080016700c59480363f83a00050080015b51dc00807c082d5530002e880600800f6700d8a8804e1864bc002a08054530002b880720cd2cc001a05d9400082080959f001014807e08004eb12f8408044080026b026018808e0804e4f0004ec81e802acdc002857ce4c00842c8cec000e9bbd68001208e7d9300003480960801d390ac6b88058912be8000e080599f01977480d608006d308adb0827806f860005821ad10004236749400860282a00060085b8c50001a080fa2104ec01ee0800283029570807008011ef128a908020242dd00048081f7f3000da0801c0651480074080b3e300ad00800a08005570f2ed480200801c45001f5480945eb45c00a21278c0002a0802abb00096c82a88b4b64012cde1b640148,
  0x891d80242080475d0007dc80a808003775ad9e48016080010dcc81d8809808012af0067288010044e080014080026b34c9c080ae080178d0011a480540807b5f00020c802a08017ff003548800a06b4cc0032031e70000a0806b2700210c805a08000bf3c115880020800a6100712480060801307009cc880ca080011b249f3c802a0888c790000908038080b1650013c080340802ea304fb7880300811791004db880365a8f64000808016cf002bac803c080009708004fd04660500e40ee70c046608047b10008d08224080d0e70055e8815001f3b800460806fa300491480020800e5701542880a0081466b000258800c0808df50011a080448f68a8002a080045d01c8d48070816cfc001e0801b250802388006212ab4003c08008db003ffc805005b1440016080787700058880382079080046a95624002c6c737c01f20800035080004fbab4e1015c082860f00006880a20801f0f019eec80160803235000c78803e0293bc028e,
  0x4bb874001e02bea8000c08014bd0077a080067ba824002a4fa100003203eef4002a387c680016080ba2b00032480867cf450000cd37e5800300802d1f007598820a04b4c402be0b20845000008800a0801b9100108c83ae080b1f1000288800e117424001608003ad67e030803c08014e700e8f880200acac8000a06a164005a0806c910030308020121db000300452f0001e8644dc004e080f8e7006568802a05944c002e08014a1096a08805408082bd000300801e0800aab0963cc804805691c0050080063d0192dc80284f25640054080047f5d0e3480060832bb50006308036144da4001e08005650cd5a8801a080015d080025f0be93d005a03a90000821aea4c00120816d350006488060080079f00cf18801808028d501ff088024081402f000360803808024290a0bb081080800a9300b2608022719eec00c80beef40082080157d0113588408,
  0x80142f001044806808045ad000a34804208ad41300003880ea0803b9f00dbd4813c0800be9a78044801e0818da5000120844c05a7e8001005c718000e045cc4001601f4a00002080013d0183dc8006080b8f70035508072025874004208153a700104882a01ad3f8002808000d302f5f88018113e680024090ba0001e080078d003d2c802a080195100d470817408010bb0534d8802c0800cbb044b90800a9b31cc002c09110c001c08007550349a480181526f40042081b2710001688032080004310c1248036081101d00017880240a762000ac0803c9704c758805a0fd1340008771e74005e080028105cf88805a48818400065d1308002c086364f0000b080300823c6f0000d08292085e23d0000b4805c0d063c020e0800b470543488264080036d00ed3080080850bdf00008080060491b4005e0800b6f03c0d8809008003b927baa881b808027a7014278802a2e12640010,
  0x80cd970020f080060800dc700e5fc80340809b9500288c8012093798002008004eb04b7a8804008005d1061548809c08496670003c0802ab621c400240800af30a2144801e08038d500e478804a08010f1001cf4801008179db0003b480c003edb40002b7d5b000160810a0f0003548012080028100ca208002080132d000d9c802e081dfed000780802a080029530e4848008080040f08823480520801cb500d66880a8032e38001e08001b702a8dc8020080018d080031301fbf50006080033b005de0808e2773740066080263b0017b8801208002512349fc8054080184d000c84806008007571f59b4803648dbc0031208c24400500801a030033f4809608025970e94d080460809e6f005d0c82be08b5427000018800627830400600800e7d02415c80560804d1b00efb080be03d98c00c60952c800c001c72800304d506800025f3d04001e0ee7c8000c08013690024b080247bf11800240801bc500ae808022,
  0x3203400080800137080040900bd75007032d9840002080038b014ec08022035c34001e0800a630552c080242a6ee800e606a81c000a080017b01093880368b0df4014c033d240046963d68002c0806e89002a50808208000bf080025101abed0032041f48000a08013692e6a048222080024b0e2b3084e20803bff000a3c806603eba0000a08003f5025f8c8020099aa0b00001c804208052bb003908806c04117000041d9c880012080003508004a304ac05000e0800d210bed1880eea95ec4003022bec400180800eef00366c80320883e80154080c5950009308012080116911c784800c0800449023cdc80080802c93008524801e070d48007603da7c002607f810002a5983b4008a0469e802dc3be930048687ebac002874cfdc0006084a10b000108805401f980009c3101b80018080045500d158804a082f7310000d4805212f4200008,
  0x8001eb008e50803c0deb58001a36f53c001008326cf00027c80e4030c2400445461f4000c1044640066081278500049080be0964d4044a080092322d4c080427bd764010409b76400b8080276b0e3f04801408087bb003404808a3c66f8004e2bbdcc000608004b100a660801e02e97c01c608000b5080021d135d3900020986fc0046affb180002079dd4015a052a7000025588cc00522770380020085c2d9000038804c01f590003e1a867c007608008f51fe25882de08018c7192a24826a1dcc68001c08003fd015360800c08012730068e88012080085d00c9cc8066022cc8000c02ad80004202268c0014081d35100062c8036b6fc980058080016f08002e3023e990078080009d17eb788044080006d1d95c080220800a7500294c8128272324019208041bd002b2880a8a63178012602374c001271e298000a,
  0x11b8d0007c7fbc4800200c5e18001c08013371b77a08042082e259000054802608d0b003ca080e2bb00786c80b6c55310008a08010c10186bc82ee2712a0008a0632cc0046021fc00078213090006608f2bc000c08017d5093ad48006080028d3a5de0801408033350048f8801c080009705868080242a82c8009208298cd000154801e08005773a0a98805e399b4c003c5662a4000608023f3000ca8800e05f02c0004082174500069c808608000fb02cea8808a084aefd00006480360800a9300d388801002a46804e608092d7001b848038096455700001480640800e57005fdc800c08003731a235c801e207f90000808006a1021f208070080030102da80806e07e494004811ae9c02620804955000930801a098750d00001480300226c40042067898001213a9a400340872ac004a085faa7000058807c08011ab152fa0811a0852f6d0000cc804e,
  0x80042d093c84800c08002f915417c8062080137b08f3c08048080cb3b000eb0809a606aec0018303f6c00fe080016100bff080941000025068178805c3f1fd0000c082e0bb0000f881aa080303b000f8c822808023bf0063f480d033570c004854ce04006c08000a701f0a4809e8047d000fc37e8a800400801297026e988042080064701e654c04a0800167033f20803a1e888c000808000c508000e90f8b2500ca080bc99000228800897f01800300800ad900252880460f83c400780803b71000b1c805408034450339fc83980ea3dc00f00800e95025f7c83040802ba5026c04800e0806fcd00f100800601c7440010080536302dd5c80120806d00018080004308000e5159d81006003f3c000060800161146c4c8086080049d0066c8805208022870034bc80300801021006d14802a08040bd002fd0804e099ec2b00000c800e081370f0009f880060802267004e74800a08002a1005ec88006080015b01dbec801a08182830002088054,
  0xc990dc00f40bd0cc008cb1fe84013e08243a30002d880308362d80054080621701fb4080181bf0700036094f52b00001c801c08002dddd63648018bea46c00060daf700036080670300e01c8266080a82b0024288060080774b007e28800a08006ad015534806c08e98c0042080017f053c588098080019108002a101d6c9008222653c00b6080013706b72881d4083e5d30002808192080018508002c506fd6501c808c27650000948010080b0530001ec801e01a7f000180801c99016740803c0803c850011b880060814cc900027c8054585144008607806802220801ca303da3c809c32e99c00b4080094d0039a4802208004ff0a7be080d8b367f0006804a2a0002a080058106269c801608039e5003360801e05217c00b4080083300942c800c0860d9f00018c80420800d4f20f3a0803650598c0014080770300025480420800aed00552881a80800259176fe8825234580400320926199000010800a,
  0x800337190e08801e081070b0014e4801846949c00c4080195b005a9c808c0849fab0000ac81bc05c50c02dc0241dc023a0804fff0187d8802202034c000c081a7470000b4803c08000d314319c80300809a57004cec8018db113400780800edb004a1c801e08002dd009378809209b3a402b804f354002e076098000c0801d7100174080120897a3900003c8026139810000408011631f5858807e18e10c000e0f9430002868232000060804ab103ff3c800208000a319ebf08028080038b005280803c08002696179e880180805dad0002e8801808005d106bad8805a2550fc00244c2f3c000e084445900013080183dfba0001c08004a900e0888018080046303ead880380803dc9009cb8801e08033a306ff0480340801f9d02307c826408002831d2e548092080b501000fc881660800d3f0019d4815801abc4000a08005c9052098809ebd5fec006608000470a6de08030523f00001e,
  0x8000e50129a88014230870005260cc840006080a53b000420800e06d9dc001208010e70123e0805e0637d4006e5edd68013ecfde0403c00805fe3000b74821008002930305d480303415e4001608000e3080010d25c921000e04640c00060c7538012408724b70001b08002081810d00011c80ee080109d001230800c080cfcd0008b8800603582c006c080681101860c80063ebf68004e080312700a224802608006d98c492080eacba9140006080010723d5c080b87fa13000780828ad50002a080122d98c40026053cf003be080310900267c81040d98a402ca28f55800420800287080037301c15500040dce3c0038089bea500001c80229cbcb8000c080045501d70080240800035297e58c01e080019906f0cc8072022d88000e03074c00182915fc001002a4ec005a8f8668001a652ff4013008076b5002eec800608059570006788068,
  0x943d54001e070678005a01d2ac008e1300c801dc0824305000230808401fd680106080059f2a6b6480540803217020cf4801a0802b8d0644c0802809069000545701f800741339a001960bbecc02121f85b000fa080130d11879480c8080187101160c803c52eb6c007023358c0006080305506256880600800a1f014328806208bbb550000ac80880d3e5400780800c5b036684802c024794003a88b738000c09c3c0006008012bf030900803628d60400200801d210068cc801e08085a50024e880ea3a490c004208010c9013fc08012143a940082052b18001408331db000170804e08001b117c10481421b2250014c0803139005828846608026ad09a77c80081e91040052083e353000168800c0800359b639a0806227a72c008e08005170984c0815c08002832bebe8801e08003050bacfc8110080026501e29c800c080f0d90055c4802e,
  0x8009230034b880300801c3d000fc8800c08337870004c0800c0a5ca410000088040080042d0177d8802008031ed00fed8803c080007f080020b046cd100d00802f05002190801a08031ff00c4fc8010080031d2e881c803208055b101f4c8808208152950001a481ca366e00025e081624f0001dc807c01bffc0020031f9c000c0810d810031fc80c608f408012009e7637000008825e0802a73001bac807c9b7534001a0802eb100fec0800a08beb4006c08000c708001df1c9d350044080b8d5001cfc80121052d800220d326c001266d8c00036080006d02f5ec801e0800959004cc880120800af1713f1c802a0838a190004208044d4d3f80012055d5c007608001eb01f398807e08040f7005724800608100a5001680804e0a5da4005a080fd2b00513081281d116003dc0845c470000a8803808016d3007b288004080008b08000a7209af10030080b449004fb08048080269f028d408032ab2dbc00340c4c1400121874d0006e,
  0x5a08000c0080032900a6008012752774000a0802b3d0012188020086a6b10001488058080ec6900055880060d64f4000cd3c7dc0068093e5c001008036ad000b048086082ea150007e880280f6558000608004d5087c6c8048080562300113480780636240014324004003408280ab00024c800e041ed0000a08314fb000204806601aa9000360805e9f017ed4801e080155f023ce881025616cc004e080011517c028800c08024cd0e0a908078081400b000900801a0804c9300072480f08756bc00c007b41c00b81c6e3c01a4878b140558d2aaf4003c08000d3499f5c806e080b6b10099d08010b0145000020804291004a74804e0803a1500103080222cd0240006049c2000660856ec005c22d02c01001d0124000c0804229001af48020080094f1a5c948052a42ce000140803acd00071880a808145cf0009f8804cc59790002c,
  0x8c218f00003480525d9de001fa0801f970060f480ee02a090005c2ca6c8008a6a33c40022080069d035b80805a454f14000803aad4035435ef5401360831c51000288800c0801051004c50801a03d7d4007c0802ce9013b2480600803d19006c848012080002b05dd80802a081c9af0001a4802c08003a91565cc80d008073c1004b24805008007ed0020d48066b98e380018030128002e080074b84d9d4802c335524031c308b14000e0d61300010024f300054080132d005628801a01d554002842c42c0054080543b0303e4817c080037704794480600803ee100039480d29cd1c0011847f0700036080074f003bf48018049bfc004208004552f22f080c2080122317a364804608025cd0157e0801202b9bc000801e11c000c02bbec00dcc984840030023e440020080ecad0002e481e008011830021ac842c05bdbc0252,
  0x19827000020812d9100044c80164eae60000808020c50014f0801834ade0002408dafef000028803c032960001227967c00540800c6d89c1ec802808025ab00456c806c1c652401880807381003574808209f40800ce4d10dc00ba2342c8027008009ad56cc1880161e25440008081195f00074c80520801c4b0035e880120800f7f213b4c80ce10860802340803ff10009a08066080032bd265a4816c08000a3080015102b135007e08000350800445184201001e05fc94002a16d970000c08118db0006488006080009dc27a2c802c082c3bf00023c80460244f8009e08010c9001b4c806c080021dcf493c814e1d40180114c70a100188080110b125f80811e080098f00681c80e608653db000098803608001f72ba9fc801c08000490379748108080040700d4f4802c0856dc0106080e72f00456080441559480048080793f00a438801208006f702080c8042d5e5a0001c0800355188bc88032,
  0x800c6d34b2288014081e1f30000a0806c080003d17a7a880040800fad00138080800e4e80003c080f35f0002a880160802f2700435c8008093d9ab0000148048080d7b10001dc80d0080010d590c0480de083c30b0004208192241d7c004e081afe30017a080a8080e2fd0006908014071cc800180800b6f002f4880280ef1480038080006508006f1050de9003005eb980006080d94300037c8090091e60100004c800a04d298001e0800c7703759c802008033a100283c80d208000e59e3798814402881000220802a5f081924802c03cea4000608001f700e488800c08004810158b0805e080047f00858c80e6d79938010e081526300022c81d2190848008c084773b000230810c0804bad0012a88066080a001000f3c8032081bfa1000578800c2acf5000fa04ee04003e021880003a0801d09025a34801a2674280028080134f0183d8806808029ab00efa880e80800b93007ab882880848d9f00013880d8075f18012c,
  0xd5e50018c08004c11441b8804610f9ec003c218cc4019e07efa805040800833002370801210d40c000e08001f333d210800a080131904e1d48050da5aec005806b51400060661800006027e640054080091d256e9c807424f2e40060080046901f57c800a0555f000fe03e30c001008000b549247480145929b4006c36f43c01685d3b54001e038b28003c1ec0b0000c0802cdb001ce8810808172d50003b880dc13545000bc080ab05000c3880ee0800949014ab480cc12df74000801dc84016e0388b800ca08000d308001850323ad003c0801de10099848116084e6a9000380825e0801021006f348112038b2000140b2a18000a08dda4005a080fc79001bf08014026df8002e0841c6b00006c809cbd7b6c001e3612a80014080050b01ba30801e08751400283ad25c020a3d785003b4,
  0x80083f063d04807008003a910aacc82c0cd4edc00120800517286df08034084e580014087163500002083480600d0000a0a834bd00000c80620b0af8003c44420000600800427003640801002b0e000320830f410000d4803c157b7c00062ff82800780800b990067e8805e2f421c009eb8d41000100801fff0030308036298b8400262fb4a8001c082705f0000c080201fb800008e08088cf0020348024082dd8b000a448104080cabb0001ac80b80f590401aa08017e903f2708384b1d30801040ca9c0005e08006b9008b14807a0c7810010008000350c23d0806e0f4bdc001e0801543053e5880180e10f800401200a80020020e18006c0800463025e7080ea0804db30141ec8016993ab0001208071f5000d44800803d41400040a0df400c2082069b0017308006080c101000694800a080028708002a101911100365ed99400aa,
  0x80e66300110480ce79150000e852cbf004da080022d080057700689500420800641004458801e08081df0003548006080035f05d33081b808009eb00e440800408122f900127880360d5654003e19e6b00010080136d0548d0802008093b500035080ee080009d14dda4800813d3ec0048080008b08001eb15b8dd001e08017d51bcf38803c3db44000300800a7b007ea0801e037ae40016080d9a5000168805c0800a5706e5c0806c358b5800180804e67007318806008000e3044e5880842332d0001e56d0440286141af80002021afc0138bdf5d40148080205f0329c4813a01e830000a081424300078c803c08047390015e48042827b200030080016f06bdc080c804b67000220800bcf07c32c801208004d515aba8804e3cf20400060802717000720827619515c001a08002bd159280801e1080740016080b1e5002178801465fc30002e0801cf302957480020800175024310804e,
  0x8021d70081f080142602180022080017f341c1c807408001150e07d48036080afbb00031082e8080997d000b008100080097701830080420834c6d0004d4809c08030910022ec802601ef0800340801115000ff08008080076d004e80801608010930012fc801211925000ec01b4d8001c049fe00026082cd1300067c801e080838f0091288004243090002c653528002208000ad08000fb06dfa5005c08eace900002c8036084bbdd0002f0809a08007ed008d3c806e0c374001240800c41046158813ac166240054080078b06ee94833c0800ffb00bc848384440e6c001c0a0bff100000c800e084c1c5000088801602c3640018080011b1773b4802008012cd002a44800a080017509eef8800e03216400a6269fd0002c5b7428004c08000d3085980c00c08116800302d9d08005408004c70d75e08008080059f045d70807801d020004c0e04a80006080002b080010f16485d004a080006109231881c6,
  0xbb029c0026020ec00004080848b005ec8800c696a20002408036530007f88018044e3800865590dc000a0801931019a588002040d4400163ac9080012083de6100012c801208022390b5350803c08033b9000e2880380a168c900000880180933b801440801edd0031308328a060e0002a08b56db00009c808409eff4700000c800808511550003a480e289c6d0007e0800c2503446480503cb6ec000a08001012193c081040801e8f000d58805a0778f4020208025cf05310081ce080080f030264802a0800239033f308026b733c4001e0497c8001288d8f40022080018d01ff20803e96460c0060020c74001e0806ef30050c8808208002410a1c34800811cedc00c4080016708002a100b4cd00ae08008053f4650835608056150003bc809601d6d800340805d31000270801e08cfb17000054801a08029bf005000803011db2000340800a1f3ad1a88030080e0030032588024,
  0x801835030538804208013430010348058166c440026081edfd0000c880120801c09003e5c80100820335000084800e080998500d1f8800c080046901cac0801c7ed1b8001e082d11f0002dc80140cc1fc000c0800a310373fc800a08070ab000d98804a080d82500329c80120802bf3015bc0808402fc78027a08001d32b36a481ee08019cf0020d88520080658f001038802c08008c3003c70802408006a31f7fa880108ec5d8000c75f8d0001ea9c7c4004408e2dad00001480160801d99004aa0801a5f20fc0060081d41f0018a4800a295008006e080819b0030f4802e044160002a08006bb0095f48026593080002208010bb513ad4801e080026b008d00801a025a6c00782c7d9c006c08014e3002f74809a080c437000750824212e42c05d00805ddd0007c48052080283d06de488030080326f001f388042080388f000444805a08007d3035eb0805a080405d00507c80080c47013000004804207bd28008e,
  0xcf13e0001e080008b126204802614cee8000c080abd30049c08004080010100fdf880741e2170008a1d0aa4001008001cf03a3ec8024080246706075c8084ddd0e402900802fb300318484da0802cb301b5f8801608063c501314c803002e3740072085c4f50001f8806c14ecb0001406ad68000c0800337080052900467100280eb9e000360aea1400d408013930028b4803a0800bc33b5cc88002080c311000d0c802808018d7001f2c8084080291101f53c800812c9c400221c6f0800380804c55003ea880180800199080020b0675090072080046308006a1003ba50010086ceb100009c8018160b24002c082297900016483fa080079d001d88803ca8ec1004140812adf000378803006e8c800060a3664700000c80140802a8b011d04802e0898bfd000048800e080396b06ea34801608002cf03c4b080540800b032d9378801a0801387373dcc8022080074b0077d080bc08010fd010c88807e080730d002f3c807e7454600054,
  0x80017f0810f88006b7344c006008000bf080037302b1d50178080e6ab0014dc80140801795008f5c800c08026b3003344808e6ce4f0003008013870097b080140a0a0d700000880121c208c00ac08088d30044dc8026cfbd4000300377600022099a135000024801e084256b00006080a20b47d406d422a6cc00a00836bc900036c800c27d80c004e080d21700228080062d612c001e305a78005c080008b03778080300818427000e20800c080108700bb5880048c7f00001a0800fe9001f04805a080317f061558800a06714c00360800dcd5c2b488038082077d0003e880400800acf10bd68801e721bfc00060800df3001c20802a080092b001d048008104474003a0289680002050a8c009438f49c0084090bdc000e01c5f8003602e2bc000a0800059207a98803208070270065ec80420f2d1000420806f9b00157c805433b1140006080030504f85880dc,
  0x5497e800ca038e5c0132127e60005c080977f000f58800c08001c1014030801c2df22800384279280010080387d015648812841895802fac65dec0132080b951003da080f0718c40007c08d9c730000488014084ef0d0001a0802e453dd40018080017f01ea5c801e03bd480096081520b0000fc803e0800137174950810209f58c0016a16b80000608010c100a79480020d74700010080049d0033f08056148294016c0800e17033e9481b208006bb00d4c8801e08001afd7a9348034080cca3005004803626896800a419a450003a08001330317f4800c163d7c001212eb20002c0811c0f0017c880b20803d3300276c800c05b6140114c9f5f404b0080055d0693fc8048080327b0009b48002080052f0f4610801c080013308004ff00f889000808004430474c8800a0802fc3005e748008054bbc002a080113900d390806c18a7980006080f9770007cc8012,
  0x51a140042184758007e2e6284003608084f10088b080b0137750004201b92c002a0800b0385c62880be2d7b3c005a04312802b80805a9d02ef38803c823ce0005008033ad004ac08036080004703af3c80160b4a680008bb95c8001e333dac00420800d1f143888801808076690004e8800c08260090001d0830c08008ef016ca8822c08000df02ca6080140800a63003bd8801208000e3173c7480a24ee530008e11073c006e120068001c8c87a0005408000614e79c880260219640016042e400092080300d085bc48040080b2ff00027c804e270480010a8819d402be0810003001c70800c9183f8001003f1f800660800fef000f3c80360800dbd02bc808018025ef0005a11e884019e0919e000300803775000f008002031b340024080348b00533c80280802327001584801a42a7300040130590002c,
  0x800e75002e8c80da5c7290017a08025f901f88c81bc270e8c051c0801da50007e4808a0850daf000038800a02a084005c196004000a67a778008c0809e3b0004608004298b480008042878001c080ff8f004290806606a56c001e0abd68000c081a00500033080260807993006dcc80821bf060004e0800dc9003354800e081a7e50014f8800a030bac000608001753b4d68801e08000b30211ec80540800a610fc4ec8018080023900e25c807e0c649800421175c40032022970005a02cbb401b6080090701889082680806fa300042082ae6baae40016326e98007a08132650015c480100941a2100003c803208000610669e0801c080085103d6c8802a0673a4004801d544003e02060800600804e7900647880121c8664000405a8dc004e77da80002c08008dd001a98804c03705000900800ffd0cdc50822a161f440040,
  0x7301e8003808004a9017ff880360800e2f01f33c8094080028708003e50245f500542cd65400601951a4006e3c83e0000c06f1b8004e088ad2b00006480780801a5100215c800c06cbb400280802d0700797480a80805437000564802a08000e51913d08012080023903bfc4802c0845a0f0000a480dc09edd0300000c803208285c1000928865208000610800161064eb5003e080029500767880600a9cb8004ec7a9a4002e08001751ca280801a0800c310d50ac800c20836400f602fe78001682f2e4002008a4b970000d48016080015b01af708024082a6d70001688014080eb9d000140804836ce3000344aa108002c080059307291080040414a80008080006508000fb367bf900186f3598000608010f10012d480360800c730e4cb0803004c3f0001e080e67500110c80485545ac009408002cf008d6c8042072bb800562c1a7c0006380ae00070080032b00ffc080020217ac001c,
  0x800e8f0933b48008081a3cb00082480040cc8c4002008003970042d4800414708401260802881001c80807803c150000808003a98b7180803601acb4003a1832a0004e10d2a402780800071080050904cf25017405749400220800eef1849c8803c05ee3000240ce98800300806f1100ac3880320800dfd15b494802e69e4d8000c0824731000ff0807202d9b400240807277007c7480080815bed0006ec806a731ee0006c33d18800e408005cbd041c0800e080187f01afb4806008002bd02c114802208002d70b1d2080362dde0c0128080bb1f001c9483520802501079bc0801e0bedc4001a0803b9b03043080460801c9900120c801e029ce8000e080b66300223480541bffc4005e083aa0b0000488006430e0c0048084a67500003c80440800347068a1c843c0809ca30009cc80da027ad800400810efb004698801a08018b9079c348048048ca4002a088660001c,
  0x800f17001dc4805405ccdc000608002d708003f10054d900960e16cc00ae080018d2c1540801e08035a105c34c804e09a188001e02c0f40012081429f000f7880440800515004f0080709796e0004e086306b0000cc806695e18800080800eed002428800408007cf2c8860807e08008278d72e480a4a97b3c012001e35c007c3ea9e400f8080092533d3cc81c8080069d009dc4804008cfa1500005480b4080298f00444c803e0e8fc00258080343701d170813608f784003008049e5006d8c804e0c2088000e08024670014a4800a080074f029e088030cb8b18005c036da0003a3fbb440042028ea8002c07eaf000a00843691000390800608004814525bc803e0800a990158d8800a080307d012c3c80200ee81c006c080356f00517c80528fc058057808001df08003fb0109d9003c09be0530000108064188bf8000c0800407004710801211a65400260823c0000a,
  0x8010930030bc801c080003d08000432fdbf500c608000350800061078f9100cc194bf80012080422f00c77480020245f0005a732a0c006c0803ec3008c8c8046080009517d3d880126d008c001a28cf40000a080f3c100086481020a7ce80078099b2800200807a230055e880401e68e802841f04b003dc084fc1f00025880e0baf59800068e4aa4000a1e304800cc08000e503c0c0803c09424800180294d80020288728007c0800cbb0fcf60801a08018d900aa14803008000d30de2d480163f6ba000e408012cd0a15388014080078d016010802e03ae0c000e87ace8000408b99630000908038080119b042940809605c27c002e09e0b801dc080028170d000835408229670002c8828815362800de03546400160a5a20000e08871d900014c800c04658c002a08005812eca78802a080def100278c802e023118007a080074f674b4c801c,
  0x2fe980000601e9cc00066b94a8006808016f9001fe8802e119d3c00baa28f2800620ca1493000004807008018eb00dc8c83a413370c000c082889b00019c8028080069d00357c8042080015d3551108014080016100b338801c08071cb000f90801e08007cf00255c8018083073d00005480068a3588006e0823e2700073c8018080a6cd00040c802e19c11000021240e4009a080753b003d38801270fe3c01226364d0037608020110230ac803e0a3ef800040800fd3000f60802408006410c4ab8804a55a3bc007e0abb0800160622a400080803fbf0122b4801c08008dd0067a4801a080017b013960801008001f704dd00807a080b3e10004ac808e0523b001d008011a7053d50802a080018d9b7b8480467f305000c2080050901d0d4805e0800265d6eab080d451303800180800f171033e8807e0817a130020e482ee08237c50002808004081a7fd0000d88038080116300a708802a,
  0x1feba80046097c96b00000c809e0800737002300810ca42cc800a44e992001900b028000080806571003250808a080015b08001bb030395002e080078d02f700809e08006230317848154146a9c0318080337f083d3c80a4082f14f0001dc80047f4cf4000809e532d000014804e24a730002ed20f840026080044303b9388058080564b000528806c0794400114080017f011a18800e26e244001006827401bc08187f700039c800e08052c3002a3880603a73c800042be6000026772acc002a11fc2000b408007c90029988078071f0801140800409043fa08070080013908002dd01a4010140080089b00c58080940302b8003201c39c000c0fc454003c080077912a6248012080b6ef00274080160800511021534801805259c0032080311900458083dc2b76280030080051b0133f8805c082b8dd000430802408afb8002a0983b400960800445176a388034,
  0x827857000c74806408000674b0174805c10a98c008293aa5800300a5108001808084ef0021d880085f5208030632e7e405a60849e0000c0347680076069744000c8043540020081136b00160c804c102c3c003608013d9000c00809608066f500183c800608000a30800115161959009e02bc4c001608120830005a0802c9280a80058156e28008008009ebc96698800a18aac40044080dff300011c802e08007ed0052e08038448a90001c5e19e8001808d6c5b0000188012100004f20286c800808052c90004fc805e0801e2f07cf688114080eb81006870802a080637700cc24815e0800e590fda20800a08016bd00990c8278080082908ea8c827c0800a6301ff9c833010f01c0006080046910236880180806409023918801c035cd0000c08000252416f88024070e9000081b7660004001e7e000a203b0ac00d2080cc0d0005e880b43746d00044,
  0x19f6801b00800125039d08806203cbfc004e1a9488001c0804963000c00806e080325d00050c86ae08007ed009638801681c84c001e06cde0004a1aed3c005808001b101a4cc80089019c4001608068110073e0801a03160c002a080095fb4e5d880640801091002850800e0801aff017f2c802808030010a06bc80ba08000c7809c108030080024b3144908042080052f004c148042290928000219d47c001c080011b0894cc80d4080480100faac80340803db500114c803c080028d7d8f2c80420800167092400821c080085d007788808a60d1ac068a03d6e0006244c6cc001208002b302bfd880400800cb9001de8803ebd74cc00464ce27000080800dbd2a41e0802a05bd8c00120802dc709b8b88006a10ee400340802185000a8c8002080013701f150804602220c0042080009708000fb0224a1003e04110400460802077008b38800808003a906a768807c0800053066ff0801a,
  0x8005ad05a3c0802a0803f8b0112a480380803cf1006db480600806fd700c4348012804368003c088dfc5000020801608000ad12ce94802c055354005e0800c2f008460801e080850900b0dc801a0800acf0f5ad0805a080035f0082048022134238004203ffb400202d4bdc005a0802719000c80810808000e34b2ef08012080d2a7001d5c80880650ac011003712c000c0801087000ee4800c081c8af0000ec802808026dd0e2d648026105af0003a08043bd00407480860802c930230b0807608000ef105a7481340800805002fe483b8039b4c00aa080268f035be880100b02c80002080c23f000514806403bd6c002a08003fb1ef378806e0800bf5012cbc802a08023c9006268805a08e4f5500005c800608050b700165880a2245854000a0e47b0001208002c5036f9c805c080075101e1ac800a080144d03384080aa1d9d94003408003d7006e1c800608062db0006188036080724300356480380d36940052,
  0x72e22400060800aa946c03080660801ec70324ac80422e02a000cc04a0a80114d5082001dade1bdc009408a65d300003c80300f228c0020080031302eb1c800a2251500084080223100c40880083ea8780004b3acf0000ec3c8a40088080036d072f848030080bd95003c6c803e72e8e8002e04815c02f60af5e0025c0803145000a38824e024d04005a078548002a080a91b00674c803a302310000ccb7fd800240804a5d02f85080e405ef980014080078b01c900800c08011ab012868801c08002b300fab08006080e66f0009548036080078d005478801a080122b07e5fc803a0803d3f027db08084081975f000138802608002cf7deedc80a608006170fff9080180800a9f1a3ac0801a090a0dd00002c80602f450c00180eed0c00784560a4000a0e0dd801aa080b4f700a0ec8168026f4c06120273f0002c119458001c,
  0x80008b023440808208018d9001254803c1597d401460e6788006a08000970383dc80a4080202700b26484b6037fd0027a03590400380cce9070000048022020c2800841dd300001e04133400440805491001f2480780808bd90002fc802404a5f4003c0801db305c3ec80640802dc702bf748062080047f11110080160800f53369d8c804e089a7350000a8806c0800e3b13b1e080020807ba90025ac8060570dac00160685b0007a080013d08003d101c24d00c6137d1003b808001852c1180806c08000e331d6e8825a84a69400660713d80040080079d1d30e8802408035770004e08068080028100b87080f408016b508d0788066080066500294c80780689c40018301b54000e08001b71a0060801292ec6c002808a94f500003c805c080ba07002b9c802a080235307ab6080060f24a400463a6128001202273400b4080683f00063c827c0807b01008d3c827c080024102349c8068,
  0x8375c100005082760802e01045cf482700800251c93fa4802215582000b4080023b0086b8803c08095f900c78080183b15d0002008511f1000070802eb1d80c00300800e1d3222e48002080038f08008dd004151003c0810b250010b8805e0803f6500aaac80360a4c10006643a81400840847a6100035480d8041e5c0032080251900a148803c0803ad500b65080401bf390001a080353b015634804008001d31e9a148006085d4310000308096080336b006ccc815807730c004611ed58006024ceb804dabaf93c019408021f503350c80069e8400004e0a0084005a08034e101aed08018080006508df80800a01c07400260804c07010360803c0fbd8800e8bbb7f800c608032f902826c81807dcd9c00120805c8700298880327edcfc0030426f1c00720804e0500178080180801af300f490800c3f8518003a080011b080018d02f3ad007408033ad0049cc804c08028bd033aa48002,
  0x6fd1801e00800101080015b110fd9001201afa4001c0800b510057548024080010714c7b48030080025f01d4cc802608205130000c880122c16d40010032db4004a0801f670068f0807008001e7080043f00c7b102a808083d7000320801208204910000c482da080311900532880540d58a0002609aaec00cc2f9c24002e9c1260006808008e100e05080100801bf708ba108072080269b045294805a084a98f000048802c080013d080017b0f9981003c080d42f0005a880640cd4400038083a0fd000110809009978ed000010802e8e8bc4009c080abbb000ce48012080d825000c4880b0080028d118ce880d80800871547298800458326000960612e40054434c7c0032183c6801bca42f3001140650d800040801df50066008002093ef6d000034804c080028d00d6748032080156500190080040faae8003c2e2a80007e08002cf1a5e3c80183be224001a08001334676208058080298f00ce708200,
  0x800f25006b80806601c5c4006601cf1800c409cae001d002cd40004e0ab6f400340b9bbc0006080011b02355080cc08000c127f348801805c1a8001a08000ef1269f480d0271fa4060c08000891d039480501338dc001813edac003060af0c00480838ac100007c8004080ed3d000f848032080028d0800371019251000c0800f0b329ee880dc080100f21ed008012081fe3d0004a4801808005659bae94807e07b090001e080007109768c8020081003f000154803a080283d00144080240638b80038200000777cd3880c0060a4800d2080705100cdfc802e08002d7056028801a12a15c006a056b80000808000ad01ce70801035f190004a10f91c009a084a90300046880980220b80022084006d00009c807422b77c037e0803acd00047084120815f6700029480860803d73003b008010080008908001f30f88e10012210b94004203d3c800069b7594007a,
  0x97d5e8000433f120002a080115f001d04805608231d7000820801c08030df0008b88018080002b080040f13fd89000c080003507c8608056d4ba84002a0803c650027a080120800eb10624bc804608000530f3cf080300800ef90016b0805a0801069053cac80180572dc002a704868004203c12c0014080004f61ab84801c4b5274001a08072fd005b00804c0811cc50018d880c0216138007a08006a1003f948010080002f0800101060b1d005a0802fdd0203a080c004e3600008081da67000190803408cfa07000018803c263550002a0806a7b00ba3c804208001b700d188802a08001510d635c808c08020ed000f5c81c00800b230b8ca4808a0805617005178815008008e9001a88810808000c704171885c002a8c800a803ff28002408001c907cc10803c08039fb0011188028080031335a948800e05e9dc00040d716c00301204440084080384107080c802602b43000160800859006b04800808b677f00008c805a,
  0x801cf91bfb948006609e280014080384700f68080640310f80074080013d013610810040e1b000680812f71002500801208511070000d4803c08001994737648010080224b00bcc4801801a60400de0815c8f0028988054608730003801b340001c058b48001e04c2e4005a94903801520b48840450080074b01e56c80dc080bd4100078c80c208008ef287d38807e08094a500023c80040800b1500f60c802a0804165000b40802c09c90800460805399001a64806860e37400480efaec00160806b870045f0803cac813800242f0310019e08004eb05d8c4800c06a50c000e47ba200046080020b35780480560577a8000699cdfc001e0836e810000a080824a5614007205f56800800802ec100aa68815a1de98c002a0800a7b0748b080260810ff70009ac80220800b65057ae0811601e3ac03240804751005b0c848c08c41c0096,
  0x1aff8c000a02b128003c9770100024268ba800080801ec7072ed880180809aeb002e288154080014b0541e080440800a7f0149d8856e220efc00e60800617dbc1d08004068ce80024564d200002041164001e08000710540e08034080406d01fdb880260ae0d400940800119031524803c55af64002c08f95570000348004047c04005c065554009a0f9480001e2c073c004e08001c110a7a88020a637d8001e08001b100b7648006623ea0005ad4fcec006c08002b3007604805a1313e000240804eb3010178801808340ff000088806608004d5403e2c80220420a802d808012bf0600088012080b3090009ec8018088c54007808150e90004b4809c08029f3000e2480480df664008a080125f000f28820ab898140318c5a4c4001c089435b0000548060098e53100000c802a37fde8001e0801d0900120c802a0800061080006702e639005a,
  0x8006fb006434803a08280d900016880720819fc1001134810e71f7d80032035144001c037eb40042080067f015738801e08000e50800185149005000e04c0d0001208024cd028b048016080060701b900801a0803ae5001fc4803608000bf080017501c1e1001c083658008c0800335008750801c081acfb000108802a0804f2d00df5c809e080016701e808802a080a29b000604803a080040903e2808072083797b0002dc80c6132f90017408002812a328884e0080078b2e26d8826408071c9000ba0803e0809cd9003d84802408021f1006964800c08b02d30000ac801208003370294a0800408001af0800397012f190030080368f01db388050951418002e04935c00b00800c41002c5c8006315f10001c080008382f1588024063f3000860212740060085c9ab00004c8006080028d00e1c88040b4c348001e288c54001e08022bd039180802c19d0080048080025f233db8802a0803f4104a5b48048080f5400904826a4027c,
  0x801727008c888014090228d000010807816306000301b7d8000160802bfd0063fc801401cb64000a08009eb003d38804e08032090023dc8032080006d08000fb03b679002808303c5000168800c06831000384f39c0005a08007132981d4801008054d100e73c80cc08004cf020f7c801e0612a806cc0800cf1624000800608038c500356480500892d8f000124801c5482d40044080146b009a4c80300806467018e6c808e08005a7004218800208045af006e24801008028070037d48002080079f0070308078080a31f001400801c031d28000208000d308001f3042695006c0800ad902005c80100883cbd00009c8032080002508005810e0eb90012169534001e08219800ac0800359b9ec5080320bd3e05000004807808095e30018f4805a0880880042060cac004601b648004405c1b00048077d8000eabd7a0c05f8418824000814b964001204e5d800f60825e1900014c801e17a2600012,
  0x8005bf031604800ad75d400024080016701af5880027c112c001208016330015b0800a5d6744001a0812a010018c88040029598001e89e6a4003618a62000aa28dbdc047208062270006188108897d38003c08340b500006080140242a8005a0532f4000608f69a3000028803c0809ba10008c0803001ae6002d00913c3300004081620807105019f048012086cfbf0000288016d3d634003c0ad52c00420800107031f5080180801aad0d8a80801e06af4400440270ec000a08013c3018948814004319800cc01c630002288668c001811c964005a06346800da0802e790026d48162078c10020e0802bcd01a07c80080800bc385a864804008006650166a48006081539b0004c880c0080122b189408801226e0ec022a08000e5114640801c0805c89001d88827801f078003c61a56000063c1ccc00480800a130d30f48106,
  0x860d210001f48004080008903fccc806206ba70022e080138b0925f482da0800e21007620801408003e5015f688004647d9000183c8940000608006fd024e348024080854f00551480360fd680000e081ee9300007481aa06b2f00094052db800560806e0300046480342269ec009e08000e9080010d0da93900f682c87400060a58200022a9295400240616d4001408034d30198ac804006609c00184e318c0024a4364c000638dfd8006e01de84008a29613800bebde184002a0800d030ea948804e08000c50ef2ec803e28771000540804d59001b38804608006410e9934827238e6b8037008008f5001d8880441b167000540800c412cd298812a081d6ed0015cc81f2080036ddcca70804a056584000601a4b00016080013d2c67e4808008807a90000f48036080904f0002d880069def5c00a00a719c001a083c4990000e88012,
  0x9aca7d00001485581b1a3c0070080042d9c28a4815c8bf35c00540e9cac014c0800f1700794c800a080babf003f18807408001070373c080120800e5d01efd4801e080009522b4a0804608011c3001434800e0a1c10100000880340353100026080058f09984480101be3ac002a0fd110001e0805683016b84804a0565c0016c08089b90005b88014023d4001120805b49000f848138080363b002304810401b6940298d28064016e23b368002c22fe40002a08038b70380548030045a64000495942400380806c2b000d2480e8b82054002c22f9b4004e080217302d6b08010080e567002130800c8fbf38002608007b50247dc805ad48f8800040802905000f3080420830c3d00015c8036080015d0335a0805608098b9004514802801e5f4005408002f900564c8062149498008208001cd0130748008084067b00023c82627bcae000b008005cf2140008042,
  0x10000294a484081ac08000970910b882a008015b5015ce8828e080560b02a4fc810e05351001a808014a10142208014c16b08002a1335440022080244301c320804e0807baf002a848012080001f08002d7576a21001e0396fc009008005ab02d5c4803c262434001e0801e010037b0806808010c10010c0800a0802185006c9c80060804f81008e20800e01b5cc005211bb60003208002234386a4805a22f26800520abaec00380801fa501294c806408000c7025fec80960832a07000540811a853eb404460800617089500801e4b712403fc080326f00151480720802c8109b3a8802a102994003c0802b3f0376548022034548006c99000000380a586f50000108052613f14001805ab64000e973b200040bf1a20003c08000fb080044f015fa9006e0800b7b07254480a899c44c004608004cf022fb080080800fbb627760801612da04006c03932400ae0800f59001080809e,
  0x80142100555c8024080036d01d6f4807e3903c00012080e7e900273c805c43216c00280800aa900c38480a40d91cc0108081ba150002fc802a212ff80022100007108478c801e095a48002a08025ab0085d482580a332c004408004450046fc80b8080042d145554801208009ef0029b8800e0800fb500373480064827e0003a08123190000fc80180812f49000204804208070bb002718801a82299400b20508e001be0800b8900e564802208051c1000a2084c4041158000608020c30012c48072dd507800821799340032080024108002e701afc100300254e0009608001b70eebec80300669ac00c402364c001a2592980064a3ed50003208006d900f58c809602684000040a1a480080233438005208487ed0000fc800e07a9f80046080038f0099e480c01aef140018080808d0018cc8024080020908002a5018b65002608093ef00035880100802029000f488024,
  0x3dafdc002c032f9c0064139bb4001e031c9800c60ac74c0050080259d0030d48052085d6590000a8814c080112d0de1f080ea08052190002d481240a1d9c027e0804ed10229b88240080029581bfa880f0890e2800c4942a50003c080247f119b088012080015d01afdc800e3b25f8006608004c7488ca48010080002f080033d11cb1500440817d9700158c80341a007c002608ff2ed000010802815cf00002408091850014b8800608073810017ac80480800a1f2a2ff480446487b4000a0800047080005907ff8100840800d4f0015d8804e08001a519bb1c802c08009ef018f4480d6884b9800ec08041f300040080d80815409000cd082fa080082707d144826a080009706213880fc08028610021d081d490fa880046089620500003c801eb00d60001e080150b0149c4801e080115901975880082756a8003c1205e000a60800f07000f248024b45a3c000c0800f17009f84801e57d6c8005a,
  0x80990800a6b37e9400241bc72c00780915cd900003c80440802327039c2c809c086942b0000f480180804a5700055c800a081254b0039008024168cd80086080045576df6c800c0cd33400181b456400360cb2e8004c080039700756080080802fe7008450809c48df4800180648f80012080035b1860dc8028b63fdc00020804bb300a9f08012081ea0d0000dc80120801381025e9880180802813007568801e080179f030cec800c0800f3103996480d808000df01642c800c0800329053f7480100802653091c1480560827c490002b080421d67bc00180bdf14000a0801bbf0011e88050080063d0026d88300123da8005206edcc003608003010c5f88809c0818bcb000ea080fe08f380300001c8006082c40500047882ca08000710223248156080072702ef1880fa0816e9b0015cc80660805ced01a9e88026080f75100256c802a080242901215880580800b9b0c0918803016cdb8002a0800277c0312c8030,
  0x65481c004229cb9800180b8cf800200866e5300002880586ffee8001e08002a501b48c800214fca8005e02b01400742ad51400721324d0000626b3940022080163300af80807e5ff244003225c6a0001608004a9030aec83a8080149f000f9c81a4157c74016e2f3e80006848bc90007e080d43b00113c80c4cb0e4401582f017c006c0818e9b0003c4803c0800a6700448c804e08199d5000af080b208000350625bc807e080051b2f0f10804a080260b02dee4801802708c003c0800cb52930bc80c6080259f0b15f8800408008830e6b20806004f560002a0e6784007a0800a570a2998808808001e7041a788026080087102df94802801ea74003e0cbcf00070081bd0100009080921068d4007c080016716aed485b208004d500951080660d5b1c0032080265902a0e080660800b2d0870f4805a08017d5079420809608015430020848036,
  0x788688000c0800419004230801e095288700000c80120807ea7001770800c16963800060838eb5000204801a471ed800247e761000f409185a70000188050185168003a02a09c015e081b4e700009880103be758003e06d0c4005405bcf400e201d010011a080955d00d64480d4080336b000b8c80fa0839b630002a0811403aae8013a61999c013e080694f004bb8818c2fc410001e081673f00037480dcd5947400060800db70038d08006080008905ee848032080007108001a302030100220803fe900177c803006bab4001a0800757d612b8807202e79c0006080241701c41880641cb0f00068080022d01e6a0821a04dbd4011c080351702570c812c083728b000044841a08000fb080094300f83901140800a99002a80800c0800fd9172cb8803008028bd01ffb8801852991800040809ce9000750801836ba6000960ed12c004ea324380018115f980036,
  0x7e810004408107650005d880242655a00004080092500f0d88018044d7800066162240074080037102456c803c08495d10002d4807e0de800003c0c7d0800340800be90025208020081cf910000e0808201e084007e08000a308001250f23a1008c08005090fda9880c64c5b5402a00811fa50013c4822e02fd200270080074f0043c08030080038f08005d500bea100360811ecd00025c809a391a40001e974274000c08001e7080024b00e935000e0802dc70004f080c4a89468004a08500bf0000ec800a0800a7f8eaca08018058350003c08039bb013de8804208014e719e06c8006080a63d000258801e08005772db1e4801408000530812cc806604dac80046080b963004764802413d9940066100248000c1263000048297b70001403cc98004c021cf0027e081398700031483fc08949f70000a4806008007ed2a994c806c01d9cc002e080036d0174488024080078b057180809c,
  0x6d29c0044c02f74001e080891b000578800a9d8f3c004e0e4ca80014080ddcf001fd08046080bcb900015c804202bc20004a0815f7f0002248046936f000078045ed0008403dd880152abc37400060806c97001f58806a080025939a38c803c08525d900012c81700b3b6c01240802113000dd4803208009eb54ad80808a0800959004b1c80160802f05017340802a080359b04b7ec821201c988001e059edc007807573c01d401bae4003a0801d3500fa80801823c8b0004e0cc36c001e6b6688000c1427a000140b2aa8001645e0f4005a9bb128001808008c302c8688014029000002203368400bc07808c001e0806e890002a880b83bfe0800140800cb506875081a805eda001c80a4190006c19c9f80038182c78011408004e1885b20810c0d2198019808037df00cfa880b4,
  0x60e1a4004805f7c400668b67f00054083495500035880240800eb7214420801c63d578009e0800d7900db4c806608e72000f611a9dc006a08020b10af02080a402162800be1851fc04d008039e500067c82560800b9b004230802a144aec0044243ecc001e036a78002408044a1000770805e07d19c005a4c41c0000e0800d3d0e690c80280b7bac00020815b150029f0802e043cec000e080701f001268803c080059501b860800a0e47bc00427ea6f8007208f31c003208022f7003380805a02f6ec001c462054002402e3d400e6080096b16ac808018d3fb1000ee77fa2402b407057c0118080337900bde484100a19cc016002757c000608001a30294f0806208009c7004c948018773074003a08006ad200aa88026080015d080038b0333150024083958d00023c800408003b90b4abc80200824a2d000c948070,
  0x8000b581731083180800eef037c00800a08515830001d4804823769c00420265980018080099b0507488012081b10f0006e4806cc9d3bc001821231c00ec0800de50114f483047a4f0c0174080112d0012b4801a081c439000280801c080699700b448801e0800be900357c801e126210011a0800ec3070fbc8008080401b046c7c801e03b6b000420807d630004948010131b2c00800800d0332d6dc80522eba08002065c2e8000c08008bd289a908012287f8400f60899a0f00002080be20eb84031a0804df9009430804e08b5fff000014803c0800065a5193c806402234400960819ba30019c88072080016f0800593018cb502902fbd2c000405f3c4001acea338000c2926f00058037aa0000c0803cf7007d5881f446dd20002e080d01500525c803c080139100141c805040d32400280871da30001bc800c080010fc92a0c8048080a37b001f44803e7e2a080006,
  0xaf711801b62406fc002408082f9000e64807e08098b9000768802c080269f006580802abad0c4000c08007e172b42c807005a2f4007e08428b300043881e007d2f804f808000a301f758802006266800300802be708f9d88048342158007201bb14000a080150504cce0800e0837e250000bc80a80802c810009ec801c15555c0188080023b1c8ff4801c09d5fc0020080708d0003d4803c17d1e4002204f698004208008511c203c805c0320bc0034080612d0004bc809e150508000c080df010041808010d7b0e000c0080058f1d3fa080427269cc00d245bcb80362ae19ac02c4080079d1c96f48012ab7c78001808032cb00cbf88004084072f0005d0800e0fd33c001c13f86c0032083bb310002f8803c08000590800185159e610028086d6430000f0808603a0f40088081fd4100030c802a0802d3b002d60803c08004692cba8880381248080084,
  0x802cef0202f88006137ba4008a083b71f0001f880020c7b09d000004806a0367e003f633186c0008082092900068c803a0803d97032cd08008023f20004608005ad5a2f7c80380483a401008239bc003e0802821000b78801c08943790000f080f801b2c00010049aa000120804bdd01715480b606bb10012c739558013c080016700e4c08062086e2570000748018080358f04678c808e2ea97000860805dd701747c800a080055100381080ba0fcbc4005a06283800421c40940012028740004a080364d000b9c80fa1e2ce8020001ef380030080a897001ac8809608000b308005170200a5002a08207ef0010d882860862a401c2080015d04f03880c20bfdec7000004803608000d3ccbc4880282030e8005408002653e2aa080383e5d900004878d780026608a74005408003cb20938c805408002f900b954800c37c3dc005a080010175f580807c,
  0x800137078ebc805e080079d0a64d0813408cfc800ee9caa4c00ce080059f004df0804e0e61ac044a08007e12e3e208018094c3bd000010801c08263ad000138803c085f2d90000c0800c08005956e32f88008080048b7d13b8801c0203a000660d9614008a08000a30dbd80805a080100300fa148018080422f03c90c80080801f8507f81c8240049484000c081c39d0006a48022080002508000470e151100180801517010c80813807ef900050127cd001e008f66eb00005080be08082070103ec800e08e6d8001c7ac46000120829c53000b7c80180801f9904eb94812001c53c004208a828002c0832a490000b0801008002b303e1f080180803b53039ea080660db6fc004e12343801200801393045d08833e1fcfac006c080187d000d54803c6093dc0006051460000a2ceb6c007e055d70002c08002bd0077a88018081b7750014f8801645ccfc00024682680100,
  0x800a6175b8c880440887a9d0000d081b00416f002861092e400aa14a55001183b8da0000204e8ec003c0800c2501d00c803a080033d01455083420a0eefd00000c803c080009708000e305daed004a1b89e0000a84c17400486e4a74000c0801f010249e4802603f778003c080010dd6132080a208003550043dc80160248700012091710900002480503a8184002e1519b0003c090a86100001880e6502c0c002a0800943075c388142080289f008d848152ba2b10002a0800ae7009194810608000716016b0809c08003593c48a880aa094da400180800a391b8a7480460836b800300800f7f03faf8804208960d300009c80e689c27800a00800d130651488048110d780144080035b02a7e080bc0a760d100000880120800425011b34804e0ade78006a094233f00002482700802063001f74801a08001bbae0040803a13872c0024b3f124000c0801537221c1c8080,
  0x805c050002b8806613cb6c0026080a4ed00602080f608184f9000124804e252548005a0811bd500059c81fe036c980078047ff800580800b0309dc38803008069e5003a0880960c159c001e08078d3000540808c27228800ba09be1c002824cfb4002608515b100009881f206cebc008a0f7d6000b808001f30e17b0803c0807121006a0880500a4cc8001604d40c003683178000320785cc0088080f7bb0005c480120800133069d68808408158050025e08024025c38012c346d40039222a8b400184f22e4006a0802ba309fbb8803c0bb7a000180804d05013890805c082d21b0001188034067950008c18aac8004c0800f6b505da0814c2e8e48003a0802f0b00c534805408004e1004fbc802608185e1000aa08058397a70001e08140650010448018080f97700138c806008000a70ae77480861a83e8004608009f58ee15c802a,
  0x8007c32a3f9c8002080010d0617d88054080025f07a8d0803a08006d98c334c813e0800745071ca0800208013df004f048048085ec0f000284804c068fc40018194dfc0026080067900e5488030545fd8008e08019c700359482f00b585c004662c43000127278cc006008000471e30e480680bd0a11000004807804574c001ecb3890006016aff0007e08708fb00004483fc0800107021fbc804e08000c5014560805808015670bf8b0800c081eb6b001908802a35234400c2056f80001e08008bd010ffc804c0804dfb003ce48030080017502becc80f8021f3400940ad06404321998f0002a080023b0287ac80240802051020ae48008081b0dd0014bc800c08726c000a11b278005cab9a40013685e744002002908c012c0313c4024a08059ed0243d880300801633072378807a0808a23000884800c080745d000554809601bc70000a6a27d40042,
  0x205314000c1018440026080199700799080a0080036d004a10803208015f700d214803c08004bd2131e4800408007eb00818480446337e400160392e80008080024108003fb008dc9006c0808a6d007850801208115cf001b4c81680801b83001f9c85be08029650009a082aa01c854002608feec1000040800a032544005c22aeac001c1b98640002080109300840880520800137018e1c803208008230cacd0801c080121f0057a8805c41d7c0001008182930002a08060080094f0052e0803c080079d146f888024208aa000680805453006bb0801e0779b4001e0555680024080279d018bf0808e080099b00cc0c8042080a81d00315084ceb70114019a0801d1b002e608006185a1400be083b38010808036b90014e8800e08012bf1d0fe4804e080040f00c850800c6f8798000c080009d08001d3099ee10036080b90300055c800c838dbc00040807b8b0011c480501201cc00600b02fc001c,
  0x8000c1018858800e0e620c0006080169701892080280801ead0020d080360a6ec9d00000c8072080975d0024c080c0080116f01824080020820b5d000434802e080629b000c6080180801f75003b70801208011451d3a6c801e0801e13000870812e0e2594008a2b08e0001e080060702059480163f5328000c080057703cae080420d3be40030080038f00759c806001dafc002c08003e508006ad006245004058e66c000638ca1800540ce850002a5e33ec003608001c90241b0802a0800acfb378c48078080062b0227f480aa0825dbd00011880ee0800c831d9f4c855408119a500070c801c08005cf6a1634802a08008e9002fb8801a08016eb001514804216bb30001008002b3080042700f871002a02a1ec001e6d536000f008000e908001d301bf010012059fc4029c75e7a4002859fe2c000e02a338004e080ecd700240480a0333894000c080115f07d634801208005d1013ce0808c085337b0002a8800a,
  0x8003473687a8822a095c79f00001c811a0807e9b00545083e40800e570066f8805e08002f902c70c805608001a5080028303a661001c080013d080064700e0b90018080006708000b52037490080cfed880022401cf40006c6c438005c08005c9045b90804e118604019c430f5c0044d819cc0028080005912f5ac80080800101ab3314802203dad000241a48b8004add1124001c080179f00d3a4800c0831d8d0005ac802415d73400067df0d000320811c0300095c801c4ef0b40038080999500bad48060022c84076c08006650d49ac8026080f0d90005c080061748ec0016,
]

theorem S0 : RSFrame.seg 52999640000000 52999640997616 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110410044540455104545140410105104105504041051004400544511004011141004555001101105145150515155004444155550144115545540041115514044154045145155544055144145141144054544115111041100404104505505155154115105440141545114540145545115155545104100454145054504114144044055145111015115151044544405101511044115145145405104504101115554145545515145545141151411145555514155551055554544555555555550545555545155545554555555555555554515515555555555555515155555544555555555555555555555555555555555555555555554555515515555555155555555555555555555545555555555555555555545154555555555555555515555555555555515555155555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999639991808 0x0 D0 7578 = true := by decide +kernel

theorem F : RSFrame.finOK 52999640000000 52999641000000 52999640997616 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110410044540455104545140410105104105504041051004400544511004011141004555001101105145150515155004444155550144115545540041115514044154045145155544055144145141144054544115111041100404104505505155154115105440141545114540145545115155545104100454145054504114144044055145111015115151044544405101511044115145145405104504101115554145545515145545141151411145555514155551055554544555555555550545555545155545554555555555555554515515555555555555515155555544555555555555555555555555555555555555555555554555515515555555155555555555555555555545555555555555555555545154555555555555555515555555555555515555155555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999640 * 1000000 ≤ n → n < 52999641 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999640000000 52999639991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999640 <= b) (hhi : b < 52999641) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999640 52999641 RSData.cov b hb hlo hhi
