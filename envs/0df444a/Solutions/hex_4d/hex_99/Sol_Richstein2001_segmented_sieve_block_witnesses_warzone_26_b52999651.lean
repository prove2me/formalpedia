-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999651
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:51.535482+00:00
-- url     : https://prove2.me/submissions/a2a485af-41d5-4386-bcb1-07bfa1dc9740

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999651. Every even n in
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
  0x14df58029a084f9ff0002d4819206d9c0007c0804a7d02f4a881ee037f2400c4174a14001a58a1b00028080001308008270ca9e100a80671d0005a080a22900045c80bad8f558001205b524011404986c00200807f5b006bbc800474c4fc000888918c00100800b9b08d714805007c07c00423263800130080bd9b000ea0811c1d06a8019208139eb001b6481d20664e00018088d5ed00003080260d21c4000608017271bc388806a9bb50c0030080063d0116c483fe040568011408001a5059240800c1e3ed8000631be54000c0812f790001cc800a1ec210001408b67800220800bdd0017048018081452100347480840800b6500f8ac8072082f1410000a8808c0a027000e4082241d000088806a291534002a0800dc9157020801e0f48e4006c08002f500d35c800e0a11973000010801608011d701481480321ccea01614,
  0x80562f00adac800208062270002c0801e3ef75c000a080510b0005d0808c08005ad189058804cc39b4002540801ebb0010e880307b7eb800d2080944b0008ec801e08009eb002608804e399fa4003a01c6c800363d0fbc00060801a8702e350800e08004fd020284801008001af1266848054ab7a9400781129ec017c0801b91005ee480640213b4003e118ac000a0c6b700002c08004b100431880420a0e94001004c374006603b9b8010a0801529006674800602bad8009c49f2a000ee0f372c002a08009070f0c30809008001f302a33080d8080060d01fc2081ca080f11b000344815a207738002608de7fd000044808aa785c8004e117694001008030d100239480784c5774003808000350464ec804608001cd033450803c272bf8005a08000650f41dc801808009350260dc8006080123100b0b8805a55b5f400a2080062b008a90808c,
  0x2d2758004e08869990001548016080058f03339080fc08008cb0e98f880f8088e21100003880ee080020b08004090204cd00f0ccf09c00540803c89005fc4846e08013270237d880207b8a680030582868002a080150b0018ec80a202c710006608009f7033c44801c18d9bc005a080180704735881400802e2508ee9880600805e270060588040080019908003b3029869007442f1900006120604002e0800065a86a3880361fd43c00380f691401f812ab34008a083f79700005880101be62800864ffe8c017a0800bf503dfb881800ad88a5000008800a080003d0745748036021df8003c083d7b900027080189903c00024080007102c0e880362e740c00f60801d750536a080980800071027fb0803a08006cd0ee1f4800e089b2f700002080060b873c00401f6f14009808006790ab79c80b208002f500894080303449a0029402adc8021201a5cc001e08000a708001fd022859000a,
  0x1679b4000a08011470f8a60801407adf80030154778001680397c00263378a000ac080013d0400f88078ccc8280104b1d030003008099cd000710801208005a7218374803a099d08039e080b1b30002a4808808006d30175d480c009891c005605e1e0005208f236f00003c8036046ef0002c076b080006082d15d000a6c8010082818f0006548020080049d0151fc81c008000ef01d9ac81bc0efc4c00140ffcc400d007ce24007e08004a904c650805c03671800300800bb90102b88040082d77f00037880323a2eb400ee0800049080006b102409000210000a3149d74816e1ce9f8001e37912c00be08014a1181f20800e080103900351480a8082b0e100015480b8127554001808069e301155c80203eacc400700806ffd017d9c802619a758005406d30000a00800b994878c080540800265138d6880a408195e9000670800c086381b0000b88030,
  0x104ba4003208209cf001478800c080010f080017f06adf1000a08012b90308ac80d8887ea400840871a400361a9fb8003808053f502dc08811823aac80054061950001808000df03e2808140d9a000000a081dff500078c802a05c7d800440807d4d001a5080600800c5f3a63108078070be002b6080033d76ba44803c498e7c000c08000b301c9bc803608092cb000288808008011fb168c98819205cc0c01b608016b5011f388006088c2d300009480ae08009ad005e00801c06e11800a208021f1105a5c809e5d4c88010c081cb3b00009080247d3658002408005cf0b8920803008003a90b0640801a080074b0388948076080006d585f60803c080127d47edb882b256e7c4007a020c90000a031f44004e080204d04e1e08042080cc23001944800e0834f8d000700806008029ab023ec080ba0e8a74014e08012373c057081b80ab94001903554a0001a0800b47019a9c803c,
  0x3ffe8001c0800b234805a0802408003a900469880440e2150003a08193db00065480ae1b87c000180482d0007ab1298400360801fa50049f0805808002dd005880807a08001c90800305015bb502b20b2123500000885220805db90028f4802e081d00f001218805a1689cc001208141f5003b70801a062a2c003408898c0048080649f002004808a050370004802106000560dd5ac000c087064001e080010702aee08058070dd0001a08040b1002534801c08013eb04d58c801e0684180006080a5c5000eac803c0801381023754803e2972c801188f3b0800bc112460011e44883c003208044c9000d40804608001c0030080badd005f04805a0803f3d0317a0806c080443b004038803235177c008208001a5080020b05e1a100a422c6e8005e0800dcd00b88c803c0856d850000fc801a0800277080051100671100600825c1300113080be08012d104bd5c8278082ec850007b482ec,
  0x80092b064404800608029210385688018100025f06f4f8808c2aff50001c0b4c7800e404641000f23f071c018408167930003fc802608004a90039288016081d111001554830e5557f0009408008f5003a98803c080028701455080860339c402080210e4001208038d7000510804808043a9002ac08038080da15001090803c0800d1f00854880e4867890013c11efc80030ac2be800080804bad034918805e3294e400500802d43047b4c806a080015d1ed36880301de12800320807a15001d6c80180808477000c34801007a8bc025a08000a702c15081cc080091d0d9878828401ea10003a08004b19da424806e080153d2fd1c0801208004eb48e1bc80040802e9d085adc8026080042500899880e209107400c20ab8000196080305907f20c802c0807f1501583c800c08038ff0035b480ea080629f00359080060a80ec00101bea540018086fbc90000fc80629b8870006c,
  0x2150d4000c22dd94000a08042c5003108800c9d6ce0001a9531ac00b806300c000e289ee0005e080142f002514801a08043f9012cd080b804884000c00816741000240816ecec73c012e15fcc80006081c28f000254802208045310012a88060af8ac8001a080064907f394804203674005fe130eb400360801d0915856880380267f800540ce84000600800287013e80802e59c1e4000e08ab480018d985a8000c17b240009408021e900427880420f94bc0012cbdb70000601d004000e0801693003e4882d008001fd008b288046080023309b5ec8042669918002a080016f02ccf480361fdaa8020c084278b0002c0835488c778000a0bbfbc005a080008b067a70801805676000368fe4ac0002080398300325080302a493000040803c5b01cd28805a0800dc70072b4802608005ad00a6188022,
  0x800c7300646080060800b47009c2c80225ff0700006035f34004e0806ca100db48800604193400c808010030066f4806a08001a504ce78801808043c70110e8807219443c00380800c91001d54803604e388002e08000670644dc805a08000ad08003df01e1f905d008013f92ac9d8800233f3dc00120bc83000460b798400320802185105d00804208249430007ac8040080015d080024108db05004815a1640140080076d0201bc803c26eb94005e08096a9007ab880960800a970023f4805a080d7570004f88018080c8e7000318800208013372130948064083c661000204803608002658020b080b646396c000c0802cad0be5a480301aa004005208030ef0006a8801a08000350a61b4809a08000e95b9680801a1fd4f4009080674c012a08011c501fd88800e02147c02ee08001fd0237e08540080051503dbe0801008015c50048c08024024e28004e02b68c000e0302c000469b57040008,
  0x8001b10129308140080146f001f9082d00802b8d00055081a80800107080035b06e401001208006d30495cc80240802afb0022bc80363e755800300806929001c98804e05fcf400180a572c002605e3d000be082c9330000b480082c619400063df178003008047350007b880120815d1b00058c800c56a6dc0034080001108005572e0fd5002c080e66300115c805e08034a5000600806217c35c004802a08c01969fac80044677d35c000a026be00386080041b003de4800606c0980034081b9730004e08014037a980016080048b04584c808a55fe78003ebfa10c0010080187d004ac4800e080286100bd4080f4024f78000c270240001225b8c40006d3e0300024080098f0522d88020c00ab800300c54680046037bcc00180810f330001bc808009c66400b408012bf03cb0c80120804783000320812001d6e001ea08064c9000d148056,
  0xe1f3c004e080445104f0c8801a08012d119883c80245a6e140016037590001201c764000e3270b00024081219f001a18803c174490000a0802c870957cc801e0801cb5044340809e07f894001e0ba208000a080065b0c99cc802008004ff00503c80e817591406185c39dc027c09eab4100000c80747f18fc005a3d0ca0006008025cf000820800a32a924000e988210000a0a4124004a080120d093ce8800c08004bd08c9b080120701ec00609289540004264cfc001a588f10002808003fb18ffc0802c01a8e80028912c18005603bec4002e080018d0a8570804a0805ed90111bc801e01a9c0003cb0d478002e08001330a0f8c8020599884001e97f55000647a7078000c1000065027cf0808008004a30140b0802a080031d01aaac80120801aa7003fc8803408001373a95f0810e08365f30004148312,
  0x8000830a9678802a21368c0064080147500786c8012066a0800500802291004718817e0f7efc0026081b4a500181080840801c2d15e21880c00806ae7001948808808000b32b4aa8801e3d1184002695e37000ca0800463078a1484760800959003fb080e80467a0009208000b3096d3480580800cb92e2eac80380800e170795bc8018080146b006cf4807045a3bc0012080026b0074288014082ba6f000080809008136bd000560803a03b4fc001e0800bf503c4b0804491e5f800e2038fdc00269955a800060800277018244800403fdec0008080136d00373c80220800fa7007950803604bfe4001ac0f37004c008142430020d0830608eb2401da1ee730003c080028d0661c8800e080ae4d00073c802a279cb800180809f950021f880900806d930018e880420813c6900160480661d48180054080067f4bcfe080180a61b000480829b790000a080340801c45001ae88012,
  0x6d6bc0044080059307970c8028080127102f4cc800207a560002a215ddc002808001750331d4802c081b5c500036480b47af26c00ae84e620000c042f08001e084b84100029c8030080bc23000b6c800602b6a000180802849000d3080700421500090080025905bfb0802c080f76300051881aac1000402520950e27000020822c07030800240839f070000c0804a0efaac02640811b4007808002950800935005fb5000a01a9a0004e0be65c001808002650097ec801408016091ce0ac804e1842500036080013908002c5027fa500b40231bc00d6080024108003290114f1003c01a238000c17fac0001e05b4dc006207cfc00016080023911ae04806e026db8044e0800f7f008a6c80ba08000b50800257014149010407b76000a0922ce0000e08645cb00002c803002173c000a08006ad0273308002082952100040c8046a6aac0001e4146cc0026,
  0x80c96b0001fc809c3b8de4004c0802e07002f1c805c349f64005808176b9001734814408046c900e6c4800e200128000a0802ba3017574800c082c5d50004ec8152080006b1386288064786e70002c0a8507700000880280800dfd003258801415ef8000480844ea9000110809c0800409028208812629eae40364083273100024c819208000470800083c4f0810056080071f21c8fc8016080011b0800151010129004408016f701e0a0802a0b875c000c0835b1b0001b4803608007cd1e2708800a01fca40002a87cd0004808279f5000b60803a1000067117c548054083f3400080948d2d00002c806a0800b0316ad60803e599d2c0046080b1d3004128803008040a3013c98805408020e300075081a0080065b02a190817803cf60026a08016b5002fc48062190898008a081d33b0008cc803c0800737002b6c802a0803eb90007a8803a0802263013b9c81c264a61001140a91b800060465b4008408002a102322c803c,
  0x800fa7000e948060080207700381c803608004d5130548802408042850090908032080026511116c805e07d1f0006c0800871008598823c0d25e001c0100003b05cee0805a0800e09001dc484580800fbb0029ec80160800185149c70804a7b169c00360800fad03f05080161b102c004208002e7006360801202145c0006080c24d002250803804de40000408015370f445880740800eb10c44f0800a0800c31062fac8032643408012a06f36c004a07303000e820d8a0001a6dac2c003a116da80090080262900e598815e162b9c001624fc90000608004810ede7c8026081949f0009c8800c50a500001808000e519657080400803c65039570801408012710017f880d208a30eb0000ac81cc70d2a4003808016e50183ac800601b8f0024c08063c1000ba8802204ef6c01040fecb401d208000490990788036268614008a59977801260800a6100312c802c,
  0x8018c70062e8800808005ab004e6880360800b7b002bf480760801d95003390801204c14c00504db03c007c080010101cfa480560800335099ad880240812f170007c0801e080767300023c805a20d8b0001e2bfff4004008f1e7900005480382405bc00104e5a84000e08035ef013af88036db63bc00de080023bd7e24080161fb4bc006608189dd000228801224fd5c00142eb9dc000c4a50840078080f26500181c86c6080003d08000531744d902f4374500001008218ab0001e0800860c5f000040800b570994c8807e02bc2c00563db9200004080419301ef4880240800aab004e30800609a164001208516bf00006080420203ac0038157f0c000a19be280014080425502db9080289a5ba0000c08010b11eaab8803c086af0001a08027af0017b480481753f4003666eb60009c08039b300048880161a42ac002408023350011ac8018,
  0x66eb401080f608c00160803707033b58803631cd94001a0801709000c08803c1499c0005216c2e4004e95da80003201cafc003a080048b0080888428080597b000fe880dc1d2020000c08062db000dc8800e088abc00460802d890421e081aa0fe9f40236080026b0231e080161fdb44001a080a4ed000340802a0803d3f00ad84804002160c0006080045d0a8de0802a63a194007e02769000500870ea3000070801808003b900cf4080100801cc9001da080aa0516c400181af834000636967000180800065326b60801004bcc00006163eb4009e0818a5d0007d88024abd5700130156510000202afac003a0687480026080023304f9ac8082032d4800540801741010260812650d30c00600801c990055ec8062c0e41001601a8ef00036d653cc00a407892c04600808e010001bc8102,
  0xe472c000c080f0010004ec8026080094f00bb288040081088b0004688002089391900004c801c080855101367480740800a85001cf4807008016e5043314812008003d71f884c80ce1905380202080077308c31c802408111970002648006080094d08acf080e608033cb0008fc803c08000f1052d8c8040084dab90000fc807406881c02160260d80202080aee3000e0480ce4635580024b16a700018080096b00bf808018123b50002e080281b08817c8012048b10007411db98000608790d3000124807c08002830a473c802a080033d00cb7080aa21640c00520800199009258801208234c10005dc80320800bfb0695f08046080017f4b8cdc81080803a27000714826c08011c3004cac804c13a754042e0800313080075100827900a2172d14002a0800b47007ff08012080b7f5000814804677cca0004e0800565005e74805a4e23700012085dac00500800a1f19a894802e0677100050080238f000bb0801e,
  0x603d4400b63785f0000a1370dc0020080041b08006cd0039dd0012d31c4800300a4948001e0810811001a54812408135c500324c805c09a66c007c08001c9048e4c80480800a6100acbc803e08019a306dcd8850a081889f0000ec81d20471000182080361105ba84800608000a71184b0803c080410b00246880540800577427c70801c0823a83000138802a0800a1f026784803001e444002a238ef0001aa07abc004643deb0001202076c002c0801bd1019544800c08008232a67cc8054080014b080033b03f5250004080d187007f5c80c00801387001a948044033b54001608007ed22de98800607964400c80c60ac00640902f401340ac3f400a60501c0013408aeebf000088808ed6b26401dc0800e1707e2fc844235fe800012082157d00129c8032080047fada2a8800614cbe4007c0800b115bd5148038090c640036080224f00cd88800c304300003a,
  0xe8114001e080e92d000d108010081e61100015080381133e0003007cac0003c5a89c800160800335044fc481083257ac03ae080004930f1b084b808007ed01c24080060800529b03f5c8072291cd00028100001183b680c02a080d2a3000e4c80320804bcb03b2b8800a080876b0003fc807a03e2c0004e0804d83003cdc80220802b3f027c608024039fa800080800907016b688046051d5c00020d6a3800a008019fd1dca188030082a1c9000d088018787488002008357df000178803a080115f1ab4c480bc5a959c03420805761002c7882980851a97000108807e0806a8700333c802412b40c000808004d57182dc805a08000f1013640800607d09c00280801079005274803009ca11700000c80240800fa300296480780831f3900089480ae0802bf90288f081040835465000328808808024df01f75880380821127000ff880880802221000bb880140800eef0041f0803405497800a20b02740024,
  0x6a7c2800a808003350790c8800c080002908000e306ae0100020811f8700020c806c0800a6f006e3c801c080fbb100035480d208002ef00adb880420800e87515634806e0482f800180ac83bd00000880240b4fd0001808007c3018a4080160808db500594c802c023774000608001b130115080307fca30000a4d6874000c08ca3c000208007eb0a90a080520cbf940086080202d0033708066d4e784003008147b30016fc801608000fb080028d010249002c0803be3006640874801ba5000681239e0006008b0a97000020800608035bf00af4c80580809c6500078c80300802c090c7ac480201a1f34004297f9c0011e0801bef04c0ec80fe0514e80006cc6d54000601e0500046082190b0008ac80020802fed000b60803a08003f11451f480026677c8000a080abaf000d74805a080006d080010d2d53a1001239321c0020d1e5a4009ca07a2c00520806fcd00f9608048079b900032,
  0x9bf3a4003a055e60000808004c708004e100743101fe080130d07829c80de08007730041788004080028d0146d0802c0800f310133888040081073f0004c880140308f000109bdf3001680800071d33da08006158bec00cc080116f022b84809071dc6c001e0800355006060803808006a10cff508040080025906a110808c08002570819f8800c081ad3b0005c0802208012710061d482f00825c81000a6480de1f85e0016008000e5080022303b8e1011c043688009a080433900066c808c0b87f79000004804e0800c4107eb8080ee080293f00216c800c080eb610010a4802c080074b01d3d48004226e3c007a35ef58000c9596e0007e0820def0000f4802e08000890238f880360806e95000414802408013ff000e7c8018cbbe54002a87ad70006e512854008e0ca8180032036a1c00840223f40676086ac0002a0803fdd03aaac8098cd606c000c0beacc00a0080006d02b524807e,
  0x80bdeb0004748030080035900600c810a098d273000020801e080302907342c80060a6d380052bf1ad400da084c9750001408072066034002e0803d33000f008036272db400780d548c008c01e134004c0806e3b00021c834a0809e81002de0805a0a145c003008018130009ec80581baac4000c21087c017608067e5000ea880fa0802a9700159c8080080059902145481aa0800125539a5080340800223580818819470de40007604947c00443d5194001608035e70047a0805c0307b8000a0804c79001224801e9b46d8006e0800ae70017a4803a0804e2b025d88800801c31804ae0800841003b7c80ae08006530dbc008014080f6dd0000f88006080321701639c804625c8c00092092ddc00c601d410001602f13c00064b52080008080a373003dd88052094b24002a0801d2303e9d0802a02ae4c005a5e9b18001e03f60c00bc,
  0x870de30000a08012055aa4001e0800029075e00800c080064901b7d88054080023900a7c0807e3340dc003446136402d208012370744e880d068239802ee08125b90000e4802634a030005405616800240812271000c8080664faf6c003a04164000080800fef0287b08064a51698002013bc5800660ebaa4002e08001a328fe00820008001eb031600800c0250780042080aed100a13c801e081392d002258804c01c1d000240686280018080038f0ab9d880180803cdf00e1a8801a08658d500010c807cb5116c00862742d0017207bdec02ba080151f001928802208016ed0109448038080022300f85c800a5ae3d000780802f0900096080540802a1300cf78843e05420400a208002c501b9788014138d9000c608001f3014a14806c044e0c002a08002bd2f9608801215ebe400242e6ccc001e0ddc3000040d6ff8002a,
  0x2e37340044080156502dbcc80280801f9703c12c802018aa54002e228348001422184000160914ae700003c8050080b705001cfc810c33009c011a1042f8004408000c7058f60805e0802db5000d8c81d4889104002625c1b00048038720000c0800bf57d3df8800c121910009c08033c10014c88096579c3400c0080023303000483941e8694007e08f898002c080d3750004d080ae24246400420b2990000a2b0c5c00321a70f8000c0800a972ebee08030069d00007008014e70023a0806643aff400f00813b490009cc801e0802b33008d7880260803dab005e9c806c074fe4002e66c9a800260814db500209c804e0212f0007824d7e0016c08000530342788090080f3fb0064f8804a72f1cc000a08006df014940801e08f7cc0002023b00004011598000380808cf3006190800a080999b00fe0480ce,
  0x6d040c009a0800fb3010ea8801a0803ebf00143c802a100001d70dba080640f35280008081d5db000fc8801208010210039dc80ac080396b0378fc85cc080074f0802f48006086b80d0001b8805a080018d08002f9009ed5001e1e0d4800220800b8d098a8480060800d85053fe8805c025ab0008208a144000c9a3c1400720800a490018f0816e176244003808005cb05cfe4803c4049e40030080c4570010b4806408003fd01e20480060800a7b8d7a8880141291f00072920d140084a01c5c0004d259f400540813c2500027c804a0800685ce0f20801208001f7080051100961502be080a09d0097c081ba080e8af0029ac801809f744005a613008001e081503d0006fc8018bac36c00380342a4005e1e24f000200c7090003c1a915804a207047c00123c5250003e08006650049ac80400800823005004801427ebfc003c08064c902585c80100834a6500030c800c,
  0x80035506dd908094bc473801c208000131bc81c85ac4652c4010e22ac7000560804c8d004d1480101b492c0032099d45b00002080640806fbb000498801e024294000e08010c1006f808024081fba70000b8803008000e306b398806001d0680046080f1ed0006e4800c01aff400440d65440024073b9400240806d4f00152c80401d71ec0014080efe1002b04802e08000650800409088f690018080b7d3003378803c574e30001e0805ddd02607c809208027550014f0811ad50e540016080119b032850814008001c1080038f02321101980848c004d4b84ee800f6a31554000616ac60006408107650006188020043bb800100800dd315cd38800c046aa000b6080010f08009c700d61d000c88d33c00460801e71004d70801808006cd009c60805a11640c000c080b2ff0001a48018d9fca4003010f434001e0800e17015b88806c080a44d002df0806e057b84003c,
  0x80078d002b9880bcb206c004b613d72c002808001fd0afa4c822a08006d900371080242f23d8001c0822c15000630802a1000029da3afc807e0d0f20003062f2800006080296502db34804e9e1f48003221362c001e173578002807c848003c0325b000082cc36000660800ffd0a2acc80a608030fd0014888024080001308000f137b0010032275dec00100804555009d44801808a65eb000024803c01c3140060c8c094000cbfcf6400020b45f800180a8eab1000008819c0838b00126072c2403f805e20402980977f8300000c800e2e3838000ac0bc4c001a2d4040003a084db6900009c810a08084f700c3388048080003d08001a5270bc9005e339edc003c0807e7900a11c80180813649000d1480860801675002768802a0812ccb0002fc8010144a74005c42dd14001008010b100269480020800089022088804e0800a7f4c20bc80ae,
  0x11d1bc00e602dfb800520800af1176acc802608009fd16f588805808001390bbc3880321a9b7c001208001cd2ad2e080b80803923044c1080780801471003600802a0800a75006e04804ac53198001e06071c0054081a34b0007cc803c0801a870014cc802a076568004cdc2f30001ecb262c004a0800427695200815a06606c063e0802011015eb080040800ce338d138800c9555f000d208003ad0d4e1480060800047ba4500800e01e634002e080006708000c15c24e900180841531000048801e03c3e4008024b80400061767d0002e084214b00009c80500803103004334808205007000ba08010bb001f2c8036080c6350008d0801e082b9ab0000548030069714001208146e90024908002080d3400120f2968003c0c20b000221fd724000e037210002803966000e0080035901b6a0802a080d7ad00028c8012535678002a0a894c002e,
  0x20e04000a08007ed0ec4008080040700003c080040f1b900880060800377076c0c80120805c510095a880b20fbf7c002a080649301ce60802a08067270002348012080073702a798814a080063d74289c802a080177b00144080080802c93026230800a080098f00246c8030080258d0043bc804ea7eda0007e080002b080055d099bf5007e0803f910009d8812202060c0252080175d01f4c080dc08001eb08002870179e9013a058484017407cf4c00780835fa5000064804050c57400bc1285940016716a780018080ef95002778803808009230099288168088e38017a08e8cb10000448016080076d003d08800e03c61c000408ae4e50000248024124944002408018670ac194804e0803ae100d158809606a08c00d89afc7401c208007b501273881a09441c80046075e6400260804eaf03cd40804c6b5c98003694934400140801591008c5c801608a80fb0000a8807e0caecc000c,
  0x8002d7382338800c01b4e0002cbb5d180064bc7840002c08000bf0261c8800a02deac000e3cf72800c408004a302f7f0801e08005d124231c80020d2cd0017208014e302b67480480a0ee4000c11889c004208005770a06e0802001a7a0004e091f6cb00001481ba0800b9b386bb08164136f88018a083d98500006c80600829687000234800e08001d3045a5880fa0800527003f2480c008099910018fc84340b97bc00120803c11005048800a08895910000248042079440004a0872adb0001ac8006073ee0001c10c8d800120800139309fe480960517980020029ac80006438a2400042d123c009808006df016244804c08007c902ad8c805a08005990260e8800824b5780060080013300fd5880f609c7f6f00001482a60690400018080160f030dd081d202b8fc02de08053ff001610801e080047f8b254480162f81880012080079d1bb61c8008,
  0xa3752c001a080332f001450802a08000b50aac9c803a08011390aec18801e080755f0033cc800c08020290ee8b48042034410003602f70c00083804dc000a5cdd20007a171d540046123660004425901801b6080e6150014e4811e080022308004b101461100f8078080018402d8e801b00801fb5007218818c08002a501500080180800e3b220e308084021f78007e08c723500003c804ad69b9800420807e73004cf4819818b9e40052190aa000440816df3000a4880060f40840018180974000a27c528001eaf6e240060678174008055f2dc000cdc502c006a080283d0005a080a40216c800d20800c8300214c80eecdf6c8012220f30c040e2240980028080002b0f2238803c080112700e0108018080f5f900210080060e586c001808008e10603e480a808000291c533c803ec64ad8002e0ec0040012,
  0xfdb5c001e0801ba70047308076075e7c00a82a4f74000c080002515e76c806608005ab0a15b08012064e9c000e18af30003a1bdd9400b473f20c00960804db3003918817c0802ce100d9f0808a080017f00bedc8298093aa7f00000c80069b85c0004e0e409c0092080058f043e8080ae076e8c006a5bbe10030884314000940801f97008898802c0800139355e408046080109d00660c802032379400100820a3b000ce48026070f480034ab8e2000c6080056501a1b480420820e3300105080a808095b70051c0806c08068390008e88026035dd4003c034fb40270080741500a42c800c08011c500cd0c80280613d4009c4ea32c003ca76cdc000e02a790007e080060d20928481f208003ad149950842008001f3039430802e08002e72e0914802a080260f00d440800608024b503ae24802a3e12a00012080337f02ce748074061b1c0028,
  0x371e7400240801de1099c3c80020676d0001c080025971590882ee24cad4004406d01c004608000d308000e90b2039003c1e7470000e080315d0312ac807e080238f00a888803c080a759000340806011d68000e20297fc003022dde4005a5295d8002c57d6d00012090f8cd00001480120801e2f00be1880069f73640036080d96d0015d082d650911c0186080042545dc58814e0410ac00060aaa900008bd02600028080285100cc90805611145400100b3b5c001e10e2e800800797a800640800d03016e008140021580023a08005154438e4800c08003a902e21c801201fc9000100800043093db0800208003352bcab480163f498000961b56c4002a08000a71ef300802408044db04891880a40814167000a1083a80800709d809a081ea0801381001af4800c0382ec003e0432f80028080030100b3288026080020b02ddf48078,
  0xbefb70000a0884bab00002480425f59c8000e11284c0022152478000c893040001a0880d7d00008c83600815df700130c8022080f265000d6880182f12e8001408002f9650f50803a081fc87000654800c110b44003e087ca41000058804c0b8830008a128ba400200804ecd00436c803a08001b7080048100bf89001a080134f00d6ac800a08055fd01f8008030080013d02ffa080243bae2800ba0801da701ec9c818008002e70074648032086a8000b4080031d052538803406e37000e4080067f028308816e08029690cabcc80565afe60012608005d102a05c80d20d01300204080061700af78808e0804fff00894c80069e85c0009808001190800371018d3100340800e350030188336088b9450000cc802408016eb0525e4800e080db1d000748801c1bbe200014292448002a0803d4300577c8108083d5fb000134802e09690cd000018801a080033d028ec4802808000e9c34e0c818608149170004388036,
  0x8318010009f8806639448c000a03e6e800506462e800160b7ce40050307414003a08081590019c880260c2d1400046ee194005c5e10bc00d2177958001c158280007e2abed4002425c914003c08d84bb000084801e093f45d000018802408011fb021840808408067510036a8801e08610ed000054802a246f48000e03dfb4001008006df1c395c803618720002f008022bd0028a0801608092210001bc851e09c1e79000008804e0800b2902d71c80180817e33000d64803604328000521d0844005472774c003619c2780018080014b015fa8800815c90800580800829002b688050080099b01fbb88028027a68000608004070442a4800608000e9013290802a080630500363c80080670ac00a828d4140028800b1400865ec94001ce080a3e100a00c800a08000952b4af0802408000c7a97568805a1022dc0062,
  0x99736000240800c310ead2880226b541c000208001b10f86b0801c1b66a8003808188ef0008f8806c048070001208011ab000dac808e0867dc9000090806c080001725c3f8800827ca78002a080033722ac2c8040056f9400360804b3100d878802c0854d75000070803a0801633011184800c0f1c4403860805f99003ab8800a080493700240c802c29081c002409fcd400ae152fc801e416cf20038c04ac680016081cba700026480140800c2f1d5da4805876389c016201c5000006adaf84002a08009a9007920802001cee0000408009f70032b8803e356434001c08093190005ac800e49b4d8001ea0651c001681e3a0000e081ae030002b480060819f430000f88010080025f20e06880200800d87002a8880302da34800ee080738d00023480661a7b10000206731c01ec081fce700007c80d206f8f002163c563c03de,
  0x100001d4d2a88804a816e140040080230b0050ac80de080007f02aaf880a4d7a10001c208001eb2f018c801c96cf84005a080042d0742b080b00800727002450803c08008f93d4728800c0800419080048b00d161002a08012d1114e24803a08080bd0098588018081283900256881be94071405640802a9d001bbc8066085e980058080001d08e1e8805408011630c53408006080014b04cf2c803c08009a304e354802a08308c30001988008035048001e1c24c4001208852a3000068800408026cb021b708012027f240018080004905a4bc806e05584000f461b6a8002a08005030182f4804e239898008c7997500024163738005a080032b00c524802e0806fe301ed98803c066300008608001190800151149a650030165b2400160801273055308804235325c004e07dc88019208002e303fad4858208232000089921d0000a080049d025eb480380faf7c0012dbe9d80024,
  0xc90fa8003c080116900fc6080300800445005ac0801e0800443003ce48002279b800022ae0aa40014080c0b5003e84802e08036f70184c8801869b2c8005c145af000280800043080027704f38100020801a7d000ea480282d3b64003008008f55eab1480180a4a92500000c807808004a3027b94800641d2a0005a02853c000c080a88f0001ec80020ac5500004080031307b9d8804212a55400e408001b786f64c83140801349002594801c0809f3b0006848032080026b011f3880600800c5b001448802e01f284003c024fcc01380b1aa403986bf1f4001c08001bb087a1480ae5c66d00062638e6c001c0800aab00254480202df9ac003a08007bb0038408018243630003081b610000808002ef174b20800409f149b00001880440807ba90120b0804e08004b10882d48004080048103cd8c80aa0800cbb10e3f880280801f91000738801a08e3f6b000014802a080015b0496c08094,
  0x798e3400da19320800dc080a18d00d62080546170e80042080594d001e6c80e608001a5012998802a0e0d9400340801fbb00cb1c801aa2b8e80072b4e2dc0010790ee40072099030003e0804b6d0007b48022080025f0188108086086496100025c8076080008324aab8811c0800b9900d5a083340800eb7087cd88288080373f045b58804809dec75000018815e0800cb30f8884804e0ea800002e08001fd007854805008263690000c4807ed2fc3800640808995000cc08044080017502f2e8800a08008bf02496c800208013ed0115a0807606dee4003803d4a4002a0bd29000480812d73000da08058080082912999080840802c1705c0288002046b7400180933e6500001c80340800d2b010dc480140800dd500ca1c801808027d100220c801e21a628007c080fe1d00018080380808e7f0008f083c00801871000c70821c08012290d8f5881e6147814017411157401020820315000aa08004,
  0x4abd70051e1544ec0016080004308000499037f90042036d8c000608010031b6c4880440813627001ab0800c2223680004072b1000380e62a0000a6f6fcc001e0804f91003330802c0ec1e80018033fc8001204432c0004122bbc002691d8300028080048b470a0084da080183700095480680f040c002a0806ebd007a08800a05e9d4000e0802e0d004148802808e1413000048804208006830106bc80200800a21001ba48012879740040001b0c000f60a4394003e08049e702bbf8802a3267a40012028360000a08062db00042c80260803901000c80801e080161904e944802a08027350234d080060801655002cfc8022080297508c3a0802a08005db132f9c806e135df0016276a66c03d6080001f122a0080480814c39001530800810e46000165f679c0006080914f00040880840295e0004e32f5a4001e08aab690000a880de,
  0x80316102c46c802619bb50002a08006bb00c0f4808808000c1080071f01854d00862ce60000c408000e92b90f880020805135008e9c802e617bf8005a0802dd30015b48084128964000208010b10560f8800608d704002e0802f110265b0803c08003cb4ab9f8800816f7c8004c0807b9b005850803c01edf8001e0600e4000e0800089079000801c0803e65014c5881da75a71c009e16ae4800101950a801260812e0b000c9c80080800607051a5480f008c59e7000014825208bb9800b808e0cb1000018806008019db00187880180346080150080118d1c5eb8806e0721c400581f3674007a080016f00b5d8803a0800e2f01d78480261a7d18005e08000590553748038090372d000014804e08009070359f0802a08006ad692b348012023f38000c080172301054080040802d7104c9f880c80803c850361b88364080035f0089a08026463b74007c034dac00a8054684004e,
  0x2c2300019c08020b100b0b880480803263003f788006242f1c00920238b8007c7c107001fa08077b9000d9483ac08097b100168c80320801b4715eb60800601d86c0054080387d001424802408261110003d48052101ac0006602f0dc004a872c20000408414590001c8813e08014cb29edac80320263680018aa3af80022081f85f0008c4800206ef00001c18a6f80036671bbc00ba777948028a099ff400600802fe7007ffc80100805f350067d480020803599003e9080700800061080011511db7100ec3031a801ba080229100132c80060800c836f01c880020805945000c94803c08003b900d44480300c5d919000004802408020e300172c801e01b208001c043aa000420217a4003808003a902016481d2081aa07000168805008174e50024b8800c083e1a1000070802e0801d0900b514804229eef00042adf8a40170080015d2351ec82640852640004,
  0x1af1c00360801cc9000c9080143ede6800100800883076578800256122400040802485005a848014067544010e080136d004168803c080138b0304c0824a080139d3cd05c805c162094013e081e71b000938824c0839089000160804cb6fad8000e08118c900031480400759840026a6ebe0000a080010d09b334803c09333d300003c80120831b2b000270803c1750f8005c59c680001c08007270353888032081262b00016480a03a0314002a400bf0001408029c3003cc880640803659003a2080780802d61002a30826008016e100641080ba08211490005a483b4085a847000074803009398c50000148034080363701077c8084063ffc0018080157f04a46c802a08005bf005280803c080068508f1d88044dc4c8000dc096d0800ce092e0150000448022ab3f4800020800449028d0c80160804681003588805a96363c0026080349700d0e8803408018d103267080c812cac00060,
  0x8035330072848080405554004203438800fa03f42c0032111a6000240b71a8003c5876600078044bd00018080006d08001c102ee81041e08000bf064a04816e0ab498004a080058f048bbc802408013930079ac807e082216b00053080420939ab9000014803c07006c004eb29e08000a083319f000054802a08000893e02b08044856a680004080187f1daf00809c0807a570021188006080010d08002870194ad00240b62ec00020d513000120f6824006608009d913898082860a1e58700000c802c080024108004cf008a2d011858e30c01040f53cc014a1fd9f001d20800065080044f0363cd0084081320b000294801e0325c80068585fb800ea0803dc1000e0c802408a19b30000c48018080541300034c80341a91540054657bac004a08051f70007e8803c748df0005208002e308008ad005b2d002a0802be700067881b00800139020ad8826c03410000042ea688001e,
  0x4be580036080428300078c801a057098001008002b300a9f880142059a000040802a6d0446e880020987ec001e080019951eca880640f6630004402aea8014487cac0036c081f99f0001a8852005fd48003201f8c4002229f28000440812b3b0001d8801c14c1c00018031f5000267eb21c004e080003d18567880700809031008b0880a8a0d2c800080820e0d0007d880109158b8002c0800373887b90800a080c6dd002754800201a2e8003a10a39400429f68a0000681e6c4002a984780003208000bf0d0e8c802808054df00dcec80120800259087f78800201f1d400e211622000500803f3d013cc0800408000e902a948803803f5f800b4162d60002e07e2640050080222b0076cc813e389a98010c0375f000f00487b00066080035f01ddb4815c08019151956cc8002080f7ff003a888016,
  0xb3029c0022080cdbb001de8810e01bdbc01b00fcbc403e408a3fa300003c80120802fdb00210080321f76e4001803ef740084080a11b0060748006719cd8000c7244c00010080206505502080544ef61800020800089029f3c800408008cb00393c80561498400004080047f0068e88014223cf0002a08006490188e481982c553403b806156c00260599b000220800511008fdc809e08054370135b0800a080e705000564805406936c009e0ce728001e08020b902d5d4804808012b900610482a603e9c0010203dd9c001e35a980003a7bb874001e84e250000cd257a8001804d02800360bf4fc00843e6304005c6c1d54006c088b94000a040dd0001e085bf5100012c8050080a52b0010f482b008015cd0187bc80660fb748000e081005100019c81a208a258000658c86c005a,
  0x70c2400fc70889c0006080705700032880040800b7b00bca080020806079000dcc802e080006b06f540c01e08624770000b480180894add000054801208008f94e249080981b020000360803fcd048e44803408046270003fc80080bca187000004802a08044f9020198801c080269b000630801802f6a0002a09e22c005a0806e95005328804a17822c00060801a870206c8805e40bfcc01dc08058d3003c4c8028080077957f3e486620810c3300013080181cb500002808000950800175452071000602ac5400c0023f64000c08001670da784808a080a033008ef8802c21d5a0000a05e0bc0006080055168ad8080200c3bc0004e08024fb0027ec805274e80000140811117003148801c080052916ab20803e6a2064003c038834001001c734000232b568001e080763f00242c80460800a631be040803251fb6c012a1a3bf800ae220be400a209439802de,
  0x306e30009604e97c001007b81c007201d9a000b0075ec000c408000a302fd78800c0e6ca00050b1880001d2080008b01a8148284c6eb04001c7ba32c000e08692db0001008022100076d023fc48054052a640026080048b03bc18804608011150245f4803c29e884002c0800301006fec804638e560006040ae20009684815400629998b000a608001e708004b1023c4d00c604c87800f20b9c5c00421aa8b0000429f958007408086e9007d0080cc0802da104a408801252111c00760801549000ca880869d10bc001c47f7b4005627dfd8015a08051cb00d43480fe08003df133f8880240801e2f00d13080041f5918001e080173300cf2483e00cf65c0174037e04003a08002830bc9d080c24538740004080006108399480840812dc100198c801208001b108005c900901900d21163c4004202f8b00182,
  0xad75403360800617005bc8801808009ef019c68800e080833f0009d4804e08016d9003200801204747400061ba330001c067878027275548c005218000076d5330c054080161b07dcb8801a07795c005808008530043a4804aa75bb0002a08006b900692c80a80800fb3030d64800c08012af000d4c80280974a6d00000c8050db949c004e08edf801ba080003d2b56e482c0865b2c00103b6dcc0024080017f00dd7c806865db0c00601a2174000a0cb3b8001eb26704007201d6e80038080004f03cf28803608008db4e7aec818a01a8c800480800653009588803e080307900056c802e080044f3dc4108140332b300106080011508003fb01755d019208028000bc08006ad4d50a88058532c68002023318800289f3a08000e0c91eff00000480400801df90070ec800e081d4170002b080de256414010e053c4801e6721bf4004e,
  0x95284000c09d7ec0040160c44006004a1b40116080025108003b301dc010060080849500034080545213f8008e01a8ec002c3b624c00105071d4002608023ad01fad880100800a2100229880ec4de540000c07d288003a08003d7080044300e755008408259610005f480d8094502b00000c804a0800493005a68803c080008b10dad0807e0804fd90007dc802808ee817000024807a040f10012408012fd0013f8801a0800e5900eef4828e0844fc300005882e01a6808024e081cf3700013c8016bfcbb0000e08316030004348010080065500846c80780800469398f648012081ceb50006c080682c4bf0003c08011d1003ba8801608d582f0000548012125568004466d5a00078080014b06bad080ae30896c000a313140009cbae3e80018362958004e0802e3f003c8480a81730f401f408004632e8e0c8022921840001409d65800a80800b154c356880fa,
  0x41e068005613018c00a823e6ac000684b8a0002816d6100092538c0c002a08000f10800251013d1900300db9e8003a08045490048548078090f1cf0000248254080093502656c804208033d305c46880c0080013300e0688070080185500166880f608004a314b734809808016f7001a0c844a08004c7005f788012685544001001ef0c002608009e3001c188012c141d400640800d2d00f03c8030080b1e5008604802018d454002207f9c80006080016f17459480620802aeb0753f8805a8f4b8c001009ee4bf00000c80120800407004c508074080008b0492f8808e080005304bf3c806e32f410002a0807b9b00032c80a6099210002c084635b000428825809d2b800e20804d950262a4800608006fd73918880a8029e9800c0081b9bb000ee885880804643001608802a08005513733448002080160f012460803c0bc218001c08025190ff8d08014080749b01544880100823b8d0010988032,
  0x2ac78005a10e59400a408000e902b75c82700804553009ebc80d80848cfd00040480540342ac0094080024b01458c805a08002a50800779008e09000ed5f8e400100802f11068a9c80020b5a380030dd4de8008a0ed00404620c1480000c6fc50800100248280090024ee8009c1c7b5000063eaaec006c02658c002a09138bd000018804201ba440036080094335a018803c0801e1300a0b080363ced84000c195bf4001208121e10000d8801419b98000160800a4902cc04800208014752e08d080280800043080062304e6010002a3b9740046080ac9d0033f08062081171300084482a4bb99bc001e137868002aaa83a400320800f4f08e030807008bac73000030801a30737c01180820cff00008482f00805b8702a9f48148080017b0126848024080c3ef00174c8006561af8003606b574002601dff000280807957002d6080fc,
  0x802527037278804808000df2c287881c808000b56d0308803c08000a704cef08054100003d140bf8802c09627b7000010800cc1d068001808001eb064a3880301c4df80012037dfc003c023b7c006c0800ad995131c80428c6210001c08014d5000d08801a08006f70075dc807e0814f390015288060080a1350003e8800c0800d3f12a1308006080a0f100059c800c06520c007c080215f000fe48008438e84005a58f0300060080008308000b30e3091001008043e1003ff0802608008ad043ad4809408002592f4144801416d88400280803029001eb4814c0800ae70490f4825e09dc7000a2029284005208000970391c8803c0818cc50005d080ba3c582c0048081357f0003fc8014758744002208003f500a62080140800a4913aa5880460800d134533fc8360097f07b00000c81401858fc002a08060f5002c38801c03b52000560802e7f0702dc804c18773400de08084f1001f2080020731b4000a,
  0x84055900004c800601b8a8001c884b50001a080028100bbcc8004135b1c003e09f25c3000008805a0800de505f764801208003d708004fd005921004208556cf00011c800c02308c000a078c30001e08124ab000a1480b408172070004748032057148005e08001d3080042d01bb4d0044081c687001b34806452bccc0050086adf900005c80965f56700016080098562ed048162083f3cb0000608050c70ac0005221521400de028b60006621486c001a084d1e9000320800c61b8c80058080006d0bdb28831a04af3c0010080576d0002948030c4ca4c002abbe270002c511498007667496400060801b7f05e14080fe080089b00232480c01482f401de233568001a4be504000c4e3f7c00840a466c001208013871d67d0803c0800d81213a18800a08000d3032e74801e05d3180044080abf500254080e208052e5001b9c8252080214f09586881f8,
  0x23954004808007c303172c8078b52494000a0800443649218802c0805585002390805a0803ebf011ad480100816efd000384808a08005f30134288006651204003c08f3ac0096080147500118880f008000b302065882f62131fc001c0807b17000744808a080834101302080320fd36c0016080834d015db080f80cc3200042d58ee4007e2a1ca0016208011055225b4827608091450075108036052fb40034294f3c000e080163d0014c0807e035d2c001e2e42a8006408006f16462c0801e081449d0000b480080edacc000a354d2000240c73680036080015b080050900af5d00902a77dc00660861c8b0000c080120804c67000f84807829cde4001405d8d4003c080055171f3bc80c48ccd84032a0812c8f003810801e0800d21002afc80a497768c053811222400480efde40026084c9b10000e0806406f348000c080001308002b33138010026,
  0x870595000068827008000b50800151148a19003c0801c81000fb0800a0a89840090b3f784002a087cdb90000488024d12860002a08009f500507c803e0a8eb001680810967001340813e0c98a4003408089cf005964803608003b3007d10801ad728040028080027723c3ac801e11b8f0001277c6c400a2080001708002ab1bc28901080800b65007cf8802a083de430003fc800e031168002e080563900119480c6080038b08ece081100498400084027ce8026809700801ec08ee90000e1d1cc4000608001331b2c688022080fc3700431480260adf3d7000008804e0a97a4017a080103d0474f880400bc2380020080011b080018d0688e900940d36e001f2080035f00639c80305c412c001415822400960b913800520825d2f000f3c813809c09c005007dbc400fc080f70f0007ac81de0800335007b60803c06c9d80134211880002803e85000da,
  0x800071080011511e60900500f48f800040804bbf005bb080326311ec037e08137cf00365081440802141022348813c08035a1001710805a08709f10000248014035054001008000f1080013713abed003281c170023e2130e400380634640030c069a400d2084d57900004080484cd2f0000604919c00040812c6b002754801208000ad346ba88030126fd800d208002871ca64c801809d3740074086eaa90001548052080083303244882e4029d5000a20bb623d00000481ae080044f0089708008080394d0016c0808e086e2810000cc802408037a300056480a8408e64030208003e533cba880221b471c0042080047f0372c0803e30b254001608000a3057108800c768d80006289bb7c0024029d34000a0800f4f0710a080020275ec001608000f1016d10803203259c00b405212400a2081e60004635bd64007808018c724056480380800bb7010b448216,
  0x7c3c0007e09379ed000034806c64843c012c08003ad02db3c812a02e2c0012e080005303caac82940f8294017264114800a208064a30042e48008081db2100056c80240804417002a8c80526aafb80048080016700bc58806c0f3930007817cdc0003208000c50232e4804608000e301fd108014131438007c08092ab001710808aa0a19c00920d0cb8000a08009eb0a596c81042310ec00a2086706300002880d2085232b00026c80d0d28d24012657b8080494080015d7ee420806a0801ddb179c4c806208005cf016ac8807808257b1000b98802e08367c005a083ac670000d8800e8dd09400881cbe1c002430e79c0026790d6800dc08027e30391b0806010a19000a808005db0b6040803008001670270608014035908004808083dd0077988076080002f080040704cbe5002c1ad0d4003c080253d00c53c80040802e85000f24801a08e810004c,
  0xabb4f3000008835e08006b900330c83aa86604800e8080310903d0c8808008012d10075e8802e22382400560801a890070c080240814e9d000578809608001bb080096b008e9500400806dc30020f4808c083b59d0002b4800642f1a800180738c8001c3756c0005001eda0001c16aaa8002a40a43c006c08000d306cd2c802c0806803002d2c80101efa8c000c02deac00601accac00687d155c0084082337100028c833c08012470132d4806003826c018c0800371080038b00e32d007208006f127e8a0800a080a2b30012e48024053f7c0036080280d0644e883720800d131be3c481580801da500470c801c08244bd0002ac801a038618001006dc0800080808851006a78800c08004fd021d108010084e4ff0000f080a20865e39000054810e443bb000960801183007a64811a0800be9003bd0802c0806d0f000ec88006730c34006a08001cf038298806c08000830b2aa0803e080010d011d148012,
  0x806c55005f68807e560464001608000432088f080a235958c016404f57400b8080015d0197ac80780800551102fe4800e082e02b000508801e1c15cc00487c027c00366899f00028736da00018080013700e9d0800e1494bc0016a23dc8001a087838500010480ee0802353000be8807e080013d17f07c8338095150b00001c833608002332aea408058080052f03c7508002080b1b900355c801c080bc8f0007a4800e1e6998007e08011ef0024ac801e08000d31ee90080185b1b90003c08016d906dd18814a049c6c001c0895e4f00003c803008005770083c4806036956400180806c2b004b0c804a0ab6f0f0000088094071e80006254439400060810ca30001108042059024003a113568000c0802dc50a9560804a08051c10192dc8054031c4c0010a5fda4002c080049300db2c80528020c8004e0bbfa4001e080018d025a70801e01e1bc0086,
  0x800e9505a4b08048cb532000020870903000044800408002dd0114e4809808004253ea8b480340800b1b0058ec815c08001b7049aac80083608240046080059900e92880ce2a49e4049857cac4010e08070ed000280802a080159b0140bc810e108e300010080031d989eb0800c2ebbe8000e2da45c001c08405a7000144801e71a378002a081304b00096c804e04f06800080faac8003c0800409008cf080720aa6bc0082083e3f30001c88090080028100b088805a0ac8a9f00000c80660e6f280020080aa390002d8800a08066cd0100d480e6081458b002438801c08018850cee50802a01dd54006e144bc000965068fc002e08000ef032e68855411d79000a2081df810000c4801c0ca254001e08011fb001cc880480594d800060802f050018248002571208001c08000710b5e00809e1c178c001003f4a4004208003b903552080200801fd30013a08084,
  0x80089b09f0c0815008000e3080013d015ea1003c30d9c800321fe334000490671400320806367006968802408006655dd27080340b7b28002a02e4ac008c031f7c0040082388700042c80860a3bb770000108088080935500d9e0802a084b7630001a4804a2eaa3800c4330090046e05f91c002c13984c047a01d90800100801f9705359880ae0805dad014e14804e080091d0075f080200811ddd000890800ac474fc001a022b28000a3fcfb4000c085be1f000084809e0d8680000a08013571ac55c801e97fd10003608079730037bc80140e15ec000608000bf092db0801c0242580002080089b083dc480e419372c0036080023b006820805815e910000e080445900103480240800c0b11bb4c8004080015b080032b0622450008084d31d00007c803a03408000440a49559000008807e0912ec002202f988002c080931f00ea2080780626f001c0,
  0x86982700021c802a1338d8001208000e33436a4801e080012502c6288002019ff4001299d310001e086127f0000648012a10c50002a0990831000014807001bffc0042080055d3d8b58802a09360c00180800dcd1056cc8072080088300c450807e01b4ec004408004cd0099dc800a08096fd00cdf88200080038b01b848859e465b4c0008171fc40096023960005e08058ff000e94803c2800003a9f52c801a0800209023ed8804e022d2c002a0801e17044408803a15396c00060811aef000a98800808006d9006008801c08000bf08001cf0af8c100900800cc718e3a080780806fe900315080863bcd04005222d5800080080a65d005d8080ac027d08004a08d267f00001c8046074c5800062e476c001254bfb800740800259008ab080462d7cd4035603bde802be02c254016601a79000140f8e1800481caf48005e08006bb00453c801e,
  0x7b1740122080028d1be6f8801e51601c00120b37e7f00000881bc080010f05653081b0080016f06b1508004080038b3911e880502186c80040093c96d0000188078080035f88df28816411ddf0002e7f3b9c04ac0802b97000dfc80120661580004518130001457bba8001e6fdabc00dc8ef17c003c080d0c001e0800035d75b00804e4438740036080215b00e8c88030125748006c08008e91953c080300995a000063e8ddc000e04c6b8006a0207e4022e04b018000c167910003643ebac000c080013d080042703b7cd0002b047e8002a080195b02b97c8006130538000adbfc54004a080e6630022a08060080beb70028a08148100001774e89080b6029e6404c808169df00034480f008912c00060802ba90373488004080062306d6e08090080476f031200802a0815b15000c6c803e4d6150001e024ba40094,
  0x80473502880080780805bc9002d30805a080354100a47c803e081dacb0006a080780812eb300053080880800191a80de080cc0801cb70227e880a809e9b800380847d8500003881180b4978016208000c708001d3011e5d005007a4d4002e0996a2100001881c20ec8d4003e088b6150000c8804808019310aee7880526eb35c00a808000ef3f927c80080c5044002a0fdc3001540807d8f015ca8810a081c0510004ac82b89852bc002208002518a75c080560800a49006f7480180814d85001904802408328e10001e4805e080d7270037208018437df00032050dc40034080034735d834800e0801f990023a8803408000e9091aa08014140ed800044ae83001a0080427d04943083c4080224b084d98800622a5ec0084080071346a6dc8014081123f000d94801601de8000120805fe300129c801a080003d08000b308780900104b6048001e080624100cf54801408006d900e414803c0802f0b02260c800440df7c000c,
  0xdb7e8001c5644b00014108ad8005202760c003209b1b1300002080a80ab8b0006c084ca7b00003880041bc810000c2adcc8001808709f3000198803c02889000561178d40028080014b03cabc8012080011506c2d080140810bb3003478801e0a2f2c000a0803ec5012348804e08c58c000208019b1000ba880280e8278008a080d535000474807a08090070004a0805204d7e40026082438f0001f080ca1861d4007808008e9232bcc80421033f800d40803a79001e80836608b03c001608046b10015a8802c3ea13000705c4db0009608008ef0146f481c45e777c01f601a55002ea0852b41000064801c01faac0024aeef04000e6008c0004608005bf0093b48068263114002408027b301e304800435a1d4003808002cf02f624806a02ff1000121a145c000c0f54840024080028d0066e48066,
  0x815f2300302c80720bf5d000160806b89009f24800c08146b9000144805a0825349001128801e08b5b0700009c800808000c104d134805a08008050516f8800ca61060009601a09c0102080080f001bd081ae0ad4e4034a08006df00580080dc0807063000738803e4f816c015408164e90015e48126087e22d000048801e0819dab00183c800e082595b000080801008014713211e0807e42a6d400182f706c007a01a54000702cd060006c0803aeb058098801808073e500b8c88014085d9c50000d0804001e3f0002008002a5036dd0801e08218ed0005b480c02042240066561ef8000602a92c00480ac43c01ec08029690058b4876827a93400340800c410fe874801e0800821c9330080300800c07001860802a22ca34002a080a459000468801e08004ff0121448014b5b34400100800fb3013a4c8020070dfc001608104bd0007988018080b26d00145880540699300014,
  0x8007cd035f50820e1f4ae4022a080a10500d760800c05d278000a0211ec0044161e5400100c837c006c138dec000603f2e8004a080004f1411fc800a080db1d00174082401aa0c0006e08000830252f480520f12c000442bbea800660d23ac010e1436b00094aef078010e08000970800551027cfd002a08000ef080017b18d5a900360a2654001a1e2d28001808012410044f880101e0078004a08046090004cc802405e31c003c080172300fd3480660801381018928806c053890001c9b2cc800e608001f300abbc807e6feed003c03b5f30005e08008f5004ecc806608000b301b468805a08051890003fc82882bf3ec018208268c900010080060801f51116714804008074410005ac806e154b88004608020e3005a5480900811abb0000cc80360800e351e9780802410f4b8000606f42c00381a62c4004e08000df0800191118b210006,
  0x130944003011412c0024023f4c003208073bd0010308022db9894000c09b7d1100000c801a08761230000a0803c0805ad300be78809408001fd03fa80800604974c006035abc4003610000b550044880184df08800381e03f8004008003f101f0f8800e08082b50004548094080002b0735b4800e218638003a3dceb4015202f0300210080793f002290800485150802f60df1ec001c5b005c006ea2420801140800b3f0033a0802e08075fb00021c80d2080af090001e0800e083e7c01c208000f104b4c08090080298f0144e08010080d0ab004f80805a01ea74005a08003a10040088006047004000c028bfc003c08001bb011ed48006064dd0005c080047f00c8c8804e20f104019608030a3000f3080f004845000ec080a4ef0001b8806608d97d1000074800a0800b570cc6d8805a080cb710020f4803008000710cd794807a08096650016108060,
  0x1909580016023db400600800f7f02b764801e0800269529fe080680809e2d000350803c19d42800dc080013305f6a080ce08031a900062c80a8080792b002af480040869c6500002480da091048300002880460c28bc023008019b50e8a44800a08017b904a088803c03de00002c0832b250005d88024053660003408008ad005598805a01d2d401140802b5500d68c841408037c901c4c4802a08039cd000c6080140c9f58002807db98000808254930000f8801e08193450003148042080195b006ff880be13a1fc000e0802e93000bc080061acdc400040809e3300045c80380801f9100188c802a0a07a8008a19585402280801edd02b8f482ca08010c9004930801c08007452c00e88032080021d006f8c807603ff480048335598004e080010f026124800e08c9be300002080ae080121d000d6c82fa08000e3080015d08ed5100a002d4b0000208013d90026cc80a6235d40002a57a83c0018,
  0x85221300002c80040a0614002408011590a355481b805ce64007c29247c003c08024d9028674817c0800083027d9c800608018b327cd008006080019902764480061d5e9800540801475025dc080301f7360000a02561400a2080ca75001b48803209d694018428b96c01f4080719501d9248114029b5403ae0965f0002226f52c00060f9f60001e0245f400120c2d0000f608006170075848062082e2d30001108052048714006e2fdb50003c2f9ed8006c2af8800034036648003c08003e502dc60801411174800280756a800140800cb507a200806a14f94c00300804937000414800603bac000500537e00148080dfc70015f08122062134006408022bd0de27c82000804fb702743c80d60edd980146080260f007f5480720f5918005e080cf1900087c800c08acd6f00005480060295680020,
  0x8207cd00021c800e081546f000670801212993400280800bdd020f3480020805dd7000428808a0ef32c002a0a44c5b00001084c20801d530859c480f00565840066a4bcc0009411ec08003008011d1016ff880360477cc0024080049300c1d480661387f8003c2eefc0008408004c75b9ae8807213055400060802e9700865880ae08023e30006b4803c080812f00116481940ae5bc001e0800a75120490800c06fde8003c42920000360803ee7000bec802a020440005a0800ac10b192c8028080009708001af02e915002a0801fe7005868805c027710007e080267b000e24805808000a7026a6c800c080e61d0001a481080f4224001e08000df010e6080142ab7e8004c08003550302a08030080336b02160082b89cc990045c4231c800303fc9a8000e7b07cc001266f14800a20800a8b03358480100811bfd00123c802a4f0380000e8fd5bc0018,
  0x80048102b60080160800d1f0034bc805a080dbc70005a0803c11c9e800260800eb101df6c807c0800083114dbc80060800bf5004368802c1b5b00004608000f103b82c80b43d97dc008a100001108000a714d40903cc6a85a000602ccb20001a144bec0004b147dc001a0800e2f0030d0805a0800b2301da04800608005cb00b770800c080187104e928804ca640400284051818021a189444004a024fb0001e08098090031f4807608052ff00f9a8803e0802af103a574806a03e058001211f8a400183c97ec00bc438064000c0800727002f5c806608010e70209388006281914000407293c005408008150047dc807a080fb170002f88022aee39400240804c7300030c80200803d9100139481b4081a2c1000a5c807e080377f00211880c21b44a4024a080010d014b508008311840002e0808717005cac8020080069d055244801e080012504805880b408000e502f080800a,
  0x836f370002e4802a10842800167d342400aa7272b80054bc5720002e083239900017482240804f870105ac807e0800d853d25008004080eadf002b08803e0800c9d0a72e4801c65beb40024080100300bdb480060e45d0005009b9b410000108012080eaad006cc4807e080183500c430801e020ffc0072080007122811083700aac70022e29e9ec00c2088661b000070803a08042dd003b04801a08019cf00788880361bd48c002e4b162000360801795018d5c806e0a29433000008801208147a100175c800a080085106cde08012259f5c00486a9c44000208009a90fb6c8800a01bccc00660800eb9564b2880cc100003d258390805608011c5024974803c64d98c0042080730d00fc5882b00896cb300004881d608ab6c00060be61000f05f66b000062ef84c01f808017f300db048102080553d00053080b201f464000c05e1f400de080082764e5e8802c,
  0x6e2340018b16134000a22b678005c083b62100029082040585e80120484a4800b4060bc000407f9d40002a02028c004e080565f01245080020802e1900119c801c080033b00f324800c0e8bcc0074033a04000a02c100007808035b70004b080507fe3b0003c0563d8000a080411500765c80540b2b3c004e080065b070aa081742107f80044080163900c290809c0803c71000a88814e0807655012a2c8282080011b0577c880ae0806f11004a048090080074f03372c80080ca684001e08028670032f08070cbe2f002f4b7dc0800324fd11c00a649f0f8001a080398300646480840802abb000f0480240802597000a1c80480802f7d000b2c8078999cc40052cbde7000de11712c0018080368f02ef7480060802947001878802c0801ec1024e6080360cd55b5000004801e9f71c800600801eef02e67880a608632150001bc8128,
  0x3544cc0046a8acc8000c08008dd00c060808a08002570286a4801e080235100fc3080cc05938800540212d0006808cbe2d000080806c8a7988005ac0182c005841c694025408028c1002654802807ba1403aa100d08016608007f700d854807a080a8050004b8800a08020ab02046c804e5050c8008003f328003c080143311cb108018246ca00016023ebc00380842fb50001cc8066215eb8002a0a324400ba0803f7d011170801e0800a57001f548058082427b00014481261b22c800064985c4008c08041ef000be480a222fd3000ee08012d120d84c821e080023301f018815479077000180316e000720800ddb02202c80380800623206204804c08005db00d2b48008080a4d10053a4800c08081af006c5c80a2072dd8005809b3e8003c03e3a00050080020b080025701810101c00805b67000a80826602782c001008002e7006fe48014,
  0x801da500263480542530d4008c08bdd9100005c801205bc4000ac09c4be70000188054080121f010ec0800c285bb800780805abb0018d880182be8b8005a0804e2b00192c8024081984005c036d4c00307631e400be08008db02ef6880fe08004090135f4819e0407c000f0080aa810036a0812408007610052f88200082570f00006880520800b5d00e3ac80603122ac003e092df8008808134d700010880ce12c634006a082fc800140807bd300203080160818a310004148042080077984f5a0804865ef500078080335b050be0803208250810005b48052064c9800840cced000080802bf303a6c080d008001f72e78e0800c080175d0033d88002251c5c003c08023c90072a4824c412204010e14703804540800f31007ad0802c2b8ad8001c0801511014d6080440a47b8001c08032cb002d60803c054018001a03d1b400d60802da10034388002,
  0xc19de30000048006bfb678006a3dc23c00622918e0003c120a78007011acd8000c0800449020190801a07690400540b9a2c00300627140036b77fe8010e08006df028b648006080170f0024e08046082f6770000b4802c080085104c08481da93aa7801b4082132b000ea082880801b4106f210800209521c001e14b75000b40819b8005e02750400c208028bb001a98811e072d5c00aa0801a11000d28804208360d1000044806a0800ed10b6940802608043c700d0b480283d8e0400420801003001ce080440818397000778811808006ad1daf18807408001673fb7808088080d489001cb080087d01a0002408bb0af000038802e07d7fc00147c87ac0004d3f85400420872e0b00004881f4080007f0b5060845c080091d378098812611516c003c15cc4400040be8cc002003a354001c080ccd10002f4800608018d100c94880ba,
  0x80033708951881120800d8504a2bc8002080092b023320804e10f064008e08082f1002238822a081624f00018483ba0800fd31e6a60801e0399440042083a2470004a0800408001b1086e6880063b7684004a01bd88001608005cf13d6348026045200002e08000e9029754801e023688000808799b700003880580800b5701c908802a083589100075c802496b42400209d213c003a2d08880042080002b12720c80620c75d0005aa69f8400de1a67e00064c2d0480030307d88003c06c6000044080006b4250188058080020b165858854c1633b00012080bb5b00171c81560800557850c2081e008047bf00efa0800e116d740090155ce4002a0870b00060168d70005408009717af1b880109e81580014137ae0001608836dd0000e480080806c910002bc80280a0b54008090c9c4000cb30f24000413bd140158,
  0xac2849000008800a095ff400082bf354000c15405400760800af30b7b10807208006d310fcec80a80801c270993fc826c0809a2500065c80c40803bcb030dbc801a0800209080030501dd89002207322400180822487000cfc80481c47e4002c08045ef00a3cc802a081596700020880e4080e3d10002508016a8fb4c000e3cee78001808001fdbeb9388048024f68007808d8409000028800436d7d0001e080795700575480383a703c0040080cc2b00054c800e0801565003b6885a4080009d5ac42081a608034a502b43c802218e1300018bc0a60009ed87fac000a08110830000f080da0d0f54006a0803dbb002748801a180009703b2f4800c08d394500001c804c6d96d400ae08001eb08002a5017f2900bc083450b000050808a07804400160830ad30008708012030c9c002a5a0ac800020590fc004e5728a8001c0801619036e40800603a3bc0086080023b08008f90066890150,
  0x80002f11095480280800c11252b64804408002230a231c821c080561500124c8022081a08d000108803e080dc9f00019c8042080157f001a1881ce0809c4d0078ec84bc190d44001c09788ef00000c80420aa478003c080010102d9f080060808eeb000c9c801276770000261fec44001c1913040072080005908000893657d9002a080169705c3948050081064500434c81029b57600058086970003001ab5000ba080051b6de4a4807e080093500cc60800c0801a2300fb58800608018b30017dc800e0800a6701a8a0803c051b48001e40a06c0012080028301c4f881380800af100f908801c061da00066081313900057c8092080059f0043f080480800233008f20801853d050009a061e2400ec0802e93000554804601abc802d04fa4180414080006708005e702475100020802a8900143c80040a0074001802841c006008009f718fe94800e08010030568a88066080b5fd002b0c8016080146f007ec08014,
  0x8000651551e4800208004930057e08012c177440054080035500b98480420835f0b0000508046081614700198c80a40800c0707fed48010080031d030264823a02adc803aa77039c00480800cf707c7a480040523bc000808008db002dd480a00800e8700abfc8030cd9efc00b60802467002fe0802a02668c0006092680005a082872300058c80340bdce400202b67240004080e58b0017f480060800fd10251d0805a0808a4900233480fe2f9f600118094b9000c81875a0002808020c3002730817c08026ad00989883700861b4f000228804a2791f400960b0098005807e4c8001208a2671000024800e080d397000598801c387cf0002c08020650011d88046b2061400ba080016102f058810e08059e3001a04802a08001a50148f880e60806511000274800c08113ef0001e48078596254001c0801093032afc802408025ab0024fc802a0801d8901536080981f58900012,
  0x8006fd45a87883e6132d1c01d40800233018f4c805806069c001a0803fe90326508010080281b005730803208077ef00c4f48022080072700eb38801a0802f5100ce2c80b204a250000e3c061c00420817113002c50809a08a42c00a80800b03b02944803608004c70dce00807808003a96c8430801a02f4a4009a8c9ce8009e6192140060085539700013c804c0208ec001e0926880054080098523b71080364106ac0006080031d080036d007669007a3334ac014e139c68021015b47800c6080009702cfc4803cb4ee5c00980801d71000a4c811e0209580074024490013208009ef00a1a4826a2cb928009a07ff2c002a0800071035670806808000b308002590ec1210040237d20001a080661d01edb480286fe7b400200800955001cfc800a0502080084080083f0d68c0803808ed5f5000010800c0802c8100057882aaaa516400d20800b8d008940804e,
  0x81600f0000e4802003553400a201a890002457edf800060800ce572ab2c801c08001071878fc81163c61580036cac7e400907ec394001608112e5002580801e080009d63aca4802c4fcbac005e0576f0004aa7d16400160801aab006750804e096f2400500800e214690b4803a0f30c00140080289f002bc083cc01dd98013808012bf001708801c01cb0000a207059c0006083b1590000f080180819499001080806809d090f00001080a640ee6401ac7a230c003408026f5005cdc801e2afd08000809eab4300000880120856a9b00008c800a0243600014080007110b968801677133c0026080253d00d480804008001cd03f0008018080062f0071d0805a0800b3f004f5c802ad3ba080036080059507f55480a4076f54003408007d3006edc815c0953a5500002480480800c9100af1480e00802881006f5c81020800241023260803c14daa80070,
  0x80001308003371775c90052090ef40014085b6570000448028080011908002650ab4ed001a08050a1006008811e4072bc0194083772900010c8034223a94004830f99c000c0802cad02fd8480120806c2b008f40802a201a2c0036a7ef800074100017500a5388018b9a6e80010080c0b3000df883aa08048f7000cec8174083214d0000d4808a705d5800a014515800500801241093a28802e0800b1501634481280801e01063dc4802409076f900001480ee0801a511a689881d6265594002408012312569dc800a3800003b89140c0060c024c000c080019108001bb00aa4d002a0802b8d016ae8800608003cb099084803e080038b0998c080520dbb4c004202e4280026080037705fb1c806608000d30127008016080004908003b30cd585009810bb9c00643aa7fc0062080181300b558803a5d0e9401e0080dd3900387c8018080410b00080482c408002f90075848272084ff850000688066080156702e75c803a95e218014a,
  0x1053cc00060800cb5010d40800e080017ba42514800c0601340018080e46d0032cc8022080df4b004728806c104dc0006e08010a512db948250080010108001f703d6d5008c080023301f64c812a094db804fe034b3c001408000e310d80c800404773c004e08000e91c60b0803c03dab8007a08192bb000364800601c358002a30f674005808002ef0091a48074080581500040c801001a6940044080b735004964807201e9a00012080094306fc5c800408002c50136d4800e0800b5104d76880180b62b80034080040f0042c0803c08002650288a88032081d771000b4480dc080be09000b4c801e080097791053080680815ccd002b60806408e821d00001881ee91405c021c08004c701501482220805e85002380845c08031030031a8805808c73e7000018801e07cddc0038081b0110000f480285e96bc000c1e2364000c0801837015c2480120800089031128800289cf8c002e08359630006a88020,
  0x8009eb222e54801008008db001a04804801cb6c006c17d234002a080010f0cb5b080b61186ac001c02a63c01ec06d1c403bc0832840102080b5e70068a88006080a379000184800a3c9528005008007bb0a058880960fa91c0024080544100517c812c0800dab1911bc803609b2a3b000020802219b63c000669fcf0000801f1c0000608026dd0a8c3480823623d000541091880026080adc300619480d0080135d02a39c802a08000a3080014b1b08290090300000367a49880320803b1b008ac4804608c2441000018801401c510004c9d4bf800320423c40106080035b064338809c08021e900105083380808bd5004fa080a00415e001dc0802ab9000e98822c3975f0000e0801da500908c802ad9a12000d008005512775008020169040006408009ef0090d8800816af980082d95ccc00680500ec00162eac88004208314650001a4800c,
  0x8030670120c0804803f810000c10000130800035940c6900ce01f3c4006c434074005417599c034e080061735d8e0808409c60800220802e6f008934813e031698007e0561fc001a088975f0001288076080079f383184808c04588c01b6080064706fa18800a08005770094d48008309d1c000c080c065000d0c800a04d23800782e71d80054231a5000440801ddb000b48803401b6600054330e88004208019810af14c803c29940c001e08022e10027c0807e0752c4006c0446ac002a11e9c8004a080340f00cdfc807e08000bf08000c502bb8901b008086a700225882d60800e1d01ae0c80d80809f3b000274801c17a18c00022ca59000540801da700d3a8807008029d70017e88030136518005608e679d00001c800a1ad19800780834de900022880060803161016b848078080026564e36c80e608014e3000b908034085c7c10001c880fc1feab00032,
  0x801ee300231c806208016db27cac080ac080018d2fc388821603f48c0068080a46900178c802a084ff810000688010b4f1680134080b53f000d90826407a82802760dfafc00180390ec002e11c790000e43602400100800eb1001464803204ef7000a0080052f239f1080440a767800c00803fad0092188004085437d000060804208005db06f7d48036056850003008387fb0005d0801e080013701f884801298f49003200841f3500055080160dd04c00060ffd6800320915d4017406acac03dc0800665006bf480360abdf800240808ca7005880802a0801dd700416480263694600034d03ab8004a0e5b74003a0924a6b00003080080800a3110bee0802808004eb005cd0817a080092b069b4c8032142948001e7a735c0006cccdd000120831b470001848042080247f048e78814e7d55fc0002080059f013d18804c0312900168,
  0x8001af02d234804408fecb7000014801c1010ac002a0c98880002080138100262c80c410d49c01da080b2a9003af880a805683800540804f490005708438080025f00c240800608083e90016bc800e054a580024080673f000230801c080097701c6c8802c0b9cc0001201ed0c00120800bfb030c688046bb91dc0192bee2b801e80f54f8007c0800757015780802601e76c004608026dd000d9880022c29fc000615e4c800180801cf9038258814a080149f15346c811a08085d5000220800408176ad0004f8801a081125500091480760f9438004e16dc1c00d40805243007f04809c08162df000404805e3ec640003e080086901802c81660800101028f98833602cdb400320803d33000698805a03854c002e6b794800c606f6240090887f7c000608263cb000060802c0803b53002108809c0e8070001608009f734f6d4802069820c0070,
  0x804b0b000ad880c00800c5f002128802408047c302f12080820800035080028313c89d01c40cf46c010c0804799000384819401ee8c02800802d890006e48026081ecc70001a8803008ab7e10000288016080b11d00069c801e08001c9052ec0800608000354bd88480020365b0001c2428f800542378d0003c080011b011fe8806c080134505d4808026080f89f003b6c80360801c2703a3a88028218ad8001e6a0f5c0050080dd7d00012481ce0804c4b00040081260426a402940800e6b03c04c8046144c0000681c1950002808496eb000060800c44b968008a0804b25010014805a08000250f5d008030080926b0001e0803e02309c000a08003d10317d0803c08001bb068e38800c0801ef71852808090080085d0035a0816e065a9c0044080f5fb001ab4807608000830ec4f0806c08001b708002f900c0d900360800f5b0a85048038080153d07d49480420851b87000268807e08012b304cdec801c045414001e0fe1480036,
  0x226540030080e37500167c801e081740100023880101826880048080022300aed8807208004a320e7948024030d2c00da8d11c800361e04e40010081102d00122480748f812c00be0800c91012c1881586598d8007208877d900001c831e080004f056e28803a0895e5d00006c805028404400de211768010e153a4c005e081e76f000630803055e7b000020bea6c00a80573c4003408002bd38f19c80380285dc002208000c107db80808c01fe68006c08034a50006b0801008004270207f0802a080a8370042cc800c0a3025700000c804e0853a2900016880c008009590927d8817408000352eec0080e4312be80092080374900055483c00288c4001e2553e8004208004270cd24c800a84e4c0007208016a9000e1c800c080fde5000e4c80300800a7b041a9c8002085cbf10000a080120822b970000748018037a9c004c080040913e8dc800608107c30010088080,
  0x2a42b4002c0800c0700b59c8028080597b000b94801e451a400078084f375000090802a08009050088a4805c02ae8c000609e57800162fbd0401020808d0d0001c8803c14c1300038080099b001be080220f5cac001a080236b038ea8816e0965ba500001481d8278f7c01a608000c105ce308054080040901ac1880700244c800bc3175f0018012d8d001980802cff0173e0803601f15c00c40813607000f3c80122523d800180719e800060906039000024800e982430002ac55dec000a05dcd800960894069000024801408006790d004c809a903540000208008270fadd4801617a870000c039a68001e0813ae300090c804e10eba000600801b3b000a2084ee9e224400540a022c002e0a398000c0080006b08001af05f10100b0d168a0015a08138ef000b6480140fda5400048411f400c00805471000a8c802c,
  0x5e70400900801a6b01895480ec4312b400660801393004f4880a8565ec8001c3f189000b45d7ff8005c3d22f00036035bac003a07737000123ddde40108080de0b00024c817608000a703b930837c080247d0e49a8805420379000b03c217000c008039bb018050801c080087102a648803e08000a3080026915f0c5003408009590285e480060802803000ac88050235f280090bbf208004208006d30d343c80dc0db72c00260801d75169940806a028bfc00304cb32400061e8280007408179b9001aa88028081a147000738800e051034005a03e94800ccc51fe0032206ddac007e08001cd67f3e0803027ad4000a404ceb8012a091993f00003c80aa08003fb0800407013331020a26505400700800313004af48026062dd0001208046f90025e4803a080813b000f4880b603bf74006416e8c4008c080786d0008d48004,
  0x80079d0024308060080008345a6508044080068502c9d8802e08008cb2deeec807e05217000780800599004560801801a79000a403aeb8003408003b92ab700802c63a898000a020eec0062043e1003c6301ea400041fe6b4002a2743c800443948a0005211a98400f00961eb100000c80aa082a815000ce8801c0e007000f0baacb000480803f790028e0800e08064ab000bfc800608a0de700005880120800bc3177f4c808e03907801282248b8002a082835d00005c80be223158000c088fadd0000c0801447445800403e350801fe04116c00182d38ac0056bf97400060080458f009700804c08022030083b88134a25c00045c08403ff000038801c080002b0822f0c026083401f0003ac801608624b500013880060801a1700312c802c16843400160800ae788a5388038080f3d1001b088054080002550015080363b88740034,
  0x80127d0018088004100006b08f6a0806008066b90022208002073c6c0082080555b000438804e14025c002a0dc0c802fa0801505007a7c8014080ab710002b4858c080288107a8748006080a387002c588006081a957000114803c0800455031fbc803203f1c0001808002dd00c8b0800a04088400f226d478001203bd5c002e08007eb022098801a0800377045ac48054081a7d300018480400800b651302b48038080bdef001a9c803003521c003a08001071180c880ae0800f4f0054cc80080fbbcc0024079c5400060396580078080cfc50002c880763291cc000210677800be08119ad000984801a08000b3080061f034739043808004c7036e4880700805cdd001308832c08000614a2480807203ffbc003c02764c0004389fac002608b4845000050800408000b502b3f8800608000f1021b4c8020028c040034080aa5d0001bc802c08013eb08b0f4808808643c00180808c470050948006,
  0x8017c900f33c8050080010f0800223032da5002811e26c002c16f9dc0022080993b0041e8803e1286ec0010080092505b5cc801e0801cc910095080480a7ca0000204841c00ba0e6668000401db20003c34cc3800545c388000480e4ed001744f00f800500785d8004c08000f1080044302db7100d4061aa8002808004a90114188134080125300f950838a05a8b400f04ef70400b408edbbf00004c80e408310a50003dc8010080015d091b2480604a17d40012083a325000138800c169dd0002c080cc0d0019e8801608003011713e4801e0804067012390801e080e53f003bc48098206164007001eabc0024051aa4004e0800fd1002ac08072933dec001a0801619002fc88060a94e4800a80802b6f0c59788010080224b0938b8805a080089b0fe45480420315c000a8106c50001a0331c4009608038dd006890809054c0d00024,
  0x29628c0014080006104297c800c0806fb5016f04807808056ad0032cc805acda2e8006008001f31b6cc8816c080398b0017a0801459cbb800405b2258003608007ed00294c803e0800a3141cdd0814a08006557a1d2482881212dc003409b7c3900000c808a3b64f0015601a18400080812cf1000b84800a080240b11c2208012080008b1fe6cc80540800503901fd4801e0800d550090a880c606588c001a085246500023881120836c4003e0802fe70205d880d0149d18008c080172722108082a008002950b04408012bf9cd40070080698302061c80620285f8002e22478400060f1f50005a0800e7105ba34804e08080410006c080263caf3c004e08005a7011bb880b8303fd8006e02c194008804364400140807cf7003f4c828e0801ba7005308803c08e09ab000040833a08498b500006c80020801625008d6880161932840012082b5d7000078800208f0b7d0000448070,
  0x80156b01755080020801f91001334809408020650af7ac804804170c00721227f000560801597021ab4800a080681100e310830604c6a400540bb71c00380801003003554806a2fd1f80132020bd4017a080016104e9c0803c0dd71800ce136984004c1395fc000e08007f7181628803c0800aed054e808006080095f00cddc801e4384880030082babd0003388132080183b016a2c803a54de00042608005b31cae2c801a08002f902d280801608005d5002f348074a8548c0066041320005a2b091c00300802b990010ac8004a416fc0006080175d012828803e625dcc0064080009d033cfc800e09cb415000008807e080399b0006f4803c08195df0001cc8022080038f0058e080620807baf0036a4803c672bec005a081314d0035f08064080025127af6880208c35a8002289c7b400aa023470002808008ad019680802a07658400320800acf00bb588016,
  0x8004d5028704800808594650001cc807007872c001e08011c5134a00803c08016af013c98806c0818b650000f080900810d21001350801a08001bb0f2d8c8052080010f0140888008749398000c08081050040f0806402191800500c2578005209c00c009e080033d2133b8808e8cdf24002408000a7389eec80509f56b400181333ac0024080041bb10814803410ab2c0006032bf800aa28ff7c000c08017bf097dec803608003736f77808030d911a0003c0800d8d032f68801208061f101444c800c8c950c00640801ddb07997480841fdba4028408047cb00872c84983d5e6c001c040cec000801e85c00121b6bf8000c0800d852e09a0800a0f10a400c84da044001608337000020805117001a44801292d2c8008a080e9330030ac8198094d46f00002c8016081b3dd000f78803c80ca0000180800833018d50801e0804061000d448012,
  0x80279b000714834239ddb80044080011932a8c08030b2ad2000480800925032d70800c08084a9007768801c080010d080020b0214810030085f50d000060806e05c554002a878c5000480950afd0000208012039d640012080127102f8a8803c2ec1200006089f679000074802e080038b037a28803208000c108001e7196b1d00340903b4001e08052ab031b90804809c8a0001ed44e040032393b0000ea7ec4ac015a0c3cd802ac0807d630022e0803e08000e508003c7015a550012080043f050480807c080468b02aa68805c054250005e237bdc002c0800cf1044b0c807006bed401b2080a09d0007488150045e38005a13df1400220800305040e6080320259b400221695780098081ee11000188805e08000a341fcf480540801ab115eb5c804e0802329073b18801408345eb0000a080486940700556080103d003d8c80240800293007674815e08000e90d30a0802e5510f4000c,
  0x246f4c000611a0f800640800f07001950802a11fa2400244998fc007e080009d1ce108800621ddc400542202b4000661ee280008083447d0000888046080082901ffbc802a0801d53032208806c42b250040a9aa75c001c080010f021084800e08055fd001ac88004079980004208093dd002dfc804e08065c50067e0802605873c001608015cd2fac7880c008140f3000df8806c080199300153080c603249c0002076a0001007d4000001e0803aa9001a34803ed6bde8002806f018000e2ca0ac00e4039a7c01f204e9d0005e1e678c0008082f36b000694801c01ae8c006208103c30000e8803608018670b9bdc8034819c6c0024081a53f0003fc802a175968001201b1d4000e0f75280010080001d08cd48804402c5d0003c01ad68007008001b1071d1880d2081e71f0001a480e408011d112410483c0,
  0x5290d0001c05c508000c1aa840007a0801ef70018a4803c080074515dd74801cd7598c001a08004451acdf8805e08313690000cc803c417e3401340c1d54017202f9b8049e305574034e082924b00075080323de8b40082080005308000892135e90024080032b004b6080500800d4f0524c08030022b200030a7f080005402943800240804eaf0019f0803c1c49680004080080f073b3080260802501003ff480120801b3707c7e080120801f4900a31c80161e02d000320801297068dbc8036200d80000a0555cc000e0800a6100a5708040080033d058d7080c60801e2513392c80b6080008b08001b10293a901c008026b304d148802c0800287006a0080400801163027180801e0800e6b0010148002201d4005280800c6d012250806c0a2c28018620eebc005e080006d080007f15e8b100500800de7004630802e047e74000e080474d037d68800a0da604000608045ad0031f8801a,
  0x8185ef00228c80d408002330800581008e1d00043e45dc00060edc60002c080008b08000a70e8e39002408001011f07c080521b04d4000808072e3000c4480700a158c00da17c57800a2020c6c00061118d8004c04df1000080807f8d001d80804e0678a4017a02a1100082080ebc1000144817c0b78b400400a06bd900000c803c08006530035dc802a08000e9468dc8801821f1f80024081a4c500111080e62981840028142e9c047a485ee000900815db7002700802608075a100838c801e0ef0980174026d70001e02792c00ae08017090027e8800a08102ad002604807a4e9530021497327800ba0402e4005c08000d30a2f1c803c080011b080059f01fd250052080fd310001808006080077900291c80029d7ab0002a08078d300a174801208001e708003fb025469001c020ac0003c08000a706da2880740a7020005a08afbc00060803d97000aa08048,
  0x1e8bdc006a0f54d8000c080856f003b40801408012cd04a488802e073e840042026298006208762ef000044801e024f08000a387c24001a06b750004009271ed000030800608001b142e40c8038080b005004d9c82bc080224b00c624827e13288000dc080375d017508806e0978bbb00001c806c0800c5b0908e4803a2d95a0004808001e70d9cb08090080033b018390801808004690318c08072246aa400a8080017530f26481d0080c1bd0025dc807608012bf06330080060bedc4001a319f40004223cfbc003c080919d00698c803606f5f80064080263f02d3308012332c040030061bfc00320800283008368801c081dfd1000db0803e14620c01b62c246800d6080337300267c804415115c006608271130003288076ae728403d4080001708009890a279d01ea08003470800371012a21001e080291101fe3c80021e96e0001c08014e30019c880200a6f70100000880a6,
  0x1b6ac000f00801613000e6082c8080041b104e50806e7c058c003408001e701bb1c80600811f6f00030c80180714240008080312700365c803a081375300025880184fa598000e08006b92cf5f4802e093450004e3ebfec00b00cd2ec00fa08004e101bd80808c08579fb00009880961241e4007e08de31100004080363c38ec005ebdcee800840936ec500003080720800bdd0302c481e608000e37558e080f608105730003fc812e6820e80058084239500007880c6080411503c4a480020802cdb001dd880ca05fdb400140800fd11ff304806c10edfc0046138558004aab923c00600873b050001048046023c5802ca09f9f2b00000c80d212de60000e064cac001008018e5205164801426ceb4004008004fd01c0ec805c0800061080007f0fed95003cbd4afc001e08ca81d000050801c205668008c08039fb00110083c008191cb000680815608000a708000e9044f850054,
  0x3edbd400280807c8b005ebc8006080221b0da160800c080095f081a68807a36dde400040219cc00660800043038400803608006b90de7a4801a0805675001ea0805a74381c00225a6918004e8229e40012481db801380800f4f66ff78822e0805803000654802c50ce3400b471161c002e08007270021c081040800017080010d21572900b20cf71400180e135400600800d2b0306b480d208000b308000b5550bc1001a0e92cc001008006bb16c86c83b404eec40032025e20000c020ff8000a06d254003e84a1a8005a15dd540046021468002408065a5000630803207dd14004c088004100006c801a080035b080098f0049c1000c0816d7b0003b880420802dc50033dc802207d8e000200804cf1000c208030081c0e1000340807e32553400cc0905209000044822608010c943a9a081c40800a75006f5880541f903001181000029080004f10f081000608b7b63000084801a,
  0x800f6b0f77208006080e61d0001848012080b8d50009708034080024b3a70b8802408001b716b48080080800c0704ca50802202015400ba559cf8005c0800bb9743b00818609ed68b000014801602b66800423f0954004284b64000a40800f29014be88010080038b01f368801e4d4b7c00560885aad000050801608008dd2dac8c8014081240900049480a6029010007808003fb06f2a0802c08c1c8001c0ed210001e32715c00e60800b930151a88174080101f002e608070080018508005cb00b28100180800e35017010809602573400426dcce00008036110001e08070cf001b7c804c03ff9c000e08037d501cb2080460aba5c00240800e7500267c803c080008308000e90c0d2d001e24ca080006b21eec00060800ae543710080120803941011cf484b21f3768006c259820003c0b8a6800420bbf0c0004519684000c08000df15e064800202408000a2,
  0x81cbd900078080c80803ed7003c50801e08011c300170c80d2080f17b000410807c0800e1d004728801e08373eb00015c802602bf100046080050bcefa9c80300800c0b0047f4803e0801843005e78803c0802a13000bb0803c366008005808c7f9d000078812e0805491006ae480a2080002b080009d2d02490022080007f37bda4830208014d50288a083c608181f700022c800a636c000014080526d0028588054080281b02917081b008c9a3f000050803406b568003e080922f002ca48042080266504bd48801608051f50197ac801208029c30009d8803ea8f974002a0800287080057700fc99000a597f240012038df0001208042050003fc805a9802380048346ff800020803a27000454802401f34c00d608002bd005b5080f8080003b08000c134dcc102b00803059071520800c08003350eae58801e08980b900009c80666abcc0002408000a3018678807208012fd00eb2c80b408000710293348224080ee81001514822e0804c7f033bf881981c5c38003c,
  0x183e60006608015b50054ec8022639c3000080801951008cc0801008008dd61e060802a01bd14002605c20000168f9454001e08001cf0a68d8802c05dbc000a616560c002a06e760000608007f700345c800250e5b0000c081afe30000f880a20d642c0004291bc4006608030290394e080f802a3b003c6080c49900133c807c61c11c00060804a81007fe0803c5470980018092b3ab00001880540804b770014d080121de2b40030080440b00abe4801e0800101679590825808016e5018960801808012470174f080140800dff001a98803a08003ad08fc6480261791080060080006b562a1880280844807000048814004a2a80148d25a18002007db28000608a284d0000dc807808026ad014294800c0252dc001e0cf80800168453f40146277ae0001c080014b1f66f880723777b400783d4de4001a3ace200070,
  0xa53eac017a0812ec9000ca8807239fc6c0074080038b07501c80180801247004d2c8060baa1e400360374e0005e08009e3002004805a080044900a650803808002578302008060080737f0006408066081328f00034c803c80caa4001254c74800760800f4f655434804208340630006a8801e1700f40056085088b00028080d0081bfd900192080ce03863c00460800281007188809e08002d71dff3c803a0802b6f0164b88020080cb35000d8881de081ce8b00065480360800dd34c1520803c0bafd801d008005652fec5880a608a939d00005480ae080012501fda08054196b7800140b2d30002a08019ed000db480460231f00092080df5500010480462d9d800072676f1400500800a9300181483ca0e5fc800681634780006080762d000b1480107a2ca4007a1800011194e78806c26426000760804ad5019b9c800e080362300a7488024080016100d5d080460800053618a7483f2,
  0x5f2614001a08000830cde1080188c59400012a724bc004e81d580000408d9a8001234a22c00600809af300017480cc0806ff50009fc80c6080743f003b1080b60745ac015a0527700078080904100402080023a555c000a080238f0007f8808c08034810005f0803608011d7003f8c8384103c8401868ad8d001a208000d309d1c4800208364c30005d880460802753005a9c80122d5298001a02365c001608001378fb7b8804408016db036a70805a0841963000184805e022860006208010f3001b1c8012daefd800b408002e394e61080c008002d71038d0801608002930123e48006244a58000e062fec009c080780700f6ac80e8025ecc005a039a80003008000df08001b70194a1000687096c0042080215b0249f080780822237000d20803c03d7e800a208002ef009174820a080003dc07530803c0801feb0561488008d85758004235c8b401e4,
  0x6036d80008566918005899ee98003215155c000c02cd94007208001750254d88004099e700038136de0006c24e1f800282030580156d56f6c01ac210b0c029a08017d500fb8080a0080b6470009c080560801e17003c04805832a6b400261e46780082080564d00198c803c0802b99000bf48026080305b000df0803c08003f10477888006664f1c002808001a3056b8c801e08002a100dbc0817c04fd48011e084453700003c8030506fc4002a08046e5020aa8800c080299b00b34080500815f6b0021a0804608007453b64e4807a080018501d020809c0802b8d0039588036793a3c000408001af1dc4848020080344502833480460800029080004f806719037208112cf000c3c810a080bcb7006e30800651affc00f6080443b0148e88084080020b06afd0801c6eaac8008ccbfde000be5b712402de08093010018588018d7dcb8003c0800209939d00802e,
  0x80014b00cb9c80069297d000a0080284907995080260854c970000ac80340800779013c2c8008080fabb00313c806a080625300b05880420800e09182e148018752f64005a08005e729a990826a01ac64008c080286100232c801008001fd025d1c8086085382b000038807e14aacc005ec643e00096024fe4052408000d30e7cdc800c0883c400160e3568002421d32000a208001391e030c801e08005cf100860804a32d3d40012073498000632e61c00240c90ac00102f84c40008258404006608088850003e880543e78b0000a044424001416280c00300802d1d004c4c8010080006d059a84803e0805dad0005c8801c08000a3080030104ee41004a91f60c01ce08019fd002b108114366fc800586c28c80174080122b00d6b0829c0800ec350cd0881f60802d890a959c806c08015492f59448072024870001a089844100001c8010032d240012,
  0x4dac0001a4e70ac001e07e2f00034080b0b10045d880c6b25c0c000c080121d0839dc800c0802aeb055ddc80669fc1e00080080065b2364e084020821fb3000694848c09709c000c080dbad00493c809466741c006c0801b59010eb480180801f3906600c803247c648004c1d9700001801ab500032c603ec002808003b302052c803203f1b800540804f670006d0806001fe10001e0fade40046048e5800121cac3400840cf834001208020ab00af0880080801e2514d1d880280800fe90daef8801e03a8cc000c08023350008f4801a08036d104427080a00855eaf00003080540512580066080078b0026f48090c610bc01280f727c012a022c0800245cbfb0000615d7dc006c04310400a20e08c80236080127100ccec84260810a33000110800a080145910fac4808a2cafd80050080005908002dd10b7d90036,
  0x34c98003e0800241068894805401f3cc00d6080013903c4f883ae0800d03002904804802fb4400da11d7a800b231aa3c002008194990001f480120800049080008904b5c1005e0e38d4003e08001fd067298801809bfd0300000880040be770002a0d835400f80801a8900f4f4817e080532301f05080263c3cbc003a080010f00d89080364d7b0401860808321000df8805008185f50005f8804208011e7023f3c8028080079d0049d482f00b817bd000004825602b818002a0887fd90000e4800808000650800067b56b5d005a4165400078080ba5f000f50801808000b5080013d2675210010080061700bb80800c080314b006b888032091eac00c60800a67073f2881f60ebc8c0014024d3c001208000971ff54080760810d930008f4804208007d3001d70804201b06c00620800c5f20ad58809c080049d9b4b308060084dab9000190804e1ce85c002a3bd62000040ab37800120803551000d74805a,
  0x827b6f0000e8802e0801dd702d8c4812803c604006c08280d300031c80520851a1b0000f080c814032000d6080011500dbfc80f008000b3080013318ec0500502fe5dc001008040b1003f84800c08001c100c78c8032080020b06da0880e4309cb000660346b4010215f7c0052609bf4c001a123bc000e2031ac4002c525fd4003a1e135000242a1608003c080ba790067b080140800fd32ddb0880241e1e80001e086769d000094813c08008e90265d4810e080006510d790802072ff50001c08022e50018d8805408070cf0106b08038080654d0006e080342b3278006e0802cb30081ac8172c03c1800141ccc90001097ac100002caf3dc00ae080150b041890800406b928002a08034f1001cd4817abd990000022536f400161f5870000c078eb800061232ac014a0800f17284358818605f85c0044080b8c70002148046,
  0x8057b5001c708162082820b0009dc801c1076ac00ec47012c00400806b89000eac801213e7c8029c158c80001e08005a70092fc802808001a308001cf0121a5002a0800cfb240ea0801206df140042080006b02dc48801e20fde4001a080317304e77880660800f43013c3480d20806e3b000b9882d00802419000bc88178432f4800c002c1780050053138000408002e331842080180cd8300050080163d0706d0800646c9fc0028080d825001ac4802408000d30f614480500c6c140214080063d01601480de081dff5000a6880440802d4d0044e08006569144008208007cd27ff90804276269c017c0827e950000a4831c06282c00aa0800aab048238802a153b74004c08018e50af3bc802003963400844b4acc0024098314500001c800a08484070000488018d78d58001a08003f108004b10045450168342784002a08114dd004c908022080139d0046bc80300805083020a54801a,
  0x7b868002208014e30a703480960800035051eb8801e01d79c001e15f5100008100520001201ae3c00d20800943040358802204bb340006a269a8002c08018130064d081aa08566d700026c804835214400a60501c00114080024b05c9e8803009377cb00001880322c3884004e0800295879628801c0812aff000a80809c9cf0d8002c0800a21752ed083241e13180016080366b04f2fc806e08017b900146080c635126c01200309bc0028bc631c002008040f900052480b208003370a4a608048080281300db9080300800283098670801e080326f0086c48030080067f005ebc8092048a90016e37dd04024408348970007bc8012080bdb30062b88018080f8650001c8800c14b1a0000608307c000e080013d013228801c0806607004500804e0805999000654802a89ef500006080feb300050480320801003001520801008262bb00018080360d12d400f2,
  0x8008ef041c508012080018500c814802a0802a73008e48801608115ff000264803c0800bb9001fd4805432d66c00f00ab5dc070803642c00140804e1d00e794824a080008308000ef09c84100300bd9600008080345702297080700800d21001650801a08038d50140ec800c0b4c1c00664de9d8000c51ee40001c0436c8001a01da64003401c0d4000c080127300440480a22eec900056083c64900008c8012080155f002540801008004ff002e20803808002e701a450802a0dfb7c00120fb60800542d27d00012080020b20af14800c0e09a40010080013d01d6dc80120802d3b00d590800601da54000e0810e490030f8805a080123100460c808e1ef61800aa08007cf046eec83600800cf108a2fc801e08008533a37f880400800f43002898800c35e350000e080010d00dc54801208001a5077bd0807008005b3157cb0801407c4c8000408000e503a62081aa080501d00057c801a,
  0x3bf7bc001008002dd019e0c802c0eb22c00ea5ec1c8007614ace4004453080c051a8707e0009208005118ed4748034106f5c004e08000dfd5e23880180800b8d001b78802615a7b4000c08006bb00980c80a05f8fec002408024190314ac800e16eac0005a04ddec00c6080040700ec808012080640100265c8090099dac00601673e4008e08007270028208020073520001808000e50175f080040804eb5000768805c11a650004008008f51547108384116d48014608009fd2f7304829a08001b1095a3881b6492d7c00c0080106902420c800a0805d13000708803e0bd11c0016a254c000420d929c00da0806db10124e8800408003df092700802608003e500e524807071273400500801c3d0019cc803cdabbf4000a11c2980012080052f029f04800c04c1640084962d84008008006a10c3a1c80420818c7f0003e08018,
  0x80073708007cd0022c5000408001f700f80480140802e25000d54801e08128dd000e908054093d180048080137b008e588040080080f0989e880420807f33000654804a080085901d500801c080115f001ae880200805c87005948807c2884500086081088b00064c801c0f0ce400ae9828900042080018d0b79e48002b0cd580066080166f1b73cc804208077e9008458800a05247c002c084505300043480720805029001a0880ca7c743c00c810ccb404125e158000ba48e3ac001a06972800060807f790010cc80040800c738094848006080283f00e6288020024cf8002e47f544000e0800035062000803a22520400fe0800b11013a308040499bf0020c08003a104b09880940800c2f22eb1081d4befe18002a55f71c001841b35c000605a8e8003e080612d000694805862f0ac009e08329170000b0802a0cf4f4004608019c7131af080680e60800036,
  0x1cfa8007c0800c9d01be7080440a0078000a08002c5080036d01827d001e118398000c030cc000065cc424006608019b1007d28805008014a101cc28800c1a7e900058100001d080009d36ee810008bc717000240802329117de88030080a6990019188028080153d1e6228805a080b40b00170480260b15f800ee02f694001a0800101024db8804e30de2c04241e5cf4038c12bccc00d001a51400920802ae3001348803a0800a6f0f08dc808004f72c003c080040f01fe64804e1d69200024080e1350056c8807e221474000c42a0fc0016080010f01cc98802c091fbf1000040802202abf4000c0ad70c009008332a100039c80028530400018084de33000290802e0803a6301f20c8026027fb8001008008c330d4e8805a02def4010e0929227000018864e08003fb019c74802a082a28007a2f000c001022e1d400380802aeb003ac48024,
  0x80275f0110dc80440be1d4002e080181d05adf8800c08000353d6260800c080026965c47880660480cc0042084583b00034880260af5d40034080112d0034448156847c9800b041631800e804936800800806d73010d188070080254f013308803622dff402e232d288029c08017e11a3060804e080035502117c802808004e10dba5c802a08008f9006ea08002083794f0000c4808e0800829c86dc0801e08003b3007494806208b9ced00004080109d66e0007a0800359007ae48052049c9800aa6057640012086219100019080125d5f9c00180801b59038614803c34bddc006439ec64000817beac04f00315540008081b8cb0012f48024080118109044c801608002dd1106e88008052f28001e7690f4000a025ba80060088cc800420800cf700245480121254c0004a0800bcf09650c80961c83800358179610000c08002510774488008,
  0x8084250123c080480822ad70008d0802c52a9a8003c08007cf02b7e0803601a44400101cd73c000e08001338f0968809607882c000c4549540060082ba7700017c800a0800b110299a0809608027950395948122080205100091084504692d002ee03107c006ab7246000023a7a7c002e0800b153e6580800e62cf74001c02630400aa088506d0000288046181f14002608011d706d900800c14e588002208003a10a3a4c805a03d110001e080833300098480680a9b34000a080116f0572708018049920003008036bb0021c080aa08004c7923efc803c080044f0070e4801c082f7ef00027c8110080358f0242848270320af40064bf1414055a18a340001008000c50230a0800809055000180803533000a60800c080010f01a3c880900361d800100ee60800420805b49000b04802a0807ea7000750800c027e88000eaa65b40010,
  0x80229100cb0080720802239003574803608014bd001570811e080338302bb0c8084080550700099c823cbf4db400ee08094c300bfb880a2097866300000c815203e170000430142801a00809bbd000a2880460807ba101514480140868c7d000154802816a634001208002b3068040801a0801b3100719c80122cd9e8006a0ffc9c001e03a128008603ca84005a034228015c028d20001291c43c000a09246c700004880540800593005d008050064720000607f174001008199af0015fc81d40801069067ac482a604ca4000860807c9300142480a6080349704cc988080047558002265aa5c016e08340ed0001f8826408000e9151800800e03494c001e01bb380010033e28006e0db16400a808002f9080035b0053a5002208190970007688062080f35900015480462cf088000806f818003c1781c0001e0dfdbc000c08001b701cafc8016,
  0x804c7303cd38801e1ecb7c000c08000b5034f8c80140212840042080493d0004d88004b50d70013e0800503422c34832c0800283080039700b4bd003a7c66c8006e38b154004e677e1000a208d835500005c807e031910006a084683100009c8056244a50003c093a237000028801c08000a708000c1206581002a048954002c080051500fdb480a6082e3cd000168805a08002dd3793bc80720803c1f066a5080120815a55002964803c068f1c00260801999120b38808a08290570009f4802a080050907cf60801e0aefec008a0804b650034f080040802c5708d948803e080267b00136c806c644e5402f4081207900049480821c312800b679a7d402320808cdd00d9988030080094f0228a8806c046e000006086c3550001ec80060800c77171498803c080010d044bb0800c08009ebbbdbf8800207309c002408087c5005794801e01b4900048080033500a9c080c0080139f39b24081360835f770001bc80aa,
  0x4b9a5401a429207c023208006470bf9288068080296f006d488006080bb3d000f1480368a3dd000d80800529006a40800a1138d4004e0800257088f508002080259700097480784bd91c000434089c00180589a4002408075d9001e8480360f2550011c08001b7028798835a6469b400824ddb4000868188e4001e0399580004066330000208004bd00e4d4804802ff0c0034062844003208005bf00f8508030d2e71000e8080002f08003f50b53e10180088ccd70000608156035fac01682ff01c00480800313511824803e01d97800d608672400c0080d8d700012c806e43c8d0029232aa2c00e6080025918c62080161092e40008ba3644000c0808c990001cc803c08005650686b480220d8150000808010870269c0800c0a66fdb00000880ae0c39525000004802801aa240074baee6404a226ecb0000c,
  0x75e5ec00182c979c00020692f8001c0800b890077408072081758d002124800c0f662400e4080329904047c80380ad50400c40827f9d0002dc8024083e44300003c80087ce40c01b0080496d0008fc81de08004cd14e53080fe0804801001a74800a094e00004e44eb0c005402e1340032760e38002212543c002c0800e9b17db24801608169030015308050027890003645a474000c3a828400462a8be0003002bc80002429f988000887693800be33f09c00600899f950000e48420084acff000174800808008f9003ea4807008000df080030101afdd002c0804937008c54805a02629000a048f6900144080079d0114488294080af2b0002408002ab644c0064093d5c00360821607000cd8803808013671f0d1880300a3b680034059130000851f4c0003c08221b7000bf8800603376400105429c4011c,
  0xaab4c004608004690052e08014389548001607db7400680830f79000964806409adac009c080041902ae94801e022680007208002ab0187d4804a0835821000518803a080010d0db81c8012080207701c83080560883f2d000044801c5ee7d400023a77e8000407de80007208632ff000024804e18d80000181584f000244a31480078080218508509880fe0893d402263b37f000d808000ad97a22080721887b40062080048b91107880305731b8001208001fd316b14802808008ad0e8ca4805c04f1b400700213fc003208c6f3500003880120811a230004c4801670af88004e6b7bdc019a08971db000028844a080040702615c810808002f902f144801c0800e4b0128f48012081d7eb0002b880361b738c001208015290520f880360ac7ac005401e42c0086080862f00e7e8809405f550000808039bf0010a0809c088067b000088829e,
  0x8001df05ad10809617cf24001e0fc17800100831e2b00013880242454000002075ca400dc058ac403de50b57804fe300000384e93cc01e033f900012023274002a0cc2b8000c0800373127a408062197ddc004849713400247fb79c00160800a9f27bd48801408007e100dd90800a0800ffd0bf61c8032193a98003a2615ac0050d555c4000c080021d03e224802208007ed3dbdf8803208037a900041c804e0822b4f0012c88084bdfaa0001c01eb580038080181300a0b88010d2bd18000802c0c80016081af5f00044480688e0cdc000c43789400ea080033b080060d005f6100120ed784007801ea840012099188000c0804d2700937080e40804f8500516880180e8928005a3b614c00542e6804028e0800bb90ea460808a0bf2ac01bc080359b00046481140ef95c008a5536a80216,
  0x80335f01fc6c8144080768b0006c482dc032f3c0046042540001e04f524003e1892f8001c07a850001e030e1c003208004b100c710802a0856e4003a080a931000168813416d48000600800377013940801c08008bf0021788014080028101f060804608001c930873c800c08001d3080033b0188dd001a0801fbb000b1880580e4258003608004a90135848002063f98001c0800a21081f308084080020943ebb880622a83e4002e08001b70816d8804208005992fe9d4817a08016930075f085dc0802d1d005c88800201f33c00463e94d8004a0805f650004ac80240804bad008474800607b0200028bd885000020800e570013dc80c4acb54c001a2bbe30001c080023906c348801481a270015608002e7038f0c80c40802069007a1c809e17708000400800043037200809e185c2c005a753550004805ab80003a08000c708001a501faf50030080c0b300090c806e,
  0x11e79800162aa25400208373dc001e6c52c001007bad4000de0803a8700cbc480122743e000a81ebb5000500886a91000070801848a0c0001608001cd2fa30c8018080c031000594808caf243400040805ffb001c1480260800281022cb880220805f330027e480a40238240018080ff5b000e3c805208049e701084881ee0816d750004b4803629f2900160100021d0192f081b808340930002e08030090ce7900004081320804207001b6480c410e81c006c0800a3d0f87fc80080803e63003b9c81b68a2e0003520802527000984800608002e704d3d0803c0803bb90037388012080121d3eb38c8044034d8c000cc19a2c002a08b2dd7000040805808000971d8410802a0803ad5010974804401d78c00125c701000160800c5b085194805a0842d0003208411d70000ec803a066468001e169734008409d7bbf00000c80ce08007c90020c880900831bc10002188426,
  0x8005b30447b480da0927f80060094bb800420801b3b0441ec807012365402120a07e004020800e4b005a2c802e0807195002e8080780b9250004a8e5d94000a0800425018bb8802c01f1f0001088e930009c0806fd3000798803804a7b800820802363004e848002080091d00c64080b408016690132f8800a0801609001df4800808002570d9364800a080057700492080180803b2d000450804e5c508c000208003df9d11d0801208090af005fd480340801e71049b54800e08113db00267880f0028ee8002a46a99c007c080a9fd00096c80260801003004570802856dea000e40800fa3005898806c08000ad08000b303aa4100020c1b4c003a080254b000b28802c08071e1016c90803470a86800ae0801b05000d2c801a22eb0800a64d13cc004808000f10b646c80a208035a100dde880b008001910128188156080032902005c84ba0ac48800740a70607000010806a08003a1004c74801a,
  0x8362c300013c803a0801d63000ea08032022a44002808000350c6dec801e080172704b150802408000d332f448802c08069170039108066080a35100589c801c4549d40014060a0c00160b2848001208021af0ddb2c8032ac273000280ba4e0001a4453940042347ff800640816cbb000f60801408029a1005998800a08002dd0b0c1c80140f5f2c0058081cf150002ac807a0a77571000008806a080062338223c801e752088003603219c002c04d174001821c41c0030080614b017b9c80280800abd04aed4c4be0804c3300ac1882c408045530003e080706d80c00030083afbd00006080021b80cc00e4084a1bf0001fc802808030fb00108c801e07ecd8008408010912aea00808c82e058012a0d5eac0012080006196b31080500800419c82a3080580895813000060805a73bbac000208c1733000028800c0728f000160814e4900027c801e2d91680006,
  0x825e010000a080463acdac00da07efa0025c04cea801b00225a800242961c0005addd9fc00140829ec100017c800cd6008400480bafc5b000004800404866c0032230a10000c080582d01d4e880360784cc00d608017bf141120803c08018d70195d880d2080ddfb00758484522b5e2000100806c8301a04080320800e27003854802a08005a7004b08801c0800049080017f22c95100500803ec5042d10803413a11800d8080136919411882be42596400140802c81000b2c80580825e4100018c800214ec4000280801ad5000c308018100001d2073c08050d69ee0001208005c9055f2480b42b844c001e1515e8006a1282740014080089f016894807837d3b4000c6e3c3c004610000433baee8803095d3a80038080831b012e7880780805a2f0243b8801008055f3007968804a080031315693481128aa470041c0808b130139e8841e0801003000e048014,
  0x1b7380014082fcb10000508030170dd000e208019cf00bb1480bc08081af00f25c804e08011e7002a08805208000fb0800599014665023a4893c0015002f6a002720800f0700824c802e0801105000d208014081a0230003e8800a080085d553c8c803209a2400084080094301d738800a080092501029c811a08001c100abf08038080013d0fed8080280801b471ca430801408f9a8000c143510000a174ec400327bef38006c082a6fb0000a0803c4421180030080067f26361880400801d7b000eb883800800fef075bf8809008087dd0002488066080902500032c80962505b000460800bc300af2c80ce7f8a280028716ad8003608020c300ad1c8026086adb70002008030080016f00d160801c08008f9ce5008807208085f90006248134080135d34f184810829e88c006c0800d2b00262c801e09ced801cc4c5c60000208018fd20c39c801c247ecc0024bb800c0006084cc490000308038,
  0x801f85013b4c817e02d70800840800823064080874a0811539000264803e0800751003c508036084ab400246e224c000a0814d730009d8800e0873bc100016c803636f020002a080078d2499ec802808000250b8d1c802a083270b0001c8806c080031d049e30802a08034970043148024080006d08001b702597500060800581140298802605dbe4001e080275500a52080160802e79000e948044083a0c30003ec8066b0792000580881679000030804203a2e40138082f3a100012c84460becf000909bae300040057ff0001404db88013c09bc10023c04f088000c08002691153608042080374f0017cc80423c8fc8000a0800b8918ddac80323bc9e000c6080615b000314801c9f43a4001e080016701b12080200a26a000100800c610810c08018080dd390001b0807808000e902b560807a084bf8500014c80a67c9f20005c1883d80082080115900888c80ce080a7c90001a880e8,
  0x9637680098080007f46499880a238355400d20818e03000440809468bc08002c080016f00f340825c02d228000208004bd03b68c805403ea8c0010100007f3a33748036080db8500033080546444d80050029858006609575b30000148016b576d000380882e00054151f18000c0804963015160801217c434001e0f6380008addbe2c001809206c0006747c500034080016f01b888803834a13801a809773bf000018826a08005ad007d64800202a410000a08009a90bd5f4809e080035b315560853a07bc04000a080180700ac688024bf7690005a05ed7c0012080543b002178804204244400562ad8f800300802d89007e08802a08040bd015cf4801c08003290c789c8006032e5000200840981000230801c0800923270a0880840802485001950803e086bf09000184805a37a920000608018d1001f6c811e080c7fd002bc8804a,
  0x80e3270003c4804c27ebd40008098e1c00ba0812a87002d1081a80803749000c60808c08016e10025b882e00801709004ed8803866eb18001202d034001c96b43c004808002510091748044080042506cd54807208000c133e80080a08b134001e603339c018e22f328000402bcb00008080061f0044c08018517a30006c080015100f518801c080067900ca80800e05324c00180812b6b0002ec8070084692700003c80480802b4f00135c814c088444009004601c00460800815059e8080180803c350254d0807e834c0c0228021da4004802331c0060080043f025dac8038407d1401000801c810e2be481d673b1a8000c182780000c052b8800a84a1f5800f608009ef145c8480a60757e002d616317c000208125b9000a708066913324002208020ef04c920801e080015d195aa4803e081c4150002088016080006d42caec8132,
  0x22a93400183f5364002c35b03c00603e417c003c080016702201c81c83b4dcc0570080b4bf000a0c818608465000f6080151700a6b480220804c8d010500800601eb1c001411521c0016080015bc878a080720834cc003c01e5340026080023b0e5648800602f8340034240fcc001e08000e5092fb8800808141af0012b8802a0800cb37833a480b202cb80003e9ddbf4002808000a3017cdc803c0801d8707abd4800c04a694002a73d67001b208510c011a414bc803d6829e2400b408051401c208004d5026820807e3ec3c4004a081824d0001708030080d495006a908028080413f00186080180801a7d211890801a140dac008a7d78380066b6042c0084080ab0d00a634806031361c000a87ffc00024083f84b000498802c080fa6d00092080486107b000beb56a94001208009eb015b708032,
  0xb3e930002808002416903c0800808296bd0004f0802808038d5005d60802a02871c0002052528002e1531bc000e02fcf0001e4891fc0096080013323a218802a02180c0006382e58004008005570111a88074080188f01766080220803c4301ccec800608001f70112b0803214fb54000a0801af3001248801808000c7045ac8802608003a9003efc81c006f1bc01e0080003b057ef480fc080854f01164c800802902c001e3f98c8009a0817d2f000234804a18a850006608039790006a480a20800bfb00284084420800c2f336114802408043f90189548032162d70000c08029ab04d4b8802208019ab087b4c801e080038b05c83880ae0801145000e04800c65511c002c32cdbc00760800653003e40805608007c9004cfc8054062044000cd0a34400760809bdd007b788002080150b13451c807608c87d700001880144daef0002408005510061e880061feb6c0088,
  0x866cc0022968490001a0242ec00de0801cc90c0f8080040800107053c58800808024f7024ad880480800b7b00a76880a805c6c8002e0805b970021b480741477f4000a08008c30221d0801a0802185000dac80189338740006080001708001390a0b41006628cec40282035ef004b6080093500404c808a08072d700199080220809fa3004194800808010a33010c4802859f484003208083e90003e880300ab95800240676c0001008000a7050460810207e9fc000c0819585000744802c4425ac00180802ff5002744805a385918000c30d31000225d6c3c0012158688001e41289c003213b7b8004e080485900157c80fa0543a8008a4a7ef4003e736888001c0800095080029303d89100189116a0001e0802fdd009e94807a0800f7f130f7080c408004930bba58817a08433070000fc847486d7d403260801a2100524080d0080055d0082e08008,
  0x218718009c0800095174120801808221bd0009f08032066f5c000acdeb8800380801da7033a18800c0806ef30021b083b8235b00006e4497dc016c0804a57004cec816a0c596800d65a38640042080026b007698806636a83c00023fb7e80018117a78004c08000e357e370809c08001df317dd8803e0808b9100039480940801ec501c50c80980c19b13000004800a080e0d50011108026080142100286480540e8ab400183565dc00d6081d1cb0000c081aa5bdd2405a001cfa4007e08031990091b0800e08013af001b04800cbeeca400480800923243d84804208001cd00b908807008018550156a880320800167037294801601fa580044080597b0089308012080013700c02c8064080b345001a34800c08000ad08000bf06b275001e08007132c65508116034694005a0f5990000c0804cf101bb98806408002ab1a31f08020030e50001c18bc5800269b4d34003c,
  0x800a490363808004089d9df0000188042093ed5b00003c81ac3accc40028082183f0002dc80ec08039af0004e481140801b73049bec805409547400ee080726700df388002081a2510001dc801e13ce58006a28e2f4013e1f22e800980803f0b004df88084037700003c08501eb000268800a0865cbd00009c807808003a900ba6c80a20834c00300080254302dfc082be0800f4303b16c800e074c7800060800a61098adc8010087df210000b4801813646400860811ca700044080185df5900012080438d01d7a48048087f177000184802e08000c708001fd027001010808028810074d0801a05263c00600801337051044805a02d8d8009048cd28007c082059300063080f80801c5504aec0804608003ad31ddb4807210e090001e080296f00183c800e0331480028d11498000e0f5084004e08000b3091ff082080800529013ce0804408083d50009e8809c080026b086860803a080093500f084802a,
  0x2f6eec001a5f4bf0003605713c006c1911d40006083648d0002608070081d9ef0003c080447a62a800480c663800280802c350018d88012084dd79000054800c0801e17007f44804a09b6980234025d20043e080011900d48480060803dc1011a08800cbdc2000034080118300a9f88036ab9fcc001e0800259080033d038851004a0810d2700070c801e40d0e000580a4b50000208000712897848064028d4c002a080887b011790802c0dcd1800040800c89035a908150081006100141080500836bb10000b0800a05cf4c001e09efa000b608006650127dc80185a2ac4006c1eb494000c0800f670148c4804e10ac18001c09510000200352c000d00596a00188080260b00085080f0080545f007e5080c408000e90184c8807ec34e6c00f8627394022827d654004e0f09d0002808007eb002b80801203af5c006e,
  0x8007cf03d130806641a9bc0046080018d010098811a0aa7cc03fc204bc4001e080431f00273080aa8ac674003a227da8019208056b10010d480f60687180008082c0890000e880420809241000214808208003fd112e608056080065b02984c8012083f76d0001108048080052f76b7408028080199900ba90806847fb60003c080019103da98801821d378001008362f5000288809c08018771255208008080125f0488b0802208135d700261c803e32c95000c47c1208005a0836ed1000294808046a6b4007808072fd00243484f61d83f8000601e9840078056cc4001808c157d00006c80320f9f68000c08004ff00433080660803bcb00191c80241ab5ec00640804eaf0003b480e62701e801e4bd6060003c0801003023f58803225423c003c01b3a400d0080767300cef4809808001b71265e480240802b130042bc805e036438001208049e10009248018,
  0x653ec00030044e60000a08150e30004148024080fc4f003234801e47d258011408000170800025d6c861003035a54000148ab1080066080195b00094c800a08006a1007a58807a0800425080044900b225002e085ad2d00010880064c8e1c00ec0803be300724c801c0838c0b000054810a08002090800419009879001c55ce0001020801da504941c82c0173a4403f612f97000041d1b880012080219701b684801e0800a3900d2788030080e357001bd880784074d8004a11e6cc00c6080157d10583880b408001a566e590802a08067850174ec800c041e7c001c96fc2400662753a0001808006df35703080903684f0000613323c000203fe80003abd1c8c000625860000687487500046058ddc007e1dc08800080800ae50152c8801208a2b400041f005c001808b394500006c8024081569100018c805acaaac00018b0eb300020,
  0x1a7fcc001a0891291000020807208057af0011ec810c144f9c015e0819afb0000c880a208096a100610480066de0080006080e629001d5c80b808000c10cf7a48036025230001408003356e010880280803ba503e7a8801e41f4e4004e11bf2001200806719008d60806e1f524400060800c9d0349e8832e082401f0006fc814609f9565000010806a083e0d100003c80a20a91880042080bb690002f482a26e8af000c07b5810002404ba780004080101f00e5208086080046905105c805a0808cdd0015a0801008027d1016e00800ea59ab4008408002d72a11ec80280800da300c2c48012080026b2fc9888138080094355f2a8805008008a5002198804e08ae17500001c800617a17000c408008bf03004882845cfe6000a6090fa2f00003c800801e5a400109f2d8400bad05b10002a9e1b94008c08001f300c34c80d205bca000fc080686b00cb7882e208a6f5100001c8012,
  0x172b080004081ba15000090808c080a5fb0082488298212b08002a1a50ec00740802fdd007b34811808f7b4009808018d10bb39c800a158a78001202c13c002610000b55e65f880840800a99024860803c05e2b8001e5cb3040052080064d01db0880060800ac100456c801e08053f50041408036080c4610011dc8098035734009603bb1800dc080061113e3c082ba080038f027d04801c0fa62c005008030fb0076ac801211c450004615e82c002a08005fb04353080c0154ad0000608897cd00002480b6080328d0059d8817a080b31d00174481ea08018130ccc308032080006d0cea4c802a2e4438001c08147b3002f4080200802e33016d00802a080354106991c80848b5424004602e93800186a45680042080097100383481b2080fc41004f0080a606366c006808000e902e54c811208001993b49c0822208310b10002f481b2080009d1cc0b8803c0801543002a208046,
  0x5e2ed000261f0c64005a0991e9d000010800603e23400220cf5a000080853dc1000050801c08a33c3000048803e080a6cf000e74805478d84c00060c22b8006c0801fd3006fd0800a06731400b636d850001c08a6c4f000018800e89cec40012b7f688007008007bb005e08801a081b9e30008ec801e14b68801f61036140080080385f00301c81fe5a8c2003f601ce74000a08003cb00e46080067c2d2c005a08099ad00c1e08002986d2c003a080085dcdc9f8803602913c0012080006d080015b184f9900182d3e28006e131f5c000404140c000e0b21317000008802a08099290001c4802808068e100024c80742f72cc00760800b3f2ff0708090080103d012210807a080052f003644804c08008efb35ca4800e08003d700db08805e0800b6506f1d4800e3ad7b000281a37000078049fb0005c0802b31001318809c080002b0800305058de10324,
  0x6bd30400220807f3300178880320809a610004e481f2ca96d0001e08004cd0042a48004033c6c00300dfe9c001211f148003c080913d00087080200800cbb021ef0802e0801f6700081c800208003f12e80b08046089a0db00003c805c0801aad000de48046318c00008432f62805e40804771000f108010077df0005abd13ec005408001d30b3ba4802a08385b100006080bc0a13a8000a08208510008648012105db0003608000432bb4bc805008008ad001eec805408007cd0b0614802489aee4004e0801feb007f7880460803acd002de480060c9a80007a080279b0033f48012058148000c444710005408001df613a988054084fae100020080d22aed44005e080377f068ca0808a0801c3d00263480301ae494002a4f9ea80048223338000804f49800040800d3d001830801a080013762636c819c03e4fc041a080586f00057081920803c0d000534801e,
  0x8bd88c000c106e3c00020803d6f053f78804e0368d4002e080007163117080ba080aa8300243c803208050ed0074d880a003aba8017c02b46004c8080157f0063d080be1422b4001a07da20006c080a07500401880124a6294000c2dd70c00460800083080074f031f81001a0814cd100016c80720801b5500191880160554dc004a01ee98000a1683b4005a1405e000a20800d8d0d839c804aa2b468001c08006f7073e9080120802921032514800c7990a400240800115047cf48042264b58007e081129900030c80200804c33002a6480e4080236b00f8d4806608014b103af8881324894e4005e081352300169885c00800e872c9c48801c0800287ad2860800c04294800120fc8ac003221a880006a0814369000114802c0d15b4006a08051b9013080804806f81000507a78300064080976f009a38800c251c70000610542c0014,
  0x10b230033c0382b80028080540d0114a8800c0aa8b0001e080a9eb00324c802c08001eb193bbc801008a7f830000248030080047f035e1480806f6fbc0048080e91700317c8028045954002a0800acf063618808ca2df10003c081bb2d0003388096080004908005d50563fd03c608042f10011808084080ee7b0006088046080032b9759e480120800d8501c5488020077ab8000a080f13d000804804e0803551006d3880b616c3840076d3ba8000e401d7d8001e0800d033afe0c8036080745d005d3080063b5adc006e3abd280052,
]

theorem S0 : RSFrame.seg 52999651000000 52999651999100 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100414414000151541154011555155411455411455555555545541455554455454555555555555555555454555554555455555554555555555515514555555555555555555555555555555555555551555555555555555555555555554555455555555515555555555555555555555555555515515555555555555555555555555555555555555554555555555555555555555555555555555554554555555555555555514555554555155555555555551555554555555555555555555515555455554555555555555555555555555555555555555515555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999650991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999651000000 52999652000000 52999651999100 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100414414000151541154011555155411455411455555555545541455554455454555555555555555555454555554555455555554555555555515514555555555555555555555555555555555555551555555555555555555555555554555455555555515555555555555555555555555555515515555555555555555555555555555555555555554555555555555555555555555555555555554554555555555555555514555554555155555555555551555554555555555555555555515555455554555555555555555555555555555555555555515555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999651 * 1000000 ≤ n → n < 52999652 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999651000000 52999650991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999651 <= b) (hhi : b < 52999652) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999651 52999652 RSData.cov b hb hlo hhi
