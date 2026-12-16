-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999583
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:45.847274+00:00
-- url     : https://prove2.me/submissions/5774cd54-3cd6-40f1-ab64-293e3972c867

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999583. Every even n in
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
  0x80100f00222080623838c4001e0800fa30044e0801c080134f12ec88803208030df0783d4801c080170f025494800607bf000018080151f053490800c0b4bb80002081d50300065c811847be3c0020038c1400040800b8d01f8848006080e6630024f08032b07734001808008530f18f4800402703c006c08079b1009f9c8018080013307617c804e080017b08003b300fcf1010208002e3006b9482be08000ad01e45081ce97203c02300800eb9009c14800a385aa000187a7bd00050d7bcf0002814484000900805675000720802654388c001c84faa4003c08331330002c4805608000c10161088006557cec002a080d1870012b88028046308001408028f70e8de0808a08062ff0017848004080025900d28480500800a8b27226c80182b1e9c00a01cd604001e9636a800021bc6640030086957700002c800608011470328788018080069d00360880a60800755002154956a,
  0x24da4c000e080efe100027880602861a8002808020ef0009d8801401dfb0003608050ed0013ac800a2a4ad0000e08046d300104c80186b2bac0016094de8004208148550001a4802a0800443005e80800208015cd010cc4812a5b5af800200a63b3700000880c408010f1028e60829608093c700158c8196082d6a70000a88002080f38b00035c814417eb7c0072c495380016144f24000c0a7f7c000808177a700017c818008d631500003480062ce9a8001c08001f7080025f039001004808293210004b08054097c6b9000018800e081564f00010c80040801fa5010df480800800d81001c0c8058080073700c5f4803c081a7d1000714804202fc58004208009a300308480aa08002870294a080ea0393ec01300a68d0300000c809808076df00067c84860a5e50000a62333401a6060770003027575000101287300014080024b013558801c0800bc3030e1080300801aad2206508018,
  0x96a5000080800527075b6080ae26f254004e08000e308001a3041ed9003cc2411000541b78b8001c0802ecd010a10803e0801d630b7884803608002c512ce0880180a1fca7000008800a05ca3c001405122400100334a4001a082789b0006f8801283f2cc001e080475d000da880160800b7b4dd9e4801a0801537048148802a08436df0000a48012082ed5d000230800c4003280046080138b011de4801e080026b0074d0802a080383301c3d4804a08357710001488006080006529efe48012080112d001538807e3b30ec011e0800011080002b3f600104aa0802f2700bcf480144e4b7c00424b8e00006449e5b800309b58d80008072c6800482bcf58008236882c00e608077d50152c8802a032b4c005a05d2e000f4080c7bb002b0880f2d34bf4001c70f20c001a07da58002e080098f01d4fc81080485f4014008005cf00af24800603cb900046,
  0x800305040fec800c0280bc00242e7e740032080302902333880540b7e9000660800d3d0053ec8030092f14f00002c800a08015cd01e570803808001af472540802819b210000603d344002c0802be700082c802a08002f9141838800a080042d0e040c80480fb2a4001a0a9b20002e080094937f8b48060080483d000564806e080431f04dff88070080027703d90880120804d0f0013ec8282053a6002721eb42c00360801a0506c850804e0800c9d007ef4811a01f3c000d20804b0b02b3fc806c08008dd70a134801208002a5484a20803608052bb00e57c808e2ebdf80042363c24007808009f70758dc8012080028d00dc8080020581ec003a08002a114b69881400817beb000778800c080ba6500a8708046081698d0001a4800c080214101440c801a0b1d18001028d7a801020803071015ce4805001c5940048511bec0040082197d0003cc8510243e4c01aa053f7000f0,
  0x7e40280028080003b080040f087439012208017d50041148028080908b00030c803e16e3280006080026907a924822808002dd1151d4802a26910801740e32900054080032b36038881440d3640033c1719e800460800133236874801e1000017080007f25710100360286bc005408001af125db4802a08005b3006c488018071448000608080bd009114801e08002e300b5e080a2080074b00437480020806193001ca880720288bc01300802e5700a83c803c0386f400020297c8001c088085d00006080420831a57000054805008003b9008c84800a08003a100d5a8802408000e90800611029821003c035bf800141dc0c00022080e4310018fc802c08be097000044801c067d04004e01c3b0003c06d84800240804e8b0007b0801e02256c00360802add001098816e03900c006e036e500006ccd42c0018043ccc014a08018d10e40a0837605e8e40234080065300d1ac80d8,
  0x814e9d0000c482dc0800209011224801c01e2dc00980800fb3051d24803a5af7c80024082d08f0001b080060815d85000474804408013910057748028080abb9000444801e057c90001e02c42400de083fde10001688080060ff800540994f000100800503062eb0800c08001a3032f288002080035b02d8b480300826a79000d34805a08132f10001408070080101f018de0804225faac004808004c700567c804808036ad002c9480486b24c4002608040310014e0806c08005270045888094080011b125a608036080330705c21484ca080acf100916080a008002f508003290065a1000c836c88006e95fdbc0018080c32500217480540ac69c004008006d940e14480080800043080024b142b5d003c08016bd04129480280232bc006c47d2c4000e748d98002408003c700cc4080481847f0001608033f100660c802a08008c3001b9080143d8908002e080011908002f906570d00b62af8c0001e080970f010a6c804e,
  0x82d51500024080240800043129f7880560e7d2400220352680060080016100c0a8803208001a51e8944806608001190132e881564bd924010008005cb00fd5c802c1563ec012a0a29c0002a08c4ca3000024801e080018532c190809c035a48012c082d4df0005a081f808016eb003f908090080092f00f5d08002081ce89000e9c802a080da3f0065f88030025828005a09ac040094080024104a0048014b49b74001e01fe0800722a339400be04d268011a082b3c30001148044080205f00354482bc081c613001ddc803c080e71f004c8c805c0804ded00ddbc803608000f108001671774b90082100001726067c80543c20040038c992cc0018082aaed0004dc8064077d9c00020800d13001490803a7e61bc0008080079d1aaa7c801c044fc40006080028100da28804a08016cf1ee26c80a0080201b0909cc802008018352450cc81920ed250001202a544015405715c01ac,
  0x23655c00e6081ba0f0013b884fe0999b4700001480580802d6101041c800e0805179002ab0804e0803821024f04800a080083f004ec080d2246bac00c6426330012828a8400010080c1190005a0800c0801ec7173ad880143c9820001e080a421000cc4800613c1c8007808006a3007018807008003550431e8800219f66400120800bcf4e35e0805eb99cc4007250c880000e0889fc00102524a4001e080184904d868800608001d3011334803856a824000402d6fc0012080095f02232080140801ce112044880163b2d0400b401bdd4007e4ba1b8067a6e445402020800a9f015a50805a081b655001d7c8002094b40b000038806c0818ae100052080160a662e700000c800e080c919000358803408007cd0134708002026b940052019f6800609e2c0800080805e9f024cf88022080148d001674806229b03000162fdaec000601e558003c,
  0x81a0cf0019ac8076236d1800ba08005b317289c800c08001b71d1a14802c38e5bc004e07de280034080021d0b2b90801a05198c0094080e983003c9c80360804df9000678838608002950c5af4801c49ad2400600c881400020848f5f000280802808000fb045510809608018370052bc804a0800ae50097d08030080f107003230804c50074800f208009c72fa13481cc091e9c0216091273300003080120516240026080a4ef00c3a080901117c0005e08075970025a4800e0333b8008a2ae914008ac0bec000100643e0001a0803c6b00850c8046081d5630005a0803c1a7228015e091ca77000014808e08042d3002cd08038860360003408001cd00868880ea0800c3103faa4811c08004450298048022080545300058880ceaa1fdc000c52356400347fa70c000632e44000b408bb4290000a8800e08006116b014c808a962b4800120801dd7002fec8040,
  0x80047f0b59508098080017f0ba440801c08011d11ca5988048080030101f2a88048080010d05c4d88036471504008c08026cb000f1c817e080c9890071e88044080040f052660800c08035d50079188016205f14003c100002b4055948006080028d0b02c8802008011810015b8807208006d9036d7c800415a9ec00a2081773b000258801e080143b1b17dc802c132f44001e080254b0267b8804e0e69e401d20801a2d102af881e61b506403b03702d400b8080041b2d7434805a0801471013de8803827f77800042120100002083862f000694801808206030014ec800cbc59940054467aa400100b9604009008001a3074dcc81080800eef0fd89c802c08203d100167c806a0c0ae000020814da30005b480720ad19800180e37e8001813d9d80030080021d0800623006f6900cc081a5df00026081625a7b4c00720803463006fe881720800d2d0efd3c81d6024e0800600856f2d0001588042,
  0x8005ab011580800e055184006a08001b7027e7080aa14f12c00de080033d08a880801c0800529022f3882821c7dcc000808028f700538480720800bdd0030d0801e0803d030071a480600832b2d00006480480801b4f001bac805808003297c770c801e44ed2800441de210002808006cd00810080a40ae5f8019608003b9051bf482e81408ec005a0802b4f00274880080803b9b0007a8801c0492c0007a04b9ec003003b554002a3f44180036080004708001b103a54d00126e39d8001e0800ce30060c4809408005150b7084802003ab1c0028222eac0146080531d023bd881327aeffc005e08000b3020088808c08030ef01d81081f804106000340a93980032080283100583c8010034ecc00300a6b9c300000c801a2810200004080015b080056500cac9003c42b82000c208003fb021e54804808260290004fc83ba02ff78000608f7c0300004480100800599226884801e,
  0x31be94001e080003b505f8080da080366d011e0480280800161080017f05508d00ae0800d8703c72080500804d9b000380801208021730013dc801c08023ad024d7480de0804dcf00055880480800751118638801e08036b900723c81f208069e50120188116080109300565480be080d5fb000a5082c0080187d0ad35082d0058990001808015b52b0cc080040800d79036b88804401a630000c07fc58005a100007f0853ac800a080074f00723080304c2390000c080033701b4f8805a0800065142af48002c23aa0000409d2f75000018802a025ecc006e08001af0a8ea880d608003df007e6c82f608050ef008cb0801682392c0044080c46f004ec4806a080022309ead8802008006a100c2d8802208092410015b4809e263b48017e077064021c0ff2040006112a880012081ffc003671b90800020816a23000fa4800408ce4400863bbd60001e9c928c000c226c4c0036a671200070,
  0x55c00003a2403840038081173b002024804208e0df10000588024080013d17c2d08016201e7c0038080015100aabc800a5c15a000660e2eb40012041d30007e080cec9000354806c1856c4009e080d433000fa082c40800c1104703881fe0513a400280b49fc000e080136d209cb080c401e1f800504ab3b8002208004c70109ec80620f0280007008024790011a08038085030008e080ced7003da480a20803335045cf080020800199175eac801c033b64007a080374901d6e0810c080ce990011b880060387b4001a087dd8004c0202b0001e0800c5f77130c8008081485d000a5480b408072fd00137c83a808102ad00466c826a08149f30000b8806c0805e7500460080280814219003390808c08036cd0011a8811a08453ef00016c808208024410d01a0802a59ac2400140805dd3010eac801002b3a4001e080002512c078803604aeec001a0661e80016,
  0x5ca38c003608000f1030580803c0803e570011d8802208008ad0027548050080357b00c884800a3daa300258080005303b8e0814c10000533e20d8801208030cb02a40c8034ce97e40026af5bb000160428c4006802183c00886eebb4015e030f98028c39951000b008013810619f080103140d0008a08299c900014480140c9aadd0000048084080099b02dbec804e02e03000340800cf7002e08800e079f8400401275fc0006041ee0007e05028c00d827117c0008080051b2a64b4809a08000712dd1708096dd4894006e080b0870090288148082463d000ca880440800d0300383080420800d2b00297480640803d0d00f5ac804a080ca8d0006d08046080035b470fac80ce63441804d4080fa070033e0807608013ff00780c801e080040f00b1d88020080a49b000b18801c08049e702ebc0804208001250461dc802c0800e17008c4480340f53ac00b41aae64004a,
  0x80078b6e57948002054d00001c083c1bb000078805c168b50007802bb20001e0534040060032ef4005e1358e8006c08381d70000f0813a0800577a65f7480d60951f390000308146081b02500137c80460805e490002e8800e080035903d88c80400800dfd005f7c802a0800551013a58801e082416300014480ce1130f000280800c730452408012080011502336480540805e9f002ba480381d93ec02640d0bec00c09809d400e418bf1400be0fc378004e081131d003a8c80360d3230012c08045bb00139880240817e45002a9080680800509009700800aaa4b1c001a08008410035f8801608003f10cb3048044549fdc00240a33940072678898008208008e921ff548002080021d168af080281123800050020c6002a008017950009e081720802ce10029dc80060807d8d006d50803c08003d7006468803608005ad013dac812003cb04003e080673f0078708012,
  0x23af0006c4090c80038080f52900012881fc1663b00146080808d00b3bc81e4046344000808003d10b11ac805e08ccb2f00009080080800599121dc08030080015105582080e407ef28005408010930022d080be08107690002f4800608001bb00adb880241d9a60010a080011b03dc34813e0c21100010073e30004a01f864002e08002a503d2008042080059f011b5c805476b51c004e0807217000828807805a3d8004e051dec003008859c00862db240008408022870066888358040c6800da080749b0036948004081061f0008f480480c16d4005a05176800e408000f10366c08012080048100ce04805034d0b4004e0a96600004047bc80044112e7000706ed870006e413b94000a0800bcf00ed0080740801dc5003f8880340800b512dfa508036a2de540032080017b1aa560809c08000e5080027703eaf901680800b7b144d5881ea,
  0x20533000b41309d800100829917000d68801408e7427000040800c0437d8001e0802b27003c14801c12db9c005a32ef8000b00959e7d00002080280800acf0c9ff0802c08741250000588006080f9e900374c80540801253342f9480b8080763d0049ec814604b628002e080019108002f902d53501c80800cf70c24fc8080080676f000d1c802e080079d1ba680802408000610d306881680800aed23b608801206c7740060080d40500015c822a031f7002b8080a26b0065c0801e0800199080033d00d24d001e0e17e800040805219003b408020080016f0c940080ac0801e25057d3880060a2b1c005c434644001608faca9000018806e0800b3f0a10d480660802c5908eb508184ac19e8009e08273c500008c80b84e098401820801bd900089880040800337006cf080180800d850d2ae08050d6b980000c0800035176fd88052066714001201da60001206e13c001e08004c70315c0803608044590019bc8012,
  0x8005a725ece480c60800029098670803208243cd000d84801e08016ed00feb0800c08003f1080042d010229003008042f101a6088012347bfc000a08169f1000ba0800c021d68000e081436900055c80223660a800060818901000fe4801406af0c005a08074ab000400801e22675400a608004fd0082c88134023e90001008004c1563a30801408002a502081880b4080305b02e120803c06c96800c401fc2001580ea17001140809d150001b8800a08005e701c764806608060e9000288802a0a6a4c000e08000bfabc74880eac44a1c012c11ba4400e40800fbb08454481e409051c008c08020b1000a04800408000490446f4801e083af51000120800c01c188006603d044020618c4f0002208001a318497480380800de502aea4805e0800125228fc0801226a81c004e1eb400004407dff800043d647001b608128a5001a048080031ba400b80805707011d248212,
  0x14c684000a0802eb7001608804e7970dc00481444d40026210910009046f9f001000819f000b4851bf8000e039b54000a0512b8002062a7e80018080588d0006c8802a1e706c001203eed00018080159126aa008058082cccb00087083502ddc90006008040a302abf080408d32d0000c080094300a398800c08003774d2bc08020080007108002f5096701005e08039dd00377481be043ad804380923eef0000388012110a14002412e854002205299800a2031f2c0038080051b019474804608001fd0399188002080153700269c8034080015dce67fc801e2040c00054080b68004840c428000e1db724003c0433fc004208001cd1b55d0801e3259c4003a08000290849c0805a0f0a74007801d8740108081edeb00054c80f60662a001684f05300482080094300285480060976400202,
  0x1f7638003c04eb60000c217d08000a0800c9d019b0c804e20749800500802ee7005668801208010f14027c4802806b37c003208aaf51000020819041b08005900800bb70304a080c4080059fa9cff8803e13351c004008072950002f4800684e31000080800061114640802225dc340006138ed0003e54806c001e0638080066080de4f0005d480820248b80030061e1800540811ec9000420805a0275f4001a08022390ac918804e0808c9f00668c802a0d45580018080035b0de12880421e5f14002a0800dd542e800803401f128005a08250870001148006051798003283ce1c001e36aee8006c0800ad90032e080820803e33010c1480b61edb10005e0acbb4000e56ed1800c4062df00134088f50d0000588334ca884000560800907770c148088080159700a0ec8210080023903f06c803e2210380006,
  0x8000890399fc802a0800e57012e7080c203f1fc000408034f1004bfc80060903933000048802a03cec40014080091d2036cc8084048de4000a41d3c0019a080118d07adec80ca080b65900022882660d994c0160041b2c00440802a7300df04800434ef0c003866563c0024080ba29000224811e2ee258000e0806b2d006ddc80220802275025d588032080fb7500022c80360801b59002ca880521f7f04002c08023c903dfdc80340800dd50c39248054080355101724480360802d07002ac080cc08006cd003c48800c0804de100099080ec080023305d2c8805e08094630051848080080521f00111481f008005e70569948236bf2370007e08011ab0045c4812c08159c10005b4816c7c218c00a410a4a4016008000970ae6b4801e08006f1a797c0800c080050b719da88096082a8f90002dc80083e402c000c1010cc00ac0674ac001a0800137143a9880280714a80048080120d0029e88008,
  0x80116f00df1880d8cf1bb80582b8bf7c002e12a5a8005408298ff0005d08038161ea0001e080023900fc748006080013d08004d501d1c900180ea9b8000408023d5004860802a0814e73001824800e08027950055d080220806c9b003324801808458a700042c801208006a10f26e8801e04949400180803ff10179ac8056071840000a080258d00f99c80b418ac2c004e080136701c6988038c96b7801180805e85000558807e0854ead0000b481042af5e4000408030cb020d9c80b4080015d080017b01e00d004a080727700bc0080ea080073702bd6c80dcaf4c64005a0800c951f8b4080c0044dc0001e0805029000c24806e2ffe7802160820dc50005248118080035b0297cc80200a954c005208004936197b880081534e800829cd074003009af48500000c802a0800c41006ea080f219ba84006c080c41f00067c82b6080018d015dc8805008013bb018c0880120804a39000f3482bc1e4ddc003c,
  0x7c17c003c580194005c08000e30b4d54801c080fbe900315c801e2ec93800380800f53013eb8800c06fe00001208005c904c12480240ce0b4003a08034a501ae20801408003a90238d8802808104290056e8802a3da76c00123aeab000780800c6101c8c0806008001850800449014b81001e02244c0048080015b1211dc803c0801543001af480a8080682d00dc4480140e4d3c00b40373b40040bf5d3400b4156a5c007408010a30529c48172248658000e90facc008e08004630481b08006db683400780866dc00963bb578015229d6bc020405d0a4012a52075800c60815893002184804a0b4ed69000008805802fce800e408003a966f990800c08008210948a8801e08000d301cc5c8044080025f00c634804008019510050ac800608032d10979c88014080007f080009d1b5261001e01b6ac008403b3a402380800a85985224804a9d806800a8,
  0x8001b10c9ffc806008051110013ec801e080072700d5c0802a08020e3005d9c80243f4dac002408456c50000e4800e08199e50002c080ac08040f900b0b8805ad97c04002c063454009a08001f3b32ff880985ee0980004084ad19000210800e15c54400040c5c04001e0394500006080051101116c804808079f30005dc82a023090402a0080102b00455480080a2c8c003a0a81b00002a9b914002a08049630019a88042c83e6c002808011c3002ae4833c0803029053db480724ed5d8004208006a12115fc809008001af08001f3075da500260817abf0003e8803c0800b893ccf80803c01a2480012080e80100454480100800bfb0022d480680aaffc00229543f0003203236c001008014b12a8b8c801a0837c0100045880420406dc00180801367002aa480180800ce50022cc8196080266500085881640263e00228080258101e650817a2f1bec019e0800527004ca0803a,
  0x3167400201166cc015a507af800120800373028b3c81fa08004a3018cb0801208063b3000acc806a164c88007e07502403780ac9ec026c3eb51400060801a35047938802e080058f003dec800e0800b8d0014b08018c69b60001c080581500115880440800d4f00de20800c0800c6d4d6138801808286b100005880100693480066066384004e0801ab1013dd0800c08007371840688092080c3d3000194801608011a7369e5880260819bc00d208093a7000da882340800337180df080160800b8900228c804201b120001269036c0032049268011e08001cf7939a4806e24398000100802acd000960808c0e00d8001c32565000ce0801079003d94815c0801f4b02f05c8028080010103b634802064ad04000608001cf17dd6082346cf7e8002e1f2a5c00200816009000224800c058754001026daa400188077a4001810923c0024,
  0x800d0104bb7c80260da698001008057ef000828800608000c107380c8012413e38003c068f400054083926300064880600239b800cc080065b0813c0803e3efa7400a60800871ac195881cead94fc00120801e8905971880aa3ede7400960801c8d0e2b0880a20414d4001645a33803b4121e60005a080018d02a7a4804408096d10015a4801e3efe18005a08013191d6f8c8058080128f4419e4803208806f500016080420a72340004b6cebc000e080035900a6288024080008b08001c9024551001668cff400802abfbc008208026f50ced0080980800e0911071080182538a0001201cb1400482f89e4002203c7c80014089d87100008080420dfa7400240808e15000f1480360810bd70027c880060bcbc4002a080366d001e9880480487b8003a037254007e0801bd9024a08803c0f0930000e080016102354c8030080cdbb00015480ac,
  0x80055709e53c80044d71ec009208116a10010788004080005902997080140e60f8000614175400043ac7640060109b8400660867297000078802a0800c5b0545048092bf5730008445ce78010808002819cb2288234081509b0000b083f6855d1c0006081415b002fd8802ebf216400240800481080050900c33d002a0207c00050080004f080013d0b9c21000a0800b111b0c84802608083ff001540800a0d2b0400a2023fe8000c5710b0004e02c97c003007eaa400360b8ae8001e86b3ec001a023ac800940c84f0009c01a7180006080cb35000294801e2a7470008c080007f04f768804e90965c002e0800133014f40801e08ad5790000cc80b00823ff900008c804808025310d682c800a080048b01cf80800c569ef8003c08002ef010fb080720806629005784814608031db0006808108ce8610002a52e554005a08b3237000028800a,
  0x80038f2b224480160801393004f5081200dc9b00002097ffc002e0800829005a308020032b90016c080026b080050300eb990102080565f017cac80620800853049bb082ca0806fcb00d3ac822008002cf146ba4808609f1221000010800628a5c4002806483c001808076db001b0c801405692400ee0800e1d0021c0802a08030b900501c8044080037300f49c801217c740000c0806553021d18815c08024dd001970801e250b4c0054080062f0d11bc806a08003fb02ba2880d8092b380008080025128136880160800b2d0066cc800618f24000780618f00084081ce650004088014200c2000a242484c017808027ef03b84481fe0800101303f9080c209a71c100001c80b45f1d94024a175e300080080007f42f11080160810f03000c6c804e14eba8000e77771c00c01c7194006a03b53800c00e4558004808013df00a728807444da4000120bc27e5000004803c,
  0x11149400ea0808c390016708010329f10008008019990095f0806004b950047a086bd89000064829247da68003608024a108754c801214c8c8000808179950001788064036b70007e08011f502ab7c80060800fd10413e880360800821005964803809c7c9500001480640210fc004e02b068000c0801073092a90800c080026900a99880240801b2303a6508014244648003c086b08900007080700803ab7002df0804485b66800240800d8b01d66080220c573c005408018d900fe1c806e080024108002a101103900242263f000360800dab00820480ba08368e70003b0809a0801d39001854814001ad4401f00825033000234800608006fd3b81d080e08b7c9000880801d090ecdc08092080222b019a8c83dea32820009a2389ec0014111a6c001208006f73b0fe080160816abf002f4c802608564ad000188803a080004308000830aeaed002a080015106db6080483ed990000e02a4fc000c,
  0x80321d07a4e880e401bda0001c115fc800060523440042080031d00caf8800208008dd00223c803408069b30032f480140807fc3000b6c80048fd90c004218d4e8001228af34000c0800bb99a62b48030080a37b00033c8042080580f01d418801409379000220ac884d00000c80080805f1100062c808a1c61f8007812f30802c80800c9d003f48814c0801b7313abd080e20c1dc4003c15a6d402ca080016152cc2080f0080020b0acc8080082468f0007c82b46800561bdce4001c080059919e1d480180825b010005ac80140891f3f000034800c08009590162448042805160001e1d2054000ca21f940012081c843000578800408fbc630000608092080688700044c80721c1d28001019e7680044080004f0800061098951004c20296800960815b150000fc800e080be9f007bd0800608001750331c48046080040f0179b8800802fe48008e0dc41c0074,
  0x5bdc9000120cc37c0028080045507f05c800c08208c00e008013f91d0d04801008001fd00846c8014080092500d78c80220936a8001e220794000e0812a01000260801608566f500021c801204f590007e06519c00a43d060c004c0356f4009c1962fc006e2e162008106ee6c0005a02f1dc000a40b888003c081183d0010808018a0a070001e080033d00660c807208004c700d530800c2408e8003808027370007a8800a08006a10026348050080135d0776b4800a0800cfb007da080200800b3f0c8f608034080413301c51880080802597002df88006045b5400180452bc0046063c6000240735d8004a08003554b671c801c915d5c00302c670c004a029c08004c092dc000c2080cca7004cc480e4083302300008c85d60803c1f004198819e08002393d8d7c8016080040902e860800e3a4344003a0778500014,
  0x8000ef08001a3134035024e0804e3503bf60804e031f64000418a7dc002428d2ec003ec1d7e8001272ea14005405ecc4008208073ab000df880067e4a1c00c215168800280808ad7005ad8804ebe22c4000c060e1c003248a6d0004c08005f3004ba8807808e23c300001880a20800503140dfc8266080087109afb8808808004cf017958800e87582400ae0800d690094d0803c40851800100803841042f488086940e1400160800175794dc0802678970c0004b5fd7c00c80b9d1400c008b7e4d00001c805e0801e25004b60833e0800b99005764805a08002b300cd7080040800089080019101c5d9003e96f6dc003a0805093001128801e38ec2c003c0803a13005cf4805601c388021c0800061137e6081e402962800600800f0d00163880660802b1300873c804aa802a8004c08003cb056d60809808539e1000130801ca637b8000268537c0012,
  0x80552700e958804a8e9e74008e01fbd801dc08536f5000140810208001150194a480340fe4fc0036019e48001408071cb0010c0801e082011d00124c803a051f30001208006cd06c53480aa0806e89012188805893ec2800540834f1b0002408006080153d2d702c804a08e160001c080467f000708804a080079d001e2c804204bcd003241f11580046080157f040fbc8080080006123fc54801c275b14003c0800ac100cbac808a4118e8006e02b5c40018081396f0018348070080115f002b1480060800e5d1b1d40804e097aac002a08003550cce708012052ca4001e1ecbd0001e0b84c4003629440800c6600cfc022401d53401c8c532cc000a038cd0002408029bf008778800808008530439e8800c02ba2000040800455040848801203024c00060409080018080571f0005888024080028346d6d080660809a9d002f1c80b4,
  0x805efd000574801c086664000273e4d8000c048fa0001e45557c00060800db724b738804008032cf006318803808000d3024298800a08dbd8100003c80180802d1f0102248086080bd6b0075e880489ff12800660b92f8f000004804e0b4be00028080010f0199b0802031f670000a0820e4b000a7480206e5cdc00781033c4002480915c019c5e8da403f80807d45001bdc82980800b99003d14804e024db000861c7bdc001008005277cc20c80800248e4001608000b3cfa3c880022e357c004e04c2e80018080195102c5b8803a08019ed0023ac804808bfb8d00009c80243298bc00122e42c80060080094d1921688026232dcc001c080201d008fac80780227f4000808ca0f700001c802e0800185080048b02c1a9006002f508000c1a454000020800b5100169c804e8d57a0000a1747d4020034c5ac02e2082b7950000f88010,
  0x801af303e6e88062084bb2100010c802808001910800233017ba5020abf7c0002de17f63c001e8788a800241dca40001c49a658007e035d8400180800fb500171c806e08007cf071f80806408013bb00b35880240826e75000210803c08003590852d8802c1c56e000340adef803a402da700016080015101f70480142367f4004e0800025197500800cd80488003c05e370001095ea70000c0829f800420801acf004d6480681a232400ca0877719000030805a0816c7b00017480240a689c002a08006170dec00800208474d90000f48060406ec4006606587000340800239080032b0140590014080006108001370f266100820804a4100150c818c0564b400020356c0006001fd00003c080149f003608800607a9d40082cf3dc800781b6918028e0eb68c048008010e70278948002650738003c031750000a7b33540014,
  0x22b34016e0803127000830816e0800463015f34804c08017a50399cc80120815f9b001758803c0800a2103162080020e9e94009a080019900a3f880089a745800660801f01009d9c807c11838c030808040210008cc804208002811131408004a0e4c800322d8744001008000c108001d30994bd008a06b460006030c4e000060af794006c0c0edc011a0800059080007f20faa900480816a95000d688024087a1d100003080028be19c00de0801a3f00437080580800007080018524ea0100b601ce8c0042c6d2d000400800a63011a908272080227500219480f00d16e4002a0827a55000b18802808004e101a748802a2d951c003c1bdc2c003808054190291f48024664a8c0094b6bbe4005a0f1ed800780800c891f40e880c8080e5070019e88076080015100d14c800808691b100002c80f60800683003be081966313d400d40804d51001b4c804e08007f7002990805e21054c0006,
  0xa15a4802b60800259008ab480083932440016545550000636cad4004a07fa9000420872c8900002c80280800c770023f48002d250c800220824e7b0011c4809e08048790004a882ce08004fd612eac80985f6d2c004c16e2c4003e0803c8504ff88804008003730bc5c880060846a650000b4802608035d5018040801008052c302cca08044883888001608000490527348054080076d00669c8018080025702d2ac81146c74ac010808001af03c684824687f210001a104f14001808004cd01d8c4800610ebe000a201cabc00941374b4006604d71803783f5c28002c28b8200046c4491c002c104ccc0022080e9ef0005b8803205ecdc002a08000c7015a008024081bc5f0001188030080107b14c4288036019f9c000611126000480801307001f908004080c0d70063a88050080be25002078806408025810278a0809c0806689024e28812e,
  0x83007c00080291d4001e09395800180805afb0011788096021d940016080015b00b160800613f254000e3a4cf80072d02cdc001e08089f5000368803608042190053e4801c08233fb0004ec8080080094901d2fc80488e9a2c004e080b82b0006288054080c7cf0001a08244080035b004938800808046390415788064080010dd827008068206b7000e410679800122a41bc000a12ae30005a7164fc002a543888006602ee5401ac0f9ab40150ab997c00de080993b000398816c080085f22d7f0803608029a100cc84801e080159b0200b8800e081903d0003dc80460801da700648080060800fd901de44800208ef30005894a1c002a0080016701608080a208006557675d48042781218002c0800e1d01d120801208008410032b4803422c0d40048080191b00480c800e02d728004201f49c025c3abdd400320802173006b988078,
  0xb603cc00887a79fc002008001d300895c8028061a04000c01bdec0072225ff000240800de7124f388030227958000c6ba93000680813c43002f6080d60832a9d00009c808485f25401bc08032cb0020f48188086c707000064805208002ab08003cb00660100aa08b40d9000044802e8868300024080491f04066880322b8394004e038a58006424c540006e01abcc043808a80c003a080336b00078080080800cb9001a5080820801bc50aac4c801408006fd0ad1bc8040080314b054f6c8002080475d0014c08078080179b06e5d08024034f58000a02a8dc006c083ea4100009c802a08055f3000bb8804e08008cb13820482640800107630894803608001190fadb8805408009074da6f08038080073700862080100800dd5160bc080680add10002e08000bf01f6bc802c08028df06d94c8012074cd8000abd021c016e05a5b803f6080062f03f11480c02b989c0024,
  0x80ab010026a0800e52485400040b43b40006080a10b001830814c080116f001c48802206a62c008a0800137d8a20081149c4bd800d438e69000ea0808f8d00591480102c1ce40080080183b0015c480280806fb5000a748056ba92c000c4080001f074478820c0814ebb0002e081c0080a651005b2080c0082247b000420802c080109d008be880066c6f34002e08001cd5870a080360800be90030cc8062636d3000300800955001a90802208006b9735b64809c052b84008a57da40009c189738000603a4940032080074f007328800408002778200b0801a08055a90020448036099ed7900001080a008006ad5a8a308350080092304a71080a808004a3184ac080ac2f5ba800440811651004a60803c080742d0011f88144080156500232080cc0855955000038813208b60890000a4803a081572d001650806e59d26c001609eaa8001a645a3c0034080c3b5008cc48012080013320c178800e,
  0x8016bd000a9880080800eb905b1a8801c08000a708000d302a5a100020812bed0024a480ae829fc0004ea4c654005208cd00000634b4bc0030080024b034d34805a080df670008a0808632932c0070080b165000bac803c0801ca504ab5c811c0de1640022cdb3000078080071f01c35085585b9e60004408ab5ff00005880ae0383a400160857155000030806287d424000c028acc00121087f000d020ed10005a03eb5c001e0a9ec0000c0800d4f14a018801408001910a7d80802408d0da5000068800c080018500c9e0801e08020b900f3d48034080052900d4f4812c080090700fb6480260803d190003e882460800115069ddc80300801807010cfc80340ceae40020080aa150033ac8004080179b000ef4800ebf2ae00070080452b001ec0815003246001700874bf700004080ae0801183015e5c821c0801ead0a81b480820800373040ae880120800f5b002634806c080035f30f36c8006,
  0x80280300322c80782c18a4006c08000f1080010f0d1c2d002a0807c1900188080a60810b9b0016d4809c0803ebf00e94c8012085b13900004880420809d2700377480d408025f70904fc80340801a1700399c80de0bf08801b20801271225a5481720812e6b0000c080a481ef080024042df00028083aa8100006080240841db50001c8803608076c300ea848032080d8fb004fe880b45ac8200220a86660001e08037f100054c802a296c700162023cac00380362ec0006081810d0016d0805204a3ac002603dd6000780800067259f9080548d28d8009a0801733005ed4800208000df3c5b90803c1e0a78005e0858dad00018c806008000ef105fcc805008000c505b784805808005cb0197dc80020800c91011378805207d484004808007ed0639e4801208001250800167042031009e0a0f6400120828f03000070802a335fcc015c0800c5f0fd01c832a0800f430022f080649f7a28011c095fa0d0000108064,
  0x1267ec00240ab9b4002c0bd2e4008802e89c004e0801d090d6878819a035884003602c608001e04ed6c0046100006d08ea7080480701a000366f9a2c00560a60d8001ec4489c0474080139f108a0c81c6080062f0536b8812208005152e63048016080094d01c098801408070e5016940801c174078003803786800046446d00054080486d00466880261f9c94003011875c000cabaedc000408025cf00743480060800d0101b5d080e60682cc00400800851001d64800e08002f90ceaf8802208844c006c0801ae3000b7c805031c9b4000a0860e8f000078803208002a500ad5c802a083c7a50000e0806c061738005808000e5080022d0cfa99000c080029562340080cc08082c7000228802438a720001415038800280800d21050c58802a08005f3d748ac80f088a0dc0026083e60b0001b8801e1324dc004008000a70c69fc81e8,
  0x45018003008000f108001cd0bf659006c08002ab0a09e080481673d0004a0809c350004e4818c0800f4f14882c861ca60c1400089fe3bc007e080a5d90025a0800a0801f390007ec802a0800b233e677880200802c5700cdd88010081f3cf00037880325952ac009c080158f08bd54806052d17c0034080030113a37c80325bd270003a4e7bcc009608005fb0e0b50800255e3c400b40f313c004c08011fb27d80c80020fcc38004008001392218c88014157ae0000a08006df008d0c80080213bc005a166508001008009777958b8805017b3e8002282566c00125d3360008008079f7001ba080360801ce1011aec82766c19b803d0266d48010a0806cc7002164806a08010b1016f80806e08001c9019d0c804608001a501f6f880c8080049308005a700363900280802c170009d8801802d738000608006bb005ba480541097ac00089bd524006c081362500274c8004,
  0x90aad3000030801403fa1800464ae5b40020a66c9c00541bb704007c46e75c00b015f9ac001e08017b9017680802e73ae74005008028610279d480fc19b45402a0cc25ac0162080a56d00017881fe081a91b00013c803c0800d8500293c80660800e5d0a5c0880460803f4000c04f29c009c0828fed0004bc801e08001b105bfb0800c08175eb000438803229a64400166340f80006192ad4002a0859f7b000078803c080033d5c4bd08036080877700ed3c80420805789003fc0808c08eeb8001c080035f007590803c43f33800200800f07003e08800a08011050659dc803c26befc00320804ed100179880640800aa9682e008036080300100b6dc807405125c000408a50890000248006080025700d908805ab95dac00fc16e114003e19dfb0000408253b50001f8805a0812cd900330c801a0800c77006f808042080079d03b81c802207c7880030,
  0x2ece401ec080413b01ca0c804008001b14e9ad4809c01c854012e0800653003f8081f002b9e0004aa60a240016080760f002160803008006a100978080021154fc000a0800407072cd880060850a3100003c8020048074003a0802ea50008e8805c080a7ed0031308006080044f01cfc48016080028d04d4188014083733700019080d20802173000ab480227a5c0800420802965041eec800e4b8b78008a0800e59054a3c8010080249b001fd4802a31d580000c0823dfd000eb8803c164f10000208652f90001648064022af400244748ac0432493668041a7823c40014046c3c004605bad000440802069159728802808003d7027f78805c080015107220080182c0e3000100821b4b00009080325a14ec0004036e7c002c07177c000c211acc001c0dc8e400120800599006d3880200edad8005a08018c7028db4801008070ff0012e4805a,
  0x301744000c08017230c401c80061b2650004e1c6d0c0064082308f000ef4800e08059990020f080460a0cb4300000c80605e767c00020800bb9024fe0808e08003fb08005950072cd00140800b5d001724801208000e5010108800c0802b4f001fa08094080002908f958808602b2440036027640002e08000610800107055f5d00cc02ba7c002008c7b3b00008c80285f79540008b9644c040c08004e10bf6f4842c04fee4002016bdb4006033ae640052118b48000808013f90cf5f8801c08025cd0b4f30801a0815391000734803cbb7b94000a0800cf7004b908062080089b717e548010082697d0003e4800c08056d501110c8032080098f00a73080401dd450006802f7a0002a0815e210000dc805e0800683292b90804a2e5884001e0800b99061480802e0470dc006cc983c4001a1ccc4800181af9180024080041b030d6080820803c5b00225c810a1dee38028e,
  0x800cb318eca08116022d9c048cc367540064081b33100042c801228785000027295cc00a20800e2f020a688006151e7c004005343c001208096d30002b8803808c2149000068802e082984f0006e480380805b190002bc825801ec94001608009a30e4c60804408029c3001e28804e2371f400a008001cd008ed4801e0805f33006600800603c4a400309748a40006222258002a080006b2caf24800212c5300016080280d0024e4801a0800f0b1e8b10800a0800043121434800c080088335814c800ca2198c00540c04ec011a214710000c0520c80080068a38001c022260000e150d840084230314009c0801f7500b2348070080121f0923ac80120800a8b0375008008682610007e36df3c005e08005810373f8800c023be000120271d400fe08000ad01c300803408001753017e881440801a35090d5083360802b4b0097a48368,
  0x80b0510030d4801e0800dbd032ff08298080673f00030080440ae0c0d000008800a080cb5900063c801e110088003c0feaf000302a7dd0005a08001a31a87048008115c7c000608000a70800257148b81001c0800a1f2454488038080db8f0007888036080036d03976c80282a530400260816ebf001630803012ee10006a4336d400680804205002ccc82f20800cb503d128803c0201f00062080092b2a76b4807c081dae300141c802403fda4005a118cf800860807e710016f4817228a1780350083e49d000098806608128cf00032c802802f58c003698442000420802f450017dc800808034af00047c803401a9ac0014a9b4fc003616beb000ae02429c007e2d1a78014226ee5400e40833940020080040708230c80540445dc00180804b31000e3c802a08023c900280080580809241001e30800e0800815002b6c80580ebdac002a0806a4b000b1080a8,
  0xc00a900004081389500088880062d9e1c001a040088001c094e90002c0767f8001608672950000548036463380003e4ff754001608fe98003008081a7010608801e088b6bd00003c8036080ff490006f080ea0358bc005008002e703705480702000005ab5eec80f2080b609000268817a080156b03d8ec82e811e5ac00100c19bc00720551d002ba0800e6b00364480fc0800fbb000f5c80100801d210f7b0c800c3722dc004408049ab0003ac804e080085d21f5188004081e2e300150080380801093007af080480800b57157c00801608001992d6ef48006021258001e21434400840804369003ad4801e080c4c9000f78806e080041b00f334805eb55ab0001a080186703c85c800a080079f00ef888018080119b06a698804a097949b00001c833a080130700387081520dbe1400fc164e7c00422d02300004082b11d000138801e01d61c005436cec4005c,
  0xa605c007813410c00c80806e7500fd6c80ea0dc478000a08038cf02123480c20809247000fe08076076df40126020ce8000602385c00260800097451330802a0801d350071d4800c081695700037c804c0cf69c000c02394c00540800fb541447483fc080048b02c96480120800161145830806e0800f533ccd0c80420902bcb00001080420800b3f00187c800a771a98001a112394001208048f7007ea0804c0803103002da880620800b510ac70c805a0802737023dd080d008002a508003cb010d110066a2a32c01ac5eeb9c014408011a70aea6c801008004452315048086086668b000058802e0801241002c4c8014082c7d90000dc8012d3ceb000040800305164e088048dc17d8002603d5ec0012103808000a64c92c00a20803a1500075080c00801c8100783080240c77b800840800c070d5780809808001b7218c90845c1047580046080042703026480020800b7b004f18800c,
  0x80d96d0010f8812e3c7a440298080064900360c807e488fa0003e08014751934a480341298c4007408003c7003c8c80220800d8b02c9d080241e1068008408006b9016740803e080253d007244801220e760002a080521502aa8480580801e6d00c78c801e0442e000140800acf5720a8800a05352c00440814035000154808403e62c008e1092d802b25b9af400a808acd8f00002480204ae58c001808044c9001bc48046065e6800741841e00036080041b00f52c80220803a4b0517b08092080058f0123d480483f3784005a022f88000c0650f0004608001c12bfbb482960a5627f00000880540800257080037100c3d101cc036e58002408000a3018810804a08039e500451480a608700e1000150801403b9c800120806a2b00248c803a01c2f0002c357998003c0800eb13a2b80800a037ecc000602d960001215825c00c00800d552ace348018,
  0x537454001c080028d0069fc8044080d4f90070e48058080027700da7c801811f04c003c08dae4b000024804201c3080098080005908005d5032cf900400be0f80036088fbc700009c802a0800c4142ef28801e0801f910829ec802c1f99f400b208005150463e08050080326b01300080480800ad90488b080d208002f5011ee480280513e4004a5d2288007e0ccafa1000004808a08003f50912e88376a5e34c01fe05a150003855a980000a08013df0012e4804408036530649fc80a60800059080030105848900380d92f8001002ee78001e056e140018030fcc006e0800fd912bcc080300550600076081c933000564807233d95000145c1fc80024080296906e320803c07d1b800520800329127d4c801a08045ef000770800431eeb800024f742c002808007cd114714800e0d3d9800e24a90c402420803c65023030801e0d5824001e0801de10641088178,
  0xa8914005a02a9500034272118005003aee80004080a0990019e0800208058f90044fc805a47696800662bbd7c005a08357ad0000f8804e07be6c001c08a639d00005480b608010790195c88064081c98700186083540276a800d80feec80090b41ae803b40fd980000819c6d00072080038f0abb3c800a048d98001e080263b042d5c805008008f503885480060801b0501265080460c2eec0042080072701b18080142726c8009ccd802000cc46d468003c08019b11ac4b0801e2fdb8c00900ade0c0070080014b0baa2c81ac02873c01300803e6500e8a4817a080178d0037c880180808f69002718801232b8e4000204751000362dc7dc0018080c937000af4801614e2a8038008002c508004490131c900523da94c004414bc8400460aa370008a080753b00f18c804a0826ab90001d8825e082d65f00005c8024,
  0x234fcc003c051b34006e082260d000490800616318c00644a9664009e0800bcf4ce260807008006fb00b580808c1f09d8006c080121f146ab0802e1613ac0038043da4004208003a1a46b40869492f6880074080049d0a997080160800b1103efac80200f488c00b4a69714000a0800175063828801e4ca04c002c080160f006404806408001a500a13480360800ed509fa8080125bea8c0012081f78003e080035b006374819e031b8000a80ec1b0003c0b30f80006082ee850006648022080035500d7b880a208000615899d48176258ae8022c08021dd009720802c0802b97000ab88354085a200040080b6d70013208030080015d00de008012080011506d2cc802a088b66f000048802a080080503b3048036080074b039df8806e081dd5900100c80042e6e3c001e08a948000c09cb10004e03bf6400840b121c0024035c640020,
  0x395d0000202831c000c0800f071ca95c80909e851c0004713a840048066a74004a08001cd0800427018a490004024f6000620812eb1000cbc80ac1f964400b69171580298024be800488170680048080044309b0b8800c081adc7000210801801fd40004808000e308002950f6091001e080147103285c8014216c2c0030036a1c00400808a0b00aefc804e0a8ed00002081186d0002fc801c11709c000e2d6d48004c080094f1dd8a0839680b0440092080592102461080244cbe1800164b081c008c0800bc30c494c801208006ad0031608036080069d01d7c4806c08043e102e1a4803008bff2f000014803408f1fc02a604d6e8003208152330024a480220805a95000ae080140a220800540801fbb134330800c0800503036a8880d6080147506afd480620802e3903ae98801e080d92500097c8046080546b008040800c3fece800448c7220002e,
  0xc3724800421a7d5c00420a9950011c0806781007ce8807208080770002ec80820801e1301c050803e08028d5004054803c03967400580693cc001a02b9b800240a6ff000100800a3916d7308012080cc89004af48098082bd17000b54829ecdb180002608006830031f480e26d04d000240801843058f9881800c589803f60803ca700f00c80324a3ba8002208000951e8f4c803208006bb4b9350805208002bd0063fc804e09435990000308014224288000a08002690064d480080844d410002bc80360800a7b036b4880365496bc001878c93400601eaed4001808071210002148048080a7950070f480543201c4002a08015670a50a0801240430c0004cfb0dc004e08042cb00070880500800a8b08bee8803408024af000b70801e08b899f00002480b6080038f00657881720ce39400260800b6f28dcd880d208207d100158c813608302530003d88230c4f588001c,
  0x324c000201b08000034170358010a0804a1d00043482e008007510c8d9c804a0800745027fd080ea028634006a080016700e3b88042080a5d900bcf481580e13f400c00d99f4023205a9f0009e08000650b00548016080201d0c0e58802051b308006a08067df00daac802a0800dcd049620806e080103d01e3a4806a0802dd3000b70802a830784002c081465100013c80062703f80036080110b20c1d4800a0800e5701bca8813e0801d9f0047648272081297f000358804608b32c001e08005db0091b081dac9c11402060f18b000480800757039a40802a081aeb5000134801c0acb240020085f7cd000044802260e85000e6064a6c00180849e0100004c808408f56400366e75c0000408005cf0028f8800601fb0c000608003fd0c096080360804fdb005d3c80a20800abd00a05082000802d4906f05082080800b572311e08050080003b08000530f184100481f03d0001c,
  0x80cf6d002e8c8098bbdb840010080010108002230374c50026080002f0899808006089a59d00003480220800eed005b50811adc21d403aa080143b005e4880ae087087700002c80701cd37c01460e8ee000d6023754006e5672a8001c114420001a43faec00040b2af4000c03414c0008080152b0be774800cb153ec000601c408008e04c32c0012080b48b002508804467e950004808117d10001408018083e4830002b0802e080029300a08c804e08098a7004cf880c8058d3801ea08109630002f482340804bad0026dc82e403001c00ba67e05000fa0800137080013900f025000604fe9000aa16d594002408016f900508c80121297300010080eacb000210803c0812f7100037880500800d3f00bde8801008025f7011d788002083dfff0002cc800c0801181000de480601614440040080019908003f100fe3500180803ba5000b1c8018151854004e08036cd0207608030,
  0x8002cf034a6c8034081cba9000234800838f414005e430bd8008a04c6ec001e320718001e080029308b47c8062185c1800160804f81008db4801a080077900a97882b20806037000c5c811a82f3c00040101f40000608013eb01c6ec800203f19001020822c37000a3c80460333600078080075700249080960ef39400660800d877436588116080012508003050359e5017e080064d20d03080e6083bdb500037c80160b608800900800577002988801e080501d01c7f4805a0800e7d001a5880320801de100955c8048080c81d00517c80280800d1f19c314803008035d5001074800c0800755010284800e08047dd009170807c1a1d38004a081ec4700010c816008001f308002d70177550008146e34001e9ad768001003bb6800380800d03001678803a0800d3f00159c80424be0d000480800029080003d0ef1010054080261500e0e880180660180036d99efc00f205a96800dcc59ca00102,
  0x804b8502428c80240800427063e8c805e08001df02529080a80800da363df8080501f9be0009a0800f9500e7848260080b587009ddc801c6942540054080071f004194800808051df0003c48094080047f0057e4800e57e9080006083edc001608744cb00018080840b4228006c33402001ce0802e2d00284482ac7204140036083fe090000c0803208189f50009dc8042030e6800ea6bb99c006c08180170000dc80282d4b3c002c027c94003602fd380010080011b0a6bd880084c73d8006cd6795000702a0390012e0803457063f94801008002a50582b4804a08ad8c300002080820802fb304f134818205331800040800edb3be050804e0801e2b03b364806608003b98f73d8801a08008279f1ab48018163964006a02157001520851c8f00004481f80800ceb05a84480a22e9288007c0688e000540800f7f482658804e0350ac0026153770002a,
  0x80023b03e62880440804c0d007580804814453000881ca76004520800cb375415c80100800c73004efc8002ae4178001021f3d80024081bd0009c10000657bf7c8801e123edc00141bca9c00400807fcf01230c8006080007108002ab0433c9004e080619300b6c4803808018f514e64c800a01f4e80006691dc400501333b40012091c4800160800923022ac4802608003b3006e6080606dae6001cc080828100847880c208071cb0046fc80480800abd3096d4800c080d6ed001714803a09c978009612555c00024f94d8005a08105cd001e1c815008004c100658c8250091ba6500003c800208000c7020c00805208236f300017480ba052a580018186c7800740801c4f0029908022096e1af00000c804e05d9900006080120d002bbc813a080021d08004070087b101ec36e918007c080010d5ea3a08132080570700a59c802c0800c95112804804608003df07e438803208873c10000ac8090,
  0xc4aeec04160801ca30012b081500800ab501c2508292081a2f300015c801a08090df000ce88042b6e66c00400800e27002394801a08003e50800445004f61000a083418f00021c803608004cd6d476080ae0800773003204800266a1c0001e082491f0006a4800c0803b2100cc5c8016080028110fbc080b4056cb800920808cdd0053d4800a0800b89006ae0801e08002ef1893cc801e0800d3d0ef7188002082afd7000ca4801e0828715000418803408033c1000900802c08009f7002758801e0807091000b5c803608074e100100080d008002e3009f60c26a33ff6c02be0802e3301f1d081ca081357d0004dc8096081596b0007f0809c080081559a8c8812c080fdc9000340800408020e707fc988038080392303d67880900f45b8001801bd18001c02a6c00018080094900d3b08012b9343c0012410c58000e08008cb97f124800a3bd7f800420204540036c7825800ce08058150002bc801e9ccc50000408019330016388120,
  0x80cb290022e0806e0800097580f6c803a0b9e50000c77ad68008c03356001ea080031d005874804e0aaa3000661d519400780db29400540801ec100144c802c0a4df400120800fa10081b0802808001fd3ac1408014080844700af28800c7fd680002431271802ee089ca2d00004c81ea08005cb0e28188024060240007408143630000c8800c0802c870589c0803a08000ad08002a1091f1500b40801ab90f56f480b6080491f0008d881180a24980012d037ac0018081c1ad00077480320800773003b90800a08030fd00186c80060800b7b0060908044080f21b0053f88054080b33f000a40808e16110c000e01c9e80028085ee6700004880b02727f800240800a490070308022080c1c300276c8078026de400920705f80034080035b00d350802a08000b302d0e4801a06dd08004803ec480088080244d001c08802408008f50287a0800808010a501c6f0802a0801f750025b48040,
  0x80ae9d00060c803c038334005438bf8c00ba0800c73085380817c0813297001c88802e893bec0068a53f44007008086a7000924802c0800199035a44801e08002810cf35880540800511110d4081383e77900052080130d026e5c811a38dcd80140cd27a8000667ad04001e0821a2b0003708028026ca00078080175d0078f080301fcb30005c08105bb00197880760a7acc01ce524c70031a0837d95000044801c080065314af248014252a94000c0800b1530b944804c0808c8900f30c803c080015b080018501a9654050cbeb5c001e7e9398005a2092ac001206dde000b82b3ad00080bcb51000220216e4002c080ec690001c482280800a7b018b8c80a8080863f00196c8016081a38001208004d505c7cc805c080023b035aac80640800a2100ec7c80f20cab8001960e5ddc002c15c26c000a2c18280074062b000010,
  0x83b8cd0006908054109158013a0ad6fc002a091820005e080205f11c6f4806c08016190055d4802a08004250060a8800e0803f9100724480ba075628004008006494223588032080061100821c8042080778101340080040800f29119208805a080538301176c801e08001b12e4ce8800654dbe40096063d50011408017a5010ab8802a0801efd01f23c803238c270002803006000982e4c50010c0800277078af88258080006d0990788102023a3c023014e664009008e91e3000034805aa12630006008003b30059b0801c080005308aac8806ead05e4011e080010d080015b0b9b2100080814e67001c9080107baad0002c08673010001488012080107b00346c8052084ae4b00033080087e5900002808092710002d0805c2addd801060800025080016706294d00ea0801b9d09f37880200802e790014c881ae13fe8400029b1d2800a00800f0b003ee880e60872cc0226080cec9002ca08006,
  0x198f30005c065978001808005ab76f388805808000ad16b768801a057f5c011808006bb522da480a208001cdb5b3f08066080017f017ba4802a0803bd70003f080140805e690064888018080269f0034e8802e6b5914008a029058031e4c05cc01ca08000df1577a880364b15dc00065b8bc00048087c68d000190800a0804ccd004bb4802a07ba68003c080229d000990805c0806c7700026880304fc44800b2086c14b00003c805c08074a7003134804c08006c54a994c8020081add700010480340801bc500168c8060080481d0008dc801e0800269080044900a3e101823d9594009415e3f4000608003373e7378802c080732100be708028080095900d080804208009f50146ac8020080121d003cdc808e2fb92000320806f2f00023c803424846c002408005fb0088a481d60801933000e60804e02ebec00a20800be10c260080b40801cc900ee4883d6080017b550d04800808014e329b4a4803a08000b516b2e8800c,
  0x8a1a5f0000a8801a316e04007c54defc00026b65e8003a08003fd02f25c801808011d11300d4800633e058003608001f300b03480500ba4fc0046080059f00fcc082a60d9ecc0012085d6b90000908014080181d01a75880700c66d8035c05951001f808007d3008860800a10eaec000607bc000062087dfed0000a481328eaca8001c0800dfd00132080c0080042701a6a08038080060d009fb0800c022a08003a0802773001f2c80020806283011920802a03a5a4004608000b3052d40804203c0b4000c988e0c00141005dc006c08002b302fd64807c03da94001e0808c170088b080ec097dd610000288016080069d00267c81c208019510085c8813e22f61402960802fed01ce40803c081e3530000f8802a1347bc003a080163d0f84008080080002508000f174590100300800bb712a7e0802e080037300447c80f6080011901cdb880e04955d8007c080051b00dfe08078,
  0x35bd40038268ab4001608001610236b8801408000d342a4f080180807e730017e080240662d800960222f4005808390d30001bc808609863002888191600274080149f00112880386cec18010008003a996eda8806203b6ec0006038228005808100010008b8804208089fb00066c811c080055101f834806c0851ccb0000dc80520524d0002a3b1a5c005a08001b702ec38800806ea0800120802027070c24802208016070063f0807e080c997000474805a080006508000970bf5e100440800a6313b728802414d4f0002808009ad03c840802408006bb80392880c00801d75000c48809213f324004c11fd6c01fa3b481803ca080055703cfb481f408004810162c480220804177000768801e080006b08000950574d5001e08713e90000308032057c14005e0801ee300ae30801408015830035a880280800c07004698800e173bac009602f15000464e446400b008021a10042648046,
  0x800b5104a3c8813008034af03190880d8080259f08f5c880cc1f6bf00060096810000e0ab83c001e14bfd8004e269bac000a08001c1b519b8800e0c32ec0082080550d00073882221e30fc00201c3c4c01d8080298f00078c80b402121c0008080040f008d94806c057184004e2242d8004c427230009e147974001c08a538b0000b4809e08012bf3fd1e0802a1dd65c001608008510049e0800208090af000afc801c0802f75003aa480260815601000668804608000df36a77c806e07fd50005a67f1ec006c0803f5f00065c8016760cc800e04c25f8007808021b30072288190080051b003e888182080946900076c816208004696a7560822608001bb0150fc8026084c81d000388803c0805a1700a33080a008011c502631080060644f400ae0f9378022e0800eef1b3924800c0805f3500a50c801202eb300014548fa8006613fa440064,
  0x92ad11000030815208003f500431c812c095536900001480540ccadc001c080011b0f3c9c804890b31c002407056c00180800c070084cc80081c63ac004e08001b106c5208228080160f00f4f0812a0801a05002f94806213bce800540830db500007080ca0890a2d000024803008096c10001ec801a8771a800dc080088305f9d08236080116f000f4c827a0fa590000e2732840024082908700005c809a63ca080026024914000a08014b10aed08803c08001bb027f60801402b4f800300806f3d01da98803401ec300014080507100e858801205cd040084080094902f0e48048078f4c00a008022870037ec803c07ec2400b4c759b4010a0800ddb00ab98816e080f4c3000284818008165bf0010948082065b68009c0805639011dc080126f9f2400a2080003d85dd78801e080a5c1000504800808003a162068c80240804121028cdc802208033f10012008042086b5870001748032,
  0x841575000090802008012b5085490802e299c940014273634002805355c004e2c91c0002c08144730028e880460710f4002a026ad800540808a6d0002a080d20800df30388a4808c01a6840034177bf40050080015b32c56c804e080008b05f98080541f707800ee080017f019f1480121d4b28003608041e701749c8056087f01500004080888c8b9000ce04595c024408001f308002dd013435013808021350503048014080033d01141c81f0022b24022808002ab6d1fdc800e84d8b800880800aed010608803208023ad10aa2c800a084887b0001e080020e998c002408030ef0006ec8042511730004008016af02961080780350a0009208006cd00fc1480180800257080042d006e55003c0800b4711719c80640804783000804807e08016c3001050802c88fb98007208069bb001eac80ac080134500af7480360258900258083d6e500006080ec080048b010808808a036a7c0082,
  0xb1cb04004808176270005dc80780800e9b0a18ec800e0800e5d0025888006080beb100062c801c0804f2d0004a4803602713800fc0840ca5000480800801e850006a03b214003e07f8a00064080082900c73880080842a8000408fdc0011a2ab544007808333fd00005481fa093d3590000288406080d867001af481560802275050df0801a0804db1005d1480828c1e8800060845a0700008480620805675004b58802408002bd0161e0804214fdec005e0800a8500be2080660277a40026723a18005e1133f400a808016750c4824800c08299cf0002648032086e5ed000040800c08007eb08f94880580816a5f000738805608560ed000034800401da6c001a080181300887080be0808e690002dc804a0805e73000e80807004a5e0006217ce6c01fc08111ad000b0483b00802add02782480fa7ad5d0013a080690d000cac80640802b970144548002436430006c08001150694b88004,
  0x25ae400181e7f0c00240804e190073dc8066080a4c30004d08058c2a600000e0800eb918d18c838a5a7fd0042c1405d8009c1ac740001c08011810a62188030567c7800021589ec0052080025904bc00800608495df000294802a4b99600062080b0b1000154801c317184001e0825eb5000108800608f1c45000024801e0800be101f560807e08004cf07cca4807a080092f0020b0800a8088fc0074482f0c0010362de40170080f2b1000e2c803c264d34008208028130239b88030706db8006c08078d900828080840800283042f18801e0df5fc005ac97098002c2b879000100802581000a50803c08c2c8900007880622cf3fc007c080008b06083481641c5acc0516884258007808008f50022888094068df00066993f54006e08000c5801128801c080b3e3000930802008004250057d08030082a6770000d0801e3ede5c0028,
  0x9830100044167ba8023a0800805c4e8a48228080d727004d5c800a08000e503b730801a26017400d2022cb8000a0800097080020b01f02d002a080017b026490806649fdac0068080ea7100050c806608003df130f888058755538000208029d502e9dc80648b3d6400182a3f5400420800883015108803c0800011080024b2c4c01007a08000ad020164800607f10000104ce8a0003608015c100c54c802c0800ce30143e4804c170544001808006d300a584803007a814004e08002ef0fc67882ca58752c02d2080003b084f2081b4080120d011508802a080668b0007a480b410482c00020c0dd80024084c597000050801658e7a400c008000490b7b0480540809e3b0006e4804211da3800aa2a35d4003c0281bc002808005b300e9f48054304434000206d790002a0bda5370000048064080179f015654800c06ba3c002c08131b300019480340801bd9008b748014,
  0x8002090145d48036092118f000048815e046d9c00e20800283019f68800e44be1c005220a4f80038080ca09000a78805202220c01102542cc00b201b870006e082361500043c804e0800bdd016738800a080008b08000df0484a50134071cfc017e39684001d014d4a0005e08162d10008648078071eec006668107800500c99c8004e0264ec01723b7a9801880805c7700039880040807d5300237080900802c59033390804208334330000548050506d7c001e18953000040801f9d00538880a40c9520004e08014cb369ee48046092658007a0826413000094803a081fd3b0000f080183419a000605308e0004808017bf005a90803e17a2fc00301272340066045c58004215a5a4009008068d700025c805863be2c032c0800d0302fcb4800a0bee18000808cdf8002e2727e40002080010f041fc88004,
  0x83e024001815868400160803bcb01e25880204b92a8001608a038b000024803c0802831001e54803c047cdc0078080001d21b55c8030080a213003f6c800808001397a641c803c080189d00e4d4801808023dd00b30c8036080064d007c58805208a25db00003c817002781400a004c8fc004a045b60028618419400060802bcd00a0f880500589480018085ac1900024880400587e80060289368003641e14c009e08009fd003a70804008003fd1043d0809008255ef000ed0803814714001a2080022d34599c8026080026940bf50804e25e614000c08001cf01fc8480403dd2d4005a082c70b00046880c8081405d00044882680800ce5810b2880e608002dd034ef4820808000e3a76d548030122ed4006808b48b700004c801e23a560001008001c9143d008018080877f00027080800800337284a10800444deb8000e0800e87002ffc800c0800527033acc80547ea45c007c,
  0x1f2f88003c0808ba3000bb0818a080121d05172c81a61ffa90019e080102b011c4480b8024744003808a20c03d208002239ea830800a0802b6f0a73048006080067f00441080426998ac006e080033b019d30801219cd0c001e0800a9f0c3310801c080020929ad3880260801b73188be4800442828c00d208104390041408032080041b27023c802e126a800050042fa0004808012c119ca308022080099b00534c800608003a9910500800e08006110862fc800404eb04000c0845bbd00003c801208d120011a0800293005f64805008005cf00350c807008006f703aa1c8198080016702d744803608000df0210f0801808001df409aa083ae0800b7b00396c829608a427b0000e8801608009ef0042fc808a58fb480020080002b05e05880a621cec4002092f5c400240801bd700829c80101df2440074080010101084c80720802593048ef88018082292d00065880180805fa10016e8801e084856b00028c800c,
  0x81db570001e4803c081248b0010e4805a01abf003c008013910170b080a0080e00500051081b014cc10004ab78ee4001e0bf6c00118089523f0000308036080204701e894809c080022d11aaec80323b4928005a0800e35014bc4803a0801597006d20802672df1c001e08002a50ba158804624adc40026323a80003c08bca8003c044410002e0cd52400266b7008000608012230092248004081b38300015c807e02e3080024088bc6900003080325ba17c00406187d40038324ab4003a080556300049880440a6f4002f8080002f0800053345b71011608d042900001c81b470f76401b608004c702295080142e7798006611ade4001251ce68001c0b3100003208071e10010f4809a08005e7013cf8803001aef80014c84520001e085bf1b0000c4804c1e52d4000c08040a303e79c806c080023908004b1015ad5000e081ecc7000700800c,
  0x8054130012b880400803feb004ae8800c08009fd0185a0804e081353700093c807a0858d0004208107770002e4802a08059890055e880100803f41001a88807e1c9794001846b8f4005608b73b90000408036067e2c008208030fb001ad08018080857b0007e0807e01c7c4023c080163d2f743481ec080f8dd0006ac8456240fc8001c08006071c6290803e2f897c00760801139010ba8803c0809d00012080114501d88c8032bd1648001608ea03b00003c804a08ce86700006880044953c0003208890e10000c4801002e1ac000e08070c70066e0802808006ad01029080563053440004c356dc007e080024b08004a30076e1003013a340000c080079f00ad8880a4ab07a000425b330c002804c59c007e080266f034e90812606891c0096041c88002c08000bf025b4080780800709017350809a02e524002408012c1001b3c80fc0800cfb03ea6c806c08091c100066c8014,
  0x157a08000a02766c00360800119022158805a08043c70065ac801a03f6e0001c0818a9d000288802410000133d70a080480800fd3003b10804a08013f90013fc801012a6ec000c0a360a500000c800855495c000401cca400120800527003948800c04bf90008c48d798005e080134902bbe480140801d87000dc480288cbb0c00540801b5500141c807e08002b3080048b00f9c1010a080489700183483d208013bb3c2848809cbc6ed0003408011270037c8806c080023b079cb0804214958c004e085de6300015080b60800083028bc480640800c83001524801208003a1077f58801a0805d0b0002ec8190309624012e155c48000a089dea700003c800808027d100155c8084080021d08aa84806c0800a9f095a5c80041c6c8c006008019b5012aec80c008087b3002a6c80fe08068030002608150080002907d00083700800053100006b0b45a100c64dae3400200808be100be648004109fbc00085587040042,
  0x804a7d020f40803008075b9008820803e10b884006c08015b5000ac4800a8c8b78001a138574002e08020e3005a4880380f61a8005e01e69c00260c7d9000060800d69021efc802a08085f9001090808e04328403b608003d104425880640815a210000c08048a588500032080064d106cb48006080050b1564408004026748006803ad3801080801d0900122882fa0f58cc000a251af000261e4fcc002a28ed70002e08289db000384801e0a42680014120610001c0800151080033b02fa49003c081f9430005408054a929480002c91a8c0028080051501620c806c0804b2500032480020b3368016c0803a27001cb080d4262ca803cc0804f3f0003d08052080141b006bc480b028be3c008e0b6d9000aa080bd6b00544480480376ac004e08000e90800565010cd100660803fcd02b724808830834c002a080038b3bef80801e0800607013bfc803e,
  0x800355129ce880100802b97003258809c65b170008440a23800427a094c00c8087c7d5000124801608001511de09880d4080474b007dc080427d8dfc001076c3bc0036080184d052bf080540806c7d007f68800608002f50380dc801e080018d08004eb027cc1003c0904eeb000018801e0805449005cac80320800bfb003718804008c01030000a8809208064db0023ec802a08023270084d0809009e13d90000108022100002f08000473dc08d005c080118d006a04800a0826f65000f00808a080229f036774804808001cf2f6fac8020027c440024a8b04400280575ac0032080543b0005e080a208018d901195480220800607002778832408002e3006c30827201e574002408001df02a2748052025980002613e50c00220800f5b0da79080060803c71001a048002cd736000286342900008085dd0300028080369c0c2c0030080026b7727bc81500801d390014fc82080803d2d03e8d481740aadfc005407d55c005a,
  0x7ed738007008002e30a2468800208000d3121c9c802a0801ebb034840801e080095500b494801ec3d118006a0895bc000e474688000601d4340016025aa0009c0809f430003d8800c08001f3086790803e0c73c170000048052080704f0003f0800e080010701051480280f8cac001a02281001207c07b001e608004e104e74c80420806d4f014600802e080010d42113482244545dc02760800ae72a8210805e08037df0072b4803018f114000c0800bb72d9fb480600800ce30055a4800e0802fe70062e0808a3df4b40040080070902c604801808001990236c4802a080bf330005288044029740002209cf62b00000c80c001c194001e0f2f4000360805c7700027c80b0082b67f00038c802e08011d7041d48800c680580000c08067df0002e88018080d177006ac8800c08017232902208054025cf800140800c89157090821c10b17800421da844048029ba3c0006,
  0x80f8f900084080aa0806f53008cec803013d06c001c096443b000024801a197860001e0801085002dac807c7ab1dc001802baf402420c302800301de9e8005e080076d0bcd6c80240801cf900b094801a08004b1007a60806cb5e7b800dc08000a704a25084a625f7b40016290328005a08012291ee7e480422f2ce0003c16b5e8007808006530425b8807a08000e905ec0c803a7352d0000e08015d7089d5c8150080206501e6f4802808722870001a480120800fa303c120805654eeac00b4262e64001c1ccb6c000c08000ef01592480380800071043b34804608020ef018d808018080064d0cb3d08008080541101fac0803c022408000a02c43c00080b68dc00dc9be1dc003c20097c0026262108001e163a2c00d649e84000b0080009565e2a0825008000a701be408314658708016c1761c0011408000712113988050,
  0x800f4d1ab984800a0805a5b01c9c880062b2eac00b60807969015130805205892c001208b308000c085d7930000308024080aa9500a7888024b5fb0000e008f7400070080044f50442081b0080002b080011507590101200800bdd065f40803c080368f002aa881d41608600282b1284400de67866000c808001df72d930800c3869480024076070002808010af0169e08012080118d03e1e4803e08005c9028f00801c080669b023c2880240800d796bd480805074332000880812e410000f0804a0815ccd00148480060333b000123f2c24002408009ef4f55bc802286dd80003808003732462f080361a6edc002a02521000aeacbaf40012080095f14c410818c0800b47159d78819cd2f78002160800f590037a4818c080136900fec480900d830c000e080059500760080f6cd941400420803d7b0009b0807608010790451bc801a38a410003c03e6a8001c,
  0x7db8cc0084abbab401080532d4001404e17c003c080063d0064f480540816abd00021480100547ec00b008025ab080b848022080009d04d1d8801a07492c0118080003d08002b3065b2d000e0816efd0006c88034080025f022ec0817008024d90006208352185124022a080306707a038800a040f2c008a40ac400036080091d004e24805a08016db04d520807e4affc4000e220328000408000ad0800101042001003208a6bc000a080ab8900286880aa9e08340048080335f05cbac803a080023903fd50807e1a3814004a080056521f5e080280800a216b4e10801a4ef0ec000a6930a8001e04d4b4001a08002e707b5488040146e98000e080229d11809c802a10a1080040081cc310001f88176921b8c01900218c400b6080247f0009b0837e0803daf001214808a0a12a00042179dc4000680add0000408000bfa16e38806e2280740018,
  0x1356e80042b476ac001208092cb0041608090080008908b580826e0cde3c008a08d217f0000308002c2a02c00580819a4d0011c48008082a025000514801e08001cf00d1b0805a04d6d4004808ea97900001c801208006d301ad38801c08004c7004d10807a08001250162ec8210ca2974014a061b08002a08051470008d480642f55e40050080c4f70003348066646b40000a448cbc007808006170404dc805a084dae50002b880607a2d88001808001cf038fe8802a442be4002c08008dd250354806608649b10000a0801e083c39b000064806408004a39694d4805a080029508003c7018589004808027530040f8803e1c1c24001c0800373bc6e2c84d477682c002008000bf23dd7c8084247244014a080435700c860800c396a28005a0639c4003a08000970aaee0c066080121d0293048054075504002c33ef7400240800d210027a480060800ac11c92408028083a8610002708012,
  0x8045d900192080743849e8002e080f02f00012c800e08ab80003007912000c008051790080e084fe124264026219d6a000060255cc003808000df0c1f6480280785c4003c080008b08001a52d88bd0008d371140012080084101880880820803b1b0033cc80860300080096085e6a300002c803a1996380066080529700180c804208000a3139458802c08000d3251ef0807c080069d00271880061a376c002c08000b3237574800c5068c400460dfe30002a21a554006c0804417002f9480144d8eec00340b24f4001203741000146730180022054cfc025408013c3004664806452deec0026080356f0641a88034080008908003ad0203a1000e0802af10527e48036091958005e0800dc700231c824e0834bfd00074082680805d65000450800c080074f01a74880300803c1102098880907e4c980006080015d025344802008030290011bc8070081f2e5000f5480f2,
  0x634a0c001ca0c80c00320800eef234b688034080083f3e2ce0802a732aa4001a17ac880312707b1c0078290df401fe0be8f8002e0965dc00500803d1b0304948066024800001e0800eb708a1cc8016988218010e541e3c00240259a40048080181d001c2c8150080001f08001e724ba5500a405c104000a084ab67000138800c05d5d000c8080006d080007162f501402e08070e500021c800e08062a501491880468cdbdc0056b74210004608001c125a27480300870b770001d480200800f29003584803408093ef00b3f4827e08002930bfa4080a20805f990153d4818616385001aad506dc007c02be54000c4c7c34003808009fd095ac480280801da700db24803e0f3bf000700803fbf012bd0804e0800de500363c800601ea6800320800f9501082c800405c91c00260ca3f0002208010a503210c80060486c000149f4868001c,
  0x5248c00100801db70033e4801e08001cf014d18805008005db002f7880880563e80080055858034641247c0018388f5c008c1b2c84002e080025704c068803008003d700652880ec08003b308005b3005861004608023f300429c8074080754d002b0c800a79e7f8002c01a3c002ac0807b9b0044088010283d58004a08108cd0003bc8004092e0ef00000c801403199c0058080029500828c80c808004fd0057948016c3bda80060030be8000208002510f78148112095490008613320400ae080074f2028b8803a08003b90156e480e00800905097184802e3315a8011008006b91ee228810c7f6200040e080004708000950e9eed0018c295ec002a462420000808140330006b08048080078d010dc080180801acf154990800404aa7800bc103d3000e80801c4b076140809628ea8c01dc0802db30555d4803c080046901219480041641cc001208002650172c880aa,
  0x8b4394005a080009712b868800e075cac0010033e04002a0800bb7251c2880c6080363b009bc4800e0280300256a457f40354c4f4ac0128131c9c003408024df001374805c88c2bc000608006fb01958080480522b00030093d345000010802e08002770066ccc03208023950533308120622210001608009590020348038cacccc0040080a07500de24801208a45d9000030804808074b9015e40800e1cec3400661311b80004080037728b93080126f6834000c087901500006c806c080021d02843483260800d4f004df083a80800139039a608060080002b05df20803c2463c80058080118114a2e880180801e71005cb8800c01b3300054bdd068003604e48c0026080006548d19080481ab700002e0808af500087c8018080018502ef14807a080267b004780801c0800c6d00e9588012080065b02c6648054080004729d6fc803608039dd00a3b080861cdc240078,
  0x38903c001c0813409000864800e3a01a8001c272d6000120801b4101e15c803e03868000180800a57005330805e16ac040104080038b1d8994809a08025970d56a88140080167503b878800a082121100059482e2080016f295e00808617671c00be0802e85005d78822e081359b00011480021a7238003602a64c005a47f548000c05f6e0000a065874000804acfc000c0803d750009ec802a080083f0ab550807e02e8ac00180803079011ccc8048a72a2c006428a4fc001e6d647000680807faf0064c080160804945035994802a08007cd08ba4084c408dfe800be0d9284010208001a5009498808c5370a0003c084f0800c6696cbc00160801849298a10805a43c2cc01521040d800660800943a9a6b480d00802ce30040d4800c08006490a77248002080227f01b4d0800c08761870000388030080128f0465b880166681240018,
  0x82b9510000f8800a2435dc0012d62c0000260801357050f8c809602163800480813e31001558850208021c700798c8092090729d0000508052080035900444c803836007c0004084040f0000548012080089b27b370803e039d7c010e0886b81000038808a08064a3003ebc80460831435000078805c0801ae31281e0802a0801ab10010e4804c6cdcd4002a0809f7300246080de90dca4018e08108eb001118800c08022bd0663d080280802a55083460800608e7c8500003c808c0800eef00349480700800b9305d72c803e5dda200018080549d01aa50800a0a2cdd500000c80d20ade980036210b6401b608003290050a081f209d82f700000c817408001a310a43c8050932f74002a08ba091000020807e0291c400dc9d4ab4027c08013810024e4802c08137c900198480600800dbd58496c800a08532d50000a8801e05aabc000803d51c001e080025f008ec08048089464f0000708018080045d3da000802a,
  0x28224000c080040f01b7a4801a601a08009a08089db002b1480320800fad0030a080be080227301b27c801a7951d0001e08ebad10000148084861aac03a802323c01ec084480d0003ac804e080768b01004880480801c4b03e468800c395980001609641bb00000c805a08000ef08001a501f7a1002408003590064c88066080010101dbec803c080136900453c802604e90800781fffb800641b8af0012e35fa1c00100800b6f98f19c801e0807eb90005b880023e4be4009002147c000405dfcc00420801025076d5880d883bc38004e081d9c3000aec803e0801079024d6081444c2c9800280803637001b78805408007c30d9e60800c080010f190ed8806c3026d0004808044bd003a20802c0813aad00065880d008001f30196088066573d8c001a12aef80004035ee0001e0813969001e9c80cc4008cc00d8081095d000b6481760802905001b7080969cd9c40006,
  0x2bdfbc000c082ca8900008c801c082fd2f00024c801803bd840026020b700084022d780052022b0c01220809d15000b80862808007d32845b0816a08015c503575c8016085b7b90001b08044c4e928002840bdc800205e3748002408151130002308070289ef0000c42ffd800e402c25000020815b1d0000ac80420801da50dd6a8804602538c001203b778002c08044ad0083808016089698b000054808c08010e71dd6dc8012080038b2d0178802808005a7002da8802a080961f004a1c80260800c2f00477880102be3a800060ef88c005408e7c8f00006c8024112f2c00561ee060019e08020e30c373482f808206030002f482600c2575900000480f6080233306b3a880a00552d800c008000b527940880020802303001c9c804e08233210005c88036080578901470480720803899016168801015589800c67344b4001e0800a7500d830801e0202440078,
  0x8003a9ccef5c80220d4e20004e08010a500285c806c08004199bba7c8096080100f02bd408030080028108002ab0125a1009c080003d080006711ff8900620804b0d0009f4801008001370ab33c805608017631151088054429e90002a1237fc00a249476805a09fc27801600859dd30002b8804a2948440052080001f080002b4c22a100123868a4003616b0f00008993b80001e0801acf02984c804808000c716df2c804cb1b6ac00383c452c002e4da3f0003c1601e800140808243004f10805e08044c9000f8480aa0800de743cca080ee0abafab00000c80420804e1d000fc0807a10000e901a2ac836a0801d35016c6883561f5bd4003c0800449407e8480042672ac001e024f3000c608004bd1383b48054084b1e700039c8068080930b003e2c800a374688002408000b503fe10801405c608004008042530003788018025a280042080e2af0035f4804a091b41b000040802a08c188500002c8018,
  0x80e2d900502880f042f9780078133008000c0840f00038080013dadfa80800c080635f000488802a0800e711227d480420800907003a90828e02b25c00e808006fb0023f48014037984009c258104005a01d6f002980851bc3000060801208010af013e24801a080566b000698802a05f12c002a08702000dc08016db0394c880f00803c4f00a8788060080227f014238804202a324000e1f616800160822d1b00092480020800d03003e38805808011a5002e6880080856f21000148804208034a502792c8090080163904e48480840809b5100035c80400800869335154802408010bb01172480e008023e306f1fc800602c768002a02c50c008430a36c01c207d8b8040c080e6c5003840800c08ee54100001880060e28e4002012436400a208001f7263098801e04d464006a080004f0644e88054080015bc590a0803c08008292fd4f8800c08002690cf1b080300478500026,
  0xb35b5c00d20800443077098800a1ef9e400aa08010bb003bf0819808069a300034082f408005950033e8802801ea380020dbfd580076080164f2a405c8024096e65f00000c801e42bb6800062c69c4002a08b8eb90000188006ce1234000c08004fd0085d4804a083a4630002c0809a06a61400cc08000c10800151013aad001408169df0025048016080043f3043e0804472bf6800280294a800080526e800224878b4002c0807bd300115c8004096ad49000024805c053fbc004003cb34031a080028708003cb0071f9000a0a827c0020081870700158c807664cc98001269972c00540800f530011f4801e0328e000e408004e100493880b008001b708008dd00b1b900d60485f401700801c09193a5c8064080009761b2648020022294001c0801813005424804a3e2c78000608aafc005a0c7fd80040080353b000978804208b11c700003c801208077f30113d0800c,
  0x81b17900011081540809bb700019880260b76c4003408026cb003dd4800c026b2c0014081497d0003ec8028080015112156c8032161b4001d408006cd01f4f88118080673f0005888192082bba70000fc803803974c00fa0800b99014be08012080077900f204805c0920823000014801c30abb4005004b66400a0080556300adf4803cc29d3c01fa08000e3749e008178080018d00ad708066080425b00045c807a04739000124f4cec00060315a000601060a0001858567000fa333f8400e0048494002a08079250004b880281b2f5800da08006f112bb248012080017504a6008018080abc5000250804606654c00420801dc500b040822aa41524003002ad34009402fe2c004408062ff002d1c80226ea22800020a1e6c005808818d1000024800210dc20003c0801b4f002df88024080496d0201208016080230903da4c803206cfd0020a,
  0x62f2b8016808000ef148838821408000532e7430808c157a98000cc09f8000660d7fbc0006237a580174060c40009602d88c0028081c3c90000cc80ba073cb000748e7a68006c080144d00d5b0800a1f9b9c000c0802ba502fafc80180800c8930df7480060800239013e18805a61421400780800709021ccc8162080229d0c20408140080005907e8c081ec08045050250a880a8410278006a02cf34007e083264700007880fe0eadc4003601f820002a17ab9c000a0803cbf00cfa8804e08006850d821c801e080207d018a208036083b3f9000054800608f088002a0803c4300369c8054080025f1d418c801a03df1800160e49b4001e396d5000c6085471f00003c80442944dc0052080b11f001f68803c080d01f00546080182d5790006001a4f00072243084001206cd38004e91008c00680823cf90000d481b6,
  0x8039a1031100801e0cc1b400640806fcb008ebc800e02bb20006c08033470012c88034081b395000ae081500dd40003ea081bb69000ad4804208000fba1d258802c08068c500f6d0805809e8e00012080067f0098dc807a08003970280288018082ccd700014880244a6a50008a0806157003c74802236334802400803f3d000f48801e08000b3014484800e0800101080035b068f21003c0801c450238a88076081caff00021c800e350c200096028e0400181773f4002a19ae10001602a90c003820a154016e05f00801a8020808006e08001070465948138031b8c0142081550300097880140801c99022d5080be69b2a400c60800241065b088050031e98018a0800251010dac813e0800a7f26c47880140df2b0000cc5d0f8001008002332308988026091b5c00280801acf001e8480a408021a100113c806408021b50029dc8048080c317000d7480e47d03c40056,
  0x8a4b9f00009c8026080c4bb00032080540ac8380006080952700067c802804877400320825a2f0001b88070115c98001204ac04002c08008235eefbc80e21019b803000768d8006008000a3080022d0bb27901dc080700f0004608090726980001e0ae6bc00580f4b2400147fe2bc003c3dbb1400305f18740082080035b00645080c0080f01f0001b0802a080010d08001910101ad000e0941200004081ec7f000138801a01c2bc003c08022db072dfc804208087c5002e28806c08023ef0097f0803028d6b0013e36817400280800b51004d048074063be4001cbe5a2c04440819ab70000fc818c0d3c5c00260c7bb8000c08154b700334080280467d0005001e050000a3c963c00a81dbe0c007a0559d80012080042d6ac0f480960803419001948800c08003fb0076708012087f5c700013480ac03cec4006c34f524021e,
  0x1d0d4009007593400160306600048080164f0034b0801a080d9f10001dc8070199d940018040e54008008125f500149c80280800f17619ee480421cf75801d60429340108080015121aa2480a69cdef000780c2d0005040800c5b00145880fc543f0000140800137a3b428803671f2f400160800a1f1809c0803210877c000431e75c002c0788bc002e08026270e1a2080380814f8100073080820800a7f277eb4804ab00c080010080099b1fde9880d40800a490049f0809608021d7001154822808022670327d480101de14c000e0dd5d800280800bb700325880380e17a800de10662400dc08008dd027f54844c3b2c64007e08aaf000ea0fe6d40012038518000a08012af001f2c801e080003d05af78804e057dbc002409d553100000c8024080303701b9cc8032d4f468002208445e500053480722fbf500072,
  0x8036ad00a93c80ae05d658002408010850703d0809c0800df30adea880821496dc00a4080033d103a84827001d294000c080115905b70c80e808015410384fc802a042930011c02d96800520800fb500290481701036c400060800c25002138824408802450000608008024a10006c08005bf048b98800a01b864002a048e100078054360000207783c00048f92bc006e0d15b8009a8af114003e01daf8004e08001b1af2e44800a08003cb04d778801e08003f109627c803c0801d7500110480a20801ab10397208038082730001c01ced804be080024b00772c801c4e582c005c02f3e4001c07cfec00e404ab74006e080033d0403908052b3766c007a080010d01c1688070080ed1f0009188038070aa8000a0800025085df4803076cd1c00240801241001fec800e0d50d000167c4bec002a7446300002,
  0x8184eb000188801828d348006ad1ebe40182080532300c77080a0356430001856dc600002081a4b3000cbc800419d43c004a03ee000034080031303595880445259b0002805c4c00060080141b02f400801203ca74004e08001d3008ac0801e8823cc002c080260f09e39c80045e1124002a0805999000870805a08002a5016314800e039980008a450184002a0815557001aa88042027fec00a8023e6402c801e2940504c9d23c000661eea0000e0800a8b3418b480424000002cdd1cec0b23bd9e4000e0800c6171d98080100d0320001a811484003a0800b99652068801216c77c007a08006fb0b3de080dc04c1e800060cc3b4002c0806dcd01605480428c380000540800329046268809626c374009648f500000a0678fc00020809da90044f880360802a25001b1480100c42540014,
  0x683e50003c3605e800a2027bc4002608008dd006d288084450ee0001c080c8db00031880080800511004948803604d50400360801e170a0e8080ba080018d733d9c8006080015b10f90081120806c6500897c808002a4dc002e070c800092081e60d00023c82ca039728037e080e0d700050c801c0ba5f400080431540034080022d493824800c021834001e01a9e80084347f400008080281301a710808e0804783000624801203bd90002090919000100800a5702ab70805a0319d4005a0802b2701df88818e0801ebb004e2c8016080c1010001e08014140de800040828cf7000390803008057d30008108006641c4c002c080009d080059902159d002e636f30003cb964a8001aa191ac0064080599f004dc480aa06705800900801c8b06aaa880341278c0004e0800df35c43fc804801feb400bc0800dc7293e3c83883e354401fa,
  0x80184900ccd080160800191012534800211cde000b2080038b00729c81921f5ca802dc02da200012080154306d92c80804e8aa400189c48dc00100809f910001a4800e08004b100d27080061fdc2c006c08463b500048481e40800355015abc801208003b38a87c080480800823003510802061e050000408002950074888002230e24005a6d993000780800043590ec080a00800a6353ef8080265bdb8400649333e401e6080006d027a20803c08000e3921228800e08009d900655c8036080033d08003ad00fce1001c60e2f8000e0800581005ca480060819b2f000640805a080051b003fd483647e43bc03303fcc0c001242c5400008080022312abb08054053938000a695964002c08000a7028cfc802a0a57580028080260b02d078805a0c11c4002c95896c00280b45f40008080fe2f00128c80060800b03150a008054082522f000298807808002410800371006a2900dc,
  0x875b9b00013080a808001c902ac80808a08000a393cb8c812c08677bd000064814a080021d03598080520802e0300c0b4802a03217800120322a4012208bfa0010008005570a4be081220b6d4400109fb7fc004401aac4003c080281f05f08480603950540066080036d0f75d0802206b6dc00545f1174002a0800dfd46f050800e65ab24000408005e7007914800c19995c001408250eb0001048016aa076000780802a4f0017d0805a01d55c0084c724ec00d808002e359ee6c81920800bb9152be0824608079b7001fd480c2080529d000610800c0917f8027008012df0018e8807c08acc5d0000608036086f703000054801a0cba4000480a249000460921e400540805b490009848036080065b1bec1080aa0a87fc007c02b134003e02571800300edd48005808002812fa468801e8cd0fc002008006410036a4806a050448026c,
  0x800883067bb08012095121700002c8040080095547ba04800c0800f4f005ebc809695f058002ca5e030001808b0fa7000020803a08000fb011904800e6f80f0002e080c45500119480480de75c0062486f2000280810327001b3080264e37f40004027aa400120800161b7df68803c0801b37103560805a08d5ded00003c80540734dc001e09e1a8001e0800151080082700cf8500120817177002868801208001f75cb3a480260ac8a630000088022175d94003c0803bd10425ac815c39e7fc02a018da64003e0824f2900117883be0800209079ca4802408017b300744c802c0df0c4006408001df00f71480441d734c0046080038f005eb0802c9793d8001234a9b4003ab207a0003ed05ed400c402a1440002229c78003a085c2c000e162cf8006008008511745388046024f9c003e227e000004100ea8000808042730097a8800c,
  0x3fce08015a0800199161d6c801a1bfeb000101275f0006c375cd800600801945000a98821808074b9005ac880fc08000ad0800557019f31001c08015970fcdc8803c94fb6000c208009c75bcd3c81de07abe00032043c64001008024f5053f04801a6822b800300954c8001c08002dd6ce85080086a8040001e0b4614006413c3a400ba080fe9f0023b8811629bbbc0294080509f002114800a080440b0038a0802608007130a5c1c8052388a70004e2111dc0018080001d08000ad07e8dd002c020374002808014990be7f4800c08068e10005dc800e080094d01e928803664c45c028e0895f210000408258019e7000be046314005a0800083aed4a0c0380e33b0002208075fb000eac801208385cf000348801427d3a0000a080135700e31c801e166a7000a20808ff9000c9c8006082babd0006c08042080187f000c2480303c753c009e0800e6b2107a08168,
  0x804d65003810804a0802f270005548006a1a5b000460f84240020160fe400e808008c30034d480620236900210d28ad0034819ec2000cc0800443068f98805208017c9002f0480240f8bec0020080020b00b45c80280801a2101d3ac80202ae924000408004d50036e4801808f8fd50000248002080035b299530800a0d971c006008487cd0000b48048081c09f0000fc80620802033001fb88064080f8350005a0819408000c708002ef0c3389003a0800e3500216c804809e1cdb00000c807208004a3463a10805aab6f3c008c082e44500031480de0801ac91a3038810ca2d1d0002c0802ddf001e6882c208003730f07d481222b4e3000240800455009848802e0803a51009204804ad7e868004c0800655888d80801e08010510b3934803e20c368001608005ab0b369480ec08030cb00193c8016034fc8000c08000831a9880800e082bc2b0003f4806606c45800661a6aa4014808e6bf700003c80f2,
  0x80009706f68080900804c2102b760853808004490cb9d0809e9b870c003608bed69000038805a08028ed002e2480280810337000ef480e60803df3009298804e0ae4ac002a0806fbf0003888010109f38003c1076d0000608012470041c4801e08000a7020ad8802459b6e00012080184d001adc803c01d76c00500800829004234802808000c508001a30a25c5000208013c3008750807c080581501a3588050092ac800120808ba30006ac80ac10e8dc002c080094d017f2c803c08038d50010b480ae558c1001e6080275508bb448054080189b123a4c843002604c01a458b5ac0074080293f00e5c4800429955c003808011f50187048036080021d00ed688046222d14001208079730004f8804206719400201000013d85edc808e050fb80006080749b000d2c807a2ddc78000aba9bf4000c93362400aa08004250fdad88190031ba80026021ebc00780800a6304fbdc8076,
  0x801b5911b674808a1f783800200949d6b00002880580821361000138810a080b393003c4c8058080006108000bf172cd5003c0800425985614806086f784000e080f5f9002960800c0801fff001bc88042257f240004080064941d3848042979ed800320809a6100125c805a080048b7e946080485367b0003a0487ec005008008dd004b64806608020b901267081020801b3b0028dc801608009250510c0821e029164041408000e308001850674d50006347ff00012080902500ea2c8076336e400018080024b78d050806008001b7059d30802008034af00a8b08052795fb400c6080937300066080083ac870009a233db4004e0800ad906a200803008077cf007260803c063a38001802860800240800065080009d406f51003e08007510dbcc481380800d7984f5fc801c1e1b24001e08038b7031e3080302f0c10005a080089f00576c80c61a47b00018287b8000380495d0001008002332338508038,
  0x720540032021b50001e0266d4000a043380005cbf1da8009a0744fc00200808edb0002bc800c08002e3080049d00529d00a608f25bd000030803e08001cd8cc60c803a08001bb01440080600802fe70009c080240800d03002d78800208000536eba24809cab8c2401d21b5388029c08247f10000e0804835b07000368121d400c4080044f00cfb48090080007f08000950d79ad0036023c1000d20800e870015e4817c081646500013c804e0811359000de880580478f8001a0804bbf0338cc800408027b90cd61480720800cfb01efd88044198d40008e0801acf00b94c802008005fb00286c80182c12a4008407ab3400785507bc00040806fe30002ac804e0802a9700d3988024080083f0e601080843ac75800b604d69c03ac0806e290002ac83a20803cb501d7c080080800815010bd0809008036230048508004206f88002cd4d850000c080aca90045c8801c08043a90007e08012,
  0x8005776093c080120800b8d0054fc800603ff30009e01cb040006080253d08db4880365628ac012c0be4140034043df400541844340036083ddb70000a8800c0800af10206108054031d2800ec085bfe100013080e4166378001051c738001e08000c705bd64807a08000f1035a9880580800dfd0b9358812211fd0400ca042f9003a43a04780012080d99100184c803a153930006808001510bc320804e08003e5033dc4809608004630087c8800a08001150c777c803608268cd00028880120800f5900e16c801a0800959026f8080a008017f305664080060c6b04009208026b30005f0801608045ef002304805acc9ff00050067b5001740284180148058f08000c0800fa3193e008006085f79100012c80204f780400880f21b4010a040250037608028030044ac804e03f9d8006808209cf000c388024154130005208011fb00c51c800c,
  0x800833008d18803c3f93f000140800bcb3b166880720805f570137fc80a008009fd0d560c820602099800300819d8f000a28805808048b9002808802016f648001c0801f850876308032bf46ec007c04e03c01c4ce5ea4005e10ebd000960800d011797e480ba0801cf3007bf0824e1b390400b8080002f0800239147b1d004a08064c1001390800608003d10d1764803c08011a52692b4805aa0c8e800340802ec1002c10802c03267800282cd2b8000e080076d00c1dc802e0805441001230806cb6bfc8004808e86e5000018801808013f302008880f203cf640052077730008c15d868001658ddcc006c15c774025a090336900002081f0080345702ee00804e02ae64009602be18006e0800e27002fcc801008079ff0049bc81220801edd10d5588030367958000a30183c002acc26700044b3b41801ea1782540044080044f0083548046,
  0x3659400ae08000d3080014b013981010446ee1801c20e953c02b802a52c00f058de9c005a08003971a227080341d689800780351d80030080002f25b3a8803c020dc0002408000650baeb880260808ec70016dc80760803ae1000b40800e085b06100002c80044475f4002a0800cf103e6e880185125c800241000017080004313ddf100140800b1b0652e8812a1094ac002a08161450007808080080708d004780807e0c5b4c00a8085440100005c80ee10c9f80014627b900016080107911976c80b00e611c00040801591000e048026080064d8e747080040800061093528804e395994017c08003b90ca3e481a20584d000320370b4015408006cd00998481940819643000214805e0803571013f808090039960005a02f784007e163bf0000c465348003e27a2dc0012080015b03bd08802a08093e5000284802e08024d906a548802cc06c700094,
  0x80059900462880fc42d30000880655500104080107904635882f408002efc10000812634ae34000a0211e0000c080018d947d48800c080913300021080026791ec00540800a3d0025848004024c9c002608035bd06b99080220adb44000861ce04003a08003fb0ccb288098080009708005cb024149002e0805219017364800608050ef002970804a083d3130001348034045894003c080efc30001a4800c1286ac003c08009ad004b0c811a0804b590034c880ae0800e3502ec44802c0da1dc00640808da7000ccc80d40800be90af22c806410000c123adec81e82e40fc02381243140110cb7c7c002e082642f000450803c08000b5080045d013ea9002c08007cd009b60806a08717ad0000cc801a0800bfb0145888024045470006416366800261d1404000a5e0518003208035510004b480520801a7d1564e08020080059508007c90041e1005803a890000c11e2180078160f680006,
  0x80017b18798c803e3365c0000c0a9ea8d0000088018087704100003882580873321000058817e2f5bfc01ca080e521001468804c0800313004f20801ece342400126f5340003e0794bc000a080043f0374708006c59b440014084bf610003ac806408070f9011c4c800208fe90001c0800223bb9ba880680808951009dd881aa080009d059eac80e8084151f00015c802463ed9c002a08db5800e6263cfc0036080037300e5f080220c1a4c001407971400241e5254001008018eb0b72dc8068080f8a1000eb483c008d53cb000034818a02cfe800b608000590800071074505001e4b2e900004211608000608026cb0022ec801ebc0e800066080b21f001614801a08017b30021808010402420002c080033701fe888016080d98b0004ec800e20dc400028051cf0003008003c725b69080481b888000780802fb30035d080180800617007920805006bb400264,
  0x8c0e99000058801c0862a9b0000f0809662bd1c002a08004bd0185d0801403c00800340801727002400802408220df000438802a0800985001764804801b66c000608477c7000078800e0800c6d25cd14804c02169c00120803c5b0218d0809808000c56d40c0806401dbc80068080035f029378804c08018c70bbad080aa135d6c005e08000b53bc5808018109ef001a40801aad01ac58823608012bf00b25480040803a6702c3f4802410bf0c00680817ab90002748010080b587000324800826242c0052b77158000e111e8400ae080480b00c05081360801229432d2c8282080006d08000f16672c100080811f630000d0806c0807f3300084880400817b4f0000a880380810c9f000118817e08012b908bc5c804e0800c5f033630800c080060d0049f88002080353b00655c804608005cf00a99880ec08f8063000050801208000650266cc802a0801c2d15cb3880f4080062346d79080cc08001e7059dd881940804159000f108006b12c5c0034,
  0x134e00000a08178d5001d1c800608001b70b7660808a0800f2901a8448050080258d00136c8016029400000e020b64004208083e700e7e0800a080904f00d14c803c08004a3069834820c059e94009a5aa3c8000c11a03005f408001cf0446e8804e4b404400ba0804207001ed8801408a23970000d080160801b5502f10c800e1666180012080b31d0057348028080497300651c8062080195116e3b0802a0fdbdc001069234c0014080592100109480160b95c8003e2ef76c000a080bb690003a8806208000c708000e903df0500123091d000040800af1013278806e04e424008a080018d07f2388054080c9af0003b084740801e130a8fc880f6080242900fc94804008095050018b4800e039680002a08032e902204c807824b77400163124b0002a047f4c001a080254b0006688126081611d0002b480600801915063844804608008bd1682d0803c0848a8d00007880900208380008,
  0x7fccf400400800115011b8c8056080359b0381f8805805a6a8000c080020b01086080081598300106080016f05033480840802173000f8483fe16eec003c008001a3080037100f4c1001249d1c40076080039700465080024671bc008e0792f0003c021af80012152c4c001e0800923003888809e06168400820801115001ab88008080059f020a38801e08a913900004c800c0b606c003008059e900e14c8016080013305ae88807276188c003c082e2d300015c80420800c890112388032080dbcb004f4c806408342e900012c806e080004fb910e0803002d940026e08004b101638c80a20ba2a000b4080529d000a388056082d763000a84805e0802a83002790802608004e1016e2c80a0030444007a0825c2b000070838a129ff4005e080030103ba0080920800859001ae4808eb52fc000027621fc000c0805b970029e4806415fa14004409a1aa500001c80100a8dd4001a,
  0x80028700e90c80b2080065b0fded880a48551f000701c7d30018e04c4fc012a0800e9512c5a080ae080038b00749481342cf6e4002a071a28000408142e10021008020080003508008330607c1002a0812cdf000bbc807e530a1000288cefe00228c94b9001700800b7b00157080c408005b3002958807e0800083080017f169735007a043748004c080454904bba08056d8dd3c00181296940034081fb3d00021c808c080099b6bcf9c801604c4e800b6dc9bc4002808002090820ec80800800b290077cc80c408019510046d48086cae44800be080d3b1001ee4806208021f1007648821029b1f8017e081faab00012c80320803e770047188058080004f08000651974d903fe0800cf100c97c800a08329b7000348802004c05800280802419003738804408001910a9f10803c01a6080040080232f001cf8800668efd40018080c371003d5c8036ae01b0002c35d818000ca947e00006,
  0x8000a3080013d3d7f61002a080ee7300059c808a0807393004c4880340800071b8377081a408000a3199c98806c080016708001b101701100200a8af00012c0634c015a08033790022c88002080a3a500d8f4801608005e71a8728805609a74401420800115292cc881c40800481081550803415544800680831e8004877a1280034080001d0a8300801a0845d3100016c802a0800b110474c880ae0c6283b0000048042d049180034080688700129080020801d8710195c8054080199900866c80640830f8b00009c806e022120004c089528d000018808a085c62700015c835008007c300265c815443137c00440802aeb00adcc80101a1f24000815c67c001e0b5780b0000088058af372800a208099ad003c9c81b6080003b1a5d8881860841615000384801e0802d4d015bd0801808001f319f9e080143b91080064080001f08000b52caf31001a08049df012b9c808a2ea94800180843fbb000248802408029650094d08022613c740008,
  0x850d050002588068080a5d900752880c40800ac1897e7080fc080020b011088800c080049d2060a0805608001f700c92c8052029610005c086c2830000888040259908007a02db2c00ee0a2228018608075d9001e54841408015bb00dc74802408004a9022adc8002800048000c027ad0000c0814ad900030880e418ffd00034081d4cb000468802c310310003c08024bb0008a88010080006d0453d88012bb54ec00122ad5f0003e0802c9f000c4c804e0801e0b01fec88036080813100103480405cd5ac00cc0cf5ac006c111b4c002c38678c0030082d8e90000d480340800e6b6d089c80366d6dd000020ca2c40012080045d4d7878801e601eac006a0355c801dc96aa0000c011278002ec0800a611ffc98807208005ab0de354801a08012bf15d8d080161df6f400061492080038dde17800720203cc0016140028005c,
  0x13436c004208057010109d8807801c658004c121dd000080809041000e00818a097079500000c80560813751003f4080ca0804bbf00047482e20801a8700ed788326080007f1bf6ec804c08003d1ce7f84800e08038d5002b58800a2a981c0008100002f68da9c806c0810f61003304803c3db65c003476e9b4000c065db4001a0802d890346c080400800c77056340801e08017410066fc80147dd74c00ae02ab8000640615d800480800119d1d55880727bd7640026080457f001738801277de54002808069d301a8ec80660798a80302081459d00173c845ca576dc000405b6d400020a1924d000010809008006fb531ef080060fbee4007e080004f3d9d4880121230740052080062302b20080024a1e5c000a08734b70000d8804404e7a000281f3650002c05a54800460d485c006c0900e4002a0ac50000540804a390007c88048,
  0x800a850069e080dc06f9180092082a45500067c82320802cff040020800c1d8458001a084a9b900008c8004a8860400c2082c1dd000788803c0800f17275ad0804c08036ad015528802c08053b9015620801e08002cf0075348046082b0850000d880320afe04003c44c5fc00840800e6b0d8a54804e080123700749881560800407c54e8c8066082595d0003e08070080fae7001bc08152080033d08004b100825500640801c81025f5c802a4c9e00000e0800af11789948028080023908e1dc80900289140020d0db4c009a080119b0fe7008014158888016e0a2be400100c5b5c00720c86e800d8080dac900052880800803bb701d708807c080040700bdf0836e0533cc00121c96d000841000065bfb918803a080755f00125480b408008db03b85c805008383c0046080006b113340804a08498010003a4803a08393bf000618804809fbe8000808660ef0001188064082cd13000a50806c080b263000978806e,
  0x807f390101348050019f4c002a0800035080006b73249100180800ce304090080722ef82c006a0add78003808002ef0156f88028081b97f00061881ac0806c290012108322080033d01901480480822ffd00006c807e080019901bea0800c06ec58001226097c007a08000e5055cd08004080058f0347e88132773c4c006c08015c104719c81fa080152500113880040803f3b02fd90808c0a5d2d9000008800c080279d082dc0802204485c005608003475778d080400807dcb000d5080083da740006c080003b08000670eab79001c088753f0000308024075c780056083092f0000648054080064d0162048004080134506fef4804a4fa9d80052682e8400720a00b001dc031658011e08002a100828c8122219e180016ac99ec008031568c000405c7b4003c09d236300000c80300ad150d00000c80240800aed004974801ad3127000100cdf500018088edab000120803605ecec010a,
  0x82414b000cf8803608a59c00426bd2a8003c080013d080021d02f9e10012080004904678c80480800175021c8c800a539c88002c04814000820801343073f2c80680800833001b7c81920801acf002c3881020802c810009dc85fa08025430216d08018080058f037f60800c02d518000a0802807070e6c800e09edef5000008800a08baa55000024801e080008308004d5078589003e2c2234001608008bd01c1a080480800e2f014bb080122489940042024b88000c1cb6f0001e080002f0534e480320680b0005208020c50d635c8014080445900395c8028200c3400420a6a70003c08277070003a8805608003cb009bec8022080568d030828807e0800af1005ebc801e0804aed00e91080363e55840230a0eaf4005e08010a33e5e7882d20802513002c8483820805273000300804208008a50170f480484f6f8c00481ba6bc001ebb4ca000020800acf00979c80220807133000ee8803e08088370098bc801c,
  0x800c6d03db54801423e9e4005e0804043010bf081b0080069d11337080e008c76d9000070803c0874e8049208075b500121480640801a23002afc802615dd00008e0809bbd000204807202b500011a11dd5c0012a5dd8800200808c9900be2880840378e0009c087883b00006880161ee484006603ab30000206a48400300e840c006a03a3c8001a0879b7700007c80281bc96c00260caa780030080015108001cd026d6900be08025cd001a048020080174118d09c801c080467b00747c807ad27360000a08018351313dc840808003590800757004e9d001e130f80002c09cc571000008806a080098500db8480268b7168007808011d70581488046463a1c0080080345500a6f4800a080521b006798807224df4400aa0816853002b40804c080259701a8388002080078b59620480b2081a1650003c080fc0800c9d07b888801408001610522e0801220d884003c0544fc001e,
  0x8000ef6742ec803c080035b1147d4800c081949900024c80200807dd5007804801803a1cc01540288e4012206090800340800049d8cc0080a20802b3304ed5c807a5fdab8000437944000180a9e300006080127d000e7c8060080041940212c80140802cff003f14803a088d839000138803c29c5b000029a5b0c005e08000a30543f0807adce9d401440804df90123ac85a64395b8000a0a02e40002080080f00dc10804208020b1000e0c80900800a7b00d874802a0596d80058023d780102083a9c900012c801e3400f8000c2446b000389f27a000040a20d8000c0806fbf01b78080600459c000266a9f1c005e4c0f08003cdaa3c0000808000b30171b0803a0805fb3028cd4801e080033d554e80800208ccbc002808012310021848068080a63d000374800608025d9075170803a080cb6300017480601b2c4c008a080f233001c38802a,
  0x802ae308a7b8800a2c135400081f65bc009a08001eb01e8d0803608000df25a964802a409a70008a08011fb0016a4807a1bf418000408009770191a0800e1d3ca4007c94d9f4000808036530018ec800a084027f00007880aacf830c00401049040030080341b055464809801ddec0004083a03f00057c805408006170871bc8092083f0710001f080d20842a550000ec80060800b1500db4082380800e8702ec50828a0802065001894809c084f19300037480400801cb7010044809208010734db46081300801159004080810e080045d2730fc803c12a5cc001208000590b57e8805003fef800400807525010ff8806008004e1006a68800e080820900b4bc804e032d10001608056d50002c4800e0e51680060080009d043c48805e082326300006c8002080c491007738800a0801069269ae4803208058a300041082a00e4b9000f010000a703ac70830008005570084d080540824bc90000f8805a081715300103c8010,
  0xc8526c005c08001b10428fc80f0080bd170053b4814a08000f1080017501b28100461244dc00620dd090007604f4f400a4b3983401b4100000d485cf4c1e6080524300079880ea77dd5c001a080009d08000c1053a41001008018d90295e080985f76d000a204a1740136080cf3b006e40806808199450000b080162a82440026071a38008e59b62c0044080247d007c54801e029638012459e4d0001e088416300003c806804d23c00360f321800360804be5021fec801008010a30055ec81ce08009a3d4eef080120820195001764800e083aba70000d0803c080353b002ea8801e0567a4005a1c03d800420469840402030680000608022b70033a4801208026dd0021b0800a0800527094824805c0801541001c348078162074039c251594003a080029308002f9011ec9002a8a10a400060800e1d525648800c4d31f0000802c56000a2037c54014a,
  0x2984740066ba7228005832c0e80122080076d4037d4808208002770879c081e605589c01d008003fb0082fc80b48f45b400ac9abfb400f034209c00320800115d7645080a8080050901a7808046080019910959c8020328fac003408010e701077c805a262f0800660809cd900240c800e0805cdd020150809c0801eef00491880120802443000bfc810008136b1001224800608041f300037880140912cb70000208010080009d080059f039301000ed5817c006a08003d7cf6930804a0815c23000614806408004ff008c04841a0800a6708f28081d40805dd700163880d80800617034668801a40dd74001203931000280813f49000180805c14b448001e03a3c4002207c878001808005adb71d8880500800b8d354688801e0801b3112797c80062370b0005402300800121b95a4005a2a0ad0000a080055700369c8008080bfad00054480220726d80044080986f003340800a,
  0x8005f330310480d80802ccf0005e480ea456ea800e23f318c005601ecc8000a080fa250003cc80560818517000c088028080006d06286880327d5514001c080815f00054c80240800bcf4d6b14803607e1380014080283f00e0c0809608065e30004b4805e0800de7006fa880140a297000520802141003abc8080080bbdb00403c804615f600001a0804f09001714804c080e93300441c800e0803b3900092880ba0800cb514cb4c87120803659005e80804a50908c001608000f1105540800c0801b4f106c68801e0a6bb0100000c80120801393001f6880540800481016f2080180803c01003ab0800e04499c00660804b49018aa8801c080130d0122708026080045d019c1c8054080101f001c3c802e88ef0000080dd9b000160802e7f0008ac801e080055d6c8b0880e01e8758000a07b1a4006003744c004a5b6ca0001c08129b50003d880020801d6915db3480400800d130b27ac80360800251127e48801a,
  0x8004cf00943880140800ab57e8bc080243c369800ae01c15c0012082076b0004d8801c01ee4000181a619000600a8150000202083c011212b118000608031f7093e7c801e034da0000e08257630005fc802208001b136f780802a096b7c004a4448180054081626b0026f0806402d4680194080006d14200081561d32f4047a08007e11ea96082821e1e7c0012080125f00174880041908300014094b28000a08050ed0087cc802c4628cc004c0819bbf0001448030080047f00d2e480060807e67005f58800c08008411e7080801e0800c830a143c8026126658004c0800565004860800659c9dc0090163e5400120800047a3a790805a0808207005cac8024081632500033c801a08bd5b3000020804c080900d006e288018080f12100457880da74893c021a096ff0032a08003970257c480260801cf3026410805e0ff9b400080809f610018ec8084,
  0x2fc32c000a6dfba8009e08041150416cc80040814c23001bb480080803db500086c808a080017f08001b107bf21016266eccc00820e758800ae0800949003294803e263e00003a147f3c000e08073570003b0801608259d3000444801208d8305000060804420ac38003c09b32000401000043166ce0816282cf1401d608033eb01327081ec0800e71001b58813808027b900141880d80807897000548806605452400120a9f280040080010d3be9c8803c0803d3301fad080080800e8708bc408072760834003a080059f007c08806c0800133955650800808001eb080028701d301001601cb9c003c080006d1bc114808a81df98002a0806209000ec4803e080221b00288880a03f6dc8000c0800755006d20802444f77800142787b000780812d9d000140805a40d8dc01f2080317f01205881d808001390551b8833e22793c00463239d00018080090701c8c0805a4316f40012,
  0x483c8000c084f271000170800c0d4e5800360a4abc005e03b49000200ef2d00028080007f028200801a0800e1d1c53f4801c0c036c00208a884c005408012cd0028248058c8affc00260cac100004080090501c24880b408016af015840814638aacc0076c710e8014637132c00600227cc03f408816401aa080afd50018c0804808000c708004a9033271000e080fd5500264480460800301012738806e08006fb019abc801802216c0024080480b01ed64800a0286200026080029504ddec800608146cf001b988024bbff0000180818df7001970800a0800f59039d2c800c08004e1097a048062080575f008060801e04da7401f6085029700025880800805093002978816c080003b6e11e080661d0bec0036080017525cf08831a0803d430011a480580800c895d5afc80145335f40022099cd8005a3da73c000820b9fc001608073030014b88026,
  0x80062f0347208090033ac00028082106d000ab0830008009f72931f0802a08002098c6a6c806608004bd01e810803808003e5007c60800a080021d00b964805a0802fc3009fd8800e3d0334002408036bb00204480d2080055d00ee70801e16f9cc015c081f5fd000134802e113ac00024087d9db0000788008208fb80004087a2000080d8a900018080004f041060809a080bd4100318c800c0805633006cfc80080801b5502764c800608016eb0512f8805a025b74009a08011c5030db0805008173b100077080a60802eb107526480240815d570000b4805c0808ddf000fa480fa01e7b0000c0801bf7000e2883d8ba34080390100001f912dc88018080033b5c6a1880360800e8f0018fc803e0809dc300e33080121c55140024080361101ac6c80280800089038544806808146f5000d9c80060807f31000b08804014461800e008002651ceef880460800ffb00141c80ce08000ad01c8508028080684b000660803208015c5007bc4802a,
  0x1bdac044408040b1001f54804608007c32144408012081b635000414809c080052959f1548006080d4f9000f78803608010c9029fc4807e0202b0002a5e48d4000c08004cf2049cc80440800d01001ba4800c08585ef000314802e080002b08000435ec8d9005021c398000a080b44900281480120809b4500171080380356c0006a0819ce50015cc803011325c0074080122b00aabc8058080022345d26c801a0802ba509e5408010080115f023d60800808011e7002ab0801c08027e3006018804ed37934000c9399b4003609240c7000018803c257dc0015e0800683004364824408000f105a7ec8054080183b0029c4800e080f8ab00053881501ef9b800ba04bcc4023410d8840084081124f0037dc801611b8780024a545c000d21a3db4001802787c006c0397ec00360806217000a08800e09263c000a068b68000c08002770488a0803c080107b02b8188002074d140042,
  0x4a6ad8000208001eb0a7704806a0800095080042507689100660800851005d3c80064c633800021af1940012080092b003190806a228f0c00303e274c00500803023004cfc806a01b2e8005008007b5004e58809a4a532c0042082085d000090801a080112701590480880800a1f0268a486b6080103f0117a080486653f0000c02d7b800460800493055824806e02ebb00096056cec003a0801f01091410800e08031c701013c803a081da190002a0800c0800d3d0012a88014b23420001c0800d3f00ae18809c115dd0005c088ec800220800199118944809608001750f80b8801202256c003c08080ad000bc48012038ce800200c9b68009c08060bb009730802406ef980150080011b09b848817e20649c00420a31e800140ec3c0001808094e700b6f0803c62d7b800d00805cc90007f88026091b1c0006080052f009260801808005ad27d6f0810e,
  0x22894c002408029a7056edc803008001f701027c80280830dc006802639c006a0b2848030803729800460285cc008a394008009c0807b3b000480806e8f95fc0010083721100018c8054ac340400f6080026b009270812c08000d303280880ce0800a810885f4801e08020ab0008c0802a62e7fc000a085f65100004880500cb69800420d21c4004208174070006d0803a080016f0190a480747b96bc001e080b65900038880223474b4002401b5340024080030100eb448080080026b06b35c8034080b7cb00ab248164080102b002ecc858e0800905004898801002f8980090092c52f000018800601c53c00241c3d640042080a0b5000d208030022f80002408000fb29c1a8802c080cde70049a080281aa7b0003e0800f4705ef24814a080003b242980800408028610007988026080026904dfa4804612bbe0002672e23c00120800949a98f708004,
  0x800223053a0c80e008026c90162dc804004de1400320800eb9001d48802204f6bc001a08005930c6470802a5fcbfc00ee08006497758008098080008b089ad0803c08032ed04fb2883000424d8003c0800d3f003220803c0806c670016b88090208aa8004c4e7bf000060805fcf000d2c808c027bec0058093234000cb72964001e05ebd800085e2b38002e07ab2c000e574100000a2e49f4004e0f5eb0013e0807e05011154809008006b913aff4813e580ae8013edaca84011402025c03380bf50c00283348b400320d9790005e05c28c00620a86b000180828a390004c0802e02dfb4003e1c44c800d00d5408000216a98c000c066b6c009002cc84002a0800d1300b8d88018080abf10004a881540800125492ea08030042d8000060b460c00140800301008b1c8024,
  0x80c6f10049f880181e5cb80054080023b007860803c2974980026042a540078294dac00b408013f3015e3c80e808000ad1772dc84e0c32d3c003c080357702a9cc8018080269b0006e480ae0802ccb001e90806601f19400a808040df007bcc809608030850092888024080bfcf0007e080440805f5d021658808a0800c0b49cc1c802aa7c570002409ca4800160804bb300459c801e0800481083400800e0809caf008f2c80b208018b30154808008d7d070008e0800f2503a254801a08047e1046f608024080df4b000bd8801e8fd30400300845a430000ac804e080042710b260828230cd6c012c08adfc004611917800b008001f312a108813c08250970008a0812267beec007884f71c01fc084dff5000054803e545548001c08004a30084008008080f6df000230803a080156502220c800203b498001c20d0c000060dc7dc00180805c390241ec805a9741300282,
  0x81f693000104803408003fb57750c800c080629b00054c80aa032b48001e245674003606df40001081ed60005008003a9559e8080120802507030644802e080f485000600800632a69c0030080018d00c9e480121cda9000660813fbd00255c8030089dc9d0000b480500800ef90156448012080180003463eef800840811d6500327080067118040006335f280072080af4f0013a48038080b08700a094809a0564300096053a6c00d8083af150000848030055f44003e0801115004bf8837008000c70800599015fa900260810213000b6c806608007d3047fc0805e2508e40090080397900507c802a3171f000180c426000840800959004f388062080315d00de1480d808011e706eeac801c0803aa50086648062080475d0105b88012080018d00d0248142a3f5c0004802e5f000780800949060b408002080826100d97c800670c5b00046605ff4002c080118101cdec800a,
  0x20b2b4006e0da458003c0800fef083e008018100003b0ac9f0801c0806b95000b28800602139c0018080051b07b3fc807e0856233000120806e0800a8531044481240c8d0c010408002ab03c17c81300b99f40018084dd1100006c80240801c9901373480120807c67000288818e08001cd080059f01357500fc0edcf4001e189a1803de08000e3031e8c80123b6ca8000a2f4a2c008a0810639000360803c0813729003f7880421f37dc0014c6eefc001e080009d01a980802e0800089064bcc807208002a100ef40805a020154002601a24000701151a00012080006508000fb0f759d005a08064150008288020080071f1b72e880640800301019f808072091914002a0800097678a688002082e7c90004fc802e55b7c800240804bbf00af20801a0800c5f387034803604e500007c080f2ef00031880a208066c500f83481ca0808cad002ab0816e02914c046e02a4780040664218009e,
  0xa06810019e0242ec018a5f9460002008a6c270000a080d008000e9616b00806e0801f510007dc8010080325900869480420800161024180803c0800db72e7fe8805c0805171030cb0804cad0a78001e080010108005d501e8f5007a027e98002808000170800047197e69001e0872e8d00003c80620800c070012888072080222b05e75c81d4080678500cd3c8316cd75800104040d080084080689f00bab08024080153d00b648808e080011906615c802a0803b450003d880320805fb3000f74801608000e908002d706082900181e6e8800480cf198003608001b701cd94805a0804945002658806008000ef0930a881560a8b9400b053614c00422a5e28006a0804c4b03eae4806208005030043a0805e08002dd04d55c803808011c500293c80220807c31001170808c080139100a408814262289c003014ccdc00e61539080196022cec00c2282cb8020a20d3f4003c08111e90016c480121e8eb8003a,
  0x809725003fac803c3a523c055e08067030003e0801c37a3b8004407b520003a096f1c300000c8018082dba70005c48032082dde500047880940800b6f083a90800e08058b501def480c402504400900eebfc001808013eb3d57bc800242f5180048022d480094d005c00036080195b000eac803208006650030b0805a0800e71017294804c05526c006c03f51c00360801f850b97608066024da400e0bad6e40052d2c5d0002a081cfc001a08007e10024e8802e6714cc00420800b8900eda8807808067e500025880b64e2b1c02da036a0801a4070830003e08011f50030dc800408004b14524fc80180286ec00320877437000098802a0800b2300f77c800a69bd90003808014bd1c9a8080720809949006f64804e0801ca3004400806a0800683003864829002b9fc00cc08105230005748016047478000c080215908e3b080308899b00050,
  0xb3bb0024e08bc3c019ed337080064045810001a04709c005a0811aaf0004188054080b683007780802816c4d000aac8f764008228fa580024080269f002b50809e0806ae701d6bc81020800943002030801608003d105c13c803008010f151a89c801e0800ed136bf28803c08000e53d9f5080260800a9900386c80f016d084004808c236f000014823808851cf00002480782b3f740006080095501c12880240800af34b1fe0806844bdf001b6080aabf00032c81c0080160f082bcc81261944a800120812707000aec802a5459a0006801f2b0001e0c2cd400be0801afb1309688182080055d03ed44802e035a4800b408000430b73908008b06d40002a2c13d4004e086e689000170806408012c1001b78804208016f70010748120d2c5ac00b00b0e04006a08024c506b010800e0800d3d0018f4800608002f908006df005069008a0f9b44003c531f4400e4,
  0x8032b3006c74801e027b300028080321700e52080620800c4105d3748088080612d00044480060802a25072c0080600d9bc000141cdf1800127d7d84004202d8f000220803cdd0071c4802411640c0054080274d000624803c10de7400360800c310029e880440803cbf0149b080041118880044080035508003590059c100640800e6b087a388290ce151803a24fe4ac0018080201d02b97c802810f38c000881419c00f40800e5d01257c8036080166f00183080242f6cb80042084d5510001a480988cf9540010797f4c001a2d5ba000040804f75008ec880a2020cc4009608000130ca0f880ae080082100237c804e01d910006cb2c668008643690c0112273b88005c0802fab032e10812a08555401b20802ce9000b78800a07beac000c0a88dc300000c806c080139309d8848014295d2c000608004a308004b100df41000c0801ecb00f938807c,
  0x80026bc30a50813808032ed0054c08014080a0d90003c8811e0812289000ef480b409d793100000c8002033310004008005d500ecd0802c080007f07757880288877a80006080085f05bfec805008ed68b00001c806c0816121001034810e0b1d48008217f34c0098080993b00c61c80180804f8102785480041a955c007e08000b503024080b408053fb01e798803e0802033012c6481f6acad3000c008000ad08000bf38b831005004705000900803701011db080d81f010000ba080287500085c801e080303b0007d081b6583304022010034400060801fa50349c8800c0800017080015d0c7381006208021a110b2d48046080010110479080deb81e7400080c545c00240bac40f000004800a08014e7023268801e34bf3c000808005150082fc804e01d060008e0a2054000808004bd004e3480480800bb70067dc814a08065c501d0f081de0804e3d001734832001f69400820832db50000f0819408013ff119878801e,
  0x80051100633c803c080406d00de3c80081316e4001208004075cb660802806f810005a0801613081894801808041f900044480440c1724001e03b918011a08b14a50000ac801208007d305d3b0804608057e5005fac807a0800ceb089330808a69de5c00b408e1e400a80805e450021d480ca043230003803e000000a080031300fc54801e08013493c3630800e0807a9b011fa48058092061900003c80da3dc8100082080142100e51480cc08002bd26ebe4808a081bc7100168081e01e3fc00186080290304f8e482060c0d580078080edfb000d88800a080214100d92c806e08042d30003b880360800ae5025ff480300cf1ac00180800d8708c9bc801802c89c00b8080707900069c803e09ccd0009c089738002a0c000c70000048052055380006218d3cc001c043044000e02912800c608027730e0eb48046034050000c08012290088c8807e7f95cc0186,
  0x8179050001f481360519f001b808008bf003e8080faafaab400080801253001034802e0e9b2000600802ff900c4e080c008032630047a08006488cc4000e0e29d8013c08004cf03d8c0805a080cf0700282c802a0802f45003228803636a79400262a5d80001e081209500019c804e0453580090080121f044168804e02f7f400840c9bb400221bdce001ec362fb8009834ea4802100809b8d0009888094a8a83000062fdc3c00240803a2b006fcc80200803761000454801c08011ef01476c805c08001b704997c804221a4680054080012589dee080520505d400905f5d1c0060203f4c001e157260000e1d179c006608026c90023c88022080288106be5c804a0e30e000720d507c00a002723402c4080023330eea4802c02d92c01260800e6b2ea99081e4606258003eab1d9c003c1150840064,
  0x80f7e70008f48006080160f2c2038802c57b2c00010460260002008016250564a0804001a6a00036080031d16596c800208001f300acd0806408000c502d168842602148c003e050b6003a61e7f8c002a7920c0000c080006508000a7084d9900c81fbf88003057dbb8001c08010a3002e80802c080050ba8ea388006064e94000a0800a6312673880187ba1b80020080337f0060e8800a080035501e75c802c0801675001a3c804808007791f3204801808392cf00023c801208a5f800483a2418007c080028708004e1005941000c08008dd0020588002080003d084b14801c2e190400500800d4f0034e4800408004a30071dc800649c938004e0800373857a9c801a080084108dc888060dddbc80046080676f022a4c803e123f200096080284908911c8030080f97100080c801c59b8e400020823e8000408004630041d0801402beb80036080b34003602dfb0017a,
  0x80340f051fa880329a3bbc00288b7d3c00de6e767800600800647485f58800e03aa2c0024084ea0900006480301f0a9c068a1cb0a000ac08001611730e880080800277009b9880340cdd1000180800551017be0807244b89c0024076a9400c0080128f000dd4800e038708001e089796d000044801ed19f60006c08005db02e598801c2b33b0000c88ba68008a020ae40120336294002a080006730bf108008658540003c0223b8006408200f9000180800e0442e4002408013ed1075048054193114002a4116a0000a0806dc301afc480900800841063864800e08001c1018f70802a0801e2b166e14801e0802203014240800a3190bc000e080c613002ff0804808001b18a4a80801c101f2800060813cb50000cc80d8080059500792c801208055b1008bf880b4080007f080010d2eec01003608001a5037be4805621cd18000609a3fc001c,
  0x342a9c002a622d18002808000b508004bd017149002608393d900008c803c0785b401860357c8015c08006a30654108052080401b00f834808082fc4c0028080649f00087c801e08050450095a0805676db5400104f0d940062c9c9b0000c08024dd0395f8807c08004935d6f0080301ff560000808045ad0138d0804801c60000520804b25033a8c80300813d0b00033c809e080da77000140813e1343e4000a0804a7d02c430869e0ca69c002e25d9b8002a025224003e90c188002e0804c0101afdc809008cfc4001459b07c0010080327b01cdac800e08012b50230a8801c08000250847b0800e263d2c001259ad1000342fbc08003c094f3d100003080800828729000110804e08002f9009cf48004271c5c001e0d0ad000060808c53005514800e3db17800280817e57000a68800602b3a4006c1ee87400060644280030,
  0x2f9f7c00129f33a8000c4742d00036086daef000054806203242000a60a2591700000c801a08accd900002080d808b8d000047b92280158037f58000c354760004608a69c000e086e18003a080010101ec84800208067c10007c0803c0847f990000b8800408a0b470000c0805608013c3003b1480040802f1108888481680612b4000208003d75d5db880180816769001508802e080009508002dd05d9e5023408184fd00108c807e0802f0909fa38826a080004f16fcbc8006214ba8000e0b7c040040080570b025d04801ac83a08000608009a30883fc80c60800af30020008070081a681000f60801a046a14001201e56800de5b113400120809b2f001e088016827d3c001e621d80005c0a29567000008855c17a7b0001a0802da101ebcc801e08009f7018a6080040826a95000ee8803201c36c002409c554000c0e62b4003a0800a6f718c208032,
  0x808cc5000cb480620b306000161441bc005c02075c00580802221000e04800608002f908006b9008f41001808048e50455d080385865a0005a42411400cc0800fd3275f0c802408033ad00829c804608001f7c3090080b41320a800aa0770d400ca080015d0ac71082160afd04000e08006d90c5768817e0807b71002b5c837e038970008672f00400042a54fc001a0802a250041188024080153d07bda080462e75440008080387100223c80283ee6d4001403382c00060845c3d000440808e923ed40008082b17d000b9c80660803cf103162880341c6e600026080141b027b3c80d62e4f580044080015d08001612111e1001c080263b020d7880981910a80024021b90013c1bb8f8003201cea4000408012b901c3bc803608002090cc96080020806ee9007c848054080080f02656c80360802a8300d5b88030080157d003b3882f20509ac02de44cc18017e,
  0x8003a9028578805c2b3dc00024b61b780034080064d025cb0801e14f244003e01aed800660802b310220cc8046080014b02808081f40801951001088814a080a4c5006e9c813208000c508006df01ac21035e14961c000208027530032e080cc080dac30002188004089dc0004e0802d4300407480481404e400ba08004c70343e0802c080ff1d003538803a095664005023585c003014464c0028080276d0190a48014082bb910000bc80340eed7c0008085bd2100007c8004042b6400380cdd2c003c05bb5c00180414a40028080007f026a3c81dc0831c5100009481ba641b0801680c73080026080b8af0006c48060048a34006c080ab19009e6c80242ecf3c0036019e2000520800223041fc481d608048070022f081e6080033d0048bc808202ae40001808018df0e34f08060035d90001408053f50005c88016080619300077480b6134b700076,
  0x800fa100aab4800c092f4eb000044810c01d754001802b40406669fcab000120898a230000b4800c0c4df4005c14e1bc000408023dd069444802c080aefd000e84805808122ad000f3c80b6080044f0042a0802408492b5000038800c08023e304484080400507c0001408035c30013b8800408725c5000090803608006a300a464807a0378100054164a3800180809ac30010588016080763f000ccc802c08012b3000e14802e080035f08004a300898900780800fad02476880680855fd90000588046080724022a0800119080037702739900424bb1d40024080060700336483c40800f29000f8480180800737288564802a08000ef080020b03eb810036080019108001af0361d50222484c500018080011b080035b0356a1008608fff4300001c80580802c810015cc800e2c7cf80054080009d53c920800c03a598003a080033d73971c803e08006a300903880946c80d0002408039b307297880060801a2d005fdc802a0802a6b0007c880620800277007bd48046,
  0xe96dc004a08007c304504080f008000b308b360800a08002a501338c800c08044fb01050c8008058274000a08001b7d8f7b0802a2a900c00ae2744a000061edc2c004e1e88080006071064003208001e7080031d00990900345cd1e000aa0800d5506c214802a0825f75000e6880520710c4004e0827a6d000288802608000e508005d502eb1d0022021a08000620b674009608000e30c201081160800cf7019d3c8330adf79401e4cb090400240eed94006c0b2464006e09dca0002a12db64003a0801ec7150498808a91bcfc01a6033c6800b2138abc000e0801615009428800a29b884001408e0dc0006146450002203e8a4001208000a3040848802608018f500152c800a4d0f5800442c1b20008808002a501ba508012080cdf100090c80261e442000a808000b306ba70801804246000760803847002814817c,
  0x8000df01dc7080020800a850050b48012080a135006fe880168f78ac0048098f0b900000c80da08008f502a7d8801e080103d005654806408000ad12ae6c800ed65b68005e080b39b00413480020811aa10001b88004080028300add0801a0ad87c005e080c23f00018083bc0342880028080375d078ac8805a080ed6b0007bc8050c72be400221180200006081627d000dd480a805f82c004818000075c603480b6ae4e980102327ae4001c2a5c04002002e784001e0800ac127f8308052034374002408000470800175034c2d00e0080020904998480880f9f84011c921434003a0804ccd00043880263c998c00400ab1a4004e08007ed0297c0801e029ff4002608017e9019cd880240812f8f0001d0801c080302300df68805a081dcf3000bdc81a067f6cc011a3ff110049608001e7017fdc806e08025bd002458801e1fa10400121ffbb8003a5770ec0030,
  0xc712a002aa080becf00696c81344229d4000a0800529005df08026216754001c08013ff37e4a4800211e1f800520803a6300759c806c080625f0021fc8066080021d105fc080ce05dc7c02041ba6c400d2080051b0031b88004,
]

theorem S0 : RSFrame.seg 52999583000000 52999583997812 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410005045100400441410454400554510001051140055454410510100104450414154010410011410110451451544415555511455555414555555555555555515511555454555554555555551555551555555554555555555555455455555551515515555554555555455455551551555515455555555455555555555555515555555551551555555555555455510555555555555555515554555515555555551555555555555555455455555555555151555555554555554555555555554555555554555555554555555455455555555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999582991808 0x0 D0 8001 = true := by decide +kernel

theorem F : RSFrame.finOK 52999583000000 52999584000000 52999583997812 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410005045100400441410454400554510001051140055454410510100104450414154010410011410110451451544415555511455555414555555555555555515511555454555554555555551555551555555554555555555555455455555551515515555554555555455455551551555515455555555455555555555555515555555551551555555555555455510555555555555555515554555515555555551555555555555555455455555555555151555555554555554555555555554555555554555555554555555455455555555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999583 * 1000000 ≤ n → n < 52999584 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999583000000 52999582991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999583 <= b) (hhi : b < 52999584) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999583 52999584 RSData.cov b hb hlo hhi
