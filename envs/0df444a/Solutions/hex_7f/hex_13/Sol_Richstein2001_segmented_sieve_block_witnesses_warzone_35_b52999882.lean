-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999882
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:40.601323+00:00
-- url     : https://prove2.me/submissions/7fca215d-961c-4b06-b435-a73ce54b9d44

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999882. Every even n in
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
  0x8013ed003e88808c0800f290588508160076c500014112948007602b7940024425cf4000e097138003408134810002d0800c0823f8d0001c880021f811c00300800c5b0079ac805208876890000908026080006508033c8006080025f5f2ce8809008003fb028448801608017b900264c80b008032b702c3e4800a2869c8062c08054eb0316a080660edd94000a08011a72124c080120801bf701cf5c805c360404004209993bd000020802e0801795002b448024cd7364002c0882d3500005c802e080564b01ba0880320801567004024802808021c7004074801808598c00862a53f800220800d5505b584802a5c62800012082317f0011ac802a08f4d8004a08014b10010c4811808001bb026cc4801a0806a3d000950801808009f70929e0808206a79400022cd2d8002a0800f6700359c802e0933f9300001880480800be90061f8804a089e0c30000748028285a5c00ba080004f08000b3cb28c11424,
  0x80019107047080540801bef04093880ce04cbf40178293fc4019809a6740036294360002a08002650624cc8006080017500b400808008001b70629008052080118310c9bc80369906f0009e0842c8f0001b48024080038b06748c803cb48abc009a07c440005c080f503000238802208000ef01911c805008000e510b39482040803c71046ae4802408053ff003f5c8016080025f03c948806201c78c0064080489b033c0c8050080018d08001b1015d25001ed7b5400082a7db7c014c083eb2d00047c807609dc38009e080cea700065c828eb6c36000c00389e0002408015cd000a7880040800a93035e5080a808000e900f6c0800c080a6910043c8800e17d434000c27dea4002208017a5003c90806c080031300bfe880240801093009ff0807a0826c8f00076c828c08003ad00b67c80c00800551bd53f48008080f60d000d3c81d80584640006080003d041208806e5c1ee400360bb7500004,
  0x800b8939e16c802a08014b71e13808110064160010c08e5d804100bbb68004808032a7002a68800608003a100689c80520269280048080328d007098801a080a1b70003348064080ece9002d3c8012024ac8001e0801e710122948006080599900039080500800dcd172a30804e1f9714017e31e28800501050280004652290001408009ad031c48800a769b5400660801ee30057a8801e0834a0b0005dc819a0802eeb02924880a20801e0b1624dc802e080008b08000bf0e6629000685ac1c007e0278d0008c53c39800e40800d4f11101083d80800269026720801e0800a7f00241c802e0cb9e80084048e4000141aa338000a080002f5672648048080bd1700162c80a80756fc006208013c3000c20801008001eb02ed4080ea080013313ad0c80aa0a001800360815af300028480de08011a10822b0803c0854107000128801e081cdc000a0800a851694e880120805a7f002cac802a,
  0x8000350f5f4084be0afbec00c40518f400de08002690a2a808104080013308001850c36690018652fa8006a08001d309c6e4801e0811147003f48800e1dfc9c00360800493191050802e156d4400060805b670006188008080037102d058802a17f1ec0048022ea400e89a788c003008001c10b22e4802608010fd1d6bb8808a0800755114d0c80f016fa0c0010083a62b0000fc8042080026b08fac0803c0800067080010104bac900480802b6f00c01880023a27b4052208feea50000108196081b4a5000cfc807409ae9e500001480220ac7e80036080112d00668480323195b80078080195b010df880466b679c0006082f81f0000c0800603429c000808005a73a2f3480060d04780022152acc001a59d220001c2092f8009e08136f9000e24806408005b3240b1c80c80821cfd00010480cc08f572500004c80100800e270114cc80540800f4d001b2480860802f450028e880a0125568002a,
  0x2c389c0042069518006c080085901963080102173b0000601dbbc005008004a38fc0548004083044f0001bc818808073bd000e9c803c0b7c8c000a0800f070b7fc0802008001eb125c80802e8e53e4001a04b2f0003c080e39f0008388060082b2a70001b88028885e28000c030a500014080ba53000da88016080010d0100ec80380800469040a248004080129705c33480ce5608d801420236ac005a0358500038085dc00066208654003cb81c6c00de0bb540033c08002dd08007370088b90004080037115cb4080560800da305d03480ac0807c8b000204803e48ebc0003a168714002a080049d2e9a8880b0080e29d005e88804808000bf0593c8800a080037303897c8024223f8c007808000b308000e903c93d000c0ec7fc00080877a2f0001648022080007108005f30369f10012080db250001a4807a08001a501b848802408082c700bc50806a01b5dc00540801d1b18b724805a,
  0x8839e9000048801226c88c00060823d4f0006488072ace90c005a1bcb40003826e0f000060800167029cbc803a9557d000ce01ed3c00c0080023b108a2480340808c81004d64803c3a25c4003006758400680945edf00002c823e229f0800980800a85008ea88070159af8006e080157f01c2f480c6049ed000040802ec100109880e603b2b400ae080039700b08080180800407007930802a08004490521ec809a080061700b9b8801808002b308003f500a51900fc080071f09c4e080786183f0002408018d706f9788044a87a20002e08100c10014ac800623a618008c3f61a000a20808fb700028480a0342e64004e0801697111fc0800c1031e80008334ac8000408009891613d0800808184df0001008084080da7b0002c880180a50177000008802e124b24009008372bf00005482f4082751d00044483a212b9a000087618900012080340f00cfbc8030,
  0x80269b0ced9c801208005db1bc4088002b4bbe40030218c24000a01db8000421d3ebc00247fffbc006c10a094000e5780c000840a38765000008800608023f901b6348102080026b04ea2880168eaea4000e0807f6d000220802401f1080012082c78f0000a48018b72b1c00060831c430000e88042026d94001008056d500551480122320b0008608039910013cc805a080303b008090802a07099c002e080002b080004f061f8100d40802831038378801c0295e00002080636d004964818608000c51156d08300088085d000050808e0803835064d1c801e08051170261a8802605c60c001c9a2bc4002a0800301009f60803c080005308001d307ba9900c869584800300a98e800340803497001590803c0806ffd0039a8802c080028109cac0804e2dcc1c000a420ff00078080a29b00786080480803d85003f90803c080042d0125b882a88409c800900800a61005c188010,
  0x8031ed002c488060b9f2d8003408006d9005af080503930500030080034700cd10802208009431f614c806008032cb014214802cc7ca8400a019209c00260410c80354080006b080023b063e01015608016af001a8c813654c3a8029026db08001605228400028715e8000608008538310bc803a01fde8003c081b817000420800e0b1604006a4ee2500066081aff50006cc800c03f0540006023ac000140eb418004c0800095080013706c0010024080279b001248804a1d68c400a608009d9009a388002080393d0553dc804e080c919002b488082080042d74aedc8152080065300277080460800095080014b104ed5000c08039a7026dcc80a41c15dc01c007f524009e0804f1902aff8802808bbbfb0000788014023c30004023dff0009c0814f470016f8805408027a7014c1082580800b23016c20812cb5c9c800143857e0001208cfff500001c806608ab50006a,
  0x8057b50024308042080de59000144800e2320f000300804eb500a690806408000610aba68800c1f71300080080096b265750804608007cd039ef48080c41504039008080ad0003ac8064080139d006fcc80843f39e4002a0433e0000617a69c00183fb76c00148996b40076082513f000090803008020ed111cf08002080119b00f75480060806011000da080042252e800480749e8005008044bf001d18805e05840400200a418c00700805aa30288b480384becec00180efb9400342087c4001806eafc01621b4230013e080035901799482ee08002f5094098802608017b30108348016080011508002bd01d88104560cabfc005cb8fdcc008e0800551070e008056080094f013f24800c0819769001b74800c08015b500c914800408000b505ea1c800c08023d505a8ac800e022c48001e0238cc002408005f31691448040028f5c01021d43600014,
  0x800c9d009cb8805e0800241012edc804a874978020403481000d20d43d4009a08002bd008cb8805608007790048ec803a58d028004e30d0a40036080247f003d50801e084cc9100005480925415500004080004308000590547f9001e0268bc007e080134903e2b0806e080079f09ebc481f80801b4f00d5a482220817df10000a0803408000df96bb38803c034c8000480801c33003150805408014b13419288006080019900e18480180837c9f000054800e08025bd050e90802a30167c0010080047f07f134801e08033b904ac40802ac062c4005a08000e5358848802a08047cb0004148030080183b003654802401a31c00ba0801fe1000dc8802634d284000a08019ab00d9c8809601d10c009e080019127dd00805a08002775bcfac803c043544009408000e915107480200800905009cf480521f3ed80014080136d03f560804608004cf024354804208480d9000150806e1000053075f4c82ac080e0710014bc8046,
  0x835940006061c40001608006230289748108c684cc031a92fc90000608269ed0000d4801c08000bf089c648006080010110e300800e080024b6e516c801008016f9000d2c8036080556f0002b88038280ce8006416296000680a4a5000b4749788000606a30c00280800071027264800608160f700018080ae085a51b0002c4801e2a26b8003c0801f510f8d30800e0515bc001c080f8e70008ac832c5cbb34007608002830c6c78812e0800b150397648028254d0c002608ab60001e080071303442c802a0823c590005b0800602fe1c000c0ab61c007c1837d40096591a080062084ca21000034829a080023b00b0f0802ea237ec003001c7f400241cc164004207a7780036081117900077480b40589ec001a08004c7080d8080100802f510131a080540803ec50578588018aa06e800aa08002cf13184c80100800049080029304c6150056,
  0x8016d901951480220d9bf000260810d0f0037fc802e08011ab1843f880c808e4f71000038800408001f718fdb080480800b03005d00801a08009d9081a248040080040f006ce4801e0800c9503bcd08012080002f080085d0514ed00260415a0001c08001bb0bd0a880c0080493d011c88800202264c001c0802659000924806e080e1c1005410801608009a334c89c80020800517c3b2a0801208062d70079dc803a08002e708004550075a90080081d2030002d880b80805b01001128812806c128018613edc4039a0805b4b00106880ae08009593adc6480603f698400e6785960001e214f94003608011050033f880100800115080044f0242e90002080594d01261c80281d484c002424c15c0024021e64004408060bb020e4c80f007e94c006c0801a3f018524805a0800ef9011a80803c07ef680012250cf400040800133080021d030415000c09fc41500000c8012080083f00d560813412bfd8000a1a304c01d60b8fd80156,
  0x803611039848805a08001010d4f0c8022080006d1d586080120800eef4614b4800822f64c0018573224001c19878c00e60aa528000c0216e0001208000ad03cdfc801e080061f8839c0808e08f0f400a81589ac01b20800a97070f708018437a40004208006497b633480540801ec5067f1c8016080007f1428788014025e40006408004cd7942f8800c1af0a000da0800a6f003cdc843208008e100941881c00801b6507cf98801408003cb086e6080120800a9f0016948030ccd85c00102bb8c4009619ed50003c0204480038066148001653e4ac0024080051b021b948020088dec00160cb80800240800cf70045c08038080074b002e10809a086208f0000848002080068528db8880306a667800225db5d4002a0802051020ca0802c036b3801240801b2f086100802039674000105534a0001a0805aef00f9f480fa08002779375788632,
  0x25a34005c0fccec00220800b65447240804a08000670800095028145003ca64a94005208000590800161306e71000c0963d8007e08084410016a4809c080683b00c0b482e4080a5f7007e1c82b8083166700010480ac0f4ecc001a08003df63a280801e080028101a29480040395ac001e075900001a0797cc00840cbc8c00901e33d40058080024106c9cc8150080319f0006b4805004db7c000601c05800040801ab9002fa0803808003370304708004053238000c04c590000e08007f70800a49001cb500040803dc902a62480369c3a800012088685b00003c802a2382180024080041906ccc0805408001eb2feb78808408008f900b1f0802c6ca838000a0814e7500068480900812371002ebc803e080075100cab8805a0655c406ca0800bdd172ec080601f14000054d68c48004e085408f0000b48012089383f0000d880ec1c594000120c8944003408011a50fd4ac800e,
  0x8007e100690c80420201f000561715ec00a8080040900ce248010c3b58c000681aa88001e08000c1080025f0aa515011a0800581039bb8806c0252600014087959b000028805229988c00780f1f5c00020993d17000020802859e7d0001411c69800120804a7d002b4c8024080127d00adcc80527e03d8004a0800e2f0280c480104ad864002a1087b0004208005db192ffc819a742028001607ec0c004a08199bb000098801c0283e0010e507c6c00e408011a7001e3c80180a5d17100000c805a080023b00b41881d6080069d91ec74812c0800a211327dc80ba08216b3000be081a80c57900050c2923000240801127027ad8805e071724000608001c908003b300d0210090080059f004a40801208017f300242480120844e8d000168803e089521b00003480ac0f8244001a0226f00046022fec002c08023bf0459bc800608004eb010180811a0800c77054d048088,
  0x80026900b504800a0800f95055398803208018df00fdfc804008799490000248056191108005a0800d69006e3c80760801159000eb8801a080b1dd00061480540800175448f9480c4cd19f40074c7e05c008a14951800160800871308f7c802601e0e0001e02302c00162fe8d8000208001df199cb4804208070ff004250804007b150008a080011511646c80802c51ec004c148f2c007e080083f004d58800815cc5800a2531e0c00700801459033024804e08001df009ee8806e0800a31002b0c83b4080b0690017bc800cad42ec003a029e0800660800425048ef480080800d8d2791e4801008635ef00024c8014181f1c000a08887410000308032082e23700023c82400cc1b40258091f3d5000014804e08009850c9c8080280540f0003608001bb34cc74803069dc14001202cac000140802719003ce880100bc56800420228e400181066bc0018,
  0x802a1d013d40801e0800bcf10f9ec807e17f7d8017401cb60008a08096ef00411c8234080061f00627c824c080008308001b10376a5000208507010000f88006080a6d5002d7c803c0812cd9003c448022700a4000200801349043a00800408007c9058e1880020802135001dec807237af30001e9b2714000a08285c10000c08074080ecbf004a388040348f1801da38ab7c002c026f54004608000ef080044504bcc100260803e410027c4805809512400e002fbc400b446a1dc01b6210bb000b886d5400068084616f0002f080423d0f640004080422900480c80180809acf00069c805a08000c535a18080667234d400261070a80016151d7c001401b3d4000408000fb017ae480b6864ca00016080016f025e24852a052ca0000408028db032508801408064c10012b0802e0800985001d1c8012080052717c490805a08008f903111c800c08001cf00db6c80560883039000028801e,
  0x310974001a0c191800160802821086934807a1e47d8001e22cad4000c080bb9d00036480c427e82c0072038208001204880400980808eaf0008cc803a71a210004408136f10000c882700e78a80544184e60001241742c00080813cdf0003648022098dfb10000188020080075501d828804613c77c0024257b8c0078179ae40054080d891007f14800e0801567005de08010080013d095a00801a082855b00088480363746e000a008000431b91e0801208066f5001c74801a0e117800160803659012da48032030fe8005a0804c33000e74803a1a9010003ed7d91c025608007131b6378801a043a0c0114032c6c0046080f0cb001e0082c0350f80009008006cd80cc608088080062b080067f0052b1011608082df000394801e080017f02ebe8802e151df40002080a91b0003988022ac37f4007409f8e4004e08021af0429408040,
  0x5b29e400140550640046109ed80014080c6b900028080280800959157a7080262bab9400160800067080008b2721a900180801bd7194c28801e080091d142c44800e02cad000d6070ee4004203c900002a08000c7068cf48062082faa9000068801e117b84003c08009359c10f4808e729e5800b6080115f00120480280802f11059ea4804e0800c0b2349c080141a1b9800342e01100026080006d02aea4800a0c6570007a37c78c001c08000df08000f102f3dd000e0810e8b0009e8808808012d11a5ba8803e08dbe81000034804e0806fe30069a0808a08208310014448070080024b11961c8078080271900ef4c835008020b90039048004080006504caac801e096f1ad000018800c080d321000180806209ea4c00d0122e7400203134fc034608000bf024db0806c08019b10034688078115458004a08212110002d48012080259d000af0803014b73000040217f80008080006d03a3b88016,
  0x800ae704981880cc19c140003808019db026570801208043af0023fc80040285e40026080079f0e13e8800408064f100d170804e064f44004426ba74003a09edc8b000018802a0802be70026ac800225036000e408007130674f8800a080013d0ba84c80020d7e000048080187f0019308294bf47b800580800c77014328804e0801a7b019c448044080169f00a90480600801999008ef480283cb4cc003c08007570b3f0483f0085b19f00014480f808026dd00187480de1b00200016080036d12453c8024080118d00cc2480020800251007f1880061bd2ac002808007371b25d480020802d3b003868800c080565d003c70800c08008c346f418805e0805efd0003e4800e1b3e80005294632c000e0801471172cc0811803baf000722a3aa40024023f1c0006080058f019ae88086080033501c25c80360261a00334053d4800ec080340f004ea0827a39a41c00120800e1d03f6d88096,
  0x815bed00027080e64d2edc0174112ccc001e08000610800107676d81011a0a176400346cde240006080568d009768803008001a50800269021889002a021ffc000e08414cd0000f88058062e38002011b148004009d548001414d530000a080085d3216248002083c6df0003e8803a080016f1302b4802408005cb019854803c08006c5044a6c80080802fa50041a48256482ad8015e109ba4005805af0c00900590640060096c8400060596100068083b40009a0628d400120800097049368800c080b07b00039081e0a26e10008c0a5e78008e08005570094ec80d208058f9000408804208003df09b8d480022a96b0000c080023900711880120806fbb00179c802435ce54001eb72210000a026244003e0447a0008a08202c30009bc81060801733000b4080bc0a58b7b00000880340466e000c204297401c2081a4590003f88100,
  0x3940400120801b2f0015b080160802987000b04804808866290000548042080026b0065708014656758001e09d04c001e58ed70000c080006b0230c88046026ebc001808005ab17e68c80540801871024c548002ac2010001808020e700116080400800c2f00fa20802a0510cc002a0a44d8003255ce1c004c7e4af400ce0bd260000a080010d04f83c8402084157500016881da084eea100005481dc0234ec000c34d6d4004608012af0017b880141d0ef00010031590000608005030046ec801a08000950185b080ae4fa714001c08009590220d48020081dcb7000ff4801802a5ec001608004490a35c080f208036e907920480060805b1f004f90802e1dd41400d808065f300837c80483995940282d645b00170080019119bcb0804c08002f52aaab8805c6000002924e56c00c0b109d3000008800a0800a7f0017f480127c155000a4082c3e3000188807c,
  0x81027d000e90803c0804bbf001418806a6bae7c001e535638004a0800b5d0bae5c800623ec18000408025bd06c3c0804e096cb4003e30ca480042045a4c00b8080827b0017948024587e740044080c0b5006bb48096358a78004ca507e0005405527801a608002b302371c804801a6cc0106022f500024080065b301c68804e0801cf301e00c8020717adc04240801dd70060cc804a20093000720802519000964800a080c461001d28800c08002dd5bab80802a080a22f000a2c8012021e58000c080872f0005108056080751f00088c80100928bc900000c8006080004f08000f10b95c9008c051400000c08005ab00d6588024080684501b0208022080103f08763c80200801597007f34801c020034004208000d336b5e0803879003000d608099ad000984800e080006108000ef041e29007e0813d3300197c81e6c6dd2002b6d2548402783c6f2c000428ca640074,
  0x1c608000c08027af000a50803628b21c002408012790112748030080033b3c82d4804208055ed033708801208016af00a554804201fb900032061d8400160801583000d20801225962c000c0273e4000ea48168000a0800f290810b4800e080008b0473688082080d2a30005048060085bcbd000054800e033418000c0800463d751e080460805deb006e648044131f9c0024080d43b0001c48088080001f08000a70b598d423a082a815000b4084040800335049b28801e01addc00540825033000ff4800c06008c005408016a900bf5c804008001510b952c801e07c15800060a4994005c0817cdb0016e4802208007090b8ef08006093bac00180b26d40024440a8400140800c6d0089bc805e080035f0484988086b4676c004c02acfc0044042c7c00960a5fbfd00001082c208008bf07bc9c83b608003ad014ba08096080f7d30001648022080eb31005790800c01a3580014,
  0xc67a0003008022ed021f408052080002908000ad09aa4d00aa081988300228885ca080127d01f6548012204c70001208009590e283480346b10fc0026ba684800640256b0005a06222c0032211778004808a3e1d0000c880340800b3f1597208048080002908c610802c02f7580028110d18002a023d0c007220679000bc080091d3014c8803ca28c00008208026cb0013a480306c98dc00121a81b8006608002ab031c2c8036080019900b3408032085166b0000bc8006892150000a0810c330001a4800c080119b46af7c801e08062a5000b288048037e4800e408001370250b0802a0c5dcc00060800347035430803c080279d0007f8801e0369fc00260811617000770806608066410006a480b814edac01802a938401fa083e395000380834808000bf041fb08006080040703cb2c8054080aee50006ec802210ee58002c080002908000e909bce100100800119034680803c,
  0x8148d5000120806e08039b3002f5c807e080085d01239882bc6728d00056080a0fd00503c800c125bf4006c0802a6b000ab48046132e2800840805921006de080e408378bf000078804e5053ec00020d2208007808044d702e928803c03c050004808001e708918081e63e861c00a0ced9b4008c20509c005e082d5630002a0800c0803b450020b8801a082b4390003ac805e19f90800180705d80066086f97f0000b4800e2f4f80001832441000d607707c00da08005ab004c9081bc080020b054958812cba53e0000a783d8c00c68ca48000060890b030000e48024a757ac005ab4df38006008006173694088050a36ad8001e082af1900024481841dc19c01100800cf77c699c801c08d7fd500006c80060ed93000080260e000108f3dc0003e083c9670001548046052008000202fe9c006408002a52672048026,
  0x8004eb2d1d0480560800b23002150802e498edc00320acf30006608002f914014c803408028db000ad4800694575000d2080229f0a7ea481b6687b40002001c7000048746b90003c081757300120882aa4a9d6c009c0864fd50000b4807285777800920800869005474802824336c006202c4b000c40800e21018618802c039eb0007808005cb0105808060080022d080035f0088c1000608006b901276480484f294c007008075eb000264800e0804ded0394e8803c080413f00b290802a0800185b583448040080357b0059dc802608e13c1000010800a0801d7b02115c801e0800de70fe7c08006415164007a0803e770017c0805a082ec1f00015480220810efb00019881d409ba60015008007b5a8a50080a2080016f05dbc4800e08004c1007ea080d2080247f02e33c80880800b510a21d480180801a2d02c10c801e080b3e100048080080800cb3210d10802a2574a40006082fa3b00019080280800f6b1f19408030,
  0x819ca4002add02e80064cd34d0007a08000891e9304800608008dd99a97080180808dad0003a0801008000a374d00080aa0800985001e1c809a59872800201e527800122818ac000608040db0042f8805e3510cc007e080217d007d708054080017f7e23e880240808d5f00bb208054080a6f100196880780802d43079b1880f824d2b800e408006d91b41b084f217158c000405091c00060801ac9003af8801e03bf34002608000d3111cb080280800f0b6873c0801e48084c000605a498005a0304a400020825d390008c0803a084502500009c8032080172700162880180805fd5000778803408212e9000c9080a806198000b0047a20009008000c5013400803401bd68006c45924000780801181004590816a08002571cf24c81c8080002f0e4afc80180a216c003a02e3c8000c201e1000ba29034c0012bc569800ae0807baf0001d48060,
  0x34df4004850e2cc00081d6bc400241405cc001c080094d0019a48008080060718ca7c803c08033410283fc80160800727006258806e01ee54004c0800d5557423c80d4080631701adec8034d3d0f4006208002c500b360800a08003a12d4524806c25b0e4020c0801aa700094482880810399002bfc826a08005ab0117f880a00b971800b00800cfb09ce388018080118301d618800a0801b7f05d06c802a08045530477c080147d3188000a08113bd0003fc8008080bac10003c480160800c2f00bb0880120ef55c002c081216d00383c800c2438a4000a0806db10012608042080854b00030c80720808bfd00334880c619608c00c601fc200050024b80001208073df0032ec800a08004490746e88038080043f066958802e08007b50927fc801e080010742aa4080fe14b82c04f68a28c800a80866991000048801e08000491aac6c803e080166d0032b0802e08008bf2eca34800208003713d58908042,
  0x8164c30002ec80400908c4d000054802a2d14280018080b14d00136880900805c4b0083e8801a026d8c006a080018d06e82083840809d61004f3880841d5d100020080def10010d08004080043f019d88802a0875e510000b48048081ee1d000f9c803808002ab08003970159ed025808082850002ec80fc0fb66c014408003fb003fdc8024080139f1aabe4800a02ed880044084fe4f0000e080700800223393780800e87ccbc003a465990000208008bf0092fc80dc08368ed00005480060326b8000c080202d0007b080060801ecb1178f4801e23311800680232b800fa57f744000208010b10034008148077730004208159130004148086098f60005206b33400c602a150007e08198eb0016a4801e02236801ee6d294c01ba38a918000e026eac00222b8cd80030080f95f0047b8805c5904d0002446eff8002a080d2a700094c803008074dd0075dc80dc,
  0x80022d0519fc807a0867649000058802875b2980014080189d1bab80806c08006a30469588010080007f0b34788090029d1800029ec47c000610e7580012080012501661c80660805a4d001c48800408001f70076e08032080021d03e3848036084bddb00011081180809a7f00072080980315b00102066af4002401b484003c0365e4003608002dd006100800c0801bbf02915880824afb14000e01cbe800600804855009f38803a62da7401b806337c00dc07a7b4000608012c1001e60801215a35c0218080151f14fe54800c08010a50097cc805a08000350800241085341003c080553d01eb18800408006f700f54080260821c01001244803004efac000c02ecc403de0800e3b00e8c0806c0804b25002c38800a0800ceb09e3f4800808001eb0ee0c480480834ed700006480120809b1d00da3080520802813001fa4800cafe534000c080009d0219cc8056080136d00901080ee08000c50357e48074,
  0x7d730c001808173c90023348032080438d02da60805408092b9005548812a08008bd5f193c803ed30a48001c28311000320803167001324805210eee8000c080082900e8b08032089394100011c80220805b490010f885540811d4d00010080d008000970c0c60808c08011630746a8800a02d7bc005008020b101232c80123393b0001670d154003001cb3c0018082b92500042c80ba08027950f7a408014daac58000c08000c10e1500806608000e52bba648024080a5e30001648004080011b080094f00e37d001e08018df098da8806c08006fd0096f0800c0800d69001878802008469bd000098804202b55c009408003fd080044500dfed0050083032b00019c8048080052f00be3c801e08006495523a080160800283013df4805052ce7c0046080b1f100040880320a6d54001c100003d08000650c671501fedb8a300168080011b013560803c0f61f8009e0270a4002e08008410079b0834e08447c100003c802a08001af0c4ce0805a,
  0x807361000bc8802e080c9cb001284804e0817d71001b60800c0800935024c4880020805fbd00057480100800761002e74801a60d6d0004008000a708001af09c871007e04113c00360295f800381d0ae80012156d7c003c0800c0b002a5c82bc7a9ab4002aca7e5000140810439000a8880b80800fd1096b588048080044508006bb00796900680809ac7000638804e054bec001c08004690049d480020800dbd019060800a20066401a605b700029208006650195e480b608018550416f0800411c4180002a1a2fc0040080003571dda480740800aed6994fc807808067bd0107848004080977f00069c800e0800fd330ec78805408002b3515b4080880513f000e0245050000c0c39e8008808009c70034f88014112a60005808034450009f08090c242d0003c089dd8002601cf84003cc5ed240096038018000408001a300cde0803c042e5800121778940048,
  0x133f1400680755740016080265300db18804e0803b1100a824823601e4a0000675e804000608000430fbd88804e20224c000a08052c70365288032080bbdb00036480ca0800329019e6080680800089231cb080820802a6b02d48c806c0ab59c700000c8048082ca730000548038080233302420c800a1bed6000b67ec974000a28536000620800655adec4c800407a334004e0729d8002a0800fad017e5c80180802d4900ce648146a09dd800184a7bc8007e24707c01d41678340024080018d16dddc8132082e0cd000178824c44f650002e1c3584001a0800b47002840802208002f501212c80185a7c14008a0802a9d0037c8804808d47b30000188038becbc8013001d868000808d40b9000028803c080055100db10802204fb0c0026088e0a5000040805a09550c00100800a99014034807e06279000060d1a24003608332450003d88050,
  0x82df0b0001d480120804e7901a8b08090080011b1d8bf0801e0807759000324800e41a6980064076050000608007270341048008080028d03c0448046080c3830001388002085da7b0000f4802e0801997121e48804e5e538400360290a0016e975ec401b008007ed002ae48366080043f04c518800e37192400ae689ae0004c721428009e089ac4000a080368f019e78804208018eb00bf1c8002080006b02dcd0801c08000e301f4b8801429e250002a4c668400540b768c008806a824002c0c99ec000608024c50353e0804608001b7013a4c805008001f708002cf027bb5001219d9b00054104918004c8c1690002cc427a8006c0805beb000460814208168d10004448056669e300036021ed4002882f4ac00ec0800065102d1c816c08008f5680d9c8020080050b049c7c807c080748d0066fc802a080326b009678800c03e520014c0800e2f79bda882f2,
  0x2cb28000408001a516a6d0801808009f7a85040801e08028d90010bc8002080074b22c400800c080049d00a3d880520821ca7000edc804e0802f2700253880120801d3902ae0480c03d41fc003e0aa6f80004080931f008b8080320f63bc0004081c6210006e480120807efb00087080d40820f270012c8809608002cf08002e3033fad0544080183b0060548036186fd8009c08000fb08003e5060bd1002a080048b00339c808c080024b03652c80060cf6c80082118ee40020a1737c00a03262d400445ca1c4007208033790077c880c4a52a00005c080153d0069c8800a1ea9ec004e0802cb3048ca880380802ce9003c68805e5d888c0074068c0c004c0800e092dcc9c82c0084a98f000044806c080279500438481140801ff3069fec81b00800971bcfb9c801823b3cc0028080050308007d3004d3500080802bbd027634802e080010701aca080900802cad00480080307e3f600188080078b072b90804808007454034008076,
  0x86458500010c80e4080007f122104809408008db01929c809c080858700b2a4800e282568003cb33a5000060800823002c3c8064080661d00024c80600801d230007bc8062163da80036080588d0193948010084798d0001bc80688554cc010615c0f001340809de7000508828008004c700316881e60807a5900035480b60406f0000a108aec0018080a1350007148044355984004e0232a80096393b54003031f2bc000c052d8c008408001cd1f6b6480420a561b700000880220800049031044803e1de6580030081312900068880120b79440046080001f0a9308806c080071337cb90800697cb3c00e0080d7270007dc807c0a2a5c00121b93d80032044ffc00be080026b07c3088008b1e948005e0809d31000bc482cc18da84020e0bc5f801405196380144083377b000080803c0f48b8001626e92c000201dbb80030,
  0x80625f000728802422024000ae0b117c01f8057f640024080009d01ca2c802808129c700051c804a0800c8903c6f8800a32121c001e08000950190f8800c08000e508002bd025da1002a080c15b00156c80f208008db0046b8838a0a76d40102098e8d50000108006080101f010154803a080026b0e85f080120f34bc002a09acc8004808004930aa9e8809c5cad50006260dff400048ddd6400920f542000160e0a2400120800e2700309080187c1ca00038080205f001b10804c2cc4a8003c080a387004aa0800808008bd0bffb0801c080aa83000348802605a10c004c08069d3010704801808036e302ad44809812b77c0022080010d09bbb08038080012539116081180386d0028e080007f08001e70292bd009208087470005f080640260e800901109e8007e86282400300800e6b0029dc802c242c54004e1f0798001208108ad00101c8016059178003e,
  0x866851000060801808031db000930801e080079d002c3480cca7654401d608002bd74cef080fc05e2e800f403ec7000240802af100637880380803b7b0111e8801c080a74d001e6080aa02576c00540800293b04e8c8028760f74000c08081a7003aec80240800cb38cd1ec806c0802a5500888c80060807f1500a350800608003a1067a3480540800a3d038634802416c77c0002645df0002e031f2c00143217c400c008013bb1080ec806c08086ef001eac81e6080259f000628804622926c00600847def0000b4801808002959c906c806c60d71c00d2096ed00024c8bc08043a028d84001c0c360c0002057c38007808018670294288058080b08d003678800c080007f4d580080024b4a2c002808013f9093c3c8030051dec003e1a34500078080050300652080be08562fd000084801204efc000d40801273004318800a08346a30000fc803c08001671a7c9c8002,
  0xde320002821b190002a0b3e2c009c2023bc0080080072701f664802801ef24003e08004cf23e678802808597b90000788008080159701a618809a0800b3fb4b3ac81a42951ac02dc1fc44c001a60095000960800cb50ffdfc805408007bb003f14802e080006b0954c0c0140e4b380016552504008c080048b010f94802e083f88000e7aadac00100eedc4005c03d48c00d608037ab0035b8800e080e09f000e5c8006080149900737080d60801aff171534804213530000860259940048315704003620b6b800461ba584005008004eb1419c480060800b8900424080660837b1f00007c80f00217ac00ca5b1280007e0708b4008a08001cdae5a9080480800971015ae080a4092159b0000388022080115915a38c800e08085e1000458800c03a6a000400802519002160816a77e17402707066fc00060800b230083e08040,
  0xfa0a4000276089800a808001eb00b948801e08006f71ca56c80245bdbc4007293b33000a8080cd67000e6080e48d348805140800e7d001110801808002ef10efc0805a08055fd002a9c8080080359b00193c81ae080037303c4b0804a080056501e9448006960410003a153ce4000208001a3241fa88030080a2950001e880420801ecb000c2c802e19d6880012080005904263c802a08000a70e0a60801808038d703bd9080120cfc54001208000ad080013324d3090080cba4280018055dc8001c081c343000f00800e02b3e4011208026ad0009c0803e0806e7b00286480d009318c00b60800f433f2ca88034993e1000300800d130e01f0808c0809a4b0015b880362d3734026a0e255800ee8447ac00e4072d8c007e081c7630000d8804e57a89c003008000a308000b5067d7d002a080775f000768803208004a980bd8c80dc0804ab1001e6c810a0804043049478808408005cf784f108048,
  0x8003d70cc8788028081bc3b0000d8804e06579c008407d10c008c0b922c100000480122dd8280012080574d00adfc8112080031d0a239081980800a7bcfa98080500800f7f0170e080160801597002bbc8144080080f080088300261d000e0801639006710804e08013f901007c8004a7b7f401320800071b60d78808a7c18bc02b208078d3000210805008004ff0041308070080017f02ffd080a408525f5000098805a080883d0003a4801008001850fae24800802dff40006080017b080076100aaa900068e441400120408b800060709c40030025d6c003c7064cc000c08000d310f5dc8022080004f080038f02fc290006080303700908482e8081e4a300024c818c0961f6500000c801e9e3d78000e01c2ac00ae080003b1117408028080599f000750801208000614d763cc03c08024050d578c80020d5230003c1f72b800121507fc001e01bb9800540800aed0bf210803a084088b0001bc805604e4100022,
  0xd39040022148578017a076b2402fa080028d009db08294080024b079f9880a2187794001e0801af3106428801eb52a1400326d39280072047ef400220800089080008b03ef41004208001b7010d948002033a18005e08001c105fb5c80140cbdd4001c305f040044d80acc0018076334004608290230001f88044b92790000c0804025001a98804208002776bf59480224000003564970c03208001750e6c8480dc08000e59eb734803204b53000240476080022430284002c080268300083c80280803e11001f74800e080095900fda08006084eca70000348144c18034004208541850002d8801e080af2b0012648010081c8bf00017480326314f8003608015cd05728c84c610a310001e080028d00b07c80180804d0f0012cc800808078d9001604801c08010850397ec80541e5c3400320801c551043b0801008005e710e690802c99e098006c08056750262c0800c,
  0x8002397f857c80740801607073ccc842a01af5801a410c77000300801b730097b0800808086410008208030c3c140001e0800b65004b5c800c082a8fb000334800c9ec23c00061aa5a800166927240008106d2c004008007cf1b6d44800808003713be69c802a083295f000418806a08009e300b4cc80020800709003c508004080011b08002650727c900120bbe2400122f5f80001208000bf14e0bc80a40756f4005a06b66000be5b605c01b8107ecc0052080439300039083240803dcf0007c8818c156a50018e0801231030b5c80a008002ab00cd4480061b25c8000208000ef022dbc8018080975d00f9dc803a12ee20000283576c0018080094f3590ec8018080665b0003f4805808003fbcedd448008080043f0478fc811208004270f3a38812c08024fb0009c08080080019108002dd066bc10022081567f00036c804402a58400ee0803095011e68804401e290001e39c61c003c,
  0x3a665c00ae08003c7132b408018530910004e0466a4002a0800d0325f020801e080817d00a6d4826a7d95b0026a0800eb13f371482586836dc0018206ea400320a19a8001c30ad40000e4da8440028098e92d00000c808608012410034e8805a04f49c0016080010d08001370333d9008c080102b002b7080180661600030080024b0a4cc08012a854bc0144664abc005a080089f002020825c16a2c80006080184302d78c800e5d7c0000600443c0007808053fb002b108046086a0eb000114805408ad1b300006c801477146c0018207cd4003a03d1d000c00809631004e90828801be4000f2080061f00c86c800c4a2b5c0036080091d004168802e0800f3100b85c80421b0198007a07e88c012a080011908001fd012751002a08006070d1f0480560806ebd000970808e0800d2d0012fc80080c9a64004810000131140048052080175d012ab0801e,
  0x5ed3f8001c080312d0923d0802a88da54004202a0a802240800b57220990800c5c5b98003406a170007e0800061039c6c80780804879001e54800245da800052081609f0004a4809208079c900ca18800a08019a3000d448024034e3c001489decc004c0c0c9c002ca001ec0042132040005a0800c0b067dcc80720824785000068809c080010d080037702ef9105d07769f001140800db714793880280849783000468800608007db0024cc805c081511500043c800c08009770a302480100800a210e3634800c080017505207480240904f03000024801e03c6c0000c616458001e671ed4005c080143b00991480a20808c99000310800a06be5c0006080037107f170801801a0a0000818a090001613e03c002c08014d5003ab4800c0807e2b00215c802a08011ef1e1be0802a385a740004080036da812e4802a08007ed0069f0805c080042d064d388030025be8005e,
  0x1fdd3400340814aef0000fc80120800bf52cdc00805a08005c9004944806c470784000e080595d002c18800608089630051f4805234f2a800260807b550001f4801607173000de081cb8b001cbc801408001df009f2c81140f0eec021608462d90003f8804008004cf00898880020617ec0022082ace5000cf080140357b8000a028c2c005a089be9d0000c082129f6554018c080011b03aafc800a080095f01b2108018080001119404080f60c5634003e076e380100272328008c2233c0000408009a900dfc880140802af100403080460352bc009698fad8000c08046c7000540805408003fb10675880421c9fec0026081039f00123880160800c25008cc48134080d9eb0016dc80ba0397c0006008331f900020080c6080836900fa3481ba080bf6b0003008120ba9fc0008402e578003c0531c000240801609160b48804a06b9e400d00802173058794803e,
  0x802e5b00249080200800199080031302a071006008111b3000110800c06d80800d65189040042704a180012080035f00429c803e20b9a8000c08005950ec5308042a47a3400f0080109127fb2480480bd8e4031801ac3c017407516c00960a6d0800940800d2d00ff908006082a8f9000b1c801e0768d8002a08002830195b4800e080eb8500047880880800ceb0d9ff88014080135700104080300974f8900002080280261f0007a0f6e3c00300800409006ea4801e080c12b003100804808005c9015ef0802802b7a00012080326b00309c8060c6c8f400f60a43d002e208152d700020484be080489b00fa30801008ea10001808000a308003b90174c10014209788002808097150042d880082a5fa8001693d854001208001190442c8802603fa3c00220800a6101342880020eb18400580804e350015b4803808093dd001c048042080585d0004d0800608544b70002e4800c,
  0x80017b01be848004032e4400c00800b9b118af4801e0812a00008080179500c0b080280321c0002a08005fba6ec2480ae08008db2027708066080118300a44c801208004fd2ff220803c08aaa7f0000a880140800503c79100828008001f301620080c20802a6b011f8c8060080083389d2cc802408000e303248c804c0804d95001374800808bafa100005c800679f64000940800599289d288024059a9000481181400020643280000a146b7400247cb87c0042080562f030c608050036d0000a602a594009802a7dc012a088d81d0000f08072080089f002b1482a808008e10273dc809419ef8400063261d800140bf020000a17ee6c0056081edeb0004a08024080064900ab6880540800329018bb082b00823833000210804808018130e31008042053b740008a688d4001e5b5c1001180801981009c00803c268848002a08deb8d00003c80200800e1d18ca0c80b2,
  0x80327500f4bc80060800427009db0804452d5a8001608067810020f480080cdb4c012c080062b00d1bc803a04a88000120851ccb00006c802a08458d100007880489ea3780006042e7c001408034ff07244c8004b95fbc004208001671f462880420805b0f00309c8014080035b0a153c801c08d53f500006c803e08001bb0123088024080025900d610804608277c1000b04803626a828005a9dc194000e08003f500b3088010c8ecf800b0080055708a18884bc0802fed0008b0824c08442ab0001b880300797d8007c6a5f60002008020c30010a08022b0feec002401f3140012080019100c330804e0f99fc00123fc99000182ce68000240805cd700ded880840801cb7025cb08036080ae71001bb48030080101f007614802040e104002401ba6c00040821e9300017480606a179c004808069f700114c80260801391004948805408004b104fed08096088386300011c8180,
  0x3e693c005a06b56000760806a8d00b43c8054083dcc001a0838afb0006b8808ea6b1bc00240805273036cfc8078274c74001a10c630005e08002e3012edc800c1019f40008080277f003b6c8016080003b08000431baf810096022ca40096080b2f900b928802a0274bc03ea054000025268520c007e080251300b460800801beb0001c78acf800980805afb02b478801e3dc97c000608163430003a08016080023302f454806c0800e090011c480141bcd6400100810d2d0018fc807208145490002108006516cfc008c09e0b400064d6fc0005a01d9840012096218005e0801ead00426c80025237d800120804f250222bc802a0800b110407508036416b9c00e208008dd00f90080182783d000020808cc030608000e50ad140845c082425f0001188036034c1c000603e3f0001c081f4710002e88018058f680006,
  0x8004fd006284827008020ff00eddc8220086880700006c80320837d63000718844e0800c830acecc80209ae35c0010540d5c002a08016b500d72880480677b8002608001a3009b1480160271b00002080314300247480042a9654002008000e308001b1026ee5005a0800269418570800408005e751b80880741d768000280800cc70863d080540800151387258804e0802507001794800808000a308002ef0e19ed005e081d5ff000ea080629dd36c005a8b16a8008808002a500ac6880320800bcb30cc34800608049df001508803a43f62c00740833c590003ec831c0b534400561eb97801980808ff9005188820a08001bb829d6c8174080032b18b3b480100800611009534801808006536f03fc801a080017b016f48803408018f50b2e30801e08007cd0033cc801ed4c178002a080009d080021d020575001e08004450149e880380386d8008808003d1005bc880140800833021ee0804208004ff0210d480460800b65002df0801e08062d500aadc8020,
  0x800d85111484801008174230000e4801a0602c0002a5119340012082e3490007a8803a0805e13001c148074080125f42821c800a10930801ee75741400a208000c702636880f4080aac9004b3081021e1d7c005c17bf1c007e14ac08000408b31130000308032488f54002890375c00600ae9fc003e080061f002ce0804e08003b3080059500724d008408086c30010ac802413853c003402682c000e082d47b0004f0800a08000a30267cc804a02b738001019ea6801620ea87c010802aec400f208036f70044f081f00800a7f003ed080120803749000594801a085f1c10000b8803a08001395f7b04804808067ab000e7c806e0801567001bc880040802d430005d0800605cdcc003c0772bc00180298a40032081a57f001a3880180845b4d000038800a04872c008008007bb17cd5c8004080909500654c80440801e130239bc802a0801a21009df0803008065530129b08012,
  0x80003508000434a0cf501e20801f1b00185080c601b5bc00a2080d187006ac08096c5bcfc00067b51b800100804d27033f48801808001cd0880c880060fdc440036080c98f0084c0800638ecec00ba160bc0024c0800373d1cc2880a41431e0001c021a98001408000170800061c1e581000a08085d500c8dc802c08001c102084c80123d17d0000a080566b000c24800607a97000ae067884005a082f9ed0008408080080008b08001b72303c1041406fa8800c6184dbc002808057e5000ccc801e084942900018080380802897034cf0803602bacc000a09171b7000030807808060e901d7608024080077302efc8803c3ca56000480800083023730800808030710791c0816c08000b3d1af1881641dafe00010080222b00228080240803d190037c8800c4f00e0001a080b2ff0048c48010061ca4004e5366d00020038f30001007e27002c42fbed80180081c4bf0002b8801a,
  0x811f7d00044c8372080084195e2b082c40800dbd007c888076c87cb4003e1250200016144c0c00065a3c180072080e25b0026f4802608026ef0040d88012393ee400248964ec005438ce9c004608246cd0000a8801e0d8864002a08062ad0053e8806c9085b00014080089b139e68808e1bb0ac00080800b5100388c805e0802a5f00e5208020080002b063260806402eae80018080110b013e18808c0276b0002a0811c2300010480040b208c004a080b22d0001a0809a084c60900026480200801a930035e480120800623002c68807e080108706955c813202b828025e0800ae700193c80700cc84c00200804897002764802e0800cf7010b308030080074b52b03080720802ddf01ad5480f803a12401ec0802405013ec4805805913c004e080281b000b2880921004ec0004069e7c0068082875900007c807003089400360802b1307707080148e958800ca,
  0x800551009110800a08001a5008b14800e080a5c5001ca0802a080155f00233c805208025730058688006020c6400023951e8000c080023b05404080460824acd000234802a082c76b000120807808010a3001d70801206549c0002080283d0008c880f0080017f041fa8809a0800e4b5a0c0c81869a78c8005096096800165572ec003208005cf014fc88036080d42f00057480e207a05806060aa4e40008024e3c001208001bb014c4880220b2e9c0066042eb800080836eff0005a8800a0800269080065b00db8500062bf338003e26069c0016080020900c72080322b6474002a0247d8001c063d500006082c4fd00026480500803c11048cd4802a081518d000370800408005030071588026080645d00073c80f606b110001e0d399c00060806a67017ba88046b01a2c003808000e501b274802a080b0fb009118806c0818527002300807c206898003c66195000ce,
  0x3c0cc0030080015b0b13b4801424755c001c0846efd0000e48074080346d0017bc802e190320006c0800c0706337881101c0b88005e4f8984019432ac34025002a6fc01589bb2bc007e184d6800b8099d980036194a0c001a0800233135988801817ea48005e08013490b7a8c808008026d50030d4803a1d77f80024080032b01998080380800223299230800408017091733e880080808eaf001f78808e550a1c002c0c866c000c080015109b9ec806408052e50348b480182871e400080caff11000004805a054f70005208003058cf8148006080006508001cf0d020100181305f0001e080036d01694480440eb984007603af20012e75b1bc010c2982540030215ba4000e4bdc10004c0806023019f38800c080102100ac808644080403f00c178800a080549100f51c800e08041cb001bc8806005c5d8003611e3540006,
  0x8662cf0001d4800c64404c00660807e4100103880ce1b908c03f60391a0000a0802d4901ceb480080800bcb0180ec800a0800883143c2880120c3d74001e93850800201d00d80064024cc0035c358f180048047bd8008e2d4854003612f8d0000e1486ac003a0a33e0003c2886d80072021cfc00327b7ea0003a1a59a4002606b6200084070a6800345d1ef0001a0c7dbc008a080122900f4b880469abd44002008003051aea1480220800287006d68804e08000fb03912c813e080002f078f0080aa223d14001208008f56140c8c07e21649c008a080004f05028882bc08001610d4a0080bc08002a10850e8805204c8b4005c5a2b6c00401f2144001a08038d500846880420b2ffc000a0800097040920806c08009e31a36888084080052f01e000805c082255500006881320826f870000748040,
  0x87cee800265c72a400225737c8001a080703900f53c802a080391d004780809614a4f4002808673ff000024804809b034001a08002c5008d40802a049a8c001e080bc45000530801e080074f00df3c803c083e5bb00005c80240835aaf0000448060075124002408250d9000064815c0801b2f00c07484fc0800b473c5a0c80ce025760001210126c00480805d05006824809408000a7080015d083a3d0014383d7400340a2c24000e940ac8003a08004a30d1a3c803e08019a9002ee8801296c37c000a0810e490010b0802a0bffac01440800f43015e9480200827a99000064800a44ef800008d8641000160805f350149c480480c2514002608005119f68988070080032b2f85188038071d980028080041b00d398807a0c448c00287fef54002a0800d3d0020108006086c1910000cc8006893388007808003cb0ccbe8804a0801a1100dd0c804c155bd40018,
  0x804b1f001cac800c08660c002a0aedc00018083f80f000350800c7e5ab8000c08207bb0003a080487215d00046080038fc8a33c8116080015106cc68809c08084130110e0803402ef68002c080024b030a6080cc0800e1d001b88808408007ed4556008210286de000100800377596f40803c100004f0e5968801808864770000a88014191dd0000608005f3002e9c80460be72800360800989003a2c807e1780b0008027eb300078080006702db00803005a0a0002a02baa4006608045ad001280802e03c03c00305fa81c009c0800cb356172c8006815880005408012d1362ef880e0332e48004608045d9003b1c81b0080094d0043bc843808001bb044d54801208a3b4f000018800220cb6400160800bcb003168803c08010a55044b0800208073c10056b480300805f090016f48046486900001e0d0a64003e0819cff002068801c08f157d00003080380485600004,
  0x776f5400220574f8002037b608004608009ef005e7480184262640032127328003c3bd11000e205510400900802b7b039b9483260803cdf00b900809a124e0c00ce080112d3d3c90800c0800871029998800a0800e6b0399b4801e2925d800a80803f3b00598882a8080157d196018804033c70800320806a7b000314801207622000520330b4001a04a308002a0f218c00600800c5f2092b48018054874000a0898aa7000030808c080590300090880160251640012bf476800027b214c00180a642c00643dad0c01b0080084106ab6c81f20895503000048839c0816997001890801a080821f003e248054063f340034080157f0150fc810e080033768dab0804e080246b02b86c801408006850479a4802803290400242c8e3c0038081f59d000124800408023b10757d4800e0818941001340801c08004d5012a9880180800dbd0194b88056,
  0x80183b004404802a179a3000025c3fd400240850dd10000d4802a08011d10072b08030080937300be708048080055171a5c0800a3d5d7400e60800b6f0024e08046080bd0d0080ac80260811333000538800608014bd037844805ec264c0001e48bab4007208007791dfb2081040c3ea800d072b2f800320f27c400940804b070007a4818808ce989000064818608002e701d6f08174080258d0919288042080474b015d0480f40800dc708394c801a13ec880022c3b2bc0020080032905571480220802ecd000d80802408000e30800425040d89003c08021f1012cc08006082022100012c80a408dfec001c08004cf004eb48044080130703f76480be080011b044430818e09a654003404c644000c02e74c00082cdc4c000a0815aab0000f0804a095ea5b00002c804001f704003c16001400b6049b3800760af70400d80f36e4000e08000c10800107026ec1002e2ed25c008c,
  0xd2b3d0010a01f0ac04380ba0b8b00000480fa040ae8000c080ace70001e0800c52ce18001401fca0003c08029e30bdfc8800a08001eb069b4c804e0801169013038800e370bd400120800f53001e68800a08000b5024ffc802a0ebef000120801541009a8c8012313c3800301e538801c2081ba0100090c80f208017b9006a40801e0801bd100b914804808003e50582bc800c685d2c02860800de5023cd082000800053080014b0a2e31001e085854f00030480660f9688003c081205b00047080420286cc000a08004ff171d0881920805e850005c4800c04e54c00120800df3029238805a216cfc001203ed000002dc7fcc000c08001df2ec0e48030285fbc00420ec00000041dc86800020fa664000a08005f306c1e08042083260b0007448066cbf73001640800059080013905550902680842ce9000318806c08016db003ba080de080adf900039c82d880d88c0088,
  0x8025d900192c8012c7696800146826a000e4080051703edc88168021cc803d60e580c003e0817ce70003e08036080279d00149c80060800cb508e0d88010080a3af003f48803c0833be70000f0801ebc70b4000e080499700bcd88042080016f1efd84800a0ff960002008006df0033a080520800595054b948030076a4c004e0e13c0016a7f9a8c006a0803373034a88809602cc4c00662ffee0000e03f37400220b9340017608031c703bfe480162ccfe802f4080003508001336221410098b933b001980803e2902a6208036082e3a90004cc803c080145902503480180800b2d04ed1c80360808617000260800ac2af6c006630e70000140802ae3008fd8800a2c26a4004a0d3b50003c7b5f7800401e5418006001ccf8001e08001a50fdf2c804208001a3013ed8801e092992b00002480142216bc001804923400100c0894008a,
  0x825c430001f480306ce4d4004008011150019d4800208001b74ad9a0804c0833cef00016880140800269008a20801c519a0802a808115a9002a888132080041b04d87c808a404360000c08141d3000188801804e628004c0801ddb0579008042099c3c005a080108515466880c6b696c400240800517073d948006d3687800a41875a0002801a010001a08593a7000064800c08008c328f954804e0802b2701c59880167154f400ba66a0c800480805623001f688050080019101f1a8805206411c00600814add00033c803c08003df00ab9c80201a33bc004e039e20004c08019510032b8801e3c4b84000e08049ab003b50802e626784001e01ec480024d8f9f00012080189b0107dc802a08031390008e88104080055705f9b081de0807e55003294800c3bc3c40014080153d002f6c8082d2be50001e081a1f10003fc802621d73800060805f2701159c8028,
  0x802eeb00e074801808033a100190c800a27dcc8003c208fb0005a837294004e08002dd13ad608012085420b00003c80a20258d800a803c708065c289310001e080a21300052c8054080078b005074804e1b5b70002808033fd016da0801205280c001e080134f01470080660804f91005c94804e5a34c8001e0810f5700048c803626751000121f908c0002069ec800780800653019328803008592f10000c880a84960e80018080022d2eda08802a068a94005e08001a58eb58880680dafd80030126b7800820260ac000c027c240002020cc8002e75941400d420d19c0124080de3b00651c8212080f0bb0002788018080064701d97880b8083db130001f88288080089f00421881bc080003b03c6008044080e5cf0041a8807e0826cbd0000f4801e0800295080061100914100287da3f000360812ec5001a34801e0800469005538803208006bb39afac8030,
  0xd449800a031c2d801d6071074000a08001f308001fd01ee2900aa05e93c007006ba9c007e04567801342634b0007e0ce0d6f00000480ccb522a400f4d787ac004e0806efb013c68802040b8c8001e0801e8f0018ac804e3d6a80001809ad500036087dc65000094806acaf47000440371780058083cc1d0003488012087ffff0000cc80b4515394001e7225b001740217c800c2095444023e0d26780092d330840046080b5bb0038288044157150001c08000ad121c68806601adfc00d440bfc401b61aa188001c01b4e000120802089001164807a091bcd500002880660253540088080032b2d3c24803e0767f0001e08003d7006d9c805a053fc00012080c46f00293c800c0f3bec00040d847400420802ff900d9f8803222d8b40094082709b0000fc8002059b28001e,
  0x233fc000c16af2c0012080e005000208801208079570014bc802408096cb0094c480060808e7f008cf081387e15e00012020d14000a0800f6b003e58804a03a1fc009a0589e0020c08083e701266880ba053c2c018a08186970010808002930d6c005e080594d016a40803c09102b7000018805408043c7001e60805607ae240006639358006a0800ffb002544803c0804c210005dc802c0800fb31d2f9c80640805d130038c48252080457f0085688132080b43500104480260800a3d0023a880120d1a4c004808d15a900004c800608073e50014988204085420009608e0c7d00007c8202055710001a0805419000d3c803a0802c93005bf8800c19be1000265f163400840800c5f1ab5a480420800f7f154118800c0ed28000105c4060002a08005f33bcb44803e033cb0001e080990d0023cc802a0801af31327008004022b1800420800511c0a794808a0804c8d0059a0808c,
  0x55b1a40044b46d24004e080002f08000491c0241000a1016f4046408716401960807633001b78801a0e6374009a0800aa90058b08020080006708000e5ab013100286c3540005c5cf10800120818341000334800a6feeb0002a0802add04c0bc805a081c1db0006d880080804d65025058800c080385f0005608016080110b08c994800e17a17800540800977003a1080a20aced4003a037d280014088b5350000b0803001bdf00058080015b61f140802a02655c002a08005770396d8801a080264b033eec80ae081357d003bc8844e0471b402b808046b102dbf48020617c8c001208008cb0052a880128377cc001008064db013d7c806808016090058c480060803bcb0017a8807e3f140c0022044508001842d158000266f04400220804bf70293408074080ffef0002f880640813f69002490802c08110150003b88004582630006e0801a3f000a3480240a05c40024,
  0x2d096c00260fb86000360e2c040006080014b01137880fa3ab5c4002002bdbc00644855d4001a0314a8004c080a29500cae081d60914e400d208006a106d070808a02b93c03180f77cc006a081692b000ac8800c14e02000aa0c0e3a7000004803a2b9f08005406a0500008080024b9103a0800a0800c95562d3481020806cc701f8d8800202243c0024080063d006d848010025974003603c810000e08ae7b100007c80a0116db4000609fbb8009207019c004008010870ac16481283500b401368de2c8010a0888c40048a3aadc044462c7f400100808ac700030c81568ba0d000920f9224004608000bf261480802449fc68000838b958000608015052dcca4800a080064d002688800c035d900026079894002a08006c514285081420d93d400920960e80022,
  0x80aee30019f8800293d4a4005a080315d001370806a08049ab00326480a40fac34001e080032b006328800408132e90014108018936360007e08afd530000248036af711800262eb74c000a10ccc8000e0d5bcc006c322f9c002a0803e0f000530800a080013308001f7011cdd00129ff738000c0781800006080ae1300288c802005755401ba3302400096985fd40036084f0270000d8802c0801b7f0b78f0801e57ca94002a4ab0c0000a08037a90026f48024462954008c0800a310dae1c807808001376e003c80180801f9d00b65c80d608000fb02ca008006080b00500018c81f408006cd0279dc83420806f61007078809a11874c002408074b1000a5c800c0859d0700003c800c0809da90008dc807a43a5b800580801f7b065d78828808002f90084a880180803235019f688006080116f41e164800808010bb0a78e48046080035b021e10801a08002870335d480460285300012,
  0x99375800ccbf40e00076080074b29bb84801408177c00700a61ac00320824f8001c4b6810033c0800293017e98802c0800355b8f000808e0816b8300087c8024064884000c0800dab06150c80260803367000a7880540802329001010801c0dea68004e100000d080002914efed003e080c857001fc0800c080030101778880645db52000140aacd73000008803a1d10e40026080188f00246884aed1996403a2cd7ce8003e185bb4001c08000df06ae54802c108d3c0016123960000824eef0000a0831ee90003cc801236fb2800123d7a9c0014080227303010c801816d53400663b0810005e0bc6f4000e0800119012488805208007eb00426c80081524f40034271e0c003c25d6c4005a0520b000aad8ac0400ee08002b35e3a40807401a36800c00b664800e42fddd0048c736b880028,
  0xa7ecab00000880045545e000801423a000400650a000380807f190032f083040808c9f0001f8832c08083ff01267080420810e71002e04800a061c380018080028300aa58802c08008416127108034031d58001e0801e0b0c9f5480200f82fc003c58468c00160a2f78005a0855aa100026480180362c400240800713601b248038080006d08555c803a05f1a8000201e35c01080801d3f0030c4811409dc7fb00001480720802065001df8801cacf680001208003df00d2b4802608b749d000070801e0788e400400809a7f00114c803c0802f81001ddc807e5fa8a0002a08002c5011bd4801e025e900104080203309aad881c608012fd03fbac81080800a573c8d9c803e07cb5001120800dc90164ac80e003d1ec000a075c78009c0800061240000808a01e0fc00320801feb000f5880b45128600046080022d0b1bf48074031c6c000c0800b5d013024804e,
  0x8001075504808064080259700a4b88042080d5f5006fcc802008008ad1e275c802eb6149800782e5a3800021b649400040f10d4002408018b300585c804e080149f0347b88104099eb003fc1db0a80084273fd0001e080251301a75c800c04355c001c08009d900d23c80504854a4003408014e7193a9480060800107a673d0803c0800e3b0016c8805408006c507ca70806c080139f0073c8804a021d1c00784a0d340064080fd510003cc803c0804aef03f324800646cf08001e948c0c01440efae400380800d3f0d0cb48054c5c6a4008808001f3011db480fc080ebb70001bc8128080085d0198bc8100cac6d4006008be92b00003c80501cc0b40174080074b009e2481684ccfe4005886c8ec003602c520000e0801ac90388cc80a60bc2080012082406500009c8030085903f00003c8194080027727bb9480460801ad700aa4080080bc7100024,
  0x800e5930b2208012080051116a424800208001f70e69f880240800a6323f2d080300800b23025a50802e069fe400260826d79000628800a08008230ac8e4803208420d3000290814214f3640026080afcf000e2080243bcbe8005e08078070028a4808c02417c001c0887f0b00003c80d4084f6210001e4801e08186d1000ea8803a08006b900d0d4805408005ad002e148072080634f000318805a151c5c002a080eab30014a080f208001cf08002dd016085009c080184d027b4480cc0360a4000a09eef2d000018801a080c02f0003f4804c08018eb017d3c80783ab2ac00a464eb2400fa080083302a72080cc080042507f098804408391ff00028081f208005e7020b9c81c208009fd01b7e8804c05f88000500801d8700466080240801655046f28801616932c008a67f278000c080452b0024c08048080092f001ad080a4081dc510017c8800408000650b08e0813408023a7001ec8809ac014ac006208000431b1100806408e52d9000018805c,
  0x3e9fdc000c080a53500399c807e0d77a8003c0805fa1023fa08018080266f0006308072080365902a1a480489230c400320800c91003188803c0208a0007208489650000d480420bb0a80052095030700002480080800241018254800c080151f04b5fc8028a6dc4c001a5db108008e03465c0090b3f9dc004e08004bd061c50818c0801459036a688074080026b08002f50172d1011e08016090059c48030052adc0036080008908000b30457c9016e37200c025a03441801743ff950005a02a43c003008005650036ec802208022f70098288024080919d011c10802c01b338001e08019510324ac801e23c060003602d54400520800035080060d08e711004a611a8c0226080092501e9f0801208000c5022f8c804eb5095000847427e8007e08008c32124b48006082395f000360808a0800139080035902a2f500b4dac8ec0128c63bec031029ffac001e39f2b8000c,
  0x800c11099fe88016081d7f1000dbc80d40397f400120b0e40007004c7a0001803957000900854bbf0001b0800c0803eb90036a8803c25f380003041d4200080080098518376080b406ab08048c08013f3002060802e1846ec000c09dd7eb00000c801e08001af08001b105a9310014080c7ff008738800a1177bc001a080553d00218080402feb00002a096968100000c801208008f927da288024ba594000200dac00001c08004e102a9d880600801ad51679888024165e40003610023c00180800cfb0030e4800601a6e800240806da5000690800c080044f1cadd880240802d3b033b10801a01c5f4004c080146f00594c80329aeac000540703580010080e4e9000e88804e1a76cc005a0800647005328801a55bb5c0030080c10900077c803a0800071046aa0800c0800f670339d880300805449006888805401d4000036080012500df74803c0979440018,
  0x25dce000360816333000b9c803c080157d02657c801208001010aa2a8807008179e3000228802608001c9014adc80720800a7b0a27e8837008000430a2ca8802602d8b40006080e83d006a30801608622c0018078d2c004208004cd01c6b0801208007cf047a6c800c08013430051cc800839c8140016080008b21e5f88020080294702ec18803c03d240003c1bd298004c08030c7000b1081e666f17400261c319800d002104801b20bc254002e0810643000708803e10a2cc0016080db55000390802408007db01759880081b5d580018080084102847880340e6ee001200a4820031e0800d2b0aebdc8026147568000c04c0400036081c67f000664812c0822a05000d9c8036062990001808002930c1460801008010c100984080205a1180005ec1fa1c008c060b8c00580800ac112077480320a8b7b5000008801608006f1096ef480061a6b200014,
  0x5efa5000403a0170002a0835bc00180801a17002574801e081a17300057080240801a5100382880f008004b101c96883c80802063003238801cd8cde000200b34e000605e9a60004608018df002ff480020264d0003c080055708005db003ef9001615060c008008008db07d99c804e01dff00010080486b002130804a9c814c0034051f5401220804f3f0254908078347ec0000a0801529003f84804814e284001a080e7170054f8811a0800c0b02d62c800a42996000509198800064080445303d6f880441f5cb00004083c7310001f8807a080fd67000ca4800a08015c5002160806c0801a03059148814ca922b00136080004708000a7095905000603cca80096080052fb1c1148186080000d8aa200805a2050bc001808004430b40cc806e08008216bc14080124cc3c400160806d0f016bf0807815e10001940821adb00029881f008073bd00076880060809751000bf48026,
  0x80037100525c80540800167096abc801e0e3b6800b02e19f8002e080020b080048b0080f5001a0813bdf0000c88066084ad8300005c8012b5c4a8000c0813729000470803a08176890000b4803208008e101470880540806ac10004d080307ee4500024bd0968000c08004b12cbcd080480800d1f00d2e08028080016100a290806610157400260abd28010e6ddf5400c00809de7004e0480d80801e710017d4803a0f3fd80096080612d00b544801a080022d09a3b883520800c25001b84804e080004912c408801a069e6c01784cb0b4001a0800233080024107e401000c08111a3001048803c08002f900f8f080100803c010009f080541cebb8007a08007130aa504804e019f18007624b6ac02460804f750008a081220c96c97000004800c0801e01029ecc80100362f4001208000f110e9008014081208b001a48807208003f10046fc800634e808004008001e7012be8801a041c2400b8231474001a,
  0x8000490713908040099e70001a146c84005806bd0c0018023ea400380800ac106cb3c805e2079f0002003a8d000be0822219000b1c81a40803a27000eac801208000c503b1a8802601f964000a0da3b8001408399650000a0801c0802345002598803608074e700020480120800a7f4bd72882965229a401c8080efad00022c82e80812e77002f248012163708001c020250000c0800407014e38802618f87400220801e8f000be8809613fa7c006216ded8005808003b31d84e8806837a5e80006080082100fe6c8010cfbdfc002608000e308001190a8461006c0801f4b0047688034090c60006c080a135000708802a04848c008c287344009408028d9004a4c806c1ad39c0078080028702340c801a080059f005b58806a08002c504176c803208f480009a0275ac0038080035506d8bc807c5b4b14025e080179f19e2b880c68f175c0168,
  0x73f8940010bd489c00140aabfc002204d0a000a2d2bebc009208002dd35abd8805808057ef000b28808437b9000012080ae8f0028ec800e0800e35043540805a23b294002a08038650391a88202094312b00000c816e1372f800183ec11800ba1488e4004214b770002c01c85800a808024670014d880640802e2d0039c080c6080004707ce0c80660813195000138800802357800483b06180012080095500571c8046080027708003b90081d900260414d4001602a8a000f008004fdca6d4080d21ffa7c010e080045d3df680802608036bb00817c800c55c95400120822c21000188803605879c00f6080157f0dca6083fc0aa513b0000088036383f44000a01b8e80014782b000088ab5910001e08041e7000fe480b6a43d28005e0bc2d4001e0801e0b078570801e0800305005ebc80500800f4f000fac80f00800cb50118548042,
  0x81b050004e1f5ee4001608003cb0083b8803208000fb1fd8e48054080af27008a1c806a08016a9069ca8807a080018d082a6c800c080450504616c8076082c4ad0008108044080136d02226880a8080a58500b21880f008370c70000e880221b5f34001a0290800064081e84b0009488036080006d080009d13b1d500fc0887f8b00002481a008005fb2c5a74835a801b600046bdda4c00180617ac001464a494003a01fc98003008999910000488024261d200072192ce400320ca0b8001808006df00236880340b6b80006217b5dc003a0800a39091a28801401eaa0005e08047710085a4803202d8000004d4a8e80060080cab5006b88813202880c00f208c750000a08027a70417b48050080298f01841c80100801c8102904c8024aba7c4001a080092b31fa6080340804df9035328807e0819bdd00078c8050069d4c01ce1e6400001808002b30195708012,
  0xd51f4000407125c003e08405001f808149ef000220817808000c56767d0813e2a8cdc00c00835ab500008480e07d45cc000605fae80010080d88f001d8880504a0d58000a021cb4004e0a2f48005a080100f007a4c80b008001d308002390769fd002232a120001a0801b4f003484806419fbb40026644af800100833e1b0000d8800c0805db9009420808608059e300458c800a08004d5020f40810a0800133080025f026805004e1baab0003601cbac00d84d7a7c03de080044300ac28800a08395630002dc8024d1d5f40078080010f00e7e480060385e0003008000a3080013914b50100240803847001908801456f41000dc040158001808041b7050f58800c59b230005a080a05b00128480d208286b1000438800808000b501c658800c01cf70002808000c7124440800e9cf28c00a008006df0205ec808c0b1bec00100800a8b003804804808328a90003548026,
  0xa3ad4003019fc240016080178d0026708020c5f590001c080061f007e18803c0800025a21d40802c0800dbd012a888040055188000608004cf842bd48054080480b0003cc804a080027700e360808a0f41b400a00802a550d302c80c003642c00380fd39c000449f44c00aa080028735a500802a5d1594004c0802c2301638c800c0800a7b04aa8480a80518c40096080092f0043808068ce1b90013e02638402880809a6100afb481cc080f74f00038480360801e3d0007e0805604e6ec0028080017f09180c803608051a3000678800e031c1c000c0828529000154812017fe04000a1aded0002a08000290a599c8002080341b064948805808017b90769f8800e082285500030480c408010f347ba1c804e05338800420800e7d2916e4808c083002300007c8058023f3400120977e8004e08016071e633c8066080007f08002c505d391006616f7340030080004f08001df28ab2d0008,
  0x8585ad00002c80a82ca874000c08028c1000b44800415d9740018338a3c0020080059909fee480060785500046081aaf700012c8032080008308002f50c8961000a0335f4003e041ab00030082d865000050803c09145b700002880160800d1f1b21248012080062300dbd885460800be1003b4c80086600f4005a08004e1576bf880903fba0800660896cb300001c803a0c13c8005c085ee95000100804e01a59c004c08005e74e354c802c03575c0006080bc03001ad88048080f50b001658800a08012973f83c4806e08003970267c8812c09cb30000408a4c890000488014045460003c2234a8001808001250fd9488028542418001e0800727572d24801a0813b490002d8807e080005304a9d481a20800de500c9d880840802395129d5080c20800e7100103c8396117a00001608012d10068f480a80c0e940042080034794f800800c08000a7080016704c24900c88cb92800b801bac80056,
  0x80337300bfd4802a080121f078640808a08000e30ed07c800a08012df009258807208004cd048ccc815e080159700ddc88168037eb803540800a63cfd18081b605dd9c00fc16aa04002e08000e50288c080780800cf139a8f0802a080107b009054801e1452c000143f7468000623c7a40048080b9990026d48028080477d0068c4800c08001b700971480120800e71002df0804808013af0a16a0800c6ec688001a048184005a08033c10537a0804605dcb4001e200c88000e08384430005bc8060745b1c001c0269c40042080151727f3008072086b5db00002484b60801d3f01ff5080140291b8000a0306e401b60412980012080025719170c801807479c001405a11c00880800fd91f262480aa25104800725ed5fc001208063430003e0807e19ebfc00362221e8001c08003f1018d80801408005110089a8805a060824004e081a0e10016d88006,
  0x803fe90018a8803e2d4dbc0028080170f00102c80da080394d028a6880d2087212500004c811208012410049b080200847c7100029081c005841001dc0cbf7800c00801a6b057aa880b83fceb8006c3ec190001204a22c004408001d3066e0c80820570c0001a04ea24007e04e110001e08be34002a2ba380001c080011503a458802c719a7000284a95e0004205eac4002a080075114a288808c08007db002d70802a0803e11003f7c80220800b99127bd88048b02ae8032432c34001520806f7900fe14825608000b3021b1080ea080009504569c80680c843490000048006083bf170000408046080092f666474806c458d0c001a0a2e06500000880463c26c400380a2034001e31031000280807bf10004e080083a4870000a15cccc000896265c002205d2e800083ca6880006083887b00028c803413e2640008,
  0x6ae77c01ea080cc19005940802008009ef001f00801c080240b00283880140803c5b02e8e08010022980001a08ed91100004c805808003a9c21aec8038165a640022175b7800066021e4005c0804b6d015644807024b58c00620801a8701f180803608039b300b62c80420802d4d075fd081840873855000108801e0f423c015008008230036b48006073e600026082d2c30008a480b41033b40022080103f002fb8803e080080f02af2c80181bba14001808956d10000ec801c080c18100021c853a01ff2000fc081889f0027d8801412b6000040024480003ca5d2d800260800e3b00272c802a080032b025bc88054ac7bc0004226998400b4080cf3b0008ec80be0803f0d00076880c80800d550235b880120c1f94000a080111501c9b0800c027018004a080099b0017e480240801ac90f56fc803a0802291001458802a080808f00621c802601e2780078080026b08003d701b1290010,
  0x8000c108c5e080b408035ef00091880184308180066080558500b5a48152583b2802860801b910180e4806008081190008ac80320801e2b001108803008008f900335880046ae6c00008778a3000120800161047a5c802802631c000e097760001008000c5860a00805004df60001608001cd01eb7c800c0822433000f248062080ba2900a8e8808a080031d00b29c802e08041210364f8800608523c015809f904002808014330de00c814a1aafa802a60801a2f0cc17480567df990004208001cd12d21480120445a800c6080305b068bb4803c10fd9c006c45de5c00a269e038003001f258005a346654006a08003cb005ca080120802d43051b348042080153d053208805c0803d9702b34080580749d0004808000b559a60080320800265082654806c080640101577c803c08004ff0098cc801808265b50000bc801208000891452f8800c0802429002860805808075fb0040b0830e,
  0x1bb0100098080026902e540804603ad04007259085000862e5c4401620806b57015980813e076ffc002a08024f5044f50801c08034af00052880120803853001d048002326f9000220aa5ec000693f30000480a7f700066080074505e404804408007510045ac802e080446500c54083720a097400082af154007202342800300800107429b18801c216a50001408054df0012f8802208074390197c480780fd28400fc21eb4401201000035caf62c8134448784000cd74b9c0006080206500e05080220828ec500015c8026080183b037fa0801c4d0b3800360a5b34013e08006f1008e8080a408003a104bda880ea08230e900013c801e02d21800de6dfb8c0028080032b7aef2c802c02b1bc006003988c000a08018c100a2308126dbc534006c2fc15400da0803aeb025eb8822608000b30800151370e9d000e06df300028,
  0x804e3d01790c80180824b6900120480940545c400320810bb3000f508058080017f1553408018080016f00ce10819a0802abb021e8c849e080629b00242080401fc9e00024081d9cb001938803c0233a0002c1236c800180800e5d458078807e080246709b90c80180802c0f0033648016080003d32358080783c9b700024242688001408006a12d77608028080010f018510802c080a0f30005a881c20804a1d0088648010083590f000294801e13945800320800e870124e4804e08002e349223880284a0d7800420800ce3727884800608090310075a88008080265903e548802e0808357000aa48032d5ed38004c0802c93004470804e162864003208022e1002b10804604c9bc002a2000005d8de30c02a082188f0007a480ce0a958003124722a400a61416300020314a100028080085d0040808048080017b08005ab00fb1100b00814e0d000230802a0649040070080280304107c801208011590129d88024,
  0x3d3e68008e1d894404b8080871f0001b481200800097047284802201b048006c239640003c1bd428005605a1340018081a97b00016c800608023e303cce0800408007ed002ef880063df7940002080090700b3d8800a08000710d8dec803602db880080027f6800820801979000dbc801a080058f240c50802a08047c30491748052080006d08001df1f12690066043e2400500802c23031f34807e93d19000180c3e00000408008ef0259c88018080024b06c58880121b9a2c00a401ba2402681429a4004e0800c11061410805a08000b51117a4825e080004f02d480827208012291456548012081205f00050880040804bd9000ab0802a080e0e3000114801a0803745069988803c080024b04ef708004080113910cfc8804208451e700021c807a042b50001c850ae8004a02a1cc002238f8e0000c080013d00df9880d40752e0000657f784002a78e740008a,
  0x80080500bcf4803208052bb00095880225559cc003608033fd0020288044180000d9ab23082620800d1302b05c8318080031d0341c48002083761b0007b880040807a4b00045080201ec17000180928ce700002080180800119080025100e9910036080406d011b6480340800493005664800e08179b9000400804c0800cf100b2f88032048ab40082080028301ce00803c06784800500801e80054080036d00e8c0804855cd50000413c0f800422fdec4000e0b3eda300000880780a9f6f9000008801c0bf0a0022216152c000208185810000c880304ff7a8001e080146b001534800607e7300004d41bb8002a080416b02b85480a40809d31003c74804c0801de112582c800c4e52ec00080802da104e50c80120815fcb002e28800c0801c4f0441b0801e0805dd7004f4c805a01e0a0000a080003b08000efc367d5002c37def4000a080023b0bb8608062080648500151c802a080008901bcb8809a0e499c0176,
  0x8007610ac5d8807e5a74f40030080253101d36480481743b4005a080166f1e38b881701c22c8008208b5a33000024805408001bb0b6e5c833c1d8224008a0896d49000060802c0858ffd000158802e8e6e0c0038082a677000a0c80227e5988000213d774006c08009f700851c802808003f504ff2c80de080001108002653cb311002ca9bef80058999858004408018d91c5e80802213461c01dc080364f01fbbc800408701d70000cc800808231670001e4813608015d7010b00801a13b07c000c0800727c379f48036204f98000a13bc3c00e608045410081c880640f0c60018e06495401ea0800653003150811025cbd0009a0c94ec030e5558c0003482e0180042314664002002a3dc005aa7eea000040bdfa8001a1f3934001808004cd09bfd4800a100aa0000e08bf7530000ac8006498c58002408c97ab0000508022,
  0x80443b00323480a8080332501d04c80308e6bb40014080044f00703c810009d705f00000c8038bac2b4000a021ed0000e1ecdfc00240805567001b948034256be4003c080013301056c803003f9e40044080030101334c802e08024290074288060b9c6e8005a87882c000873587400820fe5200042080043f0fc7148080080079d4cd8f4801208003fb04e098800a0800053118a64800c4f6d64009c32a9cc00fc080020b131dfc81b80808eaf003c8c84f6030fc0002606e914009007ca0c0016080146b002f88807208194570000cc803e080080f0312b88022080403100087c80500af06c0012032cc0001e26faec000608012c10201c8800a08029d50023c4800e0800107080011b06ed6900880800ef9025ea8802a080778100030c8012080098f7fd340803c080013705bf08803611e26c000884d47400481af6d4002a39ae280006ae74140022,
  0x8037030010f08156080279b00265c81440801fe702b0c4804c19010400126dd700000c04af8800540800b51002dc080324260ec006a08029a703379880120ccfe4005001bb140022080201100de00801a400a2c00a6080887b004f80814429e4b800060804c79000324801408326b700061c801c080673f0017dc80b6024a60005e0840fc00380bc6e6500000480240b737c00d0bc249404ca08000ef101ca880ba0800be1037eec800404e8c40092080089f00dd1880460306240036080103d10ea208074080017b0d5c28801208100a50001e4800a0802653006e40802a29de3400a8084f34b00039c801e0e22600056560e0c00242c3ecc0030180000d598d0c801608000291685a0803e0800b2903e5ac80102d8e14002403ee5c00122d2e9800980800a611171a88060045cb801265542fc04e00226c4001003e3940018,
  0x80031d07c12480100800c890402fc80060819c870000f0806e080599f0016e4803c07f51c00640800b6f031254802c03182c00b20800f3100c588809eca12640078080055100ab7c822660efa0006c0818a870002b88038080ae8f00c4e88006ced6dc001c3d0fec000c0800115080026502ddd5000808006bb5af4048004080009d01bdec80ba03d89000180800eb901e30080ce0805d31015ae48004064eb400f23ef8180072080032b20d10c806aa56fc0003808021730050f080d201f34c00ea080833f0082a88256022a7c012208985801961d3f34002402a2640014044f9c001c1304f4000c08000bf07c7648060022d1c0030082cb9700006c8042059208004a0c01b4b000004800a0800d1301afd0800e0a9c1c000c524f14001008145630025bc80ea0804061057948801ec9ba8400fe08210a100007081081acbc00246080e183002b4c8162,
  0x800a1f09865c801608068bd000e40802a080166d00a58480260947f77000020807808096fd0005b08082080038b01fa648026705da002d4081b3e9001b1880140bf0300018080115f00152080460802383001efc80389445040028080010d087534801208003d11b15f0806608050d50028d48032081522d0002c0804659541c015c08043930049bc802008127610000c4805e081373500018080320819b7d0008148010b12f1c00140801c3300434c80060485f80048080b41300206880940800053668370805a02916c0018080a98b00023480f846261c00ee08000b30758a0803627e6f400120807e550009308050080098fa92df08034066e5801463cab0400fc08002dd08005f3007fc50378081531d0036ec80120800f0b0324d0802e0800e7132fc0480420ec8b0003008021f10015f080c814fc6000a60843651000054801a080004977e8e0808208013871c43dc80120800115027648802a081c303000474800e09ee280036,
  0x953588004208052430011bc800401b03c00383246dc003613d92000d2341b0c000654da3000042b13b8004208005bf03906c800c0800b510174cc80c608000a302e680800e033b5c00283380dc00f00801619013fbc80a40406240390136dfc002a080025901efb8800aa5d71c0006449388002a0a100400300800b9375b8bc801e080163d00256880180962211000018804e080022d00bc34806e0803f0d018ec0805208003fb00d44c8300080156b003e948002666578000a3db084005c21e2840018052c6c000a08053b90031688032077624004205af200046136e0c0056021098000437e2a000600f366000f0033cc0000c6e2a8802f60253b40052080635f004b18805051c698002808009a9001a88802a305a3c001e0800a7500b1d88014080685900049080240801147004948801e,
  0x362e8001a0ccdfc00725c1100022eda85f40016068868003e2439dc001008009d9418df4806608008bd00219080060381840006080e9d70008b8801203acec003c1c7c0400064b39f0000c06ad88008008005656ca2b880480800a7b1ef398800a080011502d38480180805093004d4c803c0800425008a2481b807d3cc036003a45c003c82dc84001808004a3003524802e08d1f4d000018801a0802f7d07c51c800a080001f080025f4e5af1001a6667640016080023b986e5080300766b0001e09ed5400360824b800321910140300080891100059c806a04b5d000368d1f14007a7adb30001808045f50005c08010051f60001e080013300c0fc808a08000950800097019111002408032f3002cb8806802de78004c08005090df1a080ba080926b003384809c019e2400c056171400ec02f39c017208003f5409e788038,
  0x13c1a8000a1d68d4003e08054b3008128801c08004c1003a20804e081187f000ad4805403ddf400200802bf307e38c803a0fbc880020055b8800180805a110002c8808408012fd012a70807c0492d8013408a49870000d080101e4c5000202d34300090b262d0015408b893700001880ea0543cc0038c9c1dc001c112194000c08084af0103bc80b0080019908001cf0443a5003002557c00b408025bd005b3c824a0b500800960800443d3e114805431281c01ee0800bf520e5388028081d449001b18803e080091d0d241c803614a130000c051f68003608018d9014f9c802204f368001801e6480038aef698004809f99800124e77d4000498e2cc009e0803cf1000af080660801c1900165481a408132ad00010c80c408002596364448042081de4b001110800608000c7879f9c8078067df400f00fd58400da48a5e00004,
  0x802c41002b0c80b80813bb300024c80300801a89002cdc806038273400b00816a6b00077c800681d0a8008e07154401c8081a2bd000594800c041064002c080085f04897480900802051013d3c80841dbfb40034038934005c1ef2cc00105b118400de0801b470b3328805010001512e63e8801008006d3002b68801e0803e2902451c808c080071f1c09f4804808005c9002c9c803c0b174c0066080c829005f90810208033d302dadc816c0d81a400e40800b7b00645c80b60800aab005ce0802e21cec40008080f01700019c8018123d1c001c080326b004344803056e434006809178400240803749006b2c804c467b2c00060e4cf0003208007db003afc80120810ad700350880c00800b1b019ca8807808011fb07fcd880580809469008e38807e0eddd4004a081b2710013e881cc08066310003608140080033d00632080d861547003a00800049080074f0396f1000c050ce80038,
  0x800c5f0a9228801c080d577005be0803022a580000c080195b038478808cc9a81003dc0803ff103f52880f0083b7830000a88054080440b02289080201ce9b0000608e5940054079984004608001df0606f080260854acf0000a480120800ffb4ee62080704d0f4000ce0802239046aa4817e0807415000f78800ea1f74400e208005b35595d88002049eac005808002870088a48026118658002e0ab80400060ce220005c0801acf0055d8804219a3b4002a0804c790145f0813801c060013209ec2c0262080064d66eb68805486661000322005b4005207c9f800380800071080013d395fa90034083b50002a549f6c004a0819f3f0003c8805e080be6f001f8c815e0802405129650804e0498f400040800607002f7c802608000df02a6a0803003ca00003a52026c002a080015b00e8f880f239c76c0010080061f0063fc800e08009230032488102,
  0x81190b0000f4801e684380023408008db1177488024ccfcb0007605052c003c080357100171c800c25c92c001e6898380008082355b000508801043750800ea39c29402240addf402981aa09c01501a81dc002a0284b800380b3e2800600810f51000148802803466800260800bfb050d64804c0296dc0092c18a6000309a1e4000b44f74e80012aa4cf4007c0804283004c5c800e08006790142a0808208023bf03a6bc80360845a25000090800219937c002419fdd4007c1231a40060080766f000fb480a208d420300001882060f2e0400e80801b3101478481be081f901000ad0817e0bc91c017008001a300b3148046080e789001938800c0800af113ad3080320807bd3007a6c805a080149f04e9f8803a793fbc00860802cff0479088048080015100e73880180802f5101e6c8800a08025cd00b514805408009ef0404648032,
  0xd7b2c000808007c300d2a48004080180700810c801e058c0800801ed7c8001815b9c801a80800905115b78803c05a540002c08005030a5ea8802e08107db001e6c80020802e3300be2880640800083698340803008006b901d8e08084080497301f3388080080028d068af884f61102d40048202ca4001e02d1e0002a080044f005ed480440e1884005a023a50005a080c8e70003ac8048080a9a3001ea480069b4bc0006008387bf000100801208005db014734807002c3f400300800a678a525c808a0800283008fe880cc080059f014b5080420803c5301e3fc80680202dc00402a99e4003e08006cd00eba08046080110b0078b48140082071d00010480f401ef840026080183701e3a080829af3a400ba0801faf04a1d88248082247b0005a880480cdf4800460804c0f000d448012080010d01075880021072c4001e215788001c0801723007aa0802608002390146cc80cc,
  0x1acba0006608034ff019ab480f408022e5001104808c080af4f000644824a0800067038b8080360a004fb00000c80620801475001790809c080045500b73883180806ee901dc18811a0666c4002834da6c00080865cff0000dc80400800bb70ac9d48042082b23b0002d080080800a13005bc0800aaa880c0042022608001808015bb00a878801a037e44001c08008f501e39c8042080007106a998803c1e3c900042080012508002f5011d2500c20de42800b80800137080013d08224900c808e8acf000068823808022db001c98800229283400061063e80022624c0c00a208003a100f900800e5251c400283646a40050028b8c025801af2402a0080a691002a94801e080036d0221c880220815b8900015c8006352938001e08005a700396c802a0802ce1001458800c080546b000450809c14e128003c08003f5190aa0800240c9cc006a0394c80036020e8c0020121d740088,
  0x753264053a02d4b0000ebf348c009c08295210006f48004d1b164000e1b5248007e080010f0800119015f8d00942b6eb4003e01e148002e0802b7b02574c805408639f1000024803c0801c2700af2c80420255a80008080004708000530beb590010252d68000808030a90004e88012080d397003ee4800c0c181c30000048006081ac95000bb0809c0813db3001f88803c0800493009c80803001b3e0002a07638400105b7fac000e12c2f0000a0800337033bdc806e625760004008001b101bde0805c1bd16803fa08004cd00759c802cd4246c005a080160f008398802a0801e950052fc807e08001a5c44de880460800e7d5433b4812c0800e6b0230dc8156080f45500013880120809a5500981c8050080127900c04480720800943010de0801c08bfa6b000048801a080038f01015480245a5d74000663a42000480800e3b4f8d70803a05508c000c399d5c0024085f91b00015c806e,
  0x800683002c7080480800a7f0032a0801e0800239012174800c080907300de848026080003b080006d99a341006401ace80036080075101b9fc803808033cb00071c8048080118307ecec805208001670fa518802c0800eed004a308010080075744a6308050080a6990004d08076048f54007408005570029b4801008005bf8b8dbc802c0800eb700ddec80360aa3b93000008807808008f910ed8883de33af9401d204cf3800380812ac10003c880ee08013191c3c2c809e08000df0f85c0803c080052f2d0b68803614843c006a0800515031f3880081fbf38005208001b701e294802a0800649003180801a08070ed000254802e08009890bcc108080080082979c2108034183c1800061312bc0086080e4a9003af081120560dc011085f3f4003003fcec00340707c400020811da10009e08052080031301f5b4804418295c001c0804f4900ae9c80660800a31001ad0801a08003c7009afc803c04835c009a9b78700186,
  0x800049080035515228d005a7c7dd80054080033d0867f0800e0801871003f94801008000c708000fb051c25002408011a700585c802608042d3002380801808192af0018d080249239f800a608004450168fc806208002e3056ac8817408010f31a069082580f062001e608006414e61b480120800fe90d98708004081f9d30000a8801e2dd44c006208003f5083f1880580800e710022f88032040b040006080160700e06880400803379090e88801e0801d3f00caa481040418e40016045a3800180577c8009c08001f7007170801808025930033c0804a3666ac00161077000030b51a60000c0800d0f00a0c880720801ad7013c4480c2c4976003062e55bc003408068170023c480140812a73000374800a29721000726f2f64001808161050000fc806072f0fc000208006a10033688012080c18d00829480161c96980036027cb402840800aed4d9c2c809a037560009c6d7718003c,
  0x358140098080808f0001f4812a0803e33001e4880208085b800220ac95c007414b50400161ce9600092080048b01eb8c806a0800cb304dd1880060800c2f180dbc806c08055670020f4800c080323500567c801e8fbfb0008a0802fdd007c44800255d7c80012057ed4005208008bf2cfd308030040770001408125db000238809c08006110106f081080b2a80000c24cd18008e0800f4d009f3c809e054dd00124080042705a1c880e61d5cb4000a11eff8002408055fd0022e080420805e1b00066c805408003cb1c6224802408023f9004734801e08008f93ddc108072080205f022b6c801a0861c1900005880580819f7b00010883fe080098505dd4c8054082782700007c806003845c0006089342500002880340810a4b0005708038372fe0000a02274c002c080025100a6b4806a087f51f00006081320801327011c1c813408001070118ac801c3bb44c00020cb2180076,
  0x8000a301d520801805c19000b035b7f0005a0888ac50000bc80040b50ec00f208018e50398f0800408001e70d9d888014081348100034080300816763000220806c0c9fb8001608c175d00002480320ef848001e4552fc002411c864002403f184000a930498000e08ed2c000405ac840008080314500085c801c0973e97000024800208015c100d778802a06b54c000c08047b1029f14808a080050b129ae8848a2d95dc01a00800f2500107c809a131ee00006080fa130003fc801e02a7380012080146b0016ec8084080014b0e98a480305a3f6c006e080615b004bb08006080a0d90077bc802208003df048d2080c8a8e45000180801675058ea0802a0278d400060800427a91500805412c5d8006c04868000c00810ab9000200803a0802fcf035fdc812c082310d00009c82b4080374f00c01480300809b2f007154802e0297f0000e080b43d000844813c,
  0x801d6900e55c809208000d3052570814abee584005408009d90c995c8058035bec000e0271e800b22bdc1c004408003350086ec80280800de73e47d4801e08001e755d2508020080669701f2d080120800d7931b17c8036080015d0943c0800a0322ec001e08079d5000270806202c2dc005208000953e76d8807e08000b5080010f02259d0140024bbc02da080009d080015d0d0279000cbd93c0001413ca98007608043f1006cfc80303258cc002a080004f2db298804a0801ec5016d84805820049c00f60331380108080014b089b3880200841e9d00008880249afab000480bd76000ba26e84c00240e326c0004089c7c007a030e080046112e8400d4081b9d700137c80660808ec70043e88028080081515d4b880300497b800205abdb8001808005cf9bc408800a3f714c01b008001a308001f705f1cd02d828ec5c005210ab80001818b5b00258,
  0x202380000e08a41a700004c800a080ffef00015080140a8bb0f00000880180800b1b0072288034080002f0800065b586f100360415440080b6c19400be023c8800b00802a4f0055188118147ac800f02083f8051070ba0800420817ffb0000b48026187138000c08000e911bf708022082d3d70000848006080011516bde080024bb86c001005e98c001e08016070fa3808024074cb8005608009a90db31c803c0800581c498ac800c0807e2b000fec809416f8b4000808097b700146c801e080cbe90004188024036940001ecca93c00184a0df4024a100005302e5c080144750d8001287b72c00d008000c70131dc800c080022dc4e8c4823a080013d30eda88332080474d000c1c805a0800101156e90801e08055b70016948016080080501a2f88030028c080008080a3e700e648806001f348004ebb747c00100800265080032902c905000c080189d0042cc800e079a48003a,
  0x78367800020833acd0008fc8028067d7c0030a3878c003c080bc230001d480060800265006f30803801c8e0004e080673f01df44807e0800061502348804e0800c9500d36c81fc2cc61c01f808004eb0ab90c80d20e2320008c040bf8005a0870b7d00004480820800aa91d0df0800e31f43c005a34bdc0000a08001cf03101480540721740020066c8c002405bb44008a1e9fe800fc0800805014f50806605d0c4000c080049d00605c800a0800a61001cc88014080015100c290801e08000c108001070252f5002408029ab00cf1c8016080002b1417e0805a08064c900032480020800a6300e5e88010080141b0013388002080036d2b07fc802a492290008a75e71c001c080993d00f5648140080001d08000a70b296d050a080134f04e7f080fc0ccc08001e258ecc00100a5234001889fd0c000c080357700c7d4800e029008000a3d1394002a05faf00078,
  0x83bf57000158803c1ccc000010b900a0006232a43c0054092d8c00480807d5901333c80760800b3f0051d880240a69b00096092ff1900000c802c45904c0006087da0b000160804008014bd0038a0801e01e2040002080033d139d6080ba26bccc007808034d304d47c81c60809a8b00a650808c080293f00eb48800401d0d0003208168df0001fc8046076fe0001443b7d80054031e100046204a1400f0047ea401a615dd9801cc029dc000380834159000050809008005cf00ee108064080e68001a0800d0f096d0c80580808b5d000354805408b13fd00002480200399bc00120a8c0800463ec34c036edcc2b000040800029080017f0aa179002601f6c4001e4b1000001e0800241080025907357d001e0a6cf1d000008800a18a02c001a08003550686c080820800e6b0010bc805008038dd0014cc806a08007e1004758815c03e2500024,
  0x10b0a800020800c83017164801c080057700648c806c02b20c0054080001d08000c516ac350030080094f00f384801804c9a4010a0963d4b000028802a0801f750d19cc803c1bd36c008a0801c3d00089880760801bc509a5fc805a4b56e8018c0808f990024f0833e01c3e4022c0800761b818d4800c08002d7080037700e9950014037acc01060800347080049d0050d1004e08000e300fef480560801cb7007778801ed92c440072264a48002411296000040843d810000488024082b9370001b0800c08004cd17d6a8800808000df08007b50128f900b49ef240005208000e91f2da4801408183250013c4803009d8bc000c09d0509000014808208002b30223f8800e1bcdcc006c72620c011408326cf0009048006080099b34b5908036081353100011c8040cdd90400da080134519b3b08118080085905cd00826a2f3db40306083ac25000060803811b5100034080e25b0037c88002082027500007c806405b4ac0002,
  0x8038570095c480a80800e9b00221480560803a67026a8082040802029016558838e08011a501548c804e226a40002008000a3067e8080480812f790002f08028080008901a6a0807a02d374000408006830fbfac801e0fe5c800240800293097da08030080020b268140803808010c90026b0807c080ae13007038805a0994e13000024801a6ba1d00088080015da08ba08132080496d02d924800812a21c00342038d4003202de6000c60802a6b09ccc48006039368002808007c95a2ec88032021e3c001e9692080024080366b0046f080460a4c0400208bf1540048080060d00632c832a0ea3e004860806ffd0027d4804c0a1e4400060a1a3000300806f3d017af08014096db8003a972e94000208000ad077110801c27715800261fc9c400423748880006bd8fbc004008002b3009804801208006d3db8c2880741c439000280800db7001800800c,
  0x3167c0018a2a294001808000f13d5e0c801608029d7000a3880180f41580060080042d0ead3880540a12e000cc0789180396080536301f11c8446455390000a0ea3240078080291101a13c80328acae80010080013dc69648804e11e56c0074080c0650093c4801e08028810132f8802408000fb111980801c080821f000eb88002044b24003c269bfc001c01fadc004a08009c7002600805a082751d000254801008003770800557009fcd000e02171000584a0e20000e083d0af0004dc805e08475870000a880380bae1800282c821800147578a0003008000b5030ec0808808129c70001b0803eb4823c00303805e4001e080582d004118800a08000f1080024102e71d0002140000002866201000180800599002880809e0537bc0066080009d33ea6880be08004c12d4314805a080d7bd000e5880ae97769400020810499000578810e4e34dc0028,
  0x39cbfc00b414a11c002838775c002a0bbc38004e0aa2140002080044f8129c880041181d00012080029300c00c805c0b0c8c003a1855e0004e1fa4b401a402fa6c00a41ea144006069f49c002a0815dd9002aa0804208006ad0800ec802a080127d25ca38803c2715500034080202700073880b608018eb001ebc800a0856195000048805008121b70030b88022080b99900090c805ab3aff0001e0807e9100033c8050a2b98400100f48cc041406cbdc005408002330067a48030081e34005014a6a4000c0484b4000c15810400400802ec10330e4805c080bb27000e9c81120b3958007e080321700056480bc6121fc01120838d9d000360809e080062fa93f6c806c022f9400f6088ec9f0000e0800608435b90001f480160802d490011b8804208001992d06248018080240501acc4801a08001250123808048080474b016a308036,
  0xa747c00e80a6f8c00240800a63b7f03c804a0227c8001008008157cf06880320804c1500bc3c804c48b9dc004a03f2a8005a18a3b4007e08223870001488010026d18008ab48acc005601f168050a0cbe4ef0000048178086289300003c8008080818900527c80040d362c000c0800acf00525c801e080059f02611880a83c9f7800240c1aa00066ae27fc00501a11340004080892d0100ec80180826ecd000084802a082e177000258802a277bb400e6041198000c0822b2b00007080180805dd301be80800a098f58900000c80060800eb1016860803c08000250800239082969000e0800313019db4802e08008414bcbd080127c08cc001e08020ff10acd0803ec608ec0072450310001680730c00721b50a00186080a28b0006e480c80800a7b1aef7c814806f51c003e02ea48001208103c3001a0c800a4890c00062ad3554042c,
  0x538c00070c8c46000360805d47000d74804808003f5014244801ecf7b78006e0801147004bdc80540833e5d00004c82ce027ca80242468b2402e602cce8001e080bf8d0056dc800c0800f5b007adc804208001df0800259054ba100506b4040000c0231880042027c8c002a0821965001310804608000fb2f862c8020092250700001c801003b3c4002a035f70000c319338000201cc7c00e2080413b000a508008080c0050001a0801608005510503348062a8ab50000c0806a07008368805205ea7c005008016a9000fc4809cbe865c0060348cc400825a44b8002408038cf001b30807a22f08405a002af8c00060369d000042964780014089d223000020801c031b78008404572000240808eeb0036a880426c2fc400720802d4d04059080060801c1900096c80420804043009ba0803c01b288002683f0140084,
  0x431a740064080886700bdb480cc6d754403d40346c4024a2504d000180800751c99f60803808ea1f3000070800608009a300bd748004080049d0031bc80380801a03000c4480720801a21008348803c080046911c090809631124c0058143bd40008036d6c001e0804d830005c8803a126d74001a0800ec3004000806408006d902fb3880260800269009cac801e080074b318910801c75e658003008011a503eef8800e5278240028081195300027c80021dbbe800242454a000223525cc000e0593000010077ca000440800fb30051e880104c1d48007a0c8f3c07da907bd0009a0810399001074801202de580006080156b005f4c801a080110b05fba8801c080010f05c040801e8b3ca4003c09b2a400080800527b16f5c803008013690a3cfc8010089211f0000848006080a5a9006090800806a160000c0e1b68004e1666940036,
  0x800025091b00803603a98c0024082123f00158480360ac56000061a19fc003003621c00122d8f70002ab7a01400080acb5c0066080215900a520804c0833fbb000378805451d3e000920a6fe400400be65c003c08004d50034d4806693562800960801dc50940bc806c567c840014063ecc000a080467b00a6c88012080025706eb2c8012080121d1616d0805408016db19bdc8852a080193100542c8120080021d02cc5c80ba4534c0007808003a10e711080be2d975c00029fddf000040819907000678801ea2fce4008a39a7e8000c0e76600042b05194000e1378c0003608253db0000d480185bcbf40012080f859000280806408005f3003048804e19f4940018023acc003c024114001a0811f2d004ac0808e739efc000c08092a100324c804e080a187009150801201bc0c00aa08011830024c88006,
  0x42b838004808025bd0006a8836e034ce4000608004490173b08006120dc4002e080047f008688803c177c3000ea03c11402ba237ba80148080065307eb5880720809c650013d4800e2be1b8003c080078b0d10c08004080006d3ef77880200800035080033d07728900d00813a990001388060080024b080038b027be9000208c954b000014808a080089b06a880800601c2940004080335b060864803e1510d0000c042de800120801d0915df24800c27e0cc00280800449067b54807e082e4cb000150801e1da0e4000c0809c010001a48026b62870001801bb8000c008041f9001700801cae6c7801dc33313003605af4f0001e08001bb095eb4806c30fd04003c080876b000604803a080011500dd10801a080880300a2dc812608001757775b08084ac1ea800662b4c54003a255eb800620800409007d54800c036b14006c2dcb54002e08004e11b84a8803c,
  0x8001a54caad080be63aaf400060804d2f0008b88060080e1ef00025883062080740012aa2488003204f654005a08006f7004a2080340e6fe8001a03ccbc000a080042d026250801e0801951066e7c823a08010b116cb008108080164f12c8d08086555854004606f7c8001e08016a903954c8036028bf00006080c42d00050480020910a000120843fe500007c807208001a308002d7066ba90042080036d0468a48006039568000408000b5025b0080ce63c23c006008007eb0032b4805211ac00002402d498013a12d91c0198c2a074023827329400fc08001af46bcfc80b608012c1070040800c02121800120800653004edc801c082353d0001a4806208038c5031508802a0823c5700008c80b402894c005401a0bc004c0820c710000b480360800463008ee0800808001f70e041080660351bc000a093d1dd000030801e0808335000a74801e06d24800a8,
  0x4c815c00300bee9c00de080006d0266b8802071d30801a81de518001a6d4a2c00b201c2c00080080023308003e50238c1000408004693f54d8801a080ec4d0021ac80520937e00146080041b00fa5480d201dbd000e80809dc30088e080aa08006411c14ac800a08002e315f5b88026080062b02203480420800e87005e78800a0340d4001e080006127c9a8803008001850118f880620800a99019064804e082306b000968809a0800989411bc480920800599003c40801602466c00667488d8000c08002ef019e908036026b2c00420800f291fa940803008bd93b000060816a0806607000d0482e208356e90000b880480804cfd0027c8800406f2d00002084eb7d000154800a08010fd171588800c0801039001200803208013df00102480280917d1f000024802408239d70001448014080023300c12480b8083307d00009c8066080031d351960801408f9d8008226868c00080800017080013d0b6ccd0066080a111005f188054,
  0x800833189900803208179f500100c8006262e70006604935400160800e57005dd8802608000fb012ebc800a080026b16c128800e080102b00191c810e10250000644ac1d8012008000a7017cb8819a01dd04002e0800cc7037bd8801e08004093a25f480029797f8003416fd400080080007f08000a72f0bc1005402229802042c0c90008a88602401c202e558009c05fa40005e08001753dd7e480540334ec005cb4e5ac004c7f4004002a080e449000af8801a08000e501ffac802e08000c502350880421f0be4007a08005171eb35080ba081b3830000d48096a3e9d0003c080ae590005188004097050002a0800f4d028ca480720809a4f0034c8807e1fe8dc001208019db017fb880c0032ec8001208083e700141c80da146360001c0800115653bf880b40800b29010440800c080024b3cd9f8801808ea280024080083f00a41080c2300c2c0094,
  0x80034700724880ba219474034412ca64001c0800851001c14806605abb8002c02dbb0000408022a3000af880322f94340018080165510b844800a0e47e0000c15d7e80080080014b08002f50137f900460800c6d0019d480dab49448001c080163302eb9080d208000650305f4800e1cf5d002a605c8dc00822d1a40005a080023b00ec04801e080032b856dd08020081830b000890800a0851a3300024c8084080016100dc448036081876f000a0880c29b85a400100cce7c005c0909da5000014801208019b5000928801609dddc0050078ba40036094fdfb0000108018029ba0002a1d043403ba29a4a801e4080dfc3000270803c08041bf016068809c2dcf6000420800355028c4480780803040062080663b00c62880a60800cb3006aec8078081c93100150c80361e48000018080060d0032d080620ff3d4003c08f674003008001bb0bb6c4809a,
  0x8009238b0d3c805e08045310142c880060802ff5000534803c08000ad0802a480360801529021ac88084080075500cc90807e0800265006234809699e6e800c208002f900820c802e080050900f168803e080319f006a3c800a15e17800926332e400240c488c053a091675900003882040385f0002a08001b10276dc801e0800d01003020805e081013b00015c8018a9440c00240803b71000ad4801202bd28003e080230b002aec803a080d2170009a8802a16158c00cc080038b029de4806652d0a0003208011450ccf74801c08001cf01247480020802eeb0a21c0808408032ad0751d880d0080a74d002508809e0800053546a34800c045ed400520809d3d000ae08012b258f400962f37300008ad054001560800337080035901ad75003a08003ad08005170065a100660830cd1000924801e4965d8002c080147513ef40800a080267b007fec8054082830d000aa4801a0acbb0004608dd4e900005480620800125080038b02d101004c,
  0x80098f147eb884567e66fc004403e35c001803bdec000c08023ad0374fc801208031c7012b78800c09665d7000020804e083d6550000d4805808901f700012c807a053d200016080015d00a314801a0e18c00016a363ec002404a61c00ce1f5230001c705bb800ce055aa4007c0802bfd0041048056023d38000404f0500042080181d17736c80501a5b2c00180652cc017a08028bb002a5880ae1eea14007c086194b0000cc803601b078005604e3ac010e080009701bbe0827601a7a400c008011e700cecc8054080222b008b3480048e9cbc00321dbba000e208001bb00bb2c80320801ff3000f08801e1a3014002208018c1001cc8805402aed000020805bfd00069480401425cc002a0800071080010d0ba6a9000c35be600048080044f4858b080b408005c9006c78803c0824f3d0001b0801808000b3080011501aa01006008003cb09e940800e,
  0x2500bc00020800305004bb080480800b570070608090080018d2a1a00805a080158f00496c809a2768280002acb4540036080039701b518808e080002b080004737e3e500362020e0003030c24000149cf2a8006a080698300248480a2026e8001260801a2f0756548008bb98a4004c0b1084000208009d901f1a88058092d180068081979b0001a88010055ff800140249400018ae63d000660488fc03667cd8d80298071f88001408018850099a0800c08008532556e8800437608000863bb2a4004605c688004808062a500151880020806d0d0028c480242f7b5c0082250e78000e01a344003a081dc0b00007880180802d1d000f18804208153550006cc805008009050086ec80b20c2dc0004208001d30373748056369c50004607e6e4006e0805fd5001a6880220283a400320809f610005808060080010d045ec08154,
  0x7cf398003c0802e5700117080fe0f3dac010608033c101024880440b2f00008405b838000c0801dd705ce60804c090f9f1000018801e32d204001e1249b000420800905077f948012435d98004208009a9002de48020080e377002b3480580800511008574800c10cee40098080a35500a2a480b252b8b8000e080030556ed24812a2cee18028a08008a500337480dc03509400020800923058178801c258ab0004408001cd0156f8805e08a68df00009c803808001c100fd84832e08000350dfc80800609da1c002608000c1080013319f92900340567c0000208003a10063a480dc1720440008080025702542c80f409d734002c8357a4007e0a3118005a080240504ee74805e12b208003604002c00300808e7f0003fc81a4afbaa402de0c74c8002208000c7015024c0020805999000550805e0533dc001e0808ab5002f2880080802c090005a8803a,
  0x80594b002570800cb8a49800f0080035f04940880180805d79002038806008027770011a8805e080005308006f703b37d032a1156c8003201fc3c00040800c9d0ec33480b60a01e0008a1eb94401000e22cc00860801faf00404080e2080079d2eaab4800e0808eaf000b60800c095f3800de0de2e400dc08004a300b3f4802407f20c000e08c8c77000070803c1e55a800100805c0b01cc38805c08001a300cda08036025b040028080003d04b98480068ae14801ee0801a23022ba480c408001f73dd934815c0800d3d00b10c810a080685701f19880b80410e800f20800dc76b524c8034dcf5e40096318cc0000c2cf5f80056d70dac000402bcec00680808441001c24804c0800d8100870c80cc08006b925406480920801091080dd0801808152050000e080ae03c67400a208018fd006580806008077b301a54080e40da39800ccb7c7a00034080004908001250c54790078,
  0x800359933474801809940c5000024800816ebd400244a7164002a027da8000a080006b1338b4803e0801c8d1d26e880640805fcf019e308500dbcdd00174080143301256880b203ef04001208000b508004070594c1001e0808ac10003fc80300570fc002c05344c001e0805ddd000710801c0800277977c288032029054000410ccbc001e021d5000a4094918004c01ef9000180811d530002a0804808009491592d080aa4d17b4001e08079af0050008054080321d015ef880400800067024f48803808b018b0000388072be00fc000a1420b0002c5aea58001c057c6000e4042b28021c080cee70052e0848055dca0003c0800095080015102e9c900860314b40028080142f02e05c80381168f4000c080ee6300038c801c0800a61014c1c80260ce300000ab96b740072080029501cf08809ccbae7000240800dbd00d3f8801a08004e108007f70033050012,
  0x20190001a08426b50002bc80364a8a50004e0804261000a4c801208001d305b4f0803c15ffb8002208001cd0236dc80260969580096080565d0088b480160804b6d000810812c90adb8017cb1a540038e52ee0400387eb06c0030166ae4006a080059f005400806208014210037ac81a2080b21f000ac8801e175c140030080232f000edc807a0825817000488802840ff38001815df6800121538c40026089ad4b00002880128d682c00e208e3b00008086c60d000080803c0805b670004288030080060d2ff87880d0080045d04444880e62f5eec01568c4dd000c008275d5000bf080be08006cd8171c480080800fb344ce4c809608011394c691881fe0902edb000014801240af7800400800fd13818b8804806c3480024aff3200072080a3970005ac800629a630005a31520400780801567019dac80140542cc004008284ef0003548060,
  0x80486b004f2c83326281a80046177ec400c605490000320381ac004c116424000e099e3800240803b5903d460801c03bb98001a088c6c004208003d1058c9080761a9bd4001474d3f4004c45231c002431af9401dc290cd401f60800d81267918804e0808d4100a71c8008087a0b9000164802e0800209a2b310801808006fb0107a0801e6324cc000208001330800139176921000a08003b90e4d2c802001d4dc0024082e37f0001848232080033b081060803608000e963e1fc804e080b0ed009ac8812e08064090006dc8006183fd000f00811237000eb080780901a0002a08057d100158c801c0807393011bd48020b7c49400640825fc0092080044900d258841e080042500bd3c802408090430011ac805408000d3015fb4801208005c900f618800e084689100032c80180800b6502257c8034080020900d7dc806614bbd80042080177b000ffc800608133bd001f08803c,
  0xc73c280094080648500108080500709a0008851fb1001ce01b06c000e0800b1b0121b880820824f070000fc8006038fb8003608000d308003ad013885000ec45c80000a0898f2d000054805608044450005c0807e7eb42c002a07e2f000782ca980000a080044302d4148042080006d14d378800ca2c15000e66f07ac01126223e003b63d5364006a08007f7001c2080260802263003ac4801e02a398002a080178d002b0c80340433ec006e080116f276580804e8b0f9c000a08019450057308186080572302259c80ae081df990008588108029898002a1197fc002a376e90006008001373a5b70801a11ca44007e12b240005231443c00069b63d0003e08237890000dc803c080587b0020448018a39fcc0058080179f003abc80ce08016192ba1a0803c09328ef000038800c08012d10018b0802810a7c0007a100002b75f08c8028,
  0x8008151ad7c48028085c411000054802a08268ab001068803002a2e8005408001510ad4908030c48c900138d87740015e08078dd01a17480160800b8d002358807408000350800167479d71005e0436ec0012080049335217080380201a0002e1790f40026080050b0086f88010080016f942f488054021f90006207996403d8080e2570025ac808208001c900e0b8801e039414001e080004f0800137bdb7c1000eba7a24006098b3c4002e0800b5d0d49b880500809c6500c5088156080954002803d62c000c0853cb3000054800e09ae3800fa080002906aefc80240801fe102e6148012080011906db4880140807ded003d3080100806e0300051080324f1084017834bc54000608001250138308012067434006e057eb000280fefa0003c1cb0a8001a080760f00310c805401cb9400dcbdb61c039e080009d0595288040080415901cb488032082a33b0003448006,
  0x8b75c00540800b5100190c801208003ad007be8809a08053470016ec807208d40fb000030801a06649c0064081ef0d0000cc8014470d7c01b4080040704d9f48014080008908001a301d77d000a84a3c800724c77e400683e59fc0048080738d000514801e0b60a8007008004bd48e868809c021a50005c027bc800a80801105016b3884000842580008225e980004080015d2ead30801e08119a700042c803c086947300018c805008011e700e2c480cc01dd7400f60802e2d005ba8807c080094f1cc1a080600289e0000e02e8a400340800095026bec800c132e34001e089810d000108800808065ad000578802a151e14006c01a89c00902a51ec027608001fd00d040800a080020908973c802410557c045809d78401741712b40064080097703a164801a08004810072b0801608000b308001c91384bd0008080a2310032b48030ccb5f400160e81e80026,
  0x800925177a3080106218d00044081ec070009c8802e0813fcd0008f4802401c674009608039eb0006188068080c103000478803a080058101b294800c08017bf09a11c80b434bb6401980522fc0002084f5bb0002c080180800313062bd0805a08bd74300004480245032ac00041d805c0068022c4c005814319c02480623b4005a5fece8012a71313c007e08051790003d8812c080a97f0071a0803e34f7ec00340804ed701038c80500829ef30001fc807008023ef07e45c80380806809000eec8046080002f08000a30821410020080264b001c0080582c8ad0003e08ecbcf00004480108f922c005ccd03ac005a08133d30004d880de080a05b000bd4802e1a3190006808000f1093fa08024080049d234478804c0829b6300048082a6072804019aa8dd00007e50c174008e080008302c718804808044bd0005b880960802f0500168c8062080c5410003988052080108503990c8038,
  0x8001a503b13c80021967f0005a0819d2100034c800c64994c000a080079f009810801401acd800d20800c7703deac8028c565a4007e0807243002d78800808346670001288082080721100c1448042147ba0011c488828009c170bf000360801bc5027964805e27934800620801f67070e2c823a08004690f27b0835a0832e4002408008cb04e92c805e08017a5186d68811a080036d00bc3480780afe9c003c080009d031bb4801802280c00082425c40016061ef0001e060c6c00360808cad00163880780a9cf80014bf3ff00022d844f4000c495fcc00180aa304002a08000fb08002bd0310b1001e080003d080017590c75d00260802a010ab098802459a520005e080011b64bbac802c09bc74001c081227500021c801208349af0006308020080024b07e4f080be3ad3c4002a080009d061320801a0845fc005402ee9400160801c4b0d2f488014,
  0x8a76cc005202bb780098880538001008003730dcfc880b61a9e34004e1000029aa6360800c080b91d000178804e0801f51002d1480ae41ca1000100800061080015b02e77100c00805bf100117080240f7a880002022fc4002230072001e61e657c01f80867bcd0000fc82760c6f7800140800989008f9080120580b400760800a810331808090a7f0a0003233b7bc005a21d2b8005a080afbb009db480240800cb500d084801c080146f08a59480140874609000094804c4c0cec0060089754100003c8008080107b009a94801e04ef68000c1d501000720804cf300098c8024080161b19d23c802a080e9d700589080340800e7d0378788012080446f00045c805c081cc81000674807c080112d3dcac4823c080085307ec3480580681e4000208c8fc50000288028080006b1d7e2880680c660802f40802eb70062c080e840b7b0005a18714c00de0800071080012528ad010006,
  0x136d70000c08029ed000738801a080322904715c8004023d9c001e40f50000c00803c01000a80801e01a2a4001a080002914c5d0800a08003470120fc80260802513001d30801603393c00260821b090003888018145c48004673a694009e3947c0008206014400ea080286100127881d608004fd00434c807601c5900006020c34008611982800b208000a708002a5079f2d0120056124003c068e2c001a454b28004e08001f7a20cdc801208020ef017098801e26df2c001c083480b00009c801874e3a400140833463000224802a0600e800420807c67000604806c0800a8b14849c80c008089fb00049c804e019e50002a0800f4300238c801e08000470b518080160801a3f0017c480140800b7b00692c8016081ee1b00030081dc0800d1f011f08821408002090076e0810281f54c0098080026b1a4f34801e08011450411d0805808223c3000f00800e2045d40024,
  0x368e080014222cd000100800709431d90807822cfe00516033bdc03a806a71c002088151c0004b3c31c000e08068d7000e8080240800a3d3b0938800408008db04e6f080060806b3901371c8006080008908001f3063b29000e080094300248c80280804b43000594800e081016b000d90801807f520004e08034c900229c803a0817a3b0002108020162a10002a080071f1c2ee48016046950002c03adc80066080345506e9748018141cc4002e315ba00096080033500551480200820509001454811a08024d9000f4080280821c610015308056080024b07bcdc8012052520001603870c007208001c108002590147f1006808000a702e9c0803408016691f498880503df888030c08070c701702083e209c924004a0801d4b00524880160800359974fdc802a4c0308000c057ed000180800fbb00180080360862ff90000cc8074c5d0bc002a388bc80036041b24002e,
  0x8005fb00d08c80ce08047870247c080300e5820008e0913d4000e0e79f80024080001708000d3151b21001215a9ac00104f3ee4000e08000b5759800c0040801d7b1049588074231650005a38d49c005208012b5055a28800e0800d2b16d2ac803604bbf000720519c40028080258d01c4ac8056082dd67000430806008016b5001330805408015bb014878801e2b2074003408005e71a93ac8102073ec000740800ae70111f8804603bb4403de38721000780804973011e20807208007bb26916c800c08014cb001be4802ca5eee400a6080007f052080809608024a101d5ec803008010bb00171c81ce05011800020802d65014df480f00801499000cac804204db300018080039700c8c080701078200056080006d0320148028080067f02277c80140802fdd03884c801e080061f01568080120800593a14c7c800a1cb8b80074dc21a00030081748900010080160812f790000e4801e,
  0x803e2900f6048078080623b0211c4804023c22c003608018770994e080141d3168014ebeb8ac001a02c528011a080080530901c800a0802029154aa0802c0a318a700000880040808717001380802008123eb000640800c0800e95141688801eb6903c000a080a4d5009be88122227e34016ead465801f6170124000203093802800bcb9800800800ffb058a48808a08013f3000d548046548448001404460000460800cfb14ab4c802a0800a3d3463e0804a0803cdd007f0c802e0a18b0006c0810fd900163880860800e0905359c80b20d86a800180801db700139880321fba84003a1ed9e00002199cdc0010080003b0a20e48020080b7c10002fc804801c184000603796000180800a8b27de70802e080089f017fac800202e5d003dc080064107d4d8801808002a179d4188378474768001e08004a304dd8480600853e4b000114810a08054110006388046,
  0x2b43940024056bbc000e0a33b13000008803625b914000a082ca6d0004c8801e080121d000e1c800e080005308a320810603471c00060800a6101876880c602732404ac08201fd000b14800616f23802e8080d021001118805e08002570c711c802a08001254c2c78801e084444300003c802ad130880002080048100942480240800b2d008a34800c080199700094480160800c610016c8802c774040002208031d501f41c807e91e780005a1e55d4005408170e700057c801a080079f00625080f004d5100028080021d011dc0800e6e31a400100822dcf0002c4805005fe34000a02c4f0000604dc1c001a01bc10000408027c5004818801e080056505af24803052b14400a80857137000294809e080a9df0002e080a60d43c401fe08005e7083d48808a08003cb0c7aac803e080011b01f8f8806a0a91dc0054049b8402ca1a7168001a4da98c0024,
  0x19710000a40800d8b324428800a1db524005c080010124ff14804c04c7ac002c600ddc03e8054abc00921f7188003a080429d02346c800c0800ed1083a54800e336a600018444b90000408101590009a8801a0814e090012448048a486fc003a2ce65000061b495c005a080049300c2d0803c1720980006080512300300c802c0802f050028cc80360362d800240800d3d3c67a081e0080063d39cfa0802e08028bb01dd6c802a0800581008f1080660805cdd004314805a080009d08b9b080aa10c7fc004008000fb30d71c857005085c002008010f104093c80120935a37000028802808028db06c9a880780801ef70f27d8812c080009550be00806e080abaf001874801e0fcb48001c08004432280f08068599ba0003a086be430000b4808c080011b039b0c801e10e398000c1e52000010080078d027de08002080cbb9000424801c043764000c080119b01c32c8018,
  0x8092c5000760804c08000e3018858802c0800b93b4d03080824cd4b400b0080317f03670481620815bff000ea881f0085525500007882ba080cad90020fc800c080303b0039948058227f1c00140c3494000c6ea62c001e0801c73001310805808567850000c0804202f1e40030081b97f00008480060808281000f308086080067f01030c811e697758003e08000532f69bc80165aa0e00050080098f0083c080b208013190fadac8098080377f00047c80ac1b57fc024e01ff8802a6100004f153f7c802e08003a100a530800c08046030031388012080999b00222c801e0800a7b002478801803d038006e08026ef00f2b4801201fb080018053858002ea81efc003639d590001a08006f10103c48022081ca7d000138804e0800b9b1602e48044080273700535c810807cebc00be08ee9ff000018803808279d100098881f208008e100da1480221c99b0000295c17c005e05a8100078,
  0x8005d104a28c801a0801ec100a048804e27d82c0378032a6400340813b3d001b848066277b480012057eac00623e14300028029f40004e0800d6901c0bc805c084711d00008c808a2e5598029a08003e508004ff0056fd007c080346901203c800608104090001208062036c14004e01f7c0001808001b10800329014dd1001808019510582208010b97b4000ba08006bb19ab2c800c08052ff016e84804401db64004eb7cc100034080201d082ed880120be1ac006608001332126b8803208015970e32c480400801e710055d480120da2b0003c357408000c080059309e2e08060080011b089b2082f0080002f81110081de0801ac913effc803608127bd000558801208001df018dd480b008047b1000694803c6ca54c002a080035b02f3c8801e05e40c003408046d5007e6c802425277400ea021f18000c750db0004a0ee2a4002a1bd3e8000a084d8df0001a4804a,
  0x50244000c080090504395c81ca3f5b88003608002bd017b04802e08000fb08001c105415100147a42980054080ee670001008022080006520cae4803c7bf06c0066080013d013c6880263a3f9400160800b1b00ff00801809210fd000030801a08003550fe72c8048034a2c000c79a7a400101001940008d8d65400fa5415300066081bbb70003fc80080801cc900307c809609e1f80016747a5c002c0850beb0000ec804e0dcaa800a80800125080015d0100b90046084969300003c811a2a067800fc2e18e000bc082f4a7000148811404130001600810b5b0030c081d00804a570004a0806c080906d0002d88012038aa4004608036310007f88018026ad8001e20151c006208002f9168cc880124bfd0c00dc067c14001208007cf22c1e8802408042730046e080bc106088001c083097d00087080320b0f2c0004100002f96221480327168a0009a,
  0x80018d035b6880380804bb503417880542c1bb0002808d91b7000060800c080007f36ffa8801e12ed240068082f3030004ac83c60800aa9a7f230803a08357d90007a480660824ae7000090804e53b4640024080328d00c2dc800c0813ba90007bc8012080119b008c10803e6bd42400120404f0000c080006b080064d0476f9001c37ff2000143d1bd801960807a9b0006fc8078080017b0143dc801804b4a400680c069e100000480460804e3501e7b0804408012fd392948805e021abc00e4080061100fa5c81e28e144000a05b020000c60805cc300039c80060800445011298803e085e05500010480826f484800260369440024d4215c0018161bfc002a220790001c07d568007408016db00337080d808008dd007d0083be0822f9d00071480ae08003592e4cb8800608002e305be6c806e08017ff128bc080720e300c000a086d64900013880380802c8104400880900f1f48003a,
  0x8011e708e918801210d44c000a0736200050122bc0004803a7f0001e1616740030475b4c0022084e1000a8080010f050280805408022e50044288186c48144001e0800bdd04b4508164087277300002881f81813d800040336f000ae175344005a080010103e640803225f6e4004e068740002a540d3c000a05b398002607ff1c00762cac60002c08000959d8ea8802808001af346a2880b61644d400a8080110502d20c811a01bfc800f40317a0003e86176c001c080062f263c1c80206f043c008e0800e9b051b70800c19b348003c0801d1b007b0080d2024b6403003ec96400387f0a24000c30479c000a080035b219e4080621fc3ac00100800239379284803820365400540a596400dc0244d4019a08007eb041c68811e0800c4107236c80200bda54000a,
  0x2a2c400b60d7a700396c72694000402b92c00261d7bb0009c08082610156c8800c1eabe0009409b088000c080977f00a32080b60807e5500065c808801bd44002a08000711e609080260f225401ce080139100fc58805adc3b7400280800e5702b5fc801e082e06f000078804e08000d310b99c80180b1984000c0507b4005a0800b7b0080d0803235b21c004e08082bd00043080640800329150dc8809e080cd15007bd480280faadc000c0d9c5c006e0818cb90007b88082059c4c00240453840018a1e8cc007a08011470a100880b84a71380194080f4bd000100816e0802627006ba4805e0800c955f3b0880a85e738800720806f9b000cb4801e080bff3001e48805008097b700ad0880a6214bfc009006063c001a152098006466ff3000180802f4d022d4081820497b40094080029500e55c803c7550640002,
  0x802b6f0649ec81200596f4000e080346d018b80806c02c038003c0800029080010f05b311003c0229e800340805a3b001b9081e21165e4000421a5240068359f24001608004cf989ef88008082924b00009880060819b3d0000a4801e6136d0002404aab8000401a460000231ec1400820803ec3009678808c080727f007e40823808003b90688b08180080013711cfd0802602074c005a1a1490005402a2f800600807c310013d8802808119050009d880020bd91a100000480580800b9b0ea45c800e0804a7d0007e881000800595029658800208049e5000434801c50cc4c003e19369000c408006fb6494288110081621100255880340291000050081dd8b0017e080a8022330004608004fd76eabc801208001eb080024b028c21000e0800dd300ca24801c0835e250000b48068122f2c004e0679a0002a080b1b900424480361539a0002204ea4400920676b8008e,
  0x8000c72686bc804e0832f110004e08020051220037e14c704015a0c99f0004a08001cd013fb480820801b37006a38801a0817c65000d84813e080035943d2b8815004a2e800360c719c004ccbc214002402088c00122ff478000c0ce040001e114f54002001bdf4004c0811c2300093c80180268ec001a867598001e08053ef004d9c80060829d77000580801c38de5802f408004fd027960807e0cb3ac0056029e78001206b66c00b80802e7900165c81880738ec000a080065b064e0081160800089185c3c801008029870167ac80f6080a301000fa882060800d7924dd5c8030169f5400160800095d2d59080200801cb5094c7080300800557a225f080120800251080057701534d001e080bee5005050800436a0c8004a0800c0b061e8c8006080e4530053788060080004f08000f196e4e9023e0e31e4005a045bb800180826c33000a3880360336fc0210,
  0x80be75006590803c08000fb12761880520806c77002e5c80661e8bc800966c9aa400080803707010aec80340836c5f00006c801208003b344a7e0802a0842c410001ec8060044d54000c063ce4008a064e600020083ce000300c4f40007608013930030cc800c3b1b7c00120801ead00235880020945acf000014803005480c0004081a4ad0002dc802401d1cc002a080f4990002d08030080041b31839080ba080cc8b00663c8018080006d0f0aa480d2803f280036d74a2c042008010930010d481b008004d50030fc80620801db3000bf8801608000b3d7b89c8014080041b01b10c80400806cc701acc4804a08004eb03b350809c91cac800780802b2700c1588058cde4680024080723b0073b080cc081539b00040880aa0230ec001607ac2800443fd550001e8f7cd4002a0806811014ba0804c4587d8008c23ad70009a72a6ec000808164170001dc8058,
  0x8000430800185175b490048ba72d8001408058c101a9808064046ea80036163eb4002c9721540010080098f04469480022b0390002a053524004e08a94950000a080f4106518001a163fdc00d66a6f68003808002dd00c8c880c04abd3800de4672f4000a0801f4b158b98805a080044f0a05fc802608108a7004258844a035bc4006455b9b4000e1cbaa00058080b46b0008d0800230cd1c000452610400660800a670bdd0880121c21ec010e0800b2d002bf8800c08000650f4b0081b01b546000261462fc001c0b1f540038450e14000408000bf0f82d48018080388f0242c48008080050308992c80ae058cd800360802ce10006c48028083cbdd0003b4804a02c318001608002333105cc806e0807c1900155083ee0ba5f4002a20d48000500818d8b0004a0808808bef000ec036278003008320f300033880e4,
  0xa6c620000819ac9001ea08022ed00b6c4801202b908005008004eb50421880700800017403518808a141c0c002c04ae6c003c08071c00e2080427d00357081c408002e7006b1880760800623062cdc806c028644002c082b7dd000214802e080ea4d0024f0800e0800e5712757c804c074d3c009c0b3e44008008242ab000284804804a4140060080031d0059248072080240b0f87d08136429fcc005a080057701c470800e1670fc002e08ba9ef0000a880600800427018b2880200a9fe8002a050d8c007e3bcba800120b060c000a3badb0001e08018d700228c800e08155d500036880880df3f800c808041ef001348804808003fb151238805802a948009c080031d22e30080ae376e5401fa19891004180806c9b002e80805a02be5400840801273081c248008081bddf00142c800a100007f2e67a08008037190008a080089b0dc48c8022,
  0x80029503ff3c8036080009d15d20080d4080312d000cc8804214161c001e08073bd001928805408000a308000c51a549100067f2a4c005a080a35100037081120b2524009008004a3075da4801e030e100002145d5c0064080112d026d54802a0e061000440800b471dd7d880d00805723004458817c08042430011f0804c08007ed05bf08801408019c70105108006084e44f000104800a0800199281e508020022ff0000a122dcc005a02dc48006e091f5eb00004c82460427a002ac080086915ab98803430fa2000f8080088302dad0802e143dfc008a080060d057c00800c4ac028001e0800c1192231480149fc0ac000a08004cdbe43708032080217300e9bc8028080570b022d4c8030080078b048624804408032cf06c8cc80280818f3b001be48048392f0400560814d550019188018083ac8003008b122100002880160800f7f001014811636c0e0001606954c00060800e590023888024,
  0x24ecb4003608007ed0edd4080040800b99015dc880ec29632000d604337403a43051a4004c0803229001284802020bf3c00a808027d10cce5c81e022202c00a006ed0c002c081584100025c80100802d3b002e2c8032086e76500011880040281a0008c2bb3c8001e0799f4000408022b70443948174080586d000654806e08009a31133c08034079578005612074c004c78008400300800b2d0019a480125b4730006608020fb04bc248026022b2800362a3704000a08357530000d8803c057f000060088a4000a2095dbc500000c8140588e6c007e749180004c0801549001d58803c08002c501ad3080180801f0f000e40802a08003714c280480202595d400460803109039ea0808c0815e9f0027288058cb1c18007a0804bcb00277c80840d9354002e03cf0000a8083982100009081ce45b7e401d0080123100727c8004,
  0x8007f71c34d081fa08100ab001dbc8246080150b00bf90817409b2d8004208075fb004454800a0d5bd000240802b6d00f5b8806e45f9bc00943b43b4009265a0a0005408068630004b88010471588000c1f5540001406b468000a022bb400660760c8003808019810019e880c408000c15421c0802c01e6e8003608006ad65f3a4801c3d613400322fa7600040080e933000de0804e08023d50027cc80120800d8d137220809608296b100012c803c080006720d654c11a0801f510f604880e44353000048080002f080024160aa1100de080063d03005481fa086edbf000140800a416d24007a0804d8100bde880660814b4900040c809a0806fcb000dc8814c08066410055a0801cae748800920808c5d00057482080853f0f00018c8018080079d0033848038b9d1b4000a08000e908c10080140820d59000478805808027770053888014031c000012062b2400040a248c0014,
  0x8003a9a4faac80700835f0500053480061d6028006ea31efc008e080850900d590800840d80000820c420c021eb2844000700871a73000060803608000f1029a3c84321c73d000080800259b63f0080120839f5900020c804006a95c003c0631a4006225efe000dc0452b8006e30f64c003c0805e390013248072085fe370001f0801802b100002e080044903402c800e08022f700d088802aa88734001c05e56c00c008013910af7948002da756800129b781400760800dbd00154880420800e27001fbc804208086d10032a0802a08004b15adddc809e0912d0002a0800ddb0015ec800a03b658004e4540d4007a080015d42a0d880065f22bc00240800f4f33127c8006080008b02b4a881080800ed1018fc8807808002330e420880720800283008204801608023e300d548801e08000ef080075501476d004805082c006c0a2ef4006e0805b490186c880ac,
  0x809a4b00f4b4800c36af4c007203e48800040800a810022e080e608000bf03e384806608001afd09cd8832801f0080096080a3e5009e1c805a08003d700ad58804208480d300005480a401bed4005e092d1dd000030802639259c008a0800971011330805408002c5006d2880840800223126080824496ad580036046df4002c0805a7f00046c803a01be400020a0508000767eb2ec000203bcb00006086ee5700009480540812619000a0c8028080a9c000235198800be11a174000e09757b1000010805a08018b90e0e6c80724ae268007608004e112a8cc80de30b670016e08037d50028ec803608002235218f880b612f69400720255380052080b449000a8c80f0023eec0036131a4800e00801b4f001058819c080135d0177f0804a0edbe4004e0800313228200804c08018070c2c5880860f4f040048081763b001ed4804208016a9001478802a,
  0x223e60025e0803209013e8480309b4e1c002007961c000c01a684001208008ef00395880300242d8000487c06000201f68e00024080134f00363880760a2bdc00681b8a4400160602d0048644034c007e080005903e3888006080e56700192c801a0506180048052f1800120821e7500035c806c01ffe400240cab14001e05352800362ba72c004608006f71edaa0808c091c7010000388006130b3400061001bd90106d08094106728012608003591f23e4821cbe80e400120802011026520801e9218dc0014080120d2e0964804015e31c001a0802479009218802a458884002a10000e90634a080600ed26003b8087c337000030806c18d968000c8551800002080d06f0015d4804c0803ebd003f0c802c081b8330000f480120800e0947c8d880120804b0b000c9480127169e000160800955005c948008,
  0xb635c0094080042d1406ac807a12ddf801da080033da6ea04805208188830000f0804a083061d0000bc807e36272000160326dc00060843507000048802a0800a5770236c804408006170700b48054080046301b9948010081275b000aa4805a0800f5b0531f083a40b178800ae080bfad0011b4800402cbd4001a080013902d170805e319dac002c03ed34001c080013d335bbc800c0801b3b02b5e480a808003e5657354814405dc0c01e8080065500bef4806a095cd00032028ebc00600835cad00029c80ba162da8003c01ce80003a08023f3055cec802a6ea438009e080026b0076f481bab83b480156080013311ee9c801408008bf00872c8012a86fb000d0225d50000206a75c0034135e1c00740800a990a98a4802a0800b9909c1a8800408005811602c0807ed572e40032080013d08001eb08912100363ee7bc003a08456d900018080440802c770010b8816c,
  0x80006d041d00803c94993800360807cdb01569c805405f904004e0820efd0008e8800c081ebe10002408078080169f00a470800602f78400320800a750017e08022080460302daec801e08a03910000608044348758004e0b4fc400a0080733d00aca4809605da50008601e4dc002a8f17700010080f1750000f0828e1cf974019e1359d8001408014bd00527080b8b604600006082d74f000b3482b218bfd000240241980008080135d0018f8801e04f514001c2f2fec003094556400360800d3f02c3e8800203f3dc002408011f5018c7c809049a60c000608001c104eb6080180537d0004003027000200802e7f003d90800c0800c6d758288809c01a620009a06fdbc01020810d5300025881342ef5800156083dd890001f4803ac5eda0000c08209a50007f8800808011d101f7d88040153eb800de7edc8c008c,
  0x30db80064080007f091f5080080812be900020080347a6ef800982c564800c00844d1f000158828e01ae0400340804ec100891c807ab85f50001202fc9c00120251a800040800e2f00b2e08026080aef5004dbc805accaa60007604d61c001808018b90014ac8134084c91300008c8232080118100118880aa08023b100a13c801c01dcf400087250d4002a0ccd58003a0800d3d00270c80420809031000f30813a01fcc4004608019db02bef0805408bc66b000048802608000a70800251022a75006419242c00a808026b305145c806e0badb800721d1cec00d80ff32c00d2080759d0080f0802e0a72cff00000c802c080946900095c82ac08001b10c02d481c20801a7d0031a080100800d85015a808066268194001e343a28001814fce800249fba0000f00f50a0000c0a1c8800126b817c004a01f510001808001b70084208010,
  0x5d6c800126f48440012078d7000fc080017f08001fd00a749001602e974004408066c000a04e7b0008a080074b57f15c802a4d0da800120805873001be481d4080025950703c80180800955005ebc81c4029c7400d8109b2c00a811b57400a208b46d30000a081f60335640030080051554feac802008070870020b4804c0801e0b002964800e752b6000ba7d910400900800c9d24b2fc8070087ce470000fc801408798c0036080c3ad000868801633e8d40012080d535007068805008004cd0ef2e8806a08024c503bd54814a0800481005e8080d208002ef7911b48056080064d30e5d0800408ea2c5000018804a03923c004804928c0084086abc00b21e56b803aa0806b050006ac81aa3f799000280800f4301b36080600800679027f60802a08001c1009294800208f98a1000058801c18da1000240570d800860800751003ba4800a2bcf980008,
  0x91d0400c20800d1f072c08809634d20c000449dc040026025eb80082091fbff00003c803620000072888e880140800e57262670802e087547f0000b480080473bc0016169ba800981d8a4803f4869a600074c9c0e800fa1ca55c00da08077a700bed08022080147500c7bc80560fde2000280889f39000030800c0800b9b061008800e0800d4f2cf5dc80b405bd2c0030818cd400100800f072a5604807a0800aab0067c0802a080c2ff0006bc800a08008bd006138801e0800c778e7ff4802a874ae801bc080caed0001b08252080028105559c80120809b9f002058805a0800a130017348014339514014e10a7f00008049280003a0812e4100012c8002271108012c08007ed2013d0800608037030013848084081a5f70002e4809402c8d4002c7688e4005a08435650000e8811e63e40c01fe0677d0001a062cd400464cdcd0008c,
  0x3d21402e20c6520000a086290500003c801e0803121006270803c08010a301abf8800808011f5001988802a286c3400c60800c0b016bc88144180000b9d7860836c080169f021b08802a080175d00d73c803054811c00160806f8501d1788014080102100f8c080040800a85145f08803c080046346f5c08018032070002a084ba1500003c806608006d301413080068711c400c0a7d1a40054583c140078cf6b34004e35199000480d6320007455ebc800760806fbf00204c803e08028ed000b9080760812aaf000354800208033d30281e0800c07f7a800104996c800324bd0cc003c39fdfc00220fae18002429184000b608001af010b1c80b225089000e009a9515000010806c45daa800d60765e4012008011830071dc83861ec0a000120802a2506760480160300f0001808001511af520800608a9540038024eb4007c,
  0x8002e300c280801c0e1108000803dc48001c08000d306600080021520840078027d1c00a0037d34009e3cbbf0005403d2380528020408023a08200830002ec80106f64bc000c08001c10e72ac801e08000c50278d08030050b5000ce02c744001c846a44001e0806a87005040800c08004272381b8805a08000a708008cb01a4e500ba08020ef0258008032499b5c000c23695c002a01b3d0001008000fb08001510348f1000c1fa9b8001a417dfc0010080a00100bf6480420804db301ad6080546b9aa80006524d9c003008023e30015b4801e08006a32306d0801a08034c9002b64800a080045d0049f88038082d6110000c880f408001f33f7ad080060800065089c4c81b04b81e400b008084f700770c80d60801f6700f0d8803c10b540000208074410024d480403a593c0002080038b026098800402ce5000420778bc00f020234400d4,
  0x800c3102508880f4080052f004cb08212035e7c0102080276d00197880180800095052298806a080f937003ad48018089e70100002480420802327002670800e563c84004c08016a900a4c4801e0c3b40005c024148001202d1cc0102068d200022586eb400563d58300040080585d0034508024c5164800140800dff04f780801614436c003c08006f119ca948066081314d00015080800800419027b5082f81a05e001f211ac8400660800139080038f01f1d100080800ae5393b6080227ea86c001a0b4f385000008801008027af005e68801804ea08001a707fbc00d2080026930b6c0805a02a34c0030080ff7f00019c803c0317fc001e080864d00074880100800a9f025d5881049de470027a0ee4f4000c9665dc00120eefe0001408050e3004508801206f52c003c0803aa9012d7c801e080122b00122080280aec900018c719a00050,
  0x106bc40006080612d0029788012376c3c000a195b1000060800c6d05a9cc803620ddc8004808004ff389598803608002872848a4804a49c7c8008401ab400058080006b471b10822210000950faa048162440358005676909c00062a3bb00058080042502e9e0801a0873e0500016c807c129504001208064ab004dd0806c0e4108002c2e8760000c033c28000608001e700995c80160806b950053d0809e043e04003a08001f704c020801a02e744013e08013d92488f0808201d3ac00265321e00246386c3c0288be418c0030123e740040100e540030048684000c9e54f400ec0d47a4000601c4d8002421d1800052303ad400020800a8b031e6880221b237c001e0db378000603164400ec08011fb00c0bc80b208001c1075c90800c08000b508000c117fa4900300800fd300e9888050,
  0x807a0500677880120256ac001608b246900004880080829203000488801c08011c504ea50807eddca9c002408286e10004ec806c088aabd000024800e08010690a545880dc084c2dd0001208024669d0800a408029e30035f080662976bc003a08218c500009080ce08559ff000034800406d0140078283d4c0254,
]

theorem S0 : RSFrame.seg 52999882000000 52999882997912 0x410410410151554514055554515515455515514451555515555551515545451515554545555454505555555555451455551550555555555554555551555455554511555555015551555455555555555555555455555555551555415455555551555554555451555555555551555555555455555554555555555555555515555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555415555555555555555555555555555555555555555555455555555555555555555554555555555555554555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999881991808 0x0 D0 8593 = true := by decide +kernel

theorem F : RSFrame.finOK 52999882000000 52999883000000 52999882997912 0x410410410151554514055554515515455515514451555515555551515545451515554545555454505555555555451455551550555555555554555551555455554511555555015551555455555555555555555455555555551555415455555551555554555451555555555551555555555455555554555555555555555515555551555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555415555555555555555555555555555555555555555555455555555555555555555554555555555555554555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999882 * 1000000 ≤ n → n < 52999883 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999882000000 52999881991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999882 <= b) (hhi : b < 52999883) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999882 52999883 RSData.cov b hb hlo hhi
