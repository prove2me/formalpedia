-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065489
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:44.826651+00:00
-- url     : https://prove2.me/submissions/8cfcc977-00b3-474d-9c59-504a6fa53e80

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065489. Every even n in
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
  0x1ade4002c0211f4004008001bb0c741c80122985d8005c080551b008770803c01a7b80030080c24b0006b880360804e4f003dfc8006080013d08b1008034082a94d000108804408002bd49787080ee080029300999c80020800125072830803408004810051a88056063cbc00220807dbd004968806c08000a30800283021c0100da08081af00f0f485400800977001f9c81560821a3f0001a080581a5410012c08008290d0ff8801208000c10358a480260800af37a16e8805e0803ad500672c803c08001f7278dfc804805a0fc001e080085f00aa58806808031d500ebd880160803bff01e384806e01bad0001c08012d1047f8880060638ac004a149f180048087054f0001b88004067fe0000e0801d3f000cac80160800097192fa8800c0cfc00001408005a70035a8801e08204fb00010c801c083693b0000b48020104c0c00100822c5500015c80ae080008b039f18802a03b9c40006082b73b000168803cce6fd0162c,
  0x879edf000048803c080003b08000c15edbe100508c0a4000964154540024086bde500016c87369e26e0000206f28c002e26f28000240c031800360804291004a348018023c04003e080560f000fe08024081d1bb000a28800408038530016b0803208002cf00c9c480300804177000434801c843dd400724e8c1000123a01ac03bc01b70c002218b85000144302c800526632f4000e7788f80010445338000e080130d11239c800c02ae2c001608083e9008838803832dd78002408001390245b080400205b00002ce99ec002a8c87d8003a0eaccc00500822a870003348052080049370f8608042080026922f8cc8006c92df0001e080268f0036cc80448d08a4003a080024b032a78804a0807c8100028c804008008e1030774800e07c34800700803a1f011898854c080023b08002e30101d1036e02d8e400461033380042,
  0x43a04007e089418025808000ad080010f0de829009e038a1c004808001b1497b04801617dc600050190e40001003ea600036084119100006c812c080187d0cafa48012ac13b8004a7a960c007e0806179001d38803a0801ec5003b34824008005cf03c1bc821616b558000e0803455006214801608008a5d59fc0809e08001850800397013fb50048080ef710010fc8018080848300022c802851845400840800301080061f00533501c40a4a6400242e4374000c08005f31f570c80ae922dd8003608012fd00fe6c807e05954000d0082b1690002a080600800295012ba0803c0800b4793aba880420802b3d00698481460800727078988c0fcafd620009c7718a8004808957a300002881a8080112d04276880320807721000ac4809437c9bc000603f9f00084080025108002590598090018080032b11296880320802635029e24800408010fd4837d48014080b2a9000d1c801608001330800257038389002c08009d90126a08004,
  0x80026b083e9880440805eb70271f0807008d330000608451d5000354802c0800bfb2d918480100b1dd40014b6dac40034080eeab000924803c5cd3fc0008051f1400100802e9d004bfc806001c9bc003c08019a923661c801e08020b9001680807808000490854d080a40802ba90051c88238080051573fe7881a001fbb8003c056120000a2442fc01082d3234005608009f5020d7080480800595064dc081fc08069b30030a8802a3297cc008607dbd8003c05ced002e03345f0000208c761b00001c806409a812f00000c8012080079d00b040805408009e30042d8800813e758004c109770000e0912740006080568f02e2c8804c2f1ab0001a03a3cc007808000490800199095d45401c0810cff0004a4803e0a0c58008e08023ad0058a48116080075700451084f80312a0000c08007db003628802e08059b10006cc800289c788002424eb60002e,
  0x81b29f000dbc80320a2ae8700000880c40808ecf000990810a03b54c00d60800a6101737084e0032df00078061b00000208002330129a4803c08009590122cc80420804fa900140080124af0a4003408a0a3500003c804a0801e01086f20803c080001f0b5df880185bcb6800640800f2933b310802a056e8c0014954b9c004e073f48006a080009704b5ac801438227c004e080348b06a3c0813607794c01f4abfc140010080565f000774802c0802051000bb480660b90980040683748001e080035f0947f4801e084e44f000090804a08002512f27ec802e08242ef0000c0801808004fd016d1080140872efb00012880300803533003a48802243e9cc000e0c6a5800ae06173c006412491402f6080446501f018821c080038b19db60830002eee00004080ae230021a8804236b5a400860800c7700158880b2080059f01f194802a0801ad7001170800801dd800034,
  0x8049b5000acc80280807c930006fc8056080010f2e864083f0033520000606c0f400520801a2103dd108044080440b001228802e02307c0078080048b00ce3480780e8884004a0762b8003c08003f50aca6080acb0452800021b517c019208000a701be20801008117d1004740802a63471c000608013df010ce0802acd6f2c00f2031c78016e0832e7f000434802805fd54003610b3300008081131d000500800a08004fdadcd84800c080012500ed3c802037246c006061a95406300c6bf73000004819e5e20e8001e0809f77000284803608e8499000010802e7dba4c0020082c9b90002448046181938000c080084166b6d0802608cec4000a080281f031fb080120800509003d5c8006bc0dc0005a031adc004e080201b08829080d20809557000f848116055be000220829e3f000b1c80800801f67000ebc807e080169f0022a080100800a7f03a1408072,
  0x80263b00e8e880481aeaa8008a73735c038a18cc10002e07e0b400243023ac000e027350000608001b1080028702f6fd000a08001515e87b0803008099fb0005708036080303700090c808035233400780804b4300079481da042a00000a08001f301341c801208800a50000488030080060d805548803cb2a610001e080122b0013ec80541fa91c052442b4f400d0a2575400360316980060080157d02650880320ab6d40096080024b0182f8800408001c108003e5009d21005008023a7001340800608009c7004864804008026690082ec801204f4700072070b540006080008303426080200803229003fa0807e04b0ac00520807a5f004ec0800e08007f7d97d04805808000970800445034a050032029ff000d002247000020800ec30bd5bc8136910800010e080112d004764812e081e4db001178805808000830613088032082315f0000748066b28a48000a080064d005904802c,
  0x800595005028814c3a5cd000580806d2b0030c0800801e13000480802e370074e0805208008f5119fdc80386519c402a06a7f0c0036080c83f0013a0804608001c918de24804e0cb9b8005653829401ce0d66f0001c080326f0023b880360801f75008454801e08005b304f050800608e7f40002080a3a9000a00800a08060850005dc80801ff204000a0818ccd001308807a080024108002e703578d000a0f6bd000301ff710002c08000e508001e700fd1903402dbef800ec559c40008a49ff64001608033b900ca808050a0fd20000a03cb0400540800b9900183c80b4081090300024c80a80838b730000fc80380805d670133ac807008003e510073482a209dcf7b0000088010080759d003228803e01cc4c0070080116f05079c8014d339f4000a0804d810034e080ae1267440086080121f004e6880a008431170000d8810a0f630400600803605004e1480129b2880003c,
  0x8208a3000c5481a6200000545611083d80816103000b80816e0def94005206c300004e029694001866162c00180d0eb400500800f43001c7c802808001df008d0c801e02761802121d62ac005e081abc300088880020b5bd400a60800013119fb88080026e7800160800e6b1568dc80140800cc7005a648046280000392d0d8802008001cf00d2f880420801a69016c848010aa658c000e08051170020688024080028709e080802e08013f90021fc80ea0244b002120800c5f00c1cc806a08004ff595e48822415d2d0004001d490003008001cd00ed30803e0875c5f000034803a08003fd2a8dc081bc042a380252091635300002480740805873002554801c080047f0580ec805079874c006a0800869321930801846a2e000200815e03002f20800608010e701183c800412d164002608005c994dd40801c080020b2b0548808c08016d9030c50803c0312b8006c08007cf020ae0828c,
  0x813405000ae08314080032b3c49e882520805aa1001f3c829e09035df000018801e0802b3100132c80ae09cf00001a080010f080065b01495d002208e4ea1000018802002f2d8001208135e9000db480220a9aa0008a080c5a700120c805a080003b0800233125599002a66324c00080800883039a9480120800ec304cd508046c19164000223d700000c0442b8001e10193c00840801f9d00661480220755a00002080023901bfbc80160800029133b30805012be90040c0800239cea678821e08142c900247c837e0800d2b002ec0800a08006f7008244801e08001d30127b0801253fab400200809cbb00df1c801210a6c800120888ec003444964c00020806fcb000338803a08002591cda3c803e080090706a808802e1d5efc002a080058f48fc18802004bbd8007e0803c53006ff4800a1208b800c008004eb7e9f488006875e1400180b8494005608027e3011480807e080008908004c705726d0004,
  0x32cf34000c0805e27000fcc800e8e00f000041cff68006c08001eb032af0804a2e8f2c00360879771000070802a08001b123d28c801808004493131a48030509e240012080763300282880360803347000494801e080161b13f960800a3d275c000e1101d0000cbfcdb8003a08046390198e4805608001b700dad880400800e7d379d28802008001a3080030100a079002a0815f230000a4804608000a7080022308929901526b4ff4002201d2b0020c0808bf701124883a85de2b8008a0821a670006ec817a0a1cc000d60a992c007803ceac00084648b4001c08003c718360c8002080011b0421b88076080047f00d584802a081eb8001e08004fd0095f480380ef084000608000d32bf060801c1442e80038081036d0023d8800a036a5c00020800ab5070b20804608196370021848054165dd4015016fa1c005cb4943c0010080083f0219cc800e0800a8528920880dc,
  0x80132700447080180800cbb1b1b00801201abec0030081f29b000a1480367270500026080163900e2b4802a080011b1266b0802e080092b32436c8036080010f020e98802c1598b000d8080028302f56080ba10384400e46e80dc0028080341b0005f4800c08001c1028bcc8090080856d000ad4807208118a90003d8800e080055d343264802e0800dd50f0a80808c8646c80040080079f95f4a8822404baa000be080481d0057e4835a080d559001e308084084875d0001688044044c20000c0800c83009e488012080139d02fd1c803c080121f00131c802a08000c10b826880040800049145bf0802c31146800dc03f6c000142839280064522930000c080049d016e1880140313d0001e05e394001209a44d500001081002a1f5001c80804c0101e5a0804a66265400360800d8d20f1e0802a0805f5701bddc804e05b75001967af3f404d407f40400ae080119b02da80804e,
  0xceb02c005a080353307db20803c38b098001203d8e4002008006830a31cc801c0800e95009a8c80060804f07000300801408a9c800100807e7300088880803440d800c40803b9f00243082a22c7b2c0424136b6c00443012a40004080078da64b5c802c01e96400700801cf307c8e480083dfbf400286e4384002408003cb0800745003edd0006080008308000c7052c3900300801085001a28802a019e9c009808003f5006e5c800c0803c1f05d104802e0805261000e1080a2080d39700327c800808016070020e480161db8300012058ee4004e080033505e9b0800208003ad01aeb4810e0859395000050802a0853b07000074802a11486800825b214400180ef8a4005c09531a9000014801c0801da504073480140ef0a4007c0801997000ad48494081c6f7000994805a06ed3800420802c230156bc80160800b03001fc8800c0a716000800801a6b00fee080242145e80034,
  0x82c9990000cc803008003a1004314807e228330009208004a30b85a4800a0810661003c488062082bced00019480e87e5904019a0808609002ab08006a6cbec003a02dd50002c0270e800340a2c90002c080552b00c3888048a47ce8008208033790093e480020800d79213520800c0800e3b00492881d408085d300e9e084ea080099b023604801e02e1d0000c045318008a08000e9425694800c08001b70093248084025734001a080263f000af0800a0793ec00023bbef800602c67b8016e08007610061b4807c0802e7900438c80180800283080041b0096e500da080003b08001010724c1001808036d1003b50801c267be800b04fb6980112081e431000144816e26cef8011002726800a808001e7759ea881b008387b3000208803401ddc000480800b9b001f50812819226000de5c8a24004e08012b30c3f2880400808077000468803209574c000408fcac0024,
  0x8c7c97000058803c2ac6e0003a0235bc001e26c13000480801edd138ba0805608010870021d48192319b50027c147808002a0823d37000b2c8012024da0002ec14b8c0014187ad4002e080003b6e7300802a080634f0020c4824604b420002603a93c005a4b4160001c0804ab1001248805007b368001c080012508001391a361100ce02fac4001008796910001a4805a08001d300ea60800c08004254ac508812e12176c003a08000b308007eb018bb9008a02c7cc005c0800c83001514803494dbec003c08005db3eb79480e097cbac005a0e19e800f40800cb300117082ae02e724001008001b7034a348024072bdc006e495d900004364a28000815e998004801d968004c2217300014081e70700089880402e5bb8017a4a399401ca080024b03aca0819202f89c00820828387000b288048a01058001e,
  0x144624000e107950001002d210006c08005090584888008080022d009cb8800a0800259020e2c8026a21ac800de9d7f74000c08006b91c1f0c801608003b3004098804e0800151032634801a08002f5004bf8802a0815391000f1480764ffe780474082083f0002708024080222b09ff788488082958007c08001df1bc720800c1083a8000226c1140042080033b02cd40807e08206ff000394801226a920000c08007371fbc688004080024b06b4008018056d30003e1146d400100800f29007f4480908ee0fc0074021cdc000c08110e100280c802a29e1c000041432080174080079f08a930827e123b9c002a08000431ad38080300e91a0002e08000ad05910c80060800c111d88788062084a35700028c8006053438003008059990007d880940800bf500186080d208000df06bb5c84c808049e500033c8014080217d0b5294805404e4cc0010082ddc300015c8032,
  0x803a4b0048e080ba073ba401d808001152520fc805a2768b8000208013eb37bc14805801de4400920817300010080a6f100b2508032083082d0005e4800408008a50124a4807811129400de40495802842ea2d00132136ba400040800851006f8480360803c97000c18806e0380fc007e0815aa5002680805e04553400c808068030166dc807e080125301aa58803c080268f0011c0800a144744002ca607cc008e08018a702b72880ea08009ad5fb2cc80ba0a34d0007202958c00063e2b000002aaa9f40060307a44004c22f7ac01d408039af00257480f022a3c4030e7996000130080017b0527a080f223657c00e80204b4000c0801f9902793c806202c7b0006c080162501db28800c052a6000100ed600003207cf54005a08009d91bc6b880460818d7300183c808c0cbb84002a08019cf018d308022,
  0x8005c9d671bc83b850a804006c0804b0d000474800208006bb00aec8804c11dcf0000c0800dcd057dc8801808000a70262f880440889cef0001008012080e6e300026c80280802089001be48044080019104c6248004080346d006a5c80021cc5580010082841d000078804e06b3c400060810c1f0002108050082bd8900013080647f02a800060803b1b0006cc802c49aecc00360804f3f00ba388082080434f005ae4801a080a3e7003f4080369570ec00040ca3a4001e08002d70060f080200804b0701aab08090047a1000484b406000ac080685d0004c8806014f778008405640000080f81700034080ca9d000438807806b148000edbee7c00281b677400fe08132830006d081bc08a90d900003880e40203f000301d00300156088964700010480580800fbb00f11480420810f19000b10801208006a361eabc802408480400660800097c6fa9880180214380014,
  0x2c7e9c001e080074511309080120978c8d0000148036219e80005e0826d6100027c800e08013ff0064b880300aa078000c08039bf0034108058080a7ab00078080a408b09d500003880100800eed004f38804e025d1c00140d9ebc00e208f50e300003080541574b8005008001f312809880060801a17005584801c0801337001434807a03eef00028080001f6f36c0803c02002800ec08030790005f081980805c3302b24084a81828b000c205542c00a80802a2500118c803a0800fa70261d88012084b331000234802c0805df10031648006080aed1003c2080400803167068ca0801e11f8a400060800b51170e388006c1fa7c00620807361001288813655f704006c081c6bb0005dc809e080258000601a524001219fda800484d7c9800280a4298000656afcc00c00ededc0048180001169a7ac803603c390005a02afcc04be03af4000c6,
  0x4e08100084080281b03124880420c1ee400a2080143334c980805a0f7b3c00a208000f1080019108c26901d40800097117a2080920800eef00155c80640800f0b00e4b480060854f950000d880a4026620001e589a2c013c089a1fb00009c82603442940084080052900367c80040800c6d18374480420202c8001808009ef279168802408344470002a0802608024b5002144800645d688000c06509000d2080100f051964801c052df4002a0800c5f086880802030de40007e0802dc700428c800608007790090c8804c08003735a23a080c00801e6d026b20809c080139d00199880ce0847d7d00004480c40800ae50014dc814a080f5170000f08086022acc003c09b73404fc080055113914c8068426194002e08001d30165a88020923d38004c2d2610000608026d5076d1c800e08026c90dad288010081f4ad0001388060283728006e29ed84005806527400320807a05006da88036,
  0x42d630004c092463f000018806036d45800140800527003df08012099529b00001c80300804969005c448052082be89000228808a0806bbd00102c800801ef1c0022080077906a800800808078ad006e508012021e9c00600809787002c5c80580807b3b01662c816ab26208057608003d1010d0c802a40a6180040056b98001870e19800261fed84001208043bd0057c880160801b3100873c801408000c705c29c81da08000df015620801e226b4c003c0c094c0028023d54008a0e3e08003208054e900099480100842e3b00009c803c4b32ac0048080202d0014dc802a210c48004802b7880024063ab0001eaa292c00080800cfb0f218c8042080015b08003cb044681004cc9f798003c0816f000180805bd5018fc0803c08010f3001bd8802408013f300708080b6143aec002e08035d50007388018b37438003e0802867007ba48012080352d005a0881cc,
  0x800a81001f68803cab4230003613eccc006c01dcc4001e08007bb26c61080d402bd3800c40367e000c614efa4001813335c008c4cb5cc00100807dad007644827c080364d000504800863ad3c00c45f979c00140807e41003574829803ce9400f22095a00006cb6204003008359b900004c8016080970d0016088036080003b08004a3066ec500260800313136c108028058c8000800525800288021c7000c408145f30003d88080080373f0147288012080099b0094fc804008151cd0018b480142bf27c001008006cdc0d35c800208104f90001d880dc347340006c0800935177708804439afa0001803a130000a0801fb514cbbc801e0f6ba000240800a93054be880fc34b66005541c7d28005a08045bb0083bc802208010c10c228080ea0803dc902d8f4800605b7a0000e08005d500fc6480be0801dc500286880c608000d308000ef01818d00b6,
  0x679a18002e025ee400560807de9001090802a153c4c004208075a1004ef8800a2c085c00180245ac000c0d8c3c001e1e48000018080297502c9d0809c11e878004e080b24900018c801e1857c0000c080394d054d38801a09e754d000014801208029f306f430801021f51000720843240072080009d07c33880420afaac000e189328000c080fe95000770800608004d5009fc4804e08003590092c880ea1fe37c004604fa5801dc0930d2900001084740802f57038648822208000bf080013305e50501da0804b0b0011f0800c6072c80052081f74500020480260828d5d0000c8807088e7680008062ea8000408e8be9000030803808045a30033e0800a080157d0050648014080236b06d7cc800a1909b0006609ac1d100000c8024be1b2c00180800097017e14803c08004632250e4806c08002dd1beff4803c099e94000c080b48b000e6480060801ead0043e0800c,
  0x8013ff1907a48006080663b0014b081080abe8000101dcca003c608021b300b25c800e04e8c8008a08012df00721c80420801e0b0049a08070080611300384080200808e8d00040080341c1fe8001208019db124b9c80620800fef0023f0800a45b58c002c2cb27c0006080089b00d048800408000650269708038980bc0005a0805c870019dc80fc8b1774037c3365f4003c0852f6900009c8044080158300b92c8028080018502c784806e455f30001c08005fb00ba18802602de84000c08a124000a0807861001a40800e1f7b84000ac6f4b0004e080052f08526c80ce4d0428000c080048100f8c0804e0bf1ac0004d842840042cd8bb8001808028750408788008080035b02fdc8800a3716940044080032b005e0c809a01bb28003208016070028f4807e08007730c026880ac08000c108000e529f31100320b057c07d20585a800f60801c8b0fe1fc8032,
  0x9797a80070083ba170003d886ec0811b81001d208058080c0910018f080ec08005112e6a988082080835d000f5480780801b4f038bd48020080179b2806cc801c0809a570016a48038080029500556c800608081530005f080520821e8900018c804477b834001c0804d51002a3c800c0921e40096080103f0043f880143c2da00058080037702db708090080243d01dcd0802608001a500f6f4801c08157b7000d1480320801597000b98800408002090083a0806208d86f500001480300802fdb00061c80d804c2640004044ba401580803e410160f482500801253000f2480ce03635802320800b2900261c801e0800c77025848803e02d3ec0130086425b000024828e08001b70394808048cdd1300008078a600010334a4000480858d870000f080724414ec0038080020b15cee4800c081b3e900064480160832bb5000048806860e63800040800bcf00774080660392f40014cf4cc400040802f050029c48014,
  0x95175800d008002f500a2d8802a080048b08005b3003da500260fbb18001622a2a400320800185014078801c08008cb004ad080ea0824613000264815e0805527000580808408fe1800580800c917421e88014c26660068e351c54001805bbcc0008025a8c000c0575fc004e0800b9900e0f0802e0db4140050080086906e404800a08004633ca38080b6080a1c500079480280800097080018d0a38cd00660800b3f0545588030411f18008008005bf008008802e08024f50020f480180de834000208000c708002810142a9003408000a7080028d01d52100ba08006fb0cae2480020807c31004448801c080006506d5f0801a077fa400426e0168000408001670114f0800e080e76100119c800c028ce40030080f13700543480460800199080020b02cbb100508cfd500042080195b006b748012080006508000c51242e900420800277021a5480420388400004080e3510007988002022f9c00300dd0b40070080006b0800175086de5006e,
  0xae494002a08023d500417880cc19400000460800bcf002a84806201d2700064477e280044080bdbb000fa081ba01f7c400ba01cc6802f4080179b0427b08042084b49f00012c802a08022850492d8808a08007dbac199481020314a000420801d4b002694800e234e000090afc2e000480ae1d0004c080085d086718800801b7a80174085bde3000140802808056710002d08032080013d080080f00b39d0046129a80003e0805e27011644805a081c2010006b080066438d4005e19ed68001203c7bc0020085627300005c802a08008e9045b9080d244bffc000a080013d080037700c1390686b8b07400ae0800aa90028708048080029300d660801c082b11d0005e8800cd03d1000780beaa0002a08054530039b4800808023c90eee1c800a08001990cf468805a065acc000210ca90014808004e1301920807203b4e40044080b15b0001fc803008005fb1c08f4801e,
  0x803a31001e3c80360801609004800802c01d0780042091918300001c800a081cba70003308008080024b43f700800c9f4e98004002d198003208552b300003480060a9288000a090134700002480364604e800020800493064ab4803c0b451400340ad01c00120363300008705e6000c40800175073ea880600271c8001e3f9f6c00b6574150015608bc9570000448222692080004008009e301350080bc0b766800e4080c8270008c08198080051b0270708390081314d001a90802208000b50b83a4803270175800100800eb753b4e880260802b270054ac8016080002b08000472346f1004ed1facc00484df454000c0872977000024800c0800e8f0e75c4804e08a01800240800eb9003f908036080975d0002ac801e391938002a080a10b000f9c80bc23cbb4001c08012470b82cc80c63164280092045bcc00186e34f40034088cc4500003c8008,
  0x17c900009c34322801da024a6c000a96ae00002a5747f4000607fda000140800449093e688016082445d0005c4801a08009554dda4880060d34cc002e08002413c00f08032026cb400529e161800322e2e5400f61429d8003608052e5010d5c8010100002b576dbc8018080019900aca48030080201b00605482fc1e967402e085cdac03d2120060001808000c50374d0804808011c50046e080560804b650247ac80160804be30172688014083a7470005e080100811731000900803213e1ac006004f43c0022080202d02efc88002478d6c00400808a0b006384802c0801aff0df414802a0674a8001c08000ad1abf50800c2cd37800020870feb0000c48006036c080052cfa31400500822cc900008c800c080504500136c800669cd60005408201ad0004b880ca0800d2d0016ec8180037d4c00a42627ec021a05269805be,
  0x8c8309000050803008f0b0002a1bdd0c004008081a7008f4c809edae4c00006193ccc000a08824cf0000608056b8744c01bc2408cc01da0a4f68004c5aec700006486c6c005a078e700024080022316ec4880bc0ab4d0005208000673277ec833e028c3000ea08048b9001a24801c080015b00acec801a080114507511080781e48e0002408001eb04cd98804604dde4002ccf7a44000a0813b2f000660800c086cdaf000078802c57fef0009008006d30033708040021c3000486c2b8000320804451004954804c08000a301c1c480e40800107080024101434d001803fb340008977d2c001606a8f0007a02ea74003a6d4178000208018eb0218448004080568300b7e4801e8ef56000a20d668c012608002bd009ed080e608015bb19b13c8496533718011408005c9005010808c0804eb50004288036be871c0036,
  0x80052f1a2df4800e08002391b41b0804c0802dd30029b880980f45c8000a081ebc9000444807e024df8000e01aca400640800c3105eeb480c801f4cc00e82eb1ec02cc041a14012a0833e7100055880960a980c007ad2ed080016082d2a10009e481f208050c9001d88802a08000ef07ffd48002080003b03dc00801e08002f9047d1c80360856ad30000f880f608000e303bf44801808381830000ec8024080b95100016c8082080005908006c5044b5102722000bc001e044110001808001c954b8608036091cb3300004c80780715dc00240383bc00040835a2300072c804818306c001e080dbaf0007f8800e08016970023e4802e01d010001e05ebb4020001e9940364091995700003c80080a186c0028111fb4003c2e0ecc00720805b8701a91080960806e33016554812c0800eed002f04803808116ab000fd4800c105e3c002a09e9733000010801608002810063fc801a,
  0xd7864c00be08004c7007e18808008002871d21d8824408f55000d20800bdd015d14806027939c003280fd580238080220901465880600801f49002fb884ac15eae00004080010f080025902c41900026522dc000a286e00005c080002b08001a30ae9c900060803841001ba480525c36b800080b1cd87000008801006ba78002408000a3036f60801e08002a101ba44805c041f2c004862bad400061e3c500018080244d024b2080360806c550148b48024080abfb00a3b480a818de4c010e0ebfc002c203fe6401460cfa10006007a210010601e2ac003e080024100c658843608001eb0800281043b55000608808af0000908056d0aaa4002208008bf0058808074083a2800069af894000a08003e5080040f0090d9000e16350400b87530cc000e08000c1017d1080346ecbf800920801ca5003e4480dc12cfb4006e080065304d5d080661037fc001c,
  0x58ed401b003325c000a08017272293e0804a083212900025c802e08001fd007cb0800c33c168000608302b3000084805a0887b80042080223908bd34801204b210002a4c54740032074488005e43fb6c01a408010852cfae480060dfe48000617ffac000e0802141069740800608097eb0004c4801e08002a150462880460805617004e0c803e08083d50002f0803a08103ed0001a48018304914002611ca80002a080a7ab0023cc804e08023ef0007708058080050310bc60804e0802f09030594809c080538f001014806217c9c8000c080026b5af6b08036080198104c42c811408021350014d482ec04836c00e4080047f0105548188092e6e700002c816e87085000180835a650000e08034019e7800120804f070315cc803008000b3492c6c800828360c0066080044300c508800c08003df0b78008010080052f004da0801416b568004c258ba00018080064d004170803e,
  0x80c2a70026f880dc365280003003cd20020a0fd4f40024080f3d100018c802410c914006e0802bcd0298a0801e02446c00422d4e200018316790007e0800bdd3b00ec800408006ad7e82ec801408001b715e3e4804e083cf8001c080bc6f0013b080fe085631d0000a480240810237001edc831608000532d21c0806c01e768006e08003d748f3a480420d45e8005a080582701343c80cc0812cf700088c819c0806b05000bf4822a02def000400800da305fe5080067342bc00180808d910001d48002671bf0006c7cde2800dc0803373014a60800e01f2ec005804f0ec0026082f55500087880180871653000068802e080918500045c80ba08005d10a17a880c80840e130000b8817208036e907b09c80180976e1300000c801a0800745055db081980e93c0002408095f900161880700809cf10037c88002080f2bd001d8c802806db24000608002bd012d0880b00800167080041b01cce90522,
  0x80501b0003b0814408002e301037883406411d800a4080044941ba00802208170bf0006fc800208006651a3158805e0800511005c6480a20800017cbef0882a808004eb07ed8881ba08007f700879c801a080e8db000440800a160824000e0801e3d09a690801008008270c4110801a080007f08000e30e6c9d0018050dc4000a335988005a0800551929c4cc00603f2580050080029300d2388088080024b0070f8806c7addb0003808023e30252408060080015101018080220804b3b00a22480fe047440020405f108004606cce400120802bfd000b2880384666280054770f5002221d276c0034b34d2c00509d7c540096080ede30003988370033798000c089400001a1452d4002a080233501e3e88076080686b007ee4802a07dd480054080566b019a70801821b760003c08016d90342788024080f8710001208032c952dc005e787680006601e654003e,
  0x80127d0015a4811831374c06f819b8bc01c8081434001216ccf000166273fc001208049b5002220801e09a473300000c8050d97f84006a0af170001469e668006a0d677c002a0801645001560800603c234003e2185b8005e0472ec001a0c9fb80036082d69d0006648082032e680036080033703a3d4802a6498a8003208056ff01fb94802808000f100ea2480860800dcd1d6188808a0231bc003c80c354010608142c900036084e00803cc700a92080d808001070194d0802401ee5802ae9c37f400121a3dc80004bf5ce0002410525800500809b35008fa8803469a230006815d40000720811e6f000364802a080835d00c3c8805208003130756e480e440b03c000e0800373067dc0804e08030fd000b14801208012cd007a8080c0073600000601e634002e0800e2f0cb4d880245714d00080,
  0x8004fd0e933480066749e8001a01bb84000c08000df021c2c801e080051b621c70801059eb3000380884547000020802e08d36bb00003c801408043e10146a48012167e88002a080011b56057c808e080008b080013d15af0940060acac8300000c8020080229d000c94802a2c71d800480800449016388801202d56c006c0800989030304805401aa34000408086ef005c04800c0801763008d5480a208001150160b0866e046da4022608001b10b0c888182080036d0047b48010080085dc3740480140803121046a14803c04dd8c0034080667d00042c801207f0f80072080010f010d9480245a821400681138e4001e067c60002e08000ad093c9c8002073ac000060800d0f001ffc80540803db50052c48010221b8c002a0800e9b12adb8800e0800a7501a4f4804201ac480066b40b8c00062c72e001120800c5b0016ec804408e65cf000014801604b0a80044080020b0256c0801e,
  0x899d7c00060806601003910801e08000133f4d8480a0080142f19b02480aa085bf2100008080a6080137b0c85448210044c34008a080035f6ccf008048080006d02b8f0800c661f3801f8080022302e45882b4080010700eb008054bbc648005e080071f0065648050a314bc001e080badd00034080040803ca703c5b8807a0667b4004e46ec58003c912b50006a080109d00a0d480186a4724007a0837f21000248801e080bcf3009a94804608053b90006f080060f972c007a0801105026db0800a0201b40006080122b1326908002080a5530023b4805e2272b00038080025100a1e0801201a5b4001608003550c3ff080c80802add017d4082340e14a800969d807c05bc2f5be40012030ed0001808053db0253e080d8080052f0039308026c5d1fc001672b98800cc0800fd3004f20804208145f90004ec8002329ed8002e0805e2b0004bc800c0800eed00d4948030,
  0x8005270047a08006081f29500041481042523f4002855eb7c008c72b2fc0112668040014c028eb80042080015b06573484da0803941048c708012036bb40012080025f005d6880043740a0002a08162c500015c801807587c009c0234fc002c080e5cf002d4c803406ea3c004808012b3027564803c02955c0038a2d4540004085bde900027c8006080f8c9000a98800c080001118d08080180800167016b308080080024b006af0800c0802e850012888010ab691800b40803703007ad080540800679009a68810a0805003001234804e0800b230112e884500802ba30009f883f4080336702bf50800e071a7400160829b81000348803c0801349087e10805a080050b00416480120810f510001f880c0036768002608010bb001c94800a09147af00001880380801867002018802e0800335080035b00b8ed000e0804705004550802202139c000e0ba550001008017b30c5c70800c08008f90a9b78803e,
  0x35fd84000208003ad0ce410801c2fe758002a044844001e3e0a78004208d04c300003c80900800acf1338fc808608077ef00d17884800803497037d9880700816145000888804808003471003f8800808010790033088010860c88006626e29c001e080293f0ce8b083240800ce5004878800617c6f4004a74d0c800d80c5cd8002808020ef0076988050096fc800540800ddb0f00208024437768001c2a5be0000e56be140060080115900ebc48024080052703efb4802403f674003c119734014208780d900010882f008088210002d8800a08001eb00c00c804e0806485008ce8801401f000000649f394002e080309105cd48800e08036590005d480d20801d710bba18800ab5f0d400029ad6c000840269780066082f0110000c4806c507b6c00ca03198000780807603007b30800608007c9004c2c8026080031d080033b01595901620936ec000a,
  0xe645c002a08004ff764dc880401fcc6800124ad44400020666500004080709101ca2880540800683009cc0803c08002837991288066072b34007e100002b080006d07968100441bdcd8002204af04003208020690008f080100801dd7062310803c0800fe90132a8801408003b90c14f08006082026700013c805407ff54007e0803ae5006320802408993b50000288018c02108004008005fb0eafa8805a08131a1001b84804208003c700975080da08000bf05077c801603b4300104080429d00095885ee080074f005a348150082a26900013c80d2087133f00008880425d6b9c002208016d31e996080320800617018464802808150f700033c800c080c23f002454805422a81400540823a71000144800e58619800341128c0003801cf7000780800745004a6080520800397247d94804408281990002e480120801a2d041a708070080024b2cd5d0801e01e834001e0205f800842d8a30001e,
  0x4265400020805c1d004da8801808000950f1f5880040804b07002f40804201d28c003065282400420833a8d000048800e0800cbb001c6c801636d65000e62739140012080d12f001820801c08000a7046b18807a0290bc0046080050b015eb88030080023300e178808a080082917d69c800c08004250870b480200427c4000aa6d2c800600804e35009f18870808197bf00238881b803c9c80024081b893000080803c08d4d8f000088801c080b903000750802a143ed4007466074c0004087889900002480500694b4000a0a5648000808028ed002de88048080127303aa1880180808a77000fb8802e0a4ebc0014080b6d70019848064026d24001208040df002a7880240801625001dd0809c2bc6c8005613cf7c000c08aecc500001c80424b0e500006080835700671c805895a60c008408006bb7a7bc48194080028739fd6c86d60ec0e8009c0800709009c00804a,
  0x4089400700535a4000c0800b8d0077dc803808009a90065cc8016055b00001208005270032dc80140800fef007954808a0af060005a05595400060800b650a65a08090080041901dd40808408020650197a8801c0800049031680806e0800fbb01b41c80e208029ab08c5e0810e6416c402f40815ea7000294801e053520002608018771056d4800c080277f0271dc80a2cb3408001608001af05cb74807208027950178f8802008001b70187b8800a0800b5d022ca4805008dbbc012010ff840282144a10002808001fd032fa080023a411c005a278f38006a046d4c003806b89c006416e2f40044026a94000a08000474f7d00800c288fa8008c08008c3009b908064080006d054c788060af52580020027d18010e087264700002c83f07c8094001808062090004ac801c080d7cb0002ac80240804fcf00a0bc80180abe9f100000c80b408321910002348024,
  0x8005770837fc80500cae2c002218e05800060845bcb00030c8044246214001005c2bc0050080076d110794805a08011f502b01080cc08a03a300003880c008003fd033ec8803c080015b022ba08046080217300954c80c60803bff0004f8801ec14394004208000670aed98801a0677b405b2080d26500571081c2081b9b900145480ea039668002e0895eaf000024800c01b9540018087bd5100018c801e0800427101b08804e04e09c0020080b26d003f4c8010428f4c000c33c39c00020a2c20007808174230012b0802e080004708000530d3eb5011a082ba41000060803c0804f3f02662880660809df10035c4801a366b68001e080074b2953c480040708e4000608000e90700f8806e08041f30027ec803a02a0180072080048b0034a480961b4b1801dc0504800034089dc6d00007880660801229090654811408010fd0012cc82c09c909401ae080017b00c10880320800ddb01b7b480a8,
  0x835d890000f48012080071f01416880280800137080020900d18900c60802c9f035a3c80060800455034200817a06077405eeafaaf0021e0af16c008401bf1400061a9e60000c164458001c0800d3f003390802a080069d146cdc803002844c000e02aac000040805f090014e880a4080022d080025703b1d100dc9e4fd800080802c3501268880940801c27000a808042571554003808009f51035ec80120803d4305f2b8802e035e2c0006080011b0800347011d0100481dd6f0001a08008410068a4805a08039ef00140880fc93c1f000be0800269008c648030130404019e0910b0f00004882b43be8b003ee0800e090d9b0c80b608152e1000b9880341d03a0001839b550000eb31d94000674778800360ef6fc00060801885004cf0801603d89c001e0877c3f000168802c080146b0075b0807e2349d400220800fbb0105f0806008023950039308036080006b5bf2548024,
  0x80049d00518480920822dcf0002a8807602442c00480800301007044806608001e702c3108024080187f1a2698807808003e5994128811408004b10b367082c00826b9d00011080e28ba3c40018070ca400380807d3b000c7c801008315f700021c801e03dd10008a04bf540002080260f0043a8801808022e500b468808a239a1c0010a6a3ac00aa0eda00000c080445100f7a88046073d34001208038c503b3e8814608009eb04651c86703b99f4004e08002ef006f90807a16a36c001e08240fd000400801c0800e3533a2488110b021c800240806745003a60802e4d7b94008c036d7c006008042d300071c800c02a59c006641c7080094080025f080051b00ada10024080012501f488800e06eeb4000c08026590009a4804208027d10028a0807c03c31800540800b2d051a80807416b3f8002e08003fb013ac4801e0800199359d008030069a200014196bb80036,
  0x806113007dc480680cee7c01805818dc021408e0b570000248210084494d000054806e01ca3000be06083400120807a1b001950800801cb8000461a835c00540800515022b9c801a0fda1800460800b9900912c800c0804133000ec4806e08000fb08004b10101a9001e080047f070594801c0823b0f00039c802a08005937075b08026967eac008e14a258000e08099bf001de4816e08001b7030890802a080253d0018d4847442281c02b84ef554000a16bbd0002008002e7005870801c089853d0000488108dabfc8002621019c00720467c8006410839000140813843000568802e20cb8c006c0800061026cc4807e1b5718007e083964000c082d45500006c800c0803079000b4c80080803f370046048010187cec0036033390003c1ad798006608d90d3000024800e0a15915000010800a0800089a2647480360800af1001470801a4449d40010,
  0x80da0b000b40805c0801ae3052b58804c080018d19c9b0828e0812fe5000444803e088a78d0000b8805a0813d83000b84803a2e81b00012080103d00fb7c80c008007e104e51c806620d0c0002c258418000c082ae8f0009b0804ec6c3a4000608007eb040fe880a8080524300f1d8800a080026b74b17c801e08024cb00898880b0b8497800dc0802605003d50800609e1cc00082f2fcc00240804d650140cc81b473d2ec014005d9ac0420080023900c9a48142080398302bc2080ce0449d4002408029c300308c80040801d3f0016a4804a1249a00016082368d0000cc806e933c68004c7a10c0000c080078d002808801a0a0a44005408176cb0001b4805208001bb0507d880420800071045114801224ac8000500800061408e60805a0698440084080115f00c4f480b80800bf50019d48026081e611000098816008019a3015a0880924721ec0046080033d00ee9880805ace08006a,
  0x10b064002a146b10002e2c95d400720806f7d001530803c616ed801b204ff3401c8082c8f70000c483d24536e0006008010af002c208042073bc40024095894003008007bb06455c8034080037304f524802a080079f006d0880b64e739c001c08011d705d5dc806268f650007c080040902bc3880308b7c58000616e1ec002a0800481151e18805a54836400540800b47024744803030d7f4003c02aad400480bc70c009e0805e85012ba8802e0818e6f00200481c8090b09100002480422c8a580090104328005008267490003b880f40821fe90000c0829608185270020e4806c08001eb00f28c800a08009a905a1f8803c080349700b9d080785555400036083093b000264800208002770cd610800a1563e401140819eb3000d5c80e4080010f07a4b4810a08024df000a1880ea097744002a58fcf0001610569c00020803a1f000f208010,
  0x18cdb000320fbcd4003a21bb08001e080073712c50480d20800eef0575b8805a03d08c000208031ff001ae0807058c080001a080c8290036dc80040801f9700708c806e044b1800d008011a1015a6880200800083080022d0a865900d008172d5001f6880140b11c0005e098a3c001401f78c0058080b9d10001448006080006d08000c70290a1002c0800aab672ce880340804115001260801e2bd934011c0eacd4003647d5800046080404500122480a208029f3005970806228c98400be0806737001170821e8ac8e401cc080172700621c80386acbec002a0800dd3004868808e0986d8d00002480860805da3000bf0817471fd68012c01e9b0005418353800040814e610005408060080115922e000807e31f0ec001263fd200036ceab34015c080008912f4bc800e1b3e2000f00800ac102584080f408013f301c8788006081125500249c800e8ca0700036,
  0x8030e500de7c8028080d12d0002dc80060800d3f088cf88020081040b0051b88028080fdb7000168800c08002ef1c34708012080069d02b5848096080ab0b004380809e0800fd9000e4480464d35080032263e0c00100801b4f01323c801a08037a3002300800a2d5604007a08000e506cf08805a04e044002808004eb08006cd0059f5005a02874000260c7f24012608005e70b0498808a128074054408000c503e09480660d2840004e08008a536900c808616c598000454e1f0003e0802a0100085c80d00800293cfe82c804242de30009208004a92b3acc815c23958400220800e4b03e550805a0803dc10076448060080d27f0011c4800e080467f0005c0800a021f540050080019100a1ec80340207e4002cab80fc002a02e6a8001c08023b102514080a4090d78013e080028300696481da0809ebd00060884741772e0003a0800e870022bc800c080006b21d8fc801e0652380024,
  0x81106b000a60809ad70b44001408a44c007008037ab04050c802672b0d8007e0800529006b848046031cb0008402fe6800a2080033500aa4c8060080048b21d404802a4b59100044080227504a0c8802e0812b810010bc803c0800161012c548030080103f00153c8042033d5000de02c574038c0c069990000048052080019102e24880de19e5640002b40598013206b0bc007802065c022608000610800065284629001e08009a300f21c80084c99040022cd6f9800980802fab00ccb880720f16fc00a0396eac0024562b54003628ff8000181540b0010208003f506dbb480144a086c003608005770028b8802e05cb5c000801e7b40034080009510f5cc802a0aa13000020805e390030448040080500300041480863ec80001ea08008f51b087c85de0802335000f10800a0e72f4002c0805873003f2c801008000830356948008,
  0x87b63700003080a82f808003a40814281000cc8814a0800049371b348108062bfc000a08000c11b318080020800ae705a5148058089abc500006c80b408ecdd9000024803208028d9006a00811ac3661c00480809bbd00d7fc800a0803d750031c8802a4cd19c00740801ecb014b7c816808001b708002390196cd0004080115f000fe48018080496302034c80320800e9b09a5808016080c8e700120c80360802f570204488006080011516301480360800425006b108072080050b00620480244020fc002408002230fa5b480e4137ebc018808022db0007948180080025100ca5480ee036798002a080017b01c11c803c080422f00042c8024a1502c003c4a4da40044afa17400280212940018053b5c001208013ed027c9080c2080285b005c74812c2f5c6c004e080b2c30015e881020aa10401261d196800d8080045d0080488034040f50003808c162d00004080dc328308009812fdb8015c,
  0x5c810000a08016eb06ae0c802406c1ec0018081ce6100078c8042087780005c0841c4100053880100ecbc80014080113901e38080a00801f0d00b94080722c871c0020082bdc900014c804e15a780006a1df99400068825a000300800d13013a408006100004fd02bac8002227810012c080146b0cde3880040811fdd0003f0800608000f105c5bc800c0836dd9000144801e0800e7102cbb0801208004fd0042548008080070907720c80dc0800329009fcc85e808001a507461c81440819bad001044808a08003e501e6488056372bcc001608000ad015cc0802a0801d1b0037ec802608000c108006a1016121001218881c003c08029a705fb9480060e4dd80012ae5c5c001c080075700f30c82700817437000b34801408003ad00bb7c805e207be8005c081768100046080520278040092080737f00027880403b0988000808cd98001808004a30040e88024257fb0001e0816e9b0017d48022,
  0x800d0302fb50808608005d1033ee481bc0800883778534824a080d8fb00328880aa08087c70055e4803c0d418c002409b8f6f00001c801201b4000070080002508002a108e0e1008008162490024a081d25da2e4003c7636a4002c08046e50013ac804617712000ec08004e109f4a880420bcd7d1000004801c01b3e400a208039a10044288026022aa400660803127020390806a71d1bc004e0805abb00084080a25020bc000c0800b65006264804e080ffc70002588012080154921e91c818c477fcc001201cf6800562e564c008265c538003e0801afb007b3481a2080015bb64e88801e3506ac000208015c500737880dc08004eb00d200803c08607f30000788086080a80b0002ec818c088bba10000dc800a0755d0058a07fe6400160800f4f032910802042e27000660a615c001e94c7780036146624004c5651ac000e0802225001aa88046080010102fb148146,
  0x802fc3060b1c800c080f2650024b4803c042894000cc8414400540800cc700858c801e080013905df608018043dd001860800623b8a9dc817c080050b08005570094cd00844d053c01da02c4d0004214c1dc01020d5118006c0801a050c58f0807008d5700038080078dab368080100800dc900a920801805691000601605f0005408000ad5144288068019cd80010c963d80048100000bced678800e089d7950000a4800408009f500444c802a08003df0147308048082c2d5000840825a0801ee3003be483c020570c0178b528f4005a1aaa6800120c408c003e08018ad001748800a07dc94002a088042f000060807e0f1434001a08008330204b0804608025310010bc806c0802363007e6c803208018370091b8803a0801105041154804e146c58000e331a3c004c131cdc00325122c000040824c79000d08805c2f1680009401ee580084,
  0x800dff002150800408006850809e8801e01a82c001a08004bd0112a8800406cdb000660800d13009e34800c25c494002008008f504eb148388b2f524016a08006ad159898804e49fcc4004c08009c702223c819e3808c8002a1bdb5400b40816ecd00012c800e03c4a000100800b510133808012cd7ebc00508d2ec400520802c93000e888014080051b0034d0802a09fd0400580894cc004a4c58980036080ac61000c0481a8080e42b000204803008001d311c04c80025d53a8001c080002f080010f06f9010020080131903e8c0807608000bf08000fb1de2b5003c39222c00365db7f0007e080011b080012501854d002c080035507e67480e4080d59700031c812008086d10011bc81560801aab0b40f8807e08003f14ae7d4800627dea0001008fac000360f3f2400420800b8923235080440800a7b001528805207335c009e0806a6901d438832a868984000a08000b55a1200802a,
  0x801877031f7480fe08080f500644881480e338800240858799000060800e0803b9b000e0c800c0801139001924843c11e1c4002c080bfcf00092c80940e093400140574f4000c5dfbe4000a082d5d500012080320800191080036d00ed7500069ba610004002871000440dc4d800480a93e8010208004fd003df480d608141a3001b1880a80802c87003018805c08003ad1164a080cc0800755706f28802e168894001a08002dd005438808e09ec4c02cc0801f4b00433481f685450800b422af10023c08000c708001a5017de9002e08fd6c00b00801421084a048024080246b008b24800a0800ddb7ddde0803001f200003e080028d0090c4803c0800fe900139c8064129f6c006817c704009c08003df0d889c803a08092e700088880068c5efc0012080094f50a288805603d624007223f06800101f471800a20800fad008e4480aa08000e920f5d080b40800d1f24362881bc,
  0x80031d0059b8801808008e905d3a880382adcb8002e08004d5046c2c804208009770a5e88802a08001b70082ec800c3bcd0c005a396bb80018080215902d67880360800b8900165c80247e89640068081d69900049480280805f77005e5c801e100007107534881f20addcc015e0805c5100dc2882260b214c006c518a6c003208000c5065bf080542b7878001e0b4e14004e443db0008405ba38001601ab2c001801a0dc00324b0c28004204f2c401a8aa3c9401aa08000f1062d008062082e7c000a08a4b8500001880200801a3f005108801808115070001588142080d3550006cc808c01a914009402d684007410adac00300807f390099dc803402289c001802d27c003e03ae08002209486c008c0800607003e2c8064080010706afbc824e9f545800ee322884001e080004707a7c080500809cf10015a08076,
  0x804a870061f88030080317f002ef88002080051100c8b48012080be27000890809a346eb4001e08028c100ab60803008002a108002dd012481006e04507403ea10fc90000c031f78001c08000530a3f80803c080014b0c45a8802a0b94b4010a6aaea0014a0800b6f017d2c803008010a300baac80fa0a3e4800420acb240030080095f004134800c08003a100438c8026083269900031080340267d80038a400d80004080003b0b2410801208000ef016b24801e080013908002570212110024080022d027558801e08083ed00e99480a2080016102e51880500865e9d0001b883180801eef0062a8802e0809467000264801e0800d850aad00800c080a075000528801e080274d0042cc80840801763000a5c815e0a9fd49000008807e08018b903afc48084022dbc000a938730002a0801b6501380c80a8080004903bc7c816a08579ad000088813867b7e800180800ce30f6d788024080899b002a10800a019f5c003211e8e80040,
  0x801a2f0724508006082b3e700008480120880fab000060801414f49800ba08076c3008a448016080151f05b428802c02d980007e080260b00e6b48210086aebb00009480540800463c731ec83220904567000018803808001757dedf8801c080569b001290802a01d40c0026026ff00010070a10000e209ee40060304c04002208007ed005b5080182b16400002069304006008001fd0d5b9c809a083959b0000a8801a09289c001cc8d6cc0056162bb0002e53d2ac00ae07039800180d615800840846c0006e2cfc2c04600801297001dc480020816183000220804e026b4c0022080af13004a4080ba01d1b400f22c808801e008d296d000088802408023f30017e080c411fd18000e08000fb1aead4801008bda0f00002480ea080083f16dec88066080b951001d4c800e053ce0001ca8f9180012080a4930006548050093c8ad0000148046,
  0x8036d100a92c805485593c001408009ad0eb414808437aaa4006a0800175030b1080320ae7f4001608060df0045c0809e09306c700001480960800e751b429880043807f0004a026eac000a083682d0000d8802a0804bdf0006cc803e1d08b800582f37a8005408153af00018080a40ca088003602de3c001008005e758323c801e5a7590001e74bd94014a080170f03e82081ce080109d001be4800c24204c01ec080aac500101482760802bf3003fa88044041420004c08006fd002bc8800c02a7b00032080ed5500051480ca080b5690001c8803808023d50048c8807226182c00643199ec002608003ad00ce90807803fca0002a3820c400240800b4704f42480489c078400d60801ddb00544880260811c0f000314800c1cca6c004208000a70e5f60804808001f76a78708028280000735ee00805a20d7d40008236cd401264261d00310,
  0x8024a1012088802e080006b028944815c0808663010fec800c08019790094a482608176ac00d84ae79c0010240f24002ca0f97c00040800ad9665664800801eeec001c08001fd26cff480ba08051490004e0804e0f42b4028a08024d701373080fc08044d702f60881c83e8d4800d00800a1306a548802a01d13c002a08010c90040e0806605f814002c021b6c00103485f40032488248013c080020bc09cc080e0080018d0d5f808130080064d01ef6080184b57f00006080090753c13c80060800d2b1c3d5880120801693015ccc80385ed7d4001e080013d08001df00c869003c0802abb000710802229d2ac00020801ec70034b880360805c77002554802808414a70001bc803208348800a208005b30dc47480820800b8d001fe08020080102b01a9e081e672a57c06f0919f7c0010084292b00021c801217e7700006080109100105c800e09bce3300000880400951a80006,
  0x80002f080004f05c2390020131fd8003c0800bb96161908034080a37900049880300800de7008478802601c87c00480801ab10015bc804e080e22d000410804808000c508001fd048a01003c080ca7300300881ae0810bbf00039c809e08175730007d0804008000490562b080120800a390016ec82d208003b3176908802e080556701f46480e408002a5080038f026d9d0086080273501c52880fa2e923c01a6216f6800220802683001614802a080280302dd20802a08112a50029dc801a03f1e8003c08069d301f2e0806625473400e8080100f4bae54808014bcfc002208007cfcdc2c08062080743f000574806aabd1580032080017b312f5c8088080b4c1000d2c803c082742d0002f48044064c34003a08001b15c97c0810e1935fc0110080026b59992c820a07eaf001c6121b54005a024b10001408017c9000a58802a0809ce300c904801e088b08000408016db051e7080560802b8d054ca480300800f5b09e65c8034080134300189c8062,
  0x80010d37f90080e208007459557dc800e3139600016080013931034482a2b36530003008134c3000fb0802802e500021010b12002fa080110b05864482e208003711f7e088020033638004202110c000a08001bb080035b0119d1000e0851bc900005c800601c478000a080081503863480240b424c001408c85400600806f4d003cdc8022136b6002c6080107300250c80ba0cd1e00096019ec400220800fef0015f080260801f39003e3c803a01ee1000080803c01006320802208009a902c0dc802a1b04c804460530a401c6080f977001cb0801e080358f0006fc8062084af2f00019080480805c3900b1a0806c080428501830880467993d400260800ceb0093508016080632f004344803c080080501a07c80367e52e0001e102744000608038dd057558801e08579fd00003c80020800c772c9d28808e080095f0027e4809c080065b0dde1481580805c1d0003dc804e2a7c880058,
  0xce40c001e08002e70477188008c303b8004e0802fcf00350c808ecf0a50008007ee50004e0806dcd003f4c801639ea180030129888000c08003fd01d790807202cab4008c0a26c402a4081900700021c824c4f2fb4001809004d10000248014080032b00d4a4801c0800c31005424812208022ed067a20805828617001400809161000350816c01f54800c076b408000e0864f2500014c80f417a2c40026bbc768003615c9ec001208144910000b8802401c0100024080038f022cd88010231d38006e0802615000b5480220805d65001668807408000350f0a008058080020900e4f0813204dc1c03d208005932c9f588150b3a018011abc811c007a080088306da8080602f54c00066100002f2f899c80280803ebf013434803e080006108001a52d4b9900700ea4f8001481a0a0000608191690008fc801e0f5398001808010c93951f88054,
  0xa30d0d00000c80420800b89056580800c080020b05656880a8bbf638001e0801c991ab7f48096080013d099990801a2b16840024080467f036f4c800a01ffe0002a1ae50c015e0800f53022f9081860853d1f0000d4844a080580d005b9082702eea90005a04dbc4000a8df288005008054a9000d88801e245a4400a61e1fe000540800e7d007638803c080042d02d480804a08006238fee4c800608008db135320800a0813ae300077480120dc4e800060800d81044de4802a0803d730149888018080644f0223988030081205b001cc880420853bcd00005480547ba29c00488d57cc0038080064100341c8066080fabb000a40804e127e4c0046080008b03e2388276080540d0004ec821205e948004008001c105c83880a408004e10534408018563b70002a08052b10152b4823408003b308009710048ed01da08009055e2ce08030af6540000a807a8c004408026dd09d38480222f01600066,
  0xf051800060804223007634801e35b7e0007634376400360801a030027188012080023b01b774820a041d9002460269f4022e0800d79010998801a08c8d3d00001c802808838610000248002195820003408012fd0094c880120800f5b0049d4804a08099cd00170080240800d2101c9a8803c080120d003340800a031434004e08000e53c6cf0800e06866c004e0802ee7007dc8803a019fec001a080068300c47081c0349e30001ab3008c00480c344c00220ad928000808019a9014a88808433f5f0007e08003fd19b61c80340802e19003f248038023e9402f417b9cc037ea03b5800ac0dae800008071c90000431fc08002a55ce8400540800823001c44804206ebc800d80a4e980008a0dde8000c08007db00a0f08078168e60002209d6a4900000c80380853975000334801c8e2abc0002080080530bbf08016,
  0x86de910000f4800a08002770b8368800222733c0012087a173000040801e41e834006a041b50002a08007f7014d0c80200802653072cdc804622d4300024080543b00055880320d5d3c000408058d501191c80120808bfd0009d8800c9629a000300808cb10003c080cc08498670001388012080ac0900042c800c08128ff000d74801408057ef006bb4800608006df007cd8803c02cec001d808053830191d08320080092b0021b0801c08001a3d8ce58800e0801ead0089ec808208004c71863a8809c080006b3645c082880800425007fb080680800647003be081f2080353300b4148070057924000802c2cc00180801efd009c1480223312180050080107303b3c880780800607033598800a080018d0385448024080051b0eee54800608005bfa97d60c04408b1a9f00009880165f98bc0066080069d73002080620f09ec008a0800e1d01d228803c4d4e3000340801c1319642880a82c0c58011c080d549002ba080fc,
  0x100002b46f77c805c080026b08003370089a50094058f740006345f00003e3b1ba4004018da64013e0800281010098809c08012b3048e10867203fa2c004808033b90091148096024bd000200d6310001608ca6c004a080abc500173080f06ae7f000166e7d8c00020800175711f20801c08009430354a8808c0801b230028f08012083e31500025480460800f590020a0800e1d6c8400460800925004fc88042080008b07347c802a08121eb000960802c083feff000038803c5066b00006080127135afd4803c0877f2100008c801e2299d000183f0560007672279c00020425b0001808013df022f4080b808000c1061ef0804e080ed79000fb4803e02b80800766280a400260800abd003f808024080415904e14880c60802d6100106c857608336310008c082e808140fb0003b080100c5a3000080800bf520df4080b80803ec5008c708030080003d07d550802a080210d00075c8050,
  0x22cc780012080147501deac8004080444b00eb44806808008e920e0c480040807a2700e904802a0812785000210800808011e70322c08048082330b000110822e080ca390073ac804c081ca7b00069c806608019310e7bd080180ebd4000bc080a247000718806002d05802dc5fa370003408003fb122ad8806602dd140018080009d08000d30f4a3502521ebcb800064a403c0006076b90000e080bbdb0005d4800619361800301790d8000c08a9d3300007080040804445000c48805408062fb0241e0801e080001d3b38ec808a080137b3d8510805408162230003d8805008087802ec0800ddb015b708062106594031e3be15001086d79e000d208000a77f08a480240803dbb000b8c80480800cc70c6124800a08001af0b1b7080ea08008db005e5c80080953b5700001c80de080136d005cf0802292aa44001e06999000060807f4b008b8c80ba08278bf0002d0800e41a094007c3ee80c0018,
  0x801d39024848803c083d84f00026080280801e0104ec3080020825e53000064801c0800fad002c0480320805a0100d810811a11bffc008206b6e8001801cab80014081e2d10003e080246607d800ee1f9b3c0002be90d8017a0a4044000403aa94009e0804ed1005140803402cdd800060316ec0032082825b0000e8805e08000c703cb648060080025f0829d4802a080002fc4a1a880b4080179b0285f08072080023320120480d2080751f012e8881ca381e8c00d8122024009aadd1500186080696b0108cc8048080534b00033c8008080704f0071b48006080e807003248801e08087bb0002d480280803d0304e6e4803c2e4db4001a0a0cc00024084f9370002088040aef55801aa01babc0392307880006408000df0aafb8804e2ebc54011008000ad07937c80180800071080007f0271f5003603f1a00010080159100f6c080c20800e8f0ea97480ca1b58680080,
  0x803c290048c081020802531007f5c803c0802803010e6c802ac4e33000300800869195090800208129430002148018081db3d0001e4804c080d891000864844c076964000a75c1f8001808bab8000e080276d001f94802e16fb30002001abd0005a13027c009408003fd109314807245519000a80812dcd0001e08066239b5c000c08001c10165548036080094d002010805c08273890000c8800c080152b000b808010080221b001920803c17c3280050080021d080024b008ee90004a0e0c000e60f776c002e08036e9001bd8801408015c10378b08010080204d00c0f0808c080b66f000268808808411b500007881b208021f5000c4c80183876dc004208004c7028b108082053c7c00ce0802b970101308472164f9400ec08016eb0061b4803628d078003608dcf1b00001c802e036000000608006b9020a54805408006addbd8cc803e01ccf000345ebdf8005a08000bf10e78c80ce,
  0x80819b0007f8803c652c50000e7de5f4009a0805bc900d2c0800c2bb858003e08005270d0c84831c1fd07c00560433a8000402ebc000b0025ea0001ecd698400c4d0e6fc00125b5fd8034a0927f5b000014807c73fc74001207f8480048c052f80008080051b0fbc0880160800517003ccc808008201bf000fac801605ee90006e080560b0057c4801208000bf0800151070e11008e082f9e90003548054081883b00243c807805709c000e08145f3000880800c083ae770002788064043920008c5de67802920811a3b00075c80eca323440006738b8000be019e840008075734007812ccf400be0824f650007988164082f5e10002c0827008018670caf60807008017f300300080060800277864e1c80480824785000ad48062080ff1d0004608084032d58002408000dfa91e90800408058a300c1c88030080003b080016f0721c9003008009070436f88024,
  0x8aafc90000888064080003b080004397da01001a080085d0054d4803a08000b3511f388080081251d00011880280852a1d00025883ea022e6c053c0800c8300179c8012080141b22d4b8803008004c7c8d5688022080368f012924806c080009708003010d2b7d006e042a400040080074f092c40800ecb95fc000a2f26b0000e08938bd00002c801c0801381003804800e0802441020320801e08024af001b34802208016751046a08056080074b03ff4c809a01bb40001e0805a4d01d43c8018081708f00033c80200801b2500ba4480ba080080f08008e1001d6102702ae14002c40a19ac900000880c0038c3800a6080c719002c4c8014186974002808015c100317480723208500024080052f09e868804808021e907b528806203406c0046080067f97aec8806e931ebc0130207abc00b0080266901a20c810808022ed000a5480360800d2126dfd080060825ea700096480580836cbb00009c807e4457880018084df5f00004880240801a871016a0800c,
  0x80257300fb34849e43a5b0000e0802f29003644802852527c003c0866649000084800213fdf8006642a4bc0006080025705af7080ea093464000c0b4eb40046bbeb880068ba66280024374cc000b2080067f335244801a04c558004008345a1000378800640ec0c0006080ae710003908050080cf19007cf0815c073238017408005110bae90804c0800685037488862c08000b50800455033c210004165618005406a830007e0cc0fc001208000470cebb08020135c70004202ed24001e206c50001c0807d09012348801e080043f27fa8c8006080315d0009f0801222e0cc003e080d06f001c30809402a8e80066080057708008ef00357d000e080067f01c460803422f5d8001e0800b930042cc80a20847f890003a880741a819000cc04d338002808d8505000048802024a5e8002e0809d5b000ce480201bc9dc001c08000fb5a8c648026,
  0x1b94f0018a025cbc0038080010f0134fc846208022e10018588028080098f01da788074080f4090040d08052568c2c00180800f6b004c8c801e08003f5080048b0085e1001e0886b33000084800e08e137900006880ba080010108001b100e5b5000407f5cc001808027770029948050083c53b0003f48010080025701e1d480420801d710022c880c608009710057cc80ce445e10000408013431287d8806e1429840096b18ba0007008008415de400804e080014b048da480ce07c4a8000c08004ff037730801c080011908005cf01c789005a02769c03ec0801421019aec801e080062f084d1080100347d00018786420003808232e7000070804c915588004e091a0401169eb3d0026ec7fe9c026a0212a000127f73dc00020806ff5003db8803c08004cf1363c0804008001bbb05440801809a8f0001a0805917014b9c805e08019c7134460801a0e10ec001e080366b0051d0809683edbc001c,
  0x8012df1c02148054080049300fb74801cd1bd64002a0800c7701c620804208233a100056480120649c80098860fd8004e0541e4000c08077cf018de4801c080e869003c6c804259e0c80030135cd800060809ebf0020c4802c0b8a54002a08001f308002e3018b81004c080b07b0074b88030631cc8000c486cf00008081426300112080280804be9000630801e0804e6700071480d402db5400760800b5d031140809c1fce18009e02409400d8451c34057408000d30333b48012647190006608003fb03aeb480926ccaa0000a080010708001bb0602ad0012083a3670004f88092080232f0757e48012080013703e0e0801c08002e3042b58801e080406d006b1c806c0802e1f008f64804258ea50004e0800c610ef3c4803834ee9c01ec01974400460616200008034f70009a08019810010bc801e08007452ea0a08050131240006662d38c0010080c7d50045248032,
  0x2456c0004825f990000c08425fb0004b8802404567000640bb24800027268fc003c07a38c00161146600198080056524c9308030080dd2300057082340800d850afe4882400800fa7002b3880380ac6423000008803c0805cf900bf00803608002cf0b3fbc802a240f4000183a61b0004c08003c796b47880441a0b1000360841683000374806459cf64003808001c9135e14805abe299800340800655002850805c08002bd006ad8808e0804ce70184748074081460f00085c808a080285102132080b403dbe8002e0801583289ecc80325d5dc800106bacd80054091a6d3000030807808003b301f380801a081566100080c80182414d40030080629b0005d4804e0800043080017f0777e1003608180a3000e3c802e080033b28d59880980807aa500a6e8831e080146b00cf4480040d8d8c001a08003f538ced082700800101260bf0821c08096c100027880102d64c80018c8a798001a,
  0x30a73c003a7f77f0006605b98c004a0800071080010708239100d0080020b080046300a3b100983326e000360800ab51a1ff4801e080170f0696f881d8413958010e08002d72a536480320800a49001b088090070a48011803532805060800301378aac80161a3dc0002408011c30014588014dbc350004008003a1004ad0803865e660000601dec40024082c23900008c8058084214b0001ec800e080be9f00124080420801d4101f0ac800608004810462b08024080f79d0001188030080279d0459c880287b5208001e08009f5045f6c802ab5d9e8003c080152b20b110805c08013eb267748800602f744004608002a50075608042145a7c0018277c7400784e3f3c000ebd242004722957ac01400d825c004607ca10003607a16c0050121624000a3ec850005008006ad0043f081f00800c5f2a05d080c60802ed30021e481140803c0d000504800e,
  0x87573f00004480520809e0b00e100806c0805d3d00199882ae080079d42997c8060080bed900067c81564d8660000a080102504adfc80924d031800ac08026150167108018080107b0204608086080b3870016dc80040d584c008408011270275dc807e5b55b80072080033b01a3f4808c080c7570034b48028080955f007434802c09104c0016080236300c648806e08004d5191edc8022080018508f6b880180800e7d0021188014080003508000ef20b9c1002208189050002048380022b940186b0345000180307c0002808006fb012e70804edb7c5c00360d7718004408002697f7ae0804c080022d0117a8800c0f0870005a0aff140084027d1402ae080082701680881cea9af24001808005ad00322c8006050140001c3f5bc8000208003c795789c807c08027d100834c803608406e7000060800ccdcf08000c0804937000630803cb9c358002608d1165000014804608005ab0122a0806e,
  0x8079a300b9d8800a8e491c004e080548f023a78807853f0e800125f6afc0042081782500054080ba10406400360800577370620803cd4b8d8000e0802ccb02a664813008047c300138c804e0800089080010f02283102960800a8100533c801c080241705a8ac8048205fa4015c02360400724cbb40002c1c3948001e0802eb70070b480664c59a0002a08002c5027604806c0800065080022d03910d006c08000a70748dc800c080486b02eedc8082080006d17ebc081b20bfa121000004823e0809413000420806e032abc003c0ee5ec004c08004550087fc821c08000710c7ecc800809addeb00001c804802b84c0036080076d011410801e08dfec0028268134000e0800bcb005278803a080ae9b009c54802a087657d0000c0807408005d500729880c07eb828000408002515bbbd0803c080cb9f0002288008029c0801d40817e43000fa080820801a7d08181c803c08026c3001a7c8018211b240068,
  0xa31038032408003c7035b0080280800089c465f0803802a1c0003c08003970079b8801c8e563000362c640c0024080254305ac3c803c0ffcb400e60d7dc802e0081dd230001f88018109428005a0481a400026c9710001608000f10282fc80125290e0000e080003d5efffc801e1f3478008808020b9002418803014851800186e848800c00800a81405c4880e4080d46300036080080801381034c10806408000e908003d1017779008c76705000280812e230005a0804a080033d2a45ac82160e6f6001bc08002dd155998800c2edd70000a080ff2f002064801a0bb648009408039a1002820800c080120d28d778810e080033b02538c8036080008308000b30d8b41003201f1a4000a0801df5008058813208002e700882c80980fa324005a08014a10f9500807e08001f31a107480d8080474d00191c809c08001610b997481120800df307a3b8806c03a320007e468894000e,
  0x100009704df4480ca08001cf648d98815209b9269000014803a0800dbd0530d0805002e0d000ba08417eb00004c807c0262d400840802a010005648020031214002a0804b0d00db68800a080158f0013a4802c08011e70043cc811e0800025080019112540102d65879c401b0080cd3f0006e4800209f0abf000010806008000470cfad08052aa80740326080bd17001ac08016080049d1d51dc803c0c5904000808022a3001594807c82ef6c00080800bb900526c81028e7f80002208034910032f4805c04f0640004208824003e080090534ee00800403610801280ffcf8003c033c70002a08002a500c0f4823a04b0380190041ce800742dd060004c0800161049a2880604e6df801e2080783d00065c80c008389c500073c81da0801ab10256f080520829f69000294803608038e104170080125f23bc00600801d7b038fac801e1792e0007e080571f000a2c805608002a10e7c988078,
  0x8f52c00120800d1300bf8880240c3660000c396a980012524514000c080b28b00120c808a13054800b05b2de800580f0948005a050c04000c08002f901a10c80385704f400127c2508001e161cfc001608004a300f960806e0800e3500436c80701862dc00920c91c0009a080121d004914800c180324009c26c85c012290378801a223304c031208002ef1ce15080f81850e000240e1c88001e0800a6f943cb4801618e4300044080a8b500035880242a56e00058019c5000080808b9300172080d2080029302b304800a08044d70003488044207be0005208000c716757480ae08058030004208108080030527fc3080480801c8b007f808008080033502a590809a08001d3007bcc810408040f70025c48286052818005c05bbd0002a05711c001e12946000e8080191b03693080cc081fb0b0008b8803e,
  0x813c87002f108036021b1c009e0800af102e838808a080149f0109248010080005308000e91ee63500da0802755001a80806a061fa4000e4db6d00052080122300e82c800808294c7000c7480120ff4d8003a0800295080044f01d6050036080249b01ed68803c0250e000140800de709c62884ba22d4b4032a080132703861080ba0829d1d00020480663cd6b000080803a6d0013a0801608000b3080028d01f3ed000204ba9000580e31c0000e0800e4b0298fc801c08bfd400561e86c000220804bf70197ac80bc257bdc004e299308002a0dfc3c00649e6a9c00e00803b7101c6e480120375380024047f200078170b90000a855834000208012b5264c88802808000a70542b8806e9d4f5400180802dc7001b8c806c41941c01b60800b471f92f8805408003fb0b83f0872c1c3928002273815c0062080d60f0001f0800a080001344049c801202cbc80036,
  0x800aed044fa4803c025ab400460800d8d049c0880b00d0dc800ea08112610021f480042861ac00b60803437001e70819e080085d018aac80720833eab0003b08196706af4021e08007cf001d38800a08005e71ca55c803608001fd00c2288008269a28004208ec8400520802f4b001ef080140c14f8000a7577040012080052900435080420805471006e9480566577a0007c2b4628028a054b9c012a1ee40000f6170f64002c08007370248e4802808003c70053f4800808006d93e43ec805208469930000488002081cb25000764803a08000df08002771115410020690800015c08030b90021c8809609c3a4033c0ce11c007c08009ad5100e4807208002cf56ecc8800eb3bcdc001c080017b08002090177b5401e79ebb802e408081df0073f080ae080065b0b950480969b02b8001c08036f705df30801e080427d038dcc8024081285d00090c80026f9c08009a1922dc0072,
  0x8004930e47a4802c08010a50208ac8012080072700244080848b0618004608013070033b4801208006790ea768800e0828d950003c4805803ae5400062dfab0000609ea20100000c806cc5d9b4000c0804b6d00e0ac80b40962f4000608002b32cc040800c08001371859b88014080159b21cb00803008b3ee10000a08022080033712f0e4805612e3f0009a082ed7500048c805a08006fd003dc8800e089b17100002c807008082610003fc801e83e4100014a6de48005a0800ce5083c8480644ba44c01020840aff0000d8818008402010001c88576080013d02c2a480a20806f0d002448801406a0100012859c4c00300800883052aec8036ccece0001608547b700006c801a08001b70251c0805808028130373508072080503f00036c803209e19800b2080016102718c803c23e59c00860800151080033500aea100300800355124f00801208016931ba864803c08158410001f4805208000710ffe408246128184002c,
  0x8e22bf00002c805e08002b30142988014080009779786080d2d6d87c008808473cf00024c81c209f5b0500001880180c2fb8000e08024a1001124801e080206502efa080880434d0001e080160f07bb7c815008024410261e4802408000c102f97c803008042b50047648578096c04000c2ca704001611bff8002608014b7023b7c80120801bc5004688800c644dd00012059e3c00360801a030031c0808e07602c004454b134011e0802f0900e82081ce080eedf00030c801461ef2c007237ddc800100801b3b01abf88044025cd00070211dd0006e080014b01bcec80be0800a63004e48805408002d78ef83080067af274003637a538002608019ed0260cc8076071e80000c38b4e800142f50c0002a0801d7108653480b20804b3b0005588026080024b07117480220786480302080096b86cc3c859a08069b300ed4080400801d1b054cc0800802cdd0003a,
  0x297e40008080b6830047548028080037706903c8054b79f3c000e0800cb546cca88046080160702c214800c08000d308001371362e500360805347001b18801e0836a6100005480182ea73c004802c5ec000c1c5bdc0042a88070009808000bf1ae000809aba627c001e080014b24e4308030304bf0000608019a3009c9c80b4684f3c005cb076ec01f20800ce30024a0807889c6b000f60806193008ccc800408005e708007d30028a5005a08489a10000488018089b02f000018803e080204702ff5c800a56587800183b2938004264962c008a08001b708002e7020a01002421aff800600801fb50364088006080015b08006f70129e50066080020b0c5be0813e080017f08004b101ee4d03560800f9500323880180dcdf8007008000b51e13388066038ebc00c85d1b3400fc1025ec00b208004a30059d080240804b310019388032080629f00038c804205ef00000a04cbfc000e132e900006,
  0x80055702a6c0807208027ef00b4fc80181f81a4000c08007130793ec80e4080287500e78485220884bab0000a8801e570d2c0002832cd8000a7144bc0080047794000c08156f100013480ea08308ab0002c880060800f4d1da79480426fab08003c08018350053c0801e4f47dc00841b584c00d8080010106e50480b8080235900d4dc817a0b20980002789724001c08002dd5af3fc8008080ac7f001f6480187ba6b4003c023ccc0012099610009ab087c4001e085a5c9000060800808010c10058d080baaf1f0c00160800a3900645080540800dbd026d48811608006bb0a394c834e093119d000040802e08021c1071d3c8038080d6bd001c0c803c08031c30286cc800a08ac7800780586380050080144d002ff8806c137780000a1af04c0074306eb4042008075fb000adc80a20806e7b000200803450695800181de128002a2c8314000c,
  0x804d3300dcb0813808000ad12e5808170d78760023e0a2c6c000608058ab019f0883ae1106ac012008024c502db648056134d70003c17e0d800040800c9112753080421990d4001401cb64000608018c70e3ff880187bba58002e0a29cc001408027b901c53480300803be1002ce480480dae1c001c0f588c006e08000ad08002a107892100160800e710a0f8c800810db7c00244c1da40054080144505d83c816c0803c850060fc8038093eeb1000034802a80a458004808aa99500003880d2c1330c048a080007f1f44f080680800af103df0080220806d270004bc80321cac1800120844ad1000334801e08007570089088046080035939993c80fe08508f9000070805a080abd300199c8006088f3510000508046080a6250013ec8180080076d00870c801a08014990069508016085ec1500015c80240800f3100672c801408060bb00169c800a0800233c8664080428437d40032052948004c,
  0x80001f203e20803e080010d0d6e9480600826ca100017c804e08007c3029348801871a5a800060638ec000608001c1030b008006080c547002c24805e0800095028248806c0854cc100006080c6080052f00639c801e0f93a8000c05bf8000140800f6b0e78c880640800e350f7dd08074080021d3f29988114143780001203056c002a0800b2950672880781807d802e8080594b003e38841a0671fc00a208020a1044930800408006a1005238803c08001990a8bd08060080008308004bd07bed1000c02a318001e3532ec000c02b6d400060eddc8002c080327b07b8c080300202a000c60801093034c24805408004eb701ca48072080862f008c38802283727c002091f36c0030080f5f90002fc800a092bb75000030804eacfbfc004e080c9cb0015a8801e150924002a779d18003c080a5c1000a5080b408073610119b8800c08008ddd35ed080560b261c00f63e1e480004,
  0x808d3701122c8006080004308000710fdd41003c0dc758005404e42000620996ee900001c80b40807f8700136480ac08018710cf9b4803c1bda040074474e9c01920e18a800a208b44c300001c802e02d618002c0800a93010b20800a0dbf8400120805053030d38800608002693e70b480480800653003ffc806808005a704c76c806a0801169148bd884d0050a68004c081d5a9001230801a08010690012dc8172bbcb48002c0803e6500248080463a75a400560800409006b688274080247f0199e0803e4e11bc000608c4319000028805e080241903b6ac800801c5940010080e0f9006f0c80020800ae5002008800a0802e9d0032dc8062d856b0002a08000c5016634808e495960000c08648ad0000a8801a0801d4100616c802a78e90000520812adf00077481520b2342f000008804c080038f0284a0803608028bb000b6480601717d4079e080d951005aa8800c033720009808040df01bdd08028,
  0x70a658009002a1c8001aa52324000c9ec17c000c03ce6c001e9e29a8007e08008ad0024ec801e08000b308000f1016be1006a080020b00fe3480e408175c00628c80c0001c0800427017b08802c08050d50278b08010290370001401b7b800ba0504f4003a01b78001e2080059f025ebc802408b5f8d00001480160803a67019a88802a09a6d7100000c800e0801f4b003dd8802a02687c000c048a3c06664bcee000221dcc4c0012306348007a087b5e700005c80421da740001c027e5800240956400018080f0f7004710801a0c71fc0090082e64006008003133c9bec80280aa46c0092080151f007198805408000e9110960806a08001c990306c805ad2610800fc163c20001208000e90690b4800e08008712e77e08042071d7c005820d264008c05ce9c021c5da0e4021c67b50c004c,
  0x800e3500909c8050188d64004608003e50800607003a21002c08002b31fe00880280972ae7000018803c082eec10009c08038ae3ad000dc080191b0e76a880cc080006d25e30080900896a0002c0800be10928b8802a080047f070dbc80045aae6c0018080177717112c81dc046a5c023e088098003c79d49001040801f750189b8804e0818ceb0018ec802a043bf80042080017f0394e4804608001cd01da78804a072f1c004e08008e110e2a88012086d639000074801604495800a408023b1000980823402b738000a0a086c000c08a425d00003c808460fc2400b6150f3800ee3000003a78b3c802489ae1c000208086170013108036081b9650012048046080161301ca2881320831f390000b4829603843800a0080064d15c55880080800175986cc88030028e6800460800cf7011ab48006080358100048080304703a00032080539f00031c800c832c5402680800f590b26ec831e,
  0x800a57002f948054033dd40036adda200048219b700020081906300011081ba080664100b1b48032019fb8020e020184000e0c9940000a080e471003954807408094090003d480125b2da0004c5b5df8009c08069d300195080800800a390106f080341a86c80176035e4c01b608007eb003ef081ae08003b30081cc8168080026500c6b4806201982000700800db72e44c080240800269010f38801408058270088708046080694f00042c805c080071300337c807808217f100053c80ae08002a1007dc0802e0800a9f001f2c802008004d5135fa4801003144c003808019cf00e884801c910914007e08000c5195360800c08031ed00052881520801b6b000afc8246080610f000578844a60514c003447636400022152b800520802c690b0ba4801a0800a8b00c940801c08016bd0098e8801408001eb01ace0813002c40000320801eef005b0c806a0802abb0846a880d20e33c4000c,
  0xa59344003608007571e6488800638449c001e044c00001c08006c52fe7b8802a0800e17018ccc802a0801c270c4f2080567a79f400be080380b0018488092053dac06040800b8d0158ac81024b00d800ba08001cd545e14809808005db002b3480280348b400aa7c5880000a0801cc900b004802656a0a00006027d9c00062ffff80084063400001c756a98002a08970d300009c800605ce98002c244ab0007e08002e305c5cc800a031e0000023d38bc00180236fc0030d3d0d4001c080079f0103ec80180808d41002eec804402e4a401b60805b01000370849c0802965000ac880080b7ed8005e06249c005c0aba1c009a05b6e00038bc0f90011e08000c7124c74805c08039eb00eaac805aab00c8000a08001d304f1f48042095cd0000e080046904e9dc801008010f300221480b07953640010,
  0x8235bd00025880440832d0b000070820209d93b700000c80c0081265300032481080803dcf03c36c82e408007db001f9480460802359063af880d214c58c004a08157c1002410801208001390139ac801e068830001e081ba8700008c807214473000287ee70000304cc0e000320801f1b18140c802a080abdd005eb8807c08057a1000f90800608044db00d914803208208c9001480806408004a90083e8801e5c0f64006201b95800280804283020718802006ef480280025728026a0804a810005c4815c100a7c041c02bea4003408021e9004cbc80120800ffb0243488020156308003608015c101b9bc80061689a00012081694900016c808a082f78002808000834a38c8800e081de79000a9480227a9268003208001a307891c802a08016b51d0380801601bbc400060e6da8010e082100d0012b4803806581c001c6f593400380800ec300b884813608009f70afba8807a,
  0x3fdb0008a9e154c00300828fdb000a44803e08054fd002f8080b834fa10002c21c338000408002c500e49080600802a890034b080061cb33c00780741b400080812d6f000a6c803c1b0f040024340c7c0048604744003a0800cb500ca20802c0809373008be8802a080077901c9ac8036084d09f0002d88084080563f02da008472c608dc000ea45900000a08032f300294c8012080011b2117b8802ad60f8c00c80824a3300013483700800239764f4c802a56d9f000120801b2f000f9c802019ce74002208c6563000018808c082991700011080f408872290000488002080013905365c804208004a3005c8080640ecfb800180d5918002681cefc009411f184002c0418e4005a080096b012928803c04697000040800e35001878804a0498ac004e08815b7000028801808020c500e34881e008035770038f881126a392c00481a313c001e,
  0x802ec300e020802447c638002808002392d223880682f99480004093bd0000208014450014b4801e08000f1052c1080363588dc006408000e9d5b9f48006673950012c072df8000808002e30108c880c47cf140013e08001990719dc843a01aed003100805a77001230802050a7d000180800d1f014d40801208cbb400ca2239c80024053ac0003e26740c000c072fac000604c36000400800377006f6080260805e1300047c803a67c32000368546c4001a0800065080079d03994100160805c3900393c8092042b900046122a9c00060804be30041e8801a9d1a3400044fd214006008001eb040e0c800e9cfbc00006080092302bad48004080e39f000594813408056b1004b94808208004cf0bed40801a080298700296c80524440a807b2080047f0197bc800a081a30f0002d0807a0c7fe0300000480240599ec000a0804b13029e208018,
  0x90c037000018800802dc68005208013d5003bac800892bb8c00c002a0c4001808003ad417704802a6d25e0000a0220ec004a0800b23001418803027df78001e5da96400a80a2aa7d000014804e08150a7001f708144089b359000038812a0846d0900003c80d4025c5400823c1f38025422910001c208019db0133548174080010d08002230d271d00221015b0004208064090014648036080438d0007e080060800e751d0394800e0800ec300b1888006080975b0046dc80720801b2f0e5eb8802808008db0073988006080028703573c800e05e310005a08008154ec5fc80640801ff3000954807806ec7c00360633d8004206fe94009c08000a7080048b01557d009660eeb000a2047b1400740de944001806bc6c00be08001f300f3788308080463d003538811e080aef5000b94812008005cb1c754482a808016d9001244801e080008b913960806008001610593208034080064d01a1a8802c,
  0x390894000c0800c9506e58c80ae0234a80284083b3e3000080800a080010d011a84803e08002390096508030080129705e63080060804751004784806aa38450002c1269680022080087109204c8006a596d8004410c880000604a7940100092cf400180800c9d0012e4800c0800c6d0af71c80484adbc4001208028bb0038b8801408d8c2900005080400800035080009705ed110030080017b0b6a90801239068400480805f350052a4808a08004cf0054d88018027b8801b8080051b00db08803003974800102cce08043e08020510358d4800614a000026c3ea2d8000a0806d990016bc800c08028f702c0f480aa08095e90006f880120800dbd3bf114804808d165700002c801c080089b002f1c806e083ef470000a08028080002b080006b0590110014080127d002788802808270a7000078804e083bf8700069c80020800b7b084698803408001c908e23080782a1c20006c0800377009a38803e080010d01904c8052,
  0x22ecc0036023298001a81187c001e01b2c80006d3880c0040080454102e2e480ae45c1b000420213e4005a1514880122084a55d00022c816c0802f7d00096c800c0bc9c4000e03ba680054064f40003444bd8800120bc13c000c11e47c000e252f8000ae08003a1005e04844e0807441007578800e11fad40010080309500134480080815e99000ff48034a3583400420397b00050080009d04a330803a0810b2f0009848072083a73f00004881be0800acf5f066c80605ab77401542efcec0036080031d0087d880141911e0009008017f30520c0800a0820f6900143480060800abd003ba0804808001f70e3a3080440803d9100b498800613b2fc002408001bb058afc80700834e670001bc856003658c0132047b9000060840ee50001cc800a080b1e5000c308054b05e480018d6a7480014080006d1a7cb0800a,
  0xb8da04001e702410001c080067f127cf880ae21cd14003208234c10000f880460800a316a0b54800824c76c004c09a6f0900000c80680f21ec008e653478001a19335400160800293056f28806e08054c5007a8c8010080383500051c805c08003b301750c802208008150255c080fe081a26f000134856e05e69801820bcd3d900000480ae080008b08002ab0d87a900340801625202560800e20e7bc002802337c00bc096a90b00002c810c080474d0382d480540801ee30114e48006137310006e08108d90009c4802a08006d9199e408066082514b0000c480180810c670046048016bb98d8000c080089b1c8000807e1ec024000cd57e24000e02e3d0001808205130015a0800a08077350009b4807e0800a61255f9080780800305129720801e080ce0b00011480240804091016c7480aa080e98300557881fe0c90a4021608003fb552ca0821c28f2b800467a0e5c004a3ddff8000a,
  0x802e7901ac3880060802e250306ac801e0284e0001c08000fb06d63880260472ac00ac0748bc001e080fceb00064880980813b8900233881861422640060080881b00ef2480040800af161c9a4806c0807d63005754803008038d70005dc803c11e7ac008633d8380220080526d001188801a6dd69c02ce08162350001f881320800edb1722b480ba0800a7f3784e080801000013080004f26582100481316f0002e08000d308001a301755d00140800b5d4f5b1480340e346c004401ae3c001e995a20002808016e118b91080200860300070764610001e080aeb900027c80080f67dc005a0805e730006d081140802b990007d881120868afd0001bc80d29486c00648186ff00002081b54d0004fc800608020b10007a0807816ab90001828a300006a02dc540048080550701d84480020800119014e788028483d0800120800101080033b04c555000e080316700f5688036080bf0b008a948018,
  0x8024fb036c188014146f90003c0886101000028812aa1affc005a080018d851850853608242b900011c808e0809d3d0013f88030080023b0225a8806e0fe104001e66a0f0002a0811da10003748010080092f008dcc803c058b9c00501d6ce40034084eb8100009c801a08098050002d88018082ae470003c88030080021d0686c880ac0801b590eade0803008003fb06ae00802a0800c6102a0b480aa6c062800061193fc006021e9fc00f61f5220006404102800020c8e33f0000048052080376102a6908072080ba7d0096cc80c208004bd1fc2b880527a4e9400b00802923072a2485fa0a7ad0000a08003df46a4248018220d04008a02a4980042080004908003e50c98f5002a0800a9900e2e080128ecc140002080013916cfd8806408002f5084b70804808001f308005fb00ed6100200803d1b012da0808208004e1480c3c805401c9140018080166902472c803c08cfff5000054800c082295500006c8086,
  0x80110b001fcc809408075eb00471c80240800257008a54808023363c000c0800f9500848c8064babb74004e080aa5d001f80801e0803cc7003c848050026d8c000c08027b302a644801c670044001208006c5207ab0804808040b700dc20801a08005f3006a6c802a08002d702e018801c0800419007b60802a0802bfd05498480200769cc000c08011ab002e3c815c3a582404e40b8734002608007c30035688246076774019e0800f0d1af9e0802417bd98001c01d160006008002d7a31d6080020834e7f000104803c2fe8740016023ef8002008001a50a9f4880a60806cf500666c801208017ff001968800c139c50000c081626b00064880080b6e18002207e7bc00120856e81000120804e0801a05000ce48008080d20d0002a48022080007f031050802a0959dc0054aa52b400201d6d340028314214008c0801f7b038e6480ee0800a670569d081d008003d10044b0801c,
  0x7cbf94005208010c1001d888168080055d01501882d8933128000a080002f07b834808601d45800fa081ccdb00015c800c1ff44c002c080064900b4f4800c0814b3300035c80160802d6500cb408080080276b02d8c08040080015d045e40806215db4c00480807589005a4c845a83053800d408017e90151d080162c3acc004e08010bb002aa88066080293f0639e480389ed1f4000a08003370054a88014080156500b0b0800408269410005b88006bf85cc00c006398400620807e2f000218802408000c5018a90803008007b5002150806a45d4dc009801b38c014412eefc004601d4780012080410b00e5d4803c08028c100eb44806e08001cf0da44082581de19003b258116c01a608026ad0028a08030080260501f7808070121ce000204fc460000a09f84c001a7582880040093078000c080028d08002c500df81003c08000fb052308808a0800a13002a848044,
  0x8030670006fc8042080738d004ec080480801c4507ba50806605b1c40102080027708a7208186cbf6f400420f8310005c080085f044908800c081b8ed000100808408003b91949f8801c080103f0354c0804408003fb00570880400a8fd8008c360e60004e1b8b24004c75a95c000e080ecc9000110801e18e8240142080a98700117081ac0803b5f008f188132080233500b95480480803cdd008ee4800c08104bd00353c801c02592c0044080eaad000274801690b64001a60808df5000544807e0839d4f000088816e7c3e5c00823691f80092080fa43001d7480120801d7100d9708010082bf0d0000908144080157d002c2880549a6680004e08001cf01f6bc8066093a68004e0477fc000e2592a001300840e0b000300808602161400c6353f1801c008000bf0572b880980b9bb800126b01dc003408010792119d480120810f61000108802a0321540044,
  0x47e44001a080003da0e080805e08002810093b4807a01c610004eb71ffc004812db9400820801b9100456080500816a4100050080400cf180000e0475b400c4080204d0201e4806834bf7c00040249cc00122515200066c8fc4c017c080003b26a8ec82c8080262901a304816e6407d0028e0807415006474800e019e980040084166f000228805c0800d8115dac080b4b6a9580040080076d006b88803609ec10300000c8048076d940012080800f000df88008101648001e080151106b33c8012080017508003a901cda90082226dc40014082355b000074805a08062830144f88036b502c4004801cdb4003008010c1073f9c80788f0a8c0028083877d00009c80b60855ab30001a08024024a1800de08252110007ac804e04fc400208080036d04a010805c0803623000778800a16a1cc003c08006ad05871c80ce08006a10088d0802404b9980262,
  0xa9a34004e088459f0000f0805c0804b13001238803a08125b90017ac80120227a0000e08038410047ec8016057ee8007e0800fa712ee2c82820806c19003ee88290080a10f0002d8838e0802e0700621c800608026f5002790806c23bc08002008000830320f880120801f0f03debc803008044d7000c44801208003b90094108070080090702b4d0803c080ef6b000d98800e080a72d000ac4806ac1fea800443de58000c0080014b0b3b00801c1d0838001e1ffefc0002115dc8000c08003f104b7f0803008016f9001270800a080010701eb7c801e08001851476c0803608006d901431c801a2968a0005207e3540038179a8c001608000e308001b100fd2100da080161b07c8ec8084080ae670009c483521a388004e208042530022c4800a08002230aae38801e0800097063204802cbea3cc001c0800bdd0012e480660816aff000630803c09e478001408006650145d080300800ffb3cca708028082c0530000c08006,
  0x80082900461c809a08002e304bd68806007246800060f9bac0018080b31d001014806001f794001422a08c000a0837ead000540801804bf9000ea035e2c028801e1a4000208041bd038b88804830a538000a0685bc006c080022d8fef14801a080002bbc8958808e079c5c006e9c4f0000dc01a0b8004408016d325444083107903e00002080015d5437e48012904328000a08138a700078c80bc094eea90000148034085614300017480423618000036260a3c00420800d0100117080240801ab11386a8801a080032b08861c8052407850006662f394000e0800239080023b0077a902d4080c289003ea08192127254001a08013f904be38804e1a422c005438f1ac013c38fc940158080434000c080da590081f480060800ddb00b2e8805208376c00022af97000242556e8008a0801c2b0163ac80ca0804a89006360802a,
  0x800a21003ebc801c0800329011d9c800c0872c7300003c802c093374001e055228002205349c000c080aa950005dc801e18420000080805c290004d0802808036e300e76080022cb24400182c2f9c000a080aaab000f4880900526f8003e3d71ec00b81c60bc037a08001c108004a901635901a8099eb8003208069290037fc8010040cd400140801d8900988c800605e1f0002a080be5b001264804c0801981117774800c056d9c003e0803383001a30800a08a40ed00009c801a0803c97008b588022080032b08003c702000500742bc96c018a10b9d8003e0800e57004334807e0839b6f00005080a00804b07000a50809608007c965fd24809008046a90003cc802c3791cc00fc082c66f00010481c20803f7900253082fa1b809c001c08012731ae3d4803e082b457000058802e081263b0001bc8050081b82f000824801e08191ff000310803cc34a68002a38b454005208639d3000060801a,
  0x8623830000dc800a05cb20000e08b31c700001c8010080246b0006cc813857689403802aa804006006158c001c0ff9e40042080102105116880ce2cd494000a08000470d77d8819a08004fd005f74813c04842c01220800c0b0dfe08801208002950096a4800604a3780004080006d08000e51fa761002001c660001608009e322182c810e08388bd0000d880ba064704007a735190007c08000f10248b8802c0c50e0000a081903d000f9c80d41911940012209b0000420800443007d748042082c3bf0000c880542ded50001e03e8f400820a3d70002c080dc930009f8805e056274002608005cfb13b908016080062301e84c802408008210b3c4c85480801e1700f3d4801215f628001e087cd9b00005c802e132750009c080ab89001158800c08001cfa0fce080024b190c0040080015b0117fc805a080025f07273880020803eff00af6480ac6ae3b403c8,
  0x80079f00551480860974d27000010809602faec000408016d9224de480241ed9a4000e177b78001008001e708002dd0134b9000802975800240ce6200024084bc590000888022080166f10c7f4804208004a301593080380317e00082d7eac4000e025600004c08005150039a8800e0801ec50009dc807808009711e6b54801e028ae0004e1c4dc4006013116400365234f80468085c90b0000c882be56f03c0084080023350eb5c80300802d9d00296c800a0800151185130806c1387380192080006b08001250980dd00240803bff0029ac80020803707028348801caba71000020800b2d00adfc8016084f49b00006080a808019ed0a8cf080140800a970116488054080132d00394080b40809deb00389880100800233017868801e08c0dc004e1e22e0003c08034a5080f28801e080077300383480540b094c0012082abe90005a081020802b3f000624805408019991bb394802408a5af7000024805c,
  0x53d5040012080094d00df80802c09d25800125290540048080065301cf64803a0800dcd06900080140839cb90000c8803418000139a89f0801a080425b00c61482b808000b303269c823a2bc4a8041408aefa900007080060802ff50973fc8030080c8e700110c8030080015b366b54804608006d98a5c2880187fc2d8004408009c70be2a0801c0801613004e48800242d48c001c01e74400b40800e1d00378c801408022a300cdb480700dc6ec002a08035bf01ae6880065e115400480801cb70028ec800608004c700954080180803d37014c108092080d94300043480ca0800ce30025f8809826b298006608063b300c064802202b8a80006696ad400380805da30104b4802209d7bf500001880241000223034ad0800c0a588801ce146bd405a6080018d134d9080500804bb500bb30800a08006c52630f4809e09bda000ae08222c10005bc8048038eac003a03054000960803983019b9c806c,
  0x8003b30926ac822a16c84000ca080427d04a394833e0800859188170801c081cd8001a0808b93003704801204ebe0020e01d694012c0b7114000c08004c706c354801e083215f000078804e090fb400022058c8001e06124c00a8084a11100028c802e08002a106d110801a081058f00292c80220801faf010d58802c0802c4100670080d615618c000208009071ed3d080180516e0005206cf0c00cc0812e390004bc861e08064c7000e88800808378830001e8800c08079f3002f8080120800d130113848054022f3c001c01a5a4001403c51400540b888c00127a8108006a080156501a19c802c0812a4f00013c8060081ce650000ac800608217bb0002508018080042d004a2080540802bbd009a5880940368d0002cd05cf800be0800de51c0dc480261415b0004e080082762fda4803a08059f5002160803608005ad01097480023a77100018080e7c50014c0808e,
  0x80c5c300175c848c025e6400240900c4000c4d2b74003003409401fc062e8c003804f0b40090080f5210003c480280800d1f01937480420802d1f001968801a0804ce100d8a48324cd2a54000a0800eb9256fc88012080089f25d16c8078080060d3f20c480301716b4002601b6f8000408003dfaf7a60803c261e58001a08002dd00c124801808004690a0804800a0e18d000322e427c0048080d09f002474803c080276b003814802e02adc80030080066501f7b880540800ec31e786080b408006ad002928804208020b10c6f2480560674d8036c0806d0d0023f080160800377004e548006080834d0001c8803815c62800040803419000540802a0800283008ebc80a4080061151986c80040803edb005cdc80060806965000570801a0800a670b0c0c8034080139d05a9fc800c09bc4e700000c8030080166d01035c80060801d7b06acb0802c358e3800940801b310395d080320801607000c94807c,
  0x80010d01c5c0803e04339c004c06f354003e080166d2486f086ca0cc6840006b99cd0004e0a74e4007a08000a3022580806007bd4000460800a97be1b448002939b50003491db68009e04bf4400425a06280016032fdc000c0807bb3000264804809078cf00002480ce080259f000e3880180234080136081d72b001a4c805a01c5a80030081bb83001818800208002ab0053bc80247e6ea400be023460001808003fd004230805a182d3c00803574b401a4019dec008ec37578001802a318007a080c013004bdc817a080089f4e9f4082c20410f4004e08016f9001aa08030080134f3b9ac0800c0432a8002a096c78f00000c801803201c004a08036530009d080161754c4001820e2e4001408009353d864c80667ea54000a80800b6500eff080040d24c80006503e1400660885b230000f08032,
  0x3ea3c00480804fbb000654806e025af802d426c25001f2080201b0006e48044080175d00f794801e08179db002648800c199b700010171e10000c603768002c16420000a80800a67b27b30812a080006d1d2eb481760807d33000770803008526f3000250803409b83f5000018802c08021dd007cf0803408001373e2038800e080765500946c804c0800935006504801228c2300042080055701203c8006080009716b480804e0e4c9c00140804a0f019c24805a0ea458002293a3ec0150080047f8c72ac8320439a4402463f194800c02c13680052080092f00492c803045ec7c003208002390cce3080820800ddb003c84806e080187f0018d08046027b4c00240800233031b54800e08102590001a080a0080230b063c60806208001cd03e42c8052080011b93e11880060c78b400360807f6d002b80805c0803ba7055318801201bfc40082054ae0002008091c10009e08010,
  0x4e43800560232ac00dc07b06c007220f730005c06beb800641727d0002c0800107cb9db880103c49980044080038f08ca10807e080028101586c81e00802fdd03b17c80b408010fd001bc480ba60c27804ec0804e0b00032081b60818143000484800a0803d1900072080246e4738005408005934697d0802c604408000a0a2e8a100000c800c089db1300006c80a80c4f5c001e0805363002e20802408069e500dd5880148c37b00010080003b7d5e908030838770006c080277f00061880185c35080030ba7b48000c0316b0001e04a46c0026042058003008853af000028812c080098f00f9b0805808427370000c0800c080008b1e1ba8805408068570049808062b9af5c005208000a7080013d0482e900249622b00008080031d023540805204db5c0044685bec000a131b8000a2080e61b00362480125997a8001a1a62840040,
  0x8009710d72c0804c099fd8004408003d73eda6080108e65000020080661d000640800434c48800380800bc30151a8813e0808cf30050fc8070821f7c0020080a187006d84807608000c710fa40806618ec34012213b59000a808029d70060e0805807a5b0008c02bfa8004c08046c701fb008054080a6c100097880720221ac0026030868003a08008270328bc80c80332cc00f60a4e28023408ec3000107e0ab0001e08016e1001254800e08372bf0000e8809602c5f401da0284780288a87b6801600800df3090f18802406a920006008009e30cf7e0801808103bb00045080240ebf68005a04a1240030030c0c001a0802ba50021e0804808004a30b9e1080580800755306720800c08028210009d8802608005cb0b275c8004081699900078c803008001d3009ccc803619ee58003009e7d8003e37f7d4008208005f30925388018,
  0x80044903201080200804c2d000af0801808085db0002e08006081196b00053c80163a501800fc139ad0009c0711d800440803463017a508696717ff400f624a1f80012049c7c001008d703f000024804e01f6380050d951a80028081cb25000678805004a168003ac173ac0002812c50001e0800ad90232cc803c0848da900005c80100e4cfc000c0800f0d17c7e48012029820000e082f7ef00016c80a8080015b201e44800a08000c503e3a0801e080089b01584c800205ec6000460800d3d07d7cc800c04434c009e083412900008080609673c00022096c9c00300800259193fd4802c0800139162e6c8064080006d08ff04801a0879429000118800c080a0f1006a10816e0801c2701b44c8072080832d008210813254021400fc08004eb09554c81a20800e8700d530801e0800409080048100b0dd0084180000bacbc3c82d202e5c800286c3fa800c6468da40026,
  0x2738800360544940010c5814c00cc0800e093af89c810a819f4001fc092287b000018801404c160000a084342f0002ac800808023bf001bbc805403b21c0036080ce8f00087880280897e6d000018806e0801381002c148052080976f006f18805467ecf000682c64e0005408002d700fe1880ca080021d00e1e481442ff7e4002008049030083a481c20806ac90003e8801c080092b00b6a0801808000f1020bb08006104b4400b602244800040d3d70011454b028003c080d01f005eb0802a07a844007ad48568003608239d70003bc8016080001d11fdf0804a0b8b511000004808a0800fb31b2c7881c001c18802b2028dac014c0947bc00424fdf78000601f4fc004e0804efb008d208058080011b05f910802c082e9bd0002c880120800a57005d1c80a0080134f0046ec802a08004190154e0803c080654b0084488062030d6c004651cfa80024,
  0xa31b800060801709000aec805a084ad6d0001c8805614a61c00060815e47000370806c080083f53e6d880467b918c032c08001190712b4803408104f900243c812c08001010117fc84bc29c52c00060bf4f00018087a2cf000120807e08008c32b1b8c801442827c0064080031d029964805a0201c0000c08001f7080067900dd89005c913910001e03620c001808028d5000b14809605db78000c057440003008035bf036260800c0aab18001e7b6c04003cc2caa4006c0809bb7001cb480460802485044c108128123ce0000a24762c013416d66c00ca082bc0d00009080d808000b508000df030de100c243ac0c0042080037104daf8802a080545f0046ac80600804ea100339480480803db50026fc83c423c07c013e0848725000150805008003df017650803a080019108002cf016b850008290d34000c0738d40034100001f192eac80c801a92c001c48f8640086,
  0x80745d0011b881e2080107b002c6c825827182c00100817d970000b480502cc23402da01a040015c0800be10b62f880b4b6e620012808001a301aa1080584531e0000c0404b80024cc72c00036080169f009b4c805601d03800c6080045d21142480040803d75061d1c801a3803e0000abe61c4003e0374b000161ac87402180d5904005e08007db04951880200801d0910770880180c95c8000c08000b504c45080341b0df80038044c9800160801d71000ec480b61e6640008a080685d01223c845610000110800083c6e801001e080b839002fe48052a54e600042c7fadc001408702c70000d480160805a2f00f528800808204850000988042088c6c007c08029d7017c4c800610c23000420800737025b84802a08001af08001d3069df9002a0806c5b00afd4800e024668000a0808f150037bc806608009ad1a76d8806c081adc1001d70804808002410d2d20800c,
  0x8006fb16796c81aa08006bb0147c8800c0c1ca0001608004bd0c90fc800202b09000be08007bb02a984800625b9a800ae080411501c88480080804ce700068c80420417c800dc0812dc10003008054080011501b10880e40805f77001950811c3c77c8003608de38b00004c800635ea20000408000f1019cc8809c028260001805949000f2294dac01267e19c000d00808a0b0002a0801208022f7004c2c8032080045501a6a88040211668003608003cb1b9f0c82a80801d9900362c80640802897010c1482cc0800d8100836c80460902d00038080013908002a1010181000408647b9000138804a086872500002c803401dfc40078080f8650004ec811a0802197002e38803c32cbe00012024b1c003e080007108001f7183ec1000aaedefc0030080518f01935c8002080768b01721880240804faf00038080423744bc00240800eb70056cc801807e3640030080220906d48c809408019a300120c802a,
  0x8002810095a0809cd78818012209390e7000014802a376df000060800c832123cc80ea1dc93000ba182b4c004008050b7000aa480c608013873e2a10806c0818e330001088002080016f026da4801e080453100f3e880301fb4d800700804fd900070883de080020b0b589c80ea08000f100fcd88008080cf89000148800c080176300e72080d008041650483c0803cba3e58008c0803775001f30822c0801f0d000a38807a091ca41000014801602fbc800a8aafc5800fc080011b010c508008080ba29005320802205558400262b2530000a03885c000208173330008188012080e095006c8c802a080010f0313c0800a08002930a7c64802c0803f3d0023bc8018083c51b00029c802808147c70004a48020b8995400b43d6ccc012c08015f7001a7480960800c250232d8814810b07800660800a6f0051e4817c08150430000ec812a08016e11f83008038080b3c5002890800a080036d2e05b480b40803d9700671480a4,
  0x80121d44b5e8800608032f900961c807e03e530001c194bf80006021dec000e0802a25012b3080fa0c3e7c001e080018d01200080480815fa70013b0801808a718b0000c0805a2d4cbc001207c2d800300801db300b568800e086522100011c800407ec3c00a4025b44031201d61801c20843c5d0001b4802e3770e8007408000bf080035f0904710318080085d02a88080421f4f54014e38e7a000200800b230455e0800403184800380800301040bb8801c02b77000120800ec306acd4804a0807361001688801e0264ac000408028df000ef4805a388440002408144950028688018072f18005051c4b800ac186690001208003d105f9948006080109d04752080c2d0067c011e08548f900012082b828e8d0000c08022750009a8805007da980078080008908000a709eb790006080b345001b5c800a5ceae800ec080011b08002690147b100040800653020e088114,
  0x84e97700013880503b6498001e5af3a400520800035080034707a9b9004e0805dc1005ebc8050bb2c5c00280800755c5007c804808000950800239093c9d004a099e180058380028008442c0f000da0c1598b00000480f60807091007450876c08077a7000888802c92b420001212dd240016c71850001a2676dc00280800a8102778c800e080032b0669d0805a08007cd416a64800a090a2510000188014080001d0e80008030080085f07a9e08064057dc8004811bf38000220339c00420800025729340801208021fb0430fc804608092ab003510802404ddd8003c02ead0004a08bd70300002c80b81b5b8c0060080c99d004b9c8006253080002c081d00f0003c8803c0dcbd000484eeda00028080585d0199b0806c819978002cd190e000640800b9b037cc880080986a2100002881fe080169f017bc485a03e8d0c00e4080279b003cbc80708472540026,
  0x997a6d00002080ae0800b23001d5c8024662ad402ac080368b0005fc83de80949801b008686470000c8809a080b65f00219c8006052ff8002c080a2c5002ef080640806a8701009880307d5ae800300800bfb015d38800809bfc310000088004250e30009c118098000c08030cb00ac808084080e915002b08802a60834c00260405b800123c8da400040fb10c00060801a210b23e0804e085f8e100009c803808105e9001a1480820801b65009db080320844ca10002fc80be019b30012814cc60003401a148000208040eb00b38480100332ac000c0802c57048ec480140805dc7008cec807067a25c00308a52a400aa0d910004c20a64b400d2148a480220d89318001208026d50374f4800208004a3032ef08046080022d1fd55c802c08001eb0ae7b480160801139001fe080141c5db8000a080013708003fb03465d007a0800ed1096c70803a08032290006cc8012,
  0x82537b00009c800808065ad012304804608002a50b17b08008080035f0f818080280abd500018652b00001e02be840062064a00005211d81c00060806b87001350802a05346c00080834f870004ac80100810651000c24801e080538f000cf0807e080a3fd0017348026133f180010388c38001e0a90e1b00000c800809b2c401002c78f40002080526d0015b88004021f30001a0801fa5118dfc83a609075000a8080156717f40084d618793c001c43b06c002a0d4148000c080031d0299d08002081fd3f000094805e6840f00032080033d00454480040800d130e5e9c8012080002f0ae060803e0e37a4001e03f7880012418ebc000a080098903b1f0805c799c2800700804859017928806c142500001e24c2ac0026080187f00ca58805e020c64006c08001af205c5c8038084ed9300003480400830b9f000054812c082ae8d0006b4803e,
  0x6960c002408019511d397c805a022d58000c1421a0001408074e1000878801e02354c000608001a500bed0806608070a501309c804801f72c000a1f6c8000660a2924001e6332280008058108002a087c8cd00004c802204df7000241bc9d8006808000df1b3ba8802a08063e90012ac80a80799240628080170f0028bc82300cb024007e29a428008a690584002205df900078bfb9200014669e18001003f2b80002083332b00049c80120801b25002470805e080094902f03480500804c7f00adbc801036d2b4008652a06800640800097175e60809e09d96c5000014800a038310001208005bf0031bc80020477980022083f43100036c806005ad5c008401a55c000201f95806fc0813a0022808058b50007f080220800e7d00306c803c13db440036080110505e368801a08000c1080029301bd9d0004,
  0x7e4fb000f20d412c006a03bad8026609ff5c0036066400001008002c5465ea080240800011080048111f239008a0819dff00123c8024aaf66400ec0803325024d9c805803fc24006805296c005a080063d11749080e8080064d04d160805a0eda740006031ce0002a08000bf19dcc48030080563f000474819835742c016e080d7d10002a080421667dc00180339fc0042080022d0126d880861ab5ec00060aaf5000725318d400360801795000ac084380800b2d01acb08204051a580010080001d08004551a67d900324a34f4003c08144c10037dc800408018b9019fec800608011a10453a88014080e6f3001630802812804000361ebc1c00440802773000a3480be081141f0027908006095c86f00000c801a09b792d000010806a01d22c00621212f800840801df907481083b8080027701548081ca0802abb00058c80e8368964009c081906100009c82b8,
  0x800bc3837f908038021b8000100800c6d0232e08120a97ee0003208007e1001f64805808059b3000f3c8054129e340006094bd8005a0c2d6c002620360800240800133089890808896d20000b408007f7141c48802c08033d30099408274c3bd4800300598f8005c0ee1c000763b1564002a1d1300003811471000547633b8003c04ea90006a3241ec00a4080e4c70001dc8102080594b026ed0800a0af35c007208161d7002ec880968cd21c002608bb757000020805808004cd090c9080d4234518003a05d2dc003608000893285a8802c090d1a900001080100d5b70003208919ed00001c800608016450634c0808a08030cb07452482460808461000be082d008015c11b4b808034124ba8003008174a1000258800c0800e8f1ee0a080380801f99000bf0812c7eeb7800160800be103b13c800e0802209007010808808004c7080083f0034810048,
  0x801669040a7880600623680052080004f08001f3073cd50012036f60003c080388f003b888014080260f0265c08040082301b0000c08078085d7000120801f0f00354c806e08020b1000a108010081718b00075080b49fd09800fc080260b0013b08486bca6e4003808000290603d483880800959343224800208001cf00e2408030080013d017aa0802a4f81ac0036080030108004bd00d361000a6541ec00320e6858001008743800a40937c00012080fb4d0001fc801e37bda0005a063cac00a00a63d4000215534800280295c80024080363b02cd3080200802527035210800ac5730c00300800089036ccc802a080016f00b14880620800bfb00493480f071258c00300a9b34003c08001df1c33f480ae0800727d0a6f081fe11db6c01020b9ff002140800757a99068800208002c503df84802e080cdfd0035e8801408003df02b0c080460a2594001e0801e2f0059888084,
  0x80176301c65c803209bdb801e408033a100ce10809c08002cf0195188036080094901620c80062e5fc00006650b44006e0be52800042c8c50000e01b91c004808021f5002d14804e0806901002f488006080b0cb00082c8012080193300191880060809103001e1c801e14701000042817a8000c080220f00939080ce080136702b5ac801c080cc8b00879c80020970180012083829f00019480dc8333dc00380de37401180804879000c2481b8318dfc019e080085d113d10804608014bd00a46480c841ff5c01f8082ab530000948120080dc7500017c8082080457d009420800c0800a311a62c8800c0c0ed0003008004a9319470800c4d8c98001a0800a933a0d548096039788003a31247400ba0800a99a14bd080b408001b100cc18801a2a68a4001c080121d06d04480b60800293033590807281274c00041a76540056020ea8006a14454c000e,
  0x829485000938814e08103e1000e04804e0800125626a00803c08000df08000ef017da90048080332500b7a8829002fbe8001802baf8007208001e7349ef4807e0812cbf000a48804c01f59000180800335056d0080a40c8818006408010510363908092227f1400ba080011508005090196b900343c6e1000bc081434b0034a8832289eb54017008029ed00599c802a08005e7005300801608028d5001014800e030a18005208071ad002ae4808a080014b013500800e0c843bb00000480a202b2e001da08019b1003ba4801608000351a964080180804255014f7080ae080110b07c9ec80a2199650009808581f5000040815a02dcb400aa080043f58b148800c08005f3058520801e08016eb016c4c8018080295d0d7b0c800605ceb800480801de11445a880700806c650014e8805a09bdcc00127dc0a000f6084c39900006c8066065ec805dc02e3b0002a081093d000b94806e0808ba9005cc08006080f877000634804c,
  0x800cb50187bc8182080014b0b9ed880160b898c002a4186f800080d8508004c0f684000c20807a570003948010080031301788c80060826605000090804208000c101cc14803c080016701944c80660800c8300535881100bb858036c0f2ad000360800d550b984c801e0805c4b0005088010a2a008005c080031306b7708058080011505136080840882ab3000108805a0800f5900785480240800fd90116c4802a0801085005d48800c08010e71facd080980800293054800805408007cf0402f8802e8bbe94004a0807a2700173881d8100000dae98b880860811d83000b44806408493c0060be7f940002cb53a0001e083f03d00012480340810e89000f6c805a07156800140821c2b00026080ba02303c0082b042580036080012503911480361820d0000c08000e90237a88020ccb6d80034080061f00eaf08036287754001a092d07b00001080e408006a126d8988154080285d004f808224,
  0x86e59300006480b208003cb0b965882b81b7758001a3d552c0022080bb0900120080086ea830004208008c32dd1548042192cb8004201ab6c00360204880022039a2c0018409a04001a0800a670afa90802a080783d008264805e0800fef001140804408003fb2a7138803a0840ded00003c80c808006a19e9d8c82920f3db00180080093508517080380800ae5008620802a2b58540096115c60003008001cd253040806a2ff07c004e080032b0056d0806e080443f000a948168080219701e4dc818450c904004a08032d10010d8800a0bc274007830840c007e08007ed039468804408000f10800209140e01005208093dd00fe4c801404153c002a074020004c097fc800ba99ed6c0128080289700f49c826a03ac10010e0803071016f4c809c03250c001c0807c730002dc800889dbcc01860966b8b00002880e8042f7800120801a170059c48054,
  0x5943c000e023a38004e82a974037e23b49003d805210000240800fa100e968801010051800023264940016080d9a5000a68801e26c6c400060804bbb0005a0802a02ef8c004e0800fb300a410807a0811c5d000574801e0800083349600801c0806b95003318801e08000f10800745011545000c383064002411d8c40108080008b0800511061fed0006080065b98a9f0801e207aa4010a2f1dc0006a081de51000fb480500803e09009ed4825c06114c02e802ab6400500800443758914808e081070b004218808a080c6b30014c4801e09b418008402c9700002a70aec00f008038dd003a4c801c080063d036dbc806e2ce4a8004e06626c002408205c300036481e00894d401840800607004734806e08005090245b0805208010790268ec807e8119b0002c08001fd0117e8800624c9440048080236b000d9c8016080024100a9508062080026908ce1c8030,
  0x80d171000eac818e08008c33ea0d0801cb54b080020019ca8002808000a30182b8c02c0483b000a80802ba30068e0808a01f84c00f0080031d273a6c801c880a4c000c08058df001464807a0800b938d01e8800a88254c007e0a5a68002c0a8b80001c08006bb00895880b418bfa00030080a10b00318080202245c002ec3a2f18023608080e10026bc804608046790048f0801e0801f01001764804e29e908001a1053dc001608005db0062e8804e0804b850027b4807e0793e0008a0800b8d00383480440800ce303979c80cc6bde5c00280adea4015808043cf000c6480a208001c900d4088040139f08001e080064d0147cc8080084c7e900010c80100800f473121a48014080023b0fc82c8010456e940032191f20009a05f34c0204091f75300002480bc07c1fc000a080903b0023b88062b897b4001c8562b4000c080276d0005dc8030,
  0xbcd88002a03ac640012d45f6000340801a2300d098810e0e42dc0032113f7800344311f0018272c394015608001cd00b8608058080082190ccf0818808b2e0001210096c00700800251006d7480480a860c007408012b502bf9480180351340016080010d114e5880180a55b800020eae0c005403e944004e868b50000a08009eb005db4817a0800683188d78812e0a3dbc02f808348e9000054815208060d9002918800a08010e708a8f4804804b9cc01160800283473a38801c08003130077d08020080421900dbb080363a3ccc003c08007e1005404804c02358c0008080028100c3348070080011508008290115bd001408082bd0011bc80b208009c73817c8800c08004fd051540815208024f707c1848016080002908004090d82710044086d121000088813c080040710e1b08062080044f00383c80285587440038081411f002024829a791758012c029060021a,
  0x80886700229c801c02e614006004410c001a08006650093f8803c08023530290e0807c0800a3d9a3758803008000b50733f880ba0b4f5400200802285073e74803a0805ea50044a080202e4d200078451190004603f78c022e080093500ad28813a1626f40060189094049808030df058eac800a08002575210d08036c8e1040072085aa790000c0801e0802e01029a6c8002080082301198080240452680046162dbc0072376f3801e8080864d001e98801e0c8bc7b000004808a08032cb01a3d8805a0806ec00180b4c640076082cf11000228805a08005ad010e84802a080280701e5708090274470000c369408004a4655240094087fca30000248012049368003c0800043205bc0800c08008e93c96a8801a05a1ac008e0805a770229988048080b7350007c880980800c732d609880460629c4004e03b2b0045c4cfae8003c66bdc00014,
  0x29837c002e080247f09c3a8801a080a76b002594801e08006c5004fd880340bbec0005a095ff4001a0800a97419c48803c2d7ae00052080069d05d534800808658d500004c805e0efa30001408010873d3b98801e7a6fec00460af380002a650b140026272b6000426e3294006a476bc8001a08054c502cf74801208039e5029b10806008894b5000070828e1a5a4400ea03da80047408015c111180881de080048b1fd1b4802a0802653000c78803c0818a5d0002708006080150500da64800217b100003001dda000160801b2300092480f20801639027430800cc44cc8000408015830015308024510cd800e408009a90058e0801208815530000b4805408000df0c5664804e024ca8001208044a1031704802652b6c802760820cbd000c5c807c16404c00440800617080064700418d00160822fb7000090800205535400ba172bb800480234c80012,
  0x498f54000208000fb080026b011e89002408504550001008024078e9800220800e71003924801a0e42c0001e03f7e40022080500300174080180800bcb9caf508044080269f02d488800458b300001a0800b15001cfc81b608012bf24182080ae07df0c00120208a0019208cca4009408000e3080016f011b5d022a032e4001620808af5005194822c08000b3080040f016ac500120800071080013d329401000c5bfc3800421032cc00a808000f11a82fc803c080006503315c805a029448005a1925dc000e2943c8009c0c4d2000840800a7b762ed8800c0800815bdaac0800a048354006608050c90071a080240802335012e588078080034700d908804a080af330007ac801808bf3b300004c8088d0986c00380800d211a0504806c0810f51000aac802802480400b0070fb4005e08000613f46e083c68f2a940144081da190000e483fc0557f4003c0804fdb000abc800e24fe800006,
  0x3ce140024019c6400366c4b580034050e20001438a5a8002434a530002801f0e0001e3818640026c27e3800040802dc5011cd0801233e67c012e08005cf13193082a48bac28033808009351f1ab8803051e258002823b158002609cd7eb00001c81320803cf70148a8804608015b50733a4801404cc24001e0bc978008a057674000605c21800100550080024081a759001e008054080136d0b25d88078080ae49000888803816898800120811291002494803408413830001a4808a04ba0800386bfc980004080013306ff60804a064f6c0016080232f0007e0808a0800aab12a8b48066080045d027e40812008003970f9f0084766096ac01b4080038b40fb3c812008018d90386ac8266080f0ad0049a0801c0821b39000258802014b508001208007e10066bc803c080486d00058c804054546c001e084853b0000908042,
  0x3a14c001e080035500d3e0805423c38800120801ee30124ec803c080055d00c57c804214d288000e0800a850357ac808a08003e556c4f8808a5b183400284ed0ec0024080456100759c805408000710800133033b4d005c03e15c03fc0800265058ad480cc081948f00059c81b401ebf400869a5b3800120801b830dc5ac80061444a8000a0803e57002ab48050abe224002a43e86000040f5da800303257e800060800f5b01008c80140800d13070c7c80c4080149f0014c4801ecba78000540800727002298806e693ea400340800a7f0a968c80300801591110214806e080ade70006e880480801597000c5880e8073e78009208aa54900007c82701a9f9c033a080115f012780800634ce54000e080009501df68809c08127bd0000e080280219f0000e080e5a300217c805418cd64001c08001370aa244805a074220012604790401a0080002b080046905b16d000c,
  0x5028ac00242abfe400165f7990005c08ce5e700003880340c65d000fe080015d01da64807230cf7001726fda1c00ec8532ec0034081406f000834802c086683500003480400812d510005f48020080041b004c0480220800c4117085080ea08088d301119c807e0fb52000c60804e8501742482b80802c8100e55c804ac617b000060210ec00826d3ec00050080074b6848608006080667300d0dc804602bfc800ce15868c01080806b410008ec802e080001d0bb080807a1e3e2c000a08006a1002ad880060a7f12100000c80741b685c000a09227ef00003080c6080006b023e8c806001dc4c00e6080e90f0030b8828e096f8f100001c8366026c90002e0802e5b005e5c80960800125010968801e08000c7bec89c800c61e39c004a0800097155500801808440150000d080160806265001284805a080ee67004290801808003b3037bc0804a08001eb0106c480660b64e00082,
  0x80157f000f208012080102b002e5480227d8128002665e8a4002e08021850048f080320804e4f004ebc803408000df01910480120837f61000060811018ec0000360d9444010e322d1800e20801c33001734803e0256d80082493f74004e1800017120b88803c08001a34d4360806e080230b01b56c8012080031d005fe0803408003c7a6b28881c4026d7000480728e0004208000291ec274801e080017b03aa2080520801e0b08508c81222a98980214674bb00078b39220003006558002280684f000120867b40008084530500008c801e080771d008d40800a080091d01c0d4800e08007cf002750801c08012b30a789880d40800959009d10802e082a63100012c80e008000ad1453dc80180955f4005402b04c002808004a3006b04819808234c10001a48002083f7990003088034080595d01a37080447590c80012082b81f0003d480d00801025040464818864a8fc0228,
  0x1c36c00242e0e8c002809f2f4000c09a80c006208294dd0002f881544f2bd000da08017a50022e48034080a49b00137480260e73f8000c2b1830000c080a72d001198801008007091f933880540806e1700633080aaaf701400ca3f7788000808000c108002cf0c534901a408002870578b08012080838f0004c48012080684b0068c8800a0802c9f011ab4802a080004f08000b30738c100260fab5c002e0256680038080061f04fad88292041544003c0800ceb00ca748054080035f0426248038442ae4002a0803bd1000460801826da70003a080051701392c80aa1a2208016004d02800ea0800e3b011f04802408000a30800185018b950024080086901188c803c0486fc024e08030a9000cd081e40a8b280026080127d005fbc8006036410002a08440a100049c800408070270005c4801408011f5003734803c08027af081e2480280f9264001e147a68003634208402de,
  0x2069c4001e04944000baaf8aec00fe06b4d0049608041cb0195cc8042081baaf0004208032080518f0072d4803c59f7c400040800c4100270c802a080bd9d0001f880261cbb74001e0aa0e000161123140044080b06900043480300e3c24003002a3bc001008046cf011ebc823a08003d701a20881700801c09039158804801b8180022080011b015fb480066265c8000e02aab400340800aaba5b5a48050083835f00062c80040803127003f54800608000a70259e08020a061e0004e080793f002ecc808408b633f00007480f0087fac00a2030b0802345d82f00118854ac001740697f8001808006d3099858801a080042700e72c801265e3d00004080da0b0036a8800820e29800120809c350008b480400801a6900603c801228acd0000c055c38008c0800eef191bc0831608005db0b2e9c8110080526d01f27c814e0e2e480056,
  0x43dfe003283cea3000260800cb503c17c804002bb6c0050080fdf3004334806c080202d00172480b408015bb035f1480ee02ef6800141306a0015c02699800222f1a8c00500810a7b001a4480460804549002208808a0609b4006e08068ef0002a8801e851024006415defc003c172884001e0802267004bf08030080230b03063080060800de70285e480720800871009a808090083e8d3000060804e080011502a60c8008080116902c264802a08002a5157a2084a80800757219e7080661bb2a400fe080258d00e2e8803c08033c1025b1080520ced24008008015c50ca1b4800c17a8a4008e052ea8007808047cb00178880264e1d44004008020ab015e1c801a08085b70006688072080006b279694807e081ea6300011880228ac3b400240204cc00aa1829c800960800745bd7004804607c650003003d5300014088caa70000e88042089aa270000ec8004,
  0x399a68007a080135d260734800a3c48000048059850001a040754001802a7dc00225fb458002c08145d90000d0804c1a446800060bffc400260801e2b046a8082a00802ddf09e440852e361564001801ddc4006a080007f1667a0802c080049d01faa88028081ae9900049880060800859001c5c808a070c68007ead04b4003219646800300d3078019c5ee720003c0ab28800060806fa300288c80121c2768000608032630089348026080ee73005120802e08052db00075c800208006cd02c9c0801808036b9069770804c100007104e7c880080f99b8005a0a70fc007e0a6634b00000880d02047f8000208074fb0002a480880802cef001644800e08f698001008004e121dba8808408000e5032040806c0800655004998803c0937b000cc05f2980054080337f0183908002080010108002f9070ef5008208000d301876881380814515001458814c,
  0x804be5004f2880640800043bbb690800e18bb6400345643840032094696500002880220740ac0032081f7e10003a080220a27d5500000c802aa23258005a083131300021c80fc08ba4e700002480de08001cf720de080f808001cd2c647084440810133000c988018081c69300009880821c32cc001403a604000402712c000621b6b80072083ead30000548110082e921000304825e08051250006b8807208006d900b3d48022273bd00054080055d00e6e8800c091b3000540800c77002fb880b64fe764000a4a3508001227b55c001a080398b06a570809c0230c80040a9d178009c08006f10592e0849a01e664006608058550019a0805e6ff8ac00060703c80026081375300083c806a08010850020e8803c853d4000d2080b7290002f480c230087801560801e4d00481c805e08817000146b5d38006a090e34007a02d040001c,
  0x8016b528da0086e01e1340007808081af000e30802408004630ed7a8803605ea2c002e202d400014080006502a5c8800a08003b90044dc8024020ae4000e0800199008c20804e080199905b7bc800c0804c9903706c801208a5a8500005880ac0800a7f019fb0800805f92000520802bcd00215480120800b8d100b18803c81672000205c7e60001208068bd00052c80460800529003690803808038d7005d408024,
]

theorem S0 : RSFrame.seg 52065489000000 52065489998596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014004104400101505001150411141404414144500145115451145515145154055155551545555555555115555554545555555555155555545515555555555555555545145555555545555545555155555545555155545555555555555555555555555555555555555155555555555555555555555555555554555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065488991808 0x0 D0 7667 = true := by decide +kernel

theorem F : RSFrame.finOK 52065489000000 52065490000000 52065489998596 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014004104400101505001150411141404414144500145115451145515145154055155551545555555555115555554545555555555155555545515555555555555555545145555555545555545555155555545555155545555555555555555555555555555555555555155555555555555555555555555555554555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065489 * 1000000 ≤ n → n < 52065490 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065489000000 52065488991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065489 <= b) (hhi : b < 52065490) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065489 52065490 RSData.cov b hb hlo hhi
