-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065109
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:28.822465+00:00
-- url     : https://prove2.me/submissions/d2ad3cf0-f031-49c3-a7df-636d7f90af38

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065109. Every even n in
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
  0x800b65767dbc80dc080676f0005f4809608119750018a8805c02878000284e68d0000c03fcd80020075518006c038c00002a26eedc000408009a300579c80024e9260003a080b5ff003d44804834acc4000c2a86c400080803b530368bc802208004190800641003f310068082d09d0007a080cc03fec8024608002594598b48378080c43300a09c80280ea4740320080b6d70037c4800a0800b1b0155e8808a0811489000d5c8062096830000c09f268005a01d7040036080059917e40880640477f0001a0800a9305e2a4800c08020b100106c801c083d06f00003c802a080260b02bb1880fca12500000656f9dc001e080ab1900061880680806fe9000958801008002b300c1988014080247f0c3be0800a08000c5080010d01b4a500360800061036a20801a080144d19a474800408000df02424c801a0f70d0003c08005935f84a88076084339d00045c801e5396d0002408007270157c89628,
  0x27d4400020442580082080b04700027c800201cdb0004e0233740058020d3c00f80857d150002748162677ad0000a02163c00080802b690139ac80400276fc01eec92fb0043c0230b80008080013921cde8807608008f900513c804a0800d81274978801c0800053080006d7f2c91002cc824f800545faa70001e19d93c004608026c300730880540800449010ec0809c08011e7050dd880180803c3500a5488032080149902475480caa5cea0011c06d838004c89f3d0006808272c5000940801808005b30df7b0801c1a3cb8001e08008299911dc80200224e4002e08009a9013800804808059f30042908032080606b002224805a0210e80040080283d02c658808c99b3c0003c0801a7d007e98804c08006a16ba21080fc882a68050615eb0c012408030d70911f481d44ab9d4000e2858600006b686840016080014b0347888026,
  0x8000470dc3c8873408e73af000010800408005bf1dd8888026883aec0036030c7000240800685a94e588004400080001a080006d5bc534806402c574005025574c00ac08026ef097b9c802a0800d030dd4d8803c063cc00042080013302dce4802c02eebc0006424c580022080337302124c802c05df040034080ed3700120c803c2f934c00022fb798000c0802da90020c0801014c760000808003cb07c2b0800ac17484002002ff4400ae080bd4f000c2080f6080a6d500c22480e4080248508ba84809c080064d64db1c820e0804f3f001d88809888fbc8028208002dd366ca4804c0809cbb00047480080db3dc002a1fbb980066081df45000214802a08004bd027868802208001e7080030500d315018080a9b4007e03ee3801be0c166c001008000bf01ad9c8104080006b18714480520801a2d07b780802a080067900c804802409eb7400025c88e000b2,
  0x2f4900008098d2000dc05e9380078081561f00013880fe03557c00240f130c0070080c81d000564804e31cf98000c046e60001e080b9b7000b7c802003233c00dc02022c020625daa000e4d067f8001608009a933ad4c8068aeaafc00c6114bb000166e8dc40060343d34001e245658000c0e0bb0004408000bf08002f905dae90072080019100bef4843e089b78900002880160801a7d033e7c804822632c004e04b750002408118610010c8806e081c7c9000724802e073650005406eb08002408007ed0181e080380cedb000460a709400260806d610071d88004080018508001fd01125100a8080055d106800803e0816237000a0c8028125a54008c0811a1f00070481fe103c60001c0800e5d009ee88030a8fa68001e30a92c00720274c8008a0800a991ba47c803009937dd000024804a080007119dd208034,
  0x28d94041008116c3000c7c8088080006708002f903d825000208008ad18fd8880060805a5b0002d4802e4737f000060800517002f1c80260824ef90000b8802a08029bf01039c80583490740024081b20f00174c806c0847e630001bc80f208023ef001730801e081babd00109c8010080240b000a1480800826767000ebc81ae0805aef016158822a080051101d96c80a01f934400600803db500044480020804dfb0047e08028080033512e490801423ea3800220800de703063c8032089fe9b00004080060309bc00160800f4d06e0588186080044f080060700471d0008526da4003c21e13400040800469269c04800e1735d00018689aa0007e0c15e5500000482b6088a91100010880c8186a5800a8152db8003a04de140002968f20003010c40001f0080035b808ce081a008004d5007c608028080014b080f70801401fa1800163510cc000834b4e4003608004c11045c0803c0804337000778804c,
  0x8005570045888046a2303c001208006d901ab38800606d47c00320803dab004168801e0801c1900347c80640801a6b0012e480060801ec10070f880144d710000e808012410034b0805a08000970866ac80120800bb93a7208804a0b2f9400400800b030072b480140acfb400060d44b0004e0a3424008e08140210000d880c608487450000fc801e0cb1f0000c0800095080011b1ecf79001426f5100040080003b1ae6b080569b9c0c018a0fcc30001a4657dc0012206218002a85ffdc00a00809e8100adc48120080083f0040bc830016bffc00ea080052f06b8b0800608038dd01b42c80440801ad501eed48018080809500ce9c802e0801b3b0913b080aa08008ef00da9c8130023094001e0800cf730a80080020802c170823f4801808095e9000dc4802a4cbd7800360800b47001b748072c8dfc800ea08605c02da0801d69020a6080a8780c300002080b1b3001a848070,
  0x801ec500096880460801a2f004734825802369402ea080057700804881a208125f50034d48020080026b0abcac80a8080027701699480060c9b7800120801b7f00430c80060800f311aae48805e083c3b900032480980800841004654811e080064975e220800e044c54000a0ad670008a08002e30202d480062c3790001801a8e0005c07ddf800a8ca796800e808016cf00f6a8812808004e109963880a001ebb801985547780494cff3a00064045768002c0801bef13924080040800e21003168800e0b3824002801e024005c141e5400820853fe70001508026080015b080018500c2d50010080016703318c806608009ad04c9c88072053f7c000e06d388002a0957a4000a080001d08003e50847b1004808019b50a75e0802008079af007960800a0800a6f02dcfc807408083d700321481cc673914015829aafc02167cf210051404d598008c053d70000c,
  0x1ced28001e0800d0f04504c809408012312574b4802a080077301ca7080183f2700001e08040bd00543c804208000890747c0808008026290e44c0802803177000600800191011130804e0891b4007a725c60005e08006bb06dcec800c08000c11baa1c801e080210d0737d0801208d7ec005c30785c000acd91a0004408004b1036c088040081be650013f8802a24086400380809841004de480400800709003c9c80d2d7cb5005d80802f7502170080fc0803923000b0880c001dae8004c08003df0091508032080065b06557c809608822000160800ce3024e3480bc080011504d65c801c08000e50800161016dc50054081b54d00009c80120502f80014082c5d9000050804608001b70800355009d450036407688002408027c1064410803e08038ff0019cc801e0800eb1001c28802a0801d69163c4c80040807741000b4c802cab8c1400120819bb9000140805e01da0c00ec5c19bc00d208000c5016af88090,
  0x85d1c003008012b517549481922a13b0018808db2002a60802bf9000b5c81e608064f70053f880ba52d28400060816d3f00020880540ae16000100809ce3001a4080360562bc000602b368001e03f8f400366625e0001408007516b5e58803a18536400840ca6bc000e7cda20019e080b8af0003148012080340f001b80808e61f5b400060aa4780072080637f005184803c080854b0023f48282024378039215efbc020859316c00360296e8001e046c8c003005ab7c001408c6b050000148028080446f000474800e080ae6b000218801264dc840028080015bae0bac806e0802605001e98803a5bbd14005c08006cd90d70c80ba0803feb0035188040081ee09000e5880fc08086cf0002408074037d9800ae0501dc01f20800c258698d8844a1e0014003606792800180c0988009c08001394c53708024,
  0x80b1050032f48060080006d080009705319d0002080096b03d268802a0802af10615c4801801e28c00706fdefc000c08d12b7000054803ea3af0000a00806241011040806004a10000fc0815d1b00208881e00806f65015498803008b6d1700007880181f630800800800443418448800c080082104f12080b808000df0c2610800c02fd78005c08000c72c7620800a03e6640210020f1c02e408000974298d4808a0800b57029c9080060815ccd00023c8096118f18001e0800bf500149c803a080149900823880440803ee101ac20802a0421dc00ac08003b30144cc815808bd4c300001c8052080116902fb2080140a14c8004808ab08006608002ef24f32c80187c16240054a07354004c0822fb10000e4811a080000b08000719e9d79002699a07c0010080013d080018505582500bc0800dbd0058dc809c2e594400280b92ec003e0c4c70001c08009c70121c88006080595d00ee2c80501c8e6c001c,
  0x143f1000c0080127104803081b202581c020208021951293a8821e0ee0ac0306090860100002080120808c5d00248c800a1eabd800621befa400760898e0f000018800c0587a00066080030566066c802004b9f40010080017f010a0480daab4b80002e08000c537416c8026083f18b000188803a02c8bc0012c9da400068d09570001008000250d87b080680800035080016117f181000a2e2ef4003248f1580096c6c83c0076513ab00020080013d019f108096080ebfd00037c819c03a7c400189ab3b400900800071090aa4801e820ec001045c1d78002a0805b7901bc2c80280800b1500dd9480320800ac1006fb0804058a910004808004e10da8e08002081895b00179c802a617728016e080108705461481e008073f300026c82ee174350008a026d34001608002cf00ad708030717d50000c094458001208013bb35fc34809c,
  0x80280d002fb4801859906c0048080028103b0ec8034073a4c008c080003d08001cd05b4ed00e20801f010025c880ea08126401f20800125080015b0203a1000e0801ec7003fec80a8231724001263b9b0016c0800827009a9880a40bbcd000220800065442af4800871b22c0036995cb00042320cbc000c028094006a0432c000508af82000820800e7100474c800c4ea6ec008c080732b00187480d00261e4013208005270050b881942ff14003840803d19010fa8801679172400260801241004e4080340800bc304bbb8803c1bed600014059768002203f024005401b1a4006862cd74004821766c00047f8b3400742c6bac0036bb6550001662091c001e52dd48001408019db07c60080940806a69008148801408024f5044030805416a3980088731988008c080136d001be08016088d2fb00003c8012,
  0x800595006cd88030081cdc50002b880020801a031f6234802408002938ec2a48034080041b0615cc80240800e75066d5c80560801a7b02093080940801a4d03580880f6080276b0b1744815e354be0000608006418b5e5480d60901677000048802a08003ad00738c800e0800a57c80588804eb97afc01600803191003dbc804e08001391b5b80822e086782900003c804a5df050003c0b444a700000880120800d550942a4830a08006799cdce0808007cd20000a2fbbfc000e42607000520801f99003234802c68d8fc007ed63318003a0842b65000084807806432c006233b3f000280800c5b03084080f20801a87000b44828846de1c007808058030006a480220578e800ea1c38540074061fdc008804fac400a40dc984004c126e3400cc0801475007e9c80aa08008290041808036038aac00dc5db0ac01a4080c66500917481be146c18001c4f8ba00002,
  0x83bd2500019c80180801c8b00448c8012080020b0b9d7080340803ba700844880f804ac18031e881fb4002e7dd000004208049e502b05c80128cdb58004a08178030005fc801208002f5066b2080f40818221000138812606020402ae0800c25033910801e08ba60b00002c801c08007571ad5dc800208003050050d8806a37a2440012081c427000420801a3e282c001008010390189fc80020236d800161b072c006008003477c99bc802c0804cfd00047c805808018130071048084080cbff007be480b0037e4c0262080004f08004c102d259003c08000e9024090802094c970011e78ec1c00fe01f528006c075ee000e8c5a2d0000202116400220807e6b008dd8801a0724f4002e08053fb0016f88018d43b0800143c052000ba084f525000064830c04b71c02640d060400280622a40020182da4001c0802e8509ad0480200ae1f40046,
  0x808e7900194480a4080028d010e1c839c04073c0042095738000408046a900414080780800655009f9081f4080144501f6788048080078b003148804608009fd0194f4801e08016ed05151080240800d030322f8801470a9e0001c08e93e3000018800c0800b3f0237308086091fc23000044806a08016f90471308014080ef710002f88034059d60006208032f3014dac803408001250171b4808a01cb6000840803fcd050e988030081ded30007f8802a03a3ec00442f4be40138088b0ff00001c8184080b3e300047481260802d7104e46880300800a630d4f8880080801613000b1880946cb700001e13542c0096076ba800560cc7fc00407b8c94004a08060650200d880d001fc980368083544f000068800a0802669093e1c804408002e7c606ec801258e95800420fee9c0006080006b08000e90fe7b9001608029d700162c801e0804919002370806008aa845000030817c08001390243e8805223409c0008,
  0x800da30010a48012084ebd7000060804a1d3e9c000c02c944001e0802e3f004018804c4147e00068096c28300001081a20b9904000812e83c00a22e8cf800d208c1d99000034817208057c50016b0806e080135702ea74801008053e900093c801e02434800b03e211801720a3942900000c80060800209014a7880680804325000838805408003732bbad0800a0800607059e2c8020080a4ef00017c8048080099b47b11480840204ac00c6031118002a07f12c00220803ba5066d20808408013930018d8802a08071ef0036fc80144b0034004829d674000408011590d626c80780809041000c84802a4a9ac000da08007730034dc802815201c012c5f95a40036094ed800480d0308015208015d70bd83c800a080463d00777080020210dc003c081b6a90002b4808202e35000302b5e10003201ab24017293e5f800c8082dfad0000588016,
  0x80205f000bd8801e083bd8b00048480ea080dc7b000188802808001e705b00880629c7d2c0022116f10001abb54cc00040978537000024803c080481900c9e4806c111eac00f81001f49002864805208000831017f081141831f801a090cc88050808012fd010ea8803208005db0098cc802a080062b0705408018080115f06af30801e143374002e0475c8002407edb0002c08313c30009c8800408054a900f6f080c8191b40004c08b71430000188044949f60004c0807fed0010c880322fc8040004080694300024c80560801337000f108034819408002c5c0a70007e34d5dc000402937c000e51aaf0001e02354c00d810f94c0076572e38021008006fd652ae88348021048011608005b30064e4806008025cf003754806a08002bd0aeb28807a080025f080033d0092e5002a08002410ba2808012085b0f300007480a0080124700b5bc8006080032b3abdb08066,
  0x8005f3007a1c800c1790040002a38d78005808001cf06241880247e07b0002408000bf058218803c0e9cd00036085dac00060446e800240eff100018080007f107b8080080800337035db08028080002f405720802a24aefc014001d474019608005510bf22081a41ee088003e0d432c026e080008b046080820c0bd9b800c035e378003c08011fb2aaf3080400800133080028303ebb100120e6934001a115948000c081276d00028080300800029411a60806001c4e0005407aa98004077740800960a3f44000c080161500180c820c11394400040801acf097b24807a022fa0000608005991b178c80580800fd3002e5c803e0ce0180028081fe4700016881fe0804d0f00684c82be082b05d000420812e080edf100262480c4080018d142c7480bc0802287065434800a080591b006a50804a080676f01da8c80be081824d000de0804408039950444588030,
  0x8000c516430080d608004cd00f15c80320554500034086a78056a080009d3b3f9480d45fbc1c006605ac40005e02af8401629ac1400008080079d0b8b50808a7f067c003c080147507a204802a0844aef0003708012080e05300227c80060800a8b002b60802e54b064007813fb3c00544a3154004a0803aeb000ab8802e080081532778c801a8540a8001ea730b4003608015670036a080360df8ac0022089acaf0000308032080341300119c80582c066400264723d0001e037abc00240758bc0018080820900065c80240802ac500dbf4802e0800fd103e4188032080392506c3a4855e2ae818005e080059900768c801808007c382cfa4805008021d70458d480660800883001f0081c80752b00022080871700707480ea06eaa8002c08041bf000b008034045c4800aa0ae17c00540800cf10148c4801808014b115ecec80249f131c0070,
  0x80099b01012c809a08007137438e0803e1b475c000a15d470005a080026b060324801e0804eaf014fa0803e12facc027c2bcd9c02be080032908e030816808006650109a081a8038b500006989d9c00080802fdb00829c804012f894003024c3540066462948008441d6c000080806f61005290803c080028100c89880c4080001f08004a9135811004a080474b000e14800a080a4f3001c38808a0805071001b6c8002b3c0b00082030a74006008026cb02b8b480a20800e21254ce8808003fda8001e256544002a35649800720828dab00079c8460080006153db048042080013703fcf0805c080013d01b9e881563691e401da080375d0038f880220804109002e7480480800ab5171444806801ee6c001e0cace80022b73114001a08008f9003ec080486a3790001c080e2d9000138801e8dc47400965d1b90000c08093ef004b7880ae3d4694000e,
  0x801b7300163880e4080011901848080fc1bb6b802366cb2040076083032b00039082fa0803d1f02484c80860808ddf00f6d08006080149910c214803608078070004b880400196c800180806811009978800c0802a89016470805408003b315faf88002254c0c00360b3080300000880221672ec012c05f544002035dacc001208005032441388022080246b05d9b480484515e400d2080556f0211e080729365dc004a080a82b0005d8805a080232903070480524fb810001208008330c8ae48044080c7fd0030d4806c04196c044202e968033e080013300de5c801008005bf004c8c801e080067f005070803008045f5003630803e0874ed300002c800a080016f00b4c0803c08008a535b6988122c0fa7c002e08003d708004cf0075a9002609b70400360cf3b00010080121d001fb08020080497300ca30800a40ac7c002a0ffc18008008003ad03261880d008003fd437a18800e084d1fb0002cc800c,
  0x8004a35f0cbc800c185a8c0024081095b004f3c801608000e92436f0806808936b9000040801e10eb0c002e2a190800c0034db800303059580072084c5cb0000fc81163f05f802ecb373600224081e335000c988244040770001a05ab7400244c796c001c02bb6c003e08008dd03f020801c088848001e167cdc00028edbb8002248a20c00500800e7d0015d4801c0805e4900681c8080080079f009fc480160b9160003e0800e3500149c8046b617380054080221b02b1d080a21589ac019a03d108012a08102ad000d1480f601b5b8004a080543701127c8028080650b02256c835608007c310d9688012041474000a080f18d002a30804488ebd800280809733003a3880ae08132eb00051c8134090db93000014801608002bd00e5c8805c0a3e100018080015b92d0408024360898001e087635500002c80ae8289e0004c,
  0x765a4c009601e1300030b60fb0002408044450005f8801e4618f400ac080110b002f1c80080c4690900000480160273a8005a4df3dc001e05a7f800620835ff300004480280800c0b00ee148086ae540800b20800d8b00a5b4810808a41e30000248032080169300da908024027da8003c0221f0000a08005db00290484f8080041b018b7c808c080048103f6448048283bbc001808004fd2d874480720988100012080008957628c8016315c000078136590003e080089f6df6e4815a11166000362c3304000e049628002404567000400800d4f00a530811c080023b0b32d8813c14af60014008038b7008c2080160814765002db480cc0808ac100d3d4813a080486d001078808408000530681a0803442a7b8004408431c900005080ee77d72c02180802b69049d5c8018a7a3d40022080006b08000a30fe131007408278d70001a880a60808ef700255c80b0,
  0xd009c00060693e0005835f91000200821559000070800a080f5db000534804208001e704a358802623a5d4000a44f7d800240801b250094b0868c080047f12b0388004080457f04d250800608104bf000384803e080d6c7000158800c2ee790002808064f90002a0800e165bec00d208006170a846081600801c45003660806e08077b3012a0c800c07372400307d7f1c006408000c53fc99c80181a92ec00080800d2b0148dc806a0800125036870805c0803bc30492c8802847524800200800fa3001148803a08003a100bacc8050080033b5fd6c4802a0803f3700194080d26aea0c007809382f900003480e8081bfef00059480260804c990006b0801c080044f0d9008805a6edf0c006c080030500d8b480780200f400ba13fde802ee080285b00093c828e29e1d000142034f800280841e1b0001c8801a08ce84005e6d4e68001a5d200c001e0801f390b5a78801e,
  0x80059f0e0304800e6155780028081386b0002e8805c10bad0002808002a1048e408050188120004609207c001208002e7472bf0801829e740004408e6e8000a021354008c0804f7b002cec804e0800a6f6944b08028080038f009a20807206fb4c00063c6b70002a4b32dc00980802225000afc8028080c5950017048060080006b0476dc823a33ebc800320d3624012c393404007e7376b000b232c7cc015e99125001f260b594005a080095900741880340800c5f017850801e5b6074002a06dd4000063f20dc002a080038b0388e080121024bc0050080cbb90001f480a006fedc00b6092115d00001080460c49a404e80805f990004f4800408002f9006ef4800808030a9073f6480481e74bc003a08009d907fc3880de0800ab58e1cf4801401edc40010080009708015480b008008bd00c6bc8036b5a9d8001e,
  0x153444004a025630002e08002770800463009dd500360801e4f0761e88024080003b08000bf3b37c1000e09f49c00240818809000f34805a0863751000218802409116000ae3f727401f0019c8c01e808058c700398c82f40812dbb0000bc80e808004b10f5ba48080080ece90005ec8006056c50010001dd300090080e363000330801a080468d002b84802a080336b007018800c08003a13d89d08010080015d2ce4d080840d7bc80096aba1ac001403ee3c001608e8d8004eb92e84001208002b3064a2880082b9958000c1bae400034080143b007ed8801a0800be100757c804228d92000640803bd102c0b880da080049d00352c814a12f05002d6dac2b4047a34e970004208009ad01c64c805808016450136bc80481e95c40002080013d00f3288046081509b0004d4800c2fdf6c008008001a5048ee48010080fa990003e4809824ae8c003a0806e1700b1c08006,
  0x3f428000900802d1f0158e08024d994a8004c0800257009a80805408008271570c8805c0800d130042e0801606771c000808005cb583b94811808271f30001a480840824e83000e7c802402b20c002a070cb003140e2c5803cc20f0300034080118d002dd8802608297df000064801c0270e4003c0802a1d0a84d4800c0358a4000c08025b1011d84801208001bb26734880626440fc004608068ef01eaf88060b86158002c11be50000623a20c00220804f090004e080721fca1c005a2695c8003808048f700aa388024100003b153b3080123c0eb400ca455898002414091000123682d400360800061080007105a30100c8034ff0001208197b1001b94809603c460012a08189410001bc82d00910a40132af92780114036060002079be20001e0e1494010278e420001c080038b096f188180080a0e50022f88042,
  0xc99c0007e080fadf001ee480380cf484001e111d5800043a41300002092bf170000148012084cf3f0001a8802a08354250005148058080043f0523748054081171d003eac802008206830000bc80c60d849001740800ec30db09880c6bcea8c01cc0896689000054806008001cf021f54810e080024b032e08801e321c54005a0c1878005407bdb000020633ac0072080007108005a702c489000c08020270077b08028021de0004a080116300af1c8180080091d00c8bc834008215cb0000b4800808079b7017e4c80240ba5e4004608055970026b8806c08005992700908006080181d00f534c0180800409012384803e0803c5b001f78801008adf3300007880080856a1f0000388046048f240054021dbc02b40800fa304dc84804e67fe5000ca04d58c019a080269b007c588004080f65b0002a0802ca1cc08004e082fba500010480820c29e8000c0d779000ba44c6c4006e,
  0xb25c000180d26f00014080ad05005038803a0802c35008184802008012b9005c54802e02659800c608098b90006b4810ab8a168032808000ad0b5758842020d858024002a7980008081aa91000ab880580801297256458805008008c312a8688004624cc000140d8aa800100800b1504e048800e081d2ff0003a4802467348c000c09cc740006305f5000720563b4002a08007c300a5588010080026b2d2e68802001cee8004208b6ec900001c805404480c001208009350282f880282e80d80002080dde70005a4802410bf74006486007c0122080234509ade0801e080e68300640c81d20800409004500801a082ae0f00008c802a0800175706d98810c0807b01002ee08258080074f00e5b08002080385300b3e480ba0800bcf18c2d8802a08052a5001cac80180800883028c54801864313c0070080a0bd0019148342080842500c36080123d6d7c0012067278000c,
  0x82ca000340800b2d00e9e88020080549100510880280594a803da389d1c005e0800fad13d8f880f20801ead000d948432081b389001b508048081d059000aa080540813951000248800a08020b9035964805008003a901ba3c804c0800503004614801e0800067080011508e171005c08019b113e298809418d350000c9aa9b8002408077030044d0801e4fc8cc003c080586d009e4c80420803a130040f88006080011b0f468c800808008f900ec5c800c0801d350f742c802a0c1c300064086688003c080e81b0029708084048ca8006c0801bf7026c7083801906d00582150a3c0018080281f01e8bc801608001b10197708038085ca3b000140801c02edb8007e02d8f400860843cc7000380801808001d301747080340800c410075488026086572300002c8028080220f01e5f48014211a5c000a08108950041d0802a08000430800065035d6d00080467cc0024080015b080052f01673d0028108d2c001a081c5d10000e08010,
  0x1825fc00100ae0e4001e227f8800b605493400700a52a0d00000c8044080041b04991c800c0800061080010d0545cd0096080332b004dc080c07dd04001da4683bc00520802a0101e16880b6073ff401a208016bd00e268806c0800a13039060818808bc1d7000050809001d8f0005e0801bd90c363c82d2100630001608034f1001884800208004cd0240a0800628e48400280f7fbc00ea08030370042f0804208034af017b74801203e778003c08286670001b0800c081538f000258803c080023b0800265025441000e0855df500018480420800925032e608040080022d19f560812602aa14000e080085d18924882b20803277003e74826408008ef01f69c800a0818f9b0000d880d208029e900e19c80120802cad060cf08062036a9c007608022bd014e808098080f547001c7080300810957002330807008002c5005cd0801203b51400181118c40026029bd000045933e800240800043080020b15ca210080,
  0xf7bf000420a2170500000c8036a4ce200002079c34003c080bdef00530c80367bbcf800301ab67801020830635000104802a08007d3044ec080300804cfd0029e0802808000c5136050800801b980003414ff28001411d410010e08070f90019dc801221afd000040812d6f00082880484c22e8000e82e83c0082080102128e19880c8756cf8004c08000d3128cd0801a08051b90004c4801c0994cc500000c834208040f900d860806e080048b0518cc800c0800e87002ac48006549b60000adafc64005c166bd400b208006f70482108032481f0c001208049b5001c1880782aad38004672131400c20800281006b788006080189d000e44804208010f301bbc880280347e800a4135d0000b4332ab800060ba1c3300000481f20a00b8100000880dc080009708000ef019591000c1e2448005a0800c83014a8480aa4fd230002e1c0f5c0020,
  0x80049d1916f8801e08004b1128cfc805414f39c00300800b11026fec81cc0801ac90048cc806c20b1c400540800dbd01b6cc801e0800bf5001b908080437e90007827536000e4080001d1b05f8840e03184c004008003e5017dfc8008080011500ce54801c8ee78c005c0800fa70137cc80220803853006f4880600236b800540dacd0007e08013eb022e0c801e08021f500fac8802c080078ba2a60080582aef70000808004075ac44080a2081eeef0001c4800608009050056b0803408009490151f88152080030103cc7c82500f4e8400a2080389901b90080d408009f507cd78801801f71800220819c1b001a4c800808d4f9f000014809a2341e00056081869500071c827a0800427b8260081400e8e8000100c71a0001402681800d2080026900a244801208027c102a3108018080f8b700304080109abba000140792f8008e0805c8700fa8c805a39d7580078081978700025883b4,
  0x5a4568007c049b90001a08006bb00f9d4807e08029bf06530080063e3c6c000c08d71af00001c8088080139f00161481100d7b7c0370060e64008a1893a8000608004a9075894806e047210001808016450021a0809c0801e25000a4880100807bf100070880724ffbe4002408040f700a79481040802db300114480540814d5500149c80904c42fc00c0080036d0c52248082719f58000808002d7053308825c0802af100390080209da0c00046022f44003cd5d764000e080445100a8e0817239567c02722ad918005408003711b6b30800c052eb80004bc7750001e0800f670013a4827011c8140186026328000c18d8f0001408001f300dd68801808006a302baa8804c08000a708000b32f95e10030a7d180001408002950800397014a5900340801d230138308032081633300242c805408005990030ec80300812cf70018f4812a0efb5000de04479c0026,
  0x86a03d0000fc84700f74e40028162c3c0042080ff5b000558801e02dc9c003208014a1001dc881080826dd9000278800c0800e870670c080485bd4d0004608033f100afbc803e120e38004201b45400184f7a1c00b808205c3000aa4815801b12400580800ed502853c80720a91400068080fb47004ff081140302d8002275ec040084080055d01863c800c83db94000808009f54ccb74804e155878003408001cd01aa9080f2080112d03ccdc83480812fc01c008b1ea700003c804436ebac000a0804109053c40806e0804be3000f1c804803cb2c0054032414002201c7b8002a587d84000c0800ae70020ac80660803277078210803008024f50008d08002084642d0000c48004174114000c0807d1b0022ec814008001af02722c81480800b1b9e306480e60801271170270800412c8b801b0080017b00e7a8803c0be830000808f93f1000020809c,
  0x802065014f94800e056be8001e0803517000e1480240835c030002148052c5d5a0006e235f64006408020b10006cc80f0080013d679f4482dc08183b300159c809c080b8c100abb4800e08018c700de70800602413c003c08024df0032548024162214001803b834009001dcec00a008147dd0001bc803208006f70bf230802a06b3e4000603151000121a9bac00c4080009706489c800e0808e6900c86884aa0806c35003644802e0398b80020080031300cf08801c1bda40000c04b8e8000c0800edb005fd0809805b3a000f608102bf000c1c807608025b10081a88024080035b008040800817dbf000520809395005ea4800e0815f850000b080d635e77c00440800dc91895fc80a0020274008c08016af06fa7c8034049ecc00560a7fb0035208020ab0c25a4800608021a1022320819a080006b14a37c80460806557001e60800608005d50ee854800808016e5002e248004,
  0x87173b000054800c13887c000ea5b170000408089b9007278802a060354001808004c10260f480200f303400047221b40060080098f0ec61c80fc0807faf011574807a0802063008b90801209305c000a07e348008408024b5003b7080144ee998009a082991b0000cc803e0a4e480034040e30015c036ee800c60805a1f00fcfc80e605176001d81e98d00122080019904b35c800480547c00129f9a80001404de48000608b6f6f0000448010049f4400a40800a850f0a7c802e1e23e80344125c0000046e992800600805675001e78802608001e702404c803c8ab9e400d2080227301de10800c0892f5d000028800c01eca0001c0800e7d0be848802008004a901d2a8803403c0c00006106ddc003608008052ef5a8800613d79c002008000490da554802e080021d03ea6081aa0800241a6998c816208009eb10e2b882b2,
  0x2df00006620643c000809468270000148052080049d105480807e080e83300339c801e1d7dc8001e2260a4002008008f9001f54823a080125319dea8800a33e2440012199aa000ea0822b67000204803e03aa900402080008b08002691a2175002298dfd8001e080028702c70c810a0806a7b000e3880840a30b01000010801608009070e5bfc8006080028d087438801208d39810000248056730b2800ee183ec4003c302a0c004808005810aa04c80a446f97c003c08887fb0000348018438c14001c080575f00155480122bdda800788f74f8000c080048b0186f0807a080047f004174802a6439b801e4080064d023ee08048bc29b0003c08344ad000078805008028c10bbbe880d0082cdd10000a880e00800e6b0191d8800a0806ae7011cdc80840a79a4900000c8210080013708001391cfe0d00e60722f00042b686dc00de60815000e408000bf0b0db882ac4bd4500046,
  0x80001f08001191337e900620801bd10013248096080097700183881980800b7b67c97880d6030eac00568893f001d808001af00df20815e0802777000604805e09f3d80080080af990055d88006666c1c0172181548007a080b3f900051480160802f0b007818804808004fd00d578802408000c108002690249010066080289700078c803e0b5a4610000088028222528006ca4b17000380801a89058fa08106080410b009ccc8014043db4003a193de8013a080279b00130c811408017ff000f7480040804eaf00566480789585fc001e081b149000198805008003130087088348068848019208010af0265cc81d408189dd0010ac8046441ea0000c1594c8001e080061f0265a48024080008b2e953c802c098dbc0006080006d8994a0800408aee7b000018803c0b00a00012a905fc008a08004550ed828801889af4800120960840008101abc00540800b5d3080fc80060801c4b01da108028,
  0x8011fb00acb0800e0802a8b07867480420826ebd00017080a808006f1012f4080062abbe4009a0f3f0000241660f8000e0800d872bcb1480f09e608c0064dae95c0048080d62d00441c80b00d62a40198082c10b000364802a080323500118081ae080143b008214805408000a701e6848006080020b0d7af0807204295400a4172bbc00d208043690006208010080015d0fb28080081db31002aa0808fd5005c4c802404e084002c1e407c00a66eaa50001493753800160567b4002630f25000160825b290002c4815008004692c0454801808008f9b23c14821e086d2f50000888244080d3b10001b080120804bf10048b48008080187f000a64808e080080f3082808008080490d0004108018080db4300314080600800377029180800a01bfe4007208009a3001b7880aa080312d0088fc80be08002bd00613880720269dc00140ed46c0088080330700144c8044083ece10001348046,
  0x803a87002ea8800a93b25c010e083e85d00010881100c66c8001c023c1000200aec700042259b1c00e40c2cf6d000004810608006bb0087788044068b9000220d1d3c007e3b3e5000420802db3036a44800e042e300048080004f036b0080fc0800ae501cdc8816008039790006a881dc0809c4d000410811805fbe0015883f89000301863d000580800aa90bee6080180806a8d00033080260911bc00100247140066021a980036080119b0210e48018063ffc006e060c40004606dd4c000202bbb0003002bd3000060805a9d00097c800acde630009008005110ced30809c0404b80218080089b014ca8825808001d3162da8815c0800edb31d0c0809c081cdcb00096882260950f4002402010c00721d895000541269d800060397a400140c19fc00360802e030488688016080e4eb001cd48036,
  0x518538005c080094f0076f080303e57b000300805afb0028d0813cb6f47800cc08009250077a0802a0643d4002a154f980008b5af680058080ea35000138801a08000c52b957480060636c80046563a2400202a101c002e0daf10005008332d70008f0807810d3000216080d28b00030485287e4e1c00f6080c115000598805e1d46b40030080016108001f30236f5001408019db001bbc80460864bad000078800c080013d8fbd10801e137f4c00020800097026090801c08000c509a578801e0800a1f01a9ac8044080035b004aec803c08283b5000064811808029e30218048026080430f00188080280df470007e080503500788480060a7328004e08032ed00dfa4800608002a5009480820408019a9025c3883920801381188a8c811278fb1000ae0803fbf00255c801408076b70011ec801001b4bc00140803a150022cc80600833cad000304809c081dcb7000dfc8028081282d001af48002,
  0x55b338001208000c108001cd0587d500640a55c6b00000c802c649334003a0fe2e0002a0800355006114814a080dc5100019881e681534c0204080017f01599c802c08859c700011c8060079844005a0800151014998802408002d702a490801c7c37580032080023b01df6c8004cc60e40042d5fcd8000e0d76e400a60800ef9240e408188080616f018dd082da02d564003e082f7b3000100804e213f2c00a202092000303325c0000c0fea08012c062e90008e0925d0700000c8050080059f03da3c803a080030516a0a080c608091c900102c802603f6c8005a139acc004c080a37b000c54803608003b907aaf0811408d1c8008c02119000360819ecb00144480280b3db40036080195122cf3880060800fa7003d74804a29c9c80172080019900e42486920801d3f002180800a08000e5013aac801408048a1002114801ccba75c0006080083f09b700800c,
  0x800d2b4d68bc803002a1d400bc08045130036ac81ce0a85c0028c0825dcb0000d8805c022df000366bb5ec0046080025f16f818801a8eaa64001c080049300323480e609a940011808000590fd35081920801b37052f2c80860801003001be0802a3b6b0400300b5444000c083622900008c809a08259ff0002a0801803267000320802add0062a4802a080890b000398800a02b944005408004cd052df480120800f0b003e28805a2926a401f20e2e0000c24cdb1c037008001cd007a648054080082100db84803c081f79b0008648006082ed9f000390802604cd5c000c01ecdc003024f344001e4fbd90001206854c009408000d302472c80560800709008468801008128bf0003488002030fdc00a60348a8000e0811081000364801208001f71f308880760803745069864812c0803d43043e9c821608003fb02c898801476909000060800805aca39c8066,
  0x8762c00dc021c3c019e634470014067a3f0010c0e380800960801ae300212482720802089091a188100080041b004788802c029ad0000a08005ab003c6c800c080017b2ed31c803c080014b2a993c800e08005170b0ab080302e33f0003014d4300028032a0000140c0148002a080040701f5bc8052080088301722080380800bcf001810803096d970004c08004c10294a8800821a34800780857c8b000188802a0800a97459524805a20f890004c079518008c08002a5080037300d341005a0801b7303965c804008a11401462ad0000306080064901141c819608355330000788014024fe001c607707c00300808b930011f4803c702d2c000c0a3a52700000c8024080007f03bd6c805008079930099d480162092b000a8081666d0003c080780269d00068166a00001e03a1d40054080032900e7dc80540d309c009c0bbed40004,
  0x80276d0135d88068079bc801a272b82c009e66fe18001e147bd400046f21cc000608000d3080025902f9b9001e08050ef000a1480300819b7300057c802c0454940006088e777000098804c0800c310899a0800e34a294006a08abed50000308018080001708001750bd001000c232d28000e08009a90b4f1c8012c9f8480052146424017a0805227001b90803c0800dc70e674880842f55900134080667300276880e4080181303e120800a08008db00918c84bc0805c05000d2c801a080bbed0003a08028080032900a95080847dbf6800180800593002da8800e0806f8500b6b4802a0822ed7000758804e0804b13006dfc800a06e538004204c8cc002cd2028c001e08023510278e08018080042d1537d08096592b7400060800d13273448801608059e90039e480d4082472700036480760a4718000e080340f0007f481080207d40028083790d000204803c1698e4000e080046900b8a881f2,
  0x802be7000ec48030080a5a300678c802408f1bd3000054801e08005650e2b60802476ac280002080075540cd5c803a080001d0800083bdd9e100140801f4b000b1880280809f2300f078805a08006f100470480da5fba800024080298f00e398804e08057d1022154805a2e7168002a080563f0002b480220800af30155d0800602a5f4001208004e10466208060734d6000c80828919000350805408190330005f8808eb43ce400bc928a4400e8081e973000714811438ea6401ce080001113860082f608011a5060cac80de1a5f4800fa0801f510009e4809c10221c00144bca3c00360484e800241707d000485d1240000a01cc8c001ece3d300012080013d01431c802a02c358003cbede8000122263bc0072024bb800aa0d6654002e2d721800560800aa90403ac80780805aa900108480600800ed505698c830a080031d66661882840772d001fc,
  0x88f2c001201ee58002a080082300648c80140805215018e5c802208002dd2abfb8802408002bd03d2c080f008005931f04a0800211869c00120800bc310ad38800c117aa0000a08008711c740c803002ec5c00a20800313063a088026230bf4003a70b438005608003b9004ce48046c2f910001408147650000f880040800071057240801e1bf744006825adc400a8055e7400460331f801220802e070190dc80ca080037700ba0082e20778bc022e0801a03039ea0823c08017950010b8802a080ea4300338c80060a3ce80036080975b00db94800c0801003002bdc80283a316400249cdefc003016212c000e028270012a080002b07eb1c801208014e3022ff88032081865900163480282b638c003208014b7009f2080220a8086d00000c8074080fd6f0003bc80660800139015f6880e808026dd0ca7e88110143588068a7405fc004c080844f0013448024,
  0x1bd2c006e1e492800420805da900286c800a0802c69042a8084820806ceb00bee48082081b6970001088024019e300026c4a894001c0802f4d00297c800e0330b0000408075d1008478800608481f300017480621ab7f8000c7dace0005a084c8df00004c805aaf0598001c10000a72262008014170608002a080021d012ae48042080001708000ad1991010076080079f001f8c813a0801d41000d60817882635000f0020f7004b60c693c00f00801d7500108c8060080071f00227480140c2434004e0800a39783400802218a85400140802479001154804e2b10d800280802285004d588036080125f002934802408010f30080ac802608440d5000308802408338990000e0801e9a159c001c01f104003816be540048080179f01a89c801e084d89f00005080c0ccfad00462080122b367e94833c0805cbf000b2480a6080022300e2c8808411ec200050080041901f400800a,
  0x808fb30057b0809a08005d100f48c800e0800aed00694080300800935771fa080663a162c000a0f4980006208f4bc0160021b1c03da38d958009608038210269cc8258080353b0017bc80100800d691158cc80125ef938006608007ed41066480260800257b449f080163209ac001a2073d0010e080122300139c803a114de000607867e0003c0801f9901a028801a2ede840016080149f087e58802a0920dc004e2d02b8000608096a1001f5c800e0800aab10bf70803c08004fd0066688016111f3c007e0cf5d00014080993d0034588004080011b0151e0803c08002f513f9f8800808003730058b8801c0800f95001c2080a2080009d05403c80609e12dc004208bc3800500803991046a9880dc0549000180041400002a028cbc001e08001250548d08066083bc8900015c80060800281006a9880540806629002d30802009965000060804a5d0057bc8058,
  0x827fe30000bc80120816d29001c18801c080033d00645080a801e60001140ac33800429e1f9c018e164ed80604080013d0317d08006080e7490009fc8092080142f2e8b008034128868000808060ad023ed8804008021130015a880300800c6d002388802a080044f0cf384801401cd2400e4081ccc700022c80240808f590001e4801608037f3024bd0802a0800f310052ec80020801f01050d8880422ff42c000a0802b8d01fe0080b63406e400520802bf300c870804a08387950000c4804608000df0c76b08002020774001c0801ef7018dd4801e080838f00040880de080a5d300038480660bb4100276080827b0018fc858e080062b19792880e0088cced000038802a0826fb7000a64800c7cbb9c0006081bda9000110800c05b108002a06b75c00d2080033d082580807003b8200018080018d09969080069dccec00186ed7440048081015900236480120819dd7000180802008008830a1cc08018,
  0x1af028001a052ebc00280804459003a14806808004cd00f9f480043164940020ba9f1c00ea0a5c92d000008802e08008230a7d0c8132080001f080047f1e0709000c0804a0f0327c080b0081badb0003a080be459774003e0671d8001801a5880076080161b057bf480121414c800a8800bf8003203461c0016080058104639880140800e9502a9e080480996e2f0000108016088c66f0000548014080ded7001f1c8054080122911ca5c80069e5fd800220802d1f0062f4801a08018070010708042080c71b008bc481a20f10f805c0080128f004df881c604abec00601d874c00022c81a8000a08072b300063c809c0688a4007e050a900024990138002ad4b4dc000802984c001e02d488002a02e48400a20287f00006081f7e900017c800a081d0f3001950800e08027c504ce1c808a080602f00292080b208068ef022fec80660800017080010d2715310002,
  0x418b0011a25836c0018529f740006081979b0000c0800808010bb00a7f0801686016c009e20d06804fe0364fc00220800c610b1f188024080001708001f333fcc100020fedec000a0342a800380f3b480016052ecc005a0b2278000e0802e37001b34801209614800d00323e8003c08009230c468080e601cf0c010208005cb4f49908144082ca8900071880a202f4dc00ee080033d005fe88024b256c0007402673800ba08056b1000a64800a08217030000f0804801b0c000300800e210394e0801826b9500074080a585003d188228081972f0021c881600284e8014a90fbf400063d402800201a301800466b6dfc012208004451f775880c6080023b04269480b2025818014c195a000034080051b6fee6880560c530c00180802543014d7c802e0a02600024101178000e08005db01b71c84ba,
  0x80d8a10008dc805a0800233008b80806e0804e8b002e1c802a08015f70016308076081127f0035dc80cea597a800880fef880050081cb3b0002f88040080402100ac6880320800925125ecc801e043fb80190080ae8b002b38804a0800059030cd480b8080328d058eb48012080130d0078f08020087cc5100017080889ad460003e0801df9013e34803c0c81a4007c080008b08000e34ad2f5053003f20c005a081e461000c20800608003a904474480222641b000c80800455005980804e080077903c424800a0801ce100b6d0801e080064d4f7f7c80aa1800005080008ba42dc141181ca250006c08004276a27088050120bf80132bd245c00ee21a24800560812ac100028c807e0801bc5004ff08006063b8c001c0806f0d0030cc802426ff1c0012080f72d000900801e02604c001202c2e0002a08048a102ea94800c08009a90029ac8038080006706629c80f408007e100309c806c0b606401700800943042a7c81ba,
  0x800aed06f008800c08231d300136080400445e0001a080038f3f15ec804012b21400c608000a71dd96081b0028bc0019e0f7fec02b8031d34028e0802da10469f880ae05f31c0014081239d001afc807e0801e9500329880180810651001588800a0812713000f9c80244e01bc003874b0cc001e08002933fc4408072080554f007bec805a01b868001687a71c0026159b3000720803b5900514c80060800509003040800a7a29ec00146ae32c00060800dcd030e18804c027420000e0804a89005a94800a0872a55000150801211af3c004409c25c00d6080470f01b108821c0805215002ca0853608032e904cd2c803408028f70008348002087d79100009880a2081997b000c648004180c9c000e2894e0004608003ad17e53c80260804ded00039880581544e8001a080159101f454800603392800520826f03000ffc80120800515007ad080140804c61039c88803a,
  0x80032b0089b88038080149f18e188808408335e10004908016080011b03e7e48006080388f000528800e68493400586e0a84038c1741ac001c163d94002c08001a5042b9c802e0807e41014ad880840800623006ea08054567828002c0800419033ce0802808002bd00a4d0802c080ac0900cbf8801e080218500e284800a0805f33011e38804e08002650cf33c80a428726c003006cd1c0016080605301ab38807208001b16ff27c803c0c7d7c007408003b3080049d0047e503ba08110c9000940804808002f500b9f080180813a8f0006808054814dd803ea080b98d00053c803609d5c800580ec11800a2483ad40044083c1c9000094803a0846ce50003488002080d4950062a4802e0201a800360829dd10003b4800c08087c50014f4801803abfc001a0817acd0004a080540801bbf059bd8800408007ed0f435080149dbfb8004610965c0012080f9110035e8804808002331c453880a8080018d027a388080,
  0x8003f101c2a880720800a3d80e68c817c081a4c100050c81c851d03c000a02e4b8003c08006d3017f10800e0838b430004fc8010080769f00489c805a080006108fd60805a93528c004a0951e802fe0800a6102d9e4800e0801a3f024c40807e4b79fc02b20802a5f0cfa608006144f4c005e08018ad003b5880120800a9f01cecc800614fce80036081b2a7000f248006093d6810000308048854760003008013af00d5008020038540005808038350014d0804208004453e661c800608008a513c680800e0802d3b001894803628ac3800a0080073700382880200369e8003c406f0003b40916d8018601979c000608001c9080035b007e81008a26a48400100805e5700960c802c080016f04003480460802e7f000768801221c99c00d46fa3f400102010b4000c02d5dc002a080175d000990809c080100300c97880180810e2b00031880300893259000078831408006fb039d60831c,
  0x8017cb01b98880a0080ed3700619882be0800bf507388482a803a28c04001a5944001208071d1000768806e05c8e400101c764c00240800f3100264c803608a6021000018800e08001eb2a1e7c800a5efc98001408001a50086f0801008014d5004ad08018080149900a1a080020800c61003a9c801e097de00012b0eabc0010156da4006e49d9c0001e0c6bfc002e794358001408004bd1b7000805411fa2800720dbdac006a01fe60003c6e5f08000e11a86c0012080295d00d68881fc080059500a650808c0ae861d000008820208061130002648398080da71006ebc813e097fb87000028807008001c1008748800c0801e2503dbf08006080079d005eec800c081143d00135c8060084d83100006c802408006230542c480140803275007874801e2465e0007c72bcb8000608018d712dee48030080107b00635480067daf90000e08155f5002e4c800c0832ae50005cc80fa,
  0x800469019f68803008002ab6a15f8806c9f3e7000860813af500076480a2080202d001640806cb874e8000c234370007c080fe630045a8803e43e11c002a080c6dd000e48806c02bb1000d6080152b0026948042080007f01c200800c0fbad800020346640112213b4000a205abf4008489c4cc00ba0800151017400805008028490e2820807e23126c035a081c6bb0003d080a208c95c006a08116b300025880544628700024749118002a3d392c00920e5870019c0ea498001e080056543c34481f8080453100d53c80080800e570089b4802806a32c00060887d5500006080020801c19003c64803659ed5000360803c430011848016080d01f001c98809e08e5fbd00001c805a8bf61800241d98a0009a779cf40006080293f01c4a08032162a7c0028179a9c00440667ac002e1d5428003c080006d07a0708014,
  0x8021dd044ad480222493f0000897882000100ba3c0002a08003a9be0a64800c0800af1002f04803e080025108003f500fea900a80800f47001fe880c60800371080041b00efed000a1eb2980048080010f0800191016039003206b2b400060800067049b6880b808c7c97000048806c080006108000c10b3a6100500800029076c0080160802c39000cfc876201e5100006080064d02ec44801e25d8080068058cd8001c08000e3080030501a041003e030904001008004e1cd377c801e0801b55000dc8817c0919d370000108060080006508e450803ab23224002608d0085000050802a08034010148948076080051b03e490801e080024b02ab34805c0800b5d0d0294803067ad2c00280800a210018248014036c2c001c1d3574000e08034af0302b0806c08003b90071488022082bc57000c5480a8c2c10c017c032a5c00846e8c4c025208000ad080051701d801019601f0440024080c6550057e4805402e71c002608027190109b88028,
  0x32954400021ad010024602f6e4004205aa400208084b5b7000030802a080052700b6948048051834004e0f4dd000260803335028f4c800a0b1f9000180a3c20004805fa9000500899f0000a0801d7100096c80420808f99000e88813e0800d0f119ba482187a8f4c02d0195b9c000608048f7041f00823a01b72400282b5624002a6fb868000c0817500012154d1c00300488dc004410617400962a8068004c233d000024138be800d4080f08f0001f080280816849000540808c0809631000508803c080116f1fa0508088080008308002ef03b8e100c2080615501240c8082080f1930012d8801a02faac000a03c150003836a76000b808013d90171f08078080188508e98083f80800d790e1c70801202442400462c45a0001a08083210059548268080222b00084c801a1b591800129e33a40228,
  0x801fa50229d8806c02cc9000220805a7f00d74c808003dc64002a4610f8005e080074b01194c807a0e3e18004eb7b2e4003c03d19c007801e644009608007f798d3388144090c07b00001084a4034d78005208013c3036ce4800c04008c002421c74400020883b6d000080801c080004908000970711d90050080f40900039880120809bc500106c8088080d20d0001d4802608043a50007d8804c0819169000330803608012b540362c800808b67370000148004a9472400a40801b4f00140c808e03c34800de152424005a080184d001b78819818000130e2d88817654ec5c0076081c39d000b7080de02b1dc00360805f99010c388050db9d58001608000c537c83c8020080a83700019c80305f92f4004e02b00001e0022e400162080a80b0003dc8124649224003267727000ee51db9c009e0800b9b003598805e05928c000809ef8c004c,
  0x8115d9002dec81480b4a14006680de70004e08077410032dc812c0adc64009602b890015208063c5000f4c804606ea6000780801bd103c930804a08fc7bb00002c800a6c3e58005c08008e1a75a50802408186d1000578800a04176c0020bb48340010081097f0016ec805c2c365c001c1761cc0020204d4c0012080a05b001b4081306691e0009213c6640262028128001a0aae0405aa0802c810039908014a28e4800e208005d5080e44800e088fd37000038800a0802197002e14803c05b6740044038d6400a803032c001e054f88002a093cc4f00001c802e0800c6d65c058802a09e8a4001424002c0016080430f04a25080b02d8dd0008e08008bd02259c80721a8ef00008080016108002ef020e0100304f4020001c080132705d588802a318e7c0012080637d008e50802a080052f004c2c80320804fdb007dc88048,
  0x8117ef00065480200675040078080071f03aa54800c08028bd000a848030080059300a4b4807e080e97b00026080280800337978d50800c05e8a800bc0800301014b00801808000fb08004eb01cd31001e0815e4700016480b2080001f0800059183991006e0e810c002a0801a111b34008094083aa8100025881f808b36ed00001880140800277066dc08024080083f0c5e1880be0808c27005a3c81220800c9d0140c8801608000d3084edc801a080067f00b48880c0080017502dd48807c0825859000060801e99d4ac000e66d858001608005ad004bb4808408037f301500c8014daf83c023806de0c011022f15c0240080289f000c8c828e080404502ba0080528fc574000e08030df07a9c08018080891b0017b0801c08006d903cbb8803001aad8001808057890016c880142d9ee0013c080f3d7005598801a0800dab00128c80120807ea70051d080100800edb3c243080c80802d43007ca081740801cf912ec3880049a30500036080019901095c82fc,
  0x80028d225f0080388cb3d000600800ab52b139080400802e1f09e6d0800e08038c500307c806008003df2850ec803408000b30628a4808408039fb00522c808c080e90f00475c80602e79a400060801093069ce08018095833b000010806608035ef03320c80c04480ac004603445803c6142e9c01aa038688002407adf00008080012506c560800c081a5930000c8806408001015e5600800202f974000c081f25f000134801e026a580090080f70900012880180831d1b000058806c1164800012085d8830000f4801e096c2000100800049135f00803208007eb0036948046080bc3b000150816e08006cd4b08ac811a0800ad900270084e008004ff308f40800808002bd0359f0800c0800b8d2ac038800c0801de10061008096080056531ef4481f0114f24003c080136d05f094802c153d9c004209e360001e080d40f0016fc801e36bd28001e10111c001608000c50468c080020801fe7000ac4801c,
  0xbdc4bc00065b0ba8002c690bc0003a195ccc000c3835d4004e080550d0004c8803c137be0004401b008007c080a6030003608014196708004e0aaa2c003a080006106c138836e0275b4043e73a5100018085e5ef0000e0807c08000e51847e880120800dd3003a5c800c07794c00060343e00018083aabf000270802008001cf080085d00a3f1002e080c9050039e480680806fa30046e4803a08009d90132f0804e08017f30ce0f4803e0825ca30009e8803a0800c770261248068080893900af3480040800a6300f804802c322a540078080616f002dc4804c04791c006808363f10001c4816e0f98600052080060d1e24548012083f2090000a8800606f6fc001829946c000e080187d0dfd008066094e7c013e16d588015a08483a700027c8452087f1f3000020817204a5bc0030022824004e081d80003019c320005008041590143808040,
  0x8000ad7fc5b4808a08001334aaa50801e08036ad052c5c8030647ae4002a080071f01e240805a08008510025ec802a8d7968002601b52c000a77cad800060967ec007209dedfb00001880d408009f70325c0803008006850b9ea080120b7a34008211a378003608003a90a2e3483620803fdd000a78808ad3e07c0060458b3c003a08006ad1b4bc084ee2e9c24003a080177b003bd0801405c108001c21291000120800277214284800208043cf0183f88046becddc000e0801b2502ec40801e34a414007c084ac4700023480b40801c4f05352c8018080f06b0017c480261474b8002208000e3080011b0ae1a500061304e800180802eb1018138800608002831b0bac801408002a5023d34808e0800d870af9688020080021d12a198818604b0c401f20b8af8004e03c58c00288ec1dc0066307d100012469344001208087c7001ae8803c0804c610075f08006,
  0x809d970008dc802008006490b9dd480ae43629800be057a740116080898100ee1082a0080167500a750856896dda0006617fb7400320805d1900433080520871ec0032059b4800100cf1380054247ce000383b5f70000610855c00060805aa90003e8800c080025102180080463c435c001e0800a67020538806e08e0f99000034801c080049365ebcc804401cd7400700800b1524930c803c04752c002c04b31c00580892e1f0001148024080163d0024e4803e03734803b4081de85000c7083306945d000f60820197000334802808010f100a17c80e40800b575175cc800c0816165000d5c803007ccd40032037b500034080015d01d538803002107800060800be90022148024386b5c002a1ed3200032080b01500016c80fc0867ef10000c48004022bfc001a080e84f001f588010b463d8003e8d96dc000602c4a0002e,
  0x801e95031b5082f80802dc707d28080f807edd0007008003ad080051100c7b1007a083eef700007c801e0804bf1000380808e02115c001a39d730002a0b7e14008e080099b02d6c0801a0800095080025904c0cd001c08442610000fc83680802a8300170c804608001df3ff6d8808a8c66340056682b68000a1c9194005404242c000608008ef1ba0b0800e05a4cc004c01caf400800800cc70679cc80300801565000f8c804e0800097080015d0f78410028054ff0005a270fcc017c0800347004f3c8006080023b48add88094081a3f3000210832608003fd01e8cc81360801f7b002778800e4f4744001e080598900bf80805208026690056dc82a20a208250000088016082261f0000b480b608009ad0fb6008010080023b0a2ea080481fa6d0005008000b5016fd08036080c3c70084f48082064bc0003c08493af00004880300801e3d016fc88026080753b00611c801608006df401f7080500a452b700001080120800c070078dc801c,
  0xd76a400780802b33011774807008325c900005480ce0b8d60006a08000c12af1a480600805411001dc480189fdf2c002408000890a3ee4803c30000035c1bc480020caa68001201b6ac004e451df80232091065f00003c81ec0801ba70500ac801a0800a630d1ba8807e081dc5f00007c8046080bc5d0043e080e617a76c0010797ebc001409365c001207a49800360807b190020ec800608080f5000fb084960800e27001aac803e621e18002201bad40086c94d7800060803b450010ac802e0801b6508d990801823aae0000c7030c800680803acd0012c8804008021e901eb88807e5848ec00440803b03001abc803008021a100ed1c801eadd6080066256064005a0804b0b0269c880340800281069570802403ee68013403c880013005ade0000c0801183006078803608074a7000fe4809c08362f5000054805479829400b414e04400f2,
  0x9aa98001e08004ff030a04802208000539d639880f029788800921955e40166133f98002a08023f3003ec48012131c70001208004cfd037ac8026d33000011a0809b9300062c8244038f0400540a38be900000c80140f14cc0058082bd5d00017480240800223080052701896d00660800e57002a30802c6b4988008808019c700f348806e1e6d24000408004a30071f480440865ec7000044806a088dc6d000048813a0874cb700009480b402f6bc0154173eec000c0801433050d548158080214f00091c8004080e257001fd480420805ffb000f3080067446fc00620441a0000c048d4800460801597000f6c80920800acf014578804008006fb0bfd48803c05ee600018080020b1d7ed0832c0800101080059f02e6a9006c0821a8d000340802a028ba40142082475d0003a881c2b8f5fc0120082a7fd0000b48014082e0010000648012100f4800240338900018355ee0002a,
  0x800e4b00115880200bfe480070080164500298880a8080590300d57880da11b96c01b60808dad00146881321cc594007c08002bd01fb9c800217522800780805e13000fc8808212a4940018081e7eb0007d48006ac7808000e0801d2301e704800a080b32d001e48804e62f754003e08054e902395082520800de70579c480721159e803d0202398003c08394e700009080060803ae50261b480140802065000fec80100800dbd0040ec800e08008ddd6df00800a5fa48c0078080138709a404810a31445800640fdf2000cc08c496300004880081000053249da8800c080107b590da080240802f7d0273f8802810bbe8004808ba5f5000018801208019a901908c808c46616c00900e1b3c019804f474009408111eb004b3c80bc08008590132ec8066069140001603a38c00ec08018d1004514800421551400660802d9d0057d88030080808d0049f8827e084113500006480ea,
  0x2b57d400f819891c0076028530003609c4bc00121ffe00004808095890012908020080006713ced080cc0800f530ff058802e08240400f6080010d01e4b0815802ae60044812633000144029c8001c080078b0312f080a40b9048002e33fd440056080120d006aa080220803445031c748018629844004e2f73300026080403f00443c80d8083ddc500034c801e0a22967000008800a08001c117615480b408097eb00b79c8044a2af3c004e01d858000c11d0e000b411ccc801b00a8db13000008801c0893b510000608002080013900de5c8006080002b19e0b0c0167ac9640012080023b425400802a15240c004e378930002a8cc3f400aa080021d00ec78802a08201a10012ec8132080a3090014f080480801d530010a0836408000670800107132979003604f1f4001209782b300001880120808b0d000294801201b18000420803e770063fc8042,
  0x800a13b6a76c80fac8f4c0007a150f7c00820801d3901fc9880c20800c2f012e5481a20800b9966bd00801401c948001e0800fef00589c805a080254b001d98801c09baf0003209f31c00280800551024b94817a9a975803a80800a9700a9f880360427a4002c0803775002d2c80120800f4d2de4708084080556300e3988006080787900275c80100255b40038181744003a20c20800740810ed90002b0802408000df0800281013ee900cc080060d0437f0801008008cb0096f0802a0c56dc00e40aa3ac0008080061f03b9b4808e080028d4edd88807a5438740024080af09000b3c80f44660d402420800133980c6082d028d0c0028c08046d500049880480fc40800080804dcf00a778803408005ad05a3608006080434f00477c803008004cf01824c806e6513880018080026b6d3e38800c2b28f00018bddfa0000a080157f02d45c80ba0804c8d005f8880da080022316d3cc80dc,
  0x1eaa0005208011470811bc800619c11000240804ee9000828806c080397d0042f0803c020c28001e0872fa3000024801a0800edb004a0881300800d79017d48802018a4a80270aa7488000408000fb080018d171361002a0800dc70038948074081962d001b1c801602254801be08005770b689c806472006c0036081dd770001c880380802ccf01235880be2f1f3c03a8080986f00ce4c801e0b5110000e12007400961a3a980004080548f000900803e6dc064005808014e716d34c80029ac7b000240800233919df880280205f800a408001010169108090b54cf00018065920010602c16c0140805c840130080653f017b1480020720b000fc282b78003008116fb0020f8805e0800ffb028df4807e7efea0001e082313d0000b4801208118a30006c080500806c7d000e20804878311000340806f4d001308801483488000828008440164,
  0x80051132fec8803601ef6c0020083962b00014c80288e44e4001209dcc800484c39f8005a0be7c4031408021dd0015bc81ba080044917ffb8801408006fb01687080460ac806900000c8072080079f007fe0812841255002f40800427039f0880cc081a6ff0007708018080ec69000d6080161638fc00180800d4f0040a4803643e52800020800ad9075bfc807008006110254dc803e0605a80024080228505b310805208005270716f48024195054000c08007e1008994801e0801c3d00bc708012096b6310000248020080107900143c800446317c004208021c109204080260801f490049048106080016101f6f8800c080159701d25080420a0ecc005a93778801b809e43c300000882e608009350186b4806844155c005e0801433011cd082a204fa84002e842250001a081990300065c8024119e640064209d240002080b6870007888094080151f002940802c08012970132f88024,
  0x730c8011601aa5c03400803dcf007cec800c08005bf16275c802005cf84001c94ca040008080422300094c8004084ce6d000354801e08000a3080010f02092900920d8c5c003a081753d001650801e08095f9002c048054085308f0002c480dad08338003a0802897000bac8038088564006408238fd00078c801a0804603002c388030c318f800ae6c0c5c00c0084b9cb000044802208001853eb2a8806e2a94cc036c01a14c03880822d8d00080480d806b064008a08016e513a910800c085f06f0000a880600807ef100133880d208052c9004614803c08088cf00cabc808a08747950000a880200800745044f48804e0f581c00220800c61007a888080c0e6a800181298d80010717ac8001e6bfbd40078080d03300189c8044080027764555c800c0a175c0022080062f006f78804415f5000006025b8c002e03e988004eacec6c001a080179b08c2b88028,
  0x8134350003188024080004f08ff7080b473e3a8005a08044bf00f294801404165400900f4724005e08021f101cd1080020802b9900cb5c80760800053080050b0593a10032a577b40010080dc0d0029ac8074080303b0006f48034081394f001e848048086b6c900018c80087d7584003a1b4ab800620c5804004027f5ac018c080373f0256448222ab9798002408000fb016ad081bc7c61e800b40801f0d055ef0840e08006cd01aed48014080582d0022f480123c5c0800541b48a000120800827006adc802a08208210002d8803a16b84c0002088a5c300013080280247e0006e068ecc0006080fd6d0024b8802808006550e89688030a6c758002c080060737ecd0801203244c002a24bd8800420f4a3c0024b31bbc000608007b5003b6081a208002abada5c4813a6802d800fc1efb300178080013901a400800ccfa4580062080076d0056a48136,
  0x801ee30044e880120803d97005bd4800e082fb0d00015880e8465c78008c08008e900e800800609572c00220805623030090802c08257d5000458802a5fc68400226aa1c00026080955d008bac801c08022ed018eac8090080083f0139bc8006081cbdf0000f080080800b1500f700805e08332210006e4801208000d305dde0800c02a2e80008080157d0018388004080010d080064d012c91001a74156c01980800cf11832e4831610ff2001460f0dcc005e0818a2b0017b8803c082d34100036080060198e4001a051c2000640b2bd800780800b2300d458802c31ca3000e203b5ec00aa0ba15800ac080010701e2a08012339dd4007a0ae80710000088034080094d733c2080420801a1109a7f48048079974009c08559eb00006c8002080b7050005f0805a0800335006c34805440cebc00ae084a38d000058869a082819900011480020801b650e4520800c2b2dd800120829dcd0004c480d6,
  0x80283d02e73c818408003711ac10c80981d75fc00122dd2b000760808fad00a17c802a0814699002730808c33acb800120803f4104fc54804015645c004208002ef01347080120aadb5500000c800c080060d00f744804808080f50019a4832010710402760bcc080178080c18d002ec8800e594254002a071198002808a36750000488024062160005a9f89040012080649f000e58801408005030054a08006080fb7d0002cc80461b3798001a047aa40034b79d5c00020800abd002338800408029830137a080383cc110004008002e70127b08038080044f159ec081629c7d24043e073900004e0fb92c000a083ef4100015080d808012d10026a08018080014b10d310800c08010f10133c8801a0819bad001054805a0800c8300fcd0801808000f10277c0804c0800d873397f8808a08062fb004194801a08023d50ec020806a080010d0c6a5c803c0ee674002c20d3ec024a,
  0x11f268007a08020b90021148012219d30022e4a9d04001e023578000a0800061080059303fcb50032080064d0076c081ce70d0a401860624c8001c2374e0004e08009a91166ac802a08000890dad90803c8b9188002a08005db0908f480447e2bc400820800925232a58808c08059e900028080520883c3f0000fc80980804159007d9c80b4299a94000a08c97000242f7d080002080621d001ad4808a080a70006408006f70057a88018092bc8005608000b30800139014add014ec26bb0009e0c3fb9b000004806a080014b018a80802408b42870000188036044d6c003c025fec002a080010f011d00803609d34400380800841030cdc80460800f670e48b8806808000b30af3d8809c08016eb00163083f402fb0801ec0c18f0002c07b0b800420800a21a8341c801812f784001003c114000e58d6c8004808007790068d880fc08000b394e200802a,
  0x9c2d21000018801e3fe55c0038149bb400660e6170001004197000060999b4001e080001111f658803c08027c109c6908018080281b01848080600384c0002408006fd007b4880180802eb7021fa8801a09615400c655ab28015a357234027e08040b10158a88222084e93b0000748006033e6800c447130000120dac7c00420801fff001218800808006c504bb08803405b1a000380d09300064723be800720800641003fcc80260800af10169a881b63cf6a40082080017b1469288032047b94002808017b300a71c806208010af146bf0809a32565c003c1d511c00200811d3b0017cc809acef0d001e008000f105247080ec08015290056a8801c08002d7049da080e40800265a9aad8801208055f3004a1c82ae0aac93d0000088024032ff0001e080327501043c8004080f409005004803808040eb005f3c80dc0811d0d00198c808a61b6f00054,
  0x80413b0071d080a2080077901011c801e08009a904f830803008006410d51508056086bdbb00019c80d207da800274080094d00b268802a0801ba700144c80080800ab5274eec8082bdf450000c080017b10a268801e21dd9400440813b790000c4802e08079ab000ee880140800f670de130803c0815a5b000ff8802e1993ec0036080055101b1b0802c08030590018c880a20b830c00fa0800083151e0080f60801bd107317c80488b5e1c008c42325c003002303c00cc5ac48401c0081fbaf000204814a06bca001409acba00024056bb8000603dea400460800065026d0080ba080bde30006cc80b40800665894e64805015ef1400220800305017640802c08008f95ba7f8821c0807f6d00c25080ae083d08500004c80a004ccbc00c802f2940012080075768cc208028080130704cd1080260804c79020d2c8138081a64d0002e480a2080863f001c3081960b526c01227537a0004c,
  0x811e9300042080200800d8103b920800a0822e400120808d0b000cd8803c1950900036286c74005a08002cf234ff0802008024cd000a1081ae0fff9c013a0807e43004f408568080001d080082108b891007a08017ff0d426c8006023050001c080002908006fb07240900380d44080072695024005e01f368000c198e700024026ef8004e25be4c002a08020b9054b28805a0553d4000e27f068000405700000420801537258aa48054b4f204004a04d2c0001c08008c300511880020ee4cc0024c2d6a4002a0801dc50dbda8803c080114500c17081680801b4105ef6080be162aec003c22f86c0062082d0bf00014880ca44118c00d40a6e04010208010913e2448826a06c13400ba08016c30305e0804638f9ac007208184f30001b0800e7c636c00e24aceb0005408016930040f880660aba83900000c80240800557014c1c8012,
  0x40d6a4003ac722400198069c3001b043a61000120804ded0005dc80440846ecd00041c800639d0e8004e8da5ac00dc44f5740134084b84032e0800a8b00daa0817608028bb002a748036040e280042228a540016083ba6d00034880d408180130001f0801014ac90000eaf7f14002408d4ba900005c80103d826400060800067b9190080080520f0005e377a54001e0805cbd00dc08801e1800017bcfd0c80260b9230001c1592b800380274b80042130984010808002ab7dba84846603496801ee08005cb47934480063c1b8000340803d2100f82880260802cb3001aa4805a080127902348880640800833002fd0817008278270001f080c01a21b000340800e5d05fec8800c0800e7d44f910800e080159b005bc4800455056c000208025930c47c88040b37378002c09516db000010804e082a45d000ba480343a7b140006,
  0x3d6e3400e808a817f00005480420800c310c0198805c0224b0015003221006960555d40040082b12f000114800c08011391468ec802a1379580008080aa5d000de88004280000394f9c08006029d9c007808046450184d4802a064fb00020a720f000a60807fc9000f3c80f20fa9000012080011938692c80941058dc002a04cc20004808027c5004c50801a0832f1b000184802a05caf8001e2513a400840799f4003a0800097404430800e08ca37500001c801c09d3bc0002080c491002848802e087371b00012c83b408023a7002b7480180800115035bd4852a08013ff031fd0805e0c62ac000608006a37ff39880240805395000d20803605c3ac009e0801e2b000b788024456b5000906c8930000c2f4f58002804c21800420800d0102e55480080826aa300016c800408059bd0020f480320cd4a80024030b2000520803215004ac480a4,
  0x1795a4001a080d29d0001188108080020911c18886220a74840072080155f0afb00800e7017a40034080187d05667c80ba08005296d50d8803c08fbb0000e0800dbd1e58dc80220805e13001bf0803c068a78000c08000c722182080620b03cc002e0806caf0010808030547560005008019b501a480804e4d7de4005a99f6b00066076d6c001205924000220645e400740800fd100139c813e080098971db788004418d70001e08079f3008c94800c08009f70036fc80aaa36b68007c080007f0c1ef080720dc7c404bc04818c003208001917ce790803c10a168001e2105e40058099040300000c806608000710bfa0080422eb60c001463257c00460800b518e6bd88008082ba830000688006080541900034c809c0800133164cfc804608000290d9a58801e029f7c007a0800b2d03b0a8801619bb04000603a98000aa080687101228c8048,
  0xb7d520011e2c51dc055401cbbc01e40801e4900957c80420801d6902fcd080120b637c00421dbf08002408005511842c08030080051515a920802610a644001c069e04001803e2a4004808173170002f4804402c21c003a01b1200084138888002012d8b800062fb73c004e0800fe9001cd0803c080a24d000268807207fa14003c57526c003007d654006608030550165b0800c0814b4b0001888102109bac00465183e8001408087c70012e0810e0800dd57225dc82e60802429051bb8836609b64c0018080020b567b9480480936fc006608007370425a0808ab6c93400ae2ecef00056027de4002a2d3130004808000d33269608018080152b0ee2d0800a0f0954006e7be900001644ed64000c04551c005008a3fc10000ac80d20800a97002d8880120800d3d006b6c805a0815ad5000e60809a,
  0x8006c52c5f20810a080bc8f000304800408019c7000c84802010bddc00523e44e000b00800ffd002f0080840800511084b48801c0daf400002c3b5f40004041094009216e4f0002a080286701073c813608000fb08001cd02583100aa0b3d8c008a7145080004087ac4d00006080ba08297400960802309138e4080fc09ec8804a64260c4007e08005570af180802475e37800180801a93008b48802401ebc000460801d53015ad48012080038f7321b080a20808491001b9c816408017a5089ef4816c08259c900009c80181621bc000e08008dd005da0805a0ab53c003c080a58b00037c801e0801e2f1423588064080028100c8d08038489740000c070648001c0823939000210802c0800301058948801e080028d00914c8010080122b08357480d847358c00541b933c003c08008cb02172c803608026830315008098036070000608004b18d1684800c089335b00001c8066,
  0x5c7b1c00a20c4bd8002608000bf037084801c046c4400020806b57000b30806c08003cb5cda7880280800445004e4880140800c610e5e20803a192324003808e201900004480b2080060d2196a880120804c6700f3fc801208017d508f0d08096315e4c004a3ca81000e408013490df9a880280b4d98004e08002e702115c805a080059f081dc880720804253003e04802a080110501bf908018372f000024678768029a0800f1755ac1c80860801b590030b880d61f022403c0096f1e900000c801418784400f00800a3d007994800c0804561004cf4801e0800b1515653080040800e595239c88026bc4d0c008208006d9002628800208069c500fd1c80060802a1d0109788034080063d01cc20801a08000d308002ef06e91500360801a2103c580800a080220300114c8008080246700a244801608021dd07cef080b6094b47700001c80e2080169703930080b60800dab018b2483fa08009a3185e2080bc680ea800480801181068588801c,
  0x80035500fd68802651b0d4001201de48000aa48134008a08036bb07d1c0803c0800191014e98801ebf45ac007e08002ef1621b0812803494003d8080009517941083e40800833003908801e21a5d4002a08009a307c048803a082ad570000b48012075ea00006178bcc00067d89f8000e3ea34c0010af54740030c8e02c005608001f708002e3007c41000a0801609008bd480120800d13003a688042232554003c080098501d4e4802a084e7e5000348800208010e701a86c80280800239512b2c80300803199004d94803c805b24001808005fb0049bc8008299c24008e0340500038048440006606d3cc0016080052f0980b880e408006f7012780802a0800ac1041f4c803808003013d73a480ca280000386be4881d4080079f0eda808116032da400fc027d1c00186f5b24001c1bbacc004e0800a990261d883ec08005bf002d80816278ded40040,
  0x80030101b3c4806a219c00009008001152ddda0801e0a74d7500000c80aa0800e35003f50802408021fb0042388064027b40001e0800ceb00759c806e0801da703b7c8800605c99c00b201df5803bc6ddcc00028081bcef00063080247c0338004408019ab03332080c495d70800480fe26800121c8984001e081f37b000198800c08001a3080052701d5b100fe08fccc001c36fd5c002a03be380018123168000e2eb95c004616f6b0001e2617d4001a08000c50293c080ae2e5ae4000608000a7b085b880289afe1800060805fcf0067bc80a808007b500531c801e080501b0008d0802608b02400363a029800220801aad0a7e8c80ce080012500d4d8833008002830249c880dc04344000181e16500026bfed3c002e141648002a0800e17004ca480da654860001e082825b0000ac800c080003d080061709b26d006c5275b4002e,
  0xb713400161cdc1000300ad910008a080013309df4480080302cc001e08002ef06d4b080460802501003d5c806625c2180216080016f05763c81b2080032918cde88162082a5f90001848030082f29d000064800a080518f00c7b0800c3be48800740801a510199f0807e03ac4c0018117b74001608000d3030a9880aa09c96400e4080094f9d250c80f00800f470017e480be028e00000c08003d7026d188050082bb2b000118801c082e4cb000150800c059088000c2d8be00026a6511c041e02491800ea15021c001a080a729003ef082ee080cee7000d6c801c080048b01a01c8030034bfc003e080246b01b6a080ac01c42800060800bcb006cfc802a08005ad027c48806e048a0c002408168d90006d4802e080009708003fb03ddb9001e08170410010ec800ed08dd000e2080399b0306fc805a08007d3004c388068b951c800b8080064106e95880e60a3a14003c,
  0x803b9f001ccc803c0800e8f02bcfc8022277530006001fd70006808043a50090a080040466c8000618b454000608001d3019380803672aa940002080095f76edf0801c0800d21034c08808417ecb0034267901400f6067f2000eaa27af403c01cf80c00327a6be800648abb20001a1bc9d4005261eaf8001255f17c001206dd40003c080001f0ac3988038043fd800180ae91b1000008803c0857b8f000070804208041f30040ac80300800eb91245d4806602608000120199540024d392a4009cc86f1404980e6bcc0046208aa0003c0805b1f0006188020080050b00987880520800b893fd5b480080bd0a2d0000048024080002b08000970852bd002e0800281b1e85080080800089634600805208006a30029dc80260a381000300451f0002201eccc001a0800185009cb8801802289801de0d04c401b8,
  0x806b9500023880461e03cc00427da10800440801ead15f890800608042cb0008cc81ea080008b080010d073e31003208099af001c2480400925e8100002480380801f0d0e860482f205b75801c80806cf500358880ea08032c9005844805608001250299988106bf34fc002c0f0f94005a25727000280807cdb0027c080cc0800e170012788048cca7b80002080e22b00034c803c053924003408000f101fa1c806208043e1018d7081ec03048800361031d4000403ae54000808038dd06c73c800a01c200002a3edd2c002a080026900f648808c0805ed9002d40816e75178c059408027ef0032848004080132706ea24802a080425b0202e0801e264cfc006e0806e75001ee880580802dc502dc4880ec065ec000480800821094250800a080179515ba6c8018080016749a4248006080009508d720801434e298007605cfdc0056745de0001008043c702e68080200abdc0002a,
  0x31f60004920800089026f5c8084130e2c005a0800cbb0072e0803408000d3d1c3b8803c0800869050f4080180a4fd0007a080144d0019dc802808032cf00189c801256a16800242714a0005a2ca5dc007e080101f00de3080080800dc70027a0807c09af855000018804208005d50646148036080184301f0f88056428c0c0028086e57f000024801808017d50feafc80ce0873b00010024b10008ab4d1dc001e0820ab5000d80801e080044f92247c8044081591100312480541b4fb4021a0827c8300012084ca1cff4c02e0080010d080018500e7e5000e08003f10242b0807009321000780801e49030660803e746794001c084678700003c8026100001f9aa6e08036427414001e0800c110be3d8802808002a5008e68800c08015110194d0801a047464000408001a300f3248006036b280020a4ee280006087b655000194808e080ba070001e0800e030464006c0810337005bc48042,
  0x5649c4003c72c4640022048fd80092080015d00c83c8030069c64004608000890294a8808408052c7008bb0801840da6000080928fa1000010802e81d50c02f42966dc000808077810063d485ac08d113d00001c801265a70000101a3ca000242068f80018095a48002008001515f084880480b182950000088094040290001e0800b8d01638c800808001a526911c802e5a334800120833ffb00039c802a0800011309690801808002a501f32080140800905419e288054080f931002810804ea6cc64005a0800edb00cd00804e637934001808002cf055954801204a650001e08095170078648070049adc004408007c30129bc8066080074b15046080b205948400b60800f4702bc3080f008152ef0001f080e4080f13d006338808e047d3c0008080bacb00797c803a025c680014080130d00b420802808005db0f02108054072bb800248cd7200110,
  0x254ac00366354600036080159b05547c800c048474001e08022e5004e60804a9e1fdc03180899a401621603a8001c2b4d6000e424d128006ed41a0c01f8080094911701c801c0808687000774804209ae90000c08002e708003550053e9000e08018df00697c801209052810000388034034c5000300801565000db080240801e4d00aae8800e0fa2040148080011b0dc974801e180000533a80080a40810f37001228810c0838ed5000420801e08005c9005a24802a08003a956c4f08008a174000030082a41f0000a0803609a0e4000a0800d6905016080249e9aa8005008002a101560881e40809343000210831202b32c015208455d500018880d80801183020678816c08007b500b0a080140800eb90027688078080175d003698800a0800c5b01ac64803c0825f330005ac803e2ec70000220800c61007e24800808002690be454804e08003b3006310805808014e301836080240197b8001a,
  0x822a6b000240801802f970003e02a4ac001e08032f3059c48812c2714800010080189b0db060810803fc9002e408016250b387880a808082c70019188046080005307464c803208411df0001788010140f880032087df1100001c80421aaec00054080038b01a4f8806a0806ccb0025ec803008b7f5b00009c808008024410c7cf480b409c62650000148090080019907c45481f8143014001008013eb00665480245cced4006608011ab006468801e09b004004e080026501a5e081ac0801ba717b95880e2028074005013bcf400420d066000162299ec000803f32c00b2ce0d0000b00fd8a0001c6b2c9800da06da2401c208000f10ab4f080de3feac4017a080ac4f000280805a096eb93000014800a080246b003e58803e08877070000bc800c7ee4a4004c59c8ec00186c3fb400060800fe9097950805408000f10a4dd881081141c80006,
  0x4627c005e0804fa5038dc0803c08003fb045168803010ff680002137cec005808bd46900003c800c372384001e0801b910121e080062775840048080035b09f204806e6d733800180a1f6a90000088046082166b0000cc806808004ff01595c8108080085d90f9c48046080141b003b4080240801acf00ae4880c233a64c010e08003c738e59881020807bc700ca94801e0800a6300359880300802b6f0006f880340808819002fd080aa367aa4001c0801433001c4480682d46ac005806f41402c608e8dbd000028823ac3bbe40034080035f7f1244808a080130d021048802a189f9c0048a3e894002c083e5ff0001ac800a04e76800200801eef082e38801c66840000c0310380000e081fe49000fa4800a4e28b000120733bc00560800923024580802e08001b10f500482ba080020b0fbed08016080074f003414806208043370022c0801003942000c0080013d08001a50c4fe10030,
  0x8029650014b8801a23e3f4009c08001c908003b9020aa50064080949f0094ec810808001e705a39c812808040a3008b34800608010f101ac488004080610f000570813408045bb007e088016080021d299c34817c07b784011e0803071058db8809608003cb0043448026080580d0002b0801e0819bdd001744801e095db801f601ec6c001e08004a30647d0800e0801afb133c6480040800d1f001bcc800610d580000605330400200812fe5000164808a0821d9700032081de080013301670483ce0800e7d010a3880062e3d5c004208008e902f3f880642df450006808004a93c5ae0802a0984315000014805a0803cd10050c88048183b680030750aa800341592400030080071313182080da4b0ecc00840802beb000f8c803001b664003408003010084e4804808a67ff000024801eb81df00006084063100006c803e080269b0074688016cdf0a4010208010af070698804a172c3406cc0800d030053cc8018,
  0x800599007214800c0911d5d000014803a08004cf00424880682050b8001c02f1c000304ed92000200d2aa0003c0800449003e08800a084de9d00003c803208362750005f0800a03dc5c007821cb04004466cf2c002208010911705e08024287fb8000c32208000140aed58005e080c22100447c815e0808c810027e080facb36c400ae0c1530043e0800c41004b9c802603429800e408000b31450008058080038b02529080fc01cea8011a019bfc00aa1c3c300010414e10000608075a100027c8056080356f02d7588048049418003c0803c43000430806008002870407f0800608009fd122174801ea087480022807f0c001808000c1090c3c816408040df00506c802a1adda801846cda7000b0080018d06e0b080060800e1d002a448118081196f00218480480374dc020605eee800189d3b88001008027c104b7088048,
  0x4c9c20000808356b9000070801e1fb80c04a80566dc004218eac000540815c1f001848800e080015d236ecc80601ec40c005a08003a10619d8808a0802a1300084480f01c3eec000a08000df08001bb02610101100809af700e66080a00801c3d000f60800e080838f00037c80660801025005938801c080001308001a314d181003c080397d0018a8806e0800ed5357dc480480800ce3001fcc805e1e1020000e02c0fc000a08031990056d0801408019b10066b8802a087b5400ee02d0d800180262f8001e1178dc00084236140012084ac3f0000388042080032b0f12f4801e080059f0054e880f008090fd00018880e2080b867002094801208008e1033b10805a085f33b000174803e080004912c5008112080113902f1cc855e187f20000e0804a4103acf4800608026f500d568802a088278700006480163e9a4802f00801a210010a8809c080132d02a26080120824acf0003c4803608051170012d080420d679c003c,
  0x250ed0005a080032908278c80ae0800515402c8080d0080011b05cb20853406562802400800d693c2da881b0080035b96aa28800208020ed013c3c801608006fb0067f880140e2640004e082ad8b0000bc800c0800509008c848040080edf5000624801a08018b9018a4880180296d800480674a8001c080013d0239a080189c2cd0002405a5e800681292a80006080422f000394803c0e584c00220389d000120800aa900fce4801e0801d7d00087080e002ca500072bd146c0150080051b0a0e6484b41043040098080245f00940c814a0800599012200811a091be0100001c803062a05c0004086034f000114801e0805df1001f98801203bff4005c0800c2f0210c48064029eec004e09e83800200201b8001c0800be10054308024020358002a030d2c000201ffd000f615bdc4001009d0a4012801cb4c012408000c702d90c8066,
  0x8009f7002e008022089e74000c03141c0008025eac0082098d30008a08000e308000e901287d007208075fb000dc8800643220400200745dc001c0eda4400da04fea00048100065b035a70805a403abc00be0802ce3000960800e092474002e08087850008e880120803d330546e4803c080831b00531c80246981fc001208007271c9f20803263c5e40016080058f16c53080687b224000a003b28003f808002e3020a7084740a9e633000008806c18e470002e0805e31001d1c800203ee90000a0800f0b008b74801e081039f0014a0802a08b2c4900009c811408002f90943ec80380802e7f00703c80281df60400120800347004440804808024f5000b108012039e34001a10cb68002a08011e71f327c802808ffd4900003c802c14b03400100800101079e3c80540bc4b400380928c40040ad50bc000e0801fbb004868800423b8000038,
  0x1fa58000e081242d0002cc802411465c003607e698000c4886c0003c0808f4b000268805808084e3000318803e3599ec002e0800ad937104080729569640026080872b000610802e08301fd000774806e080072709e248802208241570009b4803808003c700a10c800a0902d37000030807e08002dd0149ac80b408011a7007284802c03b02c000c104e4c00d2080d44b004fd8806628d05401d401fe140016af4058006e0800dc701a58484860814a97001130801e08002bd0800565008945003a08003fb068ee0807e0ed2f400ce0800b990030e88040080023300706880ba0803ebf000d5c801208000ef0669f0802a0800529005064800e0804d8101cc40800408008bf06fb28803202648c011808034af02d15c80d8367fec000608008f912982880021d7304001208000b5013c40800a0805d050003fc803201aab800181143c800ba74db8c00a208003ad3b5fa08480080049d0342a08270,
  0x8328550000cc80080f238c00ae080a37b000568800a0800fd303b73c8080038e94000a08032f300117080022dbe04007233b518001808008156f2f6880520800fef02bdc4807e0800ec3194cb8803c415140007210572c007403802c018008073210160cc82f80390cc01bc1ad6e402220800529302808807402bde0002a0d759c000c080280d02507c8060080006b15bfe480940809f950046bc807e036bd00036051f9c0018080032b05a75c800608001a300a308808c08013070016f0801808099470002e0802e08024f70f7e6c80500b4784001e080005908006fd04c119005e08001eb00824480aa0801f4b002ed88088062ad800922af434004c195ec4002c0730fc001008003d75a8c64800c0800d136320c48032588de8001c2a9360007a0800ceb4e7ea480f004e44c000a08093550001f885c4053a30010eb816640002c69cb00094,
  0x3b54402d812218c00064f308800823eb34400140e2774000a23ac78001e083610700039c8020080124701e884802a024d58006c080008908000a335f1b1002808000ef080010d28b721003297a20c03f60a5e3001d489c618001c080010106f810801e08007c90026348018c5a96c0042c48d8000204c79c00078080346d048dd08082080006d02ef14805a080007f041448800c08777970001808042153b6400800238c4020e027c60003208003a9007c54806a063a3800360993ced00000c8006b97210000c08000c102572880060b076c000e032630000a080dff30014f48062019a78005e9cac2c00322060c8015a584814005408002230f8d9c81d0080157f05d254811e03c540029cd7865800122b98dc003c0805a0102c54c80faa32bb801204ace68016a38c6ec003408000b308000d302427d003c,
  0x50cf5806ec09fc81100001080066789bc000c05251c0036080011b046a808022080013908001cf01bd75000c0801d390357b4802c36715c00220800611003348802a0800f250faa64800e08000d30296c8801004b438002c080064199d7e0806a0803749005e7480a4080549d004994801c0807e9d00ed248062080015b321a188052080116f016cbc80140800e3500e58480102f211c006e08007e1004fc080886eab7000121e75cc003c2544e4007a222f2001965395bc019a0802acd00c940818a0801b23007974807e0800c11007170800e0802363001cf4805e44b06800b665d77c003a080fe27001848802c08003c72c156084080802ea5076e1080600801d9901b8508004082b35d0001f880960c32640006080121f024db080020c382c000a081c91f0013088060050d1800380812143000718818ac296f4000e0813b89001d18801c0804d0f00276080540801c2700757880ba0843ed90000b48018,
  0x802e010019b4801267ca380022097343100000c808047e924001608105a1004698814c080b0bf002f6080401376a00032087f7c00189b11c4005208003d101ba3880240299a0006206bca4000408b5cc002a051f00004a01bf74007c0800827062f64801e0801efd0661688050024a2801060befbc04c23dde0800441d3f8000c60ef354001608015c512e148803c535c50001e080017f098cc480a2bd2370009608010850a1ae480300800607900024809809451b900001c801c0800089080010f08f0ad0026080020905153080540803ee70072b8803c080240b03265080a8080599f0015e0808209173d300003c807808000d301217480320834ce10000c8800c03a1f0000c08032f9001e988004081acfb000270801a080c509000854803a020298005a812e740002082b4ab000070804c08000496f4fc8800809a73800340800043080015d6bb021002008000d3080010d1ca72101fc,
  0x27ede800042e9770006608000c5080019105d1750012080064702a7e0804a081d417000094800c0819b7300061480180801ecb000fac800c0800bcb0018ec804608002e3006ae080a408008bf0cb39882ec181a400030080010f00ee20803208043e1000424803c09b3407000014804e080042d004b388082080001f08002c50a863d000c19772400300817ad30028bc80021a34980052081b74b00057c802406d19400682e8214009604a980004608018070b23bc800c65c1540120a8671400b6d768d0009408003fd026448806ec5fc3c0048120a94001e75fe200028080588d00237080bc0804a0f0217d8802e3171cc007e08002bd32c64080d8080b0ed000e1080905c41b004be082ff9500004c800c1cb9d4000c0803c53009cdc806a04ef9000321d459c00540804c0f00369481560593380090d154d8001008256b70009488014080183b00469080100800151226b908032,
  0x8209c30000a88026083a7170000bc800a0800bfb0186a8800808123410039f88018080007108000bf02e0d900300841531000058801603e6c4004a0bcfc8002a2f93740082086968f0000f080a405bb98009a0803ff101341c8072030030001a4b272c002e080010700f480804e04a7e403800c6c8f1000004818a086075100015080aa08004074043b480580850f53000294831a0ac00b70000088018081efcb00008880228e7e8c00320800eed0199c0803a080cf7900189c802608001bb0c68008010080e0f30001208006a27fec006c47d474002a08003f53596e880a408007f7006ee080be085806700009c80260260c8000608007d308b0ac800c08026f50016e480cc046c04001e5a90e0001201aeac007608011e7001950821c08000615739d88030081268f0031f8809208000c5080015d17828d000a0828c6f0009c0826027aa0001f60800bcf322adc8078171f84004e57f1c8000805ade80090,
  0x802f4b004888808a0800abd002aac81e6958df800160c1584000e080102b04334080880da250008a080019900c144801e080384100c3608020080012508002b3075761007001a640003c050da800d212426c00c8080006547284c802a0805d05006740801052ab200066080033536c87c806208712a3000050800a0800da304932c802008033a100d78480dc07af4c007e080028d469788802a0800e8f43056c803608046f90008888038080ff85000c088004080028700cf90805a7d66dc00180ba8dc002a080e7df0026e880620fd1bc000408005ad6822cc80065ce740000c5873e800a80821c530000a8800c08003fd3a05c080483a0ad0016e0800071609e7c814c0801115008764809a0ae198004408000350e8600801c080020b03d4288066080010d21b55c828a37efe8021408001b792fdc080ba080787900201c8026086120500020080220815f2300216c80620827b3f000668800c0801835000fe080ac,
  0x801e2b0052a880303acad8002ea0b36c00620800bf50532b882a4080002908000b31d0e81026408018c100b838804e0800827289e9c80140800133018634805a0304c000160b0c34006807589c007e06641800a808286a500008882f8b1ac9801440800649035b8080240800679061428800203163c002a08017b3016420801c18a5d8003c06009000cc0805f57022b4880140a18d5f00001080400801387031c5080240ae5e8001a08017b90a6f54804e0806521001a48802a213914007827688400d0100023b01305c83b6080b3e1000548800cbc4530002a092ac0d00001c802e33564000d4080069d00a078818001b818003a08002870e2e0c806e03993800640800b57017a00803008000a3021de0811c0f5698021608001f300f3ec80360800b2d1ca3f08046091910b000024800803794c002202ea10001211c034002a07336800960802f27062cc48032,
  0x8009f502d9f4801c08008530a7dcc8024081b340038257774000404406400c20800f070f40f0804808015c1000c40801e0802f110008e480463290580018071ad800362115b400140801127035a8c806008001b108002830093c5003402e5540246082b3cd00030081020800a6f034134807a395768003001b1e8002a080d48300187c8012c66290001c080dc610004f880500800509017708802a0815d9d00015480460800af37683d880440800745112cd0802a0803d3300f60481a4025e04005e3432d8005410e030003c08000a708002510fb6e9005c429140002a08101270003ec80100807f4b005afc8014b4430402f8080218500dfec82e804a4e40006d62b2800240311d0000609be740002080060d004c00801e083559f000754802a021550000a08005cf0050948054024ffc0018080010f010884802005d6f4003008abc010000948042080aee5007e20800c,
  0x8000c1894f28803a080b10700425480a20800e2f4ea95080301990b000800862d2f0001d080220384fc0138080027700804c84fe112980000c02a58800740823efd000c80800c0340b8002a05c39c0078080011b024934800408589c00381decc400420825dcf0003e8801c3164d000144fac3800060569bc004e01be2000880800119031f508218152360004008001af038b2080740a8b0fb0000088154080780700cbd08102032b44001208012473122e88032084d4cd0000648016080609d0049f8804408004a300415080cc69860801620801b6b00c17c809a08012d10c390080149e8e080046d873d4001a029188007e59f6e4008a0817627000598803c23561000b20800ce50326048012080474b00745880a20800107080017b05ed9500660808f530029888030080002b1251d8803e0803b1b02938c82b801c4fc02e00283ec00360800449238680801a,
  0x800971004534802e08001fdce0f8883d808005bf02ad9881c22cfe44002008051a100107c801208001eb02d830802407a13800180837187000368800608158c30002548036080f3770001c0800621aa44000439f66c003208148a30003588018126ce80048308f0800280802ccb002d488012080007f2fbe24804408279d7000064800a080129700bbf880bc6ef90000180800a398955108060084b0350000d080e89557400018080040f86589080c22df5cc003c0426ec00c009b12c005e0977e39000018805008001850788c8804cccdda004e60862c0900014480e603345800a0080187d00b1188032622ef40046026fb80044080682d00727080460801607066984802a08000e301e150807205d5c4006e0808ba90008f0804808006a10029e0803c084afe30001b8806608778cd000034801216eba8006c1c59e00018112cf0001e4c0a5c00300802c390b99248066,
  0xe5f8c00080900ec037c2eb7d4001408021af0213ec802a0807f61014ea080603eb660004e088848f00002c802e080124100475880380802735002198800a038bbc001e0800b11014b688072100003bdab5fc81761e860800900800bcf00591880c4093e100060080039738e4d0809e0cafdc000a1b342000440800aed00b60882260949bc0026080011b045400804c38acd80038b74cd800520802e0100861c801a0800dd516e3e08034080043f011508806250063c045a08549dd0000c080d87e7950002a0800409014244802070c25c000a1c204800aa0801e8f003904801632a88801081646b8005c15626000043363a800081e01a800123223b40054080043f03a93c80b8081177100293481a004642c00a60800137658740802a08001cd007e9c80741ef764000608178c30008d8801208004d5011734803008001510284ec80a8,
  0x802653015720802036d520003a08032c900378c80261c222000223601d402d002894405760b4c300102ce22840020495fd4000a0801a21081ee8807a2227f4002427875c00182454c4001e1942f00042081c28f00021480101517ac001a0800db700f1b8801c050100002a2a5ae4003e080c88d004690808a080283d0409ac800a0805d67001068809808000b308003d104cf49000c0805b79007ac080040800175047bc8800e04c7cc005204cff8003c0b778000b408034ff0862988140587ff8013612f0b401e60802e570014a0800e1712140010080004f17136c804e0806a4b014ec8802008057ef0002a8803c08001250552d0c06608098c0114080560f01719481960faef001b82348c00004080092f0062b8803c08000fbaf7c4080f20800aab55454c8028076584004a98885800240800e1d015310808e083ea40078,
  0x19ba740056080125f01db78806c0801381003ce080640988980006025af4000e080021d08005f30078710040080005908001a30c0331001a0802c3505b3b4802a084b0b5000208800c08006ad003530802e080804b0043ec81e26cdf900016083ddf90000fc8038080018504dbb4800408103f900036c80023103d800a0022878003601b8c40084080399b00a884805053968400360a4357b00000881e6080509f0156bc8324080150b007c0c81b60803bb70028488034080146f0fa3e0809c08060370186788018080326f000d3880180804327000a08800608001b104533cc01e033840000604d454003608a46800420614f4001e0b3bc80020019dd8001608001eb08003a900d59d006008006ad06ffcc83860829155000bb0802a05cb54004208027b906b64880121d7c74000c39b624003a3df278001832c8f80098094d3800120cd367d000004802e08034370007c88078080125300c438800c,
  0xbea97c000e0800923010498804008002830a7c58806e0881d1300002c80340801693000c24810a08002570066d0803c01d2b800ea0dc6940030127d9c00460802479017dd8808a0802e07004434815208001d300e720805a080136707d0a48054b23aec0046107268003008013490336a8813a51e7dc00b808003cb02fdcc81321a823002e24011e4015602df60001e029fac00060f5028002041c768000a08000df025dac80300800bcb01028480aa9b3c5000ea01f00c01ae28dd6000240800133441948802a0800e350075cc8080080008908005fb03cd0d001808cc84000601f29800462dfdd400080800fb3001d548006081d5b70003e080360800aed1057dc801e992158002408185b70004f0801c0805623002718810203c4ec00fc080069d03498c84e80995ca700001c80340802cb30080ac803c0800061145f8c80260815bbd000400802a08136c700017c8004,
  0x803f790059fc8006060c28005a087e5400040804b4300134480682f5d5400480800161018854801e2d37c0000aa312ec003c0801ac900162c829c08016f9009a3483545f1704002e0800cf7718608800c0800d3f001e60802008001250838a080886d6d70000208016ed077444801c12977400260813451002e8880d208015250ce6ec800a2408d0000c080b5a3000f788086032b9c00040a590c300000c8018150e940014c2fcec00520802a89002628800e500674000a097308000609836cb00000c806e3a117001500800a3d007b70828e08003f50151f4804c080597b00e9ac80e03e95ac0094083b10100009c809803408400580800061049314801208009070026708048038940005a0752dc004851fa8c00fe08004cf0cc80080100800b1b022da080240802ba30589f88072080ca01003a1480b4080006bad561480ba0805fe7000e8880c8080229f00be788022,
  0x129edc00e619b49000040804dcf0038e88078088c2d90000d880325c118400220803103003ab08002417e8400100800233056d9c800e080067f0114108054080f7d30041d880ea026644005808002d7a535ac802608104cb004c88800634586c001201fc1802e0c99048023c02d9b0001208007375acfd48016080631d00bd6080122655e40002080081505dd18801202feac00b40800287006e54805e063810000c0807967000588805408211c1000090801a08203cf0002b480e402ceb4000a019fe00014075688000c0d89e000280802acd02d8108024080040fceda3880b60815f6b001954802825c53c038a08003e500cd688528080a001000858800c0801a17134610800c080007f02caa8805008026d502333880060c51f4002e0a7b50000e01f79c00420838c950001f080d00978300026080102501f2d4801e08004e1003638802208282400e0,
  0x54e8c8007e0801f4b0c01bc80381900e4001c035d0c001e127e18004408072e3001220803a488d24005a14659800060800f4f01dbbc80900803d9d0052d48284080094d00f38c81c0080073718351c8036406548008a394c1401340811e9900085c802a08001070293a880160c5844000e0802f41002b40804c08005cb23113881580801cb701b928810e1f385c01960800125109350803c087630f000048801a606e2c00360812bed0002d8802e080388f000654802608000f10561b080364260ec0016080c8a10002b8801808001a502dc488018464fb8000c0800481ad51a080bc035968003ac8cd3c003e08010c9000d78804c0801ecb01aa60806643a724029604953800300b6eb800c022bda800100800b151526b880600809f7300d57881085635c8005c025c600028080493d03bf1080320603c4003078091c01960812b8100012082b2,
  0x8041ef00040c804205183800b80800fa10085c880060801d95006054800807cfcc005a080046900f2d8807e711bcc043e0819c2d000140819cbeea0800260eead4008a08e62bb0000588028a01118007809f0c450000188002080454900858480825a4560003c0800115643ea880ae4607ac01a00800d4f003a34804837004c000604949000820803e57012114806608019ab0178e0800c8d76f80050080c881001598803c080120d326510801608055d9001794801221d92000300800c950096008054080ae490006788024365f10003c125958005a08591dd00003c802644c5b804aa08131ed003fdc81d40809ca30001cc805e08000295ef3e08074080024b00af288072081317b00335c801e10c918000a89205c001e0801231277c08804215f66c005008006f1002bac80a00801ea100353480020801c9900fc20804208005b394ffc48100084f889000174807e0805da3002b20800c,
  0x8022910006e880060e737400188a1acc0018083038300013c8028080a39f000984800e1fe970003a080771b003e1c8002080298f001d48802a0807e410010c48060080018d12abec828c53081402783564f400a0023db4001802a1a40036080204d014ee0804e0800c0b0c71dc80661efa9802400875457000198800228c2ec0028061b0c003e08021a10c42c880060804eaf00031480240800a7f00ca84803008009ef59c8f4805a095a4000a808122e70016d081366d527c004e08002513bb1588038080062f49bba880e4080025f01b5b08232080031d010bcc80363422a00018b35770019808003011f950080c808002cf2e65d0804e08862e700005c814a08017c9000a4081c6503394000208008590047508054291a1800540284e0004608005c93dde4480ba0499e000d80800a9f2bd0d080540800af30097c8802a173d24002c0800f43249854803c0800053080079d03701d00b4,
  0x800a67008e0881daa06b840060042cfc00020800f0b02af20811e1af544010a080012528165084780800097080095f017fa1003e259fcc00b421ebfc003a1a8278007808013bb04cf38800e0863dc300007c801c08156a7000294805a08001cf080047f019411000201e8cc00b22b18f80062027c64001e0800d1f6fda7880c42cbf20010208004a942842480a8041c1c00500d6aec00de08007790030b080ca08197bd00117c801a08007510f9308800c08003e5096170800a36d11c004e08007b5034da08030080124101098080381b1d5000100310b0000e080f03500016480900813d570013b4804608043c70178c880f00aa2380048080008b08003fb0371b9027e0359d400f47e459c00bc02a9a4026a1a4ea8000647983c005e080052705ff40800c08000b5019398805a95c61c0032080022d86d490808208011c50f963c80cc0804de100195c8032489df000b4,
  0x1b5a4003008064f100056c806c08000c7537d84806c13102c00f40800089080015d150bc500420802afb0013988002080684b0002bc80b8080062f02c72480720a6740010416227801b452db50002cc59078003c08047cb000580802803b730000217a3a4003002cd14002208050b700040880620807673005384805a0808d29004e70812a10000471294d480fc0800065090aec826c0d9ae4003a08001af008718803e08047fb0029cc8030080621d00cc0480400862447000024800809ea5a100001480165552a0005a34664400260800445003f2080dc2edcb801b20c404c004046917c00fc0c43ec0032080048ba21598800c08379450000b0804c048c78020008000c50f2288804e6468ac002e0801f970c00c0801e02e404001439a05400301778a400060815f430015d0800c081c513000118800c0f304000109b75a0003c4001580048,
  0x802737012bcc80a608002ab00e2e0806e080059500e8e480580801271004494801e080a511004f98803664ade40012080115f1889b880860800b9300f77c809a0808ab3000b88800c0800955006090803c3f05e8003c080089b004b00817c08003470219f8803c0802e0d00d250801c838d88015028bfd8003c02eec000062e997400442fc6bc00400980d5b00002480140800eb909c22480a608007270495d880180c8388001408002f9004d2080528f771400804a4ea4001012e61c00d8080cdbb00015c80c8682ffc00360803a27000a10801e0c59ca300000480340829b5b00021c824c08035170151d482fa080002b1647c08062080326b002af480460800e17015510819438dc58012a02493c002a0802ce90a0b60805c08eebc5000038803004ea88004208002a103722c80d6080477d0204a880600801b23190f388002080064939fd6480fa083f55d0001e08030080048b0330c080140828b80042,
  0x486520001c080085f012438800e08020e3000a4c801602022002b208163c90004448122529168003c084cafb00038080060800d8b00c7c4803408002a51b1a0480420289c8001408003736a74e0806a314ae400e00800d8700ad7481c608020fb0741c08044356b78003408000ad193a1080da0801f970037648018085db7d000044838401dc24000402ba0400022d95d800540ce5f00076080080500bae4800c094cb4900000c8042035c28003624fbf4002c08188050005d4802208009ef00b6a0802401f12800cc060e4000ec0802a25001e8880246a5da0002208003f511181c801e080062b098460804204f7940038080e0f30071d4804608000712e9e60800208002a101f1b4829208068ed01d17880b40804b4900ab908026c2b96c00b80800ce341259c8116152458042601d44c001004bc3c000e24dbe0002808022bd054a50809e58640c0054,
  0x8022b7007f78801233172400367aca68009c080008908008830220610036026204006c080d48d0007fc804608005271330b080560830c3b0004cc800c08016331eeaec800a080023b00b1a88002083cb8f0000ec8012057850006c1238f80016026b74002a08117ef000b58801a0bfe76b00000480be092d2cb00001880e67eb9fc000c081c91900116c83520802a2f090d8082c006e30000d0080082910e8a0806e0956ec015002aab400160800a85020aa880180801105001c6880a8080010f02647880120805c1d00e9ac808408001c93e4984800c09e3dc007807fa4c004e0800d3d00f0a880240227a0002008088ed000aa0801808033a3004810801208017f307f46c806a3b2f98002a08035d5002184803605254800540440d00002080004704c4b480a2a952980078080a4cb000f688328419ad801e8130598019c080075500d5c080309f4fe000060800a63011064801a,
  0x8a958005e0806fcb0054cc80080f6ebc0052c7f33800680801b2f1cb93880725c19ac00fa08031730022508062095845b00001480deb60950060c0964dcd000028803408055ed01b330801208043a5040c2c8008080199300770c80244ba54400060817407000a78801c0800c11022c5080fc040f38000808189dd000178800c06847000460265d4002637efb80004080043f006870806c8473f8000c02e3200030081028f00564080540800df36cc3188012080d97300231c800c08018c1000b64801e08004a3402de0806007c1a000e4caa47800660809dc3001374800808010390043b480de080049d02a080811204c224052808030d100095481aa08037750018d8802cc2e420005a080460901535c804254d648000c0801b470087d0800a3913bc001a03be78001e73cc04000c0800ffd00add480040811489001524803205b64800120e1e14001e,
  0x9289bd000020808a062d04000408e554001a0802c2f0007d0800c4df22800a608077e100d164800c08004930c222c82f027baec00ca08016551b37e0808c0a7d825000008816c0804fcf0009f080ec080299b00a508812608005bf137bcc813808967f700008c801c0802a650014ac800208025f7000be0800408020e3000d68802402a3f000362793b400141b76e40180cccac40006021dd0005e08038d50479348006080055d39b71880500801fff001d18800601b74c001c08001df7192a4800c08004bd00407480c00e0b44004408fc14001c0801b7f00a8cc803806c47c07ae08002e75740e08026080079d251f4480466327180006080036d019704800e08003a10930208054080025917cb588058080061117a4f88002080908b0004948010211bcc003e50cb48009408005cf20ef80803c110538005a08077f90003b480060800679011088801e049e9c006c1085340026,
  0x5a16b4000a080035b08003cb008fd100c00840d4b0004b0840a080c93d0022b48130080073700858c80ea02b488003e61d054005808050710028a480da7f947800580800139080017b0f853901320800e350062048018053a3c005408002950173648032c83a08000608317210000a48046080136d21ebe0806e25744c00101c2f9c00385f71fc0012080018d15da30802e08000bf3a886480c80af3240018047b540004044c94002604aba0000a080166901917c80200807aa100ba8c800601e34000103cf06000560800b89022dbc80a818c704001804087c008401ca44020208004b102eb7885b408073c9000d00814e055aac001e0800b03009378802416cc20000e2910040024487904002ac84218002208003470262d4801e08001d30566b8805a0805abb00225c80500809271006884801e089108007608008bd0a48ec804e080024b4200908098,
  0x8065ad01c600801008002651262a080141374e8001823bb8800820801db3000a5c80081ba97c0076080398b0003d88018042438000808079a3005bb8809a350844005458158c010e0800065164430800e0801e0b0166dc809c081fba1000d4c80160804bb5006db0800808002e30650c0807e0800e8700275c802818eba4001e08f16bd000018801a0800257080062b00f065000c08025bd022b4c801208010fd0dc43886ea0826c8f0007e4800a0800133080017b015361003c0800199009768800e1a0adc000a080082901810880540801e710066908084080032b0511f8808004092801da080017f1afdbc80c60800c95090b78803008029ed001f5880820825339000234804a080009d41b030802e08a7d1d00002480240a72d4001ea6a97000360803feb006774804a41d770002a0816c7b001bec8046085e9000da0a586c002e9bfb80003c06262800240c93c0004e0898203000084806e085b1d70000588042,
  0xe0a78000c08010254cb840809c077538008c0c9d1000283fa0200018080017b08005bf00c9f1000604d88c002609fbd8005244064c00c01dfd54006608001fd007728809203e47c01f80801f7501c204821011a3d4001e080fe4d000188803a080063d00ae24808608002c500599880100d84c8001208058d300053480320813ddd000890808e08015c5022e84800e080202d00653880d008511db000048805606f88400225d961800240b8e00003807f4f0001c0831211000858806601a2a4008c08005ab030b0c804602614800540306c00024083bf59000228805a02c73c003208003590381a081ae0f90e4005a086e75b0001b08006082227d000b04800c08030710005c4801208058ab0052f88068196eb8003a0800f5905c58c8092080069d00b32080cc063a7802ce082ab5f00012c80de025b30016a05229400f4080a2a90028bc813a,
  0x80047f0066e08004080214f02a108803608001250bd4ec8044080031d08003b3021c8d003090961c0018089a5bb00001c803a08015bb0010e080480800aed0cfbd0800c019c68001a046c940028746274004848fdbc005a809550002a08036f707377c80ce0800727087640800a0800bc3007cec801e0824cef0006908054032148000e080014b0ab074804234472800041127a0000c05bba800d408077a700a3a080280802d9d000b708008080028d1dee80803c032b18001c81747000202208d0005208013eb007ac48008080010f379f9c801c080026908002a101875d005a0d221000600809cd900957080b001dfb0001c58aa78003609dc59700000c80120800011080018d20bae900a206702c01700800ec300107c838e01beb8005408000f10179a08026020dc40042081595b0000b08042080039751194c80540ff04c02fa081b72d001630801220590c0060044dbc003a,
  0x8001f300f95480d208001fd4cb618804a0fe8b4000a029d30000808000ef080010f0a83e10058080133700db308050063a700252089c8c0070735204003608004eb6b78a080140870d17000098801838d728003a7685f40032080015d00f7d0803a10000950716348306147b10016e05b1f400ba08bc20002c0803ff10092f8804c03f0f0004401edd801003d1448003c0800a31002190802c0800593002c088028080bfe30002288002080120d1e3e74803c45265c0024080a98b000f8c807608000e96ba3d880d2429c9c002c8ed7dc019c6a3dac00180806a6900d0ec806e2428e800060804937000464801e8e1e7000ae08007e100d1d4805408d314000c08008518a62b48010271f8c0008080f0770008cc8028083b70d0000cc803c08001c101a10c804208021b30881e8805404d73000ce080800b00238483fc0ad59c0024080541101e10482ca,
  0x80280301a1e480320802b4f0069a0871408049df01287881b401cfb000180224a00020031ea0005413f7a80018080008305ea68800a085dbf300006c804e103f38000e0802c570222bc80100807d4d000654800808003139b444c80c008023c9056c5c800a08077c50056b8805a55f104002a08000c5080051702adb10012080b92f000384802a0800fd100a818802008016e5009ed88036084df770000a4805e0805dd3005d30801408008ef02cac880460800dd3004d4c805a7c41480014188f00001601a394001e047a7800362e95840054080084100fbdc80381cd71c01aa080009508003a9022cc10042080041b0099ac8460274df400aa080cd3d001388800a080025903528c803e06393801ae08305dd0006e4809208008158db7288022097f8c00240800265038544805a2ac5580020080229d01a6f880120a493c004208002efa07cf0803a0800bf503d1dc800cda06f4002408001252a43748030,
  0x55ff000720800683142f548012531d880028083358d000048801a080e869001934806a08037f100fb108018080047f015780800c1c2bb8006e0800841003304805208059890005e880261a5bbc00300b923c001e080007f08000ef32c60100360806cb300c8cc800a0809373000480805a16575c012c092691900000c8074099de6100001c803605846000580801543002fd0826a01f25401a0080012501c83481fc0b0c04003e262dd8000a080159b0106ec809208003b907c6f080120801d5d005174800a08001c10a0f988024080010d16a190801209f1fdb00000c80b0084999300004c800c049b4c01a408001f7080022d0252c5019e036890009c0800925005488801c07a5e0006e080305b00808c800408021a103075c800c0809f6d000324805a0802359038610800e08039cd0044a4801e38c8e800e8045ee8003e03e554000608dfbe9000040806a080a6f7000cb4801270d358004203885c00c0,
  0x80018d08001cd0bf11d0012582e0000040800f43004cc880120801a110011948008080694700023c800408500090001ec802008015c102aeb4804e0626200010080109d0696c0800208008e93c10cc800a080008304ada88030476628005c081511900023080a0080075700b6d08014d04fa8008e01e93c008409f386b00000c8042081248b00168080962c183401fe08044a10280c8802a03d44c060e052048000603bd4c00a2080006d08005a7030bd9003408004b10212d0809e053174002aa97920006008c17e7000020803608050ed004dec803a0800137040b00803e028d74003a08186a30000f08044080013d014a98804c08045af0032d0800808023ad0057a08016080051508eca4801a080221b043580803009d96000a608008c31ec2ac803808b0bbd00008c80040800a3d28946480ce0800f4700fdc080b202849403260803b7b00161081b40811f3900061880c008006070c31988296086cdb500007c802e080240500366080c8,
  0x11c4b8001c0800c5f01d6108024082b60d0002b8805408000c1030600801e023d6c001402135c0012085f03300002880400805ea5000648805a28c49400420800e170021c0803c08029c30ab5b8800c08003b3081b10803cbda9c8003258c1fc00e208001a33405f0806e0b8462b0000048048023b7c001e03a688008208005c919574481b08ccf4c018e06998802160bb55c01b6a34d7000de8ad46c002e8aa63800141a7890003a0980f2b000024800608002e306c150800606bea4002a0a82700026080e1b50025e4804608005e706fe2880206521f8004c027f00002aadc9c400320804919000c5880beb543ac00360800dc94757a0800808006839e9150804608118bb004284806c080029500cf6c80447a287c07f8081398700104c811e4e9d6800301399680006080011b188eec802c08038a7004e64802a081e07f0013a0807e,
  0x8004e1003d00803408025b10025f880a236933c0074080a27d00317c82080806c310076ec800c08000650492b480020800f5b04b74080120801091004b14802a05e01800421f6a5404440862a9b00010482ee022ba0002a0801319016784800a0807f63000918801e080032900ebd4804e0814011001860800808042290399d08060034c30001e24ad84005e05830800180804f6300442880124284840020c19004000a0800101080010712abf1003c02ea28007a58151c003c5f399c002804829400720e416800c20e5e7400840801369012e24801c08d2e7d000084802408001370a644c80a208012d1348ca8804a01f8ac000a02796000240800029080019905a70900361a71d40012084e5b9000048800c0801181001e30801208014d50ca464800c10d2bc0012080017f07b450805c01fe58001c0800407052320807a097bd401e00844a7700052482ca087316f00018882b8,
  0x243d8800100802d71005388804a08009eb0049b4800a08058ff00a98082be08000599933cc820601a66800420a1e6c002208005fb0026d08038080010d01294080521e378c005008074a7006cac803a08005f300d12880140803f3705ab208046410cc400686d673c000638dc280082491dcc006e08000c7080085f012b4900600805efd00062880b4080344500cc50817aaf1f9c01980800463cf1084800a05aac8006e0803cb500169480400d4fc40018080017f137a84805a080118d00a188803c080581500198084640800013080021d41dc9900d008002ef044ef880080802e79048d58800a10466400d20447900098081b983001ea0800a1c569c0012240258001e080010f310b24801e0802b270068d0800209004c00180800be9039e0c800471cb14002a0807d1d0014a0803012738000360814287001134803c029db40026080953500aff08034080dbcd0017888030080496d0283988044,
  0x80a585001d6480360806217012af880480d3de8001a0800239009ed480460800cb501d358806e08002a10b066c8022133d580008080067f003758803c09135a9000010808408003370c6398800a08001bb9f8afc80444681e4005207204800120807dd5000204803008064f7007404801208002ef01b48080362b8ffc002a61104000063aa37c0084080326b010494808c08039bf000404803a09ff60008a08326a50001bc80240803a0301107c812008c1e19000054802007c66c04f20e6d20002a56d98c001e450e30000c46761800d66f009c001e08000b30800167034d71000e040b34007019a28c0044302a2c0052150438002c080a18700b2f0800408003d7009a688030046fc800e683467c02260800551005730800c08024df0b32f8806c2c0a60000e08003b3010b3480a0080856d00090c800808000f104918c800a027ae0007e074e44000e,
  0x807e710054cc808a0800607008d188014080701f0023508004080026ba6f93880120803edb00695482d8421c24045408010c10093848066025800007a080455300b434800c080553d000bec80120803383010af0801008016ed0027f08018080366d07458080620800a992a423480d608028bd0008d08024080004f080007f032a79000208004cf02ef34803a080002b0a45b0806c080040904beb8802c571f600010080107900720080020474dc000a030f48006c088b9870000908056080092f03c14c802e1e4a8800ae0800a4904173c801e080119b018450800e08029c3000f4c801608000a301abf880ea080042d094a04808a080002f503f4080ce1464d4088e5830a8004812a7c80030080c01900044880040821f73000150801e19b63c00120c5c1000b4072df8004808019c707cc08802408005657b765080020828e7100062c80120800265015538802e04e384003c081c05d001c8c80260daff8003c080010d0d39d0802e,
  0x80116f247188800c5c4c60002608003df0800949003995004608000b5080041b02203900a402518000a88efaf000100801cb7001ad0801ec8eb6c007a08017e9001d6080900a7a40031e2f55a4025e8cb7c80010080015b024078808a08167810007d480026af2b0002808003130216c0801408062d7004d1880d6080ed6500051c805a08037a30402a88164084ad190002b080189b4040002e09b556100000c804e420b280084080483d0177c0800e08011c50057ec800a137a300056080036d02644c800a08033f10286b0801208005651e20ac8026081ea010000a080460a484400b4080422f00099c8018ba20f40036082939300009080601377f0008c0a5b42d000008801e08032b3028b4c804c08000ad080034702cb15002a01e030007408190d3002098800a037284002008004fd068f748136080006b1e0438803c080004303edf080660c70d4003e0a3b5fb0000088036038e1c003c026744007c,
  0x7540dc01300803f91014ed4802c0802d71000e8c802808033ad0059ac80300800e8f00288c807801b06c004a0956380010080028306d3f880323a249c01da3bd68001fc14686800425525dc007e08014d5002c2880180215b800a20802e0d000834807a58d1a0003a0802e390038048008d0a45c000a0812dcf000be8800208238090000648118039f6c005a02a8a00002abc0140024080c59b0054a480dc080eef1001aac80de0800257200b2080441956c8002e0763d401160800ab502219081020ab1e4019e0ed89000b402d92802a60bbc1c0028085e0ff0000848146080083f015c808112b5fd7c002a02f74800129fd254002a995af000180801021030ba0805a08032b700192c805a0805c7702c118802a0cda64003e83bc18009c0800755028b1081001d2530006208002f9060d7c801c48f594001e,
  0x85affd0000fc80c813b5d4000a094d8800420808c3900105c81506cdaf400f208001392d87e081fea6008404d487921400c404bda4003c080357b015e1c801808003fd00516c80187f7ff400245142240002021250000a04833c003e08004b136ea808052084902d0001448078080016f00dac4802c08186e50001b480060800f7f047ff8809a032b44004219be10000604f254002a080049d019e308006080215f004be480540801f1b00390c8008d2800c00780d6114003a0d3f3800385ece98001c080052f011d60804e080275f001644801e085ebf1000078804a0337c4000408001a3025a6480540801b231117bc80060c589800600800d2b028d5880320801127020e848028080701900192c806c080015d01a9f4805616b580000a08104bf00036c806615afe0002c080adf9000248805e080458f00b484801e084a3b10001508006810da40050,
  0xbdd02800360879fff00007c801e4430f0002208014b10122f480200603ac0082080035901cb48802401a5e0001408002570647f8802281660c0012025290001e080003d2baf6480325ef75000a2080207d0011cc800a5424180006081591300030c802608c4400010080349100cae0800e080ab190008e4801608006fd0f61f8801e080013901a25c804a6b0b18005e0801d4100429c8066080017b65b080802608103c300047c802e08ec0d7000018803608025e108b80c802a168ca80504080097724783080fe1209ec0160080016f29e35c81da0800f311609208044870fe80048083fe81000038800403af80002c0801e25009f688024061820000c0804799028c588040080037161bf18803616f374001a32bdf800120807303000a848016168fa8001a080011501ca0c8036475358005eb7342c001a0267b8001c080330701cad0802608141ad001324801c,
  0x9ec80300000c800e0924ea1000010800c1fa018001e145334001c8f7f9c00322181a000040800e2f02a228800c060a80007e080191b0353f4802a1a56b0001e08005cb004d6480141a4ae40100080017b0d93d4804808005d10195b4800e08ae60000408016eb0feb98805008001df02b9d8800c0801069005320803424f46800c00700c8004a080019902b25c8696080026b015b3880100802fed0035e880023c8024002808027a7000ffc808c0800d21155594806c1e8764024408051490008ac805a4a5b78001408005770075d080460db36c00021818e0003c6fdaf8000a105f3c003804901c002208001a508001cd081d2100060800de7001dac801a141b20002808004b143941080140804be5000418805e08025d9008964802403432c01a0080a2d7000b5481f608000890800125116a19037a08001910332cc80a27c2a00002808a8ded000030808a025f740002,
  0x80078b1b8018800a8861c4001808082c700105c80200bc0655000004800a080060d00f5d08038081bfb500190080160801d23000c0c800608012cd006408806608f167500003c8032080007f0cc538801c0800329d930208036507624004e08006790171d880c808209b70006b8829809b958014014a688001e05a73400128ebc980024090d70003608006470d7be48070080396b00048c80128d210000960865ee500018c801a08005ab0116e0801608038350586ec8036080f8ab002d18801e56963400060c8dc00018080c6a1002910813408024670586b8801c332bb000a208002a102c70c801208032ed001c98804e08013bb00e124800c01979400081d975c00640647dc002a0801f91024d3880f809e93801244ed3b00638080201b049400810007b600000e71a1b40028080259d109e84803c031314000c08001a303a6d480b4327d74005602a8500022,
  0x522400003a46f614051e0839d6d0003b080105b39b0005a04de74003e0804601039800806c08000fb080023b028659002203af7400088395b40004082ab6f00087c80260800595005f808012080241700e9fc81de0a8c60025206888c0026256b10000408a7cff0000188056080081507f904800a0252d8007205151c00260800abd001768800c080817f00ee6080120800f7f00a6dc802e082b3e700006080ba098cdf300002480242e1b5c00320800db7031100803608027770c112c80040804e530016a4807a1a4d4800123c2a14005a0800e21006d4080be080365900c144801e0800ae506ef88803608011a10276fc80301739dc016a0800443004b6881a20d4ea400cc08006b926e35c819a345b7800a80814be70003b8844a06f61c001208090c500ff708004081df810000a880440274c000540801d95001438801e2b031c005e1d72a0007e080494500084c800e,
  0x612b7c003c08e1b6b0000248060053cc400360802ce1000888800242d084000a09711000800800d0340bb30800608b39c00220801fb500a74080240800f7f0096d88038043e3800420803703018d1c84d208052a5001920802c08097870007188034431520006c03c228001e076254005a03de18001403b27000f408c354d00001882e20c321c0030080028d08009fd0059dd00e0080006d02747c800a08001070490508012080019103d20c80260800175034a6080100800b2d005340801407931800420800d8d1eebb4801293d1b00006052a9c001e0a0798001e0800d3f1da67c80460800985d49520800e0801c19000b8c8016080fb2d00034880121d3dcc000c2637fc000823ea8c009011080400de8ecb1001c0091b93900003080920814b490001e480c009928c002208038d7006378804a02ca44006a080a6df004860803808074150003708018,
  0xa3c240028081b6a90011f4803ed8a1a8017a40b43403de61685800ca0803bb901485c817c9b9ca4002a080c347000fb88024024730007e0ae05c00105ad1c400b4080034700d6ec80a8080cd31002514800608000ef263670801a080055d4dec84801c0801d0900e0dc8006029e98007e08021f512c294805c08003ad55e1c48214100ca401be0801915008fc080ee081851b00041480ce0699e80010033e280050324808000a08057ef00684c802a61d2e00024b4c22800540802a6d000930806208000f1036ca4801c08107470015fc80380801d5d001da480b81d17d40066080b07b0016088098080011500e488805a6c6eec000a2a7a70001408a6b803787b7f2800a022c7e8004a42cdc401980807e0100700481200684ac0046083aa4b00007880540a00800056d9ddac02a608039fb006268803408000b30a6860802a,
  0x80b9d10095a085fa05358c000208030ef000988802a91e9bc000c0806a69015434804e0800aed0229a0803a0800059ad0a84803e0800a63004f70800c0803c1f019ad88006080016f7ec9bc80464d9b80003e080463d00325c80160800e4b1980d8803c0801aff0017a0809e2867cc001c0a7e2c002c137474004e0689a800b210000f197244480180804e8b0003248068,
]

theorem S0 : RSFrame.seg 52065109000000 52065109997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414014514504115515105550045555155155555545554505145555555155545555504545545555155555551555551555555155555554545555545555555555555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065108991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065109000000 52065110000000 52065109997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414014514504115515105550045555155155555545554505145555555155545555504545545555155555551555551555555155555554545555545555555555555555555555555555555555555555555555555555555555555155555515555555555555555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065109 * 1000000 ≤ n → n < 52065110 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065109000000 52065108991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065109 <= b) (hhi : b < 52065110) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065109 52065110 RSData.cov b hb hlo hhi
