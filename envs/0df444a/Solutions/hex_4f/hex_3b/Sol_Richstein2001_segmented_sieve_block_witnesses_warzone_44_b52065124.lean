-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065124
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:35.04602+00:00
-- url     : https://prove2.me/submissions/cc46664a-d1f5-4aba-a198-976f74065eae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065124. Every even n in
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
  0x805d47000d20801207eabc00d8081d2d9000084800808193790002fc80640802a6d000dbc802608026cb021ae8800a0801f1b00ec04800e021fb8001c03cd800014080194508142880420804fdb03083c80480a0b2c000408006d9121554800840268c000c08176c0394080008b080011901aff5002c02c9bc0042080137b03e210802802c4c000145ccdf8008408005774d6cb083d6080014bd94c04810a814b100096635a4c002a02eed000ee1ade3400181a37e400080880e4000a2eb7e0000202075c00100800b570f48e48018b43e7c00060800527069b4080120ac55400243b6e2c00140800971008b1c801804bf4c001008001d3029b8c800e0805707003c40800c63a2b8003608218e70000c480180802fe700c55c802208002cf6e9c28801e37449c002a481068000608303dd0007bc80480801505019eb4803c08000bf01dbec9616,
  0x8067bd00e96c801008037f700078c803819ace4000a0b119800140691900004080064704bcd88018081423d0003d880320acc1c001008008bd40df3480a80800557003e6480ba1e3ff0000c0800ac100fca8802a0d1db4000208016f9001e4080ba6dcd9c00340d6bfc001e0804b4303ccd8800c0801d99001a10801e08244d30005f480380ea48401303d2dbc01f8083844300063c820434a94c021808003ad36824c81f803e70400b222da78002a066d2c004e0828cc90002b88008080232f0f2e18800a147a4400480f35640002c0b720001e080a09d002cd4801c0a34fa900000c802a072f1800327ce13400180f271c003c085766d0002b48040088d64006c0800377cf2934800e03929800821d60c400da0801b7300c9a081900801e25002dc081a0081427f0002008078080774100b930802e080e80f000a2c83b4080d7bd0003e481b6,
  0x29a0b4003c25251c00740801b23022c6c80060802eeb049b8880b416e680009008042190005e0810c0875e801ac296ad0028e083bc7d00019c8004080078b002eec802008053630021ac807601ff200066517c8c0012051ed0003e08024cb02678c803a08010390ef7c08092044aec007c08007b5004284801808023330673bc8044080015101c4bc801c08106af0028d480200462bc001c0802d4d003a14800e08005c9823fa08058384a5000360809c2b008664808008035bd000ae48102229c000016066cb4001a080003b142de0800405569800064e7f44007455b3640058080089f0512c48024aca034000c08000bf080051b04365d004a04eb0000d601d6c4005a08044db003420801a0800277cdbdcc84c2080c0470001e883ae0a2d34001e08001c9080035f03b4d1004008006f70054f08042080595701fb248026080bd0d000400801c6c90a8000c080877f00c0f0801a,
  0x5d7bc00380800a21009e8c802e437dd800420818809000384804e08048e5011a78800c080006103fcf0802608000ef992fa480460577c8004808200ef000168800e080241900c07c812a081742900127880da080356f00701c80640824d07000a8c80362e47f0002608007cd0117a4801c1c64ac005c0801517003d3c8016080743f00a008801203b874009608002f54e241880a80800265080041900ac09002c24c5b0007e2b325c000a5b266000e00800dbd00a12081e624dc7c009a1c84e00062080bc33000184809409ed5400020805aef000df0801c28000036e3408804e148914007206f558026c01ece000480800e9b376970804008026690009f080240800f95001db8803204e97c02440800c2f001efc800608001151709d0804408070ff0007d880540d32e0002e07028400360800a7b040ab8804808003d101de68812c1a48d00206a75c540060b5d11c0028,
  0x9fb874006008005a70113f480126801d800505c772800ba080303b00382480b807e3fc01220800529be0bd0801c17a408001e080035b1ee40c8036080011b1474508044080e3e10006c8808e080285b000714805003f68c0022083d1bd0000d8802408000351656608006080526103384c803e083738003a32c81400142cf4ac000a0800853012a9880800a2248001e0801a0300095c802a0825fc90002f88072085d01700004c8028c25a7c037a080039700887080c40801aa707f1e8822808008c3022f9880e60329cc003c080037300855480341a553c0008073214007008247f3000b64804e0826239000060801206ca5c0008a8419c00240800c5f014b9c8010080042d016c7480c808001b70800355008f5d010e080801d001fb8805a11245c00300c750ab0000048022080138b00108080240800d552de838817c080013308001df011d4103de24a09400960800a85010b388004026010001e,
  0x97a8d700000c802c08005fb0199fc807e0800e6b36d138813c06a3b00018080289f08b2608176138a9c00c4b80c5c003629b74001320208ec0026174590003a0802803003624810208002390f361882a0ab7cc803180800aa9032298803c1acdf0001439f268003c08023270590f0801e96104c0024080d1d7000934801e0832def0000b080065538c400400801f39000714810407172c00ae0801ff3078ee080ee08000fb039b34804a0501b0006c080184305e1f8800601a47c001802d9dc001205b29800c053376800dc0819d270001808048855f90003c080096b3e3c88806e080099b068f3c8064081cd230008f480e0080007102cd7480e884f15c00c07d9bd4017a03a11000082a2bc0000a0805cd7006e4c80860c48a000e2793cbc042e080531d000680801e174c8c000c070b5c001e0802d3b0036b0803a,
  0x25a78001ce0ef9a4013e0800943002c4882a6080809500323c828e080078b230e00800608009c707e6bc800a08000ef0709e0801808000c1080015d03f8d14024176e980090095f169000018814a0cc8c4004208000951cbc9080121255bc0006080d23b00090080ce08007eb08ffd4809430fd44006069798c000e0802f0b004160801e0336d40004080094d00dfa4806c0823095000b7c80660800071113dd881820802eb100065c801eb9ea180048376dd800160800a13001674805aa1d43801520861db7000064803a3ad910000c0801999005a7880542145f000e0028670015a08008c318609c80440b7fdc00ac0804c1500138c81503b62bc0140dc0bf4010e080062b00fe6081180804c5500195080300803b7b04c830818215b89c001c049b54002608013f9088ec8805408160f10000e080360802c35002ccc80220800bcb00783080086a11200012c0dcac0010,
  0x119a74003a1d83c8005c0806dc10022f080300800337009830800a01a5a4002a0800239899448804408002cf058fc08004080179b108cd880360800dc70c654c80022640f800400813f99002388805a081ab13001e0c80b0052b3400a008009430d5f848026235e98009a0803b11000b94800cac4a240074080026b2d65a48076080060d0180a880240805945000540805a02a6b4008c085cecf00009480600801cb71c6de4815c481c1c015408053ef026e148006080b5670003188024055c80000808121e10021b080065e1a040058082f7ef00027c812e33a70801cc2fbbc000f00d36200036089c75500009c808608007db004a08810008005151db158808c332510004c08006492eb4c88012084e1c000208122270018d0804c0800683044ef88014080064d00433080121450ac00043c11ac00c60807d8f003d688066185f04002008002cf71f6cc80287220dc009e,
  0x865779000024802408007d300b1e48126080061f30df9884fa057d9c002a033a90000cb150d80034082e0bb00009080080800f170026e0801c080028d2947f8802a8097b4002453180400de080345701bd5080900801231007050824e083479b0002a480ea202b8000600800a990f584080040800679005148800c180ba0000c080017f080045d0165d9000813e68800960801b4704b514800a08003e57a3e38802c08005510062e0801209a7740084d2f3ec019874a19c02ec0853663000294800e08097250017f0801c027e2800260789ec005a083e4d9000488803c2897e0005808008ad0035d08054184f38002a080035501100480f00808f83009b4c80080849b9b00007480840f4b04006a91d1d8004e08004a902085c8006294cc000a816e21001aa0800a390022bc8174080e22d0002948018ab6f3c000e08114df002668805a04994c025225ded0032a,
  0x809f7d0001a480900800f5300573c80080841ef70000948048d48a74002e0ccd80000e13fe2c00720617800024068548009a0ca05c0002080010102cb0080ac9641b8013e080cc4d0074f4800208062fb0003f8803a0dde1400a408145f9001924803c0802cb705c20480240800a130571fc808a137b180124b530b0007a06126402f80806c77001e548062080064102cdf880460800989014064800e024100002453112800780812ea700309880463b202c00120803749000af8807808afa8011008006df007af880cc315c10012a08013d900b4cc800c28944c001e08001f319e4c880181fcb480074080063d01eb50805a0802e3901b6a480360801aab002510800c0800445006248807c01ed80001ab468ec005a0801a3500a7f88016098845f00002480bc0803541000e24801805902c00960802b6f0039b8802208015c500222c8002225a100022,
  0x801b3700bd3880180a0978003a08025f7038a24813208e2f000060800fbb01008c80500813c930024ec832e1593a800c2081152d00010c80be089e9bd000018806c0edf30002a1667ac00502f327c00300800949002d8c805a023ca800120815ed10020b48022057ae000621e79f4001835d7dc003c0800581009794807c99e754002c0801c4b08350c802ab7b5300022080016f08006cd00a94500b602dbe002f808000ad01b99081bc722ad8013a538a5c00225eda0002b8080052f00a6508014391f280024998060007c0b17680056080663b003adc8036087671100011080065c971400064dc2b80040388488001830000035e3a18c0ba080a3790039248038024b4400a208003f50161e0800608007bb0077cc800418cc3c0062080033b00f1b880300803ba500b128808809c2b8008a082529b000f6c83482bf65c024c,
  0x1779a0002e080036d08005ab00639d00141d437c006608006d3065ed0806c034148002808019490b623880180805a17001878804a080844f00637c806601b8c802e80800425006d78807e1de8f4004614c94002d80f02b0011408018fd0013a88004080078b0044a08048080eaad0002d08008080035f005e40820a301e34001604bd8000d2080002f8505b480240807de90080dc802a133bc0002a08007bb001df480060bb7a0003c045af8000c080049dae1d708014080156500ae88805e08000fb08003e501620d003005e44c0014080009d08000c10184f50028080157f001d7c800604a958000202e16c01020858729000080801649acdc0018080b71d004bcc801208000b303690080b6187c24004008005173a1d54806008009f50c3b9480120800607011f70809610df64011a08002a10b77b081200832fc500009081689f5ac0000218b0bc000a1ae608002c0841e43000170800c,
  0x8197cf000094802e08032e90369788066080033d00a4c48002080061f4559c88066081cbaf00029c80120800c89004be880fc5cc77007562941e4006a08022e103597080a4071ab80016081a5eb0015fc801408028c1001a9c800a0800a4900bc4080320427f40022080004f453b88802001cf480040081156f003a68803042ddb8005a08019990220a480120828fb50005a08048080028db48c108024177fa8000608002f99eab0480189daeec004208012730474a8804262873400360e074800060805abb000f3c8032255e680030081dd8000605e5040036101e1000e20d638c0018080d26100180c802c0a34a401ae08003e508003fb00e5f9024e08000c7080023908275502320801f670276a881800813c7500013881da01a724003e082955b00009880220251f4000c02987400120805149001ea880500800a1f170fd8803608016db0d716480120802627019ac880400802d3b000ee88014,
  0xb08b84004e0800137043b78802a2639ac001a01a9500054076748002e080fa210008ac8036572b2000427dccc40050080085f00274c800c0808a77001064801008001c1080027700fb6500900800fef00507c800204f1e0002e080020b006fcc80080803fe900c4348016028a280096080139d3177fc80180800a9fab3804803005679c002a02c6e800564999540028080010f01665c80541f57ec0036100002f65c0888054172740029c0395f800d20801df9038734836a1a7990004e06317400aa080a7230001608094080084101399880080809469006e0880720800fad0c5ca4800a08000ad09e010805a08012310081e4801e0800239114300802608000fb347ca480640800aa908c85c801e3ae7b0003208001613080cc800c1084f4006a080332b0011a0800c0800dcd2b1f88802621c82c0034080ef9b00099c80bc0f9d7c002e08001fd03e7c08014890608008a,
  0x1d1bb8000e0800a9704138c80600805b01000d0c801c080106900cd5c80ae080016708005b300c0d9001e08e5bf100006c8014082cb97000074800c27d07c000408000351e2874805008026dd0a34ec802e0ad208004292241c00f00800ec3019014818008091990015b48026080008308000ef675bc9002a0917dc300001c802208011c5278d60807e08000df030c248044080e453001cf480e835ea4c00a8322c5c00da08002cf0169b884680e93a800600800871002e78807ccbf4c000329cd514001808000530319f4800a4231f80012080006bb95f1480840627e4002a0c00180026081819d000ebc80520800ffb001ae8802608002b308f63c80060800b290dbef0809603e5fc00161425a800360800ab5005a9c802401eb0400a26c7f80002605d55c0094080015b00c54c80ba08000ad080010d07df59001207a64c01340800b6f27b6a481740804bb300253485ca0800e1705ec10816812d0c00046,
  0x803a87000b148034a44eac005a83cfa0004208068e1000744810e0800557057a80806c147b28001859cb9800248ba310000c953f5800500b55b8002292b53c00600802e0d005eec806e0806f7d00a898816288b0dc03d03ffe1c011a080247f01ad0080d40800ac1002848801c0800a3902d360808c08016eb006f88800a0801a172390ac801e08049730454f8800808010bb001ce88022082b49500008480920802f090015408022080056503a524801a080004f090b78800c043370004e1e7274008a147e00000c3abad8000a08019db0091148072080007f08001f70681910042080109310064480120800b15002e98801e03948c0066080031d31b3c081d60ccb3c020a08010a500a18080b40804d41001918807e1108c4051601bad0001c08008cb00f108803c080296f009540800c0805a13000ca8802a080121f09eacc8098080052f031cac804005301c0054081778900141c8012,
  0xc511480132080163d00a30c801c0802231014d9c802408104ad0001ec801a0802ae3000be0800a274f5c003608169570025e0805a08007570182c48090055a94004a35e1d800d0080035b099e5880c6aa721c01642e9d9c001c08014331905248062bdc4280004080016f6d440080384ae5700048220d0000248dba28005e080029303b33480140869fa100020c801c08002dd027c54800208053b9008618811e083a5e900014480a208000959d762881ca0800a850021c4814408002f90175dc802e05aa200002082f59100017c800c12e624001208017270909208016080009d08db048060080446500306c8092368c30016e080c941000ba4825208000b518d4b0826ad71e6c001c08018d724686480a40cf19c0004082930f0000fc802c0800cb301b034803a0801f0d0019c880080819ec50001e88040083226f0001c880300803ed700f9d8800c019860000608006850b01cc802a0800e210c06c08002,
  0x360fc00260804783000460805a08139510023b4802212a7e800443f076000c008043af002720800a08000bf17b10480320451a800429415c40012095780005e07eef403320b8420007808001a308001fd0a3f71007c0805675000408801a05cb34004e081adc7000088800408001990239a0800c056448003c0800fa700813080320bfa0e1000004800a06f768004e080cb350030e48030080154308be0c8036080fc41000f30827c0802a4f00877880020807dd50002d4806001b5b4000408000ef026b2c8002080065b012448804608029a70247748042086184f000078800e043b0400820d4868000e66aa24007c0800fd10875f4803c080024105ab94806c0291e400140855d4024608069f7000ee0803c468d58000c1c26b0033c39daa8002a0339ec0028a1eb6c00c80806ef3004364802e02aeb80012029d0c001a08253610001d0821c,
  0x29a840030080234503d6ec800808004fd00e45c800a080133702a828801e08000e31ca214800c10860c00561fe6c80040221da8010e7bbd5400de080010701110080920814953002f448054080857b00c3ec844808008213c0564811a0406b00078080015b0a0680807e0a66a5300000c805a0804eaf008910804a0800a49014c2480c62f1610004e0890a850000bc8028baafd4003c0801edd00116480a4253e44000a17b050003e080b5bb00041c8036080094f3170088024080028d0070c080420808fb30006048028080340f0230dc80c60bb320008c0806c77005048817215836400f208001610800503012e810142444ffc0030082274b00012c8032080006d7dff788066080148d0c980c805a08011ab00687884ea080035f4250f48008510484002809af8c000602b78800420991ec000c089358300008480060803f91000ed0801a08072fd006fac803a080094d69e8688012080405d01692c800c,
  0x7da74c000a0aff20000608000d308001e703893500c8086227b00013c80be379ab800a415c880004608014cb00875480cc129f9c02e250188804040801b830145308006080062b03bdec806a080066514ded08032083bf5900008c801878349c004e6f3980000abfa0fc003c08019b102e6d4801a0804bdf02adc08016080c21100012c805008000c119b7ac80940800e2101db748014086ae650001b480c0080e99500026c802808007eb0053ac804408d3fb50000448046080008908001330348c1000c264a08013a2fbeec0042080022d04db7080d21646e4008a02c6f800340800be1356b50803208005ad777fa4827637bf4004440801e01007118801008006cd0caf98806608003c70800511007fbd004e0800a6f0252908006080349d0079448012080002b05ee008020080082904ab40803076966000600846e73000160800a026694000c08013d90698ac801e080c71b001d8880120d4b8c002a0a44c00072,
  0x19d7000480800c3105dcc08012080951700efc4805a62d108000e08042830052b480900801349004c0c80ea1e6f88000c080b705009640805408016cf0ca978805403f0100010080094902f3d08074080130700cf88802e18b58c003e08012310fdfd080b407a258000620ed3c003614dd70001c080007f03a728805a0802b4b0012fc801208002f90164a0801808017ff0578d08014080074f008a58802808564ad00022882c40e5650000c046068049803169800500ae208001608006f1018f2480260368f00040037650006608002e325c584804a080cf070005308006081387d003ae480060803143000848804e08009ef001904809a1f95d8003e0802fed0266d4806c0808ba900025c801c081bfb90008ac805c0725a400940802e0300ac44805008001fd23a76c80180725b4003026eb8c00242a625c003c0219d4001876157c00060800059080006d4f6491401e,
  0x2a3cb0005804ce00021e0800f67000f5c80a00536040006080c50900013880180847c4500028880240800161b5200080600bebc0001a08003fd0759f4801e08004bd00d1b0801e0800b150beb04800a03b8800050022420005e082d8b70002c4803209df400030080363b000560815408d2c4300001886e0087c0a90000e8800c62302000220801af300c504803840c5bc003608090c10004c0800608000e302a76c80040800d2b0054fc80840807ea7000384801801e144006008072b300155480020809a910001f080c40800841086568804816b7c800960802a6d0104dc809808199af0002a480e208008c306be9880f20843ebf0001048064034ddc00900804ac50070ec807808036230087e48164080be25000ab48532080051bbb93b080668fbee4006c080056500ea2480081b3854002a772ec8000cb3ea5000100808021006870806e169354001608005d105f988802a0800d4f584f4c8012,
  0x8001a30800295059e7500f8c25f9c0018080c89500250480ea080307900230882ac0805b4901aa508006aaf704004c0eea7c004e08aff3f00009080200800827117c10800645fa4c005e01e5580032080c917000344804620f9280006125a0c008008006ad04faa480340ae36c0012080062f0129c0807808268eb000090814a0802867003054802a02299802e20804b0d00071480c0080ddfb0070bc819a080899b0028f082e60801d71001a1c80320487c0001c080001f08000a3dc0c09003e0803c11000e0c800a04e64800da09d264300001480547e4ae4000a0801517002688801a05837c00180800a75153a348072081de8500044080221653fc002aba2268000e22a38c00a2080035b012b38804e0806719017f1480220d12f8003c5b66b000660802069001ac4805a081d96500057080800800edb13d6f08328080025190fba0803e21a69400160710b8012202050c0102,
  0x3bd9c004e0802849000b108164080025901ca3880de0801b6b001dec800c34346c00060809ebf000c38802e041f7c001e15d6b001040894e1d000098816c080120d00def0801a0841119000454804e01b0200010080003b040500801808c1c63000030801e080018d29288480081ee9fc003001f3dc0016080753b0007f8808622255c01aebf4750005009e150d00001082b808008bd06ba8081920801d2309e80c802e0d9200000c0800ed506a068803c8a1bf0004e080017507002c808602bb680078a6df08022e0800ac10098448052080006b080007f07b9790012027aec002a106020008c0800dbd002db8801e083d19300019c8024080018d2b54fc800a07c77000b409819f700001880368e7064004808009d9003bf4805006f1040178080110500b7fc803e0226c0000a080606500bb5c8206080038f51892082bc08000293f130880360f354c001a0813caf0002088016,
  0x4aa240138080494500462c80b6027f40001e7d45a40006be66a80016080cfa900023480800858e6d00008c80ac4f1e1402582408f4015008a30bd00006c80c010000710453e4810e0803b59006018801e080158f00d5848062063fc8000c080011b00ded0802a080067f132014801e0802b270682a08096080015b080016700bbcd008a080059300e42080667c00f4000c080138b01846480060b7c5000120801e95001e4480060805d13000980802e3717fc001208004a305bb0080682c58100060095530002e124194001a20aee00018080c2b3000830801e08008efcb8f9c80b408a202f00004c804e080425b004cd080ba06dbc4001e0800dff00d94080ba0c4692300000480042eb7bc001a081103b0033b0803007aef00006080a5e900077c800a0801a3f0239d0803808026dd001a6082707bd0c0010008018ad0bc940806205838400885487cc001a0800a85001a388046,
  0x1858d400061fec7800141654f0002266f90c007a0b21a0700000881c808165bf000118808ecd54d4004e080018504fa10814a1685dc0030861c9c002004aaec00303791ec00420edfb802d408021590d1670807808072430069c081b8080645d00ab50804c8131f8003608002950139ec801e5e5630001805eaa0004408004c760f9c880160801ae300410480323706d8000608005b301ec8c80060804f7501feb0806a0800d0f0a8cb480263365f0017408001330895a88172084a45900003c80200803f65004f64805208002834dfbe0832410a868002c145240000c0582f8005e080434f00081c803208028ed069ab8805a0c3db3900000480f632a2780060584fa8004832e2c800286060780012080b04100558c801208014b701fb0080060808981004a6480920800c5f0025d080a008033670024908018080188500486080f808630f5000130812a,
  0xb34b0004208152f30015a4801808013f338ce2480067c8a3000900806f83001b50817810b6c0002a0801c190012b480a8023c9400261f97b0003c04b1280028087c651000048800e4d05340084082ef5b00022c8040080055d04839c8032080007f432e8080c09f830002085ecd1003aa0803edb0004fc801808058c70011d4802e082abe90001b0800228687400163c2e20000c6d31b8000e08017d5014af480249add1c001c5f7a1400240822af300039c804a10c7b0004e45a13c017408259cd00057481b005d58c006408000530407c4800e828ed8007808a3e6b000038809a0800c95006f3c802a0801b250c9390808c0801867039848803a08021c10d70c4803c0351fc02360819e002500803e0901680082240837f8002a08151ed000dfc805a08d4e25000050803c080042d3f1df8800a0806343003804803c08021970ee674800244f1c80082,
  0x8001eb33a68080020806f6500384480d0c9a73403c8615bcc00de08d2251000050804008004bd01a9d08024080048100ead8803008003fb00bd78801e0800125037ca48036027540001e08b6af1000024808c080189d030e8c809631a6c00034050aa8003620de04000e0802267000670801e080902500160c80460328c8002a0847dc10001ec802c3a6f1c0004093714001e13162800660800acfba7fec80da081bc9100008880960800dcd001da4801eca2fd0006a0800dd5057b1c804204a6e800744d9f90005a7b2e4c006408096cb00f8ac80d402ae6c023808011c305f76c800e048f4000fa10000972c5b84841408006cd006e4c80360800c410118988042080004f1963d4801a245d8000b80800061080008907e15100540255d800bc1f53b0007808000e3abfe00808a0e88c40022080ebfd00175880d8114a08000208068d100026c80520803ec30030308020,
  0x8008210aaedc807808018d9001ba4802a08000bf7ecb6080160800985004dac802a080101f00eb2080260801ab900235480060809feb00a7688088080031d130398807e08563890000b480f80801273003b448112081ed8d000288816408027af00562080469b0724001e08003d1080040f00f4c9000c02fd00000808000c503073080040801f490009188032081f1590000f4800c03467c003699820000100802bf30034e0806e3a6774000a0807f31001e9080fe08220450004948016080246b03d15880e608019810091648048083005b0005cc819680eec0025808228bb0007b082be080ac45001be4801808044f903db0c80260ad068001c4c356000680803ba7000f10805a01b71c00421e548800220800611032dcc80d20903abd000030801208053fb00b4e480800833acd000064808408150610001ac800c23f0fc012602ffe00090080aac50004c0800a0e7d5c00021492a802f401a2c0000a0cd62c0096,
  0x801aa7002ec88014080021d76eb9080341caef8002004e3c8003008c569500002880045663400038080100f0b21b0801808223250002e080420801db700a744808a080031d08003e50060f9006a0804e5f000cfc801802e92c001e01c2180018081f1a7001488803014f988044c46bd60030a08006b914a75c802a04ec780090a296d8004204e444002008002e7006c048106a502880032591ea400060800af101a6f8800c08002ef080052900b3c100c008005cb2e76c0805a08002392d778c800a24e238002c0917fe9000020800c160738006655e97c001c0800167080016f06bdb5003601a8080036203d3c006e085c0e3000070803601f54c006408013ff216fcc8062080017f01286880580be9c8004201d82c0230080024b09d934842a01ce3000200802fc3002410802e0f0abc003c08064db00414c80ce597bc0005e08006d3019ddc801a1df1100036,
  0x8010870018dc8042b45cf800a846cbc8006a1767fc004a0806065001e40800408011a1224aa880480d855800260803ebd000c4c80060800e71288e90807e0800ce302aa2480a009afb3100000c8006c4cea8006c0661b0000c0800e9506b148806c180004709a140803203699401360905d000c208015d71f89bc8076080040f138a80804a080079d00fcd480420803e1d0012e881ba08085a30012b4806c08021e900b1e48008528a6c019ea01050034608011472911d4801e0800f670018d88032080058f01f93c801c080049d063654803e7e2750001c2ec6c8001a095e24007e083980300039880220800cb320e8e4803c08010bb001b0c80420806db100304880260814db50008b482f808003df00716480f0139a7c00f60800c77006240800e08796190000f480b4082019500073480185f06fc00a005cd8400620800737169c48804e071a4400160800011080003b1c32c1000e95ecac00d6,
  0x8294dd00015c8080269c9c007008002391b9744814001d5dc004201e680000692d4dc00060c3b1800044e9d20000e1ab69c008e08004a901c458809608001d32d783c8098a6493c00ac28b5dc00561239c800300802195148888810008011a500b1d8812c307e9000e0037250031c0ea79801322a6d2c002c081ab9f0007f4800a08025f9007c08801a081fed10000dc80700801ec100480c80d291f2900002080035900628c80a8082f5370007fc80604fcaec00047b13d40002041b30001008016e1016350802a47ab4c006008001b14a9e5c802c08025e1001ec480d85210e40066080eb850002088034080079f8a7b00800808c201d00005085980800071036fc080260754040066080d4e7006ff88076080773500b70c800e0813d5100022080240800f0b005d98803456a870001a9957c40040080011b5b515c8014080229f005114800c,
  0x2b38d40078152a94002a0800025c299f8801e75704c004e08015492ed000805e08000f103312c805a080091d00213080ba12e064007a031c18029208001e716b06c800c08115d90025bc803c14193c00320801f4b08c2d080042983c800cc0801a2f002c708188c25a6001540800ec30c64f8803c67d7c0000c0801d6302bd58804e1c4544002004a654009c08007090066148082b823f000200906eb900005080041787b800e6492a3400780858dc007e0802831007850801c08001af6754c8800e0804df90007c4804208033eb0008a8802e080571f00039c80aa083919700015880e40801633000d4081fc0801115087438805408001fd116b2083f24042e400ba1efb680012080147509a0b480221bdfe00030030c00001e08024af00d9bc8012083871d00006080500801df509ef00800c055e8800220818d8b00143480e408005ad0147cc8030083c79100003c800c,
  0x84c4f300004080b213257c00120808ed30072788032080af6d002174800408000e90208bc8014080006709cecc81780836e7100006c8006080011b080016f0db229004e8cdc2400c00800409004494815004b5dc0126080103900126082b28f88fc0056080696b0005f080180825015000f208112061b9c0048080004304644c802c0596bc00040541bc002accb6b8004424f190001e0428a400100802db503114c80080895bed00001c80a802d7e400ac0801c4b033b7c81be080ad5d008c2080d609338d900000c8020031954006c5ee454051001e3c4002e0802b330158a080260813bb30004b48070080348b03c3b480180970a3500000c802a0800841d34910803e0801a89000ca4800a2f93a0002a08015f700408c80621373f80010081a7470000a8802a080088305d69c806c270dec00a404e7fc001c034fbc001408016690e7824808a0802f750007c08034181938009e,
  0x80052704c41080d416d168000a026a840066088878007a2e2bd4001008018550544d4800e08082430013b8807e08009eb0517ac800a08000e3c798188030084f4870002e880a20823e91000294803c08011a700756c84220804511008858805408008290702208024c86488002a080269f0058fc80465f8638000c0800b9b00d560804e30c65400080804eb3000f948016080152506b8c88084062a00002a08037ab03846c806c082b6db0000fc801e11d138024008000950800425059e39002a08003fb08004a300b4b500fe08287e1000838803002a538000c080c59b0002b08018080bde30060a0800a080703900075c8036081bc130002a0819a08059db014f54801c0800cbb097af4854e1da188004c08004a900ba00800e01fdb400240297ec0024080060704757c800c0802d650580b4807008008cb10be64803c080855d00f9b4801e08008dd5d481880501ead78006402e440001808000d3019290802c207958003c,
  0x803833005dfc807a08e86970000688010080732b010db8805a0814035000144804a081b569000170801214b2ac014e026a900164726c08014e08048f700141c80740800095071a3480ae06bd680010080002f07ce48813808051b90010f881b8557ae8003c080006b1a6a70801c06ef2800301f5af8000e32ac4c006016a45c01fe06af000064080d6bd001398805c080b213000280804e08022bd0014e480524ed2c0006608101270040d4800238bb10005eb66094005602ce78007c080007f0800151023311001e08063c5000eac801806ad940084096489900000c80f0080556f000dbc814604a29003040617b801e00800427057c788012080509f004efc800c08001b724cb348026b47c60002a0801a2d0cc0bc801e3026b0002a8957bc00102ff01c00e008019331c1d1480780820e970000748030080146f00289c805a09c5780120080775f0006688274,
  0x891bc500004880140318b000060800283715624801e08001c903a048801e080048b65354c805205af48000c080364d0066f0809e78a3e400d00210fc013a8f7860017808d450000c0800d3f00bda88092080d9330008e483340801981025974800c080c5c3003da480660800b151398d88074091cc7500004080f40800b51082e488062a4e264001c08373c00020803c11035a9880b40313d000520803c5301ac7c803e0800823001c108012b7b884006a0800e1d033258803608135f5002d0c803c0da9f4010a08001cda12fa080ccae7508024614265400b40809a5700172c8078081090d0008ec8040169efc005a138cf000189b4c00005a0815b29002fc480b4080004f31380c804e0711d800300dc8780048056ce8003c10a220006213122401b00fb644013040a73c000608024c500a9b080180b772000320802ac500649c8088,
  0x80010d16902080240df6c800081e67a8004608024a1004f2c801e08002dd00bdc0806c94a598002a5337b4004ed7e7b800a20e046c008a02a8a00062080148d003f2c8024a4c534001c217164002a2379a800ae159504011c02244400766f3fd80036032f4c004a678638002a0804bdf01444c8028064104000221136000466da37c008c0800b2d00277c803c081aa71001e2c808e08000c13ad9b880240813b7900276080480801d7b01cdd0807808036610563a0803241859403d00f849c0308068744007c080071f3b391c801a0d3ca0000a080bc6f00042c804a1cd488005208002b302817c808a08128150033c08038080109d046510804c083470500007880480810b79003ee880a80800d010027d880200800b8900b438804608024dd000a5c80081ef76c0016042c30007e084dd3d0001d480480802fa50371048036,
  0x5b2700016c6b214009204e4000114a1994800040800869035310800c080007102c178802a4eab5403c2082d731000760809a084f25300006c802a0822765000bb8800e0800f470011a4800a0af87800860800eb70ed8e4808e01c20000120e2a94002408001b11d754c801808007cd00255c8054033ef4006c08018b300f8348032080616f001180803c080024b014b18801c080079f00ec10807a080028d02fbfc806609508c300001080240800bdd001358855c09d350003208007b5861064830c081b03100080c801c080006d0369b480e017888c006608015670099d0801c1207f80014080028109f250804c08001eb080028702e2d9009608004b10038c4801808044a502139c8074080025900b7a4800424eff4002608017e1024a40800408006df03b298802401e4b000129922d400960800355073860802c080277f011bb8802834eac800741a471000047b484801020800347004e848012,
  0x4794c003210200800a00800709004c3880200b27080004080001708000611141e1000e05d70c001008011270044dc8096080778100364880980800a75036718825204406c005e84b928017c5f837000c0080a1fb002210802207ece40060082da930001a480800dcfcc00180ca37c00120801ec7007a08800408baa7b0000308012080110501b09c8012080004308000fb0a5169003008002339e3448806608001670c3ec4807a4ce878001608000c70800665019b2500bc08010b100cd5483de080032b0125f882108116180022092ad3300000c80ecd7fb5400400802ce90075b4802c081e1490002fc817408024d7006e8c800a08000bf08000e30c2bc9004e0c3bdc003e5d71e0000a080010f06426c8066080002908000fb76ad01004408013453229b8801201f28c002802e764001e037ae8000c08135590002d080480828df500036080966bfd84000c2275d400d85b6314005a080cb870034088014,
  0x595e3800400800f43005388800e0802dc5003e14804c081441300069c801824243c0044ca3a3c002208002a5080048100b2090036cc723c001e0908fdf000030803201f6dc002e0336f0015c285dc8001a0801aa70095b4804808013bb05263480ae2b69b800780803cf1033a7882520b056400a0080023915387c8084080006747a9b48138080089b6633e4803208101f500018880108da6c8002a0801bd902f3648008082d9950000748010080077900c4bc802408014bd012804805c0cab1400340800269154f44810201c2a8038c0800355a5bcc0804637d37c003e0800e950e0cf8803c0800151080023b0280c1004c0808041000d088024080044f007320801202d624001a1000029795a28800c080017f10e9b0801608005a74cacdc8002025b40002406dda800280803659045948803c020c10006258a0cc0090080b381000bbc801c080f58d000b0480d20c25b000e64563d4028c,
  0x8041bf000f3880420ca85e300000480d61557780006080082700462c80060801025351f30801408a445f000088802202382c0050080d9790001fc818608014b7000fb881fe08166190018a480160802581113730801ebe5d5c00720800065080008903d47100362059d40020c363c4001c0869dc001e0800e570093f0800c08005a7009fd8801e0801d3f00198c804e0cb040002c0807dbf00065880d0690528002008000890dca088150276b0800520411cc0012080241904c3e0805a1aae1c003208013f324d988814e0802065000d14801a0aff88000ad5b214007a0800115935530808203116400126d94b8007a08015d7011e7c803c083594b00008c80220841ecd000048823608062270129bc843c0a0867500000c8008080bed9000ebc804e08066c500e1c8805e09ea09f00000c801e8086b0002c08009f5024ea8804c0801ebb0f0f60804e02d63c005c0800ec3032bac801c0800a7b01c3d481a6,
  0x2cd0480030080e1bb0017e8800c6c43b0008a096a14003c76d6940018080016107866c800608016af006888803e091e5c100002c8048058ab400040800b5d0087fc800c0801e6d0c3744806e08005e76eb9a08034080f1750003d8801e0806ae1001674800812d5040054080677900082c80468220d800260802fdb04602481ce556c9001e61c5d54041438c6e4021c08003ad00568480220800b15233fa08006084be0500015c80062f5a58001e087536500003c80081c40a400700802beb07220480120337c8000c0fb9a0002a10c29c000809264df00001480048ef764001804de5c00183a41e40060086978100009c801a080026b3389608010080006b1550408048afeff00006080be210007d4806e30a8f800108182f80006056784001e0801ddb05b86080300b958000d4080420504d96880d2080008b080017f14bd9d036608f379f0000288138,
  0x8005c901a97c800e2cf9c80048080004f080017f043289004e08e2b5f0000348016068b500050aafa5000283b9340008c084764b00011882f8356538046204971c0020080160f004cc4804207cab00022080036d02c91c803214e13800c40800d3f01ba80801208675830000848068082027500106480700801de1000c9c8008080f6ad0001ac807e08000d32b16e0804c08046d50023e8801e08000a308000c70260c5007e0753f00050619bd0006c08008add5ffc8804c7494c00056080181307cccc800c083fe41000464804e08092ab003f20812c080a7ab002c38807c02f7f000388151a000580b54d000960800dcd001fd480421ee0400050118360004e0849c2b00016c805a08006d904099086fc083f3cb0000c8801608000e902f94c80120272b8000e08055b7011eac80460800a9901332080686f43d000400b535000600800d8d019950800c080758b0048a8801e02862c002a,
  0x1b388004218ac94000414d99c000608002b30240608008080015d1203b080421be4ac002a080017b0428d8800408002e304bb7080620800209015674803a84c0d800500800cfb00480880e8081d143000138803c04e7b0001e081611d00243c805a08018b9014b20801e099d8c3000024803825070c000a080137b0076e0801a06af640006082d20002a88e3440082080276b003ac8802a08064c70010d480e60334d801983bf278027c08003cb025f00800a080055100753c80a408020a100de4c801c0800c250a431c801e02247000020c2f21700000480240804fa9023054804608188ab0005e882f00c84380076083c08b00023480e008017e10015d4801608001f7021420804a0834a6b000754809a02e3980006086d8bf00006c80060801f49008f40804a08151a900016480161617000012080009702dabc801e08013910545a08032080491f006f948004080a3490019ec803801da940010,
  0x80098f45bcd0802c3688180168423568002e08000b35008d48062080011929ed1880de20335c028e083c4370000b080f6080020900ab7c80040a64a1900000c802601b77000709c22b000540800f31265668802408105830002a0804206a3ec0054097c2c00ba65b800002c04dc6803c6080b8bd001874800a041208005a02079c003e081b1f3000098800a025adc007e0801f85023aa8802a0802da1068c7c8054080017f052b24802405e70400841d0db400422d8a18002008002ef113758801608024c5002664803e4242b0005e14b14c001a08263d7000b608060c9f86000f40d558800540800ed5243bd0803802aaa002220800611284b6480be081bc610001e08020c02320001c08000ad0199388012449f04007e053b9800e60800751015a94861e0800061080022318b0010070080006b080010702e9e1001e01cac4000c0801fbb002a84804a,
  0x80010f02350c80280800f0719db8c801a0800dd50031d0801c08001b10601688012080041b00963c804a03ff8000828082cc001e08007e1046d40800e02720c000c0800d0f0099ac801208052c701b308805208024b500236480120878a0005c080727100917880ea0c91159000004800a0804f1900fa8080380800419930ad0807c080074f02b7e880600805e570153d880320f562c007208006a10673d080220806f7900075c801e095876b00003080060800427021e4c80120800259006de080b468e128006c081124f0014a081d00804a57001480810808016e10b4a30827a080164f00135c8132080071f1c7178802408004cd034dd0801a0831bfd00010480dc0801f7b0dab74806e129698004e056fbc028c03a8cc002c45cb540012262678001c47c160001808000fb045ff0801808597490000c080680800f9500b150803a0801aab000e4c8008085782f000284800a08009430938b880381ec4e80042d3dccc000a,
  0x8d932700001c800608028d90019d880240800013155cc0c01c08011a746c2788014080018d1038a08052120e94002c08004551df014807c062cc4000e0801e130011508016080103f0030cc8236080137b086d0880840832f2f0000b0801608d3fc001a85061001a4080107b004268828008d01800fe0800191011464816208006070073d881e6080022d4a177c80280800955026b1480127ea1e8001aa8d334004c2b74b400368988900006080084100942c80060801877077e9880020803e230016c4802408696f7000124809c08014e701483c80103bb1f4001e0aa118003006a578001e08fc940108080011bcfff84801224e028008009d92801440805b1900278082d008150650001a080642ef3f8002a0801afb07677c80380800fb32e1d8c8342335050001c07fab80396080035904c98c8018080616f015714803008010bb01113c801a290e4800100802a13004938804a,
  0x514c480046080019901ac9480fc08004cf84204c808a08028c10c7c8080180894300020080050b019430812cb8efc8058804107801da2e586c002407e2fc004e0801d710007f0800a5e10c400140800827017c74809a08250eb0000608006081e71b000414800c080062b03ddc4803e788e0000a80800ddb0253f0800c1a42d8001c80a2a0002a080013d07143c8006019800000c080c0b30004388072080bc830003e482a60780a80020081b947001b3886fc08001070bd080806408013f3007d58800c08031d503c720801a080371b005f3c803c080002f7236ac8022080215b000990802608623c000cc98f1400d676a6a0000608002b308f0f4800e0800d2b12e3a880240807dd500f2f0801e3bc21c0040301b84003c02d95400421a95f8001460d9d000760800bc300485480ba030c3000180866e5d0000c08038194930000c0802e33085d188012,
  0x812b23001b04806405a444032a080010f080018d0310e103f6085a87d00009c802a21ba60000c08007730459d880140800c5b0b24e080764ad6fc00260807939000b08809013e0f80060080012500fd88c03c0808baf00fc50800608017631b9434802406bd8c005408009071b39dc80421144f0000a080769f0003fc80325acd280054338570001808231c50001c0805a089e3330000ac806a21fbe8001208003a9007374806e01cdd8002a0efd74001801ee6c007c0803dcf0054b4800893952c005a0877ca700002880be080ca7f00012c80542779d401521ed27005e6081b3a100080480302f3ab4005c080305b000a7c80240416ec000c0319fc0030080035b08008e900444500160803533003a208014080038f0083688012112ab4000408026c3000b4c80624c2908006608182470012ec80120800dc700138880645342100044bedac80046025fec0032,
  0x81237400cc0db7dc0030082221900010c806a0800281bb60088122d0148c014408ac045000044804c0801f9908aef4810e080014b080016f099c49002c0803373000890801205341c000a5309580018086f8ff0001988006080094f01f6bc80301432d4005c0222a4001660bfb8000c08000fb6eb5c08032100003d253cf4802408008dd03686c8064042c0c00260800b3f008e0080342b969803aa03196c05d40800c2f0b7a5c8012080279b0259088014541310000a3abbf40042652a88002609ce5c002a04f14800240800935001e5080780801a51025760804608007cf11457c80a80652a4000e0800da30355588028080120d36010880380823e270000b88016081227b001194804a070628002e08014cb001f2c807a08039b3001418803c08001911ce460801008035bd02bc80805604b8cc0094831f3c016a04a6980040544ab8001a0817e370002b480b4,
  0x51be1400a208008db0377d080440a3df8003c0827e27000130803c8fd05800160802e3f00443480bc92792c036608009074be548837608001a30c810c804e029be00014080577d0009c8801c080009708000a712fc0100200857c000964ec76401a208051490006908014089968000c08005f3003370801c082580b0008e8802c08002e7040e8080403ed600001408001cf0450b88004081a8f90009908080b61430005208001d30664148024098bbed00000c80362bedf800f0080c301000318800208009490222d4808a72fb80006c03c3980012b32d3c0048080042d0882d4805eca5a9800a408205130000d0802e080f13d00132c801808021b50012248078080156500903c8018083d4990002ac801a1000083552d70804808012c100a280807c01c578004228000030800083a07e7d00321f5fe0006c080020b02d05880660801fb500b414818a39fb58037a08004c1480e6c805a8770400006,
  0x65c6ec000c083e95100021480d015705c00a253f5c803bc080097174e900800a01c10400f608003ad06cf00801a4724bc001208050d500cda8802e08002dd009a1480c809ccdc007608bb9001d6089659900003481000803139000f6c8092bc810000b249dea4003c0804c6100258c8008080009d017d2c800a33db00000e2dd8dc004e080397900b858801c080188f11cd30800803d00000060894d890000948022080564d000570803e74a02c0012050b3000066ff73c0006080089b00d4a88022080ec6f001b54830c01f1040578933a1c005e08008213270f0802408007cd9837d8800e080317f0365fc80666025c0006c082503900027880040804fa5009ae080620801fa500dc64800c08143e1001b8c801207ce20008208023e301a61c801808000431994c4801a0807721006e788048084b775000418800a08e8cb100006c80300800ae702aa4480080812d8700014c8028,
  0x8017c9006b64805408075d900b97c8002228238005408001c1030b30801208194f5000dc4804e0ebaf0007804f600005e08003c700531c8128081234d000884811208029ed0009f080ba34982401f202842800023e687c001e034d7800180801297006818800408001751d490080a439a5380016080014b011cdc8014080178d0054948006034c8800f008002e30068d882e808200b10004b8801808049e500cfe8806a080114518a1ac8030080358d0064ec8002080013932abc080dc080946d00dfc8801e614754004e0800b9387dcb0808477536800080879080064cf507000200848d070001d0806c18cf58004e060a7c033632b91000285af660000c080025f0dd178806008004b10117d8803e080025900b954811a081be17000f3880100aa988003c058d400012080257300804c80060480f000320807ef7002584802e10000119daa308048080bb610002408026,
  0x80cb3b0093f881261a0e6c00f608007090345d080220801a87072c2480ae54fed0002c01aa5800b4822c70012c01fa480148080035f02bdb8804808013190ede2880602563980068080051b08f738800a11b01400060801df900c498801409023d9000020800a115f5c000608005ab0089408036082f1f500053480ce281c78002865f808006008001fd104c5880b6080089b02251c808e080bf5d007ce0836202e2ac00fa0806e9f003138802c0800727d0a6908040080010101cb90802a318b34003216e428008a04f834002e08016c31131a8804215228c006208011470012e0806408019a3001cf8807a080025931e674813808054530002ec8192080c2d50012d080304d77d000a002e4d00006a45554002a0800515021750802c0b1d753000008804e0800bf5204b8c80120ffb1800c6080202700646c81ba0309a801b00800d690242888024080014b0123f08006,
  0x800241013b0083663a9e54025a08023c900158080780803ca700a490805808007cd03be20800e4bb4ec009c08149270001cc8016080018d0e71e080200800af300eb6080180b63b000402c0a90000c7912f80012036d740042081ae3100009080f20a6b4401721aa2e8020608199e500028c80061a6a500010080013745ed90804e084444300005480060bb4e8004a0803cf100088c81a80800eb7044a3c80442f3014007208c31c3000038801c08001f70bef8080800800067080024b09cb8101980800aa901f6908028080156b020100809c0800cf10bed2880260dedf40070080074f0086dc8092097ec801420cc48c012e0808a6d005198813e1263040010156a74002c1b714400a645a1e80090080187d0cad58804808003130062b880360801bbf001ecc8086080217d0114d080340a492800540803023006f6080a2080392f0084e48048155d540116367720012c,
  0x27eaa401ea07579800240803c3500144080720800119010fbc801a030578000a08001e7080052f00cc6d00444602ac0046080007103c30080c80805003000bb080ee059e5c000e082b53b000388804eaefdac004c080493700723c808c08013c30d9f248024080c22f0002a480881931c4000c0807a7d014994802a0801ddb080b08800e1771c4004c08001cd080059f008ba5005a080002908001c113200100380808be1000eb083b80800115035ee0802a0800427165aec8044030e2400520803a13001da0808c080af990046b881540800175045ea0803856275000a801e260000c24056800645157c000b4201b88001203e57400140c2d2eb00000480400800e8f001044804e0a56900098080580300f7c0807808085510041b08168080040760b380801c0800751072a38803c100004f5192d08080312a3000040808b57000b588026a7059400046e0acc0078575004001e0804219003a388024,
  0xe2a88002614a3ec000a0808edb0097f8805a0802ce30057cc80aa3ddb40007e3f30ec002e08150b9000108806c9434d000449408b8001802381800300803cf701dc48803408004eb00c690802c217bf80028080177b00dc0880600802d6100f228805408006ad05d300801a1aa9a4016605d600007e08005bf07368c80600bc6ac00560801615000ed88076d0e84c05f429acb40008022bdc000c080158300483480120890c5b000028805208013d9145fa48002045ad0004208035dd00049c800a0800bcb004f3880023ac9ac000a083d2af00012080bc080534b001bf8809a7ac1e4003808014bd028fdc80ac080015d11bd64803e248810003608019c70171ac8142080017f015cc080180804919001410801a08003f510acd48034082e73f00024c8026080005903aef8801e080013d0cc7048040350b2c007408007b50145b4829408004434873e482820a2908007e,
  0x80007108005030314c5001e1ed800002608084910023bc804c08194810021e4800c0801ca302745c8050080001d080061f0dc565000a083e4830000f08008080080f09e44080223c7e9c02060803e870619908066046b1c001e08023ef0009b880c410cce0007e093a1400c2082c5fd0003a080ea080017f0983848282026468026208004c1d1993480060800cc74ef8b8806202d754006a343860007208ddb1900005480180803a030050c480022e4a8800100803c65002418801801e9a800aa0e1dc400be28c7b801b24374140006986d380006080062b8e9784800a08481bd00034880b629867c0028a2b25c001408002e30995a4801008004fd473bec800c0697bc014a0800859871c98804808057d1001308805a080aa350012cc801408042e300781c803a2000007851268801804b55800060800665002cc4803208008532d9128872005a698004219c0e4003408655c002a,
  0x8ba9d1000014805233f5a00002ad26ac003c0250fc00100800c5f005ab48018053a6c001808149cf001e24802a08012af1b2b508026125eac013c1df69400362496600014084bad90001e8802408023590c7a90803a100030105e11c803008000fb18b9c4833808045ef00574c83129c600800ea05bc54010e08000e502e2f8805808005d5003018809608000c1080017508a1bd00061ae0b0002c053d280096d5aa44001007e9cc000c0800fd300a6a4802008006410037ac80100827be3000d2c80720800e6b017f1080480833bb100012080180805675001890801815774000d4052b38008210f8fc00b05bbf440082080019908001f30388b1000c028a58000c08008c300cf00805a0e2d1c001e080033d49b5708096d72b3c005431ece401b24234a801fc080375d014be081b88a8090004e0801ddb04d434802e081f2c10001c8801205a4bc000c,
  0x11c084007855601c001c07c9d4003e0571d0003c08000531048b88010080a98b0003a8804a0a9774003408a1183000024802608010853a427080e8166aa0006c080c005000828804408000d358de00829e080be27000bf4864e6a05a8000e090a04000c67a4bc002a0f8c60000c0800d2b002ac880060aa6a4002201e948006c080d661000de0808c080751f002c4880120801529007e04804e028ef80040080026b14acd880140800d8b0857208048080069d00739080421e0cbc00460801549242340800e0276a40010080156b000dd480540800e210011dc805a0803fcd00388880a8080166f001de88026b331d400fa08016932012288018081595b000f1880bc09152df00001081c8080003b07276083904d15c00288915a100016453ef4004a08010391f4290807208008c3496a4480060bd200002e08024f502196c8012080008b08002590e6b81003c08002bd0056e88002,
  0x8489a10002b080280800d850de42080320800ce301693c80062e8bf000189c01000064080003b11b6088044bc5b50005808002930159008138080023329db108012080d62d00486c8026080005936eda080367c04bc005a35990003480847051000110826a08005cb1d4e6c81540827683000d5c804408002872394dc803cbbc4ec0034080004f08001fd08bf75004a08008bd39cc58806a982164000e0838f7d00045880040803afd00240080720801145032ff4801a30921800340801231073c80805408006fd012fa8800608001bb02ae7c808002ba9c008208012fd23ae28802008044d7025aa88130b5b1c802221d77d400020802ccb000520804808a550005a044f540148080022328319480020800a6306456884fc082436b0000f0800e113e64000a0804553000ba0801e05cebc000e098ac80034080006508002090a91a100180801aad00ced0803608039a106c20480145d193c00061da250004e,
  0x8030c703a890802c768c3800241028900028093e40015c08002ef4117c8844c0802eb1001930840808091c1005320802a080166d080044802809712bf00002480380803dbb000784800c0d3694005e01d3b8003010000c7082308800c68fb80005408001e708005ab008509000608195850018b4801818f2ac00060800f4d011d30803608103630003cc805408417af00036c80aa08000b339a3b8800c0918100004c61638000605b7940024080079f0044ac800e29d1b8002e0802c6904a484800e095555b0000208006080a64b00015480540bbff4005e08007c90846308078c9e1c000920b169400fa0fd8a8029a0806efb0043bc81d4080364f0009cc8368080002b08003291b772d0058080013900b9ac809601a16000560809c110007dc8054bdcd0c002a080006702e108800c0de320003a298ca4003c080222106129c803e0800cb30779f8804e83bb5c001c0801999001aac801a,
  0x800a3d2d4df4801e02da68002603154c004615a4a000f2b1593c0210a1930c01840808747004adc81220822e31000e9081360ca5cc01320800d0300138081620818775000edc800e0819bfb000560803007ae40002a0f5b3400120899c2f000028803ca23cd0007c080bb5b00046880240a36b0005a08007bb495444800c080285100af5c800210d140002814e350009c0800a7b03acc880aa0800d8b001dec8118358e3c0086033808003008106430007d8802e08022bd0cd2cc82c0080f0bb002f5c8042022dc800160800283081bdc803e08015c521d940804c01b768015e149f3c029a0836b9500021881360800d0f0d1424811c0813b29000b9c8046036078007a05bf54001e08003d102cc6880460800035080003b168d5d001408005290343b4805e0822091001038801e0804289002934801408000b50d07e4802410471c000a3a3428002a08031090872ac8012,
  0x8393130004c8804202d90c003e03ab38001e08054b303427480280832f9300021c803003114c00a4046acc001c08003b30cdbcc801808000ef06f3fc801a0800065080010f5eb2f901360800cbb05a5dc84220808df7001b9882d03a11b8000a08010a500243c802c0803191001ef480b29f10c8005008275750000c8800408000ad172980804a01dfd400caab5ec8001808122e7000138801206b0dc000c0229140044081c5e900009480a844adf4009a0806f61000420801e95f0f400180800d7900174c802a080023b2824e080149313b8000c0800907023fe0801c5af168017c0805fa101199080584332000074528da8024c084b81500038081e606838c013c08007370021e480fe08243b30004c080160801105001be4800c080268102b29c809c0d205400060801087582cd8804e08002f9006024801a2360c80024884860000608005f3248efc801c0c585c0054,
  0x247c0007208003b39827fcc0360801763001af0800c0bd6c8006408389770000f08018080c21100a0e08036080166d00a4ac82160e6d78020a08b0a401441de95c02fa62c5c80018080011b080013903ca3900d80802ee704c518802c20de0000300820377000220804603245400a2080022305bf50c050270a70000408076db0060788014080068502e300802a25024c000c08164e7000ddc804208e89d500007080360898e9d0000448006574168004c08005cf01fb00801402a448001c03d1a00026b2c6f40144080092b55046c8006172b4001020e05dc03c00c7e95d000004829a01bcb8007c080065b0122d080480800017080011bb7f48100660801433319164800608000950d213880060a992c004a080f7310044f880400afd580066080648d012cfc812c020a5400260813139000e6880600801aad01988880cc0af0c000521f076400b0215ad40052,
  0x23d59c0172080229f01d5208012081331f00018c80ce2427e000340802a2503b628803c08005b3005640805408006170681a8800e083b73d0000448018080009501aa148138127f94002801c224002c057aac00b408ef1a100004c80182e3edc0070081ffc006c0800409019be480380bc63c0040080015d08002a508beb5002608034c901fa68809a0808eeb00059480d801e12c0068080217301e2cc810809f67402167f3808055208074ab002d4c804602eea800c2080078d00c4fc8004082d0a900033c80420852ec50000a8801e0800b2d4bfbdc8020a350ac0028080e323000294805a080092b02e6f8801402f7b000d0602d300020305e30001e08010790058348034080283f00170480420811e57002718801e028d4c00201d31ac0076082579b000360801e03c0fc000c08009ad0022ec8030ca66d4000c0ab234001e02c4480008080a0db0003888084,
  0x8000e309f46880480fe718002a208f740024080041b192a14805008004a900949482441ac51400ec2785f4002e30831000140804f3f0030988040080d2e900880880062ba73c00480801979000c548006080003508000b346a341003e080180702dadc800408078530048848006083cd8d0002d080140800161080016f00e58900ca0669fc001a0803c010037c08028257bb000a40800cb5001a98802e08001cf008f6481ec024b1c03720c00f0009e08003d106d81c8012993df0004016bb70007e02481c0014080057700df1c80060801f0f03b000806c01f4d800283f8aa8011408030a9012810821205a194000615ae8000ba680a74000c1081fc000608011d116c238805e6a12a4001e0801bef00da1080080805c4b00fe6080480806e03001ed0807e080f59500212c80be080062f01edc881460803119083ee48022080120d099fa8804208000ef043f7480540800bb7001aac82cc,
  0x80605f01acc4800e083ff5f0000d08040224730003c07558800060802fd102a9e48050082ea3300004c80f00804ac500181481f0046c1401fa0517e8001c0814a350002408032413fcc003408a907b00003c80de08091130001f88042463d1c0048083eb0300003c801408000b501839480400808e8d00048c802c09e654000608003b9029e888078039d1800b408000972261c0801ca96e78000641e0440192080007108001c90c92e900300800e2f0b314881a006e1e8005e0e2e84001e08013670d44c0801e080079d037a1c801a08045bb002290804c08002578fe78880140800eb1019af0803601b5ec00ba08023630cac1080c621a45400cc08004bd0507c480e418c9640348140b54008a0803ad50007a0808e080025f006dec80020801d9903d480803a43e8c4000c11447400120801393006450802a08021b30079ec8030058f5c003c6235a400620dd2600064,
  0x80032b00a0148026026d38008e0801a7b053ebc804e999e10004808000590d3a408014039f0800940238500002d86454001e0801979004b5080723a4b6400f408176810013d4803c8c1684009c0800ed510cb5480f60800f4d010ba881e808093f7000e4880160819ff700021c80a408099cd0028948102043d80015659794400b80800529012ce48014072dac00040800aa9274e2480420805b1f022530805c0800eed0e7658805e6b757c00180c762c002a14cc88001404d3500040ba6c900008d9af00017a10688c03b408658c10000d4802e0800c8900b7188014080914f000220804033816000ae08003cb004d4c804e0809535000348804ab8d5fc007c080b9a10001bc800c28000072ab82c800c7737fc00480802c7702e344801e8c5620002408124130018d88014391bb000280800025080004f08c461009808006fd003ef081b0032a700172,
  0x8014e30e32c880380810523000488802a02096c0010bb62fc010402ac1401a40cb60c01da08004ff44a590802a0833ebf0000a480300543ac00120800d8d61640880121edfe4000a080016700bfa080022fb304001606ac5000f6080c24d0004d4800204dbc00046151bfc003c358a04005008004277712e4805222de98013408005bf12e71081a208013df0010ec801a01c65800108e9d8800080e84f8002a23df5c00460802a9d049728805408263b9000120801808020b1018e1080ae054d2c01100800c8300174482223f679000c0127490008a0ee3cc000408000fb08001df0e39c501982e602c00423e502000c80801f8500e5d080640803599005418810802b00800304db818001e080127300ff3c8062081a0cb000908800c08009ef1efdc08018080e801000710801c0800e7100244880e608026590357f482760801da7017da08166,
  0x99cff100000c80260801c4b001ec8801201bcdc006a08029ab04fa70805602a1ac002836987c000c080993b001a4c80200830f1300007c807c01b564001a080074b00eb308010094e300098080184d03af0080760829e130000b4845808027ef03202480c4080019901425c80660800035094110800208005cf03d2dc830c0781c40006035ff8000c08004b10160d080520802f8305fff4810e080166d0da790803808008db30f0e0801658d1e400120b3df0000e1837e40024daa544009a0532080006080476f01c2548060b49fb400060808bff0005a08018048c900026080089f2a81bc801e3ce378000c08004a9080062b003d3100361d1a6c002a9148d0007604a94c00560800373678458801e048f8c006a08001a300a7588444b68ce0010e7bda34002a0416d0003803494000300802fb3000da0805a03a49c00160800095bb62008054,
  0x10eb14006608039a70006b88096281374003a0800bc31c30c88060080886700079880148af640001e03d42c00a008acccd0000848062080147100db80802a084475900018480360386c000220c207c001e0a73400008080069d005b90807008024430490b080b00800c070e54f082ee0801db7000a9c817e08bb4b1000078800cc8c700006e1802fc00a6081205b0002e880020b39d4017a0800d0100a3a080421c13fc001c027f5400020800463004ae0803c6c9d5800880c12780140042e78001613f584004208007c3008148802a0800dff626484800208003d7064f30805808004ff00582080bc080051503ffb880486b9e780018081fb5f0001a880580b2758010e5c832c01e80803a8701dca48070cb1354024639c66001f408020c300ac4880820bda4401800801e49085f14805c21c7e4001208b13f7000038801e08015430016f48004,
  0x802d7102126c809a08a001300001884b61ee154002c0804969026b7c805a080005331ac0080241c6fe8005a080232900f77c80100800fe903ab6c80140802e850009ac802e08000df1fb8a0801e08008832c07cc803e5ebe1804300b620800365b5a5c00320ebcd800609642c8001e082a991000074803a0800053066768806c08035e7008f70800e15f424000a080009d080011b025e01006208026530008248028080098910aea4802608a46a10000a080280b93700080042050002845870001d6c28174002a01e50000a00800a6101fa40808c081a9a1000cf8800c3a93700042200f54007c08002bd1196f4800642d1b8008608001fd08002dd01e45500762733f0017c02e4c802d42b88700030080253d000b708026080166d165c748036129448011e08033a300236480c209267800fa080307d01b18c815c08d62d300005480660995a0004e08489b50000cc8038,
  0x3e4554007208009ef1cf7d8801c08003476991b080200497b0001004e3900008481400005a08003b90071bc80060802fc306b8c0803a0800c110702848092080685d012308803c09793930000108034088a2ed0000788012089d84000e7246780064d4a3c0003c2b8f4801f40801c55000860831e30b1dc00040cb58c0038b15f440070082e96d0009cc802007f8ec001c08010e70101c4803804a9ec00540ba9cf3000004801c080032951e9c4803c0eaf24005c0bb624009c0802581000ebc80e8080057709117c80aa080006b0800161037e39000a080091d00e13c802c95936c002202ea58000e01e8e40012a47428043c04b030001e08032d1000c54801a08a12810000a08004080063d0043c8800621df2c001414846c000c080d591000cf4803a0805639004c68800e136f04006a080f6eb00070880360800617008d0c80182667b40050,
  0x8174d3002b2c8026080016f0800191014bd900060ccb22d00000480160813fff00069080a8323be0005408274c70000a88026080103d0438dc802ab2c598001601ccbc00e0082d9eb00007480603c1934001c08008590022d4804e2f7a38001273fbb400420808ce9009b10802608002ab007514820a27f8500198282b6000600de3e0055e83dd4c004c04cb2400b6607de00018b0b190001c627888005aa72f44003208a5f0b0000e0800a0801a7d00294c8042ab3438000c0800409ce44b08018080006102a000802c0800eb11233e88060080152901a43880040860fa7000060800c0895f80054082ffe3000060803c0ea1f800420800083082c44805c08085ff00028c81aa080276d04cb8881ec10d240001c24b598023697c0dc001e0801915112ee080581eae9000481561e0005410e4c800060804eaf0069cc8438027ec40038,
  0x826ab9000f0c80ae0840571000060804808000950cc5708056c2b6cc023208018e50c9b4081a0080254b060b0080361930cc00580801fa51522148012081546d0000c080500800d87006760801e08008f903007c80c09ead54001e087231900002880185b39780030480368002831fde80114027660053408070a500034880020800097076e1480340f31bc004a080044f00afe8803cb03a40000a080157d052cbc80660800095027f6081200801565089fa080028aed8c000a068da8002002f79800940801d3f035ca0802c0b72f8003043b388007e0ae6a40006080092b0df5a0809c08003ad00764880400ebd5800860825ef10001dc802a080015d91d4f880460801645170a0c80300bf424002004d0e400764885b0007a082773f000ba481c20802a8b043be881723794ac0044d7fe1c028c08009250526d480ae153ca800264ef93400ac,
  0x80017bd71d20800608c232300008480020801f9902c830803c08017c900dc2880f40801237000db082ba16c604005273e43800247ae7700032080dd57000a64801803cb0c011e115bc00032656c7400040804165007d0480068f4378004e02e68c006e33caf0008443d2a8021c0801aad0299f080e81f4c40007a0801f850051c481085b0984002e080078d0083a0805632783c0084080981500bec48028093e51700000c800608084f1001410801803c42000c60809bb7002c4c80ea1ad54001b21056a400e808042dd00bd248026080042508008270040c100c0081152d001f408004a6bc78003c08005570081c08024080033b461a18800808005c900f818803608006fd0096a4800a1d8758003024c408003008001bb0e7f788006046e6c0008a6dbc400785e7594033a082f980006080010102be3c812808009c70031c4800a06cc78013e,
  0x8002e30538d083e20800e576bb1dc825a08016a90ee298806c333c800030080025900e42080640e90e8007a02ebd4003c084efc000a08044ab010ae8801206bcc4010e080f82d0039a880123a737c000c0802ce3001eb4808ccc26e4003a02b650014c08b59d3000028801e0801aa70034e48022081246d004548804e0801e01025fa480300aac1c00aa060a18016211e8d400d217260004e6080393d0006c480220803b110005108012319f5c0048501fb4006c08048470011948012080204d07e240801a08007edd1c6cc80360800acf0d6760800408001f3043db8801e0ba7bc00620800c070097b8804608080c900846c805c081244b002ec4805a0803701047e60802a08084650067dc805e0800a93008f1080967d50bc01a608020ab0010b881f208060df00034480c4080025f00be74825233cdf8001408011e70075a080240801bd9002588800408678b9000090800e0801127000dc4800a,
  0x8003cb2cbea083ac08011ab00d8a880a408001f7018d0080600802a9700194080540816493002218803a0c09cc001407842400180f619c00120800599003d58802a080213503551c80060800dfd2c9908803a0800f1708630480060379f800420801b31007e548002081b13d0014c0803404177800144ae330003a0c79440030043b0c010e21264001043f8c9800e83695b806ce2b2cc4004c080011501278c803c08005fb55f9ec80440801a7d002384800a080015108001850118e1003c06b688000e130ec4001008007730106ec808608005f3027fa0804cb972b800140806c9100eae08010080001725e600804a2cfa44005e08005ad003db0800604785c00360664c8001407363000125f8d2c00661c1c200048c93850015a5a5fdc0098080050326dae4807e01cbd0002a0801a03000dac800408010c1002e148054201a74006e,
  0x7aa64400d008001fd0094a480060800aab07c968803c08028f701f9e0806608023f90008348012080016f021c30808608003cb0bb96480240804045002ca480340b2f5c008c0805243012d7c801c027ffc01940cafac008e080259f012ae082ba2bbe24012a6569b8006e0396ac001c09491bb00000c800e088314d000098801208018710bd0ec8016032bc800ce0ef0e4003c080009d08000b302a16d0022ceebc00218024d9001f8080159b0122e080464bdd34001e173bc80092257fa400220807163007050801e0801f99001974808a0802a730014a080200816e730000e08012080020b013d4480183ceef4000a08009fd003f18801802a0180078025db8003c0801cf903bbe0804808000c1080037301ee11026405260801b008001c93818b8800e07a1c40010217c8c000e0805fd5004730802e04e1140044022cb400e208000e9080023903280900200800e5706344880e4,
  0x23e2400128ef678046208083b9000e74808208004bd00519082420812f05000f04804c080586f00117c80080801639000ddc80ca080083f03eaf080303ba210002408d46ef000018800e0803c0100205c801e121370003a4cfa04003c080220301179c80080801c8b161f8c8052054c9000481d26e00030080096b1f5900800c0800cb31745b880060bfe2c00560802e93003530801e080085d0029e480c4080881b00819c828a8ee7480084092aba3000010802e080303b004ddc8024080422901806c80aa09cb46f000008807c0df86000480808eab0002d0808c08007550badd880120803ba500359c801045c6fc00305a4b0c00bc04865c01740f91c40268081b7610003248086080a280034865230001208028bd0aefb4800c08b19400320800b5d0014b08118649620000e08166a50003dc800a0800aed1131f0803c097f58d000018807461dad0013259b9c40234,
  0x415e4801940329c002200a9500000c77fb380006080085d02a3b48018128afc002c0807771005804800a35d840009c08003a108003a9016849026008006f7003f2881d2080474b00912c8042114060008ab6124c00260800107382840802808866d10000f0802c08000a3445fb8801e080358f00278c80040801e8f04b2f48036494118004e08010fd035a84804411da6c000405126400260801b55004f10803c56f2e8000c08020a100482081980f1090014202ceec0498689fdc00d808073bd00026480e608145df000100801c1384c80012032064003c097f2c00140800d21080aac801e052198001208006a1003cf4801e080017b011d98809a04a7b400984da6f4003608051890086a8802a08019970012ac80940803ebf0020dc8066080300d000690802c0803d7b00135880040800641003d50800c0825ef50000788018085b62d0001f881344e01400102,
  0x18f01c00280823ced000ef4802414f694000e031028004208e4a33000074809c02e1e4000c178a24006008001af0f64048022080067f2fa690800c0800bc30556088018086c64f0000a880425226540030b977d402d80802e37006a04806c021164010816897c033c2088d4001247c95000600801e6d00085080120b2844004c230c3400060628c80018080a5a7000a6880840800e2102ed10816841e1a0011c0800b51004828805ecfe97c001e132ab00078109d40002a080157f003a5c8002020c1800100823b930001f880180801ba70090a880300b7c78000c0800ab500ca208002080be8d007f0c806407620c001a56c7a000462e5b1c000e4793d8000408020ab001d7080b4080006db033e88006365b440030080122b1f554c800c080ebfd00039c800e085738001004225800780800a930041e88078,
  0x1a04c0008080c739000e3c8016151f9800060804e9500407480260803b8102dc70815a77b9bc0078049c2c01bc091b8df00002480b013ab8400100844eed00003c8032027dd0001808e9c000400802fed09fcc0803e06d2f400220373800080052780009c06888802582762d802980987a5300001880a203ebbc006808116e7001c4c802a0802cb7000500802219c944005a033288002608008c300197c80520841a7f0002b88044080975d000790803485bbb801320c204c008c080052706980c8028080075500be8c80120ae2e80162027774005604bea8004619419c000622ec900014282ed8002208009d9003d14806e080005305ebb88004142ce000441fa4c80126080ecc30002fc82f20d051801ecb400f002002b8610003408000490a34b880060801039491c7c802c080149f002d2c8054,
  0x8603230001248006080d9eb0002f8800c0802ea300142080340a3b4800089f8678009603ba140070080074b0fd4ac803808001995e7dec80a808fcbef00001c83e208024f5001c38800c08005771f74008012025c2c00660800139029cd0806c0394980020041f18000408100c10012908020b6bbb000d6258d7401ca103930002ab087e4009c0826b990000dc802815e94c032a08077030003c080123574d400320800a3900230880040813fb70035d080262558b400180800b2d4e73dc801c02b47c005c04d6e4003ccbf15c015008025e100beb4803630d9c0007c0800013543678807a08001d308517480461a86c8015208017cb005f2c811804ed5c00320800b1b001610802408006d9062348810c080263f054f908330228150001a0d74bc00280805d310262bc80780f66cc0026081638b000130802a080123700c704802e455a6000ae,
  0x80091d028d64800808001c1086984809a054b880038054da801b0b206b804c210ccb400be08000a7384bb880480804b13005d78800208019ed00186480220506a0005c080022d080029505bf19002208000d3080016f090b0500240800b3f8c652c80180861cc00180d9fd40038084b3530003f480120801105065f788042080157f00373480841c145c00280801693056694805452158c003c08010c9000e1c8006080092503b6a08008080565d000a10809a0815bbd0000fc8060095f6400b008018c1004bf483a61cdd90000c25b228006208000e508001f305ea15000a08004bd01d040804808007ed43ef9080625c5d6c00600803edb02a37c804608403c70000608062022c0c00821cb55800020800bfb01613c80722084f0005e0800e4b1b35c481e008091db01122c80920be8b0026e31e174004a5011a00028055dd0006e08003df07378c80280804d59006fe4802c114d640024,
  0x8c6f400da0275a80232759f54014408001e7c5f69483380806b87009ae48054116e84000608197690001288040080619d006c1880020815221002354809c080099b157cdc801608000f1054900802409596c1000018805a08000b508000fb02f5ed002c0841dd30000d48006238a60005e2c5b6c00f2122300009408001cf08002ef0151390006081cc7b00144c801a080098921eea88010024e28000e0ba67c00880806719003624808c0800eb700373c8300619b4c00160342d8015c086af000069997d40024080001d08002bd20565d00309cb67c011a62f4a8002c08003e50155b0804208006170be67c80c007672c00b46ab8440378080098f2421c4803408025bd1062cc80422b8438000c080be210013b0800c47d7f8003c3a2060003ca49f88002408560ff0002a0801a19bee4001c0806e3b0059f48002080326300f490801e08013f900400c8088124404000c,
  0x2d476400620800b290937a08024080041b35627880400fad8800024f5b7400280800e7d001d7c8008080034710a38480105e791c000c0804fb7030264806e233de00034095dcdf0000188024083d3000480c13e000860c41ba100000480cc03c5240034080245f00083480200801b251c64b4806408027770473ac8024040944007203b220013208004d50c3d44802c01db4c008a080059f032ff082d0080048108009c70032f103ea08001cd0ff004800a110e380030260a48007808216f70007f88084053370000808020fb01c160802a2aa84400480e5004005808000df017814807a08039af00785880220836b4700017480060724c8004208001d302ae7c807808049630004ec80187214ac001e0eb00800240800a9300fd20800c031a28003e080f6530023bc8018080690100641c802e0b1c00007418ebd8002208538150001bc805a6e39a000ba,
  0x800443021b0080060306f4005215dfb00018080d53100222080fe0801cb70235f48160628e3c00301642bc01d6085ff170000e8805470fbd0005a0801bbf005944807e08005657e8f0080400b448000140d4308002e0548dc001a0805585000db881cc9de69000180800b6f0b640083360800aa9155d2480b4080089b00882c800e0806943000770802808003351119c08014020b58003003cd2800ba1b98a4000408020b9015e04803008008a500201c8008072c8c002410b82400120806ff500e36080700802ce305d0008086091a6c002408ac5d3000034804008003fb003bac802c784b4c024c1426ac001e054100001c08212e700013880180803d21001f388062192ecc004617e5a80036080c27b00665481ca08018df22e5c8851c08001510136f0801c4d7cd8003e08014e30012ac80160d3350000c1abe480042406a640018,
  0x808e8d012e2c8006080b0b1001598801e0496ac0016c75330000c064ff8001a082fd49000124804208002ef004d2080040800059080024132f92900a4352930001c0800281046de8804802bd88028808011c30075a882f62ccc9c0052100006b7e8268805425fa40002408112910036d8806211fb64004008013c300215480120804b650110d0808008015c10bf030807c08012230a45f8811408023c50befb080249c1e48007e08001df022f74804a08013eb040f18804e027974002a0800bf5456c688030080079d497dc88030088f56d0000c8804008002650b01d880380200a80072b78d7c00f60800be902dde880fa0820683000654825a082400003014e7e00022080443b00350480120a20d8005a08acfaf000024820a389bb0003808003132de60080640800fb303abd88086056b4c027603e5400004081000300022880ae08006bb030a14800808004250199c4803ac008b8002c,
  0x9c2c7f00001c80361cc738003c9d2ad002084e86a0005008000e9014200806035f9c000280820699000750803ec7f2a40096474028030408007795424c081e8080e2ff000cd080468b22ac005a08121b10011d0806e08003cb00689c8004080022d03c48c8030d64754004e03db300068080bd9b00068080220804783029a9c8176d72550010e08020c00d0036894005408003ad00a9448072025638005008138c7000268805a0800b470174ec8024117a340006083410f0006e0806c0808e250007b8802a080dac900085c80580839d610001d482ee0805539001ae881aa03dfbc00f64140d80026080032b28d52480060803e57003ef08042080033500ccec80a801dadc002a0803821006fb880480360b8000a08b4640084201d74024c21afa4006e0801f9100df588012a0265c0030080204d000df4807232c660001208031d503d07c81ec,
  0x82f0110001e0803641ae940086080156500144880fc0800c91083d108160080368b0017d081aa08022db000b64809801af2c01a2050058011006b91801cc01a6d000680809d5b002ea080462eb21c003008dffc00084e5c14001208010a3006ac08010088e60000e080095500a6c4803c047ffc00ba08739090001a8802e779afc00bc0800d8711819c8004175b54000608099bf00f6f080023c067c00a80284a4007c082e7290004d4802a1d9010002c0800ae505bd98809602aefc00d60801aff001aa0808a08004cd0281f4806e0d70f0008217a00c008608018e500cce080d808048cd0007d0820201debc014416db5c020a08002a50167108008062a800018080083f0e83908010080483d006ed0805c1149c800ca08010030a25ac8056295ad8002eb3f424004e080006714e8c080200805f11000400801208abccb00002c8024,
  0x80007f08002a5025825006e0850755000298804cb5c11001bc0d2dc8003808080e700d31880040801a7d02a72080866e0aec000607d408004e066ebc0066080059f01a120803a35ebb400266d38a0003a097d0400a40cbabaf00000480760805777001158869c08065b900edc0800208112210012dc802208000b594cf688020258668000c2148e00010197880004821f570000ea95824000a0800d3f0129c0800e0801763001034805a3597d0002808006df080091d0025e10020080089f905ce0803024ac0000c40802149023778805a48f98400680800359031304809c08019c70bd22480b8349ddc023008003c700b29c802a09f128007c04c1a0003202383c00ba02a3280064153600001408033a301a3d8800cc131c0002401f3b80004080003d721710809201f33c000a15ff7800600801e4901ecd88146080014b01acfc8046,
  0xc3cb280024080005908003a1028711000679c3140036966a380246d1ca540080cfcfac016c0801f39002ba482880800d1f01449c80020800a7b00734080060800829023734804608006bb003b58807208071ad00044480060800b3f36cfa88014180910002411880800422b1024003605e058001c11ef2000620801aff0240f4805408a618700001c809008021d70022b48034080015101dd6c805052aa4400a00a80840008b951d4004802fc74000c0814a3500010c802a1be44000d80230500058080a88f0004208024080029330a998800e08d04c0060083704005a48a4c8003617549c00cc18082c00240806a2b0023cc857a04c8d800540898339000060814a080281307bb948042027c18007a0802069004e1c801208086b700037080180800a1f00694080040800be9047628801e0800aed077004803e08031c3066f80803a453fcc0024,
  0x10001252938808372996d8c022809b1b7300000c800814e064000604a710000408002bd00b598809e08021c101eba4803669bd800004081140b0002b8801a0501c400120806c2b0015208048454af000360da4140142083259d0005a080486f16500050080f60d000b50807008e7ed500003080f66d1dfc001e74e668001e11fd3c002c0802eb1014344801e159ff8009c0713e0004e136f24005208001e700b220804a054d7c00360817a0b00142080280423f000383e0fe00012045eb40486080008b036970832408001370566d8802808028db0006788060080003b0800065080fe9002a08000ef080056501cc5d0006080392f002838802056b058001e1aca3400127a36c80004164490002a0808a4900126c80241383b4002608060f500038880060ca9209000004804e49954000d80801b250503b081080a288000820196ec01c2,
  0x100161300319080600803ff1014dd08036029a4c007e081177d0010488064080023312d620804208012b90cc06c80ba0800239009a3880d2080010f08001370132cd000e3511e8009a046fa400aa0b236000a2080134f002a448076080042d16f9b0801808000e3044580800c08001bb12b92880060a4d6c00080801537000e3c80425243f8005408035b700052080184e8ad000c00800647020f50809440e2e800b4080094f010f20839e0804b6500a9fc82620800fd10031e081320805eaf001aac802408002511624d4812273b3b0000c03f03800425677f400181f9a2c00703b6b140006118ed8017c080b66f0008c0801808287290000d08004080cd25003288801a080394d001654804c1fb2c40048d9d8a4001a0800d8d00261880de080f17b00053c80160237900014080422f01386880162d0a2c00180807bef00dddc805c08010fd00b0a48022081de130003308104080013308001f3040e6900c4,
  0x88163d0000ac8028080005308000a705c58d001a23570800700802a4f0025c880564adfdc0022080030508740881aa0800949450fcc800c0805d5b00b5a48066a7d750007e12981c00b4785034002c0810e65002eb4802824771c001202e680004a0910f40018082986100025c800a0800db70118f8802c88169005985759a00068087cd650000d08006182d6400b208006070598208038096acc3000010803694198c001c08738bf00003c80088296f4007808060ad00121c8052602fe8002c04bbf0009c035638006c080e0530007c080f6289acc01980801d350068b4800a09363f30000308038728e6000040800b99746a78800c045f00000e134ce400280808c0b0031d4801e08001850113e88018207f48005005b988000a0806a4b00c204801208000430928b080f00802b55048b70820c08f51804960806e9500d11c800c51831c0002,
  0x80018d00aaac801810335c00c008007519f5e5c801806a23c00ae035cb8001e16806c01ee0807a4b000a908012825e2400223830e800320805a11001d6c801801a69c023e080024b096a3880da5ef54c005e08000df011838800e18d3ac008e2a3c30000245c63400160603c0003001c1a001c20800edb0086ac8008020c7400121f298800ca080055700567c800e080055d87762880900800b6f1553c88144080222501a11083a808012b9263d8080461260fc0006144168000e0804f67003134801602ec20000c0948a4b0000188030084be8003237d78c0016027ca800260803f59035d04803a7bc6a800920fb74c002408016e500f17c85160801b83000f40804608c5b1f000024802a080aa3500cea0804e080510d000354800c0800a1f7b69b4800e6b74f00046334fa4009008005e7709f5c809c08088910007ec8038,
  0x1114380132080034711187c858401da94001003bd9c008c62edfc0052100002fc2e020800cb45ce80002080023b08002bd05375d000a080006d023fd080083c3fe000480801b230269908006080119b09fe0c8028080100f18a9d4808c0805e13000f64801202e718000a19025400180803701001d1c80240800ce500b034807a0800cf10089a8840602f97c008408022850139448032d49c00006008017b90374c080dc08001cf0228488098096ef4d00002880042065b0006c169f080002830b7c006401a64c004a080033b01b9888010085011f00004881f40809f53002750809c7d5118004608008ef00b004802a0800059298728800608001d300e51480142a41d400f008017f50d004c805208036ad07ddc0809e42cf7401800a5bec012c44d35c03c608033470930a0801608005d501d2a48032084c7d5000050809a082e04b00080480120b9658001e12e0ac000c,
  0xb1c474032a0418b0001a2c73c4001e080831b00d6608030080010d080062f01c04100180800a8115cfb08060068350003408761800500804207001e2880cccd97b000d603bae4002a39963000aa0800313015d4c801c05b0140014108544002418001c004e077ab8002a080125f00182c804c667ac400c208060df000338816c0337500024090d4a9000018800e0827e8d00010c8048082f53100008c804608001a5110c1080540800223054c788114080aed100078083504cbce003e20800c5f001e6c80060800bc3038250802a32c0940012063b58000603567c00260800c6117f740804808011a734a4b0809ca2ef1800220803ebd01f53c801a08006552d9b0080820800989003624802a0819bb9000f188002080378d0023ec808a085c67d000070804205e64c0010080061143ee7c80240804d810022ec8032080007f030ac0804808003055e79b080c609e854023e,
  0x882a4018a080c98900114080020801afb00e254800c0804555010ce4803a0800aa942a3b080320800dab00161c8072d1ef28000a0973a0b000024801e080037108a678801a0872440034080015d05052c806608068690050d080242a325800b602b2bc003403725400d2ae6210001215e03401160253a00216021f1403000a1c8c00f002d25c00fc08003d100462480180801fff0039348004437e740030080144501a61c801208001d30dc560802c0a8affb000008805210fb54000608009eb134c288008080244d0207f880046cd44000e6027a94003c0909c4300001c8028080024b08006cd007a350006a2ab600018ae2d90001e48a434003c08009f5004584806c0802c81000dd4800e309b68000a9118d4000e0800c5f0bf9188010080947b000498803008520190001088024080017500a6b080960800c9d00489c8138049854013e08031b1000a3881aa,
  0x800e4b001a888032080183700b97480060801df5008168800a5622fc0002041b40003a0806227017dfc80d21000017773e08801a8e55fc005e080191b0096d8800e1cfde4001208000fb022358802a08008530156648046080018d012e28806e080115f00388c80660a0168f000010807c03dd580024083d87d000330808603831404780800e5d0469bc808a080383301e96080540841ce30002e8801402bc90006acd701c00784be8bc012204878801da07648400720a06479000010803c26de6800427ee89c001008012df029004800808003550873648048080062f00ff648022090937b00003080d208015c50777848008084f32700032c8076542a9000848c482800067e4fa401ce1838a0002a0887f4007e02aab00128086ea29000040813c01add801521e5a5c016c08043f10103d480662ed58000e6080211309834480a031173c0050,
  0x82ca370006f8801c08007d348333080500293f0000c08003f1005048800a160644002608004cd42b6a880160802c690008dc80360800bdd00af8080840801231037578809802727800608c2a38000a0eceec02e81a637c021c0800905019d0481ce08003370189f0800e08b970700007c80900801183225dfc8010030384004807e054003c54bf64002608126490000e08010080006108000c1094b0100a40803daf0006988048080201b00750880121710ac0136080bb2d000318812e0ff26c001820ea4400120801549012c58801c07aa30002608b3a55000094802e080089bab085880261d33ec00240fc6a400c00800337bef15480ae0b61caf0000088022994344011a271e6001fe0800cc701b42c84743427a4004408020c511c33c8010080034701869c80300800bc30bdf3c80246bb68c006802bf1c000a080144d00670881a61182a40024053d040016,
  0x62ae80016228a14002408007db0cf3cc8072080002b08000610e6ac100300800233043da0800e12d06c006a726870002c080399502d6c8800a0848c1d0001bc8074081374700256c801c12cbdc029604d64802f2102d740030080040700849c802406b334006805df7c00240a44a4001608000b50bac48801e08ea1c0018080102b0b190c8056080658d017e30811a0801093165c5c80760800a97951870804e08020b900bb5c819a01e5600136083311500054c801408032a7000554801e1ac810004c6ecb68003615f174000e08050ef0025f0803408014e70054a880300801f9701b97880f808007db06f338812003e768025008000df08002b3032a79006c08078dd007680805408009f71780c880063bd32400720e386801861c6b5400ce08000e501264080360800ab5007c1c800a08347450000c0802008087cb007880803a08070ed0005ac8032094948010024f0a801a0,
  0x89380b00007880a80800dbd2f524880060800e57393e9480060801f75003a20816808000d3060630803c364728012e080a11b00214480160800e7d0c5430801a9d2844000a080021d126b28804a080f0a30056e48010080010100e1b4800e086594d0002488004082470900009080782919c0000229b1d4003c124b5c000a08002c501dd3080860802db5000b0c80460800c5b02e638801a08000e50c7a24806408037d50049d48054854a0c00060845473000168803003baa80086246974004e0800ed51f30608028081c6c70000f0800807948000280bc850001e7136ac002408051710006e48030149c340060082784d00072c81040972c400100827587000f6c8816080b8670014b880065515a400140800e35030d04804e080009508000c1179a29000604afa4007608383a5000090808c06d3d8004e0f02bc009a0802cb30093d88006100003b1bf24c801e08003a105d0c0800c09ba480008,
  0x80568301206080120800071204a74811a080195b0744a880381705e8007208005151a454480184dc56c006437d454001e080021d08002ab03bac10036080033b0165b4807e0985c80038affcb8001c08017e905b05080a2af58c400140800d2b00be1c83e20806427000600805008008bf129520804c0800035080014b091f39004208016d30f3bc4802008004fd01207c801009eb2c000c080074b0107ac8078019794001208af0810000188018083f1eb0000d880922ef38400e2025aa0006e084e5b90001fc801c0804531000b9481b8084cac001e30d8e0002e084cb3d00006c80480aae74002c0810e8f004bbc800a04b88800240800287080057700a8c1002a082ba0900011480660e6d6000120e3d6c007804a91c0032d0b478013e566b0c004806301c05ac08009e301b91c801009d4f4004a02d7100022082637b00087c8006080139f0018c080500661a0004c,
  0x84bf8500004c802e029040002060000027dd2f2c102081dcf30011448118083e6b300003c803e5534b0004808006411d8dc0801c0800883221298807a17f80c005e1c71a800500815583000878804605e884003e0606d0003a08002ef080078d0062c5020a08012230061f8801808013ed0022c8801408002dd0117d08078082e48f00062080120807b9b005324801e080153d00610080a00261c00138082393b000390803808001e76bc7e080340800ffd3370088048080061109f6d882f4320a00019a759c5c000a08006791b2268800c08fd60010a38d58c000c085cc59000244803408001757e9ffc8008653e0c005e082d6b90000c08008080042d0b50308030080010f0868308012088465500001c800411c88c000c0800d2d0b5884800e081e9670002f0813008001330a06b0808008014cb07945081420800ae5015594814011ce04011a0801fbb015ff8807208c2fb9000044801e0801c73011cc8802a0800443072a9c8022,
  0xf38c4004e03f5e8003c080152b004ce08054080078b1e68b8808002ce88015c032c800070472ce0003208004a308007eb004f1d001c080292103ecc48014080059f07fea480221b36480018080074f0443e880240745200036082543500027c80240800b6f0110c480300800fbb0a3bb4800608008e9653400803205d5b400163c087000500805fe3005c30803a080061704ff448014022b94000a08065710025e0804208000f1080015b30d7c50036080096b26cbb0800ebbc66c001008000df08003cb0213b5002a0800259007da0800c403cf8001a080429d00310c80160801ee30332e88096058d0400265fc0f0020e08002a13d0ac480261ba83800eed73cdc00de080a24d00237080de086733300008480e62095a8003a0800a49bdb4e4821e33729801bc0800df3005300804008001c903af8080200cf64000220800b3f765b1c800eb485a00052072e7c002c0633140024,
  0x9638c40006ccfa380018952398000e080125f0049b4800c16fb34001808003b301973c8022080120d01e720802002e5e00004080009d026328801a08001df08003cb00ddcd001608000b508002b302d199004403f890006402bdb800368ac7ec002408000ad01c58481a4080116900666c80803ce4140112080534b006af883aa0801ec100094c83be428958002002e5680012080033d03eadc800c0b336c00400a14e400507ee72c001c1b548400020805d3d001f60802203f7bc002c1926140052807ba000080ff6700030085d32900005080cc04a9f8001008009ef00e448803c08007bb84dc808062080010f080014b0ddefd00401f440c005c0802c0f001b34804e080b22d006c68801c0800fa3173e508018080098f00e5808044073fa8001c6255c0007a09534f300002c80a20802fab0533a8824c080aced0001d0840e08005511848f4800a080017b39c9c08066,
  0x803865045c68801208004a30061cc801806352c001e0805fe7016088803a0812a990006cc8066080003d078918804e080039700b874802a03e56800bc483cd003cc080dbcb0004b880e8d96de800385b9c58000408060f50105308090051d50001e080008301de8c819461e31c016e0419f0002a14fdac00ac77b074001204f920006601d00400500800c5f001244802a081c1ef00196080042c6da80018699b88008a06c87c0048085d0f100024c801a0802d430044908150100000dcae670801e0806a69004424802808008e100360c80240205bc003e54116006f62e6894003a0cd2c0000608157450000e4804808004fd59f5ec804e38a1680006083238700045c8008080b7d10011a4802a1b43280088080002b08001372c37d9005c5ac5f0015009dd09700001080042d475800440a00a0004008002a500d0e08018065fd000f6,
  0x800bcb5ae1ec8018256f940042080210d0118d8806a0802011008acc80620802ff9002d108148bb968001620801aff027cfc82f60a400a3000010804c08023270034688018080029334f6c88050085a18010c0800841055230821c524fb800ea084a26f00015c80240c905400185f5404000e0800b930085f08004080566b0010388032084cd93000034802a0ce350005a02269c009c01f8ec0066720238001c08000530ad700802a080184301f08c80c01e222c002c351e44000a02334000180f67b0000804da80003c1928c800220801615002c7c80120800125080028302e1a100023049dc004008008510cc804850a0803d19000b8881fa026314012a08001617a844080bc08008bf0057588078080074f00efd8806c871e8000b808052a500ce70800c0800db70d9188800e04d2f4002a0f4ee8003a0784bc00180804a0300c054805a0807d63009ff08044,
  0x8007cf014a5480120287b8007a0805deb012f648010d926b400540a3ac3b00000c8038286ff4000408001510bf88c80960801fe7023aa8836cb55ea0014a080475d0004ec80ea1d1108037a1df6fc003002fac4002e02f74800200804f910052a8800ca61630001208028670646f4801807282c0024080015108004d500b8c500580800653022104800e05aa88000a084e10300009c802a51d6e0005002c80000600800029080023325c24100840801345040bb8802408786eb00011080160807603000474800208524510001c0801e7b42a4001208002d70d53e080121a833400040801ad50038c4802a080016f08001df034fe1005005e94000542f175800be08007550022a481e68d62d0015c26011801e2412c04006033511c000c0801fe1018ee480640332dc0042084370500045080020800095080012502d8fd000408000fb080017b034a35000e0800779122038807c056670001a,
  0x82e43300007080fa0806bbd00e82c808a0801183047b08800251565400580805c890003fc803c08004ff00ea24804482bf5c01ce2cefe80148823ed80002080a937001b1c801e08023350007a880640801693259e00802c0805bfd01bba8802408038d50056e08030a1b10000100810903000a20800624d95c0030080448f01cd1c802a080038f06a0e0808408006d94dea58801208002a10afdac809802f50c0048081a6630002848010080038b147e0480960800a6f0f44e880a238f55c00a2080082702496080e60384a4002e0801ead007f08829c044e00004008003fd00b28080660800b15022d04808c0e30fc034870264c0150080078b0075448016082d40f0000c08066080959f003fb4800e080179b004208807208213290002fc80280801ca3008fc4803c08002f50f8c0480060840003000120800c0801ddb058728801403c460001608060ad00045c80420878d000860803941003d94803001c00c0004,
  0x800f9538af30803803ec60001e2e3f24002a0800059080022d246191008202112c00141ce8d40012080179f000c80800a0800059029ff48026033560007c1085e8007408003df0d60c0800406bad800262db7ac005808004bd03c3cc806802a28c00120395a8006c88841000a00800e27104d308078034ec0018c080114504a1d881400b32a050000088274080035b0800511005f41029c0bc8b80034807ae0004408018ad0042b8803a08024290012e480240800bf51da57c802c080293f00076480b408000ad086af48010695874003803118c004e0814f3b00079080be0802e9d00135c803e01c8b8001201fd2c0016080c25d0006188008128de8005208024fb01feb4805a0800175071ac0800884601000a2080060d05ba54804e080017b01579083701307d0012208009236e951c80062057e000400800f0d4643a0800c080020927a6c8804e1cf2cc00fe,
  0x627a740488097ebbf00001c803c0b8b1c001e2677f000220800d3f001974804e028d7000140800b4700c7d8805a08006cdbea62c8022538cb0000e026be4005e818f28002064e81800460f291c00140806d730119d4805e08025cd01d6e8838054d2b8004e03eb04001c08025e10012fc80360800409098e0880140808bdb000ec080100cf12000124775c400380801d5308e924801208026590026d8800a0808eab0002c480960800101640278801a080a8a900029c81d28a6ed00288097d40001a0271240070080071f009e34805408010f127c864803808113e300015480fc08263e100007c800c031c24001c07bd8c002a080107b217f38806808000530679888046080019101848c805c047cfc003a08e410006e0d58fc004608004550dafb88092080069d0beed4803c07b31c00dc08043b505273481e605f2f8047c05eb700010,
  0x802195001e78802c022490001808280990000e08034080c0f1000168806c08259490001208078827c700014080064135e628800408009357b150084800800071080030510bc0100260801b9d0540a4800a08013d501bde08008151d50001c0801b25035328803624e13c002005dea4002e0853eeb0002d0806e080025f08258c84cc03648c001402067400360a99c4d0000088024080023b08004bd008301002208009f700240c803808015c10015348036080121d13eb2080e820a8d0002408007c30250f880ae0d8d140056080f60b00014083d2cdf61c0018090a821000034804e04c6d0000aba9474000e08235f3000160803a0809c5f000624806009ae9c0032039b7800220e86ec000601e678000c0803aeb000d2080b4080021d048378805c1a1500002e080bc3b007a7c807408000c50327f4846e081b8030000e0805208776290000b4800c0a57b2500000c80020806ca900182080460800df30046448090,
  0x801c8d028ce8803c0800c2502c210800acf564c003c10893c001208016af0018c080200800683077500804202957c01f2a4fc08003c0806a8d0176e080340809f2f00dbd8803c08001254716c080ae0813091000c54818c08039cd0056f4801eb2abb0006c08003770800481010b79025a0aaa14001208000a706952080100805b79000840802c08005511656f88070024d38003e08039bb01210c809c08009351c499c80660821c0b0004d881900206e801f2292a1c009205dce0001202e0fc00100423cc000e08028bb003f808070080582700dc2080682c779001ea081395100017480b616eef0001808014a1072aa080600802f5101586080ae100002508000651e00ed004202f44000180739d0006ac67f8c003c0fcf6c003608d98d3000018800e984f14004808008bd07970c80dcb9db4c044c08049ab01d45c809a080208900bcb880148dfe80001008002ef0b6760803c,
  0x117b0401b00d238403fe1ef568006c08001a302350080a00800d4f004740802608004090139cc80ca08001615555a080b6372584006a44aba00054080534701c42880f0096948009808000bf08001bb0a9149008a08003f500e8b48006026998006408000c7151e0080142b5d2800280807271001098803e08cadc01a208010730684d8806808006fd144c98806a039b04003e080047f0074188028080032b009ee8801e022344000803eb4c0004a718340096d498c8009e01d81c013608769000bc0803feb043f7884f03d06380056082a3c70001fc808e0801d4b017070800e080384700173c80040346440014028b940024083e7850004648018045e9c000608001df08002a504b7410004080023b7d149880660800fa701692c80c2a4a45800760800ed101c53c80b0080069d00296c804c0815ec500315c8012080022d026e2080600810edd00066081a608acdc0036,
  0x4b444001a0631e800be0803a6700fa44810a08023530be8e880160839949000354805027f91400640801df5057f24805601e548002a0802f4b007634800a08063ef0004b0808602f4ac00120800f3108cb60800c3c1da8004c0fa410002c08027e3000f08800a0947d6d00000c803c7af31c000e18c79000160800107080023b0a5ce500960801b4f00ac0883ec028d80021c0815f0b000268818437d4c0009206d3dc0052080003d080008342f8890050080c731000208803c08011470378208066080062b00e51c80169e5338006e0801c090010ac800a085185700019880541cfb30003c0800c310a27c8809608ca6c0024259c2c0062081c06f0000e0802e081112b0029c48018080138100bd54803c0355a4006ec2f6c0000c08000e90ea0c8802808005c90311e8803c039de0002c08008bd011db88034192c6000c60800821031c74801e081c8fd000ee880c27315e40010,
  0x28d0c00160802303000d388032026b6c007e0b5a780028b308380020636848000c02d920003c05eca8001008018df00b77880020495d4001c0801b05039c84801a08058a3000628804209ef8400300bc17c00a0081393f00347480aa082dd15000b60800c075ff8005263da3400240800517004134801a08060ad0006e8806c042910004801d18000120c172c001008015050037d480060889e5b000030807455f6b8000c0a1690002842b82000060800e1d01956c801484c56c00240436e40168b681d40054108e2c000c080043f00427c80760f370800aa08005b3143234800608c87800b40825a470008e0803a080026b2c613c8030430fbc005c08109990005848006021da8000c07b890003447bea803726b67840216083a0a90000a881d0999a18002406e650000a,
  0x1cb9900008208d0000a008128bf0000c0804e080028d007bfc8002080064d016420800a08034810268bc800608000a301a100804a1b6e8c00520f23b8001a20e34c0028080062b94ca64800c05714400660fbe2000180804f19017e50801e05a0cc000ec34fe80028c9505800d293be140032d8a48000160801edd01fee4803c23504400ae7dce80002008000bf0800445031c41001808e10250000108018080004f02d7608016080003505fdfc8014090cf33000014800461457400562b83380030080bbf9001d9880160800905050c1c801208001b7015fa8802a080220f006054805c0801727082e2c80101ba53c000208011ef211718808226db9401ca080006508001190eb8a101f008016bd013c808018989f7000560829a8900019480281a832c00260803f0d01674881183cac68057603c6cc002a0865d410001c880020800abd03d9048024081c4a500017c803c,
  0x80a9b100055c80ea0803d9d004dc8814a08ce0402860819247000408803672c3b40018080041b0800727003b650014043e8c003403fb9400080a0f7c00ba0622d8000a080095500d86c800238fae0001c128b980014080274d003ec0801808005110065f080f008016c300313080100805f110006f08002080006b301a748004080032927936c800604e7c8007814e03802d8085e09300006885020800d3f001914800204915000668742ac00300b6cbc003c2860c4001692e080002c224eb8001608000b3080013302f275005a0228a80066981b04001a0800e09001558801008001e7adcb3880080800097080013701901900ee080038b08004fd00882d002c1794440094080023900a0d4806c26c154001408003293c9344804008000950800137418fbd00361bb5b000485e59c000200800823a7c200802e08003052a1f2c801a0c64f0003c080ca01002d9886e83516a8000c,
  0xcdf200014080024b07a0d880480bb6e8005452dcc000600800617003e80806608018d91a2f9c805a08004e1007400803c0809e6f000998808a08210dd00008c804628d9580014373ac000760800cfb003a7480900806011001f8c800c082a4fd0000fc801408002e7076c4c80b2081233700051080020802a250013f4840e08a32f70000b0822e0801697000e748192072df0009c08017c9101ee880100800d2d003858806e051e0c001079a694006210ebf800642b7d30002a18ba3c005a085aba100016880aa524c5c000403747c004e075bd000803ddfb0001c0802f05001458803808ee751000038807608039a70214148020080064d006fec809a08008ef003198807e06c12c001208042430259c8803e0800b7b002d0480be08001a5a112d0806001e0f0000c080014b012a08848608325db0000b480e408009431a92a4803e08000df02d1188018080020b007bb880040806085004cb0801a,
  0x441fc002a08016ed09cc488012c3f6840002899b30002a2b349c003008011e70050b4800406717c000e08d0a410000388052080035b13c7348032080d4e30045b0834608225ad000174855a0801369026b7080523b4624009003819c006c4e7e0c002a03402000c80801cf3009070800a043bcc000e5aab20009a5a2b44001408113db0005ec805808017b9113a3c8018022974001a027790008a080f9370001248018aad4cc000c08100510005a4801e8ddbf800100802dc50351d88014c49eb0005208004250c35ac806c08000491b482480962aa968000283f4f4001008010b101409480d208018e500a560802c0818dcf00146880ee080179f27728480260c1820002a1fc994009aa02b58018e233b84014a043e0801de845bd403a20800397096258809038aac8001205f184000c12e7e40036,
  0x58b2400660292680120080030108004630199390008acec88007e223e740028096cc9100000c80085b2364016e080057701c15080ba0824ecf0004dc81d408008bf04756c84900297840012144210001a080da3f00073c8022080055700cc78802c1947a0006452c1b8000208ba361000074800a232500002459cce8004e0801faf026d2480ae0336c0002a081e143000774803c08405bb0001bc806c8402ac0014080541902c0a48012080017b0c46d0800401c5d80044421f4000420821fc100016c80340801d95000924813808025b100621c81c4080191b003a6c80ae080336b00c20081f8080067f00517084de108cb40002080015b4f8170801608024dd00b3f4800823cd14000a200000533cc008008080959f002950804c0800577007cf8807404925000463cfdd400020294e0000c080011908002f9031e39005808001390329e8800808003b3296dc880b80811380036,
  0xa84e0003056fdc0003e6dc2f40010080b37d0002948014080565f00d124801c080085d67c7ac86502fa0ac000a5adb30002c0805a1701be788004080033d0045f08042080194906db248072b9cf280012561abc00302b74fc00540803ab706636c80020ed0e80028cff61800780800f170019f8800612ca14003037a544001401cfe400180ae0640034080398b000b6480e44821fc00200813ee50016fc804e183a7800a63d93a4002c080008308002ab05365d01f0080006d0800191047de500b05dec6c00640985a8f00000c801a080a9430023c880dc08027e3003b1081b2080013313a2fc823e0ab8700156080001d08002a15f70e5003c021e94000e0809f77006f70809c0886851000028801c0804a0f0067e080060800fd90595d4806c080975b000594801472fcc4001208000c7080045d022ab100dc083f1910001688044190a300048088360009408000c10800175016849002a,
  0x6291c000c5f031c00500800d1304e6dc8052080072708b788801408011ab00bb60800a082ec5b000054801837308c0006308d90003804f7e001ec1b36380028092017f000018853c044140005845c63000321c7f8c005e556d70003206470c00c49afe84001e080191b03f9a8804832db28000c08008f93349e080240800277332b38802c2c578000280800d210251d08038080111500b2c0803a05712c00c8080d74500066480360802cb7070af0801c080025f0172c88096080136d028d34803c019f140002080e6ad0031f0802e0846c610001d480186ac794009c6bd63c00608f3a0c00740509ec0028080588d007ddc801e311e38000c0800bdd001b60803021ed000002080036d006c748010233fc4000c072b6400302a5fdc00324dcc000016085829700003c804e0800e5d01b1c8800c0800053030a208180,
  0x801b650f9ad0800408015c100229880260645140022c548e8003c319aa0003c080214f0022c880060806745000924804a0a9d98000601f5a40046201390000e168524001e6a68e800940800f0701f530812c0802e3f000d08842008019c702413882942559f00078b99e80002404570800144a02300012033e24003a0c68b8000808051e3003da8800618f1240006029770002a0862c3b0000a4800c0800e3b00179c80040800c950031bc80320812d25003b48800c0800d8703c0a0802808010b11f0950801e25c7040068542d44005e064f08001ea678ec00de0800083034170806e0800107080010d050ce50208080004f08000e953901d00360eda980446080c655000de480602b5e74004c0801c4b002ae4806e3c372800180801147005c68802e080151700254482063d3b200168091058b000010800408003cb1c50a880084dbe58000a,
  0x8028df0659dc800e08001c9080025f0144a10030080d50d000b8080160871d91000054806008145b70016448116026d880004244f2000028bc214000a128b3800248a8400011ccaf268008208014d527182481462f7628030a02fab4003e14ca0802a00825771000158801e02a704002a0fb3a80004080110b22afd08068097f00001e8dd8c400760800265134d18802a0820f75000cb4817a0801421003930801408535150000c8800408001b100dfe0805a0815f230004a480729d63c8002a08011c501818c800e080010106a68880e20801645053a0c810e0800c6d188c8881700723b802763f568c01c6740a60003808125470001108072080005302cffc801604a82000da0800fb3002014802a086b4470001e88024055730003a14db6400608f74bc00fe08006fd10d12080c43fca6800183dc2180056b171bc0006406cd00120,
  0x800b23001818804e04b0e400240800ce52b926c800608163f1000af8807e08001cd08001f303591d004e03f42000321ff0ac0036081000300083080340800e1d1bad88808c080035f342b908072080502901371480707b96fc03c8080e8510006348036080098f00b6b082880803631001900804e22b23c00060803235002a288028367308008c640570000a0803091014a6c805a0801a05095f288018080014b0a8e2880b4112110007402a6b8008808072d9005f288002080121f002c6c80ac08005d112a20c8006080c6970004b0804a14395400100801b37001284802c020a2c00ae080a289005638803c08040870134b08010020970036008001854fb030842e08034810006948022080023908003f5019291003e0800ef900f7ac803a36f1e0001a0817e87000254807808000c1021b6c807c08b286100002480200800c830032a4805e088d7af0000d8801e080128f0a9cd48002a9fad8001e7091440004081e4eb0003b48024,
  0x8008ad00880480361075a000d80800e8700415080b205a2f4007408085db0048a4803608000df0407d8802e080067f1fcc5c81946ce44400ba5509c001e60802e790008fc82640805b49000a948028080055d00435c801e08c0851000060801a040c3c000a02e0c80042080156705a4d480120800d3f012e708024082e5110000a880144e9a4000041732f8001405f8f0006008021590c97f0828e0800d8776583c80ca081bda900066081ca08001cd08003ad0227e5002a2f20780046080c02f000324801e08001c11e7830807e905e5c0002080017f02f3b081840802807000bb8801e079eb4002c08016e5003c4c802e3aab3800620b024c00220806ae700027080060800493230034830e08010690041c8803c24cf70005a889564002a02c78800700823f1b000d6880720801c2b00ca748050080097100307c80160800f7f03f13880fe6ba19403880813eef0010148006080146f2326e0803c,
  0x353b400666f3628001c080009d08001c1021361021208002330151fc802e04de20001a01fa2c001608002410141c08002080ef4500040c801008010910a02e4800e056980003a08004a9003ce48038080066502741c805a08012b51a81a8854a47bb2400382908e4004208003f10039a0816e3dbfbc00b80800c730192cc800815b1bc001c0907a4002a08072cd004cc880122cfde4000e08006d30247a8800608000fb08001bb01084d0022081165d0004c88008a2ee480096080496d01e5ec80760657c00002070b44003a0800de73beae8807a0805fa10079c481860b5f4370000088048080ea4d00218880221c26e40042080006b0c76b0809603cd44001218f2a00038080215b011410811808002d71c770082a0080006d08001611ac34100c6081249100278480ba03ec4001aa08000b3080029304bce5010408111a300017c800c083d705000304801008020a10391a4802a08003f116078880de08007092ef1dc8008,
  0x808c8f000210855a0800b7b034b048100080e18900410480447696cc0046080188f00400880421bc42c000204d4e0001ec69a1c00360821b090001788018112e280016110ea4000c159c54000c080010fa3bb94801ed4c19000080802a65002aa0801204fe5c00d20802897035db88052080038b1a57f4800208007e1004b1080820801db7001ac4800808261df0006ac80761014900032080025f0641cc807014570400f22a88a80102075e4401ae12dc3802063a177c00a00800133044bec80080800209080035901867d005208000a78dbb98812c1000107512bb080024ce74c006008002d700abdc80880800f9503ecdc8222080114730de78815c08003550258c080c0156e40001244be9c00600801bd9009da4800ed957c0000c226e88002ad3f96c001e0801fe70012f880660803c0d003d6480180806c3501a7c48010040c1402ee49b5a000fe,
  0x82c825000828802c080080f001ee0804c4f7b380402030b4c01e208001150b62008060080365902564080420813f990005cc804c0865e5b00003c8044126cdc0040080425300203480300802ba3000f3c80080a304c00d2462758028c08001390121b080080f2de00066a59d6c005208087c70125d0800c3ce7d800120f993c001e08000e9022788800802f3c8005a0942f69000014805408017e1260fbc839608738010000e082640a0b2800880800e6b0013388014082820001cba670800140815bd1000100804208043bd001244801c0808e7f00231c8042081f5850009c0805a082c35f00020480240f44c4001e91ebe80036367494002a132018000e036be4002e08004cf61a490806e069e9c0028080044300e31c80cc0804025011e14800e4681d0008808001150292e0809c4c3b78002c0956c1d00001081a208c13b10000248026080a6c90067c08148,
  0x801a2301bffc80185c4384002a080033d240c00801202febc000248791800280801d7b008898807808019b1003438803c080cb87001260808001af20000a042b04001e238b90001a08276f700005c8052080127308e788801e08002c5005f648054a6670400120802777015f30800c08d61800420800acf002724801408003fd003c64814e08013d502ddb08440025e7001a428d128004c515a30002408014b1002a1880120fe124004861926c00261482980124c535e00008703fd0006a022d040020153254001c8b8fcc00900857f4f0000cc802a08006792849d080128f08bc0002047e5800220810b55000cb4804215aaa000140a2478001c080c2210031808006080007f2e974c808c080365307004c804c05f4fc0044080ad05000dc48012080012506ae2880ac082750f0000c08002080a8c100101c807e080dd9b0006408004,
  0x80016727726c802631c22000460801307001b6c806e08007513c593880280da868001e080055712c8ac80d2a7cad8076408004fd014d8080126b15d400048e1b4400240800301010914807802d564004408030cb000b84802a4117c000300801aab06f2608052025d640018096bc1f00000c8038093b137000014800a084f28f000168812e080204700461c800a0814d71001668806c080004f080009d175d4100209a4900000a0800c25002a3c80200476b4001c10f6ec00260802ddf00c008802216ec6c003611125800900fed48001a3d5cf400400306fc00260801e0700db8880dc0800f4f004ce0800208085e100bbcc82a6082bec50007d08570080059300565080482e6d200022318d74000c0800737b970e4802a04fad0007a0800337143bac80d205b3b8009a07215c00500c0703500000480540803347069e448010117ffc001a2205680022,
  0xab394002a080247d01dad0801008000d30fe79080080800107b5e940810e0801bd901e0bc80060801b8301d10880420800ffb001a5480546c16c400540804d83000b8c802213f800036607f0140030080179b1a5d4c84045fbbec003c179c0c004895342c00160805e45000a98804e5ec8240014d00304000c133f4c0058ae11040014080191b11b354800a0bcbb000181b9ba0004a080059902608c80181ae01c004605d330005a08003df018cfc800808199070021d48028080004903519c80c808014b1016bac803c61a1ac001e0801d951a3fd8807c080036d033000800e0800b995b7f24800c191914000a0800f95008a48801408014a10acdf080460806d0d000b048018080326f04c1ac8080090544004e083345b0002f8800a0801b55007ddc800e0800cf10062f8804209badc00160801499000f488008161c78001802b7d800040800c770058b08072,
  0xd4e2c00203e70bc001c25aa6c0012bcd408001e01bc54000e1963700010080210d00105080420800bcb00de24805405666400020800ed101c480801e18d6fc002a08001eb009cd0801c08000ef08005150206e90008080166f000aa88024080f4af000860805a7e005c00062040e000284dd690002a08000d308004a301c04500240d4f04000626e5d800449bc0e0001c0804417006c488026081ffc10001b48046080085f00321080209e0570000c0803a1f000cc880520313a4000e080229f117c28806436bf7001c20358bc00ea080606500274880d20936d7d00002480065a22f806cc03f630005c86d5a800180e82c8001208003f50056bc80340801b3b0d628480083d448c000c0805ebb0005a4803608001e701b77880060a2c6400ee08002f5630a20801408003a90b3ca880120800083305aac800a073140002a08011c5012f548014,
  0x204f80004273c3000060805989009c0c800e0800175096088802a0801f1b13e044800401effc001e081b2a500039080028cb32400400802ecd0019ec806268d8d800420c824d300000480640801d4b0033e48002080181d004fd8800408051470023108008081ef8900008080060810e49000e3c800605fcd8001208001d372371c80482aae4400c4080091d1b10d4806e08001010800409030891036a07a874004a0807b550022b8804018a8d80060080443b03a69881c821ac38020c2b9c000042080121f00bda48012375068000aca7ea400c6080064111acd880aa0199c400900874ac001804b9440024294e3c003a39b208003c082ab03000360800808138eb0009b0801208002e7035a7c805208003e51a2728800e08009eb032224809c080064900238c800408002ef00983480aa080035f352a1882a4080008b01e2d080080a1b000654081c50d00122880900fb948003a,
  0x800ac11201e0801e080144509edb4800c01da9c00180815091000354800621f930000c048e88001ead793c001e04a280002a0805209000ccc80141bfdc4000a7c10d000440801da70086f8805ad839c400a2346d300178080006d0ccd80824605780401860363d800c0080006508006b903ca9902b8af48f8007a08499b1000094801cba3894000c0800665003bf4802699c758002a0840f9900055c80fa080006b08003b909eb2100482f1c90004a08018851c479480460800101080028100fdb1004808008150fe2e08018081331f0021f08008083f2b10003a0802a955c6c000a08e3a8300001880440816ae300035080c422a8c80032033e74001e0800a7b55b0e8800c61db90003008079ff00e1b080340c1cc80014080078d00208080cc080033b36434883e806343801f89d92d8031a080e131005ee4802a087520000a45948c0044080028d1740ec8006,
  0x8012792883d8800c03eb20000e7d5594001e3eb768000a08009233654e4804a530c6000480800b9b001450801608127c900024c8066908a48008c08044650029c0824a080007107ce0c83e008028d5008b0482fa0cf9080036080064d06f58480780810f030037fc8078080db8500011c80167bde0000121898ac000655e8100018080002b1ab86080b408017bf0027788036080398300066c800824011c00047c3c2c00123a407000242c2c3800380802ccf0273e8801c083a03300006080a209da86900000c80140947d4001c080031d74781c801a083328700054880041380c0006208b306900008c826a069c2804b0c6ddf800de22af740064910dac00120801e0b0013e0802408082bd009738804a0801ee30009bc82160806c67005638802a0809a7f00459480100801cf30223448048d50e3400324652b0000a085e42300009c803e01bb600040,
  0xf279800244772f000160805d5b009f54803218d0a001060801931000b34803208045ef012af08082024084006208069b3001a0880a00804ac300172880d8093228f000018830839f93800182412f801cc645f60012805dd10002e080665b0022ec812c083721d0003fc805a080022d10bdc88050035f480016080187d0093cc800c0366fc001a0800e09064730806c08014b100149880100e6f580042080013303f5ac800802bf4c00160c0cd8003e464cfc004c080199304b3548084080032919ad0c80260bc6f00004038868003208024d900077c807603c6180090080046900db18833e129a6402e008008dd2f187c80480a716c00b608003d7004a008036bbcc6c0016082aba5000258800806db68002408031c30147b08064080d9a9003ca8801a080045d00d17480ae1763c800a80af659100000880460b459400e6465c10004c,
  0x8026ef010f2c80020810c5b000b3080ca0cdaf4006c207d5c002008040db0136e4807e08582490001b880661b967402bc08199630000fc82403732fc03740800517004b2c80a21b40d8002e08308f300012c806212d408007004a268001e0781a4004e08242cb00072080b60806b570153748028178464000e0801b91025658800624a874000a08043a501f9c8800c08029d504a49080300802dc700f69080c208007e10e93fc801808002bda8e2dc80187f37cc013e08078dd006e508040080012508e0b08030597990001e182ae4001a08004090f620081b0044a2001da03a094009a08004bd003eb8809c0800f070c978080ae0800fad001bcc8162139aa002ea2f134400226d6d28006608e12ff0000248026045d90000c08001f3080026902e4f900360677bc01060800b5d0203a080e602056c002808000611023cc801e1eca08005c080003d0d1750800c,
  0x2eb294000208000c704ee80800a0ca04400084bf02c0078080035b156bbc800c080002b142e048028080009d02cf4c805008006831ae92480545cf7640006087e1ed0000508066022e44002808019ed02822480263f30b8001602f51400140ab274009c0880cef0000d4806a0ab1c8012008001d3053b6881160822df500085c80a208185ef0009c880060818b650001b4807c08021dd012e7c8002079d30002e085510500012c800c0836b65000054811a13c63803d20818b1d0025148050080064d022994804e08039bf00101880d20ae52400a0100006b16cac4804e0800d03006a0880141583000078034af0001008001c902d8d080502cb2100036080049d00a81c8250080c6650023dc803ec77fd800420889a9d000094800a1460d0002c0809deb0015e8809408007e10fc7b0801437d9080018080016702c64880220800b93006d2c806e988f5800060801591010cc4804c,
  0xdb59c000408026b3032e448032080026b091df08058080684d003f0081c4080c707009ab883480803d430022a8801c08f478900003080bc152c78001610bdd400320953d800160800a311cb0b4801a080010f14fcf8805405f02000180800a570051d080280814651000ae0802a08109c9000924801417deb4001e02f288001c0680d00018081556f000600805008001154d932083b80e2cb0003608008bf0077f48066080014b0800445038ce9008cc265a0001e091e4c900001480184eff9400040f3c5400180800469003f24801e0800c911a1b4080120d4b5c001e21c1e0001808008a529115081320800259007e54811cc5c65c0006080204d019028809a1b0e1c00c890889402ce0e2cc800020800be100c3c4801caee3c400263ede60006c1d27380048080316d000578847e0801b3102ad8c80c60824f5300009080780800ab5002340800c0801d2100caf88012,
  0x80089f002304805a02d1f8005a220d7c00240800185080071301389d0020188d8c002a0804ea1005fd8802e0cff24004a0a9be800160803a8701ffbc803008015bb001b0c80125a6d380048d742e8004837a95800720980f40060127b84001a159af0004620a9540116cf57080090080243d004f48837c0ba60004f2082aa570000b4804e080003d08000a313668100020803d7300314c801e0814899000140801c080410b003348802a0d500c000e4c5328005a0c29be90000048076080356507b5b8800832b88800040800241d8c7208042026f3400083b0314000c0bcf5c00160d132800320802395003ca4801c08004fd02ed4c800806e73400060800e59021770804ed4d814000c1251640042082e82b000a288034080b0ed0002708038080008b02114080aca0d68800360999cc0038080570701c80480180801597238a248060,
  0x80059500ad108006080050b327594804408224710010ac8010115ee400560808cb100023082a0080033d393c5080f0080136d38a3d0800c080a4b9009338800a02c76c004e73bc78009c0805aa9002010806e0808e7300043c80880803b8906795c8006066378000c0800aab04080080300800683009f60804808000d30800199024a5100d803e220003ea57f94003a080017b012870802a08000835bb42c804a021a8801fc08e7c85000030801a120f440010083be0d0001d4801809df35700000c802c06bd3400be08021c1146a4880b008015410e1a48805e32f01c001eb0622000141f3eb800942cf3d0003208001330402f4819e570e500276080041b34e074800a121b30009604c86c001e080a9d9002808801a081ec9b00033480040b59ec002408024cd0f003c803c08006a10025bc826c080091d00d444824c0853d070000d480220826f35000228806c2094000020080048b0c8cc0800a,
  0x800577007ec080e40800d2d0025f880020802221096224802a08a86ef00002080a03a146000142a132800d20b0c9c018a08006858bf080804a37282c01f6081f00017608001af0234f480d6543138009c0208b00018019b00001e143f6400300801181091c44803e020078002408003ad00a8a0804c684b2800380818829002008804808019cf0b0308805a08007db002f8c802e0803ff1024bb880382dd8e8002e080011b080013912d285009e58d4b001920801ce102c54c80ca08531ad0002e880f808001c103158881260816b0d0003bc80124077b802fa1debbc024c028ff4000608006070118c080180800347391330801c080336702b4588012486d14005a080079f8b7a00804807f350003c027a38001e6bd654004815872400ce080077300c13080340800a6100994880120801c190051248024080546b003ce4802c08018d905ad9c804848443c0022,
  0x3c05000760801343000c84806e24a618000c820e100054086e10d0000f881c805b01800780800c5b0073788192080493700d2c481ceb565c8010808004ff0352e881ce080078b0136dc80280800de701f2848032080022d08004c100da49001c2ae1f000181ea62000600800f5b572160800c3c9c18002a081780d00072c802a30f06000240d969800180801c4f000b28801808000ef03e6b88090134f88002608472d300035c803c2ad9c400220801ec500f8d08008080172700674080481ee1d0011408001990800409012ea902e802388800064352ec000a01b378005008003770800679007239002807717800e4080b213001ce081b08f77800044922d0800660800713024f2c806c02422c0034094ee400a451e224027008a36400100582fc00440802eeb000a0480160806a870007b080560615bc007008070910007a480ba080018d00bd908018,
  0x83942800f408003a118d05081dc02e13802be0800125026b9c829208002e3023508802c09070000460800101668004802443275c004a08005fb00d388803aa067ac000810001670a21548006082cd800100802e7907b5e88098080009708001f7029039000a1daedc00b4082d3490000cc801e33d20000a21b764400083ffacc0006242f60007e024dac00406f630c011a4adf30001203dd04001806167400ba288bb8001808008bd01abc8802008e58800120e784400d2080010f013db0832804b5a002460800a3908c40c813208ddedb00003080d201a8a400360882a990000608050ab6500004c080058105fd18808c080029580749080100800053d98570802608016c300cd24802a0a0189900001080be0a0f1eb00000c801e0808eab00097880260b39b400420a9a677000008806601bc4c005830378c00602fcc3400ce,
  0xa9d940000c01d1a8001e0f432c007a0802e0d03555882b208002e717eda4808a08000c5039980800c03e1c800460809aeb00c48c801223f1d800b6080d247000e3c8010080048101476c80e6458260001ec81194002808001fd05f6048048081830700174c80b608ed480022026d0c0084019d34001ec7fa1000721dbcec0018086780d00006c800608005d10b5d70804417e74801000800be901207880a40bcae00028080050b02b3b08042080708700dbfc80c00808fad0061bc806e5c73d00034032538000cda73f0042e080ae4f0018f480a60570a8000c0802a830185d080602fbef0001e0800f25004dc48006082c68004401cc6000309c3b00001e03abec007608006650bd4c88092036b74005a080023b080080f00880100180800ce300c890804008013070054f08030080e095000ff0808608004b1080050b003f150046080004908001a3073a5900e0,
  0x8000e501a19c80120804729000b708098080025f5d9e00804208013df114464801e08000ef08000fb056541000ad296b400de083319f000210801e0800679014a5480241930ec00920b4e259000008804c080179f000c30800c080130d028218851208ed6b900001480ac08012290011ac804e0800067080013319230100200803d9d0119c0801c09a0380018065d1800921b0a6c007802d9ec000a083d2830002d0804a1b667c00a05981dc00085a8f2c00421053b8002a41128400400801b9d0008dc800e08011d1078e688064080128f003e10800e08028ed02a9d480101f1a5400420600f000720be14c0060038de400bc08014a101352c80cad9f6e0013a080022308002a5007fc5003608003b901e5c0808a01cf34019c08007c3003744807808025e10015fc8056035c48000c08003a100dac080e408000c70e051883480800f470b7f08818045b8b8001087073800660802e5b002184801e,
  0x3f5c8005808018ad000d98803c01e4b000c05596b00014098258010008012730e443881fa2ad96c029808013ff01f9ec81763189e8013203528400600815db7000194800a08032b7007a4080300801bd9009a20802601b83c003c0800f2562965c8030318c34003408003a1005ab4805a0800aa9001c20800c1186f8007e360a5c00180800869076074808c81ce54000a0800d0f29a6f0804415b55801b00b4328015c0801b3b001090802209686e900000c80380801e4f015a7c801eb0c020004608017f512242481fe06c9a8029608246a10007c4826e080607902631080262e31fc00660809c4900e258801c080075553d240800616afc400020cc1f000180800dd301e080803c3f9d480006474c1c0034080abb9008c4c806008c9197000054802a080222b031380801e0237e4002a081f2a9000750807eb693f4000e08a7be10000988142,
  0xc3ae3900000480100800e5707a904807208003b90080a0803c0478c8000808161f900128880060a2a040018080047f01e19480101867ec00720800493015d9880b408017f30c5550803c081c745000378800808018c70042b8803a080277f01ad54803c08e59c00c2080df2b000248806c7ec160050a0801a7b09860c800a0b69b8001220a054001801ce9c006005c61c006601add800121baac4000c35037c002a06c7380048081c9ab00019880cc08003b374c46080200801619008020801c08016bd15fd688054034e00002408450f50000488042080011500fb64800808006f1002eb4800669725800280800761005d78801a182ec400408d927c005a080792b00042080480874b0003e080293f002b54802e37d9b80042081912d0009e480784259ac000e77c5a80036080b501007b04808e08007bb00bb2080360246cc000c08000c708001d30f24cd0002,
  0x81dcad0005788034188010002036ded000462db88c00ea7667d0004a02cd2c001c0800209d9b264803e4fb908000a2d70a4000c0801cb50f069c80440822d4100031c80580800407003ad480480804e7903360c84220809b930027b0800c40d27804920801c731ab334806064060c000a0805d17001da080780801ca5006e10801a080de3d0019ac801c0b085c0006460ae80042467cac00182945ac00962f6a7800141e1ab00016081e79700030c800867bf1c003cbbcb4c00ac0800f4f5f544c800208015490ce1a08034030948001a080616f012e4480940bcf1c00b46df73400360800067080022d11a1090012063a74001e3225a80018080d7cb005e98804408c770005a398f740124081000f00075c8650ade72400720800a8b011930801c01e76800a28cc61c00360420a8002c8484700066,
  0xfd9a4036c0803e2300c54c801408018a703a3e480423b7b30001808006fdbe0f608054061988001e229ae4032a0800c2f235fd880fc0802cb301d8d0803c,
]

theorem S0 : RSFrame.seg 52065124000000 52065124997326 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100510504114514515115401154511145554554555550155555145155114145154445155045545145145154515155551545115555145545545155555514145445055541155515155555555155541555145555145555545155145545154155155555555555145554545145555145155145145551555555141555555555545555545505145114555144555145155155555155545545555155155545555555145541545145555545555555155155555555555555555155555155555544545555455555555555555545555155155555555555555155555545145555155555155155555545555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065123991808 0x0 D0 7654 = true := by decide +kernel

theorem F : RSFrame.finOK 52065124000000 52065125000000 52065124997326 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100510504114514515115401154511145554554555550155555145155114145154445155045545145145154515155551545115555145545545155555514145445055541155515155555555155541555145555145555545155145545154155155555555555145554545145555145155145145551555555141555555555545555545505145114555144555145155155555155545545555155155545555555145541545145555545555555155155555555555555555155555155555544545555455555555555555545555155155555555555555155555545145555155555155155555545555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065124 * 1000000 ≤ n → n < 52065125 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065124000000 52065123991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065124 <= b) (hhi : b < 52065125) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065124 52065125 RSData.cov b hb hlo hhi
