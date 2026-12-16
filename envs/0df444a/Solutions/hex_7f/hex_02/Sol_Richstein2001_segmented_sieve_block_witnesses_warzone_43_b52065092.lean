-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065092
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:55.223649+00:00
-- url     : https://prove2.me/submissions/2fe5d43b-8a40-4fe8-b838-f883bb12468c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065092. Every even n in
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
  0x8349c008608025010abb608012082c4970002e4801e0800b47002a80801604dd24000c08762170000cc800801bdac008454c67c000a0cecd00060080a6510002d0809e46336c0052080428900069080fc0df698001a0800ac102062c804c080422901659c805608d400016c6e938801f485aa400220080029300bd0083061724ac001408017ff000c7c8006080364f0007408040029c400014118a18002803b5980002493eac007207baa000180804e370054708012105f7c001e0823e550007308078100007f1293a0803408027a7000858803c080029502fe80806208026c308c834801e080125f00a28080b208096d1002a84800203afe8008a084b10f0002fc801608a5e8001808000c12d1e1880e062e0880040080042d0109388014080223902c6c0804808004b1545b90800a08000e9011dcc807e0800059bec620800e08002a500e78c8010080033d0addcc9636,
  0x80119b00cef4803e9a547800100e58d800320800fad00a53480780b9b9cf000004800616f6280006c35d34001c87e19c003e1eb518007803027800b80802b4b0157f8803201bc2c00b25ccdf0024618012c032067c33c0018080aa170036f480280804c2d0082ec80563dffe800360811d31000b0c80280455f4003610b9300014080149f0a2dd8806408016e1028ce081dc67f05800a208000950b65e480a0080049d1561d4805c1ae90400580231cc004408004a9088154804c080368b01611c8050158c0c000403c66c000608015b50284e880720e0c9400180841f8100036c802a0804c0700af8080260ef77400b408004eb8e544c8088080619300a50c802a080413f02ce9880a80800c9d0059e8801e0800bfb0c2c64808c0690bc040008011270327fc81d6d3cd08000c027800009a080185500126c800208000a703f45880ee,
  0x8000e908001370957b5006615a0f8022a05365c01746caad400280800ceb2c453480b408001df01235480180953f4006eb8955802080804459013ab880240637e0002008051d3014020807008016f90033c08078080554f0012308050080001f163d30c010080946900e9708284237358001c468990008c15ad68000c2943e0001c08000d30bffe8801a126d2400a60800dbd59a7f880424e68940044081ce650000bc8438080586f02db3c800a0883f80002c7c43c001c08474f100009c813a025ac8003408012cd0153c08060080090543e9008036080141b014bec8054574e84009808011f501214c80700801c3d017a548042082643d00019880680800cb30b5b38803a02d83402be08049e7003948807802d288000206df3c001862bbac0016083052d00007880688a8848001215a31c008a080004f02e7c08142080010108007bb013bfd033608013c3023610807e,
  0x471868003c08024b502186080043df2a8014c0800d0102fcc08012084d5690000ac806c8950940090080263b000cec800a06bb5000b4082be89000228800e0b5c0400040a4b45500000c801e080493d008418801a083ae8b0000ac80280800551010ac48066080082902dac880c008006f100b868803e074674007e390f8005800b3280009c0816a800320d4d3400420802db3093b20810e06636401066b173800200b34441000008803c350180002ed97c7c00183976d4009cd48f1400182f030400322a2668000a09a89c00180802fab0163bc807208021970054008020b6f1400120107a800012d69e94000a080c42d00043880b4080002f08dae080260658b4005e340038005c19fc6000cc0829dcd00030880b494eb60002a8d59b4005ebb287000360810b5500036c803c03aeb40054,
  0x98671800c208360110003c48222af05e0017408001250f6ab880160816abf00048c802a080082301834880301cab98002a58c68c000608044c9008a48800c080001f080007f8c2e61003c080018d01642880480b9298005a0800133043dac8038080444b00a51480780801639006af48058083cead00006c804208b4cb50000308024023e38001271886c000208004b1252a6080e80800cf101fe908020332e90009404ab380002089195d00001c806008b0915000014808e08001f7017bf8800202cad400100801091001464800c080217d000abc809c67fe54001e0812f17000558803613439400061226a0003c08000c597edf880c008002f5d11438801808007550036a880300812d550002e8800c080102507d7008006080002f0891fcc054080821500386481c20801d5d042d9881e8035c3802f82df9a801b6080040700a4c480120801697086a78800e06a3cc002a080bff30008188012068b040006,
  0x800eb71411b88016080bde3001dc4805a08004cd05c9b8822408853d500002084565134e401b40bc79c00361643a000a47b59d80082bfb32c006c080175d00f3fc802c020ce400a60804969001f68802a08002f900555c800808012370197e4802a080af5d008c20800a080c5c30004bc800c0803b2d01c7c4805006cd9c002408023950999bc805208009d900e92880480803d1b007c988024bbcfb00002169aec017290ac3800b008429f700003880ea59de7400c60800b8d0014788058080a9b100046880487aa378000c0e62b0000c056aa800a46305f0008407190800480800f0b0016e880a6bf813400b04b3b540096080082900544085be080368f02d8748006080094f001838801c0801a21001200800c0a26480020798a58001c0800083080008b4d49f1001236eab400180d5c0c001e080249b016020800c080017b1e19088056080009d067a84803a,
  0x8003a100ebd080d008003050087f080a81b066000020f206c00b2080006b080013d786be9001408001373b1610802808001a50ad400806e083a5b30002ec80280800ae7024174802a080024b2f9b8080183a9290001a080931f00044c8036080080f00215080880800aab06bee080780800e27024db08032082449f00008c805e0801e4d004cb08008080005308000df28a0810028049ad00050080021d017f90801c01aec8008a4811940002111d4000ae019ebc000a080045500b3d0801a08057d10116d4801c0801c4f001674808615d7c800d00800eed1de9f882f60c35a13000004807e0833e6b00011081f001e0f001e8080075774bfa08112080595d01d3c4806e08b8e0008a0803eff005c6c808a056d080048049e5800220818e290000e480120800061c3090080660a7b14001808034810125dc8038080428904447c80040811aef0008dc807e045a5000185839e0005626a9f4001248b8d00024,
  0x15ee8c005a595a700008080005908000bf24a401002808002930800529015451001404724800ae080363700a954801e894a3000120810b130001e4801208006a30249c8807603dd0400061182f0000e080042d154aa4805a0801979000c20800a03df5c00a408162a900019480ee08005510dd388819e081c8830001d4803208009890153f8805a080026b0304c480d60891d804b00c9858007a0815a99001a54804e0806493002098806008007db0034d8801e08015f727353c805801ee64003219cf1800120800a8504e37c809414ebcc0050080035b00aed4806008007f7010bf4803608013df10f970800408214ff0001388008080011b731888803c0804fcf000a00800a0800a1f01953c80a4173074004c08009f505319c8026080060d00be4080240801345069e18804c16f260000c08272b90004c8801e1d73b40020145864001e08011a1376b10801e04ac6c040c1856dc005a130998041c,
  0x1c6008000208005ad056174801880d66400064e9268000a08008ad040d34804a080016108da00809a08034130740c480146ae8ec005a0f7cd0002466dc2800ba36995c003a0801d530b8a40806014970002a20c9c649000004803a0801433016698805408098bf0065a0803831213000b4084f9450003988388080204d02428880800800af1003088800c080a4b900c56080240806283002af8801808015cd070e38802e0808dcb00056480780855baf00030c803e0798a001480800059338f10801842cc600008c0cbb00058082a6d30009608014080103f004c1880480800b2d2001f8801c0487b000a2130ecc001208004b1207498804809b74800b4080116902f9d080c0083f76100009081586d4f6000220940731000024802407962c00960805a9d0005b880fe293c24008a05fd980034080015108001af01af71009e682fcc009a232740031e080014b08e1dc81e0,
  0x800b3f05446880ec0800053080009d35a4d101540800d87006798806e0898c2100006480940801ecb000b1c8002080001308000613e350100f4080a0c90015d8800803fc0800340800e2f00156080180ac470000e080177b002e9c801202db90008e087875100006c80c80802e0701063c808a08004cd0824b0809010f6f0000a0c4e54005408005bf26f2bc801e01d6b803d4137e30023208005db239e5c8002417b180012334bf4001e08000291fa7e8801608002d7080032900c36d005a6a3de800aa080365903b0e4803a08000e908006110281410020a34b00000c04c3a80046083f2350000e48042094458003c529c200152201e74002206a668001e0753e40026090eb2300005080be1b0f6c00020800115020dd0800c0811f87000388805a44a3ac003c08016db000a9c801c0803af301341c810208094010031b08234083bc80126057714034e080127318e0a0811c01e3580040,
  0x8001b700b400800e08c948b000044801c0803259086cac8042727218001408003d7011900800c0827cad0000c8803a6dd73c000e1b3f6800100738d800060800a75001adc80140ceaac028008000a3023a9c801403d04c0060080025903cb2c80e8086d4bd0001d480e672fc8000d808166370000b0805e07f26c000808001b160034c8034087529f0000848014081c73b00187c80c053002402ec082e64f000a5c81981f647c00203f09ec0030080032962375c80400802da9005664800e0464300034086a417000168803209241400280469ec0048080058100f324802a080864d000e70818e08019a304f694817808001e708c52c82720800755013cc0802208e422900006c80543bfcdc001a0801d410233e0800c369c28009a01bdbc00a41254d4003c0806b11009e3c80e2551f1000bc08128dd000bd8801c0800025080014b0b8561002c01e928001e913aa40082,
  0x8006a1092fc0803a43d2bc00120ba648000c08044bd0197d0800c027d3800ba01a8d4001808007cf64f56c819206a170024e1006cc001c0818cb900185480c6080009d0726f0817a080891b0002f48338082989d0005d4802414273c0052080025f0800269053e81002c036ea800461d63f400087949b4017a0800db7022cb8801e080027706cfd480be08015b50036608018080085f01e81080180800265034980801a080077361df84807c15b8a40038046a0c0036716c08004c082de6b00006080080800b4713a870804808006f70202c0803c01fa48002408024df00cf80801808dd021000010805a081631f0006c480d60236d0001a0804e4f0323cc80d60b7e70001e042f8401c808000c7080015b1246bd035a08007bb7af8b080de06627c033e08302bf000058805490ef5000422b6d5c006c080283f000a04803c0b76440078022f64000a61c818006c,
  0xba09c0002441148001e05707400120800b990a5358804209909ed00001c809a080013705f7c0805a08017f500c6b480c8a2647c02b8082019700043c83c052d15c0046b4630000f0080055d00fa208002080029317deb480640c885c000c08002336f894c803e1702c000c608079f300732480a64e2a48004808000a301abf880120bd5ac001808277cf00048c803e725ca8001e08021c70bf65480880801147097c5c801e032a00000e0820753000ddc81da080058f963850808808006fd4445a08032117e540060221974004609d8f0022a3ad7a40252b1d748035408004250cf35080160801813050b5c8032065ec00070080969d000360800608437f300003c803e0fd23800280800683cf577880020aeb5c0046080021d00fd68802681d714007e08010fd010bb080fa08001b7cb75f4803e1183c0005e0a4e8ff00000c80560800043232418800c,
  0x80a6c100775080528952fc000689bb60007a087b833000194802a08002650ce738813020800801d60800cb51f0cb481b00808e1f000d0c840608002411384e080200806ceb0003a0801004df40001801f6b00006080632f00141c8086aee588001c053ac0000e0800c7300254c801e02c4b8004e08742210000d4801c173874009608001370e28d88032030fac005203876000060385140056163fa8007ea36f9c0046080002f05bc20801408122110001b8822006e6e8041008001b184cde8804208040250010548016076248000808004a90199d880484cd0f800760802a970074048012080232f011868806606c62400c208018d9000f68803a08061f100098480020801b4701d9b0802e080467b000e4c80320800115080038b00ea11001c654d08009019ef1800140d8070008802df60007808008cb3e9d9080481582e00026080097727eb64807c,
  0x801aff00418480060800c2f00b09080900303100022037f44002c080017b00b7048084531a3c0234080ff9d005df481aa080f00100011083d0080085d00a23080260813b79003c0480221321e0000c03d0c8000849566800a0095a18014608025970006dc8016677640000208009f710b574800a0bfda800661383240032083beab0001a880ee9afe54007e05eb60003240a0bc002405b7740022519c90001e09b12dd00000c80a207341001da057ce4000e0804625008360802408160690017a8810220018c03d608000c10ab138804a0809185000274808408440d700015480540807735002524804c08003c772f5c4800201f2c8001c0a38900018080028d080058f00612100620807b71005dbc80c6080440b00c49080a20cd377d00000480480225a400fa08cdb5b00004880420816c63002ea4802008d3295000074801028a3c4003c080ddfb000324800e,
  0x4f9f58000a08c7c0d0000248050080ee19002ec48094180000dd2aa4c8012141e2800c00cc4c800800802a89001a688048080038f0180288028080030106991883d208012fd00189c80020802a6b01dcf080343e07180014080195b0081a0804208005bf150914805e01d9a0005635398c002884024c0032080f48b000140803a08000590be8e4801a0906b8004e14505402408334bc01fe0868e13000080805e0924e400120800c25001860803c08064f7004c6880962c3094005c08017b90085c4803008cd340018080062b01d6bc80640801693000a7480380800161032a8c8106080018d1191f0804808000b308002390356a103000800d1f00372082960240ec00402ccde40024080222500152480360800b230022808048343b90000c080055d06b35880081070480004080183b011c40804408090e90078f880120802bbd00125c808a04fc0000280800bfb114330807208018d9006ccc8098,
  0x556aa80048026548007c02f6d0000e03c0d4001e0800dfd0524088004080683b000270808a08022e5018b64806813451c0046080018d021d2080124e623400c6081876f000e10803e0ab6ac002a08003a14180a0804c107c28007a01d4dc006603cb48001e08008dd99887c801e0802ba50034f0802e3a148400485241fc010a1f1a5000f6050e3c01d222b000002c0800101020048802e0544d40084080316d000534804208016c300174080480805723002df08014074888012008017a50041688004083651d000240806e084400f0004cc80120803b71007e40803c080082900417881f802687802e80380c8001608000a30800241090025005408001250120cc80383736240004135e0400181627bc00180804289011cdc801208154b70027d8805a08011f500191481020800e7101290081103250a0006c0800c8302ac5881ba487d1c000e,
  0x80047f004ff4802a4d3fa800183766e80006021adc0028080383302316c802c08057050007048016080a3a5000168800e2b2a9c007202bcb800105047c800360802d0700c624801e0801433004590802c061358000c080011b08001fd0b38a1002226ab1c008c08009a90067048018224594015c196e8c0064071e44004a04ae0004ba071bd4048eb4d75000480224600028026370000c029cb800140800407030cd0801c08175e1000918803c10000253bc1608012080017572f09c806206de88001e0800f4d00c19480340dd784004408021fb0502cc802e0bd3f0001208025190107648002058538001c6c62d0007808152650002a0802a080006108001d30254350026021740001211411c005208006cd2bdb9880081935e8017208054df0221dc805a0800557022650800c0802717005ad880800803acd065e78823e080298300261c8482,
  0xce22b400540800407036d14800e0800869009f408004080004f08000ef298429005a0803229000c3c800215be00001e431fcc00640706a40008080655f0004ac803004afec00360802cb700e0e08006081794d000a3c805e08002e700a6c8804a08035a1038d94802a0453d0000c177fb800341080f000440b4ba4b000008829e08016eb0026f4804e0802231019b90835001aa70028256282c00a808000c73b534c8022080112d005c288032038c440006080014b080025f02d2c9000c084ce17000230801c08312c50007388068080786d0016e8808201c5e400320803b9f02b9a0806a080777100eff480720800679149508802a0a29b4001e3809e800263cd13c000608002b308003cb011cc100100cdce0014a08005115afe94801204a77803fc08085eb0001b0820a18546c02340525b40050080358f00083c80220e5b30003e11305c0006ccf4e8005a0627dc000c,
  0x327ec4003813aeac0522080006b19db408294080013d03db98803c0800313005ae0806c11c34800160c08f4004e098400002a08000b52b6f2c80120800167065f2880380800dd5057f6880b80801c5504ebb8800c0b931000441494380052266cdc0102081b6350004e080140814bf100311880160800bcf0304a4800608002950800409005a01000809a7ca7000010802a119cd4001c08435d90000e480062949780012137e4400080807f19001234804e05bdf8000a080077301578c80180cc264005a0462f00026086c3e90000dc803008015430041cc805a03ee70000a0affec00203dc2dc005a0801aad000f28802802866802640d69b0051e0803dc9000ee4801005109c0018080268300213c80ba08b7bf3000090803c130bd8001e16f764005c080097105db9c802808153fd000a14803681be6800800f3a18007602808c003c,
  0x2e05c00080b2264007c080061f00d5e4810891086c0078081b179001c14824808015c1000ea483c60803eff009d00805e08253790007ec801208034e100456080320815e390003d4808a080bde300027880e81800011990e5880180800fa7004fc8802c0800355033bb0800c0800d79004cb88004080b11f000ed08008088dc7d0000e0805a08020ff08f2fc804e0809bf9000af0800415f1380060771e88002c60c670004208013450045748036080a247003dc0810c080472f0015a8808c073b10004206d5440016055aa001ec0800257a28bc882d80801e2b009448800a08000ad08003a908ae95000e035338002e08002cf2923a4816240a11801040806593002200802808036b902d450801a08022e10047a4802a4b50d800a00800b470773e880440800599003b6080480801fb5047a7080580817f4b0010e080d2080038b004fec801408001cf05008c802a080433903e00080b40800ceb005908803a081515500030c8012080152929ca008006,
  0x801505031a6c80e21d60b80128111c3801f8c3be48002e0817e250000cc804202410800180801393012df88026081c6f700065c807e08004bd14770083300809e53000920805e080006b091254804a167bd0001616e42c01c804e5ac0048080226303054c80127c9b60005a08007c300bbbc80320966b8001802ee580022874674003e0801613001b08801e0803037002954808208168ad002c8880d408006ad225190819c0800aab00ac68817c05a940000608044d70424dc803a0800fe9062c40804a080050b1c8f748064082da7b0000cc829c080a22f0005b4808a3488f80028abf768001402dee0000c08006a100b33881da0800cc70115b480ba082f4bf0000a080dc0802b31003138809e0801607013fe4804608000971495e0800c0843de900007880080467d800822f17a4002a06d1a00020845f60000a0804ce7000444801e084d1d1000030806e08497a700047c8028,
  0x10cca800160801e95011e2c806c96d734002a07a670006c081833d000978820008006172b0e58803047601800100802cff0023e88030080783500028880141d8190025808057d30033a0806c0680d8000a021b4c002608548bf000088801808134270001e88010080022d0590b88054080011521ab3080420823f0b00008480020803d2106641880160800097080023b03789d00b408001e70dea2c81d60a199a300000882d60805c400103cfe34001205ab28004818ece8004208005c9464f4c80840800259080033502da2d0030081a7370015cc801e2659800030046560000608001cf01223480e608027550071d880101af38800080845697000268811a08014b13387f48004080013902becc8012080247f0074588024080cd9f000390803e0801d3508587c8180082538b00101c803a05aa800006091d1c004208000b535ed1080240c9978008c0800e09131050805224d0d4008c23aa6c003c,
  0xb5fd40174ce3ab4000e08002dd080034700f5f9001e0287ec0018085ed4029e4d46000026080010d08001e7096515008201f95000361b765c0024080b1650006cc8044113e1c0006557a98000a0b37b400120801ae300171080420802051002064800c0801b0501fb6c8576080438b000b88819eb90c340012080043f00a758805408573770002a080142153c800360edfec0024d22f3c00306e81d4000c08035bd00065c800a080e46d0021d8801e087b34001a08000bf022e98803008238870000e880166f6b340036080010f08004bd0165f1409c01a5680032080eb9d00097480d63afed8018e080312700257c801c080008b08000d31a63650050046ba400945dc50400382c438c01aa0800305028d9881da08946a500009481c80819a3b000334801808008270418cc801020b9bc00900615b40006081a957000258805408000a7080018512ccc1008608037d500103c8096,
  0x30f8c400da0800f1700226080302c7c4000162de934005c0800b9b0252bc800a0269880080080169f0024b8809408c44ed000060803e05e7cc003a2e005000920801f67000b1480e402a2bc012c08184510013b48576031d8000ae08059b100925c8010920b440008080044f0aa254800a080336b0527a08038080150b0223f0802e08025e10013ec8018080970d0103bc808601b818001619233c001e0a8cf000cc0800481027e88805408003cb01fe908018027c0000920800aed00221c804208009c708d178803a1ed074000208281690008e0808803b5b0005a1013dc000c08009eb00be4480120800869001c2081080822f0900057081580287600052bb18a400201b12c4001c0800f0d2cd42c8020085bf3f00028c80760800115215ef88050080089f0dc3e8839c080050946ab008024023578004608024b500c33c8062080a4d100669880342c7900002a,
  0x4f8e8007e08000e95dd694802a0811593000188806002af28003c0803aa50301408042080148d000b7480761d64f0046205e88400141a2bdc002808000df0800581014a55004a080003b16c000800c2980d800780449a8002a085e2c002808001df05720480c60800d2d0025f8820603f9d40054082748b00085480a608014713827b8803e080a10f001f0480126cb608006605a3d400180928baf00001c802808087a900f3e48030080189d000f0c807a0dfb68000608017c9096dfc801608000e967f050801e0800a7513a37c800819436c0076a8e838015e08001df1a260480b40af59400f41c39bc01fe08005d111259083780800061093c6080f03780c0006e081c30f001c0c800c912ab400527f8a6800563d04b4000a0df098000e0806e3b000b848004080097100309c805c08006fd59a6148066080008b08000c103154100300801393002da0801608001eb04353c80f0,
  0x4d5ec4008a08001674fd4b8800c083366500017080480805aef0009a0807e01c214000482d0f400081ae4e4000c06199c003a08009a310a340806e08021af0007dc80c0080095969e17c8012064e4000060803d1f022cc48004024bdc001a0821ed7000d78800601ac14001805b51c004008004fd0086dc8012080167505c328808c074680006c080100f0196a8807c09226bf000030801ed0830c001404eb8c02a408069c101b72c8072084df2f0000608008080814300ae10807808000ad1bc560801237ce3401ae0801bbf001ce081329f8c9400380800af1952964800c65dc5c00b2080025900d2f08108061d40007208001854034ac80980274fc005208003350269e880267ba19c0012080597500051880eac925e400be0800a610018a88008064258003405ead0007408001eb319108802a08003a9006874802808004a9064dac80e00800e8f01dcbc801e,
  0x804ccd03ad60801608040b701d40c806881f2b4003a070a10001408044530036b880a003a7e800141f2a6000d01253400002080a6b500082c8034080004708003730d8805001a08000df02e720815608011c300455c822244f99003660ddeac01e008006d301973c804608003710a990880660800883009f248066080003d0cde00802a03713400320801517057b78804c4184d0007808032a7000b40802c18c5c8002827cfd800140827bb3000650800a3e8d7c001e0211e00018080b31d001f50805a31eaa40018043e6c003e7b517000240800b47006388800c02bdf00066bf3f14000a242a3000d81c52a00102080132d03d47c82e819bc9c0030080092f0062ac806229243801360801aab008c34802a0803599047658807a02c4f4000c0808f3f000e54809c08016970a0424832e0286f800ea03de9c001808686cf00018c8014,
  0x800071023fdc81b004788c03265fe43000240809221005828808a080085303644c808a0801039034b2080344dad38000808004451373d880287d30e8005408002413ffc30800e081f2130004948048080091d22da44800c080cb53002074808e0800025287250809008000bf04a0d08098080011500e740804601ad9c001e0801733020aa8800e059dd4008a09b3680106080156511d3cc802c1000047cb7bb4805e5ad51800e60801a4d035a6481ba0805bc9000a3885ea0804a2301156480240828e3b00016480420801ae300e3f88034bc3e20003e080059f02017c80106fbae400186e0634003c0803263053c1c800e0800ad90374808042080833f014284800402124c000c08086e9013b3c80480aba93300000c804e080001d0a61d080180800065080063d06048100180f10b0000e08911e100002c8052080353b0347d0802c118d6800160bd63c0066080044508004bd005f41003e080fd6f002ffc804c080336700eb8c8026,
  0x8024b5007a0c8258080013772a594829201a40000e40800101073548805a094824002c0801543002254801002f25c007e08009f73015f0810a08fb9c013e05cc80006608088d3005294803601c588003a6ae9e4002a08000ad08003130ea48100180bfaf00002080224f06926c80160831241000060808408000a31eae7880740546500016080022d4cfa948024080047f194ab48068627874004804c424008a0d50b8000a081ad490007d48792078a50000208017f3004c3c801008128050002dc80200efd94002808028df000564802a1bc828002a08000831ef3cc803009709ff00000c803c08032b700eb44800201f7a8002e08003a902bd7c80120802a8300d6c8802408007f70a68f0800e09928400188695e4004605ac480044080006b0a5230817201e5dc00180806037000594803c359124002c0221ec00060807c81001c40802419d63800be,
  0x825c34000a0805cc9016f38806e08004cf04355c804e08003970e0e4080760801ee3017b74801801eda4004a723d3000040806b2301ea38801403d8e0004e140e9c002211a480001acba7b400dc08006fd05b5cc802a08240a1000540801a225d5400602d6034006c454cac002a0802c9f0022a08046080127300282c804e080422300dfc88134080001d08001d3be267101360849ab700021c8410b3598400120810c9f0007a0807806fd30005a080a9310035e483847bf5bc000408028070018b4800208b10c5000068803c0df2d000460801c8101a2a4801e056d7800c6080040f00429c800c0800fd30af8e4809e09bc9b30000088078b54828002e0800295124614800e08020110397a0801008017f503fd8080660806b3900201c803e09ec0d3000008803a0f1e3c00180800a1300162c806c690d14000c0804f8700f06c801e080017f17b368800608002ab2495dc8080197f9c0144,
  0xc83300007202314400660814099001a90803a080de4f00471c80500fe93c00343b4bc40126080059904d62882a807f4080028080043f077028803608013070836f4807a05f52800040a608000062388cc00e00801a21230a5c806a5470e0000e08333c0018102a9400ba324f2000420bdb1400120806ac90005088036078d9c0132a903d8019e4e8b84010201cb88001c08774ef0000908066085f4770001a480120803b110009c080600803e8100d380803c080023900ae4880120802851031b6c80120802d7108b740804a02ef9c01aa2aff08008e080158303c684835005e894002808072d90003fc817a0800ab5010cf880180366d8000cb433f00032080b6db0003c48004080102500603c801e09f108006002d6a800124359fc001a345dd00006bc4f74007e08339770003e882b004813800ce,
  0x80017b0393f480c43fcd74003eb65148001e0800067080023b06ab450108080109d00b9a480be080e2c1003150806e080984100cb44811423d37c00de34eb9000a616233c006008014e301b56480140800517002bf4803c3c5f2c001008005cb60abe480022868400012082fd4f00006480a20874d130000588016336c6c00084f60e4004c6969840018080905300048c807ed168f80096080006d080013323ffad00fe0800aed003e90833690c674002e04f5d8000c0804c1b003bd080f60802737002244804208277ed00036080180800269124230800c080003508001c10d8a69002c08010af001b408012080bcf300025c80ac0805db901b65480120807fed0022e08024d96848001a08016e1057284802e01afb8004e2dd02c025e080332f0030f08018080195b06c9c0803608272750000cc80020801bd10839b080644c54f80074080472f031e20800a0805399033324803c086deb300003c801408018a700634c8036,
  0x8038e1002e54802208078ad016dd0801208001a3319524805c04273c008a37d720001c0603d800786ac368002005d51800480e03380004080c51d000660809c28ccf8009c214170010408011e707122880dc4d8f50019a08002b329462c80b2abe5980006d03fd4004a08007130121a880040800fd92f16f0805c0196d8002408007db085bb08036080023300ade4801e0804e53001358804612c144015e0800fa70056c081c6080688700606c825849e12c000201b0800054025208000a080a5e90006e481080808bd900020480aa0809aeb00c6a080180e3810006aa8084c000e0800685009a4080165dc86400aa5b63c0004675279c009208039bb00c85080e40a02c80006080dcc7001094803a28cb18000c08000ad53391080560801b31161714801c08004a3003474801e024ed000ba08033410317948012080058f016458806e,
  0x7dbf40046080003b080005906cb110014080ea2f0001b8803402fc40004e0804111000a8c8014080089f00cb0c80b208863800e00800d3f0037b8816e7b5c9c000c080079d0025e4814418898403f008083e90081d4802e08002d72c7a208084080094f005c58802a080048109c9548002080116300374080463b7e34003c13794c00240800971003e9480e402427c0056081debd001580803a080a5a70007d48006531300003c0800f59004a28802c04bd90002e08006470070d4803608042430024a8800c0801387005bb0801a08007c300e524802808011fb013164803e08004ff053050806c6249b8019c08004e101f5c081d60a24e4002e081ea6f000138807a762fdc0034080f9a90002c480021677c800a60807957011db482060801d6300608082b608009070086948002c7eef000041f549800840804adb000f0081700b56a00004083d6af0001c8805a19389c000208123fb0002208006,
  0x84853900034880540803b71013710802654cb74002405009c0046094410001408000a3018c08806610412c005e409e00003c080010d1fe9a8800e0801bd70547c4800c0800815019ba4801e2fea68001c0c16e000c0080041b045060802a0807105000e34805a08002650800373005bf90044020f30005808016a90323a0801a55f7ec075608003472f0fc080840802b310064b8824c32b6a0003408011d70028f88042051f54000c08008050025148006081d4170001b0805a06441c002c0986bc00340804f750014948024080163d0d488c801e0834867000168802aa2ea0c006c082487b000a14800208021d7001828804208001c101f03c80046bc0f4001e0844f270001208014083792d000098801008003a116c5788096080305500062480a20801a050032288002270a3c008808085db0001d4801e080b22d003198800208111d300328c813008015c50039b48018309a5c00680800745264d4c806c,
  0x80004708000e508ece901c00981480248083de43000388803008035bd01a1b88060080a87d0005f88028114bb800020803d9700d19c801e0800e6b034238803008184a90001d880640800f2901cef080d40804fdb001fb883ae08000890684ec80a0329c340006039360001a3868040004082b11d000b1c800608012d10040c88030aad588008006b2880018089327700003880285fce38003209178c00760800107080015102e1b9000c01ce90006c36f828000c1ca2e001f23b474401a60800107937310800a61143c00420801139002c88805c088c60002e7db2b400a483f344000a0478f80030080016702b09880da95e324011a08002a50d8220841e080041900543c80740804b13001d9c805e08000e500fa80803606b46c00202fcc2c004e0dc0d80028137f580006080ac39002acc803286fd9800400801499061578801a08012b3040d8480a6,
  0x102748008203a16400900805245003aec80aa09320000ee09180ab00003c803e117b98007689b2b4001808002bd067cec80060801537006180800804da70001608007c92d15cc805a0800da352bcf084e208000e508005ab01fbbd00540804c5701c88c802208217f9000c60801e080094d0405e4805008012470a1984800406b28c000c634a6400a408005e700c0748046080236b00c690803208f3dcd00003480160800949009d80808c1066e8006c080f499000df081aa19aa740210248504001026c22c0042081f849000108800e08001253b7c448018742d9c0058030da40002019d180012b60a9400720800a6f00f1d0805e0802e01034f8c800c01cb9c0030080f60d00050481dc082fc0f0000ac809a6fae90029a7c83cc0072027558002a080004915bea480720800511004200802c080975100ff6880540833000046046cd4005a088cf1b0000c08014,
  0x80024b0077ec800403d56c006208013431095b8802e0804e350019bc804217fdd800420c6f840050080100f011a1c801c08004b122c794800608090e9001080801208005fb002874801e085782900006080241b8958002a42203400082ca64c007c08017ff003b34806008093f7003a74801806c2c4000c081a65f000dbc803208000a3080020b0be4f1005408059ed0019e881ba080078b002cc48020ae27a4022e08196bb001b58801e204644003a7c4aa8000608000b3064e6c80544279740054028cd4001208005950065b8800c080788b00021080240bdb58009603bc94002c080af7f002a5c8084080155f1b11a4858808004ff9b12fc80820800b65002c88800c08005152cc610801a08024df000cc480040801e9502322c803c08013ff1c095c800c0886b330000e4801808003c7060c6c801a08001a30800409010f610082080472f047f1c80184811dc002408c35d5000024801a080002508000b52fb5710148693d200014,
  0x24fec0010594b7c0048080013901683c804e09eb8ff00001880203c4358000c0456e0000c2867c8001e08065f300967c809408001c100e97c80242f8a7c000eac6000000c080006d08002e303a85900280f3be800680805e45001e8880e2093351300000c80e0274f04074805bc740050070414002a0802e9d002fc080b4175f7800604ac068001c0803b81000420802008917ef0000a08028080009508002e3035bb1006c38b48800c842afe8000c0800dff2f30f08028045600001202c514000608c92d100003080420800ab5950e5c8098055394003a03cbb800127689e4000e71ad78004eb0ac34002a08016bd0086f8800a08057c5006a74801e080177703ab788044080018d02bca08034036408001a27efcc00a60800c41002b0880620431cc069008004c701b82c801234fdf0002808002334b14a0807a08040b700197c806c,
  0x801fb50b42d080660807195000624804417fbc4001e080016f66b2a0806c0a6012b000008808e08021f500189c8216080007102c340804aac7aac00221920d80012081254b0019148026080059f02a338801e36f92c015605b6d000ac0420a803a2080067f004194804208002b308002f9012a51000208011470048bc803c0a1be40028554a2400260801ab105901880360800761383c9c803c9cbd3400420802363002c9080cc3cf238004208005ab0120a4802a080569b001180806c0820755000cb880d821e4f8006c080051105cc20802e0800e1d2432c4800208000f10c094080163facbc000c082998f000264802408001eb1b3744801e080032b05c6e8809628c5e4006208012af12cd18817e08154d900198c829c08029870005a480ba0e3ce0004c08c9880068cd7e280054b1f1f0002208011d104ded481dc1405f4026205c010000c08001b701fab880549393900026,
  0x80024b008280808a080410b0077c48036026a00003605cfc4010413c78c00d801bdfc04020823eeb0007a8837e05a704000402ab4c002408007b50c31bc8072080137b00e3e880020803e77001cfc804608010f3028cf8801e2ed4fc00080806a07000554801608001a51341608032400f4c00d60800de70016b0801804962000022aa1fc0018b428fc00a812b2ac00164a7cf0001a085f74d000064812402e8840026a56f68007033ca0800c8084ba25000188802e058bb4000c0685ec0126908ad80050067cd8004c080013303f480804e08067c000c0fb0f4006c03f9b400b60800137012f9880ee055494000c08066e30007bc822a080013d013e4080048065f8000208f564b000014801e08007c9009a88802a0800199080024b036d65003002b2640052080009508005a704f9e1012204b6dc005808069f7000744801e,
  0x60978001208036cd060f3c801e0e6fb8007496a400000aa34c3402346da25c0452019ca0001808008710719b0807c08011ab000fd8800c08025bd022e60801e1158cc006008000ef080031305ae4d004e4825c8000e080020900833c803003622c003408064db00a2fc80080800089035a348040359b2c002c08013d9000e848046336ed0000c24f3d8002a083985100005480060ca51800923c4784004c08027c500b07c802c08007790300f480d20817fdd00098080880805c0b0004b080c245733c01d4080494502ce2481d408009710056a482ec080535d0002ac81e20804955000a008004080273700d2a88044081304b0003b080060803b89003e14800608024bb009238807802aed800100809f05002058801208006c506249c804808016f7003d2c80440806b95013b7480d207f438004cc8cc700036dbf87c00420803b5300342080240803a630006188008081ae990002788004,
  0x1d95c8000c0e53b0004a0802e9700050c801801f724004e08000470b99b080301d52100126c58ea400120800a9905c440803a0a8e88700000c8114080206900e94c8036019ff8007401fd50005e4d26bc001e15f618003608022910059ac8060080245f008a6c8006030720006e0808dad00e24c800631d878000a08000532a22a48078469c2c003c08000830821f4800e0801a3f0089608096a4deb4004c0800e9521258c82ee0800059070800812c08003f1008a48800c0802da9026cd081e2b1df9c021a38b15801560833f83000264801a02c30800180802a83031b58805408025f906e420808e08001c110809c808c080410902ecac803a080490d0015d8801e0802f4b0005c48002468638000c3b46e0000c080004f08000ef0385a9000a06fa1400320806f4d00265080e4080116304f708803c0801d1b0227b0809c080055d1544f880c0080394100ae3881da352a5c002e,
  0x7be8000244080062f007e18812c2b70a00036081c0c002c1db5ec008202e6680036080398b004f4480066175200020080042d0245e0801e08001df0123f480120801d690773c080340800c7300bce8800c0800035061740805608cf5402e00346a40032856ff001daa1793401da0376280118a79f8800b608002a569f19c80109cc1ec0054100007118c5dc80560800c610a025880c60805197034784802e08046e50005708072080532300138c802c20c83c004ccca3d4003e0afdc00064080094d56cfe880300811fdd001e48805408008ad002d90817a07031401160800de50c2cb0802a07eeb4001c08001a545ae3c801a0800d210842f080100803cc7007ad0804e0805a290020c4800c02fea4001e08000e303a980804808000d308001010610b100140813b49001138818c08278e10000d0800a0800a6100f09c85b83f0d74000208042dd006788801e0dfb7c00b2,
  0x2dd54000c376d9c000c03a20401c001f464008a08023bf022db8807e99bcdc02d608000ef080025f016171003c4d9bf8002608177010000a4805e080091d393030801a147964004208000b509683880047cbb1000320800e2122063480360800bf5045e6080060802cad00981482c801a25c000204f40000820475d4003e07e8800004100002b08000c10c67090086081dcd50005fc80789810ec03540e6ca402b808002ab366d34808219a0a0004408492b500003880100ab0d800326e61ac0004ab5ea4001e0d0bf00054035ad8000c08035dd05fbb08012080035550e494804e0822147000a50808608011c300b1c4801c081b0a10000cc806205b74800040800047034980810a09f0740226080015d0b54a081c4ad1698002408004c102c7b0806a723ffc000615d65000ae08065210035f4800e08096cb00051880e208095b9001a34801a,
  0x800dff0033fc8006080431f00c0d8800e093c1c00640c1554001a5efc70002408003f50098f8802a27e9fc0006080179f005ae880480801b3701ec58801201d2c4002e02d138001e0211a400ec0862b1900008c81b0bddb94008208000ad0145e080a208000c7080019901a3dd00ce08020c5012200837873d2d001000800c2f27fd5080183e5f200056080195b016ebc809a0801a9301e300803c08000df02611880cc1084500020080157f000c10802408000b50334288034080058f06fc008006080015b182a84803c87654c0020081be2d00017c8012080115f026cf8802a29da9c001602179800f006d758010408000e94d5630800c0f0ec800243be61001127ebab4015007d334006208931af000038816c0ac59000f8035c0000780803d9102b750807808dd6000820804cf300119480020417c8000c08010a341cf00805e3afe240014,
  0x90566800a8223aa801604369980048080109100145880180a8588001eccec1c013830537c0036081172f0017a080140b62f7d00000880906d92e8009608004a31257f480ac4e843c0152080346d08533081a407a72801080808d9b002c0880ba080786d00fe148064080112d397a3480480808fe1000474801e08000f11457d0800e0227bc00a008017f5004794807208006df0028b0803e080001f08003c7135665408a0800061080017b0797810174525d78002204ed44004408072b300061480ba2c7cb80006080508300038c80b80800ec301c71c807208004633bede880440801733000f508052080afb7000fcc80320d94d8000c080205f09dab0803a02e2b4003c88f5fc00060614580054095048d000030815c0808b2100034883ba0805c1d020304807e080232f0019c8808608011ef19741483764d6430013eaae5b4000201f810008406c158004e02c68c001c,
  0x80961f0011648044080152501ff6c802e094dd00020080177b0207b0808408039af003b0881560802e5b04f61c806c2f383c00b408001cf240d1c81b40802be7008acc801a080043f0d95a0801ea677ac0022363de00038101090005408d6fdb00006880220a3c3d100000c805a0800fb33237308084080045d76f218820609dbc404300244bc0060080136903ec4c800c02b89c003c8dc3b4001e08056ff000d5080440800da32747c8800a080025f8413a4801e1ed63801160808f4500075481b4080a13500720c801a01d650005a08010390021ac800c145e8c004e05e588001614106c000c080f79d001f4480b0936b24008e2926c800740800059035960823a909154009a0408480026025d8c003a081dabb0016c88002080195114443481300800bcf0107f4801208000c50aef90802608030c702ad64801e08128d700075880360802e37001b64801008007e15a1f2c816a,
  0x8086630002208072080bee50001fc802a0800805009b088018364fb800240800a939fcdd08042080bff30001f4801c14574c002408493a500005480060800071056d608030080018d031980805a0800dc9085bfc8084080dc3f00594c8048080006530300c800808013670016e48018080289f0b746480e2080036d434c70806c08002690449e880143c27500088124020004e080033703083480c82906840198dc2fbc01b6250ee800ba195f4403be41a97800aa01aac4007808e7b9b00004480100800305024da4801804aa6c0008612fec00b23275a0002c98135800b20803d1b001a04802a0ed750000c49d0e800085e187800100800407080048b0058c9000c02bc5000680756e0009a036b7c007208337150001c880080814e2d0002a8800408843dd000030801e0805897029fc4805a08000b3362d00802c1a03c8002a1e6cd400040857e71000144803c,
  0x800e590021cc80500bf6cc004611cce800060801051040854808008056170008e48010080042d00edcc815e1105c002ca1ed6340088061df401f4080166f00de2c842a08507fb0002a080060800b0300e1b4802a080028707020080262088ac00480273f4000c04e94c007822f06400100dfb24000c080ac7f00062480060a73e8004208001990610d48068080032b0069748010074064000808044510344d4803a080143b032be08066080028d00eebc801a080009d044ae0808e08026cb001d4c806e0809497003728803a0c0a5c003c08209dd0005ac8020080154305d8cc80b81800017159c3c8300080002b080011506144d00021d6368046e08921b9000034800a034ba8000c080009d0800305019141003c0800061114a68800c354450000645efc400a40801f990a725480a00800fbb19edd4803e0804a57001820808a1c7bfc00060808dc50005808046025344005c02d6a4004e,
  0x80095f00636c80060801543002358804a1f6bec01b40252cc016e080215b05c490826608005bf002a3480280800fd10030b48032081081700013080640b4468009e075a9c01560803cdf0268c0818c51e66800040800f25098520806884b83000240f72f80004880c80000c0800241030048800208060e90074ec804201e3a000d6080ec510000fc801e543168009608029e900b4fc80060800d851f1040800c08014750074b88008a33f58002208001f3080025700887500260804897000398842c08011ef03343080407cc53000080800d4f0042e08382046fbc0014080265300212c81cc04619400c808007b507b3ec8034084e29500003c8008066bec00a608017331752a880121e76ec0032080015d00ff808010080739f0076e0802a0801357253104801e4c3830001808000bf50b020801406d078003c08001611ba000805808149c5000150806608aec7f0000248014ca8be40004,
  0x8101a5000200800608023270008d48016080abfb003e2880145e65e0004e2da49c004608136c9000258809086641800080814363000518805808003b31bac38803e3e0c3c002808021a1009cfc808c04e5e40084080cc8b0019c4803a37f878000c0f17a0004a0800ab50034648088080025703198c804208005170575588104080082300325086a208014b107e1fc8042069b9800d0080023309a0c8801207083c0098080121d01658c800a0227a00066080929900078c801e08002ef52b8288036080016188473c800e08002ab0130f0801c08000d3255cd880120802afb001d04802a084de5d0001e0802a06cdec001e080089b001ad0805a08019310106ec80300dfaac001e0800c0b48120080200442c0003a102714002001f1d40028080015b8ed694803e90ee40001c44a1f800960818e9b001f44808009e444003a08009ad00382880541e9b4000d8265fb0001e,
  0x9b409c00e00eb1d40006080177703e968802a8796f4008208002816ad4908092080bd59001c64824a08f44a100001881aa080039701b4a480082a9fdc002a08023d50097408046081bfa10006cc80440ca98b1000004802a08042890377a8838408023a7003d9080224e56dc005a7a36e800f80472280030081808005807e0d8003c081b9fd0002a080741085c8000a08001a50176648012080013d174540804e080028311efa480146006bc000a0800a750e23388036081491700036c800e18ec2000360800c950e086480ac08002650275ac80fe0800509051560806a0803853021474804a20378800601cf948002806ba7802340e2bc0001808000bf06f0f08084080b26d000468801e08007cf00ad64802602e28000060bfbb3d000004807c0a9c43d00000c803e080215f01df00845a0803a5b0023348048080962f00047480500ac634001e080035b080057700d2a100940801d35044ec881dc,
  0x3da56800440805da300161081da0beb3402c81525bc005608002ab0800449007121008a0807d8f0115b4800a03ae480048080015d080025900ff79000c2b76d0004808001d3080020b02b2c1001e08008f50238a4801408044d703d1a4812005e6cc0316080011b01b4b080064ebd5400600693cc00420221a0003c0802285021b8880148d0b8000583033f00036080694f015894800808508ab00026c803a08000a308002f9039961002c080024b020618802808003f1005748806e0800a9f0e5ad4811a081fc6300018880d808012c111681880d00245e8018602d54c000269b798003a0800683008e2c8066080067f0254b8802008062db000818802e21c89401dc2490bc007e029428023208003f5039a2c817022674400306e60e4001e0800259206cf8801003c6d80054080035b0e7ed0802401e64800060802f1101110c804a0859d95000058803a2a0e34001a0800257080041b01c1010016,
  0xda8fbc0038080518f0004dc8054080035f012604806605c7b0008208005fb002e2c801838d1d400088084740034080092b0f8c34806c08007e1013c14803c2ac30c00980404bc0186132f8804ec080649301d480807c035da8008408000bf3eaa80804408081c700182880f00802ae3003628805208001f3011904803e08004d500c62880160822fbb0004bc80421f2f48004408008db186040801008014d50031e0801e0860e83000084801a080728f000230803635dc8c00100800f43006dec80180800b93001fec80061ec378000832d42800341a379000c008e140d000030802a189f6c00600801837000ec4801408271fd0002448036020bd80028096c4290000188018044e980006080744100caa48030d3410c0042080c06500013880541aff700066080062f00243c804a1000013080004312d151000a081054300051c80f608003f517c49080540804e0b028368801e4865c4002a,
  0x1c69f0011e0800b9b02369480a808d2c4008c08029c300f11c80120810523000118803408000610273c08006ad652c008608008bf004f48801c2c0f10001e351c540224311f2c008208a7afb000018803e0808f650066bc8142038058001e04e6fc02a008102710026f480320805cbf00275880222050a40056073058001c1580a000200800b2d036220809c08071d100d9588054730f40006c09f508001c113550005405f95800f0039318018009069eb000048802c080251302c7508076081ae0300038480085de714002a022600003c093e1800180358a8004e18280c0034290934029a0803b390014a0824e080221b035c14823208000592db8e0801401d15800160800071042a148026080bc830068808024d81888005e080067f1eb2ec803e043000006008001011c7140806c083f43100026880661205d40094,
  0x808d710002e483de0803a5b003ea880640800aab004a108014080468d006dd880545be220000a0800295054d14800608001fd016800802a0802875008544803c08032cb09501c805651f4d80034898e60005a080016109e4e48018080286701335c808a0805f1100184880060800b5700179480240d6fbc008a08003cb006fc080380a5f411000010805408068d70027c88024b324200066080060700323c801e08127bb0002a88036232ffc02100bc9109000004815008004fd006c1c801608024af048300801808016a903a0b080240c4158000c0408900042bd5b5c0084080c221000dd480260838ef10002688052080021d17b2cc80e00800b23125a44802208502a50002708078080072721c300801e4816140092cfb120037608028f7000b04804808139910001bc8014080d2b3000bfc804e031420000c62792800dc080155f01f7d080b608043c70043f480dc08055b100516c80c6080240b0274e0800629418c0032,
  0x25598000a080409100455480180f7254002408055c9003bf4801ec688200078a8df50004e01d19c0044080155f04888c801e07459000720800dc924147480586bf8a4001a1f2bf8000a080103d00ff9c807eb99298000e4f1bfc0004098dd6b00000c800c2ace4c00266f9610004e4865d400660811a73003178816092161800380801fd30badd8816008000890800419036eb9000608002ab00d86c864a14c5d80016081698d001554802a08003e55eccc880c604266c0054495144002408001b702e824804e0800c2f0101a08036080485b000da480023058d000062197c4002a12c310002a080a76b00030480180805297000fec800608001cf2c66808006026bc400a8a053c40034082c75f0001a480fe04a6c0013eba96bc001608a852100001880060800445100fa4800e01c03000640800f0b1ad4f8812604ab5c02b4,
  0x8003350393b080480675e0001e070064004c08290230000b48020127da4006008000c707ec1481aa07b5d8019808024f504a1988132081635b0001fc80967e4718011899e74800060800425005184800880e504005a0976d8001c0800fa12e6080803601ac940122116e1002fe080075711dce48002323d10001c031a88001212972c004241b1700008080402b04dfe0806a08003d10086dc80c008000952a876c80aa400cb8004e08005a700e0bc8034087b46100003c80a2151590001e08001c908003f100e0dd001e0817ce70000a88042162fe4000608024670c2118806e08005ab5b2b6c80364e23e000461d11ec002001c00c00b2c0f8d0002c080283f015c08802a597a8400a8390124019208003fb490b5080cc2784c801e40800f95007110843a080041901e5d4804014c82c00669b5f50004808003c7012ba0805c,
  0x800b7b5d195c80440803b39003e8480700453e4000c080119b01b6e4807808003b300f4bc801a55faa801ce080060d002864816208000e928b988802e0e2cd400200800dbd002ac4804c92607c000c05ffdc0036081070f000390811444653800860800ae7011ad481f206d868000c039160009c0801e89000c088076531b040054080490d001ac48006080732b0156d8803e04b1040030025edc01124f9a28006c0fa9b0005a64cb0c001201ea68007ad6054c00e848c15c0006202ff80054080bdb30022e0810e3ac50c029a17fcd0001e080480b000c0c8006057f18006808104ed0057c880ae2e6384006c05b61c023827104400fc0802e2500bff48012047988000e080529300456480060802597000bf0802e080018d00bea4800608000c708000fb4151b9001408065ad020bc0800c243aa8002408026ad009be08018,
  0xb1cec0154101634013808005c90ef58c80027610f0001e08057b5005e5480063386780016085e45300009c8026437650005e030f6c00080800c733644848094080812f0016448002080b01b0032f8800c083c8270002e08030034dc00010081c30f00012080320a97840004169a9400089bc314003a080099bc2733080020bd6dc00280801acf0afa64810e13d1c00122080ebfd001324800a077088008c0800035278b7080340c2d4800bc0a069003ac080013d08002230b7f4902a60801c2b0034a4812e080850900023080482212a00042080aa3b0002a480045847cc000c080015d080058f00e55d001208001b117b2d880026b15ec0012026450005845d440001802e470000e3f0ba4001806d294002a0381b0004667d88c000806bac400a80800067080008b4aa22d00840a2eb4012a0800115080026503ff4900a80800607779ce88066,
  0x804d27000b1c806632de4000c62e4b440008088147b000104801c0801c4b000ffc802a12d8d8000833a088000408002390072008026080673f003cdc8022b4e7f0004e080442301292480124e4170006c080fe0300031880180aad18004208030cb01995c803e2968280072080082700e75c80400820ec900039c833e09ce1af00000881da01a50c004608200470007688038080e0710071c8802a6494fc01260800dcd077fc880100ff8e800300ab438000208020fb00cf94803a146280003836d8b000040e0a7800060802c4100dca48038080a729003b24809ac530e80030080156707174880c63294fc001e08003df13f0b08014092d0510000288004080017500f6008012080062b906f0c801a01c76800340800623015540807208e1b2f000024818608020770009308144080a6cd008b9881580800257030ba883fa0b4a140012276c0000140800c7769e0188066,
  0x5bf4c003c080824300946c800c0801459001c0480120800e590026e08082080242900105c804e50640000143c0398001608003f5026b2c807423d884007808d9d8300003480a6080157f002da8808084e1e8012a05b02c002aa24aa00588080014b4e44d080c001df10000c0802263017b9880029f5084006c01c1fc002e0804e9b003f00802004a74000407bb6400056081de1900008c80840578cc003c87812c002a080e4000900801709196d208004080088009664b864000208750c7000058802e080c3a700030c80320800bb70119188034082c0230002408020080044900380081080807dcb0006b08046080086917595c801e3fda88002a083f6c50001a480182ea27400680818d150002cc8612091d809000010822e0803b5900094c803608000c108001f31464b9000408008f939c8a0801a215ddc002e0802fa5000e1080860800071064bbc80100816d59002904800c,
  0x812cd9000168805404b15000420c6d2c00360805917000300826a08000593e68bc808a08000672c0268802c3aba40002e084b8dd00003c801e0805e5700e538802008010030799b8803c080199700b75080120800ffd005f3c803a08065b90003d8805c08000e9062b6080580801e4d02199082e8080029331e06083c2d83a7c007808959b700003480241609f4001808002d7006b148018081eadb0003c4807266dea000301340c0001e3ed79400040863e4b0000848018080348b0262ec800c080316d000744806e0913ac7000028800a081069100021c80b4080014b08001610a995d0050080040f0639d4802a826ac80012968534003a2a2e5000e60803577023fcc80a00800815005c4c81fa020450006a0422ac004e08021c700a560801808003f1b4bbb081b601e3fc02ba0436f000d8026ce0010c081659500040880440807bfd00190080e808052ff025dd0800c080316106bb688054180570000e,
  0x800949002a988010513ca800b008019a3004da880340809cf1005e5080020560d4000608007790181a0802276c56c001208005650161b880020b4874004628423800440800397080083f0048a100d008000c704434080980a584f30000108010062010002c080f0d3000ff8800cc9700000241019180030039e7800280800cc7002658802008121af001298802824f01800480806367000f1880260806f7d003a0c80ac035f4c000c080121f01d5a480620800f4d0443988064080013d019c20813248b84401043d92d40214080079d0086c4806e70c3d001c2080307100c1ac82520800fe90ea698808a08003131654e4801639caf8006c08154510001508066085cca70001ec8026030b68001c0804a81007620804a0c45d4000a08023f900ac98800e069a9c00fc080017f05eb64801e0801837001f1880344dc1c00014276c28000a16472400d806e31c00de,
  0x800821046ac48020cbebac002235a108000e0820c7d001384800c0801da700274c804608001510ba108802615928c002a080259d00165880180803c290426c880f00800df300a768804c0efe20009006510000c80802ecd015d708184080151f00295883b60805d19000314817808012970effdc8048080015d120e1c8068b49bec000602f2600030085b3d5000040800a5a801c000c06192c0080080013308001390efdc50004085cbc001a080556f0002d8808e089454000c08001610ae0cc800215e4a00040088573b000060802c18e73800a8b969c8003c0801fbb003700804608001c90800209070bfd002a12f420001a0804177000754806631d620002808098290022b0804e095ff400d2a44e7000063f7554009e032ff8005807564800960801d09023424808408083b900060c8828080001308000493d1ea5003e08009a300e31880306be978002a08009ef4f904c8006,
  0x80030150b37c80660802e0d00119880ee080048b13f044809c95ddec00789d58ac00020800083080023b051c210052b27f1c00d40803cf701c9f4801202e0f00124080051b0116b8803608003d7091614803e0803457001400800a5753dc0008080079d57467c820e083f7a90000c0809208006bb00c4cc81380218b400580c5724002a224e380026030c6400188b6e5c039c14566c00dc06e364005c030a34001e035db8001c080015d01683080360696e40080080325901fd9c80160c88380024080051523a7b080060800e1d03a17c801e080392302ba5880440800c5b014de08012080015108002230d33250066133150006a080acf900cb0480360dd7f000027ef0ac004c08034ff00056480960800d21041d4882a6035d6c005034e574010608014450c8af0802008048a1001430841807968001eea6ea6c0064080066502c9dc8012080b1650007688006,
  0x800119080012500f49104de0808fef00135c8006080033b1eff78806c0238b0002a08a297f00003c800e533b40000a094833700000c801a0802897000de8806408007c301ea5080487bfae0001208b158d00003c801e0805b670003c08066d66e840014085c53700003480964c8260001c0800971002b98800c13a7f0003c01f21800024ccba40088a1d2f400a80800e71079aac8036061c0800b608744dd00004480dc085657500032480067b6df8000208001eb01547c80121d6050001e0801f9101232c80045bfa4c00380803cc701438480820808e91011d7883b001d7e801661274ac03c20807f13000248800a07106400741ace6c0004080239500a46480180270540020080655f0026d480122c2f7000160800b9901665c800208008e9660880801009ee2000380801ce1035e10800a08141290003cc803008006fd01b9e480300f0ec400c608019b1042390800e,
  0x80c9050006908048080002b079f20806e080004f5fc41480c610290800e40801741207770807e0d59ac01f8231e9c00162e62d8004a080de0b00049480282840640018077544009c08000fb08004cf018d5d003c08001c9080025705787d00066802680020080019935c468800604057c0052080023b05a16881a61f88cc00ca15487800cc080152b02f0a0838a09e97c008a0803fe9000dc8800208018df00412480180802c410a9c84800608021f1008cf880240812d91004150803c08007bb0a8b38806608002950800713008b35004e08012fd00929082940ed058001c0800371004350805c030458005808004eb9b9868800612fbf400360801da70024308018080127d316f20801210c49400a202b668001207155c00de080132d1851d88002080007108001cf0316fd001e7cdea800a00800119010d288056080421901c30480c608004091468a080d8080118d0012b080600800a312bb5b080a2087fec10000bc816e,
  0xb6ed4002a08014b110d388803c058260006c58aa780008080065502dde8800a10cc8c00080364dc007008029230178a480ae0821d01000678804e40b2dc0050080c031000134803c087d73100007c804c080ef1b0014c4805c6dbc94003a2b7d600006080711500651c802c080cbc0070080015b114f54803c080033502798480fe0800d8700a04880120800727002f8c80e208367f30000c08020080048b17cf00805208012b50fe274827c0809af700050482460803199027948809e04a9e40078080011909fa84805208034370194888002080026b51c574802e1a82780020080894d008408800c14f6f0001602cf04000e0807f430115888244d81680000e02627c009608006ad533a0880640806b110003308002080058f19ed3c80f603638000f4083f9bf000048802608040db00a2dc801097332c000c28995c008aaef300001a0801945001204802209b418000c,
  0x8b012f00003080500805617007d90809a08425ed000054811a08000f10800199010ae9001a08001df025c4c87265611e800c60be36c00241f9504002e081a94d000528800e01e7cc001e080008b080011b400341005808002570941d0807808000c106582080420801e4f05ea94806037b6fc001808096fb000ccc80020ad7c8003633c97400129578780016b0b17c0024080495501179c80081a8264006444bbcc001a080025f045a188054080179b01f79080048ee378005c08a6d0007c01fbd8001e584fc4002c08042f101d94481005e21ec003808098b9000404802208000e502cc10810a0808eab000344819e0c80200060052720000a0840b010003b4804e08027c501a9d0801208013491407e480260806d0f000a408090052fa0003cc82448001c021390000e0b8b3404d4a3dfa400c0080fb0f0013cc808a46aac80012084e96d00007c8004,
  0x8008150b372880be0801d9f006fb48186c0b28000304054e00008035b10000a080031d01b06c80a420b30c0054080221b0010fc80a20800611cc2c98800a08005e71b3c6c8026505798008e0800269023f64800e0801003077c308060194150003aa7274c00240803f0d000aa4804443d5f4004e8b5fb0006c0802659020248803c0800c41002ec08042080076d01ec14801c17519400500801b470011fc801608018c7009af888d008030ef003b88802606b6cc00160aa4600012080017b03f63c80060800b11005850805a276dec004a0800e8f00290880360924f4004208027950006988016dabefc000c081ede1000114800c2ab81400ce94f840003c9d2998000c080305900089080102ac39000020816f1b000154801e080094f004b508018080051b65d320802208203db0002dc80844dafe4001422112c001606dc800074066ae80064,
  0x2dd5c0026080078d23cbd080820803c89035ea48098080d0130023b4809a0802bfd0095b88044270140001601e84c001815dadc00061c6c38004403b690002a082cd3b00022c801008051b9001a048008103a2c00c098777c000a7a500800cc0adbe0006002a120001261fe0c001a080c349000658803a080004308000c505e0d5004e080568d02e6f8804a080095f01330480229e9be0005a240c9c001e08006cd01371080064eaa1c0014080184300ce6c805a1692f80010086b94b000078803e08004c708005db007cdd0268c21ad4006e08000ef02a400800608213790000f4801cbb5e340044081e44f001324800a02d960000e0802cb7003ae4810e0800e1d374f78807e6b9dec00e40805315023e04823e0833ddf0001c8827c080438d020cd08006087426f000084801e0502380054080003d080026b223d410036081ac690012cc801a080003b08003730a74a140c40802af1000dc880c8,
  0x4b4a8001e01c9c4006610af2000faae074402480432d4000a0800727021cd880145ae1200054041c380078080025900b46880ee09a70400180801697000d14804e0800ae50ab1e0806e08005170440e480a008008bf2498c4805a08abe8d000030816814e2c002f4267fa8001a0805dc100234480420800d55009920807c088ca13000138801e08011d1233fc4809208000f1627a2880229130bc005608921af00011880845749700066081804900048482ec080480100983480269e61a0001c0848cad000048805c080099b002ad080040de9d800e0080a72d000bc880402059c8003e7369c400046320340060080153d0d800c800608002e3009588803e19f5ac0016080092f002550806e07da1c002e10849801b2028a840168049f04001008023f9001cd480a870916400060800a750b4738817008004a3005588824c0424f001ea,
  0x286330006c080008904575880461ed554003008082c000219e5a8000c08228bb0000b0803a4e5754009e08089b300cb20802a075acc03ac42d26c001abdf640000c2f6a98003a04fb9c003e080504703b3f8801e1e977c008e08001c10191a0802a0800e71018624804ac11278000cabcf2000e408044a10007d883de081e30d00019481545f09dc002a64c9e0004a0800eef00ea8c801c08e73400300800aa96f4dac80181c053c00620800ed1000f40801c080139100fd98803e040f6c0124024aec0072080008397fda0817469c46800f2080042501c004804e051c98001818b9c8004c080038f07edb0801e08002390201848062aaad900118080128f013080832c1138e8002a0802c8101f96c80580329c400c6080413503ed48803e0be654001e080003d0438a080340dbe88003008038b70038b88098,
  0x5a5c4006e08004090650c0802202f4240050027d9c0024b196ec001008000b512573c80120801c3d03f5d0803601d0dc00f0080033508004d500f93d002a0bab7000240c7f3801340801acf114800800a080048b008cf480140d37740118050c4c0036080025f05f868803e0fee4c002408007d3540efc8048080e7d70012dc804e65781800c015aa3801860808c1d0013fc82e6019da001d608009ad05608480d0080082900216c80263257080016080072714ed4c8006080049300a4d0806e08006a3075464800c0805b7900256c800a080120d0067988044082b5d7000880819c26f95801448ac540001805d99000920247cc000a0800565c6ad88806e0508c4000408005170a96ec8032080096b00887080d8080293f000e2080a0084db69000120846e03a1ac00021b74c0004608009a3002db4806607b2e800200802fab000ef88028089f1d30000188014,
  0x8000b3025ae8c0ec3359f0013e0ca3cc000609ea08003a0800eb90012b48012080048b376770803e0278d400ee01c7280068d4af98007c0802b69025d10800e0805da30004b4803c080531d001d0c801e08003b900458080124ab3840004080033700843c8018d17f3c0024069b1c00260809b9300619083360801ab911ec3c827a1391d001ee0388cc009405b20c007809342c000e081b47300026080420808db50001cc802a05a268003a0800175009b648002036770000a5c43540062137f68002a0812a2d0002cc809cab310c000602e2e000641e98880090080065b004ba880240802d4d000ab0801e048a14005a0800b512184c0803008008599229208030569280000e0d07a4003603ce180108080078d01892881420811ba5000114843406cd7c00460aee70005c01c198008401e1d0000a,
  0x801f01031ff8801408011c50260608076080048b012ef480bc080599f00044c802808005ad00d944800208020290228b8802a08abbc002208a26a3000030801e08000891386cc80cc0ec1fc002022970c00a801c70c012c0316f400a80800b8900229c801c085b9510001d480360c94e0001405bee80264035e90019ed9271c03361f9d98000a08007eb3eb1c4801218a1d000240800bf500130880309d8828005a0800097080024114b32d0012080035f28005080180801e49000de08012080634002618b2d0005a08032b30006f480b2080006da2aba880ae19313402543c6364000a08a7cad0000c08042683d8400ba5ee6d8005c08032cb015e30800a0801e2f000f6c8050080004f08000e91546e500100804a8702f96480020819d050001188034868fb00012080003d08000c52526b54002086bf23000128805208019ab000e1c817a0803661000e7080e6265564026208001010b7180800c,
  0x8c7300020b26f700024080bc33009878801e083949d0000d48064082d77300045c8024106cd4003c10527c006c08004eb02c034802a5c0f280068079868013c08002ab00aef0802443ef1800fc08062950041d080440802fcf00417880f40800b23005ca0803c08004cd005b38815249fd1402820800dff0016c0807c18208800aa080014b22526c809a08000593576c080260830bb1000064804e080058f002bd8807808016b51f3a4880e80c0378001408005779843b080580800fd9009b40800c080094f29146880140f118000040802803003b5880bc080e875003400801008012b3010320800208017a50028dc808a64212800c00825e110007a8803a0806bdb005004805c0256fc00160800751070470805a1554cc0042080189d00457881100480f800041d0910065405b8a8000e0806b270019fc80400821775000edc803ec3e6b0002220ee54001a3453e80028,
  0x8004eb30fe70800e03932c00169ff4c80092516f9400543b84bc00420800049035408800a0813d0500012c804a08008db00245080ea080109d016a3c80040800e1d2f52b4802a0808dd9000540802608776210000ac800608089ef0037e88016025a94033e08043e1002bc083f4596a4802be6a5354001213c1e80030080207d0125e880262811ec00064113800036d2914c001008003a90707f48042cbb8300018080102b004d40806208010870b8774804808ca5c001008548db0001a4804408003ad010abc8006c1b388004208b0240058085a04002a08032ad007170813e860eec000e0f1058006c3fc140017208016e500300c80f80ef3740330082f240276081e2bd0001a0801e08284b70002b4801008029d7000a14806e07e518001c080d94f001dd0800e0801fff0ec01480641e992400260803037010180801c3192d800fc,
  0x3fd74016253ca180032080451300034c81660800bb70253c8803625860c002c0a16a400040806b3900a3ec801422519400c40801eef00240c82a8081070f0053b480ae052bd0025e51298400780800455164104811a080285d0988f08058141a20006808002cf00b6908024845168006096c66800640800097080034701ff810012080aa39006fb480240800c83125c7c801404451c0010080016108001cd00a9450014081f0bb0004fc80460804ee90005b88014021b90004608005ad413c1c80300800377a7ee5480600800b1500453c809005376c000617992800ce0804e85007dfc804c0ac83c0732082e78300018080062dc3e4001e08008594637588014080059f1581b0802a080006b04252c805e072900008c0808bdb0004b8800a0842b2300027c800808abe400e808a5dc0026dc16380024081432700016080540804be903ab9880060280ac009c15bcd40022,
  0x81603d000a7483120604b0045c0b9898000c0804b6d0070e080802900e0006408005bf02f9b880a20b04fc007e080644f004c9880b40810a710002708002080346304bc94802a080fc010000e8800c0800455245b00801c08009f72df4f88050751f18006c08aed5b000050800408000490c4f0880a4057400001e0816c9100025c801e0800be902f7f8802e08001c1017f4c80680801b2f045dcc800a0800d8b008ce88072087ffed000054803c0802287074754801e0801b05005f708032080040701d89c8012373a4800220a29fc00500800aed001bf480060809b3500480880a2080b3a500a22c82b80800fa704339480cc08db8a100002c8154080014b08196c8012664fe00008080008b028e5080783bea60019e0802f09017f2480e40aff6401260562d0004e02827c0016091919700001880420e02a4002a080bbf7001fb0801e081116d004e54805c02c7d400224f23480024080122b0022508072,
  0x1c7440004189c8400060806d99008460800e08005a703283c80160808acd000648805a080fc4f00186c8038080130706f7ac803a080010f08001c9094a410018274cb000240805713001728800604bbdc00140b254c0010080074b00c0e48050080084101758480224411b000e0a6861000a20800071055b0480220269b800080802903000a488012084cea7000064801808074b700032c833c0803c43003b54869c08001afbb0c7c803a3ff3c0000c2bbc48001a5de684004e0800fa30012588040080008b043a28804829cda800183e5cc8002a081abe50006548044a36094000a8b3428002408001df0460e08030313380000c2d33d8001a08002a154df9480180803581003ed48046047898001a08b8d77000014802a78cef0001008032cf01f890800208053fb0002bc80221b88f8000e13660c0022080650b000c4880320df24c00f6080f5210006588082,
  0x8023ef001110805008000a30611f08012080035f00698c812c0677b4000a080055d00a8c080b62057bc001c11ced4008c08001af0d50348078080811d00026c8034024804000608000831128608002087400b00008c803a251b98000c080000b3158d0802a085c62700005480fc080040994db7485a01283dc002c08025f7013bc4801871fefc000a080e095006738801408002410b12c0814208000b502024480c608011c5001b908030247e30020a06c3240006ad8890003c085c2d900019880320a28d40006080010100e618801c08000830b25908026084173b00017c800c029b4c000a080107b00940880a80802a8901e9d8805cd88c300006080078b01130c800602cfc8007803cdb800587ef6180044080cd090005f080900800cb527e6f0804e082941f00005c86e808001fd08003b300882d01760837a6f000448818a080249b01a88c803e08000532fb6d88034362160003009ab000026,
  0x8010c9391ffc805801fadc0006bda20000bc080078b003c5882a00833ebf000308811408023bf02f620801c0bd5b800240800d8d023e20800608008510551f480440807ba10003ec808e080042719f410804a07ca44000a1e8538001e11760c001e8b4c10001a08584ff00008c80a008002f501a69480663c1b90005608082b500100c81a80804553013a94817c0801337002f2c81020d3a6800044bea30001808005090b9d6080660f387c00f20a5f91500001083ea17855c0004080015b0cbcac8074080181300097c81785fd96c00262dfd90002e08016f90022bc80180832d13000054807e21df0800120800ab5001c1480142ec3640012059128001e0819c130000dc80160801565003ff08002062a14003aadad9800a808008690fe17882420812a5100093483de04be4800060818aff00019480040f86ac003c08002dd080040f00f51d011446bc9c0012,
  0x8bcaf5000024801a27352000640800b1b0071588038080007f034c88803a01deec00060806401002658802c3bfdb000d2039adc003c08012530074bc807001a16c001e080011500dcc880803f9c28004c0809b77001380806e0801a9301067c805808005bf00a50c847c0804c2d01d16480540801609010f9480b8082bbaf0003cc801e048348002c080618b002ef0805808000e3080016f00fd21007a08092030004ac81500800529aebfe48034231dec000265d5e000100814513000180800c08003a901aa1880440ac2a000042c8098003c0801fbb00162080262b98dc001208007eb00af90809c08001370b6c48801c08004c7012a808020080010fa6c9c080dc08018c106d2a880061acc64001e04e840002001b400002a04a054005a08005bf99b6d8809a0965b5d00000c801a0202f0000408000d303c3d881280802dc5012e7880b204a99402180802dc700061481260c8278004e,
  0x1f5180018cde7080044084227d00049082d0d661b001de081dd610014dc80c01c4a0c000208034130054d080360800b1b1fb694802e080028305f5f880300800bdd002778813808000b302890881b2080c455002b6c80700800c11002c4c803e048608005809b898003c080009708000b503aa71005008001cf08004cf0081b10022080011508001d301d305000e08013f9030d3080400805c6f0010b0807a02a9ac0024080094300b3ec8124080585d000324802a0801bd9016bd880ec08014a135d040833421e418000e080094f18337c80b20800ac1038f88801208005ab0b0874800cb10a140012080060d999468800e2a046c0018a399940042080673f0082d880780a0b58005a069cac043e080110500aca8800c081561f00067080780800a67007880801c063a380012080062304a5a480380802b3103a1b4802e081101d0020588066080067f01bcfc81f2101238000e425e9c003a0815c1f0001988014187370002e,
  0x8b8093000050804e0b6554002408668c9000044802408034d3041b048118080098903915c805ab26560005c0800a8b3122d8811e08004190782c4838004462c00605044fc00660327e0002401d5a8007c08049550004208008dc3250005a01e80c003c08009350120ac8072080377f00148081184fb51000440d014800460800eed049734803cd91d3c009e5d261800302f05d80016080064108007f70028150030099600100000c8002087b239000028803a0800b93003b7c802a080170f001590804a3536740094d67e5c05e4080008b08000e3048a1d01da15d4c8004e27f73400129bebc8007808035410846e8802814b428000c08047ed00c780809ca54b18001e0821e9300006c80420800fa3003bb88006b9535c00a80800b3f016fa4805c08032f9000c94800c0801af3002294801c080280701dcf480026b1320003a080de7d0023dc8018345c6c00ba,
  0x81d401000ac4806409ea2400f009b885d00000c80c0080034704806c80549640a4001a08007090422c0804608018c700675c80120bc5500014080121f09efa8804808009a9002008800c080a60d0037c08084453368022edc327401ea0805ad3024f48845802619800120ad41400249a4cbc00160c06c0000c0800edb0bf3288012080044f40284c800e184988001ed64e3c003c077b040060080008b080019105f47500481ee5fc00b20808aa300ca80800c064f08004209adca300000c805c080079d0ad23c80360800b11377840805e0802a9d018bf4805a0812f79000db0805c080329f00719880040800455047c10801e1f0c740006080004fa019288066080eedf00135c81ec0811e730001448194080008915df0481600806367000a8c8192080065b70baf880a20804e670011ac8162080059500ea90800e0b70c4003a0735000002b9cb94005a0a355b3000008806608004cd0228a48006,
  0x2cd3780138080085d019308822e836d3c0014080021d00934480ea095b4000d60800859001fec804804520400020800239150380802e0937aad00000c80060801ce101bf7880300805f3b00166881f403f5f0032284b064003608342d90007e0802c020218000c082a90b0003108028080749b009960801a582ab400180c118c000408035b7039204804a08faa0001008022870027c080507bac6000400856fd700006080260801ec10098bc800c136c84004602a150003c080122b00676880c6080198101c23c8008080003508000df94387d00d801d1c401860800eb905f2a080220ea594078c189bc400124597e00014084480d00008880220fb904006e0800c0700263880160884e93000024800e5b673000060803aa9000824801c0800b57534b7c804208048070006d880540505e0002a02142c0024adc58c00140803833025954805808035bf0040bc8014,
  0x5aede4000e08480430000888024081272500299080844baa3800120f814c004e0cf1b800160800f7f0a5b7c803c080215b00279c80260aa1f27000008800c08b77a30000a08004cdb8b800420810439000384805a01e960003c0315d8003e259034001088bcb4002a1e7e18003c080038f00474080180851df30001508132100001f8019848098435b3c003a080059501ba08815808031ed001b2880941320f0006c4e08b8017c08000ad08004a90468210012080676f011254800406639c000808038ff00094c8046c6bbc8006c080340100e640802a08001670b72dc805c0805803005e1c80340ea23401520801297001e088366080892d0142ac8024082295100092c80a2080aee9001450812408001f301765880980801f9d0423f8807e06aa2c001650ed1000a8080009d0578a0806c080021d01f7b880680728d80010080011b01c428801a04fb0400041b7ecc002a,
  0x800925248428800620f924006403dfbc0014080087100a9f48040080058f05ea6482ee0800de503f540803e0800d4f03341c80aecc30e80060080010700e31880060844d8500049c8094886fa40018080f6670059dc801a6b10d0003423c5f80044087435d000020803c271f1800280800a7b005358800c02bd4002de080013302dd7c813e08000e5060f98815008002e70800443006d290006528cdc0018080db1d0001b4804610bd200078080e37d000450801408000895333c8802e03e034001809530400240800bf5027324804a08000f108006d901e221000408003d7020268800c082b23b000180808a08013430064bc801408038350005e4805205d72000081a88100078d08be001c80f2050000a080281f00107480240807957000b1c8062092c30001cc1f27803425774dc0492080010700def0802408001150800821011059000210ed2400101b6ec4002c030974001c,
  0x8004fd3991bc8002137348004808df280042c19abc00700829f1b0000548044080016f048f44804e0809b1d004dc0807e080406700093480280801b3102217c801e090f1800300804b07006c18801a13675c004c2133cc0008080312101a24c805869290400f208000f106a048834e0807991001e5c82b60220e0001416322800240fc5500010020550003c0800c7732cb3880180800a750300a880360802593007ac480389139b4004c696684009208008e91c5f7080be0800b3f8ce59c805a44b56000988b0a90003a0800d6902196c802c042cf4002208000b301962080900801f750333008056081a5690006148028081c47d0000fc804808004254fafc480aa06de2000960800ac10024a480fc09283c002eabb460008406001800120800da33c4aac801a0868c3500004081860a87e40154080009d11fe8c8162181608014408001cd0c9e408014,
  0x1f56c000e080d7fb000a90800a0800ac100f00c8020080016100d8a4800a08001f305bc988008040688007e0809ded00672480ea01cda803a603cd74001208016d30126d8804a0801337069fa4801c080578900804c80022fdb9805140801e8903ae60801869f8d00066080075700c33c80f2d77280001c08078d30006188032080045d00427c801206bcc0000c08001192b8608801e0801871003f5c80b22204b8001a080099b00606480060800ffb00e30880483e3cc8000a0802f5101fee4806608028970ba7688014080658f003010801008002e327c9f0801e08005b3071ebc805021460c00ea087fe0009a0ec574076208b0c210000188036073e84003e080642b003080805492ac080010041ad800080802507002ed880340bc640001e08008bd09cec48026557db80028058ba8000c0800f0b00b07080240800c0725b408801e080ebd5000384804408019fd0067648034,
  0x3f1e18001808047fb000f18809201f54c00060800053080006702e74900b8080f60d0015a8802c025780002e086aaf300006c806c08046f902c604808a0800641143d18800208001af080023b00a025003402454c00a80801ca301650c808c080006d0285ac813c030a8c04260800e9507aee081b8293e700238182640003e0801b910051a4801208593810000e0807c0801733001d58803c0806fe9000750802a0800449014f4c801a0418e800300b54b03000008800c083350f000370802867d5e0000c080fadf002d4880482a72a8000802d868000a06d6ec007808008531c35b4806e2b5c38005a029744008808006f704dbec825e0221e8015201b0d4014a022c1000c00800dcd077b7080224ee5ec002a9ac7e800120fa8cc00d2059bb0018c02cc28014607fef400ea0826d2f0004b8801c08018df001980800202831c001c080059300c39c800c,
  0x45bd40006940058002e0cfd8c0012053898002408002c50073b080680c37600010080069d0a65008086080416500af54804622b3a800140800c2f001ac080223293f4002014d74c003c081cba700138481daada170029e42b61c001a1d7e60015408013af269718838c029da0002808005cf030270805604f9b400160800053045948802a0b709c002008016d30447d4801c019c74001402a67c002e08064490020b88048080023300a848803c0801279268fe0800c080051702cfe880140800b9901be20802806eb50004e23d69c002c081abeb00021480460d9230004408019b1189428802a0800dab08381c80ae0801c81008a68824408c67000720801b41021fcc80e616c8a002c44506c8001e080026532594c81920802287021578804608a8c4300002480120802263142ff8800e096ea6f00001c8036257bc000160818883000bf48036,
  0x8012df0023a080083130700070080273700fa5080c802b16000940804cf1002538809c4e8580000e080a5e3001354817421459401f6042e100038080106900b2a0804c08028df000918801e0800e35357e04803608004933c9960803e08004fd0cc484812a06ed30002c02102803d23c2abc000a08000df153600802614ab24005e13978800200802921000838804608000fb0bab7c805408149db0009548006080251300ca9880380494f8001e0b4e9c004608009a9a80fc080660656f4003e0800bfb90ab88803a3416dc0006080280708ffb8802408001fd39ef70800e091a0c002e0809df10006a8806e0800ed500182c80e208000252bced882ca1dac8401be0804f1900de088168089142100002882f80802e0d028668803004c78800841807e000080804dc9001f308054080009d0198b8804201e694006a08002d708009430054310018080356504dca080180802a5f0006308056,
  0x3b8dc4026401ec6c022e0ba288000e081daa3000f4c80060802c8700e98080ae03ecbc00420804ce10007608040083e9330000608032222754001037ae5c0320cec4740034080023b00747c800c05d60c000808001c90187f4805e080f86500063080b44c6b78003608000a701c194805408242b90003b4803c080019107a8bc801a086b53d000038802894f3c800140871fd1000170802a080057720263c801e0800407435da080ee080b1e5002b2c80500807e7d002564803607589800ee08009a371cfdc8138080316700203481a608064a3006be080120800b5d00ee3c81ec0267bc01fe033718005e26b50c0006080191501f1a0804208001a51b948c802a0813f9900085880b403d320007e249aec00d208028030135c0804a3e1d94007608000bf8721c08014480d7800360e4dfc000a05c8f8004a0801147000efc8028081352f003114801e02a888000c,
  0x81a2450007a880640a9470007a63ab5c002e080063d008640804a080013300cbbcc0520707b8003633a1c4009c061c8c00440800e5700c784800c0814233001ebc8010080c17b001194807a0800529048d90808e08021e50009848006083e1af00016880140b73e0001e150c5c0058080074500444c8042035910002608794fb000124804e05ae38014a04f75400a0080094d025bfc807a0a96c000dc01e01802fa1aa90c01ac812ccc010c080041b31941c81700800469014f44803401c0d40008091634002806f864002c080366106038c802a08000a305d970801804c5200072a3220c003079a93c0004100003b10f95c80360f01c8005c1e3f7000e80807603001ce080500570400120375a00003004cf60000a8525ac003611ece0005002f780000a0e598c013802c2740018,
  0x800c7301bf0c80444a83dc0030080edd9001834804278a3d802f408024290686f0804e080098904a2ac800a08001a5034740805c0800f67053188803a30ddf400487903ec0066088043d000048801e7c38fc016a0805cbd001eb8805e08048550010bc800608024f50037e080240800ed116e798800e09d624001c080015102582480c07c140c03e60803f37011bb8801e080043f098824843001a88c001e7a65e000360831a9b00015c803c08002e707a7e48002280168001e25ad64005208001f301bb288038080109d004a6880660bdb3c0118a2669c000c0800551034c8c806e0867367000098802e0de71400c0081219f000744804e08052e500318080560801f6700174480b8079e0c000208006791eb72080660800509a7afac804678a8a8003c68db100002080b9030093a4801208019ab0499b88024080a39f004120800a08007b5006d2c803201b93800dc0800cb5007650850c,
  0x85f70400620800b515dbd1080061087b400060815c0d0003888042080417b0022c481c208020a103a1b080220806b890002648008080016f8c7d04801008074b7000234803208033fd039628804010fb78005c0801433001d8081e4049038000608017cb05b77c804414f1bc0198020ecc023402851c00cc080048b02ad84800a0804ea1000ae0800e02f8e40006b93c980060080033701bcf88010753ac8000c11cdc0001e08053db02007c8212067c6001847d2e1800260817f210006bc8016080363100582080680802b8d00be308010109050000c035bc800240828d090000908090071730006008127c9000b1080f6074454001a0804cfd000d70800c0800dc70037b8804611db94005008024d901bca48046087540002008011a7016280800a06771c004a080dd87002b5880420538fc00b4a3450c03d80809257004504804805da840034,
  0x802af106d0748122080232f04b98880044b819000180800265006f0082ac080f043000108803e2a5eac000a0800977026f288054080c72d00411080145616280018be079800b40800a57599410803a0809cf10004ec820c0800d031e853c8100135bdc001827a2e4004a08dae9d00002080544d5408008e080169f0083dc81640801ab904397c80a8089fd010000a48028080064900375c802c0dbf040094080f56300030c80800802cb301834c803c080359b05f24c802a0800c8925b81880de080812f0001e480162e260000f008012bf0c1920802c063458007eb2048400ea01b248000a3c1f440018023f7c000c0962dc005a0800737002c28800e0817995001e7c8054042214006a080023b2b0fb080c008028130c8370804a0a98640082080009718bbf8807219fe5400421f91d000620951453000034823801e3840360a40e4400ae080035b00c1808006,
  0x614c402a8209614002e1adf18001e4e2f7c00860801fd30333d0805e0800b890ed7bc8048080125f08f634806e08059890068988028158148004a080521900551c8054322cfc00a0080015b08001b702a7450096080160704707080de08015cd018294800e09e62bf000008800a0802531008784800e08006470a44b880ac0bb0500018080004f150a808038080594b0196708030080078b277390803c0b1818026a0800419165814824c6c0c04007e07cc10009c08004ff904d68817a0862989000134807008004b100f12c8018080028114ab3480680809521004c94800a14b890000208017b30099ac80520ca39800069e8df4003232fdb80064080048b005a9080020801c550040248106152dc0005aa093740038080035b0811848172059838001408d350002899954000b408013f9001f08808608006850062ec8094080008308008f901da2501b8045f4c00a2042f70003a,
  0x802ea500189c8066080035b0e0610832c07008801080e5b68001821f5a800100803c6b05e4b880181c3cf800c8082058b00018881602438b8004e080099b246174800608010730468308018080008b01e4808006080047f004aac80020802b69003d9080280800b157a346080020d62ec000a080b91500b2088008d05c2800542a4cd000180805d47000ce08054022a4800e4080233300c85080047b451804c83d5288010e44f31c011a0802add0018d8828a38b9cc005e027408000e080cd9f001f9c80281f1d24005608009eb00ae2080b80d221000200800c95014e10800a0339b4002001be6c000c080017b0f837480060802a1303a3188022081d393001c448050053fbc001014ae4c000c0800e5d0015848032088af8000c6cc9e0001c0805e2701429880ce08015c1001b74811e1d9af000bc0e9438017487095001c6,
  0x270a8004805ac1801be106ea4003408015050099cc815c080302905b2fc8062176558000a080038f0045e4804a0803841002720803012d7c00030331420003608003d107d644803a08000f103b880801201ac4c0050185a1c0066b67f10019c042ca802300b33480118ad10480014081426100220084200803835007f4080040800713003288803008005fb03dc98800c08000b51734c08006108ce4003213edd0001008001c900d050800804c120003c081133b001138806a081ad400a212ae3000620802c9f040a4480a2080264b0142a8800402ac00001e0800269012dd4803608007d300b598801a080010d25abc482620e29e0024e0710e4002e0800ce30253c8805408001c123f040806c09859800082eec58000a6d0254001208693d7000120800e080064100c91c800a0822e3700033080500803c5b000fd0801e080092b02e45c801c,
  0x1a1b7c0090ba05640020080110504090c80220802ec303d170800608001f72788148032216b00009407c2780048067458015c10bab003d808004c103cae08032ac0564000c119e34002e080004f037fc8806208019c719c5648004081897d000684804e08018b9003de080320588a400fa66a008014c080a6730012d08010080591b002eb08042a0e564000801cb8c006c07e70c00f01000025251d7c8022080062f003000800e0801433008fa4805408029d500515c806607a090029808037df06d5c080d80803941001c508060083b3650004b0803e08097f7000ed48010199f2c000e123668008408002f500671080180801d21000ca08034047ec8007a080023b080024b0154fd00480800dbd00b5e48006080038b043b98803c10a950003401ab680084080325d0009008146081534300017c80f0080169f04359481c207b110000a01a52c0054080b0530070d4804e,
  0x80052f002ac08006198fe400380800347004b6480040294240012046218009e0803dc90385cc80ac1ac48400c608001a5080042501d71900f814b8c802160800d7900c94c801008011630011f4805408001cd01ddfc80f6022698009c0a77f0000e0800b1102c05c80040803e33034fa480080800727002b3480900800e873c5a5c801098862c00205adb7c0046170c70006208e8640162080303b001228838408195d1001820803a0abc5e900000c803c085f4d700006c800208027a700c230802e02db0400540f4ee4001808034af01c8b4801e08009770231c0816e5892e40026080049d0064b88012080028723d9bc809a08183110000c0801e08033b90263dc807208041bf007920800c08017270133f880363b8b9c00860801471008330812cab99080016080014bbdb67c803008072550002ac802a9294d80050080161b008048801208112b7000a6c802e09ff78009003b8680042,
  0x1dda800145da5700012050a5c0052080ac9d00520880c8080015d08001cf0b72790052080223102dfe48050090554005a133e8000600a4cc00018080a4690001f0800608008230028fc801608065e30002588036452034000631f1a0007a080045d0087ac802a08001672382388024083def10003708004063c78007e065c34002a08000c10795a880329b4a6400883a443c03ba08328e700009080780800c2500a86080b0081819d000340800c04c3d80004a0e660000808026b3000850803c080f58d000358800630b75c006405442c010801bc5402300803599025b7c803a080010753a66081d60801db716466c804e7beca800480801517045128806c16a0b000049d6fc800080804e5301ee38800408005030124b08026081495d00010c80c4c7236c003e060a40048c7dce480046080de3b000aa480240800241b320a4804408047990041448046,
  0x442f7c0028066eac00920800e570333f880180bdab8002808002810a375880326fb2b4003410eb0400440811b2d0044cc8006a3a7b800064ffb1400660638e00082030a14004292395800980803ee70007a8802a13f8f4004c10f6d4001a05c8e80028041d780044080302902fe108058117d8000bc111488002e04b1ec038cc2cfec00ca2016000038081612100037081cc0800d85003318827e07779400700800233571a3480501e7454007c23325c002408008db20081480022edff80028b8afe8001408003710040408006d991fc000a1db7a0000c386aa8008002ac98002e0801d5d064344806c08a68df0000248032080029300769080469fde0c00560812d51000418803c080f8ff0014c080400cb1c0013264e4ec052a0805fbd001bf8811208007cf0bc69480f6,
  0x4d124001e11802000022b0c0c0004080041b0800607008c350066bbf0f800260d09ac001608042c500843080440800d79001dc880600800ac1512fa88004032f400048080521500267080361e80f4059c08000170a7e54807009db3af00000c80080804511006964808a080e0d500063881560802fc3001edc8120081be5d0000a4801e03b8600040080189b0d6c20802a08018f502148c807e080006d84a8f0800e0800d1f06e1ec803a045780008a877fbc00660bd4e0001e1e30e4007a08008a506dd90801c0867f970001088008080044500a7f880160800b1b660aa480020bcf18004608009492f0cf48012527d180104100006d0416c08070143be00300538e60020408000c17770a880560808f990002b480540d4474007e0813589000158807c0800a6f83b230805408004630f7338815c080035f01fb3080c20cd3cc005a08024d9013e68801273ea1c000aae1bc0001a,
  0x8003970109d48038089116900002c80462a08b800120806221008274806621d87800120800935024654801a171b30001802de80002a080016108002e30113d500240800a1f001d74805409cb9c00120afd00100000880480800a6f996f98802e08001f7080075700d41d4012021e280042081bec300033c8104860774005a080052708007b5004ca900180cd6e8001e08b52c011a080086900b3d884c204dbf4001e080071f05ca98800a080204711ec2c8006074cb8001a31c8c4006c1a44b4002808027d10062dc8006287fa0004410000c7a7e0a88094080009d8601f080ae1ba26c001a0802c090a8b60801e080011b275eac803a08008510109b0805a073ecc024e0800eb733f6e0805205d5ac004807d9040008078a64003c0800251079144800408113b700039c807e08024670041a08066db6d44009208011052fad3081362c253c00f212e8a0002a0b51a40118,
  0x808f2300d83080ce9b15ec005e08009fd00bf8880420800c73023fc4807808508c01020c5fa000201f2460001247fd9400660902d3700001080180803b8900b98080b808007c3002bb087460800e9b456cec802408026270020bc80220800a7b00268880184cb34800021629d4000a0801835067890800e08027b304d2cc802e053778005408046d500999080140f2d880006080085301ca0c80040803b53000624813e0801639000e288002080144d0383d4805a08023dd0450e0800408008f5017238800e1f91440016025bf0000e0801a1101db84802a080123100a9608046099a5c01860800335535278821c08011830f22b08020162bb0040238f36c001e84b870005490f7d8006c05357000be0524f40030411f6c00740800c6d0154c4803c0496f4005a01eee000360803c43006ecc801808163c900011c805a68bf90000c084160f0001888022,
  0x487ec0014a401640016a4c5c800aa14e34c0082078660002452b888000c080079f08007e1002d01004408084f700371880b808003e51e3c4880600801bd900c70881743445e0001e1e3d2c04562c9a48014c080008b0274a0800c080da51000278800a0800b0309825c805a080002b1287008180080025708002e300ae0100380826d7900047080ba080337f042964802a082a5ab0004a880701191d8002c0803f790007f0801e15328c000c08002870189d4802a01e99800240800cbb01786080ca4cd9ac00140805c33000cbc8012064840000ab6c3dc000208001c186021880400841dd30000488006395094009e05a860005e080015106f63c850608001cd00e43880d60801db70cd04480260357a000341eab78002a01b6e400e0732c94003408131290008ac8032034eb8001e08079b700670c802208004930787388024080037308003d1016351000e9718e40022,
  0x800c610fd79880be0984d0300000c84345449e40046063588048608001e7080065b0093fd00fc15f324001206a200000ed45834000c0805fe30005d480360801b2f004de08034080033b019ed880020807d8f00359c801e231998001e0ad92c006c08006fb0086ec80700806d4f017574802a0823743000630801e06e1b4006e080a7950054088006b2384c000c0b779c001c08068bd00030c80b408008f501af7c805a080a1fb0001e080140304a80016100003d080006709125500120802c0f00f70880b608ea2400be025c80006204c8c4005a0800a630758788018081ea8004c0800f0d0012c083e60db85404e60fb90800a24f5d540018047e84002a08002510245e08018081ddd7000250802e128d9c0014066ae400769f3540003c081e649001098802a08df5fd00003c802cc1ba7c003a0643f8002a0951e40012172d100012,
  0x800b9300291c800608183d9000300806c080238f001458805a0771240182081ab8100149080544e6848001c08000bf0db6f0802008040b701bbb080fa081b0d700072c812e08008690043008010c592200008653890002805d7800006080079f002dcc801808002830329dc80780800a97017f948060025cd4002c0805a29000fa48036488db0001e0802069002e0c80060803dab0004a880220474fc001e01c6c805be033894022e08072190011d0805a71eddc003e06fa000024080150b001c28809ca4158000302beb60003008003f108003fd005b4100cc71ed08004c08015b502d0f0800208020b900c0ac800609838000220800e09024bf48030080003d08000b50ae2f50012726a68008c4036a0003c3bf288000c458b70001e080100f0044d4809a080002b05b1a0804405d8d8001008016b500df38801e17ab1c00203c6a54004009b1d2d00000c8032,
  0xa5ad20000c082c1fb00087880164cfddc0092095d7e300002880c602139400ba499d38001008000b307e2e8800c080b7d300048080480be950002608001e709538c81f60805e31006618802c08041330405e08028080017f22449080862c5ff400120310600004ae9738001808000e908005f30174490020ad37e800904da4a800c604e62c00c40800047080013906222d020a8f44e0011a2d624c011a0883ee70000a8807e06d68c000e080010f0149e080040800313010188801808015c116f0c8804408002870384a08058080018d0205b080980800de74da80080de08004c1006c7480e409985cb000014814444a6a40018080080f00282480844c79e4003608669df000130801003c870000e088c25100002c802e08018d900f078803c080018576a340803608004810136d4806e27ef08000a08002652ca23480145a2b04036c08004cf00bb1c828e1c0918000417b140005a,
  0xca0b840018081ab2d00036c801a01cf70000c33fa7800703e9688003608012b907143c809608000bf02e50080e6080025f0149a48214019794007208001c101e2e8801a08026b30ba34c800405d21c0068803014002807c7dc0024094e2400188ef80c001e08001bb008cb881680800923b29fc8805c080cee700163080cc0220e8025c09f84000380801e6d01f2d080280800175080022d0b3281005a08001f308002a1010d9500445107cc00649e8e9c0060b3c37c000e080ed590043a08166282bac01080f47c4004a08001cd10139080600a2a4cd0000108054080062b0063c8809a080094d024b7c81162e4b1800040809ba10002a080c202e2ec00066659f00018080067f00d12080b80800107014250800814c26000ca080035b01c6d482b8094344011c0800b0301c10c8046080187d000b88800c05ae400146625804005227cab000f8,
  0x800b23001efc809c0f666c011c1690c402380ba0b4005c0841f8f00005c80f40802f2900080480240801f3900c984803020e3d4003c0498e4006e0802a55000e0082ce026e4402e2080014b2d0120802a34c9d40012053e38002c08039a70017f080420802f7d0354f48004080d5910024e4803e271f88003608004c1006404801854295400780805dc1000524804c53e6740098080014b00add48022078930004e080089f034d04803e08343f7000688800605bd9c000c0804e850321d4801e080031d024698800c2c3b60005e08007b501403480480820ab50003848086080061104b448821c1b0a900028080028101a640800808015170049d082dc0a651ef0000088126080d3870082fc836608317a500052080220807151001a1c803008000c575ad648026036d9000be0801d2100e6ac802008000652d00dc801608042cb000858801e0c6b34003003348c00323192c8000a,
  0xb0c0804264081c400220800e7122af58803608000bf08000e34c81d5001e01e24000660ac8cc0092080e383002030800408001cf08002090464e900180850c0f0000488066080012509d404800e090730004c0800185080033d0092b9002a096374b000024808c0c105e70000048030080b8f900042481241842e400f80804eb501a6e4807008074fb0013148012021570000202c1740016031fe00014221998000a080b5a300044480380362cc006c0801bf70011cc8016d033b000480b8da000b00800049031540804c0800d790aeeb88042065f7c00f208000e301514081fe05f0840412100001f114a208050026f0000360b5b34007c5d1194002005c944001c3044dc0012080410b00e1008030081c0e10008a081f4022988007808002f509866880185c26180034080636d000810801404c348002408005270d0fc0800a0800259c45f54800e0807aa5001ed0800a,
  0x52e1400d80808335000ebc81f80801bef0485fc803405148c0032080142103f188814216ed2c019a0457c0003408139b5002568802608008e9016cdc800a080f6370023588008080016701c3b88052c3cf24014a08000ad08002590ab1b10168080006702e9e0800808009e3063d30807608c8bc00c250b1e00030080044500b680801208043ed00fc2c806a15ef58001a0fe1dc00580800bb900321c805008007ed78d454806a08010e70038d080ce043b3402b60800c91002d488068028a18000a05f724002a06b850005c129088004e0779fc013e2cbb20009c1aaea80010080015b0af758800c0818e1d000cf0801208026dd010374800e099f8170000108132080015d08001a301d09d00e808172330004d48032127eb8003408040b100b730801e080ddfb00041480300929a6900000c803e0802cad0beaf88010080002f08004b105af790032080c40100206c81a40801ca51a7df4803608008e1178fa081d4,
  0x5473fc007eb51f080066082824f000124803c5947840012080008908001250a6cc100c62f59e400cc46cb94008e08034e1000d80808c026858002408009f5003ca0800a0aea7402c45770bc03f6142f6800b64f04a400240800233080061f006a05000a080178d02da50807a080575f000484801002892c003608005a76785d0800c042528001e0f591c008a0645d8002604243c0058080a17d00024c8176208d0000122022a40054084158d000134800a0800101ad0760806205be94001208646970001188030080dc27003c38801608000539ceab480448577340054081f79b0003bc82860800029080006b42dc51001a2bed7c01a2044bc8019a039acc0012081ab13001d60804e028f54001ea846a800101c0518004a08020770c562c80221294b0000ccb3958003c20dfc000425f535c007254af68013a,
  0xa2954002a0805a770018908008dc1680004e0811bc9003a9480249ecf5c0054aba84401560800959622d9883ba080134900628c808803c03c00200838da70002148048023bc4004e080346d0057c8802e081466900098480020826ee10004d8807c080002f051600803c080082105cb3880ea080aac500aee480020801ea10095b08016080b4b5004aac8002080006113d480801c03bb38006001ae980020080051b076318801e08066e30022c4805203700800141565c00034090ee1b000048806c026400004e080cdfd000b04801203c2400006080c25d0008c4801a8d3b0001a25108340162d4c29800b4b982300006156cfc00f601de68040402b8500088080062b044b80802008001a30e4d408004080141b014748803054eda8015c0802be7000d20803c07b7c8002605176c00040827ae1000114801a09af9b700002080640916975000018801a,
  0x840c21000228812e01d2b400280a34c40054630b7c0014082602d0000d4800c0800fa301aaa4804e0353a8007e3e9ce400101cc014001e080c29f0013b08018412ec00006d14b4c00201e4a1400ee086bd4300007880840800a936004b083200800c3139a630802a08000bf08000e548386d0010088eaff00003c802a0edac80078080015d0c54d8801408149db0013f0807808008bd002e00800606071c00460801345010d5880b0ae35680082036bc404ac4691b4005208016f9001278803e7578a4001c0fe7e400024745b0002408017b900183880220a004400d8084ae1300012c80ccc7b6e4002c080002bbf03b4802208029d5000660805a293c6402960814ed50002008058082a6a1000090804467d5b80036569894000419f89c008604d1f800120854c79000064801c0803dbb00be44800e0cfa90001608002410707948060,
  0x81360700018c807e08003e5005f5880140b3a50005a0809a1b000c4c800a080079d0026b8800208000e507d12c800c080013904b8b480880800f53008694800ec2daa0001e0808f650003448012080184300adc0800c0d8bd8002e26595c0024176784002c0802b27045ecc805e9d0fb00128080a2a900cf2080f0036940074414bf58002e26b0140008094b340048080683f004a6c806001bbfc00164682100024080037300b058802a163c44000c05790c0008080032b034724801e055eb000120a92dc0004080230b0069fc80620805e8b000460800408000492525e880181ffd580090083b4190002288024080010d7e5ac0800204559c00120ccf08000a080246b00a65c80060e2ff800bc04d680003a08023a7002c4c820c0ec05c02ce081fbe50000d88134566d50001e22c07c002208003fd009f90812208052c90052cc821a,
  0x8002bd9af61c800608003f5041e788046161c34003e0ca85000d2080d77b0006a4813e93af70004603927c001a5e4f50004e05185c005808009f507be94819208001cf01a3a08558080004904c7708098080a5e90001c0801008001eb007320804208000ef32fa6c802408000a701f3ecc02a034200001215f054004e080015d03834080140800dab023558801e08338810009048054317e34003a08000170800337443041005a1dbf14000e62df5000240820fef000118803002042800185867c800c6080478302669c805a080022d018da880640509100032080158f01b454800a0800e800184cd2c800745fc080004808004b106e2f08096849524004608006b9009b88806204b4c40180021574074e0bec3800300800d2b001578800804d9680022661e84004a0bc410000a4d7bc400360a42b000085401000016,
  0x80074500292080760a97c7900000c800c08005db495eac8006d0c410004a080062300820c803a123138000808005290e7b08805e080170f0b2adc800608001330294f08002022b4c0028bbe7ec003c0800ce3049d34805c1e935c001e08006bb06c3b0804c08013270218b8800e08003550056fc806a080028163b6b880200802683000e08800a080041b3100d48006028608005008005ad0155788028084b6bb0002b8802a0800dab0033548084080051720da7480320a3ee71000008802e11ff640162080063d418308803008037750004388072020ff40170080a52b001994808404aa1400060802a9d01d6008004083735d0003d8805a082773f000234807e0800bc39fdc38801e100002b3122ac80c6080001d0d7880811a2b094403c003071401980801c8b004bcc8020085e633000244803a08001af04dfe8805c0802bcd0050f0800a080008991f974807a0abba1300000880820801079149694803208a0855000040801008348d10008a0800e,
  0x80e9b90047cc808a0801549096700802a10000614922bc80340803ae506c3848012201a20004e0804dc90019a480060801f9903d9f880140e6450003036c250000a0800d132dfef4801e0802267001ce080483e0970001208028c1019ee4803c0b391c0014138994017e3b59500530081214300295080b40820f2700009880960830e690000d4800c0800fbb14c3ec803a071eb0006601995c0018022fbc00600ce6c4000e399d58000608008f927044c8010348b04000c080213500573c801e1d1588004407b2500070080013903c5d0801a534b6c005a07cb6800464c9374001810e59400de2183d00054080d2e3005748801a0d8a4c003c109c7c00900800d6900a86480245c992c004c080006b488dfc807829ca8400f808c434036ad7c5980012080485b0007448500080443f044ffc804e0a9af80024,
  0xab28ff000008805a3562640052081bc3500117080784e0cc0010a0820ce30000dc80ee08374f90007b0804a0844e75000214819273ded800a0155988002603142c006408001bb18b00480201b04ac005e08000a308000f1022e7900ea5221bc00ba08001b707428081c408c0780070260dd80140153b0801000800a31090618805c07c6a0001e0829bcd00017c8004080010f2c83a4805a082e205000378814008df523000058807608016eb0136d4804e08000650d3fe08014982678021c059d80002208000bf0a2ec4801a080015d00bd3880180c85a800580805aef0004988050247148003a080187f002d3c8036043ab8005408013d5069c00805618abd4006a2faa8000d20801639000ce4847c0801b59044cbc8276080064d068458802808000c706e1a8801e080411100393c8018080095f00534c80320801a030f195880120ebdfc014e0817cad0001c8808008e696b0000388102,
  0x1b81b40036080095f00945080140802bbd08d66880040805297004c80809603c6e4007a56d9e003661082b4008810b51c0044080230b00094480486ba47c002808030ef00dc14800c171f6c0056185b88009c17816000fa24e8bc0300060744002001ad1400060823f3f001220806c0800a3d56b6d8802808002bd08e9c8800c0d21e0001e63405c00c808010730039bc8108029894002808001df4830fc8042080ee49000870809e1dad4c002203ec7003180800191b84dc0800e019d5400360b79680012080064d00da5c801c080f2bf0002ac806e33fe8000460800455098c3481ce8c70a800d45329d0013888d6c00096080259f008a04815a0815767001860802a081042100159c8024124eb4007e08043f90051788162080e2ab0004bc800e0865165000068808407a3e0000402f2c8001405f5100054,
  0x800ffb002064803008006fd003bc4807216a040008008a4bd3000040801c08008ad014208800c086b58d000030805c3b010800040800611278d908050080017508002390870b1009a08000430cac148008189d5400301309640024063584003096edd4001ec4b398001e01d584002408004ff01dc9c8054080273507958c86600803e7702809481841c755c00260807861005ca8800a077e5c000ecad5a8004c037500000c0800f6b068c2880080801b4700f988803603ec14000421e664001a08001b1012ef08024133a0800160802b130017648012080cf89004128806c0800a61006b408060024000001808213c5000930800c08008210163c881d608009eb013d44818407b024004808005bf0bc3f4802608016eb0010d8802e01e174001a73a7080034080254300135080488cc160005408006d9035718801e286f8c001a9a4b78005a0809f050020fc80dc,
  0x8002510501a8801e08443ff0002c48012080079f21aea8803c331e90001869ac200024080064d0be848803c26d720006c08007f7006d9880aa0b7ea0f00000480ac08055b703404485760e4ab00006080534b03288c801424a5bc00040800d03029bd4800c399144000e1542400036104b4c002a0802ce1038680804001bc000014028598003a0800241026d9c800c036b9400180803df3008544803c080030102b4dc805013f9dc0340080296f079be48068911c4400186939d4004003407400140308d400f6088cd0004608058a9001e848002046be00046b73054001e0fa2a8003008008150486d881e0447fa8001a3898f400608bea8400460800b15196608804a08003970218b4803c1aaa94001e0957e79000010827a027b34005c080068507ebe4805e0ad0b8001e06a25402b804419c000c,
  0x8000d301158080861bb0e4000608128d50004888034402600001a0803d7900c73c80103c789c000608006df7360e08096071d540032229430009641a24400180801d5d0c486480be0802b3d0014b88026083853f0001fc800661c0a0002808027a70014d0804a08133f700040c804208173ed000718802a08007f7018de480a220dc20001e0bcd1c0058080042d13a664802c08093f7011aa4802401d95c010606aea8010a0c91fc000c134e1c00180210dc001808a30790000ac807008003f1009b6480c809eed4f000014803c45581c005e463878003808090370033b880900801c190095688132406bf4014e080048100b1488062080279d09631c8120520f6c01ec080030100b7ec804e0843b19000230801808001fd011f60801e0861bc00280804ccd00171c80741a14cc002a08066d1012718800a088881d00006c801208002d7990a20805406a5a800a8,
  0x33ca44010a2533d8010c0800a49005160805601bd9c0282171010028856dfa000a608085a9001b0c8170080457d00089c8034080199900108c8026080010d029c00802a080663100d10c8064080014b08001e70b303500180d958400427274d00036ae64d4002a08001b70e673080024928bc00880866095000114800c0800293080049300a5b50014080440900ea7480ca08001c90082f8809c1a14b0007466e858008a0834fc30004ac8184477804020c2cf2ac028e0a3cd80162477a040006393ce8002e0800281317fdc80620800b29002338809c0ac150000a197dcc00142af004004c044484004e22d88000420eced400500823cab000dc4802a0802a01007378803405d7e0005a1d51c40006080011900c96080062edd9c00bc0804c790016cc806c08035ef002d14806408001b1080030100c33d017a4d31a801e00801021421ba88444,
  0x800089080008b0b39ad0002033b600024080064902336880280aa32800cc03b430000c080460300e958805a102d7400a8377a0c0320021724007e082ee67000068831808001af2bc708804636ec64003008011a100bd848006042690002602c32c0028068694009c080022d0aa8448042080260f0c19c880780800eed017298802c1fc19000040ac098002028f7c800220800329080044300978d000208003cb010f40800c0827d250003c8804c080125f001bf080321c733c00068758a0003a080042dbcb1ac823608005b300c1408010080049d028860808c08004499c071880dc191a3001500a50f0025a080d685001a1480a208002c501eff880102eb0a8003008001bb02d5e8802408008e102d3f0804402603800164f49f4000e08286af0001a0800c1691a8003c0801d21001810800406e3b8001408092bf0022a080100800175080ac0811cdb66c8005e,
  0x800fd1000ee0803c0619d80034080015d670d4080e0080051700a100804c18f2b80036d4ae4c000e19c5a0001008000d3080071301a341000808005d5047e30806686d874007c0806ff5008b8c80f2080132d419d08823e225b9400320801d7b000ff8801808029f30099b8802a08029230009c4803a0800083080024b055951001a01e68c001008000d302001c80020815da9001228811a080341900167c816601a05800020800679be4bcc8006219d78006c08001bb0bb390807008008ef0089d0805a58d52c004e0f8640001e0aebc401ec080048100cd8c80680800a9f05d9d4804e0814467000a40803a0810c4f000ce4805a5ca64801200800773076f6884be0800557050ef4807e030a60001e02473c0022080157f2854e0800803e5d00022898dc400080807eb9004db480c6080048b0203f0801827e8c0003c1e3cb80118081c3c90001388044112cf00070084395b0002108006,
  0x800abd0c9d80801a0461440046080013332f34080144f3a380016080033708003d7008f350080084e7bd000044800408003e524ad7c80320800761093100804e080024bdb4cb4801e15669800a00570a8019408004fd09d3c0827c080156706f83881bc08103db0010d080120829cab0007ac80940813e4001e0800ddb052698807a089fff700007c8318080049302318c802208032630043e080fc08001cd00c468801208017b911256c802a37df700008080f38b005860800a0803e0f003bdc8020080033d3cb48c809a080128f0011b8800e67af74000a1dbb48002a0801aad012e948018031a1c001808042530003e4801a08097c30001c0807e0800fad03454480a8039d3400b806719400621e76c000165d557400bc049cdc006408012c126460c81a408064f700fa14808c01c0ac000a0800095023460803e6e302c002e0f98b8021602c81400920801b550014a881c60f606c0146,
  0x19a8cc00640801e010bf04c800c080016781ae84802009466c01a20370c8009808040f7002318803a08000bf9a895480141213e4001c061c1400d274a990000c01cbd80012080035b9e5a1c8098080134f0f5d5c850e0851d1b000138801e03c2dc00380800dcd0fa1a4801c0800aed049b3c8032080099b00c3e0802e080112d0bc49c8012082ef790007e08030080006b026700800c0807735000e288002080107b0acf048040065f1c002c08016ed1408dc80c008025b109304c812c46bafc004c0829965000a8c8002082984f00017880769f4b9c002a01fb1800b46f6ab00012374ed4004a0802da901df7880301f5268003c080ba5f0001a0801208c380f000014805e044280017003152002f808001a301569081b0080013d3cd95081be094f30500001480a2056d70000a02913c0030019e24000e0800301067100811459ec78005e18516c004e,
  0x80602300732c80720800167013d28801acc36f4007e080838f003598800c157450000c072c58004e060e5c0042276268001805c1680006031d8c000c10895c008e92557800c6328b2403540801639000abc80b43b3eec008a1d0cb800e4cdc6b0005c0198e8001808019a3001708805802761800021986ac001251e530006043e490005a30b8ac005a46ef98004808005a7009e98808a372eec00ba080177b155a70801002fdf000443b3fd800522ebd1400a4022b34019e0aa660007e068674025c35778c004208078a10132a880a40801159070720827c0aff4800dc6767d00042042b94002a2b99f8001406c3700088082461d000ba0801e0801a2d000e1c803614bcf800d4236350009637fa0c002ed810080026,
  0x9ebac013c080042702a1d4827e080109d00188080340800fd3007698801403bfb000940805617001f3880060807f6301760480360702300020080116f0d2d70801802d02000120fe6cc0030032ec4030c0e7cac012c08151e50000dc803c082e15f000104800a08006a3bd6d20802c0812889001e6880460800c6106bcf4804a080026b00fe78804208003fb00a42c8018086d3cf00012480700814bb1000dd4804e078fd8002a080004703a14c802a08693b500003080260247840142080022300d740800c08003010074e8807e087ef5f00003c809e58487000286ffba00054080037194d148801a080207d001bdc801e12e848005411e82000820800a8508174480ce080028d596bc0802e0244ec00600805d4100056480c608001eb15d8d8827608106c7000114814a08133910003788006cef8d4000879a1ac000606f5b000960800a6fa8171480280808f690006b4803e0801a7d0015b8805e,
  0x4b9c0001a08020c3000e2c806a01c938002c033160001e08006410087bc802e080004f2771888086037acc00600812d9100028c804208000e50af3e88040156078004a08038570028848112856bc000563eafd4004208002c501a75080180803a870018a0802e08001f7014664803c0650ac009c08005510ed15c81ee0800dc96e8af881cc0800ef942a2608056080018d00a58c805408072c7000dcc804e13c9d0006c08fae8005e0801607080ff48018082b33700015c810a08007617bdc28806a0801ad500b34c81381165a4013227c570001408021dd0fa3d8800a08001bb0800407011e75001a497c00007c172308004297d7240008032b3c0010080036d447fe4808c038b34003608020c50012d0815608001c9143dec812a0a94d000d822176000b43df0f8000208502f70000dc81300b5fd40038b62f9c00c608f288002a23b2d40108,
  0x1fec0001e06f44400200803c1f001ffc809c085c0830001f4800c0806697009994804e0460280076080a2b300027c82ca080e6d500238880020b94c21000004800608001a500b10880340801bc5006120806e8a6bbc005208456d1000060803208000df080026903701d0064081b21700015c80327dfdd003580259e00018289410003c0800eb707bca88038080118100a618802a0a2b4400b20800e270accb080080801115002fc0800a3ed7ec00180800907001e9c8020636694002e0800ceb01d6a080140803c01062728803608017412508d4801ea12cd000900800c7343d71080f61675e4005413c18401ba080375d00142880a40806887008260801e21d90c001203ddc0015a33c234019e08000a3162cf0831e080010d52f83c805a0800bfb133260803208001c93cf244805e5aeac000785681d0000e080015b08001fd00de5d00662c29280022081e5b300075c80e6080587b001198810c,
  0x80fef5000a24801e0801eef188818802e08003d109e10c80500801c7300b1f4800402bfbc003e0804bd90094e880040800017080001f0a329100a439434800820892bc7000054800e2edea8002a0800eb90873c4803a080136d0330008240068280005a08034ff00050480025550c8001631d75401500e8a04014a0809eb30001f881b00800c617510988014082fc710006e080460800593004434800e0303380030116078002a081956b00013c80060805f5d001f18802a082fe1500005c80285833440026267c080004080c775001f80801e037ee4002c0fbad4000c1a60bc00e85adadc012e04c088001808e135900003880ea71574404d474249c00640384fc003c080023b0f9dec8006d74990003c0800abd004b18803c081618f0000c08038cfd2d0000a06578400b60806dcd004d9081ba09b70c000821304400300802fed0027c48016,
  0x86a6b50000308054067248003e0803bcb0003dc8078081f1830000d48078022184009a4d515800380a5206700000882ac08496c30002b0850401be78000aaa3db400120801ad702be30804808002a5005a60810e4b90b4002a7b5a30005a0fd65c00560802e97000af0806c0808233000b38804008014332ba7188006082ef9700008480a4166dfc000a08008837ba770801a03338c00180dd86c00161158c0001a0806079026d7c801c082ce3f00009c80747b72dc004608f0b51000060801a6ee39400164c7a0000d2080091d002c9481886abf8c02220808ca7012db881cc080856d0042908018081a97b000240802608004bd0bbe94801615451800120d85640044080be21000dfc819005bbe400c2080443f000368801e314744000a179d18003608002230cf1148066080000b23e4708030080325900bc108072080240511cd8481c41a8fcc0018,
  0x23a63c00360810895003990801e0816efd001b5480060a9f98002408baa0004a0f5c84001608030c7005fa0800e0817d89001b4c80463375180150080833300025883560804205001984814808045c70283ec820033158c00b227fe28001e09ee14001a0515c8002a080215b0addf4802208001192697f0801417a05800be58bffc00f82499f4000a097d5800300fe8f80030c60dc8000e5d1f6c00780801f85032dbc800a05c688001a02587c001e06bc68000608006fb4491dc80e44790bc014205496001b6080043f00488482c6081635b00044881961f8c9c003c08001330abeac81380811fed0026ac806e080079f001d38800499ee500014024878000639cb8c00520419b800500800a6300b64880060803daf001264801e0804327001df08028080239503eca080249b7408000e08148af00284c8046,
  0x73e3fc0038585e440082c6acc8009e088cff90000ac80ba2111d8007c08273e300006082540801e0b01694883fa08394b100051c806c080c9e300585c80120808bfd001188806e080023b03c61c80180812d0d00288480ee50442000f0853a400066556b0c0008118dfc001685c6380056080dded0058cc80060800139080020b0fd581000408001330d8dc8801a081246900016c804c0800a31010dc48008080110b002894801808d8c7100004c80120806811010798801c9335d0003e03622c0028080017f0f3cb4814c08002e70800448696080058f015f80800a08012c1000fcc800e0805435003a10800c080006108000ef034e590058080092bc4495880020dd0d4005802feec006c08001fd7f92fc80a408002f500b0b480960d2808000402bc80004248bd2400126aa41800d40800dab001af0800a0853f6900024c807408771350000dc807205d230001833c4a0002a95a6dc0058,
  0x80051b0df1d880180802bcd04e0588010093dc80018088fc8001208024b50043ec80069935880086080bb2d0001dc801c0f1af400440805e57004c4c819c094d7c002608051cb000f88823e080006d051e34802a01b1c801082f278800023eb7b40432067190000602083c0070080006b054f848048080152500db6c80300808b07001adc8062146d10002259d4ec0078080042d0e988c80a808031910015e4800857e824001e68f1a0000c0808cf3001b28801e39526400d8081ebe90009a4802e0803df300198080180800067022410800c08580910000788008080549d000bf880220800fad1264148062d3a3600172080082316dfdc811608029c3007d9080ea17b30c005808040bd013fec802608982c300004080ac080263f00796880c83d4de80028080015b5ffe3880786a9fc8005008006ad09017880041e60f000180885c0001473ce58002e,
  0x803ec502596c801e0800d2b009d40804607ab44000e080109100111880523e4384002408011a545881480bc0800679046e44801023eadc0006080009d08001df09067900142000005bcbf60c09a03d31400ae1432b0003c0fc528012c15228006ae0801b230665ac802a080276d031a10801408008a506cae880220800347052a7c80062883180002080615500f5a4801c398fdc003c0713f40002083c7b1000560802a01a99c0036080039717f4a0804008039fb01fda0804e045aec00d40800c6d0020b480e401fd74001809911f500001c801201a6000060af0040006a01c3ec004a08001cd014158818a08047fb000aa480080800599038dec806608642cd00003880420803c35002b4c82bc0a782c00cc08034a50011c482b4517a8c00100805fbd02367c806e08013eb00695080220800fe9135414807e0800455080064d003751003275254c001e0801087039ad080362e486c0006,
  0xddc10000c0802e0301ab3880423f3b1c00500955d2b00001480be08001c900ade8801e0800e2100452481083573cc00360804a0f007500800c080658d000ac88030080011b080040902653900380805a7f00030880040b88f0008c916508002260849c007e09fc780338047bb80166081845100021c800878e42c006403e91c000e080968f0003b8804c08029a10512d08060094920f000030806e080285d00109c805405b0ac006408029bf0012cc8038081442500070c80187e72f40048414ed4017e521808002008007b52ab3c880100800a9722ff3880840801db701791080560a4b2400040807c3700c054801e44dde0001e08003d10117e480aa01c97000fa081895b0000fc81880809b7700235480041b38f401be31e00802b8d00b8800b40800137080033d02b7f100a20801849002bf4802406f5bc002e08009a955d0b8801e0a0a5db00000c806008022870068c48008,
  0x8168e3000d208170088e3df000080800a5462c40048080178d0014dc80320b0c9800040804b3100ddd080c20388fc002408002e7399d6c806c080127d07d984803c080049309f424803008014e700d62480161513680050086638001c0c5df0000e0801f490079948018080199307256c8004415efc004e08000131e0f00800e080341300061480220808a49000f6080d208011c328815c86e6080c36500071082100814d3100031080300800b290016d0807808001190517c0800c08067790035d8802405d0a0002808004a3078f90805a340af4002002489c0028080011b080017f0b7625005409d809100000c80120800257044d00800c114e580012080003d045e04804e08006df009fd88012080103f00282c8002080028d021200803008021e903302080400803701000c60801a6cc7cc0004081756d000204805a099810004e08001a508004cd018a75003c085988100003c80500dd28400760e7d50005c08010f301ad888034,
  0x87621700003882a41c7fd0018e4a36ec0096080092f001e588030be3c78001e66b1ec00220884b090000488030081d077000108805a0819f6d0015e4804408018e5015c34800436015c00060839b5900016880120800167481464807a46ece000524bc93c0272919a48005a08002ddbcc59c8016080033d12e05880180803299000be880c807275800820800e7d012f54830202e010021a0801f9915fd2c804808074a7001e24800e0801499046c10800a080005908004b106f4bd002c080065523330c8196088dedd0000488066526fd40020bb426400062a6a60004003e46000300800dff0021c0804e895884004a0801b410638f08060080375d067210806a06f20400ec2f99b400a0081ba3d0010a48026083dbf700024880280f9bb8000e080227501b96480062b54a000dc09b99cb0000188176046bac01360800985017eb081d40800035080010d04738900480800ddb13ac88833c,
  0x88955500009080120800e3505241c801e04239000200824c59000430802420de38006608007550040cc803408053990259748044083c65f00016480be0802f6f0176d08014080015d07f77880067c1ac400280800529012dec809808002a10dd734806c7e992c04320802c390017e082ee08a6f5700001c800a080fd2b000270802a08436df00017480965f0310001a07f774009a08051f7001878800e080b4b50002fc80221167a800420a46b4100000c80c00800ef9271a64804ac60af000460811e9100060c8024080009724bdb4811a0803373001f08800804f0880012080d65d0004b4803408225eb0003848078081057f000a14800e08144e90001a0800a0800397084d448006035e800062038b24002e1e25e0000e3b68f40022080003508001eb315c01002408003f504dda880420376bc003808034ff00125c80520803805038160801eb7179400120ce04000140823a830000c8805e08105d90004bc82a2,
  0x8330c10000f0804e0800ec339366c801a211ca0003c05481800d6080438d0076a480141b80e4003c08003d708003fb006d7d00460800a310218d08096080114705ea6480f005db0402dc0804be30015cc84760802f7d016220803a0801337037cbc806e08000b50800287047631001e0801aa7058afc801c08099e500033c802445cbf4000808001852639e4808a08002090897108046080042d004704800c0802b4f0c3ffc8020080571f00aa8480a8081c4400c4080040f8e6704800671f1480068080229f04ea1880160800053099264804a082487d00060880180a11e3d000008813009a2559000018809c0800b51002c708318080148d001c20822e080413500a38c80320a44e0029a04d27c003c0e134c003a05bc800014055948003c21c260002810d310007e43e36c00021216f00018083a11b000260809c08019ed005a28801e08001b108785c802a03e9a8001e04cc7c0012086f7f90000288004,
  0x8029ab000934806431f50c000618a03800621596740022b0d0900212082961d00022483b808a21c00240804417003da4803094da0c00202547ac00180817281000554802e0800503023f2880500687b80004080057704eb40807e0b0e8c00b4574f2c0002962a38003408025f70109b0801e0800c5f01671c805a0800b9b04908080080352d0001c08009ad067368801803a488001a0809b8d00fe2480900800d2113a99c81620dd8d000a208000f15d0e6c800a08000596b50f8800e0bf0bc5000004804041598c00380800e2101264483c608000490d3400818408002a10135188014153f50003401fe78032c2798b0004208bc1c000c083406300015480044957a40018080564b00aa0480c002097c002008020ed01f69c80101b5f4c0024080cc590061d480302b0284001e17b458001a08001370de9c4803c0d2094008e,
  0x14a37c0018080012519fc54801c080189d0033cc8044080607301b02c80b802604c01b84ccb040076a140f0035c10e3e801ae0678cc0002080a229004558810c080107b006ea0802608004ff0c3c7480043c8154005c08027a7017054805a08067ab0003e08004080100f020d18806e066584008e0c102000866fc34c001e08055390034e88094084e1000142b9028002a08075f5013b74802e02e42800e608064db0002e4800401e1bc001e08382c100004880080a9c58001008005cf0c847880180801741003ee881a005a81804f208001510229648076080061f661f6880300802af10c77b880cc08001df1505a08062cf662c008e080b14d000d8080420867b8900012c80da0e16c800721830c40012098bc0004005d54000180806d390039f0807a5e5484001e08016ed06bda0805e0802dd3000a2c8072d620c001d60801945000fac8024,
  0x8152a1001ce08240647ee001e006d92000260805b2b00358c800cba915400043f5424000e08009f71b8b4880180805d0b012da880280801c55006408801408113000480832dd10001a080240800f2501eb188048080c253002498805205b86c000e087d759000038800a0800f5b065fdc8014,
]

theorem S0 : RSFrame.seg 52065092000000 52065092997460 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510504514100514104004514410014410104504504510110014110004514000504104104014514114400404010510104110400510410514514404014114514514554154555145555555555555115555555555555545555555555555555555545155555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545545555555555555555555555555555555555555555555555555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065091991808 0x0 D0 7612 = true := by decide +kernel

theorem F : RSFrame.finOK 52065092000000 52065093000000 52065092997460 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510504514100514104004514410014410104504504510110014110004514000504104104014514114400404010510104110400510410514514404014114514514554154555145555555555555115555555555555545555555555555555555545155555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545545555555555555555555555555555555555555555555555555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065092 * 1000000 ≤ n → n < 52065093 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065092000000 52065091991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065092 <= b) (hhi : b < 52065093) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065092 52065093 RSData.cov b hb hlo hhi
