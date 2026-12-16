-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065102
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:50.085026+00:00
-- url     : https://prove2.me/submissions/75f1fc41-780a-4fc6-8ba1-17112748848d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065102. Every even n in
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
  0x81bdf10006b4835a08007db090f4880d808063c500157880ae080016708001c905817d001e08000ef02f34080b408acc5700001880023ec2e40012ae42100024b88608009608001cf008164800a080016108002bd0496f90002028ec4007c080387100051c802c17bffc00461000049080008b0ae379001a08007eb5e858c800a0802683041d008086080d9a5004ff4802e029418001e2b920c009e08018b912a3a080a807b89003a0031230002a2bca64002c083da8f00014c8306081718b00063882980618a800321c79fc000c080008302971c80100e211c006c121cec001e0b0ad80036080759700177c801a08001af3c44a880049280500026080a6bb00592480900808f690013e480280802eb704386c801808002dd013134800c0801345019e2480020a9792900000880c40801e4f001d4080020801dc5001784802808000fb62e65c800c0800059d12014802008006f102267c807201bd900060080406702b1f0963c,
  0x9c4ec00387ce31c001c9e77ec001a080364f004c60806a0826d400303f25440012a861c80084080438d0513c080320888b9d0000c48076082f0e10000f0800c42082800240800295c9d89080480800e3b10338080a43553d80010c2cec800080800dff030788802e080010102382c804a0804369000f88800a185f6400180808a790007d4846a074b0004800800191085600800469bf88005408003c7a350f08048080001390c840c01e08107b700044480063cd098000c1966e00006c34dac000608000951a69e8801809ba18001e08000ad080014b17b20d00500805c87025c6c8018c937b400121475080040089defd00001880541a93400006b4903c003208054550054d080a808031f7009800806c080f42100192880fa47c19c000206c79001000280b00098080062f01720080be08000a7091f14811c085588b00016c804c080080544d66c81bc,
  0x80302300226880560801381040664803a0f19f8008c03f7700006088b14009408082f9003d5c801e32b500000c080010108001d30150a9003008e02b1000018802a04da2400da7f4c80003411f6b80014083482500013080360748f4001e080022d009a5880340803aa5000960803608074e1000f2480083000f401c25e3de0049808001bb038ed082d449c548002440bcc000240a36080042086d6c00840801541000aec80a80809c490011948084154ee400080801d3500debc8012389ce0002a0800d8505d304803c080061104a45c800a080dac3001680803c02794800982822f80028019c9800300802a4f0007f880207a8c28000c08001370246108042085ef6100008c804808001a500a87c80885cf4e404ee3f5c50000c08077e9000748813608007f70315cc833e080095f003910800a05439c003e33934000180b4df0000a,
  0xa12ab8003002be48007806abd8000c08002691555808024080181300a3988080087de4300003880345f9010001e0801723003e94808041bc1c001808c379700005c806a48c750010a30da24021a0845377000048836e08020fb00a2bc82e20800a75002168802e0808f2d0071f480540800cb9016e0c801878318c007e0800283016c68804a03b17c00160802831010b18803602fcf400060803eb9001d40801e094d42d00000c800809a330f00001c80060802f810021288034613c800026081d34b0000d480a205c71000ae6045f40010b3be9c005a08003970065408030080102101b1e08006080062305121c8050081f63300013481d4087c08500005c810208005651e9bc882da2f98ec0458080b963008fbc8046080281b0023b880060802185002c7c8002080059900a988805861f728002a08005d1950e5c801808011a1000ccc80368e48f8002c08000a701fb108030080015d0302508004,
  0x803f3b0012848026b958f800a6082537b00098480500807dad001d5480e40d5154033a080153d0ae270800201fa540034080010d015cb480a8083c1730000b4802a0800233024de0807408004cf0f2b28803408020c50a16d0802c0802c0f009f08801208003cb150c14800a080017508002830453c1000205e69c006a0800611007008804e9067a4005a080246b025368807809df2a500001880380260a80010080232f001338805c109120001208000a3160db4806c08040910008a48208391404001e080909500058880181179a800140803383002b40802a0804d8d0003f4807601a88000200895c001d211646c03b00801231001de4811e0800bc303a200818e085deb900002c805e080186709d728805a0807af50059dc80320803dab00d130805a15bb4c001e080303b04c120800c08001df08004bd01f469005801ad78000208a884007e130948000c1450400010d943a0003208008f9c37574806a,
  0x8051f7000798803c0808c0b00a350801e57ad9400140803ebf04561c8066440d400004080035f0a954882c6083b5a50000c4805803e2d4016404231c002e080024b129bb8802c4e3880001008023ef0022e080380805e73000370830c3f527800ee080152b01f1c4807a080074f6e4da8801203a3c4004859f90c000a08005293c2940804808005c90ddbb08002442864004602baa000860803a4b04b8cc802e0800f4301d688806c081e4f9000c60803e037984001e76e388007c0a08f000f06134d0006008008c30034b083d8080bb6d0004e0807821a350004a080478300302c801008af7dd00002480608f48ac002c06afc40006692e48004c080019100d98080f8080099b04b1d08070080391d002df0804a08042070025548024040844007002499c0038080f791002bf48016080026901ed98802a1e636c0008180c2c03cc08dd2a9000074801c,
  0x8080e1014cc48030080ea7d00387c803608869b30000a88060080187f0029b8800202cc84004208006f700fcb0800a080260f01353c8066272c7000300837561000210804808000c50eb1408030080119b0b8260800e08031ff038974803408054d1022a6480420800be10033188066080026b08002a50104050050c55d0c003a083cc250000788098080f06700027880a808006070678b880fa080008b080009702952d0276065ec8002a70dbbc041c08003013a2b0c805e0800e17676170802c020168003c08012d123e780800a6aaa3c00260348a00066082169d00032c809608012df24a98880160823e4300006c801a08082cf015ba88064080004309ab00800808240cd0007108022080094d2256fc8002089f2f300005880400801d9503ca98804808006831f6ff880d408043330011b0801c08003e5087528804e06f65401ec07d334000e0800d8108fa688012346c4c001e0800fb3001ad8802e01cfec0048960dd40014080cdbb002ecc8166,
  0x61b4ec004294cc80001808ac7b700003080540800bcf2adc68800608c4fc00360805b1f01aeb0800208007db5b345c80340827f9d0009848006080090716b678801a0aedfc007c080b0e900219c8024db8b7400861953c800d81feb4800040803199000a80800c080619300b388800c188a9000500dbcd0003c07e958001c3f57000144451608007e0800751006c0c800e08003cbc8116080060801c3d01d254800c080451100b74c8046894f30002004a630000a08004cf2352b4801e0800773178620801a09982c000405610c00120fd140002408000a70e3fb880500856de300003883f60f958405161720c0001c099aac7000018802408000712c9040802c08205930000988012080046314369c800a20d87000024988fc000c083b1010001ac800408000df07f6448060378f54009c08007370075e4800e3b5ca80120185788000a,
  0x2b72140038cdaaac009408028f700375c80566949d000a60801145008f1c812004ad0c00980c330400120802417045170808808007b51bcea080020800a7b002cec800c0281bc001235692000a20800407b96e9c812a027a38001e1a3f4c001225eca8000e08542c005808003f100882c806c08187c9001ca480780800ec3002f648056084929700024881a810f30803800f79e8003a09ed54700000c80020800c0b0da4208036024f8c002e023bc800fe1fe57400100800f6b3dbb94801a082d9fd000938803a098b65f00000c808c0fc82c017402515c004831c804004208002dd126140800647233c006a08018b3001c20803008029e90c2d00800c4776d800180284b8000608001af012534805408017ff005c4c8078034974009ed29e78001e080035f0a360c817a6540280474080028d56be4080460812faf003a5c8018,
  0x802ea503d4108008080002b416c80805a0810f5b00011c803a0282a8002a9ae384000c05361c004a34445800969a29c4007c080337300a11c808a615120001208e914003607e3f0003e0813ccd00081481d2080030500a2308276080127304895482420801d3500e00080ea9b78bc00a008001c90e4b648042080368f0113588002080089b001cfc807c02526c000803e88400300811dad00062c801e0804ed1013240800a085860900003c8050560cfc004e080232903329080529af074006614b80000080800397416ef08046080788b00030c80120804a0f0039c0801a0338b4003608016cf04e9e08064081245b000e288054c1c950001e080410b01d97c807e080107b0078188038080116f291158837008000bf0f32888332029074002a080019181abb0801c0a1b68001e080010702190c809208005ad16c2388016d795ec00140800e9b215bc4801c05bd64003c,
  0x8027ef0086c080121f007c006401dfc40086386d98001008023d5027768806c080158f0234308084aedb4800ae080023308520c800e03d5b000640804c7f000fa880740801ad506d820847810d61002825ce89c000e080a00d0003d0803c87ecc80072125fcc002e3e164800780390d800180a5d08000e080035b008b34800608027c50196f0800c0803dcf007dc8805a080010db500f4803645c0380060284218008208025970786548126041d1800080808587007498800c08002cf03db20804e080528100038c8012080219700afa08030688880000c080169711181880120942340010080095f155b2c801265af00005c0d6c78001e08016390719548022080444b000a68805c339f50000408130e1002e3880aa08303410002ec80b41a4a34012c0800481148fc480ba080038f00758081fe0808ad700026c80300f2bb401f62782380054,
  0x80bc9900049c80161cf3200044082d6f70001b8803c3d496000460634d4005459286c00e61d31a0015408001d3844cc8856a4afb8c000e0803d6f0296c880180a76a850000088022098ae5f00000c8014cdfc0c001c080408701b51c8002080653f000f10800c08161a500012880b20f20f400f62d5ef8001a05230c002434f18400400804831005454803008001a3487a64804e080008b34c83080d43ded5800a8080007102f468804603dc5c009e0800c5b0076308060083dbf70002b0807616bf9c007a0808dad0002f0802408005cf12f098801c08000a30800445026791001a7e1dec00c4082ffe30000b4805a08000d30210c0806c080478301ee28826408084470005a080e608008bd0d161482b601d9b8014a0b4cb4001808001cf09fe6480200814a97000334801808021350063a480421508b0000a0809a7500030c803e091d5cf000020804808078fb00e6908096080afcf000c4c8012,
  0x1fe580036080359903751c804869ff640070080009560b40c806e0801b37002660811e037bb4059608002ab08002ef006a5900041be430004e62c244004402b4d4001008072d90003e4801e0fe430004408006d900af588030080071f009bc881a80800b9b006d988050824c98004c080008904b3c08002082308f0000ec80f6082591f0000b0805208000b30152ac80260803cf70005e0800a89ffac002a0313f8000c08005150085e0802604fd44003c0825507000dac8048080026909631c812a08047dd000ca880c8874f8802880823f770002d8840c0805eaf001500803008030290703e0804e08007571ece7c803e08003f111f6388042076b44000c0aa3fc00280e0d6c008408005fb0035948062087ad77000050804651129c0008d7feac001608010930142088026217954001012c1ec001807d5d400900800df34c0bcc806c0800a672612f480d4080259d00584c8120,
  0x72c30031a1d6d04006608c1513000070803c0dfe2800100fceb8004acaa3a4007e1818e80018081381d0024c880586b7078009c08018d70024f0804a0b8ae4008e08019450030008030080380b009120801e1e04a4003c0887e39000024802608008232a0b20802208014bd1c196480143769840012069d9000421a6e1c006608012b91e85c080fa0860a7300003c80cc2895fc03b608071cb01670881e60802b8d001acc8160081027d002d6c800c080472f01524c80140805c8900038c80221bf16800060803b89027594802c08037f30011b4800a084d2e50002408020029e00008a0800821abed4c800a080001f080006b090559000e2f3f7400308d1094000a080a4cb0001688026080f9b90007ac818c01ebfc001008004430d10c480bc0801cb700214c802e08058730081f0800e08003f11ed9dc80045846dc000604cbc0003801b5b0001808044bf001ca08024,
  0x1d220001e9b00040080080254b0080d4800c02366c000a08006a3cd9548800c022aa0007204055400180862fa500008480120812ed100034880481564080098080d06f000268801e0c80ec003a32dd98005c0800047080006b058c4101a41932e801fc0803277006d8081be082ada3000524837204bbe00030096c4000ca1c03a4000e04ccd0003a080285d0075cc8020d7b09400280832a290004d4803cd41054000e0f9b6800180aa6a87000008803a08029650112ec802c01a7a400880800685094d7c8018080008908000c702d78d001e1c0e000012080597b00060c80140804c570129c4805a0800199017500800a08096310003b481981bdf14013e04aac00050147c20002ecc12540006254748002608056ad02c2648006268060002223ad8c003e05c620004838c030005a0c8c5c0064082287f0000cc8312,
  0xd1f7400303e0f2c00c415bf7c001a5da3180054060b50001e3b3ee40006057aa8000c0800cf100329080760800713005334800208058f9001f6080640800dd508cda880920818d400280a26b4016208000890d326080e6adb74400e808009ad1579148186080056533f348812008006d3002268836205e2ec000c0804bdf000884807c0800049087e7c800e0977180006671f5c00aea02fa000360803fe90067b48046a9dda8004e08000e5016044805a1498080014215c50001808002871b4000802804e87000421b2a240018dbe94c000e080a6d5000f20803408de2f50000788080080078d04802884260742fc00a0080040f1fb24c8048082f4530006b481dcbff984004227a0a000100800dfd2b4d0080cc0936ec7000018800e3be294007c080276d002ebc80060804c3303ce58800c080003d080004904be11003c086f88000c,
  0x80815900f6c080380800685012bb080540802d1f077ff8815a08031090005dc826408009c745248480a2080016709f438800e66ca340054037024007e080adcb002c68815a08116b30003e48030879a440044a441c4000c08092bf00072480785f4584000c080036d00482c801c0838da70000848002094b01b0000108012037bec00b20800065026fe880140800be1149b0080a00802a01016bc08098058c3000120929221000014804608008f902616080cc0812c1d0001f880eaa4b644001408192130000a48502633af800c08bfa5800380febb800061a9eb400100800d790128f4800c08649c000872cc5c000a08077590002d080c209c0cdb00001c80900b2ed40006080215b004e40804e08001e711fcb48052d4e800006c080064d0c277880ec01b7d0024408101a5000468802a0800a5700279c804a0858a8d0001608024080179b0c83988048080013308001d312807900340594600056,
  0x82f303000204808608002b3080033b006e0900422dc08c00180317b40024080015105df94801e0812a2d0010d0802e9a149c00b602ea08006c0804cfd001090808a0801afb120d6c805abc5a78003c0f3bf0005a082d3eb0005a4803c080cbe900065c803608e04800100804f750077b880320d03e4000a2af1e0002cca3a18001e0800dd31efca4803a080336b0025f88012080028109d434800e099418000694948c00d2072428028208021dd0e92b4820808023a7004ac4820c08a8fc100005c8024521854001e080204d0007a8803008018df00819880040a86f0002602df64007007125c003c03dbb40084081e76900033c81c20809b77004b6080420800a3d0032dc802c0800607070b148018080015100c7f4800c08146cf000cbc80180ffa04003608003b306bd208040084c39900036080da69394401660804d9502bce080c234ea84004c04b8f40042,
  0xb4d580004039fc0000e1c544c000c06f3a40022150468005404e5a0004e0800c0707bc3c805a3a3ef0000c0802e5b0130688014080015b036730806c080a1b70002f8800a0809bf9001fa4807a0800971027490804807682000b8399e70003c080092b0431b8800c145320003251f7fc0016941490001a0cdb3e700000480960801bbf1626708082930aec010408193e70002a481000800d690053c4816e08018a70f62e885220837f4500072c802c0800e35069be4807808000d308002f9031085002808007db7dac3c80020d9f58005833e388001a5d404c001c0800191115d1c803c08705400323c85d0001e0805585000c5c80480805a9500100c8004080fc4007a24e528001c08001990800329016831005c0b4b18001e081f7450006f4803603b4b0008803f480001202406c008c1ca8ac000a02c910007808004a980c4c08006,
  0x80146b1c06388014083d4ed0005508054033218009c05de300154080c77f000708805c0807edf00097080f60429f402ee186148005a0805c510003f4802808011ab0e8bb4802a0807159017070807808011a73d3920802a58fecc0014080637d0168c48058080085902538c8020080e753000374801608a4bab00004880060b3a240032b8f26800b8b70798001e080074f00bfac801a510fb8001e0802f7503659c80460800ce5224f70808c08006d90022d8830c08077cf00c1c0825008001516b4660804808053f502c550808c08001390e4de88028057588002461cce000c813e250004808388fd000040801266e39c0016081191b00015080303626d0000e080ee73000ff480368b4b480016098f940072080010f030858801e080040f0d57a480c2031e38001e0811cff00351481d8080492b000744817099281c0028280b9c066208006f1045c38802e0807b5f00078c801a,
  0x37d22c004206f558001808017f5003ac8801808f7c5d0000188008b26498016602625c00a40803a6d00522480300804357013b14802201a910000608019cf003264800e1a0d68004c087ed730000f080181e16e0002420000050800059671ef9003e85b584003410f8fc004436845c0118037b8403de0627c000ba024da402722b2f88004e080030500f55c803401a45400920800a5703b740800c080548f000688807608000590283d480260217d000420800e593715fc801c08000e539cfe480329c91d000240830d61000278801e2e49d400161f1ee0000e7be6a400dc01ac040008082e8f50005ec8076023730001e080008b028bcc800e089d12900005880300801981001c28809408005f3484b3080fc055c680038975e1802f80fb6b800202709e800787d04380012282fac000608068630038c88010,
  0x949a3400024b94d800400800c258eb738802a08000252b5084806608001b7953ef8802620f1340070083058f00009c800c1433340054080159b22c41c80d82eef0c0008080202902ca7c801e0a76f0000c08036af002948801807f35805980803d03000ac88318c606180008082b31b0004d8801e080276d04d7c4807c080110b0910ec808c08016bd00356c801e0af93000060936f5700001480400801d630069fc800e0806467000268804c08529a300003080b40823c6b0002b8804208008a508567480203568f4000c08002ab1722f48004087504d000024801a080e3c9003d30803a559b84006205f66800302600a80078221648011808003f1003a38843408002f5010ff08204165238023a08017d50074cc801c08006cd00750c80020a8a480004308a30000808016750ff5c08016109914000e08000ad0312e8804c080a2a90026a0800608013570558fc802a08004198839808042,
  0x95f53800120901db30000248036081e9250003a8800208029a700082480120528b000107a5890002069f370003c03fae80004080da0b001c508012d48df400981d983400280808ec7000c3c80080806fb500a10c801e08e040004e0800265024acc801c22e9240042ac3c38000e080316702866480c403585c00e007138c01507dbdcc00d608162df0000a882183cf60801c6080181d00b79c8014083e7ad00007480ea080133705af80816e41e964000c01c304003c363cc4005e0803b4500bf888078080d715000fd880380260480022028644003809bbf4003a0536d0000c080269b0bd768800c08011a5005e20801e082a9850001448056240b1800a608115c0218080cc0d0017fc8198082830d00034c804c0b4114005a0389400024089a8dd000078809601e5dc038c08008050113cc802a0240e00052,
  0x34fec0005c058778005a0995323000014803c091ca25000014804608001f79b66d080e408001a308001cd065f29008c862190006a09c5ac0030080077943451480500807771000394815408002cf4afacc800802f7c4001608006fd04a688800c10000352117a0802c085c8450001588046955d340002080035f133468800c177ee00016072324001219dd3000920805d1900121481920c0238029408000fb080017f041e61001e080060d00fadc80a20816361000ca0810e08877c700001c803a0800bdd001ef0808c56b0a801ce02875c015008002cf39f91c80f6964750001c1542d80006518d3c001e25d610000608001c102052c803008005e70ae87c8042080e90f000120802a08002410081248002080008b08001c90901d9000c08000b3141df0802e08016db014ba4800c08467b1000054800c08baac000809e44c00dc0803a13006da4801e08016bd04a5e0801a0800e4b0d4d1c854a0885d8f0000488288,
  0x8010f30034f880320800b3f1813fc8012080069d00950080540810d21001028803a08301810005dc801e24cc78003c0800b23080f7080020775340016235b0000360801e71000f24804a0800071080010d116e0100dc0801697004e7880c60335f400b608016f70058d0832a1510ac0186090370014808336310005a0808c08018c7008188808e080070901adb4801407d854017e08009430e9aa880aa1c8a6c00360800029080003b0768c9003411ce2000300805789002880801a08f300b00001c801c0801de100323480021455b0007c08008830111a88018423e5800b608083d70006c480040888ae100005480b40802e6f00071480d20800c73006ca8801a08010250016cc800408000ada34f6480140801ecb002fb48016080025701a0b880bc0853deb00022080cc08430930003b88010160fc8012806b7f805327909ec0024035fac0062080254b052d98800608007c949676c800a080009508a978802604a474011e,
  0x800277080042d008e3100821e9f9c00500800e1700ab2c801249c048002a08002f503424c801c08625c003e42284001380801c8100c47081aa080d1b10005ec82d608019970029b0813636960c00181000013080003b426dd5401e0275b800360800cf7014814804808007db0c6774801e08004a32f55c08042087475b00003c804e0455a0003c08000490800329031969002acd98e4001e08002090503e88020080007f0ff338800a0346a40020054c34005a08003fb74f75081260804bb5003bbc8028080ecd70003e4804a08018370009a080283d4f700014080364d069008806c11ef90001c08000c708005c90398b900420806ff5002a3c801e08001cf08001df08b9f9008ca85b40041808008f900585080a808002b32ae7c0806c080456100b6b88164020660023816ed500032084248100055c801008004c105c70c8042081c69d0004c880240800b2db7b6a0806208012af0017b4805211cad8000208088f3000acc80420825bd30003b08034,
  0x26b5a4003c06397c00a80800419675ebc801e91e65000d0098d30010a09d34c01e67fd87000ca25f11c017c0831ced00005c8084082701900019c80960803bff001eb080226cf84c008406f234002a7d5710001a973cc400a60800cb5021b70833e0e8f5400304081e4003c08006fd3879148028080283f0315b4801a0ae4b7f0000088034080003d08b290803c0f81d8001208027c5000ad480140800d1350ea0c805a1c89b800460804c07022a7c802a03be980008163b0800161a796c003008001d3080025f0164dd005a08001bb08002f902d589052865b6f8002a0cc9fc004a5280b0002e039594004e081c6d50002e8800c0800107addea0800e08061ff01aad480188ba7940016079248000828d878008e08051f70005dc801e3528c0000e4147e4008808021b500b2d4805408016e10021cc826008001b101432c804e,
  0xbb87300016035ae4001407fedc00be080003d2060a0830e99e254024a08004450077108366086a36100003c80026cf5e00016097e6c003808002690a08ac8018081ab4f000224800603b6c8001e86a254000c080139301208c808e080011b2b9ba8802603a15c002a080033d1bb648801e080179500295c801c08d04570000848032c5a0200084081b4d3001648803aa3f08c004e027df800f28a2b94000caa4404002e02ab70001403c0c800400802ec103b688805a085b6a9000084808c089a1e7000094810201a8e804c6080692900ed9c80780840ab900005480540801159007efc8018080e6570049bc8008082865700033480400843a0b000114805608022911434588084084552d0004a080e80800fd101029081f808020770080a0801e080786d000dec801e085c680018109698001408052c70077508006216734005a07d090008e07f56c0020,
  0xea4c400660800151abe7b080a8080013d0158c0803008014b70047e0800a08009eb0039e48026080215f02600080702ad32000f2080268f001934800a6b4cd800386cadd80040080062331f2a880500297f800640800ae50063f0801420cd680024c9a1e000424a6c24002207e37800b01c9808008a08043bd0004348028086ee8500018c802078db0401d40800d85218834800a0803daf004bd8856c0800cf10028008016081e64d001704800c17a23400081568fc00460a8ea0002401c4b800660803e770062ac803608505970002a080aa08006530181348058040134005a080098f0e3e38801a0ca40c00420800e57001870801c081c079001278807a08070ab006a3c80400805383000954800e28929800340800eb709c000807808112eb0003f080300801181030b70806c080181d001c98808a04238400ba0804ac3001bf0805408008230218888056080d495002c448006,
  0x91c82d000010800a0877a4000208004931a96d8801002f238000c0800065080010f03fa8101e20801e2b002bc481200825aa70009f4812408c7717000084803037f6bc00242365bc000604ea80005608004450372948094078f9c00aa01d40800040af65000b424d728001a0be4140052080017b080021d02b11100aa0803f7900a58c80940e97cc03421465b0003e06559c006a080139301824080308d6060002008044d70015e0801e0800089425054800a3eda50000e12c02c008a044d2000a802fd5000d630963c023a08006df20a4508062032cec006a080715d012cd8808608050b700fdc4801e0802b4f001f108060032270000c44ee680012080067f01ec4c800c1382ec001208051e30131d8802a93d3fc0016091816f00004880080810f7b003fe8801c04875000840802f0900d098800e707f2c00122085680096,
  0x8b21e10000c0806c08d88800680800bfb0dfe6880120491b400160804be50097c880081bba88000a080009702b6a4808a0cee5000ae08004eb01509c82520c7f50049e08029e303b0c480b4080058f02af6c8062080008b0659188088027f180080080127d0010a8804c08002230aa880801408000c705d0f880f60801ec5003e9c806408615230001d4804e4bf2b800200873c800360800a3d0485a4800c080c3e3000fdc801c0b6de40006035100006e858844006c0a24e4004808003ad00b3cc816208035650004b880f430a0b0000c080a1fb00040880060800a1306de84803208009c72b9b98801e08011d7002bac84a408019c7000b3c831802222c00220800dd3005670800e08001bb27d78480400a3989100000c800808069bb005474805808046d500278480660800517003228804a835114002e080040f1222f8801e01eb7c004e080003b0c46e0803e0805a130024f4801c080139100dd4c800e,
  0x8221db00027c803224dea00028027930000e0b17fc00de08010af016258809408019310dcfb0812828ee0006be0811b31001224804208001cd2148008050080049d06a220801e2b8d9c003a019e90001807cf800002080013d086b9c805408000bf012f0480f40800293b361e4806c0850515000294803c080184d04077c800879b2bc000c080cce5001bbc800c08002b30a522c803a08009d90028c88008d3d4b800544af630007e080b0ed0016c4804008780fd0000cc8030081097900012c8014081f163000154803608001a30c80c0813605f73c005002ed440006d5a31800520800167014cdc8044080033702176481e008256c7000064843209e2b801440b8a50000a08002e3021edc80d209545a3000018803c227a6000540801c2d00bf28806c0466e0009e08016e500115c80360800107027478806007f7180004228e100024080046302626880209cc7280034,
  0x83ecc3000618800c3d05c000b6080112d003064804c080071f06cd2c80201d86cc00420c3688007e18393400401049dc024e3f99a00022080e8bd0002ac806e080052f220e4080061e77d40048211eac000a57e6d0000e08005151794148006080c739007558803c087230001c0804b490380e88066a187f4000c080b8c0008172c940084080561500877c80be2616c0007a080044f00e624806a4f06c800c8398de80124494220001408008f90327e881845c1b10004402027800840800eed2e8ce0800c08001371321d88168080fe7b002608822e08a501300006480a81ce254015608021e50231e08040080366b0444608014069728007e10e974000a113c5800a8088c425000048800c08001c123b680801267d6640018022f44004e087db750000f08068c295400004080222b026d788006bd61d40054,
  0xd2f3c003e1899b000941084980078080a07900025882be0804787009834812003da04000e1f47200022080157f1129bc80a2080006508003a10dc75900800648b800a2080675100a5dc803a0861e7900006080200875c050000a082200310e001220814f8100091c80cc080e7170047b4800a080008b08000dfb52151002c080b9cb004b98808a080009706ca848036aa5fd8017a08007730a37a48006342868000aa998840036090faa100001880663448bc007e5d903001040800823040fd88066077ad4011a106258001e2f104c00360809cfd0007a0806408a7155000018801e08a0acf00006c800c08127bb0006cc8014163f3c012a0e2728007e08071d100044480d84502f4017a08088d3001b7882ac08039a7013770816e081654004a0337a0001208007cf009ac4801e080012504e700800a080032b016e548078080c51d00012c80320800757016e68809a091bfc0006,
  0x8b120f000024801a7fcac8015a08002570468b4802408007450025bc80c8080337f044264811802736c041a4f14d8001408002bd08002cf00bbd1002a085409100002c80a0080040700ef7c80080315ec001ec8d6b001b60830e2700013c8036485a3800280806f650007c8804e0800119056004805a0800b03027498803608006f704092c800e8eea1000180240200024778768007c080085d2dac20803808316fd0008908016080028100614480de18aab8034a08005ab02f3d480180846d8700007c801808001911575748010167ba4001801a7e4002a0809a4f000270805a08076b7000d448032baa04801660801eef0023ac802a080044f006558802c080007108000bf0434610034076ea80020239698009625f7fc001204e2780214080903b008a00819a0800f4303bc148012080141b00129880361df91400125898f80124157a100014035938000a56946c0024,
  0x80283f093ba083200802831047d20815ca70d08008803df98000e3ae1f4017a041b18001c08031a90018f081943a1258008208003b9007af48024481dc400660802be700d89080447883980016477804008a0c93a80014033aa0000a0c7dc4000c098b5c003008006bb156504803c69fc54007a0644d8003a4d6f7c00020806e810073f080123a579c00700831c2d0003fc80aa582a2800400800089080019903c019001e0a85f40182083ac430003988118080025712ec8881fe06c8f40008025c0c00462bc9500074080139d00137880600800b6f0cb908825c0815b89003330824e604934000a088b8bf0000c08062ac52d4002808221c9001104801404a98c00462d70c8006e080296f077f6c808a08004810336f880547f52200036ce8d5c005a019c4000d6026f0400a20a4f70008a,
  0x231a8002605a67c0028080e70d0002948030080032900f954802477d5c4008604ce580052082b4b90000b480180820a4002684dce80066093c1a100001c80281d772c00740fa7e400040802acd018b04800808018fd000f348048bb62d4007e25b020001e08004191280548018067f7c00822fc7f00018312840006808008ad22927080b427ea280070286d2805a0080187d04e978808c08356210000b0801874866000044abc6800083704d800340800c950d5ba08012025fbc000e23e760003c027398024a16eedc00908ce20c000e08a86850000588010080023b04678880320801b650053b4803011d23c003008000430800097064f65003c08256310002bc800c07fb4400060801edd00d498809a028044002602fa580076108ef400180cf0b4002414e734005c738dcc023e,
  0x80fd510015c4802240039800860248d40028080016f023874801a0802149005b88802e083059f000594803c1b675c002c13f724004202fc78004208268ff0002e4800c1aceb4001c053b7400320b9d70002a2455c4002a999db8004e1bac0c00e208022e500bda884700231c80454080085906df8080261988cc0082084711d0004b0800213fdcc0006031b20007008002810281408020080008b04300080100e5f20000c08156010018d8801e026b74000208006b90091d8805a080240b003cac80060e80e8001802621800280d83a8001a02797c008e5abfb8004a5129fc00b206b10000600805f3b011ac08084122a7800c8080c37f000c5880044595a0001e027ffc00080291dc005a08003df02732081780802e2504a9d083f65fc60402f00381f400407260cc0036,
  0x80137b002a74804c080460900047480d40456a400280804df90077948002080095503e7a08060d6d9e00040080a745005a60803c09a3c8006c06a710004e15930c005c080189d0856ac810c080586f00102c802a048390010e0b45f4002601de4800ea081d39300156481da0eada003900800f0b030980801c07fbd800240800ffd0dd10080540801e07003c18808601cde4001c08008838b581c803e113378002e293ea4001409ad240018081853b00011c80061a313800280801393040818809879aab800fc080079d1f6a20809c0804fb7000bc88052086b4710001a480180804b8502b86c8030274b3c0048534a5c0086a6aa2800221880f400322443f000ee08006fb2bb2f4849e081c7d100097882b810e94800d80802a650901f880184cada8000c745b3000140df688003c0761b000964a333c00cc,
  0x8001fd3ee2e4800c0802f09004374801801f8fc006e0ab7a25000008809c195c10005e03bb4400240ba24c00086e3d140628080060ddb39e4833e4c46b0000a080738d00345c800e080acf7005560804208027ef00dcf4800461a304004e081678001408009ad018dd0803408031450009188024299760004208002bd2258ac803225b5a8003a04f02c00121c43a00008021a90001008000bf0127b080440801003001148806608018d72571c4801008003ad29403c808608000b508005a703c671002e0801d3f02c2a4803692a4f80018109f38000c0801867006ae080127185b4003608023f9118dd08012080229f043314800e1edb5000040800f07188ad88038021c58012a08004270c3c0c814602388801f0584d18008c08003a9011000821c0800f6b0056d8804c03ea300044ab8f080022080079f62f184807a0801ba701b370812a097e98d00000c80d4,
  0x9a86f700000c805a080156711b9988080080025f1fb78880460912d0f00003c800c08051b900045c809244ae20004003e9a0000c08000a7080013d0a8709001a08045110010f4800405c34c00ae035fd0001e044c94006608000ef1ed278800e083fb0f0001fc802e8db490003008005ad0265b080aa08001010b392c800603bb90004cb9c058000c08001d30c2b808030080060750b860801e080009502268c80185a9834004a08002f5037a6080d2cae6a4009c08002cf0866fc859408005110080ec818c08249c100020c80e808070bb00adac803008030fd00090c802a08000bf0cbe80806c0704e8007808002bd016ae8800202cc54007cc45dbc000673b810004e08013ff005c34804a904180001c08017f30ed64880840803899017640800802e090003a14befc004a019e28001c08001a303e8508030522a50000e08085e1000a1c800c08210eb0000c4808215403800c6,
  0x958380008080011b08001511c61c9002a074654001c08c94c00c208008ef007898807e0801e13070094814214d2e8008c0810dc5002de0808a080031307a7c4804e08034af00ee90801031b6f000064e807c000eaec5a8001e4ae634000a080efc5001c0880a40806b87006530811e08012cd006f6c80600800287069b04864a322e40004e081165f00212c801e3745b8000a0804d810026f4801808000e5080079d01b445003c6103440012019cf8000c0820dc1000210808408005e75e92a880d8080249b00214880c801bb4800300b4e93b00000880063a996400c62ad250004e08065c500580c8076030168004a72a82c006accb7c0000eb9de84003a3d707000080f36a0002223b1ac007816d2ec001404864400281091640078226af400800ca7240156602d380096080a7230001b4823a08002b30800577006539038e,
  0x800b930031ec803608028c105220081286b56700028451320000c0533580066024ad4003c5d47dc0008043ebc001608008e18313a880aa080008902abec80e2b4843000fe13304c01ae481518002c0800a670097008082147ccc00420803b71032088803622edbc003c080061fda9394806e18aaf80136080ecf50004a4814a1140d8010a467eac00c40800277030d2c80e014568400ba08004a3004b28803c0811b6f0001908018041fc0006008000b3195c80801208013df0016fc801051ff6c0012080a247002fb8802408125f5000ed0801409eb18000403e8200062080269f0b22dc800c080c9d90002248076081d201000618805a08002cf00533480200854bb7000214802a68f89000fa097b54900000c823608000df05c53082f20800c770024b482a2081286b000e788024150940003a08001eb0fe3c48012100ab80002be34ec0046,
  0x9e14e00092418d3c000a08004d50301c880541b4bc0002a080048148d8fc80360800b1b001b00801e08015f728421480307d460c00b6d5a05804ec080676f010de082ca14f00c000608027d1001e80809c2639c8000a49283400720802fb3016bf0801e080024102c07c80300800d1f04839c801208012b9011490801207331400b60cfd00002a8b6b5c002e40d190000c995778000c058c200012214f44003e0800bb91b5180801036efa0001e4a53a40042080013903a560807e5d528c002612a348003c080caed007420803408010510091c8803c080008921c000801e1db08c00b4047b44004a04fcd800588eb498014c0801223294680800408012bf20d978809609edfc00380801b83017d6480e214b51800da3e2a84028e15b768003c4bfc500046801ef40042080425b0009c0802a,
  0x8000e50800329018121005408003fb1d8e48804208002cf033eac8042080016f080022d065311018608000a708001b10dac650032113000001c078af8019e20d69c05280800a756635f481b008011c51928c4800e08009050613c080180ee670003c0800d850821d8802a0805c290089ec80220cc48000240801a6900d7e8809c06cc0000262872cc0004ba4d04005c2a12d4002208007cf00231080ba11d9e4001460bd2c001e08006a30be928802e67c5b4003e08006071af800802e0803f5f00174c8014080055d0e526480c0080028300841c801231182800180800ce306d5f8800c01ed100030080072713b59080660afe940166916788000c080044f008b808056080871d0036c4839c07618400944b831c0152080173301c0708102045554009a139ed8000ca1c880007e080433300245481342d8e9c00a2414358000c08011e7145840800a080260b02bc2c8006,
  0xc9b24002e11670000e0080011901a6c0841a1aa6d400605bad4c004e02983000220801ca300287480260800053080017b237ee1001c04b2e8002a08009f5002904800c08034630248dc82f6080594500c2b080648953c800440801fff01ef40800a14630400240800eb7002ff4808608021fb006808806a0801ef700999c80f60758280014019ff0001c08055d9029aa880a22757cc0020080244109b6ec80c40198e4010a1ada1800242302d000720800dff00b494830c08f275300003480d8080d141002c748306335ac800240803c3500a87080041838b800063b912400304c9a0400240802b3105b2248072039150000e0d57f4001e080585d00225880102349a8003c0f00c0002a083bc2d0005dc800808000a3080010d066d1d00524aaee8000c2a8d6000203b1b6000428a127c001801c06c00400803367015c248006,
  0xaed9ec0068080399501c7e4802e08001bb08004b1019ad1018c235878006c08004ff1c13408020059c80001801d8f00022035cf400320ffad80042488894001e2fef58000c0ca2b00016081330f0008c4804404252c00d20800fd32c891880dc03d2c00090080072701596080f808001373f0ad0814a0802bcd0091f4804e080205100c08080d02fa420017c08027b308939881ec08029bf001270802804d1c000e402707800ce08049df03dd84814408004bd01060c802e01d86800141201d0006a161994003e410e000016080083f028b3c805408058b50003e480500807e6100cdac80463c3000001e0800bb75badb480420812c8f0039c0806e6a91e4004c08070c30070bc80140803bcb032e9c80ac080b5ff004c74809c0496a400a2081c0ab000e1080080801f0f104bc08034028cf8006808005991ec9e880422216cc00280803229003ffc802c,
  0x71c71800c20802b3d00092c8082080008902e83080de08c77bf00003c808c0816b49002404808402e40c00165e64e80024030a2000140801ab901eed88036ce261c00467e3b40002601a9e400060800b23004e088220a4f0b8017a277eb400d2304e9000304161f0001e080236b08121c80560a94f80006062804000c08019a302ca44808e39a068007e07f7c4041c08030d10401d4805a4c9720000c06095800360800da30038b480f605b390000402ee18003608001c1069b4c80780856fe700009c803209074eb000038803a54c414009e66f98802c20c7824003602ec38003855d0a8002eb7690c0002081962b000e78802404b790000408038d704f7288014080065b448700801207259c00464535d001b2bca10402ec081f277000edc807813f3a40014aaf0a40010,
  0x86f8a70000c4804c02478c00da08005e701cce884a40802c230056e080040858b0d0002b8803c083f21500012080300813b6b000180801a080051704a11c8006bf1c40001e16ff24006413443c0018080954b00ed84805c08436db00006480460800883015e28802a0800f9503b85c8078080368f0009b48006080468b00c228801e08111b3003b3480060800e59025230803208285df000844801202ebc8005220c87401460808105000898830ac213cc0054080132d07328480120800dfd358428805c41d0a0001c08005cf0035e880300800b15002cb880020839d0d00006480400296dc002409395400c208016bd000e68848c08008f501e56080460761dc00360d02d80032be0594006009787c000403b0ac00268b0ab00066191e0c00a0cb44bc001a8ba4b00036b48dbc001c1ccadc003c0e2d4c00200800dbd00829c8012080078b0acf30807c,
  0x8167ef00076480520801d1b029b98801a05b4b4003c09328a7000014805e07f50000600801b25000b40807208121cd00024c809e08002d708004690189a1006a0808335008f4c807896066c002008052810283848106d3c1d000a2a243a4006e021cd0003c0c189800420806e75009074803a0800a85007380850c2754980094080004708000c7a61c41400e1fa56c001c0816b950003fc800e080019900a5b08012c38eb40016080091d082680808c080020901e4e8801812539800d8af9d180006aab2d400160800dc700579080c604d9f40066080097704a0e88006092b5cf00000c814c0919717000014805813cac4003e080cb99000208800a082feeb00074480620800cf7256d5080d80979e75000020800a08009230162b48006ad9580007a0801c2b02cb7c800a0800eb70b90888002080aa59006f74801e7cdd68006a059f4c00960802417001158805a080052901c1c4812c01f98c029c,
  0xd8ab4006ab0cb50001a06fca40030c3fe54000a08009f70049c8803c08004d53595b0806c1ad858004e240dbc00065f0070002408043c7003a98800c0871909000030807808003d700b880800c0807217000228806c0800f7f00153080b6108a6c002808002951f0c8c804208022f7005550804a08c8f57000044813c0800071d3d13c8170080e2d3000644801e08051d30060288010333bb80008069d580084392f50005808010bb031140824602b3ec01ca09ad2000420803457001b6480241df00c000a080026908002f900ccc1006ca1f2c800269b1cd4000406d47c00a80802ba5006f0c80200804eaf0008a4807c0800199147dd4805a0843abf0002e880ae28424400c8080010f01f1fc80f001db9c00fc0802e85024dac82680378fc00809ffbec01c2301cc001300b622000260b6abc007005d30c001208020650008708002,
  0x8119ed0028ec803e0837dbf0002a8800a028e9c00302026d4003808082f100d1cc80400801ec702cc4c800e1aaa8800fa0dff8c007e08008c3005658805a37e354007a0800e27002300803408009c700475880bc0800d0f008a208046039c9c00180e78f403f2080405d008f8080fa08024bb007194800e78b4d0007c04183800500c1ee8000c0845b0b0000408136080a7d700020481b699af680026333d94005a0666980048080246b0404c8801c5528a000547331e8000617406c0026036020006008009f563872080960800dc9006f8c80400c2154003202d4d000480238c0002a184f54012c749434006a0810f1b000540802a8ece0c0036080bab5001c8080060804d2f03564c80fe01ad5801020800851015a1c813208c95003ba02b7ec002e08000a3153540802a0800c7300981c80c21fa0980012,
  0x1b54c005639020000d695d2f401d0080096b00589c803008003df35abec803a0800e1d39fea080380805461005d10803c0802e0d0026d8808a1d1bd4003c08016390030a48076199380003c08c118015c08064f701d2b0814a0805e8b0021e481aa080050b0b42b8814a81f1d40050871e4c0018081e7070003f48060080374f0006c4801208109990000e080060bbedc0022080794b0016b080020800c1106ed4c801208072ef0002c880160817e7f00027c808c08001c9048b2c801006462c0080080252700187c847a087444900007080065f33a4002a0f1210004202b274001608109db0003c0802accd26c001e0802267009b1080f0080c179006a50801208001e702b494801411948c006c084209d0004dc8270b2add4015a080815300cf48800e05dae4000a080010712d90880080800c07081ad88028080a18d00b5688014080119b0033e0813e08236570001dc8010496eb40018,
  0x14b4ec013c1d0b7400060802a55001a28806808016f90010e880c0bface8010e277cac001c076fec000e3e19c800460801d350859d4805a6d813800d2080bfa1004b9c809e08043e701d99882b02e8918004a083555b0006948094af6cd4001e4ae89000860800c6111ca5c80040b56ec00f003be8c00ba02b518001a0800133178c0c80340825f81000ad48048080059f007e6c80804fca5c001e080055d01ba00800c01a678005a3bb124002e708ca80014048490000c03d7a800d0080215900511880da0c0b44009c761b6c00c408000e30a4d6c808a0801b3b0008d080660fae9c0216080050901a628815c02eec001a6080890b00059c805408026830038e4801808049d3018104809c1da25c000a081a3cb00051080380831ab9000920802e08005651b761480026a8080003a080042590edcc80180723540018,
  0x2fbe0001208006fb047c34803e0800853002b0080b22ece6c0096063e7001e0054510021e080266500112480420803f5904a9508048080018d318b20801c046d58003c08029c3001cb080060471fc001e080035f07ada8803c08205bd0008d0800e033e840004898b0c001a141da800720809b9f00027480940f2814001e38000030800035801c9100260801c8d013c0c800c05887c005403b414004664102800260800f29010ae4816808030c7057c04809c08001eba8b19482a0084dd1d00010480c002275c03ae0818ba7001d98805e686b5c00540801c090ff96c8030080045d7743cc803203e9e000040801b83001098807e08001d30146f4800c21a1f4000c0800a8b03354c802c080346302598480782635fc01360800e27032568802422a7f0000e2afb24005221f570003e084ec4900004c802e0801723008fb8800208001df08002f501f505015c081b4af0000c48108,
  0x464714040022fcd401ce0954c000020809caf00019481860800269031310803408011fb0363488054b77560005a08000bf8b1e4480320828379000308800a0801bd90008648036039bb80002087ce5f000074807e080009516b1d8802a08004eb00bfec804c0804d2700069c80020804c0f0007a880224c1a54001a08005a7055d208018061430003c0bdae800c40800053080016115423101f8080013d069c008108080683f002bb080980db4c0003008002950056208054080211309db888066080422f0049dc819e0803cf1001df081b40298f801400808861000298810c0803b03000f30800c080f3d10002b8801a080080f00f97480640801367003804804498414c002a062840000c0966080010080283f00e47880180800a1f001c0880603f8e98015027892802241c77b0005a8c99b40028080188500090c80a8080002f16542c80320809f80030081ef80054080d3a5004fd08028,
  0x80006b083e28802808031b10558488072027d5c000e08002693463288016187914000e08003050074c080240943ea5000028802235958c00325f3e90002208002e701c0ec80740df4140004b53ee400422f59980038821e2800de0801ec702692480283c3eac00bc08304ab0006a4809008023dd001d14829a08000530800067046af1023a15861404000831cc003608000670349b0800201c174003a080033d038f8880902d1368001403a510003c080413501a278804c08052810037e080140800e2f26168880640800f6b093bd0803808000890334c0802808a2dd30000308006080a543008bec803208012fd026200804605fb2c004408005cb00352480700803eff00b70c802608005570068c0807e0800641137e94804c08004e102b764800208001256ca108803408008a5001d40801208799df0000fc80b408003590110f4802a08018371868a08044080234507b748800a080ea19000c0c81203b74140194,
  0x800d79436ba88050740b28006405748000660830aeb00029480020801f850459d0800cd9fd480006080069d0eb384803c0802ed30090ec82741f2a2c0302082e259000958803c0a006d7000010806a08019fd0b397c80240803a6d0071ac8036080015d01f1e8804208000b3080044f032dfd000875f7e4000c01a82400360800935088c90820e08cec0300003c80aa0804c7300082080361abacc00420a483000580801aff004e0080920802c41003dac80960569b000b8080031d060240800c481368000808009a31c44f88028582dc8000e08006cd00e174801e08010910026508088a0c320000208153350002e4802208005d11d10d8807807b7080080056b78015408007db58d88080121ed50c0284dac6e4005e0804f7b01f6c8807e026f4c00f802c7d4004e080489700b9f080463118d401e0238df402780800ddb00ffec806a08010b100fc00806e08085cd0011748066,
  0xa5f6401bc08016b5001d6c81080610f4007008001c100f03c808603b7800036083bf0f0000748010966eac0006080082300df98800e1e1804001c959cac004844ce14001a0801f9102b4308058148c20009622eccc011a24cfc001a611184402c40820c3f0009c480a0815394006613bc60006c0800151050f2880de026004026c4070d4000c1e85cc001e030b20001e08188330000d480228b78e0001e080157d00bd54805001cce4000a0803413000450803e522934009a080069d0042008062019a6c01420fba7801aa090a74007a03671000ba8a1fb4000a08007ed002d488038507a1801a203f204002a0824ef9000060804a50c0ec006608004690084808028080008b05ea10805a0804ded0006cc81fea2288001ee08132f70000f4804c785154000c08022850007d48006,
  0x27864008c061aec017231cd40012c237438003c0801a87215cd080ec08022910acfe8801e0806fcd0091ac80180854601000094806a08008ad04861881aa080092bc7c2fc81b012fdd40050026744004e036b78001609362e30000248032244fb8003c080115f006e60801208139c9000604809a0804633000738801408002f9020ba0802816e150003608041f30270cc80aa019fd001aa08007cd01029480f608001c9014410808e20999400120803dcf01473081e20812dcf000184802e17b050005a0803af3001224804a05fe480012080ddcb00044c80841c13fc001c1372d4008c0ac88c02ee04c13000ca0801a93009abc801a090fc8001003f79800120800b2333ecdc803208d99f10000208046080268f01967480660800373080043f01201900360808ab30098f4803c08021f5000c9c80480827dbb000c6c80020372b0002e145674011a3cdd4000e6,
  0x7b738000e08000df06d234803a080017b08001c9097c9900660800481027a2c80627bf4a8001c0866b05000030800602fb74003c08076f1012594804e080332b003870818808004bd010300806c0dec98008e09bf04004e0800191028b30801261cd1c001e0298b000020800119018cec802e080010f051990808c0801ecb00f0e881440800eb700b6b080060800259713074808e0800e2f45b6b880440803cdd04a32086180801cf300275080402e2630000c1d464800122f72dc000c26a1d4000808002e702df748016080001108000c11ecae1006804e410001606c96c0018080049301dd9c800608000d3016788801e08058ab0040ec8084053e1400d45df85c002408006fb00231481420806d3900e55080784d55c00006081f21300009c801a0791000024097a79900002880f408121250002108102b10a5c00bcc6fc140028080015107cfec808a026010002008005fbcf1bb0803a,
  0xad1054000e1f2ba80016080172701f04480620b5df801aa021c7c03d60802ac5003b88807808004e13f44b8801808023bf0014e8801826b158005c080e1bf000190801216d194002a086d76f000028801614930401e803cdac01c001c04400fe20d26000340801c990018488012080119b0011f480063f5ec8003c02e2f0001e050e2c001a24c62000060371cc00221d07f0007e1a502c00b60800407068ba8800c080058f0cd4308058080891b001ce0803e0b7670900000480ba04ebb000b810000ef08c88080380ad890005208013f3000b6480021db0a803d2b08eec040208006552dd94080345689980032c980ec002a08243130007a08016080686300324c8008080179522cf34808804f92c005408b7175000084803c08011d70060fc80240dfb8400b6488780016808024c50c3b90801e2270cc0076,
  0x8007ed00317880640800359290dc0804e08071c300036c8008083154f000104802a075a40004608004070e1dec8044080594b000ba4801608002090163808240080028d0c8d00805a91d81401e6080f35b0004808560080004f03bec0800c59e898006c08354fb000230805a080094d00616c8028080062fb5791c800ec78bb000180800ce3422180802e058d940032cbe0c0004c060f1800a8081c5130017888006080060d08006d3002845002c080015d12e9bc8078080380b0065b480240f21f4000a03244800ba082cee7000834808408009f7193524808a0273a8007a87a6ac004c03a68c03021cdf08029a08024050023fc8222080044302599080820801a0311a864800c080098f24bfdc800c0800abd3b0874801e0801bd9000a20803c0800b930030d8804203834c0050080025700ce54800435d024001841fd6c005608001af080025f02a9a10018310ff00004bfa0a8003e5c0d440004,
  0x800b8d002e04800408006bb00270c805008cca4002e023460002001b7a0006408017cb00f7c880249e9790000c0a9d5805a8499628002285e9b4000608260a10002e8801e0803e0f00141c8018080068501193480120842421000078801e5c50bc0138080605300150c83900805f47000f548044080b0050023ec801202e13000220800cc7226efc8018080024154a23c804a0808f53000368802aa0f934001801c10c002a08006bb384b90802a080076d4c483c801005affc00240df4c400805dc5bc008a084a3c50000a081ea0860fc500003c80680801a6b00344c805e08034a5000540806e081ad07001334808e0800a31003e58811611288c0316081e4610003308042130314005a1b50880062080ded1000d54819237193000280a60800006080063d00b16c800c55716c0050da8d5c00520304c8002c0541c0007e08001e7080033700b265001e,
  0x48d78400762efe0000980802ce3097210802a0802921015b0c802808236c30000cc80fe02c7d0000a08000a3132e04809c08000e503765c8074871acc0012080b40d00041880a60800a2103e82c8008080136d23c86c802807f524006289f0a800b8045e88007e080003b446a248048080016f01578c81d424543c00da0800edb007930800c080015d01ea7880120705dc00244450640198080e339000184824cad1e0c032e155c8800500621080022080c775000204800c0801d410025bc804a080038baa1028800a080020975b0c48072080243d03ee20802a0801c131688ac801e0803bff0004b0802c08321c5000088801c0816b770009c0802602182c00045250b4006002943c0072080205f014c8880a4080444b00068080340800329031e48806832c04800cc0972b003900ff410001e01df24000a0800d7901af408008081ab010003b080244b04b80042,
  0x800151069ce480ae0801feb012d98802408010bb0026708314a1eb380066142c24003c080486b00a514822e0800b51008248804608346cd00006c801a084e780028080095fc0ed48800e08003d100677c8022c04998000c080001108001752640010090080db67000360807408047e101d4b88004080010708002c50178b10054081b97d0000a880149263e0001c0821d01000168818618162c004801e1d4008a01e168005a080730300047480308dbc7c001e092e359000018806e0815db7000574806008ede6500001c814802757c014c0800ed514bd54818472947400b008005f305c024800a027a08001e08bbd1100009c828428d71c001e080ab0b0002c88016844d6400b4126b0400326e1df000a608016cf02646c802609b5a800180804dc9024f588094080266f0047408078262050005c352198000625c534004c08004490a3e3c8042080007f08000c102a3f1017a8ac5c40248,
  0x802ba50a0c48801c100003b3efc1081ce0800ae5404b14804408010af000d84804e01c19000f4080974300a1e880661065cc019a26edf800ae1a2d2400841315b4001c0bdce4003808049e5002e9480f401d9c4008608009c70055b8801c080410900d2f0802c08009230ae51880a80817549000d28801c080014b0112b080080800a6f002e6080c4038118007ebe0974015608b00d50000308288080108500cc608014435e680016bee7d40080081f52300067c801e0803d7b01bc1080d008a090018c08004d503934881f808000a708000ad21f8290056080b50f000634803a3b43a80006082172700054c800e606c2000b40808ca7006a7880162066f400320803bd100077880360a30f4011e67ecc000809850400118083b7f5000090823c0803b81007bc880cc0800649097f008048087b5e9000050800c080083f05c7e8800a080215b00b31c8012080094dba3f60808c080bf7b001ec8800a,
  0x80068359a858802a171c6c03080808353006b24810608044090029b88002080066505c8fc810c080568d0024548110437e3c017e08f3d001ca02cc3c00640cc66c003809dc7c002e033528001a08013bb09c5a4805e02b428001a03181c001608017bf04f75880140800841002f90801c0805507005d4880aa080229104ad44805417900c004c0800949057a4480500809ac3000c9480220339c00012081afc500069c801e0800a9f079f20803caa2068010a07053400780c8c2400b8080bc8f0001ec84580815c2300013c800a02f0100042aaa92401200bb434029a01b228003639dbfc002c080161b0054d48028080096b57702c80660334f8006208005a70031fc804808001d300b0b4801e0474e8007808064f9000f58801e1803dc0022080ed790033a8803e6826940064238fd40050080055700503c803c08000c108005db018fc5002a,
  0xabb88002429c130014a080a3fd00cf8480c287e84800460801d5d014a9c801a08114010000f8808808023e30014888038141b08003008024430047a8802409afd000100800bcb002df08084080157f0410e8805a080616f0027cc806e080d081000328802408004cd02497080100263700014080528100030880600801a17008f988022080029363120c801e0800fbb0063488050080040700a13880dc081386b0002108158080982f000a60801e06cb8c002408016cf006a6c805808025f901122c81500800097218364c06e03be3005ca83d77c000a081bad3000168801e0686dc000804652c00a2074f68003408009eb15dd70801208000670dbf24801408d9a5900001480160800ae7af01888020062648001c05e320001a0d56ac000c2b0afc00d20800059080018546483100d008011630025b0800c08477f1000078803e0820ed30000bc807808c1e0100005c806c08001e701e2bc805808006f105262c8066,
  0x8006a10d93ac801e06cf08004e081a80d0014d480421eafd8002e08c8bcf00002480065c1840008a08090410001d480c0080025125f7c4800e08004c100f1d080ae083b33b000044800c0800e753a8bbc80120804e3d004b0880460a3eb40072023238002408000470c93c083ba080022d7342ec801401e5d400e80ca8fc010a08000257b7b4081f20574e4003408000ad06273c802ca69cac003a08000c101efd8802008007c90e9288801eac237c0046046fe0002c08065ff0003b880665632cc008e08030950013e08014397118004c08001a501122080ae08083ff00d80c8026080fbe3003458801808121c10000e8807829a938026808002930089588090089d0390000a88116218944001605865000384fc9a00018080008b04c2b0801c2d9258006240838c00901f3ef40244080007108002a107299d0410081a6ab001d0c802e080021d00e01080083824c00004,
  0x8001610433c080243148a8007e0428cc00300800db70487f480780841e810001ac8012634a48002a080120d003e5c80b208003cb2a07b0816a0ddca400c0080003b21c164801818dc54003425713c007808001c100819c81ce64d838000c08000bf16734080364e60e400b008108c10020548024080045d07833484ce080a52900019080729f7b5c0004038dcc001804bcfc004e080099b2839f8810806eda80030080028743be8880149bd1c0000c02b3780030080062b003c88803009154cb000028810c2a5a90002a0810f61002f948030092a92d00000c800e6b8b80000c0eb4a800640801c2d00fa20805a08140db001e9c803cb17ecc004e9446580030799578012608009859248dc8162080017b0800599009fa9003e08025bd002b0c849c0221dc005008060e900026c805208592c100027080020800191080025f0090ad007214b2580028171a98001a,
  0x8000a3080015d1b68f900100800db7001e7880260821a31000524802223f5f800ce16a8c40304b0511c00aa08002951d3cb080be0384b400180803a87001c7480900254dc016ed6cb18004208a5d0f00003c821c08063c5001af480360238e0001e0801dd700d62c800e07eda800040800d3f0057c080bc0806ef30033b880040804a45009cc0801a7e9f8c003608019a90031a08028100001745843080267c3f840046080017b014268800609534f300000c8020080c94100017c80a20a6b38000638e9cc006604961000eaa98f3400ba10aa68003a0800cfb162e4c82360805aa3014d08803074229800248d85c00096080013d1603fc80ac04347c002a0844fc30002e8808008034a500089884f60801d5302619c801808006471790c4801e08179db00237080300804ee9005c708006080061f012894802c830774001c5cc40c008c08001eb04a68c8022080090500370880bc,
  0x8078ad0028488064030f00004a081fe4f0000ac801062efd4001e1a74500138080009708001c9018421002c0803c350019e881f008006d913fd58803e08020b1002bcc811e08018ad000db080de0800dab087744801808016eb02886c800808007cf003434804603424800d41d828000420806e3300139c80cc095c5c01f802bcf402220941247000010802e0800139012264803005a5940006253c68002c300470002a0800da300385480dc0ac224001472fde400400807d3f000864801812f48c001808051790004bc800c0800511005b8c812c09b82ab00000c80ec080258100105482140805b1f0020f480020c0ea800540800d4f406360802e01de2c003c080223106477c80060dd400000e08005a70e2da480ee092bdbb0000188084047100016243995c00b60800a6300b630808a40cf34011436c10401000818b93000b7c802c08008f90023a480b434927c001e,
  0x8193fd0016b0855a08026c30126448286082142d000b10802008007ed00e6f08018080113900110080220802b7b0018b48066080e129000ff0802c080122b031e588028080425b00eb6880620e66fc000a080074501f89080249a45f80024080026b061f2080a808009f7128df0800208059e3006ddc8028080157f00b37c8054048bdc00200d8734000c18f874008808058d5013eb4800208010c91338c88186080902500c47c80041da804001208027ef0019b0802008054410002f0856ac35dd403ae067780002e11ef8c002a0800373007170806c148158000c08000ef0178e080200dd920002e06f26400360409f800a80837777000078801831bfd800060803437080dcc8026080800f009800804012af80003e0805c0f004694802808023ad015ad4801e914c880042080090500bbbc800e895d1800220a4a2b500000c807a0800e5d034c6080042a5fb8005008001851fac688018,
  0xb072b4005208357d3000210802aa19b5c0006047e5000261183c4000a01c9b0002c28cf880006080b30900022480a0084448900023480420880975000048804e085962f0000cc8024080180706a6a4801808002d70f135c8026080074f00ce68803c08011fb01cb10801808082b1000980804608046df0034a4803002b3bc00246b9b74002408007bb00381c80063eadc800ea56f184003c08000e940ad3c80440245e40208041a8400de0f5c8801320810d2d00099c831e0800df3001bd882ea08024cd02492c8004063954000617577000320807597000fc48078085ad2d000034800608221db00019080a2882e74003a080b40b00016880080800a810cfc588010080b0e10002b8804a0d736c000403c4bc002a080044f071bf8801802d4f8002008003fd080062f0048f900a202e10c001608114c1002598801a08039e5015004805e0800bb9009ca881e86493480064,
  0x2928400e840458c000279f08800362f063c00ac020b5c0030080353300702c814608000ad08000d360f1b901f20be200900000480060806cc700d9e880180517280024084391f0000e0806608021e9000f148040022014004e022d88026c0243a000c4080142f018be881b84cf2080064083956f0004e08038c256d000b2031dac005a8248c80024067470001403be78003c081594d00119080160805cd100074480080bcd6a3000004801e067ac8002a080016f0283ac8096075f58004eb00ee4000a08001d31de488801e72e31c000cabe334001414a2bc003404659c0066db9918003cdab0e0002c0800397006a5880be08008513d63bc838606568001620809ef5000fac837e080e3c50001c080420362440022082171f0002288042081210f0013d4801208001911b0ab08024080008308007eb01b0d90006081c7c90006b48074,
  0x6798d4000a080035b01087880ce080f3fb000d64802e021a20010e0802b130005dc80020801e95127c4080e4c130b801ec080004711ec60814208000bf02652c800e08001d3008080801e08030c704b1b480040800c77013c8c80486cc15c000e419110000c037e3800d00801a1702d3188462080015d6e885480483a4064000603ae180014c3d37000ae080667d002764802408008a500808c805e0802755000e7080442d41780058080055700a06881fa08000830daa74801c080011b04dcf480560cb560002a08002dd009ed4800418bbbc02a20336400016515cac00a41f54840028080215900429c847008a19c00160803f4103b370805c08043bd0065a880604a78380034084ef710001b080800800371080052f0073f1000a080016101c23c804a0847af1000038801270d87c002405488c002e3052e000183993f00054091803300001880301470a8006e,
  0x17dacc003604dac8001c080025f08006bb008641001e08042cb00a74c800801a2fc003a0800257019980802c80ffd800c408a342f000060810e0805ea50027e480200807c190092a4801e722798004008007b5ce1f7880f81a1c080016027054007230967800b408026dd0008a0804a74bb8c001c08008ad0bfd9c805402f6f4002cd669dc00100812227001b54801a0800fd900b90080d20800a9300c6d480d0080055d09a3d4801408009a99585d480f6088a08b000038802e074a5402121cdab802e6080166f01b6e4801a0786f80036bb663c0028080025708007f700903d007abdfea800301fff58001c033ea00048080031d028c50805a0800af100561c80140dcd2c001002c904001a0e3a20002e08003730174e481d60841f950000c880580883cd70000a882640800061080040f054f61002a6496d4005071197c0030080025109617c8004044394002c,
  0x887e950000c880220c2b5c002c0802fdb0009bc800408004630081cc801e106b180012080170900792c800206aee000460846303000114805a08e3c9b0000608044080364f042ab8807208248b90001b4831c08006df00605481160800175083c50819c33cd680018c8f658009646356c001e080010d08001a5015fc100bc080226700380880e40801db7107c0080f493d4580026813d4c00debc8a30003a0800517002c9480440800ac100611c8058080ebdf0027b4801808000fb00ffcc801eab56880008361a780082080009d049d7c80320f5c80005439da480030040f2800e408002591adfb0806409fd080120023e6800e00e70f8012a08000a7080015b0a1b4500202e4a340028229bfc0078080599f02dd8c801e08002d70492d88020080c0d9001258806401f35004fa08856cd00007c800a083bd890000a880201272f8001e10516c00962d5aa0001e,
  0x8002b30fcedc800208200390006b880540a9eb00024a6e0c80096081da670005b480900800125a52a4c801e0800269032bc08004084f2cd000228803e08d61e30000648112030b58005404d250003807040003520878bcb000144828ea37ac002fa0809de700111c801e1ca610006e08107ef000334801802c62c001c62ebb4000c0800a61002ed4804a050120003c70ec38002408005d1bcd52080a818c91000642785c800382720380046080927100071480320392180078080696b001ee8802a08015410056cc8028080151f04b384808a08012fd01c8c0803c20bc08005c0800923030c508208080010101a400806e0b12ec001239b30000240ff4280030080e431003ba88028080546b000b28803e026e2402a601a0c001f02017e00050080029508002cf0197c100900802239005fe08156178024011e10d178003c0c1d40008c,
  0x175b1c002208ad8b500006080321b276400760802c9300087080620ea814000a67f4b800b608007cd012ebc80960809bbd0092e083280800139080023b00e8b101c85943c00032071d340036309190002e08001b71628ac80320801bc504b110805a080899500845c804208025cd003a488276080082384f5e48030062e24001608001e702d780800808155f30002b0801620000052ca39c80360f3168003c08030c701242080362274540020085ea9f00006480c0080076d676e44806c081231f00157c801c03d04400420e9a600054041778001808012d10cde48802403258000ce2eef34004c080204d04070481ac03e0b4007c271a4c044a07564801a690340c00160802aeb0038d0803208002a5007b44801c03a0ec002608033ad0079b8801c232e30003e08004a300c88c801c22c83c00b445c18c000208002810d6ab0800a805d040030,
  0x34b19800081eb1f800360800cf741bb7c801e097b43f000010801c080299b01a718804207a934000c0800c5b0050dc801e7612e000bc0223d8005e08008e112c09c81a60806f4d0027a080e202342400a4080bd1d000614820408007db054bb4801c065dcc001408013070cdbec805a0819787000338849c08002411a6e8080240800329025ae880060801b050b41a4800c03a2e4002036b36c005e080044501963880060439ec00300876f8700009c80148c2e8c01140801a5100827c8006022070007e0dee5400a2080005336955081602354d0001808059e9009c60800c0800ab50280c8804a08001bb04ee848022080fad9004950801a3ecd1401960cf5d001ce0801c81000edc81b80832ca500005c80e2187b0002dc080018500acf880120806faf00b46c80383c138400363d5f880006081230b000814800a08ad43d00004880680812ca10000e880040800c4106f8d08056,
  0x629dc001228230000aa8377640096028780005843dfd0000c02cbc800621eb13400be0800a6702e758806606bc4c005a08016130019c88104080009d08000e5156c1100de080f27700018485a00252a4012c20206400100801b23044874800c0e9b74001e0800ac10146b8808c082a3ef000370801e080001d30e594800a044ac0008a435d4400481d70cc00da0800b157acb48807808003f5017b48800cd7ae60000408021f50093d8801a07a56c00be08016e50181c88012080655701605c801e0807361010c38803808008e90071c8800a08001cf00a4648006021e580018036228002c049310008e2c5524001208011690c0e70801e211284006008008bd8ba07c80961bb92800740307a002be0812125000584803a03273001860801aa70347c4800e5a9758002817f178001808013ed096588807a0803c0d0019dc8016,
  0x24b58001202c8a4000c08000c50800355015aa5009e131ea000a008002ef4892a082700802b7b00d680862a0824ac900021c803609c84000501100e0001e0dadac000608144410004d8801e040a9c000c1e598c000c0800907004a2c801808a99c100002c8028057bdc0002080590301029880f40800a7b004200801e0ed1440036219d38001a080059f0035cc804001afc4003807c3840012030eb000340b7438004a0805a2f000d3c802a22e5c000845ae31800122b69fc000a08085a5000780801408014bd149678803c080027702c56080480c97d000520c02640128147904000c1ca64402760e06a801e006ac2801ba0802cb7002a54819a5ac4d000060810c81001c3480121eafc0002a080277300060480180800cc7025444804e3db3e0004c1e3be80006087c24001208007278a3f48805a,
  0x9cb5c00301b4ec400a80a26add000014808e0800e8f00e28082120800dcd01946c80b2715f9803360800f07006a44838a083ff47000048800e0da23400bad1d12800100800cb90349c8800824bab8001e0304f40046acd5b00066da25cc003208016c3033740803a0800f9510dbd48038080099bb1a98480060842a0f000110804008002dd02c610800603f924006208001b7040580801c08005930e224880320b5874005e07e67800380b3c180078080041b33f33880840ce8c0016e579cec0132726f800540090e000096081cce50001948006080476f0418a880060eaf74008e1cf920000c0801f9704243880240765c0000ea2e42c00060800eb11708b880162b08b400020802b2701e72880a62847cc000c080020b06af44807808001cf061734804808006fd0020dc804208002e701428080806d4f800028163290000c,
  0x80194900c69080080817d0b0006e081d86a3890013408983b100002880581bcdc8007a2aad3c005812ac5c0042cd215000321086c4001e08006f70837508054087698007819fad8002e080075501cf8c803c1e5cf4001abb09900040080268f02a9f080960800761058524801a08005ab048df0802208044fb01b8f4803608b2231000060807a0800cb900385480b82ea2bc004a094348000c29bd5000161004ac01460800139014518841e080263b0f7ee480141b949400160824dcf00013880360a460400380805dc1004324810808082f9000a348330c2aea40042080f925000988800a08005fb00288c8002b73160001c180000748d938803604799400080479e4006a0850a310000a880660803901003804801e1af8b0001208030d700177c8018079fd4001a66f9f8004602fb14002a08068b1000f7880020802077072b2c800c,
  0x805a770092b480180d6edc002a08005290245e080360f4f94001c080def100192c801208000d33da65880200b69c80016069054001a02208800281c58b8008408006530022e0801208000ad08001f3058765005a08003b94a1078803c080de0b000ff08108080062fbd0fc0809c080a5850054d88054086e3090000608024194da800a802593801f808b847b000018845c083389900006082644657f8000c080055d1004408020298a00002402a698001c03558000140bb9a80024080723b00abb0801e0ad56c001e08016930038c8803608051c1007604800c080015108002f900ddcd00280488dc00080b114c000c08018ad014dd4804001e57c000e3c8f00000a083ab4002004a3e4005a0812d87001bf880040c069000740803b9f005d98803a08005c90ef27480483e4c8400204d3ecc001ea9d428008ad6f7540028080016700bd2484da,
  0x8166850000dc80400a9d040018029fdc005411b47c007a0800eed65a56080820800e09202194806e03394000180800107059b70800a081bf3d0003cc80720800905c2716880f21a0df4000a0c162000125ae4e4004e08008ad3a96208012088c94d000054803808011050200a482fe08001fd00ed3084da080118d0018cc8132094ddf700001880780808f65001008800e080416b008ccc8016545700008c03a0b800285b2948002c6b0d400018080030503245080a20800a49010ab4803a080007f0800089035fb900320e658400120800ceb016df0800a080044fadb434805c0323cc0030074cd4004e2ff638003608142430001c480760807db7005cd080180813dc9000a8080741d7ce8007808009770075588138a170b800520800bdd00584481281fb4f40054083113300023c847a080202d0b8e98811a608adc00160813e6d0000d8801808f89800180509280002,
  0xb728c0018080045d24598480220800125080051502b0e1005408026c306aa58804201d91c002c080019108003f501361d016e1c5e0000ba0800115211abc83f00800095080028304238d006c0800f4f14b414800a08005cf006cc08012092aabd00000c8018080082721c684813208003f5acfdb8800604350c003208025010006c880ea02a484008208000170b8140802a080141b059b8c8026049ae0000a0979a4001408013df000e44804c026ba4006c08003053c942c8066080078d00538880780d498801dc0802975073a00801c084fbd1000198800208020ff064ba4808a08010250107f0808e0802113011bd480148f947c0058080624100027c80145086dc01240803aeb00a5b4800c0802eb70020ac847c01ca0c0246701dd0006008045ef030e90801608d75c00084659d4004cc347dc0012092181900001880380803c97004bf8801608000fb08002cf0281f50030373914011c09346c005210fe60001a,
  0x80067908008230024410186080434f00b8c483ac0800d4f687edc80080802581004fb480645432340054081602500135c800c08005a728146c802cc98734005e08000e3019bf0800211df04008a080069d07adf8804c51c780001e08007cf500d9c825a10b710004e025324007e09e2c3f00000880120906040094081824d00012c8066080042d0046e080e6bd4954007e082e9ab00009880061a64d4013c08022030212648018af0a4c00121ed7400074d3c2f80004032c700042834f5400f64d17e00024080f3af000438803c080e74900672082e46967e8042408006cd6ae0f08008080015d00b3008022d19f4c008c080128f031cdc80300800e21009a24800a080131900eb50806e080195b00b66c803416008c003c0800cb3086c34804e04e318006814bb38006c08036ad00e39080160b934c004208b380000208000679c054481181d940c00bc,
  0x8006a1275bc88206080940100f7dc824647bf300048500000279cdd2c06a15170401e60801ac9115f20824e6881bc0022258480001e061a64006004a79c00421e4b0000260803dbb00268c8016029568002a0ba6cc000608097b1004878803c080db25002d3080361335fc00840c282c0042080061101a388800808052c9008308802a08065f3008084800c080031d0136ac802e27e9a0004a4f6c5400240800aabd09b1c80c008064f9001c0c803a01ebd0005a080444b017db48060080109d1e6bac8032342c88012a08000e9013aac819208176d70015c080080802e3300bbf080a610000174ea04480ce240968039443dbe0002a0b036400260800305008c0080343796f8001204536c002c5224e4001008016e10017ac80020801fff0014d88016ccf2dc001a080013900f668800c31c580009c235c28001e0207dc0066,
  0x80226700363c80140806193000f1c800a073b780012080012501c854802616d098002208012af42885c821e104308039c080004308004fd079ed1002e30f6540044ba98cc001c0802d1d01aa5480aa045100003a08007db01b3cc8006080332502c580801208032c902591480320218d8005810ba080030ac03f8000e04451c000c128ce4004c08014bd03ec4c80181986840006080016f080017b00d02100440808bd9003c8881a808004eb0082988530aa6e78001602927400440d325c003a0803209006480804208340d300006c8056080166d0165d0800a080009d08000c502bc8d004a08030550004b88040045108003e0f2ecc005e0800db73abff08012080becf0001bc800c07fc1400081f84f4002a080fc01000430804e03bd3400700800ed102250c801e0ec11800266fef5c006a59146800181427e8008c08071db0133f08156025ab4002e,
  0x80c3710001e4807611ab700314364268025c080188f000d50801a431bdc00640800c250f039c807a2ca1a0002ab41534007008001b70094ec8254080049305a2e480120800d695ee6a0800a9f4bcc000e085be4f0001f0804208215990008b4805208002c5022a8880362c6ff40080080067f0089ec8084080173300505c804608e94770000488206080042501969c801208017e10071488082081bab1000ec4806608001850b54e88044080005908001e7350d41000c7e5c18000c085326f0002f080226c4374005a070bd800f04bf8b803a21000d1f0047ac8128080035f01e8ec8078086e4250000c4801280e150006008002cf0053b0800491d6e800140813735000c2080120dfebc00120801a2101cac8800a03f7bc002a0800223080050b01b2110050080022d00a55080720801c4b00509c80c6080c6cb002aa0802a506e940088080073705fd848282be8be8003c08003d1081f00805008042970110e08046,
  0x80749b0009c081dc0f82b8027c180000b080002f4535310136026afc00120800f7f129c00802c17813800282dcee80002080045507f6048022080073707fd108060080184d1032f0806e080fc6d000914813608007c92e70b880cc3609f0003813310001d40803b2d0056a8802e94f0ec003e08004a997b580801e0803109000a64802a02713000420800c6100eb9c8022019ff80002041504004c0802f75011a6c808408059990016d480800800c4100399480f0815ccc005208004550e520080780800a7b00801080e4080ebb1005e38819a4c877c0022080010d04797080a862748002d008004ff104a6080022cd70c004603dd70001a02b46c004008020ab013ecc80c208000ef0800557024699001008d4080030081bae50005b88008080032b0072888052025d7c000229e12000224d62bc00360803bc30006f0801208002bd080047f00738d006808005ad01513c80120800199014a68801e,
  0x80032908003fb00993100200802e03000830801808008e9004ca08010080085f04c74080562b7c44035407b1f4005ac2960801f0085ed8001e44540400200800281064a14807c3e6b44001e09fc48000808637c100008880160823a5b000cb481401b64dc00c6084be2f0002e080ba13ddc4005e567270000c08965800140807ca3003ad0808208123d30000fc803c08008e19596f48006c4add800622279fc003453f19c00bc21af1c0046164598005a13edec0252080017f24af20812208027950086d481a203022800260800b9908165c8070080952d000ec48096080006d09e700804a09c31ed00001c80100801ad7021d2c80ea08212330008588006042b1c003208082430001b881ba0801727003fb4801208000e5080026b013dd1000294ffb400120830c610000c8801209556c000608280e70007b88012097bdc008802e6ec00320801cb50e1e8080a0,
  0x4c4dc4006008005bf06a21c805208026dd0009d88012080014b1e0e948036080452b049e188056ca889c004208000a3024ed880f0080835d000458804007d5f800b00806785002548801029c6880008080a5d30001888022096aec002a429b70010406b108007624d73403e60493900016044f94004808050e300ff24808a11af0000a20865eb100002484020800e71049bd8804a081c1d100019c806c08004a3081274801cd45b0c00086e31bc0006463eb800180802185001b28807808018d9059d8880281a36b8001e7e0dbc000e08020c3001510803008000e902ae908004083e1a1000048802608036350075ac803a0778f8044a081bd930000cc80325022d0002e0261cc00aa080280d0027e0800aa3e09c003808000f104b5b4802a08432d9000088801e0471ec00300801723018614803408041110044f48032080b65f008960800634a3bc0022,
  0x1b80c002408046df016cc48052080015b159e40801a0873d150000ec800a08018fd008b6880200cd3e800040800d69001650801e08021e9016d7c80ea081a479000120800608001b163a88480680f15640112080029500c7e0804808388cf00045080a4b608b80018082208100006880a203e1ec00600803a51006c5c8016027ca80060767598001e0c924c005c08001af1f90dc80e80a545c003c0814a350000e484a60377e0001c2174880050084d2eb0001188018083336b0000b880ae08001df08003f50126dd0034080127319e984803c3fa6ec005c0802bfd00056c8190095f6b500000c80480801505015024803877095c004e1867480064628020005c080015d6d5e9880181561b80022080f04300015c80020801d3f01c070805e03d2e4006208006793e603082b053787000fcb768e8017c023620012460142800e0080006107caa880a608125b90013bc8008,
  0x8328e700069080029902d400ee0801bc508aed080180e4960003008000ad08000d30171c1009608121a50002f480060800fbb01fff8805a51321c00020266b0001e0800d85002abc84d802457c004829481c001436b1c40024085187500013c80640f854400143d1a340024080011b01d66c80366cf2c0000408052bb01f578801e080139d02a1ec80920801fe10006f8802e0800af116472480e40800a210838bc816e08028d90dc1288156083e96b00030c80d408001c1518b3480b20800013acd0a0813467a9d8005a2ae16400246fd444002e08079f3000d20823ccd0658004cc4e3900002026da401d808004eb010014801e2c382000020802e9d00b7c4804e08001d301f640800608012c10095e480b408001190d01d4806a08059ff0012788054080428900add0803608006fd00c93c800801d6b4003aa89a2000660825b401e208000c501d930837608112a90002dc81dc,
  0x8005991766108056131fa400a008024b500c57c8072080010f03f7e0800c080064d00fa38803208007bb17f9d4800a178fb00024080024b068ad88012080768b001c8c80ae08075b500649880121a697c0002069220003a080071331509c801201eb58001808000df04eca8803e0800bb705b35480ae0e2b4000820814021000714805c0800337080037300526d0210c4213c010e0d0cd8004c1303b0006010000171718d0801455f208007c080006d048330807808010e714f5e0806808009f701bf1080340800dff091cf8801827f0a8001808285df0001c880ea5cee24003c080020b0313ec81343e78bc03728f1f700006080032b0c57348048080029303a9e4802a04184000700803aa90007e08012083547300006c8014080051700438480460801993013b4880088fe058001601f5840006080062b048b4080063f1b9c00540800d8706188480d40fbc8402320803cdd007e0080a8,
  0x805aef0027ac80420800cb523a118800a06309c000202108000580803acd0004b0806e2e10bc002825029c001e080014b2589d880200805e0d00fa88800a0809feb00de9c807a098f81b0000208022080003d136c74806008001e701478480a808003d701212c808c080827b000304802e01e558001a7da2cc003066016c00fc08c1f0f000044800ac9fbb800cc12096003a89f8d9000bc080164f096e488048087718002208048550043a4800c0814fef0017ac801208a619b0000a8802c135710000c44c0d8004c0a80c0008407c8d8000c0353a000a80804115003f3081ac08000a7044e5881b00802d9d0031588012080111500eeac80360800dc901913880f04b5d580018080ce4d004a6880360800d8b0d247c80460800043080061106ee81001e082bded00027c8012391f20006e080042d0051a4801808004bd9e5564831e2c1748011e08001190800377040ecd00061ad0900030,
  0x80016f09c750837405e0580360031298002a0940940018080020b0145848024080259f049bd480220800b1b00c8b8804208003f532ae348018080c96b000aec80720aaf400060080002908000e3078a810032bcfd8c004005b5240012080022d929c5880305e1958004208011a502b1f4801208000c790b8b08008080098554a420803402548800de4f731c003008011d1160fa4806213779801480806b27004d2884080804c1503c6188026019f6c00280801ff300357c801a0803bd70005d8801e02c4dc001e032b70004604b234006e4619980082080d369000864801e0800c070016388014084338b0003e0801208170d50000d4801e0801db30148008064185b68005a0815ad90017dc814a598770008474fc58003808009890089a8803c08001eb047e00814a26b9fc058e494c900034080376106f3188072080051700651c803810be3c00280803d7b000f6c8014,
  0x50e5cc0068080166f01fdd4804221482000306c7940001c08046b1001428803e3a5004005a01f258008e287cac000e0814be10008e080060813d150019fc80300803bcb00146c804204aed0000c03a228002a048ed400340c8d24002408006650049d480200801d211175fc806c02371c001c6638f4002a05b770012c08001fd08002090081d901380801d39003b2886c208014590031e480100804d83009a2c80b00802c0900ef6c8006080018d0e526880163a7b5c002a0227e80038080060d40da08802208023b100a284800e0800e3500224880180801ca3004888801c9d152000182404b0005402bb7800b6080160f0012ac805815c99c002c096acc00b40806d0d010b5c801c2aea5400080803a1f01d914803c080e84f00254c8010080d32b00015c802608001a5012500804808451e700007080820800fd9003f24801a0809a57004ee8821c541f0000b8,
  0x8362ff00046c801c080977f006ec4803208147d10006a080121da8e40036080002b080004f1ba1f10088038f40003e2306fc0024499e64006622f510002866f4e00030039f00010808000431a7c908078083c8b900060080ce0841c6b00043c8106081fd0300007880ea08019450046ec81400c0b5a1000004854a0adc10003e0800dc900161c801c08003df01d3ac80020a90d8001e080d56700134c804803bb54001cc395c4003234fdf000300800fb3001d308048028960000c08000a30aaa88801625f59c001208007791067e8803ca0c38000b4080d6c300010880a8080046908005cf0045d9004e1da3fc01c4080016f268d2480040817dc10000cc80440c1c1c000608003cb08004810087b9004608005f30ac59c801405f43400420800e2f001390824a408b340072080e1cb003eb880620939d400ee061878001203a4f4009849477400ee27f4f8038a,
  0x6cd1c004e08003a110f7c08066080006508000d30262cd00b2915a50029607de34001e080f02b0002c8807008604d50000d8802c0805beb016f1080fc20c858005255dcf400660801ead0af87882cc08013ff0095b080340814033000c78803c2e0bf000061cfa64003222a9e0001e080531502b6b480420802419044e60802e3e6c6403ae6396780242080062b0bb9cc808a01f4b00016080046300783c800c0c6dbc001a0800d8754fb988028080086900853880980803f790003e88066183c1c00243c9c5c0004080044f9d0a3480200819c1300208c806a08000f123d6d8803635e26c009c08010f100648c800804bde400280801c130f123c801a080201b02c7b0805e02f12402d6081cbe3000228821808010a5009c68841268da8c003c0806e7701569c80060800c770488708050080460103c8b0803c08000ad080031d069e7900180435b800d861b9880016027bdc0068,
  0x8028f700c03c8020080448f000434806c29b054000c15c9d4005e08002690166f88036178944001a04d06802e805a9e800940800043080016f4e840101c4032248000a080a6bb00027c80924d84c000600801e130059808010080122b1a72a080a8080440b049dd0817c080aa8300176881fe080060700405480543960a4002a295060004008349610007e0805608002e74ac114800a775260003044da80007e08004a30036fc806ec86408055c616c50004e10deec001ecd12c80006080f7810002dc8006108600001208000b5013a04801402161c001808009f5045cac801e75e8b8000a080017b00e6ac805a59e380008402e2d801020800355052a3481ac03325c00b417929c0064080199300279c802008051b902063c802e5f7db000780697e0000e2161240006080224f0015f8802e08050fb035c4c806c09ad7c0014,
  0x8043e70326408018080475d014d9080780800c61003ea0803008023090216c0804e6da04c003008001a3080036d00a52500d40dc384001c0801da70262a4806608bb20700007883ec0c1b40003a92138400082644040040080024b08004e10114fd00ce5e402000360802c39005c8c81080802d1d000bbc807208007db008e40804e0bcc3c00040802af100068480380801073006e3c80220ba918001a0802e0300eefc801c0801ebb132dbc801a0801c990088e8804c01f1d000328c3d04002802b494005a08062d5000f78802a0801d990058a482ba080cc4100118084720801609001b0c803608006fd013d108078080016100f540802408001fd145518801e6fd62c0024080019101689c80386852a4000414460c001808004fd08d5c48014469b5c00180801ff30192f481320b5c100010080166d0094b080260803071001114807608b03800840800de7187c50801e52b6b40030080287501d7cc8048,
  0x309b401a02ef894023408004ff02c29c801608001b7012348801e066504001a35dd88008a0864ec01a406754c002e08001b135e500802641ddc4004c0800d2b003ef480900805d3d0141848050c8124403362dab100022082a90b0003e4801e08007277726b0800602e05c001e08003370101e8808a2d321c0006729198002c075e300046080261501ac1c8006a2c8b800780800b110024a8804208009ad0340a480ec080035f015e8c80ee0885e970001508018080024b00b34080145815480058055c080014080045d01c84080d001e4200050db1180000c08908570000c8805208003ad08003e50174cd002408008dd0044c480024a0a38002a080038b0088b480ca3c38d002129f35cc0060093b0c003a08000530311b88018080017bae8b08801a7192b4006a08003fb0c810080140dede800040800137080033b03eeb1001aab24a4002e,
  0x6d32300056080033b0c4054802870793400020b4d3000d0080028d18d8f0803e27205c018408006bb0029048044082b04f0007ac804008024170022a4813e08060e902140880121b819c00200c69bc007808038e1000bcc801e08001cf2ba3188306069e5c00be08006f71ba05080445120d8000c08735fd00007080369f60f400640800397c1281c800e03bd400034564cd800120800e570010148062081a5f7000f5080040832c33000228801408003a902e94080d608be00100005480d201e45000ec08038b70461a8807c085f56700012082a00a28a000125e2b04001e08000830ac200802c08030950048e880f0080e54b001eb880e401ae0000464b5dfc0054080006b0224948032083a8d700006881aa08004c700b28480b20244b0000608055e7003564801e0803491004f68801215c6fc0032d15de000280de6900008c9b08000fc080150b000d888046,
  0xa057c0002aaadd54003408045ad0191648056081eb5f000c38805204aed4002c0803341000c8c80282faad4001e01f4d000623c1b8c005a0ac26803d008cbf800d814ce980254c842e000de0415cc00340802ed3082c74802608081050029b0803c080017b00ad088034093cf000aa0212ec007e08000e3075440803601f20400100806253000924801e0cdb1800269cef44000a084159d000138802a08004ff02001c80120a5a20006608039bb017e44801e0800851c43e48806610000356763d4805a08db8800200808fb300b9a8808a080bc030007c480520805a850038a0804452af68002408058d50002f0809c080296500a41885b80800c610a0cb880ea0800dc701dc5c80585d546c003c0cd26c004e3eb9b0003c080063d2bc9f880180809c4d00c3d880480816e05001ae8805a08051cb007f2c80120826eed00018080240a38a80024,
  0x8001e7007a74802412a864005a0268f0007008002e39b73f0801824ca80005a091239300002480260800a7b03208080b4cb589800100803383021fa880387c9b080058080016f360048803c03042002ee06a83c001a64ec7000663b28c400f402223c033c76bfcc01b6595b78000808053230080388024082ca910003e0800401cb78000602715c00261ec500002408001330149c8803602d3dc001e080071310c010802e0a0fa400f2080156502ee5080820801d75046f8c803e213250006a51dc74008408016930045248002081cb230008f0802a08cc62500007c804e083675700008080520817995001bfc802c128764002808065ff0006b4815009ebe9d00000c8038482d1c002a08037a3004bd080600fef5000543391d8001c3c5af000f2080291100d30c81b09487f4009c080016f00ccec8118080094300ecf48062,
  0x4f35c0062080283101eac0811a08000ef0258948004080049d76314c8006080013302074880384054e800224365540032081280b0011208024c2fdf800c002ee88001c2666a000e607e64400340806caf00b3dc85605c62c400ac20888400d2080025104fdd0804808002f500c4208008080132706d6f0807008d20dd00003080440800f59010d388028c5b9080066080010705ddbc802630bb000078100035f07ee50804e062954000a080e7dd002ca0806e01bafc009c0449cc0012325838004cbc187000140869029000128806408000fb100aa0801e16c1f4000e080047f0086788034080150b003f60803c3de31800d8027d08018808106c70012c8831e0a6acc004012fa440204087c59100003c812208002396659e0802208010fd00249c801808001a308005d1015925002c083127900066480b2639750008402419800260800b9b0092cc8048,
  0x80002f072e3480680807b5500169c804e080017b024ca0810c530868012e0809749009224800a026fb80038374438001008006f1011208803203c874007208006070febc082b202860c03b80800c313751a4801e089df00014c58b6800160801b8301032c80501b2e9c000c3a378c007c0650c4000608007550025e080ae08013eb01a214809204a1e000427c7324008201a4780008051e38000ab6232c000c44eecc005c080008b05a01c8052090300000808876b500013081023c36ec00643b6fdc071008002830bd3d48006121b98001c080975b0006c0806e08012970016f4801e080163300a3788016080006d73059c80060802665000ff0800c082fe15000828809c0802dc5002a608018080004704c6508020161270009008010a50073308154080fbc5001308803805b118002e0804f8100236480080419cc0052080051b0061f88072,
  0x8000e313c15c801e147668002a0803edb00071c801804ddec0042080020931db70802808003f5013ce080140c74980076063a44001e1ffbf00072080d42f0005c481340800d031aa96480a80f0704000c0456dc001604f4d00006050afc000608ebeeb0000488014080174105bb50801001d01000c02ef7d000060b6d24005401d1fc0188080ba2500320c86d2132e7800820812f9100012c8018080a63d00018c800e0818e6f0000b8801e080863f0040cc801601a6d0001e0800e711ae8fc8054080014b00e94c800608019c701c98080120801a6900117c8002080ea6d000fc8801c08154ed000a20800c0802d4904fa88802c080065b1e1d5081c8060fe0005808691000b683a5a400160803469028368801448a5500058080001d08003a92f94014012081439500011480060801871011af08050081f5e90003b0806a4afcf4008a081f03d000828804a0800e09237ff48094,
  0x80f69b000e1c8494864fdc00720836a55000088801008016690f2c588012080001d0800029507ccd00060803571005e688020122de8001e0801ec705fb54805404a41c002808dbac004408004c70052ac8030080132d0d86bc80ca1ad3780026080359900aec48012080335b00a958807008ec38006808006fb0056988196080011b08873480fc01d27400320593b0010e27a03403c60803ba700065881ea024ef400541afab4000c08008590b58548044081201d002254806c083247f0008fc805a23abe00004290d780032080e017000634801008000fb08001fd010465001e080017f080028100ef89003e080281b0c36ac8052279d3800620801b590dfc04827c0834ac9000044804c3afbcc00420800161080018501e961005a0d3284003008181010006b4801e1741b00006080169f003a74807808004ff002c7c801402a13c01aab82ec801d820aa3801220af52c00520800059080011b20fa010266,
  0x787890061a444994001808000ad01e63480280808ecf003594800208195a10012e88018542a28006a0801b4f10ef3c808c08116770027c4801806bc0c000a5d52380012081557d001224805a05bb00001e040fd400120a6c20012608013ff002a9c80780886b5d00009c80240801ea10052bc80f205b9e800060800065062fec80880807a1b00072c800809784400120800bcb00278880345eea8000260804bbb01edfc8040a7241c016e426738042608018fd001a3481921189c8009205ac1c003003fcc4004811a544000a081b875000b40805001cde00078053c500028049f20000c08021f51360688038080170f1b8f1880360803f3b0020b48010080707900a2fc809c0824b1b0005ac80082456d4008a0800b4709f5b080580800259017f4080e063ed8000840ea7780060c5fdc80036081099900013c8088081531d002b5c81ec,
  0x802c390261e0815408004a900cd98822208000a7080013902bbfd002c0800cf100467c8096080aa5d008e108040d9a0100030080038f0177f0806e96599c000a215520001401e1b8005e08036d103ecf480e6da3f30006a08000bf08001c11e07450044080019900c2d480ac08044db001f2c806808175f30027f48180080098900718c80a208043a5007cd8801808004bd008ab88028088758003c029490006008001f7018510812e0c34fdd000004810e080002908000b59bf139001c080035f10eb408084336df800f808026830034a8830a0621fc003807a554000a0800107018ff0803c0800a490678a88018640ea800382379880082080254f000804806210357000ac08003350064688072080263f0091a4802436591c00ce080044900505080780800097080010d0d5d410076080127d01704c81220843e6700011080dc08000e308003710470e900540800665014fd0803c08dab370000188038058e68010008bae5d000018804408083510031408028,
  0x80673f000d2c805408003df01c19480780718d4000c0ac8c9900000c8006080008919bb58803e5cd13c00340801f510065ac80065d6b28003c0800101070080805c1cc1480012080a715000dac80a00c033c004a083889300013080826d76340006080683901a7c0801208904c000608002dd00d470808a08000895ea1cc80382bae9c0352040f6800240671a000060295a400140800199080040f00dcb5003c085f7370000dc805e080064104f638822e3aa604006e0800dab082d808322080b40b00017480241867bc006208f815900001080180b3300001208001af04af9c80ea0804393000388801ca04d9000086aacc00048160c90001208007eb08a8a4800a080947b0011588078086b2b1000078801408786530000a08028080410b02f2b0802a5f771400800807115013aec804609c9f00044080096b013f288006080d709006ae481180931a6100000c8060109d340026,
  0x80416b0015bc80108985e40050a411e40042070df0001622e7ec005c2c291c00880802351133bfc80260800f7f004bd0879e08b781500004c80044193340014021f74000c08e0f4001e55b050000409caf8001808029bf00838880f6086082700024c8056080baf1000fe080f6984d24008e080136d000c48801208901c00120800239187fb0802a05b734001209dd58005c08015bb059420800c0f9a18001c8e887000123c159c009808007cd00530c80a2079328001e08012df18d304804c33119400a20800065049020800e4f60040012532ca0007008000490feb8080080b7050002e2f7b0400c066dbcc00c8047644028e0800ed5028538860c080011501b9b0800a043efc000c080024107c764802c080315d005774801608002ef09e16081047372d8002acedebc00060803f7d0029f8800a,
  0x80144525c07c8006080048100467880120806bbd01ab7c801e06c1e801ba494b5c0428027d9c01d402723c0136080023301a2b0802008389a10006b0802208145bd001f74800669ea0000421b3ec4001e770c400090a27f2000960808e730027b4802c09c39400b4740c54007c0824bf5000114801a0800b5d00ab8880101199e8002c3f88f00034080023908002c501ba090032081873700017c80e8b6460c003e0f60380024c25150001e0802ce900166c801e0801a11002b48801616ca1c001208000bf1d08088072095ecc300000c802c080985100043487de391b300024080521b00997880020800d8b03e0e48058d98c0c0048236e8c005a3f327000720801d09000c3c8032125618003c080463d0229d08012019e34006608035dd029380805e08006410827dc800c04bb040072a2469800142528e00012080335f0316fc8024,
  0x803c5b00e14c804607f18800180800d1f099528812e643414013c019b5400303ed2f4001e054798001a0800239034a5c800a997a7000060800265080040f0067d50072080004f08001e71864e1001a08017f5118a14801c080215f003c9c803c080183b0f47dc80240a2126100000c804e08086a7004d88801a18439400540805efd006b7480120801bc5042b08800c077780007e08026ad02c6bc801e1c4308002208001751a9c4c801a08004b108004ff00355100c40800fd9001728807808003df00eb6880d808080bd00151880aa08036310009ec81720806c5f0008708642080043f00d3ec80080805a11002a94800c0808e51001f4c80120801b65007120804608001b77388f4804408038a7007dfc802a0da548008408026c3013c30800a03f1440014ab2ccc002815852c00c6035958000e080da23000c4c801e3664c000460811603000594803009b52c00141675fc002e036090016808070bb0028808056,
  0x6f2664002408003a147b0ec800236cb0800404641d80006080065307487480360ea81000182b6f8000380865d6d0000708058050a60005a08001c10584dc804e041af0003e08007f74cb4b4803c03978400461764f00116d2ddcc04440fdc9400be024de0001a0805243004064805e0803d85009450803e0800241072794806a0804705000d20800207a8e4013e08001b13322a08190080312d002580817608003a90102bc801c0b094c001e08009f700cea0801a08001611392c4800a0803871000a98806008439f10000d8808c081daf700020080224668cc001e8974800060080010701ca408080baa3c0017808004430468308056037394000608030670013d880c008001c10201c881a4081ace10000b081020824b9b00015480462000005915cc0807808018eb067a70802a15bdcc005a21f49800320596e4004c1cf9d4002a081ba1900052880da,
  0x52de84018c08a16690000ac836cdaef6c01e48a3a1400300a0d4c001203ffc00036082443900045c80140804c5700c964800a083b5370000a88014249f70003617cd04002203204000081f1d50007c0b3a18001206e73c008a08234b9000f00804e082e5650001448072080004908001a524f4810074171938027c0807621003860823458d038005e082868700090c8008b6347400fa08013bb01ed98801808e91850000188030083ea8300004880302a9b58006c5f517000d808007451281008078081497b001410809660966c009008001a500ed0c801a080020bc88b70803008111bf000790801011dcf0005c0800833004b288030718cd8002823c3e80014085c6e100008080547ed2e801ce9310dc02f41df434027a080042d0136e0810482b3c80054d9f1f0000c08734b90001b8802ad52d4400062312180022,
  0x829ffb000880823e04b804004e023988001e080002908001e705742d00020804159001e38806acad6dc004207d130016215420c002407dcc400e008009a9001dbc8006080166d000fb8805a840c040036080245f00df588130080049d0800617003e89003c22f20000140800b290456e8802a08208e500118c80ae0ab3e8000608001af014134805e080040f00516080fe08009d9714bcc80b4100000d3a50ec81ce6d4860001c0802c41007c08803c0804561000450807808002ef0060c081b808002e308003470228b100c608029210646cc80820816f1b0003c0807808106750000f080543c4488005408001d3103f808006082830d00006c803803d84c00a002592c00126e1d2000a20800511008ebc8080382aa4001e1fd2a0013008003d700c240803c0c23880042081ac0f0021cc801e037ff800f24fccac0058080099b00291c803e0a85480012031904007801d6a400b4,
  0xa3c540012090e989000028801808001cd3a260880400800359022d28800208002e7070ef48046028de8002601a60c003c07c4a4000c08033b90019b480a008009ef1356b4803e08000c7080017504e8010028080010f031c50803808062ff000a40804008044c9003240800608033cb0008c480020800125080050b00c671001e080aa390083cc80223d3d100042080013d01d7cc808c0769e404320811fed000fb08010080201b0a54b0804a088ab7100005c80280803ea10210cc8018080010f080017f01f165009221674800240811e91001bd080d2080486d005884805a4247a8005424b11001da080044502ea6c80240b6fec002e0820407000348805a0801e3d01ffa4802004bfa4003a08036ad001770802a0800fb304497c801216c8a8007a0803f5f00dcac803a080030500be508012080114700309c8072064908003801c41800820ab710d00000c80f206b530005e08003d705844c80ae0f904801762eb2d40006,
  0x801867001734801809cccc005631c6d000460800cb33817ec8026087547f0000388088041b3801b20dcd440136080557900325881260800ceb00255c8014080511700684480300802ccf0006f4800a080a7ab004470803002aab000565eb11c015c08031ff009154851018295c00340800ffd1ceef480266b6ed8000cb285e000580252900002080d84d00076c800a080038f007e18804e0610a4002a030228003c080018d080033b00c3f1002c20b618001c08522cb00006080240569e800140805fc50032b080226a44fc00420804f6d000c78802c2e2650000c38e0a8002e513dbc0008080123113d95c80220862a2b000138810a08ac7db00002c8034af83cc01860e394000a2080468d01329c82040806ff7000abc82d608091610004f88294080164f002fa08062081acad00012480060f449000785b3ae0002408002e3037838802e08c48f500003c8020,
  0x800a39031a048026085fad100005081f208024cd02a71c80ba75a1a801c628605c01880295f4013608003d707161081ee081ddc002839c39c002608044d7003bc8801e0801b650aa9d48028080dff3004a0480140c7874003a1c98f0009804c4c000e80802735004e90801831a940003e08479c00accf5c94024e09cd90011e080c55f007ee4807a1280e001a2082ffa70008c48006367650002c08002bd00ee78801e080546b00047c80360371f000640800bb75a655882d00806e150058c880080800455003368800a0800557c8fd848032080062b0c0620800a03f78c002c049eec0004095d6df00000c80860804b43004520809c022cd801140800a6fb38e80802e0800ce510b4a4805c085e44500029c801e09665001ecb0e648018a54d46401a008004e102ad1c80249e429c000a080051700d72880080dcb88009a6dd154006c,
  0x83355100028c81b00809b9f000944834202d5f80046080047f02a3fc800602fb8000380802ea500aa508018080005308004a305876100220805789000c54802c080046904e4ac800a01be700002087cd8100002c807608000a308005db044dc1000c0806a75001f38804202d834003c17ecec004e6689d0003c080035f00d3f8800c0804291001e00802a0a7e7a900000c806208000fb080036d0131c901da083948500005c80d80284ec0012087797b000160800a0800db7001ecc801e08ffec5000030800e081de850013048028083acf10006248198080003b0e8224804e080055701e3d880f008000a3a78548831ad9db2401680800305080034700524d003402d3cc001e09da10002c0800ac1023b48805e0810bbf00020480420d7e98009c08002239b5380804203852c006c2c5df400320800abd44a74080420801d3507a99c80100d1574007851534c00ae08031b100b5b0802c0b6c08000608063e9000f5c800a08023dd0058f8804e,
  0x800d8101407c806e26e9780022080c4a500026480202b35a40082080013d01b3f0800c0800199056058800842e7f8001c08057ef023bb080180800a853d7400806203c8d4008ac531e8002a0801931005974802a02998000c008000d332c000804201f39c01660806a3d001290820c08142c900393880640801a23198db0802a50304c05b80800a57b5f41c819e080074b007770801a01dffc004018231c0008080524b03370c800c080d495000584809c0800a1302f14480b808079c9007a4c8008021afc0004459054001a080005330a700805a41a85c003008028d50031dc8018045dcc005a3a8f580082a7f6f40080a456b4007297e8e00022803cc40002080092b091438803a0800d550044f480f0080011908004bd03b3dd003643fbd8002a206bd400c60800dab00982880b605752c01f8080b3e100b3e480700800e6b00b70c800204136801fe,
  0x6fc7c006a20ec9800260800ffb00104c802a43d57800dc08006850a32008066083f8e900024c81460819b230001588124096d20017c2642d8000c09b1837000010802496d2380010080b48b001f08809c546a5000200802e57000c10801c03487800440801e17033710805e08002cf4a95bc802a034860004a03efd4002408023ad006eec800a0802fcf0048f08026599cd400fc3a2f5c013010fd7c00d427fe0c012a080d199000ab0803e0829d23000154818a080568d001c80807e08382d500012c8002080a213008180800a05bb24007e08001150fae9080389e7200035808002bd0388b08188b063c0000608070c700505480880800e1d04368c8012080035f1d4f0080300802e7901a5e0802a0800329044814800803a53400460800257011fd08044081de210000f881da0961de300001c8154080683f00149480802b384c015608c7d8100002080100802b9900e7008006,
  0x118cd8014e31f23c001e080035534a13080240800061038e38802c08040eb001250807c164cb800020805fbd004c24805808092d5000ffc80080802bbd000a64810e0815a690003e881bc6e1d000046080007108000b52718cd00e408065570004d480560800463066a00802801dbb000140836115000478801665f25c0062080332f02a1588034b991f0004801f6e000422d60b40006024750029008001d31279108016656124013e27d5a802c60804207000c4480fc964054009408037010599ac801208003d1018fa880141308b0002a0838fbf0001cc80cc0885f0f000134805424bd7c000a08002cf007e48806608069a3020814803c0928ec006e080325d03f36881a207fbe400904144bc001a9a7030000a08002d700789c801a85cc4800120805dc1013304808a082bc45000550804e276e2c003c43f17401000c153c006c07a424032c,
  0x9b71a0006640ca540342bf8e10000408000c50615d880962073cc003c121a640018534894003e798f68004e5db40400060805c4d00c7308564080027702dad8803c080986b001c1080160800a6f006504804808024df00429c801208019b10112b0800e0806227027e9c804e080fbf300059880160800f59001a348024080083f02e3ec80020800371050240802e080017b1229f48158080139f00587c80480274f400960800115287bd880120800e7514f5ac801c09ad94006c08135610009e4800609a158003208001fd10e0d481b4080094300b2d4802a08006d903118880620802f7504f31c86b808078950031ec8008aead840022d1c490001a07f72c004001cc2c004e08001c1071ac080480de8d0007e0857b9b000054803e0e5538004004d3b80014081d42b0000b0802808002dd007740808608011c50420948022072b1000500801c0903ab50802a080035b03ffdc805a,
  0x80326b00335c80880801bd7009ec48182080011b13588080f40268c800420804bf70054248048058dac00060800347153348807e1228a400aa080038f071588803008000e30215c8804e0d85cc00160a2600007a080224042a7d845800320f97540016080b76d0010c8810a08009d900d8bc800a044a0000320800f31002534800a08059b1006f48803c0804d8100297080140800af354b828806008005a7008068808a08004b100dec480a208002d700ab7080e4457cd801560cf2bc0168075bcc00b408001b708003f500c795002eaeeb38001e080014b02ff9480260804d83023d40801002f160001808006fd00291080540800679012bb88114080011b27852080c008169a50001e080360802fab0071dc83c606db78000202f99c004608002d7006a38801e08002f90301a48050080005908006ad043c0500520825a83001098801a023d5c0054258efc005819a6c4001e2b10d00038,
  0x4b700c00b2080006b02857880440836b002087a5560000c1b3438000e08010b101568c804c080863f001d4c800c03ef04045c0802da907f3d480840801feb026ebc80a21c2b2800144babb000940804ac3002d788002330934001c0800853003f0c801238fad8006e08000f104fe44802a09dd78000c419f80001093762000380800d2d5e0190804206ac0c00540df474004e025ca8002427d820003c4abf4800240801f4b079420801c0802bf9000ee883c008116bf00037880fc9e7b10000e032c7400180800e950021948010099965d00000c801a08008e104b7f081b602a11c00fc35237c03ba0804bbb001eb8808808205450005888008c413480010bfe5a8001e080040738b3ec8018080028d08002e7007255002007de94002212ee08007a080041900490c808208029c3006450802608002390bfe1c800a0802a89004b90806e,
  0x8002b35b6adc80120800bdd031830800c073098009608026c301abd4803807130c00486f6184003608002bd015a0081a408003f102be38810c066de0023c08015410025788438080046900f6f8806c14362000c4041d18003e0823917000064800a080135701ebb880204787f8001c08030e500249080120802597000da4807a080421f000488803408003b3006e70804e08532d50000b4805a50f28000362790cc0128146c5c002a08063f5001a30801c2aba48008a6c9f54003808102bf0004cc803a14bd40001e08000d3080012505c78500060803e410421988020080028d04db488030081dc1b000088802e09b3cf700000c801a2ed4e8071423e5a000100800ed5015780819408085ff000568800608df5a9000034802404cea4002e0800527340d28800c080155f231f30800223f27c001008004fd456bf4802a948be8009c0893ec500006080563a08ec0004080af9900066c8068,
  0x727c8001202874c0026603538001c988c500002081b5510002bc801c080227500101480a408090430068fc803c081b59300016c804805674c001e0ffd8800b4c3e7a0003c0859659000178801c0800a8b00ee508024080804b003678801a0803707000b24801e080188f000ab8803a08005c90028d480c836d1ec003c08090c00700822933000114800e11dac000040800959040848804427a9700076082fec0038084acf30001e48036080bc23000d78800a08201e90003b4800c0804de100065480623f6f08023e04d91c0030080bc8300119481a6080394d001b1081980805921000e6083ca0801ebb0026ac801208000b3039f48800c0804229007710800e080047f0f5624c08a0800bb702b460802ad7a7c4001c1e54e40084081116700042c80805eb64c00160826ca1000060800878adb00024080385f0301588060081082f0001288010081342700034880260d76240004,
  0x80092301e2d0802a3deef4001208008ef05a2588020081d63f000b9880660800de500250c81f8212b0c01da082f02d0005f8833a039ec401fa080378d002540809c08151450001b8803c0216100016121e540042080017b08001f700cf61007208093dd0001ec8008080259f0cb50c806c3f9334001608000250800035292819003e08000a3015b5c80166630c0001e235b6c0012080875b001920800610eda400ae123f780206086370f0001cc8022080160700940880ce4ce67c01a20801cc9033b2880b003114801b6037574003404fe6c0008088a8c0012080b053006c208246080571f00478481240325ec00604eb484001e0800d13009510808c0801a93008e58800404be7000260b6edc002445a94c00061b8ad000040800a611902788018087828024c08009ef1f248080fc080306700d5d883840508800014082f9e9000148806603e00c000a,
  0xe8230001a4145ec002808001a3080035b01e0b5013a7f80b8000461cef0005408007c90218e882be0805abb001344810a0801b47021ae8802226e55400685e6364000a1c545000060800755002a8481628ce4a000320800d8b00fdcc80a2063ad800fa27d65c0062ac84400208080616f0015f08096080628d0069fc8002080c00000408006ad0276188014491ed00040072cf000140807a23019508802e1743e40080080d7fb0022dc811e01f65001043cebd80024080017b05c740806a03cb7c009e0f9d9000c46548b8000605d80400e006c4040046084f22300003081aca85fc803ca0fd35c014c080349701130c803005b81400601753c4007c0804c7f000d2c803c025bb4001208000b30390a880180948a80072124dac001a437d700012019a74006a3474d80084,
  0xa136a002300807e67000500819c0f892800480804fbb0201d8805005f228001224409400520800259080064900c9f1006e080008b08000fb02285d0064867114033207626800840801e4d05ad4080ae3e3414001e33f11800460a8aa3100000c8018080bb3d005f7c8002082b07300005880040801c450238e08108081e229000090800c09a0f7b000018802c0824f2b0008e0815ac2ddd4000e02fef0005a0839a2d000184802a14c828007c0bc5b0000608005bf00db24805c0e884400d008273a90005dc817c727bbc00b408033830287e4801c35267400380802069000854806a080099b10c110801813c920002408001a501ef7881260581f4008a0800de713000882360848d15000044816c08009ef00e63480ce0800529022af8802259e77c00f608002f942ce8880200f4b2800481873a800a808002690577d8800408000c10351c08014031748000408035bf0463b08060,
  0x80005308007450354810004214bd800a408002951cf0d081241af0b801ca08005fb00502c800a0800371010ec080180800f950021f0803e1116140010238c8c0044327c040040021504003e261eb0001e0376b400d0050cc40008076e1c00b4080044501363c800a1000053177e88815e09577c00e4080a1ad0009ac81c85fd0dc003a100000708000a7626a0100ec0800d2d01f498814e101c7c0012b13348000c0470d00006080e95f000624801a0808e8d0015d080401674f000a208086a50083048176b3026001000801a11085020816a08010210667648028996264001408073df00295c80426f7ff0002e01af9400300a688400a8043e54002009a9b4001677be4800e4080147100b3d0809e41a58c008a08000bf014800815a266bd40036550f20002a08086ef000c6c803c08006ad002c4c8014080741b0001f48046,
  0x8df1c00940803afd00b784806c0801e1704db4480fc080003b043fbc802a08018850114f0800208005d5028e14801c080615501d9c480386a411c00180801d630abe0c800c0802275001ce480ba183aa8005a15926c00843d51b400be1d685000fc080023b08002f9007d89021240115c037e984f38000a08347d100072c801417fdc4000a08000fb037a88804a35941c0006090568001003037800ec08064c10009b080700807d3901713081fe3ebe84002008213fd000094804608009ef004368800e29adcc005e080098f0355b0804208003b3039a1480680800251080079f00791d000c0620b4001808000590f2e64805446205c004e0800ad900541080042db0e800a8080128f007de8803e0bd552d000004818a080775d000b5883540583e000b608000b523e234807871185c001e08081a7006f28801208006f760d4d481c05c4a7400b4080009d080058f02d235001a08080950085588024,
  0x800bb700180080fc08000350c217880e0080c2a70001d88072d305dc00660893fa9000028801627035400fc587cdc015808000df0232dc814e0803c4f00ce5881c40800043080009506e86100040802149149ec88002078dfc005e0803335007068800808018a70085d88010bcdf7800ec081a7d7001910802208024f5001d94800c030b4c006c08031c3003024805402723403e60800dd57c66b8808a026bac007e0800e35380f388010172fc800e60ddf2c012c080175d015d9c802803000c0026120c9800281970e800320802a1d0020fc80160d8d38006c080c92f000480806e08001cd02084c805e080145911f6888002080c06d000d24817802ebe400480800f7f04dff480f02317bc010a080e1590008508006080082708009a9001b8d00120807d3f00b24080160803cdd003e4c8024080030510881c80d2929f28001e080056519d55c82340e4f9c01086b670c026608000b303d5f88096,
  0x1be0c0000608040a9008234828004bc84002a08015650f9ba0800c5c71980006080094f153e4c80ae056a6001fa0e581400ae08007db0062b080c6080016fcef11c804608004c7002e6880200834a65000328803c08dd61b000040804e0608ec003c028c94002826c49c00ea0a83d800ae08055f301104c8002032348008208019c702619c804a0801ad7004210818a01f1f400480800e35005244813e08002e3005fd0802a31d09400502444240082080e2ab00520880a40272b0004c100014b291558804e080067900309c83600575dc0020080289f000a94802407d5dc001815b45c00360801ec100fb7880a208002f92e0c0c812093a4d400180ad57c00787c754c001e0800e8f003a1880961c2f4c00a208016a9001178802e961914003601dd000024080002f40300880a20800527003234800c080038f104d248060080335b0038f4804e,
  0x80083300fdd48096080108501509080082c810000060802c170029b480460802c9300163880180930480056031ec400060802a2f05bb8080b2057f9c001a12a948001244dfec0030404bc40066080032b004ef8800608011f500145c802208004e13600a88074d567a0007208006bbaeafcc8052be31580162538fd40090097e9c02f409f5c2300000c82d2595358000c08016e5141530808a080025f007f6c80e4080328d0578a4801008048f70027e4800e08005578eab5880280b7ee8000c08004b100843080084091c000484cfdb0008e08002bd05718c808484abcc00260805d3d00f2c080120252ec00940e54c400d40801ad5000ab4809608091c90046a080120222ec00520272b80018486588001e01c7040038080124103b68c801208005bf01610880f00800745002d9882f4082e4990001f08018082fb490006208082080986f004d4c800e,
  0x485664000c05840400125b49e8004808003a919210880b00607e800548c1100007808170ff000490802402cc6800040812d910000c080080262d000160802e9303549c80360fcf780002080146f0d6a248018080185504c69c803ca3cedc001c0807a270098c4804e1f70e8006608003970a014c805a080015b0800233010cf9026c2d1c4002a4080e401000df883ce1f4a1c00160d959000060800ad9078744800e08007bb001e3880b80800773002178807e08141b90012b48036bd38d0001e080042700a314801808009898e86fc800208009f507f7c080060800ef9419f248072087ad0007808024fb000ee0801e080293f000cc480880807f430007448044080535d00736c807210ea4800124e25b400166cfcd800060803491010a648002145f78008e1c8bc400e604bca00124085ff9500010880ba08000b501953c843208064a3006240803c08000b34d2db88006,
  0x5e777800506c1a6800161d8e0c001844aaa400b408025310797f480020802f51001c70800a0800fd93f8c34804828bc9c009e080217d001db0813008038c90051f08038c0422000ac08003a15d6cd88032a5dbdc0042080009d018b2080fa8f090401080802011010614813201a5f8018008033d30275e8802008054e90028a88144087aaa90000b0802a04f8440040036e4c004a01dd98004c2d06f0001e0801ff30645248014080024b80b4bc8042031088007803d2e8008a0800df3024ca4802e08019ab001a28804e038cf401e204f1a8009c08001eb42e690804e0802b9900557c80280800c2f008424803208014b7003c408016080025f007cec80200807d1b0182b4802a08008e9005180800a08024dd01f2cc807e08016cf01b3f0819a08007d33816ac806419f4c400860801169007388848c08308b70000708070080164f0719d0801813c8c000ce080172703965c80e8,
  0x81581d0000e8806c039d30004608053db004cec80200379040058bc084403780808851010d4c800e1f85a8054c01e5f0000c707c480016080a9eb001104800e081909300011080900ef3b0007e1625e4000c29acac004011aaec00247c90d4000e087aecd000038800a080059500939c80ae27e478002001c0e8002a08006d303061480167f51f8000601b594000c080083f0026c4804e9e374800021d1c7c000a0801693003990806c0825f6d00007880f2080a175008b84803a08000ad02058080fc08007cd0253f8835cc174700060113bd0020806d20000020816781000d84808408e66c003c023554005808097b700b7fc805c08000bf01475c801006657c000e17e2e80120080055d00d2c8807660f1ec00fc03294c003c080025110089c803e070640000c08142810002c8803c71e370001c,
  0x82be43000400809608000890201bc80040815ddb000204801840a45400120802afb032e388026044ca406d6080071f00f180800c9c8cb80098086b2e10000e8800a080387d05ba4c80de080006d0800199098c29005a080529d00ffe480cc4610c400140800185037d748130022a1c004e080001d1743788014c0b930000c051848007e069f94000a080092b0f75d880206b9248000c0806803004cf08034080144d027e58800e0ec44c004819e6dc011a080124101fa4881900823a890004688002080319f000764809a08003fb016d1084fa080e6d50017b48148b0025c003608047c30057c080b005276000ac0800c2504cd288026337174002a08005810046b880300e11180018080092f41e0b8801e08118a9000c5c800a035508001803ac98002a08020e705df8480121b8e200020080043f1497e0805a143264000a08000710979c88044336f700048080030502d8c080cc,
  0x8008ad00241884a66e1cac00e4a7e9fc000c080195b0043e4802a0800dab076d0880880cdd28002c01cc400012080538f00ba2c808e080010f011a008024080001f080028708263900660801549000bf48048081447f0001d480120800251291dc880a801b2e800500abae8002e0d05e4001408002d70775b4801e0800a61002318807c08027ef0006308024080125f190cc8809008005cb08008bf002959001402930000e8121290019a0817abf0006f4830a0800c910345488068033d2800700491b8001e01ba74005a1d0c280038220768005206111c00140800c9d016afc827408007cd71f0ac800c08009433c4d64805c0801979001abc805a080024b0800335021aa100540800b570060f880100800c2f7ce3d8805ab5626c00180837c9f0003cc8050030a2400241993ac0030080bc4500028c800c0803055027d648022173c10000eafd204002a08abb45000020801e3d1c5400d2,
  0x8019310009c0800208007cf00d45480361299b0001607cbb400121dfb800054046188007e1a6124006e100006d11510080161b61ec000e080062f102308803c0805c390079c0809a74c184013a01b428003c5f1b6000702174400090082d77f00042080240807c490005b88050051a28000a525c840032a5d3c0016e01b6d4028801bdcc0004084155100024c80121b370800b42e20c0001808013bb005850804a080bdb3000fbc805e080118d106740805c051038005e8d49d4000c08000bf0277a481b67619b8001e0829b3d0000e4800c08002ab00594c801e184188006e080f70900017c807c08002a108005ab010df5015e036b080064080279d0395a0802408013f91ad1c88048080052953fa18806608000470718148008081a50f00043c80100800aab0223a480360802419019da080320800617002cd4802e08004a901212080680800b290c10d08274,
  0xc86f4007a37f3d8002808001190199c880420847dc10000548038080024b008324800a6090600006a7ff1c00a28e7550006c080a8c70005288036635a84001411d5e400b208012fd2f6100802008707e300004080b891ea50020a0800cfb65483480e49281c400d808004c7028d648072080354101f56080020815adf001f04800c7980640058080299b04f1dc8036a982b80266033ba40126087b50003a0800a85002db480200803ec500b3bc81003194f4004805cc4c003c1d892c00320800c910393508046080059900486c803e080155f007e9880340800053080014b036301000e23696c00780f7844012c56263c03cc08001df00a5dc801eb226b8001608007d305e5b48012204c48000c080480700fae08060080ebc10031e0801e0800e2f07f2fc807805facc02ae081cdc300009881f80803e110005d8801008026ef006678802cad0e9000b8,
  0x62f700086080023b0284848010080020907c1dc805a0801843000a5080362441dc004208000c5125340805c081b6dd001538801c34797000f894ca2000660bfc8404120829aad00051080f801a90003c4088a0d70000a88042032d840066212dd8007a05ed9c00120800db700619080420800e35292fe48016049b6000180871021000150803c0800e5702431880060800871a06eb48026080107b0561208006bf8514005a0725200010cdcf800086090ea4003c0800757009be48010087c6c00260951700034080077302d8e8800c404370003e0802d49000a0c801808003cb041aec80820801835142f20802c813f38003a031d9402482a60bc039cb79c7c01b0080006b5aa24480b408005170030d480280809b2f000294802090d55c00060800aed0019b88022205a040012080026b5eb00080900816d7700066080261452ac0094,
  0x14980400181d2ccc000cbb49bc002808012290023048024088f5090000b4803208002cf077380802a080102503072480120804d0f039328803608127fd004214815c0802d9d04cfe4810e08015c10111f8831808002f5068e8882ac0801b83130e40801e40864c00104b7e3c00c608002c540444880b60801c1901f334801079019400360800e35006d20801808024c500d8f0800608001b10d8eac80060800455029bf8805a022ac400f20806341000f80806c11915800160802ce3001494801408000df08411c800c0800053093efc807e080019908001c1059241003c04d55800161c8bdc00d81ed29c073e08000ad080023b0280b101040803cdf002048802a0806a8d00464c8024080012508001eb05e72d001613dbe0000602595c005408027af00876c801a020d68005401c4b000a0080202703d7d080080805d47001f40801c08031a9002c288050b419d8000a2d1344005c0801bef04c39c801e711a600028,
  0x801aad03d6c88486202d94000e08006a392605080100237300026082ca250004cc80a608068e10020b8807809a6f8001e0808ab500060c8032040298001c02b650006626b644002c08060d9001b2c80221ee958006630f0b40038083d47b0000dc801e080003d08000a70531b1005408010b103d1788006080876b0015a4806c,
]

theorem S0 : RSFrame.seg 52065102000000 52065102996592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014014414104414415505515554515145554555544555554115555144505505551555504155554115154555155445555515114555555114555115514555515555554515555555555554555554555555555555555555555514555555555555555515555555555514555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065101991808 0x0 D0 7467 = true := by decide +kernel

theorem F : RSFrame.finOK 52065102000000 52065103000000 52065102996592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014014414104414415505515554515145554555544555554115555144505505551555504155554115154555155445555515114555555114555115514555515555554515555555555554555554555555555555555555555514555555555555555515555555555514555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065102 * 1000000 ≤ n → n < 52065103 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065102000000 52065101991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065102 <= b) (hhi : b < 52065103) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065102 52065103 RSData.cov b hb hlo hhi
