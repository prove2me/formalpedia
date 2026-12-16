-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065147
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:35.072685+00:00
-- url     : https://prove2.me/submissions/61b4e10d-0e6b-4d50-924e-c82ac4a106d4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065147. Every even n in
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
  0x8065e3004314808608003d1013928806608003550062fc8216020a2000100800fb30061808030066d200050a374800028b46390001404d4c80054037c60002a08004cf07fab4800a0f8dd80042080158f00b3c4800c084a3a70002f480068383b0003c1637e8006808323590000688052082bb910006e480060370c8004a11365c010e2dc8680064080007f080009529622100ba08004fd01aff483e005185401722576580410121e2800641769a00020060a6000122ae894002a2442b8001208000c10800647021e9d001c0800565012264801208022a30121f880383a6258001c0801b4702550080020800d0f006c1c8030057c34002e0808e010006c080180994b0001e02fcdc001a098ae000280800449003990803cd54f38001407573000061ec7ac00460803d33008058800602c22c002c1a132c161e,
  0x8069bb002f148024099c79f00001c809c080475d01fa2c80163b0f2800300800bc3013308800284266c01780801655005d9c800244d3b00034519fa800309e743800441f8b2002142d57a800de08043270009b48564602484003c080439303947480020802d0702bcb8802808006555fe1b8801a080393d01435c801e0808b910007a880d22000005080004f3147dd000a0e2a400026088693300002c803649cbc8003a59fb140014372a1c005408099c7004624800621c5c8005e0800cf70011648054080827b00656480062584c8009008004ff022188800e08597c00700815a43000174803008045ef046644811408086b300cb94801a080103d0018d080105defd000e60800c73005b7c800a08014d5003b10813801b780014008018d7000b0085200800d4f09d5c08032080b14d003724800adb6648000e08e73c0072599428000a08000d3050c7c80380800e874edebc8010,
  0x802a2505d54c80120800139080015b00efa10032081b991000c04800c0804e1d01853c805a10dc50001cc7d4d800380d00a80016080009d080017b01926d002031381c002a080057700a138801e09902c004206a6a800e80800a750cce2880380800ae50054f880060844e7500009482c40800e5d001b1480ba0801c1305c3c081f808016f901d5f0810003a530011c01fef80142177dec0006080371b002058801e0ffb04001408000b5094f0c80ca0800f310119d0802013661000280c5b80002c08000c7020638802802e218012c0cf18001940800db714b1188094080e4c7001ef0800808786670001a08010076800001a0801e6d100f04808e080017547ee30809e0c8e9c01380802ba5007fdc81e68016e802aa080105102e6bc8102080eabb000ea08056081dc4100052480180b0204006a08005f3013cb0803232c8cc002e08008f50c855080660816af9000d148024692d9c0014,
  0x1db98004ea36bb4000e122540001e01986400180b7961f00000480040b919c00080800c2f77c7d4800c091bd400520801ac901a700802c080292300090880460812d7300048c807e08002511e2be08038111bb00228023720026a08dfd650000148192065dc8000a0a0eba900000c801a87fca0000a0800293d4f9648006080006d0800133249c01003008012bf00fa20804e08000ad08001af0e5e85003c080027709699c8020080139d019a7480160800c415b25a080180810631000210802a08006070b57ac802608fd7f9000010802208003358200448012080033b743cb880085bbb38006408091610075f080060898be50000248014082293700037c802e072d80003c100015153c6b8806c1b357005524f01dc03180816d3f0001ec80087ea1bc0046080167501fa408050080dde7004060801606564c0014086182b00013c804810ca2c003a0801345011ce8800c0808a41002070803801d740005e,
  0x8000c704e8e880200656a8000c1c59b0003408004275b069880065f76fc007a025888001c08000c5016ad080980808a7901322082400805ced00026080b8080034703807080aa038b3c004e2168800054080281b00086880649630f000541b355800921c3dbc0022080013d0219008104080279b013a1880064d5754001e0828c9f0000d0807c0800c9d00721880ea0ec604004408edec3000064807c080202d093dd48012025740023c080030500546880060801a21049214800a080041b080067f0055c900c008574ed0002e8811408000a70642008006080229f0010d480180800b89047f6480540808d0b003f548098a58834025c2ad59c007a08619ed00014081a8252a500006080064701d4fc801408001a30e5a248012080007108000891e6db900242bae700006320ce4002a01d0900034533ad800d2466d3400b4087c2401d60803f91002830825c1821180090,
  0xf1020002c081624f000598801c1eb6d0000c0808a23002d488014198f10006a08003f5003e048038088eac00fa0bc7d800ba08002590133bc802c0c866c009c1737340036ae5af8004e0802f41009e8c804e080095f00ac308022098fcf100002482de02e3f0003408426a700034880a80800257007038800608007cd2e03d4804e080454102ddb080503d0850003a0800e170047f4800c0563ac005c0805fd50021bc801e164570000408023950b86088020593008005a2c7f2c0036080c3c7000418803a10bf840212c705700148081e72d0001e080f20801ea118955481c008002e387102c80bc081230d0029ec808210314000203800002992c4ec02808418090000f0804a08068d100308c801224e8b80120cc3c8803280800bcf7055288002c7ba3c005408004c100b4ac8012083248b0002c8803408032f9002730801e080024b0f58a4801808031db02fdcc801e,
  0x800b5100a87c8036080a2830022f0800c0ba24800a032782800140828bd7000cd0801c0478f800060801cb50707348158044a1c01180d35e4001e08000c708001e7049411000c0802a6501dad8801e080062f00a26c80ae1f27e000620803161045f1c811e0800dab0bad2082d60803e290014c4803c08004b104353c803c02fc0400a4020edc00d2067c1800720800b990056748046081a6b900082880f8030278009a5026ec006e0801ad71208a88012082ee670007fc801e08001cd015908800c0800871017530807e0800e5949091c818a2c62e000b00800a13088540801c0801e01002718802a080048103f00c80140e1dfc00361952e0003a419544003208116f5000628805a0b215c007008020690d3e24805008015f70f734c809008018e5000d6c80dc080bc8f006f0c81d608098870084b081cc080059302d04880ce1b6c0401c20802ec300eb5880580804d41002da8801a0c2bac000a,
  0x19b4c0066080038b375a0080228bbfe40012080002908000e56bb8a9006004354800140800685035ff0801002f4f000120802a4f000864800c08005db4d71a4801e080055700634880320229f4001c0800d79018ec480662800003bf48f0801a41cc74001e0807115002bc081c20fa9c403e2080eaeb00013880c20238dc008229e6b00032087819300010c802a0801f01001658801e0889cef00008c80ee08001c9043c20802c08082cf000958800a471da400121842f00072080b38100050480d80209f4000e0800ec300de2080100808fef0003c0801206933c0042080020b00b208807802cb08004a081183d0003a480040806e4500246c800608024c5009c00807408013df0022e8803008009ad0987c8806c08216af0000a0801e082c75b0002bc800401e96c00a40801d2100262c81d8080008b0247d483f26f02c0012008008a5009280803608009ef002eac8052055a100080cabbf0002a,
  0x801b4702e4b0802e2841e40024048c24000e08019ed002050800666d30c00220895e0000e0440a40054083e35300052c804208052ff000c98800c255d00009606c3f4001e08004c72250888048d418c800308c11a800c60948ac000c0828f1f0000dc807808495cb0003ac801c1058dc003820230c004008008270ce97c800608006470cbfa080600391200012086970900009c8108080287503773484922588580008aa1248003070e2a800522874cc002ccb25ec002809008400120808231001c38807e040944001a0817281001af88006080356500080c80540c34a3d000004806008009250018c4803c25736c001c3df1dc0050084a1bf0003bc805232fcd002b402cff801a211187c016a0801b31002cf08010169a10000e048b8c01a20800e2f017f70820619e374000c080179f0052948030,
  0x80022324a6208044080039714792880f6080051b015a84801608001390fbb8080f0035520013491e05800b4083442300025081c81d8240007e0236a40004090870f0000248018315d74001a06752800b20800241020a0c804421b3e40108941fbc00ee08009e30d8f0080b00ae020003608027370cabc4802808022f70ed414803c08031030176f4802414dd440002a92c20003008006ad002a408046037e6c0236080061f470078829830538802120c8eb400fa0800445d4bf808036a1123400240c780c00fc100001383096480120a2cf00020081e031000f5080220864d0b000084802423a384003601fae800304781580026080637f006644801e080db17004330800a080527300387c80bc082df130004cc8018080048107a50c80660580b800300800c11002f68808402eee0004e068df4050251f60000d80377d00170,
  0xa283b00006081081100053c8022080388f0020a0807208506d700027c802c0802d4d03736c801e52265800820f354c0024080723b003d5c803c080119b00e43c8078080020b00c69c804808003fd07461c80120800923040c8080181d84100020080606b000950801e080254f02ec54802e0801aff110058811a0801c990ca5fc80b40800f430019d480240804553003d8c80140893bef0000bc803405a1a4002a08013ff04da90800c11a8b80042330504000c467d240062080004f080005332eb2900a008000890a48f880cc7bc8a000ec08010791b71c8801c0800cb9012ff08302080032b0a5d24817472bd5c00340309fc0048080059f09ecc4804a08197770017c880fa34e35402cc0802a6500055480461f17c0000e0804c8d00059c8090039b6c006608030fb01cb988010080006b04cd888044080346d000850803607199c002e0800b3f007398807e080074500b394804e08039b30127b080020323740046,
  0x8000a70800455069d5d002c31300400060c75100004084f1750003d8803c080118d034bf0802c0802f4d00b938800c0411400022080293f000f2480300803f59001a64802a08008835edc2880681f388800182dfce8019823511801e45c6e500068170a80001e08001c13b348c805a7f6f9000dc35b8d8002aa8fe1c0090b8e93c001ec16c98006008000b308005bf02a3790342080af5d0003b480bc32ab5c00248961040046080050963004880023d778c00360f6898006c0805c51004f308046080086901380c8150080025f00c87c813808010730b886c807a085e0550001c081c20800a9301ba9c806a14b848002a080008909c39c80662a8fb8006c08017cb009c90808c60b6980094071b50000e082a1fd000a3480100344ac000608014d50234a8802c111a10000a07bbac003217b4a800961538fc025e082536700047083c0,
  0x8024a10021848008137da4000c0817daf000f8c801e080051585aa20810231ee8401f604911004440903a63000048811408008411b9600804a08a4bfd00005c804208000e504c11880366ef1dc00660865f2f000070803679757c00f44f09a40002532b38003c0838ec70001a0800407de08006047953800c60800119035cac8026080431f00f140801e068e3400221623c0001820073000180b622000201de06000541fb758006008084af0010888216080095f092d44800c12fee4006458686c0036074ac00074080023b0665a8801858ad9800103bdeb802be97229400080809185001fcc84620801c330014f8803a03bfc4005008003cb0800517005ce5000a080085d002fd0801806bbe00072080092f90efdc805a0ed678000208038530038cc80220800f0703588080860800c11002be480540800d8738a34480160800fe900b2e08006,
  0x80386500189c80540816723000a2c800608001b107bc00803e08c3067000074801634696803c62dc4a402e42b7fb4001812e1640028ad4d5c00080c1ab0f000004802451329c001e0800449033710801009f4b0000e85526c00180767240034080d9f70024b4806808064c70159348052c95928001e08000f19f333c800291409800240801349002aa080700800c5f1629c0803008000431000049037c21006808007cd07c91080340800083080044f06b7a900140fa58000d00443a0009e275f7400d0022d34035622b54805500809a91005dd8807e7bf7ec000c0800905007044801432af8c003a0801525002778809805cdc8001603201c003023b98c000c0aa2d400320ab0b0001c1119a800020800c7300737c80100825e4001a0800e7d0023c0801e1fec2c0082951c00005603550c00160802e190067088012,
  0x9b748d000014821007969c004c021bf40024050b2c00120801b3b0085688042080025901f50c81440811cbd0005c4807a031bc8002a08000df1c184c80060ea2a8000606dc24008871d0540020080199300281c803a08319030008e8800801a818000408001910137a0805c08030670004e880100396480030080afb7000588802c6a657000648053c8011a0a067d300000c804e0806209000a9886f002761801380802987042a6880180803847005778803c1077c000540810b9b0001f8801e09c79ef00000c806e080007f1cce808006864b8c0012080296f00fbf08042081b0110001c480960816637000220802a080164f004754802a080152b002e58802e42120c001a0817513000128800a030fe4000e08080f50002d8801808001af08002a100888900060788a400100801afb098e8c800e0818af70002c0802408006bb0029a8805a080127d002f0c8018081114700047c80340800233011ae4803c,
  0x1aa5180064076110006808002c501da80802408002f9018c68802221e91c00500804423000af480180800347166abc801808cc9c007e08644d100009881aa080015100b9a48172150b4000e4080125f001848805a08043a90044f4816817a324009c08004a9080059f00339d03b01a49d400343d72ec00445cd454001e0aa210004c080017502b938805ccd852000182d12b00060083686300023080220e4dec0024a00b54001408fce3500001481fe439f4000b8080025f1d5f5080ba063114012208013eb13f948813802ff780030215db8001c08518a5000030803801b0e000960cfadc00a00a9af3d00000c801e080392f0036788036080c95f000e04808608004a3004c00820408127fd000f08807c0806065008d00800c446bf800904b36180024080002b080003d0d5781000608000e305975480f008026dd00a2e4800e0801f51002048807c021d80025a,
  0x8002cf00993480160690d80044083799f0006408018021910000a080a51100daf4801208039dd06dab88096080f50300147c800808027d102fc2480969d43b000a2082c8c7000134802828ffa400a20800ddb1dfc588006052ddc00320804f4901d49880188badb800580207a8003008081df000528805a08001cd009c5480480805701000354803e3fccb8006408223af0002a080600488a0001408000efbf790880180805d79002a38801c49ecf0001e08079af0014c4803c3d9a940008080036d0f99d4801c08029f300b76c81bc14013c04220816c80078068c18001c0800551391b90805408000ef045d6880060af02c003e08008f50d520080160f7674001e404bf80060080041b0045788038630ff8007e08292400541cfa9c004c08002871a5a7c802a0806c67004818802a08006470033fc81d0555f4c002808069970008c4801e081b3890004f88020,
  0x80378d000abc80740800b7b015e8c805267b0300006372f540096085fc570000a880180801655003618805608f68c00460803899001bf0802a0800e590413ac802acc5d48003c68d1b00032019ffc00300800c1100323c8012080c9af0016d880c008076df007288801c854af003440801147001f2880ae080060d08006ad00482d000a1d24e8007e080359b00decc801aaa309800280a92180104080089f005870817a3f065c006a176d480128055618011a08008e9001c6c80fa080d5fb00015080a80800ce3002760803c039cd8003640f9bc002c0805c3300c1248040080fccd0009cc8080082090f0003d4800a01e6900014056888000a0801b7f002b5c8030067c2c008c080261501883c8106080015d6ac4d08108080091db0c280806e08001b705d844803a0802159002f10803801db40005215570c01ee076040056a080062b0ee0fc8030080099b003ea4800c,
  0x8001af16de888016097416900000c8048023004004408003290067c4802a7aff20001808047510020f080225ecb3c010207492800300800d210e9fb8805a0804645010c74800e08068d70020d8801208025930067ac804e041338008209cad4300000c801a05bac0009a08001c100b67c85a29ae0e800340850347000060805c0a13a801780803d03000528802a0949a40048080240b008f1c80500800d8d07bd3c800a08023f90155a080080cd63000280800b5d44f940800802bf7000120d252c00960bb5e00024080187d00b9d8804e08008f50022ac808e0df6e0001a5f1b6c000a0800a393095588014264cb0003a0801da50962c481680800a6f00cb1c80c206b15800fc080090522cb70815408003f50798188080168c680064080188f0df2c0806e080db1d0003bc802a2b1f90040e080f88d0002b480120801e0b0653b08076081f58f0005ac8018107f64000c,
  0x801d6900957880240592a0002201f2cc016a20e3b8000412ae0000980ae010001c0956e83000018807e36f744009205c468003408001150e517080a237db5c000608002e7030fc0805c093a48000696748c000401dd3c001e01ccf80062080061f24c37c817a08014e7013000811808001a3062e5082b408003a905bb0880160801b73000a748012100004327ffd88008083af9f000058802e048744003c7f0fd400cc0e664c0056326650003cad69a8006403c930005a0805c3900ca14803c075fcc01d00802c35003e8480540800cf10f47b480100803e1d012a74801a35d23800b2080001f08003a1092db5008a0802197022bf0804e1a85cc0032118150005208008bd025e5480c63d2cc000740800d0312e6a8806c0816a2300268082ec0802fc3014f2881ee1094b4001c14a8f40032092e90012408022ed0012188038,
  0x732864007ab1750800343fadd0003c07a088008c4add6000be0802d710189b48092080d981000140830604678c003a08001af1e9cc0804e2fdf3c00320800283080041b00c441003a08002ef032934801a045868000a08271cf00024c803c080060707554c801a081dd05000988801e094e999000014801e080021d0d14208034031f6800aac5c84c0084080035900aa6c801808094a500398c818c20e69c025e0600b8007208008cb037ebc802835337c007408036b900ab04800a080bf870037c8802c0f9ef0001c09bec800600800e95043cc88002181924001608014b701eaf880240ea4e00032082915500013c80040800167080033700fa45004208001f704b3308002637c840276080010108001330ae74100541beac80022080725500087c802008000d35591b480040ac1f400a808524210000fc80263a63d000d6080011b07d91c8240044afc011c08075eb00972483d2,
  0x36c9f0007808025e100366080085f4c5002160bb47400fa080f6530035d081b008077210036f0800e0393ec002808120a9000234804a01dff0008808059f30009c08014068f48007e01a49400960803fad001d3083940801813025d288134080630d00b020801008001df080032900fcc100300801a6b01ab20801e7ebc040060080332500093c802a080006732f5508012080179500390c80547fd8bc00320800f070016a08088052770001408076030005d88048080024b4b0988803c0801b590dab608084080043f00d4c880462bc3a40062080047f037e38810202fa4c01e008002e70308d482e60800133080022301dcb90036080ebb1004aac80ce080026902e130829802cd0000420813751001cd480200806b7500052c801611a4500018080098f79c1a0806603d37400120a4370001e296a9c0038081556f0007f48042424dc0001808016d300c4d080900803d8500119080468004b4000c,
  0xa327800a4080056507417080600800acf00d25080460803eef00288c802a08006f1178e90801208005ab4c0a04801e080031d00af50802a057c6c004808050b70195248054384a2c002404974c0030080035900a8b4801e08012234875008026095d6a30000148028214e5401524cf4c00034b1c678005c0800a7b0bc8608012083e3470001048096093e90000c08474fb000218805a0ce164000ab9c430002a03adc40054044604003c2a95ac02a84b191c000c90d1fc003c080067f00e72c80040800119013b248180082a4850002dc81220820aa900017081ba07344c026c08ba5cb00001480167693f8000c0ad0400008080074f1d9630800608002a10353bc807208001c9009340800a080366d03653480bc61330c00280806f9d00909c805a0cfb70003e0795640012730910001c08008dd002b68806ed99e2c000c1a01bc000a,
  0x3720c05c4080091d011634803042f5c400a208030a9006810801e080065b26e40480140803b1b0488148046080013d012c0080201cce40000c03738800281bc4f80008081c7b7000568802408005bf1db9008018622d50003c10d4b8001e71494400120800cb51ffd38803c080279b05de8080462cb97400e00804973023a048018155b7c00180bff84001e0803941002438800c100018d017380800a080071300a32c803803baec00a23d8938005828ae3800cc08004b100fcf080081d8060004e080094f03166480340802bcd0a7a84802a08000efabca68801a1f561c000a70bfc0001e0a0f14002c08038e300e4ec807208003b906021881da04942c019855731400340808a5f0063fc80560800dd333a5b084321d404c006c01f75c001c171f5400842affe4000e15a4a800240804705022d30809a9875640042,
  0x80259700b538805602df1c000408003fb2b64dc804208000b312a6e0800608027950007148068085654300005c80547f9e2c0010083222d0002f480420808d01000a98806c0323a0000c0800e7d0910f8802427c1800008080f755001150801601f11c000c2b14540024b1d7dc000c68ba64002608011d73b2880805e08126d7001e54801e08766ed00013880140603e0009c7e6248003408013ed13e840820a0638dc053008000c102b96c80a0080042509d6d481041457bc004608000b52f6ef8803208009f51fc9e48036080785900194880940805227038880802a319164003208013c33232188078a591580046020c34000803220c0010080040f0479f48002c210c800360807b1700096480460809ebd000360804a0803dbb000fec80541fede4004c45ea5400060802dc500084080140801d4100399880c63a7bc400c40801e89001d7c82040809ebf0098dc80f0,
  0x8001c9041ae4809c3d2864002a0816bfb00016881740821385000570808a2084c40014080041b013e5c80160809133002fb88014082142d00044080a208006fd071794801c080041908005cb00471d0012080016f5d912080363b703c000814b73c004208001370156e0802e05e044003608043bd02bf68803208001a507abe4800601b998003610a41c003c0c45e0100000482022d2400038025c7000016036f9c00ae0800a810024788086d40cfc0072080fc97002408804808889d300003880301d5f7800120801fff131834803001ea84002a0c314000b4064f78005a080da7b00213480be08007c300c1988002080008b74bab4801608009ef19c6f8800e55c504003409f5c40050b884f400046b7c0c0036080848b0008a0801e681bac0036080556700fb28806eb180bc058806307c00f64730e00330080005908001612b7c81002a03016c000a,
  0x800443024fe4806c057abc003e30aa300084c62ba800283eeae8004a080019100dd44804804991c004608002e72fc35880800800a6700a1c880067d7fd406ca08032750282188008080002f077b78801ca15f2000980809031001bd08028140820006c08000b301d118801e01f07400020e1668005e32d384003208000ef1fd548802e1895ac000806812c00060213b0005e08017330048b4812e643a4800220439740018075264003c0383f400420800101033df8802408002bd5e5420800809f13590000108072080236b1162fc802a3b1db8001803b1e80028082bfd50004988002080009508000971f91cd0046080032900e71880f2082eff30000a4802858ed2c00c008000490e4edc825e125c28040808000c508001910148c9009203836c00421ad16000120804c070024c4800608000fb01c37080600a1d57f000010806c1b0e78000a,
  0x37159c002e0800139013290800ec8f624000a0821b450002a0801e080009708000c51416850044080817f00835c80060941a2b00001080280800cc700b580800667025400623de83000640801471016398805a0808e79008fc480623a1dd000283eefe000480800e95001f5080300dad90004a18bee400463b8a10001e0800d8b006bc4802c081a65f00023c805408204cb00013c80ca2e80c00012131964001a080017f0ac5e8801e1480cc00f4082e97b0000cc8420080514900a1ac804a080019108002bd0102d100d25f982400100b2e24000c092af5500003c801e080040700430880782aaff8022e081198d00242481ee0800529003bf08060172330001608000d31d6424800808019930016dc808e08421f1000078800c28000034abe808044038798000c08028d5000d60801208001b108004bd0182a500040800af1007974801a08002cf5edf808012075c5c003c0801e9508ecdc803c0213740004,
  0x80097100de6c817c080a03300035c8034056664004208104cb00220880a40801517007630806635192c002e08000e90800151134a49000e3bf1a400d00811d0d00015c802412321c00140d98ac0024075eb4009014456c0072080102b00eb10800c0809e6f0001e88006080c54700611c80280291e4005099369401ce5068a000167fe0fc001e08024bb01fd288060080fe270053e881741890f00476befd7400ee0800a3901792880980802abb00e138805e08079a30027b4802015674c0048082b10500049480e8080049d080068300357d000e080009508001e704a36100100800b9b0156008026023d4400240808f2d000554802808158c30000e48018080040f08006a1006bf5006c080004708001c103404500140800e1767d1bc800a092bf8002008017bf044b488034080015108004fd02649100b0080018d7157f080ee08fd0c00140c37093000004815001999406be08002a508003fb007ad1009e06e93c000409c0a9f00000c8020,
  0x8098b900a9d480148ef7b4003c05e88c001008001670800233013d95002a080ad3f000750800208058df000afc8024128284000c080232f00ae1c809421e6ac012208039bb0094c081a80900d8900003081b20a8b84008808039ef009dd4804a1e66b8010608073570004ec83f2080425b00084880280800527a10658800c0805b3d0134d08020080e2af0040308018084fbb5000220802408b28800041d7ab00020080092b004c90800c0830b8f0007e8807008bb70500004880300801aab027198807a02d6940022080023300fa8082b20586bc0180083ca510002ac80ba0807a9b0006a8807408005d100a540801c035e68001208001e704950c804a15e830004238dc2c003a24865800503eead800060800115080028700f70d000601d0600048080f95f001f3080480802c59001c0080180e171000348f31a8002608059d1002d7c80f0080089b001bc4811e0801079398d008294117408025e,
  0x823a31000df8801408000650800101060fb10016081ca7b00018c8062055360000c01b4e800100e0628002a070614002608002f51696a8802a080569b016784805a0800b290e008084022450e4004001f134007e080004f03f60080248755080012cf89dc001e66d78800380801a51000ec882fa065eb4000a080014b0367e0808602979400280ce79c00063ee9c80104080006b0c959080be080136d0142bc80442c896c00ea7d82380034c790500012cf533400062e4d00000608043c7000714807e0800bfb1c5b88803604497c0056040f6000040329e8001a0822ca500094c8048081559300029c804e032528019210f6ac027408010af03cfb48044423bbc0100043a4c00ae080003b0a0a5880cca7f790021c08e728006008042dd01888880de080064db98b9c800eb60720004c0325c80072,
  0x895bb10000c080025a60a4005e01fc8000740b7d18011801cea8000e419e240028080a0bd00045c80c2080016702c66880cad0e6fc017602eb88001e0808a4f013a3c856a080018d080064700bf6900460800be1a4e05c806c0802a0100b1b48032270ca000100802d6506d20080a40801f850007b8800a05a00c00906a6d9400021a618000721a429c0040080d5b500858c806c0817cad000f3c800208000670e51c0802e0803c35005db4804a080b2130001d0806a08306f700024c80d40807721008cb480541a0e24001cc42a4400501b2b6c0024622edc008208001a301ff0880720227dc01ec08017e9001ddc810a22e4a802022b950c006808fdd410000348064036ef40014080030500fca48250080007f1427c4811001f0fc00161f9308002608003d7034c94804e02b52001060803a31005c348098098cfc002e01e7080048,
  0x9d074400601e61ac004e080bef300100080be083a357000204814008008db00f38c84c00802c0900090c80020804d6b003e80804808000e904a3f0801608056330002f480aa054c1000600800a7b044390800c080027752ebd8807808053ef000b7880345f3f40001e0800de501b1bc8006118488002a0801b47001c2c805a080655701e930802016ce50013008004eb0bea70810a1da7ac003c0807087000ebc8022071580000208007c90aeb14800a081861f000ac8803e0820bbd000c1480160800905002c40801e40944c00b009220c005208094a5000180810a2e3dec0088bd8d6c03da34b458002a3926cc00b40800ac100464c80940832d4005a0809715005730801e1000061c3adac809e080040700d37880be04208400b40801b91000d1480486ece2c006898971c00102f628c0002080e4550004d0801c080f2ef00034881080802f41000af8801e1ebb740036,
  0x4127c005809d9a4002024b524000c206eac0046030e70004a599e4c00549b61dc003c34d8e400423dfaf800060801ca3002294803c063f1400a8082fcb100070c80e208002a17108808072080809500d374807a0793180042080065b030494803a08032cb002610807208005ab0031d4805603e92000de05d91c001e08496803700801669062d18823c040c7000ee08002ef007e54803c08035770189fc80084d4164001e080042703193080467b9f54008c1fe59c001804867c00580800e21056a5480120e4078008c9111700046c72c24009209fbc0004e080e68d001744806a183570000e0800e95001a9c804e1c20c8014e08025cd0005f4800e03a0a0002a0807033009754805e081573d001650800e08054df00334c80700800b6f00b2d4806208003df003950801e08135b30000f480280802c2f000ad48014,
  0x12cae80076083bebd0000b48050a5c364000c080c7fd0005848016080007f08000d3258d39001202ea34001e058158004e13a5ec0008082d91d000094803407db2c009810000435fe58c81ce35d7a800b204553400060804963017c888054448bf000d23230040020080642b00340c800a1599780080080085d0137d8806408005cf2f9a3080f608000bf02577c81c40804e5f03bca4830c080b2f9000c94808a0829a53000170807245764c008e6d48b00036487f140018080bb4300048c8024bd9054001808002dd0341c4806c07155c0014080061fc0bc14800a0bede8000208001cd06f3a48060058c4c013c42e07c010204ac2800020804b59005d4c805a01a990002808006231243e080506f2a8000a6080016f02916c802a0804801000ba0807e105d8c052208002d7006de0812007fda0000e0801867000ddc8018080d2e90005248018,
  0x80185513756080423622ac0034081d69900180c807e043188003e1dc5540030092989500002c8018080475d003694803008241310000648078080085f191b6c801c080006d8a7ee4804808005b3002ea480500800059187f7c80041c434c0042046848002a080470f0070ec82120812c8f0004f0807003c7b001e608ef23f00003c8378080138b0052d480060806317001b788042080036d0c669c8096080fbf30035e880140306b0004e0804f4900211480900a529c000a080247d01cda08078044850001a080145915a99c802a024ba800c630905c00060803ffd00adf08082082dba7000054803c0809cd90001bc803206c5b00030080090502d83080280878b110000c08002066ba4001e05c3800058080060db584b08008da174002aa0800aed00decc80ec08002e704e71c810e0800f4d3005a88444166bb000900b5d3000c408bd58002008740c30000e8803408a93690000608044,
  0x4a6f4003c01dba4009835be64006c085381f0000a483a0081f07f0001a480020d1828002e0800043115914820a080022d02122880080fd7f8014a08d4940010629afc007208000899b382080a2084ce830000b480e408042cb000444811008c1bd100001480220800d85002a9080860bc0787000004803c080358f001664805e2c9af00006084bdc001a08011630017b080240c299800180e1d88003608172e5001304800608027b9002e00807c08026ad00190880ba4575fc001a08016d903872081301c77000170a91b60028602c52c003811f81c007c080016108001af17ca0d0024080005304a10c83301ab83c0008080a1a500025c80100801d3900ce1c801e1387f80030081213f0000d88012265854007a1e81e0002a069a7c004208000350a2d78800c080a10b007d90808a2a7394005808003b3a2b0c4800c08001b101c32c838c08000b308001df031865016e,
  0x877bb500006880060817f51000c34800408017f3049d34800615e7d800d408005b320d2308130089ec5900003081980762c00014080040927126880b2082ede90001a480f0038f0400620819c25000670800c01c3b8006601d82400060800fa11830a0821424c318000eb2697c003a0acb18004408002f5441560801608018e5001d0484c408008bf6698448012080029508005a70060b900340223e000080800883001c70805a1fcda4005e02fca000380218900004513648001204656c0014b4079c026a08007370094e880164b1f5c004e0594c0002a080a295006924803802c23400040d5894004208001670c7f5080200f5d7001f20815601000f4c804c0803aa90505bc8024080025725d58c809808011d74be9bc807002f55c004409ff440006080028d3c30388042080565d01f7bc806a6ddc1000145bbf5800e8081e9910013c8801e,
  0x126f8400c6024bd0001e0300fc00364aa288009c095d3002120801ab901a0cc8076081fefb000180803e44c62c00400839533000234802ccfe264002e01bc9002a2a8fc74013c08056150287ac806e1ef728001c695d000048080438d00225080cc166cf800ea05b2cc0020080e005004e1480060e9cc800f00db1780022080e6390006fc80440801d090066ac80d8114b3c00220196c8001a0802e19005614802802489400c2080f2b30002b081980815557000e6080121c3a6c007c08329ef000054801e1129f800480287280014080e753006cb0805e230d5400180800dd50138fc80aa08018ad004c3080100807673008c10804a43e7dc006a0800b150065888236080158f09852480100800ae50e9dcc80300869bc500006c80140800125207514809c5a5ca40010080002b08000e5066a4500e4080a18d0003b4827202c7d0006c,
  0x816ec8008e08ac3930000b4805ca3bbbc001202026000287705b000d405b468001c0800161080023905091100d403f4b8024c08015050136f0801c0810729003468803601e0e4004e0820e610002d080120ea96c000e0800083080038f03751100280803631000a2080bc32ec18009408001b1045f008006084dd1f0001d480e608000df080010d0807690004080364d006660802a179db4002c8c85f400100801763000c6c80ea0800d2d466c8082c00e5f000018585c10015630475c00886da3940032080071f025fd080ae080d15d0073cc801e58d398006425ffb0004e081e547000a2c8066080018d666a3880a408016190261e081da08623990001648016082df9700024080320800b15a83cec805e081825f002520803c4ccb4800383358e8008821c9d800145ff780006608554ef000344806a080663b0002a080540810391000c78800c0461a0000608001191e7404800c,
  0x6ccaa0001e080062f2f491484800833d81000074804e0807063016dc880040800dc70b4e40803608016d30f3e64801a0800185012260801c08035bd0030d8801e08001a5080020b012e3500060800df3002d60807408001df00c1188010080992900052880020800b5d0013cc8060080011b02591c801e0fd148002208014e310b3e4814a3c5ac00026366e7400ca209760007826fb500020081e4f300085080c60bd6ec011a08005994979508150080164f05483080fa0808609000654804e0800dbd0213c08006080a74d00360c802caf4314006a0803f7900ca38802c0801ca3013550807c2ba4d801e008002770be24881a00847d910004a8801008009a90101e880261c774c0066080030535e180806c0673d8001608e93b7000024806e080540d0003a08028819030004a08038210018dc811205d58800120800f67037a64801208979000380a24600076819654044c2278ac00303d507c0012,
  0x804a81019df881200803aa90104c880340803509001230801a0bf894000a08000c70134288018092da800060309cc004a0800b15002368800a080026508004250201e5002a080076169f9f080540dc818000e05194c00481d90a400b806a7dc00660800d035a5be0804e039da40060089f64002c01a17c00360803ba7000bc080a00ccf00006e15784c037607e6480018035e98000c0809a9d00e310803855ca80000a095f4c0050b703a400161e7c2000f0080041b0168c080f008005170438608102080008302f3dc80e0080122311c1948018080044508005d1005c550018af0f04003a08022310d7d48804405114000184860d0010c08016af110238802c080b5670008e081bc27f008018a10001c10c41dc803008a74f50000b4804a080227f0012a08130080008b0b8a40802408000c50150a88030048528007408040430009708004454b180044,
  0x80476f0487a4803e080100f2372f08040659130000e087737500012480d80803e33003ff4802a08190c1000190803c0259180016086634001e5766900012081f10f0007bc80c208056ff002f6880240b1800026e071f040128088a44005ec51378038c08004a901c70080520803dc001a080321500ca48800608180170000bc80100801a2300279c801e08000b51098c08062184a8c00160800a391a60d0802c080c2110004a880880800c0b007d28801208000650ab5c4802a0800641003cf080f0197df00050171010007024d3b0001a04f48c00f60a81d00018080007f090d40800a0cbd0c001401c67c009c01e7c4005a0800b7b01739880f40ab1500092080081503f2a483060214000034038478002a08290330001d480a80806b5f00056480e608007550980f8830603d214000a0800823003af8804e0800be90cc444804e08000a3080011b05d751005c,
  0x8008a5005638800a080155f005a0c80e4080035bb202cc803c0299c400500800c8910f1d480068fcf18002808095390008888066080548f00567c813a02c5b8034c384c9000a4068408000a0820e0d00089480080807771000dac800c08268330001248070daa81c001e08018e5001b90803601dc94009c0870f4b000054801808009770079ec803e080004f0800329147ee100b40802333007b98801e24f194003a999f4800b608151db000b54809a4f89a8000631b924008c0800c830579f48160648d5c022801e264000e08042e301211880360805b49002adc80b4080811d000b4480127a2f60004005b92000241331e8000e0563d4004c08008a51a2b2480d40804bf70370cc83283cc594005008257230003ac8028080033500ba54805c0eacc400e808aaec00180499d4001a0802fdb035050804207cccc0048080aced0070b480160805f770006f08012,
  0x6dcd1000f80800cfb02b420804203d4bc01e08fc29c01e6080083f00a550820208013690011dc808a080276b077028801a041e9400340806e290026ac8062080018d00dca880f01244a8000a13041c001e080105102bc0880324a0e6400160802fa50344b8800c25c5000066080098900420c8044097b52b00001c8088b4a20c00480283d400480800e9500135c803e080006509af0080a60800fef0014dc80c2a2d510012608003a100fc7c8306392078027c912020002808002f5006c90803c08000f104531880180857cc50001388006080013300f5f4806e080032b0800679004d0100182359d0007e0800e3503213480ac080006571ea1c803c3f762c001e0845f4d00016880840305400044080681100d138802208001d31a45f4802667aeb80058723af800120803b710037d4807451ea4401fe28597000d2155a4c00cc05757400400451d4003e,
  0x788240408b84a1400d21060e800640eef5000ce514e4c0232080033d0273f0802a08246a70001d48012080a2f7002448800c03fa800092080adf500017c80161cf650001e213a14001e0800db71d6b38809c0800ab523aa8080324d6954010e0817a35000800800a0801b4f0029ac80020248d8001c08005930ca9b080d2080d565002acc801a05b3b80010405d08008a0801d7108be2480ba68271002d80830d97000080801c03ed780008080363b009898802408019310cdf308012025d5c00060964c001320806b41002c8480c4c1b09c006c080049d00c32481f8080a7b100150c818c08034bb00ee8c82120801e070023b080240800d13003268802408012370943408004080110b009fa88014080c857003eb0800608024c5000d34803a080f8a1001a70801a080089b0443b48018080033b03566c816256294800ac0800305007fb0801208003a1039a14802a028ab80024,
  0x8220090005cc803c08021f5003964800a08006c500ae90803602226c01c440147402bc05d0fc024c08043390398ac802c080094314cdac800a08000710246c0809c08fdd8001aa14f4c00180521a4002a0bced00058080029508002bd0167a100980801d7b00311080360800287acfaec80100800b9936b6f48072070e00005a07686c0054c327b400600801517002a84801408000e3036ab48006bac61000c608002ab080059f0064ad002403236c031008019b50115a485dc080df4b00318c80480800e8f42651c80c60802a2f00b23880480e323800a20ed17400140cff34000ab5f7880056088352b0000a480163bb500001e080161b0053ac800208002690094408024337ad8001809ba61900000880420d72fc002408e369f00007480762ce770001e8f001c0032172570000c0800a7f005698800608005570a0a14810e16eef0012001ab700072,
  0x3acd1400b20800a1f007b488054080008b080017b01f9e1000816aef000a81a14400064082c435000078808c0800b5736b1e0801c4e11580032051664002423474c006431287c086c0727f40028080089b0dc014800e03ef500006080276b069cbc801c18272400781b8b44001a08007db0cb6f8800408002ab0eb380800671607c009e1d41b8002808103490047888084080025102c3a0800606ba6c00625323d000240801003110c08805a0800dfd00c79480a62f8b18002008047fb00c4a88268083e8a90005e880360802cdb09242480840801ecb008eec806e01de780042080ef2f00259480ee0805a1f0216488276070a4c000606c0f0000803c100000608023f30c499480060802dd3000e188042080016708001fd00a5dd0030035794000c48547c0018090b9c005e080112702550080a28bc37401560803d3f007dd0815e0801ca300122c800c,
  0x8c7bb300008480120804f2d000d20806217156c000a0800e5d164bc8800608055790004a480180800bc32040e4805a080029303c1f880020805dd30058fc80220800295583dd0804a5b736c000a01d20801ec0802add00483081ca08006ad04e7cc850a0837de9000068817e08087c500236480663251a0005c034598001804182800480800b5d00c5a88048025028001002638800180803541002dd88014080003b03ed208016087fd35000084803c0806b930003b4806c0dde440024080772d014364802032e04c001e08017cb082820801c094ffe70000188066080132d2a8c94816208008f51db9c881be08708c019c099f60f00000c837808017ff03e2ec81920800c6d002a90803202446c00121b3c08003008009351305e8802408003590800565005f2100100800c832b2000803e056f8c002408017e100d6cc804608012471a2d10800e0805689004c6c801e081898b0010d8804808003f1012928800a0800f4d0035048044,
  0x80049d9501e08016080048b00f51c800608279a1000258806c1b2e50000c08001b14a18e8805008000c108001c90f6249000a08058730023dc802001a05c003a03057000480801d0912a440806008231c5000c00802c064798002e08000df08001190b09f5000608065f30162c08014028ce8006a08059bd0007448018080c6cd0024fc806c080052706d38c801e08004550bdf0080f09b8260004419e9e8007208005c90cffdc81b6080f21b000bc8821c0292900336098ac0100001c801023193c00cc0803341065cf4801e0207300054080122900b778801e01c134000e08001a30b597080c40800a63007428800c080165505d3908008a77d0000540ad7a8d000008804208000c708001991a6aa5003c0805c7d0009dc8046080473900c09080240222a800b408cd6430000608032084ec0d0003bc802e080007108001af096d21003c0599e8002a0b3814006008011a500239480020800fa70a5050802208003b901940480383692b400ac,
  0x80013dd6d0fc801e08001d314b88080101e9c60002408048cd0062e8800e03c9bc002408004cd080051b00a99d00180a25ec004e0800cfb0040e880060808bd500bf74801e29a46000b40d3ee800361fd2940096123b60001208066f5002e7c808e080120d007ce0805c0448a8033403894001280dfbb002bc0800d0f00232880b608196f3000904802e080166d2f4d50808c0800a57001d4880040809f3b003db080060801565008b1480380801f4b08656480364949c8000c0cf8500004080413f0003a880c80801f7502d308801c08411cd0000c0805a80f1fc0020080a28b00031c801808077f9004cdc8070091dac000c744dbc009cbaa59c003c081cf6900023480188e7304001a02c53000c40808423000738824e080ee67000184806c02971c00101d3064007408026b300073483420801a0500357883a808b898000a0800bf5002484801828c494004a,
  0x80214f150eb8803c4fed5000e4080013708002570205c9004408029e301a68080a008002510e13c080028632b4008208001b73540788030080580f0018d880e408001cf632cd0862c0800ce30014f8803608045af004534804293a7a800b8193788001a0695ec00160800fad4955e880a408080ff00b0308010080359900d4d0802c2858c8005e083bc7b0000cc801a08013ff0578a8812c206c900004080004f08001b105af49003c0806dcd01e450801a0233b4001c080015d01d8ec80248b872c001404abe4005a1bdb200010080337f004a40800e08014cb04114480160800a85375528800e080023903e0cc802e0f870000f00800cc70045608090958200001e0cacbc003801a6e40048081e4d9000134800a080374f02865081e00803a63001650844408077ad00d7e881aa27aca400a2080032b00f810801a024bb4004c99669c002c2b8e54000414142c002a080080f3c7590804a,
  0x338dcc005a01c3f800d209b036100000c842c08004c14e4e3c845608018d1006210802a08692c500002480080c55fc005a02c8d8003c0800f4302c080805a3f100c00880f5c64000e10a32000160a0f2c001a080137b0286408052080035f005c048020020a0400181710ac001608001cd00c30080c80801127000f50800a0812c130006cc80500413d4000c08043b50010ac800617bc5800100812f5b000108800e0800d3f0055848004080da050076ec800215bb10001808024410069e080460800133010ac4801408053150002fc80061a786000cc52838807c808010c9007cd882260807c69000ec480146a8524001c08008bd0069cc8036083985700006080242a87480020080049d0c19a8800a0b2764000e083f3a10000588004ad8b60000208001bb02aecc8018080281b0140cc806c048fac005a084974d0003a0801c0812bd1001ab880080802e2d0043b88088,
  0xa22e1400a401ce8c002e0800cbb06f6f0806029439001f40845c23000088801e08011d70028948018032b2400480fb73400480801b47027dfc8154b9bb8402c6086ce5900003880120809c350070948034372d7400601c160400720800083040ae8809e08f8b55000064814208248d50000d880bc07ce2000820800347072f2480540802c810324e4800e069038001e024ba400106a608c0036082556b000f908036084392b00024c806008001b106b694804a01a53000422dc334001e0800d8706f4308052084c7db00021c811a080022300c438c49a10a0a400fa02b110000e0800eb700812c8046080543500892880060800aab0112ec809058c0ec001401d924001e0800fef120b088006080a5f700b0cc806c08001d304778c80280803517015d8c800201c160001c08009efab82c880060801345065a248032026648000682dee4000c0800c6d031cac8034,
  0x80230904333880124350e4003c24e1cc002a0561780050081581d0000f880b248b03400840800455023544802409558db00000c805408003d70249fc803e160180002e081e92300021c8050080065500247c80ee0dc42801d6b8024c00fc041e4c0016080094fd67688803808010391d08e8800a0cb844003c1cd3dc00ea082f34d00082882960805f95009d64803608001f300df10806a08036af003a8c8062c61be8002808035330015488056cd9924005208000fb07a7d8800c08000d33d9f20800808004a300f41080e408000f108002870564f9001808008c30c05c8801e2471d40016042ed000384ae840003c11613800f40826f8f000060801840a0d002f40800509b48e98808a0504b4003c0239f400ec0ed07c007008024bb00201c823c0800e2700848c806608010b104ff408006083d05b0001f480543a55e4005803999c00129d7cb80012,
  0x80179b00bcac800c292a4c00443efbfc0058081292f0015fc800e0802737000ff880460bf9ac00f0083f5b30000e480ec35d0c403300802185000d94815a09f240003c0800445049f98802a08001070ca944803208118a900029080245d69080042080083300824c801008163db000294802a1a499000421dc2bc003c082277d00023480b0c3b01400d6295a2800026f4f64001e0800cf75780c880160800bfb00510c8012457428001e08002410e4a5c805c0245fc00643b86ec01c4080a87d00097c80a84f954c01503873bc019eb2e158026a3392bc022620cda8000c0808c810061b080240807e7d002e38800e062ce4002a1725880028596838001251fd2c004208019fd001f20803c08005bf002e988074080018500c7008040080062b045480800e181ef4002a08019db000dd0805408003d104d7c8800408005650e0760803c,
  0x800827233fa0807804413000420801d0900ad7c800e083bca50003d08022080011508001671caf95004e9b7030000c0801b37006d68806008278e10002b880980800119050de881020801cb500859c800a080078d0137d0800c191568000c4078e0010e08012af00278480022e1a40007c08137c3003a388020080011b08001df028d990018056fc800ee01f8e40060080015b08003d1033d2d00a4a1f2dc0198ae1c1c051c080026b03467c80160800ef9260520803c2b54f8000e085b4b100004c80880812173000384800c21da3400120800139048300801808032ed00cb10801208016d906828c80200804dcf00155c800a0800f0b07432880141a1bf0005e08bfcbd000084801e211c38002a0872f6100012c800e08058a900db98807e0804325000c44814408d602500005c81020a4bc0003a0635c4004408072cd0014fc800408002b3325a1c806c0c7d1c000c080103900a95c808c0802c1700064c802a08005bf0030e0802e,
  0x803f0d01dfe8803c080025f039cc0800c6e33880042125cdc005c080094d022bec801e08026810b16b08030154a50001c090c5fd000018802a080041b00f744801e1fd358005a08013af00d764806e05efd800180ec7b80178080029500ddb8806e08005d1009b8c82260800a67004830821e080abfb001a0c80e808022a30088ec806c080078b0040a48002082acc70002988082080089f0037ec8014072284004c110ae4000c08068ef004cd483fe080276d00199080360800a85764f5c805a0a3270002408439ab000038800a0800ae70015848018051f6c0098080069d00eeac80a00802f8300963c800808a713d00007480429bc8c00022677b740060081afe300057c802c08f67d500004c80040806ac90022148030084ee8700029480860809b6f002f5081aa09e624006c03b29c00400800a99007be480426c5f4000f60bc81401280e827402dc080892d00891481901def2c0006,
  0x1c07400360800137087af8804808033fd0023288156433aac002608004ff00e0608030030b00004c1123380054080cb87001bc082fa029f7c01e0084458d0001a4832a77f358008048cf08000c0800a39123d60800c3300c80024080082300b3c0801e0800bc300272c8042a7338000420197bc0028417abc001208012d1001ed8801a0801d410018bc800406cfe4005464248c005c029d6400180c4b2c0028c510b4005a0cb088008671a34c004808a704002218a578001a080006108000d3a63c85002208002a10e982080780933e35000030802cca31380060046138001808002d720cb88805a08012470016c480121ba7b000540811c03001258803c080050905b1b0800a045edc0056092db0005e08005150066b481b208306a9000070803c080002f3b84c882686c76f801d60ba74c02709157040022,
  0x5b11c00d208000e3060db0811618bf840042084c1390000808180af8b8000d608007c3026f94805c084f50700004480041e0b9400060800443017f58801405b960005408000ad0800119175ce902280ee13803be0800e6b0e163c803878605c000a0800377031368803231974400065e9c78001608005570e672480420800b510c2508807e09eaba700000c8006081cdc50003c0808a11886c00140706cc0016152958003e0805b19005e3c81900863f7700024c8002081b713001528801c0800c0b027180801a0802be70005cc804608045f5017f40802a080064d194ed4806e080143300113080ca6f6b1c00d2080022d04d98883aa0ba28402d008b538b00001480ae06909800400800f4d124728805c237170004008000e501af10801e082c6cf00005480140bdab7f00000480d604cd40002a08028c00300854ac004a080060d0026688006031784001e08005170b2090802e,
  0xb82dc3000004804c080145900102c800c04b00c00380801393018e9c800a0800fd3029e2080500800e350019408028080003b126930807e087acdb0000fc801e080159100694880180799680038080edbb006cc880c412c0f0001e080033b2ee7bc80660291180006080b91d0009cc8020080044f2f2b8c808208017c902ec98806e025ea400be0800751adf160802c08d638003a080154101c3d480620f7990006c10bf98007e080155f000e2c8006428fb0003408d3a93000018809c08511af00015086ce7585640004cb59140096081aebd000c008008080083fb986908028bd04e0001204aa240050080285d001234803a080051b0738a8800c02dff00008080011b0523c0802e0800617864c0c8008080abaf001b5c80d8080d53100039481c6055db800b63dff1c004602d8a00062090a6400100e391c00a40800dd5057ee4801206e7d000700800409007470804e,
  0x80089bd11df8800808c3b47000068802a08008cb0811cc802e080092f38f388803608ffd49000054806207c6d8008208004a917d1148024026c94002ad9fa580036055fec00a408009e35bdfcc80700805a77001eb480500566440198525374002a081ee890000a08018080312d02f1d080b8080118d08f40080861645fc003408069290065ac869e08017bf000ad0803c081a0e10000f880400814801000d3880141078f00016080181302bd6480180800a9703bf1c80d2120ff000660800347acf74c801e08010bb000d98803c94755000120800c5b06bba4801e01a910002a45faec00541b7584008c17494c0136080ac4f000450800608012230023dc801408ead13000014800c09174c700001c802a08004cd0da2d0801008000c1080037701707100080800eb9004900802a0802eb7001f7c8012781058008e08015670267b481ee019a9002a6044ecc02a608083350005c8802801a928004a,
  0x800b7b01a9dc8002080115907ce08801c40209000b408017a5004218804884b74800080800097d1e8b8802a0fead4000c0801b050059b48012dae798000c0e6b60004608001b7080025f0363cd009e0350a8003a08005ab05cae4801e0802be70035e88020816238005812d428008a0800119080023308a2c5020c0801b4f00084481ba77bd880056083d2fb00008c80a809ad740202081520500013881c408005574dce10803a01c62c001a08025190047f880600801867000e78802205d3b4000208a0fab0000a080760802a5500a34480a2080008908000df040dd10030081df2700021080600574b000d8145320000e12aef40042ba0680003a1e85a40036086eafb00006080080801565070fd080f40806c35000378810ab4b46400ac080872f012f5480446b34ec03360813dc50001488384413540001c12a63800120205a4000608004695af498806c040800000c,
  0xa9cd0004c35071801140856b43000030823609400c001e1a871800540802ff9005b0080581a64300042020574006808006b9253aa4800a0800a8bd92708815c10f1d000120787a4001408058bd01e2cc80182742a40024021fec006608000df08000e50721a1007c23adc8002c080092b471af080360800b2d15f18480fc08000b504e84481a201b708001e08012370083dc80504b249401907f21ec015601a100006003b4c0001408038e3001f18801e0801ad700530c80183450a400365b71400064082bf210000a880180d8f4800620800a7f0047cc801e08e316d000028803077511800240800a1353d56080a608333bb0003fc813e7f22e8018c08002a10171c0801402a63801b40803e1d02b4d080e008010250da69080be0801df507f5b4800e69bee8001e080006508000bf123c050018082d85300039482da080010101456881aa082166b000714800c,
  0x8001cf010d4c83366b16f001d60801e4f002aac8024080014b2db50c802e080127d01a460805401f8480086064f04001c1aee2400140800d4f007544805244d70800b00803f3d02d9c8800a0800a1f0035048050080a98500603480660805035002eb8803c800930001e145fb400280806109000f3c808008045f7022ae4822610825800fc080027701cd40819451e068001e0801bbf000a1c801e0824ed500016080101b37800014086193d000208803608001cfb2ac0c8024080079d02a2ec80340226ec005a08018c71c5708814608cf25300002c8100080092b4a5ecc8234080062301167c81820d7ad000823f65f4001804cefc002014eb64007803b27c001e0801fa5006d10801227fee4000428fc5c00da08008bf0138d0805e080a459006e1c81fe080011586c95880f608001510dd9dc803e7c8890003c09e0a8002a080006d025ff48030d437ec005a,
  0x4b51900044080762100185880460d404c005a2a2478000e089c7e100007c808408054370005bc801c080427d007614806c025314001e08005fb028cf880f003f6d80020c429e80016086890f00005480380801d0900bedc80184d899400960804ce10015a08042081306d0001f480960806c3100a0f0808414dd28004e08072fd00cb0c8712080006108003a902758900180801e170c7488804e080076d056b5c804e551b8000022979ec001e0801ec1000a40800c080a3ff0003888012048be4001c080198101854c80320800c61071458806c0805c890011b080063757cc000a080296500cab08006080007103f9e48030080f56b0002c4804a08007d3004210801c08000255bc90880302ecd58003c0274e00068080008b08000ef07f4f1000a08003fd015924801a2af44800540228a000caa4604c00560801d410f0fa080700802b1300fd80814a08010bb50f25c80620802ddf075f5880ca086de59000114815c,
  0x806641002bf48022080cf4d00154880980802d6506a7d880180800f6b26d2c88022035b140050080be5d0015ac8012b989d0000a0238d4008a080279b004158801e0260f4002a0801e250108d88012083c70100015c80f2c6859001f820e2e001d2081e9cb0000b480720806221007cc88092c4aedc0094080134900702c812802f87c02520800925008d98806028c7c800f42f475000667748f4000c0814cf50002dc80203479a4002e080ba25000a5080120e09c4005c080235103b90c805a0800b230371e0806404fa88000208000ef06f724800a7b3d8000062249c400b408000e333be14807408089c3000d6c81bc0807db70013cc80d80e8ab4015a068e98058e68e1dc003e080070900a1b0801e63bd74002208001851839f08006319e3c003c080160f16f6a48008080052700aabc804c080549102fd6c8014080055d33ef24801009e4cc0006,
  0x24ce800180b39a8003cd20d10004e49ed4c013c185afc000c080063d00378c800cc0d8b4005a01aad8004408002815db8308096080021d05b16c810c0803b89001434802408011d717e3d4810430147400be397da000740519c8001e15e5dc052619ef30002408000bf015c7880060cea54006208001c100c83880222f8fec002a080181d05bb00800e080dac90005d480062c5e680006261fec005e1a1630004e4f5a8c00420f59d0008c08001cf0251f8808404e2f000e8080878f000300823016cbe0002a058eec005e0801633007b90803239adbc0006091833f00002080280800ceb3401108068041e00001620592c00720801d4b000990808c04911803288b3db8016e08011f5002ed4800e377dd00028081adc70006c080567bdef40046954f1800a2080028308005570067d50044,
  0x78b86000280804d6500de30813e030bf40114080310905d03c801205839800200800373038168804e080063d0024c480d00800923b5ae8c807a086af4b0000b8802e044874003808e7a400060800be902b70080525b20b40020425b04013e0805a77021be0800c080033501892880600809bc500755880c608046810004648216080010d5372b0803c08005cb076d7881360880e8d00009c800c026de4006253e8b0004808059f5004ac0804e08002832d6aac80660800acf00c628801e08017e90136ac80be7c00200012d7721c001e0801475001bc0803008c0a0001e080023909180c81b8080004f08000651f6c9d02f2638f1000b40800685065268800e3aefc4004210000136b0ba8807608027350220d48006095c98b000030830808002c5020d40805408001f7080020901d1f9001e05939c002208003d102bd2880f808013bb0016588034083083f0009c0807808dac71000030805c0245f8001c08004c701aca08044,
  0x8000b5080025109727100220803b11003cfc800802baec00d0075954015202e1c8010e08219a7000d1c8034066e7c001e080028308005cf00e26900200800a57002de8826a08135cd0000dc83c0080018d016cc4801c0845e7d0002f48006080017508002a500c7e100b0085fc00036cf73f4001e1179380004159d500078962e200002080018514549c8076d148d000660803c1100a80c801e0837b7f000078800c058b90008c08025f9009428805808006b9021d68801e080676f007ecc803c09f204002a047ac0002603398c0072093fdc300001080c408000c74053a8812008d3df5000018816408001a3c2c200804201e1cc014e044820040208033670892ec806e038e000030080006b166ba080240802443000658801c080057728f1a080260801afb156bd480460801fd3084cd8804a080115f0340ac802e0f5f28002c0ac700000a1c8b64004aaedd18009672e62c0066,
  0x6b52800dc080048105bcb0816eb52b9400a20804f6d0130b081220d9ef4036a0800419116fb880240806a93000e1080080801e2b023e00805408007c90149a8803c080002b08002650566e1003030f980002a05f09c002ab58f0800823d440c004a0ab5c00016080222103c1a480f0080006b0994bc809e1a7418005e173d3c003808015bb00aa848052080c2cf000618805408050c901a280801a08136f1001edc801208e5f9d0000388072817124010c08015410223448072080003d080033b080329008a1036bc00263c1bf80028080100f0f7968802a09946c900000c8116a1e16800ac08011a739714083680a03f0021008043330034108088c4adc000480800565002c108002080027703ef74801208170ab0000c880180af65800d613dfac0054884bec001e08001d303f3d880664a76fc000e560f20000a96c4d400060a3a40001221d5fc0026,
  0x802cdb0bdec080460804a1d00d2b480fc024eac05600809c2f00248c800c021aac000c355c6c00300a208f1000014800a0801ca30451c8805a2af8dc003e0da3980016081569100027c808608307c10000708010b436f00042598b84002c2334d4005408000df03ebf4807c0803df30004bc81c83446ac0038ac018c004e08002d700cba88030080a24d000d4880220bb1dc015218aed0001c080229d0530e88062080025908005c900946d00a004afdc00320800e57001490844808005510258c0800e02233c002a02b070001e080098f99e7c48030255f8c00ac14553c001e08189cb00186080800800f5908f5a0803675e2e400608d9c6400723687d0003a0800b650597548008080064901253c800c1e3a34001e08003a97c8328800c20ae20001c080132d004e48803c0801da700a5f08002070ce4008808220a500063c804801e6540002,
  0x8004e1022a4c800e01bc4000240804291003458804e6bfbc4002209dcf800420801b251559f4802c20eb4c001c0803af30050dc800e0850a310000f8802208104f900027c814a766d10003e0801127002ddc80220801697012a5080720802e5b000d44806808013490026e480c438a4ec002406b78400800391b40094083c340012049380002a080092f08613c80020801d090928b8805819ae3806da084af090000c4801c0382bc003c1089540032083ea370000b080e40801f910094e8805808c10010000188020157b880040229e780038080020b34fa08800c032a70002408e2080016088eac30000b480c28309080058302fb8000c0823d95000390801e0842c6d0002648030082922b000abc800203fa1000220305f40036538e60006e6b0ec4004e08009890049e8802a469924001c068cf40120081281100045c812e,
  0x80040900656080040f79f8005a08c79c001a2a3490004208041ab0046ac802408007bb1de354803602fe58001e243764001008005d50d401c8018391dc4004a076f28009001d8780442085786300032481d408010e7003f0c817a27271800180800ed5001758802ad76bd400240803dcf0132cc807208143c90013c882c0080ba7900497880240853a7d0000e0801203586c000c0806b270004848024891aac003a6ce208002c080006d08000830727d10042114cc400480747ac000408003fb00ec6480442114cc003009c950700001480287d11bc002c08aeabd00002c80822f1ea0000802b8b0002802034001a6082364100025484ae032808009e0803a1f00af3c807002a3fc001207df2800086d68880090cf234800421ee4940010860c9400428c640000200849b7700004080160fc7a4009c,
  0x80cc6100059c800a080006b0370e0800e0814afb00031c800a062c70003818d9c0002203cf2400540803ba500069c8048173cdc004e16606800960bf24401340802345022d6c8250022ecc00260800b57001e2885340451c0003c40abe8000a02145c00240a39ec00185a93cc00320800be9001348802e4cb3fc0092a7af3800542880d00024080052719d428802208018b90028ec801479f58c001008003f12143d480140800a7b32fa5c800a2530200060080003b08000973510610054032fb800600233e800320800209188bac8058080050300f81c801808017bf0256ec802608078bf004358816009c160b000018841a08ed4c01980805e27009eac801808005cf06a3bc80b052c93400128004b0005a01c6340088027ad400c20815c19002e28808802dc4800680808a490001d880669f955c011808023e305ca6c8026,
  0x800a397b6dc880f00800c9d0abc7880c0577668004e0808eff00672c803c080cdf100014480da91dc50028c0800425007728834a08505401c2043f60003681e83c002a080010d0800191013f61001e305b240004335a84003610c950002439841800800258e8003006e078000c667210006c0f0b180018067ca8005a080099b0130ac8046080022302b1588096836f64007ed81bc00020068500000aa7b134001e505830006c8716f800180801b7f0219d880680800e3b231488802208020c3000864802a05f1c000180808413004ad08090083c2ff000090808008013870027b0804e0800b1b0014e484e414024401b80ecb9400049a4ba4006e080310305b50880f008158b1000328809c080267b04bfa081124d964c001a01c778001c17727000025ea9d40070db17c400140ff04c0048,
  0x800a7505d6c080a80800745002a30800213abf4005208007570e3808801e1dca9c000608007bb2ff5808012099732100000c808408000ad080013701755d001208008690039f0807e0800dc914376c80e40800df329c064822208019b5005a48802408024c5003060806809ad83b000010802a080bcb9000424809a06d3c8036074cfb800ba68bc8c004a03e74000700547e000d23d4fdc000cb41efc0012080001d080011912c00100b61c787c00ba08004450043a08036080233508c6848024083d0430003f480060ba020005a08002dd06b8e480a0080c24b0001bc802408001f701bc24804a0a337000e45f1f98017a080206300634c80be40783800da06ba7c000c0800425010874802810002c007a0333f8000c080cfc5003290804c08003cb035c28809e081485b002e6c80160220b0000e43663c00600639d4001c072a2c0038a326dc001c080675100129c801e,
  0x8399970001d48032080029302ed00803a082be6b0000b4801808009350055d4802c02afa4002a0804bad000f5080220802dc50059dc80180804e350018b4802a081c47d00133880c0080010d124ae88012080094914c3dc800c08003b30179048026053a20014a04764403420801a871cecb8801c292410004e08072430102848014080d7db0001cc8052080080f0025c880080800e1701fa18801c0656a00024082dd0d000978805608bb1d500008c80967ed24000b831f2f000c88cd6400154080374f00c7c8801808006dfc2b7e8801a9de484001c94a8ec001e07df40006c08002cf004f3880620ba6151000004810e60ac88019e02a1b401180833bd7000114807e1993e000200800cf100b360801215434c02820806f0d000488814425d3b000a806a4e0004c30f1980006105da4009e0808c9f000200800c08023ad0df748800a0812275001c8c805a08002b30800529006f610030,
  0x80028d04d3948030080276d023a54801208187210027d882600f450800100804d41008bc88050abfa88003c08005930028408058097530006e0800c5f004354804808001af00ac34805e064098039e0a44f4001e08004c700d45080780802eeb006d0080be0801f1b00bb14801208017d524a260801e032cac0078082d419000aa480b4277fbc011008132ad00101c80240b6404004e08000970800101039029000c6eb27000408c43900086c464240022081f9f7000ae08062080065b034184801c8175fc000c0800ab53252e48036080003508000b50643e1005615e44c010e65a8d803788b3dd800100800fef2bcd58801e080246b0df914804e08039e50259b0807e096a44002004720c0126084f9e70002d881020c2d8a9000004825e081466b000b3880642ef020002a08024f7001824801208007e100a3c8804219c4dc005a0800cf71e6ab0801a08002e301b04480a80803b9b0364648004,
  0x8073df0070bc805a3ae120002c080254b053b18804008041ef000fa88038080b4130002c880100800065057918800e448ea4003a09449fd00001880ba0816a6b00015c8024040be400741de96c008e1944780030019b180054d4f9a0008c07d8d80060030868004667f6ec0018a0857c004261cd5800fe0367b400d808048cd0380cc814290dd8800260800823085534801601b66000660800d4f00176480c608f799100001882ae067d2401da2ca7e800b2b0ecbc008a08004a3023f40802a0954fc0048080006d0a3824803c0873dad00002480600800bb90e91b480360894b9b0000a88006050f3400181a9bbc00240807efb008574801401aabc00a20f5668005408009eb0683e0801ea1cf7400f00366bc006c154e5c015a7aa5e8007a08012410025e4804e48f9c801720801dc501e6e48024,
  0x20ee8006008000250e31c88046c1acc4007e0800167035340801408001c1047ba8805a09df4f1000014802815e94c001409363400160800295143dc080121041cc002a070d8800080801b6b023bb8802a218c8c000c5ea47c00900800e270101cc81420800293103d5880f80808d5f0020d880f405c91000ba08146030005f4834e082e3a30000c0824008000171ea8c0802a01d4e400262f2420002a0800dff009bec801e02cf900048080004708001df051d010058080019908002ab0126f1001a3eaa9c00041a5614000c13836c0062080221b001aa8800cb1eb60008a080094f2dcdc4800608062d5007a0080463037a400de03c2580062036e8c002808000ef39c29481d0080316701879c82aa080013704dd9080260855140156420818001e039fdc003008000bf01574c807e7c142001ec070af800940a4ca0002402cbf80042,
  0x41138800221eeb2c0006942258000c08000d308000e36c0e71003c02fc28002608000e908005770153ed00186976f4002e08006f1441d80806e08002a116a684800c793694004e08001150800371027bf1000a6612b4007208fa18000807eb18001608007db002de48036303750003608026c3000f24808a080217d0020d0800252a0fc00280800509784b84806c0345e4008c080f8dd002ef4806608000b5080022d0254c1003463e0b8006c08001f705d180804e080d1870056f4803e08061c7000248800c08018a70b0390806408004a39cb02880780800f31001ed880f0080560f000af882480801ce10664a881721e5454006037d8440032080d32b0004a0800404df88001e080006b080f648072080005302fe9880480800f1700e958804a01e7cc005e0801da5001a588110054f080040078fa801921ad81c002004237c0042080cbe9007eb0830416b408002c08090fd0010708054,
  0x8003f100fcd88138080002f08005d10589f900846fd170000802800000220801aad012fe4800607bcf0003e0e7f4c002a086ae0000408169df0000a8800614106c005008001af017734806a766218001e080063d00f8ac800e08001c9080078d0089010028390a500032d5e62400423aac7800d208000b504c1e4803c089af55000064819208a23d90000388046069f6c030291a46803f408078530008108036080108700759c802aa6f950003c0d1f88004e58fcbc002c0800713cee04c80280804f2501b0248116080139d00ae388036080c99d0026ec804202e658001608dc937000054803e08006230072d0802e081e3b500012c8026ab63080070182dd8005408068ef012720800e080035906b294800c1ce0440070103f8c0008080149f000c44803a08054fd0007388072080074500e24480486f0b3400320283d0004e081368500030484560239780558,
  0x80220300d0b48052159198001a193a0c00480806e8100034c80e2080041b005c108078080032b010c80802008053830049c080049208f801048f2c7001bc8b7488001806c4e8029a0810f370007fc800c080067f0069dc80ac08009fd003c54801e0c382800446d2d60000a0800edb01cdf4800c080015d0a3b84803c08001cd13272c80506b410400160800c8335211080080807a230021a080100801511074280802a081fc330001a483f208222d70003988186080135d03c1f48058048024007e08777790000908042908c4c005009aed030000148004084816d00039c806c0824e710000cc809e18d2b0003a081c73b00113480480800eb7003b4c801e1acbb0000e1ecbbc00180803dcf029474801e08003710934e8805e0800097048894808a08020c30061f8802c08001a502bea08018194990006608006470030ac8034137ea4019a0a21b8011e11244c0074080b2ff000e44850e,
  0x8004a300c50080060801f99000a3c800a0800089020b20804403a948003408007d34654b0800810c220003ca66c78000a0806f8501380c8162d1cfd00038080546b009320804820567000b42de308006c01bdd000a00829dfd000db08018035ee0002008001a303db2082f8080e3270001b083e60803841012884810c080059f00909c804e08001fd080036d01e81100480804ee903a7a0802c100007f269df8802e0800f590014dc800208207fd0004588030059768008e086ea0d000054804408008e90043e4803a0800c41008730804203c174001e08005170143d080e0454d30009aa98e34006e73702000827a4a1400380800c2f0b14dc809c08002d78a2d8c809c08000d308001af03b36d019202ce2800a80800125010108809a0800133089574801a080f22300442084c6080020b080028700c30d00240dbfb40024072054004208000d31a0b80802008080950109c080a00800f6b166b008030080478300a3208002,
  0x8008410090ec803008028db030bd48040080034703ab6c80f80805f3500062c805e042708000608003a1013a4c805a080796900d9f8804401f370001e080f9fd000db480220803d730123308038080e423000100800423bb7800260937387000014808408a082b000034800a0800aab323f10800808001997a5a80802a183e8c00780800c61043ff48052080033b03cd08809c080629b000d208030080091d0b2e0082ea03915400ba08005110553e8818645158c001e0cd37000b20800827004c14804a1ee0f8002a0800e3b0dd114801c080119b0014ac801e0806d3101173080245f1d9800541c9d40018801b410004eba7a2c0034b1363c001e0801ba70454b080081d9da0008e083145f000114807803ab84001a08065a1005aa0800a0800e59005d84828212bb6801b64156a401ac08011d10017ec8154091ca40002080036d0ab3388052080637700024c80120714300068,
  0x806073000b28800c027330002001cf30001c02e4280090a184b800320800c9d0d64cc800a080022d08003fd008f41002c0801615000b4881863c914c00b8080035508005ab00aa05001a184258001e3fe1740004d4f22c00245a129c00060808243001da0802c08005ad13482887ae48243c0014124de4005e0322c8003e08031a90019648018080d98b004504802e0803c65005a00800c11f9280020080061700af888042418a0c003c0801ebb01052c800a08000830b1fa88086153d3c0022d7cc58002c47ed90003a0804ac5020904800c0800f0705d72c801e090078000c0804a8700bb5080420800185020184802c14bcc400422c76d0004e3016ac0022080055102367080480285c000620804f670379548042084fc51000148805e0800a133c43ec80320804d5900042882a008056b1000508800a09ca5c00ba080059907deb0847c08033a106cc98802a,
  0x802b8d01552c808e0429c00026727d24049c0800b1511a7ec800c02666400320804219033940834e084316300012480460923187000018811002f378002808057d10082c880360800db720cbbc8026081f5af00097080105fe41000140806a930020c880100800fd9012c1880501deb6800044c54e0000ca13f88004408003df00a4c080040812d550015d880063aa5a4002a3f6b2800080803d7b04d1c880160b0acc009001e1d4002608000df08002cf02b1f1000cc84d8800948851b000b608000f104cf2480ba5b55900046081bf73000bf4815608006f70495a887280234280022bef7f40050082d2ef00016480360806791001e688046080080f0800821001c8d000208d7a80024040060003c08052ff007b98802a080035f01181c801216fd5000547372280030089b4230000e880120800259018fc480221c170000440800059c6c298807e01ba64000a,
  0x80095508382c800608001f713cbc08086080e81b0065bc800608099310044c8803018a8c8005a0e24e4008a08012b300118080640800869131988800e0806719003c1c803c106b1c000a080532300141080f6081330f00137480028b4ba0004e975be40022080083f36b040802c08002510092c880040801a210097208026325fdc012408008f50018cc80320800f4300779880760800a85004704808a0c922807d6080a29500104c815452020c0036080143b015d08800c080f38f0006908048a6bd8000447e1e68001c1eb340008c5f489800360819ab100083c80160803c4f00075080121f293c000802a56c000a0802b690009d880300d33680014080009723f0c08016080125309d47c802a080103d0032408062080ede3000f64804e713da0001e0804ecd003e14802a08005f300bef0809618c7fc001e467968001815f26800180a2bedb000008801615f9b40140,
  0x5278d4000e08003cb00f680802a13f18c00340802e0d049d94802a08005090042f0801a070724004e0871db5000160805208006f10024cc804e08005770827a0804a9117ec006ac38c58000e08001a500ac548012080013979f2e8800c078f20002a0835ab50003dc802e084583b0002d0801e0b5be400500835ed900071c809a2935e00290b0644000f008002ef2a3aa0807008044d7002a0082e408024cb0133b882620997a400380816145001f4c8054080007f10813480880800dfd0224dc801a08032cb000ab8806c08082610004c0801015282000247fa3880024080002f080010714a2d1002cc371a800580267d8001a0835b27000584804808006a1034724800a08083b1000c30806c77fc88000e11e45c003c1a4fd4008e080011b029958807802236805cc3dd2a0014a0a89c400040803e630112d48014033704000a08070ab014ef8805a0800593015a148024,
  0x80040f06d404805c08005150800773002d1500660800d1f0014908064350f8800420801625038a6c80b005b1d40204483c1c00520803491044058808a080028306e3ac81e8a612f4017403299c01b008000bf0636ac81ec088d7eb0000a480040800a3d012eac803c08000c508001390778a5004208044fb02c4f0803808001910406008004080d55f007428800608000a7080013301fa05001806f20400187a8fd400740b7e4270000048046097218000e080026b157acc8016080004308002e30509110018a93b600012bd2cc4004e0801837245220802a083d5290001148006080015dc6a08080240801ce1002538802c1b32e0001808049690030b080520800679085b0c801e08019ed01659082340800d3d014448816208c25c014a21f7b0002408001993a0758800208b5ab100008c802a513d700048094a24d000020801008001150a08c0806e9dfa44002a0953b2f00001081000508b003de08003f50c3e1c8038080048101432c8064,
  0xa734bc0012080760f000a0080360800779188834804608308f30001f8800e0805713001b04800a03958800060425640038080011902fbac803a08008cb0b8de88014022b40001008003ad22f320804a1b08fc001608011fb033720801e08005c9007f44800c08003df285dec809e080080f10abd0805406c988001e080358101f114802808004eb0075248096042ff00030497df0002401f3c8006608001f3495f848048080010d53db04804208000e58b4b98803c080a111001d70803808000a7034880803a08024df005a2480c008001514e4c2c801e08008510060f0803c08035bd003b28808c646340013c08000e3080011b017fe9015271d48402da08001bb073e30836c08004ff01a508801e0800107080010f1bf8ad00300800641005ebc801209cd38002639c404000a080708d00175880024d022400360ab5919000008802e080ba170002948026080128f06c860800c080023301c3b8800c1e937000244dfb88000a,
  0x8004a3022770801a080e4c700042480700800c070019bc80020f1b68004c080146b0684c08020054e00001e08002830cf434801208033a30019a0800c669f2800c0080edd70006c881002e4028001408001cd050e60801602bd1c0048050994005408005ab8e3b3c803650d2d0006c080007fda16788002080c91900679c80584f1dfc000c0801da7007ac4800c11253c001808032ed005bd480322a994000703e83200030080008b08003f108d48100662000005baab3c80120800653008eb080060807d8d002fc4807e0db94806681defe8003415fc300308080214104f7c0801623669400200e8394000636a738002208007b517fb4480123d1b20000205482c001e02f66000160801fd311ccac807e080ce650009d8803608003fdad78f4801e04d5b0003c464aa80006084436500003c8020080059f09466c80460800013242d0080668181240008,
  0x62bdb4001e08006bb00dcc0800408001678deef88024100002b15f870804208001610a14b4803608001cd00e280800e06b5b400d801e28c001c08006c5007e248014080a3e500a3b48160cabcfc003812aebc00720801aad09904080dc01d8980042738a5c00080807e2f005bc4809608032f9035c688016080329904617c81260800dc900c750800808001f3034dc08058080022d015db082480801ae31e2e0081cc0814ac100154881040802b7b003860806c0800067080007104c079008a08068d7000334801c0800053080006d86c97d001e0804723007e00809616170c003eb15198000a0801f0100288c81b8081e911000bcc800a42f540000c080a2a900b0e8800c0806c9b0193b0800e0806b5900046c801e044f7800480803c3500b018800c9854b00046083c0fb00009c802426bcd4000c0fc0e4005a30b1f000e40800107aba09880540800dc7743280807a03a7cc005402a4dc06f6080fef30001188004,
  0x88028d00003080780802bbd009360803209805c00780800ffb00dcc4801226295800780a5ab803be3776ac038c080024103346c800a08167630027908020b7179000040860ab100010880300200b8003e11b114009404b36c002606bff8007c08004bd006fc0805a1ece9400184ad024001819e0540060080089f01914c800202942800161834140030080078d0296948050080020b18e2b4805a08012b5016eb880a2080125300e744803c2727a4004e089f8a100005080160800139015474809808892610000bc80240800ddb010f7c802a7ab358002403623000280806f2f0030608024080128f021348801e39465c003608000c12abdf08048065d60003e0814927001814810608000f10b5a88807408007550055f0828e5998b40150080020906ca84844a080064900806080220806cf500435c803c08001e710fd348012019c80006608005091ad48c805c,
  0x80085f03c21080920800685006e148256a592a000247de1e8008604b50c004c08024f7093c3c80120329d0002a08041ef00f90c805a0800959003768813a0800d8b001214800c08002dd029a7c8046255210008009293001f00677d000bc08012731f346881b61a118400ca4fba680006080038b019d94803e1987f0001c0905e8002a08000a701f02c800e0800f2503629880300817d47000128806608018d91406bc80647e9b6400240802c590007bc8054081427f002b14802c0cac0d700000482d6282f400388442e30000608007270cb904807862850c002c08f4fcd00003480dc08014d51c1d84807405287401a202788800440800593008cf08012109144001602ec20009008007c300e580805008007cd01c46080120caf9d100000480a8094a0c002219c4e80024080035908005d50050a1000c0800a810ace7880240800347022f8080960b52e40042,
  0x8001d300b70c800e021b800004080072700bc58800602f7cc00cc0d2ad4000c080003d080004f5d6e35002008011a5001f34800a0800b93003d388002074f8400220800133129d20805053798000708f3d600044080071f00b168818603c934042a0800373099c48801e027804000e081a5e70009208034843708000ea1b5ec001c080340f048b4c8006040a58002c080150b1bdac0801c0800d8d4dabe880120809cfd0001bc80ae6b6e6801161e3d04011822581c0186785820002a3a206c003e2497100028adb5000026764cb400482536ac003c085b4bf00007c813e080136d001ab08088080a40f000420809c4ac5c800540624c0002c08008c301389881c208132cd0000ec819211fcc0009a228f84000215a83800460800071040164800c633984009871554c00426a72f0002804b1e00018,
  0x8021d700727080280c82e0001e083385f0000e4803802bf84005a204e0000520828d350000e480248943b400840808bd9000a1480720376c8003617a06c002a0331f8004808002ef0f3018800c0bfac00042080101f1b07ec8170a73b9c04de080027706a320819e0810963001254805c08082430001cc802a01cfa800880261a801e008029210974b8802a4f9854004808017e10019d4801a9bd95000182fdf40002a080008b08001c1074aed00540e1b74000c080074501fb4480a0080009554c66c8018080163d0014ac802c080f233000aac8066080102b012ae88046083374900021c80300801b91004b0c803808032d100b59c80100802fb301818c802a0963d8043407b76000ae028d8c0300253a8c01f25d18a0001033ab0000560706ac003408019ed00c4d4802408012bf00162c80064f5348005408033c10041108024090a17d0000188006,
  0x83028d0008c48036023b98023c08169f10000d0810c080220f001ae880e6153a7c00060595400022095068b00000c80067b03f00056080051700b2e48004080aea7003bac805c081b14001c3a377c001e081b8a7000090806e048154002401c48400102975ac001208479510000488068080808d00f9e8801c08022250e89e080660805cc9002ed480ec0803c89003d6c811ebecd4000b090dc600390080004703ab40810e08005810490c4815a0805da90148b081260803b110038ac806676a5c8001808139870000d8801408000830efe00800408029c3000918801e3d45bc00386650140016055320002006ba2000100600c0004201b5640056080468d0241d0802ac332a4002a6586d800d2d5caf400b28b00200024080975d008b0880200805cbf000b6885d01f0cb801bc03ac40001e1de6cc0006d9cc480024,
  0x80166d0eeae0804c0800eb100406881580401980154080014b080017b02e83101345ca5f8015408003010f9f60833808004a93ebe50803a22d694000604a7300020029270007008008bd0ebad08020080125f33bef0800a4493ac006208004cf0b26e8800c39aba0003608999d300004c807ec2046800dc2223000054080006d160ed8800e0802d710010dc800a0312a800ce0862ba50000948252080020b0098988280096fa8025e080317f01994480fe099b9bf0000108034080040705ad6880242d25800030080032900fba08020080061f003520800a0803f5f00542480780803f91015f54801408135fd0008fc802a0804c55006be08066759c4c002808024af0041c480e6080022d038a58803c08002f50206008004080d77b000318804208153af002eec809208002410088908070039f90009e0801855057274805a0d6d800136135aec019447bb2c004e0210b000481b8bc000d6,
  0xa113c017caf6a8c0018031804002808f62f5000054803801b5d400840faeec01e4180000d1beb8c803808a9fc700008c810c080081500b54482160dc710001e084930100008480327c98d0004c08000c503a6c880140804c8d004f9081e403e9e8018601a8d4004402c1dc00540ebc6400540802bf302b7a480422c008000120adf14002e08020a10a2f00803c14faa8005001af48000c0804d8d0007d0804e0807e350008ec80223f40b00030358b30003225ed9c00300208fc00c008d47c500006482503fc0fc000808066d101705c80760800a4901e09080c80a4aa0000c1ba5f8001c37c4d0000611594400620821e75000400801e0801db70104bc80a81a29e40004080044f00f63c8042174288003e0800977007334801e0800305035d70810008002b3006390800201e44c000c7bb35c005a,
  0x806d9300058480ea08008276e5aa8800a103974003802fedc000426eaac0018085836100018c800608021a10a4280800208005ad01bd3c80a208006d31ccc18819c03d80001aa085368f0000b4811c028f240004120144000608019a9003f6080384de090001c08003b34aac4881a410f110030e77108c00300e7ecc0034088d96d00003c80121874b8006608005fb0a125c801808456b50003e480245aa71c00020897b19000020800cc1b8780040095208005a08003ad1a234480480804e79003c3c8014092387700001480300a519c003c04918c00180837dc001608006531580b8803831d0a8004e0800d79001a6c8028209cc4031a080105100393881840810a030000f08018038520002c0c3cb800c008008a51e359880b2c10cd4002a548c100008140080000408690b30000488026486a840012083d34f0003288046,
  0x397f000108f871000cc08017bf02fb3880487443a8001e080283f00057c80242d5eec0012080008b4737c0801808010f11f9a10808a898bcc009e2f144002ac0800e710014088010022698003c659970004208004c1007c5c800e01efb0000a024b64006608002a501aa90808c0681c800360800e75004f1c8028080119b0c1974802601f4b00034b8600800180a81080048080009dac9c98800e1fc99c0004c23f64004819f6a40104a1381c005a08ace2300002884a40800359111550800a080d06f00246c800c08075b50003fc80440800dcd4cc90c802e080003b159840801208ac849000024800c0801d4b000c9c801a080590300253080300278f000240903415000038825e16d62c0160080499701a1cc804426078c000a1b6750005a0800a2100533480127259880014b3431000180802d1d00202080101fa4c00092,
  0x80314b004e08803008029e90079b880120626e400360821a630000b8802a03cfd40022060870000c71fe08002c0875815000020806001efa0001e081228d0028b4805a0812a5b002f3080a81b18a000426486940004080015100ce4c80320806a8d003730816033dfb003a4080a535000ff8801e33a03c002a0815b4100123880100485580048080cf89000318806615cce4004e08002a1053f40809203d83400fc08000c703c67c804605a9d8002c0807883002d408004080f13d0025c881081925280044201520003a080c71b0037748014080085f0e709480180805ea500083c804e62adb800400801b9d00382880300800d3d0331c88026101c9c00ca205ea80002081e5bf000134804c080013748dd3480540803dcf00654c80080c1aec002862af3c0012080047f016170809603087c00da080335f00197081bc08030fb002188807e02615c0216,
  0x99b78001211fd1400360b95d8001c0803b9f002190801a08214e1000164802808001f301038c801a1679f80036451ad400240802d890046f4814e0800641004008800c0807a4b0013b0802c2c4a580042bc08cc012aa625a001409e3de000d2080079f002bdc8070080067f00434481a6708d30002808008cb091b008020080131900ea40804c080008908000b31016e902c608d0163000014800c06d4ec00644aadec002630e03000c6080021d0fe6e48046080375d0013c880f0043de8002008000fb02f0f8801210bbe4000a0800293063300800e0943dc00340801ead005a6c8050083aafb0000ac80ea42c7b800d60810a83000aec80aa080010702a028802408028d5063140802203e1b4007e08018b9044b80800607ff5c00681cd7dc002a641090000401ef18042008131b3000168841408035a1000ea08012037584000627a170002c,
  0x102fc4002e080684d003a988066080187f005de4838404ca3400300c588c008c15a48c000a02bcc8005026559800120c1c7c0066085838d0000c880ae0800f7f001174801013bec400120a51c8000e080059900a79c801c081a7fd00012c808008b345f00002c812c7ddecc00de080af1300019082ca080187d0017ec80f00800527006424801c0809e2300273c801e0802dd30013088098444218001e080080f00fb74802e080050b0f8520802a080ab010047ac806e080061f0029f0802e08021410061d4805c080092b00373c801271d5f80016085f26f00003c801e0800161022dd0801e08004d500f6cc800c0e5a040012080006b4c8588802c6a88c0004230b86c00c604ab30004c057a9800900b0538011a2ac54c03180403a403323ee4f000180801069596480801008000c70ab720805408006a100b32880060804e85002364806c0800d6904d91c800e,
  0x80004703f32c801208006a102c048800a0845b5d000054807208000ef8f7930800205275c004c0800abd044afc8012423ed00018080073725cfe0802a080ec21000abc8014593a740094081574f00096c8096125790052e0878a3d00014480b408006d96cd2cc801a0801345004238801e030b1401080804be300810480a6080025904188081708a9160011a080035b011bcc80280800049089f4c801a103ad8004e080017b037664800c08407b100053c800a08000e301e5a0803001d640000e08552fb0001c4803408000ad080052f047c4d002409350cb00003c800e137f78009a08002cf00c66c80420fd1a000682d3e5000360803e11000df4836608013af0033e880e20800527005e2c80026cf6b001240800cc7016ae8848008451c7000108800e0853dfb00007c804291a5b80028080abc500838880600800d21004f388002806ad400105ebf54006e2b23f8006408008c3005d308050080015d3c3e908006,
  0x593bc00220800cb300ba78801a080063d021d54802208010850e5980801e04e36c008001d8c400060819783000158802e080188500f1bc803203449800240825349000eb0805a0907dc5000014803c0426940004081c735000f24802c88510c00e8080008b0b9e7480120800a7f110d3080060800e6b003744803808001cd035bc4801808011fb000fbc8040080019901751480720bd66000b408025d900088881aa0760bc0266081421900117880061c793c00040800a8106d494800c1dd48c001e0765f0008c08000b3080027704d889008a02f32c00a20932c0034608024051227cc80ec08052ff00ec9c803481ebec007205d990000e080263b00b654802a08007511d6960800c36f388000c9846b00010080002f08000c50773d1400e14b1ec00040800259005fac80240801945006f0c8024080042d00f21c807a08015bb00209880524113fc00b0180001f09390481f6080999b0002b88026,
  0x1024dc001e08092ab00b000803a0800b3f035e44804e192090003c0801537001cf88002162c2c0076a9480800c811cc0800040801cb701b0908008080038b4aa1a080ca0a9c1400660802fb3002b808012080020b080038f0079bd0026080235100a4b0803a019e0c03f80801af303c5a4801c08112a50001bc801a08014e3000d40802401fe98002208016090a9374807a0807c310008c0807008002330865e08048085d17500009080444c926800600a4d343000008811a0804273028fb480460800c110016f8806e0805ae500053c805208038d7002d18803cbc9310001247a324009608001b7027600801e080316100657c802601d8e800d618084c008a7e925800de09ea7ed00000c80120800125080020b0219a9000e0800e095489e4801e0752800078080075500fdf084ea0800047053b8c8014080028d0800397026685002a021140000408358570002e8806e08001f3040a6c80548f9ad4000a0ee6200332,
  0x800aa9012d50810a08151190001e4802e0800013171240809e0828de1000d4c8052080006104c0e08012082268100009c8036a1781000140805003000cc880420802e5b00136480224bfa200008080ffef00041080220800e1d00143480083b5b4c003404f89c008632df6802942ee16000100800e5904e6c0847c0802e03061e0881061fe63c002608015cd0223f08034080151f000c188096080144d001c2c806e040a80008208000b30315cc800608000bf4e1470810202fa84003e08008e1004510801805ca400058143af0001e1c1f7c00123bd030002c0302d800044f30b00018179e200012c1f2b40026081dbbb0000b08004029fe8000c080033b13095080a4080049d085a18807e080657100911c82e8080098501238c807c0805b2b00072c8014080016f06aa0c817e153a2001d4069eb8001a5fda24010e080062b00cdd881d8083388003e,
  0x8002f503c84c802a0e0c40000c6f31f80098122768001839e7680004065c400020080112d167680802e78a0140002067360000a0802e9700677480080805bf1004f9c80300808cf3000814800a0801e3d03fc18800618a47c00420344b8001e03ab9c01f82b4f7c002c0808c9f0025fc86ea08001f7007de0802a08043f903aa84800a34d5c8007a0803347001ce4801c08006ad1249a4801e0800137295ef0800208023c9000a1c802a0582680046081250500020480cc13e03c003808007cf00e834801c03e5d4007e08000650bc9708018083c76300048080322f7824000c072b44004e080332b0075c88012080249b0329ec802a0802659000770800a08000ef08004e103945d001e080dac3000420801401a6c8009c08e24002520803307002e3c844404eea401c208030590421708058019b6000060800119080046301a2a500240800185080019907167d00427ec048006c,
  0x807fc3002c9480600801ea10160a48006080005302e4a08012088085700011480140823b1b0000948016080243d032b68800e0cbdd400280803a2b03d1348038178aa40018c1330c01a20800ab5002b38809c100003505fa60816e0e7e7c050a872f7000080d3a20002408001af015548806008042b500faa880dc0800bcf5244608006084ff9f00003c805c0fffc4009c0398e4005408008e10039ec801e08004cf0154c0802806ec7000260805e5700ccec8046044fe80014152cf00016080078b19d5ec802013355c00ba080d1e30007308004080988100571880540b77e00014022cd800407fdb08002608011a7001b948016080069d019ec087100800287098260807208018710015ac80ee08000b5973da08002ab6de4001c0800d55046ac4803c080ba25001ac480200802875054284801008004490aedbc804495ef4c00060a14dcb0000088060080876b00755880340812bad000e70807e,
  0x8032b701a610809c080135d0096a88060b99f88007a1ef6ac00520801855003180812c0800c0700f5b8804a5506c401c608011a71b1d888002146f84008aabaf30003aaf5c6c0018080440b00086481dc080e09f000eec80341168bc001a0659a800340801d530013b0802c0f044800b20803991041184800626e458008405ab40003c08018ad013e48804a084666700004480100800f4720457c8090080094d006bc480240802acd0021fc8002080006706c0688058041898005a29f784002c05ec9400e20d3ab800960860ff700012c82300801dc5020fe48054080fa51001eac807e2536b803fc033680015603170c0058025ecc01e208027b900b56080101902c0001e01fd1c00060888480008a7561800120803bd1000ab48004080011b0a0ecc804208002b30800409013c690008082f2210001a8804c0800907181530806c3379980006,
  0x80050381aa288042084a4400f2080202d000d6080a80816cdf0013108034080394102a2b88114080072721b640881008005d13a58a08132085207f0002648048487524002a080215f0007688002080166f003c948006080438d000488807c08531e5000030800608003c708005cb006325000808160c900145c800608d49570000588010080aee300412880020802b3d007f84800a08099290006f080127c35e4000803087400820801525032ec880ae0800115080064d00cded0002565bb80006045b8c005a0800edb24fa18806609394c01c00cd62c0068161164006a0800d7902794880960838bf10003fc80082dd9fc0036080009708000e512d301024c08012730098a880c654241c0010958e840006080399504eed0806e0d99cc006447933402a208004c7468ed880e40801d87002e00804e08004d501aa2c803a90f99000026be75c0034080295d0e0304802a08004cfb010f0803c080454901a628802c0401e00028,
  0x8003b3197b74800208035d50267508082346a34011c080013301437485321b68100092082b4e70001f4800a08004bd1895e8808408280b700009080980802f0b0062808046047bd400241cc9ec00e0037b9400f00802263000fec8010080033b9cac5c800c5568e400660ae2280038083e280016082f9530000cc805055f45c00468e95c00050081ac990001a08010111d80007a08021af0055dc802208a08790000488008080194900df5880120800e2f099afc8034080041b080059900492d001e0800841076ef08044080003d162718831e080020902848c832e109e9002d8087c4030000a0802a149a8c00482a220c006008001152bdd4c807c087c47d00005480120800c110190e080260800295b773fc80180df24400040801acf0c11f480a408064030002b4800a0a0b0000300230a0004408062830015e8800a071c340018d1fb74002408085db00033c802408004c14e80dc801e,
  0xdfef00030080025108002a101a5b1006c0b96b80012c181a4004a080052f3d8520800a08f501d00002480080800dab0016e4804608048ef044d90806802b4e0018a08020470b703c80a201aa18002a083fdb500011480080e0efc012a0800175080023b0156f1000e7c9244006008cf0c003c0801df9111644800ad52568006e0800d4f0353b4807008000a71d379c815e08002773f7af08058080062300f30080188b4b50001e0800727018cfc805c2a230c000608003fb3d7e3080700705f001ec1f9908027e34c2ec001c08001af080025104806d002a0961f3300003080203b197000783266e0006c3b5748024447f70000923fa60400600b7f411000004804e0802275009c80801c39730800125650ec00060801cf91c402880b008000650b0b58803a0688d401860800a990259c88014021b300004080195b0023588030080052f0aeb28806e080019103e2c4801c,
  0x512678007208505b70000348024080017f00ad1480460800049080008907cf81003208002f5128c74806c0800337ca236480967c5bd8001c08001e752eea08012080298f001164805646dcb0004e09a76c003a05910000980826a7900013081180824a2d0004208080080181303b7e080460813f8700029480680421b4007c092d2a900000c8002031718000a2f81f4002a060a200062080029300b50480c06e8064035e08000fb080018d1a44e103a808000bf08001b7030ed1001e0802a2f04d0948008af7e840004053574001a08cb28000a02676c0038080021d1a7cd48088080dea7002184804a03e320003c081ac95000a48805a08021fb0059b4805e0807db700079880480511f8008c044a70000c7f9708006a36e2bc00244d1d44000808eff4006a0803d3300edd880a4080491f0017908060027050028e2686c4003004d4a4019ea014580334,
  0x899c53000018802c081c9d3001a30800402f7a80014080006b08002bd0cc8c1003c0a1918002863cf78009631ffd4000c0aefcc001a080007108002ef027101008208000490800595082885001e08041770021c080180800f310635d080381fdba0002208031ff006f6c8038026c1400b834bd74006e08001b1080034702b7e1036c0800c830f4df8801c08654b3000090820c080137b0043d8813e6a372c00820800185a57b48800c04a160004e423d44017008030e5002584807206e30000f6045a0c000a039f000018153e10001a3f1cc4001877bccc003c697b7c003a04128000126b56ec002a080050b0717788020080303704ddf8800a2608ec000c9b25b4002408000bf0fcbac805434073400602e4b2c004a028588001c080011572ab608006080089b006b04803611af48007a2a9434041801ddfc0006080010d07afb881a0,
  0x2d8e8023a618ce4000e43b7a8000a087a2c001e0803f41002448800e8da9c400ae0e35f00012181c94005a08001df0972e8800c0d5a600030081cdad001b80808401a258000a09589ab00000c808023f6a4051c761f5c002a087eddf0000c8800408004450280b0806c05d37800a2080160f04bbc480e405ca8400fc4ab04401b8080047f007f3c802e080004f0800083631de900200435980028080175d00bb38802a0807b370022bc802c08039410014fc806aa0a328002408101f50000f08008080a17d001340800a0802f0b0042e48084083e813000564803c1be43c0098d108f4006c0802e85006644801e5a0118001c0b00d000240800d1f00586880427ce00c000e7d0a9800180800aa9acb78880700801bf70cb9588644082147f0000b0825620f2d40026080006d08001511de4a90028080003508003c709eef9000208002930276ac801c0800265032d848072,
  0x8004eb00e28c80de0d494000801c43c0007c080044f026c588002b5f82c004e0818805000c8880c4080085f6a836080206dc9a0003408114c50019f880a2080011b37ac6480627bf35000ac0806cf5004488803808015cd09ef48800a76140c003e02aa88007e0816f9300020c804c525dec00180801ca31aae94803c01998c003e080142f034760827a080014b2d99b480aea354b005f4828528004401f5e000121ef75400060802113001e10801208064850002fc8082a823b8006e2f5afc004808000c502a9dc805a098e88001c0859591000030803860000029dc0dec0360802acd005f248010345b040032080025905bc30805e166e540024089a7ab00009c814a02df18002c08040f7000ce080761543d4000836ef140006051038007e02fa1c001c02bd4c002c01d74c002a0aa0980046080044901134c8042,
  0x803e41000b0c803021c4c40022039138002c0800a13010a00803405ec680068100df8004e4246fc011a0865c410002188012080051102608c80520805585001110804a867f7400780c0584007c2f6874001e020a48000c08123bf0006608050082890300074080a80633700034092a0a9000018804e081d4af000684804201ab98003880c998015c110d40021c08009a301fa3881ea08001f302d1d481d4080025f0e856c80aa08010c11efe388046080028d22158c81383e7a5c002a080008308002cf064999002c084770005a08a8bc001e193720005a0802e0300877480460808ddf001320805c08004eb007fa8804008065930198d8800edc27840042020078009a09f696f00000c802ca4c9a400580805111001e3c80200b53e40046d4dc00002008005993925408072080170901418c814208002ef1018c8830e32b31c01380800551002cbc81a8,
  0x802be700135480900801e25027bcc8010046f2c001a03e7b0000c192428002888e73800120801247151a948012667aa0002c0802d3b0072e8801694f314001a08004c70171388066086dab9000044803a08031c3008ef880a808026830d1d48800e049fb400ee08001f301086081680327300384082561900043883baab22bc000808000a30443e48012083b5df0000a0801e7126f400165b63f8003c081912d0001808006080063d834f24800208006410077b0801208029c3046f0480420949e8017a080150b001e9480461e98b8000c09261000140271a8001c08000f1080033b04aa310098033e60007e080013759c66c8018083f365000184801c08d7fed000084803c051ce4010ad1c8700028083b189000060800c08004cd047bf8802c080006d02c4b081a208023f30563f480780800c9d005e8c804e083fbed0005a080d44a4f2801a208034ff00adac8378080d825000aec80a4,
  0x967f1100000c80920239a8000608005e701a89c80580abf3c0074050d7c001008007bb01f824800c03b76c004e080634300bc70800c080092f023da8803c0800b2313c320803c08000b31e0fa883182c398801640241300054080279d00134880a809d71800781b2e5801784773d8003808003a1029de88198d8ff380060080e29d0001a880824d1bf4002403a044000609cea000260801471000b6c80ac08000c5036ccc805c080276b0007c48012080093500bfe080a001de20004e0801c3d0229448018081b4cd000594803c19e804005608001b1140e3082dc820708055c5010c0004e0803e81000d5c806c0202d4005407bce4006208003d104f060802a178a74001008077f300456c802409f9b8300000c80060dc938006e0aa744001803328c00460802239002400809008000e9080025701e061001eae41040048080d7fb000c6c8068,
  0x8020e7000994809a08006fb0f448880b608458b9000034803a08271fd0000a8800c03ba00003c059a78006029b1e80002066d0c002a0800833005e90804e0803161008a748064082bf37000c84803208004931efc9880de08003df0b4344846608008e92d096080140801d1b001388800448b910000808001c1009ca0801e0544dc0016073128003008006d33e20f8817c0933e000780753b003e40933b8002823bc08000c080001f7d5500801203300c0036080349d00105080300800851024f90800e90511c000608004450aac088022084a5c00260800065080015d12a659001608013af17072480600f47f4007a08286490002d8804808018770056a8800a0805afb00956480ba04fce00008dc2790000608261f7000cec803a08012af11efb080602ef4d0001e02a12c007e0781c800320809023000acc80a010a19c001408007d32c2cf480041093a4003c,
  0x80155f008244800c080013326550c80fe08018430034f08006876874000401c77c002408207cd00021c80480802ce300069c80380800a8b032024821c0800eef2fb36485e8081683b000fdc800c648314003a080001308000df25fda1003608018fd021c24801e443f5800143edd30001c0802965000df8806603104400120434e8004208010910076a4800208003ad007c608016080bb9100080480120294f0004a34b3bc0006051310005408172e500080880180802581015f0880180803ebd000548801008008db01e108800c08006d9007ad08048080013d08002810118e101140d28b8005401ad90004208726bb000144807a0800c6118abc8809617b754012c08017ff0e467486de561448004c1ad180008a0804bbb03c93c804e1b23d0000808004fd3991c08028462e10002c0a8bf800063723f40016082155d0001e0804e0800a85002e5c80062e8f18003608002a10081cc8050,
  0xd13148008c3774e000280d79100032103b64003c08008690045ec805e080028772c5e880240ed7b0013e080044508c814800e080118d03092880a81b7498001e080004358f3cc802a5288380016068ab400426f9f780062084666900004c80180800fbb03919480582ffa6c000e0800c310030f8809008009f50cbed880a608203d1000084801a0801421022d08807808021b500075880ac08000c7080025f035a6102b208125090000e48506019b70002a08028490304e4800a08278db000078804e08057050077f4802a0d9788000c0820903000240801a02557c006408001f703d9ec805a0801885000cf0802008004cd008e30802a0800a31004c3c800a080010108001c9170bf9017408039fb000600800e080815f000d248036080135d13ccb8801696bc4c008604ef40001e0879d7b0000ac802a080146b0180b0801808023dd00d780808a02aefc00120800d3f32b478804008001e710168880360800ddb0019d4803c,
  0x800a750a653080200961225000010804e097569f00001c8048082b111000a848054080236b008aa48042023d38019e06325c00d208e00b900006882820805c4b002d8c802a3225e000101eeb80001866a3b00026cfbc3c001c14df54000e0f5c50003a3146c4008408002b30a2d748024080135d127944800608000d3080038b02cbe102c602e01c009614ea9800040832e000540801ca300a1e880120800185080018d015e650246031ea8023608336a70002ec800449e84c004803a37400140b56f40042034918003a0890a85000084800e82974802640800af10241c0806a05d624003c087834002a4870e0000608016450c6b648002080036d277f90801879fa200018095b46700001080dc746748000c0800089089ee08050080136907c24080960801da501525c801c08207fd000da482b208044c900049882120243d40064049f8c002a,
  0x54ec4002609f610001028521000aa08093ef00040c800409cb23900000c80261338c8002a080189b23e594805808000fb0b1d14822a03f0d00190bb2b10001408027ef0060c8803631385c00d6082bd17000150812c08002091666c88042080048b87caec805435076c009808000b508004a90195050162041a98016c0800a5744e4a081340800097b4cd7880280bec080044080b43d000ee08022080028107082480201bb054000a080310903f9788062c87a7c005a0803445082db080240f07b80052c4019400aa12895000be0800a49b87cac84380813a0300030c801e0806df70023288026089b17300001c800c7e4ec4006608058bd0099f880160805e9f0004d480240806b590030fc8072080041b016b6081e073ce6002b20de87c0038080429d015b44801e0804d29000cd080341ec7f800208b55080010045fd8000209623c00060255880004,
  0x8011a1008d0c8014080195b0047bc801e08001f703f940803608108ad000ddc801c0800dc74fc6bc8018081ae67000084801478946c001e08001bb04c9a8807e14bfcc01c008038210223a480660648c0008006ed400040154ec001fa083b1590001fc816c080510b008d9c83de17c71800020800ef90089ec808a08be7c9000020800c08077710005688042080991f00512c800a08007092da230803c08015c5055b18807846bd380012188a84000208005570051e08018ad9fb0000a1b483c0014a3ebbc002208119e9000ed0808602d754004e081b00b000488803a08011050068ac8278080021d0800455025ef5019808007eb1e2534800c08c5d7f000064801c093bc0500000c80560807a690031288030080022d035fc8803a08d424b00003c83b008080410002248150080574d007c9c8016136998003c0801c4f000d80803c0629e8002608d914001c080010f00f48c802408019c700e43c80d20803599000588810e,
  0x80cdfd001254801e080c39d0018308050080a6bb002f90801e0815b0b000d64800c124db4001208064210059c8807e089b1d30000ec80b402dd6401c003917401040eecfc01ea01c9c8000c0800cb50018c080300801391026a60804809861000f0365cd00416080038b01642c800a3455d0003c080022d0077888044143ff000d20884e750000c4801827d66c000608249950002b0800c08000c508001f30953a9001201cdfc000a063180002a0b564400200e44b4000c080071303372480181125d40052080402b005a0080804783000066182b94012ab93460031a06698c001008090b9001c2c8014080033b033754803c0800eb100c06480a60809f91001e608128080001f07ae90835208012cd000dd4801e0485d0000c0f1ae800a20800655008fdc8032080ac150024b0812c1cce680006080a3a500832c8022089f3c50000188044625780002e,
  0x802c8100433480286d137c003e0800313be8500805a08005bf003a64807208003b301fe888054086d35b000040801c08000532a9978804866196800381d6a68007c6c2130006e25d69c0010039744009608024dd000738819208023ad000c6c81ca09666090000108106080008b20ae04802a080045d0157b08020197230000a080004f0b3dcc8056086b185000050801c0806f7d000d6880489c6eb8002a04b27c009e053db800220679740072080060702211083748c4a18001608001cf080026b00843d0050b90df400720800821018f28801e08006a10129d4807c03c81c003c080223100b3dc8002688ef800dc08000fb2b6e30804a080125f05921c80a2085bed3000028810e1c5e4401180c0594029c0310f40028a4073c0002080143b10dba0801202bcac0052c94c0800c6076974002009309400521a1708001e14619c0060,
  0x29430c003c0363e400500d107400120567280004101d600002252b9c0006080016708001df020b710016080170f006d14809e5f6978002a080049d0b6714802e080007f0762a880e602730400bab613c802e80807673001948821c0802d65002bf082b89d1240006008020e703d4008030046720001802a370001008013eb00f9f0805008033b90098b0802a0855d1d00008c800c019cc4009c0801b590025f4800408000352c115c802408a6163000024803c0312e4003c04ee0400060804c1b0006c0804e08cb5c004e080095f00ade8805427432000d80258f0027e08003f1004dfc80105e9c2c009c0744b4037a080443f026bd880a24b0b7400820b142000200800ce30857e0803a09600c001ed012b0000c0802e0100466880180852a8000c080062b01527080180801499001020803801ccf001bc0802d1f000c9881b6,
  0x7ab64002a091630000608001cd007b34800c081833d0001ac800ac5a58800021322ec000402829c00360802b4f00732080aa062eac033a186918000c0387c00036080195b044274804a0821c0020202993400200800a3d0fc344806a080028700e2688080176cc800660802bbd00175c819e168fe001a4080011501232880ba0801b2300debc80400893d390000248056080486d000e3880340800ed10029708020080028d0800419006431001008000470d2e10804e01c5b40014aa1bd400645301e400480925a40014026674003a0834a230000a881f40aff9000340804ad5006b58803c9fe07000c617c184013805238c03ba4800003638980c0ae08093dd00048c803207d2c0000c08000c108001bb047f19000c080001d1b0c50800ca007380030071288004c081e6370019808180080052f05cb8080020801a6b0036d480240582dc0028,
  0x8760450000b0807e4ea78c003c1a9adc00c6080069dbd54b080220f9c9c006608086a70007e0803608000b5080031d01cf15004851138c0036080045500fd6880740dceb0003c08001a3013ad880220800223026484800e0800067d3d4f8807c0807a59000300805a2d135c01500803aa5003c54828e08001fd08002f50075f103bc12791800ba08fb0dd00005c804e1981e800460802507005b8c800c0807525000eac803208001b1141a008040111a8000c0080001361800080ae0800f43141a14804208000490367e080620e43940006939d70003023057000160808335012234803208000f108001cd0110e100060269bc0018077e1c0012082c00001c080011b0124f8800e02e9c401e6100000d14ef60801208074b100a7a480220800607015678805608009899db914806a0803a8700dd58852e05dc3c00f8080476f000c4c804c0819be900237c800e83a818000a08002770e46fc80d2080a8fd0078c0800e,
  0x802bf3000b1c839e08000e91abcc08238025a70004802c04000122dd5e400425d1ea80002080017b08002ef01ba950016a90848003e08b4445000094823808000df080068501152d00c68ea850003e08039a1001f94804c080cf650002c4806e08468000062f3dc4009c08034550044d4801635c61000566614a400180e956c002e266b38002cd3198000c00800a2154fa0080127ed24c01fc0800013080019919878d012002109c01566eabb80078080317f001068805008093010004d88004080015d29e86080540800185068b68801ea2480c00325d68c8000608002510800515016e65003c4a3da400360323f8001e080334700153480780800709834de48036117070043008008ef09249081262d84fc017608007f7009de8801c08001670198c080260804b6d0008748066039b4800340432c0001a0863d510001b4804c01d61c00c8b16cac005a,
  0x80babf001ca8823a08336050000a4816ed8ec08044a85b0d4005e0800c9d04195881401bb4980046080232704866c80740b974f500000480040f018c000608002d70c1080800c0c6138006c0801307001e90802a08109e70004748008080206505654c8006103fa0002e0800139080014b03b7550068676da4001008001cd892b3c805407f824003001f044003002342402c008093970003dc815a9f3dc8000c084a3230002a08138082a0fb000510805008008f94b82108114080009509de68813e8df064014a080013305acb8813608078dd00a8e48018080019900e64c801469b4ec0034080040f007bb48026a46b60005808225eb000690805408012df022548801808000d301dc888020089e18000c080009702f68080246f9bd8001601a25c003e05c750002808000a7080059302f041005a09e4b4006c05f49c00540351540036750660007a92f75c0058,
  0x95f8b0003008006f700fdb080200814aef0032b0803609fae4002208009ad17844080da412a6c00b80f1014009e220d60003c0808a35001c58804e080393d04946c8064080335b00b07c82b462800c0052128f280030080017502bc68806c08005fb02bd4080140800d87002eb88016080121d000e7c808008008bf09c4dc802a0b4908000c0ddb00003c08001e789261880402a38b800d8090180300004883800800493003868801c08064670065a0800c0800edb2a07388098080dfb7000e98801008001f708001fd05b039001433d3f0002a08197cf00085c800a08089ef00025880980800061082fd8805a128d0400e431180c008e0800859a5ed6080ba0800cf700519c80aa8e7de80018823d38003cdb5410001e0806d0d01a36c807eb8d428002408412db0005b0804c0453a800301c1e380056134524002808000b530eafc80060d0e30005a080043f008994804a,
  0x4f844001c0800419004cec80b408046d3000894805608007f700d7e080361d6fa4002401a74c0030d3ea0400600800c4100b8ac800c0c0544003603ea2800102ff9b800180800139019c68800608000d30800647015235008a2209080042080fdc9003a448018b77374000e0800e09001d98801cc6129000500801a4d14929080340b73d8001e080236b0f7c14801408027af0043f480d80946ac013c0e0a54012233f0f8000a1fc974003c9fd01400540809da500132c85660822a890000c880220196d400146835b400220801bd70037f8801e0800e3b268f5c80140c1e201000004805a08c8f0000a08008dd0136d4807e100000b60d0208080080049daaab60800a081672f000144802408004ff32322c806e12b54800040f28e000426a18bc0002c30028008408122d50001f08030080028d46519081180825d350003c081d04c44e00208,
  0x80227f002930801608003370ce97c801208013d513aac080420804bf7004c5c807a3c84580004080096b24a8c0801808000e301965080420335640024022d940050076d2c04b09fe78c02700800199133c8480100801511002a6c801e080004f03d518800c0801537020610805a087914b000024803e590cc0001c0811fc9000318803c080006103fe70800c08107a10043c8803008001c10ff19880600816c99000a688048080abbb008598800c032790001e08007557dfcdc8102031830002c0800bb701a9a88006080006b08000a307781d00c0476474005822f77c001803b88c001a081278b0001b8803a080048101616480200803341002fe480720804de101de60806c4b6778017461642000043a4d18002a82797c00fe1d2d0803e408001153b30808030083f20039c030898001008080410001c8800c080594b001590805c0806bdb00bd08800c0937021000020808208016d315dd648038,
  0x804f810004ec807a0805e13000680801c080079d02c268808408057d300ef408020080024b08003c7017f01006a1000071614a5480680f110c002e080035f0b8b00811c083ec630002688010086efe30000788078baed4800200876e410000388012080782b0007e4805202ebf000120800679072e3480260801afb000d40802e0a6cec0030080d8d70025a48002080b2a9000380806408157190005b8806e080023b08008c3008b3d0006c56a700468080022d193d0080100800d8b00bee0825e080003baff2e480080811a9100036480460801c99074da880a40808fc90038c0806401d958003e532b7400648efdac005001e6ec001047af54003008e644002a28000059a1f408090080011b08004bd01bba1003808001d300fb90803c52677800b41c16f0001206e44400a6499aa0000663e19c00fe0800ae780c548803a0801997000c248038960f0400061dea18000a0800a131d12c48044080c29f000134801e,
  0x8009a903bdd8802a08f6ac0044a4368c003a1123f800540801b7f163cb08006081753d001a7c805a0dc050004841d960000c229b780054addc60001a0829f930001348082598308004408007ed2295a0801e03c1e400960e6ee8000615c074008201bf7800aea9deec03c208002c5080035502fee90094080d94300192082180be450029a0800133a8b6448006084530001c03e1a800322947240054080050355885c808808025970f6a5c802a0806ef3008688803c080006d080008b598e91005c080813b00380880480801d35134578802808029bf00244880086135e8001608a6840006080b7cb003570801808955f90000c0801804e33000f008003a905dc3080020eaac40012080031d0293c880a2d9473406e2081cc51001b00803c6ccc1800020800c31036794801032df0c000c2255340038ce22d4002a080e0e3000398800a,
  0x3c0494003008089db0002e480045bf38c001a0800f2907fd788040c33f1800620805e9f0007cc806a123b7000f2080170900ab0481de0800071036ff0822a14956c003008033c102cc54804e03cb8000ac080090753c118803e29847402140802263005634817a0801807000ab080b617149c005e1dbf98002a0824d610005dc800808038ff0070ac802208001cd0141c0801a0800a9300773c804801fa54002a0804109000718802a09514c0004080329900255c801a9c2d28004611c4240044080061f014d94801603da2800360809b3500188481443e5f14030208b19cb00002080060802051019acc84f008008c3001ecc801a54bec00036080022d0800443012af5002a080051700dd0080060803e7700053c80e8080098f00d4c48062080a423004420801e959d7c008a0807e6100d1f080100800281b0b0b0804a069f2c000a6a216800480198480012080021d0c642c8036,
  0x32358000e173e4c0010074f4c00061d232000c80f0470004208007c901186480f419a5d401b808012df1ca08c809a08010f3000e408192080ff070004ec82248220a400d608007c3009c78802608b6c17000014800c08000ad088a1480580800049080011b172c4500e6019bb8003ca13bf00084b7a07800ac62ed7000da080c7ff000b14801e0801d5d018f80802e0804a1d00066c80780353c40002091441b000050800a0800d2d027bdc8002936ab8000ab3786400480a7223100000c800e0807fcd000548802a08003051ff7848124080b1f500039c84d406f45c0282051bd0003208009c726398c8004080009d080018504479d000e59013801260d175c000c07c70c002201fe6000180db45001500809d31001e30800c0802b5500d27880440c66d0001e0800f25015224802e01c938006e08003df00dbbc80065e7450004e080089f002b6c8018,
  0x829ba900018c8014081762f00214c81600800bc3054f848252080020900d230808c5cdf98002a08003e516c3948018085525b0000a4803c0801ff3005eb48006031b5000040dcf080024080004f098940801807e210001808001b70ab660803e080047f00f104801e08001eb2d5e8880a037f1b8008a0802b31020844807808008270b38d4825a081631b0001908198d7ef00015a0b60dc000e081f2bf0000d0800402bd8800200748b800288ba38800c2080016f0330ec80ae08082bd003118815c080005305b40082025d3ec4010a0814d79000118800a0802b4f07e57c803208001b708001f3017891002808015252a40e08002080ca930006d480fa2a6eb8000c080010d080036d02679100bc0281f8017208659ef0000cc808c01f5d400460800db7082dd0800208026ef0006ac802e0802cdb000870803008001750511508054080076108803880b6080df73002374804e08910e7000020800a02114400980fe264009a,
  0x80078b008f10801ed2662402cc08007790367e4803a0802cb700fe5880f2087f0d900009481d20804b3100b7c0800280b5bc000a0804cf101b7c880300801a870e73d88152d7732c01ce080170f18da0880180366380018083336b00008880040840bbf000060801e068bd400262c1cf800580803209001c6880320828bbf0001248024223bec002208001d306f9d8800e08009a9017954806a148d880006081027100081c801209b8bf7000018803c080092f076e60800831fab000760baa7402d6080160f01ced8834408000e57b16f0801e12cf1400185c46dc00120800185024ca0800a02424c003c019c14001208017b307c290801808018d90018c080180800f431dcbb0810e0808423001b9c8002080039725b4d08036080927500034c806a0800161702ab0805a08aee7b00003c8020091aa40066080357d013690803c7fc34800b4080202d02f9f0837615651c01520801e4f017c808022,
  0x8000e9034fe0800c08057ef003be880120d752c0008080a74d00017c80cac57e4001740a5a6802a8082c1c7000a188310084e23500013880060845ac00060800f170f13b0801208001b101374c801808002a5478d4c803c8e7c4c00440800a750037dc801c080927d000f848014032a34000a01ac5800060800443090bc48012080dfd5002b388008225b78001e0545ec00540c9e1790000048076134ad8001aba599c0088463f7401280ddb9400460802c8707e1f8808a080099b00363c8020080abf500058c80660803a31001028802e15627c004a0803bb90020988150080cd9f00050880360803d1b001d1482040f4d9c01ba1dfc40004e05172c00020804a03000460803c03ccf80040081be800b40801bef0177c080ae08226b70000cc801e0597a800320801d210017b480cc080059f09548c801607ab8000aa080a22f00a79c800a08227110002e88144,
  0x804dd7022760801608016eb07f74c811a0872b590000c0827e06f7fc0078080cbc3001c0c8018080089b11116c800a08001b10199508030113bb0002608053db020cec8036080f95f000da8816e0548e4001e080649f0038e083b40201280004031770000c110928000e1c55b40054215a140064080a9df0044948012080446500322880d208005c913a394805a149b50003e08000fb0fc6648010080006d034f2c801e7c9ab800c0080c15b009ee8804a080051501467482f2080031304fe008018080228704fa708002419af400125f78680052080e7dd000c3c81a0151ef4001c5078ac000606a98000680879d0025e08003f1027f5c801006eab4001808003a901d8d4807e080166d253c08800c080125f02361080f208217f90000d480181a8784002208019c7002ef8814c08000bf0284e08096042a0c004c0801a0302d4ec804439ae64008408079ff004b8c8016,
  0x57e34000080c6490006655f9b400b203c180001a4a387c0018082bbdf0004b480ee080008b115440807202c33400960805c0f0166b08086116fcc0168080065b1234e480be08079b100091883a20801459000bac821608b2a83000018801e08392890004bc8008082351300008c810e2b1600001e080033b21a124801608008a5001c38806208028d90205e4801809e834001e0fe938005808359ed000048800c080051102496080561113f4001206fb50000408023510045a880e40800b5d04830080020807e73006fbc801e2ab240008e3f24fc002608012b50125f88010080043f11f3e88320080170900252880f608000615aca84800ab9cb68000e08b8d4004c08023030042e4808a080305b00093081320b0a3c001ac91c280040613188001a080a3550010b480462a289800383e85c8007008002877058e880201b0ef80018155e58003c,
  0x88b3c4019614e6e0012805a6d000b20801b4f0e26a480787065e4006008010c9205ee480c0836e2c028a080018d02433880b4081c6c700028081a8080062f48d590808a81c8340050ad95dc006c02056c0094080006b3a34048014080160700757c801e1dbda8002208056d5003f9c801a08117f700016080100c22800024218dd80002080b22d000214801e0807f4300116880240800295091ab0802221f5f4001208923801385ebdf8005019b808018c080016f080055700ade1006a086a0ab0000248008083ec9300009480280696b4004208073930002b880c808054710004b8808e0806e1500b16c835c9556b403f0053164002208005fb004da08012080009d14a12c801437f03c0052050f10000210d3cc003016fa5c0010080296f0a059c811c08766a500002c810c3fdc5c004e080d9b5000a80800208056b1000d8480480221cc0016,
  0x80f18d0003b8804208036b9043ae4800a7414e000120802ce103ae54804208035bf0089b880060818bad0000b4805c03510400820888429000030803e0ac154001c095af2b00000c802414fb44009c15861c00300803571007a048026080003dd817b0801c4037b8011407aaf000083c9620003a22f95c0008054364002a0691180072a917d404380800f5b017dac81aa108ce001685a8930006c08001e70c93e88036081af4001ecbbcf0003a0e381400480801b73200a84807a09fcabf0000088012088f8400160808acd003528807e2178fc001208da65f00004880480803833006108807808000e508001150165a900200845c8001c08032d1000e10808402fa48000208018ad002e6480587483a400a8092432b00003c80180801cf903054c804e0800a61085fc8806e6ee924000a05116800061c2684000c0800dfd004e0c805c,
  0x80259f0030188018887fb80224080064100a1e080823e664c01e80804919019bec80420805399004598801e08014d50013cc8004128634006e24a3e8005203c65400660801dd70666d88050d8d5c8002a0801d7d0008a48060d7c95400220802b3d000d808072275cdc0006080a97f0008d08024575d78004a039a9c001e6964b80238080098900580880d270df1c02fa08005292372d080d8080013701e3c081c21a958c005c0799e4005aa60cf00024080386f05daa8800a8d76a4000e08c58800060800f430023cc802a08acb830000288004078bd0001a080f27700015480162f9cd0000808001af01dd8080e411ec2800485168c800d2080463d00044c83341f2cb4001808082150006fc803c0802c39039624801a0801bbf003ac080a2102014004c0804ad500bf34828a023030007e080724300294480220bec5000ec,
  0x80c49d0003d881280271b8007203469400540803d8500e08c80661d42c0001e97d32400460801b83002208803205455c018601c358001e06319c000608001670107c0800a0295a4004e08006850108908042080866300053480b4ccea9c00180801bef001fd480601073340464080fb0f0019ac801004989c00d27c8ca800c60800bb90a2e1c8026080d9eb0001908018080335f00e9608010080005303b100805008013d5000be080907efdc001b47582080296283784000c080164f0013e48006073b680004085380001a09e064300001480461593c0000e080026b08923c80580800a8bb3f9c480420801aff0ba3f0801a82d7740006110e90003408022030008288152195104034808024dd00094c80b2082bc790008d0803c32f1a800360803cdd002b4480840800da300374480060224e800129d140c0006080247f0236888018,
  0x1ac28c00ae0637c8004ed31ed4003808028c1001abc803404ac0400c03df134004e3b8a58010229fc9400a208000b5074a90800e0802fd1000854806004b5b400120802f8100967080469f282c0050080032b01a8e48088080021d080026500b55d0008d0c33c005208100b1000180805634042c0130c7a45401e808a56c001c06390c00e41b4e6c034402a524010e08010e7001a00803608017410d9d9c8096022a780010080020b00bef88042bd773400cc0801f1b094044801e03357000180800c0718a2c0801a08b62d500001c801825c6c4000408001c986046c801a080008b020ce080040f2fe8002022e698007c080f6eb001920802c601568002408000c54399c080b40801d9f00140880165a7134014a08004630c02888186080259d009ccc82420812ed1000298807e0802597003a24807233a378005208002dd35316c804e,
  0x80061129db7880586f5e380002080338306575c827008a61cf00001c8054088047700001c800c560554002a08017d502df80803c1b1ac8001c4184d000a80229800042082a70f0003b4807e080003d12b100803608439030001ec8042d68b700078b81be00626478dd4001c513c0c001408025730042bc801208009c704db70800a192b34002c080028d080033b01181d000608023ef07aeb8801c080289f0284a0809008024d70727808042080042501a544800608003cb02bfb0803608013450514a480020802b9700758080ac0812a730007c880243aa6a0001e08178f1000114802c08000fb0eadcc80a00829a4018201e5d8000a08176b90012e4808c0800869016504802e08000ad0b718080500800a5703a2e080ba082767f00008c80dc080011900d50c80aa051d60001208004fd0c91ac84b6080205f001370806408023dd001cf880141fc96000781acbd00022062874002477a8640060,
  0xc16ea8001a03ada4003a032880002a06ea3c0026081b09d0004a0805e081a1b900033c80f208045bb0007c0800a21e7cc0006063060000c080194914c3e880260807ba10058ac8018131534003a08003550b1498802405cd30000e8ed3ec000c7cfc240010080015b09f7a4800e04b92000400b6d60002a12465c001801a21400080361fc0012,
]

theorem S0 : RSFrame.seg 52065147000000 52065147997720 0x410400104110500154140555500045554510115514515104541555515154455555514515545514145515555545544515514551514555145555554554514555555514515555555555555555554555155555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065146991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52065147000000 52065148000000 52065147997720 0x410400104110500154140555500045554510115514515104541555515154455555514515545514145515555545544515514551514555145555554554514555555514515555555555555555554555155555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065147 * 1000000 ≤ n → n < 52065148 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065147000000 52065146991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065147 <= b) (hhi : b < 52065148) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065147 52065148 RSData.cov b hb hlo hhi
