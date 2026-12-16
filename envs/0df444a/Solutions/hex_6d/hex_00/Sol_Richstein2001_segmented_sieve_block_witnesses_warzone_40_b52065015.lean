-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065015
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:44.926797+00:00
-- url     : https://prove2.me/submissions/bdc0967a-faba-4830-8bd8-8ac72c446bfc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065015. Every even n in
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
  0x5c86c0046023cb8008608002cf5ccd148004bae07c00020805281001b10807802b2e000c4080072700aed8803008091f90007c8803808343f3000368801e064c640024080009d080020902b19d000a07e8100030080bbed00021080360800043210e04803ec49b08002e0875ba500003c800e06e0b0000608012b5056d74801806612400ee0813447000ee882582c3598015201b5e4048a14c3d000600800a3900441080660945fc0026610088004005d1680008080207d000f28801c08091db000270805a08bc2c9000084803e0800a61062a20801e056c5c00301ddf8c001e080ffa70021b880220800ed51b0e1c80020800823077fc0800608000e301381c800401e8c40006080013d1e2ee0803c08015f70039a8800e081a219000734804c0e3c4c000208349eb0004d08006a1323c001608111e9000348801e05355c00180eaf3c00748c14dc1636,
  0x7381000fa0c1c74000e081a1a90001c080101bf5a0001827d650006642f5dc00242551d401260800287039bd08014080127104e9c8803c0805d4f0143f0802e28952400da0816439000760807c080089b029f88800c1a0cd0005a02517c00620802ab908b83882eca71c0000aa0800cb900238c80b471931400a2077800028208005d132c84c801c080179f04896c80060800ffb001d2880846d2f900062ae91540036cfda80002a89c4f4000ac70f68004a1eefbc005a08d850011e08040a3000f0c802408343c000c0801ff3011c04800208008c300d630805e08d7ec1000024800c0804c4b001f2c8036240b7000385ecb80003a0676bc007e08000ef0871b08072033e4c039808012411f544c80540800f0d004784801e08077710063f8848608003130f742c805482dd14006a05b1d0000c05e6680002,
  0x4898d00372080026b006b1c82de1ddfb000100804799020490808c3c8ae8002a1aeb34001ec9ab6800101f0a28007e0216cc00260803ff1000400801c080195b011328805c0ba530007682152c000c080f8c900330c80140802ec10004dc8012080276b000640802a08001f300babc803062b3e40046080004308001cd0c9181005a0821475000384800c0802f4d019c14807a0523c0003625f0c400100806ffd00051c81860801ef7030d0882340801da707bb40802c080092b7f2ea8800a0800c7314da2c8056081700b0006c8802802a7f800322111fc005e09f880b000018819a086255100005c820e0806db1000738826c08000c50301d0801871f720003a048d8c001808001190e295c80120566880002080429d011674806c06152c000a05eff8000212da84009408000c5080033d034f75004e080087100276080480805989009750809807532000ba080e02d00328c822e,
  0xe480c00600be6c401b472f45c031e080038b01daa8800c2785800078080017f50799080202a72d0002e20b5b4001a083dbc500004080060800ddb03424c801e097050d0000288016064ecc001a08182e1001d688022080366b005bbc8026aba478000c08001af033f708006abf4cc003404bd5c00500935440018088d56500005c80d6080022301908080420807c6700cdd4806e0801a7d026da080a0111c6001a008000c108001333aade100b41a5dd801540800b29207ab084ee08013d9009a84811a08023a705be808018035c90000a7120d40038083f7ab00007c8012247648001004c4b8000c080004908001a547e7d1005020adf0003420bf080042080059504551c80420804261007fe0801e85269c004a0279b0004023c3d000aa67391c00b2082306b000078800e94507c00460369900024080271700697880300808a790009a8821c,
  0x803ed7001950806c573ee8005c080d77b000be081740804c610003b884e4066e100008124be0004682d2bc00020809a0f000a70804227264400280dd34c006c08095bd000234803c0566340096370d40002a087215d00012c801208008051f9d288014024ca000fa482f040084080163d01aacc8036819528003808050ef015d8880181aefa8005408880fd000070800c0801d3f165c388066092904700004480a60809b2f000540816252b48c000208e41ff000058801831e3980070080e4470036d8816a08005270035ec80286a242c0138080024b10c3ec814a4cee4001980354f00138080917b010f208074080236b00764880180b3901f00000880180818e21001c18800c080013d591640801e0805f2700148c80640304bc005013caa40046080018500b8b080660807f63011e74806631651800062d210c0068080127326b7b4804208001f30800223009039004e,
  0xb67380052080013d07d4e4801e027a9800120490d4000808040b1001f1c8046080118d000d3880360800761c95f4c801e0801529055fb080488c6ac000800802b33072340801c08104bf001f68806608002a5018d8c8006ac99b000206fe230000c08010bb1298a88058080480b0064c88030081db79000138805005b898000408000590bdea0801e0800ce58ec9bc801a041110006a08001df41658c8068110f0c000a2475a8002a0455c4004e08004b107da188042080575f00204c80f0082e9b50005c484b808005b3bd6e0c8232080e5450003908068023980002e082c50900024c805401992c003c20103c0002b45f0001380800d87045fd080f608009ef0041fc8046aaf0e8000c99c00000440fc658000a24882c001808006c508007790027cd001434feec009c73664c00b40817fdd0004fc80f4550d7c00505533e4000a08a719b0000308030,
  0x79cbd8000e08179f500100c804602691000080800209959380825612143401b202473000220867a2100009c80960800a61002400804a08000b5080042d01c025017e080006b08006c502db7101440806ca100bbc883ba0bba04002007f3f40006080023b7e89488016367a1c00081d06b40016080dfab007a4080240312d8000208039b300cddc803a0bf10000ec01ca6800720825441000484819cd172340002080009d080035b03155900e2080ba07008c1c800e08010f10030c8801c08002090f753080844341780026080082730ab4c8018ce0d1c007886525c004e0800c910188e0800cca7e8800b40800295009ee082884b1750039008000e90341508040025410001808056e7016380800c40e978001e08000fb08002ab02bbb500060806dcf00186080c608006a17b92348126100017f0660188062080d2c007203362000ba52808c00520838f4d0005b8808408019cf19a5808074,
  0x324b00046669b1c0054080188f038154801a746fa8000a047c34026c080085f9323bc80780cd42401a40800b2901a0cc83340592a4003e08007bb004be080280804efb02415080560883d11000034800a080112715459080ec0800c5f001868812c027b600022080031324ca44802c1a182c00104f179c009808040bd0014b4802216f770002608ecd4d00001c809c1b820c0028abfec40036d422f0008a029cac006608003a170e69080060808105012bf4801802b1f400660802683104ce8803807c2b8001808003550467d880540800bcf0017008088080b8b70016b0800808002ab12ffa082a40800a1f00f288821c084276700006082e415540802020965340080039404001e080013d00c1e8800a4e80f4002008004e1003334802408b9dd10000a4802e0800125080047f01c0e1006c08006f10844f88032048dcc003a2d6270003001e030000c,
  0x8001c10c85ac806c08003010735a480b208033cb00ead883b6080e7610001cc84d80800da300765c8008680a7c000a0803455007d888018cfe418000603d854000e0882a000064811cc000a080b041000240800c0801a2f0029b88032081df750001cc803a085736d000150801a0800265976024801e04ade0006404ea380096092a84300000c801405b7b400246962d40004080546d006bdc816e025ff800320800851005a648012d76d70000c0800e17006e78802a08713110000c4807008012b944e07482d81cd8040352080235100ce70823a080545f0013bc80200579ac000a08002952800988092184bec002830393c00300844ce90002ac800c06813c00680812a4f001b4c801808e04d100005c80782025d40016c422a0000808077a7004e108024083ffdf00038880d60800c9500fabc802a0870f550000788078080be150001688032080031300c63480585ee984007a,
  0x801279187cc0802801fb300018080ac4f0006c0806e5af58402ca382e500040080014b33ef10802a081c837000edc801ad72aa800300800da30018088052080004f0b915480260802cb7001268800a0800511035f948042080016703a5608038038950015c0853cc5000038807e080028302f1ec800a08122d1000468809c0804333000a508014145e8800163113c4003ca74b7c000cd74d74002c63f604001601b0a800201f2bc80048062d88010c0a506001920808fef004a7c85ea08bd29b0000688054b430800034082a089000c18803617e3a4000e027890004202fc440066080ec0b00064080187ba190000408c598002c3f52d0004808000c10ba1a0800621f304005e08992800120807957000bdc80c8080062b49255c802a0c5f50006a080072700ee5c80080800f7f011bdc80109b528400120a3c98007a,
  0x800745056f4081108bfbe0001608013af001404800e085074f0003b8800c080064d067ac0802a1b9c4c009c0806cb30007c4802a08017bf001ea0802ababc6c003a17ca78010e080f409002f1c80b40250bc0134038c6c018608a97f3000020823a0806bbd0060c482f20803023050fe880420804adb0325a4804a082d50003c0800d85001768807003f4980042026c64004a085c7250001c080042030b8001e0800cbb00a32c80420218e800440bf290001c0815edb000348801e08004eb02619c800e033160000a3b564400e6b0300000a00663c00120080060d0d57808008080032b04303080120b011400160817d0d0001e0805a041064006e0800c9d001c7080301d251000cc0807f8d00122881ec0800eef40ba4080ea403ad4038808028810012cc808c03e3fc004605be180026080045d3d0edc803a080606b000eb8800c3f4da00050,
  0x801d89010284801e0807741000a5080205e3f70013e08ef9bf0000148058083ae110000e4805608008270029d88450080035f0116c8809a08007cf00438c807e064608007415b1a0011e080092b001c5c80140c6f34008a08016c316e59880160800305004bb4800c080112700836480020819b170003a0803a08000d3784f5c80240855c4500024c8060083b2c3000264804e9f1b48021e08006a3017cfc80720286a800283f63d8003202ec9c0022080cbd7000f90802605e13c00223d03e00030023880001201f7ac004408001b10084648036193cb8002a08003ad007d6c801c16b6fc007e2e722000480801a89000e10817c0803b7b0007a8856296b0c401622af870001e867024008a08000d301338080120800b1502d4d4800c0497dc004e080259f0d1478803e45c3c400a202dbc800280800c95008f58800203a1fc005a08043cf004ee08010,
  0x800c73004e58800605672c001cc5370c000808011e700f2bc8084266b9c01060802b4f00e0d08266080095500310c804c2bc6ec02100800071080011b03cabd00c6080001d0e9ca0803c0800949017c2880140803fcd04f1008054178168000a0864b7900015c80140ea70c009c9565b40072080003d218800803aaaea34005a08000a7034ae880300805d67010608804403eb3000e208032f300644480a41db11400a608003130114a8808c07a780011818fe10005608e5cfd00001480a20803a1f0016a082dc54b0d8027c08831eb000050801e0811fa5000e7480162fe5780012080082300279c800808560e30000448022080004903993080480890bdd0000c0809c05f4d800c0080067f225708801a0809ef5001ebc800a08028bd03114080840a0848011646a8c4009008058c70003a4800a0af038002a0d06bc00fe080696b001f2880400a4f580024080038bb2b3c0802a,
  0x80226700090c8038a833ec005802235c00560234e8018a0b06340060080044f138b1c800e186d58003608079690002cc80e4080032b6b55bc800404e5f400540b813400ea08001a5080082900a80100120bc8a400620803c9700222882200800373835fc8814094764802d008023ef0013288076023514001ea7517000261cddbc00240807721001bec800a081ffa50001f8801452ebc000f4080035b005cb8801a39d34c0022080005305eda080b008038d501df008076b8050c007eb711b800b6080130701bc4c80ac08000b301422c802007edfc002e7cacb800144742300004080024102a01880a80800dd33d39c8807a02b8ec01d2080028301536081e031e2a00080046420005e0800259006a148030092c69b00003c80180801163001944813a0800233049820802a065fcc000c087a1f100004c80a008014e300141c829c08f3d5d0000148012,
  0x270c340082080015100da88804a0801d5d1be594803a0298b000303262b0003608001c1080023303a5e501040e4a9c000608064f100097080f008004cf005ed08270096c38b00001084240802c77000c488012080397d0008ac80320a7e4000040442380026459d3c003a08001a506e7a8801e17ed64001e081f6f9000f00800e082775b0000ec801c8536740032080007f070c7880340800959002160805601ec1c0078221bcc002208000e38c4c0080380885631000050804608027af0339b4805a0800a93a162b080620800f5900361c804c0834f8d0003e48026080a43b0004a88028080599f01735882d80838bab0001b88028077628000e08022db00380c804635d6f0000e206014001e08021850013b8801008081b3004d2880240800125031a10803c05ee4800140d48f0004889d740011a0fadbc02f43bc50401ec0800fd901153480820800823217d588026080262901c0348004,
  0x800f4f0137cc8034080329f02ecec802401e72c009006a7dc000208006d300d4e080a6080547100e5ec801292a030003809728000a8d3beb0011408142190007e880fc04ef70000a4fb65400181f937400360800e3b08706080200826b9900032082623a2294012e0d6900013c89b3c802120801b7304bb84813c145ddc0030081a95d000354801208002391fcae88002080009d018d8480104145dc00963364c8001a0802d1d0074b48010080005908000831c62cd0062081b09d00010082200897c0007a08151550003c4801008025270039e48020056ffc001608008f5028740802c0883e6f000158804c080006109333080380515e000a008028130049208356086222500022c810c080228700216c80025e0f5800100834f2d000078803208003f10269e480040d28dc0050080263b000c64809601aa8000be0800ad901e9e48038080bd350003d480460265980026,
  0x51ac4005e08022db018dc8805c68047000fa08082f900030c822e2510a0009c080dbb90002e880780805585005928801a0efbdc0022080a1fb000c00800805df1000a20c2f703000004806a080299b004308821008008bf002208832a080067f5f2c448006089a51100001880260bdde09000004802a0814e8b000358800405b83000f20852399000064804608019a30056408002737f14004e080036d6e4a60801836f8b0002e05e254001408006c5902e64804009e394006008006d3099714800e7006f0001817a9a000660800047050adc80cc01b31c01a404c76c004609a7e8001e082cc05000054800e08000c5a11650830608028750027dc83d2098c60001c0800f0b00637880560764740042c682e800220d31c40006080019104dc88801e080a3d5007e54801808009eb4c833c801219b19800440b06300058080011b6745208048170d90006e,
  0xc96cc0060081320500018c805008005090122cc80240804643016f6480100800c5f004ac480f8b5a6fc027002f43400120801a3f0396e881d40807dcb000290800a080151f00b45480240804bf70011348054080720700084c800c05283c000e01ac38004c08007b50afaa08134080fa3f003418818033c4780318022f28001c0e5950003e03da44001c080078d00591c8012355f98006201cbd400280a9972500000c800c0803d330031ec804e0821fbf000b70803c08001e71d69288048c167b800540800125037bc080f6589fbc00e409a674002002cefc004e08005272c10d080220801a7b01ff44805608005bf3976c08040100001108000ad1655410044080010f0800425019119002a08001cf0800241024ba5010c080048104c98c82c602684001d808a7329000030812008000b30168f0802001f4300052a81d4c00960800061080032b0f8041001a080010100eca48012899918001e01dbcc0024,
  0x851ce9000054803883f0a4001e71d15800640548d000960805f95001be480020e3cc0000a0823140012844d88001e080082702e7ac804408004450084ec8018044654001225d4b0004e0f97e40066080017f027da8805a0801a2f0e333c800c080d8cd000a6c800c0822ecd000944803c0803ee7001b34809028a06c001608099950001e0800e081bfef0013ac806c080002591d62c801e0806809017f30801208251e700080c8154023e740018086aa750000cc800e0822b67000098805408003a1044c3080424ee39c000c080026501a144808a0800185058dc0806008003d100748081120c20ac005401f74c0026081f1ff0005788070060eb800920804c73000bd480c08587fc01540801f0d00c594809e080bfa1006b00805e087ccb10001448032080ed550009a0802a08135590000c48028b2ee1c038cb01e6c00dc08009d9003f6c81020800167080062b01a65900020c9b8c0028,
  0x8001b70551b8802680b87401680800e5d14758c80361c21d00052172c74006c03b424006008004ff00f11481b2084f0eb0000d080e208004bd00336c800c08026c90007bc800807756c00400801727162474800c1d877c004207f7880096084098100003c802c5bbf04004608000950a51c8806c080015d13a82080140cc788003c0802221102640804e08017b306adec8112080004f080031319ff81033008006fb4e516080f05a4740004e394494005c65500400180b9e03f000004802403cc4400120800035080007f180431000c020d28008a5cc314004603caf80156080076145db0c807a1b9b48000c0903e0005a08023d5003b448012080029500f818808a0801bc500742c803a081cd41000480802a08000717e2d548116080118d026e00806a0803bc300147c81942491ac001804904c008208007cd28011080d8080a5a700336080720800f2500107481aaaa89380402,
  0xa27ec000c0829e9f00072c804e08394330000f0807808009c7104280802a0234cc0014080472301a1dc80600800265364b048034592a7c002a05e188001a84fdf400480a0b7c00168bbdf8002a081f2cb000264805030c61400120c7a80005808003b9028b9083b00894c630000b0806c07cca8001008015f7002e988036273354004802076c00540800e4b0164ac8036080214f0722e88044080048bac21a0800a4d0a6c0188a74db400580801e2b04a9ac8072bf2338003885329801ba08003a9142ee480d80806b050056ac801e0b96e8007e84c384001a081213f0000c8802aab1f2400827993b0002008004c70aacf0801c0a7bc8001a080f871001744806487c8c4003e08000e908007c90127a1002a08a91210000d480460805903019e00817008000590704e081240803637062e3881ca04e7dc01e00262dc002a0800b1100aa30801c,
  0x4f8d0005e0800061087a448014088fff30000a4801e07b670000a0816efd0002c4804a03ad48021408010852338e080bc0412b800dc0800a6f06d230809810000531070c0801808006a10087d080223881c4011a08109e7000168802a082cc9b00093c817cbf276c004c03f294000208016db0081108018032300024c1cb2c80168a3287801020829cc30001f480040816f69001524804208017c92ad758800e080896300195480b8080ed65000ad4801e0808261001bc0808c080834d000868805eb6e44c002a0802d07020898804e08026f500081c8078080007f03b1fc80440800e7d01d614803602b7180004080055d00c8d0800c0859381000078804e200c7c00f208003b3067598801c08000471ce8408126099f75700000c8026080cdbb00048885fa216b8c000a056d60005a315d44000e665bf0004e08020c501b68c803c03c70c004605d150007a080823100c9bc804c,
  0x2e74c00240949ecd00000c807e08004bd32c5e08168080089f049e908218080de0037c080013701c968809c3c1e30000e49a10400823aa7300014d563380024083e1b5000560800a1359cc0018080a49b008ab4802a0363d8002c02a4d000461577c4006608024a10d8f18801401c57000120800eb10035448042a83a7800820861fbd000054802605630800a2120f1c002417cc4400acd81b9c014c0800b112dab1c813c0802593005ba481080956a4500002483fc0f7344006e08038c900fce08042b383dc003a08038d501a0288014080065b114580802a081f6eb0001048018448c0400365aed50013608002394e96548096080016f688ae880180801d87004ae8804408002ab2ee640804e0803e1d051164801ec99128005a08553cd0000a480220800c3108d6f080380800be903c400809008174ef0009e080be2dc8c403260810a410015c88084,
  0x94644000808006a300437c803a049908002c097b6330000208006080a9fd00a294800a080025f0c28808032080919d0033f4801e08002bd4692e0803c08106010052a88022080040f026c4c801a32f23000040826b750000a880140879400036080348101e4cc8034080002b0a323c800c080a3550002dc8012a4b050003c097d88000c0ef3a0000259323c006c082fc4001e0804c55021938806c4c0a90001808083b1008e00800408012af002808802a0800125060e64808008f6b4000a07cf50006e0803e29003ff4800a080047f01026080fc080116f0615a8815e08035dd0033a4821002e88c01da0800107a5554881983c0578007802f5a800ae08003f51dac1c8198619b7400280218ac000c08002839230f480c20811a73004b80801626d57c00120800f0d2ea79080a202bd04001e08000b55f4510800e0bbef55000004803c080298f00068c800a0d13e80012,
  0x8236ad0000f8808a081626b000374804e3aa908010c080030508007f700603102e40808495000d78801008001c9011fb8802c15dcf000b40804d810006e880160800b931ea97480140dd4dc002a08004c7011f60814808002334989f0823a080cf7d00189c81380805381003e6480240265bc001a0cb9f000460800377d131548050037574001209aea0b000020801001cf8000061aefec0014060dfc00420aa2a8006c0a46ae700001082a44968780086080040f0084048066080033d5e26d0821405bae8007a0827ad5000674805e9a69c8000608012b31feb1c80124363f8000808000a308001c918b75900300800d0f503eb88016bd3e04002c02d05c000a374ac0001a2594b40030080380500b38480100806a8d001bb480b00806179026e94803c04c4b4000a0801c99005820803c080127900124880200804be300fb08801208d2097000014850e08031670047588056180000d23d9bc8400,
  0x15334c000483e224002c1768ac002e147a500276a9f62c008c69e1ac007806082c000c05242c000a080041b0494d0801e27c0cc005a0802597008e80800e01f9ac009a52c710005408582490001388062081cc330004248004c1458c005608004a35e38508078080024bb2ade0800c080006541420880fc081025900437081da06fe0c00520800083258ac8805a04a48401e2027f40000c2944b8007e08231bf00076c804005ed4c00bc05f9a403b4080044f0253b4800408074390011ac80865fb41800100237d800600831a8000c0802795009b40804808022a3016bf080c602d2ac001a08016072a7450807014f55001221000355006bbc80ee07a4f0005a08438c100006c820a0800407046938804814b038001208049e700038480081add0400880800c1188c3d4800808491c0042080028d0065c08024,
  0x8293c3000230805a08099ad00d3cc80221eae18001a0801529000f64806402a774006eb7020002460801343276f74805a08220210004c08010080fd6700012080842ceea80030080292303ccd8802a08003a12c199c84be1b54e800120970c6f00002c800a05d630000c0800373009dc8802c0803c5b00e4408016116994001e2abfe8006c080085d04ae8080020801fbb00166c801c127404001e0803c5300ac38804808136fd0002588044080035b00c3d08040066b100012080002f29d1148018212784009008cfa69000054806e087324100002080160803ebd00846c802a052560004439f0f802c40809b590003b0806a02703c0050080095f0d4b1c8058082cfcf00015c80260800ae70046a08300080095901fe20838e080118d023d3c800c0801271000e4c80621091380052647274003c08002cf080080f0060cd0036bb0e60004408013810056c880120800f310cc394803a080030121be80801a,
  0x94fe4500001481fe0800c2f00dd6882c408d4d0017e02187c002cb9176400a608006fd0e5470800c08011ef003588803e60b18c0040080d9f100351c80600803a2700780c820c02bb4401740d0f84001608946bb000030802a04b81c001480824c0040080011b081d8c800cd0230c002609d3d000105b1f10001208013270eb23c805066e0bc020808008710380948098080010f02642c803008210850001e48094080440901a25c80360809145003b58810a0a119730000148012080008303c620814e0c674403fe08002870085a88010064758000c5dc99000428ea934012ca29d5c006008010f31d73fc801a0802fe70312408028080015b01d010803e087d72f000044804e08bfb7500002880580212e8000c08405ad0000f0805c01c3780030080094901e578803a081328f00063c8006080050300d9c88026075484001c080d40f00030c80620800f7f003f1081b0,
  0x80650b00b88481689e73ec03de37db28004c080c4c9000990800608019c705c91c80240904d40002080122b2a63f8804620c28c001e0819ff70001b0805c0808335003748802208019a900795c801a6407c00028080d8a1000270801e087680d000054802c0801d5d0023cc8004080048b2f5df4808a0ad340003611de7c00240812e2f0006cc802a080238f05b638802a080cac300302480300802519009dec8026080a27900e67880760820a110002c4817608003df003fe0801c08000ef14a618804a0b7a903000004801c0904440192b8786800381d6ca8006401ba8002940443b80086080484700040480120a60c5900000881540808c8f00138081e00801de10042c0801208005773c495c800c080062b312084803e080069d01fa9880401e4c08002cc76fd0002a20368c000abe8be800080800cb9007ee880a20ab9c4001008021b5011f1c800e0800647008a08800a08234b900006c8038,
  0x8005fb00f1a4803208114dd0001188028b2036800020bf7ec002a0800c835677c0808a764af4003c0807fc3001774801c0ed0e400363397b0001a083d7ef0003ac80121b2d680046100007f756a7480a24a1078003c080002912057082e814cd600036080045d017c4c802a08020c301ffe0829405917801740800c410056d0800808000611994c0805a0833fa1000064808e0804ee9001f5080741df458003c0ce990001808005fb1b6be08016040f14002c2cb37c009c08210b90005cc80120842bd7000080800c081d3510000e880a608000d33ab27c8036082650018c3733680032080015d067124801203d8d000064c2af400b47b554c00b45d976c00540803001007f4c806008001a500b6fc80064699c000520811d3b0001d480321720b800300806ac1003818802a08045a30003f48118080434f007e84801a09119a100002080040800ec30010088032,
  0x864bad000060801206cb4c006810cb2c008208039230177a88090080021d08004690187f9001e01dc64003808037a90013b480401282a4003ec076a00058690630004208226f1000e7c801a94d978005e07133400b4080128f001d7c800e66702800647279b000c208015670302bc804208008bf33c1e8804608139b5000c24800c110544003206eaa0007008001eb3c3d8080bc117538002201974c0086080121f003b088066080417700044c801221c69800160387fc009088cd34001e8a3b40008a080692f001a4c809ca26c0c00383b3a5c018603bf98066c0601a0005e088cfbf00006c80140b71ac001008000c7080010f2cb555000e0b4080001c080789700034880120811ef3000e64807e08011a70025388030080264b02161880ba081f159000e1c803e080044501c6d8801608007ed02d96c80027f6e380024080260f0c9220800a,
  0x80ac93001e54801a09fa580064079050000e08009770231d48046c0b9e800ce081456300392c804808a4c7100008c805e08123d300024080a4080016719b4d8868a2af04c00060802615003ff8800a08059d1004af4800c0687cc001405cbfc00820800649125e80802022174000585cb4d0002a01c02c003e08d3c9f000040803a08001150800209032de500d20947c190000188012724b9c00020e2580006438311800de13dde4006c69a704001a01ba1000400ee7d0000602f55c00140453ec005aa7804801f81741580226585d4402120801ae31d9f38824008077b300a28880ac080179b004290817c66aaa800400800137056fe8801274343c00420600f000064a406c00060803c8901e078801408019fd000eb0804e0807033017e3c8028177fcc00540803df300066c80f264a49800ae0800cfb031e2c823e,
  0x805dd30029f4802a0803a4b04fea8801a0808ddf009a1c802e0800269007b188014286b200010130ec000120aa8a4007208017b300e9b8800601f68c000e1fbd9000240800599005a088034080046905136080c60940440354080023302952c8108096b52d000024802c0c3c2c000608007457501588046080f9fd002bec806c08041650391bc800c080011500ec94807e0801e8f0819c080020523c4000c083d14001e080ab010008c8803608031ed0253c480040760bc0048038934008603fab8009c080092b00286082f2087da0b0000fc80140625b4000a09618000500a32e0002a051d9c00be080075703ca508206036f8c00cc1b389c022c08054410118d4800e4743280024027370001845f5800084029e180094551cd0003c080444b0004c880c60a5b7c005a0859e91000168802a11e5e400300c71dc000c,
  0x8005db01b90880a20801e0110ab9480360804f9101adb88036939e5c0018a8fbd4002408070910020d4802401afb4000a0801e89002988804e145c8c00067998600056082877500027480067a86b80034888a80003e08070bb0016f4801801f64c000c35fd2c002a080006d27bc188096061d540006080595d003670801841710000580803bc3009ab0802a1d4a74006e04a6e000340804bb3002ad8804e0af19400087045f40030081f5550011248016080048102b980800e110b64027c08000a701d3e480ccc8d52c02400b3344005408000890229c4801c0a3044001408026ad058784804c080258101df1c80360803a03001098804e23d35401d60800035047e00819e02942c000a94f230002401a4780066080028100708c8030acfa9400260800259ccc490806a4bd8b40072080045512a578806005b7580006,
  0x271b600020081d2850000a0818a0441cc029c08095ad00739c830008000c108002b30c94b5001608215f3000468800618cbac001421acfc000a0800aab00ba6080680800515010b70801608019ab00dc2c8014080001f0c93a4802e0800017080040f1627e1001232769c00b608000b5031e7080120bb054035440a4ac00a808046e500713c81ec0806d2700a58c802208075070005b8802401d970000c0800b8d0042a8806c95b320001e08004ff009bdc800e1b2ea8000408008dd0169808032080458f00174480109893ac00602320bc0048087980700005480f2080136728dc1880220800ddb0030cc802408002b3080051500624d0050077c2400600800dd30531ec80ca0805bb1014b98800c080136d39def0808601e1ac002e4d2338002c0800c9d001b50800a08378bf000324801a4093d8004c08002f9043350806c0e82a8003203d26400be02e39802dc07c56004e608878f9000024800e,
  0x803029000a68803c080107b24696080840801529019b18805a0800dcd02ebe4800c0801b4700087c80120a9998002c0801b3b010190802e08207fd000dd4802003edac008e3b4018003c080101f00462080a4082a725000c688064080092b0bac9080842ede9802760d2294008c080023b234fc480040fe6c40068046394010608006795ce86083ea2a1a4c0066080006d136ec080080e0b70000c0800e17003f5880900801d4100384880284108f8000e08012df008d5c801e4886b0002463764800060801e8f00176c803c08a78f10000948004a4679c000e08711550000e08030044980001215f2a400b8071ff4003e59689000061354fc002a819310003c08008e1083198806c07e2c000760802fed002694802c0801885013b74802a4b5a380046082dc1f00045c80aaac6e880028083cb80068650f9800420805bfd0003a48022,
  0x1feefc000408032f302193c80061cf608003c0800bc3036ff080121b6f9c00f6080299b0a3e60809201c2d40030080032910cdbc801016b9540048080079d0602ac803608001e70135c080440800c730133b8806604bf34003c986bcc02260803bff023d788222084741100003c8002483160008a08002a51a7214809a089e0803ded13dcc008c4b856c00220ed000002a0d8d7400020207f8000a0a2c0c009208319e10004908066083bedf00017c804e08005097fd458802a36e624002a2dcfa0002a0293a4001c08f88c001e2b22e800620862ac70000648058080ff4003e0829c7b0000c883be0800d690172ec800c0800f7f00191480440804f19005684809c081aa670013548010086a9c100003c800c08072f50018b480080807f3100097483ca042a6800260801fe104099c814a551948000c08064ab005c80800c01f0580088,
  0x74e9400006080443f0006a4804e30a858006a0803be10003b4801e08010af0bf95880140ce2a00006080b8c700067c801e08005d5008ae8800c103f00007e03185c0016426dc8005a08007c312852c803e04178800a608000b3054d14824e087c56d00004084c808005ad0800647005b11002a97d53400400801b7300123c801e08009eb01e2a0807eb4f054003808033790510f48180082a23b00048480d22841b0004006e3d0003e0802c590051a4804008012af05c9dc8006083c7010004388002a67abc002a02e3d00004665568001808010a3125388806ca8336000120f8bd4002a080002508000610651a9005408002dd17a0008038080003b7886b0800a080023b2204ac80e608094e10061d0811209e9b1d00000c82de08689410000d08258080368b06c3a0811493e918002e081497b0032dc800c0f82ec00de080363b009be880320a3c9400247896dc00220804e1d004fc8806e,
  0x8023330008b080120800f0b00760c804606dce00050080004303a700c17a57157c037e03ac300282080357d0079dc80280803979009c6c809c080509f038ff48048080f6370000fc801262403000080802a130684408016082298b000f3c80269efab800524bf30c005a0802a2f0199b080c80800eef0cdd2080f41b4de800124cc6bc0020072fbc0006962738000a041244004e056b680006100074003891d804001cb0c97c004808008270036248012024e10000e0b581c0030080009d08001e7026c8d00ac080c9af0008dc802a08010872125f880c6080050b004eb486f61649100078080033d02cca0808a335a24001a0a98cb7000008806a080328d00327c804e01f5480080080fe41000118800c080029510f85080664bb7f40072450fe000460800e7100ecac80060807957002358802608001f700da74807809c246d00001c801e0a1e68f0000108048,
  0x6b330006c081167d000308801c080031d00bd60807a08015f700188c802e0803d1b0045f080380800b5d011ba0804008082bd001aa080cc08182150004688026080079f00385480ae08005a700eea0802e0800ec30c10d480020286000214024d9801ac17888000c0594d0002ce99e31c003c08003b90157ec807e08003cb00aad080e630851c00e20800757024d2080320bf12c00460802e9703f9f08006080040f26daa4803e08003a90708e8802e7ce42c00020804c8d00075880165abed40026057670010813220000180802c9300ebd080340800dc70028c88054142140004208018c1160ddc818e080560f004a208234084259b000068802e01b7d4014a0800035080024113d2c9028e5e479c0048144bf40158080177700110c815408005d10318248006b8456800240800bfb5a1d10802c080006d234758801e0807825011c44807e091be0000c08293ef0000b8803a10e30c0002,
  0x544f8001ecdab44000201ee38001811e1180022080177b001b848038080024105660c8168083156700032c801008e555f00003c805c09047c03b4082dd3f00006481e408003f100ed3c80d8080041b096834812020ed340036080011500e340800603a3bc009c08011c3004af480140806b95004a148028769f140062081003f00094080100801d5d011460806808014750051b08006cc00bc0016023c5800500852651000118801e0800eb903e24c81660511b000920dc59400f68dda600082080001714175c8068080c92f00013c80a80875b3300007481f627f090031a0805675000de48028cab024003e528af000462eae8c000808002a516b2bc80b8158cc4001e179f2800260800709020c9c8070081b91f000084801a083745d0001e88082b3aedc000208594790000a08094bdaf98002008006bb6a470882d00fa6180046080263500bd24800e,
  0xda8b4002e08010391e5190800ca3cb78000808011c302154880045a79800026080050300b444801c080402b01db148012d01fe800200815b290004d88082080201b0121ec81880883b370000bc813e0803d3300f0c880a806f02800c0080a427000208802a112dec001002346c001e6c7e480150080060d11d76880f6080b0e100083482160800233afb7b080565c374400cc411ac400460801c8d000900803048afe00026bdee1c000c080300d0008b4802404d2b4003408005f3002cc4803c02871c004a08c8a4300008080dc36541800685326e8018a0806ef900039c82fa0800185517b30800e0808ba3000a1c8018186184004e02c218000a08011e7007ddc8020080060d16d954808e0806901014ad8832431df7001320800e4b04803c80260800ce5007160800602f35c0016080e1cb000168803602a75c00180804c0d0012cc8014080098f1ec3748046,
  0x196ff40246080d099008bb8808e10a364000e0800745052f608036026ccc00fc0805dd7004bec8244080baa10004a480560a7eb8004608c58fd00003c804a09e98d7000008804c04bc30000c080009708000c5bcbdb90038080018dae7198803c08003d71c7950800a215e140066080103f0892b0817a6706bc003201dbe804a853ea580054020fa000260815ffb0021dc800608014330038f88016080098f014d8480080919d07000044804608002d700b880809208021490f1034801e08d6a3f00002080240891199000028801624612c00483591e4001e102ea00008871d900010080039702721080380801c9900c5c083520800db70013bc80180802f4b020d24800608015410c5ca080247d31d80078081cf9900034880e4080042737eae080c00800013080017b43d4614048020f10001208003c70aaa3c80080805a2f000d04807e080178d004520803c08118c9002228800a0800e9515989480e0c4a96c03e4,
  0x80035b0e87d880c00809b3500419880100801ac9023ef8805a0ac25e300000c84bc04520400200800883064bec8106080023902d390809c08008ad00589880840800503006b108008080015d013f60807008001d31b318080200801f7b000a40801876f510000c022b2800728e5c14001208007cd005f90814a37627c0084535de400280800557002a0c80a40805fc5001184804016ac7c00260894ced00005080340807d7500d0c880b4080006108000d304482100800822c210000a0824c084486900005880100813ccd002fe88062af863400de85e99801c6080217d143b2c8338284c8c00580800251008bec800ebc4e20005e480d5c006008021dd02c85c80740ab16c001e080003d08003e5093581000c083fd3f000218801c4b59100030be13d000c00800043429690805408073df018408804208f501d00003c804e080cd970001c8802c080f137000170806608077810001e4800a08001991c551080ba08000ef026214817c,
  0x8002bd09236c80668496b0009c914588013e01b6c402020cf138005c20e6000220080008b0276c080b4109308004801e168005a080232f069d5c8008036d0c005245ff600002085e355000034819008048f701c194803e3683c000220c1f44001e2cbec000660801c2b0120848026080050b174b188084166520000a080051710c23c808c080023396760c801802449c016e083904f0004d8812c0830227000410801e96c9040094ca5f54004801b6fc003c08002f5048774800e0801645000e68808216884c00080325040094089c00100003c81ec0dfe2400420801aff0010b0804a4cf91c010608017d500baf081b80349600154081aa710010f8806e1cc4a400360800b0004808007790109a08070080009d044100c0b09536e0007c06f9480050091c28006a21c5c400840800449048ef48032,
  0x1119f4000431a2d4001408006115b96348006080076d1403f08004080d369004188803e080018500b55481800801ac91ddd548088443f04040a484ee80004db53a000201f91e0000a4cfc5c005c08003fb23038c80160800ab500a45880aa022c8402880407ec001e55461800a0ba3d68014c0803161010ed0801c75a938000c1777e0001204584c0020081ea9d0008cc80284dd4a4008603ba200004080425503bbf881a401a3d000f80ad7a0004808040df00467081982cfce0001c0285a8003c080013d00fb1080180800c91032580806e11728c0010501e04000e03dee80058080086903d60880360811a7300015c8210080002908000c7227305003808a5bfb00001c81180812e41001ddc8068080123101432c8012026cc800480800e7d003158815c21a9d001a808000c50a2c0080426d30bc001e0843b350003c08002,
  0x243a4002a11b8980036080269b0015dc800a080060d52b738809608080c9000ffc80ae080134519c2f08042081a11f000414816a025c8800820800305006dec81ee08007db0167c880fa0800283ba41c480120bbc80022e080062f0041dc836604b258002a06d35c00380809a9d00f92c80280802cb3006c3c80020800493435940800c084a537000098801e69754c001201c138001e080044341b93c80580803a7900a86c801a6b2c4800760a45d4900000c800608001f70d93b08002080146b091fb480c6075e200036080028103989c8034082bf5500018c807463658c00303c7f04003c02fd2c043c0a1c66100000c802408028ed01232480560800bf50b8820801cdab0c8000cb4d5f0005602c2f40030066c1c002a023870004e0f6dfc00840802807001b9480400803d7900513c8288868aac001a080f925004be880340800083080025f099a210020080139f027520802a,
  0x267a8003ed80d0400f6171bf000a232d314005a047ac800580800653041d48804a082ec6f0002a480e2a9d85000f208448eb00003481200371a4003a019ba8001408092f3001430802e08006a30051248018080018524fbf4806008000ad07733480300804540170029fa40090080229d00e00c804608025ab00616880722a7794004847e2e4008a0801bd90316b0801e081173100039c80484b78b4001e082772500016880b615eb840150a732cc007ed855a00468032fb000460800ceb00309c800608012fd0014e8803277ffa4002e08003ad02abb8803c45dc800036927a2c002a08057a10030c0804808008a50115b0800608003c702b884800208000611279608076086d77b000204806806f85401424b46e000060800c5f021354802608a40ed000038800604f51c002208026c9003648801e04c254003c0868869000024802c,
  0x80138106a424820a084dc3b00034080ae080028101b524802a1e6c7000466d33140020038774000a080079d02d9908038080032b006940804004ecc000420a5e2b700000c8060080080f4c7db4803201fbc8006a3aa124000c0800a6f3e7ad481e87a9af4000a585f48008a080dfc7007704834a0f47e0005867dbb0000e08028970024bc80d003cce4000e1e06380010bb555800a25f36f4018c45d734000e080017b08001990ba281014808000ef176f10802608057c5003dc4803409612c001e0800097080050301a401001202106c000208133cd0000c8802a023764003408004b1002ff4806201c298000c06b140006003458001b60524ec04440802ddf01b18480280800bb905e3bc800c08195a1000aa4805a08030c700db90800caa3b68001e08013430017dc807e935b200018447db000605cad5000080814d0b000a608004,
  0x142b48002a0805567024d14805a0de0c0002a1d74d400e401a01c034e999948007e54444c00bc082bee300005c80a608e6fad000018800c08032ed04a3d0808a3f51fc001a08023290e651880220f45b4001a08003d701d2d0802e0806c8f0003fc801408001391aeec4801808009350128448190039a5c00264520f0026202256c003808021c101a8cc800a402be8004815e4d8000809b648002e083c21100024c8006080041915180080320f643c002812366c0116090dc0300002081e408096d1000198804ec7e534002008016b506409c806c0442dc00a208001d3a46ba081f208007bb01cad480a8162ff40048080033b00d69c80124a4ad800400800029080003bc530b900300a7b98002a0800e17039f24801208001a31a6ee08012ab76440090080062306ca8c80560806965009b9080dc1c22880140080040700df5881d26813b40080,
  0x4ae360005e080030104baec800c0800133125fac8026126ac0004c0c5e08000808002dda287b8803c0811fff0000e0802a08001c908002cf00b885003a080982f00b4a8804408017a50473b0800c09e1e890000088010081aa110000a880f20800a49001edc801e08016af0368f8803453de70000205a2740006083d1e7000280800a08006d984c3e480840801aff000a448024084fb67000144800e1ee000007e06fe2c003408000b501be0480360807303001e30801e2a066c00121155f0004208bf249000024807a08039dd000a2880acd3cb0000de04704c00140802987021554806a08004c116294880a408000a7ac970083b4b463c80078080486b00dd9881e6086fcaf00010c81e60800053098ab0800408007cf002778801408ce4cb000020802a046d84006c91573c00480800f1700e1dc80ac01cc7400420800c5f00ee38803619e8dc0024080102500ac8c800c4f8ef40032080050986f7b88028,
  0xa0bfc00384d8fcc0022080068501e7c88048abf048007e02baac001408018a7012584804008027af001a1c800e08028d508ca388034080007f0a23f0806608017b90e8dc4800c08001d31c7964801408073e700d594810c0b55b4018208015490114c880282c05f8007e08023450244a480a408000490442948538c0e3f400600800359127f14802a082dbe100009080060801ea1004194800208002cf02cb0080660af2ac001e0802f570680c880b20800565036dbc806e08066b900147880661858c4002a0804d65001358804208038e100337c811a0800679c710e0802a03ac840012864848001c080025100cd50801e08098bf004d948008080116301f49c80045c6d0c0002080010f08d038804eab64c4002e080013d08ac60800cd4d25800d2285924000e0828111000068804632d7ec001208048ef006378810e0803aeb01f56c808408000e5033a5c81b608002b300b058806202759c0612,
  0x8004a9020e34802a08036050039f8801838f52800400efc88008c09d20cf000010800c080650b003958800a5112240066080ba290001c8809e0a355c0084041aac008e0802669002fe8810e08192b3000204853c17fb1c0006b3f2b8000c086bc00016059124004a08176b300110080162f30dc002a08006a37ffc8080bc08ae08001e08001fda7e43c801e3590300018082a1c90008e0804e059a8c001e08004b100c448801c05cdf0003616887c009c080ea190005648012211338001e081387300018c808c12ea7c0052080029308002b3028d710032cfc3bc0012080208903539880460800a49b6ebb4800e0800cc7090fa0819602543400b4c6ebec001e08003591680908056cb7c8c03e2085ed11000120833e14696c00060801b6507f078804e0d98f4001202b0e8002a1cf334001001ad0c004808036e30004ec800c,
  0x88bdb000c8ab794000640453480014080fa1300011080a608008ad06c87c806216de4000ac0815fcb002aa882f008735dd0000b880301c1d5800ac54dd1001c8080663b0039c08072472a1c005c0800923004c84803a08074e700021080ba08084610001bc81d65c5e500034081656b002508805c0800b15031850800cb177a800120800c4102028480160847d7d00037880da0a681c001e02c73800ac05d3c00018080030508f8508020080030100b09080780800c8384ac608034096a68000243208c003a0805d0b000480802a081d2ed0003e4802c08006ad86695480ea08021c7055d0083ea080946900178c813e0800a1fa8e3b080880824f29000060803ccaa9e8003c080028d02ca3080740807c070068c88028026298003806768800840821be100080080640800971042258807808001eb08002090098e9001e080219500b82c8114083ec7500035481380805855000bf4802a08414f7000060801a,
  0x806a91001608803e08053e900304c805abb9868001c098850006e16871c009a0801c8101a820804415dd980046048744001208001d3071e088158080504500b5a881f0091ed801bc08011390a2ea0800e024b74000408000fb03401480240817c8f00077480c2080020900e99080d80802417002e0080f0099901b00002081f809b72f1000010801e9250dc00160801d99002568803c1d4db000780757e0001a27df94003408001d308003c700ca8d00740816fd9001abc802440706c001051f39c00140801d690b96a4801c1c02fc010a080276d012e0085e2080dc9f00035c8004080bbc002408000c70215ac80360805e13016c80804e080005908000e905487d003c02c46c00262676e000040800a9f003918801a0800a3d00193c801e02564800180aa6497000008800aae6bac000605f118001e032244002a572a78009c081bd31000090804206e754001e,
  0x805dc70003ac804e0500e000060806c05000554802e0821d49000bb8804a083f53500005c803c081449500158c80a802a40c010e08026650133c08114087fd75000038804640058400180800935004a348056080a2470006708006084f8730000a480245bcb740052472038002409d050009c0801c55001008801205b2b40008092692300001480700721a4000608350fb000048801e0834eb50005f4800e062ec0002a0802e57037d148006cdd3e00070524e8000b008010fd001fa0804058e72000080803745008570800c0806bdb0040b88030080098943a468807297324c0514080540d0009fc82ba0803a6706eb58801e0800ffb03851c801008009230065c4802465de64004a0800e2101a1e08084084735d0000c8813609a4ac00122157a8001e0801e89138fb48042083fdc90000a880741a96e0001608000a30780cc801208004a30b31f080089f7e400022080022d05acfc8012,
  0xe1420008a081ebe900165c8030466914002a08005f3d62df8801a5c60ec003602d608023a2140f4006cc16dbc03d8080170f00640c805e0800a8b04f08080ba080300d001ca4803c0800f2900b57480447dfb240058080006b0210848078084d8c000808083e7009304803408030370659dc8018cc3b4c003854842c005a05b360003c1b33980052054714005a0800101045450800808000c7080016f05a64100160807f4300150c8024081bacf00035480e601fd80005405bad8008241f0c4000808008cb0efd1c80a008079f7011d3c8018080019908001d3058165407408000f108002a10373fd00ee08010930024308078080007f0382e08074117d28004627c21c001e08008c32a9ff080b4080d6af0005e8805613c14401844b3d140324b0bc8c00b008003711bb834801008061ff00bb5c806005832c00320ba568006c080a05700a9f0802408000e5ab71188006,
  0x809e5300ce4c800e2fa7a00016083391d0000fc80380800419069c94805e08003b97dbed8807415a72000c60811c170015648142040a10002c080141b0035c881cc080007105706080aa036cec002845cd44004a080a56d00c80880040200a0008c0e469800a0075e8800480800bdd1238e880140805b0f01f550800a08006fb00a2fc8044082bced000bfc80c608005d1863558837c08e0ad900003080240941e8000e067f3c0016081418300042080260802203009eec801e042458000c083780002203b424008401be7c00f00802987089184803008025f702f034805a08003cb00da4080323af7fc0084b2d89c01fed20cf8026a457cc4002e021948008c080bd190001d0800a864c0c00240800c6d1a6904808402dad4003e326a10013c2c800800080800ad9030938803c080739f01ab90803403e8c800501049380004,
  0x80057700982080340800c2f010cc8807806220800e40802cb703498081ec0800851109d8880da6bd184007e08002f908e298802a0858423000064800a053070005008000bf139070801c1c08d8005c6b3f00007662d24c019419d6b40192b4b6180004080ace1000240802408057b502ad688018080015100ece880200800cc700d1d88228751aa8009c0c6580003c0800bb9236c18807c155010000208002dd01f2c4803c0c3e8c001c198ef400080801a51005c6c817208000e905a25881b244bbac010e02a7b801960881e5d00012c8026445330002e08025930087fc8018086ff4900008480060c7848001e0800e350c057c80300804243000534804e100c2000c08adaa0052e73fe0c00063204780008080025f08069880600801297002ca8800c035c50001c041dd8000e020fec0082080018d0369d8806602091c0018,
  0x65d5c009a0800293010140801e1b960c01fa0bd350005a080a10b000ebc80640804aed001c2c805a080019916c9e0801e0256bc001a0412f0003a080155f00776480240800161038c94803608001bb8bcb1880660800313015714806e0800409034e20818404f578010208002e3109f8c80f808016d90031ac8006034f78003666176c007ca78ecc004472838c0066023ce0001243950400168aa5f0002a2511b400900808f5900095481760801d35000cb0805a041f0c00300801fd311afbc808e0807e9d017a0080060a5071b00000c802a08281150001e0804e08000977f02e481be0b2388003a080217d0051b4836e0af3e8001608187c30005c48024080cce900876c802c3aa5940186081a7a90011e0803a455fc4005a4e4f0800080f2408004608015c512d524803e08008c3002620803c080630d001ec88012080d8290013cc803608190090016b8803c,
  0xfdd100078a46e80001e037bfc00320801e170e49a080180aa0b0004c08aee210000188006099624002c080281f000dcc8054061d2c000c0822da50001cc80ae06930800049b69d00006080015d08005d1012aa5003059fcdc005c0a216c00ea3657c8002408068d70175d08012111b0c001e0801f991204108294080f25f00021881060800be148233480380802d070429dc816008094b500096c821245870801540802a0101c2c0804208095e90086dc80385ce894003c03d49c006005ff3c003a080009503d3e0802a080366d02c22c800e086832f0001d0803a0800b9b03e1b4800608da67d000030802008014b1002b70803a0850ba500027c8014080f60d00650c80160b713800728c9f1c0090109614005608000e5080025f0153e900600806b870002a88022b2971c03c80800ae70021f481f20804c55000500803c085b3fd000028803c0812f350030708046080835d0002948008,
  0x811395000184803c080271900083c802e268140001e0801d350074c4800e0800d79005f48801003eb6800480849ec700007880182fd9a8002402bd40001801c710001a058c3c0022ce671800740800e8f013790802208025430144e480121d8ea80012331a94002cbdb3a400c621f440057647d754003a9664e0006809aab47000010801208001f308148480ea083e8800180329c8002e080229100588c80180c186c000c1dc4b400845660dc004e08004930634208012085600b0002348024080094f015bf4802410647c000e96e090006c51e5e8001202cd1c01b6c4df48002e0800d690ac34480360801615007ce0803c08227a500019880200800265080034702cd09000408065210011a0806c19c06800307ab63800de0805347000b4c8318431d84021608003c74bdb30806e0bfe5400ccac62740016,
  0x8002b307ee10800e5ead0400160802b270017e8803208031c700c10c801e2f89d8001c033b70009c0b8788022282701c020c082594027a0800eb9053238802c0de23000640815835002d18801e080464303ee7480420802507075b28800c078ff000148898e8000a024dec0008080035b809164801e0800c95233e28801e2d529c000607e1600018080164f000ad080049ef1a800240586e000360f94bc00800f74a4002a29ace00028080ee21002310802002b510015c01b0e8016e188c5400ac08003373c9f248018621dd4004a4c08a00054080116f001c8880161f6614001808059e301a8d480aa0803121006f3880060806cb301eefc83c4233604028e08065c5000fa8804408205bd0005f080485c2dc000120812d2d00024480160824d0002a01c89c0062080ac630007288102082d85300006482a0,
  0x3e314004629004000180207f00044cd9af8003009a44801660800fb30015fc81bca31bbc00620e65a00064082facd000078800c3d8cc0004e0802c9f010464801824ea5400060800ddb052e18800e0804339005cfc803c23cf1400900803d9102ffb4801803554c0076860f8800c608c2e130000248482080c7630044c8803a2380d4003e3f0a580016080055db3721c801a49d1f8004e213b9c0010082dc2900015c801408022390014cc800675cda8002a0814899000b14803008029bf008a34839013ec1c0084129bb4004cc5b41c000e01ec28003c080316701244080040609a8000c02256000360804c790193ec803012f7a4006c073cbc007a5e6af8000c08039fb002470808208b81cb00005480300801639136fec803e086642d00011080300253d000de05c4c4021c066d340136,
  0x29d54c0030297774000c0801763009bdc802008a2df700004480a608005b30046b081b2084f63d00037c801202735800cc0804b43000a1080b203b8a40012080011b0f0f7881080801367005cb8804e4a001c000c092e24300000c80084ffe4c0028296d840078319c74025820805c034acadb300036029e6c002e0d58880014082e6090007c08030080b755002020801c18dd2800080803d03000778816203e95c00b2080067f077d308072048c840050a792dc005e080481300b790801aafff1c007c080254f07c83c80b612851800660800d3f004864802416379c00fa080012503a5f08024c095e800600633a8000e080636700098c80d2082468000a080191b164c6480380803f79053b4c808208043eb0263408062089e31b00005c80ea080268f0c036884f8285ad80046080243d028ddc80440906c8700002c805808000e9080010702bfd50014,
  0x8031b10061ec800e25c8b800066dbfbc0018080e9030002a480062fb88000460806e9f000aa480bc028e0400f00812ec002408002ab3262b4807e08018d107ae58815a080ed8b000fb480482154540014081f79b00043c8046083a6000080815d9300073080120800b5107d3e4809603490003f4b31708025a0848ce500003480161c5be80014080018d080060d018c51001e0802e0702c80c80408fca9c0098040934003c080071306ca8480460800a6100762080680801bd900851080ba08001b70f170c806608137f50004d080480800ce5059f808046080160701248c80120858ad1000030800c805b78003008054fd000318802a08031610005f482300802a8b00d99c805805796c00e408001191c3a0480721949b8018e08041ef00223482dc30211401206834140078089c0c008808000e514d30c8002080008308000a70e759100544daa480010080018508003b900cbe90008080d5fb0024c88052,
  0x49f2600084bb5f18001a0800773b3aefc801808009a3003ea4803c95a5d400120831fa300018881180801b59012d388116023cbc00ae1422e001cc0808957006558801207e3fc00920800e2f008380814a0241c401ea08005c91fa778819e01a6f400120362b8005a080235103fe94804a082a079000850804611c61c006e080061f016c2880220806fe900216c801a05d050004e3935e4007020496c000e080025102e228802e09677400c835377401c60808909008b8081ec086bf51000078819e231384001a08012df004178802a02ef9c004608467b9000048801a08000e3029014801801fd3c000c17487400103de1a40062080283101a7c88070080032900df988348080033b0181c8809001f008001a080065b15db1480360334a800ba41a244000c08043f103553c803a080022d033d38800c080011903f3f08044080037756fc988022,
  0x8001cd019ea4832e6c5b50023c0815913002cd880040843423000450804e08187370001ec80a8080848b00729c802005f65c023810fc5c002608007b502ade8802a039224005e08038a7000af88026032054005208148d50002b880080805827000c68800a082afaf000054800214ba200088408f300054080410b004728801a0ef77c00c60dea7800045a02a0008c1697c80052080048b00381c803608801a30000d8803608dabc00d40803469000a7c808204d22000aa08002e704d2648046080048100330080325f7bec00040ff9e4005c08529d500017c80ee080475d000600836674dfcc001a83f50003ac0802987032c28802c1712b00004080079d0208388026113dd400b808014b7020a54800e0818c490000d080660840e8f000424800a08002ef38b5308008080625100248080340800bfb0d4f58800e0807e55002054807c0800a9302049c8014593924005e,
  0x80009d08002ab02e5e5000e96a060005a50acc40024080047f0034648010023424002a0992100020113590004608000df080050301565500540809bdd0001d4803e080001d0d96c0801c0c0888000c0807f3d0004b0800e02ac8c005808569ef00024c804801a0dc00aa2b01c0005e08000f123f6dc80ae08064a3002ce88062080a7d1002d1480300828e71000a4c802e0382c800240801327015ea080aa0803127093814803a08016d90c4c0880c80801169002e88803604f3340192099d48023e22f62c01886958ac00e40327ec000402e26c0050080d4050008e480e803b214005632a500003c0800f172f13b8800a07fbfc005c020b3c004e08001013242e08168711a10000a0800dcd013a4c80120a99c8004aa56d04001001d07c003608000a708003a901af290012080066525e234801e0b75e8001213308c002a080006708000fb02f761004a,
  0x4c260003008004933a17c0807e08220210001148020019d8400ae0861079000098816c08004fd4291b0800208000490800293065af5000c3f632c001008009a925d73c803808a68a700001c80d208092cb001880801c087d97d0000a880660bea4c00260804d6b002c308034081057f0010988018083481700046880a208008bd1d103c840a03454000e4080059f0d76c881fc0800eb900d980806808024cb0051b0803608000a30224a48016080b1f1000258806c0801025004440801408483dd00027880040814e8b001dd0804e085b44d00003c800808005e70103f4805208002cf105540809e080033b068dec80f008d323100002c800a080004905e2f080660b57ac00321b3aa0001e11ed240070080205f037ac480928dc320004007c620001208191e10000b4805c019a2401200887d4016008551150000e48030085fb4b00003c812e0b3fa8038402e3000256080032b6e751c801408041bd0019dc807c7c7a24003c,
  0x1c6ccc001e213a90006407159801da02d32400b0299a1400c626cfd800520800f2947499c80302f052c00fe0941f80060094478001004c4e800440804a45000580801cd0c0c80086080666100038c83e4046834017e08000df01744880020803f590064cc8058080022d080037700c325000205fd40003a08012cd000e1c80200800b7b00b12c8030289094007618f240004e07d574009ca71234006006e85c005a1dadf8007a081d07b001a84801e09ace8009608016a90444ec80b208013190448688062080028d04cec4804208e84ad00001080400819dab0005d0801470f6a8001608010fd24c9e4814a1000011329358806c080220901fbf0804a0e4d24000a080015b8852b8812201b7dc02ec080002f08001c91c4455032c16dfcc00f608000c108002dd0b6cf9003c08010c10027d0800a080031d040dac803e081f9ed0006e0801808031190005908028,
  0x80009508000e90280a1009a08008e10ceeec80cc080092f00267c807a080001f08001af22e7a100b4080d8e90044488048023858006c080143b23131081ae24c2640174080023905a9b48020080253d0058cc80060dd900004e0c4fac007208016392bc8808006990194007e07dab800460801ab90016148026080184d09b420803008002ef01504080de033aac008a5168f000b808003c701290080f848cd10000a0800f4f0046ec809c9e3a9c001a080127d000fd080040970f800960802eb705a33c853c081bf91000f1c80dc0803e1d00f9fc801e1c2f9000020800d7903f0d4809607db40002a1a26fc002e0c1170003801efe0004c04acb8004e22a10c000c0803055001fa480c6080808f005658802a080269f001eb4805040630c001804bd3c005a08023bf000bb0801809c4c0002e0801d3f04470c80500800b51004d8c80640800b6f6179c48018ccbe140020,
  0x8000c7080038b026a9d00482fb83c0050545e64017a080003d04b5c085520557b4001808009ad200944802802e9ec01100aba04001c080124100333c800608062a5022de8802408000fb077970803e47ef540016151158004208002cf013614803646df280032080076d339dc480dc08017d50075b4802408008bf009f9c80080c9babd000004809a080028d08002ef0315310032a0c9b4005209e23800540801297003180801e0a884f700000c80389eb16c00220819067000ed0800e0820c1100160c80a809e8cc028c1b837c008a0808bdb00223882d20c77bd700000480760802947009d08824829a868002406dc9000361a5bdc002808017c915923480080461b4004e01e398003608003ad00ca2480180802ab9000934809a0809a4f00076880060870fc0006081260d001ec08014082b4a70000f8801cb60fa001980800755036c90803c0800035054768802c9711e00060,
  0x8213fd000080801208005cb3cf2bc80160800b6f0222f0800620703c00180861849000144800608025f9001d5880181497a8003808010a3041e28809a0805dc100231c806208108af000230801c078df800f2087bc3d0001048046080a939006a68846e08017f3016c2c8032080283f010da880060926887000014805a0800b1b05ab18801c080002b41f970807808001c1118f80802c144658006623c2e40078083e58b0003bc81481a2e54018e080365301a2c08078039670003008015b5092e10800c08004bd2afe68803608016e500463480300800dd302e67c80483f8f4400a808001990187b4806608006f70211a0800408000670800083ac69690006080028d03a374800806335c000602b21000340802ba900859880320804f19001c84803a08ded000481388a000362bcac4007808d354001402fe240030039a9c000c080df3d0001fc807c08037c9003c0c804a08003b9009ed8808e08028f701bad4806c,
  0x80f7ff0001f8806808953b90000f8807608000e3080016101fd4d000e0e21c000101026600014d4e748003c08003710041008004080089b01f0c8802608014bd000b748012028208008a0812125000544804608000ef5473988038080861700134880223463ec03441d60bc00c408008f901082480440803983008d1c80be08039eb000a20809209504ed00003480b863b52c009007b2ac0174082d47b00033c801e082bafb000c78803805afc8001808022e500684880180241e80028080258d00640880020f1dec00120800d3d1e5c00800610153c011808006df00225c8366029c8801ca5f870c006c0800fd900ac1c803a08006cd0074588072080150b000ad48042080136902793080064a00dc008610ae8801e60801b410020848190084e065000054800608013672d5460806c83329800020805eb7003f5c80180c9bfc000a080103d003a8080127b3e3400380a3fcc0036,
  0x7ca84c006c0c30597000004813608011d10012f082580a3c2001fa080b5ed007a84802a08007738e66d8804e0801a3502431c811e08fd0000060800551015aa480320212f0003408006fb0222a8806e0c05a9f000004803c0406e4000c0806e81000364805a0836d0f0000888088aaec68004e0800871006894800e085e2790000408096080042d54afdc80ca6e2980005a080010d0129b48224579db400820805e0d011e80803208001750224cc81060802531041b5080e0080112d003a30820a0804625011c9c819e0801c33052c0080100800137012de0802a080068501e7ec80020800469042f98802e080df870044ac800c2590ec003e4502980018081c135000098802e0801c8d03d74c80560800397012ca080040e8a88007e3d424402124b5ca800901979c8016c080028302cdc0827c615c78005608002cf0800337008aad003a0c7c9800420800b2d02a7a480d8081f14500021c82120800095027830801c,
  0x80083f0091b4802808010f1083bbc80020c5608003c080474b000340801e27a0cc005a7be450012008003350185b080520802231002394801a08003f50ae15880280802303067308806e08001b78c822c802e0800065028c508068080303b000ce0802e08011ab0377f4801252ec60000c0829c801b27eb8e401ec25c664001c0800851a679dc80540800c11004fbc8026080335b00136084680802a4f0064d08010080026b00633080121a076c0024354504001e07dbf800ae69573c00120a3bd8000c08394b1000150806c16d1180096080189d001734803c12d734002a9b32200012080050b004344800e081fb0b0000e0803008bd5b100004080280800409004a70808008007eb015ef080180800427003f4080240800f59003098805e3c168c01b20801c1303c87881120802ec100f66c8030026b74001208008dd03d8f0805a2593bc00020feb7800302440d80042,
  0x8016c300102c8332025cc005700803bcb029fe0810e139304002a080035b00e4d0801c084534700034880260f0aac0034208e9c002a7e6ff000240804ab1002178809202c8b4005e6add480020beade80004080050b020dc0802608001cd08007c900a4a5000c0800d3d001114805e0feca0000c081825f001ab8800cbc8470004207a2bc0024080060d002ba4806e24b01800040fa440001a07e40c007c080955f010b54802008078a1015694800403aa6400c2679ef8010608f3f4006603c270007801db800048030270006c03fa38011a0801faf073c5c803208047b100148080061438f400160808215000be880740b9660001e080024124effc81383ae7c40238080280300179482b82c20bc00440800d0f0018948078abd61c0006081890d0001f08022080004f6d7cf4802a09a0d4d0000188024082ec490004b08032,
  0x11b99000220803aa900759c8002080042d6154b880540831ead0001c080180804c7f035cb08004080032b00b718801a081b9730000f4802a08052810104008052081eeff00036c800803efbc002a083a7510001d8802401e970009c0f10580042080016f0800301016ea5027a0800565a50c008212080073736e51c8040080d55f002f7c800c0800c91075b34800c13407c000208001851f79c88072026474002ad20cd0002a0f192400160963300038092900007608017ff086d0c80ce087643b0000e882e8021aa8001e0806155001304801608002590468c0808a080557900f72c808403ac8c00301a0b5c0020081e8ff00008c802808003350f0bf4800e0b31e80040028158001a119024000a0529b0009c086a5b9000078800c052b000002080364f05d93480dc52374c002c080033717c43480820822b1f0003a8803610734c000808027b9099a0c804608080ff0100e0801e,
  0x605d34000c080007108000c105df050004080772d008754800e0801d89007180802a080047f004d2c801e0801bbf0099b0805e33e2d40002bd2bd000520801273000c2480620800e7503b21880183e6df80006081d365000cbc802a03f3f8024008c7451000088804208019a302ece480d00803095000a44809c081abc0036042750000839c560001c0800b6502db28800e68cf7400760d4b20008008004c7028a208136080055700306c848c080043f009654801a0800107025e08804208013eb00202480600801733005ec4805e080042508004eb0038e900364061dc00602ec6a400240a071c0026080289f000b788042080534500167c810808000e3598a0c800a080006108000b529148101c8080046995dc90800616128c00080800c9d133ad480186e15740006088f081000058807805021800660800649002e04800c0807de900185c80a6080019908001b1044c8900ba08fb44001a080075703bfb0805e096fd810000248032,
  0x8043cf009d44805a3bfe98002c21d4e000ae0800a85d04374802e02b6f8001206d65c001a23b7900010080a9eb00057080600800f0d0762f0801803b7c0000e890adc0036127dd80006026b7c018c487fdc004208012530070d08034080035b01a5c8807e08029d700d9ec803c080011b080013701f8b5013208001d30a4a3080c80800b990013c0802808005ab0ffcf0823038fe9000f6b9ba540082ccd2600072080013d0df4c4802c1fb2bc004608007b5004b18802a080013901f0a48044080103f08833c800c0802717004f4c80d00806c550003e4818c0ab62c500000c829a030b880054d14090000808009ad004340809608012df021064802a3d79c0001c06e0b80006085275f000264805a0808365000318801a08008053348ec801008228650008ac802c08010a500c374801e08001010800259033be100a60800be909252c811a08000e51c46a081f2080006d027f248014080fb3f00328c800c,
  0x1aeaf400300fd58400621344e802b8080033d08005510096e9010e08006d900329c84920b4dd8000608002650168dc807027731400080803091000c94800490948c007e081d7fd0008e8800c08006fd015c30800c083ca990000a88012036b04001e03f858000c080011b08001990898810044049e280028019788004405f1e00016080022d01113c80080812d6f00204480040a5f540042080010f0dc75880300800593aa8a28800654bb7400140809b350004f4801c083333700006c8014083790d00023c8070080420500051c814401c9d40078080248503ea84802a1c969800120800eb1038afc8024083b45500020480420808f530009d8803c08001a50172508002080d3eb001bd4801c0829b870000b4806c08009f7014e44803205a12800641a4510000c080009708001c90522d900c808012b9401bb886e202df9c00da1c7a50000c3c7838000a0800dd500b4cc804208015111df1c0802a,
  0x815da9000b4881f897f6e80142080289f003f0c80300806f0d003f3c80c2d77740021c08000e9028e2880120801c3300094c802a08003b90ac1308030080df550023f0800a188184000c0800f071fd64c807e0800b99004e1880180517c8004208241c003c0806b75005f4c802a08004d50066a880140804db30051e08018022670002808c6d8500006080a4080a6ff000e488028083b3230000488024080887b000480801a081fdf90001cc807008009eb4db5b4801208014b70065b880840800fad06b040804e080079f6bb5fc858a8128d0001619a1cc00fc0d03ec004402a224000a08003d7232cb08090024ed00050290ad0004c0800a9700c28880081123b8002808009a3d12db880061d23a400a8027e7c0002080570500e2888024090cf670000508030130670000c0a0e88001e29f054002a0803a6d01523880a808018fd012e0880641c3950001e17f37c000c,
  0x51a408000c4226b0001e0801f9913fc04800c080056530d73c804e03304000d604e05400560dda68007820db68005a0826dc10001f48058c2c094001a7c7aa0002e0310ec001e0805125015e28800e0800c25023d4480040ac584001e3ccb580084080b5d50005a0807a080a9bb00036480060d9be0002ebef194074a080397d004830812c080009502b5488008080022308eb88809c08011450145d080b8024060003867cdf00018c65bc0003c09e9980018080dd8900248880601629c80064dbd950003ec55f1c00dc02592c00080807efb00be9c800a080a0b5001128802009df5800340800b93005670802a5da044001a9c2228001808022bd022c488046080008b01f26c801208004cfc0f6d880b601b95c004e081ae270011608012095fe5700001480480339440096080024b01b740809c080ea85001ad882b8,
  0x80095f2d64648036324e38004e0803dbb0006c4803a080036d005208800c08007d3013e90802008005f300461080b8080b2130011a0806805af70000a34f3bc005c038ccc004208001916ab080807203ffec0252080079d008b28821c0810df5000a408318b220500040d31f70003c08116c3000108800608b42090000b480021072e8000c1142f0003c08037f307328880300807e2b0021b880242463b000fc080553d0007a8802808000a308000ada17319001408003d174d2e0809493f408001e0b23bc00420e15b8002408035a107d9108018087d800050080044f029d2081000803aa500aaa080025914fc00b41188dc00886f6a74002408964c004208012fd0093a88048080010708001b103f799015e08075b90002ec81d23a7148000c08000b37071f0801e38403c030e08004fd147de8811a085d9a100025c801cc505a4012c0800455009fe48008204734004e,
  0x80775f010da08038056b30007809f74002260895c3f00003c802a027960007804fef00008027e20026e0801afb00213c80140876603000094800c4bb1a4001c03128400261fae0000400800a610019808014295f48002e08003372b43dc8098080139101d87c802a4041e800c408000d30197d0805a08000610c545481106fec54021408059db000324804212ae30020a35916c012c4a0d84006e08013bb030d2881b4081b00b0000c081860800b2318426c800c0a2684000210587800481167f800180831f1300023880361d8924002a042c6800180800a7f0037d880160800047080010d135c55004408019b51475848016080193301f8d88086080006102887c81b6145bd001361cd424029c03ed6400820802b3d00304880aebb39140056bc3ea0009a08ffc400e4081967b00045c80300800557080078b0029f50002059480004e,
  0x81f5110002f480386b006c0034da067c0026083215500014080120803fdd001b2c804803064c00481db9fc000c0800cfb05cbf4803a3b1bd00062588a54004802831c00a808007bb82873c81e40802f45096c84801208019db0167a080060801b5500cc54809608011a1004908805c2675500054475a9800040800061034d4080060800fb3005de4802408001f31e9d4480440802d9d001cf48036080016103cc68803c4cb680015008011a502ce608096080d489000ca4802e080016708001a3019cc9000e1800013412024801e084294f000100800a17010c01280fdacc03ac11e404004e08020c50006d8813408007ed020bc0803017c26000b4080010f03a56880040809d55000210801e08009230e210480f8196874003a2372d0000c57d848005c362f000058080099b00483080e00801609023e7081b60a9bbc00162916d8007208003a1080063d0041f500727029300048,
  0x801ca3001b28808a080c575001d24800a7d7a80003605880c0014080009d03b9448024061cc4003a081039f002c70800e38602c002a082be0500044080228b8b1c0024086888d000024800608005db1d90e8800e06aa8c00b808019310038dc8176080021d6fe15080c00815b1d000290806a37ddcc004a0800da3016e0880581be20800264efdf401c0b2e9e400b60e39e00162312f5c00c408003c72657dc800c0800c250016ec8012082848003208082b100125c806408000a752254c801401c37c004808002510cb464825656e0c800206e1e6800240811e3d001dc080040692e800f80346e8000a08002f5008a84800e101038004c0800fa15e4e808050080e1c1000e60800408020ef02c298801a277e140022598e6000440800db7001b3881ba08032630006b4811c56906c00dc1de71c00360802209001e48833c6e2cb00216,
  0x580d800040800d8101ac40802a08021c7036114804a080972b0027b8806a02eeb40026318ed801c61d13b403fc0805c8900066c8032bc3d70000c080059304d948801e01dd8c002408000bf08465c804608002ef00f438810808043f9005b98801a6466e4004e08084ef004078800a044814003838ec54002808002dd0168fc80140838c3300043c804c08000fb19fb5480d23e913000480801169001200802abdda7c001a0800a571d9d6880120266fc002a08001c9007d00803c08001b108003a9024ec900480e7c8800067886d4007e08004cf01493080be080b04b00075c803808055d90003ac807803febc00120800223080028101123100660806217000dac807c02eb0c01400eeae40082082b78001e0807d1d000684801a1847c800b4080394d0106d0805a080246b0017d482e20801aa70d8bd8802217426400f80803ab7011c2480dc07bad401d408111470052ec800e,
  0x80044f00d7948042080c181002478805608002bd00e58480280807e9d000dbc8038086ee5700015481f86a09840582162ce801b60803ed70088348006d88180001610000490c5f94804807fb2400120801583003de08036084846f0000fc80360800e710168d8804808115190009d88012ab49440048b11e6c0014034a6c003052fdbc007c031eb400120800b898aa3e0800c09973800065a804c005c081692b00114480180b8afc003608027350912888142080012508002d704806d00aa0808ce3000af08370dadf9000a22c102403b4195384004e14c958001e0914c35000024804a533cc800164e8a9c003802bc64001e0328c0004e1843ac002890329400ce10dc9800180327380040080218503c4f8800c08002b30ce730800ed71fd400ba08036ad000e20811208000fb19368c816a087243d000028805408004c7d19440803c,
  0x8002c523c7d0803608044d7015efc80100801b3100e034801e08013f301c3988002080031d024464801608000e50800329020869009e44ba2400180fc4b4005a0805ddd01c5b8824408000a3123e708008991d2000d005c1c0003e0801f390018bc800a08024d7034b30802659969c0004063504000e08013070085408070037aa0001843e210007406321800780c609800047c5630002408002dd004d588002080c133000d048064060384001e1e0900011a0aea1402900f1c840478080094d02264480120854355000048801e0803d7b02f40c8020097de400464bc870000e08009fd16efec80a00804f6d01fb3c800e118228004608006550ae4a48002080704f0004b88054080048b08b0a0801816a6300064081a53f000228800c080006d0a0350801808030cb062fa080c8168250008203eb440002080025f1299b8800a0801d35022704800808018670013048004,
  0x77fa8005e080074f3d81bc806c08021d701629c80da0801ab10706108088080058f0128a0805ab904cc005a02e69802060804e95002144807608006ad0cbac083c872bed001800846d5d000170801e96df7c000601c838000408026dd0127e080263efabc001c08034130323048036080071f0041708026081454500094c80b80800a814419248036100003b0a96f8801401c6a000160800c2f01953c80260800b89002b58800a08f083f000024803c05ec8c008404a6dc002c10d6fc001c2776d4004e080045d063678803c08006b9036e70800808005270481a08010080387d008640804a080028100596c8042081d5d5000838808223bbb40240065c3400c60815e99000918864a08009e30030ec80240800977030a6c803c081a023000ac4803a0801297006ab0802008079af0001f080240b3678000a08011a10084e480965b3d580020080004f878c188052089c6400084c6fdc0042,
  0x2312800520801f0d002b5c80500858c6300008c801208079c9009c70802808013572add4080360431f400b6140eb800a003fa680036080132d0d4dcc801e088c80003604c2b400060829e99000318802418a2c0008c08000df00fd588042aa332c030402fc6400260804d0008e6fc57c005608031ed046d188018080025f009698803c0800c25015920806a9def6c00b60428600408086f99d0000b08024080035f0322288004309b40004e95e8cc002003a05400162e1a7800740800c6d953cb08030091f300034074bf8001e08021dd082adc8036520b6000380800df31a02708012080354107d69c800697444000726b435c004608001a36b5fb0806e09f23c001e021358005a0a06fc00345a8b7400369263d000180804121052680800644f40c00240800c950bea64802608000ad17dee080b4,
  0x8000a3034e04800a08043ed0005a0804e12ee44000c080224f03aee480486adc34005a08013451a4a9880202c10b800b4080da51007180827008051d30123a0800a080efdb0002ac80020805fb301d6c8801cbc6cd0001e0eb6bc001a6c49a0004c082112b0001688018048e8800060802b6f008f34804a080657d0018588090080041b078b9884c001fe18004409176d9000010824c084495f0000c8807c08003d7082440809254559c001c08007db00b60480320807edf00d900801001c9e0001801e750001e4ff224000c0800bb70825b4809807b6a4003402be24003c0801c4f002de48006552e40003608032cb03b154808c47fffc0004098b05700000c801e08002417e52c8803608000df02e71c8006080049db712008002082c6c001e08004cf003d40808408e62803dc080002f0f2d0080180800067080032b03a1d1000808004eb080078d0043c100dcad8a280272080c367000f7c8096,
  0x21280002e5c82540042ab07e0000e54019c00100819a27000114802404fe840066028290006e854884001007f17c01440812ab700150c801e08001f3049830800c08e3f810000188030080ce4d001398806c080a72d0012c080b60cbaef700000482d01057e401b60979cbd00002880160800cb91a82fc802a09cbcf700001880240801b47003c00800e1201840040080fb4d0037ec802ad37f70002c21b2d8002885105800780806f17003df880240800061054150801811d9000096080003b080009d4038550006023d480386081d18f0009ac808e080fe2f00342080141c8cc800100800dc91c9f08803c090f600032080023b4743ac80582a390c000e585770006408014a100f2e880026224e4001823545c001e0f230801c609cce402540a130c0216b11e9801660bc5d4002c10fdfc005e04c9080002,
  0x2bfbf0002a100000db155bc803008046df0149dc802a081f279000078823c0801ae30022708132080c8ef000e5c81440cb56c01d8080206904f194800608005514ccf98802a08033cb004f5c803c08004c108004c700363d0024080d88f000ffc8050091932300001c800ad42020003c08004251e4ed8800201a39c0046080b8b7000708805016e83800460801fff100914802a0d7b08007408080950073d080880800a7b13bf6080d80800d553bc4f0801808030c7041f4080804c2140001008010910d6860801e08096fd0005f4803e0800e09011198801e60917c00120850dcd0000e880de50486c00ac08006830be1ac833208003a10d0ed08348c7df80009a0803055079fd480785a6b4c000e7ad4c0009008001990800469008ae1000a087d23d00015c801403267400160d5438004e2b91f400020b892800360818293000524816e08001c10761508024300188000a08001370d409480660800a4900f6488014,
  0x80bab5000b5c82f8080ddcb000d2c803e08034bb014998807cd9b600000622d334042e0805f99003e3880367bb3b400044977cc003e080224f006d7880c40802c8100f1e0801808008db089610800808013f9001ba08016087e0fd000024803821a99400340800d87038c94810a08046450460a88046080062b00bf4c805a97ec780018080061747419880262f8334003c080013313013c80fa0e1960003c080844f000618821c080025101725080024daa4c0064080a80b0009e48026088e685000028801c08001af282060800602174400bc0520ac024c080098f2b69ac824608b0f6500008881501bc2a80028029d4800a20aeccc001210000650239a080680801ef7072bb08030080a14100091080ded59f4c003008027d1000eec800a0c7ec0001408007eb1217188064081889f0000f08030080009708000df209c110032080169f008294800a08d2880048098148004e080232f001524801e,
  0x8548db000198802008a938002e093fd0900003c80785ae13c002a09d9303000018804e3ea594000c1e6bc400d4080933b003ba480760801d990025b080060ae834001810152c003208001df08005810125910010080928700e670804828ed80001e08004070d9ecc805a0801ad505a87080da08001c911255c80fa080032b008c58811001cfe8024c08001a30e79b08232080011907371c802a080075507d268805a0800f675523cc81920800b1b020520801e0816c4f00162c800e8f8208000a081a09900009c80560800acf3e23b8811e0803991025ddc802a048c78006c322260002006b1a0002a088ed4d000094802408000ad08001cf03e83d0004080014b01a3348014040b2c001c0806811001cec80840800f07004f2c806e080137b10667880587e955800980f48b8005e21d494002005637400d0adad4400f20800757002288800a5c57c4000e080086902eda880a8a94af8005a,
  0x800d810ce9c48014030c1c013208306cb0002d8804608006c501838480060802a650692408030106860003c08dc3c9000018809e236504001696e5800026080c70d0043e4803c08008150989cc8046080074b07c470809608014bd000dd48032052120006c09bb5800dc4ec8d00366080b91500762c80d411204c0012032d38000a03966c007a080181d009f10802a0800b2901456c804e0800fe902fa80801808001a50561b080dc3276a8031408086c300f8f080ba08008412c6c848024083f4570004ac80401ae1dc00380ee2ec000a0e71b00012087c0c006c0800067054eac802a0800fb30319e08062081de1f0009c4807c87d11c001e0800a3d06d698804e4dab1c0224080431f0008d481d406de7c01ce08029a10010408018b3d4d000040665e80048036858000c080118d01ea208038080983b0002b0800a021c6c000e0a8c400064,
  0x80fed7000444801a916cc0002a080e95100073480300800dc906980c80cc053dac00220800607096030801ed05abc002a080001f080031d167a610026cc278c008208001b1087d5080240803bd7017aa8801e08003df29574c803c0800dab06161480920848f00174080032b00459882aa08289f90005c480420c43b00062080036d14a484802208116f50035b8807aceee94001c0800a6f33a47c8006d6bbd0004a08009853081ec803c08018d919e74c80a6080ca5b000138819e312eac018c2e9c8c002a1e3750000e08006071c4c5c802e08001d306e208802a080096b07f014802008a2dd30000a480d80801c550022248034311d24005a0800aa902f448809c08007730070e0807a08041930006a48022080003b080067f059bf90074080004303b60080ee033564003e545f3800760253d4002c08004630de1cc8024a4edb400180cf6ec009c31f094004c08009f51986e4824e0800257080040900838102ce,
  0x8003fb0b2fa880061480fc00120808e910036f8806a0802a4f01c11c8018084dd1d0002f4803e1d5948000c6a1750001e0805b87000664805808011390048e4801203dda00018080c7fd002250805c087c0c70000e881960828b550006cc800e080305b00adf0800608001cd080030501b185008e3ae43800080801073004538862a07297c00d2797c80006408018130375a8805a23640c001e01b6a800024a185c003407458c00200800aab39508c8028097a72700000c801a080228507235880048876d00030040cb0003850ccc0000c516e680034054540006c08001c10b1918805a08003590066e480080801e95003dac8004082f537000054800c129144001a092db0028e06f73c00a60800b3f021a988332537d3c00240effcc001c4471bc00441d4aac0004080033b4b8664802493993c009044013c0236080020b0672a080d6,
  0x80018d0800277019405002008025b108e904801e0bd808004808030a9001e388028ba0c780032462fa4002e0812f8f0001f881e6710f04082e0811a55000180801e087576d00006c80208584dc004e87cda8001608011471309d480080662fc002a0804b4300089880120ca877700000480160ba5b8005c080042d0800509005f910006c2c854001029b50c0006080036d08009f500421900626639bc00060803419005a688024080cce5000c80801ebc9f6c00280800233025e548020080442300353c80d208002b3462a90801c07f7880012a1f94c00181a286c000808010211e8264800a1edf20005c08005fb3df86880588e0f08002a07656c0002081875d000160814a080017b076484803079d1bc0292080fbf300016885b8335fe800e4021a5000140803eef0050088006080028333899c805432a92c003a1473000018080083301f6b08038080035b2e91e08054,
  0x3e5cb0000c09ddb800420809809005f7c804a890360004c5a3bb8000e0413a400ba08001e70e2d488010081216d000108806008003e52f9dd880a40ba730000a080a49300129c800e080016700c0a0800c08253b50000c88244afe9c00018073ef00032080033b052f7c80180806fe301d21c802e15eee0008a323004016e08000c5016650802a467d3c00260830b0002a084d40700006480340ab5bb300000c807a080efc3000260805e0800067022c5c83b00208e4001608326530002e88014091167f000010801808020ed03f1c080100c49e0003808002dd1d24f0851608887830000a48010187674003208191e10002008010080398b006ba080420ae8940072080130d05d708803802064800040800049094800806e08000a708002390ac45d000a080ce2f0005d080120800aed0467c48026080062b024860803a0800cf717cf1c805c032ce40022059310003207fbec0004,
  0x8000e508001990678f50052038850005a0690cc001a0a1ef5f000008822c08029a70ad0108018080065b0ced008002524fcc00040802e930656c4802c080085d822cdc805408072fd00154481ae454338007e08017bf17283c801405c17400060800b5766a178801c120690005a082eec100054c836648087001c4111bf800420801b2516529c8012080023b30e98080660412e400b409bc44001c0888e40020033b4400543c5d1c0072272af800460807b370023ac800c080149f002b5c816208008f95473208024080006d08001f3086bc900802040c8001e080780700020c800c0324ec002a2695900010021210001447cbb8001807fda8018654eac4001c7938e400180801aff01baa4801819c1c400380844afb000094805e0801c09000d68806808012df001318813201d0540414080fb1700010c81725672e800420800f4764563c802a,
  0x8022390712908046041814004204aa6000200800d130020e0802a082686100014c801002ddd400620a35d65000008805e082650f00015c804e08002b307ac1081a60d51ac01de080006b075eb880f80803d0d012418815a15dfbc0012b4d50000141939e8000c080004f8c6740804237003c004608071050002d080f80800355014ec081b026f7a0008e021aec003808004fd1aebac8028bf48940032080051b3e34a0809a08002570f9234809c08021af01302c8054083371f00039c80d408000b5019cf4803601fd78001809c2d800663d26f40064082658500053480d20aa7f0005408fb2eb00001880020776b4003a0729f000683dada0014852e27001580800e4b00d22083c00776e0007608001012219ac808408006d94c992c802c21a0e4002208000e90219f080020bbbc4001c0800de7001a948026a621d800120802ec300104c8048,
  0x803e570036608012363dec003c080a321000774801a6622d0002e067c14008603c9b800d813a94800be082706d000ec4823039d7bc005a07edd80076080b9f9001e9c80060801acf002eb08050080145900e4d08010080059504a1f080500800125154c30803608033a1007c64809a08e83001642411c8016c02a870006e08b52c0046080007f0394c8801a0800f290b82448024440a5c005a080493d00d4f880360804291002a34803a035f2800120800305010d4c81f2089af6700003080c0080033b249690808608005db002cbc80360802bf30217a8816c100002b25f38080a25e2a1401f4083ed7700007c801c1ba95c000208021e500d6e8804e081681d0002a480d8083f5450000448018080009d04a53c80280800a8b4b31d480060e9640000c080249b00d90880800e3f7800be0805c7d00933c812e0800f170055f0816808017b32ad7808112021a2c01bc0805dfd008ed4801a,
  0x80158304e45880220809de7003114800ea2c7e8006a08003f103d41c80181a802c0032083823100079080280804f7b002400805c08fd680012080015107804c81ce0ab1a803ba08053f300050c82561e2e3800140805e310077c08076094b2400260811d0d000128800c0845491000050804ebdb704010e240008005e0849c8500018c8020096bfc00124b591800280801b550008288006080648d018bac801e08000f1095580805ab21634000c081c1b300012c806c125b2c002a08001f700afc88066080042500716480026ef0d8005a080101f002e94812003e49401fe080229d005a3882d00e190801b60805579000c1c80360e9ef000220800377005acc801e0802965009bd0801e0804ce1010f5c800c080044900ae24803c210354007208101110001208014cd7218002e08015652f126481d4080001f08001f7246115003e080800b014488814e763bcc0014080d4e10026cc806a,
  0x80067f00419c801641326804c20800b2d001c8c8006081275b0015d8804a080093500184480121bd4b00004081bf910003d8800608013f902565c803c080438b0008348002080358f00a2a080520275040036080f17b0001b0803c01ca5800740803581004690806005c710001c22915800140812dcf0002508004080005902bed880c896b6180042080172301984c802808008537a361c802c0800af30070fc800a08b2289000048808008000f1190258801c080f485000600800208020890024a4800c15118c0030081e2f500015480220800f3107eb40804208039a7024c0c8050080c25300058c8094081a857001f7480b6080013d01317881480694c805ac0974a002660f4964001c2858c400064cd0d00018087a845000060802008000c52e8160801205db440012080109300273880660800c25011c44800c043fcc0010474bf4007208022ed01a67080aa0bab839000004800a08003d1024ca88038,
  0x26e69800c008002c508005e7006619005604131400ac0809949000f3c8036080ac1b00049880bc0800779009c5081560c9e5ab000004846e282c9800660d9ea4020a0802b3300ba588120081f73f0001188012088c9c0022080035500b70080306fafe00036080061f00285c8012083264d00009080080802dc7000a00801c08002a1006bb8801e080a22900078c800c08146c5000474800e0802e2d048448801e0803db504fd2c8012081bfb90009e8801008021e900bad880180821c950000d8804e0313bc00da909a7801e608009857faa74850802c5bc0212081d7650000b8800604693400d20836d5b000068803406aa40004408011450030f88010080375d000dc8806008b806d000078800c08000fb2f19c0804e01feb4000208010c900b420802a080d2590007b4801cd9dd3c002a713c40006e080023b006a3c805e03da58001e3d95fc00240801fe70343ec80380ee91c00ae036de8035a,
  0x80005908001cd118c090098081ed15000158804e082516500015480185b9f4c001e195860002414bec8011208000b501de7480d2031ad00068b515400040073ec000383ec5f000360c5388100000480480800cbb01b94480240806bbf00445c802a0a4b480028080006708002a51bafc9403c08057d30006f0802017e3700012080056500b974806c080606b00814c802808090c1000474817c0800e272324cc81020e555800cc08002590225508102100008b331c4c83ba148ee8002e0754a40054082f33900008480140801a510606dc80c408007e107c59c802a080722f003f90804807d4c0002c0631b8000405d36000300801ca5027d808002080cc19002564808403ba2c0042086ab0003a89dd2c009c081ad4900009c802c022d9c002a08005770223a88046080428301890c8018080354100093c801208000e30991988030080014b0228a88008080d9790008388022080628d02795480c6,
  0x29c010001a0811e1500091c80484486e4003408000c7080019122821d02725c9b60001880509002a63cc38c007031c68c001ac256700010080012508004b101fd71003008042910008d0802a3bf6f400140800be9002234806c0801c2d0013048076080227500915082f6029794002e08000c1123918801a0802c1700d7b4801608031c3003cd8800204164400400305f4001a080046301961080d01861b000020801877000ddc80b2080017500a4b880a80801c5500106880e408a31ed0000308420080010d080033501be11001864cce00098080813b0007308036c863fc003c080016101030480060805fe3006f40800c0802a9d013b98803a080044500477c807201d730000e081193300016c800c08000e501be548066031b10000c93e188005e08025e100be2c815e0313400016080059f035f34800202597000c00800257016bb0823e080067f10e3cc80b40800a39007524801a8063980010,
  0x83ee9900011480420816a950000c08018088c9c500003080724aee84001a0bca080124081f9f90000f0801816d100004a061cac00180804f1901c0dc801c08000b3080016105768500cc080003532181c800608007ed082aa08008080036d004910800a01b234000608045af0007508074080474b0041c8803457b46000f2080150b04e4cc8126088196d00017080841d0f3801f208016f9005e048070024504003008050710013d4803c5bd90400320802665067cb8818008006a300a1c880e408007cdb7746083060800259257fe480120800f6b008810802e13f5cc002409e8b2100000c8006102c000080070f000016080394d00468c802a0800bcb0e5080802a0800eef001a94803008254930010d48030080071300684c800c080006702e2b480245435ac0072662e0800a20803637006bf4817c0ab01c00100801d0919c38c802a080ce650001c8808a08001a55c801480b461d0dc001403dd740052,
  0x4a5ec00080807beb002c0c804802667400a801c87400520800679003f48803e0801387005584800c08002690277dc8022082c80700036080ae01f6ec003c26268c03a8080787900303c80e621ca10049605b38c008401a4cc000e0419e00034ab6468000c08041090008a08002031d2c001208367e7000298801e080ed41000194801003021c00024ef278000a4cef3c008c08027c104dd8c80040801ee30036b4801820db640002080c827000f5080180896445000040803c080163d0229a8801c1352d000961d6bbc003003069c000e01bc280114471440010208f98401aa080b629000238851c0814da30001d0811457bc180004080004f2ac000805c08023e308822880460800c113b32bc800603a6b000c80f4420002a0e3ccc00342efe6c0042314ca000120ebbe4001e90a680001e,
  0x81f3e50002b48018080614010e08002d7006668808e08008f901500c812808037490364848288ac60cc02e80801183003f948078871114002e08053ff0162c0807860f03000243f92b8000602c484002a0804325000558802615e08c00120800a6f033b4880400800065080007f0c2e690030031c6800026e6d7c004208000830242308010083f03b0001b080ce9b7a1c006410df4c001e0811ea3000a508018080011b01a160806cc2c5f8001206848400f20883627000080800a914c94003e0801d090669d080040803e090210a880ea0801b2f00a76485e8ba49140062922b80000c0801bd1005098803008018ad001778801e082c8c700038c8024209584000a164a3000543df8a800240800ab5004f80802c08010fd0018088048080040f406a08800669bbe4002201c48800440800e2720e0c0806a0830ac00d40801ff3009ca480cc080346d017f248010,
  0x8007ed0c76dc80340826a95000324815203d2e801d408012cd0076f081083c976001c80817a13001f30802208001b1015e94800c080134f0046448044171cdc001c300bc40020080487900844c801c0800133080035f010cd5002cc087a4001c0827a6d0008f48006bccee0000e0802ddf008adc804803e8e400a602ec98003e08019cf003a54801c1034340018080003d04203c80d2040260003608020b1000b3485fc5e1ce4004e0806e9301a060802e080022308002bd03cfe5000ed0ed1800280801c730bffe880ce080ff8f00236c80460800049078210807408004eb0067e8801c0849a330003f0803e08018df00116c80340801e8905007c80560800abd5240c0800a04a18400360801a2d1a0c40818e68fb3c000a08000bf022dd0803008000350a8a5080180800427057900802426ede8000e0801a6b000b84801c080134921c29480620802c35014720801008003fd01f3808056d65c2c0124084ed9300006c8074,
  0x8c9d87000050805a080089b026c3c803a42bad8024008e938018601f3bc0014b43ed4003602eb68009a130974001a081117300182080484619f002be04ba9c000c080545f012e2c802803fabc00420d77a80008124228000a145d040066080475102c8f880142111500252080024b080074b009b5d01121328e800aa0376b40006113c98010011938800264e0164000a080120d013d8880485a69780078080013d0142f880ae0401f401401def4c00880801c4b042b1c802c08020c50379548028080cf6d0001bc8060080a805000564803c080005388fc5c800c061c8c008008000e90ce23480220c3c600068082021b000bb080b41b1bc8003c123ad00090086990001e98ab9c0016082c9410000a8807288afdc001a2478b0001808010af00aa2080ac08000f101fc98808030dc880372,
  0x31468000a0800b7b0033b4801806d224007208955f9000030803e080766f00028c843e03725804da08003010064f4800c08005170157dc801e021fd000040246d800680daff8003408003fb007890803808003476e15e08036092e1fd0000348096d371e800100800493003228800c0807e710018f0803c0801b05000eb88002a1153c000408004cf00327c80244893840024080e369000654804a74c378002e085f6dd00003c800c028a7c009608000ef295b488050129bd800d89cdac8009c08133f7001e408046080580d0034ec8096080024b009798851c081241b0007b08276080015d03f5f4803208000f1024880803c080122b006578808830544800c208387b30004f480242249fc002a0800a97073b68800408044a500e6708012080125f411bc4801a0804ac3001ef88082080380b00c2ac8018081c1ef0001148002080007f039a40804206eec4003c08017e900238c800a547b300050,
  0x42a6e0000e1e254c001208111fb000460800408001af08bf08803002b8d8009c080149f005d00804a080077904936c80120806a8d000848804608181f10017ac801406f20c00160807669000d6880f2030fec00cc660f4c020e2ac450018202678c00b4080746b000f14821c0367f4004e028850000a08a66c007808018070015b48042108c4800140549e000300808021000580804810a7d0008808d720002a0800649988ecc800c6589bc0056a4d5a8003a02034c00b0a25cbc002808bd7b500009c806c25d52c017a0864a3b00007880c2baa954010c09597e700000c815603117000e00811de50003d080d64790f401f206144000a8080013d05ea70803202a6a4000c08006fb0fc29c808a083bee10000e080ae0829a9100007c802e08005170c1c3880180463c8001208004fd105cfc80020816cf3000130800c,
  0x812f49002788801e08021d70a7b84803a08001150225a88056080135702e5d480420801ad5029e78800453aa5000500399d000b8229bc0007a08001b102cc2c80160801073380a608042d9e02400545c000403680889bdf000034807e049a48001808020c3001aa88064105ff0002408030c7004f38805408002396dfa40801208045c7000e348026080016f0a3b10808a08001cd08004cd00e4dd04300801b7f009aec800e0800107b2aec0802418675800300a26805000008802a08023350049ac800a030cf000140804ecd004768803c14a1900004080099b0055f880300800a990709f8802a351174005408018550029c4801a082ca6d000b088042635984001830aa9c001008000b30800107198cb5005a08816790000f0800839be6000640800049048a3880a46dad100352082249b0000e481ca2ff0a800040801b9d0255908008ce13800064080001f0942d8801a25d7ac01b40801b41003c54819e,
  0x80b7470004bc802408013d90106a4805608539000043906a8004208000e3080014b0102fd003608004a30063a8800e08068b1001c6c80640807fed007164800c399324001208381d90000a88056081eb0b0003a4807c080258d0010bc818608096d300289880b00aed880076080006708001cd0ec2bd006268e9580030151e38004601a13c003e1dc59000700801e2f09d110833c082594900007883c808022a3105db8802e080181d00498c807220ab28001a61202c004212917000121ed22c002a080571f006568801e0805345001b94800a0803a6d0660a8802a02afb4001e71ee78001ac7551400240528bc003c0887c1300001c805e289638033e080d4b10004b4800655fe40000608004d509ff4c814e0804549004d8880a8080107900682880ce1aa664003c05674c0090140bfc010001b6240098b337c4004e270e78001e0802b3303f3c4802a,
  0x805189017eec800608016ed0082f880080803ae5000428801e0817c2f000a34800a9cf9d8000205a52c004624e8080026455cbc000a080232f0019f880260800773006194809a080fa5b0051a8808a082f9030000fc80d49e50f401000801b6b0015cc8302093be1100002880de0244c4032a08007550f34e8816e08005bf513b848006454a50003a0800101080065501a6dd00021e605800648efb30000808000df05ebe0801008004cd010740805a08129610027cc80549b127c0042080352d001ce08036080152507c854800c0800f0b00fc24800608032c9000c30804408008db06e588802e0802329001ac4800608001f708001fd020b21006c0827b6f0000d880320800cb5005e64825809d7d402dc1311a403ba080597500330880967ffffc0006052a30004008087590003f0801208038570182948060081a25d0008c48072080017f08001a500d5a9009c045c30002008038e1002e90800a08545cf00012c804e1b7860001e,
  0x80011908001670418210026431504000c08037450017fc803c08072cb0048bc81a40800e35001e14800a082634b000078803e05abec00600fcb44008e08021b300f69083d40800c6d00269883ba0800d3f0030a480180803517000674802e0801ab10280988036094e2b900000c800cc67bcc0002155260005228000037ec3e4c030080047f01b27c802606ed70001201d6cc002e0a0d1000080803aa5001d8080100801a1100d0e0801814097000b608000e5080052901298d0046091f65d000048805606c14c002203b208002c2efb1000ba3faa74002808001df01317c8068087fedd0000a4800a960588003c15bf7000ea0802e0100a59c80024095b8003a0eac9c00d808006fb14f43c809001b90c000c5ee02400600801de10008ac8068080e74900363480cc081767100020c82ee235d08045a080279d0150fc80621f27a0002a09c443500001c801c080345503258c80a8,
  0x3df90800b00800c9506a9e880c00800dfd30b5d8805851208801865d039c002408049e5026a9c8026d625c8006a9865bc004a08001fd034660815a946c8c010a042f380004080100f0144f0800ea1cc54000608071c90005a8805a671444006608001071c5db8803c8d72500252c76de4000408445b700036c807e0a2588001202c4240030083805300012c8008080c22f00023c8066080421900fed880640803bff00e6a080c208002234747cc8012081dd9b0013a880840422b000240e8af80354019c40009c08007cd9c09f8827c01a2d0000a0816fa900057c80385f99d4005208002ef20da68800c065670003c0800d8504d4d88030080041b0117a8805a05e8cc008c294ca4006a08114f5000288801e0261fc018008cb34b000024803008002e3760674805a02ff58007a080694f000364800a0800511037680800808005153f5e308028,
  0x616dc000a080006d105ac8808608011e7002c14801e0d6c30004e30230c006c03b324005a084a1fd000098818603408407c80803b3900d5d480222327e8001808356050006d8801a0800eed004a0c800411325c000c081d965000654801809e0f4005a0227a0000e0211e400180836e8f000524801287f7d0002a0c1004003408015c10524c480261b1568001008013ff0030d88024082a2090000c0800875c3b0002e222384001a0301a000884f1eb0012e86584c008808001512dcbc4805419b4bc005c0801aab000b84800401db7400069c573000ae0b3fdc01ce0613c80444080035900b790814a08001370800139291d75000808be5c005408146b90000c4809a08007bb054bd080500805ed9000830802a0808c170001f48018080187f0023cc80120800745009e3880168445e400ea08438650000a8800212c8fc0016,
  0x64b3000c653bdac03200803b2d011494821c0802ff5007b4481b0080228500eaf48078049054004c036e34000808207cd00029c800a08001250c2b20800c073758006c309810003c080e2d3002178802001b788013ec0c5e4009a019f680056080545302a98c80a20800d69008638802a2feda4003408001fd0151ec8018bd8fc40036198300003008000e5080015b0410a1004e11a2ac000c080074b786414800c4469f4000608013d91beda8801e367e0c000608033f1000d80809698dffc0024080e9ef001554818602490000d40800f07003f3884f6082268100009c80566c4b40000c68fa38006604270400ac08013f30352ec801408017b900464c80060227900070080a5430003908026081d95300076c803008067450026ec804c04830c000608005171318208036080062f054f6c80120800a13012ab08062291fbc00220800f25010998800e,
  0x38a0c0030080043f0d0674805c10e70c006664d53000d208459b90002cc863c08f32c01c6066c78007408000e30783208018b417f0006a8c391c003c1a0d2400660800025080004f16e289000808075bb0106a880700805ced003ca8800608001b100be5c800202c21800163117840006080018d0146a0801a08126190002a4805408004810071b480340808b130001a48030068cac008c0800449026ca480c40800d2d00413480180800ab5119a0c808c392d4c010e080085f1cfd08872a3fd4ac0024080067f011154800652e6900026206edc004818d174001038a054003203c050001eb6c59c000ca296c4003408079b1001dac8038024c34001c25ba2c002c0b55c4002a080112d2cc8a0809c08000ad08001bb036e490034080013d080043f0117010066080092f7c07ac801e2317c8003c451380003008002bd12126080fc55c128003c,
  0x8062d7025718800a08004812f3cc480860846183000038800619c81c002e083c6fb0001e08158080e23d002690810c08006530023e8808a69e7cc000cd8ed6c006008179f50002f4809c080bfcf0026dc804408008a5186e2c801e08031d5009670801c080763300d818804a04231c007e080f38b0002a8818653447c02980383ac02fc080ecad0001848028583a34002c795e74000c77e12c00461e73f800a40809ebd00116080b80802ba304fa70803e08021c7000f4c80060230c80072120c1c002801d18400240808f2d000e4c80123f3b28004824f5b800a80800ad92f404880020800199357f6480645ed72400e0244864006a08001251a6508802a0227dc005a081a68100030080123f46d4002a05ecf800c82e3228006a02226c009c0800329007c4480cc15969c00180811ba50003cc80322d2b40010c0800841684048802a,
  0x8056710125ac802c2cd5cc0072080076d002ae88022080138700644480c6082d33100016881b262df4402584a40a400240800a3d9d95048054080bf33004b34838208000f15742008030059e2002780802507013fd080481920e000041c1118002a053afc00140806719004844800c0800d2d0113d4803a08043a50309308036b98b3c002408654b300003c8026080023909005080040800515012078803e3cda14001e09eafbd00001080580c9120011a0be47c01ac2cad4c007045354c00c208017e1008410801608b410100003c801e6400c8006e33bd8c0028082d2c300012c802c20348c016e080259309c0b881020809749005e8481fe0a37abd000008802208011a501026c80bc080051b226a8c8046080017b5eae2080360800151108fb4c0180801a2f000edc800e080312d0016b8805804ce7800540818700026119d140010084cb9500020481a44a070c001a,
  0x7b443c007e0809a61000728801c0800b6f0114c08020520a0000400809a55007380801a8bd12c003c4653dc014408005290c84d4801e0915d000360bd374001c08000b508001155177dd0044080032b03a7a480404172f400020a222000369579f40018c60a04004e08051790014c88018415738003a98bcec003c0808413000d4480ec01d864005e0804fa90004f8800276e9ac007608001a300de188032080118100106481740265c40018044bdc009a080bd9d0014b8804808001d302209880aa08052ab001274812c0b8322500000481a40800b03007c848072080051b07e07082fa080739300341c801c08006ad10119c80420818749000240804a080566b00e53c802a080118d3d835880be04d364001e4183e0002a080128f004e548048046374001e08a90000180800061037cb0808608062a5006ebc800a19e3f000060a3ef1900000c802001e4c40028,
  0x1988d0000c0800049080011505d2290018080267b04e34880b40800841045540812808cd0df00005080cc08028db00be18802e096654005c08058ff019afc8028173a3c00320d3b70008401a0a8001e080a4c5000f948300168a94005a1a82c800420800e7100232480240aa73400fa0f7a28005a080010f00ffe48024032334004e080e63f004a40802a080036d00eb148174157b6c018e0824f2f0010b880fa8aa0d400f00779ac00b408d0eb900003c808402ff4c000c08017c9000e1c8012095349f0000188024089f97d000060803201bf34002468255c010c6deaec001ed1c52001160801d890033048012080d43300017080342974f800d205eefc00020806fe9002b40802a1991ec00d26f0098000a1ea9bc0014a5f6ec00242a2f24001c08000ad08001610f9b95047a080035500b3e883125502e4001808446e90001748068,
  0x8009d92cdb0480140802f570072ac800612ed2800720801a1701c6fc8006065518002a2001f4001001d33401c81266e400d208002a5049aa0800e082490b000d3c801808008dd004ec4802a0800377025fc0800a068814004a320f98017e24093c002c08072b30007b4801c2446d4004e0802b6d005cd0802c0802203086788809c08032cf004a6084aa0a801401f8080024b080025104162500241c402c001e17d7580012bb5bbc0084073dec001c48dd7c016e25e0d80032083857b000194800a080076102ade080241e4578001e080221b000e0480360804561001350803c73b13800483cdcc800960807b5500459c803e050ec0008e08001f3049ca4800e738ad800340800aed072f60805ca4f2a80034080008b08002bd0a680100242c55d800e408a2d0005a0810a6f00011481b2111dd80156043874002e05aff00030,
  0x800e350efd10802808000d30209a080a8080059346b3308006080031300ecac80f2542360003c080015dad5318801c0802063015030802a78ac440008152234008e080017f0121b081620801c3303f15c8008266354000c08507550001ac814483111c00960800f4d002fb080420802f81001f6c805a8f8448002408013eb004150801808fc06b00002083a83216d00142052bb4002a2e61280068168818000a0801a890100748024080006b2a656480609d8d5c0216079e600036cf702c0090080bfad005de48198b477c400da081619f0015d0802e08002832517fc8038333cf40004080ea2f000c9c8068a6784c000c081a240012519170000a02a3cc003e080199710b94080124741c40018303b5c002a04da88013001f9980144080052f0529b081be080bf4d002a14802e01a5c80044080018d01f5d0803404e828001e,
  0x1c1704000a08019ed000f00802c100000d0800049d0bce900101a0928004408003e5009a0080341a1738001e084a1bb00021c804a038d2800040282c00042081e5bf000264807e2a0e40002003190000163dae5c0014045fa4000a08000df080017f254809001808004090702a880980827abd0000c8806631ee8c002ac15f58001c027de0001208004271cf7dc806c0388a4001ec5ab2800186486a8001205f67c007a288620046808002e70361f0800a08013c300aadc80260a74b000280846f33000060803c64ee88025e08496c007e0800d8b04155080140801505004ad8801205fa4400ac080065b0cf60c803e037ed000425267a40004080102b1c08fc80080827299000064800a08000610306608072087da4f00008480f608000890de990801403c938008a0abe7400220812b870041d0803c0582d8000866a28800cc,
  0xc3678000f6080009d080030502e11d00f008eecc002ab53c200020034be0009c15425800c6083b1130004dc81120800c778a0bb880c00f4f6800cc739860000208556ed0000dc80b408002776a0e14807008000110800013cb076d0050b7bdec0034030a74000e5012b0002e08018eb001944802608004559208788048080004304d528806a08199ff0003fc80e002f62400289ab09c036ea29a28013299a9f403400806c290014dc803e0f2f380082ac8bdc000203839000640808c5d010e18801808003050050b8805a0df3bc0122080097100986080048ce2480008040538001c08020c502c370802a0800b7b008b74800204eff8002408025f700097080cc0e7f3800280860b80048019f98002c0893e001a8080093500d8f080802f9090001208342f700009480161ad600027e30d6f4042a08003fd0046b080ce,
  0x6846cc008a0808321006d688062081ce47000c44809a1b97500072bab58c0222080a09d000fd88360080f373005b3882b44470a00016024a5c002a5399a0001408009c79e9498800460fc30000e080044f0077cc8016080082916ff68805401db80003608024d70416c4808c0800b9b001d84800c4ca7140108b10c3400041803240062081fb7f000fc8804808013af1e8108800cd66220001e0801d39186eb4800627b75800220a650c011c08162b300019c81140801499207794800a08009f50082e0800608004d52e60448036080033b8a26e8801a08003d1008714801808000d3024e74840e21b5180048caa6f8001c28a2e0001208278810000b4801808000e908002f903d4c500260fee0000700359a0013408049630027f8800a08407e70000e4800805f1f400049d4eec002408004c76de78c805406adf4009c0806f8f00e0c4800c817fec0066,
  0x64ab28005a04ab1c006c08003ad0ab72482f408019c704aec480720805437005350804c0801b7316c4b8805609f1cc002204d0b8001a0803379002b3c800a080017ba35600802c21b5e8004c01fb9000ba080da5f0003848062082e3fd0003288088058ff800140800dcd063ca0806a08000b517253c805a0a0668000c08001b718900080300800b5126c0a080360685d4002cbb5e3c006410cfec001e0800fa700a12884ac08000e5156880818a0800907002ba4800e080075702a5b080465998ec002a0800a61001e30801e032e5c003c080ce15000d8c808c06e7c4014e0801d8700e5f88006b31bc40012aa22a8002a52a9c4001e3c5b980086080d9430017b4802208004b102218880501fd3980006080203307ad1c808408002c5021f5c80040b3034004a1bc42800229883a400145e6b14003c080089f0258ac80f6080026b00db68802e,
  0x8006490027d883aa08033070015ac801e044dc800640346b0000243dadc00cc0800fb300d42c800a080259f030f00803008001b11046a0801a08060df01e02c8022592698001e8d0f6c003e05329000100800acf017bb080840800a6f002e3880260375640018086a3a300010c800608000590490c08004080028100cf188014080150b00fcb08054080f8e70035188048080016702f198808a4ca21c0048080085301a48c810808052270020cc80a608a4f8040808002d700a2d880780da3e8001a080205104514c80064e04480010085638000808001750c37e88066081f477000104800a0d92d8003008006231782a880609dcf98001a199a7400120937861000010800a080011b00e0dc80200539bc0018113aa4003602bb200108080db730003d083a81e97c00024749998005e080028701f50c802a08017f5002aa8804808129c70007c8802a080049d4be2d4806e,
  0x42a018000a08015b503e2ec803245af10002806ca20000e021c2c003608121af003e78805a1e1d8c00100802f4d017a3c80260804aed0168b880103c0c78003c03cae0001408002a10082d880720bf6d4008a08016eb00c800800c080160f0084e880d20f18d40034080a4210002dc80a802d0cc003008016cf06f0548186316aa000a20800745004d7c82600694c404d22a4ed800120801bd112cf0c802608028d90018888012b91a840024078a6c00e4080040701e19480b40808bd500211c80483b50dc001028d82c002699f9b000220800aa906191480060e07600056b40824008a08064210174208010080068308007d3002c4100020800943958d14804608000832094f080480e3460001208002f900ab54805a2b171800360586140006be9470001208004eb007b9c80ea080013305b878829408000ad8a5df08114080094d25fba880c0,
  0x800d03053c00800a08c94c000c14ac0c00ec01d48c005a0809af3000308807c0800c3101c770835a061a1c00a20cd458014ac151d4004e0800089290748804a0283c4003608430c300008882bc0b38b00162080010d0b0db480300800287013d948086083bfdb000580801c0800ffb001788803e08000c705561c8006029a400036080177b0f9f1c8012080090519d4708012080293f002ecc801e080007108001751e2e91005841f22000320800067080009502ba4500040874c2100005480840805bd501a1cc804a0805cd701afd880660800fd30090ec80120345e800723f47d4001608089fb00dd2881681c48f8002408076c3017700805c056f98000c08007b504e130804c080026b08003770173b90104367270011a3b249c003c0d4c3c00b408009ad02068c815c08005ab00337c821a0802335000ab0819e0833cef00014480381ac82400360aacc800301a5798003a4b2a24003e,
  0x8ad981000040804c0800685112728800c080013700fe10800c08051df00b08880f202c8840028080349106899480180f3594001408483c500005c800608000711f07608046194244004e080564d0112c8826a0801efd00c7ec8008098acf300001c802a13f60000520b89bc000208031f7004408801e080032bced15480240802b330b912c803c27453400b8080018dc5f214847a8a6a38002608013af00227c802a080175d01a6a880340804451000510807406b8b800544bb3e000060cc571f00000480100804e8b012a14802406d95c000e0260f00010080024b1bc330802008006830031f0816091d1f000e608003470126dc82d0081aa370015448018080048bcba34c8028080032b06006c802a080383300087080360801feb00408c80420806ccb002580805c0800133080017f0235e9000a3717540074333b44003408006470a9a4c80022dab2000120955839000014800a0801d5d02f9b880020800167011cb48012,
  0x4d8bc038410af3400140b7964000c02136400180800ae502a16c8010080028d05a264805602aa5800720fc5d400f608018d901e6b88198080031304c168810801c9d8005a08209dd000d94800601e908003c080302300c4a080709b3700002606a30c00360800fa7144a4880580800b15001d88804403227000100805fe3024030800608006c5a96104803666937800300801e07000b58834ea47a4401b0080103d017e448098080c145009244806a08018b900e1488036022764004e0793b0002008004cd8942308064080033708ede880a8cc5cb8003208ca8c7000014809408005b306a884818208003290062a881b608006ad3f8294800c0806ff700cc648036086057b000038808e4bd14c000e029f0000040793f80036080e02700147c805a01e678005608009f5533bfc805a08163610018588348086ac2d00008880e82424a8013808091c90123a881f4,
  0x2e22a000025f8acc009c0201a40052080434f0003c0804808003b902d03081d41d6e3803ce080144501f13c806a08000430800133356269013e080172705496c807e080189d00a920805008003050928008024080786d007b98800c08268250004a080280803581003630804e04d79c00260800755011a68802a08690c00e408145f90000d48088080021d568aac80a80809947000ad480142dd01c003c07424c0046354fc0005003a8a00012080514901e71c803008488bf0000448016083fbb30000f080a2082bb9100015c803815c4cc00ea080003d5cf36882927bab240210667d0400a209f060004e01ec9c000e0829e090000b8801c0800751002c108066080023306036c800815ef3c0064019b54002c3c838c00222e2690001a0800511040a84805a0804eaf0026c88024069500001816259000180800f2500f9a0801808000a31067f0803c187f780046,
  0x801619083040800c049008001e08001df02222480380dd2cc004c035b14009008001cd008acc806608005bf1a80388084080e3230010508318081707b0006c081e8080016100c97080d008010790020d080963c4d1c006c0801f7500699c80360800065043920804204e1d40002080481d03d018807202d25c0042416db0001c2f8b78000e0801669002cbc800a0800119080071f016c69005608010930017ec800457a86c0024c42f6c000e080011b08005290191f1000604cea401380803f3b00e59c819c092394001408018ad001924809c08001fd00845c82020800ac10025c8800cd60a40004a1c2fac016c0813a5900399c82720800641288d7080820801c4b00162c80500800bdd03327480100fd7ac00b008029110572ec80480b4f1c0012080631d0003988028080b8210003488018080f115001ea88026080667d00045480fa087277b00004880da09f5740064080016f10424480180802903003c548006,
  0xe6f300052b1597c02060800649004900848c08005d5002ca8803a038b440012058f50007a033b6c0076acd25000140a055800040ae540002a058b6c003c08041f900c30c801a11ecc000e805e1100278080364f001880803608014b70021ec80220800665007650800c0800925ba9df88054080101f001fb08020028190000a080062b0bfff4800c08ad8ff000054801a08009a9004f70803674cd340016080005307513880146efcf0001e3b3a1400c4080826f00173480780810811001644811c25bf44007e080232f07014881ea03f5ac00da0800269080033b00e141006a0839c6100027c811c03836c01740444bc00540801e250b7364817a05d2b000420f8f4400460814fad00066080420d18ec000e08019ab002000800c265a98001202422400a601bf48001e027fe4001a08009770041c8802a081259f000c7c803a,
  0x8018710f8370801a07bdb400100800d3f0113dc80080300a400340819733001fa4800ed4c6a8004e41441c004203ba08029a0778dc000408004450083c480060cfae00026118da401667337280026080a9930001b48070204f54000e167540000408a9df90000a8807e08000c70d0374805a080075102d6a880e01aa7d802b802007801360800acfc8fdb480309250ec00a80800a3d792bc48048080109d36ff3c800808013d52d3ebc8030080204d0012148010080050b029c64801e080023b00b82081f2080046300402c81c42274c4000408021f1001b0c803e08006531ef05080220805d950002ac8008445094002a0f92d8002258416c002a08000b3080031d042451003604d754000608003a1054678805c08003f102a7008106086870d00018c810a5f366001201001e0000c080685901f6a8800408726d3000180801acadb04001e09eb100030,
  0x80016148cfb8805a4a35640024090838300002c800a0c20b8005615b2fc001008003fb8855f48026084217f0001c081ae080016107a4b480a4080d17100013c828c08008212441ac83d2080332b008d60803e06b98400222026200092545054004202555800721c75240010340b0c00504977bc0012077d50003c024758000a3a0e84002a0807bf1008250804808006df6054c080260800907007f6c80a8080008b5acd948046080440b0026b882ae08e89401de080089b003000804e0812ec50013ec8018080002908139c80260a0204b0000088048080049d03b738807e051554001cb31fe400560a760800060d915c002a085358001e08013d90061ac80280818a4300141c84a60457c00012100e8c0090085e98700003480e40d08d40024086b0ab000044801e0954ddd00001080280800425011520800c08099cb0070088012080023b0198e4805a,
  0x819afb0011b08090080401b000dd08046091bc03000024801a2c999000426a82a4007c08002c50060e480305e85f400242241e4000e54f2b0002401a3780018080385f000fe88048066f3800a0080044305146880ae99fe34006e7ea33000541c07a8004808005bf003b788024a6f4f000f4081cce50010c880860fdc9c0066080010f184250801c08149b70014588014040bd000d6080062b04836c81ac1cbb14008e080028d2036d082d8080ea19006c20806c2565380016080036d0c068480680613fc0060080316702f56c8022080020b01129880680802ae3004b9880540801b4105b7508006080546b00068c80100800be10020f48054082419700060c803c080081500606c804a0a1f50002813d16000980c8dd000220813627000534800c08031c3030b4c80960800a9f004d5880a401baa00040151ce0004a08015cd0bdbe48088080356500c87c804a,
  0x4621c002a08061cd00130080700800509bc29e0804e08017ff0022bc803c080950500885c801a08001a501db58801810b7780066b63c0c0054b54d2c000a080028300e8e080202919e0009610598c049e3dcaa802940800e3b03d5d080480a5c40001c0ec3b8009617943c01be6fa0a0008408016d301b2d8802808002d701b0a8804e0801c4f00aa0480480813f190004ec80020dff18002a1178a400540814705001f3c800a0940380036052f8c004201d868005408000e90d28d0800c08003e55037a8806208001cf102b54801008006df050f94800ca5396c004e08000890b37008002080142108f2dc8058087ccc000c4668240018080006108004190a1ebd0006080399503b9e8808454aef000080244a00136066e7c00cc163374003c09d9d403b61bfb08002e0800593004efc80843160bc00e4c9d344000e,
  0x80064d03186c80200804fd9002a5c853a8daf180016138f5401c40801e01007b4c803a4cf440001208039790293c480860813c1b0001d0800408001af03c018806608005a7013074801881ebbc006ca6779c010e0817daf0000a88044a96af0005a080881f0001f4800c0800fa15f130480460801183004ff8804e056e14005a080003b0d0bd8804808011a70091f8804408953000040970380024058980004808006a36abed08038055480001602d83400140804de10014b4800a19f7580014080043f08005770070d1004008003d73ab1b0802c265088003c080028100c6e0807e1241e4026a080e0e3000f7081cc8eefa8006c08000e90cf8a08068082466d000970800a080045502f754806c86db6400240800805004b548066080238f071250818e080021d01876c81f69f1a2801020800e0950a72c80200ae614000a08004ff01e0f080440801edd0077f880280806887000af88002,
  0x8040b1002a9c809808fa44000a08015c12104b080240802069007ff88020d07e1800100801051166758803608058df00618c803e1426a00288034790000c5b1758003c08021fb02b780802e08121cd000294803c0800f2502c2a4802a21dde8004e0800b9b019adc80140b2a0c00e4080163d14c3bc811a08002efcf32f8806c08004192225c0802a0801849121de48004080327b0028d4803c06252c007e4058d00018081f5230000c0804e08012d1014f4c800208069470004a0804008051070038a0804208159070004148150ce3b140008b3723c042408024cd05543480cc27f93c01b008010f300117c80560800043080007103c2810058061d700036050bec004e0800469037c088002151e8c0082080201d0a374080564aa56c00ccd6602401660b847000080ac52000de08030550833248012ab62c000043a58880006050964001a0803b4500abc8802e,
  0x80286101286480260bcfc000120813bd100023c804008004d502145c8140075bb4001e0800bdd095360800a0800bfb23151c802a08272f30000a8802cba63200070080027701af40806c084b9cb0001c88002c683740052ae504000441132a800645f6c70006808069650018e0801808008530633b08004080acbd000468807e0804d6b005b1480d8085305100009c83240807c8b000354810e50a6a8003c24096000e60804b1f02818c8048a3424c03e808006bba388c480080805a010002a480161f7c280044255e30000a0802f6f009bac803e080023b0083e08048580030003c20676800489a0dd8004611f9c400260801813000e508028a44c60001e082800d00008480aa06b2d0006065a0100016081039f00030c804a0800ffd00fe3080a00800209008130818e01b04c00ac0805cbd0019a482c0221dc4000c1ce724009a03ad70004e,
  0x30ce54003c0800c9d00149c804208ce9000ea0805435002914807e06dee000408fad20002061aea000b40810a6f000998801018f49800300805b870063a8800e080690d000a4c806a0800529006d98800619b6b400380801a3500314c808402721400c40a403400741895ec006a080080f0c1d40803c0510180036080197900999c80301407b403980800acf0fec8483480800223d7c20c8042771008001608032cf001fa480180226ec00ba29812800780800dcd00688880200800641005158802425ba30002e2560740018333dec00021978a00004080224f002b38801e09ff3c00680997c4002208025cf02a9a881041d1200003409f108007408011c50135b08030080b15b0037108034080089f685a88802c08003350685f080460800b3f020f4c8068072df4018c2492fc00460802da900075084a6d1e244001c,
  0x8017270041ac80325b77e0004608000a7359fc480446f059c001c080877100b8ec800e0acc7cd000008806008070c30002088070080110b30067884da08012792ffde48180080031d080037101b48d0020080199901160c8004080098f01fc8c8012332da80038240d1800660801d630231a48066081219f0015d0803406a30800501b47d80010080854f009b28800205ccfc003c6e2c8400160802e85021420802408010e70090d8803208002830eca048048080d559000494803c080188500237480c4080337900543c802a08f7f000080800293007c40800c375848001208097eb00f7dc800c85429c004608002dd0dff20806e03c2bc0066102da80042b47ff40072d11970000a529c44006c0826cef00047480200491bc001608046f9003a08836201994c032e082eda700097881e6080017501ea8c8012080164f03eda8800c0801ec11338f0800e080106937ecbc801208005175ef67080d2,
  0x92d4c8009e0d189c02dc51d274009cc3850c001e081adef000af080b201a0340018540bc4035ca85bac0132039280000608928b10000348040032d24005a19b6c0001a02a2bc001e049370000401a508000c08007130388b0812e081a85d000644801608011d1024918800e08090370039ac8006664f000058533bb0000208008411a4664800620e54000a008000df046500801e23f67c0062036e00013005526002e208006a37bafd482a22e733800ee042924000c030d5c002c07947400820800269007158800c08003a15108108068080b3c500386080f6080e92d00166c8018cc46f4000ab389500032080dabd000134803008002a500592c803c08233ab00018481020da890009a331cd400081fcde4000a0801a8000c09bb8000080258d00010029c100006,
  0x8004ff08006fd004385007e0800277008cf0803a22dc64006008008f51219ec804408005f3103ab4812431e9840006083a7b70005a0802096e5a000460800f0700a59c807e36a6f8005c081be15000320800a4555ec000202d098005808003b95344688014099e30004e080618b019354803c54b40400160807e010022b0800c082d5950000d8804241ffc4002a08004cf01fa40805a0803aa505e2cc802608009ad46f340803608016af001544812a75fa8000c00802c3900060080440800b290cfa588424b0b7100338080753b000440808a05c65400120805209003728804e11e56400a608002930c6ea08006083f7a900003c80d208012d108ccd0800c3b8f38000c054540002612925c001008065530028448014081acc0046c4ff20005a4b37d4001402e27c00780804f63000b1480060cc2a8003a020c94001a080017b06bd208004082a8b100010880c0,
  0x3e99f404e20801f750035b0807848c58000de15c23c00160dd9e800c0080166900ee388126147924006605cd000032586a2400364f58500004080044f01de688002ccb3d400a2080009508002f50212e100100801e070153c08024070b180030080064903dc6880d82805d8000e080e9b900031480160661e000381a5a900054094eb8003c050d1000100801c730bc2508062054d64004c32eb54005a0362a00456084de510001448176080eeab001858800c01e7d0000c01c718003c080a6d5003a60811a,
]

theorem S0 : RSFrame.seg 52065015000000 52065015997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010104100404144540545014055054100505104405154541145500055054501105105455104151545114005144115114511155155555045545405544554155555505555445145515554154555555544555144554105155555554515554115151555555544505515555555115515545544555545515555555515515555455554555554545555115555515555555555554555555155555555515555545155554555555555554555555555555555555555555555555555555555515555555554555555555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065014991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065015000000 52065016000000 52065015997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010104100404144540545014055054100505104405154541145500055054501105105455104151545114005144115114511155155555045545405544554155555505555445145515554154555555544555144554105155555554515554115151555555544505515555555115515545544555545515555555515515555455554555554545555115555515555555555554555555155555555515555545155554555555555554555555555555555555555555555555555555555515555555554555555555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065015 * 1000000 ≤ n → n < 52065016 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065015000000 52065014991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065015 <= b) (hhi : b < 52065016) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065015 52065016 RSData.cov b hb hlo hhi
