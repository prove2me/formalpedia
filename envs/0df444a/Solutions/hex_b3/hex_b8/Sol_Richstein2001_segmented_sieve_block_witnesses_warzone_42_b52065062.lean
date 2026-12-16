-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065062
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:58.684551+00:00
-- url     : https://prove2.me/submissions/3b81c242-6a9c-4797-a62d-4f8f366d2dd3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065062. Every even n in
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
  0x1332f8001008180ef000348801408044d7000370801c0365e801040800f0d004e508006080035f0092b4809a67a0d0003c0803ae1042a98853c0365000054a150e80210212398004e08072b300c5ec802a080183b1a6a58803a080004f0414b480ba08002d733c1e0804e080046919da548030087e04100003c806617ba28006c080004308001c905eec1007a08004b11a2bd4806401bf3c00260e8eb80040080013722a2f8800e05b46c001008003f10154a4802408002e705f76c800e02fac8003a2b95240032079e4000c6080080f008bc48094080b0e1003f9c80600800d3d026c4c8008080349d000a4c808201d658005c082a02500008080040800cb5007038800e0810f330034648028518acc00300800d2b02d834800279b4d8004c08004eb64a1f0801a0800223014cec800a0813e770000d8804e0800ae701077c8006080127d0a5a20804a08001cd080021d07af5d003a080170900d72880723fbcac161e,
  0x810c6700501c8066541c980012080026900f96c80083a35a40036030658001008022db0018d8803e08026590008e48226080e0e300015080c008002ef01fd70819a08013bb1d4adc80a084fa5c00ba080f421000e8882be080092306c15c80080e7b6c00304eca2400360800a8500973080240803eb900e19880c40800107016e00806096bf40002c1d487800301b3d78002a67bb9c007e0801e95064a78800a054e3400a80800a7f0bba3480e0080517902a25480f6845368004c08000b3025f50800808008ef00428080100c74a0002ccdc6a80028080011b08001e7117e89004239b754034e2cbf0803622a1a84000c057d24003008011470229ac80520803173004698801a04dd7c00182a13340024040f54004c31026c007e2fe248000208077c5000914802808005c908006df002a3d000c71385c00260ddbc0006a26cf4c001a,
  0x81a19b0004e0802c1ebd98001e02eb1400243d703c00061779f800120b623400ba2803a0005e0801387009084858a9d3c30005410000539ccb1880062299e4000c0b79a4003408002c5080046900a075007408007eb00968c800a08000672c7360800e074e34001e581318003608026d500293c800408016ed00224480c608043e70107e880324136740046b22ca8005408006b9196cb080a40cf3e8000a0800b0300942c8086080810d0008188006d661ec00040931a1f00000c805a0800dd30d1b8080c8300fb002a4177c1800380809b35004918807e08004cd00afb4827661a21000ea0812b87000ddc81c808000b30800115013dbd005a0c02380016080353b0469148006080a0750003008018528d5000245e82b8002c03613000460800e210068348048084ea910000fc806c8819ac0020214de400d60803d9d005490801a1f7144001c,
  0x100f840006089e580022080556f01c7948024080032900552c8006081002b0005a080080402b0007c08004fd06ade8801e9283ec001a080109d17409880600c8ba8007208071e10006148016080124706cd6882580802fe7000bb883a4080083f0c556080241443c80040080103d0eeb18800808014450021e880220225e400b40767ac00f6db73b0014007a030009a0806db100e8ec80c80802d65044e64801208021e9000698802a076fdc000a08032cb08cee0808a26376c000208003ad30b4f8804c11067000de380f9400ec080048b23a6d4802a08000b560f7e8800a02fa6c009008003a116bef4811608005a70027288138042e08000a080041903f2f4802699d19802bc078de0010e20ba04000c0800ac1004b6c807e05d930006e08002d71233748012280330005a0816a230007ac80a6080048b0158d0806c08005cf0b4c188030080017f4bfac8806c,
  0x33b18002a2312ec003c02513c006008115270005b4801e0804c0d0017c0801e08001c1015acc802a0800dab0025f0813c080215f03e6288066026bec01200802e5b0011ac814a830118034e14f34c004a0800edb0035d880180800e7d2f3f48800c3186a0009608008ad172ff4800608045af000668803a183c84006e2424b8004c0c858000a804d55000960800067023bec826a08003139984f080323035a4001818e4ac005406b45c00d604333800064f227c003208060850118e880400804c57036c788008080a58b00606880460800c910705e4800840ca240066080048b533fe08040083704500006083260677b400669957b8010614affc01940800f310188a4801803446c000c0af8f400181193cc002253aa38019a0c8109900000481b60c4f1801360800745005604800e114850002808012310118e0800e,
  0x6bd0340060080061f002ecc804e0201500078a8d420029e0b5ac4010805604c000203c950003004927000e4abc1d8008208000610b9d0c808406132c00563fb89000b41877d800884647a801200800ce3232098809c16578001b008053ef002760802088dae0001e02b4ec002e08255070003a8808c02c11000240800a99001c588024b8d8a000401fd5e0005a080004308000a31d238d036c6c906c004a71fe00002e2d4d94009608009893fef5881b8030688006c59c7d00006035f8c00220806a7b00066080200800971011c608018080226701a6b081f01d169001da4d5374006c3a6044004e0802ba500c378800808001df00d058801e08692ff0000c480b4429de40006080c9e30015888022080567101970480ce08062fb0003c88060227f1800184657b800040800c250068d080a4,
  0x930f8700001880de0800b990b81948006080001f08000c7074041002608002ef100f34807824dae40024101264009601bb30058c0811117003eb8800e08b5b79000074804053531400380802a8300476c800c0803ec9014a6480641e4b3c016208007db0058c8802408002cf03a980801465a428001608043f1014b8c800608032b7000ea080560801e891930c480180856ab500004480a2080010700eb008054bb7878005ec1dafc016207c878001e8c1d44001a0800a31002a8880840804a8f000e60805e048624004e01c30800d208008dd00fffc844a9330f000a242582c005c042a8400c60805c77002618802e0805da9014d24800c080020957d5b48014080228502a10c803056321c00040718440024041cf4000e08000a70906e080c60616fc002a023b00000cae5bb8001c0802ab9010fb080b6082717500036480b833d56c004a03bb40002a,
  0x8016a900d854809e70a92000e8080000d08000614d8b9100b682f66401d208004a3235440800c0801369002e68817406ec4000320800aab0036bc801015774c002008016f70797fc80480801645002464809c080020b12f07c80360703a800120b7a34003a1c2cf000020a387c0030080151f000d6c800c080517100076c80a8086f86b00019c8016163b1801587eb7c802f808b0f0b00001880500ce828004e3c9cbc00289f645c0044080ed1f001ff480340318fc0008080230b00fc44804608097b100078080bc328f18006a06b19c002408020b9006dec8050080172715098c817406c04c02ec074784004808b6a4001e9141c0000602b7c4001a0bae80005e080074500636c8002080018d08e94080940801a8703b7d882840bc210003c0e4248001006eda800200800a7f1d8cd880f40802851049230802c08014e716c88880b8,
  0xaf6eb00036087e8230000ac80700800d8d0b85e48006422e08006c08000a707770080d808005290aeed0801202166c018208035a107571880540833d130000808016650cdc00380242fc001601c758003208000b336b32c802e080074f002a18800c080010d030de080500848b3300014080b408056830070588034080152500d95080961860fc007e111f78000e0808b5d000a24800a11f1a800201c03d802e808006ad0789f8828205a5140070080016f03513c802406b52c003c1b438c007a270bf0001612171c008a080035f006db080268b10ec01da080069d034b50800a01b6e4006002f49c01220805053000428800c0805c4b011300803c06416800040801ab9001c80803c0800d2d037998802617a5a4004e0da7a0000a749424004a0801c4f0622d88006067124016640b6600090031980015c08024190016088276,
  0xce1588001a0801a2d00a82c800c084f5050003d4800a080002905b8d8803e0844d430004cc806404497c001a2206d0000c080033d044048806601d6cc00480625f400b20815529000af8801a08024430045ac8004061a4c0002297f38001c08002ef011e80803e080017f3914a480a80807735006ddc80780803299001fac810008001391b605483c6081c96d00037881a40800dc97079d081b6082386d00063c81c202b80000440197f8000c0895471000020802e0801993029c94801e3d3ed800187e670800381caf38001e080650b00140c801843fb2c0012080022d2e79a880048be7b000500800107028250803c08315110000b880ba033f7c00ca13d5b00044080002b210c2880b808013bb000d3880368c58b400a4080025900731c8006084a9e700008880103fffd800368ef5240056d27b80003608055fd007ff48028579c54003e0826347000848860c,
  0x800d8d2f98e48016082313d0001e080aa080036d0164a4801608002d703b8e0801e30b2ec0008081ab790003ac801c08eaac00021eb798001602433c03500804bad0003d481a20922d85000018820c08006b9013bd08150083fac700017080720802c390062bc801c082c0d500021c802608197cf000748806a0b13240008080f0d900414480520800133050160803201f72c008808003370957cc802a09765df000018815e08003fd08005db005985003c080095f1f42b4800609e968001e121a140034080083f00d05c80020829d4d00017080880800b110188a080020809f6d000c94806408012cd00279c800c08f530f000054806c08009c700245486843f95c4000203fa480148351af80066080063d01550480020aa6c8008a08001010a0384803c08000c1080010728b4b500360802513000980801c030828000c649a70001808005e7005d00808408010f30ca968806e01e15400e408e7f9100001c80360b84c800a0,
  0x8009a31e5d50805208003fd00c48c800e131830005405783800d808000b508000d30bca0900be036294001824f3e4004e0803f41001950801408007eb339d488046080094900594c80e0080048b0039048012080059f058558801c08001eb0961e0802a08ffcdd000054809608000d308256080f20806a8d0013cc812602a230001e03f614000407817400140f892c0084d739b4026a04ff48001c083a14d0004b080b4080184d204d3882000b211f100000880de1438fc006a0800bcf3b99588050080002f142508800a080ac390010a48030679194006055a844003c08002f900c9fc80362b11c0001a67c634007c0935ce3000024802405daa40042080eec90026e8800c069e7000060bc22c006008000c5080032903c95500240807219007f44803c475734002a190b3000320800cb30cfefc80460c10e00042812124000c080112d19d12480860632480036,
  0x802e2d0146e0800a320c1c00988ffefc002e79efc000c0080010746a64080f20c2a2c000c08015cd22dc0c84ce082db39000b98820208090fd003f9c80480806781002bd48048080075500f9b4806008002a500af74c03e071c7801480800f0d001968818208003a9008c7480180800685005f0c801e295738000a0848aeb00048c800c29f9dc003296def80016080169700177c804e031dd0003010af100038172360000608003fd003aac801811fbb4001015048c00440991e40084a2b41c01420800371004350821c08001af00f3788264034e3000380803445002440803c084eb6900011880fa0819d29000d5c803c0800dcd01ad2482e813af7c001a578a28002a0808fef00046480120804541000aa0800a0800a63026cdc802c0fded40078080048100335c8004080833f00f8dc800e08205450003a0802a080316700880c8012a6f6d800dc080a6e70006f08230,
  0x2e9b0000b401fb48031a03cf94002208023450060608044cd9cb800b405bdb00036096df400ba8cfff0003c080010709a9e8800a4ee904005019fb0400461de368006c0dd34000600805bfd00300080240805c51000528815840de78004207e734013608023ad076cc8802608007eb5bcc6c800c0822f9f00044c803c02b5ac0040080642b014b74804e08311f3000060804e98e1940014080051b43ce34803a0800757031f08806808050a10024c880a2141224036008006fd00250482f20800593343a7080846f4d28001887a54800aa3d7224004c08016ed00498c8080080157d1922d48016053460001808050350009f0802c108ed80006080045d01550c80224baff800560bf0db50000048130082327f0000fc80600c1224005a4f33f80032d313cc0010080005909729c803808627c003c8ac1f4001e,
  0x846b3500015c80a222c7b80056080243d00de9480360807fc30006b080047eab180086080169300230c80ba0800841001ca8811808023e30d4bf880020944bc009608001a5011ff8800407c02000440c58b8009618ad5400160800d850e2f808006088d92900003c801405a8d4001e080c2d5000b90804602d0b40002080046300d180808a045fc40160080003d2e299c847c18afc4013e080098505f4b880dc1b4c80004a08004eb0d26dc8028030024000cbbd8440024080002f08bb3c80180871ed900009c801a0fb7e800041a5a10008a080151f004a34810a080510d022438802e0800a9f008f04801a08099bf00066880f0080007f08000b3024a190052080c2e30004bc80142f41fc003c278c84002e8ad5a8000601a31c01202c83ec01220826c39000268801e08ba9b30000ac8042ad34b80010256218001226a63c0014187bac026e,
  0x81c415000cc0800608034af012ef4808a0802b6f057de0807803b730000c0800d3d23f6588050080480b00b078801004a718002a080f03500044480604c42a4001402d67400160800137108330802a0804fdb001aac8282080406700a248805608000f101354c804e080224f015d708046349ee4007402e5140022080560b0002e8801a82ad8c00360801c99002068808208049e50024248104080136702dc8c814408a58f5000044803008022310077748016084436500010880300c84d8005a08083e9003a5c80080c1f31d00000480100ba2f40042185b50009008036af000990800808031f701b820802e080091d027e0480500801f51106a84819604f9c8000e02776c05c403638c00060b22c800640800089a38cc08002034d6c002e1da1200036080187d0c441c800c38e92c001a0e59e800ac0800295161370803008115550000f0800804dae00072092b72b0000448028,
  0x31aa6000500809221003ac0809a08002657ce5dc80260800be10ce6c081ea0801843000fe48390080080f5f919c81aa345fa80054237870000808002a50800773005a41013c0823ea30000d880780801271189438800c0800e0968394080bc7c23e800040801ac9002f4080200800259054400803a08dbdc00503a1a1c00120800551041668809608134c3000a3c804608000e501a130c002080006d209ddc805a047bb800480242d800ae0800f67002b048096080c29f0091408034081b7db0007f880ea080a6c006c08006530657b480960f27000008082fa5b0009b0805a6c2a6400120574d8001e07137401d80801597328854806e5036b000de08000532c5f6480ba0800751008960800a807054002c1944a4008e14c1a80018084b8d10002b8803c080285b0018f0802004c310000c0800a3100f788819817bee803cc0844015000110800608b74400461b5fe8003c,
  0x374c8008e08007cf00cffc806c0801cf301b21c8134080094d0af2bc80040801b65001e6c8312080014b01248083a40258e80048088a93700008880ba080b2b7004ccc80040804e3d0050f480120a1b98006e080f10700635c808206ce8800322208dc00829c3fc0000c080085d001f98802c080d687000a1080040803865068bf88030080fe9b000e8880320801475010f04801608026cb0013c88008024b080004081d4af0000c080926a4e4c00342257d4003e031c8800061427ec001608002c5005d008038080d8bf000e3081ba081f64f000384817c3c9fc406e80740c400369e32c8004e02010c000e08086b3005ad080040612a8002a0800c5b025d6480180d593c00085a5264000c0822ac300072480100801f7511f5448008080cdd9000ac4802408047ed0014248060730c6c000a0809bc50020d0800c09510cd0000188030080004308000c1093eb900c6082051300018c8066,
  0x1cd26c004001a2ec000c086e8c002c080028dd387b4800c08025f9009efc8004080226703b1fc801208010252853d8801eaf947c000c0d770c007208006df0136e0801442c238002e08003b90ad04c80080450dc00129c30380028080027726482880120800d2100957c802a0800c070045608054080fc610005588026a3756c00580810e4d0012fc80a20800d8d0020e8851008375d100079880aa08187f700013c80700803d19003f848012080011504d4c080680445d0003412ae78022e0800cb900686480f608015112a5640800208005ab043f1c800a080029310f9c8802c07ced0008808001511cd040800e395524001203d000000c0801ae31bb738807e080398b00184c80369c488000300811fed0001608030072c4000040800f4d04732880380809133000668803c080009503c9b0804608001150800371016a1d00360bcc5800724bf66c0068033df400f008167b300016c801e,
  0x8003cb019ac48060080e2750033248018402aec007208007ed67d85081f40808957005e18800608093c7000a04800c0801615007b5c800a08008e980d450800c0801795002688808008084ef001a1880765557d4002c08316fd0000ac802e12feb8005603b23c021610f6a0002e080051b08472c855a7763f0003c3a5bc800400837f4f0000a880180826080012080024b04dd3c80360801f850263288038022e98001608000c1062f7c806226a59800160800b651c59cc800cb08a040006081ee17000168805a0800d3d001194805a6912c000360800047096cb48018080023900fe3480660800053087f78800c082825f0000c0800cc4da48001e080048b008de4801a08000ad080059503e0f9014a0819edf000eec80ae083a12300023880408fa918001815de78000c0800989001b00801a0800e2f002b0c8046080010d65e1408018380d30000e24835c00040800ab501014c80841c26e4002c,
  0x9b66f4001a0800bcf66ad50810e095f2400ca08006fb681420801401dd2800668f867c00187c911400900b9e6c00e408016d90019648046bb4bf800f208194e300023c828c057b94002ca537cc000a08012b921a1a080540a3c0800fc040e0000380800151014f50805e054084015c080472902ed3480c008009f504278c801470822c003c0b34a40036a4eeb0010608026690f1d4c826001d23400e80801d391bc9fc80a42d6dcc00280829cff0001d480620b6608001c08036e30010e08014bd503800a234c0e4000a08313970002a0807e0832a11000054801e08079b700d1e881820507c400ae0800dcd00ae98808209182400b614ade802460801d7b051dfc80ac0687b4008c09e284010c08125db00015c802a08077cf012c308006080b477002814804e080098f0037088096042da4000e08000b5014d80802e,
  0x894bcb00001c80e408014e32d471480fa08007370f2040800220584c00220802beb005388800608023270122c480260800277080033502a32100be080da9f000534806002430c00480c6b4c002a080006d07b000803e5440c400b854732c001e2a31f800240807a570020108114cddef80068924148001c0ac4a000200803d9d0004a080400800abd021ae0803c0800b15003288801e07d2a4016a08002bd1a0c98800c08093b5000200801e080753d00bbcc801c080001f242a0c83200262b40604080045d0800557009f9d000c08001df08002c500e4b5001403202c0066080c0b5000518803c0800233080033d022ac10012080871f000a24801c48f594004e263e68000c080003b1fd790800e94db9c00460801145006cd88012080099b6a4b148002080044f0036a080241b2a380034080009507f4d080260801a11000e24803408012af0361d4802a0800b990040c880242cc5e00078891ed00020080112d4ed9108016,
  0x38d8000060807f15000aac808808001bb0149dc803c08001b7032bd4801a17ebe80054084fc030000708082080044f00851481980c645c00080800c8304d7c4802208075b5000228801208001330a707c80020801ddb002fe080247e8fd800be0803afd000ec4804808001af053f64809e080455501ba30802a08001c101eae4804e0800761010ae08036912884002e0807d1b007d28801e08005a703357c804436c85c0036286958003a060f5400f808034f100417480de083e42f0000c8805e692e7402761f4d60023437033800f00800dd302ffb88038548c1800241c1ba0000c0c2af8000c0329900042c144a400c6049c60001e08117c001e080244101efb8800a0472440042080e0f9000270805a246624004e0800d21028f808096d951a400b00805f650009f48228079edc001c08013690040d4806801e73401b608008bd0113f081da,
  0x80e1d10020708038d2e9c0006c08000fb08001850168b900280cb178000608b5e4004e864e70005cacc5f800360c43dc00100803be100117c803808006f700959c803408027af001764808a0800419004ec0805a08b17e10000b4803e023ab0006a096d61500000c8024080143b00414c800e080183b0231f880640800a1f00f09080aa0807f4300025c811e10500005ba78ae4c0004027bf4003808001bb0081c4801c0814f8f00081c805a080099b01c66880020800dd3008f5c80a8c753340006084c19f0001788012c8be2c00a608003ad007128800c3cc6c0005008002ef05eba080760804bad00354c808c0404cc00044cfefc00500bd64c00100800ec300510c8056aec038002e06408c0012081843f00010880680802065001ad880780808f4b00a0b88010080088300d7b880060801d3500375c80624b1b68004802495800940303c0065c0368a80084,
  0x2253c000c080222b0999fc80181201a40014080706300fe8c80180605b40010082413900044480381d015c00220800029176490803208020e301281480101059cc018608000132ec9e080a40b2312b00000881a80800c0700478880d802fd18035c0831b3b0001a0802a080050905d64c804827e014004c4075ec004a08012d1099fd080be39ca8c005608012df041f18802202487c0032080060d003400805208016d90093248008085724500005c801e08000e90b2a30807616029c016808b344007a01b5e000480804b5900a33080900800fb30418f080ae08224e90000a480d83e6b3c003408000536c20dc80e4080545500225c80b608007459d34d880d649efcc001204db080092085e7230000f4806a08006a34d34c0803c0974e801be086b5c900006482dc01a5e40012080021d0cf530818678bb1c005e08001af0bc238801808f79b100001880187fbfa8000c,
  0x805a5b02811080323db61c011e36303000080800517017fe08006080006703a41480040804c1b0102b480c008005ad10acac804a080009509a4f880faa4553c009218286001c00802a5f0ae2a081641a4098002e083243b00012c804e0803c0d02ffa0807e080673f0073ec8038099731700001482560803b23003d9880d8080758b000288803076e678006c080729b000d20800201b86c0012129698001c08009eb0eebc080a4080130d0464a880602b6e6801a808038b70004f88050091ba3500003880521fe0840060143a0c00ae080028308002e300f0a900180801e4d001788805c080163901e820801299d474004801f39c0004100314029c0806d9300ecb4802808000f1080014b039b950206080045500a19080820800e4b5a9984802c0803929005c0c809a02d540002c0a9325d000008801cce80b0002c08091c100413880ba28d3a401fe078028009a07a874008a091da0001e,
  0x32b7c003a125d00004a080c34900264480120805003000c08800a08000d301863c804a08000fb4367e081b4081e355000078812603188401b608001fd15918084b8046ff0003a856f2c010e080022d017280801e0f8eec0002080b173000140801208658bb0001e4800408001af018c0c8002a92a1000646637c8004402df4001c848205000225a690c000c08003596494f4802c08042730084f4803c4cbd0c00d208000f10f6e6081860505940034bc5ee4001e0832ca50000f0802c080d70b003e98801008023c90c181880540800ad90839d080320dfd44043208005db00302881e64aa23c00224ad978003c080023b4ac4c0800c080019903865880120804eb3018504805017f294004c0802011000aec803626e8600042080103f200acc8006080232901725080200707f000760800b570eefd4806616153800320800f0d001714802e1768680024,
  0x131b00001828cff000ac50c748005608109db000eec80220803ba7022968806e080017f0f5b8480c45bf73405dc2396dc0014080018d073c6c800a100590001409661210000288030080da0b0008c8811e33090c00244bc0e4002a08014b702ea10800c0802eb7009ca8802c080bb430005208048245770007c0801159002658806e0806421003ac4805e08000e908002dd0537c1000c0804e17006e288018ca0ba8012ca9de2000080800599018a30805a6d6f240024082177f0000c4807c16ec9c001a0a8b041000008805404afc000242d3608000c0802a0006c080b50d003e4880520800955010a7c813478a57401ec13cf0402ee080120d166318807c080669500063080143166d8001c7158f0003285733c019008061c7026b148006280c200014307838004c0800293008e2080123267cc00240830e2700078c8002080055d007490801e,
  0x8082f90006b4801208034450008d0802a08097c3008f4c80385220c40040312dd4005408019510992c481ec01d13c0002d6ae58001cce2a70000e0bf7fb100000484000809d270009b4805c0800a6782a53c803c0a805c0036080033d0144e8805808002e700adb8801459a680000c40bbc8004c020fd0002a4dd264001208054b30084a880121494e400b690be880058040848018008008cb016ba880080800b6f1aff688004100002b0ab30080068d8e5c00bc71e654001e9d39c00024081dd370001e88024080d56500389080e40cbcd801060a36740284513d6400d608b82cd000048803809fe3801fc1491c0018e0525bc005208002cf593a0080d4080076d0452c8801208048e500144480b2520ad0002a08074ab00e2d4802608002830118f0802a0800f4f003434804e0800907011440803a0806d4f00f7ec807e08004ff00acb08068,
  0x81ab370002048066080058f42574880180968280042080052f00e5ec815208008cb5662f080fc08001b7080023905246900ea0803491007a9c803605292800fc086aba10001408016090d705000024803c80aa44001e08016ed13c9e080660a4672700000c8018081395100018c807e081396f0008b8801e269acc0014089c01f00002c802412eef4005a08013493d9258800c0800709c8eb10801627e48400300801e0b00284480422ded60003c2de958014c624ad003400804ed103b85081b0087d6d5000090803608003291913f48038996014021608013430520188006082e2f10000f4803a080a2af0018a880da0812acd002e54804e0aefc80156054e5c0004080637d01a2a480140985040010080015d02943c80180810f0300024c800e080013d5b7cb080d60bccc4006c081564f0004ec80808c0d1400e8080108700864c81584a0264018608050930142c080043a42f8002026b5380022,
  0xd95a78003016b1d8007c0cab00002cac337800f6080610f01ae34805403d774001e08008a5307198800a07e354004208519d900024080500800a99001ee080400818d5700012080cc13a6880122096f07900001c835408007cf27f5cc80060802f4500109080289270c0002c0237680088080431f001068803008014b1044388800c08001fd2f292080360802f2900f42c80620808edb0007108010080025f029610803edbeaac01d408003ad0c42dc801008015cd0f885c804208000350800185523fc9000c189630001eb833d400061e1038000e2c2cb4000c02ddb4004c0801c190033cc804e080772d001380815808017bf025e50801c08012df08d8888002227df4000a0800b6f13a2808012080024100e754806873b14c00b2082b2d1000468805c0803a6303215082fe0807f19006d7482fc08021c100832480580361bc00505289d40006570b60000607f54c0040,
  0x7a1d00028107a60001e0800c5f0013a4801a02599000040800da3003a38804e7036d4016a04bfe8036c01f5e001443d11f8001c08003a100daa080300803eff000780804808059e9008f10800c08044f902b1e880563988fc0022666258003c08202930000908018a5c240004a09798400340802a9d0071f480680a158400f631029800d00801d7b0028988078026568001209423c00f201d5f0005802724000542a9b2800080ffe9800240800359b132c0809a0800c0b012ec4801a0209c802e61c95e400140831b2b0002e480942234dc00fc141a2c00a208000710ec880824008005fb588f0080140800a57001d08802a080e4010002448022084d02d0000c08008080219501ff30814a084d3210003c480fa08c1d80188081832f0000b880100801d41005c58800e081f039000d24802e08000e905fa00807a11b9f4005a,
  0x8676070000c080263b8c9c00300d051400c008011ab00422c80c608000fb0264388018080fbe3000238800c0847e030000408018080151f0014308004090aa1f000018801287830400d208018eb1f11c080900338a00224080ce650001a881f20800049080007f1585c502aa080019105dba081281a233000603b93f0002e0807a4b00882c802a0800167384de08002d1ece4008803a14c001e900ab0001208003a100ec6480a2080374f000f7880fc3b5d10003e94f22c002208035e70006f0805a0f938400020800047080005304cce9005208000fb080019904416d001e479fe80014107710001c0a7aa802d2080010f6cc88c82ec0801cb5016cec80260a2bf000d8c5c800001e0800617283724800ad0b3900056098750b000014801c0802d650037ec80480802ea30056f4814c08000711121bc81ea05877000424201a4007e01b750001a0801931048184801608000e5080010d016b310020,
  0x8015cd0022c4813008009e37d7ad481941f727c00780938540006088059f0000b0801c08112390006788002080747b0075c480180298f4002a08a9d00016080786d004824803c059d84001e08915fd0000908020059f3000120595f40082080d6bd006468803c06e31000264acaa400640a152c00e00806d7b01acbc802eadd9000014080317f00f398803a24a2cc0108572454044a0803c35000b40833c08007450cd278803c08005cf02f3d08002307b2c001208003730b04088060080007108001e713e609000a149ebc0078093aa40014080a7230053ec8042080abaf000d4880ae0802d7100452c801e080013908c62080180803f5f0148d080900e1650003c08002871ddc68801e08714c50001c4802a0802987001288800a08002ef004eb48038c3170c007008324c5000354800c0808c5d000e1c8062804308001c080009542ba3080025a46f4003c0810f1b005194800a,
  0x77661400600800b57007f6c80703162fc001204e31800540439b000ae0800a31008484803c08004d5011a84803808022bd020e34800a616e48000e08313d30000748006098feef0000108054d65a4800100807dfb00046880240803509082500802a08012bf005784803c08006f10d740c805012995c00c495877c001e080c101000bd08048080001f0cb340812608200b300008480ba080230900d9808242958dcc0018037f34056e3e9bb00024081a33b000228805008022e502d1a8804608d7e8b000054801a086814f0000e8803a080014b018624802655cf5800720bd34770000048022020820001a17e4d400286b9094002660d9300012035f84007208bd48001c0850b9100003080de0800265080042d0079bd0018080069d419dcc8020880414002808001bb0333248086088da800460807393001ca482580206f404140805d5500068480240800a7b003e7c8074,
  0x8001191c83b480560237e80040080035f007ea88006a2927c00740800fb502498c801eb046b800480839c05000268803a0800161021e1c8036469338008a05dbac005635133800043dcd10002608006ad1abf6c800a67af7000e6081c41d0001cc82320622200486100003b1b9d74802a343bc00050080a5e90001a0800608003c700f6c480480441c4003a080002991179080420835b490000848044080480703289c80302957840012080138b00c200802e09681c0012080050b0d998080020808a4f00155c8090080a9a30008548006080c20300649080400801e95011970802c081f7d5001288802a11345c003cdacabc00600800611005c6c800c080a85f0022648016080048b053e688050056378004208001cd0791e48012080095f005920804808016250753508136080163300533485cc087896b0000f480cc0801acf0f299c800a0804a5d0200a0802c08057ef0221188048080010102e868801e,
  0x4724300040080028d00a890805408001c94087088020080221b00561880b808595c3000138806e080010f00d364800a0800449018618806808020ef01595880460206dc000e0801b250e7970800c0a9598003c02ab6000540800397189848800a363264002008004696475e4800c01a26c016e080009d097c9080040800209995238801e08002a507f86c80ec0882f7b00004480d80800b6f005464811e913db80002022e0400d20800f312effc084c20809efb000974807208fc480022080097732864480322af1d000040707b8005a0800925001dac804209c030002a0a800c003608000653f54f080080972a0003008004270206c0800a0800a7f07dc94801260967800a20803eb900dd0480c208004fd201c40813c080002f08002e3109de9001e04a6dc00c6080002b57720081d00cd5e000fa084aa550000548098baaa14001ccf477c00ec0804e050008b480ae2fe9900286,
  0xe398c00420915949000028803420ccd0003808010a3021d608024031868003001ab4800340488d000060ec16c003e0801d8904434880160803235002f4c806c08030e500bd548014080060737dd448060026dd4009c081e589000bbc80b2080476f00a38082f408002775094a88056091adf30000348022080305b00a0088050081c0450003f881060e71bc00b63a5130004802ba00026a0800305004cfc80785a4b34004608001f703b4f080b408006fb00a998811008054110006888024080009d07b16080281dfd30003c080015d00ade8807a081a94500038c801628c8180024080202912e0d080620f73cc007c0801367092934802404605c005a08005a7002c288054080020b015030802408cfa3100001880320803af300057480700800883054eac806e1d21a8004008001fd024d08801e080061f17f8bc804e0800b8d377550839059f3100132490a340050080685700161c801e,
  0x80d261001814804c0800fa7001cd4801e13fa1000120a4181f00000c802cbb3cfc003a0801a051c8ea0800208006ad03708480340801db3000a7480620810a7b000710801608077c501716c8032080051173472080820800ed500fc24805405a5f4000e0391280064081e55700063080b0068f9002ac080060d034f7881902ddf08015c0d9bc00186080048b16dab4801208016d30c3150803c2013780056080c12b000404805a08156fb0021f8807c080123110b9c08078080035b369f90807a080667300913c8036080274d048dd080545378f80046080179f00ef7c800c0807cdb00029480440800455016244801808df27f000034806a0800b895d1b48800e083228d0003a480160806b5901aeb0810e52d2d400cc20000172971bc803208215f30008a8814e0413f400de0d76a000ce0efbdc016608001af0f880884941a4f500022036c3c000608000e5108d808008065290005e01c80c005c,
  0x4e88b0005a0803c0d0003fc80180800b150030e4808a0476e8002a205524000668ac180014019a5000406a7730003001b0f00012080002b0a6a04803e0895f000f609222eb00001c818008095bd0056d4801644aaf80006080013d0800269031d1d00180807e9d0005ac801e0801ae3001020802408011fb043ff8802a07bb64000808001f3b4364c803428bfb400b6080db17000da080fa0800aa9001a9480ba080485b00331880f008003fd009b2880180802c69028e7880740b1080008aae0dfc004c924c240086087fa4d0000888006063cbc003c08de41900001c816c080368f015ad480480807a9b001eb480261ba4f0002e03faa4004a08105cd001120823e08072cd00051c80de10dfe800444ff76000ac0800a990027188042080099b002e2c8002080017b02aa00801e08049e50054dc800c08009fd28d5dc82d682640002580802f510066d080041d7eb80032,
  0x80014b012400800601f6fc0052081ff1b000c3080080803bb903a640800c2528a80016080cf5500089480c60830aa90002d080543266b8000e080079d0030f48024d70a340006025b98008e080013d08002ab03075d0066080036d22275080140800dc7297c688030088629d000088803a08d2b4700003c8098290e0402aa080399b0004508204080060d0029b8816808006410750a8804e080049d00cf0c838a1a2848005a080ed5b00018c80180b84640002080002508001c109e98100300e4be0000c027a88005a08020e3048c74801208058c1009610807008001bb2de970800c08028bd0023888008b8751800120800b7b451b7480900800301317524803c08acc4000cbe42b400726cc650002803e9a00150080819b006d8080aa028acc021c08025d905794c81440800f5b13612480228edb980026027434005e4c58a0006e08b681b000044826a080099b002f90818c080139f0e8d688034,
  0x46af4001a08001b7036d30803a08637c000c0800445005a3c80360729180074080147505d890800c01d5a8000c0800be902a3408076080009d080021d03468d0084080109d00ae0c804208014331dff8880667b41c4001415268c00f008a350b0000d4804c08000ef01641c80ce080486b02324085e2080006b03f32c809a1efc1801a022f358003008e5369000058805e02c214000208001d32406b8801c0828223000150805a278a840006061110001a080069d019544802e09b0a0000c08013430adce8803ea06354001808720890000c4802e08032c90600c08072080011b010a9480a40e0edc01f20803b1b001270838252466401c204c69800d4683300002808015490013b0801408042230196b881062bf4c4000c080003508000891396bd00181ace8c002a080b23f008ca0800eacdb2400300805387001264804208004e102ae20801e08015c13226c482200801f3901f1f48032,
  0x8038b7016198834c0d2fc001f813e090001a02287c001008006d33e531480300945cdb00000c807a080246b0ced88822040c968002c0648d00028080013d0732c0801401a218000c0825363000500801608000bf178f8c8002036ef0006c08001b701f538808e08032b700069c8086080227f0056b08040036e10004805dcc0014609ab6400d208690df00005080dc6d954800d208000590466a480b60a653800660626cc001218ec0800c408054f701eb7080b09d7b100096037e5c004cb0816400085673440004106e6c000609faf8001e0801feb0c11dc800621a1400102080013300ce4c8074b3a14c01c2081fd2d000c10829a08096c100018483b208032f3061788801e0612240026081095b000130800c0297e80034030b70007462c828000a0800e710357e4807808002cf0ed3548018027f840048,
  0xcb64c002a0801b5509cd50804408001755914d881d40808c5d00ed4080160800133757c2c800c0805b2b003954807e542d000074020428023408062db0006d08010080268f0043b0801e11cea400060800b510138a88170080009d1e8b4880f41d388000080803071001310807608018c7000e9480b408005a713715480ae68ab4000b008016e5041ae0804233be34000409b4e40018081037f0002648014039574001208001b101641880e803157801701f5ab8001c08001fd2ad3b08354080009d05ff2880aa08008db03b86c8106080655f000f1880622de2540082080033d62ade08026080115f013fb4800411c2140092a15768005a053d8c00360802dd30017d88064313a4000200837d45000200803008003df0671208010080006524a080c06e0801ee3034c64800c08009f71681f480340c8f1c0012080015105a00081700805da90201a0804c037068013217b25400e6,
  0x8062a50064bc804408009d9353c848004065364004a221a80007e1bcafc0100081f1ff0000b48002182d80007808026c300f3d0805208015d7000cb4802c455e64011e080669b00022881aa0298ec00a20800f6b040140800208000d350af94803c0802b6d00281c80a83a01e400882701d4011c08004b103e7bc84c0542dcc007208018eb002748803001a1a8001208003550047dc80025f6a40003c0804c8d00a078803c9fee3000161a193c00f8c90e3c0012035ef0016e28bb9c01b608018f5202f5880580800d8d097248800ed7114c002809e589700000c803008c1e19000024800c05efa4004e032418003c080021d04afa080f844ae300048080006d0800737039521004808002a56970708028080063d01a340809c137ec8000c2740b0004408021d70016a882fa0c3338b000004801c080477d00191480264a87300004089c8210000188012,
  0x8030df0130d480180f0fe400060800a7b00213080180800139085140800c06a9c8007a080ca2500074c8042080acd9002950801e0385fc00100800dc7007f8c803008001b70af6ec8066c358f8000806dbb8008443b7d00136080011b04113c8224080266f004aa4809408016ed007134803e992948005a4a2afc0288080096b001c34823e749658004e03f204003c080061f044b8c801a0800d0f05b1b0806a08201bf000aa4804a26175800c40805ca7022a40801270ff2c000210e1880004085e4ff00003080360572ac0002100004f63cce0808a026fa4007008016330010ec80540802fdd050b8c80d4438014004656a630001208000ad08000c1a26a2d0018c7efcc001405ded400a808002cf007a44814227ed000038081374b00011080b8080018540a160810a0800851001d6c80a0080823f0006848342080008b01de68809808007e1150028802e080f4a3000924800c,
  0x8277c30006e4806032d9e400aa0805e8b001928807208774a90000ac800403f56400662743e001260974c5300000c811ca9314401060800d5502fdf0802697512400282a129c000608dec9b000018807228212c000e60ae68009c3ea9d00178080b1e5000d80828a3e012c016608051a7024c608098082b60d0001f08018370340003c0801ec10041a8805a0823f770000bc80641577f4000c2be6fc002a0575a00002080142f00187c807802a37c003a0e07a8001ebd8e8c009e0802755000a0083460803eff00042c800c05f85c001e080006d1d1d2080180b439000065407a400144ac374001e9f7b800012031ebc00240d018c04d21ffa10007408008e9034118805a01ca140012182b9000a60a4686f00000c8006080060d03e7488008040f7800160800e1d0cd074801808007cd01b4ec8060,
  0x4c874001c080042704c3a4806616cb0000020803f0d00073c805217ffb800c22cdfdc01629651700616081370b00030c8050082c1bb000154801608002cf0187c880600fa4e8001e080042d0088d480382f253400c408003b30a66bc802008003df014da4804267b460002e080017f1a961c802c08011a5000e3c8036080a649008240800608033a1025ebc800408001fd01f8fc80800802417004b8c80703a73f4005655fba0002a05099c00dc080416b040164803072bb8c010aa6fbe0031c080078d02b9f8802608000a3073934803c0803a79000c7c823e1910e8001e08003d70da6048044638c74006c076f0400040801795000c5480240803d190072fc8024051dbc000608005ab01b91880aa08200ef00008c8126080249b06def8815008000a7057058803c0801bd916c970802a13c294007e0800f7f03ffa08046080f9110003b48048160e54002a0803ea105577080a2,
  0x803611001f6080160802f450014dc80620806ca100da90801e0c061c003c080b40d00181c802e029520003008002dd0d7040801e08001754387ec8050174fac002e10174800d408001a336fce08040087bacd000120802c0800bcb0736d88006081411100014c80d002d864004e26c640002008070a500038080480803ba504c3d080102d11d0002c0aae580018484d98001e26db3c016c081ae9d0001d48062080017b08003770104f1001802cbc0049008000b5b7396081ac080217d0948b880724363fc026a2c2d50002408026d500492880540800abd00a4e0804c38d048000c084c09d0000f0802a09fef4000832e754000408004cd1a5a94802604fb68001608004d501f16480960800f5b0c7020803c080aa1700aa8880181ddca800062fa18c00360294c0000e07597400760800cb51b41588086080463d001ce480dc01f9a4001e0572b8001a,
  0x81e731000ff8801e081c001000bfc804608005ab007890800c03ce8800180800821002658801e058e24007e080001f080004924a3b100540800f250013988012082f5970007ec8012080007f0771008036080a5d900171c8032491b3000a001f4d0020c0800427017ca8852008002e366e38880860f3f7c00122ccb28004c086511d0000908054086058002408007735b782080c20bc12c0010080d42f000354800e080a5970002208076080c89500030c8012b0d810007a1ab9040076080012500d65080481b01200014081b1c300084880f033f7e8002208012d10012e4800803f964002a08000e3080031d07eb51005412afb80028025cf800c8066c58000608063c101409c80f4080f4db0017c4803e08021dd001d388016082bf67000084842008017ff02f67c81bc08003050c279c807a0800c070017e0804008008f50160e0800208004250abf7c804e0823075000700805a04462c002a413318006c,
  0x802149000ba080060c6774001e0805e450012a8800c36d440007a080c5a10043b4800ab8c8180008080006108000b38adce90034080001708000d30a65c1006008000250ae0008002084866d00008c806c01e314005a08040df00049080489097a00034030ee800143aa8100058086f9f10001e0804e08013ff0382a4805608005950c81f880040800c8966e010802a05832c001808005037a250c800e0800a6700949080e808000892473e080720edc3c0056080551b010a908034119688001e08007bb069edc8078080993d0056ac80f6080009508001b708091101a601a4dc02fa080e5750006708442029fdc00140804771003194800a6732f0001e5ba7e4000c03f2340060178cd4002c2580ac006008002c5032f8c80300a5cec0016088e78003c080001310a9a0800206d73c001e08117ad002ce08010080028711514080660801bd7022efc805a0819d59000b4080200800ad90051808024,
  0x80005904acb880900802b270501a880ec08000a70208008022080014b0800449034c2d00260512f00084626ed80018085b6800f652170402bc105594004a08005090349c080040a34b8004e08048b90038f4800208115e7001d18806c0800071077240800a8afd2c00300800aab02ffc48024080059301008c800608084e300025880a20806b2d00023480ce04b188020a080028701ff0481f2080003b0d92a081ce08080d700d28c80546f9284001c0cde0c0012224e80003e082f4dd0000bc80160804f19001d58800e942fac00400802e25005b74801e08052c7001500801e080085d006dd4806208043bd03b600800a061ddc000208004090b7538804c08035a104e630806608000291a7534803c134214003602dde00024080123703199880202da838003408111fb000750803c02245800260fb23c00ee080004317ba108134080059900425885a6080188f09634481d408000a3080033704147d000a,
  0x83f3650000d081f00801b3701d5b0817008018e51c8e30820a03d9dc00480809247007eac800a32b0980024344550002408000e90a40e8809ca3e03000302c3d3000b0080050b0e251080d6080016704737c802008011a1374bdc808e06610800b406786000c808017d5001d30802815ce400020080003d08001cd043e81001228621c002e08000e3518a00810a050774003c0815a9100089c821c080d40500020c810826494c004c081216d00426c806c0c5a9c000c07c83c00060800cb3035688801e08000e3012da4824e1205c00192080181d00c44c827404185c00627bc9700048080247d00b720800a01e5dc001e081273f0020d0800c0e632800300800119cdb6a8804e1c734c003c08002ab907794800c08187c90001a4802008007618d4bac806c4c511c001e080705100020880640357f0001808008bd003c6080a808003d750bbf0806616fdc40006,
  0x80396b0071948432655c5002e80855a59000180800602acb4001408cabef00002c80184c8d4c00700817aa30003548030080150b017d248002024f3800060bb5bc0004080042d4d0e7480560800a6100dc788018180238009c080011b1cd45080707a37f0002608154930009ec8012378760003c08000bf08003770138e9001608003cb00d6ec802004f7bc03debd9bc000d001d2e0020604f16c02bc0800599004104805c0800af3002b84801660e05800300804eb503b9e88008155c18000c080079d0f16308040100006b10d610808a0cfccc008a0802f11008778800e08022e101993c801c08926bd000024805c02242c006a01e5280026bafcbc002a0801505000e38801e81eda4000c08007c300c3ac808a0a83e00076080051b01d8ec80ea080163900f420810a0dde3400fc08001012f09a4803a0808735003960801e080028d209cf48024056c0400e6,
  0x800925001e148058080024b01d4b480500263bc001808095f9005f6c802a080327b00128880066f70fc00488483cc0006082422d000080804c0aa508004a0a5a1c006603e78800cc066b90004c080010f024c4880b671abd4000a0369d800080800c6d917fa8800408130cf000e40801808011a5432b10802018c3b00048085aee3000040800a0805341031e3c806c080006508002bd096ce502ac070eb40240084348700003c830203e968012a14c7840074080153d00194c800438b6bc001408732fb0000ac8052080001f1b7e488018026f280072095964005608016330053c8805e09ffbb900000c8038080076d07679c802408079910028dc801808000674bbefc804208011691a90008048080026502e5d08010080029500a6b080060d0ecc00143a60340010069834001e080a43b002940800e0820a3b00077c801801a8940024080067902a3bc80120805f7b015f3882aa,
  0x1f710000420837cf900036c80a43372c40034aab9bc0012355d5800d208007b501932c80da080058105eab0810e0800257048f9481d801b32400121800007c1e120808a08009f701233c8068080999b006044800a0807321000c78803c080b50d002bb0807e0805a7700597c82a808040910005bc803c01e11c000c08001370162ec8066bb1c08002808078e5000eb8801ad7e6cc008e0812adb002d78803c080030508003590294f100bc3a695802f806d068004808001c100c46882060806f8f003c1c8024080143b000e6c8012a09e400012080159b1ad344802a0dec0800a001c938000c632850000808161fb0005208034080edd7000c78805002de18000433a4d000560800af1038c7480040962e1d00000c800608011d7013e908032080472f030f6480220800097080014b243fa9014a08002cf0083ac81bc2a2cdc046a0a3bb8004c080107312f2d0802c08000e3246b788024111310002a,
  0x2368c009c0803d030010c4800a08031b10015d88008080038f0a5968803a2d9bdc004460f40c005a08bc257000058817e084070500003c82fa08029e3001ff8834e33504c000c0802ba5001c5c808c08df0400340805293001c44800814e9ac0030080c1e10002a4801e021cf800ca08001673a230c801408007130059ec800c0800b47002564802a08010910fe6c0802208001b716ae8c802a0800c8918ce2880e06e3308004008146990034c880ce0801b41000c2c801208001f3bbb668802a01c6cc001e080011501e65880640800e09014430802601e5fc00dc128ae400e646c90000f008004630d04e082820bf1d40108080605302488c8246080024b0098808052080096b001bfc8012080149900aa28802a43f86c00140c15e73000004800c08011a5003404802e083ad11000348805008005c9036da8800433cae00090080232f00ba00802c08038dd00059880e80e4e88003808008050274e88034,
  0x8003f536bbe0804e0ae054001a878b90001c9db978000654cf6c006627948002062f494c02fab1e180028208027c100895481b0080489b0052648012102c88002a0304c400220977a000366439a40014080094316bacc807ebde47000400800853072a50803026d9f0000e7b8684000a1d5d40003681c51c00180292bc000606f0d800540805b79004a708074041ff8009008098c300230880660add94008831455c002a08057af009138806c08000e301a9a08036080e00500024c8176080afcf00099883100805bf10014b8808c0802029006850821408002930156d881fa0801cc905e72c802a0360a0001e02332c00420801b6b0475608022057fb40038080051b0135d4800a062ec8000c0800f2500bf4080d408071db0026a8801012bf28003c0abd80002a0800d7939da64809608001cd66f300809e,
  0x80a65d000170813c0da5f800b668e3f4000a0800f29052f08815c08011630103e080501d7880001e08003590118ac80100800f0d02e92c803c23fd3c031e028b300092080cb63006e44804007c9bc00080801e07034ef4807603099000320806c6500052c801e35cdd0003608040bd00128c803008005fb00503c802a0d28b0002a052fcc000697e5f00016081c42d0018848038080a82b0011fc802208102830003908008080041b003ac08022080a3b70077f4804a080016712339881ce08032b700dc6480300801885000ae481da08139c9000158828c0810409001e60806e08008830026e480220800133080016f0bbe010072118be4009808a2fa9000094807e808bd0010c0800515007608803802d3f8000608120d700049c803408410d100006c80420802f810aac7080b40312d801eeb2934c007608058f90003c0800e080036d0088b4803a183ff0008008005030a17708018663e800010,
  0x350600126099a94000c08001010128cc8018089502300002c808204d35800300800a3909d18880989faaf8029802434800180801367000cd88012080049d004a4c8026080075702f61880600e4e1800c408000df08c460801e08d3d6900003c801e0802159000d988014414c400118083dfd30002d0806208069a3005d1c802e0800071023310801208059d100069c803e04bdd00042758b7c01ea0802add002c888018080229105f74881d608001fd040ff480ee08002a100e34080b008184a900116080223c785400c60800277155c70815e63004c00c6af3838016219b7e401aa08e1dc1000010802e080160f0531e4803c08035b70862748008086adc003a0801a4d017fe880122254a400aa080655f0041208054092b48002a04ecec005e0848b5100046880200800b4717d3888040822d08001208075fb013adc803e080028711f8b880642be48000c6080052f06a4048212,
  0x801aff00f570809e08447c002808001a5023eec800e08ac3800240260c0001608003377a36dc8050081851700119c809c08000c101d8248018080678500cb44802e0c53d0000c0801fd30193988014609eb0003c080d06f001748803c080713301b5808058082ceeb0003308018180000708000532064610044082a109000a78800c0802965002000801c080003d104c58800209bfbc002e56c14800d2100002b080006d07bc9d00380800b5103854c82880800b9b00335c80a8080042721190c80580800397010b8480480809bb1000a14800808020e7004dec80161a71380012080664700105c800c38000035236a4821c080075708111480d405149c017e08001fd0a01a08062225eb402500a43640036080059533b7f0800c08017b30228a8800e080501d020bb480180814cdd000fd4800608007c9004a20804238a00400520800617026da8800c080007f0693608030080079f0190808012082883500021c8026080110501ded080fa3f6b4c01be,
  0x20a4c000c08018f5005a8c805e0801efd0015008006080044518879c800c0d87440032963bc8001008001c908a198800c0800029080002b19e24100c22ac1c4018408017d5000c5480de025ae80014080d6a50013908022080c59b00093c82480cbfcc01f60823c83000cf0809221e13400ee0803215017eb080cc209718004e0803209006b9480840ae1bc00d80803c97000b348002081dca50000a080847d76580012080025f0b5874803408002a50e2c74803c080005908000c521674540440c128c002208062270024a8802c0801619003b508078369b0000040801b6b0176588050082959900042880ba1536f40006080380500ad18807e120afc001c05df3c002a0b6fd001b61e435c009c032b4400607cf68c01520805395000ec885d6080177701a9fc804e0802f7500cd00805208001bb08003fd015fb50002d447a8000408127150006f0801416b2f80040ab0e58003c,
  0x801ab904bc88800c095e60f000010802805f4c0007e772554000e08007d3002998800608058f1004ccc8052080008b7442e881460801543002edc805e080044502457082820801763007b24801263c168008a4727dc00200e9d14001e080063d1579e881840800f5b2c493082a808001cd00cee0803cb4b1f8003608089d100037c804c08014a10241bc80140801df50029a4801e0678400054079e880148072078000c04ee10008a021d140044080d44b005104802208107f9001cb0801401d918002210602c003805254c0018080c455000494801e0805a1f025808802201ab14000c4fa07c015c65f30400320800251118f1084ae08008510140dc800c3a632c002008000c10c9a1c80580867b890000cc804e08074fb0002d0810402b318002a0846bc500014c8030840a6c00de18a1180354080011b08003b3014f91002203e49c003c1118940050,
  0x80ebd50002bc80d208000974227a0801c029b68003608022e104d99480aa080ad05001df8802a0a894c0208080071f35b2e482d81741cc008208000610800295116a31000c080c9370063488018082d4e10007388056147c1c006a0214f800a420cc0000065fb6e4001203f6d0009c22b7880310146538002a084a77d0000b480180800e27061adc801a080cc6100244080547bf5f800940250b000140498c8002808e32850000488012080002508001194100dd006e080032b006b08802203de6c000e1d483800360800a850b21b4808a08007db0021e8801832a238025208011fb0095448322097680001808000e3010710802c080574d001078806a0d33a4007808032cb00204c811612422801780e88a800ea080260f000f0c804e081cbf700052880080800959006cb88010080033b06df0880081d9c68004604c7dc0002060e08002e08003e5045aec816a,
  0x80a07500956c8040080b2630001bc800215f1a000be0800d0f051e348062d851e0006c06452803ea13a5cc00066ccce80096090018300002c802a08058df000c588028080103d2ec728801e0800161a59c54800e5753800060066bc00016080af6d00390c800cc16d4c00a426c86c006608018770169b880162ad0bc004e04362000e0c59aa0009408054fd002f88817405e6b000e402d58800600806b9f0004f8818201abf403fa08081a70045f0808408543d7000048800602844c003008020c5000774800e159440000608006a1004f94800a552ea0013208009ad03770480560802d43034b70803c0810efb0001b88016201144009e1e99700066080653f016804803008006d90cb14c801204e5e0001808002f500be30809c0354280006457904007201f148000c01f27000181107400028080124714c5508056,
  0x8012c1087b588030a87de8008c08014b100235081260801a35002c5c805408001f301c38482340800655006c648052080155f09fcf0801e082dd3300078c803008004a3006f84806008000a301ffec800c16d3ac00186b1f9c002c08fc28900001c80840551a4008a080976f00177884307d66580030028188007249e6540078aa649c0074080050b080085d003f1500720b36a7f0000088012080040f01a7ac8016080246b0009488024080004308001252b1341006812a090001c05d7c80030080018d04fc98800e42b1f400100801145001b8480020683f800b421769000580b7780034408006ad97e41880360364dc00060802903000f80803608024b5077e1c80dc0801df913b27c80200800fbb14e09c80040821c5300017480aa161e40013008001f3009360814a02f214025e0801c99000bd08044080028d08002bd02b49900240448c00046080e4f50057cc8086094a0800340857217000240800e,
  0x2d3dcc005e08002a52578c880140805e6900f100803c0814521001cb8801c26a51001e608135cd00105c81e2080094f0436c0800c08010392559f8801e18dc840010082a2770000e4806e080242905fcb0800c0804c79000758800a0800b8d1fbc9c80120800d872422e0800e3069f4003c0804dfb033b3c80240351bc005a0801231018590802e3a101c004201d790005c080040708004cd00aad9011e08110f5001f74804206c79800440e43d0015c16a0a800044f0ef0002408001a5008c28802c080033d005450807208003d7016784803608002a5007400822e0801843000e74801608002f50107b8803008021410a9038804808025cf039fd8819a021364002e217ae802121304b403a610525800380800ae7007f8880046e5dd0005a218514001203937800140800a9702c0b080961026c4000c08005d102d34c80067183c00016b76c54001208002650b7db08054,
  0x805b67001e4480364e5c18002808001af010c688014081391900184080340800935002b388026d01cd4014807c07400e001c48c004208000d33e8d988028080118126a7c8809008019a300898882240806b9300080082fa0811e2b000fd480127349f8005208211d50000e4801e08087c5002178803801b698002808004d50788e8808047ea38000a08001df3dcb0c80240800b3f003ce4801ec202b000d208000c5047c4c80364af8200060080074f01caa0803808366d300005080ea0802051006e848006080189d0014f08102081ff8d00178c810e4c4ed0005a081a2c1000094800a0f61c8005403b400001e080465d044acc8042100000b080010759a3c10036c08bbc002a08004fd01cc80805acf2ab4002418f36c00a80820cdb00036c800c080023303d3ec80c024fc6c00ba34894804aa15a0740002163790002408027c100197880662c8924003a1f42080032,
  0x80098902a9f480d208000bf08001c103eaf9003a08071ad00110480b60c67780408081634300035880520800d550035dc8030080041900b13c801245fab0005a080055104c374808a08024d90ad1a880d40431c0013808058d3000470800c0803bb7000d58801008044c9001ab8806c2ca840002a726924000e0801a3f003df080300808ab500d730812c053438003a080006b08000ad36c6e500120800c83879300803c08035bf00cfd88050080b7d300602880640801877000c60813a1b03c4007e08012b3018310806a08f7cc003071949c00842002d400360800a63178128803c38133000549c53b8016a080025104e22c803ac2f160003e080b25b0099dc800608002f5132bf8808232cbd4012008000a704739483660872283000048807aad1a24006402745c001414a67c00f408007cd0024fc800804052c00fc6b22bc001c0838447000144804e08035650041a0804a03d9840054,
  0x7592c4005c021724000624fbf8025277faac00a8080580d007f648046080aa39000318805a080289f0ba51c8026392a3800d20bbc24023808159b3000594806608004fd046398800e5c297c0030a56584001e08038b70005808046082a9c500045c8024080353307e45c800c08003b9006f5480262245d800101828980024a42fe0002a08009eb00701480240801a6b01c53c80060801849000fd8809e0801511002434803a0800ae7007f0881d6a2533c003408000a7037d4c84680808447000ec48030080038b055d6480245d75e40006028f50003e08005ad457ce4802a9e9a20002e027ccc00327ddb6000c00802c3503112080120809c4d000d348046080060701e4b0805408d2880104080102100218080360804ce7002e84802e08012af05abe88042182694003c02045400080800b6506d264807e081b6770004d0804c080017500f8e880da0a186c00fc,
  0x80059f0e13c0803e083073f00007c80ee0824fdd00043881c408000ad107ea0806a238cd40024080153d007ac480aa080362300089081d4091228004e080092f0672dc8046080808f0001e0802a08005bf7eac8c803008042c503ac8c813820157c002407d7fc0024083eec00182a1b3c021e1f180000a8080ef1b00035080d208016e523b684802433a6640028274fbc00b00809413008354804ed891a8017208048cd014364802c08000b501b964800c845cfc0018080f0d30045348028082dc1f0009b4800c0813c2500369c80127847580066255c2400182929d40036080010d08001b1170101012e08000c508002ab02cf9d009401c314000c08333df00012c80802c6fbc04c80a7164001e053468003a08044a50003fc80a4083252b0008cc8076080092f0ee1d08024081205b0000d88036080b5ab005754802487b6f4000c61ffbc00b40800d870b4c6c800260fdf0000a,
  0x1779b00072080424300ce8480d8493b1c01660803d75020370801e08000a3af1f64802a0800025277a408050081bded0000a08090080115f27398080c672c10403fa0800035152700802c09b4580004080006b0574208002080975d00175c805808819df00006c807e693e100072d9db44001e0809d610081f080f20888d350000dc803a448fc80018b265a80024080068511e500802c11b0b8004e08008293351bc801c080089f0022d480320b5eb00004080012501b1088030680628002c03adb000be0800209c12dbc842e0800cf1004c4880100800f531f0158800e0800e710342348090a621f4004208004c737727882a601e784008aacc538001e08007730163dc8004ce97cc012808007bb244fb4810208006f749d00080460831327000084801408114490043f4801608000830800277029221001e31f70400203fd6ac0010080007f67434c803c08029e90b3bd4803c08019db002b2c802a,
  0x8002b3119fd08008080565d001360806612318400642a78cc002408005e7911a24803c0818ad90000fc8108054f0c01101c4554007209536800660ba914008e15477000380d8ee0011e0800ae50189b48056098b48002283a0e40036530838009608001b708003d703b72500e64f0a30023e03e46c012c095bafb000024813208097430003a8800c2b458000b408d7f6f00007880080af0d800600815d2b000278801008126d70006188026bad174000c08ec4c00286c92c4000e0804ed700131880120b6c5400a6080385f0562c8813a2a2cec0370686f1c001404c6c400420a46f800180800f3111cff880121f519400280e09ac000c01d79c00ce4364900016403e54002a0800d3d006c30801a54d69c0016080a3af006450803c08000e308a7c8806e0826d8900008c80720a57d110000088024,
  0x1d1680010367db8001e08008710db00c809008078dd00054c800c0800125080027707d58d001208001e7008be080aed6f854002a6263700008022720002a0cbc36b00000480b2080025f0067c882720f6064011e384b2800f60806c730075e4805c043f9c002a052430007ed988fc000c0800dc9017234803408004a9011154801a01cca000042eec78006208094c3009ecc808a08004fd00dac083640801d7d000f18809605b5b40018d8153c00980802ac5034d44808a082946b000088806a0875d6300006c8054019854002608000c10b9ff080662116ac00240820f6b000a54801008021d7000bc4807808036cd0016a4801498b5ec01000806023000564828407208c011e080050b005a00804408002e30084c88004080b71d0005108044063ad80064080b6d70014a0800e08e4fc035209672000fe01d104000a080163d0547b080660801511006d74802a,
  0x80004308001df5b83a900120800a85002b8c804a1be410002a2daea40006080008318e1b0801e08586c10002bc80640821e8900012c810e08046b1001d108188080aa17000160802405f01800220805df10009e4801a030fe000420801bef001b0480b82b93bc00b608000c508001750ad9810034081069f0001c880440805125000b908096081b5e10004c4821a0800ae70f9bd0823004a1b001f60800071040efc80020804c2d0031a0805250e0440030147d74001a0800503004ef88010080060d0ba3a8803c1af490003211b154021a080402b0103c88098095758000a7e449400060cca38000e06baf4002428000057c0abcc03027c3ac00a2083c9eb00046081a80461d000ecb58c680046080068302871c802a08005e72e5378800c0801b6b0945008050080025f0180a08120067d60022c275e0800600803f3700181880563ac1cc003a86815802968beebc0012,
  0x8008e90495e480f21b7ab0004603a9bc00ae08000c126b5a8801e0800e8706f74480380800a75024c5c801e146fe0000430f3a8006c3358800098bed7d0050a0801dc503002c81bc27b93c0016228eb8001208066eb0041f48006080563902b878804e08002ef00ca74808c08021b3003cec80460800071028278806c08036ad003ed0800208015f7091c848006038bc000100804fb700042080240803a5b003e58808408010030027f080840800d8100e838800812cc28000a30921c002001ebd4001cbf5e9c00069946e000b417b09800ba9aa1fc01a00e15140012083e7e30000e08028080c42d001530802c1ed918008e17a4140042044ef800d2032b2c004e057708020a08465d100003c84ee082da4f000ae8801008006cd004f6880aa0e4b54002a08240650000a0800a024f5400300800d550c5cdc8056b80180004c,
  0x800a8104fd80800c04d8b800520b7024000e22eb98000647030c001201d4280030080009509c83880fa0801bf700c06c82641247ac0204080042520535c84b6086dacb0000d8802419fe60003e658034001c0cca7400bc0800293b5d834801001de14002c1b3de4005e0386400020080166d2bd0008024080bb4f0008488066c6665c000c091fda700002c805a08019b500d1e080cc080dcb70060c8801608001993d6ddc803208015c1001928805e081cc970000cc80261f921000122bfad4009a01c668002c0811239000bc0800603f55400181d9bcc0036081784b000998804c1d2800030808042dd000bb081680804e35000ce0802e02b6ec002607c1680018080531d00b8a88240026ac80052085fd5f00003c8002022ea000d0d2d9800044032f4800e208101bd004c4480185c1d740074080201103781c8004,
  0x8021950006b8804028fbd800b4d465b000a8041d6000ba10fdf400de08001a50282308294080001f0c6b88810e08057af00297c80980819097000c64801e08016af059f00801e080916700059c802401cb7c009a08010730055f8800252fec40060080299b0988b4802a070af0024c132748015c080006d024aa0818008001b10626e0802a08025010011b48028290b5c0012080007108008e102482900060e376c000208005a7003c2880041a1900000e086d74000a08005ad23ca9080360800377006c24809887a7140022080229d092bb080f6024024042e05d2d800361e110c000453a4ec003008271a300099c802c19facc0378080ed5b0007b481ae12bfd0007e2e83fc000c08003c7003b4c800808098e300181c802495f6840004080574702de1c803e1800005a7d8c080764aba4c0002080019907c6f0802839e400000c08075a1000b288134,
  0x8041ef00c220804c080085935a61880060c08ac009c19b414002a161eb00048452a6000da147d4c008e080747b004d1080a441d8080052080011b00c774805c08000a308000c7c327f50118080931f010aac8038cec0b400ae07b4f000ac08004fd200a78829008028970384c8803cb6fa800250080453103ca2080240803f670036788048080555b000528800e080169303ec8c80107d4d4400da0814f950000b8803c08001af08003130518e1014a080c3bf006a0c804c0953adb00002480244cdfc400ead681380014080047f003b9080c6080392900e9bc803414f304000e0495a000221748c4007a46e0e80040080187d019c988036080008303c6848026aa7ad000ae0800347007dcc80060800be1053ae8814824f37800540802dc5002250808a4cd9ac014a06f2e800da55a494016c08005b3003dec801a0197380004080990d00a7a0801218000110d92248032,
  0x820ed30015848006080021d14988080320a75e4003609301000220978cc000e08002950b99f0801204c3c4002a066fe8000c095d40007e034d14005494ee2400540800fb500234480340800061080008b06f0cd000229b048003c6285b0000a0801c3d024264806e0800a6703e660800c02b628007e0801bd90384148012080199300c308802402c7a0002408032b30963e8800c0807e67003a40803c0850d80024080166f014200803608095e900a894802a100001157d6c0803608286c100010c8022080bd6b008e50815e0219f400ac08091030009fc8038084b55d0002e4808208064c7000258800e08125e70002fc859492e4e4013e080f2b1001b08804e0801349005a04800a0801cf3026568805c1c0ca000160801df900c63c803879db9400043cbf64005641f450000ab5779c00ae080303b063d20804e0800115015d74801e08014e70027d88036c011dc009e,
  0xa22c9700000c806008bfe5d00002483d80fef7c005a0419d00056080aa8d00047c80060802113011698803608003f1011e9c801e020870001c06ac08007a01bc7c025e080125302cd58808408013bb032560805a662a3401560488800030207f20001c0bd678000e080eabb0027dc8010180000d3b174480482c7f24002a080040722abf880060844c7500012c804427c56c000a08004554465e0800e11089c00947803fc006602f730001e2b8bc400500569ec002a625d600088080024100e010802a094462b00000c8012d530180020080238f0014388028083522b000378808408004690474c080f6082fd3500056481fe08000e3030c78813e0285cc054608008db001e90800e080333500181c8016080338303a788800e081d7bf0007f480541779a4000a1faaf0002008322a50000d0807e18518c005e0908af3000018802c08012cd003be0806a,
  0x800827889c5c80420d3710000e4aaadc0034080722f002ae4800c15e55c00200847bc30003dc80364c52d8000a03a79400061236780008080008b5ec4d8806a080254b09ac148086058088001e083058f000a0c80e80812af900156c801208047e10091088030080018d36dd28800ecb09540082034ab8005608018850035fc8186080e90f00037081ce100002f474404804608009f70906d8806c080116904ad30809008007bb0a0950804208003e5004b3c801201a08800060828a110003e48044083867700032c80d8057ebc01ce08002e3da14e880348aabc0002a080064d15dd4c8008083a98b00009480340801f0d00410481040800ae500a88c800402ab4c006e0800469036068801008f4363000048801e0800c5b13580480446ae85400280d1d54001208114df0004b0806c026b68001e087c2850000e48048080017506273c802a080595d022d88805a08001b10090e4801e0800cfb01ac8880ba,
  0x809bcb0083f4800208000c50194f0800a0800425017eec80aab32d9800880890e8000c0800a97008ac0803022b7e0005007c640008e080904f0001a480300800d875ab1b4808c508eac001654b280000e197b04005a3a9750030a044c340012080166901ccc884bc080928d000300801408143630010e8800a0c6204008c0803d6f028dbc803a667d580002468f1c0024783d340060db295c00040800161151944800e080eec10045c8803c03f050005a2eae24008808951dd000084803c0800c0b2ea724805647eaf800c617482c004208013270014d88024081640f0015d0800a01db7400300b36f400081b9914026a0801087002ca8837c06540003320801ac9009e8c8018093533b00001c801028a0f40018bf2d9400600988d7700000c807801e6b4009608008bf0f3cc080720806fe9002dcc80200261440004,
  0x6200c001820acf4002408015bb0266ec802817af0c000e0802821018e608010801d8000120811a910005f4801e087eddf000060805a083e92d00015c800c59022c002096e2940052298e30001a080122b0e32c480fa3b47c800c0245ef804f20a91a4b00000c80325f1880000408016ed0013088002080c19700735480600842e3300008c801808014d50790ac8058080107b021fb4803c080cd250060fc831e0804333027ba0807808038c50004b080620827b45000934800c9a197401200802a65007f0480060f9bd8001e0804813001a1480240807f4300634c8028080010f092a5480143826c40046166980009008008597b52e0801e0800f59080184808caee1ac0060080007108003471154cd021408003fb24b33482c652971800104c8cd800140801a2f129b9080540c3ae8006404cda002e4080539f00a048808405d19000d80806b89000820803408004090039488012,
  0x80359b000870803c1360c800300802a550031c8802c02384000340812e0b001848805450f3100084080a6c1000bb8807a0825fe5000c3484fc654a44005a080094300b9e8802a0800115736be4800e10e9580004080037313431080660801ecb003bc4806e02e388005e126e4c000e1ede70001094eed0001a03a8f4000c0d4f2c005a05d950006ccaf55800360c45481000004802e080d60f000690801e080474d017cdc80860809f370004b880780846b650002c882d0080134f00a088800a081198900327c82c603ae6800400f8388000225178c00f008000b502308c8052080010f6a36b08066080d6bd0006b480120800a399c1e608012080035f080044900b0050030077ba400360803577019ad0809608133730003e4800207004000400800de5019a40809604eaec000c0800f4702466c80662cb89000a2080af750001d4801a080014b01902880341401300026,
  0x9a4bc019eda846802bc08171b9000420803237aaa4003c617f2c004c089fe290000e4802405ca3c00303f8ae4007802082c00bc08023830042f48274033894005408011050b004c808c07d59c00340a3971700000c8006080002508000830e100100180800ae5001bf0801a0213a4013608000534b0c30804a0e19bc00400807e71004eb4803e0a9f60001c0801c8103a8a880aa082434f0001b4806015fe9c00c40b43fc00de08003c7031230807a388cdc0054080045d00448c85e00803209058794801a18b480003408000a7080021d1610e9001e0801ce1001284801e0800293012de080d4996f98000c0808861000620806008062510006e0803660ed0400e4080267b0008a4801e0800ac1003310802808001753b71208134080062b0f462880580809bcf00748880aa0806e9f0003a480340f4074008a01d7d80038265168001c0818307000150802a024a5c0006,
  0x1fc7cc03ee080040911b9f881e808182e1000bf8805208029a7000744802a08000e505a7e08024080993d007c98805008001753fd0e8801008006fd005bc8803c0b3d60006e0c1dc5b000004805a08025ab0ec4108012c19624007e6633d00010080023304e7b0803808c11570000a0803c0801d690287a88096080089f6d900c800a08022bd066378804e212fac00b60805c510172a0800a0802e0d08910c80b4058e6c0090080e9d7000f5482b808003ad0f8a84806e272d880028c600480002080148d003efc80102d48fc0020080183b006c34801e06df880022082409700066c803c0801f9d0a421480542cab4c004a26ce7000120800067accc5480ee085ddb5000030803e21e04400780801139025954802a2b0d50003c96a3a8003042399800780800b7b02eb08802a0800af10078348028080a577003d14806e08822800e4795f40005808000ad08709080c20800a7516c82c809c,
  0x804d65000af8801a08000df2f362480400809b3500018c80480b5f5c003802b264002a080336b002150801e073bd400340802b6f006204803c080478903a0ec801808002a501080c802a0800829a3d130817c12f1d8051c08002690199a0825208ed24000608013d5000dd08018058a0000280802a6b001f5080a252124400560800233584bc08078020210000a81b1cc00028c49c8003a08004e1be206c808a08040b1002430803e080028710c0fc801c6f603c00060211500038080092512200080040800abd899598801208001c1042654804e96c37800300228d80078026b08008641f4f4003c080dfd50007ac804caa5524002c661f4c004e5d2c080054049f300004082f0a5000408800c080059315f810802c08001150325d8801c08010c100b580801208031c30067d480ea08075fb0015d8803808000b3016058810c084da0b00030081560432240068,
  0x8012410013bc8006080064d0033a8801208000ef165ad480481f78ec00260800ed50017c8800c0dfc600022080109d3467ac801a142a4800a08e2558012c0630f0003c086fdcd0001988042093774002c08058030072f4811802c124028a080026904ac3882208c1138007e08446770001ec80141e9ab40094c31764021c081f06900018c806e08000e3061d18800a08012c100ed9c802a0849f6f000090805008552f50000b0801809b317b000020807e4c107400b80f0204003e080684b003f98800a08761230000b4803c1bc5c4000e081e05b000170802e0808ac700dd04801e18f678001e08002f51c3e3c80260802231014f308066080d6d90006048192080095f0041c082560809c3500f30c806208006170bc9f081ce090cecd00001482ca080035b03d6608076458e44000603403800ae3065640084020d840056080310301c1388034080038f008f1080208b4f90001c,
  0x81bf13000614804021ff9c0012080bd59000960804e168894001a5a42d0001c0e0238000c08003fb0145808042094b24003e149f80008811e050003208003fd080071f004235027c203d0401548a266400ec08006df03f8a482209a692c03d80804b250003b480240b33ac000608008154ac4f08002080013700d144802a0800d850c9db8803a0801fbb030c248024628b3c001e08002a1006300800209bf8c003008008230e981c800a0800aab0bce68804a0801d7b002324801c1000049c90d74802a08001df8e33688080080056500c69880120814d3700020c800c0379c40054080e61b0064f484fe080e80f002a28806a080010d080028d010bcd002a0801229035ca08032081b551000a3c80280801d3903375c8068080477d000afc80e40800833003c44810202f7b0010e582514007874a874014a0800d550054b08004b05728003808074b9001a68800a0800d7903a5fc800c07b9240024,
  0x35f48001818a028002e08000d304fd9480b459784c03c2080178d0a8dd0807602cc7c0026b3e3780064036450000e094470d000034801208000ad014ff0800c080b855005018829201e12c005a071700001208001f30382148084047f0400123997b0000e08031a906aa848120080019908001fd0184fd001c080bd4f0001ec81882f678c00a20585b8000608320db00010c809c080036d009ae48004080015b08006a100c38500180801bf7000f2480620819639001838800411d480003c08000c1080050903f0a9000608104e70012fc800ecc7660004cdb5628003608da93b000024800e08020ff0278c0801005d120010a0824f8900017c80580a80de900000c804208000c50195d88212080019108004090207d50292080037708006df007471008c66b3d804ba080040f38333480380801a89004d8480162c73d8003c080141b010d10801804c5c0000608000610a619480502006d40066b64d480042,
  0x80020900ec1c803e059050004cb3b39802580801bbf0036d880362cf45400300805d3d001b848020081db6100007c803008009a3004f6c803c0814741002d048012520b20003c08007c3030bd8800c0800b7b001cd080780805551008fe0806009b7f7b0000208006153d4c00941ec90c001408012470298fc803c080091d49496c800606bf0000be0802ec300e2bc82b208000f101c1a081ec08001671c6d5880200903b800a8021bd800160804b3b0333cc802608008232e2d408004067ed80006080003b080009508d75d002008032e9002f24801e0806be10004f0802408002c51d8b6880a00d09c8003216886c007e0b34c2500000880120802717007f3480c00beb0f1000004802e080041901d538803e6bff54000c03fc2c00066459880018080068500f698805a1181d40054028c5400487339e4010c79c404010403650c00820800137034368800c030b100014,
  0x9bcf400720a2360005c08c2f270000288058080037303bc88804a080076d08009770022e500420800241015be0802e08001910171cc81f40e32cc00b85adf8c005c0815079000d0c80ac080927500570c80020200480024d716d0000c026c68002808e03800425294f4008458f14c049a01e6f80028187ea8000e07a204004e08002bd061760804608010f1508944801401d3bc00280800e4b00864c80fc6b95440044080118d2427dc81e008022630007e4812c08024af004934801e02852800220801fe105acfc800e086bd8002a08895070000648028080035f00837c806201d30000280801a7d16ad30801a080b609000d6480060803e0f034210801c0832b03000318802408002f90428d08036080326f010d9480141e531400600800dab006b84812a088be670000488006081794b00015c80d808001bb0084848306094680010a080026b3a7bac815a080074f0589f88066,
  0x1a7e401026a0ba80036163fbc000e0951d0002a08007ed2add5c803a055e18012c088a70020a080038f306e3480140f6d4c005e0806f5300289880380801583010d38808a7540c4001e080194901ae58802e08036f7021b648008582a4c0042080007f08000e5482bb900780805c770026a880960800ad967abf480661ba4e0005a452af40040080074f0f591c81fa08019150280788094080006d14a81080ce0b40ec0030080a2f700598c80421e11f000ac0800bdd5a007880cc0801c45000ba08030080003d0cca808186080060d00771c804401fbbc0048046594001e0801297023f6080104e9000000e08008236affac802405587c019614c61000e6080038f062fec801e0806e170041a8813e0802a8b032a2c81c0080045d604d3480b60800c2501bb0081600f0fc000540ea31800560491e400b408010bb01ea04801e08e7ebf000068807e0856a9b0001548004,
  0x8d6c2100001880140800fef001a60802a03aa74003a080448300478880620637f400180a2b2400760805c470006a880442d3a7000180800821004540801c0803c5300616880840835ae900060080240807859002c8881f4102e300070080667300411082120804bbf00220c81480801f97000c6c815808002cf00578c81fe14ecf000760801945068b748044082951900008c800c08002412e5154802e080329f000d688072080653900fad4800c080015b015024803202a4d8000a0b74a400086c59d4002e06106800780914b8003208001d3020614802822ddcc004208001c100d4a081a05dd5e000c04723a0021c0800827917c988010080412103dd58801e080051176830c8078080012557032481d0056974008243b768005a080a2d70077648008080108700c404808a0c97a000100e87400018084bd19000150801e07dcc400020fff50007c1e77e8013e,
  0x9a924003c08015410060ac80300800d8b03979c800c08003c7308a34801c08000df01395c8020080772d00dc94801e08054f7002f9080f608078ad007d74807202866000240802f0b00f41880100802dc70456188090065e68002c08180af000580803489d888021808982a500002881120806a8d000b4c8054085643100018c803c062c1c003608017e900202883840802813007410810a0617b400180800295015d3c8034029e2c004208052c3008700807808000590fa9b080c8085a2c900028080700800fe9002be0801a0808d01005584802a081e305001018800c080028d0077008028092af0000208027c10177ec8076080188f0087c0802608003df15b4a4801c195e3403fe118dc000b20802287001bcc800608000d302f91080060802897000dd4805a0b121000260825da700016480d808010b102d8b48010080007f03e544803e09e5a7100000881420803ed7002b4481aa08002f909e16081940a6ca8f000008802808174070005e88030,
  0x858c390002588078081f609000618802a09be0ab00000c803c035184005604d410002e080696b00a8cc80320325700030056cb0013c457908000e46907c001008005ab0256a4805608006bb046610804217d46400040802bbd014cac809602119805828220fc014a080024ba81800802c08b89d30000588028052578008c29bb400022080d933004f2c802472c264001401ba640096080c2890002208192107944002808008bf01a25c803002877c003278baf8004808178210002a880ac436bc0002027b600003c08001b112ce088030081916b0008a880280ab5e80080173ba8000a080034700830480500958cff00001480fa08000476a8e7081c2c0c63c0062573b780046693c54003c080045500561c801a0800e1700d1908346106c14006208014e7011da0815409553800b42aae90002c048e380012,
  0x8005a700498480120800827004450802a9af894001205bc2800540328d000300800239021bb0835e3113dc02ae08017f5162dd8805405e9d000b2080184d1209e4806e7886b000040c80e800082c0f480030080039701f0b8801c13eae0005459a438004e1abf440048087d2c004208007d3006c188048607908000e2a0ee400240eac040046088248003c3d68f00008080fc41000bc0801805b930002e028854007a08006f7180740800a0825f4500038480200801b2f04ce5c808a4e522800844cb5f000c00804a57002d1080ea0809e8f0017e483121d096802c40321d0001c68ba2800360801d3f06a3bc800e080abf5000590807e08007c393ba2c801001aff400ae0de3180054222b700024080046300d848808c08007c9007ab0816c569088003604fe6c004e0819de1000a50803c,
  0x80156500cd08806608000e908002cf0126fd003c0801025256e0c80182753dc002a080c0bb001a40805a464a9c00a808000c104ca6480360c92100056080759d0004ac8060021ff40114080008301de8480900804c8d00059c809a9425b800505aecf8007c080047f2b2cf08012080029525f7c4804402e8f4000a0890b77000030800e0800b1101261482beaf2ab800cc03e1a0000a080327b01f6d480aa95d2a8002208003350800373007855004e080de9d00043880260803d79008bac809c08001af013bd482ca050c00000401bf48000635b98c00240801a890011dc80240800139013fec805408695dd000054808c078be400e2029bf8012602d90c015e081381f00047080040800175041b08805a01f35c00840689ac01260800b5701cec080300800b890124e08026080134f009a4c80460801e49022998804e2015f400b608021e5001180802a080a6c100028480b40bdc3400a8,
  0x126bec000c50981c008a0800a6701774080040800b930087d8801208005d592d9fc800e0b46af3000008805e080066500303c80061ed0500044089e78000a080009d04d2bc80420801fe117c4f080140817d2f000178800c05a5f0001e08157c300017c800c0801279003f1c808404d16401300a92fc000c0b80ec007a080077905c7e88012981b2401300b553c002c080045500fd5480284f66bc008c0800a9301cabc808409595c005e6a3e0000b4080048b0800649004f9900120811be70014ac80800802353001d9c80dc03528c0002ae9b9800b46cba7003b830a9e000900800859006240807409eca7f0000088006081089d001234801c080078d023ff4801408043a9000d9c802203c3a800c008002f92a0fd8844c0800425006c1080040f95b8000c5183d0004408002b32d857880182b6ac8003a0e7b1c000e82f77800ae08025e100095c8022,
  0x39724002208093c7000360813a080dc8500118c811408004fd5e201c8004085ae41000144802a0800bb707ab988090087d1d30000a8803c028170001a03082c004e0815fc5000940800a5fb65c000c080440b009984807808002e38ec1dc802008029ab004e04808a08004e10922708048080059526d740802408211c7000e788070080041b0117d8820a05631c0426019d28010808001cd05221881740828c0002c080199900b878804201a75c001c03b90400020ed5f800c008010c1003988806c3054d00022080083f00fc9c8018058374000c08005cf0030fc803c0204cc002c080085f5d403480722572d0005a036ecc004808001c1080025103de1500120631a80042083df7f0000ac800608001c903a6d880180800925183d4880ee0819cdb001fd4806e08112690001f0817e080de4d000b4c82ca080095907e06084be080adf30003c4808242df20000c0809a2500049880065d159c0008,
  0x463640011a0802ddf00ab94822e08001b1008d50802808c5e0003c0803e0f0007988024080444500132080060800bc3001a1c80f048d89c00240d724400c608125d7003c6080020800059188a948040557034007e08006f13481e0807a02f89c00fa08001c142eaa8801a08004090053a4803c03a394000408002b32a54248048080035f00474c804a08008e13a8ce0815a080079f14deac80e658dc60011e0800851009b6480e02f92dc00e2080247f02ca60813a08101a500030482a63197e00006080135d0034c4800a0801ff302dd80801e02490c005a081da0d0009f0800c2bf54800487d5188001a0801e070016ac8048080159700bd7481a20d7ee0000e026d6400840804937000b8c800a045f78003c05d330000e0802831000a4c800a0800a49002700803c082e957000228803e06ea8c01f6080001f905d608128415490013802bca0019c0c1e480062,
  0x793d1000143b4f58001008002f5080033d008bc9000c0801c2b1225508020a9ebf0003a080036d0ecd9c802c476834008a080118307d150810c6ba19800900803f5f00265880180580c800060205d4004e20a1e0001232d69c003008009f700b88c8410030ff401ba13990801d003b57801e608008f900337c801608071e1006870801208005a70170ac8008080027708003e5011f3d005a0804369009a4880160812fe500012c801e0803d910010e0802a09b844003008011ab003e9480120801af3000e588024d740c00012080028d058c748014172b44001c080146f00d32c8110080e8ed000ae4801602181000080a41e0001015954000201261000040080005902bf808074080009d025c88802a08239170002d48016b7f018000808007bb201938800a05055c00c6281bf800ae080109112dd1c81500801169002ae480d4096f0400a2080030537e2808120,
  0x800b6f16a2e8801008314e1000078801e08018fd007044801e303ae000309ed0c0004a08013ed15c01c806c12c7e4019801bc2c00460d528800e61f436c008208012710c8ec8820c0800aed122c50801601ab74000608000a70a2dc880540801e070009f080380812ef5002c6080b44e02c8005a08cd9b1000014823a2ec57001d839c5a000a8080ac8b0040b0802008006553f5950801c0800293018c188044080024111ab50803c08165b90027b880280802cad0006488060080184d000dc8800e1442e4023236d3c8000c08001c9037b30801249823400320348280072080035538437c809a02e2f0019ab18abc0010bc061c02a80801d710007c480425f57a80034044b800092080162500301c8016080024b2beb7080ae080062b32e17c800e0802821000808801008001611447988080037058008e3c3bf400240808dd9006a2c80320900100070,
  0x80650b01d07480b80ffe94003c08007370278048026081f63300135880304706f8001c08061870008108018595500017a08009f528512c8140080224f01804c80229eb54800144fd060000a01ac0400380244dc005a080024b08005f301119901f234dad4017408005d101165c81ae958440002a08033a100fabc80b0080074501ccfc80240802f29003964802808001074e9dd4808c080008b08000bf025d5d003a0a0278005608009c753b69c8004086f11f00002480480802ee70065ac80d808000fb0157d482c422c7c4012608004a30062a0801a3204140046080045d02676080142d90e80042080094f02e2ec8006026228004029554800301596a8011007f1d800a0080452b0079088086204ea4008e1980c00008a7605000422cacc400d808ed3c019808007bb00821c80ca0432d80020913f58005ab6aebc02440800c770b289c8002,
  0x802f09016148801e08003e508008c300503d000c08049e700c4c4802808098810007ec8002080017b00cb00803a08003356b39dc80080853cb300026c801c080392f0669848068a3596400289a16dc02f408002e7025584801e88890000181b75900030082252b000a50802c0467d800820a9317f00000c8032506ed0015ac11cf40014d773dc0174080ba7d0001dc81680800e5700e0b48006080e53f00013081740626d8011208083d500abe4804e049ff800a808001a511d61880480800593a2f3d8801204239c00d408186b30000ac80a20802a1300b948822e08039bb003eb48066080c59f0029f08004080082307a8f880661a87f4003040f98c001a08000950620a880464b597c006c0803551000a748030b90a3c003c6c3b94006ebd1cd000304045d0001608004c1152bec812c08000c1307dac811a4e87a8005608024d701c36482020800595006738803207214c01d4,
  0x22131c00245ce02c0026104f300028080181d014940800c080a0d90034088032090ca40070080025101133480501b02bc00fa2292900492214b54003001da9c03b60800527021ca080280c8910007a224fa4002401d914000a080e2030024c0803c080064d07ca288050022e08000c0800455412210800408001c10792a8801808001391a56988002080026b00724c800a47d9c0002608253db00007c801808005cb00fc64806c074fa400ac42aaac0002080017508001eb0186d1006a0840e400800800d810053e480f0080b82700103480fa08004a35f39b8814c0800fa7342790835a080016f080032900b6fd0022080397d005838800cbb9140000e080c7570020a4800c080490d007abc800c37c96c002e0800c95006e58801a083343f0002fc80120807b8b0002c0806608001b1015cdc8262080277303c57082120801f490009d480d0080293f025824800665dea0000c080153d04b7088050,
  0x80004f080025905d3c10024080189b00b958806605501400360800c2504b0c08120114600003292a244000ad21218002602fe5403240917b404a424ddd4003008000d3409dcc8082080179b0ab9788032082561300008c800a7d8a70006c04fae800860a2e84002808023bf0035c4801a084f2230002c88022030d7400960804a0f0065e8803c080e695004f808020080009d08000b50ecbc1000a0ae86400242cefd40068523ef401500802419013fc480040804369017c7c801222372800480cd3c8010eabcf54015897e75405d40800bdd007bfc808489384400060808b0d0051f0802001e2300004466b78002c1c5d70001606f66c0068081900900211c80540801fa50052dc8004091d7c008c04e4dc006a0802cef003b288090082af77000c788044ba397000541a22f8000608020e70ab7fc80180804fb700b6548064,
  0x1308fc00263a3ff0007616deec0098b6df0400280546cc004e080044303eaa88026044a1c02dc305da4012a1348b00048037500006808002f50a661080960d68140060824aec0004080546b01d8ec81764902d00358a73b2000600801f9d000960804e0802b8d07167c802a36afb00008080dc31000b608022080246b000b34803e080af130004a0800406b898001a08358730001348010080006514aec480a4081dd5f0000a4803a024ca80002080b5bb00713c801e08030a3004418801008111bf000528802a095af2b00002480380402dc0040080112d0017f480380805293022fac84c6080030100a938810403c32000360c31579000004801c08004450b0f4c802008003c71c86a480900b4c7c001008012cd16125c804e08002a56b5e608012080a7d10020948018339174003009a98c003839ff2c0040080089fd75b3c8002080d1990001d8801c,
  0x467c4002c0808ac700232480fc23dd8400d69aba08003208e23cd00001c8010095288700000c801879170c002004e6c400520822da70003f080aa08086090008748034281ba4003c0804d0f000cb480744e96d400160800115bb43b880020800595069a3481260b5198000c08003f101e140800a0800515c4719c8050025c9c0028080078d97046481c2186078001808036b9000af8802c080074b1117d0804031503000440800f4d009128809a080bd8f000dbc805429559c011c50e0cc006c22e6740396b247d0000c08065ad0002a880ee067a4c016e19efc000446ac298000a080416b003d8c802005b06c001c08000f1057c84800801c91c0004080170f02ba948006149718000842d0b80066d9c81c00a20fc548005a080009d1adee482aa0800359031620801e028a7c00320598c0001004e6600072,
  0x8013430016d0803a08044830150848014083a9af000644802a08000e9053980801e0801693009754804812a3b4003408013d9002424800e107e7000180806c55014e0080b4bddd48003a08dbce900003c80b408026690f2bd4801e08004c104a880800e08213290010dc818608004490048b882ac1d1e00018608011d100d75c81e0af04bc003603765800280856b010001f880c020c418003802e1f80048080d823007ef8804c6273600060080013d02df6080127fe65400a20327d80030080008908000df028459006604200c005005efb40012081578001685880400260801697022c10800a0811407002e8c80140803dab00b86c808808005a7005ff4802c0803ebf0007c4803a4e6c1800a269966c00120800fe90c2010803c837b8800487e193800122b28ac0018080015b4034ac80c80800f290bb5ac842a01fb30002c080085f1a92e8804c0803eb9010860804e,
  0x4720c001e0802f0500235080121c43cc0004b4591c008409132a9000024814a0833a750004f8813a7764a4005208002392b0a7080480832f5100018081680922b0002008ed7b100001080a607e054004a0800e7502f1b08006080130709ef5c803a08057c501ed50800223701c001811d964004c03adf405180cd714001e0803a670014f8801218d03400c4060d2c0014083272300005c800c209af40004080045d00dfa4807e08015910146b88008081f4ed0007d8802a0420f40012080013900d6a0802a030df40028037adc000c0825fc900035480d82d9a2c000201c9d000d0080136d037bf08032025e4c001008015bb22577480fe090ece30000108034086e3fb0001688198086529f0000a8802a080009701c9bc801402353c00ee0209a00020080059503b1a0819c080285d040488829a080919d001f5c81620832653000150801402ad48006c,
  0x8053fb00df9080d0086ac4900003083546bcb6800260724f4002a080115f05e1f8801c0802b2702ba1080080800751003d40802808597490000f080d20811e5d0021848108bb33bc01e636f15000267c9fe4001608001b164a02880021aa134007e054b18009c08000c5080018d0be341001808008cb007910800a11c364002008017b90014b48034d8e4e4000808015170a1054800a08001850dbab080143b46880048027938000c15076000600800f950271a08012089a039000074805a067fd8006a081fff70001148558096234001e0801021001728808008112b7002be880dc05f9100030703590008c08064f9005f0880241b09b000a6080385f03e4cc800e08004a31454c8803c0801741001af080a80800e9b01bbe080fa081013b0019ec80147ff0f400060497a8007e0804c330026bc80281289940054353c6403f25a8c6000e21dbecc0038,
  0x8f2f84001c2b4b5c000206de80004e08003a107fef48034516b1c001e1e0cc000061fc5b400480a026c001878426c003c080b31d0031148062022408004ecc250400dc0800ae502835c80d48103c40058208d3400080801ff301f2ec80724b8828004e714544001c0800d8534cfa480a408062db000f5c8052d4b5a8020c01e94000be080006b02e5e48068080184927034c804603355800d2089e3ab00002482b4080ff0d00124c80600811b40076080061f401b508048289ce0000e0801ae300110c80300800287021de480940806f7d00864c80a86d8bc402e49ce81c002a080b807000370801e080997d006acc806c0800869066ff480660800b7b00497080280808eaf0001e080721b3c2400060a677000620800ab519136c800a0d58e8003208073c901639481720f8310001a04c6f40006080016108a0708090,
  0x826f8f0002a480220800b11a9e78080020566e4000c06de140028080069d03ad64801208746090000f08032080098f04f27c81180241440036080006d080015b031531003c08018eb0594a8801209b650500000c801a9590e00052100000d080006b3dbf6d014008839c005a08014b102870881900820f6b000078803c01c110007a0818ae1001d2c83720800905382b6880ee024f84030e0800529028720801c0800ddb0034c8800203707c0064083c961000054800e881540001008017b9115f20801e0f966c006208008dd1de2e0801c080793900322880c008000df36e448803c0802719008eb080300361500012080a931009354802c08030e5006614801208004a3214990807602a21c001484d8ec009c0cb30c004e2a45c800880801a7b0b3aa8802a46530c001418c07c009401fa34000e01ce2801ce07d23404f20800f47006b0881e009152800706af308006e,
  0x63cd94003a08000c507bde08012afe8f400360800af3549150801e0808587001344802408000a7040ecc802a08040450019c880540800b9302d63080300800e350181b08134031bc8002808002bd073c088008021968001008012d11088e8801a080085f00b0cc804608007c3162588801408016f9003ca080580800f59597d5080b6055d840190080015d00bff4806e01a1f80252a96c3c00222e66e00018362c1000600800c9d944250800c101328008688eefc009408175d500018c808423241c021808000d303a354800a21793800202ecee800101477c8000e12bc2400420a9ba7d000008804c0cedc0008c082207b000a18805e02340c00ec080134302f18c80b408c5b6f000044803003edc4000a08090fd000cd8800c08055b1008a6080e4080b17f00a9f8828a0801b6b0b1f4c83d20800773024220802202994c003c0864a3b000054800608050a100a668804a,
  0x80ad8100126c8056038ab8003a7e8b5c000e088ac85000058801e02db840052080035919daa881f20800aab2c033481740826f51000954805006427400120817c750000f8804e03b524001c0800727131fac803e02a5f8000c0801c810044e080f60f20cc02aa080065b010fe080ea080043f09c714824e2a76700022257004002c02639c004808071cb003314802207c680006e0ab13c000a0800161afd19080200805a13000910800c028b28000c08042530025a0801e070e6400540827c1f0000948004080df550004d4801a0800071080035510fa01004208191b9001da48004d075a4004214b2900050097c98100001080460e9f0400c60800277028e788024082a8e70001b0800c0c39d800c69d1e5c01b208003d1008f188168080080f24585881860e66ec0336080241900392080100801bd100168080140804ec1013ad880163d0524000608016ed00f4e08086,
  0x8e268d00002c80240298ac0036080980b002cf880160700740054264ccc0014080010732fc54804c01ebac000e1807280010080136902e0088008080035b0933b880880e5578002a6e922c0008084309f0000a4806a0801025002550800809df6000760803571000ce4811c033fc4023e08047fb00ffc08050048a60021c149cc801ba2d1284007a0802159001580801208000b30e331480487b04340048584fd400220801181001098805c7af6c0002208009fd07ce6c80ae9b7420000c08002517afb98803e0802b97003644805a080303b0074f8804c022bc0000c08dd3800b408000df08001c10c684100020c8df40048080044f013474806c0800fbb0a6c6c801008001f700f804801826fd6c005a08003e505697080d208000b3080010d022bcd02cc041e6c007e1c49c800181fd938012608044bd006bcc80103bc544000eb1b3200016,
  0x99a000070080015b05bc2080202ac760009679280c0028080007f08001610b10b5015e4a2448009c0a2e523000010806029d910000402e1b80002080298f031484800408008f500b6348006bd95700018329ca000361282ec007a0801e13003700810808212950000b083c40800047034ae881920c30b4003c08131cb003c3c800c0800bdd0eaa14801408153350001fc8082080005916f188804e0803275000a8c81bc083955f0000548068d0e0a4000c051bbc001c0884dc70000cc807a080040f4da3a08012082d6d700007c8018080139f06b5f4800a08540ad00022880427b72cc003608004e1004068805c08007b539163080780802f4100182080060803a03012ebc801e08044f901ddf880ae08001af08001c908dadd003c08112a5002104856212738000781d53b00002080fc6100068c803c0820a11000d4c80280bfeec0012080014b093420801408b383300008880060818a4300099480100800ed12cd87c8080,
  0x6edd40084da210c001e080031d0720d0801c0423d8000c08070ab0004208024d6be58010e080039760daac803c276444000c041d0c00320ada98007c0847a5b0000908018100003525752080d208007db021e6480fe082e25b00080083ca0808af5000e34807a08d2a8004e080195b000d4c80160801ad500c2708050170c900088080044903cf00803006ee2000420ac041f00000c803c531f8400562785a8002208002b318b66480cc0800a21b8119c81f455dc5400460739f8003e08004ff0318bc8022cf1e18000e450fbc00ae081dea50000d080a8080004708000e50614e1005203f684000c080003d0b0634801208029ed00c840806e03b2c400d008002bd0ce9dc801408010fd1c18e480ea08043af00771884b60338ec007c100005305223c80423292e0008008039bb000ee0800a0803d37038ae4803805e61c000429efec003608014e701ffc88074,
  0x8024af06c624802608013690038b0805e1e858c025e080007f091db88110032168002a08003df0800709007b65004204142000040b5368001a080756b0020b4800a080017f096ed0809c071c58002408005cf008bb08032080079f019dfc800408033790005048008087b19d0000a48046494208010acb961401c808432c0096b9c038003608001eb21421483360820a0003c328598003408000c511e4408006a64d24000c080094d14cf1c801808f51400960802db508ba4080182d651000a40809c2f00464881a408000b3063e00817a08087f700abf4800406627c001e0801e2f014088800608064f90012fc80720815e35001a8880120801247017e74803c08566810002048012081c441000d9880180800a7b002ef8803887935800160802e03073ee48030080bcb700102c80ae81b4300044a30cd80106080109d2c3fc4817620fc900174039b480216080085f05389c8024,
  0xb10e000120225c400306581cc014208003b3299208800808001b70800503016e09006a0801da703099c801a08054490058c08034085a9530000d8801a681e3c0034080024b0a691480680800e870057ac807855766c0046080cb29000450801401dcc8008a0ef71c0058d0715400726f47a0002406b148008c0544c000cc08072ef0029a8804008059f50041588066274494010803b15400aa08a7d2500005881f2d4da6c0172984d50023c192ad8001e547b74005e3d7f40002a1043ac00080805f950026cc80600800d8b1555b4807c08002cf0b484c811a0801a4d02ed108140080060d004b50801e9f3454002808307c000c044f7c006e0816da10000d080e89032a000300805897001ec080200806571000680806a01c764002a08002bd016278803208385d90002cc80301e3ee4005808291050000fc843a3ffbb0000a,
  0x32fd00054156978001a220c6c005e0801d1b01807880900283c8006208006531af84c80b21aff1000c0406410057608057230005f4809208005cf08bfc080180805a110002f0803c105ed800180804453002ba8804601c1f40020087b3c0030080127113e3dc804624cf90008007a530000c080480100300880100800bb9001938800208c84d9000064805a09484000700803f910269a08062080164f0014b48028084cfd500030c80300804a5d02c43c81b008194c30001a4806e0807ca3014b90806641cf2c000c08006fd06a90c80300808995000a34800609c7a0000c0801ec7009268803a02f6c4002a320280003008000df0f55e0802c080052f4a85e8801205ba5401480a2142300000c829608006ad0038188022143f0400560802e2d00408880540bd4d0003c6d61a8020ebb85dc009e1b1180000407bcd800300800a57086268805c,
  0x5ffad8000608001a5080024100a74d000e037b8000120908bc00040808d0d000354808a08019970084c080320226ac003a546168004e3322d4008408003775507948008081c1b700019c807e3abb68009a0800fef006a5c802a0800a3101db508062064c24003404c0a40054080061f05052c8012080176304f0c880424880340038080099b0095e480c40810ad7002454805c080866300074c803c09c2d2b00001c801e0800061080015d1923b1001e1d1d4c0016080014b0202c8810817b8d8004808009a9b3ebd880b615b944002e08001bb059b80c002080089b38b27486c003cefc00700801d9f04d97c805c0800ac10036a4802a08ea0d1000010800a6e30940068080044578c50c800a0802a25000918800c0800c6d048300801808013430117f08006082d5c50009248002080b45b0005c0806c080aac5000578800c0800a750aa650808a080be25000514803a08d12b700001880840806367000b4080e0080062fc7d3808028,
  0x804b59007e3c8014d0bdcc0016080013702f3a0802c0803b1b000bf8807857a4f80060045718005403ebd000068f4b8400725a718002f4357b68001c0800095589b6085a60802f75001cbc80060329880062080ff2f0001c48004b607cc0066476e50002cb889c8000c8c1e0000a8100002f621d9080241d59780006080081500aab4801c08026dd03326480060571c8006c08006bb0066c08002dadc1c002208068030002e8800c5d606000480830487000270806c572808002c081debd0002e08010080008301b300806e8d802400940800515002f648060151d4c00060e0010002c74834801bc080130d41b960822208025bd006e24800a0214c805f0081177d000d1880760aa5ec003c0800c0702fcdc80420802429000cc0801e02e7f4006008179590000e4801870feb4000e08036e9010a98800ab3151c001e,
  0x81e5cf00068c8112441558017c5bf840003c05286800040321c0003028d5200008379e500034080227503a5488104080017b03b56080fa0800d5500f5648014080c293001694812005e7bc00220d5e40001a2271dc005e0813a81000330800c081b0e3000228809c2409000066080040715890480080800ae718374c801c0801b3b00b1b48092080469d00339880a6081a53f00189c8036082672b000090803808003136638208052080e7d70028bc80c6080015b02f0d084aa080010101956c81a439393c00b0080161302452c800a94fb60004e08003f1006b4c800e0826b67000268800608007e1006ea480e8142b0c004a05fb58001808e5be3000038804608005db174cfc8050084a3db000194801001e06c00cc02a7a4003e0808c3b00e4e880120801c55002174802a42eb900058d1748000200800fef484f40803a0801e070cdf7480d23f8718000c080915100de30804e,
  0x483b80040080019902aa68801a08093a700065c81a2080013d1497c0804408001b7008ae880a80801f970116088144025420008203a4040182483d5801da05b7bc00660aad2c5000008814a059a940100080061f02c31c808c5f9074007008026050023c4800c0802831000c848006137a18006e0801ec10043e48058082e16b0000848018019bb40002038638003a0355bc002a080055d0119a080060800bfb0891fc80200801ea1001f0c8034080b629001fbc801208a0769000018805003ede800280802da1000a68802a6ebb8401dc1669e4032808031210117cc82b404fa9c0040025374004e32e728000c08026b30011a08008060a10001c020e680012080483100ff54804a07f5e000063ef03c005208009adaea47080bcd27b5800061022e40012c7d57800466c792c013e025f8001d0080a6bb00016081c2,
  0x800b891e93b4802401f464008c08012b9008a5c800a03921000504a9cf001fe0801aad00bcd4815408009ef001a7c80f008001c108ad2c803609ea0000808087000286080069dbe542c8122080189b0145d0800a08006499cb8ec800208001010748d880c01243b8015408003972effb08038251b0000600800b510034c080a0080233500b700804208006df0025bc80140822a5d00026c8034080235901fecc800c25e1140056081589f000208804e04c42c004c0800cf1077e2c824803d04c012408005090c231c802c0dca0c001e416f38003c0823f83000fd08040080003d1dd870805c080299b0c6188830a0804a4103801c80d824144c00080801b9d001da48060080015d0ad4dc802a0732d00064080006108001510309a9002a0812b6b0011648014080285d00334480d0080051700729c80fe088c909000130800a0841f8100009c80187ee1240048052224001e0801a7b012c0080080801693009850809c,
  0x80007103b260816007a3a00126080102b270a5c808a080e33b000180801e0800251008244824c020ea403f608067270017408038080246b016fd080180801807007de080182cfe900028c488a000a4948728000608067e500af04801ecc93d0001e0821361000cac805404662400a8143f84001e5a7b2000160800dab00c6b4801a0880f450000408016080042d0039e4804ec165480354212cd0002c091fb8002408003f1b232708018043f00003c36491800120800359011b6c80100400a40032080041b011f60800ad47da40060080016f0143dc801809a45e300000c803e1334e0000405b3f806a808114bb0041e8803208060d900442c800a1fd850001a08019ed1f52a48010080063d004fec803608002332e38f080aa05a41c000608015c101ad10804e09a4a400400805afb001e8480d208001a503fe70806608013eb02e044806e02d0080082,
  0x800ac100cf0c80184ef09c008c080aa35000274804c025674003608002e70800503006af9004a3696640048090f34000a08006cd1dbb00808a0a5aec002005f594004208003b9004088815c09eece900001080be08002b34702ec804a88eda0016e62bc9403121053e00010134340034a0803e1100368c80160812e6b000180802c080092f14faf8802208012731c8d1480080800ad9009664801e529b08001c02b32000660800c3105eca4801443b8cc0066235520000a08025f7024ce4802a080007f08000e502506900fe08013ff000de4800a14d648005408019a90bcb8080e408006170dfbd8801e0802b8d0006cc803608002810084908012073674002a0802033005628803097a5f80006a6dfac002a024798003c08002d7015ea0808a0862df5000144807213c398001408007090160c08016076404000808001f7023b0c80b408121c100093480760807e9d001b308008,
  0x81be8f000324803601ac2800380805e31013a6880f40a272000b402b8480042080a001004b8483560800ac1a315588084080391d01478080280800049285ff0802608182b7000a7c801002c88c004e08009550f46688204080062b127f20822808007cf006bd080080955400052d80324002c0800679925484800a02cdf0007408002dd00c1e8809608001e700c454800c22a38c001c080026901f91480ae0233d00068042760000402c418000c08034d3001b008032080281f031a8c804e39a400002a080cbb900016c807e08009250c28d081864d301403820800d79162de0814c108a8800403c17880042081b0b30001a48018080017503a98c80241f2ffc005a0322f80026067fc4005417e16c002808cc293000024800c05fd6c00a80800fad4795d4808c080539900281c81368e8c78002a0800f0d00ab3c803243705000540807a6900405880e2,
  0x8002f5832cfc810856c93c00fc080b4430020ec81a4080013701ef9480ae027580002a154b7c00040800557026eec800e0602f80004ac1a0000060800a134b0cfc800601b3a800360805cd10219548002046078004e080326f00917c804c0800305021384807204a520003608021af032004810a08087c70011e081f80867b00070080048b3cb0d0815894a8a00022c1c7dc002435e764002a080013d748380805c1d71e8008208010210771cc8156148f6802a8c20cc80018080013d59ca08800c08008dd516f8080ac46f3f800440800de7004a60808ead601c00420800443035100801e08007e103557480680806b230032d4804e0800409006a18800c5162c0001e09ec74003a131370003c7bc168006808580670000688288488ff8016e08011a503c77c800608006117064b0807e1292ec0016080546100e5f8801ea7a3540084,
  0x8004e1021be0804829b210000a02943c00662f3d9000420f3aec00200803b03001f7c80fa0801d690209b8807a2ae06c00f60801253003968803609b11c001c2c3634002608023c5002df880100800e5900199880180dd98800181d0598005008027af00635880160801a5100183c805408005d51e9d2c82a202f330001c08028db01ed9880480809b63009798809806a6e800641b8c1000ba0b645403ba069378003808003c79c06f880de080050b06bb1c8010703524000ecd21a00078085ae2d000070803a080004308003d11601ad00186c882c003208025f70016b880185f83d800460840f7300008480561e7400007e080425303058480160286f8003e02cf8c003608079010006d0803408038b7000708814408002f502b50084e210717c00060c0530001e080635f0002448004086929500009c801e080b599000210806c08006111268888056,
  0x811b1300024083260800c612341c4801808036cd0024348042069f4000185feed000780804681026720802adb352400040802d3b014de4802a14b1d0002608011153638e480040ccc6c003e0800b570034a0801c0ad8c800627fe8ec00f01061d40004046b9c006060dac40036084450007e469fec00f0080685d00434483de02d8e8003008037030005b8814408015b5000d5080240801949059148806e0828849000c4c8018178d2c000c08000ad08002f506b30d001c0833605000144803e080f791000790803c080016102580880c608004b1128b84801e70fb10001c080103900610880320ff67c001e080005308000670c2c1900041c2b10005408023330e0bf880cc080143b02f1f080300801247000c308008a1566000040f55f800b405bcb0009e0640dc02fa575b000046091a04d0000248024657984003603dbc0003808038650043908258,
  0x801915000bfc8004046f5c00c6080115f00a668807208389c50000fc8054b42a3c00020800be1017ae8803423ab70001227eafc0026690020005a08740a10001b480be08024fb108db0803c0806c29006be8802a08005112190e4801878a734001405e8ac004608071d100468080d80800aab008610809608177a70016bc801223148000f2b6b5ac00460806629006270861807eae0005a22482c00140800ed1255bd48018080011501a72c80ae081c32b0003888004d819500030080039700b8b0800808075d1002e0080540801cb7001f78802e603f3c000e0801741004360801e02812400a60801087039b58803c0a2660003208029d5003f44801622cef0013e08006f70181bc80ea1e2a0000066783fc0014080169f0014ec8006080678501a44080b80ef4f00060080a24d000270824e0811ba90017e481303bc22c003e043e6800a201c594000a,
  0x800511831ed080600498300018108fc0003c2f0f88000c080035f1ac9d080264fc22c00220801e0b01b4208008080045d187630805a0800d010d0a8481421afb680188080028307c01882800802f09000af882ea44d6940012080b4130019708028506880001808007275ff610803c0800b57006438800c080d2e9000240803c0800ed10021188018135d38012608196b100138c807808009350734ac8038080122b002884801e080e25b0051b08060091c11f00001080580800c2f125040802a0800b6f00771c804408157a5000274805a0a56855000010804c0827bab0000d880320b7462100000480345e338c0108082248700032480920e79280052087853500006c804e08129af000d9880502cfa38002832a7080002973414006c14970400c002063c05be093d1001b002fe30001c66b2680008080022300e1c880ae023114000a0800d690018a8800602b8cc0008,
  0x80743900197c8136080ae4d0020a080246c1098003c0807a570002a0800c080bb27003c78800e0236fc0028382c2c005608001756a3b5080b4188f08013e04e3ac01e40800fd1049d94810a08d7f0900007080b4cc10b800281676e80018080357b03f618807808005f300d3f8806c0bacc0002084dd00005a08002090a75ac802e0819787000b10802a080fe6300021c800e042380008817e17001d60800cb9001e1480d0091205d00002480364d1558001208000c701dd6c809e07a158001e2f3efc00220ea6d8000c08033ad00f9c0809608082450002048050086d8790000bc832e088abe1000048824043b018010a0800277009ca480ae0841d05000058802e80f19c000e0ab5f0002ec8fc1c00b6046d780016080030100d64480064d5ad0000808a50bf0000e080de5e7554000c73ef2c01a40800c25063b44804e08003f504f628801c,
  0x84fd0013ea7198c017e0800eb700acf8800c08033fd084960802a0800527008c7c801a08002870067e8801c07a8e00006b7a5240006080ab89000d988008080448301913880360803b530021648030c814b4023e08f138100003081aa26799c000e080786d009e8080d6082cfc300006c804a0800815026ec080100801e4f110e2080c808115d90000d0800ac1e624005c0337fc002246128006080362500004080284900121880080d5c28000a0bdbdc00aa0758f00054be09b800045763c0000c0d9ff80026080036d00d9cc8034081b475000294803608170ab0004f8800e02329c0048030304002a080271700509882680805cf9017148803652106401c80a0dbb900000c809008002a11dc9948002080d5490003f8804e08012530036bc8006428590005408003b3040e88808a08004250cc95c8004050d3c0012080121d01c4b880b0080dd5f0007e8828e,
  0x8086ef004f0880184227d80048085a8cb0000788036080006508000c7053d0d006c34c97400240802683000c548326a264c0019e04c53400c46cf954001a080010d7ce958802808000710235c88044080427d00077080820953d7500000c803e08023bf0007d0804601f55400800801433001fc4807c0800dd500f36c8020087190b0000c4800a081ca530019688038a24a68001607bc9c004808002cf01644c806e080035500c6b08054081a11d00012880540d22c0003008003b9036560804608019990409d480e0088f9c5000044811410d9d4001c08028d50e37cc8066080ca9f001428803c080a3fd00627080980800e3501834080e808000ad031350810a58dc0c04ea080052901fb18800e08e2a40084080307d0006bc80580800503098844801e08000a7055d28806c080b6db0014a080024360c4003406f3fc003037f5840008080429d000e9c803008000fb1a648c803608003fb0f1058808808176930004c8805c,
  0x80cff70020dc81760801357004ef880b40809b9f00053080a2a3b6bc00360800347005e4080400806317000840810a080277f0022b481da251888053a42eb04000a3c447000302db0d0000c0282a800440800cb91c12f080402fa570004e0800cfb0013ec800c7a9d3c000c080fcc50000fc809c0804d41019974801208003a1023058801a0cd5f09000004802208454e10001b0807a05bc340040367c440090bb87ec001e549a8000200571c0004608019490022ec8030080006b0d47cc803808005c91dd50c803c080160700df648036643900009a13dc1c00020801367000d18806a703f8c000e084319b00003880a00228180030070248002a0a7f7c009c0800c7707b264802a0800049975ee8803c08001f76c47a08042309b7c0048b9724c007a080c6cb0001d8813601b0240188082db030007fc800a199668003208092a10062bc8046,
  0x82bb9b00026880340821103000090805a080130d00c8f4802c080115908b90480228274000104080074508cae880165d8a0c00148370440022080062346632080020801b73008854805879551c004208023b1001818802408050830014a0806208007bb052eac800649889000a00808fe100273080300801229212c1080500fa930024a048654003808000e99aecac801811617c002a0b9bb80018081c5c700012880407185a8002c07fb400070b2db200222080c3b5000a148474080df5b000bf4800c175bfc003c100000b61a04c800608e0581000018809208029ab006a2480400832ec100006c801a0803455045f40801c4b0b580008030cc8001208002a101d0a480aca790f400205d7b8c002489b18c002208133cd0009f08008076a20000a081e67f000b7c804401ba540036080006b152b4880100800b51055c98802ca9ada00010a5e580001e,
  0x8009231080f0807e42c7a4001a0806e03000520801e0804333000f34809a080023b01221081400800ffd034cf080f60e9d44003c080010f08ac94804c08004633e5a94803c081075d00021c800c3aef54009c08023bf01653c807e0355b000e408008e91e68b882f4080041b07eb40809208000fb080037301e3dd00280800ad9022d7c817a026ad8001e08065ff01032c801a0422f8001e0803463004e44803c06a17400660800a97002b4880660995adf00001c80c40808ba900660c803802497c006401cca400440803b390518bc8064c7e06c012e01cdb0005808006f101458080480943567000030804a041cfc0006080028d005f90809c631bb80046a26a5c002608001eb019f40803c0800bb9614f0880360800b1b003f2c803009ea5c002807aae40080080545f0289dc812c4b129401a8081436f0000fc836e12cb18005808003d700ff48807211e76400480810f510001448026,
  0x1769e800304542d8018207e0ec004c028f140018080906d000a44801808005e7c2fc34800c080016f0c0e04800e0ef618003009c77d700000880840803e6500a210804e2ccc9c000a08a93a5000060809e024cac0586080348100109882128e74dc009c953abc000c0800f4d0e5ea4800a08004bd3454b0801e39dd4c0044d8b38c000a0800de70a8b88801e080010101a7fc80024be52800120809aff000eec800c08025310105748012080894d0001b88028080001d080006b0abd39008c0800ad9007df0809408012b304723880b60800b99003f5c8012080fda900102880461856ac0020030ebc00520808e79009f1880c0230f8800bc08080410002f082ee0800685ab5114834e58d52800220800e6b0052d4807808030010068f480145113ac00700eb46400120800ae7002208800238113c0018208fcc0006021508007608043a900243c8006081154f0001808018,
  0x8010c1005b248054080492b000e6c804e0800061080048b0b62d9000c1a46d0002808013d9001380809e080118108b6b480641ac91c00180804f7b000c84808a08007cd06d3c8837a0800239035d4c801c090519700003c801e0800a6106da10801408000970800119026a99008a08015c1054f5c80460800b6f0049688020080033b014fc880642d3c000012d97db4006836e52400e80800061029d8480ec0803d03015f7c8192080035f01c5408012120304007208024bb0771e8802e1147d4000ebfbcc0003a02d39c00ba0330480048033a68004e0339540054080204d000dbc80f201c420002e0a1bbc00a4050be40058080032b00a8248008080067fa27664801808011390884a4800a786558003206ebc4003a080011541e0e083aa08000e301f4b4814e081135100015080ba4697040096d1277000bc080128f011308810e0209fc00fc10615c001c26570400a2,
  0x8002c508007f7007761001808085ff00acf0802e08031090068c4800c080049d0ddf1c80140800949039cac801e080ba650001e8803a0c914401400823a890000648198080640300086c82bc080c8ef00732c803808095b1011074807608000b32259608038083f761000290809004bfb0010c0800773085bd8801e08019c7000b7c801e0800065080025f036d81002ab787540008da1c2c001e08017e90024e080a215a54c00d2080771d000278824408005c9003a5080320808867005c0c80fa08002870785b880240800185036090803e08011d100b7d4802208009ad016d708086172544001e15fff8007808000d3010f7880100800cb502cb3884526040b4003a03c4e000140803e1104eba8803c35c90000280805aef005c10806008005270e18d0803008079ff000c908080080e963003d90808e6ef91c03c25aa330005e05bf5c001a0806b39001700803008002094934e0800c080009505e988802852a1a80044080017b0180d08042,
  0x8021e50009f880840809c970006e080040802327027d6882d01e6a380008080102502aef8800a03c27c003208003b300ea70804c081415b0005888090080009516a0888044472ed00130080123747b89080180800371038fa0802c14724800280800dfd323e6880740800209076270813250760402b20800af1643d9880e278515400265456d801929490e401f22f81b000b40628d8003c086afed0000d0800422b5880012081d9cb0004ec8036080159b0132d880365ac8f400069b8f80001202f76c00426b0568002008005b3080063d00390900fa08b614000203cca0002e080026907089c80781a204401c2080109100f270803808004a30320e081f20808d9b000b0c80b40802a7301665480e4080090700ce54800a0800517328548802c08010a503f0e0818a080037700cd44802a1f0068005408bb35d000030814456bba8009c035af00024080119b247db88014,
  0x8020b1000898803c149290001808078850004a08036080052704318c8022083569f000270808a080006504778480260803b030010f080340dd568009807e278001c08007ed03804081b208014cb002414808a08006d9484628800cd61ed000100802e1f0adf7080d4080d0bd0053d8805a0680b40102062cf0005e080037700644480140b90d4000a0809c670013088038a180d80066080725500022c8078080c8ed000704800c01f68400b80800df300dbcc80ba08001391db2f080e47c1f580186080af99000624806c0802b4b000834808c11da3c003a5e7058002c020e0000100595e0000e23f46400c408448c300008480c00800959042c84804453a04c00222ff7f000da082731d00008c81da1115f800e208001a3bc343c81700bfc199000004808e08006fd0026e8801229dc2400320803e2f000bc08084890f08007608fc479000024801a0803ee70003b88018,
  0x1be680078072c68009008011c30635f8807c080085d01656080c266dde40118065bd4026c08001b101ba84811802202c00e60809e4700db5881e012f878000c60000027583aec0cc02d5a800344b9600003c080044f00499880c216306c0022080023908e2c080664b210c00480808891006894800249576000241de77800a0056748002c0816e07002780805e046a1c004a09e99000160800bb9002eec806c080294704af94803c03fec4008c08002652a1acc80ba08000c7080049d029b79004810de4800e813672803360804bf70017dc8024080457700f03c802c24e644003c08023c90478dc803a0409b0003008006c503e49080da0294040016080006b076110828295aa5c027c06b034001e080023b056238800208097d90020448036070318003c0dfaf0001e0c69fcf000004804e15467800480c1d380060,
  0x80ac45000d94801008130c10003e480080b62e4001c08075eb0013ec842c08000e94d1e34802c080020b00acac80300805827004484801c08004d500a0448002080016702ca88801e04766c005809622e700000c801e0801525002400800c080008b196338807208008510059dc806e08019a3008f78801ecfcfdc00223845b80038080311900882880540283100022080157d000e0480921313f8009c09a8d89000010801201bdf400be08346870005d0806c080683f0018d88176080012501ca24811408015f7000bcc800c092d2c00105c6b44017c0800ed16e5324805a08168ad00058080cc0803c0d0379a8806c1c39f002aa08013c307419c8032088038f00003880640800281080033700b3710012080dd170015cc80300897e4d000084802008017d5080174801c08000e5011fdc81680802531001f5c8084875a3c000c06137400380209b4000a082af4d000ae0803e307d0c000a0803899000690800c0718380008,
  0x8004c7846bc4801408003f53ea9a4801c0815a430001ec80389c724c005e08000bf3705d8802c08000fb01259080700801a211996b08006080541900038480f20c1820001c080024115196880323de94c00de0801421000cb8802e08009f704b9fc803e0f0b9000280385e0008608385eb000074804215d9700058083fe7d00006080b6123f04009608001afbe36d8811808042c500c828821208004cdc1915c83d8080878f00031c800a0855939000090801208002090e2a94802003cbfc00120830341000058803002d84800040800ffb05a0c0803610f5e4005a0443a00018080329900063080a808266d10001e08008bf6410005408006470de4a881064e051c024c03632400320801d63027ee0804208003a901dddc802a08003d70219088034045de00138045f90044603107c00480805d190045ec805208000a7083f10802a0800eef00441c80122b10e8003e58d2940090,
  0x804be9000cd880600802be7003fd88006d0d40c004408ef0a500001c800a080116f13e6308050080010f00f77080a20800e4b00190c805a08010c90d41b8800a4579bc002c2c812c000602432000122b475c000c572264003601e6080066080a55b00204480300802e5b00061c80043bc364003e3550a8003c0d3cf000400c0b10004a3c9c3400e23b5c9803622db8e401980f47fc02380eab64003c080dac9000564801e080623b001c2080329fd7ec001e08000a70800239029e0100160d54a40080081836d00292c803c1a25d4004008009e306f9e4800e0802513006dc08016080263b00a62c80480804f630020dc814601b4e800b8082c380006296d9c0002023ed8000a0800ac10031ec809e0754e804ba080011543764c80065f25780032b8f5f4009a0869c59000030803e0806c9100349480520818d45000330804e,
  0x3cdb0c043408036350196ac80d83e074c002a08abc4700005880104e76c8000c642210000c1fc848000c132780002c0217a8001e10ae24005208006df009d088134096008d000020800c1682f8001c08002f50d2150800c0801b59060a68808c536920001c03aff800ba0818d7300033c804e0fce8800c0080352d076ab881fe08016c300f774808a02185801522ba14c01ea0808b5d0002d080f008000a7078ff080bc07f8580078080022d08e568802a0bee4c00121b3310000c0802d1d002a5880160800c5b3b7f6c80060811b81000900802059b3c00022080067f004c448014c048bc003a07ea20000808002811f36f080540910f5900003880460801ad5001c8c80120801f39001cf880b608000c7080016123d88d001e5259700006080454900da5c8412084b37100036080fc080091d7447c8804403e6e000c4080030513fab8832a0800a6f00a9a48036,
  0x800d8d02259080081ceac0000a080150b004dc480620800517023c0880c00685a8006cb70e30033605086c00465a817800200805c4702810880820a59b3b00000c801e0800ab5003828800608023c9001a7c800208558d700008880242363c0002838bb30002ac123fc0012080023900fa388020080546d00e85881f208a8b40072055db0002836e3a000608c41e002ee2bde5c0140080037100416c828208000f10800419019f01001208090c10013fc802e080529d018180804208009056633fc804a0804a890113988004080076113c260806e0231bc00540853447000094803a0b9988004808005fb0d8f4880e4080011537dd90805402aca8003808017e126c9d8800a08002810086c4802608110c5001238801e0800abd30fa6c802e03ab000072080024b00768c803e135a6001441163c802a60804973000d948012047f18001c0b859000185f5ec000f6,
  0x9145c02400648d4020a080052904bd60828808017b300b770800c0802a65006bc8800a4b4c5c0006080018d209358800609105c002c0bfa8c004c081ca710005c4801221dbd8005a08000175877cc802406b0ac001e080025f02de40802c0801d9f0028e8800a094a4c002008002a501d9b4800608023ef000a78804e081b57d000efc80f40859a130002c4804e080009d061d2880542649c000187d949000d80aede0001808002d70056d0806602f6ac001e0801499004c6880f808035bf0008f880b401dc5000ac080055703d6f882fc080028d026f80811208006a1045d748006,
]

theorem S0 : RSFrame.seg 52065062000000 52065062996990 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510504514100514104004514410014410104504504510110014110004514000504104104014514114400404010510104110400510410514514404014110514114414514414504504514114514514410514404504500500514414514514514500014500114414114500110114510514514514400010514514014510510404114414514514410504514510514114014510555555554515555555555515555514555555555555555554455414555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065061991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065062000000 52065063000000 52065062996990 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410404500510504514100514104004514410014410104504504510110014110004514000504104104014514114400404010510104110400510410514514404014110514114414514414504504514114514514410514404504500500514414514514514500014500114414114500110114510514514514400010514514014510510404114414514514410504514510514114014510555555554515555555555515555514555555555555555554455414555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065062 * 1000000 ≤ n → n < 52065063 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065062000000 52065061991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065062 <= b) (hhi : b < 52065063) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065062 52065063 RSData.cov b hb hlo hhi
