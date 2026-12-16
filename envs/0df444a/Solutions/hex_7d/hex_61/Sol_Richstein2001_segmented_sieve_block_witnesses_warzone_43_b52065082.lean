-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065082
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:25:03.172319+00:00
-- url     : https://prove2.me/submissions/7d82096c-249a-47f3-bdb6-a55664787021

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065082. Every even n in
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
  0x511e5800243fe750000609343c002808002e3005664801e060378003c080051b01d16080180802e8500759080561e905c001c0809e4700510c80620800107084d28803c6cab1000180800647bccc6080061da7f40030032af400065c2c7800c608001f7007f3c801c08012b900279c802a02d6f0024c21bda80012080ca4b0007d4854008001330505748056028ee800541d8400002a080107b00227c80045fca54002043a42c00ae030a78005a2280040018ba35e40060080010104373c801e084f27f00018880060803071017b4c804008001bb03561c80500821deb0000d48006085fab500019080165f7bf400c8080b11d0001dc8058110e2c0026080121f06d558804842fc980004080135d2221e080080f283000a0080139d029550800c0816a330008b88032080068303d6ac8006480c38000c0a241000c4080033b00f0a89598,
  0x8029a70a2dd481a60557f80048080021d08004c70082b9000c099d00001c0310f80006085cb130000848074080d4e7000364804262d8b001f801c0a0001c080378d01f7b8801408002ef00d300803408ffb80030080004308003770885d90558217758000e20b144004201970800340800f0d007980800608035770030b4800e08055b7002368800608042430070f4802a08000890398c8800a081e3130001a4802cc6a23400880800cf70035ac82940815bb1000ec4824e04cb080012080020b03284c80960804e17026708802e03b2bc006e0802195014c908036ce428c0018080025f00901c808a0800377011f80809ab6618400325845d80078080f463000458825c6e4540003c095df13000018803e080035b169f0480460bd24000ae38e5e4009618d9980012080507700516c80324be53001ba080015d00ba24837408079c90001fc805e020118000c08002e70a60808044,
  0x2f87c000c080048b1137bc804808f6cc00dc070ac40002089206f000088807c0800ffb0077a0802a08003371d34cc80080800611010f4c801e080269b0050c08090aaf26001d808008415aacb0804e080028706159c803e080230b0041a882d608016bd0051a482801a0004003c08005c90b8ca480300803dc10006b4802a080019132e38080ae080044900597c80084e25340006080065b087e7880720801079031e4480341aa95400ea080349d00907880380adca8004008075a1017e6880140801d9f00079080409d9290000647d30c00b0948cc4003a0822c5b0009f080fc0ba8b8008c080222b04c420805e6ded8c004a080044f00349080ee0800bf5004614828a0801f91000820803a08005f3243bc4804208b616d0000188030081d2c1000468816e45b99401c808000dfc0d8cc80142cfaf4001c07d12400240976bf100000c804a080f475000f2080600eb5200022080019904d6c48114,
  0x8010f3001388801806b7b800e407a0f0002808003e502988080600800c5f062dc08158081d3410006d0801e0faa9c002a08daecd000080803a082fe69000054801e15543000442b121800221a169c00380804159009fc48018080243d11ad5480900800aa900dde48024917cb4007c0bf9340014078c04001845c2a40052080028d20aa6881b20804d8300085482080800b2d02a63c803802275c03be4bc1f8004e080067f04950c802c092166700002c800a08009d94b25e0800608064f7011454805a08000430367e0804e3a268401da019bf000440801e8f0174f88004083231500030080681617b0001e08008e9148694801e14e828001e08018d10065ec80160803119000a50800e08c02c001e34acf8000622667c00b8855cfc01200779f4020a172728008c0802f510164f080420f922c0004080350900372c801808020b105c4e4808c,
  0x109d1c003e0801e2b033d7080100800137015450800e080071f055c4c803c0800fe900317c803c080092b004f84801c02e92c003c0801525001434801e080f23300055880240800bdd103230801a0800a4900356c802e080048b078f00813408002770211e8864c0801c2d03a20080260807aa5000914800a08016bd0026a08020026020000acd9614004a088ba41000038800408086e90001b08092579854003c1d7f94000696a7a8004608001910251ac800e0800e21223de0800a080c12b000774804e082df8f000330804e0810df50040ec817608000654fd7c88046283c2c00122c70a8002602cbdc001e16cab0000a0814f470014dc802a06e3b8005c07e9d00042080314b086f24808a0800b8d003b4880ac08005bf00b9a082be025bb4001a08008e104fe5080160cb46c0002080022d01ff0080960800db70017e4808e08006dfa215a881860871bc01e63a47600066082875700009c8026,
  0x2d84c024824043401cc08030fb067cec805c0f3f340036080081501c5c8801008274f900043880306dcae8002a0800095080b7480b40801d3f04d1fc820c0234d4001c0801bc5012eac81b006f9540006083af990002d0800807e620001066390000080815a910017b08100080004306efd08002d2bb1c0142091f65300004880440808e79000460801c080be5d0004988002080199902e1e480180809b6300c49c80d80bfa7c00c601d5b803a2082a68b0005e480400859a7d00006c8350080077901d7f4801c03b34c00020e9818005208011c50015fc80020801a1100ea708010110850000e0801d9500082c80101f0b6c006608ffdbd00001880201c3e58005e0800557010df4804a08060bb001a08804813335800580800685a49f28806c08005db3a926080cc080037700d068803008011050293b88038080202900d208803c0801ba701e34081080809b9f0026b0823201c89c0030,
  0x80637101f9a0803c08006bb0db03880220803565070d94801207b3c00044080f4af004da8802808004450804a8800827db680028080084104cae8801a080102b002ad48028080157d06e304803808548c50002bc80ac08001c9035bd48080080026b71ed3c802208001df01b888800603fda4001808040b7000e1c808a08071cb005ec8800810010800ea0bb85c0082ad67c0003c080d495005778800e02a6c4003408007eb002b5c80a8081040b000bac803c0612cc00063bb2f000da08c60c012c78c26c02620800265005ee081d608010a500263c80420800abd076190800a080e68300066c800e0800463193f408076081ca0b0000b480e469dfbc028ac10e88001e080052f067ae4802a03e69800040800049080010f0ff0610014c9ac780058025488001e080062f10d55c801e08000710800281024e71004208002b30cd8cc8038072d9c005e0cc5a000500c1f400070340da00036,
  0x25632800a838c13800d6080098f351b1c8026080327b008f6080160803e23005a6c8042147990003c3233b8004ed776cc000c71a0fc0014080686900e6b4802a0857c110000988042080c487003cec804c27ab6c003008000ad96e34c80660800b5d01bc00804403906804240c84f0033c080bc4500052880140800115080025f0298110016231d440098153fd4005e93bf88000c081f16f0005a0800c080052920158880020895a9100007480420698c0007c1284d8000855ce58001220e054002a08015410622408066080397906259481140800be90414c4803a090884700001880148710300024091498001208655a500016480c40801a3500903c800c080018502d38480d4c4b32c002e10004c700a620806e0977ec00ea08005b336f2f08714b1ce78000a0811225000174800e09d409700000880408600e80012c5826c000c06d7ac009e,
  0x800509005df8807208560cb0001fc80dcb2c49400f89bcbac0030d44e54001e054820000c0800407018538802808006fd490548802c01c120001225b61c000608008290b12508082080b7130040d48018080083f00780c8002082027b0003b8804c0805aa90018608014067868002808193bd0017e88096132c0c007a0d81e8006008008c30038a8821454222000363f5cf4003608007eb0c1a8880660800ab501154481ce01abe000982d5a70002e0822ef500012c8044080006108000b51a168d00b408053b90038b4801607d02800200800329006e1880ac080571f002ca0806c0557e800260a8afc005ebdd5c000240800101080020b0352c900140809299000410810e08014cb02b2dc8246080e2ff0006c8822e0a82b401f20809f2f000e6880b408a5b750000808036080b7f50004cc800a08000bf05c70080241ce3a80006080024b549c9c8006080151101b4e0801e01efb4003e,
  0xc2af0002408011a101dda8802a080a187000fe4802408025d905b6ec805608000b3080077301a081002e080015b92fe14801e085c357000168803008bdb5100001880a20800617875dfc805c647b2400ac08079730048cc806c1ed0740002080064d17943880a809a8b800600800c9d19ce08803c0800313080043f0125b100420815911000bec8076080049365f3a081fe074e2c03ae0801613000fa8801a080002f05c1d4800a062ac0009e08057130018d4802e4718b80038080083f22dd2880b826788800320897a2900001c805832fc34008c0320cc013e080004f08006a104876100484ae870002a085c0db0000348088080007108000bf45414d001e07deb000203a29d0000c09f726d00000880a60819d9b00120c80180801a4d001044805008001c1042b3c802408003ad68ce3c8022081af7b00009080c8080067f7e65e085500e54400036adac84002a0802fb3034080800e04af3c000a065bb00018080007fb90e20808c,
  0x82a22d00069480cc6bec9401008e034400ae0804511000a68807a2a67ac000a0801dd706daa0807e267b04003c06d7f400020800b3f002df8804e080088300a8d48124080286700ed5482ae080028100b8b881140b4c40001c080b08d0034c8800c3c0db00056080860900058c82a605dc5800de1834f4002a42915800128adfcc0034635f7c00120804a390009d8800209c80c003c0801e49004b04804c15021c00060565380042080048b130074803c08001c108003b902b765000222bf6800340802c810029108054080020b0339d882d208019fd038e648030108ecc03de08dc88001e138a0c00280800c8900444c805a3c2808000e13a684004c0802f5700108c804a0818a5d0001c0801008010730038a0801e0801ec101fe9c80780540e4000645fbe8006008002a5072fd8803c783b100054080e7dd003978800802f9780034,
  0x800c95504d448018080036d0052ec802c14e1fc0112033e4000080807ced000370805402a388004205206c00480800463a2fc1c8048c099bc005e0800d6902b0c8801809425e5000018809805e11800640800503dad78080380de530001690ad34001a086c82f0000d0805a05f87c02700801241318b2482460800d5502c3f0801c083628003c0e622000020ca24c900000480420239d80052081f59b000e04805a0835ca7000600802a080357d002d0c800676c320006c294018004208485ab00009c81d008017d5012be4827c0800e6b00188c8004080b659006174801e080c34900040880020800f0700e2548076080b3c50036188002023f3c00400800bb70083348018080d261000114803608027c50e79d880060b89a4003e26a9d000820b6ea4009603912000480800dfd00501080420804dc900af74802a080143b0027d8800e08142e1000a7c803a0800bf50157c88146,
  0x80116f00a600802408001fd5d0d488078080048b0a6eb880420802285001b34809c080358f00bcfc80040801d7b007344800846013c003c129a84001e080affd005ec0814222395c00a82fac0c015c08024170025bc84ce0801357014d48800c264600006205783c004e097f60001808024f704a210804cb3a258005c02c06000b2080013302580c8068088cadf0000ec81840800af300830480084ad04c00402918ac00500cb17c002404ad2c015608000f12b96c08012080944f000bb4800408043f901de8c80060800293075c4880180800e6b0136088026080191b041b0481ba01b7c800920800d3d51b8e48004473d9c005c16237c015a1ae50002c40e22a800600baaf80024a2f21000803f3a10006068809000540803c430014488172332f7c004808002e329cc64800299f7d00066b7838c00be0943cef000018816e,
  0x801073002f4c8038074ccc00be87a428006608011e7001cd480542f4d2c00ae0805803005bc88006413e5c005037a11c001219cb58003a080049d004c2c803e084480f000088819c08011d702b9b0803623d6b400140802e3700130c802e08002332db820833c3a4718002408a0a95000060800e34ecc4003002d0dc00785af06400467482180108080023b4137d88194a5e9300048ccb3200018084e5f9000070828615327c00b4080dde900396c80620800185539428800408001c1095670805008029d5000cb0805abfa304003090e69c000408018a7000b4c8026080db850001d88030080ad3f0001b8801e080259f00256c801c080003d080008b330bf500c2394070011e498c3c02e8831204004408007eb00391c80ac080004908001af1e420d00de501b8800362af0b400a2183198002c08004275cea60800604991c00121a20d00018,
  0x818c9d0014948066080b467000168809e080fff100173c848c0481540318233054005801c83c007e334db800060801279005d9c804e05bb00000608021b300de3c800e080009703a2f88024080263f004cd08022acc0bc00240800b570017c4802008077f9012b2480280f2f9400840814ec700216c804402902c00b208003357e16808002080003560e26c800a5d2988001e5da2b4006608005cf0361208020019760001209668c003452f02c008a080092b03f180800208146030012c4801c166b0c00da04cf90008e080089b0c897c80de620ce801dc080008306b30082b00958e002180806037017690804c8882b800123ea0cc000e0802a830119d8803a080148d02a0e4802608016cf022f58801808000ad017288808408001b708005990194e100ba0800115020b0c800c08045f5002f84803408002811756d480bc037b340034080183701d2bc80800800bc3001ba48064,
  0xc47ee0003c080392f00ac3880180cf948000c0b90a0002c08012cd088fa8800418f780006e03718400340804a7d0022ec8012080010d021f78803608001cdbb590c80120806887001c9880720807eb90012e48026080138b010e58803a0801aab0c28bc800224dde0007004e600007e08d594700003c803025176c000c3879e4001208006791dcb9880142fec40004229617c001004fa4c0072081e833000198804a0804d59017bb480822800003756e608156026b740014080026500a58c812415b34c03ea0803445000ab08168080033d0056a081d008fe359000040801615255c001208005653762f08020084e631000050803a711f0c004a5bd57800820800aab00c924803808118ed000de4805470f66c000c27050c00061ff478000ca588d0002a08d2f89000044800408202c00d80ddc9400360811eed0001388020081e8b3001298803a,
  0x8008bd002c1c8038091b03f000034808a0f58b8007e0800aab00d99c809009c43400120b7908001659c46c00062f6d00000e08000c508001510bf2dd001c083db2900012c80c003576c002606d7e0001602e83c006c085b5190001a4800e08024df00efc0802e08ce34d00003c80de0800e573f6fa8858a041ec4012a04644001c8080035f08005ad004e9100b42886180024080006d08002a507170100500942a00018025f70001001bd50006808000a79ec2c0800498db88002a0c149400260dd0d800062d003400600804393000c948034080011b1bf98480080313e400360516c8000a0816c0f0002c4801e080da5d002178801801ab9800200800cf1079568800c080130700919080f60805c6f003d0c80a208000bf08001190208a1009648a1d4055208002efd1a9d082fa26b0b4000a0ddb980012080103d0039fc8012084d1370003c080020800c9500295c808e,
  0x631f0002a0839e0f00055c802a08007795854d8801e79d19400460809b6f0002408056080e9e7000104805402faf4007831c094001c080101f0055bc801e08024af00a9f880ec057c70002838b560009008001670ad94080a82b9ad000b4191388020c215090009c08040f7000b18806c08008f9025d608258080004306aff0802e08008a5014cc4801a23d16000180724d0003a10001070f33e480cebb54a000100800355525840807e0800035ad14d4805a453f30006808021b300be40800408000895fffe8802c0801da500d0608016080cce900105c80420803749009e70803608cc3400240802af1002bd4802c080014b9df63c801208043e7053d80800a080a97f000d74812c09b0340020080095501e2d4873008000970e12ac803210ab10003c0811173001f48802e080d427000474802608000e301ea70802e0b78940006b03ad8003e080013dcfa91c807e0805cbd00ea50800a,
  0x3c779c006c1adab4001e0853eeb00026880462938d400d2080179508c2688018019c6800a8080006b0543a880a8079a88003c0831159000150811c0847f690001d8838e08005b32f3b7481dc0523f40006aa4118003a0801f85135954801208001993766808050080283f000be0801e080217d01f8c4802a080ab0d00031080b210c76402c632e7e000182bf27000240801ba7000f28802a11c8c4003a03c9600032b90fb400220802f2901d4d88044d52cb000306d14b0001c0b1a98003c08000e308000fb394321003e080010d01b65c80766230e8000c0394e0000c0807c8100e50880144230e0002e8928240066275628005a080089f05bb6c825208014d50aa16083d808000f102313080fe51d4bc021c04087c00100801a050029ac8006082499700051080081f9180001204a894005e0239a000262a47740012,
  0x4eb84c00183fa934000a042d50001eb8dd9c0032085b97b000250800a08010a501925480240afd7c001e31d3b800203962c8001208121db00275c800abda440001e080026501b8f4800ca0f9ec00d408000e326c3e480100800da30bbac480360800bfb18e568803215da3c004c0e4c9c006858d6ec003a08010bb01123880f2080072705b47483540814441000d3c827608007c308810080280814263000cf080b4043068001808066f500127880420803e810072e480360802eeb00685880d40800035173180805e2ab8d401be08170630002a8804e0392540054a9ab9c00101cd4cc002005ab2c0016080268100d4b8801e080cf6100237c801208000bf0173b88054783c90005a061be40026082d92f0004f0806408009f7010878802a08032630288b48038080017f009ac4804608000ad015888809808f1f8001c080184302eef0804801e0600152,
  0x806caf0103f4804e0802b27000578807008000c508002a1014cb9000c703620002415808800680801b2f001808804008017d5004ba8800c08000c103edf08030673e9000242e9cc8000808000e325a40880f608011ab0019ac81d83bda4400f02c52540404085f61100005c804005861400380241dc00e808006bb08217c800c081ba510001bc800808000950800641041d35008e4bcbd0003cc08dd8009e08006850096648018099d640012713cf800821e824400a205c6a000b00f9c40000402ec08000e08d8cc002e080395b00054080388734d000669d049c001602e6980030091d12500001882720800665477d64807e0800c6d1502d882b80800ef90ad18882fa0f136c003c0801a2f022f3480a008437f30001748032080534700c2a8800a27246c001e0800647008718801e0335ac0006080004f08130080a208016eb1a36dc802a080b947003df8801a,
  0x80d6e1003384805a105210000e046354006c080161300427c803c01f43c004608006790fd818805c4d85e000dc08071fb000918803e02d0a400f6084e55300014080300c9020000a0800b150402fc800e029b10000c155408003a584484001e091e4801fe0801cb504a604860c0800a3114e95c806208003b900d5108018096658b000020802ad12a3c0010055b54001238d2e8000e18af34001659bb00003803f9d000224d034c0018080931100582c80b0080091d002f9c805e072c000020080033b0a99c0801808008e12cce90801209353c00060807f6d001160806a0819c5b0010ec8032080c635004a98803001ed58005a466b2c00280801f4900c30c805c0802a6b000544801801f2a400d8080052f007f7c81801af87c02e808000a3080034704b5a501ae080008b08002231fb601000899011001120800af12583cc809208000df080017f021959011a,
  0x450650003c08054a9008f48803008033d30005a8802e080d03d0008f4804208000a3080024b0b2ae900360800c9d08a9848038026a34004eb378200010080136911e2008038080008b08000ad01991100460803275000834803e080082701cc488222080158f00c33485020800313025bc0808c0800dab2431288084888c20004c0826095000a08803c08013870015f0801a1cb2d4000a1fe2b8002408001370d458080de501bf4004811ce2c00240279fc000c2cdb940006062838001a3faf1c001c080c293001b3c801a38766800c49ce6a0005608000710a927c803c1626dc00700815c0d00110480320808735000f58801608003a100e00480420801609041e38802c18f8f0019e080137b0102ec86ba0800fa12b5980801c03ce5800484b1f68000c0803c290159608006080d957000234800254c130001608000b5248dcc80a8080836f0053ac803c08001af008a0c80620800b651373f8800a,
  0x80137b20bc208014080766f008de8807e12f94400162d5b500020bc0770003a092653500000c801404ccf400520802e5703e7908044191b880012061b3400180bd9bc02d42673cc01bc0801d5d01a9f48006081b1790020b8801a080ce990011cc801e08045530151e88028080486d02be1880cc0800049080006b07203101226b618c00220f26b8004e1327d4001808002390092948006080163d03219083380800029080003d1e9f21003608012fd0037c4800685283800062063540030080643902615c80900f542c003444679c002486e32c0012080178004802d7080026890bb4035e113cd0002008139f10001d080780d1bc00016094c38100000c810a08003cb00fa0080280baf90005c0e664800163c195c005a040008008008002ef008948800a0803fcd00042c8096048d380024cf6030000e020e9c0012,
  0x800593018de4801c02c724005a080014b08005290119d1001802cd000020021f40000a0801433000b9480560800599008c008076b59a34000e83b5b8000a080139f2f46b481385796540146080016103ee188414080041b00aac08018080336b00cc50802a080001d08f854803001affc004008023b10162b48002551948001c0236a000080630b003520879fd90000b4806207991800340387c0003608001af055be4808a080222b00a440809208007cf00a9f4808e180000508000899c7681000c08028d5001b78800603501c0042080016103bce8806c8d6900004808cbbdb00003080500bfa7000c407ba98002c09307d5000010803a080015101248c81dc70e35c00340870b4003ed60160002a1a864c00240903440012ce4ca0013c08007cd008d48803c193950004208020b9048f6c801e1b4d10027808ceac100008082380805a5b02d6908018,
  0xe9c8000488d9970000a17f964001a080009d29db78801c1177b00002082f91700006481b00ac84c01b0c771640022081bb59001728803e08138a7001f04805a022538000a08020630ac6d480aa080a529003f70806408012710053e8800c0867bcd0001508030152070003608032ad033c24806002718c006c05d9fc00361cb72000301a96400018082306b000450800e08005cb01a884801008006c50045e4806e082cccb00008880220800aab0886a48024127eb40074060ff40028080092f09cfcc80a8080067f4b8c048018083268d00015c8006028548000e0806e400280c582c019201f2a80224156b9001860804c8d035ddc814a08001e70105b0815c08031ed003cc8801e0800e6b00760c803a080a13500019880060883861000024804e08aff15000060800c0801931074bc8805408014b7000f60800c1407a8000206ee0c018408006cd00d3a4c050,
  0x1d49c00440801c7301a5848028080bb6d0008c480080803c290038cc803a0800f070e1750800208000493068bc807029c88c002003f3740010080e1bf00119480660800d2d02de40801e0800089082ac4801e685de8005a0839c4100006c818257b9500064042648024808121b10001a8802a182fbc0024080c19700044c80040805e8500026480245aa974000c080051b0463448024080260f00c57c811c686d1c01c0074cac0186ce3ad802d20800f4f002eac801208085f900dde0803008015430593008024082feaf000068800a0805035002f048054396384009008031a903ed9c80560802753005770827c08057d30053f8807e25caec001806466400040358ec004831e804003608c6e330000188036080247900225c803608009070026108020080244d0008b080240806fa300a4d880640800049102660803608e1d8700006c804e080064d06bdd8807e0808335000234801a3272680594,
  0x888f7b0000b480664a55300012080011508006a100d05d002a08000b5018fa880a808172b70003488020080015103d318808808013df02a888806008000d3080041b0171490006080052f1c974c802c0946a3700002c803c0800097080069d02fbdd00580800ceb0d99bc80144603dc00a2080003b08000c1944901027a08002f500ab3c80cc082bde90007a4800208024a1002fb08018109840000a01a90400f62ff7c001440be78802040801a87029970820c080e681005d88805a08000fb080015d08a4350016100003b3adfb880140800a7b00c530804808001c18d7a0080300800a8b14dca080be080007103bc7c80022bcde0001608a74400060801633003b88804e0f2484007e093f9810000308018080c7e10044a0801a0649540060300c140018180454009a08000c70134b8821809e184300000880cc0800dd3032e0083ae02420c02e8d2b2cc00be0b16a8000e1132f40016080003b047310801e75cd4400200801aad02ccd48034,
  0x8000610800259033a69000203a03c0006a0e838002e059eec006c0804963016f5c806667f938000e6243f400a603c0c0001208002231a1ffc810208057050061f8801808cdaf9000018809e06b95c003abbff0800b408016251acd90802c0219b800040804253001d70803831d780003639acdc00100800e8f3712bc801e5b7ad8004e080020b093a74801440cb4c004608005cf007488802a0c46ec01040800d79001064803a08064f1009e28803c0800599003120806e08020a1043c54809408007db00ee5c80120820f690001f8805401e6f0001248786c00e60adde005b2080035900d5a481800b9084000c08961ed00002c800408000d301d3f4802a080aa6b0066a880120802a6b002d24802008039290019b480540800c3100c3048046080002b1e8a9080062437a400326eac8000580802da9002af080720800ce500e3c480088b7e64003a080044f0a4bf88066,
  0x8005cf0050648096080002f080004305a2d1004eb5b8c4016e080560b01234880380846a890001b88016bfe734003c01c824000246cd2000180a6790001040a130003008cdf5700003080560800ddb0c832c80220800b15002640800201b2cc007c07d964001a08079070001f083060803121001624807c0807bfd00162c8032080260f001bb8821c0800251055210838e08007d3014de48030080068300fbf4803c087c9c100003c80c20801867000f88801e0597dc002408011fb000cbc803c43655c00220f2dd8006c090d2000120800427004efc80120800d2130eef8802a0812805001644809ec10bc8000a080f0d300072c803c08004e10fce1c801e080894d00024080ba8c99c40018080753d001134829004082c010c0804d65010e248032c1858000300c652000964df1ac01620818247000250802e078b7c0102073ad0029006431000e41223680058,
  0x8002a1005e088018083d7ef0003a8800208002f9007d3c805408020110117ac8028366cb4000603b880000204f3cc000c10a45c000a0800d8100111080380800095070ee0801e080655701ac0c80460802cff000618802c0f374000402c67c0005608016f9001c54848c17ebdc040815485c000408256ab000aa4800e0471c8002841dfa800200d6268002202f58c02361a4398000a08277c10000b4803208427870000508040080006114445080120801ec7000bc480064b2ca00038080028d1046b0800408f988005408015250231c080260800d3f00f67c803a080a9bb001200800e08016251ef93480be08010a30c5808800c0377100032c0485c0012082a119000058802e085691b0000e4804a08083d5009fc88066109094009c6a41a40444030c94035e8878b00072081c60f00020480020802047029e788018cdadb800180800ae701b2f88016,
  0x38990009a080016f015fb4801a08003133b62b880060802921000dcc80040800ac16a815c804a080279d002960800608678c00040811abf000d2c802008248cf00007c80120826c9300018880280810523001938801445c230014a0800dcd09ce54805808080a5006cfc8008080002f08e42480243ed90400720d74d000220801051002214837a08069890004b883b208030a900116480500ccbd40004080817f00044480805708b40124082a96b000054802608021490006b8800a08004c7058ee4801208162a30021608020080399b00532080120fcf7c000a08a198000608001eb02112c801408007e100a7fc801e080089f043d3880286886f80024080010d372c60800808c07cd00007080f408000bf04d1d880c84a636804cc1c764000200da380003408044ad00cc7880620800407015494801c0803f0d003084800c1fc02c0236080da71003fc880dc0804c330202e080b408005951c1778805a08041ef04458c8006,
  0x39064008212b4d8000e22349c003408018b30011f4801a0800f590a56e0808e1c00ec04c408088fd0002b480067f8a90004205ab9c007c12ae9c002a01a5e0001ed54c74003c0822cd30000b48050080092f01be548028080073762cd0c8180100002baccc8c81ac080654b004c3480a60800755010ed8800c080001f080003522dd01001e0800445a631dc801e08005fb0125e880180803991000f18800e08004b12425e48006b8d690000a0953a4f000024800e080352d0164008018064cf00066080116300d0f480a60358680168861258020a08005117a6b8c80380915a400060856cb90000f880760801cb700096c8120080017f061b0c8648023c4c001804170c00200974a400060528a0000a08004bd0183e4800808030a30031fc809084f7ac001e080735b000260801c8d4758000e08002a1080060700ac550030081a8a3000574801c082d79f000384801e03dba80044,
  0x800a3900fb1880940809809000cf0800e0800c310012a480060800db700bc38804211e13c002208003f1008f40803c29f9b8002c08dcf1b00001080c608230cf0002bc805e02fb68004a0800059080061f06e02d0042851930003c0803bd1005518803a0364140050030ddc004809e3b4003a0800d87311e80804e0800101189cb48192080016f05664081860805f47000a44829a080008b154080803208140650004fc81780800f2500348c8114a135ec0002084f1d500020080b418c868007e1eebcc000c080236b059bb4800408236d500006c80260dc99000246ec978000c2b9b700018080cf79003aa0805408030590016888036080289f0012148006053080000a08008c3003f54800607362000500803c8503a7c0807c08018c11b9498803e8d1b5c016802c59c01f631b7500020080028308004cd00ee31005402a458002a080205f000ab480700800f47245c7c80d20801d09000b10801a,
  0x4333000a20803d1f0010f480120809ef5002f3880420800a850e62fc803c23da5400103b40fc00960803e65015cc0803c080303b084be880321e0424012402444400208ffe6400a8080ef450022fc803408005d1016df4806e0383080198262dc802266a7f7c004e10725000a20800c117699ec8006080178d019fe08078142c5001680800d0f0017a08156309e04005009c16c001808acc8500004c804c081143d000d5c80f001bef4012c0800ab503da7c801e0902b8003e71795c00280cf0cc001408053f500982c801201b580005ec5024400080803b210014d4808a0e3da000542d180800361aab14002a080ab8900bd3881cc080044f1d9ca0800c02c7d800662646cc002c083943300004c801808003f5009fdc8052787dd001b20808c4700061c8316080033d08003e501560100720b367c002608004bd050870803c,
  0x82bff3000058802a069304002e02a37800260b486c002408014b1002804807806e63c01da38792000347ad078019a080146f100e8c839001a044000a146bb00014509248002e0802051000b64801e0e757000cc0817cb3001638804205f8440018080009782e5f48012080260f02ca608020466060010208010e7004c7c80120800e590062188046080f06700018c807208046270015d8806e26af2c005245838802300800d130049b8813e0817ec30004648016082a400078080096b4701f0800e08003770065fc805208008c3002490800801c880000a1f4bd4007402db44004008009a900bf6485704d619c003208489bb00014080363e28ec00042cbbe4001a2f59a80004080265302df30800e0b43c4000c10fdbc000a0d6c080062080061140a8fc806a3dc770003208039790008cc822608007d33d698080c8,
  0x800f53028cf8805008001e780d9c8804e85d1ec0006080064163d550801c080089fb7cc4880060801ca316647c809c08d7ad100002480260820a2900026882400803e0f001048820e099e75700000c80da863db8009c08045130247408006036dac001c08020fb004c14801e0b0dc0000201f72400180800049056e6c80520d2ca8007242d7ac000808003c7004924800606e2b8006403ae6000360839abb0000e4820a0a0920001a0800b0311cd1c80340bc1b4001208001df0668a0800208281e100034c801005943c007e08010fd0176408018080038b0279f0821604317c0318a2377400f6080a4c50007f8802a081427f00015c800c0800a3d00237c800e0801c27002ec0801e0803847000734816c091a37900002480560807c490008008018d0d150001203e8dc00300643cc00361ea6a00010036e40003808015490ff6108012080340100136480a608011ef066de0802c,
  0x8004d502c478801408007c9005b10804603351c00f608040b1036498801e0801003185e5c800e56c0e0003c403bf80018080228500a6d8802408007eb004c30800408029750d0758801e063fcc003c03fe7c000e080134f00c958801e08006070108dc8042b8c3a80006263c8c000a080093501fb1880aa0807efb000a1c81bc08516c0048bc749c020208013071c3d588072080e29d0000fc803808004c7774fbc81e6031cb803cc0806809000560801601cac4005a2f8e0000600d6ec000180800fa3001a7080120e85fc000c08000c502eb548030080015b70fadc805609def80016d942d400264e79700046081ad890000e4800ecce15800a00802c170013f88074080df5b000b808036022ffc005a08032290066a080880809ba1008af08290080009711ef10804208002a10758b4800a023b68003c080004f0800115124da1003c0804f3f0218b88126080050b407b2c8042,
  0x80658d00059080180800185010ca0808251c684002a0efda8001e0806a8700a62c8020087b75d00012480160e1f60001804e030000c084558003c08000c702d5a08282080adc300024c81dc0800409008864802e0e8c6800420800dbd00396c803c080202900830480020800b150093b88030733d18004808b1ec300003880064150e4009a0806b2700721883e00811b6f0004788006080123103de8c8066080004f08004ff055341000640ba1c002a0800167224f2080040816abd0005b8805405c13000320a766c001008133c700027c805a09e943d0000188030bdfeb8000208003470800443005c5500040669e4004a2a91e8001e0c689c0058080011502cfc4803e0802051039970802e080015d010a4c801e08008db00e4a8806008167f9000108809c983a00012e100006b1ccf848232080003b16d34082840802e8502946881ea0f6a5c018007020c003208000530800059046701000c185a580028,
  0x801723003b6880ae0801619022304815a0f148800d8080042515349880442b3210002408001af6bbd7880061ae654006c082892d0003dc80221c18e00032106fac002a0815680028ce91a8002408015cd031fb0805a080023b00e22c8032186938005a3174dc00480811cb9001b5c804208072fd00cd70807e03422c015405becc0068185a14049c080139300123c800c08004077d7d148018081088b00410480303315b400800801b9d018fec801811cb94001e01ea10001e080153d003adc8072098e70000c0802ac5001ce880161ebdcc00d80283a4000208000e901934880ca081b7ed001e548078078b3401f428039c0138104534017a050b28001608003cb005ed4802c2fe114006a08002cf016fb0817008142330004d082a602e70c00ee08c4993000048807491a600001c0bd1680030132018002c,
  0xe7d6800c8080cd1f007d3880b2080031300594c80680bdc4c004c21bc7c002008001f3080027701961d002e0a8d80001405ad18002a080137b07dec48018034604002802334c00067a17c8008038cfd80078080676f009d78800a08015651c2144800c03d02c007a03f0b800a2265bf4018a1625d0022208006fd003894814a0800e2f0078188090080bc5d00079881da1544f40002082197d0001608060086c7f30000a0803608041f300040c801e09e75801a408114eb00319081b40800c0703acc880080811e6f0021c880540800dd30fbe70802808990790000c0801e08035c300057c803208021c10026e0801c08001cd18dff8804a394abc00240800139070d8c80360803d6f05fa20804213a204007816420c0018057844002e080058f0277e0817a080006502721c83c6cba4200030070a40002a0825e9b0000cc806002709c019e02d9f0008c,
  0x80010d0d635880e4293f80011e05462400bc083dce50000d480ee08a1b0001e080799100b96481e008061910050dc805a73014000020ced7c0010020cac00140809103000964802a2c0420004008001f7b1186080262a2c74004e083226d0003e8814808c61490000188216080a301000c0c81103c12140006080564d00d1b080180800f430134608018080325d00895081e403271800a80a1b08028a0c5c9c001258d060015a0800c5b5df2ac802c66287c0016080179500d63880480efe68003007e3d8008602535400360812b7b002600806408022630388f8802c657e20008a02768c001eaf31b00082023eec00260809737007cc0800c412af8008401c060002e04f764035c084bdf3000164805e080d6d90001b0803c0800ad9006f48806cb388000048080015d010a70805a059a54004408002bd9836cc835e,
  0x6237000189fd6e0000c0801db7008ef880120887a9d0000548002080079f02972080e802709000080802f4b010900801e01bfbc0054083b3770002d48004081937900183c8024080d50b000204808c52e3dc01ea0800c4100e82080c6080059508007ed003bad00b414334c00086a947400660800517008e70817e2e57a402520801763009d50801a0800d690395a4803c37fbbc008208007cd04f44081020ab3cc00020803ee7007b88806008000890255f8801c02b2c00162466d7c00620803119025aa880b20814f950036fc80320800161036b3080de7c449400f076da2c007808002810089bc800c02abe400067bbe40000c080132d064d488004080a4f3000c608044a37cd8000c5e3a0000180822f03000e3080040837b2b0001f8800201ecc400960800fd301292880be083c53b00006c807402137c01a8080005908c16c80360802ba9021e88801ad37a04007e,
  0xcab8d3000004806c36859402a61e13b800de08005f3776884800ab2a4a8006c0bd5a0004a3f2d44001c083cccd00012c8018080028300a734804a6fda5000a2080db25003b9c817e264a5000840800607005b98806208005090123748006083262f000088807c08035ef0024c0800605d924000e0813d510004588046331c44008414351400fe08005bf013048807e108bfc009a08008bf002808811a08006a186c70c812008012b50d24bc816208019db20d7e0805008003fb0c5480807608001cf032fdc800e01a818009c0800bcb05bcc080b20e56bc0126080c4f700015081b60801fb500099c805c393314002a0a96b8005408009c700ad5080060801343081c1c80280afd4c001a0804c8d0015e0802a080fd97000de48006080040924a8808138833fb0001608320ad00006c8050080043f108454800a0801db300105080380803fbf002fc0827c01f148021005cd9800ac,
  0x54683400d408099c7001cf4802e08001c110ec00803c0807be90083e880180818b350002b880420800e9504416c80201a73a4038e08009ad039dc8805ccc8840007009486000320ccb4bb000004803a24c73800300809d61002d78804e0800de5018234802c65aadc00e2086caf1000030812c080546b0022f8802a08005ab0440ac804806b55c00325045f0000c080232f00dd38801c42f600010a463f4c011208001f301207880140bf32000c605ed6c003408033eb000ffc80b0cf1d8c01720801e710209288272080184921cf7c809408007cd002cdc80780801d4103de9c80a8080009d3346a4801204597800020845c3500044c805a08010870305c0803c0800a9f00c418800c851570002aa750ac000a08020ab000828801808b93ff000018810808002590748f88008080ac45001bf880d6081032b0002c480440e9c840060b4479c01785c78c401280829d23000794800c,
  0x7d44800660f7314000e2e079000764ff35c00660801b9100109880ce0440fc0120c8f36c012408001f3669b1c857203c5b0001c24b8f800c610cc1401020d453800209b0708000408012bf223500801e0802e1f03a5248038098846b00001480187772540036025ac800c0080017519f4d8801c0a4a000014080064179758880d2080015100f28c80062534a8004608003fd006114800e0800059046b8080420808d290048f4800a300e8800720801bc5008094806002271c005608021af0e832880120808e7500ab74800a08022e1025fe080cc09894e5000018810206ef6401a6aa835801b604298c043808eaa5d000014801621e25000022775ac001c081436900156c807a080112d0482c080640802fed001998801e0785f4004e083349700012080120398640018080030504113c8008bd316c000608008db0196d08016,
  0x80534100ef1c802c0800fb5010e448070080004906faa4806e080006108004070287f9014408003fd024260814804e09000c807a3c000060dbaac006a0415e00090080007102124080541fe1c805840825aa500043080400804f87006750804a5d64b400d803b71c000407500c0006022db8003234ea3c000426337c001434802c00120800cb3003200805a08003df3c5d3480280800233385dc4805a080059501d3588080081f9e50002188034080098f0041a0801e080058f07371c808646fcb80040141cd800500805b010086f8800a02232c013a080107344f7b0881c4eed08002e046584001e0458a0001a01c4e4003a0808ad100c618802c080051108a8608046080076d2288ac802a082440003008000e95adfe080301c27800002873754002a0805f7b000ea880220800977003d74800e08027b30044388042386d4c003408000b3080025f053d550012,
  0x80028700e23480e8080ae05000f3c802a080366b01b498800821cc58007c1eafe0005051d34000400844701000240810808000c7080052703117104c40800aed002d98801c08145b7001ef08084157788003c08007370c4bf0804e0801e4f062a84808c0382fc001208003979f19b8802a50297c00282b7a3c0020080240b0033d480340801dc51533fc80c20807a57001ac8805a081e1370006ec806008027950046548096080801d004b888006087dd4900015481da403c1800460800d4f1e86f48018095fdc0048021e94004e0801f670549008234069d68031408089b900023081b631efec00220852c0004808007090038d08006080297500344480264db2b8003694a5e4002e28e4b0008c09d258000c08009fd01dce0803a11a414005008102df000394802e08007270181b080f0084acd50001b0800808009d91f2680803a081574f001be480140a993400e803c06c000c,
  0x8002930e0a7480120802bcd090e6080520800373096a1480fc0805761029d0c8314080055d637acc80b808001a502d93c8182057b48000c08160a900095080283bc88000021c1f5c001e0800fb328cdc080180800a810087d0801e0810be50000ec80100804a6b00231c80267370d8001008027c5002088800c080062f002850803c080079f14b338800e08064930008a4800a624078000e30c2b4001e0800e090c1b50815059e010009008516bf0000b0845a7ccac4003e203bc0004088ecc000240800305071e3880260801ae3016784805808011ef08c67c807884fbac001408011591faa2c811a080006d11b6d0813e080236300f44c801e080169312afe8804813bcc8001208068d101d894800a01e870009008018670083d080960800b5d16dfac80304656fc002404bf84000caa6d9c003608128a10004c8807e28977c004808006536d08848014cc50b4007e0aa28801fe,
  0x933dc00540807d8f00be0c811e100002508000491820410050080abc1003520800c083fdc90001588012375e74000c0800359080081500604501360817b850017a08038080003d080006ddbd79102a4081c23100010880568756a4001c0800a7f003984800e0802923008d588114080015b07cb8080160800655011274813a019ee0014e08004a9080055d00357d002a0801d950020d0801808034d3004140805008018df0104e0800605215c001c08008ef00c054801e38a1e00006080052f3424a480ba0802b13036420805c4472380318080dcdf0045b8804008b1e69000018801a01978c00420801e170af000801c08001b7057bb880500eeb5800c408007d307d9a0813e01e6fc01b80800a6300540480a0082b1d500066c8062230e1000a0080110b49d310804e3eefd400020851691000050809603992c0016a6db080032ac486c001008fc04001808004c708b8cc82be6d4658002c080247f001790806608167cf000bcc80f0,
  0x1fea8007837cdb8008c080007f080021d02dc11029e0803ae5005ebc81fa080139f0276a080305b28c0007008000f1241260800c0d1ef800140296e000242081380046037e840078065d0c0002c614480018080035f31f418804608004eb034374801a0800bb71f452880660c1b1c009cce1014020a08006171033d08232080096b00ea6c80120296580062d6677400160803d3301e618805c80ae20002808000a7020730800808040f9053fc080180427f000121a1bb4000a08244b7000228805008002ef08006fb00855900ac2b6fe0008a53778c01020800fa7002c88810e080dc61000b7c80de281cd0010aa3b364000c080015d0800191040f2500164d04480014034130004e076cdc004803fc440024089a59d00001c802a08011d7023c08807c490a10006008001b700d11081e07c5ab000fc08003e50a7b6881aa0802501003d148020,
  0x80fc9500130c800c08004c100da54805e08003e5090b7080420bd2ac007e030b10001808002cf03810080f602c13c001823a414004e07fcc800840801bc50b9340800876963000a00802c230007b080a20800d3d0b940c803c08026d503f63c803009fe4c008402e86c001a025198003a0807f63000ef48006080259f07a47880260819b9d000134815408007eb00a0a4830c08106550000fc827c0ad76c00a437cd9c0046080158f00d440800c08002ef60b118802c26821000183ab3e0001208a3f40004080617900744c80060f66a8005403f2400012080170f0070ec80020800d1f0011788006aff3ac0012033418000604a75c0046080127100903080680830e83000100801e04ed34007e0375b80054642820008208d88d1000024805002d65c0018080077906383c83160800277086220821c080051500532880320848d570000ec8016,
  0x1c438007e245c0c005a080079d39df28802a08006c54bb76480060800af38af83880220c46140020360a3400540810bbb000cc4805e08006d901deb0803202af1400060800107085600802801a7f0002a0fc5940020080181300162482a608032c90025d0830a01bd74003208014cb2d7b5880724257dc001e225ea8003c73cdc00006080008b025154800413562400021177a800760db9b4011408000c1080022d01ad0d0024ad607c0006080023b00f3c080180c6ff000da3ed9a4009c06ea4c002a0800223080025f0090b1000402e09800b4080009706cc60803c080682d0002e880260800e712b78248064081c35b001c44808a080010f01f2c080185863b000240800277009678803008ce33b00001880ea26e7dc00420dc3b0007e080261502889c82cc08007b5cd98bc826a8109f800d80801db7001358812c082e46b000220804208018f507acec800c,
  0x80160700107480020803feb0008c8803c08016eb02b580809a08074fb0048fc800e04e1d0024c080f017000cf88004080075103051080620ef2b4002e08092a10062108048080003b08001b12288a1009674f694005c03e1bc00240801139166d44800c0911a4004e479b0000100802e3f01b5a0801a0825efb000334802205230800e408011453dd3a080c00800a8b2072a080360222fc03de01987800c808007db007a48801e080b3810091f4809c08019ed12539c80ae08013bb0066388018080aa5d0024e883340800017080002b3d5c010080080025103d900800a0c1b9c000c08006fb00242480020801369001b108006078e2400b20800f0b001260801809ca5000503208d00096080033d007124802a110bd0003a155d540006036c30004203a35c004e0800815111bd080f8419380002aa50bb40184080014b080032900b1e5003cd6bec401620800755002d48813208038410146f4800e,
  0x258654006e1e3bd8001602f934001208022db0009d88030198c18008c0809eb300257080244bd798001004ae980054080016f08001a3011dc1005608038cf001edc80780800f4f00e074803a08000a3596b5081222af9c400900810979005374820808005c9473bec847608003f1265d30802e1ac4e400124e7710000c0307c8003208001cfba12c4802a033700005808001f7010d10802c08000b308dff8803a08059db000c3c8006070d88015026e098006808d0a6500008880180f6db800a802c768006408000892bfd408030080e027006c6080ec9dab2800f608a8cc00d208020ab09cab8807063cf780024619050000610107c0008b5dcfc00a2080e131000310804c5bbfa8000c3270c0001e08000ad080017b048d75001a4dff5000280800065080023923f401018c0800089080098501ca890114041dc003e03d7f000066080008920662c801c,
  0x9c0340016608033c106144c8030080766300e7cc80080813c910000c4804c08012fd0059ac80082a0c5c00483a5964001e06b110000608000c5013d4480123c9020002a0804ce1005294803408018b30048b48138345f84010a5de8a0016021fea0005610dfb4032ab0b160000408004d547d5b8803c080112d007aa0803008000ad9fee8080120a9d17b00000c80680800b570013fc803c09bb24026a11ef40010ca838b8005a08001b7014a5480b00800f1700954480880800347007a1c806e080003d0800295089559004622374c01225d95080030080328d000778807c0800469003f00800c03b958001e0800cb50783cc8012458988008c08000e50369108070084e3af000030801a0c704c001608009c70039f0809e08085a5009434801208007e100e5f085040b8cd8003a0800167080031300bf05002608021970047388022080089b003fcc802608029e3007b988076099ec4000c,
  0x4968b8028c111210000608e47c003c100025f1f0644801e080132d012930802c0267f8004008021e9012a08800e0800aab001c94801e080079f4c8c80801c080df0100520880369ccccc01980800347089424801a1c82f800780801d7b007bc880700d2708000e0db61c007e08bfbb1000050802204620c0434080035b017494805845f5640020080085317c03c80540801bd902743c807c05a2f40002104d7000360810283001d4481440917b400f40800a61186024803c0800b2302928c80fc0cea840090092a83d000024800e0805147001288800608026050045648046083bbe70001b08054080457d001b788008080ce4d002a58800c080fee9001a6080c00803367000b20806001e3200064034f0800122545ec024e092a2801f8084368006009c217b000008805e0e09dc016e080018d0669f0800c08012c11700e8804e080346900504c80c025dc1c01ee,
  0x2e2108001e5dfd7400aa020ee8004c08007cf02dd8080140e5aa80022024e7c0002071510002e080031d00855c803604c008007e080003ba156bc800e08543370003108010ae7770003601aed4006c0800f172d7434807ac92fd8008a027874001c080380b000744802c08029ed0490dc801208001b708004490124910024631298021c3412d003c0081980b00017081c87daf8000960ba3a4004c7caa2400b40800acf01ac34801808466ed0000e480120809ff5002a00800c0805fcf0002888024080044500f1e0802a06e52c004e080028700e5b08030080080f019650806008009490021f0806208000ef0c53fc80b4080060d003e0c802a141df0000a0bbe24001208000c1070cc8800c0800139036cc0801e08004cd00360c8008080686900645480780f3b3c003408014750dbdd480120936beb00001880da16e0a400b408016db0388c4800a0a87c80020,
  0x80084100b48880165baa5400a2035d48006e080116905d134803004f5c4003a3b5548001a20e7cc006a01da600030081059d00234080502c6a200016166a3400180804297010aac801e31b888014a083a7ab00032480c208021c7003ad08222082ffa7000074842c09b191f00001c8010415c7400e00800115ccb8cc803a08005cb029400808c0d5688001694a9ac008a805638001208001a355f1c4800604baf8009208163f1000a3c80120815f29000170800a243d74005c06967c0016d022e8000609be8b100000c80240801c8b00414c801a03d09001ec043c58000c09019d700004080040802ce9007068807e05cde4001e08028ed04f08080140842ae7000058801c08006830076e0802a085c74006c9ae15c00060db288003c08008214f5810800c080076d0065b880500800d8100a07880ac08572690002a085d80235700004,
  0xc181c0048081f13b00136c800408004074c8ffc8018081a1730006fc800c08001af00b214804208000c50425b8801401c43000044c0578027208012b900526c82ac208f0402922f93e801a0a66d08000c0802e85007d50800c08060370181e8802801a4a8003e0bbffc000437b1d4000608010af0179e8801a316f3c000c08065fb008fb4806402fcdc002a080fe9f000150810808077f30002408024062e980026080026b20b9b48012080123100516880160c4e54006275c538009015def8001830965800360da914002e0803c43002280804835f7f00048080136902eaa081f40803cdd000c388408026f7801c8626f38006c08105d9001f0080040802ab9066c1880063c46740032080095521b1b8802a08007db096cbc8034082049700081c803808125e7003ae480164c9b9000847292e800420803feb0059dc805408000a3d6215c801a,
  0xd0ae64002a04f628005204065c000869c31400168c04a8001408006f154ec208012028ec400d00805213013f44807e08000e517cca0802608001bb5b12648114601ccc006a08199af00130880420382d4000803cdb4000c10d254003a5f7ee8002c053c2000583acf500020080147104049080a0080c91100153080c07542900032d6b214009aa3a568001e08128bf0000e4802008034ff002404800a1a4ac8007802cda800322ba0d4001e08032290661e8818437cb3004f20800713018d7481b2bfdfe80016a8f354000219fe98000616b02c0042080079d0d0ad8801237efac001c08006530024548014088a2950000dc806608056d5031aa8801c0a6fe000780593d0006803f3a000041fd8c8005a0800a9900519c8002080042756de2081060800cf10013a480480801f990031bc8044,
  0x587b5c00200832bd9000104801e202240001621b9040006868cc800363c3f3c001208022e100f9d88036c284c4003652c860002c067b58001008001df0e842880141820000046080018d3b5af480480800167080022307f0bd01440801ddb08d0e4806e08007bb00268080dc08000436ed2b8806c08013191712108132093e64058ecb29b0003ed2b78c005a02dac0010608133bd00036c802408029a709bc1c800c08085fd00354c803203c6d00042088e2af0000ec800c0b0324001204c910002208001a50800599014c4d002603e6200012080048b08006a30036bd00962c1130002a4d65ac005422428400060839e570001b8801c3204f00002080035f01e85c805a114f6800160800a8b00231c80a8080010f23166c803e082239f00026080dc080f0350013c880aa33487400340c8ff4003008024af02121c803c08035d50342e480b0081bceb0002cc85dc,
  0x80d23500022c806408016d304acc480480bf9dc002092c954003a0b5c98012c9ae390002c0800773caac9882ec080007120fbe0808008013ff37b220800c03e0380052281d0c010e08614800063d6ecc00540802d4d009f84803c080006511e6d480240408e4006c08005770151a480f20800463080067900561901d82c0c580098080ca9f00032880400da8f801320356340026888ce80012c42a34008a02a65000340801f6701051880147cee80001ed1935400120877807000020803c083b70500042880222f8d94001202724001020802bfd0198e4801867a15400b00800ddb01021483f6080a87d00944082d60863e8100005c806a08004bd009cc080064d4fcc00500858eb5000104802a19cdc0002804857000a808001f308005d500a321003008171130000c08020080007f0a1e0080d003df20000208000ad087cbc800a201d6800c6,
  0x801e3d037ec0802636540401480802a890120fc8030080b11100753c80682d0c14000a08139310017a08060028f2001da0800283009a2c825a080664d00c3b8812608075890006bc8246a3552000ea0800c5f019e34805a44e958004e0800463060df48010080ffa7001854807e08002515a44a080420801ef7033b1c803c23015400200acd6c012c0684a4002402b15c0090047d64000a080075500fb70803c0801795032328807428b85000ba022324000a053b68005a09260400240800853207f9c803608004091ad48080300850063000060801e0806c7701c53c80320804fb700a480801018ab600066034044003c3cc684042c32e04401502cfae4001a0801c1900a91080400800b6502e8f0819a03c16c01360849dfb000210800e2449940024092674004209b7f80096080017b010004807c080a135000204803208007cf1874608036,
  0x8011a503c7ac80ba794d200012082b9690001dc8010080613900543c803c08089ef000864800808025f900223c80ca052d400030080032b080033700c7e10066c86eec0024411414000e080096b9faf7080580800ef9015a80804808004e138d0908026088895b00002c80160800557002c58804251c8f4007808002ef32cbd480300801d39001f448050080121f004aa480ac08002c501fcd48108035b5c01620805b0f006f7887a404bb70006c227e980030080004904369880021b755c001001ddfc00204200a4001e3c02f8001208019cf00538c803c08001151e6e84803613a6b0003a080016f060b94800e082f7ef0002e0804202cbb400120803cf705e29880220800fbb056544803843f55c00060203d80072080742d0006c4804c71bfbc00120a1ef8008c10550000160800b475f2b5480860801ddb03b738800c304670001e0801ec7027484803a080263b0351008060,
  0x80b0b1000450804e128d6c009c0e19cc0144081432700024c810a8beda0000608001250142ac803c1bbf2c00945c81ac000cbecf8c002c0800bdd0046e480881c8c54001208003290d0350808a76d00400fe100000dad9540861c08000a3113e988060080013307c3688074042d60000a080c1790010a4800e02593000040aa9b8003208001df00847c802a0fec90003c0f0b180064084ed690000f080800408b0004c2b1418004e0822b970001bc800c0804f87000e3480429d54e000c21bded4002e03b100002608015970047448022080341b0147f0806e0d963c0042062c9000180832e870003e080fa0949617000024820608005110316a0844a0801f9900355480e230c8b8002452cec0003008013c306552080560800409006a6c8006a62bd8007036dab8005a080055d0103d48020161a2c010042381c00e0,
  0x8002dd080064100601900620801a93087b2481e608022390b4b78832e08e4bed0000248018080142f08f9dc8056081f9d3000f408010080010d0341a080080322f00048080bb1f000e008006080097772b3fc801c084952b0000e48020080143b02b8a4800a0805683000618806c080894500141080fe08108df00056c83d00801b2505088c803c05568c0042080026509aab8803808062ff000578801e096e6a1000014801ecb6ab00028080001f086c4080480975300056026cfc00345fc5bc000e0801ecb000b0080400ed480010e0828553000a2c800e0803b7100ac2881140800251057c20819e9d151c0028080001f08005810aad55003c0f450c00a80800301036d44833e04b730020a093bf7900001c80420800a750531b8804c0801e8f006a20800e1528c40054cceb5400b20800b7b001518801e08215530001a480960800133080036d05ae11001208002ef00579c802007e37400a236b58800940524400012dafdfc0006,
  0x4035f0003808000ad0323e08070080008b0477c0813a08a9faf0000a480467db44001280801f49002990811a03cd64002e080065b010da0800c02afa8022401a480000c08021e900381880161943dc005a080134f0038e880080801c5503270880302bb87800de0801f3901b044801c306174000c08000890866dc80480805d6500069c80441d46ec0052080452b01c8f08156080012502223c81ca08010f1038690810c08001af08004450205f9000c0806053001ce0802608411df0001f4800408004bd00453c801a080183508f278804608031c7000a8c805c058ae402f4103a3c00de283f70001833f5c0002e34f404000802aa3400220800061038550805a08034a5011bbc806608038990035d0814408005ab0063a882900f8b48002202e04400142cd1cc004c0810339003edc8044088c04003a08001bb00b838803008005c984c34880187c4478003e29297c006a,
  0x56b800003c499f08002a29eee40246167fe801f808009250026b8856a136eb40018723f3c002c0c21bc002a6b70b8004c2dba90001e0800dc770425c8014d45f1c00365c77a00040080c5ef000360802c7ccee8004e128824000401f3a4003051c14400200800829003704801809d70c005a08cfff500002080a203b6b4004e49724000460800ce301314c81a00801a7b06b9e480042dc174001881a584003e6ca9c0003c0540f8001e0cb5c4004c08017ff0066e4800c0801b830023948096d7877000123b4ad400a42daaa40244037c5c015e08002c500bf00800609ae1e300001480189074bc001808083b90042ec800408000a7042bdc80b408001eb0bba6480062b8c180090081040b00073880260802fc3000c44817ad26a48011a33958c01540800d0f004bb48066,
  0x243930006e080016700d61c81ae0801d23003a6885580806d7b0002588198080392f026a78803603255c003e080048103c0b0801c08005a7277c688038072698000a0804f81004d4c806e08041e701c298801e083066b00011c802a08002510635d8805a87f8d40030029ad4002a0800e8703868080720820f6900050c80100804969000ec48030080f4bd002e74800e034a00008211e08c002a02b3980374060740000417de88000806fce8001208c067900001c804c02489400440800a8b00164c800a08100ab00015080380803cc70093e083301c0b80007208023b1000fd48090080981500048480e408002ef0a08ac803602c5a8001201b73c00780a3bf400300803551002c9c8078850c3c000a3f8130000c080e747004f08801e0805179001c1480ba01bd380020080022d080062b0067e900041000097121d40803008026dd0077a08014080096b1b44688016083a240006,
  0x800a7524961080109c8790006e082084300051480660800d8100eac881f60684e401f208091c1002718805c080aefd000220800a0804325000c0c806008001f7383c7c811c08007bb004924803608021fb05b618801834a588000c0882f7f000020801c03a6f80006080aee3000ffc8024080c45700237c804a08000c518368080480801e2500dbb080960802a250033a480120b45e0003428000035cf198c08608024a100d4fc802215d728017408004c73219008120080085f2a63c0833e06e5240118081159d000234805a08003e50065a080d2080017b01e63c800606519000c6053ea400ec01ad2c004082535400020800c073ec968802808015cd217158800e081429f0008ec80c4084cea70000cc80b00e194c00160804d8d0010c8800808052190002f8801801bed8001808194210000e880de080ae8b000e9c80400409140008080d855001ccc80120c1d18005e08001cd04512c8012080175d04ebb8803c,
  0x801147035978813c0800b1102e9e080060809301001f44803238411001d208000711738ec80f2080245f00081880de0804ac30208e481028884b8003008085fd0002a8827a0800ec3191514800e082cbcf000b9880480a449800160bdbac002a0277c800a80800b03003af880620917dd90000148034223494006c0803373004b3c81ca0367c0001ebbf5ac000c080ea1900058c80520982ad900001880060801f5100bcc4802a6d24c8000c0800047080006b1bf51100060ef9040078102fe4003c080d783000e34814a06ef580204080045d00bac080140d1578001204d02c0084094189500002c802e047e50000e334b4400ea05c3200082080098f002f6480a2081ad59000168802c08004fd03a90080d65fa9cc0024080003520a6cc8006080020b12570080200815b290031c0803c8afe4800340e90a00032030d0c010c084f540254039ca40006,
  0x669ec00e20802cff0a85b8806208115eb004f1c8006080060d250798802a0802c0f0035fc807008039eb00141c8062080021d19816081120800a3900890480c208094e1000248834c0800df302646081b008214e1000180801402f8580022ccb124001a080130d017060802e0800949336a44808021afb400c4080fae70000e480ba01de98024866476800180821bc5000418803c0800a972c06308018cc96200024080120d00fc68802202ab4c000c02061c001a02f96800c608002830690c480701869240084080094d01a934810e01cb18046a0800d8b00ff44801608009ef1674188074080479901adb08052080539500360c80440800b6f02a364800c0800c11044fcc801e035f30006c08006a300872880040b3e5000360800a630038ac801e0800cf7063f4880060805ced00165c804e0821a910002a0808a6a098c002a080161300dcf8801e080003d3105cc8026080a3790005f0811889b20000d4,
  0x941c0004e080146f06c254800a080008307317080305ef470006c08004c108d4688074057110002e08000ad2786ac8014080095f00330480660808ec7000fe080ba022bec004201adf800cc081a98f001f10800608003970098b48186020e5801187aab2801d0080acbd00017880160800959006dec80300a1369500000c80920800761019e68826a080813100151c800c9d751c00cc0801d7101471480c004103c000a25a3a000de09a9d5500000c80c60889c8002c0802db30311c0800a0800c0b0020ac80080277ac0094080063d411324805acb99400018080009d5f5dd08050093775900001080eeb6847c001e0c7338009c0800649011e2080841599d8040408044f9002e7080100274b00042080170f1856dc806c0a997400142ba63c000416da0c00c0080276d000cfc80141b015400a008261cd0005f4801414e3dc003a08014b10011a0801a,
  0x1de84001c080010708004d50165550002080296504bcd0805208292c003e026e100036063b4402a00805fb30077ec819e83bd1801660809b2f00a1ac8110047bcc00c6080041b01ea70802e18534c003e0801a7b002af8801c86ce80001805fd900060080040924e9d0802c080015b0391a8806004bf58000c08059d100032080160800287015abc806208a4d000a20807663000e6c80ee08192110002d08168080002508000a7a7f581001e8dde0c00c60dc7e8023a6f5fc40162080b2490031808002083e5750004cc802408000e90cbad4801808028ed000ebc8022080061f02b440806008001010800125016501001e080006b08001cd273c0d001e08006f706d008802c0807cd500e9f08006110bcc0090080c101006fbc802a58d3b00054080033700c65880f60801a5101624c823e71a1e000260821cdd000a7c80120804a5d000410808e0ead2c001419ed7c001008018fd00147c805c1f331c00ea,
  0x8000470ee50c80022e2e7800820804a8900228c80260800e6b022088800c08001fd0246a080420800dd30013948036020c3000784b2f00001273cf940016028dd0001e02b82401500802c8700057c808c0800a1f01395480280802e9d00084c80327d43b800a20800089021dcc80120809949000ce080d80801c4f1594f080240801ef7002558800a0dfc8c00a80800425812d54801ac71bf0001c037c3800020811b0d000314805a2bbc2000248008b80028080006d1216c880a402dd40016803d4b0020e2cab640044084031900057480340801583000bf480140db844003a08176e3000cd88024080930b000a80820c0800c4100249881300804df9007fc881980363a800e0026938005408001e729fbf0801008064f701251080261779ac00420fa5800048080003d04c6d08046521a0c0012080033508003b301d7c10002a3483c0070080170902c4e48008,
  0x8000df08005d1024a6900320801aad067cdc801e0802653020dc88082080d2a3000c6c8050038fcc001c08062d5003d44801e08009ef666960802c08016ed07ec388058080404500c738805c09802000ee08003d1008d5481584e1354003609e1f93000008804c1ba7d0001a08002f528f30c801c056e44001a08031a9015fb08006081411f000884802a080067f03bc50812408003ad004158801804357800540804f250236d0809208240fd0008bc823e067d700320bdb6500204a23e18002203afec011408733d300006c801a334b98007c9851d0001a08019cf0702bc805a0801c19003388811408006110026208046043cec00200c0eec00160803857050598800e11140c0022080322901df2880086754580028070b48003c080004704da30804e07947c00ae080015d02c5c88264080b005006c3084aa080015b080028701233d000c09aefc000208058f1000740800c2ffb78002e,
  0x802cef0012cc8050081430b0011a4800c3a2fd4003a01bca8001a080089f02f024801004e54c000807e47c00480800c1125bae480240c1ffc00640802e85048ef4800208012cd01799080060824daf000764804608013431dac78808408092830002d0808a01ea44004208027d1000eb8803601b624014c03140c00a005d0fc037e0203e8000808073c100dad8800c02807000540809efb000d7881622997c40006080191b0029988018210418009c49e37000ea08000f11e58cc811a0800f4309ab3880361dc3d4002e0f06c0003008020c500c2a0802608066310011bc809008002cf007d6c8064081851b0003b480060801183023820801e08155fb00047480180800a1f0076448018242e2c002a059f1001400800409024310803a080025f0f94148072080025901de68800c040140000608003f10b6f1c802c0800aab416c2480460942001000030858a08087bb000eb480b2,
  0x8002830c479880120800e75016324802821576c001e022bd8004246fb24003c0801091008f6480445738a4000c5bf46c0064094a92300000c803008002c50eff7c80d40345dc061e3b8a3001920801279013e2c80c6080125302774080180340f0006a08014b71dc34c80260b0dd000468de01c00320800ddb026300803c0800455235eb880100452580024080443f002ee080180804ea1000810803003dad00012080006b08000c105229d000e4eac300100082827d0000f0800c022788001ea319dc000cd8276c007e08013f30ac9688072080012508003a901ac9500140f7cfc0010080020b9108fc8084847c5c000808051df0027ec805208003d7009900804808005d5020bb0825e08726a100003c822808046a9000b4c84c42424ac006a314b68001a080229f000fec801008099400d208006c51b58508008080006b0cd300802e0989ac001a0d11500016,
  0x2493dc04c80800e8704e01c802e05d42000780804e35000bd0800608c368f00003c804e08005151d4468800202533c022e033aa800284970b8002c0afa800030586060001c08acd8002408006790118e0808a20994c00060809c7f00228080aa3835dc0034086b9050000b4816801a3c4000c0805c0b0005f480027e6898025c0b7420006808316a9000290807e080317f05052480343921b400263a9be0008202a30c00de0827575000d20815e0540c4039c7a8e1c0012027e3800460f94ec00260802c870059b080d22ca1dc0046080035b00ec40801e0800185100cd4802a0800a972e4c70804e7a2e0c000808080e1001a9c8022089356f0000c080960971c6100002480380284a40100092b09f00000c818008005a74131b48038042484006c02b3e4002a45fa78001c0f81300008080050b9586c0803c,
  0x1fc6800066081bd9d00072c80307152fc005a08012bf0fe16080301764c00026201b2c0006162898007c022b900002c6fd04004e093910002e2b5b340012081869700015080020f31ac006a082c99f00025880aa63a18c00700800ce301224c803c583314001e0801c190055b0804808000897d2680804e041d9c0006080031daa6868802a08012290012848018bcae7c003608007b50036788048303798014008036070288988258080179b01902883781ad0e800342800003a11030c08a30e07c007e08001cf080042d011f41008008000a7174340801e0c8feab000004807003992400180800115010c74804808000c102dd5c800e0ea9f80100c65a48002c11a4100012080096b006ca48046060b4000d20804ce1001c4480200804a4101719480126d6798000cb303e0000408003f5013e788006089889d000024804e08342890006f080f2,
  0x833a0d0007e4800c63ee7c000602b27000040807f63004578800208006fb0963048004080a5e900c1bc800c030e940018118ca40012080047f09801080440800a3902109880220811e4b000264806208004930b83c0801002f8e00024080020bb66388801801e1f8004208059d10021b4803c08032b7002754806876ac24000a080177b0032e8802008000ad080011545387901ec0804e9100167084920800115049ed4804608002ab1abc80828a08005b30040cc801c06e51400182f89d400060811e5d000d98804e08023290cc3cc8006080059f00987080a4079198005e080a795004dac802008028970a4f6c801008005170100a4800e080246b00079080280f7c80001e14211c000e0800b5d004e68801608b9d2900003c80300866329000084801a08007cf0401a8807c08001910153f08038ace50000643ec5080074481bb0013808712fd00002083ea6451dc02e23002080042d1a8740022,
  0x80050b00ab1880d20800853003534800e0890d800180801d53007bf88010682d580044080134f1779a080642664a800800800a1f0089f8804008015430099a8800808543bb0001e8807e08019a301b7fc80060800199902a80803a08586fd0000848078080041b50ef8c800c0a3be4008034750c000608001a500d2f8800c0399e0002201f134089408001df007e54802aaf3fe0000c08005d10b0d4880ae0aa33c700000c8024080005302b47c8032097700005402144800061b8a7400060337c0000c083efbd0002788024074d2000220803ae102b56c80020829569000ad880d20f097c001e08112270000e8801c080008b08001d31bb881000808000c108000e502599100181513c0005a8b712c006c318bb4001e0848a1f0000388058082e95b000078802a08236410003548008080ae6700026c803a08002333b84d080c8091bb5300002080f6080201d0ef83c87908af3540170082407f00019c80c0,
  0x82b29d00011483240802a2500060c8020054de400669378e800160800de512983483da0803d75042a18805e080a53b00039c803c080038b0267cc80aa73826000400800aa9020fa080140800935017cf8800c0800ffb4d81e080161a571c00020566f0007e080158f0643fc800405e7c4001808008ad006e94801427026c000c61e16c0036081e4d9000dd0805e080ac370033b480540809b590061d480020801c2b199838801c080312d00999080926c4b4c00420b6e7801200862eff0000588364081ea0d001680804e08032f3064944853c080247900a3f4802e080085d0e1330805408183410018788054080035f01cec080080909700004080bd8b002e08801808000e306afc8807e02d15c002c080017b00f43c802a0801e89009290803c08087cb0037288016080e951002c9480200807c67000484806008064f70206fc800c0800125b218c4808a24c20000ac080023b00b71880023e31c4003c0815bbd002264815a,
  0x4d34c009208019ab0cee18801826ffd80016085869f0000fc801408008ad0fea1480220800c2500c2a080fc08029d70ac878818815cad8002e087730f00008480660800ac1012cf080261c1c9c0052037c8000140800059080038f0ff2090034917c7000aa08072950015ec835261a3e800aa06b7a4003c0801471043b2c806c314c14001c08426b5000234807e080017b03a9e0801ac42124021008044bf003e8480fc0801af309685c803c01d16401488186f4002a08003a90056b88050080005302d84880360800c07034b2c803a080a3fd00031880480800337007158801808011a72fb6c883ba0800e1d0190bc805c08006fd016964807e0234b0000426bde80018084c33900004880b62a388400300800443018ae48040094d6e500000c807821d3d4002608002e70eabf0803008003a10131308018d2d9c0003401d0e8005a0805a8502d8dc805009134ef00001c801c12cc9c0138,
  0x8022870008f4801aaebf78005803d4580018080010d014cb8802605b1e4004e080ba530002c080521ebb44008c03256400340d419c000c0823251000084804208000673ed780803e080486d0447c4804e0a520800660803ec303ed4c801249428805c23aae2c025408018c7001b44803645596000060fbb6c005403c64c001e07c93000240800b6f0093588028467148002c0c5e00009434a7780078274518001408003713b9440806a0801ac90017f4803608044db008580803c080283d004068803c08057d1000330802408026650362e8801802a7f800088ca028002a0495dc00060802b7b00056880180deef801242e6c500042080048b0cd2e4809e080122b0d0c308010309390006e79d89c007c08077cf0065dc83e0080e8db0024a48142080064d1605d88296080585500253c816606f24000440801bd1000a288016,
  0x831c00009008031f70007208026072c2c0052a112d00014083604d0000f880305f8e5800be05948400d214c9b800360c1d9400260eb3d0009c080098501887880f606b53c060a6f3a3801f40801eef1710b080841d2318001008003d102a2e8804a08004c70096bc800a083cd8d0004e0800808012bf104ff0801e09599bb0000148012054c700028080120d001da0801a08096fb001afc80040c6e64003e0abfb8007c0800f250a809080060800337012ad480025e2be000160280ec00a80333e400c60819699000348800c08181810003008038080b9ad000c108136080134900ff9c846a0800685027cd082da082354f00006c804805dd2c0036080006508003130382e1001e08001bb91bc24801408088a5001a8c80780a3bdc003a272c58000c08052bb0039c0800608063ef00927c803e08002d7004d98800c0ba320011e477a5c000e6ea9080046,
  0x8002770184ac80ac0801b4102639481a610952001180806dcd0169b0801e9c50c4001a08003f1018b0080462e7c6400720800d0101e0908042080020b1b19bc80260800f670038c080a008038d705fe80802c080043f0039688024080048b05c7a080f4426b880138d4e90801140bc520021006f8400032029a9400060852ff70000b0801c0800eb1004c98806c132540008018e3c00018080af4f009f50801e0800ad929acf4807608011c30170e8803e03674c00120346e800120803a8701fdfc8018089edc002e0800b7b0016688150070c68023608079ab01057c8292080011b080018500d6c900180800337ba3108804e459444008c08074e700373c80481111f4003a0800013718e00804408001eb00767880ac0fc8a0000e0805d0b00106c8054b8ef6400527b1d58001e08005ad16e32480208a97dc004c8d54fc00aa73d4b0000c08665db0000c8801c,
  0x8ba6cd00002880360801237066b2c80102531040044107b1c00b808c31f100006c8020603f1c00a0132c54009c0800641084e0487640802bf3001a3c8118080004f0593c4806e0800529006988800608073930094c48034080fe9300012c800c10000c557ab548006031b90003c081aad30000a880066ea7140014a84ffc001e0800a131e8a58803a080132d000e34801e0aada8001a2e0f34001e0805d1700a718807808070bb0005688100036078009008057ef0009788032081009700282480420803be3012cb080243612f8000a5954ac006838a49400180c912430000048108080074b00522480b208000294e2a0081b20803e650026cc82a6080a6030002f0801e0801de100290c807e2640e8001634be1c0080080036d08004bd005aad000a0fa8d8001808a4ca10000d880381a67b8009a086f7c10000cc80060800053030258805c40aec0008a080015d08004cd010a9d016c08002e30086948008,
  0x5499400300804c4b000514800c5cc404008e080357700048080620801e3d007504824a2f416800aa0801a6912fcd480a60800ac146ab38802675901401b65429500022081d9e9000144803608009a3160e60820c0800e1d003d588052516384016e32b518005a08000f1a92cfc800c08266890000cc804e8f53e0005008000ad080026b019281005a812cd4009a091f40700004880500b25b8000a0d0e84001208034ff002640800808132eb000370803408023290c5388800808027a70012988058655c080098158f3800a21816b403b243aaf00024036228001e08018d106053480440809e0b0003148066c024280024080018d0e8a3080120800599004504808201a988000c08005d500393080967eaa04003683d0a8002c788420000608002f501186c8054cf67cc000a080344504213880680aa5e8000a083fd8500015c801a080268f00d5808084,
  0x8002950156e480367b8868002405d660000c303f78013e483b7c002606170001120803127098d6c802a084c52b0003788056041a6400280800265062fac800ca53e04006214f0f000045594880018175758001808003b34718e8800814d818000c080366b000560800617ca5c01fe08017f31d02e88556a757f40006080100f2a75608018080002508001b111bd110014083d64b000058805e0808d9100024c8020b0cfd4003a0807063000648800c080003d069780800c7225c80024595b600086032a4c0096a764e800ee03c30c017a082b289000738800e3f8a940012080c7bb002eb8803601f0b4001208018350244a880060801e8900189480480833e9300008c80284932fc00de03c2a0002610b724005a08002f90c45e080660801ee30b6e0c8078d106240010080605300294c80380231ac007c0866fc700008480a4,
  0x8002b33d3dbc80820809319001ab8803c08001fd00d200800c0e7e8800d8080068301b3a8c06e080b1f100b1c480404efd8c00420805fa10006a8805c02fda0008a024794011808059b300051c80a208024d900679881340801f9100f4d081ba0804c6700d6ec805008016eb001d2480162306d0008008002c5080035500bf9100be08001ebd25d84802a036a20001a08076c3007564802e0878f590000908024080b30900151880300800043080013714152902a81d4b48009c080ff2b001820805aad52bc00c608018c7000f20806c080025101f5b8819e248a8c0100b024940036080055d01dfa0801e0809f43000ccc805a06a230008c03ac480058064e78002002628800760800593002a0c801408000b308630c8010080010d00ef348006a912380042959d5400020800c2f012d6084c2080116f28f92481d408012d1000ea480ea4725a0004c07f488003208384a100022c80847f2de40064,
  0xc223400281200240024080166908718c8078080280700213c802408005170459fc80300369540132080102506cd50842802722001360800c91001ac4805c2970d4000a08007dbc91878802637730c00220800fef0078d88312080006b080062b0312850006026da800240801c3d0041a080140249c8005208041ef0053f4806208000530340d080180803cf70009a080540801ca309bb5880461000269057c0c805608002f51030c0801208004cd00db5c81ce0a7e0000940805aa3000dc8845608040bd000a5c8014d90cac0030080130701a7ac800a2222700036027b34006808049b5024974803402010c005c089b3c0024b4e234006008007450d76fc810e09ceb0008a080114700dbf4801cdb9804004808193db0000cc811a080092f31260080184bea300002082101d0003ac805808012b3007e9c800c0804c7903b04c828a08695ed000050806608156bb00315481ce0812f010002688006,
  0x800bc322ada08126cf661400e20803209003db087700d0010001e147d7c0094234f9c00326f3128001645e364000607dc700006080006b04a4b4800e0811a7900083880f00801ca5001048800c08053f30028f0805a08200c30009ec801802c44c003a01fb4800e40800907501f90803608074ab01044c80320800af10267e0802408008e9304be8802a08231d300064c803418d80c001e0800301068ee080e00804639019c608072381ca4000c56c60c0064080044908004630124750014c1b88400d611fa4801c418cf4004a828c890010403d198003a080394d059754800208009d9001790804c08063d900e77880060800b2d0022d4804a0800e9b4faf0880600804c61001c58804c0800a8b280320807232a81c004a26e168007264185400060802d49017c98807808071fb013708805e08007b5004bcc80140cb5e4002a0907ee5000010804e02145400d8,
  0x2ad14c00e0208cfc009c088714002208000170a954886d2080223100bdfc80060808bfd00b8f88006080c59f0005dc805a08aa98008c080460304e89080300803ca7023290805a08071ef017c2c807008016190258b48032081e9c7000208808e02e7c4001a0505b8005e08003712bc5848012080013d01786880180fa8a800a87d71080008081260d00011880181f5d78004c080035b014af0800c06e9e8001a023da4002204d280007e065724005c9c589c001e135f1005b2080eb010010e4831008621950001bc80320453b8001e77367400160844a670000c08006080354100218480720800f9503fbd080060812ed7001af4800e06810800766c93fc0012080061f60b05880180800d4f007398804a080cb9900037c801608004e14b877880180800fad00aa888054c56a9000b00865e8b0000708036080102501b6f48072321aa0003008003cb16fe408030,
  0x804e3d003eec8016080001f08000b3227401004a08a16c005e4070d0001a081cd4004e2345e000dc0801391381d08801208003fd2a0e7c803c082315f000294801208010b13356b880540802a6d04b2408012cc3b3400301eff9c003808007ed2e1f14801c4407cc00060804c1b03b1d880782c5a2801c4080610f0066d0861808752d50000a0801632012400300526d400d20803d7302e950801801d280007e083578900012c807a08012df361a908010200000720a630800608033fd02724c800e10f058001608001d3020184801e3ccc60001e0800aab0014dc803013737c004208009ef0072c08024033108001808003b903d6c88012080009562e1dc8050041efc000a08dc4cb00003080260804243010a2c80183752cc00040806d7b000da4804208036530016688006081bd2b000bf4803e0800cf100722080302f0080008a46824400360808c6f005600806008034910007408046,
  0x52aacc003c5458ec001a08029a700b4e0801c374388002a2e1ab4008a083a8a300030080920801843028984813c08000e308001371b36fd004e080af6d0051a885a20800ce303275c8268476d3c000c09b4cc000209db427000008804008009c750b0f88002081a6d700008c80040800059080032b03bba50044080f6eb0016f480660800d132a7928803608ab34900003480220803fe90064088024080076d1431c080fc08004d5040b7880bc0800b7b01fc30801038997000620809e1700343480243e28f40024744ae4004606ab90002c6417280016080016109f63c803c0818df700120c80140831e49000064802a106b28060c9b9ec001b608101ed0019ac800608029870026c880240805ad30037008046083ecc500003c80543f9f0c002408012af00d23c800c0837aad0000cc80140800f0700172c8034080ca4b00015c80120247f8002408000df29edd0804803d0e0003601c6d400500816e710007048054,
  0x1ae6cc00ac08c568300006c8026080029500e15080b20244ec00f008004e10034ec800c08024430d479c80181f5e0400426f7200004e10d82c003208020c500a300800c0801da7013d08800a08011830039e48008080d01f002ad4802808084f100258c81e203061001443f41c8011e0800373092acc80440801afb000c7c802e080489b011b38806e081ee5300020c80f408006a300dd94811c01ff1c025e09dffe10000108046080040f06e1e4802a0800b573336f0800204ce7401320411f8001008191cb0006a8808c0801475003d3080280805c87025980801a082410f0000dc8004098334001208000e91c2ea0803c496518001a080115927eadc80a208020a10b0db0827004f8b0001c08152800120803215013bb480080621ac002e0eaaf8001a0406dc005a58e3a00052084656d0002ac80240800e592aff248020080060d006ff480040800125080019907761d006208187b7000458802e,
  0x18f42800340887df90000f08072080025102af2480720338e8000c08009a318f6f0803c352b18002c0829ba90005e08024078398005a2cee94007254430000fa083eef7000114802c6c1abc000c074d740016216690005c0488a80060060478004e0966ef100002c801e01c7e0002a080895100143c80282374a4020a05275804ce0354cc00ec7a569400041bd0ec000859afec00126d6f180072080017b0095b48010080566b001e9c800216f0d0000c0808777000878801008000a310a5388006132a14001e025a7000420213540032081f5d30012e88052c82eb400500266fc0178026484018820e234013e0ae764100000880460800f310011c4805a01dd78000608000b508dcb48080080363501f744800608247a30001d0807c088775100010880c03332880044080018d033cd0813e,
  0x8010b1013c2c800802871400420802bf900c86080220802bbd016d04804a14c6180030080a24d004cb8801e080a4ff00e344804e54a070002aa4c57c004e2577a000ac0889b1f000078803c59d99000443beb9800600801b310a3f88805a0804645048bec805e082bd6b00079881d60800115acc78487e60800d5500ece0801291fd6c000a64c7e8000e1c487c0006080062307d6c0801602b14c002a025a40003c080025700e0b880240c13800042080187104c8cc807e080003d08000532cf101006e080057708320c804608005bf0126d8800208007b500c94c809408000e9015d7480180800cb3222bac8014080135d18934c8088b0ddbc00120856eb7000120802a03366c004830c264003e080bee5001580810e080176319019c804c0801d411a645480ae08013af0012f0803208022a30273dc827a0b2a28034a01bd64001e080098f3eda28803a9c012c0048080017f01a70c8026,
  0x97c12000600800035080024104e3a101200caa20000608010a54bf61480060db3b8003606751400720806bff00044880fa0805243015fb48060080078b01f3bc802c7bc6bc0058152034000c068bec0048081ac1d001efc805063f3a400180804b07029a1c808419a74400a808026650e6aac8006080284900f56080400800a31003ae0801402a5980054080470f01a53080e431512800ae08006110bca14802808000c708001610514ed000e0800f0b061b40806408001fd080038f0266b9000e957f8c002a040c58002eb68e9c0462080061f0593b883e4080121f001260800e0da9ec000a05229000380800ed145b080802408053db01590880222148e400c81b86b40046080142f1e52c8802003c3e8001e080003d5191f4800a0ac5a800120800fd901353c800e0ba7a8008a0a78dc000a08003d700762080360cf7bc000e3d325800060816793000344804c,
  0x80035b080039700c00d00380811501000244819c0801b3100144c8386036f40028808003711baf1081fcd0f8180014ae03d000048c47f800420800fa102c48480080808995000d4c802a080dcd3001220800a0801cf319dbec80960800565023be0803c08003a900e8f88080ac2098008808018e50067f880140a859000281d63a0003c08006df069cd880140806a7500094080580802fdd001830800808000d3014f008012238cfc000402733c000c08003f5b3715c81341cef14028608004cd1aebd880f60807a5901319480fe789c2000de08042e3024cd480660801eef00a858824c08000830b20c0801c08002bdbb2f4880500808ad70016e88004081960003c080031d082428805a080094f0b1b1c808a778da0002c08006cd002498808a08435e5000194808833c1bc001a08001b100e390801808038c500de40802202e01400c0080080f34e894829408004bd10aed482a6080044f009018804809b1d8002c,
  0x801ead022dc0809608049e7004c948046094cdb5000018803608025f700be74804e0802987001680807a0876b4f000134802e08001a315759080485537a0003e18d0fc0064080055d00f864802022664c000a0800b030055f8801a082fdc001c0f31bc001e7e9ae0002c080bc9900027880c412648002b817df300060080236b07251080320800fd90034e480360802197091580803c0521c8000408001c918c0008014099b0800726e411c05b00834c1b0002c48042081d4490003f0804208136c002a12d848005c23a680002408013910016588012a7c20c006608019fd18a6288030081b01f0000b8801e0800493030334802a52f9b80076098ae5f000024802013921400dc083d84100021c80620802ba3001a50800674708c0006080c8930011f8801c08008e100c1e0800208019db000ab4806c8beb4400100cad4c00420800751021a208020293b600016,
  0x3c04800f608029ed0034bc808c446a4c008a04016000a650a7a40012bd1c500044080268105cbe8800a8a99cc016a01ee000012080161b003aac807c0801a05002e44808a1aa4b0002a08040eb00f09c80082bcea400280801aab003bdc80320a61c8900000881005fc8080048080291100ff78802aa3ee4c00c60800089bf4f78802608010690169e48048080080f5578dc80ca93301804c468e690004c08077590006d8801409121000100800a8b071fd0801e080051b015f6c80142ccee4000417c25c001e08077c5005da8805651763400221346e800060800d01470934815e0893b0004c32c238003e0dc0f4002e0f83a000500810975002500801e0802635001e34808205a2400060080107300e70080a408043f9042508804c0803217005ca080f0d536c0005008001190bf92080302df040051632401400ea,
  0x3304fc00281e2994001808145430010ec8006080259f0044d08056080175d00d52c805411b4d40046ac86f0005a08000c702f0c48110081321f00017c83ae0801d35010dc0810c05b60802240488e00016080074b02673c801e02a82800183a1b080012080179b003c54800204df6000181a6a70000c087581100002881902a988800840505b000800810d89003250809a230f34001e08003295040c08012080bcd1005afc8012039be8000e055724005808109f700078c801e0369f00020be8a10000643ab3401f608059bd00c9d8805008012d1005e5880e408001b100f7d0803401bf480030080004f21ee688062080cde700079c801e0fe728003466b8e00030a3c2c0006e635d04057c0801b2f00787c80700ed3540006080ad45000780802c080062b9c08f880244beba0002a08006d901051c8094986e440036,
  0x8027d10010a4807a0469a8015c0800eef03b8d080700800acf007b90803e170cfc00360801aab00c518804808000a70800853019209001e08001991ac67480160b6910006e0808ab500e65c804e175408005e08009a3b770ec809e0800c8900b7e0802a0800e5700136c801008263a100030c80fc04c1dc007a08005811de600801c2b27c80024080011b00ee808176080015d00b7f480b2080844f00f0f0802c022eb8002408003b90046f0805204a82c001408005e7007564803a5073f0014a1db1f4006e0801b4f0091a083f42ab9b800440807a570014f080406a6050000603762c00680800cb5018c6480280800aedbc2a7c801a08002dd2ec430800c04f4a80016b4419401a00489a4016c02c9f400a40802e7f04bafc80600825bdd000d5481261cd2600088081545d0016b080540810a8002408098b90085e08014123c0800781f39580028080017fa8fa38800e,
  0x8011fb000e88804e080570101e6fc804808002a54ef624801e01a7c0003c080050b01bdc8802a0804c010009e480381fa4ec006a080316700849081140800fd3003b8880904c0f98009c081e8dd0011d08008080035b0096e08084041618003a52935c00021bc2e00090080042d365f00801c08794800240800b99019080801833951000140aaf48000a0800b470294cc807e0815b8001a26935c00ae0801f7b0c5128800c08009f500767080d2ae662c00b44a403400ea080139f0740f0805808001af0be02080080800cb3011710804e08245b10008748022081831f0018308024080137b0a82b8811008004ff025be8813008010c1011ce880a41022600268080013d038bb08272080094d00995c805424a154001008010a540dcc4800c080021d952ee4803c08016450ad16c80120388b0000cc0022800bc0800805c5e36080d6080493d00318c80600801db30281f480200801f51000d1c801c,
  0x800727020f4080540286c8002608007f7050bf4801c040ecc00020800cf15baef08018080feb30023e080280f27f0004a08059990009048004080177700fcb482ea32e360004208024cd002adc800a0802d4900097880260851ca1000184805808000a798f63480262a25c000843851a800840a2492900001080240805491017e888018352ec80076ced9fc00c2aa13b8009a083b4df000084808c1086a4000a2e6188000e091e91300001c812a08213610005288192080006502b35c81c2036210008c080060db55358803408063c50002708006080032b00ad34801801b9fc000608045770007f8814a0800bfb00fe4c807a5e898000102749e0002a5dadf4008002ac5c010e0804787038ff0809c28e1b801083ae3e800ea8c915c00060800869002188801807076800348bdd90000e08012b31d16748004080397900552c808c083b3b90002ec8526,
  0x80751f001c8c807e080005908000f1432919048e0aa1ac00360383e0001e0803f41000bd480520486c000c031c4400152376964000a197b98000e29753c009408015b5000bac80300804aef002d3c8014080040716b6748078d3eadc001208038050178e880280803bd100bd78810427a0d0005e085a4d50002dc81f226caf000cc0801e0100724880080800c0b1bf598804c19c590003e0808dad00b5f480540800d2131f514801c01baec01b804777c0042080a2d7003860800608010c919984c80460806ebf0008b88240030c78009610359c0078080020900af14821008351e50003b48068086175d00022c801208043a9001798800c080146b04964080120845b510000648018284dac00420804b4300764880180804c4b006ae88024080005308004c70a0a5100d208002e70183bc805808001b706222c80e00bf383b000004800a4a85d8018c08005c9a65c30802c0805d3101c1c881ae08064ab000a44825e,
  0x80003b080064707f04500120641e802f008069d3006428805807c3c80048878c28015c08002d78aab30804a081eab1000784804c16278c001e01a718001a0806b57004a5480060800c2503e0f8801e7330fc006408021950f6b1c803608021f10035588008767408003a080011900ede480c20800e1d001610802408013ff0023c88052080009d08001cf2219ad000208005e7036a40815ad5cd5c005c6ed694011e021f1802fc08006a104b4a0833c096b680052080531d034efc802a0802063034f50802493316800140800e2f11d640806408101ab000168800e080121d078b9c808a182078001c08001cfd70910804a081d8e500040c80820802cad0006a8801a0801cc9002224800c080336b030bbc803409de240018032c4c011005639c00160803833007548803211fc5c00b20800059447000808c0800c11144cb880760820fdb00057c81b0080009508003f503a23d0026080b893008150808408003ad0046288052,
  0x800277536ea4801e0800c11004530824203b594026e080263f052b308024080015d05f11880180804c7301228880aa026edc00240f5744003c0800d7914378c81f20800da30018e0804608231d90005ac8072019cb0000608001850a566c80489d79ac003c080018d17163c801e0c102000020805d1700047c80ee080217d02df00804406f0c8000408036b90105f0802a021774003608656ed00015080180818413000d80801e08002a1136efc80bc0803167008bc4801e605270000cb55c8805080816d530017e8800e4b0d6c00300a663c00c606806000760952d4012e0800133729a4883ba01ae9c000404f71c001a08000a7083c68800a5cfd6c001208030fb003e70800c562d28001433cf5000280d63e000140801d950bd5988022092dd09000024805c080260f00330480760804aed02aab0805c0800ffd0d5ef8800a080806500245480121ac760002a,
  0x707aac035806b0ac0104048eec0220083745d00015c82f49ba78c003e0bc6d80030085a427000178801098cc5800240805315004b008026084fa3b0002b48018080069d006afc800c0800101013dccc0040800dcd00bc048048080092f001fa48048080098f0017c480480ededc00a4080402100d834805404f0e4003c080136d027224828c0800a9700251481e001d544006c084e6550000fc801e080103d0283e080420802089010df4801a080041b3b0198812a0801f1b06d5e483e40816ae300015c8074600bec0012038480001e43a8cc006608003df00bdb8801e0800d3f0018ac80540802aeb07b9c48034080927100a5b4808c080023b0800883008fd500044f0f44002c080033d00859c800a08000f108001b101d8e1001e0801835000eac801e2663b800502e3fa8006008014e701e1e8805e080032908003a901cd65008c08001190800397011d4d001e0802755000c3881a40801e0700eb908070ced6f0001219fe840060,
  0x93e00002ac61ed400820801727017598800e7408ac0036123760002a080ce8f00579480482bac24000c08281c001e06d1080094080005303fe4080080800223033130801c08083d5004cf8805c2c54c000f437b318006e02ba54005a08020a100189881260c611f500000481c808018c1019c34832408001d3010804802e083ed7f0001f8800e03c29c004c412b9c004e080a331000498803c1c8f00000c0e308800ba53262c003c0812fa3003bc481f40800aab053084808a113c000006080b65f0006348054083fe8d000344805e081d08f000570802408000b308000d3020719003c1052d0001e4b8b8c001a080035906b660803a377acc008a08003012612b880180801b47000f18803c02a0f000060800083080015b08ec7500481ed71c00200b76640010757f74008401d85c001208000110800295137ec9002608089d100a994805408082310168c48078,
  0x80cc23002330808a0800f251ba6dc80dc0801763003aec80200804bbb0009148102080e12500388085bc08003f5094818801808016130054a88026080013908007610102ed001208010a3001298800a0867c0700003c805c12d88c004208003379141f8800a237654004208034af001c808012841a04006608034550030908014af5c980004021720003c080377f0005e88122080162500c0148046afa56800904c3848008a46431c00084f95dc0042080118d017650803a384da4000c0276e4006008000b3080010f073f8d0012080006d2c22608072037a1c003e060980007c038598007e0801e07000edc803c080094308379c805a06822000d208004a917ab94800e074320000602dacc003a0800d4f01e06086000800af3027ea080500805f3b001780811e11c88c00068d36780008288ab8002e080a2c5000d14818c12c474004e4eded80084048d500008,
  0x807a4b00beac80d60800067032658817a0800a9f01118480e63547d8017408003d10088c0800a0803c6b057714803cc6534c00a20801ecb000b108026044f4400420800e090adae080160800c6101854c80b695748800107bae7800681776f800240df21000240227080088080095500ebc8806c083c01d000060800ea6af6c00ca08003cb003c908032401edc008808016f700f29480de08007f73e67c0826c0802905000a88805a08004ff038c6c800608007c918c1b8806a21da4c0218080143b030d7c814e08b2355000018819803118800bc08027e30078a080580804903002790802a0803121008cdc8008088fdd900007c807808631fd00022480721c37c8018c080163d000b2080400805d470067e080240801807004368801a080045d61c5648088080c7190001a4800c56f42401980c8dfc0044080ddc5002eac80280800eef004e5480022b88b0002208b309300006c806c080085103e3348002,
  0x80017501640082460816d2f00022c815a08038e106edc0803245ed04000a080007f08001bb0255a900260869c7300007c8004069d14003c01af1c0006080830b001050802c09282800be08006470bab4c801a0800f171b2b48809008082cf00026880d801a9d8014a01f73c0066080064908008db002829000a08006d92a1fd480720800f6b0027c08018080051559b710807801f7a00024080028752e28880300802c0900067880ec08b3b5d0000208388080015101bb1080f0100002540f950818e087b0a100010480120fde1000820803b45000ad48018825ad40074095148f00001c8018080161300de04801c112524004a080f23b00065880a008037ab0005888018080786d0003a8801e081e00b0000e480ce081cd000420809b9f00067c81423086b8001417ab2000787113500016284b5c00bc0f8bdc006c63365c00be08000f1080090700ef890194060dd000ee34b21c008a183c600026,
  0xb2c50011601979c000c029aa4000abbb8b8002606750400221170a80020080063d0800751002d590010070d28006ca31a900054353da800800800301154e38807205555c0024065fcc00480809a550016dc8316656c4000fc08d46ef000018800e58dd340060a20fc40018b1ce4400040801837103b5480ce080004309bf48803c03c9e0016008005b338aea083ce0e350c00060ba338001615449400124e31f800189e94480012042ef400620b3bf000160512f4003208173e3000a40804e080083f136744800403bf04008c080721700429480a0080796700bc9480f62d8d18030e0801d69000b5c8082781cf8002008007bb040408804008008530023e8801a130454002408411c10002448012d0fc580066080d28b0001cc8028070cec00c00808ebd0018fc803c0801541002fac8122,
  0x844c3f000044804008000f10422f4804808003f1003894806e01f3b80064080618b01062080440a54bff00000880060824cb3000c3480240811923000bfc813002577c04b008000df03cf0c8024270f540024422d54000c5586b4000208058f1002b2880300804be3000bc8800c080397d000da08078080010708002870242f1000408002b310b4c880020416a4001c0ace0c0032080146b0094b88046086064026c08002e7004f8480c444e074001401a164002e08000bf080042506fb5900480902673000048800c9ecdf000500800ffd1554b0801208007b5003134804208011d7027e6880a208000ad017d2c808a0800989021910803c497228002a08000c701787c808a080375d026330804608f66cd00005481800808bd9000f54802061ab7c0006596fc800160800f5b45701480561af500000c0810c670002f88012b4b3d400042413d4008c08a3d4048a3495f000f60802cb701485c805a,
  0x43704000809444401c005741403087c148c003a01b54000200888e4f0001008010080477100f5a0806ed1e37c005e031cf8014a0800abd0306b4802c0802975040bc48052080001708001190b1cd900c00331680014080064901fdf0806008022850098b080048fad380014c62c2001d80801c33000f9080420800db70017ac801e061e90007a040324001e08001b10102808034083d95d000228803805165802260802e9300a53c8138080157d0012cc817a080040914d9a8805c0800d870541c0803004baa000340995580026080661d00067c801e08046f9000af0803c08029a10973d880221696ec008c02329c0120035e64011e080b20005c45db980078080159b2871988054c4f5d0001e08000c7019f8480fa08256f9000420801a098efdb000014803a09992d7000018805404887000024dfda40060057b84009a3fffa800c2,
  0x801e4d047c1c808a080013908ed28804e08015f70112d4801808008cb13e12c8024080062f0fd7048002081c28f000aa08030084287b0002c081b40ef1a800620242e401420800443004f5080681000035aabc4080600e3380000a0800dfd005bec8030190e6c00f276f148004e405d0c003a342a3802c00806b87000c3881d21ddc24008a0802b7b00402080fc08040f70152e8808c0800c6d1c33108016ae5ebc00020fa16000362419940022082b897000090800c0932665000018806e08004bd01b48480060805b2b0025d080184d3bc0004e53980c00dc080b03f0025d4819a03af180118548ce8009c05e5300092d53cdc024a08002bd00dae8805008011f501c778825c62b44000380800139dae9908030080836900e81080167d5c44007208000a3d501e0800e0888e7100002c80160802e3f061a58805a3b71bc00020800a990020208006036b440040,
  0x80022300b94c803826df2c001c0800a63002844805408230d1000144804e08001c9a4655080a408006650137388040080fc9b001b48801e0800bf50033fc800608013f91a7d808036080006d080010d32fa6d002a05c94000660800293077c94803e3cddf800063c26fc00460802f8300186081400231e0004ea2ea940060080004308000a30cdcdd000a145e3000244dc538004e3a2c9c02ea359078000a22b00c001e1efcd80032c087dc0018b8f544000a08398990000c080480761100116081efe50000d4802e98c748029c080020b00d33081360800fa7001b9c81d43a64ac003e4169e0002418414800040802485014430801a0804aef007fc4800c08029470010548096080619d00ea3880a85159180028080518900037880360800d1300fe7c805c73bf34009c080517901a5f481020b1f697000008830408001fd00ad7080303a39b0005c0800685008db88016,
  0x801b2300916080344ffcf80062082604b000f3482f41246f40132082589d000068806408005650152a080361db4dc00200800337009074800c08321650008a4804808566fb00005c803c0807721005084804c790cd4000e080061106e420806008a59e30000a080a0080004708000650448e100180800a936965d0801a1e9ac40058108f0c001e080023b054030801e05447400020812e9f0007d0801c080167500559882ea0807e2b00084481c035f964001e0805afd000a08807e0800b934824e480060a6ec0008a0243b4002a08bb7770000488024080399b000e108014037bb80036080101f001da480c6129d7000e40808eeb000ed88058080280700d0c880480800a7f306d08805c564d9002faa6879c0064137f1c000e0800d13053a888004931dd0001e23ea1c002608005d500d3b8804e0800d0300b92480c403a44c01223da420027cb8f3a802a60c6bd40010,
  0x8e2b740226080043f1ef48082fc0804fd9009f2882c4ba2200001c0a7868001e08038d50072e4801a543b1800280805bf30002b8800e065d44005297c54800840ed9c000500800e1d09d960804e1992f4009008c355900001c8030080043f1734f4802808017a5151284800208003d7010b70803c06e7c8000608075a10107d4801608508000483465f0006ebf01c4009a1000017b1b22080960830a91000264805c080092321ee0481ae0e7ae000cc080817f0022f880960801c4500473480f80507f40208080d3eb00011481108aa7fc0184080201d108bc480560800851b2ac08801608004fd0165e4808403cc54002044cc840018080480b00656c800c0801dc50010f4801e0816cc7000410804e030fdc002a0802b27007120805ed928640018080f8770004a4803202e2d0003406a338023408000c108001e717100102a2589fb400280860940086,
  0x4ec1400ca0800a7b023808800c0806fd3006e4080e00806b9f0153808018696a300082024da4008c0800fef001394807e0803dc1000f88826ec6b9ac014c080049d9835cc81540601d4034e0805dfd001980801a0800265008ac48046080dac9000240809008000b33e89e0800c080009708004a3035959000e8dc10400300842f2f0005548010080080f4bdf8c80420800ae500361880600801b9100589880f208007cd006b2c805a0819025001390802a5e6dec0042286fb8001c080003b067800807a0d73fc00dc7a8884000c01ef0c003804612400060802a1d00074080ba28dc8c000408029ed00c5f482f60829a89000d78801008177e9000f1880e0080011500fd1880600802e7903a7f8803c0a24c0003c0804d410092f880040801499010d4080081eac3000360802e6f01076c800401cadc00360800119082d1080080832911000640801c11df18000c080018d08003ad014551006c080070902fb6880e6,
  0x800fa325b2d0805008058a902ee1080120803335004f4c803608000e508006a301a6c1026a068d7c006008003f501ebfc80040800949002574807e0800fb300583880240800dc9196260801e080026b01de8c804a08000a7080038b03f1f100460805fcf003ce4800c75cf9c000e0819097001f10805808c2e000804371a000b4080028d005ed8821c08096d1000280817440d488013c08000e901092080540800137080015100d159003c08000c7a3bf00800208070ed00a984800a0803e09003af880180800115036528805419f59000306e9970000e23d3c4006c0f5b0c00580804e91017214814a0805e0d0233e88366080c55f0001a4802032e52c007e080541301a6b080a208001251b829480582eb3cc017c042efc004208003710a7200800a02a89400382f4c34007018c6840032052d98006001ffd80034579630006203196400a278ec18004e02ece400520a95d8006e,
  0x198e40018026604005491d52c0156080448303c378817c0811e5d0000e084380324d0022608010bb00cf24801a071390003009caa350000108024cb0ca8001c1ea830000c080006b3df93880260c7ad4003a080035f00b478805008012b9009bc8806408116a1000c30802a100003509af1481160800b2d001db0800a023334001808005f300597c80e4022134000c2783ac0042080011508001391698d9003e080207d0043348142759768001a0e93a4003408001b700c7d4806e367d9000100800c8300999080180833a00006d786bc002c01e03400be0800f0700de00800208095ad00086c817a0801e3d00b5588042080427d01159c800426cc0400c0080c6eb004be481d6080268f01979082b808030fb02a620804608005cf007134821e080020b07d278801c0835c930001e0805a7d229c002608000c711132080360647fc001666cbb800681bdf480004,
  0x8020c30007e0802008005270c99e08028080044f00bb50802c25de48004c67e96000380813f07000190821c0587c80036bc8454001c163e840066a4ecf8000e3352c4003c08001df039cac80be0800fbb001a588086080100f2c447c82282faba402520804c0d020138800a08118e500419480420800529002e2080501a7e0001da08001c105bae480107abbcc00600801a2f072d448018080a6cf00027c80900805a850002c48018080265900129c801208005cb002d78800808011c3348608802808009ad10db6880ba080116f03d08c80300800f4d2a864c804e0800e8700142880120a5f54005c08029a701232c801c09b589f00000c807a1830d0006403c4380008085afef000218817e08006d3002f94804a080166d000c28809668076400220807225000a38803c0825807000ea08104173be8003408000fb080033505aa514014081843f0002f88016082c771000054802642b8f0000a28000059f89c4c090,
  0x5c01000200803d3f00f2308034080033b0049388044080db1d0008c0806408001c1016f0880720807a15001674806c22002c012c05c034014c08066eb000314804e0801b91002050801222458400b20800757007de880380804603007838801c080867d0006008030081cc7b0005a0802621b33c003608014e3000bd881c80801223097d68841408027c101885080fac2ff04001e080001d08000b31aaf01001a0808c8900092c800a4f3ed8000608599210001ec8014b9c354002408000d308005f3010d2500780809215008ad480820810d1b0043f8805c080137b0057508060022570000a33d98c017c0e0d74001008001510826ec801808022f7068604803c0801b3100114c80720807991018798819808249fb000708815c080098f02f43081740800265080050300b56902c40800ab56b7cc0801a0879c5b00016480a80801a230cddb4803a08033a3001158800e2644940012080037711db78805a35b1cc00c6080492b01ca98800c23db500028,
  0xe580000420800233610f44800c080020ba6b714800c07ffa40006020940004a08057d3014ef480b4369ba402ca5c4fb00018080005906bd80802a05f3b4005808014e7000b34804e10f0e000b423da98002c023420027c03f728004e04e59c027cb7599c00283b8854003c41b8cc005a080036dd2b148804e044b14000694fef000c8081034500266080103084c00006179454004a080259d0023e08004415ba8003e08001670b8c0480a0080062f00d41c800c08007730166a48074080014b00de14809616b0b002040894865000068804651b3f400740806db7000ba4809a0800c77002b808054091a295000018800208035d5010ff480964f70180208080017b366ac883b408032350051f0805a08008cb002bec80aa023468000412efa000aa0805a77000c148012129f580004080009d74166080066709bc0012,
  0x1e8a001b608001c10d4c4c80020809127000610807e22d9e4003c3a21fc008208025930024a8824e7f6844000c794e9c0022088617f0000c080260800a31001654806a080041b0c4e60803c08047e10132488014099f80001808010b110c1508048081da670001c080129a0cfc003001e8d4005a080a2af000758807c106950005613450c00a20800d21210d6080780800665015d3080be080970f00ec1c8066319398001e62808c00920800af15b731880820800301013ca480540ff18c01400531bc002208001cd546dc8802a0806da5001d4c809808179e300045483e41797a400420823053000f888060d7a5c8002820410800540804be301bab08006080072700c7ec805c1b1c94023a0802cb30b193881f21b4fcc00360801dc502c848801c3221d0001e08000a301d19c80020801d2300a21080400837655000210802408002830195188120080336b0021188084,
  0x80097101104c8062080010f22f0d88052080c5a700027c8042080033700a2c0802a08000df06b27480540fc39c000608002f50245b8804e2f4ec400960ee290010e049d94000610a628001408301810001a080100be500002c080096b1a0c18800403f060000c0800cb90ffac88048080013d00ed1882dc080010143074081b80801613001f3080780800cfb2b74e080420b78a4005a8c0ca800541ee80003f60816a1500038c805257ec7000081dd6e000100802b13060840805456c838000208003f50686b48048080fa2100536c80100800d1f035c7c800e3784480016080358f008e2c8072702f78005a0cc8ac00ae08009a311b3c8800c0705f000120644dc00380801675011234805a085e17500024880a2222c5c03700807d3f00c24c801208007cd120f00802a080060d00551480180800c2f00a74c800e0800db7004960804005f9a0004e081f2e5000ec48192,
  0x816cc10005448216249f6800760830df10000b48036080007f08001a5020731001e08018c100090c801406eda40028080100f2c6e2c801208001337c5ca8801e4b7c5c008a081eee3000348801447c480007002a960002a080513502c7fc807e64c17000a208002f91e363c80d219beb8005a082525300015c80143205e4000608005e702888080160800d790c2d6c80368bed98002643c1bc004e08000a73c2800801208049190436cc800c0802a01004e5c8064080021d080029300b785006c0800f4f051c3c8048086920b0000b480542f4e94004a08008cb0edc28803613f1cc00c40802dd301edec824e0806629000998856a3e58ec004e080429100afa8801c08000e5035520800ca25d18000c08009f5159c90803212b3a4003a0809aeb00b4a8806e08b9f4006c200000588cdfcc048080139d000e5c806a080103f00660080023f7c1c00840b1e3c000a5bae20000c08006d3080083f0020b9004e,
  0x909ea4019e08000c1041978801c08002651087e0801e0820c8f00030c800c94323c00480e643c009e042e80001e02f83400de080496901e308803a080006b07da848026082ae050007a8800c01f3d000a0090245b00003080300802f27082b9080507d0230015c07ce6800cc080a099002ba0826a0804a7d03091c807203bd9800461d190c0042d5c52800720800eb1001e84806089abac00360808281001728809c022470004808000b5080016119b781007e0846a270000fc801e0802ff50448f8806008000a703c2b8806c08003d70092d0808409ff78006e0800a750029e480220812ccb0007c8800c2c2770000c0800bfb027e588048245d78002c080042502d5b08028074760006803389000122cd314003ab84d4801ee603d840174858f64001087bd9c003c080013308001eb00d14d00180650c4002c0bdd7c0088080051117a2f48338,
  0x8001b10168dc800c02790400100800101054504800269c3c80036071f74001205c09800b4080fbc50000e08030ae5d8000280814c23002490802a0802653022e9c80420800ae500a368801a0807f4301024c81e4080c8e3003d14818603303002fc08021d70056088070ca7ef8005a0802fd102c0dc81d4d9f7ac005c07b9ac004208000df06716080340853027000138807a080099b008b1c8036632de8001e20176c00400808a7900c92480e4080229d0012fc80142090a40018080cfb300340c8022413b08000e083b53700013c8012282d280036084048700021480121feb98003a0803db500bf7c806663b688005603d46c011ab1ab9800f49706e0031a40eed400280800fb500efdc8018084f75300017480020581f8004c080032b008f70801e6f88440044081409300177480400ac26c003208002954bf388805204779c0338,
  0x873dd700004882fc187e4000640802b3f035ce8801e080041901833c800e21fe200028033cf0005639dc24001e085daf10001a8811e3c879c007e080357100195080b6080008b080011517fa7d00f60a0261f00000880d6163b6c025e080065500abf0800c0800287100e78800c9e5bc00002759e0c008a0316e8003cd09550000a06d5fc00202b28bc0004080188f013c5c802a080170905af008078080a55b0066308032166124005808013c300386480fe3a790000c608003cb4298d481360801181041f288300080668b0005e8800e26522c00100800d2b284a0c80560804d2900f76080180a5bb0005e095bb850000248014023f0c000c1e0734001004446c0032083e25d000410846e08063e9003d6c808808087a1004ca4802a08016e10411f0803201af0c001c08010af0c45cc801408002cf039e5480180801f49000d7c80360800dfd339970800a04c5fc00d4,
  0x8055ed006b2c806408011fb001c148018379284000608036b905f4188014aebde00196418f5c04d027767c02740800a570192e4813a0801675004d788036080178d18e36c80221207f8000c192390001e195234000e1afca8008808003730c6dc880861c6e1c00109f31a40012080139300211880080809f6d0003e8805803a9c800380800829121e288012022bac002a08030b9000ef08040080015d080025f01d3110066d3fdc4008c6d9cdc00640803b5300369c80147d637400540844fe70001fc82020804fd902f5b081460b3ddc006c848e04004c0803533001e0c81440e5224005a0509b8002a08019790018b48008081cc8b0000c4807e08001cd03746882587b026800701306c800328f49040096080298700813880ac08004eb039fc08026080585d007bd48126080010f4091c882024768bc00681a2544001c08008f910aa548072,
  0x807183003bf480380c27ac003a897078001a08000c70cdf1c8052080179f000a5080a4081237f0002188058082f87f0002e8801e0838d250002dc809604773000200800d55113f3080420833f2900008c85b2033868001e43499c0046083b77f0000c0802a66f60c000841d3ac00220203580042082a0950006e4800c08125db000c6c801e0800119080013717e44100b40d72f800b6080871f0005e4805208038c90130088090080058f0334f88056068d34004e080059501192080a0080049d058ce080e4165558005c080021d00b1a0800a08162ef00027c80800393dc005a080c2110001b88046084829300012c803eab245002b00801a1105541080201bd810006c08000a70a6838803a04bdbc01626bfe20001e0800329004d4c8006081180d00010880320829b8100082c804204ab100004716f2800540423c000260800137172a8c801e51e578001e080067f002fbc8018,
  0xb773c00661e88a800ac0800f0b576540804a08011592b87e480340667ec01220802921002a8080ac5b27080224651b200058c7d9d0000208003b30481348076080fb1700024080c80800409019f30801808014b105a680801c080169f055b18801ea97c34001e080018d7b39f0801e084ec350000b4802a08002596b0c40804e08010f14eab248008080de0b000454811444cf9c003c2cf7ec052608005cf2d9a6880382ae098001608000290c1494c0200377fc0016a188600012080229f12d95c802a09995530000188072080092f0058bc8092258d60002e080008b99e454804403816400e8080201d02691c81a4080cf07004efc818608001a508001df0149890048837b58003c18a050009ea3a78c0018581804004009c1d9700000c811403374400382cbc1c000c59779c00be080074f09aa2880207a183800bad87cdc01ec0800b650070048010,
  0x49ffb000142db5e8004808005950869d880ae1e007c00700800773089364803e0815e1b000ce08070080040996a2c080ba080150b01746c835c08040b7042f2c8418150924000c01b8dc005c032dc4001208001df00785080300800bb969a8b0802808001f3023940800e08042c50082ac8030080043f003d5480189be594000608002dd021778803c233110001218d0cc00220800fa70f8718803c0813ba9000210809c02a7f800180800fe90014588002080955d00d43c802e0800aa90040388104080014b26a3e080ae0805615005be480dcd0e264000e441cb000360800ad90059cc800ac84cf0000608078dd0053c480a20843ab90001e0827008046b100288080c608017d50533948204080563f00260480320806d7b0022288054080055d002f608064080138b004a2882b40813c5d0008b0803c082db510000988004080232f00309080c2080052f07640c802e08000470800287064ef1001808058030004e0806e3db50c0030,
  0x8019511a892080bc0272c8023201ea8c011a292dd00026080408700bb6c8108082cc2100031c807889381c00220d7f40007e0818a49000174807208df24f00006080562928dc00043f57fc0056080279b02a10080280811c770024308008080068303ab20803a0800481003cb4800e606610003601e14c001608000ad1c0bd8803c0800fa30fc300821612882c000e8dd898003c0800a75005440800c0800b650ee3b8801e080036d0075bc80f00800161080082700c3dd02ee0f4b50035e080178d0bfde4800c3f8ab40042080010f06f5b8800e072044000a60082800bc081baaf000e508042080129700679c801e0233f0005e0217bc001e557118003e08514df00038c80c412267c002ad58ca0007e0808dcb00027c80ce827308008808003050083b8800271d2cc002880955c004e081609f001338802c081b4ff0003b080880806751023fa08048,
  0x8065a500a2208006127f7c002e0801fe1019bd8800e10e31c006a0800acf01c488804a02983c009c08001b7009d3c84c008001fd491a9c80680803bad0285ec8004b34fe4005408007370058bc80c02befb4004208009f70697f8806e1557d4001cd08d8c0014054d340036cf42d00016082f92f00009c82d6080010103ee68800801fb9800720805d65002a4c80067da1d80036a7d194003c25693400a6080376100379880060f705c0008080116901e8bc8066080348b08ab2080880276f0016208030ef00359481e0113c340012326868017a09faec0176083b18900047880120d166c002a081b5c30004f080900801517000d90807c08002b304c788801408000fb7392b0800a08008f509c3fc801e348180002008035dd0407c080542bb578002e0801ec1009c3c80560800a61025c108070c85830006e080037303c77c81e611d7d80214,
  0x7149e000464c1db4001eaf4178006e195d0c02a0080004f14b90482560485d00048049e00006008008db06384080180f1a10001a080e2f30011ec800a07be88004261539c001424765400280801bbf10d49c801a08001d302019880220800eef002c6480424ad3f0002a0801da7002514801a0201280046617d0c003c06e4b4003608012370ec9e88096608a3c00a808145c000e08267490004c0807e0802f4d08ca148142080281b0834c080aa083e5510005bc801c08004250db09c80da08099ad00058080d885709000120bda04100000483220802225004578805430a7400054d393c80098227d2800303b02d800d83a5998008808458800a8618e580030083658005a0822d51000d5c8020875bdc02bc08006070b3cac8002080178d0017a8809a04c884000e084456f0001a88016ce60340026,
  0x63ca98034408001a304e70080409d8a80005408032f308e5d88018080933d008ad8803e08151db002654805850ae64002413d31c0018080201b0b4a44805a08026c300477080120a28dc005a08002690425b88120080023908002d7053299005014357800900800c110038088028a39cf8016e0804b3b00045c82de094e1000600804945031450804206aaec00305aecec001c5160e4002c7b579400060800293007990800408010515449c880547f92600090080af8b000a80845e08001fd00c274809a08005092a339080620906ac001c746db4003c08001c10247d480440801d99010cf4805e08069e300064880960804e17000da48032305de8001c038310008c08000a716ded8801209295c00100800815bc8c448158573664018620015800f6080051523a25c803c08082c700b3548022080122b023fd08018035820006e3e8c34000a05d0900008,
  0x144a0800607e1c3802f6185e9c00824f3e4801be0806a4b002f3c807e081414100019080223e700c00300800185ae1d94801e31fb3000ce080281f0006748070080089b00b2d480c61b8298014c081216d00055080280800683004b008026080ebb7000274802e08011ab194478805007c148004e083686b00055c800a388ea800c802a818016e0805441013e7482dc08006170074cc805217fc40001e6f2b140044080549d0359bc80fc085ce4300019480480857a1300002c800a1bc4e0000e08ec540040087c571000084802408000a7142c448018080014b00f5c48066080169700270080567d9ac4007608a7d71000018806e028b4c003402b584008408091610004a480620809c2f00a028839601a08c00ae169cf0000c2919080030080a26b000238800a62d90c000c6f411c007208003972c0058802414880000320802905034d5c800a,
  0x8035c30691d08042080025100672480c40800463011694800e0a0cb8007202c2dc0012726a00014202a00c0012081193300016880140c1ed000040801b65005598801a03136c005408b560100002c801e0802e790696d0801808003ad0081a0813c0800251007c98800e075c94007e054df0002e080037104ea5c8026080a40f000ec8802a08ef645000014810c080022300d19481640ba2a400280b05740170080a90700084480fa08056f300585080785088600350082e92b000140812008000e95c4c80800a0ce0c40006080b9ad000420800e25a5b4000403548400081d612c002208006c5008118804201a1e4002a080059f004f508044086b77700011881ea0404ac006208001d312e810808214d984002c0bfb93b0000048178080152500185480360838b0f00004880621e58840054080d7090006ec815c0804fa503b7ac80343565a4000e1c7c50004c,
  0x80006b04134080e00801b59005380823e096993d00000c807a0807f19000670804008af9000cca91d78008a0af62c01740804dd70013bc800c77769c0006080004f08000ad2cdeb900080273e8001e0805fc5000664800c08287f50000648030080321700781c80ba081b27d0000e08090080244300b380839c08000c7035cd88070080120d006618808c55f130015027a5100072080163900100c8018081091b0018ac809a23a048001e05bac4002608000350694608004480348000608003fb00dee480902a6c9c004a08062a500027880160801a8700e6dc80fc02f964001a0378400046309c6c0056028c48001e0363ac021a18be98020a229044000608008f9019fc885a2080067f0099f4803a08102790003c0800c08011ef0039d8802008a61c30000b880128bda34002a0800503020bd08022080a759004d4c800c08000c703a23c805a2d32a0008c2bf6d8000c,
  0x37d8401023ff9100052cb898c016808009552fe824803201e988035e080197900135c83a208056ff0300a88170080dc3900093880040802e2501f170802c1230980016c4494c004a08007c30062a8801c01c0e000025cbae4008a0805149005e48803408000b5080021d079f21003c604ea8004a080add10022f480340800f25002c4c8036080009501c440801415e648004206692c002a01a5c0009c0801471268be88258080467b000818802808a3b17000018803e8cf1f40216080187f0749e0804c3b85a8003e080020b0081bc801006decc00060804091034c20805408006fb02b0c880060d2144001805309400c004f8e4004e083b9230000608002080083371ad7c80b208a83af00001880aa31cba400840805c6f00053c814a083e9170002a8821a09e75af00000c802a0800049074040802001dc0000280802905005f1080120800359004f74807ad927d800ac,
  0x27f26400ea08103c300237080303e0df00050171b50004e04116400be08036070004c8800c08000f1029b8080543bc6b8000e08433f90004dc800c08059750010f48070080305b025f5c800cae8a24000e08006fd002dd080040812e0b001f088002080110500221c804208000970460008004c50628000645a0ec005a080944b002b98800808cc3800641391a0004808011d7454a7080200521500046d9ec6c001a08005ad004a50807e353804002e34cd5800b61742cc007e080546d028bb080d622ece4055825362c003c080ca3900297c80a8c31bb400060800a6301dca0806224adcc00660a2edbb00001080ae7866f4001605b15800861cedac0030092744005ab28d78001208034f1000ba4806c08008ef1b293c803c06097c002a080c595003ca0800c080cfcd0003b8800c080009708001c1019f910022027174005c,
  0x8011a710ccc480100ed03c0006031710007e394c5c004e0805f990006a8800e0849dab00004c800a032d18001a0806cfd00c40c802a039ee0008e0806ae70025148062080008308004c1021e81005a0213a400b2080a8fd000e58803808022e10007e8802e0800c410615e4801447ec1c00720802ee7001ff085f8080fd6f00012080606e6ca0004810db50002c2895e800880800053032a78800c08001010800257010a11003208212650000d48024540364003c15d4b40064051864009001cb54026a0800b65004bf0800208030230115b480120801f75020a088034080002508000e90c65a100020b2bac003a08016ed0c18a880140802831001640801e0e420c001e080a5c5000ab88012ba21740034adaaa4001a08035770410188082080164f00e64c8018034d34054c0814bc006608000c1020670811c3f97a80018080012528ed78800c0800a214d4d108054021ce80022,
  0x802db500f8548006080668b001ca0800a080281f0085748026080cac3001d008048080031d59f7d0804e24e704004e0489b800306b83880006084aec3000434803608050930007608016080332b00c42c813a08007731ad9408024078988001867ab480028081d5e500031880500804eb500bfd88006308fcc00460800989021fc0805c087c49f00003880c6083476b0002448658051d1400260887277000080801c080085d005d48801e1fa3c400621d14b80036020da4002465aea4006003709c0018049c0c002a175610000c080eb0100014880d00b4708004e30119400140201a40004081f47100039c806008a234003c080e43b000b4c80c037d19c002c0608b4004c08005290540248314083ffc0478080116313d15480f80800445024d4c8130035d3c0036080019908004190337b1000e524584003a03ad4000e008016c3009d008012,
  0x80121f009c9080080886a25000080802a10b184005418391400060801639001f188018053e78005401a320003c080835100a77880340800427128f40800c174a68000826dab8000a08005ab0303cc8002352d8000482e01900012038d1400460c2640002084b300001e0831ead0004548064392784002c675614006667ec88006c08001f322f000801801db10010c0810d3500160880d40800b9b075830804e0815443000c94808a0624a0004c0244f8009209a5f3d0000148072a365400004029e68000c08014b11c25a08068d22db0013e3a47ac001e08066b5000b3880284f7988021001cae801cec9e6c40294080006b041a5481e00806fd300042c80c67d77380018075798001a0800fb500517c80220ec670000e01b604000c080a34900d5ac8076084fbd100003080200806e7b004c908012,
  0x985280156178a5c002402adb400be027fd800268fcc9c002204bfd8002408006a300291080180800a992ec080803008000c5a190a0803c081a663000e88800ead93540028080f94007e0805bf1001a40809808085f900b870801603e57400ba0807393000c3080540813b1d003ac8802c087d3e90000b080a008001c108004a3020f710038d185400028cc75f0029c567038011e0800751c40d648216080309106fab0823608012532576cc805a2dd690001e59cb9c004204bf700024080b15b001a1880220be584007e08000ef08000fb029bf9000c0800133065cd0809c08001852df9a88002023bcc002a08002f9638140801e0f554c0012080161300e920805422232800460ba63c00060800a9326f8e080620809509000b74800a080427d0144788020087b6800400802875001b1880ba08000d30198848228d0d6c405e805f19c01200800b2d42c6548012,
  0xdbdec002a0800257216ab080080a202000060801c09022c3c81260800eb711a6288004080001d080041913200100380d5c1000180211a00048080009708002cf0611f1004208188a500071c8064080010f01386c803208009f501cca080121f9f9c0034080350900d8cc817c04354400160787500038080020b05a100805e08051a700818481f297356001aca93fd800480b5b0800360801003003d3480300801b59006764802a08011f5069478800a080006b021054806208093e5000f80802a0838f710001e48018078f5c00cc08a4a9d00009480be082af91000318810208000e908002590a6195002a0800061080025105133100240c4bd801b008019db00679880080810dcb001dc880ba5e7a34027c12f764005a08047e1003458800c0813bb3002320802e080083f007efc801e103b18003608556d9000054800606f690002a01e9240014080566b031eac81600802197000ccc8050080066500ebe4813e088fb5700002882a0,
  0x81292f000ed08200b644900006981afc002a0aea300010cc5f7000060e9c7c00560ba2480102081e36d00072482e608006fb0045d880e45403c000962eb6b40168,
]

theorem S0 : RSFrame.seg 52065082000000 52065082997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015155155555415545555554555545555505145555555515555545545545555155555155545555144554105145155554555550515154555545155545555455555555555155545145155515555555444515455555555155554545145505555545555555555555555505155545155555545545154115555555554555555155555555155555555145155554555155555545555555554555155155105555555555555555555555545554554554555555515555555555155555555555555555555155145555555555555555545555555544555555555555555555515555555555555555515555545555504555555545555555555555155555555555555555555555555555555555555555555555554555155555555555555555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065081991808 0x0 D0 7509 = true := by decide +kernel

theorem F : RSFrame.finOK 52065082000000 52065083000000 52065082997452 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015155155555415545555554555545555505145555555515555545545545555155555155545555144554105145155554555550515154555545155545555455555555555155545145155515555555444515455555555155554545145505555545555555555555555505155545155555545545154115555555554555555155555555155555555145155554555155555545555555554555155155105555555555555555555555545554554554555555515555555555155555555555555555555155145555555555555555545555555544555555555555555555515555555555555555515555545555504555555545555555555555155555555555555555555555555555555555555555555555554555155555555555555555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065082 * 1000000 ≤ n → n < 52065083 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065082000000 52065081991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065082 <= b) (hhi : b < 52065083) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065082 52065083 RSData.cov b hb hlo hhi
