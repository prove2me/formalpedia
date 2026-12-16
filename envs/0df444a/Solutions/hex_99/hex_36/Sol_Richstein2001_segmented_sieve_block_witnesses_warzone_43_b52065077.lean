-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065077
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:21.222796+00:00
-- url     : https://prove2.me/submissions/2898ffb4-48a6-4c49-a864-5e54b4b05b64

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065077. Every even n in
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
  0x2ab314000408e62c00140dd2b401ae081363f00019880080801d710012e8801c0800d0f0029d0802a5322e40050097c34013808000a703aa9c849ecd471000a60808fd50001a4806608df58b00001880aa080e2c1001e5c80d822a60c000408030bf0016ec807e0809b2f0005108032916264003c39aa3c00180ca5f9d0000048010764a84000c14b0a4001e048210000c0228d8004808000df03f528810a081ed4008a08009f507334080f00805e3900baa08022046d4c000c9b95bc00f00877b1f0000248032080bd35001c408006081c5e900053c80520801ca30448b080201354f0007e08031090466f480841cf3fc003a0800115080017f0544990012081b9fb001dac801e0801ac90e929880060800b0304dd84805a2acf78001808010210874f8803c0800ffd022a7080b45fb038000c08007e10e05b0804a06206c003a42dcc80012080041b947dfc9636,
  0x800b5d0192b88258080017b01ab48801c08000b508001016731d1003c01b648008a05a60c001a0800137080018502c3b1001e08011e7002d2c80a01ba9bc004202fdf0002a01a3340012080ace700043880081d81a8004803a6d8000a03f3cc002a04a4f0000c1383480012080127300b42480200801b3100149c802802580c004a0800641002630805e0807e9b00023482ee2c81b8018c08003a11768e080141bc5a80052080025900b694800e800c4800a00f9d980042d5c3840032080008b02e9f0802a041a1c008209cef130000188024080236b001c5083e4139cf8000e0800a7b750f8c80420804b1f0019e8803cd4b730002811bf8000560802ae30019b4801e35f8180096021e44005a12ddd800180802eb7000ea880c417ca00017008004fd003be0811e135594007208009ef0ffc00803c08010850358c8801a0e396c0018,
  0x800595017d7880c208078a100bd8c80642e6164003608000671f1d90c00208000c108002c5031c4d007e08028df0c5e90806602485c001208000ad08000b5a328c100044cfd2800540800eb101809080d808003470313e08044080006513de588114082f6830000708150080f0770011f082bc0800641007ea880741231d000182ad90000100800f0d0032a080b4080958001e07b1ec016a0800f7f0d4e2880069f2eac00180b9ef6f0000048064032cf4000603c64800020800409214e2c80040327b400c6049a4000a80803497000870816a0800c5f00124c8286080503f00075080020252c400280884c3500003c8044029c24008e0214f8000c37a5800150080020b070aa0800e093304001008028f7009ec480ae109ab8008008d195f00002880fa09216c000e25bdd800180821059000ae880180401a8018c0e774000c008008dd00974080520801b6500135c8302,
  0x3ec2c038a93d960003a080336700d2cc802a029568005c4cf8e0002e080016108c3f480480800083080034702646d002a080092b43ec6080d2080093502e974800c08047dd000cfc80265707a80012080cce5008264801e4d0828003c0800223277900800408057130053888018080016f009a088024080062b4a7780807e08361c001261ef60002c08001cf01292880281de488003e0a466c00b240207800240803edb006330801e20d42c0006080009d512ce8802608003a1005ca4807e049100000a08005ad29de048024081b8db000144803802f95400480a2424003408036ad00141c809e0803a13003a00806a20c0940132080048b1c2588810206ae6c03cc08b1389000024812008006cd004aac81645975bc0004080e0950000fc80140800a392cc06c802e0b1fd8000e0c9b1d3000004804e4bcda0001e10b094000c080275f04ab84801e0804a6b026f308034,
  0x6d5f98002e0816a4100155480e60802b99009bf081c008039a100cc30818803e620000408000a701ccf88014080002f08000e33fabd10010080230b002a3080440932f8004208000fb22a1048126081fc330003888022080bc1d0011c480781525440012080826f000960816a080446f00223c8028489d8c0020080207d001e9481504e2b7c01680517fc00303e49d4019c4e83c40002080006d07f4f080700c4c5000900850d7700009081f408003a100d80880b80c6f78008406219002a89110c0000a080183b0035f4801e049650000808003df006ee08006080099b0204dc802808000ef1ea3448048206fac007845c9b400320366a0001820e7b0002e080b819006aa4801e085b57900007880020805c4700059c8048be4ce400220800e9503df80805a1b9bc4008c0802add0b989c81500803e290007ac80fa0994e000a4080023b080046900c3690006084a5f700031c830c,
  0xa35d000040806f8f001308805a1faebc0006655728031204ad5400606db99c005a08004ffbbafd081860914ba700003c810e12040800a408024bb002fe080960804fd900040480940bfc9402d805657c00180aa18c0024080023b2d98e4803a09ab900002080150514f794801804e9a4004e504b60000602db6c003c08004812e100c80280218dc00240800b9b0a2d2c800e01d00800040831cc90000608038082c01700017080060812c5300028c82ca08012bf005990801e08259490000bc801e0800d8500a56880040a24500006080294700b7e4805c2dcb0c005ada991800fa81c504001e18337800d2080033b01037480aa024d10005a0c202400d6082b3d5000150801a0d618c021c0800bdd436dcc801608532b10001f8802a04acac005a08005db0e60d081bc0e9ce8009c0800107080010f0b2141000608011fb0a125c800e,
  0x28e3c000608031190603a8806e0805f470003f480240801b370b7b9c8366080474b000b18807c08347170001b08054092aa8000208041bd0042a4802a0802e330638508034bedb980008080075500fc68801c1528e000120801c190f50c4801a0815ee90027f88010080052f02e8d880980427a8003a0802a6500fb04803c0800a6100846c801e22335000200800f53003a90801e082069b000bfc804c086e8c002c08806d5000044800a080154101a5b08048026280000608017330588cc80c6089c1250000488132080011902b95c82a20800b03011ec0814a08021dd012a6480a0080037308003f101772500ae5821b0018e09656cb00001482280801b2500257c802e094ffed000018801806cc180024c155d000060800397013f8c801a0807b9b00023080040800335028a88800808b4617000058811a0c91b4001208034010478a0801010c50000389722300028080166f00b940801e080122b00462c8014080062bcd3c4c8036,
  0x86e54c00fc239e0c027a0801dc5002478804409b1483000010800a295dac0008083139700006480040807e2900240c802408013f9029694802c08801c005866f3240020080247900c5a4800404eaec003204a188001608003fd008afc80620bcc08002208001b731c434807e2b102800360802e6f03ae5480c01e92dc0126080010d080051b0177c1000651aee4015e0a40f43000008811e080178d03bc04803e1fab40037c08004cf007d8880cc24b6d000ea08005ab0064d48084628cec00500801a931e5614801e08005f3002e2880540800d3f269650803408016db014d488012041664002c04a08400a60800eb7007b6080020804e1901e424801208005cb035ee8803c0801e8f04b9808024080060d002c188064080e4310002108042080002f0800053c3b9dd0008080524b00407c803c04640c004804e9bc05f4080022d008f9c800a6e9478003c0853b070002a080a8064a700006,
  0x83118d0002a8807c07b180004a0846a650000d480ac08001eb04be4c80088b8b8c001604945800147b36d000300800c95158a50801608202a5001644806c080110b2171c480149e6dc4002a01f6d0003608024d70450bc804c037014004a081b89f00018880227e0b4c0066030f4800200801949002728801e275c5c00600800aed012ff481a4080cbe9003d948354080204d0073dc8004092739100000c804a04ab60007c08a2f1d000018847008eee800c4944280000608030ef00378c80320800e4b052f3080280800043080ac08014942898001c08004e10074a0801e0c900c002a069e10003c506478004e53868c0014080609d01346c80660808bdb006fb880040800853003b408014024da8008a31fcc4003a06ba30005c080ede30050d880e802263800f01c138800120b5ddc009e08004c7418d6881380801c4500f818838a,
  0x80769f00232c80280829a01000264803c4e0b3400200800e350073f48024080035f0a2364800c13738c001c52173c0002080012502c180801c0805dc700d18880ae021ce4001a0e0ee8002a073394001c08028bb0042cc8020163b94013e0800115016f3080c00819f15000790801208012790173a480360443200090082e1a10003408034080018d357ca8813a30b464010e06a718002e71af0c011608523a3000040832e30c23402d008006790023ac800c4283f400060800b510014a08008083ee4b0001f0804801f40000121a1ee4000635ab30000408000b3080018501732900420800be9005b748008049064001e23436800161b54fc008c08002d71e4ffc80540800d8d10fe5c800a0af8a8030c1c332001aa08004a34cfa9480060800833015180800e0800b03060e2480100803c170199748014080010704009c800c82806400a8171344001e,
  0x80041b079530806e208d8c001c07d1fc000c655ddc002c0804cf100091c800478fb1c00b61171480058082dd330000d881d60715c400820a303806d808037df000a988012094a0400260800443006ab880460ddd24000e08008dd09f67080187a6c80000c1000097042838800c08017230101508058305ca00012080073701a5748060270ec40008b6df940030080026b4b5ec48028080152b0021fc8032080112d00ee48801627354c002a1df208000608018130275c48032080565d0006b8801c0d6530001a08adc3300007c801c6043bc00b0080150b006d84808e08251290007f8802c08049e102a310838e08343f3000054830691d47800868435cc03220802a2f0a7298805408002bd02f5b0800e080221b001a4480126aabd0001608002a500732c8014bf1d3400306cda2c00122fcf08003c08b8a170000808096080035500cac48018,
  0x800b5d005cc48026084a3a7000128800c0265f0009403a4b8000c097dd000802202d0001008084f70018f08036712944000c08002c5007ac481a401bdd4004e0800133015288807e07d394005c590f9c003aab384000140800bb7001ad8804008002e74094e880140a19900052080006db1defc808c08fbf400d23b7c5000605fcd5001ec08030d7000748840e08007f7002224802a08e078005808000c1083fb8806c031f80005a09ad8ed00000c802008009ef03578c800c08000c5080033d031e8d00640800829007464805602dd00014a080085d0040648046035760008c0800dfd0272388022080281b002424804e08015b5002148803008040f9018078800e08014d501649c803a100000d080009d2d66a9013808185cb00013880a2053184005005081c00dc5b4784003808001010823ac801201e418000409408a3000030808c09b92db000008801e0812deb00052c8016,
  0x84094f0000c880180814699003848804015a638001e0c8de4003608003d73464a0805c081833d000368802804555800080860be3000248802a080146f00180480306eb13c002a616300001c05f6e8000c0800089039ab0801808070a5000d80802a0805f5700d41c8020080015b08007370141ad003c08005cfcb1a7c81846ec2ec0036080078b0cf0008008080187d001430804c081365b0001c881a428ea500056097db0f00001c810e0800283757f288310080c51d0003d882b41b92c0001801cc3000240800a6f0848c88028089b07b000078805c05f24000166efd540030080f72d002acc8020d281a40004cf008400600800d01001314801e0804c79001e308044080184303684881c00801bd7001ab88008080026b207f28804210bee40012bcddd0005853250001380807de90009308512a87ba40064080011508002bd018d45005a08003a108ab10800e0b24ec007208016ed000a90802e,
  0xf51f401840800c950043ec808408098410005dc80120802b8d000a988048080064900a578803c544d40002608010c10520248022da4c9000240804253019188801a084a2f3000224800a01dd6000060801b9111ac9c803208009fd0d24108120080b7290005b0800608003f5029df4801202644000760800cb90fe57480121190d000600b625000722981f400c8081690300027481000690fc02de08001510800779010dc103ca0a29f9f00000c801850c64c002a08063d9000828803c8b023000080808843000c208042080a52b0009f4805e3c22e000083376100022054624007e08005c9085110800e08000b3080013304e735001008031c700774c802005a89c003a08005bf0d5de080fc3460380080225bc8000c1a3a70009c08000e9080060702916900a2080032b0178cc80d608003e50179288150082e50100007880ae0865f05000084857207c9580034080013d012de0800e0801ee30192648006,
  0x802f7503de3c80bc080178d0053b48054c15eb40048a414ac001c0804325048b04805a080044f0681a8809e27b4c4000401cfbc005a04557000260f0494001c0800f47001b6c801885e324007414d6740096113938001c080028d0636908048080041b09cea0814c66ffe800100a64e8005c0f38900048080033b0062608364080b867002c8883781475e8016852783800560800bb7021a2480280803a15004e6c801a080006d1af4c880700808a190012a8800608008a500213c800ec711a0000a08001f308003f50088d50062062ea800287d5488003c08001bb036d8080260800e57025d5c8040336b0400080740a40072083d381000040801c08016cf00a90880c80801367000e18800a0811a5f004d0480084ef82c0004147c6c004a08005d50ef0788060080144504ad28841a07d6240276080066549427880600e8a0800e4080115f00ee30802a,
  0x2cb24000c080615500028c8078080100f0ee67c801e08010b1001f30801c450f78004808005b353f238801402aaa000305d6c80003c08000b508008c301383901ec164b7001c26f1c5400be08700cd000150801e081819d0005f480120cc870002609e673d000014803c094917f000014805e08002b30126308018080b71d000f608108750cf001220a14bc006a080204708e5d883bc0830635000080803a0b2344003208001f72c231880701c5978000e08043570004b48034080079d07b9e480d2080039700b22080020804c07001424802e0800841009540808c0807879001c5880280800407066168808c080011962bb4080180802e25003c70801cbc4fa8002c08018a70d7c008262a9a76c02100801163005274802608003dfad33b0800c082b14d000128802e08000490461348014080058f0290d48060b378540010390774002008028f70651ac801ebe2a1800120b516c00120fc55004c6,
  0x80026903d0008048bebc1000040812889003438801a3d105c0054080f6cb00011c800c0801ae300580c8030d52eb40022027b7000247cc90800b008012470010d8800408f5afd000060800613cf5c017c0a9b4c02260800905208bf0809c02302800180801a8900a4b8801a080078b0058ac80226579f0007e0893dc00263024980028071628000c0800053080033b03bc41000e04ba9c00b2080028719a940808a33af2c027e08352c10000d080ae0868f4d00004c801c3fb934000812db74004c08000a303ab0c81340803541000ddc807e0801147046b7080be14954400380430f4001e0812d6f00137880e40f25a001ba080031d07c97480900802149000c0c800208070f900651880400a7ec800080889831000098802e0583740002088ab7b0000c8802806277800d22fd4ec0168034b0c033e0800e5d00aac8808e11bc5c0014,
  0x8051a1032ee0801a08035ef003f3480be076c5002c60803c6b0014148070080015b080083f00c9b50006082c5fd00076880060873cc005a7c045803740a8dd00016080fc73003da480309ea0b400140b3594000a08047cb000c78801a080137b03614c8040080da290020ac8018694c8c00b059051c000aa830f0004a0801b5900163c80160e67f000188c3640001e080e2f300522c8002080393d000500807c08818800625a6afc00780f291403960892d800de05984c010608107fb0004208054121c98002a13bc6c0008948f94005e0846727000138800232c6a4006408008e104f5fc814a3ffb5802b80873f2b0001688026080031d0f4d7480241716f40006899e7800286f1788001408011c5274d90804053ac30002c080050300431880280800bdd01f7b8809869930800dc08003fb07dbe0803c08028c10b7c788494,
  0x80040f00dcbc803201a350001c080069d740d4880781da438000c08001996d5630804a9b0bfc002a0801ad7000fc880c09d5e7800240800b296802a08018081ac5f000dd0800a084fe530001bc80021ce3b800d81367a8004008002dd1e89e8800e080007108000c50ca17500541ec3c4001208002a532a2808022081ab43000a5c802c02149c006663a0d800b808000bf332f8880140803e87020480800a0bdc0c000e134b900070082662f0000f0823012ff7002aa0807853001a1c816a36377801b4270d80000e080c4010016548058080e98f0067bc80e6133d68000c08009250aa270803a07b684000c080210d00144c80780a632c004408001df007da4801609a6e000b00535c000cc48b2880028082075900019880240800e9b004dd080080800d8711b900804808010030073f08028ca3320008004ece0001008004632a2d00806c08007550ea6188084,
  0x69cc40016080230303c870801208095bd002fc4807e08019310032d0800e1163fc000a0800b574dc1c0802406211800180803dcf009468800602189400c608fc2c500003080a80270600014080b7d30002f8801e0a1a4d70000148162026008055e0812c2f003c7480d215c1b800f008088f3001418802e04d664003008005ad02a29480608a360c00180b4b3400080802777000f648046080044909e61081684a98e000181051500062033d54003423901c005415d0bc000608007db67605080240800d0f02f9b8800804d818000a1a0a24000e08575bf0000988010081f951000228805adb5244000c08001250fc06c804a08107cb0013a88028812e98006c08000a30f8e20803805e5d00064204c780056679414003a1e5fb8042c7c83f0004808021130c0ae084ce01f44c00025c71c0002e953a6c0018,
  0xe31b802a604e32c02ce1d1ea000022f0fbc0078080222b000dfc803c08329ed00006480520801115097d70803008001011d7270802a39bea40006232230003ebd0164004008008ef011b8c800608004814ff03880440ae080001e050ac4005456a3dc00460827347000570804408003c70d56888108c73b8800d0280a58016404bc70002808002ef0800821007a4100021c76540028b6c6dc000804804c00660803a5b000af08028081b5510003c0803c080281b00c288804e07af3400020b81c8018a08008ada7805c80440811be1002a3480e808065ad01443c847c357a04002a34c550001c0800c77014e988020080844f002b28801e080686b009df480d0097ce5500000c80ce080154902c4808018081d813001010810c2a8e38002c3b51e0001c080002f16aa7880123084b400c8b257dc003a0e6b80003803491000ea,
  0x9456c002a08002cf0a2990802a0fec1c00240dc0a400501605a4001608002a101d9e8802c197ed0007c08037750005b880e6175f54000c07b7dc002a0804513005080801e3a883c001608022030009488018080181d000df8806e03d31c00420807d3f001bc8805a05e5dc006a080003d362400804a2e765400be080134901587080d804bb400050673d60000a0800bb70071ac802a1c0a5801465d264401806df96c001c47304c000c08b134008ac274c804466364f400dc08017b901bb4c8056035278003a080305901776c80420800a1f120ea0801a08091450004c480a201d69800600b031ed000008804008028d5000a98801212cec4001e0800b7b093378800c080861700021080a24543bc00260800599004ca0804e080085145b0b4806442c4bc00329df23801f8c484a800dc080101f5064908134,
  0x8065c5000dec803c08001150232748006079e1800b4050580003c087b8800720801183004adc807404088c002a115aa800841e89e0001e080026b011d94826e09ba18001a08fd2c006408000950b5914806e08043cf000730851c08033b9000f588048080015b0800175021779007889208800a8ae74d8000a26391c00360800a9700af38800cd43a9000307985700098083602b0002c080420802e570018ec80165915100060080010d0fae9080780800d210062a0802a08001eb0a422c80b608002ef006ca0806a092da2d0000248024080c1db00969c80388c4f4c009608001af180448801e080148d2e999c8022043728000e039ed400a02e1d84010a080beb500a148801008000e901ee88803008001f7007e488032082d6f1000694820a6dd800027a32e47c018608021c100300080b0032d2000220ce2bc003008008531266cc80744ac8e40028,
  0x707fac00180800d4f013224803c024aec0084080139f002ea4800e081e241000430804208034d301534c801808046130029b4810808010f13d40fc8142166ae80030080336b0036188036080413502783480d40804d270003bc80d8080017b8775bc819808051070349dc804c7730dc010a316c580052091b3c000608003fd006cd8800e08065a10003dc802a038a88019608492cb00012c807a080169f0034d8803028b928003608366d300077c80101e981c00540248f4004e314bf8008a080016f287a6c82be0800a3d08512880080748d800fc080102b0016c0806008020fb02cf80805a0803335010abc805e080004314f430803014217002ac08001bb0e0d1882ca080db6700455480c044f0340002083da0f000040800c0800c6100a838804208133c30006a4806c084ab1b0000348004080228701aa0c80023c4840004e0800607020164800a5d5eb0007408025310125d88036080fbc0028,
  0x8011a100e2d4804208000e3080010101e6a900da08038c9001a8480a60802b6901873880182ae1180030223a580012080086900d8fc8006059b080026080004f0bcefc801e08000bf19130080ac0ef11800d808044d70018d8810409a8d004ea253d1c004808002f9af69148048724bb4001208043a90133f8805a08003a100a104803c08151750003fc805cad558c0042210190001008008590160b080120800d1302b134800808f3b5d00001480220cde180050080ca75002978803c0800f4f0037408060023000002201c11c01b20ad8c2f000008800644068c0006170d40002208e695900006c8012080b3270001f8801a13bbfc0036085755f000158805a55240c0078080233302d0a483de3ae7280402087ae4000a08002c50870c0802a8f154c00140dc67c003c0800061080008914468d00040d08240006057a08002a03d4ac00060b7af8007e,
  0x1dae9c000c080010d05ed5480060800175009b00802a080c3830004fc8088081dd9b0002f48072083361d0006a88026023bf4001e1ed250005804968001dc08000430800095042999016682452c011035a67c021a080019991d26880060aaad8f00000c801a091c1bf00003880540800107080025903f8c1003c01e8c8005a080ea6d000a94802e082bd2900049881aa0800a393263c4803008362c3000144806e080277f0e22b880222507ac0012080002f05eec08020080064d418900800a0800d2106a38c80c0080042d16311c80f8256a9c00d218ae6801200810f7b0006b8804e0800bb708245c8052080079f7819c8827e0805245000ff4825e9941e0003a21a4c400300801c2b00693c800823a32c007c0804b59024ce480963566b8002408001b10b0730805a8c1e7c00544dc43c0024080467f010f5c800c02e9140036c145980014080fa7b000100806a7e5acc001814c58c0018,
  0x804d33000c48803e4289a4002e0800869203280802c0b66bf3000008805e028824002c20846c000a080002905f1008006080144d000e948050081514002a40d80000900817fcb0014e0806c59fd880082079854001208007db15b760803008007ed4d388080e65f3e84010608005bf0a02a8806c080add10005d08002058e4400ac22cddc01fa67a68000c4022ae80140080038f041c48807c080049300888082f001e320006408013670290b880c8074068003ca582f0000c11bd48002a7d84ec00d008630a3000024804e03d248002a080492b0004bc800608028db02d558800e08005bf02bcf480460800ab51a44e0801e0800fa3004fa4801e080428501a8f8803e08184eb0001b480580803a13004134812208003fd005be88154080003515f390820a05c70c004e08017f3277ce08050031ac0004c0805deb00238880b008039b30044f8801008006790288488002,
  0x11f3040002ce7a70001e08010b101456480360a14e8000427dd40001ec97a94007811e31401aa08453bb0000c08018080e1fd000150810aa6af74003a0802a7307855880260801f99003e6c80160250500060d34c70001ea1c16c0014ba7b2c001008021dd03c5ac808008071fb0002fc802a08009ef0b1f98805e2758ec002c0805d650035b4805843fddc006c08038cf000ad480aa03300800a2080026b015554864c029b8c01400800a3900253c804249389800160332ac00c824269c00760800dc70247808018187d70001202b14c005406c6b400300800161051ec4802406d02c00d208004ff0071b8802c0803103002b60800c0800aab001c88808808358fd000078802004662800100809319001a2880383e7ae8005422424000ba04eb5c00046964ec00148a8ffc000c4cfe8c0016,
  0x80059f005b708012c10a84005415d1cc0022082cd290000c0807413bb980046080008b08003b304b87d0026080f017000b808166188db4007a27dc40003a08001bb08001d304070500121f9d28014c080009702d7d0801803812000360800e7d049334800a0800295013e60800c1a57e8000ec82a5c006407bd440078331ca401b6080095506bbc880020868db900019c801808042dd000c8c809a08000170aaee080500800151690e808058080006b1ef4b0804a564e5c009a04eb280254155da000c408000534a053880720802beb00a3a480869e8eb8001e04742c0010084804000608002a1060180803208091c90002bc8306080f77300011081260293bc00100804aef03d62c803c080ecbf002304803c089ad4b00005480a811346c001208008e9da91c080f00800abd15072080da0801aa702faac800c09bbba900001480220e595000600672f0004808009490036008006,
  0x8738550000a480240801ae302af2c806c6daedc008a0800a75012e3080cc08006490243f88024080058f39fa30801c026838002c0802029003a60803408048b900a1e8800e4ace04001e08000b308003f501642100a0262920002407e348003c5c2620000808001af0e78f0801602fcac0054136c7400500803d3702b34c80be10d9a0001e0359f4002c601574003c0802737001e048042080d8fb00149080100804ec1011190801237d52c0020943244004008272570006fc804208001254159c8838a0cd08c003e0361d8004e08005773776d48090080062f00a2dc809a3a12080018c33eb8014c0266c00220025b000108065df0006608001a505be24804208000a308001af027ba1000c5017380014279920005a080007f0e0e6c801e080041b009d10803008e7287000050802208004fd01353c8012081ef77000c18809e1e8c14018686cc200408,
  0x8b2bc500004c804645e22000320be79c70000048072032d58001e08314990000c4805808008db5070e48050080015b248d94802a312db8004c0280e001b00800223007f80825224ae6c0342083e2c700019880920862f9900023c80960801073000ef8802808009f5002658800e086d87300007c8064080245f002c1c801a0800301061e208006a96dd40084034c64000c0699f4000608007c9210908800c12b87000ca081c6130001748014080b71d000584806012d7fc001c080094f87fdbc802c08004a30ae56c80be71bf68003030e418000e1a3e7c001c01d00400080802fdd003214802a055a90003a0800e5701476c8008080013900f764800c046d0c00703edc2402000805fb3001fac803a08001b700d740801a0301cc00820800bfb011da88042b6898c054e082150f0000b8802447c6e0005a60a8a4001019cd7c00180a9edcb00000c808c,
  0x34050000608009ef0022148032059140005e08003a1019b24807e01b5b8007e08001010ff38480aa08009f703a7c8811a03ecbc004c08022e1001974800208075b9016aa88040083db970004f8803c080385300ce708012234f840042670308002c0800fb3002ff080a20808243002534802808013df0b92ec804205e2180084564f30000c078be8002408001512dfff0804a235984009a0801ea1016038801808001e704723880803ef468016202f62c02ec7c3f2c00240806a69000eac802a9d38c0002c080151f001e888004046da00048080023b08006a3006bd100903cd65000440800f07005278800c6c983000cc075808002403be9000360e61340046080006b08000e34c54f90048c2116804040800959027ee080182129f0002a080da5900343c802e08001d304074080de65d03c005608cfed70000588004162930006246c2ec0030,
  0x8015bb007dac8048081556f0000cc80da08016db0de370836c0d8c2800100800b3f28add88054080059fcffb10800cb3f71800861ca4ec004035aef4001a0804483002c7880301c689800340805c2f0273f0803008008330b451080207c3c30001e0805cd10002a480b80805eaf00b4548032cb7620002e08019a3016af4800637ad4800480800d79002c58803e271a74001c04881c006c0800137071ebc806e080492b00898080d608012c100abe480560800665007918801808003f12d31e8801c08000952d57c080421f2e6400aa196cd8000c22295000b828ff20005408016f7004098803c08027ef01d1c0802c043d1800640b1f60004e9ca914000e08047dd00aa6880880803ba7000bb880720801fd30010748014237ca4006a0806c9b01df8880481c62a8023c0817905001cf0815c080074f11c258815010df78030c0801d5d0a6a0080240800cbb08b4688004,
  0x80b6590005a4801649f5180018080040902b4b8800605f9f400b408146150003e480e67fc83801d2060324003c08006f11028f4806c0800ad918387c80602b15bc00560aafc80036080015b01234c800a0334f80018082214700013880180940c800080803143000578802a09b8ea500001c811408056330053cc82fa0979c8f000028801c470940001e176ba40054196e84008c2e508c0246ade47800728d480400220c65d000120809881004efc80020d5cb80064080001355eae0c038080648500fc7080ea08030df0050ec80300208b400d20e1398000c6382c000100813e97000120803c080a9fd008808800c080001d080001f0ce311000c08009d900694880de08000f1080018d0341c5001208006530037f88006030f9c001e019fb00084416928007a0800bc3039394802863b9ac015208001f302c060803a0802e79009e0480b608005f300910081f6,
  0x2e2780018080042d0c75a8804808000ef0800293066be9003c0fdf2001340800e9b4033b880f42a2af0008001f310000cc348c807300800fbb02b03880020c724bd000004800a055f800006080064d48498c8012080010f00d410801801bae00020032de00088080496d018e7080a20b6754000208121250002388012080260f0017cc80ca08552ef0001b0803c08006a101df28801a0b575c0028c8ea4c0072084367300015080fedad5d4000c714a6c00b89f8e740056080fc00064080006d39262880500801343046898812008000e307b38883222640e4034a0800a8176ea40801003042000360803ea10188048024080b08700162c800e02e570001008000610de6f0802a08025b108ebfc803008005a7002b2c80242913cc001a11120000120800071080035504abcd000c9b1194000c0800581019abc80f60e87c0000a084fc010000fc800e9ee2d0001e,
  0x805a770004b084b08ec470025a2f458c0016080017b8db97080960803a670025d4800e08001c90087f881ae08855f1000084805a03250800020803b450003d4802240bc90001a080017f1da3bc804875653c00b20826f33000168802c0804969003050801808000c7013cc0807c05b548001a08006c54bc4348006023128005408004cd08006bb0049a100280943b00066080009d080016103591d0068083a85f00011c8004080039709bd6c800e059c50002a02f614006c0800d130014a480dc0c23dc03b6adbc000390242420000a08002cf0780fc80260801529012c80801c0425b800660a5abc00600806ccb000ccc80200800f07469d44803008018d7059ef480728feac80006080013d9f3cac802808085b7000f848066080388f017070803608c1961000024800608085cd00025880900801b6b086e6880060800035080015dcc09fd00442a5584004c08030fb0004d4800823432c003008006a10108748022,
  0x800dfd31ed5c803c0807e2b005f7c801202500800300813ba30005888024022ad0005a0807063006ec481ca08424f30001788226080040f96ccb482001487e4006a080125f0c2538808c3c9b50001e0814083003a84800a8e7e20007a45d7540016029580003608077a700273c80020808a1900b9f080361f6ad400be072708006c03b9d0001e083feff00009c801aaf91e0004808997e500005080760804fff00692480241f6af4006c6875dc0170081c9c700010484c208007f7002c2080e83b3850001e080000b0800139196fa500120800b9b02889080140ea9280072062cd400060228e8011a08069e5002d8c808402eeec005a085a53b000098801008000b50b0f2880060908b890000248038080032b02d44c807c080826f00165c80681bade400520801459036f60805a05ff64000c08013c303a70480020802263003cb080280800aab021d80804e08014b1379ee4808a,
  0x6d0e30010208051a101ccd4826402217c042c05223c00e4780fb400023541400012081d8b500058c801e022060004e080350901aac4800613fac8009c0809acf000280803639d91c006c080766f000754803408002331abe0c80726860100056881ad400420858379000140807033042000660800dd300897c80560831133000758803608271a300040c80100801c4518d83c806208215530000f88046080103f09149480500dc2ac00043739140020173aac009008001d3080067f009cad0430080224b08b7f4805408031c702307c80860800ae53dee5080103c3210002c7043f8000c08056390015e0811a0829af500037c81b0080364f02d0748198080629f000b8c800a17443800a88817d8000c0800e7d3daa608012035a0c0002114fc80012100004fced0ec805e7eeda800600800683002aa880680cd14800602606380078b9c9680052,
  0x33c9c00042080016117127c80142de95c00305230ac0046080035f786c18803e0816ba9000104801608001a3017d0080440808f830056188028080001f080002f8d21d90044047b60001e080078b007214808e0228a8006e080044900fc1c80120313180006080413b004e8c801008004d50682a480680800b99008644800a03b838000606aa7c00140803b1b031a2480840810777002bcc80160800abd00b070801a080018500f44c80c6168a9001b43b79a8013a080529d0002b4806608027350027888174029d80024c0939537000028801c039510009c0802755024288800e0ab40c0016cd1a90002c0ba3e8003a15d35c00b408074e10034ec801e0573c0008c08072430024e8811805cf28007a020264001c08000e9080018529a3cd002a4098d8003808002a508002f9030549001c1abf5000920812e0b0014fc804e0847fad000070802e08266450005c4801420aadc002e,
  0x4a62c0022080028308c3288038097ee800ae08691b100016481680802be70247dc8154080024b08002ab009f0d000c0800059029bbc805407f20c009e0800c31979018801c880d1000860800d8100662c801c080796900a67480ec3d059400160800d5502c8f880b6786fbc000c058c540256080055100d0f8818e330644019c1a1a5c0048080016108004810126e5004a0909c5b0000408130084a2ff0003608030b48e80003008012b5007fe080b008006070034408078080069d04b830819e0b645c004008002930127a4800c23eddc002415228c003208018a705da70800c5ab1c800285b0b480002080412104535c805a1dfd7000ee080ff4d0004a4802a3438000008081a98f000350803a080059300bff480020800283014a58801c080009d08000b515fcc1007aca1b6c0736080013902c8208006023cdc006cc144b4002a0816e17001698800608008050034bc800e02228000a0,
  0x80458f0016bc8050082186900148c84cc3a1bec0018080044f003414801e05ed4000ba0f1a9400360804c8d020e20804e08a75690000b483ba0801139001710801a0801b8310b65c802a028a68002a1fbcbc001c08257710000e48008319444006c54ae04006408025bd02dbdc80020b556800540af8e0004c08039cd002f58805c0f4210001e13e25c001c12d11c006852728400a80800c2f01533481320e17b8007e081a85d001a8c811801ff5c00509ad9d4001208011e7006f9880340800bf50fc24080420805b3d028c4480ea0203b8014a08041cb009ec48114a7d38400628cdb78018627e51c01f0020124004408001070bda1c80421a12f0000408006df072408c02a0800971002d248014080004706391c80400805a0100108c80c0042f54008c0e3774012c0213a400700804409037464807a02fa68001e,
  0x8018e500168c8012080003ba94a4880203a9048026408f6a3d000020810008001a3082aa0801808002b3010e308030023a9000140802923000638805a1d31c40042082e5250002908016080f3fb0001a4800cdb31bc001e3842100012891f0c0002436948000a081776100282c8012080addb0015908168080ebb100618081d01c11e000b226cf4c00ba090a08021c7675b00074aa43680090905278002201c044003e0806ebd002578804223457400281e39e4003608008a55bc758800e080091d2ba34480780f4ae40084457cfc013ed86de801aa147f640058091b6c00f208192010000d0813e0823fd1000094801c0801ddb0141cc800208020e300144880160802c930029c4801e080038f039ff0800e080089b6532e4803c080480b000e5c802408014d50257cc8006c5c3f8006408005c9007f8080180800c95034a10803669dcd400c0,
  0x205a580078068f880030080017505b128800e7a2a0c005806fdec002c080325900072480040800293041f0485b4080221b004ebc8064d7915400d4668744001c310674004a0800065027f08804c1f7a90007478ba8800a82e9fa8003c080098501a4808132085e14013208c8779000038802e0800907115a1c802ab705880014039920003a080011b2f1e1c800e08002ef006b50802e16137c00180800fd10037a4800e08001990800251030e9900040df560006c104b680054080031309fde0800608000a308002c50eccad00720241b000c20a000c04b41962cc004ea06ab8002a100a3400805ab2ac001c05d15c008c02a5cc000a038c1000860734840010080112d001314804a08010e715587080161917540024051b1c008c03226c001c8f22fc00060800b5701cda0801e3dc284006c,
  0x595b0000e0801ca301033c8148096345d00000c800c080164f00c3e4801814988c000e08051170299808016080065302c3f480500821ab7000284805a08ba00006c0801b6b000ad880122acd94005208004631d982080802afee000ac080006d08000e50561d9009cced9f00074042cf8001808060bb008488878a0405b400967ef2b8000e1679bc0034080460301dc648044080177b001e4c802a0801369003448801c6a91a0001a08018f5002a7c804011829c00325a5c98001c05ded000360a59fc00440800e21013dfc801e34b620001008001cf014ac0807408183b300015880360c28c40016b9f640000e0f6cdc002402b174006c08002ef00b29c803442318c005a0800119080015d104029003c3068d001020800071086064815e08001f70252d0800c050fc8000401afd0000e08121b100262c8052080c9df007710805a080034701bf6c805a,
  0x23cb5c003e0800fd90667908058399cc0003c08001a505c23880e01c9358038808009f700a2d8802c01a9e0002808008ef00ca50803e13ab34005e065628000609ed6c001a171ad8001cb293200014ba7978001808dbcbf00006880d208001fd007e3482fa0805c7d003a10809a0800295069f2480720b8968002a06329400620800313014980803c50d57800121966e400040808cf300156c80327286380012080e1e500113c807e080013717abf880043a4b50002a080314b00588c801808054f70011dc802a08001d34d19a8803c0ea60000da02fdbc004c1ed6d40096086418005610ab1c000c08000890248a48094080008b1f4d8481c2280a28011a0ed02404d60800773003a4880460700bc00080800209049c7c8004024f0c001e9d79280012d6a13c0002080821f007f70807808033ad05bac08058,
  0x1a8a800764be4e400260800757002f3080040800a1f007b1882a8677018073808017a5000aa880100394f8005c080003b043670801c10b4c8000c72f600001e08002a504743c80440845d190000ac800608001610c1c1080282353e000244ef6d8003e89d6c40010080359b01308c80480801e49001644800e0872f0003c0808c81005d88802e08075d10004ec800c08016b5000b34804861779c001411b604002e080022d00861080723d2aa400bc01ad8c004601ad78000808000b508000df03aef9003c0dfde0003a080f2b30013448104082187b00010c820808006230030e481260812cf1004248801408005d505f720806a025e0c04d42d2b4400380872bdb000104801e01c95800044d71b0002601a654001208016330157c08012081fac500158c802808019a302fc7c817c0e587c000c080098500e614800c41efac00165acd680006,
  0x801b9104f830802c23d99800240721f0002a09a564006c08018d702731c87da08033a104add0809408c0b8000e16792c004c28cdc400144f5d0400360800bcf0a3220802808001a30094b0800c080134318b4788012080005302eb24805a080d44b0020a080080800b230f4970803c0823afd0002f8807c0800269031aa08018083730000608046a9028fa48026c8ed18007008001c95cb00880360800a613f879c803838573c001cac8dbc005a2fb0b0000c08000df083e38802c08027b3086d408078080917b00029080a20801acf00402482fa08026ad002de88312112acc00c4080034700b81481f80ff81c00ec084af4100007480540800f29000f2c80220800443003ee8801e052a34000c2f0cf4005608001fd00c1e8802a0baab5500000480160a4ec8003c0813b95000e4080240802d89000d98800c94d3a000025699d4003608001df00887080220809de7003c248002,
  0x258594007208009eb0041888078100000d08000d3a96c39007e0800d0f002cf48038080103f0c80a48006255260006677a7b4026e0801e3d007608816208002c5080032b03212500660802d1d02faa8805008206f90000c880120802507001594809a080092b00a5308002086991d0000ec80221a7df8005408002330503408002080097129bdcc804c34efcc002c047ef400100808df50007bc8044080010f0c01c480541e44e40012085dc1d0000c88076269eec000e038470004e09a4d400be080086968404881ee082b28b0001c481cc0802209012ce480ec0980e404fe0802ba3004c708010080028108005030059d1006c0ae70800380c132800a67a0fdc000801f2ec00580801efd0041dc800e0800977085ae0801c01c84800260e809400042984940080080036d08003a1007005006a080060700c180801808a1a5f00003080322742bc009408092ad0005dc802a081cab3000d50801e2f58cc0012,
  0xb0898028e081e2630001ec82be0800c5f11f46080e607586c00180866ee7000034801801f0c4005814d9e40212ba9aa0007c08011c5086c5880240802327094020805008005033f6880801808021590035b0805a191d5c0036084a459000250800aa9221c000c11e20c00546a695c006208001eb08004bd00a049003a457be40044024ae400c00800fd900107c803c080a7d100463c83fa9f11d000680801cf300d06081f00800065515a00802a08f64d500003c800c063924002a0fd74000086448900094080014b015018807895125800140809cc1002b708048022fa000067a4f6400b8080045d00680481b014b0d401d00805ea500812c800a13d5500002020c9c0004584b1400380235dc004808041bf004d0c80460e03e80098aaca9800180803fad0014988004080188503555080380800e2f017ea082400804a1d045860809a,
  0x9e428002e080002b080014b32436d0036080026559a93081b85e2640003a080162506bbec801a08001fd0cee88804008009f516df5880060802dc701a2bc80060800a490076808038088f43d00005080b808076db017d60803c081684d0010388018080c02f001cc8812e026e9400be1e4ce003de181e240012094a4000b6a6d89400120800779380a708034031d5800120805551003984807e1a2f08002c153ad000a2c7568c00a80800c9d00b30c800a9ebff80014380800001e8bf0f4007e11205800060cecfc001e0801ff302a080800c08010c905afb8801257bb9c003006e6d400600dde240024081183d0001cc801208014bd0d088880540346f0006006f5f0001e081ac9500019c8052080128f02b110801208006f709e67c805a08008f50589c8809202431c0018080716900091c809a0800a9f02583080300801da500375080b6080089f03f24480a6,
  0x800a570033cc80080af0cc002aa658b0005a0234c4001c08004fd002d2480201aacd40022082a7f30009c080121c128c009c08d9840162080d4e7005b20801a39658c00d208e15e300003880ca106044000e052858002408005d50459708202071a9c00420802a9d021318812008016d30606d8806808002395f05e883222c87dc00500800df31739ec803602ec180042080016100bd1c8006080ede50002a88036046bac009408025010012e4800801ca84000a379920004e080096b0020f4809602efc8017401df1000020800035080003b18bf2540161dae40008c0a047c300000880060801fe100413c80481a684c00d04c827c00860802851000920806a60dd1c009808005510273148052080129702f9e881ee01cfb401c20807aa500069880f60800ce50201bc800a0800af3003df8802408002f900f0f0805c066ae8016e0801a7b01c9848042,
  0x80655f0006a08028080009507c1d0807a0801af30395ec804e023c0000241a70b800700206e8001e024324006c9d8cb4006802f6440052c30b700030033570019a4c48b40016081b671001530806208017e100de4c80940805c7d000564811c0800427d6ca8c801e080029301acb080760820b9700054c80b0085779d00004482a00b343402da08003f5111570804a08198fd000404801c096b71b00000c801e16da180014d9e4c00010247320002001c520003c0800db70312688058080052f010e18801a5872340036080002f08003050e034900040fbd30004e0814f150021848054431c94001e0c645000062953ec009e03ce48011208004c73476f4832005080400581c212c00fe1e893803ba08012b9032f2c805a094870004c0232980006082f77f0000b4806e038d10004608001f308003df013345000c08badc006c,
  0x21193800086df978010c08030e50299a08012080041900a47c800e05242000461f7c34002a08001b1303480801e034494001e09ee04d000018801408008dd442a60809c1bb09801bc3ec890012a083319300005481e8084e461000104805208001af01a32881101f665800040802f57000e408050299de0002a0801aff001ff480160803dbb001b608050081e04d000080823808001eb0c7bf081ce080001708001397bc95500380e63a4008206a800000c086756d000078804e080006103c93c803e080020b0569508004079038006e406544003013132c00e20802bfd007608808601b5cc0034080045d8655b480ec4e5d04019808719c00c008001d30977fc8058033bf4005c0802e2d0030d480120667c00034216c18001e080028d90126c8072080002f080044f08263900185114e802f002361801fc748b30002408535c7000108804244073c0002,
  0x80035f01d240860611bfdc004808515d70000c48132055b400040473dc000120c512400080803c89008df4807c0802069000bac801815e034001a08164750011b0806a0e8314002c0844fdd000344805e0800943004158800e21c3bc002e08008e9001ad080a423b6d8001001d238001a032954000a385f20002410ff68018801b3380058080b40d002f58803c08000a38a2be080f00815f29000b40827e21a66c00e808f5bcf00003c801e8158f800c2081066100352480b8124a6400060811ef30001c880440801e0b0189b0800a35ce2c007a038ae80210083188900012882500db9d8000e120b84005e2db1900080080139d0018108048163880004e080428300751c800a080035500b8b0803c0800a9700e808806608ae9fb0000548320080009d08002770bae7500ac485fac000603d6f8004a0589c4002403bf740022,
  0x802da1000f108034080006108000c50541c90054080d74d000180804e080027708c82c8026080006b99f598800c080026b08007cd006981003a0601bc003e0803533028970801c0800c0b0d1718800c0306c000d20804937010c4480320432680034081186d0003f080062300dc000c080176300467480480c76ec00320754a800220803d97036b0480a40dbab400a608001370103e0805403df98005a05c7b400f80802ec100224c801208023f90fe81082e603e364028e080707900a99883609d4a480014220c60002286b2cc000204f3d8000408002770127b0802c0800a8b09e768806008232690008d880720800371004d84803a0800923001fe0804408030a3000a188022080166f2886848020081cfd300040c80300648c4004e08023ef01f3d8808e08007eb00504c801a080015d016f488006037b1c002408007d3001e1480280801349000bf48090b02bb400740b9e9c001c4c671c00f2,
  0x56a0440034081c45f0003fc8014c86504004808002cf00556c805208002950de51080060c08dc001e177d9800786a51f8006618053400081741ac0046501f900104080036d997258801201da040022080032b0b3760804e05fc940030095db5b00000c80360801a05001848804208bb2d700002484620802cad0011d08318081300f0000c0801451aeb800300805a1f000848802a0c1e06300000480640221c40008151ef4001818e774002211f4d8001a180cd40022080001d08001d3237a2100c80f2f500042081b217001354807c0800e71008094806ecb95b8001003ffa80032023bfc002806374400300b2f1400020805399004a8080108a6ba00020080d957000da080060b75a40016089095900007880b60800a49a69004801694cad00044080076100650880e408000b3037a00822e03bf3c049207b0800078,
  0x260740010019d6401260800167019a10808608011d747924c83be08019790084a8813e0810f3f0020f480aa08017630032f8801e08001fd06478c805e0f0240000c2f2488002c0f0790010808006d9022540802e0802d890086dc801a0801b6b0179508010080181d287a3080140800511004a38803408008bf7cbd8080500843a3b0003e0805808006476a30b08036080328d05ddd480420cef40004e09f96c008c08018fd09c84480220813927000408809e080015d00b1bc80ca933d38002a01b08400082d1604025e21e858055e63ba4c000c23fbc4005e1b8e080066083cf8900003c8036086e461000030806c080d6af00019880c842ce48000a0800d13001e5480201c7f84003c89b7bc00240802b97004574801c080024b00fef48014073cdc00040dc4ac0008080043f83e3ac816008057a100113480068f8530000601e6b4002c50374c003c,
  0x80ac61001864802a08003df02f7b8800a0711b4004208006655e8030804e0572dc0014035f4400282b96a40018ba0da400382b7d2c00460862d2f00015080180807361000ea0802671373400e8086b2df0000fc803017811c004e03f1f80002dc157c005208043ed03c3608020080496d01da20803a98094c005008056390005e4807e0801ddb13487080780717e000660801ecb000fdc809a08000ad08008bd0191a10026125b9400dc086e0f900008480602395a4001808000b3017cf480f2023c9800ae0259340310080010f41397c813e080254b0bd6f0806e02f3b4008a088490b000020800c0818415000118803a02b52400c0080402b03492c801e0800679ae1fc8818620871c00140596b4001e038d38003008019490013a8809c01caf000460830e410000fc8072897c600020080dd39006860807008002cf02d300805c08007510078888126,
  0x88e9ac00420800a93277b1080120c72ec0046080eaf50044a0801a31c76c001608000ad01ba80803008001913a2f6080780800bfb4ca01080140804df902513880ae0801f0d01415c8010080109d065de4805608009070674e0816208003df794ee4808e08024d708f700803c082be6b00007880140474a000160800ce3002f04803e08021a1004b8881cc0ffc60001a11d424002a08001911287f880300800fd100417880280548580032080094f062ffc80845b8424006c80da7c024c080378d007ed480fc13bf8c0190269c4c005c0203440006080dd23004870802808011d700f8a080020809cfd0011e480ca042d6800060412d40018108bc4003c080dde700090c802a04ddc000d80800049070e9080fe080aa5d00551c81da081378d0006a0800a0801669002484800c080028d0e5a4c800208115250020508066088b2ad00007c80a00805f9500435c80da080003b03e6b0840c080128f00103881ee,
  0x800cb311a6b080a208d5c6b00001c8004080e7c500351c800e080b579001288801008002f503832880a40800c73025ac0800c08006492784888010082b37300025880aa083af0d00049c805e08003b3018138800e08092f30116cc800c0499e400a80c8ceef0000048420ac3e9400940863b15000024800608018e504c980800c8e2b28003608163990008dc8006029c70004e0800a7b1cbb948302080008b031bd080c0080187d002ad0801c01d478009c0800b3f0021608056080017b03c53c80660801d23000bc88078080022d046d18803a08211df0001a4802a0800a4907d43080120868d230000b4800208019db007dd880580a49e8001e0801b4103f62480320802bf90006b880280800cb90048a8801e09384d500003c80300800665022b9c803807841c008a080103f39d2c880960496f400e801e54c014626bc40010c08831eb000048807481a940018a0bdedc041408046270028d480260800e570010b88004a18b30000e,
  0x80008b0ed08080900800407007ba0823a037d9c0072d49e4800161585ec001213d898001a17a52400460800b8d15d548805a0838edf0001448006080085f69b928801208003cb3d70dc816a08001b709e0c0819c08243cd000108816408008e1b65f4080100446a00036066b7c002c06bf24001c0801b7301361481881f4f5401d208002e3780ab0803208445b700028c800408032b7001a64805618a4d800340803f6500069080bc0802a8300ed688040088848f0000a8811408000fb01ab50800e0801a511304b4801c08006d914a3fc80a408060bf000d24809a081a75b000300801808004d500acb080b609f334001c1c50b4015c0802f0b0921e4800225ccd0000c080f86f00081880820807225001bfc80ea080003d55c3808222084ba5d000054807407fd140160156c6c00fc4145640122033a58002e082ab8d0000b4801448de4c000c08019b500221c8012038ab80084,
  0x80e1e50002e880080323d8008a080067f004bdc803a0702f000320f16cc0034080433700f4ec808c080728f00152c800a080011b1e5988806606771c0104081b4190008b4803a08069e30011d083b0080026b00d4508064080b393000f18807e08029030e1b04800210db88002408b827d0000208046080011b03723c8018080d5ef00027c8032081557d00188080648770380080028c58019009706800fe0800a6732069c81080800c0b0bfaec8054080768b00029c8030080070903c85c8102080260f000980800408000952e0ed880122a03b40018080052901620c8012c27600002408995ab00001880860800f530e1c5c809605ea8000f608001fd00b17c80cc08294ef00058480a6080006708001b72ff07101b00800ffd010d10800c17f14800060835a6500009c80562dc880001c080202d0049c881f40800059080068502d4a1001c08001a3047a1882300877a800c6080766301966c801808049b5002d2c807008011392f5fd48056,
  0x80006d03708c801e0800097030318800c05673000123c4344000c08007ed05c04c80923347b0005a7dd244006606d8d000403888900086049ccc00b808090070001ec80380a70d4006013b02c001c070ac4000c08009e3001aac80ba1c2f00005a084b91300003c803c083ab6b00021c803c333f2400540801979001d64804208001f78c631082c004f5d003a2080f4ed000124802e11e5900078080033d03eb2080500801e2f013d80802234368c001e08002831a01008014080048108004a3008d99007c34fce0006006f06000380800295005d70811a077cd4000a0801327074328800c080085d072a50807844e860001808002692c9a308072081067500036c80240803215009a2c8056cd5bf8002e0800025090dbc80a401e6d40006080008b028e8880a008012b302b81880a20f3b640116ac75880220172a5800b00800a6f65b46880b8,
  0x8000674b36488014da73a0000c4e8e2803d20800bb93fd02481a4080016108004c701b8e5003408f304001e0805fc501a928800808002ab12d4688018080075100bc1880100ea048002408088d30007508038080036d1aefa080a008001bb0800241023821000c0801675007098800808006df013628803a65b2b400240804c0700b64c8026080737f00025081b60a4f9c0052080050b014a608188081076500011081de0ea5dc00a8049f5c010e080455500043880e63a0ffc00580809ded0001bc800c08b36e900003c800c08000c708000e317a775008a0807b55005f28807a07c634001c132dec0048084863d0001448012067728000802f458005a9b55ec0072080bef90003e081980800a136226908016080043f0254dc808008000ad18748c80540e620c02b80cbf5c01da0801357003a188154080811d005d3081a00811545000b9080340801da5010c3880080802755021908803a38f5440090a6efcc0030,
  0x80112700ed888144081fd5f000310801e6104ec0100080443b00c4bc80241c5bc4000c082665f0005f480082454dc000408350f900015c80080c8c5c003a48a878009e1d828c008e08007c301338080c220d374001008000c708514c8068080018d03ec14803608005e74fe32081780803d9100f030801208011832912f480420801a3500088880ba08004fd0072e48054245a840158383b4c00102b731c069e6814a000120ef70400180ed5d400fa0642d800127ff794001208003df561f30801214f73c00245faccc002408010a300ecf48008a9a054004208021730f7ac8801e083f3a100004c80e2618e88002608264230000ac801e0c6b80000ca1204800040800049090c60803008156a9000c008060080e1d1003cc08020100003d3601008022081c97f0005f480ce0800c5f00136080e82bfb9003980801003124a60803409bdd80018,
  0x8004c7109e8c802a08041cb004ff080060801aa7000b2c801639b08800240811f050023d0800e28693400be781db800620800281080028d0316b5008e0800f4f002178816a07d27c003a0802e79068c10806008016c301cd7080020803cd101bb84803a8542c8007e10000b534c644809c08031730266c480803cd5dc00e808001bb08003b301e0b504aa024a20001a08029750005b480966f6f80004808009550065f08084082d301000328801805c7e8000c08017d5009920802208010bb03f45c802608021e5000c70808e080366d000f9c801419232c005e47ecb0000e02e5dc002808000e3d44eac800c08002d7007e6c804a28dff800a27982cc005203bd9000089e6b000058080079f6713708188080014b00c1c080b2080018d03dd7c800608002390fc750808c0825e230000888022035bd4015008031190034a480420f9c9000480b664000500805ffb004a20834e0800d8104a40480f6,
  0x8162df0021c8800a0cd1c40024080038f08f52c802a08006f70084a8805a0802f2700128480020c127000060800347028b74807802663c00880803dbb0014ac801808126ad003c24816e08016390375d88068081770d0001d8829e0a0efa500000c816e08000b3021c90802c077288000c0800233047680803408007610129488026c0a814003c0c793400b408001b7014b0481b00800107080015d0669ed009408017b90310ec814008de3c00be2f28a80014021ac00072125eac00180302540004080289f0005c4801e08f17800200806b1101ea48801c08050fb023d3080b60804c4b0033ac8054080207d012724809608012c10065b0804c08063770173e8801a02469400340b633400a84ba62c02520800053080025f09622900fe080769f001714807201d978001c0800d8b20175080360800779024f9c8036088e615000048804a05c96c001608122470035888392080042d0e0e1c800608109930048888012,
  0x800b65003c60802a08017770f4644800e080217d03d7f0802a0508fc00fc0800565212d4c800c0800f670776548010c0ebbc002c04dcb4003a50c6a000087c9070004e02fad4003c0800be9001bf4800608038b7000610803c0807ead0034d8800a080b687004644806c0d2bac004871f2a4003c0800bcf003e64801808016a90372fc802a080008b2d1e0080364a37e4003601a6880126035e8c00ba02b6f8001e081e8dd0003e4801a08d3e800580d882800ce08000c7a4152483ee0887dab00003080320802e1902f03c854608016f92442a080063a5b74001e320cf8000c08001c1009c80801608011f5023d548006080011500f708c04e0800ae5030b1c80600888aa500002480140da68c0042080bc8f0080c0800c184828003001e2f8002a0e9ca40016080093544d9d88042080080f013254803c08010f113e00c801808014cb000c3c8036082beef0001b0802c,
  0x801d63000e888002ceceb40030080044909453480300819009001b34802401f8bc000408084410008dc802a08000490982b080181804e00038080485b000370801c8a9228008405d390002a0808d9b0003cc8024253c8c000e08017c900cc28812a080006b08007370428c5002c081f039000c34801c0a3fab500000c8044541474001204860800c4080016708001b10d392101526f3cac044a08001671913d88058a6b7c800563e48840010080232f018f9c80e0083434001803b104002a08086cf0033b88184080328d019ce0802a080032928835480024953980034080c2cf0004e080060800b03184e6c80120800905009d50800c0335b800087b0cb8003c082f87f000a9080460826ddf0002ac8132080008303b8e0806c08007d30131b8801234290c004a05761000180800049087920813608004d504005c824004d76c057272fe900060044bd0000692e7440052,
  0x800ddb0387fc80020804c0d000530804e080585d00611c800a080293f00bb808032080678100652c80902db8cc00362fc7d000480801ec701b80080161ee73c003c080653f0016d480780f7d940080069014005808093dd00782480cc03d344001202df0000020de26c0010080ad5f0059ac805aad78b8000e5557b401721215a8013403f5c0005208001190313d4804211d948028a0800b570026b482d608006fd2bc1f8801801f34800343e45400036081f7d5001854800e08053f5007f78800a0800aed004884807e0800053062b9880300813843002298800c767a30000e08287e1000a848042180eb00012080138b002d44804608002f90188a0802a09afabf00000c805a09e4d800804acd08002e0862140074b0c4740004023004003208003554d9738802459b7200082306c2400b40801ab9021b1c803808005fba98cec87c6,
  0x809445009168800808088ed007318801c080f72d000870803208004cf040844804008000ad0a1514800e03fe90002825038000180809ff50045f0827c0800151045a0881fa082e9430006748448080017508006a300c865003e74cf18002e08001a50c8ff4800602efb00018080257304b6c0800e592774006c0806b5f0087dc803616496000a00800503008e2081080800b7b04e030800e091711500001c801e6f0268000c0800d8b02d560804223de44001808009e30047848042186938001e01d2f400160802a9d00ed00801e103a64002a08086c300309080140800fb50088e88004080007f09c3c0805c0828c7f00098880b408001cd029ea0800c7bf8780046080c491000a2c801208068bd0033188030080e681000378802408028f70036f080ec79c3b801920b22d40030080052718860c80ca08005cf2a7440804e08002a5007ddc8102080049314eaa0803852b0500432173cb4024a01ba380042,
  0x2263400109ce6dc00440800f4f00cc8c801e080e8070019b880760800761038bbc85a0125f34013e16e6000024080160f002928800808004c7007a48806401ae200002080034722c9f480180801ff309d2a4807c08030df004c1480083884d400540801ca500145480060816fff0009b0808e76a43c00200a0c7c00600814167000e748066080064901e748806a47b59c001a01a300002202d93c002c0800ffb00a4a48028083488f0001448026275858003c0807381007b7080480802f050005c080782d601002ec08016e114566884fa0801d63061cfc801208020c3000860801c08001cf045b28804e0802d3b0007ec8014025bf400640829cc300060c80b0080017b01199c811e100002f235c80802ace62a40002568748002808075d90041b88012346c2c001aa10a8000dc01a088000e778c0c00122d444800120800287060344805408074b90004948052,
  0x20d6c003c083b63b0004448044818cb4003008cc6c035208031c30016f8812c080074b00ab908008080023b04d7e0802e080ab9d0005c4801a3e3c30006c0800515004c8880462fe0ec006e08009e300c130800608012710a669c807208012b90081a080f00808687000740804c1cc548002c080efc5001f108022080094d001f5c84b808007d312c5b4807008004a901ead480081616740022080015b20a76880260800b8d1cb6ec80460800293007d1080500804ac500e410801c73c3c8002c028ba00018082bcf1000770800608093110016cc8040095d9c00382a72bc022207c8d002da08ee45f00003c800208004eb06e108806a084752d00009c807208006d300e70080440801da500c0f8804e080079da9e074805201b378006c080227f009ae0804a0fdf540028080089b00d7f4800c0801997047f64806208016f710ec2080063ac11400a00802975038c048092084a90b0001f08244080016755c668800e,
  0x8000b30800139022e6d00322df2e00118c72b1000aad4c99c024a080011907c6c880d20849c930000b48018083637900008480061bece8001e08002591cdf04802c08084a90001b4801e01c82802b8080085f02eb08803623a0f400100804285000ec4800208144350009588064080166900351080f805852000dc0fa2a80062080011b02be0480dc084a3c50003e480d2033b28006eb4e294004c08198af000aec801208002ef0c76b0803095ee300018080047f0800515005521001e2668a4006207cae0019008038d504bd80807e15825c002c080090715f16480761d31c001d6080062b1ad77c80460d4aa801768f9b4c00720802a250200c880b409732c9000010813808001e7b14ea080525b7db40044589fe4003a084237f0000c0804808001cd0b8290800e08000712915d4801c240a8c004808029050199a4808a09f2e801c2109c8c014c27493c0028,
  0x4741d4017008003df070ea480120ba460002a080ffc700085c805808022db11067c800202b4f800480800d7906b9a880300801345003b38808208053fb00396c80de08003ad0383e881ec01fbf0017a0302c400aa081d4010001d8807030cc7800440800257143ce080060801297009e3c80ca08111fb00384080020800d3d4d9584803c08021f100324480847de24c0010084022500003c80020843edd00018880520800c0b00a0a48008080081538d4b4804608029ab01189880300ba5b8012c08007cf35e62081340801ae3033f8881180386e8005c02a170000c104878010e08125c9002894804208840cd00006882460802c5707f42c803608011810014608024083def10002f8814808004450b5a58800c06a3b0002c060e68003c083eba30003a0807c02d948001e0824f7f0000cc804239a1b800080f7088002a0800b89060e6c803c6eb01c0010071304002a020a78002a,
  0x800f950138a8807a7c391c033008102fd000a94804c08085630018e48056081f2950016d081c2080058f21dd9c81da1b9b78000405c8b0003c08007c323911880362cbbfc0006067920000611d4bc004a08005170212c08036080e0b9002944804882cedc000408012cd00fa4480420804e0b004878801a29098c00b2080004708000a71363e100842f20380086096f7a700001c800a08009eb00811880140800397184b50809a08002e70074648072049d8800300833fbb000528819e0e1bdc0182b278e800be0447b4015e08010794face0803c080364f0004888018023fa800040535b0004a277c1c01540d3d7c0024080b6a50039cc802c140f44015652d378008208000f10606248018080009d4785cc80b4080179f02dad4806801d7ec010c10e8ac000e080268f000c9882d011da4800400800b89007548805a0800e4b014ff480360800bcb0b1d6880d2,
  0xe56a400425988f0003e080f7a5000df4807008006bb03f21c8374080100f0158a4804c08018e50081e48008080092508f65c80060980d800420802fa500a1d4802407c9fc00220803d1f0141a8821808032cf0030e880ca7bd3140014081de51001724801e14daa0012008004fd080055d0038e1007c1596780054080003508002c5195d81000202e1bc00b20800ac11d7378801e18714c00140800b9901a83c80280f6b7c009c05ccf4005408016e1006594805acdb75000660800373053fac814002fe7c00e40dd71402f4027e2c00e2080ed650002d080d4100008b36dc78802a6baaac008208017410045f0804a0806f790006ac806472c7bc0218080016f1144cc806008000ef3074ec8096023c08008a0802db30082048022200000b634a40c006080a0c900420c801802eefc001208055b100582080cc0804549005da88024080042d0ab900806608003df191b1480088fe8dc00be,
  0xe2ed40042080010d06f118801e091814005a08003b302552881c83611c80130080173322399881dc0840543000070800a06567c000610000176c3bd080020800d01001bd480305d6e5c003003f29c0078080019908004fd00b015002e66db600014b00d0800a8080136d001988804c6b95b00180080014b08001671a451100bc08512150000c8800a01f02c005021988c000a080050b099390834a080cab5008324802e080281b002a608024052b78004411ae300082028a04045801bf7c002e08018070016808032352a3c000a082ec310003488044888080002e3dad6c000e08abf0d000068803ca7beb0002e080022d063c0c801e02ae88001a08370df00058c801622e2b8007e08020b100162c8014c077bc0048070f9400720800edb058d00809a08002cf00ab9c810e2123d000a401dc38006402aba00200080020b08004430139a10046,
  0x800f53072220803404c8a8001e0800059080023b03a4c50072153528002c0800295009640803a081dbc003003e6c4020c0839d75000094804e080011b01ae7880c62730740060080971500019c804608002870089a080a401c4d8039c0835b250001a0820a08000a72f4f5c8024080170920204c803a0800115066c3080180801afb016e60800802d050001602151c00024f4ae0000a20cc34001e53b2f0000e094e2c007e0a91f7700000880a608001f7906e4c800c080194922df4c80ba08045ef024060800208006ad00404c8040026b2c007e43d460014008277c30000a0800c08005cb0609888160c83ce800060330cc00a226596803ea08ad26f00002480e408589e1000084803e080267b0098e080040803b53005bc880060800bfb01f44c801a08001af32174880ac080067979bc00806c0803b1103ee688162080368f03297c804408020fb013834804e080098525a44080183410900012,
  0x8029f300a3a4802a2e3560004808000a7026a30807a08033410189f480100803f3d005fdc803e080016f02e940802a0808fb900271c800608000df08001190307a10048080024115c050804e08029d700097480a0082946d000384802a0800773312d20801a31c5ac0024080091d021f4c800a30c090000e08001c108001fd05455d00520802e7f0011d081522838ac00484a3594000c0a426c00c47c638c007a080efad0011f8810e0800f7f0078dc8252191d58028e08001eb48940c801e0800e17009ef080180fbe4000640dce48000c275d6000f8049f10003a57c27c005407e774000608000f1030a98805408bb600006080159b118cbc804e08164050018188006435a7400e4080300d006c9c8014080435700b54c81743ad5b4002803fa7400902d6ccc001e0809ab7005238801808022f7001458803c080019107fd40802608006fb00aa14801c679e9c000c0800ac12c45348002,
  0x38a464003408016f704265480060800427b99ca0807a1d0f9c002a080142f02fa28804c080011b03d2008098842bf00004080094f00bb98804e0829e9700039c801427551c00060800f950049d8803615f08c003c08cf22700001c801c0804a7d00290480bc0385dc00d60800329062e98830208337e100025c80120801549006b3080dc0733980032082e25b0000dc83e20800347d050f0800e08001510b71fc80280805cc90014f48054ad58fc001208007610026e8803c080044903de008014035ea8007012d938001a0819f4f00032c8100080e3390003cc804208002336f4140800e8e22fc003c081c64004231c978009608005b3039f44808208003b9287d78802607b67c00100802eb1009264802419c56c014c0800bb9035fcc80520802beb0021788080080031348090880780804879006a2880dc08000ad08000b50649e1025ec8705403ba0800935002f7080440803f0d005348801608057470134948024,
  0x207a8001eb58f3c003606fe70000c08001eb035418800608af7830000b4800c1719cc00380801241046754808863633c001802b92c0084080100f139a3480a208007eb003018802608005f3044ee4827608000890233c080283c2a3005d00800665006c90802c080831b00873880280816b170001c8801e04e42c001a21390800060801a2301bee4804e0615b0001c08226810007088026081b149000f34807008121eb00396c804a44391800a603735c00085362b4006608002a508809080040802f41012438801e2b5744004206d21800980800a6f7c1cc8801c21f0c0003604d9640032080510702ecf0808808025970db420806c84610804ec080ac4f001bf083800a5890002804a8200024101508005c093ab7500002080280802c59057390804e1fd2a4000e1e4138000a1beed4000e08000c1080033d051869000c535cf0001e,
  0x86538f0001b48072019d38003608002a12cf5e4806001be8c00424749e8005e199a94000e0800709096e00800c08066c500153880726ad7c4002a0802d1d067bb0801c0801433005388802019f1680030113d28000cd8ff40001c080358d03d878800e0bb24400240609f4001808072cd00820c81fe0807faf0052d881d2080142f13530c80d4080634100eeac80400802d4d000c9c800e080006708001f3038ed1004c080083f02aa388038042158001608064c7010aac8042080062b017328802c100017b0115008174cad88800100803bff045ee880aa080195106ae8c80341199ac001a08004ff7d78d8856a0b8bb9500000480900b3b240022080089b00225080260804787012c148016038b6800240800c41003630800e08002cf02a1c4800a08017630031e0800c08005d10300d8803847777800b808000a70984a8801408006f1006ec0802e0801dd7006234803c019f140026080122b0165a08064,
  0x985d0011a080003b04c804810204e638000a080240500828c80080f1bc400160263b80036087bd0300006c80240416f4008601bf88003a1c1ea4003e454538000408000df0470708002b76664001808002cf006c2c803a080220f005da8800808003a1004df8801c08583cd000120801e9c77ac0060055314002c08776a7000074809c0b567c000405ae1c0048080081502d744803008009ef00180c80560801b2f000d9080901b63b0000695c1a40004023d3c000e08003293234e081f0080096b005ac0827c0803a15001128808a0801ddb0016d4803c0472ec0002080838f000cb8803c08040b1003940803c056d980004080004f08000531ae2c1001e0c3a5c02820800c0b01068081d41166e8001a0ead4c001813c8d400a6687498001408040f900080080180641b000220800949002b44806e08046f900e9b0803a0801fe7006a2c8068,
  0x59bd5000160803eef00e0c480142c2cac0066080028700e7b08034217098000e080976f002b7c8016be9ec0004408031ff0090f8802404dbf0004e08000a30ae44c802a0801ea100ab80807c0800fa1003108801a08011fb0012648010029b44000808069710002d480226938a002dc086566f0000d880540808b1300138081c2622be4016eb4b0a0043e951c6c000e56e47800060806779000a3c8004080048b041f04800808043ed00982c80300801933036524801c0cb2a4002408000f1049b548026a5ad38001e08032ad024484802ad97db8001c08000834e3cf0800808250f70000a08076566124000eaed1a8000c080072752a740801808008292a27b0806a0800bb902223c8038080194503ee7c803608012c100f0e08024081da3b0002f8807608774ef00009c800208036070059d8805257db240020080035b08004c700aaa5002e08031610007f880b6081430b000c4c84ae080139d00f1e082a8,
  0x862f3300008880b80800151080020900cb590030bc86f800300801b910c14b8800e0808fef001174800a13eee8000c0801115009390805a08003f50168cc8198080136d16451481105e4dac021a192588002a1abdf4001a1fbe90009a0810f3300024c809e080064d9d6ee08396857f8c009008001b1080032b00bd7d003a0816d29000de0800c4b19f800363989340014030914000c177adc000a0820f09000348800c080170f001830809c08007b535e848808c080150b01cee0802e08021d703d404801a08078530057d08108080f547001dc081ae06693c00d808000f1080024b01ea1500440807ded000d0480d271f918001ea5c26c0028080336b005cdc8020092734001608dc525000030801208003a1282d8c80960800241021fc0806809c3d0010c080129708e7e8800c0804d650180c080ae081fe6100036c81f4039524017808302fb00036c808a08000fb02f838803c080dc75000180800808057af0025308030,
  0x54f24000e08b6e0d000020809008005ad008500805e08008f9006f84802608063670043a880220b27f4005a80010000360801597001bfc80425d53d0001404c3b80006020404003a0806d2b0005b8801437a4400040a2d5c00012080004708000950508d50032080091d4a9ea8802215099c00260666280028080025f00dde88066080a603008c1c801a04af38009a03711c00540800493003684801e333fc000540800dfd02cd4880bc08001df072e2080e80fb43002120413b4033a9cf768002cb37ce0004c05bb48000c08882d30000f0802a33e1e40008083b2df00010480e4080044507c594801e14802800342666a0005a08022b7007224802a080044300d7b88020080069d85412882ec12c6c0009c081a8690003a8800631aacc002c0800d3f003a9c8006099748005a03b0b4005e0803e11005e98803208f64bd00001c801e,
  0x11e6ac00161a9cd00066080a80b00017480140c9a1cd000004829e0801d4101ed80803801d110015a080010d080015d28649504460817a1f0000d0804004197000da081411f002a1c805801f29c006e051410000a084f84100033c800e0801d5d0153208012088d1bd000064800a080cff1007b4880200236a800280880c800a866bb38008c044c500012080406d01e28c80b8080337300093c808408057d1000f0c820688c3e800c6080010103e1ac81c033db9c011c1d3b040046093722b000018801e46803c005c072ba4003c087363f0001b480400467ac00b608016130029e080120800233048c448070d15e0c0054080307900141c803c0af29c0030164ea4000cc72bc4000e080577d0021f8805452fd80001c05eb7800322fb304033c08002bd3096bc84b0929b64002e0800eb1012150803008045ad001fb08030080004303ca50805a,
  0x8001a3018fa880020801b6b00fc5c804e3fe948001e05a004003c08008c30bf40480b29d7f10002c0802d4304347880460800cb300660c800e3b273000701df790055e08000ad02ab4c83740ffff4001e2306b0000c02aaa800220832f9f0000cc80cc0801025009e948002080016708002090196b9003408003019b3370808a080016f0dc26c80b411970c000e08001f7bb0928801e0429a40022054318002a08002f90851c48026080a3c7000e68800a080d0cd0003e48020081981900222480646f7c8c00140630ec001208018c7006eb08054083b099000188806401c920008c0800e71001828801e164654000c03193c00b4a43eb4023e0800e5704abb081e61fa0dc00cc1dae4c00a40800acf00158c802a042250004c080010d0ea768801408004c1352ff0802802d78000181b2910008c080092f042c588018080051703783880662330d40030,
  0x61b9c00074173068004e566f5c001608001c1080025f024bd100540859d0700013880c61c235400020802f830035a880f0081bbd50007d880061f7e1c004008000ef05f9dc80ec725c2c01740800e170c87f4836c0804bcb0197b4800a08008bf002f4080180802cb30268b08030084968b0002d0802a092e89d00000c805c090b5f9000034800a0803ed701ff50805a4c68cc001a0800c070050c880040802c9f002220818c08021e9010ba880021449a400580a72ec003c08000111e3e1c802c08026050059e4802402bc3c004e0309a000c0080a0b500046080dc08020890025088030080048101333886e60e3884003a08018430ee8a8800608001cd06824480540800869006084808c0803445000b3c802a0b2d6a900000880127fdb340024080028707d8f48022027738007a080048100cd54802208000f1432fc0800e087ee350001248016080378d000a38808601a69c00a60a5ba00042080022d07a88c802a,
  0x808759008a8083a2410804001008405950004448060045a7401020801f9112ba48806e49c04c00524d7b2800e60803c1f001cac80967305a00072088974d00003480d0080006107557c80e4080006b0800301036f2500320836851000230800a0807a2d00021c802a080015b02dbe8808408011c5004d408042040d94003008fa3c001a08022f7002d0880100200580068082644d00008880044dd270003c08107e70002e8800c080887b010fe08032080062301c00c80400a3dc4002c0762bc034c2d246c008008b117b000014801608073e501296081100800be100200080060800b2d00bcfc8070080046908005cb003c55007e080a11b00055880420dd574000601c098012e2b6cfc001c05256c00500801aad01255c805808002ab1063bc8020027ed4006cc2c2b4002801a1fc0036080051b1bd6b0818e1bc0ec01a80802113026ab48006080085d2846288068083463d0005688064,
  0xe3094005c01b91c012c05d604004608000970a48c880323994cc004c0803c890385448006080134309f120838c021038015457f7e00122089f4210000bc80ac0800a9f06fb4c801e08003d1009708801a0801df50013248034080061715a01480300801051069b048012236118001a080591700046c80181bd184006022c10c00403f792c00b60964b6d00002880ac080277707200080c809e4b000280802ce101b0608020295ca000362c8bc40028a7309402180815c41001304849c08010e706ba3c80540f16a400ea08003a10090c08008080236b004510803a080aba7001aac80ba01b4f8001a06e29400300800b2300425c804259ea50006c08016c3001948810e08004cd1a23348012080082705b4788016ae16ec007e2bad30000c838c680008142b880022080725500027c804465566c003c112f9c000c08d8b5100004480f6,
  0x3d0dc007c0ff0e402b22414700474a488d8027208012fd1ef4cc80a808003f511ea8c805a0978e000120812bad001bbc800a3e6a4800140800e57003700801608612fd00018c802008006fb4f8d1c806408006a3018654800e4a4350009c128918000a0faecc0032080017582a800804608bce870000248006080df99003318801e083279d0000b4805c4832d400300e4d0400521e0b7000d408004e10056f880060427fc006c084a21f0000748018a6b874003c09c7040096080e653000250800a0eff7c010208001bb071c28805c06ae40006a08018df0009cc806e080311901a41080ea0bc21c010c15e0dc002a0807d8d018750833c75c3a80200125288000c02554000180941900024080011908001390b9679001c0800647021e1080020b64940054419194006a13ca10006c082310d0001c8808408000e908002ab01341100f6,
  0x80152b025c4c801e08214010001b880120801c5500097c809008010510a31d480be080019913360882f0092948d00003884c00843645000258805c19e28000240a4918000a08051a3002bec805c08009eb0016e48028080037101692c8090084736b000204809e080d343001ac0811a0801d3f0055fc80100800089b103b4800214cc780034080229d001b0080600801f51006cc080020803f9100646c804e09f2e00040d2ba6000120803599000b4c80060dd370003e08003971ac00c800410487400380d8824016202f8a801e42d37b001100806e89018d3081fe0801697004d6c846c08117ef00024c80aa08015c1002228801608263b10001d4800608003471b8910801e080051712960c800e0803173002ed88024080010f061990801e0803bad00178480180812515001f8480120800083080030102c841000a1e261c001208055fd000348802a3bbd94002008d8a4003008154fd0019548034090505500002480240801b650e2194802c,
  0x8d31a1000058805208001af00e5ec804e080092b029bc8800c08017c90d6fb0805cd14b4802621b720c00b40556740002ba02a800460806dcf00528c80b008250630001cc80361abf70005408000bf359df8807e05fcd40148080d7bd00851481460800151614990804608018b9012d8c800e1800080006023d8c00060814b0100191080780800b3f0052c08018061bb000ac0801c73001f68803608001610800233012dd5001819f38c00200800265011b348018080a715005f448004080109300b7548068080020908005bf00e5dd001c08018c100288c84aa0808e1f005c888144080008b0800175318241030608014b70e7abc802403c1bc001a041d5800040804ce70260d0809823578000589f0ff000420809a57003d5c801a48f6e8005402a3d00006199844008408544b7000194800a0f58c8001aa36c6c002a1304c000340c7608000c38c1c0000e62feb40048,
  0x8b03270000a8801808000b50142688096065e4401f408015490010e480e8080024b04d8148168080069d012d2c819208023630134d082cc0801fb504cf48807e2217ec004e01b920001e082672b0000c481060d8b280006080013700b70c8018a62a14000610000bf151cb0804e6ae48c0038078124001220eba0006c54bd980064216d80004808021a1004c508020046970002208016af001a4c802065eab4002a080f93b000728802a081227b0013fc807208002f903452080cc97fef800e80766c802de08c8fa100005c803c34657400b8080f38f0003e4818e2848a801bc352700003c080118d003518809a080398b001b24807a080007f08000e50703a1000c30ddf8000a080187109788480f04f3af4001204a1f00044080374f0048e880060c66df9000004802218a068003c154da000180801349001dd0800c08041bd002e98801e050e14004a,
  0x5b5634000a0803d0d013c508198080817f003840801208009eb56667c801808062270191dc80240801ff300081c80d44a7af400ee080dd5f001aa080060801ea1001bcc800e0365780018080d5970006c8801e08070f90167a48028080078b10ade480f008004815648f480320843beb00041880160800047080019904fa350006a5924000780b5950001eac3b54003c0369fc000e0800455090e0080060804bdf004a74800412e0ac00420552a8003c0801ebb04d4908078080001f09d800801289bf8c00ce080020b0800737007c4103be0823f770000848084080052f00e994827e8e3cc0022e30938c000c07037c0048080226705edec806c08eba3900001c8006080022d0a92e88006080328d000ca4801e08000b5094490804208000e508000ef02cd9500820805e07000348801e08007bb01a69480f209fe9ad000008800c12851000220843240006080049300768080420323ac000c0cd8e40024a9a5bc0042,
  0x804243015d40800a08003734c401c80060724e00018080118d037dd080022179f4012a0805d3d002598806c080003b080006b081241031a08048e500031484840803581014c94800e8432780042218cfc007221e5000030051e60006a02b77c001a395f680046020c9400a80801e3d0009fc801a0817263000268803c0e1e5000182b9520008a0800dab1d89f48028c389940054be104c005a080013d1a2e60801e025fd4001402e5c40004080215b008f64800c688bfc0116080149f000df080fc3c4cb8001808008596f6c08801c336ff00060260df000eca6502800640800e59040590806c08005570036788006080135d054ffc806608000170800035630601000882ecb0028203c9ec03420368d801140c2740000a06edfc00360800c250969c080420808dad001284801224d1b80006080186700e2d48042080014b01c2788002,
  0x8054a9000df880e6080d603000df4805e02a690006606381c001e0806b2700e8088036078aec003608000291d3f7080381793e000240800bf50387e88018036ff8001c080022d04c530807e08000e508a7448020058ebc00040803dc9011c7c803808172bb00143c80181c8fec00120807a7d0024f880d008010930136c880360418a40030029c94001e080121d001800806c82e0d8001803f7f8001e6773dc002c08027530076048010214e0c00240819e6700030c802a0243180002080205f0038248022188220001e0801aad00df8c80960ba738007408009ef124330804c080025108003d701a29902fc08005e702c780809a0d0704028e0805e5700855080565c5afc0172d1fb20003e039fbc001e1d50880030440cf800c40800d8139f00080b009ae2000fa080085900326480445d665c002a4c8dd000044d39580044,
  0xfe3e400360800137082b808040080055703b70081320800a850c528c80801262b4000a08002d704e6188014023ea00024080233307fdf88018237ae8002a0811b81000494809608003c7010f58802208006d32ebad4801e08004cd20d7388038432758001c5f9640003808054130004d08048080300100cbc080540433880018080f65b0001d8800608064750007ac806c0957e6500001c82440c88a403d4083e94001608009c7008538800e080bf71003a4c80fa01e738000e0801a4d02ecc4804601d91000de0261cc00f8089323f00004480060c1fa800480802861000c08801e0803c110017fc80343bf82c0008074414003c057f4400347a87dc001208000fb1457d080c80800eef49e9e08028083b3590002d080440e5168008e080031d0b48ac802c0802e0700abd4805e080059f002d18803c080033d0080a08168080121f017fd0814c0802a6b0033b885b80812c770001888028,
  0x80cce5000d3c800608000e908001190341210096080ab0d002c9c803a042a80005636731c00d0080b33f0091748042c465f0001a08028db0194b480240269bc003c08006d300607c801e0801b4f012e80801e08034e100094c806406660c00200a032404d833102c02601ebb1c00cc9376040004080bedb006084802a0819009000168803617025c00260bc860005208029030c609c8006080010d2346f0804408001b73983d8800408002b34540e08006088842900009c801e020808004a0800e9b39cf1480a8080135d06ebf480c60246c8000608073e7018d3c803c1da3ac00222c7a2000180873e53000030804e08021e500d5fc8062063f7000100b9a90005a6c7ddc004204b43800c6096bd0700000c804a08b0891000098826e157ca404b623a87000b611a824001008095090068f480720804a23008d60803208007cf141f8c80645969ac0044,
  0xd4a7000426f7cb4001c0800d0301c6bc8066080009713a628802a02accc00660e6148000e080a1750002cc8070080040f00864c806e7214b000ac0800ae70857b8808c3cd2e000c409e5c33000018807a080240b01886c801808013671e289480f46b019c0018080452b00059480140800b570291c4800617979800b811fce800ec01b0a00174068e4803240800c91830b7081120806ef9006b3480180c008400501a7ca40012298498000408001bb08003a102cbb1000676c6a4002c0838b8d00016c80720521d8008e080004f054e3480180804a8f00617480060802eeb0ace90807808004d507b0c081d403a96800746f2fb0015408035a10198d881ee2f282c008e080008b0199b080e008395e10003b0803608006cd2efe04806a0800e9569e7f0832408016cf00a6988002077434001608262c90001f8801e13965c00240585cc00182b5654005c,
  0x80004706c4a48054080091d5987ac800c080063d0233648042080001d087438803208003a925b50c800c08020110092b4800a080429d02d94880140805e7300ef9080300800c310025d080be0e577c02ca080044f03f36080bc08007c341c6d8803404200000f608006117ecbc4833c1d92440138080023b13c4dc8084082e3df0005ac807e1529e8002408007133568e080a408074e10031e8802a05dee4001629f32800201fc5580058278cb80002080044306c9148024021df4002a326378005a137d6400522da95000c20808ce9000224803603e7400006146b9c00223338700008081832f0000a080300800c6d001280800403da8800260807f3d000d0c80d00813d150028ec81d01ef7340006080017f2ed1e0802409db90f000008809408009fdb9a810809201fb34013c080c9cb0014f485d00804bf70025a4809c0a4e4ef00000c80027889f8002a10792c002a,
  0x86d4800600800e590029588014082dc8b0003e0802e87a05c00540611dc005c0803ee1033af48052031c800212639964020408284d700018483d808077f90050a480ba0805a9d000bf080220803b1b000b1c80b608ca7d70000808010156120006cc1b378000e044b7c001008407a500015c807408035650004fc80180800abd0d7f7480220800bb902c850808c0808ecf0014f8802811752800500800617c89618806a080094d00255c803808007cf1e4e74800408001c109a02c802a08d850f000078801808150a3000d6880120f83c400840800d8d013cd480360ab480002a0800b57070b0c80bc7dd48401c6090f8af0000488242081d869000c1c808a0804d0f03ce5083720821b09000604803a08010e7018228800c08002a12e31a08048080062b079050801e08015cd012e0480060a64b80074402fa0006c01d91800100802d4300d578801e026fc4009214199800060800ed100b20c8058,
  0x356bd00042080cf0b00029c801e045530002808049450047a0802c060b68008a08396ad00015480226df4d000ba0803ba5003084819ece9880001ab6ba84002208008c3002358805608002f9024b6c803408162230024fc810e159eb800249f0db000380805a0d000620801c07e49800481d8398009c1cb060007a05e004002a058088003c07ace0000603d504008242027004e0084a9d500003080322160d4005a4e5de80042080013302dcdc80223909f000920919ac004e01ba10003a0800cb900279c80260811593000530807808112cf001c408042cade94000603ff70001e085bec017e04cf380038080da29000d888034080017b02832080202bf96000de3d334c003c08002e783c0ec8028344844001eb666a000360d47fc000208042c500127080160800db70731c4801e,
  0x21840002c0804c0d008be880180800b150587a88082080037701cc748354082e8eb0000b480bc054e24002e0801fe7045c4880740800e1d0219d080180968e000640813559000378801a080006b0d6c0480300800aab0ffdb48006046d78004e2f4ecc007806725c00700821b75000ad4817a0800e4b00217882300800c61003ec8803403b2b0001425dc48005e08173b10002348020846b74001e092bd0002818d9e0002008399070004a08082080ed37001df4807e6d52a0009008000c102370080bc080020b02433882dc92c470002408172f10003088028082cbdf0002288024c17b50001e0318fc000605a8e80054080091d00480080080800eb10092b0801204315c001e08000e90343f080702afc900008811be00090080156b0e3680804208062830274fc80a0080580f0003fc813a0a6148030a08005030ad3dc80084864e401126ff3000008,
  0x25260004a0803029002cbc801ec9fb90001204477c002408cfe9300001c80220800745021420801415555800109edc78016808001610c0018801e0ee4dc04a60805921000b808064080009d01a9e8801a0844dc5000044802808000f113e5dc80080803cc7001994803a02dc3000140800515002fa88012026d74004208007db09046081786e2ad000fe02a06401500199c400480944a2d00001c806c05da34002208000ef0457c880240805c51013560803c0316c8001ed5519c003c0800907266de4805c080004703ffdc8052d4854800300915d21000018800208918bf00002c802408762c001c0810e470029ac8072079a1000560800191033404801e3985d803347d5d4000380803299029a50806407c098001a9c5eb4001e029108000c080013d08001b70f34010034080062b035bc8806c08000831b57c081d408007ed0066a8801e08414d90001a4810e,
  0x8009ad0ff60c800e01c1f0002a0739640030d83644004e08009710b93c080360580b4002e080121f0dd928802a47136c008a0801619006db08036080051707d0f4802411eeb400181ab95c005a740808004e13bfcc024208008bf2492f880f00802b97002828802201ca940036080061700c7f880320801387005074802e0800bdd004f6880360801645054324805608033cb0767b0807e0800347080051b009e0d00304af6bc004008083dd0019ec80060c3018000c08001cd0101d0801408001910f8048806408003f51cd40080c2080975b001ae4823a080928d0079e882340803e410005e0802e0802f090017f4803006f1ec00420801625001620802a08166550026ac800e0e8a50003a0ac77c008c080075102d574803a08001df0753f08020080041b028990801c7673e800021d551401de08010030544988018080051b01342880180828ae7000b588132c5c69401441b75540066,
  0x9574c002479dfa4003008ed75d000034803a08047990423d88066080727700026480320856e4500009880520698f400264860680024bc7da00028080359b014f10801a083a46f000044801e0815f350003a080540212f8009a087337300002480de96e0b800680801d1b1906a8861008001f300fca8805a19d994005a0800443008070800201aca4003008025810335a4804e0801b65003e9080600800d8700d370805a0802665004384801c09d81d100000c801a0a31f5b00001080180e81e0001008000e503e040807203b07c000208001c9080071300df19001e0bc7bc00761f2f3000a8c9c660010454ce780018838888009a086a44d0000cc80427dcf100060080151f0303908012085295b000054802c0802b31083a1c80e8187014002cb8f70c004c080657d00048c81823a6c9000540bda2802f254c8dc00b008114df00145480b2080047f11a06080ba,
  0x9b415c001833450c0002080697101301080184294c0000a08011f5000dbc801a06321800cc03076000e40800b6f45b18880520800ae72c673c801a080327b0049c08076080008304659c8060080df3700033c804208002e300e79082d8967220008408028070148e881660819d2700042c819a08017230020c8805e08068e10200648020610b7c015a62ca78003ecdc054002808001bb2e770c80260803fd304f8d080300800d3d018ef080160c2e5c004808060370002f48030930d14005a11e0e00036094f4400ae02bd5800021896c40018a28a4c001e08036bb0005688054150100007081e8e000d2080b01500902484fe08000d301368081620801c33000c0c80f008828d300014480320800d2b06ac78801c08000710927c08014629828003003d778007e46192c0006080003508000a313673100660801a2f0044cc803c02afc40006080139d0ce960801e,
  0x22eb7c006c044c0400245030c400fc08006490ece1480540801b4115d62c833c080061f00e34c8062080535d012ac08004080008b0453488062080844100031c800a08000e30784e080560849c4005408001a500a73c8048161e9c006a080023b04837884800aa95800c60800a6300684c80320803f65006658805e0821295001314801208118210004f88038080240b00c11880220800a1f54aa94802001bd4c0024080009d080013911518500284c36140012080332b0093488074080009502ccc0804208f0d400fc054374007e04f32800f010f1c800425d7b5c0216081b17900008880be0ab0aa500000c8018080521500141c80060800161053b80800c039be801040a14a00054080071f002d5883be2aa02c006c0804a45019c4480361a3ef8000813818800c608929c004608000e3022dd0818e02f2b40006085e8730001e8801008055510144d88044026b00002e,
  0xc29c0000c0809509003508804644a14400f03c336c002009d9e4000431e8ac005008b5f400169be3f8005408000e50b2f8080140801d09001318800a24e454008a08002f902103080140802f410039688096085016b0001fc801601fa7000a40bcbb8036608087a9003ed4807808276bf000f1c802422997c002e685038001e32562c00c20858031000248803008035e70183e880340e5680042e03aea4007808205ff00038c803a08003e50270c0801439d3b8002e022224004808003f100cd8c802a0d13e800241baf50007e0fdb840042153ab0001808006d301b2a0805ad92edc009208004e1017ae8802a246574003408009c717b4f480500800a5714948c801e08006a30eaef080221f158c006608002a513f1a080a8050f70008c067c8800341a9190000e0800fef29042c808802bb9c0054,
  0x944aeb000020800a0808a1900318c8042080b08d00a008801e083111d00015c80120ef868000808004090b303880224c7de4004201a6d0002c078c38005e207ce400ba080039700ece8818c083834d0004b081ac0800503017768823e08031ff013944824c5dbfc400660802fcf0004f88050b16158000c0959800012d0972c001e034ae000580800ec32a5670809601b86400fe080010d01b4a880400800ae7751d58800eb9b654004605b7a0003e05bfac000a02d09000680fd5400352242e8c002028927c008404bd24001208048550025d0809a295524001a080107b0014c8802a08077a7019c3c802a080006b0800125036be1001208008e9448a748034080eb070021cc8018023f4c0042121f20010a0dc4ec028c02451c019a082995700010080dc3c3e88000c08929ed0000308012397a64001a0a3bf8000c,
  0x21393c0044080014b080031d02a825002e91e6480006080478900d41c80300800fef0018e48006073b60004a0782ec000a080033b00a5a88006080062b0091ec804a164f980024180b300036a4587c001003daac0072080228701b420801e0830d190005f480aa08014a11639d080061120e4001c10731c004403154c001605cad800025a79640012876df00070080013703b190807408001c900b248800a08008bd00e5ec80ae01c4e800c834efe805e22331c40168b80ed400540274640046080e5370052208038080115f001270806470cb78003608008a50303fc800608140170002d0800808001d301bbe0802a0837b0700067c80820630d80044029080001e5d6bd400220588000032090c5d700001c800c02ddc400361aded80004080048100d0b0802a08009f700b0dc80120805c090171a880c6080018501fcd48116,
  0xaf648000608053e900e414808408042b50550648028088e3c0012080033d00ebb0801807ed20000208075a1002be4809a0800acf5e1ef880206c64480004084f4cb000120803808002ef3eef90806c6e56d80046080202d02886c80060806403000300808016880000c661501c020a080a321000560826818627000140800907002f4882ca0800de701d5e4806078ebc4002e01e10800b402271000ec0802ce3001dd880ea08011051f48b480365ab9a80022104c4c005c1de2a4006a3da478000c0800151012ab0809c0e1eb800481ac688000e061bf400280800481177dec803022afac000c08001330251dc801e080122b06e77880148e99c00004081449d0001f880ae0818bef000204801a036d28005e080144d01fa4c800c025f140032080051501361080420824a190000dc881408005d500d9148002080033d02e7c08066083eb3f000044801c,
  0x64de800264be15c007e08000df9f35b0800404db0800200c3fc8003c444ad00046081333d00029482a204aa40070cb42ad8000608009a900243c80120800049080006b187549004408ae30002208020c3003f3c8008176b6c01420805cf9000fd8802c0802a73002840800a04eb340014083ef400360800fb5001e6880060ad9fc000606ec00005870ae5000320806ffd0003448078064a6c000a08001cd120618803e0c84447000004802403efe401182fc39400020c2e90002e08000ef02e2b48018229a7c001208000e5035ac08018019d10001e080107300294c80d20800313012870850a2b5aa403bc0513c4004025ca34002618d4380006080214f000ebc802401cec400181cc2dc00044f964400023c36080064080003b11b380808a0800eef425c4c80560a91c0004602115c000e,
  0x6565800b4080095f470a9080cc01bf48000803b108055c08007c300327080cc08019db08548880540e919000140978b8001608006fd02cab4801a08003df026cc8802272f66c000e89238800722fa7e4009c65b3f4001e0310d0005e1c7394005a08102ad00108080600bf1c00036080007108000fb02d96d0002283a9000580800ae54ca520801208001cf03ee2c801408008e93160dc804e080f40d001958804008000610800463070cc9000c08dde0003608004ff008784802c45fd4c001271f048002a0bf1ba700000480a608028bb001668804808000e3087bb881020334d404f2126de002d601a07c006e080010f02334880180813d050018688010080005908003350b95c9004a08000c102cd74803a0a3a400014b71738001e08006a3002b7c801608003df00d050806e080051708005990039ed0018120404002a080001314c5d080180364a000a03f1fe00024,
  0x8092f30018a880421512b400620802a01075ef080420801fd3033ee481e40229740006080017b12c6788038080478300d0b8803c243710001008549af0002d083560bfbf4020424a48c02820c85d8002408001f70c4c10805208001a308006110148d5001e0294f0001419101800120801cc900137c803408091c100065480361689900054072918001e0801db7005db4803289d7880028080a3e100c31880840800241014730802c0804ce1000308800406f2d002f006e4b00028335b80053a08004cd00a83c80020802ff503fb38800a185844003608230a70000a8806203b464004c0800053080018d07569d00d808001e73933b4800e476ba0003608027d10f1a748042036e30002408096a7000b98801008003d702686880180803335003af8802c3302800010080002f080004f07c3e100380800f0b006310802a080341b007334808207ccc8000c0821ae5000180801a080002b08003010755bd000a,
  0x801ddb003ca8803c08188a7000ed080022627a40030081033700022480ba0846cf900003880480802113001a6880ea3533bc008208003f5052b908026084fba70000a481603f5e2c01ca08006b900a43084da0813a170000ec8012080051b57d508810003f88800200809a9d000fc8801c1de260003e021a3400220260a000360806c35000ccc803608a8e57000048801208011f503b04c802c5f8ccc006c080028105519c802808001370103d4801208005d1005280803c08000a7764b9880500462f8014408001a3050f6081cc03d4b8002408000058ca00080200818f490016c0801c11ee78002008165950003f88024080386f01a50080240806c2b000298823a080003d080029507dd2d02880bf98c9000004815c43dce40022082abe7000798807205d6cc002a0800397080041901590100080801ab90009d08036cd50d400b27247a0000c08000c70122588012080071300585c80209824bc0076c8caa80030,
  0x80161900103c81060801c8b1842c0804408016800f006cb48003408000b308000bf034771000e08098cf000934806654e188015cabe590003c08029470b6068802408013270010d0801008070a5000c30807208087bb005f7c801208052db0243a8832c78835000a007ee100198634aa001fa623d5c0036019e4000940796080012080013708001c90290dd007a08002a5014f00800408016f7006588800e08002ef01d194806408015b50074ac80242236140114080017f02493c801e0801e6d0008e880321df254011a08001c903b0908048080add500034080f008105f50006a08508081faab0006f081340803229082ca880280371b800f002abe8006858a8a8000a86447400180806b87004314805c0802e39035b9c800a080259300ff7880200802287003668802e02d18c001e02550000320331f4000a289d8800200c4a1801300803feb051bb880060a8b4c002a,
  0x24d7400180b084400362661a80042080035f00b8bc800608000b367aa488066080127932808c80060803085002310801e08cd6c000ebe6fa800480802405000698804e0800883997b1c804208035510020d880fc92dfb0006c51d1d8001608004e100ede4832a0800025081df8819e08103c30000e480c20573b800281ca928002008006a3007fa8800431f140004e6b6b8c002608000c70139e8805ebddbcc005a021bb80126080079d02960481a40ff48c000c09b2440026053470004807d6e0000c0a90e15000008805a02fcd4000c2bbadc003608164a70002f080242f74780042080856f007c9c808a080546d0012d0865e0800a610079748006084868f0000d8802c0344f00046d7ee3c000601ad18002608004251c4824801c0846d4700003c801e080285100acf8800e080c43700164c80100801e17014d84804408701dd0000748054,
  0x2ec48000341aeff8064a0a40fc000608017770043488004080d9f70001b080020365540040080577d000954805408008bd003054800c0823c590004a480727c64b8007408085e10003a080c60c93d630000048010d19394001808102790002ac80086e6dc4003a080263f00060080ae0f4f8c003008003f5005eec80120802a5f0007e080720bdc9c0024080275f0009cc81462452d8000608032c002801ded40072357c480024080044905cb208002082de40016062cd000e008023530ea23080ae0802db5000664813e0800469009a8880a0b4fca805c6083ae110000d480400802a9d0c3e1c806e09cf46f000010800c1de0d8000408000e502e29080780800c770012608020084b8030000a0808e0800853003bf48014080668b002aac80640803c850014ac8012080094f006810804e363b94007ec98118000608012290cfc9c803608011ab001f2080d298805c0024,
  0x13844400080801ad5000dac80120688f00064080003d0800347063f79002a2649540030a9e45c002c080203313336c808a01a7e8007609d1940006080069d010a10804a18eb8400480806631022ed4804808088030002d4802802f7e4002a0800ceb001a888038020968002808013490b6b98838408000b30be05084a6080004708000610472ad0120094a6c00720800bb901084080429a4d64006608028f70043d080040e5188002690aedc001205fcf8004e021a5400460ec9d0000655e0fc002605b3b8000c080130d151a208078080003507ac90801c13bfa8001208007271b59f48030081ffcf00009c800ca6181400540800a6f612f6c8014080669b012d9c80121c3808002e083124700024c80ae0802ab9009bd0807a5ede34007c7b996c021213442000f01316000070080006d0754e080180813f6d00345080300222f00008,
  0x85338d00004c80d8080074f05a2a4809a06c2b8007e08024cd0007ec805a08030c70092e8803008023bf007b788008080d6af0001b885f20806571015864806e080077904f928800c055070006c160a68004c0d9c20000649b1bc0012080326b00db30802a08000832af3cc8026080191b0037108184080b2ff000bb881f4617920000a05931c0044139edc0022080df7300684080020801d750666f4803a08121d9001de880440801e8f0247c080220f801c00302e137c001a08044bf00e9688006085293d00010c8040058bcc000206e848007c080413304eea0806217c2ac001e08032090005e0807075f48000b008003ad00bae0833c08042d3000c3885e008a83b9000048803233166c001008a09c00180803dcf0047948026080040f004d08802808072cb01bbe88078b59ed8002015f7b8003c5b9750002e080ae8f0002c48002080075193c3d0801204ab340004,
  0xc7fc4000c0800443018e14801022d6c4003c0802159007d1c81403a9a840358080470500b8a480c2082207b000790804812e4e000760806641001e0c803e080089b0046288046080101f0147e48020080034702763480b274e758005c2352100082081b551001404804208000610525788344081023b001100807ed67dc400164d92c8002002c2a800361b36d4004209ee27f000008804008011a50012d8801808005153715c880420800f95020e5c805408383f90003b48008080a22900058c803c0d36e40016080b5ab0002e8804208001a30f405c823009cb8ff00001c822008198e9001e6c8048b65b54008c0b6efc006446a124000e0fb27800040800191080022300a0e100081e6950001e4e27bc00fa08004bd23d6608084080234503f10880bc038ea000900cbf80001856cbf0005a070f04001e2c8e20000c08172330004888018a0cad80036,
  0x93aa040024080143b0038c480180800815235e54804e08000832f7a38805c0b7f500060686330012c08000670802d880a608035dd0093fc827c031c2c005486226c00266c568000129e5264000a081c58500016880440587c0000a0369e40014136ea40042a5c70001c208115430048f480540802ab9031bec80360350d80010082af01000888800c01e8700066064e8401b0c8cd0c01b608005111ea9988002c5acd400125f9570002a08070910025dc816608033ad0068d0810208009eb13b92480aa0373e800f008006d300615880580805c4d016a288168bc37d8000c100007f175980802029e540002408005d50029088172a4bdc402f071f494003608022730134c880300809ca300572880100802861054be8800c08007ed01a13080020807957000ecc80161f9200001e17e68c00060800617008868800e08000bf08001f30189750024,
  0x8000b50800647016fb901cc0800ef90173a0800c080959b0005588030080017f08002d700d0c900a8084766b00016880020801e2f004cc4800c023fcc002e92eaa000960800d031a4e4c8054085d06d00009c802417b9d4015e8fa4a80004080027733300080380803c4300ee7080040816e83000e28801e308f640014080288101217c819e0800841002ba881060b2c1400120814b790004f880c86d30e800dc081c98d0001b0813808001a502940080020811617000224807008242bd0002c480e60a06fbd000010807608324cb00018c80e608003fb155938839008797530000e8800a08002955e989c805a030450004e22056c003e033848003611096c0042080078b00b638801e0298cc004e0a0ab00016080078d0a01dc8024080093500a17c802a080032908003c700cb5900242bc2c000206fb0800040080da0f006600801403ada804ba0800b2900426c804a0800d550b2e1080164b8034002c0779240058,
  0x8006476790b0802c0806695002e288010080028356fb6880240804d2703057080120800029074184800e08005d548b2d08012080050bd2a30c806c03c964001808483130000a48012080008b0bb4e080660800827023f2c80600af90401d29eae1001680818181000120801a080040f2257048034080030101311c80a80843dc900003c803003776400560a6d0830000088018085c27f000268800a392b4400740c6e0c0006080f341000370809608084f700c904801602b578016ec6935402700fdaf4014c0802ea50048dc805808005c900456c802001fafc002e0800139b14d88800e080fe9f001c1c801208c5c990000888076248cf400800814c11000274809c0ec87c026a0811ccf0004408120021700008e16f5cc00480806d7f01c86c801e117b88000e080e8070026e4800408789490000248038080889300bb7c807c08002ddb3fe74804208000e93bf7a88066087ae9100003c81e894d38c01da,
  0x801393014988807a160bf400940800eef5ea6dc800808005fb2c8f0c8004372024000208091c1000220802210a1b4003c096190f00000c80180800649002dcc80300800c2500495c80cc08001c900d5b4808a6f5f8801e008007ed0377e880200800133077198800601c534004808003f10800469003ba5001e0801d210026f0801208001df00dbc4802808010a51e5d0c8036080016708002390b7d51041038aa10009408349e10000d8802a08033fd006ce4806801a2f4001e0801ea1043f28804c08000e3054d5080360ae59400020800281069dc080120a5aac000a080006b2298a880665b011c000e080085d02fde0801e080062307c16c8024091eec00bed438200050082b9bd0005008028d07cd00002085f9400d04610f400eac44cb800b01bd6b800e8064c98009c08002d720e65080840802c810062e880b6080a27900921482381f82f402ba30b8b800a601bad4001e,
  0x8001015bb6a080061794ec001e08008f9028dd8802a0800be9078244809a2549d0001808af8df000060807a0302b4005201f848005c0803d73000c5080cc08031b10004b88042080655700d514801c082187b00066c802437adcc00b6080014b08001b702ba990048085efdb0002388012080235300402485dc09024d900001481800800b930028ac8058083c9e3000054808a084999700016880aa08040f90019b480dc080f74f000744803c24f8c4002a290e80000208015c10014bc801c144da4000c080013908004550275ad001208157a50032b8807e081563d000dbc800e080425303ed70800c080e4800640396f0005408011ab004518802c080063d014ed0805a0804a23006bd480821c633800803dd6c8033c080341b0207208040393a2004b208046010003f4808a0b6848004e08010af001a548070083d82b000324800808023a700bfcc8004099c01f00000c80080a2914004c080021d0069e4801acc3f980010,
  0x6c7ec00260815af3000118803c0af0f0002208035bd0075b480320801229081a58805e022644003c080a493000e94816e1a00280024080568d000690808a0437ac00fe5da9a001ae09f4fc900000c849a0a6310000c051028001e2cacd40010080044f09afa4801e03de6000de080260f0084e480620800565856d60807e080100f006e5c801208008410a3600800a0805c2900752480260817dc10000a0801e08037a300490c808a08035710042d080460952bc0014ca4a4c00340802fe700e664800c080f93700138c80660800665008f10807e01edd4001801fd34006808001bb08004bd016695002a0801a7d0014008040b64a8000b001d920002a3964b400dc0821d330002f480028701d0004e08003f500d1cc811a44bb4004660800115018f24815808d9a4003001ca4400a6208bd8002a080055d32a38480a2080d8cd000480802470a208002c,
  0x8043e100937880060808281001fbc80442fb924000a08007f7029e80800216a1ec001c0803e23002d9c809c08006d9003fe4802abc6808002a0920a51000024803cd9c13400a808005db0e87c4802aa6843800060801d631a85fc804a2c9218007017f08800b03c1838004608001df0167c4803e0800313051f20801e080a529008d64800c0804717004e8c80100800c7300594c816a4dcbb8004608005cb097b5480c0029cdc00681ee384002208245dd000be886925bc3dc003a08029e900a560803c021498003e088e0f100002c801011450400483797c4004408008590180c4802a08013af041ea0801608001c108002dd009f5500247c4bec00844160dc002408063c10029ac80a40807aa10024c4803408015c504e6b480240800cb3015a2c8062604ee0002e0823a430000cc8030248acc00120807895009d808018046bf00026082e6b100068c801c0802f5706d77c800c,
  0x80c2d50001388020639598001c0367500018082d94d0000c0802408d4707000018800206aff40084027724007608000e903ed0082600bf740020a0800653004dbc80044cae2c001208012530e9a0080600817185000840802a02f97c001e0804115002df0806e08064ab01624c80169f8808003c0803a670016b080da08001cd029c5c80dc08024190143348030035544001a345bf0009c19232800340800f170491d08048080125f0021008018069bd0006608004a9249dd4808a0270f0002c0801163001c88800609297a300003480220800fd91266d8809e692d1400300c3d6c00662027e0008a08001df03565484b003c284025e0800ffd042f7080580978000026083729d0002bc80580800ceb0020648086089b21500005880100800053080006d0924d9000c080041b016440806e08039830067ac80040800c4103b9dc806c0a4b740012069d2000966431c400c6,
  0xbe40d400305ea984011a080189d00e5908076080003d07029c80b602754801d2080129700d56c8276bae1a800180826dcb0008b8810e11595c00260570d000480930e000347e15180012080023b7bf744804461420c00360544a0009a030a2c0002080316d002468810808562330000f880240802e5b02f030801c0800a9700d668835c095fe00022115e3c005c08008f5003194801c08012733dbd4480140802209014f24802a096f2c5000010802e569a3c0026142d18000c0800f430a663080340800377196e4880ce3cc3440546019c600010091b0000120cc29400560811e6f000e30801615839400020800d1f10c60080341a12e8001208002ef008d0c80ba1c080000140a163eb000008827c0811401000260800a030fe400060804e3d00c6c0803c08015972c5b788002100f3c002808035e7000a748002081f5470005308004,
  0x80d5fb0002508024080c56b001e5880ba08046b101070c80d60800d7900bf88806e08152ef001a8c84f6130b60000808047dd0008308006080010d01bb9c806a0800191083910801201ae5c001e045390001e08010f3268efc800608009f500f2b881080ac848003808015d701827880480803a3101209881420a0d66b00000c80d201b810003e2aa84c001205fe90003a08007ed00f6cc8032080181300b5b880300800a63002df880fc01bd0000160abb4c00020802fe7077230804602a0fc004208019450236408176d1ce1c021c08000ad01873c829810b6cc005a08006f115c73880060801e010087e48054081e029000dec809608000ef08001af0ac399000c080576d012fc080140cce48007823e448001c080204d003ff0800208018c10031c480180ec15c00582b712401320800b29005088807208005811d3844803c080d91b00183c808a0306d8002a33c3e4001a080708d0086508036,
  0xad72c003608c330001e080026b089dc4838a08006170036e0801c0805da30006a8807405908000060800a67023084809078c0dc00040803991009b34801e080081500f21080120801e8f00a44c8012a210380078080042500bc2880380808f3f001e9880b80800c91006048803c2a4380002c5090180016089e14002404743c0084026de400240430a400600834b7700045c803c08029e30165cc803811f68400480c32bf9000004800a080000d12e53882600827f4d0004d881480df428015605cdb40086080ddab0001d0800427d84801140801d7502826080901d9c40003c08004b108007570053b9001a0800d03002714801859e18c003608022e50112b881de0c38ac000e080c8cf0009a0807e0803d85049624800a0a18b00002083ec4b000074800c080b7c1002c44802e080027701dbc88072330b340060cae48c0080080b9a10096a4803608014d5004d38809c,
  0xabcff8000c0532f0000a08078a1001554803602ee300060412530006608007bb003b6481aa08001670161d0822a76198c0178080931f006dbc80020800aa952db18800a0804a41023f6480145c7754003c08026c9000e2480120800ac10025f08070080001f08003a914aa51001808032ad0008a0800e0e6944005e25f1580032038b64010c2c1e4c038ca7854c005e08011690030788096080eac5001f14800c02efbc001408019c7073a6c80420800bc3001b08804002fb0803da01f874001c069774000216046800de085b83700004c80420823729000298802adb3a6c001c08025130013a48060080018502d78c80302b04ac000208042c50127b880100802afb07a238804408005fb00490080180328f000100801633001c50801a080023b0c87348004080db23000264805a0d8240007e0801a0500138c80720e53e000148f0ab803120801ef7004214821c,
  0x8005773a88c4800c080314b001c448006c365d000840800f5902eba8800202ad7c0042080485b006c808142020184002608004c701f93080460800ef90396cc8072080017f0b0640800208000d301c754805e1c5a8000180aa01000420800a390b9c64801a05c0680076080ae6b000144800c030b94005022d45c00ae31fbf800cc08034c900070082b801ce10008408013ed003ea88028081d8550003488068080161b008608804202a9a400d25cc74003b40800653110038802e0873f6100015c80124db158002608008830028dc80580806bef00150c800608238670001b08056082019700008c800a060f900050211d300028080005308000c57e5d6100b4067458008605c0cc001009b0dc000c1d3de4003c51d134003e01af000028080001d1bd8908050082d359000070809008002ef006710808808000110d32608054080094d00a8a8800c0800a210023a081ac,
  0x36a20006805d650000a2fb26c001e0808cc50033c0809c080158f18c61880a408007270046c081de0804577002184800208000bf01430080460c0bdc005c39697c00460802e0100111080060526d4011c08005770dfb34802e08001fd0a61d080180800a31016f20800608062fb01c3a48036080042708004c100b9b9001a081485b00049c8064080fa0d001554813834fe840386026470000602775400d0257cac001e0800199029e988032080861700d8bc806a0800aa90034b0800e0800a8500d85c801e06f1b80006685174031e233b700012080023b0e72fc801c0802eb7000e7c800c2526b4003c09c50400360800745008c58803c0800f43001aa0806c0803a4b00a7b88020183b08007eb5403c002a08006110eda7880b222bbf400020802a9d07fa5080640801763003eb88038bb7168008808009ef72145880380c299804d2138d2c0236ce9bb8000a,
  0x1812d400281ac04c00440d5df4001205f068009c0800bb71e509080540886880034080003b080032908c4610084039168001a08059e9006fd48010049134005a632d300008329c80004231b1e4014e0800a6f0310e083a808019fd049470800202515c00c008361d900011c8012a9cce80034081c43300090080ba08006df412d7c801882e3840026292430007c035b68007808034130096d8812c08130ff001170814408062a500d33881508ba0b8006e0801d53074aac8018080006108000a708b5d5000c08000df08001910bc265002a0800e2700449080280826c53000060803208074e70017e480243aaa4c009c04d71c001c08002f502ce44801e14c74800020c5c5c000a11b170002c08002830065088052b54eec004452200400a20c447805ca12fbbc00d8296d940010080266500adc4802c0803445000d3c8028080041b00da7c801e,
  0x8034a50132848038080a43b000b5480227ea038008a080015b00b814800201d1d000c4080008308003b307ac89001208007c31a316c8020248fec00a8082f8a90005bc801e0a93280004080be09007110806e01af0c000c01d24c00040422c4001843c134009208022f70018208018082439d0004d080120800d69156a1c80180c4a9c007e090a60000c0801eef0100a880c6080de5b0003d4807008008e928103480260810567000370805a0800265071854801c097104000c0a599c06c069e964000616f5c0001408009350499288018080a0c900e428802e08029f30020f48006025f80000204334c003a080149f00ef88802c0807bb301115080240824b8d000a7880960805a170002e480120a3c56d000008804208031c3004a84804e42a178003c3faa800010080127d0049e0801430f78800102b01e8001a4ad83c00820800097080032b01de2100fc080adcb0007988302,
  0x8151db000bd080260837ead00049c8238452c640018c34d6400201074ac000a0afa10001a08325d300033480048c7174001e0a7208009c14af00016808111a30000f0804e0800d8704827c800201c7f0003c0801acf0089a8800c08001bbbd4d00800604ca9c00160800e870ee8188048081174f0011e880c601a1e400680802db30005ec803c0800dbd008ef4815c0912d400641d196c003c080c2770007d480b0514e1c016c08052730046a48246277e18028808145d90003a88030072c18006c29af60016a080e101004a748040080086900f96c80500801d6300254c8042080010f084aa881200813cbb00021880060801741003d9c80104a4d2c000208008c306854880840800f0d258890807c02c868001a0802e3900212c803a1629900038023020000c278738007c8b23f000aa31b38c002e08023bf01a220800c93b65807e6,
  0x800161099450801a089228d00004c85fe080030102d30080180800107080033b01fd71007e7e69b400740802d430020d4800401c47c000608000fb02f028800e04ccc400428b5908006c0828991000160801c0801357001e78803e0d0fcc00be0805d67008df08014702d18001615738c000e16c0c0001612d6bc00082c7ea4003c0800af172e66c805a04025800040800565005a90801a0800cf7002b9c8028080008308fab481620800ce5001c38818e69571c017408c072b00001c84e0080010108001750161fd005464adbc004008016b5006d5c800208002d7005258801e0800833006f04803005f15c0006042cb0001e0198f400640806b930009cc801e06c810009c08234c1000438804e6a524c00180314dc011402f3940020080a5d300256c80160801e95063168801e0624fc00300807ced012714805c08821c02fa0800eef02cb908294080293f0609e8801c,
  0x801b25004ca4800c080167511ccc480b60800751003620800a080bc6f000a2c8006080009d018600803204996c008208017bf000e8880680a96f2f000008800608002690252c480647d7b34005a08005950029408026313d74000a0876e25000120800c08014e700868880840e004000200800095080035f01d781004c35c5c80020065c1800300396e800280800cf700b658805008004d50084f88186080a0b70009c484cc08023ad08b3a4823008005510085c4800411430c001ea54b30002a08004bd9ee8e480264377d0005208059b1000ccc805a08ae59b000048801a060b44000a5084d00062080121d00667c800a08007f70753a8802008001cd07cc18805e08000c7146ae480f82fe21400700aa25c00540800e4b01b1bc800e08006530bd14880960800bfb01a884800a0939e2f000018801408017e900580080b20b771400aa04cf18001608066890033e4806c0457a4002a080119b00a4708060,
  0x897e610000c8803c08001a50426d0805e08015cd01dd9c80300826dc1000684803e4493180030101de8000a0aefb400080836d7500008c801e08059030002a8801c083e5eb000060800cae4098001208004071f1ab4800c09699c002c042b0c003a04374000080800d2d02ee50805a08078bf00841c80161986f00062080c6590002bc802a163b38003a1b52ec007a05489002d008014cb006250814a1bfdfc043e11d5e0002808000d30174f0801a8f2f5400f008178c300257c8046080074f0cc75080b008002390118f0802234071c006c3bc574000601cf68002469fea0001a0800c89029f2c801e0803611000af0803c0726c800462397cc000e080c6a90078b080100449d0004e21b01c003e080481300d6d880341449f0000c0809ba7000dc883d4149cb004006ff690000208055b7008a34802201f8780042,
  0x199ec00660342f00092080732b00136480f421eb14006208004814e098080f0029fe000be2d5dfc00660806ebf0082f8801e0805e8b00057c803808014990864ec803c08007e1549acc8016174af8005a16998c0030084622f000174803808051a300e8b4800a08002f90e5ad080380837ddd0005008012423f1c000a08035e7000fa8807282bbc402820361e00366080055d00ef34801a08006df0442a08016309b4c001a08001b701708080a2ac9acc004e906da0008208079f7000a5c807208006b92b7e68801a08019b500410c802e08006fb002d48800e0324ac002a080060d04afd880045e13d0000e08058c102ae5c8016080d73f0002588062080333507ab7c802208208c9000ae0805a0800bf5008d848050206dd4000ad5d1e800200dba1801080801bd114b73881420de7ec00a40802abb01c2f485c20d492801dc3a8fa000280818c7f0003308074,
  0xbff11000fa01d61c001a0acd38004c080013300d8f080380800293007b20800c0810ec1000158800c0805ced00be10801e4f29a400f60da27800280803037000ac8802c0807a9f003fa08046240d5c00083e84e400526e43600086080151f3338cc801631ae980014080042502af80800408041bf008e988038080597b02ee28800c08346ff000070814808003ad05d2a082ba0800151080019900d24d00e88d9ec4002008011e700253480e4083659500010480a2036a9001ce030f7401de1138c800020801d09022c948040080023b00717c800c036aec000860bf2c00360414a0001609ddb9900000c803c080017b02cc4c80803d116400107a8a1c000670ddf00054215c8800720825e3700077480381609c400160802231007b48800e5f1a6c00a861615c005a020ca8050a0802417053e2480c6082ae53000a28803404af400012,
  0x8003f10071408042079284003009fbaab00000c806e080068500958081b408825950000d881d40277b0002608011ab1926d48012b7f400003c08008ef26eb68802a080010d01249480180244cc004e08094a50001a8808a08000a708000e901967d00120e5450004208079d900217c80360461c0002a2da0b40018444cd40054082358500069480042932ec000c8c2a04003208017bf04a7b080d2027b0c024408002b308003e5005c4d000e080509f000d78803c0808d9b001610803c3411c800a2bf21740046080015b01baf880180820c3f000918801e080541100c354802c11175400220802dc704fc8080320800de7063ddc80340803923010ddc803008016070223d48012320190006210ace4002406883c00a6b92a5801da080049d3bae4c84b6086324d000078815c08001cd00ab00801e08001f3041fc4801a0806c6700f790805803e820001e08006410025a480560899c710000888054,
  0x36828c000c0803a6d0053f480120800329007fb08042051864001a0311f8002222344c000608077b3006558809c034e90000c0800137013068802a06017401020803bd7006000801e02de7c00121bed6000900703800018441b1000022bcc6c002a029618003a08001010335f480266af2c8000644ae0c002eb867d000e00801b2300a3d080b465ad7802e8717c98018c08035d500bfc0801c08509e9000378806208007b5007454801679e4f8002408028f7093570800608008ef00ae6c804e0800da302b488808a080068531241481f408019810009c482260809b2f0079e080800237a000042ce9c80044080044507e77080540800b9b009aa880300a88a8000c313d3000400800bcb3857d0801e08001af00b0348038100002b08000bf053cd5013608044a5022878840207524c00260800cb9006028805e37af7c005a0802b13009d98800c,
  0x8002d70715b0802428c2d8000e0802eeb089534807c08050b70263dc800204cbd00030085a9e90001d0807808ad251000020801e0802f050097ac800602288800460803d1f007734800e08080d7000c7080360f0764003c081237f0044cc801c07fa940002080d603000c10801e74d8740064055914001408015410a813c80de080574d008078815ab161ec00b603b428018438bf8006540805245007698801208035c300e964801808034af0610ec807e080009507a0b8c03808414cd00008880060806a6900222480480800dcd07066480061fd7b00036080014b083354801c0802345007d6480140800aa93a2e9c80c00817c15000fd480a2601ba0000a08007610023ac802c01b7b40054084b77500023c80a0083898f0006fc807a0805921019fe8816207f6cc00d8080e7530007b4805e0817b8700010882b40800655028a0081f20805b970009dc820a08005ad015388802808000a3015f188036080260f00090c8030,
  0x80539500d5d88050080095f0c90c8801c0800581003a20800e0800071097b8c80e2080007108002e3041a0100200800ae50041c0801e08011c00881ff59c003606a84800560803e650561ec8054083582100059c832208004b1005c1080780803a1302bf808018085bea300003080a40a004bb00000880b208025ab07d24482e438000056a7b34c1bc11ac340040080221b0197f4801a25273000c408002690342d88002327254004c080050300bebc803250088800160800e7d05baf48002090ab6f000038802e08027950c1b0c803e03d720000408000f100fdf880120800f175d093c806c0802e070a3f5c80126c0828007a08008f50027ec802208650990000c080960800ed501218c8012245610001a3f0554021c080133700117482fa080163300bdb0820208001194a32d4801205c5c80050080326301ba188028037c6800240801727010230802471fad8000608069b500029481020800d8b0773e880901576080174,
  0x80002b1284c081e0080033b355800801a0800115195a9c810816dddc000c01a11c0028080a2d100218480140804625002134804e08043cf00047080100829d41000090804e18bb4400620800943700b70809a08016330087cc80300802a5f015e048002080154903be58806c061de0030a08000bf080034702c93500d401a45c02280818e450002fc806008016190bc9bc801808001e700ef54806a080004706cb10801ea56dec001e08055f30008e88098080044f0740a880824050e4001a3c49d0016e03c38c0046080138b092e6880186d76b8004808491800780800a1f00994880020800067064d2c81189611dc00060e8f6800061a81ac01f20811b670000d8853006a108002208005f3012984809c08599dd00003c800e046b700006080012508004cf02d62d008a08043b50003d08010086f70008003c310002e042e1c00140800a3d02c494800c08001df27f77c801e080144d07c0888070,
  0x8382d500048c801e243f9000540808f7100058880662096ac008a532038006208076db006cd480360804705001e5880600803f8b023ed88040028ff8002c3bd04000520806cf5005c94801808067510015fc80260801b4f009fa080e208000f10acb9c8330080f293000714814408002c5006bc483ec099b14003c08006fb13679c802a08006fd0614508024585ef8003611f2b400060800c9506fe50803c202768000a3780fc000c081273900303c801e08001b7295a70806602e0ec000608031270307c88020080dc9d000248838a2f55d4005a22e0b00016081647100038480c60b014800ea08010910870fc8084080005909df1480960dd250005a0882d810000cc8030880bb40006065610000c08005fb0465788020080fe57000548807008162ef000d088024080082114c850802a080028178171c801208004c100679880360800f4d04074c801218c198003808100ab00429880dc,
  0x80006b0800175027cf10056088beb30000ac80840801af30012ac801608002395b5330803c0809fa300058880620567d400040800a7b9bb8cc80d82a2f4c000202c108007e080026503072480841a52d40174a65ebc02bc08000170c5acc82b4033814000a0803b5f008ce8802408002dd197fd0812013305000140806f610024c881a80812a2d00049880ba08061e100033c801a080026b0121908058080474d015d8080620800463090cf4805e08051c1034e0080240800151033f18802c0b9620002408054df00179880180806c59000688800a0a76f400240ea09c008a080c97d001128805608193b500029c804605d240004a123bd4001e0685d0002a080403100058c82200802fe70039cc80c613b1b002040806d7f0004f881820842a0f00005c81f208007450a016080d208017cb004f3c809c03a0b40006050b5800120b02e4002e0803b3901c2d88018110c580024c9cd80005a,
  0x8000fb080010f03064d0418080454100f77480c008004811380e480121c89c000c88e3150000408013190d2df88030080007f15f798804a067b1c0028083b87500042c80320800551004e8080040945841000018803e029be4001808002bd08b07c803603f760001882a15000160509dc008a084c87f00021080140800a1f16c7788070080b387004938801808005773b8c08801a174964003ccc6db4022008002810c9dbc811461d48400244b0c6c013a0a3516b000008801808845ff0000b8809008002f508005f30082b901060803d7300156c826c0e7f14004e033b48006a035ed40020080c3250008fc8058080013702a90c80e608085eb0048c8800408002f9cb5c80803c08f388003c,
]

theorem S0 : RSFrame.seg 52065077000000 52065077997134 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000155450004015050115510411414004045541005451414414451041051415551551514455454454541441451441055450515511011451541115455455550455555514455551451551555555554551155555551555555554555555555551515555555555555555555555555555555555514555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065076991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065077000000 52065078000000 52065077997134 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000155450004015050115510411414004045541005451414414451041051415551551514455454454541441451441055450515511011451541115455455550455555514455551451551555555554551155555551555555554555555555551515555555555555555555555555555555555514555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065077 * 1000000 ≤ n → n < 52065078 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065077000000 52065076991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065077 <= b) (hhi : b < 52065078) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065077 52065078 RSData.cov b hb hlo hhi
