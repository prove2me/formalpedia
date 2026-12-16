-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999886
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:03.783108+00:00
-- url     : https://prove2.me/submissions/cce270ae-466f-4316-a7cf-97754225bfa0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999886. Every even n in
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
  0x2e4aa8007a8a113c019c084b79100006c812808000b5080013703cd1d00ba0804807000c98838a0d44a4000c0803901000464800c086da6b00007c8004080109100492c804a0adb0c9000008801608000e30333b480d2069e58001e4657d4000615c2a000680721d000d608041b700a6bc8072080041900660080380409900036036f34002e9a27c800180947feb000018803c05c2e0005c0842ad9000508806c13def001900800209008fd081400800125080032903c49104a4883e980214080258d014580802ab0ea1c00060aafa000d20807c6700102c806206ebe8002a123914000a0800313029130800e3ae46c001c11c604001e31b9c0008008017bf02b840800c08124790000f880162c8014000e08004491086e0802a4fef5c00580815e3b00027c806e08000e500ff80800a5fcb74002408c79c001a08543b3000050808a08022e111116c95f2,
  0x80163d043ecc80c0d0098c024208009fdc217d080ea293f1400c67e3890000c73c9d8006a100006d11b944804e0802173002b3880aa080fd0d000cdc802208184df0005d08006040464005a7db2f0005ca646680030080018d02c1f8802208058a30002c4806208a43002bc26482800800ec0f800100805e0d00031880060800ef900fec48012050b08000c1ad6f0006608003290350948014080abd700046c807e02f500016c65bae8018c0803a31009990820c103ef800ca23160c001e1d99b800140831a9900010080880804541016350805408063b30002b88086080f06b003adc8138080031301ab1c802a6ef94800c00800edb0019d8809410e45000564944940070665f1c003e1612b8019c02ca3001080802615001980802a3dfbe4000e08076c3003710801c080152b02a6a880b004df68009a3e6784007e,
  0x800047058320802c01bd48007e192d7c03ac05c424008c2b4eb400540c8414000c07ff1c000a3996a8001207baa401d04f021c0166da932800e092e5f80036bc0bcc001e0859039000070801011c4300012063684001a0800665bec76880a6080078b029f348036080043f0046e080380805f27001f10801cd95978003c08004fd00ab008002062954000a0804b3b000c48809c08000f104119080140687b8021a081b04028408006070a69048042134fa80048080a00100336880eec1e12c00360800025077490807408025010a742880e2087f0c0008ca345c002808007555b1484805a08000ad0646b0815c08011150493688020afca1800300802405006d88801606e04c005c0806439007b2c8024080f38b000e2480340800397080066500402d00120800fa7003a208050080038f0be780806c351788018a0800335a46ed48030,
  0x8001f3034e9080202763b0003a0807cdb00021c803ccdd6c4006608004690664088014036730003c080025900b2188066082aaab000a9c80649ccf54000e08014a1006de8806603f14c004e08003350b8ca08232080002f0c8eec80c608009250a563080a409a50800480e8c1800240800ffb0049708022044a54001a0bd6c8000c08018c7019340807608007f700b70c803609aa5800ce080af1300959c802208002c5320a4880320487cc001246670000c0080016f31d780812a03cf24007a082d439000158834c080686b005520800208077410004248022080028101b588802408111df0000f08078080615b016da0800c0800acf0022688242080cf55007f6c80ee1eb538002019acf80126a85314003a194fe8008a0801529001194800e0fb278000a0801df9000d7480920800f4d002e40800c0802fab0005d8801e0807fc900965c801c04df940096082293d0000788054,
  0x2b470001861d52000200298a0005e082dd4900039c8036081068d000408802a080022d00f81c806867f48c01aa031f00030a02cdb40098029a8c002e080a29b0050a080660800e1d03b79c801208000590375f0800c080044951265880b008401f90000f8808824004803f20801307008ac4801008001c104bce48026080279500078880180a79ee1000008803a02d6cc0026dc92f800ac473d3000440800ffd065378802a05bbbc001e08000715bf9288004083765b00027080180801afb01500080380386900004082218000e0b734400520619980060080002f057288801414c8a00078080055d5417308046080224f021f0c817021e30c008897cecc00ea08003a90064e080ce080089f0088b48078080161500b7a4842408016d303addc810e0801ec500873080720803541001e54801a04ffe80012080f2bd000394803a0800251160800805c08000890228c8801c,
  0x89ec4d000078804e643794003e0806a8700c9e0809008007ed306140804c73f93800a208002ef042ef48060037af4000e08011c300ed8883c00ad3dcf000008811a6adcfc001c0819213000ccc800c020c34003c13a7fc001e080133700525080420822c430001a4805408001c9081c0c801208000590e1d808006080909b001134805c47048c000c08011471f48dc800a08379000200802a830b9710814e08247ff0000fc806008009715dde54806e08040b10017f881f8089f3d30000e8820808003cb15c1c8802a0b025c003208087dd000320809008c5dcb00004080f60801c2d001874814e0204480074080067f00505080e80800257407a00803cb9a6d8003008001cd00b298800e64789c001c03b42400304701e4003608372970001f880a8297ac8004401af90019e0817ad300050c824c08024cb05717c800a080018501ca88805608000a3080017f2f5d450010080016708005cb00f7ed00246a881c0012,
  0x319d40032080678100b018801c01d340000c08006797348f88080080db17000268802a08b295b00008c803c0801fbb1218bc8034080b2c3005304820408109b700557482de0406100028180c6000de0803c010444548026244d68000a0802a6500d194801a08000f1043f708034080040703dba8801408000e5076c00804019e180003008033ad00b0a0801408035ef00e378801608392d5000234800e080004969d03080400800abd0163b081d431d508033e0801db705918c824c117064004cdbcf6c001a80bbc80012045e44005a08345bf0003b0805e0789e400060805b1900625880020800175080038f03df7d00360443d80090323e78018c0800a750051a08004080387101d328800210000c1017fd480a201cdf000300b4730001608037a300293480120800ceb029220803c08005810b3da88036484e240194080159701f3fc820a080003505c6c08052063e04000c08000c70b41d48006,
  0x802fd1003fb881480803a8700097887b80853e8002e0800a670090fc800802fc84003a08a4f8000e08007450080548064083f23f0000fc8014080061f1204dc8018080a795000ebc800c080006108004ff08035500462000005c005b880260800335083974800608026690c79408004080478302a3188024080089f5489d0800675b5d4002644055800282d1188001a084be750003f4803a035a6000125314d4003009ffe400a201abf800323d5d4c000c66c854001e033260002402be380004080199700bfd0803e080187d004c0c800a0804bb500b1c0801425af3800a6080064109e73c8020c4f5ac04ae0800e3b4b7e90803ca89a0800c208039b30085b4801808057b500129480780800ed100773c80884d40b4037a0800fa7012cb080820800fa1142efc802c080031d00faac800c0851aaf00008c8028080202900927c800e0800b99001d30802208001a5045cfc8014080154900101c8034,
  0x1c89c00541635fc001a0800b5d2b109080a02fa9300008080074b51566080100afd4000aa076ccc001804b41c013e78eec00012355f0401a8080257300dc448002497d88000a094a42d00002480080995b4003a08085b7000ff080200a6a55900001080103eacf0002420c658004489cc00002e08000e30fd01481e64c3a5804023e6a0c02c0080047f08004bd008a65002808fbbcd000024800e01f7a8001e08041bd001654802208089090102d880060800f7f05bac480360800745634b30806210dd94004802e4bc0012a63da800522ca1bc00560802eb10008c88040080008b04ca88800c215af000382b94e000040800713532a58804e080032b0277ec805a081a5eb000378806eba37dc000627ad200070c5ee00009e5d89d40040042f0c0026080010d27959880040800e1d06c15080443483380048,
  0x808e8d0054a481b6080013701d1f8838a0810e17000b8480101bd9d400260802e6f004c48801e0f50bc001e08004c10047c0804c0800cb3001f0880682e69580082081bfd300011482240801a2d014b0480aece5010001c0801cc905f2388012080273705ccc480121a5a700078080026b017c40800608098a70002048042517110002a1c76ac001a4ea838000608009f500518c8028074eec001e08087a900c450802410000897cb618801410d1a000401702e00024210c780044050ad000420c478c015a7168f80278597fe8001e084d1310000c4802e03a590000c08001e7248f88801802449800444fb0400094080003d080006506b14900540807eb90019b0802c0800b1b1467588112506064014c06459402a40801bd1015d748030080067f1cc4048024080f281003abc807408001a500dcdc80480800277015a848012a12390001e08009a900224c8004,
  0x48379401fe080008308000d30f6d61037eb2f474001c2b089c003008000e50645b4801872498c00140817e7f0004dc801c080142101d72480060800751013f508002084134003a0800a7b016458805a0800af1020eec80187c74cc000c45abe40090081522100026480b0c0d39c00906cf6f400b4080ee7b00021480700800101097a7c82601a30fc000a252c0000020800ce300e16480283c77c4000e093a9001960d82ac00f004f0740324080033b623754824e0682a0001c08057a9001668800205c7140004b467bc000e03d8400016bb9134004e08e668007a08bd04f0000348060080002f0c37948036080872b003928800608008712dbf2c804e08c350002a5ff44c0004080010f090fb4803225a89000420801d71009f4c806c05554c009a08008ef0038a080ec058948007c1aff1000060807f8d0085ec80b0,
  0x21b29c011208003d1016bf080060800cb50a1424803602a5b800060803db5002f4c800208018e5011468803008072c700035880049f2be000a808040db04d85080540800443047538813e12efac00ce087f91900011080064020ac009008001bbad5b7c8018080024b013cc4807008000ef1691ac804e080321506f3788008039e68002841917800120803ebf02a80481880dca3c012408003fd0226ec82fa02d31800180955980060082a1970000a880501cc14801121708ec012e0800a75018128803c08000e33b4b60800c08001071178c8802a080091d0042d4804608008f95fca18808a0803b5f004af4800c0800c2f02403c8062082ab3b000308800a08010b1002244802a3274b0005054b77000046ca938007408010c902ce00804c33a338003608198af000d7480a408256010000a481620800445080052f00707101c20867439000094817e0801b830079b0804a080305b00df6c80060802ba50b33b080ba,
  0x801bd702b86c800c08006072fff94800e08064a3002b2880f00ab1b8005a01e41c0064080003b40d424806c0e9cc401b60807f6d000ac8862a08000ef08015480c008010c90016bc804409248d3000034802208001af038da880320228ec001608001c1009bb8801e1dd57c000e0872d1f0000b080403c5c10007e9cc93c0002080045500497080780889000030080dfa3002b6080483b3e90000c021c5800160802ab9000f8480140800a63008c74800408003470094ec800e0cc6800030100000d080008967cd2100cc08097cd0018f8802e08e8e3d00003c80b60802113056d4080c004bc4000d84f9ed00090080065b0afb108132080e6530002bc82fa4d9998003c06f1a00016081ec070014f48006080021d080040900e35900180807c19000408800e0803b0302bbdc809a3fdcc800440809d9f002120821010000250ced4080ac07a238001e090e82700003c803e062210002808016e1014e208056,
  0x1d9ec001c1b573c000c0801697000ef4805679ec58000c080f21b002ce08084077b48000a08002930426cc8054090d00f000054801e0800c41102ae080484ad990005a0884bab0000b4808c0820407000eec80cc080413500460480a66f7b60019a03a28c00be086f1000020801307002a7480940d3dc400f2080041909a46080703ec640004a0dc5c400060837bf5000560801008015c1124800803e0c127c00880be4ac0006080085d215a188030d02dc8001a02e1cc00a00278c401be08000290800061945ff902880ba878028c08002950800347017eb1012601e5c400c2080183b007fa0807e65f3fc000a0800049080007f184ef1005a21b8d40038b3b28c011e08002cf115350800e080217d002ccc80220807f3d010f50803e203e2400280803299023c948014080402500224c8052080085f00d3c8805604d9fc00280814f8f0030cc80360815da90017108042,
  0x4f18c000a1d74500068080afb7000e80808a080139102d724830a081f9f900025880080821a8d00014885fa88de6c002a080016f0b0e0080040808f6500088880621f91d4001c08015050263f4803608f6dc30000308024080099b06295880180899e5100004880260843c2d00019480100800a990200dc80020808dd3000f28800a0948cc00540826c7b00009c80443cd48c00647b4ee4002a22c3080044080021d08003550205c100241ce2a80042021bfc001c080402b03b0048020c21ddc001c080017b00c4d4800608004630771d880320802a9d000a2480180804205009eec808a3d8bf000780800e8f21eda083420824cef0007c4809c488974000a080004908001250a0f51001e08004552bf50c80445da5bc002e0800eb7002e5081580802b4f003b0083ea034cc400c641a6a0000a08005770e5af4800c7df9c4005a0802905006cc08018080366105a3f080420800371449bd4800c0842340020,
  0x8016eb03e3e082580215500058080316708e0808320080010d080062b01aa41000408005e7a94ad88018020388001a0803497078b8480101aac84000e40fd180096b0ec24001203e90800160863973000054800e40000020800047d35ee1402208003f10a884c808a05638800aa08012970d424c80d6732c1803500800edb0010a8800c1716b0009002213000160804f07005a3c801e0800067080025705ed59004a130e7c005e69e47800540800ae7112410806229c26400044cf7dc006002619c008609ea50700000882403bf03802261fda24007a0809445011bb8802e123e7c0014087f8a9000034800a0803eb9000d80801808025190021f0803c78c2e8000856ace8001873faf80054832c30000a080a4e1000aa4801a080610f00cbf880720800377004a6c802808115390001bc80721a83b000ba0a1934002411148c000871df4c0030,
  0x80606b00af348064054e7c000608128a50001e080121b07d4000e080375d0072a0800c03ca58004c0800043080065308ceb1003e0ee744001c08002dd0bac848026080cac30002f080f40856f8003046d95800a40800455010ca08010080006d0800139071ac10044080018d0231f880369416ec0052531a9800620802a5f00167c81c008000c708001a3063d450008080133741dacc8046080fb1b001a8880140855831000220808202b014056608001bb3967f0805a06a9dc006626e79000420800b23088ad4800a0808a5b0001c8803c08002770800419005c41001e0801f0d006864802402e6d400240801b9d03e274800c043524012808421cf0000a480460800095063300803c09d7b8000234e25c00040800f0d00b0ac802608008bf008710801e081b7ed0016348030080b9cb00076c82560257e80140050e58007c08002a5054db08012080051700dd0480480fe004000c08007e1027a2c801810e594004a,
  0xd900d00004080102500352880440801091022b80805a0802429004e1c80241badfc00225f1e4000301bdaa0000808eaadb000010819208bd75d00008c8184024e1c01a60801c09005168800408001b10cebb0806e08816430000c4805e080649f0015d8849e0801d530bc82c80182fbd1c00240815f3d00074480a41864dc00600802a13012b24802211647800140800949051bf0802808000650800599056ac100380800481163870800a0b6274002092dd04001c0b6ea40012080025100a020807e3508d40026863068003c80efa0003008002570a730080a8119f5001cc03c9a800f0060918000e1d614400780803e23002204806c1fb6ac00040347040092035818004ed0088c000609b6800012d60ec4003a080055701948880020408d4007e080770300a4488006080166f007c1c85b00800ddb41eca480660914bbd000030803e,
  0x3dcf8000020bbfcc002e08008bf0ac26080b40848eb900007880fe0824701000fbc83ee0802303002ee0820056f7e000127a7704003c0cefa400280802f0500e9ac8002082e28b0003d080a00874221000030800c080cd490008b8805a1c662c00380801c8b00af64801205aef00004080290300aba8800608000890ada248050070a0c0084080058f00b2fc821408046d5000534807e080071300fc908038080041b00560081300800e570056a081e618bacc00684d36b4008801a85c001408017330623fc810c0851f71000174809610e0a801320801ec705dc84806608035e700f7088050022ee80022383c9400320830433000070808a08000671a0b3c808408002f900e234804e080100f4e53d880060801675000c8c80a2080060d8ce53880d208000c5017ee4c0b808010bb04fcbc80300581ac00b6080642b00023880040800119a327e0805c08019a903518880a89932d800642032500020,
  0x80046300e28c800605c820005002c540017895f5b001160802fd100081480180739ac001e080006d03cf6880d208001010684bc80101132a4005c080968f0080d4802a021988003008001b11943a880667ba5c4000c485474004285a020000c08d578007e562c6c00040806c350014c48012080058105f820806e069f14005208013df0275a0801a0801ff301325c8022218c28001404924000160828ead00006c801a56b760000a08001af080037303186d00120801c3302e3f880360801ef7004314820424ab5404d00533a40022031ad0002408000e3011d788084042c0001565619e4002c080a4ff003b2c80068a3410005a3730dc002408014e70122b480ae0800a57190918801c274560000808045c7001f908030133b10000608000e9080030101748d00640801aff001f8c8008080016700a57c800c678d94002e080006b08003b9029bf9000c,
  0x84739400220800c7300786080720800bc300321c821608005c9491af08134080135700471880340800c77050700801208000350a21d4802c47f9bc004e0801f51063f28801c080110b030390802008a2a070000708060607450007808008bd013b4081fe076c0c029a285a70000a086418900006c804470935400341f4784015e091805700001080420801a2300db74809a0800f4d438c78809209e3efb00001481389eeafc00340801e71000abc80320803d85000538801208015f70089148046af753800120810fb50001a4800c696f6c0066081662b000300801e0801511014ea4802404932c002c0800a813e606c80060818a2b0005c8801c7e2820015e0cdf0c001602d528007a01a9fc005802673c039031b6e4025a2ba6800010080037705dde0803eb2dcb4004c021bac007a0811bf10001b88036080064900f66480220834603000108800208b5f1b000014801c,
  0x801d95000ea8802a054e8c00608d18dc009a08000590800251095e81003607c2e4002a08004fd62c640802625c9f4019208000c105b4f0850481ff9800ae08500750000d480a21fb0f8001c08005ab1fc5f08038080004f09400080121ff3dc00d008000c1a38e648048349ca4001208005e7014d48803209761c0028986ebc01702e7bfc00280800061028374802a08009252c10f080d204e3cc00aa1e719800b808004cf00ac38801a0804b43001c84804e08016a912e04880060f055c001c08009e3024264803c08077e9003a448006080220f03963080920839d43000304804608001eb044a608006080074f06156c802017fca40066080018d1be0c8801002d8e800844aa120002a037e84066e08003b3011350800c08423490001488028b07d98005008001cf030788801c08330230000f0800e0465040004080028d1b0204801e07617000a22763840014,
  0xdf5cc005a080074f0023e88006080228700099c800c156ffc0038072f7c000a08003d10370e08038080891100823081e01eb210036622fcc40006087f2803de081f2bf0001048070080227309b844803c0810349001b2480061d1018000c229b60000202806c004685f950003c080a5c100178880ec080042d080075100608100221f5bc40026080eb5b000730805209a2fc000c080079f5c6964805403e8ec00020800757298bc8804008000bf0808c8800608007370040ec800e100120007c0a51380036025b6c001a085808d0000588054080c9bf0036a0801e083464b0001dc81f008004490dcfec8126068208007a03cac4001008148a900012c84bc09531c900000c818208c301f000058805264a9c40018369d14001a080008b08002a51884e1003c08027a7001dd88016080036dd639ec8026080758b00f550805808002091b360080240800cb300e89880686166280090,
  0x132550003a08000bf16443c80a80804d2f02b4f4814419ed8c04bc0814b7b00051c807208003cb018fa8834808019b5104d18806e0803b59017fa4802a080015b0ba7e8804608007135baacc803e0a11e0001e06de0400123f46c0001c0806b11006528802008006112bb3f8800c0809c650099108024a58c1800160808fb70001a480980d720c004e080028d06c9d08016080152905718c801208199910001e0800205e19c0012d46818000a04e2dc00201276c4002a645e50001c0a3d58005c03d7e000187be81000180813aad0001008012080003b0800107716c5500e403d724042a080006d0e64c081c808005cb1ea230807a080832d000484809c0e1f4c0004080089b006474814620d2f0007e080397d00e75c803c080020900ade4804c20bb24008c080065b24f734800c3749e400280cbae4008c11eccc000605d64000a281a04c0040,
  0x1e73c001c0800bcf00425480183aa0f4000ea85488000a2c262c00860802a010005a880de1beccc0130458bbc00d8274e0c008a21dff8004802f268001410d0800006757394000c035d640010080067f3f1a34802c6850fc00521bc6c0002c01b128002a0a6cfc00340800e95055434800c17b404001a08004a9006c208028ace09000021072ac007e080065b0d6070803c02273801e632bbd405bec9e03001e00800e2734f39080420320b400040814d5500126c800e08007132623b88040080afab005838802408111290011a080060805f95008ea48072080254b040a708054023148000864a2a8000a08001df2d3b4c803c075bac0050080b4130001cc803a0927171000018800208173e300044c8028071afc00142928040016080e1bf006f308002080ecdd00014c80424bb798000c,
  0x800745009138801409eaa0002e080004708005d1080c4d004a1649300028085d71f00006080243e01d8006663612c00368a1260002c5ad2b80070080020b4e46988012024c2400540898dc50000e4801ac0c20800105663b800860daf44005408539d10000a4802e080dfc3001698802a08061cd01ebf4800208b29c9000020803a03602400da05220800220642b40174080177b05781c80188b75bc001808001251044b4814a0804937004f68867408017d5008ff080540abd78005a4488d4000402f604003e083fac70000b080580dbea0002008148130034a0801e18cc94006408000ad9157148038086e1c500008c800a01a568001408f2827000050802808005510041a0801e5f37b4002a080080f6aa79080b0378cb000188cdb800034080206312b598801e064c740038ad1b14021a080035b2b5bb88264928290025a,
  0x80059948c48c807a080010f1efc80801811f5f00024258938003008009e300182880ba080669b0095d483a20800101080036d0112910094500b38000696ca8c000208024290adf9880640801f7b029e5080c60801a8900afd48042095ca0001202ecbc0008080013702966c8048028454007e080b1d3002920802a0803a67000fdc802a10000173565e8802a0800a99a266dc80ba080094d009470814a02f774010e0800029412300806407a9b800441e9b90002ed66ca4000e08043cf0005d880280804751000be8801e227c4c000c14184c001808180a90000fc8054085f6e300024c806008009f7005b44800e0306e0039c1000059af937882c4083136d0000a080a85a8e10017408037d5000578803a01df04001808000f1017364805608262610010d880100274680018080131900ed18800c031290004e08018e50027cc801e8b6c38003c08247f3000c6080a20801d69016314802a,
  0x8002091502248004081396f0001bc8056080045d080058f00a18100240279e8001c0802c77004200807410c718013e080594d012d6c8076080015d1cbe70824801f1e002564edb2400fc8d0eac012c099906900000c8038080011907c9ac803608427e1000188800a0d9b3c0026cca6b8000630a3e40040080071fb2fc7480080802231000c9481082609cc00063331f0000a01a5a4005408002411a3094815c0801fbb01d094801a20f5480070080154100421880a46163a001bc7e0178001e08011a5247f548040081886b00045c818e0831c0d00005080720800a6f02a05c804246caf8001e50aab4000a418908008c50c44000d699450c00da08182c50018a0808e17cc4c0006080285d0019c880c00492d8000c082036b0002a0808c08010e7003218801ca58370010a0822b4700013480ac0e61540366082e1c5000078800e097a13100002c8004,
  0x49b4800a42ad40000428eb524004001ee7c0036390a500152080009508001611c4a4502ce0809a75000cf0800c040218006e0800ed1534d64804608000a33db3f0806808035d500080081669df2840014080661d001a0c801604cf2000540816a950000a8800c08001f7075120801403eeb8000c0239e00082080399b00180c802ac0da88001a08fdf4008a08052e50025c08016080013d01dc7c8156080384b026da8814c080050b4265b0805874832002a8db2030026808090af00090081e207bf340004027d2c00320804505002c30808a08005ad0214cc8048082d4f90006748010080062b0830f480364d62e0001211b3440048080742d003f3c801a08035710347d8802209464a700000c800608000df02e518805c47a2f000306b3050001808002c50936e080542eaf7800400839cef0005b881a008121a5000e1880160801a7b024e64800e09ee10001e,
  0x80f931001c7c80100805dd30025d4801a9b6d38000408005f300b3d081b60800655002c94802a0ad31001a4097b8e300001880140804165000bc0805409db680024080121d33ce50808818eac000203c7280000c080d76b0005388018071128003608e054008408bffff00007480240804253042734804e08059ff0016608054d24e38008a0803d9103578c844208000490800233130561000e081e45d000754804c08619eb00003c8008080001f2883ec8064104934000e048c58001208004930a1734801c08cc0cd000084801a08001af08006b900e789000a0358bc0062080238f001570803a038d9c00c004386c03aa0b1328002a08000471d31a4801c080139f001cd4800e095ee27000020800408030c701e6d8804208bea8300009c80c60802221021ac8807408031ed0008e080a208089cf0002e48022080181d002dd880360812b23003984807806fbdc001408214e50000d4800408829bb00002480846f222c001e,
  0x8013df2b43cc800408069650118d4805c081a7e500008c801c0f1854007208020ed040a2881a40832e39000660803801ec70000c0800053d3b8c8809605fec4001e0804c33002ad08054068908007808003fd030d88801208016ed001e2c802408189bf000a548034080026508005c900a8fd003e9255080006080015b018064800c0802905000adc802a0800e9545a5d080240fb7b8003605a02c008a080236b0075088072080201d0355cc802e080017500e358800c08003b301ecf081ac0919f05000028800c08019a900f4c0801008006470025e0805c0c23a8013e17cc9c0078045d4c002a1864d80022151074006e080286700096880641461c0001a0800283352d5c8046080064106f90080a8bc78d0004a08012df20a28c80940f6edc022e48256803c008682730001c8800c9c7200002c1b1e68000629d8e4005a080748d00af288034080cff70091808012096fb40008,
  0x801d7500232880780800e4b04657880185b4c280056123be4002208033ad003108804e0710940014080a3d50011cc801055b8f4001a08007610091c0807c0801b230204d881d6080715100c9448348087ea57000034816e20a230007c4307280006089d72f0000cc8024089f01d00003c801808001990853bc8096080cc1d00655880260250cc01b60c66b000460800f25001a7c802602a898000c0800565002da0800a08003d1080044f00b34d0018080cc89001a1c80120e1408006e38fa8c000a08004270305b8805a0800d8100498c812e080011b01064880fa0800425008664806008040a90042cc80088b5aac0028080c9df000624807a074f90007601a13c010a48aff0010c0230b800f62369c403907161b40020080014b0380848058080047f11088c803c08000890f5c9480b403d914001e08016eb001a40802602d31c00960802b7b0009f8802446dc80001e,
  0x801acf0011388010057b8800a4040b20018c08005178ecb58801c0722d0003008013bb00ab908090080065b0f45f0809e08002770780d480fa08009f5135a2082d808004a307ed10825808006f1003d40807c0817803000108806e08a250f00002c805e08b71000180800397be2000804808006499775b080080463600012080467f019d0c80820e7e28006601eeac0032080074f034b0880341094a001d464cbd8001208025ab0187a4803c08003370650048002080046907b35880280812c530004988002082f2ed0002b480784e856c001808085f900196c8016080135d03bad880de08609e50000e482300816a0b0000d481cc08013f92dc5dc839e0ac694500000880840530c000182cfc5000300809ab700035080120288d40016080038f52ffe0801a08019db16c12c8046877b600188cd267000480829e970006808048080142118d190800608000d3086c2c8040080af13000774805a08031430012908024,
  0x800241024500803c6470d8003a08003cb2a28a4804e0800347017fe8802a4a8b6c0314022c7c004e0801a3f014ce080360800fe9023b648010083ddef0004bc801a2b3120001cc94bd8001e1fe00c003204dbb8022c036030004a052a2400a83fb984005208fe680006ae2fc4001e0ad5e0001e0811519001d3480b60802ce3000c0880e495689000aea2cfbc012c1c241c00ee0808a6d0001e08036080044fa08f3c801207be100006080652f019d4c80420de480001a0808bff00058c8036781160002e080cc41000294815c0813af5000f0c80720801777008d48813408001c920c380818606520c025208019150038f08010058c5000200802717005890800c05b8f80028080107b1279f8801e080485501e69c8038056eb40004259d640056080014b0a5b68800408008f91b4aa0804e080003d08000715f1d5d007e0800eed1e0eb88140,
  0x80037322b664800608000b3015d6080344998a8000289c67401b40232440086080031d0582808004021108003638fc0400421e6408006008003776840a880902ee37800d8020808020c364be0017e080006d08433c8032024b8001ba42531c00320814f3b00047880600800b2da3e9c8802201f92c009e09464ad000028804e1d7e0c004608138cd00054080020fdbec00280801f4b0fc8dc806208395ed0006c880dc08ae55900003080b60802ec3002b0c80a008000d303d5cc801e08249950008e8808002a598002802473800683eaf6801501c926803d608005f35e284c819808c9547000054802c0800347130c8480c40803a4b000a5c80502d5194002a08ec119000028800c02b0000070080e197000420803008127010006c08120080170f001680808408000c5204468814003b5280012080099b0038a4800a0800067025bc08048080139f00e3708098,
  0x35d7ec003c0a9d64007211383800140ddcf0000a08008e917355c84260801ec101f3b0806601a88c001e080bbcf00a3c8801408065ad000d60800a033624006e405910002410ad9800040800ab50f67e08026081cbcd000dfc80e4080269b005c8480720800ddb6a5178810c6dd0d002422b5b3c005acf3f98002a59cf54000a080041b004fb080360800a6f00702c806c081831100035480200804c9303a7fc80ea1a9368004c08071c3009c00801a1059640120065e940106237a8002ba0807d9f00898480220800043136c9880980daf08007c05f520000c0c26280090051c78004e08006fd0c43448002af10480024502a80004e03728c01ae0812ca100112880a40ed7c002560803367007ecc801201adf0002008000e9aadd908064080b9ef00061880200224a8002a082abbf000c3480362b2b78007e,
  0x80060d013d3c80460681a80038081942f0007d88004080289f000bd080ae0801c4b01059c801a20a0e000100800067080024b25bb41007e080157f007ddc8084037f4400140ac71400060806a67016a188004080037304ad00800c080a0ab00805880120800ac1003924810408380b900014c854408141c50004ec80fcbf673c00d8080032901bf0c80320803d79019b08805a4c9db40006039b78002801e678003808675b30001b8801e081ba130006a4801c080c0d7000d44813a080760301a0c0806408017cb19054880080800a8502127880302697b8005408019b10052608016080022d06ae8480060803f4104af88803e04bd2400160800283005d00801802bb3000200800649051ef080300201b0000401d658000c0800ae72d7dd0809208007550024f480ee080b6ed00a530803208111a3000b4480180822b890000ec80245e5d04016e0803d1f00041880e40760f00192080553d000cec829804980c0024,
  0x80004706254080880800b5d263f70808c32d39802b608000591d238c803e14953000544f3e9800420801ec700506c8012a92460013e08001b115d18c84a48571140016080099b92c9d08012c9468c0024024ccc00920803e570263e0800a14c094000c086c65f000084800608012bf008028801a13a05c003c08bf8610000948064036774006c0800a21003ce4808c05eedc0060080015d3d8a7c801e033d280040091ffbf000018805a0800d2b0057fc801a0803e810025a080180815745001550801c03e6e8006c0800e5d0c4da081824fa24c026a0802e7f000728852002fb68004e0820bf10000848014080fa7b002e34800603f938004804ba780030086990500009880220754d4001a7cf450003408001cf009678803005b39800420800a610023c480420db600003c043e1800500800c0b002918805408e4257000040801c036a68010a,
  0x91c9801400ccd180294080543b035b70800a0a60bd900000c8036080092501a2508038659e4000240805e49002a6880300807a2d0008c881fc08005d5176e20800c081cdc3000a68803008000a72082a8802c1237300030080283f002ff0803009c1d001121b85a4000e080571f001a3080e8080051101428080080800761056c30802208044ab00a95c801a080273500cde88060823208001c080350907b3008020b8b7c000900804e9b00e1e080ea08000bf0526e480be0750f0003c479bc8025a083083f00055481c8083d4ab00049c812c234b1400ee08003e50529208122554d7c016c3ce0f4005608002e703a1488034080145901a130805408000a302806880121667ac000806f70c000402427c001801cd1c00380869d3f00002c804c08000654c746c802a039540000c0a9c38006208028030041848058080524501548c800e378c980046080f4df00090c8026,
  0x98658007e16e8dc003c08001b174ccf48072080002f0800067056641401a1a14ac005e083337d0001b080e00f9d900174084b9110003b882ac0a8c700126d5078400ba066430046208000430b4424803408022870f11c4801e081260d001f088024081a3f30008a080020802fdb0053848004383f94003608000e9013518800c0ef5b0001207788c000e08013eb000bf0800a080001f08004bd22ffa50024218754003239ae10000408018b3001e18800c10c05000120801c4f0022a4805c0972e8500001c805e080302304add8800608b76ad00009c803604fe60002008908d70000a0800a0ef6dc003e081198d000470808a0824ca900006481ea6e872800980897aa700009881f229c0d4001c080085f015b04804820e73400027bef480010162a6800380800241009de88004081d86f000090805c08000ad062818804608082df008ebc80360801df9024fc080360266f401fe,
  0xaecfdc00105d248400ea06649806cc08000b301ddc0802a080025711f9f48014078334000a080840500f0f080208697b0000c09bdb5f000008800a01baa4006e318fe8005403164000606000002707828c00608001eb02326c8034080c8e3000e7c804408f06b9000064805a42f4f00016d8791400300803ec30021848012130320000eb0311c001c08000fb0800313030a5d00261709000052872a6c007a08009f505e958801e33820c01d4081546f00079480a20800049080015d0bf8c101561f97cc05100800e570a436c815604881800100829f33000558800c080037301e4b0804808004c1004e00802408005c9204048800608001910e34fc8038080c2d50001f4800a080010d069708800c39fb10003c0800fb5001db88014080224f004b10808408105d900135880280807441005748801a080061f0bfa048048081e8590000c4800a02a3c00030070da0004e080fd6d0017048096,
  0x839bb70006fc8002080346d005438806c03e5c000060801169001cdc803ab898c00048080245f0d17f08024080001f0a09388002077fcc00600c69ac01f80802275071be4830008018e505cc2480280802d9d001284804a08000d301a390801c15b5c801aa080058f0f6d44821c303864000e30bed00006120ea4002e023718000822dbd8001c080008908001d31e21c100080913b5b0000108016080010f264fe480500b183c0004082e4e70009548062080014b2ef6288120080010100fed8806c081603d002e00863c19e1d80012080022d10ea0c8012080023b1c1ec0801c3e5e78002c3d6e1000820f2c34000660cba0000c08001b7533fb880f0061878006c05fa3000024add3c003a080ae9b00121881624cdb2c001225a2b000182184c0002603fd34001c05894400aa080df13001888800c277f30002801e300001a,
  0x8008710026d080061d1aa400660800305080059f0093a9008a080143b02c9dc802c02cb6c00fa0804e1700079880440800e590bc930818a7be70c00722ca0a8020a5a783c00aa080317f0052d080180889a6100008080ea082fc6b0002fc807e08000e310db3080b40849a09000058802401f400001808930ef000070800a0800edb010e54803001b54c001e10e7e00420532560002a0f8c64000e09dc30004e031b5c0070080fa21002a3c8032080148d036a30806a0800175016b84806606c0f0001e0829ca1000084801e08007d3095fe88038080085f127688801e081f85f0001c4806a3f91c8000e4af33c007e02b2e00240081b49d0000a082ee030dcc000a08002f54024508018080fc590057c080c808022e50d9370819808001df00c3808238080175d2b6a10800c08000e90104b88042baa23c001808003a90183fc801e64a928000c094d44f0000308090080526d00f9f0805a,
  0x15a194008a2cb308001a0811c5d00410c80040800b470af164806e08006111ac03080280202e0002a080010d0d26cc8036080059309066080120801051001944808027545c000402fa9c002402ac2400180233dc006c44bfbc000c080015d014544804424129400a208022db0d0280804608015290026dc801ed8cb28003c1bc0c00078023bb00012080026b00cb1c808a2d2058003c080f0f70001e08036080156500b37c801e0800097282258801e02be0c004e080fee9000360803808456b500029084b6081c42d0002848330081b181000d3480160801b65003108802ac4236c0014080d2bf000164815c08004cd0079dc80ba080c5c300059080462b8bf40020086351b00006480180dd0ec000a0804e53004e0080603bc7c0001203b42400060308d000380814bf30019a08070090540003c08017e1002028800c3379500024022f38000c,
  0x80364f000a2880cc0808df7012010801008031ed001b30802c08000e30d893880600802beb001108805a0812a73000c1c809608006f7012cc8805e0800e7540de8c8056080122900d75084b40833aa30001c88056080c5ef0030ac802a0802a4f0473088048092128003c01dde0000a4b56c4007201e0a8008408028bb0299a080180800bcf0090f0816403d4c8003a0802acd03b73c801e01a328000c073aa0003e0d3024007e0810c81000178801805a178003a07ad3c0096080012508001850323e9000ec84064001c08047dd004a7c8020079564001002b50c00980800c2f02285c8010324bac0086080ffa900018881ae080058f01113c8042d82f28007425dcc000e26044c4022401d2b4030601ef98019808077a70069288046080007f08004bd07146d006231ac48001602880c0066092fd000020c14c79000004804614ec20000e0403fc0034,
  0x8025e101dc94802008550030000c480e2029f4001200811167001080801e03086400785b4a24002a0801ba700b400800c15f7f80014082069900044080241974f800cc08087770089e082443f7e180062080033d0060f4801c0800eef003c24818808009431f65bc80ca09cc9cf0000188032078d240016dded28001ad5596c01625b0930008a15712c0340158f7c007882be4c0014160564009a0820cdb0010b080360815c31000354800c082b4e30000548068734b6c003403429c00d2080029303f57080200281b0001201ac5c0064080035f01cdf4812e719ea8015a081edfd000b6480f008009eb052b9c810a1bc440001e08000e90113a4807808005fb0453dc804295eb1000181d62a0005403e048000403dbf000620a1b59100001480ca5ba62801980e4d6800fc4a7e100024165c180020,
  0x80017b0ec588827609a6ac021405d894005455de140002080e4eb0029188036a527ac008808016750139d48072080004308001cd05b759000e08088430052f480160800ae70032a0800e04f1a400600ac364000a0805e0d00e5b080181fd7c0005a08006cd00347480240802a250034bc8008080f44500477480ca0800089080016f073e61001e6705fc00320809887005f008034087bbd5000048800c080b4e3007380805608017950037b4802808000ef131dfc808aab2df0004a15ada402b208015f700a82880a00800a39559d28805608008f902260c80460804bdf005400800c09742803e00fea0801d401d38000160803901000ef4804228a13000241f13b8000e08af7c000a0fc2b8004208000ad08000df78d255005a08001a50800233015de1008a12fdbc000608014710051008086081041b004784802a0b83a0001002f580000e14c84c0010084259b0001a4800c08001cf74436c80b4,
  0x8007b57166d88028204768000e480acc001053ef8c00f0210dd40026080044301f0608328070ad00068080139127c80080780801de10093508028067bc0006c08000530efdd880ce0894bd900002c8034bab01c00020800137080019106b5a100601aa52000780800dfd01c6f080040802ce3003f78801208001af16df6480020800f17084e00804201e4f4005203fa9800020800841a501ac806a080006708000dfb16001002405a468004aa08c4c005a0801afb0023b0808802a5a0020c0800a9307b8a88118186e28010a2e4344007e01a06800360cb1ac01d408d46f300004c806a080041b0059a080180988b0002008001750117708042080013d5cafbc801c9194dc0236038b78003c07abd0000a080a33100384c800608001250112b0800c0859c9b00019880660800f53005d3c80620804091000998812069f1b80034126c6000a82528d001c4,
  0x78420006208004936e941c803c90b0ec003408000c705fc04802608050fb00b8f0801c0802c5909f2b8803c080308509060080a40c8e78010008000e302dbb8828e08003df004cec800e080416b02c48080b8080373f0038d08012083cac004e09ae30003e08000a3051e8c802a5b1480006c0800c6102e888801608016ed0d755c803008003c7031ca4802c02585c00180804c3300bc148004080009d08001070762fd004408019a9001144855c7d61cc005c128f8c001c0800e17009a14804402257400ca0456c0002008003c71d260080107c7d60004808005092a0e10834a08032cb00803c800a372e28002c08130190002908034080624b006c48801e080004708000c70945854050080cf3700044c8048080faed000214801e08043eb019cc08010080189d063ae0808401e52800081ebe4800360801ba700236c80120cf0080184080008b048cf08290c62270001234708400100801a7d00a47c801a,
  0x1313640006080a5290001e0800cd9840800380800445bd0418800408008cb00d350806e080227303a964811808006cd00440481d6035798002eb4d314001e041e80001e701cc4006e02d8f80064080150500a56080aa73ca3c002a0800281010dd8803a082d707000b64800c084b00100003c8032057f58003442c96000ce08118130000d48054081889f000b8480ac0801b911883f482a80cc634003c084815b0000448024080c63500017c823204b630018c09624f100001881280be1c8001c0805df1001e90805a122c34002a243fa800800807e7d0008188124080134331faa080ec649d0800480a57fb9000008801c06bd00004e080ce0b0020c4808cb26b5c000a30c1c8000e0ce684001e01eb60007008000bf0d6e00800e0c500c000c1551bc009a08004eb009d388126a1076c02820800011080006b9d76294018080d783000b58803c,
  0x2c96e000060809557000f948064080003d080015115483d000e2975b0006608d464012408007cf033f248002b4d0a8000a08395d100011480da09629000304cc93000480802d1f0033a080280800e7d15ec7081020800281911bbc81fe88ca70022a0800259248b5480dc073b9c00260800e3b01212880160dda9c00320801b470052d8811808015b5325d888006080217d070a1c80860feaa000540817513000308802a30776c014808c07c01be08005d108b958801208055c9008f14802e0804ecd00ce2880180380280008204ba8005e2d9dec004a079aa800a008003d10099d8801815dc38001ea1cd3c001e0805d31005ca0800c68ffb8002677af1c025001c40401dc0803d03001964806408002cf0279fc80a827932400500e1a04000a0800139080026b02ec09003608465bf0001ec8038080f7ff0013b4804c1cb7bc002405913c0018,
  0x81d66b0018a4800a2eca280042080089b004bb480c6020cb8001a060904006c01e6140016562d70000e080197900b94480160802cb7008d1880ae08001195f5f2c80320c8018000405502000601ecde0001a08009550392ec800c0231ac003a1000017b08560801208023ef04c92c82820589f802580eeea800360495e4009c2908ec001e0452b800020803c0d0009d4807e43c828002a0805a170208dc814e0801c9900a09881046f6890007204745c00241b43dc01660290e8002608001990873ac801801fe7c002205c448002c3698600082081737500015c8002028e980054080bf0002e7486a4010202cfd0024c2958d8017444be300260081a8090014f0801e0802c35005564801c080b21f000abc80aa0825e73000b78800a0813b95000354801a080019910bdc0800a096e69700000c8086,
  0x80534100b09480240800b89003774802a04f290005008002e300a190801c0800ec3004fc880200800a3902b8b8801c33186000540800eb10b2758801a08069490004fc80ae0817177000bc8801008024670008588036080015d013be4800c05847c000802b8440024244e2c00160807ba1000b40803209799d500001480300804ded00160c81f808000bf076fdc818654c50000840506c8001c40194000200837c6300008081000800133020580802a43a75402f44118dc00020391c002440800a490035e880b40d5570000802b940004c0802f05000588801e59ca6c002c40c8d40022080009716a61080201843d0003ca7355800460d209c0026084c46b000040801e2be95c001c022e0c03c808009fd2d937482503ed92400e4080091d01635c819a6ad4e000cc0859969000158805208185f9000b3480428ab2e00032a9dddc0018,
  0x8002830314d4800c0801f7b144eb480701e8ed4003008006fb321d2c803c080002f068b44805a082b4ab00067880c6080da7d002f1c8084095898f00000c82c408005cf8677d480141dfe0c003c565c84002a0804a6b0024888012080260f01877c801e110be80016080006b030f3cc00608a900000e08027d10be81c804c06b73c02c001c564048422d2140038082d51500028c800a080335f0035408036029a3c000c0236f4004a09fed80058534618002650b43c001825073c0010080aae9000474805c4191d40016080003b080003d20d5b900300802c2303814880140dbe30003a4e7794008a08015f70e983880021104a4004008007370053048128080c3d3000154803a08009075b42e08038080986b0007f0804212b09c001208025bd0083c880420812b9900163482b20812b110004a0803abd884401b008004cd00c27c83c82a10c4004e081e2000ca,
  0x8000c102dc44801208016f902cc7880181bd408000a081ec5f0001d48050cd0a6c0058080664d0017ac801208132970002a0805608432070003f480ba028f0001d8299fd0018c0758880182dc366400766eda0800500560d8000c0800abd183b50803608245ff00098c802a21f890007008666b9000030801249ed8c01200800cf703cfe480fe08000e30c403081c005c0d0007210000b50a488c80a46e9dd4002a08041770004108012adf654006008020ff000a248046082ef5b000060805608094e10002bc803018adb40036085b6e500009881681e6448001c0c40e00020bf1e60000a0c1734003c0afaac005c022a84047e080252704f3e0803c08037f300a0f880360811b31002c648032033238006a55266c000e6ed238000c08fd855000050801213ecac000a0672a8002a050eec006c372a740020,
  0xcd0e002a80803fe90004f0803a022074004e6eac000014425b88002a08017e904739c803c080462500042480e4080247900175480c408003c700b06480ea020c28027208000c708005e702dcdd00224f0a40003239346c000c08019990059ec808e080f5290044888006a0c55400020801183008a988028080f7b100151880a20800c6d00b85c803801e11c0052200000574b950801e041244005cb58eec004e08020ef00f0a0802a08001d308007bb00a42d004c0772d40032080031d0a2e3080601d52d00004028248002c080968f0002b0804e08001e7013b1480c60d00b800640800283010080823a02d7a4017c080386f000e8c80a008005ab00e64c80664daa08001e080163d003d2c800208007b595d758808808006d3044c58811008018d7141c98804008038cf01855880540801cf91372b0804aad8b5c0064080108701266c80da863c6000ee0800e1708c82c80862da318013e,
  0x80011901d364815e01d90001664257b4001a0810a83000200800608012bf0027f48024832a84003a0800407005388805c080011b08002690e0381000408025b10012188060391ea8003c080e003000b40804e1408ec001802b65c00740841040028bc7e1c00920822ddb0000b880721ef70c0340080025100be8c84102b6e5c0028080546b028e9c80684b3fdc00280947e8900002480500807d7500c3048042080033708b600801608001eb5f40e4801408032290025fc802e080015d00e850800257c4fc001c0801b370547ec8072513f900212080a27d0006c4802a1226f8001e0800fe9006e2c8088080069d0049d480180801271008514803c0cdf5c004a5c6350006401cba800860866991000134803c0811c0f002554804c083a9d900009c800602f040002482a3e8002c092a7fb000020808a02e4ec00a2522de80208081235b0002b8803c08005290096c08030,
  0x333040078a35fa4000408016bd00f66c806e28f8b0002208057d10009cc80060b66400020122f00008a2ebcbc012404716c00f00802e6f001194815631b6480200041fa800580800f4f004518805608255a90004cc82aaa73a78006c080048100e6108050080051b371390800a080011500d35c80381de6f4006c0804451000a0480160800599018828814001d978001808004c100aad88054080084101b89080460801675000ad48020080baf100479c801e0805aa10072f880048b590000200800239010f40802203d53c003608066f50006f080e0082efaf0003d0826a0800e0900463c81f20804c7300042880280805f8002408009d900ab008030080e4d300042080b008000e30e4c40800a080195b000a44802a08055c90068888044065870004627f2ac00d20801c4b00126080540cb7a8008a074f040012081b497000240800c0802e03005f2880020800dff02d9048034,
  0x819ce5001758803e08007510056a480545a131c00cc36f2e4000c18c3c40004039cfc00180839db500042c8024080404500a1ac8054080078d09174c803896e7bc0166080343708dd80824c08005033e3898803c0802fdd02175081ce08000b30359ac814c08c247300002c80e208000bf0b57e880121c0404023c36c11c0090060dfc00121921b8001e072a04001c08032d1000d5c802a0801e131b393080080669400022aab76400626e3918001e09291ab00001c802e0800737099420815e0704fc000608013930ab77880a00854269000048811c08009551b3c20801608003d1019884804408003cb01fdfc811a08001f3031498807669b88c000c08046c900acbc802a18e0a0024e15b4bc053e08000d304cb4880060447b4003edc9f00006c2943e8003a0803aa501c86c800608005cf051b288050029f78007801a348000408000c70de3908056,
  0x800bcb01d75c80404e18840078230964004a0277780028080017f1282c88048080b9e70031c880320dbd7c004cc921240066084cb4d000030813e04cfa400e4404c9403da5b5698003c08009e300bba0802e080031d6a863c80360808dd3006528805008008cb0028e8800a0871f3b0000e4806808038cf05314480160802cef027588802c03dcd0007c0802e9d0027188002080094d002684800c0457c4019c282cfc0140080a4c30004b4804208076550020808016080756b00f11480d26d34d0002608007cf002a1c81180800fa1001be480020845b71000290800a080ae590012cc8002ab7858004c138a8000140811183000938807806a018000a3c5c94009008002cf396654814a08005c9002ca0836e0a62c4001c08013ed09e19c800e0803623082270805808020b10039c0801401be4800e4030d90004e081acdd000c14800608069a300032880760201cc0042,
  0x800eb7001750801210d66c000608064a3005360802a0886be700015480c6596800007038bda0027808007cd02d5908096080759d007e4c80100800fef0803ac807208000470800161048001032c2f28880190c0ef5800ce08001c908001f308938d000408006fbacf62c802c18b86c00042a0aa4001a0800e1701c1f08024125e18007c0804f49000f30804208001e708004250087e500f608001070547e080200807b4f000260801c080201106754880183997f80056080006d08001f70325650052080163d008298801243ec0c007208008e14ef7e082540804f870005788030082736b00006884e60809e23003bd4800a3dcde8002a03d404006208008597fc8e08010080178d103680801410479800221875fc0006abfa3800de0800b2d01d3948018025554005a0dba6800540800599344940802408047a50004c88014218dd0002e3542c400660fbd18000208001cf0110cc80a8236c54000c,
  0x8181250001748008070bc4001e0806803001240804602d0540084080026b29a8ac80c2081d50f00107880660805dc10157fc821608001c903ac90816650421c0032080064104d600801e0800fd900c82c826804c6a400960803497009d98805c0800f31004ab080e80681c001b80814e730024d080160ee80c00300801d710173ac8012080002508001af31fce100f0080079d006cc08026023314004c038eec010a08012df1b8ed8c16c01ab5000b0080610f018f10801e0800b3f01d27c8066122b78005a08011450105c48010080329902267480ae059e68010a08022870006ec80220801b55020e80806c0801591007a5880180812671000a98806008009e302a0a88026206bf4000608000d37c22e080beac10c4003c045b4c01a408086b700cc6c80b402cae4000e080df4b002de0800408000c1012b58803208007c3032e6c8084080317300a9e4801008003fd24ed0c805a0ca4b8002614a4f4007e,
  0x89138007c080024b00fc00801e08012df002fdc8048080003d16ef5480080813fcd000394801e081c463000508802804dec8002ab08e0c00a20800269008d0081ce08003a9c8bddc840aa87990000a0808dc50006e4800608000490800443076fb10018080167502a900801a08001b10224bc803608003056292a0803c0e429800a60d8c9c00120800d551b9468804e08006f104e00c8008038974004206bd08006050d278000c0840f1900011080580801f85000b4081c4237868004e0fd19c025c09d6bc003208036ad000f8080100801ddb004ce0803c080022301bdc8804a0bdce5b0000048054082c5130003bc801601d880022e04c67401fac60ad00036080b8550026bc800c083091900058c80120393e800460831d69000444806065835c001201d4d8004e16b444005006c5fc0030080085d0442e48052080027701dcb8803208407a50000dc8016080035f01d32880de,
  0x80132d087408800c27da10000655c22400b408002c56e8854801408001392775a48004081fa1100078c8060080049d00f834800ccdad240030baca5c006608002950a9ff88024b61420000cb7a098005a080077300201c8002024fb000420807fed004c64805408007eb4244cc80c63631e8000c080189d003140802408116170004e881120804fc000207f510001c08090530006d8807808000e908000ef4314190140080028d08002cf007df9054c0679f001f008ab109000090801e69b85c006024408c000c0802a83055be4806208001912bbcb880180803b5f006268806c0800a67031df080300800581005c308040bf949000920801ce1014e9c804603804000320a498400180800455021d248028080020b16d04c8060080e471000a148020c176b4002e082dc79000180802a02565c000c0814b4b0012cc80308db79c00485f2aac0030080059f0061bc80e0080049d07666c8186,
  0x5fa990007a0809ebf00021481c21f7788009c53f2a0003401f75800560811d530003f480100802acd0379bc81e84b672405940809ce3006d9c80162e78f80006081b089000144803203c7e800ea08004a304f33c801208822000040800c6d0015a88012080001f0d556480301f8d4400300200c4005001c004004017e77c000c02afcc007803321c001e09e91000388a34a0003a02166c00360841a0b000540802a0386ac00d808050a10308f48014080e68f00017c800c08386690006c4801ea9c840008e11eecc00303cbb5c003207ca20000a02ff3400241c9cd4005a08127a30003908024055ea8000608002b3005b2c80807c5d5401f81a7514060c08f9665000014802a2e77e0004e081f54700008c800a08010693d5630801e111f8400300802fa504aba4802a0826f53000780800c,
  0x81a561001474815c064f04002ed57290001808000a70800371025a41001208005a7003c3c801208001334119a88038084fa0f0000888036186e0c0018083ec750004b480c608036e9000be081200805e4500dea0807821301001420382d400180800a8b01fcec804208001cd08003f1009fd9002a0800c5f00450c801208002abd12e00801e0d08cc000c080357b0121bc804208003a9a70e08803c02b65000380808c8101394080301abca0002805d5d0002a1b129c00620850d17000278803a15edfc00180427bc00120800cb901d19080b61bac64010008012b50012fc8018150a7401620849bad0001b080020800b99ae8cec8166251b80030e09220bd00001480641988f4002a080004308001390796c900d80811c770013c8800201fc0c00840801079000f4480283ed90c00c61e5550006212d91c00b4080a759004f34800a080519700e07080180800b570831c08020080acab000e008058,
  0x8007cf27dd2c801212eef000ee080007102e46480a208000ad0800151025a7100c0081112b00021080240803c170006188032080046902f38c804608842805d00800c2f187c38801a08000bf08009ad013995000608918710000c8800408006df161910801257c65400b6080022d200a40801c079098001e0e451c00021f4a88005a080dbb9000224802e080005319f48880180800223024d9880422972dc00960800d811dbcf880360868e730000548026290de0019008005ad04ab80827e02470c004e081028f00021880040801ae3022da080121314240026080102b000fb0802a055dd40054134dbc000a17c1600086970d6c00222ddb90002a4044fc003017e8540044114a7c016c0800be1119d0c828409ced400cc08944bd00002c80280896953000024804808001df00df2c8026080c7f9008030800a080008b93a95c80309c55a4008a4920d8009208336a70000ac83c0,
  0xd167800cc0805fe3000ec0802408075eb000a28802a08005ab00289c800a4f701000080c0580001c0800a63647e3880540801fb5000ae080120801b55007e54802a08255410001f8820a08016f904178482120806ef3007ff080900800907054ad0809607ba94006a146af000320f8284006c09198d900001c81a23a179000b4080018d0ad1d881f20800d0300dfa4806008009a9b8b4148012080065500dc208050cb9180000a0802f4b0004d48014080015105d88c804203c7c0005a08564ad0000bc801603be200066c3de24005c08ecafb00002c81c06e99c400d84b516c01da08044db0023e880d20808981007d7c80200b23ac00300829c7b000694800c378c5c00120357f8007e080076d0859f48006049c1000240805945001fb8801201efbc00be828528006e084348f000044805e02ee90018e0a094c00300bfca40054080903101217c800c,
  0x7c964007e42cee000e2d79244012c08111df001dac8224110264008a182158003c1edb10000409f39d3000018807208013ed002cdc804a080025731c190807808003374a8640802a0825bf5000f0480781087dc00cc05581400f6080014b0633e880880bcc28002a1ecdec00627c05b000180800581003ee0803c080040f302948804c041910004a081bb8300050c804634dc10008608017cb24f2a48064080025f006d8c801a08000f108001eb06e829005eaf2444005c05a58c003a193e00010a080085f9d99c4851a0800923021b8880c604974c00900f67a40078080058101d15480207e7fdc0046080004f081090802c0805e2b0005d8800412a350000c0c41e8000e08113ad0000f480be0d914000ae03420c0002098060006a99b664001e7156b00012080004918819c80c206c038009cd74530000c,
  0x86d649000098800c01e140003c1858a8003408059f50002a080060808af1005364809044ce8c007a122bc0007c048bb8001817f8980048080dea10058088060358338005a053a84009026a3e4023a59f700013e01d01c00660919587000018800e081759100073c80840809d97002ef480721b82700028080004f0760e0801408000430432e88018668f08009089c81800961b779c0046080416b00261080c80800a6f00eaa0806c080d11700011880280800d130028c8801405ab9000d208003b30042a481ea1170d80200080064902a6b8800c0443c000460808563002a0c8056082139d0004d880be305e4401b2086f92b0000988058080120d010458803c3f7380000c080094900ad58803c0802f750017d0801a08000bf03370c80fa080035902b81880fc04fe9000e40800679093af8809009a21b7000018800e080008b07684c80060cac400012,
  0x2e89a8012808aaa9d00003883be9fabe4001206d128000e371ce400760800a3905595080260800fa71365dc803c08094e7001d748016080017f4a250081ce04aa84003c0800dbd004dc480260803b45004d2080120257ec006c080292100b6ec800a0809d5b0021908006084f40b000144800e0bab18002a7fba0c0012099ad0000c08001a30881a880369eda34006008002f9080032901cf8500820c997800f8088708b00005880340800acf0035708078080007f080010f036f61002c0801b6b000bf8831e0bba5404f608004eb056fa0800228129c0046022b30001a27c8ec0076088e4cb000090800e025c6c00520710d00044080015b08002090586a9003a1316f400d20831c870002d08086540274005e0814f95000138802008010730eae98801c08001df00d650804a01c01c002a17bca800420801b470021d480040802fcf00e01c801408483130000f48058080074f002c648236,
  0x321ee000d808793c7000050801e080096b00add4802208167cb0008d0802c649d68007c03e22000801e19a000340707e8007a0807ded0016c4809404866c00503a20f400520817ea900145880bc087ee003ae22bd4c0010080010708001c102529d0012080159103d8c080501184e0004c0320b8002c0811e3d0001f0804687bf94002a080006d2609d080325a79cc01ae084f28f0000f08464037388000ad7a90c000e039da8002e8efaac0006080013d13ad30802a08069b3000714800c22ef540038096dcd7000014800c0f4a8400160800f7f02e5f0802c0a664f100000880780800fb32fbbe88034d24ce000260800b890085b4831804764402205222c40024080085fc6762c800808020c30188a480160802581002760800c415e7800d8942c48001a47e6240010080027715f2ac8032c984200012039104000a,
  0x800f59062b38813401a21000420804d2f000ed4808a080052f011ed8834e26a7fc01ba08005ab9a9548800c0800827009ff08062d0e56c002a0e1428002808002a503697880260800a4901381c80040800029100005906cb650036021cd8003608000531ea824801416f61c006c04ab3c00040801fbb016df4810a080224f00154082880800a9303f830814a0a919c0028080230b00519c80060888c000aa0800cb90022fc805a08eb38010c2a41a00030bec440000c0800e4b003108805a1f6554002408035bd0006fc80060400e00018083af000f63fe7540140044d340012039220001e08088030025b4805a0979d001d208000e5080010f01356d036845e1c400160803ec90387f080240805c89003888802a9e8cd4003c0202ec001804308c00260800b2304b4c0801607edbc000e01c9b800ba093d1c700001c804c081eaf70007448266,
  0x80c9d9002fc480440f9cf400ac0800dd5001e848012042018001e080028302ca248050044da4001e0800059080015112430100be0372e4006608003711fd2f88122019f0c001c08002f5007bfc803c893d0c005c10640c003408168cb001d64808c30ed7c00d806b83c00ee03180000840800af31b73f8802608001df00ced4802e0801d75007fb080d8bb72e0003e980e64001e0800137080059501040900a208009771e49e4805a093c87f000010804c0818095000e88820a08000530644dc8038080078b07dcd4819636fe88026610b76c00220804e35000558804408004ff06455080160bc3c4008452c284004408001a31f4c0c801cc4cdf400260803a8700985080640801e3d01945882e80803079000498804832e638002c08082fd0007f0802a03fb2400180800757246ebc805eb423700002aa8ebc002a04ec880028080ce51000378800846ba1800a0,
  0x8000250ec838804a082a6d300040c801c2d5c04005a0802acd0019688012087396d00003c8078476f1c001802bf2c004208007cf02ea40805c033118002408d8c0009a08006551c41e4809c080172708e19483f2080e3e1002810807008013f9010b3080500a88900012045c74001658296000c6078054003e2291d80018094b337000038806c080794b008090802a08001d304e7cc802e0800029080003d0e196100480800e8f19e39081680f120000a8080035b0469b0811c0ea1b8006c300d60000c02784800100801ead0b87b8802c39a0100036158f5400049b1ccc007e08091db00a1a080600802c230007e080bc0800a9901886880fa0800095047c4c815e35a84800c005a388032a08002810340b4805408018130036a4801e080187f001c00801008001b10094e0801e080118d061c1482360464d8000a08008bd1ab4f4801418662c001608005fb6a45b0805a,
  0x2e2a6c009c0812ce500023c802a08006a1002918800c363f10003003ead0000a080003d0816b480180212ac00780800b471574648120af1e4401520806c290033b881cc0811c9b002940800e04916c0022080015d1ca5e0803c08388070000a8803cb0115000fe286ad400be0c2dd8025837a328002408005290800557006a81002a05f514004a712358004608000e50800313022be50054080089f1e234c800208000c10235a0803008000bf06050080882bd9d0006e01aadc0006132c980084343c000006233a1c0046080ae8f00bb98800c080109316959080146c54580090de18c8005408002f900aea0803408dfa3f00007880120dd2ec024e080009d11439881c20804c2d0344d4825895393c0060346c4c0352171ea000260378a4002a4a2c00001008024a10023a0808a0801ca50fdd64802408000ad04362c800809238c0076,
  0x800e4b31dff88234080022d11aa90800408008db04ab08803608017f300153c8012193ae8002c8c1200000a07db14002606f6e000760706d4000c01a79c002a05fef8006c080dff3000810800602175c001e0848ed50001c8801802bed80062081ab43001acc8076080d12d000af8807e07ebac003813ffc400040e44ec0090c9153c002004129400ca08011c30024608002080135d006314812056338c0154cb50ec0008060914003a080035f0800727007d71007a0800527214544805e0801e8f1743c080540500e80014080206501d59083e41e45c8008808592ed000258800c0800013080003b194401007408028d9000928801e0c7d9c0016027c9000360800ddb0220448060099ad4004e08011a515f13880a2080524b0103ec80aa083463d00023081980800133011e60808e02088c002608dac6b000038808203bd0c000c59ffc400d4,
  0x801e3d009ad0801c4decf8015c08000c1276000800e081d75f0006748018080f17b000d94802e080f9710043988074080029300c170803655711c00540808e8d003794807e081fe590004a0802403f0e80142066f9c00020d36100082020fc400242f1e1c002c0805d4f00064c801008000fb03744c80c6080032901b540804a01ab0c00d00800d2d0015cc800e08015f70f98b08414027bf80262084e00b0003b482ca37f4d000120805aa901011c804a080294700c5188010080153706fd38802a08021b5000bc4801e08004250138d88060061d88000c0c7bf0002626432c001e0802e5b001418800c0801d09000eb0803a67db8c001a080246b0076a8801e2c8484005416c694004c032cac002c1d5cc400160800053080016f2983f9001e0800a670043bc80d45fd574013208045550267e0801808293000300800a3900b090800c0816ec5001b28810e7bb17404c2,
  0x80025703dfb080bca65b48000c080021d03af4080280802f41000db0806e0c828401f2080566b008990834e14fd1404da05a6e0001c0896b99000018803817b2e8002808008dd2b4088803037b0a8001208039a100120c8012348240000602990400ea0392a0000608018d1010fbc802c0800c913349b4805208048e50154c880140800a130806b0807c0f10f80018039978000c2ba4300002080cb53000764805203a3c800320800047608ee4801c08024fb001674803e094a90000408001af50e938803c085dcf7000210801a08002ab00c04c80580a2de0f00000c803c0800e87002784802a080076106498080500f12e00004080017b5be5b88156423d44005c0806f8f000afc81ae072d68018e0801a51000b2c803a4bd8780018080035f0c2e08803048ac38000208515d700002c801c1000013505014801e027d80000e03332c0078114f8c01c2,
  0x8469730002a0801a080c665001f24802e01c6b0009808005b3004de080660944bd100002c8060409084002808050290184d4803e0d2bd8006a06a6a4001a080089b04fc0080301697e0000602485400660800c3101f838823e080089f00915c806227ccb801c00800b7b0416b8801401c8e00018080059f0953b08054058918004037dad800080e11180046080059300ec7c80860742a0002408010f10c51e8804608023e300092480184bad0400261e67300120bb02b000580800f4f00ab6085960800fa122c03480e808006832246c4808418012c001e08000b508000ef3f0d21001eb4d17c00b0080d4e700083c80407509e40026080003b12603880300b0d08d0000088078081fc09000658807caaf0d000b4a2a1b80008096c487000028800a080ad5d000ec4805408005e706a74c8014158b4c003c080035b08003fb0049550022099a68000e182f840016,
  0x80e819000170804c08019b1011028826608000df05434c81ba43c218015c0800097038940807e31226401dc0802ac506c3a480180bb369b000004801c0800737039c6c800208000e9080058f0144a10046080025f01de14808a7971000002a1621c000409ec31f00000c800ebfa688002a080097100edf4805e08006834957f8801a080122302c60c80ae0ccde800346920d000c605f16c0098086c39100008c80d60801e011af028801a0800e7100e3e48292080075108007c9002bb10042ac9efc01dc08dddcd000014801c08a7d61000024806e080046902be4080f6080064d3ab81480300451c40084083248500005c8060081d07500071c81da057998003661f3cc0046035a00001e1779e4006e3d4048000a05fe8c00060586f8003c080346304953080120800d1f5b5174841a080032b00b2f880620802333009ca4800c080bb3d00169c80b208001cf08001f7043e19003c0801db3042cc0810208087cb00f69c810e,
  0x80103911a624802a082abe9000078804a0807b5f000364802e2772480284036580021a080048bcf7adc81ac0268cc004008009ad013194803808018671aeab48076080152b00e32880d22566d401400804de1000f5c805208001fd1ac9d080360801a4d002ebc804e08064c10022088096402abc000810d90c0012082bde900026880540809c2b0001c0809c068cf800180b62a8002e080b49d005a24808c081ba25000e2c806008002cf080035f012c75020835f9640038033f04037e044eb80010dd06580036a915440018080325d01bb6480188bb33c0032c8729800886373c8008c287e30008808000290800065188221007408003ad06da388112c2b644004408023830c061480960e37e0009408004fd009c18801408014bd0361f080360833325000094800408009c703be74801e0801a870125a0801808071db00957080320800335bc782c80120800427003a4880540802f810006808018,
  0x60f8500100080007f02bcb080e0080959f003490835808002f91274a080ae08020e3008154809608118fd004e1880d20805c7500140480480d30a400020c84a0002a0800595a21684801c0450fc0092080d4f5006bb080540806f2f0154488012080058100a3848052080009d08001c902d60100560800d130c6044805208268d30002d080784e3540001235f0040020080032b37a6a480188d3f1c0012080d631000d5880660430cc0042058a98005e087d5210000cc834e0801087139020833608014cb30c7ec809c08ae64003e0800565043940802a080284900085480064ca320001e32d74c004202dca00130082715d00024080a208007c93ad004811a08d28800208f580800121143d4006460ae6c007e080062f095460803c11a588000208000df017aac809a5891d00062080029300aebc80240803ab7051a3c806001df54007808004eb00d84c806cc624140088,
  0x30e008002a0b0d7c00240802ecd000dc4800a057a38000e023024001e08000fb1605e080242ba6f8004808102f500011880223437f4008c02b03c00064ff060002a08003ad00725c80120800577032bb8800408f36b3000060807408022bd037258801e08036e300044c8040caea8c00120809bdd0013c880b005a218000c080259706bc60800c08000c508000e9071769001204c7d40030b8a83c00ea08042cb004a508300134e3002160b34040030d9e1c401b0083cbed0000d480300801b25004d148016132948001208025cd0008dc8066db35b800180809941002568803608037d50005c4801e080121f21c810806e08aad7700002c802a080215f1270c080220818be30001d4802a080029516f2d8802c09b66e500001080ee08a7b73000024802608012d10057f8810e0813607000adc816c0c6d4400ea02cb2000563b1d94000a08000897c1a60803c080027705a558802c,
  0x39b34001e066af8000e0800185ad3224804c08108ad000744801208019ab16a9d0802a0801d9f01944c803621645000063058a4007a01a33000a8043c60000a0b09dc003003a95c002a08027a700151881b00418c806f608005db18c7bc800e274e5000041336c8004808009710712f8801408003d7041b30808802b7a00030363fc0000e08015c103b38c801608014bd260a1880360877dd90000cc803208004a9134828800665bc640046080103f02d8d08014081d9c3000128801c0801f0f080eb0800208017f3073b5c803c1dddc400120293500006046874004205d380000a0c4e6c000608212290014a0808608dff4f000044808a0a754000120800d1f51e7bc802a08001f72c5108802a024ebc006c511c7c07ae0801a930f144080ea1a7c54000808007d364cc9c8004547fec0024af404c001e0444300014,
  0x800b7b018464803a08001a513b318807ebaa32c00320ee2f8005e08025ab00cd7480620e27480082080134f001c5c858e0519a801aa14e2840024080061f00257480260a8ee00006080a98b006544800c080229107e3c48016ac11300002051034001e0822dcf000170803608000a30c892c800608d5365000088802808004631f9e188018080074f01d148806691a604004808008230091d480b65e7ad000240886459000118805201b05400b618a298003c388d0000120eef7c005a05492800060808c1d0004fc8028080116334cb6c800e0b77d0008e0801c9900216c801a4056a000a27f5cf40208065604003e01ebb0054041a490005a1d0bfc00480819585000154804008070cf001d0480081ba7bc0070080aceb0002f4801817cea40042a3e1380014080102104988080c621391c003c14ec0c001c,
  0x8008e9012564800816ba3c001e0804445001ab0802a0800a63022bf481140801f1b04630c800a06c2a00008080bd9d0004d080040800ed52cf0588092080258d0c9d1c800408318d700039c80c608012310ba450805c08035e7022cd8826433a97000580810505000420804828c5f00036080122905154c8068080252700128c80640800067115c2c80020d5a780088103998002a75adf40012080003508000e51fe781004a100008b078cf4800a0820c210006d8802438ef5000200803a03001b10857648182c007813b26c003c2c419c0004091d7c00361a1ee800de080747b0008348002080018d246488800c08067cd0004d0803a084285d000114801e08003f103bd008002089d9cf00004480220803c29001b188048582528003632f0c4001209403800440803055004c908022093e40100002480140801c2d000ea480220859dd900012080540231d80060080095f122958819aa6936c0024,
  0x46810005a0800ed548adfc802811bfec0056afa2600024a24bf800be0470f4001402f24c01901a4ec4006802cb7c000a6e8cb0000808031c702df208010080074bcd56c081ec08266f5000348802cdd1110002e7e11340086082934d00018881da08016d31ff42485e8067444003cd0d0a4000a0811c800140270b0000c94b2f8001608006a3204ce48006655860000c0802ba50087d8803e08291590000ec804c365934002a0803235004260801e0803eff00059480660803aa9002e38801808002f924dd88802a08005d501c9bc8018596a6c00cc01b7a4002c05bce40016d3f368003608005a707cc14813ad14118006c05fd700030080189d26da10812608010bb015adc814205c8e000c80801b3b00b17080180800cbb0138a0829a1642c40148081b8830005f4803c4088ac00a8080033dce2d7c80cc,
  0x80035900f03c800208003df05bb70802a08016af03aa2c80042783040048081b2110000b48098ad0eb400480a11d4003a080091d09279080a211ff34001a01ea7800a202257c01060802e0d000918809e0807fc300319480660800101034960804c080170f1687f8c00e084467b0000ac80b80a35a5d00000c833804f79c0012082f78004608002773710f480260800089080009d0fb571001008042f1020970804e0800a930032ac81203a839c02de795848001c080015b03a560802a08006fd00261c803c0801849091704802608000e5021538801c080008b09c9f0806e09f934000a080366b00942080ae05a4d4004a08025d9000a7080480cc1a0002abb34e4006c01eeec00180b8db0300000481360a1538031e080102b026ea4800807669c00ac02b7340026080085d00a7f880940800955b3280080542a74280002081799b00013c808a08002590104c0806c6721b8006c,
  0x461d4c003a0a87b00068080018dc7d1e08006088689d00002c805e080034700a2d8812806345800343cc4e0001e08597b500021c803e08057e5000e78800a080003b0cf26480142cdb74003c5b7384002e352608001e08002a5023ea480200800943001b1c8034080decd004a04811616ebf800ea08006650028348432080a28300059081c81604c0019808003b9008770802808001012e1f408014080079d005878801632214c001a0f4e98002820c358005a08b4f7100003c80360800fa3009e28801828bbe800540cdbf000303d7bb0007a18709c00105a20c4003c2bee64001810fca4000c083d50d000084800e27f0200016080008908001eb084865007808013c331644c800cbeb594000c21de2400b01805240040093d75300000c8546afd7a8013a084fc5100034c802208017770f9a5080381aad40000a4c2924000c,
  0x11a480001a080019901b98c8004080098903347480020801307090740800a105414001808004630074648032081a7af000788811e1fec6c000e08032f300d5408234035cf8007ed65ee4003c080b687000b14853a080141b00e69080064f070c00700800e270e83148044047f5c00160800397163050805a083df4900003c802a080188f00613880d402c9600040031b600018040c50007808006cd00750080021060f40028115adc005416e63c000208000a3044c00800a02b674000c0821ab700039c801e0800277080051500c5b900080e7248009a0811cb300134481820275b000ea080914f0045ac803608017f3011bd080280823ecf0000c0802a087f6270000b48068081a231001fac803a08004bd0037f8804e0800301073dac8032926828000a089151d00003c800c08000e50800443026c7d002a080028300bc58834808004cf00f4c880ea060e7c00062494f8009c0800107a93800806e,
  0x8003df00706881320800d8501934480420800eef0c2a0080120e1f9c00501985ec00102c76b4003e930b200016021abc010e080243d0694f8847608003df006634832e040770002cb90d28000c01c4e0003a12330c0062080220f002cd8800aa7fea400540800259008484800e0955a4d0000108042b4c3a400360800623002a2080f0080030508003c701afc1002e33249c00740804b85001784800a0800eb7351498804ea44edc002c0800bb70fa06c80160d7748003c08006d9082b3080420801bc506a20c8026080022d014e00809a084736b00009c802a081ee530008b881440800871972c90839c252f4801400802a650c581881540804bf700333080120842a0f00021c814052b0ac000c0808df5000d04804c08076db001c74801a0800397006f0880420807dbf00060480280801a7b116d548138080009d0dd0ac80f00801a23005034802a1ea5300008140480008a080b61b0088f48076,
  0x311cc003408046df0062ac800e0988580022233e5c000e09f188000c0804417000470806a050ab4006802a3ec007c05e11c00d40800059459e44803418acec00ba08002650135f0800e08e8e710000348016325a8800bc080d2790071f080a608001af742c448180028f2c0020021de4001208a7ea30000e0803c671ed8001e08018c7148c94807005756400241000047042234839222f760002808039af02a810801a0809ac300071c80340800edb06db9c807ab01280003c080038f0b0498804e080006d08000fbd56cc50006dc6820000402b1b8007a3e840c0054839344005a119b2800428147cc001208011d700dea0801c08004c1237288800812b0780054043f90009c0824ddf000088805a05453c0006080025708d6c88012041ac40046080786d0005e88006025c2c003802db24002e080191b01d0108084,
  0x3d8ec4004285dbf8000c0270f0003e080052702fe3c80045f028c000627a800002c080ac9d005eb88036080493d0024d480820b0b38001a080031300d0cc81e0081b4ff0002cc80d2080076d0a6ee0800a0a901400421dae58004a08045af0201bc8004c9ad34002a0800251532f38804e08005cb031c7480060852ce500009080ae080170900485480620801a170109f080840800ce307a888810608021b500180c82f60800185019f3081b03520100058080003d080008304af41001e0801ef7100cbc8008082f2070000dc805828a8ec016a328f70001e08002d70800355004e5d001e0800dab02d2a880280800a8b05755880728c45dc016e1045c800f2080281b0deb9c80e408029bf026ee4805e081ef0d000180802c08032b70007188028080040901eb288014080486b0009508028080014b01eae0801e28661400ce346f88014405ef00029e0805e3900219c8236084cd570000b880280801327040728800e,
  0x3021c00480908abd00003c80180804b4900203480781235340092039c1002880800463078700807208008330210dc802a08000d34324a8801005a34800300800209379f68800603ea0c00300816207001f5c8078952d04003208008e9007e28801e256e04000a0823b8d0002e8817408002410461d0823a080007f0f42fc811408003b91266b481e0080022d032c1c80264f13f800040803ee702d720803e411a240024080096b001cfc80180ea5e4003a038c58005a08026dd004d4c810408005090044ec81740bdf5c016c084991500009c801a080021d028658800692bdb4004608234430000f0803207a5940018049934001c0800119308db4800210226000421eab0400720800de70010d8808a0cdf60b000004803c080863900af7c800a083092f000a38800c08000b5080015d11eb0100120800e95061d7c8080409ebc062208083ff000528800208182c000625c6d8002e,
  0x3876000080800abd0048d0803403043800380801fe7005ab88004080109d00327080060896b0f00006c800c082cbcf0001a4801e08000952d22b0805008007f70603b0800c2c4398004611dc0c006208016451804488058080b663001308802a08015970084e48012080249b001320802c1053f800520898fe700002480680801f9104b6ac80ca1d1780009801a8d00064089e4b30000d8801e08001a308005fb00c00d008a5a8a4800200800be1adc21880580511f8020009c6c8004cb32dd0001e0804307009cb4800608001373572e880265fa0a400461fd7f0017a080018d71cfdc819a0b97f80274080001708003551c2a8100fc79f608005c0a855000480800233082f4080220800eb702c2d4800608025ab06aa7080923a3b1c010802611c005404c3dc000c080e7cd00224c800408003fb02fe8c8044083416f000134803c08005ab0156d4802a047e60005a0bf5640004,
  0x66e28005408059b30107a0825a6b7eec01985c42e400588a339c002608200e70007408330080096bd9e1608018b5e310000a081bf370001d4803669ed9000380802fcf000c408054080025700c4a8804608e6423000054800608001c903fd80803212854c005242745800729a0a64000e0bcaf800ae337abc01420838d7300031880962a8c4c001a0829d23000c0880fa0801b8305aa1480a808000ad16aa5482be3e8fc8007a0801b590010dc800a08000e9016fb08008097360005408017e101d1b880120804cfd0004048042046930004808003976f7480801c080b6db000fd88024080015b1bf000802408010731d305880fc08c940002624953c000a04ede0006c08016b50383e8810a032614002e08001fd3926288026829da40018072854008208026050021d8801a08003c700c68c869608008a5003b78828e08026d50a00848036080386f0013308028,
  0x800f4739499c80840800d0107f1fc805e01a5c806662d68f4004e080008908003e505136100ae0666e40018126c6c001808001d30088ec801e08009c70083e8801201f3ec002608006ad04ba58805417c45000060810f73000bbc801802566c002a080040f8cc3c0801809987d3000010802a08042d3000eec802a08012df01b0c88048080204d041728802808002d70dea98815e0802bf300065c801e0802ab90282b0801c080e663000c78801208008ef01b24c805c2ccfb4002e08020ef0026a085d8080eb3f001ff0807e0800a9901700c805405383c004c469254000c08e0f1d000024801e08008a50028e080120800f7f1cd0f480720905e80032137ef400c40802141035c64802006bc5400100800c6d01c434801e0a2ab0001808064670059a080149e396800280bc3880014080a493000400810608323c300008480b402d2dc001a091b55f00002880780803059000c5880280801297004c6880a8,
  0x180000d96952880ae337044004208057d300961880cc0a59f0000616314c004e268c0800140805171018140801612d08c00380800167029414805814c8d40006678df8003208020470526cc80300d8854007801e074001022b18c00180545f400241eda1c00240800c2f001a1c800e67b3e8004c64eea000180800053099ab0803608009070333b4805604be1800420803d21006f94802e048dc8001208d09c002a08000a309768080cc7e5c58027c08099cd007350830608010510ab96c803c05d29401bc20ba0400c0c1481400260809c650006388036020f54002a0b3978000608001c1018b14800a08057b500070880080a6eb80052049f5c00200bf12af000004807e0806f1101f868816c08006d9a2c18080241a032800a450e810000c08006cd0092488078209ed8001e0800eef00a57c8090,
  0x2879400301a739c007e062ad800060882dbf0000b48030080166900e72480481f4424003c0a5e4c00a42658ac020408382490002e48082194d3000a8155e8000380800c919144d080ba100002b83534c84ae080044308bd4080ae0806727002a0c801a0800a7f94aa5080340811e5d000618808608016cf0b0c448028080092b00185480560544c0001608006b905db348002080723b00a63080c4080139f003f48803c08110c9003ed0803e0203e4001c026994006608046090412508032080127907222481ce2438900162027734000a3d88b800184dca78001208012df000bf48020197da4001008007eb842cdc800208013d5058700805e150b7c00060809ba70008e880a20800c8345c6cc8212090f15f00001083ea2158ac0006083fd3f0000508012080006108002090ad68d0016082c9810005a080180816ab90024f0803208001df080078b00d3dd006408115ff00291c801808250eb0002ac8006,
  0x86c41f0000ec8024080202700d82c80d2832520000c132ae800960455d40118086a249000054806e116b3000ac6807a8001808003a90909a8801a08012af0400e4809c0800455055834803a0538c80038100012501edb88012081113500466c80de029408000408000c1080033702a2d1002a080036d37f08c8096080047f016350805008002a10b1490804008018b9001e90835c0289a8021c0800c0b0050c082520801d4b001384801e080003b080006704a8a1002e030b6400789f05ac00362a06a80006d4ace40036034410007e0800293052aac80260805ed90003088012080035b0f8624800412ca74002c4d45d400340800e2103c12c803c0881ead00012c800c080238f0066cc802408024bb0b6784802c041c1400c408000a36b1c6c8018119d3c000608029a700e0b88060087f6a90000a880ce6796fc005e080170f2a4710803808002390a7a80800c1b94880028080ae490083588012,
  0x3de3840036179f28002c0800df301c6908004081022900013880020c996b7000004802e350868002008010730b5708800a080eacb0003b48032132f1000d8080009521d940808408002775a3a488066c7756c000a08000c71b29588032080753d00a8648010080019900dd1c80680f5ecc009c2bfbf4004208069710041488018610448008410001010743b082280800d8726164080c47cc0c80050a6da5800840800be103c73080048d65b8000e0805777000c4c802808064a30014ac803e04f6a0003408003f50425e8823c0800e171d554081c245f5bc01620802231004ca88016080002b112164808a0b3688001e0801a6b001164805a0808843000408805a08065fb01826480200800119020594800404d22c0006080018d03f840803c0800a7b4a6a7882b2b3220c004e033a3800b608000a708000c51c889d000408ce7d100006c80cc08161f9002d84800e0805aa10004a0801c0800d8b1244b8800e,
  0x8001f704bc94802a1f85000228022810001cd7be180024080102501d4f08078080096b001d40807809689bb000030817c1298a800540812acd003790800a36cb7c00620802f5105d63881720800e5d08ceec805c038c44001605ab1000620db2240030099b9c001e414d30024402b908002a038ab4000c9fbbd40078019efc005a8df6d80080080028100d4c880600a1916300000880ac08002e7084300803c0242e80440081f183000328800ca92ef0005208011470027848012081ea4300070880f208625730001ac804608000df07e07880323684ac00600800b51001994803cb312540006af83d00012080007f080011b8589bd0010080a3fd000c3c8054dcb12c00b00be723f00000480640daf640018080994701050c808408026d50182ac807e080f4990019c880120802263000a5c805a6962d00108080074b1633e0852e0811d0d00045c8318,
  0x802b4f0034c88044083e653000290804e030f5c001e080121f010e288030081a3090007e880240730900028712bc0002c080275503372880060386ec004e138ec0003c5f1e3801c0081b2801580802a2500c658832a13b3ec009c13775c0058080405d008dfc8098357c1c00820800b6508f868805c08001fd254a70802e6684cc000208004c7070990801c08001a59914b880021177f400d6062538001481a580006a080125f02ca9c82b4080060720cd2c801e0815eef000158801001d3880036082c851000bc48042080001d17bd888018080006b04ffc881921e8ba400bc2d31b400be089f5cb000030808abf53ec02d005c88c003e08005572d3080804e0802c41000adc80aec2bc88001ecc96640006030340003c05ead8003a08014b10ecb1480600800e350029ac80c8082a815000d548024020314001208004c15eb51880a2,
  0x80e6b700153c80960801a7d0053b88072080313901dab4803e080043f3bdb4880181e155800400810f070001f8800ea8644c0048229f4c001e0822aa7000d108018080240b0651e0802e08085a300027c8176080110b12fb1880420cb41403a22a21d003fc0804db1024bc88022080ba55002bbc8006d620a80008080016716fca8800a49c86c0012025800000804c430009a08006df7ef3cc80124f3f08002608002950496cc802208007b5163bd88030080001f0b1fa8804e081618300150c800e054710007008002f50284d08038081bbf90019a0808208004a900542480c0080207d02193c81400800d01137e9482ec0849fab00012c801e080041b00bfb8800c0800577002c708066080099b0073d4802c0804043025dec8078183ab4001608008270186f08072625af4012008004fd002cf481e208009c7061568804614af84005001b23c002808ca9c00060800da30648c0803c08000e308000f10b20990018,
  0xbefe2c000a080000727de008098080022308007cd0087d10022080642b0023f480482c4d2c004439f9ac0034080038f01c9bc803608012b50d09e0804e080919d0002dc800814da0c003a080007f0c1c80805402df18007802bcf800420800503033f3c802ac2c3100008080033705b70080049305b800140826e3d0006b080469ad0c4005a58347002b2b80af40038080051508007eb003a6505be074240003c0be648006408000951e7b0080020800bcb004aec8058bd4f74000e0804e170057b080280817161000120800208019c700c524800a08229f30000a8808a2f9b74003008005110581c480a2080570500f270800208000a7080066501fdcd001c080055100a3bc803004635c002a42cea000266062240036aa7868006026757801cc080156b00d110803c1d7e28003e04a97400b208006a3c99078800c08009052c832080020807895011a048114080538f0183948040,
  0xe82ec001e05d980000c0800a8b015e3880100804d9500bc88800c074e5000720801639045144809c080037708007eb00594d00680f5944019e966368003408008db0320a0803c0804177000708805a08003130099fc8020081fcaf0018648010080878500035480360800f9500e508806610203c00a8478a640690c2415c001a5abb78000c0800139010220802208002c50788f48008051344000608a385f000040803c1ac7e8000650d94c00040808d0d006654805c0561940066080042d865c308028037da0001e2a978c000605ca18000e1096c4004e7b3220004e080568d00754c808e05ce6801345ccfc0001e4110bc006a0821b0900045080120800e710350dc80bc2dd0fc008259b050013a080f0d30002ec81f2520d38036609985c000608009251b80e0801e26e5ac00a0080be6f006ec4801408032ed00070c8054,
  0x4ef84006c08013072f4ec4808c09c810700001c801e080050905a2608060626f2000600800a970334a0801e12ebac001c0800409036fb4814c080112700440c812a08009230039c0815e0800397168f1c80dc080275f00a0bc80780800bb90065c480380645040010494364006801fbac003608795ad000130804c17ff88002608507770003448012297fe8001803ec98000608003730125fc806c080244105a52c806608028670023c880785c5be8011208079f700089480ba038d60000802575000282c4540000c10b378000e0811cbd00021480ba87e99801720203dc002a08000a3181da080020c355c0024207c7c00546aa8ac029a080026b021908834808000ad232418800408003f502ade0801e0800de50af59c80a80812ca1002244802a5c91c0000807fff00042081c69d00011c802205d738005c3711b000820804ecd000ccc8038,
  0x801da70008f4803608005e70b83e0807219b24c0026021a7000a0080c0470002d0802a62106c004e067980000c2f1a3801682a169800080d6da8012a0802be7004b9c810a080650b001a60807617c2ec00b008004c17713f48316054a08005a07fc2c011a0f8340018008876a70000c0805066716000040805cdd000798803208123730004dc8042ced1d00046080014b0ba11480122ed580002642cd54006c037a2c007e6745a000540804a2300203880100801433008a1880560800fa702650c81f627d200001a0bf6085000004800a01ffc800740800557202e50801c20cbf8027808006fd012ed880ba12014c0004097689700000c8006080014b080017f05046100140800de501eed8803448f0f00002080763f0178e48178080018508003df0411cd001e01c020023a080cb3b00038482460dcc20000c02dc1800380745b80046,
  0x3a70c4007e034e3000060ab6e4004e08426bb0001c880a40f90e00012d84c1c0076d6dd300048080005903b10080fe9ddf6c002e06aba8042809f8671000008852e7c3ea4000408003a1114c5480080888ebb00001c80120800c31035d4080220800c6d0048fc801e16a4c0002c0800aa9001a08802a0800607057f1c803c080daf500312480166cbfd000120b8b3c004408039cd00f944805e0801fff013248801e17054400480801d7500078c800e0800709016ea08084080078d004858802a1395bc002e03ab48002408001a500876080061c3cd40020080962f00235480060ad7045000008802a080021d009b14804003a4340042024450001e08ea95f00003c806e1367a8005e02832c00240800595005a3c802a0a368000201427c0005e0800b6f0fee44801e30247800540810c79002160801208116290013ec800c083073f0002ac800c,
  0xa354001420fd854012c03ce4c0032080a033000500801e0803d1b00ff64802a08002a1695470803c0f53780064089fc55000030813810f7400080080009d056240802e080e00300090c800208003d7009ce0800a0813d15000ec4801408043a500107c8054081ad4f000f7c8028c9186c0620080085902acdc80e820eca40056080003508001cd233b1100186d7b40001805245000420836a0300004c801003564c0048080065b0a5984800c08105490005f4809c08000a3228d8c80c0080166f0255cc8020354d24004c03062400788290ec005a08010bb10ae50803e0882b2500002c843e0801f970326a88024263d5000180809b63000da08070963fc0001208015cd1e18fc801a02a09800283d7bf800240800151016e9080c804aec0000aa6a3c4001408006fd004d4480121835e0002808016db01f5f081320800e7d015294804208000fb051e28804a1de40c0004,
  0x68e5c002a3fdf20010e6f8ba401c80cfa1400860fbbb8002a0802881002aa4808808306890003848360089fc070000248290900fec001c08006550031a4800e0801d75004610802a08093c700178c8018dab3cc0028072d7400780c843c00142a4b7c001008ce16b0000848008439e04001c7bb4fc009e08007c3d3600081360a961f100000c829a02e6e0003c080036d380aa880082c29d8003a08000670800097c6d7ad0020045c14004c093c48300000c801e08044c9007470801a1fff9c003c09ab2f500001c804208039410021208072081af6500057480d6080082300d47080b6080114500a8d4809608000e30196b8808264413c00c608035dd00493880de050424000e0805ebb0127d0802462f6d8001253ff3c0028229bfc003e289088053e46613400120800ad90043f8804ed4799c00060961b000080341000060,
  0xa04c950000108028080009709b7c0802c0800b8902afc880dc6d4550004a0bf5dc006c080147501de8480640809af7001fa4808c080189b1fe2bc80c60a32b800e8080d70b000e8880aa088742100008c801e08176f5001a18806408020890a5e1080aa080035f00e72c801601dc70003c47e24800ce0801079022a6c802a0800061080011b625d6900f403cba0009e0800373080056500608d001080f7fc004a21a1f0022cbc26f8063201ecdc006002a364002a09a9a0000621bb040004080619301e33c80080807759000eec801e028dc000040865f29000048801208000c51cd3dc803e4f88a8007608002d718e424803e1eff10002252a31c00aa0801b83031ef880160800a97023064800c0818da50005ac80440e8c24002808004bd611fac80480a85c3b00000c801a08009fd00cba8803443f35000486b064000480800bcb0b16f0804208000f1030e1c800e0806dcd000ef0802e,
  0x152c10006c0828cc300007885cc29fbc0000a080103910932c800e0800d21021230800c7a0918004808358d90001a8802a0801073004594801e08003f10086f88004058fb0006e08111970001b480160802e6f00160880180818f3700040880300805c0f00ce5880320bf36c003c080083f03ad3c804e2cfec0005244c72400420802bfd047e98803c08051350008a0803c0c7728000608016d302ffac803c0802069019a1c8140d1503c00120800025080003d343a810048148030001214a074005a6e6bb801d20ea6e4008c0801df900101c801808006f700523c802818d17c000c080136700afec80a8a3d3ac03840800e3b003e7c81ec08018df00117c8014ad11c40006080026b0ea6a0803c061dc80030080c197000c8880a0537fd8004880f688002008001f700ef78804c0800eb7002e20802c08092e7007528809c23c6b0002a2a592c0004084f1530001ec8032,
  0x80d34b007fc0800c080bd8001c080380500c2d080140804c5700212880400800be100e2c8800c0351f0000608eb84000e0802135001208801008000b308001a50336a90116080477d000434802a0cb228001208053db001c3c8016080042706a6f8802a18d4c4009c04215c00c20800985008c388070597288005ab4219c008c2efc1c01dad33c28043c4788f0034408000a30170d8c004080003b080003d04c021005ca5f328001c082cb07000330800206a18400040c2eec005c5607ac0076082d289000600802a043cec001e080006b08001e70485d10062086a2a900005c8016080005308778080202851c00016054414003208231af001370802e15048c001208110810021f0800e053a2c006a08008a50024c08014089b8800060801d87000d1c802808011fb029364804203d7e8001201dd9c002c0822e79000dc480ac1004ac001a1800007a653b08340,
  0x8243730003dc800c2b5b9c000c080392f02030c803a0f5910006208035bf006124805208001d3105798814c0215f000c608008f50033a48022080184d0282c08008815e900012080016700a42480361890a000041127280038143dc80040080aca90028988006083940300006c80380821db700010486c6091eb1d00002080b80805ed90010b0809c080010703de18809201d524002a01a000002e0aa951100000c80420392a000121eba6c0026080078b1db870802808052c90079e0802c0800ddb0016e8802203ff2400e607f4380010159c48001e08010b10016a480303b835c0012023a78005c08a10d5000020801e08000a308000e301e98d00b22c7cc0001274a204010a080783d004d18816c0256b00098080038b01978081b00a7d2005d46055c8005a087d48f0000cc80420800191024540800e160c3c004608003e502b9c88024ddf4f00008,
  0x80006b260fb0801806ede000d84043b000f4459918001e5d18fc001a0812f350001a8811808095bd003ac880426c4b9c01d00847f2f000314844e083f121000618837408000675e0580804c0873dd5000168815608042e3001584800208013f913ec9880366552f4006008000df04f6848004081a69f00135c800608000b509e0b88008a8aa6800106fe83800322db00c0046af5b28004a08010f1009c14801008004c104a85c8002c59ae0000c0800347193b68801e08029ab02e60480108194d40014080220f0089548010cc777c0006084315f000528809608000a308002231de2b5008a092b6800f2083fdff0000648052080159b00a470802408138eb0002288056262fc400e41bee4c00a607f06805dc080049d00d3b08024080377f004488800698f2ec00120800295080032900e9b900b00d2b98001c08000a708001b72d4d4100140801517295c7880e80800d0100e7a880263925340024,
  0x769e401a2085d7930002a0801a0803d910011b48028080a10b0001d4803808018c100dda4803c08000970875148012055850004c0cc91801b802cea8007e08013370dcdfc82aa08013bb02080880e4080bfcf0015908008634e200016080152b0083048054086a519000024800e080470500067080ae01a8cc0046080763f004d28806c0803c1f00f0f0806277ff540006080007f08001b1079421000452d8f8002a0800e9b0051cc8008080236300079c807202231001aa01d92c016e083648d00052080f40800e2f006738848e0800a7f062384802402240c001c0b39dc00180804f2d02cf7c805a081152d002118805605c3cc004208025b1000928815a08000c108000c707731d003c51237c005a08000b50354a8800c0816bdf00015080440801ec5010b08806408000ef08003b9065b81001235295c001408038e1001d54800a0800e6b1608608018093b7bb000030805034a690002e0801d090364bc80207f402c0012,
  0x15b67800900800821d23bf88034080119b004bf0800e0800ae700b434801208002bd0800565007911007e080059f0f66ec8036037bf8004248e654002a10003df00d4308058373fe00086a6b84400c408003d100411c815e08005d500bb1080cc08319a50001588430a69e4800ced2689c0118080149f000e4c802cc90fdc000408005db00455480203b6ec4001201f3a800040fc00000300f10e0006c095e6801b205407c000a13c530005664fb8c000a4513b0000608f6ae700002480262dee88000c08005cf5cb8a0806a0df674007208029a10255188078080055d22f158808a02dd8c00ec035ef4029808015c504e98480482a165c00141bf5a40004080020b36bf3480200801115009614807603b850000604569c00260800463028ee8804e0d1b64003405c1cc02ae083f68b000358801608001c1080035f008d550014,
  0xe777c019e3b99600076080615b025fbc8258080422f002f1c84760824073000238802402f0b000840324380030080016f08004c700c3690010034518000608009432da08c800c12d494002409fd3e100000c8002080153d0023788036080a355005a7c80361c22c0003c081070f000ad8800a0800043080014b2e128d0036080095500f4c8803e08152650000ac807e080ea19006e5080b20394ec00985718a40030023c8400180843489000074803a0806647000d98800c0c2d6000980801e0b000a10803608010bb0053148022080098f00354080240b30b8005c31aec00016080013907cbfc800606f6d800927d3594000606b3c802bc557b20016a01bf7c003c08121b1000a6c80e8059cdc012c0800fad178f74824c0803bad00077480b40812e69002f64802a080f2b1005f88803608079ab00746480780802ba5074064805a0812adf000558802c060af0000607a5840006,
  0xf879800ba08018851334848022081ed85001830803e0819cff000d8480160801afb00cbb8800c080052700525081080806be100a9e080500804a7d0403008054089e83d0000e880780806f790025e8801608063b30002f4801a0801a11012818808a019e2c0226086ffbb0000a88540080394105c928813401acc0005a0803dcf002ef4800c203af4003a08005e7043f80806e03ba740022730860002c735ea8000408003e5338a0080020809f6d0024bc80241639c4002a0801f750513a0800c0800b23094f58801e08ba84001c08000a3025494803e0800ae5028ce8800a08009050f069c80920826c8f0000a0802a08001c10454dc801235e91800540802e8505560080404cf080000608008a50029648012080022d00c6308012080568d00030c806c080289707f55480420800dbd01209080060d12a400504bc56c0054d3114400ae05d6200028cf6c30014613343c000a0362d0004a,
  0x80022d010c1880300802c0f00390880220800c3102b134801a080003b08000b309c681005a04342c00f402af8404460849b2b00003880d218d25c00a008028070006248038080052f0079fc827008008c3037414802e1e7c08000602cf4c003c080018d08001990ca83d00b6080035f01ded8801e0d444c0082080019150ae588012080015b08002870236f500ea0800d850016e080140807dbf001088806008008ad0fa2f8803a080075700bdb4801a080f4030018d080060802ee7007bd4801208000c5080019927e8a1000602e97c00040216fc00c008016f711540480a801d28c004a0384b800ee2abb740710d96294007008004eb051324802608005abdb62c0800ac66324002c08037f7000f74802e031ba8000e47092c004e0800685074cc0806403400800781f60f8000c080022308003ad02103100260800c91075454802ab34fd0001c7e15a8000e08dcd4100001c8046039ab00018914f40008c,
  0x800b6f02d2b880380a35b800121a01dc0096b1b25800d008003ad22e1388008084167d00009880400806c7d0065e880300345a8002608001191ec46c80427e8b48003008443870002c8804608183f5000114800c0804e1d01896c806008002b30c4dc4801e0800f67004b788030080063d004ba880a2080006b07f0bc80b40431ac00b450966401b208a77000421b81a40186172a0004260347b40060d8ac1c006416032c0078089f41f000024800e126260000608eab77000034804608020110007988036080010f1addd4803c0802681001e6c803e13ea5800540800fa3054580806a0880d4002408001c90a1cac806608019b500ca388024137730007e08016751acab480ae0d24f8001808004a33693a88024310680000c08007db602c28806ca1b830002c084d40d00015880640801ec50007b0800c08000c11e7c988026025a140058080269b0312548002,
  0xdce0c000208000251775c88102080040903d85c80a20808f53000230806407e79801ee328684040208008c30d8fb880a05fcc88002a288fcc005c05f81c002e1946a0005409b298009e080028100624480100674f400900800e3503c57c8002080035b029578801c080004f16a7c0809851d25000b20802501071574805c03144400540805e73000d3c802a0813927001b58801208006d319856c80221758f0002408003d1005628802a063b64005407259400ce080cd3d001810846c21259800d20867c4300008480020800c2f00395080100834d090000f0806c022b48002008123dd0004888040043f98000608004a300b3c480322a7d0801980806a2b000718801001d14800bc08000d30198408030204fe0012c0af89800ee0d7394007252d688001408002e700ce208016083243700009c80321a6ed00042080048b00d78c8382,
  0xc09c000126c6bf40042080083f0767e88006081d39300090c8032040378000408dde0000c0803457008868806e05486c00a008036cd00837c80540800065069144801808012af145cd4801a14ea200012080019101055c801c07371c005003db1c00180806571004144800a0800295083a6080240800edb002418803c07c92001c205dda401b608000e9080010f026eb103de20d3e400320804d9b001ff08022080179b00da9480261e08c000b8298c50006c0800199018bb8801a5430dc002e4426c801860800815024084803c7f604400620ba320004201dbac00040800a810015e480080802263018484801e09a2680012cacf0c001e0de758002a02deec0034080138b0022d4807a0283d8003615f4f4008e23b1d0008c080079f041618802a0802ec1000b24803c4d11f4001e080096b2adfd080240802fc3030d888046,
  0x3f22c001e08022e5008078801c08068b1000cf08098028ba0000408001198e25b880180800851034e4880020800373089104803639248800180366f80060081a2800100800355026a18801a1b164c005a02f300003c0801d7501ca48805801bd0804dc1581e001180f8df002580800d3d0078c0800c04ebb8006e324d8400180960ec006008001c1013bd4800a08004256057d8805a09f61b700000c80440800329009cec80160fbe200072d7295c00560802359003a108064080065535aeb8804e0801f9d009c0c801a08008bd002ae8801e08045bb006394802a1553d80028081b22d00016880f20801a7b069d3c806003fbfc011e0801d890007c8804404d1d0001c0800ae7019ed8844c0c9c2001bc03795801a408010a5005620807e220e3400160800683008538802a08321a7000054805a0a4e5000325a1bf4002212e7a80024,
  0x908040007e30adc4006808076f100782c8022081bd45000b7080060800fad000fe4803ed24628000c080085f002fb0802e080020902bb6c80961fb138001a0cd114009437941c00501cd9440010287d9c0056058940004e0801ff3002fcc82101618040250080007f053d0c80a81b9054002c021f4c002808383f5000054801408027a700169c803006f65c00a03985d4006c08053f50284c4800e09403001cc0807de9014ec8822e64cd7c00300a6dc400802fe5bc00183bfd74002808000ad01499480020800551182f48801208037c9015e2c803041c92c000a08052ff000b4080142501480022088a16300002481aa080188f224e8083cc080094d004c0880e408004630b49608014aa1928001e86e00c0054d3cccc001e0818c970024388012080077902a5ec800c080146f01fa0c8096080476f00619080100888c150000f08086,
  0x39bd7c005e0296700024080143306871880020ddecc002e0d3a88002c080055dd611d0814208690400f00800ae76683c4802c3f86fc00d603f0d804d0136fb8012a2b5bac013808190bb00024c802618c84800120772f400ac08000f101a40c803209b638001608000a308000e5119f1d000ed69df0002a0571ac000c0800cf116198c801c0801afb00ae9c80624e60b800640800f29097200802a0452f400201678f4005a3eecb8001c08010b105028080aaa32514000a08000592c1ac8803c0802afb06ac20800e0800a4925652c81860809f530091a8803a080102b02a6cc801a5212d0000c081056700011880660590fc001e08000c7014fb08028080094909d320826012232000580808da7003db0800c0803b2300df98802a4be79c0542080074f1b9700804205ab44000a080043f01dc8880260801763063464802aa121a80004,
  0x207194001c0806e8900ddf4801e0808b210002d0800c5317f80044080006502cfb080040800935001f08801e081bda90001ec803c080017f04121480240800f31030444800229dc88000c31fe50003603ee6c00040292140020082d63d00007c802e080000708000293f480100d2080024b007e54802a080b58700391880020c8444003608000ef00f0688022080015100caa4801280007000020813b110004ac808aa93aa8005e72f4bc0410a73f8400ae0800e17001be0816002706000480c6ab0007a402274018c08002c5cfe6448034a23fe400f806250c003008138010001848052039af80018097938003009d638012e0806e3300f22c8004080ab5b00894c800e17297800c60da264016698b2c000f26d7c0c007c027a4400740800161080049300cd6501020801039002818802204703400020b5210000a08005950280d48038,
  0x806c3100ae60807a0801c4f000d3c8240083f36500031480ba08095cf000878805a08018770b78e4813208ac0db0000a0804899d15001380815e4500026080c6120a6c0028081966f001cec801e089edad00001880a20800061082ac4801e08005f305aaf8807e6e391c0002080043f118fa880640800347007680800614b9ec00480802aeb001464800c0229740006078cc0000e08008e1c8f49480c601c22800700800b110023b88152080a6f7002c9c835e08025b100073880ec02db000010080010d8954a0802646478c003c090867f00001c80422b023800a21fd1dc02640801b0500127c81380800869033e2c803a99c3a8002a6a2dbc006c0801a930e8d1c802408013d919ca4c800202a490000c3848f8006a080010d0800241076555000c080041b02295c808a080af4f007d588060080003d08001a526e6c9002489b6b0004a093dd6700002c836c080332b0038a48130086df2700005480541118dc002c,
  0xbcb87c000cb4ee0c0016361c380020080097702e918803c044920002808000e5080010f025ef100500800eed00c7f0800a23757c00900c58d40018064e6c001e286c50007808079a3000de0803e08351e5000074849208003e500da808004046518002c08009591eaf6080481c2a7000040eb908001e080050b08005e7004fd5000c0806439016c74800ca57584003251e5e8001608018b90041ac80500803bc3000754801c0806e3b006564800608016c300b0288036043854007a0800517002f788150035cc801d407be00002808005ab0277b08048080004f08003010e42a100201d3ce0001e0804f63035414803a55b270003610902c00681819b4004c063bc40018080512303425480c0080018500b9dc800c0802fb306b07c801e02c748001210df4c003c1ab404002c04e4340268a1c82c004e08011810ce808800608008e909d17c8006,
  0x36900c0020559904002ebb7ef801f408007bb0934f0816c2f6f88018608003fb009354842608009854f74c0801e1554fc004a080083f01ae70800a0b6c9400140800b0377cecc80060371080082364fec00260860989000248801e08021130c999480060800d79001790803c080033b0d71f880720801615013e8c8010080006d0c9684807a0800277080029501efa100822e67c4006230dbe8001885f058002a020e0c00400800853028434802408002ef035f0480081ea84c007829f83c00d2080018d080059f0182f901cc06f1b00038084be0008222529400384d9d34002e0800c2f00eb50803208001b104890481ec5ff8dc01a2080013d01905080480d7d0000380337300016080017b01020c803e024968003a15c3cc005008031ff01df9c8034080024b04adb480f6d5ac80000e1dabcc008ea078f800ec082d137000050826a,
  0x80060d027974833a0824d2b000528801e0801df90074f4802608020b1002fb0806614b5a400dc0dcf8c001e08011d701ca708008235a60004602700c000608006c5017a1880720800119080015100ebd5007294e600003e58443400400800617434034800e0251d8002408403250000e0807e02fe6400ee1cdb68001208307c000227a820000a02163c00020a90a800240800dcd01c840801c0635b80002080025700f0148022084de030000c0819e02003401100642bc043008483dd000054800c0800f0b001b24807208001b102ac78801a036f5c003c0800ddb12f6148082085923f000138800832af9800ca08003290e92ec808c0802615012b8480060813adb00163080ac0824209000198801e0373140032080477d000fb8803008039b306bd2880181afa2800280801223001398802c080038f69896080d608015bb00159c800878670c0012080098f07bc808106,
  0x1c277400240811c770004ec80180a46b8700000c800637f230003c0369480014873890001e0227cc001214a950000c40d288008e63e394009208145cf00108880221a9cc4001e08084af00b0588002080741b0012c480d60ae7f8001e0804c93000684800c0828d6500056480320804ab101b490805208005150b865c802611bac0001e13faec01e0080289700080c83a608001f710c9c880380cf0f800223c708c00180cda4c005008069e50021a4804c082c5690009fc80ae08001df46ad00800ec80614000a08a69000500800a570bebd081324f9db400d6080091d0197a0823c04ca08001c2dd3b0002627dfe4007008b1c6d0000248066d97fb80038212528001c18de30000c1b91f8000e081581d0000c4800a09ab5b50000188018867138001403b0f000720800577039d348006180001f161440838a,
  0x80189b04c7b880083a937800280853d6100007880de086ecd70000fc80020823f83000598801e0801709000f1c802208085a900aa588068019e68003c527320008a08041f9010234814e08036bb000990839608008e918c18c826408001fd04fa34804a080032b5167e88066070c24001204ac78001e037f4c00240b177c001208521000760808acb013e8480480edc54003207d3f000120ace0400220811333000a08804e3317ac000808058c1000334800a421968003e9a6b94000c0802965004d0c8030080a6f10014d4801c08000c7014ab48014080007f0f116c801e4f7518002809a5d8003c315ab00062a18cb4005208002a500ccd884220805b79002b7c802867f07403180800125080030500e6dd00502806cc00480817a3500106c80a8224cb4001e0428d8000a0c1b24003c080006d11d834808a0822a27000eb880865541bc0034,
  0x807f4b0045c4817402c5cc017408023091148fc805e0800c5b00462080f208013df0c01fc801c1e084c0060646e0c0102256bc0006008009251df2808254777208001205e8c4002e08057890002e880245790f000a808007cf150b408012080035b16cac4800208062fb0028b880343d485000381007c0000422f638001a05448400d2080138b1a48208064080032b111318809808062090026088052080004905853c80420801079118140804808633f100003080486d07a0008a03390c000814161c0004080f517000e9480560818c7f0019788040081f48003209089cb00001c8090c8158c000c47b634003a08003fd01e948804204647c053c1c6784003a076ab800121b54cc003208026b30afb40803008fdf37000020810604374c00080c24b1f00000480160516a801e807f958016c22adf0004e0204540066,
  0x8024af006edc805408026ef0061a4804a080e05300017080102b6e900032024d1c00120802669002158803402fac0044a08006115558c481fad542c80034782df001040803a1f018268801c0802429115b308006080bf71000ffc800e2a2b4800540813381000f408028080006d080010d27f1b10026080819d006b6c805a08016e1001f90801e3a1164002a08007097778e080c6080007108003c702074d00160800185024df88014080029500778080420536e40052080003b04ef48814c44884001fc03ef5800ae1995540420080020b01584c80322dcb480106019efc00fc080370105694c812828c33c000a08000fb1d11e0801208b24a5000024802c080654d000304800c1cee9c001e19f850009008028bb01a750801673d7b40026114b480010080116f1c3fc8801808a8bff000018803e087869b000064805a080009708001370354f9008408e084f000010802a08a24d500007c801811140402a0,
  0x874cc300004481c8128144009a244a70003008011a700add08056080154300106c8040080062f010584808a08004ff00951080f0080059f41f550803c872148000207e074002e50c4480042080016105682c80060815659000bb8804e08001e713f974803c266ff400c009cb1c000808059ff006b848018041d440046082665900013880060808003002d84802408257b10000848026039cf800761949340126098910004e570dd4010e08002f500565880c8080028d01a7b88048112d7800c6080063d00d97c8102080018d2e6eb881680aed5800fa71c7e401ec22aa0c0014ca91b4001e6c8738000c238c30007e08005fb9a9c3c800404e6e400440809e270014e480c60bbf580052084ee1500039c808a100008304a4c0803008002a10326a080480801567000e10805c0802dc7096b4880340800277009630806c08009a3001878813e080071f039abc8168,
  0x54f6800c60800df300322c809408083a700b34c833e0800347014ac88028080ed59000348809e3690a400280fc36c0020080008b0541b480780806dcd000a64806402e55400860801cc9002fd88010517368000e150d640028080157d2e47fc80380845a0700049c8018084951f00016480586c600c008408073bd00f9fc833e081e5270003c8800a14e7c400b408001bb01b414802c0804f7b038084800a080142f002c70803808006a381dba080362e30cc00340803df3000bf4804e0e44b00048081610b0001e080126c8a6c000e2dab2000302ab200000c08232c7000128810208011c33edba480ac2f883c009e08406a900005082ca2f4b3c00420957ec5000028805208035a10591848038086a56b0001648096d7c1b800c008008bf0082788022597ec4001e1956480092080067f0028648126a3dbe800061234dc005e08004a323afc080ba08000df30b8bc802c,
  0xe48c400020800a6f00743080940801df9020c28802437d22000540bf898002602411c0018080051b0a6afc81120864bdd0000d88132080014b00bc4c80860801021008e78820408017d50122e080181833100084080395b00165881a205277c003c08004e10121148072080c4870003d8809e686dac002a0569a80094200000308000838faa7100480800035075900801208000fb016314805a032b6800140802113012200803007baa00172621ad40066096ff00032083421300008c80360805a9d00392080d804e6b000ae08006cd009644800408007578248ec82de063410015c081682b000398807001e768004808007cf0d91b880a80800a3d02d858807a8744a400049a908c00540800f0d0064d48030080041b01665c800e0800f250016d8801ca09c80002a752724002c073cb401a8080254300108c81041937bc01cc080392504929c803808028510006bc8006,
  0xabd758005007dee8001263c1fc0016082cb01000798807ec67e24000c082503900017480629cc02000c66a00fc00c408019b500fe1c82a208004fd03c3288240069a180082029fdc006c08446270001bc81201e2454010208002770179b88066080017500f30c8020080277f0009ac803008000d3080022304d65d0018080169712fc7c802e080061f4355d0800e08208310002cc801208052810017f08046080254b0057b4804e09445800803681c800520803a1501395c80121bc30000921679a400a80bfddc01020801949007eb880340802d9d04aca0800c0805ddd00364881ee08871f100001c85f20801bd7026958802c72a3700022d1988c001a03dda800940c6f30004218d23c002a5661480018050fe8002c146410001026bad00006080034730c12c800c085ec030000cc80140803899002a14802a0c54d0009008001335f3fb0805e,
  0x31ee403cc0803d0d00219c8026080281b0547a8802803ed18005c0801e490048b0804c03ec8800140800cfb00c8f0801e08080e10007e48018260b94007808005f301172c80223672f0003601dcc4007a03fad000580542a000200677e0003a1eebec00660478e000bc6aeda8002408001cf01a6e0809c7664a800240f5aa000181b0950003c081e1370000f8802e826a7c001e081ab370001e08120080cd630043208020378b6000be080099b0025448656921bc8000a7ffcd40078081106b000204801208007db24e55080083ad200000c02cfd800b408001751e6b8080fc08f50f300003880120809cf10002e4801829653c0006080079d01a9c88046065e8c000e21ad80006001f04000a01d4480001208005b33489848006080002faac6d0804a65f1ec002e08001a5080033d026e21001e080f0f1001a34801e,
  0x68ac80010a8775800320f042400220808d0100042080121a61b4001a080c77f001f48808408005810535c08058080036d00441080920804ec1000b3c80fa047bc800b4080055705337083506faa500408080363101b7a0801c109c38001a080223100182c801e080d2f10004a88054080f7bb004930803a080009d08000e9051ded0084080753b006c54803807af3c00100c603c003808005cf0c6994803c080015b012ebc80160810f0001e04f89c0002080096b014f90804c0290b8005a08001a3080027700d50d011008030c70139f4802a6bfb90003a08033a300108c8060b66b2c00b4080069d0ec394802c05720c0006080fe9f000470801808045bb0028c0804c3533e8007e0b013c0024080094300873c80de0803ff1020568806c08000c50654f08012137034001a9d95f8002802ecc8008c0824d0d000070803008001fdbbaed080c40870b1f000138828a081c23b000854816c,
  0x378ec002e08006d300609080fc0c9948007a080158f179c0c8004080220f0022d4802008010bb002c24806c0800f6759efdc80345b2714001e08065b901ffe08072127aac00f6080decd000e10833c080226303415882fc080028d08003b9006161006a3155dc003608642f1000060800201c364004208000d30d70c8800a08035770430bc804a080a2430002b08012035edc00dc07ae5c00144940b4000a08043f10010388014150190000c062078006c13384001480b7cf0001808000d303d080801a0a2d93f0000148016bb6260000801f0900034080043f339978800802be080040083e39f0000d8848e31d47c037c08024d900deb480c608000710ad4a880185a76c8000e08a2e4003408554e30002948008d9ed3c001e0b5e65d0000088004091dea50000308008080089f3107e0803608033cb000484804c9df04400840807b8b0014948038485c8c007e,
  0x8572d70002848010080049318d074802a08008bf3347d080a2081a2af001aac87c80800dcd003e04805a7a0bc80008080033d1c36e88006592f2400520820c77000078800e08008adcb3fe4804c5eed2c002ca173dc00604f76e4001808020e7004c0c801202da58006408000f10e3be0802089afe00036080144d001394803c0801dd70dd9bc80400812c470006848032abbc18002a08080db0160dc80b2080078d10e4e0800c5c2cc8001808011fb002da8802c035e40004808010511c379080180800557021500806ad05894001e080014b080020b01a791015872eb4000ac03cd9802121113f401c2080b7a90001408396217f040028082c3db0006248002083714d000140803608000fb0384f4805ad2b660001e148b5c008a080d0ab007e10801008013d5000d50802a2459dc00180800ffd54dadc801e9f04b00024080041b033f188048076518009c080177b2a7620801a,
  0x801933012f3880100803367036eb880540800c5f034aa080f00800ce5663a80836c08001a37c63f88528173508000e1206dc00060811e5d00017080581b40800038093077d0000108004080240b0c4d58801a08003f5149534802a084080001e080041b1fdfec80a0049df4001408015670053d480782d4de4003408013ed01a3648012b02f20001802ecb0001a08289ff0002bc80121511c80006080055173d744807e08000bf0dc3708018024aa000240ec978003a082888500020483984e3cbc0070080024b23a0b482f60801849022a188214080004f1edd4080200800223080056500a88100be08008cb0025a480200842b750001948060158f9c001222d3200028080021d006ed08024168d38000608049ab0007448002633db800300803c710005c8809407581000840408a8000e08010a51e536c800408ba9dd000054805641e2e800580800b6f006eb8801408021d7001600801e,
  0xfb180003605c02400400800685071154804808eeb1d00003c802c4a5414000416dcac0036078d08003809ffc8002a50a6f400540805d19001d8480ba042658004608437db00012c801208002dd01edc880480829147000078800808008ad0800949001cb9002a08ebeeb000014802a0807de9009820800601e5a4001608004cd08af4880440800a1305d5e0816c080100f1431a880620800a934d01d485f43d4bc4022e01ef4000280800edb003c90804413bed8002a08181400160800b7b60ab188018085ff80018886fc8006c1bff300020996170000a0801f39003f9c800c0a69a40006446cb8003c08000b5053ac0800c0800107080015117bb1900562df284000c507364000c5e181c00be0434700044251e58008a080eea30057d4804208163810013f0804c080010d08e968802a08097cd01068c80420818bdd0009c08066024e640026,
  0x800049126a508026080429700124c8046cbf388001e1065b4005655a53000181701200024048e4800de04c144001c080524301c644801e6c5508002a08a86ef00003c80120815fd70006f0804201b54c001a080485b00084880aeb9c64400240804fa502c7a4801602b2d8004808002f90800751009109005a31001400143ec4ec0082155aa804524288e4023e080032b07873881be080509301a37480d00841ec0014080103d0039ec80060800b9b04b3b8801e85e2a4003010ecdc000a080c2110001f88042082e61f0000cc802c52b8ec007808024d709d87c801608008ef368a60801a7b3d24003c023474008a01f1e000048baa180030080ecbf000e888012138c3c004a3a928000c408003f5011808800e0802fdd0059e4806a0d4d1801260810b7d0003b4821c0231fc003207eee000700414c00560,
  0x1d2548007ecb303400a2080059900d458802c0805a290050c080be0800e750072e481aa080735b00159081d6080e2c100080c80c0082016700079c80460801039004b48807e0993b40072080179f000f488084080076d0074708012080009508000e304cb850050021394002e08133c30003f0807a08156a90000dc80167bd290002608024a10099ac80365d9c9800f60841a0b000154820a15c6e8033c08001cf5046a080040801ad7000d38803608014d5086cc4806e0801279005ab080100807aa5000bd0803c08e0509000018809c0e1b400044085e4690000588054ab45b0013e0853d4d00008c803a0802a8b02b6e0800c2e06f8002a081b569000444803e081be5d0005a8800a080063d0bd50480440b437400ca2c5ab800120c1dac009e08755c9000118800408002e30099608006378ad40002afe7d0001008001eba2d3b08098080b6b3000640814e01ceb401ee85646803a828e1180154,
  0x9ecd150000188068050308019208003fd0447d4803a080013d058350800808002e304bc80805a17f174000a4b0258001202661c000e257e5800280801c19005c88816e035bd4016e08003550045f0801e1a4534000e080737f017528802a32f794007608131dd000948802061f3280144080899b000350817208005ad00669c813e0852ae3000090823a0805b01004fd48020437e7c0006132c700064081727500034881440e94600008080a897000170802e08015910cb4b480560805aef01a81880188322980036a1e814001608000bf08000ef02b4410008028e5002040a6aa9f000008820a01a02c003abd5fa0003c8b9d28002408012df01faa0807408006ad00e308801c08025d9007140835c045d48001e3ceee4005a08020fb000788804c08002410f270080260b7f1c007608001010b920880e6080138700231480226c4998002474e410000c,
  0x8d70000028080686901a7f080061f7bec0020030ab4006a1bda10020c080199700180881660800137012a5c80480800fd9095154807449015c000a08035a100066080380a1ad00078100009704b5c0801c08c268006c08001b108001e7031bf10030a19670003208002f9061354800a08350a5000048803c080064700de60801e08002e7102a2c800c080072700477c810405f35c00521095600174080c0b50004f8825208050b7003cfc801e1e8448001e83b64400140801ee3064114802a1afea0004023efe0007e08007db00bb44804e3bcef80084080003d137f40800e082283b000acc80060800f6b0335188076086538f0001d4815608001a5087000821e22918c003008cc7ff000064801c08029a704083c806e055f30001e01de3c002802e3bc000e080258d0027e8803c08005c901dd50800c08000ef2f2c48805a0329bc003a080405d02c850806e0b12a4020e,
  0x2f4630005a022efc002a080006b08000e53ece69004838d7f800e04feb68000a04125c001a0801a89001f1080587d520002000813d83000200801ecfb80c00060c8ca8001c0800e2f001080802a17ac3c002a0801625000d0880301f3d58001408000ef035a7080280800125137400803208012d104798c80040a6fec01bc08006839d6efc803e05a320044e084a0270001748104d53574006a064878000629fcc400141453c40024dace9c000c080009d11e73c800c0437b4004e0802ce1001820804e0800c73275204809a03bdf0000602e98c00262f2798000c08038b700212080be08000fb03e5448054080d7a700240c801a08c0455000028800408001370a4640800e02551400a60692b8001a080560b0270748066080661d01bcb88070080fe9b00088880d829ddf8000e01c84c006c41fbac001008001c1080042d00c085001a,
  0x55158008c03d2a0001008000fb0800139287281005651b3e401c208007571394b0801208002f50095a480420812bad0042e880482f591800360b533c00c40eb7940026080ac370012c8802a0807af9001b448022082b2a70000c0801a420194001e07c6f0047e080003d05337c810e0348780048081bb3b0001c88008080181d001748809002240800048c643002a008003fd005550806208006554a3c3c800a08007cd005e0880140806109003370809014e1b000240911e2700003880100805273001d58803836eb88003608449930000c480180b659c0042081ddeb000128803014e5e8008ec963540092457478001808006d900b9a8801c77d93000380801e6d02b1208004082e96d0002b8805c081c3af0000e0800a080060d06f90c801e074550011c0838aad000058837e03dd84008a2af2380226080226300fd5c804a0797c8000a13200c0042,
  0x80c51d00491c801c08026c307d5748012080118322b1e080a808005db1f33508032081fdf3000de4801808017bf0890548034023274021856488402c4081a3b10000d48150337f7c001e06c380000408020ab000948802caa1620002408281e100033880160801b5902ea7c801808004555595cc803c01a6f400800cf8440016071b98006c08000f1080010718b40103440800f4700108880100b9fe8001801a9e8000e08007e100354480060823de5000100803c0b86a8002408000b5080017f0207410010080033d0067208036080664d003b1c805444c2a4006e0800cf70288b080340800e1701411880cc080023b00ff90804e5d2a6c051604531800180830abd0001c880320803d8503bb1c80060a10b1d00000880640800a1353c40080140550b80078081908009c0800371072fb080f0023a50010609b5a400600803e770005c4802006c3f400a0080508300684c80440811b6f0002cc8022,
  0x57ed1c00360800a6f0217488004080018d065580800c080477d005598806c05d810003e027404007e33afb8000a0805afb01c674803c335874002c0d4a7c003008001eb11864c80f64ffe380034bbb480004408029e90024f88022cc66240170080078d1c136c86ba080055101b6a0800a01cdc400060812095000240809c759eb8006008009c700a4888014080009d0242208046080325d02ea048026072728003408001990767a0803208005db02c074800a080057700dbd88014080069d32f8c0803408009ad1e82f880ba085ca2f000114803208004c7062e0080640801c2b04a838806e08241630000c48018951ac4000a0801bef004698800c08004690390008026080368b00a42c80584bed6c00360802c09001db8806209189400f00b65b4059e08001011215d88018080fd670010f8803001c6680002081830700023c803a084cce7000030803008023a7003930802c0800e2f047ca8801e,
  0x800115026c4480ae0f704000660372bc00163168a8004408006a10611c08054080035ba0b3288018080099b0dae4880400801d23003e88801a08003d7003e0c80dc08007cf0061748516080003b44511081b008003a126a33080980804465005740802e0809113001be4803e080ef9300342880dc08003fb033c90804859e860000817a490004c0804ac3028c68801a06815c00b40803b7100349c805a05379800a008414fd000048804a080146f0034ac807ca6f494004808060df0017c48018080469d00df14802c08000ef082a0c8030078794002a08000b502c270803002bd9000280802a83002b2080bc021808002ad6b10401660802fe700d6c8846408017ff00c40081a408002ef0093388058080017f01aa1880080890780064080001d0800053669331000208032ed035354802a03eb28001c02a8a000204a90e0004e6c721c00c60834349000688814e0a1a9c00c008001bb0895a48014,
  0x80019908002a501f0a503fe11a040006a03873c000c0803c65010e3c800e63690800820bbe9c00540801cb7001d3480062b56000032,
]

theorem S0 : RSFrame.seg 52999886000000 52999886998114 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400504100114454144055000145150410515504115514555155555114155455414515555515545155555115154554515505515555515555115515515554555555515554544115555555555555554555555555154555555515555555515555555545555554555555555555555555545555555555555555555555555555555155555555555555555555555555555555515545555555555555555555155555555555555555555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999885991808 0x0 D0 7653 = true := by decide +kernel

theorem F : RSFrame.finOK 52999886000000 52999887000000 52999886998114 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400504100114454144055000145150410515504115514555155555114155455414515555515545155555115154554515505515555515555115515515554555555515554544115555555555555554555555555154555555515555555515555555545555554555555555555555555545555555555555555555555555555555155555555555555555555555555555555515545555555555555555555155555555555555555555555555555555555555555555555545555555555155555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999886 * 1000000 ≤ n → n < 52999887 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999886000000 52999885991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999886 <= b) (hhi : b < 52999887) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999886 52999887 RSData.cov b hb hlo hhi
