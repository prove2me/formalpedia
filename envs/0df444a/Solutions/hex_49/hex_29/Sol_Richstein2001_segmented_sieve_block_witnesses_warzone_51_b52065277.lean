-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065277
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:44.844656+00:00
-- url     : https://prove2.me/submissions/61d89d36-f217-4c6c-89ec-4635634c2867

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065277. Every even n in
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
  0x804efb000ec883480aa3dbd000008810e08005e70d389482bcd16a8400980800e09052ae4809608015430cb2288004080109d0131d080ba0800607004614804e0800265018ae0801a087396d00003480b206acf8000608016eb13c5b48072080015106b6b8803008043f90156a8805c08001c96b2ac0806488c068000c080002f08e3e08050084c8f50002c08024be872800a0038ec8005c357380002abad064000622772000ae0b88f75000004844208000d308004c702514101082817f0014a07be7c00060332d0001a0801e7112b344803c080374f010a54817a08095b10076908034080013dda4738800eb8a38c0012080078b06f6988006080164500113c803608000e9011b30800a086dd3b0000fc80f23c53080064624150000e086c4400ba080e83d000b8080220e5a1c002a08018710013388002080025f02422480105a8dfc005408018fd000bac80125056680032080235902e8ec960e,
  0x8004cf88414c81f208008716c3d108052084448900026480303af6ec002ca1873c0036080382107701880ea08010851f32ac816e89b2f8002a0804c0f00265c800a030ed000440805e27007d98804c0800529009390808a080057700cfb4806008018df00090c805a22c45800064555a400320800dbd2276988040449e98000c080090721b100804e08000b31cac3480b62e29080022080096b886a648260029dac04e0080545502cfec80de035c38000a08cdec5000024801e080011b08001e7030469006e4d8b6400100802275001fd4806e077ff0002a080189b0120d48016710190007e683afc002a0838963000780802629c21c00167f12c8001e0801511000e4c800e025570001c080092f6263e88066aa2d1c0042252a380030080017b26a73880140800fbb028220804208004c117613480288f892c001808009050134c4801a8fa84801327a563400c6,
  0x51e000148184590000e08311e90003148060080011526e90c805e080b813000c188084080232f00207081dca2410805e8050fd800060e836c0088080ca0700063c800608001ebaa4f6080260b9c74000a020dc000248c2d580024080025f2759708026080160f0018f4800a025bf0000c8c557800800809a7f0002c88060049558004c080153d003660801807b270003808000d335e94080de026ca4000633332800220802ccb03b58c802a12b9a0003607eec40018a54af40078080013748153c800c0803e8100048c80f6080019908001fd01d971004808002a500624080480807bfd000e708006a69cbc002a030e70007401c3d8008e144d44002c08004b100a81c801208007090105d0801c080009561de3880501ea118006408003e50044708018080addb000c00804a080038f012c5c805408003d70080ec801608028bd038f58804e0659c404c4,
  0x8004450420f4800a01a8b0005015f130001e08005b3010c0c803408001390a19f48030080058107838480080800d21075df4807c03d7f400660802a970cc1f8801e076e0c000e0800599007220804004e5a0000c0800d2b03418880540274e000541246f800503880e80030bafc9800ac088be0b00006081c2322014061457fb54000ab41aa000360800409005c34807a080300100ca008010774a20002c08003ad006bd8805419cd600070080000b5a3c008002897adc001c0801db30a5474800e088c92f000058804208000bf05891c803a0818f73000150800208004e1005f3c80be32f370005a31e1ec002018034c002e0e4ae0002c0da00800580800053246fa8801208000250830dcc00c08029c300fec480a4a51ba4001c1a9e2c00440800233515324801208001bb0356908048081d30b0000a08052080277f00131480020803071004738809c,
  0x20749400220c2fa0003208011e700b2548028080dc3f00180c805a02c478002408579d300009080b065809000460802db30111b480a40801c130142c4807e0e2300012c5a60e803f044c048018c080bd59008b30801608068b1000dd48030081e1490009548018116c04000808026b30c2a748030080079f41609c80fc44f32c01920803259002578807028045800440c5c00002e08017a500ab3c8018080001d1c90ec802047e084001808095cf007754802a0801b31175ed0802205d32400060800269073e6080120803bd100f8f4803c5a239400860531c8002e2c621400060800b470031508012080913d00c48c801e073c50006e102ecc003a081c4ab0001e0804e031884002a08000ad01f1d0802c08004c73eab3880b808001b10612a880b4081ee77001380856008002590065c080cc0801f9103f9b880d20801f0d002144810e08001f3009aa8807208001cf12173c8120,
  0x8004fd00be7c80820e8f5000360a88b1700000c804808399f100047480200800ec3087cdc804808019c700b2c4802403ccbc00166e397000420270540068065f5c000c0806343002c84807e08005cb007b9880180b2168001c1122c002a0095e80036c085f7a10000788258080017b00acf880260800a6f554314801652c380003e03952c00242258ec00780814c6300119c802e080022d3b47b080140ff81800120ce0e4002e08000c70cd2d8806e08003b900e6a480247e9c64000403c1bc000208014cb0aba18800c0a6e80006601d4c400fa3414c000183ca4d0015e078c14009007825c00820800f29001230821229ff24016088c4340050080045d6dd17c80e20819b6b0002588050080040f11f0a88172081c86100012c8156089e1d9000018801208000e308001010534e50008227bcc00180856f210002b480a602a9a80032,
  0xa24f800420800071080026504e3cd007a305300003a086c71b00003c80080e4be4000612a970006025eb30012c08007cd00278881542c6550017008011d700185080408b7670000808043a904cf40803a04521c001a11cf98022008014b1001ff8821e0815ad9001cac80040800b9b007ca4800601ed98004a33e9b40088080359b0062348048024e1c002a0801f7b002880806008000970684c080fe08008bf00383c80d20fcfe003585fc2b0001408193b5000f28800408001b70c66c0804a572b7c002864c05c006e08040db026f80800c0bcbd8000a08698d100003c80120743d0000241e04c010e2b8e50007608003550c62948066080535d00070880a4053090002808009251752c082d061b960004407de78009c0806b5900022080be0800301069a448048080095f00a62c807842c44400de08005cf0fc228814015a2b8002a,
  0x800071080058f031255001208002e3073218800c0801ca500d4d080620803b39006aac8006080007f01eee080106b724004a0a88f8002203420c00060081c83d000180801833dd10003e08088ed009ed4800c081bfc000a082396b0002e8807e1bb8d4004208000a70a765880740806c310015408016a4664c010a02840000100800f470011a0801e080a2d10077ac8006080021d00877880080820047000928811402bea0003a08016d300681c8042080135d006df8803213eca4000c08008f509b654805e08045ad0050108044080665b00f3888048891aa80028a351980186511d7c00380807a1b001e8c8054080017b0f56d4801c0800b6500159c810a080078b00245880cc0fa04000a0020b8000b60801bd7001c24800404b7d4010801c1f401b6080060d08bbf08342082451b00113480120800233080038b007ab900140801db70007c0800c0800c9104bf88801e3717c400d8081c5910001cc8022,
  0x8d189d0000348024358ccc002a08005f301c0e88016080bc6f00036c802a0800313082728800e5bc744001008268750007a480c8028b7401180800409013b84814a0803419000d08801e7dbbfc005008041bf002254815a09fdf8006617bdc4026a0800a755e0c6881b257d264006a11aa80002c0370e8000a084e199000144800807ad7c00c661302800124b8e0c0048020fe400940ce0c4003202ba7800100802b6f004ff880120848a6d00015c8026080166f123bf88064021660000e08001d3040264805408052930231c4805a09ff95b00000881f8038a3802d00804903008f78803a08006d300218481862f70d8008c080013703a34080166765e4005a020ca0010411d3f801ba080094f09c56480960800257184de8803808037f7035cc88048076e880066ae35d40024080002f080011b0a44d500340aa239500000c801e08003d1160200808a,
  0x61464008a0803095092bb0819a06a93400ac0545f400e008124090007f48334080082901ee1c829a08007370b6d188038023258006408043930096f0805a0808ce300300c8008080028d24d474802a08019db002648801e201304000c0812ccb000134802e08004eb008748803e1c49cc001c0913f3b00002480c803c8bc002e01ea680024b32e00001e715d0400620800c6125b50080ca08000bf1275b4803221243800700802cb702ea2880620800bb919b02c800a7bc870000297171400101000049b01d5c80481aaedc0050049bec00d061421400323c605803600800653014008813edab114033c08228070003bc809008033a1002794800a080149909a95080480800b113b6e80808a0800065084234804802efbc00129511c800a20a205a900000c804aa89f20009a080752500195c800c22b9e40012c9c150001a01e37c0054,
  0x23b7340068080022301e5d48076080028102d498806006d1b8000203500c001608183f5001b18806c080269b000c30807a089324001e08004490491e08168640ab000340800fd9095688805008137e1000598801c080314500531080202e17500036a2f62c000c080006d080011b050fb500120a7ba800040827e95000060803e3b1b5c005e5ac5b8002acdb41400140805d4700efec80ca0a61b80008080630d000ed8801608012df131d3c80d20801d9518259880ec080127d00a4e08324081bc430000e881b0256ad8006c48ec60002a06005c000408028210373a4800e080b9ad00018880760f7134000e0b1d6000222d97d400240801cb700375c8006453cd800660800b6f008f1c803208000610a31a8800608003f5003f2c802e0801ddb0dcad080301f6d10003026589000780800af1050dc0802cc2a4d800280802a5f005e68801209999c0048,
  0x3b029800860a0e5c002a08001078a5f48803c164fe0000c103b38000a4cdd3c000c039e3400140b7f7b9000004802401c4e400040801b4f0874a4803807a42c000c5aa6ac001e080023903e4a0803a1bb37c007276a478001a08121af000104808e0814999001e4880440800d2d011990811202d7a402d80bd52c002e144840032c01e02800c00800e8701e238800a097bfc000c47493c000e17b9a0006008020ff03a4608078055790006c080ab0500044881540b0190002408000830800377061b79004208001fdd700ac8006080c2b3000168803e089481100002c802808089c30012e4800808018f501115c80364d195000a6080a3550001a480a80800a7597c2fc8018080232f00114c805a080241900063080980801f0d001420801008021fb000f00802c050e48001008006d991b2e88036080312700d0a481320830e0900007885faa812cc0078,
  0x8109670000fc80140804639001f1c80120834a00012080457d004c3c804608027950166508092080160f004a5480581d6a0c002a4a0b08002608009710242a4800609b9f0002e0801b830e6f4c804a08010a54ac600818015c100013c1bcb8802ca67dbd401222b6990026a080090500187480400800cc7001c4480560800059093850800a08024f50013ec8026080169f03e8d0800614e42c002235d6000096080003b080046305f6c50002082cd0004608013ff28f71c80da1e991000ac0800e5700241881380801c8b0079388014459220002a08003f100a3cc801e0800bb96bdad08010052710000e2ac79c001ec939c8001cbb6320001e13c3a4006e8172b800d0081315d0037c8809608002d73d23cc820c20e744006008324590002bc80de0a6d1800be4be2ec003e19379000a606057c0138068a6c033c0802f4b000bf48162,
  0x801f67055b44812408001fd080022d00db2500a20801237143ec880088d3f88003a0801b59000bc480380803f790005e4803008235f90005d4804e053f48000a08008ef003354802c080285d0010e4803a080e08f0004088032080253d0080bc8034080553d011664809c080023b1780a480d2080296f000a50803608054610034ec804e100002f526218812e19f5d4010808490ab00003482341bc50c015c0802c35001a2c8070080028705271c833e068960001e26d0ec009408ab6b900003c801252d6e8006e1269f40006c367d00004045198007408009430a5440801e087308500002c803602d6e8000c0800a6107d7808028080018585d8b0803051cc9000240804e8b0071b880780810217000138803008000c702f7a8808c080467f04c8e08016080083f08529c8236379c1800b8080072700310880ae080058f034f7481aa0d0a280032073e64047808309ef000054800c02f97c004408000c7080026501801d0004,
  0x8003e50293b8804e02dec40020080472f00047c800a0800a61008658804ec86e14003001b114007208004e10dcb7880380801a69000a588010204828001a08028750036ec801e0800c317b5bd880120827721000a94813208003df003a60810008001390c53a0800e02ea84000a0804d33004a708054d743d800424368e400360bce38002c2b9000003a0a14b400180f37a4001e10866000560858e6d00008c830c0922f590000148318080a0f3000bd48028314a9c007801ac64012e08545000960800281072c4c8022028620001808021d7002bb0800c080142f0995b8801a0802225000974810c18263400aa0801a2300258880e80801bc50150188026080055101b374802e096fc00092155824004e080c97d00170081f00800f17026ee0802403dab8001238cb8c000c080060d0069b4810215c9d800ce0f3fec0004050d3c0230,
  0x318f00014046e08001008000c1080016f0a2a09005a052ddc00127e0b1000061ce12c00260805b67005338802e092f7d500000c80026d9a48005402ab9000600803c6b003a70807018c03000740806bef0004b88024080aa6b0026808072082f3e300022c84060818587000210804205b3bc000808003b904cbf480100a608bb00000c800c8a896400680812cd90001c480220814e5d0015f0801a12cb6c010e0800161066fa082880802f83000d30811e0877c2d00017481e208016330019f0801c08003b9095b98803205dbbc002209dd70003208001e70114bc8006080035b6cf100804808a06a500005080280800061037aa08050080020b00c5808028080199700f0f08054170ce8003c080c6cd00093080060801505077c7c80180801ea10067ec808a8e82400012080f22300012c805a0800035080014b06de49006209679c00be1ded580140081a1730008088444127d2001440e8e9800d0,
  0x802e0307454c80f6073d08009a15eb44006608001c901f33880963a497c006e05ee700022080067f7daabc80180802011048744801e080285d0236a0800e080075504192c8034a35ce400b008005b3010bbc811208012af00217880aa08008ad00c22c82020258c0001e08005f300a1c4815016356c03f20a3000003a84764400303041ac008008000978e4e6c800423442c001e081016b000108808c0800ae5134ab08016032fac0008068a5c006c080074b500dac804e151ae000880cd770000e0809cbf005254802408018c701ea1c807c080ae9b001884802c08003e554e47c8030069e240076082e6cf0000908036080709100096c806201aea0001805fbd0006c019bf8000a02cf1c00060a2c4800505318c802200924d6500001883d40879501000170837602514c003806927400280734640056080844f0011a88004,
  0x5b7c1800640801fe1014b208014080025946320880185cc578001c035bb0003cb39fe8004e03e2a4012c02922c06a401f89400160803f0b03c2d0802680e6c4005208000c1054600800e0800dbd09a29480820ed960001808000df0209d08032080151700fa0c80160800071c0ed60808c027b780076204b04003608005650083d0805008117ad0012d0801c08008bd342768804863b8f80008480508002a0801525000cac80a2080efe9000220809408008ad3858188012088b52f00003c8050059bdc000c0800427080049300443d00480803cdd00b26c806408029bf003eac80805d539c00e85d888c01ee5826e8043c08003c70257a0800619c7040036762fa8000208071fb0017ec809cb7a1ec001803b3ec004203bdf8005e354ccc001a1fa798002a25cdd4001008000a708001a304740d006e0818a5d0010d8801810d7080042,
  0x800e5700a3e080060804285014ebc801e4abf98005608030290021d48130080100353580c80e6080095501bc4080240801381005258801c080028120c340804808099e500be5082fa08105cd004c448024080208900492c802a033ae000500800755a60400807617214c0038080013903f17c80640800251008094801803ae0c02940802dd300131481c84c1e8c0074080006d06ca84801e08004a900505080540367580018377728001e08000b508007c9013fb5003408004d5196dc4803e0800295059b88808808018c7016c088002196e8c00301fe19c0018a85464004e08140d10000c8801208dde4f00001c80060817c65001e98809a0800199080025701f3a502b4080715f0012ac80b808061c900024c804437b6ac005ab355e0001c08005f350c148800e020a8c00102801f4004a0633c8002e080a82b0001a4800c08c0040002080040f01dea0801c0800a210c529880301c09f8007a073fac00f6,
  0x80032b3103f08036051a34004808010bb01df9c8090112aa4000a08000b305994080ec1bb04800040830c47000420803608003b96516e4802a0800593045ba0801801c29000aa05009c00f408008bd006714837e18a248038c829e20001808002cf0133f0802e072204006c080273700c8f4805405bcec00085642e4000c7f6cac0016489b40000e08003f500f574807eb2b188011e22b4ec007a0803ae10004a88006a31b84000a18f9d8000e05fe340034085071f0001d4801e0806a87007cc88036d65084008408009c70068c4808a081ef170001508020347fb000160808df700027c802a1d70f00024b45b680008b5472800540808d23002fb0802e2ea24400140f494c001808031b1051fec802408000e31bfd7c82e808225850000a4804807afd4004e080127d0687c8805a081f97b00048480644a1f0c007e,
  0x8026c90564cc807408012b90671e4814e0800fe9010278867e0801169053c6480ae0802fd1029e80801a43079c001e02ef900018080b46b000860801809e6f0000c045b78005a7057c4002a0844d0003c080dc3100029880065dc75400040819051000234801208000f1080018510ffe10068084afb900011080300805efd000470805214475c001a080281b0474c880224e46a400d208004cf1cecf0800808002f9080037700fce1004c482ec8003c084877b00033080140800f95076a38803c09e97af000010809077e2d00030030250007ca6c1b800ec27a42001620800d0305fd74812008324b900004c82f40c4b7dd00000481d8042a2c006802138c0004361164001e0801993046d10802a6ac41c002a082527d0002888038759d28000c08016d3002800801c0800425529d58800c080003d046230800e0c0fc4002243239000420804a39000b94806c20e77c0002,
  0x80265902d1b0801208003cb0e226c800c08cf57700005480300812ab70023ac800691a0580002080004f08001514722650034673efc005c083d3f70000ec815a883290009e1bab2c002208004cd2e4f708026019b7c00342852f4005008020a1004174800c02bf7c00760801a510038e885de526a24021a063be8001269ad34002c0801645016064801802068c0034080016f06defc8012080028317ae70801a080caed002f14801c08030df00fd1480060b94780096050a84002c0ba3beb000004808a08010fd08156080540d5c9800540a1cb0001833d9a0002a477964001808000bf01eb24801608001fd00f2d080903d1550000808004b1052100803c8b6648004870ff1800282ef638002408000bf080022302616100260803191050684800408002516f9c5480560800f07002860800608019cf07298c804601d0e800080801145012308800624a1540028,
  0x16f62400fa0544e000f632718c000c0800949021354806c0875f4042e08028db001178807c08017b904665080601599f0000c080030500e8f8819809b9cdf0000188074958f0000241000061138788803c0f33400028080286105e29080440807bc7002b1880b80289980008080b5d5005ca8803402c580000808003a1072290805a28fec40034080538300531c8008080048100b66c80720803eff02faa0809408187c30000d8801408002394b4b70801c0480a80008399ae8000608086c500518c805a08042dd00c18880b4087a6000c408377e300007880de4e3fb402ea0476c803181abfa8002a5e9d240046141f780002080068506224c800a0760e0001e44bbcc009c080092b014d0c800e0803091000770800a0803335000f8480a4083febf00004c815a0800133018e4080600807489006900801e0802429000bf48002093091500004080ca08023c90b2734801e,
  0x80085302fa48802c0803e77010250807c08002690e35688026080630500bdc4801c0800aed01115480660802d6105d22880e008020b905d0f880240804ccd0186a0802a023af40024025c34000a08003df290730807808051110123c080503ae6a000220b89a4003c380244002a4288b000240800b232e9a28805a0802a4f07af94804409d934017e0800829291b708188b5d7800120080193101a540856e15a4dc004809df57f00000c800c0800f31089e448018080b04b00036c801e10000118c90d0801ad12e7400a80c620c001608001fd009c60800802d950001c080018d15cd68802c08055f30025008010465d2000540847105000048805a08001c1034014803c080994100d1048038263b6c0012adba78002408020fb009ad080b808003290b5740809c47c178009e05a47c006036f2fc002808006491669d480720800dc91194d8801a08011592579cc80d21199800036,
  0x8004bd012ae08032081f7e1000f7480220803b5f00055880660ef9340036080049323b7408014032f18002e28b05400126a5eb8000607dd6c007e080478300537080c002829000b4082238b00013880800419d800280800137017ef8804408031a901edd0801818c32000520800cb9029d54818e0801a870e90e082e6077eec02420800d0f026210801608001f3007d048018081c9c9000b9480480800269123324802c0a76ec00b4083577900040480229a73a0006e0839a25000044801e03d0e8006408001b1962040803802813000040800a7fa7a888802c206270001c08006bb00985880862068c40078080dac90007fc803a48fca80044100000b08000a3d7fb4100fa080107b006c84801e854670001805ca6000ae048534002c08063e900088c8294080197900192483f4c0192c0006080b82d000a508026080017502a99480ca0800bf5012cf08014981ea80040,
  0x80002b15d1d080060800c9d004ac4800e1d6278007e06f37400180270a4005e0803a270499e0801e02f16c00320801f1b056000800c169a18007208025f700089c8082080bb910042008024082a667000ac8801e08003b921e36480360801f3900f21080060804c0d006c0c8066080d181000888808404c290003c08014e327ade8800602772c001e035f70005a08074a7004704804831c08c0012080017501015880080801d090188d8802e0800907007efc801e71cd600056081b7c7001f54801e0800c5b0012e88058080026b01f8488024080022308005cf00e5810030083111b0004e08008080cf0004e307bbc002a08002dd075760800445eb08006202c66c00422978300016080013903b13c80200803bcb003b4480a04814ac00bacc0630020c0813f87000518810202acec00b4080892d00526c830c08bb92d00001481860814bb1000b188018c6a618008a0800a3d87d52c8052,
  0x804337009c90805423deb8000e0800fad02192c804208001c1450a28802801da780090821cb8027808243730002a88052236f34003208050c9001280804e08005cb072c2c800a0801069024450803279c8a400128b76680022080013d080025901056d00081461bc000c2cc2b400160f321000143814d8007c08051710222f0804a3cbf0c00640800a635eaf6481fa04a5400108099915d00001082b8171040009a072f3c00d803de6c00d808045f700084c8018080649300afbc801a1a99a800280800c77001878807888c218004e552d2c001a06f278000408002bd011370803e081e85900137c807e1d04e800780800f59006428805408007c398de208088081584100195081160800167052bc483a2086aa0005e202e6c02d807fea4003c08009a3004fc480ac080637f009e04803e062ee8003c077b10003005df500070,
  0xd72b800160800b5100b67c80440800509008fb4804202bf0000241b353800060a0fd07000014801816972c005e0844bd50000c080566fd99c001216e8f0002808002a53568e0800208006070253048054034d84005250f5500048080064d014f40805a080020b83c9348026075bc0007c0801931006228806808034c90036f881e6082e99700007480ea0812337000ad88088caf2180024080016101b300801808002e704c7108258080004f08000610c072100ec08005298e64f88082080a55b00ca4481ac08002f901b89c806a05f4a800265ab434000c7edf94006416a844003019947c00120801bd90541c880aa080032b165814803610ead800580800137080029500bda90014610b5000840a58f8003a0807d1b001c8c8042080085113c0b0808602f894016ea44cf8045a08005cf0936e4801e0800f2501b4c8800c08001d30224a08050075ec000240244280064,
  0x4b37800e605c1a4001204bde80028080011b0252d880544caa6000140f0f98001e0800cb3141514801c067b3c00b40800f4d34143c812e0801387003040800a03ab6c002c3f1ad4005408019b500787480100832b2d0001ec806808001d3080026900be7d002a023158004c08009890cd410804808006470432c0801408006bb003f8883b43827f004bc08002c51629b8800a026eec00300800067120804804a324910002410d8a80066082a1c90001b4800c9cac9c00043b54dc002a08007cf05d408800c0804e05000450802408009f7001d2880cc46f4d0004e08043270029048002573970002e19ce6c0036080011900df0880620800c257e287c805a080749b0019f0800495794800c6053acc001e8691000042084e5350000fc80ce0800cb5002b6081000a82a0028801b57002529227940096080001715f00082d80800ceb8950d0800c,
  0x2af83400a209baf000c808128dd00014082f808967001b016fe300254084c5df00035880060802d710009ac801c0807d8d00351c80020800dfd45c10080041cbdc800d808001bb6cb0e8805005882800420809aff00f3d480b4081d49b0003d4800a395f58000e080264b025a148004033e7c00ba25e7b0002c08669e3000088804608001374c58ac8060080fa13003144803608009ef024300801a08bf32f00001c801208000d3080038b032ea900e8080a26b0068e881823cb054008a0803a1f002ec085e808002f904c1308018080002f3f5cc080062f7fec00343667d4001219c0f8003002fc580006082df97000a5c8014030efc004c080373f000a8c800e0801d890823a080405858a00006080082300db6c80ce08007db00d7c880223ba92400860b2f88004003f94800600800517003af881c80804fa900568880d20869ca70001bc806259aa30013c2bd77803d8,
  0x8006d34b2f3480321365e8003c08194bd00020080123c2224004e311a4000180807dbd00097083ea0ce924005e08010911ecd80808408009fd015e28801201cbfc007aa13920000c08064a3014b4880d830b97801ce2d9e5c004805af9401740228a4002e08015292887c8803e081e55700110c801c664f2c00120800d0100dfb080900800ffd00b1908050025150005212eff400240800f0b03276c800c0823d370009b4800608006c504db80801a0802dc7003c4480dc0cfb6400ea0802231004a40832608010c150d56c82ec0817ec0042718c08006008000fb0257288060080156b046cf8803208006d907c90c8012080025100f61080a2af16e4000a08032cb01baf8800e080010f00f0bc806cac9d1400820c3e40007a0804b13000af480464dff40009618eb2c005006e6fc001808041ab000a7c8066080030108003f501ae79006610ac8c004c,
  0x13c078003c080118323c69080d20808ca70025348036081179100020080a6080df7300033c80440801edd0b9cec801223ae380018080a83b003f38809c08000e308000fb2f81e1015c01a9080046080131900207c801a0d8ef802400800511022628801c08003ad01f410810801f9e00032080062b0563bc800ab1103800500801e1300bc08801608001bb02af5480180801d95001074802a080085355570880260802ea30055cc8036086e80300002080be08005adabe994801403254c007e080115f00644081060f4d9401080800a9910f9ec80442c02e4001c1a322c02c03f371c03ee080074bcf046880c2080e6630009048012039e200046080dccf00015c803c038afc00140b6b6400100833bd70001ec8092260950000a21c24c003825222c0012086d29d0001a8803c2cced00028080080f154080800c080049d0075a88068080044507cfa8813615350400360801b9d14de408072,
  0x8034ff0165e4807a083fd370000e88268080491f0003a882720801f5100ab1c80c60efa08002a161e0400c60f2c68003c080269f01f7e0803017444001f21d802400d208026f50009c88022093799300000c80020458900022080649f008b8c803c1e8ba4000226f2f0003a0ae8ac003608008dd00ebb08014080535d00038880103cc048005408009f50096608030080023b080026500a50100300800151063a20800c17a4f8002a080050300347481160800359010bf880b408001f3186aa0803a080157f15303c8054083e2c030cca3fec004e080109d011c1080360801c1908501480a80801337034f2c80e4080006d0265d4807a809e88003c0802afb04cca0800c08000890c4768800a01fa4c000e084a1800340618f00002320e1c000608000d30c7760c08e0272f4007a0473300034080062b101ec8833c0336f0008a257d6c003e91efa0000c,
  0x5f2a4006c0807321000354828a59f7e800340825ca30002a080560800ec3082c1c80700bd3fc0038080c23f00061480fa13e090005a081b3fb00075c80847b18e400ae0800503016c68805a227c7c009c71c9c4002008025e1025924802412805c00060c15f8001805612800a20805bd5002954800c19db1c0016226da00056080010f080031302c43500525026b00528080068302f88082e20416f4003c08627a900012c801208009051307a080a20800ac1002f94802c0506bc0078081aa670004848024063a4c001e0241d0002a080013d03c52c804c0800eed0011ac801a0800aed04a99080402f3bb0001a08317ed000074806c08000b503bbfc802408449ed00023c80660840b2b00005080122be62c00a64fcf2000080800907008bd0800a08020e305b974800802c1dc000434fa64000e080031d0092c880360802629012f1c81c852fb7c0070,
  0x3ab58000a05c1b40050080ba79005f84804c01e3e40014028484000a080083f174e108074080b6d7000ef8805a601dcc00c42bcb5400e00803ebd000d64801008005cf0116ac809808007cf7fd9e4817a0921b850000288124080085101f80081281a3e30009c0d45180076080281f006b6481b60801381129c60801e08003e5012624804aa15cf00030080f7e70046908012080224b0072c4803a0614e8002c08001c900c20080128ce9ac00780812c01000154809408031270806ac8108dbb91c002408085a900561c8176075e80003a240054000208016f9052f78801009106800ba080f341000f9c80f8062eb4031c0826f5100096c8018080040f09507c800c0800209033564800e13d758003c080652f00331080160800f95007a94822408006fb001fc48046084c3000200dcaf00090730990002408002ef1a736881428c2434002a08000a70fe0d0801e,
  0x81de790009b08016ca15ec009c080005308001e720f31d00840800ffb018f9c802a081267d000270807a0cdccc0010907194006208000c121b018811a04bd0c016c08003a128de8c82420ea7e800e408002b300532082ec08009350e7a98805408a79a7000060808c0800abd002ac8802e08002770151ec803e08022e1000910807c01e1080012a870a400141536ec001e0982d0004c072d98002a0800d8b0017ac80da0856cab0002f08004192d6800ec06f430003608178c900011c80060803509013a48802a08092cb0041b4803a025b90003201bb14005402753c0070080025100728480d210c92002a6081607f00096c80600801ab100117c80600bc94c00380800d4f00231480360921f8b000038803c08028610cfe00804e1be2dc00660bb44800640800301009f9080320347fc009c08000b542863c80660802653047138820808000890be278822208047c300126c800e,
  0x8003ad01b04880440802add0113f080124f510c000a080ba25000768800c07b0c0000c2dac380012033c0c00440383d4002279f99800140800a3d004cd0805a0cdce01000004848632ccb001ea08010f301b60c801e080138b00294080020804c6100089c80100800cb30082bc807808024d9050dcc80142615fc00220804453000e40802001a380003a04263c000c08001190638dc80240b546400140811ba9002684800403a5b4002407919400200d0514015a0800d7902d9c08110cc89e0005a237a6c0372256018014a57b9d4005208943000061a511c00200807fb50009bc802e08001b1829a28802a0804a81000b04808a0234c0007e080222501389c802c082a34d000544804c0804bbf0012548014080184d124964807e0660d00012061f6400040809f2300018c8012069d2000bc08000490edd58800a1d97540002,
  0x800a1f00390080e670e77c0006832078001608010a500119480140801525023a8c813008002d70080f480269f9c9800760805ea500722480780800fef003e1c8002019a0800100803d73000738804a100002f32c02481ea08796910000c082d808001cf20b61080fc0233c8000abd3d5c0006083756d000048802a08001a364970480500806401001bbc80ee0224b80186080259702b89c800208005b3003ae880ee08004a3007254807e081cc000269ece34001e0831bf100096880a008471b9000108804204db2c002a080e6cb0001e0801e172b54001408592c30002e4800a080027700ead88036080019104fd4c8024080f8f900254480025497d000060330c400a2080033b265de080641000025080002b0c631903842076f000260807f4b0002d480181ae4e4007e3dac680016081bf290008ac80a8080003b055aac800e3278c0003c185668002a0808341009544804e08026050202788460,
  0x2378a800600802c81002e58807208001b73418fc800ab09c70004e04be4c0026bbf118003408006b90021c0804e1328f40090318324001243986000300800dbd0fae00804808008bd50ded08008080092b300ee080541d59a800ba0809b1d000704802a080004706757082520e9b7c005e05aab0000c0807d590007f881380834a8007e0800a6f001e8481e20800ae700453882e2038c7400c00671740028080265300d8cc8030080018d0800407008ea5002008471e3000244801c080035b01a6ac801808028d901a13c80480303e400085736440006080002f251f008054081f7870001488016ae5e14001e0800827017b50805a0801ad70020f48042080006707dc588018080a4ad00493880a808e43cd000018801e0aac4c006c103d1c0014080480100a2bc8046059970002a08035a10518ac8012a4305800180fe298002c08017bf245e3080a0312e100018,
  0x8012cd00271081da0801ea10060bc80a80815dbd000ca4802402e51c002a0b76100040080010fce61f08036080052989ab04809027fa8c008a983af0005404b3a800da080036d023fcc800c08009c7aa0d1480108345dc00300459b4002a08014210614b8818805531800100847b130000a88068080f6790004e88034022a40004a08034810020cc810608000c108001f703246100cc03034801f80832279000198841608123cb00449c800608000df064fa0804608494750003fc800e0801df90012088024087c48f00005080e408163f9001aa8804808070ed0002f8809a0e29d4001a08111e9000190802a082bc0d000394800a02a7c800060c31d4004ab39ff80010080194903fbe88024020ac000744ac3d8003c0801ac904dda08030080c7ff00020080ac0800a9906da88800e453c2c004608003c718300080801c1f0000880802c930ab5d08060080113900acb084c41435a80030,
  0x3a86f000200808a41006cd0803608280990009a48114081857d00200c81de080397d04f0e0806211885c018a1acf2801da08ad9fb000024819e068418003e0800c0700a39480280809e51002514801a0801a2101f1088028193ea8001e085f0330000b4801416178c001c0804f07023c04802c0805fcf0143e4802408009d900683c8018497a2c007608003d1b54910812e0807bd300f98c81480bc0ac01220804bdd02008081622d770c027003cee4000418744c00060db018014003a4480018019be8001c08001619452a0802c0842680004080002b06b8808066082feaf0000b4802c153994004c08007130210fc804e08caabf00004880d4080af2b007a80804603779401920809d270001b081ca02b30400040801b590029dc80125818b000480800935909180802602c5940066706b080028086acfd0000a8814401fdd002720802af10c1f64807e,
  0x800089080059502bf99004e12f4a400d208005d506751880d4080044f00695081660800b2305ee5482220bee0001b6458bbc03020801541002c30802e080e5670005c480027269b0002a70c67c000a081b18100082880620801093333fc48012080dab30003a0802802d570001406ae98003c12f2900036080004f1c487c808a0f3a70000a08007b50657fc80840804c4b0184ec80240800c6d009f3c800608014a1006300801e0a136400140c387450000048012024f580024080e9ef003e5083d60800ab53723b480980806b0500953c80a803aa0c00aea66a680004080001f0800071175921002a03f44400449ec6e400480801655004f4c83ac01ae8c0080080637f00f814802294f7e80012618bf4003e080019109b2e88046080132d006984800608005938ee1208032080f02f000b9c80dc08ccb3f00002480200a1554012008bd76f00001c800a08164fb0017d081744594f8000c,
  0x746c40044637d240016080009d02b3208020043420000608000e50445fc801e08032d100be2880524a375400b4080281b0233648060080079d00600c80a20800829977c28800804e928003c0800185033340801608001191c389c800c0810e1f0002c4804808003f508003fb00b28d0014080035900980c8006198688003c080285d0008c080ac0802c170017588168080002f05545886a40800b2d0042708034039d68001a08002ab1c43b4801c0803c0100acec80140801d6906ebdc807e08019ed0064e88024080010f00f730803a26298c008c0252940028d047fc000e818188001e0815d6900118c801081375c008616e910005a08b597b00009480101db07400840a20e4004a0221c00004383aa8003e815f24001c080011501392c800c0806ae10030fc80a220728800440808e7f0065e08036088f41100001c803c28333c007c0800175104db4801a0808bff003a30804c,
  0x81ab43000120802c0802b3f003838816e0802fa500155c80581b5d9c0024721aac002c080115f000d9481067492b00074122ed80322082d16f000aec820008017bf00bb2480181767bc000a0818f37000120805008006df24cc80801008003a90462608006562c14002608024f70286288016080007108000e50bbf4502a008006f70334a48062025418000a080276b09b94c8078046cbc0008046cf40024088f34b00005c80426e7148006602d2540006125360001008004cf6a8f008050711c2000400831f61000360801a080743f015ebc813c0c2e5c003230877000d009a6b002c01d2930014228af940392d365e80022043164004808e958500006c803847da9c006c01d9b4000a080201b0021a88068019a38007057df68001808004070204a880208209d8001608038a700060c801ec564f0000808036bb0015408016,
  0x801951233ad081ae0f7a4c025e08007f700c018801e0800371108174809c08530a10001a480540802ce307afc4802608179e3000a70803a18c324009e04190000160800071080031d038c35002c04aa64001261a2b8003a08001b102ba34801e08001e70242e88020080914500350880100d11a8003e0812f4f001d9c808e0a5cf000ce0c1a551000004806008021e501508c8018100009549410480060802bcd006ae880b40800241080025f00f9d101620800dd50088b4835e0801a6917e8f0800e082314700068c8178a252ec0012080222500e7008002080f52900015480040ad9dc00b0083b37700008c800a080052f0e5380805008000e908f3e0802808231250004b08036028b9c00120804b8500180081fe0a5e9400020800f7f047c0080420800e5900f80c80a8077b54009c08072ef0010248024081aef30001cc8004ac42bc004e03fe28006e17d6ac001c0800397003e94808a9b0ca000560e1644000a,
  0xc9f8c001c0800be14fc20c803c080cca7001af48170080392f010de4800a01ada8002c083d0af0001308034080001f0de6d880600eac18007808062a5000ac8808c15a36000be0800209080023b019885000c08016690a7bec800225e4e8007c0fa170006808011d1001b40804c08024af0109f88068935b7802e008001010749588024082d77f000570828e080052f11610c800208006c50041f0801608000b339ea3c80a20354c0002c3f16a8011405204001d208002510a7184805c0801d7100533c80d2080017f428fc08106019a34001208059570003f0802008736850000d0800608008e9045d1c80160803b03020e98803e0e6d1400041c92e4002c6985f4000a12f97800bc6e02d000540801d7d010228801080aa98008c96ae10005a316a8c0028080015b080016f043315004803d2e40012080007f138738807a0804f490126048198080023900871481de04dbf80104,
  0x802cb3010fa4802a0657f00024ab622801aa0a396a700000c80601e8cdc01082ed88c02943bcea400ea0808819012768836001d478000808004190039f880641efa5000080800a3d81ba8080240abda800300452d8003c08008dd003aa0801c0d29d80002036f8c001008003df0159fc80140825e9b0000d48082546858003e8e0634001c080a3a9002a84800c047bbc000801fa9c000c0801fe7026944803c02662402280800b6f01a44c802402e37c00880804ac3009f5480aa081c9ab000c10873e080136900296c80840232e40034082499700048c8024080004f08001252f0c7d000608000a30800101096ed1000803ca6000060802e5b0410cc801608009eb00bb088048081c58b000af8802a0801c8d0116c4802408085d300030c801801dcac00f6080008902d1e080e60ac2c4002a01d4800006c9317c004608008e908c478800208005ad0a0d0c800c,
  0x80035f014cdc801a0e2af80034080019908002dd060091005a081b2ed001a7c800808003f54c19d480160805ae5009d808210080626500d32080200805395006d60805808000710800269227a3100060a8d5af00000c8026126b48004e080434f00b3ec801c7688ac00600800c5f005ff4802408a523900003c80180826cef000264803608118510007e08018080017f060c30803e14575c003a0803d1901a28080d80800a1f6ac7d082184416e0052840cf7001c8080112d016e4080464fe624003c080004908001df0b48ad000c0802519005cdc8030080036d008bec803608039bb0087488008080732b000218802408006b91e1880800c081fd870002a880283d4d4800260d9fc4001608002a1013ce0804a0800f31004e94802e0c05d0005008019a905393080709713d000240842a3f000048808c19c090005a0811cb9001154802a0803e3305e0888018080194910fda88058997a88002a12ba840012316dd0003c0b09b8008a,
  0x80004903658880bc0807a65000a30805231b4ec000204af78001206951400640800dd500210c82c40800bfb00240c8032080002508007d30a0f910034280000590d0f8c0080938380016034b84005408020e3002c7c805abdf210001408006c5006268802408000e31423a0809608034bb00166c808a0ef9e0005a03e92400c4080444500075c815e1024b8003608241a90000d483d80838e1b00019c801608035b7018720801408019810698688078080042729e748802e0845bab0000b480180800823002eec808a0800d2102e1b8800c080128f001410802408045bb02f4188168080010f81229880360808a35001e0c800808000b5080026504be55001208003a1891f98805e08204a7000dbc8014071ecc017802dce40086048068002282886400140b522c00540800c2f0084f48028080ab73000e1c800c0b334c00f0080067f0068048410080122b0a8e5c80cc0b014c013808e97c000403f6fc0030,
  0x728b8003c0801b9105628080080800e9518fd30803408002c501d83880ba0840e4f0002dc80960806b05018be883bc04ce10001045033000020207a40052201e88000e0800a571447ac802404f1a4002e035d1800800803ebd01016880fa08001511ac7fc81220801a871803b0815012c950009427301800266ac96c00960d0d90002208004ff3452ac8006ca49a001920800071080051702a2f5001e543fc0008c08001e7278498804808024bb00312881e6082a6d700008c820a0b687f50000088006196d8c005e080136d0286b080240800af3005dd880202b5bd800a012c34800140800b1b446600800408063c5012cd880120f5b14003e0801693017c48804ed32a4c00fc08037f100dcc4834241f6c0001801b430000a032fac002a087f63d000048800671ae1c00c008dfa5100006c800614f3100192080a9070001a48048be07dc008a,
  0xf7b4c000c0d5d040036a6cd48001002983800080203d80046c0909c011a08004552414b880269d5bb4000408ce8c00142808bc000a030a680042080f46300060c801408004fd00f6c4801605bd10015802066000dc0609d800c80801a1700ccc881d20805f3b0014dc803c080011908002810b357500124732f80078026e3804c80819033000228800608006d32291f480020fb01800309c74d800c05e9f480028080063d00f258805a0a512c00080800a49004cc4802ac1b740000c08003c703cc38801e23e06c002808129af000b6480080801d950029cc80480800b1100160c803c0c00a40066080078b019a98809a08936d30000fc808c02f5dc004608002775330a082fa08006f7011b5c806205f3a8005a374dac00360806779000908803c2eca5000120806ee90054ec8096795f400054803ea800d0,
  0x1c682400425ef380001e08000490800137564bf500c0082197900006c800c0800f29001bcc80120802f8100b08880060805aef00d314802a04e9a80018021ee800540800f430015308032080b8850001b4805e080560f01cad080b415613800620706fc01a208001c1075b4084ee035ffc00a001d7cc000e080387d0092d8801e08013810024448010085ad370001a480206d849c0016084417d0000c0801207188c001e08095170029a080060ac589700000c80b60800f7f00156880ca080088350a75c80387a3554005208009f5001a40802c7ed2e80018690068004808006530188a880040806faf0004e08030080025902784080a23c5d6c00320c48c8006408011d100165080e03e4530000423fe08001e089cfa100008481880800859017f44811432a9ec0034d80f3c06860750a0000a0800907004a6480120ebfc8008a84702c000e0360b80006,
  0x17094801f80800425505a98823499ed1003f008003d1007a308016080586d00177c802443c5e4003802383c00d007b3e400300736a400121bf5b8002a38f0f4000c2dd134001e080da8d0017a0801a080098f08e154802e08003ad2088f0801e2e7604005644441800220873b4000608001eb0ab0188014080062f4ae930802a648efc002a08009a9144ab88022123d4400f618e05800560476440064080082900747c8036251268009e080163d007eac80782c047c00e20809ca30016988338080042700a8688264035530014a04e20c00183a93e400345e7b4401040816ed70002bc8036080c4f1006f10807e08011a507d26c801e080138b072c68806c080021d2278a0800a03767400060804091000c00804e4181ac006c89efa4005401b99c004e807b5800243fab00003244f9a4004c,
  0x8003a164b888803c08005d120c5b0806c08004a3059238843a07664c0030080141b0016ac80340801a2303c7bc801e3179a0004a080019908003a903376d0028080ba070017dc802408002ef02fd3c8054c0b85c00081e0b1400240bcc7400a00e4e7c000212dc700034056358002a09a2b4006208001cd030d3080a60813d1500024c814c8b7fa4003c029644004808004bd0064fc804e05fed80246bfe24c02742d2ae4002a0350a0001e07cddc00a22eaca0000808013270067d08184080010f0b7c7881ca03b1bc002a01fae0008e22d4240012af0aa0002c2687680022080027700ec648056085d1750000388018080ebb1000e088024118a20000a4b02dc00720800b89002f8880360801aad0d1fac806208016af01b698805a06aa2c007c2237dc0006080217301374080085f33b0006402be1800b0,
  0x8001c908850c8030080004f0800053030a5d003009e47ff00000c80383de754011808034af008f7c803611d5b8003c08028db00d9e0800e07667c01fe080103d0015f880d003fa9800440c1ba0001008012531ef6c080060814ea500236480145e8544007059a9b403d4d96c8401ea080344500d95080080802ec107b8e0803c09d91800223bf51400083d6354003408010bb094a04801830af8c001a08003b308003cb009b9900a00800c0b00388880ea08069c100788480a40801051007c0c803a085cc4b00007880080800d033e7188801e041fcc000401d64c00420aa7600020021ca001d80978300014020938005a0805639007a8480520800337248e5080969f651c009208030230008208072080008b095d2c807e0803c9700dac08018135670009409cfcbb00001881520800757da1c2c80cc1a700401ae0800ef902559080920270ec002840aed4005a,
  0x80025f2a53c08036a41f34000a08002510bf1c0802a07d3ac000208005770128f8804c080384103e1308042106d94008a08003f10243a880060800c910023f480241a8554003605ebd8000e6ab19c001c46745400120803b9b032880800e310d74001208000290800047a7e54100940dd7d8000202bebc00820809b8d002fd08030080079f041d30800e99177400160800b5d0cef58801e080213500071480600ed0e400140805135012674800a0ee6b00008085d8cb0000e0807c08006df045408817c0801ead0044b080344fb9a800560842f0100010480a8080477d001ce4807e7141f001c89c11c007f20751e400460800d13002d90803c415f08002c163c000004080133703a2a8801a08022ed04da048022080041908f58080140800a6301a618801008115f1000a98801e8ddbfc0018516aec0044081186d000dac80220800d1f17b20080440802c23031b58800a,
  0x800dc7001110816e080090509624c806c08031db02c214801e081a4c500126080622e7da40022034db8006801b6f8001e0819c13001b74801e08001a5011dd0801e09f0bc004288d1d0001e080492b02027c80a608000b54026a8805a01b7ec000c08001cf0800277017b45005a0803c01000a68803c08000897593908020afd5d000060801139002224834008008052f0e8c801e09ade800d40363a00046096e92b00002481be07f418003695bcac005808008290049a4805a0801693010f3880982954d8000402b650005008039bb016d908064153648003c08005bf0143d08054080063d01c788804218bde40014080de5b0008bc801009c474002408007eb003ffc802652478800040800b1b001ce080ba08673cd000114807a080bd95000c0881420802429081abc80300800065080009d5591dd006208000f15ef670804208096fb010d8c84980801319254644803a080022d021ca8842e08fe2fd00002c8006,
  0x80046300b96885fa0804d3300083c800a0800c25183690800208000e308001c103f94d00461d9a60003662bdac001a01cb400004080189b05c3e880020800c91015cd480280801231002f948026085d3910000b880480802b690923d8800408005fb007500803608003050110ac8048080028315a98c802609cf7830000088004080871d0029d0804208001f701dd24805605d680001c0802cb300eb98802609d634001c4c2dbc003e01d6c8005e08121af003b04812822400c007c0808a5b001224814621ba880004198f300054122e6800ea0802ddf077a0c84c202265001860800ec300290480fe03f478004008010731f2918800e0801b4108ea9c80100f1f74000e0d1390000c08002a50261f880040816211000e7080020812d51000bcc80049da94c006208072d90018e08006124174009c08038c5000bb480300841aad00059c807e080001708003013afc41004c19876801280802c09097b088364,
  0x341e800209dda08024a080059900488482ea0800e1d25a9608028080388f03dd70801ebb9adc005ad544a00146080127d000c9480580acdac700000c802cc0508400580800b29024c8480540802a6b02eb54803208285bf0008f0801c25ae980014029a7000300800751045b50803c081124f000a28808208002330170ac80260806a7b00218880b4087485d00002081aa0844df1000044805808619ed0000fc8026781c70005804662000840800d033b8f08806248594404c60800a63416658811008004190211a8806c11c0b0003a036f0c00020495e80034024870006e06cd6400160544f800f8080037304caf880347e6ed000061adf9c005027865c004870edac005208004cd62f85080440802683002ba88012081cd290003d48028031344000c080334100084c809e0800125011c6080700810753000fc08060080035b0eb380806e39b9ec0216,
  0x800b033cfe5c804c211764004e08038710087c08032b7b06c002a054f58001c0333900002974fa4007e6210b000660f145c003a5154f0003e02ebec0028087830b00015c8008041794003a6a3a40002c08000c1080010765f6c9001e08014a100695c802a080109105b68880940806227000cf08008c24ca0001830461000068f677c00360a41980006d7c47c006c02a034007c1cea8c010a0a3ac80006082fac05f8081fae90000cc801403ce8c00160828a39000138805637828c006c0372a400720801933004bd0801008007450359108014030bf800420827725000344808a0800d1f002ed0802a0803c6b01a1ec804c730b540012080038b00e7608068084116b0003b0801210b6d4005ebdd05000360dbc84003c0802b6d0038ac8036d9e0600048080a7e3007470800e0800167080019900a8a50016,
  0x804451042fc08018080013d03e9d080600826ac7000150802620771c00103ae384005c0801b0500418c80160801a8901c38080501bc4a000060906940078080037300f094802a0870895000050802a087150100002c800a02fad800080ff0c800343434d00056028c04006654ea980066b35b1c01180a9ea8f00000c82c432c9f4042808f774003a08036bb00b010802667864400160801079055038805c072bc00042032cbc001808056b100a5a4800a9fd518002401bf3000023302a4003002bcb400220208f800a40c16c00018080061102ffb080420800139413f8c804c080030109165c803809a928700001480400803b450531b48012473ee0001a29335c000c08030950009c480ae0a4a9800a01e94c80038483fc803a008019cf006858833608099bf0008ac809608052eb0002d080080848d630000e08096,
  0x90733800861b2e2400120811fdd0000f881000800a7b300eb881500800b6f00ff4882b808001eb0226c8800e08015cd05eaa4805a036298000a0800c910d253480ba1952d0015e0800aa90014b4802a0af940008e0d93ec00566236a800340c063000aa08033eb004f3480be08009710036c0816a084e46100003480a802dc4c00120801093003368802208004ff11e2248026022028006012729800600800c317eac78822e19eafc00a8080153d00242c80461356f00110080064947a8508070026c70006e08068450002848006080b015001c48801c0806571000ab0802a08001910210fc80183efa24004e089d90007e08035b7002c0480060a9578003608047ed01428c84b60aa5b0005608017c9031c04801e08103e10001b88030080035f0f2b88811808483970000d88054080033b00a890804839696000720b98bc0248297e14000c02dd1c000a,
  0x80022310eb0081da080045d019ed48280080024101a36480b60800d2102ba60802208001b70a25dc807e36b16001340a1b4470000088042080003d082cac8052080172306f9f0802c39c5780010080033d00e08880548b6c5000380802c77053980801604ee0400260801ab1004448823a020bfc007c080244100207c801e082ede9000060801808001eb08006c5008c110038080008b054bc0804c025788030208c502700001480301506d400be0800065022f0881a0122fa802161be9e4000aa6f45800320800985c21a6c803c99671c006a039e58003675120c00360803eff0024c08044080010d0de50880fa080005902e11c801804a124001aa02b200106080024b01a10c80ecd8fa0c002a16d39800166b3d24007e0802c6904e9008018ab34b0023c08003e53e92d880589dae080014039380001e0803fd304189c80160814b79000108806e669184006a,
  0x8013d9001e288012270d54000a08959bd00003080028d7124000a085c0ef000168802c0357e0029e09ae4d500000c8018051024000c0800823006c0c804e08000610408c080480a893000180800eb909918080261e74ec002e0689b8006608009710ce00480a808114f50000fc80180c57540006080125f004680801e0800281121d04808c1be77c0006080d3930044e0806a087a14007a080184903093880b40817983000350808e08006171ce984824c0877839000054818e0801aff042c208030085466b00004080360703f401aa022000015420b3f80098083c1eb00020880220807c930004bc80142677c4003608002ef0527f0802a08000fb037d0c80341a709c0020080024100c5a481301f050c001861a0640006080866300dde88024082815f00009080381d1500001808006070b6950818a085e217000174807a0c4f180034a98ba000145175b8009c,
  0x46c6c0034095cac008a080824f004b7880b6093214001e244ae0001213c964000408008e9031464801208004ff1b86d0803808013670077e080c4084c9b10000a8803c10000114d4ba080600d3860006c0fce8800840800af39aec0080a80800cfb004e3080365d866400962e009800c63fe01c030e080017b0255b082e60ca86c015c080091d0562bc813813551c001e08013ed12b3408054080dc93006a98800213c7d4001808394d90001dc802e080025f00eda8802c081cc3300035080906333d000420a01fc0042025288000c056530003a0800a7b0a7c4c80500835a23000064801e0898a000969fa5c4001608037d50007c88032ca13ec00240817ec30001c4806008e694003a0474d8004408005951e5960826408075b5000658849e086419900002c80180bf55e100000480100805f5700090c80360802c09000ae0811a0457a40032,
  0x800107495f8480260369b801568a8554007208046c9004b98801c025740004e0871c6b0000b4801e0800095088608800e080107b28e54480100800d55005b2c804e080565f0023d0800e080016f012ca48066587c3800045c5fe000de08006550094d4807a0803103003eb080ac82f308006c0802e93004a408060080236303150080660800071272004800203c2900048080062319b560800608064c70141a4801602e278001e083177500008480420913680018029d78005a04ae14000c08e404f0000248024080e0f9004ca4801887d6a401ca048820000c05b738001c025a70003c08efd6d000018804808183d9000a38800602261400aa086415f00011883b424098004140803b9b0229d880423540d4005206e91000540802881004ea880140800281033ce080420801949002e7c800c0bb1bc00ba0a182e5000010801008000fb08007db0120f1000e080024b0800359010bd50048,
  0x800065103e0080020f995c037e08001d301030080d2080014b119fd4814413c484026409b1a6f000014812c08007c90047cc808e72dd8800304690380048081cb0d0000a8808a2d5f6400900816d53000504804e080025f010e188006080063d033564802c080085f007cf48024d9702c0006080b8210018a08006897934000408000595a2de4801e080020b0cabf08018080077300d860801e0a1fdc002a08002770fb6d0804811fe8000480800779019bf08080080017f013990804612b334002428ce84001e08003012c3220831211e6a4018e08000a7080037302ea2100760835cc900012c804802b614006e0818f73000638802a085ef4300002c801e085a18004c1310a000e41b2118034e08014a100276c80060802fd10069f0801e08112250001a480204e6334001e3940480084080ae4d001a508024080016f080040900d1d9000408007453961e0805608001a37b785c853a0800133013a808016,
  0x80079d003414803c080033d006eac85280802a830045b4800808006b9161b9c803a7fd3b8006e7fb104003408a86850000b480f82e32dc00960a1b0cf000008820408008c34a9720805a1c2ff4000608003ad5c84608012085b8e90000a480361d2f30003402f5680054168c0000240800509313bd880607e4b18001206df5c002a8da6800096bce0bc006c710db4001a715d38006c082fb81000790819238e8c40036080006d34d4e0803408000b31d65c881340807fed00089085b00946f4b000030800e08027c100073c80223e1c300026086dea9000064800c08000c702ca94802e0802773001650805a798564001a309a28001c56d990003808010c900fb00800aac15bc006e08008a50ffb30807008000bf0379b0802c080020902f2e88010873228000c08008534c9b60805a0c831c0032080385f02f43880822044d4001e708a680024,
  0x81ddd700135c80380800ad90079f480220800649574e3080e008013690063d0840808001250800779012e81002818f150001201d3f4000253b5380034080017f07e4e08050080327b008600805226319c00380f73b401c00b397c00d40a06f400a8022964002e0735d8008c1e1100002e0885d1b00003c800e040b680024194240001c01cd580138abcf48000808021e50a815880640800f0700ccc080480807ba10057308002080064900e57c800a01c578005aa5339c012208007ed00f92081c20834e1f00040482aa08018850782288314048320000c5b1048008805ec68004408007e13f1610801824b0c0008a73ee0c00400802cb3001bfc80a80800515084e348002080010d0243e8800a96ac740012081dd9b0007e0805608006ad004c0c80160514c80032030cdc0046082043d0000788018cea6480050080035b72de28803a,
  0x80118d0090c4804008000df08331c8014bb085c002e4e1bf00192188a24019828008c003e3e1a0001c208013810b02cc807675d05002c408001af08001e701e2e9008608025b108c86c80340800a9300333c800e043858002a08049e500c9a48070080047f0155ac806608022a3015dc8804a0dbb2c00060801e1702e208802e061ecc004a0808c5d009d78804608386c30000e48032080005908003b909f84902a408143630000f080480800125024f608002075f5c00420801f1b00b7e880120bf0e090000048046080cbd7003cd8812203f934041e0d4b68006613c6d4008c0802d4300118c806a475ef0001e0800c61030354804a080055d002ce08090080cc9b0001c080042146f80032080118300386c80845fe5040030b21f2c00340800a7b0217ec8050139814009a080dde7000510803808029d70424c0801e081e5470004ac801e0801e0717f888811e0f0a1400f208143c90005f88052,
  0x8053f5003fd4800401ff740068cf18ec01620806d3f00052081e6080230b0a306480f421774c000c08022f700162c8036080033728a388801a08012cd03c85480300280c4007008032d1000804805a7a3400001209d704009e080743f0082a0805a12d2ac0004080074b136e0c809008000d30113c480320315e00010080199902ba40806208000c708003fd0207dd0034085254003808010af0051f480180800fa712df64806a08108c1000d20800c08046d3001a288092080953500c014807e082f221000058809c08bb57f000050823408000ad060548874208fa540014080cbff00214c800608de30d0000108006071044005a080085d015a70801c4fc3c80012095ed40030343ecc002c16976c006608059b100bff080100802b6f002850800c01d5f800480805597009288801a6b3a8c00220806409004230801e32655c00540801297059514811003aa84011a1925380012,
  0x745c0c000a0801025002d788008122f480024080016f00ee10801e15604c008208199af000090800e496fdc005412240400880800a310193bc807409aa84004627fbe800420803a1500be8c80200802f8300883c80760800d4f00ebc88422080321d0028ac80900800b7b002ac480a00db42c00961f6cc800420801e6d03fb6480020800a573cbcc0802208002ef2a6b34805002f82400a60800b5d00be50810808515d5000180812895aa100198080018502fc00800a08091ed0003cc801e0801e01001650801a080a22300487480040816097001314800e2535f8000c04b94001542d9e2800a809f3480044324ec000121321ac001630ae30000e08042cb053f748004085bc3100018c8018c97cec00020800265af7ae880d63440c4003c0800db7019a1c81640801a93000a4c81d2080074f987df881160809bb1002c448142080085f040b78806808002410158c88006,
  0x2d0e14004e0816a09000118802208018a703a7f480440819c1f000a248016080047f004e6080060354e400180800a6f0017f480ae081432300028880960810cb7000864800c0800335346df4803003207c004a080011556345080822670cc00020801af3001d68801008005db0082c88008080017f45ca78800c0800a3104f6008004080ea1900073880361548b4002408009f70040bc80420800ed53eb5c0801e08002d70bf8748596080669b0002a8800c080039708006b90070c1004608067c100071480fc29835c00a80248dc01aa0801843002a1880240783f00008d385c000ac153708003805b6a800be94c44c000e0804645000920800a08011d102e5248068080263b02a3ac802208d1680014bda9f00082080e1ef00024c80382b7894007008006a104e71480140826f530001cc8066158758001c08041f90004b080800814a2b0001d08048080040f057800838e08001330800607012265000212ad200012,
  0xae75f0036c2ad1e80092d922b400d23eb0900010080ada1002670806e14e114000a080019120d960800806d4b0004609fb1c00d20801a350017a0800e08001f706c31480ba0801639002510801008009e30037b08078080002b07bb40809e0801073000ebc80fa0837ddd00021080f80425e0008e08017410c9bc4801e259a2800246edf000200080094d2e3100808a61197402a4033fb40120082cc6500005481400802f0900e4dc803018a0c400300502040078a2863c000a8202600002081361300044c801608002572c667080140821869000548808a992b7c00280803b39022524801e080024b080068300d54900260806c7300025480e856fe8c00486cc894006e078d60008e3fe8d4004202c100004408002ab038578808e0840c3d00021c83d4080028703677c80d20800a8b0063b080f00809a250007d08264031f18005808001fd246dc88002,
  0x57c570000c080526d000d38802601972c002a04a8b80028315558001e0800607034d34800608006850025808020080023900df40808a05ad0c005a8722d8005a0833acf000064804009d20c00261cfe38008215ef0400122843d00048ba7140006008011f5115380804a091a1f900001c8084080ec4d006d1c80540204dc010622b4b00020082430076e0801fbb005c9c809608ceebd00003880965a4774004008006d90c7a34800234947800280800f4f0becf880140dd2c0000406949800503f6f08001e02c53c00300788440010080045523f694801a036ab8006408000b5076e608006080044f01827c80483de8c4002a077af0001a080002b07f4cc800455cb5400128e32f00006080686300d17c800e17d27800de1566a40004427adc003c0b6c1c0014a130bc009a,
  0x51bcc019c08016d90427d4827e08006ad088f00804c73213801be2d92a4024608009070063a080120806c650015048066043f90002a080031336aafc800a080008b33e4a880240369c000180800e210066908024a46f28001203c6e40078080358f0256bc812e02ba48006605e99c01923a28d800280983fbf000018801808000fb0289088084046aa0002605e5f400ac08003d70059c480300807ef7000234803e0285a0000a0801a69006aa48018080642b005c4c801e08003f50254a08012080094901ed148012080017b080025f07e0190068057b18005a0815203000614804e1411b8008208011e70117cc82a0cc0a2c0032080a5610008b081261b1b5c03164075c8023c08003fbb19d60800a8ea3dc0002059dc8004e080018d05f4ec807c0a6d0400260800251571dc8801208ca421000014807801f3c4003a68b3e0000e48efbc00fa,
  0x19a2c003008071d10017ec8016080069d04fc208092080675b0105a48072084b467000038807207622c00460807f4300ac38801808a7fef000018801a37f87c0004080008308000b30e262d001e1c0080000808010f100dbb080a00808735003ed080aa089c04d00006480161047900078086fb230000c0802066728000180813507000110809004cc30001e086d4c06ca11616000180804a8f00cbd080240e39b8003008000e3080022d080f89003e3ca154007208094c30010288028085a0e9000048804e0936a3900000c821838dc64005e17adb00008080183b001f408022db335400086d41940016082d74f0000c0801a0800107019eec801e0804e37003c5080360a2a340040c5858400565372c800400800e6b07a44880020c9dc4000c0801e0701feac8030080114700c2ec80ac146e2c001e080606b00349880a267a10c0068200cb400e808000614ba2e48008,
  0x8188c30001148042080035513ec7880300278e8003e6089fc01200816a15000ea4801008a542d0000248054046a4c003caeb2d4004808502390000b4800208b82f1000038807608726df00003c803e1f6a60008e0b472c011c025dfc02ac05a9bc036c11a3bc00d801b7ac0046586020004206480c00120801a7b12fbb8801e08000e3080010f0b52cd001e04ae80000c3130f800360808a4f00dbcc800808e5c6f000034801208113b7000c08800401a1c000441bc7e800280800059cc8448801e080d66100066c80aa9fc4180010c03a68003202abb4002e056268005a08037d5000f9c805408003c72cfb4480320a0df8006a08003d7554f94809c08063ef005d8482ca08000ef0e21e88060080028100a1b8803e08070330024448042080017510e8d8800608d8355000034802e0ca53001a408079b7008ef884a00803023001aa88010435fa8000e,
  0x800a9915ebc8803208475ab00025c807e081b7cd00033880728798a401381693840448080b11d0001a4803c0800c5b2a015c82ca0bae580038080050900da48803a080332f0007a480c20802ba90242f0803408a0af90000a88038081ea450007a8803408ad26f000030803250b64c00240be626f0000048052032be00020080047f009220800608b11c70000a48034a9473c008c080a7ab004ccc802a080500000a0902dc0014941f2c005a2137d0002e0800e3b0080f481940bd2fbf00000480100b6754000602f8e000080800b8d006eb08006083819100004c8036040108001c060ae000b408032b70363a8806e0807ef1001acc80907326ec002208143c30002888038023408001e11864c04ea0800f530125b8832c31b5e000040800989cd67588020d877c8004657dcbc000e3af85000182a9a0000902ca020001e06d3340034,
  0x34f1404d60800ac10fb068801e01c5ac00e405b9fc00180acc6400460841c81000048809622ece400d2080a20700a63880a80800305134b38800c7a3f4000600800fa1111900806603d0a400120801f51000990801808003e51ac7608032772b7c006608ec300042080b8bd0009c4807208422db0003f8800401d1c0000e2cd67400420803bad005560806408000d3080032b076009002c082fed30000808010080005908004c102b92100d808024190a9ef084200806db1018c90823a0803cbf0021fc8014080280d0005b4804e08003fd04407880d8080565f0043b8801e0cf7b4005e073fb000020800713aa4344801808007f72385c4805e08170350011a080740801337098278804c02ac600018297870001a0801105000dac80302541c4001808005e74af4c4800a08017bf000a98802008003df00c298805808023e3001f0880b008082f10030c880840805e21003ac0808408008f9023a388016027fb40012,
  0x802ea50023dc805a18f1c8000238d19c000a0800b9b7d28c080840824ecb0008b8800608030550024cc802c08ac03900001c801c08027350838448002020ed80040080125333bc58802a082cf59000744801216b120002a0800b9913d5bc800215683800340858aab000060803008742bd000180805c07e4b8014e08015d701fa648180080100f001c7480f2061718004e0811fa50004b4804c08007f700e9648024080008902316c802639ab800006135b44007c08004d596e28c800c0577d400085b3784029e08045ef04912880080dd1f8001c0800d3d341970802a01db8c00de08003d10ba8408048130d1001fa080b2d30003d48070080001728980c801e0899853000060801a0776e4002a45e6d8003604dc1400360804e170181c0809c08018b90097d8804629b02c0024080021d00efc480124a379000960541bc001a08006a30032b080362900e40130,
  0x954bdf00002480740805107001714802a397e980072061d9c00cc64b9bc0064082ef43000264801a08000ad08002c5022811002e0ff03c003c8a1524009601b7b0008009b47001b0160df001ae08029a7018ccc804a02f860001e0b0594001c0e280c001a0805c870032188204635350002e0800dd50016bc81d007291c0006080af43000a28801608002e78e67c480064dea7000200824fd3000230818408006f71a884880f0080025905104880320522140040080b70500059480d2080c0d3001f80803008405610001e08008080058f061cf08100031ef00072080c3a70003248050080077305d704819002df6c005608001610205c08012086adc00be08023c90caaa080080f721002280803f5f00f7c0803a0793ec008c061684037e0812fa30001488006a0ce7c000c08001cf10081480ac08003f10177e48006371c7000c60800151080046901ce9d000c,
  0x921cc0176369de8014271e7c4031e080062f3e2f68801e322494028401a09c00ac080357b01bfb480060809a0f004650800e080bb97005cec80181cdbc4003615cf38000c08093c70048408040081df4d0000c080240ec598000e0801fa50017ec801805da5400340806f0d00939c801e08021851142288060080107b041e38801e1553c4009e080562f000b3080420b5a240012d22b78002e080004f080010f084cfd01c8080bef300039c8456080065300711080bc02c738002e0802fe704e90c80566f3e50003a0800f172eb96c80025329a800900803c5b0042e88024080e003000f708036080170f0915ac804801c46c013608008699274f880a808016eb0050588090a0fa58009e04ae34002a0803401001a78801e024d54000c08b457500001c800608012af01c7c880cc024f10003034ca50000c1f0d6801c208024dd001514800401e0fc0054,
  0x8038c501481c82160801885001898814208004b101905c804e0800b5102b57880bc1261f000283a5c0000200800943bdae40804c0459780006085fe37000084801801ff8c00500800dff773dac8022084958f000048805c181610004c0808e15002f588008080ae230008a8800408003f10095a08012080003d080008b0c2fc5000808011d1001604816e02ef3002e80849681000040847a0fc0c4000409219c000c080055119f79480180878f0100018c8008025564002a1710e8006056e7080028080b179002c88807208104290000e4803208016f70f91c08094080227301609880065bc26c001e515eb0002a08060650004ec800e08000a3080011b1fb021004c0800cfb0082c8800808054910027988034080028101a6d0802c08000c7080035f024c2900760803c4f050b8c80483078240042080a1c5000168803c08000f102ee00809832b87000700800233025b90800e08018710f4b7c80421d31d00004080c1db000fa88132,
  0x3284c002a478268005208047350003b4802608004fd0df778800c209c5003ca3e13840002a096e8006a47403c001e0358680002080378d000ac4801004f764009c0802cef0019d4801208066b500991880a80c9e2800506bfa08005808000c1018438807e0804b6d00c84c810a07fc88001c0800d69006fc081d6051cf400420249d0004cb7d33800fc08008713baa80802003514000420a030c00700801247002064828a115748030a08003a90052bc807a08006530052c080106f672000cc929568001a60bb6c002a08008c3002f8080b80424b00012081000300228c802a0846a800320ece4c000688dd58000a08018df00477c80360801bd700b358803c02529000aa0801d69001ea4806a0800dbd21de788002084a95900005c80060803cbf0022b880160800ac100d0d480723db888005633692c0594,
  0x54f34000a084019900028880300803eb90018d880d40816b9b000d4080460818e6f0000cc8062b916d0014408003a102b0188226080f781000d2c801201c428003801d8b800060803b7b00122c8022343cc800480800dcd0079688014227e000046081041b000ce481f4021854004e2c93b00070341bb000a244e1f402cc080045d03ee34805a080098902ab8081621b9b9c001239e608000a0d4a6c002a0eeb900002080013902509c80220800e2701efa88014080c775000f40802855aa90004808001157351e0802601cabc004821111401ae08d1f8013e0800fd300d88480540811cb3000a448060080125f00156c80144c82ec010608005c90645f0810411d20801f8080003d9743c8814e0827cad000264807e08006170f9c0080620a60b4002402c9cc00a0417924001409a30c004c082a4f100093c8092080132d0126108012,
  0xac8bf001a20800cf7051dec81d00804789000fc48076080064d2d94e08048080164f0264f080180800d850026a080d208001c1080042d014c35007e080193100714080565c434c008207dcd0005001c1b00012695b4c001613506003e60f857c00700801c8b05b284803e080012508001d304df79000a111b1c003208e180003008027b90786e080360800821027e6c805e0f3bb80024080d46900027080360968ed100000c8042080011b5b14c08086072134014a080095f003e2083a808062210010f08012080041b01dc3c80280300cc0012080055729e578800c08002696982e0801ec38dfc0030080051b02c57480a208068ff019740804208077a700059481fe08002ef0072c0823602660c006a080038f0bec808036c5e1ac008008a5733000074801208008055269d0805a09ff82f0000148028080006703503480183d950c000e0800e5d001160808208001df00b03480020803ab70668c8801e080227f08587c80c0,
  0x83fc3100055481ea030b700128080040701fa8083240801ab121285880640804d8d000330800c08006bb0290b880129cf924003e08004c1022448804603249c000c0800f31015aec8042d34430006e0801a2d000964802e7a5ae8001a08071ef00060480a0080128f01bc248012132840007295547c0044086e34000a0803b890003c080140e7a18001c0801b2f028fe0805c080034701650880160800c1108badc811a08000ad02806880082865280066080045d05e384803c081f58f0015bc84a208020e7096870806e08005510097cc80280829a01000b04801287e5200018080540d000750801e0800b0315768c8062c6f070001c0d0f0800564e3b5400c6080136904724081f208054f700b39c807689ea10000e0803bd7000764804208198590013f080062eceac001e76c6d800900c9368006a08000d30800511023185009c060414005cc8ce24001016ed5c004a,
  0xaa02c4005e0822bd900013880260802ba907e70c8058080085f001ac4802408d6a8f000054806e5ce3e8002408017c9006680800a0803703056e8c801e080d03d0002d080140803b210057f88016080035b175344804e08000b3070bc0812008061f1000c00802008007090ff140804670452c0048080ae13006d2c810a02483001ba0800065080008b0dfc1501ee080028108007f70064c1006a034f4400d20b01a800140800ceb2b02a080940800c0b258fa88038080648d0056a8805e1168ec0278080021d287ddc8112080057704c5a8802c080ec510002e0800c01ea7800120802ed3003d9480ba08001f7071dd0804071a9f0002a08002ef037974804ac22078007c080052f002b50803e0dc67c0004080644f00afd48018080bcd100114c8024064b6c00a403469c009a080510700604880d808017a5088728800206895c003a05943000840292980048424b480060080654b012498806e42d39c012c,
  0x80009508001b125b6f90042080045504b884804001d3ac003608018df001c08800c08001670289b0801e080011b411aa48054d07a54002609373870000408076083f94100021c803608208c70000d880b425c68002ca080fe2f002124850a080089f00640881a6058e94000c020854000c080042d0044cc803608021350006d0806608018850cd4ec801202f5000004080161b25a47880120803b1b0004ec80145ce874008a0803f3d001328805408012790fe870800c0824ab50000f88010080017b045b28801e1c0944002a08517990000488024080002b121e60804a0a547c002a080022d01b9c8808a0803b2d0005fc806a08046010015f08056b71fe40022080dded000660801a2ead5c000a0864a8003643e0fc062608b99a7000020802408275450006e88040092382f0000188092286ed4004601e228009c0800313175470803008e6b000b0cf1e50007c08018c700820880d8312a980032,
  0x548484005a08000970800101029d49036e2178c400b208000350711d8803c6ddee00026080384700bc2c8082080051503e970801e269a0c0020159b54001822b454002e058278006e066b0c00348231f400b6503e2800720839f9b00011c808e02fd78005a0800fa10bf52c832c072364003a129468000e02c47c0022090529f00001880140411d00066080020938174c80f01ccdd400b808d54c00ae0f62b8002a21dc5c000803b93c006a3ebfe0008c0800e09008218812a02127c02e40801a2f0142fc800c028f34006408000350683dc80680800cfb00d57c800a080247f068a48803c926a90003e78c83c00760878bcb000108812e057d3c013808006ad004bac802a02c168005e08099910009b480980802fc300cf1c802a376d08005a03bd2c002808001af06144c8038080ba41002894807e,
  0x813379000184801e080f115001088809008006ad01ed288004256410003008022bd0a7a30800e1027c4001c080c6a90041ac80060800d21022d10800e0800653003bfc8016080b1b90087188018081704100013880cc27fb4000a20800b990084548030109a0400141000035db541c80880802c93000bdc802cd59b3c001008051df00066c801808e890700002480322e1b280070080260f00190880960801645082efc8026080096b05a700804e080d32b004fc4800a080015b692a3080d4436d38036c033d7002045a305801980805e39006398801c08008dd0d0f20802a039f2400022e61f8003608019c702c30c80060801f9d0048b080064315ac00721d4aa0001e06f5d40004080690d009ec4809608000ad080072701a2b10006302694003031ffbc000c11a66c001208004cf0054a8802a080266901aed480180803e810037ec8006080c2ff000288807e0800047704b448002081053d0001488016,
  0x12a4f0003624ec84001e080d4050015e8815c08005658176d08052259134005a08333c50000488038ce80e8000a0800841004c74802a03ffc000143af2c8005408049df017b7080300803b4500337080b4080303b01b4488030080015d0105b8800404c440003c08017c9000f48801e19a2ec002408007cf00909c808a080478902cc10807208001cd11a29480422309580168336c7807220caa1b7000004801c19ea44000802f3b4001e08002c556dbf0802207994400080801529001394811401d594002e08021b3021c18802c09620000189ef83000c60baa7c000a1862d0000e08286a500013c80040e6db40006080508301d400801422bc98001008001a5021d688014043fd0002a07105400580804ce10329c480182fdc54000805d1cc00644f90a4004e0800071324fd880620866001000034827c080062f00eef485dc,
  0x35664004808196d500012c80140806997001144809418ac74017408096a700585c803e0805d19012f50800c082f880006cfa54400b8080380b0281dc800801f0c4007e0843d83000110803631a084004c0800b650027cc800285d248006408007f701d6a0804e01d19c001a085279900035080040800883a24b788002026aac00e808b92c0372080010105667083f008001f7088ad080142eb688006408011a7000cc080ec0803df30036c88010080af8b00121880320800fad00219480100800d0f07a90480963f3108002008349a50003f88024207f50001e0802b6d00138480163c5208003208000c10d271c800a0800fd90011d0806c08e8cc3000018803219d594000608e3e800300810d35002ca8800c307490005a08727b1000074802401c9e4004e2400e8006002cdc8003a038dcc006c36d6d400680800e7d007c7c842c080105100423481aa,
  0x8062830020c4800e0242b000600813ecb0009d0800a08009254b018c803c08017f3243354805a146fd0002a0808663009d4480120512b8008c863f60000a0373bc007a08041e7039f5880301b1aa800360251440006080a82900034080a61815cc0042114bd0000e0361240112083187f0002708246080333504340485be0800b9924466880e6081884100080c804004ea14002c080a985000bb4800a04fb90002c0802acd06fb1880160dd88c00440801a4d0301cc805a08013f900db50801c706098001808007d30bd438800e0802ccb00b294800605e820006a08329c50000b48008080b8c100476c802a07fe68002a0804bdd03b774800a0800c0b0058808026080366d00067c800c086965b00002c80dc17ed1c003e210c8800dc080047f03b370815cc9bce803d408000fb08001a5023e71014808004930828c0806c082665900010880a408067810002608066031cdc0040,
  0x8004494e799083be0805347000f0c83a8b2886400420804c8d038c40804a17920c00700800b1102414480141095dc001208002dd017d8080420804409002054803c02d544000408034d3000ef4800208001bb00e588804e15b8f40048a08e44001823e96c0028080030107dd24807408004b10205e4805208000fb0264c080781507b00008081538b002bc0805a795e3c0030da72a4006410497c002008007bb0db57480400800fa7077304801e0f5a48002608064750009dc804e0801e950af280807808011810081b0806408000e5025f08800e02d9dc0028080224f000c5480541037ac00ec0812ff50007dc80900800d0f01e9ac80c00b7e4403cc25b3bc01ec08093dd003b1480b8d8099c000601e810006215eaf400940881f3b00003c80ea081af170009f0801e093decd00002480600430bc00120345f000420f74c4006c04fa7c0024,
  0x49f6c80084034770004a08001070d750c800608eab000780801dd7192c208046ca98b40090adb7c4001e0805273000378800e080033500af04802a061d38006c29a290007001f350004a080a69300424c8004435dd400300800d850189fc80800316ac001808030a90086fc803a08010b100ed308086080b435001c3c819e8f364801da1dc81c0198080006d04d134806c28133c02705b696c000abab7480002080e66f00041c80460808d5b005fe8805608002410069dc80fa080726700b92880080a7343f00000880ac08000670f5460803c08015d7255be88078080098902e9c8801e08020c300120c80480e2fd4002408013af001ee480020800f295181a0807c080404300613880960800869cd65fc800e0be220002a08026b3000b2c801c8e659c00600e12c400362549b8001a06ee6400220bd99000060e4c24004a0432500060,
  0x85dfcd0000d88260080031d118648844ac29b2400400818f730000cc8086080127300e638801eaeddcc007c0803f0d023d24801e070de8001a08001390800833010215000c0804f09017cb48016080015d08001611f88a100080f27b0001c092d9e70000188018080ea35000888801e3e8b3c000c080049d01b0248038080008908fb9c805208009eb039fc08002080120d006d7c803c052e44002208001f302b080812c04ed08002a04b1a4004a14164006e40800ad9001b9880340818fb90002d080480dba80003e065dd4001e5dbd28006a06dbb4002a0867f6d000060815e080cac300177480160800d4f0011b8802c0800c738ac220800a0809e9500984c80660800971056b80804408012c1033958803408956c50000f0801428340800660804261009bd4800a08d6aed000018806008018d11cec78801e080614b0002c4804a08020c500bcf882bc053b8004a408e2d800aa08003d7ca399c8004081363f00186c8012,
  0x8011691e6ba085a2080015d08003a100da75024c06c614001005b5b4000604b5e8003c080dbf70039608042076944003e073660000a0802c9f001404801408011c515beac801c0840e0b00003c8012080013d02fe98804a082729900040c812c08068bd02140c802e787500001821e6d00006080f0f100108c800c08038d50123cc8008080b68300295c80222510280002023894003a082329f0002a0805608094010002a4807e080438d0056f8803608009ad0471d48142080158f066558817c080246b09f1f080fc08011a1004078810602f85c00d2080c42d0052c8800e080328d000494801008002ab00a11c82720e157800720826a35000b6c8132080167500154080b208115570023f481d60800c0b009a70800408007c30d30c8801e0272940030080006503959480860801ca302e480802408001fd080065500b6a9001c080155f003f0080180806e03000330800808029a7076840805e01c3d40044080fa07000fac808402d43c0046,
  0x80044924668480200966ac002e0803ec90226808006081c5d10010d4801e01c4b8001e8f97cc001415382c0040080619d0055d4802408020c50136bc805a09200eb0000188012086eebb00009c801e2e8be8006001fb7800a2080a10500515483ea08017a50440a0803c08015bb2b6698804208003a10165cc801e189618000e193a44009c080413f0005fc8070080049308280c8008053aec002208000c10c126080b4104bc8001e080738500264c80500801bf7000824800c2c9464003c991fac000608165c7000280800c247a08000c08003cb08004550087710054c7e328000c08133d3000230801e90577c004e05baf800220800fbb480384801a080030521e9c08070080062b00df20805097a2c000f0067de0001e0ad534001e08000290e6398815c01c690000a0800095040dc480200806da50055dc800c0800abd715abc803a0800043080008923f73100620800dfd0136f480d6,
  0x8003f50173c483b01f5df4007e0809a130001a8800423b5300002019714000415caa40056080008301cfb8802809bddbf00001880500c4238005408002950064c0800405fb38001e0802a250140048008079a2c00224e6e880068405b480084081037f00041081441ff2c8005e080009d02df54806608007e100f3c080ae19dd240146080341300264883000dba1801a80271f8018862b4d80054080094d00afd0800a0805da3018b34800603e9d0001407bbc800400530280002042b440040c4d9c40006080335b044ef88036080121d000fcc80c60800f1706b10081400800cb5005480822ea6787c003a300810001e0801bc50017648024080078d0064bc80124a7588006246585c001c08061870008c480984f702c00e4080657d002ec480de080092f06f74881ae08014b1054ccc80b60801633000cb0802a08293c30007fc8010,
  0x818b93001d6080284000003bb963080aa0800683b3bd0c806c17024c0010080ca5b00039c815008003a90800511003ffd0198054c6c00180272340198d8e064004808060f501b98480240803b3904c40480200e0efc002a0804357000a48801e08002cf080069d005775002a3baf5800180801aad0f3038800c08000fb080052f02107100123f4aec000c080d50d00044c80a82d0b7400d64d13d8015001d508039224829c00060542f8000c4e9e90003004fcd0004008035510004508008148fc0007602a96c001e080521f001638807e080199909852c8072083c78d0000a8800204cfcc006c0804b1301e7ac804820957c02d41e720c0012080128f130800805008007570d7ae0801c084055f000528800e11167c00d208011590039b88058080015d032928802606f5cc000a08000c5080037101f7e90008103ce8001e0ffdf4001e02dcb0002a91b6440184,
  0x39f5c001c0800a1f2d9204801e0800b233cb400801421bfd8007c7bd9200056085da1f00017c80161160b8005603b32400240dc6dc00060803f9100093880a2092f1400be080033d1b55c88002663ecc0006139fe8004608041ab038acc80726bd28800541fd160005a01f68c032c64d2b40046081f901000ac880441a440000340ba6a8003e43a9fc00880800e270017c4807a06312800820800a8b07dfdc83ba080010d0247e080624c1ee4001608000fb022950807e0803139006c0c803213c2700022d371b4003208002691bd6d880580800e5d0364c880200800137080048b021a59001c080118d020280801ecd734c006e0800371028c1880600803c6b000c88806008092b90025b8803a0801f51000b6480562ee928001843dc980048195098007802657801aa1d04ac028c08004e10676d4801208010390060188014,
  0x80138100e484804a1c0cc002f41ac18800401465c8002c0800c41004e80800a080062b0076ec800c14373c0014083de1d0001548036080008b0595c080280eb1d0002c0852ed70002d880180800d030376888006364b640016080181300249080182c6580006008010f108e440807a027884001008000e901d6c480744d6324002e080b63300412881200800b1b00a6988282081de6d0000b4860808008dd042dfc800a03c900001a080028308004430090ed002208000590316f8800608002a500c6fc8002168f380028caedc800e60802bf3003e24801e094ee00028080036d0280b080020800b8d3ca08480060801163006f40800c6e86b8006c08d321900005080048e7898003002efc80032092f5c02ce556068000208006f109779c800a02af90000c08058f1000318802c08011c500ede0801e021064008208031a9024ba0818608018b3002ff48578080198104de3c8018,
  0x800305555294808a080038f48f2e880200810f030003988030082997b000368801004c96800560606bc019c04fe3c014608008f90018f88054080006b023f208016084da4001a080035b02bfc08004caa2f8003c0804165049ec080500473200058080319f0254d080120800509008ebc80500800977038504813e035ef005980801ec1033180807a68d41c001c019e240030420b640068088960500004c8064080df3d000b648030080064719530c80020805c2901f2888030260db8002808006c5002f58801808000e3a9c818805408007cd008730805a0804d8301533c802a100001d2304d880300800f0706f4f8801401a6e0001601b1d400cc08058d500e52c80a40b9e84004204a3f0003013f2b000302fca10006ca2bfd8004208043c700773c8472082a10003c575808000806c278000a0803dab003cb480540815265002eec801a0800133080013d0132b90082,
  0x802b97074684812a080007102418080120809bc500ae6c80240a3cd9d00000c804e2134980012080002f0657fc801e0800cb305c23880b6757fdc011e7bf15001d603c9f40388340ac40060080058f01260c80b00803551001d44803c204794003a02b7e80032080166d000cec8006080158f000b78800c4407a00004cb67a8003208020ef00739c800608078a1018178809602fb3400360817a01000d9081987fdf60008e03bdb40030c8c40c0002080149f003b208028080020b132a5080120809e270030e4806001a85c008c14b59400102f4b7c004208302fb0002d08072031374000e0a2a43d00001082940edcb801300800665025e488032080a5430001e4802802fcf400f605fd780068081bacf0004b882b8080074b0e7d7880220812fa30012cc8042019ec00018042a5000d802622000200946600004d974780006,
  0xa24b40004136464002008003ad1a1c74801861a45c0040080052f0077ac800e080011908003d7025fc1041808024d700357084221f3e74000aaf22b8001a1f50d40010080a0db00030c8012080059f055440801408003050180f8801e08080cb0013e48016080023b0107708012080064d57560480020801c991473288018ba8b88004608003b90e0604800608080f50012c0800e2a8e040078080c17b00040c801001df4c0026741118000408033070138c0800c080017f0098e88018080017b0396d880f20800049080008b05f1f500a009978c03560803f5900ddd88348080bd8f005038806c08014710011c082103308600028080004708000e90de5d1001469d8b800d20800773010f54800c9cac9400582d828c00020817deb0000e880120804d51002774801c0806c19001f14802408136f10009b4805a0ade2000060b3484003208004ff00d75080640803ffd0227b8803008000f108001e7018709002408002390192008116,
  0x80010f02971c819e583dc803ea081a3bd000f1480d2a763e0001655757400244adad4004203eb0800064ef8f400180805107015b04807e080bf71000c30802a0801271004c8c8012080432702d618800e080312d00059c804e08001a30d748080a0080003b080007133e941003205ddc4003c080340f04d5248028081196b00053480840e730c001e08054eb0007508006b052fc002c02ff0c0042253438004801c7080076080010d08001d301d7cd00260805fbd025ca0804c080421f00df688036080662900c2dc83eaab457801e09ad41800020800ae50d685c82400805fb3001834807803139c01420802047002df0804807a40000380804643000970800c0802923000578800a0803ea1000fb4800209111630000208030080017504b50080220800397004cd480124cfbd8000268bd240036080cad9000658805a0800971003a948042080193313b7f0803c3d7948001c080004304824080b6,
  0x8008bf7283dc80780c17dc002c080387107102c801c047f4c0008023564003c08001a300cbfc80460800125323160801208005c939ed3c801a39a168001008009071d323880b6095bf8d00002c80060861fe50000d0802a15cfac0112080095900337881140800517011a30807a08000d3324c7480dc2ca2dc01740801f670012b483ba08008ad100f98802c075c700024086a28f00006880167d157c003208000c70269f8800c11270000240805e57004c4880160801bf702edc4806e08011d7002170802a0801591033c448078408e8c0034080008323a36c80320871413000020809008001b723dc808066080122b0017fc815c0802ee700b77c8040080023b00659480f20800fb500375880ba080169300a74480369d1b5800040800239019e30806e0809931001b14809a08044fb0004e080081a56d000465c3424001201dca0000c0b236800362586b4004e080ab01000840801a47590c027c,
  0x8015cd00555c805039aeac0174082c7490003d4800c236b340012080103f016be8803c080050b00de8080400800989114f008014080018519ab88802e39975c00c82edbb405ac080d2c7001c4c804c0295740042080316700067880c6297294002a0800b5d23dee88042080026b0f7314803c080008b08000b50bcfad003e9ee7e0002a3b944c0040080010d0b3dfc825a409a9800044fef90001808003e57069e0804a1fea1c003008006410053d48018080280700064c808205452800080216c800161c65840030080001d08000a39d4ae5000219632800b2d5ce1c000208008c3006a708040080030194929080320800119080025700fbb500c020bf3400044bb85c0564061d7c03fc0800d3f340e9c804e08019cf193608803801ca78005a0879b7d000184800408186d90018fc80480801b9100087c802608000f11ce0e0800c085f8e1000278801c882e10003e0465740010,
  0xa5f880022024e0400b40801a0305004c8020080271900b7ac809605fb90003608018b3001ef483640400bc000c0808c470002c480084109cc007608006a357541880669715d400321cd258001c080343702c88080200258400160080076d0dc380804a0810ba9002474802408016f7040cfc800628f9d800360802e0700e00c826a74afe800a208006df005f448022080045502c4f08078084b4570002a0801819eed0005036311000c41f0b48000634e63c000e080887b001a60800c08005d5004358801e08000b353c74481c00803d2103083481aa0804e7900931880240800287080044f016ad10072025c1400fe0802851010cf08082d5f204007e0e43f0013a080164f0f584c80ca308ce8002c0800cb9002b30803601c7e4003409a524000e6dedc0002e0800115059c7c80ae0829a83000228800608007e1005c1c80020628e8007816250800a6,
  0x36214000a2e3d88002001a158003c1db0f0003001a290001e0804c070275e48064080da9f00060c80a408041ef0017548016081de79000138804e0815133000444802a08039a7010db8822e08003a10067a4860c0858ff90000b4804e0801b591226e8803808214d3000a48803a080b069000a5c8038081b8ed0000f4801808000e9738f7c803c058d140100051bdc003208185d1001bc8800c10d7e0003003cf40002808000a308000e91c059100380800265005f8080428ed71c0004080010f030e048062080264b009f508024080024b100e08803c0807baf003950802808003b34ee2e0800e08020b1001f84804808d107b00001c8030080a6cf000784803c0805cf9003274803c0806607000bb4802808001f30174fc801e0800c5b0015a8801408012cd002a10802a080095f04cea480400c6c84030c0e1a2c022803f96c000808563b30002d4801806b984007e0a33b63000008801608017d500675c805008b09470000648072,
  0x2fc560004624ca5c004e0802a6d0019f880140803aa500a0d080283e0dc0007a01e80c000c0781940052178050006e0800cbb005ca4822e76e4880468c34da8000c08005fb080b30801c04f4e8001e0482c4006e279520013e0800c6101c834802e237858001402e6a0003a1a613c00840800dc735de3480323257c00028486bd0001208002c56111e4806044a54c002010b454001802ca3401f00815967002cc480a801f6140036080b467000180804208168d9000234809808044bd0009c4820a096d7803521bdb3c01ce08007616275888006081564d00021c806e180000708000355d47b1001c08009eb18f1f8802c01b1000012080030100535c800a08005570230288026169c6c00040804e2b00089480240259bc00560802681001e8080540340d8004608037a9009b948002080d7fb000c08808a2bbd4c003c,
  0x8acead00001c80d684de90017408004d50484c880380ed1e8001208019b50463c4807e066bf8009003b4c800dc080008b1015e080420403d4005608010c100c710800a91295400180e843400ce0800ce500edd08186080159b013ed48252c7bee0008a0812c490003a481b00800107080011b04859d006c0800b2907ec14802a1924c000400b55c000181803f00066080138700645c803c085b6c0042082a69100025880840801ce106e4c0801404c138009408004a300465080720800641009744801e0800e59047c108038080032b693ca0807c28fb78002608017b3000f7c803a5e34b802a6806814031276bc7800321b0a3c005a7b146000301d7ec0003c080151710ddb8803c0800ed10089f0802808000e508001990f3001000c08010f30058c880f008113bd0003a880086ea1e8001008002bd59d798800208008ef003df4808a43654001620802063050944804e,
  0x8022630051cc804a3bf7c8004c3b3d0000181dd270007e080ef27000294802c01dda4057401c0d400c0080416b0037d4804e0809d2700e8f8802c08fae3b0000208018114cb0001e5fb534005e48e41800200843573000038802805b3f800620800511110d4c81d4081b0b30009c4803609c0b4f000010804e3813f4002434c594009c08185f90021bc800408047bf00168c801e080009d08007eb01a19100e00800fa10b2210801008133c300015080061ff6d4004208002390099c0800208015f71bb8e4803408032cb0023c481680800fbb00924c825208030bf0119a0801a375ee4011815d98c00a808000b5080033d05bbb5001408200f50009a48030097c47700001480940813bbf00366c8282205788022a0caa931000004800608000e503a3b880780200a80016080374f001a648030020f1c00020800be900600880124ff934003408003a904d8a4800203f9c8001eb86fcc0018,
  0x1581240006081a9a70012a8808c0a16f000600639100310b4cc90039808010f30023808088c6d8900008080010702aa60802a0805c6f004b3480640801b37122afc8014084fd1d000034800a0264480012080015d0800287056245003002fea40030084981700042c80a402d92c00160800359008eb0804a080094f00235c8066081131d000f50801c03f1f8012c086f65b0000c0800e02548400760803995009c18806801b688004e08029050399c4807e08001370a61f0851457f2b801580497d80076080016704e444811006c1e400480800cfb03d5d48046232e30002408323c300016880082d29080006033d1c001e055ab00064080095531f548801808003f5080045d003df9000c080009d018420802608125650033748006097178002802d73800380a31d80058103ab80084080025f025cb0800812b5c00022080405d000f24804e170520005a,
  0x2b0c000660819637000a048058044bec001808010e7000dec807e03fe580036080025f00cfb4816e04f0b0004a08023270c753480041c8114001453806c00040c927c00140801d4b00298c801ec1b860001c1e9858001401d9c0001605853c006e08004cd3fe5d880120801ec10f6a04803a020d6000aa318994006a0824001000c78813e461484013e080011508004cf01fe01002023224006a20c439c000c0803a2b00115c8006033998000a3137ac000208003f100adc080724a2b8c00286801cc00180802d1f036a2c800c0db27c008c032f3c000446c374004408016f900263c800c080f8f900581c8010086cd3300012c800208000c714d6e081000800eb742f66080060800883003594807809678c00442c8e8c001e090a363000020809c08368090000f88022091d7c001e0d35a80038040a780022,
  0x80018d017954801e3d3660001001da00001a08368ab00008c8096a4c0e00012080085300bfbc802a2adb6800287cdd780008d659880154082b03f00006081220d162c023422e63401d208009f502ddb080540800959002bf88014080010d08002dd011e0103d265525c003a035bc8005a0b4bac001a371b00002215a0ec000c08003730cdcbc80120800137658c808018360b10002012113000180819ad50000e0800608078d30197fc800a08000e90c4140802c089ed800ca080010f055e9c80080800be1001bdc8028271efc006008007cd002a5480e408056330008f4805a095d50d00001880963ce07c003e08170530009d080061f3f4c001633caf8006004d208004a08aab7500001c805808aafe300003c80c008000e90302c480060d87c8001a14014c00cc0815065000acc80280802be702badc8110080add50006a483f4160e6c0332,
  0x800233029b80809e034c3c0040080d64300408c803c08018fd01a99480960cdc20000808001cd0900b080280909c0008008015cd0103c0805e2c32bc003c0dac4c001e08cc70000cbd7fc8008a4c1ff4008080afd40040081afdd00027c8132080149f374c40805a08053ff00099c801808002832c69ac804a080a4b90004a8802a050b540028702894000e0926cdf00003880600800d81001d38808e34695c0060100002f16374c801e01e6f000180800337b16600808008036cd0145008030080046300a8a0800c081f9b1000848801e30a87c006c080928300158c802a655360006c08154d900060882e00896449000018849851691800724b204c002408002b301539c80c208007c300759880125d7e2c00420b0800000c08007cd03d47880180ff7180036086254900005c8006080049d067040801c0800a7535d37880204c1318002208004fd01f86c8014,
  0x8092c5002a3880120800503004ec4800c080521b0007b480d2080179f0412e8803c08015f70081708022080c1e1001524805486a2c4005608414bb000038807008005d5239178802008adc330000688010084819100010880200af168003a0800a3906954c806027a1ac003208000f10800107024ee100184a71f00046080074507104c82b40abc5c0058031fd4004802db04001e08001392c4c00801e080006b0704048048080ade700836481100817ffb001fb482b809e96a1000014804605c6e8003e080137b00340c803c08fa79300005c8060080565d00587c806608062d500048880280bf65800d208003b305643c800854c2ec000a080201b000d80810e0f0c24001e20d798002008da18005808000b5056b98807408021b303dd5080189cbb60008808851d7000030806201ed54003a08002a5080080f0081d90126080bc830003b4802c08002cf0f79648306080074b1fe95882dc080049301cbd080d80800095164a4080a0,
  0x8002ab0277f8803c080269b00e280801a4decac002a0270080012093d64000c04631c0046024e7000500805d5500031080ac08016930171a883c8382ca800d008022b700cbe880140819fd3000aa08030034d80003408000d32a172880204fe3f800460803bb7000d2c8026b3920001f608474f1000084802608023530aef388016602ae400060800035080009dc240f100a412dc2800100803fbf001758805cb76dd00066915ee4006c679a6c00400801ce100a95c80ae08005d1002910804826e9e0002008019a9029920807e08115b10028ac80be0800e59054468800c080adf50002d0802c09fb2d70000088120080049d553328835e044ed4018e0985a00226982c5c004ecb095800304005480038052e8800060807faf0028dc8018080bedb001814804c0817eff0000b480ae080aa8d00058880620800b8d002284804e2bcc5800160800329080045500bebd0002,
  0x816ceb0007b080082d6e000028ad7690006e06d1140028b3040c000c02d6e400120800b0300313880de3a2e7c0006781980000c307b180018bce638001e08010510023c4804208006ad0036d8802008001d34064c881d2080a5e3000174827802ba84009a0570f0000e1b982c00d81e22b4002e080004726df1880080fb878007e0805dad0002b480880378fc003c03ff0c00081c2c5c0072080122b01d440804c0216a800660802581000ce4804408001b1009b6c818c084cea700031c808805dd2c00fe0800d010847f0802815a560001e081207700110480080541ac00b2063330009806398000340801cb500f0d8800e080026504dd74804801b4540016080384b00864080b00d3ca0004c089a18003c3a3f500038080051b065fe080640370c8015c08000d308003550779a100fc08000ef067f9881f8,
  0x8001d37960f8803008cecb70000188084080059f09fab080a8163fe0000202407c0064080285d06a194827008021850297cc815208058550040f0801e0800b030c8f24804c390234001e0802b7b002280803e0f602c00d20b93200108080008904397082620800c110432b480862c8b80000a080044343c44c80180800b9b0e1d748002080115f03c818804c080159b00f1e080f0322bc0004408002e32b7ea880101a4858009205e63c001e08925c30001188070a0bcd8000c08065110036c0802408133390030488044080006d13d690801e0833ecb00056c802a08008710029e0803c03c0c800a80806c7d0034e883e4080260f000e30829a08030df02d3d4800c09cb5c000a080da77000150802acf9384011c080690101a9bc8018080382103f5248232503eb0004a082777b000764802a04d648000a0801a7b001824801e08082d5009948805a080f7bd001e3c8008614534001608031c70018d8800c,
  0x8003b3017688803e08045d90004948076036e700026c2e45c004008015430dacc48060081f82500015c80c206cb200024080c595000388802208069b30007ec8008232684002808001337bf084807804d10c0104080022301eb5481ec080061700acac803481321c00780800f0b05385c81140618b400ae0365e8001e02d2dc0018080cb29000144803c080642b004c74801e173a7800204896f8004608d82c900003c809801a4f400d2080142f38bf28834e08008230143448112080043f1f90988008080038f0079b880041388d0000e0800f17001604800c08003c72cdbd4802a7e401800b406ec0002a00804d9b00074080d6080741b0014c4801e398628000208020ab041f1480340805e3101440c8120ba228c002a05b1e8002605bcfc00180cf13c004246575800040501f0005608008bf91fd0c80220808d29000f60801e08899c90000848006,
  0x5d1ffc003a28b720022e0817f83000414803c080b3cb009b34803e080010d08001bb01c391002a02a46c006c1d59ac001e11f91801600806b39021948805002e958004e05367400180905f4900004481800422cc007c3982ec001e0806989004098802a0806e03000aa4804a1178e0008202357401c4c3d46c019c22a3f400200deab401da08047b10009b881320800b29077cbc803a036210000c08002a508002ef005bf900240348f0001e08566ab00003c800c08058c7000fcc80bc1f5374005e080062f300e28805a0551ac00cc0801f75026a3c803e0802dd300316080ca0800115050ebc80080808843000244803408048a10036cc80c00977640008c8485c00060838a8001807ffd8009613014400be02d3600012080551b002c4c82e48b5c2c030630f8f80004080158301206080320800a49001e4c802a04eae80028,
  0x80008901b634803c052e7c017e08027950006c0804e08006df0032dc80ae080e1fd0011288042080178d003444806c08057d3001a1c803e06635001080771200042021494007608001f3b611508018040a400300ce0f40005c0232b8009493b52001087a54100068080141b00950080468a587400860495b8017401ef80006a02d6cc000e08154510005b080a608000ad017a8480360800c6100556880560805e1300e20480040a7da0b00000c810e0800607009a08801a062804006402772c001408e4ae100001480720800b6f0d6d008046148b8401021d2bf000fc04ced8004ad25fd4013005efa401be4751d80016052b0c001e08005151075208036080078b00c084801a08000530e47008018097aac9000010806c2fe0e800ac080277f001b60822a0803f7d0067248136081237f0011a080480801d390cd5f08032080060700da5c800c,
  0x80074f04b2e8802c0820f4d0001308094080016708002ef0208c9004a080017b00b29c830008074ab007f0c82141f44cc00b00800bcb27ec3c804e080fe75003e90837286b9c4001c0800097021dbc807e080a1ad000c78800e0800bb90157548046820e3000180edf60000203a18c000408004815a4fbc807a681460001614360400740613cc00103ae024003808026ef00175c805808001e7050ea4801808039cd001c148014086574100009480240800eb11bce8c80ac14085c00120801619034d1080600804879019650844c0503380010080018d1c84c8800e202abc00e445352400520803ad501dc10800e06ccbc04f60245e80002080061f3734e4800a08024fb00267080022884b400100e541c00020802359023d98804e5d6214004c995454005460cdec000e0cf1d0001c0ee278002c0800151080022d00e5a1003a03b6c400442c3ddc0078,
  0x80c1970006d480780920c9500001c809a08059b3011e20803c140b08007a0800043080035b1c41f5002806b87400c80205c402220d8130031008003d70458708062794524004e08753d100005080340800175080018d00d9c900b40800d0f003300801a1ae0540018080020b05f644811e3e65e0005608002bd023a1c80060437d8002a27a00400700800e870063cc8024080010d087b0481089c890400bc0806ae701600480945cc2a4000c06c7ec002004c12c00120205000010c949e0000222beec00302af8840034080cd93008214804a05ff8002c20c2b14066022287c005c156d7c000408025bd012c5480321000067570658801008013190afd58802636d7fc003c0800d5500835c8048080071f0036bc80100800a1306dc2c805c0805761007da4802a782ac800460804cf100dd94800e083c8bd00035080400802d1f018930800808002819482c0801c,
  0x1cc8d4004e19fac0004247d784005ac13dc801aa046244025c084ddbf0000fc809e08020ed00f440809408003fb053688803008003a9090f18805408001d3137fd0808a4298ac00260800d8702749083b808004fd36e34081580800a39004f7080120800209006d84800a08055fd0010f880320fbfe4002801f0bc0020176054000408180bb000624806010000d303660c80360800d2d003c30800c0805a670016f8800c1524000056080013700e054804215f6100082080055704107c80562869a0003a080201d002304839004e69c0008031604000a080e04500790880380ac98fd000008800a08000530412a48036080022d1a4a68806e066dcc004608007450fa4d0802c0800cb92053a880be08035bf0007ec823603ed700126080b4f7000e44813c2baf1c002a0800061080024b0255a9004a0800269014c5c800408001b700ebbc800c080018d049df4800c080066500b9ac804e08007d301e0f08026,
  0x80009703e4a080100800305035340809608118e5000924800c06564c002694e2b0000c08039a7004a0881f008003fd0129d8803e0db4ac003c5c920c00280c0594005002590405eead5cb8004c0800737043b60802c0802405000658801801c2b80088081370f000108801a038c140064082656d0000cc80060800017080045d345e410044080338300c6f880d6077364002a08000ad113568803c080f8350002408056080133717b18c806605a368001c0803275000e1080660800269042eac806c07ac4c00840d9e8400c808961bb00004c8042034ff0000a08009f5166a4c809c0802b8d0088d4819a093cf2d00001085d60863df9000134804601bc4800060801aad080ff4800608045d9007f80800208001bb097424802854dbb4005a0800b654425d88024378690000c080033700ca0880024ec4e4001038db4c000c0800151080082700a9750062080024101f498802e08004cf03b90480b0,
  0x8b0240002a0814cd1001084809c7b5d1c0052080003d89c97084f8051660027e02a094001c08002f50a9cd4804a09b788001608015cd05c70c80380800a7b16e914801e08098e3009380802202a65400068e611000080396e000460800025080003b165325000e081e86500132880d8080214101fd988064080011908006df019801005c0801eef0007a880700852d80020055cd8003a08037d5001524805c91bf3400120b3ac80028b1d6c8005006080804f801c6a801300a9a580006080307900e07c80126870d800420800125079b3c80d808002ab0e949c8122086a589000070800a08001bb015174800603f1b0003291feec001c092f31700000c81760c86f8000c0800d557a6a50800608002bd02e054803408000b30800199033c250008080029304e94480180644bc00060804625026890803a08862f7000084803243d218000c080fe1d000280806405ee48002c,
  0x80add10004b48042b0e19800c40801edd0c4a40806608000c5080065301968d00d4a1fbcc009001bc9402b808005db048c4482ac0ed3a4008e08016db003048802a080214f005acc80a21605900024472ae8005c0800da300137081500748d0002e037f5c0086088cf35000068807008020510353b880140842e17000320801e02fd8c00400803e1100203480860816f390001e8800408005fb0326d08012080a4b900083480c8080025908ce4c805a100015b143548802208003010929ac805409552c007a28e9e800d208101330004248052080023908005ab00d8c100300802d610005a0803c0967f800ea28ddb402ee2328d8009c080010f080052702148100d2080006108000a302790d0078080010100e484803282f8e80004080e681004c808050080403101802080122083f400240800745047524801e08058c7003de88042080804100fcac8018080cf6d000d6c802a15cbb0004607f29c0012067f800020,
  0x621d0003c08002335b1fd8808417db300258080003b08000e30524e103900801bf7001d00808a0802395130fc4805208d6d8000208014e30bb1ec807c082deef000174800e14b15000280835d3700006080020806b75007744804e5c53c0005808018d103651080900ad010001a08c26c900001480641ce594002a080017b00a020801a081afe70003a480040800d8d0162848066080271900211880061f197c001e08002f9030cf0803608004ff00608481c842a11c0108080080f84ff848582080010d300cc08042085b841000294813808863770000fc804202aa38003808360770001588030026d98000c080d9eb000620802208043f100141c80140808821003fec8006085795b000068805a0801639028d6c802e080008b080014b01e2590014080031d0c7d3080960816a770011e4800408004550076ec800e0417a0000c63c838008a024fdc0018080028d07c69480160800b03004098801401a7d0005a080151f001b5c8018,
  0x621d8000808005c908005e700270900ac01cf20003601dcc4001808001a3507924802a9aa3d00030080016f357f3080420577bc01260800043092d0080de0808d410016bc80da0801ecb042eb083700801ec10a53f0800e081909700089c8028082be73000054804410fd24008a020c680078d9ba5801ec06c7a00174084b293000038801c080000d0800095ae6b41000c080033d0167e880060267cc001a08027ef0083f880540802c1702fd40800408057050044b880329a0e8c003009ac4770000148076243dc8001401a0200036083648d0002748078367dd40058080059908181c8306038e680072080bcb7002c648150080100300327c80ea4d8b3000561bc92c00300520b4000a080eedf0025b0806c080023b080035902ed890078548c88002c0b389000301118b000d20800fa1012b3c802808007097438a48044080601100cbfc802816928400a8080c88d0033e48032,
  0x8016e5100d4080a40800bcb1a85f8819c66684005460bc6c4001e048a08003e080043f00618480fa08002570a06c8800808fa56700002880700800c310ae9d8803c0805c390002a08050080bbed003680801c08011f50070f8806605910c00260800167080048101abd100780811a23000140800a0804135000b7c802c050a740010080003ba14b04803e080090529c0d88006b81b24000c02de74000c08024dd000b7480301428640034080158f1f824c8062080066542a8b0808e0ae864002a080035b0c4200839e08f0f6700006481da08013ff0021d0841808096ef00222080120802bf9002724800203fe7800120801b6b01b40480123406d000100814287000450800e0b053c00243f6214006a069078001e08ae10700003c802002b60c00160805ae50063f080180801a4d012b40805616a8fc0042b8a47001b00814507000590802a4922a40004080093501c3d48002a04e700064,
  0x2b52400780322ec000c08003a1064f8c80e008a336100002c803c020434006001ae64003c5920540036080004708000ef14b3c1006a0802f4d00b43c80b608000f110ff0083040800d21009b58801e1b534c001e08029a10175808078080264b0b0430805408023bf001548803e0d807c003608002ab00e000805a043f3400220800329034188801e08002dd00c2948048080021d13b03c805c080a2f7001c64802402beac00de0801871000c8083ae080006708000a720497500240603ac002e5a6480005404a778002a98bdf400e00802047003c2c803608005030635f88004076770003008020c300de30807212678c0006080014b01770080540809ef5007f9880060800dcd0a01f48020080044f00ecbc8012080006b04f2b8805408000b30800185019cc1002222062c000e038ce000520801e71141f0c80a40ee2ac000a3821a0001802ccd00030228d5000080803821007f408100,
  0x3caed8008403bca000f60808b0900651c80aa245560075a08027c10079a480120800dbd01db08802a08001cd02097c80200c3554004608001376ab3d8801408d0ee50000808030655ea00040080128f01caa0801e0431f4001243af40001407ecc8001c01b4e000320800a63a8c104800c080292301193c800c080365902bd6c80ba0800295798b78802a0807a2d004e64800a0805ba3005a908044082f5a50005c8802a0815ac3000d9c801e2d459800301c0048001808014b72c32e8806c041cf000820803367001ecc8294019f5c000815d5c4000c080229f0034fc800608434dd000110808810a280002c080005908001e748e169003c6aa2f000ae1d647c001024af14001a86c600002208002c501a814802c0800e5701ceec801e080cf790020c880ee08f47fb00003c811c082261f00133483760803e8105728880720807a69000b1c80120821c07000120804408051cb000a28803a,
  0x817aef0000b4800c6b08bc001e08337e10000608002083e839000074801008befc00204ffe1c01060800f5b4079d0804208011ef49c71c802c08e3e4001e0e9b58001c08001d3011820800c029058000608768670000b4800811745400600800e210064ac803a85ac88000608007f75a1e6c809c13c65c001414731c000a0ba168001a444bfc001cc5213400fc08002ef049aac800e1190a800100800557003e58804831f338002001a5a8009601d8840004022a64032c080f38f00079483e2a6a20800180800c61004518801808030d10009788002080029504dbb48030080201b00320c802a080d1d50057e0804c080007f080009d08a9a900440802e190248008016080019908001b700d94500b4080939500648c80500801127006f7c8030081700b00083c800c08a22e100006480348b8d2c00200830a190006d4801c4bf72c00b09e3294000a256b00000c,
  0xce6144005e08040a9022c3881500801ff3005a48809c080385700159081380800d850101a08026029914000c0801c09000d7c806c08019a9000ab4806c0802e2500662c804802d104009a01a3b801f4049c600268080383500069080c807b2000148315bd000140632080018ce9038002a02393c001008008f9004d1c806208049b5015b6080647e27d800320800fad001de480b87f3d940008098d8c00d60800dff001728803808a5f710000c880647edfb00098080018506fb6080ac01ecd80090080096b006048803841ced8003a0801d5d03012c8060083051500018c800e0800d8d072ff8809c0481f00034685c6801340800ceb001160821c0813e8f002cf883064160e401c221b978002ac54e0c000a0811d31002070801e2b9bcc0042080025f263a908050023d70001c0825cb70004f880a2080494501da24802a080008b080033b01998100c6,
  0x27ccd0020e080460102b32c803208067130073f0801e0808a4100283c801608050770097c880621bd58c001c0800eed0204fc803c060684002a080bd610041a0808401ac280030a485a8011a304cbc00920691600192080023b01915480180bf884000437767c000c080207d080afc80ae5735d0005a0805ca700f84c804a080973300041880de080348106ba1c819c088304b000084808c093148b0000348178073ecc01582040dc001c0295a4000ecf6b6800100800c6d058cc8806c93b5b0004a08006d300d75c80580800c83002bd4803014cb4400020800f954196c8808230ab9c00c608002dd009d98805a08000611cb7d480f2080285b011800801230af7c00520820eb70000788048b73378005c080384b031d50803a080002f080016107592500f033d1340198080042d004e0c8008080909d00029c8036080809500241080120800e17004e3480303844640024,
  0x1a010000e0d216c008408013bb0010cc80f40998d3f00000c805a080033b02cfd0801e080227302c2148042080002f05d390804a26888c00c4080041b03771c813a15ba4000300801a3500cc20837c0800427019e188026080b92f000c14802e01c8c0001a08000c11238d4803a6a2558001a081119700028c80280803d970302948182022f7000241e11f800300b37c8002225da6c006c1000013d7a38480680f987402685b75d401ac086d74004029e56c00960812a85000948801e08010f1015bf4803e822c7000422ecc640004080e963000d1480240830040020081ab8b00034c800c05773c00dc08002411318a4806c24231c010a08002872d50e081080802ec301e770808808009fd2ead008018318e100012080006707bf84807a2a08a800840800fa308d2f080e20800e5d0075e481ce3ba270003e08271c900005c80780805551001174814a,
  0x80a44d00284482120f584000d6080e219005304801208006418aa11080e0080266503b990806ad1b5b4025833dca4012601c92000300810c4f00138080120690b4005c64d384001263da80001e055b2c0054080101f00368c80180803e1100534480460800043046860802c4114480028080020b3f691880b007bab8002204ec9c0116080922f002f08805a0836c5f0000dc83ae0a5b38001207556c00041d5e6c0008081315700038c8058887bec000e03a97000045bcb180018080024b046e48804e0800823003e1c80c87b505c000c080006b07a9d4804c0800fa300276c8006080021d011a90808008022db00c8b080a61e437400fe1c5028013808005930205d880040800b2900a89080421190dc00e0080006d08001070376c50016021c000078101c1000183a8a2000180800a9f0d1f7082de0fa024001c080017b00dfd48036,
  0x8098870002a081520817b39000224821008003df0042a481da4cd87800f40825817000180805c235f7800b202e5b4000c08863690000b480480802b6f0ca23c80240306b4014c99c58c00a2060868001e0800277018e5480d2080031d6d7908802a24592c002e08837e500007880180832bcd00028880c20eec7c001003455400540839ef50001148006021180008aa1b6a400c60a55a0033e0811f7500067c800c01d324002a0800ddb11adb880dc15f84001020807703002a9c81be080004708000b5108941012442bc88004808028810c7b4880c808000ad7369a8808a08002ef246f9480d62206f8001a080246b00754480220d3b6000060806283000294800e4d48f8001c080009d0216c0801a0800dbd00a81c80640d5504004a081276d0013f08042080d0a300023c80101f9d94002608493d90001c080460803023000f6c807419db5401da034118015a,
  0x8791cf00009c80262a6110002a084b50b0002748048022ff40006080001f0ed800804819a33000be082268100006c81d608004a31046f8815008002dd0b109880600aa218005408000df04bec0802e0806a9300042c801e0800565002f88801808005ad004e18800c0800b4700e6a0800e102c04003a07f3b0002a0800c31002514804419ea3400300802903021afc80720edf5005d60f3d2400885142fc00120802f11084b10800204404400a0057c3c001281f0a8000652c7c4004212b9b80024080040f0042908012c8381400060807b17002be08038080004f049430801607e1a4005608000c5080023b02c6d9001011218800180a4ec8009cca7310008c03bd280028100000b080008b747ca900360803307001224803c08000f102193c800c93ca74002646c0600006020c14007c0800e4b5e56fc8018080092f00dbfc80380800101080013723b0b5002e,
  0x346cc001c080150b001ddc810e0803eef0058c8810a080c149006c1c82be1a097802561aff1c004a080191b000f98804e0a20bc0228bbbcf400840801ad705e4ec801c080655f00240c80020802a5f06d9b8803a85e9b4000c08352f900078c8068034ebc004008050450006e48012080115f029ec880181e4068004403b6c000600800223072f8080ac08001c103bad880360315e4009c080015d29f1e4806e080207706213880a8080041bc16648803c08191690004a0800a0544bc0048574e3c000c08190f700075c805a1570b0005a101d6c03182718e400361faee0002a1d0484002c080022d046814802808718af0000848096021c4804d48be7500012044e74001a080016fc47668805a2e48c4007e080586d0002a88004080044901944080360805e3901cb54801a37b620002e0848d670001a48050080366b01da4c80120803ebf00b9808022,
  0x80069d08f5048052a9828800f808207530012888280062238009201cce4006015ab1c019209a209f0000208016596d9c001e13b8580078636888003c1656900068019c400042066a540012050ab80016080259f07ac7c801a08000c701e848805208006df3a3c7480420844c1b00009080501567f00016080061f5cf2ec803c08090410053ac806e05ef10002802a4e0002a39b2bc003c080034706addc8006080012500da28802408085e1002a00801808a28cb000030803e11e23401bc0be5a95000004818c0804aed006eb484f80801bd10b4304809c080021d0086fc800a0800e6b1029d8807821d968000c0800133015180801801e1b0005a080109143e26480120258a8007e0804555001524803e080017b024400805e0800d4f00b7cc80900800f0b20f67c804803fda40002080051118a690800606dffc000416f6bc005cd333cc003c,
  0x8000c501fc68802408002e3087a50803e2ab77c002410ac6c0004080078b00266480020808cb100392080109a4ac000180801f75119f10800608001a30f918c8030207924003c0801b55128934800c080005908000df6bbfd5000cd58634009e0800cb901144080580b1e100444248cb803b60c790c00300b3e040042080230b00b968804e08003137e20ec800a0801d99091818801e2f421c001e080013302bb90807a0800d5512aa14806a0807c81001f68800203704c000c199124002208043a9000c18801e080040f03264c801a080283d008e188010080009501cbd8805a080429702f274805a35ee90007a0801ca30019cc804cc8d654001e082490b0000a8800e081cec005a110e28001214b8740018c3de5c0006080050b72c6f88022022404001aa65b800036ace2ec003008acff100002c806c33a2d4008e07b9c001f40800035071378816e,
  0x800185080058f013fe90082080326f000b4c806803ed7400580804dcf014a3c80501313d4002a082303b00044080060803341042aac80540973dd100002c812c0800d817a34f480a208008053d81d0801008066e3023370806c0821d4b000a98819408269410004d083ee0802b990070a480020802fc3000af0829e081610500030c800808048a1000be4803403a2b4002608010c900143080044079b8008a09773400a80800f1702f6f48002081f93d0005008004080092332a7388012095544003e080017f0af388803a08097eb00411c80440800f0d2b31e4804008019db003fe4803808e88770000148210039d1c00a2080035501637880ac288ff0003e080219701d56c82e2081da950003d0801c5bb0a800322c879c007c44e164008008104ed000a9c80600800bdd001bf480640808e510086dc803608802f30000488024080bae3004fe0807808017e10018f0800208001cd01c69c8028178d4c002a08002d72a0c78803c0801ad7001e90800c,
  0x80104c00400800d85702a148026293228001208036050197bc801c080928d0011f48006080025100d260805403943800480695280054020dc000140800a7b00aaa880b2c8a264000c080028700ce4c801405ef84001c7b6e64005cc111ac005a0832a67000110800a08000973fe0c480620437f8003402d27000144f289800045867a0007e1b516c00128d63c00012080030502dd5c80f2080163900a048813e08002b32838048232080857b001a588026db388c0058083db4002408125d10006b480a8097aa3100000c8230080096b55bb748024044d5c007054c1bc03c8080d5230001948096080009506b18080282bad300006b1840c000e1a2c480018080040714c7e8803a0800f5305c6ac800e0823ced0001a8800a08002cf0585e4803c08032c900d77c8008c96f3400100902640072080050b020958800c08003590800829004ad1002c,
  0xa55f803de0953740040300d14004a05e568001c0cbbb00026080079f7dd0dc8004084f4510000cc800c086d6a9000024804408005c9002eb480de1c9ba0019e081afc5001fac800a30c9900072221e14001e0804ded000390800c08146a1000978804e09f3e3500000c808a233e08001808005e703517880063bb974003e0853641000110805208023090744e481460802f7d060f408234120f88019e097454004c08110d700171c803c0806d7f01578c80e408009f7003b04801e510be800620804fa901e08c803404f4f4002002149c00060905a2d000050807008002c500edf080bc0d3978000a08030d10053ac805008115a900085c80300803b39008bdc802e2d6b88004ecfb4fc00e62c6ce001b60802e0300eb3c80340801e250130bc8008084409f00008c801cac686c005a0800095080015b1783510066080368f02db04803e0800be1001d7884367178340104,
  0x80260b000634800a037d2800260a3a840034553adc01d6081d7550001888082080aed100b67c809c3a57bc001a27df28000a0800265007fa4804a01f370002207fc2c00aa0a1ed801a20bfe8c00260805689000448800407464000260800035057094828208012b90041b081fe080977f00034480be08000e308000f1105829003002c718004806e8f8000614ddec005032e4a4000a08004eb01483880420835ee70003e480060414d800440a5c7b7000010808208001a504e12c81b008025cd06aeb4802c4aaab4016e0800971300d1881180afed8019408ddc0002808000b36d1670801a08017cb00995c80a808044170067dc800a3a3db80014080815f00641080a00355b000540800377027888802407308000e68e963c0220080689f001104800805cc740012170ec0001005b2600036037f7400c208054df0013d0800c,
  0x1d1534009806a244001e08005b30d8b48805879018800260590740012080017f08003b9011069400c08002b31c3a90803408015290a0e78803808be080022080061fba5bec808405a324010408088370005d480fa08000670e15108152080100300121484920800101038b28800a105d44011a08016090028808024080009708001cf01c63900a24ca58c000c080e5670001148012290ad8004408082c7000230800a4272b400d4082cb970002d48012080443b001310804e08b552b000044803c08244030009bc80100806c590008f4801a08000653a77f8805403a4c0002268f37c000c01f284008c166f0c007c31fecc00500801a0500e8fc801c0750cc00022663c800040893e8d000090801e08003fb0560ac80240282240018080134f044eec80ce3f4ea001120815dbd00024c80f02e8b4c0140083544f000214800a057e280042080061702e974800ecc61880036,
  0x16af100180081ae51002010803808007db474a40806a5d483c00020e876800585d44b80036080247d043a64819408006850249ec82c8300d2c01520801b73007310804c08009c700187880120800047046ac4800691fc98009c043e30004e0802159000aec8008025bd4001287e6600082031674002a11992800020801f5100178c802ec0ca0800420802ce10030b48080080bd1d00061c800a0800c0b0028b08074c034a800a2c3305c007008770b700002480601a1294000e0800fa1005be8806c07e1d0001808013c30018e0800406a7b800b0547f8800ee0804fdb00708c82a0214dac00bc03461c02e60802149003c488054080089f003f30807a0729d4003a3d1a7800681566b800781cf328000c080d74d004730800408001c900f798803608000b508000ef0b6005000237aba8005a08023f9026294804c08006fb0b6274800c,
  0x800115ceb6f0806a29f0ac001a080003b08000892468c9039c084af570000b081c211305c00c4080f80b00012c803e08461d700008880100bec3800140870f0f0000208078079b50005221627c00320800dd5001ce8800a062afc003608327eb0000a880148ce04000180908d69000010807c0805c2f02890880421a673c0006565bd8000803228800e80800943766ba8801e080148d0011ac801428a54c003a11cbb0001429eb58012a0810bb30003fc8066035b08027208130e10012f480540801fe70013ac804c9bd0b4021c08082df00072c82e80807219000abc8066b4a170002c1b5fc80024080071f002950801e1751cc003c080122917fef4806a0800287008778803c08004fd051db0806e0801b831ac3cc80480688f40058080006712267c8050083edd900035c8072c08830006c0800251396bc88076080340105e9d48026032cc0003c026be8004c,
  0x8003f51ecf6880240be1e0007204c4bc000a683a48001e082a3c100006c800860592c0012091c041000028803008023530057888114090c100046080016108001b100ca2d003c04f1f4001a4fbed800ca027da400b6058f5800880805e210071e8802c0c647000540804c21005a98801e01ad1c000c02cf9c003a05d360001a05f464001e08000a708002e3028931002e083777500012c810e6480480026028ccc01c8ae32540030080ef930003dc81ec0800679060164802e080016706e9888008080095f0291b882441c7f1001221677d4002825adcc001805793c0026114220002808001fdbc7e108018080038b147360801e17964c004e7ad288001221dbe4001208005cb00b2808020080078d04fc40805a021b9c009008001cdc1bae4808209b8f800780800e9b170628807e2aac7401ee0903a00018,
  0x8000efa0a23481e6080130d37cbe8800a02e4dc000c080064d61d4cc801e038eb0006008000e3089e50801a0804b590005d480f60802f4d04c450801629a27c0042072fc00014843008000c049480009aa544c40006080037700d5c084b20273f40016a000b0000e0800e4b3f4604801e01f598000a039edc011408001c90caa4c812608033c1018f9082d002703000ba0801b7305699480260368500006080067f00493c80180b07bc002808003f119dcc4801e08004251a61788020,
]

theorem S0 : RSFrame.seg 52065277000000 52065277997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114451051144515055555515555415550551555551545555555455554511555411515551554555550414515555555450151555515515415555455555455550555555415551555555555455555555555555555555555555555555555555555555554555555555555555555555555515455155551555555555555551555555515555555554555555555555555555555555555555555455555551555555455555551555555555555555515555555554554455555555555555555555555555555555555555555555515555555555555555555555551555555555555555555555555555555555555555555555555555555455555451555555555555555555555555555555555555555555555555455555555555515515555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065276991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065277000000 52065278000000 52065277997510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500114451051144515055555515555415550551555551545555555455554511555411515551554555550414515555555450151555515515415555455555455550555555415551555555555455555555555555555555555555555555555555555555554555555555555555555555555515455155551555555555555551555555515555555554555555555555555555555555555555555455555551555555455555551555555555555555515555555554554455555555555555555555555555555555555555555555515555555555555555555555551555555555555555555555555555555555555555555555555555555455555451555555555555555555555555555555555555555555555555455555555555515515555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065277 * 1000000 ≤ n → n < 52065278 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065277000000 52065276991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065277 <= b) (hhi : b < 52065278) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065277 52065278 RSData.cov b hb hlo hhi
