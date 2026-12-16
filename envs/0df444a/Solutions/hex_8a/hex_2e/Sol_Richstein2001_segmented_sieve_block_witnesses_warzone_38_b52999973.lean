-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999973
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:30.971975+00:00
-- url     : https://prove2.me/submissions/d713aa82-debc-4511-b776-ddd59706e675

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999973. Every even n in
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
  0x80b983002234803c0288dc0016080143b005940803608225430003b4802a2823000014080036d08003c7007a09003a0f8a6c001808149e10002dc803208000d35c99b08084080020900b1b8800a01afdc015e0801f0103c238805409924490000108040cb3970005c7dd39800ee08585f50000fc824c08012d100434482660ac568021608018f50031548036080230b001640804c5b8258000c0cfb70006e0800329006f0480664eee78003015e61800a860b70800b87a7438000c411ed0001e08016a900ff54801a08000671994c08040080187d0051c0800808090af00a8b080242a2558003408008330a05008012484e0c00960851613000030801a067f7c000408001010298bc8006080010d08001c91c6ab9003843ac38001c08020690c54c0800e08021af04d3748006461bb8002e080062b112494801803c24c000e080074503fb5080347441f800b408002a100daa094d4,
  0x857287000038802e08000c10a1784801e08006470b9730808c08000c502fdc882200801f97000b8880620800b5101018c803a01e000000808000bf077f508006080315d004e7480280800133012c6c80260e2fe8003c08002ab02437080280800eb900108080020d577c001c16dd3c00081ce27400b808016ed0015fc80f0829ecc015c080017507679481a6080110b0bfba082262b0224006c080051700a04480020313880094080b21500a53080026b3914004213008800300281c8001e0821ab50000bc80be080028328ca70800e080b1f5005a7c80fa0801db3000c6080140801525007388806a080044500590480e0080f421001cf4800a0831b1d000090803c080c551000138807e080673700654c801e0802467000ea0801a08003e50094e4804009db3c0024080214f00a734805608137b900011881cc082b8490001e080cc088272700010882600856a80156048bec003a080172700bd7880bc081028f000eb08066,
  0x11c7e4003c07ef6c00680800313006a848040082df9d00005481b8dc8014006a080028d075e10801a083a9e500014c803c09e8b40012080042d00d6a0800c05a9b8002410a68000fa074f7c026a0805f3b005a18803c0800dc96ebbc0801808024cd008370801e08084470006e4804408004fd005bcc801e08005f323d4308004080163d0046f8801a386e54000c08011d1011384802e080ca7500282080600872d8b00006080b42e681800440800ffd0030b0803c093f98007e081d5ff0002a4806a08001eb080051b0104e90162175ac4008c0245fc003c05b7a40006080122b00e6d880220304ec00420800bc34a6940801e0814b790016a480620f0f4000420801ca50070f482c208008a500c9d8803208073c10004ac806a08000a701ef00805c04e8a801e0080227f000aa88046243954008a0d2348001e18306c009011c09400240470f400020ffc40000c,
  0x1eb40000e1acc24000656bd78002808002bd00a758800c0801ad50302d08084080009d080034704cd590134080235900664080a801ad10025247a9bc005815713400b45887a40092080711500f010807004263000801b3ef00040080015dc3cdb08006080002b09e54480740531d4002208019b51f01288390137748006c0808483000a80801a5bcd440064081d6e700063c806c0801e950143648030080028d08007cf009d4500620821905000128800c080034733ca7080120800cfb2b90548018024b3c00300800223077bdc810608003f50a2cf0811608049370003d4803c08d4d0700001480a8080eaad0034c4804c0800b9302046c803c38e524006c08032090019d480d80804e5300048c81940811771001c1c8034080042d08005150054cd008c07d8b400180803ba5002c3c8108232f5402681073dc00020800c6103cde8800a081119700201c8036027e88003004bd38003004c8d80036,
  0x9aa41c007810c514002a0810751000230800c080faed001a38802804f63800201b4fe8001803bd38001851eee8004e07b034005ebd8a900030080d195006030808c0828d8d00033885aa08157a9001c1481e0746604008083af2c007008079d5000dbc8008043d14001856f08c002e87787800180f9c48001408002a100e53080240b5dd8006603a94c002423584c0028081918d00057c800c080006b08000b3a7e375003e18abb0001c1b5238006e0804135001dec801e080022d08002ab0555a100a00845b5d0001e080120801b6b05cafc800c09dcec00480805fe7001104807e0800e2f1d0e3881760f5f0c014814c2ec00fec7732001667720ec00500800d8b0ab6ec812c08005fb72d82c81ce0800647002f00809a9f0594003208065390004788034080002908002f50b6d0100bc21b69800f06b31f8000a241164002a,
  0x8e805b000010801e067dec005205ff10005003323000fa3aead4007803f33c000601af40007a2fa7cc00120805777001a18807c0d9290010461f44800c60816c6100066481b0080207d003f048324082913700007c801608027a70008e8806c08a4ab3000030800e0802eeb01aadc8028080406700e8d4800208000a70ec600804208003f5aa468c8034a28f0400141c1fbc0078d74724002402d64c00400d3e84003824baa4004c08570400780801df9008c1c809008005cf12d224800c08000bf014f648020083a95500014c80120838f710000a080ac08169d30000a8806c080754d00771086ce0831a2d00004c813c080109108685c801e04b360000607d16c00365c4408001808042b50310688002083b6dd000134801016649400260803e4100b308803c35e8b0004608183110003e4806608020c5004d5880080ceb48000637a4140054,
  0x814c65000fbc804608006f7003e8880389e1e080040023f58004e0c45cc00e4080048b004d4c81b26a35e0024c063a8800fc2f425000940802e010a89a8804a2440ac003664334800220b66dc0006029d48009c12e5e000e0cdc220001008093dd001080801a0801a210688e48012058528004c7a6a300056056e640022080058f020d608036062acc002408000df08000f101434d001e090d50003201df540022080010d7d6778809802dd4800224279a400aa086f5d700004081c6082f7490000848128080162500958c8376019ed80044080575f0012d0800a2d483c001e0801e1300a7a0806e08031c300487c801001a6dc004e090f93f0000188026080052902240c804e2669600016455d6c00181ee034005003a6dc00461a1c1800240800fad03c87080ea08066b90113f480120800ce30160c88014,
  0x800cf101be5c800a056328002a01e294000e080004923e838806c7576c0025e08003fb03205482fa081491700019080180811dad001060801c080541102a138800c34dc10004a02c62c002e03b520001e06ede4001208412f10000c0804808161230029d080140801583001cb88040aaca480006080ad3f0008c4801e0801b550041408018080146f0e93d080c00800ddb00c7b0800c08008e1001938800208003f50302a4810e08004cf44a6b8801805210800040800a857a196080741d2e6800040800083031d1080200800463003a3080280b3ee0002412e41801160800a57030eec8172080011b2f18e88176d02464005818702c00780800b8d1aa0548126a2c4b0002601a56c00480800125080018d1fac8d035248a830009c028668000e080294701adbc8036125230004c030828002c08041ef000ac0802e01fcbc001406f8cc003c0800b47014a2c8030,
  0x53e308015e299264002a0800065295d38801c08420070000908014100001f8f78d880040801e7106f000803c239fb8002a08004ff04e36c806c080a59d00462c800808001e702722c80040801db3001d7c803814e22c002808001bb041b2c80020800737060c8080060805975000584806a0800b155cfd6080c208319f1000434802a0882e800e8081994b00166880660806f3d01b02480b40805789008f94800e08013d90c86f8803c08190c1000fb080a60800377bf0034802c0827140016080017593ada080840802903000b5880d42867b0015c0800305036b1880c0080006d08003c7030b9900402b35780282632874023a08001a5009d80802008000a7031640804808003a9084310804e080c51b0052cc800a08000f1168600803c4577b80038082ebdd000188804c08010f3193c8080b4080955f0002e8809221e6fc0012902bf0003408009f5001f6880305b4dd8025a081518d000adc80d20acfd0006c01c4c8001e,
  0xa837940022029aa8006622c92c005008009ef32671c801e599f30000608027af001e648016a77a980048080045d0469c88026086924000c259fac003008002c508003290103f5006608139b500134880d20800edb0034c480040e95bc001a08038c9000b08801e1a0a14003ad12bd800a8bb0e18045604a40c0020660adc0010080019901a40c80b60804f2d00a5a0806408023dd02c17881920800cf700b19c815e040078006608000350800043086cfd00104d6f3400da12d358000a0b30040032080040f003e2080362c867c0030081497b0027748030028cb40004362ae4004808031b100057c801a080db8000c098655d000010801008000610d3e30802008004a90064f0804062fa9000560869a1500008c812608002b3014e78803cccba80040034ba8000201fff4000040804801014388802c08000b50205a080a20801ca30008d48292,
  0x80038b0251e880201cca98002a0369bc00640710dc003279977800360b95e3300000480224d9b980032080017b1b0e14808a0800125161f208058080059500f0308068087ae7500002080c008004ffa3a92080fa080030108b2fc818c0723e4021e01a278029e5c409c00da08003f508006410046790078080a4690019288036080044f006d84801e086582b000070800a05a59400240800833017bec80a2080a0fd000f9080740804cfd0324b8804205d40c001008774400de08bb21700004880060803457002f048002091fa730000288030081a5f7000a58802208027c503c954801a080011501ee80802815e850002008075b500ce9080ea0c4c94001008004cf007bfc822e08000fb1001a0803e044fd400162466180026080020b0a4b3c816009336c00b411c52c0228080a7150001ec80f608001010360d8800e08140930006d48072080a32100431880c4046740004484bde8007e,
  0x394380110028b0803d80841b9100006883b25119740044762acc0046080006b0800125027e41001e080040fa603bc803c19bad40006080109d539a00805c23070800223b34b400182813ac007a08030e5000e60802a08044450195d48034097a36500000c801a02d230000a086324d00003c805001ddbc00180362840028080089b005544800808088670004cc80060805cd701d720803408026590cac3880b40800623276e10800809734000220800b6f15d734800601c9b00006140754001208021fb06b040800801aef00084080092b005c38807e01d97400be080035f01b270800c08033a1004d58835a08008590072fc807208013d503a80083a202c55c007a0822643000ec8811208000c5080015139de85001e095b461000018804a1330fc0024081e58900032c802e1b2fd000062157b40032080042dc30dc0807808002ef00c0d080300800a850c9f70802a08d874000a,
  0x80037303679c80060806b2700cfc8800a080076d22290c805401f1340066384e4003c60801d7d00551481740808df500059481e6080009d0800161017b81004845e6100044025b3800780801183058d08807c080009718618080500802bf90071e0801c0802011004218803e034394002a08139910003688030081f2950000b880ca3b3a3c001e022b480008080406d0007488012033d4c003c0adb9c0094080a457001fd4803e0a7b4802ec08472c1000180811a0800a930049d4802c080201b000934802e08012790039a880fcdde02000f20c308c1000004803c1a18bc00060304a8003607997c015a08000d31d28d88126083dea100024c80440801a03007cfc802e3161e80054086d5f70000c0800205ffd4003619729000600ab4100010080bea90002d08008bc31e0001826819000342ac5b800540800d030016e0800e6ae554003a0805bb101a1308084,
  0x80fa970002f48006026ee00096487d3400ba08022db07d28080500855a83000320813e080649300f6c4801e0800599011d08800a320f7c009c3e601c007805e5cc004208005958fb128802604139c0036080026b09eab0801008000e9019bf0803c08009851fff0880cc0800191064f8080260801345000c44802208033f100dd10801a0800a1304c2ac80be66b340002602161404f8080457f02b78c8046d43028007808000f108001b7018ee900362158bc001472ffdc009408001cfd8f06c807808003970243b4801e0800d13003720800c0804e79000768801e0801d690162b480380bdbb400220802a6b00e208802408015b50020d0805001d8d0001604d2440014056adc001008004a3004e9c806e08c609500002080f608006d338bbc48010032c94000c080033b00e64c804e0802a89000960802008003470086e0810e047f6c000a080095903dfb0802608ccbc00280886ec900003c8020,
  0x80b0ed0002bc82561de9b000185a894000140800167088d48802e08003d70283bc802c0419bc000a08001f7546f908038080025f0093e0802a0800dff009434803408818ed00002480500e8c6400acc26b8c00b0a697bc003408032ed00212480560804d8d013f488018da96f800a6080bf7b002cdc818008008330e11ec80780d9adc00420805b3d02bfc88036080481302334c8092c23f38009c32608001e42d33d8025a29a464000408043a50052d4804a01b38800040f0720006c08048a101fc98806608027e3001d1c80020800de51b3e48809a08006ad002964803e0802ba5014668800c65a7100066a220a4001e097d6800889631380068080913d000d88806c08039cd0004d08076080004f38ca84816a98bf100030d98410000408004690087d88068020ea80078080032b012a2882e80327c8002e080263f000bc4800e01cd00006a,
  0x80c455000a0480780b96e9500000480060800ed10152e0802e02a39c0038080002508001f709068d009a080005908006ad05a1210152a8f31c0048057e1400964dd74001488a2c70044c094a7800700ae0780006082140100021c8032080244d01a978803408012af001b6080920849667000124801008017f519faf48060081e3ad0000b4804e75dd40000e0223c4004803d15c009c53fb4c001c08006d30029ac8020080086901a3ec801c7fb03c002a0800c7700c648804e080493700048c81040813bc100046480882e7844006012143400121b09c000020a62d4001216d338005a335fb4003411466c008468322c0132080295d096ed0802c0800fe927309883dc08017a5008e80809804649000300817591002350803c080028d621f88805a0804799004b8c803a1000025a5e9d080420a1bd4000807e5b4001c4ea3a40084080035500dca48170,
  0x8009ad002404808208004a907ecc082a2080085f03781c85a0080026500cd948042080033b004538801c0800aa9130200805a0407dc002cc9fd54000a3be56000500800e3b0281c080160802ccb019c74801a082385d0000a080646f3df8000e280eac0010080f121001af4800c08016db0019ec801e08000fb080044f01d0e9002608006d31b7d6c803609a5d00012083fec002e0341d0000c08001d31082b8802013a458008203462c00a806192c003e0800be1002888806408013690217e0805008017230119c0862208009a3772ee4815c08003e513734c800c08002b308003d100f96d009e055e1000720493ac003608006a10084e0800c10af18003a021ec40024080016701305c80120801e4d0026b880020811bfd000ac480040800c0b00432c800e34ae00004ccc08b8006008b954900004880125054940080080047f01f144801e141748005e080d1b10006e4801a35112800de,
  0x100011b3935f88028172c980030080089b0083b8814c08008a503b5d082740cb95800c2080795d000b24802e08025cd0f08e880a8058e1800b408029210047d0803208581c003404da6c0158025a84001e0382a8000608001610153ec800c10bd84003408001b108006830097150012085e180024081d36b0000c080060867cbd0000248036080013309c64881a60801f9d06d2f480120b0dc5b00000880b401de90014a19d1f4001008009f700c48c81bc0802383006b7c83067ef768007e41de0400eac3d068001408008ad57e0c0803a080e29d00585c80a8050ebc009208012c101aed88022080013713c4f4802038309c0030bd88840004028404001a0370e8007c08011a710ddc080200801cc9007f00809c08003590be9d8804ea71f8c0006452aa0009c0827a270000c880180800a6758f0a8803a080326f0006b48030cdef9c00304597740020,
  0x1a3eb0005649412c0016080184d02cf88800e029ffc001cc9aa64001205136000361a838c00149ba4b40022190338004808013810136c880142dded000181b2d20003a9c7a1c0060080005308000fb0b862d00060801e2b0329a08008080491f00ef50802801b00000060239dc0036080023900a6f8806008024d904c008809204ca8c019e0801a0300f68882a0b0a0b800723ca70c004002240400660b85d8003008c68f5000018806608017bf07fd6481200eae7c00240800a7f00239480b4083850700057c81dc0800c61007d148064080a6cf000d5c80480800b2939930c8050080025729ce0c8016080023b05b80080e0080232f0388408022080060d01025480024ba288001c080044901fbc08006080315d001bfc80420800233117270801a0801867003d54805a08c2cc9000028801e1acc1400fa080006102c538807a080077300af5482646821fc0012,
  0x800d3d00abe480200809ac300d6b4801e0b35d0003c04c6e8004e08c7ae300001c804208002b3d7cb18808e080260b00065480c82f4f04004e08024cb0009d0805a0888541000044807e51ca400094080a39f001f0880200e91e800723b5364007e077d2800600800a49096de8823e087e7c0056717f50002808008f5004ec080c23b00a400361bcdf0009a819f3c0006030ab0003232ddfc001e0800b7b18b3b08142035bec01ec01c71c0048075cb4004210c9800054080050b0f7ae880780800f471b8bf881340832297000080800a04af64002a04ce48002c0800e9b03364080340800047032a788020808fe80060aec668009608000df04a95480a20803c650499a88126080042709cb0c801c3aa154008a08000430627f0805c081fab7000308808a080064d10cc64821008011c500160c842605a5780016080016701623c801e,
  0x22b544000a0801c99000b28801a080011b4c7644802e08009ad0053e8801e080004f08001b1385b6d002c08009054d764c80c43326c4013e2794500128080017b08002230c9aa1030008009e301852080fc01fca800283e04a800300940f8007e08001150800313024fe50036080051199a29080ec0a4292d00000880343e0490004a8dc6a400e4084fdc00246f4f24005483df5c002e3d4e9800502c10b800480801997003868800a08000c70f44ac802a08006d3008b508002080002b0fbf748010036c54000c08003fd3d4de4806e08074fb00021880103778980014080006d080025903e6b1009a080055700ab0c802008e80401120819c2d0005888192b08d9403baba0e40021c6135d801801f75380072080020b00bd3c8014ad68c400300800f29038e64803c0801d4b00303480040800de50051fc8026080061f096b50803011cfb0001208065ff00ccac800c070f6c0034,
  0x1fb03c0056080026907bba88012080098902b9cc80b40800c9100842c80240800d2d0036a48004080042d01b654809cc0057c002a05a0000054080180700da28800808002ab0366b880660ef71c002e18000130be6e080300800859bc9ac080380801a3f017b70803011f270002401aa8800460845b3900027c80cc080269f004a64802608266210003e8807831e0e800769a788c004208024bb002b0882ca0841be10000cc839e0800355008b588030080034708005030096e9005a02997400120800a8b0340d0809a1957a4003c0d325400240806e93009bdc803017efec00321e2d9800600815695000718801e08e733500001c806c080044500425c80060800aab050c78808808005bf5016d8805415df80004a080266f003bfc801e0a22b450000108024080024b08008f5007749002a080015100ae4c8048080092f074b2480580804df9001d4c801808003730043ec806080154c004e08000df02c0e8802a17a3cc0044,
  0xc130f9000004801808015c5000e8c800c08047a5001ed480ba11a008003404a9a00014384728004236184c00220a3a10018208cfa406060528a0000a080074facedec80480800821006fe48006034e30000e01b8d4001c372bac001208005fb02a588803c01fd40001808002c50d4e508002080a22f00027480760801d090011a080ce080a3fd00587c806008017bf003574810e287018000408feb63000060800c0807a15000f788044080018500f7008040080006d568f8080148ea6080034082f975000450801a080013301fb94801c0511a40066126b280054080089b0aa610806801c9c000880801d21048bd0801ecd721400540bcb4400c0792e9400e008040a9001a5c808801d0c40324153dec015e0802e01014b5882083877680014378f4000120ef55400460811fb3001b90804408003ad006478802208001df3901bc8018,
  0x802f510055a08030083ce4b00004081321ad904025c08013ff0085ec80860859c7500024883c008601f1000058803a0801c13031d1c803c0800a7f00c9548066034560004208003b9a1fe2c80ce3164c00012080014b028214802e08000952205c0800c0801147000d9880620835a650003dc801008004c10061748036080341300c13880aa1b44a4002a08001910401f080304d7d7000820985ec002404cf14009206ed2000225edd6c00a808000f1080059501478500740802d61002b0482200804be3004b9c81c8b39d6c006e5c13e80106081f9f700182482c4080061100381c804817d39c001e0800e4b003d68801814c1a8008a080038f01d604801e08002bd5bd388802008000bf01d78880600801ad703aef880a20802b4b01b77c80101022f4001a08011631c45c0801808b2a030000b08004080546100ab78808008000c1033ab8803008039dd00fe7880180801df9001538805a0820a3b000bd4804e032ed80012,
  0x8ce1a700004480062231980076080069d1e5184801408047b10006ec800c087c0bb00008c800c080cc23006d6480a813310c01b00801fa506248c82b808001f302bea483064a2f4800062d65e4001e041da001323018f4001c048ec400120801223141ae0804a28ebe4002208031090169f880540800c2f032a6080a2081eb7d0004d480120801a8702827880020801f51002bcc804094164c00243976bc0096080074f004980801e0800b03004d64807208000c153d66080ae0809cbb00240c80b60800b57436d98800a0808df7000d14806e08031ed080b28801e29843c0018080763f014594817e143ac0004abbdd1c00ba08068570021e880042489d0004208001cf08002f900819d000e0807d1d01141080b8532260002a08000a708001f70d3285004a080028121959880400803f0d00049880380807e2b0018b8800a080188500947480540800853a05d14801e0800641111510803611b7340014080050b0f13e4804e,
  0x806155000540803624e96401c80c0ce402e20800b6f736f80844481caf8001a03cbcc002808001c93659ac800e079a080010080002508004eb1aa5b900aa0d66dc000a080011b0d1010802c08091bd00ec7880107b9828002c081768900020080061f093c00120801df5026330803c0804b1301e4a8800c0800ae7007e4080180800233c54cb0812a10debc003827e894000a0802ff90012788048027948000e0801541002204800a0811677002cb8803c080021d00e700807e0d913400660d7e98007a0895ac50000c480960a838800ae0fc0dc007202e7a80256080258100120c83fe0800c9d0027d0805225c91400380801273017da480760800293107850803e080f91d000bcc804641e8a800a805cdd8002a08050ed00030c8048080ed3d000684805a01f74000262e3574001e08b3f69000028800490cff00060080035f53c910804808003e5004320803e,
  0x80187d00f5b480820800419028e60815c081a5690001f880b440c200003c5a9918005008275f30002388016080119b001b6c80140801a87003b7480220adb500006080035526d66c804e05f74800140801f91001480800a3ded2c00420801273003e28803605b3d4002c080113901c3ac803a08001f7080026b00e7910078080a12f0003c0800808014a1000b3080242b0418001208003e50085dc8048080085d00223480ea0228e0057c0c423802e008fad800067fba44001817afb4002411256c0014087864d0000f48096080a757005cb0801c1686a8001408011ef01e1d0803011df50003a080cd5b001794801e08001c90ddfa080020801a7d0030348004098e44006008031210886bc800808001b70189c480402ee174001432ea3c00060800eb1013030800c0814a1d0022d880368d05140004057294001e09d50df000018800c05d930000c037098000c,
  0x80057700504c80200801529003e5c805e08a9ed30000488096048474003e080352d002da0803a08029ed0017c480960800f43001ec0826c446668007e08006476291bc804c06f504003c16083c00540800eb91ab4c4806e080202904ee6881f00ed55802e4bf2930007008300e500075080080d0fc0002a0406cc0058080079f00623480020803b890010488064081cb710009f080120800067090a7480126e8b78002a080080f01433480360802d610005b8803018e418009208942110000748046024138000e0800ddb28aac480460806c19000ab0805a074f94002a080009794d8c88008080249b0014f8801001ffc800860b646400d2080166d002398808a2042fc00360f30880046080035b0174548008451d24002e0800647057090801a484bdc00f043104401784ee6ac005486b5240338080e4cd001ed48006080496303e4c8803a045abc0008,
  0x11be3400a2035d680030080157d001a4884000e95c800b65625dc000608003d70eba50802a0c81c85000004804208068ff005948805a0800dd50a0d6c8024078bfc00280802b7b0046ec8006cffa80001e0240cc0012117de0004a0800281098714815c130394019e08467870002c8801cca4820006202b91c002801ee4c001808009ad01457480420800955071fe880660802a25000cfc800608007ed0795c0804808008dd06897080b40801241000ca88044080019108001e701b2c100100801609074b2080c6bd0054023608020510017a880ca0802113022e84801e2bb858000288df8c0082085bca300003080320a1e5400300e4aac0016080395b006660807e2c9bbc006e0801e3d00717881ba080076d0194c482d20803e63001030802e0a84a4001a0805e0d00aca0809c080031d006608800c08035d5001990802a080577700e5fc800408001bb14007c80060802267005a488012,
  0x80134909e45c809608008dd00218881447ac35000a60883ab900002480ba080004308003cb060631005020fcb0038808001cd080040700bbe1004409fb98001208002e3153c2c804e15b638001816c8280010080062b128d188048d40328000208016c3022cb48034081641b00216c801208002c500826880f252205c00d2082952b00026081680800581004730803a0800d1f0061148026080018d08001fd0122f1000a0bff7c006803da84001208001070512c8800a4a8df40048094074004e080080f010b78812c2f0430026a51dca40194080cbc300098c8006080136d0025a8808208000a734a90480ea0803f7d0049b0809c37f0c800020801393000bec802e02692800060800fef000edc80261ec4a0007863dab00058081d0930003c0805a8dab6c00142710dc000c0801da7006adc800a028c6800a201c1ac006c08012fd03d4c48020080a3db0071cc8088080010118b49c8080,
  0x8006bb0023f8804c087df6500003080480800ad901be40804a0813fbd001a14804e09fe4db000010801008004e18013908006c383c40038080812f0001f4807c473c9400a808003fd005ebc80c63200a000140800287384848801e025904000c085622d000044801e48d7c80042080566b00445480886eef5c0042ca2ab0000e080ba41000f9480880801edd0034bc81f808003fb04065c80d8080121f24d43481080814c8100183c80a80800359012dec82cc08042e300124c80361961600048030a30001c080264b0010f8801a08030bf00241480540816ceb000184809c059a2c006a4f3590005a0806e9500d434800e08015110086e0802410ac18003c02d0e00054080ca7f000aa8803c02d5c000246bcdb8007e0800cb30c612480ee080132d06786081ce1665fc0026080042d016bb880160800de701719c800c082f441000144801a080017b055340800c080023b00a8e880640800257030660800e,
  0x535d04004a0807de900036881c80800bb73f3fb882980243a8025408023f300a82081ae04185c00260832f1b000178801e2b669c009c5494340010c096e40008089a6c900002c800407200c002a08017e907c3c88072058074000c0800083079eb4803e08505f9000100800a11e35c003808010f1557a348010088cb1f0000e48026080009708001752f4f510082148efc005635086000d823ce3000f6030e6c00c0080012522cdbc80520451200006080601100198c801864faf40086082395d0000f8805a0800c891cfedc80d2080016109af00801039516000ec04c4c800e4a10bc000c006d24000be08002b3586614801208097390007e0803645aeb4005a0801e2f044100802630d2d400707e993c0066080065b04e34880ec0805f650191908160080015d019bf080927dea5400ac080dd690001a4807a080c133001f0080e29707c4022a,
  0x8001b7b34bc4806208004437702d8800c085f1f500005080520c8664003c080296900a1c480420800d1f00ebb0800e08002f908006f1007ff5002e0c4d58004a08001910440e4804e67b4e800280802fab005b6880121775ac0056372598001e591b84003a0876a59000198802408004ff80e5908090081482b000210802604548400180800251042c2c80728f67d000a202c9d400840800c1100307c802e3d2fd8002008010e70227688082080048101368c8110ce83dc05140830b3b00005481460748d000cc035ab80012028a14001c62682c0054080089fae732c801203c0f0004e0835cbf00024c801e08cb38002a0800be9013b3c8048080059fd5a59c801a08062830012e08024080357b002d08802e08003f50fe31c801408003290062d4805808307d5000084803208001b1633b80801e0816a410001248078a64e5400dc08cf19100002480060c5bb000261b91c40094,
  0x44d98c000c0804c61002b9c80420803bd100e228800a22b77400180fe49c008419a82c005608146a1000140802a0cb7f40012080148d03e5a8802208a0f7f000024804a038cf0004608000e508005650136ed004208002650077a0806e080dcf900388c802e7269d8019e0800a93d52a0c834e332610021e1d8e74002892763c00560804dfb000a48802a0d50ac01a8080015d0188f4804202d870000c080730300259880380801e4f0272a880060800ce5002a34803601d350003c083953b0000688006097f64001c08076550013148014139b2c000aad7d08012c0896a0002601e01400641f3254002608000fb014740804608000df01356c8014029ee400420ab9e8003c083b10b000650800a080042713be3480e03449ec00cc05b03c02e01a0d3c04a602b16800100772c8002662b16c0058080b0fb004a4c8078,
  0x60654004a678ed8002a0325840022cff000002aab9d5c003203b1c8003c6efd7000ac0800d81815a7880300ae678004e080380500807c805c078bcc014e08133690003d8800e080ded7001a9c80d2080a5fb00053881aa080006502e09485880623cc000a080cfcd000690800e070e8c000408007130212c4802a8b3968001408011a10061308022080051b0c12cc800e08002870d9190800a0800773609c9c804a06341800526bee6c001e080125f10912880180802419034c08800e0800fef1f8724800c080ac5b00039480040801f85076f748038080006108002bd0a178d001208d14710000588088021c1801b2280abc0076025e1800fc11cdf000060800fa3008ab48006081319900091880240854a4b0000f0805c08002c51a1ed88336088ffc30000948366080024b035cc0800a08000970800239027d8d00360802a8b000e40800c08006fb019668801e4d46e4002a08011390103988062,
  0x8012471637a080240804bcb0026e88030080233300fc488002082298100008c80ac0800b7b048edc80065890b000140844a41000338806a0237b400300803a63000684810a0d4560002ebb91ac024808006bb00b04482bc6b604c02120380a800f4416df00026082f1310002e480c601ab28001e4bae440036026c3000160707ac000608010b101f5188086080199300a714800451c1bc004208063d900a0e0802c106bb8005202484c0014080158f011f4480160801d69003c90800c0c7cf80038080002f08b9e880182f98a80030b21e180058080006b0371b88078082f551000258839008004d506a6c884e2080038f0d54b480886b840400aa67f91000460801f5100101480140365cc000c5a87dc0052271b600032081fba70009ac801203ca28002808100b5001248801402f260000a080821f00f47480260f22c0000a,
  0x80013308001bb01984900680800b11007f2880222347d40056084068002852a0b80042a370dc01380810b6100051c82240cb62400ea080094f058e38803608010e7002eb4802a0805c05000578803a38f994000c0804c730004ec80200fa124003a080109d091fc8800808077050003b88028080352d02f8f88048080609d00034880e008018670b5e08804c3296a000c00890a55000120800208000e5046c6480420b27c800460808bdb0001a4801e5455b0006e100001334d17c8064080048b08e9a48066080038f005a60803e198cd4003a09c990001405a368001ca322d000ae080415900642c80cc08052eb01365c82d2d35ce803f6082e2f100061c804c075594003602704800260800233331c548034097393500000c808c0818d31001fdc801c0824feb0004a48098080023b0149fc80361e1a48004c02c4f000300806f9b001ad080020896d910000bc80040268740042,
  0x81c2c0018080259f01ccc48024080025f06cfd480a808001bb52908480787c96f4005249aef8003e02e97c03041dd6cc003208013ed00f340803005806000580800685002a3080e6080fad90021ac842c0807151008284801608008050bbda08026080082112adbc808808045af014e44801408004fd018f2c80280808acd001fbc802c0502c4006a0801241112860801ac93164003404a61c003c080975d003414803e3a8b50005808416830002a0800637704c002408422710000fc802c058a2c01ec57628c0096080092f0032508052080625f0031d4802408019fd005664802a0a5690000c080266f0007c880321a270c002e1f29180056080146b0011b4801008014331d33dc804e38a5d0003e0800115011d148166085968000608001fd4be09480ea0800a6352bfa88132025e0c030208558eb0000e0802e080031d6b448c800808013c301aecc800c08006550ada34800a,
  0x80660100e03080064056ec00760832359000408802a08034bb0039cc809c087e6b900003c80720801499015c788006080009d087b7c8062020e28002808043ed0267a8808408008e1025620800e080028d0397cc8022080314b048fc081400262c000700800007080010d307321006604a1cc0008686c44001c080042d0fd794802c614204002a2481e0000a0800f4739c48c8026d74ac000a8080007f08001cf245631004672eafc003c080bcd10008ac804e55c41003fc0820683000768800c5742c00228069ed00012081e661000384801401eab40012085880000c0800ed1003db880a008055fd007f08800808e088005409ec19100001080e808000df01fce081800871ab3000120802a08dae1f00003c805a08011450060188002086095b00025c802a0860b8d00004080763bef8c00500802aeb00ba44805a044800008201acc40038080052f198bb4802a0804c8d0125488046080ade70019148014,
  0x4b0a80000606d374000e5cca0800240957a770000108004080026b080059900f4c9007a08010f104fcdc801c0802275000c0c821e08098c3001ee08054c84428000401bdb0002a08008c30038ac802408004453df89c81040800b7b0b29e480640800283012c3c818858337c0138081ecdd0009dc804e08004a948a70880101844b8003c03a350000c08061c90046c8801208024290015b4809009290400260801139085688808a0f4f8401ce5da4f8008a080009504147c80106333cc008a080050905ba70820008003f10073d0807e082d4130000dc803a43c2c000c80804e3700955080100801cf30482708006484dc400b608000a752dd28801c0806511002b20800212413c0082080062300fd6880960800f433a7afc80d808057d1012234803608001390120f080125f1b94008a0f2a1800b008010250028a88024080c41f00073083b80dd4c000206dd180004237e6dc02a6,
  0x4ce1c0010080035f66adc4805a0216a8003e1b9f2c007809559c019c3f5eec0032080015b07de3080160804739014db480060807f3d00304880e60815a4300332c80040468b400324c3de000940732d8003e0809ef9006efc8024be0b2c0102081a55b000c10801636540c005a0800d85034530803c0801877142968818808032e900a83881540881a0024008014e703d020801a0803d1b002bc4802201e738002c5f67d00064080221b0043988030d7af78006c0800b890102f0819206ed0c009002cb74000e0810639000430802a0859bab0000648090b0ef4c0018080512502f5fc807808238e500131c8066082312300023080fc04301801360802add0bc6ac801a03f2d80046080083f00c7d480c8080028307f534800a066948005408040910012608098095b7b300001080040710b800aa08000bf080044904c31d0108080160f00598c822c080103902a2948036,
  0x8000130f4b0c80080e6f6c002a0800f7f13c82080280805e75000d5080860820315000a6c802a027b50000c173848004c08089c300bac0800c250e1800ae080266500333c801a080c6cd008638809408078d9000990805c08007db001e2881f2080032b02e6548046080076109f6d8803e01b56c002811ad8c00082c8714004c08000e5030c0c8026023188012a0ab05402580913d401440812ea5003b34803008004a9012c0c802a1c8858000824f178003468bfb001bc08000b5046db880140804603003eb080486e09600072125fbc01001e756c01920809f370049f880208c1f08001803e0c8004c903ff00044080035f04b448801608000b5b5671c801454b56c00400835e5500014480061f5ee8002c0834d1b000470800c043a0800180800623053cf8807e080115f009ca481740800053080013d06c315038a03341000540805e21000958801e,
  0x80177b0259c88090035e6800500806367010a38802211d7a40042082c4190000c080320802b6f0674cc8054087f94900004c801208016eb003f708018080f1e70024a08078080b82d00101080a008009f573ba5081769f70c400967049d8005288babc004a08019810011e0825608000a70f0bdc806e08004930501e8802e11ebfc005008013ed0015748036080063d0f66b0803a080003d03f00c80aa08001bb0800295083519000a55aba4004e0800859002598801e0808edb00129c8110080aa3900017c8040bbe6540062167908012408023c501abb08008081fdb3000080801c080a3db0046c8808cb4aff0009409185850000188086026d5c0048080842500799c80c408008cb523dac80e02a103c01b41832c4004808010e70024e48006080033728662080480800a63c8073080302f9a300458080014b02a0808004a35df8000e080732b001024805e08010f3000de080f008001df014ac080bc453d280022,
  0x5955ec004808bd9c004e0801cf30008988004080046302046080440818efb0003b8804c08021f1008b80860808004a31046b08012080023b05c51c803408132b5003bf48002246fe000040800e59536298800c09f24000d208003df00e40c803c0800e8f00d41c80628844e0000c029f680046089574d00003c804a08004fd009c2880185cd3b8002e097adff00000c806808012df0859c480d82b291c005e08143c90002a0802008000ad0722e080360847f8900004c80940803ae500123c80081147fc00486c293c000606f9200040080380b01a3a08012035a840012080061f05e60880500805b79000778801698b85400322b3ce800040800fd30070208060080997d007620802012f8200088080125f06ae30803cd0abf800c00e995801b808024d900c7d880820833b630003848276cc2a1801d0084cc910000588136080006105439c805a08008e13c640880380800d3f0327088040,
  0x87f7f90000608078080a897000270806e0804eaf0005748028476e140302081e9770001c0813264a7ac0054082a34700007c8078081a8a30003dc80301b029c004e0801949009f2880fa08000a3040c14800e08004630feff881d4081260d00041080040800ce3086688801408344710002e080b2080095500645c806008002410f314480ba067a280060081e671000078801e080f79f000294801e01fd10006e080046900337c803a14a84000063333540012080179b08f5b0808a08072a300396c80f8080f2bd0001b480be8e7c10005c11d2a800a0080026566c67882783ef4e80016081415b000ccc803608014b701d25080860818e630010ac80880823d0d0002ac801a08000490800133084041004c080c27d0029b8800e0803229000694801c05ce4400380808acb0059a48100081a9c9000b94802c07157c00d60832b6900006081c8700dd0000e08004b109041c800a0319e000124f392c0002093ef80012,
  0x8371f500011c806c12fd64004608107c30016508014081400b000bf8815621ae1400460800199c1c950817a080eb090001bc8084bb986c017a28dc40002436c7f80014053a10000a08001f7d3bb4c802c0c21c4002490f08c0054080043fb5a8f4801e08026ad01fa38805a04a6d400b408222d300013c806603ef50002209354c0086acdf80012c080501b000458818c0801faf0bd910822c08007b5241d88800608009f58c4a7480082a8f7400160801ad70019508030021bd0002a08aa9590000b480441f77d400ea1ba1e00042080357b003404802808f093b000054806002edac01200801393183ec4802a0802fdd0342a8800e09dbc400403e8c2c00381631b400d6352f800048a5a17000ae2f420400d402a01c001c08030ef02f5a4800201a3b0002a089264d00005c809c080103f00167c801008030fb00c57c8012,
  0x27b1000860803d0302522c8054080bc6f00383c8012a1411800b208000e51a3b44801e080004308000ad06c3d9002a08001cd1483a4802a080013300fab0800c0805bd5003768806208011d13c8bf482260800a3939a33882b205fe2c005c698c540028081340500015c805a041508008c098c02b000010811e08019a900533480e4b09184000608002e7d4712080440811ccf0026c880240580d0000608289af00020c806a09fab0000208189bf000efc80120275d8003a7129a400243d85ac00ba0802b6f0174a880085a93e802940240a0000633628c017a08b88bb00002080160804e2b02061c827208002dd01dc908174080a5610089d880420835a7300013480043ebc5c0056725f90005208005150bc8a480503dfff401480806539004044802a0876180012080013305acfc80740802d61006334803a0800aab9e65c881740800b1100f4e0812608044bd00450c80845a41dc002c,
  0x853161000034801e4191380042d0bcdc001e4435e8004e080be7500511481540802303009f84810a082af970005c081ce3838e400900807f790161ec82d01770c401da080540d000fb08048035b6000040260b8001808691af00004880b008004810129c8807e488dac0028080026b9983c480140545ec00460800059080006d05b2490032026084005e080f2a70001f880540804c01000540802a08846400021040380010080016f44d91880060801f1b0015b4806c0981ffd00000c80422aa3e00024d074a800060801163004bb480260335c00004100004914e0f8806005e9f800d8080025f08004cf0083590086034ffc005a080118d0010788022080c03b000a5c82d208c460f00002080a6080867500d7648084080f115004a1c83f807d81c007813432400364e208000a808001b10093d0800402b1b8000608051e300102c80080dd68c00042bc2fc002a,
  0x2a8444001c03f114003008000430c2fc4805008075a700dfac80360800df30010c0806a08026ad00cabc800e080035900e0508022080177b012b6480140802c87000c4c809608005ad008df880ca080022d080029305213501da08046790324f08342081116d00282c8024084939d0000e4834e7d14c800140832a95000820801808009ad061970803603c64400221f2300003804e0b0001603e01c00020837bf10000e0805a080160900ea7c800608005d547daa0802e01b6e4001e04eaf8010808003d7699a68800e080f17b0032d4800c0802987014e94808207e6c0001408292e100038880060a210c0096024fe0000c080283d0079a8803093abe8001808021c70027f880060807b710152d480a2662b58008e080954b01097480066a37400012081fcd50001d4800208029c300624880286577c8001208008ef00b0dc8014080094900cfa4804240f5f8005e022044000e29dda00006,
  0x2839bc0012044e50001e09ac54500000c801a024800007e5f1e1401682073bc0048081367900013480600820ce1000074810e25f1c800ba01e094004e617cf8002e03b8ec000c1c4db400a21b8700001208008e103d374802c0c75140004081efe500042c80a47ac79400823affb0003008003a90177f0804e0801c4f00222c812287b51001aec9f4ec004a081fc19000100803a0e0a2400a20800a9700c078802abf9e2c00c80b817f700000480e208f52000b617b9cc000a080047f0133208092080fbb10002fc80d8080686900050c800462cc4c002a08001cd018ab080a8044d60000e53c2fc00520800097d68ae0803802c6f000040985b99000018808608494f50000a48040390f0c02640800551006a1480e001c33c0040080068501b6cc808008085ff002b0c81381b9314006a08016d90060308056,
  0x809cd9008a04806a10ab8000de1befc401ac02b96c0012c8cb7800cc3818b0009408299ad000078802c04013000042933b800320802c2f002c6c800601eb48006a08005ab15adc4806c0800fa706c57c803e07201000340800dc90014b88060084b3490000a88092081e0070003bc809a080068500c750807808045530007e08002025cc4003409892b1000024806008001f303144c805469a29c005c080079d029ef4807c08028bb0ae86481dc0801f7502b14480c408003d107b35480180801aab1a32ec800808013433cf52480160c44d002d090cf30011c0448880018497c180024bb7720007226821c002e170b20003208835df00001c806601b2b00094053b9800fc61adf0002a08019fd0c899480020897541000038808839bd18002c0808dcb0022f08418080217d02dae0801e01d184002020884c0010080382100daac8078,
  0xda87c000408003050d133480263b5bd000586e89800050080138b000be080480802ff5007c90800c3933b800b8080006108000fb0b70a900f2029b6c006c0e506c00247f9c7c002807e15c003608aad91000018801e282e34002aa01838006824af88065e08001c927b8bc8018177da4010808003cb05a9b4804e0800aab083c708014d787c800161d93dc0030081a1cd00198c800808018b904d03c80540b8ce400061d0288000a080073705ba34803e0800503033298802a0800175227b84800626f8e8001808000e395a96880580801bef06295880d406a520001202fabc001c06f1a400560b3b773000008807c0802eb7000ae08020080094d234a6080660eabe4000a080015d08001eb0c780100bc082a5e3000d4881ba080062f449d8480140bdea7b00000482c426537c0082080077300ea608018072990003029ea70002408008f5016998801a,
  0x8088cf00a2f080840800f6b2be378803c08000dfc47d90803034fbf000360807f190011c4800808014d5066ecc803a1a232000deaf84bc00080800c730013dc80660800fd9088478800408002e348b8808062080246700c9948082080042728ac88812e2c08b404ea2b1f2800200705e8000602a314000a0bd0d8006c0800bfb9d9050803c0228480036082c2d500044480a80801835001f2c800e08002ab4fa0008010211920005495f0280008080d04b000158800608004272d38bc80420805f330076b8804e084cc5500007c80246262c4015608dab8002a06a9c40094080205f00120c800207d138001608072e300c834805a50a318004208002dd033edc80c20274600288080083338db30828808001a502eb8080c00800097537b00804661e5dc000608000b50b311880180bba88000c0800083103620801e069e04001e080bfdd0034688006080078db3accc808c,
  0x11627c0006b29358006a08873c100006c806223959000766e1324011c369d8402220800125041b1880ea08000e908002a10192f5016e084328017a0801b4f001f0c807e08007513cd388801008020e7109fc8806858cc18000402d03000b607af6c0082160bc000d20818e83001554800c080033b4ab2548056689888009c2b71a000040328680018083db9b0000d88026081b433000154803c14bf04007008010c9003c8480d20fa2600012084289900056480ae080c623000c60801a075184003a080328d022b18805408025810116d0833e0801c8d003244801203acf00028080011ba46fa0802602cf5c00460427c800380800955001df8804676fcd401400815f9b0016b4837010b114003c0804d5900ca7480601fbc9c006804643c001808029030018d480060809bbd0014a8800a0801ba7192204800e52b8d8000c0452e00058,
  0x742e58001c08014e30018f0806808d8145000040811e080025109ad6482d208002e31d97a080840804307000568801221c7e4002a0910f45000020802a08009a900647c804e64e110004216a07400165328c0002a22edbc00c608005d10358e0800e1a79ec006c5c9294002a129db8004c0811975002d00803e0219740046312a0800205a10780030080071f0027c88028080103f003be8801e087bc53000084800808005f301d90c80ee08000c108007c9014d61003808000e308002870d69f1018407c938002a08098fb0100748128080404300602c807208067df01076080760b7a2c008c0ed61c0118530634006e08011fb0431908084080017b048ef881c6080565d001e6c80aa081607f000cc8802208009051aafb48084026484007808005c90069e4801810c3ec00380af6c4000a0d19580038080096b00db3880e40800fd3047e4080160806e9f0004ec800c08024d700d8848014,
  0x80078d0043148012081f4ad0014d0807e02639400020800eb916247080c00337d0006608026d50ac2948022292aa000960705840006080715f000318800e081596b002a5c8016188b2000c80731900066a0a5fc01987b3644002a077d40001c8f4be800122d8fc40036023058002408009a92b353080de08001a501244480120800f074d961080b6b94fc40028080003bd10a2480300803acd002c64807a3163c000fad368b4005a02956804629b2b6c000c080058f05db04804258f098000e080024106e614805408074410002148028076b0c000e0800d0f0213388048080f4130002d880040800515099330805416bcd800080e14d800541467b0001c100001f08000d3223c0901040800133080013d0972d1006c080570b014668802a03206c001e01ece800840801a11005fe0802409cba8002a023684004e08022b700e99880f0,
  0x8e64c700004880320800af1012a6480ae0b469ff000008803a2b3dc40018080098957cc3c834e5e9908004e0800137029fac800608015b505ea708014096f88004c0202b0005c0800d1f0016d880840eb3f002161c24cc034c08018c10d941c805008031c702417c8012023758003408299170000c0803e031eec002e080008362f4a8800808001f308002dd00a479000615eb6c001c054fcc0012d33dd00008080035505de60802a08011a11acfd48012034b280006cc0214001e08d76b7000020801e0997cc0076041928008a08586db00003c801e100016f0b3bc8800c119f70007a2cbda4019608004b125e9f0803c0800359039dc881ca08247f900016c80100814db30003b48038024a7c008a0648400022a5879c03c2086dfaf0000988210023fd8003c1de420001008265330000c0804215b0dc001a19f7f8003c08a8727000050805e,
  0x800c41020a7480e81cab44008c08013eb04645c801e3013f0006a0806c5f00038480f21d4508003c1866a00030080973700064082d40800d030028f8805074a8f8003a08033070162b480448fa64c001c080538300054c800208223af0008c0802a853624003a8267e80008040bf8000a0800dbd00489c80aec936180038020f9800ba080de590003c480540800bfb2f60cc800a0b785800f07270f8003c08017f50c0d80809c52d718004e0802c41000e1c835c08000ef01432c80240816da1000bec8048080010103b36c800cacb6f4018608000670dfe6881cc08008230c89a08012080d169003ffc804808011f5000e34809802fa7400a608001eb0685b0800c081a0a50001c8810a0480c400842f7a24000a08076f10074b8801402c24000d08bc9e0002c0803e1100c0888016080a53b000c54803008042290464948080a841d4000a70753800a8,
  0x2598c062012e8dc00400800af117619c8060085a47f00003c800c0801357032844803208cd0d900004080120a855c000c0dc28c0012082c3d10008208018094b5000400808d5f000390803c08017cb00220880320804bf7001bdc801608004551a3ad8800e52b31c004e080164f00179080460801ae302b5b480f2080023303fc808088080cc1d0002d0801808004090213c0806e080184900667c8036c560c8000c0833cc10000a08018080248500835080fa45bb8c01260eb1d0034e080b1bf00885c802401c23c000e05d9b0001c02146800020801db30008ec80420712f0006c26916800f4020d9001640800d8d00aef8801608c58c001444474c00220f26d0004e7a1abc008408004d5004284801a0ef7680028095358003c08000f101491080200802653000e30800c42f8c800420804bbb0019b480c609eee80082080263b008bd48248,
  0xa030b4002e080ca01000288802a0d43dc008a01c170004208002d7025eb48044080425501a494805a080512302e5508096080139f002ac4803c113b4c004e043d50001208035770015d480ea22d528011a0915d6300001c80040801d3f06bcdc801ed52160001808015c1001a1080e4080023b012b88802608131990000ec802e0803c35000c0080120530dc0038028d74016e080006b0745f0842c1b4eb8003a0804f19000c6c802a080018d02c55080441fd858013e0804fbb0008448004080009d08001b70435fd00440801c27001acc803a0717180048120a9800440820700010039ed00042080392301ac34800c034d7c000c08010e706cb34805a08006d90248e8802408181250007808144087c7800fe08010b12597cc8084080079f009b8c800a12e760006e08071f50002bc80340801a9302c79c801e082aa6f00012080020800fe900af1c804c0444e4007a080ace7000470800a,
  0x80004f6f4e2080960806b0f0017bc8130197034005a0812d55003960801a101f0c008a1113f800de0ce38c00460803f670383d08006057864009008000bf43d78480367cc69800b608454730000dc801e0802429001310800c0211a800b2080007f4b13ec801208012970d4f10803e061274003a081542b000180805c0803cf104fda88054080059f01d8a08028080a1c3006e10801a0d393c0310082bd1b00015c81441efb4c003209e9eb3000010818008006d90033b081ba080243d00db0c80ba08001010161e880181b592800120801f01000f5480800800d4f084f44800cad435c004608000b5017af0801205517c0044080078b0027a4802a08004630037f08054080055d0800577002d0900940ee9e00074080045579ab888028080018d08003b3036ac9001a080295d002704808aad27e001020802507000b2c81c008005fb03ed2481501ea4dc0078547a4c0042082154b000078805c08b466b000070801e,
  0x8c0f910000788078043f08001e0800185198cb4800e0e47d000540800115014788804608734c50000248042034ba8002c080124123f7e08010a9590000260233a4000c0806c5501575480228e0db8001a02f44c002808001e70232748054667974001a176e5800a0030cd800900800607027e58807e0808c390027fc80f6029a90007208069e3002bec80082c55bc000c7df96c003c0681f40078080cc59001594804e080657d001e2083c60c930df00000480ca30b880000e0800f7f000f44805e6d7cb8019a412cb4002e080014b353da8805605c2c4001c10c86c00b608d567d000028802a08eaa4000a0a5f60001e208eb40012080017f05fa00800e08204290000bc80a833f22c00103ba8dc007a080467f001b80807c0800935026988810e080127d07431c80860861a510001608112080d2a30012548096080181d000ed08278,
  0x800d87002394801e08003d183a138810a0845e4003a01e6f0002c08004a90800737005b890016080014b05421c80140e156c003a08009f59cb6d0800810000177ec2008012080079f01801c800c056824007008000250e2f5c8092aa48c0012c08449f90000e8808e08000d3063c548044080120d02eef480fa4db41000fe82333c008e0276a8001e02e80c03d8080a1410002dc80147354e400061beed8001c08308c3000720806215c03400be08002651fe5a0800808008c30e389080840802a5f007558803a11eecc0002041b9000a80800a61002ec08028080add1007f508036080220304361480120974a0004ad9f73c012c028bdc0058419d3c00b008032d10246c480342d30fc003c08c3ac00aa080d32b00019080a00800239c70bf0803603fc9c008008030d1000d9c8204056854002808efbdf00005480e0080857b00349c83f42142fc0006,
  0x800a39063848806c080166f0227e083e20801c4f00894c81aa080040700403881e008000fb080013717a04900080800647483ce8802e0808a790067ec80684ea6cc002405a694002811c16c002608004fd0192288006081f66d000274802408026ef001ccc802408016c30125fc8018080044962c2fc8036080001f080031d11e4310004b746f8002407ec600002d082d4005a2d5ed8002a08042e3003b5c804e080134910a1f8801808c3ffb00005880060a0474003a0919fcb000018803e02e93c0078080159701b54480640aeeac00f808071fb0004fc80be1d7e8800a4089c6e50000208118080c21100381080620805a0100067c800403363c0014080016f6636d480ba08d91ad000028802a081b02500037c8670086e0ed00003c803c0803c5b05add480141345340004080319f0021e480080800f0b0368cc802e02a5400018b4f1b000920809e0b000734801002214c0056080259d015fe080900800c9d93b7808046,
  0x801de1006cfc80500b2804001631555804ca3e60b4001008f04c005402fc64000c08011fb0031ec8044538264002a0800223080024101cc2901080809373001768802285563c00e008036310010e4800c080204700120480640800ae700879c80146d645c0022080230b0b5a5880247b5dc00014080139f00753880068e6bc4003a40b5e8000c08d90000260246ec004c080cde5000b1c802c04eb3c00b8080394101203c850c01c0dc024a246cd801f40809b8d0008c0800414b5480038080c1150003e88028080038b0135d8800204183c001c0a001400080d5c9400224822f8001a08002e308b65480160802b270071e8800205aefc001607b37800260819171000f2c801608001a504f320801e279bac001a063b5000121cb884009a08012df001848815c1829a000980800b57009d70801c080044f00c7388020,
  0x8022e500afd4800808001eb007594803408007271fa3dc804208010873666d8800608013af00960c803c03ba5400ba0808c5d0003c08014bd28d801440800425004130816ed760cc001608130270006a8800882e808002a080044300433c80520801a931b498080780800fe9003c90801e0800a632ea88c807e080052703af9880c60805e7500207c80aa02c188002e06db6c04a6193db000229e39340006025c800056840db4000a0998400066a7cd5400300800949017f348012082890001a2be46c002e0800e5900b9a0808a0bab34002c10327400640800a49002f4c80447a9a2c0022080086902d4e080240807781007878802c0850a49000040802808006fb0080d08036067c5c003c02e44c00422fc50800ce1e206c001c03fc84000201cd90003608086f500d89480360800e7d0637a881c60892fad00011480665b7580007e,
  0x3a521c0020cf5404001e080009d01bad0801e0800f4700652c803008002951e7a3c802408013c300e594801815574c00fc0800ac102542c80480800eb100be1c803042f0040030ce50e4000a0ea3c00006079f7400c6080013d080568805ac289ec000808000ad080020b01e62d0004080b6db000174801e080d0bd0013e0800e08302530000948060050e1c00220800a1f008100801406e3f8003608268ab000364801e08023c504ca30801012b49000a4080041b004d38801e0801d9902824c80100801c19004d64802c0ec1c4006601a4880022115c5c01f40803c17059f54801e08002cf00b6e08066538784003021a88c016e0bf578024008001df02285880d228e704003caa19dc005a080006b10713880760a9c440060081052f00231c804405a404006008000b307c65480107ad36c001205fd30006c08346eb00007880680809de7003fb8803a,
  0x1f9a40006080041b6db288802408016e50013b080501718300102080083f06713c8078058394011856871c014407f8e4016e52dfe8002a08094130008348044c115b4006645aba00012ab0a3c00360c01f00078083e7a3000260805a077cbc00281c7484001a080316d0018b880280802047017508800204973c00340506c40026cb8d600022080512500162c805657d0f0000c083a8530002c880b408001eb00eb3080106917d0039e080097701c2bc81c008003a900e9f4801a080109d008da0806606be040048080007108002e3055595001c06d1dc00960800cb3009060801e0801fa507a79c809811426c001208003d7012e30801e12271c00165c5d580014080025f08004a30077c1002a080057700bb648022162a6800360ffbdc0066157a10030c0801445002e38805a01cb3c00081480dc04600624cc0114,
  0x3f10a4002a096e88002613f77400040a21140020080594b003b2c81c2d1ac80014a0803347003094848c159f3400460d5468001a3ab1e40058039b04002008012cd002e2480280a8024008c08072cb015224805e0b4300000c5e639800320802159034d3c800cc7f9c4001008ba04000608003c70af7408024080113904de68800c0800e87006c60809e43295c000a0800db703b1f080960801db305f67c800c0b61b4000856c96c004608000131758908062080227304f7bc800a080008351aa28809c08584b1000060804e4c536c0056864568004608036b9024dd480d23e2368002008008cb083f1882ca080c697000254803a03c42000563cc80c0088080019900c99c80b0aecacc028e04545800460447cc001808276df0000848018080055d01748480141a8fe400340333fc00360570c0001e,
  0x4ef58014808009ad004d58802c08001bb1ce160803c08018370040a8807c0800d8d053c10800608009e30072e48050080023b29e8dc803c03ceb402d008000f116c1d4801c25008c001e0800f0b2d460880065e3c2c00320800b2d0103a880420801d5d003c1c800432ad14002a080019105c7d880480801bd9008808802608014cb0b7bec80f455d90400320800ae70306808006080991f00033480300ba3529000004801601ace8004408002bdd7d1a081cc08357d3000498823a080004334fa0480480803c710092f480a2080522700048080e40806ca10140288050080370703f90880a0215ef8004e094cbf300000c813a0800c6d052408801202ac740094080076d00c4748092081e3d700029880960808245000e3c801e080360700bad0801212359c007804d7f40024080068343865c807c035f1c00560800dcd563b708004079908001e083f4c00120801639003b88803603f054000e08003b9014900800a,
  0x382c8006e086eabf00004481a2048f7800480809271000948806208c29690000348012065f90001205760400960800e750217408016080198107bf84800208008f50028908066080122b160c3c802e0813c1b0018d880ae0806887004c1480960332a0002c1f9378003c11a1300042080416b00778c803a7071a8001208043f100065480620800b23591a70807e08152c90005a4804608bed8051c10001df01f2f0807e08005cb0037448068080044901108480de0800175ba04b88088080101f0156a8803c0804c57018f608020102a60004262023400822314f8003e084b75b0001cc805408023f900164c800401c1040002080a691003bd8808408009253f73608094052c3800023e965c00967c1458006605c96c007e966f40004e039b3c010052179c00686fc02c02b605db280006080a10f00057c805408412e1000204809e04f3a80138,
  0xd3df98004608007730e2f1480020800c25082bb880186ca80800e201e5dc001e02b728002c68bf60002208000f114a0e4802474baf4003c08030550010ec802c1ba45c00d2057fa0009a121cd402d008001f7019404809c08002f508aabc8006080095f021348804a0800e21001fb480100c7c8c001408050a10034dc8024080035b107d2c802a64ccd000060c9090f0000048054080332b021724806c550a1402c8087010f0000248024080395b000b1c80020865e030001188036069ca400361f2670007066b9d000f8080027700e98080c0080011517480080125357a400b43af81c00c00801a690019b480ee2ba358018c080022352500080b40806aa3016368802408044d703f390802a093c0c0026097db000787de240001294bc440010080015d03360c80a40800bdd0356cc8028080445303d56c820c4a444c00240e7754002e,
  0x80004f50cf10805a0805449029634801e1a460000ae080033d16b06c8072080176308c1c080208b558000c4080011b00ecb884380e053800261ed33c000c1687e4007228a0c0001c080ddf50070c8800c03a2900062080293f00331480340808b570077ac825e080024139aa5881e808004a90182988024cc5d1000220250d400320803d85000928800c08009c70207b080160804121025b9c800c08f05f30000248068146924001e08000a78b9d60802810ad30001a0801f49076bf4806c327c9400f0051064007608000471eff78800223b9c40192056350003a080253d000ef4803e08009ef2afbe083102b7e80005408014e737d748803855fbe8004c0800851006330807808069b500bca0806808493e7000130803c03c03800180804ccd0004e8804602891400b003482c006408032990448bc805a269a00000c08007cf28bd3882c608001fd0b057c8012,
  0x21c0fc00ae080009508002cf02cbe102760800c5f001b5485d808008c30b5724805a0a60e6d00001080220820ec900009c8008080043f05f564801c0802849006ec4801a0804d6b000fb08028080098f02b800802693f1dc0006080dc85001118802408004632e1720806ac681e4000e080175d0010f08130080013d067b9080780800fb50db4e0803c08018f5022e7880200800cf7008cc8801608104b300159c802a1ff9980024080019100d3e080da37748c046c110b5c013a08006d300a6608046064e3c00260800dd30084c88046079e0c00800bbf1c000408003710046ec8014ad470c00060812a37000a00802a848914006c0800b1100871480225995b0001ab4d8a400ca081714f002a48801e034bcc0006022680001859319000140802777000b48800c0800bb70017b080240801b59000a288022a2aa3400420800101919b0080541800007a98528800e080064d00533c80540800049080006103cd1d0052,
  0x80058101454c82bc0ccce4014002443401c80b737400a6b9ec08006008000170800089117ee9000c08006530c4a70801e37d8bc0096080055d0472088030080d1ff000528805008309550002f8801e08001f304d134804608000c514334080c214cd34003c01d83c000a085acef000090801a08016ed00b3748022130bd800740f4150002a081c32b0000bc804608001c91776f0807808042dd0088808062080167504683480721116080334085d7000380800d3d037a0081d85b0dd0010a0a31140090206414015608005bf5acdd0806008000c10800125065db1002a080017b00b29c802e0800017429300800c0810519000708808c0684700004080013d0586f8806c59ab1000560b959c0010081619f0001bc8008935df4000a080149f006000801e080094d01fdf48048080428901efcc80360801ce102ec088084124440002608010f1001864804c08074b1001adc8038d99f7c0058,
  0x8004b1b52ef880040802f29005f108078022d40012008005d500420083200595c000421cacbc00103476940056080052f058bb080f0bbffd0001809f3e00204080420700a028814a0802cef000a3c800a59a510009808016e5001480802e0fb10c001e6111a8002408003a90800745004f21001e08022f700ef348012043a40000c08003d7089ce88024068e200008d51e50004650e17c003e0800d8b022ad8836008024cb07ee988150cf5198003008214370001e880820e2dac000e211a080034080005908898080080802ccf000d30803c04136800e2080002b074fdc8060080074b0065948012284310001202f2ec003610e9c0004a0e56940108a3b0dc00100801b9102190c80180802c2300c2f4800c0fcccc001a0803b71049e80805807ad90002c330418011e82e6fc00240bb8fc01220801777002290808a,
  0x80118d11d858800c0800f0b00f000801e080a65d00de6c80500800ae500c22480346b38ec00e620609001ec2378d8009a081fc990008c4830c084d56f00024c8204080616f0002c480600c3a8c001201bba0001a08d388b00003480e408000df01351480787a3e04001c2a9a2c00180800b3f001d7c805008657e90000bc80120371d8004e080121d002d64804657d320001e735744000897e704005e080f5db005058807a0800e6b012d848012c7868000120804b0700196480a00803ee700281481a6073ab0007e8333fc00061f2b9800e408004fd0f7a00801c08090b9001d88809608003a115ed8480200800f5b05b8a481ae0800709011700818206385c000c08410c0016082cf17000138808c080a7fb00506080960802add01153c81ea080043f0a7e20801208002cf080031d02f635001808003b30b175c802408002bda7358c802a0800295019ad0804808012711beca0805609cd24001e,
  0x1f4550001e08a1ec0048080025f4667c480424608600014187558005408124690003d08096080091d001da48064080457d00441c81280815d3700022482d0087f1a100009480482e58ec00460800805001d108054080f0430002b88006080394d025b8480260800b8d1821108046028fec004208002d70a9680804a3a9874005403775c007e0b2d08004852bdb8003c4ab64000660800371005c0c81de08002dd00ee9880de080048b3572648014085077d000044800a0809bb70009c0804e0800779047694800c0801a89000eac80300801e7104ce3c80180802803019b3c801801dcdc03e003997c006408003590981fc8018080152503ba6c815c0801c8d014cc4803e0800557005920807208003b3003de481140800f5310213c80900361e40022080468b01ab5080e40800b2903bad880441fb3e0015601ac5c000a0800ddb01cb6080024ae2c4000a0ed138009808013bb01e3b88040,
  0x2faec0004080501b012b94801204bd20014a081ccc00720800083080008b03a339006813a798014e070254007e0800c7302b8c0801832a8d00048080010709bb80804a04e54401961b66c000441e91b8019817130803226496a400060813c0d000648800c439fe000680800d8d00385080223b454c000608003f5080048b00408100180800d79008730800c080032b0491888014035890005e08ce17d000054808008020b913999c80487876b400960823437000268801008000fb1321f88126dd0ae40042048dc80084081b9e3001b60801a043bc40010080035535931c806e0801f010029f0806a08002b3005fdc809e4041200282038cd402385d7aac00200808939002bac801c080135700ff848014080146b01d00c80100800df300b0c4803209ebee7000008808a41306c020a0807a590025a080e2378444003c0804e170140dc800c08b728f000024804e,
  0xa035c000c0534840074080274d078efc80469b7630000e7da8a4001007493400980802f6f0a86ec805a0b185000040b386800626277fc000c5571dc00720800529d1b17880ac080184d145050805c2964980066080e2ab000464803a08002ab55b498807e091a89f0000248006c97f50000e080137b0d9064803428000039be0748020172ffc006408004cd0a6dac800808058f10002e485d61d2348006a0800061080010d32af3d003cbd82ec0054ba027c012c48e66400180804a6b0004bc8018080067f0f4f5c8066184d10003808004a91bfbc0800408005ad004578802408003012fc1f0803608b674000e080bcb700054880360800c9505066c80426ad4080034082aee30000f081b608089d101215c800e20d688006c07427000040e0328000e080002b1efa24c00608db000072083a31b0001dc805e2788e000f8738bb00012,
  0x80067f0135908008034160001201dc540054c23a3400040ca704001408020470068fc80420806caf01c060800a1411ec004408001371056d480123ec420001c730b78000e1dbd5400a608016930e6700802c218a080046030ce4003814f8f4002208002cf1199e880a28a01a4000e08000e3080051b017f19013008022870026b8808c080138105033080ba0800443007ff48556087fa3b00003080369e3f34004a01efb0001e0815ba50002fc80780800c2f0252bc80ba05d0d0000a4630a400a4186db4001208003cb17ea30800a30069c00140800c6111d76c80284d1c3c0026080059f00302880346bdff0003c080085d01e9d88054080125f03ba9080242e90c80014080305b004d80807008007e1021120800cc6ee3800860a7bcc006a5ce93801ca080154303b4a482b016821c008a08035650053a0809608001df0c9e4c82dc,
  0x11cff0002a01f7b4007e08041f9016d00808224839400f20800e216f6e78802e01bd44000e08048ef0117208010080219500df80804286841c005a0f4ea800140802531001660809a04e0b4000208027370e88288046b36424003e08bb20700002080a808830d7000050801e0801a89004eac84bc8f39e4022802d5d4005408004e1018e9c800a08dab450000308038471320000a0808e2500795c802408006d908c67c800813acd4000a084c6ff00012080b011df80005e080546b031674807e080042d0e2878800e6de634005a01c298005e0258e4000c9cc2ac004208003598779e0803c080006b1a155880626d0634007e08011fb0e7038800408024cb0511e0800608871c001e0805e73013c988006081f5fd00030c80720fedd800263e6074023808007f70eb17c838408002a112c56480140389b403640805b19020514803c0800d2b7d2d948006,
  0x8009d9016cd4800c08001cf01046480020a55b0004e027d1c001c080a54300174c8018646c8c0062080019923aa78816804b2a8015c08007c31024c080340801a210024188020081b52f000098803408003cb8869b0805a08030950018e480300800097080028106ad1d025e2b596003261cfc0c001801a5e4000a08379d5000090800c055ed80002080f0f700031c801208051b901bcb080c00801dd7057b30803a01ab440072080215f02cfb88036905cac0024081181300045c80060802c590008e8801808017cb0022c8809e0800c07003c04800a08001614d0ce880025d2b9c0078570374009a04785000f2080123102164c80d208013f9000c088018085231b000088801c7516200092080226714687c80104af8d40018501ccc00d8084dc7d0003248060080013d06410484b207aa3800280802755090558806c0805fa100087080264b828400400701dc009e080aa470011f8800c,
  0x4901d8000c026540007807b4f000842415e80036080026900c6bc801008006fd01140c801a259a1800d208021490aa3fc837e0800de5275db884e017c798000c0457d0001208004cd0d229c801c08033eb0298ec8002080b4dd0001d0800608a37290000348010368a54003c080139d093ce48018080594b00375c806e080e6ef002180800a0809c65001ecc803894b79c000a080f2ed000138801a080047f0131b480221daa50007e0800abd04f524800c0807967002e5c805a080191b04219880120cd62c003c08005ad040bb480320802a8b0832488016080013908004430113c500240800cf100cbc4800c080099b239754805a1c699802300b30d801720800f2900c51c82c0043a0c00d811911c002a667de00028be9e900092080031d01c3ac80780721fc0028080610f00242480420343f800680804c33001cb8801615686400780848b9900003c806c36d41c003c,
  0x41487800240805213000460800c0805f5d011248804e0d0624000a0800e6b021f488012045f0c0006080ab070004688006080023b0caa1c8048385584002a0217680036120dd400560402a000040801c3d000cd8805408aeb03000090805a08163d900114c8056082f7a700011080f0093d2e100001080040806b270049c8804e067f5c00480813ddd000b34803c080094304d124808c080062b2654ec80760800fad40e48081ee44236401ea080a2b300a3b0835acfcda40006086fc650001b080025466a40034080177b0302c48012377580005c08001a5291088801e080269b00febc80420a5988f000008803403336000320800dc901a144801e080010d09ce00804621b8bc00120810e4d001c508054080440b007998803e0c76e5d000004808ab1d2680006081ef290016c4800c080e08f005294801c051c3c003e083f5bd000140802a0c4e9e7000004802408000e3011c0c8028080032b006294803e,
  0x800fd90142448098080028d00677c802a08002ab00c0c8801e080cfa9003be480900305a40022b43df8005c08767000580821ad50005408188cf0b90007e0802e97001e1481264d85380018085cabb0000b8806a0802345007494801817f25c002c0e29940058063a7400ae81747000680800bdd550900843e23a8bc001c098214006208036370004d8801e080033b067bc48034cf3bc4014c0853eaf00010c813e7a56d0017473fa18007e08005990a416480463c10e0001823d5d0006c5565d8000c07c5c00014080d427000548800629de8400040c2d9c00ec080049d045254800a062598001e080c7fd00030c801e080222102d1e0801202daec001e0810a8f0057c0808408014a1067bd880aa08022030a5f14816c08000df05241c8074577f24005208000b503888080201c0e4000780d897001500800053080011903e3510324,
  0x800b470042f0800e08014b105e384802a08008bf0222e08034080a5350012d8809e1ce36400540469f40072080f96d006370800a3a6f2c001e08001011fa76080380774d0063405a0a800082a25d8001208831af000164800a08021b501c38080180ee83000740804b3b01a04880340800095181500801403aa980016080085d0f9c0c803e048af0001e02b5a4001e166628004c969060008c0cb458007c01a0d000500fa510008808003f53575a08044299038000c230b40005a0803275003034803a080cea700064880660801bef0fcb34806808d21f7000034806a080094f0025f880c86f48e8012c08022e5049ac0820a0800d3f01f8f480dc08036af0013d48114ac374c036c2f7354001eab9d68000e080e045000a54801008004eb00cc6c800618c450006608043bd0026c480268ae878000a0800b6f004f74800886e7e40034,
  0x1c2e6000ae080059900524c80601237ac04260886ae300005883483f90e800641c49a0001e0824c3d0003b48038178774002204869000c86987e0000c363cb800280801ba7003978801e08002f50934ec801208195bb0005b880420800737438894808c0800425006484802804ff4400060ca320002608754570001348006080102503f6e8800408002e3080037101f141002008008bd619000802e0882840030020244002a080132d27baf0802608039ef04c934805a08017ff0ee6d08124080067901de9880201183b80034080509300210080cc32e5180174080007f08003370f9d8101da045774027e0807f610047b0800a080be21007284813e09114000e6080251303302c802a080ba65000160806a0803af30290c48002080015db027c880120a4ef4000a080da7b000510803c0801949000f48800c080af4f009d8080a833bc70004a0382c4004e57df0000120f4d9c00a6,
  0x2828280014366aa0001cad1ac8000c0801391076a70801e08001a30de60c805a0806e17014460808a0b568c00720ed3d800203975c8003a07e2940014bbacfc01fc02a24c00d208004cf03f930800e08001fd00df3c8006386a0800160814a2b0002f4807e026e200002080006108000710a3d5500960810f7b0003708084b4420801240b08e003d2080016f080064100decd00024ed708001e08057a9007304802808002d7202f2c80323a2b08002208136db00014480380af90c00be080238f002c58801208023270160148050080cec900013c8034917f7c012008065ff000ccc8014028e7c00460a04b800321c68ac0010080768b0006b4800214df70001603111c005612d3b800060804b0b00034c8028120ce4002c08017a5000a848006981608002208280b700006c80060eaf1800380801e07004178801e0803b9b008e94801e,
  0x80c5fb000b8880364ccdc4001e0803c65006f00804e5344a400ae080bd59000198803605d36c005c1dabb40370381e7c0054621f0c00184b8e5c000c1825a400621009d0007075acb000320823aad00085c80402f6634003208186790006c8803a08062830007ec81ca08012790204e081b008ce2d3000040801283eb2c000404deec0018233544003c08008e9b01564803608003730058808050080004f08000c51bd72100580802bcd05fcd0802a15c8ac000c07e2f4005a08083e90001b08050080065b07c0908040082e181000090824e8105cc032a8be800008803d650002608009f70077448010021c54001e081a083000318805c0801fe703089080040801b8300454880060800407021264805c8b1464008434382c004c0574a400a80d827c000c0802b13001f2c803e0773c002769fe374010208209ff0005f08064,
  0x83573d000058803c08041f303cb308024080ab9d002e888018033d480030035818001c996cc0003e080c8ef00184c80220801afb0fcf00800e01b58c0048080550d001dec800c0800b5d005f9c80300800e7d04e23c801c0802159008424803201fe40001008052db000a2080e008001070279a0802e5f450400d80323ac00081f79cc009008043cf0009bc80ac6e7354024eaaeaf004500800ed1002e1080f60fd63c0006a63a38000a0e946c00c608013bb000cd880020fe5240034085b5ad000054806e608e30001c080013d4501c8801231287c004819503c0026024d1800fca769800058081d405000270803204fbac00400803edb002a8480080805f3b0003d4803a1b85f8003c165cf0002a0800107080015d03e01d000e4112800006080245f0063c4801e080025901ed4880340b57d00092147dcc0070080078d05f94c8012,
  0x800277588210803231afe402220801105002c48801808655ff000058800a6fce64000c080005308000b509603d003608001f700ae008024056fb8000c0803db500d86080420800b57003234800203a0e800520334a4006c0808cdd001a7c803c361f1400307d6c1c00ea4f9d70009e0800b9b254fa4801c081e0970014f480320801d5d0356a881bc0aa7a002da46761c00069b6ee0000e080586d001d54801c0bef8c0032080fb9300093880ae081b8030000a4802206feb800020800059264094801c080069d0120cc800c082214d00074480960800a570053e8800808008ad0037588028080081500d2d8800c080021d111570803e0800dc90012c4801c08042dd03b31c800e10e740002e080047f00639c80c00800eb129f1b480ba2b3b900066080184902fdb481c22047200008021fb000ae0802f05014a7c83040d7c3402a6080136d0065a08030080008b08000b50a1401004a028a440012,
  0x800b6f0dbf9880b4080010d0800119017681005add27d4000a08069a3000c18802608001250332d480280844beb0003fc8018080038f452c1c8006080110b001c208084107268015e0800b99061dfc807e0430a0003408103e5000348805a080aa5900b7fc8012a3d8200066080042511c574806c7bab3c000608137e700021080322068b4004608c940002604bde4028c080044901193481c2080047f3012d8801a0802da900db4c804808006fd002b1c802403f53c00160781e0001409d32801020366340042080393d005e3080280808c9f0008a0809c08007e1016a58800208032c9059b54802e2f31a8001e08001390800175043075002a01a478000c6a51e0002a1db7f4005408002ef06e0948078ce265c005470ec6c013408003d100e074808a2506d000ae08b9c0f000034819208007570172d0836c0992c800840335f0008e080204703a4dc801abbb5200058,
  0x80016708001e700f4b1004e01c0a4003203f3b001240806dc30081d880081c2838003603cb740042080220300fc68800c08016af007670801c0fd4e8001408002830bebd0805e0ebbfc000c0801d75000c9c801a080034701d8a88048080b495001c1880ee08ecec0294080006b2506d48066080045504bcd883e40800049080020b08d8a100781472d0001a0800f0b001a3c80300a22e4001e080089f0a1ce0804c044cb800500aea18001845fa78000642869c0016100001134bc00808c0801ce1078a288034080c7190001808038192b5000180f3fa0006008008e907f420811442426801fc336f000074663ec8008e080042d79037482d808096fb00019c80ba0a907b3000008808207274400360803bad000cd880d80caab8006c08000fb0128a080026e7eec001008001c91273d4803057735c00a404615c005811513400326b2100000c,
  0xa70cc000600a7080003aa22ab403901093d40026b3e5a0003c08000d308000fb099219001008069bb0021d8801a74efb4000421ae3c006030384c006c0800c73004a7c80060800095152928c00e34511c00780800065080028704fe45003408004490d0e6c801408000e924ef14803418159c00380800dab064f54830615b34800d00800dc704585880262053ac00ac608c040080021adc000c0804a410420048036273ce000280869779000030800608003e581810c80120821745000120806e08008dd0e20648024081d50f00022c801e0802861000700806c0e70980010033be800720808d5f00207c8002080023925b4a0800406d6680066080125f006fcc80203f476c008208005573c74e8831206ce4c03d80cdcec00420800b29069c90800e569f6c000c080045502350c8060080155f02fe04801e3ee18000280960f0009808000ad08002230206010058,
  0x1680c401665bfba80014080007f0fdde0802a0800133042814801c08006490025448008080097718d004811eb8f06802ee07974c0186080283d0efca0803c0800259080178809c2a6750003c080031d0d9878804a0801db700ac3c801e0ea728002208005270089dc803e08002a181a2b880120800833007e8c800a0a5db0000eb6d10c0094080c7c100201c806e03ff7000481d5900002a092095b0000448010041f6400a4080753b0150bc83d00cb73c00086cc5cc0004080341b000dec8014080127d00500c800a08030a30916b084885ff4400034080417b02f1788054031d70001a6707a400420801edd17b0d8800c08053fb0040a0804c0802f05003978802c080d4f9000a30803c8a8d68001208052090283ac8030080443b00e1d4800a1051e000380f02b0002e08012d13c6c84800c0800e8f004f2c80a205eb1800781868b800920828d40072,
  0x8001613dc028800ca2af3003480d214001740807a9300021880340815391000150806208b52c00dc0604d400120801e13003b10802a0803659003b64801e0800bc300bac080120603240032cbe50800b808001f7036af8807208f6ac002c0812cd90002cc81320801a2d003a78802408008dd001de0804e0803c1700160c80581ae17c002604b0980078084142b000188801e08123410000f4801608015f702391080c0084aee700003080300800d3d0eb5f0815c08014b700838881bc0782a001b0059b8001160b776c0094080177b02e7ac803c186fb4002c03b764006c080654b0004fc80520801a7b05e6e0802c0800fbb0e0ac8808e124bfc0036080009513800080cc0f3b58002008006b90a3318801e081605700067c809008011c3005d2c801e024530001803da20003c080c3110087988042081342d000b0c800a0801c0909f3f0803208a2083000034811e0823a0b000c30812e,
  0x80022d54245c80b4080366100056c800c133db4001c08004a9dcb384805a09eaa9f000018801429ab000016239a9c000c3f6264003008030df01e6cc80121d24e8003c08154d30000c0800608006f1002bbc804208011834fdfd0802041b010007808003133f6e008114080003b08000531881f900340803bf5000a50807208003053269348006080005908001af0b5681003208314510008d48040083c9370000cc801a08002f9418a48820208062dd00135c809008013451c06bc807e080045d32bc088060623a1800200eac5800d852da08004008002414a7498828805719800f00400380066169adc000208030d7005368803008023f90689c880300e7b08006c0800f0b0281c0806a082cc03000114808608415c10000e0800c081d081000c58801c0b8e30005a08001190af59c80140807e05017e34802e0802c9f0055f880aa080f5db00594480420800e353dd380803008004cd08008db0039a100520801241082d3480d205c9b800f8,
  0x538334000a03172800720823171000204801e08004c1341268804808004190800427004d59000e08012fd002794801c4e9da4001e8f1d98000808076030074188012026594000a080425500975080540801391002a18801408003b972778080a220917c003c10fe5c00040827abd00042c800c12f71400ae081152d0009a88078357c4800447f3bd0040c08001190e9e68821e081ee93000104804608618130000f080860818c6500028c806a0800359965910801e0907a0100003c80489514bc000608700e50000488020082e7c300011880900802c41069c288076cfd6d40008080176301c5d48094020d84000c5c3ab4005c08363f50001c4800a08127a30001508012080094f01bf6c805a08002870281b8802c080768b0009e0800608072cd00026c803a0a18e00050080180708698080342324b80080080177b009338802a8e5274005a080094d00d570813808f7e006f4474e280092,
  0x2557f8004a0c98b4001e0807d4500bdf88058080587b00aed880300800685061338825e0c162c0012082d2ed000678812008027350058988014080371b0068b0805a08044d700274c808e3a920000fc0806d5d017bf880900801ab90067c880688506480012080009508001a5194dbd00120818f110000d0800a0801aad0798cc801a20c9d8003005d298000c265a3000360800f07035a44801ecb61e800040803f59006f6080320dc1fc00120c54b8004866b6a801b608007270bd95c8298032ea4021c0800b7b1ddb1c80f0043eb4001a01ac20005e089017f00002480320804f8702434080540802b31031a48800405d030001e080016f010a9480120800eb753f9d080020c160400d0080109d0099fc80d4080179f00115c808e08018b90536288116080043f01be4480060a6610000c021e08003416f59000081d330002fa4bba3402a6080051b00424080ea,
  0x8e667d0000308098089b03b000040801208001b756065480880805cd100054c80380d35ec009a2ed3e800420800107080015108bc5d007459250400401dc2ec00c60804109004f50828808000f108000fb2e5721003209cbf9d0000148084043994000609ce6d300000880542161c001c2035ca40150080202d05f3e48028080696500033c8042080217d08317880242a99000084080099b0265f8806e08006cd0e00a4803a08005770057a8801e0800f430104dc8066080007f02b920801aa001fc000a025b780074036d700004080335f001c0880140a2c40018c03a5f803ba093ff4000c080d74500085c803608002e7008810800a082616b0000cc80300ad9ac003c0806ca90013bc8026080376103cc088040080050328ed3880120803b2100bd54805a088260008c940df8000a0774cc001219dbb000de93af2c008083d9d402aa0803d210057c080080800a75019af0801c,
  0xa11e8009608002b300da5480700800097019b0c801208104890037f880060812fcd0042fc8072027288005608000bf25dbdc802e4225800014809f78000a0b0d54001e088e6f90000a880381396d800e408010a5003e5080e8591f000152080010102abec81240802c8101917c80c6080b7950001f880020800abd005884800401b4d4001a034eb8003a0800e2707734c8060080005308000b3433e3d00c608012410021a880de038454017a080708d00fe588150100003ba751b8803e080028d0800665006eb500a208033ad000c8880300d5778003c0800b99093620803654f64c001e0800223669c2880060367f4005e0801a0301f9b080088c9d20003a080015b221f6480682ee61c00fa1b29880128080223101574882700265d800ee3f252c0060080027708e7f4801408018d105ff9c801608007614141c88018080fd55003e88800808cc64700003880a80805c0b016148803c10234000e8,
  0x808ca70033e0808a028aec0162083f10f000058841a080260b00b4c480dc0f17c40026080049d00ae108016081b3a1000204802a1e4590003808000b501efa080460800eed03456c8050b63b7c006408afacf0000b4802a134988002a081235b0004bc80428c1180003c0583680050080151f001b5880223c492c0008cfe74c003a08025e1006720801e08023bf0255e4806e352f78000c089af670000708048080030104756080280800a8501a2b0801a01f5a40028080dcbd0007bc80c605fe800036c36e4c001e080010d44ae28805c08023c50a4ea0813c08427ff0003488026170b0c0022376938004e1dfe5c007808daad700003c80785a79a4000c08015110e4f3c801e04e2e80044080d0e70026c081840800959071b988006b0cc04005a080008308000fb040bd900180803dab007d58800c0805ca70002d08048080011b03b8e0808c58af68022217da4c028e,
  0x8000bf080035b0911b900120803d3700177c8024148794004408682a500002c802408d93400960aca00000c080485b00e4988018539ac8001248f25c000a08009ad002280800815a810000c080f68004e0819b8f000154803008044bd00081480180800fb50690ec801e262570006008fa3fd000010806a04f0140012080046300496884b80823b49001298807c575370006804250000240820dd10004e8806a126dbc00660800955005f88807a08001df03970c805808851bd00006c804e239bc800b40802f51098a3080c008000e900f5d080c608176f3000ec4801804bad4005a0800dd33f1980800e03305c0066208528008408000ef0f5ef0808208000e308001d3025aad412806ad44000c0fd9e400640801e17004b3c802a0800c770033a88062041fb4001e1040780054036d60001203c41c001e020b0000120800d8512f3a480160802cdb00d6508008,
  0x9f76db0000088036066e6c00661d033000961cab9c007c0818df70019bc818c662484020a03f12001e00801163064860811a1226dc00320805d650009c8800608000a308001b705206d0046080a29100c03080861285fc008a03757000520800049034c2c802c158aac001819fe7c0060433454002a0800463013f10803ac5384400200800949015ff4804e0801d69087800801608000f10252248030308fc4000e244d780010045d9800d40801a6906e8708094024e8800060807a2d010c8c801a08847e5000118800a0802ff502bd7c806cdd1114000e08000d303c620812c0800af306b40883820802773007b0c810203fcc001da0b3db4016808000f10297cc802aba3d380044116ce00006080292106826c804c02fd54000e9adce000a20807f43001c348028080085f17bc2c80260822625000940805a0f275c0048080563900044c800a,
  0x648780007207ff8c00a46c99dc02d00d5664013e089e18001c0c3900000c9fc9780030080166f08a5b880b608002a10c68a4804008057d300ff6c8012021ee8002405a21000420a456d700000c80380ecb94001c080033d362dfc805408007f723ed7c804e08001eb2f10c0802a1a33dc004408001af063de48058080811d00033c80ba0800241023f40810208016ed00444c80d2080da8d00013880300801a3f00ead8805008001cd0114b88054080733d000cb0801804004000ae04814c003a080074f30e490825802a6c003001000029126fc0802c02b2e800ac0800517123990800608033f108631c8002080022d046700802a080a65d00b654800608008212a67a08078bb733000348e0b1800780863880008080080f001f18800408019a9000cc0802c08296150000f8800aa0ce3c000e0806a910003b880060807ef100022480060801ee307c9a080240296080018,
  0x8009c710e65881ce6eda0c003a08030ef000eb882b22046cc00f608ede8004208003ad02dd5c803c080088302583c8018d5204c0056080beb700019080120800bf536334c8024083f0c000a1a0eb000060800a3da2b214800813ce44001e217868002a080007f08001070504c5008409440c00a208017d5122ab8824a489edc003e049c4801ea1932840038065e1c000c62e01c00220804d51000af8801408001c908002ab05e1c10064080038f4c89a8807408007b552bf70802a03e4d4003a112e48014c1f86700178080c71b000fc0800610d5a40006076db8000c0837e410005d0803e0d08dc00ea08255050005c080821f857c006008003b900dc2c8026464b70013c054be8002c0800a673ad92080580801da70022b080aa08038b7004b14819808008cb00cca4815008001f7080059501348d001008b22b30000b480084d79a400160801f510fa0508018,
  0x814c5f0000e4801e0802dc502af00803208cd3eb00001c8034374bbc01340800cfb01ad34802e08009eb034950803cd95a38001408017e9018c508024030aa80006071764001e20954000400800047167640800e0804819000f4480160272b80026c64294006408024df008db4800208006170b77a0803a9a3674003c044c1c003c0245ac0374080125306695c82f80874e0900015c809606b35800080802e7f0016588016458d0c002a1e2388002c04b0b000400800287006b70806c06a9c800680805c4b000308800408001f3007f208020080014b3ef4e0801608002dd02a63c805a0801343003cc08026082924f0006f48052080ed5900015080920ecb7c00181401c4001227a858004e6d1b3400220802fb3036be8800c40b7e0002cc31438004247cc74001e8f9d5801cc0c75300060080010707b750816887e2e001ac,
  0x2cba20007c080049301ba6880541560c0006208005d503ee7c8136080004303efd08048538200001e080281b001d6483000800611014334824e0967843000028803a0811851003954805008011c509a39c800a080008b1ab200805410ca880012080082118f2f480442822a4005a037b28000c0806c2b000aa0804e080a81d0003ec81ce080022d43b098801e083904f000064800c08075a7000844802418f20c001892d53c001c0b3f4c00800c44a19000004803c01eb440028682aac0018160f5c008c06f6ec001c08005cb0df3a48012080031d768f788024080050b00e6d08036283ac400d208023e300b76080780802479002e50801e08084050119c480322da0d0002206ab5405a2822d880030080041b00b9088190a3e52800080b7458005e0b060400120802b2706fee88002b9402c00a60800b3f385518801208011ab04fc748018522294003c,
  0x48d5a001420801633009a4480060801e2b00bf7080ec2556b80004051b100038080309107e340801e08000350b7e5480880a09ec005010faa4004002dda4024254e1d00058080002515fea08116080134f03a8dc817838604c002667a528007e080080507891c800c36914c00340c0ffc000c0800d4f76a79c80620800029067760803c0800dfd09728880f06b3ee8006008043f900062881140838ba50001a0801c0803a63001cf8800608003c70b085c800c5bbbac002a0833b6900039084e808032a7005ce0818c08006110031b880880826b1900025880f0080003d08000b31acd19004808de83b0000488032085d8230000f4805808005999ceab4800e080191505fcc88004716c10005a0802bf301a484802a08000c15cb278806c080585500597080e0080174100fe5080340832d3d000138801e08314f500018c800808060730027948024080340f079ad4808410758400840800d210040cc808a1c38b00018,
  0x4b17400ce2714d80012137d34000a1055d0002a0800af3011f9480202caa0c00281d6b740066080293f000600806801edd000040800053d021988006082326d000da4807839b13c001a3ba7a8004c1be5e0006808011e71b2210805803e820006001b060002c080706300a288806c0848f910000508040080933b000b7083d43e1f38032e094fe3f00002480241e420c003c08010a3008c4c800614a5a0001408002cf6470a880180803c350007b8801208062db00031c8096080153d0431188012080023303613c800406c27c0008082cdd30001dc801e4b388000d0080001f6cf2a0802a0859acb000054800c08009eb0596ac8006049278005c0801e8f047ad0803a08005b3450a7480800c0cf40018202e9400940b688c00541a60c4001a2aee78002a08016150057c480420800c89006970801e0d1c0c039a08006ad00b7c08050,
  0x8006fd0fd708805208002e300c8648050253a3c004e0bce28003c081ae670017b0800a73a54400a201e8e800ae71f66400cc08052db0005948018854b14002a077160000e08000e9080010d0e70dd000495a594003c0201e4004255be4000184ceab003080802063107c8081e093dfc000ca0801169373e6c80c60834d830002a0800e08001a5b28d04801049c95c00a207a76000260bd20c00040251f400060800e170203408020164680009601d4d4004e0803605040bb8806a08005fb0d14cc805408004cd0122ac807808029230143c4801412af1c00480801d9901c354809a08058f9000ae08078080031304a910801429304800460801a8700219c8050020efc007c08091bd000444805608035a1002578813c080017508002a108ac01033e09e264036002ab2400120801c131ce0e08052080329f04d66480068407b0002a304e6c000c,
  0xc35c28000208015251c852480e2025da000080800c6d4279908060232d30003a0a518d500000c80382cb2d402f2095d753000018804e38546400c6080b6db009ea08084080271900223880840805e69008370818808032b3005d8081120820879000bc4805ccec85400de0ad771b000008800c080435700f0b0807e08008150056cc8078080eb6300062c803420be0c00bc7b6484002a0877700028395220003008000977080008020081d143000d40804207aa8c0016032550003c080001f0a7f5880120f6dbc000296aa5000340807807000828804e0807861001824801e19e510005a08000490a8174802a04258801c2080e8370002dc805c0802bf90007fc81620801b7301e2688408080217d002f08801e06bc9c00282a993c001e080059501db508098071ea000a8080dbcb000230800c080ba07003298801008213830000a88042b2ac1c001233aa100074,
  0x157ddc00380a49540054080af7f000184803a0800cb90148988188774b4801d2080203300080480d80800269a039a48122080119b007ca0823e08001c90915cc800208004c781e660808e0872afd0000248056b62b68002a0823f15000244811808112b7000294800e080099b0050d880d84dfcd800220800f7f007b3c801a080017500ea1080040801c2b002688804e25c20c007e081ea97000450800ed5160c003007a92c00400807d8f0101dc803808009fd2aa97c8036781da800103da1a8003c08000c708000e987bb8100025c3114006a085a88006844ce2800c602fd8c00e86ef964017c080067900358c84fc3ff06c007208116b300037880fc08d2e3b000030801a0801279016774802a526bb8001c030b10005a0800e4b00cc9c8018080260500ae0c80e001c60c0046171840000c0800dcd492ac8803601d70c00089087f4004808004250b7224803a,
  0x94b6750000288012080015b15b854803c085072f00011c8034082824d000b0480261a5eb800c408000ad430740812808003fb09ba5080360802b4f007f8482d6080103f5bb328810208098b100253480221a6910003008001190800407021ed1003e0804dd7001dd480164719d800444d31800034080f1930001c880120800841001e0c8024080093517178c804a08296d10006c88070b6ed58009208982ed00006482ca08016cf000b80805e470bd400020800649058fc0807c0802fd10011e88042162b64004835f85c00c025ad54004e0801ab100f5b88060064f9800ea0ef5440156080085d3d348880bc0917e0001e08e849900005c809416f1340032038888000c080b4f700220080101aa120000e33ceb4008ebaffd8006c080136915cff0803808181430004a0805471d358007e0ab29c001e1af98000a0080112d03b1c0801808016e5000b108008b270000016,
  0x2d904031808051e300035c803a08001b7009a20802408538b50001f8801208006fd00996c800808016e5193b7480760804561046308801a64b1c4002e0801e710074b880c01b7a28008aaac274000e080009d08007790171e9027c08000a7b277808244081cf690008e8805c158bc000240808d0d00026880600806641000f08803c3814c0001e080a0f10012748028080009d080015d05dbad0036045318002c0800133027230803a0817a13000924806c0803367006f3c805a2b26f000ea05277c012811b31c00780800eb7000fac81080802ec30079e4803430f42c003639c258000c0295e0004a42d84c01729ccc4800b4080038f3bf58081e608001d30800257061b0d00cc08005bf00b0dc806208001610130b8801c080ca0000c080045d0aeac8804e965334004a0803a0300b188804e08085db0103cc806c12d7fc02b227bf000052052a7c001a043da8002202a6cc0026,
  0x80217300093c81c8019ee4005a08b5339000030807808436000ba03ad64006e081fdf9000a30806033bcb0006606a71400060c4678003c04b980009616b94c002208001191e513080120815c6500030c806e4d5fd00048080abc1006e80802a025a1400cc0ca8a40118085486900018c803e17de78005403b8c0000a0813a030001ec802c0c5a5c00660f58e80216296c84011208004e1005748803c0800d210014408050037d60009a1800007c895a4800608006a31510e0802408008db1bef28800e0cc82c002a080068309b848800a0c420c01e28be31000640320e8034e09b20cf00000c8074286c4c00180800f0b577b7c80ca0800611043bc0804e044c04002c0be9dc0046081b97d000240803c081a7370006a8800808009490020a8802a0800347048f14801e08068d101acd8806a1e3474002a080001708000efd0d401009e,
  0x802923006c2c813602f028018c08051d3002ee0806202bcac00880a77fc009e1c9ab0010208005cb0309bc829e1120b0000e0c1b040058083a2650000548012110b200026080152b001e4c805a2751e00040080230b0061208002a7da2400180800e4b0011cc80362aec800010135a200014081e1bb0000f88006069a6c009401db440030083ca8d000384801404202c03420801b9d0524c881620802cad001bac803430591c0066080003b08000a7177601003018bfa0002603149c00640804e1702ebfc80320839a870001d880660d1ca4000a080096b133b48800c08174eb00153080e40800119080048103e8c9000208000f116198c800a080092f0287708092612dcc00700302dc02a201d13800040800067068a008042020304002408001010c1494802006b794000602409800c01ce9b8017208003d74ea5fc80fc0d7964003c,
  0x1b4b4002a080005902f0f880400800bfba669f880060800305a97784805c8c71940046080c011001368804208007c3001ee48002080534b0005f0804680d93c00320801b3b012020802a08034f100acdc801e0801e89003170802a0802e3f0009bc8082080fd0d001a28804208003a90ded148002081990d0003d0801c5014c80090082c5cf000138809e1b4bf400580801e4900675c82340801459038d0c80aa24b45000dc025ab800ba01b86400c206e2c000c608015d7017734804c082af410000cc802a0ae948000208044290153d48058080ddc5002a6c80140800e9b003afc80b208001b10158e880b67789cc00c008bff400880800a7b00447c800652a88000f60804dfb00b784804a81b300004008045c700a380804a0ca7cc001e080c93d000290800c080a693009f08815a08067c10014dc8012258cc00188080006d08000a32ca5b1003c0958273000028803410d4f0001e09af140098,
  0x80263508f2a480380805fb30007c4801808032290013ac80e20800ae51fe5d0801208006410555e48020084735d000224800a063258003c08002830550e0800ec4163c000408008710ca41c804208039dd00181880060b1e940014a1f1c40036080416b0090f88010161ce800b00f1dd8002208085f90072cc800e01a0f800b82fed280012080036d0ad214807a020b90000602ab8c01081702ac038a170c80041a8b38ec0036031ea0000a01bd44001e1a2bf0001208068690017348008618644000c0a0e9ed00001480b8080834100024c801a2224a0000c1fdcd800240802c39003dc0805e0800af1003eac8006082c6ab000798803608c9dc0030bc22e4001827c90c0054055584000c1afe1400e008001cd10819c806a080015d048378806e080283d03898c81fc0801319005f7c80f00800bb737e4ec82b808093c700fbdc8284,
  0x8093b500ef008064080179f0204a8803605dc5400500a919c00102430e4000c080015d080026900b61d00500800b15002864800a2f97c0000e08072f500045480d8100002908000712f91bd003c0839f01000104800408026d5004eb480120800125019770808411fef80036027b94005a0800107080043f011d490032080044f3675448054080024b0652dc830404776c00aa08fed29000040843e08003e50e482c8016080107310cd2880120804e0b01c6ec800806bc2c0052080055d003840800801acb0000a0758040024080033506bba480605f56a4002a0800c5f0e5bc080240d1d18003201b98c000a01fc80000e35c1440082cb5da0000609d6a400141f909c000408005150099cc807a1d5ff0001e0a4f8c00c408001f306e6f4803e08005bf0067d081d45059d8055c08013bb017a30801e3c138c006c080108701a0048020167c84006408000ef080017b019c150060,
  0x8019fd223a108054080bf87000648802408000b5d0af4080366cfd140036080021d00b5c880740803023000580802a08035990159dc801e080343700127080ca0e42040048083695900063c80920e481801c00800c0b02d2b880364a51340044504574008208002cf005af0846eb69304002408009fd004d1c8002a4df680012080e1e5000334805208005fb03f6c080a20d5954004a6e5bf8004236a33c0004080063d00b46c80b00efbfc00400800c2505798480560808f4b00bdd08018080009d0bcaa080640805db9008f28801425135000d608006ad0061748014083e02300007481720914e80120082278f00007880300800191009bb8800208058a90003d48048bdb6ec0060d5a7ec007e1a346800b406ca60047a0247fc001c333f0c0084082494f000294801e0800e7d04fa108018081c703000a8080c60801f39007fec80560c4a9800be08000ad08001a304439500e6,
  0x800b4704b0e8806a07e30c000c080018508001b102a68500260809041001a808040080332f00e4008030082c31b000960801e080079f013614802c8f5a24000a8adc08001e080045500c87c80ba14ae88010805b7880194027590018c01b80800463190bc00260800a3d03d4e080a8139390000c084337b0000b88010797c58004a081a4650007f4805213ef6000420800053064794804e0806a910095408014056b7800724afa1c000c08000a70afd24801204de2800420800df30024bc802808120a90047ac801808018850a41e4800608b9e13000018807e0809ce900171c80547070ac0036048708034a02335403d20455e00184523578000e08002ef02648c805801bbdc00a8d216440026080017508008a500ac71000c404d68001e0804ce7007db48028080006d080018d03f175001e08001610159f0803e51af0c00306fc5fc001c042ccc0006,
  0x80730d000aec801a2544a0002a080ba4100173c802a0f0088000a6b5a7c003606f408002a08322c300029480680800b570075ac803c080076174cbf48036080014b08001f701fdf100ae08009c70026b48348083624d0001e481680802c6901ba3482b89ddd7c0040080949f0054cc800617e3f800060552fc003608010f11689c08042086b62d0000cc804e080582b00102080382de4b0000a0803bb700063c80741b0dfc00d2ba0a70006403751800120800e2100a7c480240804d3301faac801a0abcb800100801d9903d33880020800e1d00d9f4805a26ef7000a8080002f1d8a80828c08003fb034548803c0800cf7017c1080020805f950002cc803a900a08000c3e39a0003c08192af0002b880440824cc1000b6081b604856c0016081d5270002888048080142f3139f880062b5624002608001fd0800287008e61004608001eb08004cd017ae500d2424fb002cc14a87800280527e80008,
  0x90341500001480280800fa120e554802608011810109188088101178001a08115630000dc8030168764000a08056f300b43081da0813f990008f4812008004270086c4802011e4ec001c080642b0007bc822e08094690005e8802c01dcb0016008001f3127e90813212d82400e00f884c000401b834004a08000bf02179080300807a15000550802861008000180384900068d539800054069b48000c080021d007fc08018478730002e26ecd400440800bdd041aec801e08002c5007690800a080016725a49c8038080ea7d00011c8072080518f0005d8808e11b07402f60804d59018d0081fc6f673800080852375000038804208492e500007c80400802c4100ae6c8096080005308000a7838e1900180802db508eb788056d182ac00280865d6d00014481e2080a111000a7880960a5e24008e0800a3900a170800c0800cbb00fe288054080f1e7000b10800c0800455353bf88054ba9630001e,
  0x8002ef0ba0b4800831c3c400280802d4d009b648030cb4e6400542662140012080259d0dd13083862070d400c40800c730106a4801a08002c520d418804e0800dc9009d04804e080051110441080a80817d4900242083d0180000dcd95c0801a05a33400180475340058081ba3d00078c80b428497c00300800a31343dac8014beac44001c080002f08001c105b2b5402008058c701f69480360803f3b045728801c080205f0049e08012080008b54f7a48048080009d021504803008004cd00a97480480800dc70e18948014080110b17b07c81360801b7f033dc880de0800d2d002694804e08178df00117080bc087c3c30000c881a2302a54000c0825285000b7c8066088e8df0000908032b76f7c0048027e6c010006686400c042816c002008166db0016cc800a080027700703880442eb920001e080011502030c818c862a5c028e0800f4f04d230802a13a17400040932b6f00000c804208199f30003f08056,
  0x80a3e70028a0801c7427e8002a3387540044198284015a0839d43000048811624c164002a08002cf012158815a080152901e8ac80f808005cf00697c839a08000670e268080de0818e870013a4809e0237f8000a08006cd07b084804e080017f01ca28806810721800162684c4001a08003473608f8803aa13db400360800b994d10a880561e2ad400422800b8003a081c83d00051c800c08009710bb8cc801201cc68003e34da5c000602d46000540809d550010588018080ae590017688054080028300d12081380800047107230841a08001c900b97483ee08103270010e0801e0801d39004524800c0800ef903d9bc801e0835e7500063080140c2728000601b0d4000c5ed224001c037b840006080026b0a02c080146aea4800120824cfb0001e480600807c67000754801808011c50023bc800a080221b0015308006080259f000c0c800202e360003a0801e9501ca948018,
  0xa65f9c00420801981030a80806802e7b000b4080010f0800373018989003c080103900193082460802fed0028dc81800802441001e7c83a208000472e100080400418800018080009dde0870801208005cf37c29c804e0800e570c375080a26abbac006c0800bfb571fec807a10b580003a03fa2c001416391c00ba080da5d00239080060807357000eec8040a228ec001e08092c50005b8807804336800a40803079001e10803408003fd1c0458801202aa5c00540800f5b000f54801a0801dd70046a8804608015b5069ccc802a080075703103880bc080015d01dad080400800d8702fa9080b698fb940058080018d29bd7c84a40800a4904707c82c60256c0001e080025f006cd48090080bf89000784805a02309000180800685007900805a08003590155d480103b403c0012080134f004f9880060807e430093b48042080018d05cf8880081806980052080144d0089ac8030080553d02a5c4805098cfd40012,
  0x80023b014dc48004031a3400061219f8001a7f4d44001c0801a21000a2c800208d701b000068801c690ab0002408a335d0000188018080189b000cd880120803419002bd4803c045d44002608f692b0000108034034ff80050080e129003098800c05a890004608000671081ec8006202f0800600807d1d0034688018ad6568004a0dc7b4004620cdd800a208b049d00006c801a08002ef01adb0807208039b300083c81da08016690027f88010cd2978003008000e301e0d880309818b8010e3f66b402780800fd90031e482f407ccb400c021ee54008e080586d002568806c08083ff00ef10800e1a957c000a0d0bc0001208006174652c48012033e280014083e30b0000508052093060d00002480080800239042a7c801e0801df914ef60800a08010a50020948030045a440018080065b1e69cc803811fb6400220803e2f002bc8802408013df000cc0801e,
  0x7fbfc002a02458800022d408401269291380028080148d000af8802404152000080832d000700800139021f9080d20801813002064804e0806929003510803208246bf00016c800c08eced9000044802819ecb4002c02bbd4002208006df29bcc8801a08341f30002a4804008009eb07767c80aa0800107080015101a9c100a80801e2b000eb082d08f9b70040810afc0001c080121d0e4a98806c9fd0b0005c08006cd14b4c8803462a8700014080d531002d98802e08026c300084c805047e9540034081f35d0005dc806c08051e30003e4801430ecbc004c080529300ef1c801808028510cca2c802a0896125000078800e088153b000044807e080085d0034d0802a08012290023cc806a080063d0dc8a88066084274b00021c80024e9b18000c08023950181c0802208000bf0800115026a3d00422e3db8001408002e77016f08028064e00003c09aea800c2081f79b000124859a081a7af000b308312,
  0x80281f004a948032081e60b0008d8800a080110b0630b4800e0800049065638804e03104c00040213e400740800e170044d4815627d750002e0802eeb005454802008000c701480c80b208076730003f081a03f983000760800eb902a65480120800b7b259fe080080f9d70007e8413dc007c08004fd09e79c8084083e7170005dc81400b287c0090080438d00088c80060823dcb00039880a008004bd1f5e28801e0810f7900210c81d40805455007d4c8054087d8810001748104315b7401f603280800960d41cc012608019a918c4b0804a080017f020164803008003591ffff4807008006490a1db4800803affc001808002ddd7571480180830b410002d480a078141c00243012e400088d8d04004809102b700004c802408000d30a08ac80822422c8006e0360c401ae230a0002fc08093dd00086880ea07a4ec01cc28f3ec005001ad040016039210005a,
  0x80d6a50007bc80aa02834800c006c068013e01aa2c001e08008dd001ea08064049bd8001e08000a308005fb02790d003008015170dc4f4800e080050910fa60803a60b90400307d367c00fc0c7e84032c043e440048080033d05faac8004080006506a434800e5b08980010080038b21feb880aa095277900001c80604644bc00400817b850008c4804225c71000602917b0003e447404001c2b9a94000e1e0f80000401f2780066132144003c334e9c003027e7fc008c04d99c001005ab3400066472b000140241a8008408092bf0003e080660801607051cdc80a60801d1b000d98812c0591f0014a08033fd00047481ec080193320130c80a2c65f4001702e20e0000c5b1678001e08bff4b00004c807805e00c00040828cf70002dc80200970b45000014801c080694701884c803c08005110060e48294,
  0x804e4f02bf6c80340398c4001a08015f70038e0809608010510058348046089273d000078801808d1275000018800604d094007808bb93f00003c81200be40400b608000ef0800251034a31006694f7540024080d70b002f0c801601a4f001701549d0031206ba2c00400802e6f00087c8038037c84000a080035500efe880261bb91400280805dd300b40c802008027170024dc809a0834691000888805408283000420849c1f00006c801e08009ad0ffbd0800e0802e37001b7c806408016d30b60c4808a52fd28005c0804b0d00202080dc38d8280104080128f0098e0800a080008b02ce74816aa7c54802ac048a6001d29ddcac005411bfec003e08000a33091e8805408005b303065080065f152c002806a82400b69be078001008011a724a548802403798000060803ae5000f3c803018b22c00548bf20c0062418f48005e08048f70212348060,
  0xd967c025608005b3007e60808008059db00bae08048080008b310b7080420804bd900061c804004c8540020b831a4006c2e0a0c0006475df8005e548b2c00d2033d98001408046450003e0805a2c4b8c003008c21c01c01bb5ec0128166b7c006a1e73c8003605394c004e0223e0002401c248009c0806f4d00126080fe1c96dc00360bef48001c0800277356c40802008000e3072980814808000f108a930801282dde40018935b4400080800c5f03ab7480a2086837700008880d0080008902c718803e08001070112e480c408000df1dee3c80320800eb703efc0816801a1100414038d58000a08000fb121d7c8006080eac50005b8801808001fd008c588038080207700a418805208003e50113dc80b603bc38009408000251d5dd080147824b8000a5805840044080050900ac34806a629c58005a6fd4f40224,
  0x80135d04fc5080a401e218006008002654fb2988010080be21005838801a0856b3700008c8036083af3d00054881f008014e702f6e8802c081c9c70003b0805408006171ebbd880240804f2500038080280c5d9000241ffba8002a17b4f400660800abd09c318801e277e2400360a4b200006080676f00027c8008080365307c904801609a158001a69b4dc005808001a5090aa480064fdf28004a03571c003410962c0054171e4c00080800191019ffc8078334ebc004c01fa6403a8462cfc002403bcf4003e080139d00249880f0080186720b1f8803008002e300c6e880540824db70000b0800608011a513ecdc8030083bbe70001c4808208002f50800355015fc10006082b61b000204806e080a1750049d8803a146154004208197bd0008a0801a7a855c00305c609c00340803463001e6c803230e90000c408349eb000078805c05f2c0007e0b8294009c,
  0x178c78001c08001b1080069d008a01001a084e1e500007480280805e6900129c805c058afc001609ab90f000018800202216c004008022e5037a34800c040fec002c092376f00001c803a1309b000447448980130d202880056654604001c08006b90c93fc809219bc4000b40d0508070c08003f10a4640803c07fe48001a08879490000348060080002f165d3c80120800fbb01e77080060800065049ed4800a08000ef08001510f399100380801b550300208022692694001e0800e7d003c6080060a995c003c08d664300003c80262d6290003c08002390f0ec8804208669d900005c804e034e580058080110b0092b8812208001a32185048070080092300bdfc802608004d50565b8802a9007c4002e0801db3002178800c080033d01ac7080140805b790004d88046080a10b0013ec803004e15c003c8430840128081bd79000ff480a808019a3002d5c81a2527e20036e0805c0900d0dc800a,
  0x80095f065148801e37dff40050080125f33b174802e0800335019980801808016f9004a70801e08003b308003cb01bc85003008010850014dc801408007370090748066082bc570001c08042086efb3000044802e0800175b951a0802c0801fe7000ec8800402ad8000fc080017f0293288024080860f001a408030080285d00e22080a2080009503672c801808065c500087c805608001d30add40819e0803c1100073c84721d48a0010e0801e3d198bdc807e0800cbb001458803c0c6c900014080724300614880400800b7b0085c880080817cdd002968809408008e15a9cf0800e02194c006a08000d32316c08060081eb23000480811608014d50070348034dc33d4000808005b3003314800c0c14cd3000004805a0800d8786b75080a8298540007e0c9ea4005a4addd000160802573070cec805c468a6c048a08005ad005d78812c1d8740029017b2e0010c0b3d1800360427ec00200800713029a1c80a608012bf022830802c,
  0x2b80c003e0800059050968807850f55800125b79b4013608002650301688222080009d04f56c845808000e90bd7f4804629bd28002c0809bdd0022f0801cc4f668009608002a101ddfc8044add4dc001201c4c0000c08056d500b518802a9739b4000c08091bb000f34801e08024cd03500080042be1380020019f780018911f7800300802ff903107880ac083248f00021080782b97a0006804b9700036089451d00001c800a85da3000120800b110d80cc8012080cfef000648810a123a34007605305800300e34180048074f880008080e7cd0031d8803c8169100018033160000608003df0044fc804e08027e30111b8807c080004308005a7063f01004e080e8e1004614803207940000820804be301046480200277240096024fd00294085a8470000e881fe040234011a20d0b8010808033b9015308808e08070ab00021c802a,
  0x8004ff0ced3c80369e0da80002083cfa3000074802408b29c30000148004098dab900000c80b008016bd0943f480361896e800640806b41001b00801a08006a3084cec82b216b458002208003010382ec803208000d302c3c0803c0f01580018080bacb007718800408021dd000d50807404aa98002e0c4cec00063b57400078080321700285080c008039910003f080962af84c018e221668035a08002690800527011085003403a50c001e02c0100008988c60000c166778000abceecc00780802aeb078474803655a8c8004a083674b0004cc800a08001bb153e10802a01da9c001288e40800cc0801ad50914a0802008001df2c7fa0800a05412c003c01b21c00b402472c001416384c0046b43ac800c6612c6c002408001190db93c800c20538c006e083333500019080220802069001b84805408051d3017c34803cbd822c0054,
  0x80092f006d08802a0e205c00263e74b800a608dc1bf00006c808403e97c00180934e7f00000c80143b4c0400760803cdd002d60803e08002413007ac809a0330f000980814b330008c080a816649000d615873c004408003d1025d3c805408256f9000554809a080028347346080a223c094001e020760002c266438001c080043f0625b0801208016c300657c8036ccc9c000ba027dbc01d608015c1001ea0819c63124801680801b3701aaa880f80800ce3002378804803e9a800880d54c8007a0801e2f004f9c8036bf80a800723cf16400901442b4001204a600007c090d873000018805a0823383000d2c80140361f4002e12d77000120808aa30029c481760800bf52344408076080051b7f4d9c8078368b5c00f00803c89001824804a12353000580802b8d020f40805c08002f90662f8806493aa4000ce120fac0328,
  0x56d4ac000a535818002c0835eeb0000708060084e323000050802808000434a86208210080006702cdc08330110460005023bac0000a0800ce500674480260800a39002ea0801608005fb00f0fc801404a91400120833e15000908808a080305b015914802a085a80009601d32c00dc05549401700805ca70006a4800a080062b00787880200804cf101caa8801e080644f0005ec803c0bfe1c0024b323dc001608000c10d5fc0808008c68dd000040804016b3c0002005a88000460800821001ca4805a08000a708001070672c100d80809fb3005af0816a08003b901b28c80c428527c00920805f09001250830608058df01f30c80060262580036038594003608012af001ee0804614e53c000c080a2830023ac8018080e6c500014480240803d33014bbc801208005ab00b2e080260800101023a648004dda8ac009c1eda3402b403e34403580802fab00db848068080041914a1e4800a,
  0x429d80080147d7800964bb324007023b1dc00120802f05001e78802a09a56c0024080013701d0f4801a080017f023d38801cc0b6d00014320c4800f00800af10814588034296340019e08002819e77ec8104080007f02f9ec8006081806b000110806a0800e7531743c806c0800a391d2bcc804208044f9006b4080680800a750053b0816c0809103010d5880a80802bf300331882f60249740034080220f03af5c80c8123874000c08018d900103480288e9adc001208002a53e9478800208021c70030bc802886fe2c0008dc210c005201e8d00002081b9c500031c80c408019fd00740480a803065401863c595800860801bf70026248034d741a400720800c7300273080020446740046080283f000780801e086a9c00080e84740054ca3a24001212d298000c1728100012801574009a02950800a85a9a680026,
  0x8008c302b4e8804808007790384788008081604b0012288022101004002a034200004e080020b1717d48044960c1c004e0971c0002e92694c0014024f8c00b202194800d41a8750000a080030503a7f4806c0800c0b3541a481880802c93009e7484fe390de8000a08d99c002408006bb029484804a07412800c41d46c00042c66e04002c50200400400803a310007a480201b73ac00120801de115218080460800313190fa48006321d980054080066508008270027c100240800f43008f8880022aaf6c00be080002f2769d8809630a584004a0801181013208801045b5c80036080002b080075108c7fd001a044ae800040800b7b2c60d080902cfc100018080f72d000f60800c080052f2a61c8807e09abb4006c044d3c000e0800139080033d01c2e9003a37277400bc9941ec01801bd454024c08a124000a080013308001f305a001000c,
  0x80058100efa4805899d2840072080167502dba08038080334106e7d0800a90612c001e10d6a0001e085553500003c808408004bd1e8f4c8008a1cf8400300801c3d04d3cc8004046fd4004e06fa68003216f6ac001c0320340038084c90300005c801c080924700669c802624baf80048035dc801f6bea1b4014608007cf1d2bd0801e04013c000a08018351e10e0803c08006df16195880300818c2b0007c8802c02393000120800a39178874801c08084af0062f4800e080a8c7000bf8806408000353948f08008080009d3dd920803403862800240816307001ad0801a0ea5140370d572fc020c0806fb500fc7c803408008411fc41c81ca0849843000358807e0800f310013e4816c083ac8100051c809006bab4006c08003e5056acc8048162b940006082fec30000608036080946d000c5480020800ad92baa10803008012df001b50800c08003357628d880300800b230036688010,
  0x9025ef000018809603b9f400080804783024244804208081050001d88006080ee4f000dc480121ccfb8003c08003b301670080760803d1f005ab4804a0804c7f001480806a9a22ac006208002bd0073b88052da7ce40488080522702c5c48022051ff00018081dba3000840801433f8f8000c080030105ca80805803e3d0000e0809b9f008c7480d20800f951025b0807808000290800191155f61000c5409f800222d8c7c005002fdf40006080356f001598820e080000b1f16ac802608011834fc4b08064081207700040880720805deb000ccc8084082337700011480320652180004080ac93000390805c080358f000cf8800c0545c000100801f970058e0800c08001df00fac88018080042d0a8cd8804222833c004419897400a6080103f007200801e080222b0d35fc808c02a5240082022878003608013f91f82c48392b920e800300806fd700629881b6d6c7740036080215f0661a08276,
  0x8005a70046c880d463c8500006021ddc00700801723001d4c8020027e5401ae2bab0800120801efd0016bc80540800cf7001854807e080ace100b400818e43202c04260b21380004148e9000080815c6500098081660d677c0044a08ac4006a0800397004c98800617fb740048080092b2a1f14803275fef8004c08002a501cec0800e6a41ec006c0804cfd0132f4802a0806ca900150880120800617022ed480780800a850362cc80ca080d91b003810801a25a81c001808019a90009bc801c080015b043fbc807208049e1014f7080420802fe70365c480c80800fd3578a148040080085d02322c80140818197000194803a08018b321ebe0808a0805cbf02556c806e08001af069f5080ac0a816800b4080100305f6d08048b94a20065a0800061d7850c80080808b93001b748046073e9000680804df90007c08012080025fceac34801e08045ef000e6080400800e4b00cde0803008000a3080018d05e081000c,
  0x805f950039088028080009d1164a880bc0802b4f01a96080220809ef9000ef4806e0800067023c008082080ca5b000ccc82d608529f7000030845808079d900f4608022080002f441ad4803c080011b08001391cf015005607848800700f82380032295264003405ffc400c2cf82e80040af55e8002a2cd54c00080802d7100059c80583a4364006208032ed000c108006723994001c08001b1014c7c801e0306900042080064d780bdc80380528ec00300800067033e9c800c080810d0005548018b65144001e0b2c88002a9beb14004008016e100462c800e0839c05000068811a027d9400041baac4073a11fd38001808113db0003b8802e0803611001494801408002a10a868c802ec41148001858e858001e98f694000808047fb0045f4805a391e380006084214300007c8022080279d007248801e1817dc0030080032b24f75c80c6080010d1911008084,
  0x8e4608008e1b8f94004e08007516a6350802c2cd838007c0806f9b001140801e080025107a0ac806851119c00608cdcc40006081fd41000d7881f208216c100023c804c0800d1f0ce6f48038ae1cdc004677bcb0009c412e18002a566cdc002a0801c2d020730803c3117480024221550004e15e34c00180802add03f6e48002080040f16b68080120803ba7000e44803008007c90020bc8012080044f37f678802e0800119bdac1480908b36ec0416083a50009027c230004c6abac8008a0801eef00bea480200800515bd32bc816c080bd71003924812e080023b29c750808a02d8e40010080654d00c9b48012100013d1c96c8804403e7b00046a160940012088cd79000060803808068e100121080280da6a0001208043cf0008f4805c0800cc7014024803c08039a7008f14800a08006d3009cd8807e423894005408002dd0160148054080050b0574d48002,
  0xb51fe8004e0592ec002001aa5c00100889cd500003c80b6088261b000020801c05ff280144080254b000de080060827cf70003fc8002086d505000070803c08000bf015c58800a08652e10000548002a17b000004080e2c1000288806001a02800086cf748009c08001611ec7d080100800bfb4b2250802c085c36f000278800602606c00be0808231003f308078080047f7de800809e03df340082080005308000c580a2410084086f137000138808ca34a2000ae22affc007c080102100c114806c1b07740086255608003008006410576b882c802b3c8003207f894002408004191cc49c80de19c570000a44a474004e0801a6904dee0801e05ab040078080474d000384805a06108000500800151108560804e5e5a3c00d21e836000160800329093c24808a038b20015e08004c700d84c821c0808c5d002be4807012fcb40054172be400ce,
  0x8041bf000ec480a8048bdc007e0803b53000738808a080314b002ed4804405736400186ed24401080808cad00027480a0082895d00015c81aa826b18025408b3bf90000a080540594f8001c0819c1f001c8080020801b4f0568b480100807a59015a2c800c08162df00011480aacf36700336079d6c0004081454300063c800644553000123c20f4001e5911b0006e315494007008000b508000e50ca1f500c61971780008031768001c08e980003808001c151aed080780800fd303a2208030092b4000f630fecc000a0870d650000c0801e1229ac025a0800c5f001bd08058080015b014ee080b0080080f001c40803a02379c000c08001b1068a84801416eb24007c0800e750010148042080201d0f52508038081c54f0000a0800a212c94006220ead800462a666c02640800d8b0079a4817c30172c001c2d0cb4007a0352f00004,
  0x6cf540048080900d000264800e068680004605043c001e343368001e080703900c39c80200802fb30a33cc805808136ab000c24804a0800ae501a16880420803e29051ab4805408c5f5700001c801e02d2f0002a080063d8fe214807203f1580174080045d0113f08012080232f003c34800a0800a750deca8805c0800265022d8080300801073019ea0802808011fb3648f0803c08007795fad38803e0805f65000dfc800c12bf1400960585c8008a47ec9400280938a3100003c802a3fb1600042061fa400c008001a5079af480c806fe1402aa080029301a7d881880806859005c388004080010f036ea08018059190008008000891233b080640800989095268823c1037b0001c080dded0021488002080014b080026b00fc1500b40808da700c0ac800615b740002a080004f1ea47480400800a7f678d4480186d3f14007e08023270d98c080140b0f41500000880240800f4d1144f0803a08043a500471c800c,
  0x5b730006001c690004608680f900005480180800bfb078c0c8048080faed0001d48036080588d0017588018058218002408003c7030120802004556000545a4d98006c08006fb069ee083360801511007b94801c6f25ec00ba46b948000c0800cb5156f30801402cb28000a080052f02fe2c802c08002ef00991c801e0cf5e0001e080624b00048480ee02cb98003c08004eb022230807a08089ff00a44480600559c4003414e22400480806fd30071c48036080028100af38809808099d700020881800826580172102f24007e08007f70035e8800801a87800160800b511d2be4803c1416e40018081c67500008480b00800115168fdc801210001c1116740804208107db0014d4801c04ffa400de5929680026a3dee4012a08009250126d881ec92451002c4080156500241880020801bd91aa044802e080014b08002b301b16900c206a35400a0093b64003c,
  0x8013d9002b048178080100f00576c802c9134d4011e499da0007210803c00380acfe4003a6a0878001e08006b981c174803890c90401781af96400c6080230b016bf080740800b9b5e3448807e946a740034080501d000b3480ec0807aed0010848010080080f01f9ec8038095dbc003c082153f00053c8094bab84400021be1f80052090f6f900005483cc01c6bc00260bef90004608021e50101f480440800f0715db1480340800527087edc80ba081736f001260801408043ed00086880289b3118001a035dec007206c8b0002a08a832b000064800c01baf40066079c280036080156b003acc800a08002dd77bf68804a424e2c001c08d7e8100003c80140800377009d6c800a0800329322e9080e0080319908c350817808024af00636082525ba5d4002c0802b6f008c5c8060080067900d99c806a09231000980800469080079d004821006c0792e802dc,
  0xe1b48004c0800265069e4080a8081428b000390802608002a508003b9023b7d0030080107b115a3c8042080003d11d4c0804e0adabc007e0806c190037a880f0081534d0027f88052d188b4009e04133801da2a8aec013808501470002ec802e0e8d28000c0801a0300b9d0801e0801d1b0d824c808a180001db4b400c072082e8770000cc8008080cc1900040c802e1a7210001e0a79dc000c137c34001423fe24003408095b100081c802a0b5f38004281a95c003c0eb3d4001816931400960802831000660809e054ea4015c0812bd500166c82e25acdb8000408003fb021f60802a092e5c00181dac3c002008321b500008c8034657bdc00023dcf900028082fb0100006080240836869000078805a080161900ae9c804e08000f1041b08800e089aad700002c80a80818d5700080c80640803ed70035ac802a28c5c000500802f45000ca0810623d51c01b8,
  0x2479c001814641c0082080e2790003a88012080011b08001a300f12d00180801a7d003924803c3ae504001a080201d030ae88012080115f002ca4800a0801bd10ed0c0801e08003770064bc80360803127004278800208008230039a480b20800101291c3080a21fadcc000e053e70009c08001d303cfe8805803c648005a43f464003c16242c00625f6e28002208082330008f480783d545c0024080015102987481020823f8d0004688018080049d1b7bd8802a8e49f40060080064186937c80c00800347004d7c82f62a3b6801180805d6d0027d880143ccdf0002208034f10060fc8032109fb8002208000fb035ed481220800e35006440811803459000a20803bb90004ec808c0801feb07858c800a0800c73001fe0801804e7b0007e9291cc00300802b1300093c803e04dbe8000c080102b31928080420818215001e748010082258b0002f48090428154002a438d980008,
  0x800fa30010e0800c083329b00073880561e4b1c003601ce7000100801f670008d0801a0801a0303898480223fb1a801a008dcc0f000068803a0800a93004b84806eac4858005252026c0114031e0c01040800abd01e6f4800c141cdc013ed3bda0003a08001a5b96d84813a0800d130269d8801c0800bf5010e0080620800083d97a04803c0dc3cc00d24f1020002a080293f0180c4807608003cb00ada08090083a9870000c08078080016108002f502f7f100800802b3300217080dc17df180200097af8000c080994100b500804008006f10e9b80801a081047b005c5c803a08008ad1d4618803e08008590026bc80220803e23000b8880180801237000c48801402e4c00058020fd0003608002a10071dc80ba08007eb036150817607580c001844f9a400400801a4d001bcc804e0813ecb000d98802a0800b6f3771248044080007f02e66c80300dfcac03d8080012551e9e4804e080152b21fbb082e2,
  0x400ee400060809f77002a188032080210d00070c8036195fe8002a41d30400e8081d9e90001ec80aa080d51f0002f082d604d17401da08090730080b0800a0800f174d43cc800808087b300044c80120a42e8005e1e76a4000c080951700035480360722e8004808002817bb26880d208026f50888248192080006b0800083237e71001208004b1187b6c806c05e46400d2084a51b000150800c08012b9000f7880680463d800240800b5d165080804e080016f009bfc804c034fa4001e080118d12ef10804408001f30800257009749001e01e23c003a080127323ec68800c22d7c000060de8ac008408003fb0238d480120800d3d4b0768801e5edf4c00540862b2d00009c80c0076cd401dc0800295084b8480e448c8540048080b1a900024481c0080022d00da1c8054381ec400620f1798007c080017f08005170135f102a6080020908003b3018d2d0032080136d010280806a1eb42400381deb7c002e,
  0xde528000208000ef37e6148046025f08007208b2f4b00002480260800aed005648804c22eff000420ce2a4000e0829fe1000850800601c8c40006080322901b788803a1135bc000e0c26d8001c08005ab00fff0806c080b9ad0086b88014d64f3002b8084c8d10003e08136080025904691480920800d2d016c1080181d4da0003608022f7009a5480480801c7300bbe48004080269f000aa4807e08004a901cf20800c035f58001e080051b080079f00330d000832ad8400520ebf38000603b37c0032c3aa18007c08001ebab78f080120284c400446b816c011a080122b02297081c203d3c40082080016f0235c8803208003df0acb5c8076036b8800fc0297c0009008001b702c1608026083aed100004c80520451b001d420eb780066883c14012808e5793000014807cd16574008c08051e30136f4803608019fd23f2908022081ec40024,
  0x80560f007bf880b80801f910193f8802c4791100174080230b0f02c8802e08590630000b48044027cbc005208009ef01a40080180804d0f002f7080c80269c0003c01b748001808003cb66665880426f59bc000a083bca1000300802401d538001825e1c800140431e0004206df240004080a421001614803c0800f5b001bcc80ae08014210012008054080034700655882ee08038ff01248c819a0f1c5800a008000a7021c4881044c7300000a08cddf50000248006080033d0146a08036318dd40008082362d00044c804017fd6c004402170c00100800dc905ec5c8002080c349000578801c39ff000084080052f0117d88008080016f3a7fd8808e080416b02d8ac80fe8ab03001bc1197680006658bc400400803865057eac8072080004911db88800874e5c804140227f00076080481d03659480801f390c009a0807ea70044108036080467b01176c801e,
  0x9f8e5000d80ad58000140802345001268801c2c0be00002080575f0013cc80540800fd1098df4800408016f7010efc806c0800f2901a25c803e0803703000548805a0805b3d005044806608058d300b278806001a518000a080120d098184802c032ca4007e08001a501b2b0801208079ab00a21480042ef7f4005c08031d50023fc805a0800a97051818800408000671173f0801e08013ed08153481861f8a0804ac095dc01000010801c027dc80026080026908003d101d2f5001c08002cf01095c80320802cb3001df0805a04975c00060801381005a10803603db5c000c028fb4005a0803f3d00183881a808009c7318b28801e5749740006213180002c07a708000608003f1cabb74800408005ab0165cc802c9f94ac0054081fa390004cc803a08030df00ea6080080801bef00539080700800a21006f908192092de4016e7195500368080972b000820803c4e0458000a0649ec000e,
  0x1fa86c001c080102b0028ec8020080136d00a1fc80100207240012080063d003618800c072240008a080003d052074801e7d0f1000142413a8009c0801f99007450800602e70c0018080016f00e284806c080a09900b38c80480800c9100945480540807859003d9c8178080469d000aec81260807b350023b8826408000490800059ac0bc1003203db1c002210a088003c08002872e7d608054084fcf700013882fc025180005a037f34006608006790031008010080026903eb208012080a4ff00015c8020089581900006480160801f39008a90804e0805b6701c584806e0508e800120819c37001c5480180416b4002a026dd00024238e080078361618005203420c008408056150103a48074085e9790002448066141db8006c30214003c401db9800060803109029694801e08000c10800191099751004423b4d8000408144950007e080480800b5102aff08374080011507832880dc,
  0x4570e0007a20431c00301f6a6c005a214af800780822067000ed88052080a4690009e481e80809bc50048bc80ca0811ae50004e0803e0800f4d0479fc801208005fb08920080100800dd500dfe0802a084d22d00003c80180801efd0162b48006083112f00087080260808b5d000a34805208002a5005be0807a7937bc03be32b7700200080010d00ee30804685722c0056082b88002a0805c8700076c804605d6d800360806db10124a48014084892300007c80580801b9d00138c80620800071024ef080040683280012080074501727480121dda8000aa08004c10194ec800405cc7c003c08020c500a1c4802c3d855c007266365000ca0800c0b005c04811c6125cc00040807b770044f480020802141055c28806c037cc0010e01f74402bc92d93c0014025dcc03d60800dfd05bff880180456d8003e08002bd0d7834804e08175f3000a70802e082cf450008dc8050,
  0x1bae4c000a080bf6b000ae0804a0950b400fa607998015c01c02000022ff644001cd5b66400666374b800b608038b7005f9c80a6080023907a3a08030b91d8000b479225800b0042bd801800813a690001e882be0800d8115c7dc800c08070cf00dea4803a0801b73004650803c019fc8003e080d12d00164c802a0806e33001b6880541334c00034080156701e9d880020b74ac0034b9b1ac00420828bbf000d98806c08006790fb610805008299ad0008f0804863af6004000d6e6000180802f1101a670801a08001c9009e24805e1725c000180802c0f0036908024100013349a74880ae080007f08001196ba7a501920836215000048827e0800dfd028594803c082c4d100023c802a021680005491cd48001897b718000674b0fc00220800047048d088002055c3c0082079230002608d4ba90000448058080ba2b000a1480140802c5704fa9c8046,
  0x8cfcc016004db74000e3016b8000a08002412c3f34801e08a8ce9000018800205ee34000a08000ad0396c0802c20a51800ee080019901392c80240807a23002a0c80ae2d4ea8000206c9c4004c08004c703aee4803c080009d116994803c5e356c00da0807bf10127d88028a576c8005c441e20000a07b8f40066080122b0501c080080803b8102dd7080400800a7f00e91080425cc844003c131c9400da080006b9b6c0082d008019991737a08234080064d0024c8802e04020c0002032a2800360800eb9161704807c08002a1080038b016b5500fc2d585c004a0e94e8003c0a225000040437b8002a0210fc0018513cb40012081c3ed000180805a0804a7d00071480ec,
]

theorem S0 : RSFrame.seg 52999973000000 52999973998022 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041450455051155455555511555555555555555555515555555555551554515510511554554554554514455555455154555555555515555555551555555555555551555555411555555515555555555555555555555555555555455555555555551555555555455555555555555555555555551555555555555455555455555455555555455555555555555455555555555555551555555555555555555555555555555555555555551551555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999972991808 0x0 D0 8027 = true := by decide +kernel

theorem F : RSFrame.finOK 52999973000000 52999974000000 52999973998022 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041450455051155455555511555555555555555555515555555555551554515510511554554554554514455555455154555555555515555555551555555555555551555555411555555515555555555555555555555555555555455555555555551555555555455555555555555555555555551555555555555455555455555455555555455555555555555455555555555555551555555555555555555555555555555555555555551551555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999973 * 1000000 ≤ n → n < 52999974 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999973000000 52999972991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999973 <= b) (hhi : b < 52999974) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999973 52999974 RSData.cov b hb hlo hhi
