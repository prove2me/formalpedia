-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999885
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:57.862003+00:00
-- url     : https://prove2.me/submissions/27234c7a-2238-4302-8a63-cdaf5396ea01

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999885. Every even n in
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
  0x401a1000461654bc0024092f1f300003c800e080cedd000ca080100800e5d07bc008026275be4005e11a3d80014082f8fd0002f0801611ffc4001e0800e8f12dc08807e080004308000611b905500200e542c00063fffa000700808867006cc08008120970000c08006f7064c5880a811e37801921e6d9c0028081603d000c6c80c0141774033e6bdff804ae08650390000b4801808008230023c48060d19a0c00020800c9d01ebf8803c080199701f190800c086ea770000f880cc080035900d5e0800a8cf7cc003e0819cd3000d708030243490005a0806e2900b294802425724c001c03fe640096084ef5b0001508020080184d0f26f08030b2bd90002e03426c000c02ab3400b60d1b700024021fb8002209bf8db00000c8012080a4b90001e0800806011000040801f7508ddf8801e4a12c4004e080043f04bc3080482a1aa01634,
  0x2f8a0002320fd7ac0008080003b03f8a4801e15e5f000961843cc002808000fb080026b0175d5000e087e203000068801806413800340bc8e0004a0802485005854805408021f5002d4c8052080007154eac08036099e73300000c8080080187f012d848136083169900028883f008004bd010f68803c080017b080045d015db1002a02c19c00d20800c5b049ff8801e02ef5c0002080465d0215f88054120c70000a08013810a104c800e35960000060800de52b2dcc801808007c903a48480580801bf706ce94801e08014b700e448800e0800f29000f748054924ebc00fa3b4ae003de19470c0056028dd8008a33364c004e080003508000ef45bca900180804555000d18807e15935c00be025da00032026e94005a0801e9500efd880c624769400040800d01006bc48020080032b05671c80240822e9100008c805a974fc8012a0efbec00a216f26000503005c00018,
  0x8078dd001784805801ee6404dc47b6240294084025300023c8034035964003c080f35f0046448014080055d012ae480100800c5f2ca18c802c0d2efc00820d824000060d3644004e025548007208006171accf480260b15f8004824b7f8008e8780f4005a0800d0303709880120800a130146648048080b11d002fac801a0804aed001d60803408069c100253880020f937c000a0800d3d005d6080560802abb00d5348028080006b0492b480fe0ae72802b65a654c00de080042702058080d2080018500a17c8018084f74d0002f4813e0234f00066080411500039c80060b0a18000c08003b90225c0805c0800dbd141a488024080e8e100014080360806745001d8480a80ee02400a00956f400a8b07f8400bc82a9fc00e208002a1007c98801e03b5d4004a0802ccb033f388046080a8d70001bc8020139cdc0054080189d002194809c825884001e,
  0x7ae9280018081b22d00074880a8816c2801240c4b60005006bc0001980c42d004620891d170000c48042080024b032a2880ae08000970f1c1c806008001a51b66c480ac1000047d8a5b4804e05d7c8004e080448f000b64809808010fd005e2480162eb180001ed2decc0006632e9800e008021a104a2a8801c0821ab50003c080660802d7101634480320800853004c70803a0800337026214804e0800101124b00800e110104003a080394d001d1080667ff6ec00240837e8b00039c84521d8e5801a26532ec004e080012514bd88803208010c101686480d61752a801aa082014003208005030800679003071001e080eb9d00222480281a56bc000c03f3840026089d1c30000a08058080016700aa7080320801d3f01694c807205f7b800280800851007ba8807a0bb5f5d0000048088080027701c3a48002ae2ff0000608cf54002a0805beb005d70803044509000de,
  0x80bdcd0005c4829039f43c011e080f4030008e880260800773204fd48004080540d0037bc808038219c001e4db40800d06a87f800a2959d54010443cb140048080149f0908fc800a08000ad0572b88002444dac004608025bd0015a880a4056b100006081a53f00131c802408003d700e36c80940802f27000684805403ac4400060fc3c000c808007270463f080f40f5ad802f404002000420800c5b028434803844e3b40046080d9a90005a080503622c000520800e8f00906c8168080386f002ed4803e01df3002c240b1a4007201d8c80038a7aaa8001208000c7094114801e16236800100803a15001c3880fe08184c9001514801e080c011000440801608b762f00003c8030084289900009c801a066c8000042ec12800320802e7f00a0e4804c08357cb00057c803c421adc0068815f8c00185025a400480800eef00127c8006,
  0xc0e080001e29f62c00a05564f400601d5c2c006250f68000a008009590026408042080041b00faec8012080009d058c6880fc0801ac90011a080242687e8002c3b6200003605fc5c0042090b89f000010800602b99400fc44846c02bc01cb6c00aa01ef400084b80c480022256bb4002a08034bb0010e0803e2d077c007e08005290292d880241df5a0004e10a92c016608000970551b8805a0fe574000846dadc00a6065268003c08001a500891080aa08bdd0100004480280815f3d000fcc804a08170410001a8802a2b028c005e5ddd28006e08000c713909c809c080122901a0548082080001116995080140859ced00002880ac0ad97000320812f4f0001e480580801625035034804aa6e33803ee0800fad00dfd4804e05ce50000eb41bac000a080025f031140802002d380004208038d5004204801c,
  0x8004cf01f39880381730f80004080058103bd60800c9aa2f8009c08001cf026070800873c70000a208057470014b48070088318b000144808c02dd9c000603c878015a0a41fff00000c81c8080013d0e9afc80840801a030028ec810208009a3006018811008007ed18ed0880241738000006080156b022964802208001c101ef30802c093568007e8d04ac02b608000a702e53080666a5114005608003050061a880580801a2f020658809c080079d05757081aa84966c0026080a1750001d0802408022ed0062388012140114008adc35700166080f0170044c4819a31b3d000180800e6b032bc0803a0801d8705553c802c080074b078be4801c03b15400020800aab0b82e8808808005b3de0738801446f00000a2714be40064080181d217e3c8002082830d000f1080401fa4300048080b2f90001e0800c081994b00094880c60c5b5c0084080503f003414825414bffc0006,
  0x8000d308681c807004599c0060058b3c01d601cfa000460805fd50189cc802c08284b70000a481c828d15c00a69e2b6000aa123494021aaf26780042100dac000e0855f4900015882da08075eb00062480600800b2d009f54805402b98c0002083cf79000178804208000e5080022d0d8875004603d518002a080065b0a96a4801408a86bb00007481e653dd400004080bf4d001368800c084b043000060810a0801777006dc4804608000139bfa008072080006703360c8036041d30007a0ffb2c0030046f84003611ee1000be058a04006049851c00f6ae23e800320800b47001604804c0843a0f00030c8050080047f02cf24801c08006df16341c807e08005bf003bb885780800e2101017880369ea3c40028080465d002bec802c2c68e4003a08017b30106808014080316d0069c8807c0801079004f208116080068501de94806c080263f005884812c08001df08002770335cd0016,
  0x8009350064d481dc08001b74df95483b49e5bd4002e02c9a0002c02f75800420847dfd000134800a70a61000300885fe5000090806227ebc40016068be0014602ed54001e143af800189a836800161c0cbc005a080010101aaa8801418c76000280800ed50023d080861013a4000ad19b500042080116300c81c80360c6d80007204d5d4004e080004303a200826c862b08001c08307ab00015080a405fea800160809efb0011dc80963a2270000e08000d308000f1031a2d01fe1ef628028e163e8c011a0bf938004c081cbcd0000f0801208df90f000054801a08019db00bdf8801c0800bcb001bc0800c0804fd901486880123678fc00300892f710000b48014080c13300887c8082339438000c08001eb0dcfe0806602b3d400da08cc200028080069d5df2d0800609fecd900000c80c0058764000e080bbc90011c8807e,
  0xa1e5900008883b40009c080429d01aac882525d5b7c000a080128f0303f0802a0800dff034e6c8012046d2800140800a491586b0803a08014cb02ccf4808aa492f800840800fa10122a0802a08009f500b994801a4003280060442dd8001c080f7430017a080a8080015b013470803c08000d30138a88032080346d0896848016080014b087a98806e02890400300803c1f0008fc80040fca2c05b4050404001c243fe40008805bc4001c0835ac70005f4801a08187ed0005a8802e080002b08001850e739d00680800853054314807c080060d002e8c805a06fe70003e7c847c003401e804007e0818c010003908038084b72d000040805a080050b00bc8c80a808401402562d4bf0019a16e89c00160800a6f0093f0802408a25750000d880140800083031ac080ae0802cad0124c4800a0543f0000613cbcc00060800f95175ba88012080e567005dcc801a0801feb01696080e2,
  0x28d19c002a8a34f80030069ca8002a0d80b400a808097cd004074800202ea600048619a50000a0810ff70002ac809202ba98007c1315e0001a0afec400dc0800755037bcc81520801d4b1866d0813c0800067080011504063904c2877284003228dfb00030563ab00022ab9f540068080079d00ea34802404be84008a0360e0002e1a26bc00740806ae70009448040080010f03738c802c35392c00469716b8000c0800b6f0f52e0801408023dd003c88808876996800a80800869256de8812c08147410000c08074080443f002948802e08001b70125ac800c472adc00560801867040b588018081e25700027880120e19ec00b441d41c022e08001fd080022308c9e1043e0834cc300023c80c60800dc726cb48800a086eafb00009c8032077ea000160ed96c000e080103f00b8a8800a22c70400060800a5700376880ae08021970009cc8006,
  0x6c5cc001608000f105098880681dc698000a051a5c0026080d2a7001d98801e080f02f000134801e0802543021cd0804e2b1f9c0012080067f00c47080600800bcf7e75108076080158307785c812e08008e90066888094080017f08fee0801a2a26a40106129c6001ee081d55d000d4c81aa08000b509a010835202385c002661ccc0005e62ffc40014080886700901480340ebfbc000e0802e5b02e168802e127254005016c16c00102838cc00f206e4b800600801d990099b880c008012c1000e3880ca0800493005874803c01b8340048081544f0011348006ab9a50001808001fd12654080140295d80258080380500206880cc0805ddd025eb085aa23bd04004a20bfd8000a28d7e4004e0800b930f64c8800c0298e0007e08002d70217a4802017ac640046080067f009498800e44461c004eb120e000460a17e4006c,
  0x4e1f90005a0800115080020b1293a5000608040bd002890804cb03718007a0800067b4782c806031715c004c080a4e10022d4809008ae7c300005480500235fc00040804ffd00285c80920b83c000a0d6ed80025408020ff0027b882c405963002b202a26c003a0800dcd243a38806608009050112d4800209d8f800040800c950a78e0806008035d5018720807e08001a534713c801e083390d000438806205613400480801979004894803402ec7400f8080011906a93c801e081da5f001540804e78ef540016080051101d538803c0800c25029b8080320800761119edc80460800c83004a1080140925627000028800c080356f064510806a080040914f4fc802008179050003d480ca0672a800de080a2c500051c828e080006d08001253683d105e80800c89041a0080180800dc70015f0805a01ae74004437f5d4000a10698000060805507000b34800208000892e8a10805e080010db59524800e060c88005a,
  0x8003c707ef88811470819000e8d7f2e00008910af0007052bf90009c2726e8004a0804de100ec14804608008270278888336080079f00c2948114c64a1c002a08063b300b0d080b604af6c005435086c0042080085f21479880240800095028e10805e080266f014e4483260eaf88003008089c3000c888090080029514a688802ed615a400d80839d610005c480140812d6f0003c4800408000490578f480660801b4f00ca80807a48fcd400300806d39005c448058bc5d64000c0800191068484802a0800bb919305080207c78d0004c1306c8000205ec9c002a80eca00010080010f02f94080800842e7100004080784f95b002b8d3c12004b004840001d235fa0c002a08024fb00094880501ba5880034080042503bd008068080cd15009490802208023dd005c6480842045ac001e08005ad8e4b3880060807897006c84801408140590001048012,
  0xbd8b4001c080004f0dac9480120800175040dd080120800c6d00852c80663a09800026a0672c007e758338001815914800160b4fb400988d9754009c22a12c002208b8a95000030801220d924003e080008901d9b080ee0800da33170f482d808035510030ec8064080037102055c812605c430002a49ccec004e08008150bd9008014080d685000128804808003050151b8808a0810283002834808820c67c032a080148d1dd6f080a268a4d400181e39b4000e0448c0003627a30c0028029814003208bab0b000020804206193c00360800fa10dd7508006080629b0007b4800c07597c002208000490c709880a414c180011e08028bd046a3482ac4c28ac017426f82c0008080001f080052f07837500365ed1c80016081aa4d0000e4806e0801445000f808060080d0810008c08018080042d017690801eae9c34001208067810111b0800c,
  0x441b400d20592b000543399a8001405fba0003c080031d004e688034080018508003b901fb010038054d3000ac080092b05f7d8802061f708007209f404002a3d61c0005e4d8c74003608004c1188928808c08029470080808022350bd4000208a9c800283f83580062080026901f2bc8016ace2b80078045378033c9aaa90033602e2240008080038f0559ac809c064414007008028d50bc99480780800b235306c480843d410c0138039c6c001a0271a00072080042729eaec804e036b60001c08000b50800119501a6900080804627000e7880d8081572d000dd8800613f02400160800257080025900e8b10020525c700130052dd000900809b59000bd080560781dc0018069544001e08150610002d8802e0d395c000e08020650f1960804838e21000180455e000660da5ac02ee080244309af888216,
  0x801f0f09c6d882b85251680284099e025000020801e08141830010b480340806bdb001a94800e506f60000a0b292c004808005d101ae8c803e08000710acdc0802a06e1d40060080546d0161fc803c08039fb00af3c80a8d9435c003408005ad01782c801e080058100474080847a41c80134063010005e086beab0000cc815e0800773080079f002189027a030e4c039e080232900087880a6081b1490010a48008081170d0002b4800c56a89c002a08100f10042a0801c08af63700007880de0804603000ad4802a08000ad0182888030081e1af0000d88024312c30004aaa1e6c004608008db008af0801e03020400620800047046cd0801833aa6000420802ce101a39c80c60800a638c4130805278f99c009808005e700fd4c8078084f15d0000ec8028dd5434006c08029210007bc80c8088aa4900010481264e9dd8009412df2000bc06993804a8742fc800320801ca500433c8010,
  0x810d2700035c80280275c400020476c80010080d6bd001458807e08012bf11df0c806801de6c0040926ff400500813199000ac4801008013df0052ec807e0801ddb003270801e083a0270006e480381c69fc059409e99c035417f7dc00040e7714001e2810d0000e517db4005208063c1000870802c02b438001e0bd6cff000004804c033504000c0edce40042080095f0019f8801808003b3486468806205f8ac001603a4b80008080631d002a58800a081bacd0001a480140801b9d00c9f4802808002f90133448054083bf5700009c80080800c6123312c80241cf8bc000a080058f054c48801a1f07cc0004d71564001a0b54ca7000008805e097404003808003290acb1c805808781cf000024804807debc007e080001f14910082de08005ab0044bc811208261d70001208038053810002808003fb3f65a0801e677d540062b993200064,
  0x8008c3d4a6b884300803259030bb8801276263c0066129c7800800410d8000c0807a2d003d1080181e904000060800a6300af7c802805949c01804ac1fc0236933238000a0a10c8900000c808c084d5e700034c8028086178700011480060805fcf000c30802a08006a1006cb480020800be92ba2b88060634d6800700895cdd000018800808231670002088048083765b000058804c0804061001140800c370c08000208020a111992c807e50c618016c0800b4714ff1084ca0d032400540828ebb00043c802e080004704ab3880020eed540022a14570001252e0e4008a08034c908b308800c2d6660000808011690084d08084053768002408003970089c0811408e16d30000388042080027701480c80a8080f3c10006ec804096edcc007a223f1000120cc3253000004809408121f700030c801e08051cb0003488018084d0ef000408800608002090134ac800ed802300042,
  0x534cd00012237364000a080eee10004388072349854001208015370010b0800208007c3004c4c8006080004308000a70490c1006c3f0398014e9fd1f402d01dd87c00020b6c83f0000088054023080002a2e2aac00043cfa74001a080006508000b33eb1b1000408010a308c628802c08019b1009f50800c08003370647f88048080085d002ba880120808eff001f0480040804c6700f1d4800e0b13e0001808170bd000e90804e0800d03042b4480780802ba90262b480a025d6040284070ce4019e0872671000020802408006df032e18814e7054d4000615d9b00014b4ba28000402c64000189a0c5000080802cad000a00812c080e287005488808208002830067d4812e0801039155d6880c0081e8b9000088801c0804c550016b0801e08020b100d35c8024080f2bf00018c80cc08dbce9000054800c0800139a2a89c804e080033700d44080de0800fd1077dcc807e080060d013b7880020ff2d40096,
  0x804a1d003728805865a228001808dc42f00001880063a99d400565559a0004608014b1000c2480143d393c00f4406b84001e08156c70000a88006080df4b00069c8018080dc270059348042080020b00bcb88068081236500053880f40800a7b7a1b7080320800611016eec853e0715500194086d2d9000038800408224e90000c080061d4aec002a080003d03c1e0809008018e5047dc080060675fc0012080095524da708078085d08f000120803e12cbcc000a01a8b0000e088a9610000948012715a90003005e8d000581b78c000864c940c004c0803d2d0084548036080fe69000990805c039628007e08058c701cb4c80de064540001208005fb002d64812c0283fc0214081827b00108c8138049fa4002c66258400ac05cdb4019208077cf003708820a080cfc50010ec8032082a200040228a20005008103f90001c0800c08167ef000cf8800c,
  0x89e5c9000020806c0804a89002cd8840e08004cd43773480dc0a872c0006079548007224fd440098080003d080015b03df050192080832d00031080060953991000034800a080af00036112a94002a080b9930003f08006b4704400120805b01015a208032d156e400060803517000430804017187000240ede28004e0807ed30012e480b4043eb4004211cfa000668384ac00aa08000b508005cb024f41001c080047f1e7ba880ec708dd0004208074a700060480124b97a80016b32fa4003008003370198e4806e1a8ca0000a080501b00fcb4808c1d208401c2080199901bb3082a0083a9e500023084c8080f3af00392080962b234c0040080043f1c87ec800608029ed000c4880600237a80054080074f708c0080601fbe40004894bcf000120f12fc00020e8628000a795f9c003802d454001801f3cc001608289af0002888038,
  0x7c0300030080007f08001bb06b3f1001c06efb8000c02e0e0003c760cc800180bd648005401a3700018080107b3131a0801434a7b8005205f4fc004408002b3152a8c801008001390b42f4802c059b3400060801843005ee880160bedac00780802dc50045248044336df4006408e568100006c828ad6ae58000a0804205000f6c800e080340f0025d8802802cef800080802813000fc880be0815b770001a480124f9e18004808019790e17f8813e08027a70bc85c821204301802aa0a0c440054081052f003b04808c08001a30ba7e4802e021048002c0800e3b00782080280801433096b10801e08003f1a41fcc80240800b5d00e04c803c080e14f0001a48014080007f0570948028082ec0300030c80620801b73002bd8800a05034c00de08004fd38ac48803e080068500329c804208d9c4f000038802e0805623000d44802670bfa0003a081aad300021c80201518a40186,
  0x80c13700096c809008002ab010254803e080008308001df0533310018086be510000808004083c205000288800202a7ac0010106a9401c408307c70001b4806601c00000d86d0010004004fd10031a0800241050fe4802e08003df0b81408060081f421000780802c3b4b48002e0800ffd001af4800c1c7a6c001a16fb8000281101f000060802ce10009fc8054096146100000c84ce02da200056080123100196c80543ce2c400163f98a000080801aa700649080060800fef2a497c80be0800d3f50e278801a08002830177dc800c0bb6ad900000480100804c010070a480a434ea34005802bb9c00181c2f24002c0802e5700189480545aa18403a0080630500837c800e37af38007608003732f93948048a5cbf4003608013ff001410800201c55c00120aea2800dc080bb6d000930800e08011ef0015c4800a0800e95021d208062ad4634023408003133315a483d2,
  0xab6a0002229fa8400025d6de800c608000d31478bc8024092f140082104880002a083ecef0004ec8018080035f17c0f48038c8bcac004608006b9045600818e95dfdc039c080034700b62c81240801a2f0a0644810a08008f51dc7708046071b740014076264003c8c1874001608ea809000018803e08878c020e080a6c90097e08030082c75b000300801808018d7001050802008095b70006d080180f10a0003c2a2a580084080016715c52080040805a1100028880140803a510018d080be14198400b03ffebc001c082fbc00720702480002082957b0004cc803a105e40024203f73c028c3c42fc01a608005ab01d468802207efb4004808002cf0742d48062080005308001371157c101d8080003b080004f066d5101d0080250705f170803008ab30008808000c52e83008006083377b0002348032bb7db00018080044300e8608004080b8c1001c388006,
  0x8023f906516c803208004930072b0803408284870006a8802008000c10c9218802208197bf000534800e0808c27000628804e52eb6c003c0806df701237c8018036acc001802c80c0006080a4b90059f8803ca7c2f000d607932c0050080265900852480b82021340060080770500606c80f208006170025d082347014880234068c80001e021e3c006a07f890003208073ab0006ec801012c5dc005c20d6ac0012088427500005080a00800d1f16edb0805c200ab8004e080556f005ec480640404ac00480800e870128dc801e08006a301a028808a2a0d1401a608060bf00dfb8800c08046cf00a43082622c3d6c0078088974004e08001a50eb920803c1edab800f608019b5006c5480ce035ae0004c08005a716816881100800f6b0058b8813c0a4a90020c091df8000678ce840022974238003cb514f000320805c7d020f148006,
  0x800fef007be8800a08003975ff58c8068080f7d300124c80580801b6b000d14801215504000120815f0b00033c800e11a980002411838800360800e8f126fbc80600801ead01b8e4814208001eb013128802c9c14b0004008003713fcf908048720420014008117ef0019a0850a11c86c007208002d705cca880b408016bd03a1c081c2154aec00580800119011cdc801a0801639001f78802a21e7ec001812acfc001c33fe7c00060bddb0001e08501f10002dc804a02834000160930f8700000c801a080018508001cf06ffe10070080091d0f4500806608000df0fc9fc8008d4e424001e0800dab0065a88064080127900e16080240804f490003d8802c08011a5078880801c0800191d6a088800e2351b400b20808c0b0011e8804e02db7c001e5e8030000c0800bdd033738816a0801159081ecc833a0801c2b01437083ba080066500b27481680b433c00064653c0000c0557b8008a,
  0x20acc004408021c100904c80161ac2e0001e0c8a9c0092080013d283a00807c08059ed000a688048080058f07c158801e0810489001ac4809008016070045cc837a0a35cbd00000884b408325030006c080240803cbf005ec8804a1f306c001001db2c005608005db3b50b8802227a5cc00020859ff9000230800a03357c005a0d9a58003695394c0018080ecf30043748048081bf29000744802c04598c001e0c3178001c08583c300003080600803347058830800608002abd42dac804a291f7000240b4418b000008805e0802867001164803e5a1db0000c0bb108004c08003f5d7f88080660804945000834808a3dafa00092081091b0020d48076087b1270000308020776890003008000713d967084ba0801ad70adfdc82040880a5900002482d24ecb90007c081d1cb00136880120801d411888bc8008080800300dfac80280806737002d3c802c09137b500001c802e08038d50014a08014,
  0x42d6c000466096c0020d62cec00220c61e0001a08004cf14c1dc801e0b311000424cbd3c00160801feb0ffe4080240800e87001de880420212940012ab93f00024085770d000048828a0800fb516407481ea8a2ee0006e0805a0100298c80540803d3700560c8034080045519dcc4803208013670bbcd0800657a3b40004080002b3eeb3c806c67dfdc000208344830000e0804630699c001408031d5002be480220c97c8002a8dea3c002a08003fd00f54082cc08bcd9d000038800a08abdc000e71760800340801bef17d0f0809e2d54dc02a01d5d8c019609de18000e24b4640024416dec004006b064001e2ebd68004408006f1002cc08064080003d080007f03f9d9008464f95000440802f83004c4880840ba160003008002e700f98080600ba44000220801b830251c4803c08009ef7eed54804869447c0030,
  0x1c8d4c00042d8b2c00060f276000263759ac002a088cc0003c266ee80012080bcf30021648004093218100000c8012459c7800a80801349002d48800608021410076a48030046fd400060882c37000030816a0f2e7c00480801e8f01969c809c080366d0014fc83e80800aed00384c802c08000bf0239848046080011b020fa08006034dc40054081e209000d1481a41c1bbc00da01f4f0002a0804b3100277c802a080006d04f8e88004035400005408002930b7e28806c058980005a0bef14000801b484009a08078070054a8805008013371638b8804808025430037e8803a080009d1d2d1c804423e54c005405c83401000802c2303e81481700eb32400780a61ec006402e6ec00fc08022210176c4800c0809d9f0058ec807e080015d0800239044fd1004a08020290041ec80de035140031204e6c4010608000e3906e70808055aa500012,
  0x844641000114805608004096d515880880ee2780018051c1800140eab2000b8080398300111080ce0802c590057a480ba7080a00256081bfa10000cc802a046320006c0804031015a088066065f04028808155c3001fd4816e02f070014a0801ca302496c804208000ad064ed8801208001af00a4348006080085902a58880266223cc00840801d7b0027dc805a08022e5010700801e0ab9d4001c4e62dc001a080170900696880426289fc0006032168004832c88800d00800821011c88803c45696000020ba55f3000004800619639000420804f6d0067dc804c56870400f008005ad01953c81e804f7e403a8080993b001a8482c4149fd4010260ccc80040a46328000608c6c7100003c8020290aac002807dbd4006208016090018388004022980005007712000823a251c003c0800d5501c80c80248e722c0014,
  0x5f81000342fa82800b40800059056f4080545612e800260f0cc400240804a8100f46c801e080049d42a5c88156080631700042481f60799b0027608014e30f16d4852e032ce8001a089309d000034801002727c002a13a640001a08002830db3ec800c08003d77f71148046048fa8002a08003010065c4805008005934de7cc802e0986475000018806e080175d001f9c8022080018d1bdf388014080060d2a5050805a04b29c002a1393280018080008b080032b0bf259004c697980000608030a306de848068080040701139c804c3d83e400680805b2b0007cc816c07e18c006608d6e9b000078800e0800f5311c4dc8012115d4800120802077018d94806608000890885f880605355b8001e5bce34042a06634800300800b8d00754880920571cc00640ed7bc000e1a5cf00076080d7090006548020080346302f12c80660ac4fa100000880060801efd06d754801c,
  0x8000e303a5e88046085491900003c862a0292f80014080240002a0806449000d34808e1ac3700078080006708001d303c8a1001a08306c00220ee4b8001a08083b900df6c801008083ed002b44804e08004692326088014092178d000010802408013eb001b6880ca189c3c000c0926f4000cc2da8c000e5978a8000a0d2e94002061c81c000408000df0164c4801a1465b8001c080289700bbe080320c412c01141814bc004208000df01c7508184080e66300226880784639380728080013d03b858804008030010011888024080116f21e940800c02f7a8006e081fb910001c4800ab07378001e06ddc40014063d9c00280803e3302d594801a0801ad511515080460800c310a272c805c08008ef00f26c803c0806e0301db3c8004080018504890c801a08009770554d880280811ccf0016f880020805d550003748060080009d08000bf257b95001e080483101bfe880340277e00008,
  0x2526c005406b9340008049afc001208005c900b98080101a4f60001e23358c001401b2140024a0c2ec00282891dc000e0811525000748802e08019b1006b1c8044081c58300172c804208093dd000ee0802202ef74010801e024000cba5e440050080475d02daac80b80feafc004808009ad00f30c816a080092525d800809c080653f00023880420d66f406120802d1f001be0806028c2a0019e0800a57055c4c8022088ab8f000060803c08002ab060588801205a3840078080005903de3c80023fe690002e080083f02222480360800595007908804e080543700936c80081bbe54000c080dc39001c84800a11bc500066080f7b10001d4801e5f9bf8001408023290014808030538360008e080047f00cf9c8042080007f08000d329b68100a40a46383000008800a085a04006c84e70c000808022390272e4808e0800c73064320809008000bf08002c5065d0101dc,
  0x3307100034080332f007878808614bf64001808001c900947c803608042c50072a0801e04c2dc002a3c8cb0003a2a5dcc002432f07c0020080871d0016e4801c7ca7fc0032080266f043a1880840801777010bd084ec08007270b17d880a80811b810008a8835408001c94e3860801202c9a4001802ed8c000a09c6b2f000018808c0d55e000162c27c4007808f62f5000024804e0302b8000808016f9001298800456f73000cc0802c590144a8803c0808341001740800c080010d02ef688012080862f000624803280afa00010100002b997080800642a89c005408003a9006444800808027350775cc800c0802fdb0046ac8030286ccc004c080199700eafc805a01fa88008c9ba2600096080e61100095c804c080609d007d1c844a08022f706229881d618c35c03700800f59011fac806c4c6a1c00300800d7900219c805008416750000c4805a33aa50000a,
  0x3e310004408018ad0f14088106080206905b50c82f6080401b0061908288842d80000c1442a80052080cff7001404801408002e752e4f480f60884f0003a5b5eac00660800e211cb33080500826dfb00019080160810c3d001584807a08505a3000170807608075e50054b4801408016d30127c4803ad5d42800120d626c0002098300000c0803871000d8880105571d8002a0806ef90043bc800c0a778ad00000c803234c2c800c00436a8013005b0c801440800a99003ff080e608007b50704bc8048080075700232482200800fa1008d2482820800d0f02d690819a08059ed00b3248016080042d3b06d080140800fa729a0588046080008308000b30222b5003e01eb20002408035c30100b8806602699c0006083506f0004c0802e0a18bc0014080134f000d4c801c080317309e43c807e1d92f80048080006104a718800e0ffdcc002e0803d0300078080bc080100f051a5880dc080009503e1f08050,
  0x55e354001e832a88001a081132700040c801008012530089948062080f595000350802a080021dc9d45c803608006f7006350801808074b900796080063ade7c0018080163d000cf4806a0811695004c50800e0855c1900003480841a9654001e08001d301c930820803462000440b4e4804d409a270022224bd8c000c0310340034080115f0e268c803c309804002615480800120800233006d9c80124f4d20004c08dda43000048804ea0b3e40030081468d000654802a081bfa90001c8801a07cdb40018082434d000a848046080045d2acdc8806007da480018080060d027e88803c0a76a000240807b17001368800c0800c9508ef80808c04d3c8005e030bac007805e7ac0006122af0006c520908002c36458000100850183000360807e080085100acd481a4c8400c007e080025f0e3ee0805c025568006008008e1003bc8804c,
  0x8005510031e080740800653368f1880c405373000720805a2902c9f48036245b20002a0802e570294e480560803b11003b6080041f1fb8004e2959bc00080807267000ab48040080268104c8cc81ca083e88004e08c4997000014800a080153d003f4880840313200012080005308000d3287d3d004446127c001801c6540034080123100798c8024080badd0001a4808acfa68000b4080005308000c103fc1900d40f28f00220080dd870001b08038036740009408001616e191880600424680042080285d00d14c801edafc2800260809fe500034c801009a92c005629270000720800bfb00255480b808030550977c4800e080120d0191f0803a344f7c002601d3f000900fd4f000d00812d6f002a30807a49450c000a0804ac500604883320801ff3005bcc830408007c3115fa4800608003a905a63081bc08012fd3afc3881e609f17d700000c800c080001d086394805a1e3480004e,
  0x81e7b500051880280869ccd00004880320886dd10000748010404c6400540800d3f016be4801208007f7002da8807e0801d23000e64800c08019a300173481200800cf116548c804a91c1800100476e80005a1df52c00028635a800543a8f20001e08098c30001dc8004080148d003474800208001c901394880700c6df800c83f4178001c0800b1b0078f081d0080239500665084500800281029ad0802408a788006410566000300800335010f808048083e219000150803801fb8000d20aca4400704cc5b400c008020fb003c54802c080ab9d00af2480400800d0f099ccc80420a0da0000202c86c005a127d980058080ecf5000b2880d4080038f01b0d0804030a1d001040804ab1006208813e080092f002d2c81d40800b6f00d62483ae080b6590009f8803404eba000180802b99029550807208004ff46e3cc803ecd1110002208001a3080064d014455002c08019b10030a4800a,
  0x814917000c24801ebca858002608018d105c344800661f4c000180804df900317080b4081125d000478806a081073f0003cc828a0407c0000603469c00362d267800102747e8001a0801843000b2c803a849300052e695e2c0252083dce1000600806808006791581708006080010704010c80160806c050217c8803c0800265014280800e1115e400962a545800061342dc003a080075700e1d880361ddc84001a08093b500f778800a0800281080065500e28d002a0809b3500af50800e0dbc8c00060813e01000988800a083e36b0004ec801e0800eb100d09880441000043874d50800652ac0c00600fe34400460800d552ada2880e608007510521d4831e02e7b000840801d990016a8857608045f501333c803408002a50065f480140808ba3000d34801810600c00b80250ec002c8622f400340464940006c28da0000208000df080042701bf15000a46b8580020,
  0xa922d800280801d71000d688006080279b000d448002029338002a06c284005848bcdc015e08355b50002f88004afdd00003208012df0197a4803a45d9c801320803653012504802a080006708000e30926d100aa08007bb0dd37480c608c3b0002a274c64003608f63df000010801060f27000023f44fc003015861400721bb258000608024a101fbbc801238609800480894fc30000288022108a5c00440765ec00d20803c35015da880c408072e3001bf082d60807ef7000d7480600800115034134800e0802f110075b8804e080027792506c8028a3994400420806f4d01c2d880929b140c00360800e59011b88802a081177d00010482b6080a37b002298801a0801c99049214825008000c7019b24812c0d21ec000608007bb03ebb080240ceef8000808007c30ca77880660306ac00180817ec3000284800a0801e6d00f2e880140965e00004080035f00559880a2,
  0x800f95010b0c805c080015100c5e4855e08004695a9320800a083be8d0005348012067608001208001af02943c802009673c001e0806cf5001558801608001fd050b44802608154d5002890804c13d718005406c210002a9ad46c00060800b2d0103b0804e20b74c00b678be28017a084eb6300003484026075b0002808009354f94a080060800d2b00bf04800c5fce8c00062c51d00020080059f6f4c30801e02f38c000a08556f30001e0800e14536c00100800761dcd99480b602d608000a26fd0c002008011e700219480580800fa710233c80482ded9c0140021fbc004262d4a0000a0800abd0a3d7c806c08003d7009a2c80cc42c50401f40a615c001008185ef000c54802a0801fb5093300808a08004a905793c807281646800060800dfd03b6348038080b65700027480309ae5e4001208004cd005cf88064080546101af40832a5a201c01e2,
  0x80088307f5c4802208259cd00006080140322b80004080280d00d8f080a20803a79057b7c80421b2538005008008410edc38800a22f524006205abf000ca0fcbac05940800b8932efd481280800fb30029b480301c808c0006081042100021880460820ec0006c818a000f80803209030d10800a08bba4d00009c8024080efe90009cc802c112d14002e08001cf08002830838210018b41650000208012791ceefc806ca57b8c003c08010bb164bf482103c75bc00a282d678000a07476c0030080bc0300693c804a080021d019d5080580812017000a808132080034737e7ec803802431400060800223205c60805425fc2804500882580036042dcc000c068dac001e02b0d8004c01e0000050080008b01e6e0801c08003130381d8800c11b6b0000e5c333c004c08018df010284806c03a4f4002a024db0002a08002ef0912b48024,
  0x8d5e00028080658d000ff080f21e7c3401982a4f5400be1665c0018e30349400240208cc001e080c15b000b60801008016d90859808020b1e740000a01a1fc001a0800ce50ed0e880100800b3f002f2880e40742500014080094d0021c8809c080352d0367108172080045d1ec57c80cc03966c00b40d953c00bc08012cd0063ec80703b64e40042081acdd0001508006203f7c00ba1f5db000b6940b2c02265158c8000208016250147c48018080009708000d3029ce5000c08016151863d48012793f18004c0802803002c70803808015430049c0844a08005f300bddc80f00807f43000284800a080083f002a788066080732b00155480480700ec003c08002d70094ec800837eb8c004608000f13ff8b8801408015b51efe608030054640002e0837a1d0000cc806033a914005008005db003b248004080358d002ba480360803acd00ff30800c0feda8004a,
  0x10d3a4000408005654224b4808425f5e4000208a5b3f000020801665eb9c002c080a6f70001dc801e0802b9700056080240803d03016b6880e40804b650082d0803a6404c4006208097d90018c8800c1800007728080808ea11eac000c74d444048c0a299c0020080cd1f0008fc800c3e9a1c00160800907109a10800e3fa1e4004808016db18b03c804608001c909a6c88062080010f08e07c805a859100000c0842e950001b880540849f7b000040806c08009d900df5880a6080163306b4e48084d59f6c004402384c018c084a5af00028c81fc0ab559500000c801e08004a300e7c0801a05b46c007008254690010a4801808011d70313ec810a08023dd02348880c008018d7000cb880246d3ca00006084ab6700034c804e063c5801ae0802d4300960c81020804f3f01006880443872b0002e0c711c0030c4d5a4001218105000020801bd717a33480a89fceb4001e,
  0x1c9fa40038083dbf100038c800610000ad05de5081ea080554f00711c8254081767d00058c800a705e40003622803c001808001c103d2cc802a278df000800ad35000960801459001924807208039bf001340800a02e2b4007e030c30033e1f51f400720800313ae1090800c2bb6980022080254b04814480962284c800204c4848004e079bdc002e0ba390001a9205cc003c08000a7080051703bac5005e9c9f48004e0a3a89b00000c80c608000490800745039301000c46366800080803eef0005c880a808149d50005a882aa0800751001f2c811ca9f924004028c28402364e17500064087e3d100004880244c4a00003c0595380198132558004a0800509003f0480ca08090af0005d0808a0800c830080f4808008052e500475480180de43c000608005c9003b6080ae08005cb364a6c800a0800a750439b08018080087100c540801a08004450080bc812c,
  0x80b23f000734806a08065530058688060080049356bea8801a1e2b84000c08005abbd07348082082216b0001c881a008380e1000518801e0847f5f000134805213dc88000205677c060030602c006a03c4200014ba91480024080856d00cad0803406de18000c083d0730003308074098c38006608027c5006c7c80300800655812194808e080003b143880800607e6b4001408dc04008e080027701905080a808004cd02fbe0800608009230865a4801408007b50189bc81480456e40014142e9400ba080014b1ba180804c0428b8005408442e50002408138059b50005c8ba0f805765fe18c00120feab80004080285107a700802402e57800de0813e0d00182480440802d89000754804608a85030000a8800c08012fd22e7508008094c40008402ce480004080086947ccd080800805f99001370803a080091d018e34808402b344009e087dadf0000288016,
  0x737d30001e0808e1f0101f4801a08009f51b18e0801c22bd38000228ede4019c09ec22100000c816408003350583ac8060080574702cf54806a080098900da7080e40c3468001a080013d01757c83ba08154b5002e608054ddda4800c623cb0c001c4064dc002a0800b8d06b3a080020800463010264801008001670364a4801882ec3c005608004815f306080c408105f5000678801e082190500009c8102084bab10000d880300800257a1f3888050095a3800f402dc90001a080061700314c80360a1fb0001801f6a0000c0800f2549d338802279c35c0036080028700d698800247b10c038408007610b6a1c828e0802b1300e630810c028c98003808003b90815c8800a4b19d4002a080327502df0080440e2d0800e803bda8015c080065590a110800c09a128002008020e30138688016080285b002a5480187a69c400500808a5f000544806a08536f50000a88026,
  0x81093d000b4c8078141cb4002403827400420ee6b0002a96762c010a1b0578000c08005cb044c508102080108500622c83300800ad9011084812a05ec98001a02c7dc001608037f305a6188026083bca10000bc800a08019c7013a28800e0800aab26ff3c804e05e6a0007cb9be18001a08010e7046ab48028080789501a8ec808a08fdf001c408000e5069b18804e0822e650002b4810008000ef0302c48026413ce0000a749cac00840800e1700153c806008011d116f38c810e1800005bea898810808072b301a6b88014081413d00301080360802467089a8c800c080037100f35c803a0bf8c800749b07b000420428ec022e0803455000a10802808018c70632a0816e087ee890000548054080075702837480680800565006b9c8006080010f1d0cc080067171340078082c4970001b482080804ce70021cc805025b49c010c080019900cf848132093dfdb00001880145a9d100010,
  0x814959001838814408000c7080058f03bb1100dc027b88001413d5100088080f42b0012c08014080503f001c488028080396b04b168800e08006cd0883fc82041d2504001c08005c901062c802a0444a80012080136d004e54804803483c000e08016db000e188036080028d018ae4800c3da1440106080006d03a60880d208001cf080037703144d027c214b6c02d008034a501095c80ae01b960002a0800bb9003b7c80080824acd0004f4804e08b70c10000a080280802c8706351080020805fa100709c805a146968005808017331f6a58808c0804327003250800a16f5e40048080d78300591c81980800517093594813a7799d800600bb148006c08209750004d080360800923065b348012080009708000c704556100fa89a06c00360828f1f0001808074109d480018115a38000418b7600054121188007a90e3d4002805cbec003008017cb232f7480562d5a8801920800acf00373c81fc,
  0x81714f0000d0802a03e1d4001c082b80b00060c82b40800551080ffc807227b5a8003c08000d306fec0806c0800bcf095bb8803a06e3ac00180837f8d0000e480080829f170001848070080013308005e700e97d02041cde8c03960816b7700012080021376bc00ac02ea1c001e04c0380042080089b02b404803c0806b11004b6c800e0800cc7004310804255f88c002a081d7bf0007a8803c08476c50000a0808401cee800640888f0008a080050901647c821e6e0180006c938708001c1b0ff0001808053870057c0800208026c9000914801208092a1000ec8806a30d32c00b606975800900804b43001d98801801de7800400a45f800060800b8d00780c803e080071f083180805e0803bb904f2e48284133f3c007e08046d30013408042080060d14d46c801c0805f7b00114c801e06f8e8005a08058f10031d4801a140de000640815bed0003d8808c77e1000024,
  0x8010730d0718806c04b74000761d07cc031e02f47804bc080058f08a2a0800208001fd017974805a35b508007e4d15e400601f257400e2038298006c0800e590174f080a408001b1087538803c08013f9008f30803ac778ec0018080033d0206c4800e0800335009370801008005b33fc270803208061090007ac807e17395000040bc8c800440cda8000580802ec10022b08020084318f0002b08016080013708002870a661500509bbabc003a0800cbb009cf0800c08000d30772c8800e5392fc00100804a57022c44806e08007512c2a20801201dbac085008000170c876c802a20c0e8002a0809cc10017f4803008072fd00a0bc80086dc75c00d617aeb80018022fc800680805d05000728801202fa1c00780a030c0028097c5c0062a0eb30000c65ff1800341364d000140800f7f00d888801c0800dfd00357080540b6088002c,
  0x8004fd08009a9002dd5007e0801b37000c08827a0800377005874808605c948002807d5f8004808013190fbb088284080033d01b1f080ba080bd6700382c80340800509002f7c806008081bb000264801e02c3b80084180000d5451f0816890e340015ca0c848005c0814281000190800a080f367001464800208016cf0018988006099cbc00040fb0940020080375d001d3c81020802f2700bb6080a20800a8b01a23c801c08083570050f4801a080044910f9708004598f38004408031c7036e208076082d48b00027c80a202715003866f5e9c018408045d9000d5c80620800097030c6880ca9cec1c003211fc60009408024dd07b16880ae0c46a400440801b2f0f247c80480800c6d002464802461702c001e634d8000780269b00040026b5000480802e9305268080420801c3d00288c804e08002a505646080540805705003ca8809c039d80001e08014a1111b7c803e085f480018,
  0x48e9c0000a0802f75000e04804a080059300897880ac085d400026085c22b0001948024080247903598c802408001a5028b7c802a024d3000a03f07b000260800335080038b00c83d0016c27bb8003c0327600044020968005e588bf401dc080015b00d4e4800c1516f40078080a81d005914804828e304003c0e926c000662e3780018026968003a08ad1400aa0800fb3014570827408001cf00b478800e080009708000c117ba5d002864146c00fe08000594a98008096080119b0010c481ae08006f14b2ad8802408002f90081f0806e2c821c003a1e0360000c099948003208003fb0e7ea481a2044220002a08007db1ec4748018080c659003b64803e0374600046250b0c0036083cf2f0003a8805608000fb08001b702254d0028088734008c08008ef10ff0481ce1ba208006008091c1001e88802a0324c4000a0800167583d10803c080032900a48880c2,
  0x87553800140802aeb01dc60803602853400ba080e6f300010082c80804087011670819408fd7ab0000388076080080f0a50cc80740494b400103bd36c000601f42800f80800dff000ff880460804d8302deac803e080040f005a50803c08033ad082f2881200804e2b0017188202bb70040038080004f055a5c8060221e3c00220800b15064c20807a08024cb08906c800a08016390045d8802008000972bd61880340803dc10014d080189fd740001806e0d0007ac70814004e64d380010e080061f00505c80880af254000c08008273fb7cc8002081692b000568800c1baba0001c080385700aa88804805f688025e0f288c01740807c4900501c8008117754001c7b80c400720800df3569628801e08104b3001a34801a08008f56163288006bbe76c0028080e525003fcc863c08dda2300003c80300800b110f4dac803208000d30ed680801eda2874003c1052b40006,
  0x5dbb8045608002ef063a5c80923689f8002859d018005c080069d06d9c08052080c697004b9c800208002f9005008804602e764007408005cb130a2480360800e7516860880f014136800ba1f949c004e0803b9f041b888028080205f0bf328800205452400281c5b4c001e026c28008003ff380072446c0c002a080125302045080b20801433038f3480489bd3fc0096080146b041c7082520881683000024846e0805245019470805c081b811002038801c080ac45007c208032080635f00c3d4800c081fa3300178c802801ed8c00383b37c4003401cf44016e08000e52a3720807e08000bf08007c9013f450090080332b0005048002080060701f90080340902580050097c280046683fac0020083f43100005c801eb6f950001892b840002a42a70c000c0802ec30008cc801201e5f0002a58540c001208f1007000028801808001a30d59c88040,
  0x8292970003b8803a08043cf0014f48044cf353c000a0334c80020085c4e9000038803a48c72c0018139cec001a1e28a0000408258f10000a8801a082e663000154801e1000017080003b4bdfe9000c0237b000100800a3121ab30801803bac00102285b7c00cc080743900f17480900810ca90002f4803e3441f80004080b07b0003008078080080fb24eb080320800d1311e30480240809c4d00044c80a2022660007e080863900047c839440805400080800cbb007ec480820802303006a38810208000a30cf33c82a808008f5008174801e0552f8014e08006a11ebb8c80320800bdd001f78800608003ad08004eb007ef500f408004b10254c480620800493022ca0801046f680007e080012566fec4806e055d68000408037030421e0801401d9d8002201f5fc010e17c62800080800bf5001d38803c01aef0007202ecf4000a868bd8016e05d9e400d4037d2c00be,
  0x328640006080580d002c088052081efc100102c805004d134002808304cd0007448066db0d680012080c29f001dc480440a1cec007006b634003e50cd100070080047f017a9080c8080045d2480208088575c1000721560b4005a084586f000048807808040b10006d88038208e88004623454c000e0801c8b0114b0801c080eec9005fe880080800295607fe8805a080540d001a5480123b7230000a389874004a08002cfdc4e88806c0592900036064094004c08009fd00369c80180800059710d848014a9efa400423f6dd0006c086138002a37396c001e0800be1002d2880820800097905d6c827e08059e300df1880c0080071300f20882ec0810b9b00081082fc022c2800ee08550f70000b48014080a4c30001f4801c08b1aff00009c803808118cf000a7c80d0080332503c4148048ce1eac003009381130000248038080e8e1000cdc8028199b54001a,
  0x700d94000608009350032408006082fe15000774801e027618012608036e900041480960828bd3000300810e080047f1b47c480b60800b650f2828800a080094f7f8294806e45a7680054080090707eee0802820469000380bd6a000220ab9fc002c78000400402b27a4065a08061ff01701080200837bcd0000508054083c8f30000588004130860002c08016f7000ef8801004bd68003832a3c800420a46b4003010e6bc000429655c00080c23e4003040a50c00de6c0ca0000aaa706c001208b25df00004880c008004eb00c828807208342890003cc801205fd6000200a50200018080002b05e67080f61aeb6401daba3d1006d002aed0003c080028102e9f8808408000bf080010d015511001e01e06c00140800eb72eacec802e08003a91088d080020800a135a1864807023a7ec00123e78e8000c0802fe70020108026,
  0xbae8d400260801183002a2880180843e6b000158801c03dc2000e0145b200112080071f004a7c830c083e39f0000e482e8b2406400320800347013c10801cd14408000e080204d0018a480120804e67038cd8815645d40c000a08004bd006f488030026da8003e08a2a750000a4800622fd300028080007f15bd008026080037304f5d4803408f50bf00003c80180808bfd00cccc806e08033070032c081140c4dd8017a082e1a100019c81440800af1375e8c815608016ed001df0804c480648005036bcf8012cb20de0010208def1900007c82be79c8e0000a08000df017a8480e402aeac006e4d8778001001b168000ec120f4007c04df64002a15e5e0000e08069b500407c801608003cb015b5880327548c400820806cf5017bb0801808012b305b740803855ad70000a080036d2fc9ac804808039eb046a34804408040bd04f57480942420c40018,
  0x80146f00bd58803c0800d8500d100803604ea2400c009fce970000148012902170005408003f501cf88801208001851f0234800c3faef4000c7603e400ae11d96800041393500092080245f00094480cc13a71c002e080080f045c48801408131dd0004708016d77e04008408546400320800469c3afb880ca0830deb000174803834187c007686c868000608000bf8112248044328454001c2bc2e4000c040554006208002f50294a0800c0559b8004e14f0b4004e6ebd9006ee0805e9f000dec800208579cd0002b0800602fc2400be08000d30800269023c5900de0353940002c34b68003a829b9c00060800bdd1c59188096080230b00087c803c047fc400920800bcb0814a0808208003e51ec90c8150080b6ed0008ac801e108d80001e069c6c0014020b0c00301e8d94001e0805fb3010a80800c080f17b000b68800a,
  0x80043f015d9c807808013af1346ec837232a3b8002e0801f3904edbc800e085d0a9000040801c6de04800088012c8007e10fa8c034e0806bef00082080a0080102b018f608008244e7000040802f510445f88050080214f006308800a24cb94001436799400be256ef000120800d4f429c6c80184471ec00060800095080009d026d91000c02d22801280800c411de0a8814ea9e81c002008a67030000c480640277d4007808039cd0543fc821c093389500000c80e608002957619f08018c86f6001ba08011e7001f2c803005037c003c0812e2f002e7480481cb27c00320a69a0002ad6d7140114082051f00078480460808a49000b5881500c4b18004e1e0444002008004eb0d565c80100802c6909b7e4802c196b5c004226296000122f4c8c02da0800443003ac8825201e114005a0801b8302f6d0802608055510048bc801e0807b370159c88018,
  0x2099f4004808000e303b5ec80300a49040038bb1e0c00d2080283d0142c0802e0c6ad400840806caf0006b480c80808b57001eec811e080503f02bad081be080830b015704807802d6c4009c08001eb0fa1cc8034080130700195c802a08078850024f080120802a0104607480120800125080032b083b090078080c4d30008e880781aca48005c08019a900d690801c0802a5509dd28803c9e01600014032fc800340334b000660800119b84d9c80321bd06002700800b990abc8080a6080059f006ccc810a08111ad000fa08192b0b94c004e0312e000469f4e6c006e09558800280803ba500859880cca5d0b0012c037f38000e0308d4008208562ab000048803603777c003e57bad0001202531c0030080187101e80c801c080139f19f74c802a1928a00014236ab8003a02c46c000c5d483c00543e42c4006e4c8248016e,
  0x800af3005c04800608012b502a9908080083d823000110807e9860bc00be0800d0309eb98807e0536c4005c1ecc14003a28695000a40805eaf001268805a0800d79569234806c5d5b340066941210010c0828b55000408803871769800fa0801e8f0b74d48018b11fec038a121cb0003802ebe000d20cc1309000004800a0800bb937573880240f6ea0001e080011b08001fd016ced00205ea2840142080dea700192080ec1547a8007c0d383001e80801ec102c140800c08083b100a748802e089f1c000208001850144288016080664d0005ac800620193000a8080a3e10006c081f40800de70aed28800408005510444f0806009f210005660dc34005418beb4002a096e097000028800a0802ce3003cb481b8080e9630005b480ae0dc4a801b608010930129ec804e080875b00d70080641019b800ae0802777001fbc801a913f480090142fe80022,
  0x806d31003f9c80140801c190008748036082e5000221add14004210438800200804067001a6880580800871008f28804802e51801e20803995005d7483dc080b951002d3c80da061d38004c02af60004e0ac914002a0802f0b055e90804408004eb00e69880a657c75c005c0800773001e8c804011742c00d2080247f1184408036901074005c245f54000408dfc850000548006b4c73800141d01a000280800709042450814a2844fc000208012530bacf880ac291ea0000e0800d2104e0948006080fd55000aa8801e18bb2400360b099000160807589001194802aa01370025e15a3140428080252708c59480b408002dd005da480160803a5b0555908014684998005ab8ce2c00060804b4903da188096353464001c0a0b3c0006b222b800b408010870b139080a4bf8e38007025e3d800143934600022,
  0x80bd1d00a6a08010080006d483000801202facc00a40800cc70072bc803a0804f91000960807a080019908001b107ebcd003008000f10129bc80b20800607002d48800608018d705613c80b0080017f07c72c80fa0800b930406c8801e080046302394c800c0801c3d04b5ac8030080010d4c8e3480c2091bb001ae91ccbc002c2c9c9c000ab629680054604020001408045af002fc8820a080432703275c80a80cb17c035a174da0003c14aed80210044d580034080014b00db608012083afc003c08000b508000bf089d55005601ef88001c080207d002460802402bcf80006080243d002a0c806c04f5fc00a80808909001af4806e81b07800040e2140015e1568e4005a02117000180561e0000c0fec68001c3ee710002a08003d7003ffc80c60813e8b000990800c08001df00ef8880121d5d4c002a088c20004e8e1574003e0805c2f0006b88022,
  0x3f5764003408be9c005602a808005454d13000100664b0003841e0c00100436d40001408000490d3ce8801e080e917000104803c08f804001c0476f400500a37cc002a0819ff7001e28843c2304c000060801cb502fcc480c6b9ea58017c03b410000a96defc00380800de761963480ea01a5e8000402cc7000a82e0e00002a08030010012e48038080042505aa9c80426eb148001c03108000120807beb002bd480200800b8929573c80341c053c000608016d3006888811c0800101030f10807e01be5400660810e8b000328807601df4c002c08051df000af480100872a550000b480120800859087360800e08b74400ac0e6db400a408b904006a080e747003bd082600801e8f0032b0801c08001f7020d78820a08000c7080032901f1c5011005d93400ba0800d0300307080581000011794340826c080189d000e088024,
  0x80088301f620803e08076730095ec803c1dbf64004012003c007e08015830530708026080c367004514800a1ab830001e08032d10360b480720802cdb00dd708062be3afc009008d1c4d00004c825c08007cf004ecc8320042d9400660800b0303c758806408002ab006540805a139494001e02a3f000fe08003a108005b300505500420800409473330803c0cdbb80018080029508003cb00b9f9008259850c00540800265115eb4801e0800fa70f93c0800c097e78000e080007163334c8040080769f00243c80a40ca4c0100000480dc083258d00006c80263f41c00052257fdc00020bfa880064072450001e2cf214002c08026f5002efc8006506650002e13fd1c036008055ed005394813e087c591000048801a6fa81c0042080183500196080360396640124022b3c0086080842300052081b408011ef00e808816808005bfd0351880027ce70c002a10bef00042,
  0x800709008170804c0800161011418801208e344007a080da2300410080d027f8a00180080048b30f36083aa030c14001e080e2d3000410804608153910021fc802a8f0910001402f728006606e48c0088080b1bf0013ec803e080146b012370807008001250108f08288080230b000d808026080e1310018ec80180636d4005a01e010000a2f6664001a0802969000b1880169f738c001a0800c910041a8800a080341900d44c808408024d9116d54809e0803b710431b08042080179b0013b48006080009d2b5d40802a080649f00d0dc83460800b57003660818e0da6bc002a56b990004608003c70c55bc800808118e500064c80a2155270000c082ecdb000128810e3e252c001c081a4c10005dc80300801229057f0c801e080019101da78801e0800907043a04806608003cb00e880805408007cd00ef58804a2ea404023e64ddd800262816bc00300805347003ae480100803857015ccc80ae,
  0xae9ec00f43b36f40186080106939a51880544238400020cf1780000a080309500135c80ce3b8d500012bd6644006608005ab3d8560801e19fbf400660b1ad801ae0800115239bbc835c05c4d4004608f51bb0000188020a43d680072080085909492480060800427007b08802e08721d90001a48018080236b0267cc800e0801b8301ae608004083c4f70005e880ec080260b00fb8080040800f5b000fa8802a0814f810008c480a4080705100aad4800604a930003a08019ed046f5c81460806a7b0222d08016086e93b00003c837a08343b70007d0803c7308e8004e08013d505bdd4805e6008a0006e080028701860480161592880054080621d0006308084cf7a880030076cf8005c0800fd900587080a20800f95008bf481aa24eb48015a052df400bc03a4ec006a170718001808001bb01e978805c080c6a1000170801ed24534005a08b016d0000208078,
  0x8000f1021ffc8018080077900e55c801294c1d0001e0d0c5c007a0765e001e0080970d00076081620b833c04bcb9558c000c1070bc000a0802a25013d28801a076ed4000439ca2c000c04d304000608001bb025b488080080730d0023d88046080085d0647348042080005302b3f8806c784770000c0803a510023e8807408010211cdf90803a0800b650dcf2c8042080da5d0025c8801e61e29400ce1d3620003a08c8fcb00006c8024219f3c000608001f30800335008a49000808060f500cde880040a4f4000140b8868022632cc64010e08031a9001e9080029ce8cc0024080119b00ccec802808018b30023dc801408000d36b27a4804008012732b2b34800808064f900a97c8124080538700402c852e080022d164ec880b408004eb08ccd08008083877900004080460815c1f0000e4802c0807ead001c5480128504a8002808002e7080049d004d590032264c4c00125a8ba00042,
  0x800617003af0801008003b31fd550801e17f9c4007a84b9800012af1a44000a080137b017298800212505c00460223f8000e080051705122c85a60805761000b908126080095f004c0c807c044634003c08071330028d480660800bc3a15c98807a16b40c0076080458f00052880660806b270016148012585048002608002e701cc9c800408032a700306c8024080035b004494801e0802063003960803c62ef3801220a5acc00be08000830592c8802a08000970b43fc8002090c423000010808a08088f300080c802a07ead8001008001e70787388188080172313ab78821c08064030062c0819006b76001b807b610006609adec014a0800611a20c70801c20e158000c081213f002880801e080d2110004bc801a0803565002950807808111df001ee0805e08003d10044c4807e080550d00be6880060463a401d6334e50003c187948004ca43ee0000c080095f037e788012,
  0x14ffa8006a3be28400180a52f400a20668a0000c08012b5015d0880a80803e87000d98800249385c001e2bea8800968c845c0024081d72f001bc4800a08001c1059c1080201def70005e116e74015ec55a98010e0a414c01d4080004f1224f483488e066401c80c28267000004800403f114005a08004eb2805d8800c0802b9700054080120a8b1c002a094c68007826f148001201ca7c00420802ff900f39080a208028bd0026ac8014080cca3000334801e0803e1d064d4880180803d37002428809c0800c7700fbe080460b8efc003215293000160805c2f0075cc800603b4a80054080154915b25080d80800b5101bae0802a08850450000b4808a080335b005178804208006a100de3c800608052c9015a68805c01b1300118350940003008000f115a4a0801408006650e1b6880521c911c005008007b50031e480c608038d5001298800c,
  0xdbab000200800b3f1c5af082645819a800e4080959b000440802408002efacf958802216e24c006608ad3e70000188042080f8ab0003fc804a88b2f0003a0811eab000114812e101980031002fe2001a0080042d08c3e081443465b80028280698000cbf1b70001804cb00004e092f76100000c802608004cf00b248809a08050b700101480181ea2b400aa047aa0001008000b508002230b424100120429cc00320806e75006bc8826a08002e31304d4808449e94400160800551020e50809608017230183fc807e0826c27000168801207e0fc003c05a204004808000f13842948030080095f87bcdc80729db2880038345b7800340816f690029408020080017f08001d3012d010138023cf004187f2720000c08033d302e0f8801a08003710269e48058080010f017c04801ed8f8b800380807f15000b788022235e54003e080d15d0002f880160aa37c0092,
  0x80baa30018008014483bf8000c022cc0005e0802429005fac8068764e2401ba08007510107408060080008b08000fb68a60100780801ddb03b9708030085e74b000030804808005fb054f60805c079a980012080549d000ab4801c071db4000209f0380022094efc00500802b6d000e8c800a08181990004508090084325f000150802c0336e800fc02f06000244c6fa8012c080005308000c573280100340800c7312e47884560800af300230480500803191003fa4800c08045ef00199c8054020a74007208002932cc3988498afe3880006083012b00004c80100803bad00111c802006bd0400161700a000060800025162dbc8054080049301fefc80c802a1dc002e0a884000180801fe101e1b08038082e16b000460800a10db8c00180807267008ff480120729a80030082726f0007f8800e0393ec002447302400ee05c4a8003801e7180010070e18003c,
  0x8043390022d8808208016330e25cc80c2517f3000b80800265080037101bd8100840800251047388802c080022d077b6080b8036cf0039c242c8800022e9d8c00c475ec34000c119fac000c08022bd0ce93480060803307002a30803c0827ebd000078804e073a94002c03f0bc00600d020400540801ef7000ed482d0080474d0009dc81020801a3f029ab88072029594000a5646c0001201f10400140ddcb400162cca78002422f380007208a9cc01be0b7b60010c04228801e008026530185b880020800f5902d67c800c080110548cdb480340800095036b1c805608296dd0001b880c667dd940016080023b00b9a0802a08014750041048048dcad9c010208002bd0582188218080e0950004e8813c043f50000858b2c000060cbed91000004807c08007bb032214830203fdd8001e01eddc0010080143301e42c8098080018d02a2748016,
  0x7c7bc005e6add90001e12cd8c002c0801723016c6c8016080035f0b65b080188340c0000609a5e4005008008f9001d8c801e0800107396c3880280fff480062caf22c003c080406d023f7480241b13b4001865b334002a1823000042080228501221480161a0730012c023d78035a2cbe24005c08014450011d481fc08749e70000b4800c0805db900036c805c66037c003049466c00160a2138017a080025101187481c802850c0042080033b102f9080680801619000a608024080202d0025d88012085a17500025c800c082fd9d000074800448d8cc00320695b0000c0803091001ec8800c218d4002da08beafb00002482ae1568b0005238c12400620801c45003f0880420823a7100007480d20cb1a0004208037450031248064306bdc000803404c00100802a8302eb248030115584001402851c0012,
  0x907725000010803c265c58001c0800107080020b01cb6100b6080040908803c812408003cb05b92c80300800fd900156c80243c596400020800151860d80801203b7ec009c12590c004608001751faf2880144e3bf000c40800e350083b8805c394ab0015408005bf016518859c080540d035bd080400802011000db080321100b40006bfbbe000a20c1bc4000408008e1002fac80140802ec10088b48010080012509c0ccc00e0a6a500010058890006c318c48007e551244009c0e98a4008006bbc4005208000b508002d7018f61001e2a006c0030080003d04a16c8072080254f034fe0804208005c92856fc80200802ec300071c8036080020b01acb08010080001d08002691a8831004808000c108000e501e181005614359c01b00801a7b012854870c0a1fdc007e191220005a903f6c001212ead8000ea29094000a0d34b80026099250f00001480643ae0e4002c,
  0x809575000184803c5d476c006008002e30073ac80360a0018300000880be0800a3105fc64805c1075f400420800101062b60800c081208006605b28c001008083d70138e480300800373071dfc803c0c8c04005a0c8d90001408033c1049fd8800c0800f530018b080342f47c8000808000675f5d98800c08099ad00e480801008500bf0002a08038084e85100007080362d61fc0072a75720001e080fbb70054dc806608004eb1a1d88810e06c9ec016228fb0804ce082bcb500088c81500815d37000bfc8064a8bea4005416f854004a8ecc58000c07d2a0002819e03000a83ee5c0006008004e18b8000805408006ad040818802408003050078308054021af8000c0ccdb00008080026b0800607005d41004c1353d800240800a6f01d8e080c628a13c000604000800840800139069b4080083327d0007c0802ee70331c880029d96240012,
  0x82674f0009d88018080de3d0033a8807834dd780096080159b00843c806e08007e102d920812c05247802c208009ad256f5c83ce0361a800540914d13000040804896b63000662c867c001c02dce400121e9468001e0e5d7c0002080042dbbe248805e080102100174c80120526f80060035c880036080072728677c801407f9ac001c02c4fc0014040cf400460802c2f00115880660850a4001e080060d003d2080060801aad005d3c809602035800de0853d2900012c80260807ea70009a0807e080008b08000d364d18d00220521a0004a930af4006a540ca800e6274f4c000a3796f8007a0909bd3000014809408088ed0009fc803e467bc00004797ad80054080518901da90800e080421f004e9485020800e590bfdf0833c8b645800120800c9d01f02c806e0800cfb002918804008016090018788068082ccc90000b880340801de1001a408002,
  0x801f97019b54801e08008050c012080de02e85406780802a250080f4807e0805a2f002568811608002bd01a654801e0c3970002e0818aff000114801a058780006a08029c3001cd4807208019ab013158800e0800089080032902a4ad4010080004303cd8c801408074e1009a64800a5e50f0003c080a85f00cd0880060800ab5008cdc804804368c00200a7da40042217528001801e42800760fe76c0026309170003c081767100039880de08006c55b4b9483a20801d5d13992880de08003df10ad1c80ea0d72e801e0033e48007e12617c00be080d081000210801a0800107854ef4801c10e9cc005c152e6c001e080107b001130805208004811f0fec81140b954400540968c4001208003595c90b8801e45feac00124954c8000627b364006008001330407f4800c08007eb582e1c80020bb39000600b8d30003a3f786c000608000e51b7e908024,
  0x80397d000590800c082eebf0006b8800a129abc002c0809bb100025c803a6ffe58003241c524003c084581100004c800a06b7a8000204cd44001e080279b008e2880404d707801560802c4103d0a480260800dc7010cd080ba080401b00ac0480420800c830132b8807c085b399000120811408002a102c718804a080018d3496cc8012080042d01f100800a080fc9b00060c80261000065bcfb608262a70e2c04d608000a7080035f024231013c36385800120801eef0007d480060f71b8002c080f6350001f08010b5d910002c08136db002ea880120813b1d0000dc80a205c810002aa574e4009c08012d106c494801e080ffd9000938801e08033eb0149ec80040df9140008122444005a034e8000460800329014c34803008012b9003d2c800c08439c10000548074838c1c00060800a93109b988006080035500f80c805e0800fbb0177c0809e08043b5000b3c801608013870035b880542cf070002a,
  0x383ab400785ee4ec00f004ffbc0006080315d030060802c02fab8005a070b2c001008000ef2603dc801e08008f50bc1a880560802351000c1480240814c9b00017c804064e3cc001a08006fb002210809a080051b25adfc806e080276d0017808072080149f00532480160800557050550803c08b35490000788018bdf64800600801b230066a880c608c28c003804a26c012c08005d50fccbc832e080151700d578819a08002f5009f7c801008036f700167480ae0311e80068028328001e08044bf00a9cc804c080311900072c80020800ae58dc20080220798b4002408053db00297c802608140330000b88036080269f00f63480520ea07800120ca80c00ba08000fb5b1b80803c080021d01fc6882b8080051720464880508e80e8001008000efa19898803e2459ec0136080004f02e1708038080050b023180800c08003e501dc18803c0800d0101045080d097503003240817dfb0001c882cc,
  0x2027c4001201f530003e070cf4001e0541880006082244b0012d480120800cb30013a88042080092501252c8090035e0c004008045f7000b3480089efa34001208017c903cb3081ae08028db000b1c81aa08032f300c5a082220800b6f001a0480b41356b400020801db715553080060801105028d74805408104ed00514c801e221a4000160c954c0032080018d121450800603352c00764ed818000e09cbec004802abb40036bf9560006608001150c970c8016a946e8004e080016f08001b70a3675007a08000ef0403e8801c024ea0000209619400420800943057d8880f4070c50013e6aea8c0002cdf330006cd0c89800120801cf90fc44c803c01f9ac0024080013d01def4809a048d8002c60801cf3000cf482f4476dec0018102fa40042084616f0000b880820258fc0008080015d0158a480100802b4f0095348054,
  0x8002f5121838804c152100002a080a52b002094805a0800dbd5d43c880260836fc10000c4800a08001b10f8538803808077a7015938804608025f90ada54804203928800080803701001a78802e0a74240008731bf4001c0815da9000474807808005ad648c3c802a2cda20001208013d90db90c8078023514000208002cf01a18880061eb8b4001e0806e7701244080480e44d000340800ce314fad880a203f09c0044530824004e04bfa000046bb2d800ce295c84002802b6ec001eb894d0001205e284001e0800b5d011190806008021350050708054088ff8002a039c9c011c029cec00780800bb74f64d480221228f800600804fff000b58815c08009a307455080c8087a49100002080300801367015f4080940b536800cc0eb980008a08003f1098f94804e08011fb048810807a80bd44012a0841ac1000108813a79118c0250,
  0xc639c0014081d2fd0003dc8094080009708005ab026e45007a0802911000770800608005f3338e5480340354e4002a5cffe800501ef2c8000c02ee7000306a15900064080092f005478801a083fe6b0004f4802a08003f125ef408184080139f1209d883182f17c8000c20c2b0001a0803095004534800c08092a100e63c80340801a351460948026080643901c9d0800a080cad9000e4c8062080022d11fe7880167899840066080123109ea60806e080078d00397c83f4080668b000534820608099d7000250800a10b7d40020b8384c001e08048a1000440803a08008c3195c84809e08000a7080025f0412d1004e080035b042f34800608018eb03f058801e07fbdc002808019a90915548030080ea350009b48032087c4c30000f8801c028e600078083401b0002d0806c2c3e38005405bf5001aa08063b300032480680801849009f34809c080052900556c8066082705f00020881f201aa1c049e0322a80048,
  0x39c0c003c1b650400720a4850001208054fd000ce480960800167080057700fd21001808007cd008fd08074080d5c10002a88070080a88f0013f88026081cb8b0013c48282149ba8005a08005e7130dd4804603aab8002a01f674002408002c50199ec801e082358b0012c080360adacc001e01bb28002408014e30011d080e00800751b0a19081c62759f40074996bfc006a080038b0be39880f0080038f12d2488126080003d065cdc817c08004b1004504802e0330180044a16540002a08006b906214c800c0800ceb039fd4807608179590001688026031bf40024080095942317c802276f53000549ada48001a08016bd08c24c80a0087b109000024823c08019ed00ee848118081278500371480360800d8105022080a80800a13006c308056080881f00f724809c05f27c00240809c7f0002bc8076025b7800240801aad063ff0801408278b1000748800a0819c450002c481a008000a70cc9d48340,
  0x1a4ba4004e080518f005648802aa4bdfc004e11b6e801860822b110001c48252d7ed4800700b017800b40805c09004860800808008bf29b73080821b30840006080001f2541008042083a87900018c8026b6e4b0004e08009f700170c814208002ef12e31081c4080b82d0017a8810c0800e9b00e250800608044d700054c807a036d30009a291414002c090eb400400800359332fdc8050b52f64004c0f0ffc01280800ac100889c818608000c72b9790800408003c7006738802a04bec4006c09d215700000c8020073ab4001601adf000f808207e900014084da47119c00123b427800de06ab5c003489fd9c0038080010f054de4800a081666d000b40800e0f70fc001c08003ad022c5c803c080036dbb71fc802a080535d0007e08018048db0002a024aa40018842f040024656ae4000e0614d8001208039a106572c804c,
  0x802e5b00055c8042080f8b7000550803071e9d0000c08020b90039f88048080453100276880240805afd006e60816e0b9b7b3000004801208008510021a08052039f9c00d8080022d00a35c84080805d05007374803c080b4e50035c48038238984006608002230867b880040bd5400054080064910d988800201ff04002a081b3ad001b4080dc0808759002658801e1fe0cc00060801093002dc0801a0810097000454801c08039bb0223ec805c3c156400940bff640012071070000e080958100707c8094080592100084c80020805a2900b2788042082402f000064800c08009a30bba748084027374001228cac0001e2c48ec00780843c4b0000f4803c4228ac00c608f8b31000050806408003730309a8800e082a80b000134803c080025703ce0c8094080c3250004d4801e08002813b1bd08030082e511000a5080260819db9001154804202aca0001e0598b40006080280307cb288052086ef0900006c8008,
  0x80009708006cd029581003808001f306f430800a32217c00320fb378006a08005f31093d4803ec39de800e2660ec401aa118950001a080846500a474801e0800c250c8140803a0800f7f002afc80385529d400c4031efc0012045630004808000a304452080140800af30150b8800c02afa00012021cdc001202e7d800725206e400780816a7500016c808408034f1005e94808808201a9000384832a0800ddb4d53c880201dfd9800a8081ee53000668803408010bb036a20849e080020900f35480080d4cbc0052080134f003ff0801a0316b40030a9d6e4002e0800cf77050008014080f8d1000308802408011f50025d080de3179cc0030080558500e77c80fc032b9c000a0801ebb0436088026080478300058c802a1141b8000a05cc0400f6314ce8003e0a07f9b000014815408003ad39fd14802660711802500802e7f0025f880900803d3f000c188032,
  0x802ff50020a4831608010b1070140800808002bd230c9080580800c910052808030080064d00f660809c112b480008a6e128000608086750074e480420b7848010c10f050004e08519a700030c802001fe04008438230c003c08150f70001fc822208009a3062b10800a38f964003c0e22fc003e02d968003a086e4d700012c801e08259ff0008e880540800859042d5080a854d7a00044081d177000d48819c29352003320800dbd00148c802a080099b01085880160b388c0006080092f00c99080660205a400c0037044005002a944003a080017f01443080bc0908383000028800c0800b6f0115c0801e0800641008ce4802801c3ec02060803f3b00705880220a7afc001e0812889000198801e7efda4006ed26fd0003c0808b5d0132c881cc080444500150080c808138cd0003b08006080062b21ebfc810c025dc400200801f4b002774833403375c0012,
  0xb42ac00061ae5f0001208004932ddbfc812808000ef0800281026c550154080561700dc7482b2c9921000f8d7bfa00024d1f2a80172aef66c005c059ca4003c053f5c012c080a3db000c1c801608001c108003590093c10078026550005623b8140048080cf4d000b5480120efed0002208000bf9b666480060800d8d061320805a92df3c005604f3c00040179c40009608000df090144802001b74c0036080cde7000148800a080031314228480e0080010d0139cc802808009e3026784821c0809e5300c6b481da01ac2803aa6e6414003a08040b70006f080c212ead400880800755002a54803e055a0000044dbd28001408044c90053508078abd1e000be0800a6f5abf1c80062da84800304960f800200801849001b08802208007730ca71c803808002f9072a4c803008006531f2b84801808000e501937c800602588800160803d1900120c8068,
  0x8003d776508480440809feb00081480460c20400006153b4c00306cc90c00480a89cc006e08225ad000068804008008e1001d28801e03f45c0078080227500b82c80241061c400420800c73054c908086082d98900007480101ebbbc001808007c901e3e48042266f10003050de70000ed28b7c0016026bc8017c28a35000c4080b6ef0016f8806e1709bc0124080092b07764c85c6080038b0972e8808408002e3064bd0807e080224b0050a4800a8038e0010e26691c002a161d90000208024d90008cc8016080040904d880801443c568003a37a82c004808063c5000eac8038397a74000413e93c0008080161b00a4d4801c0800241080065b0084e500de0805713000858801408032a702bc10806a05529c002c08000bf013fb481c0060b1c01b8cb98dc00163acc68002a04521c00182173ec00140800e590084ec8010,
  0x8457000080334c000820802e3304c584801e0816d7b0004808008ddf45000041f2f180042080158321a3a480200803571009c34807008051350177248032080047f26b820803a08043a900b57480620800a611675d8834011125800de080341901671c83f601b60000ea027f5400260806965001360802808005d1043ad0808008708bb000110802a0801c2d007814801c080112707ebf4810a08242e100013080120800de7001d54802a080749b00027880a008167b30000d8800880ab78000607cfdc000601ea3000100804639012cf080bc0207c80022318e94001a1d0c0000721e0044001c08193e1000474807808012c1000c6c80680815bef00142c80ea08007ed32f090800408087770002e8861409c8e00090080010f08006fd00e201002a0d9844006a0828ae7000168800c08000df080085d00ffc1008c08021dd005db8803a0800049075c9c801827123c007e080492b0009d8805009091c3000028800a,
  0x801bbf12ca20804a080b0150090ac804e0f07d000c66da0b4000c0800e1d0179e4803a048318003276b004004c08013d50024fc80441c5b8c000a0f6e400024184c3804c808003c70146e88242086c57b00008c800408003350052a480147fa36c000608012473aeb48804e0801ca3002ad4801608000bf039c60805c9a466800480807039005ba8807221f6f4003608001df03e93880340893863000120803808084cd010db08016067b6c0078664014000c5cae34012001e3cc00560bb510006601a6e4007680098800200aa61800300801a2300af88800c4f6820004e0878b2100019c804656fa4800ea0f42fc01dccf5cd40018080033d08005bf00d9cd029a02d808005e02948400f208ae08b0000588030031b08004c080570500d950803c072be80038087c86d000178828001f008002c1b99700010,
  0x800b291d18ac801208000ad01cc988006061c8c0036038070001808002cf011dc0801404c9b802580816e05000f8880e203afbc017402097c000e080f4df000da080d2080050903fadc80460801c2d06b1f080720800af3001aac80320801ec5005b788040bc1af8002a08016db00eb448054082c11f000054805008042cb00377c8048b58f4c007008003590bb62c80e40800f5b001b6c8066080009545f16880420bd714000e180000d080007f2006d9002403d2e0000608091d900328481ae0ab64801d05ee628003c17a0a0002808040bd0005d0800c08004a3018678802a080006d037644803e4ca6d8017808000ad02014880c20801a51008c6c832809daa5d00000c80660658680018081956b0007c8801401f60001500805461000560800a08611b70000fc8026236300003a08038d500bd9c80300800071080079d02793d0002080026508002a50464d9002a0ad434003c080709100493c801008009f50045fc810e,
  0x58374008c08006c508cb6c8028085e17500006c80a808cff2500003c80620bddf000a20800c83141a04819807b98c02687fe564005a08000ef85e7f88032417bb4000a08007d30726608090abf9c0004a0805d130008148046081be15000a20803e080581501cdd48072080264b069ec0800c118ca80070076c080056029684007e093bcf700002080d00800481006780833e49097c006a082c8ab0003f0801e0807151003924800c080d7150060cc80540800e750159848038093b0c000444337c005606bd5002ce2f1564004208006cd0465308008080038f015460800630ea8c002408b4bb700001c807208002e70371a8802808000c7012d38802c130d00008a080015b3c763480969d2ec00208080207703e2b0803e08008ad003194809408002a50747fc800804b7dc004209c988003c150a00003c0800dd5065f08813008472c10001c88158056b180076,
  0x3f444000e089cddf000038800a08008c3042354801808093550005f480420801ead001050807208006cd01695c802c09af8400240807c07003004803403c384012201b1c00028148e30005008002e3a41af08004087675900013880ce0800373007c24800c0473140028080481301b0fc80200800119023984805e2ab988001808001b1363798817a08c913100003c81b22af4c0019e0800c9503920c801061aff400080801bef00236c803a0801f91004920802c040e680060080aee500480881f602e4c40074080187107894480220804a81004e30803e0802af100159480d8a669540126136eb8005e02b7f400480800283137cac8048052a4c01341767a4005a0801231115e4081c208047e100aa8c804e214660000c0800cb909e368800a080dc9d0001a4801e043d28000e661024004002d5ac00c0084834f000294812008039790030e480c008001c10090248048,
  0x5ce74007e73446000740800107080017b0a9949000c086534b0000e080281800300056080033d6a9c0480100bcb2c001a060a90002808032b304e480800c080b3a5004c3880d849f8d800b008177b50003c8804c08009c7b697c081f4080060700bc4880fc08040a90034a082d6051d640100b2d79c001805afcc0014a49efc001008c37c0026069770001c080003d080004f396229003008026b303fca8806e0800455097714807e08000d308001a3018a01016c16c15800ea0fed9c00f208041b70059508022080335f004b9c80380801367003c5c801c0800a13296d24801e11b3c8004e01bf6c004a0b64e8004c01f68000540335e8005437689000b608003d104531c817a4520300246081f907000104800408003290c3aa4802601d35000120c416c0052039ee800b408905810000c080420802947000f5481049fd7b4002805f2a40048,
  0x8002950078f8802e09ad8a700000c80320800bcb1e34888016081167d0004748036081e5b1000c00806e0810f1b000fd4825c06510c00fe19e1900024080181d02af8880180644780024080038f29ec90806a32d36c002408079ab0121ec805076797400120ae370001608014450335f4802608007c37bea88806a0a458c004e080075100a81880240802ba9000f6080fca45e48003c08190f70000f0801408054df00183881da0800fef2b3a3c81080800e57015fc482ac02aaac001c08000ad03bd6c8080079fc400100834ed700005480bc080e717000704802e0802da903564080861d596c00d20a205001149ba9e8012c08004cf4aa890800a080134900e82c80240801c27001df480cc08001af051c2480360cefd0002a06f774006001b60c001408006d90079548058080ae23001bfc812e080004f080013703ce3900fa02709c00180802327002ed4801a08042c50011308034081b99b000a988006,
  0x800b5d39e9588062321544004808045050008bc802e38b8780044112ac000480800b1500eab0805e9f9f54003c080824300192c80360801c1302b7d0810a08000df01eb8c800a080e851002e98806056a108002c0b08f00010080032b1df01080d208004930ccaec800e080028d04f4b0801273423c00660802069154d80806428549804d40ae1500200158ed0023804b5a0004813fcb0004e0428c40014b4b824000c08092d50012f48016080179f000d08801e0f5de4002c08015b504b98c800c080694f0054c480640807dfb001fa48086086559d000058803c080393d000a10800608000d36c0afc801c0802f83016854805409e77ad00000c8024231f9c002a510b58003e081f5e900121c800c28894c00780804e3d00088c8012080074fadf920803a08034a50029f480440802ec300065c805208000ad084e4080b6080013d080028d0395fd055035cf4c005c0883bed00002c8012,
  0x8006b90129c080de16437c00e0072fac0004080048101182c800608035ef05c790809826d6800096080089f017d7c80786e5e4c00181e39dc002e080010f069348803c0800119ae966082ba080006b0fdb8c801801f37c00581193c4000e030bf00036080062b218d8c803c0bf9ec00461eb280001832ab700014080c829000298805807807802c6080049d0cb08481627f79a800d6080187701524c80380803383000c5c81980539b4004801d98c004c03ab2400a24ad4500026081b14f0003d4805e0888efd00004880c604de14008c15b984001e0804e79004408801c08003df081330801e08dc56500003c80900800cb3488e5c80140800a6124246480764eb9a00008a573f00016c43e6c008a080f1ed000ff0824e063c04051c527ddc00040802db5009cb4806008029c3001b3c8036080055700442880120515f40036,
  0xef2a4006e5270d8004624156c0026023c20005ad2793c00a20801aab1ef938800408000352508608050080fe9b0002c0805808000c11b6690813e0809ca300d94481400809023003ebc80ac080074501934482b22cc3b8000621a7f400ea0cde48000808002d707b63880300e0c98002807dc8800921a08dc003c08011d1014a348100080027706be2c816a6c04b8002a08008510cb5dc80960ef428004c0806e93005730805a082f19b00065480026495c8000c06dd60001e04fbf4002808006650046a4802408efb3900003c8026ccebc000fc080b903003368817a041f24000a0801d3900cb408014b548d800540816e170001f082740804f49027fd8800c5402d001ec4f207800300810b130002b88020036238003a08038330011348012080009709d620802c08004ff044c9880460f22a400bc080009725cb7480ca1a86b00198,
  0x815f350000b8803a0805449000ec4801808019510768fc801e0801655030fd880440eda4000a0277800002609bce400720d2770009a08a09c00020800241cd6018800c080d12f000380803a080002f080013d6a890d02d20802ba5000928814801f33800504f7ab8001e080ae59009cf4800aa0c3c80032080b0e90028dc8018c3565c0022080147101d430803e01b5bc01e404ce9c00240801ce1003ffc802a080013d0a8e708012081ba09000744801808008710200348014080303b01231480240800ec30da3cc802a01c9d800582fd43800440800ae50076a08060080122b002060808808281d50000f08020be9210004c08000651d1af880988cc5a8012c08017ff008390809a32819405121b06b800660a844c003abf8248001208026530034448012162bd0000e0517c4001608004d5600d08802c071270006a08036b900b28c80060fbe50001e,
  0x8533990001ac804008004ff00e4e48032c82e38005a1ac224004208019ed000d90804c3fb9e8001808b970100001880a4080a1a5000740802208014b700237c80080725ec005804a4540434066f1403780c5c140102224660000c0800b5d02c0f8801001b7f800067caeec00240620ac007801f4dc00320800e7501810080460801697006414805a0805fe70003c0804a155aec00188a658c00360da4500006d16e7c002208004c1004a40802a08007133835a4801e080022380c7908038083178d000140801c0800137075348800608006cd028d7c80a410388c049608ba78b000018802a081b17900009c80300ec31c0030aed56c00120800301004d10806008002b30362108036080109d0142d4801a0806341002c308064081f7f30001388024074d6000c008011d10061e08164b2d37801aa08009350076b480100800ed5031344800c2168ac0032,
  0x8068c5010ff480166c4590000810000250e6000800a08506350001a48018080064700d164809c086117700012c80a20801d9f004d40814c431fd800b202bb540032080055105432080060802bf300398c802a327f800108081794d0000d08312188774019e0452b0001c080775900e688802a14532c0008060fec003c0d98ac0034073af400960802f27089118802496db60000208027e3000a24811e080a5fb002d60802c03f038001c0800f950c7bf0800c064f68003e03226400be080266501ac40803c0ea6a8002c0801faf0013f08034c438a800b61773ec0160a84e0c03380803f3b0007fc80520fc828004a08011630467d4822208647000c0052570000c080240b000ae8802e0817ce7002904800c080058100840c8012080090501a040802c080041b02a898807c591db000020800ceb4169b481661a78a0000c381198000e,
  0xaa064f00000c800c76355400300fc384001a080263f003e3880360b9f95300000480283d527c0060080016f00bc4c806e7d248001fc08003139967f8811408011a70055e081a008031030009208058032130006c080156b02488880c80800dbd24dee88208b21628008c0801511015d60800c49c73800a2075694005e0802be7009cd8801808dc5c5000018804e08001fd0c3c6c809608004c701aa90806c0800b57211458802cd230e0001e080010777a1c4800653d7d80028089f5bd0000d8815e1b45dc00060862909000040805a080275300d0b4800a0bb33800440801d95029fb0803a808cd401f2080138b0016c8828e0803a5b00eebc830001bfe400e608687a3000050800a0801d4b00738c800e08044bd01fd8080360800be104c954800a0803901000c0080329815b4011208173b10001c880027db514003008016f9000b24800a080002f157b008002080327b05a164801808145d9000fa48048,
  0xab26b4001c08147050003fc803e02fd4000304356200012080d53500047c80220802f8100cf78803e080be790039d4801e080006d5fb9408130080092b780a20808408003f1898398802c080079f00bf8080f6080080f5ff38480280219e4005c08043e102732c804608000650d9b0080aa22b79c0268080ebdf0007a4820c0800773003284801c0801025042dec805a08084110008e88032ae6e9c003603fcb800040bbb0000f202d2bc00300843fe100022c802a080191b012598807608d5dc002c09504bd00003481320802fdd007dc0816c08047cb005f58800808a9165000028801612501c0026080003bd79f608028ce6c10005a3112bc008c04e7dc009a032f70008c1d7458004e14291c02920802f5108a13881e21d6534007008012531dae1c804e6e734800320802c9303da8c8012080cc4100109080040801e0b00088880540801c2b000fc0801808030cb05a0308006,
  0x80a0c9006ce8812635c8cc0024143674001663043800020862bc7000124811e08003c7032e38801e0802fab004d1c816a59057800486336680058080121f00a6f880ce08025f9001d6c8106377670002a260cf4029a01b5e8037a03175c00902dca24001e027938001e0f1724000a8bc278002408002ab072cc08002080224b002c2480360805dad00f590808808001c90146408026080621d00883c80c409ef7c02480204140070080109102907c8014b3d544001e7c7b5800280559380008080082900290880045231d00066103f8c003c08001fd04b2dc802c080b65f0005a4806657bf9801ba08000d39ce5bc8050080072705719c855616ef78002a080006108000ef047785000e080036dd31678c04240013c000a08007dbbd1c80803c0800aa94ac4788032080123700107c8052080019108002a505760101508f5620016e22b0fc0008,
  0x47a564000e0816547000b78802287d134005a093e100084080245f02257880ea024b7c00c2080041962f230851408173ed0007c88008082b26500066880720817c590001ac81900800115010a94800e080262910539880360310cc005a080115f040d68819808023a701ae7880640800089045ba0800c08475990004088056080024108002bd05a3dd000a130f0800060bc574000e08001c901c5a0800c0d1ee80034080006741dae080486105f0007808080770003608018080955d0029708020100450000422759800120802f4b000f6c809208012c10176e082aa02f5bc014c0802e6f007f04809c08930c02b82bb49400060801a4d1b2d80800a0800c9d0496ec802a025398000c08006c5014400809c080016f948b588054064fe0002404d2380020080148d0043d880e408004450910f081540800b29022f38806c08000c708005170210f10006274f8c0068097ebc0028305b14003e,
  0x80b53f00037c801e0804ee9002bd881a80800f59052c988362080074500afc480ea080041b00430080220a37cad00000c802a080010d010128804a1437c4000408315250001d4801208006fb04936880020800d690b1cd4801e07dbe800160807d33000e348092133738003408004a3007a10800c994938005609df1c00760801609018c00803e08021fb08e24c8016080009d02b3c8806e08a4cc001e08002691422408030080015b3b182080ac04f3c800323ef674008e06dd2800aa7fd20c001e080005302b6b882d60800d3d008a5c82be4e1cf0015c5e8508004608001f30ffa1480200803d1900127480240800edb002e948010080016f017664801e0ded380044080032908007e1006821001c239808006616f6bc00060df5300042080492b004b9c803c080085f08d6fc804e080025708003970123a900240837c9d00009080246ec8f800081101c8003008002831e46288036080056509c74c8064,
  0x2fea0024408021f50fc858856c080052f010400801208009fd0166b4801e537920001e08001fd38d05c8010b274fc00620800cc700c680800a080007f080042702249500122078580078084db5d000258801808000430a0a588032080031d2f0074806c081505f0000ac809c093953700002c8072080071f01507080460800a4901583480620f3e8000dc08002d705ee48802c49c07000040800b5d0113588042081b70d0008c4800e5ca0c800360800a7f31be54834008019ab179a2483d808003fb04eb64800e02ec100156b42014001208005776cc040801e081883b000c34810c08010fd00a88480143fc7e4007208023590469a08010080006b08000a7199ec100264dda94001601fd88006606c2ac001408009a3065c24800a061d4000c808000a308001cf1bb9b10016039d74009001c3d4003608432670000d8802a08a50a900009c801e080890b00a36880300828535000138801a08404c00a20804e170014f08036,
  0x133af4005cd31bfc002a080069d0d23d0800617426c0048164324002a0801ef71045c0801204dabc004059961c001404fe640012d1d0700076150c840020212b34004e08000bf15a888804eb7a36c001e0800f4f000f70805a0804bad000404802a08034570034a884ba080a3b70005dc8014080234501601c802208012b9061368802474f400005c0804031003b08804602bbcc001a0800f0d13dbb884384a6f98007c7c7460007425d7e80070080018508002ab06f10900320804459002d64803608013870df888801c08155c3000450801208029e9002a6c80360270c000380587500064285ac8002a3a97ac0008080010f080068500f53d40340802d1d0031a4807e08003df5c6f40801a4f89dc001e81f67000d60803cb50014f48056082a52d0003c8801008088ed004b78808c0817b5d0008c08004317c88012208003b901cb44801c0801a2f000c24806e,
  0x8017630075ac80a0b6bbb4003004e5ac00189bd75c000e0ba7a8006a08005db9577a48042501360003c04ce78008a01e0fc00020812761000230804808068b100058080ba0800e3b56d58480220800af3004728800829c8b8000a080b69b000384805008060790004c48046034e1801ec0800cf7001ce0832a08007db003a2c81460801835012140802e080a7590003548032080085f021b00801c0800dd5014778802004376800060871d610000dc801ca4c39400140814dcb00019480281595f4004808018c70021fc802054a67c008a080010700e12880300a2689b000008804c0800fd108bf50808a022ecc007e0800199015d20802034a4e0006c0806bef0131988052080018d0338c480681af1ac011808029f30842ac8050038ccc00827fab8005d608002dd005f7c808401eb04005a080042d0c5c888066978234007808002ab0b4c0c80f62d3090005a,
  0x80044300909c80ea0e2458034e080020b3c9114805008011a505dafc802813bb0400302daa94001e3ebe00000e0818a3f000844813e080094d001a188012182c74007c4800b40008080050900305c80309eb0dc0024082ef33000a6c80d2080098901e59080a00541b00018080f563001f80826c686e7800b8089a2bb000018806004e3480002080055137335480780817fd1001cfc8004030e04002608001eb0a877080460801afb00246c80c047358c004a080134531f5708006a5cfec002e1006f80020081c675000428806c08002ab07b25080d208c38ef000014802a02796800ca08042d300170480625ef7c0000a2f6244004e8e1070000c600708021e61cffc001ca1c6f4003849f8dc003c42ca4c000a084fd270000a8802050e448001e080a65d0016e48090279e14011e0800923003750823c0801c730e54a8832a,
  0x70f6f0001c117888002648b0fc00340800fd9009b7c80e408002f538db64808408044fb007aac8092080017504841081720d8e3400420f1878002608030d7000ff4801603aad00024065298008608c0a7500003480a8078aac012c0804e850003dc80888960c401320803ffd001d40804e080024100dfa482ba039cb000b408a598014208000e908ebe48012080fcc50005a0800808137350021b0802e468f24004208012c11295d0809008003011827f0801a0804bd901606c801cadb55401ce04cd8800c20784e400ee0840abd0000a88026080059f044fd4805808088f3000984802a14e7b8002c05b3000012136b74006608000b502a370806a0800cfb46107c801e080003b0800137071701005c08018430013e881f60858e5f000084812618681000d408005a717ebe8800a1d388c0014050744009008006cd0673dc801208086ef002078801e8347ac0058,
  0x49d98002e4bf6cc01620800b650387d881b808025d9000c6880886685c80066040d640026080295d00b0e080582723d000200369700012059c8c0082c0b2f800ae1100040006080dd15002520805a13a9f4001408006a30058dc807808059d1001514808e080021d0b0ce8811c0820d6b0011c083780905f000124bf51400a804a3840042080058f00b2188010080010103766880320e6e4c009a08000c101eba082840b9a98020a080022303749c800a7a0fd0003e0800fa30071748028b44c14001a0801fff002fb0800a0819afb000264801e26bda00014045a48000a0800607051d8c802a080006508001bb04cb31003c080024b3f9dc880480808dc5000948806008308110005888036080bab5004a9480c603bd30005c82ad6800ca08003f10bf28c8006084b72700043880aa0800f0d06322c815408024af0159b4802c091c2400420524e00018,
  0x5eef5c001c080cdf100483c83720800dfd3195c0804808000a707d6d08042083a6f3000084802a0805f650070088080070e28000c1d68c000580800f530c7410800e74ae6c001c0d9e540020083487900007480060800b997184908048087e0670000a08066035f9c008a026480004608016e129787c82a60833d490004f882ac08022f7004350802a0801763011f4c800e0808d0100caa080180d30300012097a54001e084fd000ea2a023c0262052938015e0800ec3000f7c8018080017b0110cc80820800ef9017d78807adda874008a08ecc00034080001d087f7880660811bc70000cc800602dd8000020278e4000c08000d30ab434801259fec0000c5c0b28001c0806845015f9080543069a801460427fc03ea705448002e080052f0ea57c80181872240014dd75a4002a080d6030004a080be1a991c004208000533467a080a4,
  0x4de848003c080035f01380080140b26f57000008805a16b61c001e0c5c18005a0813fbd0007dc802219ebd000085646e0001e080018506a0f48012223b8000701d6820002609f64c005208787000540802bf90230b881b8080023308004fd00e61901b4080115902d4b080140802a4f000898800408014d502c400802c0800101015058802208010e7001f5c8002080685900f160801e08005bf23a3f480e208002e712f2a0801208042890066548054080042508409c805ca00b8c0004080189b18822c80ae080110b00109880d20808d0b006e34833e08033eb000d58804c0a0bc000c82bc1b0004008fd32100003080021cba6c004208010bb0132b8806c0805cc3000530801608000d302a15c80660804d9b001b1880080849dd70000c881da29d6ec0360080013308001b70940c50004dba374000c22b7ec001208030550041d0806008dd989000030800c02a73800120800a670b70cc802408001752c2ee48038,
  0x80399500040c800c0f9ac40022072318002c08006790b39e0804c0800833034068800608036310006cc803007e51c002408008db01b7a48042080013d02ffd080c8080008b080051b01aa41002801a4f000c852a6200070080003508001d30c1e01005c080068301002880280800a7511a1c88012080329900315c80080800f5b39c7cc8004080028d07a2a4806008721c0234080069d1fa5ec84020818721000a508078081126100276081261c7a9c00a802efbc002a08000c701e4508038080047f05b540800c0509c8001e08050ef0011d480421fbc6800dc06d530007a08006df006f7c801208001a308005ad012f3900281dcc2800560806c2b000afc8004069f24003808001fd00b1c4800a080258d00075080140806193000ec8802422286000360805e0d0076cc801813ae2400180557b4002e0803a4b00049880680837e3b0004188042080120d000d4c81360801693074e9880ec11ff60047801cad0003c,
  0x81604f002478801808001af023a488006080bb6100080480120800aab0064f8802408001a508001b1081691005a080035900720c80064c8b7000320a101400120804043038968802e05c6c4018008079ff00057c81a40800827001e0c804e162b2800146695e0002208005f3003bdc8080080953500022c805a080758b0003388034080b179001140804e13ea14003e0472b800b40b924001c20cb8e401a408be9a300004c809621f1a8005e081e1c00200ba8ec0034080068504c35c802a0800241043290803c5c68f800fe55759c000c080962f0001cc804008006793acaac8026035b28001c08082f9000780803208002a100de94809a080004908003970c18d900a40811a790008e0814a0a87ac00600800577002fb481e40800cb90061a48042083313d00030080180213300054032598006001cff801880800d3f03707882280edae8013205d25c00f60501880072,
  0x94f380003c0806df7014808803c080079d00b910809008000e3017970800608001f700780c8002080240b000e60804e59cd1c0034080052f07038c80440a0a6c009008055ed0018448106084baab0001f880720850215000084830c65e134058808002f500708c80a808011ab04a0dc8014273f34002808013933bb22480808458dc00040804625011a248030080bf870059dc8024c7fcec0002080128f004420805a0800e75009fec800c08275ef00010c802a3a8800001e0800269080092f00601500240800a2102a81480300f9154001842e804005202710800320800f7f023aec80ba0803a2b00127080ea3162f402700287d4002a08008bd01b8c88022058614007408007cf035b4c804001d5bc020c06a9e401e6a5c598006a0c42840122080027708003fb0152c1000408003a12aa608802c01c6a0005e082dbcb0006fc802408007db0b4d2c809642387000542767680048,
  0x80074502675880487f31a8001c0800779100a708024345bb800064b9ffc0074b7b09c00360802f81000d88801c08001bb019350808059687001920b8bbc0060277c1c008402aae40016493db800420807e350019748018dcfd64004e06a0680036080110b0050ac803c1452b40080080280d00d234801c0804a570013ec8008082ea5f00007480163b1c30003038d3f0000609b1fc00381af0cc00dc171dbc032001efdc0450041c8400549f9b54000608506d7000338811e311eec00de0800d55308550802a080011b0a9a7c802c0801c99012ba48004080733d0002c4802614a1900082046e24000e01d4b0000411bd58003c08031030005708020080015101e370801c081ca210000a88068028e5800240331400018080446f002c50802e0c92940020ac5fbc00284756bc0012,
  0x35efa400bc04ba64008a089638020808001eb05e878801a0811fd1002c14807246bbc0005e6e601c000608016330031c8808696c5b400067b00e000100803581005040804e0803c97059c34829409762df00000c80080837e1700026c801208002e7005048803c1177f000060596a4000644a278003a05f0c40024080013d080022d05c965001e045e40001408011d1054fc88040150b2802b40f1f9003fa0998d6900000c814a0800e212f8e7880380a8c5800060a17a63000014800a0260e800780804c930156a880208491480010141258003e080cac30055b480482f9114002a0babc80004554160001408006d312f32880c408032ad00147080360801433004f14802c080122314e9e4802801c7c4008a13a9e800020800ac1003a4c80d0084f73f00030c805ac5e9500008080406d023120819c080a4ad003a988404073b200234,
  0x1b6b4000c080023906252c803c24ebbc010e03fdf800120805e1b014d5480780b96c4011408f93402660810da5000430826a08000a71735cc8034080045d484bb482220817fad000630801e2e4d54000e08002cf0056f88058080010d047dd8802a42d2b4003808535d3000124809a2057d0002a081b9d700009c801274cf88001a08005cf023a0480226a6e6000c60800b0397449c808a0800257ceb5008014080048b00f188802a0802bfd008534801e2a5a08000c41fbf000463dfd0400c00800db729486480c808002090184cc809c08214ff0013c4816008007130c25bc8078080187104517480560822e830013008078080025101ded0806408012c101a86880b008196b1000ae88042a527ec0210116f2c000608002390e3308801003b808001803bf280060080469d001068800294e3940010b300ac002408041b70076a4804e080fbb10001208372080013912ecf480e4,
  0x30828002008004c1aeb618801202475400820800035080004f126001003e1131f400340801a17000ffc80660800aed001fb0827608514c100011481b208068630016008082042f9c02c6080103f52e7308078080910300038080ea0807a050004dc816e0804f250026508016080010f08002bd049c1500120a428000180800d1f00d71080300dfa70002a38f7e40032439e080094a6db500014080009d01f0188028080254b03013880680aebf800420800d1300427c80ae1e58b801785bace801f408001c1078eb0801206199400220807c67007ba8802a085571d0001448038126f4c0046082aa43000168804808037c9010e48800c0aafd0004e5d765c00840ebc5c023008bbec1000034802e4c7f70004a0800493013da4806c080c37f0051148016086cd850000a8800e48e53c0004080dc9f000114807a080006b9dc8a08006080ac9d00abf480523b58900026080017b01eeec8070,
  0x1cdb4000461913400ea08001c905e050801e0bb71c015c088fe9f00003c80260978921000010811e0854cb50000cc800e0407980078081eb5f000148800401c44003864d7bcc003c3de094005a0c4768000615edd4001c080357d01d09480062b74a80018c22758007a091f45f00001480820c3ff0003208785c001e080518f0027b0803a022c8c00024085080066695ddc0082186c18008c08057a10162d080520216cc003608000959a7a00800209469c005208009eb1dd9a8802a194fdc00ce7be3c800125f30cc02fa0a87f0002808002f506270083d408003730346e8807c080004717682080440afc75500000881ec0801e07000800807809946c900001080220330e40084080097700f74480440805f7b00109c807008091f9000474800e0802c7701a14080588ca990004213e5f400c0086ef3500003c8012,
  0xa3ae0001008006fd3bf10080121be7e4004a0804bcb0070288094181e600018080b80f009ed0803c461a4800440801a210596908154080c839000a9880ec08123d9001c3080cc83126801b0080035f0147288166082914d000894800c083b1f1000354804e0d15f800ce0b5bac002808004c7008ea480e60801391008ec080160847d2300003c801e081ead3000078800e0800623027c64800408012df00702c800208052db0082f0804808052a500c16080fa430ee4000808001cf04674485c8124cec00e00803167000ea480fa0805c87000738800e048afc000426535c00840802ce30031d4806292d87800100801ca5165858811a0ccf9c007ad42fa0001008119a70037808032080440900082480180800cf16a337c807808007b5018a3c80ac22e09c0006080015dd6918880c003316800ec08011271f88c0800c0804b0b0046788052534f0c0102080010708ef80802608005d5024d7c8204,
  0x800905039308800c080146f028c30806408000c50d29d8806208002a1011ee4800c7b2b04001c0800f5900b7cc80320800acf0035b080520800191374fc480320831cc30000c8801e0803023000a6480221495f80068081ebed0005f8800608018df04eb2c8022080e55700040880480802e5b06ae7880cc13b6c00030083c851000060805a8bf0d40044080a6f100033481f20801c4f07d540833a080009708000ef089305047008001a50ad2b480160800745024e40804e08007b50b80ec8012080006b54a080803e08268eb000244805a080034700eab0803408004810042a88014087db85000040806a025cd400321cb7a800340800da30a956080200ae6e0001632d324000e0800c91007348802a082c1890003d4800c08173110008b4804608005771bbee08012080090702d74480540240fc004a0801ca302e34080ac6beab80018080aa5d0008b8802408023ad0d755080e40a71780038080089f688028804e09ec9c02a6080835100f1908018,
  0x414880130656f8800f608006f71199dc82a8032c6c00d00c5d9c006808014d50127e4816608001cd0601808152082865d000074801021299400300801795245b8c80442620b4001c080058f0076bc8014074a74009008012530018d4800a345fc0011a04622400b40800ac100615c800805dbbc00060800f530158a8803c080059508005fb0058d100b80800095080045d02c16100662fefbc01400801f9100ae7c815a081861f000d2082060800295111dac81ae083ef800023022e400400805e8500abb480500587cc00c608003550070888052080268100261c803808043270193fc8070080006d05e64480500800fef019bdc800c080a9310020a4801008e819900003c801208b09800183254b80002080103f001f6480580527ac0048816a5c0116077e1801ba0f79ec01b60806c31005da884e20d52bc004246de1000461c2fe4005608027af05ba988018,
  0x80083301536082600912cb500002080f49f7278001e345bc400120802bbd009fd8808c08000470341c08102082bffd00079c803c080fe2f0023848082080b4e500a440815608000ad073cbc81980808eb10020ac827c18af44001408000b304e98c80180cedf4002215a7100044befd98000c0705b000128447fc003608007bb003fa0807e0824daf0000648004196104003808028810007e4805a425158004608018850025448186080006b08000c51be9a1012613c3d400140803b4004e080834d00551080f05e945000100800d6901f170800e080067f004d54811408124910000f480dc08158350011dc8042158670014a3d329c008002f71c00d808018c1002bf48070080049d0761c480140227a400720801e0b1a3b6080e40801bef06635881240800511003090800e080061f06a51c806608024af0012e8801c08023d50010b08096080099b0041f4800208007cf309940802808002a5082d70808c,
  0x8125f500143481760800f7f0326c0800608039af00610c813c4245b4009008098dd00888c80384c76ec019208904e700003880300924753000028801c13ac70000e31c514002808004a90a69bc80b4302b5c009c0351b4000e087548003003720800460a08fc0084abf9e4003c08030fb002c34805036da14002e08000a708001c9136ce100060809fa30003e4809e932018000c080247d040c0080761c9c8c00660802cdb0122588024036600003e2eccf402be59f33800820801cb70215f4854201a18000a2053b1c000c354e8400cc032d64000a08625730000a8802a8e443c0012080378d04b300804808007090a8cf0801808058ff02cdc0803c174a9800060802b4b010464802a0801d4105e3388044080652f004ba080a0080ada50001e08020081fa6b000220805a08009a901b3c4804608082430004208006080505300054c8092080759d00ce308088,
  0x971e8c003202e5200042080d397007094801608107f900021080600c3450002a080010d76940480c00816b490008c4801a0800fef0014988082198a8c00741c9e3400100860ff500003c800e0a9000008a081d3ab0012bc80160804d2700ffc0800e08bc4c002e19135800320809deb006c748042021f20006c0af0e03000008800a08058970052ec800e08000b3080028d014639006608002c5725b0c822e03bdb004de8ca4d4007403b3b40006080358f002080802208018550d4484801e0801eef000c00802408021410b2638807808005a70043f8800e0bf7bc00240800c311523548124080217300d26c80080800bdd0522748004c8c3c400c80aea34005808acf8d000024815202f62000340a6ea80134080008b08002770ea5b10256080017b08003e502a9e5003e0800161398c088072046ff40012080008308002412340a1001648408c009c0b160c000c271d1c00840231b40078,
  0x8132ad00058082d008006ad0072e081ae0d422c00240803a63019bcc816207bf180042080051771d9b480440223fc003c08057610006dc80480804eb300319c80769389b8009097bc18007408004550047308036080013701cd8c800c081355300032c812a02ae88001a0801c7300325c801e0805eb7000638804801e1b8001c047fa000960805347001c448320027fdc0280061c2c00200b0b9400b408098410005148058080047f02265c80180803383001adc801208003011759f88066080153d0025ec8032044d2801f20800d0f23a974801203bd7000822f0e8c000608019510def0080127d56ec00120800d01003048804a024ac40022110220004808000e37a1390803e033c2c002e08000df25b378802006ce08005e080009d08001e702dabd01d499f0b4008c03b474023808009e3052224826c0835b0700017c80784eac3c001c402c240024,
  0x35e72800240803d0d048f90816a1e86ec01f8035b3401f21455e8001e08437170001e480ca0802429001a28807e0803d910042cc802a080043f004ea8800202c5f4000a23c07000120cd8cc000c42566400061bbc280096080356f0025bc8090080040901808480ae07b420019a227bfc00040900b4d00002480020556600024082a99b000118802a0806d7b00e32c8010102474002c022cc400c671d2c001c002e5c000e60801d7d01ebfc816e0865a800900d2958003408006cd73ff508084080821f000288800c0800d0f014f70800641bd4c004807c05c000c026de400b001ccb4020802b67400120808c9f000a38803e082b247000244803608000df3338c0801c027168001401d7200028a7a6f000023ce0b40004080244d02016c80cc08003d7015924801e0804c990126308006080927d004e248092,
  0x8029f3000a888046080283d00987c801e5b6b9000740800e9500e2e88018080e3c9000db8804c6399c00032081133900030480ba08004550079b880160800f17019854800c2555c4004e080417700b538805607ba240024031a3c0108034a5c02c208016cf0bc1008054081d9e9000798811a08a890700003c807208070a5000fc080560a17ac004808a08fd00005c819208019a9005f60804c080690d001f688078080001f1b6a9880c008000e903a12880f8084056d0000c88028052ff800081b1a7800165461a4004e2706c00060b7ba000078080072716cc5080963366b4001a080002f07a170801c08004b1006468800e081979b0009f4801c3a4cc4001208009f7029d0080c20801c2b003cf4818407e66c0014080365300085c803064d51c01e6b4296000400806fe90007e080480dc9b0000e0c5aa8100000480c69098c8003a181cbc00a2080014b080038f00f031003c,
  0x8007d3009c7880c80800773a5e1b880700223f803ec946bd0001e08052970007b48190080091d76499480620663700016080107313b6e48038380a2c00340801dd705b41c80c618000132f49008020090d2bb000040814246914c00187b333c0014080079d444ee48016080038b1a8a88802c0800649011fe0800a08015971fbc84800e0893d3f0000b08016080064d0137f4805a053bb0003c2dab18001e106a1c00120800bcb00517880664a4da4004a0801849031c78804213f6b4001c0802ec3005394802a08006b9003a988020080da51000188809c039ef000e80945c0002a08001a500f6b481700506cc03460800049827400806811cb100016080015d080026902a45d000e080017b9126f88010080025f00d2a8804203285c0002482140004e080332f01609480c05d3c64001c0802501002d3c80b40806871001be4815e0802d71009808822605733c000801a86c005a,
  0x8003b34797548024080061f004eb4801e08026cb00355880127c548c002a08016070072008024080353301beb88050080452b00264881a208206590001bc802010c30400d09cc7440048080440900576c805025f1d4002208001c100828080440800265066e48802a112534000a5ec710006e0802267005edc800a08001a500ebe080b408b979d00001880181c48680336086c04003e0457600010080089f694800803808007cf002b10805409fe383000008805a08776ad0000ac82280812ef500080c8106080051101bf48800205582c00a017a95400c803b02c000a0815ef9001410805a3c7194003808753c0120081d8a500023c80f438b1c4000208004ff037d6080120814363002b7c806c05380400120800337048b8080106ef7600024080ac45007ff8802608f04550000448040080373f00a764804e28a370001e16803c00f80a2f7400421da2000004,
  0x801b6500135c8026080a5d90035f0802a05ea2c01a80469bc002a1e91c800022871ec004808045f501b6a480180807ef100040c80960bf7f80016082af2f00021c804e18bb20000e080017500aa9c80a803064c002a08066b5001de08048080006b08001e70384d1003c03c808004c08000e90198c0803c0801813004b78802a0be2b400b40ebbb4035a08016f7000d98812208005cb0b51bc8070080094f00e51480920805135002b9080100e2dd000320e5f7c001208425570000f8801612d7dc001a080018530f2788012080430f008f9c801e822bf8007e0a88e4008a0800167048db884f8026c6800060f4d6c002207351800301a521800240801a7b018d50802412520800360822b6d00093c800cdaed64002c0801bd900430480240802b99039f44802a04bb500156080bfad0003bc8024ae7ff401300a42d4004a4294b80046,
  0x43cac4005a081cc250012c08098080078b0b7f108196080139304a2d480740b2a6c001e080014b08001c9016241001808004fd00bed08054080083f003e48800c27e2d00072080614b0050a48016080069d006540801891e1b0000878f100003a08007090f8f3480080971ec00060802f09007c3080180850fdb000040804c257a7800380dda68008a0802a550012bc80fa0800c73013ef0802031afb000a808abcaf00002082640800a1f0846988234080197901619080100800ce3014cd0805a081846700137480ae080006b08000e31032c1000e29687c0010080023b30945c802408176e300155480180990cf9000024801863e2bc000c62e6d40080081a20d000cd480cc080181d0015c48048125324001e038c600010080887b000b4080e608093dd0003ac80ee081b8770000d88038080b963000e088172082836300009c84ec57b79c007e0829fe10000f0800c089281b0001088056217cfc000a08002ef0a91b8807e,
  0xa085c03b47342ac014e080085101b2a081f40801a891e384880660800c9d00401c80182046dc00040801525013b84805a0800061080008b1dca010008080062b2f50d080462be33c002a08a636900003080200800419019670804c47b78800322a763c008e0802ff9001008801232c27400541aefec003c08000d31918bc80062208a8001e4cd7540008086794b0000448028080b98d00054c803202ef4800700ed828006201c66c014208003e501194080de0801d9f003fe4801a08006ad02243080b813a5e002b80800d3d01dc1083b0553d500064021dc8004e1b65ac000e2e90900054c72c38000c0802db5000cd0807608aa8c00420854aa90002a080d208001af3d4214803813f8bc00185579fc000402991c0048080094d0600cc806208003d700ac40802a08168fd0006a480907b17d4006a1450c800720800d690022a48510,
  0x8006cd0075e882ec0800139579db0803640944c0014089487300003480400805b0f0003248054bff574000208005b3043310801c3aa0580008080f82100011880300803edb000478823ad3dfb400a61f72380072120f2400d201ce6000200800137021020804e0800d3f835cc4800a07dbb00072047b5c01aa4ade88005c57620000660803eff0055c48052c9cff0001a0805c29004894800c0a4404004808299950002a482ce08074a7000828802a10556401140802dc70329c480e008024f70438948046080022d8e8f9080ae33be8c0006627b88000e1d32ac0016080020900b9a080260800e1d014a3480ae08019ed13df6880760800b9b003b4c80327997a80030082f03b00063880ba080931900052c818a0860073000240801408029ab000bc8801808003e501dea880ca087896b00008480ec08002770800313009ca5000a08074b700f5288044178d2000100800fe90018c080ce,
  0x3a084007008003fb08007f7005fad02880606e40186035c2803720eaf6c00620800bfb239510809413cc68003c03a3b00002870334001e0800923002b708022037194001e2dbf7000e40807e43002088800208023bf00133480180636bc0018098824008a2439700030bdf13000540d1378006605833c005a0b1dd61000008806041c28800760803c43015bf480ce080026b2470008006080236b0021348018ac9c7c0028080096b04776c80bc2340bc00240803941013214805a083703d00010080d80800071080009d15d391002e59c43c000e08090c10002688018080082332e328805a080268f03049c803662e8880010311cb800aa0801459000f7483f602f608003a0800853082a64801e080d62d0016f8805002898800700500b800060455dc003608000df08000e92a1f81001e0801d6300e88c800209024d9000040805e080555b017a54800e,
  0x81d9b300192080e408000e305d4f88062cc467c00460800d1f648c18802c17bc30006c2ac4e8008208018f500558c81b0096e0400ec22862c0052d1896800a40804f8100527080602fa0d000b20b039400146c1234002a07fa3000180bdd60000a01b8f4000808000b3080013d01f1750012080063d00246880480802ea3003788802e080025f52cbcc80c82f1914006a023b98027c0801e8f00087080f20883f15000094811e0806d7b00081081bc722aa801fe0731ac002a08005a70821e880f00803ebd003498804a080458f000944802a081b671000320804e06088400720cf320001c08001a51ee53880500800d2d829fd880161327ec001e0816da100012080021c7d74003601ea90005408002ab080055100d8f90076080c56b00029480aa0806d39002828801808002a102840880360800b890024348022100001dcca9c880380304180168084ad19000278802a,
  0x3850c000a082b1770009c080060804df900960c80180803659038bec80060805cd10196c88032056bdc00520c0d50000808007cf0057a08016080044300747c80e404ca9400b40813b250007a4801e08007f70049f8800c0800a673295b080d408070c7000a88800a13a334001403707c000c0ee43c0126080375d000c98800c02ca1000161559ac00e408000f1080015d1f5edd0044080317300694480f6080044f0aa4c8c0d808021850459e8803a035ab4037208000ad080015b108f6102660812b4001c087105900018c822e080005915e2808002847b040010080410b00246c800c080092f020274803205c62000163443f4001e080143b006d088032078f440030194e84003a0843691000240803608000e501113c824e58f4c8001e08033f1000bbc800c02b42c001e08012bf0203f8800adaca0c001a4a0420003a080074f0038ac8036080035f27018081280811f0b000d308388,
  0x50e8c000c60da4c0002085eb800a00e1828008a0804c5501f5cc81bc081b4870000cc80d814150403ae0967500008080032907fee0807644661c0032092184f00001080880811327000480810e080637100045c81f277c880003201ee14006008004fd009c948004456aec001a082e259000220809c01bcb8001e08000fb0800419015ced00403815340014738664007273586000307842400016085dd6700008480320801a93001930803c080065b004ca8808a080080f15c764805a6f3290001c08154fd0000d8803802292800280800c73017448805008b0d230000388018080c13300090881ce101cec00a0214ddc00320c1a4800408c5d580026744aac000a02e3c800120800065080010f0e4c3d00a407258c0190081fdf300014485c608009a3013e508010080094f0c90f08056081d60b0000ac807e1b14a8000a028cbc0020,
  0x6eb3000a608a503100006c804e035bf801a608057a10023ec804c334c44000ea2c688005a0811695001d8c803cc589dc026a0805efd025e08808e165f2404e60800833066f00804808003b9014eb080140801f010009388030080085d008338800424c9600012c0e694000c080624101874480240800fa10595d48020080259302e3c4804e08001f305018080060803f5f03cbd4801e0cd65800603de1b80016c78024005a080594d000588800c183d800050080848b0036e0806c0800f47003c88849808012372e83e880de080040f0044fc80a20801b6b000f08814808000d3019758831a080009508000bf5472bd000605bd38000a0800e2f00198c800c032e1400120282a8005a08000e90bafcc80080c78d11000004805253f2500002037e7c006c0800b47991d44803408006490054cc802a082809d000468801808047a5004ff8800c061170008c080055d2391c88030042698000a,
  0x83a58f0002e88012080035f049a1c801e0802ae30012a880240800335004d40803223d724008e8235c000120839f9b00006c80ec081ab6f001484804e0887a4500006880ca3cf53400440800e1d02c02c80fa08003d72039b8806010db08004808001d336d878804408004091e7c4080fa08011fb0024e4827c08253790002dc80360332580038047ed8004c08000c70286e080080805675001570803c080263b012388806a086454900009c80d208000e3080037704992100680800c077424508028081e4a30000c081a602cd9401ba08002d701c50080080800abd0654508046080010776a994800c0804e8b00419480021a13b80090080653900045880240831ce7000260802402fb4805d40d2c9000420800565b1f78c80020800fad0c5fa880480801c81001528802a036ddc0046455fb8002608048cd000a1c8058080284904c02c803c080094f0aac94802c085f83f0000ec80040802a2f00a68c803c3eb26c001408022bd001eec805a,
  0xd9dc4009c01fc5c000e028cf00028084d4f5000360809608181030003b4801e0800fa703bec880740800335007990816808000956278c0800a0804e9b000384802c2782fc018c08057c500afdc802808001a508001cd0887ad00120b5308001e08000c5080024b017815001a27839800d2030d64006403897c019412cb0c03e25caf000048133650006046a73000f8081980b000c408004080acf70091f8800611a654000e25489000482d0700001e08001b708005b3008b3d001e01b0c800fa08002bd09eb5c809208015653310d080d6081228d00011480301ed25400081cd66c00220808293001890802c08072cd00848880b408002a5011510802e07cc4400420802065000870819408004276552b88090085782f00005882ac025730002e8f379c003227b63000886fed000074080010f08004c103b21901da080004704a48c804c04cd4c006e9031700004,
  0xa81260001808009a911e7d08026417f94005803bc1c0018080568d00294c801a1ab010015a080120d070674805a84b1a800aebf907c02820800d870029b880f208002e301150c819801acfc00180426f4020e08005950071e88014080009d09a600802205991c0056cea770009408001fd038f8880180800bc3002c58814c056a2001a408050e3000808800402f070022202dc9c00120802593005dd880260859ec30001cc8030cb5e8c005e080215b000c00809c08009e3012018804208004a9c1ee1c81040800815006c7c80ae2847200084058d68000a0800cf11fbc9c83900801d99005ae48012080517102d78080140802c2f025be880787a86b80018080229101382880280803ae1003ac8807eb5064400140c02ec005e42d518001878946800500805dc100207880243016d0003c083e3f30000588088091cf8003621aeb4003c,
  0x29163000d808006ad00ac2080600c50a0004a059884001e080027702fa10800a86666400540800685004df4800c3bae7c006e0800cb901b6a0803608044530051ac80420c0b5000040800ad900244880a432c02001323d7b1c000a08009ad0159d8809001c2a8003e03f39400125e15e8000c100008bb59750805a034e4400460962539000030802c080236b0bff4880a0606018004808000250c442884fa12d24c003605f008001e1267c400360801505006ce0828222ae9400240809cc1006d24806c08018b9001c1c802a0800ceb045cb8801c08496c30003f0801408001a508b7f8804207a894004208005cf0157c080040828b53000858807e080661d000474801e0801241064500800c0800fa10a1aa8803204418c0048080e6e90031cc80064aa6280022412f8c0038099a97b0000148022080ef95002d908012081e76900045c80662dc0000090,
  0xbd8e080144080015d31b2a081ce08d93c001403ebac007c04b5f402220800035080003b1a90a1011a08009e30028bc807e0885eb5000030802a37a76c003201a42800721e6074007c08008ada3c2b48002436c78002a080199700c25c802a08001cf00b2f0804209c413500001480180800301283f548036516f700072139c9c000687f4a00010080038b6ed30080620800eb904fc4c802808008cb01052481fe0805e85015e1082c4080019908003a1045499000e08019ab0961b4802201ea98000609b2c3300000c80261c9870001c08002d7086f888068025b38004608036350013d480ae080031379074080020863bc006605275000c608512150000dc803a0800eed099f90807402ba3800ae08000c5055f548054211f6401d808001a50265a4803202075000188af640007808072fd01c01080160801b9101e9248012080070900fd80808c08001f30bc97881780800a9900718883b4,
  0x16752800ba080120d0c46948078431624009408002f91e6ccc807e03e1f0004a0fd23400e21ac9e80008031be8001e37f174002820c19c00b607ad7000582cade000020866fd7000184806c057d94000a081279f00027080240800f2544c35880240800065601560800e023a5c00a609037800a808210490000d880380800c830087b8826808003716fb86880e40805a110007e0852a08000c708001b103b5dd00e4520e3400120803e7700f0a0802a1caf8c001c19521c00020798700034080035508e6f88036080238f0606cc805c08095f900832c803a124d700032182404000a080021d08002ab006c7900680800449008dc8806c02341000047ef28800080808f2d0021388006025c6c007e08163c900059080040800745047fe880660800557010c5c801e02e680008c2a6728005a55cdb400220802867002f708086080014b00cf34811e,
  0x80132d00b0a080c80804b070017f0802e0800c7701308c800608003050128b88090080015d0948d8807807bbe800c604b18c00626867080018a1ded801000270d800de0800191179d0c80e6080111553a950800c0808f230002188022080007f08000a304adcd0084080021d02f88c802c08008271205a480183d765c00467a2848039201a174023809386ad00003c8044080260f00e1d480e808026f50044ac80301c9b54001e080055742ab90802a0801c3302aabc8032080b53f00ad98803053f258003c210bc002bc0801bd90009788002080092304624480460816a510005288078100001fb1c858c02a0241ec00061f6548002c39f610000c080bfb900a40880460f6744001808c446300005480060d2510005008053f5001150807e080083f005b04804e1d84780048088ac850000c8850808029a100739880680227f8001c040fb0000c137e38001e04c1340002,
  0x8543b3000050815c0800035080041907ffb9005e0270cc01f273c87800a40807f8d00085080b8,
]

theorem S0 : RSFrame.seg 52999885000000 52999885997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100115151410514555414450104554414015151454055544514514504104450014554110410405410114404515550011411510144454010500100155055514515045540410515550151451555415515451455415445554514510515515114545515511515554514454414555155540554515555055554555411555455455555551115510505555555455551555555555555554451414555514555555555455455551555555555555555555555555455551555555455555555555155555455555551554555555555555554555551551555555555555551551555555555555551555555455555555555555555555555455555555555555555555555555555555555515551555555555555551555555555555555555555555555554455555555555555555555555555555555555555555555551555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999884991808 0x0 D0 7552 = true := by decide +kernel

theorem F : RSFrame.finOK 52999885000000 52999886000000 52999885997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100115151410514555414450104554414015151454055544514514504104450014554110410405410114404515550011411510144454010500100155055514515045540410515550151451555415515451455415445554514510515515114545515511515554514454414555155540554515555055554555411555455455555551115510505555555455551555555555555554451414555514555555555455455551555555555555555555555555455551555555455555555555155555455555551554555555555555554555551551555555555555551551555555555555551555555455555555555555555555555455555555555555555555555555555555555515551555555555555551555555555555555555555555555554455555555555555555555555555555555555555555555551555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999885 * 1000000 ≤ n → n < 52999886 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999885000000 52999884991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999885 <= b) (hhi : b < 52999886) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999885 52999886 RSData.cov b hb hlo hhi
