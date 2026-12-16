-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999712
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:45.275316+00:00
-- url     : https://prove2.me/submissions/dc1683c8-8e17-4bd1-b6e0-c25adcb70723

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999712. Every even n in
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
  0x805b9700031880080a6e08700000880100800e270010c880ae0800dfd029ab4801a038ca80046a87e840074082924b00005c801203bf3000480780200006080064d005bf4802a08299270005c08048076e10002e08007ed1fd8bc802a6bf100007a427fc4002408004ff00445c867008000958aaa7c801e080202702b7e8801e0bf85c002ad9933801346a0990002e02e4f4001a0e97a0003608005297b4a3c8076080003b08005cf06c169003e14723c00300800ce51fdf6c80fc131f7400460804369002688800608004070bee24801e08000479cd1a0805a0eb26c000e49fa9000600800443009f10801808004bd069d60802401e98800306b0f9800100248b800060d50fc004e080030104d5b0800208006fb0356ec800c080055797211c803008002950090c480d60803c850485e880140ee5a000d608013af0086948024080116310607480ba06943815a0,
  0x8ee9d80006080074500c3fc801a091661d00002880128d73fc000a08085d30003308002028fdc002a0809a5500bbb8807008022310172688012080137b00ba9c80ec16c60400181fc9dc001e080008313d89080241046480036200444000a08013d508b7e8806e3c15340028080e4310028a480a808030010020948002080181d001078801c080982900087080120800b3f3ea354808c0847fe700007c80400888b9d0000e480300b4bf4005425494c0044c8b304002e080144518c288814c0800551396e30801e3b6a64002803f44400440801669001804805208039cd0061f88030080044f00f3a8800e08018c1006614807008008159db45c801208001a5080076d00c2b90032080026b08007eb007bed00a0d07b8c006608033a101531882cc0800f25009dd0829e02bc140018311e8c0062026c800006082f7cb0005fc812c0800269080044900ed3500a667adf0003c01fb18010e170604005a,
  0x8039dd00347080420805eb70060ec802a08001b7017bd88082bd8f94000c08029bf000aec803008004a3003ad482b434690c058813613c0022405b40003c080011b080017f0690a9001e390eac004208002814504f880541178a000ec410068007801fcb8002a0814323002f44800a175a70000c08004fd003498803223924c008402fb6c00040801a7b1aed1c801e082c63500082880360800061354fcc800c29d99c001208001bb00c9c0800c3f08e80024055e60001eac083c001405b8c4005a080015b08001c90131c9005e09fdec0006080008b080033501e0010014087426900002880b4080049d02aa30801648c78c0012080006d08000df1339e1009012630000540856fd7000108801e08004d5009174805a4a9d4800920710cc0076080067f031ba88062080bd1d000eec8058080033d089ab4814c084725b0000dc80dc06318c03d2081b4970006f082780802069046f00801c,
  0x7722a40004504b34000208000df788c50803a0800c5f003b6480380581840076080021d060600824c080388f0007088026198fec0010194d9c004e0803e87000660801a0809301000bbc802214cb68002408002b3005760801e080120d00287480f696a8a8004408006df0029308006c89594008805c6c40008249734000c0800ceb078934801205abf800a626e1040038080049d299d048018083d12300014c813c02936400540800107080023b0157ed04ec080021d008ff4820409dd34f00000c80aa03d378002208029f30005ac80560805135037d08805a0800fd331f3ac801c080263f00e5148044080074508007570029cd001e01bd780016080244d003ef4803c08f8f35000024800808000c1080065301acfd0016054cd800300cb598002a08009f70d9d94803277f4b000069b1e44001e375da800480811c3f00011880183406d8003c0800a3900a4f0801208081a70050fc801e,
  0x8024d901842c801208004cd0191b880140801e070e272080760800c2505226c80320801acf00a810800448c258002a6fafd4005a0294c000427354ec000808000ef08001670526e5002e0800655035e50802c080326b0197388016088be400020b20501000008801248e57c00283fa854000e080002907184880548aa97000662213fc00ca08012410c3d5082f40dbaf8009c08004b1004d1081b2082fdc100016480b87e66b400c8322514006c08000953d41a480720c3fb0001008001a30c9810808a01c01400240960fc00320807dbd000bf0805a080029562b1cc801828a72c000c1e8ad4001c080313902f2a4800208007ed016738800a087fb5900003c8122080ebab00398080a008051110003c0802a0800c5b36099c8056080f0d900034080400803191000fc080741fee9800cc2ab54000de111a1c004e0801c8b0e3038848a0803b810060e481640806ca90027748018,
  0x84504001e0800737065790803e080078b54db048022084d0e1000030862c01d828000a03738c007a080013d04d710801c35e21800b0a53c9800760970b3700000c806e087947b000070801c080012502e8d8801e02079c008a08027e30007388006080013d015864802414d264003c0da1240044080118300fdc4811208004c1004b3080c8080007108002b302920100f01add6000100801ca500300080020835e8b0000dc801c09a033500000c801408004cf0afffc8070080665b00030c805408025d900195c801a0b7020000408008bd117708804a080fc410033ec800a0800db703e970800c080026b00a66880540801da709fed080600800049080032b06ced10020536d70000a10c314004804f79400b0083852500026c815408023ef0006cc8032080033d050e6082ee08000a74233bc82c82f3394002408014e300fb1c80ea1265e8005a080027700be74803208000972bb04080d06da2e000841964880096,
  0x24e16c0006080069d10209080060800b9b13d9648014080039700a4e48012064b58003c0802ba50027a080160802141003c6c82fc0800dbd00352c806073fdb4002e080008303be2080020d2d54003c01b71c0030b37d24004008014450780fc80780800fef0041f48042088fb1b0000f0803c06e208002081a3e80196548d840246083cd370001e081f833c9f0003c1b3be8001a0989cc000c11e8dc001e1000029140ef08046080161300584480380335840006080136722f168800a0802947011b7480e00800503006bd48114184844029e033690004e01cecc000c185094008c4a95dc005e08d54c3000018802408013570712e0803c08a066100004880240907e000860abf4c001208003290231d0801e08131dd00030480c60800f531b95688078049c28003c0800061080008b037b4100a80804e170002f080d208b9dc000a08000710933488036,
  0x8cc2bc002c080f5fb0003ec84ba1fa86800ce0800b8d0f87ac80460801b2f0017a0800c080004f08000ef03595900449e8640001608029a70444e480c008000b303e67c8020080918500a4148042089f30000a16c074005c080152508606c801e28703800060529fc00f052ec7c00480810cd3000a3c801e08000d3080039701f8b1001c0218580024021270001e2af32400c808aa6c013e08003fd0b6ea8838a17cf4401120800ffd084810816a0b6b9c002e0802d0703eb2080624440ec0004080013700c9fc80262e3e9800225ff1e400360522a8005601d1c400f6081919b0002808016332d0c0012066d5000841508580024041a60008c3dfd1800be08256310000cc80144e56b402aa0800043080025705415100c66828fc02760664c8023c7fbf20001c08007ed010db88014508180000c080017b0935a88016,
  0x8009eb07db6c803add3d00003c0801d3f004d88801a080f209002f9c802e020c28006c0334e0001a08009893dcb0480ac0800f3106a82480f80802e3900576480420801279038ba080240806a4b0002a8808a08002e30ac84480820800119054b40803208357fd00040c802e08005ab004800806237bc2c004e080064d387520802211447400560299f002a6495e8c045008005090989fc817a080024100b1d0803a248d8400140800e0913bbfc805a0263800024a3ad08003a771444006008016c0018080327b00078c80420800a7b268710803c0801e7101f3688006088d0b9000024800608000b32001c0803008003e501a820800c08003a90601f8806e0802527017354805e080008b019b30806c0842f25000048801202484c002a4c69200020384c20008208003ad00e34c80680322f400540884c5300005c806a1317f000140300f8010e083c2fb00021480ca080005302e7e88012,
  0x2dfa20003e027c7c007003713400120800d87496ce0803001a4c0000e082354500014c8012080013301ec808040080009d054c00800e08dd11300002c802a671510002a0800581004c6c8070d372ec009e084a9470000e080100828e13000300819408002930511d884d42bbe3002f40815b0b000598803a82cca400320f4cf0007608004630f756c8032080001f1ed8e0800a08000610615e4800ec1a990005e080da0900050480180b835c007e09ff18001e26436c0018227ae400260806d31000b90801c0860e8003e0831b1d000064800402ce8c006008021d7004c2c8018a3068c003858c67c00fc75241c003a129738005064bba80046086b5ab00003c816a082ed9b0007188034080315d00e760814008188c3001ee080a008002230a2060823408012df026988805608000a308000b502197502026391f800de08025ab003804801e08003f50eaab0800e,
  0x8002f9007ed8809208002c50167ec805208001df0800329011ac100240398e8005c6bbfc0007c082ad010004088042046e9c00e01b8d9401800ebb8c004802d49c008a080013700f8e080c439fc4800c20b9888100000486d684d4580014074c00000c080044900c5f8800a08004cd0457a48002147070002415b3d8002808026b300dc0880060800a3d0025a4800653bce0004e6cdcbc000208000ad1bb980802220c18400060879d770000f080a80800cfb004da080ba8d054c0108042c54001a2cbec80010077808000e0805b4b00061c803601af800054080228502eac8803c823a60002898dcf0024e5deedc00de080595d003d58802e0806f610003848314080015d9644e4803c14e8dc001608032ad0026708050bb58f0001c080011b03181880540e1ab00198080028d065d6080aa022cf4000c1e3af4006a,
  0x8008e1036db480a008090df003c24803c1410fc000608000c108000e5028de90014024590004608050e3009ccc8030080b8f70006b4803c0800329239e448038a8a49c0028999b94000809764c0024a306fc002808058bd007ac48068378bb4006a5a94e0003c08002a1005538803608000e90302c4808c453b3c00fa081495d0019b0816a43738c0072082b351000478812608c214900007480e80800d0100942c80600802f1100387c8030080163302805c803e0800cc7001f4080120804e8b03b9548004080004908001a503cabd00240cc564002a080060d02bcc8800808053ef0068f88036082f6bf0002248012afc19800fa102d2c01940809cc0090787e44016c080012503be7482600801acf001004805a08006412adff080cc08044ad0012b8802277319c000c0801da50038f4804870fac40012080038b0171d8800808005a7002908801808007eb3fd9b8800a03921c00480837b4001e,
  0x803b110009a88078082cc8008a10d754014008002950136dc8012080001d6d7c00809a33a5240014311dc400b4081028f0034dc80a229e0a8004008124cf003e888032039f64001e0800043401f18800aca34f40084080030100e1b48014656c24003408000c549c07483e6080009d2c25e083060800c250436c4816e081278b0000c88004080013907749080120800ad939468c801e030c90002408024dd00f828800608000d30169d4804419dd1400767d4678003cb2e210004e080045501e93c80200422fc00162f08080006083dce700062480a208053ab0057a88080081f38100081880640808ac70001b0801e0817761000cfc80189992f4005a0d17f0003e13228c004e74e388004608042c50019d4801a8df628021c080044523908086f00bd8600004080122b0767e8801814db580012081604f00120c801802df24005609c1580036,
  0x6ead90003cc7e238002a940c4c001808274c700019c803c0802b3f0007c48006b055d000d808017a500e420841e0802dd300156c80260812c130001788028080022d1808e88050081b655000098805a083956f00005c8060cd16ec004008808c0006080010f036cd880a208008bf1bd97480440803cdf00e76480184b7a2c003c08006fd006244804e04e2780018080a5cb00c038801c08077e900c2d08008098da0005e08003fd008f04809c080114501910480c843b12400ee0806f9d01224080a421726800fc08001df52f78080f40ae5e8002a0800b6503c83480a206f60000440801a51013538806408000bf1e13b080088e6fa00016080013938e3d4804a2e85e0015a0802ddf048b3484620800115a704488008034e68003c01c2a000040800b6f00193880aa081afa70000f4801c03498c002a0742c80026089bf40012080138102b5988022576aec004e,
  0x61a93400060805b01008328802c08003cb0f70c0802e08002f915bd0c80140c76cb9000004806a0800d01004308802c08ec9000769d794c000208014bd00b5a080400816dc50002a0809c9d2d9800381f8c68001e08000d308004cf042bbd0070084b27700045c800608280970006f0800e39aa5c0012080696b000230800a0800239024d74801e04ac4000080800da3216e30801803a880005808007cf00b6d080503cb090001e0801229001c34802808006c501abbc8044091591500001c80ac080010f01584c81c208025d9018240820a0800cb30ae324803e7d8330003a08000fb07c46481d4080159b03276c81380838fbf000444811a04c7d0001e08000830800089044e5d003007431c000806c034002810c41c000874260c00883d2654006e0854c25000248806c08001d32191608012087da5b000064800c08230a70001b4804e080bcd50006b8801c0800aeda27b3080067d679c001e156a6800bc,
  0x507b2800022e20ac006c0b389c0006075020005408090af0007e8802e0801f910009b4803c1b8afc0012080015b080033705ae41000c08046df000b888090522e5800182f3a480032052dd4000c0c17f3b00000480600808d4100f17c810ca52a24031a08009fd00f3b0810008004e10056d0816a080403100134c80361972d0001208065ad0004cc800c0c8e00f000004801c0800f4300d68c809e03d5e002c80af2f00026082e1ff00008c800c9782fc00100389f4001e0832b250004508024080a1ed001ff880320fc7b400780c3ae4004c080051501cdf4805a042018003c57b250002c08039bb054d7880040815ba1000ab0801861e420005c01da98002408018e50275608172082d3402ee08026270e6be0811a08042e3003a2c801a0800a610022b8801808087c500a678802a39b9fc007ed4f828002a08024d702474c847208000a7b13b40804e,
  0x800ab550784480780803367001b0480100ae4ec0042020850000808844510000408004194ec800060725ac002a08001c9080031d00a399001808080ff00a78880140803b7b012b808078093590001e0809f430004b48036034fd8000601c5dc0078080c3490001948754080eacb00030c807242f2a0001241208c000202ae7800181becd8005e08011ab00336c808407956c001e0aef1800b41355a00086200000d42147480160800371061a5880301d02980068080586d003ce880422116fc0028080094303828c800608002ab0c9ee8801a08000c76fbd148004059b2c006202e5980082080316107626c8230080491900184484ba080006769a68081380304b0000608006fd01458c8002100002b3257008048909d30001008440350002d08008080f0f100374080660812521002684804e18dc78001e94ac5400640815409001d348128020024005e,
  0x8036cd0022348072be0ae00070080009574a600804a078ca4000c080560f00832c805e815a1800a84f2288001e08000e505e50c809e08009e337d39083a6086f97f000054805402ceec001a0d24e8003a080006d021e6480447d5a8c00ae086642d00017080367ec67c000c080249b0e851c806c03086c005a4db4c00226080015108001a31350fd0014088df4300012480240808119000694808293ac800096080001d08005290ec72500862cccd8006008002930120388076029b74001a055f580034080954b00870080200802c81009940805808010e733d650804a13ec34001c0800bf5119ea480b615ca88001071dd38002a0803fbf000b94804e080001f0ec838804e224eec000c03f5340062114050002abd0ed4048cc96e440010080017b08002e701a43d0018080173300ac5c801a0a2ee000700831e47000180804208033eb06c6e4806008017bf0019a4802c,
  0x8001cf00f5f48030080001d080010182071d003e083de35000160802a8f2e1c0012127d08004e080ae4f00a6cc80180b9b8d5000004801c08014b100642c8026080134f3bcf1880340800935015990800202b934000608023630092e080120fa25c002208c00e300004880083a2fc800040800083080018d0b7d21000e1182ec013603ea7801640800883003cb080d003c03000060269f4002405376c0012051fd8004425d0f0002a08001fd009dc4804808092bf00a8c480180802597002144802208004c7015b88807408016390024b0802274cd840020080b3e30001c4800a075618019a05d16c02b20800761050e40827c32fc0801e408016cf015480801ab88ea4000a2b63080012059dcc000c08059ed0022ec80360210f00030172950009e0335cc00b8080010702b134802c080006b080013d08405d004c0435cc00080812f9b000674803a264b700026,
  0x324abc005c0803c2901c204802401f2d4044a08000fb080014b01a20100462981f400e604491800340803e0905a3c080180800be93551d08024a69ed8002a080af6d00033c805c0800d2b00e2c480360800d3d4f65b080040800f4d00bda8806201d90c004804d69c001c080374900927c800c0cd0ec003c0392ac00bc08003730d2ba4801ed5fef8000c36dfa00064080e6750006d8827c08001190f11a081b808015370b3d50816c64567801b608b59c0014521804003c080144d0072c480cc035efc006a8d68a00002085de5700016c800648f95000460946a79000024800c0807d390003fc8002080110b000e188078080187f1b4178807e024b74000c0800eed0cf094801c08002f9c19644804a09e725f000008808a0800a634d38fc801e0808cdd0001b880360804de100587c800a05cb6800c609a89c100000c800c0801db30f621c82d002a8ac063c4f21bc0048,
  0x80048b0083a480223f19b0001808004ff00e700802008001df008d40804e07e25400160800d0f01a1a88020080637f00c628808e08019a903faa4802c080e8eb003e3c80c401a844019434a14400060801f7b0022e880060807b35008df48064465dd400e608013f900f7a8804018e29800081e9dd8000608202670008cc806a0472080006080017b0d1c04825a158408003a100000dab24e481da08147bf0001b082de0c1975b00000480288308440054080252700087c80201a23dc0028080041b0cffcc80a4217694003c0c3044d000004803405670c001408178790001f4804eb4836000c00af5a00058a81110001a57c70c00404817c4004205c1a8001a2f47fc036a0800a13086d9080bc081282d0007b8803c080101f0aae0080160903fc00320800779068050801c080cb170004c880060b5884000201c4a80040083d4cf000318808a,
  0x1519f8005c22b2b002f293e9ac0042081a9510000a8802c1c2010000c100001d4eb1c880227ef894000608064db0007088054080602f0075c0823605c8dc00ee08020b9002e3882520807091008f1c80380800e5d00304c804208008210032e0806a08133bd000ec4805a0c38e8008408011d70728708002080792b00ac0c8046134c40000e07c064001e1f9108000c0800fd90059b08018080021d0147e0800a09c6b6500000c80bc2d1fc400d8dbf64401c6081de870007988182088acad000034814e08000c52de928800808019ed1a76888018080a075001d488220080021d02713880a408002953a6250801c08030d7068cb880204030e800060804729004e2c800a0801ecb0063a8803246cfb400520806b9f014af0800c6160c80008081dc0b0001b8807c1c66b0004402f2e80196080087105e8fc810e08030fd0019e08416080392f009d9c80061b05a8000a0800a7f22cbe48050,
  0x80010d0152bc805408002930067cc803c196664001008a774004a08196b10003a080040808aa3004248801e1a687401a628ab1000ae08001250159ec8118080010f013464802a08000e50101d0808008035bf03fd1080480329600046080044902394c808c0818587000a6480281de32c00080ab86c0004080018d1bfeac80a8277d4c0084145eb4001a0703480042a90774008211e74000183d83900018081a2190011a0803e0d8a9c01fc080334700f45c80da1957a8036a08000c12e6554826c16f72c004e08004c701c5b0800c790f5800e22000003969a24c0141fc46c002a6097d800280800c915809388048080975d0002b88032080183726fec480100817ca1001eb48062029b1000104c2870001e026604008a14e68000500800287021da080ac0800959c34a288018080045d784bd8803c080024b0800337024de1003208021af00c26c809a,
  0x81e1ab0000c081ee08011a100220480820805c8700036080aa088ac9700007480f60801a6b03df608028031b900008258f400006a66f34002a080016708001c9076de1005208000c515c20483c6080c20500021080b606223c0142080c3cb004d4080300816f2d0001e0801e080024108004e101836d00da2e4c9000641311d8001e7de2b4001a080091d00c668801e0800251080093500718d006c216c94030a0800481973650802a4017b40026080208902c510802a591704003c08137e7000f7c80280802bf3016ca480140805cbf000ae4804e08004a3034d5080220809a4b00674481f467c34c00cc08000470800089459a65005208069df0052f8818616e84c021c0800f4d0e4714801408005db39ca4c8018591aac00f49008c4009ca3ff440090081832f000e9480021546b8009408035dd01d5e0800e14cffc011e2335f800f286d04402b60800a3d001a8880da02b81c001c0801147368e2c802c,
  0x82d14b000374800a02f7180068061bb800a24a7884022c08003f12549dc8278034eec002a08008cb026c4880b80802abb001c08802401b27000307587900074648d7800182f9cd8004218ee0c002e080010f6cc648809608000b308000b50ea08500ec08000c105524481c00800d3d37ab748168033a14015e080201b0b9d6880400800065080006707c3390056080d1d700011c8016080135701b7b080020811d830040cc80100800fb3002e5c8002578e880018d2a5f8007e188a44001e1fb760005e0cf11402ba08008290356908012037fb40070055a4c001e41f790003008004d515a770801406e2a8038e08c04f100003c822a8c2f88004697f32c0042080015b08008bf00d729001408002596fef00800408000290845e88072080028701fac4806e081069f000a88803c052dc00018055f70001c2e60f8000c967740001a0b831f100000480a6,
  0xd1158004207ff94001619f548005c192a9000ba1907e400b802ddec00300803bb700249c800808198fd000d34809407ca94001e0800fb50b0148804205f0c400aa081fd21000080808a82618c00100800ae555c014834e0ff750005437612800680800e95058ac8800a0800ed50023f480a20800a2119272083749f18b80024080361101ccd0809c17bc18000c08000a3035960801e0806d73000464801e08145130036e8800a08013d50b20ec802008018670056bc801c08549bf0000548170081dcad000eec801c0806f65002214817429430c00025f753800a806d0880018cd8a18002e08011e700a8fc80140800503083324805e207318005008046c903209880240800a9f0f31108034080737f011fb88008080726701ac98809a080044f95d4748120080fe5f0017c4831e0800b1100a66880140800251080062b00d8e100ac7acb0800920b6dec00248b20c40018,
  0x50700009231438c0006a24450000a0800a6316f404804e146fa0002a09324c00e00801ac9002c84802e19ee7000a20601a400060b47e000384b8ff00030759e9001b408011690cef288338080921500113880106d735800cc07b300008401d6b8000e1dbb6400c408012cd001614809c0803f79006dec802a18fc78003043c038000e080050b025c1c80a803554c006608012b5010970808201ab8c0090080667300066c80020803feb034828808208015c100119480025c5100003c66b1f8004e08016ed000e248022475728003213dadc00cc043e64009c9fcc44027608022bd019498817a08001b11c952c821a08004eb613320801208009eb0059ac80361f22d00042080017508002b302229d00ae08070a50003308032694d2400840805c0501042c803a080016100f5d0801e201294008c7f04b400a2,
  0x8000a70175d480661862e8001e08000ad035244802001b5540006afefb00048080028d997940801c0818929000348801206f63c001808006d38892b48066481c38006c5f9a30000cc5c388004e0806c310006fc80429463980066d423bc000e080716300047080582f13c000480800cf11245f0800808004a3009860804c0310f8000cb757f00030080645d008370803c01ef18000e080032b010214806c08008ef0d4fbc800a35f430005a081731b0000b48072afac88001208023ad000dbc80240804f25001e9c80380e566c02e2080007106591880c4080c7630028b0860e08042730506fc80426162b0004e037484004c0802e5b000d4480060802629001cb0801a07759c000a08008db0a5ac8805a0807e7d01593c806639c9a80012148e6c0018180000d6bbdc480180807de90001ec803202ffc0002e143ab4003008768470000848042,
  0x81e3ef00008c805e08112ed000450803808009f50026c0803a0804b1f01568480b4dd5cbc005a056a3000de0800577002c4c82780800515009a34801201f360001c02edb8000ea670ec002408007ed51c48480100800985013b0c801e080089f01cb48809203fc14001208003711a9860802e081364900081c80e608016f9001be8809483a0f0005a081831f0001bc80b6080074f0800943001f71001c2434c8002a080824f0046ec82cc1e274c006601a3c003460801cf30891848090086193300020480500800f0d0024348010080ede5001464808c0800e09529cfc803a0819cb500055880d41da920002801ae50000c080e08f0003d880500804a7d0032d8800608002f90396f4804805c38c000408000710a50548014080116941e5a48040195a2c0002386dc800520809fe500600c804e0801a35000d98803e4d41340276067ea0009c53d188063602b9840096080050b2099908016,
  0x80092504cad081d451994800a80800f67001f688008080804b0054988042080013d3f91cc800a073fb000680800257007de0800c0800f6b00d778801e097c11f000014801e6a26b000404a229002fc05c5e800040800025080008b064ef10014446a98003402c040002c1d6a08005208012c1254ff48072060a200012080254b000bdc803e08014b104fe40833c08030ef046838802408046450008808022035bd4003208012730a3b68822c61248000560804d9501114c809608037f7005a588046108f0c0012100098002a0501e4005a3dccb0000801fa60003a080618b0093e481203d586401648cd5540166027018008c249980006009e3c0002208006cd4dda5c82120801ebb03024880483fc9b8001002c9e8002a212124004208004bd0ab390814c0801de101b4b8816c3c9d20019a08001bb080026502f93d000408006a3004f2c805c,
  0x8005d501d8648006ac2b0000ac8a9f18001e080020b07122c801e08002094d51d0801a080040900805483b2050e08001a0801c45027d6c804008017f5089ed48056080012500d31880120a5c8c000a0222000038080017f08001fd00ebd1002e4e6f24006c08002bd23a81c801473bcc4000c080222503965c80280800d3d00cb348080062a740016036420000c38a19801d6020cbc001e0800e8707bee0807633e67c002a08000a7016860805c0824e1100006882d608005bf02399c8022034c0800b0080025100cd28807c02eaa0001a08000ad080019902b715002808166bd002bd4803c080410900666c800cc8aedc004208bd18d00004880e00203a8000a0808b93006684803e08129730044a8805809275a3000018802a087ffa900009c8204375d5c00147e6ea400120800f170b71a080040800257007ab8803e03cc7c00f408000b389be8480aa0801051036da0823e0819c1b0000fc820a,
  0x2599400400c906c000e0812515001408801e08008db02e27480300800419004664802a08000b50f26f8803c080011900ecf0802a5af77c001204566800240819c2500031080641c4f8800960807b4f002fc48084059cf4000c057144005601f67000482742a0021c0803a6d000578862408002dd013760800a62c79c0042125c58006608000c70daebc8036080003b08e0b0801430ce18001e08277190000bc804e0800e7527f3708034a052e8000608001c9025b0c8012080281f0014b88006105da40060093abc0018080036d01551c8008080048102ec04806c93772c005808000fb066114809208005d115ee40801c08004bd4a21b880422088b4009008013ff00e64c8020bf6ca40010051dec00b40800049080012528080d002a081da95001578805c04e0100042082b6850002bc801c080139d033744805a0807bc70013e080ea08001f742b784838a080009708004d5026b090056,
  0x8187ab00009c80120656a0007a080783d00ac64805e080003d0d5bd083bc082bcc100009880060800b2d168fdc800404d04c007e0cece801ce76b30c02e20809517008958803c02a5d00018846ea00024080f70f002508806801da2800100409980054021cc00044085256d0001e8800c2164a0004e0dd4c4001c080035900ea24803232dc28002a064e1c006a066cc00066080119b170cdc801408034f105fa6480120800fad2eb81880240800dc90469a08042080789700e18c80043695dc009c1c5da4004a080098503704880220807ba1000a5c804a401f30004e08066b50191a4801c0801025001314803220060800960817b67002974825008003f520943c87c4080077905fb9c800a0806c970129f0800208005ad2398e4800a08b21800480800a570050b8800c01ec9000060800b6f0107ac801e0800e2f2905688036137d6c000e0e7c800006,
  0x841dc100015c8066aefba0003c07f4b8006c083f3d9000150812808fd111000040813008009770020a082300890647000100805a08009e30026b4808e080016108001eb02cd3101f20250ec02ca151ae80168080748900a03880020803d79003e54802e2ccec8000208000d30f60dc8042025a00001001c920001a040d6c0022084ccd5000048800ebc25bc000a0514f8000e1c358c006c842a74000408023f301512c800e0801a03025e208046080093502d8948020082c1c01060f6b8802120801021040bac82ce0837a35000618802608042c50029e480220800a9302ee4880503840b800de08049630010848010080006d1756ec80020801ac91968e883780802b6f0747e8801208004a90f3374800c0806e150046b4800c0e0ef4001c0838fcf000474801e251340001e02c9ac004410bb14002e0856cf3000060802c868408002808013df02f2988066223a1c0054,
  0x82265b00072c812c080018d01fddc809e3a8730000c08411df000038803c08000c103efc0800601cc6400044a0634000e08001b705f9f080c050f4b0001608002a13a10f48002080020b00af60805e088a4a5000144800208009eb28672080487b8e30000c0801dc5009c588040080008908006d9024d09001a0814a170016b481260800b93024d7880040800aed0035d0801404c648001c0800bb70024908008080002f08001250b6381000ca444a8001627693c002408001cf07b6fcc01a08275170003408060cfcb0001121f3c440398d9e604036008020b9000e2c80c0040b64001c0819c55000edc801a33f700003008007b50084a080e234818c003c08006bb2d95ac802a190410002c0c4f2800460b1924005a08032c9000a38803c0ca20000180818c2b00009080026b132c000c1dd214003a8f7b40002c08038b702652880120818f59001624800a080177b158c708042,
  0x367740056031b28005ad29344007c09af2c003807482400361d5360004208f39f500001480400803325001dac807e0800071377b20804e5390c400980800e8f00242c845409db9c000c0557940012052950000e01e2ec0024299d64002215154800380801c810df5f881420818fd700191483540802dd301d78480140672bc004208006fb0020008004087c8950000d8800808017cb021908807c080ccd1007e30804a7a7ee4000a0801d41086a18801a08149e10001b4800419353c002c0802a6b000784800c08011c300a234803c1a5f8400360a54659000008805e144a2c004e10e960011654497c0054086aa8700014c8136080010f046860802408009896ae3a880c0080c433001c988008080a4f3003578803408001b105b0e0803e02428c000608000c128e7e8801e1beaac04480a23f9d00000c81d408039b30006248096141438002a,
  0x8178e70004148024080269f024bac8084280000536f33c8030083ef8100018c8006324ca8001808002a16d0c38809c08086c50154b0801a1814ec002202bde8002408005cf04551080180b16600008149530009608001250189dc80340808ecf010b848074080010d08005a7012035000a08002a50800593008ac100140870dbf000028801c083511700072080180f2970002a05bd1c00600800829004e84801807d66400440800305080077300772d002a080651101189081cc01ec4800b40826bb7000150815038d5100012251b5c008c0626b4000c1ed994012a080011b08003010199c903ec0701f001600800cb50355b0805a060984003008003addd95bc801e04b7e000023672440060080177b09806c803008008c32ad7ec80182b1b6c00a2080396b01fd08801c080457f032490801a0804541010b8c802e035400000812c3d0004c080763d0006488018030d38001a68f38c0010,
  0x1eb2a800060804a0f0042ac80c40800025635e5c80da03194000e20800773cbee6c81c8080244d07182c8026667a20004203b87c00223a56780006c73bb400361261e0008c082b4570003f8824a15843c00aa080a1410003e081300808047000c008146089cf730000ac80242e5824005a08004fd010dd8801c040bc0000e15227c00704768740008080493d01f51c801008017cb0dc20c801a083722f00026081e08176600172028a9400128a6d980030b0cef800260809da9001eec80040802b6d0a2c0c80080803fbf0460dc80300db44c001e16bb18000a08006117eb76c8048080149f0374c48012a9ef9000780800a31153f00800c080788b000708803c08005fb76e0308158095a4002ca083504500004c809c5b3dec00d8080002b080016f09a4fd00be08001fd7aa0a8801202f1cc00500808425003ecc83061ad2980042a771540040,
  0x801433026048805a08039bf0048448072082daf700077082c2080009d06f48c80620809d9f001348802e080058f02184c801801fb84001408004fd108c1c801029358c0026080083300aaa88070028f3800e4d335c00042080135d00e73c80cc0800151070f2c802a08116770005d0800e171b24006a080350901e4e08132026cdc021608c7ca300003081500806241007ad0800208018df02afa4802a08001e71ed678801817f3380018029e48003003f9f8004053ec08001a163e7400221411e0000e191b0c003c185ce4001e08007ed001ed080420853fc006a080161502aeb8803c0800cbb958800805a0801ec70c5d3c8044080539503434c82520806b95012b20823808000b50289b0800e080151f0283e480640f11ac008a082f01b0001f8803e2d7744005809f3d9b00000c801480669c00ac280000368395c8008085b7710000c480489e40ec0028210c0c004a,
  0x804c1b0137cc801c08e6140176081131d00056083ee08000952438f480020800d210048808048080162504e8f0800a0806e930033b480300801a87057a4480724a8ea8001454c490016c25d298001808013c3005718800c122c70002c1a37580016080029500641480260807993010480816808029bf00af308036a8da3c01aa0b30f000220b0c940020bf56cc00281c6974005a08002f900ce588104080546d00bc60819008007b506bdc08102080394d00075c81a4d5f75c00de08003b9231408802c08002e70580a0802401bea8006008000df0765e880be08861c100003c808a080092365a588801a080004f080020908d635001821c05c000a10f8f00018080050b08005d5005a6101504b810000f008001c101a0a0802c331ee800a2080011b01bcd4803c033b2c0006a0cd00001608b49cb00006c802a0803067003d808008076d5000120806997002e5482880811449001dfc802a,
  0x803acd00097482e8080002906921480187b6334000a08008e1002820807e2e0674003c5af5ac007404d5940034080010708001f70373ed0014080e5a30004f480a66fb958001408000c10151408022080641500036c80020800ce5102cb8804c080040f005fa08020080220308a0e0801010fc80003c0a55b80048080835d000ca88186a935e401680804e5f02abac808a028d88000e658f84006408045e3000b3481b00cefac03b4080d76b00132c8156045090001a080170f00df34803c0800eef024be4802a0bb0f0003c01fa08004808024fb00af5880240803cb5000460800a081313b001eb480140800b1b003674804e0800be10221a8808208009071c1ebc80020803dab00190080122bdd140040080017f42816c807e080072702e1a0807e08002bd005ed48080081994001208005570152c081a40806b390011f881800803a1f0013b8801c080a5cb002ac0805c58b81800400800b8d0153488002,
  0x80cd310059d480060801fe7016a008054048a78005e08010f3072ad48012100000b08000a39d6729003e02c2b4003a0800a9703478880680804d29003c0881140800aed0268908018080177b0e06e08036081180d0012448036162608019c7da75002a203cee400a0080028352c4dc82ca0808b13000978808c08005c90189e0803a080001f08001a307ea2d0116957580000ca9b84800540805ffb00a0c0801228deb400d0991704004a4b75880036080019900d6b4800ccde31c003ab069d0000605c8a400380b84fc00780840e4f00008c800a0800b5d8df270800e0800cb5004004801e0802fa5003938804c0806ff7010e008014254c48003c08000df08001c10136a1003401f938000808003c760303880222afbdc009c3e439c006270dc38004caebbb000780800233008be0800e080312106f754804c080183705e20c802c0802345000dc4818008098dd0004cc813801e91c02b8,
  0x892a7d000048800e173f4400249e878c000436b304008c080d2f10053bc801e28c2b800160eafb4003208000ef014a08804e080032b224f24801e043d90007e7a22ac013208ca10055e081c46f000ecc8168080ff5b00010c802a034c10001608661c000608050ef00277880200395f8001c080def5000120800c06c13800020800c730012bc8012080018508001cf0dc0a1003408dde51000018800c080120d2bb12080380800ddb0338b08208080023b08003ad0079e100780800133013dd0800e0800443683f8c8042059290003406af38001e09315d5000024800c326c4c001208018b9014df0806c0f53e8004a0427c4005408067e5001a0c80e8080055705f4248462080c06d000468819a3d8094002e65197800206ee678002a080a4ff000b4480420838bd90006a080040803f5f0040f88044081365b001450800c2949980064181350003008681a70000f08062,
  0x8ce2a9000018806008061ff0007c88014080008308001a307cc31003450bab80008080220f0607b880646224700002080080f1f58248048081ac1d000c14808a10f3d8003408008c30024c08002080014b0f938c801e0807b9b000980807608005e7209ab481283588f4004c08000bf061c4483c61ad420011a0898dfd00009c821e01baf0008a080079d546e5c80300800679057ea480161377900020474e50001e0c9e7c100000480400822cdf00024c805020801c00a20803b5300041080840b2a7800120800161075f44800a080017f01563080125ae304001e08006ad0046b08032082afd70007ac800a2c6538003e0800cbb092e3c80a80800fbb001abc809a080015159743883cc0800a49002880807e08023bf02aef4802c3afef4005a0995d8025c08acc001320965ac004e0654c000140806745001a9880580802eb702ff58810e0639840008090a90300001c806608002d7007b70801c,
  0x80018d07968081760870d1700003480d8188b3400120800b5d0023c080780802add07cfd0802a82858400580818f35001bcc804208023c511b60880380e6938003008000e50800335083379006a0847f2f000054807e921af80048080035b0258188008080007108000c50850e900dc06dbf0000c0326e800a208000c50b3694803808007c30f4f248048080794b00147481c06ef42402bea2ea4801a0062b48002e081b5d70007a4801e0801087004aa0809208000f108004b10449e50012023818004817c528001e2c34a4008e0845b510001b0803208016d90009f4806c080dc990002e4801808013af0e59c48004080017b017a9c80423ff8e8000ec66d84001608000890575d0802c0800295012998800402d8d000200831f0d000050804008008f904983081a402c32804400800301008c388076025f4400500a882c001e30b60000d03c216001b0080008b080013963ab01004444fc480040,
  0x1b5b08004e09969c0012080008306f1c8800c178950003608008c302bcec8012350dc00048081d27b000b708042080174106282c80e0080083f0ca30c80540803a6d00068c803c0814ebb001454805208128ff0010688050664bf800b808003711671a88032092a1c009649f0b80046080595d0263dc810408190610011cc80ae08003130070d8821c0816eaf00022080047fb858002a08004ff01100480124e366000600817cdb000c60811a08002590675848044080d715007964804002abdc000299932000a00800a67004020812808573c700005081020806d4f0013ac802ea2ec10014008004270f8bf08030945a90007808001013ce7a080d00800851004380809e025cac0016023f28001836949800a8095b98003008c608b000078809808004ff0f3218803c080055701c31084669dd7fc003208000a3048e60800a08019a9009dec804808000a72ff274800e21b6600010,
  0x80006508000891d7745001e1b7f500018080aa6b0022e08032080103d01423c800c083b21500007c80540b93fa3000004801e06efc0005e3b70e400328f2f60000a1d430c008a08053b9021a98801e0800bcb035afc806804f54400c408014330233ac808c45a4d40490080ce210027848072080266f032b98830c0229b0008007f7b0005a080595701cda480702a2f04005c40cf3c00184684ac000a0801b41025320800e0805deb021a5480120a456000580221d0000602d45c00080816ebf0002d4806008002771d3a8c802819a2d40036023868000c01a5800078084d6e700003080860807169002444801651c138005c0813a0001022a58000aa658ea4011434542402220ae7400028081002b001d10854803cf200060080975d0031a080100804fff0003008026862cc40028caf05c001208001010918c0800c,
  0x80004304363880060809a4f002724801808018d10989ac8044080041b03a7ec80100801933000ef480562867a8007e080fa6d000d34803a0800a49002da880fc08004490b41e0805c6c15e8008201cd640042080006d0821a08050af4c80004208316fd00041c812a08016c308f89880d408aa00001c08000b501ca88803c08003c70133b0801e08001b11de35c8278080830b000434845a0800137d0ce30801808002650222c0800808010bb005a5080180806a75010300802808014bd003d50802408015430036d8802007b128002e0815841001ddc800c080060d1e6b1c806608088930002b88056080075501384c805a080015d58b148802a08009f702aea4803c0364fc00b802fcf4001a4fe6380004080016700b01080a406ea5803486ea7e8000ccef36000280800191011df080e608087c500562c830408026050aa1fc811608009590091f080dc08024d700151880300551e8005a0800985029ae480380304340004,
  0x80009d08000e3b4cf91000e08001390299a4800a0809d01002460801a0995ec000608003f131fc60800a081a4ad0018fc80561900a0007009354000740800eb706d10880169849b4000e0891d000300801a6b0012508042d27c9400c008008ef003cdc80c66553a003b80267f0000e02653c00c6088a89b000038800cd8f05003700800d8701cfb080420800f53003a5c804e73ea50004a08198bf000614800c0800cb30738748046897138002408005570bcf708018387240005a0824f29000234802402d5640054080504502082c8038080098502bdcc8004024f6c000e023d68002408009c724fec0804c426fa80008d61428002208016250059648078024f3c01887c9154040e080044f01941880f6ab4abc0066081651f0014008192080317305096c80520800463007ae8807e082591f0000b480326d2bf8000408001750115508006081268b001a7c8036,
  0x51d88005e0505d4004e08001b70cf4b08056cf69c4005208000114ec00080e0080002908002a50dbbc10058080307d01323080c008000a7080038f053eb1014408004c700b9e8813225611c035c940c7c004e0800469086b9081d203ed9c016a06948800640801139004a10805c081576d001f28805a0807fed0016ac806c08088510033f4800c36bffc0010087572b000054800608b4553000018800608017b300e5ec803002ccac000e08eb80000c1df6a8004e0800fef00b17c8096080074f098720808a0800e27003034803608030e500112080280811a13000150803089e0b0003008000d308002c5021ed1008c9f24c800fa2a4c5c013a034c9006e808013d50123c080241f67b8002a080101f00c68480369c7ba800060800061080014b049b250032080017b07fb98803c3ed730000a08000e5ad4954805c93703c002e080024b14fda8806608018ad1170248054080016700c144804a0800d8b00ee608028,
  0x92db770000148126083067100013080be080c18b0010ec80060802c9f003f4883860808d9b003d84824408011e7002bec81320801ddb0009308048021480000803649000d61000067326ebc804405b3c4000489f0ac0018050e2c000e406c180024026360001608055d900189c808a080031d1e07e0803e07a4a4002a0800b99001790801c08003730ed648806c5f1d80003e090eab700001480a00800959001d4c8032025b2000540801837003808806008f3275000028801e0800b030bc0d480de083a9ab00020080ca0802fab0116f4800608010fd00726080980996d0009601b14c0168083a1d700046c864203c6b00022027714000208033ad000758800a028a64001203fe1000062ab0c40006090a38002c0e8fc000240800b5d01ddf88022082dfbf0001448012049710002088ac3000a8080016104408080420239fc0010080184302eefc801a,
  0x800c958890a0801208084af00191c81184b7bb400e60810061002c8080340803167000528801847b578001a0800a1f01f234805a08042e30019008078308f90001e080b2c7001edc801c08007730036e4802a08000e30804a8800211149c01f6429cd8001a080015100e2f4803cc0f044000a051d380062555bb4002e081330f000798802c080050b0041e081300800c910540c0808008020ab001040804008000c70f87c08038558890016c09b47800720801529002eec80205c6b2400ae14a8a8023a08089b3002524810008004270e10b4826413f1ac0006080402b013350800e026744001003c5ac008c4de01c00460805e2100b3d08018036ea0003c081e461000c788062080010f06278c800c0f954400d008005d12eefb480020f914800120844f7d0001f4801c0800047080017b6de295003c037e84000e0975380076cce37c005c5332e4015c,
  0x25a2c000a8674b0000c0800a7b02cb088006080127d000e4c804a08021590028e8802e25a09400cc07872c0012080014b56b3e080740e0b1801000800a7f0096d88008080386500f54887600801981050d488050080326b00d598800c080060d006290801e073b1c00460800b3f026bc8810a35ca04002a08000e3067fc080822b535400080bda04004208005e73dba788012025ff400101e8e5c001e2404f8005601ac140010080021d080026500f295002c09fa7c004e1217980006937b2c000a3011b8000c0800a750a203080c01ad39000d805658000fcb6f05800e0aec968025c68fbb00372080bbdb00378c80780a2c240014080022d00995c801e080346d000de880160bc7cc00061f24e000380802b69002a10805a080018d0a867c80b401b32c0006082208001c0e163000209cbcb00078,
  0xb44d34002c0800aab010a3c824605c80005860c57e40018159534008c96551c0036080091d0104c0803c0801f75001c58801c0801a2f0011d08048047a00006c080017b0440e88008d9b448006ab3012400060817f83000168804a08945d700001c800402c82c002a0800043226578808a79b5ac001a26aa00001008025ab08a660802c0804eaf012c8880361bbef40018080649f01966c80760800161080072700b401002c2decf8004c0803055011fd0803c082848001213647c0036081b475000a6880562b83a40130bd29f400420810f75000108802c4fd1e00028ad1930001408011fb014cc88198080a3e500093886a80800abd00369880e208007bb1d469c80023b3ea0002e0cbf1c00380802273001334800a08008bf22d88080180689d00002060f0400180937e8100001c801050ed94000208013070040e880160273240044,
  0x800527066db08012669b4c007808000a74f2da48006080130d06c8d08014080353b0006e8802466d6c000060d960c002a0800bb91fd720802a15b434003a0940f800380808a410004588006081e923000eb4805808012b50319bc806c080402502a15c8020046f6c000a080aced00114080020801f4b001d3c8012035a08006a08001e704530c82ea080d40f0003108240080015d0ca21083420414d400e411219c002a126070001002b2f000483767a000260464ec007cd5a6a4005454d1c4001a080020b00740080040801645000b28801e04b3b4002c088b64500005c801c082459b0003fc80c008024cb001e84802a08002a100b9b880182f008800020804b0b01fb9480220a12e0000698d99c005409fe7c005a0806817001de880180800971005f588048046c08001208dcee5000024800c084ecd100003c80508b15b4006410b8640018,
  0x805a9d0008a88028be21f800020800ce5441e74805a640f70001c033fd80030c8be78003e09f3dc0042154a38005409fc10003c08002810236d8801637874401e6080238f00834080980273b004c009861002a0080180700de30803208024790028b480180270a4004665de10001e1ad474001a080028709ac40801c0801b4f000888802008107a10024b8801e0d41ac0016080010f0b64608062364ad400360803afd006fb0801e070754000a0812d87000360800608009a9161afc800e080135d0085d881ae6851ac002c0224bc003608013450d73d8802808007cf0030d880a2086a6ed0001bc80440803161014cfc80120801f0f003fe880a00986e8021608032350012b480626f3c3806b8030768000c2104e0002608b45e70000a4806aaf818000140803ff1000538800606aa6c001c080420502a21c80320801d7d000ad08070,
  0x61986c000e053270001c0372a8008008006654f19a88024080076d0112f0802e08002830084e480300a5204005a12b8e00006080285b00177c807808024f71136dc818e067bf80118080b23f0038e8802a427ddc00aa06b5f00012080ed370062ec865e839850001a093197100001c8028080023b048984802c20a964001e10482800242e1930008208026b305367c80380801bf7001b748022081adc10002e8807a8f93140028837624000c0df1f400062034300072025464001208021af02f32880080805563000fe880ca08000592e7a0c801408d42cd000014824c21e71400fc080387d000d8480587599e400242c523c009c08000f11cb2f480500857b4057a08005cf0085388038080c55f0002d8801808004c70069988016080ad5d009b1c800e08000e310e10080460800b2d26a66c801e089fe80054031ad0002a3008940062,
  0x8053ef006c0c806e03ecb0005421e3f80022529d64001e15b02800b001dff800060804627019d0c8084080024b08003d7008edd004c4baa04002a0806085000f78804808184c70000d8807a04249c00ae0800257809338807c080005994e0908044038ba802e601beac029a0802363000a088014080f3fb0006a0802a1d1794004e083ba4d0000d08018081adef000b80803c08043b50168f880ac0801543083d308050080359b0009d0805ac8979400185a25040066080107300ad2080fa2789040110080c4f1001a84807e354bf00016080008b080018504bfb5003c2d51cc00267b7ea000180800cb97beed0801e08001372f4e6c805a01b8c0001008003590800511004861000c0bf838007207b38400ba08000d302da50801804848004200ce7c0008c0badd8001c02aed00020080543b0070308012080092f07631c803c08002410210dc805a080042704676080fa,
  0x1046e8001208001010f5d0c80d201a8b0000c7d1c18003e9d6b14000a065898005a0805e2d0005f48024083acc000e080d1170001308082080094917a68480fe03481000c4aed1880116080fae70000ec8160080944f000e9480600727a400a2b70918000604e81c01f8031764003ea107800036034a84003cc80e6c000c4c3b1400780821f73000c4480660807d9f0045c8801c0bf8b0003e617d8c002e08013d50037988018081fa030004c8804204cc8c001e7bc0a80036080576102d7a485f60586d0001608021e5000a1480260827d8b000e988052081520b0000b4802a080085f855f00800615fc6c0006dd8d28004a080f5cf0001c4802a0805f65000a0080849d22d8009408010a501fd10828e08063050004d480420800a13016ad08002081dd59000de480823685380002080352d0046cc8024080026b51719c8028,
  0x1a240001ca0273800b4080147500d020801208002772bd5748054021ce4001224621000441f2b180016060234008410a994002624867800dc75f3f000a81909e002a80800241028ab0809a0801a1100ab6c80a801a004005405976c00360356b800b0080115f00428880062bd054004826264c004e080074b0262a0804808023030011f08028081d9c3000e4081ec08001a540ea3880a408006470093a080480804ffd0009b0801c0801ef7031368801e08000ef015e1c80aa59651800a27bb074001201cee000040800599049cf8802a08011d703d85480b0080094d08009710018ed002a080110b01735081d408032e90509d8837e080096b66e024817a0800463049f88801c09858000a2080028d00999c8030066ef4001e08018c7051ea080300808f8d00174080786d8cf0002c025c780024080486d00077081da0942ac001608065ff009690806c,
  0x465288001408036ad01d8a081c801c210007e7c10b4001c2671ec001e080085106fa20803c069fa800480800059080010f90d699002a03165c004801b0cc01460800fef0031d8849e05a9a4000a083220f000198802a0872f4003c08303070000cc802c080183b0016fc806a0816655002fa0803c33fc780038690488000408005095a30308090080009d650370809618a584000e080025fc216388046a779cc00120800ffd044958800808005c900ab088082080016f0101c48048081ca71000d5c808a0801297090d20804a08017410009d480580394a4004a08008f506f4d88004d6a5800048080f8b7002fd0803208002e7005c6c818608001f712ea80812008002834355c081ce08023a702b3f48246055b5800a006c8880042096f40f000024800c2554a4007a08b22b3000058802e4adad4000659bf200006080281f00099c8086707788024c0803a1300f5908078,
  0x165d8000080802135025e70803408003710169c88006080013d708a8c80020a0cb800064b95b4002eb74d70008c1f7588014a08b0137000034816e080a3e10006b881a208002ef080031d01989d000c0800161075c9c80360800e27097ec08038080006102e9f080300800dd300b33080ae0812f3100011c80ca080017f027a808042080080506f75c8020c7d78c00760811c03000870803c080002508003970902b9002c745f00001e08166af0009d480a6082777b0006188116109d4400fa0800a571d14f8810809b808001e0803cd100042c8024080df2b0012e48050081e97700121c805208001b7251e8081ce081846f002664829c1554dc00041137b402420cc4a000d80816c430008b080060662b40060051ff40012083485300068080160800fad010cd480301f42d400540801697000d2c8002230318000a0801e6d03372c801a08002393f70008064080055700aed8800c080082384fba0807404bbf80118,
  0x8006bb013c74800840d12c001c081ecc7000834801e080094d0053e8802025c1a8001609050400180a065c01680800c9555d2a484020800b890018a88024081a3d10000f0802a31323c000802fe7c000c08001cd015afc801c0b4a140002104008001c249f0000d2080017f21ab9c804408032150010ac80f605ed3800b4080173305c38083301355600022089b44000826a4cc002a05ccf8004608020e70076bc809e0805383002270800637cf64000c08001191735cc800a281658001401f310001c772458000e01aa8c00240801a1700974c81c608001190b54e8c34433472000281403d000060808fd50013a4803c0806859001d948050c933d4000a442218004e080010100ec1c806e1cfba004a208004ff080064d00342d002008001671078048018080092b02a71c80221cce1800540804ea1000600803008000c741dde08090,
  0x824583000404801e060d2800f0084388000a08000a3029e2c8018080689f00048c80360800dd35caf48806c0816769000690803008001010800223037111001839a0e0000c088a96d0000a8800e081f7d70009bc806408005ab01f92c8032027dc00018082830f0000b0801604c79400560800acf01c4f880ee42e2140036b84730003008004a90d881080ae083dbc500032480563d5298010c08003e510281081e03624300084032b68005a02e02c048608008bd5765888014082899f000d40805e0d8684005cbc43f400d2058798000a1ca60400421f923000440800cb91261888010080d981000a9880121ffbcc00123dffe00008b3bab00042979d24005a08020b100d288801210f98400300801777000bcc80ee08000bf19d5688020d0239801fe03415c023213951800d80800f29003ee880200801dc5003b388012c33be4004c,
  0x8005771018ec8038082266d00119c8184097adf300000c81528f252800e80803bcb02428881d60800aed7e2d64802a091c18012a08009850ac80c806c0800047043fbc8018698b5c000e080283f002cc0808e080a0c9000384801408002dd060e8c80480575fc0076080010113ce0080480800fad0c5f10801a1f4b6c007e1a7a4000be0844c330000e4802608047fb0006888058432c18026c0a1ef0023e080310300339c823a03b40000380801c45006e508004053f88002601d83400d030ea6c01ca080021d080069d007a490004080082700f600802608006490083cc805401f934000608048a100050080161484f4009c08006230888b4804809b1cc0044080205f04078c801e080011b00f78880240804c0100560080b8080feb30003f0803634a6c4001408014d500239c802a0800c074e6478850e0843511000174801e24c9f000320806e2900865480a20814033000118800407656000e6,
  0xaeb080028056f5800c6a56b1c000e08c1e1d0000208042080358104f48480be080022315a4a0800e081f64f000cf4803c2b14640028080329f00048c8056073870003a026a6c00a2080009773660880180801a11007608803008045c7000a98800608090c50022a480240b8bfc009c0cc5c4001e0802b69052440800c0801aab0abbb88006aa796c003611817000080800425003b608004082344d0010f8801215012c00080800259016cc480040800ef9009e4c8062080059508006b90027e90312080b6d700172c85020800313080032b022dd1017a0801dc500135c800c08068c500099c804802f064001402bb34000a50bc3800e40801b9d0bed7080360800cbb004eb4804e080035fab54a8803008002bd0d6998800811fdf8000c0805e13005b40801e0801039061ae480040807c69001b9c801a080246b000c08802a9db34c00c608023e3031e988034080014b014100801aa74fdc00cc0801565001c4c8088,
  0x80501b003068802a219c6400280811a910002f4801203504000240804d8000c080016f01266080320800c610067348028081fc970008ac802c21c59c000608016bd0098f8803aa40a3c0048080076d015054804a893450001e083055300005c800a1b0ea0002410000170800049415759015e063ed403ba080091d04e398829a0800b290393dc800a0800f6704fce0802a546354002608001990147808082080062b0a1784801e0800047205bc0800808023dd01df308006080022d0111a480c408000ef01f824803e0800209080033700cfa100a00841af10004e0804e0804d590039e4809e0802fd102223880460804ce1033d2c80902431bc00300a655400140803edb03a28c800a0800517003fc0801ea973c400bc08001a508004a900ba65009a0800bcb2697188050081dcb100041880280805b670005e8801a5736ac00a602035800120804177000984827808001cd0185d4829a08068870019a080b205db9400e60a6b02100001080cc,
  0x6ba8d800400801ebb0021d8802a084171100021c80300781bc00f20800fe92b4a808096094e037000014832e0801763096d08839279424c00240801e8901f97c801c0800e35148b3c80140805117000be480100800977323394801808004fd036e1c801a08172330002d88018851f680094080041b75fd5080a8080050b01020080320805d6d00064c80360800b15001670800a49137c000c06468c004e08007c90623e8801e049704016e0800d2d0319b08018080023b1c05608014867448006ca82e60000a091974009e08002a50256f080900533b0008a68c374003608567d1000070805e080268102daa4803e08004a90051688036080245f01069c803a0802203003108800808005930e21a88034644ca00078080010d77df90809608117f700035487b8080004f0800595035ac500b40806f3d008eb4801608022090007808008097970004c0802cb7003c48803208034d3003bfc808a08081df0009e0808e0802441001ee4809e,
  0x800943018d2c800e593b58005a01ee3c00220828c13000510801406c8c800342b752000120800f0b03885c8014080051100dce4801c25a79c0044080c0110069c480c40236ac000608001c1008e80809058e66000741fc408002a0251240048080035f0188b48028081c35b0004448012290b20004eb3c004008427c8dc00a80805cd700684c80964ffb00002a088d3e5000054803e0806221000f708054022be800c4080005919560082de7951340022080008b175800801e0a5044d00000c80328afc2000480881635000170808a059c6c0250080011908001af00f1bd02720f1ec800de0803b2d000cd480289f3c6c00060a5c60006e51218c000402904c001a0ecde800160800c2512276c80023e0888006a7f110c008408000c1077d6c80e4080a4270012548038da457400360801e0104b90880520802cdb0021fc800e,
  0x87ed09000078804409183c100002080a6080045581c45c80740cd4ec01da0804d330005f884ea08012410017f480a837a58c008a080321d027780801e0811d830006e4810a0804e95000770800a08020270210cc8014138d2400cc757bc400460877633000030807488ab8800100801bef057198801e0812943000294805468429400060801d95000bb88014080e453000370800a080351d0482c4801e169c20002008004630f72e080a80800c5f0ccdd0802208006df0028a4800607c38000080a13c190000108010041970000808006a31c8c40814808007cd25afd0805c16598807ec080155f359120805402dba800100802e9706fd3880b6082ee850005ec8024080100f033a1c8004080972b002c94801e04596000300f0000004e08001eb00cb04803c25851c007208010f102a528800c08030df0039f0801808108a7002c4080320819867000134802a0800565014078800ac10854000e081b7ed0003c8800a,
  0x800455005cd08096121b3c044c3068bc026a388648007824e968002427b98000420802fed00060480120800a9f05d8c8803405c490002a080041b96fad4803c08038dd000abc8008149ca4002246a2b0002c8da9b80078019ef8002808001070800419040a590024236bb00044082d287000148803002ea18001c01c0b000180800101011220802608105430000dc80700800059cff90c8516354138038a080008b022b3c8072b4bd900044416c080010026d78008c08075d100031080460801d41037b8480500809299004f34803408b6140020a7d19c0046081681100027080381edf40002a0812eed001004801608022b7039cc0802a027fe400140383a4001e020578001008007cf0b6b9880440860e000840802717020738801e09d8e8300001480160814db3001b908038028e800072080064d2b4c54800c080a699000b0c802e,
  0x3b11ec00361173c000300802b970005a0802a084773500036c80200807b8b000b5c801c080010f0189cc80841abee4000861ae24001e367b40000cb601b800100830f41000078805c0b719000580800199371220805a08012790c4af48044080044f00572c861e994f1800ba080d2170008fc80120397d0000c1acd68001660d494004e08000b33a3d1080900800313356f70806c0802fa5076f38803c080217300ef408002084ff870000ac80640b024400680b9bddf00000480340809a8b006f54802ad1d5e8001e08000c508002dd01d6c5001e0800095aa4bd080b00802309041290801803086000341ad8b800120804859000c9c8032c6c4900028461a6000b61f876c002e0804955003c78806c286980000e91c1a4001008029c300e34c802408111eb000bdc802c2075fc005e2f1798005008010af001bb88016080074551e43c806c08005c9006684817a,
  0x80007108000e50d3d59010408267790000d080700287d0002608045a301604c809a080dc9d002610815e0800c610037e481ae080fb4d0001c88002080c59b000c34806a0315600018082e5fb00009080aa0cffdc00282114f40054080010f08001e710956d0042080a3b7000360801208000ad05b6ec80086647fc00840803ebf0092bc80120f2300043207f2f4001808023590053bc8040080026b080055700f355003c16ba44003003a2b400203bb75c019022f05c00b6069ff8030008015170746688060165a7800220809d3d0001bc808a08003a105ebf0802c1736680018034da8001606b2ec0032080023b2c468880184ed6e8002208006f10abfe4802a198cf000184865a0001e02aec400062973180084080011500dbf080aa080183b0e3e3c80b208068d100025882460803299011c6480441d976402c801bdec012808517bd00004482b8023d940004,
  0x80657d008e2c8024080094d00189c832437eda4008c08002a115e3e480d00de3fc0056555838000c080008303d6d0801808003011865c0808a06e7ac000608004192471e08006082fbc700007c801032d624006e084bad90003e8808408003df0053b082a40818ba10003a8801a0221cc001e0802ec3000778805e0808acb001d7c823c0801ec1001784800c963fdc001664e96000d8080018508004090121b1002a08003f100d71c809c080005908000899b8315039808000971e269c80060810a2d000fe8805808012290034688014d25090003a0b14a40018b9ebcc0012080063d1e277880380808780006128864001808008153402348046080044f02b290814c3e00a8021408001f30462f0804e08000ef080010d0314350026827e2800dc3876f000d208012bf071fc480b084f17c00240835f9b00071c801208029ab031340809a0800eb11904dc8062c8ba18005e3a22c400147a647c00d6,
  0x806d7f00f9d88044027ad000c40434e8009608000d301f494804a0800aa9087338803408000e302b5c0801263e3c4000c0c6c3c00a808019ab002c34802407a5d40032080f409005d6880f40800251029760805008000a7483b008034080017508001eb034789020c08001b109e68082d45b408801100800e9b0157e8810608000c1080033d01c4ad00480818f400620809da900053880c4080934300021081e20423ec0078162efc000c095e54003c0a46a400120874cdb0000c8800a08039bb000564802a08001b7bd0c00802a01fa640006080004f08000c11c99e10072db455400680833929000184801608010b11b9540801ea0b39c00ea080a04f000f908008b04da0003c023ba801b49e2bc003a408018e5005de8801803d3180064080130729e3808050080037300ed20801c0800469cd2858808c0850669000070801c6586c8000247f62c002a0b0300007c1968180006,
  0xe170800200808329011078800a080050300ed0c80301353e4001e080042700b0b8803e0d7c74004c0802eb700903c80600804a39006354801e0802e1f02e218801407258000544947b800d621948c019a0802905037558837001dc8800661cb8c40060c0f51c0008080090741fb9c8046080074b0a7610801e10d7e4000c273f6c005a08001390750a8812c18e2500048080008307500080440800425009ad8806c0df0a0003608017a5002cd4802a01e3a000420800af109313480125fc048001e0810ad70000f4802408004eb0381a481a2080207700c5108104316ec80102080f11b00088485160c8d28001066d2d80002081f74100051480340803209001ca4803e0ed6b0014a060b2400220800aab05b9f8802a0801db30033cc8018080667300cbc480060800935114b588050080122b0131c8808208001f702a0e4802029398c006401b7d40012,
  0x8655d300008c8082080010708002f509ccc100320800d8d014384801e08000950ada2080fa08010210803f480e0080006d080025f07471d001098574c00120804109000be880543f9c0000300801a930097e0802c0822b110000b8801c080058f00cb10800684045c001e080169f001878801a07f024004210abd0001c0612a80042834da4024008042f10004748152080468d0007708004081d4b90001c8801e08340bd00072c80240731c400e65dd3280028080017f08fbc8803608006f709366c800808000c5080037301a0cd002a08028df03b638801218dd1400460809ebd0003488002080112701807c80580383c4003608610930002288050080042d0052788018238d08011803ece801ee0803be300465481d4090fc6300001481da2266f000222f93340014080006d0a81fc80c00801669000adc810eba9398014e08018e5175e0c801e08f01a50000308012080050970e96c803008001bb0fa104803c8a21540096,
  0x80df370002bc801c223c8c016a76b10000160803acd00c7448192080671301f83080181ae680004a08015bb02f8f4803a08023f90047b8806e16d30c000c080351d00104c807e0800a5700daf8809c0800fb30297d0826810000112c718080445b5b38003c08016bd00e080801606831c001208006535892f08020057c1000d60237cc004a0825c6700007080701eaf5003f210c174007c08006110355748030080c3b5000714801a080649f007be0819008001a31f83c08024044a18001a080e131001f7c8018080070963cbec806408003d1003e7c8042080028701e078811a03518400420802195000db0800e08006a377bb44804c0804dd70270fc8048084389500003c8032080063d00c0588076080035b05430c8050080151708fcec800c08050290076348030080098f02feac807208000ad092000806c6a5158011808001cd00ac08809e0828ca500020c842007b26c005408002a507516c802228b3900026,
  0x80594b008160802a0bdcfc0134081bf23000ba481e408fe5c002c080095f8cf584802808018a70325ec803c08642d300005480060806a9101e09080300c4bf0000c03322800780d2fa8005408000430d2a20805a08030fd0053dc801e03ba90001e080274d015ec4805617ac5800180508880048142b98003a08005bf05c1e4803803df3c002808f22bb00005480440801de1163b94808a0800f5315083880760802f0b0118bc8050081996100025483420aed0b100000881f208009c71d2964805808d527b000084802c080332b000554802e448da00048080064d1cc7d081d6081c8f5000f64810204d9200010080004307914080140800d0f0087588076392b74015e0812cd9000610807e08008db010b6480040a3109b00000c80127576c8003c082b2650004b0801202172c006008058970004a4801e08003cb08006f7003db1004a080011501de3c8018080068500d48480480801a3f0065b4809408068d70033fc8314,
  0x80c499003654805c54ae74001c08008bf004fbc808a080698901f3b0809808dc7a70000208048080353b017770801c08032590391f8800c080058100f84080420808041001a04809008003a117277c80901732bc003c3f39fc006008001eb080029500743501d030c7c400420803841005860828e100a6c03de0d1a9800363e20dc000aa855f8002a0833bd700039c808c160204004c0544d400120740a0005c1918d80036080230905833c809a080009d089cb88020848438001605afe40006cff3300060080015d0b7e1080185831a000060833245000864806c080c3850001bc800203b6980040080033b00943880cc08002090092a0804208005cf3b6f34817644c6f0001209e3540016b861a0004808004d5008e50806209668c021c0502b402bc0804d0f00081c805c080e76100509c803001c90c00880806c31001a34801808867910001448012,
  0x814021003030801205d48c004e080004707d19080180408c0000e0c371e5000004806610000b50912088054080b0050010308012080081500a094803a0800a3d027b2880080808465005978800c0800af342df108030483470024a084df9f0000848012080122b0141488098024bd8026808db4a3000078802a3d16f4001e0802d89000b58801a9f5bc4004608069f700e478807a080011900d5d4800c0806f6101f6048016080aee9000330803c080357b0058c8809604649401204b4b0c0026080243d01036080f055a140010c08035ef02fb3880685ce628002e08001d30a2b4c80206ab83c005e08030c700060080380230500048114500002403005800966d4eb403c010935400543f2c5c00d83a198c000a08014331e5d6080f0080031d6438c0800608070ed00036c801208004250637b0804e08001bb027ccc80360f5fe8003808008a50238e8830c080006b08002c507d0010016,
  0x8678dd00015c8032023588004201ff94019208009a9007e4080181f82b000d60c50c4010a5985b0023408005f30029a8813c080003b0dcbf080e608007c9005024802e0800175146ce8802c0807079001f308004080a8b500094880241e756000060826d670007448044080032908006470079850028093264000208007f73722d8802808001b732a8e8802008011c30771e8804208008536048648028180000b4f9344809c05121c001e0800fbb011e20807e080085d0025bc82a27463e0002405cd2800340813fb7001cb081a40802d43021d9881883c5a3800060801ddb18d15c801e080038f04e9d0809a08005f312cfe480620802947031a48801203f6c400281d7b1c004e080dcb7000d68824e0817640070080006508000954c476d000208026270092c880ac075ed0002408027e30a27388014080443f00140080180806ca9001d508028080073700558080c232ad1c007e078d0003b20803f3d000f3c8036,
  0x44adb8012a08065ff00338483560801e1300d8c880120802b6900107c802208002950941d080680800ffb38812080160800139cb118c802608019990009b8800c02e31000280357000078080188f000c30802653507c004c02ebfc0036080c0b30006c0801444ae98001608005931c5b4c805c08033cb050204802a174560001c0819d210006d8804808b74e100001881dc08009f70357a0837e434bac001008025cf00c51c80325b612000180858be30002b080460803f0b0449c480320b15c00132193cdc035e13bc60000808009354ef9d0800a080a4ad0022748044075dcc001e0819def000ab880461a2a040036852fc0001209f11400020800829c32ca8800a080d0150002f480a8043c74000208010f10c61d0800c081b8bf0005088028094da8b000018806011c358003008073c90002288086726db4009457662400cc080281301308c827c01a34c000c,
  0x8c6bb3000018804a080036da0c6cc803408001514829ac803c19f2e40002692500001008039cd0220208038228110001e0e503c0006089b1cb000028803609777400241f7a5c006c080a021007b44802203a0c8001a08b0e2500004c805a294a900024325bc8004e08020fb005f5483ca12343802b81f74780278081154f000e388064071430003c2000003a70058c05004ea4800940812ab70002108032024c440024083a9d900005c807608005cf024f788002280714003648df4800240800c910088c080100800bdd7d0be08012a717bc00240b6b2c004405a99400300814dc70003ac803c106904003c0804717010d74801e0800be900ef6080520800fad00333c802a08008ef01393880080800b47043d68804214b744003cd138ac0106080028703d1d0817c093266d00002882ca08503c00960802b4b00cc68801c0abba00044,
  0xb223c00080800f4f02603c803cb035cc007208030bf000f108016119a24001208018f5021000801411a7e8002e99b1cc01080801b73003f6c805c0808bd900025480cc08003770042d48072084bf6100014881c204a08c026a04c22003f6056bcc0030a50644001c115b840014026fd4003a098040000c0800737042c48802a083e665000264800608001c10323588078a6e858001e08005d5018d2c802a1181b80008039e3800820801843079c8c80840369fc001e08000b308004cd0374110026081b253000b4480100cb2ec0042080121d02f5808062b637dc002e64272000ec080022308002e700f3e9005e080673f00603c8026082ab0b000080800c0863de70000b8804c080edf50000f08156094a04004e03df68002c06ebf000b408017950cc008802e08046c014408000f1080011b12921d01700817daf00054480ca0800c6d0013508252080019959d57c81aa,
  0x809127003c30806e02c744000612c1d8000a08056390002ac80aa080184d02c800803a082b1d70000e48006080027709a68080c8029f30002808025d90d6c20802c0482a8001e080a2f700392c805a0cdc78006a07bccc0186686d18014c302aa0001c080025f07a38882660803eef0025ac81c03a60ec003c08000610328d4804810ab5c00800800925b20624800c0800fd318451c82ce08002b3010860800e0805a5b00082c80122b79e0001608006a3053a5480300265a40008080fd97004cf4804e1da508002a08001bb080038f01561d0072082b4c3000070802e5e8d8c004e087723d0000d8802a080037100846c80e0080213501429c8522065f200208ca7d90001e0801615122dcc80989e582c00a09c17c4007208009850c960081200800b150f7140806c0801bf70028c8800222738c003c7f2284001208049df0005c8800a89d654002c08d4840010,
  0x85407d0000b4801e083f6130000788014078be0005e87cd2c005a025dd000d80281400030bfc9a000480800259006bd0807a08006d3002b5481b60800dab001310801c10a59800c88800d800220d7f340032080464300890080ba109dec006440ded4000c080003d0556a4804831b96c00120801e25167da88012306fcc0018080677900084c824208fb6001d4083ce770000688070080050300ebc880489dbd38005c06fb50002e0a7bd4003608015290c7368801204d3ac00a254f120002c080067f0181a88034080006b08001071892a10020158260010c08001cf8a4a58800e039dc400d0080021d1e8844801e020cd0003801d72000e2080015108b17c80c204eba80016080b8d5001d4c80320800071026228802a0897429000034803008f2d13000014806408713210000b480900800685014784835029685400e803c8c40036,
  0x8013430256e8800a06aa7c00020801421049f90808a08013490014148154089187300003c82100801ff30339548548081d7ad0010cc80d6080f38b0001f8800e1ff4ec00420819171001f7880060803335000514803c0800ab5004934800a0a28a0004e080043f42942c802405c03400181660bc00360800da36f6660808008000e908000f102e3610048080955f00f250803c44a968001c0c44a0003008003f55dce40803608077b300045c804208048f7000330802a02079c0020080032b151c048078080181d14ea84806a08003b3a36488802c08001c1080022d016421002a5a9e54002229d888003c16c17000242dd788015e7be7ac02d005cc4400580800985001ddc80060802eeb00df50801808089c300180080440800107017728801c06e940000669a5fc00620809f7300e030807e08007f718d27c802e07eee8006806165802ca0806a9100124c81e0081138900052c8046080f58d0048488012,
  0x800c3103cae0806c0811c8006208221bd000ca481361aa46801fa080d3a500019c801c08001af0b745c84d40819bb9000e34800603a6c800300803f6700055880260aeb14003608011d100a2e0806a2a56ac0012080208004a080008908002f902abed003403a9d4002c0d6864002215b310000232f9cc002e01a31000300c1350000c01c818001ed148040012415008007408015910094f080300812b81002510805808002c593b8e080140379d8005a080be15007f9480be965988005a0805d6700029480b414bdc400a408044bf001ad48198ce2e140574082e56500006c804819116c00864c96d000240800a8b24470880462c36ac00660803c6b0047708038081bcf5001fa080420800e7166acac803608003e5be90f0809a090f6c00080800377080062f0089bd000408055c90004a480182e57140042080095921405080540844fbf0002288020,
  0x801609210778800c080006507ba60c02e53847c006808059f5001ea48046917718004e1c8e64002a70b07800080800c7701a6f88036035984001c0800f0d14f70c80c0080064900c03c804a0c361000be083c34f0001ec80a2080033b00861080800800b1b078c708046b241540368080c4d300024481f6080552b0012d8802008004b13ce9c8806c152db0023a21680c002a0812e2f000358803608001b70221fc80222e31e800020802ba300185c80be01e0d8004e31854c001a9cb7c80060097cd80150080277300b2e88016061dc4004808137a100249c800608012df1ba620801e2ac90c0032080016f0143c081a809b3d001bc67c3080098080069d32f48880be088746700003c805c6a02040034081b3dd00011480380202c40030080ded100028c800a080016f07885880380f3ce8003c080041904ba60810e08024bb006b0c80400801cf915a8548072,
  0x26c880074077aa0001e080067f039c2c8076147b58001408002830d8b90802e2d20f400065c3e0800360800c25027d748042082820b000b288044080079f00d37081020802947009fc4802a23fba800c602397402dc03cde404600808ce30004a4800608070c30010c88038087cc800961febb4006408025cd00063c801208002b3005ac0802a0800fd30179348018080013303c3b4806e0802f6f02d4a0804008050c9008be08030080035b070f8080440e0b58000601b08c00100800edb010a04800c080c5770005c4800c0e016c009e08000490b1b6080be38ee8401c4754eec0046081ec4f0000908032342004000608005d510afe08034083dbcd000048803008091c9000258804e08018fd00366c801430f814000a08007f764c140807228f64401e8082f93500008c83a008025070099cc80147e9164003c5db9ec0042081dce1000688800a98c91c00ce,
  0x7e2d000c20204d400a2080042d10367882aa05250c0380804e3c00040314940008cc3634000a08db58004815c948004819501801ac0806c050057b080be080486b015bc4805c1890140030afab84002e0892ee700006080500800161080017f00c981006a04c2540054108534004a0802b3d0901d0801c08052bb0190c880020800503100e4c8082086bdbb00003080f208b549500001c802208002e703d008803e0806c6701679c800402e014011602e5c8003008286d3000a2880340800b65b3d9f081ec0808e25006768838a080060702fae4804a1af5f00010080015bcd25d080540801f4909ce88800e079dcc002a09462d5000028800c08b03e300004080060801a9300fd54802e0800f590ab1388044080032b2fa7f082140800a13055038809c080005908001b143cdd1009e080384b000afc801e40b6f8000c0ab4a000280800f43012b10804408000e5080051702303900844a7e00001c,
  0x2d4ba40006020e280064080001d080002b0f1801003e0251d400280803c65002ae480180800071047d6c8108080586d00ee1480320801f1b0028d0807c08064ab019ab88188087b380024080545f001f4080281a9cd000140276c8001c0810c3d004ef08078080006708001b10fd0e10018441030004e081a50f0001a4803c0803e0904a934800c0941e9500000c80380805293012544800a080410b00954080aa0800ab50368ec804204a69801260800269021364802e6ad34000744a0fd800280800be9002b988518080052968bf588198080207d002438800a0a0aef500000c80120801df9000a5080660de81c002005436400460800257080040f00af39001e0807b9b00a56c8042020058000c080e789000900800608a5ba700009c801e17506800063ab4a4003c4ddfe40042080035f0692d080500800059042590802a0804fcf00082c8132080d2e90006088010081d521000948806c5512e0002648f47c0022,
  0x80040f1e0cf4808203a80000260800c31016f8480fc0ed8ec003a0809bcf0069a880666c24b4007809882c002c5356cc00420800fa300b0f0804041e350000608198cb000ef48006080008b08004ff065dd90012086f7eb00006c805a08005570450c0808416a238000e0cbf3a3000004803a0801b25001db8804e0805ad300120c801408077a700dafc80d6060558009022789802c0d429b8000a80c12400440800611031394801e08001cf362cc080340805315000588801405687000e2080d1e30007d480420814225000dc880380801b41000e3880f4080056527a8f080c829f50001ea0801b8300b93480d87ab2b400620800083030ed8800a0801b4700f0e4804a097608700001080580800061154aa08030080f871005d00802c080018500f9988012080008994f46c80cc08029a700401c8012845b58001c080006d048f30802a08007bb0265148060080397900318c800e08000710284e083520ae8c401f4,
  0xd586d0000c2d04c8003e5cefc400301c8ac4001e08ae9970000808076dcd0ac0032b8bcd00018526a000042859a44003c306c04000a08002651f5db0809019bb70005a3e68d400120621a8005c080aa95000740800a084ec4700005480560800a490020808018080335b00c9d08118080652f00042086ae6e034c00900800551004134801808f5a59000054816e080003b052f38802008003fd00557880300852f800100823e2d000498804205265c000208007451d55508048080083f006740807e1b3f64003c0804f67017494802803fa5c00202e8364001208000c7123748803c0271a00018040db00040080a3f1000210802a102cb400140daa34000a08000b3553f2080201e3c20005808003ad0c477080202490d0006c08000833b571880f00810d11002788848008017230012f8802809971d70000188014080085d01cd8082be,
  0x80026900bb80803057f720005608007c30184cc8040080f3590011f4800655e2e80036039ad4001816286400c00a0054f00000c809c0f0ec4005c03acac003c9ffe44007805bbf4080408024410c6c1c8114080006d08000f113ff4d005808017bf01035c8006080015d17317880180940080038164b78002e080010d14b20c801210771800d40801795189ac0801639f4ec0030c2c16c000820728c0004c57d2c000c0800bcf00d62c800608006b903c43880442b13b000280802fe700cf608054080092f004cc8800253b624005e080616f0002e8802a080025908002d702ca25002c08000350d80948060080094f0126ec80703719340014036f04001007455c006008242cb000264800608008e100dea880ea62013c006c052e24034408138a7000cc480040f4f5c004e08000430800097076981003c08003fb080fe8803008827800683c88280094,
  0x8079930057e8821a3e29d400c0080033b0099e48012081503d002c1080680dd0200018b812900060082650f0003d0809405ddc8008a080d42f0006548086270938004e080118300b4bc801c0804ded01098c80020800d8111c0508006276d4c00a08dcb340084081152d003d2c800872c94c040c0fa8cc013a6ccce000225614d4004e033cc0003208020510107fc803a080062f005748802c0802c39058990800c029858001c2a4ec0000203ca6c00400800e9b02f8a4805c08003f108007c90048950048083951100007c804c05f9ac0014080083f00d18483d603f0480122081a479000424818a0801e4900d410827008018130437d0801a08002e76f32248018080ca39000dcc802804488c0014083c2110000ec800608021970154888018080406d0009c8801026395800a40800c770632508066080dee300094c800a0803445018ab080200807d1b0019d080420b81e40016,
  0x8003cb0042a8800208144c10020b480100809c65001e3c804e6d10e8004a18b57c003c08153910001fc8030043f1c001608000430800067043ef1003e080006108000e90302a500040800529002eec80d80804b0d0080048018036234002a08004630cbd188048332fb800300a3188001246370400180801d410fc5c4802402460c002408000891537ec803c080083f0044f4807e08003c7088590806e08081df00808481304904c400ae07ff3801b0076bd802640b4750007a079d54003002f52400241982a4006008017cb04a9a480720802875019d30805e0420fc00606855b40050082137900011c801608000f1016788800c08004c70049b081e8080033d0845808004084c46b000228800e18229c007c08059f30009b480660963f6f00001880748c5af000ee080b5a30001bc81ee73ee78000c08017f5224120804008001b71e7e6080b0080003569770080b80800ab5013a7080a4,
  0x80065b0058c480340439a4003c02691c000808db13100001c8006080078d01689880ea0870531000124801e080022d061798802469c340003608175f300038c80700817b91000744803008001b101e084800e080032b2fbeb88060089c5a500003883601b1a080058080010708002d7046c0903f0081cd150001f8802aa5f3fc00140800ce523b07c800a08001370136c880367fc9bc00e60802bf90009e0803c130ef80010a923d8000c6b87700024281c88006804b00800420802ce1070acc802438c684005e16c35000780743a000c01e8160003008029030246008098045a1000402500b0013a07a09c00520809bf9000ac8800c32aa2000120822e650000b4805c080095573c054803c1567f4002e082a6cd0001b0822aad734c01e6083898d0002b0807e4b820c001e9e208801622df59c02ca080496d01ccc080a20800b1b98a58c803a,
  0x1a4664002a515630003c08008710035988034095353500003080840e5b18002c08437b10003d08016093015900003c80aa0ce950001c081a6090000a8826605ea6c0226133e0002cc152948029a27a7ec003c628c4c001034902c003e0805411002320800a0800b9300807c80260800223088540801c0686e8001a08206350009f480180455e400160800b7b00cbe880720802a9700a5fc80060802ab906970880b4992fa0001808008e104269080060803341000c6c8014608ccc001e2f62000034a5fd3800480801069001f38801a0800aab001694804e080043f3aec2884840801433005bb080b02d6950005a080013900e4d4814ea5e5800230080115900182080f008013d5001e408010590a60003c0869941000168801208011ef0978848042080052f00d50080240800e8f6691f8803008009fd01af5880d208017f501f62c80320805fe7019630800a1e6cb40014,
  0xc2c7400100800293022a4c805a928fb00030390f9000381b4820007608006fb06afec80240803c85008db480900812ec900024c83bc04a2e40142080285105efb0800e0801459004244805a0bea80001ca087f8004e05445c001e080079f03f750802a08001c100e97c806e0803d37013e40806408022e5001f38807a0a7af4000a087c5af000030805638767400b40832b67000424808a0412780160080004908000c7066fa900e6080008b01f66c80166cbaf0000c0915a800a4080201b09b2108006290aec004013ab5c02540804787002c14822608037a300939081d6080026b005c14803631541800044303b000480804897001b008080048e00001608058f1007f5c806e0800eef01ab48803a0801bc5000bc4803c08001a300d86c802a34fe48001212f7bc001a080037308003f500a9a100ca1133ac002a11e218004208160550001d480a4080011b080023b0f91050024,
  0x8003c7005af880108c33b800260800fe9049c7c804c0d9ac4003008039a10752f4803008000b308001a505dda5003620a1c80078082c98007e080043f05085c806608001cd171e108006080685d0049bc806608003137e7ae8803016222800a22200ec002008000f102ffec80e408009d90a2b0c82ca08003050237688144a02d300052084fa0300003c80540fb4e400240802309002ae4804808086750002f48134080a0d9000c948180080613900179c802e076098007208010a500117c802c080085331a65c8052038a1800ae0820d0100018c801e0800fd900e4908012309d5c010a08043f90009e8815608104f900010480780855c39000154804065ed4c00300a2167100000c803e080281f0c4660808211b74c005a0276480024080a7230005a0802a08020c5038094804e0803703014190800e0800aed0031fc8012081be530000d0800c153cf800640873fe5000030804e08010390119648008083b31100049c8090,
  0x86fa3700008480f00809041002f048084080473900038480e037a4bc0018a0c2a4005a0803a4b00059880040800827005bb0808c08016a9006c2881ce080def10032fc801208e0a2b000038815a01e33c0104aa2244001008009491dc064805a0800a8100bcb88024080163d0a7b2080180895a71000030803c082d28003c55cec00122455c2400220802b31027d98800c081165f0001e0804808091c1009ff0818e0c538c02561fe46800d848f228012604cc44003803fcbc00180822d4100124c800a080039761b4c880982832c8004808000b5080021d08ca69000c0801387029140804608018fd028cd4808088b03400b4022a14009401f73400300b9a0c026c080183702642c8028080577d015dbc80060803df301ebd0804407f8380066aae87c002208050a1000fa8806e970ce400185002f4007e080085d010d9083240800bcf005f38810e08093b3006b0c802a,
  0x8000c716d8bc818e08000c7080011b016889041203fc8400420801ec505be00809e20879c000c4de8c4001c282c3c00ea01f9e002061e9a2400c601af980006080110b02cbc4802e080008302fb208030dab2c0001a080040f033584801008009f50576fc801e0a4b50003608073bd00153c80120834d65000360802404da4800ba07aa54008c0b702c0018093115b00001c80d2080260f0018b88028637a88000c39f9900018082dd9100006080500800f59079e408060080f01d001180808e08698ad000024826c08382bd0000ec81200832fc500060484ce080044f00bb30807802c740003408055a90006a8807808049030008288074080049d006580803608025b10447bc802eb5810800240800b9b00a3b0803cb491980006080011580eddc80080814651000134801e0c9fa0002e0803121061fa48024080048b015a2c801e080b8f900a8c080120ae084002439348c0018,
  0xd25dc000814bbdc0006080863f0001d0801c1622880222080c28f004914807a080007f08002e70a1fe1007011388000800a5c8005bc1f50d8005c0800c2f023ff08016da9c9400d8080013d031cd480aa0673a0005a2e87fc001608000351683c0800c0f625800742ef840000c13b2a8000401a0a000420800b992ac02480360302100012080ac0900303c803e09c9c73000010812a0807a1500744c809e0805cd101c70080823e178c009803a24c000a0806aa300a09880740a3190008e080050330dc5c80d408008e10075ac81480800a97122c1c800c08007d30b53d480808121bc008a7a92300234082bfd300018880a8025aa80054080078b14a3b080640815c8b000a088086080094f00356c802449d01400100801ce10276b4802a057ea00030554100000c0802c41067d888006080090708d3fc80c208008bf00e9d8802a080240b01020480a0,
  0x80529700495c805a08064750012c0803c080037700ef888084867240019a080edbb00034c81f2080009708000bf0209190084a185200030081adeb0017c0800408181ab0002288032080329f0004b480060800b1b009e488004085962f0002408008080125f00a9f080d208005f300e41c804c040eb40018078cb4002601fb08001c0800ac10464408078a16af00006049d4c006e33414800b40800151b506008010080085f04aa608084080050300ea78803008412f7000078808c080145908d0e0800c08012413bd9f8855008001f30625388120082687f000e88800c0805045027b10801a0817ea90025cc806a06c0a8007801cd8800860800a9904bea48060050044001c080258d005f4c80621233b00004080b8190001f88042386364005c135e4400344293240036058c68016e0800d6919a6c4803c080808f000d44800e023948004208037d5001b74801208005273d0120800c456c98002e,
  0x1b78c000e08007130071c880880845f7f0000d8801a0802353055b4480280a39f2700000c800e0805a5b0008688046080061f58d9c4802c080040700464c80160800e0900b0588032103d0c000438c01c00062fd9c0038a080f0710029f4803c080009d07fbfc800204d810006c0800af30140788034c54c9000920b700405e61b70800018080371b030ff0803813c5a0002e080128f12a734803008031a90007ec800c166ca4000632eb000032080b21f0090748036080006d6d6df08046d8d3d400c2081424b0000e0805a0266e4002406e684001224f70000fc08002e70683d8804e080d04f00539c803005c954003616ff600036080254b009044806406123c003257fb78006a0800ce30178ec806c080159b013b54800208002a5a57c188018080035500891880fa39adac02480804ed10055c48106a19d7802840800407003b50807c0800f310063188012,
  0x82c32700038480500b3d4400821c5fc0002a0803c5b002bbc80781266fc00de080021d0096c080a4a2158800100800905174768805028c6580022080068501f2e4805020144c0028080085307e65480841843a4006c12fedc003e080032b00723881d808070ab0025688012080025f4a874c800e08020c300b678800a083880900078c80440802dd300e954801e391e200030080319f000a0080220b664c038c08063f50007f4821c06f3f400520803e09000918803c239a90000e154414000a0800b1b0d3da0803208004091833ec800a0800ad9005298801a0ba70c900000480100800053100e3c8012080c51d006870802408ce3e30000188008080043f065168806a08003d7003f6c80f2856420005a01a05402d40806221003834801ece8ff80038171e480160080623b019db882cc0853d0b000040818006a24000120800083080042704694d00ca080049301e5e880b00800269025b88800a,
  0x511ff4007826de7403fa084c8a30001e0801808cf70004e0803aa5003c9c80320800c1100e230804808030590004a080580807f19001e908014347228000608023dd0489bc806403a8e401e60808189000a3882ac0800e8700405080060a9a34004e0818ead00073880020227b4007c080016100e9f4800c0808351000bf48020051214002a0801ca3002d4080120ac7fc00b408029ed013f04806a029460003616749c00200803c4f00055c803c08009f72a9cdc80765642700080a24090007208001eb054f3480060803c3503a2a080346de3a80038ac9b68001e080049d11539480cc30dbd401980b1c4c00ae0d20f802b808026b300f7a8801c08001a300a68080246d5ac80024080058f106cb08044080335f001708800a080876b00ac74801e08000a702da68800c0801f75000f00808a080092bb3cae48018083aae10000e4809208044450074788334082d54d0002708066,
  0xb64cec01bc2aea4400120824b6500048880d60801c8b074a0c833802c57c00ca01a838000c0800a8b08dc60804ec29a0c000e08000c70f6aa881f208b4fdf00002c8028080071300519c80620800d2b0016d0803c60d8f8000a023dfc0032cdb7c0003451019800ec01bb00000c080112d01e118805208021b30785c4801e180528002a02508c0036081d07b001458801808011c320d2e88048080189b00cd9880e01f061800662dc74c010c0800f31009d14827839263c001c0800709002c6480540800de72c81c4800808b968900008c801ca46454003608000d3c07860800c5caf18018c0800be120af3080500805c770069508046093bac019e0536e800261c835c0096022af0002a0839bc001e67b64000120873a0b0000d4801008004ff01329c801e0aaac0002008004459f3d00816c080866300cb2880320bcd7f90000048120,
  0x4a80f0002a073eec0052080014b0193c8805a08017ff1da08480aa094c9001e056659003b23486fc004208001f7059658801273956c00ce09f5d550000088070081f8ad00007881040805bd5011800801808015650025908078b538a0000a08027c503411c800608093950003c0802a5145e4002681182000542902d8003a01b0fc00ec0802fab01b964800c0814b4b0002bc801808006a1019da480400801cf300633c80141e87ec009c08007090065bc8010080092f1f23cc80c6027348003808410d1000478856817dfa8010e0802f7d002334803e06fb8000403e3d00001e08004190e7abc80140802eb100113c802e081a2730003c0800c080030100574880200e1358005a08078530039d480240806a9300c314802808a6f0d00003c80800816ed9000574801608001d30179d080320c85b4000a0801db30b3e98806c033f600020038860001e080025935c4748030,
  0x307118000c080474b000e3084de1f577400d40803cb50014148040d6101c01341d7b8c00280800ffb00da64801a42016000de087d0cf00008c801ebc0cc8002a0800b8d0228c4800a1a68800006096cc1f00000c807e028158008608124bd00235c814e08078770034b0803c6536b80002080026b0b8b048010080478700821480860610180010082527d001068800c27db30004404d878002210dcac00180efd3c000c0800c41756bc480d408003b904b50c817803345c0272092260b000020804c0821c950007f880448179c000d82059d0027608306610004dc800463c17400200801843005f8c803a03a24800d408043eb0071c0800c08008f50c9a7880280295c800140845f59000110808808004d50052e080540b4a380030c51f48014c08231d90007008010021060001a13c97c000a0801021001038801e080013d02313c8086,
  0x22d1b4002a080050bb1e29880200803cf70029f880c00a76d33000008800a08011a7281c9480ba2feb300084088788007e081f1390008c4801a080178d00164880a008000a308000c503f43902f60f76e4008a9689a8001c01b420000e0802441085964809c07f564038a08840bf0000388064a823d0000808000bf046720810227b744008e08004e10a0a4080240923533000018800208002411c915c80648ac99c00860801aff000d608064080064901fc38808008229c1000188803a0fd1c4007a30f5b00076a1f8740002136900002e0801f7b001a648018080254f00417c806222fb5000d004107000547ed758001e082309f0005c48008080326b00652c800a0808bfd0036d880206ab93800280800b234542d880f649653c00ea316c68008c05a920000a080164500315c800208f5f39000038802e080022d00acbc80140a0b50d000014801c08005d500f2ac8002,
  0x8005650ce49083b008001250218f0801e0c53a25000004800608001bb84a2c8802e086d89b00005480060800191302dc080080803191001490800c0800ce5001ec880780801d350f49e88096080019908001f704a205004808068710086b48150086dac01ea0800883006408800208003a1025c9c807005b14c001208000c10f5910800215d7fc00100e6874000c084d09b00003c80120800e09136710802a5a79a4005c4c162400c008004c700b86c803007a44c003c05d604001e02d3b00010080009701af1080240800c6d014f5880b429e560045008001b705bc80811c045f58002808001bb00a06880380801619002ca880a6084ae790001448056034b70001607383c004e292818002c89f770004e0221d4003a0800f590b9be0828a08014b12e01bc8054080835d00059c801e0801d39001558806abe689c01880f9ff4000c0808ce300943c801e0800a85003790801c5e8c780006,
  0xd0c5b0003408003a1004e488012080177710cb3c80ba12843000d80800dcd0021c081e008000b508002c501f68102a808006adabdb50813608005c90261248152081f26d0000e0800c080332b000a78803c905a10005203b7e40056080003d12ae4080460800923004104803c55706400140800ed5001204806a0800445201240802619d5b4005809a614001208134bf000120800208181f10012348054080a39700082c8004080219709600c80966323400038080944b0004f080946b4be800a808001d317de2880c20812ca300029c8196041c580140081000f00561880e80945780006d4cbd4038a24c4c8026a080068500303c80481d244c000e3d3868002a08009073425ec80185ee734004c0801867010cd4801808fc7c004a1ba88800067501dc002408023c9029234803408005bf7702bc8020080102500194c80280a3311700000c801a43c858002a08003730153d4815a,
  0x83d627000048803812ca28010c08000c508003d102bd71000cb5add802a0080018d080033b00ffa901d407d55001440819fd3000a688206080e00500065c8016080100f00693080320898f400189280e400240916d7100002c807c03f4140020066cec00460800593007ad0808c54dd7800a20802add000fa4803a0802063018ba08026719fec008e0811a3d003e5880360801ecb16f2b48060046e2400ea095d1800860808b07005b1c801e0827adf0002b0809a08007517e60fc80ec80ab0c025208012b3008680828808052db0110308162080019908006d9009195001015bdb4000201ff88001c080e4190068108050080254f02c290800a08029ed0501cc8054080033b00a1648012037b30005a09e78cb00000c806008000c108001610c915d002401a4e40012080009501be1080ce2565dc0052044070001e08014210051cc8032080028708009710061d1003608035bd006e0c8036082f2df0000e880368724bc016e,
  0x2c044008208940af000090834408053fb03356881180800083911478801e3fad04002606adf0013808018d70d62e080344f2588003204a4bc002a080026541800080600800ceb002e40806c01e338003417160000e4080e7c50011b880360823b1500114c801a09a7f8007e0d739c000a3eca48003c080416500cdb08018080286108592081407512e000720e8834023808013ff00120c853018f61c00480800e27000fdc800a1a4258000241bfac003009a48db000014803a0281700018080032b013200802602114c002a08001b17a4260804c51e1780006080010d01824c809066d32c004a08005cb05351881140800089a10b608082085fbc001808008c30416648026130420005a43a33c0078030dcc001208003a10045c880545e77b0006404b0a8000c05493000180802ee7000c60801e08007270038948006,
  0x9128e002fa021d7c0018080036dd0a6b4801208303f50005d880280ad8f800782182c8003003b80800485441e800303d051800729651e400b00b101c0016080015108004b1016069002a08001912af5c4801208017c9000ba08060112e60002c05dc880028076038004408001333db85080760801c090c900c802004d1ac0112080247f00f0608096080010101635c826601e238011e01b8940468081f16300011480f00803d9700636c8012080011900d728800208076330064c4801212769000b2080808d0026f48014080dc75000764801e0806db7016538800c0309d0001c3988c80066080229102cb8c805c054f040010cf4cbc004a08003d1652c60801e0c8984000a081b1000022b3fac001c37ee7c002003e554004204579000040800751009d9882d80817aef0003c880060811317000254800c08008e903f3a48090,
  0x8027370e8e30800c0815b0b000438800e1db10c006086d9a4001654ff90007a1e58cc000447337c005c0801bbf003944801c2fa324003208b34ad000020809608068e1017464801e0804f81020f7880b8088a085000048800ca998f0000801efe000120804409000dfc8586080398300fcf08090346530001a0274640010080a98b00021c80321f6828007002caa8009208017ff14ff848088080064d080071f003cfd01f84c2024003635c8c8001208008052235e4803e0800653080065b00276900580801d41013128801208009c700b5d4802c319bd400de30e360006c080018d307eb8805a08000ef152734806079fa84001e06405800060800c6d001bd48006100001f28d200802abfae5c00166a6680008606c6bc045c0801df50008cc80f60c8f5000640800c5f007b4880120806703007d34800c2de13c00140807e9d00fadc801c080c77f00018c80e6,
  0x80098f6889408040080025700624080069c50f4001e0801c1900304880b4080ce7b000ff0805c2207c80514080518f00291080da086ab010001f4818a0801f7b00094880b40e1900006801d990001808019a90bb000803c0801f9900491880343113a00014471518003608037f103e4348004173afc001a048d7000a60803c01008b8c804a74f410009aa0e0b4002003861400300e6444002e0800829107f40803c080020b00a068800208001850443cc80041769c40056083145f000050800a0800d8d05184c802008760df0000a4801e0800b6f005f8080780803029003790801e08020e70a2284803c42303400ac074f34001210000470673208020080358f013fa0803a8b0a64004208048470007688060085968051208041f900f8ec82283f5bcc024a080000d2a4c2080260b0d1400043dc1640006080092b00300080180804e95008c10801e080141b0033fc8042,
  0x8033b90008e08006021e44001c09aea5900000c8002080204d000a7880180804801013708807c01fbf002cc5d99f8003c080d34b0001a0800a08015b508c39480561effa0002a23b9340010d1e5b40066080002b647760802a09f586b00000c803c081c0c000608003372e7aa880320800a1353e09c80720800ab500274081ba080089f001bfc84100800337015d3c807e0387700034096ae9d0000188042080bc450002c4802a0c0990000c0a6ae8006c0800011080003d45ba010030080def10003608020108920004608023f9004074801408047c3001e8c8004080051b05e3a481a0323ffc00482d1804001609b04f3000018803608009491a1054814c08136130011e4802808001b700864c8002080b5af00a970802408a7b1f000038801003cc48006008001eb04fc68801406b800003609823c006a0806a070003c08002080368f0041bc802a0535b800123bdb3c00d0080340f000a148032,
  0x87c18004810000ad13cd8880c8080283f0e10c8800a08004fd07605c806e080170f061418802a5ead1400fc0801d4b05195c8162028af800640803bf502dd5080544a33580152080079f05495c800c0804cfd0003c48048080944500253c80360817f00006080149f00e584801208000b308000ef01fe21000a080cef50012e480c004953c002408000c72882648030023394002403c84c00e0d2b06c018a03709801380612480090080f805000df880ae02d5c40024080016f122e8c81c208001b707041083126505d401080801505079f1480361a70300020080011b2e6af08018177200004008032b700288080320556c4004c4e51e40002080403f032780802a031d2c000cabcc2c004e065728003008d5a510000288282080add50002b483d6097bdc3000018802c0b8c70002a024e3c001608438e300015080200801741189170804c084149b000078802c,
  0x96fc580028080080f08ba88806c08004fd8f96408146080003b080010704b4550178080013303251480440811e3d00089c804c0800aab4213a48018080041b0ad94c800e5405c8011a0b329c001c0803b3900078c809e080013d0372d08168080119b003020818408012731e42a880b6080370301886c80400801475000d8c813a081c4dd00059880164fe804002a0800397009bb8803e085375b00016480a80800b5d00b51c800a790458006c0201c000020800737032684800a07c908003ca7e4d00050216df001960b6b44026c21308c0186b3c600000c0800a670121d88102080e42b00226c80ea0804d6b0072d081b0031bd0000a080224b000c54801208007c3ad8638805a3cb3640006082a7f70002b8800e9d103c00282018ac01102e7f6c0004080164f045684800c2d684c0018080074b01a064801a3f8d38002a080069d0aafbc801604f158022e08000ef16668c829a,
  0xa5b5c009601ae8800340936c000cc080091d16f758801a020ef4012008001cd05a39485640809d27000674802267a6e8002613310c00520594a8009e08000d329e744808e06e760010e0802e2501a6dc801e08013bb1410a8804808000830800095071bc90026080f65b004b74801208052610005788012338da4006aae5850000804dd800028080285b064110802408024c507c458802c08011c30027d080460800f6b003abc802a0801b41000bd0801808009770022808024087d68000e0923fc000c08014a1015ff482ee08005a7004bc882f807ad7802841b683000c4080026528d2c88002080118d115d5c802408029750008ec805a1304d8000a080509f00eeec801e030ee8006e080189b1170bc802e08d70a1000060808a0800c414451648006080060d004e0080500809953000f20802e082c1110003b48018081782100027c80189e088c005cabc39400121901780030,
  0x822ab70002b0819e080137b00756484020800f6b150c50803c1006e8003408606550000f0805c08000bf20612880300801e0103de288064050370005029621000180802285006b20800a08036590055ec800613a1000090080032900f72080240800fb309a30880180806e29009c488018b1c558000c0800139099660801808792b9000090802411ef680036080245f00219c8036058d7000180800463033960800801f6300034080885100049880e4081048d0001e080d401a0d8003c0615400082080006105d7ec83a2197fe8020a0800b3f09d95c804e08f52b100001880020426c4000a113010010e08038dd0079d48078081a1310000fc803812af84003c08af5c005a08017ff003e08805a080095928feec803a08007452975a081860bc664004a653fc0000c080580d0009b880100800083080011b01e529003208011e701f9dc80120800347029c0080420813e770006ac803a0805d95014478801a,
  0x80011b02a1e880220230ac00081b6694002e0ca21800721d7d4400420802abb025e6080480f5eb0001e080097701e65480b408002cf03a764800c0834f9f00024c800c77cd0c007e080069d0ead8080200803761015bc0802ac11f54000424e73c00248b557c00180800943003cfc8056080042d08005fb0084410022080266900966c802a08002f5057828800c057cf0006601d9c400360801ad710c788801a06c7f400100800e7d2d236483740808447009fac842401e1d400740800c615a82b480280800355372bac800c0800f470f58448060081f9b50000fc80d8080259f0d9a04801401a35400540802b8d0026a4802a08017c9009d308048080004f080010d0cd7610010080132d009b40801e0a683c004201ce00005ac404f4007404f6b400820807a5f007620802008000fb080031d0161e1001636d9440038080202700ccc48028080101f0af014807a2255c000de05061402ca,
  0x480e400a2080077900d998803208014e3002e84800c082719f00005c805a0796e80072080401b001b3483d0080332f0066b4802603a14800420801bd100328480282b5ce4003e0806e77001ce8801808013c3002bb8805ea649ac0018081641b0002dc83324a1b68004e08099c7000814802e01dac0003c08003f103eef8815c086556f00003081ce08061910004d4801e0802531064bd88012098cedd000024801208013af0b4e10801e080883700f4ec801e080d32b002f58800e07a8940018080517900923c802a080006b04d73880280995e80078b18d48001841b2780008826f78007e0ffac400240468ec004e08005d5a57888800c08274d500022080042e87980038d257b8004c08005cb002fd080861814b4009608004c12137d882b80808e7500039882b208013690157348174073fcc00f008006538a8abc80600801a030062e48042080368b008768803006fa480030,
  0x5fe584002411fcdc002404ea1400b0080038f010c0c807675291000025b016c00122d7978002808004cd0074e8805408021e900117080082562a000ac08001cf2efb18801a08369d10000748022cfabf0002a040b0c0018029e5c002a869868000c314b20009c083ca790000a8801805a2880030c43d580050080eb31002e188004720570001240962c00a2080008901b858801209b6b7b00000c8042080035f04a5208006c294cc005407f19400060801a110065a0801208004eb01fadc807802369400ce5ae7d001729904a40068080eb3f001c6c806a1b45a800720803e29024da4806c081646b001464804a08028d900cf2880060800af10177dc801c05f48400ea1aa84000de08034af013d4c827c0800dff04c464810e080a2c5004dd0804a0fa72c00060800e870028f0801c0b6778001a080092b03ff7c804c,
  0xbb1e000ac0bc358002408297a3000b4080180801cc90009f08044258ec800280800c9d0044b88038085f52500006880b82998c8001a0809257006f64802e33895800080800089488048802804f698001208c4e4300003c80e4080055d01ad5480ce29186002a408151bd0028c88354080cb63005c1080c00403b001d008169f10001d0800a080017b01194c8020946e5c001e1cda40002a080371b0057ac802401b0d40010080199701e93c8092c03fa00018825a3000100818af70000f0801e01c41c003e0d7ee8002e08174c50002ac80c00800dbd013e0c805c08322cf00005c810008002bd007eb4802008002cf080048b00808500286140f40032196e50004e08000a702363c808e08011810f8a488008360518004241a25c00784a0e4c024c080006d371e2483e4041e340090083f1b7000544806606210800829ef664001219a2e0005a,
  0x80035f006834818e031520000c08066010100a880ae0801e8f00389c809a58ea68005605f054000a081d1c10014588018d2c5b80026b8f13c01724a0e98037e0a157402d808002cf0085e4801046416c00060801d53000840800e08003fd119764805a0800f5300493080820803119008634802c080625f000484800c0530cc000a27b3b800084b0ff800768f253c007a0800bfb33e3f8802a123bec00300331f4001014ea040002081596b00032080340800edb0402d88020048f680010371b0800144a0e70008e0801807002d8480060800071058c088032080640900142c80841b4d7400ea0801127047ae8800407f7400002083f5f900017c81da0b29695000008800a0808a23004734870408000b311786c800c0807a9300e4bc80644c6674009c08130eb0004a4805a08000b302c3a0805c096208000a2427b400020e0ad00078,
  0xea23800040801549000e708026024e8c002208002f98868c08038091335f000050814a0801aa70056a481740ef2dc039608006530a4858806408023a7009060801808040a304f2f0800e0803eb9000464809a0316e0001e78402c000c0805273008424802405922c00020800de50892408006051b0c002801c0bc00380c4034007e10646800760d54a4001802f73c004e021fc0003c080035b00cdc88084080480b001d408008080033728fc30801691766400a208017090365408044085f297000068809408000891a62b080080800acf006e80802a080013d842c54803c19bcd40028080003d175c14805a080446f0035708030043dd001261ab554004e08002e7007698805c0781f005b215f284000a08016af007d28802c080169305b2a0803c84959800224641e40024080132d002ab48018ba6d74003e080a98500aaf080340855ff90002b88066,
  0x80983b0006bc80c00803bad0207748012b4e080003452df28003e0801a510097ac80a86288ec0246284840000c4b9338004c080edfb0000f0802a080002f0534b481200800133806d6c800e0838ab50007608130080d01500060081fe0800373014d2482be17cd4800026717d4007808106c700554c800a081db3d001380800c08018a7004068802408000d3080010144e2610032080af5d00332c800a080095f00cfa88018080c1c3003e88804a061dd4007208007db0c3b0081c811aeb0011a04b80c004645e7f0003e09d84c006c0801105004cf4822e08006a104e50080d20800167080023900dd4500060239f0001c08004270331988024052ef0000206712400040800b89005b5c80060803aa9027b28807208000a703263481023eb170016a0a85b40132080025700b1f880460803cbf00288c8012080080f992868802a080041b39addc800e0825e800400800b2908836880420a7f85900000c800e,
  0x8003134aa0b880060801da5004c4c80100e7f5400a20800f1700670880149f5360000612895c01b0080d9f10032b483ba08004d5007100826a083d4b100047c8046170a600066080161900267c801e080b24900046880060814f5300012c80860800dcd215d80803c046d68000408f100000c0845c8f000078800e339dc4000425563c013827f90c005c2b85ec003c04518400101a9c04005408134ef000354800808003054b5b04807c11fe740044072bcc0010c6b64c003c0819955000b1c8036bc50c80012057684004433f0ec005e9ef460005c5f3fa80076052a34016e227be00480081ab6f0010e08044bec1d8003c08001c900cd60800408012c1008838800808014e301673880186690580118080014b0f25c8805a0800f25050d6c804e7e6078000c080001f08002cf0b58010072082f8cf0000fc80e601d9f00096,
  0x802f81020470821a0bdd2c01380da94c01403be3c40060082cd91000154802a03abe8002808204d90000a88074080115f044f80809c080316d03a7f88054080013d0800397051461002e08000c7a711bc80420800e8f03f840803ebc8744004e41e8580022082d197000144800e672d78001601e1a4005c080473501f3f4805208b8c0005a098ab2500000c80549ffc8400180802e9300078c800c1a2c2c002402d99c00301accac0066049458009808015292afae880700800b230327d8804208febc009008005ad00ae3c80e4080aa5d000c9c80b00805dfd006fec81ba080296901a47881e0083b8db00007882de085af0100002c801c36b814002a0f93f0004408138010002d8802ebdec04000207f8c8006c080108707e7f080480802a6d00d700807602958c00143b9bf4004208077c500a8288058572a18014008037010245388010082b40f0002288050,
  0x445fc008408012471a83dc800a087660004e08277c30007bc81b82ab944009a08000ef080015102142101080863733000210814c082a07300066880e8080012508005cb010db900440672a0001606c8940032080154119ec70802a08008f54ffbc4801e0800f670281c0802804527001080801ab11ba4a0803e081f10f0001048040080b31d001b0c80c602d7c8003e66d0f4002e080443b002580809008007610229e0804a1ce31c009c09d2d4008a08255a9000580801680049c02e4059c840058080010f00ff9c8122080101f1b8f0880b208000b5053d54802a087c72d00006080e6049f24019619ed38018c0800b5700711080560800185080025f090c7d000c08002950874ac803c04b65c002e08786f5000108804208002572b739480243ed99c0018080029300c0fc804a0f35f8001e087531300004c80782e123400ae080410b0036e0801208005db043a6c8022080374f00316880242ac33002c0,
  0x8f7ac80014080107b1b5da08054026308004c060ea0005403c91801140801f4900c990803c080019901afb8803c0807f630001e080260300c400ac2e99ec03ce0800be103f9a080ee080094d754dac81f43fece4001608047dd00081080384fa740005e080156b04da9c80300d4b2c000608003774b4758800e3077ec00166b5e30008c1535c801f80559b8005a08114c500012480e208000612305b0812804d300004808000c70a4530801c080e0f3000f78801e080048100a17c804e080063d1d3160805a080010f0392348006080040701dd6080b008001f300794080b4080239503446881e40800277012bd0801a4ae3f4003408003b9009a2c807e05794800681784f80048081267f001ca880300800ae5001eb881020a43e4023e085cced0000d8801e0800d0f6ccc3c8050a94c7400f6027970001c01fdb8000c0b9460002c79fb280006,
  0x802cad0776c8803c08002ab00730080f00801e8f015c20820216809c063c0820dc50000b4800262c120000c193678002e03c47400a80800dc705886c80323f8768007e051bcc00d00800a3d02d024801e03dda000200257e000100806fbf0029408032080413f00373c8012080065b01163880a2080042727c16c800c080150b01bb9c8016080049d0557708014323d280010080d2fd007a58800c02655000322b8b1400be2518b001f20800b1b01386c8138030fb403cc01d10c0330cb3f7c00140806c2900cea4801c3a0fa4000e08b439500005880844419a000300b924000300a5aa0004001ede0000e102614001e080071f004798809c0818ba100031080123355fc006cc35f8c001c8679e4002a080010f01e258800e5c0204002e02b2f0005a0800bf506ac5c800e08068ff00d280804c08273970007f880f0,
  0x80006b037c8080680800443029530807e0807087000d0c800a1177e000c2a8d36c0012030f6801aa080d84d0054148136918d9802180828ea90001a880241c0ac00004080481d0227e8801a01f2d40028080014b080019900ec050008080312d01127c800a1e8a90000c0ab1f801100af10800520802b690625a480e008021f5033bfc803c1bbc54009aa3bd38001a0872d910000d480be01b3a8000c3d68000062927dc40034080004f0c54548036031c38019e031af401c4080044902501c82760a863800540f3e500198080134f0e4da0806a083ebc000e01b4f000460867c8d00006c808c05a6ac006a0803fcd053928800c08039eb003a20800830e45000040365e800e48a8b80005c024848000605f63c000a080227f0010c88024080bc330016e0800e1579640040c8dc84000208194890004408024,
  0x8001b100b200800409c76800200803e11003ef8800a080026905d3cc800c25d934001e08002ef080051100b1f100240801c55000f4880d22074ec002a08181f90000f0801852aa6000120800b296693e4801e08000e3045180803208004c1004e6480280802063001c2c80140800d3f00485c803a08000df0ed210800c023ef8003208051df00041c814a08005930071e0804c0800277080055100754901e208000fb109fb482dc7435e4017e0477f0003289df7c001002466c001e100009501fd10805404d5680036080014b0233648054d72d4c0026080f58300156880be080c3e3008bec801e08003a90069f0801811e620007e046cbc003c0800c311c3284803c08184670003fc81520809a910008b0801e66a7a40022062550000c095ee630000188014049670001c22fc98008c08014d501d8c080786c51d000520800665355bcc8248080657d0066f4804004794c00306fb4cc001e,
  0x812a630002088258b77bb800c6080980b00265480100808d790001ec803c0800a7f06414c80500815b150007b4800408059f30037ec80180802683000e34804e080002b0a82a080843be8a8003c87b52000421b8cac0104080097112c28c80ae16cd78011809aed80042083d9a3000144809c0859a550002dc82fc0806a7b01108c80a036a5cc001803542400380805d5b020c3c801e08017330052888028080006d04c3f8802042a5b800160816685000204801402b36c02e08c2c5c009004488c002608000c5019118809408003d7013a408024080174101ff388038080032914e9e8807202a7ac001c08004a3051c6c81703d77140012cbf7f8005a80171c000c05eeac000a0800b891eaed881d615fc3402e20ed778003408009f57b2370801211403c00181e82ec004e08043e703d2c0802a087ce1300017481e8582e9c00181b122c0276,
  0x30e0bc00b8080073702d51c801a08010690012e8813e100015101b7f4800c080611b01552c803408006d30034d4801e08014b100ebb0803c026a180026080277f01895c800a09fb28001e281cac002a08000e31ab1888048080121f00c40880540800071d7a6f0806e080ceed0057d4804c08010a528d8bc8006403ad0004eb8c104000e8b6d0800e8080321d0259c881d4080bf6b000c008038195cb00040ad04f00030039f300078759cc0006208220df00112c8234036f6400fa08001cf0274e0813e02180400aa0800cb504f6f0802a1a09a4000a080024100730880922a152c004608001510a2d38802013fd0800ee02cd54000611eb90008008002c500b210802e0703a400aa020960010808004a908005d50041b1006a0813ccd001fec82a2a28fa800b2080cfef00111c80a43184b4001c63b22c0030080006502a33c800e07c9b800d8,
  0x8000e908004ff01259100300800d4f1f7990804e08007b5839b54806602e05801aa08020ff00221c8072080aec5000c50808264715400b623ef40010e08d43fb00004c84b006114400460802ed3000798801808044170014e8802008024d9118d488066080010d3f86cc802e0800a75194d6080c0083dc870005a08014080015d0854f880400807183000228802608037490017a4800a1c0008000c0800281080035b02cb810018080469d013e3080780aaca0000c2bd658000c08019790ce2b0803c3a57980014ab8530006a0827f9500078c811c6e7d1c00243b2b7c00220802627000df8805a0800125080030501de75005a4dea7000aa0800d2d766dec8136054210005c08004fd2f61e880042a1d1000186a52a005a20858ff9000284815c9ffba4002456397400040251f4002a080036d0042c0800e0452b4000a080122b009750802a17a354006e084ea790000a0801808ec5510000708042,
  0x80332b055af4803c080296900225c803808017b324f5cc802808000470d2ec4802c03222400100520bc0048080f20f0004a48032080151f006f5880ba08a81f300004c80fa083bc7b0001b080427da26400140800581004f3c80780800af100eb6c80fa5e002001dc08e07d700002881984208980028b9fe6800d4080521f0015408064080002b080036d0d1cb900022c830c003a0800259663f00800c022668000208045490015bc819e0804f19001d68805201d1b4004e025f380048080023bd742b8808c08000e50800449010cc1009408013bb0928c8802c06fdc000c6100004f06e4ec829829d71403780800d13028fa4815c08000e59bfb2c80020801a87000bf8804e25be6c003419df7c002a0800305084d808014024f98001c0800e27003d2080240ab64800141e7db00136401fc4001e5f22a80018047d480038080a907001cb8800c33dc90001c080151100ff188074,
  0x55cb5c001208000c5080016133cd0100103268e0000608005ad35244c8026080045511b678801816682800780aa58800100819db9001968802abb80b40176080586f0005f8801c380df000120705e4005a146838003e08014990225bc8024080c0bb004e1c833410dd5405f4080091d24bde48026064028000a32fdfc0014035da400480800bfb00577480101e5f7c0038b68814002808007730025ec800e08018b3000f708022080b07d001e9c80ba0266e8000c5dfc00003208026d5016b3480180c3a0c005406d244003c080d1d50002cc801802f3fc000c08023c5022dec803608148e7000148804c3ecd0000680802b6d002cf0806608010a500143c80d208000c152ae4080f4080103913f0c8818c08124001700b70a0023a1d5a8c01b40800b99005e4480360800b6f144eb8800e03557c003005bfcc010608018a7011eb0802a,
  0x8006f702f9c88016080016708001cf019585003808006d30084948028249a1402fa178038002a080107b00123c804e08013ed001548802a880f8c002608052eb0164c8803a5cdce4000e14c848006008011a700cc888048d6046800241841f000347f3b1800665c9c1c0062080028d028c588246763a140160080152b00156c81ac181c24005803dbe4006202b7600060082d5bd00076080a80800841001b508066081b101000194805e03a2a8003608000bf08001f31e248500060812ccb0010b0800e2d1a0c0192081c8c50002b08042080038f90c7ac8154081707b0000b4800c8f7954000c02d7a4001e08163c90001f8802c19fba000707af940006c1e259801dc080b4b500049081e40800115d47a08813808000890605b8809e080079d0547c4800a66d36800380b6700f0000088096095016f00002c814e01a3d000ea0722ac005008000f108001a30bc4d5006c,
  0x4cc4fc000a05da3800120800dab00918c80aa0805e8b00e8308040080ab9d007a108170062a500064081b9dd000948827208008ef01dd5c813c205a0401d6dd37a00222080021d0779d4807002870400420800fe9001458807208040a300177c80260811509002788805808020b108cf58801e08083e700248480360800c250097b0804205e38c0002170cc8001206a754000c08008ad0100cc80668d256001660863e630001a481880809185006b1481d88a699c00120800463030270801a08002e7004fdc801001fee4001404c0c4002241985000900805803000750802404a20800500e26d8000455e4e0005c0a7129d000008800634fc9c00161bf57000b02ff410002ad0825c0012214448004802cc1800700864dc90001c8830e6b4db402022fe968003208004631b6614807e08008f5019298802e026a0c0002,
  0x8036ad000570809808042cb0260c0824c080060d005368801608004ff03375c806c0c506402ea0807d3f00193080ea0415e40046342c30005432560801a0082dbed00009881061ac46c002c0800035080024b0ebb5d0022080e003000ea0802011b160000408127a30001f8807e0803455042234801e08002230187e080200800511033ee0800a080026908003590185650044080038b0bb9cc803a262350007403edf8002e08000a708000bf01c855003e030a9000783946a00084080008b04feb885580b2cb8000608785d5000034804c03defc010e080629f0005e8801e08017a5003654801e3bd1b00078080426100090080300800ae7013020808c0800eb7045458802a89e4840046770b080026145abc005a080cf07003488808208009c70200048012093a8000505acb20000a08d8c4002a08005c90818288012100b6c00180ca8840032080001708000951292c10010081518d0001e08002,
  0x32ac3400a608006d9c95280803e08012c1004d4480b28e99e0009c0846e1700004880f8080045501f25880640c1d700272055f4c002203ded80002080589700424c82800222fc009e024808004252424c00340800883527754802a0802d49000e2880500800de71227e8805a080071f92182c8124080d2470032c480500cd17e700000480b20479b800a2080548f00068480181b03540032080615700085080a0077c10001a081888d001b64806a08001bb08002090246a900d415dd6001241e79f800368ea8d400ceb7527001f00801613030ed082660839f1f0003dc803c66f46c00220860101000048801408025cd0536c080101531e0007e08021b50053ac802a080033d0087308014581078004208000e545bdf4800452881c00209f3b3c004e0235c000284309b0008c0800355010438801e08016450010c480e280a798003808083dd0009b8807c,
  0x8016090039c080f80e6b90023e09210c006c0800d3f07aab480c83e6a1c00120801fa5000e38802a3c965c001008006c5700e248254b5b2bc015a080844f001428800c0831bf10000608006080012504a0ac802a0801df5004380805008001af09cd6080342708e8006c03e760003001bb40001e02757c006e086618500023880a005f1a800b6dd42bc001202aab800060858e97000224803c0800fd1085e3480220869c31000030816e1355f4044a08001a341df6081041ad5c800240800115080048b031fd1001e0eea9c0046069c7801568cafb400ae08002e308003e500c001000809016710000108012d3d77c001e3b0330004032e2f00036155f94003208b76fd000040804c08007450546d8803245106c00060277b8001e2b2dac00340801f6700a9148008080018501fa2c81800656b400fa085f2cf0001508036139a1c002c,
  0x8005a703e968845601c30400de08005ab0041308046100004f07a34c80964d88a80048080003d080040f117dc90054049da000b0029000014a0802a4f013f7c809c080058f13abdc8028087210d0001a480120807c49000840801808008e10a59f080140806863001868801608003590f20dc802c080c96b000344804608024cb0210188050080b4f7000f38804608002a501cb6c801eb3ceb0001e114bc400740801db7002d34802e03c870005a08000d308001c9031d1d004801e18c001e01af70005a080095500548484340802eb7000bbc824602c1c801cc08005575da1108002030ea4006008006a303293c80465912a00018bbd010000c08082450056588030019ea800266aa66c001e080cf9d000f508018086665f000200809008008f501f1e0802e2893a40042080000d080025113b00100140df3b8001c0886e0000c080031d0124f880140800fd300136080c61c9624006608104ad0031888124,
  0x8004eb003028804e0801fb5003a1c8024081dfa5000b44800c080b14100233c8028080fa51001d4c806206ba98002e04f23c000e05f590008408289cd0001b8801897589800824d2e3c00a80800815042a8c800608021f50046f8800202cbdc001e0800a9f01b7d8801e0806227003fd4805a0211880168080038b04c888823401f670000a084310500006c8008028454006021ef14008e080007108000d302f2b100f80800c6d1249c0807e31c15c0130080953900054c812e0800cf702dde880280262c800800844b2500003880421445cc00b20824eef000090803c0e089800380801b65000aa8803408000a703fc0081920803dcf0149f48048080021d080024103b42500a40802aeb00055c80641a5a64011407338c006004b474005c980aa4002406ad2c000c335c5c00480801669027e148006098f200024080031d01eb488054104890009c0392980060,
  0x803139000ca4802a080194913cd20801008001eb06414080620811bf10004b480460442b000980855e3b00014080a808005db0bf57083e208016d3051d148038201de40046542730003808f17090000408022082b90f0004a4802a0800e1700ac08805a080011511d0b4801232ab70005a22818c003e080ae6100136080760b670c000e08097d30026188088513558001ecd2f0c0002080ad5d0002f880760801fa501851c800208086630006b880163ee6a4004e0b0c70000e084196300013480300800a81566f2c804202ce1000240804483002bd8800408014710771c0809806e230021a6abfb400a237ad48001438e730000c03e6d80012081d7cb0000dc8012080094301321080060806949000e84806408087cb000264801e8e0e0000740db7b8000a5760fc002a04809002040b794803ba0800b6f9c95ac801abae30000100995a00014,
  0x200000b144dbc800243b3c80010080058f48a458809808006a109c9c8814e080f21d00017481620804eaf01fa5881920800b89054e3481080802d3b0111b4821c9ac6d400421da58800d2080125301b954804499ef5c00247bf8840058096923d00000c8026256a48002ad3ea7c0006080045d007e2880cc046f700012650a7c00461c7dc000140980a8007208055390234d4804e0829d0700009881321255c401ba0800d7909dbc081d0083baf70001608088080e9170002d08026114124000404db14000804a0ec00040800a8b00246c8038080183b021994800c327e240016082d5a70005108018080159b0282c0802008069290002808016272154001a0800b5d00286083b20804f910005048182080bee7008458803a06bc7c002c35fe64006408026ad07d0ac801a0800b6f13037080360801349066d6c80e80804dcf0020048074d3d27c00042346cc0008,
  0xd865d001b2070ff40058080003b08000b51a853d001e0e12a0004e080006108002570276b5001e0561a800bc080ea3500011080220800355004a1c801e080f9b9004b3080060801583008064800e080406102658880be0816933001764801a5541980358080009d04d98880c20eb2ac00165e34b80156080213501b8f480320816ae3000688800a64e3b4002008002f500e2c4805a0e4400000a080775f00504c802608001370133a08082080077900c804800808017c9207a24805e08000a308000df322a71003808361310000a0804608031a904158c827032b1f400380e1dfc00705ddc2c01340800da3007abc80b40800acf086b64823401f12c004e080074f001f1080de081fe850001648082080b27b000390807408001bb0696b8800c0800209080035b007191001c0801a8916d5c8806e035584001208007d3094258810e0804fff0004fc801001fe54004e0800083026a00805a17c88c002025c0e4006a0827e99000438801e,
  0x2b8e80004b292f0002408002590065888024080008b04e7808078083386b000330804408079d9000908801c2fb110005008003fb167470800a2dc42c000e2e00000004080099bc62dd8800e08209290009dc802e1f1280002a4d7e3400e408006a300708c830207a020003c1df1e8001808004cf1a39a884fe082860f0000dc801e080aa6b000280804e0802e9d011b9c809a0bf610001439a98800c4080015b4bbd00800e12530c00a0041e8c0024021d8c00240814b870002f480060dc668003e080079f18dd0c8028083a48700006c802a14dd98001808007cd03dc388024086c700056c2f4d400660805bd500b5d8803407c350003c08014e721dff880060800f95002e2c80084ff214004c08c8ec001abd8990009a337f8c019a080217d01319880d608038e300072c801406af9400220b2fb000aa083e3bf0002fc8076,
  0x2e302c000e,
]

theorem S0 : RSFrame.seg 52999712000000 52999712997790 0x410514510110554554045514555544514515514515514555545510514544515514505545504555555154555554555554115515554555554555555555555555555555555555555555555555555555554555555555555555555555554555554555514555555554515555555555555554555555554555555555515555555555555555555555555515555555555555555554555555555555555515555515555554555555555555555555555555554555554555515555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555554555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999711991808 0x0 D0 7597 = true := by decide +kernel

theorem F : RSFrame.finOK 52999712000000 52999713000000 52999712997790 0x410514510110554554045514555544514515514515514555545510514544515514505545504555555154555554555554115515554555554555555555555555555555555555555555555555555555554555555555555555555555554555554555514555555554515555555555555554555555554555555555515555555555555555555555555515555555555555555554555555555555555515555515555554555555555555555555555555554555554555515555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555554555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999712 * 1000000 ≤ n → n < 52999713 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999712000000 52999711991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999712 <= b) (hhi : b < 52999713) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999712 52999713 RSData.cov b hb hlo hhi
