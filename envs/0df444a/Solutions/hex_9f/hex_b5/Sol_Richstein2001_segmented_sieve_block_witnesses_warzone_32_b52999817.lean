-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999817
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:18.866656+00:00
-- url     : https://prove2.me/submissions/24b292cc-a20e-41b8-8a5b-f70dd2678950

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999817. Every even n in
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
  0x80004f08000e9033cc1002a0803209097254802a36ac38000642462c002008047b100097c801c08013370b1ef4805a4d8aa0001405c4b80036080010d080064901df0d007c080002f06cb6480180adcac00b60821775000ad8802403025000221cd574000e07cf90000a054b4c005a3aa80800140d23a000780805a17010910804c089e98003008023e3000d6880b038fdc801cc080f0cb001bc08098080009503cd7081a80810e8b0015c083e408018b9000ca8802008002c508002e3009ba9001c08001d30700808030adb860000261dadc003608006fb00845080c60e99ec0070086bf5f0000cc804e892ab80074047440001001c320003808003058efdf080165fd1d40014080460300aa6c80309eeb34001808107fb0001848018080b91b0015ec8028a03ddc0038096ce8f00001c80220231a8000c08000a308001990267010084301ba800840801a03001a10963c,
  0x8001cd080031d040711002410b73800620ce2cb9000004802e0d8ee8010a05be8c000408134ff003474803208010250011d8802e080001f08001252a498d003208bb43500002880660801159047d34800607e43000283f4b00005a1d939400fe07f61000f60802d61067b4481300801f4904053c800c080b0e900098480ae08000fb0800607020f7100060a6c8c00a894c59c008c73045404c00d4c9401a43794f4001805b614001abda7f000161b7bb4002c3245d4000a0649f80006cdbb94002c590744004208004bd00acd0801808089450005c080f68fc104000a0801b05001a40800e0805c4b009e448046080139d0098e8802631d35c001e09310fb000010801c0800b650018d881380802395001ea8803214c21c0082922e0000500801b4108d3e08030080015d0800167034d01025c08aeb11000018801a01bd6400e498be2c04b003c19c0016,
  0x269d0005a080082994a37c81a4080045d005244801e08013570b542880504be8a80012662404000a4124a0001a081387f0000f480280f20c4000608016af05f550800808201bf0000808006080050900d54c809607419800541be6600064080009d080020b1082e9004831990801881089580010088e645000108800608207d1001344802c08008dd003a94805a0800283027a0080221267d40008ad4634006c0805ebb0015c48042080038b01aa50804008003010bba108018617160006e08012cd03119c8010081736b000c2480ce080022d00c928859a03c4f402f28c157000500800e7500e5f0801c08003730988c88018080087105bf0880080800fd1101ba880640803b9b00579080a204320c0006044340000808005e70080b0806a042c3c001e080084108f5e08074080614b0003e88012080349d000bec80360802e03001058802a066f8c0010044cdc00140803c8500125c805e,
  0x80018517eb0c8012080028713d160800608d4b3d00002480e4454cec01ac1dfd94008208007511bf3f080020804531000f2c802e08001150800137255391005a6c9edc00480800e5700380480080bfe507000004803608001a308002090c34d1002401e538024456f340005a7b9fcc002008241cf0001cc809a0c985800062758bc001ec19e9000505c19d0001808011c5001a00801c0800bdd03b298803e0803c710207d481122dab7802720278d4008808022db05fd0c8044080cd57002924800a3adf5800f608000b509d3bc807e48e1300068080069d004a208006021dcc00220801273009b108068020240000408b19bf0000a88038080be8b002488805202664c0068080377502767480722bae7001f80800bc30b6500837c032ec80206445b940034080eaf50023ac800e08004191a3a6880540e21900010080081500999080600806ae1003e108024262de8003c,
  0x800ab5028c3c802a082be0004608b1dfd00003c80960801e4f03bad8801e080568900029482ba0800529379f188118080585d01ea38824008045c7007158801208062e901137c802008017bf04634c80122dcec0000a818244002608023530051e0803008114c5000880802a08012d10c90a4815405cbd40050080205f0012ac8052078540001e08020e30d6404800201ff000018080055d6ad4b08034a0bb5800680801bd10864b880f6080504500035c80540be3c4017a0800cbb0cb7d0800a056094000c08005c904d8a48006082478100016880900800683436e48802608034bb000a0481e0096f07900002c8462080fdf3000e18802e1adb64003c08007e1006e6480305626d4003e08036050051b8802a0db5e40046080013d080036d05dee9004e08008830147e480723fd6980030080574d002ad88006080058f0033e4803c080946d01148480020810b61001bd080642423b800260852e7f0000d4806a0ebb480042,
  0x80e08f000648801e6cb61c0030080028701418480080800557095524801608000b36cc8a0804408000d308002c506ba590072080040783cc548072022fd00060b20f90000a08003370065dc802408bb19500003c81b016d64c004e0b8218018009b3805000018819e0802b2703d04480422a02b80024080069d5e3530800c080a49b00037881e00805803003a08836c080004708000b50630010002080030107e2fc805a08007b5004808800c0e6630000a0ce2440002404078001e080eec9000dcc807208010210d13488016082129500012c80320819b0d0000c8805408a95eb000040801221a3e4001c036f2400180800cf10b8fbc807408030d7001e64805a08001c900d1d8805408002dd01555082800800ad91cca1080ec9c26d80082777d7400020800cc70029b0801209204e500001480160802755071dc08012025cec0008082c4230000d480de08001df0800419031011000a081d9ab00012c80120b14c8002c080d1d50069408006,
  0x801dc501a52c800c0801669130854802a031f5000260800977251fcc802425cd24000c08075d9001054803608000ef08003cb02e409003621b1940052080151f27a038801e0800e5900c15c804408059f500407c80188549bc004e0800b93006158801c080003d08000fb1349a1013a0800df33ea7b4807e1dad9000dcd5c13800321ff33c00040ae414001408030ef02fd1c80c00737b400c6080432700059883720cb9d4023a08387010001c080100811d0d0010e080c608008230043a480ea080052710cbc0803090b820000c70bcd8000c0952b0006c02ad68000c080060d0075c0800e0800fd11ad0a480660328480034c10ef000140803ebf014ba8804e09b0a0f000014800a2a58c800c80808c1d002c38807008427bd000138803008005952f28a8802a085182f00008480080899c8900006480540a13e4003a04a148009e08000c10164a4801c080462703b3ac812e3cd5980040,
  0x80094d01b4a481101aa6dc079608036af004cc8801408005f3cf7660801c3b32f8004e0800a8b0022748026080153700a840801851adf0001204103c00040812e41000984803609829800361e0a2c012e09fdf0004c17d6a800121b8db4000608b3437000048800e1f2bcc002a080088300278880300a2d5d300000880042e8930003808003010800859004c6101066a235400c802821c000a08000c108000df06aef10180a9d910024001a6d0000e082674900020c806008010f3019ba480480c9ed8500000480520801d9515ee2081ca0327f400d8082db35000124812c08035410007cc80408f772c003039240c0002138a600100143ee000240800f672cc6e880386b3b180028080015b0cbc28803008007c9249318801a0808a410007fc808a081f73f0002f0803c08007610088d8800c09bce002200801e2f007560825e25fa6402c40801d5d007fec8030,
  0x1a0d34000c08000bfb53a248012080560b0048e0801608006f7209964806808df5b300003480060beac800820800f5303c30c801444a76400d040b4a4001a0815967000f088060087d3f9000118801e0800101019a14800409249c00140b1244004c084c2400aa080028100f14080300801247025de080049c0ca8002008006070027f880d008005f3171d9881920801a2300207c81b203a3700598080118301dc40808608047c303135480040800cf7008b8c8038080c541000ee4805403bd34000a0361800060066cc0001e0809c6700642c807808003cb0070d480300816af900153c801e0800fbb003a688002080351703013480460800313012348804456e360003c360e68000608228bb00065c8016080161505c2b0801e09872400320800167d28570814e02e4040008b083fc000a0802f75010dd0802401c698001428f420002869f81000742b7d88006a,
  0xce5b08001808037f7000728801801be38000c061490001c0800647002538802a0802a9d06389480bc936e9c004c08001010b1bc4810475a7b4004c08001070233ac82660800c8900b2b880a80801f0d09c178802e0802fdb000ef4806815a454000a095091300001880f606ca1400140800923069574800408025e10e67b48038080ff7f0031ac804008005bf02643c81f40800c7300430c826824f03c0048080440b0022ec8002175240001008ba8b900006080ae080242900327c807403329c00360a75f0003c133fd8001c0800acf00474080441e21280090b54ab800460807f31000bac80de0a9170002c08012d1002638801808099ad003ab8800c10b3b0001808000e92a0b808048277bd003d63c437401380862df100002483f00801ca5017cac8008080c99d0001548016346d2800500800a6f0279c8803c074060000c08014e32a96288028080001f08006650b35f9000e,
  0x80582b002934803c020fdc008c0801a351adfa48130048804004808014d5002c4c800e0809feb0005b080b4030898003c9eab30001c03aa5800b0080079d13c77880480803b53003ea88208080086926ab88801e080013701647c80020239c800280800257012768802654ad4400220411a8002620bae402260800a615b01a080320816e2b000b14801e02a7000010059520005c2aae68004e0806ddb0117348192614798032e080037708005e7006e4d0054089fac002a123810000233bedc00d00804ab10015cc80660846d87000060806c1541b8000c0af4d00062be2184003608016af04ce8080220800b8903750c80c0080093500ea9c802c04378c00603479fc002208001c91f99e0800608061cd0004748032129df000cc080051b037e08816e0806dc30004c48012941b580004122c70007808051df00cae082761644240026,
  0x8003a90467348006a32e58004e08018ad02ed0481520800409198bd88036cfbefc006a1997b800302bb2580050080177b000ea880700800e1d0b998881620801a0500825c80d804644c00ae059658000e1e598c00464428f00216030e04012208000c10800295073b81019c080510b000318800e11caac005401bab400660553d80022080f72d00273c80747c47bc0202a8688800182b6818000208002cf0174dc808a08009d93d2dc0807801e3b0002408011c30aa728800a0800139016cd480505272e400220800ceb0395108038080036d014b6080160800a21c4d574809849b2ec010c080b03f0017ac80da08002c50364a8809a080229d00617481927c00e0025408104ad003d18805e159fcc005408033ad00063c802abb8b40000e080016fc0a54c80309e8474004e08000df010bf880a02b3e78000e0c82c9900000480124fc8b8008e,
  0x80ecad0001148012049818001808000c70800653013cc90008080060d01fc7880160816ecd0016d4800608000950187e08012080eb3900488480540801aab0015fc800c081f9d9000804806275921805e25a1f64006008002f9017af4800a08006c5121e60805401f0c80006080d03d00018c801208b0b09000048803e0940c4700003480640890d510000248006080028700a578800e078ea40010080064118f3e480440801d23015ca4806407cd7c00669a39e0000c03571800ba07e534001808007dbb368a48050045944000a1cc2f001ca09e1afb000014819e0b1a6000b8080132d020a908038196280057608008db01c42c80e2080021d041bb0801a087319b000094805a08069e5006c2880364d12ec000a0800f074321688006084d71900009c8012da4528001420b8500058080913d00d3e08008099a14300001080100801597014250801e080015d033d2c80300808fb9012294804e465ac80012,
  0x8022bd059de480800801c27000e2c8096941b88011a12bd1c01f2080013735e7c0802208724bd0000cc80142ead640048080037300ac54800458c68c0060080af4f006fe4807e080343707cb00800e08078ad005df4805818b4e40084087cfc00240800137080021d02d99d006814b024002e0a85e80014080058106a27080225909f400146dc12400220806a37001da0800603702c002c094539700002c8144081e7b5000904813c08068bd0002f4806e0802c1702f6e0811a6890fc02da080019100a668813808000b5022f08809e266024004e0800065133c90800a08035b70019ec800c0807af50007bc802a0801a11001c508060080175d1f0410807a090f6af00001481567e163000ba48dea4009a08cd5670000188060080038f017568802a080001d08000e50921e500480395dc006e08011ab003448800634d98400240802635092024804608000b308001191121b9000e28ca5c0064bbade40054,
  0xf40b000180800611008fa0801208007bb03f63c808a080184d000e8881d6024284004e08032f3011560802e01edec0008bfb304002e08000e37558f8800c9931800090080fe95000ea080080950c1f000010826a0800137063e84810279ca78008205754c001e08011a7066e28800e05e94c0046095d2b5000030802a1d9d3c002401ded4006815b5fc003a0800167038d908012080065301a0f4808408249d300015c80785874fc02a80809e6f0065b4804c0800139645d7480540b55fc002608041bd000578812c06a72000340cbf28005c08005cb0a79c0800a4f9e9c008608001f300ac608084277a6804d80802291005f2880806efc68001608086d7000bf48008080bc77001b4c800641db200018080387d021830806a080189d006d4480060800833001d10800c08009fd007938805c9d9e40009a104544001a0801e0b0056c88042893b040028,
  0xa1b4a8001cc14a00009691a1b4002a0800ce3003780800617b0740036080121d0186a8808008244d50000f8828008002bd009e2881aa08004bd016f5c81400b7c4c001608007d302a6488036715a9400180816f130007a4800ecceb90004c08014e3108a98802c0a64e0000a0bd6cc00380832f2f000614802e0800f0d107280829c0d6e5800d810842800de054754009048572c00180800737170344807c7f101c000c03345c0056080017f0a7210801e08015b505ae24807025bc5400601c2a2c000c0801297034a1c800e08004bd514040801c086778006208f32d1000064806408004a91b00e4806e446ce0008e91b71400800f9f4c03f00800e870025f48060080017507250c831e085da8004e04658c000a2967d8001202091c0038086041300010c80040801633001254804808001df72207c800c05d8c40012,
  0x800a57762abc83022bfe88005a08011c500113c802a2a47e0006a080766f019e9c80325dccf8002a06590c006a08001fd0c090080202b64c00016080c6130033fc801e6acc98006c080075501ab80807a080820900658c801008001b102784c80020800af1001d3880b4617b00007c3c4548008c02d67000d6080102500ef9483023d714004aa020644001608069c500054080066d2dec00668487d80042083394001407249400160821385000a508044048bc800060246140022069648001a08066c500a18c8058131b14000808001b725411c8022080001d08001bb5ee001001402d35800060801a05000cbc8018022b7c00b83552fc00060ab06000b4080035501af5880240805f57014af0800e080070901049c804009852c00788d242400064712580026080b633003964800c0800e4b004a0c800a53b6e00014,
  0x8005272909b080280801459245d0080020de56c001e5864c0000408009f5071b9881fe0b76fc00600800dc90113dc8030080067f0052d4802a081f90700007880260800859001cf4800608011d10025f080060803f3b007d1480960808f6900101880ae02cf8c001e1371e002881d341001f006ca5000505218d00028080130d334440805a080017f08004a30177e5000206948800220800a750d7cc4806ebebb980060051f680070173a4800985659880120080b4bf0007888120080004f08000c703b8a9005e0800acf00815480560800115016c10802808004cd064aa0803e080243d000a2480280846b290002f480a808086a7004d1c803e08040a9000928809408000110f3a2080ae3e53ec0060082f15500021c80722b76a0001408001f3438f6880becc9abc029008016ed2894d4801c080025708669480020812ec500032080366df8a400fa0800137011040815e08002d707c3dc80c467c53c0048,
  0x8168c006c08003df08f62c80be080005935256080de3000003836a6c8152086c8ff0001c0800408008c327cb28800854d0a8008401df200042085899100016c8010080065502559c803c086f99d00017480180800727038dfc8024080078d009bf4810e07acd001b2089dc400c00806f0d00067c804009597c003008008dd03e7fc80620802231000a78807208003fb00ce4480b8080009d08000e911ec2d011c0801ae3007f5480e808000ef1d699480aa0802ee703b28880d6080178d0cad348216080038f008220800c08003a902fa18809c080008b303270800809370000340809589005988800808001fd0334e880540801381013ae080100a8b400038abae700024080048b04afd880180436580024dd1fd000ca0803fdd058ac4811a01aa7802a208008715aee9c80520800083080013d01da61003c03c348000e0c076110000048042080a41d0002f8801e0819033001cfc800c04457c02c87e585c000608007b5016d288044,
  0x203a90001e21dd9400381a94f400ae0b1b38001008005810067c880240217800030d406a000141f29c8002a0c941dd000004803aa04610003808002696a97c08010082b29d000420801808075b900381080c20803173004634802a55f58800f010154801f23e307400ee0800b2d16c21880c87c29c801de3167c4034a0725d8000a095484003208068d700fe60804009ba600104080eb6f003a8880580800a85002e388014080150b1ae6c0801608001253f5d3c801e1c54c8001206cdd400241b0e4c001ecb4ed000140801607002de8801e0905ae100004c80660800de73b7e008004080010d1034288054080017f62181082660f5fec0028080008908003a902c3350014051e2c00120800de5006ce8809008023d5003148806440fe0000ae73479c00861523c800ba080046901141c81d801a4b400365096e8010a,
  0xad5a00256080692f014514802a79a3a000740a80a17000008807c08025f9054180806c08001911bb9588014080062b003e80800c7cade8006a3836340006086168d000048805007b788000a0800607012b1c80140805c330051bc800a5c6358004e057834006c09d04400fe4262c8003024ba9800ee08081590023dc813a080453100794882706822c8027c0800407068de0806008018b9028be0805e08004c7005b44810a080016157bcf0803008002a1028990806a081bd310003b48054d1205c00420800d8b0063f0804a0802ba904787c801610a4f0004e080756b00aefc801e0800c617c8408800e0802627000754800c08010510184cc804c040c2c0018024da4004208112a5000258814adb081c00aa08007f70476308066121e1400106ac0a4019e7c3e4801f20800aed00b96480a402518c033ad2b298008025c6a8003602b5940046,
  0x80b9cb0019c880540800a7b00b61080c608002f50095ac80420800851009b40801a0451ac004c0af44c00129e8cb000020337fc001208000b503a2388036151084008415029c0036080052f0122d8809c0366b001f002f850012c8439d800c20800859384f7480360808d7900a7c88096032d64004c0801e4d031a7c800819e154002a0801d21013dc080ba2b3e6402280804ccd000854820ec87ea0003810d870000a08011fb044cac805008002810083e48040084baa90000fc80660fd2f0003202d064000412117c0024080098900ec7c800808002870077a4804008035dd004a04808a08062fb002148803c0800241a572608062435c2c00ba0801a0307e2a881da2adf940064080428500bcf4802a08002950353b8808a0801169000e04801e4b358800a245063c0048080189b016f2c80062100180006081b10100011480bc0800bb7abec3c81c2,
  0x290a0001e04de8c0012080025f0682808078081a5930001b0801208004cd16cb3c800e0c2db0008812ffc00030080e20016808034910307b0800e084a70b0000c480c00800f0b09fc4c801e08003b33ba0f8806408012b500b3d080540802f290390d880480800c5b276ac880a80800c25006b88807e08006d301c70484e00812a870011dc807a05df080010083ed47000258802685fdfc00540804997010a0c801c402c84006808001b14f20c4c0420804c0701565880de080975b008e248024581bcc0090080187d0012dc801608000c1023e088086080b2630001fc801e0802669000700802813b270019a080010d010d0c802e08315eb00006080060800301028bcc801208003470054f0805008009a3006830802832b800000e0806cfd015a6c803c86a76400107c19f4005c08002cf0081c4801608001a5b2f758807e080122b0036fc8006081280b000420851c08047e102fef881680800257006a0880142c0e30001c,
  0x1b671c002414b5f4000aa5859800620800d3f0d4fd48156080565f015568800c0297b0006c24e2a80054445450000a089f34004208000ad01c278803608011ef0b505c80060802f05004ce08018080076d005970806c15172800240824ed500009084640595e802a00801d5d122fd8803008074ab00332880882f57e8003c080031d0523e080200204e0004608076f10003848054080259d09422480501ae5ac0046080135d0045c0801e2a555c00380ff8840064080017f00d2b4801875bf04001801c074005c110774005829202c001e3b57e8002a958ddc001e080050b044b38800e1fb5b400060805d1301b17080040800853008088806c04c530000c1eff18004208000e301953c802a030e400014058508002e15df14005609a3c150000108024479f7800b42a63e00016d41864002a,
  0x800c5b2cd010805a080147502181480460800265006990803c9d1f5800020d70140096028898000a19f5b400300830cfb00054c8066322008002601b1c4001e3117e0007808515e300013082f41699a800040803085001c80802a08000c508004b101ea15001e0800eb9024f90802669cd8400520800d8d2e1d0081040521480004b8a6d0027220b0ac028c08034d300207c80201d5964004c02e89c00180805f9500f3e480240800713034cec801e080170f17815880080311380022894aec01040ba134001e1dec700178c04da000861fa56c000ab2a4c000b627de1c0004084fb31000174802c1dcecc000608042b50050988052080008b0e3db480020811933003c4086642fcf28003e080028702347480360806e290162d0804c0291a8008408002a10097508024344aa8002408000a309522080ba08217c002c,
  0x80094f00bbb4801c05af6c0012080009d080036d0220b10090080018d0f9bd0808c0800287005b4883be4f7124007421dba40022487e90000c08005c904462881040866577000170803008012cd00c970801c2b2528001e080013d1d2be48078080075500e40c801208004a9017298808408006bb01a040804a08001d3080046900ae0500d60800095080033b025201001408010c100af58801607cb3c0078080107900af14803e080e2d3001640801c080035b08005510077890026080fe7b003cec802808004cf4bfcfc800e030e50003a080052913f68c801861712400240809c1100029480142de9d400340800b7b05963482a838e8dc002e080ae4f0008b8840a08034af037b74804208005f3005e90801605e4ac00080800b03408fc4812c08023ef008794800c080157d000b54800a08005cf0134708054080004312a0f8805419f680000688c434009605a0a80042d7c454002a08023d5000b708074035cf8002e087d0fb000174800e,
  0x4ca1000920beab400040bb4c4002c0809bf90001ac802a1bf328001c080044f38cb808042bd45b400c6080122b00261080120800d5500279c8212080be27000b68845a080244301ce3c80062a6048001866943800360a4bb3f00000c80780944d9100000c801a08008dd003e7880360800f311789cc801e08136250020008024083a5b30005188010426738002c08005fb02c140803608021af13b8b480043339b4001a10bd180028190e18001a08006c509b7748030080484700050c806c0800b2906269c802a08011d1000e68807e080581500178c806a0804c73003a38803008027e307aa788020080933d00aeb8812a080007f19248c827208009850104e0839c080163d006f3880e20800f43022f2c807a08003a9031e708028a073a000440799880084623bd0003c080023b05f758805a08381950000dc807008208850012cc804836ef1c001e0801f75088fc8803208084e300601480e408021c10325fc80c0,
  0x1f530c00180e709c0014082aa2d0000f48048061ccc00be08003b90089a0803c0805a77001bd8803c08022b7009f9080500801b4100c2f0800a0804c0f00615c80140801c73000ed4824008014d5029c5c817408000b301b334811e08021b500a3b08038086cf0d00004080a00ac20000d808004a331ffb080fe7e77ec022e081961b0013b8807e40967c00280c3f9c011c0d7fbc000608002570143d8802414a020002e30186c00020800d4f00b24080640801af3002e98801217703c0014329d4400162cfb80005a02364c002a080045d003438803008002a5270eb88012080bf4d001194803e0803d0d002fc8813605627400380803daf0008a4825e1160e0000a080e91700266484400a637c003aa6876800200800503022d48800c01bc8000586c5190001a9ecfa40034087366f00012c80301c160401b20f0130004c17a0780024,
  0x80014b03862c8030081a7e5000194804c100cbc005a0803e2904b66080721833cc005a08099cd006618806c08020e300087080860800125bcd92c801086d42c017c0800b4717ca64800a232f0801c401a41000100800ce30083108132080016108003ad035b15010a0b1d28022e0410a400640800a6100240c805a08009e3016d40807403f508002808038dd067698805a080543700ea6c801e0800101069f488012080e22b00282c8002080044f008d7080049f9bb800380835f03000178808808000710aca58801e0805fe7000b7c802c2c20340004080253d01abec805a033a98000c0801db3097680801808000e30820b080180800ddb187e6080360800095169884807ac42a400004080069d00a218803c022a4000a415504800d234a62c00a60d3818000203c8840034080135d00276c805a7d01d80012080083f8d63b4803c78d1c40086080794b000a40802408042550043a8803a,
  0x802627000cd08028080060d02aa8081d408015bb00b8088344026510004008000b50234f080140255c80042080821f0030a4805408011d700379c800608007cd048f50804208000479fe62480045a969c001e034b180060cf8f280002080d3c900211c80240246dc0376080bb4f002310802608021c70532c4804202ca2000780ee3d0005e331d4c001e0801a7d01855880025defb4000a080001f074fa0804465b3e80204485d7000f60814afb001c6c82b88c290400ea080b5990001a080101d5b00000c080044f019f08803c0802851000bd080de101784001e02c2c800180801b3702e8a8803c42a290001e080386502fcac801e080023b0800557011b39000c0804c670003c0803c08007eb037cf8800c08008ef08db108006046d940020199fc4008a0804bdd01c2d0802208044f9000dbc805c0d00c40022092dee50000308108080017b201000804e135894002c,
  0x83cd090001348606080017b080025f00d86901200a8ae5700000880181caca8000a03ae84005c08114df0002b48012352ad800a608000b508004fd0204b5009c082a70300005480442ce4d4001008016391a8b24800c1b60fc003cc214ec000c0800ae706294c801a08046c9001580802e0868a1700009c80120800b992e9b008024080030529da988018083c8410003a8802408001150516c0802c4fb778006c09c1d00094026268003c080dd53001b9080c80802a6b01c82081f68804dc037a0803c1f037f00804e082403d0000f480060803c6b02eaf8801803215800700801c27019cf8803607bd14008a85228800480807de90028f8804208005fb050e748012083eda3000630802451b958006e08002b3191e4c803a11b42800120800e17014ba4808c2b2f64000402ee9c00e408001b17ed35c80f009a0a400205e86940036080017b00d2e0800c081779d0006b880220807a59008e5c801a,
  0xd36f68002408020c304554080600800175507a808008080013700f8b0806a27f66c0042080033d32be78802008348250008a8808808299710000a880020800c6102c0748040057354004211f940000e0c0beed000004804c08002ef014f6480cc0857a5700015c80baca7100017c066b98000c08000e502d110800a5f9724004e04d1c00048080013d08002dd05a9f10032ae79c4006a18934800020808ab3005744802823e7040008080c473003f94803c084a6cf00004c807c02f4fc04561d35c80258114858002008003b92f6758806c080326b06b0b080d20807969008a4c806034a8cc001002370c00f0078b34001816d2ec002035ba9c00843ed7c400124fe2f0003a08760eb00009c803208005170191f880701c7a78003208001514cc87c802a1caa40008805ee90002a0800295266b8c800e09ba4000c6080083f193f648060,
  0x8003f594e6c0800c13b9a800aa040bec0052080031d15f8d08024082aea5000bb8801e080228702f10c804808013bb06ddac80087ff7ec000a0800e090f520880200228b80030080003d08000c74eb3a9003c0821da50000a0805a0801f0d00797c8016080074b16140080420806c31005a0c801a042988002e080151f043224803e02b4b0004208162d90002a480360800ceb001480807e07b72404b0080214f00a004800608046b10009c881320800745001ff480960800167ad1718807216cedc000a0347d00024045b2800961fe03c001e0800347008160800c08318eb000108803c18ac500006080070901f8cc8002080003b08000b50f8d4100660801b6501db5480e20800301015030803e080046900503c81ce08003f5035b18807808000c10a6948800c01ec10001c0256f800a8080004f02eab8801808022210488e880600800185c7d50880680aeea801a4080a9a3001600842408831f70000a880060800fd30015cc8012,
  0x80229107eefc809a01d73000f00804445000630802008010c10023f081080801b9d000ce0805e08006cd0221ac8042080684501296082720800305005bcc819e0800647d51a8080120dadbc004608196d500129080060800469042924800e084944d000248816852f658006c0801b3700500081ae9d3d34022e0b5488004a08a02c00ee08009891c7118800c0800b6fad2bc0800629ca3c003e2a0328000405d450003c0814863000e288050080042712f418801c08017232888a08006b9d834004a080148d0106c0803c15b4e800de0801835021404803008012df00a5ac808a080057703f908805202c12400aa073ea0003a08018eb24057c80025663f8007010d77800680801cc900bfa8813c0800025080024b254101027007cda0002a08000250ce9dc80180800b89014ff4804a0800ed1001378801e5e6a24039a021d68003008052eb000df880240801549003db08060080058f0051908078,
  0x803373007aa4808251edd802a60858609000084819202d76800245ca210005a3422f4001e807b40000e080062b289294800a0805fa10007b080080801c27000f80801e080303b00a4848042080ca25000440802e01b72c006002f724003208008c3220c40803008046270299608024080022d00699881c0080f6df0001c8843e2a0f3c00380801b310f286c801c07905c00082000005ac548480220842a85000360805008000710c52008042080028d0206d48064080028100882c800e08008291b7978800a099ccc000808016d90013b4801e2ce8c8004247b0ac00ac72e0ac0026600610019008061cd00153080a4081333d0001288124179160008a09075c0002080015b0d3af8800a085aa5b000054804a080074f004be080d208009890056b482c83102cc00f805159c006072fb74001008002770dd07c80081add7c000c08015cd00ec54800a081e053000d20800e,
  0x908afd000028812c8db2600666743dac01081267c4000c0c16cc004024180c001a084478007649581c0002025f180004080028301f98080180f1a70004e080066502754c805a021c0000540d69680056825334000c02926400ac080d1c3008eec802c048694006408048cd0006b480f6044d3000120282fc0032260b48002808105f10001988024080008b13b810810882bf0000080810271000190802206bc04003c0433d400140d875400820832845000798810e0802ec306603c81d60802b6f00d04080b80804c0700057080ec080364f04ffe8800429097000140803e87017918800a06b43c003608041f303c5e8800608016f7005814803c026d24001470adac007808002c500bbcc803607034000241e1e88003608116fb000b5c8060218cbc00780b8d5c013c08000c7a32204817c,
  0x80045d02f44080520804fd900096c805a1734d80116080020b016634801c081fc990006e4801e08046010022f8810a08146c500038c802408032f903bf24802a082ffd10002c8802406407000183166600010915600000c08000bf080fe8806608001a51444748080080128f00553c801208000d3ae0de8801808000c502e958802e08e614003c08026d500510c80ce4199c80058080154107114881b608012cd002b5c86c00815335002064807208002810938b88006080016f00c1a480149f86140040b291c4004208007373640e0801408066470029f8801603a8cc00a401d9bc0018081c38d00054480060a63417000008804e0443240016280000383c500c026180374002e08008c302dd08800e19365400060806d0f006670801608000133d1ea4802001d15c003008003590a4b3c804e01cc88005e080013902f6f48006042c0000325780fc002a08004d5a7c8a8806c080a0b50001f080fc,
  0x713f400540805a7f0005f480320a8448004c08025430009608152027c1400c40c2184001a85de00001c08003d70b5728802408008ef052c808080080064102048080660c90dbf00000480c60802acd0073a8813208003a10d9414807008108c1000a1480c0030c54003804bbe40028b9a36c00140800a7f03ced4808808002a18ac87c80360803923014d008066050154024e1288d8021c080074b004e2082a6142cb4001861ab4c00be080016f02d5e88008080d40f0005788004b085f0001e045a5c004208000470b42d0800c0804f910026b8802008011050050d8800a081fddb0000fc801405b54c005e26c340001a3c632c00280806449003edc8030107e1400600800943001a4c8054081e51500054c80b60ded48006a175e6c062408004e1036f0c8026080152b017020801e0800dff035c1480161d4678006c080011527f7e0801815a0500038,
  0x8010f1545b10801e5f85bc001e0803eef01c8e8806408054f70019b08116260a8c00de08002a55c1ad88006077ca4001804396c00580800a8b0cd32c80128b44a80012080008b01fcec801a0c1dc000f408004270a55b8820c2857c00012080d48900350c80f408077a7013c148006080ba7d007a588036080006702c37c801806e6dc000c08004ff00729c804e080015d08004cd00adb900480801a030c64f880140800c0b338ce083409ac620003e08011d7001ad480300bd3ac00160800d870120d880680aec38000a080266901af64800c07ef54006e08000c108003cb02134100c6080085900da44800608006071a3c98802208000d3042e3480c00816eaf002814808a3feb50011018a9700012080de610063f48042083a44100009881a20800c9100ff9c800601c0080032577aa400d2080994900085081a44971580004038760001408e09ab00006880dc08005d510cc8080da080027709e5ac8064,
  0x98caeb00000c801a573c0802b007ada8014c08002c59a0150805e087b3dd000084802465b5e400e60bf18000400801613006300806ea3d9ec002409aaa75000014804802f2dc00281931ac008c04370c00760ca788010e080271906705c802a08053150004c881ca149024005408016ed0052dc80280800805144744804a0e75c8005232f3ac00021249c0002401c9e802f80810349000d0882bea9fefc008a080138b010ae88032083213700004c807008006470199ec800e051db8001e080013308005b300d5a5001e491620001008001cd0708008080c78b0000c00800ab500e380800c0801c8b0c4e6880280812fe9000d68807e080427d0012cc80200803d850026d480280809fc70002948002054b9800340872a000ce057f44000a080002b080017b0a8571004a083fff5000254804e08006f7018d4080a60804d8d003c2482662cff7801d40e21800018,
  0x8000173c8fe8c0260bb3cc002286353800a2080643900026480181db9bc002004da440018089dbc0024023b7c0036080269f00671080ba0eeafc01200890dc900002c816208020b1065138801e0808a6d000c2c80a203ec98001e09bf5c000408009e36e5a04800c0802263000b7c8090080b9f90007ec800603a89000900800685859d10803c08153490001088014356890000406a1b80054080247f0078c0809806d0d00288400000273c180c1680c6c7001ce21973c00580830e2d0007ec800c084d87b0000fc80120805b3d01b438801e08001251adf6c8038080642700a97c80281328dc009c08002d7082ac4813414d044004204e8c8009a02edac00620802e7f000b908016139a64001201be40000c1040e8001e08044bf000ad48030080cb1700074480187bd584004e0800449023f4080063f80c4007a03aac00022,
  0x806371004510801c18dfc800480800419049ea8802a06594c00120801733004dd0808408037c900aff88032579904000610ecb800604b34d80046080131900207c802644254001ae2e044c0098021d34032a080120d01cf60841e080045d183e348078080003d699354807a08066c5017d408012085594001e08108730006a0801605355c002a080e575005ee08008085570006408006df0034f8803008c08ab0000188048080004318e7788036096d24f00000c802c095f25f00001c801e08003470a9ac8803613f4240006090b09d00002080600800b57008360806a050064002a0da0b8001408002b36a6190801c080b791001ab880840800c5b049230838604118c0028560c0400420800049080009709f3310026080025903f964800a0801c3302df3085a60a5094b00000c8026083c79100008880580802cff0030488018080076103cb8880262151440010088e0f1000054800e080067900af70801c,
  0x28044002602d580001c0802d3b0127c8814a06dd1c0596081888d0000c8806c08001b71336f0805408030fb001c5880300809e8f001b088016081609f000414801208006c5010f68807808001c10800517009d09001e0804a5d00db9c801e021390006802cb6000d0252180006e08005770ba40c808208083ff0004e080320807c49002c848028608ebc0006056b200092708d64001c082c83d0009cc80c80992fc00460c42d800209f5318000a0802e370008dc807403e33c00343e64cc000c08d342100002480080844bed00011c8070019ee400080807d8d000d04808e0599d000080800095080069d0312810120059ec001180a1e5005c02087900024b72d38002875bb0800321b74ec005e0800c2f72a6f8802086fe88006a08001e70277a4801e08001b1059718802008007cf002b5880582ec63800ae75dc2c005044a0c40006,
  0x8023dd003bb882663548fc010c0a45ec00ae789c7800e406eb80017408051a3025b7880922db9b400700822e6500011482640801d9500e76c80181685c4000203e1e8001802a3b80030026998000c02a4f000060800bb900dbec80120813d1d0001c0802a17ff0c0058080106900105c801a1f392800122babcc005814c904003e080198124cb188010080215f01078880a4a8f8f0002808001c101398081280803277001d5082820801433006dc481660801bf700cae080d8682d70004e080214f00a59c807e08016e1038028802004dbe800ae0802fab0060ec803608079d500bf3081da10e3f4001e08c7e0000c04601800281414f8003008042f10092e8806c0802383002580802c08003fb0060e8805a084478f00013c804016881c002008007cd2bdf5480760d0a28002aababe400300800191018dd4801e7591380006,
  0x800265006ca4804e08004cd003a4880be0800e6b006e64800205d0c8003c0804d1b0009e0802e025584000e0805c75000ff880d00800139524bf8801e080172703672c8012cd16e8003e088b3f7000104801c08059450003cc807a0800455d4828080520800b990ecea4803806e86c00ae28b53000060802f8100286c8024080d0850001ac801c08004630049448048034d4c012c0809257001f7480ecb56e7c002a080a6ff0074b08028080658d00222081508fd78004940800fe91ecf58801e080035900d87c8028080034701ee4c80323f068800340800be9002a0080840a8bb800380800fa300b2e8806c089f53f0000d080f6080116900175480a808a0b550000a480160976d43000018803008b4e8f0000488038081b64700051880400811905000be8805a08a8dc003e08075f50001e8801e08000591661cc8028082b0db00006c80ce0801ff3006860804006b5e0004e087cc51000054801e0804d2f00538880020850dcd0000ec805e,
  0x808413004fc8814a0800623834dbc800816411c003008278b30001c4809603a568001e04177400342b931400620806295009550807207e9bc02741deb9c01040801bd900206c83240810003005a4480220212d00006094cd4d000024801472db7c0090081a07d000ff480348c46b4005090d0e400280800d2100666c802a0862837000090807a67e37400220285a8005409591000245fb218006808002515f06a882460800ec301c2c4804232ae38007208228c00760801f9900325880d805bc680048180b28000208c44e9000034800a08003711f64a080d20ee65c000c08003372d393c8006080b0e9000e88800c0800a8507cbc0802408005db002f88800c1c3860008c08a824d00002880163611340008080011508001a314675d00b4080055700f6f480040859d9d00005480060803b8901b5d08086080ba2500541c824a080005309c270853a08b975500002480a4,
  0x80001d1a58c0807e0785f4001e06a818007808010930028f880780804541000858802408002e73fba60800e080a56d001a24800401e77400de080059f407b80805c1cb4a800c0082a935000238801c080275302c3108060093a50000c124f08004a20791c00400417b4004a492e5000a275a0ac004083b62c020c3c1e74006407cb54003c08c37c013e08000596c793884c808008db00f858805008021fb004f1880880af848000c11af60003209e24c004208009a3924fe880040800d1f40ebd0801404d5b8004e0801c8b005adc801e080162500a550804e01d51c00220800f5b272eb08074080a6cd00030880060800e17001ba4805404e08c0010031af400440803cc700070c80b40811a2500032c803c080568d000afc808408008414c7a44800408019a3001164807408667070000a48006080016700cd2880120801d8914a164803408002ef6d6e24802a,
  0x8006fb0078cc805027ae7c0010092f05500000c802a4804e0002a1793c4000208007f70eccd880580842d850000488222080402b021b34839805731c005a08000c708001c102dfb1007c025c9800080833c010000c88046080722f000b04800e31abc0001e1fe3bc002408005810ca2c4809a11f268005a0217bc00b0679ae4005e2cac48005a0840ec100017480321f1060001214b3fc00ba0877089000068800a0809fe5000c24800c0800071040fec806801a26c01147c018c008e0800125089208802006a86804d4a61c60001208005d5011c4480c4a782fc001a08000650244008070080002f08001d36cd92100020802bfd00bfbc802208139150011288006096ec0100000c8024080026901737c801208090c1001b608024080659300289880300807aa100100880a80809dc300142880cc01f29000080842ec90004c08016081cf9f00129c800613ada8006608003df7d89a4807e,
  0x80378d003e9880420cb6a40036080121f0da1b880f0080d177006638831c080025f024ff0815c0802b3d05a79880320401fc001202503000040800f472fd3a8809c1ffef000361484f401260801ee30b4048828212edb4001408447c0018027494005478bd7c002eb13108000e081473d002c4480100805eaf004c5c8068467fec002a0801051068a3881f60854ee100006c828a0a9b0800340293d0001a082b5910000dc806611d1d00046080009553cc7c801e080f0c500208880aa095678b000034800c02872400420804f8101c0e8819808000a708000e315e429000a39c60c0006ac3c680026083a321000094803a0fd458030e0a818400127910f8002834f2d8000e02960c007e0803cdd01022080e406e7380070081e52100007880f8080159b11eb68804c08032ad0006f080180498c001ee0801f0d001ea480fa08008712c3790801e,
  0x15c52c0124080167526d7d480a4080079d002504803a0800a9701c530854e080fd510008d4800c0802581001b14801e08007270f5ae080784d9410006a04b1ec001809ea9c001e6574500006293ea400360811e6f001578803c087c0000dac737ec0130080041b2ce704802c082d78d000094800ca8cb2c00540800043080007f1717fd00541ec68c0016063600005c08192a70005d881b402052000de086c7f30000b48002080024b0a90a08006080010708002650201c5003602ced8000608000f103f9ac812c1bcab4005208000bfcf7ce080500800aa9044c0080460800a6303887480a82ce61402e80801039005afc806008016d900152480240778d401a40803d85001c1481400c5d1ad000004806c0225a4007e0803d7901535080040804205008f88800813da08006c0800f7f008ec0800a100002f477474805408067cd01469480aa08000e5011750801c08000531cd478800808009eb087a188078,
  0x856e80042081ca0b00037c80d20800445010c4080966a966400040804165021024805c2a0c740066080279d072958802e0ef42400840801b8300f564809008000c508002ab0aa5bd001a080021d024d1080e852c080000c4195c800e0080fa6d0006e8801808004e10063f8802e422e2c01760801e49024730819802f800038e080185500111c806c08000c508002690392050006399000004208811c000c06c60c001e080074b0dc4b8806208017e903eb8480040800373015b0480602ab46c00480c98dc00062b2300008c183ed801d2080e14f00063c8006080037702bdb88020080473504d85880067aa244008e08000c50186f08054080fcfb000468806e08005990de574801002844c00ae080048b00bcd0800eb234440054092abc000a080044f00b148800cc32820001ea1d234000e1563e80024080017b03c7c080a808004430140b0807e1aa67c00f0,
  0x80006b033690801e03e0f4000608d7ba5000078809e08006b906e0a4801008007cd063dec800608008531ebb80800882eeb0006003c1d0001e080009506e9148028bfca3c0036080015d0c3468806e08ae7ff00007c8036080961f0009708076022e84009608004bd0574688068082e8950009f8805e05d15c001408024cd06a31c807e0802ddf0037d8804e080005307b1f48048d2728c005e62f7c0011cdb25e8006c080025700a4b0832e0e6b14009206b710004664a58c000e0fb48800240800aed56eb4080180872d910000b08004080282109a2d8801808029210010f8806c100001f096000803208214370002bc80540853640018d493b40084080025912247480a21a2258024606f8a4001c0812907002214801a7b3580009a08793570000cc8002080026500c8188018080b46500114880a00605e803ea185f4c0108080062f00fd8c80720800d3f3671708014,
  0x8028df001550801cdb3fa800720825aa500032480307bb964001e16bf7802b42444f00006080a729000b548076080040730466880600b848800360802d65008934813265e458025e080017fb83e5481a405bc5c026c08071db000424800c0800409080042700a785000c0800c9d012dc48090080d4e10005bc802205f6e8001208001f70b97e48030039a2c003214bdf0005a081966f000c2c802808021590fd44c801405dd1c005a08004eb354cd08018083d5df0003e080487194b0001c1c615800620800cb909275c80120800a31001fd08054083e42f0000b88024080026512ba40804c080127d01d2088024080004f10cf2080620803cf7034e14802808005db032b5c80240800a570018cc808608041ab000b08800602516c0018954244004608001cf00f570859a080291100c414821c0cf114009e08000a702fc388018c3074800601f8358002a028a9c001208006d921142080b8,
  0x20134002817343c0020084cd404727973b8049e0ebeb400620b91b800ae866464001008004810289ec800890c1f4004608029c3013e908066080edc5005dfc80080393c40004080013313ee0480744104140034080002b080041b06f41500020923080016080036d3809c4800e08047b10004308018117f80008a01a57c007006f5ac002408019310092948002080001dd82fc0803c08031db0272188022080138b00ed848062c82c40001c14f7a8003208076db00026c8052080281f03cd8080f802d37001b617fcfc01b01a3d4405320800b991b6de080300804ecd006c0080140834b310001e8801e7adcdc001e08005c9008aa080162392a4007a1f1b40002e0800bdd002fac8002083dc4b0000a08046ac9a7c000e03461800220f08dc000c08012c1001d4c803c08079d50008ac800e033de8002e08008ef037dac803e,
  0x8002658928e4810e08018350029b8800e89866c0006357a00001202509c00220800a57290b98803008000bf02afa8806e080595d01543c8018081ab2d000d6c804008012cd00eab480066ea06000360cc0cc001801dc3401404fd62c002408006fd05bf94805a0806283000e68800608001390efc6c80be0800851016e0082ca039504003e3fc2300534328cd8004808003371362c880b408024fb008b3080040801c550be5d8802a08033250007bc801e080006d0c0558800c080303b0007208008080059900eab0803c08000d3042ec8801207b2bc00220821b7500009080327c6eac003408000430800053253525006008107f900102c808005af0400460800115162018802c08005e7135280801211b5ac0052064b4800020801b3b05e2d4800a67aee00060080083301ffe080144723b8000a1028f4001208036d1001080803208000a3080010f01d74d004606fa500042033c240128,
  0x227640000608024cb0030fc803e0836755000158800a0809b4500c09c801208003a9004b0080d403048800a021d99800303c5898000e139d8c01200986e400fc05441c00820800397b3c160807e158fc4001801f164009c7ba14c001408192bb00017c80ea079c0001500800e35028d2080fa0802bf905391c817c0808b57000f64818608002930d41e881980801693184c18801608002f52aea54801e15603000123655d40018080044f0e8a34803e180500007803bf300004a01f880054080055d03f1208048033150000607b96c001e68e458000c08c53e3000030801e19d04c0056084886b000038800a4b0c24001e080160704e91880140800b8d00269085108326d0016655d6ac00c8043f24000a080005908000f10301810084136f38000e080f9fd000fc4802e108300011608002bd016a24803a080060703dc20810e,
  0x8c9524001c033f6c00360800359008cb880261504dc007c08001b7080026b016345027c080108727a4ac80200604fc002e0805a4d000a208068080a463000fb0800601fcf40034080033508003f501da9d002c08001d30192d4807c08034010108fc80ba0d366800f6083981100012c84bc0800595478f4480069188e800140800b2900ce00801801d2f0000c08004b100d8e8800a04433400080ddaec000a381d80008094b380003c0bc2780018080223903273880946a2e7000380801f6704e040805a07c7ec00220801a050024a8811408000651d02208150080384104e180802c0233c8001e08006a3005b9c809608104210001c0800a1f93bc000e08011ab0d36f080c628e2cc009408092b9004134818201df480010cf64f8003c080088332fdc0800e080b9d100ada48036041e58007e1bc2ec018a081663f00028882960b86dc003c08009ad0266248022,
  0x3b97f800360892b40064d19664023c0800cf11718548024080b93900042480040f4644001e080531d01cfb0801a0800c0700c224800cb8a65c0030d1868401da08006a304af5080e4080101f156868811e085b8cb00018c82e4080794b00b21c800408414bb00005480602ea10c0032451be800040fd770000616961400cc08030370542dc8050257e9400a633030001b007026000261e94c4009cabb0740012ac31480114080002b8aebf08052535aac003c081af650000b480662f93b801b8857158006401ba500014045148003c080096b008510810e73a7ec02aa0800617003ba0804e08011a105811c8024639e64000208081df003c2880120800a9303c43c8006426db800760803b590257dc83442cb98400166cd8d8001208407cb000264803c08003d1009b348036080044306c960805c0803605002cc88006,
  0xc5f98005a5576240030080567100fba48012a3ae70002809b4c000320836a40052391908008612c43c0094080811d004404804e0815d2b0003488294024cc0017a0e271c000e1e11f0000a52c56c001408847400060f0e08008e08000530928ec808c251d04001201b2500036080e53f001ebc8030080538f00152c802ac2f1700006a66e4c007c087bac00200815c1f0016348006838f6002821649a4016603d95000bc0814791000128807c033660000808c69b5000050801645a2fc0008080166d00305c80123285500004080511100058880bc032690001c0800337015cd884ca01da14000a0803a3106ae90801a08013bb01f34c801c0800bfb02ed1c802a080010103def080141581c80046080013702934c812c08004e101a52c802c9309bc002e7d9010008a08003fb05d63c80aa,
  0x80c4610054588010080c8570017b88014046f400010080009d080038f05f2e1001227c2640050085b23100004c809c1caabc009a08007e1047730809e082e52f00024480a2712070007e0803a1300532c81c60f9918003810af380070080867d001158806c0800107080024b03f54100608ad500010808004a900d4708218062540001803eb9000100803f9103489080b0080c0190004108022030bac001a030638019c080be8d0028208120080013900ea6080ae907e0c007407795c0034080d2c70004d4806e0824fe30008f8800c097a8000360704fc003408001b7080035f04d88d003c0800fad41049c80800800443399c8c8016b5c098004402ab80004c08040a9006df8803cb1801000680484a000060800aed4cedb4804e0c3b380250080a3310003d882e80805a2f00028880020fc3640046080004308004c709ba79001e2c60dc0044080474d00032c801008047bf001fbc8026,
  0x5b1d5c0006080bd8b000500807c080380500073884100824b1d0005688028080042d00aa888044080340106f190801c08003970216d880140d5bb0004e08089f50070c480960a25ddb000008804603c60c000257384800ee3ccffc000608008e1036f3080ea039e4c00200a9f2400640803b9f0005dc806608a344100004880020e320c03c60875007000028801601a8d4000c50c58c0044080003d1833ec8048647564000a080098f235278800e024ddc00280807bb30009b4800cbe251c004e0802ba501e0a880146fd180002a020b34001c0800c779ba00c811a6cbc4003b010d7a00184080094d450ac88030238818001408007d310e4108040088a2210000908014083952f000358807205a7cc00e2080025f012d80801e0a8120300000c836e141698000a080013d08006bb01937500200801f1b0118fc800a0ed000006c36adb80026080025700a474802a,
  0x800871060054804e0a7178001e117bf4001e080011b080015b0120f1001e0800e9b0bb2b480060802b550254e88054080f88100018081680800949005670801a071a14009622c79000282d660000600800b03029f408008311890000c8bcc48001808021b300a5888030079e58001c0800ceb0075308320293dd0023a080e449000104801809155c01f80bc798d000004807808000c705066c800408033ad052cbc80140848f4300019480340807f4300678c80060803be30271c8800e087090300002c8040184794009008100010005f4800c3a7f4c0050083b13d0000a480100818017000744802c08004cf006a6c80820939a8006808332ef000058806608013ff01384480220801bd9003d3880a80b6fe80020084ddc50000b8800a6be32c0078080006d14f09480300300e4012e080089b30bf7882f2043434002a0801613071430801e08001910484a4806801fa240006080082305d5488036,
  0x800083102480802008016d3062ec0801201a6bc0058080004f08003130eca2500780837e40002080089f00cc88806c04c96000901c658000520812515000e94843808abda30000548132080021d08004eb00e449000218f47c00ba08e68a9000010806408009a90b473880240801d89000a8080062ebe7c007a53c180001c0800251064398804aa84b4400580814b0f0000e48038186944001826574400340800b9b0026c48060ac0ddc00de08496bd000180800623963400020914887000050802a0904b4004e080016f08001cd075081007003ae60003808000fb1e4490809601d7c403720810a8f000820803013a8400048d1d850000a0801d9f0e14748066029070001a03a1d4006008060530128148022320c88005c09f6a0009a080cd5100039c812c0eb6ec014008016c30d74f481d4432c64003a080028700c378800846b4a8001608001f3103bb4803c,
  0xc87e8003a09d7c4001862dc9c019809b107900000c804802331c008008089d100304c8028080201d00465c8008228f9400cc027c640022080130d05503880aa081e3350000c48048080470f00233c800a08016c300186081e80802f0b0015d081543ca638004805d31802ba0dbf5c009008008831a6aa4807e08249710004488006080125f0067dc803024987400280b30dc003c0d03ec00600a0e6c009c095da9900000c80c67382d000b632dfbc002408001f704f9ac8136080035f080038f022fb1001808003f502c340801402b5680022084d2c000e272e4800be08057a1001c2c827e08002d70206c081de0803463003eac80ba3cbaf00374080289f08da58803613b34c006a24b298005408009c70206408012080241700099c805c523264001e0802e01012f58800632f0440052080260b010ab88026234304000608013bb006e208010,
  0x807ebb00769c82fe14b7a002f4cc95280078080c6590003788024020d00000c08002e718f138802017a12800720809fc700235c801808013073e19c48012080092b3ce510805e055ddc001a079b80004e080e8e10002ec802a0800a6f0019f0802a080147503448c8034080006705cc94802608000ad015c5881360801dc500dc2c8012239ad8000c080023b0304e080500800c891d14408006080075705e5dc809c8a9c64025e0512c0034c0804ce1002d48806c0803a2b002250804216bec4000c080033500bf7c8008352094001610000f1010f688014080055712ad908048086fd8b0001c0801e04958c002e025ed801e20433dc000c07d7ec000a080077300ed78806e02b274001c0802e3f0015cc8002082538d00016080282107b00062b6f65c008412001c00a80801e2b00268483900806ddb000254800608091f100a538808808003c702bed8804408042730053f0803c,
  0xcded4003c08003e500686c80120807ca300a8d080ac13d0e8004208263ff00012c802608010a50013588024422a800012211504001c0232bc00122f9d0000ec080076d0029d88024080009508001a5043121003c304aa8022ed6cfb40078083e03300010c80be08039bf0007e0811c5c7b08004e08001eb033bbc80c603c44000040805cbd000a38801e080668901c97480b442b67c008c08296110008ec804608048ef0079b0801e0806fbf011ab4807e08016eb003e88804ad7df0402940810ad70006c48102080008b08000ad342e49003a4910dc005c0800e950162ec800a080bc03007878801e083d5790000b4804803d56c021008e46a700003c80140803037006d24800a080013908001cd05f73100140d31a80084097c7a700002080943705780144080033592d57080ae0800859020334800208001990601d0805a098886f00001480180649f400281d9ab4000e02c3000010085fe00062,
  0xe9cb4008a080041b0147888010039b8800bc0842b650000b080068092b4007c049a4c000c5a150c01d626166800dc080050307965081981da9000470080025100aea080400263a00012080560f014604800c08001cd04c9d4802605a208001e08d2e6300008c808208016d3011aa8803e082f29d0000ac804802880400ae08005cf03b35080160810e8b002094801208014e3031860809c0801fe1004f0880540a164000320d5b8400161842f000180c408000260460e4008a08000b51e0aa0813608000e91d4da48234b7e22c00080800bdd03e5ac8058083d0eb0001a480c20801f97000928805aa2d7ec006a04038000140800481ba77c8801c08090b900036080386e65d000060dcc9400ac080007f0382bc804208001cd31bee881dc08027770018d080060836d4f0003ac80b202a060000607101c0038090d3630000148096080062b06c9f88036,
  0x556a54027a09ad7000c8080002f08003052f02c100040801183008ce8801a082dc1f0001c4806c0801ab102e33c80165d438002d8080419300509082e6080e0b9001aac800ec6e0d8006602d53c003003158c00040806f1700129c808a13cfe00008a238f0003c05eaf8001808082d50055b880300ede6800a0080028108ed28801e0e27ac000e7a46500010040650001208013f9012c6c80142bd32c0022080a6df00c5408038037d30001001f35000b4080dab300019880c2080017b12035c8054083fc8300028480280a6044019838223c001808006410056348360082282900084c81a008020ff0012f48010080274d0b74bc80086f6eb400f60e20300012080047f00e05c81e610826000404aade000624d26640076166bf0005c4d55f8008e09ed43900000c80483892ec000608000a70210c0802c0264980006,
  0xc36140004080163302ff7c80c20801e4f086fc0806602b2d400a608196b70009d8800208003b301297c801e6207f8002408001bbaa8e20801e08010254ef2a48048080a1b70001f4800401f4f4005408a0e400240ed9fc01081e38c400e608023ef0ed10080ca7aaa4403e6083d57d0000e080060800eb100199c80540817cb70000a4803408007ed04ceb480020461800016080431f000c0c807e0e5c6800080800859537998805e08017c900204c80200803ae5001dcc80769d7220005c053768002e025b840014045ed401900854e6f00003c81c40801cb7001da4808204bd08002614fbf4002a0801f850c2a58802e0b41d4011a55651800c20417f4001e08058f90007e8802408000f103b9c0801c1ccba800c0083f6a700007880183e1d38000e08047c0018080028310d2c48012271ca8003c0801297003a708018185840007e,
  0x800409003f948006b058e000180801df9005ed080900849e9b0000b0807006c9f0018c080048b05b428800e080011b1e55f48090080ecc3000734807e08010030040a0800608039230026fc803c080011911bdcc800480894400268f2bc8002e05ad8c007e0908d3300003080a406789800461645d40344143ce4020e0800fbb1c630880aa48f9f400180b4274002851cfe40074080032b08003f5015195000a08005d11822988054080004908000df06d44100bc0241d80016043e6c00060257100018283620006e0895b6f00001c805408000b5863bc4804208005cfc660f881f814a418005e08036070014f4805a0823e270000d88030080340105683880300968d4900001880200803b39000e38802a022414010043d3dc002405a8c4005608002690073f0821a02d7a4013816496400140edbd40048081a75b0005ec805a081f9010002608016068afc0014,
  0x803d6f004248801eb81394002c92fffc0034409b24008a08004a909b9e880600c3e5800140ddd400004081208b000468800e080125301f64c807e082f1f10001a0800626b1bc003608149a700335880480800fa10113c88022026f9400680793e4002a08001a308001cf055911001208004fd05336c81fe0803e0900061081b00805f3300037085a4216228003c08223af000ed080ae12bfdc000c080004714c88c800c0a761c006602782800266ad5cc000cd7f0cc004602a07800067413b400cc5e9a6400140813297004304800a080353b067f38804e080e74001a1abf780028080139f07b378801a042314002e42aab80014080010d097270803a49329c001a037588000a080044315177c8038081a22d001d7480ca0801bf7099630808c01e60805080800a13155ec880b4080030102ac608048080fad9003f30804808000d308c700804a,
  0x8003df5868a88086062eac00b2247ab800fc08016f90308708042080690b0013ec8014607cdc00488f39d40006081f2ef00014880280800529016de8807a09e982f0000148108080035f1fe3c480cc08039b300076485d408126530006cc805c0800125034694808e03f960001285a7fc000827e2b4001e08028070063b080160847d190004a480780801349037d4c8008080337901d95c8012b4b26000280805f11001e30800c08029d500aa2880021ca46400e4080157f00152c8034080095f003abc8014080ae9d00089c806c1bb854005e3213180012093b815000024803c08003f112bba48008b24314000c080706300af948016784d8800120803f8b04b5f4804809e274003653b57800180261780422080170f00373c8250081b893001f748200083ec9300010c80280814e670022a48054080174101017c80140e80dc000a0801d6301c5908024080125f0122e880540373800024,
  0x5750c001008000b508000e907641d002a08001390800241014d19000203149c00180349dc007e29e748022e08013d50136e482a008107b700052c814e080563f00042080500278000022034e6c00140800397005d94807ed03ca80084081afc50005508130b917b0003208002c50572a4806408001af08002e70388d5003c08000df01233c8042141d380104403d0000ee33e694001e0802c090032e8800c1ceb7000020800d1f00babc806a080080525b0a8801808027770832688002053d8c003a08009a30104108078081abe10007e080200800aed03bd20800a0e9274009e049c70008e081cc7b00045c84ac064e4c0004269c040036080008908003b30c1789001a08002ab03fd4c8006081538004804c958000c0801ad5095f0080760800d0f88053c80b609573800d814afc801da08000e5043ff4800409b6a9900000c804208005510178088006039954003604e3c00024,
  0x801709031efc800e08001b7008ce0801c08253c70000a8810a08365950000c4806408011fb006bdc8176090bd97000020836608016db03105482b008001d334b3cc80120827113000270803202c15c008e5d0570000e0cb12c004e080019900d2f88042084523900004c801615e118000e0d89c4003a2092c8005c080b0e900b6608004b5d1d8000c22ce0000300806db10008a0801a0800c6109e54c80940809fc100534c8074d8696400480802a73001f7c800486d2940044dd9c8400a60800b650092d080560800d2d008f6c83100802cff07115482041a79b401500800d81016d64800808003f500d8348004080186704a6c480300800859001fa480bc037ef400600801a2f19ada4801008024df09a2cc8048080161b18e09480261be4500030459ad0009a080c2770090fc8038081f8410005bc809099b12c006c88f0f4014e08000a7b808d881021bbbbc0026080016700ee488036,
  0x8032b307af3880360803cbf00e3b4804e1ed160000413f0c8003c396ea000060800971106b0c800c8432640006080164f03b8b08072041f04001a080240b004c88807e1473d4011e0d4b2000b60c30e6b00000480fc08233b7000224801c08003e509dd048044bfd0740022080b3cb0002b88108082674f0008b8802408555430001208024080006d020f5880143b0c9000460aaa3c019a0803c4f0007d080e4037b5800160800dd501c32c802a08016ed03d278806c08014e70456f08350080d405000d3081240805cc3001ba8800808037ab00047880460acf92300000c802c06bf54002e6e44f80098080031d08004c100638900220803bad022be4804e08006d300e3b882b4080bd5900946081840273180002934dcc000a0c8d0000726839dc000c08000a70335f4801801c314000e0af83800c008084ef0002088040722cb8002cabec600004218808004e,
  0x3c3e08001c08017bf0b68b0800e047b9c002401d5b400360800b0300520080a801b170008a080093562048c80660800611003e3080340800e271db36880f208012cd0015d481d40449ec03ae08003d100ae8080241bce48000a081f2c100021c80360c454800600804c57000528803c080018d014280801408016f9003ae8803c080019108001bb0f5aa100525d8844001208012c1000e8880960800515002c4c800e3c5510002e1ce06c001e08029ab0d49b8805408008ad9faad0803c0802605009288805a0808f230003cc801a080d2e300023080b80801fb5008c40819a09c0dc002e080217300249080a2080090501013480a20e8f68004e0802fa5006ccc801a0952e8004808009ef0160a8804091af5800420800067023334801e08006c504c428804e080023900717c8020662164000405c58c001e2d7488001213c44c00260c131800d00801db7001ae880e008015f70120f88498,
  0xed34801b0080007f1b3ca8808414d900027e0801acf03963480b40812af900206c800c06e644004208001190800281013a0100040800a8b20d5b8801208030e500189c806e0801583015b08807c080008b6cd800800605bdc4004a01d02000d608005b30128c4802408044530070d4800e080154307e250801e8e469c003409a4340098057a4c007e207f8001f608003ad02144480e00807cf700881c810cc5118c001e08017b3292f8080b0080018d8829a0802e081948900135c80060801741010ba8803c0800089050dc08002080051700b09c803c08030d7001604803c0821965000f44826470760c0024530624001e080006d028a0081b6080055d05064480160800f7f00421880180b0718006c0290a000ba01cdc401dc08049e100034c833406a35c001a0e8dc80076a9b78c00fc05f064001808005115a51fc80ba088b30006c080af6d000f188068d8b9480030,
  0x8000650cf22881640800779015dc08006080031d005b048070080032b03a3ec8026038018000c76b950003a08000c104860c8066080115f0016b0808008021b3002d50801c08051970020b881f821283801b0033378001a080008b06e80c8004b5e59400ec0819b6b000104818a25b900008a778b2400387dd79c001e054ac00022072bac00f8080ebb700619480120ad8759000008801e468e8c0016080002f6ac980804e38b9d4007a080055d68d0d0803408026cb002f8881f28ce52400a409270400be0813633000420802607b29c0006080180704b2c880ae0855a5300004c818c0800bfb0023448262243bd0009c080025f01db08801a08003e5052db480180806d7f000b84800408039fb0178bc80380800a7b26033c800608001eb018b508012080013708002bd010ffd01f0099e3400560e0380000a08002870547a480020a66def0000088006c6772400460857bdd00033080b4,
  0x8024f70eb68880060960dc0016080314300060080441e089800540801039001fd080600800035110710805408467410004a8802e7cb21c000c0800653041f1c8044bf54140012035648027681f46c01500df9b4013c0800043080023304b5dd00e4717bac000e080193301efe0801c06286800780800c897b24d8801e08002c503816c80549f2a3c00ae08004270057d880ba0801d2302622c829a0800e5d01f7708026080006b0796648042080044922ca80803a0800d5500110480780e27dc00260804b0d0104f080120800557008b64801808081530004cc801e080019100bfc0801e0801da50017cc804e080763f00129881c6080402b002ff4805a0801e8f02a2288164080090701b7608028080823f0002d080c28b58fc01a208d949300004880200677f8009609ffd4003a08006f703c948800634d3f40024080036d3affec801a080008904ef20805808021a10b0070817c080363b000f5880ae08004811d440c806a,
  0x8032ed006a688044240e90002a0ab874001608000d30fc750804808000e502dfc0804a08004a900a10c80ba05de38000602ba0c003a080004708000ad1a47390162aa74bc05e203ab30000c18f1c8000e080035f013da4806c0601c4001c086e11900003c801404abb4000c2eed3c009c085d959000044801607fb48012008001c100d2a8805a08001f3010254806e0800c9d25b00880068a1d2400540827e590000a4803c12429400a6080531501a580802c8f96f80028082683300046880200803085005d988054080d7bd0001708088082eafb0001e08108085a4a900009082a60800dfd00237c834a01a29000603c52d0000c3daaf8004c081c83d00018080b4019f0800d8192438002c080014b0e063080a2080040f004b64813eb623f0001002e230001eb347440006393d980012027e6400740801faf00160480ba01db280018,
  0x8096d10062708068080867d004180803c08448800120960ac00c00c46e2d000004804608052e5025ae8801408024d701bb9081540804b59030948811624156400dc08048b903c45c811429ea7c002c080031d03b044821a080614b0002d080a46ccef8001c0873b490001508030080143b00ad70803e080e95f001a9c826a0bedc0000a05e7f4008679c96000180800eed3cabb08066080597500206c8028bd630c00660801bbf006fa8804425eb80000a0800c9d01395c808420463c0078080e78900063c8012080026508004ff00cf31002c033bc801080827ded0000e880f408000b302010082640804b43004ba882c608015f700efb480540800427012e84800a08022850148b080242e32780018080068301def8800c080002b08003d7257a61001e43bb4c0002080016739e66080c00801d6300292080100800c1107a5808026171e6c01000800449050b4480e4080b26300041480080841d050002bc801208067270247188070,
  0x82277b0001b0802a08008290389dc80180801505004584808a024078000882ea88002a081cc0d00013c800c0baa5210000048006886f300016020a84003808068110002248024080170f008c5c80ea08094e10002d880480805d17005078808e01c9d4016e0a86300014080328d0004b8807208029f300274480421097c0025e0ecfec02c2232080011018000133f116080282a56d000660269dc002c06217c000a3f84a800ba95265c00240800f4722994481c409841c0012086ae59000050802a0808b2100899c803408009892a6564808078f124000a08001610a74608038080042d0104b080be0804135018ce4800ed4598800ee0801a2f005b2c806801c84400780800751b02064804646c59001080800251621a2081b03e1c00006208021dd036fbc80600903fa900001c8042086028300002880400f1a88001a10000bf17bf4c8058c0719400a2,
  0x3e15e4003a080033708004ff00f4c94060080e22b000ee8801a04ae54001262df20001208195ef001c8480b8080aca900159c8030092874900000c803e080af9f001e7080a0080038b820fb080064681ec000e08006f101116880240808acd00140080dc08006fb0ad3b883e6080d7d1000a1c80060586f0001e67748c000a0800cbb1acb20802c0804d5100644880040800bb700a7408042080401b000b34809606c810002a080017508001fd00bbbd006e025120003408001e70154088030081807d0008e8803eb907dc009608009a93f4bb0834608b3c150000b480140c59a40094080141b001c2c803c0800f6b04dbbc801e0802ac5002fa0801a08002e3259cf480960880b270000808006106b5c001e08006cd00386880340f501000b410d59801ec07dc700008086080003c3c18e8000c08002d7232130802803daa000421a2a3400e606d7900064080006108000a3347cb9004a08188a500010c8022,
  0x801b7300c5dc803e37d998009424cbd00014080078d004c8880280243a800806353080036087165300014c804c0801f67000b04801208005151f2ff081620802bcd00d9d480c0100001395f10c805608002e70722e083222b8084000c08127610001bc80f03b1024000808010f12cfb1c80280800aed013d7c80020cfec000128451440006ad32f000547ef4b800462528c400200800bb70077fc8054080675b0031fc8046080316d02ee1881281f9f18002e080083331d1fc819a080402b004b2880040801543005e8080c608001c10c98f48152bd9110005207014c00989ac4540072080276b000cb8801001e13800080c97d8001e449f0c046c0802975002bbc80680800eb701da1c8046971fb800180806b230005e88026036b3c0136080017f01f59080b4082ffe30000788008080b3ed000958801008011a7001398805474ffd0000e084c4950000448084,
  0x6f54401240d5264015e03133000be084de9700003c80806a6e4c002a261c40002208007db00d6a480620800f0b096d88806027a6580040026cb8001a08051490199ac81ba0805623000870801808001f304d9a0801460e6c8002e2e12ec00a4081d30b00039482bc03789c004410001f30142b48042080017500a4f0800a0a07ac01380800727078b0482604afabc005a0214e80066307ec4008e080025708005c90083d1003e5e34d4001c08895c001e08011ab001800800242df0c0096a432f0003a0634ec001a08000c1121e3880823e526c001a080473500f530806408586990000a8802c04b3b000be083ec2d0003b4805408052930011c4807e080204d007d10818008021fb01e510815e34c0940088080dd8700015c81b02f5cec00620d18c0001e030934001eb196980006913154008a9ddff8000a,
  0x827ae100018080380800eb10107f080120ccf7f30000048030611354017e084dd3d0000308174080003d09f468828802c2c8018c080da23000480801a6c48a4003c171f8c001208088cf012190802e084688b000054801a08062ad0007a0801e501bec003003cefc00120801993001360803c162da8000c11bd50001c0800139011148804a0e33e4004e0822c21000788807604ebc40036080ad5d0018f081d008006cd15679082d41577b8000c080205100a110803c080038f12cee880300800751002268802047d09800e45ac790010215a5a401ce51175000a6088584007208012bf1eb700806e3429dc006a3dd2b0000c02d438000e0484640010080a4f300c51c80aa08006bb002648800c64a4500006021dc4002a08482090000508064080b9f90047b88102080332f02049c818002bd64000608006f1014ef880200800241447de88102,
  0x8002d7056c0c8162087ac4d0000e88012088492b00002c801630c1380036080cc8b00789c803608054fd0021f0801246b84c0018085de450002c4802c080016100d1fc80284e0ccc00200457cc0030080458f00052c80b40800a6100419c8024b3548c0060027f74003a08014bd0051f0805a0805db9020154805a0614e800180803f3701180880380801fe10aa54881ce08402dd00017c81bc081970f00111480280ff0e4024e1fe178008a0800b9b04735c801c01a8ec003607b690000608003a901ae8c80969a9db800b60791cc011806c2340012081929d001ba8800c09d8c0002401bfd80020080011b080016f15f6f900760800125054714819a080144d059ed880f40800b5d046110800852d6e000180804f810010d0800a08078e50006248060081e43100083480020802f0b002048802a56b934004208058550033408046c1023c01a458c88400ae08374cf0004508108,
  0x801c550b819482360577e8001218ee54000a0ff150009608090170011ac80625cc4200078080f2f9000190803c08003a90848c880120804465002c5c804c58791c001e080010d035b808060080fe9f0003c08012021fb4000c09234c01f8651b9401280800407008fd481b002050c0222081800d00026080280977d000500804c57020fb0807021f3900050020b70007c08003fb02f9e880ea5028fc01222c60e0000408022f7006648801208000a3080045d074cad002a08002a10335a080140a98c43000008807008006851788a88014080d12f000710803008038d5022ed080067e514c000a1c3e30005a08092c50094bc8074080016f022cb4801001efb400aa8195200004b893c8002662aa9c00c008006410153bc8280026db400060800029080006527d801006c08023ad093348800608066010013bc824208004d5221d88805a51fbd4024a080d217000150816a,
  0x80368b02dc54807445b9e4001e080060d009d888012083b3e300025c81541a30f400b608008e1035e10805e6581ac004a08cec002144bcee80236080143b001b94803a080021d693cd8800601d604005008004eb02a5ec8058113484006c0cc20401202241cc01f8080023b031a648030048c9c002a080004303f36080080803059001c7080b408b4367000028803c0f66d00012092ce400240e4ff4001e028bc800540810d21001d208028564810001e0808fd5007494801869633c00021fd860001808004fd0c169080c00804ac300ff5080842a0d88002a080029508002b300ce75021a058860008a069bf400200800c91427eec813e6feff0005e04d5d40134081516300034c812a0801837001ab88296123014000c041f9c004008009050de324805a073f2000381aa7d0000608001d303d414800a08003711e8d90804e,
  0x100000baea2cc800809bf33d00001c805e080babf0046f880620801d7d14cbac80223b87400026703274004c0800cb5033e3480060800b2d00d9508006080015d022efc815208000df017fe08034063df8003e87cf8c00160801a1709ced0811c08ec713000068805a08005f3003284800a40fa70000c0805aa901de988080080010d0dd5d8800608085a300065c8046306ae0005403d098006608112b7001cd482e208005cf0b3748816408000a308002bd0854e1000a2f8c74023a086d60300004880560813ed3000104801e08001a5025990809a3a53fc004408058f900179c802a08011a1458ce080400ddee00032088b1f300001c800a024e580006080af4300519c809e2615e0001c0800665007878802a080021d0156fc803008000b3080030504176d001409afc4001c1da08400420802abb013ef082840ee348001e0800b6f0095a48036080332f0302e080524b753c001a080871f0002a8805408008ad0043a0809a,
  0x175f50001256cc940084080a2c5000a5c8014088140f00013c808a08000b3031648802803f88800b60809e6f0021948172088098d0000488036080017508001af00bdb5003214fd68003653be9400060825dc9000b80802e0278dc0032619c4000100871fe10001e0802a08000d301a04c80b605a3e0007c08002e31548d8802008001eb400ad88046336c24019216a898069612510c0006165cc0008c104b28004c080005925b39080261f518400102a4aac008050d8140142460f2000b4080036d518778800808493c900015880062c986c000c08000470996ec80180800e270031e48010080fb3f000ce4800801dbcc0006063c28001008000a78a14e8803c080293f0007808014835108003c080006b08002d706e321002208062650042e4801475769c008a080cea7000860802441e058043208016d327a42481b6080065b2e06a882b00428e8002a,
  0x5c828000a0529a400c60414180018222d68002a080045500507c8152080307d014950817a08382bd0003ac80780bbbd40046080014b0122a0801403cf2800042120d000181f320000f203f37c02100803c8900bc8c804002988c00a20819fc90000a8810a08c2bbb00008c802a0800d4f1a66f080b20498cc003c080025701dd6c802a08008a5001ce080060801459000cfc800cb85f9c003e080003b23210080d8c6739000880800239007a40801e08046c7008cc4805a093450001a080b119007c4c805408021af04b59c804e0260d8001c081c187001c2080541315f80062080340f0021c4803a3951c0000201b85c001c0838b730000b48144090acdd000024804e02aa2002f6080161900c45481303eba94028408005037f539480a2080a6e700048880160803bcb022e548002088ff9500003880100800133011e68802c080028100cc20801008026270fe1008018,
  0x8006f702e20c80120285180092a4642c01000801f3905d71480bc080637700464c805208000592e21388068081bf230006088012080233500bbc4817a34b4d000a202cf840028094e84d00000c80200f016c00280801a3f00fb348042660a0800122267f4001e189cd80024080000d080015d1f020100a80802dc502ae7081340806d0d012638809a0801f4901929c833c46dc3400120800ceb03fe58802a08017f500b4e4807a080011501277080241d9368004e080ab8900014c80240da6d400060800ae7062f98803a0800d13022e6c8024080035500d1ac8006080253100177080260807af5000bd48072080489b0412008454433c08000e5eea640006080050320c8d0800c0801ddb0027588046512784005c080187f0079dc801e0800d8d2efca88078084774100003880fa0800eb9002b8c80bc08011810254bc809c083ee370003c4829a0801837014510802e0800d3f17c9c48032080026900b81080160801e710299948026,
  0xaf5ac0042950950001e0802a4f01031c8088293b1401d608002879a701880a814e68800b89c5778003c0804ded002b8080420800a6370ca9480741e980c001005526c032409fad0d00000c805608055d900eb0080be03bc7c00800807b7700782c80cc1566640100080758b01b75c801850b53c003e08000710700c0803c0802f4b09e58880060800a31c18cd480b8080013da65b04806c15746400fc0812083000534802c1f492c005a572cb0004208000ef08004c700f94500c4080028d15bea4811c05fc1401ae0804e790030908012080db2300375c80aa0bfc180078080f791000ea8800c032cf0003c08164710016d8801021a09800181a99e800e40802c090117c080f60f4af4030e080b8cd0001b880160c1a64006e08000d32b5370801c08000c1052f088044252c100054080247d0080d8800c095621b00001080300202d000420801b3b00840481d8,
  0x80022302c62c8022a64610002a081bce300050480440800281028c4c801c08000c505dda48068903304000a081c14d0000d88086c3ed1400060e83c0019e085689d00016c8376068898031a082ad1f00055c8004080229d005bbc8006549e10001e080b38700384c8002080009d0e7310801e20209c00460808c890025f880084d562800a20c97ac00300264a401ba08017cb1503608096080089b138d8c800e086fb8700003880220808c5300cb6480360807e6700e208804e08000f108001910173f5008a09b1d8008602f8fc001e8d6470000a1c308c005c7a05240042030160006c0800dc7124d38813001ae08005c08e7f000d60801949000b1c800208000bf19834080cc0800653002548837e0a8f1c01960801f010033008044082229100008880d00800a5701a748803c08149cf003660806208144950006d4802208b1a45000018804e16e48c0018440bd4002c,
  0x800329016404800c0801df900651c802a0dd3b80006433adc000e0805d0500068080ea080003d383f54802e08001151311f0802c08006111888a88042080a46300023c800a99e82000140814d53000368804208009f700db4c800c02aee400280801a4d18f2ac801e085814b000090805c087d41d00008880400517f800140805fa1014150803c086da8900009880900c5b58003a080dee3000294803c024c0c00261fc5a0002808002833c95d0804a08013bb033b0c801e80e5400070342ae0001408036af00123880b4021df00210036a70007e66767c060a08003fd20da2080cc080df73002778801a8a7e5c0006080062b01ae788018ddbbc800760801ac9032934800c10785c004208239a50000f0800c071568000c0800df30245a080180800eb1002970801a080181d0ad74c800a0800c9135c7488042080021d0112ec8032119e000048080a53b001070806adc815c0104,
  0xc605401ac080410900046c811a0801f1b00d0d880220801c8d002e8c80020801edd02e36080040800c410089e88014081fd0002e0b5cd4002a0808e1500594081ce080065300579c820601be78001c0320a00014080015d7c95e8801843deb8000408028c10009008038399af000180800745551da0801008002870b2a408078132510010208061130046ec82a608000c7080068501680102fc0801b470070b8803628ed0c000c31135c001208024f7005ba080340802c870009d880a4057470007e080d397000514808e754698002a5154e4002408267ef000dd480bc080384700c1cc802808038ff000c3c80500a26bc007008002830174e4802008057b5008f24803c08002a52c8f0c802e0902a000ae840204003808003d1080042d008ac5000416b95400020803cf1001318801201d65c001c080d88f0007bc806608afd9b0000608024080016f05c1d8806008090730004c8805008009a900dda88772,
  0x83cf7900004482b8085c98900006482bc0382d4026008034010008e4807e080269b002498800a111c24001e1ad708001e080028108004a300ca150030087d7400060315c000380801e6d02ed90809008117df000890800a816c24005c02167400a207b4a000160808ba30003cc803607b7380042080099b00243c8038d64c3c00220800ed5003ab0802408003b9050d4880360808d850003b4806c08002f913e57c805a1ade100230080b70d0006d0802a08002930d1b0480244a56b400b807c2fc00440806ae10005cc80f00e4c3401a208013870016f880a4374e10032808007e17df220802408000c114c838801e79d25c0002227608001c04c020003817d2b000600805e0700c8f0805e6935f40056080fe9b000118802a0815af10015c4800604d5280082081a6050001ec828e08003350260b8816408001a33d3540804c08005510e8518803870a5a80022,
  0x9dbf57000018802408006fb51eeb0803008000a30800119016d1100680807a6500704080a80803b4500073080be35e38c01a607035800d20801733003a1c84ba379350003826b0a00022080b14d007eb480020867933000068800a08005657822a480c20816e2b0001c0800404eaf8000809b938000c0803145023db08010a9ae5000060aaebc0042080003506d1a0802608007c3005eb4805e0800c31061ed8801a511cb400360802e39003008807e0801bd90a8d948028080352d008d6c818067dab407f4805bd400049b63ac004e08000c1054f608066080263b04893c80200800185057c5c80222c0a30002a081543f00030c80ae08022ed0c6ea0800808034690008f080165d138c00141193b4001e08002570089c0800403d4e8000c08001df38f5e08018216030002c0800b8904bfe8805463f9d00012db1654000a33d7b80086083e76b0000a48024080051113964c8144,
  0x4a22000080814dc7001a90804e0806ca1014cb480280840fc00f608021fb0301f8803c08071f5005f40833c08000ef08002330193c9025808000710800097096a09005c0806b2301cea0806a084ef4000e082fd89000170807805570000241a2408003c125d40001208018c70018d480180807d7700029c803c0ad4c400280ae9e4000608019ed000c18800c21570000720800f2901a91c802c080018508001a50a5d05001602fc88008c08016ed2b2280805a080118300206c8154036bdc002c080a07900054481da085354b00012880960757e4053e05a8700048080002f04c260805c0808c3b0025d88030081df75000328801c08004253db210802608022030be004803415183c000c08006a301260c800208069df0022408004047178003c0801697019a408024081e9d7000b28800e05941c005e0801f4b0411608104080014b8ce7f880100891c390000d8802408001b1011790800e080038b006a6c801007cc8c001e,
  0x800049080016f331e9100180800bdd2d7200809208003fb0620d480181491d4001c08025e1028e3c804294ec90002408013c304dfe880181918f8000c080006104c4a08002195b5c000a0804679003828801e6fbd9c003008153910000b4802a107628002608415250000648064080007103f80480c008000e300fbac813e036498001e0804e35007ddc808008038d50016dc81420800dc93f54a885b2c1e48c006e09c95800103ecfe8001e080044300c05480a489e3cc0036080008b037d08804c080015d312ba080181edbf0004808020ab0013e0800e01ffb4001808001bb00a45c8016089aa53000018801a080d9910049fc80ee080016100cf188006c0234c0008083fe7d000044800c0eb904000a762b70002c0800653008768800c0807ba9001ae0803608004eb00c6ec8150080f0a30001f480228e443000560800dcd296774804008017cb007d34801a3a11500096080020b08006070078150052,
  0x8029ed0195488078080051b029238802c3f0c8000122f89c4004008003a9006bf4806c4506e4001e080be250010c8800c080023900bfd0802c0806f7d00564880ac1000017080004316da0101ce08018b90de114818c080112d003d8c82520803e650209e883080840ee90000888010b851f8005a0560ac000808028df0519c480120801c09000eb0800408010b100d3f8801a06cebc003a08002871e8be0802a080013913f344803008167b30016ec80c2100006b0377388042315a04002e080156700268880442ad2400012081ed400521787280092c61c1c0024080621700e51c801008007733d6ddc800c0803db5000e7c802608003d7024d88801269864400220800025080044f08cb21001208255eb0004ec803e080008908006b901c881007e1d51fc01bc22d7f4010e06d850056a153c7400d825f49c003608017b900b800802208000b5056ea4806c080ea2f002f1c800c0800f5b2ea514802605a2800028,
  0x803a5b000420803c5294e80002080085100314c806423931c00660800751008e508002080107b0b9f2c8012080077900cfc88136080023300adc48020080006710000c103086d000a08005cb01bd08808052bc08002a2b27dc001e48b5b8001e0811ca7000d6c80220801bef001278804a05edcc000c080131900235c803608097d900194080169b588400720ec970001441ca68001e9dfad400300800bc303922c808808013eb1439dc803c08785dd00014480362bf0080024055ad0004a08127630042bc80340824fb500006c800608267c7000078802a080146b01734c830208003977b0cd085ac0403e8001c080046301ddc0800608000bf08002dd01608d000c08056e7003534802c02e29400d6081aa4d001638802026bd080004080220304f110801e0800347cd269c804aafad80001008012c1009960801a080035f02e4b4802a03b878002e0f8bd4001e080170f02e140800209cb44003a,
  0x80442902ce74802408011a7007884804e080f02b00060080780811fff0033308044080089f052dc880160802b3f05013c800660c33000387854a0003a08064c100c924803e0804879000df08004028d8800380800371339d788040073e48008c42fb200084022d0802700802a730d7248804e0faa5c021a080010f04f038806208048c020208000490800223062ee1019a0806593000304804c2eb384002c0487040010080120d00900c80060d1730003c1a1258003c082b5910002a080e623416c004608106c7001f388014678b60009c080015d1c8fb8801e1c5124001608015c10198008024bf6c5800420836f40168080017f080046301305d00560812c71002198809a01bcb4002402f9f40066dcdb50005c0854c79000098803001e27800340801a23001a70808608d8e8300001c80280823b1b0007a483200807807008f2c83b8080011500fb0480fe0828f790000988004,
  0x3493ec000e0fd640006a0801297003174802669356000040802345001bd8802a080663b01788c8068080156b01ec3481ce08141a30006b880160814ddd00278480960803419038700803008000a30410a0806226b8140052467058006ea7083c005e033120003c08001a50204d880900801d8915b298828a0647fc02162a5668001008002230293b8803c5c7cf0001808003fb7b9c00801a020ce4001e0800493014d1080340820c09000438803608003c764a52c801829811c003802764c0024080026b0872e4800a0800665015cc080720c09e400601f0914001e0800815c779a0806e045f4c00a004a9ac00540801b4106357c80f60811365003390801e7a1a5c0020092b9c01000810c3d0046d480780b80440192080f35b001fe080c008016a9000a2081a02919a00046080311901088482660806f8500aec88186080170f2c12a48048551b9c0004,
  0x87aa4009008000830226ec809202480002fe0800e75003aa48056080043f0f9998805a080826f000244802208000b3080015d01a4610008671d100012083b59d00008c80c008001b11532bc80be080ffd9000210801478be18001202029c00220800595ab006081040806ca9000b98806c0802ae30b764081183151b0009e082b67b00008c81da08023d5001060800408030010122e880720800b23065a0c806c03ac1400360800565004d10803208001a50800265088cdd0022080a83b003cd88002d87bc400124af0e000c4080020b01e04880cc3cb280020c03732802c46d9de000120802cdb01391c801008007b58fcbbc80360960dd5000030802a08006070040748012d0f758009608007c30025d4801808122750012cc804ea84bc0003c08000ad1b4068809e080af2b0010848028080d23b003c548002d1f3f8003c082439d00014080166bf034001e080024120308880f050f148001a064bdc0034,
  0x91b415000014803a0334f8000c08619910000f0801403d888000a097734000c08004e100531c80b60a362a5000010802408095ad002fa88070048e88003201c16c00960801ea1002978803c16d260000a02b044007e0802ff9000570804210425c00140800cc7007dbc825253e64003c005ad4000040800407003b28800208003df00f38c807e08004e1002dc8802208d54c002608130270006888058080003d081df8803001cb18004208021d701c89c803c02714402300840d401da339f580022085fcbf0000e4800627dc98002a7949c400543d6104001a08069b3000b6880ac0a0b3000b6080f3fb004ea4824a0ce6d0004e080006708001cf39c75d02de08040b10352e8800c08018670009408018026b30000a03e58c00661f0ef000300808df70005d0803e08000c1029a048034080bacb001c8c8048100001f710694807e20000050800097513961404e,
  0x518d1c003c080008904b80c80d0083943300006c80900910ddd000024800c080b79500039c804202eba8003e0221cc001208622bb0000288052080153d0b826c803208043f9007a00810c05e218047c12ee30002e08002dd13a3f48056080037310d4e88016080cbd70027b4825a0800167014af8803c08014993642d08024023ac800d20f57440028019e240068201ea400121e36a0014a082d18700016c80120803497000d48802a27b7c400345df9cc000e09695000541cc358000a08b32c0042080f175000750807e0801b4700a7c4804e08006a379b0d8802a10068c0060080006b080013717064d008a0800293aa2b9081a008014710037d081da025064038e08021730c45c0800c033888008a080099b00eb44803808003b921ffbc802e5fb338005a080061139527480f2b78330002e08005771001c4801808120a9000ad48030080b827002454800c0902340008,
  0x807fb500027880161621140068262e8c008206cdc8001208037c902928c80560807211015898801846c1d80024080006118304080163504e4006c0808bff009edc802009cd9c002a080025708709880881b82c800fe0802f51046a5c803c1e6d6c0028060534002a08061f1001f808006080091d002d3c80260801c8d003ab8800c0800a99802eb0801c1519980014063df0000a0816b3b0000cc800c0c5cc4001e08001a305e6c8804a086ce390000ac80900ee3b400181ae15c003c020084000a080358f06d1b8805c057560002248609c00140302bc00a2080999500f37080120bca4c000a1acc58001a08009a301390480240e9624004e08009ef00202080168516dc00441c0c0c000602df2000422a1b740030039004005a08007c3002618827c195fd000a6084a18900012c809e28ddc80066,
  0x8040b70097ec801a0800e870e060080122bdbf4009c085f74f000044802408076330007e480120ddaf80082080031d3ad85c8038080ae9b000e2c80220800049064980808c0804f630228288228080163300200881c0420fd8005008b37b5000038800a0950dc000208014590acee0806408001191922888002131a94006a0800dfd49ca408068d4a250001009c3f0022a03316400061b7eb0005e080445300900c80440801faf08a32c818049df8c0010736284000c3bcafc001a08002a1113d40806008012d100b980805808005f3363b10812c0371e80012109e2400b408141f5002cc480020803e8103d3588028027648008008001911196f88076242b14001a081d8e50001e8801008001390becf88032086e5bb00008c80dc0800bb910ce6c80a83b966404140801e1705cf7c801a0800be907903082e0036d50002c081c8050007b8802e08005030a36bc8018023f040032,
  0x80016f00c7e0806c132d6800065e9dac00200803d970016e4801c67236c01d60822ed700008880703332b80078183eb80036410a540092088ca1d0000288514080014b0248108020080909b000f108006080c4f700307c804808124870010cc801c0234fc0032080038f0094288016080013701c32c8014080049d144344800408416390000e48026080fb3f000130802428b7a800060814e13002494807e080b9a7005d20809a0804d9b0057fc813e089d14b0000308020081548d001b1080060434540028080299b067b24802008004cd014cd4809c9a41d4002408015670043048010080333504a3948054080011b095c94805a04bfa8003697ab2c00c89a111400f608043370004d082d40dc51802dc0808e730020d081bc325458000e08090df00b65c802a02e8880034080015b1d6f40805c08007c9007ce8804c0800d790022b0800853cfe000ca0800a3900210c80840800e7120703c8048,
  0x8012cd2c333c800411067c00120805a13010de880322de99c003a2232600030080003b231000802a023244003208001510363588004080023b0090c0801459ecb800c40811b3700285080480a6500009e0e680c001808844cd000094808208368630005108032080064d024a4c80b2042318008408006a19de0c080e008030d7047200819e1a4f4401f23b74a000fc08021fb010028815c02945000d00800b7ba66a10808408008e9002d7880a8080033b0fff18806679b06c008a080003b080014b120439002a1f5234000e07077800400428b8002c04af30001208002dd0ed2ec8016080092f026dc0815c08003c76eb7e88054080771b0053a0802420f2380030ad33e8003c08073e5000540803808000ad08001610bf7d100465e530c006e9b70380022080013d02250c80fc0286a4001e080fb93000e108020278f5000a20801ead019b74803608000c501a8008010,
  0x80019104a8d0800a08001b10120fc80f23f7538002a080014b01012c822c08003a9241b0c82c416d16c004ab6a4100250035790029008004ff012a7080163a862400620997a000341e45480006046074002c0800e5700bce480520a19700006080052f024e64806208000b501ee20801e080788b000ff4802a8d31f0000408097eb0002e8801e080043f0043a4809c69e40c008a0819c250000c0801e03576c00140217f4000c081732100139c804e22f0b801ba091d3d300003c818e08018a70037a8802e080ddc50007a48036081262b00015080e00411b00138b788a0009c080e159001c48809608007e105369c80960800647004d30801c08005fb01e88880541abdd000446a4cf8001c08000430f0db0803e10b29c001c320f4c00cc080052708008db002ebd014a08063b3008fd08050053a50013608a240300009c8044080092f00fd3482f208001b10da718801a,
  0x2e2bc001c0938640066080082702827880600801e7100b4d880e61397bc052008011d11406f4806c555414005603bed8003601d26c01c861c8d4004208001072186a88034098f1000e608054f70022f480600401d40052080044504cfe080660f43ec00783c3a14000820af44000a959ac0002c0d4cc8006a0806c590059c48084a2fb94002a0801d2300c708804a08007eb006e54802e0824d910006788012080040fa51044803c08000fb127cec803e0816513000610800408007cd0fd1b8803604d5a401020842d4b000078818008002b30258a883a20c63b400e00823cf900020c80520820429000690818008071c9000270804eaae8840050ae0a1c0076144c1800a4877ea000b40801f910878a8801022972800140808909003e30800c4877a8001e08157b70011b4801608000bf01503080242a4428004e664764003e,
  0x24a04007c082cf170004bc803214bd90005a084840d00011c806a0800e1701ace8801e080102b019adc802c08c235700001c802e08006a1005c58800c08086a700204080420802719001d1c80680809eb3004d3c804c3c6a1400060358c8004a07b524000a08035ef06942080240813c250012d8802c08005bf16028080280c98700024033ac80018080015147c26880060d6adc0006080ad81001fe0802a080587b0005c4803008002831aa32480300a0392d00000c8024083cbd5000174813a0c2d50050a0951f7500003483120802ab9001768803a09b746f00000c80241de5b40078080006b0b301c80180c26f4009c08000c708000e51c6aad002a0800e1d02e77080029260fc007808012b328c5ac80480c566c001e091b609000010800a080015d08c454804e8be3c000bc0808ec7010dd8802a08054df000644801e080050b006938802a08525bf0000c480100801183003da48018080565f0025a48032b5f3300012,
  0x8005e70087b4801e0801ec110b3788030044bc8002a080035f02b14c803608002e3135e8880260391640034053ab400260801ae300173880601a17780018082a3070002d880523eaedc004eb93d78001403e560004e15915400169d91b80156102b0403f657354002d6099d20700000c807e0afa28001e085503d00003c808673c8d0007808037d501a32080600df2a0002a44245c00700818bef000114804a2a8f180024040370004008009fd03771080023238cc0066080060d010240801c46b8880020080016f1cf768800cd379f0003ad634940038089ecef00001c803608001bb01a6e080640802875033b8880560b85e1d0000048040beccd400500582ac01ce38e6f006d2080019100c364802808052c700120c803008ccddb0000248014084a1c10003c4801672bd48000808001eb2383e8804c0a1ca0001a,
  0x2800005936a6880ea1f3c5c003084da1c005a08005a77706d08038080085f0094a08034080013d0800377018d0900020801eef006244802808003350dd6c4800c72437400d21628e800600800e21002f5880208aff68001c08000c53324308018023d00004ed9a514005c074cbc00e208004ff00ade8806213cef4004c056d84005008007517f62c4804067e8340086080123700c0e0801c08001af5580488072080155f02b92c80180800acf002f04801a0800295020360807c080094f5128c8805c04619000580800097090480800e08024bb0954ec807608008cb0043f883d42c317001980802e6f00662081860726ec013807e11c00040801639000dbc80424b6f18003e08070790079fc80c6080002f08000a7216fb1005208004a300ccb4806608003011e2460803c0800d2b6099488026080c289001e1c801c080010d00e5ec8048163c14004e6a71d8002008005fb056c38808a42fb440028,
  0x80009703f400806012c6400022080020b009294801e173ac00014080e875001b9880220800ad90065ac80ea7a0b800044080047f02fdc880d20e4dcc00cc038d8c0028080011903e4e480da07ce38000691907c00546bcf0c0460080025f7ae3d4802aae14d0009c18dff800027fd2b4003448d8e400060800119080041b0201c100b4080069d005f28847408024df0aaaf0802003b8f0008405b2580058080013704cf98802408001610800175027211001a1cd26c00360803109002270804802eb80001c08002d7055a888006c1830c00560801ec70810b08030104150003c46b308002804228800360788c40014266cb4004e87287801fe08079ab00044c834802f15c03a20a3f480004080409100eee08036080279b0008f480329deb900040080059f1bbb508038083e2eb0000e08004081b97d00010880060819f3f00009c802a,
  0x803401004cc88020be8cc8004691ea74012051276c033e02a64004aa080181d00d57480300960dc500001480220801f0f069318806c080010fa6ac1080207356d000220800dd30011f4800205c558006461ab2000261186240024089e0150000a480b2a6d418004808fd2bf000048801209695d900002480200800f5b00370c813010f044000608001510b431880540e6520000e08000bf01d854802a083b333000650804e1769ec006c080c5fb0045c4800408039a7006b7c801216af10001208002a10c1494803e0ec4d0002e08037610384cc804a09f400003a0800a85001c5c801e96d110002c080028d186e68819602bb2402000800c77076a6c80ca267eb8038a1138d4014008000530464ec80580800067075da48002080020900b090801c08003ad0f59b880c0040a88002a0803571017d0c802a247d7000440801c9904abe880600c7ef80024,
  0x802cff002e70811e0901e9100003c827029a594001261353000440881955000118805a0c20ec019c0df2e4012e119d2000240804d8d0042b8809a08010bb001fd48018080062b037dc4802065e21c0084b7ccd400460800abd23b560800604ab74001e03cd38000e21328c001ca6a1e4004a08009a9c6409080ccd65c98005408000f113a630810c080001f0a930880d401d4b002620838a4026006575c00b40aeb14000a080538301707081765003540060080da400520773a0003c02599800d80807c37000288800c0800a571255208012080154303c114800e02c3e0008e0327b4002648b078004e080041b118a3c8016049170001e14dd740098035344005a19fab0003604b70c0024080f4130005fc803a0800b230055f880aa17fd94006a0803f7901c2c0802c09a7980010,
  0x404514002404935c000e0806d7b000590800a080187d000b6486fc03db6c020a080413b0005d0800c080486d03c2b8801a08040bd00240480d2080001f08000b564e561408a08932400040378e4002008382c100005c804208010b1003d4080180804dc9025af0803a01d10c003e03e72000060843bb3000104802208026d5095310801887c2a0000e085c49b00002c803c0bf164001c936d2c00320800359005b9080821800007cef07c8066080184d0ffa2080140b3444100000880be090db13000024801412d69c002e029e08003e01c3f40036080f3af00011080360391e402f408038a70085b481860cacf000c6080b629002d5c801c0801c99000e4c80482c825400605d7e5400180801d630009b48032087cb800340800061080012502d2a1007207f53c000203f95800fa06a37400e014812c002208004e102fc40800e0801e6d0a073c801208006a159b0008108,
  0x102e20015c080095500438880341c80c0002608718b70000948048225994005a0adf9000040d03c8000c08056f300087080360809bb100a5cc806c0366540020103c6403d8b3eacc039a865218000c080017b080018d05b891001ea0e96c002a6067800038051ef0001e08026c900071c80040801b3112f03c803003054c0008098749f000014801e08003f503c320802a058e2c003408010af06504c802c16c84c00c008000b508000df08eb35001c08000890474e4806e3d8bf8013c080546b00030082300801b730e36e081f208005f3172724800c4238a4004c080177700e6dc81b20806443013b588054080094d2e7600802a36793c0048081dec10003dc800a01dd48003c1e57f0002408000a7097e18801a0ce371300000480647f9fbc005a080540d00091880680800e7500299880100800dbd001998800608005cb011904805a080c15b00a398801e08000fb144894800c,
  0xb1587400788dd5b40036025cc8000e29c8ac004806e0840004080010d0710648032cdbeb0000401f368000c0800dfd003d50816408006850101f880d2091330f0000148016020bc8008c0800d3f00a700821a48f864008c15f34c00960800bf53cc8c8820a0ba9433000004821408007db05c1e4808a08002394ff9c88008091443100002880226ad334003c080e01d000324800e0abfb0002808077cf009c0081920808cdd00f7bc80265af8f0004808019db002800808e0801727001014807a9ef150004e08e8f4010c08b1dc00f82ca65c00be080123748117081620b9f1c00380808b570001dc8006080009582777080400800295029c10825e0801537009cb481ca08084e3000c4080585f28f0000e0b551c00360313e800160800b571182e48026417550000c080fc01000988800c08016c3011ae0800a0801247083d0c80b013645c0006,
  0x5d6ec4002008009fd8fdbec80040a4c4c005a0801087008670816a091b4b3000014801e9d5bc0067202f5e4008e248ac00002083027b0009f48036080006505a830806a08021970045cc805a0816b41000f488038080961f001b088078dbef9800300803325000e68807c080067901c7d08024080092303b4d88006080384100273c803808bf75b000014803a7e81d8002408008535cef50801a94c58c001843b56c000a08000fb383328802c04ffc0002801b9f0003e08004cf00454c800409055870000248014080010f08001eb14068d007c08046450017c4802c0802e9300ab94801215fd10008e08001b102ba1c808c0804643001d44827408005bfb484e4824e08035ef002d28800a083007700083480140800d2b0ffa6480460fe3d0004a07300c001c080006d080009d56a18d036808016b5000bec80540808a49000364807c0818af7000d14805a080f2b9000120801a0b81a4001802d74c004c080028302d0248150,
  0x47fda400102b1b4400bab07eb800c833045800040802653063b1080484ae980004e273cfc00a20800043124da0803c08008f5004e4882b4080164f053440800a0284dc0102088f68003e2885ec000636ba2000220825dcb000a5c80260802fa50009b083ea08004070a19fc8190d04b4400024909e8004202626400461038a800120ebe8400240287dc000808027c1035bdc80281dfc1c015208031f7006dd8801e08009f52597d480341c39bc001208111790002d0806c080aca9000c18802a080a6910062ac800e15f2c8006a1a1e0400ea0f11a000142b1cf8005a0b9a74005e0804efb004398803c082a19700027080ea08000c10800241041d9d003801a3e400340800b1b00387c800e08466f300005880880801a2101c3688036080246b001074800608000e902670080c80800097caeef0800a08020470034bc80262476700022,
  0x805fc5028254803e0802eb70006e880400910b0900001880780800649009ca880200800bdd008368802a081736f00025c804c0800e95522b4c813808012d10013ec8030098208700000c80245cb38c00440800f5b001094801004b39c006878214402e621a08001d4080007108000952297b900801457a80012082b77500022c804208200630000d080460d29b402660800cb5003178800c12854000cc0f79e8002e0d00d40018021c9c0008080035b0172548024081e031001a9c803c1f5e740028cf6d74009608017a5041250803c080008b08000ad14a3790050080275500e318801608035dd000d5c8068b8043c0054bc6f2c004208030a300d03080040670080054080041b0341a0804e080247d00b9dc814c08003c711c3ec82a613fba002580808bf70007d080cc020f18007608009a900183c80b608002592072c080a8080252700c5f0800c0800d8702d248802802701800120805a1f000c3c8014,
  0x8005bf376aec80420889473000050800408006c589ad3880060879ae100003c804e08000a3080025704176100020801d7500391c8016899d30003808e3c0009a0817c7500126c800201dcd800040801ec70033008032045f8c00660800529146590802a080041b93904480e20801525001818801ab81b1c03d00800acf00d85481920800125157ec082460801e250d374c81da01ff80007e062094000e080864d007528800c07f990000a080035b393744801208001cd0f9eb88002083af400a21476d0000c0b8ec8002401f31000a02168d0008693bb040078080b3110053cc80060808dcb001ce880042edca000440802a1300fbc8803c08092570006a0806a0802eb10891b4809c17022c010a02530000180814d370013f0806a0804bcb008cdc820c082739d0000bc813e08003ad07a1b8817e097056300000c803208095cf00a88880a008000a74a2a5881460812d9d0002bc80840eb59400a0,
  0x8018fd02e490803c31187800880800f070017b8807802fc5800242ac8d0003c08642070000788014080077900b270801e375e24002a100008b35e780801602318400186df5cc000e0817d0b001648808221297c001208005170c17a0801e274b9c004a08049d3034a90804e2fa77c013e0268b80054d948f0067c080043f0087d881c208be9c001a1ddb20001e0800b6f31d06c800a04d0d0002c4cf07800b208008bd00d3ec800609ae78009020d8580014080149900b140800c080016104ea888058080819b0001f8801e080020903539480441f8bb4002206183000420801e0b000d5c80800801e3d000d4c806408019c700aa1c828a233770005a080043f00ab448052047dd800501aee38000c080b4c100220080c42aa728002a0800bc3002bd480ea080edf5002af083b6081e7070000ac801c08080c9016c5c80082a187c0144,
  0x1334ac000e0f1d4800d0080103f002238800e089dacf00003480d2039748013215f554006c080349d0004ac803c080002f0643c4803c0207d400b8080904f000684803c90f8c4001208078770013b0800c0852a110002b8803c3baa2000440ddd380136080ee1900092480c008d26400982c0bc40046080269b0d3530804e0800f4328bbf482900879ca900019481ae08006410103f882760810a2d0020048006100008924a7a08056080a89700ad84808a08333350004a08054435188005a08007eb02bbdc805a43a690002e08010790aa9348024080289700063c80c608005299d1d60800808007ed00df70803a3cba0c000208000bf08001750c1869004866b678000a1f632c0012069ff00002069584004e03d13000b40733e800220209ac00fe0844c3500041881180802363018e8886388c520800de0801ddb07d5ac806068cd1c000437a43c001a,
  0x32319000e604ee9c009c0d5dcc03cc08005d107eca4802ecff49800140801cb7000fd0803c0802ba50884d8800408db1b5000030802a0803cf700456c806c080d83700066c800608018770437b88054048690006201a414003c080144d1bb0fc803a0de5a0008408001f7188f58804e6dc74c00ec0df544009c15728c0040080d1170055bc800608000490a91a0804e080170f0665648266100002b1dfdc880967679b400d047f8ec01103db4c400dc0c6a2c0026081f09d0001b8800a0801e6d0196a480140943b9900001480360801979036f208004080028d0d5ca880180809ff50070c880020a342c003608266170004a880040800a81013ad0802002e510000a669ec4007e0800335024ae08126080061f0091d4801808039bb000b348072100002f540900809c08371d70004f881dc3c9350013c080042502866880fe467d1c00a806ea1c00e8080277f00066c80cc,
  0x8001a56d3be4805c2c8fb4003623493800a2080015d12db1c8016080009d1dce388006069bdc000c080037300927c80181342bc02ba0800ed5065500817808012b50045f080060810f7500018c8042080003b08004bd061f81003008007ed2315a0800609eb9ef00000c80aac463400030b5dea00198080811d00145081b601be14004c480d5c002c0d4d4c0052bce35000483055e0002a20a1ec00540812a7300018c816a02567000cc111478027608000e90dc804806a08054a90007f8802a02dd2c001a5907b00016238aac006c36546c000613e5a0016e0ab57c004408000f13b388480060800101026470801008006a1017bb080440802581000ef880100827e59000108800608418d50000b4800c8b2a740002088c94d0000808028114c900030081362100045082900268700052080091d002a6c808c04784c00665a2ac800ac,
  0x83f1c3000174801a080e1970007a0802a08007134daea480180800d3f0014e4805a025e58003010bb18000c08012c10082908004bb7058000c08a19e30000f0800808000b302a680834808034f102e69082440804d27000af8800c08000b3080023901c6b100e408007570ddef8802a02817c000e80016800423b01dc0058ca8414002a0800dff1a7b10808c359fa80018080073711a2088072081b7c70000948072085a800046082e4d50000fc809e4ec1b800542903f000947990380002052f7c0022080008b01a0a0804a080235106bb7c811e036810004808002cf013ec08072080976f006a74801a08001850c5fa8801803dac8009c0801a4d00104081a40be25800706f5e08007419c930013808000c702b0c083ba21001c004608018e5002040807e7cb03c000e0807f3900041880b40801367009a4080400d11c0000654177c000e9b7d88005e,
  0x8064ab0003d0806a079044002ca508740054519d7c00424c0e88007c0800f6700bc408008080079f8a9c10814a080357d002684800c080f6df001334811e72bce801941cfb2002a634d30c0034080ff4026a0332e800260800a93266bfc804c096f6c700000c8030103194002a08000d335c400807408056170015b88058499428011008006ad004ee88030087186700005880060800371018aac809a028b480018036318003e0a810400287e8e44008039a54c004808006cd15b5ac80a6080033d08008c3004651033c08017bf0083e8801a0819d87000ae480240801543017e948004080187d002e148026028a080006063bd4006615095000480800b8d64f9a080100800ae724d200800609422b9000024807e0800f4302cbc8828a59557403642579f4004801c7dc000c080037706951c806c05c97c000e49ec80006c0800107010378800a,
  0x8002a501e61c8012027bc801740800a9738f20080fa080006d032d24815c0507e402a008026290006e481e6032ec8003808000c703db988006150bbc0004092b8f100000c80b00800049d9c1b4804811bf6c000c0803419000f348010080003b40ce3c80020801505204848801c0800d1f0da160800246f93400301f3fc400300800b7b0043648006080215f00fb50809a27f84c000e053ec0010c02a9180054080014b34d88080560800061080015b0aa97500e40800f2942fddc8144080e275000a6c80fa138cf005700806d2b0014d0800e01aee40016acc128003608000c5025bb4801201fc38007a08003fb052d5c805e080ecf300148880d80802773073ff88056080842300058c800c17cd14000a08001b13dcce081a4085e0390000a8800c144b40001a5b061c005a08adb80018080da0500045880120952dc003408032990028bc800e08001f76b398080240801d4b0c55288054,
  0x8018670cb7a482380800fa3064c5c809810c364002e08000e300fca88002024424000c08031b10005cc801063c23400360800043112a4080180f63f000180602a000082a82d0006cd47cf800ba656aac0144082bdcb0000a480c40873c6f0000e4807412a2dc00e408001b727447480ac6b432400d2080124701e8e8832c0802a8b0022908274081810d0008e8803e0806631000434801029d93c000e42f410002e410c4c0018080427d03b7b4805a08002091a7c90801a040274000a08015c1008388801a086c3e300010c801c581064006e083790d000100809c08231cd00009881960dc9d4007808001c108001cd036cfd007433c6c4003c27c4b40016a345e0000253f114001c02d2c400323eed80009c4ee4e80028081be990000d8800639e75400780803d1f000c848074085437d00008c801e01ff18003402eb900032,
  0x82c05300037c80288298cc003808406e50001cc8030a128d4000408003ad012fb4808a0e27700068080d8bf000160800a0867f8500015c810231a3b801e0080065505f95880027cdd5c001ca964dc000c08fde400441d8c0c006c08110c500260c835e090ac80344279e90007c41857800200b66380018947a68001008002930d7358800e0247f4005e080183507d670804806f060000e044bcc0084090535f000014801608a2ef300003080320830ebf00007481840a1cac00a29616e000121f584c0062037af80118080006bd673e880f00b656800480800283013998803608f0640042151b480002399bcc0012080348101f7c08034080077374f028808c08005039b324080660815589002b7c80240834e29000154801e08016450c5030801e0826b5700051480d008055ed000ccc80020e5e70011208009c70065348104,
  0x2049600042041a84000c08000fb01a8ec801809af59300000c803808004a3042bbc80583e787c002a08008cb30c1e0805a074f040044121b7c016808013f306581c804203df100010080998500fc308036080af090093248006039dc8002a019fd4004e01dad8001e08001b1363b3480200fdd2400461c788000120804bbb01d8bc806c0808c39000504802a080083f056a90804408011630660888064183960004808000e9063150801804eea0001808009430a047084c402ed7801a4271ba0001e09a34f100001c828e080120d0c9b7880469f0684000601eab0003614883c002a08007550a8e70800687e1b4005011608400342c17140002723118003c696ca0001cc1ff38000c084574300009080aa080922f0006c4809a2c0a7800c008006cd16d3e884642924c0009603b464008a436d80002a,
  0x801ff3002eec8014041fe4004e0844deb00003880ac24060000500801c19008ea080068592ec005a0809f37000aa0802a337f2400a60802897025b00802008017630517c0819c0222d800980800fb3003f8880305f23b80048655b8800128bbdf400b2080039708003c70050a1011c08211a90001d882fe08001c901c14c80b60808a770010c0808a2d89e4000408001610a9fd480300e325c009612055800020698240006081448500165880ca08005810a520480b657f9880046080d0a30005f480080800e27008954801608000f10162c080080807e5500eed0801e7f49fc001007d3f400ce036fc800e4080134f10d690808e09f447100000c80920802eeb0068b081740800f07002d68800a824e2c00060819acf000828803603452400d81235dc00d40805713003f5c82fa0804ea10033108016062e1401282d1b4400121f1270005eb06c1c005a,
  0x8014e702133c8026072ad800180e61980096075c6400a6080029501cb608018b9b110021035a7b001101ff01005a408007e1044dd8800e080f6ad0022e4800601d540000c08098f5004588805e080510700174c801e08008590025b080a4082705900017880040fe820001265d4d4005403e7fc001a08000c7080017504fba1001808105d90021b08082466c8c002608005b30a4c60803c0804b490194f8805206d65c00080800c11001b5c807601f06800320912bdf000014804608006bb0027d8803e0805f3300658c809c5f3abc00227f12e0007a8a250c03d008361d900012c80c00800a970784a480120800c891a4708805c1771d00058707c40015608020ef00260482a603f31800141bf260005a08005515a5dd48040112104001a0800683206638800c08022e5025220809621d60c00307dbedc00340807a5f0042e48014a801e40034,
  0x8025d9001590805a08028db054024808a08657790000d8823010000893128a880dc080a021001bf082c007a7d0008222562400d4551204002402560c00220800ce501e8b8802608000ef64ebd480160800af300cc0080260801aa700173c803a08000650800067388ec10026033f94004c0800f470637d480262517d0000c0807321000968800a5af18c003c1724f40012124068006c5be690003c08004191fef78817ab6e56c06c60812d51000e2880f2b10adc005e1662d80032081631b0010e4802e08000430d07b880060802d6500173480260912535000040800c0800a6f0a11f8803608059bd01bd1c801020583c002008003a900fbb480700800dfd04b714802608005db004e50803c1feb7800340803eb9001b90803608005a715d0a48060080b1110061a480a4080563902ed5c80523f9828002c08041650003e08004d7e3c80002080028704f63c80a8c8706400a208003a1247fc08016,
  0x8039ef0014e0808408267310001a8802201b50400180801aab0017c4804e02e1580548080186700ec0881981c1fd8003a083141d0001ec807e273b88005a027a8c004a0801f99010ed080366aaa1c00c6080038b00ed58800a1c9134008408155f5001aac8026b328100012053d5c002e01d910000608032ed002d3c80301f6914002408004a9003aa4805401a97c004a049000001003fba000240819d05000b58806e0800d8d0f6ee480180e75fc0658080201d000fcc8012261c180048082b5d7000108800629904c001e0801f7b00102080780800c837da5708050039b3000240800161080090500bc39000608085d5008e6c80160800dbd00ebb08050080016702b81080100800a610b34f0802c03eab8005224186c000808063770004e48030080096b017ee4806c08230990008b482505e8d8c0086080003d105b2080540815aa50026d8802a0800b5184e644800a,
  0x958ac001c08000a3080011906165d0068080033b029b648060080efc50005b4805a08047ed0247708046080dfd500012c801838c16c00b40812f8f002214808c34da5c000a08001335a750080306085e000124170e400080b3d64002a080109d0012e8801666e7cc008410eccc0008cd3ed4009c1451b400c008026d502e0f482d4139ac4003c0bd00c0008066b540024915f4c005e0805a0d0011b880260806a7b01be54801608003f10082b0801e64d07c00120806ef9005cd080da080038b2b4eb4811e039ba0008c08059ff0061888222080051bc9d84481ba08abd000140d1cf8005805d4f8002a252dec003e4324d8002208001d301158c80e6106a180034920a90000e028304000a0800907012f0080120e65d4001a0591380004419460011608006bb0279d4801c6c2b74006e08025130009208180,
  0x80006b080082102b6a500600d5da40014080158f0e662c800c08047830154c4803402034c001e080063d021588800e08009f5d627048132089588009c08026b303cfa0803a750564000c08001850a1b44806606706800260800409643f3480301c630c002e2787c0000641db4c00a4bd52b400760801b3b002e808434080050b008fc8801005a678002461ebd00048080024100b52080440800c6d00476880a21065dc0028080005309813c80609d15740002080471702224082080804561008d9080da080224f046c24801e5de54000523e2efc015208001fd08004070091a900d6083e6dd0000cc805036d22c000a0809133009eb880080801b2f0036888004080004f080011519ff81000e01d38c0064157f4400020802527001fb8803a08035b700480c8032080005308000971f4541002e08096a900266480545e19f402f404f044018e0800a3d0813288060080ab0b0008c8820808c07c3000048800e,
  0x125e5c03326ea73000a8180001112094080fa27abfc002a0800139b5a7488014877490000a080038f94af34805a080dfab000bb880145646e0004e084289500050c8010080e90b0000fc8014080282100328480220803b530010988002456f14011a08009553a478080120441c400340800c2f0023f480f628cc9800cc08000b301845081ac01d588005408170e10000d08012091bde900002c815071bdd4000a080008320cbf8801a095c4c300003480e203b2e0003e08f302900002c803a080032b01b9908104080035b021f98801208001cf06d51c8046c8b098009208004d514055480f4085644001880e28400240802acd0a124480e608257710003f880100801eef000dc880ae08204cb000084805c08007c34c91a4808a080017b0c31a0837601f52402a80b225c002e0800025080007f287d79001e08058ff00099c803c44415c0018179afc003208066e3012b808024088df1f000028805e,
  0x4a02800964fc29c005408004d50039fc803e0665a801f208004e10133fc80040807d3f000bac800c080165501992c800e0809787009418805a0803c970554d4800a08000c5044c408054080667d003c48801a08082490059cc80180807e67013ffc802ad4fba0001c08c4acf000018801e02804400840a4e77d00000c804208015c10162608066097163b00000c802a0435c0001801b27000360985bdb00000c80601b5a0c00e603f518008e245acc0104080d181001c0c822008000b507b63c812c93828c037a8b05280004a7946000ec080179f0c1b58804e08001cf01167480ca0800eb1267f48802c08020e3015700805408018430096b8801002ce08000c080226702d1e08014359198003c1f3880005a080047f08008050034e500160800c5f00cd208042081b15b00057c80200806bbf004eac8040418cd4001e03102000380244f000e4842608014202ca240138,
  0x8007d3011fd88010023838004205c43c00a80800481013d4c8020080136d051cec80280a1934018222664002e80803f000ba0800f0b0fffdc802a0802db3001088807e080d2890008e480660800029080024b14d0210046080c24d007ecc801259571000720803ab7001c44802a08025310039488006080010700fbf4800e0803841004af0802408001eb008bd880040de48000082c86d0007058dcd0008c0b28dd5000008828e02ba2c00220911880084203df00014081ef890004a880580cf6a8001e080121f001434802a0800d1305389880180804a8700ec888006080d82b0012cc803008199cf0002ac81e002096402e4080f6370010fc826a08129e5000230803c07cad8000c5698a000480425f0003a080134f0027e4804e1240800014020a0800040801feb05c6d0807e01ad9c000808089270006ec804603dc68001808427490000a8803c31fd70000c,
  0x80055188f600815423cf28026c080014b1b4a80800612b21c001203d7f000106f2cd0001e74bb6c000c2df21c001e243060005408021d700451880244a8170003002a1b000021962d4000a080146f04f308803c081ac150003c0806c082bcf1000108806e0805179000fa480660801241028b4080520817d19000abc80620a2aa8007c0981600242080143b086df4842018650c0126080582d02a89080120838e0100008c80340837e40008088fcc00d0af0bfc001e205248000c0f4ec0001258d79c005c024784000a0800011080019910b5d100140805a3b02e388800c12dd90008808001a501410080480860b8d0000f0802c4943d80058080020b45136880980801a030c08d8801e6d682c009c08050470123f4800a08294d90002d08104082c68300089881720801a69050d0c82240803ff101e54481c6026af0000606c2ac000e,
  0x8013670c411c800c080089b0c81fc804e08005030fa140803e080d021005824808a02a7100058090780005014dda0000c08017b3138e188028d6be880072080180703ca44801e023fb800360800089262404801a0819283001da88172080040700ed84800e0802fed000a88802a08087c70001cc8034036d14002007ea6c006a08000b53d9fc880080801297038f3884069582cc0014080469d0003ec849e0801a931d21f880300cd888002208022bd0007ec801e080dd5f00193880320804a89000704803c128714001c026cdc003c082a6cd000834803e0800d3d442b80804687b184005018bfe4004e081c3c90002f88034080004f069630804e020814000e0802fb300233880280d47180006913b24002c01e2cc000a08511a900009080080870400006083874900007c800413fcec00600800c89018744809657d5c0016a05a51403d80800aab004aa4819e,
  0x806dcf015acc802208c7801000090806c1f3f0800060800a1300438c80740802353002dbc8030080065b1c61a48016080a03f0046f8800808ba68000a104b7400f208013af0024d08024842128003608014cb310864813e4ca240000a1bed0c00440806b41000fdc803428ef84003208ca5130000588190080094d08b45881b0080151f022a58804208008f900a35c806c1694040066080be93000c3083c208010bb02b95480ee86f1f0014a08007cd08c1cc8002088f7bf000058802808000e30117a88024080059908006a3002fa10078080026b08004a900a8f1000cdc3cc800141a21b000780908800012ae95cc004808197bf0015a480040801ab1011d0c80320801efd001b20803c0806b930019e880a8028e5801f2059b6400ee080549d0003d8820008110b1001e2880ea0800eed0011cc807c080e6ad0019ec803c26d18c018608060f5006ca881880817a7d0001b8803617be4c003c03bbac0010,
  0x800aa90025d48048084852d0000b4803c080035b0074f480020bee700024083c5d10000b880722af89c00280adf64003003b13c0030077d84007e9d0728003004597800de08001e704e27c852208032cf00139882de0800f950424e48024b9ed2c00160801609064de8800e0c89e570000048036063fe0001808771c1000070802e080e81b00057c805409c3f9700000c8038b57d8c0064080259d0eb86c80320803c5306bed0800cd369b8008a08011e70032cc801e080028d0177f8804808015c5001b58800408000530b7e10804e080474d001ca48002080040901c850801008001d3080043f00ad71002a68700c000c7e97ec002c14a0ec004808048190003ac8078080103d002e04808407570c006419254c015ca254cc01040802b6f00ff8c81260802a6500101080d008bc63b000030845208006070d016c81265ddfa0006c1092580040080014b0800161036ac9000608014e7004ca48014,
  0x599d1c01720800c610015d88026068a7400160803c4f005fd0802a08006071cbc3c8012036a6800ce1280b4004208026d5039c58800a39c3cc000604a448001419a2d00028080177b08fe80802c0882b800647ac46000ec08162c700101883243e2e40019e01b5840042046a80009c08026590015b8801c08004d50088b0802008041f302a8f0800425b6780006080002f080007f2237c500020804bad00113880640800335051990813408354050001b8828e0c8074016e07a2100022d85f4c005a0879ceb00010880080254a8001c0804087002670806608090c1000f6c8012087008b0001e080180797d000180829521000900805c08045490075f882b008000fb010cc8c0a4094265d000020813e0a7404001208007f71a5d0080540800185023b4880ee08003df0b32a4807a0800fad0818988016574d1c003046536c000640c5f00014080142f054b688046,
  0x800be927fc18801208008bd00516c801e0801da7002bc8802431da600032080169f0016b4805e0807dcb0009c08048407130001808000b5140e8080060801505001374805c01e77c00ee08008690041a080c80800359973d308016c2d504001a094df0005a02eda40036080072700bd7080340807879000a3881c817770802285d4fc802cc08001a3014770800c215e5800700800191020268804e59b26c002c08a0acb00007481e4ccd9440002080122b00f488808a0807d59000214806442159c000e088dc0004208072d9003344800c8a95e4002a148df0000a28ca64002408115390000fc80720802f7d00153080ded7da8c006208022db0012d080ba03a65400c406f99c01c289bbf0004208001a5080041b036b65000815d30c0070d81e5400120811c3f004a28801e082d4df00032480ce0e58200126122fe401ba0439e0016a,
  0x13fdd000a8080003d03b760800c034008000c064290002a0297cc0042080015d3e62c8801ebc1bdc00c80800e1d0014b4809a0ee998007e47f07c017608011a7161bd0801e08020650009f4807c08020fb0050c4800c08eb03f00003c814c02187400be0800b1b0018f0814c0b1055f000008806c0843e000c4094cccf000018814089f40801bc08007550043608012913e440040beb00c00443ef1c40016095298001808003ad031188809c0476a0001208079c90073a4809809e74c00cc086a4ed00002c80f0094838500001c80485b14f4003a907a10004808002a112b880804e082f8f9000594813abecbb002880814905000320800a084204700003c80a245b178008408000df08001e7024601002408021130016f8803654abe401020664980006097be2300000c8002080073700c9b8803a08004cf098b8c801e04e1c8000c080017b08001af0f4dd100b4,
  0x97400005a0800ab5283a0c80b4080b5af005c44808e04c488003801a368044806ba78001a080020902df8c805a1956e00036080085d00cf648046080569b023628802408001cf187fe080680801ae3001b5080228a9eac0384080007f04c83c80840815c130000b4805008001515d811c802808009c70092048002080c3650003f8801e0801a93056e34801e08033eb008f9080161c25f4004a080008306fa1080222c22e40042080003b1bc888802a23184c004e08011a1000f18802019afc8002808001750142f8806e4f180c002a0be4c8001c028320003c401118014c0393b000ba085e47100004c8282080c2ff000398837e08002770063dc8030080082102f4ac804e01dce00030080bd9b0004c0805a0823a6700065c80407d9ba4005c5ea15c001c080015b2c9db4808a132108004a60bd4c000a080016782f560801e1f14b400ae08004cd005628800c,
  0x842ab400060800709006db0801e0804e6701127480d208005d5032af080548c1288000e193784005e01b87000622bb68c0012109228003408009a304c0e0801e0562d4001408001c100f2bc802a02d14800d208005290d46ec800aa5f5d0001227917400260800f25002780800652f8d4000408042f1000f2480b6021200010ca122d8008462eda0001e08000a7080015d0e8d6500f00800823009f248084159aec065c0b1f44003c08001617c130c808408134c3000bd4802e0403c80006080008308000a355fa7d001a08060650139e880ee033a8c00720800a810d69388020aec908001c08276e3000d5080080ebfa000ae69eeb400a62dd098007810df88002a780e1c0002af501000182fca8000164becf4002608023ef08e6b8802a0803fbf030fac800c08021b50009d4800c1120b40012080102b3ba2208030,
  0x80028d16105c818601c61000a20c9ea13000004831608009c7024f608122080159b041bdc803a08003d1080049d00688900622283f40034080005308000d304d79d00680806e29002e94801e8172d0002e03d4dc004a080019108001af027d01000401e7c8003208259f10004f480bea2196800840801fff000e1080120800a3d01164c802c0beb1d5000004800a08000890800167083e81001244f99400ea060d6800c8179db8004607502400860803b45002aa08216080080506ed148304083591100006c814606d4200130080138137c8c0803c080494500040880620462ac000608020890464a8806045321800040804219000e70800e6140b4000a5e9b000012027114002c080153701bb3c807208003d100e66080400802b3f0be860801208004a304518c805408005a700354c80121a949003fe0833dc30001b481da0824a5b00008080d8050e70021c059ab80018940178001001bf480096,
  0x80268300292481600803581077004828407dac4003647cc2000660804e2b012d2480180883f5f00003480162044c80048080026b009078818c08004c10140d0803608611b9000054803c080b813002b2c804e0811c5d000ff0802c080008baf64d880065d5b4c002291081800120800cb57eefc4806608003371a077880420824a8700099c8026adec4800240e0ae0009a14100c001408103390001648174,
]

theorem S0 : RSFrame.seg 52999817000000 52999817997422 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041440404011150015500011410410541545401451110510414014111410405500410504550500410004455100440040411015400514510001051150014454001110110105411415155000450051410550410441500510514554004115514544554455514415514514555551514514555505555555554554555555554155554554515551455555555554414515545555414554515554515555515445551554555515555555545515515555555555554551555555551555555555455555555551555555555555555555555555555555555555555555555555555555555555551555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999816991808 0x0 D0 7667 = true := by decide +kernel

theorem F : RSFrame.finOK 52999817000000 52999818000000 52999817997422 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510041440404011150015500011410410541545401451110510414014111410405500410504550500410004455100440040411015400514510001051150014454001110110105411415155000450051410550410441500510514554004115514544554455514415514514555551514514555505555555554554555555554155554554515551455555555554414515545555414554515554515555515445551554555515555555545515515555555555554551555555551555555555455555555551555555555555555555555555555555555555555555555555555555555555551555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999817 * 1000000 ≤ n → n < 52999818 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999817000000 52999816991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999817 <= b) (hhi : b < 52999818) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999817 52999818 RSData.cov b hb hlo hhi
