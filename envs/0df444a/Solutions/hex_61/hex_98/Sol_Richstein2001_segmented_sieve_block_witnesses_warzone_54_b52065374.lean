-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065374
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:15.402763+00:00
-- url     : https://prove2.me/submissions/8f549882-835b-4b54-9343-f2f9629271ae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065374. Every even n in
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
  0x812ae7000eec867c249f3c00c2080122b01ace080221fbd440020080b06900238c801c0446f4001a192ef00012109cf400100556bc000e3473f0006008545870001f080160903db900003c80727d718000080814c2300017080d2081ea9d0000ac802408002ab023e54805208277250001e0800293ca3c002a08c5b15000038802802ba58003023a318000c0801ab9000e4080320206240072080451300311881080800c413681088286080059f00a8e481800368c40132080097700481882ca0800859040cd4806c080061706da4c80b425380c00180274140006080058f004c68800208022e50181c4808809f8dc0002080033b01a450801208071d10016cc804008f3127000024803008001c9d3dc04800e08024d9001070801e0801541000e44802815d38c004a82bd70002a08003cb00c364802808006231f77b4803244513800363b301400300801de10100349562,
  0x8018b90102d480a00800d01103d94800e1204b80010110c88009008035e7004098801469da000060080083f6859c083f002de200004080161b0027788258080732b007098804408002e7069460801c08246050005e8809208001a506a30480463b2a28003c08529c10000c0801201d2ec0020080247d00793480280ebc5c009608e4a0010a01c624005a0800805456b1880340816cc1000150804403bc68000c0800167036950800680f824002a080bcff005a50804e0cccbc001608021a103e508805a027f24001808002dd098ab480300815f2300018c806e527d980016707d2400aa0d4e780022a8d56c001e080c24b0026b8803ecf3d0c00be0800dcd0368d0808002681000281dd180000608000430363cc811c0884f7700005c801e08000c704df00804c08d04800f60801d9f0236f48002080060702ec58804829e31801000813865002c8880e6,
  0x8ae33c00be056d60004a083235f00047c8010080af130026ac80260810cff0002e08040563b2000b604cf0c001c2950140134080027702b8a4809a080158301b7e0802483ede801b073af5805e808002d72a3828800e080065300351480664c34c0002a0801dd70028ac801e080101f06ce5080480800eed000f20806a080100f02817c803008064ab000dec801a48ef3800220a836db00000c802a0800239006ea080b6339c4c00b208001a5202fb080320cdba4000a06cb88008c3b4ac000ac0815ae7001ae881e008024cb010788816a03a6b4021618c488023208006c500e04c80080460fc0042080c919000b50804c07cd5800120805da3000354800608008bf00a5d880380f49e8002208007090150b48024080189b00137480320801d39048c38804008086630005e8801a05eb1400fa1bdaa0001408015d7011d28819009bb68008c0800d8d3fbb00801e,
  0x1fc08800a608003f1006d2c802408000ef09d0bc808a5bab50000601cc740018080817d0002648006a84e4800ba08010c14d29d480440801693002434807208029ab079e38803a050fdc000c080823100087c80b4088890900005480920b4970003c0800aab014d888006086fe8900013c80181cbeec0216021010012a0800d3f00459c80980af48c0078080348b000a6c8070081b29500027c820c052c0400a20802a730067c08034080038b080080f004939004208017270bf22c801e6152e8008c080098f00c880800c042a1800783ff3680004080043f0452708012560a84009c6ae504000e09d2c800340802027000f908090080014b080024102145100f233e21c0270086997f00020c8040084df7d00006c812e292b1000160803b5901302c808cbf646400100800295095c94803808248d50001e4803c02917c002e01ebb8001e03339c003c0c19bc008c,
  0x579000006398124002408000c701fd4c809008004b1d1a1d480140b719400946e217c0012053ef8001e04a1b4003e223660007608003df0074f4806208016d3029cb0805e36206400c0080075101b4ec867a9aef800016418e8400560801aad0b312880120801a2f0311ec803408000c508001d3024f550048080075701322480124e2988005006c59800fa059484002c08000ad1d47248030053884000a080005907eee8801294c62c000e0f333800220800943003c6c800608a768001a08006a11fd27c800c06175c009604cf0000c0269d8000600800a571aedc08156080889300415c8042b17df0011403d68800040832b030000608096080144d007a7c807a08010793de14081560388940468081af6900026c8004c5859c001208001c903b748803cbded6000306930c0000c02d7c8002605e2040012,
  0x800d134631d48028080085f00e1fc801a036610002e08002875be0cc804e518568000208002f90a6c94806a1d1b40020c19d7f8022c046410014408001c904e4c8801404c46000180280d00018080556f000ac080a6080507101bcb4802408006490ebac480d808063710006cc8158080031d08004270135f500640801aa71f7fdc815813da8c007c3559ec00440801db30a9e5c8034080035f1bd9a48006080064d271b608002080073746fc1c8058195f0c0092082b265000928806c0d721003366b56dc02e88877f4003408004c764887c804405e12c000408006110ba9e4802403549c00b002557c005a080ebab000860800a1df8d400240801e170cd62c803010472400740810e8f00163c8094023db400144c564c001e57853000647aaf780012019cbc0050080062323f6a4802208bf585000060803008000e901fec0804e080010743fcec8012,
  0x8008510d9318801e0800dc7040fac80c40804dcf01bc6c801a5c5f3000040767e8003808018d101d998803aa1457c000e7926b8001c080320901b5d080120800a3d01ce9c802a10000b5084a08806e73c3dc0084080199701af8c80c60811851002288800c08030e5018b30802e45ca14007a0526c0001293b06c00460f729000e6949834038e1ff3c8000c19aeb0001e16065c003c08002f900a71c800e08e983d000040804e0c5744000a0c98d0002a0840fc7000054801a08070e500633880c653e3e400a6257cd004143f9e58000e01eebc001c043bfc003e080a4ad001198800608676850000348006080099b024b608042048e5400400d92840026080043f058450805804f920002c522d48004e0815d57000dcc804e1b2c90005e08010a500342c80a40807741000a848084080364f0033a48028044cdc0110,
  0x804a81002574803e1db8800010080004908f8e0807a080201b0043cc803c080027703eaa480420258d0001607164c000808016d900a39c80e208009ef0028b080380b3600003008146a5001de0808869e37000360800cb9002a54814608049df007ee883f6080554f0004948054079fb4004e0801b370bf5b8801c080bbf90006308024080042501657880680aa4a2300000880be08082d5001f74805c25b64c01b00211fc00060800191041068800408001b7080025902529100120800e950012fc804e080091d003630800c080064900a1b8803c6527a00014089878005e0803551004d6480540a0ad1300000c801e0800b3f0027a8805008160970005088004080184d00ccf0800641979c0006080b1f10009a880a40804f670158f08040080b2b7001290805c08143290008f882f25bb7bc01ec08001330800509030b4d00120851ea7000138803601fa94001e1e7ef000960cd044001a05de5000ac2309880008,
  0x800481108fd88258080034707b3188084080b48b0013508074a7c4c8000401c7400008086b557000050805e08054f70051b48072087943f000030801e080e89300018c800609f93f900001880680838cc30000588024080096b12cad0802208005bf00504c805014e6cc00840a165cf000014803008100c30045f4802a08007cf432f1080120804511001c1c804808005db01589c80180802c35000d6c80820801d210017b880264a68f400be03cf6000c0486360008c0231c8000a080a8b5000da480e6085d1870001e8804c08006530ab6308078085cb0f0001e080500810691002bc0800c0806f8f000788801e080037105ff84801c12a14c006e09c928001203bb3402320801733002850845808000e3079420802e084a97100024c808c0800d79144ba480060800b6f00b620800408001cf0143288002080ee49003ebc8072083439f00007080049f09a8002408002690077a0809e0804a89007c0c80e208008c3140d608024080059921c558804e,
  0x81b011000244805a08003290d02a08066080e09f00112c8006080a6f1005dc8806a08003e50fe3c480122e7370001ab6b064005408006fd01c1fc800a080004708001336110a1001401e6e80042080004908000650489ad000c24ac84007205f788009a0800a9300d6448072053e200048080026508f1f08032080696b00137c804c03726c00080847d9500029c8036051d78002e0800f0d05e11c80e608003f108004810073d101c602e38c021c12a8e4028a068d68011a0825c910001348028080246b001df4806e0800a4947f3a88006bace6c0028080055704f434803073a61c000e0912de1000020807608001bb0800355036bdd002a0800115a089608024045a08003e0801b3b000ba4807c080228503b2bc800ed92c880138019c58001c08027b30007e0809208017f5000e0c800a0806cc701cb18800e08035d50026ec806015b9d40018844f34001008011d72d852c804408068ff0023e480b208036f7001b308474,
  0x8093f7001d648042020ef800180803f3d005268800208004551860dc80a805135c00166853f8005408006b9568d40804a0800abd013ab48018aba244008a0800047080005306ebb9001608116b90002dc8024080832d000ef48018109af4002a49e750009c23485804e016fcc800c208089db000a0c800a082cec30002a0809808016a909b3f080240800bf500c1488034080004f08000655f538100aa43b5e40156080091d0095808024070cd80028149bc80062972a9c00de082a93500011880720bfbfb3000004801c1a856c002a08a68eb00001880360801999000f6c800cc67104004a0e6920000494b3d80084043530003e0851bb900002c802808012bf0022a480ba0802a1d0015f0801a474344007ca0716c01b2080152500a700810c080078d00d36883180b5b180204084a6e30001b08050d328b00040551a3000060802b2700c414808c13de84000c,
  0xca0f48001cb82d20002a080181300219c803c4d115c00260804a39001558806008030cb026ff8809608045410065848004032f4c00aa0fdb80008a08123730001cc818a0c1cf8003c190c2000080a6b10002a0800df30dad44822608f7900132083336b000654801e08004eb14f1908036034df4005608141410007a881a82f6cb8009c5f82f000500800e3b010630801e0b908c00786d2d4c0052526380003e08000f108001851331bd003c08024170007ac8060d6522c00160800511027ea0801a0800fb317e24480189724dc005a08036d1072ae880d00832d5f000078803c080006bab1cb0803e080052f06481c80a0082315f000abc827e0800e9b3f65d881622f1f44011e6ea438002a080009706d6bc807e08002f50b87e8809008003d1080051700559900500b949800660801fb5006bfc807e08aca0008408005f300d8e880c408002512accf08002080028102b3cc8058,
  0x80033b0186b0801e4779f40354080205f057f1c83ac0813283001cd4801808000a7016e248008b5ed1c009609924800c608024790033a4819e04f4e000284c9650002603a12c0076087438002a0802d49008c948006080023976f6f8800648e67c0006418f20004ecc300c0006087bba7000048802c08139190015a0802a02d6f400180801a7d00163480040812d2d0002c4808408150e90008ac80864bf8000010080014b02d5a080300802ae300cd80805608132af00036480a6080078b0224e881f208043a900b2ec800e84065800340800779002520804aa30d740066080127d0044c08004080030100c6d8802c0804409000fe080100807a57011c4080180800d4f00bbb0806008001bb080068300b25100a8080109d281700833c08002cf3ad1a8825802b908001e08000e30108248026080224f007c70802408008590e7b68801e029a5c00420e36980012033cdc00040819ee900018c8002,
  0x8b67400b608128a50002c8800a397e54003612d6c800540800043180f90801e029754004408583e70002bc801e3bb4b0001805afe0008a081e5cb00059c802a51ce4800121278640076080a18700061880260afef4000c01d5c40034158814003e08028df02db20804e08347cb0000748012080048b6915e0801e08000a73d115c800c07354400482c5fac003a080059909160880240e040000541f573801860801b6504d4fc834a08044170082e880d86ca8b800840800a750673008030080017b257ce0800c080123702a578800a08012af03c0cc80120814281000690802a080001766d32c81920805b2501612880425a281400c07d58e4002a0d7b800072080267b006d2c801a0e384800421a0414000c0811261000b2480587b2e74002a0a9848002a08001191c605c801e0802221001188803204933c004e0801db300d1488114,
  0x80b9e70009a080100800053080017f41ae41004408025e10821d88034080831b0006f080060802851015edc8012080033d0314a08036085853d000264802408a56b9000024802c08480a700016c806408001515e26fc80740800a130bc42c8070081077d004bb480f2080033702eca082ee085c9ff0000bc83780800f0b2f768c80400808e73000cfc804e080042d159138802a2a3e94002c073dcc002a0804115027da880180809b45003a28801026e1e8001e0804639003ffc803c6ff8c400720806ddb00d23080f608277cd000834800c08006f103e9ac80300801069003b4c802a0800167080051b01f7b9002a0800a819cc6e4800808001cf030c34801c0801d3900abcc801e080004f08000e51188c100e00803103010d80800a04d00400240800b9b47c6c4804401bcf40004a961dc00120800223009510808608001b109415c80780804897000404802e080363b02c718801e08ee54004e045cc0007208003fd23b5e4820a08098510033788254081e9550000a082ec08000e95aa7b88072,
  0x804bdf01d1c48318074d7400cc0803ec50018bc80102f7b64000c23ceec01280800119080038b011ee503ca08011591337d0802a0552e400682ae4a4001e08011a70e65d08024026d68000c08000f101af50800a08002bd08005ab0062c500f001c434002acf418800260800f310fb38c80280800c25004adc805c0898de30000448010080062320d3fc80200804021000ca4803008005bf005bf4801608051c100283880c808005290800751004d390010080950900ebf880024720ac005e0800035080004f055d89003c9737a0009c0800b7b03c438809e69115401bc08002d700590c85a6080058f007e0880341c7a00002a099594000609bee0000208010c905788c80c00af66c00100829a5300009c80542373840014050324001c03107400848a91a4003c08000ad9c9174804208008cb3df4d080201058b0001e080060d00251c800c0319f4002807302c002408016550037bc8032,
  0x83a4830000dc8028084697500012c802008063ef008dec80580803469002814803c427a3400120850701000060805a7a627400a208001071a8a88800808070a501dcd8800c4cf540004e46498c00e80802ce900899480c814e6b4013008017b3002e5c800e0a53f800163634a4005a08128cb001338801e0819115001be480540802ea30090b4801a08063eb0068b080585fbce0021805a650021c0800e27002e2880283b44c800ba08020e3009c54806e08000490b62d880fc5eaae0001c0801607135df8800c15f990003808227a5001060802e39afa400544fba4401d008142db0010b4815c08014bd0a0834803c53c35c00340633fc00020801b3b03d0a0800a080014b020034800613a880008a8eee94001810000437f75bc802a08003b302ea288072080071300a32c80a2641f400050024c2000540801a89206d988028080a0e50004088072080420500447c80c8,
  0x8012af01bb28800e3d4eb4000c080050b1577b48144080d7b30008cc80ae169fd00160080be27000e1080bc080163d001d6881620c1100100000480de080188500be88813e02e42c001c080107b05d534802a080485b0226b080480933c0001a22d1ac01a808026ad0572dc80560800eed03b0b0814a08008c300669480300bd377b000004800a081997f0004688078080599f027f48816aaf0a3c003a080bb3d00297080865ccec4000c12afc4002208043af003ee8801808003370a6a58803c08001e700c3c0808a08018d105f1cc80c608006a10021608050080007f76c48080b8080013d296af080aa080022301d3fc801e0800cc7064e8082aa080138b07f68c806e08a0100010080005321f1b0803c0804b2500a848805a0800773002d3c806e996e48003408014cb1869c080149bb228001008069bb001ae880020410140012080051706a1b0805208fcdbb00003c807a0a2fb80198080ffc700309882b00801f8506889880b6,
  0x10dfe80002030fa400300672c400786f0b2c0006080fa1300068880180b50b61000008804204a08c000c0800ce30027ec80d005bf44002a0800ad9025b4880020dbd640012080078b05474080220a983c009616383000380800f4d0e812080120802d65001cf480220a47480290080036d78add880520800b6f09be74812608b9cff0000188038080010d0ca5f8807203a15c004608001673c50e8823408016db20262081ce080472303fc3c80260801d21032308801e09231870000348060080517902b97c804208004a9008b8880180801cf9006728808a0800d8b0250ac8064613cd4005c0a8134000649013800760800f6b002f7c800602b9b0005608001eb025c248012080175d016e20804808024df0019f08012082a5f90000a4809a0801ca501633880d20602c4024608002c500a908803c2a0e70001e02220c00080801d5d001b5c804e0e1de800340803af3000540800c,
  0x8015492c4f1082940802eb105a78881500ebb58001e0846c610000a4800a080147106b8088114080017b0b1e10802408000c7276258800c08353fb0006f080440803e570005788058080080f0098b8803eda6d94001e23f1400064080004f47e4888030058cf80042a461e40018a33b5400200a380400820311a00050082ef0700028083ea08002390089a480943a023c006e242b880040080051b0099188012080305b0073d4800208000c5032e008018658bb000100873ea3000150805008145c90000d0804608002ef007764807408ab78500008c800408844c00500800577004ab4805e0810aa5000d688006095575b00000c8050080f599001a7482380800a6706609c814a0803dbb017bf8801e0ae51c00440897d7500008c80d60800a7b28b8b8801e08062db00057c806e0a850003a60812db50000fc805a0805c4d001b0080143f5c3800245639b0000606ab44003c0800d8d00aeec8142,
  0x80065b01e24080069f7adc0062080107955cf10803c0ca38800069b3b0400a0080dab3006534801e09b9d0000e0801d690510dc80420fe5d000181951a000303136c0003c08028bb009a888058361bd800ba09a29c000808002a122d3e480300800dd502114c805a08001390f3700805e01c7ac009e0aa8a8009c0c4ab002b8060320003a285cb4003805c08c00240805f47012b8c809a0802c0f00060082fc0cfea8013601d52c001208039b30007f8800808a9adb000098804004fa28010a080181d001c9480405f0754002408002e7d84b6c804a08058550003888016044d3c0012c0cfa80038401d2800100800d2d3e3418802408003714dba70803c10d9e80002080062b152a64800c01d9bc00ba08002b3030cc88192080038f08005b300ce5d020a08065ad003cb0806c080155f006038800a09a0440084080047f31044c8026,
  0x7ff50000140699980012b9ffd40006080006b080014b4faf7900220831663000264805047f26c005a080089f07205080245d5b18001e08238690000748018080eed500074c804c2a5de4002a0801bf70586b081340b280f10000088034080000b39ada080020800abd00a09480240800071080008908a61d001002685c00383788a400660817d2f00053880dc08003b32325c085fa08c7bad00002480de0806421008f10803808005955893a0800c0a1822b000008804c01e930000208004c7022a74800c0a06ac000c08242bd000554800409441d9000024802a080009d03c5a080a205367c00260801fbb005f5080121c5f4400520682680032097bbc005a0803901000d70804008001b708003f5023b5100080802507001b20805a080036d243d7c803c35aadc0048080149f0822ac806016240c00ee03cb58007e0800dfd021e04845c08268cd000744800e3e9c6800460807e2b00363c8030080033b2a18848006,
  0x80100f016170806c04ca58000608004190325a4804e0804efb00039080120805a2f002b5c8032383768003a082702b0000cc806002bca40006080003d0800101afa7a9003c080f79d000690801e080d84d0050dc800e413e88002e08001e708c15480181ad53400260967ad70000208048b39bf00004086cc65000048801e01e45c00e020746c035a16d7f801920800fd9001cf4800a0bce20004e07209c0026252db80004080749b000d508012080bafd0001a4801208b45c50000188036080253d03f8ac809620fe50008408f8a6700004880240800727100a40802c08007c9080085f0023a9000608001510afc1c80160804bdf0003f08038037ac000c43c8bf800500a62f800be11046c0086361970000472acf8007e430ee4000c08000e562bd1c8012080384100b2b0802a02826c0062182e8800ca0800239080044300bb45049e08012730a4298812803f4e8004c,
  0xba1ca4001e08002f909f4b080240ff138004a0ca2ac000c688d2400364cfa500052080068372e12480480acbcc004208004490046988050c192580004236cd0006207105c004e0804e1d0042b0811a080f595000514862e758ee0000c08053ff0002e8805a08001b7048d7480560802cdb01c7c880be051dec005c08008bf0048f4805a14b6400028055350003208035bf009fd480c4aaf2ec002a08000fb16e63080bc04e78800460993a0300000c800c0805e2100369c800e906aa8000408007db010bf080200351b0001e081fa870000dc8004080042501044c806c0800dc7004824803c64803c006208023290066f88004080002f08000490b0df100ba0928baf00003c8002080406d03b93880160801565005d5480140884263000044805a087604f0000b0812612aeec0144083eb690004f480d8080e95f004d2482e80801e4f0067cc81ce05fde00064037ff80024,
  0x29176400466461b800125a70bc006620b2d80020080010d00ec08811eb6a864002a01f57801220800a7f0023ec80240808f99006ab485340e806c01da387b20001c0a48c8001e08002b399ebec80480c28ec007e08012bf076f20803e0808db50013ac800608023a70015f8801e1e6f8c002e0809bcf00b94080300800397084ea0801408dfba3000058801608007eb002de480620484a8000ab5a66400082e480c0054080429d017eb48010029d24004e0829e6100024080900800089035a6080120803095000924803008583f7000114804a0800c77068468808408d26cb000080800408019b50010c88072080a4d500156c8030083e62300003c800c090cd47000024802a08076b501a148811653813c03280800049080040f0a0e9d00e40824be100039c82c611c6d8017e419484000208019ab0072e8803c08026cb00c68080760800eed016a1c80360804031008088802c37dbf00022,
  0x802fdd0008648014048d7c003008001c11828c480120802ec10007908024080480b000428801ed6558c00882535b4002ac75cd80014080006b0800269078d4100060c17c7d00000480640801ec70bb8fc8014af4e04009a05b4700098080218501a1e0837e1681fc0060081ddd100011c80e21f5360001808001191285b0800808009052370a080062d70f4002e1e628800603f50e800140801c1900f4108052113874003c08003e5003894804208004cf36a3b0800c08005ab1036c8809e128a6400f6080018d02d530821a0800283033d8c8096080095f0597f0806203e95402101121cc0294c8fd7c000603ede8000a08048f70023c48006080085f014a788012080064701152c803c08005d50dbdd48066ad54d0001808003fb036cc0801803c630005c305ea800520770dc0026bf2d1800be057d8c002008046030005a48106080023b03a3208026,
  0xb3404004c080783d000a14803e02a0a0001c0800dc7006d38802643513c001e0809355001de0801e0800c6d020a748024080042705462c8010080671f00c684805017906c00460f3cf000121ceb7c00500e6be400160800265013ce080144071f8003a080023927e5bc801a08042b50386b081ea157d94004a0800653003ec8800a080156700348c802a080dc0d005280803c080002b08003d10e7f1900bc092f24d0000108090310270002408001850749a880160800b8d03b9ac800c08337730005ac80620800fd90abd60803a060eac00320e3d5800f403f4e000660800337021834847008001b160728c80160803fdd001a58802a08016690088ec8008080a5df0088fc80940802c81039bac801e0805071009240802c082d9950000b8801e067c940042911888005e212f4c0006be8a2001b8083414700037081300802ce300cdb080240830581000348803e115cb4000c093574001c,
  0x85c8fd000204803c088299f0000fc80140be6b310000048042806b600064080015b0c82c8803208831d100004c8004ac02cc001208029870332e8805a0872abb00003c802a08000c508002cf07d401002408069650053b88108080078b1843c88038084da0b0000e880345fcc10000c7db4580038977008007c01c170012008012c1005cd08036080036d004d34800e119fa80040585e880050329fc800302f0a58005a0800e5d13075481ce07c8c80010080067f006348806e04001c029e0851d13000180804808008e9005af0804e08056d50272dc819e08e9df1000018807a080493700041c806002d49c009a08041f302ead080440812407000148804e08025f90158ec802808041cb008c64803e080094d019940809c0800047080004f08237900244759c0005a080f5b1001754801c0805e49005d54801e080004903ab1880960a87d40102815f8800c2080ad65000de480d00801231107f64811a4cde50042e,
  0x8012531ff3808102080023b080060700f2dd00c808011a70024ac801e08074b9000890807e089ed5500007c804c79ca64003608000610800097024751019e0801bbf01157480b08c839c03b80804d8d011db4802a0800f2510cd7080020800305014ca4809021e87c0034096dd400cc0cb604000e080417b01efb0809c434138007c0801f970022208048d440900020090110002408022db04f568808808001c100a7e881dc100008935e300801e0801c330059ec802a0547f0003c7aa368000a080bac1001c148056080052700d388802208002ef006f84802a08029210008a08194080038f00bfc88252020aa4011a01d6600004234f78002a0800e7d001734804a9d79f0006c552ce80010081610b000318804817c7a80008080562f002e288022aa8d3402d8081825d0006f480de5f1a88008a08010f10bb954800a884dc0002a01b1a4001a08050290127a8804c078120004e,
  0xdaa70002208002b37355c4801e08002e3036ed08014080443b002998806c0bfed0004c4a49d803544dbc5001f80801b4f053460800808006d904cb50800610d8ac00180801021002fcc81ae0c967801ced8c474000e08007d3003ec0802a071a3400180318140078885ea40018019b64001e0800bcf2102608070b3100000144117e8005a151f9400220494a0000e2a494c000c088724d00008c800c641b4c001c080059300378c802c080329907174c80961f005800180800edb002ae881300800851008ce8823c080089b007af0800a0802fcf000a74802462253c000808029a7094f2482f45c23f401620824d310000b880ac080051700a3208020080158f01d1e0803a04fc2c002a0697680020080624100e7288012080f2a7000304806a080007f080031d07c86100020800925060ff48064cf11c40096816438001408046330005008040,
  0x8051f702fcbc81420811b130031b085d608083d70001bc8008080176301aac48034080010d024ad4802408019c0014080a10f000334800c08019792127d4808208001a508002c5036fc100080800c7700bf90805808024df000600807a0801a21002fbc803a08025010e1768809009e7e2300001880300800c11001ab88008070208005a04ef8c002a05960000180803cf1000fb08018080044f018f20807801e4f0005e02a5340134d2fbcc0030083884007e08058ab00097080a6080021d0a20e4800208c4205000020816e0a4ee401c6133638004e2b71cc00142d06f4002a0800a8b16c82080300802e39000500802a08a88c0048080b309003bd480a60800d0f001ef082ca0946b9d00000c8032080ed1f000548805a02f2e40006019b68004e083fa6d00019c80360a0c5270000108012080003d08001c92308350028035e4400080803eef01121c802869485400480231cc00360809d5500da408038,
  0x275c4002a03c150005a0c01ec005a0822a5d00028880f0080049d02fe9880b00800943002bb8804008001d303e658800608000ef0800191048385003e080006b08000d30b2161000aa70e2c001803e0c400120ea7c8003e058bdc004608005db08005fb002bb10054503748012e19a53c00905044b401320803ec50063388016080657d00054c804e0f90600578084fefd000190805e085b4630000548044080690d0046e4801c0dfd040012041010000e08011ab00210480463b728800245f7a2000aa0800a9f78f68c81f80808e75000a1c801208004cf004b288034080275300075080a808002951d9ac0805c0800cbb002b78800c080d9f70062b0802201b5c400ae080025900fe708008080dd890053c08022080428500d11c80080e3dc4001008009f5030dd4801e081435d0003f080361c40c4000208014cb0110208064080102105cce8803c17aea0008a0e058c006e0818b590000d0807e,
  0xe16d0008408019b5035f48800a03429c004a2520e0005e8f859c001a080014b5c0b10804201c3540046080003d079860806c335628021808067cd001dc8813208000fb0e770c82020804ccd00501080500801bef000fd082fe085a72d00012c80320808a19000af0801808011a1003080806c01abe800be08002a50064bc804232d918002c08f0f000640832dcd0001f880120800f0d0b9ab480301ce89400a2080038f007440800208391b70005d480060801ce1000bb0802e086cac001e1a26c80072080ea19000204806e040138012c08537df00020081264b0e5400d81b1dfc017408036f700a474804008030fd00e4cc8026080011b01d2d0820a28bfc400f601dbf0003c080d50d0004888046ad75dc000e080a4930043f0809a0802ff5000624800c080004708001cd0c0e050020080014b020fec801c01dde400d4c4216c002e03fe8800965d60fc000c,
  0x49cdb8007e106dc40044080ae49000a84801e63489800249bb78000ac08835df000078803c080096b7640d08014080047f01fdd880660dab5402fe080002b08000470cffc103c202f4f400820806427000ac881bc0801ec70de3c0806e17833c002e0804ee9022308800e0b080c00105b37f4000e08008a5aea690805e0806b5f004464806e01dae8003c087f1b900002080220961e81000024803808035e701997c80060aeca0001c08010c1010278801e08002411df52c805a0c5ec800201f69e80018b743b800220800d0f0db77480382c08ac005e0800a99023478805608008ad00254c82d408001c901c8e4807e08006df002a7880020800301009344800c065d1400f004929401b408009c7ce2be481b20803161007c4080420958c400900804751000c5c80b210141800180800be1001c0880240800e27459fc0807208028490081b48038063434000a033b580044,
  0x800059214b48819a0803fe900067c801208013ed181a808028043410003608007e1065304803008089230004748090019d640006180000d136de8801e08002510291e4800c0801fd3031fd4804e26a318004e08000fb35c8748156080002f10590083381194b00064080152b0bd19880180877bd5000198802a086357b0000b480200859c3900005c80420804bdd01a3808064648078007e08066f500e994800e080463d0143e08048080615b0070d0800c0800f310024088064046c50001412f5c800120413d4005808023c900435c807a04024002e60800139136704822e08106510009d8802c08001f7021f40801808002cf0a02b0802a080111507e19480760ddb50002440d38800aa084b5e90000c4806c12c88c02fe31fb60005008065530027408004080010d677718800c0809a0001808004d5005fd08014078838002e081b29f0002ac80300801d35008a6c80260800b1b00dfc08004019c980018,
  0x8188c5000e6080300829c99000d40800a02355c00021e1298007c10dcd0001a4c372c010e084ee3b0000a0805808006490093f0806e07fd44025804f61c0070081b5ef00012c802a151bf00062121d4400280800dd3392c0480440847f930000d4800c063de400167791f0000c0348180056084fb95000104802a197f780016080009d023cdc8054080b9dd005cf480e0035a2c007808009a9003dc48106080044fb4e748808c073f1000be0823a6500014480240801039071994800e11cb10008808000e30148208036080157f00798c80da0cd340032a18b3cc0076080003d05b680802a08017f300299480240817edb00009c803608003553a294880384092f8006a08011f50a3d34802608016390055e8801c080004908000b3044bb1006e080345702b9e4801c080033d008274815e3858a0009c0508b8003c08001d3026470807204febc01260801bd9057a008094,
  0x8004490237448030080107b002074800408022bd0345b4801a08007eb001ed080a20801aa700493480b405709400640d4ea4003c08008f500369c801e9495a800da02915c00341000017db18fc805c080a8c10083e48114080217300b9cc803c083d8af0000ac836008007c30213448006080214f0101c88040a1518800e6080134f00ad44801c080092500ecf481040802c5900e0ec80040860cef0000cc8086080ef9b0003c880f40d8de000c024d3e00032a11be4001c080def5001d34808a31d0d0002c080f47f000508801c0800607cd7fa080620802c9300f8d4800a67b0d800300800469246978802c080017f00eff0807018183001940800e8f001d688106080013d08006d3014ab500a244dc18033608002090408248008080594d00286c80d20802a6b067468801221c35c003008004d50cfb8c80ba0b4ee0003a4d649c00c608002877d8f20800c2e09f800080800c6d0322a880a20803085023b0c808a,
  0x80326300dfe8800c02b180002e196224000c5f2e5400020800a7f0ae48880b408002a5069260804e08001cd0082dc801c9a2b4c002a09ed18001244574c000e08000e903b368803a080b7050006548080154f0c0022294a80003e0fc62c000408049e5001254806e492e20012c6a7a2801180800e3b049fc880a40a5af9500001084300800b5d0294308030167c7000207abd50001c08002c5201468802a0800e8f01257c80060802d0700cfa8803607293c000608003711926c08044039bd8002a38ca3400281800013140eec809008023630051fc80080800d6924c3d4806673af18007814e8b8001e0803cdf0007c4802e0812715000870802c0800a63008de8800a0800709019eb480aa43c39001147383b800de01c0f402e608003fd1bf96082340eca48010a081f98b00109c802888b81c00140800445343234804608e61f7000060801a,
  0x10b0bc0004b83aac001e080121f02e7d080241d779800200a1198000a08000c192136c80c608005770290b8802c07787000b80809d3d005520801808005bf021ff080740822a750000988052315d4400aa160d50003406e1a8006e08020630009f4849e0620b0028e22da2c002a083d6250000a080161d798400080801ab9003e44802201b2a0000e092aa8d0000448018ca1e0c004c08012bf02604c8048080015d080026b00b2d50044027cbc000c080c20300017c8058026b2c003608059f5016bf080240805213004698804a7d07ec006a0687c00054d90c680002080acf900023c800448a854006604d1c00048a83390004e08004270142bc8120c293c400320de73006880800259025620801849131000f80d1fc0004229a2e4005a1eaf48006408040250207c0809608002f92a8a54801802d3240026,
  0x8028d9086664811025438c01ec0807b37012f0484380804f63009dcc800608012af356650804808047e104a360803a081bfa100030c801e080156b1671f080482647e00026385f54015c2ab504000601add000be02efbc003608a3f9f000018802a080022d077c7c802a0805d13000480801e08008516f573c80660803071014598806008003cb0ea4988078064ed8002a0d4d240006080060d0a51c8801e08011c54526f4802a0801ee30017e880962099dc000208039b3001eb8808802551800480800f3164b4c880140803857005aa0809608002650fedbc80b217709000fe080025f179024803adb83a0005c08ba68004208024dd00187c81ae09a9f80104080031d005bc082940800bcb001528804c0802665012180806cadf5c80042023e44002c0804207002df4806408005b300510c80020801b5500110080c40800b2d52249880200800ab56b35a8813201b37c00b843b90c0008,
  0x8003133d596c801438176c00e8080011b080025901550500ae10542000ec5e08f8004e084f211000274803408010fd0036248054082fbb7000054800602de1000180801ea1001da080180cfc300036413bd4001e082e4fb0001388002080857b00b6fc801208003350106a0800608006a30cb164802a1000757087dc080fc02d2d80120080619100291880b44dfda002560886b810000cc839e08010f10029c8802e14481c000808001b1054a3c801008bad1b000054801e08be633000030801e080161b182b5c801e0801837112b488060080017501b288800c2f44e000b008268b5000340807808014333008b0813c08009eb03859880120802cb706d794802051d3dc011207f650008c945f88002a03aafc00180822d090001c4801008009ef0026ac80120b03d0004a657efc01840826a40036056aa800180d39f8000208018130045c480040811a250011c48018080800f001b0c800c,
  0x801459097d8c80120a08e80048460678002a0c97cc0012245e10003c0a5788003401e5100024c235080098080ae670003f8813eb272940532080116323557882ac02a6000008080084123c770800608006fb01de6c80822e75e0002c023798002e094e5ad00000c80200801223000f8c800408000291274ac804ad2287000160801e2b08889c8012328500002a080fa3f00012c800e0800dab06d1b0801c080bb9700139880480708a800260800e710143a480420800503095618806a0800b65002a248008081ee570000d480300800a6100a294800c70093c000a21a068002a481cd40036080033501d0e880060fbea4001a08049730007a8802220c2d400ea0800359013590817c937988041208004cf05c01c802a0805639000900800808500bd000050809608004072c7a7c80180c29c37000004805e08e69b3000018803e0e3a94003c69d8f40058,
  0x41d7800087c0f880094207e40002c0801cb700bfd8800a080014b18681c803e08011f512f9388004500670001808020ed01a3a080080237d00022082874700062480080803af3003f04806c11275400340bf3340132811ff8000c0800089023a00800c0801cb513db088050080b053000328800c0800cf73809b0805e14c7e4003e0807c070052588030080064d002a68801e43453400700829a3d0001a4800201b178006a08018eb269fac800e084248003a0803d91009c5480d414113c000c080150502fa8c825c0ad1b4002008079af00562c800a08000530b85d880fc08006f70321f0824008002ef005b50802a08004fd0131dc80507e0be4001e080045d0038e080c008016190114a080480800f31006410803c0800d01002038805408007e10030b0800ad7ddec00680800a39007ff480ca080640901f3f8803008021fb006df8800c080017b0b8680803008010870035a08020080011b0e4be08012,
  0x5272c005808db7c00260800065148778803a0800115080017f05109d001ec268f80024080145917a8a08006241fbc003ed8ca5800760800223529e3c80120800119072048802a08023f9000654803608408470000d88044030640004608065a1005b5c816a0a2ce00100080021d01c7a08048080006d08000c755e031007e50d1bc014007c37c047837557c0012052bc0008602ccfc001208000b50e9470807008012bf000f30802c0b9ab8000c0804b4900334080720802c41005fcc8030080009708001910d19cd003c0809bcb001634804814c444001c0800a61005e14801208006410034088098100008b8aae28801e61a4ec0016080010f0800167074d0100440800185048c08806a080154900c4bc802008f35e9000014803a07a3d0008485f54800360aabd400740800ec30a706c8034cbf10c003c0b1eac06004c284c001a08002ab923f80806c08000bf09a4c8802a083aabf0002ec80ee,
  0x13821400060236180034064fb000600800b2d0280b080b49322f8001e25f89c0048066a440066205d7000324251ec005260af980030080134f012f18804e080c9bf0037148188080139300355480a80804bd9008e6c816c03cc24022208007c9006630804e055f440002080130d097db080286d1dc0000c08108d9002e38801a77e2f4000608026dd0cbc98800a4fbbdc00504ba904002e09efe800540e0250003c080041b09ffa8809609c6e4900000c802408531a300012c80a41f9b64001808cb29f00007c80240800c95002234805406de64002a080008b08000970931e900040802ba3001f8080e6143614054c0803a5b00097480b4086e30900015482881100d4000409e58c100000c800614a33000381284e0000a766a940054080c659001adc803608302800081272580040080187705ae58803602f9340074,
  0x80263503a360802e2ce494000e529048002e08009071d757c80507fc98401600816fc90003b480da04cec80528044908000a080201b092e14801408065ad00823c80646147fc004401c004002e46608000420800b9301593c800208167b3002ae880de0806a3700023c800a0805ed9011088804e08076b7001b54801a01aa08007e01a27c001019e11400660947d0009c0805d95006fa8806808189ef001f78803408000e903c60080720a2024000e0809bb700950080a62ff61c0042080169f0075f0803008020fb008a30809c0446e80006036ffc007408009a9034f1c8030080329f0110cc800c01c7b4009408099e50002dc802c08021e90ef474803c13a6fc00e80801d21087b6480541ccdc400e6081127f002bf083a208004bd00c784804083cd3c004e155e50003e768cf402be0803cc701a558801c3fefa00026080118101bb0c8018,
  0x80777100071480260858235000028805a7b2a64005a29e870001c13dad8004202301c004a05aee0000a08001b716a64c801e0778b000240807f5b000df88006047874002c0810f3f000b5c80f038a4cc004008003d101f704807a08001a500aeb0804810bf4000661c3f34000a0800fb50c28e08006080279d030f84800208006077d1b50804209cc1c0028080a29b005ae48060080341902103c800e0801a4d0168e0805208039fb001734801e0800035080013738f04100027b6d04001cd4c9ac0098080448301c32480ac0800815007854823409e280d00000c805c0aca4400fa08013930046c883a402b3a0008a26bed4000a080161b00d54880ea08111970011ac802c0800119080023b0862950006019e40001e038bac003c08bbac000a07612800ae081bd5d000114802c02179c00100806fbb00339c802a40a3d001266509ac002608018ad018298800c,
  0xbf3ee700000480ca032ca0000808207cd0000d080601e373000ea0801e0b001184800c0c774401a27aaea0020a3a242c00ba08146a10014288012080038f2b65fc819209abf000682d29c001a21f7db401ec080035906c8dc804a0931f000160801ebb05391c801201a340002a08218390003fc801e08242350000f080080802e03083320802a0800095025f94800a08017f500c288801208e824000e5d564800120800dd3007ef4801e0800bcfa160a8802a080229d0205dc80580800305387cb48002042af000120808f6500107c8016083edd90000c080380800c9100683080340800a490029b8800c086b0930000308008080f0d3000140803cadff4800960813c99002684805a974708000c0802135055bb080e4081bcb3000b18806c0804115003a908048080068545ef208046037a64003e080cabb000748804c08bf80005c0802383000ed88064080138107080085ccd28f0801a2,
  0x80511700fd988008c89698000a6a245c006601f9c800266550dc007c08035ef04e7d480120758a000260800e7500299c8070080015d00fd5c80d223bef0001eb8d1fc04b208603ad0001f0804e076cdc01b01502ec000601ceb8004861b86800160800c830235a4803e087a30010877672000400800b93065fa08050358840003401f3080024080080500393080960800277007134803e080beb7000688801612495c000e02752000a008015c1006de0803c0809da500289880722cd834009828061c02980732cc0114080afab00129c80c614931001ca081fe4700035c813e1f34e000062d17a4002e29d0d8001e4a04fc00080dc5c40016078f0000a20627fc007e08000e3839940800208001cf3159ac80c6080c37f0008f0806a080166d000a44800e0800223056e40807e080086905c03c80a8,
  0x6ab30c004808003df067104817a0802969004d28806c04c680002c19b6980036b89e4c000409b46c0012080039713803080200801e2f0367f08088039b40004235fb1400440800bf50097c4806008527cb0003748052080023b015bd08002080f6cb00121c804e24103000040800c95070c0880607bb448006202242c0036608db800306ef8e8003a09f9e40050100005915ab6480c008008e138a25c82640579c402261f3b30045203d24c00040f04a4005a082d0cb000450805c09e2b800108d6558000e080015d03b944802419bfa4001c654054003c080007108000b507200d002c0807b3b00680c80520808819002958802c08089ef00121080280800c25019ec0801e0807d770011ac8036080db73000c78809204fb7400a2080472f000af0803408001c907dd188006080673101be4c8018080004f04740c8006082c2930001808056085200700014c802e,
  0x8006230129908008034d000052363504001e08000c508000e90a4ca100120800455015e64801408010a50a2fbc8016413088005c0ad1700028080092f00192080180800d3d09be50812c08252b90001c8805621628c00b40802e0d000df4819e02c2280004080044f20acc0809c080006d035f2880b0080a1c3001708802e02a15c004e0800065036ff080181023000014acd368006a093aa4007e09149170000488120080314b0005e881f40329e0010008003c70046e08050080259f003040811808000a30179708048080092311aa8080e0415e40000669d5ac00e8628ee4003808016150095e4802e01a2f800b008006fd0076e8800a1ca8a400120815aab000180801408005b300c2f8800c08001cf010f408076083226f0004a480b070927400762219e80038080195b00189880180800bc3034718801c45fab0005408001a35ce6c880ce08984bb000064840e4a2790027a,
  0x88591f000078807a0801a3500289480585a560400da0828ec5000130804c0800067080026504d98901a4a54350000e42398c000c052634000c4fc85c000a161c1000121da3e4006c84705c00541dfa3c00921c4d680016080364f03ab248096a14a5000bc1d12d801a874f7d803e008e568000a07077c00084492e4004c080089f0043d480060a3260003c0ef388000e08003f5142504802a617b2800041d06d0001e02291400360810181002cb880cc569bb000440c9a1800fc091f27f0000108012080040f0ba43c80fa0831e8f000168800819b7d800e235601c00120846bbf000120808c01d078003412b1600018117f3000842810b80026221a44047a080471700036880240875f5b0000a0800c45b4e8000a0ac45fb00000c800c080c307000d1480300804f49002e148096,
  0x8083d500feb88098080003d107a98819c02d9f0006e1596c400640813fbd002ab48020c459ec00100802be7006e64803c2925fc004e17377801560fa104015c0801e0b000ad4838a080049d7ccb008014081e64d00167880240212f000941000061a0fba8802c2456f000240800463337c58804808000e913b39880c6084c5610000748130080016f08002090145d5003e080026900adf080760f338400020800b0301ada080284817d000446df828003a080130d0030fc801206d6b0004a0805453002b64803008027b3010e14806608102bf0008f080480798a0003a6809f400441000047d9d3fc8052081f7bf00018080240801f9100cf7880f2377684057c41822c00649df62c00140e600c001c0980ac00b60803c5b0023f880ba087c8fb000064804641dd6800660af55400240804ecd00ae3c802a08000bf02d1e0801408008330d8fb8801c080d9a9001200800c,
  0x800c5b0e30a88004080131916f410804208003f5003b4c800e5c3830009c080010f115198804e4fe664005a080c07d009bd882340800f25000f20801602517c00f80800e950019cc80160800493004e1885b408450350000d0803a080148d000b1c80266f46900070080edfb000270800c080028100781880422131bc003c08002c538951480660801357181d108026080abb9001784801c080023b01ee7c8006080001f08001f30852610012080312100075c80560d3b50009a1d217c006e080125330ac40803025dd20001c34c608005045f338005201997400a43c642403c60801f75012c50801608f5c9f000054808a080003d264990800c08006552c3c2880f608073ab000abc800e08199d500011080a801a4a0002a4cde64011a1c91380012080018d1adb2c801c0861f310000b4802c27243400103a70dc002608013c3049a788010080010d10b798803c080285d000f60801208007610a84148042,
  0x8001c11976888042080008302e914801403ec74001e0801e4d002c6080160f1f5c0008087222f00017c801208000ef0800107021ec100ac0800823509bc880a83d11d8001808016d31f5e58800608001b1080024b08994d00660813fdb0000f0800803f380013256590c01780800c910093e4800e1dd5f000400800d850038d0806064aa3000780d4fa000b0046280050808023a705d030800c627f780036080258101a0648042080158f0018d88026080d6ed001924806ad50af800180800edb0289688024080166900b4908038a869200018080092505b930800448f5e8000c080021d01077080547015f8003c08005ad378bd0804a085d5ff00020c801e08016f70009e0801e25bd3400720801069106700801c08019fd021c7880080800b2d1129a8809a05d92400667d815800740e56f000520a0c14001e0800269104f70801a05b7ec004008ee6c00063a5090005c,
  0x80005308002cf08442100420800955027fe4803608013af005670802a08023d5001074809c08538c300030c801e08010391322e880140800c830035c0808a0801b05000a7c80a293c44800f408007bb00390080543dac28028a176534000670aca800040800fa7018ed0800c48523800b4027510008a080026b063474803608652790000308476d1b36c00b2299220006601bc54006820af8c00221bfc00004284d29c002c08017f303f884803c01c30c00061635e00010080044302028080141d9cf8003606505c000c8a550c00280806ccb00b964809851c68c0012080016f01fbd08082044bec004a08beb800100806113010ba8803e3cac34009c38cc9c00521f22a001ce0224c4007e542c58002c9bb3d0001291cd3c002a266d88034808040f900071881f2080832d00959c802207a400003c,
  0x806e030026848072597cc801680cbff800462ce884001a12eaf80004081165f002f10801208003b901b29480302580b4002a06ce28002064cb58005408000ad08003c7019f91000a41ee540060081095b00060c801e080245f07c20080a808008a561f050818c08483c70003a88132113afc017c08004cf088b8c806008161a1001784802204d3e8005a6fd4c4003008010a5028704805a08001190227d0800208008f5020b6c8024080c4d300026c800408021d704d25c801e0800481008820802c692b88007e0800737005bfc8022080425500acc8801a0fbad4003a0813a3f000ea0805a08000df08007d3018f3d004408004450058fc80180800e5d03c8b4802208006f70086708110056ef001ec08016af10c0a8827608019ab001844800a100b18000202277400a8080085986b87c80529d380001e806047001860805e73005c8c801208008dd00190080160803bad000b1c8056080438d0016b88004,
  0x80156b0011f88004080188f00bbe0806c080c64f0012d8802a08013070057b4800627a3f8002001ef68002e0890bdd0000248036039de00002080348100092c80220856e81000318805c080021d01b3a080220801025007eb4801a0800a7b00516880d20792d401800867a6f00012481d208030b90398a081b8080134500fcd080480809085000ee0814208000d309f7d4808089b7fc00dc08004eb00b10c80123a890000360800e3509adac80260650480016879e1c001408005f300d09c802204617000f264b734003608bd011000020801008006a1005640804e3ee56c015e030b6800d807b668005892b6c800084a1cf800340800185a388d080aa084d240264057aac00ba58fe8001a20800a130119dc8098080356f0025e48082082216300007880120bc1fc00140c5bb4002e080011b015ba0801808026f500ac50802a5f97cc00a82223b40020,
  0x2a7c1c00460801cc90221b880de0869b410001a48302267fc8008211e3ec002a08000e33ade808002a8577c0058081e313000d148038080264b00102480460801115247470802a08007cd0030fc80f208004c7016688807e2078d400d6080021d02fe5081ec0800fa10016c88036080a28b00165c806e0866b870001108028080015b5b0380801e08cf9d900002480380465f4001208007bb07aab0802e0f5094002c220a0c003c2ffb6c00240801c8108fd44808408005e7006f2c83ca08014a1006ea0800808004a9015070800c075878004e3ab224004c160284003808113950004c480220801ad50213f080261de70c00060226b8002208761710001bc8006080088300aea8803e01d614003a03349801280801021003ec8822c0800035548a30800e0800427004f94800a08006bb01ea20801409df3f900000880600803ba5009f88800a2b24ec004e08029e9046ea8802008108800f0,
  0x2c8bc007809801c00080801b55000fa4800a063360003e080370703d96482be10d97802e21c17f400d0080064900f444812e0809df10009388012087ae9d00009480100803367004a04800e660838002404e680005818da100102085c48f00012c80080276040106080036d0077108084034ae800020800a936a508c800a077bb00072ce33ac0024080006d036804803204e500002e0801aa700f924806cbb70ac001e030e7000180c86a0000207ed040046084b88f00015080b40a61b8025e0800a1f026b7480fe15b6f002fe0801f1b080afc802a0800b5105efe0801e082216b0001ec800c0805c33015e1c801a20a23800123431bc001e0800dc7002128804202b51c001007f7c4003208004b10056908090080565f00077080b23d82ac002008104bd00548c80420814075000de8806c0609700024989e480072,
  0x80116302c7dc807e0b6a58001e080157f001cac803c0c5e54006c080052700bbc4802a0a2878006608027d101ab64803a080076d174468814c08001b1015c40800a08026c306690c8008027c2c0022080002f080013777d949000e080062b0126dc804c0804e0500060c800e0842a0f00023880363dc394004c08088d300528c8024080197901a64c80a4080587b0014d480f60b3878019809a078002e08002dd077ff480960800d3f002e50801805af6000c008dcd9900006080c8080012508001fd113631001c024f7800560d576c00960800685004d00800608115e70002cc80460803091001b18800e07339c00f60802ff900142080543ad0c802f4080913d004210801c0800dd300607880569bb604009c0b1fa400103a659c000c08222a300018c801e080017b00a5c08044027ad80028080103f0056b880f008411b900016880b60f75dc00100800a6f01b4ec80181b2eec001e0801e1301d7f0804e,
  0x483cc027808622970000c4801e083bc33000670804608058f9000d8c804a0804c6700199080520805383001d4c805c02e79c003c0218bc0028080f1b7000ccc8002312d7800100800b652072b8801808003d71e5808806eb9eae4006a929a78007a080f87b005f2c80240800e4b002f5480180803457001dd4802408003c74586ec804c7047b4006e0800f4f006940819675f4a401e215fcd001720807af900569480e41408d4000839c6ac000c081458b003674804e9b4fe0007c0801591004758806e08011e72b0d4480120800829001b0881a8080127100a1e880e4080890b000bd0804808018d1002640805408015110481c8802c080358f0110c0804c2f4228005a8d2db400de0833dc7000348806c823e60000e080282100203c800608227e30001e880100800bb9652d58802c080005314dbc0803c1046a8002a0800df30190b4805a0835c8d000140801c1fbc4804c4080029311db808006,
  0x800e3b01d7b480021b8a10008a08015110c4ffc804c0804859010944801a0a513001da0232cc0010037a340006080026500eb50807a08001b1040e2c817406969400240801dd700df84807608dbe5d000060807201dae4001203013800120802b9900057c801801c0a4003208002bd959f608034080ee7b0004c8803808062ff001a68873e0800db7001b14801c718d340008080fa430018c4807808145c70002bc8004343b0c00260800abdc37780800a08011a51492748096080cf9d0060c0802005ea0000580807973005fd08002075c4400e2080650b00025880bc8293f000660802f6f0099ac800c9bb5c4001c1a8efc005a08000b50812408044080247f0068988040b883a8008404c170008a029e5c00060802fdd01bed0803822d920004203d41400725f7e980042033eb400302ee7ac003651eb8801480800853001ab882be,
  0x8009fd0116ac80bc61bcac046c080051100704480080811e93000394804898362c00960840ca500028080042c3b38005a080083303bb74801408038990085f4800a27c1c80044080130d002500802a01b5fc009a080a98b00a1288222080468b0004d4800608029bf0810d8802a08000e908003b301389d0006563d78004a080127d0a6dbc8042032bf0001608043e70137f480260808dcb000ce8804808005950238e880720800e75048a4c807e08044db04152880a204ed3c007e02bd98002e504264003c08003a10547148030070c2c00a803168c0144081b7d900024c82c63a8170004e0e4eb40042080a22f0011f0804208539750001fc804c080c45700297c804e08263b9000228805a8231940072025c80001408141f50025b88016080db67005a24808610a3e0005208005571c578c80fe08015c1003080821608205af000134802a17a70000c6087d54002e971b380012,
  0x1cb30005c2a3e68002e08000ad08001eb0463d5004802e044002a2a0a38007e266a240278081c6d5000874824c080138700493481ce080d8bf00054880300800955003548802aa37d9400a0080135d04f83c8012080009d080012502e681006c4fc39800421053b4001e08080650004988012082eead00042c8026124eb8001c0803085012b40804215977400060800c5b00465080900801f8501947080121b720c004e08068d700771080ae080051b206cac80248eeb1c00086115e40024136ed40004081635b0009cc80320814b0f00021880ae08006a300e044817208005c92e9a88808008184c70002f880a006f1f803361d74d4013408058270002e4803622c168004e08004fd007cdc80302bbfc400160800be9054780805a080293f0033fc8002080043f066598804001e108000c47f310004a04f87400040f3e04004a130a0000780803cf7029930803a,
  0x39698002a02e09c00d2080040901a4b08148524f400020be71800028080065b013b908026317c5c00640805111006144800c07ab2c0006836478000c081e04d0001e0802c086d3c30000f8802408018fd0215c080ae081941b00103c803608275d5000088811e0cf8c40168081ec5f0008c481b608006ad225c00803c080009508005ab029b69007e08003df0386ac8098080e98f0018c4846021cfb4003208039dd01df38802a76d59c0034cd5444000808069290099f48048048c7c004044ff64004a0767a8002e0800151029b148002149f38008a74e86400227d0b500020097c39f00001080a808011c5009e80801e78551c000c080008908002e7032055001e0814c810000b080101a8830000201d29c001206bd2800a2080ede500013480d048ea540036081bf8b000a988012081ade300135c8074080121f088f9480d808069c50036f48006634f700070,
  0x39273c0084080038b02cb8c80e07275340058234b9400c0080079d018a8c80240807d1b00369c80260800ed1014350804c0803a870032e8803808072d7000b1880520beb8401160801349032bb882f89e6bc800a40b53a0003a530154005008053450012ec801206beb8001c1fee7000420800a8ba8a26c8072092ea2f00001880027dd304000c080028125643c802e08006d9004770802a0800f7f0409d481880a450401ba08002e7017568806e04420c002209783c7000018807802e5d80002080078b1af3ec801c08008690a9fd4801401d6ec000c07aecc008a0434f8009a08000b508001af155f4d001208002f56cf0c0812008013f30c0f00816408005db07c52882ac05e4e0016e07211c0018080119b000cec80ac08001bb020bd4800e1084a000240800269012cc88046080006509e034805408001f3012b948006107e0800181b55c800187603380098,
  0x80006d08000e503e389001e203b8c009615fde0002a0800949090b64804e03231000e6080add50091e4848403a29c012008002510176648002033038004eb011b40030193bc4002a66c0680058039fa80014080101f072f10805808011d712fb40800228a9740028080718300dee4800c080107b0033848014081e97f000be480280800d21610dc480060802ecd00def080480288c0000c101538003c180000b5d1c50809808010a3245d8080640d79e800fe0800151021d3c80de37190001da083aaf3000404804e2845f0005808005c9007800805a08004a91e16448098094d6c00f00805d170112fc81201dbdfc019e02704000780800d87001870801e086bc750000c480045d7164001808000677005cc80120c0eb8001e080051b00ad34806c08018670abce48072019bc000a20800c5f020e1481260802e250005d0802c080006d080010f021a59001c080281f000d208012,
  0xe20ec0122080156b0b2ab080220801b6502058c800c080090700189c803c08015cd000c6c80260806871003cd0803c09f1ec3000008801e02a874000a08003a908004fd004f99000e794b94004258dca800241229e0000664715c003a01a16000020801a872177bc804808010c1016c3480781bed0400ee081b2a7000b40804a01dfa400c61475200118080015d214bf08092080155f07cdb4800a08156bb000138807a08019b1016814806c08162070018448078662a44002208000c508004a90141490020080358d00a148803c080276b07c5808028080082700831080440800449006ae8844e01a2ec005608009fd0030208082045bdc006806817c00e20800241080036d008a49000cc77f1000120800175043fbc80440c7eec000c080705700643c80900804a3902e37c805e04d9100050029290000a2e142400a408052ab009fdc804e0800c5f026f9881b0050c3800240801c2b0052108064,
  0x80561700051c803808010b1002b4c80d83ac2dc00220cd6c800241b3cf0018215836c00ee080046908fc10802412d5780006ab9fb4000c226bb401ca052b7000768b308c000e0262d8003002af58004808006a1014698802808003970358c8856004c9b800044ffc80009204482400520800ac11affb880807ef238003625a23c00c608117d10001408022081e76300045c800608030cb03615080a8080032903b5e08066051edc000e9073e8003c080118d001b4080cc0832e03000158802a0811ff9000244807008058a301425c80020819507000310801e15e7ec006a08000590da520802c0801f75001b38804c0800a8b09e250802608002575c413c804c0800649003b34806c0805d5b00261c8138057ce400ae08003b900c888804a5cd3640048049e2c005a08019a9001c3080420801279000e9c80a204745800b208062db0003fc83d8,
  0x80341300050080161818cc00380815f7f0007cc801050f214000e080348107964880b4080382104174080640802d1f000c78814008009352c5a6880843bb690001c0a1e08020c08799f3000020807e5e6de403e29a82a000669fc5c400e00838be100016c8034080002f94b09c8012081023d00073880aad1bae4000c080529d0082b480ac080009d0229a4800c096aff900000c80320221680022080a4ef00426c802a0850f390000f0802cbb12d8007e084f4400a208000fb080046904bf6901480800c0b051e2881980802329003a388038d3502800780805cbf00042881183736f8005408003ad0571e080fc080ca690031388110085009f0002188034560ee0003808d09c30000508004d06c980036353de400020800b2301b058801608003771823948080035da402e60800665049f8080b667e8d400c60a4338007ed0583c00405da38c00380b73a870000048040,
  0x80013301126c805e0a7cd0000202a094000c01ae94002e080009717dfa880200802c9f005a2880400800fad002118803608008bd0287f4802a06d128004e080167500144c800e0816b83000560801e0800bb92832ec803c084e96d00016480120f9b78003c08033a3001e50808a21e27c004808002ab01d07480281000125355674801e64e060002c0801ddb01c16880460829d1d0001748062070da8002408536ef000070802a08001bb00db4c80a8080020901333c80fa0804ded018b888036120aa4004e080153702f850802c08001b7080028d01fa390046035d9c007408b3eb700001480160800191017358802408ad911000030805c080071f020a0880820800593090894828808002e700df74823a20e35002184a91e0004c0a0b1800a402708000188459b000100808ab30003f08012080da9f000a44800c080049305340c80620853d000c6080184900292c80186ad4040076080010d0814088044,
  0x812fc100193c804e1bc23000060822997000f1c802801a3dc00120cd2900062080032b0220248018036bec005808041f903411c80380803b59005764803608003df0820d080520813aed001a4c8092229138002808204bb00034880ae1a8ecc007808becc00e40562a400980801c81006f1481da0939a002320820af500012c80440800dab476944809004d2e4002a08031db002fc0803a08058ff0189248060080064700f7ec82000800c8904315c8048085c3e300028480127cb0c8001e097cfc000a0ed73800720800083246dd4800e1bddc8002409e5400010a21020000e08000df02dc7c802208000a7095ac0806e08129d90032cc811203294000380806a37008f5080b806bca0001208001cf00c59480320692f8005a080009508003b3023015010c08007d37a660481f8089874013e08062e900096083aa080011b08002f501cabd00160806f9b0014a0802628117c0024,
  0x3dab080012028d4c004a08f1ea1000020801e21200c001c0805a3b003b4c805c0805ea50176d48006081ad3b000088800c08007bb0055f08094657918001408044450009808034080061f02f5f8800e093a68d00001c80460800dfd11ce50803608213a30000e480201561fc01cc07fa94000e36be7000ba01b904003a03e89802a0084755500007881740804061002a008230083f0e50000e0801079c08000b40a9d88000c080033d146400806805f5d00006080479900cbd4801e080c88f000938800408059570019e0802c0865ab90000f88018080a3e1000428801c08000470d476080bcd957780082376044009c08155b9001e24800e148f10000641eebc0024080574d0005b4808e2935e0003e0801d7d09721c806a080001108000efa36bf1003e080363b0417dc803c080010d03108480be08000830d8d20825808906c70000308008080153d0191e084ba08046c900201c8036094f80001a,
  0x8044db00ca2080500800cb50083008034223c98009214887c00940a2935700000c803e22c450001c09504d3000018803e08007eb9011548018700834005e054ed0001e081744010a04546000f601f75c01ba080002f06468080600801b7f001ec0801408010f1434f08804601a634001e0806fcd0015f08020080429d02d910803408252af000108810a88eaf4013208008f9010b7082b80800da30b1bc0800a8fb68c000e08e4ad3000010801c08f47800061ddbdc00240a24bc004208003f15d570080080800191058910807e3204dc0060081d44900010480580e9fc4002408010a3001e6c80060cb6100018080b903008a00803608002f5005acc80146a4b64000a0330780104926450001608003597d8d7c8036a6a6b8001a080074b050924827a03807001ee0d7804022c0805d5500063c80260b6810000a08069010003248012,
  0x9257800010081d4cb00102080cc220968000683f15400560802dc5000a10803c08002e7d3e148868475bab000121154a4001e080e71700145080400800e27002f70800651660c00840823ced00033c807803ec94000608000494135e0807e0802a55000d14806881e3140090080008301e4dc803008057a1009ca48052080121f0041d0801e0f0c0c003084e8740066080020900a5a8801a0427e4006008045af01a4f480040800e09174edc802439537c00060de918003608000714422cc80180801d09005b7480ce0800d2d139f40807c080015b13a3e8802a34407c004e0803b0300df38802a08000bfc7b0b48062080e37d0004c0807c082177f000378828a0800b57215a04839a033d80011601f78c012a028500004866bc10004208006d928e774802008006551815dc800c0305740046020628000c08001eb080020b00ce11002c091a680078080576d0003688004,
  0xa84800048080d84d0005d0804827db6003600804c0d02df608306080564d00044481aa156b4000660722f4007a0802c4100068080300551e0000c0808b070001a8801208004b101ce1c803030cd54004208007f70044008010080036d004920802a204b04002a080007f080045d0285a900321542a400360801cf9045298800a080972b0025d480240803509088c44808a09b658001a05329c00840ef074000a08009d953833880d408037a3000e00801e081b29500063480fa08002e727a59081fa082140f0001e4803c079724010edaeca8031008038dd0393488006ac5714001a06a148001208037d501df0c8076437268000e08000ef03fd84802e0800107051360802a0801645013aac80300800eb70042cc800e080543b003370806001f63000ae0800115080012503e03d00421503b00028080385300a6e0800c08003df23ec38800c080024b081b1080682b7f20005e0800427471edc8032,
  0x939f7b000018808432d060015c08000f101306880260802345000884800a080083f00bdd8803c080a65d00537080200801d9905f1b080480809d150022408022080024b0096e480a20d5a98002c0800ae74b88a08010080a1c3008ac080660805eaf014ed4802008905810000d4804629c5080008459668004e01f5a4009a08001c926a85880fe1ead740054335d64003a08002f9018150806e6011840168258bcc0504a5932c002e080504502e0e08002c32f5c0064046e5400200800a3d002254805e0804a03001c38807e956c7c00300887665000084803004da6c00660422d0002a08013690011dc802c08062d5000544806003383c001008037f1004254807208000c1033d20802448a2d800308993b8006008000d30203888026a2922c008e0aed50000e0965c2f00002c802408058d3007eec801086388c0104cc716c004e08000591aacb88034,
  0x80024108002b303765d001208015b50017e880a208917f500002480260801241010568802a3be48400124a128000940810283003af8826608d88c000a0800853080bc8802a0800293008904804a08022750314908046081801100129c803208039010260e080220824abb00008480260800fb30046f080e80800f4700d74080020807f1300593c802e08010a32c2fe08036080061f002a0c8422080016f0b0e70816e291104001e080037383a4e88016080082902b05c803208019c70dac788034080236b00afe0807408308c3000128802808e3339000018805009978800287a1af8002a0800191203ba4807a3a5a10001c03b6280044d7bcf0007e38626401025eb110003a08011fb0187a4800c0800d7900186c80d208214a90000c0802a08007272060f4801808000e3103cbc8006082d1b10007b08024141d38003201976c00120801615001060800a08020b913830c800c1b2a2400cc0800d8d002ab48036080bd61001bf08144,
  0x801fe7124cec8084080074f00defc8012be2a80005c0804ac3000d5880d88dbf98028008008f500cc78800e0ccd3c001e0800241013b40804c6b78e80042081bb2d00023480264d598801181e5e08001208031910120fc80260e1a480040085782f0001c8800808016e501ce08807208016d300c05c815408062dd00930c826a01ed380056080102506c15480480800ed51192ac80489a67b40042080156b00ffb88046032e1400980800dab00256c80641c0d0400ea0487e0005408003b300e5988042082644011611367800760805deb00e4fc81ac4b3e3c0010390a5c000608000c5250968805c023360001208076f10044fc80121e4688001e0800a490151cc80820800ed104d9e880180c28c8000c08027a705e9508056083283d000154800a9ef7f000980800aed15f62080ca0801cf900addc822438d02c02e0b161bc0056080099b0195588076,
  0x9a9998006673ef9c004a2c178800420ca88c02c8080052f0040a4807a35d580036c080e0d70001b881e4080048b7ce4e080120e163c004e080401b02bf20800e08000493e84d48004056cf4000eaf1960003409a6629000018800e02012c001e083e61d000260801013320000140801ad50061b8800a08039bf0067bc804a20d89000602d991000f00800b470024d080940800dab01009880ba881ebc005003a9ac000a73d4c000921848440018c954f4009a08199610000d8810e08000710621cc801a0802e9d017108802e08011f5000c8484f408042610009d480a605f2380018063af8004e03c30c001409937c00fc0800301cc5a1480340802ce100131480080808c7b004604800610f618002e17223c0008081a85d00016c80964fbb50001e0291340030550384007868cedc012a0800a750df47080a2,
  0x1babc4001eaae6d8003605e744001624dc8000240802c81001ab88036080056500cce480140c02c1f000004806a080003d88ae50806808026d50ead0080880802f6f000ff081a421748804040806c2b000ca0809a0802173004b6c801e100000d080003522c6b1006608003710e1aa480140c76015000004807826d68c008a08ac5d3000098801c31ce00007a3959d4002a27e7f8005a1139bc004c080038f036ccc80020800f6b088c588048080022d08002330092c9001008030df000ca88018021378004402a200008e3e946c004a08295f1000250820e080625100255c853a01f440000808010c1005f5080120802c5904e6048028064044000e051520007602b3a4006846782400c67bda48000a031794002608009590311c88012080161913f274807808002e700cac48016080068301f33880020800251048194800a07ede00020080061f00e0e0804604c83c0036,
  0xa4f62800200a8c88f0000088010567108001e08064f700087c8122071288001008009ef522e288042080160f02a594801e0801d090047b88054080009708005ad04962100260218fc0016080051700f2b880120a157400ba023d900042080080500bc4c801824ef04003601e510000602f3340018433c5c0038082ad8500061c801608034690237a880f80830bf90001588078104798006a080ad05000624804e0800425008f288008080823300d0e88070080808003c08251a1000120801e073ca4002a0792f0001808000d30800281038fa1001e025854002c0e31bc001c079c5c000e0abbc8006c228fa000b20b769c02d80a0e7c04800814a1300080c80e8356454001e083c3530000c0805a2cb32c000824287c001e0800089020440c00408030b90282188006081076500047480e0af11a400725a828800280806f530024a88032,
  0x8039a70056ac8006a596c000320801327156e8480d6d85250000603c86401860810f5b000cd880243734100014209638001e0802b3100fe6c808208059f5000b58803c0686d000380d31800012080fb7d000ca480c411381400440805f77000a34835808002590366e48228080032b029ff4800201ce8800060808c9f0023d480485d811c005a08004d503180880360894ac00241d7e14001808003fb05ed248010080e5570074f480441f09c400280e2e24000207fa080064080183b004bf080541b5dd8008008018710013588196080047f6a5c6c80d40804c0d00097481b60aaca0f000008801009cab690000188024080018511df00806c080044300397880560c0ab400ae0221e000c00800e3b24676081da36676402400800b0300763480220802c39012a08803c01f890004a67ea7c0016080370703f930801e08005d1a6089c80720802429025f508024,
  0x800ab5002abc8046020e680014080025701054080a25e6ea401d408016cf2d229c81300a5948300000c8164081b8db0002e4804608004a90709e0810408034e1000d4882e66df3a4004e69a410001e0800067046f8c8018080738d013bcc8054080010d022f4480020800fa70242988012080f4750032d48028080f40d00144c801a66eab000540800335009f08801e0892e61000034807002b50c004808032630004bc801e08000e501c9e0802408010690f86e8801a082aa270002b4812cc089a401a208003a10122e88032088ee4300005c80a8059b6400222a2c70047c080eaf50005f880521c64f4001808016eb008454802a01bd50004a080c46f0001dc800a09b9e800269788ec009408268490001a48030080e0710038ac805a08006a11df4008038a4447000040fd158000e08026290007b4803c3780f4000c0821ea50001e480760801d890012f0802a080df85007644806208000830800455092ae90046,
  0x8001fd1bcd6c801608008db1281d88042aa945400980800bf5046b7c8004707c34000e0800ef9023260807c2853a800a85bb288003608000616b298c800608008dd065d60800e028a2c0022030cc0000e08012b5003734803008001b12e0c0c80c60800101032098804207760c013218c130000408bb22500001882e208032a709030c81a41488e4013e0803aeb0030c080141470f8005e0ab487900000c805602369000345ef0f8005c08121af0009d080240800a6f00237880049dd1c0004a027c1c002e0801feb0045f080fe06e91401720800c1100171080320800e7104471c8072080730d0008f88132d60d14001608002ef07bb8880445fce70000a8ae34c00021f1288001602bd4c00660f6c0000420800a6100369c800808003fd04b7fc800c1156ac009a658fe0000e8aff2c002457f1240018084f4090001c4800c,
  0x803a4b000ad4801808060d90020f4804e0808495000780803608006df0cdc5c803c036ad4008a080062f002bc8800207738c001208640d900016080340801c1900aa58801208001e7016584810a08004bd0ac84084da50d3f4006602ee40001608000972ec11c806c01992c0030051144003c30242400184a7d8c001208b3b0001e0945c5500000c805c1020a4001c0810b55003b34806c0801241011b5c8054ae3fb4013e0800281299538800c081f900024080faed000ca8805a24138c0008084b8c001008026f50015e4800644b2180020080d141000248808a080058f080584808210000178988c080a41133a800362f9b0c01000800c5b399d5c801a0801229004088802a08000a304dfa4800a08a45000a813cfe00384080018d08001f700b479031a080018d03a6dc80e2080682d004920802008005f3006da080282dba30006e0802ed302a2fc808a081cabd0000a0801e,
  0x719b8005c0800b1101a810800a5bbf6c00c808015b50785b4802802943c00080800f5b46619c807e81c650004c950ad800080326a8000408038e3051960810e0852d6b00032480b603d9a8023808000c5023ce8824e080130d190e3483220802029006eb880e40800617068a008002051cbc00ba08053450002f8803c0800a8119037080220dffa4002405382c00200469ac002a1055f000180335c00046087002700006c8042080db85001d70801a080010f0800397039405001801ac8c000608012bf005b40801c1108f80020080f0470011a8800a08002510ddd9c801e080014b01f428801e5b2f0c004a2e4c78011408003d1030980871408006230a1f98804608083e90039cc801a086c70d000058808404c450001208058550037948018082f0450002d4808aa8734800180801edd0089788010080002508003ad10dbc9001e080009d080025f01e3fd000e0a1380000a0800d0301b57c8090,
  0x80d74d001720801629a444005c0801ee300259c801808108eb0005ec807c083a98b00063c809c04803c003c08085eb0055d4816814ddbc005608039a7034028811e080007f08004e1078c6d0030bce0a402a017e4f4008c0459d4003c2581cc004608027350011d0824c08034f103fd3880a40800c7300281080240c1b98003c08033fd00ca90804808000710233c08066080980b0071ec8012174e90001e0804c2d01a054800c06db1c001212e378001208128a50002ec800a08026c90007e0800c29b6980032023e240016085d1bb0000a8802a03b9dc0092033e00009a0803941000c5481684b125401f8080ac9d00123c83120803f67009888804208247090004ec802006ccd40030110fbc004e060d4800b4034040000c3a9468000c1b1e70000c084b51d0000b88054c342d0000408000d30a07e880140440600030270ec0001c,
  0x8001a300aa9c808a85ef8000480814b7b000bf0807e5bb434000c1181540016080006708da50801e0c06cc0062080021d009b50806608200e70010b4801e0801d230bdfe8800634e9f40010080026b00b4cc808c080025f246ebc806008d0a400220803d1b0202e0801e0e2f740032080032b276c40807c080022d0078a880b006b45800d8076138007c1ac1c0000863f3b000426817cc001ed134b0000a01c02c007e080254b005b2080bc09c058005a6e6a640192a3b6d0007e080d08500044c801c080015d548bec805a080a6510005b880360800d4f00360c8024080f2f900048c801e082c48b000678805a0800377c223d480f6081365b0002b88168080004706efb8803808013870359a881540876fff0000f0801255e92400020802db5008408815cc76f90020e08b91400260802f5700050880a05a94f8001408000a704bf808016080033d00eba4801a,
  0x82934100093c801808000e90147848044080060d1cd1bc800a08089f50124088048095424d000018817c24f350026e22d3c4009c0800281014604803e45f8c0007008035810025e0803808498bf000050807208bae6300002c8094530f7c0002a3b32000b4185f68001c461dc00026080363500233c806c01a08400283d8e4c006807cb94006408000fb080023b1191cd011a0805077011b808014046568001c080016108001df02c9a100240800a970939d88050612e180130024e58036e080ae050024f48072080033d008f6880540801e010b2e10806a081e4310003b480140800257035ac4805e05aaf8002c8243e000282598900048084fe2b0001808042080c8dd00012c803e080079f94888080a008007738e41c080c00801a7b024840807e8406fc002008008ad03c0ec8006074318000cb29b20003008008bd006a00813044e7a00624082df590008b88060080118d1e03488002,
  0x4482c0036030c30001a080d4ab00178480700802429002eec803c74d9e400508635dc003cc91eec00420800fef5f2bb8800408005090043e080262da85c003a022aa0000e0d6c9c01e6231b38024aa296cc002408002a115f5f4800c1de2240032159e200012080238303721c800c0801609000e3c808401fa5c000608007db5f3a70803022ce10002802fbe0001a040d2c0076080028308e980805001b2e000c00802d710027e081de0808eab00023480f628330800982357a8003a560cc4000e4520f800bed9c8b4006c0802abb0008ac83987802bc00300807991003a3c802808053ab0003e4803c03561c00fe0c1ab00010080d3a50005d0800608008e1038154804a56bff0001e080c31300394c802a158b00000c0b8fe80034080e135003780801208e6ed9000054806e09ff8003ee,
  0x8001a308bb4880c0080266f0051188026080044500697480542fd74c02b808a5bd700007c80904574bc002408599dd0000ec802e0b0880006e0c08941000004801e08024d900c89881000fc4680030080103f3adb688048080f5290001688068080025f096a58807624774c00d8b4024c036c080009708002090879b5014a08000c108001850a7e210080081f9d30002e08028845d3000060407c400660800137015f188068080139d07b9c88024080006d0c382081a2080016744f88c8032101488003c0805a290296c08004169e180026081c93d000244801208004c732c8888006af4b04004208002cf806df880b851e5f80038080037301cf48802a08031ed01a1dc804e02e2e800940802afb056940800e0800f2906910c80421f9ae000168cfab40008081ac0f0007dc80220514200078080085100225080560810b5f0002ec80280470640002080160f004d30800c0804c7300f418804e08003d107894c80a0,
  0x8003474227a0808a54ce2400fa05f388003808038ff052bc88012080442902241483b80807ced00342c809008000c1023c7c80380801843006afc801008022e50ae3e4801208245ff0002408018080285d005250803808c06b9000020800608007db6def948046081467b00064881ee0279ec009080a80c00340801697004f2c80960800bc3072ca880ba08002dd0071ac815e1f2188001c1c083000422e9bfc004e701310004208130910001ec807a08007bb012188802a080019950c054801e1907d801ce0803c1f02814480580800ffd00372c80260800653014a50807008004450052b080bccc729803ea080181d19f07c80068bb51800901319a800880507d8000c4d58f0002a080025701ef6c8002080177b000bd8801c01a640002625baac0052083d30000c0336180006080044f004ac4802c084012100034480280801639077e4480180e1714005a0800209d77ba0803c,
  0x1423d800180800de703f3f8800c07508000a0080220f0029408012582f0c0066b7e0d00012080069d007b54800c3c2db4004408000b5030f7480d8070064008a080169f002578804208013910f1e74817e08000d31bcfd8808008001f722bba8800408918af0000c0800808001cd00c350807819fb4000b40800d0100b2e8800a080022d2a42fc805a080023b4b3390800c1478b8002407ccb0005c08002410377a8803c08003fb0089808018082f14f0001d0806008011c30022108034386f2800060800db7015084800e0800c891c910080be16ebac017408003050051b4828808003b95c5fec812e057d70008a080715d002074801c0800b2900d0d481bc08067ab00081c80360801a21000c0080b6094a8400360804f87001fe8803a080078b04ff44801e08171950002b8803808004cf15bed8802a33a84c002a0804d6b001be0801641e7dc00500629ec00940354fc001e0800fb50015f08008,
  0x5992fc001e0800a21002e30803c0802719000808801e0808db500022480721201b8002ad9dc9c0058041784000c0821bc50007a4800e08018710023c0801824fd70000c27fe0800300800293024e0880d008004cf08006ad005209000c087ed21000060802008002bd14bde0802402e108005e080fa21000204806c01ccec003c0800a7b3d32b480960805e7300036084da44b02c01201fd3f400c0081960f0000e480540c477c000e2a2be8001608009a300252c803202d5480006080100300323c80129a3a6800180890aed0000f880840317300004179e38004a1113ec003c1000071996f14801e08010c90af360811408047a500f3b88066081fec000a0800425010c9880028e59ac000a080075101a580800808012712de8d0804808870b500002080fa0800fd10070a481aa0800dfd0a639883ae08000c101bfe48002080098f0194a880de083af6d0001348006040d300054,
  0x803dbb0046ec80380572540024080095f24d7bc80640cc8f402ea081fdb900084884806c57e8003c0800191013b708048080035901bb008058080026500fed0801a0804729017c2c801008009250121a480060e79f000620814b4900014c80ba0800f4300783880040800ceb00d170801a02fadc00600800067080006b05b93d00540800fa70016fc80120810dd1001e10801608000e301de14800608007e13da29880a201b8ac000c0c61a4001a0b3498000a08002ab0067d4805404f3740054080153d0498848050077c8c001e06e0a8005408394d900004080460807a7d004eb4804e0e70180030368388008408093d700609081ec0903789000048812c5e548004f864f17000320813b0b0013b4804619092000080688f0000a080068300db8480440800f250037dc80580839e210005ac8066158e980086032c8c006c0a6a2400120829100004061668000e,
  0x5de7c00129ba3a8008a08000710715d480980c0d24004208010f30249e080420a3d74003010645c0030080d2890067ac80b40815e350001f4801624463800200785a80028044568001a080026b0098e4802208075b9000240800808002d7080037301151102fe08017e1124704801408005ab3edd6c84de08019ab0008d0805608008f50026d48018026fe400065afa2800163a989c00380801d230b986c802e080b051000150800e080010108001b7023d75000c082179f000794805808435fb000144800e08007ed006010800c3228680010080a0c90008e88018083105d0001988008381b38002a6e04040006af1ab8001202d79c00640801471015f9c800208011f50015688036184144006a069528000e0807a9f00043c80280835cef0004d480a4081018900046c804208042610119b080460800ed5095874801808152e1000d8c80200814705000104801e08003a908003d1005fc9000c184fa00082,
  0xa814d8065a3309a4001808cc5d700001c801005c33400f608032a70506b88014080062f011030806401d62800180800013136f08801e08008bd00213c80083216ec00121738880004080316d0027c08006082015500099c80180802f8102b71c80968ec2a800120263640032067e1000345a7f68009c080179f01095080120384cc000208008830dadb8805e080b5af000ccc8060080f9cd0022ec800208069df0229a8804608003a158ab5c80263b2a90004608008a502e37480b60800e2f003ce880880801ab10108a880de08014b7005fdc80680912dc002e08000e301f2c08020080728f00760080dc08295210000a8803c081746b00051080960801efd0d4e44860208019b50056e0803a44afe40002071ea800180cedf800121572ac002a0800371005180801e4eb374001e658c28001c08120a90002708024080040900eb98805a6b56a40006086ee990000d8801e,
  0x8001fd0800371036909002a08004d503251c801016155c002a9fa23000020801f0d001f94800608000df0800101268f41001c0800a6f32b5a880180801763002478809203931c00061453a80024080014b0a8020801c0803a51009468812617175c009208007b522ac088024081aa2900083080640800223220a58801e042b34000819c8d400960804ec100079082aa08024430970bc81ca08005d5006c888334083f96d000060802a449694003c3c2e440068080015b051904802a081726300221080165d63540012080675b0041a0800e083bbdf0000c48042556900002a0809c2b007fc4802a539d38001008178af000ac8800c08003591cd8e0808c70a398001e9559dc001c6f1404003e08077e9006058804808015f70340e880760800c5b89e47c80020802861013438801c08363f70007e080300804bdf030c008044050498001623472c00320805b1f00b51881020802a1d003574801635d6a800f8,
  0x7f3800006e8f9fa40036080f89f000128807e080110b00e1ec814208000b3081df880320805675005dd480040293dc00e40a1b14002a09c150001a0a00dc00488a0b6c001c080254f000dd4824e133198004608164c30023dc800e276df0003008085eb0009d08046044a54003c081e8ad00017483ea1f4e0800722f72ac006e7cc268000a9b4ce4003808016d903c1b480122815f0001e0519f400460897385000048807e080008b196ecc819e1fc9b000320800347007e8c803a08005bf005e388026083481700049480364e1840001c08000ad08000fb189b8900500800dfd00c7d88070080a987000d0880ec0800f250017f08108080068501f160801e1c478c002a0801391002f90807e0800dcd0022c480a2080047f01217083ca283314003c080013703e6f480620837ad1000500800a4bbf04001e080007f050af08050530c5000ea047c740012,
  0x448f10002aa2081400363cacf000280802c350007e08026025534001e28e418003c08029d7002d20800a79677c00600812ae7000144804a080122b002728801c0800eb10819c0802c0801a690a9f78808843a41800aa080011537f67c80b22966a0003208054e9001bd4813005a75c00420751c8002c08002811e9800803c019838002a1ae574000406c204003e146ef003ea05bd6c000a03cf4800080800293014bb88016a9aab400060a4580001803c51000a808000d338130080ae0dda9c005603770800eeb0c40c005004e52c00160801eef10db50800208005a725f3c4800c33ebc4007608124970003d8807a0800a9f001ea4805855da9c00965781a801700804159000cf882340800301017c3080b4080374f0157788010080c61300106880e404ef60005a0ac97400900bbb540006,
  0x1143500018081caa5000b60807e080164504790c800608016c30c20d8803c0803b53053b6080340b8ed800081259a8001cc7da90005408002a5020868809c080006508000c1288871003608001cf02750480140c77e89000004800c29ab5c00ae324b480016082fe6100012c800c08009e300be5c802a0b2f5000ce080027702bbec830a08013d90183c08060049e0000329d30fc001227c118006a30ee5c00560800bb703d2288102080061101c004823a048680008a080010d08001c904c39d000457a3bc001a082d7e700023080340683280008080047f00c8c8801c0801d87001c80801e01ae74002a08001cf080025f036331009812a24000700800c5b003060806cc8ddc8007a080193100301c800478797400180af3bc005027ddbc008a08002d70f9ad88076080060700293482787d0a64044208011a743a7d8805a4d826c0116398a68000a14f4cc0032,
  0x8002a1011930801008436db0000908002080295d0082b4806402fcc4004e08002870b9c88803204f3dc002209a5c000420800ad900e18480f60d8cf003f231e9ac007c3f2a5400381dff8c009a08000e90370b0804837a64003201178800034080115f029f5880260dbfec002208b04e3000048800e0803ba50018a480280801e8904a814801408064db003d9c803603ef9800948b01a000200803ea10004a0804671dfb40042080a4210007b0801e133d7c000e080206501859880ac0388e0006e331e74001e08026c300201880180908d800dc080028d08005290068a105a6080655700044480300813c7b000b1c8062066cb0006c08024a1002d0880040e3d300096027594006c08013f9005c1c806e081c2c70007d0800408034e1001848808c39ff70007208b61c00dc0a8a3b700000c8020080040f0042f4804e2faa48000657991c001e,
  0x257d8002a08043690003c4801c083887f00030c80120802da9001ff88014080a3ff0042208054085dba50001d8804608001af0765cc813208002e79ee9f88032080bf71003884802a080076d392290805e080013d04758c809e081917100032880100800da30120d88018163d280042080003b069714800e0800c9100756880160803f5f000bac807ea87c8000b608033f100d24c800a0bc1000024100548005a080116900a4dc804808001cf8769b4808c18f4ac001c080179f025074802c08e52c00ac05091c001e0802f4b03fd9880aa08440150001dc80a076bf0c01020ea2a003b608072070003ec80a0bf5ecc03960810661000168802c1ccd900022084384003201ece80006082c8250006c4803601e8f0000a08847f900006c8066080044906bfd08002080267b0097e4806c0801039025c4c80c0082b4ab00052c80300bb97c00120801a2f00a130804c0801511039e5880300811ce90002888014,
  0x43815c019a080040f7178f0801008018770152d080240808131000348808c080684d0036b08034080007108002511909f9000608037f100b01c802c22ac7400789b16a4006408011ab00791480aa041b4800125b21c4005e08065ad000fd88038ccf17800781c1d58003a0807db7000b94801a080463d0008f08058080009d066de08002019b1c003a091f67700001880d4080a691000a4086fc080189d002fd8801e080015b01bf648042085246500026880188e98f80016080049d051174800608030c70104a08078712f50000c08014330051d8800c080027725d100807e36d6d4000208010913e5400807e23384c004216c4800076080609d00126c801a1115e0004012276000ba0800065080010f02cc4d008c0d18ac00a00803d430029c481c80800dab00e2bc809208005cf008a20800a0803040050092b243000014807c2e0dac0218080172721e774811a0b8390022e080179500580c801e,
  0x3cccc00060804b490084a8802a0800745343914800638e308003e08057a9000c44800c0ef714007608000bf08001e706b239001208029c3001bfc80680853fd100014c80160376c80006041604004e0927000024080077900a5d8801a0e77840016155da8001408008292614f0801c53ee18003c080092f03048080c008000253b220082c66aa5e400e48d5324001608003f1004080806608000653b22b4808a0cdfe0009c55ef7800023d4c44036408026f5012e4c80362361900038080003d1abfc080062cf71c002817004c007e2125c8002612d8dc002e2087400026080070902ed8c8058080094d052a94805408008db002f7c801409a30400ea052820003408001f70b0b08801819c668004e0a61f1d00000c805a0802737002b38807e0800b1b001a64800e080061f00fe208132875f4402c2021fd800540825aa70000908186,
  0x802a13002a3080120ac14c0020083082d0009c4801c643ac4001e08023ad0081188036c5a08400967444e0040422e36804360804e53001efc800608017b900a260802c092ef8d000038801008052ff0320b88018089c295000018800224f694001c08005ad2d93cc807e056a00002c080da77000e18801e08008cb16a75c801e116dd000600647b0002408009f5a579b880220800d13038cdc804e0806c31000588803001df8800021b44840024080077900667c80520800833580818801e08005bfab6d14809804c744003c101aec000a2e8000007e53813401dc0801855005e6c863c080108504971480840805e69002c8c800a0e4558001e45dd94001e08016e506abc080080821455000eb0804834066000109aba80000e55a174002a4b87b000040800151011898805c03877000520808f1d001314802408005c9ce705480860800a390f2f688052,
  0x806c8f000c30804a046d74003adc1058005c0801c810057b0829833456003fc12913800c20800a3d0054bc802a53dc500028080035f0057c080ba05bc5c007a0800977004b58801c080017f0203a08048c41430005c0803f0b0005f880040829a0d000ab08050790030002806d620000208028750012ac800a08324fd000258807a08001c9024c948030080042702ee8c8036081507f00029880120809c11002b0480160a40580006aa931c003c01db14003275adf0007608007f70048fc80c8080011b00ced48048081de400b408005171c771c842c080023b0209e480640804bb5004c5c8236646eb001260800329438bd48006080509f000b48801008000430c63188078065ec800803bccd8006608f52b10000648004080100f005de4800e08005b301ee68802208004a3089fdc8098067844004c0800161075bac8050082588500067c803c080197905e0c480160804a7d0040f8806c,
  0x569fb4004e417410001e0801e2504659480280e4b6400320800649002960817e08108cd00047482c408006d900204c815627dad0042e086c8710000dc80180dd60c00060fa168001609069c002408000ef046ac48006080365301a448801a047e3c004e04ec88001601d2a400305f091c000e0875d49000020801e08aed1f00004c8052104940001a025fe4000c1f1a640064080202d0007a480380f8864002e088e253000060801a083a8d70000dc80781336fc00b821f1bc01140808a402b41404d401cc9dfd040084080015100f8f480ccd5c8f400e62711480034079590008c081bfe5000c58802a0bc66650000048046735d68001a0801d7b0804348090080058f002b24809c4334fc005a858f98004c08002c5626d00807813e6300014d7d3f8002808006490451f8801e08125090012548006,
  0x801b311664c88012080089f0020e4801e09daf8005a08066b500026c816008004d5003384852a080452b0003e08270080080500bec080482e1cb0003c0886e15000028800a234894000c08003c7012a44801e09cab0001246772400080459c4002a34fdc8002a080019101333c8058c82ecc00260801e070038a8800a0800925002d0c800e2c3338001c08001a39808508002080099b5d6a948078080013d08003a101ae6d00160800a13011cd080bc01cad8000a08003df11096480120576c000b408000c50cf0a8802c4a1e8000460806d730004a481080806a690005ac831a0362b001480804ccd003de08110080078b0464008052039d5c00c6080032b0437d0801e08002f908005e7008f6500300800101010914803248ffd0000a028974011008015b5010b7c800a06400800140805387007520800608080e70035e48022080013908001d316239100442da25800ee84a2b4001408cb26d000034800c,
  0x80821f001670801ea67c6c001c080625f0055ec8032194eb8007e070a9c00720ca118003408005ad006c90801a0819e67000154803a084e58f0003d88054062a00009c3dee5800680dc4c80408080d013000b08801e0800c312362e4802808000ad0930cc803c08374b70000cc80300800bb90053f4800c08002ab01e7a48006080005921c5a0802a08008a503489c8026080011b015040807626b20c0042080008902ddb08026197144002a08085d50001f0802e080780700e40c802a0802921003f00800c053928004e0800053062a3c804e08000652580f081701f4cb000520be08c001201fcf801461c2ddc01c0233f4c000601bc30001e59db1c001e07fa280014651550008e080006b080060705c97d00120807f5b0030f080420808c470040a48026300bc000100472e0000216d35c000408285710001d48006d34c58001e0809f430017348002,
  0x8004b1260eb0801e108ce4004808029f300594c801408015170079cc805a0804a8f00c1e8801803a82800a0089592300001880fe08003e50df59480b496d3b4009c02152403dc080097705a9fc801e080059305a1088048081f69300010880087f6988000c080010d0a8830801e09e95c003008015430dcd8c80520803379000db0804208006f10062ac803c03d98c00360841e1b0000a8806e080043f009b9c80ae080e0b9001510833608005cf0eee1c80b4080092b002abc801c0801ca5012abc804886e23c003e0bfe18000a08014e7007554801208003050ee20080200825eb5000ec08076080195b098f94816202a2d00036abe45400a408038e30025f4805a035198001206e3fc004009af7d700000c8054080503f010a3480ce080017b70f340804c3c64c8006c0800755b1e070806608002a1028f14818e3ba1b801f01629a800440800ed128c700801e085012f00004c801e7f9e08000c,
  0x800de70089588174024b7002d690156c00020800607011440808e082dfa300024c8074080741b00a15c80360806751001930800a080135d0aa55c802a07624800060801f9d001d4c80184bb6ac002c0805ced0047448018395264000c7036ac000a08074fb0002b880ba065bbc005408186cb00009c80140811f7d00089c801201ad700042c8ffd4004808003fd0a03fc805a0802aeb071b88802a4af9bc012c086b1f100005c818c0804e6700e6bc808401ae3c001e9ec3c0003a08013ff0015e4816a08001af019c588046029bbc03b6104c8000400800053080007105c40100ae080079d0c0cfc8036d79ce80012080013309324c800e08034d3036898805a3abee400360b16d8d000008802808000e301bdf8800c0839ca9000690801402267800042c19c0003c08000254c7f28804a2372d4004c085bf7b0000cc806c088134028a08e8e9700001080060802ce303386c800a,
  0x550668003c028c800002082a60500025c80240800c6199f15480c43211d401580803bcb002c148070543e0401d01b86fc001e0403c000301224a0003a0800ad90b56bc805a0844965000078825a6bdf74004c1a63ac01640801381001384801208089f500178080120af4240004054054000e0213580018097b28001c5f81100048080a37b000240800659187c01940817c6500088c80fa0802a650020288042080024101b81c803c08afcdb000054803e024860008a14c0cc02a00aa80c004e0873fe5000170804c0f1bd80038080b7cb0072388016080205100600c805a0802afb0013f880600802065016bd88018080b413001578803808054df0008c880160800d2b14c5bc800c0edccc00aa08f0121000010801c080022d2117b8806201a9ec004208243d70007f0807c081d449001848803e03230c00769c88b0023608004eb07be3c8196,
  0x8012b50018608032080092312997c808e080159100c5a080b40270780014042c100052080568d01578c804a08017cb0ddf9880160801ad71fed5c811008048310018a48198060be4000a0801d3f0008e880de080102b00732c8030080065b0029f480e008b2c8500004c800a3051780050080027701554880469d1154008c6e34a400244c093c00ae097c2db00001081f808003d7006c4080040809da90009a880d2aa90f4002a2fc1c00026080501d00b96c811a0800e1701a24080420908775000014803047d37c009a0850d5b0002288012b0c6c4000c0801a4d07ee7c80060874dad000060802c6d0eb8004602a7bc003c08000ef9ea0248048080aa5700462c80060ab0180134082b80b0000808208080092300aad083060802b8d0554dc808c04304c0066080004708002f918e68100040800e5703ff78800e080ed8b0001848070080e8750005c48014082cb970000bc8012185d50001683f8140006,
  0x825d35000150806e080017f0246c48024080446f0031f48012080c7a5005068806601e7b401543cfc54009208b3fb300005081d8aa92200030b4ca80003c0819ee9001e78802c09d40830000108040080b8f900039082fa08028510a5a8c82520800a850049c8801202aec40002080009d080013d0c4ff100540800aa9015c3880400802149000a68807a083a079000434802420330c001e0800ffd015130801e0800ce304630c808408200400a20a920a3000008809a080006103b82c802a0809b270030c080540804c15000d3881b21905340228080069d2906448004080044501ae2c804208008f50026e88002080151100c524801208004cf019af0800c0801471039ae88006080027708002a5014abd0016080008b09b0a080bc023d88000c03629002ee0815adf00053c81ec080010d02d73c808e08023c900ab00803604b9cc000c09bab4000c2207ac0066080305900b32880180801e2f01219880380ae014d00000880048fe8900048,
  0x80227f001038803c080035508006a1005491001811fdc0000639b814006008072cd0123e480b001e244002208006f10099f0801208017bf0d3fec80660830df100012080080f22d00024757eb8005a1149c40034080083302081480a801b564007a124a08000a0802ed300210c8032080a651000230801e080463302d3ac800a0806109005460804e0803ba7003654800e110bb800e4080066548fee080220803b2d00351c801208068d7000228804208030c700117c807a08001af01018080580800e6b02e17081e60800425003aa4804e082a485000108850608074b700b81c800c08011c300105480360800c910078f8801e0807a7d0002d4803a01ba98002ab6733c0018080a2a90016a480480804429026cdc808a449400000603d88400149e1acc007841b68400421974b8006408008f9025710805c07b6c800580801d871989a8807a095fb4006408001d36bc85c803c7f37f40042,
  0x80283f000f00803201db3c000a0808281001248805408003b320f520805a0a1ab4000e0617f00040080018501935080c6036ccc005a08003a957db90807886be600008048dd00034d76ce8000e080207705d10483d208001b701ae48821008d1df100002882886b5958006008035bf000728808269eb2c0024080008308e56c802c080276b00429480224b819000061505c4002493509400183dc7f4001205e2a8009c061bf00006080011503660c80560800b1b972c28800c07c0a0003a0dcf8c00480800edb2a0744807e12c7e0005c0ac288003c080078d00fb90806c0800191080028d033b99004c080006d41c400802c05c49800340c33c0000c09e8b870000188078070de80026080013300cddc801c6fcb1c000e0809d31000548801c0800a3dbe37a086200803f910005e080645f218800480804859000618800c168b700024,
  0x80015b00bd24802008004cf006974800666d6c00084080d261002c38804e080129736479c80a608319003088032c0013608021e905283c8026080107300e18880180495880066082cfe30001dc804c080006b0800119104155018e2a9d58003c163ba0001e020f5c01080800da3001c3c8034101ba4001e08009a922a73080422e85c40012080013308fec88042b25f3c0012081962b0002a080d208016e114622c81100d5b54004c069e4c00143863b4000c08021d70645348046033df800020801eef0007248022020970001402f158005208004091f9014802a25bab000ba0807d4d001e9c8386116110034c080082100d93880421be70c0020080007108000f161676d002e03cc18009208059ff003a9c80060819bdd0015688052080045500858c801a10e0d0003602da5400300800d6926c294801206e6200016097734001e080da050019c8803c,
  0x71e2e0000607c804001c17b71c00500800dcd009e8c80340812ed7000144800e16062800280802ae3094068805a080463900053480ae0f5fb800d408002331401d0816208047fb0079fc83ba082582900087880d808023ef000908806008016192c610880243c15400070135c60002a29ef2c00603364a4003608044f900222080ae0814c9b00354c80d201e420000c08004a91ad0d880ae080094d46b6cc80060800679009ba0802a08023c50008c4800801ce44005e080040731f4408060080004f080013717868100140976580016080017f080060700e0dd00840f14ac0038089ddc0004080217d09195c8018080005307e02480029774f8007201a8b4004c3ac17c0206081b8cb0000b080f4080267b03aba88098062558009a0800617a63c148278b5a02c003a0cb1c0009c6783a80012080035b006bdc80080808c5300cf44801e04adf80004027ed00042,
  0x8026cb00fae880580c73f801940889100028080060700f18080120599c4004208013190a41a8805a088f611000084800e0714e800be08007c3003b648056081a251001a60805239950401020801efd01063880e007053800b203fbc4026c1b902c01240382a40024729fb4001e30000036442d0805a17d5dc007808000ef577ecc8002079ec8003609972bd00001c803c790d2c0018080491f01c4ec802206a71000c80800db7002320834e02f73400165926f8001e6942cc00623e202800280802f57001bd880ae03543c004222f3c8005631970c00180803a870022b4802e080016f7cb150800e08015b51fbb2c801048b31c003c0801ec5057b94804a32db480078080e6150037b881066f59dc00720803a1f0036a880261754ec00fa080289f00c7c88138080015b010db880380803fcd0082288066080015d080022d02096d007e,
  0x66b16c000e0801f850ed9f881e404d880002a4cd634003605afc000662b4ea400da26c0c0000411fe9800e6195634011a08027b3002bd88306026b04013804faec007637d73000600653d0007e0a3674003e03f5680016080af9900329480320d656800248f8f40001e4761d400ca080013904b7b0807808003a908003ad015001008c08154b500018880280888025000108802a28ac4c010e37b0d80012b613fc001a1c31b00040080060d04149080660805e4900240c803c0800c0b0398f480120800407004188805a08047cb0003cc80740bafd6b00000480ba08015050690e8802e0803af300c33c810e08308cb0001e0817a02a6540176080082388ad8081aa081c94f0001e48024461ddc0046080491900535880560800bcf00260c801c0801ca3005b44807408059f500a0848040080018d080037102bddd00362159a000bc0808eb100179880c0,
  0x80232909d0208066080102b002754801e08007cd0337f8808c28c480002e08011fb00f0b480120800445016500800c0ccc18005a08007d300d32c8002080028704f730804208009c7011b6c8018023714001057ab6c0054148b8400fc06bd9c007408009551f9fdc81d40855dc03ba08000950241d881a408009e302bd30806a0800f0b02eb848014cd6bc4004006e124003c080365303c69c801e0800d010051c08020217700003c6c7928005e080264b0208a4800208008dd00e588801622eccc002472924c005408016af16db5c802a09d4e8009008000df0f89288002080079f007ea48078080359b060644800a08005ad0ef790803c25f78800260801df50eca1c80100803d03022c44804e080019106cab080840801db7006a388108095148002a12887400184796dc003004f28400b401977c00ec08040b7004ea4801e3559280064080ca9f0016b08006,
  0x80048b00e2c482d0080f5db001ed4838815f8ac007e081177d0001388074080356f0005f0803c3dbff8000c6ec680001cbe8408005a48ba84001e0800d3d002328801212d59c005c080508300035c800c0800b29054ecc801008039bb0006fc8048081140100030c803c0801795006054817c0800757017b4c800408079af003654800808053ef0016c48094d012a4001e0243d800209b0e1800340800b8921d0208038076ed0000a08027ef0651e4802a080033d080035900ed790038080385f0619d880160801c09081f9c805a083d57d00025880200b4ad8002e0447e400201faeb400d00800c07080b44803e080003b08cf00801c08020e300e7d8803e06177400d205aed8006608009853273c480e40800a210018748258c54e14027008005cf17575482a6029738001008008330f8e68805a13e75c003249b400009a0c31d4006c0801b3b072f24802608002b39b3b188004,
  0x81780300039480a20800097303cb081b408008bfc6b9e88108080139d02e8a880180432a80096035bbc00025614b80034081a27300015080020a8a7c007e8cbbd0003c08013ed0bfd3880183cefa8003608008e90a450c802a885478001e0802a1302b73c8004080055181bb5c808a08017ff0030f0801408000c708003ad0882b90100080007f080064102bc39000208215c9000424801c39476400a4080b1310022dc806608005650301e883d00f3b88000e080305b031d24800408000a3080020b0a2ded006008036cd0027b48026440eb8002e080158f0041f4801a0293a800ae080824f0004048046024e1001e608006c506828c80c2539f60001e08013f3101e9c8054080016100a6248052b7451800120928e2b00000c805608004090063c88028080207d05adf880c001e6180044047a700022a1a3540074084142b000314801608001cf0ead08800c08000ad02b800801207443c005c08050d500cebc80c0,
  0x3c86b800480ff618004408000c70800239054701000a70689c001402010400047cdf4c0012081e2bd000168804a0805d0500032c80ae9fd44800243d9f60001c080602f0033d88026080135d001fcc801e08004450e8c6080a2087a55500004c830a08018df0372a88044031cc00294080035b8e40d880d2080051701c16c815608011a529c31880280801b4f008c2880480801d21000918800c0805471024c30801406e1e80030080075123399880240671800004b5ffc8002053627800d208116a5000be4800a0800067080008303678100420809df1000654806c0801ea105b77c800608000950a14188006c74afc000c08006171bf18c802a0807beb00c360801208002bd120a74802406033c001a08000a78e0000812a08007b52aae0c807e0dcb3002340800e270031c8813e08003c72cbf1480fc5ec7f4014a022bc00024084f831000048800e0804c79000614801e3e5a20002a080201100079c806c,
  0x8c4da800040800b51aa7d808080046e80000c240088006008004075befc880367e18d4005e080aa15002b8081dc080235100d4c8803c080abd3002ed080a8591d00006c0800287b26f88839c08287ff000350806412ecb8001a08006c5a756fc805e08024f5003b58809607effc0008a6cbd4001e0ba14000060800607027b44803419f2e4002a5f1b88003e08955400400815f3d0002f4806884154c003451fbf4007e0800419273378800270d57c00780804a5d00376c80a6053da800ae643824000c080023302bbe480140834f7300011c800a112c08005611c27c008401d3b4010c080095f6827ac84e065c96402220802851000b2880540800e9b012360801a1e4e7c0006080029502f9e0801c08001cf01c8d880780ad17800aa080bff30005cc800a080017508001df0282f1000e031ef4000a08003730065a080081000029201a70801c,
  0x85fd1d00003c80140835ea9000514835e1358a0007ad3c8dc004c0807fcd00542480080818805000914809c438344002e16f530003e08041f901e9d4840209e690004631251c002a778ad0000c080026b0813d880120625d4001420f404003008025f7001cf480040800eb700372c8020080617900057480ae0971c8000a0800abdbb7a6c80900803fd300dc448012051270002608024b50053bc802e06352800322e46bc0082080006b080016770b54101160cd2ec0042080141b01321081244f33c8005c080074500227080fa02adec056406957c0078231fb400de0800de70c39488008080202700a718802a109814001008005110d9a9480026747e000120892c9f0000648046080001708005092708d1002c08021d7008be8801c0813b49000360800c7f06380008d19d2800060800a6713f0f480a608010af02e26080420515f4001408d425d0000148096,
  0x8b1eff00001880ce25d8e4013808002bd47ee74835a7cfb5800a0060078006e08001e7263f6c8232020e68000e08004cf0c23ec800406ef4c00500430b400721c33a000063361cc002a87e380007608018b305f25c801e02548800360800013080006b2f9fc5004e08004ff28ccb0801819a760005647557c001e0802ce10015b8803442fe10003c3b3628004e0801525130704806696c330001408004a3099118807008bcf8009c080003b1486b081b0250b90003e0800b89001774841e03f1c8023a081848d0003cc80020800095030b6080184ae7300010602bb0001e0e1bf4001e8c8908000e080c1010005548030ac1ca4000c01bab4001c01e954002008622d30001dc803003bb3400340801e4d07e09c801a0808bd50002308066ba7bdc003a08072430002d0800c080082300262880f820f6480082,
  0x50d16804ca080448f000794807601bd3800d40804b0b000550808208001c1060b9480d4080187d0037248052102b400120082c95900060080440807dad013448802804d50800260806e75001d3c809008024a100127c800c0f86840060080017f798e5c8012b047400034888a3800082d28e8001612636c002a03d188005a0803899009174800608066cd0005b880681651b80042107a94006609bde8003c080052f0bc4d0814802f82000841406b801080800be90dfe18804e080026900b9ac80e608cac6700002084180801f4b0020d08108080130700eca08038192c100084080085904bb48804854fb3800060800977d7a3d480700802159034c8c803008025b10985bc802608000d3080019109fe8100600850400010080074f4acd60802c08093b3000458800a0252cc003c02ae9400863c47500006091b60d00002c80400804dc9026ed48014622724009a,
  0xfb1fc00240800e87001c5c801208173f3000888800608070bb00d224800e083d25300011080702aff300054498f4800ea0a3e90f00000c800e08018a70010e8804208001390666a48016080041b00886880301201c80006b8154400260800a9901a390803008006f70040108058080155f00e040807227ac5c004e08002b302bd408020080102100db80824c15d2b801b608819a900001c802808010bb064b3c8002081883b000c08830c5b0c700096080019105c65c8004130df4000e08a336f000040802a3aa624001c080085d027744801808068b102039480320b67e000580800f6b00de30803e03d7ec00ba08001af4e7300802a41ce7c007608007c900eac08036202cbc004408147dd001d9c80460800dc70182408002080afb70014cc800a0800337080033b00d2a9000c032250000608006fb472ee4801e080384b002238800c086900b0000308006738e6400961877b800205f96c80040,
  0x800853011f3c80422b097000240badd8003c80a070000c080132d1010c8800c08191110003e0801208005cf5e51848058080a2b300029481ac06fddc01a808000e908001b102c33500c005c55c0198080cabb00039c8320103994002aa327a000042b6db8000e086b08900007c802804b3cc004e67af7000800800be97558108018080492b0101e08070075f0000383e6cf0006c61ddc8002e08010a5313d7c80540801cb700081c805a3a740000320870d4004c080071f013f8c801a0806253009fb080841d43e8002a0805f770013f480ae24f728005208000bf020bd4801408000ad08000b502e66d008e0805615001dd080300492f0005c9374d8006c04e340071a08007e110f4ec80fc08016690044d480700908ab70000248024a2624c0036080009504e78080780800fd305b41080020810b5500326c802808000c1039aa480080acda4000a08003ad005808802a,
  0x8015430afdfc805201b180002608616e700008c800c0237640060053c7400ae08000a307a90081fc080425b000528801810762804dc08005c9aea5e0827a097759f000024805c5ce5ac001043595400120803f79001cb08002080082962cb04802203817800860ae4cc002208242e9000198801e085efc002a080c07f00184880500804d6b00054880ea656dac003608000c7013c588006080279d0ed3d4805e069720003008007613d5900800208024d7004ce48042083c9490001e88066080044306ae148058027a2c027c08006234dc2148120080e0050032f4817a080045523d570828a082e92b0001f480660490900052080016102bcbc80140412dc000a0c105000060800a7b1f85c4805008003970328fc800c080083f0710bc801e0800b11174f50803a080042701efb4800c69a2cc007a0801237002db080b8080064d0031e080680800685b0ebd08012080089f0068ec8004080015b015e1c8068,
  0x8006072145c8816e038f6c011808023ad009a8c82ba0814033000148809c080032b00fce080420239b400043419f400020994d0000c080038b383c98805206d314003669e9b800482dbce80156080ebed0006b48006080035502b620801408043cf001b38807008005d107ab98802607ef64004c05b56c001e080015b02b2a8800871493800520a7e76b00000c80569302d8005808006a121d5a8803873ae58009c08000c50efec082980801675000f908090a887f00078080c9e300018085340800c9100304880360806b1100224480180811e2b000cfc800e08cae5f000020801202015c0048d8bb3c0010080685d0221ac8006432780007e0800137080078d00d8cd006804e95c000608017270dabd8800c2b927000240a98e8002a2d512c000a0800acf007260805c080011501ee98804c080103f006750807a080b33f0019648012080019101bad8800c08002e3169720801e,
  0x50a7c00043efd5401342aa6ac004e080512300113880160804d8303d2fc80368ac8d000120783240084080721700450c8008080089b0d48cc801008043ed00597c805c08000b50755bc801208006d3005d68807008018b30037c8801401b710005802406000061cba8c00320800dc70015b081184e49800242080026b270634801c080cbb3003ffc840a08006b904a1b081000804a6b0011d080120800f9501a19c80240809aeb00de2480385c63cc0022085210f0000308008080051705f98080c404b2e80060073878000e05fef400040800b9919191c804401ce1c00540803ae501000c80ba0801b9104d53080460f2e2c002c08006d90126dc800a080009708005f3018cd9001a080023b0334dc8052a084e0003e08023bf0a65d481080433c40028080d50b006e948002080d40010c0915bcb00001880681a733800766017c4003608002dd14388080540825cd90000a88140,
  0x821ed7000244802802da8c000e08019b500f2d880540801d09024e60804608001150105e4800c100037708613c8086099290010e2743e401080359cc002214c040006048d20000180f35d000302a61b0000c07ff380012080035f00605480205354b4001608c148008004b008002808de80b0000188150898c3800ae08007f7003414826008055ed000424806604e01000b408017c9014b88801008003c700bc288068d8bbb8001c080006102f3a080020bb5a4004c02a3cc007404c10c000a0801d7b0041e8805486b7a00018080006b29e29080a204b05400aa737e28018c08000470607c080342f0808012805a8c800880800503089a788248081cdc5000aa8814208007bb00380481265acd68007e0800f0700df5c802a0803469011748804e0802b4b0025bc8014046c6c000c0800c730ee654804c59f07c0050,
  0x830d4900069080303d7010000e069cc40030080018d0156bc80487abb6400061056e800160800a999de75c801e080207704a1f080b60bdd86f00000480a6080433702de5880961766f4006608000df3386a080a8048c300084082999500025880d208eed2900003c841408020a1016e84806208079670056d8808a022f9c000c6b8afc00240800a757b5204800615fda80024782170001808112cf00214080360826c9300011c804c0a020c00aa0800cb900119880583c748800240666f0003e083f10d0001cc804e0802fa504fd68804808c214d0000288018210118005e0a416c002c0801d9503e36c8010333f540072d6e30000e6084a45900025c807608dae3d00007881a40d2f00002c081dc5d00036880281191d8003c0803af300bbe080ce080bdeb003a348162463580004208023c90015a4804008005e705889c80180bf3f402f402601c0038,
  0x800527255f64800a6540d8002a080030510d7548014080036d24d45c8004080007f0a644c80360800161033b8880061000053102fcc80cc719cac003e0804903003458825208071690013ac81261cbfe802680800a1f00c798809208000a301b5e481560800107080010d3aa3c9001e22baf4000608000fb0800823011ce100344f747800c2024b8c001e01dc38001e0838c2700004c8088080582702727c803008092d5000c54800c3dd0c4001e0814ee50017e88048080008b08000bf0a9c09400c0992100096080018d01b21c807e1a9208001208023c50036b4802a0204900054080312700d57881c2041a9c002408000135dba2480c80bdac4044e0800025094b9080d801bde0000c080013d010f6880080b1658003c0980c00060231f80002237f74c0006021bd0008c08026690044d8803c0807d3b001760807c08173e30000a88048080075501489880860824b4700065c8012086d88001c,
  0x16982c001e109990000a19b3b4001aa4ff18005401ab00016c02b1b800d2040c8c02be1fd5c8004408001c1008180802a0f532c00100805a1100c15c802a08094e7000858805c0800061080046902630101360807e410003b4821c08027c100336c8024080114526997c806808024d9000a4c805e16d2c8000e07fd2400660807200018080cca700373080520800fa352e234802c0219d400364b4dc800520bf78400080289dc004233b470001802d620001e16e31c004808216910008d4808e0815af100148880d83901380084080035b5f640084080800337a32810806e0856fff00004c8084080a31f000254800a080c91700583881be624224001e080c7fd009740806601c4cc0060080020b039acc802e08001bb08001df0102a9002c0800b2d01ac00805a080963500073480d2080629b00bc18805208000c10289ec80ea0800ec36266108032026f540018,
  0xc45fc0492080003d1860608054158e08001a34c0cc000c04b5b400960800a81210700805408010c118c4b8802801c48800240800a6301fa40804810c8f0000608002a539306c801a24a9700054056e1800ac080010f0800463023af10048084f525000360801aadb55c0060080ef6b005d7c80100805dd7007e548044084263700004c802e0807fb500e418800e0804f190002cc800408000a707167c805c080195116793c809c6cd3c400a8080061711725c808208001cf07c200806e01c24400426e7aa000a808623a50000708012b6e9dc035e08000d30fced08396092cc0b00003c800e0d52d8005e0800d85015924806e080007f080010d1b683100060c1edc3000004805e0800ffb002ef8800c0802e0d00f2d0800c080b5ff007c68802025bb780024080038b0c751080340817c590003a8803e080457d004124802e0800d8700ab908048080b9e700024080a808007ed00339080080976a0005408006cd0170a88006,
  0x5c5ff8013a080016701c38480042f076c00e6080028102c900800a038cc4004a08242b30001788078061b3800707eadb80012080475d00174c801208259c90003c0800e08014bd0026ec80b46e041c0058080015b00dcbc801a09de6a9000008824608149e90001cc800410000ef01f53c80363fcc180098080268306fec8801208006a3012ca480f60ab55230000088064083bb310000908024082ea51000168809808002f5080044f009e3900760806aa3000384817c08002d700bc0c82a008dee400584c3d1c002c080628300397c81681f351400a608000b31e8d90800c0800a397a2ff880060b2efc00020819033000208800c080006d050f30802808002cf0199808026093bf6100001480040801ee3063ef4810e08003f5004b90801a08001f30a3d54804e080bbed0023c0802e081adf500063c806e08004550c993880100516a8004a0634dc002208001eb035a30802a0807ba9000654816206c3d801220801ab100b3e480b8,
  0x84348f000078800e08022db01b40c80282f6ba400380802285005fb4801c08030d703e91c805a5c92b0003c1f0818000e2be3bc00a8a004ec003a2717880002021cdc00a84380ec004634bbb8002a08002332a12b4803619c06800060804ad50121ec800c3756e40066080144d0013f882d605a03c03ec081c8830009148004059b440072082179f0002b88050070868001e0775fc000c08058ab001a6c80289abedc005008052ff0026b4803008004093d62d48012019870000408034af000558801208000e58856fc8044093de87000014800407449c002605613800106d88e8000c282030002a0634ec0236080770300289081120803cc700f9fc80240803b9b0006fc800e6911180034080a8e5000720801a08075b50002bc801e08002cf009a10811a08006d901df448094abb5bc005c0592e400e808001af0b8f5c8222,
  0x862e370000488014043660005a08058a30039d48016193a4000240800a3d0029b8800c1dca60004277799c00365e9a10003e03e7f400100392c4002a081bc43000c0080a8330bd000e638faa400a00800a3900515480780801727001cd48660077f94000208052a5001f70804e083a81100032c807e65f73800600927580006a53fd400167b846000aa5fc414000a2d70380032168a0c002a0800083194a408046080016100c744801e089338f0000188012080007f5cc4248032080ab5b000250803008006410124d0803c080022d01b008800c2b010000e808303830000908036082715b000c84801413ffac003401b8dc002601fe08005e247e9c017c0c35d4003c08036f70546c4828008011470bfeec802608044450027b08288614e60018c080ba290008c88024080121f0b8600809a08473750003cc80361321200084,
  0x80811d0004e0828a08005d591d89c83e8039bc4007891fcd4004401a53c003c3bbcac000a01c6080008989018001e0d90e4002a08058d30041a880308ea3780036080082301b524803a08016cf000cd8800c080061108d0008032080015101e134802208009710019088078080253d000918803c080223110e75080142249d8000a080143b00144c80560801a3f0009b88022137e2c005a2afa50011c0800f95024de8812c565480018605a6ac000a08026690020a0802408004fd8005c8803811f888001c02ed700002149fd40040080d493003c6c8054119db4008c1408cc026a082c3830004d8840e0807bb3008ddc80062d78b0004c056fb80030080017f08003fd03ddb9000201e6a40040081495f000984808c0207dc000a080ebb700337880120633cc002a0800cfb001e30801408026ef0020388030080dd6f003c88809408015c50023a0800c,
  0x36f17c002208002236141c0802a029cf4007408002ef005dac800a08011ab00a05080120b132400200803c89000d8480041501a400ba4eb3d0001e0801b23043e5480140804e3d00256c802802b0d4001e080078b00a3208044080e0b7000838800408006f10052b0807e10e45c01c4229a5c003608006fd0036a080b408014e708f528804c08001250817e08008406030002a0c4054042408000831b7efc806c080018d192054808c0368fc0082080032b044580817696cbe4001c0800347008c64800e08015d70c3c4080047c3248005a08146a5001f44802a08000e5066990800e08cb96900003480240ebba4000a0801393029bf8802a08161710000cc801a080e6ab00079080780802ba9005e408060cb6a80002e0dd96400f299fec0007825cf90001008013df001110804a083a3250002b4803a080163d00fd988054085248f000180808a0803c3500072c80c0080030142cce48186,
  0x4ba1cc007611e3c8005c080632f003340805e17654400c6372bb8001e080732b001d94800c080035f006e1c804208002cf033ea08008364a30000c080986b001e28803a04b08400143fb7c4013204af08006c09678430000208012080fbb7001964801e08006a1011e408066107e4c006009bddc001e08001010234f8811a07540404c208d381900004080a0424b00000608002a1084324804402c4a400060f06a0001802b15000100803db5000db080020800ac108573c80541122c401a201f32000441e00c8000c42de80002824f150000835fb6000222bef3c00060ec3100080080308503d690808212bdfc002a154fc8001808049e70085c8802499660000140806c650007588058080027702284880780480180356772eac005a331678001e080119b0081bc83e4025a540168,
  0x800f430053888014080a86d00ac70801e089bbf300001c80641fcefc001827972c00980800a57002e5480160805803000660804477aa8800540810d9300071080dc0801faf0cebc8803c080f8a10001808054bff6880018080006b0ab49880240644a000a202880c014409ab18d00000c80260805e4500077884fc1bc5d00072044de4002a03f43800861ca0ec011208212650002b88056180001132b2f4804c4c6464000830590c001c08006f10426e4805c283b14004805c024009c01e8fc00480806ae10022dc802e0706500002100002b0ce504803a1ab03800063c88ec007e08002d7056130801401d8a80052083c46900035480da08012b5036fb080460800d2b506bbc803e0800509005138820a38ede400c4908c4c00f008034ff03fc3c811c0802a550026748166080438d03d7b880a80800511021d688036041d24002c08008bf0d27548138,
  0x2ca6800480904e850000388006026c3c0018103d24006a083b080072080035900c4748062080006106a5808198080004f08000bfcee191005208016f91d91cc80d2054048005a19a2a4003856f014014409203c004e08009f706cd40826408422ad000058801e222ddc00160805cbf0098108078080c4330002a0806c081b76100019880060800a990028bc810817deac00927461b800460a536c001404a03c000c080008308001a51e3b2500300818f950000a480280808ce90100ec800c0801993000a1480300801a6b0f86f480ce080059f019018c37e080009715a1a4807201aac8003a08047870231cc800c0804fd900063c80265927c0009a6336cc002ccc623c002e080fd0f000648801208004cf037a7c8066080055707a0b880900c3468002033704800341e9120001e0a21d1700000c801208037f1008ac080181ba77000245269080012082cdd30000548006,
  0x4274c001c029c34011a080d7cb005c408008080f8d1002ad08052090fead000024802a15abd8001408005ad106a50806c0803f910006088046049efc009203f5c800280800517006c1881948ffe7000840805ca70008088012d8547c013c30b9dc02d208027730558e881a8035b68000e1a378c0040042e4c00b602051000061d26e4000c03f3d4007608599990001e080184208d0001e039fcc00080a66b400f60804459001208802e059c4c0068080099b00712480160858be30001e0801801c530004e081ac330006e4806008017b9036a5c81080b979c012c1ccd0401be08024fb0019d0801e083dec100004c8010103be4007208001c90c1b90807aa4a7f400640800cb9245c3480ea0800053463fe0810265cd0c00140b95f4d000004802a05d260003c3cf6c801a805ab58003e03adcc002a,
  0x8004ffacb5dc809e08009c70529b88016080660100228c801408003b3008dbc8010080031d0202bc800e6c155800244a0d500052888a74000203c088009c0803701000d30802ab1c4ac00341713cc000808036b900d78c81d40804625000b8c8066bd49d00012069994001801c6340052184758008a0eb0ec004e08001c10ac5a880e619380400700800989825e1c80e65855b0049208031030059e4803a08000679a76588096080a3550010a4802a08008ef001a888014031fd0001e0801efd006ea4800a08167230007e080120803c9701a3c4802a080013706fe58800c89c310002c463298006408025bd00075080e6080075100c34c80be0805bfd008718809801c4f8001c4260c00056d0261c00dc080038f1cd0dc808c0835213000304804e0800035080015d0fe9194058080031d35ffe8803008034a5000e5880061476540006080005908000bf02b2010152091e5c0018,
  0xa207280064080b2c3000180802a02544c001e086191f000270802608009550df60c805a08024af010f10806cc22798002a0812ae70021448060081da6d001714802e2c7d980080bbd788000602b60400be08040910053a0803c080045d036708805c4edbd000300803d33024e908066080285d03e954803405078400027870e8007e6d081c00fa106f08012208052ab000f1483420801aa7004fa080460804ce7000e1c802608137c5000238803c080075500731080520a3b3c000618a1a00030d8aec0003c08003595414588018361e480084028fb0006008001250800151066211002008028bd0023908048080b73500b0008006896ffc00d04ab3140042bb1d3000680801271055d0080280c01b00050c92ff000ae0b51d403f4080189b000954803805ce7c00640800bfb00db9c830006b604000c12384c00f0080fa6d0015cc800c,
  0x80007f0800097151ecd000e0800277080040f0061e900241070200016083e7af0000e4801a0812f350008008024139ce8002e08100510001a4801208005150079f8800219d0d4000c08008231b8a748010020c64007808019490653f4800cb08d1c00081497ac000608006410277a8802e0800125014ba480a2adb9f8004e0804c2d0038f480500803e2301893480b808000a704cf8c80ce0800b03007f3080280efa6000a83da490037401dc4802c808002956e54e88146080060d0024a48028080cb53000e4c80200800ae7014b3c803a08001cf126d08800c16293000420503c4001468fa440028080f46300228c80200801183032884801208fe50700001080040800469b8231880142fde200012862694003c1285f4005e08006171b79388074080e9d7001ea08118080040f3d239084c808002a5009360800e0f30a4002208010c901b540800601b4ec002a0803f41058020811a0911dc0032,
  0x11dc18001e5fced4011c0800a674d94448016080004904bac88044080150530d4c080d2081b10f00014c806008007d3369194801002097c00aa08001cd00abb8800c0db310000c1ba6b8002201a27400c208002f900e690800a024dbc00960800fe9166b308102080042743d42480020804e0b000a48802a080640100091483463f0858005a0f21b4010a1fb880005a0818067001c0480a013d58c01b208001cf33947880ee080059901368c819a080035bac56e8801c108d20002008001f301b76080040800d4f08128880144bdcd000960808fad0032e4801e07c70800468fe89c001aa61b48000a959124004e080015108001cd06c4c9001a0802dc7002704801e068db8002471bba000040805cd10004f8804208003b322ef0c80980805e570065448178027bac01fa04d9c0002803dbf002de7be8ac00b808002c504f73482e408091f1000584801c,
  0x81ccd500020c816e01cdb000407fa010001e4430c400185e8f24003008019b1003a5c800808023c908fb848060b5e23c00224d77b00054108d38008c0800bdd003e50809c03ec9800280229c800600852d8007434a620057a020f04004e0801d95003b1080300831a7b000450805a2091b4000c393ce40002081ab4b0018a0802a14f81c00780d5f140028203a8400500801bd90009f48018582824002e080038f032b20801e0811fd10000e4803608227650000a8801e24b64c002ac5d438001221ceac00b608000c708000d3056429002ad078dc00123d37e00022176e1400ea0800f6b0f61c88078049848000e108d3c00d008004ebbf3f4c80cc08014e70032948068834944006a0809e8f000360843401fe280016180001f305acc8002080345706f6e880fa080022d024ad48006080097112a5488090,
  0x8023bf0755588018c741a80030082cac50003a8807e9933e4002008010f127e0d480d6081ba51001650802c08001070743688192062a5c00160e3c58000c08002b3007950802408001a57873c8802a0804f850014c480022eb470003001da7000880366c0009008643f9000120800c0b6388005a08004270246b480f808000a708000c7109b5d002808004090092948006080115f0042a88078084d5b50001c880ea08dd2e7000054818605314801aa1c6fbc00c20801307000ce0801208090230013c4808a026c48002a01fbbc002a08005ad05d40080940801499000e888104080154100a2d08070033390005014d550006c03c2080028086bed5000078804a0800e4b0056bc80100802d3b003da4803c080432500daac815e080118101f040810608020c3022f4481520800101080017b03d8b1016c3e530800180805261002bf88084080fa5b002580808cd2183801c608006b934c41c802c080028308004070142c5003c,
  0x5d3e6400d4080103f05c3cc8006080044925e14080280284d00018080083f8a48c08002080329900340480a80371ec00b408021e5025eec800a1dad50002a0ccc24004208075b9005c58800c080018508220087aa0bd75c003630cfc00068073a9000640803e77016fc88014084640300008080064af80400640802a97000b94801a08142750005488006080058f00a474801c6b6ba4003c08022730032f4807e0800dab00c9c0801a082d1010003ac806408010bb009eac804e080d577000498803e08005d5003c64802a080bd19000178800c1d3b40009403058800140800cb9001870800cd31938002e2cec140026080151f0fadb080f033f49000280800a9300b1008048080174100915080c008002c500a950801409ccb1100000880ba08000e512d9ac8534080349702911c8004080006b0800095023cdd00740244dc00120801e1300e258804008003f10568f880269f2144007c08003370128c48006,
  0x328dc400ce0804133014ca880400866580018080a39f0001c8801808008592e35188032084c2eb00003480067e3418001ea53d1c00060801efd0026b08058080015d01a82080024a32940046081bfb50001b080da0800595010ae480f624d81002522634740028041034001e08002ef0400808044082b8dd000b1881c22f67dc03de08009050096288016081752b0023f4800231fec800100800b8d0024188018030e28003c47d6c00036038dcc002a2e4a00003008bb1f9000060805608745ab000044803608010c1003248803408000bf1825e0803e0806fb5000314802e01ba68003e0aed6c003408093430095ac805a08aff000240800593005b98800c0800043071610803c0802afb002aa88096080041b073dac80324f760801ce03b014021a08002870128b880625295c401180bc184001403de9400049c1d94002a0800e092268008006,
  0x87b0af00019083782088a00060080abaf002ae080100800fa3004b00807a3ab41c001e6c61d000b209a68c0066080654b002220802a450144000608000c703084080e001fd80007808003df1632b0807608190f300027c800c05822400300800185010efc801208036d1005898800e404cd4001c083451900024c808008165e50003ac8034a3f7c4026a08006a389abe8815208004c71ccb74803408032cf02b23c8098080028700e7dc820a08002e30354e88226087be6b00009c8044080041900d7d480280801c4b020d54805a7a66d000301e4a10002c02c798003657ccec000c080016f080048102fb8500488d423400302d9cf4005e083bfb10005e880260802d1f003094801c080094f056bbc80180808ed300138c80367941d8003e080092b0139ac801e082b7cf00041080820cc54c00120801ef70035588174080000d080003b658381025a080941300028482260800445013f808026030fac00b8,
  0x800e2107eea080e4080085f06f708808c07fdc000640801a21001368800c080157f00df20803c0a5ac80072748b8400360801a87002598808650be94003c0802e370028f48052080c56f000150809008003e50786f080b026fe9001720347640068080188501982c81140b393c000402d1ec018202049800b2080001f14493c8042080074598b560802c0803a3100a588801c01ac70000208001d3065ffc80120413480052020dcc0588302934000c080147502c04c803608004ff012c9080446b03f8000c03e9f0004c2baa4800180804c2101654880c631f944000c02ebfc002c020f84000c0313e4001e08149b10028788036040ba400d020ed640050089f6670000a4804c080041b02c1848002080258d00b9f0800a1fe384004a0800aa9064108805e0807b77000fe4803808063c0114080006108001a3393d35000ac4e5a002a8,
  0x8003013ec810801c1be0e800060808fef001764800e0812adf000790802ab8d1640022d31da8001e0800d550342fc805c080019921f9bc804001b654003606fbe80018080a0d900a4b8803008008f523e308812c08002690be410803608235f70000e48218081027d00071c81721a71b0011c035ac800dc08003f5089f408038084e0cb000050826e0a368c0002080229d0186b08064102e28004a68d554000a08005bf518700801803cd5000380802f5700106080a6080153d01adcc802401e99c002608364c30003808034080038b066cd8801801bc1800120803d9d0011dc805c0241b401a41dba0c0204278b8400d28dec08007823e358000a5498f4002a049bc0001208000fb0800373010cd50126180000d2a46b081ca08016d3000b8481e6083a459000710802808060d90002a080062fe2e40006083295f00043880080809c7f00ba08800a08004e103fdec80a2,
  0x3b530001e0d14f4005a08042190005c0802a080aef50002248022080eed5000d088032161c9c005e0800f31099fd8824022633800b40803469032160807a01acfc0046080110b00b9a0819e0d3fbc001a080007107139080b802b1400038083c7f70000508040202e90001e0804bcb0005c480960805435001de880146236c0003008060230039a0806a0800b1b07a16c803e03ecb001f208080150009448006026620001e0349ac002e08020fb07c4e8805c08012970022d08172080f5f90007d480b00854355000044802e080075118f3f0800e080199709e114807008016cf009204806e080736100200880ae08a182b00005c82fe08002d7013b008002080312d00083c803a062958000c08441a30001b080120801bc500443480360343e0001401a8e800302a1c4800b22b2384000e08a5107000058801c080127310ab20805a17969400aa081b03b00036881fe0800af10023a48156,
  0x11667000060fd8b4001403c90400060c7e70001c080059f003588800208001eb00c5e481b62073c8009607b6ac00cc0817c630016ac800c0995a4001c080195b0020f4801a080377506a240801814d17000ac0212b800421c884c000c08e6bc001413e04400280800c890030e4804208002ab08004270092a1002a0800d2d003da4808401b9b4002407b75c00863d29500132089accd00002c80fa0802681027168818006ba78000c0802479010c8080500800d3f004360800666506c000ace8ec0009e080074500b5fc800a08001190800335080491002c08011d103d2888064a5675003840802b6f006cd882a008002bd073d588014170c60000408006797b0c18800602f1e400566a50e0006608018b3002b0480840800abd14bab4800a78a368006801c7480016080103f0455c480f2084a8e1000448804227863c019c0800b9317898c80b6,
  0x1910f0012c164a58004808013491e8f98800423ca00001e22b6e4003c033564001e080006b1c8690809032a57000600bdbd000720ae5ac0038084768d00023c800a08e35a50000488080088ca0d0000388028040548001e080023b1e24848096080a5fb001bf0807805c2e0000601b7d4001e080302300be68800e096bec900002c80ba0800e350b06988034183c60004ea0ac7c002a2e8e70006e08cf42500001480de29f578009c093d56300002080280800259147690805608067cd000224800a329bb000060800f290019148014080028d59347c808a059878001002bf3800240801ebb0488a0803008000891b0000807247ff1c02580801d0900e45483da1a7a580064,
]

theorem S0 : RSFrame.seg 52065374000000 52065374997116 0x410400000110500114000114100000414410014410104104000000110004010004104000504414400004510500514455554111155554515455515555104455451515555154555554411555544451545555551554415455515555111451455451555555551450511555555155551511555510455555555555455555555555551551551555515555555551555555555555555515551555555555555555551555455555555555555555555551455555551555555555555555555555555555555555555555555555555555555555455555551555555555555555555555551555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065373991808 0x0 D0 8027 = true := by decide +kernel

theorem F : RSFrame.finOK 52065374000000 52065375000000 52065374997116 0x410400000110500114000114100000414410014410104104000000110004010004104000504414400004510500514455554111155554515455515555104455451515555154555554411555544451545555551554415455515555111451455451555555551450511555555155551511555510455555555555455555555555551551551555515555555551555555555555555515551555555555555555551555455555555555555555555551455555551555555555555555555555555555555555555555555555555555555555455555551555555555555555555555551555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065374 * 1000000 ≤ n → n < 52065375 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065374000000 52065373991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065374 <= b) (hhi : b < 52065375) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065374 52065375 RSData.cov b hb hlo hhi
