-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065472
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:18.209616+00:00
-- url     : https://prove2.me/submissions/f34ddbc0-ef43-41bd-8203-4e2ad05104e5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065472. Every even n in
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
  0x801d7b13c17080140a5b98001c082ed1d0000f08020082610000c0808dd3003088804208010b1000dac8070080004f07b1bcc06e0827df90004e8802a0c19ba300000480220800a810291c080600ee68000440800761b462c8819808002a136e6d88058082b6f3000558800c0800167080017f03a201002c0ab81130000088022084e2b300018c81f80807d090001d482b408188a70001b4800630000056fa0008016185e44005a08235cf00012081e2023bac01206c598c00060800335060a3080340a11a800c64a433c006e080b85500044080820800175080043f0122350024126c840096020fb8004e32d66c001e0800aab013d10800cc399d8000608001331aa144804a0812077003a7880780809161002ac880220803c29025f2c8020080094f00e2f48034cde69c004e08007ed14e740806e0803f5901861480285a72240062080044f01d570802a080003d08000ef0adbc5005a08036b9000848802208003a9080097100438d0056c0857815f0,
  0xcd8dc001e2e4ce000160b38bc007a03a180002e08006170064bc800e08044a500cba8800a0801a89063f0c80321bce300010080026508002c50067510024080085300463880c20826861000a0c802208000bf08001d3121f21004e080003b303c8480cc080065b11c874803008031b1008a6c8066080003bbdf9008038dba6f0075c08006a100d4c8814a080062b119854806c080010f0394ac804c01ba5c0042085420b000030801e0805afb002d2480180fb67c00600801733006e04802c1ba71400060e5040004001c8c0000208005150105a480540805a1f000d54800a4f7e800038080150b000eb080827fa97c0002258b780034080006d0a87e0803022ee400096c60d44010a080040924370081749e3b580154032730016297718404dc01f7ec000a0806073013aa08036122b4400120802afb0b6850800c080134523e78880560811cb3001cc4803c0800c7386b5ac8022,
  0x8011c304d274804892c154009808c1440064209b2c00140bb2d400400a34dc000208008e10397608018023350008a0dbcd4004208012df0058d8803c0dee2000ac1a1be802120801147007e0481fc080179b0b15dc80b46d90740216024408007a084f44100004480400ec5bc004a0903c1b000010802a8d128c005808003730574d48026119900006c0805827008e488018082b199000c98811485cdf0008205d984000cceca0c009e1c86b8001008003e5003df880260818c2300176c803a080006734e978802c0814c2d0002c0802e0806f7d00c7ec803e3300e800940802c230030c083e60800427006b14831c08000df1e41c480326a2428006c080177708f50080120807cdb00f1cc8052becde8008404ca1000266795040016020da8008002d0880046093a5c00500832e4003c2a1c84009c,
  0x800fd3028590803e0800119323ac4804602b6080014610660006008045a3003b60802804e57000ae1d120400e4080927500042c8606080335f0082e0800601bb3400687801fc0012080074f003560801008007cd01398080c208004b1030ecc806c147a6c002a082ac190000d080060800dc74cea9c80881527fc00440800b2d20bd74802a264d180010082237f000d98803001ebe8005c025ee0005a05a0640016c2f640000204d28400a008062410029dc800e0811cff0003e0800a080728f00e10c80aad0d40800604c86e8002e0800337035ebc800808054490050d48034080071f0086c4811a080224f005bb08470030b3002c2026094013408006a131fcac80169915480038080013d080014b05b8890004080019108005cf0134410018080293f000e70800e130abc001208009ad00569080280800bc3001e00800e160bc4002e08000c117f2c8803008006b90025c8802a,
  0x8014a10010a08004d709e8000c02c1000080080704f000200800aae201c0114080016f01599c809016341c012822330c01122b56f006b05a09b00180081f141000f10801c08004190358c8800609938a100000c801a080f0e30001a8801008002ef017a48800e082f8d30001e480400423cc0006b9a5d0003218949c0006024fe0003a6ce67c004a050818001c08030ef0014a0802a080949700057c800c081037f0018cc801a080015d013240801e6bb87c0052a735e000ce9522dc067e08b86ab00002881bc0965fb500001080041b59280024080098593690080181fc350000655ca0400120812deb000ae080660801bbf02499c8008035c24001c022ca4002a080026900e3e8802a082a33b00033c808a0800ae703405080240938dab000018800e53ec1c006a0818d690005b8809c0868423000120803208070910017bc801808001372abfb4805e,
  0x260b50006c47ecf800de0e1bac008408021b50064ec819e17b458045008086410010c880440802e2d02b390805e0e2efc004208003c701d7908036a832dc00060800a81c4e618800e2d443c000408000e307ee04808c08001611a369c804cbe569c00385f7e54000a042900002a0829c29000114801408001c10d9a0c801e73965800120800a3d00265c801e02f918015c0800a490097f08016080a90700029482f602045800b40233b003f60800dcd33e0e48102080149f0413c0803a035e1400500802a6d00502c802a0802b3d003368800a4cbe04001e03130800120804de100426c8002089becd0000a080782794300082080384100201c80864f2e60002e080050901c674802699b758003c0197c0004c080119b010188800808cf18d0000388010469d8800600802acd002178800e0810d0f00334c804c0ab21c000806e41c002a,
  0x26150003c080202d000968805a08058f901cdd4804208000e91ebd2080123e246c00160804b770003f0803008001a5163e908044080de0b00101880485e64f8000c01dd40005e0807361013e9c802a0834025000690808c08007cf0370788022119e2c00320800eb90011f0800a3c21e4006238418800c4497f10002a772af400864290b0018440c81800600800167200388800652302c01c2080235900a5a88104080393d0527f08330080033505bc70801e80465c004009435c0014080836f00187c80220e4498004a080016100a964806448900c017c0806b27000ae48046081cc33000138803802fa28000c08009430217a0807808005ab002ad0807c5781d80014893bd0006a3027e4001e08002bd0b9dc0800c05f9e8003e126a94004e0800e57001d908070080bef9004a7080f8080913300544080c4115ed8003804d0c8001c,
  0x336940003c080d643001e288040080386f0010c88018080038f7f3518800e08060bb025d2c8030b0f89c00540800cf101705480120add70003008000c505695080340802135049f6880204e0758004e080099b00279480101fffec0054080d20d0007d4803e080114503dbe882ec08106390009f0835c082285b000538802e0802a13052e24800601d6d000440800713031d3880466dcb0c0122456428001c0c13e0004a080570b0038bc80460813c870000c080240802a2f0075a8806c080001f08af608006239d3c000e1000017d1b4a8805a080045d005e04801e080055d021e48801e0809faf00e9b48042a1ea1800301a3648000608090e90022cc8018019cf400a60800c250019e080480800abd0cf3f0801408010e70af6b880760b883c04bc08396df00021c81347c42e400540801edd006eec803c081394f0011b4805801b8dc00269746c000180548b0002e0801951007e248032,
  0x35afbc011e08000e3060ab0811008000830464b0801c5686380002039a94002a041920008a0802ba90451dc81ba0265680020080062b854ca88012080240b00b29c8028080015103846c80ec43c9dc00401111bc002a080007108004c10211090042080008b080009d03080500261a0c18007e09ca64002203613800c03c91c805c6800fe4000408003ad03009c800208005b3948d9080468c08bc006008000950800097020d3d0032cbdc20005408034d3015e08801c062b800050080f91d0054e08076080403100945c8012152730005c0801241002fa8800c0804f8703bc00801c08006410029b8802604841c009c080098f006db480585527440122290e1000c028b9d000dc0801517001758812008064670011b880ba6da3ac026408000ad48662480c2087e32b00014880fa08054c50008048038080097704615480d609aab801220800dd358e3448030bdaef40012,
  0x1263e4000e10f370008869d7a000bc633478021608001c101bcd480ca0971880024080f5db000d208044030bf8002e08001a36f6eac801808033d30226d480360257a000f6080281b0020ac8006081b74b0005588158045ec8015a0c1f14001e0800551006a98801808997e500001880140a8e50002408000ad071f788078080166d0592a880c40e01f00020035770017408001371edaa8810c2284b000ce02541401541a2d1c01500802f0b000c9c807e03fb1000200806c55020a508048082402f000100809008032a7034f6080540802fdd0088e880b2067d04001e0800751012a98802c08084e3000ac0801808139510005908016089299500003c800c0c5d5400a208887800060800aed003b4c815c08022db00195c8276037ae800240affb000264990cc005a0800b99003b9080125f1374004e080052f1ab3908106088b9e500003c805c,
  0x800d1f05cce080063f6194002e0804505000a68807408e99000180dca6001fc08225d70001f880aa0619ac01180918ba100002480f0080bf5d009aa480980990740058080499700d40480ba033930000e08350210003c480ac0501fc0014080007137d234804c64079400aa1b8708035ad1ac4c004c080487900096c801e032ca0001a080705100161c800a0800de700ebc880080802fc30243e8802e08029d70267fc802c76031c00de0801ad700b9c880720804a230125cc824c55b5140016084fcf7000150813a03da5c00ba04db8800f408069d3020460803659d9e4007e0816d390001f8803c08002d7008640801e04695c0006080007f0b7cd8803c08006fd25f500802c0800f5b0021b8802a186fdc0052080003d1bd8908002081bbd70004cc8040080acbd000174800c08003d7043ddc8066080040f047bc8809c0800b89002af0800c0801091005f28804ad9f294004c,
  0x49119c005008039dd000dc4802826ff64006808001fd10e0ac8006080245f0c7c00800a0801fd300b754801a0a6e48d000008801c083c01d0001808006083279d00006c803608009c7064c68801a0bf2dc00840800685214a6c80a2339278002a0a54dc001e0759e8004c129120002a08005810047ac80240803be3000444805007b6a400221b5a600024aa4dc800cc0800eb90024008114b5a688000c07c740006203a56400100800c5b0557f4800e08015490032c08022078bc4000c0801c73006d5c802c02b03c005e081b2050016b0801208747403ae080c473000330803801f120000642056c0004080030102c3ac80a408000d30716bc80160353880068080204705cac882da080900700d3ec815e35c8780072080336b01220c80160855c190001f880187cdc28005a08172bb0011f4801a0800397006890804284e4640022084e86f0001088044,
  0x198f4017a0841ab30001888048080b28b0008a880820898a230000cc809e4fb5f8017e081230b000444817c358f0c00360805d6d01c0a880040dffb00024080321d0030a88014080fc9b0001a0800c080136d0196b8800401a2800060080023b080042d01374100d23c22ec004408002b30777348226080534501246884160fb90c002808012972c4c54805004408c001e1099d0007c09133800f05dade8020a080035bbbc5248018089c0a70000cc8008082a41f00007c8030c84a24000408090250083dc8008061eec00a00821db700060c800c06ddc400260b28843000008804c091830005c12e288001e080107300f5b48016080018d0550b0808c09ff58006a080044f02427c806e0803e050009588150560d5800540865f05000160802a7be2c4001208061b5000358807801b80804b408016c30025b0811083f5d000540802ff9086c78802e08010f3157b3c8090,
  0x800b6505ced480324c3bb8006c15f1f000d8080181d0984a082f4686eb8029a087c48700008c812ac8ccd0012e08024f70028b48172080119b001b30800cbd53b8001e0801993002d6c802608045530508708028080db430003c0805c08000ad4e90988024081c6c70001c080180804d29000a30802e080e29d00708c80420361b0004e0800e5900c9e4800c08004cd08004fd00caa5000831d94400dcc1b24c006e0804453017d88802808029a700d608801217a804005a08072b3002fd080680800dab00f160802256ce2c01ee0802a73000c4080dc372018018c1e4b9001e20800c41077fec805e3ed990004208001f308002c5014c95000808038470006148052080044f081a38805a080024b24fcfc803232f32000a00800133023be08018080047f0038d0806e08ad6c0036080276d05112880b83cb17800445232d0002a133c3c00ba0805083004fe880340803f410003c0802699baf4009c,
  0x8d54c0024081de8d0004d4807e0d6e30002c0800985182f48803c0800199029b60804c08002951e7ba8802c080c277000a30800c08087a1004d0880c602071c009a0800b110077b880201bcb98000a0933d1d00000c809c08000b310d5ec8018080085d2473d48018080134500a38c805446dd6c000802768c009a1c3800004a08051df008a6481260912e0011433ff280066070184008e08667cf0000908020579350004c080134302230880488095c8006e0814e5d0000bc81e6b5d50000480acf3000b2080634300153c802a0802ff5000528801e08005990751d481c20800035080011511e15901d008002dd00c48880540800565404410800a065a0c005408061870006b48024080019901143c80060800d790073e080e408030b9022ab8804e0bbc740032087df81000028801e2493d40022080030500493880f0080015b03f738801a0800c0700175c801e08009eb66f1e88004080052700a200805a,
  0x95968001c072db00092080071f024d84801008000951733948024080010d0800257017afd00200826d670000f4824c08150b900035c81240580bc002001d1ac03f60818f59002578800408081b300d650804209b4e9d00000c805c080047f068e0c802808000bf08000fb012ad5006c08005952b60bc800201ae28005e0795fc002408003719cfaa48012085936b0000c0802c02838802b201d30c012007565c001c0a901bf00000c80060800061080013308e981006008001e78fdcc0803c080017b0b4258800808018b91dff78802e080016f099a7480420800c91001ba8800e080027764e9c48046080a24300105080d2080031d05c2d480300800bcb018654800608007ed2494e0801e716dfc00480800527396a5c809e059b48000c080a60d002a8080180919d000e40800be1541fd882a00b5c580010b53128005a04dbd400320809ba7000410816c08008831077a8839e081354d00067c80ac03ea8400060824c2b0001c88072,
  0x80118d027b04807a372968001e08008db00e90c80721a54d8007c08005d5019920810432406802f4080ac9300461081c208035ef003b44805a0800f4300594880cc23e360002a0801a030279348066080001f5330008094080098f027b2880fc138ea0002a1acc7c000602328000486cc5700002080cc9100011c81c8085ad4000a0801b050074b8803c060630001208048f7002334800e080091d007eb0803a024edc00c0080035f05307c800c0826f8100039c80060800dbd022b78801297823400060810e49000f4880da05255c012c0810001000cd481d20801e4f0b8ba8813a940c0400c60801835146f6880580800ae51d1c1883a2080118100498c803e080207d015ba880400c4d2800500807361008a8880060805989004cf480404347b4001216102800840a62900012498f9c005c0660a400e2080543b004fb0808c87b1f8000c0800bf5044080800c,
  0x8004cf1c265480080802923010d5480f4081624900014480560c4fd80028080aee900715880560a253c0004080745d00072c8018080069d002de4806e082aa81000058801608060d9001e6c80440297dc0030136334016808000bf051fa4812c08008bd1b029c802808404e900021c821c080147103ff0c81a6079208031c0800eef02acc0804a08000a7080040904177d0042080a6ff00b2d8802204a36400128369400030080025708cb208036081bc77000144802a08013692cdde0816e08001f73c837c80086bdbb4006002b8bc001808000b51a8f8480183ff10c005802f10c015602227800080805a9d00bd38803a081cb9b000d8c807a08002d70085c08030080033d0a8ce08168087503700007080ac1a8e480408080002f0f8ec880c00800a49012768808c0804f2d0021d0800408043c7000888800c08008e10101d08008080565d0084e080280800be1086af0802c0a071800300800cf1002dc8805408012410025908022,
  0x958c6500002880c01700f8001c44025000360800b7b0170f480143e814400b808001ebbfad2c81d6080a7650001c080ae03428c00a208006d3003aa0807c028788002a080ef4d00198c80bc080a691000944800a064f08000c080287506f630800e0804801000a0c800425b36c00180800281008514805c08006df016d0c800a1929f0003c27dc68006c0540c00074080019901f4688234345790008208013eb0073d4838608030d70005e080400808f830080a080140801591006448800a0800c9100f48c8050080c179006c7c804017628c00060807c3100c6a880cc0c29a00006090f9f700002480323bfb70002238a89400248f3a0c0018080189d00f5f480249233340084080059501179c80320800043432880804087cc00003808004a3245db0801c080253d000d08803e08093b30015f4803a080017b16beb88048136b180018080a53b0014b880cc080125f2022f0802a,
  0x8005d5013008802605404c001208023350013a880040802a1d02be6080140804807000db88016502fa4001804865400200801d35001694801808080c900079c804c027024000e080cec90050a8801008018eb0244c88054336090003c0349c8007e0898dc10000b480260c1f300052080135d0116ac80020800e09162788800a01dd9c003215a6f0005a351d54026e080018507758084280812f71003310825c0801edd01ec488026080109d00a7e48052083a8f10000488002085684900016c801e0555e8001c894330009808003d19405a0801808009550048508048080009d08003a1044de1001e0801a11000fdc80040804d6b01a184803008008e10097d48002702068004c080010f072f608050080004f15c5c080467c8a44002008cbe4000603f158001078874800cc2c48700038a91740003c0800557011068804c080026904cef080020800b1101639c81a2049cc80320,
  0x8034af000690801e08092c30003fc8176160a68007c080348b03d6b0807408035bf00081880460802983043344801a08006ad1a65a88012080320900140c802808160090006e480848d255c000c08006df009144801a08004a969d8a0800c2d7238008a0800293007744802e080bcab0001c881700803037021bf8800603475c002a0d58180052458afc003c6a8384049a0752d801f6080587b004f148210080c64f001e3c8026080204d0200908024080082752df08800a08000b308003370a761d00180802ce30011048006062568001a082a7e1000104801e090fb0100002880660ac1ec0048794d64004e037930000c080597b017a28800a08045d902997c803608004194bbef880386284080024085b2f10000a0808a265c94002201fd28003213d9d4002e080a4d500184880aa7f427c001e6dbab800d239a2ac008e07be5801ac10d020055008001992fc7c08234,
  0x8068bd0042b881480800905017b088078080004306487880b6161cb4001e080303b01d8d0803a0800337068514807208068ed0040c8800c04e540006821bc5001aa08003f118f37c806008013192d65a482100825ec020e081c46f001620804e82a1b4000608017bf005928809c047ac00006036ccc00123c1e900098080191500f0a0803a11823c012808149530000f480221965a8000e20d77c003c0803c9700254c80060800b230292d8802a0800c95251d7c80169d2b5800624db37c0066081f11100012880600ae538500000880340bec80005c08d358001c08008bd57819080324096c4003a0813b1d002cb8810e0b201402360c4970001008000c702cb50801808018550038a08080080808f000f208070080023b15060083da15ad74001803cfbc005401c4ec002e0800d870585a8808c0801aff080800801807dcf00034296238003c,
  0x80025100a214801c08069f700a7dc802008126ef00022c80ba172c30003a0804445003bdc801a0804ad500068880240800925018ce0801e05030c003c080fd40018950dec004e068f2002a60802a6b0056a4800a08003e5025f80801e080451100792c8078080263f05b644808a0800503007740812e080051b0040c4828e23e88800d6219f8401b20b6e2800a208000b30800185178025001c01a67c00840806e9501ca948042075b70000c080134f001b18802008084950139b8802415cf70000a0859bb500012c80260800151037b1080d608002410385ec807a01af5001a208003a10054fc80b608004630048a0802808018710014d0807208038e100c294803e1e4330003c1b8618028009b988017645499c00fa0824bf50000a881a408170e9000150804408009890118e8800c175c10005e3c204c00200800313d659348066077888002e039b94002a080157d000ac88050,
  0x90782c00220800f25098b80800e019bd40016493098008a0250a40014d72b7400460b5110002409e1a05000018802408021f1000f60803223564c004c080020b08006b900fce50020967784004c03dfbc002c080c1bd001ba480160818587000198801408301a90003e0828e08006411565d480c004b58c003408000df26670c803caf9fd4001e0bf2380048a4842803c6080015d0a4934801822bedc0014a729cc00586caf2c01c808007eb01b75c803809027db00001c80180806ccb01442c8046080cdfd001128802a08428b300003c803e485cf800a2080040901828c80100801ecb18b2bc8020080184d001c6481000c3ad401be080f48500014880540ebb70001807d200014808008ef080095f001d1100e0027e3000602e8bf0005208013af00bdb480121cd29800080ad3c80018083a1d500006880be026fdc006c08005e718e28c802c,
  0x750df000700858523000030801a49e20c001e08004b12ef160826408079f700642880700804955000c188078081551b000588802a08678a7000024804e0809145006378806e081970f00142c8208080521b002a3c804e0801c27085a70805421b6e8001e04595400d8080357d0023dc80c2081e30500135880307c79a8000a0804459041034800c16131c004e10f170002408008c339d038800c08001f7007530805a0453e4003cb4d23c008a57e790005a080201100bbec80180808edb007d04800c13e6e4000607a148001e0800313080036d00dfd50008080006b030cd480960806647002410801e0800c770022fc800c0c2434000a081bceb00133880320ee8a4002208000530800059055da100500800751010a8080780c8e7002e87cbec0021c0802e3701977884ec615e500018080094322b880801c083a717000078804808014cb29b2188006435c3c00481f4c9400024df308002a,
  0x4e6cc00480801d5300207c80260982bbb0000108024adc2b800160803dcf00198c80081d110c005a080386f000f688084080152b000b90802808001fd034260808008000b30375208084898f28001608015c10477b4801e02af90005a12257400020cde280028080010d08003d7025999001408040bd0004c080060800e870c14e480ae08aec19000088802e045c5400785016e40110019894001215b1e801420800b93008dfc803e0804ce1001208809c25085002160800281023a4c838e3bf0e8000e2010c400a635ac600006088b2fb0000b4807205d510000e08000532b9bf48016035958002a0800abd0084848092081676900223080b808002413ef0408030019e60003c080050b00bdd8802c4901f0009c0801df515623880e4081dcb9000b5080a2080017f010504800c07b7e400340812e9f0000cc80420801cc907a418806613b6b4003e080008b080042705df8101c8,
  0x49990001008860950000f0800208014210035448064083560300009c8078164eec00260800f0b19bbf880780800097030548801c080035f03fa8080920457c40022081f23500064880140945b000423afae4001c15a85400140800071c1bdcc801c0805f110075e4801440d5e4004636042000c802567000f0063bf000780cb0c001807dc74001c015bdc003b6bbe9ac00e801e87c0032d4342000180800dab01b890804c131268003808008a5006478809408000c708000df472ec100c0082d94d0003c080121b40ec006e561ec0001608002b303e5bc803c080997d00a62c801826880c00b437f7ac0060080302900092480d40854ee10001e4807e080930b001ba080241ddba800c45e2bd0002c0800223a17e3880120802a55002ec480a80809fc1004bdc80520800565003960803208021a1012d84882c085b87700026480180233dc0054,
  0x1c93c000960ef65c0052077d90001e0800bb70052148060080006505049c803c2f637c00140215fc000408252df000444801e080c99d001230801808018f5017be0802005faa0001608044ad00893480841262dc0018029b7401080367bc000208055a900803880c4094b600134d613c803a82869a80090080172307527881960803ee100174c800e08004cd0c74808022020c34008c03f2cc001c407d2400980808dcb00b854804c08210eb00009c80840800dab0609b480fcc3381c0044080103d4323bc805a1af108004008017f3003918800e7c0f54000c0a3bec00520801a2300291080127a90f4001e04fbf0006208013670015ac80b408017a50020b48060080023b02e1ec80220800665004e00801e028b84002008188750001f48166080221b0006d8825a09892c03ac08029bf01dcf4812c08003016edda48036d310e8008c,
  0x80483d0022d8804008044830040f8801408824e9000100804002e980001a038264004c0800b5777103c802cc3307c009495b2b400300800481020f1c800c074664000c08151b50021e4808c08c59c03e4c02434024c03dec403c60aa8a00036321fbc000a08042190044a0800c080db250034f8808408002cf005100800c02dd08004201db8c004e030588001a05afbc0064080051b0032048014080092f012e0c801c0264cc002a6b92f800262f8084006a057e58003e08434f300049c82a0080183b010aec813e08214370001408028080277f00a410800c080bfcf0002888020a0785800281ab5780030037338002a0da8ec003008061c70018cc802a0890c4700012080d842e550000c75c318004e583644002a01b7c800500800c5b033ff8800a37b1ec002a13b8a000a80802405000cf080c8,
  0x803b5f004948801c302700000c2e09c800865f0e9400a8081bbef001dd480060800bb900cc8080220801885109e0c80142b9ad40016ba0708013e08069b5012e3482a00801ddb01409482b86c30cc026a080c0b5000918802a879a7400840800c6125341c801e25983000fc0818bd50004688060065dd800326e288c00300801e6d0b975c80360818f55000098802a08013d50de3ec801e08047cb027f98800602496400781871bc001e0811fe3000be0803c2f6d68002a01ae6c003407cf5c0032b96048006408027af0080408056b6a29c03fa1272600264029b08002082a558001e79a65400120801127014de880180800355121e38803a080098500252c801a081ee350001a0809a0805d3d01e26480560888c2d000080805a8e2e4400240cd1edd0000048096065de8001808001cf08556880160821a790000b4808603b7500024,
  0x800e7d074130802c0b0a380046125e14003c0811fd1000234801204fcb0015008000bf05619080900804261006a508096287e5c00c601a29800d40800ac1001d50828609c5dc01580805da300352c806427ec940156089a0000189316500054098dd80038080ad81003218800c08008f904be60800c080224f0076a880640801e250009c080f20803f3b00083c80600801feb01a37480122901b8001e08027a70adb0c8004535e24002608027b9092d38802a08010f30016b4800a0d8c00000808319d5000050805a0aba7c028ec36f2000580803139001710804e080006103f00c8026019e98002e0984e40092080170902091886245363c00058080003b0674d0804e0450b4002408012cd007ee48030114a44001a080018d0443a880242a92b00010080003d080008957fb7100360809e23004dac802408089fb001a7c80de080011b08001b106dd41001a696a34002a,
  0x6f9dd400140bde84006c08f02db00001c8046080005908000e32743c90084080010d010a408032080017f036ca48004029a9c001a0800407016c60838808007b5003ab08006080008b0221dc81ac080135d0029fc80ae0819ce500053080f020f4d00238147a80000cbb3d8800740401800088080078d18d41081aa0be44c000e310c000010080e6bd001c20804e1514dc001a0803835036d90803c08584ab0001888004080ca07005b50809c080011b06a0388074078550008e02393401c4502cb400180504340028080033d004c5c801e583530003203247c00be0801499009990808c080082391a7e8802a080402100238c859a4ada700006080b4e5000334803a3c7b90002c082249b000ae8801c1abf8000022f5e8c0010b4f8dc0032080136d33d7c8805e0802b3f003c2480561210900040079d700098227660004208011a5002e7c8046,
  0x8011f5020070800c0821f73000348803c0dc6e0028e5872ec001a08000b5303310801e08001eb01070c806408028810023dc814c01dcd4035e080015d00aa58808c0260e0001cceff580042080006504263c801e02b9c8001e0fa584001408011e7000df4803676cb0800dc080b903000360805c080841300026880a8080025724f6e88034211ef0008c09c2680012b47c7c00063fe318000a080024b46ab4480206b9914000c037f6c01020821e890000c8813610e4ec00489e51ac008443b3b4003002778c00380805093001ed4804c1b225c04d6042ee001d8080436900783080380800277032f00800ca4fd98004205a28c005e08010af064b48803c0805761000e70801214dffc005c0805d470077cc803a0e33a0000e0802f7d03481c801e080080500d948801845d1a8008e081604f0001a4803cc0f9cc0078,
  0x32a5c007c08add40254080041924006485d0058dbc02460800053080022d05bd99003a08011a50025d4807408e46e500004480960802a890091d0802208000f10236c480120f8e08000e028a5400100518c400a808002d7080064d00c21d0002021bd800400800ce5063228801ad4338400043c3e7c00180803701001efc800c08008ef0031ec8054066cb400380807f6d001f548012080c7070059788036066bbc004c08513df00006c817c080060d03219482ca02a2a801500802a7300356880660801ea1030124803417ba04006c08067c1000d5c8072170d4800f60807e9d00021c803c9f47dc000e0a6448005808010790078a8805008004bd080059900870901ae06b8ec001a03a678002a1ab3b4001e0373e8001c16e8d0000c08092e700043880720ab564000e18632800047bf5d0008a76875c00a4220ba4000a081458b0004e08018,
  0x80357700042880f40803f7d0008d0809e058afc005e0801723156e88801aab2f8400521ccfe0000805be50002a1d791c002e080008b062ee0801e080151f009f84804808049030008ac80d20d629000540800bcb005808800608000431867bc802a360eb8007a0816223002c448004080041908005cf006ad5001e1a4f9006d8080001d37c80080020808dd3004f1c800c07561400060800b470100b880540262900030428870007801e260000c08289db0003f8801e0808ed3006dcc802e080e94b003cf0807a0804bdf03373c804e08016db0015e080340804e53006138801409158cb000010800c01b0e800a001f54800420801d4100146480260c5d08001008000fb01606880262398f400a08c83bc003808344f3000844802a08021c7000fc8805e08001c1021e34805a0833d91000768804450a580008849aaf000060e7f24001a0f8390001e093ad970000148018,
  0x6c92fc001e08072a300619080ba0e6234000a08000d3094c3880140803703001e208024055a78007c1bdda0008cb491b8004c08002b30121b0832c08000c11a3ca881fe08770e30001b480425ae5b80016080045d0228e4811665164000040806c290059288002076c2401480800175638b7480021190200006082736d000e248036080015100d80880b408002f90fa940814408019330469a8801608172b70000b480e4080042d00ab9c801a0f48b0001c134c8800440b38d000160804b1300e0348060061ac4004808006d302d92480180800c61013d4c803c0813873000aec803601d94000b02049e004560950f8300001c8198375c1400100608ac0042080062f37da6080262ad3cc00589981e40048368bbc000c080d6310002f4800684a5300030080a585002010802a0803d190024548002080279d0008f88064583a1000560808e910002a48096,
  0x80139300e7f08012021d2c002006b1740058080df670001a48050080181300427c8066022f90006c0800fa101b0f88018855f5800460a033bf00000c800633897000900801d5d01b63080440803f3d0278d881fe52621c00ee02607001ac080018510f1988072200c3c000a26fe200024a98d98003808004450e8a988022080100f00d6bc802022a254007c06aa940038080007f0f99d480220803f3705ff88801a2c3a94005a67273000040800dff3c538880740802b13000be0801e08fcc3b000014804e3e4c68007c735b70004e19332c03f60803299008ec882e807f848003c080006d052d40807a08017f500ae7480540800d8d086474800616e1a8001c6a8120007808023f9000bd0804802bf20002a080018d109e6c80ce38e6d0002a08127bd00017c8028083e83100003c80320824a3d000cf8800c17ea50000c08000a73191088036,
  0x2b38e003281a0d30004803a080022a088d2fb000034804c7401fc001401a69c00100853f5300003c802a0838dc50001c8806208079b7006c3481c0028a1c005a8ea100000c08be48002008012c1026578805808091ed003d6880f2086d3570000c480b20793b0000e086ebc300002c822204fc9001c20800f670035848004080571300c54c801208018c100ac2080140808ac100c1b88030080035b00b1f88022b024c400061440d800de0809d9f0004448012cc832800680a34ca3000008806c08025cf014d40815058aea0005a09bac40010082fbd30000548038081684900071c831008073e500039c80b408025bd0076ec803201b790006a080003d13b4ec800e023a80000608004cf08005bf005f8d007001e06c00303aaa0c001e0d5138001e1667dc006602d1b00410478cf0003a01d664005a080006b080051b02668900024977f4000a,
  0x8002334b80c0800c08057e500bee8802e080035f19c6a480661800005c54780c02a08012bf0207cc80320800d2101d228803c34ab90000a0800061080049306f4bd000c08003d1080065300894d0032108440000403ed1800420335dc006008027af018dbc80184ec8dc003002b59c00b40ab8f400420800709004e18801e080144d00161480780a6d940096a1a060002a74214c000c080c9d900069c807e080538300136880680805afd0073a8847e080085d01cbcc800208005bf0ed2a880d80800665a59b78807c08014b1060840804208000710714e480541e14c40042080175d00753080ea0ba77402720801567316988802a02e78c001208007511dfce0805a08001c1074324802a19293800660353bc002e0803feb046050805a080308502ebe4804808010bb257814814c28037c004008002c505d57c80324706b000040800649002988805c0844f290000d0802e08065a500189c804a0802225007ac080f0,
  0xcfa7d0005a08000c5410e44800808002411f2494800c080f8270062b480489e33e4003c080015d87934c80240800cf74853b4801608001cf030ac8804e080669700218480c0080045d004d34810a08002f93728a88214080018509bfa0804a083479b000044806c1f5cdc001e080b24900230880ca08000bf1be19c809e080011b01fbb8804608008bf318da4820a084ba330000488248144488000c080026b00d520801ccccdf8001a080323500c2a48042080024b078af0802a5a4214000c1091fc0030080023320afdc801208015cd01c700800a08001a37740fc80660f0060006c02686800265fd9ac000408ae4c007a0800761116e008024080002908001512bf139001e08004b1080094300382d000a28be28001e08004630101948048085044900015c823c080a2470001dc83e40d1d1c00a20801675009b48801630f774001808c0e1b0000548020080032b00526c8126bdc8f0027008002f50139908016081ac330003fc8032,
  0x80556700104c81720800be9002bc8805c080003b0865708004080a8b5004668800c2ac6f0000c08031d50005e8801a1196cc007e130d380162080c5a70047ec8130080079d7d04b4816a2ccd700030591770002803c0c0006e081a85d000b3c802808072b300c264806c08003d100b0f48012022c38003c08001e70187208054080063d0580f880c003403801620800ffd0509dc819a03f500014e080070901b14480780800d8d0b22cc800808026d5026b4c801c080089b1217dc801e20e470002a13c644007a02471800640813f6d0001208014080650b0105e8803cb00840002a379d3c008a0800e576892b880a808190fd0002a8800408006d305fe808056092186100001481fe08005d10311c882da0f792c012c08025d900ce7c815c5eeedc003208000c502e1b08006468454003c0810d89001f1c80120b43f8000a08012293e610c80440807b1d00ca1c8054349a74003a,
  0x80dca9000368800c0b8b50001e085bbdd000064801e080006512da68808e080027703cfcc80080804cf103442c810608a6000012080023b01bfe4804a0801549018aa8804e08018f501f304803a0800acf00ade88080082626d00006880ac1e6ae0002a02a4bc0156717720000e19744c0054081367900013c82d6080774b0199708492080045503c40c80280804121018534801e08129430000c0805402fc280008080353b06191880220800e2121621c801e080041b0716e880240800305004ec08012046be4003804d4d40096083109d000380803c086d8dd0000b880603ffb38006cd5bcb0001675932400c00805bfd000414800c019d1c009601c6800054082d7e70001088006617e4400081cb5a4003a037ed8000c080110b1a89b080080807e41000320805e3dac6400261e24c8002a376d6c03e21e9c0000148427c800163ae9540020,
  0x8002651875f080560919b3900002c800a01e570002c080862f001a08831e08002957b819481ce4dfea0001c18f49800021d39b4001006f5dc00060c1c9800bc08000fb0e6d80800a097943d00000c80080803a1300afdc805408111df0003dc80ea08000c10800125027b6101680340100010d7d45000ae080476f000e7c807403e894000a08000df01c1b8803208015f71d651c805a08000831aa9808046080528100144c801a08077b300b540801c0807735000a08800c080089b1e5190807a34fc1c00160ec3d00078074a6000120800281024a44816a4dcae800e208017a5001374801e0839dfd000078804e080041b0e985c808c0800335b5b46c80b8080018508005fb012aa5016e080001f304158802c0eb150005a080187f0034dc805a07ca6800dc0831f7b00093084620805297017a6c8024080a43b005c1c804a0800a310041308046080392500285c806202d100000608006f1018134802e0800bb70a63688068,
  0x8001b7055e3080c8c984a0004007d9a001380870d6f000090806e1194ac0006d5e0f8001808028130007b8801c0800b6502d060809e28409c006c08045490031348268080195b04f5548240082541500029480680bf260b000004801e023bf00004321ee8001a037c9c0042081c9e700041080480802f7d01c6a08024080146b006b7880420f34f4003a08033c1006f608026102a3400580800d870190ec8032080016100fd008028080006b18ce108006c4ab5c002603d7c800060809ba100bf748096ad2160005208002a102e284841a8185f80032043c4c005808004cf016cd480c012ad7c04320816f13001a70802c0b5266f00000880281666c8003202968c00040800ae700b6c4807a080096b034df8807e080071f02a3dc80160800b890297608002087609900019c8042558d18003a08003cb00c4d4802413f2b400084cd6e4000c0800dc703448480b2,
  0x135714005608000590999d08012081784b0010c480ae6a4770005a02ba3c01ae080005905e2c080e40800c83192eb881860802a83000654802a10c218001208f197500003c803008003370044c4800e08001b1080024100b1b9005a08026830008b4804e05381800c608002cf0cb1dc80660835cad00005083c404ba080032a018fc002408000ef0c2eac813e15c320000a2edd8400186e02ec002a02359800140836e00040128e20003808073030026508030271f30001c01afb8003c1d9ca004945a8b18001e09db64003a0df638002a080224f00489c803c04845c00085b84ac000a1a6d78002a77bfec000201abc0007201c4b40106081d5a90011d0840e0432cc00600ba78c00506bc134002474794400040801fb505700c800818b284001e08000434e0b18801e07125400a6,
  0x818c17000de8800408012d1001500803808018ad02e9f080340c63d8006c08006f15075d080140812f49001388804e898954000a081a8850010f88020ca1ae8000a02781c006c080b9a100141c802c080068500556c803c080771b0016f4801c0803c8500981c80cc0202a4003808007c30130c48066488e9000120800b93185c5480180802a6d03cb1480123b0c0800165005d400440caddc700000480600cf374005a08019cf07b5b080820985c7d00000c81100802353000974817a40853802be6ae85c027a08011473db6d880265228ec001c41876400023295c0001c08001a30811c880120b7ce4003ec061d8001c04e4b0000c080089f099f4880900800a61001ed8801e052794003809310c00dc0803e81002454816a0800f95003140807e11d2b400340802e25000b048018080022d02201480c20881ebf000038802e0802b2701a97c808a08229eb00031880de,
  0x8003e5063108805405d9f00008198520005208003475c301c800202cc08015aaa6d240234031c8c007e01ed20003e08583930000a4801e05df280058b7e328004a5c3ffc02d033344c01b601b7280016027534000e8a553000480872287000140809a080acaf003ef4801a04f4480094375bd0007a13153c005208014d5005e98801e1dd4740006080001325cf50801ac9517c0054067f94008408029d5014e4c80ac0802b9700602480d423c56400720c62a800a208006d310a234803a0a22d0000608032e9000aec80063e8668003eb6fa4c001c627dd40014b06d8c0016080118d0014d0809c08dbf95000018802a0801aad04bce480b4080008b3598148764297d94000a0841e81000060806283962c002808001330800335019bcd001e1d6370000c08004c7007ab880980802cef07d9488060,
  0x2653000240801f9d00b2788010166278001208005db269dcc8018478d3400f008011ef03aac4801e08372b900010880e401a310004e0805d67000c24802c286e4c020a08096d30002988076080927100372c80780801297397ecc80060808f3f000ae08078080b5870093f0827c080dac30009a8821c080955f0042c0809202b3f4003008062830013e480280375e4000c08000bf0db54c80480afca4001a08036e3001490802815c3c0002c080141b17f198800c080113900d4f08004554a4800180801d21001db8801e08026350ae2c480800801e4d00125c81c016c794004a8ec0a800dc0802a4f001f5081a014227000b80b5f20008008267530000a08300080042d77bde080b40808f9900068880a008082090008588042080f02f0006e480e404e72c004e08001851e4470800e0807d1d00c70c803008008bd00367c80061285480018080207d0dbb3880ac08300230000c0802603c8ec002e,
  0x819919001cc8810403e3b001ce0806f4d00c01c801808003011fabdc801e417f28002ed0d25c002a1092d800060800f3101052480027ea3d8003a2e1e8c007e06af98009c08001b708001c9010861003e4f4e6400160800d550d7568801808037ab000dc880ec0802e2506a150826a06a24402b0355674009808148e70007fc802e0811cf900039080420800373929214809202d93801da0801fff04d69c8198082a0bb0009d4801608023531032d8805608002870b5b1c802808007f7af3b9c80022b4108002a0801ff300604c806a0802ea305b950801401ec5800163d2504002008ba2b300001c801c0801c4b0047348012080d981001860803603d4ac008a08396ad0002a080608fe020002a0fbc34000c08003a100f3548084355eb4015812f25c03c01ad94400181bce7400e405495c00363d041800100813d57002d78803608023d5002e5c800e,
  0x80011502118c80a80829fa1000a8c80320811b6f0003e880d008099cb0038e8800c0427200002080022d025a148058080085103d6448014080017f01fc848076080833f000a988038046b580030080062b0052d880302bc3e8002808000e3142968800208025cd0013e4809c080058f01ff9481c802ee1c02520800b030030288028021be8007408717a10000b0800408d629d0000188020080c3bf0007a883660800dc766989c80366c8930001c113fe800260dcc940018aa1adc004c08015f7000a1480363845b800d8080214f138288801e0800be910ef3c80a809f738300000c80360805b87000b10804808009fd00c900802c060808000408277d9000060803c0836f550000a8800250cf2400c408003df04043480b41190f400120811b810002708002019c94007c0801ead0016748210080007f3dfd1c8050067724009608608c30000688078080580f000b98807e0800eb7004d8c8138080009d062b24821a,
  0x8003737a12288018028248001a0800f6b2ed36c80520801fff056550802608012cd00242c801e10254800040803bad0008408014049b08012037a608001e04a69c000c223d9c00180825a650001348010080143b27a20c801e080073702adf880ec0800d3f00bea0807c16bd9800720804d8d010aac803208023d50264e0807805daf0000608004c7080064d003195001208125c90001c0806008008237b17808040080006d08000c104c801008a08005db053f34803608006cd0274808294080122b2ff98882061bd724024c6f6e2c001e9490a80090c5ff9800300807087000368802a080020902fb7c805e08000c708002e30a1b6900323286b40004080025702652c801ebb1040001e49dae4001408032ed000a04801c3eced40090376104001e09088800080813d15000148808401a890001008036ad00627080a40e5598003056960800e2022a6404b63c751801b6,
  0x805bb10100cc8018d9febc00460801b4f00261080180c57c0001e08086390005048066061a58006c031020005a03d32c0006080137b03a1a08050080267b008000804008024a10c978081101b4d6001bc07d458030c9bf830004680ba1c004a081942f002110803427ea480078080007102aa08800c08000bf0ba8408030100006d214260807874991000320d12cc0016ac52a00020095dd7d000020805a080b0e900317c8018084e7bb000254800408376570000e48048080033d05d0248006080560b0005288072237b1c002408028db06bb5c800c080026500633c806c08004fd1c6c2c801e080e35f0003c080668040b400121800005080002f5edcd1003c0d72080050c890d8006608034c9005a04817862646c00c87fccb401d805148c04921a33580008080059f00c4a8800c080801d0054b08030080236b013090800a080063d008acc8090087343b00018c8102,
  0x8000b50c72e8804c080074513716080680b4a10003a08019790010a480360801a21000db0802c03b228002205c304004e08050b70064c8800e157a74004001fc44046a0b38e630000088016080038f27b334806c080f7730054fc803823df04000a08010a50468008026025024003c01e0c400a008007c909c4d4801208016db005d48803c080017509f42080aa0813b2500026c805808000b36d6d4c80500800851d7437480cc0832a9700007c83a86d9cf4001e591ae8005e29dd74004e0ce7c0020c02448802ac0856099000070800c08024850180888004081c38d000810801208008e90c93fc807808611b90000fc802a01d3e8000608062d500272480200817d190002cc8012400a3800b20a3314001e01abc80020086c391000028804e08020c3138d9481620800d03075cf880580812509001f68808408004a30530a08024590298001e0826f0f000f24805a0804d8303e658803e,
  0xa7558032e080316704791c80e08c5c840142087ad53000078803c08016f70014a0802a0802501003984804801d85c006e3068200010080029336d80080780802a8b006630801234b9fc000e8e37b0003a0802b130006cc804a0801df5001fe8801e04657c00ae01cf3000660801933001324805208002590087c08014024cf8063613ba540016029a00020c080079f0039b88004400da0009c042ac8006e20debc001e23b3f0002208002e711060480065c03400020144100006c08003e5003ff8805208004a3266b8c803c0827c83000a14800e894f70004c08001a308001c900c73900020d309c0052080125f01d2b08018ba0d8000740802969004258800a82dd24003608001eb0800277021889000c0806fbf009600803c098b98005a0264e4000e080280d065ca8801c037f80001455bb78001c08000890526208054080d1c30029888080,
  0x80591b013068800e061cac0052080241900b838800e53b7d4005e18ea30003208010f30121848054124924003c081a6e7000434803008073850015f4801e081e0a900055081a408c12a100002881720808441009e34818607cc6800180b0fe800120d0cd4002a31d5b0000e08207bb0000a48024084f9a900004c804e01ceb0002408003550216f880041d1d80004808046130043b0805a080102b28bf8481021f090803f272c5b4004ccc2544007808051f5013b2480b608004c71514e08016080008b0e4324800208089b3000770808236c87c000e08000d33828708024084a61700021880280a30380038080008b01a1f880120802f4100f164802ac625f0000c4cf8e800480814395000508804226e42c02be35e71800a0080328d00085880080808837011ff8804008004c100cf1880600821e2d000528800e089342500004480882d6e64007218f2880128,
  0x8001a373104c803e0800fef007b0880400800e9b0010088038039778004207e64400160800407080062f008bc9003e08c483700002c8006080a41d0041f0803c080a2bb000898803c0802c870080c080a2080006104c80485be0df58002d00801ea1004720803408000950e01a8807804fe780026080b28b00733480163f2b500012080006d4db02c8008dab40c00220223c80030081b03b000288802a0866fc7000084804a0806899001d50803c08067270007d8805e0800ce5003234807e08009ad0095a08048080422f016530805449d2f8000e0800665003284801602b020004e0876e250000248050080013305d514804c09a726f00000c804a234ff8002e01b56400360800d55001530802049039000040826e4f000108803008000970f77b8800c084ef0d000030800e030c340142080052f5f6e5080300801b0500291086aa095a55300001c80220821ac70004f8801823f628003c0531f0007a080094d02c1bc800a,
  0x80058f12e154858e036a8001a00c79c00012086d603000044803608011d71df2d0806c081a543000c58804e080309100140c80c008016b51cac3c803c0817065000104805e080082116e858800e08002f50068548016080010777664080621a302c005e0812dbb0000c0802a080135d01314c80360b88000050080096b04dd2081140801a230011c880040806fd30003f08014080048100e6d880d2171bcc004c08045ad0018e480aa08000df51347880100832f630008e880200a53de7000008800a080052900942c8042160380004a3f5bf40166b16a2000da08012af0322f481060800095056220802a08008710cc3cc815c2b4544004a4f06c0054a9d39d40032309088000c76147000ea5b6484000a0816f9f002c288030080fc290001c880080803ab705ac08804e08659c900022c80424fb308005a113fe4001c085854f00009c800c0a2e940006081723d00052880200729c8000a,
  0x80673f000bd480be0802f41033678803631005c001826e6a4006e1fff3000100800e596eb8f0801808000df0533a083e68e984c00cc0818445000214810c080032902a48c81b6080009508000a707aaa900c27945cc00240809d9700321480362eb700000441dbb8000c5ea2e00012080fb7d000774806008098f9001014809605571000541f01e8000e648e54002a08003f52598e8803003b888002808329530000a8806208011f50bf93c802a0806f65000a10821a0801aff01296c805c08a0aef00001c82fe0833c710002e882780803cbf032ac880ac080003b080005326cc41001a08001fd025d9c809c080188f0012f480240800a490a2b5c8012080162515ba98807008008ad002418801419f1e0000a080036d00cd8c801e17589000480b37000132094355d000024801e080220906e5e080500801cc9000d408004079b4800260800955001b94801858c204003c09174090000348060080014b15200c8034,
  0x805c47023694803608082f90070388018080011b6128b8801408008055757d08010215df0004223b5e400680802c69009b54810808004c1db514c81720800c410fa1e8828808009a307f5a8808a08021b301242c8056080a279002b1880060800599250684805a080fccd0051b881240800aedc3afb081880a9a800040081ab1300030080a409f7480010080130d205308801e08000e3080015d019b0d006e037180014e02cc4c004208005ab0136e0801408051c1009ab880160dac64008608000df018200800608004cd66083c803c08011e703526480703da0940134080047f01930c801835b39c033c0237f402400802c35025eec802807cfa400200a24f40058080b04700b9f480362b086001640ff7180004080217300f57080c6080b477000294804807ecb40024080009505bca4801a33a6d800040800a9f007230806e08fe64001610c90800120802a0100426c80180800089043e248098,
  0x1a360004808146a500071083a00807af5004a10804a08eda1500001c805e0809881000300807e3b1954005008055630071bc806a08001258dbc10802c080187f0df2088004751f5000600dc8900030084edb700021080060352ec000e08020fb05a4788082081073f0002ac800c081198d0034ec8018080119b002a5480480803071000bf48018080008b08000a3028ddd0054169ecc008c01bd5400480800fef068f74803c07c574001c07a78400ec05cb1c00820fb700006808005cbd41eb080e80800d013d87e080f208008cb33da448120085681300017c844473d2e400420fdab000ac1000013bee4988036163a1c000e0802659005c90800408000e3038448804408005810035c08028195870000c3cf798002a080029301770c81320c3d20003c08002a10057a88020080269f00eb48811408002c500b84080ac081f0f300016880180801b470023888032054e3c0012080002b177130808e,
  0x804417007b28851c0802cdb007d3080060800fa7216a34807c08053b900eeec803e081f9ed0003b080043b1cd800140800e8f0034408010080d1bd0002a08018085909300009080560815c310003948024142bac0052080160f00a158800c0800137869f408038080013300d93080184d34e002406cc6e0001c0800935002d4880d4083613100014080960803b21042194808e7474c8003008019b5222798802a2f6bbc00f8107aac0028080116f00b61c801208032990139e0801a336d7c005e080e70d000ed080ae0f87fc007e08130d90001388084080092b01ea50800e084994005e8e65d800c2a3f3dc02b8248abc006008bd1b7000044801c08001af02325c80064b0e4000a208011830013748078601404008a080813b000fa880480b0838000c0f59d00030120cf0003e08001071472a4800a08002dd08002e30235e1002008016eb00676080780800b8d00371081a40cdc780024,
  0x807f13007458801e070aac00540807aed00081c807208001a5009fc08032081f9d900016c803008472a30001cc8070080b3a50025a480a808002bd0d73348012080019902a8e8802c0835f0002405f588000c081154f001f90803408007f70abe58808a43121400020641b00034080006b080008324520900ae01c314000e08070f90047f080a60800dd505853c8162080010f084c0082c40800a8bad9b98822e083adf50001bc81dc0820f6b000af4803a0800737b34270802a080032b00c41480082244ac00605b0c4c002408059b1000c8c805801b2ac0060083868d0000548150a00ca4001808007eb0052ec800208027e3000640802a0801c73000824803c7070840012999df0001207036c00480ac6ac003a08010210fc348800698ed6400e00800557004354808408042530003ac8048093266d00001c8060080438d000b9c802203c240005c0810d53000f58801236b50c0088080089b39afa48056,
  0xb24f8000c02e790000c08004b17957888018080011b080068501cc49000417ec80006c08003b90074b880480833e4d0001f8800245da140004080f01f0002dc8066501cc0001408001eb0800223083a69005412bcb000367e716c00460808080048081018100331880540f45c0009c111138016a3c3fec043e68370800700800f95039828802c08000a705ff80810ec9642401b608905a7000098800a080066505dc54808c081e2d1000a0481060497400012097748b00000c8012081f65b000078804e3394bc00362bc950001201b68400260800b57002200805a080914f0001ac8048660b84004608218c50000f081200c27f000740801d9901e368801e08012730016f4801208013af0052b88034487d40009608dd483000024819481c344061808180950002a48016080013708004c702be310026080061f2fa494801008002335249ac804a08008f50d1a70801601cb9c00ae,
  0x8002cf05018080842bcd7800605fc3c803d8b6d8d801a20a04b5f00000c80300246e400624cf5a0000601ef2c00041d1f84005a2f494800140196f0004208023090325fc8004454bfc0018080680900024c802a08042e3002ca0800e0815391000d3c8010080b2fd00b334803206880000101e9060000807f8b000820279b4002c08ffa4003a08003cb596a0081625dab3c0276044f1005be01b12c009215d150001208001a3019f84800c080cb3b00053c802a0804a23036f20800617d044000ac2fd0000202065c0005224ff8400627b4be8002a78298c000a0860eed0000308032030d9c001c0348b4000c080d3a50007a4808c034da4002a025510003a08008ad0296dc836c090693300005481e60800d8d013c0880b00803b81037e8881f808004a91bad68814e0800647002ab480f2,
  0x4e5b0001c5b9fc80072081c79f0002f4800608007b50648488020080473500e878803441f9a001081d4db000180865e00050080006708000a71300c10012080006d080010f03839d001201d4080010080a4b90008588044080099b001b10804208006a336b674802a080028da2e1088034080064106e13080060800257d50b3480de0800347046578814c030d70019c17830800421b6a5c022808314fb0006b484bc3a9c14000808129af00019c8006895d90005a0800107023a04800c080025f0060f4800a08070ff011fd08030080179f163a70803208009a900398c8036080b0bf001d808010081b353001e60800e0803299000634805a130630003008806630000508022081acad0013a4803c0800bb9012c54800608009898196d8800208068ef0016dc80280802069006f248024087d74f0000e480f66c8ee001700800b996b5000822c02a9d800e6155ddc001808053f30136ac802acf8a98001e0311ec004e,
  0x21370c003c08057d3001234802a0b031800240977b23000010801e080062b00bef48036080c09b0047a88034397f20003865d65000160801feb0012b48012080021d13f920805a0800257024f54802a08d7c45000018804808b518002467ae800026080ac5b0007ac802e080155f003018812201f87c010c0e2b24001413396401189d1e74018c0800851008f6480aa0804625006aa882a40965100032092f61100001c807e0800ceb870050814408320f30007d8802e0808fe1004e0c802a08001a300c6a88012c59acc0002861fd00028154b60005c05cd58001008011e7000e88807a0800373079ccc803a08013d90c5760807835769000cc080028329e5d8803813e458005a17b31c002808013ff02646c8048080044f2df09c83da30abe00010da6040047a0802209001c5c805c0b867c004ecb7848003c081cc1b000500803a080141b00105c800e,
  0x84cb6b0000f0801e08001010bac0c80480802fcf000a7480120a1d60006c08020b101b228805001c28800a625e114000e0fc380009608005cf0081bc800a1059c0012e08001750de224808a0866b0010e0800d2117a5ec80a640e10802240803b9b0534208024080e61d00245886e403e8700012080023b85262c803c0d62a40016019d580012321504002a080a939000c90804808005e7065c408006100003b4bb5a48012080007f2334f0802c39b2b8006c0800d3d03dd6080040d1118001208028510aee7c80120803b53000a50801202e1f4002a6e02f8005a0800277040074801808011d7002b44801a080005908001b118e201001c0803c65000f188068081365b00035880be097f1401640d79fc007808009f500a23481c6080004708000f1055ea905120e090c001c08076b5000804800213d468000a5af8ac006c01a1fc006602346000445ebe68002a,
  0x8000c103ed44801c08006c50036cc808408001a301860c800e08063b30040b8800406db300084b6470801220800cb3184ccc813261cd80056e08006d30642e48122032d20000a08000f1046cbc80540814ab30001ec80444ae5ec0096080069d02d7908006080102501aadc80040987bbf00000c80a2045dc80060d2b1a8000c7659c0000608008ef05bb9c803c080014b31abbc804a5e71c8006c615cb000eeb0e524002c080008306ec0c802803d134003c0805a9d00039c80140845edb0000a4801c08003b3003bc4802a0802b3307d2208008080014b038bd08090080371b000d1080360ffe8c01ea0800755643710867408017e9010fb880181bdaf8001006f5b80030562308004a5e2104001608021e502d4c8802403d590008608b1d31000074803c3be66c000608009d900fc8080180800043080026505dcd100b40823ecf000158801208002ef0143a48034081cc310001148006,
  0x82ada3000198800e0f0c8c002e2ba280003e080130d051d24800481fce40014083a1570002cc803c08053f5001454804ebd5d40021a08023ef04590c8170080107b0029b48154080005308001df0ecebd00200aa744007c10aafc0006080016f035340802608012cd01b6ec800c112b8c000c080d76b000d948010022a04005a080187100b730800e01e7840006081fba10004a88048080049d189ea88094362eb0000e100031303f70c803c04279c0042080e8bd0002388052080033507137c80960800107015f1884a60debfc022e08623f300010080161f953c005a080ae23001c2080320804ac30009c48034080036d0553bc805c04055c0010c5f0940002080089b458ee8804601f5b4003c0865aeb00006c80080808eeb00170c8046066a080140550208005e4395fc0006082427b0000f08002129b9c001002c004000e080008301aed080b40801bf718f968802a,
  0x5a42b8003c08077ad0043d080122d450400540252a4000a0299700020115a500064080059515ae1880180b1b580050438ba80004080023b1235d0800c4c9ea80006080010705b0a4805a08004e100aed8c01408003ad05a05080180847af10001c0801c080eb85002028800c08012b905d69080ec2e4708019858011801722b2e7c002c20a98c0066080f2f9005560819601a0f4012c312dec00023add98004c09dec0005408143c30001c8807a092a70900004481180805dfd00033c80ccad9ed400200802add000c448030054cac01c6abf5d0009808009a303a300801c080ede50001f8803e080069d0263fc8030080283d00844c801e1854b0000a1e411c007a24a598013e08114bb000944801008047cb003b04801e08005fb02aab08020080276d001e50802208268b500018c801808070790023ac829a080009501a2f881f20316740006,
  0xb99ab0002a0800e8f310ad4803002a10c000c0860fcb00010c801c0805b3d0008ac800e080b8bd0003d080a602612400660801d7b0092e88024080099b001e30802c0ad678000c08008153ebf4080040d2d68003608095e30004bc80e40800455037014808a0800a495fc5b080429b90340206cc9a6004a808014990045f080265adb0400120443e000160801c1903f0248026080025701c6d880f408014a104cd4080080803f0d0003d0803c0801c2b0ec3f8801008013eb2ef36880b4080811d002310801e47583c000e080a53b000aa8801208008e921226c80580a89b400060e60b8001e26da74001ab04f2800580800c2f06ae488032892604001e36d3e8002808081430050888002787e040078847934004e080ae4900279880103ed798003859f7b80036472dfc014e1a97c000662b3a7c012e1dde38057a4dbb3c01be,
  0x7fc690000623ca44006c082e609000394802a0800c5f37f02880540800685094db0800a1bedb40056066ad001d80800ef9022f8081c808000df080020b08073100fc1026d801bc080565d02028083000805125003180803c08004630063a880a2080036d031cbc80ae080003b1add68802c088c68f0000b0800608002f90ba83c803c0ed644001e082723900025080241ed58800240de1c0000c08006ad042938800c08008a503203080180800aa9107260800a0809af300122480e6c24f8000040cb6e8001a080491901ea1c80280803c17031b548038229a240004080a279000264802c0ee1b400064b414800a0074178001a080335b00300480ee05cd1800b41f092000ec080253100632886120f481401aa08001b7030730800c08016af11af088096c93e840064080af5d0092f4800801bf14001608006850037c8801e0808215004c2c803c0800529019d34803002bdac0002,
  0x477ed0000e080a5cb000d3c804608018ad003bb88012a441bc00142c7dcc004208000e524c128823a0800713009094842404827c01580305740046080041904c1a0804408005a7092978804606039c0014080012508001370e84cd0034080040f006ce480440801763001cac803408289070002f4804408015d7000a3c805208038b70019208020af1420007e08002cf18d4548076080169f00ab78800c080a6d50023a08026080044906d3b4805408620c008e03e5500060080015b0a54b081880bc74000d00800d0f002b2081b23026fc001c0804ed700051c800c08021c10396b48026080c307002020801c08030d700f438812008001b71fc788846408006471566e0800c080a05b0003f8802408000ef88fb80800a080401b000e4c808a969738001a080110b000dc4800a0804a0302115080b00c08f00028080189b00d02080307d0700000249cdd4001c080749b007b3c80e00800c5b0085dc81000b45c4001a,
  0x8000b302ba40803c08004cd07ed08808a080003d08000c5377c4d000804e83c0078088e4750000348006075ec80030b4c578003c29b870000a08008270042fc802ac81318009e2c30740006c7d6e000220c9834000604c41000420c74c400080809e5f00605c8006034430009006bff0003412a668000e3245a4007e02993000a606ca5c00086ea4640064080227f04170c80a40802cb307bb54802a0801fe7008090801c0801c5500ee088170080010f08002a505f7f900f4080139f03081080740803dbb0320c886ba08000f10c43b4800a176460008a0802c8704ade4806c064e0c000c377184001e080051b3f3720800c080e79100019880064c620c00aa02baa8000608001c101f4548054080215b04611480480807bef00698c802806435c0086080064d3f242880e4080074f008440800a0800047060ccc8006080142100c7e0803c08010f1166e48800c,
  0x8006f70046fc8012080d0c100228880186a1bb8000a083bbdf000264801402917c0094081ef250000848002081e1510001108010089670003e25667c005a0850f1b00004082140800be900bd78804e080539f0083dc815e0805213009a4081500800a9f008ba0819e42721c00d21c7fc0029e75b064000c080071f01ab7480060800c830401a0802a080fae70005348002251d080010080022d080044f01fe7901a408007550a0e6080189086d0001a02f8b4000c0810dff0000ec800c45d43c00060800bfb4ec50080464708740086200000d3189f880180800e17001958802e47946c006c081ce730002ac8050080671300f6bc800a080011510b2708062020cec005215c6180402080129700771c801a0805e1b0187d084029f69c4005e08001a30d0d708054080048b29a6d88038082ed5700078880360f217400540d6084000a08004a30412b080200801b550de130800634a9540052,
  0x8000df0cde00806e12fdfc025208766c300008083d6517adc00300af56c0008080094920335c8028023ba40012080055746f4d0801824f6c0004208045a3000dec80060804e9b006ab0801a0249dc000c08238fd0001348088080283d00084c804808028310212dc802a081aa7100135080620805707013bdc8078da1574021016cacc00400800c0b0033b4802408001cf00999c800615c558000854be48000c0acd20001c081b7af0001c880440800049059f6080341e2bf800380ea9380040610158002a20e2cc002c08001f3041c24808245b9e8004a1b729400dc081d00f0001448012080032b00a758809608375e5000294812c0800f6b0828fc81380263c401ce08002bd16ea9884160803dab00053c807008003fb025be4802a05245800500800d8b011ae8801208d1cc000a072ea00030082b3190003c0804808001070570f0800808005090e93e0802a,
  0x82487700009c8068081bbc00240803b11015fac8046080032b0079508032080044f00662c803473cb0c004a11ecd0000408000ad0458b881260806b930034a4802a08036f7017da880b038c4f8002249835400126985e000d41558180010080002b0c2f88801e0807a15003354807a08001b70230d8801c03c69001400466900250085b30008cd0eb080006083b9d1000494801004ff4400080809ebd005b34803408000a702633480ec0800161080051100a155014e097aa00182a81754012c02a92c020808006bb005d84802a080704f003c608012078c6c0098ab0a94001e03c170000c0808ad7002158803a0803215005bec802402ed7c001e83b8c0001a23b08401c20801e170b3d38802e08010f301ded4802608029d50033a0800609a1440120080051b03d06481a20826ecd0000f0800e921fdc006408001c1020ab480120833d030008b88024,
  0x8039bf0059288006da6b8c00c2029d28001c0801d89000e7080200812ac70011b08010080006702fdf0809e0c9b437000004808201f170003801e92000046f96a80002038b1c012aa4bec00066c4eec400fc08000b50ee284801a14de7800e8052ff800e408000fb0f1c508038080083f001ac0840c080007f48ac38804a2e3ab400c60803c0d001cb8804e0565540022080011901bb8880120800c8302fc04806c080025f1537a480360800175043ec0801202bac400140848d630000ac81b60800265036358801c0800013142230802c01bb18006a08024d900f234805c0800175009efc817a3bb46800cc76a620003a01bfe4001e08005a702da50802c0800ffd01e3c8800a01de14003803514c001c8cd9fc00060801df515c2d08018b0592000240800a753e2ba8802608b38db0000bc80345bfb8400328519800670080187705e9e08006,
  0x89ae0500003c80801f1c84003c019e1c00a237cb200048042290003405d498003608001fd7b59c4802008374b300017c80c6078e90047a080fd85000cdc821c01ac3c00540800bcb108d0c805404df2c0010080139300c924800c080394d011ea4800c0800e75004944801e081aed30001388008080148d004df880460c9aa4006e0801e4f059c90800a13d5bc0134037e9402aa3a03e00002081ef3d0006ec803a1000295257da8802a080006d0226ec800208055b7000890800408005bf002c58801819b348001208001c11fc23c800c0800e95193794801e0605a0009e089c83b0000dc8016080075719b678803008015b50601088144080563f00b010804408001a301c98880880648a800fc080485504038080360cee5c0056afb56800942298c002120806cf50002b480d808392c5000044801e080064700adf0806008408130001908112094314018208050ef00719881a8,
  0x80046901c7d880a608021af00842480b00800fb5001844801c73344c0002d330f0006c080a5e90035a8819c0458a0002408010690541c880960809f730047f48260021d0c002208002ef8fb3c881d40800071099480810408051f700296882ac08001cf06fb208090080037700610080040805579003c48805c02a2c0001e19235c003008017b900188c80100baf84001e0803119000a38801806dbd80008097ffe9000028801c083d6d9000090804286f9c4003c0800419088a94801a0b3060001e17be34000a080031d0498908048116c40007a644e4c024c08006ad00c95c837608001f3040e788018035328003e081c2830000a4804608455630001b0807e080486d044c64804e080a1ad00a8a8801e22143c000c0800281090aec801e0f7ff8005408046270192c080c2889e140018020aa400340802a6d0129fc805a9b27d0016202f7fc000208000b30dee688046,
  0xbb30a8001c081a8090000908030083ea430004b08014080016f0153388040080006d080074f020dd90056080025f0a1d4c801e30476000a8080004929605080840800e5740b02880ac25c95001741db518040415c58004300801a8700d860804e08000bf08000f1023b8d003247bde0002e081b4cd00192c80140801e2b0474bc80422ecb5800040812487002eb08002699ed400180604fc0010080044300927c801201b108000608249430007a4803c03669c006c0330e400560804b25000850802a08020b9004aec81ea08028210b7228802c08099d70089b0806a086876500003c80a407211c0028814134001e0c409802e41b00200078af7290044a318ca4001c08024cb111d2c80180801051010c14801802f9dc003208032090086e08022024c9c00020819dab00021880100800377012a98801e41391c001804bb94001a07d348006c021dc00054,
  0x339f8004c192540003207f5d4005408db66500007480660808447011b48867eafdccc023a4dcaf800460803fbf016284800608001cf080021d01a46100061c79640050065314002e3ce8f8001e081abff0003fc800c258cfc00420801e2f080a008096089b2c00502f38cc001633d218002c0588500042080136d008444801e25fb70000a08024410392c4808008039b300c5fc80526ab558002602e24c005a0809c2f00b768802808c98e900004880140800a97054640819601c6bc017617d7b802bc08002a5088f5082be5ee4bc01e00a3df4003e31ede800ba080026b00927480720800c9d00caa080660825add0004cc80a008008590050ac803c02715c00080386a40016146ca0001e080fef5000f248008bb35d4002e082cd9d00037880020802a6500431c80120805671000a30800608f615500005c801c08001bb0416948002,
  0x6fe5800541b7e90004e0800841087b7c8032080003bc9aa90801608005c900a8cc801e080014b080024b094849001a0800dd504ac0c801e08000891a289881d20800265783abc84a4080186707a94c80f80800af30034e48028200000596870c80085fa374007c0809d3d000354805c080cb6500764c8010045b64004e08166990006f0804a1e6ac4001608001b708006cd0123f1003808007f7033040801808001f7417910801e7b944c007e0d21b8001808061550011d88006212dd40028283674003208024d7000758804608003970067d4803208003550747e8801c080015108002930428410060080103f194a0081ee080021db2ca5c80606e00bc0478084b18500024c81c40265ac01420800449006f78808c0e73d00016080047f0925ec80440825eb5000f5c801c0800c61009f9c803c08001190dc26c804857dc2c0024043374005c0809ce3001e64801c0809d970002ac800e0802851077de8802412ed4000ac038bf80008,
  0x800151044c48800c3e3fe0000403760800cc0803745000fc080660801b4f00eff4815e08003590cb2b8805a3d8a340006231478001c4470c00020080007f08004a301d601004e080a00d0003648034080017f080034700fdd5005a080ef801d602635403ea0800e5d00450880d00800fe926a8b880de08002510a6fec8002080ed790000f880820a45d4002408001a5215b74804411e394000608139870012b88040026268002a4f10dc00540807fcd01500c80b008b3e4002808002cf0c786c80500af4ec000a0803b21000d98800204c124007606a518003e08554db00002c800a080044308004e10063790012087255f00003c80260259e801620802f09000d5480820a353000c00802e3900051083aad2b9cc0006080061f37f0108070080082173b450804408000d3013048800a366324003e9b205800700800851006c18804208078770004bc80560809463000ab880ae0816add00065c800a,
  0x1cd608001e02e39c002a9cbc98003c080008301d900806c08004450d9c88800408008a500fc60804a0839840016385860007a080092308009c700199d00ee0801951003cf0827022f8f000d815ea000030b9fb20000e03bb84000c08c594008a2fa668001011c5c8000e0801c3d001bac803402f40c0042080050b081c90804484b968000602f164007e080ff9d000fa0804808009e3005170801608009fd750bc4800e08024c5063c28803c03005000460941dc0020080078d003dcc81ec17317c00dc56ad140002080014b02243080180805d670022c080640ca8d8008c048820063a080a0570050ac800808001b108001df01b1fd0040b5a094003608001cd0237f080060807151000bc4801e28baf8001a08046810004c480cc0528d400040801e9500878480200801c13002954804e0803c6b03e678808e08004c10125ac80900aa22c0062,
  0x80588d0020e4822e332dd0019608028bd0ce0ac801a0801c4b1535b08082759fcc0012ac7868003c8e8d5000d40391e80144080048b5e79e0805e0402fc00c0563b14003e08051070007e880fc092576b000010811e49d61c007a08008210086c08076115b8400120862f1d000030802c1581e8001008001513db5e880488feb4800020533fc0028080281b0068348002236d50001c02dfd800d20801d9f16c734808c080274d00089c84360800443067e30801408018b9001bf88004080001d561cc0806c08004fd0e0298801408000ad08003df08d5c100b208009a90358a480320897b2f0000c8801808697ab000098800a08005f3015d2c80120800125013b9080a808000d302a6c0825802a3f0025a01bb14000a08032b30007c8800205b60c0004080006703387c808c08004ff032684806698438800f4081a245000ab083240802d430087a8809c08006ad050c70800e0349640066,
  0x8055070015608020080491f0043a080300800dcd027200803a0808a410013ec805a0801d4b1588f8802c086f6af000080810c0d4808016a4ac8f4015008004eb05a35c805222edb000423393b400140800acf012af4819608001b70685f88182080296500cb0c809a0824de10000c08024080149f092a1880189a789800088c2a48002a568d54001008004fd09df44803008010c901026c801418cc14002a155a6800463c5eec008408303dd00026480e4080099b0af3d4800e07f7300064739698007208062ff00c264818808016690025e480fa0972c00036080026b13f5e481f4080a0210079ac8024362d7400283b5ca4000e450ce80090080969d0004788052105edc00fe7653e80036080316d0044748006067d00001e39fbec002408036e300044c8040080062f003e048006371c70006805b120004c1060f8004e0800b1b001c748020,
  0x800199022770802a08019810152348018039dd40012108d38002a05b1ac001408ef41300003480180802bf901b934801608221a1000a50801808073e7004f80802408008e9131208801e0ed33c0012030bb8009c080249b000c6080181f5f30001a0839b0900020c8036067eb0002e0805323005cdc801e2d8aa8007e080013907eb1c818608000e9213270817c1ccd480018025e08001e08031ed000b0c800a08169d300037880060800985842b8c800c08e8d6b000054800629674800180802f6f003ac880980800329012f68802e08007613020dc810208038d500f79881100372f801bc0803f790026b0823e0800445409b54810e0bdd38004a080063d16b814803c0387a40030080b43d000154816208b82cd000058817295565c001a773990009a083d33900008480060800101013a10801808004d5007f2080440800b1b091a188042b6df9400060800b8d054f2880586cc828003c,
  0x806ae1000710800a32afcc003c080004308001cd067b3d001205a000001808033a30005d08018112e60003608004070062c4823c43168c01fe0f38c0001c08019150046f8850a080048100bcdc80201cac2400120804fa500df90807e080074f1ff55c800a02cd0000480800cf14805d0803e16bcf4001c0800a6f3ecc04805008018eb0024a4801c4bebd4009c1386cc000e10bf50000a0da9f4001e0800b93002f408014080654b00029880247a7350000424d0c8007e0bf5ec002408007c30609b480360800bcf002898803c0800cfb03ae60800e048eec002a1d3b7000f0080006d38bdf0801e0728e4006c080f38b00028480660820bc700019084f824e980011a083715300005c80605d067403de080006703f25080640815c31000348800e07f9b400040800a81002ab480021d7c20000a0800257079914800c08019972474dc80300805671001eb48012,
  0x537ec00240338b400220800d8b0057c0818208001f7100c548112cd1b380084381b70008a08036f701d5a4814405d4ec003808098f50002ec800a067590006008002cf163470802c17f5a800960808d85003fbc8016080295d001e00803212082c000a1ad2b8003225bb9c0036081badb000b38802e08079f30010a48054080292304208480240800b7b80244c80260893f55000020804808006f119b8b0800c126fc8003a2fd21c00120800aed003960808c080121d0e35e8816801d18804f2080294707634c820405012c001e91f2d0001e08002a505e90c8028080551b00bf7c8072080416b0232e0801a081ad2300058c809a08012410023588018032928000c054510009e0500440028ac3dc4001a15f410001008003b98acff0802a08017f5001fd4800c08036ad00278480540805a3b00f2f480240830c3b000684803c08011fb01503c800892e97c001e,
  0x646f80030048828001e9e78ac0008080127d004cac80ea0a3dd7f00000880ac080024b00f6c0802c0407c8007e0816ef10019ac80960433c0002408020fb001838806609127ab00002c8010080534100d284801a0a0838005a1bfc44000a05e770001e088351b000054800ecd9388000c03e4e0010c08639cb0001f880060809f9100042c80ae08011630101a0800c0b9d4800262d491c03ee1f15e001940783c800c008009d950039881ce081cbfd00012480120800d8524b1e8808e0801f9d00d734807a0a1b28001008009050503e880b433d560000c41b488009c05c1f0004a40f25c00b2062a4800506f28b800120800a39001714800c08007cf009ed48064080009d058e6c8036903888004a080074513e284802e4393c8005a03abe40044780254000a2a5688006608028db001e6c85000829e7500089c8018,
  0x800335055a588018080055d5c3088800c0801633000ff0804e08041cb000f54816e0839a6100049880a4d388f0001e35acbc00fa0f8d60010a183c5c001074b65c038c035224025c210bac006e0805db90013c0801001b2a0005a08020e705cc7c80480804973004a4c800c08517d30001ec800820aa6c003a08005292909408002221744000408027c500081c800e71028800a2080122300e86c802247ae700164081910b000f2880120826939000ae4800c08026b305bd74818008012af00398c815c01e9d400fa080010f66f360810a78955c00cc08032b70052f480120d10b0000a0a4b8c003e08085a5011c008088089f31f000030803c080b98009008004eb0bb30880b608040db00136c80582f32a40024080ac61000774816e0999e230000188038080d72700179880220303b4006008e1fef00003c80320801777000dc081de0800841022f4481920800f7f450ba08264,
  0x19866001160800305016d6c808808008ef0562bc809c14f514001e08000a708003ad05c4910018038280002c080066500ab0880ac080015d080017f00b8b101b208570d300002c8042080ea190001b8805a08016f9002c9c82920800c91002730805473c7e80048083b0ef000198800e08051e302733480187c32640028081aec100135c80060800115019a10803e0da50c003608aab800180bfe48000c0800b8d01bd00807c080eccf000fa8801a0801381001cfc8256080286701660880060800f170233dc801a0c4ce8002a08009ad0046c4806c0805d5b00382c8082080017b0b2368803c080004908001990a9ec1002c080042d005f68806c1f37300012080a14100148c801208024f70c3f08809c2f88d0006a4f0ac401e80802777014224847808001b701689c801e080643901f1408008080032900839080180801549001d8080060802ccb004a9c800c081a66b0012bc802e6c3300006808086b3000f10804618a5b400607d1d8c0006,
  0x80064d0086f080420812323001c64804008000d31fd70c804e08115ff0000f080260894a1500001c800403ff24000c7a5254003c5d21840012080026501afe8803c080298f0c0b108006080258100d4ac806e08172d50000e8807c4df8b001be0d526c005e080040782ba088012080051505ed9480180aa5a4002cd2559400240272fc002224c9600066c2a204000c08b7253000054802008001d3008204804c01a61c05b809c7de500000c80620802e5b002950803a0824827000c6c802658f870000408ffa150000188006080064d12b424802a29b96800140800a49063e20800a0800c5b0b7084801408611e7000104805269af80006c01add800441ca1a0006021dbe000d808051b9026e308036080080f0042d481d4080f76300397c8030686b54001c081fb31000bac808608962f90000b88154309a5000420800c315022cc800e0802a6b03d490812a080975b00eb1481fe,
  0x8000c5080040f0605b90002039164003c27261400b408002398eaf0c8058080017f00c15c800e0bf588004e080db7300269c8042080a9a3000298804642c0cc002a025e18000208004cd00ec14802e08016f9025b78800c100009582d700800e0bb534000a1540b000080800acf261640800a0703d400381a4fa4001e08000fb03140080240377980006080b6630001f4800a08006ad02cda881c422ab7000b403fd58002e28b864000608127210000c080140806f85000d288028080cfb30007388006853eb400084b96f400900806b1101613c800c080112d3b53cc810808095e300a2a4802a0803d7b000f508028083f40001e02987400d228a82000f008005d5a6fe00802003adc0003c0341d8003c0801e6d000850832a0a8bfc001608066d1015870811c36f0c800fc0e84e0014861d610012e02a29c010e0811b810007a88084,
  0x80033b017c14813808025f900164c80a29aeb68009408007578ae040801aa1f5e4004838eba400043c3a740008a910ec001001ab140014087815b0001ac802a088bf8001c08015670c849080020858cfd00008c800a0800a7f00d0988008d3274800547a0540008408006491435188006080335b0011e480280800d85016a9480020804aef00086883b808a3b4f000018827e0802d4900090481f2c739b8005e6e9f7c00120804d8100d8d8804208006a1008e148020080248502128c80d01970c4004804293c001e0801ad70016088078080009d08001c90fd459000c0253b00024541608002410000171a0e20805a0805ed900b0c48032497a880054080193301d960803c1e19a800060800a6f0157dc80420310d8006608006ad02705c801e08018d103fef0811a94c75401fe51b1e002f208005950116dc838a08260a1000498803619b69c000c08004eb017dcc801e,
  0x80079d040ed8800eb78e04000a0800373017628801e031d4c000807da640058080383300480c807208004a90076688024083d453000090805c080006708000a7636ed9000408000ef08002f907f6b100b40825fb100010880a88d8298016a08001a512e084803006c38c002e08003551646e880840800209069f0080aa080010d080016f02056d008a17c0a8005210000e505dd2c80128ccb5000680800b2d03190080100805abb004320800e0b79dc001e30d088001c2ebb7000aa0802821000f14808e377fa0008404fcf8000e0224a400100c270c0056080115f07d5f0806c01c568003c08000a322dde08046080016100a464826445117c00623f729800700800b57001c988456b410a400e4065ed400024102d000301077700066080b0cf007ae4801221b260003408043bd003d68804e09ee2c000208029d50d4828801215a58c000a08327e50006608002,
  0xd70ec002d403ead802002245a8000a082b9b10001bc805a03a23000300802c9f04f23080380826df7000080800c0802069000cf880181e12b8002e08039a701a70c805c80d364008e080556f009be8800608012af002544801e08237430003c08026081320500191c803c0804ed103cfa4806a0800bb70015a8804208001c90c132c805a080051b3e5710805c0ce968021c080493d00800081840812271001068801225ca64001a03542000100800329114180800e08058a3002be48018080b17900938c80180801fd303248c804608010b10ef0b8803ea5976c01b40db63c011a0801a3f04896082960822d110009a4812c08003d701ab0c8010bb48ec001809b97c0030733f140038736804002a08c1c4900002883c40a2660004e0b553c00060536580006028584003808098a7001e6480120800aa9016fb880464d43b4007e080023990c510800612b0c4004e,
  0x8030b9002d50820822416001760536a40012177bf00046084580900009c804408031730051a4808a1f985802700ea698003a90180c0002390290000a43cd04001e0801ee304ae80804e141f5400a2080003b301f2080c80807507001cf080c40807b770002e880d20803707059ea4800e0811db50020d8806c080263f001c708012080010704a534801008c3deb000024801a0804ce10036888168060ba8023e019b2400bc0807ebb00340c8076080227f01060880122a22d400d21f9b00018808019810356b081920800a3d007aa480240613ac002e08b9c09000018801e10c08c002407704c0026080398301db488016080052f003c3c800229ac68007608008f90041dc8036080055102c070801a080040906dc048012075fe800240802231000b30809a080078d01f7f480060859417000210840401dfa8003008002b30168288046080088363324c80120800223092c88808c,
  0x8010b1001900802a0800b1500c0c481f6100000b6d284081ee08002f9080036d028a75003435ec74000809e9540006c1916000f0082af2500008081203a79c0011e082bb4d00006c8146082df8b00080881320800821c4bc748004080406101617c809c05b02c00200801a2f0052b4801601aaa8004208072a3014d0c800c08021fb00237c801e0805eaf00b9108014071158000a1529f4007e080292300265881fa031cc4030a08075a100117080de18c7ec0024719bd400260a7900003408018d103e5f880123fec9400020252b0000a01a52c000e08007eb010340801e036304006c08001e702a584803a0800137011b9880d4080004f70ed90804c5ce3c801e20226dc012c1752dc0046080020b030b10801808000ad56a2a08006093dc3900003c803608001cd0168188026080009534263480340801d8900108c803cc184a400608cd69c000c67737c00da,
  0x80a0b70055a88004074d30003808001af080040700e6c100340fc82800d20859b8d00003c81ec044ab4003e038a2004600d31a0028401acd8000a369a44000e0e4e98002e082516500015c8014080115f036c4c803c0800fd305b30c807808002dd259b4c806421a9a4001a01dc00000a08317ff0002ac8032080b66f0003f880100885aad00007880303f1db8002a0ed8dc0044144094000601cea0001ca920480012080242900111c800e08009f70937e880060d341400300800a6306677c8016080a535004dd08036080094fd28964807208004690171c084d4082c99900037882b201b08400a80879d21000024807e1f4418001a01fc940036131f9800040800115028d40806e032eac00481a8e64003c08015170033c48004080320900804c802c345dac006402f1cc005ab6d60000263b0614005804101c0002,
  0x7d3ae40080167584003c0dcc84019808001e70161fc80302a1aa4004608016a9009e58805c080277703f980805e081bc9100009c809c080008907641c812e10efd001f637371c000608001cf16195880500804219000668808208fed7d00003c8018165294001a974a5002bc080015b04b348819e0800ac1be0aac80384e69ac002a0801b410238a880426ee6cc000408e704006008364270005c48096080016f1722c0801e03243c001e0803f5f04a3e8801a0801dc50072f4801828d954006a29f010002c0325e8006608002f5028c1c82b0065514027808009550e47dc803640df9000120800ed113aec4800a6252a80080542e28008e08140f3003a8c817c57932c002a5faf10001c04db080042b51b140020071674001817a08c006cd7ce3c01661000025200940800e357c64001e0317080018,
  0x6293ac002608e7600030521a4001000803b450015c081769127f400281c601405d20801d95010ba080220812d6f0006fc80081a5bbc00405d579c001a08011050097b8803a08005f31f0c8c803e089c61300002880040800ab500eee08080022ee000280800101015e70802a13ac64001e08029d500a68080360800089080008b3613450014081f2d700009480181a37dc00fc0215ec00b8082cac50008c480180800d2d34859480140803e2304378c805208005cb0177d880080807705013298830a5761740036080762d000eb880304f1808000218db2c00060801d9f001bf88048080015d0d316880a0080122b2d82088080080611b00bf68813e080421f00048482a43aa364002c19df8c006630656000341afa48007e395994000e079e2000280800833009c30808401e018009208f308f0000648046286c98011c093fa000043d61b80006,
  0x3eb9b0005c0802a130549e880300806227000298800408001190cd59080de07e8f400248b2f54000e163150006a080010701d22c801808246410000e481042776cc040c92e44c005004bdfc0016080349d0007e080381b1a50005e09d71c0038852db400be0889e9100004880140812365002a2080f41aaf78008a080002b08000970691a500c83a7474017408933850000f4800c6ee9c4001008013eb007fbc80e4148dac00420806fa30070c8801e08e3dd100005480380f75bc001c08005db01563c8020080064700454c802a080017f09eff0802a0802e25001f6c80dc067e9c006c08001c90e5f2c80960803fcd0004e0821208004cf07f48c83280800e6b7380fc806c33bab400b6160d7800ac45ed30006008048f70033f080560807d1b015214800402d00c000e0806faf001ac080600560000024080064d004e688006082455d000a3c80dc0ee8540084,
  0x814ea500099c8008083f1eb0000bc8004cc3e640056081573d00250081c8713b100166080729500168c80da080151700d390803a02d2340006080243d001cb0800e084a4c000a08001fd080055d0075c1007802259000482cb14000900841c1d0001208036080016708003d700bdfd03cc7a1804005a2985d8006e067a0c0022081afe70000d8804419c3c0003a1dd06c00d4079f1c00d208000df0a7d80823206d20c00140266bc00600800ed5147b5c80400ab2ecb00000c802c0b1704002e084f000024083a18001e0868d7700003c8008924cf40066a3fde0001e0802a8900062c83b40801183009cc480102ce74c002615da500028080080f020c4080303454e0003208003d70b16ac807008005e73a9e6c808420b194000e11e22800347a8f50003c0802b7b0074b8802627d0c40402b08e38004c2fa3f00030,
  0x8012290084dc812007594c001608048e504440080120801c73001f4480060befb000240800bb900e0588018080059901ab38801801bc78006c05e290010e03a41c05e8d2183c0008080785900026c80188e4f9c001208002936d3400804208011c5004f8480fc10b0bc003408039410071f48006080041b008d308168080011b00c8408020080875b000a00800c0802c39001d18801c0c12f000020802363012d4c802e886b30000c0800a81495228800c0b6e20002419b8e8008426403000481cd340003824517000d808000954736208078086b65f00017081aa026bc400720825f8027011dae800280212b80054307b60005c08cbd8000408005cb0034e0804808000d30800239011c11006c01f218001a0809f730003bc801c0e2dac0062080b4f7000de8803608002333b3dec8010033edc0012254b68000c0800011080044f113a01001e,
  0xf7c740026080065b0089d880600801543001c7880240802af1003a70803a0804c7300d1f480420c9ca8000803aa1800840801e2502704080b844e5900036080055100f2ac802a080031308005f300dbf101e804ce4000e4080ac5b0002f8800a08003a172e37c80ae080d013006b28832408001a308006bb010ec10020080163d29a68080580918247000030804a0802fdb00c62c806a136c98003202e8d400c408005cf1d6bbc80c6080017502e05080c808028c10009e0806068bc6000160808c1700236480da08028f702bcc0809c16e5a80004080090722cf808020080629b003d40803008008e90c11e0802a0800bcf016594804008004250343bc804a08006793e28688106080008301d6dc80aa080077903833880044c84b0004e7805f400060803cb5000af8803205bde400420800e090d148081500528a0003cb3d968003602ed8400f6080f10700113080f4031398005608000430464ec80aec1daa0005a,
  0x205e000fc081cb71001338810208394d9000144803e08ff98024c0ba07000280dd2800020080bd9d001040804808039dd000d108352029d6c00200c97975000004806c0b8bbc001c0803d0d01359c806691233000b00831c210003108022080ee190002ac805ca34c5400ee0800025080009d1f12690134080768b016d508030222cd000044adc48002a0804bbf00ea5480860421e800166d2edc0032080a49b000208804e3936bc004c764574010e03de18001805a1f8018c01ede0008008c3385000020801010000074f2e40c00208014d50c2d1c805e0800239020880802c208e28002a1305ec0082080137b000c30837e386cdc0032080077312f950800410000830238f8800e0800455218d8c805a08001a50222e8804208005c9c2d17c809c05d79c010c02703c014c08650a700007c801209dc0290000088066083a14d0000bc804208005cf0ac418800a,
  0x505b0003c88b4380012080037751311480123be1d0005c0800e8f12fcc88046080470f02a7ec802c04cf3c001869dfcc00420800371004b80803c0801e6d1106c881007c7838006c66f87001a6080080f02a65c8094096ce1d00000c82701b645c001e185be000120802969097374803c0800db70126248084080179500c75c80501aa064009c0b57cc001035d02400a86386dc01dc08257f500011c819204a1c80028080fe9f00016880260800abd1910e4802a08049ab00d8688084042920008a210ebc002a08001c9080021d028a0900ba8831cc00b808002b30226a4804407ced40018080220308287480ba08000fb0f2be8806c0806ebf01e830806a0800649030a2c80da049018004e08097b700024481dac4a458000a08001370672cc8036080146b1e1698801e089db01000054800608ad123000090800e080017f1566148022111a50005a082027b000084807e,
  0x816c9900064880720bdf0c00380506fc004c090dd4003808044a100152c8078080463d0214e48078081f95100026c8066080020b504280808e08044db0027e48054a9c9a4002c0803afd04843480341075ec00320820def0000b8832808006bb18b59881c409dcc000280803925031e90802c08002e301d6d8800a0849b4d000054800e080063d042368800a08005d50766bc802a05ad80000e139a2c00ba080098570be5081c0080c181007a1081460465040054946f6c005a325288001e02818c0076199920001808014bd00387080140800b47b64d28809008000bf566b2880048554e000f008007cf2d3600800808001852b8130801c08121af001a28808c01fbe00018024d90003404dad80018083d073000138805601dbe400280e77bc032a0d7cb801a03a53b800fc02c7b0027c050b5800ae01f66400f608015d70139108040,
  0x81d13b00038880160800d8d0ec1b4802c04d6ec000c080036d08007610076ad00360806b0500680080a808223ed000bb080a808002e30118a080ee080ddab000aa4809208002830c26e08018188e70005eab342c002409713400b6080011500f8c0800c081c853000598821008000bf080010701a109013603744c00c22733380346810ad40012136488000e080229100b68c800a0837dbd000048805408007f700f450802008001cd325af0801e080015b05f0b4800a080873500078080140801aff006bf8801c0560a000380b01b000600800be9016fd0805228917c013417983c00c01f45e40034238fa4000e08098c900116080a0080092f001b60802aae476400a809b3fa100000c8038080007f01c8c480282472fc002608035c30025108096043d2c012a0801357001b3081b008001eb06cff08008047e0005140800f310043f88020080013d071378802a0954a5d00001c8058082f9d500009c8006,
  0x4c5a8000e084142300005c80160f6e100060083c4030002d080140800955176df880220801a870336cc809c08008cb009aec8018080097118edb480260800dc9003fd0806608001a308001c9067f7d0012bc6da0000608003fb003de480d2070a50005a08006b923b844801e0800eef020d8080c409b09cd000018836e080013908004c7010bdd03540800c6d00165481fe08a91d100006880100801e2b0754688030080006748cdc88032bc013400181dcbcc008a0243b0000c080e447001048800602f98c000c08000490957a4803a0800aab5585a0801808000e3080019119c891000c01b3a800621afca400c408019451f329c800c849fcc0012081125d002b50802a060b1c006e0801fe1161b60812a08008dd001df480ba4a491803060805747000c0c826408000617bc03c815c080017b028ddc8018080040f0106d4801a078ad8003604e5e40030080d7a7001e64805208001f7033b88804808008230089e8816e08006070114548002,
  0x305e9800d40930ead00002081021fbbe40060080cb9f004f6c80480801933014294810c64f374006e0811f05000358801e401f54007c8a464400b4080317f060b4c801e080e32700018080b4080015d1001288120080037700a668828242210c00c60f6108005c04de30001601f92c008a08020510015308026502bac0090080774007608012b3004de8807822bdc800bc080113900aa50809a3d6dc400a4081e3ad0019048036046d08000c08011f501dd1080280801c7300444080381d5e70001c0800d1f002808800e028f0c006609c70d100001081f2390acc022660a98002ea7d683400040304d40006025ea80002080067f0eab8c803a08010250047a08084149cb8008c048d0000ac1bd698002408003b30204608014080124100365880cc652e2000c4047ad8001e03309c004808002870b3574808a,
  0x80015d04e4cc801c063d2c001e327720000606810c00365f79480048081546d000198800608114c100146480320837f2100075881120800107080011b022f8d004a0800fa300e3908078488480004c080582700c528805a07d64c011c0800185090724804206b348013c080076100b400840e0806785000864800c08000ad08001b113680d002610d08000dc08005d5a9b558805682c4d4001c08145df00122480ce09c95800180d8e18003a0800151011e2c8008080016101bdcc80520800d690494d080de0803dcf00066c80483b7e7c001408049b5000664804236f628002856bf080030080055700c76880740800151011aa080300800b1b06c500801c080002f08001bb0e053901fe02f3dc017a080058f1964888048080020b0093a880620934dbf00001c803c1604ec007e1b395000880806ff700d20080a4310bb8015401b2700056b252b400361055d8001e080c1e10057f4803a,
  0xb3be18001e08000b5300144803c08006ad00372c8068080088300f3bc801046539c001407ecec00280db26400cc0804ee900ba9c80320800a85210d6080881f22d000480800011080006b1e7801003c080109305e998802a080075100a02c806015849c0122082853d00085080221c19dc02ba0e44a8002201983c0012691110001e08002e703c39c80660804031000d68834408148ff001b80802808032350013b081fe0800577d9092c800e1e0c880030080069d133fb8807808001070800269030129000a08005cf31e324801e41e57800800806023000488803005f04800240822025000f70802e0800d03021e1c809e081b865001a788054080044f076c10803a12e10c01c40b3d04002e0457f8003c080150b0024c08020090380001860b15000420f4754031e084899b00013081c801b500001c0800095080038b018439008008006550054888106135a8c00aa1a4d88002a,
  0x4862a0001208000a7080029301ef8500f20803701000c08800a08076030013ec8008895fb400060804459014b288072ca13fc002296be80015001b36000c0080116900f960800e0800b1b00985c80d0080221b00134481b8082c02300009480fa08007554f35c081a0080045d00940080100812b23002220801439443800300800d85010e88806a080420700234c80420800065080071302460104c24f2e7c00b41782cc00380954f5100001c802a3739d000220800d1f8ad74c800e08303df000790802408247090002d880220800133010e8480180a99f2f00000c80200dc2740082420ed00024080022d017ef88044068720002e080118100180c8276080064900e77880440805d5500167080700802485000f3080b00800f7f0010908030035fb000a2927e6c001225329800c0a45c1801c60801c13030b1c82660dd990000c080ba0d00b2488048236678000c35941000420800fe90056a4803a,
  0x106468002808005951eeda880680802fb3000f98809601de3c014430027400e2080044f2cda508024080003506baa8801805d558009612360c04f4091fd6500001c81a420e084000c080be15002d0480120801b9d0022a0801209de87d000014801c1e91bc00a2080d5c7008340807204404c003c0800959055614803808001cd36e41c80160800f5b5fce088050080102b00a01880760ac314007803654c0084492edc002053370400060861db7000028801c08006230426c0805a051abc00b6080047f00fe608076080addb00857480383a1444029a0b72f0012c080020b04800880160a0ddc000c09a83db00000c801e0801b37198f188056092265d000014805e08000e30156f080b40784c8008c08005b31c03f0804c08005bf0720d88140153bc8000c08001f305ce60800a0801a7d00093c803008625450000b4806246b9f8007c080166f128a3080980805437000c4081f0,
  0x803b7b0406a480060819d9b0008e880620255a4005208025cd0fbf40800c080283f0194b88008036f8800160a6eaa500000c806216b4a800f0080ae9d0004888168974f78003408004e1004950802010c6700028080028d05160080380800223017a70817a0800359004dfc83ae08044f900a3c081ba051f24005a0b25a800322c64ac0010301d7c000e09b5a80006062b84004c0811015000d8c80062a84d8000e8ae434005e08000350800443044fd1005a0800ef9300a2c81080235a4003e1de7b0009a0b6c3401c230d2a800244ff770000814a26000c00800ae57e3ca080780802d0700ee3080100424500608080264b005e008018061810005ed97e2c0020054cbc00280745ec004408072a30011848058080d5df00443480680dbb44003a2a1ed800261e2c7400300802fe7002f3c8018081075100488c8012,
  0x800ae5004cf8802c2e4ef00012ce226400b2080023b16c578804aab655c00420842b510000708010094be8b0000308038080017b027740807c445d88013a08052ff00717484de0800737021f78801a29f0a400180800e8f2df47c806c088da690000ac80240814c8d00133c80164152a800a80802089005298800606ed6c0050081ce61000214801c080043f00a65c804808095cf000da480440817573000134811a08110830000e8800a08000c5023b1480385157ac000c04a0fc002a080015d00b8a880300800fe901ca78802ac275e40010080511103861c801408007cd0139ac801c06d4dc002092fdec00b20800f6737d220801e0217a400f608006170032b880ce08c61570000148018080d5370043cc811208005cb0187f8815812a9b8032a2cf26401c017f5d40008307d6c000408015430020dc8048080134f3f309c80ae0813bd100360080b47c261800b603ccbc007c,
  0x31fe4004629ffd0004a08000fb5880ac80240f19fc005291c170000e16e68c001e087eaff000098804c08001674a2c20813ec4f9a400b0080044359ce4c828e08005090090c8820e080cc5900894c802c0802ae3000f1c8028080038b064c2c800c03726c0020080732b0002fc80661b5fc000060251d4003a080b48b005c40800c080062f01fd8880800810d35002ba88016080f7510007bc803eaaab00015c04e818000a0801115015f548032080093501289080520660b4000c718c1400244747bc0020080103f00262c802e0803b7101d670808483f0b8009008007bb00da88824c08216890001508294095838024c080003b06c1b0807a052084000c09ba7c00100811179000f3c806808010c10030f4804004bb64001408091f900c57480160800097080035b01bc61008a03462c0128080016f080075700db5d003c080097101c204804608015b500532880080724280010,
  0x814c6f00027080a2091e76500003c804e08001b1024cf0804a0c1324300000480b408071f5011af4803404a9c4003073e3b400c638fd60002c082f5510000b88166080051108b1ac83900800c0b24addc81341940b4000cb45cfc00122f6b28001c0800bdd03840080782933d000200803775066370800c149f18009608016b501f1ec802e06b0d0006ea5896c001e3e870800220b280c000e080aa47000248800c100019100da20807c080013700c9a8836c0b99100072086fdc002c53fecc000c080615700026c80480806e3b000674800c058064002e08000b5045678806c09c1e0005c0494f8021a08005d517d5ac815e02a868013608817990000fc803e080009708001610309d1001201f36c003408075e50008ac800e075478001208002cf0652cc806608003df005128801c04e6c0000c0224b8000801a6380058153a380026,
  0x80094d0d4904811a086b0ab0001c8800c0c2be0001a037c1c00280800b890673a48030d192a400240dd9f400123a80f0000cc64158006873ec58006403ca20001a21c32c000608297cd0000a080400805c4d00882080ea08000d30147cc80020824e810002a8801e082badd00053c80de0807591000650829e08000c508001a5165ad5003e252148003c080026b0116e0804e08004932bf06c80065519d8003c080065b33a000801809e614b000010800a080063d00347480303497ac0072080147507192880380800c7728fc5880f0080052900a16882c401c5a0008408009ef003778800408638ef0000308042080445903bb8c804e208650002a080071f46f8848008566734004c080136d001044801803ad94020c03476c007e08006790d1e9080065602e4004ca32c6c00b6080b3e10013a0808408000e30121b880d02a4b78002a251b8c00e0309b44000a,
  0x30068004808005db0d958880040f16e0003202798c003c02cfcc001e0aac865000008801e06ff14006005c50c001e022690000608024af00206c802a0dd3f0000a1161fc01560800e75719b50837808001d30b6340843e08025ab001584807427512c0010085b41100012c800808000e900fe0c800cb56684005a080551b0065e08066080007f080040902f235002a0801f9d01534080601a9c8000340801e89000738806608b6d4001e08003b30680708024080011b190848802c0803d2100a49080420843c8b000104804e08287b90000d0806608011051bf904800408010690115ec80060800035070e90805c2eefb8001c0800017502f80802c080092501fca8801c08015d7074eb08026081bfa10009c48078271dfc005a64b400002a0cfe8c000c14b6ac00100800f670028148020087a0403fa080350900744080680800d55159710801808000650fb740809c0a964803ee,
  0x8a6951000028804608002870a46dc802608015370140b0804c0804eb3002448804a08024a101a854805e504b88004208008715ec35c800208001a300e42080160800fd91f3bfc807808189410001448066103bd803780800955004848800c08041bf02091080ba08505c00080d2f440090a22014002a0234e800240a7030001c0802db3045ac8801e18dd1c000e08020b1020660803c081ae31001dc8800a0806cc7000954802a4ff6800068095bcad000010801eb48704005403a51c002408db98b00001c802208005770114c080b020e0a00042080195b00301480dc1388ac005a105150043e080038b7bd02c82e2100002f26d510800e0d156c001299a9300030057d70000c0800a75b29dc8808e17a924003008005bf7c7c3480360d3830000808008dd1178008030080009708005ad017a21003608002ab01e07c802808023f300423c801a0802417017110803c0800bb70070a880c0,
  0x80004fbb4f6c802e0696180014034990001e08060d9002b84802808016c30023dc8002890e000058081520b0002d080180800581004aa080a80aaf10005615aabc004608000f1080010f0cb7a9001839d098003c12cf9000380801c99003b80802e0ed5ac00cc0815b570025d480ec0800aed1ea394816e0e378806ca08451ed0000fc80740800e590024ac805e025920000c080015101ba0880020802c77023e5480120deee0001c0ab94800324c01240016080006702eab8800c080156b2f2c8080aa08026c300941c80280ba54c00141aae6c001608009a91d3778800678c954001e040ec00008092c9000240800dc700122881b6d971d4000c080159726e2bc801008000472b61dc804e24b5c8004802c178001e01b33c007a63d0180364080038f03b6a080302ba640000e08007e1001c6481681a4e8c0184085f3710000b48032,
  0x803bcb0005b8805008011a1002d88803408008dd21edf08044380738007008016150086888020080101f00a62883946ebb0000740801609141a88802e0804337000dd4800c080c92f0093cc80560f0b7800e8c37878019a7814b400b808062db0011ac81c20b8500008608004a995ddcc800c037b7c001c08017e90171e480360800c5b0049c8808408653170000308018022e00000266e9b400180834e8f00005c80420803a4b000b18800c7257b0001015cf900020717550001c08002ab1509a88006083eec30001748026080380b017440808a16f15c044e080099b08e3b0801408036e300369884ce0800e5745d84480f608009f514272080280800e3b001d7080240800df304663880181a35c800206aef28000a14913c004e08bbd80002d2c40400040b50bc000e03af00000602c08400100802911003ffc805005f7bc0082080067f0f8f70800e,
  0x2bfbd80032025cc4003a081317b003cc08098081c49300037080040802d6500757880960800061225d14800808002cf00a2ac80420813b250002d88054026c60035a0599d4046008051cb0003fc800e2180b000181340e0005e082206700053480420268200032080051b016714801e2079800052084fe190001a4803008017090ed9e48054091f5c001a085220002418000137aa2088022080010708006a1017e75001e080ddbf004848806e08019930049b4809c1a5a14007602ffe800060802ce300054c80560813eef0004a0812c6ed1480028242238003c13da00006808002bd019d50800c08017bf00147880ea2b4d4403ee08004b102749881887c6a6800c608004275352dc80ac025a6401160800595077df880409ea378005a257544006c445f14001e08000d308001b1042f0100300c792000200214a0002e0800aa91871ac801a0800313dbe7b0807c,
  0x7c9a70000802a1a0002408019c70d6288800a4f8f9c0042080006d28140080cc08008f50026588158080036d005eb880f0080509300a29880182972d800a008003b30056e8806c08002e7ae30308090081e743000090812008001330468f0809c0805777000738802c0473e000a2200b6400b80ab283300000c8002080146f000e388018543ef8000a0801b55007e0c80420800fd90556e0800e6d334c0036a7a0680046080236303ba8480b603296001360800d8546ba2c83381bc004017a080320904c7b0806603277c0028582f0c00d2c823b0004e2f65740026080047f08004c10057f9004008cf88000e08006cd00af1c80840391fc0058080d34b003b04818208000471fb290805a13a084003a08001d3224478800808003b90aa528802208096350039fc805a01e120000e1a821c00340801cc903b5ec803008053230022d4801a01cd08009408001374a27a080e4,
  0x42cd8004408060370172008034995f8803d208011e716d1cc803008007510022a4800e080368b00072880341b1710002608027d1000a24801208024fb06bc6080400800a57014d6080500806da50024808076080792b0003548020163394007e433d98001815e3780028100001dc21d3880060805a5b00ddf4803e0801feb015fd080d80e486000e20df4c4003014ed640062304558001e1bc074009a080199300892880c211b81403d62669e80054080010f6bdb108014814768000a0802e03001cbc81ac076acc00e2031c9800480fc0a8002c080ddab0001d0804e021914001c0b886c003202ff08001c080061132b140805408032ad001e1880060800d2b404b8c80480829ad300012c802c09909f900001c801201e700004808000970e1fb081d4c8f97801ce269794004c0c15fc004408040a3058364802e08001f31f17f08060,
  0x806fe9007e60804a05cdd4052208095e30076b882640800209080074b009141024019514000580800a1301c350802a080112d00288c80300f42e4000208007450061588064168e10002603e1640010a1c5a4001208004a9015f00807e02a75c002408002a500cf2480120806187008d788024080016702097080140857f800660811e1b000104801608071630003f0800208104390017a480be0205b0007e11b9bc02520e72d0000e088e7b300004c80660530980054067d80002808075bb00051080300800287011370800208010930155148010080c3950001a4800e0800a8b097750803008030c7023c90803421e4d8001a080090500422c803c38138c004643b1b001ec080077318d63881380803091009fa88144080139f0036c081da080bc330001bc80022fa5680072080109107f27c8006080226300140880180467c80048020cd800540801069076af08078080048b4dd7c0801c,
  0x8003970da550801408037a9000908815605b79c010e08121b1000ee0829e0a679402ba080353302e0108058080006b902b80801e1bd5b400fc05aa2c00561151e0001808000fb05fc90801e05009c001672e388001816e708002a08a0acb0000b4800e0a77ec7000008801201f9040076162b28002608038b700217c806a080cf370088088026084ff2700013c806a080109329f088820c3fb9000016084ee1d00008480065e3698008008505f1000128803408007510027608036080020900849c800808014cb039a7c80300de92c05280801b9101507c821c080100f013b64811827324c000855a89400060eea30000a0a287c004e08001df045900801208002e348af44802a077a7800c61000011817a04800c081d0f300015c80021f3b20009a0989e0b00000c80840490d4002c080468d003c7c806c124574004808382db0004f48006037208007c,
  0x80c4f70080dc80380800cf700ab04804607dcd0000e0806df700892c80605eb8d40048039754002a3e21b00028080033dd3f320802440b2580078080017f09fdf8803e04945400060b03e00042080349703c68c811497f43c013e045b3800221b58d400aa01cee0005208051f500093c8056100004f71cf5080767a966400660dc668003c0801cb70090608050085c6c90001408018081330f000170816c080100f1e93488110090aa1f000028801e0803d37004e3483ae0c0c80000a041f94000c02190c00384eb614003aaea8f00042a2864c0030b95b9c000c0802bf300b184800e0801bd9015ff8800a01b20400140805a0d025ff4805e0802cdb03ea60802401fc38000c08004bd017700807a14f05c001e0805cc30057b080521000011d4b20c8038080017f01d164801c08d9807000054800c0f6aa4004e0801c2716e5708180,
  0x8001f712b38081060800af3041a5480660800c11002598802408000c532cb20801202184c003c080382100a7c480140801069002bc48010080007f0800359096cb5000e0808d79000b608066c71c6c00c008005cf485c1480c4096abc00f008175e100027c879808038c9067f4480800407cc00044c2a8c00245b99740036080017508001b1051841000e0a81840040080085104e4d4801a80f3f0001608002ab01f914802c03cb5c004c3c3e94005a0800053034da08030080006b12ccc08002490a84001819745c003c0800ed5012c5c80240800d4f008944803c02f2c4006c47d4e40060969dcc004e10b6a0003c080b2c3001238802ab65d2c00120207500060080ee2100049080b808001bb08dc0083a2074c6400840d1b74000e0800c41781c5880780800af30949e880060803745007c34847e08072950002a08018080ba7f001cb0800e23b88c00120938500022,
  0x80089b00369c802c052a240010080044900468c800e08076db014cf080180801ec5000ce08048080958f000190802a081afe30004fc80460802a8b0265b0803c1014d8009c080202d0dba80800e08005b306bffc80a078105c018e054538008a0a0a6c060408001c9010cbc8002058c28000a055b5400980309ac003009ab18d00001480360ee9d8002e080022d00fce4806c050f1c000e164938002808009a9005b0880840422d00042ba138c000e08038a7072a70803a0800ec30013bc801e0698a0006e080f4210004ac80784a6344001040dde4003209ff061000010802e0f0a2c00b0738e44003a0b166000b0ae040002acabee580016080ab7100335485f40800d8700aaac80080804be500448c800c15589400120e31380066080013d01b604800a0800281007818c01e0800b23064be480120801f7500b2688006adc844003e,
  0x81857b000244825219035802c208017f3020c4c810808002dd2b062c806803eb2400220801ca300c2d0809c08023c90294d880ae0800f5b00f00c8132080cbb9004c388002080b9030068ec804022bd2c001a0816fc7000a00800403cc7800b401d7300068080138b000ec08082338b2c000e080044f08007db004b2100120786a40012299db8001808014e70e02d880d0080015d16fff880c20800dc9231cbc833c0800c2f0023e4822e96ebf0004e033ae4000a08009eb8cb98080540803541000888805608023dd004514800c13a8e4003a0800517030720806608003590ccccc800e5a72f800224ecb940006080061f66994881320c833400de080214900a368800c08005b302e890805608002811bea0480de08004cd0d286880300abe780018080002f6bea988010080058f080060d00430900a2193a1c0498494e8c0158081d1fb00020c8094081d37d00012c80320922480034080043f020a00804e,
  0x8174a100037480220811d53003630803e0800511b6542c8198081cbaf0000ec81ce0800fa30022d882380863c53000138801e0801b6501062c801e0807c73001e60807a6f7e1c00b80802f4d0051b4800609e2500108c46320002ca61d68000cd38a100172080049d01449c80aa0808ed300999880160800c9d011e148006268500001a7bfc2c001008006a3021e1c809e0a4d0630000108042082d4bb00050c805a57ada8003039e12800464f5c3c00a202ec6800265555cc0010080015d00ebd4843e08a6eb300006081d681eddc02fe0800fa10ee188800c089e63b0000608012081f229000294806e53a7a000040800b6500fd68802431e3900036c48edc004a050170000c080055702ae68807008002870098b8801a08010c111e15c800448363c00c868636c001e052430003c05c338001c08eda000140803f3b0087c8800a080010d01cdf48014,
  0x190370004806f80000a614c4240174080014b049c8c828408071ad002da4810ca487ac00920814e090000b8817e01dc04004a0b4e08005822a5c800800800133010c4880840801a05001c40808a080e73d00010481840802acd01d694803c0800c41134934806005f964002c080030102059c801e080cb53000dd88040a4bf68002a08009eb003204801e0800ad9001998802c0823b8d000430805e080179f10e354808c0800a8b002e9480b40800bdd002ec4835a02bc0002ca0800805004dfc801e080a8290099508036080183500aa848010067c440024040ac4004e080047f01e54080320800db700122c80040800c831c5d5c8002021bf00046083bd8b0004d4802c0800cf13468d480280800761003bf480541f2fb400420802ea3050a30802a2b9fbc00f8b1d2ac004605946000921cabfc007e080326f0005008112081089d0001d48026080035900439080580800f4f1480208086,
  0xb9bad0012c080051b01e1c881200801327018df883ce8b78cc0024080cb990002bc802221f330005408002ab935c288074080753d000400805a02c7c400240801b590898dc80580f44f4003e3830d8000a15c5ac001203d620004a080a4ef003964802ad241a800400e06b800ec3e0aa0006a14445c0020080496900c6f4826a58d518000a0800a6305ebb4800c083bc6500017480a87491cc000e0920dcd0000208058080016f00ce108146087588900011c84f208052db0002c080060580fc004603c61800120801343006f84801803a02c00500807b55002a748052080e68d00141080740801ad7000c0880281f6ff8001408001750e6c30809403b238002c884b10004608000e902fb8c801e800e680048080b59900022880423c9eac00180800dab00633c80141380ec0010082557300029480780800ae500864c803c0369840032,
  0x80150b101ba4816a081c6690002808274092141d00001880720800757002d54801a080406d001a8080100800223514260800e0800241015dcc806008048070011b4801c0700a4001a1e18280034083f2ad0002d080a2080002f08002c505801500244425cc00020800c0b1f7f208018100001f08000593bbc110006080c457009614808202d5a000ae084aaaf000174831254d9e000e008010f300dd60828807537000c05f63f0005e134c1c00680837b7f00070480780b321c005a0800191047b608042350254007828109c00460689a0010e08008c300e964801e0801a2f04318880140800cb9007520804605af0c001404f49c000a028db8002a080092f57c894800e080039703ecc8802e3078fc00a802b86c00201065440022080481903b748800690d92c003c080fd2b000a8c80200804d65000e1480420800e7126deb080240881143000088800a569f94006c0800b5d003e4c8096,
  0x80059945add0804408208cf001508800c080015d01879080300801b05009770800613bfc4002403a4bc00a208079cf0002d880a832462800dc0801639096c30805a01eb04002008002bd080031d005e850084080085d025f9c80040804f8502874c82b8081012f0000e4802408007bb004c2c80140804e1900033480220814021000588801a14047400460802263003f488026080f319000f0480e808000b508001390399cd01ee0334900054081497b0001d88018245db800a60800355004a948336080064d563c40802608011a50014d48046080044f080058f00b419000e0b72e4001608001b7008fa0805a08007eb50a75c802c038c2c004c0a049400240809d2d00038480aa01ee6000540802089001a7880fa1a0a0c001e0803dc90371588062080089b1471b4814225974000622a45ac02f80800c310c099c8002594fc800060203140012672ec8002444b250000a0802f11076cbc804a080232f003e18800a,
  0x4434800f6084d7e300005c8016024db0002a043824005cce569c007608007db009e88805630435400700800d810694ec826608020e70a858080223cf174001e080006d0fa200803c01b618002a080336b08f64c8018da99c4001a100015b0471d0807c116d48001e08072f500162c801a0302c801360803ebd0003848342080092f001f088242082ccb7000094802a08006df0062608078101930000408016b5036978808c73a450001839032000120804de10024a48096080046901a9f0801619b8dc0132660780007801b630004a0802c0900163480769ef430002608006f1203ca48034087e76f00003c800e140d40002e08001750e59d480440887e4002e0800a6f25a100806c100003b9f8b0882400814d550028f8805c0803d430007308066a3f1b40042080317f005560802ea655c4004208000c50443408030062e2000429621e40006,
  0x69789c0236abe6200004080079f02a8e8801a0842b890004b48034bce74c001404586c00480721fc001e03dfe80124c2f04000140804451003d4880780902f800184f5028006059b56800c608091bd001da481b6080c9bf000140812627d154001008125d10012848084080098506150c802a0802e57033588802411be30000c080450500ba4880480808249002d18801408021dd0be8a08082080207d00d704801a080093501407883040590a001980483f000300d4d30001e0800419034344803601e1f8005a0e63c400f208001df00b390800622be9c001c080006d1559c4803c80f97c004208015c5002d30800e08030a3003ff4806608025930015b88040082248300019880060800049080007f500c9500361000007d1feb0807404e27803b4026fe0002a093b0c001808016eb00cc44800a098f51700001880620800a67006a3c80ba0ca0100054,
  0x80024b080035b013b7d006a0579d800448019100006084d67700005c80340805a6700873c80328b6118004e0800305007fdc80225cc29800322ca32c04f208001c9011b90800a0db234001808003b9b945f480140ffebc00780823a1d0006c484200c68840016148cc8002a35d474000808006531a827c800a0841ae50000f080082d31c00022082491f0003548024080035f00c36c802a0529e00002a849ac004808000ef015dac800408062270052a48054080159100327c800805f294006408002953728dc807211e5600018081514f001d70805604716400100800c2501dde4806c08004e10076148002c6b7680034080c70d0008a0808c743668006aa2771c001a08006f7003380805e08063d90011ac80680800101014dbc808e1422a8014a01fa4c0162080bc7700018080a264c5e40036522d50003c4190e8003008003f560a6388276,
  0x804bcb005104879e08169990007a880b45585c00030080d43b002360803645d19c002a0abca000040800a490fee68802ab2ca64005c0800bb900ae048010444b4c0066080246700fd20800e10bfa400400acdc40042849c000014171488002e0b2df400305b79c400661ab53000080647c0008e021d2c0090080058f045d74806008000c722932c801439709c000a22b7f8008a6372e4003e080094f0452688018b663a80120082d673000148802e080193107f5fc8168081444f001aac834e080085f13eb408222081113500030c8138080352d001074801a27b9a8000c028640000a08000ef0800989010a050014082f2a50007e4802201efc0005602b69c000408006413af8fc8080a45624001e080033d08004c1006e31000608016190021048006213958005a08012232c1b1480180800f0d1f0364800c0800f530191a4804608120f50002d08062,
  0x8013f3000f8c800c0807973006ebc801e080e101000c20804e08005b3019ab4800c199d8400060d3ba00018244270003a0801a2f00099c801e0801e25000780801808004bd363cf0805a221d9c0008080254b00190c803a395e680036a91694006202a578007608e7c4008608497ef00007080724bb83c0018083aa2d00037c8066759250002e14238c0032082216b000230800c1318b8009c08001cf3f5b00804c024e58002670192401380800a6f5f39cc83b40b726c01ce022fb800dc080031d01cb90801208003717427948032b4fc6800120803e05001784803408673c002408013af09ecc480ea08001670135c080208dbd80000a5e3e0c000e0e6cf0009a0801115011b2c8038081da8f0001dc80a0020fdc00060800db702202080081a2490000a081681d0017048032080215b004ac880dc08018b3005a60807e2f36ac0020,
  0x8006d9006f58805a01d29c008a0800071035a708040724cb00092a50104011a06c0680196080177b000aec803c1cf2240066080003d08000470e29c903f608037f1051ffc81e61225500020080285d04d7d0800611921c003c7eb444001e203090001e0592340006084861f000068800408007c30211e0801e08065710003e4802a080019902193080320a443400281298dc00140e144c00180801ec100762480785d45dc00d80800115137dc4801625fc0800a20d26e402ae0801ddb0eb16880dc0807ead002ee080181f8990000801af60002a45971c003c0819189000e14815c08010930262f4800c0743b4000405c1cc00d2022ae80110080c85300282882da083cd13000294801e0801951004b7880c60800b3f1263cc8020120494004e08030b9009ca08018bc41f00064080021d4575d8808c10a2900024080243d04a668802a,
  0x80a7b1000790802e0308c400240809283000474867411be3401202bca14001c0800acf1892948024080245f0c5de4801a08001157ef5908028169a40004808513cd000030807a05cd34001801b0a400460800d0f0ca500803c080067f00ea4880360800fa1025fa4804808001670208bc80680d2bfc00400800185030f3c80440800f59051464809402c2d4003e6cd310008e080011b9aa3f4803c080819b01032c8008080166f013024801c080033d2fbbe4804804fac4009e01f35800a00800a7500637882cc221090003c08088fd00036881e408021d714b2f082de81244400d2080c0130003b08060086296900007080220801885003fe480120800e5900b388804e080d37b0006fc8036080006703b1c08012080166d1092e4808665def00036080159103b3ec800c08005954cf6e480580bff94002a080011942ca98803caa5f50000c0801df9001c688074142cf000ca08023dd01719c8002,
  0x800bfb066088802a0f413c005408011a511916480a808032d108635c82040800ae7001a0c81e4080408703f18c803008b17eb00003c804a01b608003a1670f4002a18000133e27d0814008016f70012108352027fe4000608026d5004ce080140802479033248801205dc4c003407aae4000e9fc8300058314a600030367e000176073c54002e086708d0000788050080741b00b2e8819e92f17c007e033860001c080ef710058f8809c1240b0004a0808f15004a5c81e404764c004208001f7068f70801a1b12d40418080258109ca748042080004f08000ad080f89002a0800ac125f92c802c115ab40018601484000a1529e8001408006530055d080280801d69001440802008000430800083738701007299b92c0018080856d002fa4809c01d66c003608004b1021068807208002cf0cab14800c2e7d1c00040800527c5c5d480ea241e30003001a3100080,
  0x80153701edb4803c08008330051dc8046080020b0b2b90800606bb8c002c0829c9f000bb48196080040703fd20831203b0c40018604c7400125b8708004808010a301b108808c347d40002807c2f000c2080241700533c81a40808baf00021482220802a830d30a080d01538400080080d7830008c0806c198058000a0804dd7000aa4802015dd6c000a08025f700078080440800449008fc8800606b39c0010087913300003c800ed24490002203e9dc0024705e4c003808004d534a0bc81a2074a30044c0800fbb0036b8802470a9f0001c0820c11000be880300800061065b08807a0511f400ac1dec2c001a08011ef011008800a08009c702d12c801e08002ab502c3880200b664af00000882aa080cd8100660c804aa3a900007e08066c50023248010a7b0d400860801c8d00d62880a0080317f062628801a080281309bfb480e808026cb031b9c800608006d9044b088050,
  0x19c0f8000c02dab00026080490300332c8028084dca500003c8018080064d4a84dc801801abec003e403af8008e0366fc001ecc78000122037c0400e808f6e4d00002480f60800871014a00826a0801367008604815803c5e400300807591000514810e080194909380081c6084225300006c8096022068000e0d5e14001e0800425014890805acbccfc005e08001af00948080266521ec006408001eb0ed954815ebb61b0007c0800823004de8800e080a603000ae480224f5eb80002080467f0014d48042080121d02b7f0806408012b90471a8817c3e53f000341a0178003c0801e9500e0d0807e0800059080065b02d48d020a08008bf00366082b41d0b48000a2978ac002016eab40072080588d003c80802a293d1c00280803cb500972c8026080078b30199080160800f47039fe4805014134c003a08cbc0b000090802c205c28002a0d7da40018,
  0x80366d000fb080301010500048080044f004ea080224f6f74003ed35fe00064081e39b000078801e0829a070000b4800e0803215001000802e08006b9061a1c800208021e9124a60805208014b70132fc800e124de00034080011900f16882000812b570005088118080e995001ed8814c08009d9056b70833008061b500811080ea088155300002c828e0844053000220800a0807e410033fc801a01e9c800220802bbd0017648018080760f00e67c80663f00180008080008b080010f3018c9003a08008215f867480089e407c000a080079d00ec7080540800db74f8c7880309cb23800148705000016080812f005484801208027c1000e1080200205f0012a1c18bc00aa080015b28976882ca08028bd0d5d9c860c082548d0007ac804608161450007b0801a084f3400a632d330006e070a9c00360807dfb010058800c08015d7001a90800a48e25c000c08019ed14075480424cdd000006080042d51f8348006,
  0x8028510c61e080480803af3000690801e084e85100003c800c08158ed000ad48002117e6800463e00c400360800c91342c00807e08000530741848042253c80006c799968002a2e944c003c080006b080008310101d002aa4956800320804db300fb0c806413145400781159d406a4d347d4000c60121c007608002f51c06e080269395cc00280800209321054803009ad95500000c803e0a9fd800b408001af0977c0800c0d7458002810e978005c17d620001008001b117ac00804a44c1c4003008010250995a4801208001bb052cd8808216bc3c01020801fe1004260810412e588002e080092f256314800e08047bf00b8a0802e086e2690000848042080000d080024b4a7181008c021b380096080148d004f9c81ba08028f7057c7883903976f8007408001670a42408018080261501c8708040130170003cc2dac801400801db3035698800c080025f05e1008018,
  0x807e9d00aaac80863de5b000b20800d2b15660c802c03ab8c00b20800f5b017af0802a080043f05d9b4801a025e6800785e017800d2080e4a90006f480b208004450074d080b40808fad000228833808030a3003008819c060d2000cc023c28000208152f300017c803071a9dc007e080395b00a928800609ce20f000014802a31b9e8004601ae44009e055dc0005e0800a6f01440c8042080038b5c2380803608010e7034f7480f808003b302c8cc800c22cd2c005a26265800400800529030c18805a074db4003e08004490364e88264080b7d30001a081b6080006508003770e333d0336078c680006084281700039480040801c4501761c801a08002a510894080b80800ad9002250800c0802543001458805a08004493b6d54804a08084a900335080105ed1300030110f100030080003bb062b080084ecb00005248d1f4002a080022308002510297d90098080032b0073b8803c125c600040,
  0xa12fcb00000885a6109904000404e27c001408003a1032bfc81f61f0110001804c9e000060800c250be14c805001edf40028080183719257c806822cc6400040823bcd0001748012080a06100034880440354a0004004a760002408008717caf5880685e704800420584fc00040800c2f00150c803c0687e400080800617087e9c809a08000172f4d8080720c1cd400360800a390175b0805c08ab8cf00006881a23119ac007e4aaaf8028a080e431001544832e0808119000288821e080028d05726c801239d948001c616c50005008000530a28f0802201f23c00960806e950181208074afe9e80016144e7c00483d043400325fab98000602bbec00b208005b39f6138802408006a1005d6080c2029da4000a88a418000208002a10085ac803a0800223007d108006080085d1ffe248006084ca71000078804e,
]

theorem S0 : RSFrame.seg 52065472000000 52065472997312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104511451010514555404554004554504515555450551444514514114114440514440114510115514114104515540515411110454540514410104551555414515104554445454555555551555555411554515455555445555555555555514451511555555555555554555555554555554455555555555555555555555455455555555455555555455555551555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065471991808 0x0 D0 7545 = true := by decide +kernel

theorem F : RSFrame.finOK 52065472000000 52065473000000 52065472997312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104511451010514555404554004554504515555450551444514514114114440514440114510115514114104515540515411110454540514410104551555414515104554445454555555551555555411554515455555445555555555555514451511555555555555554555555554555554455555555555555555555555455455555555455555555455555551555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065472 * 1000000 ≤ n → n < 52065473 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065472000000 52065471991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065472 <= b) (hhi : b < 52065473) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065472 52065473 RSData.cov b hb hlo hhi
