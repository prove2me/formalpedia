-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065444
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:25.964598+00:00
-- url     : https://prove2.me/submissions/f4856e98-99d3-4915-b21b-58e2af21a46b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065444. Every even n in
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
  0x80017b01e7b480045ea19c001a08a178002808005a7099d988060080e5930017e88008081eb6b000278800c081746b0000a0804e5c179c00f6084f15d00005880460801fbb01983c801809efe3f00000c800c0800139a57a94803e0346a80016080044f2b341c820c08003d100b72c812408005278e9c5c85701113fc00ba08002810a5d38803e0800f29004f9c803c0800025080002f18a13d000a0800e7101de2080080801b7f0fa2b0807208fe9c0016080122317c88080061fcf5c000e0800dff42a7c880b2b8c2cc006208000d320f5d08004048c78004a080188f092c548040472f14001a0c982000060805bf100379c80360801df5001498800c035750001e025bd400180803991009554801e8f12d800720801ae3014a1c80245c827c001212d498004c145440000e0809b2f003d64804e080018d080020900ca59001c08008410035d080380806f1f00bde0806c080067f25b118803c082c89f000070960c,
  0x80387d0031fc802809303f700000c800c5cdc6c002004862c0534082b0550001fc804608007cd561e58804e0804783000c54802406c3fc001e08099e5000d3880840800b1553dae0802a08005b300978c8012080025900bce88002081675d0004e4806a01af10000208019ed01479480540801c3d0203ec802e0be75800f85bc74800520802cff000ce4803c0800bf50537b4804a080152b0b8e5880544f7200002a08027af004eac801c07c0bc003e06f928001c0802c1700b340802008114710002808034080045d375018806208004fd27040c810e0800bb74b7b9880520800a8b635364800c16895401f8083243700011485066539800082118efc008c0a8bb400100800d2d0c0b3480180ab54c003008002810ad2bc80020805fe3000490804c080049d0048a880620800b47012d9c806608030a300138880a801da58000a36ec4c000208017bf001ea0809a3b6b8c004211a468004a,
  0x4eea00014269a28000c08000b307bf20808448e878006c08001614c478080e808007bb0067b08006465da400381540cc032a058d6001da3470a4001608001cf08610080120801f7500a11c806001fe9c00f608056ff010ef080a402ad8800d2229cfc00f00805b9700194c80be0321780008725398003c0800047048460802e4d5fec001e105b28001e0e535c009608bf200068081d429001510802402a8f8000408003010132c08042080026b01c5cc802c080105100517480460800dd32dc3188024915990007223964c025e08005158ea01080d40800cc74436f881c00a7028005c06f9500070062df0006ed8f74c005a11e0a0004623de04007a0808b0d0008608120080539f0066e0835a0bc8f4001601d40000061f70c4002028380400460930a80036080047f0036fc802c,
  0x800c770026f4804e7372f800242ff790005c08002b3029108802a0800e59000ff48064080371b0069fc809e0800fb51145e081120748a4003c45ed3c010e0800dab14e9f8821c081c4db00015081be0800bdd007b348028080952d004fec805c01dcbc00d008cba4000808003b3017f74804ca51704001a02cfb0015c6134a80180038eb8004803e618001c0801a7b000db0801a254954000a080d7ad003fa880840812a5b0010e08068081c5001aa16c04c00722db198000608002bd0268f4801c08029ab010164807e0822409000408804e080058f05c304805a095ec8001208007510501cc814a0800d0100285081b209dedc02080803c7100365480780441fc004e08017d50192f0810e093da4013408018550c0454806c080796700502c8022022d100006142adc001a08023e300ec50806a37844400f8080101f000e54800c080136901c304803a,
  0x80e42b0023ec80065b0c6000900266c0002408013ff00765880ee0531e406560950f001e4080475d00031880180874b15000198804208007bb002dfc802c0803df3000de480ac08263b1001074806004419c00081510c400040800be11a3874800c08076f100cf54801202a1b000740803121000698800c0800b29618d708018080356f02a3808010079fe000440802c0900d38880060a09f400060801039004c4080760800469065fac805025022c00a008004fd0070d48014ce2fcc010e027890055014f5b001d03d39900046191f640044080056501b65c806c0802c570057d48070080017b0787bc8014055744002a08018fd006418802a08016cf02429c800a08001a500c840801e08006a108c2ec803208b7d5100002080224cd19c002c0800101022624806608063f5000ba8801808075bb003d58802e08009851dcc1c805a1558c8001e080148d0013d480b078ec2c0004,
  0x80b4dd007734802a080001d3f24d8802a0a4305500000c801e08004eb010ff88014080015d0800251046e210030080094900f640805408019990022288024065590001c227e68001a080207700638c806a080c9d9000ff0800c080085303e6b8800208024fb000c4c807e0800d2b007828808415d5d0000a0807bfd00126c806c0512ac009e08000431c7678c07008036e3006f18804e080062b006e94801e080091d008e50800ebc3f8c003c542d9402d00bde5630000048552100c2800c4081ce7f0000f080c82319a000340808a85002b688002080020b00a114801c080013d01308c804208027c1002178801e08074b7006b34801a0801a0510d36880047584000006045354004a08001a5461260802208046d500e0f48008080028d011abc801c02c27400ba7bd7a00030159900003c08001af044c8880060800071136d4c804a0a1478f00000880420806ac9003eb480160803463003e58801810a0880006144e340008,
  0x802f7505a6b4829c02c7d4006c0d474c00040897247000024804208104210012c080660802353005c4c8002d956d0000608f26b3000014801e0800c610017488094169980001a080240b035a8c801cd7d144000206a2d0000a080da050057cc80420801efd1305d880e4080f305000db08020080db3b00023083ae083543b00007483cc086a81d000044800a04d62800180800fb3008448800c080022d08dea08036025d34001e0801cc900ab488096085876b0000848032083b3c90002788114080027701324080ac080098501b948803ea150e4012a0800abd931c38800612b634001449a66c005a023db0000c521db80046082a68b0007bc80200800e210032d480160d22a0000e0afa2c00460800bcb001c3880360804c7302150480240801e4d01742480fc196d4c003e08002e3008d10801c08033410035e8849a10e03403e20806d250031e0803e080025900fa9c80120800aa9027400806a,
  0x8006f11531ec81d69e106801a809ec58005a081374d000174800808002650e30e4805408167ad000754800608001990ba6d0809a12507c000e0803c710062608018082a119000830815009cf100384082556b000ae880de0c2114004603660000500800065080007133b261001e0b05f4001648202800022c0d6400040805c870011dc801a67cd180004320a30002a08001a502c40c8084058704001208000891ef0f081860801ad502fc4c81266cc828002430fb1001022f172c017c08012df0c2224815a0c2b20005608000a3080014b2f939d0072080011902695080040800aab0023e88036da969400022a39e800360235f40048095ec27000014810c082fccf0000e4814a0800dcd008f10801828fe0001880abe300042080183b0017d48030080085f00485c80a0033f84009c01c68c00c8020c8c009402dfe40044080477d016e7c807c,
  0x145e3c001a0801e13000998802e4e21cc03d4080011501525c80360450080022095fce900000c80205e720c001208008590526a0802a080044505b16c800c16ff3400ba081a4000de080363100060480b2080115f003f60805409aeb050000188042089981700006c80321346900036576d6c00107a5344003e65e988007808015b504a2b88036082725700046480608694bc002a064b380024883d90001014ab10004208072ef0015cc812e07e350000a96b67c00604fdab4001a09ca28003a63959400c00800e2100e94c801a0c0ee000c60499dc001004ffbc051029d63c003201cf70002a081ee530010fc800a059748000c0819b7d000b10804a037f0c00e80801a8900558c800824ff7400180ccddc00108f42f4000208003c712b2b8805408363f1000680801c08004b10169c88132,
  0xa0e780006080035f4bd3a480120803e23001968807408001df068f90802e081ba01001284800c0c9a8c0050080f9c00300800233016954800c08e93c500002c8070082de030004d4802c1a333c001608064ab001680802c080079f09b45880220820b97000504805432fa2400140fe98c006477c4fc008a4c3038000203fb44006c080024b038af4803c1226cc00340a85dc005034c2340060085658d0000d481121c43e8069c08008bd008f40801202dc0c0060341eec000e08001eb0083c080480e36b0001c0830065000738802008099310001a8801e08340690001ac802202bcf80038030a580060080eef1000a28801208060f500269c800c0802c9300067c803c078064001e084d2eb0002f88076056a0c005444fb4400060936c81000018802a08004a9157fd480260233f8008208002bd044a24800203467000ae0e29f40004,
  0x9abd8000020803dab03a99480402bd994003c124704000e0390c800a20a1d889000014804608000b502a55880021a8ebc00060800fef055738802808004270051788020073d980036080e2f300337480f608229550000a0806683b5f4017a022420039008002c50915408150057ca00204022408001c0382e0004e08040b700099c801496a604004e0800c0782e080801e081714f0010dc809a08004a903609080240800a63003d98802a0801639000fb48036036c480030080017b1483c880420801e0100087c806e0924380034080098f080ca080120b6a3c00180827a550000fc80429bd4980018385008003e0800b89095a5c8054b789bc002a08041cb000aa080300801945000b00803408013eb39b778806c3741c0001401c8c8002e18dd7c00180800ab501292480200800a1307c6648036080abc5000520803a10803c06c806752c006a,
  0x8a5655000058805a108784001e08003d7007f2880240801efd002ea0802208000e56e916c80240800ae505f364804a2c35c0001c08002930e72e88026242234005a08094e700c71880400800133018d38818c081ab4b000450828e0d722c0012080067f0064508020080cad900241080c054ab700010080047f005190814a05f58c019e08000b3028f8082480800c2f004730806a03888c003808023f901ec94806c080143b0014bc8084080220304a434802a03d558001c08003c734ddc08002080002b12448c8052080086903a008801a02f1d400540821be10003c48022080038b15de18800c080ece90041a08084080268100865880200806e8100300880c6080064700e0b484300805381000dec81f20802d8900f0d881020800257011454806608010871cd08880a808002a51e2418804e5ec83c000606c78000140e78c80036080037707334c803418bd8400261de238002e0801c450179f480060809aeb00f0f080a8,
  0xaeb56400ee080035907cc80804a1da4e4002808006fd0ea7448032432e18002808001f3139488803809cc3ff000008801669df5c006e133d5000040801c3d0a15388044335da0000c0800c0b3a84e8801208263030000f480420809a61007f608082130e9c0020031b8c00a202192800de080187d1bc514852c0be98c007a0800049080013d0834510036080071f03a8ac80101011fc006e08001fd1a0518807c080041b00f27080080805c39001ba080f008052b10079c08084080165500ad38802808bea8000808025ab00ea08802a2185c4009c01ae3c004606c0c0005c09a598001c0808eaf001d108012081dba30016748020024e14002208009f701027880ea0802d1d004e54802a080026b039300c13e04a19c018208225eb00068080460800d3d006f24828e08001910e8218810a3ea08c02da08008f502127080300aa2b00008764c60003403af080050,
  0x1f26000540800f29006be8805670133c006a1b2bc800180a02d8011408004cf1bc060803c080670300025880120670a4000c036e3400500510a4001e4bedd0001e08e2241000014802a19a9c0005a0813753000cdc805808008591cd1e4808a0800fd102a948802a52c77c00208c5ef4003c5d16ac0028081cb490009548044167a74000c080018508001a507ff9d0046080195100594080300800133015ae0802a08023ad09acec80120803577000528803e3a48f4004e0fca3000c00800dd3001d3080ac080006b1d377880800804c6701283883e80847903000408805608771fd0000ac83ea080fa3f000118800a0802b3101f02c804e0825c4b000468805c08017f5002e40803a0800cbb035184802c15ffac0052050790000e0801ea10017bc807006183c002a44fd00000608089db013c5c80860228c8004c080004f0b0910801a080392900802c8018080031d0d90fc8048,
  0x80392f02e208804215dd740060c7ee0c0024080036d080a348036380000208000c595ac1b401c08050710147488024080580f02fb8080021adbb4004008001370aa9ac807e08021fb03b1008014a3f228001602210400260801df5001220801c0800a819e08f880662e9c4400020813d0b0000b8801008019a31daa68805008011ef0102c88046083efef0002f480362731e0008404b31800f8080597b0191d8807606633c000e0801a4d151d208004080532301459880380f2de804b0282778001808001d3015db8810017e45800360818ceb00273c800c08001f308002ab009d4500de0801241008bc8801e33fb04007a0805dd7001238803a0801aff044e2c803008005fb0b98d4804408609b500014c80de2134f0007c080002509e328800e0a108c002ea46ca00086725ef400e2099270002608007d30187dc80760800c5f0534a8806e08008c30031c480ca080004f08000ad2b1329020008006cd00b5588424,
  0x80468101611c80081ba41400160800905026d78800e0800c6110f534802a02262800220800511018a8c803c08028d5007b5480140800abd0014cc80ba20e36000160905ac00122f6f70012204b17c0102080024b0131688016087dd40054080017f080025101a64d045e08001a50f4b08831c0802501032040804208005d5018444801a0801ca50358b8800c1844b000240801645023d388006080d991000824810008007d300300c800e0800059080009d03830100944bfbe8003c080b215000360802a0800aa9002334801a0800709b231a8803a25e54c000e080069d009928800a08005b31adc84800c0801d1b02369480142f70940036b8d1280070083dbf100061880120802c410008c4807405e3fc00b804b8f400481b3e4c0530083e78500004480240800265008f6c836401e594003c054a4400560c3718009c08000e508004250123d100220f564c000c08041ab000564800e14e9580030,
  0xe9b0000ac080023300f048801808000a3080035b01f189003c0820491000300804a028dbc0028080025f01b1a4802a080dc930004c8808a0804be500036c80500649fc00240800ed5001394800a0412680086080063d03605c80060d12a0003c08014e7044ba880102c362800c80801567226df88580083c78d0001f881b0080045505e18880f008001af2615e88042080397900f2948002315df00066080969d0014a4800408e32c005008001f300799c80280320f40006080008908000bf0f9d21001a03ae1c00f013cd24007603d7a000140805d130007d88028080f9b900211880b4035d00004808004a378ab9080262850c400840801e1300733c80640802b330078b48102890cd0014608003b90121fc819e1ec278056e09b2ec003c0807eeb000c548014080071f456ed480420800527013ec8805e842fac0032080048b026d38804c593d3000120964a4005a080141b02f808802a,
  0x8004b1002f30819e080c17b00127c803c08003ad6ae3bc80420804369010bf880360801949003cf480585acd74003c08002510d0a1c8008080132d05e4d4801c08000f1080011b01e205008c325ccc00f0287c3c01ea433290002a053b74001804c97400d20808465000678803607b3fc02fa083ae4d00025881740825bdd000120809c3c8628003e16655c00e803c44400200804e53009464802e080044506f540803208001e73bd8b4802a0800d8b0045c880341ba0200006063d4400200d420c001236ecf0000408055a900e508801408007e1002c00802409c56800e45c893000cc03d1380190081d50f000c18834e0b4da4000202c5d8005408031c7004bb08012711ba40070081d86f00014480260809887000620803c032878004c08010f100a1d0812296d81c001608000473b8620803008075d10183c0803c8f9cb8002008002b3069c088084,
  0x801aa70056dc8066080004f080009506a15904bc08090c500108080ba077f34002a080006508001b10f92b90054588ed000140809301004d48802408005e70159a080045a9798002c0800199d7f54080360301940042093310000c080016f3013a880540802429042ad0805a89e0ac00880800577003624802c080028d020fd480180816da10002748048080d25900094c809608108800cc080107b0038b0837e080503f00bb9c806a0bb3e0003008194db0009c0800834b610000a89c31c0026080b107000250800c0800d8123f618802a16384402ce08043cf002c8880da080228500e42c8010080b5790015fc8056080015d08003cb033a19005208000e5535e3c80600800eed008a548056023c7800100800a490cfdc8806e0827d390006048030080062f00391480843d223c0064080016f01bc9c803037ceb4000c080010d068cf480300800c111368e4807a08458d100014080280800ceb013fb080780f4380003e5e64b4026a,
  0x801f490210c0801e0801a3f00d5fc803040bd7400025f60e000460801a050c4284803c080e6ef00012c8002080364d007528802a5e1c9c007c0803a310005348002080664101448880dc08004930daf708020067df0000c084758004c080002918d9e0806c0801073159fd880f20816949000f14804008fa3c002c08010850065b4802a04b758004009ac08007201aa2400cc08065b900acd4806c080051bd5eae480a4045b9c036c08005a70551a4812612779800cc0808eeb0030e08016086c81b00003c802a08002c5080035901d521002431a0e8005cac62a000040806d0f0014e8800e125ddc002888c554007408111e500382480900d92a4005e080037302f688810a08069c100041c816c292a4c006c06750c00500801271007c4c80763af4b8000e0823e57000d9c800a070428004284b01c0006154ba8001a53d0a40028d1eb2400a8,
  0x1c077c0072095380f000018801a3a39ac0066081076900057880184b7a38005808023ef10e558800204ba940064122a6c003046482c006c01b8640014083e4010000dc80121399d8004608003f5014454803c0807c81000b34802a08001014b4470806e0801c4f000eec800c080bc3b006454806605a4f00024090da8003604de84023e2ffc40001a4d01c404e016de04001e26c2f0011a08022f7005e7c802e07e90000320db9ac002a0805e13004be880100800ae70159188024080c4b70044a08068110390000a0967ce300000c803c0834f13000114802c0805c4700d39c800608041ab04dde0803c080426100f5a8805e181644000608356d10000608050adef40007008016f70a86608012645e94001a080d837001d1880187ccfe80006062a740012081e5cf000088814a0803d0d000a9c811894aae400060800b5701f398800c,
  0x1b3694002a080047f014860802201ff74003e08016db00352082b0022d40000c315fd8006c11f01000320800511026ac480220ed7f8008408040eb000ae080443f73580318038c3802941e7ac0000408101590007988072395ab4003849148c000c08000f10243c480040681cc007e080023306b6e8800803a80800540af31000a616ebf400141ee23c001005a444000608029d5006810800267b9bc003a037c08006658710c0008080c5ef0006048048053e9c006408000a30a137c80240800aed00450c806063174c008001c6cc00580801fb50986ac804a1104580006074be400b486f114003aaf44f0000698337c00f802b0f400b4102e2c049008b3b3d0000b4802a08a695d000018805a0800a49049eb4800208004a9042b008028093ed1900003080a81774200222,
  0x695dc002ca7daac00229d6488005a0800241012ef4802c0808353001b4c8012c8fa28001c080293f006d50802c082b1bd0006888010080004f994338801e0429e4006e20dee005ac08035c300bc48809008025e101653880040808ddf012ba0805a1d9f9400065053e0000eb52f0400400800ae545cef4800608042f10017b880b6a44304002a0815bbd00329880100800959010ed880780463380014042ec0009a0802309000f2480aa08011d712834881183e4c18006c0813c7b0000f080660803929000414802ad32e10008a08010a51adc24800808001f3049714801e0800617754bd08048100001f78cce0800ac41304032008c0fc0034080007108001391af2ed014a08006230cd65082cc0802fe700075880180f30680004081f3fd000300806e077abc000663bd08000601c69c000a187ba800a809610d10000188014041a8000dc9d5168004a,
  0x800265068ebc80481f50cc01740c36e401e809516eb000014800408002e70093fc800e080149902ede0800608028030013048006090fa9300002880282b0ae800c80823a89000118812a0808f53009b1c817608d96e5000038846c1cbed000120810be5002dcc80120d1bc8007804d5080020277328001c5731e000080800305014150801e4683940010c59844002c3a684c007c080290304b81c80440807703013dbc81360800c9531d2b08002081612300199480be08005cf00c4b08044085161d0001b8808e1bcda400380800d01142ba4800685bef001f808009a302432080c40cf49802c40800119855510828a080d177003b0c800a38dd98003808000b301503880060805fcf006ac4802208018df1a7d38800c080064700a230803c080db670031388014082729900041080a808e8e0005201ee4c013a10d8d800040fea00000e0e9434000a0806d3f000ab0804e,
  0x8060f50224c480500800e590bd134801c02cafc001e08058b5000678804e3cc6fc002a075138000208a2be700002c80100491c400720800e1d2b66808054080358017c08004cd009320817408010af06740881da184de401f2080302301ec208174080173312c5f880366227fc0088c9969c000e08008dd001c60800c080079d004c1880161eadf4004808009f710404c806e66c3b0002208003f100e3c48054087e083000024806c08000f1080026902c9ad002a080277f0835f8801280334c00722038b0000e08002ef01711480e81c1d6c003e08004fd0c0848801608004bd004dc480360801d3f01cdd0800c5c0b9800c01363680174029190026c080c15b00062880f408001b708547081d00801fff117230800c08022a30016d8804601e534000608002f92aeb80801808000495e81b08032db37cc0024080030106e80c8012082aa07000880801e0655e400820801115001bc0805a,
  0x801bd901b2b880422ea2d4005008000e5010ff480045e2a5c002c080266504990c8018087f51f00004c8012081eef9000370808a06493c0096080043f14e190806a14b614013a080061103e7c8805401b3e00066080214f02099c803002db7400b2081dd8b0002d080180800ac10114608008084c3e1000110809408001a543ca88803008008a500c1f88168084408038008086d700a478801208144670005bc801c08007db161cdc806e671b000016084347b0001bc8066211158001e0825240008080030100af6c801e0800a970a2880802808053ef0037b081281e752000ae0a46ec01b60bb46800ea022f540004b44fd40024055d4c002408052610186b4800c1e2a0c00d808183250022d4804a0837def0003b08318080100300e6208004800d78012608018f500197480e6085ff9500010080ee04077c0026084798d0001a88024080340105c2d080220266ac0060,
  0x4f70c4002a08000e3013ce0804808000a702cd9080840c6c480092080cb5900139c819e0dfbc8004e11a14c0010080020900732c80140804465000cec80be0261a8003808001b1011e58802e0803899000f3c805a01d62800c6028194013a3774080094032fa00036083857b000264803c037c2c000657ff30000808000351acea0800608049e100467c800a0d2cc000180803a7901fcb0804808136bd0034808102c38dfc030c833b74018608001d351bf2880180800a7567edf88174080096b10ca4080060833ba500021c80540973a4001e08aefbb00003080380800047080009d03d721003c3f2668002a0297bc002447a9ac002a15402800123979040006a7fcc8009604a08c0024080063d0580ac80e408001f3080039702d545000608003a11e1000806c030f28000c240610000a0809fb300426c8086763210009c080078b0029f88028,
  0x802abb0011ec80100800b1b00a26c80620843105000038800608317a5000124800a2774e8000e0800f4d005c74803605c18000107948e00024137fe8000621e7240062084625f0000b8803c08016752f02f08028080040f05298080fc2975e80180050b98002c080155f001b108054080775d00029880120803f7d01f48c804654193800c20805c2f00032c803c0802467001a0c8108052a9c002809267c00140294a40016080010f03586880b60800aab23e05483120804ed7000418800c028780000a04cf2c00260553a000160804c5700468c806880e63c01da080445301cf1080221eb4540048b8ef6c00060801ad70f2fd080180801ec70007e0801e080025101941c80120a1d000024080079f00829880e6048bb402ca080138104d548804613bda400a8080c1e70003fc803008d34cb00006c802408003e5b4f51c803c474c3c0032081a0cf0002188022,
  0x800d876be1f8821c01c570001c083a9b10003a880061b16d40012087baa3000108803e5e155401980801ec50009f48058080010f0c1b9c80b63fe5c0009c070dd803520238140024083982700008480140801e0700383c801e0801b91024ff880280368e8004e080a72d00294c80480800db700912c81b8062c9c004e280d50006a080061110965c803c08038a7007f5c81a0b902dc00780449cc003c0512240088185f4c000e1183f00004080062b08009890024a9009c08535000261e971c0058c8c454005c7665ac01b608e03001bc080043f0a6ac8801008004450169688008026ee8001008016130b2ba880060d221c0054094741900000c80d808005db057864801e080af5d0017e8800c80c3d00078040140006c08010c9003e5880720804bdf004104809c080015d1b10d480800800a6101186c833a03691800a8112d28003e,
  0x208fe0002002eae0003477e2a800b008054490080a883d81be0c8003008001070800287045b7900168fc9f400120800d0f786b58801e0800e59010f2c80960b2890001202aa8c00720800199251ce88024215400005a080144d000e7c8006080285b005ac0802608236a7000ca4801c0803edb00173480860e9c30000603c2e4007c0805b4b0009cc802c088f44300002c800a07e840003601992c00aa092d80008a0eac7c00dc27f18c00c808003fb00724c83ac08003cb00a08c802005c444002808000a7b9affc802a080741b003348808a0819d210003e4802015ac6c000463264c008c08008e12d78c482fe19f45800240bde7000680800abda3c8e0807601acc4001a08004eb727340803c080535d0043288028032ad8000e4cfc04005a0803491039428801c080045d013650806c986808011c0814d530003a08034080149f005c888128,
  0x80fe9b0004a4800808c3d37000014801c0800bdd0087fc801e0805f990007388006080052706aefc8036488c100006080161b0025a4804208016ed003de0800e0800e1d030614807c08001eb098f6481b208047830003c8806095ced801c85713e8001208004fd0037ac807008000530f3dbc806008005d129322c802a092a00001e357da4000c080d9a9000174802408011c300b7fc800c080058f003fcc800c173e44018c080ddcb0031ec805a03af980032080c86b000d3480225538c0000e080a64b00dd3c8024037144001c080477d00060c809202050000b8080259f001110823c0312e800d63ecc6400c80800e4b001e74825008013ed0ddf7c801208059f300da888020072bc8006c0801c81007000808408001c13301a880dc173040003608a31ff00005480264ca728004e10ec1c00960800829099ac0803008001df0b0c60800408000e30800305014179001208abc4008020d874000a,
  0x918700016080ae7100126c80249569dc01102f8b7c00ae0572e001f2080543b01876480ca089fc55000018801a08021af01c19c805808029e9002e44804a080769f001df0800c08007bb0043b8819e1b115401c20801b650d1a688070039918000e0801fb5004b74802e080050b0800823003c01000cb49828003e0b9251b000004806003848c0016245580001e0808641001d34802a03fbd0005a06e22c007e0828d17000b4083b6068d1c00ee080065509d458802a08001b70251ac8104080029530479c80be080033708003730100e1000e0802fdd038d94800408012230901a4800609e7900038080cde5000c80806c080915100d0b880b808004b11c17d883085ac458000401d8e0001e37929c001a0850ef70001d08040abef100002138e9c000a04f638000e6f13e400702de934004a0804c8d01ade882b20800599018adc81aa0ed530010e080dac30057448124,
  0x8092b900035c807808002c500bb948066080009d0800139017ad1001008002f95958908018942060006008023530364e08018100008b4392f0803c08133d90015a8807e080201b0141e4802a0800e2124b238805a0804b070051548018d667f4001808053e90005c480aa048f4000340806c9b000528800e084f4510002fc804e053860001608039010556d480300b127c01140800cf751eebc803c087fe4012201e2900022080009d2ee93c82ee41ddb00098080007f08001a30463a10178080b3f9002fd08008106ea0000c096a50f00002880360800b650548a4801e080263f00caa0801c08004a3022f988048a2de18001a0800e75503b4c800a080084106fdb080aa0847c9b0002bc8084080078d02b4b480dc314ed402e20dd1a8004e6f9eac001a08cd68001c080ae4f0075f0800802ed60005a08294c001c062fc401040802bf900753480e884527400080460c400d224db58000c,
  0x2abec004c0800959001bcc800608000a301e5b88080be30b80006080065502ea24802e08000a7080025f024b4100560edea4001208087cb000e90807e4c74ac001896e2e400b43c5a74019c080010d0173f4812e8d8c7800c6080019101096480d00833a5700036c807408082cf001244805e080f72d005268803c0800011c4f5008092084f5430000ec813e080aa8d000c2080700806a3d006480802c08008bd002a88805408009f701b98080e20800f6b1f6d94803e08042f100424080b40810c3d0015b8808408068ff0002f0810e057914008a3e63e0000a0816cf30004ec806603e64000420806f9b00039c803e086a0eb000140800a080065b00371480121b4368003c831f9000840823b8d000438800c08000a7236190800608083e70009fc80420800dbd0ab8a08074080f60500660880040ba33000243e0238001e080125f06aa7c809e0808fe100b9b0828e08006f1005aec8210080049302dd0c828e19f2b800f6,
  0x801169004794804a0803edb0008d8806a14dd5c000802749c002e0820ab30000d8806e08102ad0006ac8052080108500fd9880026f493c00120808dc5005140801c44a0a8000621f6cc0050023cfc004c2a8e74001e532c08001439d1e000340802303031cc88012042aa4007a0800ad9009b2080fc0800a3d017b488012118d5400520801fff001aa081e69695c400960806a91001158803e08663fd000034810019c11c000608001cf0acaa0825e08005cb00452483f0080315d0391bc802005812401300804f49010b9c80560b53d800840813caf001850801255cf6c001c0a96a4000ecf2fa80060080281300068880040879c7300009080500818c35000d30802809918000380dd2300018162b60000a08064f100522c8002080045d17db38802408088d3000280800c5fa9c800302aa8c800548d1520007c069c78000e,
  0x800a3977969c81fc2690dc0128372b74001808018710009ac801e08003f1011668801610a61c00b48f4bac004a0806157007070807e25fd1400a80800a75441f14822c080044903e3c480781139f4001e28ac4000186e2b9000180809bdd00c2a0805a981c54022e8470b00158080266501d6e08090287480004601e354001a08000ef0154c0802808002dd69d41080740800095080035904ddc900523897cc0024081005100054c803608083cb000450801a080229f0018f4807208020ed03d73880102d57d80020041618001c0802d9d003d8080142e2238003c53a62000de0801a230872bc80ea933170008a080015b00b69c80160800761841bf080360847aa700011482580800757008b8c80380801c8b00719c801c08002511e9a8c800c080064921ac2c800608004cd43cc6880085196e800524cf11c034808012af0047048014080082300418c83d2080c1cd006b78802e,
  0x2f0cf4001a062e4800541bb560014a0800f670021a4801c0cec34000860e194000c294b2c003410ed140080080184d060374800417b5e4000e080f859000160800a080040900a314804a08078d3010118804232165c002203c3f00014080722f012578805208004ff192dd4802408365590000b4801e08001750800649015ea1014c081124f000178800c0e5e100012051eec00281419e403620807f6d001df880221598f406721a961000260800c31477e44800a08007270f843080260803a6d017f44805a4700300004080685d00442880240cf0600092080351700211480040800b997cc6d4802408022630051b4804a03f338004c088fce30000c080140fcbc80004367e30003808001c181bc208018080098906af3080340802c810025f8800c0372f0009c0ebd58003ea3d02c005a0841ca10000c8805e19067400140846b6b00022c809c,
  0x80357b05d38c801e0c1540000c0800047bc34c8801201dc9c000a0801e1700fab080aa061edc0004080236300291c807a080181d00df608198ad2990011a0801a17000a3482e2083d87d000068800a0801ead025a4c806019806c00180878edb00009c807e0802b3f000df8803223063c00d208080c9000770801008009ef010a10806c08002e700aab880ba080074b4589348036019e18003803524800220a1114700000c801408103390029ec804c080e2fd00168c80960802e37015c78807213ecfc00801c07b400522f30d0001e08001c9213dd4800c6d839c00861841f000060d436c001032d1ec005441ac540018228aa4000c1c60ec002a09fd20003c080026b22cd58805c2ae6b000760804d9502af84800c08005cb1d007c8030d3cd4c03720814ed5000408827e01a80c01380716b401720801b4f01a8c8802c9ca6000022,
  0x8018d1120534811c0afdbc016e08024d701047880483a1d2800b4081061f0014e080523b2aac007857207c00240800b8d34704c806808001f304153480040800ae581912c801e089f24d00009080d241fde400024ce938000a080052900d6ec80120800b7b0141f0805013b770009a080078d00357c8030080011908002cf04806d00120ae88800540810b5f0017d0801e080052fc2ea94801a0801f9902b5a08010220f800056241f1c0046100001108001bb18ac69001808008cb09d308809e08014bd010afc801008006c53b0c94801a2d6358005408c2a0002a080549d0033f48130080006708001a503360d04981cad5403d429d6dc00ca97ca4000020801f4902c13480300805c87000d54800a08782800200800d8d0c7c788004080002b08003b9156901000c1a4ac80008080085f015e188004970710000205144c004008ed940084bd86ac00125bb2a0014c25f32800c6,
  0x1c9a48035808001af0501a88018b447580138614418011c08103e1005540807008005513fe760800e08068e1001274800608016070b8718801c085e9a500018080ba0863857000054800e080cc4d000310802e058efc0056081604f000208800a03d2fc008c4a540c02460f0bb0023221567c00800801b59000d3c801cc185f4001203f81000980800137370dc0803c080546d0002a881680813705000a7880520801b23011154816401e0bc005a08339850000988028080116f0288188002080009704987c804004fc5c008a01bab000060800e711772c4809208019ab004ac0809a0803bd1000f54804a0803d73008ac8805204b45c006c083b2f3000054801207f1e8002a29775c00560804e17011d388084080151100d3908030215db0027c02b2b8010c08001510ce8208012080058102fc4c80660800e1d0ec9708030083cbad0000f08048149700008402bde80006,
  0x1b97c001e080035b08006650071c14018029b7000420800623024e3c800a19bd38006c080300d088ce08006209754000e022dd8002808000c10ffb28803602856c01c2082089d0001c8810421d51000dc080b3e300bd78805c08002337e8a40800a397adc0306080326b030ba0807e05c58c00380805b490179e480640d0ee400020829165000278800c0801c27001070800a57de3c000608001151de6b08014a141b80064080009d041640800807b310003408002e70ae948800e94e11c001208060730021b8808a0803217003584804808877cf00004c80840801c7300862c80c410000bf02e5cc824c080107301df04804a661a78004e06c2b4004815a78c008aa266380064080011b27132080360827b6f0001ec801408017d50082f480600493f4005801f7f4007a080023b19a39880ae19e3a400780800a6731484c80361d189000166cce4c003e,
  0x42ee40004879b94010a080046300af58808408000bf0343f082c40801273000bf8800a081d10700044480480b3a24000c02ef14000c080004303b37c801a0bfc200082083f2390001a4800e039a4000042e2fd8002480fe50000e220ef4002e0804021002b3881a00800d21001388807cd047c000a40815127000d2881ea0bb7f401d60800c2f003d78801008003e54106588056080070915c2b4800a080048b0f85988036b69a3c00aa0802ccf00e0a880106442680002082634b00020c804e02faf800580809e33002c28801803406800300804efb01df8880e0080575f00b1c885381ba3c8001808016a9001bd8806e08516b900023c805a4bb61800064fa90c0012029228002208007b50023ac8044c5b73c02e21ef9280024080009708002ab031ee1003a021f24000c0439d400380d51c4001c043734008c080329f034cb4800c,
  0x80337f019ea88026140a1400160803ae50003f0801a1dab440028cc374400020805cd7024c988064080001f16f80080d476458800b408115070003108046dc1c940038080050300628c80040801fe7007614801e0800cf133cf30803c08069470011e880380b1363300000880ca08000b30800335043ddd006e08000a308000e501d30900700cbe3800440e083000820848e3f0000b480de180001719ffb08044086da4500002881ea080258100369c802a0a788000c8070c7001546af698008a0800fbb4d2b3c8030080013d080017f075d5d00e6081b8db000088803c397b700022080100f008fdc810a0833443000068801608025b1001a04808a08137c3000f48800c5dbe20007807d55000aa02407c009a080aceb00be68801408018e5001e40807e200e7c00229d2f00002c031108003608052c90002b482940808e8d00128c808a037000010e01b094005847d93c0042224370000e,
  0x8001f3033b80800a08002e700f12c800c0803b890139a4800208013570060b080460197dc00c6080002b2a955880b00517d80088038ef80012080024b278304807801e8dc00420800557003870800e0816f13000284804203df10001621b13c00ea0800ceb005a9080ce080892700114485aa10ad600054080e94b00394880500803ca7002a3880220800c6d002cdc800e082ff57000218802eb3bfa40024797d6c00c6080089f0043688014080ac7f000ca0802e0f2d9c01c4d7af8c000c1d4dc400a204f120000491da78006e080051700a73c80040804c990007a4803e03cbc80046081e83f000eac80aa08be680072275dec003408003373ae42c8008026b0c00405b053c00241a4e3400a202e590009e027dcc0106080002508002330651a902960801949001744819208028c100398882da01bc0c0012080179501494080245cac180018,
  0x158e4c00180800fbb1c0564804e080493d02d050800c08a3b0700005880103ab1f8001ab2f8ac00129416e0003491e8b80044080020b0ad630802e0978cc002a084c4f30003c08018aa5d10001a0806d7b0079cc803c08303e900080c80700394d4000c02037c031408031b101cc7c81561c7d380114080728f001f9080d208000c5080013d03cadd023e08032170014d0803603fa44001808013eb0138b48014346934000a314658001a0800d1f00dfe48004080028d00a0d480a808116b90041648008080246b01307c80160800b23a68330800e080568d000304802408313c300008c8034082f1f100066c80120802afb025bc0805a0855da500012c803c0815cf10006cc8054080058137e69c80e6080f02b0022a0824c0806bff000608815c08011a134b6b0807c08002693a8b8880fe0a9c1c028e0e41c000463248dc00480d3d1c0014272584000a0634c80030080040775a7288044,
  0x812d190000e0801210787c000c08046a902f14c80240804dfb0007b480c03271fc001601d730002019291000060801db3084c74801208000891db040800608015970039f4802402ab0c004608001150de4e0803e08030d7003fdc80280804d4100233480301272e4006c08004cf2c9c948042818bf80072080802301358482360800905004648819e12e23c01ea08020290068288018080003508001eb085429001e625f14002608007b50058c0802a0ab2440006080065b00d22080480800f0d0061308036080061102c78c801c3881ac004408031a9021494801c01cca400320809a0f001028801e8588fc00a20800067080015d026099000408007f71e408080181e5130004a08001fd0f298480066d2a1000043c97380206080305b002314819c3d0d64018650a318002a0823a5b000fcc801801a724000ec72508004e0800251a8820c80ca1d54b801566bc42401d0,
  0x8015cd00224c80ea0803f79058358802208064f7000ffc80060808eb100f198800e075bcc00420813265002b8880c40441600276080063d0025bc806c36a11c0002177848002a08ee87f000034801c08002a500a2e480660803ebd001d40802404798800320801343004784800a173700003e1c573c0094080095501f50c820a0802fdb000ca8801408036d1013ba080820801c81013ca4800e03e200005e7a9ab402180f72ac00125852900048080040908005030039e1007e080577d013b1480820800ffd2747a08026081d8730001fc804c0800e7113e2ac8008214cfc002408139f100197c807e080cfc5000ea8828008028f700655880ae0bbc1400020a25f8003608008ef001984809c184bc4000a3a6bf000146c153800360800dc900c58c80103633b40054080024b07389c81140813801000b048216066f60032a09480c0008080259f0053a480d804a9cc0036,
  0x398140006c02994800520803481006edc805006cfd4001c080387d001a64803c080489b0011dc805453616c00421f8eb8000c024bd000260408d4000a9987f000729f095400de08002ef2cb170816ed1586c019eaeb0e80360080e003006138800c0803c71008340806808001b176efb0803608040b103152c80520d7fa0000c080028d00e11880260804c6101fe64802a0f054800a203986c005408011c50061cc805a080173302ec88802a0801337045e0c801c0802a9700213c80aa071ac8008208000b3080015d0434c501be0800f07005588807c5dab300246040344004a08054370002f0810c080050307b34880a2096352b00002480260800869003a78842c1215b00078083c139000460803008006a100ebc080520800043080004f08d235000c0403d4004e088cb1f0000788002cb20f4001208214a9000140802813ddf0008c0a62e800464fb4740050,
  0x800bfb003644801008011592a5b2c801408670130001ac800cb68ab400842e5404008e2792100014aae6480046082cc8d00045c804e27d200015e02479c008a251b10004e458434040608003fb0213d8808408035b7002580801e0801607000d5c804a3f3530001ca61e38005c1d53c000760d6dac00029a94b00042081c0fd000a6480222b096800740800e8f1f86a08162080098f6f6f4c806c05bffc002a080353b01d390812c119168002808004e13fac9880c294e35c003c0c70c71000004801608005d578672080020807f3d004684802e0801f8503ff0080ec0828223000ab88418029aa802120a77bc00060800f673ae7b88016086897b00003c802a97b4f80066080097105fb5c8072c58878002a080463d007cec801e0800065032898c05a080049300d944802a35df00004208004a903981c801a080a29b0004b8813e08336a900016c80c6,
  0x81cedd00126c8072080011908002bd05ed4100ec08b50800543a8d400058519e10002c1090a80010080102b060e28804408011270013f08010757c50001a1ca9e4025c22dacc010e0aee28008608010c134061c809a08693eb0000d880425ada7c0020afd854001683a258001a0800f952bee5c80220800de500e340805c049b28000608006fb022ed4801204200800545d0d300076199ac4013a08003ad336d9082a60806ac100037480c60c78f800ac08028c1000720802404bfa80006080033b016df4808aaf096800f203340c01900817e33000414801a0806f650002808040080311900ab0080fe65fb5401001592f4002608202750000e880be08019c70008dc801412d99c0028080006124513c801aa28750007032bef0006c08004eb2c0d48801a09f13400a035252400ec0801c8b068c2c807682c9200266,
  0xc74d37000004802e0b8d580276082e19b0000b480f802ba8c03706f59c4003e0800c31269e4080164941cc006225495000725eea9400461f032001ac0846b25000178807e022cb40154159e1c008c0911f5300004c8022a7c118001208000490c6f848018081556f0000e480120802e7f019770800808000e906158080a00c6fc0003208064ab00de94803c08013eb00175c81060613f8009c0804a570038a080320357c4003c31430c004201eec000a05d018000c808017c9005570833a08f37c003213d648000c1376000010286920017cd40ea800ba080a3210031cc80ba080065300640080160801cb7004dac813e0801c9907ba98801808024a1063f188042b4918c003208256ff0008c08004080993b0003a88024528a5000988786c0009608028ed07870c8088082fce10005f480ba0349b000f8080013d080035500ffe102fe,
  0x81664003052a434001608004fd00caf8803e12c5bc0012081f3800180800cfb07be48802208029d50580ec805008001a301aac48082081be2d0009c08038080310900e710800408025cf000828803e06a8c4001e16729000d008003ad00a470801a54a12c04ec080025900cfd480e409f0d40046080b8750028b0807a3cd0940018032aa400d6080094f2e674080ba080006b08003df0c9fb500500802cad001754809008178d50004b4800c78b51c00c6080048b34d1288012ab034c001608006df1a992880060800737018da48042219048001e087f0b1000024804e0835c0300081080240800199052db8804808064090018d880180800047035178801a08002a13303ec801c088e53b00005480560800b5700b23080a808b13890000408070080004308000ad0e472100cc0880e19000138801407e760006a086020b000114809601f3e000300c6540001e04d16c001208226bd0005a0807208088ed0017048014,
  0x80470500504c810473955c0010080701901edd48012da6c8801800248e800f20806a67002e0c80100a260c039204ca8000c40198480008a7f1c800180800dab0012f880480b5df8003c05eaf00042193804002805b6bc0030080b69f006c5480600800557bc994c827208035e702d1188004080041b0035d080560800ffd3773148018080f269001f9480062ab90800760800f4d02139c800e0819a4d000e20801e0800b5d43c69c80160414a800363f3ef4007a38718802981fb888013e770ff4000208002412477d8802201afac007208000ef080016706f841001a04ae3c0088080107b136554831eb748c0013208171bb001e6c80a4080077301df2c801e044e78008a5caf4400660802ba500069880060800b03002234803402e554002a080020900b2508038027a40004008131c500054080620819d8700008c803a0617580002,
  0x8000c50a66f880020801127134e6480822d126000200806ae10134e0802808021b5000b70801e08000c108001250783cd005408011a1034d9480140800581002e84800a08583d900003080a408100fd0001a8804c9a2f30004822ac4000da6c89bc008e0850dd10002d080ea080008908000e50eef7500fe0811593000b6083040800065080009da1e0c90020564f0800280800301071418802a081d4010019d4807e08009230107e880186b3ce8004a080e83100557c80062aedf80042a3cdfc00f40864837000204813aa1dbf801089db5c8006c080051544a7a080a0080017f0857a0803202fb0c000401d9f400540800e4b23be54805608008830197e0801e02a8ec00c408001cf147ef480fc32eb0c00f208001bb05b1008012032ef400120afac80084027ef000e4084d2801a21a45ac00020800529009920800a0806b0f007314802c1e73f400220801d23000f30803e35dcac0040,
  0xaad0bd00000c826c0800287007a0c84960c89d0003207dc2400281c6b9c00120800cf789221880020302bc00342ce59c00cca007c40024080089b016c8c8050080cc4100034c805431498c0010b45f4c006e0358a8000a99674400080acb9400520825d2f000060804aa2f4c4008807d2ec000e1e5560009c08013af2d63c880540519800022080098f01503c808a08005c924934880180801acf00b718804208063430048e4808626b738000a4ed164000e0801b4f0018b88018080004708000670c07a900300272680064bb3aa0003008008e10ca980807408fa29d000038800608006492b1efc803c9d7ccc004e0f5728011e98822401ee14c560009c0777e8022e039f64012c0803c01001d5c814a08004bd3051e080c408056f3004cc88002080031d3d81b4802804d01c001e08002813036a88098060a580058,
  0x8802100016089b80300002480082e7fec002808003fdbcee848020b34d84005a080085300469080240800595005668803608045550016b4801c0882b6700006c805a353610001a0809851002fd4805408065a5000644800a094620000c08016bd003588803008002830deb2880e4058b6000080802e07002fb081b40cbbc80042080008b266664800e03648800d2080038f016f7c80240804f19005e4c81da0801b5500d58883160500c40012085d5802a0023508005008016db04a6988024080017bcd7030800a4f3134001e0803a87003660806e080049301a7d4801c0f7eb40002059ee8003408ef56100006080121ed23c000e080552b003ee0807e080d4e700049c801e22d698005edbb43c011c44bc84005218d350000c080f0ad0001f881700800869008db88018080c49d001e6880820ba7140026080003b080023b0443c900480309b800581703580042,
  0x80395b0068a48078080238f0156748010080022d080033d015c0d0054080e7f10037ec8024d6bbf4001e0805f77000bb88002089e6c00340839e0f000234800e093ef000a26b77cc000a08025bd0216d880ae0805f570055448024080195104c64481620802eb1000ab080a808000d31b6cc080783f465005342b0f0800680800c9d153d88800a11427c002a086d9c90000f0802a24f00c0032687808004e080899b0001f4814228087800300810499000e88800e080aabf0067dc804e0400c0000c08005e7a8d13880180800c914e62d880160546b401760800b8d0321208024082a94d000988806605a3a4002e033150003823a700004c39fbe80020081058f000658806008021130008d8806408004430085e080140801bc5000db880040b74b0002608000c7354a94805808001f31de35c87580802e790142c4800a4c7cd000200825fa5000f50803c080263500b5b880700823080014,
  0x80079f0031f080701c5b100048291d8000a8080062309e43083aa081eff10003bc80ea0a040800280800061080009519ab09006c0749a0005a085acd900003c82d80805e2d000d24801808002f94aca5c8052126c48010a08021dd0039bc801c2032140006121e300032585ba4004e081b0e5000bf080160af8240006080a229000e88802628fd8c00040813c1b0000cc806208000c101cc00806c468a78000a081996300048c848e08030d700623880ee43686c0026028370002a080078b79619c800623cbd0000408039af00397880da080127d023b7c801208113b7001df0844401dc6800300801a6b0017f880100800745164da8803c0b57d0001e42bb8c000608036230191b880140800c5b58f52080040485b800240800ae5007cb0803e2840bc00a208000df013b70803a080421f0194f4801a080043f082ef8802808126710003a8802c08018c10a3f408118080004706efd0803e,
  0x3676c0016748a88001402a80000040803a1f029e08800608000531286948030033e4c0036027ea00012080033b080066500468d00540801a1700251480148e7f8c00942c673c0026080064700af788004bf5a70000602907c002a0800185039090803033a3b000a8080009508001a50f31e1005408323870002b880322f4ba400eeabd5d8002a087132f000114838a0800a1323439082d61e4c8c000e08011633e2e3880b8080259304f57880200aa05b9000008806c0800095d6000080580810b61000e108084091d33700001881560800647049a7c808a7027f8001a0804e370022ac8006080089b02684880221f9cec001a502a50001208038c9002c1480060801433000b20800cb0e3e80034080187f0123608066be2bc4001aab5ea0006c0801181003428802a440584001607d3b8002608be34002a0ac86ab000008800c0800329119030807207e22c001e,
  0x80078d008ca880ac2dcc00015855b0700054080a04f000178806a1d59ec0020080082901336c80180800407007eac80240852f2700008c803c2a01ac015c02381c03eea4d630003808011f500b360812a080207d001314803e0bbd50002208071cb015e94801808069b300392480060801505012e70802499f048003208016c30af154803c9415c4001c08022ed00159c8096a3ea680024046380002674b394002e0917b80002080074f00c9f4801c148704003606e7f000200811e91000290801008010510660308020080330700fcb080d801fd200082038634000e267c4000be080011900f51c80144ff774004608000952d81f080120802a01014f64802a0a20780012080619d00120c809e60c5c8066005fca8032406be10000a0800095026544c00e08000ad08000b3059081002a081092b0047a4801e71c0f0003a1897a40014,
  0x80169f026414801e080071316ea60804602b9a400f281899003cc01d4080016080b263004bfc801896e814000e1b8f600028080025700b01080b0080015b00ec50802204ffbc006004fbe4003831fc9400126a8a280060080069d05f8188006080262906236c803c082e3fd0000c48054a09b7c005a08003135a41a8800a06e184000c960f3c00ae0365d000260803d9d000fec80340803d2d0004bc836608022db0042f082880801e070bf2e08354080b417000d68804401d1100034080059f0b6c28800e0c8614006408005a7bb7afc80cc21093c004408001cd080024b01c4e50018462d9c00420805db901c61080300805125014570800c0800bcb001928803607e38c00040807ba900234c804a0fdb70002849254000d8080393d002070800e0802cff000ddc803a06bd00006e0389b40004080d58b000c24801a0764080030045e180018,
  0x81f55500153c819a077428016205c9e4029408004ff02b33c80ae1ae970003c0bf5e801060806fe30006fc814ab960280006083bff900030c804a0aa0e9900000880100803f3b0061f8802608000e90120dc800c0262b4003a0f25200014d6feb8002e08072fd00327c806c4d0a84001208002230a91a0804e06e9040006041da8000e021e8400f4751bb40062080170f057ad08154080039708e0f880cc0800af12500508014537968000a122f0401500801ae300b1e480de080349d000498835ac35dfc000c0824d550001bc8008080f7e70039948018091217700004c8040080015b058a7c80740801cb5028d3c806008056f30011bc8054085a7bb00003480240be03c001208003d159f750800a08a24390000248042080bedb00013880328a1a0c01ea080d4e300054081c2080021d0621e480da080122b3b7c68802a0805a950010248018c1f1a40088053ff4002c,
  0x1e5a540084081fad500033c837a08000530349c0801853e8b000460313740042080011908001330a548100080b5c10006408315f7000108808a0d668c00500f5b5400ac04575c001a20bd98005a08008230aec948006a1076800100801a9301303880c875ae6800162d138c004e082147f0000f0801e0f7fbc003e66a318009c08003df005240811408005f33c84b8806c07d0c00276080118138466481840ece8c033c08013c307e21c804243845000360a023c0014113eac0034080004708003770aed4500360801835000d08803c0821cd1000510809608007610ea30c80723949e000060808dd90023048036ae8718002c01d270000c4e14c8000a027c3c00360863b8001e46311c00060688b0001a043f6c002a0b0f69b000008806a0591240098090bb5d000014801e0803dc10016a88054080039708744080fa,
  0x1d4864018c08006d90903b483d80801ddb0045fc81e2894a7000109cad10003c0a4358000e081e8d50000bc80241a83e400780808c7b006554801e0801f970032c8800408008a500aec080a8080aa95009750801202b5fc00120253f801400560a8006a0a6cce100000c8012896af00062080002986f4d48028080f6dd002724803c060c0c004402068c00420808021000aa880e408d668d00007082b80801c3d00b420814a2e74340204100006b9c763c80420e254000480804c01001f10801c026598008408002bd00cc308012080085d00378c8032367478003408038330088808060048fc00006080dfb50063cc8030080ab0b000b64802608002c5005b18805e01f25400263800002080003d9a0c6140160800925033984801a1cc1e0009a0215c4001408027530015ac801c0806cc70006248012080721701105880c80345f802142f0a9001f205f1540048,
  0x2fc574043a082d5290001a880dc08003d72594408228080038b029df080e40802527004fc8801203dc5c002a0801a3f001dd0808404ba08000e0817ff900052c80640557f4002a25c2900026073bac006649b8a800366efb3c00c402027400aa08003cb0073f0801c01ac88000e082e34002e0800f7f070920803e2e95dc0022080623b011d608050081f9e5000080802802c5500104874d4801cc080037108f1f081860853d0d000054830201e6800126783b8c01440800259080049d00d36500480802e6f001dbc804c02da8c005008002a135ed148034086cdf70000cc802008271f300010c808203a39800380b99d8002a080bfd50006dc802e0a276800144d9ad00016080034708004c700cd15000c824b2c001e08009e31a025080840ff948006801e2d80072109db4001c0811cc50004ec800c08006fd002874805a0e5110005a,
  0x9f08d100000c800608043ed002058807805de58034a212aac0148887a0c00de080543b02ef3882b46736100004080074f00a60880a402ec60001c01e168001408000c508002950251c10070080006d080033b06e8e1003208001e716750c802e5c9fa000b434b1980014093657f0000108160080010d08006ad00e791001828000039676e0c008131d50002e178b5400140821eab000f448004241a7c00140199dc008a0446d800180819b79001288802237452c004a0804ed701afc0803008057b500032080040801a6b0022f88036080b6e10060248002080065301d6c884bc2a7e5001922cd8e4021a1177980032080854f00464c807e060bd8000608102f50040cc803a01b5b8009e03f46c006c80084c000c080953900062c803a080011b0800305021199001e08075eb00d20c802a0800b9b0055c8800e01eb9c00280801231140b8c807e0800481007620801e08000a755530c803c,
  0x8000c10171d080461706ac003224de80000456ab28000c0790e0009809e230011e0800a7f01a6ac80fc15221400200588ac002406da44002a13e020003004ae40000c03cb18003a0942add00000c81260800e3503886882960a5464005e0800c31337e00803c080c937000678804a04655c0042022630000408155fb0005e880260803497001edc80dc28cc7400200c580400c60818f110000c88004080b93900021080a408000f1080018d0670790126a29b74029a082ecc90000688156119284001608021f1000750803012b970006e084f487000064809a101280004a96f16c00360801e01006f8080120800647af571c802863333c003c080013708003d104fc2d0048080931f009654802a1ce3900030052290004808043c7000fc0801e080374f000ef4801a08001e712e030800c082ac7d0001d8809c04750000460365dc0060,
  0x8651910000488050080110b05a81880421216e4002208006df13d0a080440803feb03e5a8802805a708008c08008db6b599080b808002c51ddfc0800e080071f00359c800a01dbb0001a083555d0000a48090122774001e08000efc5b10080040a4778005008002ef08003d7009429001008001f302ce0880920814731002f3c80dc09a2ebb00000c81580806d2500315480100ac704000e305630004008d399d00003080f008022ed031d10863616acac003c08004432b86548006080076d1752608038080014b080035f035531001806f28000ae08008cb15ac4c800608001c12279a88042224cfc000a408d80001a0800af1002e7c80720803f4100d3a880b809372bd00001880483023e8005c01b89000b20d677c0050b2729400280f68c400300802593007f8c80740894c6f00001c80462f6418003c0802173045870804408026ad001f5883dc081a5330000f0837a0800745020b0c800c2ca644002a,
  0x919c87000010803008acb650000508046080064102a51c8030728d6c00380541fc0018080011909e7a4801002f154015e282d4801c208005b305420c82a601e278003a08000610266c4801e08000c5192fa8803e14cc2c002a080b5010008c8800408008bd002eb0804808002a501b6c08078080285b05cdf0800808000f119b940808e080004705265c803608059570005e8810e01ade400381d833c005a081d27b0012e88292d3277400cc62061c002a080017f08001bb02c9b9006008027c5007f08802c20867000a62ca4d4001e0801dd70233e88014ad6ba0009a1e3e34004a01c888002e282bdc00060ba450003e08039cd00203c802e02fe08008c0801ab108168080ae080305b002f14803a08276e3000690806e3545e400be0260e804d6088dbc000c65552c00044220f400380800125090c048066023b30004e8d1cc40016,
  0x35ed402d61b44d0003e0800083080058104054d008ada3240000602f8e4002ea1ea28004808006d317f058804422c540003c08010250e6708800c43b23000060a027c000a9f61b000426a5f0c00241876bc00ae01a3b800aa20395c004008006df004bfc800e02bd38008408008410669d08060083343f0005f0801e08000fb00fd848046c45b580014029540000c086656f0000f880480801c8b04c258806015ba08001e08350990001f480360807b2b0003b0802e08006a386595c806c08002ef2b301480b6080122b007670812408011a5415f0886d8080045d08926880120789540038d0b4cc0004023b5c00200ab2a400100caddc003208a18800040800a673c39f0804a0802abb016a9c803408118db000b7c80fe08472730000688010b8ec780098044018000c0802aeb016ab080180ca8e000060f2b6c0012,
  0x267e000460801df900647481bc75d254005683a230001815f340002e0a4a0c002608000950492f8801c03066000022c1b0c0010080132d00780c8018b6f58c00e41524e400680806863004e2c803c08016d9003d24837e185e0001ec0805b7900a98880a008002870092b880ae04dfac007e0800029080021d1360510020138190004e08027b3089e048084080008905768c801c0801db70052bc802a5c56e0004e08000531707b48018024b3400180804e1700501c800c21726c002a0800fd900bc588012080eac70006cc808a0800059080014b5af481000c4340b801340800407004d0080ae5416b4001252a0800034081558004e1b033c002c01efec000a0800c6d0025b0801e08008cb0fc39c809608020e7025998800e15844400fc082834b00006480be080004f080006103c439002a2bddb400300800e35001a7c80ae104d7801260800f070028448360,
  0x80ec0b00024c803e0800ffd0084d080280800af1020b20803208006fd005dac8016080015b01e8d0806224fd9c0034b2d36400321a6500001294f3f4001e100003d7536e0800c086276500003880121a99ec00640864da50000b4800e08014cb031180805408001eb016628800a08020c503cc24801a033df0004c08015250035e8817029f16800066d2ea40010085768f00003c801e0802a1304fa10816a080069d3617148028055ecc004e0835f9b0004b08104426b480232bb422c01dc081518d0002cc80060800175287a40831c08089c30002588008081e7b50001a880400a2498001e26573400020808fad006a58800a0835ce700027c807e080d7b100052880c20801615006d84803008007370dd83c801018e61c006e0572c8000c08043270322d080340da028005c159250005e08338ff0000fc800608013810d669881140bf5e0008c03a7c801b00800a5701e2c88084,
  0x180bb400840b26ac002e0801039031cb080020800ef90c856480280800115397434800e080003b115fa0805406ee480064038550000ec6276400600804df9000d3c80d80800577006974812c083adb70000748306080a387000940838a0adb84002808008530a11cc803c089a62b00005480960805cd7012d98803c080007f0342c0809608007270071648006066cd8009e0800e5d002d7c801608012790041a0800c08107800300800fad0b7c78800c08e5cc1000030805c0800e95007298802e157d04008438f8bc0026244028000c080f82d005b70804c08002bd1789f88068394258005208007bb17eee4803c083aff3000054803805f654000c0824b9f0006dc808208000b518cc00801e08001fd01b5c4801a786190009a07854c006c0801c7300297c802c08000b504fba480061073e000d2061b5c00ca082325100019883cc0802e0d00189080620b9bb4300000483ac03423c0024,
  0x8722c900003480060a6d29f00000880100801d891044d88014080035f104690801c08048b900de1880421db05c007e08012b3099318831a4afe4c00427112e0066c0813c7b000148801c08e890000c0800d550884e880240809995000ff0802a081012f0007d48008656c9c00044b252c002c0dc43c0022367b18002a03d5b4004a0800277011480800403b56800320800e7d0034b48064080121f0162b4800c080098500225c8038026764003c0833cc10000648048074d04004208033ad00c9e8802e473e14001e0800397252d20801207314c0006082b19300051080181104c000661023b4017a08021d70c018087b00829baf0001e0809608017e901c49480080859c8700016c800a05f5b0004a080559700277c80122b766800300a2929700000880100800a211a6a7880080800b8d126388806c050c3000040800a130020e880124416e40006080161504f2a88002,
  0x18f1f800060e427c006e0806ac10089f0810608001a308001cf0fb875001833bd54003265acd0004c0802615001ab8821e2444a402bc039d7403cc7bfedc011c0806ff70006c4800a0801993000e4080023eaa94000a080044342d8a880203cec380046037b84001ac7d5d800240844d1f0002e0805e0801c3d0466bc80600e1c5400560800043080016f14fca9000c0800a21d62e2080280816ae30002708002080114704be2c80821935a8006008002f903fe588050120b3800820ff834010408c294006408000a7022a4c808089e19c069a0800a9315cc60803c0800727028f98800e08000e58ee03480469a32c0008007094000180812337002b10802e112a4c008a2f3d60002c13e248001e0d0b1400300800bcb055fdc80040801da7000f6c804208349790005a0812c081c201000618804894177800a208073570018fc800813e9ec0060,
  0x8000df080010707d3e9001203b79c01b8081186d00019c81a829de4c01ec080026900ba6c80ea0806d3f000738805a33ee2c00500806f2f01298c806608100e1001f188034443850000208002930f19cc801ed3c6f0008a08b0ea3000044800608009059466d0802abff824005e08010730017408006080157f0057e480e62e2a4800480c46880016024da400360800709b3f0408006080165505e6d480180520d40002aa84800018080c3ef00049080f4185bf80002080100f00e95c830a451b300398091a91100002082469b9b64000a13128000180801a9300eeb0803c0806b39000738803c0800c730b286080567939fc000a0800329144f60805cb60048001e08213fd0007cc800c4043bc00181bb06c001801bc1400d2080236b01f19080340daf8800620812e870038ec801e0ad3c800103800003c4d648807408044830004a080040cf1380090,
  0x80093502d15c81b6155df0012008007ed060090824e0555dc001636b53800329377fc00480801ad700103480104f35e4003008000a70169d4800e208558003052532800647db770002c08cdf6d000068801203854c00340886a410000cc804e0800281007f50800608001c9115d4c807a08087b3002d50800cb30c38001e080135d030ba4811a0800709007b0880ee080326b00138c826027e87c02100805b2b00e3a48324080037701eca480060803749000458801608010e70024cc80900aa141100000c80900800dbd024d44801a08000f13114e8801002dac8009008166e10007c8804e0800e17005124801a0803437014fa88004080246b042fc080440801d3f006ec88052083aef1000264802a080103d000e40801e0803b9f01fb848026080068377b2b8804808069470094a8803a08502c004809cc96900000c810aba2a7000a032271003200cdc300036081732100199480280a1ea40006,
  0x8002dd080041b00c8890002b1e504006c08008dd003b14805e083de670004e080d808002a10bad50803816ac000472095fc3700000c80200800f530137bc80460ad97000423a9a9400080801de1090bd4802a36b1b800b2849bf4003e08051a7007a0880fa4cfeb400660545e80048080067f254aa8801a081cf3700008c8022990b400060282300001e0bcebc0008376c04000c080380b00e164806608003ad0625d0812a0800b5700ae9c80860821bff0011f0822c080013d0173b8812eb39e64004e086060001e08003f535d7fc80f40550d401d62892b0007607a604007427214c00820800af357e628804208540400060800e4b0c424880fe080220300113c800ab1b3e8001a0804f85008ee4802208024290be920805a081bdf1000174804a08477f10000388082080015b01f14c8174080329900bf7c803208016db20bef880a208043a5007a2c802a03193000fa,
  0x8003cbb98cd0801008018ad00c3f0801e0d5cb4006e3bfdf80016274d1c001208001df03be98804e0803ea100195c80060801ef7002520801e08001c108005cb0080950012087e75d0000c0801208005171885bc8096080014b7f0e90800e080015b08006d301091d0010088072900003c80320985d0003a01992c000c0706d4003208000832e8560805808018a706def0802a0800b9b02897480a2080019106aa8880f008687ad000228803887ee58002e08018fd029b74806208019a9000c98804840c4a8044808089ef00025881bc03d65001d4080153d002d18804808000670800101042d6900260426d40064019764006c037adc0020cce2f4001e080047f2b0510806009f7779000010801e08010f3001c248006080993d00ab8880240801979013420803c84abe800120aab3400280803379001314806e2cfca8009a080214900330c83e60cc998001808006550405f8801008041b7002f58802c0a6fd0007c,
  0x530a3c0020974e4c0018029954003a089838004e0801b05038964800e08081bb0006708004080048101e3a880060804dd700dbfc8036080139f006c30801e01ce9c00060bdf4800440803e2305e900801c029658007808001bb00c288803e802e34001201fa6800307620b8000a490b3c00b408004c722dff4806e293780006414ecf800de082cce700012c81620802683000c1886480802cef01c03880660800de500c74480080801aab004c8480244cd644000c0807ba900224c801808189550002848006081c277001130800a0472d40050b4adfc005a0801aad06ba588028059e9801200806a2b00d848801819f428000c080015b00d650801408004e10072f880040805045023c4080920805ddd0007f4807e0a5e60001c06bf28003e02e3c4003a0805c2f02461880ce08024f502e7ec80a8080a4b9000c7483a208002cf012998826498c6800258,
  0x89c580336c5f79c002a261eb80050080141b2e5868800adb750c00260800b7b00714880b408016a9026750801208000431e2f3c800c0bd13c001c07e804001a0891b800188654f8005e082616700006c80261d6f50000c0806bbf0020d8803a08002bd01e30c801408017ff0070948028080a97f001af4800c08000e9080019101635d002002f974001e0b10880088080123700a488804a0b194c00ba08018d914b180805456a3c800ae0800f2513a26c800c0819ba300008c8048080dac9004b7c801e01c7d8009602665c00060821157000a60804001d5e000260800fa115843480349ee5840012080402b0057a883aaccfdf405040851ca10001e4801c01e7bc0014080222b00247c80462bc140004e080929900a94480b008007f7a2953c802808001cf02cae4802c08bcf6300001c80485eee44003a9a6ea8001808002f94f8978801e08064270011ac8060,
  0x5ea0c003608000b3c824f0828e087e8401d41da0ec00820803835008e088044080098900736080600801e13004160803a0815f43001efc811a08001f70070c8c05027392800040800a751858b0800c263388002c340a200060080008b023aa08076080c30100062480b6081d587000398800a4025f4001206ce700074031658001c0800f6b2f1f3080e4102a980200028448002e080037101113c80020802fab039e188094272be0037476c83800a8080010d08003c703d0b90028080da8d001248804408062170103d08024042da80040358a88002408002bd018a8080140804705001808802408001bb080033d00efb1013e0c58540040080112700a8248080080016704df44802208000890800287032c11001409e4b0d0000088004080673f012360800c024018002c08018350449b08088080001d0943e080142fd668009a4777d400fe4dd038004c0d64d0025e080be9f0001a4831e,
  0x23b46400c0080ed4100213c807408010bb15115480062c7530004008018df03c1b0826c0801bd1000ea885880827fcd000388803609a5cc300001c808205b758005c4a6960002808000d3013fb0805a0800ab53003cc800e61dd80008a080094d0e6ecc801c0809f950025bc805a080060d018d80805408003c7431e68803608023ad021054800601f9e00032171cec002208000bf080033b035a1900146d7c30000408011ab029d78801217a87c000201cba0003a08281b70008348002082ba5d0001d8800c0800cc70e149080b80802113008d608098080107b04d3f08018080df5b000100807809a8205000010806a0800c11081dbc801208043a50329b880f04a9cb800180800c410185288096031c14017a080db9100502881560809fc1001d64801e08001c9049e00804808070510151b08036ae9954003ecb2ca800221a8dac00720fb76000d46c8978026208006f10f704480202a5164000c,
  0x800017080004f1c0b0d000647a708002a0800239080036d0094d5004e08000a708001eb032d1900020d7f3c003608001b108003b902c9c9005408006d3006c808010793c20006c080118d1483988084080030100a680800e08018e5003f448034a8bc04003008012290045cc80b4039ec40002080352d00dbb0800a08064c900102c801e080010108004a3010c21002a141ef4000c080a0e50012cc802c3c0ca4001e05bc600036080374f035144805208000c1029a30804a08002e70090d48040d41d1400260815a0f001130808e01ff74054661a1d802be08c7dab000024803002d714006226abd8001c08000a3367dd080245cd978002608052eb0002ec80102b6284009260a8f8000602a79c00120801ad70fe97880fa244fbc0014080132700403c8042310598003c059110001205a1ac00a80801115322a44800a080004908000ef05e4e9002a0292140050038804002a08117a9000100802e,
  0x807ea700dbf08042080930b001f2c803c029cac00020805945005db0800a08332ad0001148048082b2010002348036082cc03000180806e0807b4f008404801801f594002408008a59ac5c480ca08000e9099138800e081a0a700094480180820fcf001184800a0804e8b0024d88024080026b011d3080180800aab064740804a03211400d81cd1dc00c4187f8c037a080db6b00020082e07ac4c00098087c5710000d0803a0805683009eac80300802089000e34805c08009490782e480407762ec001a075a300094ac92d800360804d6b000354806c0801a6b002184801e64efd8008001c5b8000408012af0055e08084155b680038080015d0a0258802208013690013a481049cfddc004e0800905031e4081240801c2b00da2880242d3390002c080289f0006c8807e0800eef1c2eec811808011d7010824849444ce54025e203fd80018083196d00006880060cea1c005e7d6610001e,
  0x8007e1029dd0800a092bc9900000c812c29ecec000c3ecf1c0014080358f00048480f4080073716de2c809801d72c00c6080025910ae60807208001bb34d95c8030080035f080047f007bd5003608023f30007108022080955f0002dc803c0800347929d3c80385b20ec00f008014b101156481a80801a2f0070148006080486b0047588006554844001e0800acf57a80080300802c59007f20847673d2640238c22df400360805383000af880560755a400467e80a0005487a0380012080024b0d839c80180458ac00620800a61aae8a0800a0800f25202944800808004cf7f617480160801607004a7080142d56c8001c080015d0bdab080500803dab05b310802a4232e400280618cc007408584bf00004c804201c78002380f759000320489ac0066081c3b500016080e20800b115fe3bc81f408002e30058848112080010f32805080500800239007630815c0816e71001e3881d80ec358003c,
  0x3bf88000e8df56c0018080486d000674802e0864ea900003080360802ce300147c802408005152d2e74805a0863025000198800e04c4d400400cc4a4003e08008ad0556d080580804e530022e080ba075cb40018080205f01cb5480b4080076d00af2c804808005e731edec81260839277000048811c080ea5f004fc082440800061db6c18800c0800137080015d020521001408006fd305b2880960c247c0018052084002a080066506bdc881d41e20e00112080026bb8f9a4812e19f4200024ae44f8007008000f1080012505488900500802d9d002d38801c04f1a00002c64514006608042dd0004908028080232f001f80807e30da7c0048179694006608015d703c67880f62130cc02e8343fbc00622543c8017807f99800380d2188003c0805b25000fb0801008027b304e1b0800e23435c004208029870106308096063fc400d069552c00202c554c002a,
  0x80607900068880b80803e3300793880ce2296ac0010080332500099c805003ce9c003a080275f0011b880fe0800eed0259c4800a08025cf004878809e09e457f0000148070080042701bcfc80c802608c0370402b7c008002240c000a0dd748014a927b4c00260803b03007f7880ae0808105005aec801c08002b304644c80c808005110049fc803601c7a80054080009d080042701a4e101ea08013ed01341c8036080150b005220808c2e26c80048270458002e400ca400140804e5f03873480340a5e7c001208001250e56c8809604c37400840681fc001e1b211800023c85b40028029c6400180800e4b002a3c803e080132d001ce880c6080b50d006dac80a008006fb00ac7480140814d31000ca483ea08def9d00005082e208001a300b4bc8234080b2150013ac803a080358d05b950802a08035b700306c805c0802fb30791b4804208010bb1b5300801608043330024e48042080042d0633f0800c,
  0x76ecc00aa0800685015c58808e0800449a4e94480de080007105d12080200800a8511b9a0805406d388004608000c50f58ec800c046bcc01b20801bef000a9080360800b7b012934807e080195b000a58800a31f3d4010808080c900045c811008008f929467c808e08017bf093e288014080009d09c74080c6080170f1027dc80fa03d2c000bc0800a8b0043b880460804a7d0011f48098059fec00480800b3f00caf480240801bf7031c4c819008225fd00006c80c20802f7d00079080460802813000aa4802a080159701f650802c080160f2de4b8807c0b6d6000204185e001807b10a0007c0802e85009a9881a4080007f3a96e080320216ac00162b3a70006218ddd4008a0906a3b0000288040080275500b118801e080032b11fe7480380a0157b00001480661da500011ecabb04016e08001c900f3d8801a0832340066c30188002a228b74002227c1b0000e0370e40066,
  0x80154300100c80660805c6f002108808a0664b4001c08007cd00774c801402533c03480e15140076c8e09800020839f13000104804091f5fc003208a07fb0000e0804c080314b004128806608022e5005a548014a3f31c00100edf9c00140249ac00346b8794000808002ab2233248028080d265001dac8006080015d05ec0880ea6aaa3c00aa080037300cbf08100080055d009630803015465000aa1d02e400dc081dec1000084805a076410018208528f7000034830608000bf017e60808e12da940096080e66f002f888006093f15100003c8188108634001c0802c81062dcc80840800e0905c4fc803cb253b400267a26280040080027709c76880080800745006d488006a6ea1c002ad7db380120080654b00e87880160800dff33eeec80505fc3b400b4080065b09f4fc80460800a7f0065b8828408005b3034480801c0b14f8006c0a67700012,
  0x47b8180018080018510f8a8807431be8001da01ce74017a0802ce90012e8818a085985b00009c803008012310037448014025a14000608008f900d91080640802239002718800c080560b0059108048480840001e06c0e401e229b24000040802e25057c78804a0898dc10000c48052080046901cf808012080015108331c8032cbe538035a262244000c84e4f4001c08002a5018c548066ad020800b40915c000200804e2b00068081440800c6101fcb88174080002f080044f185831010c080a351000978803608008690040a4803c0763440006080220f014148803e0819afb0009ec801c520f74000c3cf744004a086ff610001788022080002b080006b11a27d00424fe1e000242f0058006c5688c0000e08050fb0275b4803c080008b08fe3c801e034ed003d2078f64011a037328003408024c50318f0802408017ff004c68802a042ccc00780305640050,
  0x802a6b0442e8802a0732dc003a080001d0ac4d0808a080002b0800185841d7d031a0800fad0039388360061348001608068ef0004ec8002080028d210a888078298fe8001e08971e300002c80824e63d800424fded4003e051158001c08000e508002d70254110036037b3c0056025b380034080022300b130c11c0c14680042101d1400961c06d8001cd85550002a19c38c00d4251834004625add8008c080254b00bfb080280800d870b8e00811a0e712c0366080127300e70080420800c6110a5a480020803bd1007108801e08003f102b27c808808166db0007a48018081a4c700066c800614919000560801a2111a4dc808a042530000621fc1c0060496184004003e73c00aa0809b63005650801e08001af04701480642566d40086133880002a08125db0025b4834201cf2800960d944400486d3abc00d06e5164005a,
  0x2ac3c0008045fac002a08006ad047ce08012c6380c00460893d67000030806e080169f001334801097b984000208006112495508028060720002a0801e4f00528c801a080a3fd00dc58801e08010910015ec8024080010f0bc62c8058080019902bcbc803209b740001e0938cc000c31257401de0d9c50005c0b2e5a900000880280809f89000288809c173e5000680374e0004602c03403bc080844100849480281c311c005a0807c370054d8801408018770086b080ac080155f03ab78801ebfeecc0042cf5cb8002c048c8000be080296900152480320800977002020805a08002690f15d48084080130d01b55c805808012470364bc8032019c90000ac07a04001e0800af1003780806008049e70006c0811a081afcf001284815808b5307000034804c080004708002dd10028500140b6044000c0d694c005208066cd0002a080d26c54cc005408005b300492c800e,
  0x800f9500125c801e0802735000e3880ac08175d50000c0808a08012c1004f7480c80801b2f13f6b48016080202d0e7e708062036614010856af14006478ed9c00920a285000220cf804006e0ebb100120080eacb0001f0810c080e419001ab8802a0800709004d04818e09035803ae01d80c01900801bc503329480320806d2501a348805aa8ac24004209a1cf7000010800a08009fd005ea4806004d214001e08008bd006f60801210c254002a06b89800a4572b60005ed9ff8c00602c027400140802f4d008134809a15efe800020800c610057ec80420801bbf036b00808a078a4c02680800acf5f1e94819e5ac660000c0fef88003e080683b00d0e4800a0925239000048800808040f9001298805a083a2e9000064808203075002fc080007f0981088184bd5fd0005608024c508614c8052080009d024ea0801209203400720cc288002a,
  0x36c7b80006080151f01b9ac8082080565d023268801203d3140062088f6270000a0861c0800257056e9882843d40e0000a081cafb00045c80064fc8c0009008113bd001f2080320800301080032901f81d000424d884000c080422f00354c8086080370702ba30801608000833af2b4803208127c9000280800c6ba9e8006a0805e9f0077f4808ca51024007c080c137000a74801e0cc9a800500aa3a8000a2c77140006026538002c0691d000064474ac0004080089f047b74807a099e68005a246e6c00129aba700292080027704cdc4817a08008db0164e884ca732b3c0004080035f0087e480060800419009d50813e0503040006067ff800141304e0005a0816543000124804207ecc8007ed940cc00660828ed10003a0800a2abeec000c0801aad0081e4803803b90c0018062594001010a1e4004a6e42600006,
  0xb5ffd8005a0ae1cc005e08004eb012fd8807a02812c0030080b4c1000194800ad02210000c0800cbb22d5088066463a4c001a0808eab000f388028470e3800240329a000060800ae50040ec802608004c1095a688042080aa40010080006709702c808408017ff011f7c802a080d6d900028880140801bc503e2a0800a08014e704b894803003153c000808002bd01912c801c080100f0b7ec4803e08029690894b880460800c730e8044802c0802fdb000994801c09e577700000c80300847b8d00003c802c08003373084f48004bd8f4c002a023208013e080279b00cfb4809008000ef08001070fc9fd44a40802afb02727c8138080ca9d00051c81a0080eb6f0061f4802801e69c00480800955127bcc812e1334c800160ebb9c00080800df31353f480a8081a6c900026c8028ca722c000e01b730004008000a3080025f0a2511000e22b43c002a27a04000221049ac000e0800119080015b04e7610024,
  0x8011a70078dc801c08007135fd054800e01bb300228188d40023e9abbac016408987d700007c800601c390004001ab50003024f5100030080002f0e23b0804a0805b3d001a2480063c3070000424c798004e08000bf01e9cc80441cf9e4000a08037750004b0806e04c48c0018546f2c00544a1614022808003a100bc0c80b80801de1112404812672cc30032a08205ab00036c803e0801433004c40803a2430540006080157d1c0a40801408008290571d880182c6a6801300820ce300031880c00dd208000836d95800de08121a500025c8006089e90001e02d85c004008004258770a48018080c4730060b48054080095f00431480d410715c003a080033b005e8080025efd0c00043c699c0066037a28052a0802419070b04822e087959700011880180805093001088805e0800e2700933c804a054748000a0c4e84003e,
  0x8037df0003fc803207daa0016c5283a8030204b3ec00100e5ca4001e184548003208042070009c480220363c000a4390518001e0cbefc005408073df00cb8c800a080a5a7006f00803c0814009000f1880120722f4001e199c68006608028c1000fe48012080179f015888803c080968f00294080840810123000b58807408015910f29f080340801f5100b83883208ff048008a0700b40072080050b00355080e2080001d0b2d9480200646cc0018080044f1b32ec80c6042f10002808001f70157e08242080010108008f5010145020201f9f80030026028007e0803923000cfc800c05f1cc000e314bb8007601e44400240e807400d26c045000140daac800820800f47004f1480060821db7000288800e04003c0018356464005808424030000b48120214fa402c02dd34c00420802e6f08b0788018082c8750001288012,
  0x80035f0152ac80441621840088080006109bbd4800e2a0020000644c96c003c17f62c005828d87400bc08000e508005cb0136dd01f8d60b3400dc08147dd0001bc8012080285d000be880de081cbf70000fc80360800ae702910080ec0319a8001c080025103b550805c0ce30800060e3ddc00128a695802588f0a58012481fc9000080802ba9021500808e08109f7000a8c805a0800dd504cd108036080074f0081cc808658b4d801ea08007c358728c80540802f7500816c801e9edf000012080181300119480023983180012080268f0007e480183aeafc00540800af120bd24810808005512ec294802a080015d0c1b58813608025e109d9ec80f019da9c00060803ba705bc208062af585400428d09380204080e48f005e10806c0802dc50005d8802e080061107293c80120607f800960804453005e2c805004bdc4000610c3a0000a080ff8b00033c8084,
  0x802467000cd880b05681c800640386d00036080010d016dc480a414e73c00ca08001a304567880080800737043808800608ad4b90000ac80040d5b7c00660800059639e58807a031784015c0826fb700008c8298235a7c006e434200006a08008ef11826c80fe080016112d690806008027c502e31080be0fed6c0170019fac00a0080017b095f1c801801f95c0006080baa30091688018716fb80042086584b00006c80683c2d74001e0801da7039cb8803a7cbe4c019a0b83d0004e081c4470001e4800a0810cb700498080ce04a4a400640800107272064800808040f7006cc4804c0802b33002154816e08349bb0000a8824224c2a400e80803d9d00efac803cba7374001801ec0c002008037f3008d7c802a08008530028a8804e4bc9040082047298002c086a5000b2080109d04eb9480ba04ad180234080403f00f1b080b0190d50008e,
  0x853010006a180000752542c8440610d740064080061108b50c808c2acb5c001608001df602f70803c82fde8001425f5d0005208002a1149f34800c187a94001a080158f0047e0803c0803e09037d988156080144d21547c81a242d4e800300812280032095144004608004d504402880ec0665b0007e17294c001808022090496f480763f7c98003e05951c004e081b761000520801008022ed05238082a008000a308d540806c08145210000d8800c08069f70220b0805008002931de7508030bbe6100028d5db0000560800a310ead9c800a0800d4f057fc081040800b65578f38802e080ec6f00272482be080834100c3608048081c9330018f0808a01bd5c001a0afe0800720800e091730d4801e0496e8003008000b51ea528809008019ab00323882c2080042516a72480260800a570170d880102a6858005012da0800542dd9f00042080232f0290e4800a,
  0x8019ab02f6f480144992f40094080044f080048100e0c501b045cc540300081374b0007bc80267afe4800660804be500076c804875761c0046593250007408006790f62d8807e0882a77000044800a0801eef0037988036080246b01131c808ca8145400220d0fb00242090d94014e3f51900008248cc000120907a17000014805808006850872c4814a08001e73a0398801a06e2c4007806301c00a608001fd03eaa882a608005ab0226a4803e08006650040608052081028f00135c809e081cf8d000dc080a20bcc3a90000048024080071f13b5bc800422110c00140806b8700406480702b85dc004e081b647000198802611dfdc00acd7da74001401d8b4008a080dcdf001b5880121d7e9c00520c7ce000b60800dab028f34800c08b3d4100001c80dc53e9ec01aa082354f0002d0802c2398180144560fb000460801f99001d04802408039a10162b480e6,
  0x8000a7080010102721d043e020328000e082050f00036480d2ceb3d8003a08059b1004f4480240800a810f7a4c805608095170038208012080696b006c748024058f24002e08001a5258c18800e0801a1100d52c80100808fc9002964801a02eb08000c080020b026630804c0800fd31208588122080022d1e928c801006885c001808b014700006c803e0800823013948801e6f9014000a0800cb300a9388020091f88004e08010e700238c80f40800a9f049404804208000ef020df080d40805e070004b8809c09a01ef00001081ba0e705400800800841004c948010080385700acd48132080132707a14881040360b00102c0c32c000c02f56c00ac087143100006c80f008579890000e4802452cbe400560800e35002d98803c08044ab00083081b60252340160080267b08076c809c0a3f5c00020806f3d000c38801c0803a5101b5d0807a8e6eec001608000e90800133024e7100083090e0000c074378003a,
  0x800449020490803c0804c210016088008402788001e084b03d0000d4800c48c31c007c5e5d2c00301b450c003e0802a4f00328080240800bcf3d619880e802b608006202ceac00040803cdf00045c80781c107c000605d2a0000c0d60f8009808024f700a0b88090080011905438881b0350f4805049b2a5002100e1fd0001696017400140800d0f0d4bcc802e01b300002008017e1146ec0801c080004f0c7f38800c085a98f00003080086a8920001608072d900039c801a01f6000004080058f0067c8807e08029ab00555c804807cc2c001808004270073d4803003111c004e7d67c000300805a5b02af6080240ae9a8001a08c003b0000148016023ec80012080051102871c803208004bd509830800c0f266800160800d690d45d480547c418400aa080060d035b3080b80800757022200809e080ec690001f48316080194506ae7880ea,
  0x800757089844805c03d0540064080467f0007bc850008479c000434abec001e0800aa9055bf0801e0a0bb4004a0805071004e80809008075f50009a080ee023fdc00120801fb50608a0802c1350580016060bc400500800a7f00727c801e0801f7b00ad00811e080014b0576fc81340828cf700005c804c0348cc005a08000c5098af080240801b2f079ba8802c5202d000061034d4002208001b7064f20802408015bb000ac8804e1aa624002c0800301037954800c0b31340036040d60002e080013d00b4cc80bc08064430012f4800c080074b002f9c803a080cc19001200808c08016f7037058802ebbb2ac0042730f0802700812083000498830e31692400280801433000b04800e2ce820007202eccc00cc094ccc00d0080183b1aa57c81ce12e4a800080faf7800940864c630000308038080013d1a6fc0805a080ab0100087480281f65240006,
  0xf66a803d4962cb0001808000c10406c0800408033a1003af8801808017330248b880740926e00034289e480066080157f004b84807e08008e900441080fc07c308005c084d4000f601f4a40130093bc1100000c80c608013eb01051880f80904741000038800667175c000a08008bf35a4c880180838381000138802408009890b7ae080082587f0000622da34000a080160f0077d0807827534000c8021fd0009c0800d85006128803c085affd00020080880802921000a5081ca3f5f140324080024b013d0c807608000350ce748804808008cb906108819a082cd2300082c8010080221b00282c80b00808867001a0c80cc08016d300802c805202f6e8001408007cd011a80801808077ef000970805e31398c000e0227480010726048006001b4c80074068650003455657800ce080489b008e04817408003a10553fc80040802cdb0ae48c80123ec5980042,
  0x3c40400420807835002978802eaa5d34009e6519a0007e08000b57b31f4800491329c003e387ca0001e080159700409c80460f45d8002a3452f403120800f4d2800208398080007f080020b0aa09100101aaab0008c080120d1927b880ee0803a1300489c802401a58c001408c17d100003480465b24e00054022ea8003207f70c006c0800f530080fc803405226c0098206374004c080cb870003fc800814a64c0066080015b00c710801e0c40f400280802ab9000834809e08002f50051f88052476b5c0054080020900aaac8026198c10005a0813a2d000164801c089c9ef00003c802a0807a5f0002108030084990000208c98c0012068128003c09d2100018080162501a8a080902c9000032408002656e0108829208178c90016bc804407ea9401361068600006086238300015c801408003ad036d648024080011b33232c8046,
  0x3387c0024146bbc0078760df40068031ba400b203c8d0000cd827a8009613fbe4008c045034001e0802e0d003338805408015bb005030808208001bb4906148218abc07c017808131ed0003fc802608002590d4140839c0806e9f004ef8801e08015b502f2fc811a0800955026618803a02e4340030080026500adac800218e3c000060801c3300217c800a081d00f000120803202c5ac002e1156e00030080529d00048080248c1ca80218d00dd8000a080155f002d9c80560801b91128ab88004080019108002410789c100e4080025908002f500aea90024080018502bd7080325128b400546357ec03d2080030500a280805e0800bb930db54803c01e0e400541eb124000608005ad006eb882ca08458d1000144800c379bb40026227de0003c2217e8004608099490102e480020802ec3002dc8801606c3e400021a47b8003008389810006388006,
  0x40c578061e08033c100047480300bad2c001408003c703c5448090080292100f63480060c39080018912db8001c080115f000f00802a082492b000534802408001a3229af4806804b284007e0ee94800480802f41007238801e072b1400902ea3cc00220801e0b007c6880d40800a8507bac08018073b1000820d5d14004208012bf0b1648801e08016b50431ac80200d80140034021ce400ba080006d08002cf0b5ef1015e080204d026d7c869c0aa914001008009e34c452c803c06792c0042081f80d0011a080240804c7f000348802a0801a8702f64c8002081a43d001f0080642b759800421179fc002c18bbdc007808077050002a48040096b73d00000c802423457c001408012b500bbf4801c08005110049ec80020eb5400058080a5d90033f0807e0816f9f00009c802a426e40001408000f108002a5061919000c08005ad011f008010256620000e08028bd001fe48034,
  0xddf00024c06b9f80052080004305fa2481f8086e0f30000248104085f57f00004c80061326400004080163d00be688060b750b80024080032b0287d080080815893000220806008a2c2b000020801008000c106fcc08098107dd00052087a85100002480080ca189500000480241547740034080077310737c807a0803901000d1880c408016930655b0800e08046e500088c803405a7a404a6080010d023c6081d409bd2190000088028080280d000d388048082a7a9000af88024080051100519080123d95e4001802ee24001204cc980066070a6400140440a4001c535d7c003e2d4030008e03c1bc00720488d000c019f0500116247724000410bf9c000c0802d3b00d9ec80560800c410188a8803a0323dc005c69be6400460800e576bdb408008080024b060cb080601e94f0002806f660009e080955f00099480dc08009d905f964802a,
  0x804d2901dccc801802fa7c0046080eb5b004b608090080109d088440802006a18000c637a524002a08014cb0b69e0804608003a11145f480360801fff002d488072084a14001e0800065080010779d3890018054dc8006085a5f80068080016101ef3880fa2318dc000c01f8fc001e250c80009e0b920400240801a7d0043b4800c080169700346c80120806d4f00094080480721f0001626e4c4006e8eecb8005808045f700106880c6080138b009abc8174080003506ad4c82de311548006a0800b2d1c6bb4811a0800805008c4081fe08006f7006d2c81e6080510d000f1880140801f67004250800c08003fb23b928805a080521f0039448004080024106f36c8030080f8cb0002dc804408006ad305494807808001d3770074802a083b4b30000d080160233f400320827c00006088bcab000104802a2be020003008000ef2cce0080660566a4008e0800647bcf1a880361b057c0056,
  0x4c34c004007b7bc0042088d88007297f1c400380803ed7015e14805410c09400a803de3402640309c400100800e8f00dd04804a2d2c300004080a0fd0002e8800608006df002ed4809c7f5a44003608003cb00e9588012080fe4b00287480260f03e800162ae3dc00203bd3ac02202deab400240800f4720238c801208004ff34c110803808018d1003f40805a6f8e6c00720838a9b00036880161f1844002408007eb00ec04801273edb0001e3a9164001a080eccf00052080ee134ed402ea1c8490008408138ef00089880dc0800133ab7c508078080336707a9408026103ae4005e080094907e04880240800059064cb0801eb8c5240006080156b001a2880a4081b2db0000e080720800a8500641c8064080160708255480f80c551c0004080b687003aec800e04aae0008e08045f500cfe4804a0d2fb000b2080218501119c84b8,
  0x8009a300b2fc83060800859004c3080ae08002d7013d3c81320801607002870800a0809e3b000b1c803208002e701b388802e08002f90094d480500bb10c002208001b1013f08806c4e0b4000240809b35001548801e0803fbf000e04802a91ad4800bc0860e99000170828c0800e1700160881020800815001b54803e03f638001e08006b902623c8058224d240036080044307ea8081dc12386800dc0802f810257708182138f5c00e203eb98003c032370001208001fd6c9324801a082a2d7000158808a080a4630002d4802408011c3005324800acfe3e800180805a3b008dd880aa0800161270bbc80480801f4900190c80760817a37000fd8820408001610fcf0081fa3fec6c004e08002cf135b90801c080039700a0c88002080109d01cd24809412305400020800ad90017a880060817afd00014c807e08008f53fd000840e08003cb04dffc80c4080f2bd000354803657453000060bcfdc00920afac00042,
  0x6726c00664ab56001bc08008bf12f8588038080299b00071880a80ac1b65000008821408005f3002640812808005c903877080584f94400078215eb0000e080033700745c802e08018ad00bc88802c0800a1f14d4008052cf0c6c00ba0820647000078800808000c7080011b03c3290036081774f000af480b4b97344004c08025b100723c801a024d1800360800599006ba4800c100d24005a1e8200001671f06402d008016f71c266c815e0800d0122b088801c08000a701dc40802003b900007608001a30cf4a48008293dec011408a230b0000ac80180808acb0014848010583884003608003e5010620803e08068c500080c818408014b701d97c801e083052700006080f0080f115000480802c08023ad0253d8805808000e508002810156a9005c01e440000c0270b80096044aec004c08017b900300c822a1925b000061129340034080a40f004e6c800c0800119063ffc805a061770001a,
  0x80243d00a7b880900800a6f00757880560807d9f00d2748010080010108001850c290500620813bbf000f58800a083b9fb0002f4806040d70c00c82ec76c005208008f50289b080f8b2292001300800c5f0d8f00802a08001eb01ddfc801219b858003008007c35ed8c880a8865278001a0675dc004608000bf080013d01534900ce0802077000d0c800a080042505c6e8815c08025ab0880b0836605442c003c0804eb500276c80200231a4005808001c9080032902b0ed012808170350002fc8018023e64000c0801e0700411480480fcfec000c080667d01b1e48028435114006008004197ede8480da0e9df8024602abfc002808032ad060414805c0421cc00480800071080013d0243dd00a603d338001e0800061047b4480660802f5100090080128f05d4004a08006b901322880300829cff0000588012cc23ec00180f574c003c08007c3043ce4802e08007ed1836c0800c01c33800020807c8b00025483dc,
  0x80029302472c80184f61ac003e08008e10411e080360806dcf004b7c80120a1a1002289d5100002408047b1012638801c08000d3148c80800c6574f8005c0536900012095fe330000148076186ea00018060750001a080bacb00079c8016a531b00002080512300afe480a208025010018b88028080244100f798800808007eb01b0c88094080010f025bc0800c0fee6802cc0f8e9002c2080183b00354c81da08000ef290ad8800c026ac000440800a93004b0880340805a9d0098d0804e080024b0366e48006081c6870001c8801e637b54000855f70c00240804e8b000524805a0e7e2000060803e0905ee2c80100800f1743874480de01abc801e80ab5680018038458004eb579cc003408001bb00c99c8006d507c8001e1563b4005c08eac6500004c80a824915400f008b4cd100008c81860830b9f0002f882a6080116f001a7480f6119600007c,
  0x9a56c00140803e110026e4800a083e713000060801a485b7c00d6102900001a0828da1000ae4802808019db00726c80183bb05c005008867c001608001e708fe808014087c85f0000c8807027934800120800e21021264803c1256c4001208052c300da88801a03991400040801f0d000c0c80560800de71cd0f0802408005fb009718801c080728f00fdb0808408136ab0038b8805a01a1e400a2080316d027b70821c08864a100010880a20a629c00cc09e1840450086a0750000248048080009508001a5019a7d00800772fc00600a294400420800a63003e788030081370f0001e8801c06f630002660aab4001e65adb8000a1cbe4c00a43ac1e4001c0800167184d0480260804c55002a28804208622670001c4802408009eb2d59ec819e3290c0017208017c900341480600d6efc001e08016a9021de082581e5550005c39fda800a8329d08014e,
  0x800dd50169f880440800e6b2df010801608cbbb700002480140800edb03b8048040081276d001c2c805c0800d8b003c6480401bee2c003c0689f40018080a37b006b4c800e080215b000c40800604e1f4009a0a3c80012e080298f01adbc8006081165f002c3880a008000e3013a88808a080172301500c804a08655e100007083284f2ea002d81b1c30009602571400ae08209dd0008a880480829d07000818804c1a4780000c94e048001e080032906153c800808000e308002a506002d000a05e308005008291a1000488803c08030a303a39080783395000016080028701b57c806608002e70084488018080df5b0003a8802a568a4c002a0801b2f002f70805a080e81900444c8084174ce40030080b107004b9c801a061ba000345dbad800840b763000207ae8500046080678500096c81e82e45fc05dc138efc00a002733c000c7eb8a40012021f600042,
  0x800ac100283c8004085e0730000548012080fb1b0002b8802608105d9000604803a080c437007f68804a0805347003a9c80161019e800500809e53000f3880640801c73001bc084640800335d4e28880fc07be80001cd233a800020800dfd05b3c480160802beb01b7f8801e102414006e080076d00490080100800043080032b0710a10002080f9fd000cbc80466274b0004e6f6084000279dab0002a0752fc03dc08003350187a480120e028000020801bd701c5ac809a250ab8000e0801693001444804c659cdc006eb6c0a8001028c008000e4c553c004c080023b08006a100693d012002ecec0018080d8a10002f480020a3ab0000a08004cf0081fc808c080694f00363481a220eb00018808172a9000a30804208029e90092a48054d2f6ec0114080487900611c808e080b2f900b88080c0080003d1a6a00801a1876e400fc080811d00059c80c60804bd9000578820801f8d80090,
  0x8249e90001f880421be274000683d1c80018056328009c08000e30189c0810808c597b000030803207937c0004081ce6500009c801805be840012d2d6b00026080422902fd0480040d251c0048606e6400c608002dd051600807a038f7401204b8af4053408056d500abac827008013450376b48084080024b0ec464800a0809d5b0034f8805c0764900058080062bda9d00801885f71000064fee94003208021c10029e0803408001df04d5c88012080006503be5c803e1678b80064080930b000750801e082e2190001bc8084080005309021c80920e6de800b2083a3570000fc801e400638002a660b34000c0800cf10019ec803c0661ec0026080155f3364b8809608039a101967c8004087354005408025bd006fe4804a0242f8000a1a9ed400420806f8f00057080240800d690025c8806c02289000501a5390026e08005cf305ea480b0,
  0x80bd610003c48010080d0a300039c809e0800c41001da8800a080031d0631d4800c0819f5b00075c8006080002b08000b50a2991002a098a00700000c8006196ad000503c7bd000c0080243d010f90800a08004cd005b2c801e033ae0006e0282bc00b4080049d0221b4810608aa1eb0000308020087ea91000110805e0801e6d01a514800c188cc4002a144eb800481169280086070f34001e076b50008ec263340026080065b06aa088310199c98000c080132d19a97080b4080c313000558803c046cb000721c6014000e0698f0011409ccf80312bfbc540022080008b2c7c008158127f1000123b0e340030080016708001990160c500180800f0d0fc67c81022da7f8001c5c406000a20801ac9017a84805082d854001608048190319b080080328c0002208145c700093c802408000e9023eec805a0818c49000f00806c05d4380068365d980010,
  0x802513000f78802c08454910002c080604000002d11956c054439c780004080649300027080b0081b3ef00149081020830eab0003048006085e7e70002608070080003d080009d0dc50100a20802e3900a83c803008001cf02cf4c80140800a99007b34803608004ff016fd8802810cb18004209315c0012080141b07467080420801d95001e6c800e080153d059d50801801e700004c35d19800740800c91012080805e080391d003324823c0800083273cc4817e080185507af7085160857a510000fc801a0800269074270801208049e700d39c80240e10d4003c2ef1cc001203b398007602bc14002c0800b1b002e1c80b408740f300002c806a080005955ab68801408044a10521c080042e3a28001a080214f00c7248040082635f0004a48006083a6e1000078803e0ebeac000608000df0104b0800a0802e9d00588c8036080389900417081dc6814b8014a0db5a40156080306700197884c208193f1000c148048080c5770009c48030,
  0x9f32c0048080011506e5b48004080677900096c803608000490a8d208002080055d08184480d008009ad11b074807e0806f7d00e1c0801208224a500011480a8080296f0c3294802c0bd2da50000048018081be4021608026150077788196a33974007811f784002011c8940016604650002a080116300222c80261255300084065c3803fc0800d2105651080783821000010080012509bfa0806c146aa8001e0805243019164805a930d68000608024430cbc04801a08007c900ed58800a116f34004e080061103ccd88002158a4c004608015110055c880a2080328d0968c4810e080de1900055880322b43cc0046081ee4d0002b8801208000a308001cd22455d00c8083aafb00026c802a0800ae5c76840801208002f9037064801208165e5002798802e3ee8fc00921c4eb801e0c00f58000a0800dff021444801e0801d3f0f0168834820b45801b014bfc800205fa4780010,
  0x2098e401426cb580002602294c06e24adff00014080011501a168801c1c7c100006080387100195c801e2a3eb8001408023a7003920808210184400726016680044056d100030025250003608002a1037394804208000474d746080360fb314001c0808461012174806e2ec52000480824fd30000d0804807bec000120b3744006008346a30007dc8028081780700039c803606e5e00008da97b00066055fc400480cf64c003ab616c000500a072000420800a390204d4805a0e2ad8000674f0740010080079f00b784805c08ef80700001c81b60293d802bc080030105b860806c067e480014080017f00c52080c45d922800263d22bc0052575ef800ba7d7abc01f4080127904973c81983e48bc010e08003a9008800800a832014002c028c24003a0853e0009e,
  0x281c00030088190d000020802a1e331c000408005d10098f4800c0802ec10004ec801e080009d080044306c931002a082a5a10004a4801e08024c503c7e08014019958001e03040c000c39cb74000404425c00360806dcf000270803006a590002608014b10084ac804608001a5131868804a4f357c0070069e04003683f5f8002c1957c0003a08002651a29448012080158f0068e880a401f8200046080009d080026901b45d0690218214012c43938c012e08000ef048700800608068ed00a8ac80540818f05000094802e038e5000ea04eb6400060800b1100d4d0805c0810ed9000ba8800c548fc0004e654e0c001c0800d790014dc8008080c367000f9480600deeec007e2c97a00004082edff00049880540800c310091b08006082c8c9000084801ab54ff000960a8d0400304ad78400060800443032948801205941400120410f00066,
  0x150eec0034390894001a02f2880036848fec0010309ef400320568d800220807bef0005ac812c0800af107b90c80860908ecb00001080fc08003d7018a8880c608005030800649003465016c1e879c01ec05883c001e0800e090011a08008080268f00133080a60800cc70c98dc803208851410000208046080110517d30c801e9df06800680bc57800060800d213c6e448018082ae39000754802e2ff8b0003608409510001bc83d208009d9007620816a081641700203c802a0d2d78003a18783c003e2ec56800600800407009f88800a080011b4e58a4806c11915400320800e7500341880280800709579e888074101c80003623f47c000c0ecfa4000c0800fad015134804c080925700084c800e0943d0017e0d7d9c0018c700d4000c080160901782c801e03b1f00026080aee900014c80a6080050900a36887f40f8930019e080c289000e54805a,
  0x1c7040222489ae000780801871031fb0803608014d5001cec800e0819b6700014880ea080c54007608000c501a56883a2052314025a08014210012108030089da6b000050802209959fd00000c80120801cb5000df88038080919d004288800a0800d8b2ee9cc80200f92cc000c08027b30006ec804e0806f83012250801608005f329c42480120800053077e2080020902e400120a985800940921f69000030800609a875d00000c8062080016f033100802a4b50d40012080016701a6c8800c4f6390001010ee10002017c810006c049a980106021f540468729cb400c852e11c03523270a80018331458004a01b46c000642a618001244ce34000c0d310c00be080547100cd20802c0eb6a8001e08039830027dc80100804ce10024e480b008053e900439480120804357018ef88028a16778001841a4080024085c317000060800e,
  0x81082f0032e88002080029308006f7006a7d000a0800d012ab7f0800204a194000ad70d78006009643d1000018805a054bf4013a080590010c080c0f10017e882840800d8b00319080220a5ef4002a06664800181605d8001808001010570d8805a080b79100017480020801d4b017660802808000a308000c707cfb100260818ffd000094804818e3a4003c16e16c01f802f894003a0801aa7016038842e080612d023a74818c26b25c0028037d7c004208bc09f00009080187703a000181411b0003209922c004e27ca90001e75628c000a08018d1001c2080d20800c0b001914805caa2bdc003c08001cd097ce4803402c6940054bc205c000e7b4ba000120801499005b54802a055a080052080051b0034ec805a0f85b000361c38cc00aa6a4830007c09dcf8000201d6e4004204439000ac0803173012f78802a,
  0x8004ff0800751003981019c08002a10893b8803823009800180803a79007ac8800c08c330006a080061f0034bc80200278cc00e812a08c0176083d8eb00004080420204c400940ab086500000c801208024f5000690805a034044005008013430079548004c66b94001808019510009e4807a080e47100311080a21578ac026e086610010e088b0c002c08000ef08001850458fd006a6dc48800120802e19004794811a0810007000b70807e02978400ae0800cf70020b8801408095050001f080400816c4f0001b081040803feb001408809c0800a130045708004024fd8000e0cb766f00000481ba10fb1800420a323c013802505c0026080ffc7000118803043bbc80040080085f02bed8809864856800060800e21007abc838e068e20002c08023c50b2298807e080abfb000ab4800c0d8ca4006004a1ec007e1294a800460443940026080629b000520804c,
  0x71d4d403483fb8ec021804d75c003c08007730a20c4802408000c14957dc801e15af40000c0808ba9001a78802808002590d3758801407c8100024038618001605076c00180f591c000e080b54b002930804008005ab00b79080303f2af00054133a28003207e5ec00760800977059b68800808001c900a348804008003cb011808801a059f9c003a1aa9600006218ed4009e08261d70003b881240508500362485314001e0aeb500030080c71b004c108052080041b012444800e1f38100040080457700bdf0800e080caed0001c48082080b0cf00015080561b72bc01ce43ef68009601ec9400400802beb0540cc800821c2ec0082080254300076880260ab7ac0028080c96b00297c800808040400a008043f102501480600801d3900615c800808001f700ce1480600d781c00b808187c047a0805413030e8880d4,
  0x81059d00022880560805ed90009bc807008003551d937c802007447c0034080189b0068ac802c0914b2f00002c802e08cb80003c0531a8007808214cd000228807203d47c0050069b8400043e0e5c002a0806b75002e08801a25f2c4003a08008c30a87b080500dc43000547411b80012080517102b0348022080006108000bf04062100147790c800ea080015108001cf032a5d00426d49e002260986f400440564d40030cb366c0036090bb65000040814402ed68000c135e20046e1417f4003608008dd09bdf88022080e4e90003b48012080384b000c30800808009494bb1a0805a0768c4004250c5d800a008166a30006a88072039a5c001e08003ad0dc5d8801805e0f800080820cdb00066880a29007840028111f3c000c610b2400061b4ef00072080035b008c7c804204c7e802d0080170910d53880620802419001a6c8244,
  0x800115199aa080360800b510020f4803c080c2b300258c806c0800295078a14806603e4a80002085a629000124800a08084e3000a808056c679c40004081eaf70003e4800603da40003008085630008a080b008001b708005a700fe01009c080016108006a100fa7900900800d79008cf8804004e168000c06d290003c0809cbb00034880900504a8000604cbe400ea0800595007d88803c0800c9501962080e60c7594006c0dc82c004c08004252fc9f480840229d400c80830d4900071c800a0c9018013a080064d002b1c800a0800ddb0322b080440800ae700d0a8801e0800b6fb4e374802e080c197004890803c08153e300097880500801ab1001958800ab3b32c005443080c004808005db01929c803863115400280828d8f0008ac80cc080080542362481040808b21000214823e0881700482081f85f00011c80120d13a800220804b0b013b2480ce08072cd002a08803c082376b00019080160800cfb31695c801e,
  0x82c32f00007080a0227cd005226e62a4003e080033500659082ca082ae8d0000f4805e0b2320003607bdec000236cc5000180800595005a40802e12fc0c006c08000e31cfcd4803c081a42b00018c803208204cb0000708010129a5000de0800a6f03e724802a080000b9ed0008044024dd8001e08012d100166c8048081dc2100020c802a080556700204880046d4850000e06a60c00129d9130003008027190006d080400ad190002641ff8c002a080b5670097f0800a0803d03021e4c801a08039fb000a488034ac7e20008c087239d0000c8805a0813b610003ac801c0804db102793c80c8087524d00003480040817eff001f74806c0db72c002a42b7a800320806e7700cc3480d2080100311fa10800c080037100e2e881c80808c47000d48803c083cead000050858e02719c000a02a54000264b1dec001c080654d00027c80e008017e110fd54801e3c07400010,
  0x80385702c32080240800517038c68805a07306c002408098f500271c80d80644ec006403f2dc003003a0a4000202cd80023e0800115080033b04ad5502e21b4440002023a80000180800eb75cc390808408002830057f8801602f1e4001409009450000348012081a8e100037080a00446100036875634004e05aa980042cbb734011a08053ab00159081d608001191736bc8012080033d2660808028080006b062e50810424f8c8000a4e759c002008440400a2258470000a3d6b54001e08001190141c0815e081945700038c8052082ce3f00012080bc080539900c958815c04fb5001489637e0004a0c95c0100000480e4080141b000dac80306d83a40022123d2000060805701000d2c801ad2b4e000821c3fbc005a25e73800720805a1100039c803c08000c102b134808c39ac0c00100808c530018fc80120800989007d108020,
  0x800e4b07d37c80660807e2b00126080140828ad50004b880900803119014ea8800a4c01ac000e080186719031880344a49000024483258001402c510001e08033a1000e248016086f4810000488008b27ed801680659c8001205eb44039c329534000c5e792c001c0800dfd0f384c801e7aa2a00008b6689000460ad304000e08001f7052dd8801c079fb00014080161b079378801c080107b263310802a0811ddd001bcc804201c518003c08001cf0afbc080240802ff900478880300802753002f888468185da8005a081cb8b00012c805c0805b970005cc800c337a2c00400801aab00795c808c080230b0389fc804c362f6400440954bc0006080029510d50080180804b0703eab08064080003b28c45880383a1278002e080a4ef0001ec8008080230905bd14812a67699801bc04c7a0018208003fb399bbc80b407d83400180800e270983748012,
  0x8026290205508008080e4b50001c0800a3b92d4001208001a50265988014bd57e0005a0800e75027e84805a0816fff001478803a05334c001414e174001608002bd00d110800c08001a30094c8801a0254e4005e080092f165ca8801208017e100461480ea08302e300027080a808031a90020a0802a08086c3002d0c808008002cf1316fc801e0e8db000c6900b8c012408019b50bf3ac80500a750c008aaef17803ae0800ae50018d48276716c00003a0801e6d02457c8050175b4c001c08007c31d68a480060205980042080001108000138337cd0050250f94000a080018d02f490802a16815c00120800cb5006018802c0802e0101dc60802804503000ae4b99b4017602736800302d1c48007608009552c2efc809c084eec90002dc80da041330006a080f80b000594800c0dc1f4004e081d37d00058880183d32d800e408001a3080029500b4f1011c08016af179a288436,
  0x800e092fa35880a619010401ce19392000c008080230017a0800608001150241bc800826101c00184cc99c003a086fb950001e080a201f41c0012080025f0612d880783e8cf80026080b8cd00047c80040802ea3000e64801e100026505e188805c313b8000a805b3f00102155f54001204b008011e08077f9000bdc8062bdd8f803ea05e9b4022c080722f000564809e091ad3d000020800a08034c9000f54802a279d68001408017270088908036080380500403c800608001fd00d1d880160802c2f0c4c2c8104080025100d0b4806a72f4b000ccc48f18001208022bd0649ec8018278b7400120800e7d195d8080c806d9f0002a029f7400460809301001110803808000c18ce7e0801c0800397006858803e10fd24000a080003d08000950a5ac90018a73da8012c085b003000090864a08001fd006eec8024080055d0c3c9480280800815d5bcf48014080026901be5480d6,
  0x804f910008dc8036100002922de08801408247f10008808184080191b00a0c881e8080ea8900017881ea3fdbcc001a0800337004720800a08082cf001344801808011a1062c1c80b60802bf3001450803c0e52b800d208001330c0c4c80340807c4900384c802a082c98004e08002b30060e48014081f65b00038c802a08017bf002900804e08092a100184481fe080044f00cab8809c0251f000844fc928000a08024cd03546c80140db5240004080042d040df480369047b8006008044a500dff88006080ca5b00099c803204fdf800228aa46400540801d2100096c803805220404e60800dab003be080040581580012038d24002a05baa0006e0800cbb59abfc801c0800b2d232b84804808002dd03042c80a208000471e17b880180800f0b0085f88020080db230001188066080206300638c803408013c300e01c8018080051b00aa04800208000b31a8ba080040800b4738cda8809c01e960000c3949080020,
  0x8007090153d882641afd00039808013af3b207080123124dc000c069f04002a02144000540800a8b0927b8804c028200004408003ad0f4478804e08020ab0b309c801e0804db10083e0803c080078d004268805408227a700098080040811ec90002b8809608123bf002244805408008f50025a48042d253a0006e0800e1d00c20c8154080090700d1ac802c08029830def8c8082cbf4c00006813c6c00200804ce100283c8028080016f350b74801e25e798010402792000221e0c5401580802b6f00262482b65b4100018e571c64000a0801f8500a7d080500817add000370800a0800049080013785d16d0078aa1aa400201590bc0058043c7400140549340018080708d00043c801210000477180c080fc082083f000098828008bb09d00001880360800223ccf384809231a9d80058090ac7d0000188048076338000601e30c001408002ab080033b0069650018080b7d1001e5c8040,
  0xa182d400600801b05001a8c8034041a3c002060428c001e05f99800160d1364000e04951000180a15c000640d4778004e087516f00003c803c0800b7b05e95c801808000b5054e048032611290002e0800d8b00ae9c800e085afd1000088800408005c900459080e012cdd0000c0ee1c800cc080aca900152080d808004bd0cf470804608df24026c08141c038e0800ce300ee5080420821a0f0006cc800c080055d08005cb00447d00020a66ca100001080460870e53000024802c080059530eca48036080052f02b1c0801c08053f50190c880440824ec500020080780818f25001a50821c08009a90541a8800c180000bb656c080123da2c40042084391b0003888004080094d7c041080600d2630001e0800b1b76152c819a0801d870176208024080009d0432388048080041b020e8880ee2e647c001208002d708003f5011e0900602b49280024030c00006cbd85c801743d3740003c,
  0x80019113b924802a25bac8006c080101f001e00805c08032f3074c388028795d9800020802cdb0030c4809408129b500285c804418149c0040083bfcf0003548108cb0b140122080010d0800313080291002e083f6e5000174852e08004cf0279488192c5600400d201fa10001408283800241bf380005ec596340012080010d00f5a0805a080031d1087a4800c08003297188fc801410e3f40034084d353000084800808001eb012e3c802404d02c00180801693002584807e036940001808018490e5130802a08010f104ecec800408003055628e48020356f74002a0801f670285e0802447c3080024080033b04c5d0803608004a9036ab48022080cb590013208030080099b393000804408002ef006f5880d606ebd402f0066dc40490d2ac14001408008f959f0cc807608000b31956188068085628006405f6a0000e9723dc000c1a7c14003a08001511fb8b8800e,
  0x1b7de8006e10b14c001609678000300809ded000420804208002ef0093fc801e08041e7000ea0802408008dd09f85880f8080052f07467883e2080954b004aac83c60685680024080026901a2b08072080b915005a2480560800d81028600801812f290005a13ec040024082ffe30003648042c2dcb0002208000b50a4f34803245c03800040802e3f015d20802a08013070ec8ec803e083e75f000110800608079c90003a4804c01aba40036036fc00024080013702fef880125e04f4008c080019106b2ac800c0807303006e6c800494673400200800aa900bc0c80400800167086ebc80e40805b870004d4801a0800dff022ca0801808012312f79108010080cad900015081c40802e6f05c96880a2080036d0230d481f63332e8023008177b500014881f20800425005314813c1e4674000208006fb41499880961be0cc0012146cc800180faa98001c0286e000080ac3300052,
  0x80230b0d9f90803408003b911e1b8800879adc8010e08011d10018a480520421680012081ba0f00009c812e13c618001e0800b6f08072c803c0804d8303ceb48046090e4df00004880180820047000198806062dd9800724c1ed4002a08121eb0017708078080023307b6608084080107b0028688002117604001008000a70534e480541442640044080115901c0f482c40b8a9c007016e084035002e8c400ea081246d0001e8807886c0d8005e499464005a080c365000858802015c098002808014d5001068800c080001f0d7ca080603253e00006205b24007e08001eb0969d88026081423d00061c802821ff6c002008392e30002bc803401b39c002a0800481428d008012665334000c1384ec00065d1218002c08040250057a080600800e1d15c52080224fabbc00124e3198001a9cd2c400a002a09c000c4639440012,
  0x80033d175ce08002080095f49997c80763b35b00014073198003c0841e9d0000d08024080015d0b417880d6410b5c003e100000b080002b7125a1006604d66c012a344b80036e0800dd500196c8100080493d00a65c82240801319001aec817e14e62000b40801e4f00a428804e19d49c000208002f528d48880120801e07000ea48010215e8c01580800de500b3448012080597b011440803608003a1111ddc802408036af000e248016081f04b000de08002170bf4002e97860000806edd000064b1931801383caed8001e0b3a9c0078d64cdc00540800a8504a03480e6081dda700009880180805fa10037b8802a08005d50025e480a808069b300e9e481060803b890018d881705507480246091146f000014806408165b9000294802c08b564000602f2100034178758006608018eb049adc803601ef90009c0236e80014081f07f00035082f40805713002698800c,
  0x85c9c00640ef8a403260800cfb0108a080060801d7d01edac80040b733c008a14911800060804897000fcc800c08329bd0003fc8048092bc4700000c80060c03180036083087100027c8012033e28005a2ef7ac000c0f7d1c004e0657c0000c4029a8005c08002f901219080300952035000010807608c463900003c80080802b550036a4804008130af0001bc800608009f500b058801e09aa1c0024850464000e0a4be8000a5c42f400020802a4f0028f08094082197900019880c8080005302f498803401c89001100801ab1014830807e9456dc00ae0800b477259a8819c08000652d5e8080f60817e4f000b04824624b56800780808cb10002e88390080758b00c438806008009ad0019c8802c080149f086260807c7ae7b8004804f5d8004a312ebc003a9ac0b000081c2140000c080016f01ead880300846bfd0001b8805a080179b1bfb0c803a,
  0x802c87005614805803e6f4004e1ec8a000200856cb30002e0816029e9e000ce080009d1b335c80460ac0f801e0601698016a863e8400129a9e80004008000b30a950080500e3d20013c0800ae700232883200801279010298801c08005570037b0800608009430852cc802c08000e5347f3c8042107c9800761a7f9c001e0808c1700462080500801ba700b440803408036e9053b988030044988003c08021130b4d80800808072950002308052119a0c005608016a900206080d808016eb005150805e02f78400a4080064117d9c4824a08001c101e04880060800e7500435c80260884121000080802a03adb4002801d3640114080139d006a2c8026081af69000c2881180807ea70010f881a00813531002ae88330c12fc8001608000e509defc80bc522c2c000a080468b013920800c0800f95007b78805a1c728c001a080a2070010a0808408003b3037e88800a8c0eec0008,
  0x80059f019284801e03f30000080207500312080183b273ba48204055ebc00a826a38c00125c4ef000223b082c00300801b3b0051fc802a7fde08003c080020b00a620800e080402b0009dc80700c3ce4001435a854003a0800f2500295880060672e4001ab5cb380016081a32d000b64803208032b70063e880340817a530002108018080042d01cc20800c080199700dea8801e821acc001e032730003638d9b40030282e3400260800101b51698802208008e900c0fc81321203900030a77c3000d41867a80082d0b114015e080023b043418844408004090046c0805203263400500f112c001e08013910253c0806a080144d1f737c8026092560013807c5b001ea33ba6c000c084e2650000cc80241d38bc000e26792000100802429008dc0801a8401f400040eb8240090080015d00b13c805c,
  0x80082157feb881b8906fc8002a045514001208004d50cf1708004508c68000e066f74000a0801ff300436880720805e73025ca4808c08053fb007cfc800a058b78002a15771c01220804609017f9080048e3ab8001e08003052372048578080031d01db9c80cccf802c00580800c2500954c800c0f402c00561f9810004238173400040800a63004c74802a080005906d83080200d10f0001e04b164004e03a958007c0819d6500102080800565a0003a3c120c01b010d88c007a0828297000278804222aefc002a0800869009d008006cdba3c002e05ba880036080ad5f00063c800608329cb0003608044083c2ed0000588070080409100619880146703d0048c08168dd0003888006117b6c005e02b3b00006080068300e304800643bc78001e08000c119cb8480123e5ba80002080130d00c904802a0a55e00052,
  0x8047cb000cec80060cb9b00036080013d010bdc80848eb2bc030c0806c5901176481cc08c8e7500005480140802185002bb4801c0808eb10001d48006080031d08003f500dce100362ffeec001e080cf5f000948800608038dd003b04801e089868f000090800c0a9a8800261a7f1c001e01e2b00024080175d0027e884a2080018d037a64806e06407800640807b77004920805a645ce400803863a4000a08181f90002e880500b10e80036830c14007608191150001e0803008112ed0003008128035b90004e080067f00b4f480600800a39019bdc801808002e300b2e4800c0da8b4000a080009d42b2f8801848dae8000208a4e400405a6e1c00260800e571317e8805208004495d9bf4811c025f7c01d8035a0c0018080e73d000c848062082a08b00006881f208004a3d046d4809a08057a1001f2080aa395474004e01e2900082081591300050481a0080004f08002a1036f7d00ca,
  0x9f27c001208b1f5f000018803c1f797000384e776000180803bcb02db3080662325bc00220800185913da0805adc047c000e08001f316a870809a0800259009c3c80240c3eac00360379080008095768003a064c14001e08000fb0800241032b09008c080ee7b00011080460810d27000dec80cc0803c170007ec800870e11c01a20800bc3169f388732d194e400480800595032c4c8030080c9eb000654800e0422d800060b05cc00a839a2a40006237e8000048c2ea8000c08000ad08000fb1deb6100260812839002fcc8070180000795f31c800c04920c00020858dff00003880720806f610064348096025c58007808005110f65d8801605b914008c01bb84027608011053a8ba880180bf2d8003c080028103f8c0801e064f340028443d0c00140892dc002208037ab004488802a0800053080036d064add00300817a0b00176481260800de501dd4880e6,
  0x4ef00c003e1aade800760de06c003c080001f080050918be7500500800ffb00885480f40801253004aac81da070c0804505e2678004805d10800620818ccd0018d4803a343410003608253d3000444802609c368000608167930000bc800c08015d709f95c801c0825f930008dc8050d072ac0034080249b03e814800e0c9958008aa2368c001008daec000c0800977093bac803e2de4d00012be571c001804147c00244d5a4400366aa138001c0802329000b10800c08190610000a880381a47a80030024f080006292c0c000667bdd000540800469aadbc880f6200e04004024546c0176032b1000a692ef44019a08057af001910844a08001af0cb5e481d41257dc002a0817279000400800a080e96300075c8012080552b0054d880180804b6d0003d88006080017b01b8dc80682185b4005e080046317fa00802a,
  0x8212770000848014084c1c01d8080032b01f55480440800c770022548016aa8098003c080017ba424a0800202098400340800301c9b7fc8062264790006c020c3800a00800be9027ee8801230222c00cc1c7f3400060803ffd0012f0804208107db003ce480d208ab87d00001882ea08004c11eaa1481da996160003a0807d8d012c54801a0801073075938800608040eb00106480100a6b6c01d6081f5230000a08138080944f010490806a080332f006864802a080079f089b98801e082014002608003ad0265008042080316100205c812c208d740088080006d20cb14801805118c0008085cf93000094801c0803871001fa4801e17dae000300801a93033600800211e1e4005e080005908000c70716410050089f600040074fa0005a5d4e3c000c080355100099c801e0801a7d0611e880084ca848008e08010fd06525c800e08e86c1000010809a04ffa400186ac644024c,
  0xfb90400260801c81075a88801035b908001edb057c007ea3608000260807bf10047ec826a08004630d1ba085460a28ee90000148084089a07b000034806601be00006a08002bd04338c802a081133b000948803006d038002a0805a17004c148012080005908003010438010018134790000e0c66db90000048010080279b029f3480061e1158000209cd9401000800bb961ebdc801e08010f30096a8800c08001b7011c108012025f14004a0814107001328808213440c00560802e0d002c08807c080042702235080b62c6e040072083d463000080806a15ec04001259de280110049d3800ba0804bb500051480300801ba70c62ec85a00801f9d010a8c806608340ff000398801c7969b0001408011a7019b88803408030ef0030c080180809e950014d08018080009702b56080722903ac0006cc621000920cdc3c009013945c002408034190173ec80047d1564003c,
  0x495b0021a023a6c0620080285d00f44c800a0800bcb00214880540800d030149a08012081065500018c8002081a357000148803a08028f701c914804808003b35c3c04804a0800623066460802e01c89c0068080015db1d5c4806a05e9e00018080aa6b007fb0800c07d7a8001e0800d130572c4808c36d33c00220e388000080222b0002a0ff43c000420bcd40056080c7ff0001a8802215b33400320313400072080e27500055c802a0801f91003838805a06bedc003c0800049157184804c08011a7006f5480aa08006f702a710818408024df001ed88194080008b0d2ac0810c0209b8013a24b35c0018446444013808049ab00a67c80e41f4f44002e02abd00038080123700118080fa084b10f00030c8008081ab370002b4800a08047e10022f880b4080009502a00080020e8364005807392c003601e8a0005008005c9009bc08046367c440048,
  0xd1e34000a2f6c2800ea194d54012c10000592daee4835609115000d8080a8c100052080a023b02000184e34b0001408528350001e8804c080061707569080f80d9280000a080018508001bb00ebd5001208055f301afb8805a080a423001734814a071700003e080290300421480124d4fe0003c08156bf000398807608077e1001134801e24e4c001a0080065b005d808040080de0b0009008048080002508002f535f9d100140803b8101ecf8800c0800c8304db90804e08008710073dc815c3d38c404924041f80066080020908004cf00bedd0018080689f006d0480301c41c40010024a8c001e08032b3000c00800c080018d00a57880189cb3e8005408001a3023d90801a019ed400220800125027108804208013913e2fa48062566870010e1272640076087d981000078802aa9d16c002a08012b30176a080563d93fc009a0800f250035408074080101f00f4888004080046952f7708140,
  0x800b2320b848807803769801320800503003b0480080800185080021d00ee4d004c9e85240014ce1d4c0028106d4c006608005e7009ee8802608003550738dc801608000590376e080660800025080006154fda50012080f3c10002d080260a98d4000c06c12400720e17d8006c0800b3f008630801e0abebc01b00355cc035808004a30402cc800c08003c711eb9c83f20800fd1025ad881d20843691000414802c0800727b4d36c80426f9ea8002a0800a1f010c84800408003d107e5ac80141d006c002408a8540046a553700018080003508000890b328100120f0e1c004408006650134d4800a1d40c0003604f74c001e080849500433880ae4b372c004808016af00b0f48044080078d015b24800a080048135e110806801c4c001b608051230007e48064033f5400680cab6af00000480a00800167009f6c8018367c8c000e080006104cf7080f60bb534003408921610000b48050,
  0x804483000b8c84e6080762100653881140803be3010e20800403e748002408015c1013710c038c5e220002808002510962d0802c08012712c5648801008000fb09a4e8800c08008c3c65f40803c1d7bb8000837aac8003c0303400058080018d19035080b408002c506bc288002080296f0dcf648070038ba4001404f6c400820824d87000a68806208004553c8c3c800408008a5003d8c8036080026b4e77a08002080107900959c807c4c94dc05960803259006fe880820815fa7000ffc813a0800f4d01a9c0808208005ab061014802a190398005008011830c6188801c080085928daf080360b712c0006,
]

theorem S0 : RSFrame.seg 52065444000000 52065444998510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010014500104400514111455504115455514550455554554515555555555555555555455555554555555555555555550555555555555555555555555551555555554555555555555555554555555555555555555555555555515555555555551555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065443991808 0x0 D0 7677 = true := by decide +kernel

theorem F : RSFrame.finOK 52065444000000 52065445000000 52065444998510 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010010410404104514504514014514100410510400514404104500010014500104400514111455504115455514550455554554515555555555555555555455555554555555555555555550555555555555555555555555551555555554555555555555555554555555555555555555555555555515555555555551555555555555555555555555555555555555555555555555555515555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065444 * 1000000 ≤ n → n < 52065445 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065444000000 52065443991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065444 <= b) (hhi : b < 52065445) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065444 52065445 RSData.cov b hb hlo hhi
