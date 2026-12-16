-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065024
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:32.661832+00:00
-- url     : https://prove2.me/submissions/863d4e2b-1939-4f29-93a4-306c5319f0d7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065024. Every even n in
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
  0x8107ef004d888008080097702fc088016081f23d00086480080e68e400765ef29000189f156000180800f0700585080360801c45000a4480060800b576e317880320802a1d00b774801802bdbc006634b1e8006408000bf0256b08024c890880054083f283000060804e0858ff90000548048097b58f00000c807208005db6ccb1080560b338c00ae0855f6f00009880d60807c8b001e24861e132f60004a09174fd00002c80300834a650001048018037a84002408001cd0eff9c80769e182800180aa4a8008a10703400800240ac000404c53c004209e6e8002c677ba0000c0fe45800402b76e800321cb44c003668dcf80034091d56f000030803012f1500002080099b04bb6c806c0800e7101186c802437018c0006517a80000408014cb0161588006080096b0e145c8008081720700217c8006081def3001390806606f7341546,
  0x80170900214c803a0800b89014a308120080492b03273081085bea2000600800355016da081e00800407479fa0806c0807c1b0011e8811408030d70260a080e6081088b0012dc81183ca4ac000825081c001208017e9133210801e0802c230237bc803a0800f5b0bfa0080c8140a7000360803a2b04daec802408003b30524bc8054118c3c00a001aafc01460816bd3000a888250027858004a0cf574016e298178001c08000a336ed008038080175d22f0f08028080ae610024c08060080019908005cb01518100c211da340030080028d008a2c800a04678800620800fbb0e9aac818a08038b7006cf0800e080036d05f68c80a60804c730047e8801e080063d0047dc8056724de0003408007131ecac8800c8b7e200018929d30002a08001af0ffb7c806c16c8b400020800347050c8080ea08044a5000674810804fdec032e080b3a5002f4081dc0b8f78003c3d81d0007249f70c0052,
  0x80051700867c8038080fc0100014c80403d65fc006e02d010004e0903bc0012080247f0027d0801e044c2c00544ff52c00880dfbfc008602fbf001a20803623032ba48030c9b00400960800a750021608054b79a3800bc080051b00ba4080040caae80086081d66f00056c807e08002e3080041b0173b10004029238001e1a1c0c002408001b1080020900fbdd0008091205500002c802408005d5088ea4807e080c8950003b0801c417d980024754530003e0800b51968d7c80660e67b800b2080007f080008b03cf3d01e208005930084a080a811e8b000400800773003990801a0830c770001cc83a008001e711481c800e080b56f000380802a02305400120801ba7050968800a317f34006008013f300635480380807ea70040b480ba08057070070d08004080161b002c58806e082d8e9000344801884eaac00c4030f3c001a12ae80000408032cf008bf88090020208001a,
  0x8005d5004fd8801c080002f180f9082ac0800fb50378d88038784b3800a008028510060a8804808029e3056a18802008080e7012218801c080008901ba808068080069d430a908024c4fa68003c0802bf9003250803c0808021000ed8800cad28a00028ba861000560801efd0013b48034080035f18324c80e0080619100ac8481c808001250b84848028928e84009608001fd08895080720373ec009e08180e50000b0815c080020b3e244883c00801f75001e28800406a47000260b9bc75000004806434f71c0038081908b000284805e082738b0000908048080006504a400806048954000024b1b3400fa0805e570006d880380802b8d009458800a080232700192c801a080b9cb005f908088080036d08004eb009d81003c48edd800540316e00042080006d21375c806c033dbc0048060f5400446bc3d400720804c1b0004b88024080041900e84080400801391186240804814a2100320031c30021a,
  0xa989b8000c0802195000c40803008005abd2b4a0801699a4ac000277ae3000600818a7500023080126c670c01060800017984540820acf9ccc037a01aaf8003c080049d555440800a05187c0002080572302f0488028080c4370022f88030437ef80038b04728000a080217d003a148056024bd800400800061080006d046069005c182b3002ec020b680020080006d026368800c08075fb000220802401c538001621f26400260805d950009e080069531f400721d78f000360815d250012c48016081a85d001218802c086af0d000040800c08018b308d608802288e33c0018081435d00014480fc0cafbc008074720c002205fbf80006080015102559c804a3d07a800a6080cf6d0015fc83200802777002bb4810098bf1400060800be90012c08078080026b013650801808bc20000e08008a5001e74805408012bf31c3f4803c0801835005b6c804e,
  0xb942400b4046d3400026c40600076125e440392d14550000a1b29dc03b6080bb9d0004908010085d6c50000f08062021de4001e08000d3080061701ac510006029ddc00120a37c0001208017f5006f04802a633dd800480aadf5b000008809c0809917000c80807013e4e0001e489c6c00267d6608001c08b05bb000060800c080024bb74d288018048528004a0ba92c00280a80e9100000c807804d07c005a081b5150016b080f6080127d00509480120802c230b37008048057270002c044978007e01fa8401540374dc049216e2d000d208012fd01ab14801206208800780df068002a07268400120802fb30007e08026097dc01000014806408002810075e48062080158f0018c88006080f863000d548018c8c3a40070080033503537c8014048ea4001228f2a0003c0805afb00c208801e5e7bb4002a,
  0x3d2b4003e080038f03d868812c08005d5002fc084500800e2100266083060800b930192ec800a08001df050d00804226c88c00384de73c000402f0dc001806bb2c00780801247371994803e08022e10014488028080007f080040f0510d90038080017f177c08806c0800425be369080168ec43400840800047080023b052c2d00240858d3900005480422cceb000180807e55000420802a3d64f4000c02b77c000862f804005a0a0cd0001e08020b10009c4820a080045d01aba08268b00790004a10c2740316080019912a17080f2080836900028c80120450e800061a3fbc005208007730349688014080538f002cb080540b89b800760819def000d2c8042a8e5c8002c08040f70016c0800623f234004008020ed00bab480143bf6d4000c080067f006b2c806a03e7600012081673500048c802032da0c000a080009d068718800c077af0008ab26e840078,
  0x800c8312e838808a05436c004404751c00fc0800b15017354809a4d0c400072080becf00126c8002cbaa480018a539b80324080185518f3a080f40569e800565a4e44007202d878001c08000e3014cd080c608035410020dc8018bb122c007456d4e4000a080050301e1088002080022d0800335024cad00040b0eec00c80f00c4012a0800f3145b568805003a718002a0823867000cec8100080022315ec94801e0c86b80050080006164fbb88228b50bc8010208007cd00878c82da059970001404161800400a858800060801763142fbc8008c292840010080928d003f548054081451f0027b480202f9cfc014e08013d5004ed8812801d678001c082a2630000c0801433a82800182bd4b8002459d22000280800fd10d6f5080ba081276300399c803608027b300db3080182703c00066080496901a1b480060800e35724638802a,
  0x801d090007b08038178f4000520807f870001bc80064d45d0001808246cd00036080504d66c000120325b4000c08f5ecd000044804e080029300c5a880480800607008c3880de0816b7d00019c8120080141b002f5480ca080031365e63880c208005a791754c826e08018850043f8815e3baf4c014451aad4006a08046c700ba908002236954002a0805ffb0055188018080059f0a0f8880160802a970006cc800c0c548400a20800827083dc0804e0802c590010d480b60860b7d000058800a082e61900059480260269c800780320f800103a6c08006611360400660800191039ff080a8367fe0002608003fd5021748078269bb40394080015100ab3c80140802ea3004b1c809a080179b0d19a0807240d70c011a06ff4800620dc8ec00e434c1b4005a0464d80012c0b014000409759c00120805cf90003488044080035913e1d080e8216ba0000c,
  0x196810004008dcc1b00003080081cdba0003a080006508000a70288fd0012080259700136880ae092fe4500000c802408037a3021f6c8036080ac27005e9880420802fed03b694830614ba8801dc0800209012170819e08001cf0fd25c816640d50800a232bd7c00620834cff000460809a02c46c00300b32440006081bb69000180800e08085a50002ec800636ee18000a0244740018083297b000204801e03f7f8003e0800e3b0036d480720801085427c88802a0807e010018748082080031d1cec60800ed01a1c007e082eb310000c8801808067e50118e88094408db00044029338003a0800d3d00342c802a0805c7d000d20801e09de54019e08005db057348824e0801ca316f63c820e08002572076f08156080016100bfac818c044484000e03fe90002e089a1b7000084806e0800427b88308801805cb5800061ead44007e01f2a0003008000ad0ff880805201fdf40096,
  0x21e9c00a00800bfb00630c846a5ac428000c070fc00154077058001a01cffc001608016af0056288092034f0c0024080691700149c803c616a44000408001856bd504804808065ff000e4c801208071d1005328802408503410002708038039da0001808120d3002ed0800608028810008d4800a080037302715080080804739000680801e408d84002a278e9000767e279c002a080005908006f1034351009608004b10d45bc8018080405d01784480780aaefc900000c803208029230e4a00801e08004a9139a3c800402492400540800827001e6c80440800fe9002e0485dc83974401c220ee50006c5ced68000a081a42b00086480320250000024080044504dc088010285bb80008019a08000617b54400188b5fa40078080064d02390c800408072f500057c8012080259d0013b0808a080564b01251c802a8d3948001e031bb4000ca048ec0062,
  0x8001c111a274802a9f9ba8000a0307bc00380c02c1300000480b80805bd5001e9c805c04916c00120800623018f08807606f054002c1a6cd40078080224b040274809a080097700ee808038080332f056110807e12ec7400d6bcdcd8008c080023968d95080be0c46a4014a0a59c0034e090cc1f00003c801401e3ac00360857ee7000070801801b4600078119c50005e0802185005f7c80c8080118300649480840800fa104648480103e0cc4002a09403e900001881500804751002ad8802a08010fd002bd480849b4c3c001a082e3a3000068801820ed98003008256bd0000c880d008047fb01c488802c0802a1d0011b0802a0818055001d5c801c24f1a4004408018f50064dc808a087aa8003408006c501a220802a0802e370674348014020944003a08009490abf9080180800ae5021240800e080023900c1b480067afe5800903431d80082080049d397f5c8284,
  0x5417d4000c090524002a092ca8001cbd97500054160c08004408003d791b620802e08034c900045c800211260000042dd03800620b844401ce2b404803280800a39018648805c08011e73231d080300c85d0005a90bb340030080016f080081500db75003a01ad780020080142f010658801c080184d00c750809608007cd002e14800c08000892100848086080050b025160801008014bd001a40801422a2b8002a080067f3b0674804201cdc000544a3de8002808019930112f8808408008594629c0809208008f9006964800408001eb033aec801e0803ab700f858805003b7c8005e384a5c00cc06b40c0032080036d08004e100a60101a2136bcc028803204c021208028310059c880160800d850017ac800e043cc0002208d384001ec23ac00092080227f04156c802402164c00340800f07606edc809c17ba1c000c084b1b100012c80c8,
  0x70f4c00a61f49a0002c080399100b2a8803c05b0d0002436aaa80024d44e8000100800013202560802008006790066e0800601dd1400f408195bb00095480de14c790028a080292100771480046116dc011a08007db33bee08020b504200012080f30b001c84804e0802a6b005da0802e0f942c002404e78c003e0814503002e008060080625f000440804601cd3400f2589850031808005bf4cc3a0802e168714000c08004cf2666648002039608001c20c3d0001e0801c7306d2cc80180800a9f061dac801a0817603001810802802c100000c0805deb001c6880b0080043f00ba8881e6080d42f0006ac821a65662800840c1380001ece481c00148055a4000608008ef0fee708012080066500b3e4816c0800c917b13a4807a0d9f6000e2080150b06776480361de59000300800e096b91f0801e080012512eb8c824c08012df0dd7848044,
  0x80034700f8e8806c08003fbb69b20815808037a3004b70803c1c93a8004608008831bdb24800c08004fd010d94801e07f8480006080011b36980480786ed35401b608588c50001b0816808090070007e0800208009594a6974800a088c5d5000078801e64b32400182944d4001401eb440036096f38005403da20000608020270011cc803604efc800d04015c80002080430f0007cc80de09bcdff00000881780800c610165a8818008011393219d8801408096ef003b908058080169707548080500929b8d000020801e0332740042080005904a3e0804c5e8c1800c807b0c8003c2bce80002e08135890004ec800ea9d308002e080017b08002ab04a755003e080c81d0002f0808808003731167608050669380035815a8f0001e1ea164002412528c002c08011c3014bdc804003081c00142166ac002802b164000e1347e00012349edc0048,
  0x8b6c800aa5e0754001c247dac0024081159300048c80720263a0006e72fc14001e02c8e8000a080033d207834804a0c32e0002808022e5002e5085f0080030502df10802e518e8c0006252cd8006e0e95f4009ca6384401fc082bbc700027c806e23bf600006218174002e263bf8001226706c004801c50c003e085e1ef000098801c04b2d00012096f21700000c801808006bb00350480200a5a9c0060080dd150003d480541ac164001c08000fb0601ec8014220ebc009408b254002a0800d0f016848801e2706cc006e1a16e0006c01b7d8023e08114b9004a9480f807f93c002a074528001c01dcd0001a0802335014734805ecca860004409a9e800162e70040006051420002a8bafc4000e08001150c6790803a11ed7c008a08008290cfa088078,
  0x80685900059c80422ac908007001e8e8000e56a5240022a946b800060800a6f00654c807408008e9cf40f480524a87d000209d38d0000a080ea11000594807201b5e8004210da5400b4d5050401a041ad8403780800b8d7057b480160800e6b152250804a081073f0010b4801e0801d9501a6208004494c58009c0812e0500036080561b3b2c0292069450001a080045d03bc84800a080a9a30085388014ad3e60004e0800ae702c8cc807e08003b908006550096b90004080022d0cd980808a080510b031a4c800ed835f0007e08cbaeb00001480160277980024080ae8b003ae080020801a110128a48016080110b016650806208035ef0013248018038684006c04708c016603adb804b2080023b017234801608017b302c0e880320800821002894803c044f3c00d00a8f9c00a20808c9f000198805a0a1f01900000c8038b10134001e087efd70000288028,
  0x84177900054080920832a29000064800c196d540046235728001e5527d400080800dc733d2a4803cdaddc4003408000950f165c800c08046df0060b4800e080bd350085b88078080012508001c1031b090024080ca25009220821001db4005080557d00068080092f007660802e080007f6ecb5c80265e91c800180772280010080006d08003d70290e900b40bc400002002684000040d8a3800ae40b84c001e144ae00054080141b037548806270e16c003c117e0c001e0320000118112470003008001cf009f30800c082546900007880260820b4f0002d4800c080dc9d000244804035b3a40072a5f6f00090b4675000020a7fcc077a0812c77000d88802e10b0fc00620c2818000606a01c002a0800a8540e688808a0806f610038ec800a3f2f10000c08001eb0701e8801e080186700dc1480080962fad00001c800a0debb80086,
  0x80025f5da4d081e80940ec700002080280800acf00675080ea08000d30800175038bd5000801c8a40072192ab8003a19e3b40102080474b008f7081ce08b32c01340801ab90089e4823806a074001a103928001c0809a13005d90801a0860aff000214800c1bb50c00042a5f3400260947c37000010808408091f3009748807602d7a4007a04467800241d3da00076d59cb4003639df6800420800d3f00338480560838d3100005880b403a370007e0800065080008907cb8d008e068b08002006cd2800ae05d2ec01561de93000c0457fd0004608002ab13826483b401a52c003c01c32c003c080060d1851b4800e0801b5508aa10802804350000320802d1d0028848006080021d09b9b080a8080543b0179c080600800283041d808004080059f07fc98809c08129c700084080300e502000de081a023000204812c0a96d4008608004cf0ef1408100,
  0x800d1f0a99bc81d40800067080048b057ce50020080384b000574801c08001bb00dd34801e080008b09dc208014085f0450001d880160800e2103f0b4806e080187d2517b0801801e7c00090080098f281960809c3b55f800ae080d7cb00010c80d2080011b0216b8806408031c300252080080855aab00005080360d5394000a0800097080067f01d491000e080028706f7cc800a04dca00020051c20002208a0f3300006c800e08332ad0002c0800408000591b8598804e72881400260800e57026e908052080015d0724d483fe062090025808028750d000080480925da300001080721dbdb4007008005a701395c803c080026bb376e4803208001e7062e30800c0800347004888804c0828600066080143b00d85480c20801f750100108046080018d009264805a0373b0003c081aa0700049880146315b0001c0800c110079c88026080cac300292c800c081dc410000c480d039a38c005a08016e501d100802c0803080028080371b0316088114,
  0x8016f9005490802c08000b5026438806c08015d70588e08094080005304dfe88006126924001e08004d5361710801a080448f0016e4804808006a30a9924804e080009d44eb7080525bcfbc0074103c940064044154000e08668a10001a081740f2e58018a61a49c000e02a398006a1345ec008408a88fb00003c8068080c6cb00092c8054c3830c000a0800985004c208020492820007c08030cb002fb880f6080006b08002691823c500027ab0d8035e08021dd044094804e080035901c620800c5b5648007ea5ef4c000e1d7cd0003001d230001608000bf09750c80bc6fb2340042a8822800d60ae2ac0006080028d0b115080925fb5c4010e1241b0004c467c8800860833d9100029c80c408086d10035ac80b40800aab004fec8018024bac0012088238d0000488044080007f08000f102cb01001e048d3c012c0806e8900044c812019c6dc0358,
  0xbb5ec00787bb414000c08029a1000f74807c0800241080032903f66d001e084768000c643a70001880c880003c0800e57041088801a04aaec0054080121f01d40480c4cd22c400c00851c8f00017480420800dd3029fa0818243751c0490185ebc0026080016fa2ffd080040fd1580078229c08009208003d70042048018075d7c00a80800a5722b72480280803cf1002afc8012080015b6b436080aa03738400360800f4302e5a08018019c90002e0818e8f000bdc8026070b28008a0800eb1002d8c80120800305009910804808003fd020e408040080058f05b44080120803f7d00b5d4807a0803835000548801c0801da5013e3080de42234c00060804b43002e688054080153d006a80801290b57402960802735016db080c4039fa8043808007d3005a7880622b5cac0024080d7110030c4802208001af01ca8880542a8ac00014080036d0082d880a208013bb00fdb48022,
  0x8001cf0800257009a8901ae080008b17bd1c802002f9fc0046080015b025e30803203935c00ac5cfb7400440801565009d8480fc64658c0060086907100008c82ac0807f7900109c8054047dac0028093c54003808119a7003794802e080069d1136b8800c98a000001e08001679b7f2480c608008bf82aa7880120801ae30040448054100002fd55fc4810a080265900e27880b408fef9f000010811a080125f05fe9c8052081a8e1000918801a24fab400100809ba7000f0c805a4ab350001e70c6ec0054051f3c002408200f900009c802408000e5080010d05b915002a0801f6701a2088236080e7df0005a482ac08288d300034480100809743000c3c800e0aadb47000008800c0826dc10001f08022080121d342594802aa08048007a0801d350b222c80160cd0980012087c240050091bd2d00001c800a1481a000a809e0700008084f400036088ce4002e11e39800b6039ea40084,
  0x81802b000ad881ec040ed0026204577400080802c2300628c800608111730001d08022051924002075ce9c000a0804b2501ee58810e05a114002c0802db30135bc8018a60cb4008824d2fc0066228af80066080098f0eabf48026539a800090080121d15e7a080cc01c94800401e09a8000808001b100f3e88022046fec00320807e2f003950802802e5c0006021f48000fc08007f705b30880203ca0880060349d38032208095e90042fc802001ab64004e0731380042080035501d3d480fc0210ac03be528d5000501df9f0004008040eb00147080080238c000127699c4001008039bb0171548024081715f0001a48036ba6e88000e08012b51d0b84801607f800000c330678008419986000680350300108080016f07fc0080ca08169ff0000cc8042080007f0a6338805cb4a1f0006c,
  0x64f458004e04e80400020800409031c78804c0e3310002408008a500ac988006080b87500021c80840800be9523c14803e764f18001cc3b88003c808000f120ac10800a080215f050d848018352e0c01160f24800076080007146c9a480b409abb4002601fee0028003a860020c04a5a8002a09326c001e5fc938002205889c001a0816565000ec08040081d3dd000e40801e030dec00060800d4f0e34788042080a2830008ac801e0800115080013d25c6c90050313058003440ec9000aa08019a90017ec808a095fc6d000028818006954800f615fc3400eaaf1698006a08008ad127d348018080881900090c80060800bb7019c0880320804253001e64811208b1fa1000090806c16b1c800024f2cec0004085333300015c800635a7800080395380005aa467040016080008b13a820803c080005904a9288096083d0bb00005481ca,
  0x800923014c58805a0847fff00003c809642d99801700b620290000088220080f56b000888801204518c00b4497604000c68f094003070e84c0068080619d00646c8004156b94000e042490006c08086870109788030864298002a0806ff700062c804608137fb001608805c055ba0003008004a92ca4c0800a01d04c00480803a1f00152480aa08018b902b64880b203b5ec017c031204014a274c78001c07b4200054089a47700001880bc727b8000480a92b0030c13a7e8007e1792fc000a1a47c800421b42240006083e6f500043880440801387037e7080e20849b400120804ecd022c3880c037a8f8004e072b7c002401ad84001a0800971adf510801c02b0f80074081c84300011083c008004550033d080a208009ad00b5f4803a1492080014080076d6bc0308084080035b09f5388022747fb4004e,
  0x8030df00228c80ba080226301d7a8803e607354001208039bf000c888172080144d223d94802c080038b08004a90053e5001c080008b05184c80680800989093c448018080155f31a2e48046663cd8003c08027950104d0806e0e8cf4000a08000b3140e80804a0e57ec007e02f87000485bc2a0000427c40800fe0801e25000ed48100080ed2f001494807208e6a59000048846202d30c0036063bb8008a0827b4500018c801e10fb18005008000292311b8802e08006c50045b4805064b944004c08124c001a188e90006c08765dd000038803c080023b0ee640804c0804d590033a88062081152500034c80ee08001eb009ee8804a08015d7000d04809c0a8d5400d2495ae8001c080079d0f52e0800201dca4002a12cf98006cba4e1002ec080035b05cdd8803cc4c560001e080093506b694801a0ca3d00004080021d01ff388074b442800022080018da2bd6c802a,
  0x80019100a5a880980800bfb29b56880c40800a390e2d1080e40804819001098803e080211300e7048022083c1c900010880086d06e8000a033bac00141e60ec002e08020270d6620800c01a0b800a80800059138a9880607b2a48002408043af000a50804a03be640042a8d6a800f4080817d0009f0810408012b5001558820401df6000700800e5d001440816a2d25b4022e080092b024110815608006f100649c8022a232a0001e08017cb0019ec807e08010a5001848809c0649b0000221357400420800a8b0028e8800408004930059a08084080a8d70014b88054080015d62ab70802a4065b400620537680082125bbc002a0800d0115f180805a2e8aec0014262dd40028080062b35ceec801e08028030ec658804808065fb018e58805a8fce8c002a020e80009208134c300053c834808018371c154c807c356634001e080246701969880060816147000a148048,
  0x8037ab004a648008081005d001dcc800c08018c1016d54804c02b9bc008c8bfccc00ac0e835c0062080011b0e58d0803ca44818001602c3f4001a0802d4907a5d8800611ed14004002e074006842ea7400605cadf4007c083f175000534829408003cb1ca5ec85280800e8f005c6480300802cad0005648020080fe4b00032c800a08827390000488050045428001208005d1021b74806634e0e8000a03bdb40050081d5810002b480160800f2500fb58805008a25b900005880060800edb01a57c803608000b35085b080068e3e4c0082347c40001e047874004a46f3d000121c4b3c0066081dfed000100802e080e0030001a4803e08006b92a7928804c0803cb5047250802a363bac006e080338300866080a00800d3f00186080200800599002860806c080178d1047f880a85a9b1801a41ae930044408595c30002088016080085f0480fc80325583580028,
  0x80344500fee080c60800779021aac800c08004d500a8ec804e080085d01f9a0805a0800a810a03fc8052080157d002f288134a844e0002208051b90003e4801848888c0002050bb80054080258103640080901dd6e0007208185cb001f84862a168028002a0801951004ebc803408008057fdc4c801e0225f00096c89c1c0008147bbc006c2af40400520811a790004c880060801efd000dbc8084081024002c0bb58c004c08001f7014514805a083091d0003c080aa0800de500231480360b13800024071278000a14f67c000e1ee24800c4af5780001815b9d000060800e4b4511f4800c0e6db4006c1b6354005c0803091000e848070095147100000c80cc080628d00f75c837e083966d0002e8810a08033ad0008ec817e08003a1005208804a086216b000164808a01c010002e0ffd2c0006cc685800c88268280004180000b47c5508006,
  0xcb084005408000c10800259140e550022453a98005408016cf070110802a092f10700000c81280804adb019fb4802808004690b47448404087036f0000a480546df2c4006c081989100017c806c29c4f4000408009f700249c80120801ec70437108048719ac000388ce55000e20802e390186cc806c080112d14028c812008018130041648018080a35500039c801a01cbb0001608003770f90e4804401d6b4005a080149904cbf88084060460001008007e17cd280814c080010108001f305cc39005a09b6cc0070089fb5900009c8020080974900770c8004080007f0800199060535002a0800139027fd8800208000d3011a6480b40800049080064104f5bd005a03a888007e1921cc03b8080051b0100a480c2034c780010080005308000f10fe089005a08003e501a00480da1bfb60001829f750001208004b100fc94801675f360001e08016d9097efc802603f09800a008d6a8004804a5f800061472dc000e,
  0x69ed0005603cb2c0016477d3800060dec0c000c083f86f00021c80200e3dc4007e080c0d3001e388070080002908001f73bc56900e03bebf80196080049d009ccc82f00554fc0012080163d003818805e0ec0c4007408014450097f480e40807f5b01009c80485b18b4001608173750000c080140296c800640801565000bd08006082274b00008480200800679002ecc803a08003b902241080ecc141f8010c080074b0035a0809c45e208001806553800620802531029194802208006c500a3508032080096b001e348082081cc7900049881280800a6f01259880183dc3480112023db4009208004070fb480808a8bb3dc0402080036d0befb8800c48a670000408008db0085c8801224c12c002608162ef000488800a2b11b40032081c0ab0000a0800a080486d022fec806e05cd5000ac080009d08001c107e0d900320800f5b0018348010080017f08d0848056a5f4b80042,
  0x8a51f100008c801808006fbbf2c248094825a2c005c0802ff501012c80900800fa3006df4809027a8ec00940800aa904e3cc80c603135000b60822a6b000514804e2144380048082893f0000c8816203337c02c408022e104f01c80a8026d2c00340800b5100bae4806c10bc24000c08004491125fc801e28c15800421a6e7400140c7a0c0042080006b02e718800a0800e2f36120c8068080efdb00216480a60806fe901a5f88128105748019269122c00ca0243c0000e0803bb701d3b48034080023392c0ac80482dba9c000c080152b001b3c803003261c00600801cb5008b448002d7e3d000280800f5b016da0801e02db04000c1c134c0006d763400020095d80017a091927300001c81f0022d04017608046c7014fc080be080102b002214802a0801307008610802a080006d182a848038b52f44002408104990001ac80b40809b510037248046,
  0x80058f00edcc8038642ed4003409a4ac008a095916900001880061e375c00380510f400040a59e400180b667c00360817983000498800208001010bd3ec80cc06c2ec00043914640092087a400034081bf230008e8802605a61400409a22f400260882fc10001408040046d4000560801aa701502c808e080052f0166f880421c458c00140c79f4002a5226c8009a0c660c00620cb60002800812ef500090080d232f5d400f0080009d080017b02a63d01140d08240020bd086c001e080083300d13880580802b3101f878800c01ce30002a0200c40006082a07d00063080321cd94400ae03e7d0007008661d30000308078224460000e0800e9502c8f4802a08005ab0f8c508078080004905654080f008031190366a080c608000c50321dc808e0802965009b28800e081028f00020c801808046c9000a9c80ea080812f00b4b88012,
  0x1f31a8005a0cee3400100437040014078e3c0010084f85b0002f480d807317c002a583cf8002017019800100800ad94a64d8804a083b7fd0004348036080f865000428804608010c900246c800c0800fd1008afc803c08616d30000b4804808004e167d28c8006416610003e080028700913c800a8e8b4000088445b0000a08011c30da7e4805c03dcac004816e13c0060457f6c010602c268043a08088a5003fa480844aeb14006c0d279c00d821838400a6080015b00b8c8805643ea7c004e48cc50000602449c000a080083f0452708006083d75900003c808c0800dff1bf65c80580d0e3c009c107b140036027048002402d210001e0804633000bc4803008001372745248006101a780036067e240140080025f00dfe4834e0dff60033017ab80003a080247d001f8c800867019c0034,
  0x805f7b0009e8803a21788400ae08000d3856a2880aa080032b00af5480541234cc01bc0b08cc014a080089b006620804e0e8c24004e0805aa90005a884f802db1800c008733800420800b230096bc800a0bdde0000608001010215c4804e080213510bf18802a0800f290db9248012356640007e85fe540018080033500fb348012301a100068204e20000a08004690085748008080340f000734800a0801d87012af88002085b34004c34254c004e9aad9001220805dc101be2480de0800167075170801c0801f0f008ec8807208097f7006f3c80c075120c003208013492436d0801e18448c002e080002b08001153a7b690048050dd8029008004633e41488016210ad401d008057c5000bd4801c080833300156c802a9e4f9000180800f6701206080600800257080066500612101320809fb3000474806e080079f004f60816c0521b800060822cd90005dc807817901c0002,
  0x37567c001e080854b0056688076ccdaac001a02444800b4080181d0049d0802408026dd000898812066f3e803120537ec027a083c3fd000090803e0802da9015af48040081f4c9000f5480120800455626c108014080b280030080082301380880121cfccc003c0a0c0c00044d5eb4001e08002390832f8800c080277f035a30807e07038c001808050ed03903c80300287ac001a1ce190023e1832f40012080176300d8908020020e30003a4b684c006e04c2200046080047f021b4c8018096f5400a42e09540598080246700189c80480e46b40012044a48000eaa947c00940800199120bac807402039c0006080010d247880800603b8e4000a08016751c6560801e0591b4008c081c26d000c9481061ef300000208bc49b000034803a080043f05d648806e080f76300081480100804945006b4c803608010b10020a08014,
  0xc80b77000004801012555c0050080092f311b0486c0080337f01ec3480280800305061d1c802a180000d080006b2557b100140801549003d188004080015b62fb2080120a464c000c0800c0731f374800e08001b71cb1488052083c05b0001a4806c08004557d34b4807e081a8ff001e908072082c6c50002dc803c0442d4000e080006d0800175046a99001009c63d9000018800e01aaec0034082bd93000054803808000a30c09a480b832b5b4004e080555b0268c8802008017e9018988803c08004fd0066408076206b5c0114222174067e9a335000f00800bb90249f0808c09fcb8001608000c74c55c4801e0800c41018b10802607d6cc00183fb44c003029969c000603749800cc08018d900b4d0803c080e01d000a888064080011b080035904be71008c0c3e6800280453d80056158c0c0016108330000c080061700274880120805989004344800208f1615000010808e1ae6740044163edc006c,
  0x9585ec000408026d5005ea4803e080021d094610801201cf7c006408003df080040700a735001808000c70ed5648026080246b003a48820208000d3105d5c82886b468400ce03ed6801780810073000be8811408000bf0819c0805a08000ad08001bb0e35bd00440800277018eb4804208000a302d800807c0807a93000558805c08efd0009608002951b4694805e08005270036a8800818d228000a43cb240044080011b025c4c8004081372900075c8056080059300278880ae0800ce304eff48064077b4400d8081952b0010a481408b3db4010808005110107a4821608022310008d880280804879001e18803808357ef00006880400800f07007e78811c0800053210100819c0830b21000108805003f398001c09ea300026080733d0030d480e808316670001748006086a20b00013880360800dd50404c4806208062ad001478801c080451304ad6080c80808209009d108088080028d03bac080300801d09001320800c071bc800500b4ce37000008805a,
  0x8001c915cd6880360807b19000d14801e08019a30022208006080084102d924802a08048b9003780809808008dd00259080280802c35005100800e024efc00700800463b3b62c81763c7ee8002e08124b50005648002080013708007e100d83900600886d6d0000688060961c78003608192d300046c800408005bf012234802408010f1001e6c801e019bc00060080017f331380804e04371c00440976c87000014801e080146b0092e080840801093006ad880a009b23800fc080038f08006fd0082e1018c08000df06cc78842c129a50008613768c005a08027d1009eb080121e32140012080078b01944880220817015000264807e0803f8b05e7288002080f859002ef4801c080531d00ce1c800608446e900012080560821b9b00051480160801bc51ed0c8808a08003b3690a8c802c0bb6f400b471e1140012206ab00042080afab0005e4803608e84c30000208006374b2400e80801d6900378c802008183bb0000c480120653600036,
  0x8006499e13b4801eaf99b00078080013d08001a3072ae10020088636b000020805a148ed4015a168ca800a401ff1001b4080011bc99708815e08002a1015d9c807c080006d4d649c8044207ebc000a082b0e50003a8804e048ef400fc0803b1100129c814010312c002a08dd9000401fb45000320800d130013b4802260e088005a080e1f70057848024083b2190003e480060800047033d20800e04e86c00160317b800c80840a59000118800c094955d000010818c052028048c7d78c0009402a648001e080035b00882c802608721610000b0806a08042890178148032a45708001e080017b01cf6c8010abcda4004408f41ed00001c80702a71dc00120e77b00042088bd0f0000548056080010d0678408040265140000e1ada84001608066410064c88018081bfb50001f880ae03ee8c0086617a20017a08026ad027574851c08033a10894d48016,
  0x800b5100191c810c1f16ac00660802f0500f918803808004a9003d588018080227300096886dc21e040005c080095f079bf88034080020908003730146a10008080058f0055f08040b609d0001e2a5c3400260519e8001c2e8c90000e5ca23c006a080035f2083208008080c941000f1080640801e4f17ea28804801b0a8003c4f30800032531f74000c6d5a04001c19305c00080c850c005208000c7012048811081d9580096086371500002c803008004c7107d2c80160801393001ec08074171d4800900802f09002db882400802b6f0080a8832a08047fb02068c800408012af0067148048080028d0a4ae4800e4b385000520800259378ad4801e080009d0246308036080137b0018e4802c04241c0016021a20003008006a11a4d80802a0a46dc000e9a8d10004008013f905d450802a020184003608002f5080033b0068d100a808008273eef8080442f5eb80016,
  0x3e47a400620804261023da080340801271021498803608007575de22c8054080011500cbc4800208085a50050608042895e2c01240779c400bc08013eb07e98c810c080035902c9dc82d2080438d0429a0808a01d0cc01960e3460007e0804cfd017ebc803e08155d500173880120801f75101a4480460804c0d00eda8803614a954000e846c10006409532800140801b2f0034c0809008065c50005e0801c08007c9006f1880020801c09002f7480480850da300002c801c09b4fdf00000c805a047f580006085295d0001448128080298701402c817a08019cf0218d881ae05cc6401b608548ed0000f0812e02917400840801acf000b8c804c13851c005c0806073002da48024bd07fc012c0809a0f00146c80061001f00024085416d0000c8800c0806dcf00f710800a08048f7008c1c80127f6bd8000808001b13890f880400808981003708801208001c9d4a95480187e012c00a803ccb40014,
  0x80027701ad00803c080332b0005e8802c66d430003a01a70c00320878fd10000c88012155a64002a06f5e00012080a56d00022c8040080028d0800565006c9d001e0809ebd006c0080080800ad90022108078848500008408c1ed700008882400815e210001d882fa080836f00053c800c11bb1c002e089c84500009080b4080018d00e148800c0802dc509d710804a26bacc006a080078d128568803635cebc00240800347065b4480140801dc5046654803a166ed8002010d498000a0791940002080360701ad80802822c17000f008007f7008e5080421c60a400029d3028001208008e90d877c805e1147c8000c7efe1001020800137080024103a9d5001e081e54700057080e40804e0b0124f8806c0761d00096028e6c01740800fa700387c80860843e010001708040021d5000540802e0300d7b88008080065b0a13d88036084dfc004208000bf1552e8801e08023950159648004,
  0x80bd9d000144803e01c4a80046080068300db9c802c080021d07ae6481d40c05fc02740803325006c84801eb4f438001e08004270284c48036affc5000300802da10010b08026091fb4001802fcfc004e879098004c7a24a0004a080033b03df0c81f60803eff01bae081dc08002c508005e70099e9000c51d090003a0801bf700729c802a08027b90d19b88020080136d00f818801e6eb1b4004e08000ef080016f15d9f100820800cb500dfec801e52437000780f0600002abe64340036d16ac0010a08009ad002f54806a08000f101bfa8800e0e479400b82eb9e4001808c8bc004405210c00520803e410132308174080081503c22883de5f1a44016e080007f0800301079951008a08004a916e36c805c08001a505062c8012055c00002808d5f35000030801408241800240800b158a5240807c0800167080033d056329001e080010f8da884802c0801a3f007fdc80120ade300148,
  0x5a331000280801dc50d9c20805c019e3803ac080013901e2d081b2080ae130001ac80d011c3ac0002035a580102080045500425c8010080bd8f002cac805c081c69300094c80d0080020b1ac48480aeb8a6700080059510001615e214007acca730002e08015c512c21c8090024834003608f5c8001a080071f3f58b480040807dbf0001d4805008000c70265b480040865dc100015c800c2436cc001a08003d10070a880120800e8700109c8036027e0800a84c2fe802200800cbb3c8aa881a408003550543f0825203318c000c0803899000474802c0808ba30014ec802404e19c0012027c7000185f7ce000060806d2700037c80420ae41000540800b1105cc08806402dba00014048cc800c40800c250019b080e613934c00044611cc000e49eb80001208001b708002ef050e9d0072080015155fdd8803007e95800280808a6d0042d88042,
  0x139eb4002008002a5c8941c800a08163330002b8803227a73c003008017c902be5c802a1529f0003c0801e8900a7688036081a4b3001174804608000fb08001333e4ba1000e09d6c400526004e000561e19dc017416b25c01c0081991900021c803e084a8c90000b0801619ff2c00060800ce5002b98802c01df000018042f10005e08005930d04f48032080044501aa508070080146b00b3708132080110501ee4c802ca9148c01ea1f05c00032080bae3001c1c80220838143000108813811c358017c080197907675080a20845121000034817209ee6800c808045a30016b8800c0803d9d0296608036080c99d005fcc8010080004908db04806c080a931002c0480620818e590002088046080010f0912e48018097721500000c804a0407a800220800059046ee4801a03fcb000640274f8000210615c004608012371fe25880a23be53c000c0b475c001e0ac6800068,
  0x298c80038091def50000388054080118d0b25d080480b6da0007027d14000440e2e28000408000b508001250182110080095630700001080be0801c2b037cd480de033fd8002c08004fd027c20803626977c00b408080ff000be4800608057610101c0804208052ff02d0c4809a08000d301747880b00801145004e58834271b80400820804d8100d86080180800d2d002b50804808007ed4c73a08054080032b00e238809c080023b00f48080500803be1033920800ad0a07c00420813919002328804e067d4c001a0838e1b000058801e08007eb7082ec80a80484340028080e1430017c4804e08042b500c3008020813ac0004e0803167014014801808ce5400a0080434f004f44809039852c00020800edb097f90805408001fd023b48807e0800a9f005a6480040800053080010d035d6d0038080198100256c801208000a30f6bf080788d722001a8109d1002300263f00076080002508002e7315b65007208003ad1051208012,
  0x1310a4012c081ac350000ec819c6973ec001e08001f3024768803010001df04bf188026082a14003c5b313c00160800641b78c28804404a150004608024f704a31c80fc06dc5c01aa0803055014088807202fafc00780805ca7000444831e08003c70172c8800e0800281080064700628d0006080009d0800107032b4100180971dd300001080720818253002884800c0956f7700001480c60803d33000ad8800c08009890019f082340809fb300047880e408043a9013540801608010f102573480062f35c80030080085d2a2b3880020801421001d2480ae080055d10dfc88022080084106609c806e08001d316bd2880f417784000bcc4f018001c080003d29f670808c33ad9800520804b8502a9cc824c070fec0014092590500002c8010082e00100023480d2080e323001830800e044474011803a104008408018fd00099c812c05b11c011c08007130064ac8030081a80d001484804c0a9b54007a08001e782e880801c,
  0x80ab0b000708805a0800305080044900d0d5002c080013708002cf0962fd0012080aa95001258800c040030001e08071cb00b7c480fa08006230567608054084653d0000a880840e745000142ecb3800640800977001a40800208013930069bc8096170530020a081ad31000c3480b48c7de4000a0802d4d02700080780800bdd8b1b5080380800773008f2080d00f2100001e12f234006e10c9d8005208004cf7969a4800c08098e300093c8066080028110f6e080120c315c009208006df0072f880660dc9c402340800b6f00efbc81620804e8b008620808eb0daec001e08000830f1608803c080049dbcee908008080e4000040800295009a08801a14bf940010080298f06ab0c80cc72972c00ae0803b7100c45081920803a6700144c80300c6bf4004221afc800140800a67007cc080cc081188d00026880c408002a1017220809c080010f01177880f808043f100a478802ad52fec014a1e54d0004e,
  0x8047b1000740800408089ff000dc88020022948009a165e9400688c28f4001608002bd00f70880080805ad3000ec880280841c4d00004880427e986400440887bc00420e54a8001001e13800262aa994000c08098f5001604809033ccf4004c0803b03000da4803045c564009c081e3550004448092081c7c900022087260665cc00400ad01c0020d9a9a4002825bcb40002080109d006c80801e080031d10e824800c2dfb440006086c57b0000a080400819a3b0007e08006bce1ac00b402eaf40036088499b0000c0802430ee68001e0bcebc002a080008310e7c8801408085db00fac0804608313d300051c80d808008ad002004800e0805bd5000328804203b98c007e0803ba7001498805e45b9f4004a080707501e328808a0dbb3c003a080042d0037b08540041310008c080389900a388803008011270e95e880941a5530000c,
  0x27d9f400040210b40056080263b009ce080820e487c002608023d5006b9080dc080078b0616f8806e0262340022087c23700004880e40800641007530817c05bb08001e0800a3d00eefc80580a1c35b00000c8132c3e6e8004244eb84042c0800d3f39837c8090080098500348c800646d2200014190b98005495cb90003008004cf3f6fb0804e41944400420802683038150804208000c10763cc8094080cef5004944801eb6f088004a0b84ec005a02e66000480834ed70000b08018081b0110000e0805e080082707bfb4801208000c705208080fe082ac250000bc80040800359014124801aa22708006a08270a70000b4802008007132a2aa4802408033b90265c4814a071498001008005ab105318800608003b90194c482960800cfb00b20084302c50e000740800a21004da880dc307500002a0406bc00660b25600026b64ba4000a1b0d800020,
  0x3ff2400024080085101c60880540800ce500eeb083fc9728e8002a0d488c00720823e00030108540001e081c85b0002ac80740804a6b001ec4804231a4c80030033398000c08000c10529a0801e0851ccb00034c807c0810d23000e34811409bff3d00000c802608c1dcf0000588016080017b02cd3c80e6026c800036081941b0008a480f0080037700649c80b85ea8ec006208000d308001370bef01001e08a1dd90000dc80040791dc003c0800cb3648b1c801a5f16d0004e080269f0a4a0480d209d970005208011c300657c813a0800fbb01bc9880dc081867900030080da080753d00886480307f9f54003c08038c5001054801c080098f004af480fe256dc0001608002f500ef94803008024c5001a4c80085cf2240016052278003c0800617145b0083b608f83402460af11bd0000088006080881f0018ec80281a72dc00140800853009524803c1fd77c00340807b4f00e3ac8008,
  0x8006fb01fd9c805808000352c84dc804a080d3a50049f0816e0800593003e0c806608001a3080031300a079029e0bf1e400aa0800cbb011eb8806602d994000a0808281002388800c08000430952808042080071f0084e4804a3537c8004e080f27700118c803a080715f00b478822838dbe8014603b4f4003c08485f9000214800408075fb008f4c80320815ddb002ca8802e080d1950002c48024394c44000826c96c009caf351c002e08009c701cef0803c050ad80014024e90004c080ac61005c58803e0dcf9c0256078ff0000c08006f7a71948807408002a107d6f08060080f0e3001570803c146138017808048cd0347888026d22c0c00520800cfb7a1228804e0271ec002c0831c7900005c803408000b31d316c801e0801f490933c0803208000f101125480060805b0f000730814a058afc003a081d8390000a882cc83f990006c0fb788001e0805afd007b44800c216e540022,
  0x81a1e30003ac817e391d10007e080118d0010748072080892300b430808c02e44800640819b170018f080d40a008bb000008809008007d30096e8809a080e6570004a4802602c858003609b864000408019330017dc800608d0bad000018807e08001df00b9dc801ea2d23000900f999000aa0b2a74001808091db003f8c811e0800989151410819a080160714065c803a08957cd0000d8806e6d168c003408101ff003aa4809277b780004808000352a547080b406765803ca71562c00980800cfb017194804202774000184f831000400800b11006a50800608000c1017f4c8018159d14005006280c00220800b99046110800cd4fc2800440800f0b47de30802806438000b608aa96300004c80460807e9d00aa88803608004e145eea48330074f4c000e080092f0d30a080ac0838659000078803001e37800143445c00018080128f36b57080106fb370003e,
  0x7c4de4002c08003f50234d48016080028d09a650802a080042504aae48008419e0c003408027d1003d5c800607bac8000e062474004e9e14c0010275daec00a008002c5005a6c813208150f1000af8803204a57c006a4fe2a0000808002e768e270804cab304800144831f000060801b6b044264812a911bb0008ca9fbb8005e32c0dc003e176360000401e88800fc118e60006601d88c00741b629c0376080179b0144c0800e18ad0c000608024af0008a88040380148000208058f900adfc801c08020ed00f33c802a08008692b969880262210ec00043ee92c005a02cd000062080055100427c80480800265a7e304806c0803eb9003994806608002933ba56881c2cb8174028208031ed038380802e185484000c6edeac00020805a1100404880280d3d28006c0800ceb00ab60801e0800d69006bf480bc,
  0x80a7ab001eb881dad3bf64006a8a3930003608412c00fe080a427000518801678cedc00360856aa7000330802008004271be1d0805408013df10eda88028031698003808ad18003a0800a2135322c80b60a2148003a0801381001d7c808c14be2c01380800db701825483521bfcd8004ed4facc001e0226b0000608027950208a4804e41b6380128080351706b4f8807e0801ce1010514815c080106900227c80fa2a6870003c0e9bf8001a080ff0d000944800c0806b23009394801c01bdd40002080af2b002cb08066019d240012080064900e060815c0802f750007b8800a0800b2d0016a4802008003fd044b9c8028080009703f5348008080913d0090ac80100800c770013a480067f41a8006c0800067058050804a08023290011ec802801d03400620800e210093f880640800013140a0083f26a0e64013008023270129fc802c25672c001888220c0070,
  0x11bc20000c1092a8008a099571300000c8108080869900171c80309778a40054406854003c05dce40086080052f003ec8809a020ab400502a785c001208008ef004a6080dc080106900d638804ac40214011491560400d224d2b800e85d5ec80060082f713000558802a197ea400f208014e7014d4081fe044a4c00e2212e80013aa116ec001ca37154002a02dd80003e10b974008a09ed5d100001080120800ad900422c8018080101f00958c80402007fc0054080026500999c802a080033b004fe08006080085f01be04803002823c001a0ae580005a0800de5001094803008018a7007f3c804c0811bc700375c81749bbeb4028401ad7c0010080169f00120c801229aba0001806a8f0001252b3cc00020800bcb013838802a083fbd50003ec805e130ab800aa2c390c005e08000e90562c88098,
  0x3f90c028a0800959063d60800ad7e9a40074080871f0004dc816c080135700183c8050080787900aa848100027324002608003d1012a60801c080135d12b9e88002218614008a54317000180802dc50183e0804ebe7c44008802e14c0042080004708004b109f2d10068020860009008c68e30000408016088ecaf000054806c33c81c00248d85bc0018080059901b414809c0807f4300a86c80d20800151069a38844c08000bf080033b039b51001602682c0014080010f09176cc00405b7c4001ad0f340002208002f9017fdc806e08d49ff000020802408002c50773a880960800745b7e314802a08023bf0a406880960800fa103af6c8078080035500ceec80c00809ef5005084808a0215a8000c080007f08001b1031cd100400802c41000c90803c080018502e638800c08001bb018d80802a086a8550000248032047e18005a08ac64500005c83ae512f1800120d1d2c00b4081fac500154c800c2cbfc4009a,
  0x54e4805763e224c000a0806bbf002748811408000f11282b080120803d7900a47c80504228dc00280c4b24007a0894e8000408009710fa9e080061fd9f400080f4e4c00840805f7b0011748024a3c76c00c00806b27013a3c808e6161b80054080456100045080a40864789000068801e0800f95041fcc801e0801bd7000df0803c0804bb5001078802408001070b7c70803c423ff80034080374900069080c608035dd00fe94800e082ad5d0000b880100da0880072161d9c006e06fb7803520d3944007e08036ad009798801a0236bc00120801b7f0709f080a8162b0002bc3b6d48004e9550d4003c08002770800427005c35000e0800c11173818800c08017b91daac0801c0802bfd000588803e080004f08000a705311d00722335b8002a0812f79000e2480940800043080008b04f195004a080021d00c2c8803abffbbc005450af54000e08016f9005260819c080556f0019c8817a,
  0x47d1000520807fc90002ac8212ab18f801ec09fca470000108024080016f0e7ec8803a364d34000e0801f01000fe880b40b2fd0004c08010f103f708804807fb48000220cd5c0012065a400082080018508003a1035035006c2b605c0038053fcc003a08ad8000120800a3100a2e4802a081534d000d3880482d1a28003002c208007a087010f00005c8004080230300162c80b6b056d0006c080296500071880180394e80196200eec074008041cb0003dc80402251bc001a080038f00d2f8801078cbe8002c050770000a0ccffc00120800cb5026f58803006466800360b5e540038036394004e080c019009dc0807e0800bb71bf674801c09bfdbd00000c801abb272800660800d3d00beb48022176238005604ba3c00661aa250002a512bf4004c0801999003264803e36321800580801fe70019c88050,
  0x53e6180052019ddc000e080789500045880d80c24c8007258439c008218594002cc080013d0febe8830c0804e85023e708010087cce10000f0801208082d50003248014081d4b90000ec80160804c5500e088806e08015cd000a3c806c0c35d40052080a1ed008520801208060230190bc80d4080024104c70c801e0800df30117888076b3742c00e0080ed650016c4801608005110840c0801208047a502c9f480500802f050080cc802e1bd26000ae0806ff100f18c8096080014b876a08801408dd70000a2d3c84006c98592c00a80804c6100bb2c80860855ee30000f880f0080071f50072880d86b8c7801a8036f18002a01aa6c001e0803a79002d1880180800b7b017d48800c08003df0bcd90808408001b101bc78800612bf1c0050083bc8d0005bc800c08005c908e24c800a0804b25015bd0805402962800a8662598003c033f60001a0809203008adc80900812121000824822e,
  0x806ca10042a88006405b6400180807993016c8c80420809e47000528805a624c9c004a080050b25d380804e2bd7f4000aa74e10003c06598800261122a400180802d49042e44804608123470001b080180d60200122082619b00014c801608001190928b0803608030d7000a7480380800a5702d44c800c080149f055d7480dc056454004404243c007608005cf00edf0803608002dd010cbc8006081167d0002b8800605aa2c008a080010f015168807808057230016c881140801aab00222080480804937000a508078177d20053430ee98008a0804fa50017ac803c12663c001402c3e400c077b9b4000a08007eb009930803e0227fc004e9019a8000c08009778e768080060800b7b13f81c80360926151000038807c0c8fd0003c08001fd6cc738803c080008302dde080780817bd900015081a609f5377000014801608000a3080033b0dc0f90020080064d002a38801e04af5c0012,
  0x800fad112f80801a03376c001e08008f9311e30801208107ab0000f4800c063a1c0004501bf4002a4b9fd80014641770004008007d31bc9308026080d199000904800a08019cf000c90804e08003371b25748032080005908c6908030020a50001608006cd48e964807203ae0000f808039a1007cd080700808b0900513082362e1d14026ed799b802f608022910201d4808e0800185a688a080b663012400042eedbc001a0801cb5001b28803608030ef00151c800c61b41c0028140fdc002a1a2d700020080463300881080220801c19011eec800608002dd10f3808024084155d000078804a07c784003023629c002432f04400ae83b1e00010080017b0592808006076824009011163c0212080fef5004090803650069c002a11cb1000760a860c008a08000138cc2b0849a08050d501347480cc0239540042084c4170001a0804c,
  0x80083f001c4482720800e59037078805a081adf50002e4804e050fa8002a080018dc9b24c80181c8d8400ae08006bb00371880240800883004f40800a080ef4500014480180808ed30002dc801808342df0008c480020802b9700114880b80802273000828800e080c1810029ec801c06c174000e256888025c0805e210100b0807808adc330000c0800c01b288001408005d1016a80809a080a40f0023f48060080015107c95c806e031d300180022cd0013079323002360c03a400d0080013707dbd4801a143b70007c3bb21800807bdfb800480e73e8000c08084910109308088080026b08006a300a32100141b40b800484cc7f800660800be107ac84802208004270042d880360eba7c00a80570e4003c2a77f4001e09526800140813a6900050080360c60bf700000481c808024d901a9b4805208002ef08004d5009361021c031f9800e60803e870447448304080180711a0fc80ea,
  0x80070904ebb8800c1f5990008a080c0d900758480c671bbf0001404b938003a0801cc9000e04803238e1f0001608005570132cc803e0800611002938802e0dfa1c001409d70c00540800a63006ea4800c0804fdb009eec8046080007f0f0cd8803c080146f323b20804201c9bc008404e92400ec112ffc001e17038000ac080124701114881ec34b81005fc03240800060b0b6c000a08000b315655880267e9694001e019db000460320c40024080047f4f3fec80360800827be30b080566b4d9400100315240050064b2c00125dfbe0009a1135bc004428b004001208012cd000d00800c080021d00fed8805e08003fb03501c803c3de81c001a080824500c580800c0801a7b0037488084b22920002e080a0d90013ec8036080023901aad8800611574c024c402dd40114080016714525481b20800a970dbc8880a6,
  0x582ee00004d3f9f80042119e44005a0801aff0052208054080008908003130efdd9007aadcbc400c46edf84000201f52800123c8f84003a4bca200066923e5c002008010f316b094800a02484000244f7c8800386a8c3800180800c6d0036e88066302d5c00fa082c41900007883d4080109d053e30801e2db98c00462fb09800b4318e400062080bd0d00370c819e0808a5b009040806a02dd14004808114dd00021c8036091dd0005008011ab00157081d20b8d1c00080809991001a3c803c020efc00280800fa700c87c80180834f5500008480060800409043d5880360804d810016a4806008006230049ec800208004253a4378800c3b6b10000c0802a73003508800a13f20c00e40803173001344803e23f36007742b54e800660801d75000a4c800a08064ab004c08805a1d019c00060800a6f002328800c08127a90000c0803c,
  0x79f64009608019cf1615d8803a0800647003dd4801a08006830052c0801008321c50000608158096eb6f000010824006691000060800dd50038cc804e0903d93000038802208083e700480c805a080026901a730816a0806e150004dc807608005f30800869002eb102e408008e903ce1880820802f270395348006081dd770001388032080724300574c8016086e1eb000078803c080017b0c3ff080180801541058f80804e080022d23efbc8014081556f0006948028080035f05c034800808027a70a4524801c04335c00180444fc001a5d45400016080159b000bf480540803923009054801408029ed001f3c81620800de50db800803c080097101dbe8802e0ab8ac001e0b9a90005a437f940006080316700e79080a40816a810011d8804e2bc40c00462e1f40003e5d8d5c000a15573001ac0a95dad000008856e1776fc0012469b7800020800cfb1b9884802e080013708006f700ed79002a3352d400147327c4004e,
  0x16a9700024080098f005718801e33755400564f54c00004da9538006e0806c19000e6c805e2a5220000c0ca0f80002080023903572c802808200b30002dc800808008ef8cb93c807208000c7080017501ba410040a8b7c000020816add00123480540800305010d0c8012263210003022655000820801f7503870c805c039a3c01060298980132080001f08002f91f845d05e40804879007a2c801874d1e4001c08451fd00003c800e080043f0142b880100a59d8001e08002f503fad480027ff3a8005201a6f40108080194500225c80060801613003468801a0804219001964801642b4d800300800d55068da8800c080b4f70002a08080268ea000ac098422b000018800c0270f0001a096ca9b000014802a06e7c8003c0fc050000602ac1c0004080022313c23c801a080cc23006cb8802a080062b0080848052062c1000607493d0009614442c0038,
  0xf215c000a0802185019a28806e080959b001d74800c0817c630000ec802a8a60500006080cee700337c801608052c901e948803c08007273cb6a0800c080452b03aa58805408016eb011ca0803608000b508001cf02a99d0206080035918189880c60800e4b002e3c81d2378c180080080095f002d08803a080079fc7a844819a2b313003060800191012f4c8072084bdcd0003a08034080475d002e68800204ffcc0042222df0005a080118d00179c80040800101018564803c02a41400020802e0109b498804c08020690844e080321b187c002a080016f00b488808e080227f04f62c8030080e9ef000aa48026080058f007b2080460800fa3003ad4801801fcbc0072bbc500005a08664c048e0800acf3296b0809a0802fe70020dc831a08108af00411880840ffac00006032f1400960800805002f0880225749d40024080095f001f2c801e04b3c0008c08c1819000028800a080008308007ed02aa4500021775900010,
  0xe4c20000a223a7c005a080020902c238801e080052f01431c800e081698d002b4080cc68366800762b749c007201a328003208004d50142c48082102d50000608021dd0227f4807a056bf00082080031308004cf01044d00d808001b101662c803208028510014d880160800e750176c4806e028870003a0801c8d00150c80720801b4f001ff8818801d9f800a0080d0c10001c881160706cc02e00a056e700000c821209c1280004080ed950032d08008080043f043d00800c045188001c36e6100012080132d0026f4800c080002908002e30d0aad00140810a0f00508c8018080326f007da4801e0800a99024b608022080228700755480200800053080009d04789d40ae367600007c08a1a0d0000d880381b2d88029e2ee69c019408026590012ec803408130cf000dd4801e08001150101d0808a080247d002fac83da066b38002e0800acf7103f4803e08000670832f0805a0800335054f6480a608003e50102308002,
  0xc3bd80002808512b9000210801e09dee400380800b6f0022ac80340808e730003848008083f92f00043c8028022cec00b60800679a97270804e080ea4d00261480043af6bc0020087a9400cc1382a4008e08005d500868880200805e69000e08802814a9180098048d4802c210000431c5d2c800c08047e100fa448026080085d252dd0817a01c94c00280801e2f0113348006073a40000808003fb080045d00be3100a80801529184ca080040805705000a988026082f77f000184805206d00801040a53e002c20c7f7400e0ac7aac00ba0349180018064d7800ba7fa9cc0036042e480012034e44000a0801d210133e08048080bd170035d0800e08026d5004edc802808020110a62b4803608003a904bdf8800208016a900859c8028080f88d00330c80a4020284012408006f100899481e8080648d001bd4802a9a5970000403b5c801020931c8300000c8002,
  0x8021af00958080a008635a70000c080080f739000480bf1e0001c08006b9004878801208000470a5dd4801e082789b00016880300800a6147e6c880720c2634006edac9f800dcaf59f000b4080132704c66880326cd39400120cddc0004e0412c4001e0804b6500653880540800107080030101bd4100700566a0019e08002f5063654857e0800329a47a48801e3b989c0010080035503096c8054046164003208003cb0e57c0800428a38800060801e7100314480440803745012014801c01c8540014c11bb4001805c0740060080070900c094803608dbd8000408001911aa2a0801a04597c00421bb4f801301def38001e29c8d4007408cf269000064822008004453457a481e0373adc0068788b0c01f03d94f401500b5fa40002228b90005a0800a3d006314806a0800359008f28806808014e30081e88006080095f7aac8c8036,
  0x79de8002c080566b0006b080220801dd7001a648044080dd9b00017c802a080010103bf3080127fabac000a080043f09715881040aa9b0004e3b7934003411cf4c00c00815c41000aec810a0cc11800c00800ce300ec18866c06c920001208002ab010474802a0802beb00848880100d93c8003208029470106e4800c05af34001608002950127e0801a1804fc006408000a7020904801807a154006208000f113ecd080280801d630025208014058d78000a0800b111bd68c802a080015d05cc70803c0811ef3001ff8800808004071af498802e081016b005b74802c08322550003bc801023e14c0050903d6c00160851785000078805402d900003c08307c7000498806c0b71500024080a3210001c8805a02e0d4004a0808047000b608048080958f00c0508240108650043c60b298000e0800e5700911c8004080005308000890ebdc5001e0800119011a78801e08007f7004e54803e,
  0x8003d700cf5c8016080065500b5c880380800bdd3c3638800cb597c005e206d51c0046080116305dc90801a9b410c00940810c4f0001148006d1abe8001e0800c770013bc80c208004256ce79880fc08d830004c085d62b000078806c08004270db120801a0800053263f3c8078080778100462480040f03e40002029090001c08012b9058c68801e1f367400180800e27013d7c8032cd7e78000a080215f00f234800c08acca3000084803004092c000602e6b0004826d1800026027ea40034033f54002c08073030024bc804c08002bd00a80c80c2db1d1800402dffd800b00800de5019a18814e5040fc024e02654001d8080134300f2d083680808acd001240804e08034690064dc80120804969011b00800408016d30087a88030080236b00e628805c08184c7000f20801654b18400180f6bc4003c2ea4cc000c0802b55004164800e08711ef0000588028,
  0x8314b7000124818c080191b035cbc80c4080026b00758480124d4ee80096d2131400140d2d6c002808001bb5f8cec8002080015d01ac60802203833400500804c570005cc80fa080127903da2880a208016d9001914808c08004bd03012480186b5bec001c04e3e400240858547000084802c080343700244480660800d81120ce8800425c6b0005c0800fa7249c5880820801387067d7c805a08006df060ae080a40800e7d02765880600801ef700282886184e7ca80004080006d04eea0802c080e471000ad88028080024122ec188048025b480096baacd4004a043498002e0bbddc002a0801fd30d92a8801a0855309000034800a37d3d0002c08001f31bd4f88016b9207400f80d274c001608000bf174570801e1c5f54001208008e919a9d0803c08005c90100c88030080028301d80880120b567400068433a8000e938494007008002510bd024802a0990e5f0000188032,
  0x939b7100001c807e0800cfb27d2a0804208077e90033d48082080065b018e588006081fe490000b4802a4e631800300801349108768805a08005d170c9d4800c081a2730000cc805c08018fd0c3cc480a00ac554006c0802e3900402c805a204f78002610000170800043c907ad005a3c85e8003c9012d00090b007d0002e03ba9c0030080016f029f1c804208003df080064100867100780825ae300054081986ab0f000620806d990071fc80b201e318000e15c4cc034608006b9052440828e7c10ac005008014bd26ef0c803a080a9fd000ab0804808006d30b2e008074080b4e30004d8802a08d86b5000074803c0fdcc4001e01ee30001e080228700279480460800a85277938801a080189b000a8480040321fc00207d6d64004005c28c000c0854c2500021c806e2df118001208028bb00694c80226fef70007402cf08000a080030104d5a480b00c841c03fc0803e2304eed480a8,
  0x9ac08d000010801e08018c700099481080804fff0186bc80dc080010d03d6d4803c02988c0030066e04004ac40120003608464030000948016094278003c0802291006090804a70a9d4002e061260005408005ad0881b8825e0800955455fc48276080026905901082340800b6500e778806829c858004607122c000207c678007604ab4400023268d8003c08003b90073a08018080006bb5a5d0807c0821e29000a68800e0805903001cf4802a080e2ab003e788054247c600028082e093000510802ab0dbdc00860803277001990800415670800142770c000782ca230000c4d89880052748e3c000808005ad002f44803008520ed0000ac80100802a83002ed4803208004ff0921e0803608055b702b21c802884956400321e8f000066343eec00a0080015b049d7c84bea37b8801f80800fad0017f8802408012af002d4080100800e590018608002,
  0x80737f005034805c082ba7d00065c80a008053ab0006fc80ce08001cd08002810746a9029e08030b9001a04818e0803f790007c080064d2384002208001012079f0804208011390325ec804403379c0010080041b7ef21c80062491f800500813fbd002798800611ec3400120801d4b03ca4880540817c00006054634011808049b50003e4801e02fc2802e8085107100022880f808004c10747e8804608000a7024b1c806c08009230fc6548086080137b163e98817e08bcbc01140800067036b64808a08010850e3820801e08029e901a244804a36b8f0006408070c70004c880020460fc00060bbd78000c0800a6f101f2080300801b5900154080180a1eb49000010804e080118d00dd4480060824f7f0006288046080ddcb0004bc8038080e1f700094480a804e814007608112eb0000f080da064cac018003e12c011e080227f0033c080b4080062b017c88802c08001e704bf808030120ca0005a087d13700017c804e,
  0x9865000070461ca001320849e4700003c800208031ed004dc8800603c13c00400895a71000084812808044a1015134805ea016a000840803ed7000e2880082224580048080280d001318804c02436000e60800fbb0229348034046a94000c1f785c004283469000bc0800a8502b168804608001b701d454801a221fa801bc080025f0079a08100080050b018de0818208d987100001480280800d850233ac8002085ed930000f8803a0800e0900120c80683df0b400cc080020b029954826408eba0b000014812c08013f9015554802808000c50c8ab4801e0801bf706e280801e080038b5a6cfc800e058ee800d808012fd00e8a88016080006b080009da1211d007a0814705000268800a6d83cc002408038d500245480020ad823d000008800a0802443036ad4809c21e40c0006080134f11bda0805a080684d00327c801815972c002c024b3c022c3e68ec011006da9c007c0601ec00e4,
  0x40518c00bc08012d1005314800a0800a750c796880540802beb0006c0802a9630e4001a250e6800040223500012281f1c001a0823add0006f8809008007370116c8800a080009776d5d4801e080037109cb28800c040b300038080122300faa0803c1915b80112081df270002f480ae040a580066081bdc004ed7ef80063630e7fc002a180000d24fcc0803c2e132800080804a5700092880540ad950002a080047f0bb15480ae080041b00ad60801862a190001c0800773086cb88054080162502e410801402ab180042ac7f9c00360800779013318801008001df19435880623fac0c00600800be9147604803a080c18d0007e08050338c0000060800397080051b00590d0036081468700042880104b9468004a23e68400660806989005d88804c08003d1004a10803c087bea500016880de9e5a7c03800800b5d67d21c813075230400024b37a8006c,
  0x56b0400400805c87000ad4802a080334700049880260810567001534800a0234780042080c767000204804808021b500576c80481e65ac00eccab4cc000c01cafc000407983c00cc08008db0041f4806e01aee800401aa8e8009e0846dab000104852c08002f51417ec80f6127a2800de1f757400121b1bd80048080cf5f002208802a08001d318275480320947e0003c08068ef00e18880460800b290cca5c80260800dd300359080be0800bcb002934800c0855e73000084809e08198cb00074080285ac6300002069cf4004e08656d70000708048028ac000f03ecea000362291d4004008008bf004314801205ebf0006e08a05970000dc80120800a9f0017908096080909b0003948370050c04009208008230cade080240586d8006c0800ab5138e80800a6879e402a80867b0500011c807e0801b3702cc2081200e8fa00042080013900b5ac8034,
  0x80092b00623480b623ebb0008e0802b970018b481400801b6b002a4c81cc0751ec018ec0cbe00028080552b000510801440f16800a80b3df800760750fc0056094280007e08006834c03c4801608007ed68bbd8800c01c2c000120f9654001e0800c3100b820806e080585b01a924802a029510003a080067f89886c8066175dd00030080f9410009f0800288e09400180842b9f0003f480c070e1940052098ce800d4080118d0015d080820f66fc0164080020b08006d300e68d027a080059f0a395083ec080c3d30018c8803c025100004008000c137e780803816de30000c0800161063ad880161bec7c003e146030003aaaa8dc003002b05c002a0801b7f0023e8802a3bbd4c007499efbc0076080010f00e400803641802c009e080f67f0005c880161ec624001e083cb3f000150803ea283a4002801b894002c,
  0x65fdf40084100774004608003c7460020801ec1c89c0012529c80009612021c022ecca30800fe080c46f002e9c83460807a15011c70817a08158ad0004748026d36f70000c01c59800163bac0c002a080015d171b88801a0809931009efc8016080010f00f888809c08035b7008d00803e09d9f4001208001a5025ea080d21d08dc0018d48a6c000c0413140006080bab500273880660230a4000a08417650002888026080062b037b2c8046080030508003b901059100aa060374024408002f908b4ac80500802a6500305c801808154d3000c8c836a01dd9000364b8a54009c08038d7073c5c802a08008f9366078804413d75000780434c00072308fb40150994384000401c404008c15206c0052083b34d0001f880260523f4000a080016100f408803c0aba20000802869000340800b99067cf880bc081f5d9000410800a,
  0x801cc909c40c80789e5454004c0d91ac00a417482400ee0203e801fa0800dd3254c8c80fa0803f9103bd00800e080e2ff005f7480a0080079f00e5bc805a08013d91c30b080a221f48c02a20800c31509788802808012c1000c18800c08001d3b63a008078080088300f0f0801202895c002008132410011bc801c08007ed0095ac80aa08007130036e08052087b77f00012c801408025430012ac801c08004d529982c805403c7140012080052901275080500801aad001bd080d208007c90abe8c805aaccc1800482a3e48003a4b378c0096beb2e800720805f9500543c8006127b18002c08a543700002080cc079eb800060800757027aac809c0802e39051cac81440e4524010c08006650064d481c8615b94017c080af6d007ccc800c760fac000c080052900496c803c080b2490007c480ee082503700034880a4081dbbd0004f0800608020fb0013c48012080022d256820800408001370800329035f290032,
  0x8013d5005c28800801fec80070045c4800ce094f5400be08001c108002dd01dd0101e60212940060080091d001af4800e29796800246cc5500036080095f0205348094029c7c003e47f00000b212827400ba08015370c07f8819e0808edb0114e4811a207f480062d571e400a89f3724000a1800005d15830802c2c6a58001e0198bc003a020e98006c033090006e3f86e400163ae4c8005c0800cc737fb508030080055103efb0807e09c82c002a080013343904081f20875f9500010c83ba08005d50466588196080048b00342c80560800e8f00d2108010a3fa70001e0dc80c008a717420005402cdd8000601bda400480800e3b2bf41c800c01a5ec003807654c001e084987f0001a8804c083ba6d00030081f424a5f800ee066e340056080701f00089080361c19ec002e080017f25f8d8801a,
  0x800529007d88801e08097eb00180c803802ff140024080059302b78c80222d1a70009c08011ab0d29d8803c0800061092f40805c0800815075718803a0801183172794801e08007090d603880620801fe100467c800c19544c00541d13bc00100800b29002ea4804e082338003e080e6630001f4801c0802159150fb4820a604b9004bc08b50510000a8807e080009501d24480021667780078c4f1a80094a1a240019e08000a308001e70c68c50014570394004c024eac00020804ce701e640804e0806929000f4c804c080dcf900150c801a7bc6b800042dd1d0000e080018d020f848006080074f01cd48801816a9c800ba080195b1a4a34806cb48d3400e82b8c24010a080026b8a5a9880460d6ca4001404adbc004e0807e2f005db8802a080e6e3007274816c234a8c01520800cf706e968807001b7f8004408000ef0a1b4080a0c80e80003806ef900004,
  0x4f644002408008717d10cc805408d90a90000548096080017500dec0801408017c9016b388090364e280394080080f004890820c08004c7043f78827c080038b065fc0802408593c5000028801c0800f7f046bc08050598de0000a080443f00096c805408012af008d3c801e0800727004938802a9e742c003602f6b80018362f8800380800e95005a6880280824c370006d8801a02e7b40046a23af8008a08039a10019ec800608017ff0d2468807408009a30046d081020ab254004e082227d001450801609516c00301ad72c0050080033543088c8016080080501e1088030a84b4800140c85f0009435c0580626be7aa40024c8a2240018042fbc00100240b4002a0ace90001e0805fcf00729c801827ffb400b4080351700044480360800cb3023bb0801a03fb3c002e08001af00d200802611432c00160800101528d988014086060001c,
  0x4b000c006c03b694000208473a700004080249d4ab8005801ecd8009608011a531f9148278d3bddc00580ad7cc002c08bcaf5000094809408000a308002a10da6c5000208008ef2f5ca8800a0805a4d01a7cc803c0803bd102f844803e13f490004256741c001e0805fe3001630801808004cd008500800408114610000d8807e4af58c0024022efc0008080438b00034c80160800c312398088048043c98003c082234f0001b080ceccdfb4001e09a28800be0a2b82300000c81860851f2500003083ea06c69c00261e56f000060802c0f0194d480460d26a8004208007c30a9efc80180802c93000ffc80801a62040046080008302e78881225abe9c003a080637f024ae080fe08000f108001cd1ca8fd001e0274580090402898002a080c0b5008e9480120802d3b0030d08054080047f01e128801215827c007c08113ab0000e4803006894c002a066b28001e,
  0x64e34000a0e2e300030080006b026eb080501861d00030024d1000d0080650b00ad108092080257300649c807e08017bf0554b08096080b107000154800a0808e910037508162080017f040794811608000ad0800469039101007039a6e002a6080090706f4448002d373b000b40800107030538800a0809b9300054c80081e1ed4002a020d70005408044c90023a8800a081b9730000cc801808192400380802c23008c0c8024cb0fa4009a0803565001308828203f96c01e8080cfcd0083bc817208043f9003ae0802c106768000a08005cb3eeaac800602374800380a77c63000008800a090cfc008a0880491000150803e053204000608041e7011eb880ca0801b830023ac801408138b3001744802a082634b0000988004080023b0356708090a4e0500050080017b080530803408005d5024a38809233b65c001c0804a45006684808605d0e000ac080002f080027706487904400862e80016,
  0x800be100db88801861c0e8006a080b53f008bec8030080730d017ff4801e1f5fd80054080071f001f80808408005cb002da880320800851003704804c080274d000f3c807808002f90a044c803e0800059080017f51a251000c156da8000a0800b470d128c803c0fb844006e10ea10001c91a328005c080094d053960801c086bcb700019880663e08ec006e08a5b410000408064025338000e37f874007008008c31658dc8048360294000c5a390c005a0800035080008311c1610030080009d08001670180c1009c08004d500bda8800c080009520805080b6080020b05fb3c838e570b2802be08000fb02b7f480620326f8003a0800af101ed5c801201a610003c0802ff900b0e8805a0c111c00560805a2f0205b880060807091000f8c8030082aa270008ec8070083bd8900021c80c001f2e400b4080033b3cda1c802a0807f43000750804abf68fc00280808d370031d480060800f47003240800e03544c0060,
  0x11ef0000b8080637701dc7080140d0a0801f00469080216080881900140480480ce79c019e78dcb000180313200026081117300062c8004045cb4006e01ab900036081e7630001fc82088939ac017c5b873c006a0800bcf17c56880620804b65000c5c801271b10000780800133080043f026571007c080358d00268880920800a13001fcc801802e15c0060080f4750001048034080045d1265dc802408ea091000054801a083779f00022080b80d7a9001280800fbb06a52080280317700026058d3c0084431224004008d3b5900002480200296440090215a2c0064081d64700009c803624a0f80042080146f09d50c803808013df1cb344801c67f92c001e08003a90537c0810a0806d7f00061c80ea080051756967881ec08001df0264808228080a3e1001610800a1de374003c0801c2700192c8006099439b000018800c7dc580005c3e93780300,
  0x339a000480667d0069c0800805003d88802408008599c3bf080162f5a6400245de75400ba08002cf0970c88038a4279800120800eb723ff9c8072080336700a070812008000ef0333b080160392dc003822070c000a07c5c0008408018c10ebb18805a8d3c54000c0800fa3014ea4802403eb4400500aae7c0010081b6dd000084809e1f2ce801b0bee158005e56e29c005408007ed00318c80e408002693299ac826608042cb01c0d081080800fd31ca2c08052080028100a17c801208014b700b11880360844bc000c080011b080067f00dfbd006022a40c00320802e01009d30800a080047f00b2d4800e080628300062080040820903000468801e5831ac00e0080023301431481a2082d4b7000438800c08001193bdfc0801a13b7fc000c0800115039544803a080008b08005d5029581006e02aa5400460804997016a88801e2b4e5c003c3de6e4001e081370b0006a88014,
  0x802a2f001fb0802405e5d8030008006a302a6a8800e0802aeb00663480a20b1bcaf000008810c75e79000f208089cf00b6ec81c8098d3b5000014804e09e0e000248648c8003a0800313c689ac802004148c01a202a660000c04dcb8002c080446f0107508016080025906084c80720800fa7010920802673651c003c0802f290014e48046033ed00012080a93900021c814a586e480054080010f08003350404d101c89b5aa0010808363af0001b0802607135c01020800065080012523410100122f7acc027a080faab000b28802003bdb80024080006110b9e0804e1bd844000c0800265007c4c807c08020b1001044807e059268010e93e004000e0800425017f808030bf60e0007e054194001e64f0b80004080a6bb0004e08048082283b0006f0808a2b824c00140950d400160800a9700a3c8802c339490002808188270000c0801e0804115006e1c80f2,
  0x8244f30000b8806a08005fb0e8914802405280c001e0809275002c4080540801d530011e8803808420d3000058806a0800185cb244c8048080644f0009e4801446bdf400480803139001334802e080016122e75080480804f670093608030080010f00e4c080020805dc70038ec802899d674004201b9a800140805b4b000340808808000a3466e90801e819c9c003608006474172e8809008429130003a88024080004f0542a0802008201d700172080340801093002e98803e0801c3d039e0c80b40ae7b4004c080073771721c802a1efb5800480804963001218801e080012512678c81167bde10020412ba0800c008832990000288028130a8800682320d800040800137080015b1c4281004825b930000c67f788003008c99dd00007880780a3db8000203512c00586fd70400863d8ef8000a08028510041048042080014b08001df02f491002a080155f00519c800608000e5080011b375811005c0801f0d09fad880f4,
  0x9a87ec001e3fdef00062121c0c0024080c38500022c809c027c04002808000ad0308f4803286a8a800120817d2f00279480becf4098002c08005819524e0804e036b8c006caced840066080164f05d3e082583a2af0001e0364fc000a0800a7f005820801812fe1001620c089401c808002ef00e46c8054080173300399c81fa496480006a080003b08005b30a878d0026092bef9000020801e08001e7080049d01528d003610e9c80066b5b9ac005808010bb00534c80381911c4000c08011474fb4c480160968280014080ace100346080340802cb7010bd8807807fe48005a02c6f400c61448e800e419500001a683c0540354b63c8c001e08006bb26a77080581a8da0002a08000431be19c803808066470015f4804e6a0fc00006080346d000f1c800a083b200030042e4001ac08065fb00a8e8818608162b3000c4480a2,
  0x93508003c080b71300073080160801c8100390c802a080258d0009908038080002b082000801c053ec8003202c78c00220e59e00198080000d2cfd30818e037b3402f287d53000ce0822951000134813208002dd011ed0802e896034000e08083ed004138800408010a30034508018080015d08002410147c100260801bbf002e048048080083f1882f4801e08089ff0005f8801e02c41400d006b09401084b41340050080004703373c804e08000830908008016083671f0001d4807e08000594b3a98800208459c016e025c180004cc4bf0000c331de80006398eec0002080855d0029a8801cd2c2100002095affd00001c800a83d378004801b048000602574c005a0801dd7092ec8805008020690b097880700a618802f408000ef18b94080a20841dd70004ec803608028610014d081580806ffd00c0e080c4080e6801a4282510001a08000e901b1fc8028,
  0x53cc00052082c611000294802608002cf015d90800421a338005c04db30000608029a7004e5c800c080103f04b0ec800a0801a050431b880200807603002ca8803a10620c004e191dd80044081779d0023808072202f9400f004918c04a43166cc012a03de60001e0801bd100746480500806fe9000e54808205364000065e26cc008608004070181588034080004708000b5a8ad41003e53ef84000c928ea4001c08018b9079c8c809801e86c0028080025f3fc3e480a40808c9f005f5480420801f75001a988030080222b0640488058080253d047b08803c38fd600014019e38000408000bf08001b12923b1006c0800427359688815c0804c99000960839808005c9072010802a038f5c012008000c508001a506a785016201fb3800360bd914d0000048028081f35d00135c80060800e4b4a3790806c2746f8007e08006235b392c8054028494002a1106400050597320009c,
  0x8003c71264e0805a2a5ba40084db309c003c24777c0038080728f0003d4823e080010f067b00802c1b61e8002e0d11cc00060800599004740804e080203300eea48032081ca3b0001c0807e8d0cf4004c0902f4001804cc44000e07f6a00024080007f093f688024080051700aa50813e080403f004ab4841208002a1bb2e70803007e6f000907a66700024192d98000e094c7c00940808e6300684c80c20801f91000f2080c408005d1064fc88140080026b70fe68800a08008ef00a62c803210000670240e0802208227c9000414803c0801c730467c4801a18e110001c8136d8002c0804ab100682080300800d210ff8c080180801b23125e9080540241d8008e3b2c5c00300ee98c008608004cd00d5e0800c08264970000b880720aa7dc00a208001b708001bb04a921016cb082d800cc0806073003f9082d6019cd400e0080065300f34c806a036f900158,
  0x80074b00283c806c080037155f5a48022612b70005c0446180180080008b0198c880480801a870909988018081ac0b000598807c080115f0ae90080c008000670b7480805cc3ff380070032b3800180800097080021d03a33900020800655005f3c8040086216d00008481ca080026b0e5d60827c08218b7000ef8803c1edfd0001e1793840034661584005a240b58001808f0763000018803813fe980064b2c9b0008402485800060800cc717265c802408004b149acc4809202e310000a080229f010f2c802a0801d7d0030a880241ce8400020080006b080013d5c0801000408000350a96f8803003c3780030080004f0ed82880121238040020083528b00010480460807b8b000438807808000c5013e48808010041800160817b850012fc8020080184d000c5c80280800f7f04abbc801e0812b7b00222084b8080260509f29080460ee7640014040024003aa2d218001a03c854003a,
  0x817e310000b48030080009d06f3fc80020a4510003c0804f3f007e6880a28fa59c01540800139010ac4816406d8ac002402810c00180820c1b0005ec804865d7f4004608007c9125bb0802c0802c23020b78814e0802f5701956c80560800151012d708006082e06f00017c80280800e4b004524806c18b934004808001d3054894808a08000c108e5d8806e03f10c00fc084af7b00033480a00800bcf0f6edc801e08019b50a219880440c214000060813115001534802202895000180800e570da1c0803c08002f98e73888002057c1c002256fd0000ce0abea4010002d924004a165d9001004af3d000de080021d00696c808a834000000c3a6ff8003e09466400064a61e0009608080e70002e480780b8bdc01c00c47c4030c08007c300fa748006071820000e3fa8340066127f28000a2b0df400125dc180007a,
  0x5d0c48003666cc0c00500800eb1002c84802a08007b50f9b7880520800dab004bfc805c04030c00a60465000044080337f005c98804608003f500fc9c805008029c302733480460801b9105cac081262ccae4028801f734004e08d438000e08439550002748006080d1710041e0800c0800b2d0188a8800c080203301fd308048ca82e00042081ec3b0003ac83f008000b308000e9043acd0070080a10b0007bc80a23ba438001e0a8dec700000c800c496cbc00aa08006550028908058080531d0021008006d1bbe4000e9932f800120814bd30003348052a9ef9000080800a5700320080ac083c3cb00022880020802cdb000f04801e150668002408021e9028be08036080064d10964c810c08001b102fcdc801208016af00c0a88048520e4800380816c490014f880460bb49401b247d23801d8c0a0c8019a080161900280c804c0800509461f04800c08123d300330c80f20805c89017290802e,
  0xbaaefc0066080003508003e506b14900b40ba180030c08003f50044e88144080566b0022e080082944700048080069d080083f0022410006080079d00b554800a0805215017ca0804a2b6dd4001e023d1000240267c8000c0800617ba1550802a08033b901099c8082080417b001f0880260803e05005d1c80ca080109d06076881020806ddb00bdb480500a6abc006c08085510004c480344caafc007808004431ebfc4818c0800029080038f06a885405c08000490a7e548034080122b1ca49c8056080009508001191a9801007808082bd014990803cd48d68000c08008bf79298080f098f8a002c80814c1d000d508030080040701a3108080236d70001804e680001c0800c89002e68801e0c975c000e08b76d90000b080be08064f90028a482b2083f9c70002108026080be5d000acc8150080046900d8bc803c08170bd000ea480181dd0a400460801d9f01b330801285382400fe08062db004a30800608070e501ccdc8054028034000a,
  0x13ef2800402bb40800c0083339b000048803291916c001808027c100089c80048fea4c0012080010777f5388044233830006608000830a92a4808a085bfd9000070801e080036d18bb0c8004787f8c00440806fbb0171c4805a080055712a7f080a02a70b0001e0800dfd01278c80500c50bc001e080b3e1003638803608005bf003e7480960802089015f80812603317c04b6043798013c07f71000540de8b80006081193300102c8002080183b008d8880280802fa500c6a88038062eb8001607a72400140800347017534800c6e452c0010080068300a16480a20800c11154848802a01e57c006008002bd02e6ec801a08009f50169c0805e082f17700009c801a080249b01a750803c052438000a080008b08001373d28350008106b4400ee082c5a30000788050080cc2b002648800a02d5dc003c8ee84c00200545d402fe163c5000024e889c001c,
  0x80142f01217480a8089f6400144b32d4004608011ab001a2880023a7b54002a03e39000a00800d1300579080240887e27000108807e0bf13c00380803f6500161c809a18e058004e080e61b00063c80020800a1f0162588028aedcc8008c01b740006c085a39500005881fe080fe03000c7481f6161b80002607339c0034080283d002d0c80126bfad8006c080452b0069f0800e08010f1002ce480060806a2b001ce8801e08010c1052454801894c15c002208003f1da5158806e01e9040066080008901c390805461d008003a08000bf117084803e08003013d09a8807c0801a69000e40807808004639ddb50802a083ff4006e080022319d7a080e82697f0040208028df00525c800e2efed000ac03ccd80050080c0370064d880540920b000060815ddf000b84800a080013d0c4c5080a4020f78002208040eb000b6482b808079c900453c805a081cc8b0000c08014,
  0x804577000e5884681260d800c00b5ae8023c080013704edc0802e08006a30b50a480089a058c002a0804f6d00dc00803c12fb38000c0800b11301cf0801009eaf000026c5da400181ead7400120e7cb800a21721fc00402c1c84006008017ff004854800e08000c13021c880280804d9500be08800e080006b08000c52b4bc5004eb9fb9000160800b1b00447c806c0484a400840800da3001044800c1d6ae4010a08007f7011198827072d7f8018c08000658cfd208162027d3400a8beda8c0078080fd6700200c8156093a815000010802e08004e13d23cc80786190a4001403b7f400340801e8f00087c800c1549140014068bac000a08005519f7740803008251e9000060801e0802b3d020cac800c3e64fc0006314e800026677074008e0804bbf01f068804808015c509c9a881a0833c4801da0811041001114825008390770000cc8114,
  0x716c0003a0242f400441a4c9400220918000032080058f08005d1005bfd006c0831aa5000824800a2ba970004e02b2b4003001b654002408000d365a00c801a08205ed00020880ca6be4f40098084ad0500004c82580800233017d64833001e94c00760800425061f98801e74df3c001e325e0000540805c5100073880980db0b8001c080077300e67080144d12f8005293282c0008080038b0128448012080002914c5d080482feca0004608004d536aa648024080a52b000234801e08024431040d080060f53f40024286c5c011008005db004234801608000c708000fb0d5c31000809b04f3000020800c0af4be70000088022080014b04067480240557640018080152b015594801808028610a329c801408011ab055b4c8034080215b00bd848068080e02d00023c8052080c031002c88803602b4ac0042080032901051880ea09d37bb00000c8090081b90d00132c80840879d0300003c8192,
  0x1cb44002e040188002608025cd002204802a08005110060e880067773ec008a0800ab50054f88060080d7d1007c58827608008290d9994809a0ecda800b60d663c018608001990800335015e0103b80baf300048082acc700060080d225ba8c00240800053076c8c801808009f5327c3c80920800d6903e6c08004081153900262880366c6f0c001a089b58001e02a08c000404a3dc004208062d5000930801a01c19c002a556048007697f2fc000808000d30118ac80100b640c0056077b0000340800d8725bdc8803e2f07f4001e08035a1002a20804e0807e670006ac80ca451ef000b43a95d805300809e87008e1880f62677fc00489dd4ec001e080004f08001b73f04d1000a080521900056480c8142594001e98ee5000120801f1b0128248028080680901a484802c01f5940006080028300b9d8807c031c80001e0a0032f00000c8002,
  0x1fe924004e1ad5d0006e080009703797c80540c0cd40084080102106481480c408000f108001910a3b25003e04e08001420c7824010a082b680052030414006e08300a100014883660231dc00c608000e9c498708040080786d009390801208873eb000054806c1a6d3c00120802afb004050802a095cf400800802d9d012014802e0800c5b001bc080082557d000600800b2900d31080400851c310001b08030080ab0d0004b0800808639b9000100807c080018d08001f70220c9001a0800b5d033a84804614d37800200f57080030222ef800fa01f6d4008c0a5394027a0800167080022303c94903f00800281008d1880144881e0006c080060d028fd8806a05b0ec01020818f6d000090804e022e84006802695c0010080215f094d7c801808014b700900c80068d6fa8000e1be114006004405c0028080294700837c800e09843e10000208028080b7d10003f0800e,
  0x745a7c00025deb40003a0801eef03ae6c804a0802e6f00fb4880280801ae30297d8807802b4e80012080483100117c802a0800ab5016b00801a249f1400520e914800b60800acf0134ec809c089703300008c803c01b044003a445de8001809161b30000188074080017508001c1024c8100400802c1708730080120800d0f024aa4803208003e5003f98810e05099c003608034a500317080180802351003a408082080041b99a74c80720801a7b005da880960801bef0043d48062306ad800041057e0000ea0759c0018080050b0d1a9480162356980030059aa8009c279db0018c0a024803441e3d9000f00803929066a3080b84ffb60004223cae4000e085ff890001c0807c08000c708002410571090078129768000c048e40001808005cf00bbb080183cd32000180801d87003b70803208008330480ec805809c0cc002a08002770e188880260800e210020448028,
  0x8053fb000cdc813208060bb0007d080e40c5ca804625db894000c0801c13091ae4800a0f7758005a536eec000c08049970119dc80546aa79c0002253780000408006a102ec08800653ea1c000808006ad016124806a080035f73a808800608035d500f30c801405ac1c0166080c5ef000228805008010a33381e8803c096a9000880800ffb307b60809c0e9a4800e003a62803468b349400200be124000608072c7014690808a082d78d0009a480180d41bc00700afc7400364d2e00001e8e0ac400180801d63041a2480806cf764002808003290596dc803cc02844002a925788006008007730d7fb88042080002f080063d0967750068081768900022c804c9b5404007479f9dc00540803d750040ac81980f14bc01e60800425024dc081a4080007f05894882be0800f7f000f8c809601b8f00016277d7c002a08002e788b9308006,
  0x8001af09129480183bc44400220800445013b90803c0c1008000611ab94005408102130013bc80c208012b5023ea0803408002c50059b880300821fb300022880380805a3b001e0880100802329003bb8806e0812bd100127480300803121000d4c81ae0b3bb00044081961f0002f880760802717005b74836202664801c003dfc800600800d1300e65880c0c9cb880062080f9fd0024bc802a070760009008174bb0001c0806001a680006402794800de08009a9002604800866ecd4000408016f7033e348006062c2800480bd4f8001acf4f6c00480b309c002acfa390000608021e5000c0480180ee92400160801cb50143888050168e6800582cb3080044960230001e0800c5f07a42c807615811802823a0a34003e0801ad70010788010070098002c08081af000310803a08062fb000294800e265e400046099a6890000248050,
  0x800a93001efc80564000002c89f2ac072086cc4300003480340801bd70a026c81d008e894003a044a600008477f700058080007f1570e0800208006df01b814803c18552400520845400042089b837000054835c025e14021c156d0c003618b2a0014a08017b9001f34807e0f4090002e08008f9090594802403c0b4000c080015b080016101319500ba080f0bb0067e0801a0804b4900589c809a08008cb08c628803e0804307002abc800a08030df00f708802a0856b270000e48026080055d0ce2488058c9a12800240802d9d001650802c080052700b90880ea1659dc009c2a0bb4000a2215f8001e08008f5004e54802a080e6570002588014080157d09a42080ca4fef6c047c8554e40304080252701ae44804e080062b01bb7080360890ac004208000a75c6340803c0802f41002c88802c08001df09a190800404a988005a03c33c001e0f6498006e0800be101199c800c,
  0xc957dc01aa08092ab0003f8806a848c1c004e06607800a202432400e408003e50064d4801a085901b0001788028086b1490000a8802c08013670bf6e0803402d9d8001e080e81b002f948020021bbc004607a5b00098dbce80020e8add4c00fe08007f70161d880a00800e27001fc8801a05790400120daa50003c08002e33c0178804c0431400044c23858006611566c005a082fb73000638804c063060008a2875ec038608042f101040080a0981fc0001e0898140018080637f00027c800615a1580020080042d3d17e8803c0803f8b000a90800a0fc00c002408011f5020ff480660800aab00151880183fd548019a080083f001b14817a080416b000c70814a082d30b0006d4802e08000e3096660800e080329f00126480340801d39048b0480561e7f3000d208010f11474548082082bb1d0000788036080038b285e04c01208001c900a8188006,
  0x9489d3000014800ccd69fc01560fe15800062f26640016080005306f7e08002080034700df1c802263dcf800184f29a8013e01980c004a0800185071768802202820c00e65be3c8000608004430a68948040080cdd300033c80022b18a8003c03db800040080267b000900805408002234929788020091014f0000288052203ff4002608001df00b15880a00252d800620596fc001e48a2f8007227478401380be5bc027c08003fb488c4481a2908fe801ce033fcc0048080018d080068501623d0024080214f000bac806808093b500680c80340848d810000e4800608003fd01356080b60561ac000a2d5a60012270b7ac008e08226430000c080740801a17004768803408008bd2ab550802a080098901335c80327a5d0800781fbc98005a34df240022290910005c080914500066880040cb730004a082635f0001348258,
  0x82cdd100068080540801a2d002408804206118c045008aee7b00001c80c6533f1800160e2e540026080063d006a90801608020a1008cc4803008366e300012c802a08001af019350806c080089f683b98804411bcd001781a7180006208001753b066c8012050c08003c0804273002da0824c019e580082081111700345c80245279f400300802209002784802408000e592c13c805603350801021db64c009408002dd2cfc04808c080157f019d5c832212cf60002619666c003623834800940805789000d80802a086e7b3000114804e8171100006109a1c002408044a501a9ac801ab222f8010c08000d30223b080d8499d40004a080013700b774807e08006a3098ab080040809ef90005b880240800851010e60806e08021af000af4801209296a1000020801008000fb0faec0802c080003b08001193f6d4900840b73a0023808b8057000090831808005158bb84080801a38c00012,
  0x8098bf00371480ea517a400014691868003c0804c1b0133a0804c080013d02fb9880360801a7d0008dc801401aeac000a080074f003d2080e00804ecd0003a0803c08008053b1c6880a60801c55000cfc804e02f640006208085eb0017d4819e9c8a400012080f37300052c80820803be104006880200800067ab4a3880a83926f800521f128c005421882c002a0801871010068822acd862c022c8df39c022a080094f5af38880d8082313d0003e8800408022730210308080080074b01f430802e045f0c006e085b06f00003880220e5494004208003ad02c6d0803608011c500ff9c8050350d5c001c0800ed1001af4806cba7524002a08069f700ce408018d7001000260800f0d0641fc804809d03c0006198ae8008222d1fc000201ed60008a03032c03ac08003b9bfa93c8020080332b006ed48016080abfb00040880420848dc0018106494004a,
  0x32e224000c08277cd000744804a5e4db00010cef6d0000c06115801a0082270b000248808808000d302446880380800ae51236f88016027edc00560324a000540814ccf001348800ca27220002208027af000f0c82d20800115080033b029c4900b208002c50063b4804a08000a7080d80800696cfdc0040019a7c00120800665011c1080b408001cd3fe9b881a40802cb705da2080443fdf58013808014cb065b58822e04f49c000a084de19000288800e08018d7001d3c80d20805efd0023d8800c1ea1600010081c9c9000b40803c037de800020805b4b005a5c800a1fb330003c021d08001401d75000ba08006230078a4806608025f70afcd08130080dc75000150802c51c6c80088080a7bf0001c8803604380c006808008150122cc80f6080ae610008e082502745c001b03ba8a0003008001eb9bfa0080480801d2300363081460935a4006607dfc80082,
  0x805fcf0009148028080ce7b00015c80c803844c001008000a7080017f1a66350036080090709fb58807813c128011c2f67d00168958a600054080177702df688042821954002208000a707d67080a204dcf40092ba5ba8001608022bd0089dc8008080024b080044300bdc5001208006ad38483880100803aa50209e8804423d2c000be0455ac008a039990013a23ee4c004208001e708001eb02e0b900ca081b91700158480d2021a80002a99e70c0060080a9fd009984802009823c00a686d5a000384acad0009c0807d1d002ff8816205ed5400ba31e700016808123410028f0803a0803f8b05d51c80ba08e188006c0800de5005a308012736be40066080d4e1002b80805a080204d001c14800608009a917f1c0801a08000e50616e480280807e29006fe48036080833500033080200796d00094d14b28012e0801381009c2c818408040bd00039c800e51d3b800a6,
  0x802221010d5880d206d23c0002083fe090000b080421d4d7c003c3140fc000a08076db0076208084958de800620bc2dc00966edea800f008000b303a318804008003fd034818800e07afd40048080010d073154800a0800b510118c88248080077301f89880cc0800185591a60805408014b7002f78816ea4d28c018c08215170003148018080f88100115c8004090a14002a0801ad7024708803c0d3bc000060804e3500047480081b7afc0022080050b1bfd20800804bcd0003c0838525000118801c0812c8f0002a0814604f454016608a0c9d00001880d408d26000640d53780036507e9400de08001f3035f70837202502c01640c6e06b00000480482a9c5c00040801c1900192c805a08001bb1248d880080816d75000c98803c08053ef011330802a042d94004208033ad002af8803408063410099f080ba1a25e403922b764800280800dff02b3988002,
  0xa6848003253914c001e13cbe8001608000df080064701823500500804fcf00faf4801e0bad40002e38679c003c080035914166c8168083bac7000564800e021d00004608013af201eac8230aa81540406136e4800240801aff00f3c081444327380008080006508002dd0532a9002a3213bc002e08029ab000f7880140316f0003001e79000543df6d8000c69cd30002208013d52fcd54801808388270000cc8024202fbc003c0800dd5028fec81b2080157f00225880060800cc74436d48034081f16f0000b4801208011c503a800802008df4000821c20b400260fecb0000601d92c0028080a855003eac8012a52d300002080a74500073c807603150001b008038e106eee081d6080a8fd009db480be222e8804380773b8004a0800af3108bd4804cc91b6c00540b3e2c00680800647010f6c800c05272c000409b3e8100000c8036,
  0x801acf03bf54802e05ca00013a0800b29023cd481a8080096b5312c480020800b11003cf880b4265c9000120649b4004e0805363000370801251d5140016080177b000b40803008004690077a0802a0800a610e651480020801e4f036a28803a0800517006b1c8020080f17500074c80820800017145bf0835a0a0f8c0144117c84001808002e700d71c800cb3487c00b674c4a00088128fd0003e02b2dc003c0802add00085c80789e7d34001e080cbe90037f08054080468d001238805e08004090e181c804a08004e1195d78801e08009f701d2fc8024340eec0024080007f0800107021fbd000a1ca47800e408001cf00bc10832a08004fdcaf1648434080a83b0003948064482c94007e7ef5d0008006df70002e693ef400020bf0900048452b60000608018b30034848016080c8a1003e58804408028d50009e0800c0800a3922f088800450c7c0001e080221b004104804e,
  0x804b8501b1ec80060802eeb01a688806089df78011c03cec0006c08052970003f8804c083249d000090803c69b4a800141ddb5000060b74640060308b6c00461c1088012e08007b50029b48010a004640092080074f001ee880ea037b4c0034080a6f7000b0480080a9fcc001e08004270ea91080be0807d63000c2480908d3e9400c6a82a78012c128e5003a2082f8c004e08005cb0ddf10802c080015d03e938801208031a9081fec80540805eaf0005bc8022080095f038e6881140829b5b0000c08008085b087000070801e049c4c0048120a7c005aaee5300012080029301abfc801e0802ce900eb30801e648acc0052087d48f00003080aa7599c4002244152800022ab7640030153e9c002a08008cb002620804008001390211208014692978001c0804bb50069c08044279548003c0800c9d81bb4080a06eeb000152,
  0x80169300a4ac82120d35b00010080247f0115b0800e1b71740024080079f877c3c80280801a8700105c80060803b030029708026080236b000f34801207ec20003003fc8000247d75d8000630e29c003c08091bd0002bc80a0081309f001464803242c2f000581513e00036033d1400f808004271179d4812a82461001260808f1500593482dc080038f0e3e44804edb9270001a08017410066f480249724f4001808028210145ac80420834c0700052080240cf968001208000ef058de481363ddfb80144080139d040f808098080699701a4d080b427d95800120bb64c009664dff800340801b410b68b0809008006df08c01080201544b0002808229eb000780805a0800061080075503933d001e080aefd0028508008080040903f380800601dc9c00060287a800820802d43076fd4809601a1a8024ebfe76c02a0087f7f900001c800a080010708001df0199990042,
  0xbfa78027e01c21400c6051530000c241288007c0830deb000120803008007c33a6c8080060813f190038648054080d94500036c80381fa51c002e0800b23a257008044088588300006880469cc36c000208040a30031a88162080f87b00046c80beb27aa8000c0ac17000080800527004180800603a9240004080124703c5ac80de08001f7080042500c5d10090080008903b67080080801edd005180841204a7b400aa11a158014eb1b9dc00c00913c0f00003c805c08005f34f958c8094080d4a5000834800208006df009508801209c0a4003c084120f0001cc802218cca800360833c590000fc808402097c000c080094900788480140800dab00207480660834aab0002d8801002302800aa080024b00fc948040d8993c0024045e34009e62d370004801d1a00058082b105000810801a0519d400e208bd2f500007883ba08774ef0000e4814a0803bc3009d50804e,
  0x231f24001e0863a0700003080360804a450023348038085c4e900005c8016080164501399880c20e73f40042022600005808007d3059d908042264da4000608072ef0003c0800c0800f174d797880e6080052f00e21c80ba633c9800a0067d58000e080871f003b44809405d78c00900852ff70001d483f0080051101736480f00800a6f071fdc807e0311e8025808008ad0630188020023c080022160884003206bc3000060253b4001c08112ed001ecc80140802681005abc801e084c777000038801ed60514001e3855d00072085c2a90002d48028048f8400aa0500f8004c24dcb00048080003d336c6080620800061097184802e08019db1ad180801a03361c001e02305000540800f9504f7f88030019a18034008356b9000048801a080001321f49480480b0dac00240803b1b000bfc8010080431f0063cc801a080006d020918802a0ae80c01ae,
  0x2901c005a08000470b7d80801a0837d7d00022480400fab2400024525b8002a02b4ec00a0118d1c005c80200c000408000c701c014807e080a4570001c8803c316200001408ec78002889d318006e9d4f5c004e0984b00048080044507c180810294133c009408002ab0932c480080802ec1000a348060471104034e09b93802e2078c1400ba08000c7080015117c391019808099bf003f8080160803ec300057c8012479d900020087d41d000070804c08024b5080c288018ce57b80036080751f00708c801e0800d8d10ae80800c080526d0037c8803c08004c73edff0802a0818af30008c48030053cdc00300fbc4c00ec0ff54400121d71a000420809df10015c480d8080202702f5248162743ac802c20808fad005f4c80b4653a5402840801c09118e1c800c0b471c00360845fa900017080ba08000e51dd74c802a08000bf02ccd8802e,
  0x803d030052d8802e086f7c900015c804e02b6500006aa6cc4005c080215b0c98ec807608001d300f4808020080143b08b24080120803d3f00cd8480521033080030067c6800b60800c119afa74801e08238c10007d0806c08035b70083388048749398000c0c151000120800c8900169480580801af30253d4805004c12401f60803b21045ab082d008000c104a1f0824215ca3c00642a48e4001e08a9d33000018800e0800c91007f64807062af3c0044334b14002808015d700357c800c3d650c000e0cc9e0004602ed6400380800b2901396480a805a764000c08173710003ec80d63bf07000200834939000050801c080387d0041e8803e080082305e394804003480c00e006662c000a0fa518002a0801cf901f464803005028c000608333250001c8810a080049d00e02480940800257080062300f96d012601f5c0002608006a1190f3c832a059f600076,
  0xb381a00012746f34003008046090035ac81ca080d55f000728821408005fb0295e080320505dc001602f190000857c740006408029a10423d8804a0803067029bcc802406bef4003008245e1000634800a092628004204947c00b0656c74026e03b688009601af9400260804f25008750805e082fe4900008480060273a80002080d085000ecc8028086c2b30000248042080580f0016508002580c64009a08065fb002088801e08006a3002dfc8032da9a8800b803604801c2080011b5e7e2c838a0e04f0003c08000e90c94f8803c08000b5029a00800808008bf2f44d08042cfae1c00180249f40016080079f019ad0801a08027d1003d048012579c280048028c58003004299800240801619043e80805a08002e30ebc7c801e04b9d00024080298f016738805a08012b31ede1c80640800043288c3cc03e737bf00060088abef00011080b4,
  0x8010bb01ed1881aa1321f4007e69f3f800060807bfd00d78c80580fb484002a0800049110f58800ed9c6f4001c08009f72827d48026080d7b10013d8801808058a900113880040802285000ed0800249c67c00120801e1305a5d88072081183d003a9c800a0360f00020263dd0005e08357890000548096081578700094880960800c5b007d1c801808009d9269304801208003b900c46880184e706800545b37d000664895f4007804a22c01b008240f700045c807e080127d2728988392080410b0210c480b2a8cc30000e3a894c004c08006d900cabc80148a1b64002a080183701c120806a0811c77002fac803e0858573000050806c08001011ddfc880a6081a05f001f4481520800665022e88800608064090003dc801e064840003c080d8e90001288042080010708007ed01459d00041f99d40096080026b046a10802c20cf18002a080bd8b000a04802e5d3d3800b608026d5045884817e,
  0x8001df0d97f480440801aad005cb480be454938002a08002dd0098048032c67c4000220801a21000abc807203f558010402f9b0037808002930069a0802a080080503cf2c802e0801231015b70805a08018e51dba04800214e6780034080041b003870801e140f94003c3998040074080187701adac8040082d96700071480240813c99001e54802a133b480012b99e74001a08001d311af4080100a28a00020080195b003220800a09a404007408008bf03511c80040670bc00ba08005e7053b688060059e080152080745d001c5480589e55fc00720801a690025b0807808121f7000a80800e08001cf01b05c808e195618001203ecf4003608d558008a080166d020bd482dca255d403441a03fc000a0e3e5000140a0e94900000880060809505000844803a080169f03bb08806207795c001c080016fd5fa74801a103018004008a9ff90000188158,
  0x8d418001c01e660005c04014800640fa1a001225d7d6c00301d27bc007e0801df5005ec0806008002bd08002e3012401034808ef09500001081da08003d1373c5480ea080317f02da1880100a7fe8002408000950dba80802407f5a8008c033220016008000e92366a08074080065b05f5d880467fd88c000c0f84e400020204d00034097a5090000188012049914002424ca2c000c0801c2b0db81c8072080014bb5c80080c64a8bb400ce2bdea800061593f4002808018370053c48050036db400640230c400300800199012f9c846805c2ec003008014bd1696d4801a08005a701f5708054562358000608b6191000044800a5ef458004a080160700da748042081ecaf000d10805417bb98000a10176c00240800b153b62a4807808024dd1113e4805a0d9998009e0801c990048f4826a0800d21428e4880181b77c80046,
  0x80058f004e08801694d30400180802b6901b36c8006082a02f000ab0804e0827793000d7480420417f0002a084362700003c80300800cb51d43848066038a900018080a0790006c08008080109d002a50803a0b08ec010208024fb0010088192080146b15c534819a08069890114e08022b44ee40032ae2678000a873834001e306ca8002c084195d0000b0801808000ef010760801c08003ad009a38806807e898002808000bf0800373021019000617703c0012080081500328880020a278fd00001480540807dad00022481f80ca3ac5000004801e080066503fd0080c008000f1098080807693306c02a8080263f02e264824a2888d001aa08001f70330cc800c04c2cc0074080229102564c807e08247150001a0803c080c2050016e8801e08055ed00de34802830a9740030080015d0204b4801e08064f1001d4080020800b2d193a9c8012081e7af0001d8806a080159b11412c800c08000f1080017b07d515000e02e330003c,
  0x83ce53000040815027cfe000be1255d401100c0b7a500000483be08000c56569b8825208015b50787ec8018125874001808002f9017604800284d180000405d738002008b0999000028801605a0cc001a03a0b800660222a40004106fec00261c1738005208000710dca4c804202d0f00068167e40004e080006b080009d085ef500fc9475e40546100015101de6080cc5a2fd800220800713001f4480501c78e40094080b9a700b3c4803208022390d6948804601ac34004406583400825ee78000d20803ec5006a5c80020800e7d00fc588022080014b00fc9c803806f964000a0663f00054080062b5f92388024080022d464a60801e080005904581c80260a068800540801307003df0801207cb6400160814bf30016e08024090e49d000018801e0a69740042021c48004e022d64010e4674600026a1a3c401ce,
  0x8182350005e8804408031a9062140804e0b07ac00340803b2304b66c800c0800a3d014724800602b81800501344f8000c080051b003e2080a60f579c003c024c6c000c080083f0156e480c003839400300801549003f0c800c6df2e4001215e898002c0801cb5003590804608efa400320635e000367c855c007e080080f07f70880100808f6900034880e40800c410012908068080028700e90081c07d2080042809f6df300001080ea0804eb5001954825213745800300864531000028800c0343c0001208d623d0000148022080085f319ab8800e2a956c000408002c5037344801208089950008708030084e70000208007db2effcc80041d3f040030082588f0010d480620800fb309880080340802e39006bb880120800043195654806c080048100c78c801808012af004b0c802a080008908005ad02b3f9009c796260006c0d903800560af0f4005801a37c00b6,
  0x3ff1000d80800151520400801604688401ca08000a70800293079841003c430d68005a0b7aa2500000480060800985005b48806a981a5c001208a8d000020801ebb018cf4807c180001128571480262d54b8005a59380c00162ae6e800080fdce800100800fbb0463f880ba03cb4c02ca0533d0036602075400ae2ee6a8004220357400020800511733c00806c0800ddb0035c88006071f14000a059208001a3dc0fc00840801ec70dab5480dc080f5b7004e6c800c08b8fc009e080f8d10013c080520801693284bec802c0800bb9117a54801eabbf18000a53f1e400180800ceb030e3480c00801e8906d9bc806234bd00004c0806aa3009b588002080150b003a84806604b4b8000a03f6e4003e0aa55e7000008824c02267002460321640306b48f0800063929a4002e095b500020aeaeb00034,
  0x8000e9d36118801208015370035fc800408009250ceae4802c080320900d51c803c080163d0cc2d4802808057890038c482040f01bc036c34d85c003008027c1000c54803808191dd0000f4800408002f906ef4c80200803c5303ca64802a08124ab0003a080422e49e4002ad53d8800184ad45800a8327f68003c57d15001380dcd600022080cfc5007494800e03b50000100801499058c208036209a0c00080800dcd2e28cc8034231ce4002a893538005408001cd3b190080200814233003ac080460805d950166d480da0802c9303ad8081300805dc1001da0825e08001c1266a3c807e8fee78003c2be8d00270068550002a0800e4b0040ec800e0800cb903f5608078083701b000110804c0800305039828806863f068001e08bbbb900002c805a0bbe98005a0800dfd0028fc803005f09c00a2024d0000360800829553d9c80168db328002c02cad00030,
  0x8043e7000c8c83a2bf8fa800360800a7b002c3c80100800f6b124e3c8006276f000032080033b080045d0107d5002a13bc38000a907a9400e61357a8000c0917bc500001080101945b0004e080077305c784801e040428001e0802d1d01293c80aa02bcb80054409720004c1719a80084080398b04218080780809f7d0011d08078bb90e0002a0822dc500023480b40f1bfc004208000612aeee0814408d420d00001880d40aa27000c40800115467328813408b53550000408070080025735aa20808a057b04007408dec1d00007c800a08009f703b7308044080025f0a47c881f0107bf80032082520d000bec82aa0800eb10937b0802001e530001269c0bc000c27e8e4000a044220003e77719c0006034f5800b80216a8005488ad0000980750d000a008002ab04c77081b008003590081f081280802605002020803408018e50e69888020,
  0x80700f018e98803008748af000068818a023bd4023c036ecc001e8f01e000cc05c1f80018069c3800a2080090501621c80c4076c14001e08005a7043cb0801e08016bd01539c801e082df79000258809808004b14e44d880968c0e3c02dc0f310c003a0b49f00038084e96d00022080462c472c00780800fa10016ec8006080009d65af4880440807c310012d080341b0168002c0808b1300049080284d86800042447aec004e01eae0000641811c0020080363501afcc812a080085f00f6c0808c08006110520b880040801da7025f20800c08471610000d8801808b155f0000188060044088001e2744340030091ac6b000024804e0800935003a20805a080786d00407482d20c215800b408002235315e0801208012df3fa73c801c0879ad70000fc8002022c4000040908d3300001880125f541c003808072fd00165480c0080009502fd6480dc080052f04e0fc8248,
  0x82e96d000078803208053ef01efdc806c08016d902228c80043f03b400060800283082728803c1ecd800038080007107abf08064074d78006c0801279003c308038080019100f100820a03172c01ea2f7ee800543e403000aa080cea500210480be08025130782a08014080972b000e6880dc064bc000380273d00004080b5ff00154880a412d00000180803d1f05fb108222083a4f50000a480460803dab016b0080ae1a7e7c001e9cec880026080008904e94481542939ac002a3f61e0011002540000180243d0017208008e90081cc8002b56be8001e08000351050f4805208001c90d74a880200800b5d0027f8800a080007f0a9d348072080009708000fb01c171003c0b66b804d42bfdd000b019b9500034035da8001a08016930085dc8022080024b0838508044135448001c080d021000270801a0c9a3c00100800aa903f2dc8036080df4b0045908074,
  0xaeb70c0012085ae80030080275f001b1880380800161058f188058081a5a50000a88060086c86b000048804a28f864000c021a3c003603fb80040008005fb004980848608815570000b480140459ac001811d50c00c64b7db0000a0806dc10046748020770e54000a0800a8100712880080817cdb0021b8800625fa0c000617e0000088081019f0002d0801210d2ec000c0801835004d1c80144600dc002a3f959800244603100010661ad0006e08254150000c480120806fd30003d0803a08010391cebac800e080078b004340804e08012fd02f4c4806c08079a3000a3c809a080855d0003a8801402c1d00060054a1000660877fc02f408007550168ac84f60804dfb008730802a0803f0b03f0fc80842a7df4002a01bf6000060bdf9c00660806d990006a8803c0809b27001cb080322fba2c006602af200030081f951000080801c,
  0x800c9d0e1ef4800c059574002c0816b9500032c803a63394800089c77c8003a0363fc00020e91b0003a080035519bbf480cc0b48dc00ba080155f07881083840803607002da8827c08070c30062d0807e08042dd010fa480020803f790008f0805808003ad00ce408032080b7a9001a2c801208007c3021f28802e081a5af000a448026082d9d9000070809c0ae8480016080cd150007bc80f2080035f353a98803408002cf05b6e0805a782f04001a0803b890039f880280801541000ca880140801df90190008054022018007c08002d70184e08032068e9c00180800ce500f6648046081a33b0000c08038080041b8267f084500a524f3000010801008032750025b0803e080076d3edba480a002234400aa075d000234100002b20cb888088082106d0000788026080152b000ee48016035430004805418000b41a63580008092338000a08072cd0049d4802001d5b400760721c80066,
  0x8027a70056a0806e5591fc00240a0c6c02a6080023303ce9084b608042910035b480fa0802fab005b508008083a80001608001bb2c2c2c801a125020003c0800107069b18801605af240006ca8db000020800b8d00251c8076031f80000601a4cc0018628f14003628000034d1d08802ad5405c008087911c003a045510005a0800e752df5dc802a0f046800322bdc8c001208009f5004d80802208005ab0298d480082b6dfc004ecd98d00070597690002a0801b55018cfc815e0800a3101ca6084840808f4b004e4882c60804e1d003c64800c93f944001c08001250614f4802a0803e0902e39880620800ab519f1cc801810ebd4000a0803d4303a6e08014023bd8003a080015d06351c800604a748000c3c906000440838f17000068808208700c300009c801a08004cf6d9460800608f00c0072080032b150970803023f390015a,
  0x4318cc00045aa5cc001408002d70058c4800608008cbd3e848802a04076c00f00801c8104fd1480ca27f180000e4424440082080037100516081b87b9d1002bc0a7dd80032427dec0100bfed4c004e080003505452880140930acf0000108028028e00006209124bd0000148004080653f0151ec8044764a6400281dc7b4009e080015102eae08028080028304245081162374ac0174080313900a58c800401c284001a080002b080003d079b8100040d1dd80050050818004001f7b8002a08001cf0b9a3c80320803d6f02116080720af46c00ee812e2000988c04d00268399360006e18331402ca08014990015b0801e080048b006724802218d7d0004a083abbb0000ac801e0219a0005208005f3029b8c801e08002f9006fc08006080007f080010711b0d5001e080be79001ba8800c080276d0577e0801e080e02d0005c4809e080045ddb25188004,
  0x800c83001c988020047578003a08012410c65ac8014080f3d7001f54801e080061700c3a080220800b1101e86480240800a3d3f2424801e12b358002c05b60001780800b6f026250808c08000df014938812a0ec13c00a29713a000200297e000242182a8002408002815ed2d08030082d4610000d0801e080215b02ac7c809482125c003e0369d0000604c03c00223c1b00007808004a90061508008348a0000be08000e50288fc802a080050b02145080148bf59800580800779007f08802c03a900001e3769fc003601dc98016008046c9007a5883cc080013300d80080b001bbe0003437570800984a8b88002807f9c8000208841fd0000c4800a045d2000385557d0002a584164004814b75400d60819b0b0004e080980800a49017a708106080c8ed00162c813e0809fe5000168800c08019fd02cbb0800206a3e40024,
  0x10a7440012080c6850008c0800a080013d08001f302097d0026080102b213be0809008004cd00bd40804808257a50000d082b608011d708265c800c262e24002a080ca370004f8802408003a9075570805a080cc190033b4800c1000011b01bac801808006550d071c803c12bcc40008147d6c0016086990500006080680c27b0000a0801ca501509c848002bb2400c6d75d100006081cf6900141c801e0801fa500694880743a82c0004e0800cb90528bc8022080020b1a4a2080141cc268000c080025f6d8e60800608020ab001d9c803c08f2e25000014802ad84378006cb7eb7000b206899402700bab3401103b301400d004410c011001eca400a80800c95017ce481187eac2c02ee63aef0001202ad8c003e2f7910001c49a868001e080ac09007a948008035d640042230d38002401bd00001805a95000360800cb304caec8016,
  0x656bcc00160802923000de0801808007c900e2b0801a080085304e8bc80220831ff90002b880485bcae800620da614001e0800ceb001f488036cd95bc008a2831d8004808000974c34d8808408028bb0159d080600802173001db080580802bcd03ff6080140c9098007c08041bd00300080e40838ec700034880c0080c77f00283882c47ab110000205c7640052197cb8007808000c7014ce882604f65880208080544902c1488074080ec7b003860806a02df84000808027a70007dc801208003a93606c880365f926c00100c62640086080152b044540804e18638c001e0805e49000bc8802a2f9a4c00220802669001530803c2772d800541f7b50001205c01c00e60815b4700104082620800d8b145bcc806c080a06100a74c803c0ac7fdd00000c80360804f070168c080380800139075f10812608007d30fe41480dc08878c9000054803e0d6490019e1a93e40018,
  0xe6450001c080036d048be880027bc7c40012080247f00e0b080040808f1d001848807e032f640080080010d144f2c81f60800b510aaa0080fc080916700049884c40cb08000420806217000d4c800c080038f47476c801c038ea40024096615f00000c800e19c5380010418d580024080029300c4e08044081ca690012588072080758b00047c808e4ef7f800243f2910008c74d7b8001c2525400032044b3c0024086c56f00002c807c6cbcdc001882ec9c009e0800a8500a690801808001330a97808042080187d02be1c807007985400260844f29000050805a08113c01a20800515c1e2e880de08007d300362485e8084844b0000fc80560801f990098e0801602d4ec004e5c6ad800a42246f000606a1ff000286fac80004a39e43400960212c0000608004e1034924800c088a18500008c800c08035a100082480280b5ddc0014,
  0xda2800012da7ec4004408010730016c4809a08011e70019e0805a08009050033e48156080343701614080da02350c044e8573d0000801b8200012080a2130022c4802a08c5b8000a08062dd01785c8030085ad5b00012c800c081059d002b2c80300802c2f0367a480260837d0000c2d7418005e019d1c008c050ffc0004c6954c008c0d8934000c086c2f300006480c6080006708000a7038c81009605e42c0258026474002a0800f950211108016047cf4000c08025310072e4804e08009590bca9080065184b4002a0801741000e1085e408002591e04e8800c1e0cd0000c3361d800100800d2112c498800ecac4cc004602697000080800065080007f03df41001c09790a5000018802a20088c002a08f6c790000608024024f4800ae1d0c6401340fbb94007608015c5051378809008004d5005718805c0800dab0033b0805e08004a902fb2c80c2,
  0x95664000e0800269940f40802e1ed494024e561aa800280800eb71afce8800808000350b8838802429a3e0002e080094d0080ac80a2118200000c080dbeb000f488024b1a9e00152066a04018a08129e5000498801a11ad7c002e1ac1a8004a0800b2900a8648024851c8c001208009a3179df88088038b9800960806fd300947480140801b47000b5c804227f41000a6c4be0400a86e23d400fe0945b8001216ca74002808016e100a26c805408727e7000054805608020c30133d081900800b030469b081ee031d7402b808003df14ab2c800a496830000e020e94003002bccc0052d854300018080d6c7001140800e082e75d000074805a080108511045080a8080109d207a6080282465d0003e08002a10057c4801c08002cf080034700e31d0032080a97f001b088076080108700e7848002123068005e0800de500101480a879c62c001e,
  0x8000c50800115174ffd000208457f3000118803c080038b08006cd0060e100b8b989500042025ddc002c03f69401d4080ae05005824812c8503dc03c608208cf0000b881bc0507b0002a662cd4001c080010f08002cf01070500020801b2f0042808058081c4bf0008108026080363b00664480460812eb1002aa8802a081eab10002f4806c080116f0bb134801e0800755012930803208205570006f480767797c0001a2664a4002e0809f6d003b1080180810f37002b808006080175d02978480120818697001fb0801aa387dc0046043770003804a420000a06ccb40030080a88f00a68c80840816c63000ce4802a080554f0026d08078080dbc7000de0831408087dd002008812c0803a130393a0803608008a500418480b81246ec007e08e2463000018806e051b5c00220807beb003588807408045d9012100801008002ab01ad60804e04463400cc466e24002a08002ef07471880180c0498001408009e3001a008052,
  0x579a18005808007bb013518800e08025d902abb4806c080032903d504803c08129d300094c803c08085e100134c8040b7f8dc0044088c03900007c8012080009522a30880b201c04400140ebc2400280801d7b039c548020080109103d84c80180803afd008ddc80360a1c5bf00001080840882caf000028801c080094f002d90801e0800097080040905a7ed007a3a8b8000160198e4003c106854004409851c0084080078d10b4648006080194904e640810e0803dc9002354802e037f3800080803419000458807806a6e8028c03f150016208001df58d7b4807208045530005b8830e080b85500353c805e080035b01dc70802c174428003c082643d000b20802e080244301e5c480540823167000bac807a26966800042b9fe00002080486d000d3480122d9b48004208abb4002e083ada5000618806c0802a83002280806602457c001e0b1828000c080045d0062a08008080070900aeb0803a,
  0x8371530005dc80bc0b5ed4000a0807d3f000cc0800e08016552a41d4802a09a7599000010806408002c500de788012080042d00be4480080a5adc003c754e640046080191b001b30806203360402020800e6b01e8b881b602cf4c027e33aa20001008000c504a580807e100001308000651dfde5003e0adf6800960801343002c1480464d59b0008c08046430081b88042080031d00ea5c80220808a5f00f9f08048b8da60001a080a7c900be64800c01af0c0030335324003608002bd08003d7021a19000a0800c3100135c801e0805c0f000d088060080ed0700241880ea08008db005d9c803c0874a40006080319f00942080200809af3005020801008003d100a200801a051ee400547b049c00180352fc01500802a9d0096448054524774003408000e9080016f28a8bd045650533800600802327002f58807a08004e106e41c80660806779021158802408001eb267f508046080b11f00972c80440c86cc5000004802a,
  0x81037f000d78801ec3c46400187c93c40042071b48004c080385300258080787e987001fe080038f08004fd004d950138081ecb30000848138145df4021c08001cf0800277016b3d0186083b70500057080080273e0000c11f668005a6561bc000601ae780016089dcc0050344e1c000c080ba070005a4802208005d10594608024134088002c081cded0004c08006080ac610001948012084247b0000d0802a0814917000704805e01f980001408002d70391a8800a26e44c002008008150070e4803039040c0022080006786bc20803c140ec8000808024f5003c28802a08000c501981480300803b59000884803048d7d4000c082d4df000064803020017401320800b89001e6887a8080001f07225880440fb9900064081e1490000a88026080e90f002ddc800a08007b50127c8800e081047b0004ac805808003f50379bc802408622270000248006040f980074ce6da0000a,
  0x8047cb0040ec803c04d10c005c563bac00dca3f70400b62cb390011889c52001160801ddb00160c810c03aaac003e080052900382084c608005d506954c80180698f40032080051704864080060801369046d6c8072082b24700007080661d9cb4000c080a625001934800a0800a31159be8801e35694c000208022f7007108807e07880c005e02022000c608140210002f4803c04ac1c0002ad069800c4082a4990000f0802002d53000100800c07019110803c083b3b900019880185c623800ba425f94003220e0f00222c11624000603a8e0003a0801bd70836ac840a08007456ce33880c408c0f95000090810a080062302624c809c03459400220800071b16000803c0390d8001ed8ee44004467a8ac00100bc4540072080300102cac0800cd221d8000e0800d21110bdc800a483fa8002c0800a61011aa0800c,
  0x90ded3000014812a05c53805000cdf18004040f0c80092048884001812a94c000c099355300001c80420801c8b00228880180805315002f98800a08000a314a0e480240807c67000a8c80ae08eb7050000308026649bd4000601ab780010dacb380044292b70008a6fe6540004dbce94001a08018eb002620801e2cff24000a080363700a23080727a6a9c00060800233062ca080a20801e01002c04800c08002a11632b48062080040902b600802a208ed4000a045d68013a081f06900028c80c0080642100094c814299786001a63f107c040e081c80b0003f880fa01b89400200635bc000a08004eb0075f0801a08047c301aa0480040807735000c3c801a115300000a080075100cf6c800c790d04001208006d9013470800e1b5a14001801da2c00a03e02440048073104000c1b3414002a080dcc70005888042,
  0x821623000430804202c1ec005a08008051b97288016081ceb900021c80540801bc500264c80060800373040c688050026368000cd042c000fc04052800a00811cf900028880080b19283000008803cb95880002e9ca68c003e080144d00ad48802218ee7400b4080fe05004adc801a0803383006a18800a0dc6a400863e0458004208005d52fb55c8022085bcaf000060800802f470005808005771744e0803008072250048c0807e08027c1001c74829a0802ff50103b082460800b2d01cd64808a080016703edf080f80800737431900803609cc6400460ac9f800080b21d8001e08001b102141c800408032cb0046a4800e0ae1b800181e5c68004208000ef00fca4800a0801073001830801a0350540042080003508000ad050529001208015bb1e60148072050350007605f94c0008420aac0040080010f0800115049c45018605f2c800a80800241080042d008e09003c08007c31d9ac08032,
  0x8f2f2d00001c802a08016db0fe6f080340803ad500550880320804a0f000404800a1ded10005a097b2df00000c80200200cc005808018eb00e01c8474080065b0493ec80140800815040abc805a4b47f8003008513eb00020880b2080292300228c812e01d308000c08005b3357dd0801e0802d1f0011d480c050f0cc005a089f4d3000020800408004e1a8c918800e084c5b500004480960aaef0002a044914000439e2a40006100007f02f028804e081caa5001524806e08000e30800175031cd1003408002570974e880629d14ec002a081a0a10005b0809a0a338c001a0866d03000158803c080020b166b5080240800cb502af5880580e6e0800fc0800239088fe08018081a34b00009080380800c5f006b80809a19644c001404ed24002808005a7232434804a080ef2f0009408006080b9b700059c81de08006550032e88146081c8c008e0800053080018d310dd1028a10c0ac010c046254000c0326f4003e,
  0x8014990227a480520e733000740a18341000008807c01f89001e6080107b3ee76480ae09884610000188132020d0c009608023b103af0880ea0800f5b08664c8002080023300ade0803608000fb4cdf0c806408565f700020480b608006f743b3408012082588b000454807208018c1000c9880160a45b9300000c803808000c5487c7c8048139e640292080013901cea8806208003b36d918c8006081e715000248801205eaa4006408317ff000504804411e93c00120800eef5bf880802e991f2c002c0bb648f0000048034812004001803531c00780bb32c001a080fc4f002210800c08044c901caf8807808000b50c284880100a3de80098086fd190001b8825c0853ce300030081d60800e9b07f804807802bc5401d2080187d07a940800c080056501d328806e080fdc9000fa4800603a940000a08016930018e4802c081de1500103c808e71f74800cc56736000d20800bcb2a1d348042063f78004a,
  0x80a46300042080265c333c006c0800107080079d00e615001806b39c000a08010af001968800e08015490d2a948016080701f000c308062064d2400840f13c400660420f800fc6eed6000420800a390f2ecc8040025efc003c080016704d604801808263d700045c80326888100016676d94004808001cd02f6f480666aad48001a08007e1033acc801e08005bf0098a880720b88a4007808001f70a2fd480a008000c105eeb48006a95ee8003c080007108000e52a15c1004808137a1000210806e080630500023c800a019bc00138984570026c82adf800360671e4007e022c30011e08014b1048594814a080006508000ad07404101e897e470003cb64db8007e080935500094480300802239082f6c80160800a9f0119708012080c2210033b48006080048b58c440801a0801fa50052248042390f58004802c9a8006a08000ad080023904890d003e080062f010a688054080062b020e008006,
  0x8047ed002f748042080009d0435408082080012500c21c8140b781ec004208004e1004c58802e0801a9300990c80182b2b94000e1776700028080c2a70002408006942bdc00800801e2b0073548012080028321d270805415bb28015a08001e709e8a482ba127ac002400d1b400078052a900076603d2c00260800f6700e2b8801289d25c005a3f3140002208019cf0035c4801455a55400940390e40054080c1bd00081c8026080014b08001c903df29001c0f618000300800db70136208078169ad000e65df7940078a1c684002808010c9001c44802a029e50003c08006b950ae88803c08004fd085f20805cc64688012c0826aa3000a7081720a70f400020807ea700360880040830b3f000060800c0802597003a98806c08063c1005c70805c02fcd800ac0800509005d60800617f8d40050081d3ab00052c80f41fac7c04da0800449020c58803c,
  0x3c0a8000c08021590c0d50803242c5fc00cc44c9fc003604f778006a080350907299c801a5800002b83d1ec04079f980003008001c908001cd00fba1007e07ef8400f6432af803f80c1c7800285f854802a0089d18006c2639a0001e0809ab70004ec8026aa31680010080038b011b38803839d988004008012bf3fce5880080f6308003c67e040002a01fdfc0036080044512350080240800f170011c880ae0805ced00ceec800a08009430c3f18800c0804fd902f670800e08008dd00fe3c806a2f5bc0000ebbf9ac00600381bc01600800241008b14806e097d6800c4067a4005ca080dae90001a480800802e2d0908a4800c080b58d0002bc8052adc6d0002004c37000362b92d400660810d110001b8800a08001f34069ec801e08261b9000078803608769bb000054803c080017f00d1dc80080800599b4ca8480760cf9180002,
  0x5a18240030080194900113480384df0fc001c16ed8c0042080048128e048802008005a7003b38803a081b833000204800e022258002a08001190c5734802408191150001548072558988001c0492c0003e0800293035ac480040801499001b0c802c08279f10000ac810e0c6068017e0a37c4071c082fecf0000bc80040809d61007bcc804808a12a900003c80328bd4b8000a03d98c00266e3c98002251ede4001a080c7cf000440801639b64c0008086a31300011c800c0406b4001863986c003a081097f0015a8803c08002e31cc6b08024,
]

theorem S0 : RSFrame.seg 52065024000000 52065024997294 0x410400000110510514000114504114414515515411554515155410114144514554555155555504155554554555545555555155555515155555515555155555555555555555155555555555555555555555554555555555155555555555555545555555555555545554555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555554555545555555555555555155555555555554555555555555555555555555555555555555555555555555155515555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555155555555555555545555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065023991808 0x0 D0 7970 = true := by decide +kernel

theorem F : RSFrame.finOK 52065024000000 52065025000000 52065024997294 0x410400000110510514000114504114414515515411554515155410114144514554555155555504155554554555545555555155555515155555515555155555555555555555155555555555555555555555554555555555155555555555555545555555555555545554555155555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555554555545555555555555555155555555555554555555555555555555555555555555555555555555555555155515555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555155555555555555545555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065024 * 1000000 ≤ n → n < 52065025 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065024000000 52065023991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065024 <= b) (hhi : b < 52065025) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065024 52065025 RSData.cov b hb hlo hhi
