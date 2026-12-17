-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065399
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:24.551708+00:00
-- url     : https://prove2.me/submissions/688b2184-f353-4ab9-8e1a-9f394278bd30

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065399. Every even n in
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
  0x9355d700003880d8033bd80108223cb8002a081990d0013fc801c08020b9016ee48026080017b08002d706aea1005a0814ea50001f48016080ef9b0015008020080011508006a1013e4100760438e400ba080061738b1a0802a089ea40030080436900045c803608008f5008940802abecc1400ec03db9403d2104d50002e14bbb40014037b1c00042ad1ac000608014b700187880180802275016f68800c0800b291126508090080010d06e5b081fe08001c9008bd481e60ba4c800260ad57c000a027e28006805670800dc08005097b99c0806008003f52eaa008006024abc006202a91000300801183005050801808000df0d6120803c3e5408000a080022d1a946c803844f23c001608023c9009cd8803c080305b061b00803e177a84004c0801ab909162c801e1844d0000e08004a9037cb4800a0803703000a80806e4528940054080586f000f4c809c71e00c15a6,
  0x800599011b30802e46f1040032aa24900016ac65e4000611fcb8002a082609900012c80260800cb5027328800c0571c000a2046934004e1e06e0007c0337f804ca080108500d2dc805e60103800540d85d00050352cf00072080038b23293c8052229848004e08013f3005a9c806c08066b9003444800811a25c014208027550099c0809608095ad000bf48248080017508006d300c1cd0010080026b01460480022061e000160800c5b015e1c8012080052914121080140801ec70021c88066119e4c00120800de701ea58807e08017cb012d3480180823ffb000134801203df1800160800b9b26778c8038029e6c001e08002b300f1f080040800bfb277bd8801a080986b00050c80a20819f7b0004108004080c55f008e68816208004b10031d481da04467003960800685006edc80263be148000a0e0bd40032080c4b7004d20814a04ae94003608036bb006fa080b4,
  0xb7772c001c0802f1100228c8024089690d000054803e080b963005f50805812d3e000782f3b50000608327d70000e480780803347070b54801a091f00007808000bf01b17080ee080395b002c1c81dc08045610024ac800a02ce6800545dcfc00146080ad3f00217c80043b74bc00608a2ea4000e08076b700809080040806ee9000c188012080e8eb0026ac80784bd23c00360800be1a4fb3880ba080c37f00092481ac09c72401260e6d50004e026b4c001e086895100002880220800a75a6c59c820c080084105135c8034080236300dd7c800c08041bd001f8c800c080156708aa2c805a0800a810016b0808c0b12480036080164f023674800608024c5030fe080220811d350003e480200800989001f7c817e080042501122082f4a0915802fa04d10c0032080029310eaa0808403a678004808059db001a788010115008000e08011e710333480ba0800b3f009b7880180809395004d48803c,
  0x1cec4003c08024b5074aac800c02bf0c007208f60d3000010801c08316e700004880c0080003d26fe38806e080040f0192a48030029114005208c9fbf0000488026080098f00bb6480760800cf105640081f2731d0c000e08002391840008070080374900072082160832b3f0008dc81220292d000100800b3f00f390806808f809f00004080066e575c002408000a70842ec801e0827ed700041080ac0800269013068839608120830013ec803e0525b000703d6950002408002c500a488803202731c00fc0d535c0024076b04000408000f10fdfa48014085490500013c80480795d4000a020e5000d819e06000c2081b56900164c82448fedc4016e1a4618001408411bf000410800a047784004803b2bc001a08051e30029c8800c08001eb06b9e0809408e37c5000048801407055000600308b00024332cc800ae10000252102d4801801ad040498,
  0x12a1bc001008004ff005fac801a4aed18003c2837500034da6a7800a8080011506e898804a08013f30135f48064089b90f0000248032080b9d10005088010080357b01f9c8801808000e311ba888006080d8fb00056480140800e21009ed4805802bd34000c93a8b400020800c89061b68801c09687000a8080001168a6c0800c08bb5bf000078804e04a85c002454e7fc00141253fc00126e1c08003c08005db002d80802e08453a10004a4802c2ab36c003008002c516f33c819c1039a40048db1a1c01500801ad705d44485280804a7d004434803e066db8006008104210006c8801e3c22ac002808008710025148084080010f080015b247e6d000808059b3000f348018080127101648c802401b8cc0006091cf000720295c4000c384fdc00189f603400d606ba48003c08007c3026100804a6c562c0070080637700033c80568dde20004e,
  0x27f4a400b40514ec0008080215902897c80660856fa50000b08006175f84004e0801345000bf8801e08007cf01724c80060824f2f000260800a08001b11a6cf48026031040000614854400360bf5d800100828b2500013880d2080694f00035481224aadc0011e08002f5031cbc8648080ee7300129c808c4171b400780808c27000584800a0681a8001a039b8c001008005c9019b0c80180800d03014d5480c0080524b000bf4803014c16c00a2080326f001590800e031a6c001e01c0a8000409159000020847d4f00017c800ac4f518001808a263500001880440804f19006f808012080020903235c800a35c6b80008a6b3880018974048001c08000250a3a70803e08045d9004d5c808aa62ac000ae098c0c009c080576d00058c8156081428b002c00846808d157f000050811a08f774002e082e66f00006080ae078d7400320e3f200042,
  0x277600046029afc00060800407022cf880241beb800026080109102d0c4803c088073b000164807c0253bc00080800f0b004e5c803a6d4940006628adfc0030081084300011480240800511086cac8042080107b04e8b8800208a65370000a480100e702400020800e2f00bfe081720800065169194814408005fb0100ec812209c710015a99d20c028a0c4e2801b005d47800e808024050196088038172ca8000c0800dc90058f080100fe6d0000eabebe4003408003df0973448014040694000417a60c001e08019810185a0801e08038c5001944807e4976280038080009508001c9021279000a0800133814a3481f818708c0312098a3002fcbf1d180012131cfc00120800175013d30801c059c8800965b7ab4002403231c0026080007f7cf328803c041c60000a02a054006608019ab001080804208000b50156e48054,
  0x80009d0800125059871009634672c0130245a8403020800a4907fca0802e08006d902340c803008018c10730bc802a0f9270000ec404e4004208005ab0a9190816c080279d00586883bc9e3960006c0507b80070323a78005608009f500939480220959d2700001880183465a800140800a7b00166080b8753cf0002608011630039bc801e0803f65011558808e08027ef00d1ac801a4f482800844a3350002235c34c00380263a400120801bd702a3b880220470dc0020d045fc00b80802dc500a284803804fc94006a0801bf701c5c083c20849b4d00007c80f007abe4000c72550c002e08013ed002f58802a080d7bd000bac80660804dc900046880120800e1d00863480740b5a0c00fc81c20c03c40808af10001ec80860911d5d00001080660426940012b25740000a085e255000054803803e8ac006008018b3000d0c803c1c01240012,
  0x800f6b2bd8e48024045ebc01000800a397e840c80441aa4f4000408000c501b14487a608010af34d258801808085d3005f38802408005c92f9e00803c260cc800162b2bc4004208001a300b1d8802a08044ab0228e4801e0801181196338801e08014b122b6cc801408000611552fc809a0e03700006c2937c00442fcbe4006408003c7006f0c800c080332f0004ec80f808070c700b96c80880802e01087e04801875a164000c08443650001a480d2520e90002603e3740006081ceb9000478800a9eb2b40006080009708000e5047bf9007a080bf87000b4480280801591001d04800606c46800480c55f801b06bca7801fa080371b000e0c81000800265015e94805a081700b000630801808838fd0000c0815603636c005a080e4190050a0805c17e228001e080e369005e54802488220c0006080201b0151b8800a0806fbf01a76c80380670ac001c089b14002408009770057b48032,
  0x8bd4400180801c8b01b7ac80be080193106f8d080e60579c400303b3054030c080871700f0ac82880ec5f4000410401c0018082fa9d00066c803c0819ab1001e0c804a02e2f801f210f504000c083c3b300004480161aee30000608021a10062ac803208092c5000dc0803c0801cc900eb2880b40a172000ac080096b0018a880560292dc002208451c700004880240efa90000c0a3cc800c008001b113add880da18840400580800bcf3f1b0c8018080089b001ca4800c080085f002e1480303280a4001404bf94002402d2cc01000701dc04200801b370199ec81ce08002bd0b016080500c9c4000460841c4b000144801a08001190b6e00801809f4300016134664001e08001eb0177d8805423a6c00060080074b0cc0008026080c8110007c4800608008ad0e82588054081173b00010080301e1360004808000c10800503022191002e0edbc4008c,
  0xcf22a000522cff7c001209001bf0000188008080047f09c83885a4080013d17bf80802c080009d0800115053fa9000c080827b0002308048080007104ce80801e0802cef04426c8030081d71f0000dc8018080046920c9bc804008093f700039c80a4080f941000194808e080010d00def0806208038dd0026cc802a26bb680024074090003c0775d8001c08007f71c194080540421980002227bcc008a080004f080065b05fe0100122c7ff4000408179e1000e9480300801835025e24802052c3cc007c0803b2100e6c48006d31190005a080179b005f1c8026049a50001c0800c31009c1883c208006c5046b64803408011a10026dc83d4025844005806b22c0008082e50500049c8076080158304f2a8800e72e33c003a080002b9194e880ea08008cb00dc2c80540801cb7013b5480060802353000ae0803808002e7073a50800c0800ad901ec3880100803059001698808c0806e00040080cf610002a08014070e88004e,
  0x6404400061f1d30000e08008bf3e84d48016080363b0024188102070dc400183a58ac00f64756680006044fdc02ca08005bf003eb8817608003470073f4801c08005150030fc818e09e5e0700000880060900f40018071d64002a0805fc50015b880129aa7c4000a08015bb0da40080381e7a500004020f280024080091d39a740813e080009d080017b01f8fd01e808006113b499481c67ea968002cd6c070002e74196c00121c82d00050080f7e70001f0819603246c02ea0800a97161e9080880800b1506fea080081e73100060655b700012080166f0139c4801c080276d0005dc8020083d7ef00005c8088080040f586ecc8006081c45f0002e8803c08079d5006a20803608013f3004f14800c080015d07092c80080800dcd0183c4800cbdc9140018080234501483c80a6080006126833880ae0a2953b00000c81c8080692f00648c820a0800a8b20bab8804e080176302aa44803e,
  0x94752300000c8104080bc230083ec824a03406800324d85bc0024093a339000014808e0986d000320451ac0066143680008808000fb01905080f046839000860800647025c64811e09a1280050080059526da18803c0803103003110802a022f0c012a990c7800540800683007e608024080055dadf1d8801801ad18002606256c0058080358f0004748062099da8000608254c900084480041551fc00842c3094001e0cbd90001403879800040800805051a2080561cac3c00a007407c011a028e00004208004b10800611003aa50342419d4800d4080ac8b0007f080042038f8006e080389900e0fc801e7de570003474c1d800b4080775900e6a080f2150bec008e08012af0c46e0802608027b3000a3482820803e2300473081bc0814287000248800c0800fb30c5a8080302b0360001008058c100120080140a8bc8005e,
  0x8029c3019ae880020800cc7399d94806063748c00de0801da7005828801e0800c6d1c402c803c0814e6100076480b2079860016808049e50004b08276063114002c08842c00121e86a8003408015b503f000806e080317f08035c803c080bc450004fc807ea2c830030a0a6e63300000c802a01a1a8002c0df4f0001208001f300a4b480120801093002738805e6d5dd401500803b5f001eb4800e08008cb05fcb080540800e2f677998801e0812e41000b84802a08000613fffe880ee0229ec010831566c000816c22c0030021104000c08020c501309c801e2843f80004c58ec000a408027af0027588018080aa6b000158819008011fb12d21880ec70be90019e03c0d400101a09340038288964005a0801fbb1108d081200802abb026bf080dc08041ef000408801e02004c00061dd450001a0802bf90558c480280f372c00300836bef0004bc818c,
  0x8003e5006750820401d8f8000820ccf8000a080022d09777c8078080024b4374e48006109c680026080127d001e1c80281170cc00060801bd105da80801425aac800781d7e380054034ac0000602cbcc0024102194005a5c90080010080771d013e48803e080c82700034481aa044a3800de0823d3d0003ac800408010a5002514801e1a3c880044080002b08002770a5ec10042157b14006403312c009208032ad001b10846e0e93e40268080102b0074ac806c036fb4002aa03d88005a0807a930018cc80060800757004d58802a08087cb0028d48002080057709e3608004033be8001810d1a800e40805d47000960800c080085d066e588032082b3250006d480c4134bbc001404634c001608002dd057be8800e1001a4006402aaa400a8082c8c30001448008080043f2ce19c80049962c4004208007d301cf98804e01f26c0072,
  0x809a1b000394828808000bf06ddb480ac0b8f8c024808000b594baf4821403843c006c218de4005440542c000c08018b902a0b4807e080024105eb00804e080011b080025f0e6e15000204fba0000a98b2b4004481a3fc00ea0800089080015d0256d1001c085865500016880c0cb2d2800267876fc000c9a3b64021084c614016203361000760800e6b62aaa4805c080413300346480120687c80006080701f001dbc800408035e701fd94800608001af012678806e151e64007e0c18b0006a080064900837c801e0800029100007f1753e100480800d2d3e9df0803c08001cd0218e8802404917000ae0803d730210b480128a0750008c08009350782a883b8080010d0285a8802a092b83300000c802c0832e310008e48004094601700000c80fc7af19c0044c8e864002822c9bc009808050d5002e1c80040800e750014ac80060800a750114008062081825d00011c806a423e28018c,
  0x80040f09b46c8026081f94300071081a4aeac88027c24d0d002be0801279004574800a4de680008608457d900005c800aa9b120001e0e2074001a08132a1000230804602e3ec00500802383002684800a081a3050000f0805a080068503f1ec800c080467b04b624801e08000e301f1e8801a0800a811682d480100800d554880f4801e08021c10febf8806008004cf008e08808608002cf0057f48004082f34d000084802a107250000203ed4c002e14cd9001f8080838f0035a08410082d0ef000680802a08001af08003c7018065010e080030514c290828852e100000a0800d791fc3d480422fcaa8005a08008db00eea480480800097080012551ce9500e49d00ec0018b373cc0012080112d000f78800808058b5004198802413d95000180804c01008d80802a080076d00b5548028181a64000e2ca8c000282c607000560bb454001c080078d0130d480063f2880001a0ecf2c00cc,
  0x801471258bb8833657a5cc00f2080038b99e61880420800883086e0c8040080952d0003e4805a01c500001a2cd88c00180802d4301d03c809a06b2f8003e080103f00196480540202b40012080747b0014e0806a081d1bb0004448038080017f03f4b480420801a2d0828e8801834c958002e0803c9700f4ec80023a2b78002402ee800024167b8800d008000a3080038f0642d90002182ef4000a0b118000380801d3f0007d08040080273500b2b08114083c79f000348831e0801ad70106d4831244647800860801073252bcc80040cff84004404e674000c0800119053efc8012414f1000521c9ca400c6080001116f80080140806d39000f28802a08004a3036a648024080004946dbf480901b418c001e0800053080008b0e33e1001608001070450cc80561cc11800480bf5a800480a14f800760c86ac009c080220300ebec804a5b783000280805da90139e080a2,
  0x8165130002a0803e0cd80c1000004804605ba58008c080293f0258808006045d1c001c0c68ac006e08060e901b8e0808408001670270388094151bf0004808017f30010e0800e17057c002408033c108087c8028098f94002c08006d900283480240800277144434808406f014002409c136f00001c81ea0801499049b48800e28459401e0d504fc0558081f1a70006048004056e2c00180800d4f063bac8060a43f7c000808023090065ec80120803c71049610803a0cfa8c002a1a6c88001e10000130fbf04808c0800101080052901eba500220526500060080061736beb08030023fd0005c08049e10003e8806432019000260800ae500145480340f189c001e080085d009d80806e0aa474007015297c005c081d37700039480300b369c002a0ce1e8005aaacb7c000a0801669068190809022b27000ea083b6a70002f48210613dac023a,
  0xb3330b0000088016815cf400200825a630002748082063738005a0876a3500015c80020803fbf013e10800409ab48001e082e2590000e480360806427025fe080480808ebd000270806e08014e702147c80409eac9c0054189d44007e05de70000c0801619004038805c083314b0001008102080adff00805c8022081d071000af884b00394f8001422e130003a08003a140d1548062088aed7000028800cb316a00028080bafd005310806c08008150357788002479114016008355c0050068e4c009008008ad012404801846b09400240801f670a739c800c08233fb00006480de082e9430005a88060084a41700003881686548f8001601b9cc004896fef40024080937300039c801802f4e4009e8a65d800dc084ad050000f080200821cbb00007081181e3540053408000fb00e1d880f6080069d243b6480140800955002ef48034186054000801fa540016,
  0x805125007fc4806a289cf8004208009230159e4801208007bb08cee0802601aaf4005808001370875f4815008001cd08007130093550012080493d03ee20801e0804e5f00447c801a080009733e170804c362aa8006c08003b33c06008006080881f007cbc8002080007f5e46b080180801d7d0010c080720d633400a20804e190079b880c001a8e8009c09362f100002082aa080061f6e1b94807a080009d080040901aca9010008033a308191881ee7c195c00b208021e50651a8805056b41800ae08928ff00009480580f660c002032825c000a0806faf014868807e08054eb01aa54800cdaeaf400840565740068261aac006004265c0042080a0ab003f9880c045b8b8007007b9d8000629e884003052707c001e1ecd2000500824019000b80803614784405f808cb92f00003c80c808005ab006e1480125fa35001ba405dbc000e5b11e0001c081c0190001988038,
  0x80699701a244800e0611e000060800133080028d00edf5000a080da290015c08012080050b0398948044081a9a7000604800a08000b508e800803001b1e000320808d5b0004dc806a08016930020e8802608469270000c481140800c1101cfe480d802c42c00ea08341270008b0828208002a1017e948252081b395000098825e0803457000f8c800a5cbf9800020803b4500084480700800c95029c7c8030080630d008bbc803c08013ed0d6bcc801e08d00000420946ab90000248054ad9b2c003c080017f08002c505cc95006608007090f86d0801a2d503c000c0800a9900a52c802403ac34003471ca3c0084d6e06c000206639800040800d0f001c808054080011500fcd880240801c3304ec908006154bb4001a576a700004080718003c091ec8d00003080f008000293db09080302124900048080019902f100827e026a4c03d2081be2900136080220800821072ef4803808013bb097324802a08017b3217a38801e,
  0x31e174003608000b35b822880620446bc000c03ef9c004e5400500396081b6af000a64848c0842c5f000194814a04c408001e080035f12c78480280a0e76300000c80080c4960b000004801005120400180811f2d0004a480120a95d8005a02d7bc000208000d30172908058080043f077e208054030f18004496c410000aa8b7b4000c092653b00000c81260801ead006bb88050492e780036080811d006b3c8096080cb87000e0080280e86b000247ea00800420805c51003954807e171b28001808034af00cd0880120804c4b002f6480080802c410036c480223eb74000241512d8010e08004cf0fbbbc842e0808249004d808154152e08005a77559c002606f7b8005a080bedb000b24807c14d954007e047b5001445f89680026088f6ff00008c800c0e132c001208021c1001ae0807001d7c000600fa0800042,
  0x80251903c38080a00801ad70009c08084324e2800142a13f0003c0374f800062c0ccc000c08046c7000a1c80b2080166f0011d0802608231d90003448018159dc4003a0a4e20002c08010030128f88150107138000a089810100003c80302a4704000608005294ec64880e418fd20002618499400480254bc011e0808675001698845008016133179e8833c080751f0022b080020800fd30c0a0c801c08070570067d48026185e280090087238002408094630047c0804c080183b0d65788014080033b018e0080360802aeb0008bc80160cd93800140871e33000140801c1f4ce800c8090decd00003880360d1f8c0048c851e4000a0ac81800682134b8000a080136d001ca480060800751039888801a080019105918c80120803ad502d9e080061744240028080114504e75c804e02287800140200000042080d12d0002a480060800a1f333a30802e,
  0x7d80c00070255a20003c01fa88016803868801e8080024164df98800a08005f30dcf8c80020804b6d004990807811e0c000f00462e0004c5ba6b800a4080247f07bd008196060dbc002002245c001c2846c400480800b1500486c800808006ad019504802e080793f0150608014050e18006ac984fc0032080040f01090080464b378c008a080819d00066080542b9a88000808003d7004c1880a00800925149178803e09a4cc00a212f608004c0d48500158035960007802ea50003008002955b3c7080700805e21022e308026032f5403a8045014013602c50802b408002e72257408070080153d004620802a1516bc0012211ae8000c0800de50124b0808c08002c534b838802808003c7051bb880060800595005eec804808001af5b0ac48006082f90b0000c0801e080159b1c3a4c80020ac30000b234a994000e,
  0x81bd790000dc81300a407c064808021a107158c807412abd40018d74e8c001e86ae18000a054924000c080043f00f63c808c0bfc24002424f2fc0016280000372ec10801e44892c005602c91800dc08005bf002a90802c0554c80006080aed1009ee48004080158300501c8024019af400785f08a4001a4f2818001802fcc8003608173330001fc80643e0574002606dbc8010c080951700189080020803d9100b5cc810e0327d000a808017c900cc80840608009ad005b748072080599f018750821e04adf4017808032cf0032dc801408006cd004b648004081bb8300084c800e080878500078880041041f000260806d270013c4801c0802b990a785c805a080524b005328809808ab380004080c6dd0067e0801e08039230028ec800808005b39d71ac800a080002f09804080262f29ac00661d57f801ce33d43c0172c9e8680074,
  0x8903dd000114808a080002f0d6f3882f0522ce8001208033cb05f71c816220a41003520800d3f0185f480420c136800300800c11002358802aadaffc001485e83c001808005d100b1d48022595ff800240800a63365bb08008c6f4000052290cc400cc01f41c00420802aeb00c840803238bf54000a0a5af800427be8140026047698006602bc3c007c0817b87002afc801a0801a4d000a008052080002f080061f079135001e7cd9a0009803767001260dde9c00cc16f13c01ba08000b513ed988152080010708b52c83e4080321708371c801624ae00000804ff70005a51856400340844bcf00003c803c6e18c4004e08004254233c08036080023903f7a480420800a8b053a3080480800029a21d4080500802e030335e0804006d0e000d80800f4703a890804a0800557007d74800a05941800260c6a8a900000480821783980026,
  0x80002f1a6b148204080076d0105cc83aa0808f6500a0d8806479eea0025801e93000720538ec002a604ae8004e7b219c0006080110b049dd080020800c1100d174803002aa3c002e08018eb02acf0801e0894211000024801a08010390017208012080024b031604807e125740001208007090082fc803008053b9000794800a0800d81002508802a08030230008048012080150b05fcd08054082b43b0009788074080044f0a2b20800c0846ca50002c88030080064100c4b881f235759c024008eafc043608000d3080035f029b69000c08008e101d9408006081f4210000b4800208050fb006830809608c874d00002c801201d1a0004e08019fd01d1d4809012fb540016080015d2f65f88030080246b013578804206c42c003ea80f9800460800101080042701c23d000e194690000a0800a1f007fd480260438b0000602c9bc0046080226300091880180a5d380006080125f291894807802d4d40090,
  0x836670000c40372800204e2318004c0800f4d58d2208068110870005e080263500e214800c08000df08001612ed4fd003008009fd24eb74801a080cb530009c880640962a00038073af0007257c90400220827b8005a04c434000c0833947000474801208019ed001278803e08003d110679c801c08022e1003ccc802431452c004e0800fb5000fc0805608018ad00272c8028080019902cd9c8018080067f03e46c809c088244500002480605f769c000e0834af900010083d8180b30035408009f76b0078800608007cf0c6764808e0807c37001c80800c08002a10059b88032083344006a08009a9002850801408097c3001658804602bdf40012080138709d1288054c033f000d208000ad080015d0eba0500203e0804001813b3ec002a089d0e500002880047c5cc0003008004271e4320803008003714acb8080360803b59005124803608001a500ea48805a080f60700014480b60210980022,
  0x8002331e459c800c42d8cc003205cac800340800a6f0167a08026080010d02e5d4800a080009502a240808c764c480034080002908000532031c1004a0583340022031f08008c080052f004030804c08002412710f880184d99580042b0eca400140c260470000048082883c08000609d328500000c80b015a054004008008ef140994843206e1d8031a0f2b9c00600800fa108630c8064031a0400181b7eb4008a236388000e09191d300001c80060807d4500eba0801608084830008dc801e2d4518008c08010a5001460808808004430053d0809208024d90039c4804c0380f4001807d5440018080041b01b894808c09a034000c08b7cc008405a1dc00340804fd9022f14806208cad000340800269231a3880680b44e800ca08005ab0050dc80140801ba701967c830c080060d005b04821cb45d5c02562c94600002470aa40046,
  0x80169300998c801c08001df04ac4c80142d1544001002e53c0060677a6c005608000d303d978805816855800145457a0003c067dd8006007af18009c08050a1000af083c4080002b052f3880322781ec004c1ab1ac0110080beb70007dc838a063e6800341810500002d3fa5c001c0802e010026ac8066178638005c03bd1000400918ea7000030800c08000b508002230c6e5900085e5658008e08020ed00bf7c804827215400420803749001f38803c08026830bc5808018080010f1e66f0803c0802063048f7880120800239915b7c8026c4dbd8000612b06c001c080038f073eb4806c5d1f7400d20802ddf00f9d88032080492b00c7c483240829935000094802e22452000080801a2d06c17080e208001b704a16c810e080042502d8d080e008000bf080010d024971051013a270002e07ee6400260805c5100096880180ee6b800100819169000318802a,
  0x1f1934009628123802d60aca4f900000c81800805c0b00ab6c80200c02a4004c4aedf4005a84b9d0000801a140000608127d3000e148006080033d0dd518801808000c10135f8803608028db01ad948006081d95d000080800a9e7da400563d61c000be039a4401340803e0500493c82f4084d1a300007c805a08000890800199019c41004e6e18fc00060d382800180807aed013478801612b73c00240804e9b0104dc80847aef5c002a073728003c0800cfb0262e08006080035b03096c815208000efcb3a1083ee374034001ea9bd380014080e8a900017080228b2f0c002c0cc5fa30000048042080478902759080105112f000080800455020b60809608193b50001ac80a008002f5011fac800c080135d0029c480182a9a14009002ce1400bcadd78401d806627c0138084e30d0001bc80720800be9001ad08002d19bc40018081212100419c803c,
  0x2f6e8020608009ad20ef3c80720419f80028080075504e3a8804e05f67c0036080038f027840812009120000aa036acc004e0f28f0019008000111b7470804408004270d09d880ac08005d105a0f08050080d531000190803011bf30009a1b311400f608069df018f9081580821df3000ec08016080087100d1ac808c0805dc1018ee4807213f258004608046d5000c3c80d4731a04004818ebac03dc08479510001a4800e320d8000040800e75001b7880062e40c400180805e69011a5480361cb030006c080009504378880200a0992900000880c00bd57802200801d95001098810a08015d700342480120804d810031c08012050924000a080025f2639288054080116f16f3e0801a0801a2f0adaac801209066800a208049d301273c804808082cf00047c8028a7bcec0062062a200028081618f0000f080484cb240006601a91c00ec6220b40034,
  0x2c3fc002e0800455031680804808016130525308008229d20004666cdec002c1a23dc00880809e6f0008f4808c08f3001000034861e08005d1618cc88018080585b0012f880a008032cb02ef9880d20393fc002025dbf400820802a13047f40806e08059890045c4801c080041900b5d4800205d908001608000a708005a701ad85006c0825ca500030c800208006d90140608006081c2170005d4800c192044000a080004f05f2f8802008006b9028df880820857b8f00006c8008080003d1d4d7cc03408016b502b1f480060800d1300cea080180805b870065d0807e2665440024080149913221c803808d644001c25a22c01bc79c5b401400bab24001204bd480028022f380080080060d0040e880880eb6380146d264b401fe86d80000120806c970077fc80460802d4d00ae9080540801609020da880384e8678008e3c75e4004a08045c70205d880cc19dcb00034,
  0x80003b3a3ab8806c089ea9700003082fc023a9800fc080a1e300290082b80ab95000a008002dd0ad6108020d40770000608a30ff000044800a032070000201d164000a080049dc0ffa8811c080052f038b60802e080075503b8bc80a2600c00014a080051b14af6c803c8b66bc004e0801e17001ab8804e0800e950042fc801401ba540036058a78007e87043c0016080003d0e2e00802008008a50055c0803a08001df1d2b6c804e0800e4b03d1108018347b80014001a6000406735b34014a080092b0322e0802408f6e8001a09b39c002204f620007e0cb3ac032a083df000320cbe84001e08ff500036082f6410003ec800608066e3007d4880180800287024268804608001a302ff64801e080024b01944080065fb92c00085f789c00a80837d4003a0800fd90fb3a0801e21a734001e081d2ff001c08803c11fbb0004a,
  0xd9878003c081224d0000f0800c08000fb17d138801a080dc3100011c800c08011d7376d24801c0800c6d0c15b480024430900016080006b08003a902b6d500c0080043f007434809008001191dd93c80661bdc08009e06ed4c003c09afb4008808072cb00a464802c08016130e9dc4806401fe540072080dc85003c9080920801a5100b0b480360801d9f065600874e187e6c0050080025f015d3c804208021e90013c080160800925072c54805a03d0e0004a4aa6c400100800abd51c3cc801e0801025000ff0808a0937ed90000248024080206500080480c88238bc00426d79000066080100301379c8012022b50006c08002dd0800301007889000a230814000e0837ca9000068800a183b940014082d9190004cc8028209b74001201c188001808e1629000048802608018a72280c4801c14562c00900528fc00a42c86b40154080028704b2dc8002c161f0003a080431f006d44802a,
  0x80112700c434804e08098a7001e8880d0080008b0718688030080061f03f3d881560840ee500029480aa7401f800fc0805f350006b0802812a8c0003c080f8f9001578802419e1800056a7b22c002e08002bd0be398803c08000f1019500806c080224b015768805c0800989017a7081c6997a4c00960800b2d4374d880268c72fc00166c1440001208aa237000024800209c08d9000008805403013000b40807af50004b880700800133012048806cb21190004ab8624c034e078d6000280803659003090801e080359b033834800e081a53d0000b8800a32889c00ba080247f057bd0800e080328d000c6480be1448b8019a0800061027dc4802ec3a7e8005c0805903000370801c08002f55bd058801451f9d000c40800097051288800808003733550b88076080220900486c82661000035228e60810e784c0c002e040d58009e0804f7b0006ac800c4b628400404646f40006,
  0x800241268674800c78a9ec002a08001b101b480801a08a590d0000d4800a092f8800420814287000954803608004a96f1bd880fe3b69fc0028080004f325674800c038904004e08004bd0121f88096080010101a55c80b008003550057f482340800c95002824810c0800dc76cd7ac8032064bb80004080005308002f50acd710092080002f0a8ebc8040081f90d0000fc801e080009708002ef04b751004408001bb089948801c02ffd0000c08041590012788056081da07001a5c80dc08c2ec012208efd6d000010807e08058b5005aec8100a9df94019e0427f800360800529005fc4803608024d70a3e6080440299c80030024ad80168080015d080078d00c7b902ca429cc40096027298001208001cd050c448064080149f010374808c08005270c5ecc803408108b300015c803c091e79f00002480a808e1eef00003c80aa08568a5000320804647e26c004e08100e1000b8880140800107074290802808090250027c0804201e8f4008c,
  0x80081500ed30800e0802629002d4c802208058d500135080b40800ae7027d38809208005573ca7b48478080003505b2b48372080010f080011514bb310138cf3a20002408018ad001ae880062265fc000608006fd040b0080362bbfcc002608271750000b880520f677400260ad588005228d57400080bd63400065f9f48002a108efc0066080098f00c02880120800e8f001874801c08059f501ccec801a08003b90105e880360820c8f00063480361ee9f000425a0494000a08055630002e881b8112aa8009c030190013e105a9c03301d5a2c000a080014b04dd6080b6d7ef4c0034080f7f1000a448008084a85b00008c807008117f7000594800601ef90001a0920ec004e08c03590000408240080003d080006ba426c100047ef078004805ad3800780802285018288801e08008e1088884804e08008bf001f2080480801f910ec6108060080025f01f1d0800e04e1e40004,
  0xa4a520008808004c75b5b708122252ff400185d417400780800685002fcc802a080043f01eb18804608008cb002c4c80200374d4000ada34a800260854e0300035c801eb2dbd000280809fc70001e08032080028720ce84804e080006703ee608004224f88004e1eabcc007815f39c004e472d1000240800293becbd880383a964800a0149da800aa0802d43011cec85f40c346e7000004829a37e8f800186e24980024080160718f010803408001071a1438800c08006f72dc0f0801804c9e0000c6abfa8001208001b1072834800c4acbbc0036083dbd7000060800630ad7c00084b56ec000c0800eb90072748064534c9c00020801bbf01e760800a08025070005f4810a080026508e9e88034080176301db508032b1ccf4004808007cd5ad12c800a0801247000f48807808002ef0c241880121062240078084aad100030c8002080014b00e4408058,
  0x26f5400180cae64003a0800035070e908104080015100d228800c03509000888c1420003854b590001e0269d400a608012292621b88020026df8005a068d140016490758001e08018d90014f480240dfa3400140a13331000014807c3f6294001ad80d100018092a44b000040803c080146f0062788088080c719000258805c082924b00020082280817ea9000b3082686f2ca002a00d3020003808350a50000b080c408004eb0067c8803c63c2d000780234c0009e08002ef0751b4800a0811d5300045081141c9cc80020193fe8000a034f44000ed1a54800060a0088d000014801e0802fe704e9d080123ea0c40018080023308002dd00f5fd00480803277002f2c8018039a8400e208007550040f8824e651574037e08002591b12e0804802e6d000160b7c24001e08029d70ae198802402d06000b60800ce300cd64808a,
  0x1c88b000f0841cf004f80802029025600805a022384002408013d90717c4807c0801e4d00219c802408015cd30111c80180807fc90009848030080009722697480860cfef80004100003b1508a0802a08089b9001fa480440d93e4000408006ad00813c80126190680050d60588006c04102001d208009430159fc81b6082e62d00039081040802e1f003e7882ee1b1cfc000c0b2edc002e450588001208001d301eedc801a0806689016f60803606343c0022251b5000140822b9d0011c88024020240002804f5f0006002475000861ce61400040350dc0012540ee8002c0800761012260803c023db800580800125434f2880ce08f24cd00003480160800061025cb0819e08002ef00c93c82fc032d740016080009701aa9080360800f4f040284802423f15400a808008838e72bc830c08024f701a46c80cc08008dd0106ec80083af624006c,
  0xb84fc041e080097101929080305e51b00002081a94d0000c4803a080038b005508801e0801c73000d2c80020c17a800400801381016458803c0d9fe00212081b54001e0bec40008e3aee7c00080804d33014dec80460803fdd0584e8800c0800be12a9630805c108058000a080012508005d10197ad0048080370700041480ce0802b4f03f81880d22aae0404860807901010dc8800a2febb4008608001c939ddf88042080da7100029c801808001e70106b480d208027730059508012080b2810021ac803a089e1c1000018801e08066cd0002f480186d8f9c002a08127fd001728801e0812c2f0007a4801ea11180004408006a100888880280801181003648807862b6f8005008011fb10cbf8801c08001cd07a3a0800e4bc7f40006080e8e10002088040ad4f18003c0800977001ec08036080e70500276c822a0473000046ba9a5c002608190a30000c88016080043f2cd384805008020ff03c98c80c6,
  0x8009a35766ec803a095c700042083a0c30001d4805608007ed06a54081b02bf420026808004453d5f3080e0a8065001ae1d0184001e16d14800380e3c980006051b3c00400800eb90a27bc80060801127002970811c2fb4c800040801fb50bc190807a08017f3020164804c080374900074480d20800017080008384ef41019e29bb2400863aa5b8000608015c101cc9c802e080035b0e7bd0801e080032b8fdb948044080059505cda480ea081125500113881540800f4d2961308080193390027a080003b6a3d04810450c65400ba02cf60005e0800b5d39fd5c802c3f58940040027c9c005608251e90005208064046188009637449c0174080614b00111c81b0070854000c103d0400260800191029980801208019b50f8cb4800abeb6a80020080039701cf8880580800c4102569880bc080098f3872e0805a0c34fc00420800509004508809c1cb3d001c2,
  0x800e95007830828e080be5d00063c82c60803109000908801008017d504d928801e080224b0023c4802c8eec6400480800c5b0de6ac80b40803cdf00867480520198d8000c08000dfce69a0801a2546e400160816a23000240805c09fc28008a09129e1000044803a10000050800025d86c0140a208136c9001d1c801402c13401380e521c002e08001a302c088806e080009505cbfc80220fcd3800d808003290a68d880e00a5e69b00000881260804cfd01d30c81c8029d6403303913f4002a0890739000038800a9cfc9c001e08ce57f00004880bc08002f902cce0800a01ac3400020a6e35d00000880be080040f010b2480140801327002344805202e98000300800e71055fe0804291490400c2080009d209de881c00806a7b00ef88803e34304c002865cde4002401b57c0032d86560002e0741b4000608083cb0007f880020801ec501b75480467e80e8005a0acfd40008,
  0x800089044f288020080bb6100357880a62e5f54002a08003550bb4288024080075702892080660c00e400300f7f14002408001611df694809c0800059051dec806c02994c0072080197900a218800c0d00e0004a0804a030003ec80ea0802159009848802408102590001f080a603ffb401b20800971015dc080c03b7040003a08315400b02b2fa400120800a31009fe8808a080095f04cacc801601abc80026080ed370005b48294080130d00e45c81f8035f540088080024149b4d4800e08005650a8ab8800a43995c0054033ce400aa081958000c0800eb700c530800a080128f257484801202bc980002029554001c0832039000084801a0ad9007000008800408083290022208060080121f0211208072080b4170006e480484392fc005468d5c400e40473f4035c091ebc0006080cde5000148803408002090800923007cb100500800977d7ec90801c0852fe70001088024,
  0x80244105f11880b6a64a4c0010080042d136b24801e0dd01000c8080520900056080729d483c013c080006b038d0c815008074dd0002ac8036035fb800e00a06e01000008808406b9b000ae08295910001c483de41ee68009a0804ea10066cc80062a3768000e08017d5009094805208004ff0ad38880620803a5100097c8154080b21300077480260604a00048080a97f000530800c0c85e80028080892d0001f8806c01f9b000300476d000d20344f4024e038630002202190c00080800557086fcc803a080bd8b002148803c05979000da2f44c40262bafbe8012e3a035400de031ca000480a29f9f000010801808024bb079660800c080051502285882a60801f51001f94801606897000500803517000910806602f294000a080032905e110803cd1ecf8003c08148fd000ae080fc080036d080038b0041e900ae08001f30e40cc815833def4000a,
  0x2c65a000345073d8001a05b6ac002a080f0a30002308028080017b1b7920803e080076d007c7c804e08006df007468805807e6d8007a08ffe4100001480fc08016db0224a4802408124ab000b8480180b87e63000004806008006b9021ae4802aa6f360000c204958002e08b46fd000084800e08406a300011080700814765000b10804e0801aff000dbc803e3270b80054217fd0004208029d5003f6483dc0a8320100000c815608005cf19882880e628c2f4005e0805d4f00e1c0800c080020b0506b8806208002814c7aec800496f96c008009b972100001480160815a5b0014d0804408008bf00368880160800f43001bb480327d6f3800f00802a4f000b9880e4080ce51000410828008026dd00e5b0803e0801079006c44802408499930000c4800a0af6f800ba08001a51221fc806e0804061002618826a9d2ebc0046080115938512880ec08024850031f08022080009509d5548024143d9c00606d08fc0006,
  0x8dd0a5000034800a3e1990001a08078850036948006105d90008209aee4000608000e56ecee080021af50c001c5ac06c0044083ba4300031c802a6d30a8003408016af01c6e080069c49a400240218c4010808009a9897e1c8122554048006a02ce4402520ccb400230443560002a08ca4ab0000148018069c4c001008014d50f1c5c800c0803b7b0671ac800c0f02ac0092a488c800340807dfb0033008024cbd558002a08000c508000e30edf6d002c0802a5f0048ec80542083f400164a5e4800b408002cf00cf30804e082155d00009c8068080326b0004ac801c0802755020d3c812c080010d11a24c80da885aa0005210000a71b894c81b20800e572d25b88018080c1790003688006433f0c00780fbb2400e201fc98049e0820bc9000144803e182c30002e10000c7017dcc806c08006fb07f53c801e080016109ae00810e08233dd0000e48002,
  0x80022d05b80c80060eb1580024518ac0004e4b833400069aaaa800025d799c005a080c69100212080a808224b90004308124080382100a57880f80800293025258805e08002e7044724800808009ef002f6c80300829cc3000824801808008715e597c80a032748c00c60800043a80930806c0800577bbf1b8803c087ae000ae0800ddb00180c806c998c340158080185500829c802408f6203000014805a30000028f4d00c2aa17169c01b80801727027854804c08007d303d08c80aa0801a6b00125080a60fc75c001e0810097005418808644efc400ba22ba1800360804f4900092c802a668de8001e08024f500c88c80160801d71094fe080381aaf5000460800373009da48068080045d198a2480a22f4110016c08f6911000048807e0888109000024801207b588000261d81c001025df64036808004a900ba6481380e4fbc032a1e3560003a080035b0075248014,
  0xec37c009002906401220806d27000bd8801642f384001208004cd69ff48802a08000595d75e4809e080729b004c88802802d888001e4e8c1c00c008001cd012b94809c0ea63c035063d384003c0614bc00060b7190001cccdf98005a0812515000bdc80300800be91aa6e4800e1fb1b800960389bc01d4204ea402dc01ec04002e0801475106800800e0800133080024b01e58500040800ffd00539480061fdcd000240802da9042b58802a08065fb0002dc801a025f0000b808014a100987080840800e3b000fd880746fe320004808002ef007010804608025f9000abc802603554800402c04a8000e0808143001e948126050d1000460801d630090e480307688c400120800049080007f04ee41002408008c3002dd8800e0a5f1c049c08523bb00024c802a080a1c3000690805008000970343f0800a080b249000744802a08020b1023b388012088687f0000b48048,
  0x801a7b000f50802808005ad190aa080b40802ac500223880ea01bcfc01aa0800097067890803c080078b1e7698817608098b100064c80a80801b250dffdc8006052750026236ff6c00e60801345008bc0801808015670d44508028080170902b2c080a21ef0fc00420801da7032c588054118530005407d4780072080006b7830b480de056c58000802d908004e08001a300a604805a30f9f8001808238eb000128800a080226300e274801208007b501d040806222eee4008a08005cb03cbd8806408005f3008820805c080006d08002830c0059014e02c16c028a20c79801440822bf70006d08054105788002408109990001c0802211136c003ebc348000b4080551b00d058833008003a958e148802a0800de70012ec804c025884003c08086b7000b64808408002e312c12c8018dc1a8400380803ff10017fc800c2227cc002a0801445000bc0801c0a76b8000208021fb0107748004,
  0x800107018b1080c20821e2d0000d48166080587301176081d40e64780032081c46300011c806008028bb00079c80fa1e5e20006e03251c009602c6a8000a080b3c500741c80360803e0f002ad880020803d1900341c807834978400c6080050b016e5881a80e7af8012e080c3a700032c805e0804c7f019bf080323c019400160868f690001e0804a1d3794006408047dd00a914801e080103d0049f8800e86a9a4003c080472f004d7480040801a0301563c80420800c830098b8807e08002d73f13d480303ed5c4011408074390005348068080bf7100a5c480fc743cd4004c08137c900038481d020197c021c099004001c08005fbd8fb64812026f214000e080c3ef00026880120806179000b9c804c089791b00009c803c08003f500449480361f58b8000c083a23d000420800608001370310ec80080800d815fbc04803c0390f4000c080d9390036ec80220800241382230815c09ff780044,
  0x962f8001e24acfc001608012d10046b080240803761001968800c01f77000360e1da4000e9fced8000c0a08700070382dd0001a08001391d935c80181b284c01740801bd7108f448022d03d40000c01d35800180800059162be8801803ea48007ab9062c0034080438b032d3c827e01a3b0010e08000b32443348052080b1b90005108038080006b08000a7730841006a08102df0003cc801808c272b00009c81f808001611b3414838c08003cb01ab1c801204edd00048080083f002a8080526af35c001a1cc9a80016071994002004fe4400526c133800440804229000650802a11bf24000a0800a210051d8800608455ff00030c804e08000251c080080e0080ac630022c08354026128000a08067e50012b48090168da4001808003a90064bc80200349c40028080097704f1ac801a0800071021c5080700801ba708f7908030080017f034ad08120,
  0x288c5404e208008bd98fae081660ba50400020808e75000e90801208002ab013d6c808230d158002002024800a63e505c0006081474f003150806e99e12c00d208000c1074bf0802e4da51c003008257b3000d8c801e0801b9100781881ec2871c0000e2f8304001801f19c004808000e9157444801208b94000469cbe74003e33cea80130080184d13b01884740806f110066f0802c03929800480805b3d006b08800c0b6e7000960323b4003a080ecc30000f080782590e00026028754000c0823c5f00008c803a13d928012608119ad0001bc80120829acd000078800808bdc9d000038805239b37c004a08119a50002b080a6081188d0004ec80260802c9304c768804601e6fc00380de53c005a08001f7080063d010989014e0800c912295cc81ce71a390003e41ac2c012c251ccc021c01d1f4002e0800fbb5ffa488368,
  0x23ea0001803a2d000400803ff100105080088ffb600004549df8005629b3b4002a3a28a8006c0800c6106928080a80801c19003fd0801008004b10258308054081c39d0002e88078080812f00076883ba08020ab01ab8c8020083fe40018aa626c000c080144502948c802a0254c8001e07b18400420e2e580010080170f022758806201bbe4004c0801d4b00413480181600ec00622da6b8008e2f553c02406f32dc00b408002391486bc816810f3d4008c034334004002cdb400320403e8008a08000e3080025f08b09d001608001c1009d38803ca283d0000208000c70b3414801205edc8003a0800de7010dc48032080099b7963f080663ca18c00340800f1744b38c8056082e421000af0800c08002c5089ea880ba0800c6d026ecc80e808000c7080062301584d40680800cbb02cb9c80180803a6d001c048016481638004a080083f05c63c8148,
  0x80143300cbac80b402097c000e080040f80e928800408008ad0046208018081e5590000908012080230900be8c8012ac0e480032080044f00fc7c80466570d8008408a570007a08004938d889c804c08000e901775483f208029110715008090080154133ef2080a0b9d06000e610fbf4033c080078d04a63c80dc0800397a2a224800208027e300a360809611708c005208031450058508006080033b0058d4802c0800c5f00662c800a3195d8003c1cd160008c0ff148001c0803c710644d0802aa3869c002408004cfbd027c805c068dc400660623500024080035b01a068801c022ad000320800e71001e4480609f00dc00e2080049da652e8802c082204f00007082ec0805f09003dc8800c0801bbf17b440800808000a308001a5357951012008043f1012d9080d6080570501b5ac84aa0a647000540807e61003a6880140800bdd0822e0808a085ff35000064801602fd60001e080003d096cb48002,
  0x8045ad0157a480321f30700064cfbb0800240806e8100024080ba0800e4b001914800208075f5004738801098da3800f0080366100a818808c0a1aba3000010802a080222b075cec802a0809e0b003038816e08052a5001a9c808e08106d90000f0807808000710800083064e61006601ab2c001408030b900913480f62cbf40054a080002908000b5058345001e0800ce5784e3080320802777002c44804608000654b72008042040c5c000c18d044000e22b4e80006084a7df00006480220ce0280050080013908001df01d579001c8a252000840801229000df88032d870e4005a083c0df000200801c08026cb00c8888006ac2fb4007e0813fbd002c40808c14a628020808002b3005da88062080f0ad00025c801e04eed80052061a64002c08052970029e4804608000ad08001eb0cdfb101d005aa90004e18ae5c006408001b104bf3c80b40804a0300d584800e2ff908019002c148001a10000610f63c48064,
  0x80026501ddf880580804c3301ff98800209b342d000014800a080035b50f0a08080038da0001e6de6bc002401cec4003c0804ac5038954800a0800b7b0153f08062850de40030cf2aec000a080100312874880d251cc3c015e08071ad001388817408042f103cdf0842a0811ae50016ec817c92aebc00b855bb64000c0800239338d848060638ae4001208007d314a1f88018083e8a90002e88078080504500ed7880420802753000d14800208020a10064f080180e444000d0080144d1067a080661dac3c0032228370001808000b557df4080049be5a80032162c14000a0804ab10024c0802001af8000641aafa8006e08003a103dc648072080d0c100695880780802cad0796b881b0d2d04800720800c0725f844842a0800373006bd0815e0800d1f051e8c805e091465b00004880d82d8e08000e38e264002408035bd04638480222ccee000060212dc0030,
  0x81dff50002b48024037d7400dc08055790006e48018aaa3b4003eaed490022e1e106405ec0800067313b3c800608003b9292e308096080079d00407480260801069001fa880180ba3580012ad94040028099b4c00a40805873004f54801002001c000e0b6870006a08121d50012fc8032080a5cb002f08803408067c1002af0800208553a500007c8004080009703c9e480546b7e040038080007f08000a305599500c4080055d7d41ec8012080038f43e240803c0b0a480008080abb9000d48802221c54c0038163bf4006c065b34008204d208005a08004a3004ecc80d208003ad301110800e080f47f00322c8034081fde30001d4801a080146f023ed8813002be1804f20800bb901db8c846ebb4ad8004e0810967001f148008080205100b504800c080266f098e1c800c080051565ae8480409e68ec000209a718001c0800397004da080380806d7b000a908018032440000c,
  0x1c98d8003c0806e15000480801e154ca400060800641531cd88006080006502790c806e0801a17006b30800a080028d06a9148014c2296400cc32941c002e0cc4200140080a88f000820810e1a032400180803e0505f9cc80360dcdd80022112d7c00660806c190033a880120806d7f0004bc8048141f9c003617a078007a04a7f404e60ed2a8028808d849f000068802408007452bdaa0800c0959085000028800401998000960aa0f3100000c8024339fb4003008003470060e480140807aed00029c800ac57f90000c27256800120800265080042701062d000c08002d70ad5d4802a0803c3500ce88801a0802f27003ecc801610e7080048082f0800b41eae3000b40804325001c68802608c688f0000148022b605c80072082e34300009c80540804db30291fc80a20800c8917dd088054080295d02a000809c0800161536e38801ea80abc00140809cd90021148054,
  0x800137013a108008080042700554080ac40b078001208029650009e4801808000a304647c87ee3cb128004208022250026548004080121d004c748012080026b01abf8806c3c1290001a1d837c001c0a7192d00000c803208069a3000520800a030b9400c02fa54c009c08003d10a044c806c180cb4003e1b3640003631cf0c00183d6d44000401b9fc000c06dc1400620801ab903f94080120806c8f000334801808042c5004d74802408004e11e9164802274fbe000363f279c0056035308002e22338c006e15bad00022080b49d00363c8024039ef4000e083801b000508808a9305b4007e1afdc8014e8096640152191068011a4b8344005a08082f1000b3085640800b9b001d1880120806f2f010504801608079b7003d98803c0801e6d0106e0800c545748004401d0800016080214101ffbc808a088aab70000c08024,
  0x80094310d694825e084b371000078812e0800e1d2699bc82b214eb680060080275f07b248807e0801583038bb4800a01e22800920efccc004008010fd000dbc800609eb3800182af5b8006008001c928ea38805c083c167000040800a038c9401166830800052086b94100006c803850c1dc000a08054530006a8800c080003b080008308a0c1008a0800d81015474805c028ce4006c0800b5d01d92c81a82268cc0152080027709c8d88004090720051802881000d8530740000601f4b40004080c655000d4480260af8a0005208000b5040944810818d07400020cf0f8001880b6d80076080e419000d14802a08008cb156df88042080058f02dbf4801e0fc73800181e2e38006c08f8b000bc080050b15c5488066083c8950004ac806001c63c00100803d2100129c80120c4728000c22d310002c1c2ec8000c06cf200028,
  0x3296a8002287735c0014084b8d10000448016080207d049200803208000710712b48004070f2c00360863851000048804a08133730025fc80a8080073700bc0c80041cb714001e3987000056049ffc0030080d8cd0023d480a6223db8004202ccf4000e08000fb063fb8803a03be440060b9423400fc080000d15a11c802c4b9c94002e08213cb000f7880b4080001708000b3338c41000c080050b04423880240d6260015040d4c001f2a7c2bc03b4082043700083480ae3456d800b40803f4100c750803608003a90b463c801e01e018002aa5bacc005003488c000cbae26400e251c5b8001a4f11d40040080183b000a44800c080022d006f548002517ee8006002c90800420800e7101aaac8060080399b02bafc80ae08708d1000058818a080077900789c8032080115f0058d08028bce1400002080044f00385481260805dd70007708046,
  0x590a8004601c35c001a08080e70005188072d6af3c003008000950711c480a80805761002bc4813808000d308001f71112150046291468023c4a46d0009c070b28000a40f2fc0002080159705fc8080160800097080055d021835007e14efc80038027d28004608000e3080029503f02500120800071080020b04c189003806929800340800e2704cfe080300d8f00002a0807925000d5c839008006df00e6ac816e0853e4f0000908020080012508005f300efb1007808007db028780803c1ac9f80094103aa00024080092b118d88801a2b825c003001a96c002208004810084c080b6064264001e3027b800180c0c98001e08004b108b82c805e08e2300012080646700c6fc80020805c29000ec880940801ddb001fe0800808002e338cf5080223e0c7c02ae0dd03000ac94bdf8030215cb2401f2080080f03bf30806a08251c300023480560ef8d00082082692f000e4c804a,
  0x8113bd000260837008003770174c0800608006490284ac8014083514d0000a480120673780262027f540062080257300172080640407b8000e0800e2703e6248060439f04003a080614b00055881d00503d8000610de1c0004171a2c00620803067000d70801608016db00570c8050080050b03083c800a08000b308000bf02f6d1003e080673f003a3c8028080123101896c8006080d25900016884820800e6b001ab4809408000c502040c801a080056553ed388024081427f000590805808205ff0000c0804e1194b4019e3720d8013e03171c001403e35400340800e5d001b0c806c08007f70027fc806e603688003c531c10001026b3500002043db400481b48a4004eb6cf60003c01b50800760809e95000324807e080028d041e80806877f3f0011808187370001808048080019900e790807a0800841004d8c809c0bd8ec00789ba81400700804091015edc812e,
  0x8000a3754788805cc6d900003608031a9000ed480a80a51e400100801c1904f44c804808030d10026ac800e08019cf0053388028080534500d608801a03f854003c08028ed026df4807c08001f335dc5480ec0800ec33afebc82c80da8d4001201ccc8002c82d260002808174a10001b080b401e13800c25d64640150080011b066f14800608008add31878800a08041cb000474825acf70f0007008002390b92b0803206fc8c004006dd4c005423444400260800397085c788018080010f08002cf0972f9006a0841e370003fc800c2a593400020800509035b1880460827bbd000144801a0802581000fc8814e08155c3000ad4804a3125a8005208011a73aba74819a08007552bdbd0814203d16400a216198800380824421000118803a248c64003cba63e400180800d690394ec818c03a2fc000e68aec8000c033f700030620470006c0800cfb0049e8806c,
  0x19c4640006080aac9000c30800202725c0010080050300d0bc80320b00d8000a38c3c400060800a490042d88026081231f00025483763a275002820907a4000e08043f90005b080d60800133078aec802c08058a90004f4800608db22d000020801e08002a111b57c80047e0e040008080031d238994801c0805ca7027144801a3d34600018080149f0a77d0803c06c938009c080031300f980818c080041b013fd8800a081ee1b0000b4804e080068550ac188066216dbc0198080397900c0fc804879665c000e0800b4703751080727a011c00cc029c5400420800d1f00a1508024080043f97e688816201f2bc03c0080026b46b72480400800a9f4b50c48024080aced000984800208001f7009cb8800a277b6c00365ec188001e080004908002230994d5001406d66c00a008043a90013a4800608005650e35f8821e01c75c01de08000b30c05d08020043db0000a080e53f00381c8042,
  0x7f60a40030080045d09881480441d395c001808025930068bc804e1d4d1802100800043080007104c77900600805675000bd882c208015f700461481100800679017efc801008008e901aa9c804a16a59000422d28f4008e080079d7dca3080842478d800660520ec000808112370004e48016081ab4b000120801402369800100804ccd03acc8803c080092b01536080123c663c000e08001073de56080a01232a000a208026290374f481b60800301005310809607ae74001a0811a3b0000d0807c0e71980020080290300305880580ec118007e280c5c0098177c940184080016702cd3c80320803fe900e57080600807361001e7080fa03597c0042080cb9f00052880da08054b3007d8481f00903ae10000248062080007f080059502b101000c080139f000c38807608185ef001a34804e080004308003fb072421008612c634013c08025f9003bc4822e08173ed000d8081764f0e8c005a080159123e5e08052,
  0x8afdef000044803c08001250add34807e04396000880804e7903ab30807e084ce9d00030c802a080013731d880801a0806d3f000674804805a4240154109bcc01e00802c81001dc480080801f9106dfcc800c0800493005104800a02e6f8000e08005db5a43cc80900ca22c009608069c10089b081e002a29000ea45ee7c003a080044501240880200801bd901d40880242148e00036080033b022834806a0800ce535e860805a08015110bf8a4802a08021d70164b880e6080011901a234825008063f500138c804208000df0800373013cc900f2340184038e080015108006df017869000e080783500475c801208252f70000e880340800107ceae40801807dc70001e0800fe905d1d4800c0800ac1004164800c7839cc006c10b42c00a40816a9f0017b4805e8177580018080092f0045488030b2bdf8001807ccf800f80ac331b000008800a08708fd0000e4802a0812aaf00063080a408042cb00491880243cc5600292,
  0x80a691000614801209647af000028801c08004c101ac10802a02e824004a2de2e800a8d4ac58016808003f514429881560800097066af4803c0846e8b0001ac802454310c0058080240b0e628c802a034b480036096b26300000c800608007f7002940806c02143801462d016401d4080007104fcdc8142028b30004a05b364000a080023b01c848801e9835ec002009fb1400401ad8f4000e08008ad12aa30800a1849d4002a3b0088003008005ad2ab3888108039438008ca23100006c080863f000b18830c128810010c08118b50004f881100800b03bab2d880463629dc00a4080cbd70001c480280809e0b0013bc80084bf904001008010030e6e5c802a0801b590020d08002080021d012014802e06e5b0001a080572300b1dc801c0800581019b0c800c7a1e0402ee206e50013e0804ded01c0bc800c0acc5c00421f22280002,
  0x3b3c74000a080161901a3108020a9909000780802b55011540806c080028d006e78810e4bb324006c080019100fd6c80280b4624002a08001df08001f30818d1001408003770258c88016084149b0001ec80daa47d880058225c78010a812f14001c0801a87007464803c3673bc000c01a67c00720d8af800b6081d08100008c8096081e99b00014080640800de71f53d8803c08008333b9e80801808084cd000270804e21c8dc005a080390100120080080c2a10000c1a316801ce081b67100037480300ddc4400302abcb400ac0800841123ef4815c0800ab505eca4839008045c7001d0480bc080120d02af9480721db6d00046074a0c001e778f980050080265901aca880be45e54400a806bc9400de08051c100ae008024100000b9db318800229a0bc00100800f25001c1480020800511006c7080ee0828f0300006c807a08169b10008c080dc224e08003e,
  0x82d15d00009c800816fbf400420a03ba300001080420800bc3002344801816b544002aa4af88007223f7f4001c21d434009c0806dcd001fbc808c080ecc3001b5c80fc07e3ec011808003fb04700481e0112a4c038c08032e9031ea480d81468cc004e0800101080047f00ef31004e0803ee7045074801608005950030d88024080032906ba00800c0800ec30061f8802c08012cd0034f080300911b3b0000108088081d33b001560800218707c003419f584001208001612bb6f0800c3bae88001a08001fd0acc3c807e0819f6d00081880280800ef900235880c608021c100357c80561b9940000c08116ad00129880224026cc0018048ccc0086c7d758004206dae4002203e5e0000c1d61d8015062aa9800bc266d70018c08013bb28d678834c0800bb7005b808006080c20300705c804215c5700012a1145c00480811c1d000dd48338081d3050007048024,
  0x802d61044b7480840967da900000c83f002423400b60807e73000778800c08000291849c080460806b9f0058448074080055dbff2ac803a02f958001a2cd2b4003009f9bc001e03c4b8000c0803e09005e70801c080006d084348801e82d7840012b7f9a8008a080059500aee4803e0802af103d798809628f1a400d0084ca4100024c80e621f010007c082b0c90002b88302080be0900013c8244168504000201b57800105bc278001408001b7167f608090080025711d1c08018080024b3a267080348295d800020842271000484804e08002c5020c38801e0800a7508f1c480640800d7918f5c4802c080b2d3000c74804c08000530d94f4806c08019a900242480600800f5b17bf44810834acac025a08000e5981db8804008007d301a98882ee2b2534023a080116f1448e881140800fe9121ec0802a0824ecf00006c80080800bb7037e74800c2c8dfc000c080e545002d2c8006662ce0005e,
  0x845f3700004880060800e2f218cdc800e0823b1b0003508012080055115208480ac08167ad00252c803c080b31d00069c80120d7f28000c5d05a00044b2b628009a021054005a0808f4b000510803216f84c0012080079f1cfbc8804240eb8c00a20800133080016f08e8a100300a658000340800ce305476880260803e7700372480f6080f0e90006a0828e0800df300339484f25b6f60004c0a3f98000859c548000c0819d290000a0802208054a90003248056080098509763080dc08000e302c1788048088458002a05ed3400122a62100012b6a24c003208005172705d8801602610c003007d154001e0802a83042360802a07fd9400c07622c4008c02516c005408009d921ae4c802808007270239f4802c0807d770054a48012080e4d30035c0809a01e2340060429dd4007a0904dc1000038815a08088930008f4805422e384004804173c0060,
  0x8007575c58a4800603f7a0000a2b7334007a08029110005a8802e0800943002b2c801e27ea000014223bf8003c08000f108002090a3ae100ac08305c30008e88026080074f00235483546cbc5400160e68f800660800c5f0c33b4804e75a380006c0852f25000348805408001b1056a008558674610001208001671d658c800e0800761007bd080060804dfb0070e48082080026906ea00800e18cfac00720800287008b0080060315a40022082f43d0006f080200800a93ad1830802a0804c2100755c800c0807d4d00037c805a08e47df000010801c08000e93c4e1880240813f3f000cf0804a08003fd0218d480a608003c74a31308066d0fc1400b608008bd0029d880d07e6be801220502e4008a080238300a540802e3830ac00261206e8002a14b76c0058080d23b00024c805601b998057a0800737003bc481760800b655f47488022080002f142af480e608041650091b88028cd78080018,
  0x2bffc0030a1600c00240802f0500a93c80248238f400546a04a40028c4df94009c938c1c003c08001d305f244801e080254306aba8800c0b0c10003e06d21c000a1206000132084f30900003c808c0cc68c00540801d53000c8c8030b0f54c065a081dea5000298800c080529700ff5080540816009000628804c153e70001846cd400012080020b00ae6c804408266f90002bc80700348fc0042080290507be1080660800b110022748062080064733a7e080a608111970016d48074050d34003608000ad024500801008022e50ef6a0800c08084a9005b38800249c91c0058024594004210d8500056842fe400109879fc006c08000950da3dc80ba7294c8007e9046ec0156080038f0800745007dd100b6080a2230007ac83b2195000000c08352f900037881dc0801549001690801035a8d0001a0803001047b94800a0800251185718800e,
  0x3290240034088a28100009c813408008bf0af03c847e08020c50868088080080042d09d318805e4877ac00600881f25000054803c41e23c000e0819e67000178803408004b100930080260840fed0005bc80a0080c15b004fa4802a080086923772080540800dfd00cf18804208745bb00006c801a08007570cf1c0809603a5ac001c08005d1037914800602145000fe1d54ec0006080062f2095e8800a0800287080033b005bbd00260265580024083305f000160807c08cc28007a080634f00ccdc803c0895ce700004c81cc30441c000e081e31d00030880f003f6f800ae3088dc0010068514016406046c01120802ba508c34080242796480086adfd8c002a02cc6800582d36a80036d3212c01860800e5708259080841b1ff800da0803fdd00223c80d20801f9100f9d080d095079000fc080b61b004b1880d80816d29002cb88140080567100393880543984e00012,
  0x8002bd00783480600858940054038f1400240813d2f000bfc801608021130009d8806802d71800d208007ed7789fc8220093da6b00000c81321b363003aa0804e0b006f8c8024080434f000b74801e0801247000cb880480824cf1000e38801e5037dc002805e07400260801a05002d70804004eb70006c0800493006c4880680802ff502e738808808000470ef8f8800808549dd000218803408006b90f5dc080d20a36740012afd718003c08011a700150080200802eb101dec0806c080169318d6d8809008004cf4e561881b402622000980800d8704dd50813e0f9b5c0136084e18b0000d88222097a4c010e080007f0701588008080095524ff38807e08045af002f248022ac5438002008004d525434881f2043694000aaa2f20003e0210dc00047ee07c00060673b0000e0b4d1c004008028bb00be448014b980dc008e8fd6f00018080119b0135c0803e,
  0x84b38500017c807c0800035060954802402da8c019a03eb70005801cce00068b02e10001612309c00cc08004495a852c801a07c928003608043ed007a74818a24c6180092080089f0049b481f80806475002b94802808beb400660407880060b05518005c080005304e4108066265e7c00c43623c4005408011c5002154803608195790011b8807462ba20004e8eaca40078082112b0005a480a808014cb000f6480ac03fef400c80330ec000a7795c8001204a22c00200e2a8400067c64a8005403aa5000ac080016106082880e6721f8401000800949bbecfc8156386fa0023a08ccf401b01f0df4002c080346d0018a4806408003b300f714804206c738000814475800300800c7300a9d8805e8c92ec01460800185020030802a098c2c002e08008e93ae0c080020f701c000c,
  0x80034700ead8803608003a12b665c801e0e8020000625812c0066613c380006bcbb8400840801c13002a6c80321ba0d0001608001190710f4801e0b77f8001e82d76c000205ccf8008808297d7000078800c0814329002f408014080bbf70024588028084321d000228806008002d7253f0880ec080047f003e90828e0802bbd00207482be96287800160811abb004d648032202058003008865430000288016080052959c82c801e244d40008a12fd2c013a46f2b8014808000a30510d880120848bf30000b4801896e2d400b4080064905cd8480240800265007bfc800e08008e90193888042029414000c08026dd000ebc801208001c1104758801c08001b100a83080f0020eb00078b88b400306570cfc00b0c913c4029a22aa200040080bbdb000ae080200815c0d002c6080046b73d8002623bb040012109f780018080b52d00b28880ba,
  0x807d1d00039c801408050ed000314800639d54000c43003a80024080b713009e70803c05d138004a029104001203dfc00010080011b015ba080380807a0500d4f0806c08136c7001aa8821004f85802be01d1d4037608013f3021e70807e07df34006c083158f000054807e0800dcd00888080960803127002c948032080155f00d85080420806ca10041848072080156700579880280800a211247b88006080d6af0042fc800608000bf06d920803c12f7c80002216554000608000c502813880ac080058f2187c0803c0800151091c08800e0800443117f6480360c1cc000dc080c0bb0006d8800ccb31300014080360700f57880640b658000481939b0003208000e92d31cc85520802b69005e58811408003b3ccd6c0804608000e5751e6c80141a73a4000a08002cf006f1880081562480010091818008c0995adb00001083065d557c0034343f8c00082d04dc0052,
  0x1203d801e80800b470021f881f01b2d48014a080266f00759c801a08000ef0486a08024963278003408003711b5550809e089222b0000dc80300802947001154807008029c302fbd48168038acc0284080443f0029bc815008002dd02f83c8030080019108001a50722b500060b15b0000619562c005208075070002a08074080080f01c5588060080a3d5000a18800438fbb0003c0a01e80006086eca5000174800e08005ab0d673080f6b7e30c003a01ed50001e01c71c00023be210003a08001bb027bc4804858062c0012082fdc1000678852470874000063bb24c001008010b101179c80f00804f87001914801462efe4003c233a5c0034080028d01f86c802a6152e8005602164c0022ae1f0800a8080f2930006d880f8080c64f0002a8810c0801fe1003e708186081ab6f000084805609de963000008801808003d700f308804608014e70019ec80380acab4001c,
  0x6f69b000460801c4f013cbc818602269801e60802c77011274813e05e1d001560800935001b6c81440807d630002f4802c8fcabc002ad813f0001e0812f0100431c8064080063d18cb1c803203e69800180aa88800220800a8500833480a402492c00240800a67024184800c4fbadc000a0805dc10065b8802601dc0c001e02f89000280441c0009c2e8228002c084344100007080180801273020c8080340800d8551202880c808002950283a882440800241049b0081be08002a51735cc82bc1c1a2400140a0abdd000014805808492e5000174807a02c9c0000c0b85f8001e0800e71606dcc801208010f100ff28805a08044bf00097480a208000ad06c2308034048a980018080014b08002ab024679002c08e88670000208028022b90006604559400da0803e2f0011f0801008001190578d0808c2f111800042e66b0002a0802d3b06d13480cc3152940006,
  0xb0cdcc01225cb8b80174080058f031960826e0815aeb0000e48090080154123b44c803807ce1c00ea03c3e0001e08080d700f14c801e04ad98002e02ac0c001426755c003a502770001e5102dc004e357ca8001e086ea7700012c800c0497ac00060805aef0003d8803612660c05d208007ed01037880ba0eb11401ce080569b0033688028024c480002080016f00c1b480ee08034450009d8803008008a5baa2d880ba08029030005c480720dbcf0005a0809efb00464480600278340026080b65f0086f08024b88d18000c0839a4b000370805e1c4ab40018274404004803f8040008106b8c005e01dc88000c0809725002610801a0800c11015f7c806608f0829000010801c080214100b298806c03bd6000b60801867002fe480160441a8002402ba40006603d7ac005403f90c00140805bfd001f0c805a,
  0x2c0bc004c080334102a2c481160806b87009b3080700835d370002d0804a0297ec00362ba8f0006431a8980090091b7470000188050082c0530003c8808a13900c017208020b90015908002082852900031c803c0cd69e1000004800a080222108fd008032bd857c00be08186e50002a08080029720003408003df2dd5a8800803be48002228958400084df4bc004ccaa5ec002c08006cdb27e948472080399b00078081d0baca6000040828bcd0006d8800e4d504c004c0801c2710d4b4803c08005290065948092024988007208a933100001c817208025270e1e408042089901900009c801a37b568001801e5380004081b9dd00015080060801433013794800e32394800540800a93194c00807608019a900ed6c803c08000350d1394800c0800e5d00174c811457be2c013a99b368000a137754005c08000b373866480120f8158017408016d3005bd080e2,
  0x82f045000150803e0803db50033ec81900806c550045e48042099930002617eed400880fd47c001a38afe00280080568d017520803e133a5c001e080009d016e088024080045d24d76080be080041b58109480a208000df08000e9016261003c755d78006e0800313080049d010cfd009a08001190c4a58803215ad0c000a019da0006c0801ad7029988800c07077001340245a8003c084e7bd0002f080d80803c4300efe0828008001e736fd2081040270f800ca125a0c00ae08009ad005058804e07eb4c0096080204d04dd60803814c39000a208022ed04ee6c80340800329009f0c800c080c763003f3c80303703a4003c0802b990029ac824209f830001e08000fb01afa48030034c1c00640932f4007a09f3f8004e080dd9b002c3c804001fbfc00d407564c0178080fd9f0034bc80e4080370102829c82b807e54c004a080024100d898800a05edc40038,
  0x95278b00000c80780262ec012c080b2b700906c81b84839340042065ea001800924e00010237a80000c080017502d0d880c802e70800520800209061f7480d807e93c01220800167080077900a3c1000c080005308004a302ee890076036e34013eb8374000c208002ef914d04801e036d000136080539500167480b6082b2a900009880b203021c007ab087b000b20563ac00ce1324d0006a08002e700672c80cc0229bc00e00c0c340010080010700d8b4803e08f57ef000028815c0806b3901f9d0807e0800df30132bc803a0872311000120808008008bd01a8608004080299b02c5f8803008001b7083ad8814608008dd280934828005d02401c2069048000e087408900002c80063cf040001002a0600024080033d143688800e08013570507ac800a08000951f0998805a08004ffdb9aec813e08011d72725f88020047f0801e6081b2f300017c80280807019000e4c8066,
  0x800c89002460802c08004190818d8801e08013f30148b4803c01a7f4019e080078b031c2882b008007cd020f58800c080b80f000420808a08007cf002b5c83b60800053050aa0810c01fd580024884ac0008c0dc1c8007e08204bb000adc806c08001b102159c803408003d704cbe4809e0806e93009f7080180800827006e80801c0800d870e9d18800208003b3004e148034082a7f7000054803008359830001d48024733cbc0054045c9c0050080034705488c802a3cba28006a0f66e4014a0800c7320247081385430c007460807439007e4c802408012410029548004080030511b0748050141ee40004088eab900005480420800115076998802c08005bf0034a080066065240040080048100633c8014a0820c005e4d4f300026084834f000064805a08006c500613080400801c8b00135080780800a390dde808006080157f04fca48014224764001e1bc650006c0800e592ebb38800687d67c0028,
  0x8080db0005f08016080008314ea0481141f808400024ebc68003a080024b6b4a5c808408001850112ec802a08280130001c8800679dc4c010e080008314eaa0807a0235b401b60800445059a808118c87ed0007e03a10401ac0defac007e08023bf072d0080040ab91800560366ec00289349d4000608016d9157d708038080015b024b80801808001a5071270801e0b61f4004004670400061fe4980018080220f007c08807228f704001e08001cf57f138808019854801ea198f0c01740800047080031d1a44450230045f040274080006704cdc4802a08005b3005520804e08038ff0059c4808c024c5c000415b7fc000819d15c003a0800017916c2080c20badf4002435242400040b38a400a80816897000eac80440807e710026d480180800949001e94805808005cf004734804207cad0005c08010790120e88048868e880034,
  0x80122b066f5c801c080064d00ad3480a812d53c00500800e21446a1c8018080012500da44801012b7e4005a0afb78000e94ddbc009c55342400460808ff90001c8801a080217d00302c802208027350093f0805a5f9604000e0a5b20001e080068506478c84e00800d850067348228186bec00660800e752fdb3880109f6ac80048080026b446e388012080077900918c801e081b34f00061880a26a45ec00ba0802a6d06c6c0805408042430021a880243d6c50006e08003df031d2c800a080028389bfe0805408001f300d3c880440801faf01757080186ba2800162080079f003ab481260809dc300029080343fcf480024d041c00018080017b08001cd06a7110128080011509f740823408000ad080010d03ecc900c6cac5dc000a01b5b8006608045ad02160c8176080007108002b3024f810106c7077c00124e3390000e08001f7030b14801c0f17ac000c080015100c384809c080b4dd00078c803e,
  0x7e1c00001208008210066bc806c0bcf74000a0801529088f508006069cfc002408003a901377c80860800529021ad08208080741b002b8084aac6009c002409866400080824a330002b4801c120bc4001e063420001448e15800541da4d0000405ebd8000208003d70081c48030080788300077c80488f1e5c008208642830000f0802c0867b9100012880120b5894007e08001c10301e8800c0801d3903f70080360804e53001dd480126e59f0001601bfb4002408018eb01a00480500bf5f4004805c41c002a01df9800be1b4d7c02421388d8001008009eb00d608800e081e97700102481180aafcd700000c80f8080244d00431c83e21f13580008346e6800660804fd9000644802401a9140160076b6c005a08065b9001440801eac20e400060801091009168802a080036d004bb4806808616c300019c802e08609d90000788002,
  0x5e1f40008020a1c001208001bb01961080820399b4003c0d49dc00240806b0f00516c80782f93dc009608000ef013b9080260807b3700285480240238240006160b10004c080486b001428803003cdc8001e0813c87000a4480e608003fd56651081900800abd29ff1080e6080395b02eebc80060a6b28000a02a21c003036653400b4080010d080028704dd250096081eae50005708102080758b000384800c08012c10b58cc834a182b600030229b80009408005d50035e8803208619010001f480282a9d7400020813ee50002e0800c08007613757788022080009708000d3128f4d00380531d400542cd1040100022a3400ba082f94b0000788050080006708001012026790408080161300f338801013e258009808008e149e2d8801e080521900085c805415ca6c004c933294007a1aced80058815f8800a8080076d1b391880061a4e040026081b8110001308078,
  0x801e49002598802a35ad2c000c08007db01e2ac80d2080274d056d4880200897e1d000068804e04e3dc01320804e1900986880100503b8003613dd84001e0801871016c80801e080473500858c804a0ce890003a0803e7700459c85fc08003f502dd4c80240801aff177dcc808414102c0094080044f15f4d4807e0800e8f4b9a50801854bb200060038460007408031c7015e7880ee0849e830001d4800c0cf24c00320c90e000e88bd010001e06b37c001a080179f093e2080c0080250702daa0800a089da6b00003c804a08043930023388082090a0b1000024806e0e72f8001c27ee20007a0d199c00c441db4c0482023da001bc081755d0002688072080183b001bf4802e0800a6f0b04188068056588007605517c006ebf5db0003a082116d00008480180ce88c000208002d700e3d8802e08004a92237c48036030420003013db80001e,
  0x80123111fb98804a159a34007e0b849800e80800acf00307880920819b170005e4858608026b30731e8802a080033500c4d4801a080061f1333a0801809a858f00001080400802ff900273080200827587000cd080040801a03012e88801a082a5db000064803608005f30a050880100503e8001408000c1022240800a08000f108002510160bd0062084336d0003b8802209a5840032080032b20504080d2b4b834019808001c1032a8c808a08003130fb9a880420803fbf004124803a0802ddf0902a080a8613d70005a0806401000d5c805403cb1c0006080c433000438805461b900011472bc5800120800c5b28821c80900800e71035f4c8434077764011a027b78001c081809b000fc0802c08d3d950000888046080a0df002874802a3a1a180018080163d0aa088806608012471043ac8032080038b08d8d880344164c0000811f3f0004808022030033208088065970001e7d6184000c0882f9f00003c8012,
  0x4603400541a5274013c03239403a8080003d04167c80cc3a584c00320b60e0005e0a0af40074058964005a1b6a58002803bc580080064e68003c4239800118080055d00ac5080a208006f712aaf480260800101080011900de4100300c99a00066089b95d00002c804c080122301670480aa0a2b17b000008808894b9a800ae26cdb4005a08033c1004008802408006cd015240801a08009c7003494807801be54004e100003d62018083ea085918f00008c82020853b55000228801208037d50175bc801e0801069001fc880200800293009fb8804c08004d50800821003571003c080051b05aac88020080a6e7000598800c1fc3a0001008001c1080022300ac81002608038c50393f480160511f8005a027984004a08000b5036bc080d2085b3d500027480c408005e7012e94804e080007f01fde8801e08116c30006fc80024029c8002a0800727019c34805a0825a830002f081900829f33000330806c,
  0x3f158400080800a3902033c80706ffcb40060080015d080040f00ec1d00ea025cf8006e9184f4004e051fe001de0800ed1008cc4815e0817143000818800a08000290dcfbcc0380b0dbc001c09d2e8b00000c802a080671900ca3880547377300014a5a49800600809bb7000428808a08173ed00180484e42e3ddc00a803dd7c002a08007eb016de880300804c7901f90880120628a4002a08034af0117908014096d28000a0801393008c94805c7dae0c000a0809b9f001f08807878f2880018029e68002008010910a697880045af1800008211b7000a208e68a9000044802e0800a61038a90800e02c98c004e08005bf07808880840800f7f03ce3080d80800fa301c1608214084e097000108806e080017f239e7c803a0b47f8000c038af000140805989000518800c1bb030001c1f7b98000203a364000602799800ee08039cd003b0480b0,
  0x83c7c0018080648d01a97c801256fb8000440c1558001809e8b43000008800608001a508d844803c0800751032af48028080028101323c805c12f214003a01c6c801463493ac00c608004fd025eb08124d13da8006c080028310dcd0825a08032b30018648418080a511005e5c8048c32bec00140c274400044ac6f40006080017b0509a0800e0807183007324800a0805c4d005610803c0801f1b0088c8802008208e5000b188076080320900e8ec8036080a7ed001b608020080a0e50048a08046080072700897c804a031340001609a68c004e019e480054ae7f50004409710800720866e8d000094808a68bfd0019212b224008808006f100a44c80140800151080085f00bfa50058037d94010408006a3080d6482860c0bd001280805a17001220808403ec98005a08047dd001114800a080099b0f1a108012082cf090007bc801e080130d00dc50800c080742d00e0e8801e,
  0xc646740020080064d1ae01c80b20801b47074778806e08014bd00a00480300818527001ff4805e2264a0000e2f3d2c003405e0ec002008084ef00fe548010080fee9001df4805408008bd051b4c8038080da8d00065c807e0800e4b00107880a80a7e38f00000880e20330fc000608a64800380800edb5b29f8805208168530018fc809c1d888402ae08006a3015fa082e019a0a002281fedb00056217624004808002b3005a64800c0801675000bb4801ebb9e40004608032f3000e7c80b4080010104aff48012080051100b56880140800f2900280080ae08026dd00377c804e4bc248008e08017cb00e9dc8014080d5670002ec8076080092b002538808008002570275d88082080089b04bce481da0c6060002607aefc00580b80ec001203e10001be08003d108cc74803c3af984007e08001070372d08120029cf002e60802861048b34813a9dcf90002e0f42cc0030,
  0x335688007e087d84f0000b4806208024d7000bc880161ef474006e080793f003ac080900800617a7a820826808025e100195080b49811380026022f04009a09763800f80802cad048698806408021e5106cb0804e5979cc003c08006bb0432e4803c8d11c4003c02403c007a034d78001e080a331001c3480720800959037678806c0587c000a008000f102298083c209ef740028080075577f43c80541f083c000208000a70adc00807203bbc400600b444c003a0ba43800241a4c600006085638900003c8014764cec003abdf34800860805a770043dc810013b234000608063b3001320804408025cf064a388070080003544506880741c3f9000305898d000400801e2f0240f081981a6580019a03730c058c484c5c000208008f5004f90801c48dfc8002c080327b005720800a08024dd0009e4801e0803307017490808a,
  0x8000bf097344800c0800191138b04801a0b5d38000a28000058407ec802a08084af00dce0804408000fb08002d70101f90034089910001a01c1840046049230000e2f4fd400520808041003bd08014916b38003606f79400a009d4e9f00000c800eb44ac0004c886ab8004808000b308000df5111e9008c080004f06388080c0080a283007a00811401e238034c301d40005c344cc8004e1d416c0030042be4008e076230000c0640080054080146f024b7081406c72b001b4084c1802840840f2d000440800c08007b514b928800a08aad4002008013690020a4802e080254f004de8800c082bf690001e0803008000e508002a50bf58100380800805168d30809a1fe1bc0006d2d4100026080023b08002d7006995002a0800cb9003a9081b60f6a6c00105d7cd40084081e23900012c80a2a5cb8800500b53180198082cc8f0003e8800a1bbcdc0036,
  0xa87a58001e01c3d400360800b2300dd108074080164f091fe88004080006d039000800604a6ac0038bae4c4000c01c8ac005805256c002a01ea380044080959f0006e081ce0801bd90ca4ec81a20af500002008001e73863c080963057a403f002347400460800a99001ba880901fd20800ce080048107f4a4813e190cf0003604ec44006a029d90001e080103d0023c4801a5317c0002208ae743000084801804cd7c001e2fd390000c0800871007ab8805a57fd5c001208151db0008a0801208149db0001a48002024268001c08002dd7b00c08054080099b0060a8801810b6a8001e0801a2d185cac803e0805261000d70805a08000972bc12c80040800d8d001c1480380819d270000dc8040080009d02898c8482041800000c085d09500011883e2080363b06fc9c80380800c3100d174800408023d50007d4801a082bb8001608013f90130bc803c,
  0x19d30023a0802afb000fd480ba72cf280474195bc000100824157000120804e080152b02aaec804e08000350b191880120803ae5003c2480780800c4160b7848050080dd15007de4802e022de80018176838007a08019b5000ba4805e313b78003605f7240050080024b050af48004082ea470003248032080215b0e5000801c5a160800480811213004f6880d40423d000100800ceb019b90802c595b68004008047dd0276a8803602265c0048080012506294c8012080020b0213a8805a0809947000fcc804e0806b87004038807a081831100254c80060860dbd000068802208008dd014844809802a2540508080ba5f00170482cc63877c007c08007f76ff24c80260890a8002204a21400062bba38001e1f5414002604abd000240545f80022086f1c002c043c7c004e08078590128908046080010dc1df7c807208006f1050100808008001b7011e008034,
  0xbb0694012c0a6ebc00fa08005f30407288080088eb8031c08085e1001440821e0801dc50e8ef48036083f780010080452b02f5f8800208218b100020c803a08002b389aa8080ae2e358400621c3ee00010076ec00014080008939ebb880160bc8a40030019cd4007808021c1008d9c800e080008b0800133236d810010080002f1499a0809008010c903ec40804e080006b28ab2c800208001a300b8a0801e0c21385000004822e082a84500011880ac0833f730007b0804208002a51f94ac801a080110522e338803a08013270119dc830e08513df000278829a080857b0011e48012cdce50005e080227f041724803c0ab35400320e56a8001008000830636a880a46d5d9000100ec0d00018080026500c240808a088a7c001e0800409006270802a08003b31ca5ec802a1516f8000e08008e9774c74803408000bf080023b08271d00781a4dd4001e080ae9b000258803c5c382000500800dff0398008138,
  0xb1d16000060800e5965923c801e1dee380004a6d43000020800ffd00883480100800065ca08b480200800e571aae0c809408023f900792c80e45098a40060080dc39000c248014081d4790004048036084be930001288006185adc009c08000ef013664800c0220ac014a05e56803b826b09803aa039f14000a080fabd0007e080380804d81000770800c08014b70110a8801e5fcb84000c0800f5956b9fc801208011810019a080040528d80054c72e10002008064f700217080766e0814002a08005cb9759f081ce3ea18c00b00800d2b00425c80700849cc003201bdf000180f0bc0003604816400640d8bf4001e0804c99041f1081400801387093070805204617c000208a40ad000038802a01c0c400040a8f54006e121c70001070ce90005608001f3979eec8058080074f03a89c80ae08003973efce8811408018d9000b708056,
  0xb3818000c0800329cde560800a080006d16df6480de080739301b6f08080025df0000ccd9d7800243c8d5000060beccb1000004801e0802c57002a388088082787700016880cc08003130081008042080139300189c80f208113170000e8800c02ee80001c08002bdb490a88024032400000ec11f54001e0f0128009c52c8100048082382100122080180814fef0035f08022c1605c00605cf04c003658dc40001a9842cc00400e8584001a080a87d0015c8806a15c3cc02280940ccf00000c8002998bf0005408005cb02657880460870e9100002481aa01c9c8019e5bc4dc030602e02000660800b9b00a3148014366784003c84c994004008003cb33fabc80420803a6d02331080140884c9d00009880120801fb5001904803a2750100044080ca390024e8802208033350004a480ba026970003208001e714fecc802a08002a5009178800c,
  0x65f800046080086903936c80180811fd1000264834a08007271d3f30813e15625400640c537c00b00f1f340064478bcc010454bf9c01020803b590126c8800c0c66200012092f6c100001c801c08000b303465c801408029e9000d84807608018c1030330805408045ad03691880061d0d8400a20c0eb8005c08000a310df8080fa41100c01aa0803c850017b882c008005810075e88048080226701c858804609f6e401262ca210026c59f848002a08006fd004bdc80d6080396b033828800e080571f001c7c8004021d14000c0800419594b34805408029e30046bc800e0a4f48008e78cccc006805f32400340803229002bd48026080aa4d000868800c0b0cc0002a0820741000274812008026ad01aa7c804608036370023a0800c117ca8009604118400d2091fc5f00004882e40833fb50000b0802a8366ec03e834596c0024080013d6d37c48026,
  0x41903c007808001b10cd69c802e08002f506fd38805402d7500006080022307dc9480c8086191f00008c802250fb5000da0811603002824801002d90c004803690c000c080387d000bac80560800e21032e18800c080329f006d1080b2035634000c08016b50082148062081ed190000d080100803b210008d0802c4b9b380034080728f004dd0801e056acc00800805fcf00e5cc803403ef1c003214714800b808002b301912880680801b47047bb8807c080033508003b300561100a822a4c0019a08001910f81c484cc0800d3f002c34801e0801a5105c568800e0995b40046080388f0094b0801208251db0003fc800e08071d10052f08018096042f000020801608000b5080042d03521500360800ed10659e8802c11b7300088080002b0e1c60802408000fb47eed880805960a8003c0d6960007e08001af00e74c804e0361d80010026bc800320802ea306968c800408002f50fef0481640202cc00ba,
  0x8030bf01556480143a234c000c08d7e2d00004c801e078ba8003017516800160802e6f0011dc802408001fd28f0148032080043f0243b080580801867006960805c1c58180064080000d08000111ba2610068080094d30c8f08018080006d08001cf2e81610004084c45d000108806e03c40c006c0866ca900008c801208006df00b74080421bb824001e04160000420803bb7008b9c801c1e1a34012e0859ef100002881900f9948017008008cb446438830c1b72b000f008346a300061080100802c9f004230801e7d3cf4003c08003010ec6c4800e0800a8b0d300080720409240030080049d00c904806c08002950283e48072023b00000a08036bb01260c807e038910002a080dd350058d480120807211000228800e3a0fe400120815d8001c317d00002008001f7227a4080ac324d9800060800b29371cf480200d5e6c00180803551003a9c81480e2b0c00e608005cb5816908606,
  0x8014e31b1ed8801e126f6c003c10aba4000808026b30050a480d208010e732288080a20800805020dec80602e4d5c005e1bb4c0001e080041b23a0cc801858bd2c002a0dd400000c2917f800060800b7b25bedc801a7dc7c800b80804be900c0d880240800a7f0018908236034904026408653f30000bc805208016550131888042db8814003e08002e7007b88803a08000d3080011901467d005408001cd06d49480180824abb000234804a080f7510006c880e2080137b001ac480606b6154015e342ed8013e150df4002e646560007aa6bf44009425df4c003606bda80008080023b1065f880540800a3d003a608154080098900c438804a08a821d00004c80ca09849003360804e9100c57c80320800a85008a40803a084e58f00003c80025b47c8008a08077f301750c80460cac38006608000599a3164807e081e18500066080180855eaf000090809c080013d00d99883ba,
  0x2da90c007c33fe7c000c081089d00303c802c0800641027bbc80720800c9508707080d8026e4003301736200058081b48700117080800aef100016034074004857bf7c003c0774e400120805f350003d8800208002dd00719c8010080cf790001a4812c0800c310166d4815606687001ec1b6be80036130cd40032112d98000606c9640036080b5ed00053080341d1708019207d40c003203172000120801c45003b9c801e09c2c00046080d1d7005f64801e1070e8000e0811ed9002024801839384400f008225d700023c82500a84bc001808006f1012fb48158080249b0024ec82460800d2d6b2240828e182fd4000408056b1000bdc803e0802141000820804608001a505687480020812fa30002b080281f6ec0004e08002a100bf04805c020ccc0016110f4000500314e0007e0800b29004c7c8040080063d08006c5002fad001e,
  0x608c040072033a0800243750f000c03848d0056408003e551991880120ab93c00020804faf000b00804208001750b72a480520523c8003c08001c101a5e080080808803001fd0802a02c1dc000402082c001e0def7803aa37116400160802543003648802c080163d0010a08018080009704bc10800606236c00ac0801a170254048068080e77f002a14801e080011b00efc0807c2f70a80038515fd8001e01ea5400dc087ad25000024808c080c51d0007dc830a06b3e80032080f2bd0004e48046081e88004815f378004408240cd001250804c08028db000d0880060803775002cdc8006069f00001e145dac00501e2b8400ae080166d0affb880460801f0d005ea4802656ad30004e08008210059ec85200800d7900294c800c08002a504b39c8006089b09f0000f08012080086903b73c80564c62e000040800a61001de8803c080202d0008a08032,
  0x824b1b0002bc804608005c9a306388012086dcc010408061130002a4802e0a0bf0001208005a71913dc800608000e308002e70105610002073d5c00300db19c000a080166904d7788036080062b0acf14803084a4f400200809355000cf480343b50bc01f408100fd0001e48312080187d001ce883000800779032d388010088a88001e080147500587480420800a970138a8800c0958b00062aa102c00a808007e1035734808e666480005c080008911d3f880a208486290000948006adc578008e027c84003cbf63c4001a14bc30004608f88c002a080954b00a410801808000e50192608024201c7800ea0800925184f8c80260800af308bb58803c081f4ed0001c0803408030910004c880260800469441c34801608000bf049fe080180806037000270803c6a69980002585214000a1834e000de08733c002401b38400245535e40060080abf100b004803c,
  0x8001c10c579c80800800f4300ffec8072081dd970002c8802a08094c30032248268080041b574d4c826c6b58dc00ca0e0a7801c41c9720007608b28c500006c80028e16300058080005304b600803e0802ecd013e4c800408001d308002ef0127a500d4c2347c004609bc58004e04b5f400140b315c0060080a3e7001f9c800408594490002dc802a080048b13bac880020cc604002432e744001e0338e0001e0801697008abc8052a23000000203548c000a08057a9004e18803e8479f4009a08028df00b2f88450bc173803d4080a86d000250803a080115f01262480140803fe9048e2c809a080017f080044301e2a10006081a5930007448098080074501254480280820def000ad4809803f25c00120eb3400034080210d000be8801a0711ec00304c553c0088c04e24001a0dbb0000760907bbb000024802431130400140809c7f0003ec80180801d95000a348048,
  0x288900001e0802225000714801408008bf0403ac8048080ab050003d48004080659300acd480440da6cc00580422ac00fc03c4a4003c080020b1adabc8236355630003c08021e902c4388036392464001606a620007201f5b4000e068660000c05e2e80012087511900002c802e08518db000198810408041ab0437c0800c08002d7061c8881da1f3b1c005408963e900007c81b40803f9100066c800801d50c01f6080389901b798801e081e1490004d4807e08001251724108078d3be4000d466101800fc0615a000048fa61800180800bfba07118803c06d4d00012815c7c006c0598d40038b4513400760801d41005b98808a081b179001824802a080035f00d95080f2a3a1a400640800511208a0480a80814f570005c4806e15ba980106081af650007148008023c9c00101b5754003e080079f1ad1a0803605acc4004c,
  0xf5f4400b2490788026c08000c70186d081b6123734005e05a798001e0801c2b001e9c80083ffa3c00a608001d3029d3080020800e3b05044c8022026f28001408009a9002c80800a2300c4008a04eee800e60880245000034804873eea401f00800049686c1c802a0800713003c4882180218380034020850002066a1f000961aa31400460819ee50012d880302db658002a0465fc00324ee1a000840591f8011e080038f00756c81f20800db700373880180801d9501fde880de2b3794000e09f185d000010805a531c1c00220cca98003208036d1003a9c823a08001330e9e60800c080b6db00b00880120be18fb000004806408000c109999c838a080005308000e306aed9000608032750545f48050338e7c001808019b50d2f1c800608006f700af6080967ee47c00040c4b54000208e57470000288180145f8800d00801d87001b488024,
  0x840e3b0000ec804008008f500660c801a08004cf07f270804001fcb0000604980c00540669fc000c33771c0006080007f0701e8803232754400840805d310002ec80be0805e0d01ce90805a0819d050001ec8066180000d5d35d08086080070999ac5480040800287080050b00d0bd001a0808d85000778819e0806faf00025c811e083143b0000908188034b20030a095e3b9000024801808430c0030080013308003b9032d8500480800ad90043ec807a39138800402254f8005008048590013e8801e038f5c00160826c0b000c3080a20809acf0003e4803828e0340018d14824000c0800de504b5fc80220a55100002d1bb2c006c08167ef000464800a0821d430000c081dc0708e801c6080289f08ce5c80b421faa4000e096dd80034080055d5e43108006542e14000c08597400080800e9b0115948048080e6950005d4817a080492b00bd8880120800f4d002bc48018080207700b62c800c,
  0x4405400220800ce50013e0804e08018e5007c74800e2af898005402524000960a5be4044ea9e31801620392dc00380801c4b0058ac80cc05f6d40004045aa400060b22a80012080446500561c801203f930002a0d0bfc000208002ef0184588096021e5401260801b55041a8080481669d00028080006d0a6fe0801e05328c009622ee58002008000d30a0e08800c08758e900002080121893bc00345666dc006804f66c00060805c7d0199e880cc39d360019208002ab03b0748046080028700fff08018303000004a08000e92c92fc80420d41c800f439750000b6021e4400527e0690002608006d3005104854608005810030e880041a94300006080033b12717c800e0825379000148804692c90400fe080025f005f6080ac08041e70007f88048080d03d00013880080800c5b3e1e0880e408045e30084a0801e,
  0x800ed50240f4801c1f6764003ed3f180001604782c001a08132050028608016051d7400c20802dc5001d90804008e752d000030801e08062d50004448036183018001a08006fb012134802e08003fd059c88805608ccbbd000014802a039fe800fc080c1e1000440819e0830d4300025c80dc01b99c000666d74000440800fa34bf038817e080010102340c81c2080122b15454881b208044f900525480b80801087006ffc8116080018508efa8805408004bd1e275080180800fef0133608040080a8e500162080f8bafef000cc4b44f8005a083d5290000bc805e08001b7129b2880140d2a400016080074f013bb4808a61fe00002c39a2680010080188500391880380289780058082d809000af8806e0803cdd01a954800a08000e9080017f012b590002080170900f404802e0800c730035e880980804787003008809c08086b301163081eaad9d0c00d803914400303f95ac006003840c0014,
  0x86db290000a8800e03680c002e06bd30003e08050ef006c3480a21999f0001c01f8d801bc0804b8500f180807255bf24010e080009709d38080ba0804ee901cddc8026080010d13e74080064a3bf4004c5e36bc003608631150000908002c4417c001e64de30000a06c354002a080013948877885b40b2060004e0800049072ac480460808a850009d88026375b8c000a029e98000e08000bf08001330de39500240a0c9c005e08e62eb00001880620d3c0c003c444b0c002a2777d801d40800e4b0010408094093888008c13dd80010008000c5072780802402b27800088e4fa8003408200ef0003c0800c1520280096c42c0c0056082e8a90002f080041dcd4800980800ef90b47b88022080107912dd6480c208017cb00239080dc1d056803c20805003000b2480cc08043eb001c9c819c083955100012c80180869c3100009c80b0,
  0x80061107a724812208003ad053ae8810608007bb01ffbc802a08077710028f8806c048f90007e0a6e13300000c80320982abf000010805a3e0554013633561001b80805d130014e080a60800989001fec802c058c9c0004055254009c0a313401321343e8004a07bff4000404775400440801ab11b9b6c801e7616c8003008001df76569880840800eed4bec9081380c3da001d808003050602d080260801e490079948012074e00005409c7123000008801c59fca0004408194e9000e3880820801391020904806e23f0c80016067a4c002a08001cd0102d880a8041cb8000808638230001b8803401c2300038b4e800004882e97000d208005fb00602c81ec10c99c00de080116919b098802808000650800095047bc900121db374006c0801d89000ec4802c03e384007cbd38c402908655ac011803e5a4001e08005d10052b08054,
  0x7f706000360ad074006a2bc6e000a80808ce9002bb0802a0803b230168b48050031dbc00a20801391004f7880340803055015b7080864f037c03a80801de1000bd4803c0800853001ce4811801c29c00185f5434002a020aa8003e346eec00100814dcd000114801a0c11c80042c042340030080035b09493c8022416d300012085b1ef00003c8048080dc7b000204801e0d7700002a081f0b500008481a00802231000eec83b80cd2b401040800935001d0c8006080b9e7009688806a089a80b0000248014069434000402ee54009681313800320803413014ddc82bc080f067002a24803215f8f80006194b6c000a1630f800067bbcf4002c061564005a08014a10050c0805808002e7161850809608c4cc000c070fd400084a6abc00ee08000e9089ee08032080745d00bc5c80fa080025f07b4f8812e08046a90019cc80d0,
  0x804285000364803401f89c00660808a350087d881b80800e8700378880240881d79000070827c0801ecb020b8881a8080a0e50005b8801808001eb00a308806c01e78000020807af500074c80240800cb3173f8480660800da301803880dc08007518b0bf0804a08002930b884c8012d359f80078080042559b8f880460801003003384800c080025f00be44802c083d561000134801005f214006c0803079015774808a16530001f4080adf500039880cc080006d0360808220080109d001740802c102158001e9e6cd4003408001cd0fbcf48006080078b06f97880729f3a8c002408005f31f51bc803e08002f506afd081060926ac027e7254b8004e048a94005a0803b71004f88800408007cd0185d08054086670f0000a880fc01d1f00068d1294002ca7e17440022080015b4fcc08813408000fb129580801208fdbc00240800fef00e75c80040ce7e4005a01a26800200800aa9572c68803c,
  0x80271900317881729d7ea4006e0800a3d0017d8803601e83c00de36992000f608049370003ac806c1ecd9c000a095ec8009601fe6c008404acf4004a080040708b0c08042080c9cb001054801e0801345005780805a08002ef06dccc8058c0753c0020080983b002d64802804293c00f00801f0f001be4800c08000a7192f3c805a01b7e00038092fbed00001080e208020c30a49f480380800e2f001e6482c80800cb91465bc834a0800a8b351938800a0804e3d002fdc8044080299b0009bc800608100b1002bd0804602d984003832cc540024080157d08bb1480ee080049d0800a130033310128080096b018500801c080dea7000318801208045ad0141548008089a81300001c804608058d3000498800c7217d0001e368ea4001ed66de800b44915b000140809b93000758800c080041b1fb9b0804c030108002c023ea000843e453800720ddecc020e1c5588000e,
  0x8026ef03e92c803409f4a4000208009053620f0804608003a9070bb4808a0684f0000c109308001e4c5b34001208009350e6358806e0817e870006ac834e0800dcd00cf20807c0800a7f73a71880060d6464005408282e5000174804e080096b009df8800c0da7c0001e280000350d054804ecf1278001e025d64000e0800923004670801e11eb040108080083f03e8ac84084e6ed400160532f8002408000df08001a504d6410060080041b52ea8080423402240090084354001849ae74001408005a7003efc80640801b4f0369cc800c08013ed002cc4807808008830065f4800e080049355ed78800408001fd02649080060cde3c00180803a670046ec816e080037305aaf880560805e2d00dbec80a2080023902612880e80800c0b0060d880f09ecdd80044080240b01b01080ee08050e3001a04801e08000e316609880140804c57001310807208021af001cc4801cdb7bcc01ec16575c022a,
  0x8005950b7fb48162c20b20002a0802a5503324c801a080012508001750121d9005402767000ba0800833022a24805208000592993588182559154006408005e700a2fc80c2482168002e08045d9014484800e1154b000580802d070140a0800c03d18800440801b31095d80803047e2e0000c08004691c5bd880520254c4002008026c900068c801208182cf00020080300809b590080208040080ac15002820814a082a7fd0004d480261111c00312080f5c90014ec8214084c3e1000384817c080062f5f0f3c80187ac3b4007e1314b00118080dc99002760805a5fc97c0054520ca4007e08001f708001fd03e059000e0b2654002e080033d07adf080c6046c2c008621ca58005a0807063002a04802e02092800321431a4009a080121d045210807e01f32c007e3bd678003012a6c8015208024b50012d48216080177b29702881aa02446400300802eeb005f9c800c,
  0x807907001c088020043d78003608004c10046c4802801c88400c20800c4104f738800a1e1bcc002a285c30003c08002414d5e1882160800f7f5efaf4800856885c00420894da5000068809a0800a1f039f2480320800fb539d4808160080248502dcc0804e023b7400208b668400900800cbb007f34802a1a6530002a51fd6400843c27640018065204006406a8b400181e570c00420819699000e2881a615acfc001c0ed9e4002c0802f270004b480760801d35172aa08036085375b000204803208000e30800125024a31015001e050004e293a14004c16131c0036046290004a081398700182c80d0a123a400b608009f700263080e808001996c46e0804e085cd2f00024c806005681400740f1d8c00b201e5b8003e8cd694013608014e707029080180ea5a0006e080119b01138480e208147910000c080e4080283f03796881aa,
  0x8368470001c88066080009d06b79c800e0807f4b0001f0802e083b74d0001a480189cf7bc0024300000368fe84815c0eb11c03de092ad8002008001cd0800371045039001e043a6c001808241630000c4807e0800a1f0015e0803476a088001e08011c30026c480200800335038884802e09402000200800287116fe080120800f470227cc800c8242ac00480803059000bb4804c0806817008afc805a0800823b184d88078024e28000c0802e010041408060110a0000560805d4f00624480a60c5f5801520803509009adc836008010254cb85c8052080044f08004d5004201007418ed6800b2078984002a0450600002080e615000284802802d54c000c08017e10011c480142c488c0046080017f00edc080080804339007a5080060b61640004080271700150c802608002ef006770802a094ba40322a10f5800300801fe1001128804e08069e501703480540801fd3016e0c809e4f71880010,
  0x8005db016168803c1847b00058080177b07e540801e08557ef00012c80a8b90f1c004808003fb00b3c48018082a08b0006e48006b7577800203eb298002e0667a40036080034702b6e0802008000d30fd1e080903f3f800052084d2cd0000b4801e080032b660120806c08002573247988108080085977f14880301019b8000c082296d0000c0807e097866300000c801a080d06f0006d0804e1ffebc001c0831bfb00021c812c0ea90c037a080078b002ad081fe17260401de08026650461e8802c40066000420809ea100758c801e08002cf042ee08024080050b0117f8808a0ba8019000004803a080101f5a5af08008080146b019c40803606d274002a08047c3000980804c0800a3101498880300806ff5001218801808002b30c70f8805c080031d153220803004bc40003a20cb14006e0803d0300f37080460880c9300003c805c400ff402c808008bd87027c80180812475000444801808004c70170dc8042,
  0x38301c0008080007f895cc4800a6f7908001e08010250022ec801e084f3000c6097e75f00000c805c825334005808004bd047544808408010f100a9ec806209073001b408068990012a880380800dc9001bf8802808016a918cb58842e0802287001c84804e0805c0f00535080a008f2183000030802c0800313a32c68811808229670002b8801a0aaa4c003c8ffb840046952050008608000df080048103babd0136080071f004a58803c1dbbc0000c106a88002601b2fc000a06f9d800260959840004081603d0000cc80ce080007f080040f0311c900b20c6024001e09d8195000018801e379df400180a4eba500000c80d408016e501489481320292c0042c1105780016080079f5d88ec81880800a310f3b54800603a5e0002208005153209f480120800b7b0d6e4880800800a49002f688016080412101b51c80840805e9f008d3c81640252a4007208c5a610000988076085685700003c8002,
  0x8003d73b8d048014818b94001608239e9000150800608044bd00047480361357c8001e49548c000e08002570401e0803c084709b00006880240804109040d20801c0802275001128807808004e1027f788056306c74001013ff5c004e08009d9001fb080020ce8f400060800b9398bc008022080009533e97c803c6892bc002c0800137017f7480521f9ed800bc0ef21002ca080236301ee5481560806053004f7081b6085fc4700004c81f608d37800060805315031b3c80a8080220f000684802a12a728002a0645cc006c331134000c08008bf0099e48012053ca0002ad0125c0026035980000a0800377092acc802a08023dd0059b88030842538000c08006a1002ca08050080222b014c00804c01b678000c0bde70000e080838f00c1b48012080c07f000e30806a25dacc005c57f31400280800bc30023648026081a8a3001a08802e3ded8c0030,
  0x26270008408001e708001fd0101f9001c1baef0003c0823269000588806e020884002a028f2800585b1568011a52173c00540800565064734811608041bd0005308076080080500ff3c86ce2ae5d8003ca86af00076080020b04b12c800c08019b5000e94804203f7080020b888c8003c0801633001810801e080266f091ec48028080079d023fdc801408012c1431df48016080188f066c90800c0801d4b000e588044a9f67000060804bb503fe24800416728c003808001c1027f64802a0805da30005c88004080025f3ad07080305aef7000e40801ab107eb588014068420005a0701fc000a08003a901e25880480fb988005608047dd00291480100800287348e7c804e5725e00002279ea4002e09c54000d202ca2400840800233080089b008bbd026c08a13990000a485263fbd3002f008002ab076190802e5abebc000e5be538000608005030187dc8004,
  0x80091d0729ac805e0276480006bd3a4400020805083006088803a0800d3f00111c8014080841100b57c80ac711354003c0800295d2fd2c80ec932e94001601b82806865924b400280803b7b0004ec803608002e70260108038080066500bea080040dd44800440800eb9007af08012085482300015480720800aa974783880428a794c0016080040700cbb8800608029ab006a14803c9291fc0024080226300a46480fe0800f43084d30814408211190009f8804c0801a6b05f2508020081e835000230801e08267c00460802cb3002508803c0802441006810805a081b4d3000654802a8a4608009c0adfd000fe549644006c08011050036c4803c08580cd0001f48046086c581000078809008000470783a880420800ad900daac80b6241b88000a083857b00015c80300801cb7071cdc80140800c8900800c805808015c10027b4802a08075f5000348803c0591f000080683e0005213fe0c0026,
  0x802a6b02f754806077f1b4053008011d100556c802a6b7a6000360e964400220801e1700ee50800c080007102fd78806c080751f00468080860836ed100004c822e0815fa3001108802a080305b00174480ca0f1a70002c081eaf30012c88136080576100207c80200801f4b00152c8016080009708000e915840100240800d2d01dd48800c0807e410001e0801e15fc0c00120800a7502cac080b08dc9200046080113922e21c808a0815aab001140801a081516d0012ec8052cff558002008599990000e88094080009d03a200808c08028d903f09880465742840138082b44700005480f80cb6240210080ace700400c80fa151f6801ce09227d300003c802608000b3020600804208011ab001294801008017f501cb2480320801d5d000988804008049e7010728811601ae34004c080030101cd648014080017524289c80660800e3b00604080300800409029920800c080008308000ef03b2b900300802485005bd8801e14839400b40805c0b0009348138,
  0x1f25400120821b7b000960811c08007d352436880780801a3f0008f8800a3be074002c6f130400160800b47587820804e12b99400420800a9f00204080684ec67001e6080074f06760c854c020a9400d274e70800400803dc10007c880621a86240070080134901178480180846cf1000054800c080560f000c6c801e08004070b61c0802c0801d9502240880100802221000d98800e081131d003a6480640218dc0018080108700a38c800ebd62180052080025f11028c807e080098f048648802a0800af35a6c3c8066080009508001d302899900560830c3b0003ac817a09d8ce10000088036b6328400840800a3128502c80120821b4b0000e0805a0241fc008201c608003029dee8008c08125210005f08018080138b097ac08040080fdeb000240800e08002ab012a9c802e15e6e8004808a8ca30000788014080032b0437b0800c080010740bd78800a04f89c004e0800f4702d43880b608009ef00296c8124,
  0x80b381003168800608110870017648026080668b005ad0802413163800467811c4003e1aab80012408004433ee2d88174042c3003d80222600138118050000e2ddf24000a4ecc00000808004cf035e90804215ce1400220800cfb012f1880380a3eb8000c080133700dca0800a08003732581a4800e080535d009c1080180801d23001940802408052730233f880c40802a97000ff082f00809185005090801208942c00120985180084080017f00d840800411fe08001e0802353002de480f60802b7b001b3080980800481003460834601eb04001803237c005a08054e9002070800e0800757008744803608077cf0071088016080013d043c2c801e0310800006ad40e400080483ac0054107dbc004e073fa00040080033b07c320803c08ded7b000048801e080094d0081e48036173280002a08019310473c4811606e800000c0801b250088b88052,
  0x801e4d00119c80584511f4009608085cd000690803008004812c7ed080ea08030010206dc8042080092500d96881461578c4000408011c305eadc805c03ae44002808032a7025b8480140800e09002fbc803608003f10060f88042120f34000c080075105e07c82100404fc01da0805b01001c7880100803b9f00142880840800af12b36b0803008002510087f0800c08023e301f87880020869511000044806a0e9e80000c1cfba8006c071070003c080a759000258803c774de0003008001a304eb40803608017bf05a9cc805c13a74c00060801feb001270849e0801525038944809c080ae8b00b9a48052080045d1220288008080a2b3002ae8802205334c003c080724300174c803008028bb001a0480086839b4002e0813fdb00012080423f69fc000c025a34001a081213f00089080061d294c02020800b9b0064808056081196b00055c800a08068390072c08018105e7000380804f09005920807c,
  0x80208900397480105381ac00440bd6c400ba10000430d84c0808e7b0444001e08038e10005288044aa27e00052080042d9c1cec805410913400541f6c8c02ae080392300d550805e1e4cec000608007db8de0588006b25ffc00140808e1f00f88480d201d330000a0800cb311a954804a0876fff0000f8801e080091d02a89c80220805a1102f6288020025cd8005a100dec00224670100062080aefd000cd483840826f8f00010c8012081109300262080120859fc0006d65610005e023454003608043af0283388030080118d03cac880180800089080018d10f4890054080a4570006f080244603f800ec0800115be7cb080ea38e8dc006c0ab04c0498080184d002be4806a0800101051fc080240800107034ff8800e604b6400647656cc003008004e17b11348012080085d00ab9080128cbb24007297d418001e204aec00300444e40020,
  0x801c73009b20823808003350731d08006074514006e08628f70001a8801009fc7800f60807f4b0035ac802689285000044d5368004208044ab009cfc80500807b8b001204801e0800f0b00bfd8802a080001f080018d23b1bd003a08004c100510080d40801655185b2880c0038b2803ac080d757000180800c0801fbb02f898804424bb60002e0804243000b9480b0080042d01f6ac806a0800529bda0b0804442ba28000a0806fb500dcbc8048080008305e074801e22855800080804e5f011278802203fd44009801af440102080038f63aea080ac080044f00a87881ac080009d0301d0806a08027350010d4800e08001518978c0801c2072b8003208003e5003f5c800a082a28f0000f080268d614c00d604f45800a8080351d016ff8804427e6c0000a11f49c000e08003df0072d0800608003010079e480604fbb3c000408007e1b85b7c816e12012003d408044a50006888006080036d48808c80a8,
  0x801b550053288002086b79d0000648018080120d02f09c80220813a8f000390801808006554db9e0802a0802141009f84801208024af0286f880740b2cc000040800d5576abc8800c08005bf0076e0800e0826ee1000854801602d3480044080263b01e25080dc080994700f4c880ae0814603000114823c08032c90005d480721377e0000a11be540032087669d000148805e08018b31519d480142e0d8401020801d7500500080eac3084400640249240384068d3c00360ec3700078855300003c080055703c108802408005e72703c080120802ce90008dc80bc080151f00df0c804e07c89800840807c6900eb0080a808057a1001c30803627e4ec00109d84d4000616027800c60800e17006c9c81dc080c54700119c81380e932c00160801387005628800202463400a60831cf300016880b6085d30100027480705fd48c000e0813c39001280803c8f852800280cd87800ec,
  0x800bcf03ada0800808002e300cad0804666c27c001208001a51ce420801e08021b3006bdc8038082fc6b00073c801205449000240d95c8011e080025939c56480808b9c1c04240832a6d0000fc801208063f50010e083b00dbf800090082f7ef0000e0805e0802965011dfc804e11abe8003e0801877002aa480660801c4f00284080067666b40004176d0c004208033ad0034f8806618a5b4001408101890005e4801008dc2bb0000248024080064901bc3c800856b5740034080063d0072fc8050082501b000184809c2046bc000a08002770800335018b2900260804d83005a7c80a2080008b08000dfc2e7c9007c1e2fa000320802e5b0007dc80ae080023300a9a08016080146b00d2b4807a080038b016400813e08055ed019e7481e03ad50400d003095403f610001610f6b28806e26d31400a0165654003c034f8c000608260050001388032080de7d00013480180801b3b022ce480ac083acdb0000fc8072,
  0x1eeefc0186032438001808257b90003388058080089b214368807e080acd900114c841408096350001d480023b47400012080004f08696c8010094434007a034fa80018150db800060ff884012048f46400be080024100a290803808068450006a0801008000a708002331c3681004e080594d0017f480de080022309d8788294080033d01a40080020854c4900031c808e080032b0074a0801e1d283c001408004d502624c809001a1dc001e083adad000160808e080275502d30c80260234e800a608001254c725c808a0804eaf025d58801e0cb2bc00420b93880038d95758001208044170004b4802a0801f4b13c2d0804232369c03e293e6e80032080959b005d74810245bb00019601c0bc02360803c1101ab4880040800fb3000f60801a08239a5000224800a08004c10661688050389d08002201f3a40036164778007a13b6c40030080bab50023bc800a,
  0x4ba36800120801091150a2c821044aedc008658f14800640846fc900006080140b5953300000880240801345354d108016080089f68fe5c804421f754018a08002cf01891880ce2415ac03480b59f4003408000ef013ac480860802f0b03db38802ea91424003001bf84007a08101bd000848801c080045d005ee08086039d6c03ca080440b006780800608002dd00711c802a019e60004a0fb8ac003a1450080002080035f00c6ec806408001cf018b7c801808070f9000a44805c03014c001e0826f0f0000c8801e08000354201e4805e01bc30001229f13c00140b9d4400165da57800920802a8b045e848028085698d00003c80306fd1c4003c080112d0afb0c802a0800cc7028668807a0807f6100523c83640800cf134a6ac801402568400160800c2f09e8988012133ecc00620d2ee0004c080065b010cf8800608001bb08001d30b697d0012080025f0176588002,
  0x800a610b12f4802601ef28003c08dbed50000508052080009d08002d704094500600d158c000e706e50006a08058d500ce34802410000655d6ffc80c6080098fd0dad88104080139d0028c0802aa4faa4004208000fb036a88800c0374f00030080087105177080183b20c000060801f990a3da480524d8ef0009c0757f8000608016eb000b4c801e080cea5003f3080060800cbb057f6c811a2c35b000e608909d10000d4807e08012b3000fb886a808528250000b880100800ac1002928801e080181d00cdec803e0fd5200004080015d02db8880422eedd4006e0802203023de880040813d9b0003f080065029a4005a31065000140368a800cc0496d0000609451cf000014811a080a1ab0008b0800a4ce1d4000c76f1ac00aa080683b007010814e080002915d83c800c095a9c003226cca800b20804c7f0003e480fe05d1b8001c080001f080002508f70100300831a4b0007208054,
  0x8005e7005af0800e02200c00a60805c0f0053e880500800a8531bc5881720437c40258148df4046201b7500030275f10003c0801093493d88803644498400180801ad700999c803c078324000e0b5ee8001e025504002808000c182b68480560802527017b30803c080352d004228805240bd5c000e082bbc700005880180802ccf001228804249429400580805efd001ddc801a0351e000103e4300000e08027d1020edc808801bc0c0054b9945400e608001af3141e0800cac07d80066080a7b9000cf4800a4c79e80026085f6330000648012c103e8001045ce88008c08008330ff7c081260800a3108044c801e080078d00338881f0491d7804280800d5558e54881c8c05c78001808000b508000c53a8e490004029c4000320801d7b0008cc80280802231000da4806c3e826c0054080003d2f214c80127e1428001e080874700162c803c,
  0x8004b100450c8084abbea40008080068300590c800490bff4003c0df98c0012080dfc7004ce0807808000b54847708020336f10006408002f929c41880060292a400b608006cd023410846808024af0016a08016080010700f7448014a85c8c00280800de5079c5c80f80b9c70d000004807c47f6340020080188f00514480d0080092f2dbae4801e0803ae50076c880422221d400248c0814002608064ab000ee0803c080035ba6e5a8800c337b500010080080f073f50803e08012fd000ea4803408038c901ba2c81260661800354ab6dc8012685f704033208051d3001e8880c40800d0f0550208068203e30001cbe48f8006e052ae40018080060700694c801e9524900060080074b00b630803037c5b00040080349d0228f0802a45ba6c006808199930002a4803c0800107010b7c8046080028302602880960800d01021e04804a0807bd30099b8800c0e50900010,
  0x941ff7000018801801b31801620800329add30c80060803ff100a2d8807408009f50051d0804202047c0048080275f0697f4824c0800b116336d48040029f9400a408007eb013b74814409d4b400fa08002f50fe16080780812e1b00225080060801a1102ba64802008000711238ec8034044eec0042080332b000b588024080263f004170806e08392c004208001371ffbd0801808068e1000220801e0bce5c1000004802e83614800128a7fec00cc1b665400301da4d4010e08004a300bc708086b01dc4046833c9c4001e08000ad0800175036519001c0801b91008340800c080028d022a58800240460c00420846d870000a08012bbae94000409bae400d2080a993007890801e087bb3f0000cc803e08002efb172f88022080005315f1a4804203b250017636bcfc0270077adc008a75b570002808001c155c620805408000490800059302b99000610b33c009079ca940018,
  0x7aa260000c08017950025288016080010104d43c80300a142b900000c800208003131e19188022037cec0038086ec4b00013c801e0357f8005408005b3010ca0814484bde800a614cdcc005008386150003ec819c0ea6b4041a05a00000b40df548003608000a303d9ec800629f5e0001e08008bf0257c4800808006850035b48006451cd800ba071f5c00ac080191500bf4c80140611cc000c5700a400940bdef400b40802669002d84812001c5fc0072865ae8000808004cf01400880ba0245d40006715a3800240800cf11bab70806c08013bb042de88186080218500212c80ca261df8025201c0740086080222b014368800a0402b4007418349c002410007ed003214804805d2e4000c1a7d9c0036080012508005ad011111000a02265c001408464810000d480463a27c800680b4ec8002a08006fd04abac8046,
  0x14ac9c005c0802a5f009e9c803c8b87cc01a80f258c01bc19a37c006e16d138003a12807c001e0802ea3000bb8804e081f7e10000e480320800ab50101c8800c14cad0000c2480c8008a080c00500026c8040080007f132e3480420800049080008b14988100123baabc0020385694001e0800bf508ba6080120809ac70001b480de08002f52f4e008028081acdd00159080440800c912d6238802a399be40048080571f01d144802437501c002e0a4ca0012808007cf98111080b4080157f001ec8814408012df002ea082a608021f5102244826408022670619c4811403580400a2080021d00a7e08046058074001e067d2800660942ca500002480321957b8008a04325c002e0802777014f888024080134f3c9db0801e081e1ed000b34806c080046908a8c480120800841019578803c080096b10f68080de927bdc00840c3e7c0042593508003e2f87ec004e,
  0x192af800120b8cbc0014038f740016080004f0bd7e0802c0818ffd0006888012080059f94defc8084082665900039482080800a3912162c800e080045d17bc7080660800373008e1c8022063360006808000c518bc90805e0878b4d00006c8020025f54000408e247b000024800c6ee86c000c0b7a8c0008047f5400762a6ae0000208009230e7be480400805215001974800608011150086108032080082700904c800ca20164010072156c020c63ab7c00460801b7f04b210809802a2c00036080013304a0d481b0080366b00094c80280803d19064014803c080006b080040706507d003c080891b00e394800c080058f00c54c800c0a908c002408003011d775c82fc08d079900007c80226a6680003808007c33cb690803c080130d06e3c8800408016f700cab0805c0801b3701c86880120781fc0028080163924555c80a408057a900031c80ca080f58d0010c882b81c1088004446a4700022,
  0x256b64008e0881ae1000048801e5f6ba400360b3ac001d623820400969ec82800dc0801069003510810808198190007e0807e2c58cc00420837ceb0004e0808009a57e9000020801e080026508003ad01d66d003c0313f4002a217aa800100800b230eb758800811c398007c08018b9150c9080f2d1dd240108081294300158c80fa0af5a8022a6ca474030a080035f60a4a0801408069e30029188054803b700004b9c118000201f75c002a0800b6f056b9080ba080b4350015bc80241a65fc0018080341b000a348016375bb80054b02ad000ae080169701a1cc8006082ee610006d8806808283d5000178804606eb74002410bfcc0036080146f001098802a080141b0012848018080144d0012e480600800b8900594c81c25dd59002d20804bdf016a248240024e5c00fc12febc001c07af640042108dc8003640ff5c002a,
  0xb31b190000088016080064d002634800e0804ac30004008012db59140016065670002608765c00600447ec000a08002870067b080d40801139060a1881360814d5300111c802a0800a850f8bf880e617bb4c0046080002958155080d8080022dc18420805c2563b800b801d8c802e40801511019bd0800a0802c3900ef9480080c0f8c00060801e8f104e00801808022db04d1d080647e18d8005053b02800b2082338f00030c80a41ee6cc0012174c28003a0801d750015cc800208000f129962080340865f17000048812803bdf80118936048024e0801bf700132480d008007bb001f44800c2efdc40008080321502cf3c8052080051722dc1080200833125000670806008090df0012b08034497b68000208176710000ac8046085f599000048806008001df00a8a8804808000a3080016f159ca903600a2978008c07fcf0001e080020b26101c8036080c8db00164880644df0a0000e,
  0x6765f400060801e2f02d038804008001eb37fa8880d216b024001e08001070800397010cf900aa080416500806c82c208004c7019f2082a808012b31e19d0804208013f927b17c800c11455c004808012af1796b4800a09226f5000030800808001eb0800287073d0100c62a603402bc0a47cc003e08001fd3575808028023df000140801f91000c38802802d288002013d818000608001a30194748012023dc8002808046c700118880362656d400500862ba5000164804613bf6000b401c8a8001e0801af3006744803e14b3c0004e0513dc00163e185800723cecac008c1cb2b4016c1bb5a402f408029a7002214847008058a900089c801808016e100bfbc803608006a1018f40803008035bf0006e08018080295d0010308030058bd0002803a800005008001d308002d701802100340800b51002478802425107000a20800a1f011e5c801a080025100a0b8801808002cf08002dd01eb490060,
  0x800c954563f880180801a7d21bab880580800d8700b0b880500844ec90001188064080f8ef00159080500958d0008208000ad01a16c819238e8d800300804541001c9880260812fe5000d3c80340800d03003174801e415fc80020080378d0334e88042089307900004c8022041a900008124e40002202b0740104129e8c006a062160020608005510f99ec81243227c4002a08008056c1ba8801a7e97f400720818ceb0003e0812405faa80392028054011804005c003203536000a07d42a0001a084b8ff00020c8018080127106caf480040955e4300000c800607a568002a4a291400140802bf301589c806608097870002e08066080055d00f314802208d82c9000030800c080277f0009d8802c0246e000c4019b18000e080563900c434807808011a702cc5c802208050ed000378806008006a14029488036252d14003c2827bc00cc0871a3700009c8074,
  0x83a0df00007881c4022040001c699a38016a17c9a4004e08002e775b36880040800dc90cae30800608032f90140dc800e0800737033788806c0836b830000b080060bc7f4001044472c001a1c4e9000ae2ea83c0012080b9a7002fb08028876120004434c0d8012019bd48028e378f040276333770007608000c10923c48012083bca1000300801408001b7080062f00bf39002e0800ae5084e1c80269c6830000a0a48d40078529e0c002a06b928007804b0480026080346d0006ec81740b66ec01da75b500000a08011fb01c80c803c04fc8c0054663324001a03cef800220988f5900000c8038083e65300011c80166231a800620f5984002276e9f001ce080003b04773c83080802cad08726c812408130eb002b74817a0800115080014b11d8e90008,
]

theorem S0 : RSFrame.seg 52065399000000 52065399997864 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000014514500515505011150501155014114554104554511155550104515104044110445050015144440504555100014514044515504151154144155515555454505115515155555555555155555554555555555145555545555445555545555555555555555545555545555554555555555555155555555555155555555555555555555555555555555555555555155555555545555555555555555555555555555155555545555555555555555555555555545555555555555555555555555555555555555555545555555155555555555555555555155555555145555545555555555555555555555515555155555555555555555555555545555555555555555555555555555555555555555555555555545555555155555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065398991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065399000000 52065400000000 52065399997864 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000014514500515505011150501155014114554104554511155550104515104044110445050015144440504555100014514044515504151154144155515555454505115515155555555555155555554555555555145555545555445555545555555555555555545555545555554555555555555155555555555155555555555555555555555555555555555555555155555555545555555555555555555555555555155555545555555555555555555555555545555555555555555555555555555555555555555545555555155555555555555555555155555555145555545555555555555555555555515555155555555555555555555555545555555555555555555555555555555555555555555555555545555555155555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065399 * 1000000 ≤ n → n < 52065400 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065399000000 52065398991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065399 <= b) (hhi : b < 52065400) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065399 52065400 RSData.cov b hb hlo hhi
