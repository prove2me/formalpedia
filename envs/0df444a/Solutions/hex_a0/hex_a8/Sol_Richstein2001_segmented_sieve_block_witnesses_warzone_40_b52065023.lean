-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065023
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:27.290424+00:00
-- url     : https://prove2.me/submissions/16929a1d-4d07-4dd2-b47c-d5fa6ab93239

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065023. Every even n in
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
  0x80d4330066e880d0b4c37800141433e0007025aac0000808074dd0029908004080c9d9003b58801a06d984005208003b9d54950800c080024b5e52e88032281f6c000a3974400056063fec002208017b3053f1080260800b29213e8480ee5199d8031401988001f808005d5bc75b08250080020b0153f08012080475d0057b480260800cb30011808052047c64006202ece8008e512694006c040434001209ed0000060ced0c0026083480b00005880128e87e4008404720400640800293080031d0055a500260864b97000028803a0b49e4009808012970c9be4804608002cf02bcc8802c08002693caca0802e080358d02ddd48072080005305fd608006092398b00003c804a080007f0800a1301dc01002e1f0194005009b35c002a059630003a080195b22d5bc8036080063d00f0308054080009508000a3ce60b9006e06d39c000c03184400700b4eac15ee,
  0x8000d3292f80800e080a30100019c803424bd84008601c150001055b690006008004ff102cf0800204eb5c003c080011504c31c815401fc8c04b8022b1400360800d0300b33080b4080017f044af8804c18ed90006e080003d052ae4808a190f6000400802051010da0801204ed2c006857a96400a8081b9050000a480c60b1c10004804ba40005a1502a400060800107112480808e026c6400140801ae30057bc80160800d8b0038d0800c0818f73000378808a08315eb0000cc80e41275b4006c01f35c00a49cf49c01c008018350a28dc803c0cfc2400080839a370001ac801e521dc80004082c6a7000b10802a0e2b2400c6080014b080016102adb10398080001f095ae082d0616100002466ada8004624f0e4002008026cb03daa4803408300e5000054807408008dd1a3a648040082439d000eac80e608002c500e450800608004810120bc80ae,
  0x1cb8400380675bc001e08002ef00c130813c1599d8021c0800dc9006900822e1d6cf4033006b844003622c8a80054080006d029eb08026bdadbc00540801b41002d4c8030019f04001008003a9735d14800e735160000678d16c00060847d4f000088804208000ad08001511da7cd001e080468d00f848804608058bd0008348002080217d0112b8803420e4d00038029c200004080025f03025880cc7ba8c00024c688c8002603c68c00607debac000608024f501a6608030080823f00020080245bcd7800de0806b750027748486080d015000490818a2e6d040050083af6700040480940787440098088de8d00002c808e02fbf800062411ac004a080013300d1c8802e0805957016ecc807209a33f9000018806021d248008c08000c1060950803a52cfa400420a24980060035868003c13c4a0002c080135d0020488004,
  0x89289d000020803075d280001e08d37a5000014830605e468022c08016c30d69208180b2ef60001ac271e400cc0800f1700877c8024083b04b0005b4801608022e5056520802408000c5084d98803e051d2400960af87000122f054c00400a397400a808002cf02c664802601c19000180807361016fc08016080052930fdec803c09efbbf00000c804208006d302ce9880620c64dc001e080dfc30048e8801804e4b800460801b6b09ec7c80f6084c9002048443c805a0143058000e0807633000a348024155f84000608002f50ab388800c43d0e0002e0800ed500d08c8002080006b0463c0809a081dc4b0000e480680c703e1000004819c08203e700012c80020ed400001c7d5668005c0ba910000c08055510046e880040836e71000090802c08026f5003a88801c08001f76fafe0803e08015f700263c801208002a1006040801c01cab800140801a7b08a5e08082,
  0x8020630017cc800c08c1340076029b38003c2c7a800008080008904f51080400800d7932e8f080121eafd400560340a00144035ca80034080146b005790801a080450502d7e4802a024ae8001008067df002ef880c0080130d33f3d883a408006ad332bc0800c083f3a10000e88010080002508001f3109de9005008053230004d88124080026b009ae080385dae70003c069ec80018cfce78001e05723c0168088ee6100002c80ba2f5f18018608002b300595c802a08000a76a39e8802850b158000c1bc540006608462730000fc800608001a50173b8801216d3dc0066040998002c039b60006006e32000c60538dc00820828bd3000090802a0805a670002948138732d5c024008003c701080c827613d5e000060800577035f0480189a548c000e508b28004608087c5000ccc80020290f800460800a7f00fe64801a0801159061af8800c,
  0x11b95c000e080233300337080181cf7e0005801b03000f20800cf7158944801e40a2f0006c0682b8005408200830000b0805a081f7ff0000bc803a08976a9000018800699668400060800f4313f23080420800107029874800e02da30001843a200001e92077c003608053f300a4788142080665b002ebc84520800a5706c4d0804008061f1000c9080c20804a8900a75481c801c1bc0030080698900034c805230d39800123ab594006c11ab3400ae087899b0000c080ba048d1400129e722800928d6964006a080263f01ec30804805016000380802a1d000ef08034081a0e7000168803208180af001b94800c08377150000448028b4fa5c001a9e523800b808023c9001a58800c0246c0006854959000220244bc00120806c6501213883182824c803ae2cb164001408103db00532c80181137ac00240c370d50000048030,
  0x8002330540b0802ad7bffc0024479ddc002e885a0800c64f58c4000835929c00226e7b8800780800cf7103cc8800e08089450001c4801e028fd0000a0800dd504bbdc800e08013372b74e0800a1dc6c4001428763c001608028490804d8807e080b1190015cc802a03c8b80062080022d08005cb00cea5005a0318d0009a03d26c05f0056e2401f82bc394002208061ff00bf58806603d74c0008097774000a08014b701f098806c34ba2000b408010b1009a3880021001540016080069d0148f8807e311eec00620804f910245088006377114003c0801bd71ccccc80423bfd80001208003fb01946c8006849eb000282f52000054059f580018080036d00dba8806c03381000440998c800340800841007da0809608006df0195b481920f9870059408011fb1ef61880de080005908000fb04203d0014080e7cd001b6480ac,
  0x85f52500011c801e0b413000be080a99300060c80721ffcb000140800e870023f8800a080214100153c800e0804b4301ee68802e097fec008c080025f08002ab00fea500fc0800259438c4480180842b4001856801c002a18b2a8002808004251126c8800803503803520801e2f03204c80c00800359006504826c23819c006612cc700046028734006e08004550b1c9882564348740014080755f0008d4808e08007ed1914a8800803d978002208002dd79140c8026031018001e084853300004480060a693000d2080193100416c80100800517096324803608001eb008ee0802008003d16e0aa080041b8aa8004203e094002a01f80000e40803a31000d98802a0800419041a9c801a0804bb3029a10802a080074b47485c803a0800abd2dfc48816408003fb050f60850e1671e4023c82495c000466e9c40006200000d5c90b88002080a6b50014fc802a08eb9df00002080d8,
  0x8000d323c610805a86858400f2d579a8004c082641f0001e080125807ac001e0800277006600806e0801a11027aac8018877894007002ae64005008035b700560c81aeb754d803322bfe3400162174e800240803c0d00bf4080a20800949024f9c8002080303b0137988088880608006e08115f1002a9480120a1738003c0eb01000340800b15771618801e039c24002a08000ad02f838807a1de394004e08008a5004e28800c0804289000350814e080336b00ac1482f40801bd900144c8024a698fc003e594dd800c40800dcd664800800c52d6b80036056ed4002c08228d9000524806648d208005a08978bb00006481eaa7fa3002943d597800088d3f680018080180700b8b8801e462cdc000601a120002a08279f100017c8058080010d12e784800eaaa7000052080006b080013d11ca8500aa0800e6b0289e880188fd6880006,
  0xe8c000354020318037e0804807006c8c80040806631000444801a7e2f6000702a8640000208d5dab00001c811e0b7300003e230a8c002a080046903b990805808003fb00f780808a04ca34003808044bd0471648030080020910865c808a2817980018080015104eed8801038083800180800161012978802408006d900a1408066080affd0001bc80081b196c003408003f102b6a4802a080120d3165488012080cc8900126c814a0800cc70084f080bc803d3801440810d8900025085da0806b93000774800c0df4ac001881b00400180801b9100228c801208001b70619e08054080df6700199880d888b558000e0bfc25f00000480760267c0001208150a7001a7c801208051a300058880060802051006e4c802c03fa9c0018065bf4001208017cb113140802a08069d3004ab4804c3ac50c006808006f10055cc801c255abc01b828d14c01b0080430f0011fc8136,
  0x71fd40052080024101602082460a14e2f00000c80a408036530186a480280832b7f00063c800e086373f0000e08064080009702f1788032080f8cb0007cc8024090ee9500003480b8080037708003b30151ed018e0801237274520808e08000c712f3fc808c080015d020dc4801e08009251275d0802e0800283069b4c80780800ac101cefc804a08a0d00046080075711f304800c268d94001a038ab8000403c9300036518064001a0800ad9685a3080d80800ce3001220849208005cf11e1e4817e0800565007ec080260be8d400120c29300016081a7710009248012080c77f000900809008000710899a08030080017f340080801201c0ec00500802f4103704c803c065e4c0028358e0c00140802abb001774800a08000fb0b5308801a15fd6c001c0801d5d00e2bc81a608009890022008010080e9950001e0804e0acbb40066043d2800020817d0d0005a480e8249864001a040b50003c0807879000e3880fc,
  0x8064f901e41480a4ab028c002808011e728052480069bc0880042080154102817c80d201f950016808289990001e080660e56bc010e082e5050000d8809604758c000c28ab74001211121000260804c0100080c80402a3b34003208000df4d2ae08060080127d00d8e0805a080690d000794805410d1ec01ae08091f9008538800e08221a1000214809022c94c004e081b09d000550804e0800d8116d8e4811e835bd800680800e27006638812c08004cfa7d31081d809f06000080821127000d90801e0600bc0010080011b080033506e69500ec080395b05f0b4803a08599800cc080188500f5d080780801aab00f4e08012080008908002391051bd004a08001c1080024101883902a408002a1275e20812208004070be474801216ca18002a4d7934005a2958b000340838f5100022880ce052f3c020e01b8d000900600f0003602807400122099a0005cc4eba80012,
  0x8b6d8002208052c3000b3480201e703c00120831e000300803edb02a0808048080015b66eff0802a080883d0142fc8060a1c264010208001c1098098804c08034f10147c0803c74a948000630a67403b60805c390009b08084025498001e8ee5d4020863d9ec00fc08006df00c48c814408005b3006ccc805c0800139059434802aa9cf10005a25e6f400780800e2f0bddc480060801d5d001ac080b86b889000240aa05800320816a2300068c802a080b0b10019f08082080550d004ac48096053520000c080d559000cd88008080201b004cb8801c080009d08001b704cd4100de080101f04860c8086081f733000c98804c0802cef0763e08138083590f0003f0803e027d4c008a0c716000600928b43000020800cb3076801da080077303c43c823408025e100081480104b9d5c002c0800a7b021fc482341eb3a4001c08001d35fa4ec801e08001a500bec8801e0e8a940090,
  0x801a2d04c10481a008083cb01363c81260333b802680c3168019a08001b708003f1008a5d000a08113390023a0804a099b31700001c80060800bf5031880801608008714385f4803008000430c885c804e0800067080009d125cb9003608036bb00156c803826363c003604dc3000ee081984f0003fc8008060d94006402c3f4000e5d94c00066087e52300014c80100bc0ac00da081d60b000860814e1267bc004e080433900acf8803e0d45fc008e292fb000380806b0f000fa0829e7c8e7c0570668e8c0002080024ba99c408012031864002a08001af82ad68801e695dc400240824cb30000dc801c1136ac001e25df7000426b2c5c0030037c14001a0c82b8000a08164f50012cc8078080141b003324803209eb69b000010824a0823e8b000d8c802cdb50cc01240848dc00302169cc0168080014b080041900e28d00061292a00014340f480018,
  0x800f430f62f0800a4747a4012e07dfc0003c08078970023d8807e2d7ef4025201d108000a7fd994003602dcd8001808003cb0429a8803c0800c41025c8082540452f801c22352d4000602c528003a07b99c000c080254f00132c80ba0801949122208804a080377f017104806a08002ef7733a080184bf93000680648e000d20c2d8f7000004805e08031390004808020080018d602b408058080062b0da85080200443b0001c080128f0031c880080800f07114658809a5e7f94019e0800eb9020d1881dcdb00a0001216c73c00640800bcf0a70dc830892ea5402020800af10025e080501beec0006008006f70d1c8081cc080cf550004c8800e089dac0046080036d285cc08056080033b005764800c0801ee3000d0c8022080148d0291d880260803ffd02137480580751d4005a0801003000f788008d3b478004208007ed086404800ac664e0010e,
  0x80013302215c81cc2dca8c0020c1f664001c1161b400120800bcb310920803ecf74ec02380803c89007a948014080008308000a30504c5006c32d8bc00c408296c30001bc810a080152500f02880b20802ac500131483420800bb70090f0818205b0940024080093500205c81360800223025db8803008018fd008358800678d1dc001a0802beb02fd3880d2080234500079c801208040bd000a10801c08004d50af57880120800fe900849c801a087512d00004080040790c800cc01a160001a25369c004808012bf00f35c81300a2775b00000c81b6ce23b000383d40e00010064e00005626b36c000cd73374002a275e5800420476e400c6080044f1ccc18820808005770485e8823c0808d2900299080ee0dbb340006bb1d48006007681800320800f4f099afc80820802ae30cbac08098084db01000070801c0815e39000348802c084ca8900008080902de9600018,
  0x2b8e4004a0800c83001670800605c8ac0036093ea80046082a0250000548144080165526b974812e7226d8004e2a7f6404f208062fb00c068804c034ef0001e39672c003208003d708004b100db5100be08024d7000aa480740801cb500e9d4803c0e1d34001e1799680004565410000608008cb3a54bc803c08049e700380480320800eed00db3880720800083080046906eaed00066d91d8001c08008ef153de080020800aa904b58c807808003350c46e4805205fec800383941d801a80821295000468808003fae800b44cdba000d0178b00001808943000e40802665012408802a031d04000201bd30005808017e119f800801402273804f27aec040072081f04b000c5080067436d40016080bb5b0071e880184f6ff8005008067370008688004080040904a400801e1cac4c00c0080d2a7001f2c800e0800071078ae8802208002f930f4a48068,
  0x80015d01224080602b6c80000e957a4c0070080001f08000472400cd40264f4ed8061218565401141344ac009608006a31a1f40800c08028db000758806c0834d33000770801005d8d0003c0803a5101d6e88006086b23f00003c802a08001b701abc8800c0c8040001408001e7284c38800a080017b0130a4806014d78c002a06cab0002408005110149e880683901d800ac03c600010a3d37cc001e08003c701a450800a0303cc00140800095062fd48016b0a768013408001bb69bae0832207530c02240802fcf00141480ea0800529028e80802808b260d00009080748aa688001846d76800221d3a24000219c85000460801145005f6480300c8f04003629abb8003008001df00ead88080080a5dd00644880a0bb6a2800140806b5901877081a48b9a680016088643700003c80f20800d4f003058802e08017b30be3bc805408004b10091a48048,
  0x800a3104fb20801e08383f300040c803a08002f5007350800c0800b89001c3880f876b448007008006d9005688801408006c50d5da080780801a93000ef0800a08061c700033c8050192a3402b8080316d0007048006080550d000b8085ee08944bf00005c81aa08004eb033850805208212b30004ec801808079a300035480061d76300002080169f235cac80460e5f20005a08014e71d2a64800612d6e0003c0950e800427692e4002c04c8bc00061d0a40003c0805b2b0003b88010080069d7ba2788066080fc37001a3480060d32f0001408361e70004788010908b38008c0800be9052ed0802e0ad82c006611149800200820b3d0001a8805408017630671e0805a07e8140004224a54003813e11c008e425838001808000bf0950b88080171208002e100006b06078c80180842df90000fc8048081e35300060c80ce08003f101a9f081ea0810aa500012c800c080b8c0042,
  0x27b1400824800300170084da9b0002b084bcc9e52801920801a8906b2cc803a1145400036081357d0001448006080014b02b098804a0800f2904b0a4808841dc3c004401be5c00d808d1540046080690d00462080140bfc1800046b7e10000c129918005013715800160a78a400920800a2100371880045ec1a0003c0550f800840803551000ba0801895ea100078194e80003c08002a10058f8801e080569b03141c80c20801e4d003f68810c08414230002d085ee08023ad00186c803c080787900e64c800208000df0800151042159002a0811e930011fc804e083db9b000398802a058e6400460801a3f00c85880a80800e1d0025f8808a08127bd000204807432ee44000601b710002225cf2c006e0827f9d00043080b801a760002408044ad005d788006080215f02eb6c800e0c4b70004e096434000c3a54cc004208000710a48a8800c,
  0x6e9cf803e466ad30000a1a112c005608016091b78d08028080007108000bf1926c10030066a20008634085c0102058b10001608002772bf55480120800c6100a500808602a1f4002219cbf000180337800030080048b007da08018080001d49ef90805009ef50001c08077e10003a88002080017f5f7fac805808004c1852eac8012080078b0038408030080157f1162e0800608097eb00bf64805a0800223080028d01dbe10050080009d02158080ba457f540474080bcf3003a3481f608134bf0001f880120eb3d400185d60e400068cda98000c0801fff022a40805c080128f103c488240080035f013c1880d66d81ec0038080036d05828c800a080006b080013363526900260800eb90023bc800a4d02f8006008018d91c9398800e0808bdb001f24802209e3cfb000018801e080410b023cdc8024081e8590000e4800c0800e87004164800204fb68003c080008905a940803a086c62500012c804acebe280042,
  0x81d699000358802e0807fb500b904803c632a24002c024f44002a0821775000bd880720868afd000134811a0800359004e708082100002b24c5ac80620238b800a623045400aa080215f0006f88054092a51d000020804603f3e4009608ae19300001880660413ac0018081244f0009cc800e080039700c4f0809c080061f3c80d8800a0800e5710053c800e08151a9001ca880040f31e00002080075102659c803c08055270002d483521c7f40032412a5a80032156e44000c08098b100579480a2afc088004c41ce20003608017e9001f44803893023c002408002f9076e2c8088098634000808174fb00016c807c01ed14000c05613c00321a841800540800eef006d40802408034810395688004080008311a0f0801a01e904001c080a10b000ccc8020082c06b000194819e08035b700dda880040803ed700480080440801d2302b688808e08687400561cc4f0030c,
  0x80004776abc480300338bc00ae082f173000068811808004a30dec78826008047710011088028db094800120344c400180265440002080185501f6c0801808005f3c5a050806a0809b9f0008f4803024eea40048080655301d97c801e0800c950016b08086081e6e3000194805e080035b02f08880260800d3d082fb483ca0801b6b01d62881e20b530c004e0770d80012b05274003c33bb04000465079c00060804165011a7880380516e8005857229800200805413000388803001e2d80030080b01b0001b880160800e35003e64803008021e900ad3480720f187801206bc3e8001a0800a610562cc80ac0803029001f2c82be0800be97ae080849a080111501354c801898e2dc004204580800480800191080041b00e43900a6081de8100020480181a9cac00120421f80018055188001808e88a1000018802a087b72b00012c804411a1cc005e01bff00014,
  0x41548001608000ad08003370966cd001e0960f0002c0220480114080006508001d3200d51000a043044000e081228d003d6080040806ca90005e8801409b8abf00001080066c2b34004e43bd2801680b10ebf000008800a08008bf003d1480060808d5b0060a8801a0801ad710e3f4809608020ff0013a880100800d03706bd880624360c400341401cc01f408063050002e481ea08010c903cc3080860c703c00760937bc3000018818e8424340036080009d08000e518deb1017a08030fb00109480965fc5700256034b840098080319101085c800a01c9200006080011504dd2480502656cc002208001eb00e61080c0291a500102031dc4003808002410192f48036047e10000608070c700dbdc801608005ad0c3ca8808408193450015f080c8c8638001840812f35000bb8818e08f92c00be080109d040860805c0800a1f01f798802a5b6ebc008a049fc0005e4d97e40038,
  0x8004078e49c8803c080013702e270808408005d10cc518801c05dcf0002a49ae74000258e30800182a2cf800100813c79000108808a024ccc008cc2e4fc003a0807dbd005028802a98c91c00140500cc0024082a7ff0008bc808e080037308c118832a080002f2d1644802007de6c006a0800de7015840805c42335804b40e32e0002646e71c002a5eb800001c080152900fdf880b601dbe4004208000c50245688034080468100153080240823dcb000f18800e080d8bf0001348088092c94005c080ef1b0006f480ae080090709b27880401beef8001a43e0dc002e184cc800080d3ca800280b82a8006008001f32c845880540800af100d5308038042ee0009449f488001e3c6dbc008c01b0ec00a00aa691900000c808c0804f67004b34824c40863402ce080002b08001a5078e29018c43d580027c08005bf033a688008,
  0x72d2b40006061c20009004494000060799ec001a0807b37001f00801c08003016551888048229b78007e7934ac00261d7e300088080060d01ec60803208016090f1d0c804c08069010010a4800c080078b0062dc8084ccdc2c004411e6b4001001e27c001a09476800d008032f90051d880d4019de000d608009a90456e4846a1a852001d203fc0c007808002810313ec803008000c508000e932ae95006212b8a80028080064d63fee8800c0800083042f00801e1b99cc004e08003cb0800821003c79000e0ca28ad0000048030080060d0c04348046080326f05ee60809e0a7c7400120803b2d00dcc080cc3f9e7800462d1b54000206c8980004078db00020080582b000f50800c0810549005408801c080028d34710084f808024dd041f108288080002b954c008002080015108006f1017bad0066083a8a30000d08012080467f000e0c80e8817f14000e051ce0000c,
  0x378e401680345fc011a080013719e9c0808a083ee670000e48002080293f006428801e08000592acb8c800a08523750002588002080125f0077bc804808299ad000134804c0818197000a8c802008059bd002e348078080177b00397c803a080059f0057a88020080023903bcd8801e08002b3080062300608d001e0c0bf000123c58fc0046083ae1f0001e081346f192800708ae7d8024e08004b1005654809608023590007d080e808000b50359408024133ab8009c0800851020f40803208003f1011af4806402dbac004208000ef01a6d080c201f8bc00300800d0187b59c82c40801e49000cbc8012059080001001dca0001e096d021000024805a0a5450005a08b889d000024801208001370844f8800c080062300408080060801307001cd4800801d7dc009c0af694021008436130001648444080b2d30003448072035960001008008c3006480803601b81c004218c750000e080004306d8f48004,
  0x800097053e78801c080003d080033d0fc3f1001408005e77cb988803c482830000a05a0b4000c08005db17078480260800dd301916880460800d8709ea0c801e080010f1cbe708134085538051408003fd00888080ec08036af01abb882700800a6700a8088004172bc0005a081058f00068480260811fb300014080540801e2b00d28880280801aad003af88038080ef630001b88016092154001e06999000623f3c5c007c080009d08001a5050f4d000608013370381a88018046cc8001a08004a3b2bd6c801c4dcacc00980d2e74001208ebd4b00005880160800071022f7481e20249f8004e080004903091c80520800b930167b8805c0801147028e508018080045d0045a080540832f7700032880820800b030e252483840800b23001a1c8048080122b02250c821808014b123cecc804801d354001c080004309f27c80680282a4000a23ca0000260808f230002cc802a047020001e02f6ec0096083d47b000508809a,
  0x686e8001ea73694007e4d925000301ba47000b008018430aa330850412a6a8005a08007ed074774800a0808c5d002ac0804801c83000780801d1b0036c0802c08c1f8002e08000b50188dc800e10bb3000786fd4800082cd3af4000208013c3001108804008da245000048802c0b1920003c0800f67001288807c05c9700042080c3850003548140080cd9f0048ec80180e2f6c000a0802ba302bc988042080005308002dd05406d001a411250004c080116f006a688002080587b011744804c08004ff10968c800e0810b7d001a20801c08001c10de4688096091317d00003c800c0198cc001e08000a305776886023afda4001801a17c001008014e700614480e05f2114016808001610a6aec817a0803be1050b308078080ae8f0003a08016080033b0dd5748056a04768003408185cb00072080a808003fb4083f0808a084bd1f00009c8014022cb400280801a89038de4800e,
  0xabe9e8007208003d1174a5c8050032444000a9d9320005a08001eb06ee4480740804e1d00306480b80801c990031448206080727f000758832808344dd0000a881226091940048080999b0004248154374574005c08edec900002c8010906234000608097d300262880143b1fd00010080195b0ae6f08036085c663000114800622c4280036080892d0086dc8044206be400c629f1580004865110000803b68000060801915000ae4800a11d4e0000e08095f9000284800c0803daf034aec80c6082253b0006208208080040706c27085f0d39b7000423efb240016027600000c1f54380002021d8400880800335080089b005d0d003c0801f1b02880c80020807d1d0008788048080139304a9d880540548e000340e9fe8000e0c749c002809b292700000c8068080ed2f0013e4800cc56e1c004008029bf01b54c8038083fe9b000064806630e2e80010,
  0x54f5e400286f71dc00da0a8518001008000df25351880d20782dc014a0800269027c3081880800d8b2bbe2080cc2cb688001e08909d10000d48060072434000a08001c9007c388018032c88006208011d1000ecc806c080011901480c80dc240edc000c08016f700dc44801205c7d8003e093705300003480060800ad91d39f080f60260bc027c01b65c02340800b5d676d748064080088300234c8026b04c10001c0801feb13e7c8806204c28c02d6082dac900008880049f05a0004293fe94001208005ab004c08802a08010bb3a35fc804e3eb4e800bc353950008250580c005c981c7400460856c800600276d80014998c6000700801a4d005dc0806e0801993014fb4801c080655f017754801e0a88d00024080044f015198807208083e900656480aa1435d0003c0801ad702eb88807c08023a700d680800608b043b000024801e,
  0x10e0d400ca08000110800049589f8100c64612140024080129710c8fc8074080227500d73c8004080307900216c8030080240501c2fc81980841e9d0001a48050080c181001f54811a09e35b3000008816008001fd00fb58820c0362800054080134900cbf8803008007790025588058196a880024077b80009e06733c001e062e78000a09b399500000c808408120b300069c800e206a500054080119b005918803a08231670008ac80e60806cfd0004d88070b4b7780024080074b0152408042080059950694c80080807e9b0083fc804246dc6800a00800df30014b88222083fdc900009c801a08009051fc930810203b20c007e8f7fb000a608007ed0a91648456080051b00d098815608a6ed900009c80080803ebd03820c80c6080138b001d90801808001c9399f80801e03fbe4000c2d7e14001e0819d87000670802808666790000608012080004708b92c80320802543010cd88030080e5930003e8802208007572974148014,
  0x8025f9050c60804c11f208000c0803853000870802a0ff63c000606f87000ba0f9d8c00ba08001af083b08808609697c037008041330201cc80fe08039230047808010080045dccc2a0803808091d9000230828ec0be6401a40787fc00040ed21c005a08071330017d080060832b370002648008087178900002c802e08028f70af45880f2080005906e80c802a2fc960001c08000a7032a788002236abc004e01e1b80070080026b3ff738803008025e106c6d880360849925000054801808035ef01b9b48048080007f08004d504520500e001b50c019808058ab00055c821a0800ad90036d881ca3d8b440072081311500034082fa08b0aa10000bc801c08868c00c04efc24001a01cca000460fe7540078084820900003c80080800fb3003cac80d608014a1055a58802084aa780064b093a0001e0612b400146d62640004076ecc0038527d5c0018,
  0x800c91081bc0800a967d34000809f5d400120801d4b0437d8800a241224004a17f9f002400800a7547c750802208023dd002c048006538e00005c040a4800e80a68a8015c081f0370000c0802403d578009c08021c112c9c08032080082101682c809a080009d0bf2c88084080cab50005a080200d52e0000a0887fb5000114804e081a1d3000690800c08086c3005d78803808009d9041af88048278cd8001e049d5400d0164b1404ee0800ae5a029e0801808016a9037b10800608009eb1608648054025f84009a0776b80194080011b08402080e4021d1801f202da84002e08004090d3d588008080a98500a268802e13d7cc002c4f1914000a33dd400030765a20003616acf4001a0850077000140800a05fd0c002a296a4800841773f00006080044f9f4c148072083aa29000360800e2f33ec0052080007f080026902a4e10020,
  0x5a2ff4002c057a340030acfef4003408001d3189324801408014e7001c3c8006c11be8001024a3c8001a08031a900d8a4801c0832ecf0004d480480842c400541b22bc00141cd044000a3b0028005620b4bc003454bd54006e0810ba90006f8809408000c560dce080440811381002d3880c02779280072080017f08004e100aafd02160803e63004b6880165820b40054083e4e9000144805608000e9014d9880f4c8f5e0001802f4f0004a080aa150011cc8016583d70000e40619c0084b8c32400160800ab506a7a08164cb0cf8012408005112e3a10828a08001e79d0f948004a5c9fc0014083322100013c802e0801a89178770806608769c002a080431f00093080062cf754005a19e330005c0d3078005a10c27c00ba08091f90002b0829aa7b934012a08008bf0155e8804808003a90800713004429006e45709c001e,
  0x80010f08001bb05916500360801d990114988090081f97b0000f8805408033a3000f208096d118cc00820803a03000990802087e3f0003c0800fb300c0b8802e08027b90040748026080007f080028d030351001e16f1ec00a684b178001e0800acf12642c8026081fd41000080800c080158f2469088024080062b0154a0801808001850638f0800a080033b22170c80f80833c3d0004ac801c08002f900bc34816a080a4b90042a080ee022e84044008012fd061aa4800c08000a708000f177455d0012088546b0000888052080383300a8fc80a815a9a4001a0d53200024080a3c7001dd880360804ee901193c80067c34e00018080178d0032908018080468d020000800439cca8004e08007c301b954808a080429d03bd488002024554003454999c007e0aff200078169cb000020801db30104b4807008063430008c48008d17a04008e08001010386a080c8088360b00013082f85a426000f00a4580002408000df6b32988456,
  0x80033d004e34801ea7959000540f73e8002e08019cf0165e4800c09b9f4d00000c8024080ea4d001a34800601aa6000240800a3d00fbb8802c025a00001e4b52ac0046080187d00100880180800293664ea880f208003fdba4e74810e08008270de9b8802808009d915d30881020829c5f00093c82dc08031f70084e4802c18431c00cc163394004808009711897b482707ced4c009a6548b8001a0804229001b14813e099a88004c08044bf001920803e0800511003aac80365bacf800a008000591a0238804208048b9000a1480080498d4000403b2d40012080000b080070927913900020f9f34003c0803ee7006184801208601070000c8806608219a1000524805808004a901253480d40cd347f000004806a3f6120001808204bf00009080780800649056280817a081c805000e4c845008039290405cc81bc080994900345c80900b772c0008037e4c00160800e4b263208803202f30c0030,
  0x834a230005848280042384000e371890000430d3c8000608030fd002064802408000e5034d348018080042d7c0ee4802031ecdc00520879b25000060801262d84c00081b2444006646ece00034080013708002f902d13900488aacf801dc7474d001e008002b32d2ad08138080195b01ad40804e43cc54003608016250090688018080c22f000a5880b808000a33d7d7880ce0818b4d00177480162c14b0002a04659c0024080b0e90012548006080189b00e6e880c6080022d035f04801a0800eb90026188006081d3930000f480242d98e40028080191501485c800211674000dc08004a966b5f880aa081b20f000094808808045d9012dbc800e080064700251880280538f800566717c400101e59ac000608020c31591e080661c770c0066045d98076808001b1080035500bdd9003c08778000020800985003fdc80120804df9023ed88018b20ec800ae3e58ac00c0,
  0x7d1fc000c08004eb1e7f7480065abd60002c0211180018ac15d8004208389810002cc80100369fc00360818095001cf8806c1aefb000120793ec003c256854003004b354000e28dc180088085de6b00022880384d85f80010080210d0c1368805c08181db00110080520823f1b0001448564ae03b400c608012c100b118818c118c5000ead052ac01f2189f48002a080626500039c802041d784007829488c000408027950ce9c4800e0801393007cf0802a062be4004208068390003e88028080078b008c28802a8e044c000804a0ec005a06a4f000340805eaf01b1f880060939f8100000c805402ea4c000208004cf003cd0807c08081c7008508801a0800f595cb06c80240e9cb4001e0808fab00028080840212d8002a06b0cc04ba7a8e9000800781d000780800d035e49c0808402eb980186,
  0x80041900d820804c02f17800c2a8dabc009a080010f021210808a0800c2f044f34807a96434802da080064700b0dc805071d7b4025608006418df5b88162081cfa3000aec8038367edc00ca45030000624a6d5c00120df888003c6021e0006a08013c3003c6c8026080940900ce808082080049d0389c4809c080ca93000174801402b1fc0028082093f001584802a0a129800e419cb30003e0202c4007813225c000a0211b00026080062f21bc3c803c0804d290016c480487e7624031e080047f003a60827c0800aa9001808825208005cb31d37480160e76a8011a03e51400780373a400060863a990001c880060802ab90026f4804ed7d9000012080033700792c8002080015108001c10cb289000608029ed09c7548022080045d4e0888803c6c051000300800c7300a23080543cc6a8002408000830bcac08080da0240005208096a100fb04800c,
  0x91d7c001208116590008d08014b0171800a82000005c6497880be55cf4400a27e5328069c08004cda0d2208026cd1ac40084080746b001204806a0714a8003008ab857000018805a098499100000c8014080184d043bc4802a080a3550001b88018080d1d5002428801c0800ffd00534080128d35c4003619daf000d20ed564002c1adb24000c080377f05fbcc801e0800fb518f92080a8153610002e2e27ec006e08cb70d000088806a080249b00387c80020801ad500d900804208191b90000f4823e0396000302080018500f9d483b808030df01a4cc80260802cef09c4408006080011500db04804619d47800140800a8100b08080222b5a44006c0250bc0032159a0000120e5004000c090e151000014809a08055b1002250801208001997a310c8008081bfb9000a64800c4f4af4002a8d9950004c081258d000258801808026cb006078818002e3c80104,
  0x81a26f000498806008001515d36a8800c03087000f008914ef00009080380a202000280f129000060fa70400322d746000b208005f31f09a4800820d2bc001c0801b6b002124809008007db0032f4801a03c560001e0801fe7008b34805208014a1000b40805008014b700bfe08136080003b08001cf314035002a08003f11a3d608020080020b297aa0800a08000ad0252e48042080022306c8b8802626f324000a094b48009008d65bb000018807e08194a7000204877c0952c40060485fe40034080089b01fdf4802408010b1002c7c801a0819b230000d0800a082ad57000054801229ae8800064dc49c002a3022f8002c10d3000046082a99100015c801204acd0008c080399b005bd88046080607300219c801a08001b1041b88803c01c400002a080283107682c800a0804c0102a0a8801808beb6b000048800e29bedc01000800a1f0047dc801405314401080800ae5c3d7548010,
  0x8017d5000ecc803cd39de400240484cc00fa080124700142880de05d5f4018608003fd084b40851008001b1029be080600800ce310e660800e080056501e7c4801815f7f4003408404e90000e48018080071f08007e10030cd008c0806785000614803408291550006cc8062055138004275373c00060800e17082208800c02f3b000423699a400060800599060500804e08013bb0029bc806408193f100059480925521280036081727f000314801008144670004d4803e080150505cb708036081e5b30009a480b208018a7001320802a3168b4003c03e1b40008080065b0c5efc806050b45c001ecda798000601a104000408001cd05367c807ea5b9e800922cc20c00120801073004ff0801e80a10c00f02d6df40006056668008275d14c00ce080099b11ca8882883a5e18014408001b10bb45082b2081af530009dc8028080051b0c7314802601d8300004,
  0x339cc8007c08000e5080031301a28100480800d873d83308032082a7a90003ac802801971c002a25e0d8008c1541b00042823cf4005405124400660841cd70001488058025c6800f0180002909a66886480800b650016f880bcc10640003c08082b5001628804208080cb0012dc800401ccbc003e08020b1001cc0800c0805347000ab880fc0800dff0633b080220801f4b006bac800e15b2d0008808097510020408032d4e27c00160825d390000f080720804bf702136c800608004490684c08032080031d0074cc801202bda8006a2940cc04be0806d4f00861881ce08008bd00c224801e0e2810006408008e10b3cb8800c451c50009c85da48003e080017b00968c800a1e115801349c6e000016057abc0096080696b016ff88008024a28000a0ad1b400020800be10df480801c0802bfd0c0ac880660800241080032b01f915003208397800849c3890002a,
  0x80b885000c1881340800d2b007db0806001c4500010080e717002a90801e080009d099bf4807e080958001e0725c4002c08020ed059d34805e0ce6e80002055b7c00660803d7b00e9f8802a1e898c00d041b9a4002408b2acb000024803e03778004087188700402233114000608006c50a8b20800a0816f1b0001bc8006080009d0210c0803608093d700033c802c22411400280235a4004208023ad015b8880441365e000280801e1305cd30800c08003b3080040f007429001a04d33c001c08000e94062cc80360d3020004808001670241b0806e0805d0501f264804e080317f009fc880101771c8002ab7b664003008046c700f0cc800e0803d0302a338802808013ff19c728803c08001074ae260809e92fa2c00ee08053830002e8810456b60003c025118000524384ec00620803ba5000748806a08001a30c4d34806e0801c4b13c94880220557ac0056,
  0x80dcc002008007bb1ed4d4800c08009c701756480063ee928006c1c1c00010608951cb00003c8002744790001608000e301b84c8038080142f0df3f4804e0807c8b005278811e08016150babc4804a08029e9006b4882947e5740000cd17ec8066c08029bf025190806cd76128006a01dcdc000608002f511b788804abe05040004650a0c0030bf7da4000c7844dc0020081a55b0012ec802808002e3005f34801a08000a70800161128cc1000484c918004206651c002a069a20008008965bd0000a08046045f9c000208065a10004d0802808002930d7b808020080098f3213408024082b5410000c88058080305900a218800208710330000dc80580801f5103156c8020081eafd00035c80a008051a7027a7484fe0809e2d000fd88158085c3c900003880e214c964001a071ab000042f65c800245e2d20002401dad8001414d43000f0727e50007c,
  0x8016070a4c58800801c778000a4df2ec003008003b38ab28c803e0915c8b000028803a0800f0b31eec4802a85a8e00026080149f088814822808000df7cb064823e027cd804a43fc240000208002f503815c801004446c004e080002b067c80806e0803bf5000b74803408000c708001510323ad000831579c007e08002e34690d080100802011083130803c0802ec306f108800c060d8000260800eb7003a84800a080051700546080683528b000040917e800240800011080002f1998010038080cf55007850803c0800f0d119428801e08012410144ec807c0800dd3010b54801a0c9b300070080003b080003da2d951001a02776c00360d4bf000a00806989010470831808007090153c085225a0804000e1e9fa00010176dc000688f4730006c044f98000a04caf4002c0802e250020fc801208001df080055100afe9002e1215cc0078080058100602480360800373005250804808005d105e2c08042,
  0x802e19004e4880140725b0003003fcd0004c0517380024080027710df10805c082baa50002c8802408021f1038b908046080100f0097d4805610eb08006008001b7c5564881560804897005354837003c60c009c270ec400240800f0d058a94801408000e514f68c805e0807dbf0014588018080110b0036488024080264b0f4b90802c0eaf28001601dc1c0012081317b003948801a3fab5c002a08001152b8a40801e6abcec01120804919001b608132024e6400323347f8003026526800060809a0f005fa480a60a33e0002602c554002e080010d0800209058f6900500800f4f00573881c046df8804a6031aa401021da218000c080082106c1708028117d200020080135d005420803608000bf080011b02d695002e18880800260800133080026508491d00460800377005e80800c1b7de8004e0800ab5007e6c8060080a7ed003cfc80ce032d5000a8089ebcd0000e080dc,
  0x226cc006a0801147390330831218b4b401d408000650c7fd480b02ed38400c424bc340038080025f03884c8040080055d007374801a0d17b8006c161c60000a08048cd000f9c8020020d8c0012037748000c01b8f000640800dd502965880860819e67000094813c080050b2174c4804e3e37d80050114e68033a08080a500032480186cd50c00200843e6b000104800a147030004408006830c03b8802a0907cc0052085456b00009080028b6d2c001808918550000c4804c78711c0038080912700616c84440bb25bf0000048124080f40900345c8042328d400068080064d0ad0b0805a6252ec009a080001d080040f13be2900ba09f054000802188c00240927140016022830007208001fd013df4803601dac0003c084248b0001c88038080028100668880fa086ca3300005481f415b2340094b9b4940038169d0c0016,
  0xb647740044039434004611b1b801fe2a345c0038080625f001a148006080a81d003a10800a05c8ec004a334c28003c7560b0002a0805a13000e74804e0803307064ca0800ca5c9b8001e0800de505837c800a1168680008083703f000088801644997c00025b3c28009c080026900bf00807808163d9001c1080161d946c002c063dfc000a0807a4b002898817c0800e57172e8082220835963000104808a08009a30a63e8806a029ae4004ab0e4c001365d7e54005008008db8b970c804005220c01ac0441ec0154080211300263480b408007f7476ea4806e53efd0005e08023f3001ca480120800bcb02e2f080440800305006c98807210c70c00102a62dc001e080158f0018d8800c0805a110037b080aa081f8ad0001c4800a080003d08001c90487990044080fb1b00014080be0801537005b2c82a6080aa7100b178801412f650001e08014bd033dfc8018,
  0x803401018594806c15daac001213c860004e03e3ac00320804045028120801e27a16c0016080025907fc38803008b8ea900004880240869d0004204bbf40012080032904f09880360bf6dc00c8022f64038a08000890800199034df900de08016190063ec800408004eb34f52480440957ebf000034802e086d54f000090802408001150246788018686e98000604bef400240813f55000c6c8104080efc5001784805e04746000903fb280003c3268f800d208a9ad5000084804808006fb8c9ed4804408d6315000044801608092c50001e08044211f5800240805d470002b0806c08004815f04c8800a08003350800503005acd000608001390d8948802a0801a51002364800c4090a406420803c530689b88062080438d000af4802a080bcff001850805a794d9400d060bafc0002d6c7d8001e08066470020b480120cbeb80052305484000805785c0012080006b026d408022,
  0x807baf00247c8018671a8c001208017090013a08016080052901590c8038043774000c08170d50007b480160800f4d57c840803809835000e40f6998006408003d703504080b00586a00006080033703ec748108059144012a1211d00278a1b78000060890e400160822cdf0003a8807422186001620800527003af4810208002c5016fa880cc0804e8b004d0080c4c4bbe8000c085337b000060804e062c6400300806ebf013ddc805a02151000420b862c005008041350003bc80880802e39001b6c803053829c0002038888001e09f2a4004e0803be3009ac080840804e3502b2c882260805d65009dbc804e08001070a1af080022513540082080006708000a76953e9008a0801d890009b4801a08000470d220080540804fa90007788216026b34014a0800f43007bc8802a08521e1000194803a034410004808001b708002dd011c41001808016b5006c9080663de7440054,
  0x8000e301de6880540806e15000540803002e4a0000e08024cd03cb44801c4eee5c013808301d50003cc80f81bb18c021c0bc0cc017e08026650012d880ce0bf5f4000408001cd080024100cf85000e085814b0002c8800a080064901b8048018433644004208003735be330801897b3c0009e08009890023b481ce080033708006d30076b9026408018b3027b20801c05b788002424d860008c033a88002222104c000208182e1000bc0800a082f0ed000054801408527ff000374802e080222505269880120800445006bf480060800943074c8880a4154b100196080550d02ace480fe0307a8000a080015b00ed3c8018080bd950027e4803c081be6500044482f40804b7700dc2c80140804c73009cdc802209c9b670000188014036d90000c071a380040080067f0170b8805c080006109e200808408dfe6d00005881d855669801b6080637101ca9480c67d84d00014080187700ac58800a080ae490001a48050,
  0x80a9eb006eb88026d1434400121bf5f8001202cd340004045dec001e0800737022410806e0802c3900334c802a0800e7d003e2080420801dc50089bc80a8080de2900054480225d6c4800260818ffd00042480b8252dec001209193ff000048802a08058c700066c808c081a1a900077c815c67705c02860800e2f29abe884a0080107b01f9588012080410904d83c8096050e8800300814cfb00195880063a38040082080281304cd2880380221c8000a08490b700012c8012080e9ef000150802a0800119c988bc8030080016f04dc34804248c378002401b99000540885bf70001388012032b74001410f0b40088159b640048514f14000e02f6e00168080230b000cb080b4093bd801aa88ba94004e0800191023908803c08a3eef000080800a08019990096e4804802b5fc003613f41000240800d850052f8809088da78002401b6c0006c,
  0x800f070465c0800808001750de79080dc69c4c800260800bb9030e448054080831b01189c805a0818073000610803a0800293090f0c808a05c508003055d74803d40935c0030608017d50031fc803a200940006e49b3bc001c0801d87002eec806822bc3400161a17500036032a54000c0802089016c74801803f66c001a0800abd3a608880b408000df08000fb0be1e1002808003fd0048308018582ba000720807e6100555c803e080f55100050080160800ce500e1e480481af814000626c98800120805c4700057c803e080010108002dd013499002a080d7a10036a48010080017b080039703c2c5003e2e68c8004008cdd800aa0801df9017c0c800a080040f01704080320d070c005e08050ed0028e080202ec2a000220800bf51e144c813e051120000608051f7000864807a08146510004608052080179f141d5c830008d5f8f00003c80961cfa7000303bd090000e083bc3300005c8016,
  0x8f9f0700001883c0053dd8001408024cb08b52081a207e084003808044db00064c801808090310015148006080095f0932f080040201a8002a019ecc00081370b4003010b1fc0048084e80b00005c81a207adf000f209939401900801a2100863481460800d1f006dc080160588cc003c080ecbf003f0c800cb989140044080460904cacc80780d6bdc0058085a7bb000204804a08055fd001688801008014cb091788801e2e8d8c00546e621400bc44a7b4003a0801981002778802c08ea00004c112f08002a080179b00099c8296109b88002a08fa147000034800608030d700b7e8802a08015bb00cf348178080006502eb24831a01b050002a46924c003a0323b8003c08127f7000750802003d1f0002408005150569c880b8088f5ab00004880320805723015b9c806c08017a501941480a81bec8400de080031378709080d00800295015f908018,
  0x8052c900481480426702d000240801a93001a48804008004d510b4f8807e080b52d005a6c80060801f390b1a80800c65d318004e08003a11a0cac80800542b4002402d31c0018055bbc0106028fc800020800757106a8482bc080005308001c102e68d00060801a3f132e40805c196f1800220806e33011244800e18bf0800060f6814001e0803bb903536080300800529522a008268632850002408008210169988056b4d87c004e0808ce30005e080c00823cab0000a081301b2f40001a0800257007594805208001250a40e8802a080ed59000624804a04a20000282712900146159b9c0006080422f0068d88078026f98005208129310004d48224080a0df00ac6c80c66f3fd0012408003df064fc88014087b00d0001408064081097f000ac88014080121d22c8b0805e0800337259a348012080098503a9b0801a08001a5366e6c801008169c001420d2d40094080ec5100015c80a2,
  0xf98c40060080017b74c9c480200800b990058ac80a808036e3020a2c802a0938113000028804e0807a0500121c810007dea403d8080016704fddc803808005e7388e7480400801091024084801a080ee73005a38801c19a0400014080db550009f880240807c1b000d3083100fb370004e080026b0202ec804e0800737024ca880141bdd90000a08003c700bf94800e0800071020b60808a21f6c40012603338002a0803023005ce480760800a7b64f06880140895663000080802e0800a631258ec8018320b14000e9e48d800660803c97029f0c80060803127004100801e08004bd045e5c806c080032901e314804808000a70288ac804e0800fa100be40800408074b90004c880920805567024b8480d60800ed11cfde885e8046db800180a5a08025403c5c0002206c294007a17b1780012087d797000184800a04ef300036172aac003801b2bc001004afdc0068080103d005da48018,
  0x2eb77404320806085000540815208006f7003c4c8024080026903431c800a0801e0b0161408032082574001009000c003c086f74500006c80260831ec10000e880100807f43003018803608000ad044874803224db680066260564009a071148005a2cb9d4005cd15934010202891800fcd3b260004e080f8d7000bec800a0803a1300a77080e608055a9007d9c80960800e9b0384b88040080018d2018288024049170003c50e638001e0cb90400320800359252d2886d80800a21db8cd8803408016f7016c80800c0809f7d002898800814451800160453cc00240800eb100e7cc801408334df00053c801c6efd6c002c08000292bd12c81480800bcb0069b4805a08006d90059888012092c19100000c803808020e7049f3c803a029460008008003010d4120801c080534b00127880de0806631008bec807a081b48000c17f0e000220804177000e9480cc0919a4003c,
  0x80003b3f08b8802602999c001e080ff9d003b808006040bf4001808000b30481f480780812961002dbc801008071330070ec800e08006b90274188006137744001e081000f00029080940800445080079d0040f90020081f8c70001a8806001bff802ce08028d5005634807e57ea30001a0801f0d0012ac80ee0838cdd0006008096080a1ab000ad4802c085148500002c8028554d0c006e1f183000120806f790037b4813619e24001ecab463801560805b2500042c809c5ac42c008c08275d100008c8048089660500009480420800eed01d46880220801bef002d0c8002078b30006a08002d7087dd4809808036d1002d94802404c20401a8084405900009c814a0283e000320801b2f06cf148070190ac4006805009c00481cddc400540801a5100523c801206cd10002442fc38007e08033250059e4800626e76000120804e9b00f6dc80280800de5001e0c80140802605004c0c8070,
  0x1168b000cc184428005c080011b07f94082100fdbe000fa0800d1f0040a480380800ae70072bc800a0209e8002c0812eef0001108004026a780042081c1d10000e4803c30bbd4007a13fad800b81a99e80030071358006008004cf01ce188042080023316b9fc80181d195400060811c3f0017b8801e080279b00668481200801ae3003dbc802a446b980060081027900061881340ea8900144041588024c1afef001020802e030088ac805458b7b400521d59e00012080850900adf4801420bef400100e4edc0014081cd4100025c800408004558a55a4806cc232ec00b4c2dbac0096080f35f0016f88354081c300020052b50004e0b900110000048006080033508003770138390034081fd3f0001e080661f5c6c0098084119700055c801c080a2f7001a948014069434002ec9127800c00349680426084814f00015c808a,
  0x800305038e5480121e6a60004e08000e902e9b48048080d2890058b4804c080f0e90021b48036080d2170084f080b408612d1000108806c0800463003ed0803c080011b014a78806e08032170030ac81440800a7f1c71bc801013a6dc00262656a80006146bdc002e0c2c40000e4f697c000a080003b2286f08008599b00001c08003cb075eb880901c3db8007e0a01f401160801d09002780804604100400480820dd1000564851656c298004e08003fb003b4c80ae08006d9460a4080360812b11001bfc800e028a0800240d41d000100f4c50006e08018130433ac805a093545d00004080120807303006424804608184e70023d0800c0802fed02edb8805008006fb1843d8811e04b4ec01220801945027268817a1f0afc0028080001f08001f3649a350092080096b195d90802427c3880052080010d278a8480143cbd3400fc456e2c01200800c6101454c809423139c0036,
  0x294ba8001c081a1070023a0803c080201b07a058803c035f70007a02221c002e04de20016e080061f014c7c81140246e4064a0800cb500534880166b004c00800f63ec001608059bd0128708050302bf00060080bc4100085080648e0f38002c08001073b2af080280801cf9002520806e1aef1c0006d11d8800400810c3d0001f880060800b7b00213c8038080399500c62c80306a6754001208097870001b8801c083fb990000c0800e080049303ba3480e48e222c003c08002f52ee9c4801293214000040c4218011a08011c5015e3480181026fc019208015650fbe50811a082274100039c842e080236b008720806a0e430c00140c61627000004808408001b100e894803c082434f00006480180809ce9001c7c80062b149800340805d6702bf808030080024111a4e08036080036d240bf480540596c400e63436c0023a08d05c0016080080f00df20800e,
  0x8010fd039fa8806808004a3a10fc883100804f25014c88805c0800277c134f08048023d80003408b9dcb000018803808391c30001b8800a0800e2f00bd9c81080e79e40440019d1400e8080010f5b62fc807e0803a03001068802a0409ec0056026d28005208243e90004ec801415895c0018080178d000e3c802e080008308e62080a80803f3d004170801a0800ef93311cc801007551c0014080addb003cdc802209224f5000030801e080100f33df448012080051108005570054910030080042700e97080de3bf7fc015e98cb5800420800de700100c8096080044901479885681346b800440f3d90000a0800e0901e47480801a749c0052080046908004e100ddb90012099744000c02a8dc00200601340024082559d0002cc80c423a39c002401a96400a408020ff0021c48036080026b249670804c080020b080022d02506900600800f67002f58803037b468000208009ad006d2480a228ae90003c,
  0x8000d30ae210802408019ed00d18880120800cf7010e6c82b80818f2f0003e481200800f7f036e64806233a310001817ef00002408008bf50cc3880225c09340024923c04005c0803e0f05b574801cd94d24004e080690b003d2080360805437002a8480080800f0d0bf57c8076d9699800ea0800581028a04835a2719b0005008072b30029908052045834000630b0a0005c01f1080012417d7c005404cda400480803aeb01145c801e080548f0128f08004080036d00a098808c0ee6d002943911f800ba083d50700012480040800c4119acf4805a01d32800024b535c00300ebc84000c0802f29002c9c8046080020902b2f0806e0806f61001054807031e45c0044080483100238c802208009e3043818807408009890f2c6080580800355145bf080421c65cc00420800cbb002e68808c34e4f0000c266a68011e081a5e7000f2480201019cc0082,
  0x80723b01118c8046bc57580012080025101ffa4800c237534002038c5c40096163210004008001af02c19080d808071590011a0819a0807d330001c4839c01e614003c08033470036f4805a096dd8001808053150094288010080085317ce988072093b69b00000c80b60800f43034898803a08000c70ea4a480300800ffb00bc34803e080bdb3005e78817808005d1008fb8817c0806079000b3080160804b0b0010a4803c0801e8f009204801205c0b800380ade61d0000088040080037700cbb8809c05a90001020fe9f4003e080308508cf8081320319ac03a610a3700006080157d009024800808cbdc001808000e90e4e9c8010334b9c00840804e2b00d944800e080a70f009340804e09103400c65fefd8001c067c20006e0804fdb00b60c80160842175000168803c08007c9003a20827e08023ef000ed480ea1a5a300132085100100007c81aa0800c890047988010382bd80054,
  0x2ba24004658f7d000606b2470003c08000832b1538806e08000614ab3ac815408005db009b64807a08315250009a0801c080031d008d18823a029cac01020800283060690823003e8d0004202930c00100a2bac00ae08000610800095044b51002408e87801b805b1a80016080014b080025709bcc5003802cc1400ae083faa50001a0806a082a0bf0006e48020c9728c00965e51a0004808146a10009d08048080014b00da808022052c4400f608ee3f100003080685ef48000480820fbd0005f080a2028904036408012b5001a7c802a4224f000d80803c17000c6080b438a22800c01d04480350080485b00dc48800c080017b8fad40801604029c005c04a494000a0801c331caf58800808013bb00215880a008006df5c25188030080058f00bbf8800e1c5d24005e0a95c0000e080033b00f284803c0fbd1400525bf848005608ed24b000014800c,
  0x1644e0009439d1b803380674c80040080db170017b8800e08127c9002cd4802e040a700018019b6000da080288107303c802a04a39800100827dab000138802a03f80401b20802cb7001600801807fe50000408018f50cbfb88026080155f05521c80cc08adb8b00009480880801369336684800c0800233166e84808c4f1dbc008a08004a9006770810c08003f50057488230080038b0800709006009000408108a70014d0806e0205f400240ca96c00221f52280138080014b00da28825e367d4c00027da3880016081515100332480901d4dd4005024feec00cac5ec98003008041590036a8805c08000c70681a0808a571dec00d80e611c02b808003730371a4808474bccc00a60814cd100019880421aa4a40032049df0000a01bce400440800fad00bc748028047274004401ea3c005808004eb00b4cc80061a36400032,
  0x804291004034801e080c59b0004a080181d945000480800551013a208088080009508000b50b2c51009e344ffc003608000a309ec48806a20127c002007f9f4012608176d5000a18810c0803509006e108008040ba0012c73f618004608002b3017a84802a0802b6d011118802a08165b50002348072046cb0010808001fd88dee080660805dd700096c80380807f43015a0480040801337045b34800e0824ab5000340800c080003d03dc488028080749b0012488018080069d314358804a08000bf08003a901595d002a08007d30049c0802a7fdaf40096080082900bd40804e08000c10af064824608020ed000a48801e080b8f90005748052080062f00328881a00816699002d2881680d2cf8000a08464c30000b4802a080002f4c3440800c08003d700fa0880300678a800a805bd8800f28541ec004608002c50180188062080058f002b84804e0806c7300d5f8803606dae4007002d90c00188f4d7400066c4b600080,
  0x3d36c00e86e9754012e0800c2f329a808082080165504103480ba08080e1001308802a01f7ac00440800c9d051224802a08002f976130882b622b2c400c8210ae4005822431c001a08001d3d833688064080008304749080020800eed00184c803421f8940078080014b080017b0943ed005a055da000c83d9610022c0803235022a58801e3580ec006e0870a65000020810e496324001e02f1c8001608060ad00074480860802da900071080768ca54c00020fe3e0001c1acfb80030d16208003e01a2f400a608001c1035c40816430bca80346080074fb3ce5c80501e48f4000a04b1c8003c0808957003e40802008000df0800259102c810004d84008000e080032b009c1c801c0806ef90003fc802a0802f11004f50806008013bb00cbd080f20bb42c0166080125f1ac5e08228080e171000a508068080458f000440802e0800fef0155f4802aa1b1d0001a,
  0x80bab5000cb480180804897003d8c807a0803481008db8800a08000fb955f7480020800347a2f6b081020800ae70100cc81560801d3501d3e08136080235103990c82ea03eae000346003d80048080067f091098803c08004a908005ab0079b1003099fed0000208184c900055c803008eecc1000014800a0800161244398806e2bc1a4000c397acc000c080159700e7dc801c08073f300075c8030080064929976c80c2669a3001b42ee5280002023494003011c6b4005812851401400803ca7030a94806408008dd00e55c80200297d4000a0801ad5004b7880980601b8002e0801d3f013314801808004550412a480d40b0ddc0006080062f00aac8800c058810002807af40021e0800ceb38446482768c43c8002e08002c50272f48012496a28003c082d629000ae080240800eb9006ac8801401b6b00114080092f0e567880fc5a75b0004c0802ba3002538803e10eba400a8,
  0x18c1ec004e08030bf014d30806008002ab007590804208022ed00183c802408963a900003c80267c2e0800d2080d7110001248060c36f4c00f06e0254001c080042d0194f48050459ab400100800c7300246c801e0800a850501c0804808000592a837080500805873005e10801e080758b0006a4805404ff64005405126c014a086940300013083de25b6d4004208002f5006f50804608037a9001fec8024080e203002ae48012080046905de28800c6d48e0007205631c001208003a1004338803014c328006c1387e00024af23a80026080159b01426480a2ad1a48009c117d300016a0fc2c00980815695000704808a5a12a00064081002b0006488078031de8000c07a010003008028810041708014082f531000058802808055c9016d8880562ffe9c001008001e700d0bc802408b8a3900003c802a111ab00084080044f0204a88018082b5550000a881e6,
  0x80074f108d4480720834703000090810a08017f3008cb480ae08002ab012e0080060800a97350df48064080181d03762c80080801c130024dc800608020511005b0803004cff00118cef580001e080276b048a8c8012080c9370005a08050028780005a028a14023a08000b3080015b0594e900280838bbd000348800e574cb400a8096241f00001c800a080148d0d46588042382dc4003c080010d06c8dc804a6eba4800880801229000fa8801808031f70004c8803208008bd1a74648066079468001c08001af00a83080780801a11001f2082e40321f80034080047f004710802408000fb08002bd02adc90018466998007e0862cbf00021c804a032c38006c081cc25001070802e0801357027b94801a203540001c080006b1302a880480ef2980014080026b00f8b08040081f7ad000150801a080481902422480a0080b82700062481640801f0107975c82f80801669006dec8188080d32100040c800619d2a800040800043617d00802a,
  0xcd14f0001e99c12c004e033b28002c8632400102080016100aab48078080092b003854801c054d74005a1504e0002a08186b300030c803292b41800b2080561702028c81140801877001c148180080b5e70031bc8002080009d0800133211089006c04afc00034080042774830880da05bf6c00420800fb3002aa0802e7a4c0c00020801b410487408028080545f014c10801a08077b3002494803c071c9c000a7ed5900048080074b06b760802c103978001e2fc4bc001e080027705b550801808008ef004760800a0835aaf0007d4802c04e0f4003c08011d10029b4803a08075a10018d88026080892d0003f4803402e4dc002c080150b00d8ac80f065234c00b208017e1003b58801e070efc007a0702f800240938000048aadf5000ee0800419003b4c803e2b2d2804ba0800ab520bcbc801eda87b80012080035504428c804a08018b9002a70802e,
  0x802e010014588030a432680008a8d5b80018037808010202f3bc004690e9880032040364000a08004fd003ab0852a080c2890053b4801c0a328401d60a4bb1500000880340de1b0002c372db80016a94cdc00360c55200090080003d06fe4080b608016130ccb3c800c0659fc000608008dd0024108028031e6000604ad7e0005a080e639001854803819b644002298be7800140349f0000a08021c101b36c806c2dfa5c00920800305016780802e088f69500009c802681a378007e47de6c000a0865c71000048809c08024290067b0803808006652508a080ee08018f525a40c800621ee9800120864f570002048042080018d06def0806e08b1240010080e75300014480440803f7d00395c804e2417b000580800a39020c4080780337500018972d200096082b1cf0000cc808c94ff0401cc96b934026a,
  0x80015d00bd248030080157d000e0480f0c7cdac00740f4684048608006bb1d9038810e0800cbb007144801c0807cd5001d4c80129af710001a080040f014c14804c7c82c4002c08077f3000374800402e5b4000c0b0784002a5e5be800800bb8c8002808000e9add79880360295ec006e080007f080030101ee01004c0800329020d78803608000a7080082701c86d00ae080002fb871608024038f88010203006c010e080006508000df0f82090002307e040024080477d024a7c8090072bec0030080014b053d6481420982c8001a3cd444044e08009890065288014020570004e08016d3000c1c80306150f40010130a040024080356502d5648098084086d00013c804e080d4950015408018080a993003cd08012264764001e080007f0dfbd08012080bf4d00355c80960800641002da0800c025ec80096080ac090063dc802e0569400038080cdf7006a30804c08007132052d88090,
  0x807e2f00be98803c45edc001d408028310884e88692b0d5540022112410001a08013d900173c80060800e17156fd080ca25071c010a1c9748006408002f9004e00809601cc5c002a080002fb09280802c08000f1080052f00eaf90024080009702d460800405b188000e08204eb0000c4802a080022d062818800a01b6fc00080f7b64009608043e7000428800c080069d10ea00801c128cb8000c08002d7057030803e233a2c00240800d010203bc8082080013346375880020800c9d004d6c8066058078012098235800540800199008b90859a023f2c01920801df9001978813e08ed2b100004480520c82f8001203b73c001e080154302e6c880362a62c4003019ea74003e0800dbd02d2f0802806354000327eecec00340800c83005b8c801e08006fd28ed388044068350000c080023902a3f8801c080013d0502e080aa080062b003314803a08003fb3d9488801e,
  0x813b6b000220801c0b6298001a14a5bc001e11b3e80010755fe8000691baa400480801cc00440807861000974805808002e7011b1481080800cf700f1d4801a034cc0003c082b969000598800408e5c000bc0859a800220e8c2c002408261f70000b480020805b790032f880060657440052796788007a095134300001c82400802d3b00050c81ae0472080006058efc006c028ca40002043250002408046a9007c88806427b6400260021d0002b632084400624a7d1000365ba1ec001c0800035218484802608000ad1329a080220800481092c04801e0801163014d60809c080630d0064c8800e0d35dc007e0e029000164762bc000814b61c00160a7e38003c269f70006e12bdf40006080a3e5000328800c0804d3303ccd0800ac65afc0036080013300beb080128f0ed4002a,
  0x80eb85000474801207b948000c080fc3700537080320800ffb003f5c80d628206000726999cc007801c77c0182d22108008208008c3001e9c8062596ec0000c0801c270040e8802e080033d08003f500bacd000e08003f1039970800a226b9c004e02880000421439340020080059f917ef4800a6e548800ea08007c90bdc84801208006ad00867080500801a2d0851f080a8babe400018049450047a080552b001694812c08e190d0000148004080433701815c807e02454000440a33c6b000008800a080179b0086dc8090082d94100014480020800dcd4cc900802807b3300036080e68d000a5c806606a1580026080064900377c801608000f1795900800201b584001c08018e519b5f4802a0bfcd0000606116400c20825a8700016081e00800425006760811e080013d00c93c800e08018eb09e378801008005151d8368804808006cd014988803608019ab0f0f24866809f8fc001e,
  0x1be038004e04e0ac004608013f9002a3080140800757007828801e2051d400d0036edc003e0c5e90000a547eb400660253b0009c0e57e8002c056d80002808154ab0008108198080010d5ffa008020369040002408023b1062258802809c7680002089e7c00040807a7d00054c80ec0800fd903695c809a080634100e850804208030370005dc82a00800af101a2ec833c0f4fec00209527bc0024033fdc000a08019b5000a988014631df000602a745000f00a6f30014a17561c02100802267002144806c8dc7b4001e08006d304dff880220803209017064804e063f4800303b66b8003603222c001a13d698004037fd88000e021934001802532400520803eef000b888006019a64002007c87c004c8b1f4c018807646c00e408ea50f00002c8322080003b13d4188096,
  0x8097a5001f64805827dd34002608007eb03b9c080460800137080026b0b4295001e0c19f80008261f980040080096b0caf98803254330400525539e000060801727000ce48096080059f0a1478815608109db00096c8060bcb2fc003208007371fb658801e14629400d8080016f08006d901078d002443fa6c0046082976d000528804a3d59740100080075507e2ac80144aa6dc0030026d1c00422b1a6800a60803cb50008ac8102080025908002d700808903e00800aa90d7a2880b808015cd0012a880c6315ffc00061dece000020808df5000a6480dc082b8dd00021c801408051a300d03480185cd25400721ac61800100801ead009f4880380803b5f0051b88184061a7000c21434140076190aa000320fae4c003a08005a72800f8802c18adf0001008004a901251081b2b3c92c02405b4b6400b40c8d140136322d5800920806db7005fe4804e,
  0x544e4004cb1ca14001a02f8480058080112d004488800c04bea000140800ef9039da8800a40c0740042045060001e08f28c001834805400e404674c005c65ad940010a4e3a4002a08003d71038c08026082758f0006a4800a1bdaa00018b566b000540802dc7004938801e2477ac00de08182a50000f080b6069f9402b8ab7244009a08002331a2f80800c08056d50080b8803218dacc005a0804369001af0802208009ef0d80b4801a294aa8003a1778040048161de4001808003df24abfc806608000c10176888048049308003e080616f00034c803a0b46d800125713a400803bdf4c006a0b44e0005008002871673c0804c090c180098081a6d7000a48804c08015170013e080380800191331430804608090af00f804803c0812ac7000c8486a80234cc006808b762f00004480062bfe400042,
  0x80025f15161480f608000d3019c988068216e08002a08004b1137be481f208009490cb83081c8490e20003606d7bc00462408280018194d18001a0259c400840884cdf000154811a08023290802a8803c0a23d0000c080442900a838803a080137b03dcbc808a08000a308000f14715d10018080673100024080300803263029e2080a20800b110cddc480069b4ab0004a1cb74c001c080b5af005c7c808422ccbc003873198c02ce080025100f27084d0080078d01ced0806408042890206e8800c08182cf000450805ca6e4a800b2311994001a08003370090a0804c080c18b003828801e08004b10075fc80302963c40042080061f008a7880540800b651c8c008014acf868003421bf700026082bc7900031c8028080042d008bbc80080800a3daf0e4c801808000f1024a24813e7a838802ee08000df080015d0119b5016e080d94f0005608084080f00100552882d01c3bf8008e0804285018b948014,
  0x12d1dc000608017c9001770801851f1e000f80819c370000b080241e6488014a0c0c7c040210b130004c282288019a08003d765a70c8036a19f3800405427a8000e0ccae4000a0804efb000678802408000a7015ba0800e08216c0082080002b080007f08cc41001e082e28b000aa4806c0275c40098163084001c0804409039fe4800e080020900d768801c12de30006c839c58000c0801b3b024f00802a5a2664004208050b701033880ae0ea08401dc0832b3f000154800c08057af00acf481aa26a8c800780800b5702fc6881da4a9f24004610000e91f3c388012081994b0000b4807802da14002c14453c01a25a7ba800de0390fc00ba2c66b800181c5df8006e0800a391a3f84803a0816c03000c488006080009d0800281155d55005c0800e9b02851480ae0288f8004035d648012e0810bf5003a3481260800dc70022f080d6,
  0x13bc4000100808e0008008016331c7ae0801e08004bd1e7a3c800608049e503f0688036082320900009480465fbaa00018045b700008080031d0087a0802a080024b011cb4802e04c7d0002406589800c2080062b881c6c80ba9724f0020433cef8037e08211e100130c806a080f5fb0018d8800c5151c0000c11ed2800060d8c0c00e40800503003f6c803c080008b080064d035425006608001df008430803e080163d001574802405bb8c00280800511002e14800e08108c70039e0808804f8f0000c8716f8005a08005ad011d3c808a081557d0018f0800c3a46e8008408e502b000030801e03acec00148d001c003a03dba8002a07d48400500fcadc001e080079d2cfe58801e078ddc001e080035b0193f08010080076d008c10802a0c34ec008caf2b8401c610a5980030172f3800783bcaa800502bcfe80016,
  0x544f80026080041b0baab480600a13440004668ae400d40700340028080015b05991c803c080c6b3009a148018110cac001e83fd7800240803ee10237608086044f54000a0809c230036c08380082445d0002c0803c0801945084b78804c496a100014080b8bd007e68801c080071f00d590803e080043f91495c8012068f90007008026ad00b130805a032eec003c01c3a4009e08053f300a7c8800c025fd000640800035080006121c619003e081f2df000554802804197c0024070af400601848b4043e0800b89044e0880300800595c001088002080694f0029a48040111a1400600800a7b02718c8014080014b01776482080398dc019e0800c41427620800e0802335001d5c800c1e7cc4000c084a9e700018480420b42f0005a399994001618141001441fa6b8003c0800305005430808a252d8c007a095978004e0804c93003ecc8246,
  0x55f8c0014080144d012ee4803a080006106f138800201f34c00120800de50159e08006080128f00208c803a0800b8d005520805601d51c023e08018ad000b28818c68562001682ac0f001380800c777513e082de07750c002e0801e6d0244c8803603216c00240605f40044081dcc300050c800cc814b4003a0819d8f001bc0802a0800c9d0026ac805c08d764000c0804681007154807e0827f11000be0803c08006832a23a8800c0801f1b12b930805801b4e0004408007511dba1880360ba686100000480d0085c2190000b48032080115909fbc8809613d6d400720801f4b01de2881a402371000b80800a7f020d60823008fc6c700004080400805363001140801e08700ff000054800608000d301642880201c7668000437eb7000302046f0015e080644f00c6648058080031d06660c84580800407030c748016080008b124758800e40275400400b98bc00080800f6b003aac8022,
  0x800097050c708030080122312cff0802c0804d2f0003c8804c0ba5400098080247f003c10802a081740700097c83825b19e800da085d6670000dc80be080047f08005150035e901100198b800484838f8000a081b1210005c4803c3a93a400260259000064082fb0d000678806e08108c100128c801c08001330302dc80140802fb3000d84801608030e500b5b080f008013270019b0809e08018c700cf1c808a171da000668d5aa400281f60bc00320800fa101cca0803a14b74c00660aa0a000c205b55c0058444dbc061e080116f018b70803808003d10a1b00801225587400060800f5300d4f0806408020e7090168802a080011b0407f4803e0815c410000e8806c080230b014960804008008591db2608012123a4400ce08146c50001a08006021bd400b417b2ec003a625ab8000c08e3e0001a1febcc00b87a886c00060801d690586b0813a1ce5fc004c,
  0xb2fdf80016cf55440008085954f00004c807c0ebbfc00a8080732b001eb481f8094c44030208000ad02264080040803e1d0009188006064374001e4bab30003808004a388db008066d52d1c000609db49b000008804621bc1c000e080430f001780804808280f90000b0827c080028d08003fb00f8990144cdd590000408022a30012a8802a0800779004e0c803c088af4011011d59c006a081bf3d0000a8801e4a3e74004a080030108005990083f902f40800dfd67d6b080a225da14003428aed40012080260b00276080540803491020b08808a080335b002ab480780d1d24009208067ab000290803c455ab8005e04062c002a0800e75013e1880066e319c00540800d3d0019748056638558002a061b4401b6b6d1b801065d39e40030086fbab00003c802a0800af30558d8804e0801df9012a5c80200873bad0000348078080107938ecb48016080006b0319b08030,
  0xe7c38007e080be8b003c1c8052080152b079608801e045984001e0806d250011d08030080047f008790800e08001cd008ce48046b8bee80030031b780014082ae2f00014080840238b800b20801645000f3c80c60802f0900eb98802008002932d1dd880167631f4002408029a10010ec801a02ea2000d803cb90019e0c4d77900000480a01348140024163d3401d48b9ecc00e00c9db19000004803c09355c011e080b647002a9082ac080015b19eac8807a080c2bd0041bc804c080052f0de5948012073cc8001408007cd16fca0800c147a5800123f2be400841bfe5400700802a4f0062048038082dabb000124804c0ed6e4000e01a0380036a02efc007e03c6700108080051b0067a080d808013d50fa1b080340800de51abff8801808061c7012ca8806c080025100894082d60803b450656dc800e08030850004e8800c06e4a0003c0800cf75363388018,
  0x148fd4001808025f9001fec80540833e6b000684805a080ada1007650809003a170006c080763f0007f880300802f2901cf0880aa081f463000f1c80360800a1f0016d8812008016f902163880040800b89067770804a082e59d0004ac802e081ea0027e0800df300e17481020323200226080005308000f12cb35d005a08117130005a080147f109800e408004bd10e3b080342f1e58002a08009850122ac8120080549d03375c81080800923003bac802c08013c3001604800a2f4fa8002408176f3000db080ce20c90c0046080023b08284880140506e0003008005db0800653003ec1001e08123eb001e1c80280283bc000c08095750005dc80185f6c04006247cee80012d2a51400902b714c000a08041ab01aa3082940936a7b00001880061a8164003209477800300800bfb00204884081286a800fc2b31b000160648240014032fcc004e0738e0001c0800029080002b1a5d890020,
  0x43b41402461fd1f000c6080e2ff001704805a0896925000030801a0ac1cc007203c5f8007209c90400340800a9f323bd4806208026c30108b8802e0defb4001a22266800300816763000728803408006110038708038080e02700302080120e7a940006080546b000a30803c0806e3b007b2880600327f8001282036c0054082f4fd0002fc8024398804006604d2d8003a080125f000f24819208003130bec80800803fd30002808000670344a0800e2dfc04002a0918b4d000010807222868c01ce0276500046080116f01109480184e1b840026044308005a080025f30badc80160800e9b103ae8806242d4b4001202cf6002da0b124c001404897c0084bcbb1c001c08145f90000b48032136460048c0800fd9002668801207e92c0010adc1b400062eb1c8001208000bf120324803e0a52c8002e,
  0x119e8400100802f8300bd6c830c080692f004be48036080259d00f090804e0860d6700003c8044080b40d00494c803c0916b4300002c807c08010fd0b1bf4815210000170800029d1e8b9005440b530013c7285f80300080148d004278802c14e4e000c48d3eb800660800bb90014dc8044237c7c0036080c0470001888006080051107f5f4800608527cb00004080720800599c877f4803418000131145f4802a083f3c10000608050080085907750080e408f0ebd000028810e0802da1002d6482e208007eb00d4c8802e08128e10000fc804401cacc0016028c38007e080119b05c3dc80183717e4000e08004e10059008018335c5000246144b8005208151bd0000b4800e08006d3007018800a0800047115d1c801241e530005a2093ac004e0d2b4000260f635c01420800043080005978681101d438c5c80342086ff730000fc801a0813d470006d08084080229100da98801e01dfec0046080009d537b408012,
  0x80032bb32234801e086be150000a08004034bd80008264f3800d8080151f1a8c488024081104d00539080a00802467071550817a28785c011008020fb020e0c80f017fe9c00a8080082700509c82da131fb8003c04a220000808036350073f080040ddf58001eab71f4001a0816ac30001b880a2080ecbf000a0c8010080063d0088d4800c03717c001e08017f50cf8a0802610853c00160a480800a807ee5800b0080184d000d88806427c7b0005a0446ac000604f0b0006e0805cd102379480220a6350005605b0f400463694f80078080035b0071e881080826ffb0001c885d00800061c595c8806e0802d89042b8480160800b6500231080140b6798000608d3afb000014804e0417e00070a5d5c00012023c4c001a081cc9d000188808808001e708005fb009fd9000e0bd85c0024327364002a080125f0058a0805a0703e4003c,
  0x56ec14002c0804ea10028c48046080350900a0f8803c51b310000610edec0044080044f0203ec800c080214f0129ec801208034af038140800c052f280088aedc3800f2525c8c027608be89100003880283af99800200800a7b38fe18802e0801cc91af9dc801808006df405e94802602f2a002280a62d000220801cf30023ac80720803c0d000af8801e082acc70000548012019cf8000c0803d1f0673b0807e01ddcc003c080958f007e9c80382f1a0400220800cfb1a9fe8805c02b930005e08054e900060c802408039b302d4ec80541445940026c2c918006a080074f0038c4800e01c268008e0844621000354810a0801b05027628808a073abc0226080049d25f098804808001b173c2d8805a080a85f0002948008080134f04589c8034081181f0003fc802c18da5c00100800281105dec8054180a14004a034d98001008b187700001880540208200002,
  0x4c15b4002808011fb0012e4806c0272f401b808000710800095bb9cfd00e807a99400e662dff800885e261800a408e1989000040805808003e5006f90800e0383d40046091908001e053fdc003c080136700bf1c80540802da900183c800e080021d1f98d0817808037c9005d00801408004a300adc88078045e18001810ac78002e0d87bc007a0800ed10a2c3883ca08008ad01557c80260801ee3000968801e4dc15c00548fe96c001c17997c003c1c19ac00500801bef08884c80be96a66800bc0808d0b0021a0800a0800a970693b4809c0e9cf400a808004c730b70c806e0800347006a4880120892927000064800c08028f704a504809c080040908004c100b61500e8080094315d4ac80720800a6312fb4080c62b4c6400423cb91000140a98e6d00000880b41c09a000ae0803517002e3c817808000e303a70481b808003b3039034811a08030b907c1f0800c1fe5d80016,
  0x50db80024086e093000140803008006c58325a08022026a6c005c0834a41000044802e3fd24801c426a10002140800907007b7880387d4ad8009a019c8c001a2bed00006c088ec6900003881066d1b2c02420fe4f80028080202d0cf438801a99d064004c042cfc004a5f9f9801721ff74c004e01ae380026083423500026c800c0800ddb00158c808a0808a0b000d70803a08021f50066b4801e08026cb0006c0808c0840e13000068802e08006c500633c8054080014b021ef480920385000690b534600012080425500068c802e08005fb0377a0803e0a1251300001480042cadec0018085941300018c802008509f50001cc80820809d9f000168805a0faf8c00320804b130009b0801605fea4001e035808000c202410000e0610cc001e0acf4800040807a110018308024080006b0c40388074089671b00004081780837c750004b08002,
  0x3b0c8004c08009e3108600803e07cd3c00103d590c00200804ecd03d694804e080029501fda880460803607070584816464f814007608008c30187f88032080625f0250ac822e109d4800820f2a6c003204b320005e0a8e72100000c8012080004307bb40807448ebd8000608357970005d48010080049d0d34dc80aa0801ae3052eb8806c5842000082336ffc006e3bd460009a080187700422481705bee9c03a00800829038a248020080006708000953c2865000403297c0042080003b08ac00804a0802c8700a5ec80180800133025d5c80460802a8300ec1082de01fa44008208003fb0043b080620208b4000a08006834bbfb8800ec3682c00123800f80030080037703ced88054a92290003a08082f10002f480020ba44800122b2d3c004c08076df000a5c802c581dd4004830ef74004203511000160801aff0008c48008a51a540036,
  0x4ee2000120800a97013f4c806446a8d4008a08220250004e08038020650001c51514800141469300024086bba900015880220803f5f000dec8062080120d01d240801e0800a13ac0b5c802a0807d75005b1080a808297310000a08040080025f0bd720801e0802b1302168480260802a8904280880420807dbf000d4c802a080007f08001fd22ab01001202dbec002a080048100656880120812c1f001714801803af6400e4043a44000a080605f0036d882d808000f1011d9880060901e4007e08003fb0047e0800a0e05ec00086d24f400ea080127910c298827408016bd04344081d0080772d0018a08004bd46f8005c0800ffb001ea0801e0397c40016080017f0800257017cb9003e080263501aabc803aba68b800087fb9580094084ed0007a080479900d0ac8016367c50002006a0300006be003c00040831840038080b53f00062c805e0829c47000270803c0802e330031c88410,
  0x1321a000900800a7b19b7408016082825f0001a4807a0531e000060810b9500011c801808000710bddcc800c0792c4001c082c6ed0009cc80ba080007109bb2080f208001cd0a42f4805202ca780026080281b0035fc8030074fb400101858d4002408051250043448026b8aba80048084b829000208804608006ad26f37c80aa0a7008037808019b10c5e888372080220f002a44809a08003df080048b00c0c100320835261000754801e0eda60009a3863c400500803a270190948040080065330c8f4802686fb00001c0800a93016c0880020800b8d39b5ac8016086e1fd0001988038080559700dc88800c5331d00004080023b080024b01f75900060a24a4004e080001f0e922080740823e67000f688088080031354c2e8804808000a31f5768800211441c000a080465d000fc080300803dc905d8a080080800d7900a870800a03cec4004e052c20014474ff2806d209a41c002411bc5c0026,
  0x8220a5000924804802f9c400120805197000438800e0b1644001e0800edb063be080760a782c00140810675004ffc8070080872f00552c80cc1ce9b40048081116d000564807a08019ab002a1080940800529006b58802008006fd0424b8802e080164500273c80ea032d18001a081087d00178c851a0800dcd011d30837a052a9c00180803661004924804c0b8aac00321313f0004c848028003008025f90103c8800c0800293011760802a0a133fd00000c802a0800b9b07e8b8800e08015b5017c0c802e0d7c400050223ae000c69d6b5c004c1165bc003e080003b080055108b881000408064db0004f8801a081f2ef0001cc80160802203022878800c08000670291008014080009701b3e8806a080009d037f14801e08c0a4b000078804e0800f4d2b425c8104080013708007db00eb0d0118080120d2a0a2c803e0808e8d0051b88028080085f451b18875c9a4cd000300df8f0000c027dc800806de178000c,
  0x80a7b10078fc8030080028d011a6c8464080d06f00036481d4080046308005ad0047fd029a080024101a828802a13478c000a1022a00014080019100c2d8801208003370bfddc800608135c50039b8804608c247100006c803203f698004008002330166f8800c080003b220ec080480801517015e708014030808002e080062303693c802408044a5000e6480180800949015f6c80660c4ba8002c0811f330003d0806a79386c00a414659c00b8082bb55000504800e081c96d00015883ac080010f1a9d3080620841d370002bc803408023c5023e14803208062dd021a00805224729c004a080004708000e915854900040801e6d05f0408024080159b005d788002080acf1007274805e03f258006c0803b1b0215a0809808000bf04da50805e07e174018208002c507961080ae080538f0009ac80527228b0012210000670967e483660800c4103cbe0807c0803b23003fa8801808076f100022881220804d8d02615c80a2100000d2b5d90807210a5840010,
  0x8006fb1dea10801a080120d00164c802e080061f00690080b4bda7b8000c080aa150010808092080051715d88c801004f3a40078080189d0894b480120801d39000d3880080800ce31c725880180af5f801206128180028080a907001bd880200cb51800588ada88004e4aa7a4006c0fdb6c0048080165501bd14805a216e70000c03193800e40801e8f0087f080200826261000110804e080430700049c804e0803d73005f688006031304006c097652500001c85520801a1705ee5080a808552d90000808076637a040018097f443000024817658233800700803ae1044a4880a409389000580853965000120807413277800785d40d80042051a3c0040080100300b5ec801ec70398003e0800283021a0c8040080619d000804803004578c001e19d85000c81650a0003412dc08007e08009ad001f2c80261c9690001008008f94f22d08102,
  0x81ea43000a3080d6080694700027c8006c3af380032a4aa9400421c589000187a78e0007e0805347001d9c804808af87d0000c480a8080048104b80c801e080016f080018503c4d90096080044900571c8028081ce97000d5c800e36c29000400383d0003e08183a1001b9480220800fd9004b9080620c57b4100000484ea080eb390009d882be0428ac001a3d3b68000c0809e270022108004080010d036468801808001012500688020081234d001748801c17d2a0000230dc34001e0800b9305c8a0800a0802e2d0a4a24805c04b19400a008002f501911c80622809100082081c117000bf4803c51507c00c00959443000024800c080184d008e5c802c23fd9400f608002770272488018179e28005a024994000408001190131f481220b063cd00000882045a4300000a04babc003801b3ac00d809b0613000014800c43008403f008000fb87f06481720997500030,
  0x80454102117c811e080028d019668801404385000220800a85bf9fc4800e0800e090020f080180800053075e8080480a6e5c700001080f00800d870017f0860480c74801c801ba0800080a5026700000880900800a7b01a638801208007730131b48012507a00000c0840f450001b880280802f57023e38800c081a6b90019808062098318100001480041bd67400180802e7903c234808c419c1400546cc2ec002e03772800b009f6967000008801e0812db7002c5480580d271400483b7aec005608010a5057ee080f408000e908006c50100c9035cd087400064081a8a50022688068080155f001af88078080241709edc880fa03396c00180804207011c7c803e04e4e80006080021d1bdd5c804e01c3d001060800e571013dc804e0805029001cf8825e08001c105d7ec80c6b2968000201420c0000a080067f00795c805614e8800016022a7c0062086a1a100019080840800955002168800c,
  0x8001370c42e48086080101f0023e0801e10fab400360826db5000a4880100804e3700457880023777ec002a08005cf0029c080960817a8b0007c481240801fa50a5864850608005ab068ec08070081075d002d60801273ed44001eb4078000020801bd9000ee480b408030c70017b4801608007ed2b25e8803808009e3028b68803001cbb8004208018df000c14808a0804627000680800a8ece9c00140634cc001287226000180800c2f003d10804c0f73c800440800cb5071a10807c0815f7f0000a8802001a5a8009c16c2e0003408e44eb000048800c080008b191ca0804adb54c40258179d5c01e67a9210034603921c00260800c9500f398800a4914fc00126aecc0001808007bb4f3bf08024080149f0058c88054083892700072080021a84bc0024080614b00076c812402b73400420342180002057a94000418312c00f60805bf1002df0800e,
  0x1d9ac000c9cd7ac0030155bbc008a08bc7dd000018803608035d500842480426d8f18004a0801d8704664c802802a6e4009c02c0f400205f9e34003405970c007e56bd58003c08005cb086e508020082c9330004108094088960b000048800608002ef490dc48006081e92f0000f0804408005030ef458800a080006503a3ec80b613ee0800e46646a00064095c75b000018830208265330000ac80340800ae706dbb480360800509338a00806828dd50002a0800fa10c78448004080012505565c80380820af50008d4800a2b3b300002cbfd94001e035fb0001c080b813000528806c03a5000042035f94008a080820700655880f80800abd7e8ee88040080006d1047d880380ea448000403558000309865e000f60227c400d2080005304b27081a60800eed0916cc80040800a4900914480ce08018c106a9a080663bb1b4001c088ad5100003c8018,
  0x7e984006c63c75c01921e17880156080254b011afc8032080055102aed88012080032b0052ac801608000bf0380288056105e140018080eeab000c8c828e0bf000009a0802c23000c5480aa08007eb05b8f881420a397400ec025f1c004608003cb2c1c30801e52902c005a08000ad08000e3033361000c0adf5800143654e0001212a5ac004608002a5080035901347100bc08012b90431a880fc5af64001ea0837199000654800e2c7890002e08004c100369c8018080024b00d80c804208060bb0029408020082692f00020080e40a61f8014a080033d008a3481568c6b28002e083e55100059480068ea3d00006430fbc005a080003b05ea10805008006550cf6708004065cb8029c01eb50002a09b3a6d00001c80220835a4f0001388078080082900de78809608019510028bc800e0fcce00058183990002c020c7800781ca7b8027605f5cc004c,
  0x7088400f018000172531dc8170080094f2ab8dc800a080009506d63880140803b5f0019c080301806a0001c0800e6b0036188032080096b006014806008004c1004364801c03023400084641dc009a080006708001df02fc29048e080027700853480a8453f7c00160800581008bb08008080076124fda08046024684002a08000430ae6008032081753d000244802808060530003848102080008908000fb0af90900de0801e2f0132cc80f8080064900ed2c82700808893010f6c80280801e710045b480120801f75000d98804e0800c251f839c800c0801d890013ec800243d3f0002a0800af315acb4801220e288004e348244003c0802519000b54800c028ae4002e05f7f0007e080ec1b001c2c80629fca3001aa080092f01b78480ba080015b025808808208000891dd2dc8036080e767000588818808e5f80136391f5c001e3764a0002020c86000160813bc10002ac8026080042509f3c8810e080044905374480dc,
  0x10000fb01d68c846008007d3c1866c802c02714c001008013570026ac80e0085443300014c805808009353c690c8020080325d013c0c804c1417d400443d52b400e20808d010003008008066c7000480800eed01a6e080041670580036080139d01b0cc80660800cb52eb5a0801801c77001b808000f119858080600a3b4000a808073df0062f0806008016451628f0802e08021b3008cac8030080110b000d1480b4082c0a7000264800214c3a800a6080043f009a748048080082100fffc805c11260c00783fbedc018a178350044c0823cb100017880062a62a40012080045d00e0f8806a080005908004cd0426cd002c080522700470c804e0a88e00070097f8000120805c0b003cb4801e447d20001e0e5344004807e87c00300801247000e4c802c06634400300633ec001c07a3640062084cd630000408016090114005a0839ec90001e0818816423000ca,
  0x8005270351c08096081692b00077480540801da711a4ec806208000bf080010d698bd9002238766c003022aa54008a033f9000080b81e000d6815034001a05ab80008401b418005455eeb0004208008dd521f84801c1b5b2c008408072b300db9c8026ca3840000c0fb5b8002206cdbc019a080017b0cc55082e8080156529bf6080520800a7b01863c80683946dc001c08010210074c48042026370003201d2ac0106080003b189fc0810408058a900df48818004bbd801328924d4004609ba78001208019b500450c801a08412e10000b0801c080064d01b3a8807e080006d05466c801808176d700009c8008080a295002954804008006790a6bfc812802edec00340b907c000682678800b6081157f00330481840373a40014065d6400ac0800313015fcc805a0885e970000f0803c0800a630107e8805c01a4e0002e044a54005c,
  0x76dec80018080139f0687d8808a10f7640006080092f183d0880a2080032b6d464c801e0800dc703e1488008b1dfe800189cdf2800240801511002e608046080009501d19c801e5e789800b008001f30566d8823e08000590ea68480501044f4004008091bd00039c806e083976900058080c6032014002808105f500012c802a0547b0001a5de8e400181a817400d08c53d40026081c451000700808e0807c190016bc8048d5579c014c0806e93003fc480040a133400484bcc2400120801b37019e00801411a8180028080121d0ba55880a401ea40007691edbc01ca310cc0003c846a7800340938a0002c229b28004214819c00a808183b90000ac8006054f280010082559d00007886f808018670026f8803a08001e700e304803e0829b63000cc88010080090503a188803008001a5029988805a080152902334c802c03859c002e,
  0x96c30700002480060800d0131f90880025e00c4000c080435701aeac802a59eb28000a1e1e5400240d668c00e4080041b02424c800c0806a4b001914804ed193700024068118001a08212e70001f48058085cd6d00006c806809434c017a169cc00370080003b080004f0943e104e208002b303eb8480180800b5d0049b4800a0800dab0020e8808c08011c5027dc080400801a9303eac0800c080116f0015188030671e080036080309506657c800208000950c4768800a0802e5b005e2c800e4302280010080028d3ea1388018082392d0010c88002020d8c006408000711bb5d480200805ae500b6cc812a074bf8000e08a79b100004480640a2ce4004a79cb80003c08048b9003268800a0a6f14004208039e500939081d079bf1000ea080741b00039485289f718c008203109800300804ad50061f88012080022d08002f50250ed001425c61c00240ab07400b208068570237f0806c,
  0x831cc10000fc800e18000070800065630f71000a01e18c003808077ef000f94804e0983db7000010800a080038f08003d700ff9d001e769740002604649c003001aee400540d1b04005a810188002e080149900e3648482a10048011e723f9c0110515b9400b8d4199c00145ff24c005403fb5c0090081d1c500054480d041fd840018080258d000dec808669bfc000706db960013e080006b0252e48018110acc00384d36140040032274001a08061550002b080240f5338001eb24444000608050ef007d00800a0814dbf001554802a080399500328880200741e8004c0801f5107a1c0801808000e3202b9081625777ac002a080d469000f7882be5dd8cc00b013aa140006082330002e08017cb014d8480a408052610188a4804e75a9d003540800c7300df188054080179f001a0081f809c7dcd00001080060fc0040040,
  0x800905047a00811401c2d805fa121adc005409d19400260278300036be41a400100277a4002608208310000b88034022830003c2000005b4778880180800f4300211880269e1c94001608031ff00b8508062a9e16c0042080903700041880180800a7f8b6e68806608001512296dc80300801645000a2481d20800bf5002928800c08005ab08d810802a08004490064bc80f2c242f800724a922400c4080279501257c82480d47640010080769f0097148212080095f01299882341bce30000c0d6808001e0801de100b2ac80180808f150030dc801c08048ef0008c4808a944580002a08023590017f4803c4bcd2c000607abf8003e0833bd70000dc81d8080586f000c9c825a08019792388c8823808007c90029888024b6df9000660800989002634802a0b4930002a0803c5b046f4480062f931000500800c31011b70801c0836b470005b88068a79488008e,
  0x8020110ae99c800608058d50004b080d408305cb00005882dc04229001d208029d707e6e48122a07a08001608267790003248026080026524ec30800a08324170000b4800208033410163b8800c0801ec70029c0804e086486700002c8016080025703a128809e13baf400160810c87000270802c0800a9305b2288078080358101dc7880360857a69000074803446683c003c0812c490000cc80260806b0f00245080820800515008b1480bc35069c000a15d1a0005a1812e4018006da6402060471e00174080138b050b2881900818b15000318804a04dd7c000a080052f0078908066088082d00003c80e6081c1b300075880fa0800f53000ec4802003f62c0010238a7c004a619bb000dc08fd555000048801208012c1051f548032080085337c7b0804021e610002c1e7fd8000c1fd380008e080009d01b8ac80b603317801ae08005db0b6a24801e0623a0000e055f540022,
  0x5ac54045e08002814869d080e806ea600008080008301f2708030942710002a080ae9b0073b4801e08000e50800151071b6100300800bcf022a80802e080478300bba48026080aef50012f8804c46c2c0001e5544e4005a156930001408021c7001d98806408e810300006080380bf510000a080004fa9cb5480c80800a7506be848004376dac00321f92a00010081cab3000240801808002232eeb708098263ae0027448787805d80b0488002e039ef4002a02a498007a080febd0002d480a0d6f1c4000808ee02700004480065c7c28001008d4f8000e08030fd00c8fc80220891f0100010880666dc1ac001a023ac80016cf7a7c00140fd65400f6041ee801aebd6bc4002a080006b09067880c60807d09010494808408a302700003c8050080003d1a66fc800442ede400321e4f58001e976e1400120817701002138808e,
  0x9adf58001e451f8c003c080048104e78c802044d33400a808040310102d4816808002950420f4800c250a84007ecc02b0001802194000120b962c001659d750004e02aef4003e1d48d8001e645904001209230fb00002880e808a6ff10000d880023213f4000608040b7035188803c28ece00030078d400052080a1750004ec81a6080013926aa10835823bb6001d60b3e04005208009f503d77080140801c3d0157e880ac0cebb00276080e37d0017048050082b9a900037c800a06bbb00038655e40000c1f22c8002208000bf08002510826bd001a080efe1000230804808004eb0030e0803a33e604002607fea0001e080de410025dc806608caea300002880344261b0002008002f90197f08006080451100035c8046080675b0074b8805a60507c00ea0800377019590823002cc30004610a55c01400a360c001c,
  0x80abd70019d480420800cf1005688800614841c00440f1cc4000a08012fd050c1080240967c800360becd4002c61ee2c00060c0f98000c0bf2c000280800371012ed080a82e30e0005c08375530003988058080003b04b2e8801406c13000eab0f1f40042037eb8024408089db00df5083fe08719dd00006481260387080010088d8801200801867076008812608014e700270c809c05133c0066080026b080040900dea9000817d058001007a6580018080059f21e928800c2b7640002008007575e4800801e448c1c0028080577d01cb0c8062082dc0100023080180868951000080801808005bf04127080540801d4b0008c8800c04cc30004208004a901d27c804608021e50dbd80801206474c003608013eb0ca6b08044040538003406c30000660806be1007efc8540080073701785c80f0080051b2a188480020807ce50037f08016080037709264c80c6,
  0x803ab700f4c0801003fa20004807e75000780214e0003e0d6994001808019790039f480820800b8d00a0b080200803e05001450809408006ad0872b880320e9fa4008e08002e7264fa88348080023900bb0884d0087fac300003881240818053000270803208029ed008b84801c08012310017c4801208000430800053335c71003e08021950015348048081b6cb00010c80100812f8300012c802a06a71000060f0d44002455ef84003204bb38001c08003010118e080020805171004d248036080a9870079308088c607e0005602cf9c001220cb70004213f1d40004095ad4d00000c801e08006f700343880140ff7a000a2084daef0001cc817a085c03b00009885f20812db5003ffc824e080093500e2b8801e0805989013b64803a8469780042ca99a40008119a64003008000f101c354800a080565f000e108002080065300c80c800c080d76b000314804e2274b800287556280006,
  0x237780114034b90000e05b454019602ba5801ce080085900c3b481ec0349140014081b1790000bc8006c004c0001e07f48c005aada710003c771928000a0de00c002a91b270002c056908002422ea7000760801625000f84800e080538f0008d880120812c01001f04803c08004eb02ea54800a4e15d80318155628009c46383002b40805c4b00ec688018080259f01f44880b4080007fc11f30801c0839697000048803873ece8001e08000ad1b9fdc8004082296f000dec808408005c91e32c4800e048fa00024277238004203091c001207fd90002208044ab00348c8050080e24300041c800a080007f08005f3035b69005c08040a3004480823808020ab001fb0839003d35000241343b8006e09608c01a80800481080060d003b1d00ec70d44c00180c4d0c0018020aac00180ffe14001c49dcac000e,
  0x2e4460000e08015c51a48cc80289750e401f2611a9001a601b53c01a402455c003a25b0d800bc0806c910077b0802a0805d190013dc804e080044500532080303fc980004c3fb3b800907ca1d80020081b4750002a88094080010da2d260803e04c6e400280800f5900830480500805f3b000c9480661360b800521aa0fc006008002510563c4800c030d5c004422018c003008000e50319e48028081c9e70000fc808c080670301b13c82c20829daf0000d8801803ebf8053608017270065ec808a0808fc9004a3880a8080486b00056880520800b512f4f54801e0800a7f2cdaf8801e08173d50008ac801208002834e0af88006a4c46c0036048ae00048082d5c50000f0800e0801a8909b65c801208014b12e83508118080391d04bba080200800a9f3ac8a0802e080094d363fe4804a08028df00eef0801802b6c0000602f3ec009a08045d9001380801a08b1a4003a,
  0x80326b0889a0801608007c9007e6c802603a4a8008a1029a4002202f9d0007a238fb400ae089febd0000808180080010f01c28080b208012af05af3c800c0800b6504da24802a046890009c057fa800c60800335016e9c802408004d5029eec803c0ba6fc003c036cfc03120800a7b2020b0808608000a308000a7030f75000408013f901e08480b6080035b00ec90801e08020290007948084040c4c00160800e7504ab20825408016250042b880c655b88c002a080036d0055288034023f1000063378fc005a17175000ce083911f0002a480040803b590091ec80ea08058d30002b8809e4d59f400460820c11000a508026080037705a5e48006285958003608058df00041c801e08005cf662ed080a623e6bc00505118f400820803fbf0176408146081b6a100132480580800b0300213c810a1a9a10006c0810f7b000508811e0807a23000f5480ba080848b000d08801854d458000c,
  0x80121d0afc2c805c080ecc900052c81681ea8ec006aa01040009e772b6405b6081315d00025880803ec738007229f36c009c04415c000a0dc4e8000e08007ed024d1c804c080089f0269c4802a08027b300c120800808018b31545b0805408021e5001178804c0800455011130800c02f2380032080170f039f94802a0800b8d00a240804208004190a2ed4800438b974005a147900000808045610005f08064080baa3000e888032080d20d00619480120809c4d00056080220832b5d00006c80480800fbb001974806c080f047000ad48152080050b25a710808a52ff8400420800287c5d728807ed35734046e0803bad002ba0801008000430800427052441000849585000243aeb78000a080d7a1000f9c80d20232b0000e0800805001f4c802e519a68001e08002dd0bab7c80600800a6101faf4808a941868007e08009fd0070d480301d3b7400d8371f64001e039de00020,
  0x1b4fdc004e0ec3b001f2080503f00d4b4837c080092b00d3a482480800b5108f8e4801c08015f70276248012091cf8000208046d300043480420826e9d0001a08054083b3650002c8802808104cb000108802a0456840056081028f001dd88004055da00062919e4c00ee0809ab700a14081040803b53020cd8805e080005324b7e4809008013870045b4804833e7e40020538a7400340809fa300018c806208079d5000ca08052080071f00219c80920802b2704d3788064081538b000ff08134080146b003e7880640f372000200804d830235a080e8080bc6f006ff083c20804ab1001cc48028106e0c00120802683015e58812ecc81a4005e080760f019200804a08011fb16c4a48076080017f043080806201c774001001f8e4002c080acd90003ec80be08006651fa80880b61fc37c0064050dfc0072388e90002c0800d814ea9488034080f547000870800c08275c5000498800203d2ec001c,
  0x345a800080813c79002018804c0c9960007208220210011648002022b280028d88cb8000e026314002255fe18003608007cd002064801a07c50800287b88080014046bb00022080b5bb00033c806e08002950188b082c401a6f8022e18acac0034083cf3b00012c80900939f6900000c8018149814005c05dcdc00340970bc00260c663800042c7240007e023ba4000c08015c5010f5c80660806a0700216080920809a7f0023b480ea041ba8007c0801a03082170819203e0940002086532700009880f00ea338003a0e0a24000808057af00086c804c080006b080008b038665000612e1c0003c080035b0153d880660802afb00105c8026083acbd00005080d008006f147d030800c24c0480054083042d0007b0804404f0780010109ba8013805f7a8000e0800bcf02212c801215e8d800161e1df40080,
  0x35f2ac005a083baaf00014880a00801b9d007db880560800a7b9fab14800a0800eb9001608802a08168ef00015c805a080116300363080240802b6900a3c8841c08001fd00d9d0802808008c3175d40800e1c85b400a00663540038081045d0002e4802808325c000201a920000a0800137088b24800c0804d6b000684800e01e2480040080030100a998808408501c100033082520801307007944822a1af7c8003008058c1026548801e1700fc000c080089f0aae1c803c080166d0024ac8028020e8c000208248cf0003f8802208001c10a78a48014074294005208000a7015978801215a2b400064ec6d8000608003a13b9214800205d748004e08000e508b7cc805e08055070019b0842004a790005008034190014f08012083f0950000948010080cdfd0008f4806e08002230dcf30805e0882a6f00006c804a11df2003fa080034708005c900a08d0002080015b293d8880060800c9501eb9c80060803235004af080c4,
  0x8001b708001df0201810010080095909bbe0812c08004073766f8802a080a33100033c800207943000041ea518001e080b8f9001d64814c08000490800241170b2500480805449000b5c823a0700f0028c081eaf30004f88014d21b5000048d46f80020567c28001608088eb00024c802608021950be0f08012026e04000408002e701bc3c804e080050b00b0b8827847828802640718d0003c08003b30ab4b8804612d13400181caf4c000209d7d800220800c5f44a45c8042853950002a751344001e0800043b919c080b60eb72c01c208006f7074cb0812007d83000780813ab7000c20800a0adff40026060a40001209b8e4003408000e5080013901647d002a02c460001e08001cd011a8480120800377456f0080141f0fb80046081f9d90007bc8054081297d000204801e02c1480036133764003e08003ad7aaf80816c10000658ab2f880540801273002700801a,
  0x800f950fa3b08006078e64003c080232f02ac6c803c0807105000edc802408005570f1e3c80121f3bd8004208009070ca79480800d810c0078676e74002e080116f004788812c102d20003208030c70007fc80640897cfd0000e483d4082c20d0006c4826808006c50062dc808a0800d81001ae88038061e08000408001b79fd830801404c7f800120aaa8c002208014990022e0801a08001f7220574801e08009a31e6ef0800c0801a51005818801e37d954000c7d7604007e0802b4b000758800c0800025345d908016071cac004a083ce21000310806608036f704eafc80c6080028708004a90089d9000a0a28c400388891440010030ad400c0080260f0c0c0c8128054d2400d60948beb000018803892270800e8170ef8010e939b94003e0801da500662081d208000ad08003fd016c8d02d60bea70001a080abf100085c8030cb1c44006602ce7000040808acb0099d88014,
  0x8001fd02eb4c80d008071cb00092480fc0800fad00258c804e0c88200026080221b0053748096105fc8015408000e501ddc0803c0c817800d401ca20003c08048070020a880c0bfa02800dc6ba9f0001e080028d00d0bc801e08a3c2b000018807a080240500a9fc835a0800dc9014ed080be08001672d0b4c80306f61d4000808005295c75848004023ed4004492aa7c0058cddbbc023c0a240e9000014802a303e08005a0801669001abc8046080e6390058f8807a1cbddc02804ba734003c08012b50051fc8026080038fd25020802e080caed007584800c69be1400140804577008f5c8012080033505932080100800935cf5b80809c01aa18001808001b74cc8a8807e383fc4046a021fe800ea03238c017a040e800030080001708001018544e100e408025d9002ee8800c0800edb02a1c0802a03105400580800751003714804e06c42000540a58b80024,
  0x14665800840809e87000450818e2b0b74014a4e07a0009409077d300001884dc03fa4000480800b29002950801811bd800066080045d0399a4807808001d3686884803c0e5f24009a0802a6d0753188024080227f10c110805a080004903c8348050035c3c00580ad16c0042081e36d0015a88018080245f025548804808070570084a8810e0807e6b00030c80085d38540024080f60b0049f4800a080001d0800067126001001208062510155c4805a0800dfd003078800208a61c00582fb9d401f408fc2c01560800185077de0850a081b2710001e480d808001a300f4c4801c08014cb002e1480680805cbf001b5c800607bb180004080009708001c108f101002640595c0030080044904618c806408004a93da82c800c0800b110044ac80e00800e3b05be5c808a27f220001c40ff3800141aa7c000220800c8900f6e480300802cef026814806e8d44c000100816b1d000360800c03b8f8007a,
  0x6f9b4001e080f79f004dd0807a080360700595c800c05947c0078212d1c001c080010701844480143336f400a2aa2910003c0802eb1062a28801203083c003408003fd041acc807408025cd000fdc80340800125030f9c8012080007f10993880180800a570545288024031ec0000215cd1c00060396d000240801a2f001c18802e080a94300119481340801b9100133c819e0b1a287000008807e78babc0018080422902e3b480300802fcf00062c83f602197002ee2255e4000403126c000e5d3d300010080031ddb4b30806e0808ba30002ec803c080016f080028701bcd500040838c410003548030741d1400120800065045cf0800c624a08000e07546c0076088ebb300003080ce08098050007548088033984001e083224f0004c8800608005d13e574c805408000c5024654800e0800a490051f88018b6cba8003a0800529289434801208036bb003630808c09fb180070,
  0x80082188904081f8092f2bd000010801c58efa80054094470006e082f89d00089c804e0801ce100eac8814a09a7bc01180802821037ca48132065850001a082090f000674800604c13000404af37000ea080258100467480a201fe7801b82f915800dc080645d012b1080308c33d000240806b0f0080288050080276b002408805e0b0f3401ec5f0c1c00aa048b200018ac28f0000625a74c005a0806ebd00aff0806c02426800901b3c88003408001010800257054a5100680cf400001e0924e0d00001c80420801163007040803007b46000a808000950fcdf0813e082b9070000a4800608006650283a8804608238c00267b0c7000280658200012beadfc0012082fa5b000198802a0785dc006804096c00400800ce305673c81bc0800c3100528c816e0801147145860854c080ab190050e88060113028000e37748c0010,
  0x80078b00e1248042080254b029ef8800c01e5a0004408048010046488052080119b00909c800e10d618007608006490039cc83fc080550d01e8948204080025f02753482a80867f810000ac81900800b8d3b50a4800e08030ef011aa0807e0902d8500001c801e08021a1004f18807e072a7c0012080654b002498802408267110001c0800408004a30ef5c88026022b14000a0dbee8001e0ecd9c000e08017e9000d0080e4044d38001008001bb02a01880980803f5f04724880160978e4004e0818bf3000960801e0816c430006cc80c208161f90001608018084a37d000070809c1c1bd8030644303c0412081041b000438800e06a6640006019d2000160805a6700d73480060400c8000c0811e1b003750801e03618c00142f330c0070032c4c00480801ecb000954801e080b119002f40804a08005654572a48196080071f021d80807e0802ba9047b44802608ff563000038802208005ad0091a4801a,
  0x3fdcbc004801dc3400a4421c54004608996af00003080025a148c02981f418400ea08054eb00625883ea07a88c00180ffad400268b70f80028080011b01d0e8800808160f7000208801c0800d81023b80809257d01c00f6080205100c530800404f938001808280d90001c8800e699a34002802d714020a0800fa1004e18808a0867841000024800808006f100d444801209d4b0001e080103d000f2c802408029ab01213c8012080060702ade880d808004c100b58885fa0a381c001608003f100b478803e05ed2c00160800c916f10b080300800ae5001ad080080800a130ccce0800a0800d011ea80c801808001a308002ef00ff850008091994005a080246700c38880d8081641b00017880ae6d9a2c00a808013ed007a6c800a01f60800200ae40650000088030080102502a69880120392440022080089b0028e08012923cf4001e08020e7002d00805a0802e5b0006548048,
  0x80004f0cc70880080458f8000c08d2adf000020800a05e98c006e40f210004c297d080002987bb4001e07cd0800ca081cf910000cc803008001750f7fbc80e008083e7000484809c01c4bc00d6080122b004a40801e080614b0002dc807808000df05406c803208008330049f0801c056aa8001263b76c000c0825a650003e4806e01b2e000100817a8b001ec080d48013f800b4080939700997080dc097ab8009e01f60401ce049de006300800515009d4080300513e0005808000290ae510801ed4c934005c066efc000a03aed80024080044f0316208018080166d0e40f080a2b594dc002c0cd430d000004800a319b00002a08053db002454806c190cd4000e08079cf0197988010089718000e02b634002a0199b80012080cf7d0001ac80340800f170032348054083adf50000548060080292104470c80240806f9b0038f4800c,
  0x8038c50004d881620247b4002e03eb9800200937b8005a0fa4bc046895612c00dc08002c50212dc802a4154580078031578003074b1e800ae09eb1f500000c802c01aaac00100a6a34002c0b9edc001609b1900080063730004603783c00540800cb50014ac806e080595700c920801c019758000e08032cf011fd4805408055e7003794801008026d5001e84803c56646c0030019efc000208254d700009880100ccdf800aa01c53400460803325000ac880080b567800040800653018db080060802e7f009b04803c080517902a7d48006080035b014400802c080118317cab880340800053080015b428c41002a080279b00525c803008001cd08001eb0cd53d00140820fef00044c808a08005f30037d0815a08120a9001f74809208031f7080408801e08016d90126c48108080077317174c80280b2c7400e41222a404340802e3700070482da08075d90001f88018,
  0x80153d0bf7b880d002e9c804400229b80018d63d48004608025cd092ebc8008081b8c008e08000b311fe80802018cbc0003a080da0f005c7c8026080006d2334808004080474d000d388042080004f08000832468650012081be690008108032080040700d85c80160803e410003c0800cdb1b780062081192f0001548018076bbc002e0800347d34a78805a08006f70051cc82fc0802089028c0c8274080993100084c80c008029830011f4810e080065b0029288042062cdc00203a850c00127687c0003c0800dd500557880120d4eb400540a46cc003008582c006c080103900abdc80360813d2f0008f88034263eb000120801e6d007c5c804408016930014148076043b18000c027240006e03e60c000a69a5f000fe08003d100d27c80640800bb96af074803c08b0bc00680d922c001e021988009c2c11d00004080083313b018801e0800bcb0060b481e2,
  0xe779000160801cf9005f64803ed32d48001e9cb2ac00480800a970597d48058080470f00051c800c80847c001a884f0000a808043b501b97080ca080008906cc3c800e059e00000a080cb530086ac806e08090af007af0805a0810079002fec8004080010f12c5f4801e0800f2500604880980800fad008368800a031a4c00541d079c023607e7c002bc085196100007880cc0b091002e40802c590013b880420cb0fc003a6b421000420800a1f192ccc806833897400340800e1706183c80260800e09033bd880160803d7b00990c8086080346900d1508028527d60003276a4340010080071f008cdc800808002bd00e78c802a080197901bd288054405310002803948000800800295073480805808016b5001770803208005fb2e930c800c18724c0010081b145000084801a080392500940080188afc10009608000c1020fec80823a716000320803dbb0008a481da,
  0x888d770000e480680819b230001e4815a06cd20003c099cd8002c08169b10016f08054443d58024a0821a7900015c8020080028702e61c805808016eb08556c83a808182530022bc804ac514000066d09e04000408380fb0000fc8056020a80003409d9ccb0000188002080881f00da6c806008002e724bbac8004076f2c001806186c01c40800dc900247c80c00807c3100263c800c12323c0082031ff8001208002390800623008095000ca12b3c00420342d80020080025f01b848800c05cce0001008003a105eec08036082d2ed0002f4819a103ca000d0711180000c08006fb19768880a4080d5c100092080ba1c58b400a6409020004e0800a5700bb2c8536416768001e082fabb000344803c2c68e40046080041900e6e8803c0802011000720800c24301800360207e4007a0802d9d0686c880820812bad000384804e081b6dd000cd88020080036d8454b8806c,
  0x8007090074a080206b9720001808013690082108028086ef65000060803c3a120800060b50a4019e0800f5300ba60803cdb0dc8006e084cef700013c819008003c701e0cc800829efac0064080738500033c80322ff4b000300298100016080d711002d9c8006084e6910003a8801a08554db00003482f40800b3f4c1774801c080078d04fb9c800c08004450853a4804e0a73d0003e032974001c47568c00a20a1a18001408006f700401080342e0b780014080c6f100016080be976f2c00c6080037320848882f055d1f8001e0ae0bc008208049e70106c8806c080014b010c20802caa19e802560822e7300041481c408008dd002354801826c47c006a10cb90008c08004b1010858805408268cd0002f0805a0c7aad5000004801e0805d47003fa080049664f8003c44b320006c08003f50552a8800205489c0052080013302226080180800107080017f0604b10006,
  0x572320001c0800cb9060b88800c0803bd70072f0806008008538a1a10802a08c365f000024806608fdcf7000030809008008a5887910800602a87c005408bf9c50000848024080079f020a3c801803d29c000e09b198004c08002d704a6d0801a080009d080028d03e825001c0806c350002ac801e09c7080030080a985001ba8800c08018071013d0800c081686d0000a880120807a2d010bcc80020b4e30004e03f6ac00de01b7b8003a0352d4001408009ef0edf3480c40802c0f0c5514800613726800ba080485b0203dc806e0b6dc8025210ddc401aa080024133590080e40813e37001c78806608077cf00044c8030082e77100068c82160ca6600006c6b7ec00e81a20d4000c09ed10f00000c80300aaf64004878b03400125cb9f800cc0818c070000c0803608013492de42480560805e450069b8806c082fb3d0000708052080008b0459e4801e7bb2b00102085cd970001448006,
  0x95ba4001208006fb004470801e1601ac001806a854009008145ed002ab48018144774003c0800ec3027bac8026050050005e5dbd54004e684498007808588f50000a880140805f4701d900814a080013900c1b4800a0826783000cd880060d4b8c001a08001bb0b3e18801e2d776c04b00801d9908e48c819614a6900012080a3e500015c80420801229043f9880560800641009664804680b650004408010f300479880820801b3b006ce4800206806000304506800088080004facb2d0804a026fbc004003c594007a2a04280090030308003608026f501c52c801608003b33a8a50804e080018d188cf48110a8c3a400dc0c8afc0572080429d01a128806608001df01462c8018080189d003694800649df90002aa1f59c002e0801169128820802a0800df30bbfbc8012783ac800389a3c2800dc02730000060800223009b64804a,
  0x151fe800040803e23015330805a080074500a7c4803ec8c7e000280800515002f7080b00800199792f70805802eec0003c042828000c08003cb0098d080780800a6f006540804818f7b000060fcdd400de085aca1000078808c080556f00cc1080be08063eb00c2c4825a0782e004bc27adc800540ac8800034033e28000e0801e130eae74809a08018df004788803e080065b00cb0c8016080041b08cee080c013aee0000614d4bc003205c21000221e777c000e022070003c080014b05ee28804c36b94000d20800af3001f14801a0800c3105a848801c04b210000e070bdc0064278064000807d03c00cc091f0c0036080021d02d688807c080011b0960c081f408d1180102081b25300062c80223fa3b0001a28b2d4003c1287ac00460507a800129b331c0020370064002a0801529000ee08046,
  0x8e84a0000c080cf0b000cf8801cbb92f00056081627d0002a480040897b2f00006c80b0a4e45c0028080038b00ce4c803c8b6a1c00360802ff50005b8802408004c106918080fe5626b400041a553c02cc05a29c05b808068d70042d4806602e8c80006080747b003fd480180866a1f000074804e08099af00bad080e416758800225f397c0012030ba000c608214370007bc8018080021d0b76e48008b670d400521e21f000180800199054000804213fd6400380801c1909b1a480040800e1d011d248012084bd31000060805028c34000ac080273503cdc8804e68f3f4004e0c8550005a0800233106e548206025af0045a155a84009e0f1900004608c58c0026047cd8004009a57800200800043071f788076c19ac400120800371b6f7d8801408017b90527b080040866bab0000d8801808027c10339d880140800761002630803c,
  0x8032ad01cb54804a081ba250005c080480800061080055103f531009408043330004f8800608001fd0584dc803c08008c3030384800c080048b09f09c802c650f24059208005ad05d1b081f808000531afd00800e064c4c000c1a6d8c001e082fdc1000230807216b904006a0800ae70e7c4880540806c0500ee5080301ff89000260800419007774803c0818343001c3480a2cba3e80016062c7c000e080035b3d62808010022c200032080457f00047c8004a2d41c00421b4a700062115ce400660800fa7049220800a0802bf300a65c801208007c304c5788038145688002802e0c8002c0802b3f01d09080de08009430020fc831c021f0c033208003130ff7e88316146cf4000608008f936bd00801a08011a52124ec8046080011500f3c080200520000066080028703b20c804627f3780038086ae3b00020880220804d3301cc74800e0840ea300008880041062f0001212c2940026,
  0x289b0003c0801ea102d7f8801e01be7c000c08499750001bc80022680c000ae0814e090001c480040805c5100363c8002081903d0000b880062dc72401980801ddb0cf05c801608025f7062f70802a5fecd4003c0801d9f00d4dc80060800b6f0d2eb880500802a4f000908806a11dc3c01dc02cccc029e0807b77000870814434ef7800a40802e1f0983e080400895c3300006080200800fad000ee080102049000032080074b0122b4800408003730409ec818c080010d08b4ac804e5e1b20000c080018d08001c1064399006809ba519000008801008002f9080064d0055c9000c0801e890d1dc080b008002d750246080249a61780042c8df3400360833cc700008880a0080152900175881dc080564d0025d081ea08015f702f18480620803ba70006e881b09f41d801d808008a50ab738802408000b5201cc0801a0800f0b0021748006080d6e1000a0080480e25b0004608000893b4fb4816a0800ce32499d0804608001a500f5f48018,
  0xb025402ca083fb09000148801009722f700001880066a86b400020800971014ff8801c080009d078870801e08000a70b4c6c810e08000e51987c88036080637100090c8008080019100b0ec800a0802983003558805c0822c15000310807208000a304e4f4801001ef840062339968008406aca0004601a28c0018080403f001254802a080a321006db080442637680022122e14006608001b12608c88042080051b0157d480c002f37c00440800305062c3c800a0800115442cf8800c0486000060167040005c08002a527daa880520802ce900de3c80a876eb340018080017500bb14805a087fc5d000030800e1218ac009a08000fb125be0811616a4a4022e0800dab0017688108080236b00206885be064f9c00840804cfd019094804c08127df00021c803c0800199282684801e08017bf0017e8803603fec4000e080307d0034108010040410001248a17c003c08010930025d48012,
  0x319bc0002080019110db60801c020bc80074080463304acc08034080391d000e8880260c292c0060080b56900025c800a4c0938000e0870ef10000348004080071f1448f4800808699c10000dc81cc1dd9cc025a0804847004aa881d20607ec006e0471980042057e3c005408071fb00587c80100fd86c0024080818900c24c801e080033507ea68808002ea98002809c10d500001880b613d404000c0821d4900011c804e0800239010a688078081c7b7000a788030070ca800520800c898d822c80020a62800030022f6000840803b1b003dd8807e080010f16bcbc8070025f4400500801b3708f87c804e035800002259fae40030080085111c31c80e6a671b000900802b4f029a50805e0912c0f000024807a08048cd042040800a080aed1000564800c06a7f400800be67c001c08003731052c480780557640066080003d102660821e080fe2700168483cc,
  0xbd6104001e08002cf127640807c08021b301549880e40801a2100468080da068bdc0136080273700276080120801cc901214480143e1e8c00545255b4008e080477d000810813a081794b0001b480ca907ab80110080586f0014f880fc03f1d000cc0800a75056ac881740800a393b1cd0800a0bc91c002a080042706f708809c653430002a080164f2481b480080803f0d02a1648034087429f00003c806608021d703526880267de2f4003c01c0ac00b210f23000fc0434b80018080042d183c1880e408001190425a080442cc7e8001e024004003c08002ef01cbc4801e44ac28009a08007b516068c804e08000bf07d748804482c5d000280800cf722ac4080fe08085b7001654803608081df0007b88046cb3a0c001804c80c003c0807f310026c4800802740c002a08a0487000040802e02b9ec00c2080c5410048e081200514a0016608029e300078c81f8,
  0x80092b057d788034084b0430000308014ae24b8000a09b362500000c80301a3cf4005a08004cf0032a0813a1028140004080253d0007ec803c1a1ffc00740800709002a8c8028080097708fbbc800e08fed8017244025c0002082ec0900091080160838de9000444816a338a5001f808009f7005a8080220819b3d000d2c8030081191b00021c82600800305033fd48220080cad9001e84816e01bc00005c080dcdf0001b880301623b800a6cd1454000608015910a1c70806c0850485000138801a1daa3c0006080074505d86880169fd8cc006208026c903ddd8805408577250000e0801c07ac280026086a9c1000064803a0801b23002f28802408000b31024e080da0805f09002d2c825608006d305514080f80f0d9000ae1b8584001611dc7800b42453a0015e7bc034000a5c08b000060800e950026ac80261ca1b8000408010c101ec9080b60802531005d2c8024,
  0x553a04003608011d13e8278807404007000180800cc70244408016080094f025bcc8036080139d1c1c8880420804f9100342c80e014f3a4010e6f5b18002a31b35c068e01dc28001802ea580080080002f05dfe8806624913c00a80452cc002233e77800560803b5f052094801e080064d06fd60809a08044d702f064801e0800f43247a10801a2076dc000c0f6b2c003a03b79000661fd70c0026080d93900192880300d3cb8002e02106c002c13097c00280801fa5014cdc80420809883004b30802609f514003a0816619001950801808001190140408044080116f000d2880de080245f002564811408bf2ab00001480220800c61022ad083080800ab562c500840e0801ff307b7c480a00803b21001c2c80060801093243a088008209698003a6c35f400022ceb7000880396000084089dc6d000078800c080006d1391a0800c0818659001c388038,
  0x394b80022022a04002c08008c300cf5c8036043390006a0802b4b003504816e04482003f605fd6c00669d5dc800786fae78009e0699f4000608019a3019d50800a2c8b9c002406a2fc003c03bfc40026080014b0ba9b080100808fb3012ab08024080141b00c0a8802009a6e80084810e60002429bc8800960298c400e40a3a740084c8fe4c000c080025994007c81140809517008254805402774c0048331054002405576c002808aac4d00003c80303a6ddc002a083235f000078842e080392500265c81da14eeb800b2048da4006c08041f30558fc80120819b8f000678800e63e14400425f795800362d796400340801e710076748012080009508001eb04833100922ecde4004c08016f70039b4804204605000020800c31010e44804c56ee840050082a65b000394800a2c3b80001e,
  0x20c448019e080074f01113c827e64abf000164798bc001a08005b304e07080520bcdfc0024080075137a90480481ab65c004408136bd000dcc803474f07c006208016db05de60801e263d7c007e08020b1026768801e0802221006b9c80c601a66000169db8c40134086dea10001dc83a20a8f6800246f970000462c9bbc00060c5fe800140803b9f0253408024080a3870001b88028ab25980078080180700679880c2416a5c0042080c86b00041083d803dd00000404c3f8000608012bf00b73c805439804c002a080009505ae1080ae66b0c40030080531d0015b480140808ce9000c3480100800fd9021c8480660454200032ac286c00544920c4005805520c00f8080110b018d1c817e080033b01b1c8803c080021d297000801a080a05700023c807c84534c000208cc50002e0c222c000808026350604fc8066,
  0x803dc100045880360f27a400c408000431089ccc290080009508001b7044ec502920863b9500009084d608000fb04874c8034080b1b90029ac800208006a308007db0035390054099470002e080250700e0dc8008834524001008225bb000114804808023dd004d94801e16d028004402eb1000480800cfb55f3c080120800b7b5b079c80c4080021d049374800608000a303df688008d23c68000401a2b0002608000b502402c81e40802a5500480c8078d869240014082706d000304802225e480000e08f99af0000448042086eb010001a0802e080b91d000eac80181673dc0084081a53f001cd48068080353302c05c814e0562e000380804f87003f108054023fa802ee0808a1900039481547891bc01ee265ca8006c08000a335c5f080360694940010082f3990004ec800c08000e301f14c8014086b317000034800a045f90003008061570002d08030080071f00303080020826d6100008c801ca4ae7c0066,
  0x672e401d40589bc000202ba500084080008908000e92c52f900720806ceb000a9c82f8404904000e080a061001c7881a4080510d007550800a0801ca3084f3c8026b10df0002a0275d4002408004cf00b434802a0822b4d000e60800a068b14002a080249b0bc4d880260801fb5002d14800a0495480014080014b0800377046cd10028080024b01fc20c01808009590b92b080a4,
]

theorem S0 : RSFrame.seg 52065023000000 52065023997202 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410514504400154540155014155150410515514515514545145455004155145414105155005545545551005555144505555115155105145051414515544545510555144155455555154555515544555145545150555015005144505005154505555555554144555145545555014155155145555555555055544115515150054555545104555555155555154145155515555155555155155055505515155555105515141545545155555515155514504555555545545545515455545555545515155155555555555555155555555555555155555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065022991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065023000000 52065024000000 52065023997202 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410514504400154540155014155150410515514515514545145455004155145414105155005545545551005555144505555115155105145051414515544545510555144155455555154555515544555145545150555015005144505005154505555555554144555145545555014155155145555555555055544115515150054555545104555555155555154145155515555155555155155055505515155555105515141545545155555515155514504555555545545545515455545555545515155155555555555555155555555555555155555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065023 * 1000000 ≤ n → n < 52065024 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065023000000 52065022991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065023 <= b) (hhi : b < 52065024) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065023 52065024 RSData.cov b hb hlo hhi
