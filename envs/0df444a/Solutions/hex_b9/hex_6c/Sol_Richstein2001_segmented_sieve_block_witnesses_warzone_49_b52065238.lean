-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065238
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:48.612359+00:00
-- url     : https://prove2.me/submissions/7d47f027-2f93-4c3c-a41a-eab5c2111503

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065238. Every even n in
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
  0x8003d1080043f014cc5006c0801843009a5c808c080105105b6548076082c3fb000438806e0800e3b3b7e8c809a02332800500869c590001d880066e5a3c008408001f7011174803a0800577022470802025663000c609b92402a6139b580006152bf406540358240004020c640006080116f0017d08026080d2b30054bc802e062a1800240df1a0003c03769800120d56b4000c0398f40008080026b01256c803a01e6180048080049d13ebb880660805a9500027c801a0800925003638804091711800242a8370001e48fd8c00360804c7902e008801408195ef0003408006080b587001cac800c08009e300ed0480100802cad000bac804215ead8001408095ad0003b0801c0800a6f112758808a031b3c003c08003fb0800745004a4d002acae2880006128de4004a08087f7003538806c1d074000520801acf0172ec80025315f8001c0801529050d609634,
  0x8000610a93a880f00800611093ff880580802a2f0024788290080a5770024e8835a0805d310095e48058975edc00620dc300006a08041bf00048c8086080181d001760819e08a8bc00160800b15183a3880f0080386f003348801a5790f4001c0801ec7053e5c8050023ecc000a086b98003606a3a4001e080384b0596d08032080028d016244804208020510deb1880160800b6f04f2548026080cd81000d908010c56d30006e02fd4c003a0801da704e240804e08005ad00792c81520815e47000200841e080025f0163a4805003ad8c002e070ba80020080045d044728802208002cf00561c80300a337a300000c8042080759700e4608096963aec00841c25dc015c08034bb022a3480420804faf000570800608027550cb9948026a78ec8007c6a146000080b42300022080051503360c802c03236c002a080029300ece0800c0802b6f0019e8806c0802ee7020d5080944109b80042,
  0x80159101131480660a91f8008e0a0837300000c80140800b9300181c80640804e4f02dabc800608012b900375080149da28800a80801bef123238803671d8fc000605eee0002a01a66c00160810e53001e60804ea064dc001408001c908002f500a21d00a292bc2801743bbc10002e080155f0297fc80aa08000f1077240858c08007db1a2728801e08002dd0800301010c5d00020992a80042080045d1d7fc4809641bd4800220815fa300048c800c178e84001e07a220005aad340c001408015050c88e4805808003fb022644806e49fdd8000c080007108000df08f92100a87effb00010080295d008e5080201274b00012080acf700aa5c804c35aaa400860802e85014918800401c1a0001e080044f1407cc80200804ed1003de48036c8c3f80070080033d00a0c880180e0e680062083b0c500010c80341ed3740026089208f0000b0803a0c213c001e08000e93435008014,
  0x1da210001e08019cf01659c8018082df8b0001bc808608435730003c880240809127000290800606337c00584dc304011a0804d8d00dc20803826b6f0000c08063e9000428806c0800a6702ef408064174eb802a20dfbbc0028881ed40036099f63f00001880680f897804d4cfe380002e0800119080018d03603d002c01ae0c0028168f84005c080b82d002cec8036021ad8006408020c30049b080180800371549ae0804207b5f400800810a8f000fc48012ae61b800180807f630007e8804c2c1ff0001408007bb02fdc8803408003cb0db12080320801b4102bd6c80060713500016523adc00123bfb200048080016f00a05080965997b400901d106c00927e7520003a01ad8405be08013bb085cb08282a0d214008059aadc004c0e760c001a080013d00c2608034a4fa4800063dafc4003e0d54d0001e,
  0x803325040350806008001b105b710801a0f0194001208003d1065318833a08156fb000f8480020802e03034d008058080094d0503d080320f821c002208145e7000ee8808401cfe002e409209a9000038843601a4fc001a0808baf0008c8801071c658001a10025c00280d18bc00080a438c002a080813b004970806c2c7328004208015110b792c80585f448c003c0804ac300219c806002949c001a0367480028084e961000048800e080450502cb24808208712db0000d88048081e03100070880aa08087bb00062c8046080959f001608803e03ef54026a080003d08000c533b5a9003616774c001c0801c2b003e3480080b6b3400a008039fb03e184801201c7100264080201d00070883900803fd301ecd880b41439a0009808023c90008b08012080040706f79480304315ac00040b904c003c0811c7700024c80680562c4002e0810651000840800e323dac006a,
  0x2d0194002808003cb230bec804203a278001e4e2fdc00200800329080033b00770d00700801b3709138c801a873ea800343501900134080648d000b1880164a8b9c00020a251800420f067c00160800ceb00af6881227e95d401e60f6c5804d283b20c00240803a15042264807813800c00921baac8001e0803b89017744801208002cf0681b8806a09569400060824781000c1880300801bd700c4c88012080b8af0001a48080357bbc00349a590c00c68ab9a0004ad267b400640802c0f00a0448044080395b00049c80c608001b701f8d080a6080e65700015c82240886e690000d48166080029300a410815272508c002403d0ac001c7fc0bc00201e0f4c00220800c5f02a52880742029000022750804003608021fb11e35080380818d690006208042080052f00433c809c080010f7279dc803a0801a3500261080720802a4f028c14801e,
  0x8011f500ab48802008001d371eeb8809408003cb02ba1080380457000222159f6401ec01c9f4004208fa187000020801601b86400fe076348001c1ad000001208000f105c904801818825c00784d5df40080cb96bc00820800167485b08800c08dec670000608036a8d71c0072c2d0900084080024104d0b880182f7af800060819961000114801e01a2b0002c156e98008e08003fd01449c81ac08004c701099480de0802f4d000898800a62c6040066020d18001eae01d4001a09cdf470000088034080013314e83080140804f630032788022080a28b00026483440800cc700215c80040511a400420800779564ff080120941f0700000c8024032a9c0014080e9e700065c801e081d61d0003408022147edc006835c84c011e08030a906a410807a082629300010480d608097370005d0810a080078b39191c8096b39e3000dc069f78000e,
  0x8005a7037f8080320800ab500622c81ce080127101568082b2153164023a02a1e800ea027224008a0801d231c39c080340821215001368803008151e50015d88024b0ab10007a080552b00044c8004080187702e3bc80aa084571f0001a08022080ba5500033c80360800463019b3080440a62e800a8082beeb0006c8801e080079f8acfac80420829cc3000058801008009071798c8800c080042d9343e08012019cbc007210d8980122080102500c6f48196046c0801a49f9a200456080046900783c802c5002b4002808110bd00015c803608039ef00066080200800f5b000fa080220800b8d01a04c803ccf6ce4001a08003b30059b080040800ce30097f8800e08001990130ac80241905a4001e0800565002c688012965ac400100801c5502f67c805a043b90000e08004b1005dc4804808113dd00013480fa08002dd4c3350802c087934b00003882fa08000ef019d5c80a27efb2000a0087134d0001208024,
  0xf2eac00166ea5b80006292c8c002a08011800620f498400e408021b50007b482e8a726fc001c08004cf1c67f48012089c87700003080381ccca0004e080026906e3bc805805391c00120802531004350803808071950007c08010081032700366080360805b4b003ef480420447f0001808000bf06f000802408bb0730000788084080047f03abf0805a082405f000774803c4e9b7c0042080005318ff0080485a2fd00048080139d0c3420804225e7bc00ea07f66802ae0806d730022648040cf4854001a16616800360bfb32700000481209a7af40082135768001813ef7800180310c800660801af302583c80d21d48b8001202129400d40805f11005e248046080bb9d0001e080440800161179e78805a183c2c000a080038f1e4230801a0806d5d0048f480221bb8980096080597501e63c80321cd25800344032600030,
  0x800779015a38804e080abc1001b84800808003a92d9b8c805a0801b41007148808e08009593e901c8030229b24004a022748000a08d2dc002408000350a2bac804a08005031ed5c8802408077c50114408004080a4ed002b68801e08000c50ad78480300af9a4003c0805c510002f4803c03813c005c0cfa2400783a909c014e080059f41e2a8800e3b10f4062208104bd0059588060080161b012af880fc1f79d0008604990c0040176d84003c0803a1f01cd4c802007d8ac0034080408700720c805097e56c002408066b50029748004081316f0000e480020a32b00028080534b000c60801a33b65c008a08005ad01dc38803c100001d41cde0800606fe2c00460802209012d08803c08000df08002570242d1005008005990029f0801208012470068e4807008011e705199c80720c439801fa309a3c0312086c76f000050800ab4e13c000c1ea28400500263ec0168,
  0x802ce904b23480d20800335239040804e9591cc02e46724b40010080061700c93c809808005b3008ee4800408e1cd1000054812208018fd014a40800a696cb4000602f3a00008429c50000c900a88005202a1ec001a97b860009a0800c9d0ef2ec802608005272445a0801c0800067124848803c080103f32d2d08036b248bc003208001c91083e081180800e8f25a190827c0804ccd0098b882cc0dfba000820798fc01dc09572c00940f8c3400248f9f7c002404e08400840882141000144801405806400121a6c380018080013768f75880400800a6f006348801a08002ab014f9c80b40e6be400fa083c4130000a88072080050941f31c80320b849000160802ed301622480620448a0003608091db0045bc803c0395ec023a05472806be0801613019254801499397400700800d8d002454800c0800cbb140a2480021c8db800a0,
  0x3fe88001e0438fc002a0808a850054d88050080017f184c28801e0447dc005e01b0c0007208016c312720c80020ac508001e0800a1f0091648016080247900e730808008033cb001c70803074797000040804fff0003a880800805999002be8829206807c00f045faa401eccb4c24038c5810b4004208018b305d9b08018059aa000221352dc001e8270a0006e05af9400a06bc064000201994000040808c6f002b38800208000ef0301c4801609aa28003e01d4a40036223d600072080a3b70006ec801e02a380003c0d62380052080ef2700432c801294974000502840200060080005904a8a080841193d80030081779d000448805448dd50003c54f8c80012081d36500157c80040801a35000a5c809c08016eb00524480360831e470000d88014080052f00652083960803d9d0584d480e422dd8c0004,
  0x80037301026480b8b9ab4c04b601c038003808001851d41588018080009d08002690431a9001e086e6c001e509180002e024e340036111018001a0835f95000284805a04e8b000ba08048b90227a481bc08044c9007064807e080af7f005758804e0800493060f44803605cae0001c0327a800024c4e7c00820801b3700a4a080301cb9c0002008006d9010a0080583ff390001808046d30167a080121ae9bc0042073c98026c0802ba90006a0800a0265440428042bd4000a43cab8009608005a706fc54800c06a14c0006080125f115d2880840800f5b0f53d0800c08015f70011b8801408006ad094df0800602b9e40090080291100bef4801c080094f0043a48012080098f01777880320801f8500b84c807072bebc000c1f5384008a04de98002a0800a3d00519c8012130fe00006080008b09fc24807808022910898bc800c08001af0218f48012,
  0x80010f1d95c082a627717400960814a4f0013e880220a21bc0030080035bac3e24808008015cd0113bc80060bf1680120041b8801ea052a04009e2d5f780130080007f01c428805a0803a5b018e7c805a42468000060802e0100e8bc80300fed54001ec3ce28000e081a9bf000d548046083ab77000090810225e75c000e08013eb001190809608009f7095b3480584ce2340132080545f00045082be0807c1b0013748050342164004868705c0048080142f2aa50480360803cf1000ae8800c0800641002530802808188750003c080865497540024080ac9d0031c4800a043d28002c0800fa120fe0080b408000b3080040902cea900881a3bc80324b910c00030080431f000ea0803ed269ac001c08005516ba11480241947b4001a08002d7209e70800a119544007408023ad0df0fc8078c74da4004e08005d1c5a598801e24e9140024080011527d6e48018,
  0x7f49c4009640f00800381c3d68003401ac7000620801fd304dcbc81240801fe10042cc806e080007108004810364e903ac08000c1036330802c972fc8002e08000e3032604802a08000e50261488056080052700af94807c080062f080078b002b1500f2080006508003770277c1000609b6cc009401f3bc000e08002dd15f9d0800a080011904890c803e080c71b0003e08024080279d0015688048d5330800244d9b40002250e5b4009c0804ee9003f54807e4c2b280014089c2b70000208090b665000024080114533f578805a1d49d4001ed7348800940800a752b58a0804205f01c00424d908801d66795740004b80404004888f89c000c0800985bac384805c094480900002c80460806db100ffa880bc082e12700008080ca5c3034006008000a70770c4802a08b20630000a8802015ee28000a0862e09000054809ed5a748000a9c88ec01401054e4017a,
  0x74b80035c2f735800220cbacc00120661e0005c0803fad0202b880540803f37014200800c080032905f078814a576b9c02a03d369c002408007c3011854803c03317c0084c12bcc000aa3108800300800943306ac880480816ba1002aa880362b3d1c00920800443009da8804008bb8a900001882d61aae64002c080059f0cc9dc8030080267b0243dc808a5116c00058080063d29817080cc24304800d8080017500ed78810e0802405065a248084080018d00972c80500806e29001f7c827a2631900054601848004a08027b30049dc80660800595069e08801cdb3ab0003264262c00240800611006d6c8040080580f021fcc805c08001070684bc8012130078004608021f5001a4c8080080b813004c54801808016550013b48058080314500546c8044081db07000b2c808a080110b0317c080640830ebd0002e8801e1cf4c403eabba23800200c28d8000a,
  0x214100082564714002a080249b00b718806205b4ec001c0818c7f00189c80120801d870035b8805602636c015a0804fbb0007088282081823300024c807e99fee8002006713800780803d0d000848801e080002f08000e505b16d000c080179b1533dc8060080030500d54c8006045ef80078a93a18002401e55000340e75e8001a0802f8105be2c803637a428002408678e9000160802ac7054c01a40800595006b6c81ea08006ad0a40108026082ea4000a0803605006570801e50021400740c93d5900000481900800eed00431480c6080001308001bbb5b00102821c7a8400140cae74007c080071f00d4f48054080199904ef9c80b6080026b08e258802202c3dc00327395e0003c080c0d700159880188a1478002aa8644c0018054ba400469a97b8005c08147bf000910802830c96000022b426c00600815f3d00010c802408032290004fc806a,
  0x8018c700e5d480b00804f810162048054081ae0300097c8016099fc0004e080736100051c800208004bd046d208004814d58008a080d12f000204801e0231a8000cc7c0b00032632d440010210534000c05dc54004e137dd8001e080008b1e62ac8108933a5c0018080026b05202c80140804b650342bc802208066b5006c90801a083a46f00005c80060805f090002b0805e082b17b00057c80680801f39059e5480640229bc01d4080ab890035ac8348227ff40228019e3c007e6f75d8001e08017c901e7a4803e0826ac7000140800c08002d700a1f8804c1a8110003c08016cf08434880920519c40060081815100026c80120494f0001e08026c3000c3480361430d800600b2c48002a08000e901480c807208001cf0a29d0805a103dd40030080377500720480289e13cc0014993ae4004e045308004e080b4650052ac807e8040100030,
  0x8010f1009d80801808cf7c100003080240800fa71503d8803e16faec00300826e75000064805e092f763000030802c08000c7041e2880520800c8300549c800e0a2cf33000008803c7bf3a000ea07031c00ae0800dc900533080241cbec8001e08097b1003fc480b81b36e400f23f197800240800c0700a87080360801bd1007084801001e3fc02ca0802ecd01afd081aa0dafac02fa12ca980078080163d0037f8805c0800d552c64808036071ecc003c088de4001e06d8e0004c635c28001ed784f4000e4f985000900800dcd0d7e30806c6c2708001e0be244005a3073e80022080387100eae4805a105030005a7f42a4008002e3cc002e0d0680003202f3540040222c9c02d86474f40018043cac00a07be5d400320800aed01b628805808ee567000018805001ffa804020800e6b000f4c8028,
  0x65d60010e0800a7fcef9dc801e0835087000168802608007371a176c803c5b16ec005a08002bd007ff08136ab846c006e16ed180280080045509718880a21210ec0002a74580001c52e888007a083524001008001c900c144814c08064c90041b4806608f41000820801f9106d5848032080028101499880521bb25c004a444310008432e67801f22169040060080021d00b614803c4d4224025602b4a0001208040bd02f9048018080a8d700aac4807802e47c0078536dfc002c082308f00007c800c0800a8100373c80180c8ccc00421167280058080258d000af880cc080013308002a10417c101b04ecae002e40800b1bad8328802203cc540132028fb0000628986c000202e66000a807c33000308f771000cc080052f01982880120801f670245cc803c08168c002a081d8a90002188006084a1bf00004c808e,
  0x80017b1aeba880380814da300032880641206f0003e080486b00bd74801c830a0c001e08012b921618080020b3d1c003c188e7c00720efe60003619b0dc0036322b28003cb6c110006c06e758003c08000f10800281022d8101861d5b64000a08002e304f920806c995298009c58b450000808022e50b9ec081d812e3d000800800b03052ed080602ba030004808010e71115c082be488044011e4c8cd8005a08007730bc4fc8018d0e2dc000c11a0fc0078080246b00dca4806c08002dd0ef2d48056080e1ad0003c8802821dea800660822487000dd4802a663fa8007a3bb51c012a5576a000ec0806a7b007018819608086990002ac8080080e1fd00022c808408005cb0dea848022061950003642f6cc00321e61c00034b6c7d800ae4e01a4002c080006703ba14804876c6fc009008111e9002f1480ca,
  0x801763002db4804e258d800038033e9000420805b49000dac801e08327bf00005080720800029385e04806a093378009e37564c002a080fb47000a288138080fd310006e880ac08006f701f5c081b615c5dc006e12134800240801e010033708004080006705776880421c60a4008cd3396400ac08008c302f634804e0802f4d001e1880ce13615c016e0854ca10003208220080010f022f20812804a290008a02bf6400ea150e68003a472764004e0806193008718805008002ab005ff880ac0574e000260803a4b00c9ec802a0bc980006608002e715349480160805f95007428813e0800b890035648048100df4001e2e5e40000e082cb07000284807c7256f400840801dd701aa0c806c08057af00039c801a08016c31ffa78800c08390000480804ed100ba5080fc08004632f2e08806a0cb7b40608080097102bcf4801c024c6c004e08003e501e3c0800c,
  0x4369a4001a9b1e38000c08147910029908004ccb928001e0a3f14008c0800709100bac80040801e950d79ac803e083787d000050801615972c0074a9704400520837f75000078800208007550ee0c4803a081ff990005a0800c080006503c0188168bd6378007e08014cb07241482fc0801a7b061dcc81140240140216080fdeb000110803ab91aa40068100006545a0fc81d2147eb8003e094a30b00002c802e0800b29542cd08018080312d01b78080200801a6b000a40802208005ab009264807e0800655013200802c08001e701244880222296a40020080035b0046c4802e08001a5a04448803e0809b7700d574801c11c0c40008080055104363c8072193ba00028080008b94cdd0800c080060d0caf68808a652be4016408023d506c2bc810008220db00006c827c080dcb5000294813808015d7006114834e410c28005408025e10623d08008157ca0000c501208001e022f640058,
  0x13d1b000060800e3500175c807c0806629001314801a0c6a48005408002596be9d0807e08000f11adbb4802a590660003c311f3802c25ad0ec006001ddcc00565e33280004089b0590000308008080204d0014e080100a0e00002417bcf800b03fdc4800520804f8500090c804802022c005408004a9019a7c802a248ad8018808006a31695588370da82a80014080109d09089080060801f7b003a3c80a05255ac0054080019142e214802a08005fb0c355880ec03c910000c08003f503f088800608000590455b4802208006cd0305588012080006b4e8d24802c88561400420837b1f00075880280800f0d1e9df880a8080718002006ecf80028080031d32368880360800175456d2c81140ad37c02c008016a90010ac80e40803659001084c0340804627001bfc81fa080003d2c88a08234817918001c0800347978a80814608008ad02a1e4800a0800eef00cea08072,
  0x80e431001a6c80a2080075104eae880049d0410001808003cb1baa40800c08005bf679788802c080438b0147b0803c150e08005a0659e400102e0a7c000c3c618c006208016b500188880b2080cc23001c44803801febc01a206465006ea08039eb013b9c802008003c7103fdc801e080025115afc0801801f57000160802965014ba4802a19af1000980846e000060fe6b40046032f28003c080005908001854799110080181bb0001608115a900029480120802e0101458080143e6c38004c2c16c0000e9a618c001e034a6800ae091b073000044804e080129704cf908172080ba610019148234080280701716c8018080177b00f2c4806608009c7012e58800e086c65f00004c810003d374003e05473004c0019b300018080091d0031e0805008a54f3000040806c2d76e80028080009d0e1708804e080058f4df52c8014028aec0018080064901150c802a,
  0x8114df00057c812602edb8002408032f9000540801a0809d010003a48058bb58f4006c08010af008a0c80bc08018c1002f84811e07a73004140801bd900b9e88164080f367000ca0804c08006a300ead8800208067130027f48042081aa9b0001c0803402a28800f8080004323867880661068dc000408000a308000b5018ffd0026080389900056880120800bcf06b044800c08f66a700002c8006080f0d300010080780810903000a70805254cc0c008025ba6400100808e5100039c800e0843ecb00007080b4080127d0c1ee8800602edd4001808008690048f480660801f9d0cdb40808408011d1000f58801201a14400480800c8900133c80340c6414001ac0d9d8005815ab480036a3c674001e083f7970003f0805a0b95a4013e0800abd0018608242080044500b63c802e172800003c01f368017024eba800a002cb38003e38cdec02200800ab505ce1480d4080040700dd2c80e4,
  0x3af60c007e0804261000a58804c08083e90016e0801a08eeff3000014800aac38480002080098911bb64801002f55c00ea08005650067e0800201b91c0090080d3eb0008148010023fac0024080122907b8f4800e080147500375880720801345004cb480420805c330071f0809a04e8dc000e032440004e1211b4006604a7c800fc26fda00088b213d0019a075a1c00180d4ccc001c080007f08000fb149f6500081109540066503678036c046600027c0801069024cc8805a080115f06ccd48040098f0b900000c802a30d680000c08001a308003050230e900660800f5900cedc8008083ac4f000524802808018a7019674805a0802b3d0030d8802ac2871c001a182900010ec638ec0252080042d028fc08010080069d1595a0803008003f107a3408020080006b080015124b081002a033014009608103db000400802e2d996c00848bf704000c038a9c00d8,
  0x80a00d000534800202bd9000d02bb2d0002a0d4ea4001e0814ffb0003c080020813a03000994805a41ff38007608125f5002ea48030080048135022c807208041b7000b5880440800e6b4f9d90810e08000951557d485820437b0001c27a2a800181ec1c8000c08389dd0001b0801808004cd077700804a1c4d74002813146c0012082df1d000078802a0c2cac002002464c0004080321500b81480600800b5d0ab5ac8006143bb000321ba6840040080028d0e1894801208021b500c888805c05a79000540805b800b40808d79000ac0803605697400880800ceb1e79148048080075542e6f4806204f1900040080668b001a108008039b20000a080383300909c801e080030100c2108030080018508002cf07d071000657af8c00ae02fbc8019a52d84c00f4029c1c0696054900001403890800460e1abc000608028130a7c408026,
  0x56afb0001805702000ca0806c9b00317480266d77800010867de000aa026edc007626646001560810f3f001f74802c0801b47008114800403999c0032080ae6b000890803a080035f004d94800e61f9a000300808cb100a1c08084080033502d68880420800a970099ac80ee08394210001f8815608017d52460e484e6080b4dd0002a08026080032902cffc8076080065b020d78802020c818006008130e1001c5880543cac0000282e51b000960b682c00aa06df3000420806073000854806408000e3023a5480020800d3d069460803033c080002a08008c300b57c802208097c30002b8800834c50800944922d00026233bcc006a08024f701d250808008003b301c6d081c80802947085000804c01a9b80042080046901df4c8026086492b00005883cc080002b08000c505d701019201da5c00c622fe7000341c1e38007801f788003ebffef40004,
  0x801ad70010dc803608008e90027b88042081bb09000284801e08151bd000d1880040800047080016706a3510042268b54000c080078d790a7c8068084c31300020c80e40801639012a9c801008008db5cfe148098097163b00001481fe0800161245ef08198085300004008004eb2f5c8080b61dd55c004e2322680156c7690c001008059f30004ec802a080038b714318800208005db083f5c803c076fc400040623c400060800d2b001d28801a0801af301421c806408002dd2da35c800c08034af006d4480060803f0b01b8e8800e0328f400160800503b96be080500beac000040fd5a800421c8804009e0841b3d000038805802497802be08044090011c481e80809733002594806482b0cc0036290e98004e08021350095dc81aa080275500dd58817643ea940256080001d08002412916c10018136e9000508605d0007803dd800012080013d05ed24800a0800a3d4c4388803008032cb00c288802c,
  0xc1a15b00000481080824f2b000e2c802a108f20000a4aada400060801e0100b0408048019a70002a0a46f40006b49e70001408f9d1f00002880480800e750b153882740803c71000c30818e1c8d540034783d2c00080800f470017bc801e663da0005408032c90018c8818c08009230c3860820408037d5000448821c080fb170026e0803002590000101ed92000426c8574001a0802e970688588070804228000614d2ac000ec023e0001c080152926ae58805408002c508002ef00a44100300a0b6000300304800026c06ae40036080115f00680880060199f400280800fd900fe64802c8893c400e201aaf001100800409725a1082f80800e9b01dc40801808046cf003bd0850a080010f080013301173d007e08002d7080055d006901003e3e9114000a021c30008a0800083080015b25a01d00120805f630129d8803208004cf00674c802ab3e4800012032b9c003c,
  0x8308710000a4804c734d54000e2a1d08005a74e0c4005a0ad5f000780512e001aa0802e2500b86c81c210202803a8101d5800126e2fdc0006029f48001621e904003c080fd670015cc80140800623159fdc805258ac58000c14b8c00074586768001e080080500e7a4803408005b3018234807e9cc79800600db4c8002408001f71d3a30804e04146c000c0800c5f00846c800c081d12f000354803e5c5978003a0801a3f1fe8c48014093eec0010080092f00d824803c08286d5000cb48114096f83d00000c80300804d1b005d6c80bc6d4c8c043608014e7008b9883440844c0004c4a27e8000c080acf1001a7080320800f592f5eec801c11ff1c002c0f12c400941246bc0038703e040052080015d053ca0806608002bd01bc6c808a0800b1b458580803001caa000142f8f480010080018d033258804a,
  0x1c62c000801cbf40034086b1850000548018080b07b0038ac8018080654d0033b4808a080026b15b6e8824ed1626c00d007ac34003e08005d50beeb080ee080393d02c60480320811d4f0003d0800a12d71c00180803c170032ac801e878c70002a0a1756b00000c80740800c07662ac4823404c3cc001283c168001c0800251135e708144149c880014080028d08002ab01ce4100a0229c80002408019b10f7c38800c08197e1000de0801208001cf08003ad00d5fd00b408048970003fc80140857d330001048040042ef4001a080028703f68880461163f40086082a21d000da081f00981c002ee24e2bc001408001b10504c48036080863f005ef08004089f517000018801808010a51d8218802602ebbc000a0800d0300f9d8808608510430001348006080325900622081e4080808d00a21880120800d8b003684806e0800283350ee8800c033140001c0800d2d001458805a080cf9b000bdc80060800305008238800e,
  0x80089b025678814808008e100a66880321bdec4002207596000080800871146cb08028080008308000a7060c01004808000df7d481080140807b190005f8803a099f3c0030080fb2f00021c80320ca7b0002208003371a481c806c0809f6d000d44816808046450006b4853a080109153f25080124ffb6c00b008017a50463cc803608331af000340805e0800373031d7c80080805b67009254807c02033400327e87980010091cf800024e688400341e170400cc0806a2b0104ac80680615dc006408ae64014c080274d03f454805408006530096ec811e081e7930004e080fe084c3bb00007c80b808c7ae3000024806e081caf900032881f0025c0800661ca73c0014300afc01422b6bc00014078d58001c080150b0032a081e2932ce4012008009250d62a4802a100002f08000350a6239008208016eb008db480da08f84d30000508048027bc000de05a46c010e3726c8000a,
  0x71b398000216514c00940b8ee4005008003e502d9ac822e4fc8b004b0bbf3f0000a3c1fa4006c080122b013d34807e423438002c0804409003d70804c2cd3a8000e43643c00dc0c97a4000c08098bf00173480080dbd7c005404d6540058080004f0ed864802a08010f1001d7080e4020c8800360801b9d05b5848018035ea4000608007c3002040800e080259f00e2c480040222240006081d25d00009080360808df5001c8c803e080039705aaa8800413dfa000a24be1b400300800a7f020a3c810a081c8c100056881ea08007373a233c813a2b07200348c6dd3002460313e4000a081d3270000f0805408111170010988006080010108001df04bf3d002a089d42100001880120800fa101a784802026f434002a08003e5034b50800401c1b80066ce98d40014045e0c00520804f91006210805c0c6248011209c8f1900000c800e,
  0x8023a702ddd0802e09e402500000c809068931c00200800a9f00baec80060800fb500147880a00801f750007f880cc0800ffb023a9080425df444010410eeec001e08010f310a5b8801e0758b4002a0d9268003c080195b033280804e08026dd028384801604f2a801167b82fc000a0821c95000348801e08002334153d48008081069f0002b48090080a699005dbc800c0803c7100306480040a317c004806624c00a20802b6d00064881c4080065b00313080d00804dc90003f0801408192b300236886363f53740028080a24000608001b748ab0080240925f8003c7effc0001a08012793892e480123569a80042080cb6500036480640800ab50109a4800eb4a880003609062ad00001c804ca41cfc000c035304001e080010d0d86a88018080026b08002a1022b1900620bf924001008001b14654148018add9e4005605c8880010080ac450002888014043790001c,
  0x1b354002403e1b400686dbe84005abf003800100843c2b0000d8801a080031d0879ec8040080004340920c801e080c46f000a38805ab0edf4006808007370ab8a480b8087a74001a01fb20003408000530ecdd8803c08000e9b8f38080680800269052d9082ce080005904479c838a01d70000a202097c001e08001df0c918080200800f5b0b5fc080120dd1bc000c78595c006a080021d0154b08032a5ba74002a0800017080002f11f0a900361fc0540090020ee4003408001bb05652c802c080457d0115b4807e033d10005408399110001888010080051b038bf8801ec12b7c0018081a0050023c480447e487c001e080210d0a2d88801c05be00005a6e0dfc006e0d6970001e08001b1023104800c0c5b1c0088080134f22e7d4806e0805f950002b0805405fd0801d202cf0403c00802a970010ec80f0080144506c0cc80322133e00018,
  0xa1046f0000148022029808005a08059e300c984802c08135c5003c1c84560800443034930838e477b9400840800f5b03e2ec80181812b400060806745000c30800c01d74800200268d800360800d69614114808e080015d044bb080543b0d480012969ffc002608099ad00705880be08059ff01e3fc800c08001cd15513c801208024d90021c08002db9d34004808003d7008594802e0a32f00068590c000004080095505e638800e5b3054004e080013714564080f008000ad03502080640720d8000c1cc380007a17496401e41447bc06c208032cb0683c08004080101f02e5d880f60818ae10005c480029e4c880018072e080076080067f1a019c807a08029f3000b08801008087a9000348800c0800359024600801a32153c00700805a130009248032019f78004e01a50c002808007cf09b364801e08000830bc5e0803e08130cf00010480360814d71000158818a,
  0x8210dd0012f08042080079f0a3ac48014080040fcbedd4808a0802e01014990807010000138cfc10c00625605c0012c6a38000c00801bd910950081340dd3f802b808019ed01572883fc0319f000280800071430c20801a01b83c003c13c0cc00c009367c300001c812c05c78c006a08009a9b0a828803c0805aa3001350801801db2000067ee99400201e620c000a0e6280003c0800059080009d1361b900200800f25009488803401afa0001208029a7007a64807a027f080024328c00002819b09000500b99b0003a0674c400aaa34888009a0d737c03c877142403100813c2500054c800e02a628002a0ed0440018056894001c8217b400480833dbb00009c8086044ff0001608001c90800301047695000c080d95100309c80600800133080022d0b7c550038080139d07430c806c02719c00061ebcc80040080156b001fc88026,
  0x8001b101586480b0080016f02099c802e1e9e8800800800641038df8800608033a30004cc85aa080038b02db28802412edc0003808018b9002530800408012fd008da880a810b078002405aab000060287f4001a01e050007016e4b0009e2157dc004e0800355020e888010080e1ef0012d880181c8fd80038060a28004c563a60002c0803635008d38803c6b00f0007231c744002219150800fc59e3b0001a1275dc0012044d280016080cf7d0008348012080181300f288802c081bfd1000290807808008692ced008034080052900ca6880aa03fbbc00a80c170c0382080136901761083f20800cb3052814802a037558001610b6e400380801c8b000c1c8004471a1400180aa9d7b00000c802a0800355008610800208007db03595c804621870000924aa23c001891b214001297f888000a0832fa70001a48012,
  0x2c0c5c000c2d15dc04cc2bbd2c000c0805d5500abe480445b1d440060021ed4004208e7f800043b226000140801bd70047c88022080046900333c80121cde50002a080025f016e3c80b4081669f0029ac8042080364f004cb080aa08006a10ae6bc807e080c8cf0005c080be080136d00834c80440835e6f00007480880800599009dd4801814754c00080815d9300035c8034080010f02c07c802602cb78005808228c70000a880140800a852dad608370041e80005003bc6003a60800ab507ccd4801208002570168f08110080246b000e3080ac0b0d48001208016d9001944801a08195bb000260802a081c201000ba4803c0810b5b000adc8018080e1590026cc8064c9f30c003808039a703f8a48018080130701725480227a63e80048080002f0800101051e2900620803c01001f24801608000b3bce00880ae70185c000e0d780000480803d370022108016080085f003234806e08005cf29c4688262,
  0x8001fd017de0804e08011d71ebb3c80347bdcd400180c5bbc001a08024d7007fa8800a0800133921fe4801e13bf78005c1ea990004cb9f238004ac2881c005808040a90005648242027d700034080296f00688880bc1ce41000ba1dd11c000408003f500c9e48018086f1c03540540cc02a608048ef0256b0804e0800a7507344c805c945e74000c17f8dc00180808dcb00019c8036067f18002a038d5c0060080285100bdec805808033250635ac80188c6634008a0801a2f09a380800e0850cf5000134806008004a304efac819e08a957d00009880f4374e80000c08080950074b8806c080d91b006ff080381d45e0010808002692968d080180800823b4cce0801c080015b1b5d7880d46b11000232080008bbc3454818e080048b013b808010133ce0007809771000183f12c0004408002e70481e88090b1f83800460800b650046a48008,
  0x8016e507cc68802c08000490725008022080033714bdac801e08000b3022c80809008009a90053a0801a0784540064080269f007ee48072080095900a080805c3861c8000a449c1c002c480b2c001e0807a570010a0800608b184001808001250299848052080041b3c30c0818020f3400422080137b0df6b482da080076d3e4708806008002a15826788114057ae00032352d740006080341907eef08054081eb0b0000b88010080016703ee68800c0537300092081331f00079c801ec04af00072130b4c0060080215f004334800a08001a516cea8800cba59a000080803b45006b90802a0815d3700026c8034080139f00bfdc807e1c912800180a6f0802f4081065500090082900801d99031ae0840008bbfcd000060802a080006508000e94c1ea5000208003f5a7e198806c94ae30004008003ad421ef080140800301010a98801818c3c8002408003d724c230801e0205dc002808003b32c0ea48092,
  0x1c01d000f61576ec003217b4c00036031b04007e0802a6d00d2c8804e08021dd0021bc80f408229c90007d483c831f844000a1126500002080138703350c8016158700000e085b9a900010c80164015c8001e1861a4002a02fce800140806053000800802408001f308003d702b7190052080790700038481347a4b74004c09c3b401f429db5400c41ca4e40026080637d0007e881122c547c0024054bf400480801c190013ec80142ac31c007236cf10001008001e700915080120dc344005c1b9e8c00040803f7d0229ec80860800139033d4080e2080594b0086dc8062055378000657b7c40096083cf790000808270080273501286085820800a7508a3c48006083256f0000b0801e08037750035b4804c74e2fc003008001e700b4fc80120801e4d00c0a8800e08115390001fc8010080067f23913c800cd8f26400983dd4a4002e,
  0x80327b003d8480100800b6f001f74807e07d340003071d2a0001203e88c000830a3ac002480f414007e846548000a08000430735b480200f6e74003408001e702dc0c803008001f3024684802608006fb01360080282d1770000c0800f4d290b6880661f902c002403da7c008c56d48400b29b94d8005c08020c302e130800408000b523ce38804e08055850012e4808a080064705d6d8806c54a140010408027c500321881ce3def8c003a051cd800960a311c0048080005902ea7c80660800c95002d6080080800dc90117108028758dc000c00805ddd0093c08204082bcc1000138821c080043f00cc008038038cf000300266500016081d5ff00093c8074080370701d72c8064046c44002c10dfb4012a0848c4f00010880020d7ad4004e08000b307d64880120834ee3000154800a0801f4b0b3b50804e0800bdd02037c81b20801d7506de508160,
  0x417240414080013303d61480140b77040424080042704449c8026080a98500032081021ededc002a0800a39201868809a08075eb0002ac802c08009eb008dec800c022a740018080010d3517b4802e080014b08bd58805a0800761025a94800e080082100d808803a1bc1ec001ada5a60002e080c5a70002f4801e8c5b4800180e3dd8003887ff3800301ec63800b4080079f2348e08034049c38001a26ae6c00120800ddb0ac520800c214eb800361bbb040072195d8800060800c610016ac80060667600018ca4ad0012015ca90000a0392f400800bf144001e080085308d5e08018bb4c30003a6e2fd4002408018c10082a480b00802a2f006c2c800608024dd042568803c08357d9000050803c0800acf00bd3880c608025190782748174471a6c05703f37c4018c2b838c009a05ca48006c0800a570295e08002,
  0x80ceb70067b0800c080f0770013f8803c0800c7756b3e08018080aabf000c908014562e8800520819df3000b04800833b53400040800107080010d27552d001e0800059034770806602544c003008006851aaf248012080079d00a8c08002a27e940024cf9ac4008e2ddf980284080002f05e5d080e408032f300162881900800d4f0015d8804408001e7cf6020802208599b30000e480a80803fdd0004bc817c2f249c03dc158cf400120803c1f0048788038080833300149880581721e800080800f7f001fb880120800665005edc8010080b41700b5d4802408009ef553aac802a08009551616e88056025e7400280800949020f4c803e0802d1d003d90804014fc10005a080055711bd648036036ed0002a032fdc005430261c0092232a3000ac08001d3080034703292900260800515004a9c80300800d790055c480460800125080044f0275a1000e0804bbf01f3ac800cc9b86c000a5bba380072080038f06c60c8078,
  0x8093dc002015f6140118080019900e28c80620801a51003c5080dc08005d1003e58801203b2740084080078d004434817c080259d0c54f486100d31dc0006080074f303048801a080092f003934800a2348400008669d7000347525f8001808002094cb9788024080072708d51080423ab27c00620850aa90002d88022220c74001208029870a60e080200312a0003a082ca730006cc807a1000061519e98804e05206c00a80800a49004804803c080059f08005d100281d00040800a67014724801208215f3000078807208002935b452c8026bd0c98028203d3e4051c081e7af0000748034080048102580c8036ab90d80006080741500036c80a84de3bc0006080006108002390ab6c10060080040f0a3080801208002a100d10480066b8a10000c085642500007880500801b550195c8801212b9b400520800821015270805cd830f800341dd15000b008071db001810805a08029f30009ec8016,
  0x8019b100351880100806c290003788014080073725a4b0804609619b300000c808a08009ef1409d08078557280005a0f105c0050069c2c0030766204003408008bd37a6dc801a082bde7000b30803601dc0c002a0800c956097908030081b1550002b080600801b4120455081ec0800c6100da9882ac0815e210000e080640800151bfe3088072080010d1ceedc802a65aea000180cd2900092080035902fabc80160800049167ca080ce08000c50800101089d5d00fc0801f750042a483720802eb703ecc8801006cb28001e044d84000602e14000120801a17000cb48030c15e1c00a43b812c0004080afa30009cc8048080119b33381c800c11dd8c006008132eb000e1c800202b480000a289d1c007802d12c003e080f01d0016008010032b2000e00800185072760800a022d4c00081c2fdc003a08010a5001a58800610fbb4004a0818c65000478802e4811640024,
  0x835d7f000188833c08013670049a08042080037703bf2c80164ecc300012080061f12e84480960ac02000366a06ec009208010692a32b0805a1c5ac400160eee30003202deec00f00804a030003ac81307b171c04520800065080015d5a5579000c01fb10002808000c708a000803c1dea88001201a07c001408018c100b0cc80a00397ec003e0800b51003680800a201a2c003c081e76f000a4480503860ec014a0800133013940819808d4f0001e1e373c005409fbec00360800f29002fc0806410f7880006085de1500015c8006080006108002f91199a1002cb91e98003a08004cd08004e100438d00244c407c0048083f3b900003c80980ab2a4002e080a1c30005d08084050f28009608000e5080026502bc1501bc0802b27017a6c834208002a1104100803808009f7004a50803a226764003208004c19717b8802833e74802be2ca1bc00263ceae00024,
  0x80048151a4c080480a2e90032208032c9000d2c80b60801f4900110082160ae6d4017208853df000030821c080050b13c968802a0804a81000d5c800c080016f0b9e8c80387655e400160803e63012cf08050081b1b7000230800a5477340068080c3ef00020c803c73d054001c0801dc50052a4803c089337700002480840219fc002c082250500121c802822a3ac002c0c84040198081933100067c82a01ce7ac000ab09ce80012080014b08003770388ed0066080589702a25880300800757033d38808a08008ad0045e48038100d8c001209cf800046080078b7b9174810a08013ed0075a084a80800b237d3610801408004fd036d5880720c42f4000a02181000300800ddb005130802008000a31155b08022cd08cc0006baf780001a0b3f9c002808005c901467c802c080a5e900557c80580800595887acc8006125bf800020815079001324804608006179527e880481f91280098,
  0x80299b003dd481320803445004938808c0cbab003a67bb25c01b0080358f036c3c804e7f14d800200800e5d001fe880060812bed0014b4800a0806779007d28800e0bf2b400248a91ac0040080034708005d50054fd0012080c23f00018080020803109031e2c802426bb64000435d2c400261a63e00160080a05700c42080b0080468b00064080e808aa7890000908224069de800a2391a14004692bc68000208003c700c86c807208012af00281080881ccda0014408014d5008f5881bc08001910800649017461019a08026d5000a84802877151c0006bdff90006e05b744000a13986000380807d450007708022080732b00072c806e08004c1006290803608009d90177a480b2080001f080039707bc01001e080294700af8c806e084b0a10002088054bf80c00004084b38b0002b8806e0800371ab4234807e25bce000101845c0000e292c1c001e0ed038001c080008301ec908038,
  0x455d20003a080eaeb0007748024175bcc0002080033b0064a080540801d7d02c798801c08002ef005940800208012793214ac801202b528004608000b502cb2c802408001af0596f4801a048b30002e0801b6501fcd4800c080003d04281c806e08bd75d000040801008028070007e0802a0848dab0001a4803c0784ec001464501400846e0a1c0016080029501f2d8805a0803b89000cb48074083248f0002e4812c6c69ac023e09431eb00001884fa01e39400400803e050074c4803c080da3f00347480420800469054438800e0800b9b8611e4802a080c50900549880043b6b20000608002d7019284804e0800e950174d88080080051500854880520800ae7019c5c803208002cf01ed90802a23245c00b208126f700145880260705bc004e1adfd000481ab9400022522c24001a08025ab04c97880dc0812c53000a5080fc0801a510010c8801a04e9a4000c0800b51005a14817a08041930040b880d6,
  0x800295026850802a0837d7b0005c4802c07be54005e0819649000b2880a80800b8d332e088054083073d0001508014080a85f0015c883468defc4000c06b214003603e628000659e3ec006c0214a400260cce98001c673ad0008415bb9800ae3054540014029fd4000a0801e2b0a1730806e042ebc001008001c1012354801e0c3d980228070f9800500883a8004e08000a3c3885481c6060300001208ec299000024801a5291180096098534005408013f3001714801c080155f0570e480680b11dc0078080001f08006170ea855016e0800329006e00801e023fb4000a0b26b0000c11b7e80014973850003a080006108001016f9fb500b46782ac003e761ab801720800cb304620c812e0800199029e488006080a7930001cc8052080007f0da92880ba08304c051e069238015407d490002a0813e910000b4800e,
  0x8045d902a54080420a3a35900000c80aac7ca48006a0809a8b000a8c805c081c13500021481180515ac0060b6d14400a2081cd6f000168812e111d3c0196080854f00126080920829f40130080277308c13c800208e7d8012c083f9bb000140801e05035c0004081831100018c8012546d38007a080115900592c81c20848e001e60800f6b641d4c8022080045d00ac50800e0b4044006a08013ff00e9a08036080dff30007ec80361d46a80012080051b0056f4803008001f70c72b4816208004550105c0803808019450203b08066080130d023ec48096087c47d00002880fc0fe3200010080004903b9408048080892300f2d0803c0f81d8038c2d39a0007e100006d0ecac4804611c988004e080028d8ca8648066a9df10000670290c00300800b930027fc801410001af00c934804815818c000c0802335000b5c83783a21cc002a083784f000110802e080022322056c8072,
  0x80016f049aac800241f158003a080595d000294800e08000899eecb880185a104800240800e1d05e280805a08cd640024081207900017c80040800b0334545c800e08005db006820801808002bd00a03080ee0800335080062300ae2501c40802e0d012f148058128ff404f420bb1400243c6cdc0226082bc790004e0800808010871e4370804891ab0000360b1df400164956d8006e9d52ec004e2ea990000c08083ff000758800402817000080801163003640801c48bd180036080024b016fec801201d2c800600800d13002808806836c118001c080055d014370808408002c50b6538801465f30000640800577025f388182cc8c0c05a423df2400620802287020828805808002a1b57bf8802027f03800dc08008e101ab80802006bb40008e0805d4f01ce24800e0800397019fb8800c0801619003c50804615741c0002081fa0000621740c000a,
  0x828aa1000448804c0802a010009c0803c028878003c08016130c141080080800ceb0081408088c798f0002c5ac2c8002a18e63c00246259e4010c2679e400061c7da800620801bbf07f44481d811eecc01500804bad026dcc80204de74400a21d93000090093f67f000020800a0800577554f94809208017ff00119881c00808acd0045a8814c738a10018c708c5800ee081aa2f0000cc802a6351780002084dee1000074801608174010005e8801208d73ff000024801e073188002a08082bd0058bc809204b140007208118610001348072190f18003c0802d1f001300800401daa8001408307ab0000b080520807051002e44801a08075b5005ca880121535cc00101b879c010209378a500003083300802b6d0765f083ba0808f1d00278480084233bc004008024af0036fc8026080ee7b000700800615314c0018a5997c001608007eb003ac88006,
  0x800c830154b48076093d3800201e4ee8003c0352f00018080010f05288080ccb47028002a0814141000424808e97063800f817e918015408134c30001e08306080009d07f95c80f03bd32400380800b9b0053d4802a07caf0001c046a28000e07dc8c00106a3ca4008002e5ec02164d2af000b24831a4000c080025f025884804e0e1f78010408003a905f0508004084010b0002e88024074d60002c03e9a800060e3fe40012c08d68008808037ab00469880bc0360700016144b4c00380a12fdd0000148012080ef0002a08018a700286480b20248280140081a3bd00008880ea071404024416eeac03084b961c00160814bb700078080305cc1600002034bd4003a48718800321a00ec001e0f20c8000c5971300160080174100507080e4083a0030000788008,
  0x80002508000590627010126080458f003d5c82340d641c000c080083f0073148044080008908000bf09eb95005a0354c800d204b4b400ac0bfc34001e080002f08002a105ab41001208006230242f4831a08006f10033e8802a08016c30414ac802e0801541000f78800823819800240804a87010ee0805a0801bc517ed6c81b439b8a401da09d77000540800ffb0ae97880aa083f24d0004fc802a080149903764080720814731000b4480280801e0b1261bc8078084e20900027c80320b8e28001208004810aeab4808a080040700488080343c9cd801ec083145f00054080d80330900030080071f0427b08092057124005a08427810000e880420800a99002bfc80b40801f4901223c801c0807c93001f8c801e031b180098049a4800520833aed0002ac80500802a6b06be1c80123fe8a00016306594003208419d70002b0807e0f0b0c00220426f000260801867000ba4805a1fed700016080cc9b0030548008,
  0x809cc1000ca480b8031e9c0036080011909aef0802a08001150509948024bc8374007808012bf168654804408015d7003a0480f408003377b1a64801a0811ce90001c080a608000b31edefc803c08026c30f518480263517f0003a08010a5026a8480a8080144d117fe4801402534c000a08001073a4430805608302f9000a2480c408004a3019dac801808001f300f1d4803c0812d6f0009fc806203aaf000460b2cd4005608055fd0170a8803c070520007807345001188004c003b6080128f001f94801e42e558009c080933b00a2a0807802c990002208091330003b480cc08000c1165ad4800602092800ea08406bd00018c80740802fb309fbe4816c041184001a08020630514c0806008009772a5380802e08028610015cc803c024504008608023bf000860800a0810a2d0017f480421a8128005c0ae1700010087822d00009082548318d80076624ccc000838246c0046,
  0x29bd7000f808071ad01652080d290b0240094084a3d10001a480c0080dc7500033c86ce08060f50004a8802830b0280012139b0c00440800083080015d03820d0052082d81d0000a8802a9116c4000e0801369005c1880523f0da4000e39912800120800c311c612c800acf579000980800fa7001b408046217a34000808141f50013f4801c080824f0010a4807a09579800e20818e6f0016ec80aa080b417005ba08016085b10f00003c803208000b3018a10851c4f8758003ca057a0003c086ea8000a55269c00ce080283d007f7880040b4cf000d220c55c001a08061ff001618800605fec40036080002908003d70710614064080f679000558805a0807fc3000da4800e0804cf1005f18800608004ff0b389c8010081d64d00021c800c041cac008a01d3d0002a2c7e94001e080022d015a208002080041b38383c8102080003d0e42f8837608a82150000248072080403f003df8803e,
  0x8001cf0aa880800208004cd322ea48034080281f063234801e080042500c4f8803208167930000a480b4080163d04588480483a1554017805da5c008605098000e208000c1080013306dd1d00300a146c0014080079f59681c803c2017cc00480a1a49500001480220231a8001e0237cc007402ddac0004c9c2f4008a080015b25f6088104068860001002e980004a68236c006a08b2b11000018802008046a9001a188018080d73f0001e88040080003b080004916909901100800ae705ef88814e080067f0045b4813a08000bf18a47883608361580156080022d0160cc82c4039efc002e0801ebb037e18801ed0572c00060800137134760803008001b741e800802a9aece40038080028308002dd02c525001252b9c800401a88d8003008006df0ea58880680a8a780004080023300a260801e080577700222c801a0800dbd006b508126080585b000c8c804608ae8800020801b31027b8c8022,
  0x13ddd8009612a1f400e6080dca90003b080360800a2102151480240ff2ec0004cdad24002602d5c8000c0800be90076308016080368f000b94802409432c000c08009eb47c63480660394c80006080d4f900092480fc33693c02102fedc400320b88d0005a080244301ce44802a4a3d9800822b29cc00ba075cf0006808aee00124080468b008bc88416086d940012078068002e0804f4900051c801e0812b3b000810800608006650074f48014084ea400ae170f60005a08011a100208c802e080007108002571655d100620810c4b000184800c461e64000c043dbc000a1cd598001433fb20000a08343bd0006e48014112cb400b208000bf080040f02db4100180422d0009c080003b18f4988002080a74d004c94808a0802a730350c0826a0800d2d016b7c83a60800305d81e6080b408958c900004880500801139001b38800a0800e2f0012248042,
  0x8ec221000048800e1030dc007e245350001c01fb78000c08008154c0b00803c041fb8009208000a308000f106719d000a080005908001fd210ed1002a080f4850002dc8062021ef8000c080ddc500466080d80800137080028d070e1100c40411a800540800de7023040808c0587d8023e2ef88403c25191e80042080074501230480464757e8002a08006cd002cdc801266fc60004e2d561c002a080004708000530854d10018082e3a300048080140807f150171988042080917b0005b48030080c9df001de480640802dd301434c806e0277d000700838a470000f0800e9697b400b8080258d0108fc803e08026cb0006b88058080a3f1001e48807403923000ba08014710822bc813010cbfc0078080071f2b004480ae0eb350004208000fb080011906d3150204028e9c032c0801bd905a2fc8042080876b00675880060813a6b0008248088086069100003c804413981c00040800db70119dc800c2245a400ae,
  0x8bc3cb00004880e00ef188001e0801ae30297948058080094f04b8ac801e6d1190002a082cb130002ac803c117a5c0020080ef9b0009bc806c08056ad01433c8034080add5001584800e0802b1301fcd880962f5354007053567400a80801795010ecc83380801b5907e1dc80460800185080083f009ed1010a10ca540052081b2802b20801dc51356b4802610c6180040537a0800120817711000a14804e3323e80024088f099000120802408053ff000438800e02f9d4004209558800960800493003304800408011d701976480240807183001fa48048080a6bb0051fc8024080006b08000d30ca0d500fc0e0b14003208001df73bc9880120801511002cfc800c0801835223c9c80a8080bbdb0003c480180800dbd003b14814a080035b00b908869671cbdc000c080038f019fb4800408036e30051b480a82d61ec000601fcb00006080051b003f6c8092187ae0000a08033a1008b74801e082bb59000c308054,
  0x32d8600028080051758dc1080080800443039bc0801664047c00b64aed78004e13502c0012bb7ee8002aad02fc000a080007f12d800802008002dd080035b02804100641b6d0800d2080755f001a4c801e02f65800600401280044186bf0013609f7ec01c8080222500087c80320808cad00c7d08168080042d00f52080a808038b7000970801c080130717ab88804e0802209006984805a201498006017cbf8002c08098f9000a90808e081966100021c805a5314200084080650b006528801a08005030064f4802e1c58e8008c082961d0002908006091e16300001480300807beb009224803408033070012fc804e0800dbd002c40801a01b25c00460803139003000825408052ab008db8826e081573d00051c808c0388cc015608057e50007d88042a684ac02e60bd8b8001414be400006080fe1d0001848034080c6a10001a480360f0c60002cd3ae480028,
  0xb1414004401d33c0262080232f005ef88078080002512043880320802d1f01826c80660803d3f00edb881ae7ab5b401080800df30089f4800235aef80012136714000604b008009a0802a89001104800212f11000580800a9f0068a0801a0800a491cde9480900e5a440060085274009408001391c15bc80e4080489b010194826c0807b5f0007e481240883dc50000cc804e080094d40c8608068080057701ea308060031e7000340805d1300064880660bd59400d2080043f035c5880620839a87000364807e08077c5000ea8800c1126a0001e08053b900724c8030080094f00608c80243a745c0036099fb91000010802a275f24001608025cd10845080980801a7b066e2083ac78c70800541f6b60000c080640900205880325ab91400360816dc50001788058d949b8013e0800fa301caac803e03dab0002e1e779402b4081202b003494814a16a2d8000c,
  0x804d1b001f5c8026080010101de7880460800a61008b1480080941240004080263b002f7c800e01b218003c08007ed00cef0800408022310f83888026049dcc0082080002b08002572927290174080003b03e1f080fc1201f80146048c740036080023b645680805401eaa8004277975c001808007d3007994804008027c1003b6480300800b5775fc2480140de134000c08004a300737c82400c2cfc03a8027d4c000402264400721c46580008080430f001e2881180850c57000078806c02bf50005c080035f0ad6d88028743cb800a80807807003eb880060898d4001808000f128734c80920801b2300083880cc080059f0c446081d808000b50825f0801203132c003e080079f002cb0804008000471a3c108014080163d003028801c08007eb860490805a0fd80c0002019d38002e03249c00c0080047f152d9c8012080b9cb001c9880440239f00018085cc00016,
  0x805903012cd0802829fa60002009d8e000640800971003a38802c0830a19000200808e081be8f001824800e840a7802ca0adc24019c870564002a0848a8d0000488006080193104ded48054523b24001401f094000a57ee3800120802fdd001914803c53ce74000e07d200008808001f7080f70805a5c74d400502d23b4008a080016f00a04884c6a2d014000e0800c6d0563e080127c36040010081a0ff000c3c80680801273164aec80060802c230005c080fa0803c5b00f054801e0800295027cf08018080006508d420808c08000a7019558801008015d70c63d880d40802d0700208082320403a4005c115424001cb2ef3c00300800c4101a3c48036080380b0125a0807e0803925000924806c05b3d4000c08006bb1c479c8020981634000a0803e2f021ae08024cb1a68008c252f400018080bd19007870805808000a308000b3151da10018bf9d3005be,
  0x80125f089cd8803c97d240004608001c10a82dc809e08000b308000c7014e79002e02e16400d8080368b009114803e080c1090006b081180800779001ec081dc0800b1157ec18801001e828001e07ebdc001420ca14007689a4f8005608035d50303ec8052080010f01a3888014080f6530059608318080049d02179081b0080305500d4f081f2d0342c003008001a508001cd03fcdd002809359400a802582400026c653800280807a590003488066080033500bbec802a067b78001e080473900b9f480060800bdd3c2490802a0a0efc00384e874c00c40800f29003114819a0803ed700fc50802e03a6ec008c531a24005e08010af0276c0802c0802bf300d02880220800ce504c6d4801e0884e8001204842c002a0810259004950808a02ccf4001e08000c50ccf60800808006c50024d080340800095c8d22880f808008dd7fcf28804207ff3401de08003050ffe5882b40b96f00030,
  0x80015b00a2f8818605f12c004e0800ffb174220819c6b4c480108c1e018007408000350800083112ab1025036aa7002d0081a3f3001710800202b7cc005408011a10765dc805208019510727e0800e16323400066fb968000a8c8764000e08a2a3d00008880040800455038d00804a0801a031d7454807808010af0b437480c4811bb400060800d5500a248803209a1a400041270ec0002079dd80084099e02500001083d60804fcf00ed3c812c0800071612744804a0805c33004708808808026530036a8801a59caf4005a081c3910000a080ac080205f08cce88026bbdb5400a00800aed0a5dd4824c6f5cc40002080edf5000be0800c37cb8800120846c61000064800a08052a5000ff08048080065572ca80803e08080150012f48006213b08005402eb70001e08069490024c4807e08002bd00cff8801e08020b10aec04805845c21c00020fe4e8003008018350018288048,
  0x83e49700027080180800e35019020801e01ebdc004a08002f5022ff0801e0bacf40028050c64008a081098b000e10801808006110420c081aa080045d009e3480de08010510d5d5080f2087a48900004480be080037100459081aa30ef9402ac5d08ac0030080028700627c80020800f1706de4080240800469013948805807dec8002003b8a8008265b38c003e0801307168e9880a20804dd700635c80ee080025f09c348805c0850111000290806008002c50eadd080340801867000d68802601e6a4001e080114503ac008022080043f0407948248029884015401a28c00744dc17c009608402010001d0801801bec0007c4b27a800bc02ce7000a00803ba5000870809e080e25b0009d48004a3ddfc001e09ff900002bbb284007c08008c3002b44802008090950006f4801891951400c608002f9b6c828803a7a817c00200d417c002e0231d80020,
  0x48ea2400180800ddb001e54800e0801a7d002a10800c100ef8000a11fcdc0120080922f0001ec8032ca9a0000060d043c000c0801bf70059ec804e786d40001635631c003006b99400020801c8b01bfd0801e0822705000c94800c079c9c004e080acf900c4408078080384b04b9b081845b69c8003808002dd2524288004080023b080025f01a2b10006095b851000024809002352c000272d8a00082080124700e13c806e08002650094c0801808fa1470000108090073a30004603821400a43ebedc04741a920c009c0800223080056500766d004c0898d5b000024804a4b31900004087836500010881ac080006d1d08d0805810764000c00201c000360386c4000e0ca0d8002408005e7087970818a0802513000cfc800e045bc000660800e170088dc807208002d75a3a108016080120d095de480360811d310001c88078080c2a7004068801a208d0c0022,
  0x8121e100213481808f8bf403604463ec0052147468003c080100f1b396080140802c77009a88800a08002f940b8348138080614b00033c808c0801fff000a1c83c004e55400102cac9c00240800d6901bc84800ebe328800041e6870003c0800f59004668802a08001f30bf094806e034618003a080064900c0cc800c3a608c00602b6e840014080e1ad00283c800c74f7c4002408292090005e4805a023260000a08b35a300005480d402c7f4005e1481e80008a9acd800520801feb00108c80ae75da88002a0801f99027894804e08268b5000f48801808003350054a880ce10000f101f15c838e0800f0d55ee40810408002934d1a58800c08003df0316a0802801b7b0000c024708000608013bb00a404801e0801f0d016d1080060804273009834801e0800829387888800e026d5c008208010bb305fb88018080016710e018844a1d2194004e01cd580006,
  0x6e210001eb7b66c006a0800653a9014080300802a6b0028e0807827ccf0005a05f21401a002f3cc00600800f590e3e3c80720f801801440802fab015bf0806c080011b0295b880460801357000ec48014081ab330004248016100032900f4c880500802e970032d8804608006d90e89748048080268f0036e480361a3370007e0800869530acc806801eff4004203526001d406aaf800fa61bc6c007e080050b0149e88042081f83b0003b4800608003b31967e8808a16ae740020c7feac031601e348003c08000a3748380803c08004b11cc7588252033ef400c6081db7f0005e8801a0801f9102564c802a08016f9052c10802208043f900087c804e0270f0002a080010115522c802c08003a105b754801e08006d99eb5b8800a1abe0c006e08009ad004a1880720807051002ad4800602b828006a0807e7d0005ac8014374864000a15f22800c20806557000afc800c,
  0x710a00012808dfaad000010808e2b3af4028408018eb00974c801e08004bd36ad5080f60801a2d003ee4800a0827cb50000f0801e01b33c005a02b3e0005408236800080802bbd002fc8801e290a74007e080e81b00077080d208005b30ecfec80a008007b500e34c8006039780010ac12adc001299cbc80028c781f800020811cb3002d8c80280807e670004ec802c080dc6100064c827410241400d80802c5900b5bc83a238e17002040228d800ae61ee94002a0802a4f039558800e0807c81013444801808021a107740480720800e950d43a880520807d0300156c8032112280001c080074f0357d880140800b11004220803008000133b59c08018919b70003a11acb4000810000250d45e4803c08000df0b44c480700800f670f65c4801a080009d092780802a081dcad0000dc80367dc540001c190638000842416802749093f002a208196ab0002cc807e,
  0x80033504547480240425ac002c0807d7500a1bc802e691d580092080102b0230bc802408000d308001610191a500d60dce90020608172990020b481d2c8e62000020804d5100ca1c80d008007c3009414801408184a9000c0480340800af1006a2c803c653a24004e0802a0101af5881d6284774003608184310011c0819608054a90089dc8006080165519000880385aabb8002a17dca400640800f290042248048080a39f00108c801405194c00105fb6bc003e028df80184081a70500096085121babc400462ff1f0000208ae4af00008c802208001b108002c5019f3900260c08809000004800c01a7640196036c18002a08314b7000054801e34cc08000808002f5034be88094654d50016a17f084001808021850179ec801e2faeb0001208249b30000ac8060040ffc002e080151700d23080ec0801b6b002e1880520dcb0c003c080095f25050c800643221002e8,
  0x84411d00005080188cc2a00006147a6c0054022f0c001c080022d0148a480020a0e2af0000108042473c54003c08085ff000f648096080040904c298876008000b307d778801e08055510027848020080022d080023b0265fd005408024050029d4803c0800b115f031480580aaafc001a6be988002408009e300e4408012081708f00096480160800a13016fb0800608004430de4a48090080254b03dfec80385518c4005a080157f2b44e080186248b0003642d144002e080514700d6c8808a0800e5d004e3c800211e1500010080062304641080e4080f175000c1880d208019ed001b0c81740800071146f7c846a11dcf8002a0268fc003a04dd00003c080ba5f000ca88230a4e1d800e49d71e0001808136e5001510806a0cee740054080014b3be1048006a5cbb8007a08019790599fc80180800a3905f20480100801ecb02187c8020502ce400100800f5900642c807a0809300016,
  0x80553d00059c817a08001af1065f884a4080016f09dbe0806050bc60002ec0b19c00b6c6da38000cc0380000cc08032c9052fe880100fe92800146bee20001e1598b4004005d7ec000603fee800360ae594002408166c0038080d51f00053c805810502400248e5c3c00a408009851c785480e8080006b0a8e1c8012080004f14d000801e0802267059814803e0800f4d3b1b1880040802e9301f8c08036159fcc000c0805d6d00102c822e080002f08002510f6ba1056408050930021a880de0227f40032032bb80004080003b08000fb089911009208611990000648012081d9ff001168801e085f641000044800c081164001208000c5080011b01d8f1005407a368002a33ac24000408000ad01cddc809896463c001e080018d00cbc0800a08000170994bc802c08032f900c28480823e9fd0000e0805567000dcc80e810dfc4000e08058f1007c788076080028d00e5a48026,
  0x2741e00010131700009c0507a8001201a19c002008007db2bfffc80300be950d00000480340d0c8c00121ed3980090080041b1664b8805a0801ec100096c801268da800008080007f3bd7f0806408026f5052248800e0b9ad40034080727f00054c80140812c010001ac807e0488000096080199700411480580806511017634806017372400aa0800fa30048b080760803b7b04fdf480060802033000b58803c088e6df000120802407153805d008004ff0225a8815c021c000044148468001e1820ec001008010c94331c4805405a9b4001808002f93dd274800601aa4800847db770000e080683f0006348136080007f0ec5f8801401dc80000a062e5c00080800f7f0010e48016a59b700050526990008208ee0cd00002480c60800db701050080140820b3d0000f880ee080134300ce7c80143007b400300804121001ec4805ab5cdc00072,
  0x8000e96fdd2880380c92a80004027750007a0805ced015664801e080011901ec40808a08124b10020fc80880232ec006653acf00012080037308e194808c08008e11548bc802a08005fb031c4080ea02159c0100080008308000ad1cef6d00660d82a000a8080153d011c1083500206b0013c03ae18003808003130a368880040806b750006c08024080032900aa2880540d1070002c3744c800420fbbb40054248ecc02b608002ef0058e080800800025080023b0ad2a1001e07ee8c003405bca4004e0578a0003001a3400006081be5d00014480b00ae7f40018035eb40004080050b9efde48018082fdf100009c80060822c21000120805a08011691582bc800647ac60002408005570070088026c46d44002a358798005405ab30007c0729d80006080ec0b002bec833263a1f8051c0800f5b019370802a0800833005edc806a081b2950017588014,
  0xb3524000a08018c703b010804e046d04002c08654ef00013c8024b9603c002e059b3800180800a85bd2ad8800608211df0001bc80780800a6f03a01480380800a3900184c81ea08002e300e17880a8080010d09dd588018080010f00eb088026080a0f300053c80a80801367001d2c800c08005c9003b9c803c08162d100049c804e18f64000040805777000fa88012080298f00722480300800419005484801a080005906ca0081d201a8ec04580814741002c5c811e080c9cb0025b0802c08001190654b880420ba79c005e029d48001a0207bc0046080020b2b12088006053154004a0806283000268804c080413f0004e080140a81a2500000880360298540084080c57700187480126451a0004208026270012f48004080cde500023480cc080224b08cd3c81b008000a30507fc82fc0800d1300e1d480280600b400d41d7c34003608005950135408210082f0650000e0805a9bf5840076638580000c,
  0x46fe0021c080047f08004b1003709008062e238002808001cd015d38801408001af5d0a7080360a5034001c08007456a34c482be0590700026ab8d4c001e080226303b918805211244c007e0e43180020080078b008338801e0526cc007e08004930053b0808813932001d008183f5000580815a082742d0000e4802431ae5c000e0b6c480024128ae0005a0800fd300321481b01c516400c408009f7003bdc8056052a7800f432bd70016a0800125014384801c03be8c000608208e70002b880369e36c4000208006230e0a8880360805c8900e444806c6ffd840006032918000c0800017b5f900800a0d67040014080010100fc94809a1121d000f08a30f001cad5637403280805e69000dd4800808002d7009a64802215cdf8003c0800551028b00800605fde4000ec175880060034b5802f40821eab0001d08006,
  0x83f2f90005ec803a0f3660000808010733a4ab0807c080083f001cc8803008006f70261d880aa08013d900fe9c800a249c30009808004a300436080a80849987000230815c0805dd300032881a808004bd0a9c9882c433dec0004803d6500080080332f0018108052080103f02d45c82be1d355000360800abdb1ae24800e0803631004e2880103df788003ea2cd6c00660800dc9001de0803409547ef000018800e0805fa1000ebc80780800a310196fc8082080011501c608800e1a29fc000a39526800424a51f4005043983400461083d80014080051700e4a0801e08003f1632884800a08492d30001b0804ad9e8a40030130c0400ca2e780800f601a97c02ae08002390d8380807c042af801c821e0e800561635dc00280801b370065f48032030958000c06e680001e3b4ae4003c7aa754004823a73400d6054f3001f8,
  0x15750c00440801c270095bc80642146bc0072080af57000240805608000ad080044f01e4cd00781279b4001008010f3064524807208003d101f3e08072080100f00548480080800b9b047f2c80d208005b3329948806c04265002c203ac74016208002691d70a88024080006b1349a0808a0834bfd0001748060206a24012212b4f80214081ddd70014a080140a61a8000408031ed0005108024080042d015018801808001010f5ec8801a08027530081c480301f8cdc0066080460302406880180804b1f001358804c392790001e086bd4300003c80ea10530002600dd8c000300802225003520800c602fc800162d105c000e0827d6100068080180807357003bf082be0b6b9c029e08001b10087d8805608001df032b7c808a5ebc98001808007cf004b68801615495c004208002f90223f8801403f61000181744a0001c38d2e8002a6cb1e4001808006ad110eec8068,
  0x800e210021a880080abab8004608001e708005930112ed00aa033a18003002c2e800e80803ae5002b9880c808007370767c8873c0c1ad0006c0802ccb01eac88008085038d0000888064080061f0ac7a0800e0c0ca47000004807601f4280068125678001c18e310001a0804c9301de2480780800445021fbc800a1385b8001802c208002608000fb00e95c8070080048b51945c80120800a8b401f2880a4080303702669080300800d8d014930801c08000c72bebe8806e3b17e4006c01a164002208010b100c900814c0800a130025d8806c080020b08004e101a751002a1da63404ec08003d1004a54826a0806fb500647080105aa8f0002008004fd003610807c08036bb01b948802408001370197d0800808025cf003e60805208002e302349c8036054690001289e92c00240ba174006006a5e4002c080095553fca4804cc323c4002c05f09c00222f2e18000c0bb5000006,
  0x1403a800c408004a30ea600813ea6503c002008024b5001bbc801802b8ac0100022e840014024a54005a4ca79800366f0a64002835a1140012080064d2660e8801417f050001e0fcb3c008a080144d004ba0802a5a0e14003c0645f400de68f8e8002e080860f000d5c808a04d3b8001a080031d0090ac8118080c2d50025a4805408037a300087c829408002ef6fd4948036c0d788000208005f306469c800604e09800a2075614015a080031d2946c08252213bdc009c080163d0019d4800204b820002aa08544002808006b920670c8024089ad87000024800c17a714001e0965a0003e08000b30629a4808401beb4000a0800eef4195f8814628ee0c001208001bb0a2ae8802a0800035391ffc804802da6c002a57746000120804f85016f4c8042905348002840e3a8000c0800151080017500cd51000c,
  0x800c5f00269c800c23bdec001608021b3000f30826c6eda88023a3f33a403c6bf03c80084041b90001e08003a901b724801e08009890e8d788064224430002a08727990001748024080783500048c801e344598000e882e14006c0803ad500be648012278840002a0800137221adc8030080121f000fac80280b283c0084086ded100003c80143adedc0012024988006671cfb400402a7644000608132af003570801e85014c00c6100003508000b50a2df9000e080b76d002dd482740198fc00660801e3d1a233881200802e19074ce8803c080023b4743c080fc0821f190000a880a8080016102c80881800801db316d65883026b701c00300706cc003a08004e15407e0805a080062b021624800c0943a3b00000c802602915800360819a890004548022080d32b0002e8802c4dc1800006086ec4700019c80660494f8002a080188500c1cc804e08009250129088018,
  0x807993000c4881100d2848002a0801a2f01b6748016034668000e027c3400182ccd94001001ff740182080038b012f888012096f94000a04d1900030ab08100008035ce0000c080017b00c1e880760800d21061a04800e0800eef437000801e154de4001c022a4c0120095149900000c8002080080f14cb48802a2ffe6c00d82ae7740040084e9400b48adbb401a606a03003ac080068500a6c88096432c3c008a080017502110880e4080033b8eb570801208003a100480c805c0800191033a7c801e0811b0d000118801e0802d1f002c9c806639a6d0003c024508004208000df080010f548a4d0078080049370ab64801e5aeb48000c080327508fb1080220815805000114808c080078b538754809a080ecf3004140802abd1b5400de070290001e0802ea300081c80440cebe400220805e2b0013688008acee98000608056d50008e4803c,
  0x800985001e2080167ed3440030080146b0010d480aa02bcc000ac03bbc80048080070992de28801e0816b950000fc8080092496100001480360803f79002a70801001bf30002a080141b00e88c806cd9128c0002080008bb2da20801ccf37f8008cc6f7f0005a083b1d10005b4800c675134001e08007c92d0248805a0802a9d00101c802403e5540336078aa0030c0b9ed800160f086400300803c17000924804808012c1041e44803e080201102ecf0806a083aadb0001a4811c0805c7700e464811e1b6d68003c18000055b6350802a02cc4c0014023354002e81ad2800422be8040014081d4f10003948076309b4000b4089a15d000018800273f3dc0042356e7000345b2768003218861400166c9138002c080187f002680800608092a1002494817228bff0010811dd8002fc08051070009e8829e99ec1c00ba,
  0x787fc8006e0800259009194802a14aed8003640af54003a180d98005a080179b00da7c80140820d1100136c801008003130650ac802a2f1a98001208011a70225fc80b40800f29001ecc800c08b8e4018608497e300025880440802db3002c00800a0393fc001a0800851225578810218b1ac002408005cf7cc8dc80dc0803b7100858c80ea03f42003322927b4032e03de60001a0800ceb003994801808071c3000b148030080050900343480104d577c000608099af002eb0802411cad80012d5558c006602fc88003e1df8cc00660826581000ad080d89e8400015cab2ca800229887c4001204cfe0001e080024100b3c480da02d0100046080089f06a854803808026c3016894800a1c9b60004e08d654004e080031311d8e8802c04949000f40801505018c4885fc520030000c0804dd700bb188052080163302a984804a,
  0x80246700c8f48018281afc000e0806a2b0004b880280801da5016ab8800c080063d1d5440801e0a1c51100000c805a021690003c080139d000dc8805408006d3024d50800c0dbb28006e08052db0077ec802a3a0a18029a0fe51c00460800a9f2c99288308035888023e03e6c400ae08a60910000c0800c080011b1c9db8806c0805beb005bb0801408833f3000088802e0a55e3500000c802008060cd01426c80ac0f1b9c003e08277c30007488028080245f0010f880621145e4003a0800d0f0211b0802a0562bc009608006a32aa59080080800281005aa080a8081665500305080667415bc000a08001b120ba70803e080068300787c804608054c500046880260807f5b0009c481ea0f1338000e056ecc00c608192130006208030080002908002b30ec541007008004251cb1e08200080064743c12081aa08016250d0c3c831608003471dbe608072280b9c00442a954400106ba054000208653f5000050801c,
  0x8002a11d1744827e2837f800521839cc00200801f750104a4803439a58400380801c330011bc8004080109d003abc803c0c9474004404e134000c3140a4001c08026051089cc807eb86c9800b674c3a4000a5eee5800320800b2d038b6c80300b1a640090087ed3f00001c804c080b82b009ffc807408052c700066480060807a1b000a78836008004d5021e98804c08012af09df8086c0b13600002008039910008c0800a3800005399d5c800e1d6b70000a02bd94003005ff1c0008205184001808018b901b6a48040040dac00240adc4c00060c93d8001208056b100039c801405e0cc0018080012541d274801608005516d3320805a23f13c00120837ab70000d880380334e8000c080259d006e00803408030b9001458800c111d80000808111ad00487080b20806fd300279c80020825abf0000e88006080d06900087480a002f46c0024,
  0x3745a4002a9275a000121ecb64008c29d02c0016080017502071882ba05d79404c60374e800420800293080043f01377d0032114b30000c0800ec301776880060bc7d17000004801804f0f4005a0289b8000c0817a8f0002f0803c08001150150388004063270000e0823765000f4c80c42e716c001406dafc001608002b3048a08805a0967bc000227e000005209717c00f608003050800595004fb1005c2b6cd8000c078a6000121bfd7c00061f4590000a080443b00275480020801c8d00098880160802fab0013bc800c4176e4002c080570100d3c480820801b9d0070c880aa0801b47000d9c807e41d9b8001c06f69000600283500054a9c3980038043768001007f248007864ce7800e63c4364001c38fcdc01320812ac1000c6083debe2ccc00020800abd0015e08030080011508001250a6b4101f6,
  0x8074fb000a48800602fd2c00040800d0f00a02c803208440000060863c7d0000a480460812e390020e880140801237000f40801808000a7404090801e0927d9500001c800608008ad8f1bd880180800185009e08809405b9500018080214900324080080807a110012d081a2031b3c00f0129abc05ac08002e700504c81b6057288004a08e3cc5000074803608000e9097ca8806408051a100d3808050081c5bf0000e0800608065b900e8fc805408a5b40006a90d60001e0803f0b0303dc80060800e590124a8800434c23000260814f39000a7c8016726678000e3c06dc00183909c4000ac944b8000c48f7e0000608003f500459c8054adf67c008008005d1db1234801e0800ad90021b08060092a277000010801e08002510142c48060080709101e11c80d8080017b102aac8018080376104cc64802e08e1f1d00007880e001eef80024080003d89ae9080900959a67000010801e080ae4d007b1c80d0,
  0xbefed8002a080df330070a48050159f34002a08017b90373608040287be00042080080f029ea48044088facd0000c4806050f20400060803f3b0004e880d20d29d401f807715c058e0838a9b0001b8805209bade700000c80260808a410089f8807802078800ee143a24004a0800a8501b848804808191b9000568800a2024c4001e08002dd00f4f88030080561500ca688002080032b1036cc801e02bb58005e081a0cb001e24803808151db0017b4800a080e44900058880380801613001bf8805808048070041b880188db2f8002a268b3c000e0820429000998803443242000180801bd1000cf080300800397122c1080a208268ed000cb484c2067c08036c0800acf57a11080201c0ed0005a08005d50075bc8082080007f08002a504fe4900140805bfd0109f0810808006df080074f003741006408006a301c8488024afff5000140f2198001e0800a9301fd248004080610f0011f480140802c0900131c8012,
  0x800b1b0148d481680808777011f1c803008000a303ef4c802a03af20002ad1b2fc00063e574000980d83b001ba0800a671e11ac82be09cde0007e08129c7001a04801208000c708004e1014401001e70d01c001a68297000120803707004504802e05d510005a023994000e0b354000663a97cc000a01cfe0000e0802cb700824c804262be4000060d6b8c008a0965e0002e08012d112b79c80d8d45c740030080033701a1fc809808006532f4dc4801208027a7006f20810e0cf02c00722a5d20013e088e64000c02a40c00640800d8b0090fc8078081c2650011f481b829df9403b208001fd8a0240815608017cb002724804801ab2c003202e8e00016080368b00195c8006080097100c91880327fb5840046066198003e08124bd00397c8058b02df400a208006496497888006081387f003dd480021165480028,
  0x4bd040034080058f004e84803e08036ad008920801008001c902f640805408022f700820880b0080a993000d5880340801357134610800207d29c0010058dc4001a08069e3004dd880042491b0000e3d033400be05abe8003c16e5a000e4080300104111880483a6728014a0ec99400300804ce100030c8014326144005208fae7700004880141fdae0006a08000651a2af480240807d770032c4809608005170043988116033b9c00ac0804d6500071481d0091956f00004c82460bf2e803ba826bec002e0922980068067c480022023c6400380803c01039644800a080028d0348c080440804f9101a408800a1910ac006e08011d7005c38800608001190a608480641156a400320800ab50e11d0807c0800097018e288026080560b01093c807c0800833216fe4800608266770007f880303e680800242291a0001e080019104f0148036a03668002a,
  0x8001b757c750801a0b96a4001208509f30000e8800a08126a7001974802017ba9c0090ae64f4001840b56c000ca7614c0072080044f080061f006a59002486ffb00070088032d00003081ce08003350ebf5c83e40881a4f00012c800e0957b00006432c2c001836f96400180800e9b4b554c8010288d1400080226e4003418cd4400500803929020e4c81a2080069d013d8880a2080477d030744801a08060bb000550804807552000480806ebf001670804242f8740034086dee50000248002c6c9200018080146b373d308016080222508594480260848761000188804208006d30264dc809a080047f03d740800e084d3b700007c801e3fc6e800240234e0000c0803eff01ec5880405427a8009e0805d95028cf480b40826dcb00021481cc4382f4038c0800e090109b4801208028750e52b081d8080010706fea0803c13f4e8003608003a908eefc806e13372000ae,
  0x3481c0012080026b008930801e218f2c001604420800489046f80008118df800424c211c00280d8f9c001a080d387001a0080941c6c9800420801d7118b1b480660d79880162080aa3b000c24810e03b1180140a46498022c0802e1f067a7082f60802f570389bc800c69f604004e20b6d0000404c87800480833b800060800ed1118974801e11fdf00054121608001a08000e503febc801ebfc7c8002a0805957001a4480340818e2100117c806e0805297000b6080041af98800d40237d001860804e0b0024f4801808019a900119c83d00818c0700021c816803f3cc0012080183701d52080380801633015f708010080114539dd7080080800e3b35678080469446f4004a2dec6000a00801c09053fa082ee080321500114c810e88be58000c2ee5d0005a04bc24001e828720000810000136bf9b08070,
  0x6df6d8000c08001990e6780800a0804b650041dc800e06f0500130080033b82b570812e0802bf300afb4801208157a5001ff080fc080027702ed3880220802aeb00156c80180510b400720efca0001e082f89300033c800c080f56b0001bc804e0800be9005970806e08068b100252482ee70a42804bc08005e71b500080a801b4100010080082917775080060802da904e8ac800608001cd37a6b8803621144c007e0800191018150803001edb000203e3a500028081641b001fe080180801c8113e330800e0859dd90000c4803608026dd0101d880300800d1f0c0d28800a86103c0066080360706c348807e08002dd0bec2c80ce08002cf006dd0805414b02800e204d934001a05cd50014e020cdc012c092fd430000248036080232701e570803208003a100976c805a080024106ae8883ca08251a10002348032030c80000c0854d790001b88036080d2790007cc806a08000478a8298807808000950413e88002,
  0x80028d6334e080e612d2d4012035678c002e0800a7f03aab880180800059668808800e08000fb1ae0ac801208ba6e3000028800a08353510004ec8012080016701d37080ae03fc6c003e13d518009a0804ccd0011c4802c08001bb03a9dc80ee080d43b000c30800c08d0ea9000048859c0a2b0000420807e79004e7c8004080ba79000204803209e090002a7905f40028094d7c008c080095f1f511c806c261974011e08308b10009c081323e20ec007a23c728002408017631908e08004080011588b6d880020412dc002403f82c002208046c70089e8802c042e90000a0357e4004808002514a09348068065f14001e080035535b90080180f7810005408001f308005d1012ff900a808b0a610000288040080002b080028706e449009c0800bfb0493e08110071f00007e20a8ec04d8080a1b7001d94802a08006f723dc0080d43537f8000c08094c30034c0803a08005270c5d6c801a,
  0x8075a1002ebc8048080206300915c80c608008333ccc00803208008410349b4804c175be4000201f9000040080014b027a808074272068003c0b7520000a03cd5c00020654080016083aa830001bc8008080d2470001848030080094313e23c814a081a02300098880660b4cac00e408003cb0327bc813801997c006a080076d0ba0008006d83594005a099b40002c08079cf00128880d808118130007d88114078730000408456e300004881d45ebba001100800cb30e4c4080a81258f0013c0801fb5041ef8803208000830672ec800c0b4e24006408000bf024b1c802a7de0e0001e6fb87400620800641024d6080340800a9f5fc868803208013ed05c6cc842408002b30359ac804279672800600813f550005e8801208006830a3bfc8038b6a524005e084bce50000a880260800329004cf4801818721400f608004cd038770806408119e7002b98800808004d5750ef880ac,
  0x81133b00013880443a9150000a10000176940bc801408001850656d4801e0298e800280805315028cc880300f34080012080002ba4c6c480fc11c22c01c2080085d151d28806e03488c000c1f53a4000659e648005a2dd7fc0066021908008e11a3240188080235901159c8040045d1401820801dd70045b88040042348000e019d3c003011aa94005a0801f9701c40880b2095d3c00145f136400ac0800119080023900e9350072080085344bd40814a082e4ad000084800e0e42300372083247f0007e4801c5a01bc002c081f2af000fa480880201cc001808004a900ce4c80260800305007f30803c0805ced00435880400800107017418800606d524005c0800a1f1ca8fc8042080587300ea50800429b9c8000c0800b8d0430b0801a08006c5014e4c804808081bb00958c803c03899c01b001b484027a080059f076c2082e8080026b021ab0805a,
  0x80621d027fe0821c08023c50036b8804c0800653004b90800808001070800815014601006a6e01fc00b40982a4002c08000ef00f5fc803002a314005e080004f08000650342f1002608ae0c004e08022b70020088058137328004807c99800a2080006109d9ec80240a6df40036838b90001e084f21700005480420827c830001b080f208021b50033f482520841291000248806a0800a2100fe4c80ea4df040026a38736c00f6023e8000420806a870039cc8248169fe4008e080007108006a3030cf1002c08092cb000628809601d03c000608606b30001408054023a5800180801337222268800c084031900005080220800eef00315c8036ac5960002a0807057000474801e0800139392970806c080015b00b32880a461fa90010002163000980804c93005140805a0800a9700535c806c0801d89003e3c803c4f74ac006a080013d08001cf03ded9003208182b7001304810008046790015cc84c403be840022,
  0x85028d000048805a0800c1102acb4801e0820ab3000138804e0804831010cbc8026080014b08003a101900101a8087cf570001508302080215f01b59c809a08008ef00de78846e091df4001208004cf0263b8800e0bc144d00000480400ca0ec0006080cab5001230800608002a108003b9007ddd00180598a400240800685083c34811c0803023004fe4801e0817cb70000e8802430bfb0000a0860f0100003c80260cf950005a87b92c00040807a930004bc8008080010f080034704ca2d000a0807ef7000c3080500864867000050801c08001f30123d880ec15cda000dc080044f074e0880625604c401840801505000bf480500802983004d6c80040969c2d00000c80300dfe9c00b6080580d000308812c01f55002100641b000c40802c3500202880420a1cc400120800025080004955a401002a080078d15063c802c669e44003409f114000c250c140002045530002e0805fe701269c801208009590088b0806ebbbe3c014a,
  0x8150a7000d50800e081dfed00029c800c0801b4114fec4804e080136935d760802a02335c0028080491f000474803c080025108007eb007f45000c09b9abb00000c803008759d900012c8012087e2800064c40ac006e0802467019580804e0826add0006dc813816b76c006c1c2d7c0024080fbf30002ec80408e1b8c000204bc10006a081eee30006548008083633b00010c800601a420001034fbc0000c04fab80030052b4800260264ec006a0895f93000048802407d820002a080008b08004630197dd010227391800fc0802ff9003f3084340801b31000b0881360f134401583575fc000c0918f400100800851166944800202bc30000a92add4001208000d302c62880aa080c857000424800a08001f708004930089d100022494fc0048080109d02d9f4800a0800277009648808c080612d002c3080b4080007f344c08801008000a704ada88062082625100016c80660800175011a088040,
  0xa326c00060800c6d08910080300810519000120807808087f7000f9082e4664b2800162d455400180803259000c24801a231638001c9cd9e0000c0801b4f005ad8803208011f5003c3480720209c000520374c40030080075706687c80200462bc0052271a58001a08340bd00011c804c080470f002f04800808d06bd00002c801e0800f950025c08024164ca8003408196990000f08188080103d0b9900802408000c12608e8851a0846205000054816208125d10000c08182080023900a90c803608023f904093080226f95c4007a372e08002408000df019ff0802a1aa22c0028080625f007c2c800808044a10459ac801229d598002a04748c0058020d0c002a08001756442e0806638accc00420230100042080009715842480080485d4008e0800c0b00f2a0801284c99c004408000ad08001076e29cd0102087e3070000d08190041df001b808003732b1d208538,
  0x8020b1002e18801208016af0cb15c805e0800bdd0049f880bc08057c5028a0080526a6b24006e08004e10504808010135de000b0080e6f3000100804612f4ec00782383bc006e08001e7009de8802808f838003008002ab01528880209ddcd801200a37d800be0805da9029cc4803291c748003012d7980166278ed4008c08095810056d480d601c30800da093a04100001485040800aed00eec4800464b3e40084080570b002a6c803c3bd9cc002004e98c0024080aec500664c8010bdc534001212be08008ac9b97c00361e02b80062080042d003d9480b20800599144c9080200800d03001ff0803a080e9a1000ce4801205d0d8008407323000080817177002200804212fb540072081fe470004a88150084065100041880600800295022b2880040800241006ab0803c080e09f000288801e080d3fd000324808c229d44041801a0dc0114,
  0x803fe900135080080800d8b007e4080220b3f9400783d052400ba08000e34000388456021bc40002366f98002a84fdac005e57da880002557e7c003c0800dfd003674801608000a3058b30810e081776100180c81ca080096b00730080fc080724300b58880820a2897300000c806001cbb40002303f40000a86cbbc00fc3fa8840002080ae6700229080300f60100016080016f08003d10297cd00d20800043080020b4941010026080303b00335c8214a94c7c01ca0803e3305b4a8804e080160700350c813e08016d30205a080420ae884002208001e757f2e8800c08002516aef0080121d66dc001a04fca8003a07ab2c00e401fc5c01260801169003d2081dc0803f0b004ee880280895f800087421980268080032b01a8c882341fb3300054080264b001ed880260807aa1001edc80b208003a90a1418801a08002410e237c80b408025010025b4801208050c90239c88030,
  0x801f1b016218800c08167ad00018080921106fc0046657390001e0800083132cfc804e08013430114d88054080011b104850803e084570d00019480460803ab702e578823a08853bb00005480e043ec1c002a16ef4001ce0800199080030501d40501b008e7de500003480360cfea801e6081259f00025c80824e9d6800240801ab90021c080080a6e2a7000010802e062454002608050fb000b38804c0801cb503747080b6127b2c000a0800b0348fb708012085c3fb00006c80020a51b8001c080551b0090f0805421ca38001a080154100353c802208070f9008a9080fc3a70e8009208034a50258dc803c0803b2300134c824406d164006605e0f8001e081c1bd00008481a001e904004811ddac012a08027770685f88020370d48001c080206302efb08356511264005808173c9002c4c80bc08012bf009bfc800666c550008208000d3289fa4806e08015910957d0806c0856c0f0000688064,
  0x62718001e16c284000c080444500a08c80d208000e30214808228080062b01c710816820000073fd260807e62556c007a08000650800089121331001c08011a700c79880869ad434008406878c000408055a9005cdc800c080317f0007bc803e0f5a88006c07bbb00018080017fad968080820800a81102d44801408033d30005bc804208001390587f081b037b0d00268080003506cc60801a13bf94000408003fb035364800e08049b5000338802e0805a1100c27c800608089cf00072080060800bdd9a491c805402a6b4001e021150001a083aabf00053c801e02d280000408003b920c6e8801404f810003677ffd400ae11489801ea07b5c403140800af179cf0c82b608006bb211da081320800fa710c0d480a208002410c33a880205405080006019ec400180856fa5000044800a03dfc8003c0903f00008088e93d000020803c0808c81001df8800c095f68b000010801c,
  0x800047080011529cb9d40841206d4029e08000bf062dc0806e0746d400d00805897017e4480180800251bcbb8480060806b950027d88186080243d000ec480e677d8f0013008d7309000030808c01a8a801f2080c1db0002fc804c03da4c0002117308001e08024f700152c801899a5ec0072030ad8001608b39030000b4808408000ef54a53c800c04404c02ba5d6368000a080107b00789c814a0800cf12d42008032076894003c01a08c00a6206e380002080281f09f9348070157cec007a03820000b80802f290a185080de2d317402ba021fa0000a14eb6c0050080030102b6b4800c064ba4003401de440104080033d00799c804e0802a13020738801c1cfb3000ec92a278010ec0a70c00d861d44c00460800f0b0c22e080148b3dc8003c080332b00c58080044f705800ce09876b100001480281dce8c008a,
  0x807f1900411880d8080070908007e1002909001e090d3c013218000057e0b7880300803b710004e8801808008e91200b880fc0c57e0009408002336aee2880c6096e4c0036080d28b00054081440806997006eb8807408016f70297108342489334000608029a70b83c080f6266614002808022090133bc808637cf78002ebb49dc00620803d79004378805e0800665002394800801b4f4001c080052906e8ec804208004cd00ff90804a080059f0033bc8010bb04ac006205d8a8001602a4bc002c080109d0014ec81900ba9e401e2034d50018020a410041801a340001e080406d0011dc8014080089f14d694803003145c002a0aea983000008808e08a004f00006c80780800e7d005de4804a080686300068880105f55d80036080684b00302480ec443e24000675780800220800f17036a8c805608001670983c8801c06771000840803ea102e6f880180804a7d0078a8801a,
  0x8213f1000280812c2bea580082080a74d003bc4803c08406c006895f71c004e08023e30093408048080078b026e70814a0391540046080050b8b3dd0803c0800065080008b0cf6790026a4206c001c0bf0f400300805fe3000b948024055194001206c8e800240800503063780805a91e7bc008408045ef000f3c8072080b8070003608018080061f01d730801850a4800092080031d026834800a29a0a80014080092f0045e0808808005ab01dc70801e080089f01b4448300080079f00231c801a0809b93005ba0801652478400f26144d00016080e1e5000174801408163f10007048042080074b008188800c032c6000761ee7540018080beb50014f4800805d07c0046020b08003c5e1e500042c011dc011404a55c0332087da0004e0813b3d0001f4800a0800065080037310aa9100080802eb7063b20802a0800853042e3c8028c9d5240036a99650002c,
  0x752cc00420801f1b0007308012080a0e50007c480180800d8111f62c801008000c102652c8006634410004401eff80058060e28008a0801df901418480a408dd6c002822ce54001a08020fb00b87880a23c56a4019c5914bc02dc402aec002c01bff4002a08013690dd518809a037b2400d207ffe0000801a570001e0254bc001e080201d009728801c0800af141fbe0805a08000a30681b4804e080c7750001508144080afd50020b880500800f530c2ab880583685f8012001fed8002a0800137020634808608277d900021880600802263045c688036043a0c0036082069b0001008048080217d023f50801c5b7b98006e0817cb3001f948028062484000e089431f000110805a132b5c001009c21c00de080312d00096080780803c6b05a0f08014080baaf0002f8809008001cf02ed98805a080990d0025cc801008027b300120c80aa0800281b7700083c0,
  0x1c804000c05d3c400de080094f0070f080ba01b31400640801a2d0b700c8054c002ac00c65325c0002a0dc764000e081ebbf0017908052d1fa9c00a835fb44043808046c902d27c830670ea2000f00f5e8000021362040018080061701a2e4801803e1c40066080013d00e110801008005d12627d08002083d09d0003648010083d7f500006c803817c51c00180bd7dc00ae0800373006af0803005e1f000163e9664003806538c001801be5c00300802b9900e5c4800c3d4ddc00f002e3ac00060f36800004941658000c080032b5efb60802602fd1c006c0800b296f84d4812604c6f0002807bae004be2dd25c0060712e2c029a105b3000360246ec003047b66c0034b7554400900dacf4001848480c0042080059f00f3a8800c08002e324d650800e,
  0x83bc3300009c8014c47474011aba6ab8003a080f0e90005f4804408000e901d90c802a356888002a0802cb301f2a48018080b6b3007b8c80245fe924004608000c50260d080a8080cd51000720816e0e9454039202d86000340301680060081ac3300016880fc08001c9008280805008002d7005f608064082f98002018cf9800300821c61000088801e4eb6ec008808003b9080051700c445009258d918006c056110010c080036d004b788026083427700007480460800373a60bc080320800fd10017cc800c42dc7c003c2967c4007c05b16400d807d424009e1df0c800ca02fcc406560800b7b013c58806443cda0007a18c46c002808000f10800137015f6d004a0811baf00021880400252a8000208025310008a48010c13b6c000c0222fc000c0cede400c80f7c0c00100804091006054802c080480100637c80cc0807eeb0024348048,
  0x7f21800ae080026500ce4c82be0800eb11a8830825a0632b400340804e3d007af4809c02c6dc017c0a4074005e05e42800b00ff1b8005e08017d5196a64817c08263b90002ec801808011a700614c80ae72ca2800241e2de000040814369000198801e0800a210e09dc800c6f63cc009e06eb48004605c2d4000853e684000a1000035b8cab8803e08052c30004dc8042080064d005d8880460ab574900000c8002080006108001cf30441900b4923f6000a8036530004c167388008620509c004c080685900de548510080125308c24480f0080141b010824802608005930092788066053d7c0030088fb6100004c8004d6cefc003804d2cc005a080582b0029f08040080007108002e706237101340800779157ef8805a080016700a5dc80047f152c001a0951c8005a724e1c017a6b94b000105eac10001203e24400120a88b8002a,
  0x2630400020809b9500b69880960bef79d000004805208000e3079b18804a0807a6500787c801e073048001608028750222548002081f8cd000e08806c08007b500a00080a0080006519b54081080804d05007050810a08d27cd000014800a08001f7007a58803e082dc310002ec80100d809c002a08443ff000078800e1ec884002e0800595121560800e1c3ce400180801c2b0019ac8034080c197000654810808072cb00d25481ee2f608004da02d26c006608006ada558008046122cf40024c8f13c001a08003970a736880100800a6110de98803c08001a5013ce08050080108503584080280800c6d503070802c03a71801204fbe480060080202d000e68807c08002330190208050080028d080043f012c8100481931300010080a7950002d0801e0800c5f554f4c803008032ad020784801413c6b400d604b36000120cb91c002c08009230491bc80040e79e4007436866c004008042d3000ad48006,
  0x3a5a80006080399b00ed0c805ac16ba8001808006551f13b880c80800ce3006f0883d613eb4c003c0800949118f14859608023950025a880160800b6f01119c80080823a0d0002bc801814a9d40006081a99f000e6080161ece1c002608004c73562188040080625301ecd880a8910c98001e0827587000114801a174308007e08055fd0284fc805808001bb00cffc8002080c0800060800ffd00157c8036085876300004080040d1f58003e021944000a080224f1082b8800c0814327003870801e2afb7c000c0bbfec0042080015102f9b8806801a618004608005d504a46c80e008461f30002cc805208011052a0738818608018490a143c8228080198101035c84d604a4700012080048101bd0c801e080c0290008b08036080024b08005c900b6fd00c40422dc00020801241348758800c0fce00000c0817513000aa8801008003a13aa3b880480bf9e8003cab87c00042080d93300057c8048,
  0x801d5304f6b48076168b70000c0802e330016f88048040c080002080184d08e18c800a344f700038080183b23d200801c7eb1d8001a0808acb000a0c802208082df0014d080480800511007bc0803c0801139001608802a0800dd308cd9c804808042230032f4801e1a4c780102646764005a048a50004416e74802520806d7b01bab480426b06c000de22e134002e154f6804d00801e49051478805269b214003008996af00003c80361fb078001a0812f79002b34801e05f438000a02826c00300800577080083f0028a5001a080fadf002c808004080062f14bc38803c080007108003d10c6001000e0801efd053f6c80480c20203000004801009f72c000e08003cb0c5998800408060790005d0802421646800240803db500d980808a12894c00920b44881000008800a0800c0b0024fc8042080d8bf003cf08026089f4a30000448016080099b199a88806601e804001208023bf008d188030,
  0x5119440030049df4008a019c680066080013900bcac819a100a1801184f0c68002c080276b091480805e0807825008274801e06e8c80048080064d0025f8803608d92eb00006c8060032b2c005008021b3000e248054081f66d0007cc80360874fd70000888066080008951e47481bc44cc3c0004047cc40006085fc3b0000c0803c0800577169f0880240800047080011b067201008408008590217388264085e2cb000090813e08008f50060b4801a080074f04d380802808056d5013410805a055d040200080445300427c802808475f70000b4800ece1650004e1d47c4002408025bd004004803c086aa7500002c803408002b30067d480020804091000ff8800c0800b57008fb0802e3f3cfc002a49ab800060038c40077c044a0800a608000591b293480080cbced70000048054080022308002cf0351d5000a0558f0003e533d8c00a806e0fc003c0ea094004e03df90005a,
  0x2cf24004608004a9257a60837e080026b01af9481282f1a0c0028084c97f00012c803e082ae0f0006e8803a0600cc002027c6d4004c05b49400200ccfc4004603b3d0037208072fd0093cc804e0b199000140800191013ee880348c53e00002d6294c001808000a7037e5c802e7e84f000505c68f0000608023e3090b8c80ae01b20800280800d812a33a8803c01d3400056444ae4000c24c75400820bb158010a16427c01ba0784b000980800e6b039ac08034611dd8000eba2b6c002408002c507eb0c80060800e8f0972e8804e0800f7f215bac80e2087b70700010880da8b9f64021c080143b0010c48132052e28006a2c1d440096084af95000318801403a550000445b14800a204824c000e0819d21001468803a01b27c00e4080025108002f90123cd001e1970d00068080118100296080b2,
  0x2a90980030080079d0684e880460801a23002e2c80c808007c9041b7c8030080050319a68482160887aa300008080940800f95003048800c0801a3f0018c0803008001f303dfe0803c07a41800303a80780002150b4400d0081ee8900081c80200800e2f003aac80ee08017f30106388048080019900a2a880e00802b6f04fac8800a02412c0018080110502007c80060802345077d48802c08012d1001510803608030290099c4801e08054f700f9e880066ce7f4000a033a980024043ec000920b3c5404780801c2b03d53c81f40899bf300003480040807bc700147c806e080028d005860804208019b5221b34824047cf8400160d97d000140800eef05222880469b7f5400140815b470000a4803408025cf000a2c803c078e94008a06ed6000320802719001d8c805802e0a4002a088bceb0000a88006ad7bc4003c08001cf080027700f06d00b004bf4c00100801ad50079a480cc08f8f450000548038,
  0xa3bc8006a0803481006c6c813a4180600060080076d01aa2080f44a6a180164082e6090000b080161ce4a40036083c7330002e88038080052900bb588034080003d09ae00c01e0816a6b0001d4800c083b4830000548054080244300338481102428cc001208003d708003f100614102800804fff0069c080a40800d870096988046080011b0193bc804208001a300ae48803e91f21c00301306c4007e0807d1d00035080220a1293b00000c8018080011505e3a48014373d9c001e0800bc3015698804e08b4a6f00008c814e69e28001be025fe4003a13b030001acb970400540804eb5001e94802e0e9bf8009628d6ac00685e096c00520815faf0009d8802c08c5c7d00002080fa07f014011c0efe64001608033a100ee98808a0806b2d00026480d81fdcac012604705801fa9254e4006a080005308003d105ea11005a064e24000208001e700a4088042080040900b83c8036,
  0x80023300998c802e08494c5000348807201bb7c00600800fef095cf48062080bfa100a720801808051a3014d50802e08000a30a5c3c801410c81c0082080b1e500784880428c8adc001a08003a9018dd08034144cd8004803517800c208974ad00001c81c206dff004b409c5c0d000018801e0802351118194802a08004e1007fc880bc080082100c7c0804e080004710cad48022080017b0544e0812609b9b1100000c815615d218004a0800bb90033d48012080ff8b000ad0803408037a303286880140801ce114eee0802e1d6c94000e40c94800040770a0000e080248501cf3c80a0052e240062080060d087500805408107530005a880a60800047080015b035a85005c06b284001c0530ac0026080062f7612708022080f40d000174801402cecc00480b410c000a08147910009c081a00903800354080004708002810f39c900dc08004cf8b12e0803e0806dc3000d648042064d20003a08271c900015c80c2,
  0x8049d3020220801272a71c005003a6dc007e080143b038a2080f601e91c000a02f160001e14910c0086a53f08022c1752c0014603ebfc012a0b4f6003621302bc00820801b25001de8802c080fd7b0002c080180800b11014510800602d07c002e080051503dbd8800e33931400044f59e40096080393d00091880240cb1f0001e14ad14005a0800d69036ae0800c741be800a4080006702ce40809605261c0040080031300498c800208001c928feb080305b09d00036080010f01675c8012502c6000360803f3d01224480100800ec300245480b6045fb801480800d3f00c37887ee69ff140064214e54002c080044908004a3006bd5001c31e474001a080060703c67080d62d093c00140800a1f004784800a02314800780477d8001208005ab0161ac8026080279d001ca88006080010f0bbbf48022081f693001188801a,
  0x80146f0205e0803014e38002b42aa228018c0801d5300340083fc065c78002408035a107bf4080120808b21000d4c801008027ef004a34803e0b4500000454f8b8003c18378000a808013870058b0802a05f79c0006061cb000120e8944005a078e58000c12f660000c11c0580044496240005208380fb00018c801e08003d1039ea0802a53efec0036080032b2b0fe0808667aa8c02b8082930f00031480be97c968003e08122b3000154800a08026c9001428804e2974d40098082cec7000ba4803a0800cc71d2c388024082a211000150809e08d6040010081d15b000084802408850c005008095cf001f6c808808008ad01d574804e0224a000ae080493d01158c80080800da3119cfc826a3495a0011408804610000688058c5e2a800441000007080004361c101000aa34a6c003081c0fc00660800101012fc08012036da4007e,
  0x6ca5c006eaa78f00004543f78000636cedc00320d9eb80082080606b003a5c8228b19654018803a184001808000b50684dc804c08024dd0ec54480547d3694005608046250007e88118080006706a818809003a608008450eec00270080062bb003a0806808002ef188ff0802e0801e0b0047c4800e080b947003248802a080e6cb002d8c80183ceaac007c01b36c000e09aa8000dc1f56d8000208657b90000bc8024080055d08ef1c8004080611b000774833e01cb9800040809af70005d0800e030b44000c75949c00400dae5c0050128a1400ca080010708005ad01885900e00a214e500000880400800c41003eb8807a02551c023e020a180044080357700731080c00801bbf0044f0815a1354d4001808ad440026305ba0000608107650003c48016167cb8002c99f5f0000408005114b7c6880240800925799d408030,
  0x5db4c01200bd78c01a0080d013006d5480060804483000a28801288b8ec000a0800b111064a080a40801115002c188048080997d00ba2881fc08000710290d0837a0802831000fbc8058080100f0b232c800c08001af00fa5c803008026d50574a480680801541017a64803a08026dd01b27080661881240080080721901378c8070082126500009c80380803b1b0271dc80a805f82400c02c108c022008ede650000548006080170f014208800832f2880046080049d03315c805008043ed0316fc802a02898800dc1a0e500030080015d00bfd080740800265225478826a0800cb900381481aaa5430000a24a1adc0016af1070001e080a673004884800c04e99c00c607f3b000120c275400d2114018000e0800c4167fbd48076a3d76000f0080118d00ed0080bc052a0801ea0a93bc00bc13cd840018089cad5000044809405f0dc002c0824bf50001648010,
  0x80fc9700041480ae0800abd002e38806e08008f910a2f480120866c9b00002880180844d8006c0800bf5009fd08010556e90004a0910e4000a03ac08003808008bd001d48803603a8ec00b2acdb6803500861b8004208001cd014e34867c080df370005f480080800e5937c48c802e08000a708000bf03a9e1000c150f180048083b13d0001088078080005308002bd047e090014157420003c0839feb0000b8802a1b94cc000a080438b00cb40802408359e300007880120800be90062c4801428511c00229e9cb8001408085eb000440801e6532840034087601300018c801a0827389000118803c0811617003070803008003970167f080180606e000301b5f8000120804e3d003014835201f2d800ba1a880c001e089b653000018807e0802813003f84807a251198001c08000ad08002510f88e1006e0800abd002a44801608004430635b8809e08013d90a074480400b6124001408000c10573048088,
  0xa5674005e055878000808005f30b3d58800a08002e30062ac806e42bfa80324080610f00529080a8080af33001fa08076080017f075ef4802008087bb006b0c802e0cf2e800540806673016b30803008088670002d080204c6690000a123b040006080a5d9002cd0800601f47c002c1d139400820801d3f083e9880a40800de501610080e24f404c03e405028c015808001d319e02c803c08163f700028480de08004fd007df08082080099b5eb3fc801206b77800140812d73000740800608080d70028ac8078082a9c0010ab73a40084055cec0024080be9300a854803e0e5ee8002a0970ac004c02dc3c000e0817d89000350809cd4fe480006027c440274092c1c063e095e7550000288004080571300c1e0801e0800fb300d71c8008083b8b100019c80760801fb5012f4880020807eb90035b4800a4ee2500008080015b0157c0801c0b91d8005a,
  0x8157a900237480761794f0004408712ab0000c880960805d310008fc81de36828000481dd3f0021608016e1002574815e0807121018d48803008012730026f8803a4aa204004a0806c2900b2a081980801ff30437f081ea0801085175af4808a03b08801263059f4004a0ba6680040080004f333c78802a98e5b4001e0800dc9013ff8801a08001c908001cf00f58d00dc10cdf400140800cf7003a0c807c080095900d4f4806e08002dd00667080280a0da00014080025f01ab1880362a0d040046080083361f740805a080464500ae548158080f30500277c81ce08005db04ab4080d805e3d0000a02c13c000e0802fa503f56080460808861000c0c806e0800d2b002258800a07266c001e0805347032778819a06920c03960806d0f00636880069fcc94001008b486900006c806c08005e712197480420800755109d40809008030d70022208006082ae8d00006c802417b0bc001e0707d0000e,
  0x6b5b34000409a3f9b00000c803008d592f00006c801e080006d04518080560938e9b00001c800c3f60740004080048b029b5c81140802bf300056481b00cbcc40192080ea5f002298815c08004c108004c700423100bc08013ed009cb8824408012371dac908020b2d8300060080a7e30003b0815a97cecc004a0800e5743fac8801003e71800080801615001e68802e080dd890005f4800208000c72389588018080042d00bb88801c080f521000450802408047290460f880b60809f37002774803a01a028004a080100353e28c8010083c493000084840a08000257d006081b4867378008c0812c71000d608280080289705f520800c23f208002c08116950005b0804c0ed0a8001408028f70007d0807c0820a5b000c18805608009fdb8e23c806436fe34009006fa4400061e16f800080c6748000cac3cd000469626ac003c0223bc000808082cf00032c800a0801aad0226f8801e0e91fc0038,
  0x80009d080022301df4100240801025036558802c07fca0001c09a3f8004408010f1006b2080f0080048100fb008022091dbb900002483720801c4f011b38815c08002ef0094e0800c0809a4b0001f8803808004eb0095d880489858e8000c029a500010035d90000e080c01900091c807c0623640020031c04005a872be8005807da18002a082d5930001a4803e08036af000788802a0807d8d00424c808a124960005a0800f6700313c80120803277054f888036081285d00025c801e0810f3f0025a0803a022854006e0804f6d00d9708184080071f006798836602c1b40078080020935af0c801408003fd01250c802a129fb0001e08026270d83dc805a146e60008408045ad0008c881a208abc4700002482180840e130000c4806408000e508003b90487d5002409cf57300000c80563754d8007221b39c0036032d68000c0803c43000dc0802a0804c1500f61c802e308eb000020801a7b0146a480b4,
  0xaa5e2000222707ec0084080315d01310480ea20fa000302080207701218485be080d3b10003808060045140003a080181d15c09c80303179dc00500801c55017494805e080224f0085b08006465dd4003008004e1227f34800e0808baf013658804ea6ef64001c080c3cb001df480540802bfd000a74800ca9b72c000802c26c003a6089700014034418002208018df14e0bc801208001d307b8a0800202234c003a092508000c080163908631080860801d95006a9c80100a3e2cd00000c804e080ab5b00019880d2da1edc00200f1d840040851ff40114083d3af0000fc81bc0800a4901224c8192080004f08001070659a1000c24706805a20800b7b4b53ec8006100001f73ad98804e0803f5f00098c802219300800020bfb0c00060806fd3003db8801e0803c5300067c80160800493083160807e69efdc0006884178001208001b7088e84802008003ad09eedc803a,
  0x2870c004e0807207000cb88196368de4021608000ef0abb1082ae705d4c00460800aab2b40e8833e0eb00c00060800c8300b920801e0804f63005c148012034cc0001608e49dd00006c803c080413b00039c8044080059500f77c801e2233e800483a6048003608002ab0355e48006175490007c300528002a0de864005465dad4000e08053f30082c08084080050305c878801e080359b01ca5c803008003d1004a6c800a08004bd009b888066080019901ffa4804e08009a3004fe0800c0847e6d00007880d2080093501e92488ca16ebd000080800989081640800c0800161599db8800c025eb0000608065a50005748066cbfe58002a1159dc000a09e4f0008c2bcfe8005208020c500660c80120cc090004208000a3016d348042100006b607158802c657d30001006e010000e08001b7012dfc80065ea188002208002bd08008210079ed40020820e610011808030,
  0x4c7440001808011d70022d0800a93294c0012a0fcf8002ad4a8c400a20800955516fc080062c94e4001208001cf0ae1b080060807a9b0029348086080013902b3d8801608026ad08b1dc80481f09d4002a08006b9164d188024650d60001e08004bd03a05c802008012470a19fc808222fb60001208604c00200824373000314809c08032c9054c1c800a080421f00147080500801d89000d30806410b8b8002cb0e4f0001e24008c02e608112a90000d8861408000ef08002510197810012085aee300007c8034080872b000294803202f7100034bd697800240819f03000120801808012fd033990803c080b4e50002b88026082718d00008c803a0458e8000c0801c13009060801e08005810ba0cc802c082bd470000a480280800167061d048012080035b00472880120800a39028794800e0811f89001948807e080139f004a24803a169758001a458a4c001c08188c30005c4800808022670006a48054,
  0x100001f2a8a248014080010d00e50c8006341318003c4ccc000070080019101a3a0813408017232013b8800a080645d0017ac801e08027a7002aa880500800f43006518802202c6ac00e40a167c00080809cf10003d480ea881fd8005803d7b8001a01ec74003c08358af0001ac804640a130002a761cf401b00802b4b003384824e03e5a0009c08011a70014a8800a08004ff0feeec803c080032b121bfc80320812d55000da880700800a1314386880c608012bf0010bc8050080071f077be48040080e04500197482d8ba502c000a5966b8001e092927500003c8008080bcd10027ac800a1277b80020080c88f000668801803f84800240801181471a308064081c4a70007f880088918d80022080c3e9004464807e5661180024080d7db00033080cc72b1a8002c20914000ba0f04f400cc084d0e100027480c644829800e408016f903e7a0855208095e9001acc813e,
  0x800239006da8803c080101f01cfd0820408933dd00002882e608001670f07d4805c080079d02f98481cc08628c002c0800119080018d0c3f2d000608001f7008258800a024864004a01aec0005a02e74400100565d402047f209c005a1e1950001e0807a1b000384807a1c0000003a08001f308001f7086de5002608a0de100004080400800e9b01cec0803805f1b0004237225400541021fc00160800c4100430880840209d0015008001b7008fd083908757300068d82560003c080011b04b5f8800609c33f7000014802208207af000b588062080058f140c2c80ca0807c73018e40801a03280c0016331560004e08622670000b483aa5981b00042085408f000134800a080049d02dbe8804e08001b700b2ec800806bf6c003c02254c001e08073810079b880280803fe90043f880080bce48003c232060000c08000b50230c8809aa7514c02120800bb90062508082,
  0x8026c308a54081562d4a0400f6080141b04e4f882de01c3b4001e080e653001790803004ba10000a084a90300015c80243b0fac006049ec5400240199ec002a08071050019f8801a080097700cc2c80240800c6d078f04803a19bd68010a5de114019675a9380018080069d00706880203ca5c8006608036b902608c803008008ad01d6b4800a0d540800504f1708008e08058bd0118bc818e0771a0016002dba001320665f4000e0800a675eb1608006022dfc003608000710443c8805205c6640312080026b1b04e081f408bb4ab00002881600800bf50ff01880020807d5300032c80283a7994000e08009c70cefd8804002f088000c05ccd0002c08007c90155a88024080010d12979080360207140006019d080036168394001601ba800012080050907587c809808a936f00006480461ed7a0003c0804d33004a8880e0,
  0x80599f008220805a089484001e0b16900026c9722c006608033f100053880c408000250629d080140800d0f04f268803c080092301d290804e09b4dc0072083a6b700011080240802a010b543881ea0805c4b0008f4807e08011f5006a38809201fe8c002208013c3000c90801a1dc4640028080263f00189c80680318d400780800bcf807a7c82a60279a001e00807fed009b6080a008187f700192080380dff30008208588400360800d810055808044adadb8000408003b37e8af0801a080a3a9000244802808003a90245f480360db300001e081883300048c8036080c97d006af8817c08031f7076ae080de083511100008c81ce08024a109e55880120800ce303c17c8040082557f00006c8032080075501cd00802e08000972a51fc804e1fd8c8001e04eb34005a8b06f80002080e35f0002bc821a080187d004320803801a0b0000a08001c11bdb84801e080273500066080080a8ad00028,
  0x80051b0091a880480811e4b0002f8800c026f90003a080016f496254805403176401d4d38d74000c08baa7b000024802602f6a8004c080b9e70032708050087646b000070802214925c00260800a8b007c608052080042708005ad009745001408010f316edb4801208002e708006fb008b1100721c76fc03ba080008307ae5880220528fc00200800e7513a3ec816208000e908003d7053a5100886a2cc001dc07e83800a2d5cd2400100a5aa4002a08007bb0636f080080800287005cc08072080803f0018ac802808008f5002124800c032cf400c64df928002a0dfb8401145710d400860800d1f0c3520800608001a511344c800a080011b080055700d5c1003e0835d9d0001b4803a0a7c100020c8fad00034081bb8000e01c63c000c1eeb6400ac080232901236c854c0e33f4000c01b6fc00721505e80014084cd9900016080300800137035800801c0b52480054,
  0x1074c001dc080b2490018c8807c92e17000aa08007271a744c80b40821bc300014c80180801b8303939481d40c25c40040130464004206dc68001802e548004a5022f4004c028b0c001a08018a70021e882260502bc00ae08002f90129c0801208049e5001944804408005ab00fadc803c0800a93003afc804608000351bc15080d40803b390390988048be05880040093348002008394fd0000c8802802299801b608012412e446c81be380da000100e57400008b512700064080bb3d006918803608015c10048848048080217d00093c804e080025f00987080421b7d6400788714c40036080023b0068d080082388e00096080130d18dd3c80726aa030004e08002a1080046301ba3d000608007451a0788800a08aed6f000054801802904c00200801ca5005d4c807e08004fdb31b18800401e720002c080167501988881720827c050004a48174396cb40242,
  0x45b3d8004e08018b3133c9c80de080918500f250813c1cf33800500a0f6ff00000880c00803e0f047c9880161025dc004434e8ec005408011a1003bfc806a0801e95009768805a080010d0800445025ced0018080049d32a144801202e200000806d8d000120800fa700212c80040bdfcc003e0803bb900a298803a080010f0fbe5c809244053000ac08001c90f601888a008e934b000018800c08017b300a5008044b8d948007c080decd001f808014082e271000328803c08d7b7b00002080480614f000040800191ca660880563f0e9c00306115dc0012080033d07e65880220801051008c7c801801fbb400380469b400180801b410101fc80040823fc500006c806e08013d9013be08012db851c002a08263d7000608804e0800c2500797c8004080293f02502c8038104294002808004c72888f4801e08022390efad88026b5f37c002e03cc600032045f5c001208016bd002108804c,
  0x8232c70009308018028fe000480800cb500ef1080c60800a133b90f4805a0547b00066680a9c003e088868000c081557d001f10803c0802c0900389880604a26580012080031304a9b4800c080430f003fac803a3cbda801be080033b0079ac837e04abd00096031334000cc726bc021c91a4c401ba08a77e9000060802002d5e000120800c2f00608c804608005cb41ba10800808003df00e7e0800a31b03c002005c3cc00340802da1000e648030099c68100000c80420800071080021d03b7c1000c0828a1d000078806808028c1019a4880400800175208308802a0801e2b03d98c804a024f100004080033d02164880506f012800480800265071a988004c7f8f00006081fba7000744800801ecc4000a08001af01d28080360805bc9014a6c83e408026b30005c48230202bc4007c0800b3f01b80480660827905000228804408001c917cf6080125a37dc00280802a730a3d048002,
  0x9f338001c0824e950009c080da05eeac0208842394003c26febc003208002e31e442080520214d401b008017270018e480922f9158007c0800d21029580801e0ae0e4002c080022d04f234800a01f758001408002410515508034cc7d88002a4b91a4005002a9c402fa080a153004d6080223b907c008c035b540040058b5400480d089c001a08007731ebcc0804e0801b7f03117481ba08000b5802f50822a04b454006008398c01f81f6a2c00220800d4f2d8328800e04bac400880fc83400180b77440006080003d17b800802a01ad24001208478cf000198802a2b6d1c0018081e94d001764801a080022d00c2b083a608003291043f48018138444002408013d53734ac802c031124003c08003b9035e7c805e0810391003a8081a008003a1025fc08024083a5650000988238080038b01a5f880a80805a670009d88054,
  0x1533000068a2d790000a11c18400180818aff000c0c82f008010a51c300c802e1418100072082a6830000cc80b00803ee1000c44804e080130d023770803c172fe8002209a970100000c801202f2b0005008100b700041080220801127000da480362015a0007e080092f0047dc800e080161b00153880c0080012507aff881a471c3c00096080bd8f00026c81902dddf4001e08001190b9e38807827f858004a02c00c00760800a6f22cd588074152420007e69dce4005a09bef2d000010808a14706402aa0800b5d03067880a408000c1063e808106080d7ad00021c801e0800dfd019cf8804e08008295463cc803c0800ffd00f6fc800e9436e8001008000ef08003d10156d9000c0806ca10004b080a4747a18029ed8f71401fa09116800ee08044a5002f34806e4cd12000423bd4dc0018085c6c00040800a3905d0e4801a08014590ce83080520804b590008ac804a,
  0x3203b4020e08003c7066cd8801417f2a00016080015b053244800c0800e171bd9a4800601ac70000e08152bf0001fc80120fed500082080507700987c804208deef30000188054047160003c2614c80026033acc0118678c84000c0fbafc00021b13d000220a78c7100000c800e0800c831c625080160812be300048c8038080018d008f5c8052d8e310024e080013905926480ee081eaf70008e88030491a1800f655c77c02340cd0a400900804031054594801e235878000808939c10000c8801e08178250003ac801e825820000401d118003227d924003c0800d2d20b5ec807e16cd80004808002a500c29080880808bf70002a082780b3150000c0804a23020a98801208000df305aac80229c23d0004e30969c027208002bd27f7d08004034ea8002a4279a4002c0827a7300005c80420545f800cc033da00010,
  0x80c019000bb8803c080c0110001e08066080307903774c8008081d58700008c802804eb4c00083541f400fa2dbdf0003608000e93aff14800208000fb08003a90124010010050fa0000801a9b000b473f4f8048a0804f7b00236481ac057efc00400c0b640020109034004608064db011f108018069a8000060806e810045548038080035502f83c8028080067fa3850480683b23840088311d0c03980826c3300062c804808340ff0003f4805a0807a1b000c208010080b2d3001740801414fa5800460228fc006e0801433001070807008036f7034350806e080010f04c52c80040800fd9005de4800e08005e75591b08064080521b0106c880060c2cac0074084079300017c812023cfa4010e08489cd00003881260803cdd00047c80e401d614000a0802659006270803608009891a3f7c8006704fb801880800305041608800a3e025c011a0802b4b0630c0806018330001ee,
  0x811e87003ff8803408009ef0b7de0800c07036800b608010f30057ec803a0ccd6800440802e25023aa080a2080ab0500cf34839a112de802240801e07032ae0803c0800407007628801c0800101116250802c045b48002808001858b2eb8802c236750000a08000c1079434c00c07be94005a08051d3028b90801e0800971a68dbc804a080021d3436c0802e080001d08000710921e500120802ff90006c0800608001cd29f2ec804a0800251005f60800c08005fb073b6880480800653011528800c022720007806eb300112080fd67000444800608005950192c0816208012310471fc80200816493001cfc8760080274d001a1c8072dbaff800122112cc00260800d03003758805e080848b00041480080925ebd000014804e01a1400052087cf8100012c801408014b1004de480b410001eb07a3148012a8bfc8000c080e76b003110801214714c00181f0e040012082bda7000398805a05cb8400361cfdc80010,
  0x8043af00348480960857f55000038800408011270209a080966d1afc005009422c0070080483d008cdc800e084f279000158809008005db0d4258805e08016db004f5c80b01c6f34008808dda4000675a44000d2293c7c019414e94c00880d5624000c082df9d00008480800643fc008225e9780008022b3800040f24f0005611c7ec006a0801b2f0037b0801e08e478b0000548018082815f00006c80480551f40020080031308b97c8028080065501d19c80440800b7b290734820a1184f802b8080b7ef0007d880d601c70402c4ab255c0012080933b00054080200800599010900801e05ffb40058037c8c0050080d655000cac8024080090700bc3c800a8b4b680032083877d000344800a0801c4b016ce08036a1a7a4001a8ec000002405b4c8009408003a926e29080480800ffd562200821e3a98f4001e0751780060,
  0x3d495c004c039fb401640cd3f59000004801008d50401580809ebf00aa8482b008095ad000804848e07c5e80018080534b002998806008000c11f5cc8801008056b10002b8807485e26000120ca1431000004802e080763f0031e08030080006b08001a5032101002a0f579c0008080093500907c80b2cdc0f800320800d55001414804e719b88002e080078b00507c80323646b8000408016d90188708072035db40024024b4c00aadbdbd000100800d4f2393708026737d4c02da080045d009f90802402b3f800ba08002aba9e4ec800808007e101da0481ba08024c507f95081d0080683f0004d0807008020890013b081b8040f60004e02c824001008160c00120800a97d69bc0803838911000dc0803d750291d8801a080f5c9002cbc805802c28c005602b98800400800b9900202880740806227000f20800a080582b002514801a1defd80024080f9610037f0837e,
  0x100003b2dffd0839a0800fb300288c802a080e6bd000918800816eec800840805623000bf0800c08f9d8001c080021d3ebb008044367838003c0800449169400804808006110210b0802a053044006a080273705ce6880b40929a000200801d990168208010080f937003d80801a21ea34009a027cd8000c496b00003e,
]

theorem S0 : RSFrame.seg 52065238000000 52065238997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451450550011550511515155554155055455515555410555554554115554515514415514555555555505555554554554415515555555514515455554514554455555555555555515555515554555555555555555555555554555555515555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065237991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52065238000000 52065239000000 52065238997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451450550011550511515155554155055455515555410555554554115554515514415514555555555505555554554554415515555555514515455554514554455555555555555515555515554555555555555555555555554555555515555555555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065238 * 1000000 ≤ n → n < 52065239 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065238000000 52065237991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065238 <= b) (hhi : b < 52065239) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065238 52065239 RSData.cov b hb hlo hhi
