-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065028
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:54.409198+00:00
-- url     : https://prove2.me/submissions/fa9d296f-2221-4ead-8b51-890168ac7b58

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065028. Every even n in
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
  0x8000ef0800125011971006e08018d70040ac800a080006503a14080060737340044082deef0002b48028da4edc0044b291d4001eb4c5f8000c01a080001e5379d40088858ccc007208002bd0081f08048b0fc4005900589a0000601eb5c036a0800c7739b7c080026abae40054081b121000254805a187ca0005e1525140014056084005e26d9c000082ee9100034071dd800121197fc003206af400028091f50000870ff6000ac426198002c3048700024603218002a0801bd705993c802e021588000c080006715e0a0804e0817ba3001d64806608c49f9000078801e08011d1000ce4802c080004308000a79a858d000a03ef10000e1a36bc002408207170009dc802225a088003e0800907002134805e0261f000540800e71000fa8801a75109c001e65e1f80024080016151dd30962c,
  0x1b8938003402fd9000480806c91012900802c08002392ef80880040802c690092a0804808000f1017d308108082c56900060082d616307400d25931f0004208000c51d08bc82e81f824c0014077e6400423a1830000a2ee83400442299fc002a02ef4000843d97c8006c1eb360003008001617b3880809c13ee1800540800c9d09986080240384980004025410000e03e81c001e7452b800a2080b52d0029e4805805e3d400923795e0004608016970170f480020442f00028080001d29220080b60802bf90008bc801c0800a930016bc803236b1680064080bdef0002d08050726050005405498802bc02f6d0029c051c3801de08000890787bc811a080010d02e8a88008081afa50001b8807613d49c0038080038f0048ec806aaf2738004a08156fb000364800608014bd002198801608000a3080071f020cad0006,
  0x58b6e8009448e730005c08018c711ca2880220803a4b00069c807a080035b03f160807c0800c0701e79881521ea66c077208007c90bbfe0802a0841d9100003c80080803517001e5c8060080248501880c802408002ef4e9274805ecc7878001408000a7575ab080240801529002648803c063dd0007c080247f032388803608509530000fc801e080070900687080480802f7d0023a0802a08470b100006c8060358f740020080163300c724803c08d2c83000014800ab2fd40001201b57c004a0493d8006c0807ead0037f0800a08001c90ea90c80200806ee300b584808e2222400056080628d01142c80a80804a1d0009bc80ba08011d70d28f08496081d9cb00033c801a080033d007e70800a080015102112c801e870720002409dff800a4157010026a081b383001ea480600415cc002e080017f08001850889e1013e08018a70031d4806e080614b0003b8803008002a5092f6880360802da9099b6c8010080ddc5001d4c8032,
  0x8002398b20cc8072080010f028c5080063010ec003008004550114fc803635d82800960801b3700948c80f8107d0400cc080006b08006ad05038d006a0803463001590805008004a901fdb080b808090370007208026ba82b40028715b5400020801db706d780801e080421f02a67480a801e904001c2f1264009603d3b00012527a84007a0806b0f005578801c0807381009fc08018080ba41003990806e1099dc004c026cac05a6080015b0bfb50822e080e9ef001614801a0455c00022ceaabc0002081794b000bf8802423fc3000660a1c2c000a1cca10001e08008f5a48dac801a080068307f1e0801e08001750ee594803601deb80078080bb4b00aaa880240800641008500801808005d500a1508006092a4c002408108c7001154807858fcac004c08201400020825c7b0000d0807808033250010008034109db800240800097060bd0800815f6400024,
  0x8dd11300002c806aa6bff000f0080398b0003f0800608000e3080024b018f9d004a08056e7019930800a08087c500bfac801a0219f8007c0802bbd0ac7d080c808000bf080010d01ec21000408150a300040880320daf3c0018094010b00001c803a0813b8f0002d081a60e45a400cacb71b00092027ed4008a052898002203918c008c40837c014a0adba8011e0800df3686c34849408060e900448480360803c01062968800445057000180800713d8af80803c7b8ef8004ecc6654000e02bdf00060ce3a1000780aaaa0007206bb6400240800c950529cc801e89a4180040088aa5b00004880120ea77400840807b19000324803023f184003c1d92740078081d6ed0001d4801404dce4008a0800757002878800a27360c000805458c001610c278004408071c9011a5083ea845ecc0300039374001008004d500c54c8024,
  0x280df8011e39f3e4004808014990e18348020bbac540048c491e40094819c2400140bb70c0024321b24003c080050300a3c48016080c9110002d080fe08240c034c1002cc057c02d77400020c7660006c08005b3002ab880060804645006ed4801e050d800024080031d51d7a88028033048000e0e9d1c004008018eb000aec803208006a100f7d8803c18fd1000420800aab0a060c804c0806601000fcc8012086b0cf0002108008080003d08006ad04ef21003408003c7019f68801a32e6cc001608004cf04f2188044394ff00016298fec0054080c6dd00075c80440b4f4c001008d9e404380800347014db480020c99a00034322c68006e853084000606ffd0000c080004308000c512603900c00803cf1058fb8802e0809a4f000594802c0830ce5000184802405b774007e080075122f000807208241730005ec802a0494080102,
  0x33a7b800a808084e3001b7880bc086749b0000a0812008005d1016a6080043ade08000c080002fa3c68081d003e9200028080003d09cc30812624b484006608083ff00c9a8802c08003736196a080aea49f7400060b3d91300000880a60800cf100534c81700973f4018c0801c810fbee48006a055d80028080310300f8b880620800779006e24802e0791b8000e4aeb6400d098b50c000c3ce244000c08004cf3900fc8012267b88001a0800bb700269c822208045f50004d08042080ac45000974801c0801541002334807802e224005a080017f00edf0800e399fec001004fc44003608001c90400f880486fbf28024e150d3c00764b7ef001164138f400525b008001ec0d1988017a110694004208058b50081f0800208003130104b48040080da0900561c80780801db30011ac8026080247d001d50807e08005c90093c480100e09940026,
  0x801a2d0f82c480c409c39c003208000e93b150080ac532f0801740800107080026b03aa41044a08007c3b78814800808016af22ba3c800a080028107b4f8804a0800b23b50124800a0826f2100006083620809145007fe48034080040f0115ec8002080b3450015b0805407d5d800043d0f80000808000c7080029307f491002208024c5007a3480443f8c3c004808293c500097c802e042d3800fe052f6400107a3eec000e1acf80001c0805cf9000c788026043d140208080621d000ce4823c080061700401c8066080d29d000188806008004490049e880ac08007d3019b30801a3ba4dc0004078804002a080134f001b00805408003d101d658803208150e90010dc804009473d100002483c24fe77000120803c4f000584804caf25c400723b823000c008007b50d4910803001c8f000500800709378650801ecc3a3c000608005650165c88078084496b00003880820aacda900000c80cc100004793e8d4c02a,
  0x8114d30009f48280043944000608017b9000f008008073c900006081bb9500177480541d43bc00d6090bcfd000030803c08032e903550880300800989001e7880128b7814005c0809f3b009cf4800a08001390397388180080150b09ac38800e08041ab0031f4801e0a6750005408029e3002e78801c5a5eb0000e08a11c00601c271c003a080130737a7c0800608018fd1c8d8c87080800493003d74802601a3c8001e0fa714001601e210003886d8000090080064904096080d008008ad005f40803808f350002211b194011608076c3005aa080340877d7d00004880061625f4000e9eddd0002a1524ac002208006bb0f6b28800208111df003a3480120805ae500241080ac15e6b800080579f80018083b28004e0801b5900a604801e083573d0000a0807001adc0008c29a71800160800a2105e8fc806840e71c004203b458001e,
  0x802dc5000d6880260800355007594804608003df0d7be080149e6c1800180fe34800900d236800160803cf1001f2c8012081573d0023e881680800ab50122b880d2080187705df2480900800737193524804e080151f000d98800e0be00c009a4aa798005c093da000c036356000b41adaa800f0d9ed480640080a1e30005b88012080085d048f6c80320800fd14571308036243154002808014a101ca64805a080013908a7e0800608a624001208407e9000510801a4d2ba4001208005770527c8802808001fd007cc88060080483d03b2f8800c083409d0000f0800c080004f094668801e080022d0a46f4801408001e728061c802a3f84e000880462300176dc054c003a0293d0001a08114b90007cc8016080dc9d0004b080846000780024080374f01878080027f0454004008004c10097ec800e0800c5b04726080b408c6ebf000088829a08007c306f6c480f42a2e2c0128,
  0x36f7e4001010000253935dc83e00228ec00fa095845b000030802a0801087023c34801208000e922ad18801208943150000b4803e080271700f748801c0e8080005008019ed035a20801208005990733cc80240804f81003914809490048c0006080169f036b40800c13e4f8004408052a5004fa0805a357bb4000408002590178ec80621b512005040800185080055700ddc9006c1274c000424391b4005208001cf0ff9d8801e08025190093e48012298878005c080006505d700800a0325140018068f94000e080013d3d2920807008007cf013ec080181000017080009d1a50b10012080481d003414801208ba017000078833609805c500000c801208000ef080028d04549900325b6094009057b80c00a852300c00880803995016d34800c080021d00731480307969d4001408002d70057f4831608015430066d880f2077f740124080300d00813c808a08005090191b88026064abc000634fb50001c,
  0x53c34006c874a4c00aa09c770009a096871b00000c828a080003b08001fd6529e9001c01f050000836f74000360c856c00d00b988c00449d3d840072040228000408a0f330000c0800e081600f0008bc80f07fd50c00d2080127d006da081148cf968003c08008a5047d808018a6c270001c2f203800c60808f5300084c809c238b0c0090297a44003208004271547b080641bc0a801500805cbd0002b8809e17289400c4081460f00150c800e09fd8d3000008802408dd993000040800a080015d00b76c8278080c77f0006a481300800239008b8c802c080729b0080148006080828100641880060803209003d04802808006c549d07c801e039120002a08257b900006c815c0800a13002d3c80a29b4030025410000613a0d08811e080048b013eb480440803ee70306948028080260b00804c8030071afc00140bc584002a081be11001e58800c0883819000020801e,
  0x8008051635ac80362c4c980036095f14008a080079d01b698801247b19c00460199c80014207aa00010b18340001a08003fd00a2448072080ba0d001598813c29adb00012199d04004a0802a01000f8880600800679003128801e49f834002a083ba8003a08022ed0129fc800208001510800259011d510018080022300b600802e01eb7c002a080353b001d7080560807217000c3484ce18ef6802ac0821775000d1080286b29e000060800335082944807a2a94a0000a0802fd1000b04800e7d8ff0003a089a4b9000054801e449b80004e08005ad0267b4801403c62c00ea080f0f10008688108080005308000712aebd900ae1b14d4003a4f80a8003208005ab5d95bc805208037a3009c008002029d9400040816ef10001bc800c0228e40054080014b00f90c803004968c006c02385c026a028a88002a0801dc5004a4c80c063f8c4012c,
  0x4e057c00080801fb5000a9480c60801acf0040108288424040008243386c008408013bb017b74803001fbcc002a5de580000208001df00897480520800b9304e198800605c724001829a354000e03848000280802195006f30825a080232700259482e80810fb500018480580812649001a34804e08008690479a0803e08a3bc003404b6b400ea02ce08000c080c27b004830800e08018b321e854801c0800b03001a94801a080789501026880100801d99017d48803008006fd03c8588030180fd8000c3bf37000260800949001ff4803659048800a008064210009188012083282700039c803c4db56c016e08001a50115e08036658044005c1586d4002809c154b00000c81680847c7d00009c80ae080006108003fd072c0100320803a15035a0480420493780012095c3c004c080bdeb000b34812e08002ef2be8008244080950500133881d4047070001a0805afb00e8c4803c,
  0x81fcd50015fc8038081330f003ee48004087394b000024801a4f5e48007008040430093488008080631d0134988076105d4400240390b4002c0e6a7c0010094b3c000e08018c1002d10800c074e780022154824006e01fcb800040800bdd7ba770800e7e4c9c00dc0801f0d09390c810a08000c7080022d01f35900d60346a401821943c80028cb1e58012e5ab05403ca08001c108002e301b649002c04aae00004080042d0bd2e8800c0800edb11d780809008003e5003960801e06daf4006808059f300155c806a2d888000ae0800c2f3271748038080148d09af948010080010d0ed2c4802c08027c5003c348028080325d019d1c801408043cf000fec804e0800fbb188ea882b808035b70414e880d60800955c99a748014080094379d23c808a08005930140f080e80803feb000600815e086955700007c80160807aa5009ca8802604fc0c0012080550d012368800a09eebc001208035dd0053108042,
  0x83c6df00012480640a847d300000c807e47e60800021b9fa40070aa6e740006080835d012a3880b6026494000a4c1b9800500f6f68010c0800a99120d50802a080d169004344802c08043bd000f9480646eecbc002408000fb3348fc832a080491f00d3e080f816c630003c5b770800100edf18008c08062a50003408240080011537d0c082520804283000854804e080485b013e80804812b4d0006408028d900da58801e08051df02496c806807a7bc0022083e989000228808027e72800162f4ad400f80779fc00ca08023d5009048807a080cfd100088c802808009d9009924800816edf4001003b58c00ae080281b00283880240713d000420a0261f00000c801a5de558006c08004bd05b48080ae03f70c028808c35c01c082fdf4030608321f100040881227c889c000660b9980082707c1c0018086087100009c8048,
  0x800a97598558800c1744a0001c080eef1001518808a49b15c000e2c640802440ae870004808016db0049e0801a0800f5900dc3c801201973800cc0802add06071081482b3c20008c08026ad03d388804008101f50001f8800608003970043bc80660805315006930806c08000711251d8837a08006c55c27a48012561d4000180800a750044b08010163a70005c99da1801600800da3015948800611c9f400420bb518001a08005d1300124802202c0700032410a7400360800397004c6080960f1dfc005a4b9dc0020e0801979019f4483b006f01400160304f800500df5e8003a168e940042042f000018ae5eb0000602505c00440801ca3003cec8012082bf01000398800c232c0004260800eb100e0fc800602fa080004045a2000126c9cfc001e23c040000898a8f0001e0800d8753ae44800c,
  0x80834d0014dc802008283e50001dc803034e3740078080e557004c04805448014c0010080013d6a03ec806e0801af308f9f880ee08003fd01d244839c0861f7f0000548224080aa57000cbc8040039e3400a46462c4005a0802cb7018910802ad5fa840030af8ae4002228db0800240800b1b01d8b0801a081ae99001834801e080033d017ce080180803d21000cb080420afe7c00064281a000280807f610055508050d8d7900030080007f08000e90f7cd1001e4c2ca4005208002b301e2d080f0080eccf001ef080ea732b040018080157d001d948050084040f0001ac810eb7f01003ca082c5cf0000548014080028355ac548004080072700bd6c802a066f18006c080285104d0a0810a02a8240016021a20008c7f13680046080001d080016109bf65004a250c48016c04d91000180816efd002ca08042086a6c0002030a48002a05a194009408289d50007bc8032,
  0x803daf0006c480c4080727701d304852e179298007402017000182abbc000043bc6b800181abcc800120250bc009606709800080800841003b088018080522700c958803a35541c001408061cd00035c803a081fd990001988086325544001c0815d5700198c809e21ec78002e08000650341c48006080002b36600080500801567160ee080120807af501141480046880ec00b0495524001e081b0e500008881f60802b3100191480720806cfd01a80881ca08136f9001354806a37506000fc11aeb801b608074b700059482f48e983c0030080023b0070a480200802c9f005e34801e08055fd02d5f8801208017090027948060080222b000de48066082aa9d000cf8801e0801efd00d37c803008225d7000f4c8028080092b093a5c8002080032900d868805a0801391000e9c805e0805e69000888813202a33c000c080558500185480620800013544e0880183ad45800180803a1f004f188016,
  0x5c508c001408003f100f61c80a20800b8d01f250800459df1800240828b7d0001208012443154000c0de72c003c080009d027bc480560800293d34b40800c0da648000c08205bd0000b0802e08049030005dc801408002a1432b3c80487f80ac008e1b1da0002c0808bd5000d2880242544400060080bf8900028080300878899000020801e45dd440042053ba0024a080048b1e111c81a4026d5402fa0800fb50015308024210018014608002ab08003550133b5001e4ac38001141ccf2800b8160638007e552864004a0809581000e4880047caa300038bdd9a0000608111eb0033a4800c03b7ac001e0797800094080098f0021488012759dbc007404406c003a16c338008c08068ff0056c080de03dd6c009404751400080800a13055a14807c5bc35c01161233c8022c0b2fb00014080503f0016e88036,
  0x7a047c004005e0d4003608363d10001b08078080ba79008d60808c0712580010080359b007b188060080661d0007f8806608036bb00acec803808006d300d41480220814ccf0028f88012080420700c24c803c08001f3912684800e08000df056290805e0802b130273cc805c511c24005a0bce580012080024b15a6cc804808d1d55000014800408002512b5384803202fba8015a0802dc505f7e4828a08088fd0074e0818a0d16ac0266080326b012f8082142b67b8002c0800071023c0080300538a0002e082abbf00005480024e37c0004e16ae6c000481300c000c021f9c009008257d5001044807e0801b2f0060a8801202a27c00140a8d1c00060600d000181b8f20005a08082d500278c807e0807c73007cd08070080da770004b0805a0800a310088a4802008024d90007cc817a08033830058488406080062f00ce7c80121505e8001847bcc800420801db304083c8414,
  0x80006d0282fc8044033664006601f198003008004cf03fa788064080019104dd60800c08000f115271880180801f0d001128801408176270008f0804008ab215000030803e08002837baef480040804a3901a51480a202c4480018080159100487880120802285000d44809213375001cc441408028e080c2110003e4850abec7b8003c06507000442caf88000a366834002cc838ac0028080031300b21480240236f40084080059303401480144812ac000c1524a4006438eac4001a10000171ae1e0803a08064db000a448036080002f075240802608233ff00035c8034080051b097b548032033178001e064394001c0803577004f74807a083a64b00004080600803c4f060980809c26330802440f87c001b208009a398396c842408004fd14291480200816e2b0012d48040039a2c003c038e740056080021d0800241012c51000c036f58003c6246a00012,
  0x1362c400c42a6ccc009801e53c015c1907cc00160800f5900c8a086cc03ce880014080091d00e420800405dfa8000608004c157590480c0080020b50ad44800c0967da700002480080800c73817624804208000e30358a0800608d6ec004e08454bd000038803a080416b0412bc8008080139d003c748006022ec80010081bb69001608800c090855d000030804e08003b908f304802608031c3008828800c1710b000183dcdc0003a08385cd00006c80980dabac001c080006508000c510ea45001e0800f0d4af6e8807e080e48f0002c480d408064f900193c81980804109000b6c85f40800eb700db048010080179f002a2480063ca2c00060792c00005aa729d4000208177e90015c8800c0a1420500001080100824445000e10803008007d3259530805a08016af009624800c04f77c006c0257dc007202944800122709fc00180800d01008844800e329368002208000470800133098155000c,
  0x2ed2000a6081744f000d5c801208009f70080d0801808000350800089046b01004e0806673010f2c802608008f50e4a8880c0a72cb8000a080006719c40480320805aa100172080120802d71001334802e01f560001ed3c9d400260804859001ac8802808011a5019ea8802a096b1f700000c8006023988006c0cced00002d55c3c00580801c33008e74802c48b46400580baaa401700805c6f009904817804746c0120085808d00009c80260430a8064c4ce7200078080035b09e4f08032080028708acc4802a083b5df000058803c0811ae50004c080300a6ca0002a0808ff900020c8018080154100205c8004084144d0003cc801e08001a30880388006453264002a08060bb0126d88018106278003203ffdc003008d532f00007c80660806d2b00f598801c0c1bc00014080002b0698d880420b771c004848538c003013e79c004208028310d32a08010b22f000002,
  0x4a681c004e080217d000e08804e59ec64008a0799b8000c1974e0004e08162d10000ac81ae080183b0024488060080074b10f788801e9f3ccc002408001c1563a9c807a080107b120530803a080015100dc148116046bb000040800265272c28800608002dd03ce64806e333d6000100800493049680802602a14c0178209a84018802f56c00342e2d74011a080010108005fb0293b901983431e801920803f0b00108c804a0800665008ff08004082503700022880500800b4700fe68803c02b2b0002a3ad45c002208010a5017f288074080008b032ab0800a08012af072ad4802c0807a7d0021c480d2bc24000004081fe5b0008b88024025950003808008bd00bbc080100800bcf003de08002054604002a08010f100a13880300bc1b800300804c0d0004d880820800c95003bc481406b4f2c02be080008b02184884bc5c9e70002410f298003a20cdcc001a,
  0x80016f080061f00bf1d000802155c00b80800ef91b48cc800e08001990282b08006336ff4000a100470008a080074f1e05048020080a985000e5c8202a927f8014c0800f4d076de080a8080f3002aa080003d080035b1615d5018e05ca2000ac08761800860805d31018f4480420b6f08000a08000c508e4f4801201d28000200800095080038f02c241001c080010f0a531880060801b590019748062638708006608025f702bc7c80580807dad0003cc8084080a7d100081c803807f33c00160816f390002e880060800191044364801808002f505fe448030080011546d0ac802a0801633004c08812e0b49dc002208000c108000ef0a37e9000c08000df011df0808008029a1024d30805a0850df100004c81180800a670016d480cc449124014a7a2e60006008001850092a081560816a09000294843808025e10005dc800e0f893800108b2e2800128e5654003808356f90002d480240800c070a8afc801e081656b0009108036,
  0x80040f0c94bc80023008c00022082225500006c80200802cff00f1048036080042d00467082760801bd7001714816c0960e4007a08003d70427e880f4080050900567080a80800fbb0043e0806e080032b04aedc801e443bb800464f875c000c082f5550002f4801a080044f00b630800408008f5003ca8802409c360006c08004a903f6a88090142bd801560cf204025e0809b9f00fb40800e0bb8c4000608005950052a880120808a41000ea480040435b400140809bcf00068c801608006470df8a880d819ec180030080121d00ad5880e09a8a280454080001db3eb608020392860002a0811767000f7c80882f2f74000808f9e5900001c8010044f1c001808483c70001d4800c08075bb0069b480260811a730017c8803c0424400048080d44b000410800c0a18e8003c96a760011a0801aad01761481200786c4013c080055162148c801e0800e9b223c08800c0802dd309ace0802a,
  0xab8bb0003e2f6ffc005201e390000601cadc001a052d30004c0802263024018800c0800ffd1eb820808c08086b70033588030083990b0002f8802a08043eb006ac4801ed62e38005808001f3182ec881a64fd6a4007808004cf3243ac802a08031f700069881f006952801b8080161b000f2880e46c26c00252054044002a26c46800180800f5b00297880826a1ebc001808026d501650c802a08005c9002f70800e06210400040281dc003e080006119f3d080e208044290177b4808c08003f1009cf4803a08016f7241920800c0801ce1001d88809e0599e4005e080011908001a501a55101ce12abcc01d4080d7830002dc801a0e25f800405f3f28015c0801e070010e081ca08014e7000fbc803c08092bf004dcc815a087a200050081e265001600803c08070ed0010788022080002b080047f0fd28500020801b05002bc0811a019d14004687768000020c1234001c,
  0x804f87019884800e3888b8001808070910189b8802a0800b5100148c811808295990007bc802a084a90300003080022c19f4002e08009e3004bf08018080087100ae00806891f03000700800175044f70801805286000684dc210013208002b30f628c81a2080463d000378812e08000d308001b709863d005812c60c006e8cecc0027c08004eb02c938820e29abf4008629986000288b63b000840800ddb0063d8803e08008ef00f22c801c100001fb3a81c806c080034701c1948006088a5a5000030800e5b1ce40088105bdc0012080038b05f3a08026191c84000a080028d00c300803c0778f800140801edd000be0808208001eb00ce0480c80ef27c000c08038330006d4808e067e48002c0800925008e40807e080018d0bd7948478080060d00458482fc03b9b4006a069b2800025c5544001608011050047588012080027755e89480440b57540016080163d05988080a8,
  0x806dcf004098801a02e9ac00a20d1d8000160800af3530814802a026a0000180808f71007230800e08002b300576480a80800869018a4c806c08c62b700007480660800565006040809a08003d70197dc803c0818d4500075c814498040c00e6080008b08001853431c1013c080010702db8880b42420a0020478c648035606b91400240800c2f037744801616003800780808380014080220f0047608076082e357000744800202e7f0000c0800bcb001fa880884910880014081cfd30000a0801208007cd001dd4802e0805f950008a080080295f0003c039778004c373bc00072080094900feac801e0801517082c20806208000d328765c802a064958000c09a2b1300001081a80b4ba000f20859f3f0000dc83a6102db000ea08017cb0033e48326081ffa5000b508030080b867003dd08006080098f00214480c0b2ba4c00a0be691400120801e4d02a480805a0a7424000c,
  0x2bfb00008080006d080009d3a238100e8080017b23229080120804ce100618c803e13643000180876d4100002080220800e8f01dc4c80620801aff0016a8801608019510ce4fc8020080f74f0050bc800a8dd51800cc08021c11023c0801806a170003c13c1b8009e10a98c007042858c01220808e010032f880480800251437c9880100801237008598800e0a83dc021c08009d90393f4811e0a705801b808005cf005fc8801c08012b919da30807253a99c001e08113ef000150801401a458001c080254f032af0803617517c00620800ddb02e3a08064080036d009ac8802004902803521f72bc004a3767e0008808172750015f0801201ec0c0066080017f0a5360801e080156711c544803847c764001c0807d750022bc804a0a1197300000881d466a1c00120a9a68002ac0a8210900000880a201bb5400287f6c740006080007f0b6aa8802a08011830d2a5c801e,
  0x31b38400ae080079d099378805608001bb13a2cc805435191400c40801ab100a17c815c0820fef0002ac838a08007e101ba50815c072c7800740800029080006b1923b100160800167009d44800e0800347008de8809c0813d330014f0806408005d5008d18800c08005650b89b0804457dbb80018b3b4680024080082100f730800a21b39400540801ebb00885c8026080083f2c5318801209a72c9000014803c0800a1f003a848046080005312b6a0801e1064040044080ac2700032c804c0821cdd0008f48134662f0c00e4beee5c020a08453b50001c080e40800a75211ad8801e0800065bf866480900800f5900ddbc80100800bf5036204804a080fa990036c8841409d34000f60887ec005e080570700088880180801b050918a880240b95200042094be4003c560cf40030085360300009c802607bdb8000a081c03d000d5c800c08019930027b48066082080001e0808f4500018c80363c77280024,
  0x85e6570000908096255174004e0800185009a388014080004f339320812a0801e4f01bfcc803e08287f50007308048050440001608104cb00018c811c0340fc0078291604001608005c905154080320801a2d001c0c807222c05802bc028b00010e3c222c00960800af36efef8803041a4c800061d994c005c080017f080018d009ed5001608009ef008a788026080358d00062c8012080b6e100344880340889f4d0000f080800dda5000d6155ab40002027d6002e008040250131a08014628bf8005a7daeec00161141c800140802e370054d0800a08035990095648050057c5c0198054164036009c659100001c800a080150504f4b880806d0d680064acf7d000aa1a8cfc000c058edc00049d9adc000eba61a000460a11fc00920a1650000415c58800120800ae75d20dc8036080543700f108801203fd5c0030,
  0x80377503b36c8144080009d08001850cfd1d004608000c108003550b01490060080354107ae68802a036b340078080060d0320ac80320a20a0001203c3d400403123cc00c826d0c400040803bf5036654801808005276dc7dc80260805ad3000c58801c03aad0002c12c628000a0c5f4c00260801d35022178800c08586a30002e0806c08001af34a878803a0804a8100d824802c0800a210252bc804808c624000a080024b02dee88080081aef10006888046080739f008c34807808003d72b4f64804808002cf0583ec824c01acdc0312081f89100009081ec081dd3d0008e8805c04960000ba08002590193f48016080a70f0005a08008581db0004808000251363c080e401fe0800060814f210002d4801c40a88c0032192430001c080138700598880320802807003944801602ca780014085567b0001a0809c0804be3015c28803422d940006e08018a7022484802a080094903b41080961e17cc01ea,
  0x803e8c0180080c065001dac8024da6d6c008c080011901142c80fc08001cf00890c803cdbc33403120800139150d78802e080775900681c821009317400da0f6d88000408298ff00009080a40809241000818800c08d8b0002a08889e70000a480280801bf700861c803e0808261005db0805808017cb00972080d80803ab706c8d081b208ab6fb000034804c0806ef9000894801408000e501134480460800061089ac0804206969c00369ccf3000b40801da70a34b8807407b400015c0812a0f0037488214068fa000541ba3980128c54aa8000608155fb002a9480460800c2f22d2b0800e0800c730020cc803c08004d5837c2c82ca111d480028081a02d0000a8800e080064169d67c801c08062db000b7c80b6055d18002a080349d006ecc80060800737037ca880347aa150001e77d26400960800047080006b23c2090006da6214002a281298000808cfa31000038847e6e87f402f0,
  0x8064490002708024609648002003cc08000a8bc374003e0800d79001118800a08021b507683c80420801ab90319e08066080160f1a2aac8054082382100063c802608001190848e0805826bbf001f8081e64d000a8080260877da900002c801002520c001aad0c200006080357d002594802a04c780000c080e801000ce8802e0803bff00a10480360800c11047ca0800e080028d007f0c805e08012b5000d38805c0a3790000a2966dc007208020e305224880a21a67240044080042d08004a900c07d01b40816f9d0001d480e64e7268008a08790b50000ac827418278401760807a230069b080ae1d926c0082080013305b830803c080ba2b006e58800603818400600800bc300189c803c080341300111c800e01a0f8004601f1f40026080009501e3e0802e05477400b0d1a10c00045890a40098080033701aa048034080025f7273a4808008c1f4003608004b10074c8802e,
  0x5302c0096080b9150009b8800604cf9c00240800b11030074803c0804e1d000cf480a6cbc550003e2cdcac000c057e44004608235450002708006080045532562c800230fe2000ca18e2a400e603c040030c0801ca304871884b008021c10017a880180800bc37ef12880060818b3f00025c800a08007cd0076c8801a08017b30068ec801e0481e80058882cd8002a029ff400500806553023ec480f40800a976a6d4c801a7c85a8001603e9dc0008074c0c00b2046638000c08006530168f0803c0803f6701e16880020817803000274800a08000670fcf00800c080309100fdf8805a08041f3006c24803012236400247a2bcc00060800e750031808006da34b400ea19aa60009610ca640024080009d080011b086485006208002590270688070081c871000258800c0801b37061470804e55071c002a080b683000180804807e6f0001a08080c9001e648016,
  0x1eada80036080483d001d5480c089803c003c5811dc0016028db800020800f950190fc800a080153721ed90800e49092400b40800b0365e7cc866c08008210d27348088080a24700015c803802b02400100801a170657fc802c080970f00137c802402df8c0052089d9cd0000308002790f840046080139f01ddc0801808a6ae9000090808608064db00202c80b4087485d0000348010081034f003c6c805630da30001209b0a40042054ec800ac082d9af0004b0802a6b37240048080032908868c800608000c5026520800c080153d003dc8801a05375c0070753bf402fa0b7e4005460800b7b00162c8002040030009a180000791e57c80980802029011c7480ae084c0f30001308040795a50004a0800463005c2c801008c010900006c806e0808ba900c560800a08285df0000cc802a08002595fbab880443c8690001e08052430013f4800c0316b4001208009353bdcf88072,
  0xb6becc001a40a9c0004e0822ef500007480160270d8000c1969e0005c083b33b00008880409890880054acf20000440d0c7800965e8db4000a08068e10004388044080151106ce908004080067f0108a8805c187ab000060801db300079480480800907006614802408044c90005cc81a8080019105da1483120800c892f36e8815e082c75300077c82f212be6800b40882f4f00009080260801c8b000d84804e080008903f62880ae07a3a4002a080065b0044a880100802fdb002418801e914c04004e0800097141f008038080b443000a30801c0801d090afba880060800dcd32e44c800e0af430003a1601ac00a46e81bc0018080013d1544e4808e34c128002007b9c8033c0343f0034690b34c013208000e9370080806cc16158003002f5080026080295d00121c80a608001eb2e5b1080f6080033707aae4803e0209a80016022a640032,
  0x8018b90070a8802808007ed0162d880080801b6b007688802208017950b1234800201f790009adc101c00140802d0706067c827a08006850c2820805018b840012406ce2800a40800de50100d080642cc268002008004e100377880160833b690006e4800208012bf07c7a880fa0810dd1001e8480420223800030080151f03a1a083ae078294004a2f3db0001e3a114c00cc06e494005208000e309b028802a08002dd5a6dbc801ac10af00048081516d000aa0828c08000ef00ec2880f2023a1c008a08d04e1000070801ead93a4000c02603c000405700c000e1e242800461725e4003012bb1400320801a35007eb8803004a8e8001e20d11c005208006790412088018069a38003c108ea0001e0804bbf02e254803201eec001a20c38f40182a7b498002e02a504014a6130f8045604dfdc00b4,
  0x1c8abc00260274a80340080050318970880fe10766c00160801cb707062080b408006a1144768800c3d15e000087382f0003a035454003208c4e3500003880ba01bc940364274b8400b608151750003b0800608054eb007b34801c080024b009a2c802028a79400280800239062fac80780804e1900c2c4802a1ecc1800262b62040012080077315fc58800c32947000340800e3b1000f880c00416e8015208001998a973c824001b7cc0066080065500cff8813e3058c4003408000c7034e54801e08071d100223880540803b9f00cc3080865f3aa4000408000ad336ec4804e029220005408011a52431688006080110b001194803c080df090056f4802608a998002e0f0bdc001a082eda7000208808e0800293008e14813408064f701cbec817e0c646801100810f3300222880540801aa71f1870800408033a3032e6880482b49e8001e08062dd007d1c8272,
  0x8257e0008c5411a8000a080025f0bbd4c80140259dc002467925c004612f10800aa18465400420803d3f005d20803a17148c00b608000ef7884808028080730d0004b081265beaec028a080114502179080400800377067cb081b8082bb610003a08214082a487000078803e0c1c91b00000480820802a650220088012028dac0002097690002e080014b08002810229ed008602b948001e08005c91440bc803045fb3c002806a37400620e0e58000407317000c80426e000dc080138b0015a8801a01fb7c00220801d9f12f7b080020802d1d000a948082045f780162080023b0f893481fa08007ed05f530801208123c003c10ab34006c1fa144001808734c00780f573400a0080572300465c801e0802363025aa0800608003cb433cbc804808000650bb86c80120803d37001fe0804a02e3f400a606e64000140817585002a088022,
  0x8011812b4a28801c2c0760007a080016f02d14c809a1b9a98002c084049b000220804e0803e2f0012ac80ccb8d37400ba095218b0000288162658b4405ce02f8c80002080145912a274800a0801a11001500801a080078d025d5c8066b5f4000028080017508001c902b11100e008e162b00007080040800a610039d88014a168c0002208060850109d4800c080019913a8748012659f40001a13c3840004083e9ed0003cc80ba08019ab0017d0805401a5080074080002f0b6e00802e08008f9012024801a02d0500034023958000202c354003c03a76c004e0e2670005a08073c100af9480be0ea54002461206e40678080a8c10033548012080006d08000a3c12721000208000df12ee5480520800599070ab8800208010af08a394801c0808909005ebc805015136c000c0e3d2c00180c7294002a0800a97003200800c026588000a0269dc001a096534900002080a0,
  0x6989400140806377008ec48018080f787000524803c0803623001bd4805e080617900eb98806208005d1093b0c855871791c004618e568003e0800f4d001aa4802a0d73a800420804f6700061c801008017b30126fc8018080040900b94c80aa0803d6f00727081ec07b1d800904bd1c800240800a1f5a4d30801608005b3007f5c80065bbb88003e0809085000334800c0802fed003664800a04cd70000c080d50b005c28802411b110000c080058123fd78800c08096d30005408090080229f032160812208004d5881c5c809a08014a1004788826a2f31540044d81fac003408132050005648234080017b0330b481ee0800c730d042080de943c8400a235b3a000460801f9d00b844800613e738001e0787ec001e08118270014d0800c08002ef0e7018804840c4e8007e08001af00c12c80383666bc00300801229003ab4801e0800cb9031ee0803008000b5026980803c08002d70a4b788018,
  0x8037f3000cb4800e0666f8000690bbac06fa080067f002508804a0dcb1c000408032e902301c805a335b98004a0814d7300019c814a08004eb015b00809435ad68006e01bfbc000a84d2a8003e0805e1b00b90c801008001150b84dc8048080082920a0e480020800c071de74880dc142e00007e081406f0002f4800c08010af00f30c800c08035510160a480625ac2b0003c0800101080020b0f9da9001e0801f1b00328c808ac6e6a801ea0e78dc001a080b8b7000f40801c122508004e026a0c007a050468006c0801867008a2081ba08000c701bd7481c4034acc001c08009ef0087248114080033b04962c8020080484700ad0c81de080b56f0002b8813a0ed37c001e020b88003c0800fb500166080466a61dc0030080052942c62480f008000b347e0148048092c4c006018549c008c664ab4004c03a7f400080803d97008254802810f3d400c0,
  0x351d3400f6080026b180d60815a080047f137ff481ac08003cb06842c802230879000481320c0004e0800577003324802a080004f08001a50789f10038100003d158ba0815c08000ef039578806008010bb27ae58801cd619d0003cb49258000c027a20001808001b7076350800e1b4894006408001370131048044b8d65c002208593810000c080c80812ea7002cf08222025e04007808000e503df04810601a7f0003c0402780326071c2c0066a8c0a000b8080107b00141081020341040030080033718d74c8066081a2eb0018c080da291a6c000c080033b01daf4800c0800e4b57d9ac801e0807a9b0012e0802e082a2cf00030c80080801f7b0696dc8090088b1ad00001c80340802e03004f2c801e08064db000270801ea04e44001a08001b7080028100eb010090095f2000280800ab5950e5080540800097080015d4eb8c900720801543098d9c80320804bbf0357e0806408066b50015d8802ab490840078,
  0x264840001e1317fc003008b2a2100008480840800223006abc811c08011810a98d4808e0809c2b004e4881408ea7380048bbeb1800706f1ed800541540b000f60806fbf0016ec806803f0bc00540510c400468f0dc000560cb9f2b00000482e0080850d0011dc80b0090a9c01300973d9b00000c810811fb44000c3f64d4000208000a7080016f0393090048019f880010c65d1800080800c8300a4088066284dbc006c01acbc002a069410049c08005c900b2988012096a2c003208574ed00007080180801d39008cc0800a080164500777c8006039ba0012c147a6800180efd1801640352d001240800097022b78803221307c00040811ecd0039848008080156b0d8544802405f20c005485a92c002806a22400420b0808006e0811aef0021ec802a080700f01736880ea1dd7ac006a0420900332,
  0x8011470015c080ec0829e330002a8801c080065308006b9003d51000e08004250fc07c8010579d2c000604f278000e3db8cc00180800b0300378480760800e71014af0802c656d68004c0800d550639c081d6085626300008c80306bc594002e080026b6fe17880380809d270001b8805e0648e4004e0b48d001e2084c60900031c80580802e7f00701480480700d400121bed18000c0ab330009209671c0070080005305fa248050080103d12a03c809c55fc04002808003b31229ac80500bd5f5f000004800c08036e9000cbc8012080011501a43880641b8700000236ff7400b408025d90007948202083b97700057080140801cf300090880cc35eaf0007e1ca35c043c5bbd2c000e080025f08002dd042ac100524806cc00ce080788b001400801e1c429c00fa080006d08007cf023cd1000c03f19800d8080762d000588800e0315d4000c3866b40006082634b0002088004,
  0x302d7800127d8254003e4a26b80036080759d00b60c80cc08008c3015f1c8006177518007c8d9840009c0803f3b034c68802a03168c00aeb559d801a04d2df80372c18a940070080011902be3c80240827c9d0001a48044159004000401b7d40074087afa500004480520801b9d0086108018080041901e84080065baa54005a0800047045600809812281000761f1f94000c38e9bc0098268844001002d03c00540803871017cf480300d071c000802a01c001210c5400052187fa40012081d7f7000858803e0800653003d5480d6253a70014012bef0000a077afc00540802d1d02d89480c810000595463a4802a080007f02e9f0805205b6a4010a088508024408ba80900009082fc25e3f8006a17d894000c08029a101755c803608009710527a080a433aa38002208032d10022bc802a,
  0x8001a3041010800608001a56dc5e4800208132670013608022099068d00000c800e080876b0094008042d38b2c001c6209f4003e74b7c80024080087128ac80859a084d27f00007c837e08041f9016330803408000890c6b88808408008a500216080140803c71015698801e08013271f0094802a080062f00e968802e08018b9023d0c800c26a8ac00600804fbb013a048006042588004e080444b0450ccc03010001610c27cc80088d35a4001009afbbb00000c806c0802eb1013f2c80202f824c002808016b503075c8018082fa3700006c80143721c400365e4870005801e96000a4080023300fd888102080051b11fd3481540801723001c2c800808b06a7000064864836998c015003a09c00180e49ec001008007db009c8480126fd158005c0800c41215680804c2a3ac8000c08027d101d250801208000590800329078a15004e728d30002c0800f530096988028080020b0201d880980800c250012388028,
  0x50e1b000e808001c90100e081200670e0001a3e5e4c000608001cdb124208064080024b0da59880020314b400580809ce300731480540802fdd00bcf48024035cdc000c0a33d4005a1565e801223249a4004e551978000c234e3001c2094414003c0f9a1c00120821445000af080523000003973e24c04e08006f7460d70808642eaa4002e08120770014288018080179b001458806008004c11621c88068232f8800be21e25c014606662000fc313b38034608008c306abe4814060b33c00160801e6d0e2dd0802a17da4400ae080025f7e5a0080360800251017b44804808016750031a4813a080c0650026308024144428002808010a3005718806c42c7e000604df220001e080ada5005034801805b584003c080386f000b4c8038083a85f0000f4802a022a380066c03344008408070630019c4801c0df4c4001e,
  0x800bcf61ad78801e24732c007a08006f103e7e88052542c040056080008308002a501bd29001204990c0064341acc005a3544c8000608055fd00b6f4800e0801ae309e5608010309b40000808005090abcd0804621909c00bc08019b1006d4c83a208033d3022da88016080147105cba4804e08000a708000c5105ae1400e83ba9c00a80d9ec400580803d190003fc80540f4134000e020540001011b920006008000fb045060817a08037a3025ee4800608004635c1ba08384083f5350000a8800eccf8fc003618ee90003a081c3c900083480020815c79001c88802808006410a20d8801208003d10246e480540801997059034806208b598007808028f7001d0880d81747b801b00800029088388800a082356f000a14805a080006d080047f0476d10032218554003a02a1f8010a0808425001cc480103f1344000c0803d2101d82c801203bcb8006c08005ad06a6508386080040704b2e4808a,
  0xa627000700812ccb0001b08042276edc001e0800d210360f0802a0800aed016ddc803c080013d0f936c80260806ae1003ad88006080abd700250480ae296930006097219000580800137031e00802ab50ca4004402b72401a40ae9dc0082655ea801280c4f48004c3ef5b000540802419006f788050080bff30048e8837004d44802221c2b64001808010af002eec8002080a5530019f08028080033502df0080020801f9104b97c8058080003b080004f05df0d004a0810f57000ae88058081210f002e98802a0800d8d0531e48042281a9000202764d0001c0804a89006c48802608f62c0006080068301dd20801e080a649000404807c080008308003b901f3a5008ccfade4037001f074002c0a66ac001e3684a000300802ff9005b408058083b5d900015080680805d550014c0830c2f10b8002808746290000a8801408011a700193080f6080016103529c804c08042070003e48042,
  0x2e717c004078f81c00720d65f000d407c6b802580a682e5000008801c08051350004e08012a61904005008006a10025e4800a08018f501489880b60245b4007006a08c003006fad4001a02b02800820801b7f0edb7c800c091a80b00003c802c0802c230ae82c81da08017ff0068c0817218e61c00900800c315924c4800616f0b00032080c43700946c802e08002dd01323080540804b6d003f78805408039e501962081044eb828001678e79c003c100000d0800059a449fd00ce02145801c608011a70b7a8c80ae080a6cd000ed0803208003370075348016080169f004ce0818608191d700065480540807633001e54803043dc4c005c0857a5100004c8018d3aa74000c08b7e27000014803601bce0003008003fd009200831e0800e6b00556482b013da24001a08214b5000170801c082563f0001388026080410900b4148022080281b024528801ad76dc400160815bd100046880bc,
  0x80150b000ae880280800de50026b8803808004c7003d78800c1f414001a80810cd50005d0815c080064d042d08801a9d7f54003c025444000c56f6bc00d201a1d0001808079d90027e0800a080170f02766c80240800133023fdc800208025430061c0806c165aa80054ba0d4002707fb0e00090082438f000340806c041668018607b05c00225f2518001206b3c40030080089f00a794801202f3d0000e080991f000eb4800a0801ec500e340806c066648000202422401920800f4d3617c080d0080038f00c720802403e1a8000c08009c71845c08078104eb0001e5aeb8c001e0800185425388803c20000052caba0811003fbc000f60d138c00d8c7831c0298080b6db00075c812e08013451b398881c20811bfd0002bc80460e99580030081aee7000678800608029830210cc804a0807195002ed880a643190400060809ac3000870800e,
  0x6dbd3800b40509d00080080035f006ef0801e70c0c4019020ef2c00720c9150014481a938000e08011691e84ec80de3cd5d0003c0802e33016d4880240815b1d000af0802a081012f0029e48010080a1c300c11480fe01d320001e0805afb001d0c80120800377009b00804608006cd10818c80f2a539100348382a00014808080d70002d0800c08019ed0409f88008025eb800160800269060114807408599b300004480101110e400560800097c01c78806c08009430f4e508172c4dbec00ea080adf300c1c88044105590005a02e39c003a0e4258002c094a30000c0800c2f001cb880543a65700040080fcb5004a70805a0800dd357b4cc811008013d5000c4c81000800f431f7fac80c008015b52edd9c84440801de1049d64806c0804bb30016ec804e08004a9491c40800e08008bd0b4aac805e01c0680020080009d08002c5089559001e0898dc00041624bc0026,
  0x80051500a1c08016c275f40030080050b016b24803c083421d0002648038bed84c00603a631c00368a562000e25ad674002a081731100154880600c7ff8003608124cf00078c802a0800653089b08800e08009eb86c86c8160080413f001c5c814c08025ab001124801208000e3080023b0185b1005208012df2352cc803e1eee90002205b9ec005c27662c01080835ee50003a485e227128000702360a0003c08003e5b61288803208014e7089aa4801c080044500837c80260800d133a874080040829a970007c8805c080289f0cd480805a0469ac00040e3004004208000710252c08024742818002c079420004c01ed98003008e64ef000018802419cfe0001a081b2a70008848012a7cb48000a25d0f400ea1d32200008397b5000c60ea794006602663800be0801da512422483b40807f8700060c80240800167080034701233d00500a5cac012a,
  0x4b250008a3dbbb400520800191277578801a3dd4d400660cda3801b408007f70088b0803204e29c00b8080015b0800329025e850116028c3001981a1ca0002208014cb00663c80320852e3d0001788016080024b1ce8f480f801b0a403720800d8d0348e8801c3bdd80004e08001c103a41c805c03579400a608001c9008820802a019adc002a01e588003862a3e8002802ee1800020807e6b00026c802805f76c005408000890c0a148006080591700177080b60a022c029a080b173000770800c9ab0280016112f8c00a8080020902001c80123a4dd80018a17ca8004e21375c0012026f28007a92a20c0022aed110006e61ae6c00ee080b9d10004f8818808017b9026888825615d2fc01e80703dc001608792b90001808012ced54c002c08013bb02dff4805808002e700cce480600812f9b00429c80aa,
  0x800371034120805a08007bb0080d48048080c59f00021480120c956800465593bc000cb377ec001a0803f79003fe0800a0803feb011cac805c20770400c032e5140604a8b2d4002a08004437b49088030092aa8002ac71d54004a08f05000060812491000374805e3ef538002c02147000d06144f000440b3e9e30000088070080011900dea88102080ab8900018c80560800b3f02234880600d26b8002810c098005405a120001808006fb023b50805c081b00b0010b8805e08067790004448026837530004c08008db0056e8801a369b54000a0501f000560801105020f6c803653be88013e0229dc01b6651fd002e8459d00028608047ed018eac80540800da300b0dc805608055ed0339a080180483b0002e02f18400a808011ef0061a4803c0800eef0ff3e48024084b6970000fc801234caa00078080cff1000db08020,
  0x314c8002a080513500992c801e02afc8001c702900002008010b10f574080940484980006025a4c005a0bd5580042030324010e0885d80284967ed0038a080122b01030c802e08001f30279c08072081d2790004d480c20800049574c1880101961e80044043db000941d6c58000208226b70001c4802a026b90000620cefc0052078d80008008007eb038680804e080028d319d3c802413679c00460805d4f00063080180800b8db4dc20805c10f658003408008210fbc40800c084e26b00004880260ecdf400c40800c955f10b483240800119080012501b48d043444386c0070085c140078080008308001610b025d001208376550004508002080f911000334803008010a300173c80784ba61c005201c27800d2059c7c00800801253019354805e023b98001408074fb0081508024081e0530008f88052080312d013d1c80306473940002,
  0x800593072260815681199c01540803d1f0154148020039c64005a0803ca7000cc88016a887cc000e08034f100c910802e080012502fb8c80380305d40202d78c800314019ef800520dc20c0012cc6c900132038f34003e0803c6b065810803608005992f78b4802808005650039fc80620740b0001c0810049001ba8805c08aa995000040801c0806bdb008868800e042a2400ee91e0f0007401ee980070035ef800bc080327b0039b080ae22e014004619c48800d80c5d48003e03ce9c032201e798015208025b10109dc808e080370301441880480984d800ba092801700003c815e080772d007af8801808001330852f880425ea02400640803761006edc801808000e900f32480960416a0002c01a69800060802b7b002c6c80420354080004080cc2300099080540605e8001a08e9b6900004c802410471c00a2,
  0x8001f712d40c854c0800b7b00160480363102f8004e080170f00b93c800c08009a30417dc8012080747b012d408028040bf000847ed87800120800c9d4687148044172bec00400800115059e7480b4044c1c0006080016f018258809c0215d0008c05cbd80006080061700b0cc80280803bf5000a1480320806ae70141b880840800449003b3080be42b28c0006037c9800420800dd300543c8006080160f00a398800c02c28000740803599007d48806a080050b0219cc804a08030b90008308040080010f0616b0801e4642d4003e080123105a4b8815408002519867908014117988013008000950218e880240803b45000d808060cb5d4001920889a4018e08002c548148082b2080008b0217dcc0d614f6d0001408b5b2f0000588058080587b000318803c0835f8d0002a0803c063f18000602496c001e081363f00066080740ab67d5000008803601e904001e080024b3881908078,
  0x80082921e7d082c20c3534002c2a9aac001001ba8c001811d4bc004894c53c0026080009d080032b06671900600800d690021888004080034707e48080ce0804e79001f948060081497d0001cc804e080275300143880be07ea7400ae0262b0003208083dd00022c80b4080dcb5000904803a072e70000e08000df080092f011e9d000660ee88001c02343000aa2439c400240800d018c174c802813203c00f6080118d001c988120081d6e70000a882b406fa900070d35c900326080004315c2cc80060803daf0014d8800a0801625000d448018080363501bccc80d2962190018609710400140807d4500022c8016022830003c08000a72edf88802c0823d3d000f40809c1a4848000a9a7e8c001e0801ad50e422880085f22080024080f0d9000920800a0818a49000e1c800e08069f7000cb0807c98e548001409e3fe500001080a808038c9000dc080400273c00152,
  0x80e70d000174802608017e900bb30805428d30800241414a000700815f91000a80802a0800dcd534c8480bc0ccea4021403e37c01f2080052700d158803008038d5005118805406d0e0003c552ca800140328000060080002b0724c080042a6d08002c1b5360015a06315c013408013af003c34808a49aa700054080006702cf78800a02400c0026081def3000868805a0800029144f148052100003b598470809c081ce610017e8804491559000e8080089b5274c080622c00bc000c08005db0229ac800453a7a4000621db300012081ef6b00008481949feeac000a28869003440525b8000608cc38b00005c804002dfcc002a080ec1b000168800c22ec90004e031ca4000e0817d1100090880ee081ebc900072c82c4080061f130bb4804492a094000608004c102024080d85ed3500064100006b970338800e0800137286f8480ae,
  0x8062db007244807e163708000c989f20006a14b2b4000e0213d000840800a670042988006080041b0b0a0480281055f40020280cac00fa082e8a90000d8840e08512b700030c815e080004f08003f504d801001ec15bec0076080023b057168813a24f2e4001e081f3490001a8800a080241704ca648020084d5db000034800608005990fbc98805a08601b10000dc800a0801bc500690080309d6560005ab7ad1c006e08032e901d23080dc03b5f8007808091bd00367880b60803b03001324800c0e5fac0028080132726fe14801e4800480032080a5e30002cc8034081154f00048c82420801d9f001b3883945dfae001be0204d40012080188f009140802a08004cd00499c80c6080e0030009e08034136c98000e58a8b4001e0809445000b60802e67b1d4002408002f503e814802a0803775010b7880560800b9b002e0c804c0802629086064804e01a208006628fddc0030,
  0x8012bf0bb2108016080615b00adc48014080298f000afc8012090268000a0802777003354802c340024001208034c901bbc88024aac1a002940801145002b1882a408020110b9fd080500800469009530803a08012710d2534807a0483980022027fb4001e03ae48005037b398006604072c018008004ff009884806a0800aed004218801208003970202448020080329f000a64800a0800f95000ff08014080021d38f8d880ac2de0700038238f40002e0800f470020f480c62a3228000842dee80040080af43003288802617d5d400940802333000d5c83ce0b24c53000008846608632a700003c803608064c101aa008018026b50005c080351d000de880120bc7433000004804208039b3008bd0802208052c3001b54802c03a93c002e490ab80002080433901381c803c081244b0001048022093e28004208011fb002e2c806e0801ab90052a8803a019b9c00242f66f40014,
  0x8009890a1a30804a09ad5c001e3533200010080143b0a074081e80754f005bc93244800145c66b0007008140d10001b0800c080127d003678808c085588b0001c0803a3ab294001e0800cfb005b50801a080032b00edd48016080003b0800065bd3d510008081174f0002e0802a1ffb1c00481a03e4008208035ef003be8800808000c50d1588801808003f5054968801e083b10b00025c801275b8e800660b0954005a0379e8006468193000967f0eb40006159708005a0877c9300003c802a077190000608043af00153c80c00800a8100c33c8462028a4001740830ce50003d88092084d1370001f4806408003b920781c81586ca6e400ee172ce0002024a660006008049df001ea0800a0811a3d002724809008ab4e5000054801e231b1000441e4d18001008010f300529880c824cb180016080010d8ca384800e7016500018969bc00048,
  0x894b4000060800a1300243c80380830d9700006480a80804ea100c34c8136080052f06aae8813a087f6c900005c81c001a16c0032037eb000120ce92400360806c3100022083ae080031d0fb3d48204080149f0d36e4804e0801181002b608004029088000c080ca75002a0080068777c40014080132700d0ac8076089f25100006080420800cf105eaf480064d62500018080049309bd60802408003fd004f38802c0805c09000f80802e0801591013524817c0800eef0012d481ec08023c90014ec803408002952e829480120808153003eb88060080123100a818800e2f31bc000a077e38003c0784e0005c08002a1009848802e8c1c0c00260885a23000100809c080262701e2c8800a01aa84001208000e30ccff08048236700002603adfc0094080276b01200c80bc06ba7c008408001af00c88c80d0087bc4010a08037df03492880940484b000301003b0001201ba74007e,
  0x1538b8008008035a10346e88052080a3e5004a04801e0828d8001e027bf4001a08002590073b880ba08003d71fa834805a0801aff0068f080303ef3b00034080430f0030a8825e0800577004bb4825a0cf1a8003408224770000908036104e2c003c0802c2f004a7c801a85ce58015408e950002401ccc801d662eef4000c686be4000a0806da50027f080140800347978a5880dc0e5ef0003e1441340012886af0001208155e3001cfc80b408007cf00bfa4801608049e7005fe8807408003f59343908064140148002a100011502342480360801acf00991880260c40b402e608002f908006bb00513101be08004e100f5b480b80800b297dbd1c818206e3200124234c78001e08050a1003a14801208002a1379b7880862d5854005a4e1b8800c4078a5000440820755000308806608004810435bc804001ad840018080042516827c8090080067914304c8006,
  0x804bbb0389f4803032f754010e080027711ffb88062024c3402261008d8001e1595640086101a70003a0a4c640024c4aba4003e0800e6b001bf880040800d8503f2d0801a080015102420c8018035cfc0130080672701041c800c052c74001e01a47800bc0c874000a0059d00017495dbe800328cc92c00be08024fb001068808c0803e000e488fc580006080443f01fa5c8010081f8250007bc8120cac944007e08019c70ad130815e080050b059b4c808a0800ce31bce6080a00801381005b208002080474d0007dc804c080235101c8cc80300802db5001d64800202e9a0002808018b300e010808c08c46db0000288162080576100190c825c080191b001b9c804208002410800371014569008c0803901003320801008025e1015540803c0e4f48005c0803d8505de90826e11454c00923630d0004e080024163bb9c8088400a1c020c082cc350004648022,
  0x8018f5008dfc801a5b6c7801300800191080085100b5c90018080359b03a0f8805a08107ef000264808a1d3fd0014c080349d019a48828014689802902ba788028c3760e001ee06a9e40036080134301bb68800408005c90d1a30801a08072d9001c64800c081a69300008c80722b6ee0000408011690d01e8802416ec30001e080008302262c801e080f2330003a880180844cb10000a88020081c2250004d8802a0801d3f18a6ac800631023800dc01d1300096131a540036c949680012084844b00030c80c0100001f3addcc809e0800a810429c880541ce6b002e2080641501d55481143c731c00540817a1d00011c8474086998f00007c800c0224bc002e080000d08000252a30010014080052929f6a8800a045f9c0030021a1400020800047404f208022080b53f001fbc80600a592400960801979023af0805005af500064080875b00d7288030025d580014029b40002e,
  0x2b5a80132083045100023480f008003a902b89c80200802c930022c4801e28e30800dc0452400086080d4a5004f7c819002e0bc00440801a69000aac803a080018d0800301052879025a08001e70f7784800a080ef4d0003f0804408009590722188016080144d00366c803c2622840032084d40000a791994007e083550001808002a1012900803e8fda8400400800f7f1403f480e6080041b29991880240927ed900001080780803c0d0083008042080003d083d4c80180801ac904015c8058080177b018f548050080056506580c81f2080014b02942880a008232a5000078803c0802c1701e5a080681e3a30024a101a6c00808c6ac4007020d12c0014022b8c000c080007f044fa4802a0825ef10000e880d2034204002e0800ed50037c8800c08013af00525080144dfe880006080a43b0064c480700800d8d001464801820625c00081bf5d4001206213800b209dc44012c,
  0x8dc7e00084083602b000108801809cd31d000018802408000a3015a208006080017b00d0d4802608018c70022e88006080042707ef64809c01e80c001c1598dc009208000e3040bb8801c08028d9006210800c05f2680086080085f209b3c8258087845700019c8028080015102283c802c080ce7d0023ec860c08001bb03c17c80963c1bd000a00800281009150806642b6f400500861de700005c80160800593005bf880080820699000ab8801c454a70006208003cb83de4480220a11d800600802fe7000df880020804ecd00409c801c083715d0000e48006180002f19cec0801208015370268bc80421151b800322e22d4021c215cfc016008036cd001c5c803c08094670031ec800c080565d004a348008080bd4f002bac805271ec98000608036bb00845480608c30040012b14968000808002f501b1488028080005908000df93faf9005c080a289004250803a36e7b4001408b148d00001480220b29b0006c,
  0x64218003e3981440004022cbc00240800745090a8c80123e9b98003008d3325000078800c08039bf00312080961efe64000c0800577014844805a0802353003ca8801a0800d5504504c800a0bb260002a080010d01104c802a08008f902daf880861210340016080006bd02780800e21deec004c086b5f700003c8020028714003c2a683c011a1a85a001a2082c85100024c81aa0801b83137bc882223702fc00ec7c011400be080011b01a6d0800e080285d00899c800612581800466104f4002c523cb4001202bb8000102dcd20001a08d4a9500004480041aa21c002a08010a3500190803cc0280800780d8f180066080044901335c8242080025911bb38803686f4ec00300833e9900007c801008bb9f7000024806e20f9f001a4083136d00069882ca080229f004e448336076e98004c0800f433756908036084c72700006c8012,
  0x4b0e9400a808018c70020dc8002080bc03000ca0804e089b1cb0000a4801c02010c0014080107b00df84804608661ab000078802a0802cb30006b4801474d20c00160350d00038080085f00d48080a2080440900467c800c081150900442c8060080120d01a23486480800c25027e6c800c08c638f0000148022089d73b000048801a08008a5002c24800c9eeacc000c2de47c008219ecf0011408000e51631b8801e08000d302538c807208005510681a8802608006550037c48070069edc013a01fcb8000c0800b3f0030708018093860007202ae8c0028080007f0f4ee4801495c4ec0024080060d09e54c8022080035504ca288060a3bdc800180800ce5001f9880320885c40004081423d00015c801208014e70016f880360800ffb4db17c80740a111c0028080254f000ec480c20578b003d80873cc300002082b20a8a54004c49635c003617209800060280740012,
  0x8000bf01ea14800e08008e92c18808006080570500454c808208012791268d08014acc5380036036d2400780d583c01ae08007370052b081ca0403340138085ee7700016c80060800dd3011080805203656400ce50e04000820803a0300471c801e080baf1006300802032f1400066080015d00c0d4811e08018370010c8805008008c3c65ed88052267f3c003c08003f50a4754804806567c00120854f5300007880020f3eb4009c108224002213be280020069218004e08002f903a51c817a0a07f80036080040700fcac814e38cd30002c01e1d8029201d664016a038b6000e203207c008c08000a703aea4804208021fb0013c0800644627c005e336e58001804d778002078183800280d0ea801862ce584009e080587b001030802203f86400300801a3f1ef4ec806653460001d608003f563a84c8070,
  0x46f940036083308f00009880dc57c3f000481f48e000500812a73001d00809a0809c35003b3480060804645000e4081e808005cf0cc49080067c891c004008001af053b14801a219e30002e028fd4001851951c00ae08005b32cf568816e08012af00392480de08004a9386fd0800808055e70133a0803c146918006008000e504bba8803c3c205003000963b17000010833cd915e8006c08149e10010a08010a68480001808003e5021ab080600802cad076410806c08006c5003168800c0800b570016e0800808015cd0015b080480803029000700809a0800b11009d2c8014081bc130006648084db2c0c01e40806fe90030b48042089716b0000f0807a086952700003480a0a3674c004e0802ecd00078080125ffa0c004808185e10024cc8050423ac4000a442c08001e0800cb356a414803608030d101893080aa1830f403460807b770006308122080017b08002a500e8250046170dc00012,
  0xeb994004e087bfad0001188030193058005a080cc8900640c800c05c65c001e78d700004e080018500fe3c80be0803bff012558806003958801dc0800b292983308136291fe4006c9509f4001e0d1f70003811fc80003608019ed01139c80d202dfd000820800de519686c80ce0264700126080033d0c2494800402a2f4007e0800ce3426780800c08000c136bc58803c03e8500096080469d0076d480020800175080076100bb41000607e704005a08085d500760080a2120a0c003408040250006b4806011124c002a08001070675c0807a08046130205c481a469094400ba133a50027c7694a80076093cc6f00000c806008001a35985fc802008018d1231f2c825008011f50012e48006080c3d10006008002080ebc1001ff480521b89b8002475fbd0000c838308000c0800bb7015d20809c079b780056080026b2b331c803a08c9353000018801a,
  0x8297590003a482b0050c94003092f034002c2dc554001208017e100098880720802eb108435c803003c59c008208013ff23c1608080080a7d7000820800a080032900a01480aa0800a7f0af34880b801d7a8010a0801feb0011bc801e0801e8f00c7d8800a080501b02c9ac80300800469032b5c8020103e5c001c08023dd00161480560800779492c20807c0800b6f016038803802ac5800100bdd0800440abd3000180366e000ac047fe805be08009896bb704817a08000250f8da8801e03c57c001402869c0024184664003608019790068c0803a08003d10ab9b480b6080d4b1000520800c0809ac30016e88030080375d0096e8802808006a100d9388012080088302f63480b630bea80030082a7a9000208805a22615400120800295115b508054080169f04e388800c08080ab003550805e0805a7f019a7c800e0801ac901ebf8800a080051500672c800802d80c003a29eb60000e,
  0x8e474001e3f9220004cd8e6b800de080605f019a34812c08002dd0080c482460a3a28003608244d5000144803c080223900249c81c8200e140050082153500074c8018a814ec00040802a5f000f24800852655c0078081b4d90007e48016108570002408002e702b308807a0802ec107a7c480ac7a331c01d460eeec00a4713efc005402b2c40024087004000602a0d0001208015c1001d8480060807ef10002c08006090394017a23204000882b2f30001a1ac4bc001208049550004b88010085dce3000048804408123eb0001f080600807a150060b080642fb7580038cfbdc800b808011ef000e58801a08029e905674c80b41b7cdc0184027c9c0014080313900267480420abe48001608023591081148012d7fe98000e0800923022d5480160801d09001e6081e80a05a7d000010800a7d2d4c002a0801813068c888242,
  0x533a000540807f63002208812210e45403060800841125ba8802408006ad4206e0816e08a862300007481540800d0f8d69e4802c08014cb002f54804001aa6c008a08138430002d0801e0804c010003fc801e080135d002418800e08001df019d8c802e080045d004b0080c002808000f008044ab02a5a080080806a87000eb080b201cd1c005a0802e7f0a50a88006be3a7c00c208008231a8778801602e914005c059e4c0088080018558e7bc821e080b069005e88817a0803e29040e1c8022080130701e1808048080002908c610801411b6a800820800af10171cc81fa0803b450126b081660806bff001ee48056052178003c2b7ce0009408112390024788014065f3000160826dd700006c804e09d1557000018808c2671f0015c0801b2f132658801808409f9000068804008009e323cb08810801f968003808009f52e958880060800a7b084e848022110d18002c20fd2000160e1c84008c,
  0x8d04c300003c836608000b50b3d3081860eff4c00260460a800340b1f30002a0802ee700069c803c08052b1000984801402001400240800a3967a9548010c38574002604f2f8002a4edf1c003c01a3bc002407c22c005a0804511007d00800c2535e800280801511003d9880380675b80036081289b0001b480247ad5e4016008098e3005334802a0800347237a2080925b259c002a0956917000028807228dfcc01a20800b8d04a1c0803808b2d002528bfa0c02bc08002a1c6725480d408a194003c080014b04238c8010080c7ff000384800806196c0016082502d0003488014080622700c35080040b04180006512ebc00961464f000cc0495180186099cf8700000c801ed8ae900008080007108004ff0348e1002808000d308001150a3951004408002c5080036d01ecf90040080d2c70011888018080698300ac98801408002a13cdcd08078080006708000e3120a410010,
  0x801df50008cc80a00468b4012808031db000fdc81a822b06c04e002dd1400301dcbbc00020b8b88003a086a5670000b480260804903000b08801008000e909be68801403c95000060800d211ec79c8084490f9c0076080068508007c300267100bc08077e10032988010080189b01264880c6499adc002401bd440068080526100212c8066080576d013ce880100441d800020495ec000a13683000262d23140154080065502d5dc81e203bf68017a080074b02fbac846e0808771008a28801808028bb00cfe8808e058b2400140499e400129b9230001608000495ae8bc81082f39dc000e5f82880064080026900fb70800c080010f08001a50226c9000c14a6c0005008d086b000020806414a828000c100001d0800089177e410014080138700335880120800dfd30951480300800cbb0105a480040807b3700888c82b808001a34a022c800c080edf50009e4827c06a8fc0048,
  0x814a95000438806c080002508005ab0e1991001e44de7c0038080017b080018500caad0030651c2c006008002870060ac8016025e18004808001eb26d43880140800b1b002f20802e080058f00f3e4804a080463d005630800a040b5400120802f2701a0b88002081195300136480820b47b0008c08111830052d8801c08002e73f0a20803e62c15c01cc08020ab098a84807e6f0570007413641800880260e8017a716afc0432d6c140002402eb7800480800dbd01a92880720807f3d0027cc8026080003507ffb8800611ac8c004cad9a840044071efc003003f6ec0018080509f0017b4805430a57c000c2d562c00040729e4000e0800115080056500f069003406c930008c08000b3080011b05264900849ad050004808012470dd780800a055ddc001408025d901d914804e080142f01a7b88048597e380036080949f002ac4804c08004cd027474804a03cb800042,
  0x8478730000f082b40800827347ea8817214c5a4008c03745c00120800dcd08207880040800083036c00804e026e8c00420800b2d006ba08002080006b3996948016234ff0000224786400b80810a7b003f548096075ff00002080473900a064815635d0a00096080025708006230109ad00e2080094303baf0816a080083300411480fa080031327e0e8800e49bc6400580802ec3011d6c804e0800293030fc0803e022534002a0800119011cf080040bd228001493cbc0009008001d300af60801608016eb002c9480800a1bc4002e0814c6f001788800204b67c00162346180044080028d08005db0065e1013055788004a0080023b03544083d8081098b000170800c0801bd1001258809c08006df2077408016080a0fd002d84800c0804b4902328c80320e3e7800220227ac00864e6188001008db2ad0000188006080159703e46c807808275d1000aa480124335d80024080017f7f86c0c00c,
  0x60a1400480cc9b400421608f0005c033778006c080cd9f00046080ae21d33c001c0b006400d8081a08300027c800e080085100bf80805ad8d714009c028e7c007e114418001c080025101f9e0800608000c7039a14800203f4d00034080011b015d0880300800f4d255af880440c7f00009016996006b8080eb610026d0817a08075eb000654800809e894008e0802a0102a990806808003df4eda80801e28e4e4000a0804ce100033080269f42d4005a08002813b4cb0800a1150a4001207b4f80072080217d006084801a2cf060005e07f4ac0012080103f072c00806e080aee30013e4802e08003a92af8e880740800b3f004ea080420804c7f011e7c800408001eb10923c80a408006d3033364800a1cee5800361e8c3400f808038530010cc813008128a50000cc803c0834ea7000324802608102bf005b48806a1fe0cc011c23bdcc00ee,
  0x2918b80032081937900031c80100802f09004fa480900a67f400240c221400240f2ae400c6080045d14815880b4088ec000240437e8000e0826c470005fc807809a59a300001c808e080059923d3908140080051b02c6f08154081f16f00007880800820a41001588802a081b08b0000dc80400800313035424823a0800455011fa0812608880d5000114811c022954001e076e200058080032b3b6cd080080801f750074608028af7a9001c40800269019438807208010c904483c80a808560110001e48096080963b000508800c01faf0001006cb100054080e23d0001f8806c080006b064cb0808408009f500226880360801ead0317c480980800593004eac802819b5f4005c0800c2535824c807063147c01640800b9b0033a4844a03cd58002807fed80006124ac40042081d4730007f8805408001cd1758008018080a4f30008d080063afcd400620807591019100806a0249240054,
  0x801ca300093c800278c50800360800269d755f4810210fbc8007008013c308af788176aef0940586246570006c080083302f9b880a40c6490001248ef0c002e080010f332eb080025c510c001e0603b0006408010c9022d588084058bc000de03f81c00ae02620800020b98340030080a53b00997c8034080079d25911c802a08000432e8618802402a540000208030df001aa4806c02b114013c2b6d7c00ae0804a890009f081b808008690039e0800a08059990138b4805421c5c4016402c2b400060804a5d003490805a08ee55300002c803008003fb01e31480ca311f880008080023b0229b880462c646c0110132a0c023a0227d801d2042d7400ea0dd34000082efcd000fa05a5f400020b6068000a080666100c4bc802c7814a400a2080006d3750288022080254300ba6c8038080033d0f7d8c8076,
  0x1183ec0140080933d0001e48084038fcc0034c97884000c0e20d400380801655029c5c80e4225dcc00de080acf9006c98826a08006fb05c90c80de0806fd7000208801e0800dbd7e28cc803402cd8400380adbe400420804723014390804c082920900007880441cf670003404a808009608011590229d480480690cc00483967a40078080044508005c9003b650488be165400a608000711477b0804a291334002e08007d3005dc0805c08192d30005d88028ce5d28001408000ef02fa1080340801499044808801a88d114001808066d10005d4801c0803e410007d4803c0956d8100000c8228124584014608029470108388034107310000266b6d4004202feb8001e2b5f5c001e08000c7ab86f0801c080269f040e1880480d987800a20801949016b3c800608ccf11000018803201bd0c00220e91f00050030e50004ebf5cfc010c,
  0x8003d713ee3080300800f0b01769080460b157c001a08005db77c8d080185410c0002a03dff4006408d4ec100003c803c0800595003444810e02d69000265f56240010079b0c006c31812c001a03495800ba0c3124016608026ef057b8880122836ec003e080077302559880d276d8fc006a08002412f99408018336e10002a5e701c008608001395c4bb080180815ba1000380803c081700b0005f881fe0800751004c0c81c00864b9b00003c8032282aa8000a08a534007a35e820006608a471100001c8096081567f000368803c08008ef0044b08046240f24000e27443800040803ec50006008078281f7000ba096c46500000c80ce080058103c2008012080a0330002ec819006945c00f8080b4b50002e48028530a84003647aed00024087a5e1000078803e0982dc00520807895000498803640b48c004a024b98015a,
  0x8e8b400781d4f0c01b008004ff955e5480560801c4b0012508010081c37300021080180800bcf02ac00805c0411b800225cdc84000e0388a8001e080c8dd00079c801808005035d2d7c8052053748000603d28400080b8b5bf000004805a097d0800e2080804b00086480060800463054fd8804a020a2c04ce08043570202b8827408afc6d000060809e09ef81d000014802a4768900016081cd410002048012080d88f000540809208023f3000e6c800a080004f0fed7880320acda4004801ce4400a20800943002b30803041c35000220800089039b9480060800dc700ae6080480e96700006638fac001a6a5290003a0800d2b0067a48026080019100dcf0803c080013d080034700ea890022080a7bf0006b480c60803d1b03b3b88030085991500016880a8080160700745884280802b3f00afb88150088aeab0000f8822008f4cf3000018810e03e03400140811c7700092c804e08009493cc058803c,
  0x804f19001eec8036080247d04f4d8804608023c50079448002080289704c4a8805e1ebc1c0002085939500002880d6080159b06225c800808029030005cc801e08003470f2cc0802e080233504ae74800c3eb9bc000e080364d00bb908040080378d003ff080f008005572040f0801808010c10dbea0835a81a43400207d44240046040020000801c250012c0806f83001798803a12246c005008016eb002e6c806408002573404c4800e0f6bc0001c08001b1080025f04e319014c7362b0001e0513a4000a08016af0db96081c8085636300021081aa0800199080033b02163d002c0801b73002e0c8018ad12e4001c0800a81128874803c0800bfb03c30c80121ab860000e5eedfc006c081446700071c800c96275c001208093b30007d08106081e9550011c4830e053e88001838e088003601e83c00300800b29020e7c801e0801337091cd082c80867f3f0000c0815e08002ab03f5e480061978880016,
  0x814aa9000270802408004191d422880022d3fdc0024185da4007c080478701509c8062087dca50000a0805a080c86b001694803a08058bd001488801a0800c73066a3480220812ed100030080421cd0c4010808001991dfe1481bc12344400b6155a88011e0cb73c047c116e8400d808012d1009e24804e0be7780006082694100038c80282951ac000204c568006c0802ce1000770805235ba4c0002b0351800580a9128002a080165519e774807808468050001748032041510002e597d14004a0805c89000b60800c0d913800400b608800245d5a00001a0711ec004e0801d99000d10804c08002c58dcfa88036571af400d804049401f204dfe8067408111a3001990804e0801d9501a4948010080045da53b04800c08001d35455ec802608204490004d080040278880026089a44008a30a8f8004008008bf7ab668801a,
  0x8003fd14842881380816637000b2881e60800c0b5ae934801408071830003ac806c080089f010bac802a080090500f5c8803a0800c31273e34804a08157b700205080ee080392f01737c82460800d3f06a548804408001b708002e301c52100660c77e400c40802ff901317c80187eb25c000808015650870dc802208110d700514880180800da3064ff8800e09c6ec00b44b24bc001e08068990023188006080762d004064800c0800b57002d8c803469b3940014af9d8c000c08002330800251031085005810e5ac000208145c700017880180800b2d0052d88004080011b080014b0700210098280000734d810803c08000ad055b2882040867e5b00005080a202a17c001009f744300000c8002081636d001fb8803a144ce40192602f7002de035834000a0801a8902f16080747f56e800fc095780007809dcf000a00807fc3000db0804208089ef0016a48096080078b025fe0803c08004270cf6a8802a08002c50e5ca48044361bdc002e,
  0x1d87c001c080421901311c803c0550bc009e080eb3f00028080960800557008a5c820204a4f0001e087ad7700002480320fa1f0000408020270c682880660800191013ca4802a0800d1f539e3880420829f5d00036c800e0800a6100204880060800bb901802c801e3cb5a003a601fd940006080aa5d0051a8830e263cfc00be0803d2100429080020800cf7003154802808005274225ec80240801e2f01326c801a08bc0f3000020801895cc30001e19a024005e080062f003588803810f678005a0892e4500002c80880c10a40018098235700000c809c080038b9fa5e4804e689880002a8754840096075c00001805775000b40801a4d04a148802090db980076127ac4001402e9e4003601ab18001002cd78008c0817a59001c908006327dc400060814cf50010b880640591f000626843bc00ba0804bd9011ea880dc048a20015c,
  0x80187d006bf48026083f04700019080640800239132e28800e084c1400048e473c003208057e5000980801837adb0005a080431f00050c80280832cc300009c803c06e4fc005a42e16000063ee314006830b87c00344c080c00140802135015e0c803c080519700fed4802422fbdc008a080103f01dfe0800a198ccc0066087f0000a20abd8c0074b2e5d4009c080044500f5a4815c0e8f64007004d75404040803cb500273482e2080fcb50001b8801c175e00003c08002c50800443005fe900186ecda80032080276d09f8cc8024957334002a03a0e8000a080002f0bbf448012da772000960806f1f0115ec808c0653140022081aef300136880060a77d5d00000c805a3a9b78000c0ea240000c0836f35000498800c035f10000602ac9c005a0de990005a0808d2300693c80083b723c003c080d489003a4c8114,
  0x80003d1686cc800c061bb4001404e004003457ae0c001e0582c0003c08074dd000df880da080155f00533c822802bf0401d4080496900a31c81b60800083107c508028080002f223260800c080134500b538801e08006fb00599480020adca800c4a25580009086c6a0000e0831a5900012480460a7208000613f794002408051250252248032036b00004602a59400482b7e1400440800fd900871483060800191012950846e145e64001043284c002602aec80016080166f019c1480180a6f740036034740000c080025f008d488060d94b08006c8495d001140ac938001a080142100800c8016572b38003008027e30215e880261909b4001808003011cf68480240800b4700845c8084093dd13000014819c0802ac501a82c8020078304000a08041ef0006f0806c0803f910087a880140824a87000170837019d4f0032a,
  0x8355450003408022080f42100018c801e080358f02ba4080c20809725000844817a08045770259188144080208905dbc082a6080ebb10004ac804e110d28008a080575f00041c80402c508c00d2194760002442793800020801c4b00eaec80340800fd11e969c800c0800b6f1351a48006080050361fff8803c052530005c080096b026a68808a08000a72947e480ee08002812ba298809cda5f50008a08009eb0027cc800c080357b047c4c803208009c71e21e080b208013bb001014818633873000f00800f5b3ea810803008003a90586b0800e080033728a5ac8024080118d0bda9c8364170184013a080419301bd10801208004a9b5ac8480340418bc003e0eb0e800243f91c0007008833b7000120803208010690056bc80480807dd50006c4805e02aa50000c08006bb0062e8803e0802501001ffc806c080c455001aa4802820db0400b63b52f8003001cd68033608038210085b480e4081eeef0000dc8028,
  0x1c91000cc8a327800160806fbb0041dc80ea08002e7005b38803609f8f40068080c42d00019c836c29c884031008098cf006354806e0803e57001c18801208008c30a648c805a08ecba9000050800a080486b00821480120802ecd013008801a08002d709899c800a0800a9700a17080300470100044082a79d0001b880164b5d2402f4026fdc000208022db036010800a01feb40012092b68001808043e10040088012096a1400121074c00092081ddd30011ec801c081e1490000cc802a2f10900050db8b30000402af78028e08265c0024af09140098176c2c00126c2150000c4f8a5800460802e9707c61480e00804f3f02e99c803005aa9c004e069230006608005a71292e4800a080018528e090805a12810c01747f6b3c01bc0401ac000e0872c00006102a94006a0201600008080c2110007f08048,
  0xb26078012a0800449022524818e08001670abd18807201ee0c059211a390001e08010bb00c924800c8a38c40030bfe1c4001a080b7f5000178801e0c90111000004801008008271a9d0c80140800935004984806608fd9db00005880167083540024084887b00012c801808017e1005b8c801a021ca00028080fadf0000f08008298400004008001cd8bab8080300800a57003a20802c080076d006328802e08032c9016ecc80720717a8008c080cc410003d081f208021fb01447c80160802e03002ca080a80800f0b0018f08056063b840028080041b03e1e4806e042ef8002e0801c8d00329481763782b002ee08001a508004190122a501f80f4edc002e6f61080020085d257000118802208091bd00be4480d80b19540012080096b89c8b0802001d0b000660813c750005bc80100807a27009b0481860dc8d8005608022031084dc80060801bbf184e80800a0842c4005a02488800a4,
  0x55dfb000a00800f4f002970800c08007c33ca398806603da1c000208043250007e881c695d8ac02ac080ae8b0063b483f2ba3140001208006470128cc80367e19d0000a0243540054080348b00090c807a2bc2800034353028002a14ccdc0012082c4050000608074040b3800461161e40014127a9c0010128cdc00262c0788002e26f43c000e088ac85000020801ccdf84800e60801c8105308481c631035001dc0815001002a08838208084650001d4804838195400a8080d5590003b481da08013ed2e0ec0806008002e70a3f8080cc08364ab00013880020801091046354804c2d7a1c00180800dc749d6f4802c080beb1000d64800c4c983400280805f77000474800808001df156d6c802201acb80032434a1c003c080040f00ab4c803c08014a10039a4802a08218690000e0809008039a70007c08124080071f01e3488104b31f500084,
  0x80a033004f38802a70f11c000601bca800aa080020b01bc64801002baf40032385b50010ccfcb58001408000a3032390803a08002ef0ce61c80200800e2700df6c80820276a8002632a3d400040802bf3002cf480060800bf51e05288030bbba680014083119f0000b0805208064f9012d2c8032080008b43a468800a08028db0006cc8012b30f700066080001708000351ae8fd004a0802c590016108054c1e75800102a8f5800784b6cd8002618a24403e80ca194004e080150500528080e6024d24007c0221ac03ec75894400a2081fc150000a080840281a8005808001f3014b68801252c9a400020fd8400054051ed8002e098c4c0012085ab8003608077b90002dc8014067274002808099170001d4804408001f703382480040ffedc00240800a75018bdc801e08004631e8160803e01b61c00940801b0511592c8026,
  0x80298307365080380800bb90071208018080026b080032900b531002408002ef0114b8805e18000114e3ffc812808004630097cc8016080fa13000ab08024080457f04aef8800c11c5b0003608021e90007d480ce01d3f80190025f080020685048000a2b6ddc0012681c3000089bfb6000540ac87f500000880702837b8008608006c500a9fc807e0801b4104f430805e08417b30000848002084a5a900005080d208006f100562c85b808000d30204448162abe4f8002a0835b9f000424800a080ca9f0004b080300819f27000990801a178de4003a08019db1d6a188008080434f0382e880fc080107b320f808064256b48002a080008308001330cd4dd001408294ef0002b4802ec071a000180804339054b108018080b839005b80801808005510047d0800c0803e0500085880cc2a5ca000565a6794007e275a3806660805efd0075c480be081167d0003f080140800e75014a9880044ef78000660800a3111a93c8006,
  0x800095080025904b5d10318080002b0549c083c00a794000181ddab000380833dd500046080281a9730003e08075eb0032fc800a0d83c000560813a8f00046c807c039084015e0802c9300062080666dd5c4004e08000c508000d30b5529001649d5ec019a08005db012d7880102bbd0800140801d5d0191908028080007f08001af04a10100080813c790002b0802438594803246c6fe001bc1c39a8005204dc6400cc0801115066a8c803c08006b9003b9480900817ae5000a7480140805c51028664801c083b94100003c804e30e268011c08141370021e081c808074b1000e90803608021490063ac80580221dc001408bef2b000064800402201400120801dc50838e08030081fa6900078080209c94c0012a080cfc500038480ea910e48001e08016750011ac80360800989035a90801a0885d750001348004080125f000c0c8002cc88f000340803a27000cd8825a080058f00a6e4824a080001f12a9808018,
  0x805ad30081608072080a63d000bc4801e08151b5000480801a1b475c001c081bb2d0005c4801e080722f00493880140826767000b5080b41786b802520807ea7010d4480f008000e9028b9480300cca9c001c08002e300866480c00809521000654804ea7dc900056080b6d70029ec84840802f4107281c806608dff0000623787c004ac9a0f0000a085d18b00006c802609dd50005e6c549c00301e51840006080061711d5e8802408001e71039e08024088e7800322209840022084e55d000090801e0807d4d00c72c803608006d9043998802a08005cb0057e480fe0800853127b5881ea080010d02a2f4808a080c3490030f0800c080068502c328806237d8c4004e08001f3083ab8800c0800727002d40801219e22c001608000fb05f130801a09046c004c080130d01fca4800805d8e4009408180cb001824805a32bc98003ed7e834001e0283000084087e8b70000e88004,
  0x626e20000e080a6f7000274800a0800e87046e908056080082755e66480b21009e000020831b950001048174080c2050015dc863c080058f16a234800408000b50192b4801e01f4e800067f6134000c5d9864000e080035908004a300599900580832cf90002b880b0080089b00e818809c02b2b0003c08021850024588096080e63f00177480041076f40060081d699000084801808026cb00135c800e0892fe3000038803408093ef00039080320457ac00280808b570042e48018d5b0dc004acd2d48004604071c001208001a50281b8802046d6a8005a9219bc001005dabc004808030a90241bc803e083495500005880be14fafc0084c0f7d4017ca28d94037008022090030b4810e08004b1038c10826a0804a890083c4800804057400360868d37000080801c0866b8005008000fb1b290880421b298c003c0801615002614802a0f854800b4081f5d30001908028,
  0x81375300198c81c47e7484000c10eb24004c080246702c0c4804a0816c7b002078802e1383b4004a08001151f0ef8801008001fd012b888066080820900a6d4804808005e700363c8006080010732ffa0803e60a31c0048a73314002408000ad01787c803c080090700e61480160800ddb00496880a808042290008e8803008013c3061668800e01c3b4003067765400960803103005c30800c046378007e54b94400040800e5702e7dc81ce1d2a28002635b55c001208196d50001188052087cad5000024803e08001a5051f98802408804000400800133023940801a5166340450080561500930482ce08001019b2dd080b008000490800265059ef100841fdee80018080049d265288800408010f3004170800c0800025112a88801e080c4d3000fb4806c9bdfcc0032152ba0009049ad800070042c60011c080ea7d0000f880a008000ad016548802008004fd00b8d8803a08013eb001254802a,
  0x8000ad08001b7091ba900480396a8007e158fc40176080299b00790081c2607b64001c08013370620c48006080002b05734880500cd318001601cfd4001208008dd002fe88014080005908000c5618ca1008208004c1053394802a040038003c08000650ca35081f808001f300eee0828a02cda4004c1e279c004e0495d80018080240b11a9d880563097dc000c0801139007ea4808a0800a310d9d90803627fa0c007e265af8016001ef7800180803161000a988032589a3c000a08150df002f408042067fd400260800c89002230815a0335ac006008054eb00120c801e54dbc0001806a5f000e41fa5f80098ac76180064080153d069c9080180bd8a0000208016332155fc801e0800923026b60800c08005e71942e8803c4996f00024080057702c048802a08045c700053c80b808002b315ab9c80e60856035000068807c0810c87000300832c04a0380262,
  0xa61490002608333c50001348018080004308001330481f5001e0800dc9015208801208dd60f00001480180811225000164802808234710001bc80381bdba40040136bfc0038080e2ff00058c80180800d03019814806c1120cc00c40801bef0149dc8002080008302c24080281201b000020a589c0030080011504397c805a080881b0002f880a808001071c326881000801951013ba881160de89c003a08000e5023118805a080015d026304805404779c0008080570b00040c800609de70000cbe7e1800460801c2b003d2c80d40e931400fc08003c70109fc80ea255248014a8a121402ca080566b0002b0807e0806f650012dc801009da040006080059f29c68881ce0872f610000e4802608003d7019fa0800a6893f4000e046330001c03d848005014d928000c577e800022b365ec002a08009050028c8804837ff98000c9993c000cc098bc80018,
  0x21876c0050036c44002408005170082dc802a086a800034aada68001402b510002233f8dc001a08066b5001468805e0800581818394801409e80c001ed2eab800060801b050013348006080031d3ebfc0801e050f8c00300839a8700068c807e0bcde80012080e68100172480ca08003fb549e7080560800259080028300c365009a1e453000a4080037113d72880520801c2709386480b608001cd08002570187a90016081c1bd0003b481e00a11cc028e0803dcf0191d0813a080f0c50012c4803c080205f0a294c80341f5564005608002cf1c093080a8081ef170014208048047ef0003405e698018643dd6c01fe04d2200044217988000408ba77b000090802c08221b7000128805207a364001408000fb0ab43c8004084ebd1000054806808010c100335c80cc08012310070fc8046081a99f0009308026085da404f60c73f8007a0387940016080008904a3b88024,
  0x800c0709e6a0806e0801b37000be4801e0815edb00041880100800ab500b53880cc0800053080015b031f51001285e77400360800dd313d400845c0b2ae8035c09a3d0002a44120c00103c593400de20b3e0002c3b73e800960800c892113dc802e0809cd700078080203e4dc0003cb1f0b8002a0800d81007e8c8046461d18000e2818f400600802e330006ec802e0801f4b01149080781908c0004e080006508000a7098e8d0042135ea000064f133400840800bf500c4bc800808016b5019d0c800c05377c000c53ab8400a6080004308000ad8133010012490014005c080380b0035d480220813a17000c608044080c1e100027880dc0419a0018c080357b000b8884e60807c490013a482ee029ca000622cf54c001822c0e40006a64320001c0801ef700a908804212b94c000e13a1e8002a08f7877000014801201a7b0002e0800e95000f84803c,
  0x763378002a08008333775dc817a03392000100800d6900420080600801aff1a304080060a1acc002008006df0074bc801c85a19c002c4329ec016608006d30355388032093629d00001c803c08070bb00f79c8052191b3800180800407477be8801408028130019c0805e0801da70014ac8134080207d0920cc80ea080b03f0044c885e2093ad2900001480641104cc003c080669b000294802a0808105000750801409ec737000008806a080037712daac800e0805c0900062880120840d6b00008c803a08001190219c0800e01f0dc003a0801ae309105080840800e7525084880480801db30069d8801e0800e3b013224808008000e3035ca480a6080345502fd30801a0801c4b00244c80580800ed101026c80320810843001ee8801e382184001e08001f70227b0803a080063d013e84811c0f0674000608012713bdaa880160800b3f01a544800608000bf0d9fe08020080051bad58e0809008154ed000100804e028b8c003a257f100048,
  0x80913d004830802c107e48003c04a9e00040080015d2661608002023f8c001e0d7960003420eed8001a080029301053481e403149400440804d1b00382c80f405f754006c35757c0006081a11d000108802c080fbc5005b708070080c6230003f0801a08005d131a984803c0802cb7020ecc8346919ba80014451070009a080026b18c18c807e090ea00092c9a87c002e02ac6001ce1ba0a400f003372c001408001f304730c80a2075ea80018080003508002a11567e9407e39f0ac00ee03eeb001ec08098b9003858800e080a7ab006b2c802e081ffc100132080140400280078b9d268009003bd2800100801d530180a8800e0857bdd0000a4807208d22ef000038801208001b701d36c800c0807d9f00e65c8058bf8c2c015608001a3080038b00def101ce0800d21728cac80320c7550000a7a181c01dc080b6db008bc4809408024c500daf4804a,
  0x80009724288080180802eb7003030802c08207e90003b880ac30f060017606136c00340a422c0030080d74d002f048050080092301b41c80ae080008915101080d802d4c001d8080013700cd5081ac08008a50821d8829e0834d8300026480062a153000420800779027aec806e412fd0002a0800a57004c94801208b749d000028803a0800ae506f90c801a08534c70000b08012080651100e374805a0f8f78002e0827157000084802a08579f5000168804e08003590a86548024094e21700000c81dc0800373027de4806c080075700297480700808a4100e7548044b8f03c0016d1286000540804b3b0005b881461c8ff40334080094300ab54805a08002dd3cc210804e0800c2565fd0c8092b7feb000be1e28a4014401fd64007e084b81d0000308044ab3838000cc1f510003c0801bc50a89888082045ad4000e08005e702a2c880720c268450000048030080c4a500024482ec08000830b78948066,
  0x8007d300496c80948d27b400020eff180030502af8004808004c1080058f0061e9022218c2ec028c085b4630001a4801802a8ac000608003fd005cd08002523f4c0024080030500f76480460800287007f68805a0824f2b00018c80064d3f580068083be090005d880be080406d009b7c83907dc9f4012c09764400020803feb001f30804e20d71c001c08000e908003cb030aa50018b6c78400141b625c00480a5b1400721aa9d0002a0803a63003ebc80122106f8002e81ca4400140b8d9f1000004805e080147100bc28805608001cf0800233022cb5003603d600022002a540017a05e704001e08006d90087f0813e0c2c4c001a2bd060004e0c7873f00000480421ad140009c163808001008001c90c8f28800e0813a6900025c82d608014b1000fa080d208001a502329481ae080160f1be220803608048e5007e24803c0801bf70019ec801a22eae80004,
  0x8003050297d8800608491d100045c801e0800287286560800e0854d8d0000f4842608005170076e88018080f1930003c880ee0802881002fac804811f214000608000535c3190805a08955db00003c80da08001df05c4f8808401aae000220803f41044b2c801e0667e0001a0800f070046648064080f11b00029480a40802b9700622c80a60800b991e2c1080180800c6d009c60800e168a240022528180006c052f0800d408011c3333700849c08655b700004880da0800f43007ef48054080387d0008ec802e08000b504cef0800c0801bef07aec8801408032350074b080060800f670073ac801e08089d10063f8807e01a72c000608007db052580805a08017bf011b0c809404b414025e080509f01d508803c08005273a4c70804a30aec4006a100878004e08000c502c454801a01b03800601bab380018080017b16205880360c56b400161394100018053580004208242e700015c8068080048100c4ac8054,
  0x11a3d8005a080217d015ef48056080010f01da0880720800e7d025ebc8396db70b80022080535d0006fc804e64d328001ece999400c62194e00098080469d000fb08136080084100357c80f2080f835000220817247f36400684283fc00040802d710088ec808a0be050005008000652f7790801c0802383000dc8803c1bc780001e08000ad0683648024080091d0678b4801a0801feb01ae288090436bc800040802a9d0053a08038024010002408003df05b658807c080007f08001b101ec91017c8e20e800b808017b303fee8846a0c04dc00a00807e350008c480061acf58005608002870137cc803c08016a90014b4800408079c9001aac80440bc69e5000004804c0800b51003ec480200d6f4c0018080cca70007dc801804e874008208000c708002ab02db8900389126280004080138710a70080483888300032080cb5900184c80ea080114700108881500477980016080094f2a396c8042,
  0x8007c908ac508028163c80004402b1c800480822e73001018802a080010101858c8012084a729000050805e1311b400540806731007f8c8002628298005808000ef0bd43881220867bc02c85644ec002a080010d033390800208002ef0800443007a9d00186ddc8c00429c0d18002e0800c41021ffc80ea08003975832a88026080d727001174800a08001d33c553880d408405610001c080548904c800460309fc01a608003730fd0c0823e04080c000e49c6580048484a1800540803e23003fd0801c08007e10020e8808c08003f508006bb0059e10148080006107daf081d00cb0f0004028b5d0003eaefd6c000c52c424001e2348200010264480001a1950bc001e0805f5d0021b0801e020e9c0078080093501620480040ad064003e08045130037a0807c080286700dde8804ed81e0c0074080155f01b7848034d73bec0062b722d80040,
  0x8022e1002c7c80920800ef92cde1880640800347029d60800c084163500010880080871d9100002880520802cff049c2c808401a40c00560803d7b0400608028083073d000870808c080394d00f0c8809a080260b005694800e3fd4a801a40801a8716ab608016080384101386c80780801ebb08daa48012080dcd5003ae0800e0845d4300003480820363c000841066f802600805ffb017e7881ec0802be70018e08060474320010c086fbc9000048802a0800047038f04804e135ca8005a0710c4005a1208d0000615834c00300800f4d0012e4800222d000002491340800340800161015ab0815c080a7450009d8818808002930071f880a00800283120108803e3d2f040010080001d1e83048044081e2570001e480480800923983564801e080118d3eb688805e080880300243c801e082d30b0002a080363ea9fc00de0808ee7010608807a0804bbb00906481663c61f803c808224a5000298800401a5200008,
  0x80eacb00514480060886c7b000040806a080011903b5ec804808008157956cc801e6fc7e0000c08032f3008028803256a3ac0012080cfc5004d00802e0803a79019e3c828408041bd00118c806a080013907d9b88048083224f000348808a081d07b000c848006da8008006030de78002a08ac2ad00006c80080801bc50049ac800a0818c070005a08030083d771000180801e0800bcb002ba4801abc74f0000408010bb00dba8801e082466d0000cc801484159401c8080bf5f007da4806a08084ef009240802a5f9b44002a0800577003df8803808127bb001388803608051710088dc8112080d6c30003a88014075c7000780801d3f000880838a08004bd097424800a08001011ab9c8801ed5d83c003c3c861c0032057f400082214efc0056d4e090003601e9040046080018d08003fb00d7e900e40803821002d90818645902402542df96400069496d00040019770003e080e983000dfc8004,
  0xcf52c0008202b0bc02e408043b500928480be08001510800241024c190006b86fec001a08009e3012ff880181f5598000a587c64000c68955c000c08000e5038f1c804808019b1008acc8014089b7890000ac804609750000ea0807a7d0004a48020085a5ef0000648096080002511b340809008146690036a0805e080083f0034ec8432041880000c080116900aae8800e08f440500004480400800a6f0be5cc8002047668006c080202905417080ee2e41cc001e08020c30017e8801408006fb30b65080ae38edcc004205393000480805111025840802a0800337016324838a01c3180022080377f00612c802c081d8270004e4803408006cd014d0c8036090627f000018808608039ef062edc805e0802e5b00cba080560a9b1c005408000e903b80c804663ffc0002a089a84000808038cf00862c8010080006706cf548006b102d0001a099951900001480720832bd900014880a808008cb01ed88843e,
  0x8024af072f4c805e3356b800a8080263f031c08803863e488005a0801a23000acc813c0800199ab5f4c81a005a8fc01e008006b91bd30c800c0800c2f00270480700800c91003b34810a0ac7b0004e36046c01e408028d90008dc806c922e6c00c608003df0842b880d813ddd80054080341306e3d080502342f000222cf76c00120301380096080b5690004748068536e94009c0800e6b21922480124940b000cc194be800d898e808001601e3840002080059505d418801c08008210227408002080069d147a0c808208070cf01cde8803e08001b1080022302eeed007608036e90006f080428c97b40054155d8400b60887ba500003882e80a763802ac585dd000100800035080060d0695d1001808005ad008f408014082e01b00008880480815d69000e0880227bb36400200e4aac0034292a94000616cef0001807d2e0002a0800fa7008cc48026,
  0x807c31005c58802080eb38000c03f5b00022225264001808002870800503006bc5004201ae080002080002934592c8048dad55c008208005d51fede08050080233502408080163637d40062021af0002e08058df00969c800e0804723047df8802808018d10010088002080029308005b3005f0d002e0800049080052703e4190044080022d3c812080c402c5f8006c080293f001080806e0800a1f09f0448010816a2c002a01e870000c03016800500e4968000c02e960006408000830b05c8816423429000e808b500043e080e1cb000ad481b20805e6900062080880803c85000570802008003d104295080120800e351b328480be019fb0005a01dcdc000208166db0001b880040800347179a9080780801b6b006780801e08004b1010dac801808277d9000f5480c208011a10513d0801240a90c000c0c1a540066080a72d002678807608001cf04d34c805c4360b4004c08000a308003e5024c850014,
  0x112b2001da090a42500002c800687b5a0009623429c0006a3db8802c2080033b46eb648020978c740010080485b0032ac80840588cc00180758f400360800d55003f6080500801bd10ddec080228555f400500801ebb000a24809c24f77c0394080263b005e44803c0fa56c00120800de70ea120800c080044901af5880ea08c10c011c0801511066124801c0835ff500021c8020108f64008808f9c4007a042f400078584170016c01bc1800087af818004c080065500243080321c19b4000a080141b01b0d88020080024b006e78807008000ef101898802002de0800420800301b7495480ac03810c00920800d0f013798804c0222600036082ef03000444803c68f0f400480203dc00080791cc00341c535400dac96c400510080280d004160834c080094f54e7d8800e06faac003a08172790028c88078,
  0x2874c00f2050398016c04e7b0001e08002510142d48198080303b0005c48012080071304ae208020080cc2300196080100802861001740802a23490c00084685a400480861fff0001048136185a60002c0803e29001a38848c080179f005d50803608168890000ac801e9562d80048a0182800240801069303c70801c52b9d8000608036cd0560ac801816fdf4003c0270cc000c080258d00981c803e0800a9f5bde10822811b06001c001fce0005607e97c006a08016970035a0801a080013d080018d0237bd0012080006d03e1c88046080134300f66c8014080433700038c807c0669b4006c0809ca3000834806616cc980002d0d53c005806c15c00480e1984001210b090006c08007c9017c28820a08021a11425848152080062324ab8080640800095551928801408b2457000050804e080064d01fbf48004080026b03012c806208005b3012fe880bea8663c0026,
  0x800355004674803c0a91f400c008002650227f480080804ad50006d4800a080048b01066880b40818101000ab0800c080decd0026e8803201ef1400960274480090080223900078880f608ce4e3000064800a08012af01939880960805b97002cc4835029182c000c1eccec000c0800b11002354800a047ad8002057cb0800ee08c566900005480140801393008d1c807608003b3008598806808037c90799a880a603deb400c0080491900051c80200802bbd056dac80401292ac02b8081fda500147c80ae08007db01cbc08020788c000018342050002432aa78000c05b7b0005a0809ebf00061c81140eef64002826aedc000c196dc4003c08121f700030c8302900290032208008c3012bac802002d3f4001e080047f1067f0801e08011270084a4803a08001610383408030080010f1d4a20806208105e90004948010950814002c1df5dc00342973cc00a8,
  0x36db0003e083bc0b00064c80640800469840f0c806208001911085f88046080144501d43c808c080037100c99480062e0a4800280e8938005a08074a700041480e608c36800280a6f98001422f7f0008413e4a800282c440801acc87700046cc12ca8003208001012983e4801ed23728000c080078d00359080100800ae5002bb0801e08002d7060c6c80540d7b8c00020800f070a30d8806009f12800180801b470012088012032c54007008010850405fc800e0875d800280800cb5035658801a08253c70002a4805a08140750032e0805808000a717e77080203d6e50007e083f8290000648198080085303376c800401d91c002608010a300307080d608009710045b4804e48bcb80026080033b0bdd9480360876ae70000d0805e080f7ff002afc808c080079d00c2cc80b808009c7035c1c830e0806731010ed0817a08029690185b4819608245d5000150800c6e13d80012,
  0x801087007a348012081d8e7000090806008012cd01605080b0597350014808006d3007c8081c8080067f00705084d401c8d800ea093174003e0804613002fa8804e0ae7c400480fd714003c5943a4000a080e917004ec0807a0300740048144c7400600d0714001e080c277000dc08028294690002008000e563221080460815f23000594801e08228c5000768802408077710049e0803c072798001a0885bf700014c80120801669001ed0800c08008bd1b20a8805a08001cf00ed34801803baac007205cbf00042080001123af1c802a08001612212a8802a08003d700644c80520801ecb03bca0800608002f506c17480360308e802a8081b6d30000b8809c0803d9d00afa0847408000e504fad88040a1005800300d98d80024d4db700054080015105350880069a6224001e08165e50008a0802a0800b51002d3c8044080667d005e6c8024082d1c9000814803a7f4e08012c,
  0x1b8580002080790700049c801c05ccf4000c080d783005d848012080078b005610800602748c00f608005090074b880bc0859dd900008081140800f6b00111881f22ad2c403ee08006a100286881be24e074000a08017d5000fa8804e0800f9501c3d4800c082d0f7000114801208605f30000308060584d3000200801a210c7b50802a01ffac0034080009d048c848006128ec80026046cc40028080357d0154ec800203923800de34b8fc00060801ee3009d00801808007f706e3f080349e2a88002408005b30677a0804e0800b9b0055a48072083f433000060809e129b5c0288046c3c035808243d7000084823016d23c00cc0801f85118fac807c08b054300002480382cfd640018053fe4000a2d24000012080844f003ffc800209bb780052188604000e13cd18001037f03800120802e9300093c80780809b1d0014ac80268356580022,
  0x802ddf0153d4809c08001f32ba8f481a20823b15000930821e080316700053c800415d3a40006080002f080012505ab41000c08da4b9000018800c4536f000360806e17004c74803ebffc98012010eef802dc08000df3683f080ea48fed4001208002a5018aa8801c460c800008081354d00193080046d18c8000c08004430057f08072082237f00009c801e080052f05e7d0807e080055d532d64803024b394005a0809c6700eb2080120c885c0044879284001008003c755a7b4804a08023e30065c0800a0802fe7001c2c80244901ac003c080046305513480180800eb1034b9c806042decc022a5d5948033a0fe2bc0042b96c700096080080502b764806e080247f027998814a042cd4006c08000830b107c807c080010108001751ea345000608009070c8598800e01c4cc002401d5cc0016080121d024f1880120800d1f0121a4805a69057000420800cf1018ec480621f28780010,
  0x1f31c00041fe18c000c080a0d9001d04801a0801e4f0046788058081b91900010883540801871015f908048080001108004d53b2b01003e049a24003608107ab000a58803c0526a000483872f00066083709300005c808a08002830587f0816c080092503c3a88038aef998033608013d5004dfc801e020d400010080009d080017b11f521000208002c50069dc804e030c8000180800b99001e1080580801051005be08030081154f00024080203ceb00003c100003b21eb48800a08007cf062994805003990400460206e8005c5a48b0001e0806e7b0024148024093119b000034803c08085870016dc8048077614006603003800a00214c80030080008374a978805408002090a4c7083500803f7d0066108006080059f004a6c8028080d09900011480e002ea74002823277c0012080d91b0012c080de0b184c00ce0802ff5001c28801667e86400080802fcf01157c8084023e2400cc,
  0x8004433965fc803a080335b026fd0800e68de24008e94dc28001a050bcc000c16f624000c071edc002e08001b1154ed88008080023b0074c880ca1dde0401080801393049cec8140081718500064481f213d32003b20801619006fe48054080040900e94c800c025f2c000e0800a850699e0804803575000040802e97023c888008d90778006a08010af02f0348060080009d0800551023cdd00260803c2900fae8806c126880000a081572d0000b480500876f2b00017c801e070f30005a6a0f540064080058f860f4c8062081a80d0003b08046080081500687c81d60802b3f0227a8816c032f40005c0c51b800a00de94800e40812323000480848080d480001a04c0540016080103d03c4e0803e081f979000934803002aa24005a08001eb313bb080100ae750002a0751d400360a05900038bb8dc00054081ec9b0001288078080785900abe88036,
  0x8015c100331882f60800fd104404482be080786d0087a0801861051000781ced400006084020100035c80160fb988001402356000100d2cc0005a095e140002080179b000fc880c005f068000a02040c000c8d82440042080023b080046300ddb900540868daf000030801836180000d20803821001044807229c3e80008080327b002af8803c0801709005050803402c328007e080f02f000114823001f09c00280806ff700642c811c080cc9b00013481026f662003342f3b680012081d9b70007d48024080089f0536048060080115f3c486c80303a1d540066080002508002810ed4e100200a84a0003411d918002408004b1007cb080c80804be9028960808408021c10a0dd8802e8592e4000c0801cf30335048002927da0003008003550800565009381001c37ce7800067500b4005a0805e3900d848803208005d15002848024be346c00ca1e49380152,
  0x9f014100001880680803659002c08802a0887d402ee43e0b800400805df1000ee88012094434001a18a8b0001805812000460b85fc004e0611e8004e10d3ac006630000038b4bb0804e4c17b400180800a99043bb4803263776000820802eeb03774c805a03c1f800840807bef0137a08036914e8c000e27d7a800ba0ca69c000a0800d0f00405080680b35000076099ad4004a081d5a9000b80842c08032170603088070235338010829f7a80192080071300468c802a080957500ad4080065422ec000e02e828007612bf4c003c0806fd70007bc80209f6c64005208696f1000030800e63a7e4000608d08800461a3e2c002608009a91d7d7082a60a1734004e08316330008c8802e0800151058eb48006028500001e11394c0014080064d08654c801218c5c8001e01f8a401ba,
  0x8008290b3204802803ea6c011a080013d01300880800815d85002968804617bbb4002c0659440018080540d0004e480180807aa100551c802e36bad80060080074f018fa8806c2cb530002004f8b0007e66595400fc5f9cb40168087b17b0000f481663908a00036080179b0107c48096081682b00055882400d7f2802e8080391d0193c8808a0808759000ad4801a08006f78dbe30800408b381f00001880420816411000a748092020500001808004c704ec70802a0440d400049b838c00180801517006bf4804abaaab0004c0800e950024d880021c79ec003c08051b901c3f4804e797800000a3bf964019e07b210003808017410502c080ac080003b091488802a08319a5000084803208404470002f080c608001f7080036d03488d023a3bdc100054099608005e1a655c0092080d981000e9880300801fff0047a8805a080221b00a8dc801241e3d00004,
  0x8004090039348066080057700794081ec1f6fd801922ac494002808000e908005ad00fa5d00061b59b8003008203770005b880780808ab3013398800c0800e59004380806227dd4400d80802c930016f480040800b1bba5b1480020ac30000120804289007a8c8036080015d67a0f083181a6d4003b2037884000c080035500d70480480800e7d022b9c801808041350007ec807a08046c9009dd0800c08002dd0d4608801c05154002160801bef0cf2f4800e08041bd0022a88028559bd80014081278500040080340dfae8004e0801aad00117c812c02d804004808005b37d733c800e08362150003b8805a0806faf01485480065c2588000c08000f102f1e08024080624100242880fa0800cf100930c8036042fa8008008013d5208078808a08009a300febc80c4080512500d644812c086378d0001d485c4080103d0d4ea4804e03a0e0001a080064139baf4801808dc1c00180803ae100f914801e08048cd01d9f08012,
  0x28270006a08152630000fc80121a0328003e0801ef700290c809a0800e715fe968808408002a1b3862080a2092f55900000c8008080040703be34803639cc20002808005c90b7d50803608218e700072c805c0805e2b000d34803042c3340024080446f003334801c08026270008c4803e0603700012080078b06ca6c80664665200094040848004401a77000400e7a5001762d77e40514080062b0acb24801422967c007c08008414fb75c8006550e90004816f26000ae0ead14001a08032ed0578f080780836c5f0000a080182739700078080011b00d04080282d9f900008688ca0002403b4b8002a0eafc4009a0800e2f4700d080f00801c2d00321082d62fcd6c00d2080076d6d5ba0813e21c5f4008c08003010210f48010080059903a8e4809e8606b0001c0867099000078803216a06c008e43c2d8000c036360004a,
  0x804c8d00d168816e080103f0a6d0c8042299b180040027a0800121303140006080510d00349880b03371680154080062b562ce0801e5cd09c000608002f500dea8803c080682d005fa0802c05b628006c0802615043bb0819605690401d00825fd900073c8088106a7c008c123c8c0276080e2f30001f0807c1e9e28002a02c814009608012790988088038adacc8000a0801a3f00369c800c08051470006e480b608c8407000070800a08079b10003b480120803923001ae880960800373005ea48008437b6400a208028db0143d8803004a21800b40802141059330804001bc90010224a3d401a6080193100388080280859aa9000030801a0801d35001324800a65eb18001273c34400560c8188009a26d0b4001e3e9b380084080982f0005a0800e080675b0043cc808808021fb004fec86860761d8000a0883ec0014038c84004e,
  0x801517004338800e498d1c0100080143b015fb48090082801f00084c80fe01b220031208018eb00277c8010081444000e5197c0002e1c7634003651136800860cf5a401d40792d400642f5224002ac028c8003c08004631c029080c00204300038160940000408017332aa99880140800f0d163e7080100804193007ad08078080101f05d480807208004497e9354809c080cb87000b04800c0803eb903927c817c26051c00de080263b007f18802874f7780014088a0dd000020825602283c00aa02cc20002eb8ae4400e608077590001e8803c08070bb000580800a33126c001e0800f29010290800c080040700d458800e080136d000c8c80780832f4007e11189001180bb620006c045f1800ea417f24002a0802d3b0469e0809008d240004a0804dfb001e0480665031a001d2080008303bfc481b81142d4008a,
  0x80052f4377e880060806e9f0016e4807c027aa400060803f7d006a68800c080002908000891036210050080051b007d8080b20802543001374863608222df0006908186198714000c02c7fc0084476994002c94677400d860452c00304fbff4000a080078b013488800c18c5d0009208044830003ac800c0800293049b64801e08000b507d048800a080134f1b47c48008557cec005ebf4c48001a1cf08400123b9240002a67fe9400185d54a4004608010c1037b308054084ee1d0001f88092d17d3405e2080031d05b9a081d408002ef0223d880160801933000ec4802001dd740010064f2c00201d801c0016024600004e4b43bc00020805323020de0803a0801b7300099c801e08000ad0365108048028fe0000616fe9c00843a212c0086080049d007a00802202e104000c080003b049c14800c081042100039c80027805980118,
  0x2a3900006c5be840074080166d01325c805408137e7000bb48022c81e10013801d700000808008cb845b90804e05e40c0066081a3710001d88024080351d025fc0804c0a4f2801c80800185014e38801401e910001208027c10019548018080095900653c801017fa6c001a7bae980018080142f1dc288801008027550b3b088116a8edc4008a080ce47001a6880040203d00044083553300009880300394b8006c080c86b0004d0801e0b74f4003c022bd400a2081732100011885be081231900071c801e08043690035c08048081851b002410801c08056ad0305e8800c0801093142f20800c080112d03e0e8805479a460001e0b6d6c001e082ff800cc0806557005850803e969e24008a08020b1034000800c0803cdd0006c8801e07e8fc00428bab78005201b29400320328a000b29de414002a080a691000c78806601ea7400aa,
  0xb7e880302080002b14188c804e08392b7000068802a18b494004604bd08000808633f10000b88016080158f007dac80260808d850124f0804623af840006080052f0655f880021f942400160821475000108808408c40000300545a001221bfac4007811878c00300800d8500800c8040bcb19400060e1780003088d820000e082d62f000a2484f8086d49900011c80e408399cb0000c4801274aab8001601d3ac00243054240054081741d0005f4800c1a0c940072080064d05277080540585d800245639a000d2080008b023364802a080002508004cd0aba69003e3f8cb40028080059902e71c801a0800515015ae8800c08000890424f0812c080061707faf8807c0801a11004bc08038082401f0009b0815c07e72800520812dd30001a4800c167214007e0804847000360800601be4c027002f9c400f6083e4a100022880ae478aac00ae,
  0x804111001bbc80840800241014bdc80a208048ef00780883f0038138013e0832cef000334800c0801f9d0020ec806c080083f00440c801c406aac0020a2317c00b2080006d479b80809619194c005a0bbce00036080169300e5a48012080205f0013b08048104b8000622cc02c00520d01280080080169f002d28801e084240700006480280d89b40066080413300fcc0803c02a588012208018fd12060480a0080c8e7004e9c80380aea8400049284040078068d3c001e52dee000c8081c6a30001d08016b3bb3c00aa02015000409c7dd002b8080287502a3608044080011908003df028b3900a604b0e40354c4dc7c00080800dd5001d3c805a0d1ae000040800101080024108a979000208026ef00097c80120801a6b00e890802a080a8d700226480180800c31013dfc800c0800e9b3f1d6c8034058b0c005c08018d90cc80c83340800fb51f542c800e0a0cf53000010804c,
  0x80071f025ec0807a4dbfe40006251fc0030008390bf000040829a0808acd0096a4800a08001a308001cf0fa9090006080018d03da7c808406aa1c00240800de50035f4801803612c0020080114506fa24807c06bff4000c080010f15a98c801840793400a80c4d3401b08a33e4002623e6700082060f84017a0804e79000708807a0801b73010d6c802a0802eb7003670802401d0d8006690e17c00100275f400200611840102190cb8022c0827b7500006080a80823b49000090820021b8f001480800e9b0745808044080001317dab880180820e19001358804e0804e37000d04802821e40c00380806c9700136c805a0808233000c88804208dcadb00001c8010080011b2980ec8036029b6800120800fa700705c801e0860fb5000138804e080560b02bfd480e00d92bc002e9bf910004e080f7810001ec8084083ead100003c807a02b14800acda89200056,
  0xcd3fc0108080137b00482c824c063dcc010208012b5010630818008031ed004d90800604c25c001c08062fb000264803c08000c7080015101251d005ada6220001e0245c4002c08210dd00007c801c08005bf175d7c8020c6e9fc001c16d2bc003603873000060802239000f3c80120b37c0006e0802c9f001184804c05c0340024049f5c00a209bac0015ca660f801da067a7c00440825109000de48006080e4b50018408004080315d004c38803c0800011bf1240824c117ee8011607f21c00fc081806700058c80c615eab800181d25e8003008118c7000ed882c40800f25005620802408003ad018fe880281630f80024c2f100002601fa7400040802a5500b40c803c0aac4c004257681000d8080028d10d40080180849297000270801e080057707f554804208009fd06cbd0800e01b5fc00425fe6300042217a3c0016,
  0x3edfb400680805f11006b9c80e41acbac016808000d3080030101432d0094080004f083b448192081d8a5000498803c087aefd000030803808000c1542740800661fd740004099d44000c080024b06bb5c8090ba137400260a56280048259af8003601bcf400240805c0f021b848046080249b0008b8810208008c38225348062565bd003dc067428006e080529700088c8168080085915517c830408084af0006cc800c0800a9f60210c8002083c9e50001e88012649e0400660802c0f067028800404ae500068084ab0d000440803008004690bf7208040081606900102080ba05247c00500822e370001f48054231de40022021960001a03f1b4000a080043f03aed88012080254f003d14801e09523b70000188066324d74004208005032413c880083ddca8002408309ef000070801e0806ee9001d54804008006d957bc1c834408008dd19b074802808004c75deebc8164086f4db0000dc803c,
  0x1b573401bc08007db25953481c20819469000380800604acd40094045bf4004208552a1000048802c08412c3000110801001c770001807b060002608005db0053fc80280800301019e24802a597930001e38a12c000c08013450105e4801e080b6a5000720800e08f8640082080099b085f8080cc7c1628000628000039bd7a48032098e7800160800509013d1c8086133340004008000a70207c082c00a2140006c01b8c8009a03e28c00180801b31001104811056999c03ea035f5000420804855000a948018021fa40034d4f7b4002408000b501e21c80084005f4004c0800a930048cc803050f694001a08030710005308016d0ae440072080b6b3000ea080144e14d800100800d798101c8808060ad78016208028d5000724800a080005308000fb08f1c100b00800577004ae080ea08004bd25c8f482d604f52000be08100fd0003cc8084,
  0x81b01100008c800c02df74008a06d1c800303a0a6801cc08000f1715f5081da08008dd029ae480de08000c53262e081d4116bf8000c08043cf0214e080140801069023d38804c08011d10d4ee0800e08004c100e76480120800761436760801656f3dc007423a7e4003c024464000a08009f503b1008002029ee4001008004bd00921c8002080031301d8a880040800d3d0089108096080035b022d6480c208014450bfd208168020750020408003a1006458800409e940004208003b9689d9c80bc0804e1d00c694814a08001b70464f0834e403d74003408000c50fe31c809e08123d9000170800608567650000d4805e0f718800543d2f0000de08c903500006c80320801c090020e080600806c35000e60800a0803b2d00074480360801bf70074a080420800d3f3c87b4801208011390bbc68802a085493500003c805a08002ef0211b08012084abf700039c80c00840c7500003c801e031bf0000c080a355005568803e,
  0x40b94001c080b3e30031748078080001751f1bc807a0806745000d8880880800fa3009e888018080274d006828809242ce2c00f4381e9400060801615007fe0804204a6940036b0a5d0003e081196f0003ac800a080075706ac2082a209205c005e08007ed00be2080680801d99068c308066085aa3900002c801208077b9001ca08166aa7e0400c2080e48f0020f082c4022958001c4fb4b0002c353218001c0803ee100ab00809c0800f5b01bd988048080006b08002392c026900080809e17001b38803c0802ccf003bf080700ea330000e0801a6b00a0e4802208000d309c870810eda8614001e08000111d60e8c02c32e840001e06ee7c015c08002dd03db1c81569b9260011819d8b0000cc89d480086080439301225480520801a87042f18804e27f774000208005cb0326688034080267b01506080440800641106d7880820801583001464802c08018d1002d74800aaa1378001a,
  0x8002a50f2b2080320800233017ad4804e080043f003c208040038460001e1c7ea40042080253102eb608002080221b023a6480a008010850206ac802a08004a9043de880a2080006d02bbe4802c3089840264080609d003afc8246067418018c0c6280002e0540fc00301cac340026162e4802640c943000a02b75b0000c0800089021888800e08019db0b7f4c80040a9104003e082bfd50000e8809a5150340098a2a6fc0030080029301fb34804805e11400640800be1021e948008080021d0319f4800a080b875009528803c20e500002a0801231015d74800c0945d6900000c803e08012970021c8803a08002a50120cc801208008f500618080180800bc300eeb0804e099fe4002642de9800580800515631b4880d80800dc70384d880e007c1180174080050308006df0038e10186080325d00607c81fe10998801d80cfe88006e448474002a0806869000cc88012,
  0x800509003584800c0f0754003a08a272b0000788066080326f02139c801208010390016f880200803f4100cf888016080066500bb148036080336b0703e08020082a52d000460800a0808a5f00e4fc80aa045d5800120955e4002e0810e1d000198802408003d702481080120800295015534802c080eb3f0007dc80b205a870000808012d1133000803c111f8800840800071b77280837211bc6c005217abe8000e0cb56e10000048022080206500f2e8806c0800fd30b43c0804a2225440276019fc0036c0430a8001c091d22900003080483c2b20000c02d64800260801b6b00b73480121434380016080050b1b40a4803695d78000260824ca9000184804c0364a400200cf544000a0801183002c88804e0801b4700ae6c802a24e5c8000ca182c0000c9cb748004e026e1402ea10b458000c0807b35000aa0803a09c54c001e0bb6500048,
  0x800f9501385880188145680030037c88001c1991a0015c08caebf0000188066080293f0201848002044b48004209052f30000348006bb56c800420806661002e7c800c2b4234004e080035f215a708162080abdd000304806c046b34006a0806a690002a081d001c280000a0805afd005a248044c075ec0040082074005a5dfdb001580f7f0003b83d4910002c080303b0015f88078080f02f0002d8801c4846500044047608000478be800026082b0630001b480100800a97009e7c808c0800dd3166cc4807c5f8f2c0006088fc8007e8704a4003824c19c004801d1340030478cf4007008eb27300002480b61e9c500010080002b080008b388651006205da54004203c9c8003a0397a4002a043560003c0d0c6800383b06c8032e080759100faec8294082508100089483560963c8002a,
  0x80166f003154803c07822c0016080a0570003d880380b8358004608001df08001e700a08d00b40801a35012a5c802c0804c15000844802e1b756001680fe79004e2080247d00175c80480803ffd0004e480784bf8ec0060db754c002408006830ed0dc80220800dff325a40803205245c00100966e1100000c809051510c00420803419005c2880140927f1f000010801e01a8b400120802d3b0a5310801e09b81c006a0800aab161b8080840f688800a807a2c8000c04cd1000800800277118490801808001013fe4a0803408036350038e8801e08039dd00c1ec801808003a10187bc80020800d3f80d51880122797f400044500cc003c08087bb0002ac80420803463019fe081403e4da000b4080312105706880401b835800aad2d6ac01c001c494004e3849a801b00809185004f38801e0800bdd01a43c81920800f4f0070988222080e0270002ac81082e464c0026,
  0x83cb5c00de08002e7be123880860800907090724838e0800071030210801e1395e4000e60090800660c7fe4500000480302ff3e4006408001df08001f7009a15004808005cf056e2c8006083635b00007880200803e110063c8800c0800e8f0026f0807601aeec0038b5351401bc0225f40286a6fbf0005008000d302d250803441dd6801562e79c40044082314700008c800a01ab80004e08054f702c67c811a08020ab00b6d0802608007b50027a4801e080074b0033f880220802861002064805c082611100025c804c289e840014080051b06c4e4809010a0440042080004f080008b4be03900e82912580042031fd4003609ed4ef000018802660627400540800107080035507530502accc93dc020419f86400581ff9bc00120800c73006ea080500803079017840802201e2c4008c1355bc012a080007109b31081560808d8500cbf480380801b3b00625c800a534c600002,
  0x80187f0e4de882e60c759c000c080250700075c8008080082901f48c807008001c1080035b02c725000c8878ec003c08008cb0023048030,
]

theorem S0 : RSFrame.seg 52065028000000 52065028997456 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000011045451514551445454554554454505151151555451555555555551450454551551451555551554551555455555555551450555455455514055051455455455151450455554551555555455455555451455555455550555555555451551555551555555555555555455551551555555415555551451555551551551554455441515455551555555455551551455555455551555551555155551454554555455451555555455455151551555555555451455555555555555555555455515551555551451455555555555555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065027991808 0x0 D0 7554 = true := by decide +kernel

theorem F : RSFrame.finOK 52065028000000 52065029000000 52065028997456 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000011045451514551445454554554454505151151555451555555555551450454551551451555551554551555455555555551450555455455514055051455455455151450455554551555555455455555451455555455550555555555451551555551555555555555555455551551555555415555551451555551551551554455441515455551555555455551551455555455551555551555155551454554555455451555555455455151551555555555451455555555555555555555455515551555551451455555555555555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065028 * 1000000 ≤ n → n < 52065029 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065028000000 52065027991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065028 <= b) (hhi : b < 52065029) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065028 52065029 RSData.cov b hb hlo hhi
